module

public import RiemannMasullo.Ch11_ShellStructure.Sec3_OrbitalLifts_Box
import Mathlib.Topology.Algebra.IsOpenUnits

/-! # The arithmetic bridge for the orbital lifts

Masullo, (11.3.1.3)–(11.3.1.4), p. 494 ("we are going to omit all of this").

`OrbitalLiftBridge S χ` packages the Tate factorization of the global Z-function of the
Fourier-side box tests of `Sec3_OrbitalLifts_Box` near the zero line,
`Z(boxTestOfFourier S h, χ|·|^w) = M(h)(w) · G(w)`, where `M(h)` is the S-idelic Mellin transform
of `h` and `G` does not depend on `h`. `exists_orbitalLiftBridge` constructs it when the S-class
group is trivial and `χ|C¹` is unramified outside `S`.

* The Fourier transform of `boxTestOfFourier S h` is a constant times the inserted test of `h`
  translated by an idele `δ` with `|δ_v| = N(v)^{-d_v}` at the places `v ∉ S` dividing the
  different (`adeleSchwartzFourier_sAdeleSchwartzToGlobal` and S-adelic Fourier inversion). The
  place-by-place bookkeeping of the inverse-different tail thus reduces to the invariance of the
  idelic Haar measure.
* By the global functional equation and `weilIdentity_unramifiedOutside`, for `Re w < 0`,
  `Z(f_h, χ|·|^w) = M(h)(w) · pre(w) · L(χ⁻¹, 1 - w)`. Here `pre` is an elementary entire factor
  (a constant, `χ(δ) |δ|^{w-1}` and the reciprocal Euler factors at `S`) and `L` is the continued
  finite Hecke L-function. Analytic continuation extends this to the strip `|Re w| < 1/2` away
  from the poles.
* The bounds use Lemma B.1.1.2 (polynomial growth on strips) with Cauchy estimates, Theorem
  B.6.1.6 (the reciprocal on `Re s = 1`) and the zero-free region of Proposition B.6.1.1.
* `orbitalLiftBridge_dichotomy`: either `χ|·|^{iτ} = 1` for some real `τ`, or `χ` is nontrivial
  on some norm-one S-idele. In the first case `L(χ⁻¹, ·)` has a simple pole at `1 - iτ`, and
  comparing residues with `globalIdelicZFunction_residue_zero` gives `polar_compat`. In the
  second case `L(χ⁻¹, ·)` is entire and `orbitalLiftBridge_corrector` gives the corrector.
-/

@[expose] public noncomputable section

open Filter Function IsDedekindDomain MeasureTheory NumberField Set Topology
open scoped BigOperators NNReal Asymptotics

set_option quotPrecheck false

namespace RiemannMasullo

section OrbitalLifts

variable {F : Type*} [Field F] [NumberField F]

attribute [local instance] instIdeleClassMeasurableSpaceSec1 instIdeleClassBorelSpaceSec1
  instIdeleClassT2Sec1 instIdeleClassLocallyCompactSec1 instIdeleClassSecondCountableSec1
  instIdeleClassHaarMeasureSec1

local notation "V" => HeightOneSpectrum (𝓞 F)
local notation "C𝔽" => IdeleClassGroup (𝓞 F) F
local notation "C₁" => (ideleClassNorm F).ker
local notation "μ𝔽" => ideleClassTamagawaMeasure F
local notation "m𝔽" => (continuousIdeleClassNorm F : C𝔽 →ₜ* ℝ≥0ˣ)
local notation "L" => logIdeleClassNorm F
local notation "P₀" => adelePolarSubspace F
local notation "ℬ𝔸" => SchwartzBruhat (Multiplicative (AdeleRing (𝓞 F) F))
local notation "B(" S ")" => SchwartzBruhat (Multiplicative (SAdeleRing F S))
local notation "res" => (⟨(ideleClassNorm F).ker.subtype, continuous_subtype_val⟩ : C₁ →ₜ* C𝔽)
local notation "above(" p ")" => (finite_nuclearityPlacesAbove (F := F) p).toFinset
local notation "zeroₛ" => Multiplicative.ofAdd (0 : SAdeleRing F _)
local notation "classOf" => QuotientGroup.mk (s := IdeleGroup.principalSubgroup (𝓞 F) F)

/-! ### The dichotomy -/

/-- Paper: (11.3.1.3), p. 494. Under trivial S-class group and with `χ|_{C¹}` unramified outside
`S`, either `χ` is a purely imaginary power of the idele class norm, or `χ` is nontrivial on some
norm-one S-idele.
Reconstruction: if `χ` kills every norm-one S-idele, then with `Pic(O_S) = 1` every norm-one
idele class is represented by an idele that is a unit outside `S`. Reinserting its S-coordinates
does not change the value of the unramified extension of `χ|_{C¹}`, so `χ` is trivial on `C¹`. It
then factors through the norm, as `|·|^{z}` with `z` purely imaginary. -/
theorem orbitalLiftBridge_dichotomy (S : Finset V)
    (hPic : Subsingleton (CommRing.Pic ((S : Set V).integer F))) (χ : PontryaginDual C𝔽)
    (hω : NormOneCharacterUnramifiedOutside (χ.comp res) S) :
    (∃ τ : ℝ, ideleClassNormTwist χ ((τ : ℂ) * Complex.I) = 1) ∨
      ∃ a : (SAdeleRing F S)ˣ, sIdeleNorm F S a = 1 ∧
        χ (classOf (sIdeleInsertion F S a)) ≠ 1 := by
  classical
  by_contra hcon
  simp only [not_or, not_exists, not_and, not_not] at hcon
  obtain ⟨hτ, ha⟩ := hcon
  obtain ⟨c, hc⟩ := hω
  -- The character is trivial on the norm-one idele classes.
  have h1 (x : C₁) : χ x.val = 1 := by
    let := hPic
    obtain ⟨e, he, -⟩ := sIdeleClassGroup_equiv_of_classNumberOne F S
    obtain ⟨x', hx⟩ := e.surjective x.val
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective x'
    rw [he] at hx
    let g := Units.map (adeleProjection F S).toMonoidHom (integralIdeleInsertion F S u)
    have hg : sIdeleNorm F S g = 1 :=
      ((sIdeleNorm_spec F S).1 u).symm.trans ((congrArg (ideleClassNorm F) hx).trans x.property)
    have hy : ideleClassNorm F (classOf (sIdeleInsertion F S g)) = 1 := by
      change ideleNorm F (sIdeleInsertion F S g) = 1
      rw [ideleNorm_sIdeleInsertion, hg]
    have hr := normOneCharacterUnramifiedOutside_iff_reinsert c u
    have hcx := hc x
    have hcy := hc ⟨_, hy⟩
    apply Circle.ext
    change (χ x.val : ℂ) = 1
    have hxv : x.val = classOf (integralIdeleInsertion F S u) := hx.symm
    calc (χ x.val : ℂ) = c.val x.val := hcx.symm
      _ = c.val (classOf (sIdeleInsertion F S g)) := by rw [hxv]; exact hr
      _ = (χ (classOf (sIdeleInsertion F S g)) : ℂ) := hcy
      _ = 1 := by rw [ha g hg]; rfl
  -- Hence it factors through the norm and is a purely imaginary power of it.
  let σ : ℝ≥0ˣ →ₜ* C𝔽 :=
    ⟨(QuotientGroup.mk' (IdeleGroup.principalSubgroup (𝓞 F) F)).comp
      (canonicalIdeleNormSection F),
      QuotientGroup.continuous_mk.comp (canonicalIdeleNormSection_continuous F)⟩
  have hσ (t : ℝ≥0ˣ) : ideleClassNorm F (σ t) = t := canonicalIdeleNormSection_rightInverse F t
  let ψ : ℝ≥0ˣ →ₜ* ℂ := (⟨Circle.coeHom, continuous_subtype_val⟩ : Circle →ₜ* ℂ).comp (χ.comp σ)
  obtain ⟨z, ⟨hz0, hz⟩, -⟩ := existsUnique_unitaryComplexPower ψ (fun t ↦ Circle.norm_coe _)
  apply hτ (-z.im)
  ext1 x
  let t := ideleClassNorm F x
  have hmem : x / σ t ∈ C₁ := by
    rw [MonoidHom.mem_ker, map_div, hσ, div_self']
  have hχx : (χ x : ℂ) = (((t : ℝ≥0) : ℝ) : ℂ) ^ z := by
    have hsplit : x = (x / σ t) * σ t := (div_mul_cancel x (σ t)).symm
    rw [hsplit, map_mul, h1 ⟨_, hmem⟩, one_mul]
    exact hz t
  have hpos : (((t : ℝ≥0) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (NNReal.coe_pos.mpr (Units.zero_lt t)).ne'
  have hzI : ((-z.im : ℝ) : ℂ) * Complex.I = -z := by
    apply Complex.ext <;> simp [hz0]
  change (χ x : ℂ) * (((t : ℝ≥0) : ℝ) : ℂ) ^ (((-z.im : ℝ) : ℂ) * Complex.I) = 1
  rw [hχx, hzI, Complex.cpow_neg, mul_inv_cancel₀ (Complex.cpow_ne_zero_iff.mpr (Or.inl hpos))]

/-! ### The corrector -/

section Corrector

attribute [local instance] instMeasurableSpaceSAdeleRing

/-- The completions at finite places are locally compact. -/
private local instance instB2LocallyCompactFinite (v : V) :
    LocallyCompactSpace (v.adicCompletion F) :=
  locallyCompactSpace_adicCompletion v

/-- The S-adeles are Hausdorff. -/
private local instance instB2T2SAdele (S : Finset V) : T2Space (SAdeleRing F S) :=
  inferInstanceAs (T2Space (((w : InfinitePlace F) → w.Completion) ×
    ((v : S) → v.val.adicCompletion F)))

/-- The additive group of the S-adeles, written multiplicatively, is Hausdorff. -/
private local instance instB2T2Mult (S : Finset V) : T2Space (Multiplicative (SAdeleRing F S)) :=
  instB2T2SAdele S

/-- The additive group of the S-adeles, written multiplicatively, is locally compact. -/
private local instance instB2LocallyCompactMult (S : Finset V) :
    LocallyCompactSpace (Multiplicative (SAdeleRing F S)) :=
  inferInstanceAs (LocallyCompactSpace (SAdeleRing F S))

/-- The units of the S-adeles form an open subspace. -/
private local instance instB2IsOpenUnits (S : Finset V) : IsOpenUnits (SAdeleRing F S) :=
  inferInstanceAs (IsOpenUnits (((w : InfinitePlace F) → w.Completion) ×
    ((v : S) → v.val.adicCompletion F)))

/-- The S-local additive Tamagawa measure is an additive Haar measure (as in the private
`sAdele_fourierMeasure` of Ch03 Sec3). -/
private theorem b2_sAdditiveTamagawaMeasure_isAddHaar (S : Finset V) :
    (sAdditiveTamagawaMeasure F S).IsAddHaarMeasure := by
  let (w : InfinitePlace F) : MeasurableSpace w.Completion := borel _
  let (v : V) : MeasurableSpace (v.adicCompletion F) := borel _
  let (v : S) : ProperSpace (v.val.adicCompletion F) := properSpace_adicCompletion v.val
  let (w : InfinitePlace F) : SecondCountableTopology w.Completion :=
    (InfinitePlace.Completion.isometry_extensionEmbedding w).isEmbedding.secondCountableTopology
  let (w : InfinitePlace F) : BorelSpace w.Completion := ⟨rfl⟩
  let (v : S) : BorelSpace (v.val.adicCompletion F) := ⟨rfl⟩
  let (w : InfinitePlace F) : (infiniteLocalAdditiveTamagawaMeasure F w).IsAddHaarMeasure :=
    infiniteLocalAdditiveTamagawaMeasure_haar F w
  let (v : S) : (finiteLocalAdditiveTamagawaMeasure F v.val).IsAddHaarMeasure :=
    finiteLocalAdditiveTamagawaMeasure_isAddHaar F v.val
  let : (Measure.pi (infiniteLocalAdditiveTamagawaMeasure F)).IsAddHaarMeasure :=
    Measure.pi.isAddHaarMeasure _
  let : (Measure.pi (fun v : S ↦ finiteLocalAdditiveTamagawaMeasure F v.val)).IsAddHaarMeasure :=
    Measure.pi.isAddHaarMeasure _
  exact Measure.prod.instIsAddHaarMeasure _ _

/-- The units of the S-adeles, seen in the additive group written multiplicatively, form an
open set. -/
private theorem b2_isOpen_units (S : Finset V) :
    IsOpen {x : Multiplicative (SAdeleRing F S) | IsUnit (Multiplicative.toAdd x)} :=
  (IsOpenUnits.isOpenEmbedding_unitsVal (M := SAdeleRing F S)).isOpen_range

open scoped ContDiff in
/-- There is a nonnegative real unit-supported S-adelic test with value one at `1`. -/
private theorem b2_exists_bump (S : Finset V) :
    ∃ φ : B(S), IsUnitSupported S φ ∧ (∀ x, ∃ r : ℝ, 0 ≤ r ∧ φ x = r) ∧
      φ (Multiplicative.ofAdd 1) = 1 := by
  obtain ⟨u, huc, hus, hu1⟩ := schwartzBruhat_exists_local_unit
    (G := Multiplicative (SAdeleRing F S)) (x := Multiplicative.ofAdd 1) (b2_isOpen_units S)
    isUnit_one
  let P : ℂ → ℂ := fun z ↦ ((z.re * z.re : ℝ) : ℂ)
  have hP : ContDiff ℝ ∞ P := Complex.ofRealCLM.contDiff.comp
    (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff)
  have hP0 : P 0 = 0 := by simp [P]
  obtain ⟨φ, hφ⟩ := compact_schwartzBruhat_comp huc hP hP0
  have hφ' : (φ : Multiplicative (SAdeleRing F S) → ℂ) = P ∘ u := hφ
  have hφx (x : Multiplicative (SAdeleRing F S)) : φ x = P (u x) := congrFun hφ' x
  have hts : tsupport φ ⊆ tsupport u := by
    rw [hφ']
    exact tsupport_comp_subset hP0 _
  refine ⟨φ, ⟨?_, hts.trans hus⟩, fun x ↦ ⟨(u x).re * (u x).re, mul_self_nonneg _, hφx x⟩, ?_⟩
  · rw [hφ']
    exact huc.comp_left hP0
  · rw [hφx, hu1.eq_of_nhds]
    simp [P]

/-- Multiplication by an S-idele, as a topological automorphism of the additive group of the
S-adeles written multiplicatively. -/
private def b2Dilation (S : Finset V) (a : (SAdeleRing F S)ˣ) :
    Multiplicative (SAdeleRing F S) ≃ₜ* Multiplicative (SAdeleRing F S) :=
  { Homeomorph.smul (α := SAdeleRing F S) a with
    map_mul' := fun x y ↦ mul_add a.val x.toAdd y.toAdd }

/-- The dilation multiplies by the S-idele. -/
private theorem b2Dilation_apply (S : Finset V) (a : (SAdeleRing F S)ˣ)
    (x : Multiplicative (SAdeleRing F S)) :
    b2Dilation S a x = Multiplicative.ofAdd (a.val * x.toAdd) := rfl

/-- The dilate `x ↦ φ (a x)` of an S-adelic test. -/
private def b2Dilate (S : Finset V) (a : (SAdeleRing F S)ˣ) (φ : B(S)) : B(S) :=
  ⟨(φ : Multiplicative (SAdeleRing F S) → ℂ) ∘ b2Dilation S a,
    schwartzBruhat_mem_comp_equiv (b2Dilation S a)
      (show schwartzBruhatSubmodule (Multiplicative (SAdeleRing F S)) from φ).property⟩

/-- The dilate evaluates the test at the dilated point. -/
private theorem b2Dilate_apply (S : Finset V) (a : (SAdeleRing F S)ˣ) (φ : B(S))
    (x : Multiplicative (SAdeleRing F S)) : b2Dilate S a φ x = φ (b2Dilation S a x) := rfl

/-- A nonnegative real test that is nonzero somewhere has positive real Fourier transform
at zero. -/
private theorem b2_fourier_zero_pos (S : Finset V) (φ : B(S))
    (hφ : ∀ x, ∃ r : ℝ, 0 ≤ r ∧ φ x = r) (x₀ : Multiplicative (SAdeleRing F S))
    (h₀ : φ x₀ ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ sAdeleSchwartzFourier φ zeroₛ = r := by
  let ν := sAdditiveTamagawaMeasure F S
  have : ν.IsAddHaarMeasure := b2_sAdditiveTamagawaMeasure_isAddHaar S
  let ρ : SAdeleRing F S → ℝ := fun x ↦ (φ (Multiplicative.ofAdd x)).re
  have hρ (x : SAdeleRing F S) : φ (Multiplicative.ofAdd x) = (ρ x : ℂ) := by
    obtain ⟨r, -, hr⟩ := hφ (Multiplicative.ofAdd x)
    simp [ρ, hr]
  have hρ0 : 0 ≤ ρ := fun x ↦ by
    obtain ⟨r, hr0, hr⟩ := hφ (Multiplicative.ofAdd x)
    simp [ρ, hr, hr0]
  have hρi : Integrable ρ ν := (partialTensor_integrable F S φ).re
  have hρc : Continuous ρ :=
    Complex.continuous_re.comp ((schwartzBruhat_continuous φ).comp continuous_ofAdd)
  refine ⟨∫ x, ρ x ∂ν, ?_, ?_⟩
  · rw [integral_pos_iff_support_of_nonneg hρ0 hρi]
    refine hρc.isOpen_support.measure_pos ν ⟨Multiplicative.toAdd x₀, fun h ↦ h₀ ?_⟩
    rw [← ofAdd_toAdd x₀, hρ, h, Complex.ofReal_zero]
  · rw [sAdeleSchwartzFourier_apply_zero]
    simp_rw [hρ]
    exact integral_ofReal

/-- The S-idelic Mellin integrand of a unit-supported test is integrable: it is continuous with
compact support on the S-ideles. -/
private theorem b2_mellin_integrable (S : Finset V) (χ : PontryaginDual C𝔽) {φ : B(S)}
    (hφ : IsUnitSupported S φ) (w : ℂ) :
    Integrable (fun u : (SAdeleRing F S)ˣ ↦ φ (Multiplicative.ofAdd u.val) *
      ideleClassNormTwist χ⁻¹ (1 - w) (classOf (sIdeleInsertion F S u)))
      (sMultiplicativeTamagawaMeasure F S) := by
  have : BorelSpace (SAdeleRing F S)ˣ := sIdeleGroup_borelSpace
  have : (sMultiplicativeTamagawaMeasure F S).IsHaarMeasure :=
    sMultiplicativeTamagawaMeasure_isHaarMeasure
  have hind : IsInducing (fun u : (SAdeleRing F S)ˣ ↦ Multiplicative.ofAdd u.val) :=
    (IsOpenUnits.isOpenEmbedding_unitsVal (M := SAdeleRing F S)).isInducing
  have hc : Continuous (fun u : (SAdeleRing F S)ˣ ↦ φ (Multiplicative.ofAdd u.val) *
      ideleClassNormTwist χ⁻¹ (1 - w) (classOf (sIdeleInsertion F S u))) :=
    ((schwartzBruhat_continuous φ).comp hind.continuous).mul
      ((ideleClassNormTwist χ⁻¹ (1 - w)).continuous.comp
        (QuotientGroup.continuous_mk.comp (isClosedEmbedding_sIdeleInsertion F S).continuous))
  refine hc.integrable_of_hasCompactSupport ?_
  have hK := hind.isCompact_preimage' hφ.1 (fun x hx ↦ by
    obtain ⟨u, hu⟩ := hφ.2 hx
    exact ⟨u, congrArg Multiplicative.ofAdd hu⟩)
  refine HasCompactSupport.intro hK fun u hu ↦ ?_
  rw [image_eq_zero_of_notMem_tsupport hu, zero_mul]

/-- Substituting `u ↦ a u` in the S-idelic Mellin transform: the transform of a test is the
value of the twisted character at `a` times the transform of its dilate by `a`. -/
private theorem b2_mellin_dilate (S : Finset V) (χ : PontryaginDual C𝔽) (φ : B(S))
    (a : (SAdeleRing F S)ˣ) (w : ℂ) :
    sIdeleFourierMellin S χ φ w =
      ideleClassNormTwist χ⁻¹ (1 - w) (classOf (sIdeleInsertion F S a)) *
        sIdeleFourierMellin S χ (b2Dilate S a φ) w := by
  have : BorelSpace (SAdeleRing F S)ˣ := sIdeleGroup_borelSpace
  have : (sMultiplicativeTamagawaMeasure F S).IsHaarMeasure :=
    sMultiplicativeTamagawaMeasure_isHaarMeasure
  unfold sIdeleFourierMellin
  refine (integral_mul_left_eq_self (μ := sMultiplicativeTamagawaMeasure F S)
    (fun u : (SAdeleRing F S)ˣ ↦ φ (Multiplicative.ofAdd u.val) *
      ideleClassNormTwist χ⁻¹ (1 - w) (classOf (sIdeleInsertion F S u))) a).symm.trans ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
  simp only [b2Dilate_apply, b2Dilation_apply, toAdd_ofAdd, Units.val_mul, map_mul,
    QuotientGroup.mk_mul]
  ring

/-- Paper: (11.3.1.3), p. 494. A norm-one S-idele on which `χ` is nontrivial produces a
unit-supported test whose S-idelic Mellin transform vanishes identically and whose Fourier
transform at zero does not vanish; this is the conclusion of `OrbitalLiftBridge.corrector`.
Reconstruction: take a nonnegative bump `φ` supported on the units with `φ(1) = 1` and set
`h₁ = φ - χ(a)⁻¹ φ(a ·)`. Since `|a| = 1`, the substitution `u ↦ a u` gives
`M(φ) = χ(a)⁻¹ M(φ(a ·))`, so `M(h₁) ≡ 0`. The Fourier transform at zero is `A - χ(a)⁻¹ B`
with `A, B > 0` the integrals of `φ` and `φ(a ·)`; it vanishes only if `χ(a)⁻¹ = A/B` is a
positive real of modulus one, that is `χ(a) = 1`. -/
theorem orbitalLiftBridge_corrector (S : Finset V) (χ : PontryaginDual C𝔽)
    (a : (SAdeleRing F S)ˣ) (ha : sIdeleNorm F S a = 1)
    (hχa : χ (classOf (sIdeleInsertion F S a)) ≠ 1) :
    ∃ h₁ : B(S), IsUnitSupported S h₁ ∧ (∀ w, sIdeleFourierMellin S χ h₁ w = 0) ∧
      sAdeleSchwartzFourier h₁ zeroₛ ≠ 0 := by
  obtain ⟨φ, hφu, hφr, hφ1⟩ := b2_exists_bump S
  let ζ : ℂ := (χ (classOf (sIdeleInsertion F S a)) : ℂ)
  have hζ : ‖ζ‖ = 1 := Circle.norm_coe _
  have hζ1 : ζ ≠ 1 := fun h ↦ hχa (Circle.ext (by simpa [ζ] using h))
  let ψ := b2Dilate S a φ
  let e := (b2Dilation S a).toHomeomorph
  have he : (ψ : Multiplicative (SAdeleRing F S) → ℂ) = φ ∘ e := rfl
  have hψc : HasCompactSupport ψ := by
    rw [he]
    exact hφu.1.comp_homeomorph e
  have hψu : IsUnitSupported S ψ := by
    refine ⟨hψc, fun x hx ↦ ?_⟩
    rw [he, tsupport_comp_eq_preimage] at hx
    exact isUnit_of_mul_isUnit_right (hφu.2 hx)
  have hψr (x : Multiplicative (SAdeleRing F S)) : ∃ r : ℝ, 0 ≤ r ∧ ψ x = r :=
    hφr (b2Dilation S a x)
  refine ⟨φ - ζ⁻¹ • ψ, ?_, fun w ↦ ?_, ?_⟩
  · have hsub : tsupport (φ - ζ⁻¹ • ψ) ⊆ tsupport φ ∪ tsupport ψ := by
      rw [SchwartzBruhat.coe_sub, SchwartzBruhat.coe_smul]
      exact (tsupport_sub _ _).trans (union_subset_union_right _
        (tsupport_smul_subset_right (fun _ ↦ ζ⁻¹) ψ))
    exact ⟨IsCompact.of_isClosed_subset (hφu.1.union hψc) (isClosed_tsupport _) hsub,
      hsub.trans (union_subset hφu.2 hψu.2)⟩
  · have hn : ideleClassNorm F (classOf (sIdeleInsertion F S a)) = 1 := by
      change ideleNorm F (sIdeleInsertion F S a) = 1
      rw [ideleNorm_sIdeleInsertion, ha]
    have hNa : ideleClassNormTwist χ⁻¹ (1 - w) (classOf (sIdeleInsertion F S a)) = ζ⁻¹ := by
      change ((χ⁻¹ (classOf (sIdeleInsertion F S a)) : Circle) : ℂ) *
        ((((ideleClassNorm F (classOf (sIdeleInsertion F S a))).val : ℝ) : ℂ) ^ (1 - w)) = ζ⁻¹
      rw [hn, Units.val_one, NNReal.coe_one, Complex.ofReal_one, Complex.one_cpow, mul_one]
      rfl
    have hd := b2_mellin_dilate S χ φ a w
    rw [hNa] at hd
    unfold sIdeleFourierMellin at hd ⊢
    simp only [SchwartzBruhat.coe_sub, SchwartzBruhat.coe_smul, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, sub_mul, mul_assoc]
    rw [integral_sub (b2_mellin_integrable S χ hφu w)
      ((b2_mellin_integrable S χ hψu w).const_mul ζ⁻¹), integral_const_mul, ← hd, sub_self]
  · obtain ⟨α, hα, hαφ⟩ := b2_fourier_zero_pos S φ hφr _ (by rw [hφ1]; exact one_ne_zero)
    obtain ⟨β, hβ, hβψ⟩ := b2_fourier_zero_pos S ψ hψr (Multiplicative.ofAdd (a⁻¹).val) (by
      rw [b2Dilate_apply, b2Dilation_apply, toAdd_ofAdd, Units.mul_inv, hφ1]
      exact one_ne_zero)
    have hsplit : sAdeleSchwartzFourier (φ - ζ⁻¹ • ψ) zeroₛ =
        sAdeleSchwartzFourier φ zeroₛ - ζ⁻¹ * sAdeleSchwartzFourier ψ zeroₛ := by
      rw [sAdeleSchwartzFourier_apply_zero, sAdeleSchwartzFourier_apply_zero,
        sAdeleSchwartzFourier_apply_zero]
      simp only [SchwartzBruhat.coe_sub, SchwartzBruhat.coe_smul, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul]
      rw [integral_sub (partialTensor_integrable F S φ)
        ((partialTensor_integrable F S ψ).const_mul ζ⁻¹), integral_const_mul]
    rw [hsplit, hαφ, hβψ]
    intro h
    have h' : ζ⁻¹ * (β : ℂ) = α := (sub_eq_zero.mp h).symm
    have hnorm : ‖ζ⁻¹ * (β : ℂ)‖ = ‖(α : ℂ)‖ := by rw [h']
    rw [norm_mul, norm_inv, hζ, inv_one, one_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hβ.le, Real.norm_of_nonneg hα.le] at hnorm
    rw [hnorm] at h'
    have hα0 : (α : ℂ) ≠ 0 := by exact_mod_cast hα.ne'
    have hζinv : ζ⁻¹ = 1 := mul_right_cancel₀ hα0 (h'.trans (one_mul _).symm)
    exact hζ1 (inv_eq_one.mp hζinv)

end Corrector

/-! ### The arithmetic bridge -/

/-- Paper: (11.3.1.3), p. 494, and Theorem 3.2.2.1(1)(b), p. 124. The arithmetic factor of the
global Z-function of Fourier-side box tests near the zero line.
* `G` is analytic on `|Re w| < 1/2` away from `P`, which has at most simple poles, on the zero
  line; it does not vanish on the zero line and its jets and reciprocal grow polynomially there.
* `zeta_eq`: on that strip the Z-function at `χ|·|^w` is the S-idelic Mellin transform times `G`.
* `polar_compat`: at a pole, the S-idelic Mellin transform is a multiple of the Fourier
  transform at zero (this happens exactly for `χ = |·|^{iτ}`).
* `corrector`: without poles, a unit-supported test has identically vanishing Mellin
  transform and nonzero Fourier transform at zero.
Reconstruction: `G(w) = c q^{1-w} L^S(χ⁻¹, 1-w)` from the functional equation and the tail of
inverse-different indicators; the bounds use Theorem B.6.1.6, p. 640, the zero-free region of
Proposition B.6.1.1, p. 636, and Lemma B.1.1.2, p. 590. -/
structure OrbitalLiftBridge (S : Finset V) (χ : PontryaginDual C𝔽) where
  /-- The arithmetic factor. -/
  G : ℂ → ℂ
  /-- Its poles near the zero line. -/
  P : Finset ℂ
  re_eq_zero : ∀ p ∈ P, p.re = 0
  analyticAt : ∀ w : ℂ, |w.re| < 1/2 → w ∉ P → AnalyticAt ℂ G w
  simplePole : ∀ p ∈ P, ∃ g : ℂ → ℂ, AnalyticAt ℂ g p ∧ g p ≠ 0 ∧
    ∀ᶠ w in 𝓝[≠] p, G w = g w / (w - p)
  ne_zero : ∀ t : ℝ, (t : ℂ) * Complex.I ∉ P → G ((t : ℂ) * Complex.I) ≠ 0
  jet_bound : ∀ k : ℕ, ∃ (C : ℝ) (N : ℕ), ∀ t : ℝ, (∀ p ∈ P, 1 ≤ ‖(t : ℂ) * Complex.I - p‖) →
    ‖iteratedDeriv k G ((t : ℂ) * Complex.I)‖ ≤ C * (1 + |t|) ^ N
  inv_bound : ∃ (C : ℝ) (N : ℕ), ∀ t : ℝ, (∀ p ∈ P, 1 ≤ ‖(t : ℂ) * Complex.I - p‖) →
    ‖(G ((t : ℂ) * Complex.I))⁻¹‖ ≤ C * (1 + |t|) ^ N
  zeta_eq : ∀ h : B(S), IsUnitSupported S h → ∀ w : ℂ, |w.re| < 1/2 → w ∉ P →
    globalIdelicZFunction (boxTestOfFourier S h) (ideleClassNormTwist χ w) =
      sIdeleFourierMellin S χ h w * G w
  polar_compat : ∀ p ∈ P, ∃ c : ℂ, c ≠ 0 ∧ ∀ h : B(S), IsUnitSupported S h →
    sAdeleSchwartzFourier h zeroₛ = c * sIdeleFourierMellin S χ h p
  corrector : P = ∅ → ∃ h₁ : B(S), IsUnitSupported S h₁ ∧
    (∀ w, sIdeleFourierMellin S χ h₁ w = 0) ∧ sAdeleSchwartzFourier h₁ zeroₛ ≠ 0

/-- There is an idele that is one at the archimedean places and at `S`, and has absolute value
`N(v)^{-d_v}` at every finite place `v ∉ S`, where `d_v` is the exponent of `v` in the different.
It is a product of powers of uniformizers at the finitely many places dividing the different. -/
private theorem bridge_exists_differentIdele (S : Finset V) :
    ∃ δ : IdeleGroup (𝓞 F) F, δ.val.1 = 1 ∧ (∀ v ∈ S, δ.val.2 v = 1) ∧
      ∀ v ∉ S, ‖δ.val.2 v‖ =
        ((v.asIdeal.absNorm : ℝ) ^ multiplicity v.asIdeal (differentIdeal ℤ (𝓞 F)))⁻¹ := by
  classical
  let D := (Ideal.finite_factors (differentIdeal_ne_bot (A := ℤ) (B := 𝓞 F))).toFinset
  choose π hπ using fun v : V ↦ (Valued.v : Valuation (v.adicCompletion F)
    (WithZero (Multiplicative ℤ))).exists_isUniformizer_of_isCyclic_of_nontrivial
  let d (v : V) := multiplicity v.asIdeal (differentIdeal ℤ (𝓞 F))
  let u (v : V) : (v.adicCompletion F)ˣ :=
    if v ∈ S then 1 else (Units.mk0 (π v : v.adicCompletion F) (hπ v).ne_zero) ^ d v
  let δ := ∏ v ∈ D, IdeleGroup.ofAdicCompletion (𝓞 F) F v (u v)
  have h1 : δ.val.1 = 1 := by
    have := map_prod ((RingHom.fst _ (FiniteAdeleRing (𝓞 F) F)).toMonoidHom.comp
      (Units.coeHom (AdeleRing (𝓞 F) F))) (fun v ↦ IdeleGroup.ofAdicCompletion (𝓞 F) F v (u v)) D
    refine this.trans (Finset.prod_eq_one fun v _ ↦ rfl)
  have h2 (w : V) : δ.val.2 w = if w ∈ D then (u w : w.adicCompletion F) else 1 := by
    have := map_prod (((RestrictedProduct.evalRingHom _ w).comp
      (RingHom.snd (InfiniteAdeleRing F) (FiniteAdeleRing (𝓞 F) F))).toMonoidHom.comp
      (Units.coeHom (AdeleRing (𝓞 F) F))) (fun v ↦ IdeleGroup.ofAdicCompletion (𝓞 F) F v (u v)) D
    refine this.trans ?_
    rw [← Finset.prod_pi_mulSingle w (fun v ↦ (u v : v.adicCompletion F)) D]
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    exact FiniteAdeleRing.ofAdicCompletion_apply_coe F v _ w
  refine ⟨δ, h1, fun v hv ↦ ?_, fun v hv ↦ ?_⟩
  · rw [h2]; split_ifs <;> simp [u, hv]
  · rw [h2]
    split_ifs with hD
    · simp only [u, ite_eq_right hv, Units.val_pow_eq_pow_val, Units.val_mk0, norm_pow,
        norm_uniformizer_adicCompletion v _ (hπ v), inv_pow, d]
    · have hd : d v = 0 := multiplicity_eq_zero_of_not_dvd (fun h ↦ hD (by simpa [D] using h))
      simp [d] at hd
      simp [hd]

/-- The box test and its Fourier transform at zero. -/
private theorem bridge_boxTestOfFourier_apply_zero (S : Finset V) (h : B(S)) :
    boxTestOfFourier S h (Multiplicative.ofAdd 0) = sAdeleSchwartzFourier h zeroₛ := by
  rw [boxTestOfFourier, sAdeleSchwartzToGlobal_apply, ite_eq_left fun w _ ↦ (w.adicCompletionIntegers F).zero_mem,
    map_zero]
  exact (sLocal_fourier_inversion (sAdeleSchwartzFourier h) 0).trans (by rw [neg_zero])

/-- The Fourier transform of a box test is a translate of the inserted test by the
different idele, up to a nonzero constant. -/
private theorem bridge_adeleSchwartzFourier_boxTestOfFourier (S : Finset V) :
    ∃ (c : ℝ) (δ : IdeleGroup (𝓞 F) F), c ≠ 0 ∧ ∀ (h : B(S)) (y : AdeleRing (𝓞 F) F),
      adeleSchwartzFourier (boxTestOfFourier S h) (Multiplicative.ofAdd y) =
        (c : ℂ) * sAdeleSchwartzToGlobal F S h (Multiplicative.ofAdd (δ.val * y)) := by
  classical
  obtain ⟨c, hc, hFT⟩ := adeleSchwartzFourier_sAdeleSchwartzToGlobal (F := F) (S := S)
  obtain ⟨δ, hδ1, hδS, hδn⟩ := bridge_exists_differentIdele (F := F) S
  refine ⟨c, δ, by exact_mod_cast hc, fun h y ↦ ?_⟩
  rw [boxTestOfFourier, hFT, sAdeleSchwartzFourier_four, sAdeleSchwartzToGlobal_apply]
  have hproj : adeleProjection F S (δ.val * y) = adeleProjection F S y := by
    rw [map_mul]
    have : adeleProjection F S δ.val = 1 := by
      refine Prod.ext hδ1 (funext fun v ↦ hδS v.val v.property)
    rw [this, one_mul]
  have hcond : (∀ v ∉ S, ‖y.2 v‖ ≤ (v.asIdeal.absNorm : ℝ) ^
      multiplicity v.asIdeal (differentIdeal ℤ (𝓞 F))) ↔
      ∀ w ∉ S, (δ.val * y).2 w ∈ w.adicCompletionIntegers F := by
    refine forall_congr' fun v ↦ imp_congr_right fun hv ↦ ?_
    have hpos : (0 : ℝ) < (v.asIdeal.absNorm : ℝ) ^
        multiplicity v.asIdeal (differentIdeal ℤ (𝓞 F)) := by
      have := HeightOneSpectrum.one_lt_absNorm v
      positivity
    change _ ↔ δ.val.2 v * y.2 v ∈ v.adicCompletionIntegers F
    rw [HeightOneSpectrum.mem_adicCompletionIntegers, ← Valued.toNormedField.norm_le_one_iff,
      norm_mul, hδn v hv, inv_mul_le_iff₀ hpos, mul_one]
  rw [hproj]
  by_cases hy : ∀ v ∉ S, ‖y.2 v‖ ≤ (v.asIdeal.absNorm : ℝ) ^
      multiplicity v.asIdeal (differentIdeal ℤ (𝓞 F))
  · rw [ite_eq_left hy, ite_eq_left (hcond.mp hy), Complex.real_smul]
  · rw [ite_eq_right hy, ite_eq_right (fun h' ↦ hy (hcond.mpr h')), mul_zero]

/-- Translating a test by an idele multiplies its zeta integral by the inverse value of the
quasi-character at that idele. -/
private theorem bridge_globalIdelicZetaIntegral_translate (f g : ℬ𝔸) (k : ℂ) (δ : IdeleGroup (𝓞 F) F)
    (hfg : ∀ y, f (Multiplicative.ofAdd y) = k * g (Multiplicative.ofAdd (δ.val * y)))
    (c : HeckeCharacter (𝓞 F) F) :
    globalIdelicZetaIntegral f c = k * (c (classOf δ))⁻¹ * globalIdelicZetaIntegral g c := by
  let : MeasurableSpace (IdeleGroup (𝓞 F) F) := borel _
  let : BorelSpace (IdeleGroup (𝓞 F) F) := ⟨rfl⟩
  let : (multiplicativeTamagawaMeasure F).IsHaarMeasure :=
    (multiplicativeTamagawaMeasures_existsUnique F).exists.choose_spec.1
  have hc : c (classOf δ) ≠ 0 := by
    intro h0
    have h1 := map_mul c (classOf δ) (classOf δ⁻¹)
    rw [← QuotientGroup.mk_mul, mul_inv_cancel, QuotientGroup.mk_one, map_one, h0, zero_mul] at h1
    exact one_ne_zero h1
  have hpt (x : IdeleGroup (𝓞 F) F) : f (Multiplicative.ofAdd x.val) * c (classOf x) =
      k * (c (classOf δ))⁻¹ * (g (Multiplicative.ofAdd (δ * x).val) * c (classOf (δ * x))) := by
    rw [hfg, Units.val_mul, QuotientGroup.mk_mul, map_mul c]
    field_simp
  change (∫ x, f (Multiplicative.ofAdd x.val) * c (classOf x) ∂multiplicativeTamagawaMeasure F) =
    k * (c (classOf δ))⁻¹ *
      ∫ x, g (Multiplicative.ofAdd x.val) * c (classOf x) ∂multiplicativeTamagawaMeasure F
  simp_rw [hpt]
  rw [integral_const_mul]
  congr 1
  exact integral_mul_left_eq_self
    (fun x : IdeleGroup (𝓞 F) F ↦ g (Multiplicative.ofAdd x.val) * c (classOf x)) δ

/-- Under the hypothesis on `χ|C¹`, every norm twist of `χ⁻¹` is unramified outside `S`. -/
private theorem bridge_ideleClassNormTwist_inv_mem_unramifiedOutside (S : Finset V)
    (χ : PontryaginDual C𝔽) (hω : NormOneCharacterUnramifiedOutside (χ.comp res) S) (z : ℂ) :
    ideleClassNormTwist χ⁻¹ z ∈ unramifiedOutside F S := by
  obtain ⟨c, hc⟩ := hω
  intro v hv
  rw [HeckeCharacter.isUnramifiedAt_iff]
  intro u
  let g := Units.map (v.adicCompletionIntegers F).subtype.toMonoidHom u
  have hn : ‖(g : v.adicCompletion F)‖ = 1 := Valued.toNormedField.norm_eq_one_iff.mpr
    (HeightOneSpectrum.adicCompletionIntegers.mem_units_iff_valued_eq_one.mp
      (show g ∈ (v.adicCompletionIntegers F).units from ⟨u.val.property, u.inv.property⟩))
  have hker : IdeleClassGroup.ofAdicCompletion (𝓞 F) F v g ∈ (ideleClassNorm F).ker := by
    rw [MonoidHom.mem_ker, ideleClassNorm_ofAdicCompletion]
    exact Units.ext (NNReal.coe_injective (by simpa using hn))
  have hcv := HeckeCharacter.isUnramifiedAt_iff.mp (c.property v hv) u
  change c.val.restrict v g = 1 at hcv
  rw [HeckeCharacter.restrict, MulChar.ofUnitHom_coe] at hcv
  have hω' := hc ⟨_, hker⟩
  change c.val (IdeleClassGroup.ofAdicCompletion (𝓞 F) F v g) = 1 at hcv
  rw [hcv] at hω'
  change (ideleClassNormTwist χ⁻¹ z).restrict v g = 1
  rw [HeckeCharacter.restrict, MulChar.ofUnitHom_coe]
  change (((χ⁻¹ (IdeleClassGroup.ofAdicCompletion (𝓞 F) F v g) : Circle) : ℂ)) *
    (((ideleClassNorm F (IdeleClassGroup.ofAdicCompletion (𝓞 F) F v g) : ℝ≥0) : ℝ) : ℂ) ^ z = 1
  rw [MonoidHom.mem_ker.mp hker]
  simp only [Units.val_one, NNReal.coe_one, Complex.ofReal_one, Complex.one_cpow, mul_one]
  have h1 : χ (IdeleClassGroup.ofAdicCompletion (𝓞 F) F v g) = 1 := Circle.ext hω'.symm
  change ((χ (IdeleClassGroup.ofAdicCompletion (𝓞 F) F v g))⁻¹ : Circle) = (1 : ℂ)
  rw [h1, inv_one, Circle.coe_one]

local notation "halfPlane" => Complex.re ⁻¹' Set.Ioi (1 : ℝ)

/-- The reciprocal Euler factor, written out. -/
private theorem bridge_finiteHeckeEulerFactor_inv_eq (ψ : PontryaginDual C𝔽) (v : V) (s : ℂ) :
    (finiteHeckeEulerFactor ψ v s)⁻¹ = open Classical in
      if (ideleClassNormTwist ψ 0).IsUnramifiedAt v then
        1 - (ideleClassNormTwist ψ 0).localValue v * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)
      else 1 := by
  classical
  unfold finiteHeckeEulerFactor
  split_ifs <;> simp

/-- The local term of a reciprocal Euler factor has norm `N v ^ (-Re s)`. -/
private theorem bridge_norm_localValue_mul_cpow (ψ : PontryaginDual C𝔽) (v : V) (s : ℂ) :
    ‖(ideleClassNormTwist ψ 0).localValue v * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)‖ =
      (Ideal.absNorm v.asIdeal : ℝ) ^ (-s.re) := by
  have hN : 0 < Ideal.absNorm v.asIdeal := (Nat.zero_lt_one).trans (HeightOneSpectrum.one_lt_absNorm v)
  rw [norm_mul, norm_ideleClassNormTwist_zero_localValue, one_mul,
    Complex.norm_natCast_cpow_of_pos hN, Complex.neg_re]

/-- Bounds for the reciprocal Euler factor on a right half-plane. -/
private theorem bridge_norm_finiteHeckeEulerFactor_inv_bounds (ψ : PontryaginDual C𝔽) (v : V)
    {σ : ℝ} (hσ : 0 < σ) {s : ℂ} (hs : σ ≤ s.re) :
    1 - (2 : ℝ) ^ (-σ) ≤ ‖(finiteHeckeEulerFactor ψ v s)⁻¹‖ ∧
      ‖(finiteHeckeEulerFactor ψ v s)⁻¹‖ ≤ 2 := by
  classical
  have hN : (2 : ℝ) ≤ (Ideal.absNorm v.asIdeal : ℝ) := by
    exact_mod_cast HeightOneSpectrum.one_lt_absNorm v
  have hle : (Ideal.absNorm v.asIdeal : ℝ) ^ (-s.re) ≤ (2 : ℝ) ^ (-σ) :=
    (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)).trans
      (Real.rpow_le_rpow_of_nonpos (by norm_num) hN (by linarith))
  have h2 : (2 : ℝ) ^ (-σ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
  rw [bridge_finiteHeckeEulerFactor_inv_eq]
  split_ifs
  · have h := bridge_norm_localValue_mul_cpow ψ v s
    constructor
    · have := norm_sub_norm_le (1 : ℂ) ((ideleClassNormTwist ψ 0).localValue v *
        (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))
      rw [norm_one, h] at this
      linarith
    · have := norm_sub_le (1 : ℂ) ((ideleClassNormTwist ψ 0).localValue v *
        (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))
      rw [norm_one, h] at this
      linarith
  · simp only [norm_one]
    constructor <;> linarith [Real.rpow_pos_of_pos (zero_lt_two (α := ℝ)) (-σ)]

/-- The reciprocal Euler factor is entire. -/
private theorem bridge_differentiable_finiteHeckeEulerFactor_inv (ψ : PontryaginDual C𝔽) (v : V) :
    Differentiable ℂ (fun s ↦ (finiteHeckeEulerFactor ψ v s)⁻¹) := by
  classical
  simp_rw [bridge_finiteHeckeEulerFactor_inv_eq]
  split_ifs
  · have hq : (v.asIdeal.absNorm : ℂ) ≠ 0 := by
      exact_mod_cast (zero_lt_one.trans (HeightOneSpectrum.one_lt_absNorm v)).ne'
    fun_prop (disch := simp [hq])
  · exact differentiable_const _

/-- The Euler factor is nonzero on the half-plane of convergence. -/
private theorem bridge_finiteHeckeEulerFactor_ne_zero_of_re_pos (ψ : PontryaginDual C𝔽) (v : V)
    {s : ℂ} (hs : 0 < s.re) : finiteHeckeEulerFactor ψ v s ≠ 0 := by
  have h := (bridge_norm_finiteHeckeEulerFactor_inv_bounds ψ v hs le_rfl).1
  have h2 : (2 : ℝ) ^ (-s.re) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  intro h0
  rw [h0, inv_zero, norm_zero] at h
  linarith

/-- The Euler product outside `S` is the finite Hecke L-function with the factors at `S` removed. -/
private theorem bridge_tprod_finiteHeckeEulerFactor_outside (ψ : PontryaginDual C𝔽) (S : Finset V)
    (z : ℂ) (hz : 1 < z.re) :
    ∏' v : {v : V // v ∉ S}, finiteHeckeEulerFactor ψ v.val z =
      (∏ v ∈ S, (finiteHeckeEulerFactor ψ v z)⁻¹) * finiteHeckeL ψ ⟨z, hz⟩ := by
  classical
  let E (v : V) := finiteHeckeEulerFactor ψ v z
  let C : Set V := {v | v ∉ S}
  have hprod := (finiteHeckeL_hasProd ψ ⟨z, hz⟩).congr_cofinite₀ (s := S) (g := C.mulIndicator E)
    (fun v _ ↦ bridge_finiteHeckeEulerFactor_ne_zero_of_re_pos ψ v (by linarith))
    (fun v hv ↦ (mulIndicator_of_mem hv E).symm)
  have ht : (∏' v : C, E v.val) = _ := (hasProd_subtype_iff_mulIndicator.mpr hprod).tprod_eq
  have hS : ∏ v ∈ S, C.mulIndicator E v = 1 :=
    Finset.prod_eq_one fun v hv ↦ mulIndicator_of_notMem (show v ∉ C from not_not_intro hv) _
  change (∏' v : C, E v.val) = (∏ v ∈ S, (E v)⁻¹) * _
  rw [ht, hS, one_div, Finset.prod_inv_distrib, mul_comm]

/-- Duality in the norm-twist coordinate. -/
private theorem bridge_dualQuasiCharacter_ideleClassNormTwist (χ : PontryaginDual C𝔽) (s : ℂ) :
    dualQuasiCharacter (ideleClassNorm F) (isProperMap_ideleClassNorm F).continuous
      (ideleClassNormTwist χ s) = ideleClassNormTwist χ⁻¹ (1 - s) := by
  ext1 g
  let N : ℂ := (((ideleClassNorm F g : ℝ≥0) : ℝ) : ℂ)
  have hN : N ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (NNReal.coe_ne_zero.mpr (ideleClassNorm F g).ne_zero)
  change N * ideleClassNormTwist χ s g⁻¹ = ideleClassNormTwist χ⁻¹ (1 - s) g
  rw [map_inv]
  change N * ((χ g : ℂ) * N ^ s)⁻¹ = (χ g : ℂ)⁻¹ * N ^ (1 - s)
  rw [mul_inv_rev, Complex.cpow_sub 1 s hN, Complex.cpow_one, div_eq_mul_inv]
  ac_rfl

/-- The finite Tamagawa masses of the integer units outside `S` have nonzero product. -/
private theorem bridge_finprod_integerUnits_mass_ne_zero (S : Finset V) :
    (∏ᶠ v : {v : V // v ∉ S}, (((finiteLocalMultiplicativeTamagawaMeasure F v.val)
      (v.val.adicCompletionIntegers F).units).toReal : ℂ)) ≠ 0 := by
  classical
  have hv (v : {v : V // v ∉ S}) : (((finiteLocalMultiplicativeTamagawaMeasure F v.val)
      (v.val.adicCompletionIntegers F).units).toReal : ℂ) ≠ 0 := by
    rw [finiteLocalMultiplicativeTamagawaMeasure_integerUnits]
    have h1 : 0 < Real.sqrt ((Ideal.absNorm v.val.asIdeal : ℝ) ^
        multiplicity v.val.asIdeal (differentIdeal ℤ (𝓞 F))) := by
      have := HeightOneSpectrum.one_lt_absNorm v.val
      positivity
    refine Complex.ofReal_ne_zero.mpr (ENNReal.toReal_ne_zero.mpr ⟨?_, ?_⟩)
    · exact ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top
    · exact ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr h1).ne'
  rw [finprod_def]
  split_ifs
  · exact Finset.prod_ne_zero_iff.mpr fun v _ ↦ hv v
  · exact one_ne_zero

/-- Paper: (11.3.1.3), p. 494, and Theorem 3.2.2.1(1)(b), p. 124. Tate factorization of the
Z-function of a Fourier-side box test on the left half-plane.
Reconstruction: the global functional equation, the Fourier transform of an inserted test (an
inverse-different translate of the inserted Fourier-side test), invariance of the idelic Haar
measure, and the Euler factorization of an inserted test outside `S`. -/
private theorem bridge_boxTestOfFourier_zeta_eq_left (S : Finset V) (χ : PontryaginDual C𝔽)
    (hω : NormOneCharacterUnramifiedOutside (χ.comp res) S) :
    ∃ (κ a : ℂ) (r : ℝ), κ ≠ 0 ∧ ‖a‖ = 1 ∧ 0 < r ∧
      ∀ Lf : ℂ → ℂ, (∀ s : halfPlane, Lf s = finiteHeckeL χ⁻¹ s) →
      ∀ (h : B(S)) (w : ℂ), w.re < 0 →
        globalIdelicZFunction (boxTestOfFourier S h) (ideleClassNormTwist χ w) =
          sIdeleFourierMellin S χ h w * (κ * (a * (r : ℂ) ^ (1 - w))⁻¹ *
            (∏ v ∈ S, (finiteHeckeEulerFactor χ⁻¹ v (1 - w))⁻¹) * Lf (1 - w)) := by
  obtain ⟨c, δ, hc, hFT⟩ := bridge_adeleSchwartzFourier_boxTestOfFourier (F := F) S
  let A := ∏ᶠ v : {v : V // v ∉ S}, (((finiteLocalMultiplicativeTamagawaMeasure F v.val)
      (v.val.adicCompletionIntegers F).units).toReal : ℂ)
  let a : ℂ := ((χ⁻¹ (classOf δ) : Circle) : ℂ)
  let r : ℝ := ((ideleClassNorm F (classOf δ) : ℝ≥0) : ℝ)
  refine ⟨(c : ℂ) * A, a, r, mul_ne_zero (by exact_mod_cast hc)
    (bridge_finprod_integerUnits_mass_ne_zero S), Circle.norm_coe _,
    NNReal.coe_pos.mpr (Units.zero_lt _), fun Lf hLf h w hw ↦ ?_⟩
  have hz : 1 < (1 - w).re := by simp only [Complex.sub_re, Complex.one_re]; linarith
  have hmem : ideleClassNormTwist χ⁻¹ (1 - w) ∈ (relativeRightHalfPlane (ideleClassNorm F)
      (isProperMap_ideleClassNorm F) (ideleClassNorm_ne_one (F := F)) 1 : Set _) := by
    change 1 < quasiCharacterAbscissa (ideleClassNorm F) (isProperMap_ideleClassNorm F)
      (ideleClassNorm_ne_one (F := F)) _
    rw [quasiCharacterAbscissa_ideleClassNormTwist]
    exact hz
  have hu := bridge_ideleClassNormTwist_inv_mem_unramifiedOutside S χ hω (1 - w)
  rw [globalIdelicZFunction_functionalEquation, bridge_dualQuasiCharacter_ideleClassNormTwist,
    globalIdelicZFunction_eq_integral _ hmem,
    bridge_globalIdelicZetaIntegral_translate _ (sAdeleSchwartzToGlobal F S h) (c : ℂ) δ (hFT h),
    weilIdentity_unramifiedOutside S h χ⁻¹ (1 - w) hz hu,
    bridge_tprod_finiteHeckeEulerFactor_outside χ⁻¹ S (1 - w) hz, ← hLf ⟨1 - w, hz⟩]
  have hM : sLocalIdelicZetaIntegral h (sIdeleRestriction F S ⟨ideleClassNormTwist χ⁻¹ (1 - w), hu⟩) =
      sIdeleFourierMellin S χ h w := rfl
  have hδ : ideleClassNormTwist χ⁻¹ (1 - w) (classOf δ) = a * (r : ℂ) ^ (1 - w) := rfl
  rw [hM, hδ]
  ring

/-- A function in meromorphic normal form that agrees near a point (off it) with an analytic
function is analytic there and takes the same value. -/
private theorem bridge_analyticAt_eq_of_meromorphicNFAt {f g : ℂ → ℂ} {x : ℂ}
    (hf : MeromorphicNFAt f x) (hg : AnalyticAt ℂ g x) (h : f =ᶠ[𝓝[≠] x] g) :
    AnalyticAt ℂ f x ∧ f x = g x := by
  have hfa : AnalyticAt ℂ f x := hf.meromorphicOrderAt_nonneg_iff_analyticAt.mp
    ((meromorphicOrderAt_congr h).symm ▸ hg.meromorphicOrderAt_nonneg)
  refine ⟨hfa, tendsto_nhds_unique (hfa.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    ((hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' h.symm)⟩

/-- Identity theorem for meromorphic functions on a preconnected set. -/
private theorem bridge_eventuallyEq_nhdsNE_of_meromorphicOn {f g : ℂ → ℂ} {U : Set ℂ}
    (hf : MeromorphicOn f U) (hg : MeromorphicOn g U) (hU : IsPreconnected U) {z₀ : ℂ}
    (hz₀ : z₀ ∈ U) (h : f =ᶠ[𝓝 z₀] g) {z : ℂ} (hz : z ∈ U) : f =ᶠ[𝓝[≠] z] g := by
  have he : meromorphicOrderAt (f - g) z₀ = ⊤ := meromorphicOrderAt_eq_top_iff.mpr
    ((h.filter_mono nhdsWithin_le_nhds).mono fun w hw ↦ sub_eq_zero.mpr hw)
  have hz' := (hf.sub hg).meromorphicOrderAt_eq_top_of_isPreconnected hU hz₀ hz he
  exact (meromorphicOrderAt_eq_top_iff.mp hz').mono fun w hw ↦ sub_eq_zero.mp hw

/-- The continued finite L-function agrees off a discrete set with the reciprocal gamma factor
times the continued completed L-function. -/
private theorem bridge_finiteHeckeL_continuation_eventuallyEq (ψ : PontryaginDual C𝔽) {Lf Λ : ℂ → ℂ}
    (hLf : MeromorphicNFOn Lf univ) (hLfs : ∀ s : halfPlane, Lf s = finiteHeckeL ψ s)
    (hΛ : MeromorphicNFOn Λ univ) (hΛs : ∀ s : halfPlane, Λ s = completedHeckeL ψ s) (x : ℂ) :
    Lf =ᶠ[𝓝[≠] x] fun s ↦ (heckeGammaFactor ψ s)⁻¹ * Λ s := by
  have hm : MeromorphicOn (fun s ↦ (heckeGammaFactor ψ s)⁻¹ * Λ s) univ := fun z _ ↦
    ((differentiable_inv_heckeGammaFactor ψ).analyticAt z).meromorphicAt.mul
      (hΛ (mem_univ z)).meromorphicAt
  refine bridge_eventuallyEq_nhdsNE_of_meromorphicOn hLf.meromorphicOn hm isPreconnected_univ
    (mem_univ (2 : ℂ)) ?_ (mem_univ x)
  have hnear : ∀ᶠ z in 𝓝 (2 : ℂ), 1 < z.re :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
  filter_upwards [hnear] with z hz
  have hΓ := heckeGammaFactor_ne_zero_of_re_pos ψ (zero_lt_one.trans hz)
  rw [hLfs ⟨z, hz⟩, hΛs ⟨z, hz⟩]
  change _ = _ * (heckeGammaFactor ψ z * finiteHeckeL ψ ⟨z, hz⟩)
  rw [← mul_assoc, inv_mul_cancel₀ hΓ, one_mul]

/-- If `ψ` is nontrivial on norm-one classes, the continued finite L-function is entire. -/
private theorem bridge_finiteHeckeL_continuation_analyticAt_of_nontrivial (ψ : PontryaginDual C𝔽)
    (hψ : ψ.toMonoidHom.comp (ideleClassNorm F).ker.subtype ≠ 1) {Lf : ℂ → ℂ}
    (hLf : MeromorphicNFOn Lf univ) (hLfs : ∀ s : halfPlane, Lf s = finiteHeckeL ψ s) (s : ℂ) :
    AnalyticAt ℂ Lf s := by
  obtain ⟨Λ, hΛ, hΛs⟩ := completedHeckeL_exists_continuation ψ
  have hent := completedHeckeL_continuation_entire ψ Λ hΛ hΛs hψ
  exact (bridge_analyticAt_eq_of_meromorphicNFAt (hLf (mem_univ s))
    (((differentiable_inv_heckeGammaFactor ψ).mul hent).analyticAt s)
    (bridge_finiteHeckeL_continuation_eventuallyEq ψ hLf hLfs hΛ hΛs s)).1

/-- If `ψ` is trivial on norm-one classes, the continued finite L-function is analytic on the
right half-plane except for a simple pole on the line `Re s = 1`. -/
private theorem bridge_finiteHeckeL_continuation_of_trivial (ψ : PontryaginDual C𝔽)
    (hψ : ψ.toMonoidHom.comp (ideleClassNorm F).ker.subtype = 1) {Lf : ℂ → ℂ}
    (hLf : MeromorphicNFOn Lf univ) (hLfs : ∀ s : halfPlane, Lf s = finiteHeckeL ψ s) :
    ∃ t : ℝ, ideleClassNormTwist ψ 0 = ideleClassNormTwist 1 (-Complex.I * (t : ℂ)) ∧
      meromorphicOrderAt Lf (1 + Complex.I * (t : ℂ)) = -1 ∧
      ∀ s : ℂ, 0 < s.re → s ≠ 1 + Complex.I * (t : ℂ) → AnalyticAt ℂ Lf s := by
  obtain ⟨Λ, hΛ, hΛs⟩ := completedHeckeL_exists_continuation ψ
  obtain ⟨t, ⟨ht, -, hord, han⟩, -⟩ := completedHeckeL_continuation_simplePoles ψ Λ hΛ hΛs hψ
  refine ⟨t, ht, ?_, fun s hs hst ↦ ?_⟩
  · have hΓ : AnalyticAt ℂ (fun s ↦ (heckeGammaFactor ψ s)⁻¹) (1 + Complex.I * (t : ℂ)) :=
      (differentiable_inv_heckeGammaFactor ψ).analyticAt _
    have hre : 0 < (1 + Complex.I * (t : ℂ)).re := by simp
    have hΓ0 : meromorphicOrderAt (fun s ↦ (heckeGammaFactor ψ s)⁻¹) (1 + Complex.I * (t : ℂ)) = 0 :=
      hΓ.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr
        (inv_ne_zero (heckeGammaFactor_ne_zero_of_re_pos ψ hre))
    rw [meromorphicOrderAt_congr (bridge_finiteHeckeL_continuation_eventuallyEq ψ hLf hLfs hΛ hΛs _)]
    change meromorphicOrderAt ((fun s ↦ (heckeGammaFactor ψ s)⁻¹) * Λ) _ = _
    rw [meromorphicOrderAt_mul hΓ.meromorphicAt (hΛ (mem_univ _)).meromorphicAt, hΓ0, hord, zero_add]
  · have hne : s ∈ ({Complex.I * (t : ℂ), 1 + Complex.I * (t : ℂ)}ᶜ : Set ℂ) := by
      simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
      refine ⟨fun h ↦ ?_, hst⟩
      rw [h] at hs
      simp at hs
    exact (bridge_analyticAt_eq_of_meromorphicNFAt (hLf (mem_univ s))
      (((differentiable_inv_heckeGammaFactor ψ).analyticAt s).mul (han s hne))
      (bridge_finiteHeckeL_continuation_eventuallyEq ψ hLf hLfs hΛ hΛs s)).1

/-- The pure norm-twist chart is injective. -/
private theorem bridge_ideleClassNormTwist_one_injective :
    Injective (ideleClassNormTwist (1 : PontryaginDual C𝔽)) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, ⟨σ, hσ, hnorm⟩, _⟩ := ideleGroup_quotient.{_, 0} F
  intro z w he
  let c : ℝ≥0ˣ →ₜ* ℂ := (ideleClassNormTwist (1 : PontryaginDual C𝔽) z).comp ⟨σ, hσ⟩
  let valℝ (u : ℝ≥0ˣ) : ℝ := u.val
  obtain ⟨v, _, hv⟩ := existsUnique_complexPower c
  have hz (u : ℝ≥0ˣ) : c u = (valℝ u : ℂ) ^ z := by
    change 1 * (((ideleClassNorm F (σ u) : ℝ≥0) : ℝ) : ℂ) ^ z = _
    rw [one_mul, show ((ideleClassNorm F (σ u) : ℝ≥0) : ℝ) = valℝ u from congrArg valℝ (hnorm u)]
  have hw (u : ℝ≥0ˣ) : c u = (valℝ u : ℂ) ^ w := by
    change ideleClassNormTwist (1 : PontryaginDual C𝔽) z (σ u) = _
    rw [he]
    change 1 * (((ideleClassNorm F (σ u) : ℝ≥0) : ℝ) : ℂ) ^ w = _
    rw [one_mul, show ((ideleClassNorm F (σ u) : ℝ≥0) : ℝ) = valℝ u from congrArg valℝ (hnorm u)]
  exact (hv z hz).trans (hv w hw).symm

/-- Polynomial growth of the continued finite L-function on the strip `1/2 ≤ Re s ≤ 3/2`
(Lemma B.1.1.2), with explicit constants. -/
private theorem bridge_finiteHeckeL_continuation_strip_bound (ψ : PontryaginDual C𝔽) {Lf : ℂ → ℂ}
    (hLf : MeromorphicNFOn Lf univ) (hLfs : ∀ s : halfPlane, Lf s = finiteHeckeL ψ s) :
    ∃ (C M T : ℝ), 0 ≤ C ∧ 0 ≤ M ∧ ∀ s : ℂ, s.re ∈ Icc (1/2 : ℝ) (3/2) → T ≤ |s.im| →
      ‖Lf s‖ ≤ C * |s.im| ^ M := by
  obtain ⟨M, hM, hO⟩ := finiteHeckeL_continuation_isBigO_rpow ψ Lf hLf hLfs (1/2) (3/2)
    (by norm_num)
  obtain ⟨C, hC⟩ := hO.bound
  have h1 := eventually_inf_principal.mp hC
  obtain ⟨T, hT⟩ := eventually_atTop.mp (eventually_comap.mp h1)
  refine ⟨max C 0, M, T, le_max_right _ _, hM.le, fun s hs hsT ↦ ?_⟩
  have h := hT |s.im| hsT s rfl hs
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)] at h
  exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (abs_nonneg _) _))

/-- Theorem B.6.1.6 with explicit constants: the reciprocal of the continued finite
L-function grows polynomially on `Re s = 1`. -/
private theorem bridge_finiteHeckeL_continuation_inv_bound (ψ : PontryaginDual C𝔽) {Lf : ℂ → ℂ}
    (hLf : MeromorphicNFOn Lf univ) (hLfs : ∀ s : halfPlane, Lf s = finiteHeckeL ψ s) :
    ∃ (C T : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ t : ℝ, T ≤ |t| →
      ‖(Lf ⟨1, t⟩)⁻¹‖ ≤ C * |t| ^ N := by
  obtain ⟨-, N, -, hO⟩ := finiteHeckeL_inv_isBigO_oneLine ψ Lf hLf hLfs
  obtain ⟨C, hC⟩ := hO.bound
  obtain ⟨T, hT⟩ := eventually_atTop.mp (eventually_comap.mp hC)
  refine ⟨max C 0, T, N, le_max_right _ _, fun t ht ↦ ?_⟩
  have h := hT |t| ht t rfl
  rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) _)] at h
  exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (abs_nonneg _) _))

/-- Proposition B.6.1.1: the continued finite L-function has no zero on `Re s = 1` where it is
analytic. -/
private theorem bridge_finiteHeckeL_continuation_ne_zero_oneLine (ψ : PontryaginDual C𝔽) {Lf : ℂ → ℂ}
    (hLf : MeromorphicNFOn Lf univ) (hLfs : ∀ s : halfPlane, Lf s = finiteHeckeL ψ s)
    {s : ℂ} (hs : s.re = 1) (han : AnalyticAt ℂ Lf s) : Lf s ≠ 0 := by
  obtain ⟨A, hA, hF⟩ := finiteHeckeL_zeroFreeRegion
  obtain ⟨B, hB, hzf⟩ := hF F ψ
  have hd : (0 : ℝ) < (Module.finrank ℚ F : ℝ) := by exact_mod_cast Module.finrank_pos
  have hlog : 0 < Real.log (B * (|s.im| + 3)) := by
    apply Real.log_pos
    nlinarith [abs_nonneg s.im]
  have hle : 1 - A / ((Module.finrank ℚ F : ℝ) ^ 4 * Real.log (B * (|s.im| + 3))) ≤ s.re := by
    rw [hs]
    have : 0 < A / ((Module.finrank ℚ F : ℝ) ^ 4 * Real.log (B * (|s.im| + 3))) := by positivity
    linarith
  have hord := hzf Lf hLf hLfs s hle
  have h0 : meromorphicOrderAt Lf s = 0 := le_antisymm hord han.meromorphicOrderAt_nonneg
  exact (hLf (mem_univ s)).meromorphicOrderAt_eq_zero_iff.mp h0

/-- The S-idelic Mellin transform is analytic for `Re w < 1`. -/
private theorem bridge_sIdeleFourierMellin_analyticAt (S : Finset V) (χ : PontryaginDual C𝔽)
    (hω : NormOneCharacterUnramifiedOutside (χ.comp res) S) (h : B(S)) {w : ℂ} (hw : w.re < 1) :
    AnalyticAt ℂ (sIdeleFourierMellin S χ h) w := by
  let hu := bridge_ideleClassNormTwist_inv_mem_unramifiedOutside S χ hω
  let cS := sIdeleRestriction F S ⟨ideleClassNormTwist χ⁻¹ 0, hu 0⟩
  let m := sIdeleQuotientNorm F S
  let hm := (isProperMap_sIdeleQuotientNorm F S).continuous
  have hn (x : SIdeleQuotient F S) : ‖cS x‖ = 1 := by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    change ‖((χ⁻¹ (classOf (sIdeleInsertion F S g)) : Circle) : ℂ) * _ ^ (0 : ℂ)‖ = 1
    simp
  let ψS : PontryaginDual (SIdeleQuotient F S) :=
    { toFun := fun x ↦ ⟨cS x, mem_sphere_zero_iff_norm.mpr (hn x)⟩
      map_one' := Subtype.ext (map_one cS)
      map_mul' := fun x y ↦ Subtype.ext (map_mul cS x y)
      continuous_toFun := cS.continuous.subtype_mk _ }
  have hbase : (⟨Circle.coeHom, continuous_subtype_val⟩ : Circle →ₜ* ℂ).comp ψS = cS := by
    ext1 x
    rfl
  have htwist (z : ℂ) : sIdeleRestriction F S ⟨ideleClassNormTwist χ⁻¹ z, hu z⟩ =
      quasiCharacterNormTwist m hm cS z := by
    ext1 x
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    rw [sIdeleRestriction_mk]
    let y : C𝔽 := classOf (sIdeleInsertion F S g)
    change ((χ⁻¹ y : Circle) : ℂ) * (((ideleClassNorm F y : ℝ≥0) : ℝ) : ℂ) ^ z =
      (((χ⁻¹ y : Circle) : ℂ) * (((ideleClassNorm F y : ℝ≥0) : ℝ) : ℂ) ^ (0 : ℂ)) *
        (((m (QuotientGroup.mk g) : ℝ≥0) : ℝ) : ℂ) ^ z
    simp only [Complex.cpow_zero, mul_one, m, sIdeleQuotientNorm_mk, ← ideleNorm_sIdeleInsertion]
    rfl
  have heq : sIdeleFourierMellin S χ h = fun w ↦ sLocalIdelicZetaIntegral h
      (quasiCharacterNormTwist m hm
        ((⟨Circle.coeHom, continuous_subtype_val⟩ : Circle →ₜ* ℂ).comp ψS) (1 - w)) := by
    funext w
    rw [hbase, ← htwist]
    rfl
  rw [heq]
  have hre : (1 - w) ∈ Complex.re ⁻¹' Ioi (0 : ℝ) := by
    simp only [mem_preimage, Complex.sub_re, Complex.one_re, mem_Ioi]; linarith
  exact (sLocalIdelicZetaIntegral_analyticOn h ψS (1 - w) hre).comp (by fun_prop)

/-- Bounds for `r ^ x` on a compact range of exponents. -/
private theorem bridge_rpow_le_add_of_mem_Icc {r x a b : ℝ} (hr : 0 < r) (hx : x ∈ Icc a b) :
    r ^ x ≤ r ^ a + r ^ b := by
  rcases le_or_gt 1 r with h1 | h1
  · exact (Real.rpow_le_rpow_of_exponent_le h1 hx.2).trans (le_add_of_nonneg_left (by positivity))
  · exact (Real.rpow_le_rpow_of_exponent_ge hr h1.le hx.1).trans
      (le_add_of_nonneg_right (by positivity))

/-- Paper: (11.3.1.3), p. 494. The elementary factor of the arithmetic factor: a constant, the
character at the different idele and the Euler factors at the finite places of `S`. It is entire,
bounded on the strip `|Re w| ≤ 1/2`, nonzero for `Re w < 1`, and its reciprocal is bounded on the
zero line.
Reconstruction: `|q^{1-w}|` and `|1 - χ(π_v) q_v^{w-1}|` are bounded above and below there. -/
private theorem bridgePrefactor_props (S : Finset V) (χ : PontryaginDual C𝔽) {κ a : ℂ} {r : ℝ}
    (hκ : κ ≠ 0) (ha : ‖a‖ = 1) (hr : 0 < r) :
    let pre := fun w : ℂ ↦ κ * (a * (r : ℂ) ^ (1 - w))⁻¹ *
      ∏ v ∈ S, (finiteHeckeEulerFactor χ⁻¹ v (1 - w))⁻¹
    Differentiable ℂ pre ∧ (∀ w : ℂ, w.re < 1 → pre w ≠ 0) ∧
      (∃ K : ℝ, 0 ≤ K ∧ ∀ w : ℂ, |w.re| ≤ 1/2 → ‖pre w‖ ≤ K) ∧
      (∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, ‖(pre ((t : ℂ) * Complex.I))⁻¹‖ ≤ K) := by
  intro pre
  have ha0 : a ≠ 0 := by rintro rfl; simp at ha
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hpow (w : ℂ) : (r : ℂ) ^ (1 - w) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hr0)
  have hnpow (w : ℂ) : ‖(r : ℂ) ^ (1 - w)‖ = r ^ (1 - w).re :=
    Complex.norm_cpow_eq_rpow_re_of_pos hr _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro w
    have h1 : DifferentiableAt ℂ (fun w : ℂ ↦ a * (r : ℂ) ^ (1 - w)) w :=
      (differentiableAt_const _).mul
        ((differentiableAt_const _).sub differentiableAt_id |>.const_cpow (Or.inl hr0))
    have h2 : DifferentiableAt ℂ (fun w : ℂ ↦ ∏ v ∈ S, (finiteHeckeEulerFactor χ⁻¹ v (1 - w))⁻¹) w := by
      apply DifferentiableAt.fun_finsetProd
      intro v _
      exact ((bridge_differentiable_finiteHeckeEulerFactor_inv χ⁻¹ v) (1 - w)).comp w
        ((differentiableAt_const _).sub differentiableAt_id)
    exact ((differentiableAt_const κ).mul (h1.inv (mul_ne_zero ha0 (hpow w)))).mul h2
  · intro w hw
    refine mul_ne_zero (mul_ne_zero hκ (inv_ne_zero (mul_ne_zero ha0 (hpow w))))
      (Finset.prod_ne_zero_iff.mpr fun v _ ↦ inv_ne_zero
        (bridge_finiteHeckeEulerFactor_ne_zero_of_re_pos χ⁻¹ v ?_))
    simp only [Complex.sub_re, Complex.one_re]; linarith
  · refine ⟨‖κ‖ * (r ^ (-(3/2 : ℝ)) + r ^ (-(1/2 : ℝ))) * 2 ^ S.card, by positivity, fun w hw ↦ ?_⟩
    have hre : (1 - w).re ∈ Icc (1/2 : ℝ) (3/2) := by
      simp only [Complex.sub_re, Complex.one_re, mem_Icc]
      constructor <;> linarith [abs_le.mp hw]
    have hx : ‖(a * (r : ℂ) ^ (1 - w))⁻¹‖ ≤ r ^ (-(3/2 : ℝ)) + r ^ (-(1/2 : ℝ)) := by
      rw [norm_inv, norm_mul, ha, one_mul, hnpow, ← Real.rpow_neg hr.le]
      exact bridge_rpow_le_add_of_mem_Icc hr ⟨by linarith [hre.2], by linarith [hre.1]⟩
    have hE : ‖∏ v ∈ S, (finiteHeckeEulerFactor χ⁻¹ v (1 - w))⁻¹‖ ≤ 2 ^ S.card := by
      rw [norm_prod]
      calc ∏ v ∈ S, ‖(finiteHeckeEulerFactor χ⁻¹ v (1 - w))⁻¹‖ ≤ ∏ _v ∈ S, (2 : ℝ) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun v _ ↦
              (bridge_norm_finiteHeckeEulerFactor_inv_bounds χ⁻¹ v (by norm_num : (0 : ℝ) < 1/2)
                hre.1).2
        _ = 2 ^ S.card := Finset.prod_const _
    calc ‖pre w‖ = ‖κ‖ * ‖(a * (r : ℂ) ^ (1 - w))⁻¹‖ *
          ‖∏ v ∈ S, (finiteHeckeEulerFactor χ⁻¹ v (1 - w))⁻¹‖ := by
          simp only [pre, norm_mul]
      _ ≤ _ := by gcongr
  · refine ⟨‖κ‖⁻¹ * r * 2 ^ S.card, by positivity, fun t ↦ ?_⟩
    have hre : (1 - (t : ℂ) * Complex.I).re = 1 := by simp
    have hE (v : V) : ‖finiteHeckeEulerFactor χ⁻¹ v (1 - (t : ℂ) * Complex.I)‖ ≤ 2 := by
      have h := (bridge_norm_finiteHeckeEulerFactor_inv_bounds χ⁻¹ v (by norm_num : (0 : ℝ) < 1)
        hre.ge).1
      rw [Real.rpow_neg_one, norm_inv] at h
      have hpos : 0 < ‖finiteHeckeEulerFactor χ⁻¹ v (1 - (t : ℂ) * Complex.I)‖ :=
        norm_pos_iff.mpr (bridge_finiteHeckeEulerFactor_ne_zero_of_re_pos χ⁻¹ v (by rw [hre]; norm_num))
      have h2 := (le_inv_comm₀ (by norm_num) hpos).mp (by linarith : (1/2 : ℝ) ≤ _)
      linarith [show ((1 : ℝ) / 2)⁻¹ = 2 by norm_num]
    have hprod : (∏ v ∈ S, (finiteHeckeEulerFactor χ⁻¹ v (1 - (t : ℂ) * Complex.I))⁻¹)⁻¹ =
        ∏ v ∈ S, finiteHeckeEulerFactor χ⁻¹ v (1 - (t : ℂ) * Complex.I) := by
      rw [Finset.prod_inv_distrib, inv_inv]
    have hP : ‖∏ v ∈ S, finiteHeckeEulerFactor χ⁻¹ v (1 - (t : ℂ) * Complex.I)‖ ≤ 2 ^ S.card := by
      rw [norm_prod]
      calc ∏ v ∈ S, ‖finiteHeckeEulerFactor χ⁻¹ v (1 - (t : ℂ) * Complex.I)‖ ≤ ∏ _v ∈ S, (2 : ℝ) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun v _ ↦ hE v
        _ = 2 ^ S.card := Finset.prod_const _
    calc ‖(pre ((t : ℂ) * Complex.I))⁻¹‖ = ‖κ‖⁻¹ * r *
          ‖∏ v ∈ S, finiteHeckeEulerFactor χ⁻¹ v (1 - (t : ℂ) * Complex.I)‖ := by
          simp only [pre, mul_inv, inv_inv, hprod, norm_mul, norm_inv, ha, one_mul, hnpow, hre,
            Real.rpow_one]
      _ ≤ _ := by gcongr

/-- A real power of `|x|` is bounded by the next integer power of `1 + |x|`. -/
private theorem bridge_abs_rpow_le_one_add_pow_ceil (x : ℝ) {M : ℝ} (hM : 0 ≤ M) :
    |x| ^ M ≤ (1 + |x|) ^ ⌈M⌉₊ := by
  calc |x| ^ M ≤ (1 + |x|) ^ M :=
        Real.rpow_le_rpow (abs_nonneg _) (by linarith [abs_nonneg x]) hM
    _ ≤ (1 + |x|) ^ (⌈M⌉₊ : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg x]) (Nat.le_ceil M)
    _ = (1 + |x|) ^ ⌈M⌉₊ := Real.rpow_natCast _ _

/-- The arithmetic factor `pre(w) L(1 - w)` is analytic on the strip away from `P`. -/
private theorem bridgeFactor_analyticAt {pre Lf : ℂ → ℂ} {P : Finset ℂ}
    (hpre : Differentiable ℂ pre)
    (hLan : ∀ w : ℂ, |w.re| < 1/2 → w ∉ P → AnalyticAt ℂ Lf (1 - w))
    {w : ℂ} (hw : |w.re| < 1/2) (hwP : w ∉ P) :
    AnalyticAt ℂ (fun w ↦ pre w * Lf (1 - w)) w :=
  (hpre.analyticAt w).mul ((hLan w hw hwP).comp (by fun_prop))

/-- Polynomial bound for the arithmetic factor on the strip `|Re w| ≤ 1/4`, at distance at
least `1/2` from `P`. -/
private theorem bridgeFactor_strip_bound {pre Lf : ℂ → ℂ} {P : Finset ℂ}
    (hpre : Differentiable ℂ pre) (hpreK : ∃ K : ℝ, 0 ≤ K ∧ ∀ w : ℂ, |w.re| ≤ 1/2 → ‖pre w‖ ≤ K)
    (hLan : ∀ w : ℂ, |w.re| < 1/2 → w ∉ P → AnalyticAt ℂ Lf (1 - w))
    (hLS : ∃ (C M T : ℝ), 0 ≤ C ∧ 0 ≤ M ∧ ∀ s : ℂ, s.re ∈ Icc (1/2 : ℝ) (3/2) → T ≤ |s.im| →
      ‖Lf s‖ ≤ C * |s.im| ^ M) :
    ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ w : ℂ, |w.re| ≤ 1/4 → (∀ p ∈ P, 1/2 ≤ ‖w - p‖) →
      ‖pre w * Lf (1 - w)‖ ≤ C * (1 + |w.im|) ^ N := by
  obtain ⟨K, hK0, hK⟩ := hpreK
  obtain ⟨C, M, T, hC, hM, hLS⟩ := hLS
  let G := fun w ↦ pre w * Lf (1 - w)
  let R : Set ℂ := {w | |w.re| ≤ 1/4} ∩ {w | |w.im| ≤ T} ∩ ⋂ p ∈ P, {w | 1/2 ≤ ‖w - p‖}
  have hRc : IsCompact R := by
    apply Metric.isCompact_of_isClosed_isBounded
    · refine ((isClosed_le (continuous_abs.comp Complex.continuous_re) continuous_const).inter
        (isClosed_le (continuous_abs.comp Complex.continuous_im) continuous_const)).inter
        (isClosed_biInter fun p _ ↦ isClosed_le continuous_const
          (continuous_norm.comp (continuous_id.sub continuous_const)))
    · refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 1/4 + |T|)).subset ?_
      intro w hw
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (Complex.norm_le_abs_re_add_abs_im w).trans
        (add_le_add hw.1.1 (hw.1.2.trans (le_abs_self T)))
  have hGc : ContinuousOn G R := fun w hw ↦ by
    have hwP : w ∉ P := fun h ↦ by
      have := (mem_iInter₂.mp hw.2) w h
      simp only [mem_ofPred_eq, sub_self, norm_zero] at this
      linarith
    have hre : |w.re| ≤ 1/4 := hw.1.1
    exact (bridgeFactor_analyticAt hpre hLan (by linarith) hwP).continuousAt.continuousWithinAt
  obtain ⟨B, hB⟩ := hRc.exists_bound_of_continuousOn hGc
  refine ⟨max B 0 + K * C, ⌈M⌉₊, by positivity, fun w hw hwP ↦ ?_⟩
  have hpow : 1 ≤ (1 + |w.im|) ^ ⌈M⌉₊ := one_le_pow₀ (by linarith [abs_nonneg w.im])
  rcases le_total |w.im| T with hT | hT
  · have h := hB w ⟨⟨hw, hT⟩, mem_iInter₂.mpr fun p hp ↦ hwP p hp⟩
    calc ‖G w‖ ≤ max B 0 := h.trans (le_max_left _ _)
      _ ≤ max B 0 * (1 + |w.im|) ^ ⌈M⌉₊ := le_mul_of_one_le_right (le_max_right _ _) hpow
      _ ≤ _ := by gcongr; linarith [mul_nonneg hK0 hC]
  · have hs : (1 - w).re ∈ Icc (1/2 : ℝ) (3/2) := by
      simp only [Complex.sub_re, Complex.one_re, mem_Icc]
      constructor <;> linarith [abs_le.mp hw]
    have him : |(1 - w).im| = |w.im| := by simp
    have hL := hLS (1 - w) hs (him ▸ hT)
    rw [him] at hL
    calc ‖G w‖ = ‖pre w‖ * ‖Lf (1 - w)‖ := norm_mul _ _
      _ ≤ K * (C * |w.im| ^ M) := mul_le_mul (hK w (by linarith)) hL (norm_nonneg _) hK0
      _ ≤ K * (C * (1 + |w.im|) ^ ⌈M⌉₊) := by
          gcongr; exact bridge_abs_rpow_le_one_add_pow_ceil w.im hM
      _ ≤ _ := by
          rw [← mul_assoc]
          gcongr
          linarith [le_max_right B 0]

/-- Cauchy estimates: polynomial bounds for every derivative of the arithmetic factor on the zero
line at distance at least one from `P`. -/
private theorem bridgeFactor_jet_bound {pre Lf : ℂ → ℂ} {P : Finset ℂ}
    (hpre : Differentiable ℂ pre)
    (hLan : ∀ w : ℂ, |w.re| < 1/2 → w ∉ P → AnalyticAt ℂ Lf (1 - w))
    (hstrip : ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ w : ℂ, |w.re| ≤ 1/4 → (∀ p ∈ P, 1/2 ≤ ‖w - p‖) →
      ‖pre w * Lf (1 - w)‖ ≤ C * (1 + |w.im|) ^ N) (k : ℕ) :
    ∃ (C : ℝ) (N : ℕ), ∀ t : ℝ, (∀ p ∈ P, 1 ≤ ‖(t : ℂ) * Complex.I - p‖) →
      ‖iteratedDeriv k (fun w ↦ pre w * Lf (1 - w)) ((t : ℂ) * Complex.I)‖ ≤
        C * (1 + |t|) ^ N := by
  obtain ⟨C, N, hC, hb⟩ := hstrip
  refine ⟨k.factorial * (C * 2 ^ N) / (1/4 : ℝ) ^ k, N, fun t ht ↦ ?_⟩
  let c : ℂ := (t : ℂ) * Complex.I
  have hball (z : ℂ) (hz : z ∈ Metric.closedBall c (1/4)) :
      |z.re| ≤ 1/4 ∧ (∀ p ∈ P, 1/2 ≤ ‖z - p‖) ∧ |z.im| ≤ |t| + 1/4 := by
    have hd : ‖z - c‖ ≤ 1/4 := mem_closedBall_iff_norm.mp hz
    have hre : z.re = (z - c).re := by simp [c]
    have him : z.im = t + (z - c).im := by simp [c]
    refine ⟨hre ▸ (Complex.abs_re_le_norm _).trans hd, fun p hp ↦ ?_, ?_⟩
    · have h1 := ht p hp
      have h2 : ‖c - p‖ ≤ ‖z - p‖ + ‖z - c‖ := by
        calc ‖c - p‖ = ‖(z - p) - (z - c)‖ := by ring_nf
          _ ≤ _ := norm_sub_le _ _
      change 1 ≤ ‖c - p‖ at h1
      linarith
    · rw [him]
      exact (abs_add_le _ _).trans (add_le_add le_rfl ((Complex.abs_im_le_norm _).trans hd))
  have hdiff : DifferentiableOn ℂ (fun w ↦ pre w * Lf (1 - w)) (Metric.closedBall c (1/4)) :=
    fun z hz ↦ by
      obtain ⟨h1, h2, -⟩ := hball z hz
      have hzP : z ∉ P := fun h ↦ by
        have := h2 z h
        simp only [sub_self, norm_zero] at this
        linarith
      exact (bridgeFactor_analyticAt hpre hLan (by linarith) hzP).differentiableAt.differentiableWithinAt
  have hcirc (z : ℂ) (hz : z ∈ Metric.sphere c (1/4)) :
      ‖pre z * Lf (1 - z)‖ ≤ C * 2 ^ N * (1 + |t|) ^ N := by
    obtain ⟨h1, h2, h3⟩ := hball z (Metric.sphere_subset_closedBall hz)
    calc ‖pre z * Lf (1 - z)‖ ≤ C * (1 + |z.im|) ^ N := hb z h1 h2
      _ ≤ C * (2 * (1 + |t|)) ^ N := by
          gcongr
          linarith [abs_nonneg t]
      _ = _ := by rw [mul_pow]; ring
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k (by norm_num : (0 : ℝ) < 1/4)
    (hdiff.diffContOnCl_ball subset_rfl) hcirc
  calc _ ≤ _ := h
    _ = _ := by ring

/-- The arithmetic factor does not vanish on the zero line away from `P`. -/
private theorem bridgeFactor_ne_zero {pre Lf : ℂ → ℂ} {P : Finset ℂ}
    (hpre0 : ∀ w : ℂ, w.re < 1 → pre w ≠ 0)
    (hLan : ∀ w : ℂ, |w.re| < 1/2 → w ∉ P → AnalyticAt ℂ Lf (1 - w))
    (hLZ : ∀ s : ℂ, s.re = 1 → AnalyticAt ℂ Lf s → Lf s ≠ 0)
    (t : ℝ) (ht : (t : ℂ) * Complex.I ∉ P) :
    pre ((t : ℂ) * Complex.I) * Lf (1 - (t : ℂ) * Complex.I) ≠ 0 :=
  mul_ne_zero (hpre0 _ (by simp)) (hLZ _ (by simp) (hLan _ (by simp) ht))

/-- Polynomial bound for the reciprocal of the arithmetic factor on the zero line at distance at
least one from `P`. -/
private theorem bridgeFactor_inv_bound {pre Lf : ℂ → ℂ} {P : Finset ℂ}
    (hpre : Differentiable ℂ pre) (hpre0 : ∀ w : ℂ, w.re < 1 → pre w ≠ 0)
    (hpreI : ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, ‖(pre ((t : ℂ) * Complex.I))⁻¹‖ ≤ K)
    (hLan : ∀ w : ℂ, |w.re| < 1/2 → w ∉ P → AnalyticAt ℂ Lf (1 - w))
    (hLZ : ∀ s : ℂ, s.re = 1 → AnalyticAt ℂ Lf s → Lf s ≠ 0)
    (hLI : ∃ (C T : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ t : ℝ, T ≤ |t| → ‖(Lf ⟨1, t⟩)⁻¹‖ ≤ C * |t| ^ N) :
    ∃ (C : ℝ) (N : ℕ), ∀ t : ℝ, (∀ p ∈ P, 1 ≤ ‖(t : ℂ) * Complex.I - p‖) →
      ‖(pre ((t : ℂ) * Complex.I) * Lf (1 - (t : ℂ) * Complex.I))⁻¹‖ ≤ C * (1 + |t|) ^ N := by
  obtain ⟨K, hK0, hK⟩ := hpreI
  obtain ⟨C, T, N, hC, hLI⟩ := hLI
  let φ := fun t : ℝ ↦ (pre ((t : ℂ) * Complex.I) * Lf (1 - (t : ℂ) * Complex.I))⁻¹
  let R : Set ℝ := {t | |t| ≤ T} ∩ ⋂ p ∈ P, {t | 1 ≤ ‖(t : ℂ) * Complex.I - p‖}
  have hgood {t : ℝ} (ht : ∀ p ∈ P, 1 ≤ ‖(t : ℂ) * Complex.I - p‖) : (t : ℂ) * Complex.I ∉ P :=
    fun h ↦ by
      have := ht _ h
      simp only [sub_self, norm_zero] at this
      linarith
  have hRc : IsCompact R := by
    apply Metric.isCompact_of_isClosed_isBounded
    · exact (isClosed_le continuous_abs continuous_const).inter
        (isClosed_biInter fun p _ ↦ isClosed_le continuous_const (continuous_norm.comp
          ((Complex.continuous_ofReal.mul continuous_const).sub continuous_const)))
    · refine (Metric.isBounded_closedBall (x := (0 : ℝ)) (r := |T|)).subset fun t ht ↦ ?_
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
      exact ht.1.trans (le_abs_self T)
  have hφc : ContinuousOn φ R := fun t ht ↦ by
    have hgt := hgood (fun p hp ↦ (mem_iInter₂.mp ht.2) p hp)
    have ha := bridgeFactor_analyticAt hpre hLan (w := (t : ℂ) * Complex.I) (by simp) hgt
    have hc : ContinuousAt (fun t : ℝ ↦ pre ((t : ℂ) * Complex.I) * Lf (1 - (t : ℂ) * Complex.I)) t :=
      ha.continuousAt.comp (f := fun t : ℝ ↦ (t : ℂ) * Complex.I) (by fun_prop)
    exact (hc.inv₀ (bridgeFactor_ne_zero hpre0 hLan hLZ t hgt)).continuousWithinAt
  obtain ⟨B, hB⟩ := hRc.exists_bound_of_continuousOn hφc
  refine ⟨max B 0 + K * C, N, fun t ht ↦ ?_⟩
  have hpow : 1 ≤ (1 + |t|) ^ N := one_le_pow₀ (by linarith [abs_nonneg t])
  rcases le_total |t| T with hT | hT
  · have h := hB t ⟨hT, mem_iInter₂.mpr fun p hp ↦ ht p hp⟩
    calc ‖φ t‖ ≤ max B 0 := h.trans (le_max_left _ _)
      _ ≤ max B 0 * (1 + |t|) ^ N := le_mul_of_one_le_right (le_max_right _ _) hpow
      _ ≤ _ := by gcongr; linarith [mul_nonneg hK0 hC]
  · have h1 : (1 - (t : ℂ) * Complex.I) = ⟨1, -t⟩ := by apply Complex.ext <;> simp
    have hL := hLI (-t) (by rwa [abs_neg])
    rw [abs_neg, ← h1] at hL
    calc ‖φ t‖ = ‖(pre ((t : ℂ) * Complex.I))⁻¹‖ * ‖(Lf (1 - (t : ℂ) * Complex.I))⁻¹‖ := by
          simp only [φ, mul_inv, norm_mul]
      _ ≤ K * (C * |t| ^ N) := mul_le_mul (hK t) hL (norm_nonneg _) hK0
      _ ≤ K * (C * (1 + |t|) ^ N) := by
          gcongr; linarith [abs_nonneg t]
      _ ≤ _ := by
          rw [← mul_assoc]
          gcongr
          linarith [le_max_right B 0]

/-- Paper: (11.3.1.3), p. 494. Analytic continuation of the Tate factorization from the left
half-plane to the strip `|Re w| < 1/2` away from the poles of the arithmetic factor.
Reconstruction: both sides are meromorphic on `Re w < 1/2`; the left side is in meromorphic
normal form and the right side is analytic at the point. -/
private theorem bridgeFactor_zeta_eq (S : Finset V) (χ : PontryaginDual C𝔽)
    (hω : NormOneCharacterUnramifiedOutside (χ.comp res) S) {pre Lf : ℂ → ℂ} {P : Finset ℂ}
    (hpre : Differentiable ℂ pre) (hLf : MeromorphicNFOn Lf univ)
    (hLan : ∀ w : ℂ, |w.re| < 1/2 → w ∉ P → AnalyticAt ℂ Lf (1 - w))
    (hleft : ∀ (h : B(S)) (w : ℂ), w.re < 0 →
      globalIdelicZFunction (boxTestOfFourier S h) (ideleClassNormTwist χ w) =
        sIdeleFourierMellin S χ h w * (pre w * Lf (1 - w)))
    (h : B(S)) {w : ℂ} (hw : |w.re| < 1/2) (hwP : w ∉ P) :
    globalIdelicZFunction (boxTestOfFourier S h) (ideleClassNormTwist χ w) =
      sIdeleFourierMellin S χ h w * (pre w * Lf (1 - w)) := by
  let U : Set ℂ := {w | w.re < 1/2}
  have hU : IsPreconnected U := (convex_halfSpace_re_lt (1/2 : ℝ)).isPreconnected
  have hZ := globalIdelicZFunction_meromorphic (boxTestOfFourier S h) χ
  have hR : MeromorphicOn (fun w ↦ sIdeleFourierMellin S χ h w * (pre w * Lf (1 - w))) U :=
    fun z hz ↦ (bridge_sIdeleFourierMellin_analyticAt S χ hω h (by linarith [show z.re < 1/2 from hz])
      ).meromorphicAt.mul ((hpre.analyticAt z).meromorphicAt.mul
        ((hLf (mem_univ (1 - z))).meromorphicAt.comp_analyticAt (by fun_prop)))
  have hnear : ∀ᶠ z in 𝓝 (-1 : ℂ), z.re < 0 :=
    (isOpen_lt Complex.continuous_re continuous_const).mem_nhds (by norm_num)
  have hev := bridge_eventuallyEq_nhdsNE_of_meromorphicOn (hZ.meromorphicOn.mono_set (subset_univ U)) hR hU
    (show (-1 : ℂ) ∈ U by simp [U]; norm_num) (hnear.mono fun z hz ↦ hleft h z hz)
    (show w ∈ U by simp only [U, mem_ofPred_eq]; linarith [le_abs_self w.re])
  exact (bridge_analyticAt_eq_of_meromorphicNFAt (hZ (mem_univ w))
    ((bridge_sIdeleFourierMellin_analyticAt S χ hω h (by linarith [le_abs_self w.re])).mul
      (bridgeFactor_analyticAt hpre hLan hw hwP)) hev).2

/-- In the first case of the dichotomy the continued finite L-function of `χ⁻¹` has a simple
pole at `1 - τ i` and is analytic elsewhere near the line `Re s = 1`. -/
private theorem bridge_pole_data (χ : PontryaginDual C𝔽) (τ : ℝ)
    (hτ : ideleClassNormTwist χ ((τ : ℂ) * Complex.I) = 1) {Lf : ℂ → ℂ}
    (hLf : MeromorphicNFOn Lf univ) (hLfs : ∀ s : halfPlane, Lf s = finiteHeckeL χ⁻¹ s) :
    meromorphicOrderAt Lf (1 - (τ : ℂ) * Complex.I) = -1 ∧
      ∀ w : ℂ, |w.re| < 1/2 → w ∉ ({(τ : ℂ) * Complex.I} : Finset ℂ) →
        AnalyticAt ℂ Lf (1 - w) := by
  have hval (g : C𝔽) : (χ g : ℂ) * (((ideleClassNorm F g : ℝ≥0) : ℝ) : ℂ) ^
      ((τ : ℂ) * Complex.I) = 1 := DFunLike.congr_fun hτ g
  have htriv : (χ⁻¹).toMonoidHom.comp (ideleClassNorm F).ker.subtype = 1 := by
    refine MonoidHom.ext fun g ↦ ?_
    have h := hval g.val
    rw [show ideleClassNorm F g.val = 1 from MonoidHom.mem_ker.mp g.property] at h
    simp only [Units.val_one, NNReal.coe_one, Complex.ofReal_one, Complex.one_cpow,
      mul_one] at h
    have hχ1 : χ g.val = 1 := Circle.ext (by simpa using h)
    change (χ⁻¹) g.val = 1
    rw [show (χ⁻¹) g.val = (χ g.val)⁻¹ from rfl, hχ1, inv_one]
  obtain ⟨t, ht, hord, han⟩ := bridge_finiteHeckeL_continuation_of_trivial χ⁻¹ htriv hLf hLfs
  have htw : ideleClassNormTwist χ⁻¹ 0 = ideleClassNormTwist 1 ((τ : ℂ) * Complex.I) := by
    ext1 g
    change (((χ g)⁻¹ : Circle) : ℂ) * (((ideleClassNorm F g : ℝ≥0) : ℝ) : ℂ) ^ (0 : ℂ) =
      (1 : ℂ) * (((ideleClassNorm F g : ℝ≥0) : ℝ) : ℂ) ^ ((τ : ℂ) * Complex.I)
    rw [Complex.cpow_zero, mul_one, one_mul, Circle.coe_inv]
    exact inv_eq_of_mul_eq_one_right (hval g)
  have hinj : -Complex.I * (t : ℂ) = (τ : ℂ) * Complex.I :=
    bridge_ideleClassNormTwist_one_injective (ht.symm.trans htw)
  have hpt : 1 + Complex.I * (t : ℂ) = 1 - (τ : ℂ) * Complex.I := by
    linear_combination -hinj
  refine ⟨hpt ▸ hord, fun w hw hwP ↦ han (1 - w) ?_ ?_⟩
  · simp only [Complex.sub_re, Complex.one_re]; linarith [le_abs_self w.re]
  · rw [hpt]
    intro h
    exact hwP (Finset.mem_singleton.mpr (sub_right_injective h))

/-- A simple pole of the continued L-function at `1 - p` is a simple pole of the arithmetic
factor at `p`, with nonzero residue. -/
private theorem bridgeFactor_simplePole {pre Lf : ℂ → ℂ} (hpre : Differentiable ℂ pre)
    (hpre0 : ∀ w : ℂ, w.re < 1 → pre w ≠ 0) (hLf : MeromorphicNFOn Lf univ) {p : ℂ}
    (hp : p.re = 0) (hord : meromorphicOrderAt Lf (1 - p) = -1) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g p ∧ g p ≠ 0 ∧
      ∀ᶠ w in 𝓝[≠] p, pre w * Lf (1 - w) = g w / (w - p) := by
  obtain ⟨g₀, hg₀a, hg₀0, hg₀e⟩ :=
    (meromorphicOrderAt_eq_int_iff (hLf (mem_univ _)).meromorphicAt).mp hord
  have htend : Tendsto (fun w : ℂ ↦ 1 - w) (𝓝[≠] p) (𝓝[≠] (1 - p)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨((continuous_const.sub continuous_id).tendsto p).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact fun he ↦ hw (sub_right_injective he)
  refine ⟨fun w ↦ -(pre w * g₀ (1 - w)), ((hpre.analyticAt p).mul
    (hg₀a.comp (f := fun w : ℂ ↦ 1 - w) (by fun_prop))).neg,
    neg_ne_zero.mpr (mul_ne_zero (hpre0 p (by rw [hp]; norm_num)) hg₀0), ?_⟩
  filter_upwards [htend.eventually hg₀e, self_mem_nhdsWithin] with w hw hwp
  have hwp' : w - p ≠ 0 := sub_ne_zero.mpr hwp
  have hpw : 1 - w - (1 - p) = -(w - p) := by ring
  rw [hw, hpw, zpow_neg_one, smul_eq_mul]
  field_simp

/-- Paper: Theorem 3.2.2.1(1)(a), p. 124, at a pole on the zero line. If `χ |·|^p` is trivial, the
residue of the global Z-function of a box test at `p` is the S-idelic Mellin transform at `p` times
the residue of the arithmetic factor, and also minus the class volume times the Fourier transform
of `h` at zero.
Reconstruction: compare the two residues. -/
private theorem bridgeFactor_polar_compat (S : Finset V) (χ : PontryaginDual C𝔽)
    (hω : NormOneCharacterUnramifiedOutside (χ.comp res) S) {pre Lf : ℂ → ℂ} {P : Finset ℂ}
    {p : ℂ} (hpP : P = {p}) (hpre : p.re = 0)
    (hχp : ideleClassNormTwist χ p = 1)
    (hzeta : ∀ (h : B(S)) (w : ℂ), |w.re| < 1/2 → w ∉ P →
      globalIdelicZFunction (boxTestOfFourier S h) (ideleClassNormTwist χ w) =
        sIdeleFourierMellin S χ h w * (pre w * Lf (1 - w)))
    {g : ℂ → ℂ} (hga : AnalyticAt ℂ g p) (hg0 : g p ≠ 0)
    (hge : ∀ᶠ w in 𝓝[≠] p, pre w * Lf (1 - w) = g w / (w - p)) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ h : B(S), sAdeleSchwartzFourier h zeroₛ = c * sIdeleFourierMellin S χ h p := by
  let vol : ℂ := ((normOneIdeleClassTamagawaMeasure F univ).toReal : ℂ)
  have hvol : vol ≠ 0 := normOneIdeleClassTamagawaMeasure_univ_toReal_ne_zero
  refine ⟨-g p / vol, div_ne_zero (neg_ne_zero.mpr hg0) hvol, fun h ↦ ?_⟩
  let f := boxTestOfFourier S h
  have h0 : ideleClassNormTwist χ p = ideleClassNormTwist 1 0 := by
    rw [hχp]
    ext1 g
    change (1 : ℂ) = (1 : ℂ) * _ ^ (0 : ℂ)
    simp
  have htw (w : ℂ) : ideleClassNormTwist χ w = ideleClassNormTwist 1 (w - p) := by
    simpa using ideleClassNormTwist_add_of_eq h0 (w - p)
  have hshift : Tendsto (fun w : ℂ ↦ w - p) (𝓝[≠] p) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · have := ((continuous_sub_right p).tendsto p).mono_left (nhdsWithin_le_nhds (s := {p}ᶜ))
      rwa [sub_self] at this
    · filter_upwards [self_mem_nhdsWithin] with w hw
      exact sub_ne_zero.mpr hw
  have h1 := (globalIdelicZFunction_residue_zero f).comp hshift
  have hM := bridge_sIdeleFourierMellin_analyticAt S χ hω h (w := p) (by rw [hpre]; norm_num)
  have h2 : Tendsto (fun w ↦ sIdeleFourierMellin S χ h w * g w) (𝓝[≠] p)
      (𝓝 (sIdeleFourierMellin S χ h p * g p)) :=
    ((hM.continuousAt.mul hga.continuousAt).tendsto).mono_left nhdsWithin_le_nhds
  have hstrip : ∀ᶠ w in 𝓝[≠] p, |w.re| < 1/2 := by
    have : ∀ᶠ w in 𝓝 p, |w.re| < 1/2 :=
      (isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const).mem_nhds
        (show |p.re| < 1/2 by rw [hpre]; norm_num)
    exact this.filter_mono nhdsWithin_le_nhds
  have heq : (fun w ↦ sIdeleFourierMellin S χ h w * g w) =ᶠ[𝓝[≠] p]
      ((fun s ↦ s * globalIdelicZFunction f (ideleClassNormTwist 1 s)) ∘ fun w ↦ w - p) := by
    filter_upwards [hge, hstrip, self_mem_nhdsWithin] with w hw hws hwp
    have hwP : w ∉ P := by rw [hpP]; simpa using hwp
    have hwp' : w - p ≠ 0 := sub_ne_zero.mpr hwp
    simp only [Function.comp_apply]
    rw [← htw, hzeta h w hws hwP, hw]
    field_simp
  have hlim := tendsto_nhds_unique h1 (h2.congr' heq)
  have hf0 : f (Multiplicative.ofAdd 0) = sAdeleSchwartzFourier h zeroₛ :=
    bridge_boxTestOfFourier_apply_zero S h
  rw [hf0] at hlim
  have hlim' : -vol * sAdeleSchwartzFourier h zeroₛ = sIdeleFourierMellin S χ h p * g p := hlim
  rw [div_mul_eq_mul_div, eq_div_iff hvol]
  linear_combination -hlim'

/-- Assembly of the bridge from the arithmetic factor `pre(w) L(1 - w)` and its analytic data. -/
private theorem orbitalLiftBridge_of_factor (S : Finset V) (χ : PontryaginDual C𝔽)
    (hω : NormOneCharacterUnramifiedOutside (χ.comp res) S) {pre Lf : ℂ → ℂ} (P : Finset ℂ)
    (hpre : Differentiable ℂ pre) (hpre0 : ∀ w : ℂ, w.re < 1 → pre w ≠ 0)
    (hpreK : ∃ K : ℝ, 0 ≤ K ∧ ∀ w : ℂ, |w.re| ≤ 1/2 → ‖pre w‖ ≤ K)
    (hpreI : ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, ‖(pre ((t : ℂ) * Complex.I))⁻¹‖ ≤ K)
    (hLf : MeromorphicNFOn Lf univ)
    (hLS : ∃ (C M T : ℝ), 0 ≤ C ∧ 0 ≤ M ∧ ∀ s : ℂ, s.re ∈ Icc (1/2 : ℝ) (3/2) → T ≤ |s.im| →
      ‖Lf s‖ ≤ C * |s.im| ^ M)
    (hLI : ∃ (C T : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ t : ℝ, T ≤ |t| → ‖(Lf ⟨1, t⟩)⁻¹‖ ≤ C * |t| ^ N)
    (hLZ : ∀ s : ℂ, s.re = 1 → AnalyticAt ℂ Lf s → Lf s ≠ 0)
    (hPre : ∀ p ∈ P, p.re = 0)
    (hLan : ∀ w : ℂ, |w.re| < 1/2 → w ∉ P → AnalyticAt ℂ Lf (1 - w))
    (hleft : ∀ (h : B(S)) (w : ℂ), w.re < 0 →
      globalIdelicZFunction (boxTestOfFourier S h) (ideleClassNormTwist χ w) =
        sIdeleFourierMellin S χ h w * (pre w * Lf (1 - w)))
    (hpole : ∀ p ∈ P, ∃ g : ℂ → ℂ, AnalyticAt ℂ g p ∧ g p ≠ 0 ∧
      ∀ᶠ w in 𝓝[≠] p, pre w * Lf (1 - w) = g w / (w - p))
    (hpolar : ∀ p ∈ P, ∃ c : ℂ, c ≠ 0 ∧ ∀ h : B(S), IsUnitSupported S h →
      sAdeleSchwartzFourier h zeroₛ = c * sIdeleFourierMellin S χ h p)
    (hcorr : P = ∅ → ∃ h₁ : B(S), IsUnitSupported S h₁ ∧
      (∀ w, sIdeleFourierMellin S χ h₁ w = 0) ∧ sAdeleSchwartzFourier h₁ zeroₛ ≠ 0) :
    Nonempty (OrbitalLiftBridge S χ) :=
  ⟨{ G := fun w ↦ pre w * Lf (1 - w)
     P := P
     re_eq_zero := hPre
     analyticAt := fun _ hw hwP ↦ bridgeFactor_analyticAt hpre hLan hw hwP
     simplePole := hpole
     ne_zero := fun t ht ↦ bridgeFactor_ne_zero hpre0 hLan hLZ t ht
     jet_bound := bridgeFactor_jet_bound hpre hLan (bridgeFactor_strip_bound hpre hpreK hLan hLS)
     inv_bound := bridgeFactor_inv_bound hpre hpre0 hpreI hLan hLZ hLI
     zeta_eq := fun h _ _ hw hwP ↦ bridgeFactor_zeta_eq S χ hω hpre hLf hLan hleft h hw hwP
     polar_compat := hpolar
     corrector := hcorr }⟩

/-- Paper: (11.3.1.3), p. 494. Under trivial `S`-class group and with `χ|_{C¹}` unramified
outside `S`, the arithmetic bridge exists.
Reconstruction: see `OrbitalLiftBridge`. The class-group hypothesis makes a character that is a
norm power on the S-ideles a norm power globally, which produces the pole. -/
theorem exists_orbitalLiftBridge (S : Finset V)
    (hPic : Subsingleton (CommRing.Pic ((S : Set V).integer F))) (χ : PontryaginDual C𝔽)
    (hω : NormOneCharacterUnramifiedOutside (χ.comp res) S) :
    Nonempty (OrbitalLiftBridge S χ) := by
  classical
  obtain ⟨κ, a, r, hκ, ha, hr, hleft⟩ := bridge_boxTestOfFourier_zeta_eq_left S χ hω
  obtain ⟨Lf, hLf, hLfs⟩ := finiteHeckeL_exists_continuation χ⁻¹
  obtain ⟨hpre, hpre0, hpreK, hpreI⟩ := bridgePrefactor_props S χ hκ ha hr
  have hleft' := hleft Lf hLfs
  have hLS := bridge_finiteHeckeL_continuation_strip_bound χ⁻¹ hLf hLfs
  have hLI := bridge_finiteHeckeL_continuation_inv_bound χ⁻¹ hLf hLfs
  have hLZ := fun (s : ℂ) (hs : s.re = 1) han ↦
    bridge_finiteHeckeL_continuation_ne_zero_oneLine χ⁻¹ hLf hLfs hs han
  rcases orbitalLiftBridge_dichotomy S hPic χ hω with ⟨τ, hτ⟩ | ⟨b, hb, hχb⟩
  · obtain ⟨hord, hLan⟩ := bridge_pole_data χ τ hτ hLf hLfs
    have hp : ((τ : ℂ) * Complex.I).re = 0 := by simp
    obtain ⟨g, hga, hg0, hge⟩ := bridgeFactor_simplePole hpre hpre0 hLf hp hord
    have hzeta := fun h w (hw : |w.re| < 1/2) hwP ↦
      bridgeFactor_zeta_eq S χ hω hpre hLf hLan hleft' h (w := w) hw hwP
    obtain ⟨c, hc, hcomp⟩ := bridgeFactor_polar_compat S χ hω rfl hp hτ hzeta hga hg0 hge
    refine orbitalLiftBridge_of_factor S χ hω {(τ : ℂ) * Complex.I} hpre hpre0 hpreK hpreI hLf
      hLS hLI hLZ (fun q hq ↦ by rw [Finset.mem_singleton.mp hq]; exact hp) hLan hleft'
      (fun q hq ↦ by rw [Finset.mem_singleton.mp hq]; exact ⟨g, hga, hg0, hge⟩)
      (fun q hq ↦ by rw [Finset.mem_singleton.mp hq]; exact ⟨c, hc, fun h _ ↦ hcomp h⟩)
      (fun h ↦ absurd h (Finset.singleton_ne_empty _))
  · obtain ⟨-, -, -, -, -, -, -, hq, -⟩ := ideleGroup_quotient.{_, 0} F
    have hker : classOf (sIdeleInsertion F S b) ∈ (ideleClassNorm F).ker :=
      MonoidHom.mem_ker.mpr ((hq (sIdeleInsertion F S b)).trans
        ((ideleNorm_sIdeleInsertion F S b).trans hb))
    have hnt : (χ⁻¹).toMonoidHom.comp (ideleClassNorm F).ker.subtype ≠ 1 := by
      intro he
      apply hχb
      have h1 := DFunLike.congr_fun he ⟨_, hker⟩
      rw [MonoidHom.one_apply, MonoidHom.comp_apply, Subgroup.coe_subtype] at h1
      exact inv_eq_one.mp h1
    exact orbitalLiftBridge_of_factor S χ hω ∅ hpre hpre0 hpreK hpreI hLf hLS hLI hLZ
      (by simp) (fun w _ _ ↦ bridge_finiteHeckeL_continuation_analyticAt_of_nontrivial χ⁻¹ hnt hLf hLfs _)
      hleft' (by simp) (by simp) (fun _ ↦ orbitalLiftBridge_corrector S χ b hb hχb)

end OrbitalLifts
end RiemannMasullo
