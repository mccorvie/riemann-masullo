module

public import RiemannMasullo.Ch11_ShellStructure.Sec3_OrbitalLifts_Box
import RiemannMasullo.ForMathlib.MeasureTheory.Measure.Haar.Unique

/-! # Forward dilations and the convolution as an integral of dilations

Masullo, (11.3.1.3)–(11.3.1.4), p. 494, with Definition 9.3.1.1 and (9.3.1.2), p. 419.
`adelePolar_forwardDilation` collects what is proved here; `stripMap_eq_of_thetaClass_eq` says
that the half-twisted strip map factors through the theta classes.

`adelePolarDilation χ y` translates a polar test by the canonical section `σ(e^y)` of the idele
norm (`canonicalIdeleNormSection`, an archimedean idele) and divides it by `χ(σ(e^y))`. It
commutes with the principal values on theta classes (`globalThetaPrincipalValue_equivariant`),
keeps every Fourier box for `y ≥ 0`, and acts on the orbital jets by `e^{ity}` times the
binomial unipotent matrix, because the global Z-function of the dilation is `e^{wy}` times that
of the test.

On a half-twisted strip, `stripDilation χ hα hs y` is `e^{y/2} χ(σ(e^y))⁻¹` times the regular
representation at `σ(e^y)`, and the strip map intertwines the two dilations. The convolution by
a test `φ` is the integral of the translations against `φ`. Disintegrated along `σ` and the
norm-one classes, which act on the closure of the theta images by the character, it becomes
`∫ ψ(y) T(y) dy` on that closure, with `ψ = dilationWeight χ φ`. The same disintegration writes
the test Mellin transform as the two-sided Laplace transform of `e^{y/2} ψ(y)`, which gives the
moments `∫ ψ(y) e^{ity} y^l dy = M_φ^{(l)}(it - 1/2)`.

Both disintegrations are `integral_ideleClass_eq_integral_log_norm`
(`Ch07_SchauderBasesZeta/Sec4`).

Copied private proofs: `dil_translate_fourier` is `sLocalAbsolutePW_translate_fourier`
(`Ch07_SchauderBasesZeta/Sec3b`) with `sAdele_fourierMeasure` (`Ch03_IdelicZeta/Sec3`) inlined,
`dil_translate_support` is `sLocalAbsolutePW_translate_support` (`Ch07_SchauderBasesZeta/Sec3b`),
and `dil_transition_self` is `orbitalLiftBox_transition_self`
(`Ch11_ShellStructure/Sec3_OrbitalLifts_Box`).
-/

@[expose] public noncomputable section

open Filter Function IsDedekindDomain MeasureTheory NumberField Set Topology
open scoped BigOperators NNReal

set_option quotPrecheck false

namespace RiemannMasullo

attribute [local instance] instIdeleClassMeasurableSpaceSec1 instIdeleClassBorelSpaceSec1
  instIdeleClassT2Sec1 instIdeleClassLocallyCompactSec1 instIdeleClassSecondCountableSec1
  instIdeleClassHaarMeasureSec1

variable {F : Type*} [Field F] [NumberField F]

local notation "V" => HeightOneSpectrum (𝓞 F)
local notation "C𝔽" => IdeleClassGroup (𝓞 F) F
local notation "C₁" => (ideleClassNorm F).ker
local notation "μ𝔽" => ideleClassTamagawaMeasure F
local notation "m𝔽" => (continuousIdeleClassNorm F : C𝔽 →ₜ* ℝ≥0ˣ)
local notation "L" => logIdeleClassNorm F
local notation "P₀" => adelePolarSubspace F
local notation "B(" S ")" => SchwartzBruhat (Multiplicative (SAdeleRing F S))
local notation "res" => (⟨(ideleClassNorm F).ker.subtype, continuous_subtype_val⟩ : C₁ →ₜ* C𝔽)
local notation "above(" p ")" => (finite_nuclearityPlacesAbove (F := F) p).toFinset
local notation "𝒟" => BruhatCompactSupport C𝔽
local notation "Strip(" α ", " s ")" => CompactIntervalSobolev μ𝔽 L (-α) α s
local notation "conv(" hα ", " hs ", " φ ")" =>
  hardySobolevTestAction μ𝔽 m𝔽 _ _ _ (neg_nonpos.mpr hα |>.trans hα) hs φ
/-- The orbital jet of a polar test (its undepleted coordinate). -/
local notation "jet(" χ ", " t ", " k ", " f ")" =>
  ∫ g, homogeneousAdelicTheta (ContinuousMonoidHom.comp χ res) (f : P₀).val g * spectralZeroJet χ 0 t k g ∂μ𝔽
/-- The homogeneous theta class of a polar test. -/
local notation "θq(" χ ")" =>
  ((homogeneousAdelicThetaLinearMap F (ContinuousMonoidHom.comp χ res)).domRestrict P₀).ker.mkQ
/-- The theta denominator of one prime packet, pulled back to the polar tests. -/
local notation "Den(" χ ", " p ")" =>
  ((divisorialThetaStage (ContinuousMonoidHom.comp χ res) above(p)).comap θq(χ) : Submodule ℂ P₀)

/-! ## Forward dilations -/

local notation "ℬ𝔸" => SchwartzBruhat (Multiplicative (AdeleRing (𝓞 F) F))
local notation "eU(" y ")" => Units.mk0 (Real.exp y).toNNReal (by positivity)
local notation "σI(" y ")" =>
  canonicalIdeleNormSection F (Units.mk0 (Real.exp (y : ℝ)).toNNReal (by positivity))
local notation "σC(" y ")" => (QuotientGroup.mk (canonicalIdeleNormSection F
  (Units.mk0 (Real.exp (y : ℝ)).toNNReal (by positivity))) : C𝔽)

section Dilation

/-- The positive unit `e^y`, as a real number. -/
private theorem dil_expUnit_val (y : ℝ) :
    ((((eU(y) : ℝ≥0ˣ) : ℝ≥0) : ℝ)) = Real.exp y := by
  simp [Real.coe_toNNReal _ (Real.exp_pos y).le]

/-- The positive unit `e^y` depends continuously on `y`. -/
private theorem continuous_dil_expUnit : Continuous fun y : ℝ ↦ (eU(y) : ℝ≥0ˣ) := by
  refine Units.continuous_iff.mpr ⟨?_, ?_⟩
  · exact continuous_real_toNNReal.comp Real.continuous_exp
  · have h (y : ℝ) : (((eU(y) : ℝ≥0ˣ)⁻¹ : ℝ≥0ˣ) : ℝ≥0) = (Real.exp y).toNNReal⁻¹ := by
      rw [Units.val_inv_eq_inv_val, Units.val_mk0]
    simp only [h]
    exact (continuous_real_toNNReal.comp Real.continuous_exp).inv₀ fun y ↦
      (Real.toNNReal_pos.mpr (Real.exp_pos y)).ne'

/-- The class of the canonical section has the prescribed norm. -/
private theorem dil_classNorm (t : ℝ≥0ˣ) :
    ideleClassNorm F (QuotientGroup.mk (canonicalIdeleNormSection F t) : C𝔽) = t :=
  canonicalIdeleNormSection_rightInverse F t

/-- The class of the canonical section depends continuously on the norm. -/
private theorem continuous_dil_class :
    Continuous fun t : ℝ≥0ˣ ↦ (QuotientGroup.mk (canonicalIdeleNormSection F t) : C𝔽) :=
  QuotientGroup.continuous_mk.comp (canonicalIdeleNormSection_continuous F)

/-- Paper: Definition 9.3.1.1, p. 419, and (11.3.1.3), p. 494. The forward dilation of polar
tests by `e^y`: translation by the canonical section `σ(e^y)` of the idele norm, divided by
`χ(σ(e^y))`, so that `θ_ω(Dil y f)(g) = χ(σ(e^y))⁻¹ θ_ω(f)(σ(e^y)⁻¹ g)`.
Reconstruction: the paper dilates without naming the operator; `σ = canonicalIdeleNormSection`
is archimedean (`canonicalIdeleNormSection_finite`), so the translate of a test inserted from
the S-adeles is again inserted, and the normalization by the character makes the dilation act
on the orbital jets by `e^{ity}` times the binomial unipotent matrix. Translation preserves
polarity: it fixes the value at zero and multiplies the Fourier transform at zero by the norm
(`adeleSchwartzFourier_zero_unitTranslate`). -/
def adelePolarDilation (χ : PontryaginDual C𝔽) (y : ℝ) : P₀ →ₗ[ℂ] P₀ :=
  ((((χ σC(y) : ℂ))⁻¹ • unitTranslateEnd (R := AdeleRing (𝓞 F) F) σI(y)).comp
      (adelePolarSubspace F).subtype).codRestrict P₀ fun f ↦ by
    refine (adelePolarSubspace F).smul_mem _ ?_
    obtain ⟨h0, h1⟩ := (mem_adelePolarSubspace f.val).mp f.property
    refine (mem_adelePolarSubspace _).mpr ⟨?_, ?_⟩
    · change f.val (Multiplicative.ofAdd ((↑(σI(y))⁻¹ : AdeleRing (𝓞 F) F) * 0)) = 0
      rw [mul_zero]
      exact h0
    · change adeleSchwartzFourier (schwartzBruhatUnitTranslate σI(y) f.val)
        (Multiplicative.ofAdd 0) = 0
      rw [adeleSchwartzFourier_zero_unitTranslate, h1, mul_zero]

/-- The value of a forward dilation. -/
private theorem dil_val (χ : PontryaginDual C𝔽) (y : ℝ) (f : P₀) :
    (adelePolarDilation χ y f).val = ((χ σC(y) : ℂ))⁻¹ • schwartzBruhatUnitTranslate σI(y) f.val :=
  rfl

/-- Homogeneous theta depends only on adelic theta. -/
private theorem dil_homogeneous_congr (χ : PontryaginDual C𝔽) {f g : ℬ𝔸}
    (h : adelicTheta f = adelicTheta g) :
    homogeneousAdelicTheta (χ.comp res) f = homogeneousAdelicTheta (χ.comp res) g := by
  ext x
  change (∫ k : C₁, adelicTheta f (k.val * x) * ((χ.comp res) k : ℂ)
      ∂normOneIdeleClassTamagawaMeasure F) =
    ∫ k : C₁, adelicTheta g (k.val * x) * ((χ.comp res) k : ℂ) ∂normOneIdeleClassTamagawaMeasure F
  rw [h]

/-- The homogeneous theta function of a translate is the translated homogeneous theta
function. -/
private theorem dil_homogeneous_unitTranslate (χ : PontryaginDual C𝔽)
    (g : IdeleGroup (𝓞 F) F) (f : ℬ𝔸) (a : C𝔽) :
    homogeneousAdelicTheta (χ.comp res) (schwartzBruhatUnitTranslate g f) a =
      homogeneousAdelicTheta (χ.comp res) f ((QuotientGroup.mk g)⁻¹ * a) := by
  change (∫ k : C₁, adelicTheta (schwartzBruhatUnitTranslate g f) (k.val * a) *
      ((χ.comp res) k : ℂ) ∂normOneIdeleClassTamagawaMeasure F) =
    ∫ k : C₁, adelicTheta f (k.val * ((QuotientGroup.mk g)⁻¹ * a)) * ((χ.comp res) k : ℂ)
      ∂normOneIdeleClassTamagawaMeasure F
  refine integral_congr_ae (.of_forall fun k ↦ ?_)
  simp only [adelicTheta_unitTranslate, mul_left_comm]

/-- Homogeneous theta is homogeneous in the test. -/
private theorem dil_homogeneous_smul (χ : PontryaginDual C𝔽) (c : ℂ) (f : ℬ𝔸) :
    homogeneousAdelicTheta (χ.comp res) (c • f) = c • homogeneousAdelicTheta (χ.comp res) f :=
  (homogeneousAdelicTheta_isLinear _).map_smul c f

/-- The homogeneous theta function of a dilation. -/
private theorem dil_homogeneous (χ : PontryaginDual C𝔽) (y : ℝ) (f : P₀) (a : C𝔽) :
    homogeneousAdelicTheta (χ.comp res) (adelePolarDilation χ y f).val a =
      ((χ σC(y) : ℂ))⁻¹ * homogeneousAdelicTheta (χ.comp res) f.val (σC(y)⁻¹ * a) := by
  rw [dil_val, dil_homogeneous_smul, ContinuousMap.smul_apply, smul_eq_mul,
    dil_homogeneous_unitTranslate]

/-- Two polar tests have the same homogeneous theta class exactly when their homogeneous theta
functions agree. -/
private theorem dil_thetaClass_eq_iff (χ : PontryaginDual C𝔽) (f g : P₀) :
    θq(χ) f = θq(χ) g ↔
      homogeneousAdelicTheta (χ.comp res) f.val = homogeneousAdelicTheta (χ.comp res) g.val := by
  rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq, LinearMap.mem_ker, map_sub,
    sub_eq_zero]
  rfl

/-- Principal values commute with idele translations on adelic theta functions. -/
private theorem dil_adelicTheta_pv (T : Finset V) (g : IdeleGroup (𝓞 F) F) (f : ℬ𝔸) :
    adelicTheta (adelePrincipalValue F T (schwartzBruhatUnitTranslate g f)) =
      adelicTheta (schwartzBruhatUnitTranslate g (adelePrincipalValue F T f)) := by
  rcases T.eq_empty_or_nonempty with rfl | hT
  · rw [sLocalUncutCarving_empty_PV]
    rfl
  · exact (globalAdelicThetaSpace_mk_eq_iff _ _).mp (globalThetaPrincipalValue_equivariant hT g f)

/-- Dilations commute with principal values on homogeneous theta classes. -/
private theorem dil_pv (χ : PontryaginDual C𝔽) (y : ℝ) (T : Finset V) (f : P₀) :
    θq(χ) (adelePolarDilation χ y (adelePolarPrincipalValue T f)) =
      θq(χ) (adelePolarPrincipalValue T (adelePolarDilation χ y f)) := by
  rw [dil_thetaClass_eq_iff]
  have e1 : (adelePolarDilation χ y (adelePolarPrincipalValue T f)).val =
      ((χ σC(y) : ℂ))⁻¹ • schwartzBruhatUnitTranslate σI(y) (adelePrincipalValue F T f.val) :=
    rfl
  have e2 : (adelePolarPrincipalValue T (adelePolarDilation χ y f)).val =
      ((χ σC(y) : ℂ))⁻¹ • adelePrincipalValue F T (schwartzBruhatUnitTranslate σI(y) f.val) :=
    (adelePrincipalValue F T).map_smul _ _
  rw [e1, e2, dil_homogeneous_smul, dil_homogeneous_smul,
    dil_homogeneous_congr χ (dil_adelicTheta_pv T _ f.val)]

/-- Dilations preserve the kernel of the homogeneous theta map. -/
private theorem dil_ker (χ : PontryaginDual C𝔽) (y : ℝ) (f : P₀) (hf : θq(χ) f = 0) :
    θq(χ) (adelePolarDilation χ y f) = 0 := by
  have h0 : homogeneousAdelicTheta (χ.comp res) (0 : ℬ𝔸) = 0 :=
    (homogeneousAdelicTheta_isLinear _).map_zero
  rw [← map_zero θq(χ), dil_thetaClass_eq_iff] at hf ⊢
  change _ = homogeneousAdelicTheta (χ.comp res) (0 : ℬ𝔸) at hf
  change _ = homogeneousAdelicTheta (χ.comp res) (0 : ℬ𝔸)
  rw [h0] at hf ⊢
  ext a
  rw [dil_homogeneous, hf]
  simp

/-- The kernel of the homogeneous theta map is stable under the dilations. -/
private theorem dil_ker_le (χ : PontryaginDual C𝔽) (y : ℝ) :
    ((homogeneousAdelicThetaLinearMap F (χ.comp res)).domRestrict P₀).ker ≤
      ((homogeneousAdelicThetaLinearMap F (χ.comp res)).domRestrict P₀).ker.comap
        (adelePolarDilation χ y) := by
  intro f hf
  rw [Submodule.mem_comap, ← Submodule.Quotient.mk_eq_zero]
  exact dil_ker χ y f ((Submodule.Quotient.mk_eq_zero _).mpr hf)

/-- The dilation induced on homogeneous theta classes. -/
private def dilTheta (χ : PontryaginDual C𝔽) (y : ℝ) :=
  Submodule.mapQ _ _ (adelePolarDilation χ y) (dil_ker_le χ y)

/-- The induced dilation of the class of a test is the class of its dilation. -/
private theorem dilTheta_mk (χ : PontryaginDual C𝔽) (y : ℝ) (f : P₀) :
    dilTheta χ y (θq(χ) f) = θq(χ) (adelePolarDilation χ y f) :=
  rfl

/-- Dilations preserve every theta denominator. -/
private theorem dil_stage (χ : PontryaginDual C𝔽) (y : ℝ) (U : Finset V) (f : P₀)
    (hf : θq(χ) f ∈ divisorialThetaStage (χ.comp res) U) :
    θq(χ) (adelePolarDilation χ y f) ∈ divisorialThetaStage (χ.comp res) U := by
  rw [← dilTheta_mk]
  suffices h : divisorialThetaStage (χ.comp res) U ≤
      (divisorialThetaStage (χ.comp res) U).comap (dilTheta χ y) from h hf
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨g, rfl⟩
  refine Submodule.subset_span ⟨adelePolarDilation χ y g, ?_⟩
  exact (dil_pv χ y U g).symm

end Dilation

section Jets

/-- The norm twist of `e^y` to a complex power. -/
private theorem dil_exp_cpow (y : ℝ) (w : ℂ) :
    ((Real.exp y : ℝ) : ℂ) ^ w = Complex.exp (y * w) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos y).ne'),
    ← Complex.ofReal_log (Real.exp_pos y).le, Real.log_exp]

/-- The quasi-character `χ |·|^w` at the canonical section of `e^y`. -/
private theorem dil_twist_section (χ : PontryaginDual C𝔽) (y : ℝ) (w : ℂ) :
    ideleClassNormTwist χ w σC(y) = (χ σC(y) : ℂ) * Complex.exp (y * w) := by
  change (χ σC(y) : ℂ) * ((((ideleClassNorm F σC(y)).val : ℝ≥0) : ℝ) : ℂ) ^ w = _
  rw [dil_classNorm, dil_expUnit_val, dil_exp_cpow]

/-- The global Z-function of a dilated polar test is the Z-function of the test times
`e^{wy}`. -/
private theorem dil_zFunction (χ : PontryaginDual C𝔽) (y : ℝ) (f : P₀) (w : ℂ) :
    globalIdelicZFunction (adelePolarDilation χ y f).val (ideleClassNormTwist χ w) =
      Complex.exp (y * w) * globalIdelicZFunction f.val (ideleClassNormTwist χ w) := by
  obtain ⟨hf0, hf1⟩ := (mem_adelePolarSubspace f.val).mp f.property
  obtain ⟨hd0, hd1⟩ :=
    (mem_adelePolarSubspace (adelePolarDilation χ y f).val).mp (adelePolarDilation χ y f).property
  rw [← globalThetaMellinIntegral_eq_continuation_of_vanishing _ hd0 hd1,
    ← globalThetaMellinIntegral_eq_continuation_of_vanishing _ hf0 hf1]
  let tw := ideleClassNormTwist χ w
  let σ := σC(y)
  have hθ (g : C𝔽) : adelicTheta (adelePolarDilation χ y f).val g =
      ((χ σ : ℂ))⁻¹ * adelicTheta f.val (σ⁻¹ * g) := by
    rw [dil_val, adelicTheta_isLinear.map_smul, ContinuousMap.smul_apply, smul_eq_mul,
      adelicTheta_unitTranslate]
  change (∫ g, adelicTheta (adelePolarDilation χ y f).val g * tw g ∂μ𝔽) =
    _ * ∫ g, adelicTheta f.val g * tw g ∂μ𝔽
  have hshift : (∫ g, adelicTheta f.val (σ⁻¹ * g) * tw g ∂μ𝔽) =
      tw σ * ∫ g, adelicTheta f.val g * tw g ∂μ𝔽 := by
    rw [← integral_mul_left_eq_self (μ := μ𝔽) (fun g ↦ adelicTheta f.val (σ⁻¹ * g) * tw g) σ,
      ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun g ↦ ?_)
    simp only [inv_mul_cancel_left, map_mul]
    ring
  simp only [hθ, mul_assoc]
  rw [integral_const_mul, hshift, dil_twist_section, ← mul_assoc, ← mul_assoc,
    inv_mul_cancel₀ (Circle.coe_ne_zero _), one_mul]

/-- The global Z-function of a polar test is entire along the norm twists. -/
private theorem dil_zFunction_differentiable (χ : PontryaginDual C𝔽) (f : P₀) :
    Differentiable ℂ fun w ↦ globalIdelicZFunction f.val (ideleClassNormTwist χ w) := by
  obtain ⟨Z, hZ⟩ := exists_globalPolarThetaMellin χ
    ⟨canonicalIdeleNormSection F, canonicalIdeleNormSection_continuous F⟩
    (canonicalIdeleNormSection_rightInverse F)
  let x := Z (Submodule.Quotient.mk f)
  have hmem : x.val ∈ schwartzBergmanSubmodule (univ : Set ℝ) := x.property
  have hd : Differentiable ℂ x.val := fun w ↦
    (hmem.2.1 w (mem_preimage.mpr (mem_univ _))).differentiableAt (by simp)
  convert hd using 1
  funext w
  exact ((hZ f w).2).symm

/-- Paper: (10.2.1.5), p. 440, and (11.3.1.3), p. 494. The orbital jets of a forward dilation
are `e^{ity}` times the binomial unipotent matrix applied to the jets of the test.
Reconstruction: the global Z-function of `adelePolarDilation χ y f` is `e^{wy}` times that of
`f` (the theta Mellin integral of a polar test is its Z-function), the jets are a fixed multiple
of its derivatives on the zero line (`homogeneousTheta_orbitalJet_eq_iteratedDeriv`), and
Leibniz's rule. -/
theorem orbitalJet_adelePolarDilation (χ : PontryaginDual C𝔽) (y : ℝ) (f : P₀) (t : ℝ) (k : ℕ) :
    jet(χ, t, k, adelePolarDilation χ y f) = Complex.exp ((t : ℂ) * (y : ℂ) * Complex.I) *
      ∑ i ∈ Finset.range (k + 1), (k.choose i : ℂ) * (y : ℂ) ^ (k - i) * jet(χ, t, i, f) := by
  obtain ⟨c, -, hc⟩ := homogeneousTheta_orbitalJet_eq_iteratedDeriv χ
  let Z := fun w ↦ globalIdelicZFunction f.val (ideleClassNormTwist χ w)
  have hZd : ContDiff ℂ ⊤ Z := (dil_zFunction_differentiable χ f).contDiff
  have hZ :
      (fun w ↦ globalIdelicZFunction (adelePolarDilation χ y f).val (ideleClassNormTwist χ w)) =
      fun w ↦ Complex.exp ((y : ℂ) * w) * Z w := funext (dil_zFunction χ y f)
  rw [hc, hZ]
  simp only [hc]
  rw [iteratedDeriv_fun_mul (by fun_prop) (hZd.of_le le_top).contDiffAt]
  simp only [iteratedDeriv_cexp_const_mul, Z]
  rw [← Finset.sum_range_reflect, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [show k + 1 - 1 - i = k - i by omega, Nat.choose_symm hik, Nat.sub_sub_self hik]
  have he : Complex.exp ((y : ℂ) * ((t : ℂ) * Complex.I)) =
      Complex.exp ((t : ℂ) * (y : ℂ) * Complex.I) := by
    congr 1
    ring
  rw [he]
  ring

end Jets

section Box

/-- A copy of the private `sLocalAbsolutePW_translate_fourier` of
`Ch07_SchauderBasesZeta/Sec3b.lean`, with the private `sAdele_fourierMeasure` of
`Ch03_IdelicZeta/Sec3.lean` inlined: the S-adelic Fourier transform of a unit translate is a
nonnegative multiple of the dilate of the Fourier transform by the same unit. -/
private theorem dil_translate_fourier {T : Finset V} (u : (SAdeleRing F T)ˣ) :
    ∃ b : ℝ≥0, ∀ (f : SchwartzBruhat (Multiplicative (SAdeleRing F T))) (y : SAdeleRing F T),
      sAdeleSchwartzFourier (schwartzBruhatUnitTranslate u f) (Multiplicative.ofAdd y) =
        ((b : ℝ) : ℂ) *
          sAdeleSchwartzFourier f (Multiplicative.ofAdd ((u : SAdeleRing F T) * y)) := by
  let A := SAdeleRing F T
  let G := Multiplicative A
  let (w : InfinitePlace F) : MeasurableSpace w.Completion := borel _
  let (v : HeightOneSpectrum (𝓞 F)) : MeasurableSpace (v.adicCompletion F) := borel _
  let : MeasurableSpace (InfiniteAdeleRing F) :=
    inferInstanceAs (MeasurableSpace ((w : InfinitePlace F) → w.Completion))
  let : MeasurableSpace A :=
    inferInstanceAs (MeasurableSpace (InfiniteAdeleRing F × ((v : T) → v.val.adicCompletion F)))
  let μ : MeasureTheory.Measure G := sAdditiveTamagawaMeasure F T
  -- The body of the private `sAdele_fourierMeasure`.
  let (v : T) : ProperSpace (v.val.adicCompletion F) := properSpace_adicCompletion v.val
  let (w : InfinitePlace F) : SecondCountableTopology w.Completion :=
    (InfinitePlace.Completion.isometry_extensionEmbedding w).isEmbedding.secondCountableTopology
  let (w : InfinitePlace F) : BorelSpace w.Completion := ⟨rfl⟩
  let (v : T) : BorelSpace (v.val.adicCompletion F) := ⟨rfl⟩
  let : LocallyCompactSpace G := inferInstanceAs (LocallyCompactSpace A)
  let : T2Space A := inferInstanceAs (T2Space
    (((w : InfinitePlace F) → w.Completion) × ((v : T) → v.val.adicCompletion F)))
  let : T2Space G := ‹T2Space A›
  let : SigmaCompactSpace A := inferInstanceAs (SigmaCompactSpace
    (((w : InfinitePlace F) → w.Completion) × ((v : T) → v.val.adicCompletion F)))
  let : BorelSpace A := inferInstanceAs (BorelSpace
    (((w : InfinitePlace F) → w.Completion) × ((v : T) → v.val.adicCompletion F)))
  let : BorelSpace G := ‹BorelSpace A›
  let (w : InfinitePlace F) : (infiniteLocalAdditiveTamagawaMeasure F w).IsAddHaarMeasure :=
    infiniteLocalAdditiveTamagawaMeasure_haar F w
  let (v : T) : (finiteLocalAdditiveTamagawaMeasure F v.val).IsAddHaarMeasure :=
    finiteLocalAdditiveTamagawaMeasure_isAddHaar F v.val
  let : (Measure.pi (infiniteLocalAdditiveTamagawaMeasure F)).IsAddHaarMeasure :=
    Measure.pi.isAddHaarMeasure _
  let : (Measure.pi (fun v : T ↦ finiteLocalAdditiveTamagawaMeasure F v.val)).IsAddHaarMeasure :=
    Measure.pi.isAddHaarMeasure _
  let hμ : (sAdditiveTamagawaMeasure F T).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure _ _
  let : μ.IsHaarMeasure :=
    { toIsFiniteMeasureOnCompacts := hμ.toIsFiniteMeasureOnCompacts
      toIsOpenPosMeasure := hμ.toIsOpenPosMeasure
      map_mul_left_eq_self := fun x ↦ hμ.map_add_left_eq_self x.toAdd }
  let : μ.Regular := addHaar_regular_of_sigmaCompactSpace (sAdditiveTamagawaMeasure F T)
  -- The body of the private `sLocalAbsolutePW_translate_fourier`.
  let d : G ≃ₜ* G :=
    { toFun := fun x ↦ Multiplicative.ofAdd ((↑u⁻¹ : A) * x.toAdd)
      invFun := fun x ↦ Multiplicative.ofAdd ((u : A) * x.toAdd)
      left_inv := fun x ↦ Multiplicative.ext (by simp [← mul_assoc])
      right_inv := fun x ↦ Multiplicative.ext (by simp [← mul_assoc])
      map_mul' := fun x y ↦ Multiplicative.ext (mul_add _ _ _)
      continuous_toFun := continuous_ofAdd.comp (continuous_const.mul continuous_toAdd)
      continuous_invFun := continuous_ofAdd.comp (continuous_const.mul continuous_toAdd) }
  let ν := μ.map d
  let : ν.IsHaarMeasure := d.isHaarMeasure_map μ
  let : ν.Regular := MeasureTheory.Measure.Regular.map d.toHomeomorph
  refine ⟨ν.haarScalarFactor μ, fun f y ↦ ?_⟩
  let k : G → ℂ := fun x ↦
    f x * star ((sAdeleStandardCharacter F T (x.toAdd * ((u : A) * y)) : Circle) : ℂ)
  have h1 : (∫ x : G, k (d.toHomeomorph.toMeasurableEquiv x) ∂μ) =
      ((ν.haarScalarFactor μ : ℝ) : ℂ) * ∫ x : G, k x ∂μ := by
    rw [← MeasureTheory.integral_map_equiv d.toHomeomorph.toMeasurableEquiv k]
    change (∫ x : G, k x ∂ν) = _
    calc
      _ = ∫ x : G, k x ∂(ν.haarScalarFactor μ • μ) :=
        congrArg (fun m : MeasureTheory.Measure G ↦ ∫ x : G, k x ∂m)
          (MeasureTheory.Measure.isMulLeftInvariant_eq_smul_of_regular ν μ)
      _ = _ := by
        rw [MeasureTheory.integral_smul_nnreal_measure]
        rfl
  refine Eq.trans ?_ h1
  change (∫ x : A, f (Multiplicative.ofAdd ((↑u⁻¹ : A) * x)) *
    star ((sAdeleStandardCharacter F T (x * y) : Circle) : ℂ) ∂(sAdditiveTamagawaMeasure F T)) =
    ∫ x : A, f (Multiplicative.ofAdd ((↑u⁻¹ : A) * x)) *
      star ((sAdeleStandardCharacter F T (((↑u⁻¹ : A) * x) * ((u : A) * y)) : Circle) : ℂ)
      ∂(sAdditiveTamagawaMeasure F T)
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  change _ * star ((sAdeleStandardCharacter F T (x * y) : Circle) : ℂ) =
    _ * star ((sAdeleStandardCharacter F T (((↑u⁻¹ : A) * x) * ((u : A) * y)) : Circle) : ℂ)
  rw [mul_mul_mul_comm, Units.inv_mul, one_mul]

/-- A copy of the private `sLocalAbsolutePW_translate_support` of
`Ch07_SchauderBasesZeta/Sec3b.lean`: a dilate of a compactly supported function by a
self-homeomorphism is compactly supported, and its support stays in a set whose preimage
under the homeomorphism it contains. -/
private theorem dil_translate_support {G : Type*} [TopologicalSpace G]
    (e : G ≃ₜ G) (b : ℂ) (φ ψ : G → ℂ) (hψ : ∀ x, ψ x = b * φ (e x)) (s : Set G)
    (hs : e ⁻¹' s ⊆ s) (hc : HasCompactSupport φ) (hφ : tsupport φ ⊆ s) :
    HasCompactSupport ψ ∧ tsupport ψ ⊆ s := by
  have hsub : tsupport ψ ⊆ e ⁻¹' tsupport φ := by
    refine closure_minimal (fun x hx ↦ ?_) ((isClosed_tsupport φ).preimage e.continuous)
    refine subset_tsupport φ ?_
    intro h0
    exact hx ((hψ x).trans (by rw [h0, mul_zero]))
  have hcomp : IsCompact (e ⁻¹' tsupport φ) := e.isCompact_preimage.mpr hc
  exact ⟨hcomp.of_isClosed_subset (isClosed_tsupport ψ) hsub,
    hsub.trans ((Set.preimage_mono hφ).trans hs)⟩

/-- A copy of the private `orbitalLiftBox_transition_self` of
`Ch11_ShellStructure/Sec3_OrbitalLifts_Box.lean`: the transition map from a stage to itself is
the identity. -/
private theorem dil_transition_self {S : Finset V} (f : B(S)) :
    sAdeleSchwartzTransition F (le_rfl (a := S)) f = f := by
  classical
  refine SchwartzBruhat.coe_injective (funext fun x ↦ ?_)
  change sAdeleSchwartzTransition F (le_rfl (a := S)) f x = f x
  rw [← show Multiplicative.ofAdd x.toAdd = x from rfl, sAdeleSchwartzTransition_apply,
    ite_eq_left (fun w hw ↦ (hw w.property).elim)]

/-- The canonical section is an integral idele outside every finite set of places. -/
private theorem dil_section_mem_range (S : Finset V) (t : ℝ≥0ˣ) :
    canonicalIdeleNormSection F t ∈ range (integralIdeleInsertion F S) := by
  refine (mem_range_integralIdeleInsertion F S _).mpr fun v _ ↦ ⟨?_, ?_⟩
  · rw [canonicalIdeleNormSection_finite]
    exact (v.adicCompletionIntegers F).one_mem
  · change ((canonicalIdeleNormSection F t)⁻¹).val.2 v ∈ _
    rw [← map_inv, canonicalIdeleNormSection_finite]
    exact (v.adicCompletionIntegers F).one_mem

/-- At the infinite places the canonical section of a norm at least one has absolute value at
least one. -/
private theorem dil_section_infinite_norm (t : ℝ≥0ˣ) (ht : 1 ≤ ((t : ℝ≥0) : ℝ))
    (w : InfinitePlace F) : 1 ≤ ‖(canonicalIdeleNormSection F t).val.1 w‖ := by
  have hiso := (InfinitePlace.Completion.isometry_extensionEmbedding w).norm_map_of_map_zero
    (map_zero _) ((canonicalIdeleNormSection F t).val.1 w)
  rw [← hiso, canonicalIdeleNormSection_infinite, Complex.norm_real, Real.norm_eq_abs]
  exact (Real.one_le_rpow ht (inv_nonneg.mpr (Nat.cast_nonneg _))).trans (le_abs_self _)

/-- Paper: Definition 7.3.2.1(1), p. 351, and (11.3.1.3), p. 494. Forward dilations by
`y ≥ 0` keep every Fourier box of polar tests.
Reconstruction: the translate of an inserted S-adelic test by the archimedean idele `σ(e^y)` is
the insertion of the S-adelic translate (`sAdeleSchwartzToGlobal_unitTranslate`), whose Fourier
transform is a multiple of the Fourier transform dilated by `σ(e^y)`, of absolute value
`e^{y/[F:ℚ]} ≥ 1` at the infinite places and `1` at the finite ones. -/
theorem adelePolarDilation_mem_absolutePWTests (χ : PontryaginDual C𝔽) {y : ℝ} (hy : 0 ≤ y)
    (S : Finset V) (X : ℝ) (f : P₀) (hf : f ∈ primaryDivisorialAbsolutePWTests (F := F) S X) :
    adelePolarDilation χ y f ∈ primaryDivisorialAbsolutePWTests (F := F) S X := by
  obtain ⟨fS, hfS, hfSf⟩ := Submodule.mem_map.mp (Submodule.mem_comap.mp hf)
  obtain ⟨h, hh, hband⟩ := (mem_sLocalPWTests le_rfl _ fS).mp hfS
  rw [dil_transition_self] at hh
  subst hh
  let g := σI(y)
  let gS := Units.map (adeleProjection F S).toMonoidHom g
  let c : ℂ := ((χ σC(y) : ℂ))⁻¹
  obtain ⟨T, hT⟩ := sLocal_fourier_continuousLinear (F := F) (S := S)
  obtain ⟨b, hb⟩ := dil_translate_fourier gS
  have hval : (adelePolarDilation χ y f).val =
      sAdeleSchwartzToGlobal F S (c • schwartzBruhatUnitTranslate gS h) := by
    rw [dil_val, map_smul, sAdeleSchwartzToGlobal_unitTranslate (dil_section_mem_range S _), hfSf]
    rfl
  refine Submodule.mem_comap.mpr (Submodule.mem_map.mpr ⟨_, ?_, hval.symm⟩)
  refine (mem_sLocalPWTests le_rfl _ _).mpr ⟨_, dil_transition_self _, ?_⟩
  let e : Multiplicative (SAdeleRing F S) ≃ₜ Multiplicative (SAdeleRing F S) :=
    { toFun := fun z ↦ Multiplicative.ofAdd ((gS : SAdeleRing F S) * z.toAdd)
      invFun := fun z ↦ Multiplicative.ofAdd ((↑gS⁻¹ : SAdeleRing F S) * z.toAdd)
      left_inv := fun z ↦ Multiplicative.ext (by simp [← mul_assoc])
      right_inv := fun z ↦ Multiplicative.ext (by simp [← mul_assoc])
      continuous_toFun := continuous_ofAdd.comp (continuous_const.mul continuous_toAdd)
      continuous_invFun := continuous_ofAdd.comp (continuous_const.mul continuous_toAdd) }
  have hFT (z : Multiplicative (SAdeleRing F S)) :
      sAdeleSchwartzFourier (c • schwartzBruhatUnitTranslate gS h) z =
        (c * ((b : ℝ) : ℂ)) * sAdeleSchwartzFourier h (e z) := by
    rw [← hT, map_smul, hT]
    change c * sAdeleSchwartzFourier (schwartzBruhatUnitTranslate gS h)
      (Multiplicative.ofAdd z.toAdd) = _
    rw [hb, mul_assoc]
    rfl
  refine dil_translate_support e _ _ _ hFT _ ?_ hband.1 hband.2
  intro z hz
  have hexp : 1 ≤ (((eU(y) : ℝ≥0ˣ) : ℝ≥0) : ℝ) := by
    rw [dil_expUnit_val]
    exact Real.one_le_exp hy
  obtain ⟨hz1, hz2⟩ := hz
  refine ⟨fun w ↦ le_trans ?_ (hz1 w), fun v ↦ le_trans ?_ (hz2 v)⟩
  · refine pow_le_pow_left₀ (norm_nonneg _) ?_ _
    change ‖z.toAdd.1 w‖ ≤ ‖g.val.1 w * z.toAdd.1 w‖
    rw [norm_mul]
    exact le_mul_of_one_le_left (norm_nonneg _) (dil_section_infinite_norm _ hexp w)
  · change ‖z.toAdd.2 v‖ ≤ ‖g.val.2 v.val * z.toAdd.2 v‖
    rw [canonicalIdeleNormSection_finite]
    have h1 : (1 : FiniteAdeleRing (𝓞 F) F) v.val = 1 := rfl
    rw [h1, one_mul]

end Box

section StripOperators

variable {α s : ℝ}

/-- Paper: Definition 9.3.1.1, p. 419. The dilation operators of a half-twisted strip:
`e^{y/2} χ(σ(e^y))⁻¹` times the translation of the regular representation by the class of the
canonical section `σ(e^y)`.
Reconstruction: the strip image of `adelePolarDilation χ y f` is `|·|^{1/2} θ_ω(f)` translated by
`σ(e^y)` and multiplied by `e^{y/2} χ(σ(e^y))⁻¹` (`stripMap_adelePolarDilation`). -/
def stripDilation (χ : PontryaginDual C𝔽) (hα : 0 ≤ α) (hs : 0 ≤ s) (y : ℝ) :
    Strip(α, s) →L[ℂ] Strip(α, s) :=
  ((Real.exp (y / 2) : ℂ) * ((χ σC(y) : ℂ))⁻¹) •
    hardySobolevTranslation μ𝔽 m𝔽 (-α) α s (neg_nonpos.mpr hα |>.trans hα) hs σC(y)

/-- The class of the canonical section depends continuously on `y`. -/
private theorem continuous_dil_sectionClass : Continuous fun y : ℝ ↦ σC(y) :=
  continuous_dil_class.comp continuous_dil_expUnit

/-- The normalizing scalar of the strip dilations depends continuously on `y`. -/
private theorem continuous_dilStrip_scalar (χ : PontryaginDual C𝔽) :
    Continuous fun y : ℝ ↦ (Real.exp (y / 2) : ℂ) * ((χ σC(y) : ℂ))⁻¹ := by
  refine (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
    (continuous_id.div_const 2))).mul ?_
  exact (continuous_subtype_val.comp (χ.continuous.comp continuous_dil_sectionClass)).inv₀
    fun y ↦ Circle.coe_ne_zero _

/-- Paper: Definition 9.3.1.1, p. 419. The strip dilations are strongly continuous.
Reconstruction: joint continuity of the regular representation
(`exists_hardySobolevTranslation`) and continuity of the canonical section. -/
theorem continuous_stripDilation_apply (χ : PontryaginDual C𝔽) (hα : 0 ≤ α) (hs : 0 ≤ s)
    (x : Strip(α, s)) : Continuous fun y ↦ stripDilation χ hα hs y x := by
  have hτ := (exists_hardySobolevTranslation μ𝔽 m𝔽 (-α) α s
    (neg_nonpos.mpr hα |>.trans hα) hs).choose_spec.2
  exact (continuous_dilStrip_scalar χ).smul
    (hτ.comp (continuous_dil_sectionClass.prodMk continuous_const))

/-- The strip dilations are bounded on bounded intervals (Banach–Steinhaus). -/
private theorem dil_strip_bound (χ : PontryaginDual C𝔽) (hα : 0 ≤ α) (hs : 0 ≤ s) (Y : ℝ) :
    ∃ C : ℝ, ∀ y, 0 ≤ y → y ≤ Y → ‖stripDilation χ hα hs y‖ ≤ C := by
  have hpt : ∀ x, ∃ C, ∀ i : Icc (0 : ℝ) Y, ‖stripDilation χ hα hs i x‖ ≤ C := fun x ↦ by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (continuous_stripDilation_apply χ hα hs x).continuousOn
    exact ⟨C, fun i ↦ hC i i.2⟩
  obtain ⟨C, hC⟩ := banach_steinhaus hpt
  exact ⟨C, fun y h0 h1 ↦ hC ⟨y, h0, h1⟩⟩

/-- The square root of the norm at a point translated by the inverse section. -/
private theorem dil_norm_rpow (y : ℝ) (x : C𝔽) :
    (((ideleClassNorm F (σC(y)⁻¹ * x)).val : ℝ) ^ (1 / 2 : ℝ)) =
      Real.exp (-(y / 2)) * (((ideleClassNorm F x).val : ℝ) ^ (1 / 2 : ℝ)) := by
  rw [map_mul, map_inv, dil_classNorm, Units.val_mul, NNReal.coe_mul, Units.val_inv_eq_inv_val,
    NNReal.coe_inv, dil_expUnit_val, Real.mul_rpow (inv_nonneg.mpr (Real.exp_pos y).le)
    (NNReal.coe_nonneg _), ← Real.exp_neg, ← Real.exp_mul]
  congr 2
  ring

/-- Paper: (10.1.1.2), p. 434, and Definition 9.3.1.1, p. 419. On a half-twisted strip the
strip map intertwines the forward dilations of polar tests with the strip dilations.
Reconstruction: compare almost-everywhere representatives, using
`hardySobolevTranslation_apply` and `|σ(e^y)⁻¹ g|^{1/2} = e^{-y/2} |g|^{1/2}`. -/
theorem stripMap_adelePolarDilation (χ : PontryaginDual C𝔽) (hα : 0 ≤ α) (hs : 0 ≤ s)
    (u : P₀ →ₗ[ℂ] Strip(α, s))
    (hu : ∀ b, (u b : C𝔽 → ℂ) =ᵐ[μ𝔽]
      modulationWeight m𝔽 (1/2) (homogeneousAdelicTheta (χ.comp res) b.val))
    (y : ℝ) (f : P₀) : u (adelePolarDilation χ y f) = stripDilation χ hα hs y (u f) := by
  let τ := hardySobolevTranslation μ𝔽 m𝔽 (-α) α s (neg_nonpos.mpr hα |>.trans hα) hs
  let K : ℂ := (Real.exp (y / 2) : ℂ) * ((χ σC(y) : ℂ))⁻¹
  have hν : intervalSobolevMeasure μ𝔽 L (-α) α s ≪ μ𝔽 := withDensity_absolutelyContinuous _ _
  apply Lp.ext
  have h1 := hν.ae_eq (hu (adelePolarDilation χ y f))
  have h2 := Lp.coeFn_smul K (τ σC(y) (u f))
  have h3 := hν.ae_eq (hardySobolevTranslation_apply μ𝔽 m𝔽 (-α) α s
    (neg_nonpos.mpr hα |>.trans hα) hs σC(y) (u f))
  have h4 := hν.ae_eq ((measurePreserving_mul_left μ𝔽 σC(y)⁻¹).quasiMeasurePreserving.ae_eq_comp
    (hu f))
  change _ =ᵐ[_] ⇑(K • τ σC(y) (u f))
  filter_upwards [h1, h2, h3, h4] with x e1 e2 e3 e4
  rw [e1, e2, Pi.smul_apply, e3]
  rw [show (u f : C𝔽 → ℂ) (σC(y)⁻¹ * x) = modulationWeight m𝔽 (1/2)
    (homogeneousAdelicTheta (χ.comp res) f.val) (σC(y)⁻¹ * x) from e4]
  change (((ideleClassNorm F x).val : ℝ) ^ (1 / 2 : ℝ) : ℝ) *
      homogeneousAdelicTheta (χ.comp res) (adelePolarDilation χ y f).val x =
    K * ((((ideleClassNorm F (σC(y)⁻¹ * x)).val : ℝ) ^ (1 / 2 : ℝ) : ℝ) *
      homogeneousAdelicTheta (χ.comp res) f.val (σC(y)⁻¹ * x))
  rw [dil_homogeneous, dil_norm_rpow]
  simp only [K, Complex.ofReal_mul]
  have he : (Real.exp (y / 2) : ℂ) * (Real.exp (-(y / 2)) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one]
  generalize ((ideleClassNorm F x).val : ℝ) ^ (1 / 2 : ℝ) = r
  generalize homogeneousAdelicTheta (χ.comp res) f.val (σC(y)⁻¹ * x) = θ
  generalize ((χ σC(y) : ℂ))⁻¹ = c
  linear_combination (-(r : ℂ) * c * θ) * he

end StripOperators

section Convolution

variable {α s : ℝ}

/-- Paper: (9.3.1.2), p. 419, and (11.3.1.4), p. 494. The weight of the convolution by a test
along the forward dilations,
`ψ(y) = e^{-y/2} χ(σ(e^y)) ∫_{C₁} φ(σ(e^y) h) χ(h) dh`.
Reconstruction: disintegrate the convolution integral along the canonical section and the
norm-one classes (`integral_ideleClass_eq_integral_log_norm`); the norm-one classes act on
the closure of the theta images by the character (`homogeneousAdelicTheta_homogeneous`). -/
def dilationWeight (χ : PontryaginDual C𝔽) (φ : 𝒟) (y : ℝ) : ℂ :=
  (Real.exp (-(y / 2)) : ℂ) * (χ σC(y) : ℂ) *
    ∫ h : C₁, φ.val (σC(y) * h.val) * (χ h.val : ℂ) ∂normOneIdeleClassTamagawaMeasure F

/-- A test of compact support is continuous. -/
private theorem dil_test_continuous (φ : 𝒟) : Continuous φ.val :=
  continuous_of_bruhatSmooth ((mem_bruhatSmoothSubmodule_iff _).1 φ.property.1)

/-- The fibre integral of a test over the norm-one classes depends continuously on `y`. -/
private theorem continuous_dil_fibre (χ : PontryaginDual C𝔽) (φ : 𝒟) :
    Continuous fun y : ℝ ↦
      ∫ h : C₁, φ.val (σC(y) * h.val) * (χ h.val : ℂ) ∂normOneIdeleClassTamagawaMeasure F := by
  let : CompactSpace C₁ := (ideleClassGroup_finiteness F).2.1
  let : (normOneIdeleClassTamagawaMeasure F).IsHaarMeasure :=
    (multiplicativeTamagawaMeasures_existsUnique F).exists.choose_spec.2.2.2.1
  have hc : Continuous (Function.uncurry fun (y : ℝ) (h : C₁) ↦
      φ.val (σC(y) * h.val) * (χ h.val : ℂ)) :=
    ((dil_test_continuous φ).comp ((continuous_dil_sectionClass.comp continuous_fst).mul
      (continuous_subtype_val.comp continuous_snd))).mul
      (continuous_subtype_val.comp (χ.continuous.comp (continuous_subtype_val.comp continuous_snd)))
  have h := continuous_parametric_integral_of_continuous (μ := normOneIdeleClassTamagawaMeasure F)
    hc isCompact_univ
  simpa only [Measure.restrict_univ] using h

/-- Paper: (9.3.1.2), p. 419. The dilation weight of a test is continuous.
Reconstruction: continuity of an integral over the compact group of norm-one classes. -/
theorem continuous_dilationWeight (χ : PontryaginDual C𝔽) (φ : 𝒟) :
    Continuous (dilationWeight χ φ) :=
  ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp
    (continuous_id.div_const 2).neg)).mul
    (continuous_subtype_val.comp (χ.continuous.comp continuous_dil_sectionClass))).mul
    (continuous_dil_fibre χ φ)

/-- The logarithmic norm of the class of the canonical section at `e^y` times a norm-one class
is `y`. -/
private theorem dil_logNorm_section (y : ℝ) (h : C₁) :
    logIdeleClassNorm F (σC(y) * h.val) = y := by
  change Real.log ((ideleClassNorm F (σC(y) * h.val)).val : ℝ) = y
  rw [map_mul, MonoidHom.mem_ker.mp h.property, mul_one, dil_classNorm, dil_expUnit_val,
    Real.log_exp]

/-- The weight vanishes off the logarithmic norms of the support of the test. -/
private theorem dil_weight_support (χ : PontryaginDual C𝔽) (φ : 𝒟) :
    support (dilationWeight χ φ) ⊆ logIdeleClassNorm F '' tsupport φ.val := by
  intro y hy
  by_contra hn
  apply hy
  have h0 : ∀ h : C₁, φ.val (σC(y) * h.val) * (χ h.val : ℂ) = 0 := fun h ↦ by
    rw [image_eq_zero_of_notMem_tsupport fun hm ↦ hn ⟨_, hm, dil_logNorm_section y h⟩, zero_mul]
  simp only [dilationWeight, h0, integral_zero, mul_zero]

/-- The logarithmic idele class norm is continuous. -/
private theorem dil_logNorm_continuous : Continuous (logIdeleClassNorm F) :=
  Real.continuousOn_log.comp_continuous
    (NNReal.continuous_coe.comp (Units.continuous_val.comp (m𝔽).continuous))
    fun _ ↦ (NNReal.coe_pos.mpr (Units.zero_lt _)).ne'

/-- Paper: (9.3.1.2), p. 419. The dilation weight of a test has compact support.
Reconstruction: it vanishes off the logarithmic norms of the support of the test. -/
theorem hasCompactSupport_dilationWeight (χ : PontryaginDual C𝔽) (φ : 𝒟) :
    HasCompactSupport (dilationWeight χ φ) :=
  HasCompactSupport.intro ((show IsCompact (tsupport φ.val) from φ.property.2).image
    dil_logNorm_continuous) fun _ hy ↦ notMem_support.mp fun h ↦ hy (dil_weight_support χ φ h)

/-- Paper: (11.3.1.4), p. 494. The dilation weight of a test supported at norms `≥ 1` is
supported in `[0, ∞)`.
Reconstruction: it vanishes off the logarithmic norms of the support of the test. -/
theorem tsupport_dilationWeight_subset (χ : PontryaginDual C𝔽) (φ : 𝒟)
    (hφ : tsupport φ.val ⊆ {g : C𝔽 | 1 ≤ ((ideleClassNorm F g).val : ℝ)}) :
    tsupport (dilationWeight χ φ) ⊆ Ici 0 := by
  have hK : IsCompact (logIdeleClassNorm F '' tsupport φ.val) :=
    (show IsCompact (tsupport φ.val) from φ.property.2).image dil_logNorm_continuous
  refine (closure_minimal (dil_weight_support χ φ) hK.isClosed).trans ?_
  rintro _ ⟨g, hg, rfl⟩
  exact Real.log_nonneg (hφ hg)

/-- Translations by norm-one classes act on the strip images of polar tests by the
character. -/
private theorem dil_isotypic (χ : PontryaginDual C𝔽) (hα : 0 ≤ α) (hs : 0 ≤ s)
    (u : P₀ →ₗ[ℂ] Strip(α, s))
    (hu : ∀ b, (u b : C𝔽 → ℂ) =ᵐ[μ𝔽]
      modulationWeight m𝔽 (1/2) (homogeneousAdelicTheta (χ.comp res) b.val))
    (h : C₁) (f : P₀) :
    hardySobolevTranslation μ𝔽 m𝔽 (-α) α s (neg_nonpos.mpr hα |>.trans hα) hs h.val (u f) =
      (χ h.val : ℂ) • u f := by
  have hν : intervalSobolevMeasure μ𝔽 L (-α) α s ≪ μ𝔽 := withDensity_absolutelyContinuous _ _
  apply Lp.ext
  have h1 := Lp.coeFn_smul (χ h.val : ℂ) (u f)
  have h2 := hν.ae_eq (hardySobolevTranslation_apply μ𝔽 m𝔽 (-α) α s
    (neg_nonpos.mpr hα |>.trans hα) hs h.val (u f))
  have h3 := hν.ae_eq ((measurePreserving_mul_left μ𝔽 h.val⁻¹).quasiMeasurePreserving.ae_eq_comp
    (hu f))
  have h4 := hν.ae_eq (hu f)
  filter_upwards [h1, h2, h3, h4] with x e1 e2 e3 e4
  rw [e2, e1, Pi.smul_apply, e4]
  rw [show (u f : C𝔽 → ℂ) (h.val⁻¹ * x) = modulationWeight m𝔽 (1/2)
    (homogeneousAdelicTheta (χ.comp res) f.val) (h.val⁻¹ * x) from e3]
  change (((ideleClassNorm F (h.val⁻¹ * x)).val : ℝ) ^ (1 / 2 : ℝ) : ℝ) *
      homogeneousAdelicTheta (χ.comp res) f.val (h.val⁻¹ * x) =
    (χ h.val : ℂ) * ((((ideleClassNorm F x).val : ℝ) ^ (1 / 2 : ℝ) : ℝ) *
      homogeneousAdelicTheta (χ.comp res) f.val x)
  rw [homogeneousAdelicTheta_homogeneous (χ.comp res) f.val h x, map_mul, map_inv,
    MonoidHom.mem_ker.mp h.property, inv_one, one_mul]
  change _ * ((χ h.val : ℂ) * _) = _
  ring

/-- The isotypy extends to the closure of the strip images. -/
private theorem dil_isotypic_closure (χ : PontryaginDual C𝔽) (hα : 0 ≤ α) (hs : 0 ≤ s)
    (u : P₀ →ₗ[ℂ] Strip(α, s))
    (hu : ∀ b, (u b : C𝔽 → ℂ) =ᵐ[μ𝔽]
      modulationWeight m𝔽 (1/2) (homogeneousAdelicTheta (χ.comp res) b.val))
    (x : Strip(α, s)) (hx : x ∈ (LinearMap.range u).topologicalClosure) (h : C₁) :
    hardySobolevTranslation μ𝔽 m𝔽 (-α) α s (neg_nonpos.mpr hα |>.trans hα) hs h.val x =
      (χ h.val : ℂ) • x := by
  let τ := hardySobolevTranslation μ𝔽 m𝔽 (-α) α s (neg_nonpos.mpr hα |>.trans hα) hs h.val
  have hcl : IsClosed {x : Strip(α, s) | τ x = (χ h.val : ℂ) • x} :=
    isClosed_eq τ.continuous (continuous_const_smul _)
  have hsub : (LinearMap.range u : Set Strip(α, s)) ⊆ {x | τ x = (χ h.val : ℂ) • x} := by
    rintro _ ⟨f, rfl⟩
    exact dil_isotypic χ hα hs u hu h f
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hx
  exact closure_minimal hsub hcl hx

/-- The regularized action is the Bochner integral of the translations against the test. -/
private theorem dil_conv_eq_integral (hα : 0 ≤ α) (hs : 0 ≤ s) (φ : 𝒟) (x : Strip(α, s)) :
    conv(hα, hs, φ) x = ∫ g, φ.val g •
      hardySobolevTranslation μ𝔽 m𝔽 (-α) α s (neg_nonpos.mpr hα |>.trans hα) hs g x ∂μ𝔽 := by
  have hi : Integrable φ.val μ𝔽 :=
    (dil_test_continuous φ).integrable_of_hasCompactSupport φ.property.2
  let A : Strip(α, s) →L[ℂ] Strip(α, s) := conv(hα, hs, φ)
  exact hardySobolev_eq_integral_translation_of_convolution μ𝔽 m𝔽 (-α) α s _ hs hi φ.property.2
    A (fun v ↦ hardySobolevTestAction_apply μ𝔽 m𝔽 (-α) α s _ hs φ v) x

/-- Paper: (9.3.1.2), p. 419, and (11.3.1.4), p. 494. On the closure of the half-twisted theta
images, the convolution by a test is the Bochner integral of the strip dilations against the
dilation weight: `A(φ) x = ∫ ψ(y) T(y) x dy`.
Reconstruction: the regularized action is the integral of the translations against `φ`
(`hardySobolev_eq_integral_translation_of_convolution`); disintegrate it along the canonical
section and the norm-one classes (`integral_ideleClass_eq_integral_log_norm`) and use that the
norm-one classes act on the closure of the theta images by the character. -/
theorem stripConvolution_eq_integral_stripDilation (χ : PontryaginDual C𝔽) (hα : 0 ≤ α) (hs : 0 ≤ s)
    (u : P₀ →ₗ[ℂ] Strip(α, s))
    (hu : ∀ b, (u b : C𝔽 → ℂ) =ᵐ[μ𝔽]
      modulationWeight m𝔽 (1/2) (homogeneousAdelicTheta (χ.comp res) b.val))
    (φ : 𝒟) (x : Strip(α, s)) (hx : x ∈ (LinearMap.range u).topologicalClosure) :
    conv(hα, hs, φ) x = ∫ y, dilationWeight χ φ y • stripDilation χ hα hs y x := by
  let τ := hardySobolevTranslation μ𝔽 m𝔽 (-α) α s (neg_nonpos.mpr hα |>.trans hα) hs
  have hτ : Continuous fun p : C𝔽 × Strip(α, s) ↦ τ p.1 p.2 :=
    (exists_hardySobolevTranslation μ𝔽 m𝔽 (-α) α s (neg_nonpos.mpr hα |>.trans hα) hs).choose_spec.2
  have hτc : Continuous fun g ↦ τ g x := hτ.comp (continuous_id.prodMk continuous_const)
  have hφc := dil_test_continuous φ
  have hint1 : Integrable (fun g ↦ φ.val g • τ g x) μ𝔽 :=
    (hφc.smul hτc).integrable_of_hasCompactSupport φ.property.2.smul_right
  have hint2 : Integrable (fun y ↦ dilationWeight χ φ y • stripDilation χ hα hs y x) :=
    ((continuous_dilationWeight χ φ).smul
      (continuous_stripDilation_apply χ hα hs x)).integrable_of_hasCompactSupport
      (hasCompactSupport_dilationWeight χ φ).smul_right
  rw [dil_conv_eq_integral hα hs]
  refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr fun δ ↦ ?_
  rw [← δ.integral_comp_comm hint1, ← δ.integral_comp_comm hint2]
  simp only [map_smul, smul_eq_mul]
  have hint3 : Integrable (fun g ↦ φ.val g * δ (τ g x)) μ𝔽 :=
    (hφc.mul (δ.continuous.comp hτc)).integrable_of_hasCompactSupport φ.property.2.mul_right
  rw [integral_ideleClass_eq_integral_log_norm
    (fun t ↦ (QuotientGroup.mk (canonicalIdeleNormSection F t) : C𝔽)) continuous_dil_class
    dil_classNorm (fun g ↦ φ.val g * δ (τ g x)) (hφc.mul (δ.continuous.comp hτc)) hint3]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  have hinner (h : C₁) : φ.val (σC(y) * h.val) * δ (τ (σC(y) * h.val) x) =
      (φ.val (σC(y) * h.val) * (χ h.val : ℂ)) * δ (τ σC(y) x) := by
    rw [map_mul, mul_apply_eq_comp, dil_isotypic_closure χ hα hs u hu x hx h,
      map_smul, map_smul, smul_eq_mul]
    ring
  change (∫ h : C₁, φ.val (σC(y) * h.val) * δ (τ (σC(y) * h.val) x)
      ∂normOneIdeleClassTamagawaMeasure F) = _
  simp only [hinner]
  rw [integral_mul_const]
  change _ = dilationWeight χ φ y * δ (((Real.exp (y / 2) : ℂ) * ((χ σC(y) : ℂ))⁻¹) • τ σC(y) x)
  rw [map_smul, smul_eq_mul]
  simp only [dilationWeight]
  have he : (Real.exp (-(y / 2)) : ℂ) * (Real.exp (y / 2) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, Complex.ofReal_one]
  have hχ : (χ σC(y) : ℂ) * ((χ σC(y) : ℂ))⁻¹ = 1 := mul_inv_cancel₀ (Circle.coe_ne_zero _)
  generalize (∫ h : C₁, φ.val (σC(y) * h.val) * (χ h.val : ℂ) ∂normOneIdeleClassTamagawaMeasure F)
    = I
  generalize δ (τ σC(y) x) = d
  linear_combination (-(I * d) * (χ σC(y) : ℂ) * ((χ σC(y) : ℂ))⁻¹) * he - I * d * hχ

end Convolution

section Moments

/-- Differentiation under the integral of the two-sided Laplace transform of a continuous
compactly supported function. -/
private theorem dil_iteratedDeriv_laplace (G : ℝ → ℂ) (hG : Continuous G)
    (hc : HasCompactSupport G) (l : ℕ) :
    iteratedDeriv l (fun z : ℂ ↦ ∫ y : ℝ, G y * Complex.exp (y * z)) =
      fun z ↦ ∫ y : ℝ, G y * (y : ℂ) ^ l * Complex.exp (y * z) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [iteratedDeriv_succ, ih]
    funext z₀
    have hK : IsCompact (tsupport G ×ˢ Metric.closedBall z₀ 1) :=
      IsCompact.prod hc (isCompact_closedBall z₀ 1)
    have hfc : Continuous fun p : ℝ × ℂ ↦ (p.1 : ℂ) ^ (l + 1) * Complex.exp (p.1 * p.2) :=
      ((Complex.continuous_ofReal.comp continuous_fst).pow _).mul (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_snd))
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hfc.continuousOn
    have hcont (k : ℕ) (z : ℂ) :
        Continuous fun y : ℝ ↦ G y * (y : ℂ) ^ k * Complex.exp (y * z) :=
      (hG.mul (Complex.continuous_ofReal.pow k)).mul
        (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))
    have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (x₀ := z₀)
      (F := fun z y ↦ G y * (y : ℂ) ^ l * Complex.exp (y * z))
      (F' := fun z y ↦ G y * (y : ℂ) ^ (l + 1) * Complex.exp (y * z))
      (bound := fun y ↦ ‖G y‖ * C) (Metric.closedBall_mem_nhds z₀ one_pos)
      (.of_forall fun z ↦ (hcont l z).aestronglyMeasurable)
      ((hcont l z₀).integrable_of_hasCompactSupport (hc.mul_right.mul_right))
      (hcont (l + 1) z₀).aestronglyMeasurable
      (.of_forall fun y z hz ↦ by
        by_cases hy : y ∈ tsupport G
        · rw [mul_assoc, norm_mul]
          exact mul_le_mul_of_nonneg_left (hC (y, z) ⟨hy, hz⟩) (norm_nonneg _)
        · rw [image_eq_zero_of_notMem_tsupport hy]
          simp)
      ((hG.integrable_of_hasCompactSupport hc).norm.mul_const C)
      (.of_forall fun y z _ ↦ by
        have h1 : HasDerivAt (fun z : ℂ ↦ Complex.exp (y * z)) (Complex.exp (y * z) * y) z := by
          have h2 := ((hasDerivAt_id z).const_mul (y : ℂ)).cexp
          simp only [id, mul_one] at h2
          exact h2
        convert h1.const_mul (G y * (y : ℂ) ^ l) using 1
        ring)
    exact hd.2.deriv

/-- The test Mellin transform is the two-sided Laplace transform of `e^{y/2} ψ(y)`. -/
private theorem dil_mellin_eq (χ : PontryaginDual C𝔽) (φ : 𝒟) (z : ℂ) :
    nuclearityTestMellin χ φ z =
      ∫ y : ℝ, ((Real.exp (y / 2) : ℂ) * dilationWeight χ φ y) * Complex.exp (y * z) := by
  have hφc := dil_test_continuous φ
  change (∫ g, φ.val g * ideleClassNormTwist χ z g ∂μ𝔽) = _
  rw [integral_ideleClass_eq_integral_log_norm
    (fun t ↦ (QuotientGroup.mk (canonicalIdeleNormSection F t) : C𝔽)) continuous_dil_class
    dil_classNorm (fun g ↦ φ.val g * ideleClassNormTwist χ z g)
    (hφc.mul (ideleClassNormTwist χ z).continuous) ((nuclearityTestMellin_integrable χ φ).1 z)]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  have htw (h : C₁) : φ.val (σC(y) * h.val) * ideleClassNormTwist χ z (σC(y) * h.val) =
      ((χ σC(y) : ℂ) * Complex.exp (y * z)) * (φ.val (σC(y) * h.val) * (χ h.val : ℂ)) := by
    have hh : ideleClassNormTwist χ z h.val = (χ h.val : ℂ) := by
      change (χ h.val : ℂ) * (((ideleClassNorm F h.val).val : ℝ) : ℂ) ^ z = _
      rw [MonoidHom.mem_ker.mp h.property]
      simp
    rw [map_mul, dil_twist_section, hh]
    ring
  change (∫ h : C₁, φ.val (σC(y) * h.val) * ideleClassNormTwist χ z (σC(y) * h.val)
      ∂normOneIdeleClassTamagawaMeasure F) = _
  simp only [htw]
  rw [integral_const_mul]
  simp only [dilationWeight]
  have he : (Real.exp (y / 2) : ℂ) * (Real.exp (-(y / 2)) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one]
  generalize (∫ h : C₁, φ.val (σC(y) * h.val) * (χ h.val : ℂ) ∂normOneIdeleClassTamagawaMeasure F)
    = I
  linear_combination (-(χ σC(y) : ℂ) * Complex.exp (y * z) * I) * he

/-- Paper: Equation (7.4.1.1), p. 366, and (11.2.2.12), p. 491. The moments of the dilation
weight against `e^{ity}` are the derivatives of the test Mellin transform at `it - 1/2`:
`∫ ψ(y) e^{ity} y^l dy = M_φ^{(l)}(it - 1/2)`.
Reconstruction: the test Mellin transform is the two-sided Laplace transform of `e^{y/2} ψ(y)`
(the disintegration `integral_ideleClass_eq_integral_log_norm`); differentiate under the
integral. -/
theorem integral_dilationWeight_mul_cexp_mul_pow (χ : PontryaginDual C𝔽) (φ : 𝒟) (t : ℝ) (l : ℕ) :
    ∫ y, dilationWeight χ φ y * Complex.exp ((t : ℂ) * (y : ℂ) * Complex.I) * (y : ℂ) ^ l =
      iteratedDeriv l (nuclearityTestMellin χ φ) ((t : ℂ) * Complex.I - 1 / 2) := by
  let G := fun y : ℝ ↦ (Real.exp (y / 2) : ℂ) * dilationWeight χ φ y
  have hG : Continuous G := (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
    (continuous_id.div_const 2))).mul (continuous_dilationWeight χ φ)
  have hGc : HasCompactSupport G := (hasCompactSupport_dilationWeight χ φ).mul_left
  have hM : nuclearityTestMellin χ φ = fun z ↦ ∫ y : ℝ, G y * Complex.exp (y * z) :=
    funext (dil_mellin_eq χ φ)
  rw [hM, dil_iteratedDeriv_laplace G hG hGc l]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  simp only [G]
  have hsplit : (y : ℂ) * ((t : ℂ) * Complex.I - 1 / 2) =
      (t : ℂ) * (y : ℂ) * Complex.I + ((-(y / 2) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hsplit, Complex.exp_add, ← Complex.ofReal_exp]
  have he : (Real.exp (y / 2) : ℂ) * (Real.exp (-(y / 2)) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one]
  linear_combination (-(dilationWeight χ φ y) * Complex.exp ((t : ℂ) * (y : ℂ) * Complex.I) *
    (y : ℂ) ^ l) * he

end Moments

/-! ### The frozen statements -/

/-- Paper: (10.1.1.2), p. 434. The half-twisted strip map of polar tests factors through the
homogeneous theta classes.
Reconstruction: two elements of `Lp` that agree almost everywhere are equal. -/
theorem stripMap_eq_of_thetaClass_eq (χ : PontryaginDual C𝔽) {α s : ℝ}
    (u : P₀ →ₗ[ℂ] Strip(α, s))
    (hu : ∀ b, (u b : C𝔽 → ℂ) =ᵐ[μ𝔽]
      modulationWeight m𝔽 (1/2) (homogeneousAdelicTheta (χ.comp res) b.val))
    (f g : P₀) (h : θq(χ) f = θq(χ) g) : u f = u g := by
  have hθ := (dil_thetaClass_eq_iff χ f g).mp h
  apply Lp.ext
  refine (withDensity_absolutelyContinuous _ _).ae_eq ((hu f).trans ?_)
  rw [hθ]
  exact (hu g).symm

/-- Paper: Definition 9.3.1.1, p. 419, (9.3.1.2), p. 419, and (11.3.1.3), p. 494. The forward
dilations of polar tests by the canonical section of the idele norm,
normalized by the character: linear maps `Dil y` of the polar tests that commute with every
principal value on theta classes, keep every box for `y ≥ 0`, descend to the theta classes and keep every
theta denominator, and act on the orbital jets by `e^{ity}` times the binomial unipotent
matrix. On every half-twisted strip they are induced by locally bounded, strongly continuous
operators `T y`, and the convolution by a test supported at norms `≥ 1` is, on the closure of
the theta images, the integral of the `T y` against a compactly supported weight `ψ` on
`[0, ∞)` whose moments are the derivatives of the test Mellin transform at `it - 1/2`.
Reconstruction: `Dil y f` is `χ(σ(e^y))⁻¹ f(σ(e^y)⁻¹ ·)` with `σ = canonicalIdeleNormSection`
(an archimedean idele, so the box shrinks and the principal values commute,
`globalThetaPrincipalValue_equivariant`); `T y` is the matching multiple of
`hardySobolevTranslation`; `ψ` integrates the test over the norm-one classes, on which the
theta images transform by `ω`. -/
theorem adelePolar_forwardDilation (χ : PontryaginDual C𝔽) :
    let ω := χ.comp res
    ∃ Dil : ℝ → P₀ →ₗ[ℂ] P₀,
      (∀ (y : ℝ) (T : Finset V) (f : P₀),
        θq(χ) (Dil y (adelePolarPrincipalValue T f)) =
          θq(χ) (adelePolarPrincipalValue T (Dil y f))) ∧
      (∀ y, 0 ≤ y → ∀ (S : Finset V) (X : ℝ), ∀ f ∈ primaryDivisorialAbsolutePWTests (F := F) S X,
        Dil y f ∈ primaryDivisorialAbsolutePWTests (F := F) S X) ∧
      (∀ (y : ℝ) (f : P₀), θq(χ) f = 0 → θq(χ) (Dil y f) = 0) ∧
      (∀ (y : ℝ) (U : Finset V) (f : P₀), θq(χ) f ∈ divisorialThetaStage ω U →
        θq(χ) (Dil y f) ∈ divisorialThetaStage ω U) ∧
      (∀ (y : ℝ) (f : P₀) (t : ℝ) (k : ℕ),
        jet(χ, t, k, Dil y f) = Complex.exp ((t : ℂ) * (y : ℂ) * Complex.I) *
          ∑ i ∈ Finset.range (k + 1), (k.choose i : ℂ) * (y : ℂ) ^ (k - i) * jet(χ, t, i, f)) ∧
      ∀ {α s : ℝ} (hα : 0 ≤ α) (hs : 0 ≤ s) (u : P₀ →ₗ[ℂ] Strip(α, s)),
        (∀ b, (u b : C𝔽 → ℂ) =ᵐ[μ𝔽]
          modulationWeight m𝔽 (1/2) (homogeneousAdelicTheta ω b.val)) →
        ∃ T : ℝ → Strip(α, s) →L[ℂ] Strip(α, s),
          (∀ Y : ℝ, ∃ C : ℝ, ∀ y, 0 ≤ y → y ≤ Y → ‖T y‖ ≤ C) ∧
          (∀ x, Continuous fun y ↦ T y x) ∧
          (∀ (y : ℝ) (f : P₀), u (Dil y f) = T y (u f)) ∧
          ∀ φ : 𝒟, tsupport φ.val ⊆ {g : C𝔽 | 1 ≤ ((ideleClassNorm F g).val : ℝ)} →
            ∃ ψ : ℝ → ℂ, Continuous ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ Set.Ici 0 ∧
              (∀ x ∈ (LinearMap.range u).topologicalClosure,
                conv(hα, hs, φ) x = ∫ y, ψ y • T y x) ∧
              ∀ (t : ℝ) (l : ℕ), ∫ y, ψ y * Complex.exp ((t : ℂ) * (y : ℂ) * Complex.I) *
                (y : ℂ) ^ l = iteratedDeriv l (nuclearityTestMellin χ φ)
                  ((t : ℂ) * Complex.I - 1 / 2) := by
  intro ω
  refine ⟨adelePolarDilation χ, fun y T f ↦ dil_pv χ y T f,
    fun y hy S X f hf ↦ adelePolarDilation_mem_absolutePWTests χ hy S X f hf,
    fun y f hf ↦ dil_ker χ y f hf, fun y U f hf ↦ dil_stage χ y U f hf,
    fun y f t k ↦ orbitalJet_adelePolarDilation χ y f t k, ?_⟩
  intro α s hα hs u hu
  refine ⟨stripDilation χ hα hs, dil_strip_bound χ hα hs, continuous_stripDilation_apply χ hα hs,
    stripMap_adelePolarDilation χ hα hs u hu, fun φ hφ ↦ ⟨dilationWeight χ φ,
      continuous_dilationWeight χ φ, hasCompactSupport_dilationWeight χ φ,
      tsupport_dilationWeight_subset χ φ hφ,
      fun x hx ↦ stripConvolution_eq_integral_stripDilation χ hα hs u hu φ x hx,
      fun t l ↦ integral_dilationWeight_mul_cexp_mul_pow χ φ t l⟩⟩

end RiemannMasullo
