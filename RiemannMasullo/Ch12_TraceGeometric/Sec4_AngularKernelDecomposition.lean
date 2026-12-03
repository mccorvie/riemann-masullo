module

public import RiemannMasullo.Ch12_TraceGeometric.Sec4_OrbitalMassContinuity
import RiemannMasullo.Ch12_TraceGeometric.Sec4_FixedAnnulusOrbit
import RiemannMasullo.Ch12_TraceGeometric.Sec4_RadialOrbitLinear
import RiemannMasullo.ForMathlib.MeasureTheory.Function.L1Space.Continuous
import RiemannMasullo.AppC_LCTVS.Sec1
import RiemannMasullo.AppC_LCTVS.Sec2a
import RiemannMasullo.AppD_SchwartzBruhat.Sec3b
import RiemannMasullo.ForMathlib.Analysis.Fourier.CompactGroup
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# The orbit kernel at a fixed annulus depends continuously on the lift

Row C2 of the uniform domination of the projection defects over the angular types in Theorem
12.4.1.1 (#7354), first half. At a fixed annulus, with a modulated spatial cutoff `ρ` and a
smooth frequency profile `b`, the value at one pair of points of the orbit kernel of a compact
lift `f`, `Σ_ξ K_f(x, ξ y)`, is a continuous linear functional of `f`
(`exists_continuousLinearMap_sLocalTraceOrbitKernel`). Each term is the integral of the Fourier
transform of the translated test against a bounded symbol
(`sLocalTraceCutoffKernel_scaled_radial_fourier`), hence continuous on every Fréchet stage of
the compact tests by Fatou's lemma; the sum converges absolutely for every lift
(`exists_sLocalTrace_halfDensityOrbitKernel_fixed_annulus_data`), and the compact test space is
barrelled. This is the method of `Sec4_OrbitalMassContinuity` for the off-diagonal kernel.

Consequently the orbit kernels can be summed along every convergent series of lifts
(`hasSum_sLocalTraceOrbitKernel_of_hasSum`), in particular along the normal angular series of a
lift (`exists_sLocalTrace_normalAngularLifts_of_lift`). Along a normally convergent series of
lifts `vω` of the angular pieces, whose kernels have the angular types `ω` in the first variable,
the average of the kernel of the whole lift against a type `ω` over the norm-one group is the
kernel of `vω` (`integral_star_character_mul_sLocalTraceOrbitKernel`): the values on one orbit
of the norm-one group are bounded by one continuous seminorm of the lift (the kernels are
continuous and the compact test space is barrelled), so the series can be integrated term by
term, and distinct characters are orthogonal.
-/

@[expose] public noncomputable section

open Filter Function IsDedekindDomain MeasureTheory NumberField Set
open scoped BigOperators ENNReal NNReal NumberField.AdeleRing Topology

namespace RiemannMasullo

set_option maxSynthPendingDepth 8
set_option quotPrecheck false

variable {F : Type*} [Field F] [NumberField F]
  {S : Finset (HeightOneSpectrum (𝓞 F))}

local notation "A" => SAdeleRing F S
local notation "I" => (SAdeleRing F S)ˣ
local notation "H" => sProjectedDiagonal F S
local notation "J" => SIdeleQuotient F S
local notation "Q" => continuousSIdeleQuotientNorm F S
local notation "νA" => sAdditiveTamagawaMeasure F S
local notation "ψ" => sAdeleStandardCharacter F S
local notation "fourierA" => tamagawaFourier νA ψ
local notation "normS(" x ")" => (((sIdeleNorm F S x).val : ℝ))
local notation "modS(" z ")" => ((∏ w : InfinitePlace F, ‖(z : A).1 w‖ ^ InfinitePlace.mult w) *
  ∏ v : S, ‖(z : A).2 v‖)
local notation "𝒯" => BruhatCompactSupport I
local notation "orbitOrder" => 2 * (((∑ w : InfinitePlace F, w.mult) + Fintype.card S) + 1)
local notation "raw(" f "," ρ "," b ")" =>
  sLocalTraceCutoffKernel f (fun a ↦ ((ρ (QuotientGroup.mk a) : ℝ) : ℂ))
    (fun w : A ↦ b (modS(w)))

attribute [local instance] instSAdeleMeasurableSpaceSec1 instSIdeleLocallyCompactSec1
  instSIdeleSecondCountableSec1 instSIdeleQuotientMeasurableSpaceSec1
  instSIdeleQuotientBorelSpaceSec1 instSIdeleQuotientT2Sec1
  instSIdeleQuotientLocallyCompactSec1 instSIdeleQuotientSecondCountableSec1

local instance instSIdeleT2AngularKernel : T2Space I := (sIdeleGroup_description F S).2.1

/-- The modulus of an S-adele is continuous. -/
private theorem continuous_modS : Continuous fun z : A ↦ modS(z) :=
  (continuous_finsetProd _ fun w _ ↦
    ((continuous_apply w).comp continuous_fst).norm.pow _).mul
  (continuous_finsetProd _ fun v _ ↦ ((continuous_apply v).comp continuous_snd).norm)

/-- The standard character of the S-adeles is continuous. -/
private theorem continuous_sAdeleCharacter (c : A) :
    Continuous fun w : A ↦ (ψ (w * c) : ℂ) := by
  obtain ⟨e, he, _⟩ := sAdditiveTamagawaMeasure_selfDual F S
  let χ := e (Multiplicative.ofAdd (1 : A))
  have hχ (x : A) : χ (Multiplicative.ofAdd x) = ψ x := by simpa using he 1 x
  have h : (fun w : A ↦ (ψ (w * c) : ℂ)) = fun w ↦ (χ (Multiplicative.ofAdd (w * c)) : ℂ) :=
    funext fun w ↦ by rw [hχ]
  rw [h]
  exact continuous_subtype_val.comp
    (χ.continuous.comp (continuous_ofAdd.comp (continuous_id.mul continuous_const)))

/-- On a first countable barrelled space mapped continuously and linearly into the compact
tests, one value of the radial cutoff kernel is continuous. -/
private theorem continuous_cutoffKernel_comp {X : Type*} [AddCommGroup X] [Module ℂ X]
    [TopologicalSpace X] [IsTopologicalAddGroup X] [FirstCountableTopology X]
    [BarrelledSpace ℂ X] (ι : X →ₗ[ℂ] 𝒯) (hι : Continuous ι) (ρ : I → ℂ) (b : ℝ → ℂ)
    (hb : Continuous b) {B : ℝ} (hB : ∀ t, 0 ≤ t → ‖b t‖ ≤ B) (x : I) (y : A) :
    Continuous (fun u ↦ sLocalTraceCutoffKernel (ι u) ρ (fun w ↦ b (modS(w))) x y) := by
  let : BorelSpace A := sAdeleRing_borelSpace
  let g (w : A) : ℂ := b (modS(w) / normS(x)) * (ψ (w * ((x⁻¹).val * y - 1)) : ℂ)
  have hgc : Continuous g :=
    (hb.comp (continuous_modS.div_const _)).mul (continuous_sAdeleCharacter _)
  have hgb : ∀ w, ‖g w‖ ≤ B := fun w ↦ by
    have h0 : 0 ≤ modS(w) / normS(x) := div_nonneg (by positivity) (by positivity)
    simpa [g, norm_mul] using hB _ h0
  have hlin : IsLinearMap ℂ (fun (u : X) (w : A) ↦ g w * fourierA (sLocalTraceEta (ι u) 1) w) :=
    ⟨fun u v ↦ funext fun w ↦ by
        simp only [Pi.add_apply, ι.map_add, (isLinearMap_fourierEta 1 w).map_add, mul_add],
      fun c u ↦ funext fun w ↦ by
        simp only [Pi.smul_apply, ι.map_smul, (isLinearMap_fourierEta 1 w).map_smul,
          smul_eq_mul]
        ring⟩
  have h := linearContinuous_integral_of_continuous_eval νA
    (fun u w ↦ g w * fourierA (sLocalTraceEta (ι u) 1) w) hlin
    (fun u ↦ (sLocalTraceEta_fourier_integrable (ι u) 1).bdd_mul hgc.aestronglyMeasurable
      (ae_of_all _ hgb))
    (fun w ↦ continuous_const.mul (continuous_fourierEta_comp ι hι 1 w))
  have hc : Continuous fun u ↦ (ρ x * (sLocalTraceMeasureFactor S : ℂ) / (normS(x) : ℂ)) *
      ∫ w, g w * fourierA (sLocalTraceEta (ι u) 1) w ∂νA := continuous_const.mul h.2
  refine hc.congr fun u ↦ ?_
  rw [sLocalTraceCutoffKernel_scaled_radial_fourier (ι u) ρ b x y]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
  change g w * _ = _
  simp only [g]
  ring

/-- One value of the radial cutoff kernel is bounded by a continuous seminorm of the lift. -/
private theorem exists_continuous_seminorm_cutoffKernel (ρ : I → ℂ) (b : ℝ → ℂ)
    (hb : Continuous b) {B : ℝ} (hB : ∀ t, 0 ≤ t → ‖b t‖ ≤ B) (x : I) (y : A) :
    ∃ p : Seminorm ℂ 𝒯, Continuous p ∧
      ∀ f, p f = ‖sLocalTraceCutoffKernel f ρ (fun w ↦ b (modS(w))) x y‖ := by
  let Λ := (sLocalTraceCutoffKernel_radial_lift_isLinear ρ b hb hB x y).mk' _
  refine ⟨(normSeminorm ℂ ℂ).comp Λ, ?_, fun _ ↦ rfl⟩
  refine continuous_seminorm_of_isStrictLFSpace bruhatCompactSupport_strictLF _ fun U hU ↦ ?_
  have : BarrelledSpace ℂ U := isFrechetTVS_barrelled hU
  obtain ⟨_, _, hmetr, _⟩ := hU
  have : TopologicalSpace.MetrizableSpace U := hmetr
  exact (continuous_cutoffKernel_comp U.subtype continuous_subtype_val ρ b hb hB x y).norm

/-- Paper: Theorem 12.4.1.1, Step II, p. 517. At a fixed annulus, with a modulated spatial
cutoff `ρ` and a smooth frequency profile `b` with a plateau at `0`, the value at `(x, y)` of the
orbit kernel `Σ_ξ K_f(x, ξ y)` of a compact lift `f` is a continuous linear functional of `f`
(row C2 of #7354).
Reconstruction: p. 515 reduces to homogeneous tests "without loss of generality" (ERRATA I394);
summing the per-type operators over the angular series of a general test needs that the kernels
depend continuously on the lift. The proof is the one of
`exists_continuousLinearMap_fixedAnnulus_smoothMass_difference`. -/
theorem exists_continuousLinearMap_sLocalTraceOrbitKernel (b : ℝ → ℂ) {Λ ερ εb Cb : ℝ}
    {ρ : J → ℝ} (hρ : IsModulatedCutoff Q Λ ερ ρ) (hb : ContDiff ℝ orbitOrder b)
    (hε : 0 < εb) (hplateau : EqOn b (fun _ ↦ b 0) (Icc 0 εb))
    (hderiv : ∀ j ≤ orbitOrder, ∀ r, 0 ≤ r → ‖iteratedDeriv j b r‖ ≤ Cb) (x y : I) :
    ∃ E : 𝒯 →L[ℂ] ℂ, ∀ f : 𝒯,
      HasSum (fun ξ : H ↦ raw(f,ρ,b) x (ξ.val * y).val) (E f) := by
  have hbound (t : ℝ) (ht : 0 ≤ t) : ‖b t‖ ≤ Cb := by
    simpa only [iteratedDeriv_zero] using hderiv 0 (Nat.zero_le _) t ht
  have hbc : Continuous b := hb.continuous
  choose p hpc hp using fun ξ : H ↦
    exists_continuous_seminorm_cutoffKernel (fun a ↦ ((ρ (QuotientGroup.mk a) : ℝ) : ℂ)) b hbc
      hbound x (ξ.val * y).val
  have hsum (f : 𝒯) : Summable (fun ξ : H ↦ ‖raw(f,ρ,b) x (ξ.val * y).val‖) := by
    have hdata := exists_sLocalTrace_halfDensityOrbitKernel_fixed_annulus_data (s := 0) f b hρ
      le_rfl hb hε hplateau hderiv
    obtain ⟨_, κ, _, _, _, _, _, _, _, hAbs, _⟩ := hdata
    exact (hAbs x y).1
  have hlin (ξ : H) := sLocalTraceCutoffKernel_radial_lift_isLinear
    (fun a ↦ ((ρ (QuotientGroup.mk a) : ℝ) : ℂ)) b hbc hbound x (ξ.val * y).val
  have hPex : ∃ P : Finset H → Seminorm ℂ 𝒯, ∀ s, P s = ∑ ξ ∈ s, p ξ := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨P, hPdef⟩ := hPex
  have hP (s : Finset H) (f : 𝒯) :
      P s f = ∑ ξ ∈ s, ‖raw(f,ρ,b) x (ξ.val * y).val‖ := by
    rw [hPdef]
    change FunLike.coeAddMonoidHom _ _ _ (∑ ξ ∈ s, p ξ) f = _
    simp only [map_sum, Finset.sum_apply, FunLike.coeAddMonoidHom_apply, hp]
  have hPc (s : Finset H) : Continuous (P s) := by
    rw [hPdef]
    exact Seminorm.continuous_finsetSum fun ξ _ ↦ hpc ξ
  have hbdd : BddAbove (range P) := by
    rw [Seminorm.bddAbove_range_iff]
    intro f
    refine ⟨∑' ξ : H, ‖raw(f,ρ,b) x (ξ.val * y).val‖, ?_⟩
    rintro _ ⟨s, rfl⟩
    exact (hP s f).trans_le ((hsum f).sum_le_tsum s fun _ _ ↦ norm_nonneg _)
  have : BarrelledSpace ℂ 𝒯 :=
    (lfSpace_quotient_properties.1 bruhatCompactSupport_strictLF).barrelled
  have hqc : Continuous ⇑(⨆ s, P s : Seminorm ℂ 𝒯) := by
    rw [Seminorm.coe_iSup_eq hbdd]
    exact Seminorm.continuous_iSup P hPc hbdd
  let E : 𝒯 →ₗ[ℂ] ℂ :=
    { toFun := fun f ↦ ∑' ξ : H, raw(f,ρ,b) x (ξ.val * y).val
      map_add' := fun f g ↦ by
        rw [← (hsum f).of_norm.tsum_add (hsum g).of_norm]
        exact tsum_congr fun ξ ↦ (hlin ξ).map_add f g
      map_smul' := fun a f ↦ by
        rw [RingHom.id_apply, smul_eq_mul, ← tsum_mul_left]
        exact tsum_congr fun ξ ↦ (hlin ξ).map_smul a f }
  have hle (f : 𝒯) : ‖E f‖ ≤ (⨆ s, P s : Seminorm ℂ 𝒯) f := by
    change ‖∑' ξ : H, raw(f,ρ,b) x (ξ.val * y).val‖ ≤ _
    refine (norm_tsum_le_tsum_norm (hsum f)).trans ?_
    refine Real.tsum_le_of_sum_le (fun _ ↦ norm_nonneg _) fun s ↦ ?_
    rw [← hP, Seminorm.iSup_apply hbdd]
    exact le_ciSup (Seminorm.bddAbove_range_iff.mp hbdd f) s
  have hc' : Continuous ((normSeminorm ℂ ℂ).comp E) := Seminorm.continuous_of_le hqc hle
  exact ⟨⟨E, (norm_withSeminorms ℂ ℂ).continuous_of_continuous_comp E fun _ ↦ hc'⟩,
    fun f ↦ (hsum f).of_norm.hasSum⟩

/-- Paper: Theorem 12.4.1.1, Step II, p. 517. Along a convergent series of compact lifts
`Σᵢ uᵢ = f`, the descended orbit kernels at a fixed annulus converge pointwise: if `κᵢ` and `κ`
are kernels on `J × J` with `κᵢ (x, y) = Σ_ξ K_{uᵢ}(x, ξ y)` and `κ (x, y) = Σ_ξ K_f(x, ξ y)`,
then `Σᵢ κᵢ (q, y) = κ (q, y)` for all `q`, `y` (row C2 of #7354).
Reconstruction: as for `exists_continuousLinearMap_sLocalTraceOrbitKernel`. -/
theorem hasSum_sLocalTraceOrbitKernel_of_hasSum (b : ℝ → ℂ) {Λ ερ εb Cb : ℝ} {ρ : J → ℝ}
    (hρ : IsModulatedCutoff Q Λ ερ ρ) (hb : ContDiff ℝ orbitOrder b) (hε : 0 < εb)
    (hplateau : EqOn b (fun _ ↦ b 0) (Icc 0 εb))
    (hderiv : ∀ j ≤ orbitOrder, ∀ r, 0 ≤ r → ‖iteratedDeriv j b r‖ ≤ Cb)
    {ι : Type*} (u : ι → 𝒯) (f : 𝒯) (hu : HasSum u f) (κ : ι → J → J → ℂ) (κf : J → J → ℂ)
    (hκ : ∀ i (x y : I), κ i (QuotientGroup.mk x) (QuotientGroup.mk y) =
      ∑' ξ : H, raw(u i,ρ,b) x (ξ.val * y).val)
    (hκf : ∀ x y : I, κf (QuotientGroup.mk x) (QuotientGroup.mk y) =
      ∑' ξ : H, raw(f,ρ,b) x (ξ.val * y).val) (q y : J) :
    HasSum (fun i ↦ κ i q y) (κf q y) := by
  obtain ⟨x₀, rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨y₀, rfl⟩ := QuotientGroup.mk_surjective y
  obtain ⟨E, hE⟩ := exists_continuousLinearMap_sLocalTraceOrbitKernel b hρ hb hε hplateau
    hderiv x₀ y₀
  simp only [hκ, hκf, (hE _).tsum_eq]
  exact hu.mapL E

section KernelAverage

local notation "J₁" => (sIdeleQuotientNorm F S).ker

private theorem isCompact_normOne_angularKernel : IsCompact (J₁ : Set J) :=
  (isProperMap_sIdeleQuotientNorm F S).isCompact_preimage (isCompact_singleton (x := 1))

local instance instCompactNormOneAngularKernel : CompactSpace J₁ :=
  isCompact_iff_compactSpace.mp isCompact_normOne_angularKernel

local instance instCountableDualAngularKernel : Countable (PontryaginDual J₁) := by
  let : LocallyCompactSpace J₁ := isCompact_normOne_angularKernel.isClosed.locallyCompactSpace
  let : SecondCountableTopology J₁ := Topology.IsInducing.subtypeVal.secondCountableTopology
  let : SecondCountableTopology Circle :=
    inferInstanceAs (SecondCountableTopology (Metric.sphere (0 : ℂ) 1))
  let : SecondCountableTopology (PontryaginDual J₁) :=
    (ContinuousMonoidHom.isEmbedding_toContinuousMap J₁ Circle).secondCountableTopology
  exact countable_of_Lindelof_of_discrete

/-- The masked radial cutoff kernel is the mask times the unmasked one. -/
private theorem sLocalTraceCutoffKernel_eq_mask_mul (f : 𝒯) (ρ : I → ℂ) (σ : A → ℂ) (x : I)
    (y : A) : sLocalTraceCutoffKernel f ρ σ x y =
      ρ x * sLocalTraceCutoffKernel f (fun _ ↦ 1) σ x y := by
  simp only [sLocalTraceCutoffKernel, one_mul]

/-- A descended orbit kernel is the mask times a continuous kernel at its representatives. -/
private theorem exists_continuous_orbitKernel_mask (b : ℝ → ℂ) {εb Cb : ℝ} (ρ : J → ℝ)
    (hb : ContDiff ℝ orbitOrder b) (hε : 0 < εb)
    (hplateau : EqOn b (fun _ ↦ b 0) (Icc 0 εb))
    (hderiv : ∀ j ≤ orbitOrder, ∀ r, 0 ≤ r → ‖iteratedDeriv j b r‖ ≤ Cb) (g : 𝒯) :
    ∃ κ₀ : J → J → ℂ, Continuous (uncurry κ₀) ∧ ∀ x y : I,
      ∑' ξ : H, raw(g,ρ,b) x (ξ.val * y).val =
        ((ρ (QuotientGroup.mk x) : ℝ) : ℂ) * κ₀ (QuotientGroup.mk x) (QuotientGroup.mk y) := by
  have horder : (2 : ℕ) ≤ orbitOrder := by omega
  have hb₂ : ContDiff ℝ (2 : ℕ) b := hb.of_le (by exact_mod_cast horder)
  obtain ⟨κ₀, hκ₀, hrep⟩ := exists_continuous_sLocalTraceOrbitSeries_radial g b hb₂ hε hplateau
    fun j hj ↦ hderiv j (hj.trans horder)
  refine ⟨κ₀, hκ₀, fun x y ↦ ?_⟩
  rw [hrep, ← tsum_mul_left]
  exact tsum_congr fun ξ ↦ sLocalTraceCutoffKernel_eq_mask_mul g _ _ x _

/-- Paper: Theorem 12.4.1.1, Step II, p. 517. Isolating one angular type in the orbit kernel of a
general lift (row C2 of #7354). Let `vω` be compact lifts, one for each angular type `ω`, with
sum `f`, normally summable in every continuous seminorm, and let `κω`, `κ` be the descended orbit
kernels of `vω` and `f` at a fixed annulus. If each `κω` has the type `ω` in its first variable,
`κω (q h, y) = ω(h)⁻¹ κω (q, y)`, then for every finite invariant measure `μ₁` on the norm-one
group, `∫ conj(ω(h)) κ(h⁻¹ q, y) dμ₁(h) = μ₁(J₁) κω (q, y)`.
Reconstruction: the paper sums the per-type identities over the angular types without argument
(p. 515, ERRATA I394). The values of the kernels on the orbit of `q` are bounded by one continuous
seminorm of the lift (`exists_continuousLinearMap_sLocalTraceOrbitKernel`, barrelledness), so
the series of kernels can be integrated term by term. -/
theorem integral_star_character_mul_sLocalTraceOrbitKernel (b : ℝ → ℂ) {Λ ερ εb Cb : ℝ}
    {ρ : J → ℝ} (hρ : IsModulatedCutoff Q Λ ερ ρ) (hb : ContDiff ℝ orbitOrder b)
    (hε : 0 < εb) (hplateau : EqOn b (fun _ ↦ b 0) (Icc 0 εb))
    (hderiv : ∀ j ≤ orbitOrder, ∀ r, 0 ≤ r → ‖iteratedDeriv j b r‖ ≤ Cb)
    (μ₁ : Measure J₁) [IsFiniteMeasure μ₁] [μ₁.IsMulLeftInvariant] [NeZero μ₁]
    (v : PontryaginDual J₁ → 𝒯) (f : 𝒯) (hv : HasSum v f)
    (hvn : ∀ p : Seminorm ℂ 𝒯, Continuous p → Summable fun om ↦ p (v om))
    (κ : PontryaginDual J₁ → J → J → ℂ) (κf : J → J → ℂ)
    (hκ : ∀ om (x y : I), κ om (QuotientGroup.mk x) (QuotientGroup.mk y) =
      ∑' ξ : H, raw(v om,ρ,b) x (ξ.val * y).val)
    (hκf : ∀ x y : I, κf (QuotientGroup.mk x) (QuotientGroup.mk y) =
      ∑' ξ : H, raw(f,ρ,b) x (ξ.val * y).val)
    (hcov : ∀ om (q y : J) (h : J₁), κ om (q * h.val) y = (om h : ℂ)⁻¹ * κ om q y)
    (om : PontryaginDual J₁) (q y : J) :
    ∫ h, star (om h : ℂ) * κf (h.val⁻¹ * q) y ∂μ₁ = (μ₁.real univ : ℂ) * κ om q y := by
  classical
  -- Representatives and the continuous functionals along the orbit of `q`.
  let xr (h : J₁) : I := Quotient.out (h.val⁻¹ * q)
  have hxr (h : J₁) : (QuotientGroup.mk (xr h) : J) = h.val⁻¹ * q := QuotientGroup.out_eq' _
  let yr : I := Quotient.out y
  have hyr : (QuotientGroup.mk yr : J) = y := QuotientGroup.out_eq' _
  choose E hE using fun h : J₁ ↦
    exists_continuousLinearMap_sLocalTraceOrbitKernel b hρ hb hε hplateau hderiv (xr h) yr
  have hval (g : 𝒯) (κg : J → J → ℂ)
      (hκg : ∀ x y : I, κg (QuotientGroup.mk x) (QuotientGroup.mk y) =
        ∑' ξ : H, raw(g,ρ,b) x (ξ.val * y).val) (h : J₁) :
      κg (h.val⁻¹ * q) y = E h g := by
    rw [← hxr h, ← hyr, hκg, (hE h g).tsum_eq]
  -- One continuous seminorm bounds the functionals along the orbit.
  have hbdd (g : 𝒯) : ∃ C, ∀ h : J₁, ‖E h g‖ ≤ C := by
    obtain ⟨κ₀, hκ₀c, hκ₀⟩ := exists_continuous_orbitKernel_mask b ρ hb hε hplateau hderiv g
    have hc : Continuous fun h : J₁ ↦ κ₀ (h.val⁻¹ * q) y :=
      hκ₀c.comp ((continuous_subtype_val.inv.mul continuous_const).prodMk continuous_const)
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
    refine ⟨C, fun h ↦ ?_⟩
    rw [← (hE h g).tsum_eq, hκ₀, hxr, hyr, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hρ.abs_le_one _)).trans (hC h (mem_univ _))
  let p (h : J₁) : Seminorm ℂ 𝒯 := (normSeminorm ℂ ℂ).comp (E h).toLinearMap
  have hpc (h : J₁) : Continuous (p h) := continuous_norm.comp (E h).continuous
  have hpb : BddAbove (range p) := by
    rw [Seminorm.bddAbove_range_iff]
    intro g
    obtain ⟨C, hC⟩ := hbdd g
    refine ⟨C, ?_⟩
    rintro _ ⟨h, rfl⟩
    exact hC h
  have : BarrelledSpace ℂ 𝒯 :=
    (lfSpace_quotient_properties.1 bruhatCompactSupport_strictLF).barrelled
  have hqc : Continuous ⇑(⨆ h, p h : Seminorm ℂ 𝒯) := by
    rw [Seminorm.coe_iSup_eq hpb]
    exact Seminorm.continuous_iSup p hpc hpb
  have hle (g : 𝒯) (h : J₁) : ‖E h g‖ ≤ (⨆ h, p h : Seminorm ℂ 𝒯) g := by
    rw [Seminorm.iSup_apply hpb]
    exact le_ciSup (f := fun h ↦ p h g) (Seminorm.bddAbove_range_iff.mp hpb g) h
  -- Term by term integration.
  have hmeas (g : 𝒯) (κg : J → J → ℂ)
      (hκg : ∀ x y : I, κg (QuotientGroup.mk x) (QuotientGroup.mk y) =
        ∑' ξ : H, raw(g,ρ,b) x (ξ.val * y).val) :
      AEStronglyMeasurable (fun h : J₁ ↦ star (om h : ℂ) * κg (h.val⁻¹ * q) y) μ₁ := by
    obtain ⟨κ₀, hκ₀c, hκ₀⟩ := exists_continuous_orbitKernel_mask b ρ hb hε hplateau hderiv g
    have he (h : J₁) : κg (h.val⁻¹ * q) y =
        ((ρ (h.val⁻¹ * q) : ℝ) : ℂ) * κ₀ (h.val⁻¹ * q) y := by
      rw [← hxr h, ← hyr, hκg, hκ₀]
    have hm : Measurable fun h : J₁ ↦ κg (h.val⁻¹ * q) y := by
      simp only [he]
      exact (Complex.measurable_ofReal.comp (hρ.measurable.comp
        (continuous_subtype_val.inv.mul continuous_const).measurable)).mul
        (hκ₀c.comp ((continuous_subtype_val.inv.mul continuous_const).prodMk
          continuous_const)).measurable
    exact ((continuous_star.comp (continuous_subtype_val.comp om.continuous)).measurable.mul
      hm).aestronglyMeasurable
  have hsum := hasSum_integral_of_dominated_convergence (μ := μ₁)
    (F := fun om' (h : J₁) ↦ star (om h : ℂ) * κ om' (h.val⁻¹ * q) y)
    (f := fun h ↦ star (om h : ℂ) * κf (h.val⁻¹ * q) y)
    (fun om' _ ↦ (⨆ h, p h : Seminorm ℂ 𝒯) (v om'))
    (fun om' ↦ hmeas (v om') (κ om') (hκ om'))
    (fun om' ↦ ae_of_all _ fun h ↦ by
      rw [norm_mul, norm_star, Circle.norm_coe, one_mul, hval (v om') (κ om') (hκ om') h]
      exact hle _ h)
    (ae_of_all _ fun _ ↦ hvn _ hqc) (integrable_const _)
    (ae_of_all _ fun h ↦ by
      have hs := (hv.mapL (E h)).mul_left (star (om h : ℂ))
      simpa only [hval (v _) (κ _) (hκ _) h, hval f κf hκf h] using hs)
  -- Each term isolates its own type.
  have hterm (om' : PontryaginDual J₁) :
      ∫ h, star (om h : ℂ) * κ om' (h.val⁻¹ * q) y ∂μ₁ =
        (if om = om' then (μ₁.real univ : ℂ) else 0) * κ om' q y := by
    have he (h : J₁) : κ om' (h.val⁻¹ * q) y = (om' h : ℂ) * κ om' q y := by
      rw [mul_comm, ← InvMemClass.coe_inv, hcov, map_inv, Circle.coe_inv, inv_inv]
    simp only [he, ← mul_assoc]
    rw [integral_mul_const, integral_character_pair]
  simp only [hterm] at hsum
  have hite : HasSum (fun om' : PontryaginDual J₁ ↦
      (if om = om' then (μ₁.real univ : ℂ) else 0) * κ om' q y)
      ((μ₁.real univ : ℂ) * κ om q y) := by
    convert hasSum_ite_eq om ((μ₁.real univ : ℂ) * κ om q y) using 1
    funext om'
    by_cases h : om' = om
    · subst h
      simp
    · simp [h, Ne.symm h]
  exact hsum.unique hite

end KernelAverage

end RiemannMasullo
