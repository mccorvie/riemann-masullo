module

import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.LSeries.SumCoeff
import RiemannMasullo.Ch10_TraceSpectral.Sec4b_ProjectedKernels
public import RiemannMasullo.AppB_AnalyticNT.Sec7a
public import RiemannMasullo.Ch12_TraceGeometric.Sec5
public import RiemannMasullo.ForMathlib.NumberTheory.LSeries.FourBoxSpline
public import RiemannMasullo.ForMathlib.NumberTheory.LSeries.RieszMean
import RiemannMasullo.Ch13_ZerosHecke.Targets

/-! # Isolated statements of §12.5

The projective strip kernel and its consequences for the smoothened geometric diagonal,
and a one-sided prime-ideal estimate for exterior-zero cancellation.

## The projective strip kernel needed for (12.5.1.4)

The first theorem supplies the kernel hypothesis of the smoothened diagonal formula in §12.5.
The second theorem specializes that formula to this kernel.
-/

@[expose] public noncomputable section

open MeasureTheory NumberField Set
open scoped NNReal

namespace RiemannMasullo.Isolated

set_option quotPrecheck false

attribute [local instance] instIdeleClassMeasurableSpaceSec1 instIdeleClassBorelSpaceSec1
  instIdeleClassT2Sec1 instIdeleClassLocallyCompactSec1 instIdeleClassSecondCountableSec1
  instIdeleClassHaarMeasureSec1

variable {F : Type*} [Field F] [NumberField F]

local notation "C𝔽" => IdeleClassGroup (𝓞 F) F
local notation "C₁" => (ideleClassNorm F).ker
local notation "μ𝔽" => ideleClassTamagawaMeasure F
local notation "m𝔽" => (continuousIdeleClassNorm F : C𝔽 →ₜ* ℝ≥0ˣ)
local notation "hs₁(" hs ")" => (lt_of_lt_of_le (by norm_num : (1 : ℝ) < 3) hs)
local notation "hs₀(" hs ")" => (zero_lt_one.trans hs₁(hs)).le

/-- Paper: (12.5.1.4), p. 520. For a test vanishing on the norm-one classes, a projective
Sobolev tensor represents convolution by the test after spectral projection at twist 1/2.
Reconstruction: Definition 10.4.3.7(2), p. 473, subtracts the spectral kernel. Using this
subtraction on p. 520 presupposes a tensor for the operator in (10.4.3.45).
Deviation: We ask for any representing tensor, restricted to the positive half-widths and
tests of Theorem 12.5.1.1. We impose no finite-rank expansion on the tensor.
Quotient nuclearity and a finite decomposition into weighted adjoints give the representing
tensor. The paper uses it on pp. 520, 522. -/
theorem exists_projectiveKernel_stripTestAction_spectralProjection
    (φ : BruhatCompactSupport C𝔽) (_hφ : ∀ g : C₁, φ.val g = 0)
    {α s : ℝ} (hα : 0 < α) (hs : 3 ≤ s) :
    ∃ K, sobolevProjectiveKernelOperator (F := F) hα.le hs₀(hs) K =
      (hardySobolevTestAction μ𝔽 m𝔽 (-α) α s ((neg_nonpos.mpr hα.le).trans hα.le) hs₀(hs) φ).comp
        (spectralProjection (F := F) (1 / 2) hα.le hs₀(hs)) := by
  exact stripTestAction_spectralProjection_has_projectiveKernel (1 / 2) hα.le hs₀(hs) φ

/-- Paper: (12.5.1.4), p. 520. The smoothened geometric diagonal is Haar-integrable, and the
strip zero terms sum absolutely to its negative integral.
Deviation: As in §12.5 of the library, a measurable D′-sequence specifies the smoothening,
and the sum uses the closed strip with strict reciprocal-weight multiplicities on its edges.
It agrees with the printed interior sum when both edges are zero-free.
The projective kernel above supplies the witness in the smoothened diagonal formula. -/
theorem hasSum_stripZeros_neg_integral_smoothenedDiagonal_of_vanishing
    (φ : BruhatCompactSupport C𝔽) (hφ : ∀ g : C₁, φ.val g = 0)
    (χ : PontryaginDual C₁ → PontryaginDual C𝔽) (hχ : IsSpectralBasepointChoice χ)
    {α s : ℝ} (hα : 0 < α) (hs : 3 ≤ s)
    (U : ℕ → Set C𝔽) (hU : IsDPrimeSequence μ𝔽 U) (hBorel : ∀ n, MeasurableSet (U n)) :
    let hK := exists_projectiveKernel_stripTestAction_spectralProjection φ hφ hα hs
    let diagonal (x : C𝔽) := dSequenceKernelSmoothening μ𝔽 U
      (globalStripGeometricKernel (F := F) (1 / 2) hα.le hs₁(hs) φ hK) (x, x)
    let shift (b t : ℝ) := (b : ℂ) + (t : ℂ) * Complex.I
    let order (η : PontryaginDual C𝔽) := meromorphicOrderAt (continuedCompletedHeckeL η)
    let Z := {z : PontryaginDual C₁ × ℝ × ℝ //
      z.2.1 ∈ Icc (-α) α ∧ 0 < order (χ z.1) (shift (1 / 2 + z.2.1) z.2.2)}
    let term (z : Z) := ((spectralStripMultiplicity α s z.val.2.1
      (order (χ z.val.1) (shift (1 / 2 + z.val.2.1) z.val.2.2)).untop₀.toNat : ℕ) : ℂ) *
      modulatedFourierMellin m𝔽 univ ⟨isProperMap_ideleClassNorm F, ideleClassNorm_ne_one (F := F)⟩
        μ𝔽 φ.val (ideleClassNormTwist (χ z.val.1) (shift z.val.2.1 z.val.2.2))
    Integrable diagonal μ𝔽 ∧ Summable (fun z ↦ ‖term z‖) ∧
      HasSum term (-(∫ x, diagonal x ∂μ𝔽)) :=
  hasSum_stripZeros_neg_integral_smoothenedDiagonal φ hφ χ hχ hα hs
    (exists_projectiveKernel_stripTestAction_spectralProjection φ hφ hα hs) U hU hBorel

/-! ## Localizing the kernel condition

Tests supported in any prescribed nonempty open set of log norms suffice to check the kernel condition.
-/

section KernelLocalization

open scoped ContDiff

local notation "ℓ" => logIdeleClassNorm F
local notation "W(" α ", " s ")" => CompactIntervalSobolev μ𝔽 ℓ (-α) α s
local notation "A(" ha ", " hs ", " φ ")" =>
  hardySobolevTestAction μ𝔽 m𝔽 _ _ _ ((neg_nonpos.mpr ha).trans ha) hs φ
local notation "T(" ha ", " hs ", " g ")" =>
  hardySobolevTranslation μ𝔽 m𝔽 _ _ _ ((neg_nonpos.mpr ha).trans ha) hs g
local notation "kerExists(" ha ", " hs ", " P ", " φ ")" =>
  (∃ K, sobolevProjectiveKernelOperator (F := F) ha hs K = (A(ha, hs, φ)).comp P)

private theorem kernelLocalization_exists_translate (g : C𝔽) (φ : BruhatCompactSupport C𝔽) :
    ∃ ψ : BruhatCompactSupport C𝔽, ∀ x, ψ.val x = φ.val (g⁻¹ * x) := by
  have hφ := modulationWeight_mem_schwartzBruhat m𝔽 univ ⟨0, mem_univ _⟩
    ⟨φ.val, bruhatCompactSupport_le_modulatedExponentialDecay m𝔽 univ
      ⟨isProperMap_ideleClassNorm F, ideleClassNorm_ne_one (F := F)⟩
      (fun t ↦ ⟨QuotientGroup.mk (canonicalIdeleNormSection F t),
        canonicalIdeleNormSection_rightInverse F t⟩) φ.property⟩
  rw [modulationWeight_zero] at hφ
  let f : SchwartzBruhat C𝔽 := ⟨φ.val, hφ⟩
  have hsm := schwartzBruhat_isBruhatSmooth (schwartzBruhatTranslate g f)
  have hc := (show HasCompactSupport φ.val from φ.property.2).comp_homeomorph
    (Homeomorph.mulLeft g⁻¹)
  exact ⟨⟨_, (mem_bruhatSmoothSubmodule_iff _).mpr hsm, hc⟩, fun _ ↦ rfl⟩

/-- Left translating a test postcomposes its weighted strip convolution with the same
translation. -/
theorem stripTestAction_translate {α s : ℝ} (ha : 0 ≤ α) (hs : 0 ≤ s)
    (g : C𝔽) (φ ψ : BruhatCompactSupport C𝔽) (hψ : ∀ x, ψ.val x = φ.val (g⁻¹ * x)) :
    A(ha, hs, ψ) = (T(ha, hs, g)).comp (A(ha, hs, φ)) := by
  apply ContinuousLinearMap.ext
  intro u
  apply Lp.ext
  apply (withDensity_absolutelyContinuous μ𝔽 _).ae_eq
  have hφ := hardySobolevTestAction_apply μ𝔽 m𝔽 _ _ _ ((neg_nonpos.mpr ha).trans ha) hs φ u
  have htr := (measurePreserving_mul_left μ𝔽 g⁻¹).quasiMeasurePreserving.ae_eq_comp hφ
  have ht := hardySobolevTranslation_apply μ𝔽 m𝔽 _ _ _ ((neg_nonpos.mpr ha).trans ha) hs g
    (A(ha, hs, φ) u)
  filter_upwards [hardySobolevTestAction_apply μ𝔽 m𝔽 _ _ _ ((neg_nonpos.mpr ha).trans ha) hs ψ u,
    htr, ht] with x hx hy hz
  refine hx.trans ((?_ : lcaConvolution μ𝔽 ψ.val u x =
    lcaConvolution μ𝔽 φ.val u (g⁻¹ * x)).trans (hy.symm.trans hz.symm))
  unfold lcaConvolution
  rw [← integral_mul_left_eq_self (fun y ↦ ψ.val y * u (y⁻¹ * x)) g]
  apply integral_congr_ae (.of_forall fun y ↦ ?_)
  rw [hψ, inv_mul_cancel_left, mul_inv_rev, mul_assoc]

private theorem kernelLocalization_nuclear_iff {α s : ℝ} (ha : 0 ≤ α) (hs : 0 ≤ s)
    (B : W(α, s) →L[ℂ] W(α, s)) :
    (∃ K, sobolevProjectiveKernelOperator (F := F) ha hs K = B) ↔ IsNuclearOperator B := by
  refine ⟨fun ⟨K, hK⟩ ↦ (existsUnique_sobolevProjectiveKernel_iff_nuclear ha hs B).mp
    ⟨K, hK, fun L hL ↦ sobolevProjectiveKernelOperator_injective ha hs (hL.trans hK.symm)⟩,
    fun h ↦ ((existsUnique_sobolevProjectiveKernel_iff_nuclear ha hs B).mpr h).exists⟩

/-- Translating a test preserves projective kernel existence after any fixed input
operator on the strip. The inverse translation gives the converse. -/
theorem stripTestAction_projectiveKernel_translate_iff {α s : ℝ} (ha : 0 ≤ α) (hs : 0 ≤ s)
    (P : W(α, s) →L[ℂ] W(α, s)) (g : C𝔽) (φ ψ : BruhatCompactSupport C𝔽)
    (hψ : ∀ x, ψ.val x = φ.val (g⁻¹ * x)) :
    kerExists(ha, hs, P, ψ) ↔ kerExists(ha, hs, P, φ) := by
  have h (g : C𝔽) (f k : BruhatCompactSupport C𝔽) (hk : ∀ x, k.val x = f.val (g⁻¹ * x))
      (hK : kerExists(ha, hs, P, f)) : kerExists(ha, hs, P, k) := by
    apply (kernelLocalization_nuclear_iff ha hs _).mpr
    rw [stripTestAction_translate ha hs g f k hk]
    exact mul_mem_nuclearEndomorphisms_left _ ⟨_, (kernelLocalization_nuclear_iff ha hs _).mp hK⟩
  exact ⟨h g⁻¹ ψ φ (fun x ↦ by simp only [inv_inv, hψ, inv_mul_cancel_left]), h g φ ψ hψ⟩

/-- For a translated test the trace norm on the strip is bounded by the endpoint
exponential times the Sobolev polynomial. This applies to any fixed input operator. -/
theorem stripTestAction_translate_traceNorm_le {α s : ℝ} (ha : 0 ≤ α) (hs : 0 ≤ s)
    (P : W(α, s) →L[ℂ] W(α, s)) (g : C𝔽) (φ ψ : BruhatCompactSupport C𝔽)
    (hψ : ∀ x, ψ.val x = φ.val (g⁻¹ * x)) (N : nuclearEndomorphisms (W(α, s)))
    (hN : N.val = (A(ha, hs, φ)).comp P) :
    ∃ M : nuclearEndomorphisms (W(α, s)), M.val = (A(ha, hs, ψ)).comp P ∧
      traceNorm M ≤ Real.exp (α * |ℓ g|) * (1 + |ℓ g|) ^ (s / 2) * traceNorm N := by
  let T := T(ha, hs, g)
  refine ⟨⟨T * N.val, mul_mem_nuclearEndomorphisms_left T N⟩, ?_, ?_⟩
  · change T * N.val = _
    rw [hN, stripTestAction_translate ha hs g φ ψ hψ]
    rfl
  · have hn : 0 ≤ traceNorm N := by
      let : Norm (nuclearEndomorphisms (W(α, s))) := ⟨traceNorm⟩
      exact (traceNorm_normedSpaceCore (H := W(α, s))).norm_nonneg N
    refine (traceNorm_mul_left_le T N).trans (mul_le_mul_of_nonneg_right ?_ hn)
    apply (norm_hardySobolevTranslation_le μ𝔽 m𝔽 (-α) α s _ hs g).trans
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (by positivity) _)
    apply max_le <;> apply Real.exp_le_exp.mpr
    · calc -α * ℓ g = α * (-ℓ g) := by ring
           _ ≤ α * |ℓ g| := mul_le_mul_of_nonneg_left (neg_le_abs _) ha
    · exact mul_le_mul_of_nonneg_left (le_abs_self _) ha

private theorem kernelLocalization_continuous_log : Continuous (ℓ : C𝔽 → ℝ) :=
  (NNReal.continuous_coe.comp (Units.continuous_val.comp (m𝔽).continuous)).log
    fun g ↦ NNReal.coe_ne_zero.mpr (m𝔽 g).ne_zero

private theorem kernelLocalization_log_mul (g x : C𝔽) : ℓ (g * x) = ℓ g + ℓ x := by
  change Real.log ((ideleClassNorm F (g * x)).val : ℝ) = _
  rw [map_mul, Units.val_mul, NNReal.coe_mul, Real.log_mul
    (NNReal.coe_ne_zero.mpr (ideleClassNorm F g).ne_zero)
    (NNReal.coe_ne_zero.mpr (ideleClassNorm F x).ne_zero)]

private theorem kernelLocalization_log_surjective : Function.Surjective (ℓ : C𝔽 → ℝ) := by
  intro t
  let e : ℝ ≃ₜ ℝ≥0ˣ := Real.expOrderIso.toHomeomorph.trans (Nonneg.unitsHomeomorphPos ℝ).symm
  let g : C𝔽 := QuotientGroup.mk (canonicalIdeleNormSection F (e t))
  refine ⟨g, ?_⟩
  change Real.log ((ideleClassNorm F g).val : ℝ) = _
  rw [show ideleClassNorm F g = e t from canonicalIdeleNormSection_rightInverse F (e t)]
  exact Real.log_exp _


open scoped Manifold in
private theorem kernelLocalization_real_partition {K U : Set ℝ} (hc : IsCompact K)
    (ho : IsOpen U) {u : ℝ} (hu : u ∈ U) :
    ∃ (S : Finset ℝ) (ρ : S → ℝ → ℝ), (∀ i, ContDiff ℝ ∞ (ρ i)) ∧
      (∀ i t, t ∈ tsupport (ρ i) → (u - i.val) + t ∈ U) ∧
      ∀ t ∈ K, ∑ i, ρ i t = 1 := by
  classical
  let V (t : ℝ) := (fun x : ℝ ↦ (u - t) + x) ⁻¹' U
  have hV (t : ℝ) : IsOpen (V t) := ho.preimage (continuous_const.add continuous_id)
  obtain ⟨S, hS⟩ := hc.elim_finite_subcover V hV fun t _ ↦
    mem_iUnion.mpr ⟨t, by simpa only [V, mem_preimage, sub_add_cancel] using hu⟩
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, ℝ) hc.isClosed
    (fun i : S ↦ V i.val) (fun i ↦ hV i.val) (by simpa only [iUnion_subtype] using hS)
  refine ⟨S, fun i t ↦ ρ i t, fun i ↦ contMDiff_iff_contDiff.mp (ρ i).contMDiff,
    fun i _ ht ↦ hρ i ht, fun t ht ↦ ?_⟩
  rw [← finsum_eq_sum_of_fintype]
  exact ρ.sum_eq_one ht

private def kernelLocalization_profile (φ : BruhatCompactSupport C𝔽) (r : ℝ → ℝ)
    (hr : ContDiff ℝ ∞ r) : BruhatCompactSupport C𝔽 :=
  ⟨fun x ↦ (r (ℓ x) : ℂ) * φ.val x, (mem_bruhatSmoothSubmodule_iff _).mpr fun p ↦
    isBruhatContDiff_mul (isBruhatSmooth_logProfile m𝔽 (Complex.ofRealCLM.contDiff.comp hr) p)
      ((mem_bruhatSmoothSubmodule_iff _).mp φ.property.1 p),
    (show HasCompactSupport φ.val from φ.property.2).mul_left⟩

private theorem kernelLocalization_profile_support (φ : BruhatCompactSupport C𝔽)
    (r : ℝ → ℝ) (hr : ContDiff ℝ ∞ r) :
    tsupport (kernelLocalization_profile φ r hr).val ⊆ ℓ ⁻¹' tsupport r :=
  tsupport_mul_subset_left.trans ((tsupport_comp_subset_preimage
    (fun t : ℝ ↦ (r t : ℂ)) kernelLocalization_continuous_log).trans
    (preimage_mono (tsupport_comp_subset Complex.ofReal_zero r)))

private theorem kernelLocalization_profile_sum {ι : Type*} [Fintype ι] (φ : BruhatCompactSupport C𝔽)
    (r : ι → ℝ → ℝ) (hr : ∀ i, ContDiff ℝ ∞ (r i))
    (h1 : ∀ t ∈ ℓ '' tsupport φ.val, ∑ i, r i t = 1) :
    φ = ∑ i, kernelLocalization_profile φ (r i) (hr i) := by
  classical
  apply Subtype.ext
  funext x
  let ev : BruhatCompactSupport C𝔽 →+ ℂ :=
    { toFun k := k.val x, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  change φ.val x = ev (∑ i, kernelLocalization_profile φ (r i) (hr i))
  rw [map_sum]
  change φ.val x = ∑ i, (r i (ℓ x) : ℂ) * φ.val x
  rw [← Finset.sum_mul, ← Complex.ofReal_sum]
  by_cases hx : x ∈ tsupport φ.val
  · rw [h1 _ (mem_image_of_mem ℓ hx), Complex.ofReal_one, one_mul]
  · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]

private theorem kernelLocalization_shift_support {U : Set ℝ} (d : ℝ) (f : BruhatCompactSupport C𝔽)
    (hf : ∀ x ∈ tsupport f.val, d + ℓ x ∈ U) :
    ∃ (g : C𝔽) (ψ : BruhatCompactSupport C𝔽), tsupport ψ.val ⊆ ℓ ⁻¹' U ∧
      ∀ x, f.val x = ψ.val (g⁻¹ * x) := by
  obtain ⟨g, hg⟩ := kernelLocalization_log_surjective (F := F) d
  obtain ⟨ψ, hψ⟩ := kernelLocalization_exists_translate g f
  refine ⟨g⁻¹, ψ, ?_, fun x ↦ by simp only [inv_inv, hψ, inv_mul_cancel_left]⟩
  intro x hx
  have he : ψ.val = f.val ∘ (fun y ↦ g⁻¹ * y) := funext hψ
  have hy := hf (g⁻¹ * x) (tsupport_comp_subset_preimage f.val
    (continuous_const.mul continuous_id) (he ▸ hx))
  rwa [← hg, ← kernelLocalization_log_mul, mul_inv_cancel_left] at hy

/-- A compact Bruhat test is a finite sum of translates of tests supported in any
prescribed nonempty open log-norm set. The summands and translations depend only on
the test and the set, so the same decomposition works at every strip width. -/
theorem bruhatCompactSupport_finite_sum_translates_of_logNorm {U : Set ℝ} (ho : IsOpen U)
    (hne : U.Nonempty) (φ : BruhatCompactSupport C𝔽) :
    ∃ (S : Finset ℝ) (f ψ : S → BruhatCompactSupport C𝔽) (g : S → C𝔽),
      φ = ∑ i, f i ∧ (∀ i, tsupport (ψ i).val ⊆ ℓ ⁻¹' U) ∧
      ∀ i x, (f i).val x = (ψ i).val ((g i)⁻¹ * x) := by
  classical
  obtain ⟨u, hu⟩ := hne
  have hc : IsCompact (ℓ '' tsupport φ.val) :=
    (show HasCompactSupport φ.val from φ.property.2).image kernelLocalization_continuous_log
  obtain ⟨S, ρ, hr, hsup, hsum⟩ := kernelLocalization_real_partition hc ho hu
  let f (i : S) := kernelLocalization_profile φ (ρ i) (hr i)
  have piece (i : S) := kernelLocalization_shift_support (u - i.val) (f i)
    (fun x hx ↦ hsup i (ℓ x) (kernelLocalization_profile_support φ (ρ i) (hr i) hx))
  choose g ψ hψ he using piece
  exact ⟨S, f, ψ, g, kernelLocalization_profile_sum φ ρ hr hsum, hψ, he⟩

private theorem kernelLocalization_sum {α s : ℝ} (ha : 0 ≤ α) (hs : 0 ≤ s)
    (P : W(α, s) →L[ℂ] W(α, s)) {ι : Type*} [Fintype ι] (f : ι → BruhatCompactSupport C𝔽)
    (h : ∀ i, kerExists(ha, hs, P, f i)) : kerExists(ha, hs, P, ∑ i, f i) := by
  classical
  choose kernels hk using h
  refine ⟨∑ i, kernels i, ?_⟩
  rw [map_sum, map_sum]
  change ∑ i, sobolevProjectiveKernelOperator (F := F) ha hs (kernels i) =
    (∑ i, (A(ha, hs, f i) : W(α, s) →L[ℂ] W(α, s))).comp P
  apply ContinuousLinearMap.ext
  intro v
  simp only [sum_apply, hk]
  change ∑ i, A(ha, hs, f i) (P v) =
    (∑ i, (A(ha, hs, f i) : W(α, s) →L[ℂ] W(α, s))) (P v)
  rw [sum_apply]

/-- At fixed strip and input operator, it suffices to test a single prescribed nonempty
open set of log norms. -/
theorem stripTestAction_projectiveKernel_iff_support_in_open {α s : ℝ} (ha : 0 ≤ α) (hs : 0 ≤ s)
    (P : W(α, s) →L[ℂ] W(α, s)) {U : Set ℝ} (ho : IsOpen U) (hne : U.Nonempty) :
    (∀ φ : BruhatCompactSupport C𝔽, kerExists(ha, hs, P, φ)) ↔
      ∀ φ : BruhatCompactSupport C𝔽, tsupport φ.val ⊆ ℓ ⁻¹' U → kerExists(ha, hs, P, φ) := by
  refine ⟨fun h φ _ ↦ h φ, ?_⟩
  intro h φ
  obtain ⟨S, f, ψ, g, hsum, hsup, htr⟩ := bruhatCompactSupport_finite_sum_translates_of_logNorm ho hne φ
  rw [hsum]
  exact kernelLocalization_sum ha hs P f fun i ↦
    (stripTestAction_projectiveKernel_translate_iff ha hs P (g i) (ψ i) (f i) (htr i)).mpr (h _ (hsup i))

/-- Paper: (12.5.1.4), p. 520. The kernel assertion for all tests vanishing on the
norm-one classes is equivalent to testing any nonempty open set of log norms. In
particular a fixed short interval, or an arbitrary far half-line, suffices. -/
theorem exists_projectiveKernel_stripTestAction_spectralProjection_iff_support_in_open
    {α s : ℝ} (hα : 0 < α) (hs : 3 ≤ s) {U : Set ℝ} (ho : IsOpen U) (hne : U.Nonempty) :
    let hs' : 0 ≤ s := (by norm_num : (0 : ℝ) ≤ 3).trans hs
    let P := spectralProjection (F := F) (1 / 2) hα.le hs'
    (∀ φ : BruhatCompactSupport C𝔽, (∀ g : C₁, φ.val g = 0) → kerExists(hα.le, hs', P, φ)) ↔
      ∀ φ : BruhatCompactSupport C𝔽, tsupport φ.val ⊆ ℓ ⁻¹' U → kerExists(hα.le, hs', P, φ) := by
  intro hs' P
  apply Iff.trans _ (stripTestAction_projectiveKernel_iff_support_in_open hα.le hs' P ho hne)
  refine ⟨fun h ↦ ?_, fun h φ _ ↦ h φ⟩
  apply (stripTestAction_projectiveKernel_iff_support_in_open hα.le hs' P isOpen_Ioi
    (nonempty_Ioi : (Ioi (0 : ℝ)).Nonempty)).mpr
  intro φ hφ
  apply h φ
  intro g
  apply image_eq_zero_of_notMem_tsupport
  intro hg
  have hx : 0 < ℓ g.val := hφ hg
  change 0 < Real.log ((ideleClassNorm F g.val).val : ℝ) at hx
  rw [g.property] at hx
  simp at hx

end KernelLocalization

section HeckeRiesz

open Filter Function IsDedekindDomain
open scoped ComplexConjugate Topology

local notation "C["F "]" => IdeleClassGroup (𝓞 F) F
local notation "U[" F "]" => PontryaginDual C[F]
local notation "halfPlane" => Complex.re ⁻¹' Ioi (1 : ℝ)

/-- Paper: Equation (B.7.1.1), p. 643. Group the twisted ideal von Mangoldt series
by absolute norm to recover the negative logarithmic derivative.
Deviation: This states the grouped version of the ideal-indexed identity. -/
theorem finiteHeckeL_negLogDeriv_hasSum_norm (χ : U[F]) (L : ℂ → ℂ)
    (hL : MeromorphicNFOn L univ) (hSeries : ∀ s : halfPlane, L s = finiteHeckeL χ s)
    (s : halfPlane) :
    LSeriesHasSum (heckeLogDerivCoefficient (ideleClassNormTwist χ 0)) s (-logDeriv L s) := by
  classical
  have h := finiteHeckeL_negLogDeriv_hasSum_ideals χ L hL hSeries s
  have hg := h.tsum_fiberwise (fun I : {I : Ideal (𝓞 F) // I ≠ ⊥} ↦ I.val.absNorm)
  refine hg.congr_fun fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · have : IsEmpty ↑((fun I : {I : Ideal (𝓞 F) // I ≠ ⊥} ↦ I.val.absNorm) ⁻¹' {0}) :=
      ⟨fun I ↦ I.val.property (Ideal.absNorm_eq_zero_iff.mp I.property)⟩
    rw [tsum_empty, LSeries.term_zero]
  · let S := {I : Ideal (𝓞 F) | I ≠ ⊥ ∧ I.absNorm = n}
    have hfinite : S.Finite :=
      (Ring.HasFiniteQuotients.finite_absNorm_eq (S := 𝓞 F) n).subset fun _ hI ↦ hI.2
    have : Finite S := hfinite.to_subtype
    have : Fintype S := Fintype.ofFinite _
    let e : ↑((fun I : {I : Ideal (𝓞 F) // I ≠ ⊥} ↦ I.val.absNorm) ⁻¹' {n}) ≃ S :=
      { toFun := fun I ↦ ⟨I.val.val, I.val.property, I.property⟩
        invFun := fun I ↦ ⟨⟨I.val, I.property.1⟩, I.property.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [← e.symm.tsum_eq, tsum_fintype, LSeries.term_of_ne_zero hn, heckeLogDerivCoefficient,
      finsum_eq_sum_of_fintype, Finset.sum_div]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    change _ = _ / ((I.val.absNorm : ℕ) : ℂ) ^ (s : ℂ)
    rw [I.property.2]
    rfl

private theorem heckeIdealVonMangoldt_inv (χ : U[F]) (I : Ideal (𝓞 F)) :
    heckeIdealVonMangoldt (ideleClassNormTwist χ⁻¹ 0) I =
      conj (heckeIdealVonMangoldt (ideleClassNormTwist χ 0) I) := by
  classical
  by_cases h : ∃ v : HeightOneSpectrum (𝓞 F), ∃ k : ℕ, 0 < k ∧ I = v.asIdeal ^ k
  · obtain ⟨v, k, hk, rfl⟩ := h
    have hres (x : v.adicCompletion F) :
        (ideleClassNormTwist χ⁻¹ 0).restrict v x =
          conj ((ideleClassNormTwist χ 0).restrict v x) := by
      rcases eq_or_ne x 0 with rfl | hx
      · simp
      let u := Units.mk0 x hx
      change (ideleClassNormTwist χ⁻¹ 0).restrict v (u : v.adicCompletion F) =
        conj ((ideleClassNormTwist χ 0).restrict v (u : v.adicCompletion F))
      simp only [HeckeCharacter.restrict, MulChar.ofUnitHom_coe]
      change (((χ _)⁻¹ : Circle) : ℂ) * _ ^ (0 : ℂ) = conj ((χ _ : ℂ) * _ ^ (0 : ℂ))
      simp only [Complex.cpow_zero, mul_one, Circle.coe_inv_eq_conj]
    have hu : (ideleClassNormTwist χ⁻¹ 0).IsUnramifiedAt v ↔
        (ideleClassNormTwist χ 0).IsUnramifiedAt v := by
      simp only [HeckeCharacter.isUnramifiedAt_iff, hres,
        map_eq_one_iff _ (starRingEnd ℂ).injective]
    have hv : (ideleClassNormTwist χ⁻¹ 0).localValue v =
        conj ((ideleClassNormTwist χ 0).localValue v) := hres _
    simp only [heckeIdealVonMangoldt, heckeIdealValue_prime_pow _ v hk, hu]
    split_ifs <;> simp [hv, map_pow]
  · simp [heckeIdealVonMangoldt, idealVonMangoldt, h]

/-- Paper: Equation (B.6.1.14), p. 638. Inverting a unitary character conjugates
the character-weighted von Mangoldt coefficients.
Deviation: This records the conjugation consequence of the printed definition. -/
theorem heckeLogDerivCoefficient_inv (χ : U[F]) (n : ℕ) :
    heckeLogDerivCoefficient (ideleClassNormTwist χ⁻¹ 0) n =
      conj (heckeLogDerivCoefficient (ideleClassNormTwist χ 0) n) := by
  classical
  let S := {I : Ideal (𝓞 F) | I ≠ ⊥ ∧ I.absNorm = n}
  have hfinite : S.Finite :=
    (Ring.HasFiniteQuotients.finite_absNorm_eq (S := 𝓞 F) n).subset fun _ hI ↦ hI.2
  have : Finite S := hfinite.to_subtype
  have : Fintype S := Fintype.ofFinite _
  simp only [heckeLogDerivCoefficient, finsum_eq_sum_of_fintype, map_sum,
    heckeIdealVonMangoldt_inv]

/-- The real part of the twisted von Mangoldt coefficient at a fixed absolute norm. -/
def realHeckeLogDerivCoefficient (χ : U[F]) (n : ℕ) : ℝ :=
  (heckeLogDerivCoefficient (ideleClassNormTwist χ 0) n).re

private theorem realHeckeLogDerivCoefficient_eq (χ : U[F]) (n : ℕ) :
    (realHeckeLogDerivCoefficient χ n : ℂ) =
      (heckeLogDerivCoefficient (ideleClassNormTwist χ 0) n +
        heckeLogDerivCoefficient (ideleClassNormTwist χ⁻¹ 0) n) / 2 := by
  rw [heckeLogDerivCoefficient_inv, realHeckeLogDerivCoefficient, Complex.add_conj,
    Complex.ofReal_mul, Complex.ofReal_ofNat]
  ring

/-- Paper: Equation (B.7.1.1), p. 643. The real twisted von Mangoldt coefficients
give the negative average of the logarithmic derivatives for a unitary character
and its inverse.
Deviation: The series is grouped by absolute norm and uses real parts. -/
theorem finiteHeckeL_negLogDeriv_hasSum_realCoefficient (χ : U[F]) (L Ldual : ℂ → ℂ)
    (hL : MeromorphicNFOn L univ) (hSeries : ∀ s : halfPlane, L s = finiteHeckeL χ s)
    (hLdual : MeromorphicNFOn Ldual univ)
    (hSeriesDual : ∀ s : halfPlane, Ldual s = finiteHeckeL χ⁻¹ s)
    (s : halfPlane) :
    LSeriesHasSum (fun n ↦ (realHeckeLogDerivCoefficient χ n : ℂ)) s
      (-(logDeriv L s + logDeriv Ldual s) / 2) := by
  have h := (finiteHeckeL_negLogDeriv_hasSum_norm χ L hL hSeries s).add
    (finiteHeckeL_negLogDeriv_hasSum_norm χ⁻¹ Ldual hLdual hSeriesDual s)
  rw [LSeriesHasSum]
  have hsum := (h.div_const (2 : ℂ)).congr_fun
    (g := LSeries.term (fun n ↦ (realHeckeLogDerivCoefficient χ n : ℂ)) s) (fun n ↦ by
      rcases eq_or_ne n 0 with rfl | hn
      · simp
      · simp only [LSeries.term_of_ne_zero hn, realHeckeLogDerivCoefficient_eq]
        ring)
  simpa only [neg_add] using hsum

private theorem eq_one_of_trivial_on_section_and_ker (τ : ℝ≥0ˣ →ₜ* C[F])
    (hτ : RightInverse τ (ideleClassNorm F)) (χ : U[F])
    (hχ : ∀ t, χ (τ t) = 1)
    (hker : χ.toMonoidHom.comp (ideleClassNorm F).ker.subtype = 1) :
    χ = 1 := by
  ext1 g
  change χ g = 1
  let k : (ideleClassNorm F).ker := ⟨g * (τ (ideleClassNorm F g))⁻¹, by
    change ideleClassNorm F (g * (τ (ideleClassNorm F g))⁻¹) = 1
    rw [map_mul, map_inv, hτ, mul_inv_cancel]⟩
  have hk : χ k.val = 1 :=
    congrArg (fun f : (ideleClassNorm F).ker →* Circle ↦ f k) hker
  have heq : k.val * τ (ideleClassNorm F g) = g := by
    dsimp only [k]
    rw [mul_assoc, inv_mul_cancel, mul_one]
  rw [← heq, map_mul, hk, hχ, one_mul]

private theorem finiteHeckeL_order_principal (L : ℂ → ℂ)
    (hL : MeromorphicNFOn L univ)
    (hSeries : ∀ s : halfPlane, L s = finiteHeckeL (1 : U[F]) s) :
    meromorphicOrderAt L 1 = -1 := by
  let χ : U[F] := 1
  have hspec := continuedCompletedHeckeL_spec χ
  have hker : χ.toMonoidHom.comp (ideleClassNorm F).ker.subtype = 1 := by
    ext k
    rfl
  obtain ⟨t, ⟨_, _, ht, _⟩, _⟩ := completedHeckeL_continuation_simplePoles χ _
    hspec.1 hspec.2 hker
  have hpossible : (1 + Complex.I * (t : ℂ)) ∈ ({0, 1} : Set ℂ) := by
    by_contra hbad
    have ha := completedHeckeL_one_analyticOnNhd _ hspec.1 hspec.2 _ hbad
    have hn := ha.meromorphicOrderAt_nonneg
    rw [ht] at hn
    exact (by decide : ¬ (0 : WithTop ℤ) ≤ -1) hn
  have heq : 1 + Complex.I * (t : ℂ) = 1 := by
    rcases hpossible with he | he
    · have hRe := congrArg Complex.re he
      norm_num at hRe
    · exact he
  rw [heq] at ht
  rw [meromorphicOrderAt_finiteHeckeL_continuation χ hL.meromorphicOn hSeries (by norm_num)]
  exact ht

private theorem finiteHeckeL_order_nonneg_off_principal_pole (τ : ℝ≥0ˣ →ₜ* C[F])
    (hτ : RightInverse τ (ideleClassNorm F)) (χ : U[F]) (hχ : ∀ t, χ (τ t) = 1)
    (L : ℂ → ℂ) (hL : MeromorphicNFOn L univ)
    (hSeries : ∀ s : halfPlane, L s = finiteHeckeL χ s)
    {s : ℂ} (hs : 0 < s.re) (hp : χ ≠ 1 ∨ s ≠ 1) :
    0 ≤ meromorphicOrderAt L s := by
  rw [meromorphicOrderAt_finiteHeckeL_continuation χ hL.meromorphicOn hSeries hs]
  have hspec := continuedCompletedHeckeL_spec χ
  by_cases hχone : χ = 1
  · subst χ
    have hs1 : s ≠ 1 := hp.resolve_left (not_not.mpr rfl)
    have hs0 : s ≠ 0 := by
      intro e
      simp [e] at hs
    have ha := completedHeckeL_one_analyticOnNhd _ hspec.1 hspec.2 s (by simp [hs0, hs1])
    exact ha.meromorphicOrderAt_nonneg
  · have hk : χ.toMonoidHom.comp (ideleClassNorm F).ker.subtype ≠ 1 :=
      fun h ↦ hχone (eq_one_of_trivial_on_section_and_ker τ hτ χ hχ h)
    have ha := (completedHeckeL_continuation_entire χ _ hspec.1 hspec.2 hk).analyticAt s
    exact ha.meromorphicOrderAt_nonneg

open Classical in
/-- Remove the simple pole of the principal finite Hecke L-function by taking the
meromorphic normal form of the product by the factor vanishing at one. -/
def regularizedFiniteHeckeL (χ : U[F]) (L : ℂ → ℂ) : ℂ → ℂ :=
  if χ = 1 then toMeromorphicNFOn (fun s : ℂ ↦ (s - 1) * L s) univ else L

/-- Shift the regularized finite Hecke L-function by the critical abscissa. -/
def shiftedRegularizedFiniteHeckeL (χ : U[F]) (L : ℂ → ℂ) : ℂ → ℂ :=
  fun z ↦ regularizedFiniteHeckeL χ L (z + 1 / 2)

private theorem meromorphicOn_remove_principal_pole (L : ℂ → ℂ)
    (hL : MeromorphicNFOn L univ) : MeromorphicOn (fun s : ℂ ↦ (s - 1) * L s) univ :=
  fun s hs ↦ (show AnalyticAt ℂ (· - 1) s by fun_prop).meromorphicAt.mul
    (hL hs).meromorphicAt

private theorem regularizedFiniteHeckeL_normalForm (χ : U[F]) (L : ℂ → ℂ)
    (hL : MeromorphicNFOn L univ) : MeromorphicNFOn (regularizedFiniteHeckeL χ L) univ := by
  classical
  by_cases hχ : χ = 1
  · simpa only [regularizedFiniteHeckeL, ite_eq_left hχ] using
      (meromorphicNFOn_toMeromorphicNFOn (fun s : ℂ ↦ (s - 1) * L s) univ)
  · simpa only [regularizedFiniteHeckeL, ite_eq_right hχ] using hL

private theorem regularizedFiniteHeckeL_order (τ : ℝ≥0ˣ →ₜ* C[F])
    (hτ : RightInverse τ (ideleClassNorm F)) (χ : U[F]) (hχ : ∀ t, χ (τ t) = 1)
    (L : ℂ → ℂ) (hL : MeromorphicNFOn L univ)
    (hSeries : ∀ s : halfPlane, L s = finiteHeckeL χ s)
    {s : ℂ} (hs : 0 < s.re) :
    0 ≤ meromorphicOrderAt (regularizedFiniteHeckeL χ L) s ∧
      (0 < meromorphicOrderAt (regularizedFiniteHeckeL χ L) s ↔ 0 < meromorphicOrderAt L s) := by
  classical
  by_cases hχone : χ = 1
  · subst χ
    rw [regularizedFiniteHeckeL, ite_eq_left rfl,
      meromorphicOrderAt_toMeromorphicNFOn (meromorphicOn_remove_principal_pole L hL) (mem_univ s)]
    change 0 ≤ meromorphicOrderAt (((· - 1) : ℂ → ℂ) * L) s ∧
      (0 < meromorphicOrderAt (((· - 1) : ℂ → ℂ) * L) s ↔ 0 < meromorphicOrderAt L s)
    by_cases hs1 : s = 1
    · subst s
      rw [meromorphicOrderAt_mul
        (show AnalyticAt ℂ (fun w : ℂ ↦ w - 1) (1 : ℂ) by fun_prop).meromorphicAt
        (hL (mem_univ 1)).meromorphicAt, meromorphicOrderAt_id_sub_const,
        finiteHeckeL_order_principal L hL hSeries]
      decide
    · have h := finiteHeckeL_order_nonneg_off_principal_pole τ hτ 1 hχ L hL hSeries hs (.inr hs1)
      rw [meromorphicOrderAt_mul_of_ne_zero (f := L)
        (show AnalyticAt ℂ (· - 1) s by fun_prop) (sub_ne_zero.mpr hs1)]
      exact ⟨h, Iff.rfl⟩
  · rw [regularizedFiniteHeckeL, ite_eq_right hχone]
    exact ⟨finiteHeckeL_order_nonneg_off_principal_pole τ hτ χ hχ L hL hSeries hs (.inl hχone), Iff.rfl⟩

/-- The shifted regularization is holomorphic for Re z > -1/2 for a character
trivial on the norm section. -/
theorem shiftedRegularizedFiniteHeckeL_analyticOnNhd (τ : ℝ≥0ˣ →ₜ* C[F])
    (hτ : RightInverse τ (ideleClassNorm F)) (χ : U[F]) (hχ : ∀ t, χ (τ t) = 1)
    (L : ℂ → ℂ) (hL : MeromorphicNFOn L univ)
    (hSeries : ∀ s : halfPlane, L s = finiteHeckeL χ s) :
    AnalyticOnNhd ℂ (shiftedRegularizedFiniteHeckeL χ L) {z | -(1 / 2) < z.re} := by
  intro z hz
  have hz' : 0 < (z + 1 / 2).re := by
    change -(1 / 2) < z.re at hz
    norm_num [Complex.add_re, Complex.div_re] at ⊢
    linarith
  have hregular := (regularizedFiniteHeckeL_order τ hτ χ hχ L hL hSeries hz').1
  have hF := regularizedFiniteHeckeL_normalForm χ L hL (mem_univ (z + 1 / 2))
  have ha := hF.meromorphicOrderAt_nonneg_iff_analyticAt.mp hregular
  exact ha.comp (f := fun w : ℂ ↦ w + 1 / 2) (x := z) (by fun_prop)

/-- Removing the principal pole and shifting by one half preserves positive
meromorphic order, expressed here against the continued completed function. -/
theorem shiftedRegularizedFiniteHeckeL_order_pos_iff (τ : ℝ≥0ˣ →ₜ* C[F])
    (hτ : RightInverse τ (ideleClassNorm F)) (χ : U[F]) (hχ : ∀ t, χ (τ t) = 1)
    (L : ℂ → ℂ) (hL : MeromorphicNFOn L univ)
    (hSeries : ∀ s : halfPlane, L s = finiteHeckeL χ s) {z : ℂ}
    (hz : -(1 / 2) < z.re) :
    0 < meromorphicOrderAt (shiftedRegularizedFiniteHeckeL χ L) z ↔
      0 < meromorphicOrderAt (continuedCompletedHeckeL χ) (z + 1 / 2) := by
  have hz' : 0 < (z + 1 / 2).re := by
    norm_num [Complex.add_re, Complex.div_re] at ⊢
    linarith
  unfold shiftedRegularizedFiniteHeckeL
  rw [meromorphicOrderAt_fun_comp_add_const_eq_meromorphicOrderAt,
    (regularizedFiniteHeckeL_order τ hτ χ hχ L hL hSeries hz').2,
    meromorphicOrderAt_finiteHeckeL_continuation χ hL.meromorphicOn hSeries hz']

private theorem regularizedFiniteHeckeL_eq_on_right (L : ℂ → ℂ)
    (hL : MeromorphicNFOn L univ) {s : ℂ} (ha : AnalyticAt ℂ L s) :
    regularizedFiniteHeckeL (1 : U[F]) L s = (s - 1) * L s := by
  classical
  rw [regularizedFiniteHeckeL, ite_eq_left rfl,
    toMeromorphicNFOn_eq_toMeromorphicNFAt (meromorphicOn_remove_principal_pole L hL) (mem_univ s)]
  have h : AnalyticAt ℂ (fun w : ℂ ↦ (w - 1) * L w) s :=
    (show AnalyticAt ℂ (· - 1) s by fun_prop).mul ha
  exact congrFun (toMeromorphicNFAt_eq_self.mpr h.meromorphicNFAt) s

open Classical in
/-- On the half-plane of absolute convergence the logarithmic derivative of the
shifted regularization differs from the original only by the principal pole term. -/
theorem logDeriv_shiftedRegularizedFiniteHeckeL (χ : U[F]) (L : ℂ → ℂ)
    (hL : MeromorphicNFOn L univ)
    (hSeries : ∀ s : halfPlane, L s = finiteHeckeL χ s) {z : ℂ}
    (hz : 1 / 2 < z.re) :
    logDeriv (shiftedRegularizedFiniteHeckeL χ L) z =
      logDeriv L (z + 1 / 2) + (if χ = 1 then 1 / (z - 1 / 2) else 0) := by
  let s : ℂ := z + 1 / 2
  have hs : 1 < s.re := by
    dsimp only [s]
    norm_num [Complex.add_re, Complex.div_re] at ⊢
    linarith
  have haL : AnalyticAt ℂ L (z + 1 / 2) :=
    (finiteHeckeL_logDeriv_hasSum_ideals χ L hL hSeries ⟨s, hs⟩).1
  have hd : DifferentiableAt ℂ (· + 1 / 2) z := by fun_prop
  have hD : deriv (fun w : ℂ ↦ w + 1 / 2) z = 1 := by simp
  have hlog : logDeriv (fun w : ℂ ↦ L (w + 1 / 2)) z = logDeriv L (z + 1 / 2) := by
    rw [logDeriv_fun_comp (g := (· + 1 / 2)) (x := z) haL.differentiableAt hd, hD, mul_one]
  by_cases hχ : χ = 1
  · subst χ
    rw [ite_eq_left rfl]
    have he : shiftedRegularizedFiniteHeckeL (1 : U[F]) L =ᶠ[𝓝 z]
        (fun w : ℂ ↦ (w - 1 / 2) * L (w + 1 / 2)) := by
      have hh : ∀ᶠ w : ℂ in 𝓝 z, 1 / 2 < w.re :=
        (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz
      filter_upwards [hh] with w hw
      have hs' : 1 < (w + 1 / 2).re := by
        norm_num [Complex.add_re, Complex.div_re] at ⊢
        linarith
      rw [shiftedRegularizedFiniteHeckeL, regularizedFiniteHeckeL_eq_on_right L hL
        (finiteHeckeL_logDeriv_hasSum_ideals 1 L hL hSeries ⟨w + 1 / 2, hs'⟩).1]
      congr 1
      ring
    have hh₁ : z - 1 / 2 ≠ 0 := by
      intro h
      have h' := congrArg Complex.re (sub_eq_zero.mp h)
      norm_num [Complex.div_re] at h'
      linarith
    have hh₂ : L (z + 1 / 2) ≠ 0 :=
      (finiteHeckeL_logDeriv_hasSum_ideals (1 : U[F]) L hL hSeries ⟨s, hs⟩).2.1
    rw [logDeriv_apply, he.deriv_eq, he.eq_of_nhds, ← logDeriv_apply,
      logDeriv_fun_mul (f := (· - 1 / 2)) (g := fun w ↦ L (w + 1 / 2)) z hh₁ hh₂
        (by fun_prop) (haL.differentiableAt.comp z hd), hlog]
    simp only [logDeriv_apply, deriv_sub_const, deriv_id'', one_div, add_comm]
  · rw [ite_eq_right hχ, add_zero]
    unfold shiftedRegularizedFiniteHeckeL regularizedFiniteHeckeL
    rw [ite_eq_right hχ]
    exact hlog

private theorem completedHeckeL_order_reflect (χ : U[F]) (s : ℂ) :
    meromorphicOrderAt (continuedCompletedHeckeL χ) s =
      meromorphicOrderAt (continuedCompletedHeckeL χ⁻¹) (1 - s) := by
  obtain ⟨ε, hε, hne, he⟩ := completedHeckeL_continuation_functionalEquation χ
    (continuedCompletedHeckeL χ) (continuedCompletedHeckeL χ⁻¹)
    (continuedCompletedHeckeL_spec χ).1 (continuedCompletedHeckeL_spec χ).2
    (continuedCompletedHeckeL_spec χ⁻¹).1 (continuedCompletedHeckeL_spec χ⁻¹).2
  let r (z : ℂ) := 1 - z
  have hr : HasDerivAt r (-1) s := by simpa [r] using (hasDerivAt_id s).const_sub 1
  have e : continuedCompletedHeckeL χ⁻¹ ∘ r = ε * continuedCompletedHeckeL χ := funext he
  have ho := meromorphicOrderAt_comp_of_deriv_ne_zero (f := continuedCompletedHeckeL χ⁻¹)
    (show AnalyticAt ℂ r s by dsimp [r]; fun_prop) (hr.deriv.trans_ne (by norm_num))
  rw [e, meromorphicOrderAt_mul_of_ne_zero (hε.analyticAt s) (hne s)] at ho
  exact ho

private theorem isEmpty_exteriorZeros_of_shiftedRegularizedFiniteHeckeL_on_closed_strip
    (τ : ℝ≥0ˣ →ₜ* C[F]) (hτ : RightInverse τ (ideleClassNorm F))
    {α : ℝ} (hα : 0 < α)
    (hr : ∀ (χ : U[F]), (∀ t, χ (τ t) = 1) →
      ∃ L : ℂ → ℂ, MeromorphicNFOn L univ ∧
        (∀ s : halfPlane, L s = finiteHeckeL χ s) ∧
        ∀ z : ℂ, α ≤ z.re → z.re < 1 / 2 → shiftedRegularizedFiniteHeckeL χ L z ≠ 0) :
    IsEmpty {p : {χ : U[F] // ∀ t : ℝ≥0ˣ, χ (τ t) = 1} × ℂ //
      0 < MeromorphicOn.divisor (continuedCompletedHeckeL p.1.val) univ p.2 ∧
        α ≤ |p.2.re - 1 / 2|} := by
  have hright (χ : U[F]) (hχ : ∀ t, χ (τ t) = 1) (s : ℂ)
      (hs : α ≤ s.re - 1 / 2) : meromorphicOrderAt (continuedCompletedHeckeL χ) s ≤ 0 := by
    by_contra! hS
    obtain ⟨hC, hEq⟩ := continuedCompletedHeckeL_spec χ
    have hlt : s.re < 1 :=
      completedHeckeL_continuation_zeros χ _ hC hEq (by linarith) hS
    obtain ⟨L, hL, hSeries, hn⟩ := hr χ hχ
    let z := s - (1 / 2 : ℂ)
    have he : z + 1 / 2 = s := sub_add_cancel s _
    have hza : α ≤ z.re := by
      simpa [z, Complex.sub_re, Complex.div_re] using hs
    have hz : -(1 / 2) < z.re := by linarith
    have hzu : z.re < 1 / 2 := by
      norm_num [z, Complex.sub_re, Complex.div_re]
      linarith
    have hAz := shiftedRegularizedFiniteHeckeL_analyticOnNhd τ hτ χ hχ L hL hSeries z hz
    have h0 := hAz.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr (hn z hza hzu)
    have hord := shiftedRegularizedFiniteHeckeL_order_pos_iff τ hτ χ hχ L hL hSeries hz
    rw [he, h0] at hord
    exact lt_irrefl _ (hord.mpr hS)
  refine ⟨fun ⟨⟨⟨χ, hχ⟩, s⟩, hs, hfar⟩ ↦ ?_⟩
  have hspec := continuedCompletedHeckeL_spec χ
  have hpos : 0 < meromorphicOrderAt (continuedCompletedHeckeL χ) s := by
    rw [MeromorphicOn.divisor_apply hspec.1.meromorphicOn (mem_univ _)] at hs
    cases h : meromorphicOrderAt (continuedCompletedHeckeL χ) s with
    | top => simp
    | coe k => simpa [h] using hs
  change α ≤ |s.re - 1 / 2| at hfar
  rcases le_or_gt 0 (s.re - 1 / 2) with h | h
  · rw [abs_of_nonneg h] at hfar
    exact hpos.not_ge (hright χ hχ s hfar)
  · rw [abs_of_neg h] at hfar
    have hχinv : ∀ t, χ⁻¹ (τ t) = 1 := fun t ↦ by
      change (χ (τ t))⁻¹ = 1
      rw [hχ t, inv_one]
    rw [completedHeckeL_order_reflect χ s] at hpos
    apply hpos.not_ge (hright χ⁻¹ hχinv (1 - s) _)
    simp only [Complex.sub_re, Complex.one_re]
    linarith

private theorem isEmpty_exteriorZeros_of_shiftedRegularizedFiniteHeckeL_on_strip
    (τ : ℝ≥0ˣ →ₜ* C[F]) (hτ : RightInverse τ (ideleClassNorm F))
    {a α : ℝ} (ha : 0 ≤ a) (haα : a < α)
    (hr : ∀ (χ : U[F]), (∀ t, χ (τ t) = 1) →
      ∃ L : ℂ → ℂ, MeromorphicNFOn L univ ∧
        (∀ s : halfPlane, L s = finiteHeckeL χ s) ∧
        ∀ z : ℂ, a < z.re → z.re < 1 / 2 → shiftedRegularizedFiniteHeckeL χ L z ≠ 0) :
    IsEmpty {p : {χ : U[F] // ∀ t : ℝ≥0ˣ, χ (τ t) = 1} × ℂ //
      0 < MeromorphicOn.divisor (continuedCompletedHeckeL p.1.val) univ p.2 ∧
        α ≤ |p.2.re - 1 / 2|} :=
  isEmpty_exteriorZeros_of_shiftedRegularizedFiniteHeckeL_on_closed_strip τ hτ
    (ha.trans_lt haα) (fun χ hχ ↦ by
      obtain ⟨L, hL, hS, hNZ⟩ := hr χ hχ
      exact ⟨L, hL, hS, fun z hz hz' ↦ hNZ z (haα.trans_le hz) hz'⟩)

/-- Paper: Theorem 12.5.1.1, pp. 519–520. A right-hand nonvanishing margin for
every character trivial on the norm section excludes the completed exterior zeros
at any strictly larger width.
Deviation: Nonvanishing of the shifted regularized finite functions is the hypothesis. -/
theorem isEmpty_exteriorZeros_of_shiftedRegularizedFiniteHeckeL
    (τ : ℝ≥0ˣ →ₜ* C[F]) (hτ : RightInverse τ (ideleClassNorm F))
    {a α : ℝ} (ha : 0 ≤ a) (haα : a < α)
    (hr : ∀ (χ : U[F]), (∀ t, χ (τ t) = 1) →
      ∃ L : ℂ → ℂ, MeromorphicNFOn L univ ∧
        (∀ s : halfPlane, L s = finiteHeckeL χ s) ∧
        ∀ z : ℂ, a < z.re → shiftedRegularizedFiniteHeckeL χ L z ≠ 0) :
    IsEmpty {p : {χ : U[F] // ∀ t : ℝ≥0ˣ, χ (τ t) = 1} × ℂ //
      0 < MeromorphicOn.divisor (continuedCompletedHeckeL p.1.val) univ p.2 ∧
        α ≤ |p.2.re - 1 / 2|} := by
  apply isEmpty_exteriorZeros_of_shiftedRegularizedFiniteHeckeL_on_strip τ hτ ha haα
  intro χ hχ
  obtain ⟨L, hL, hSeries, hn⟩ := hr χ hχ
  exact ⟨L, hL, hSeries, fun z hz _ ↦ hn z hz⟩

private theorem shiftedRegularizedFiniteHeckeL_ne_zero_of_half_lt_re
    (χ : U[F]) (L : ℂ → ℂ) (hL : MeromorphicNFOn L univ)
    (hSeries : ∀ s : halfPlane, L s = finiteHeckeL χ s) {z : ℂ}
    (hz : 1 / 2 < z.re) : shiftedRegularizedFiniteHeckeL χ L z ≠ 0 := by
  classical
  let s := z + 1 / 2
  have hs : 1 < s.re := by
    dsimp only [s]
    norm_num [Complex.add_re, Complex.div_re] at ⊢
    linarith
  have h := finiteHeckeL_logDeriv_hasSum_ideals χ L hL hSeries ⟨s, hs⟩
  by_cases hχ : χ = 1
  · subst χ
    rw [shiftedRegularizedFiniteHeckeL, regularizedFiniteHeckeL_eq_on_right L hL h.1]
    exact mul_ne_zero (sub_ne_zero.mpr fun hx ↦
      (ne_of_gt hs) (by simpa only [Complex.one_re] using congrArg Complex.re hx)) h.2.1
  · simpa only [shiftedRegularizedFiniteHeckeL, regularizedFiniteHeckeL, ite_eq_right hχ, s]
      using h.2.1

open Classical in
/-- The one-sided logarithmically weighted prime-ideal estimate for a unitary character.
Reconstruction: Theorem 12.5.1.1, pp. 519–520, requires exterior-zero cancellation.
The logarithmic derivative series in (B.7.1.1), p. 643, gives this arithmetic
condition for that cancellation. The principal pole supplies the term with
coefficient four. -/
def HeckeRieszLowerBound (χ : U[F]) (a : ℝ) : Prop :=
  ∃ C : ℝ, ∀ Y > 0, 0 ≤ realDirichletRieszMean (realHeckeLogDerivCoefficient χ) Y -
    4 * (if χ = 1 then 1 else 0) * Real.exp (Y / 2) + C * Real.exp (a * Y)

open Classical in
/-- The one-sided Hecke Riesz estimate restricted to prime absolute norms.
Reconstruction: In the logarithmic derivative series (B.7.1.1), p. 643,
prime norms come from degree-one prime ideals. The other prime-power
contributions are absorbed into the allowed error at positive exponents. -/
def HeckePrimeNormRieszLowerBound (χ : U[F]) (a : ℝ) : Prop :=
  ∃ C : ℝ, ∀ Y > 0, 0 ≤
    realDirichletRieszMean (fun n ↦ if n.Prime then realHeckeLogDerivCoefficient χ n else 0) Y -
      4 * (if χ = 1 then 1 else 0) * Real.exp (Y / 2) + C * Real.exp (a * Y)

open Asymptotics Finset in
private theorem heckeCompositeNorm_lSeriesSummable
    (χ : U[F])
    {s : ℂ} (hs : 1 / 2 < s.re) :
    LSeriesSummable (fun n ↦ if n.Prime then 0 else (realHeckeLogDerivCoefficient χ n : ℂ)) s := by
  obtain ⟨C, hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  refine LSeriesSummable_of_sum_norm_bigO ?_ (by norm_num : (0 : ℝ) ≤ 1 / 2) hs
  rw [isBigO_iff]
  refine ⟨(Module.finrank ℚ F : ℝ) * C, Eventually.of_forall fun m ↦ ?_⟩
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _), ← Real.sqrt_eq_rpow]
  have hsum : Chebyshev.psi m - Chebyshev.theta m =
      ∑ n ∈ Icc 1 m, if n.Prime then 0 else ArithmeticFunction.vonMangoldt n := by
    rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast, Finset.sum_filter]
    rw [← Finset.Icc_succ_left_eq_Ioc]
    exact Finset.sum_congr rfl fun n _ ↦ by split_ifs <;> simp_all
  calc
    _ ≤ ∑ n ∈ Icc 1 m, (Module.finrank ℚ F : ℝ) *
         (if n.Prime then 0 else ArithmeticFunction.vonMangoldt n) := by
      refine Finset.sum_le_sum fun n _ ↦ ?_
      split_ifs with hp
      · simp
      simp only [Complex.norm_real, Real.norm_eq_abs]
      exact (Complex.abs_re_le_norm _).trans (heckeLogDerivCoefficient_le_vonMangoldt χ n)
    _ = (Module.finrank ℚ F : ℝ) * (Chebyshev.psi m - Chebyshev.theta m) := by
      rw [hsum, Finset.mul_sum]
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hC m) (Nat.cast_nonneg _)

private theorem exists_abs_sub_realDirichletRieszMean_primeNorm_le
    (χ : U[F]) {a : ℝ} (ha : 0 < a) :
    ∃ D : ℝ, ∀ Y : ℝ,
      |realDirichletRieszMean (realHeckeLogDerivCoefficient χ) Y -
        realDirichletRieszMean (fun n ↦ if n.Prime then realHeckeLogDerivCoefficient χ n else 0) Y|
        ≤ D * Real.exp (a * Y) := by
  classical
  let prime (n : ℕ) := if n.Prime then realHeckeLogDerivCoefficient χ n else 0
  let tail (n : ℕ) := if n.Prime then 0 else realHeckeLogDerivCoefficient χ n
  have hTail : LSeriesSummable (fun n ↦ (tail n : ℂ)) ((1 / 2 + a : ℝ) : ℂ) := by
    have hs : 1 / 2 < ((1 / 2 + a : ℝ) : ℂ).re := by
      rw [Complex.ofReal_re]
      linarith
    convert heckeCompositeNorm_lSeriesSummable χ hs using 1
    funext n
    by_cases hn : n.Prime <;> simp [tail, hn]
  let D : ℝ := (∑' n, ‖LSeries.term (fun k ↦ (tail k : ℂ))
    ((1 / 2 + a : ℝ) : ℂ) n‖) / a
  have hEnvelope (Y : ℝ) : |realDirichletRieszMean tail Y| ≤ D * Real.exp (a * Y) :=
    abs_realDirichletRieszMean_le_of_LSeriesSummable tail ha hTail Y
  have hSplit : realHeckeLogDerivCoefficient χ = prime + tail := by
    funext n
    by_cases hn : n.Prime <;> simp [prime, tail, hn]
  refine ⟨D, fun Y ↦ ?_⟩
  change |realDirichletRieszMean (realHeckeLogDerivCoefficient χ) Y -
    realDirichletRieszMean prime Y| ≤ _
  rw [hSplit, realDirichletRieszMean_add, add_sub_cancel_left]
  exact hEnvelope Y

/-- At a positive error exponent, only the prime-norm terms are needed for
the one-sided Hecke Riesz estimate. -/
theorem heckeRieszLowerBound_iff_primeNorm (χ : U[F]) {a : ℝ} (ha : 0 < a) :
    HeckeRieszLowerBound χ a ↔ HeckePrimeNormRieszLowerBound χ a := by
  classical
  obtain ⟨D, hD⟩ := exists_abs_sub_realDirichletRieszMean_primeNorm_le χ ha
  unfold HeckeRieszLowerBound HeckePrimeNormRieszLowerBound
  constructor
  · rintro ⟨C, hC⟩
    exact ⟨C + D, fun Y hY ↦ by linarith only [hC Y hY, (abs_le.mp (hD Y)).2]⟩
  · rintro ⟨C, hC⟩
    exact ⟨C + D, fun Y hY ↦ by linarith only [hC Y hY, (abs_le.mp (hD Y)).1]⟩

open Classical in
/-- The damped negative part of the centered Hecke Riesz mean is integrable.
Reconstruction: The logarithmic derivative series (B.7.1.1), p. 643, lets the
negative part supply a holomorphic correction in the proof of exterior-zero
cancellation in Theorem 12.5.1.1, pp. 519–520. -/
def HeckeRieszNegativeMass (χ : U[F]) (a : ℝ) : Prop :=
  IntegrableOn (fun Y : ℝ ↦
    max 0 (-(realDirichletRieszMean (realHeckeLogDerivCoefficient χ) Y -
      4 * (if χ = 1 then 1 else 0) * Real.exp (Y / 2))) * Real.exp (-a * Y)) (Ioi 0)

open Classical in
/-- The damped negative Riesz mass computed from prime absolute norms.
Reconstruction: The reduction to prime norms retains degree-one terms from
(B.7.1.1), p. 643. The other terms have integrable exponential damping. -/
def HeckePrimeNormRieszNegativeMass (χ : U[F]) (a : ℝ) : Prop :=
  IntegrableOn (fun Y : ℝ ↦ max 0
    (-(realDirichletRieszMean (fun n ↦ if n.Prime then realHeckeLogDerivCoefficient χ n else 0) Y -
      4 * (if χ = 1 then 1 else 0) * Real.exp (Y / 2))) * Real.exp (-a * Y)) (Ioi 0)

/-- Removing nonprime norms preserves negative-part integrability at positive damping. -/
theorem heckeRieszNegativeMass_iff_primeNorm (χ : U[F]) {a : ℝ} (ha : 0 < a) :
    HeckeRieszNegativeMass χ a ↔ HeckePrimeNormRieszNegativeMass χ a := by
  classical
  let pole (Y : ℝ) := 4 * (if χ = 1 then 1 else 0 : ℝ) * Real.exp (Y / 2)
  let p (Y : ℝ) := realDirichletRieszMean (realHeckeLogDerivCoefficient χ) Y - pole Y
  let q (Y : ℝ) :=
    realDirichletRieszMean (fun n ↦ if n.Prime then realHeckeLogDerivCoefficient χ n else 0) Y - pole Y
  let f (Y : ℝ) := max 0 (-p Y) * Real.exp (-a * Y)
  let g (Y : ℝ) := max 0 (-q Y) * Real.exp (-a * Y)
  change IntegrableOn f (Ioi 0) ↔ IntegrableOn g (Ioi 0)
  obtain ⟨D, hD⟩ := exists_abs_sub_realDirichletRieszMean_primeNorm_le χ
    (show 0 < a / 2 by linarith)
  have hMeasPole : Measurable pole := by dsimp [pole]; fun_prop
  have hMeas (c : ℕ → ℝ) : Measurable
      (fun Y : ℝ ↦ max 0 (-(realDirichletRieszMean c Y - pole Y)) * Real.exp (-a * Y)) :=
    (measurable_const.max ((measurable_realDirichletRieszMean c).sub hMeasPole).neg).mul
      (by fun_prop)
  have hDiff : IntegrableOn (fun Y ↦ f Y - g Y) (Ioi 0) := by
    have hExp := (integrableOn_exp_mul_Ioi
      (show a / 2 - a < 0 by linarith) 0).const_mul D
    refine hExp.norm.mono' (((hMeas _).sub (hMeas _)).aestronglyMeasurable) ?_
    refine ae_of_all _ fun Y ↦ ?_
    change ‖f Y - g Y‖ ≤ ‖D * Real.exp ((a / 2 - a) * Y)‖
    dsimp only [f, g]
    rw [← sub_mul, norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _), Real.norm_eq_abs]
    have hMax : |max 0 (-p Y) - max 0 (-q Y)| ≤ |p Y - q Y| := by
      calc
        _ ≤ max |(0 : ℝ) - 0| |(-p Y) - (-q Y)| :=
          abs_max_sub_max_le_max (0 : ℝ) (-p Y) 0 (-q Y)
        _ = |p Y - q Y| := by
          rw [sub_self, abs_zero, max_eq_right (abs_nonneg ((-p Y) - (-q Y))),
            neg_sub_neg, abs_sub_comm]
    have hPQ : |p Y - q Y| ≤ D * Real.exp (a / 2 * Y) := by
      simpa only [p, q, sub_sub_sub_cancel_right] using hD Y
    calc
      _ ≤ (D * Real.exp (a / 2 * Y)) * Real.exp (-a * Y) :=
        mul_le_mul_of_nonneg_right (hMax.trans hPQ) (Real.exp_nonneg _)
      _ = D * Real.exp ((a / 2 - a) * Y) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring
      _ ≤ _ := le_abs_self _
  constructor
  · intro hf
    convert hf.sub hDiff using 1
    funext Y
    change g Y = f Y - (f Y - g Y)
    ring
  · intro hg
    convert hg.add hDiff using 1
    funext Y
    change f Y = g Y + (f Y - g Y)
    ring

open Classical in
private theorem shiftedRegularizedFiniteHeckeL_real_logDerivData
    (τ : ℝ≥0ˣ →ₜ* C[F]) (hτ : RightInverse τ (ideleClassNorm F))
    (χ : U[F]) (hχ : ∀ t, χ (τ t) = 1)
    (L Ldual : ℂ → ℂ) (hL : MeromorphicNFOn L univ)
    (hSeries : ∀ s : halfPlane, L s = finiteHeckeL χ s)
    (hLdual : MeromorphicNFOn Ldual univ)
    (hSeriesDual : ∀ s : halfPlane, Ldual s = finiteHeckeL χ⁻¹ s)
    {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1 / 2) :
    let ε : ℝ := if χ = 1 then 1 else 0
    let Z := shiftedRegularizedFiniteHeckeL χ L * shiftedRegularizedFiniteHeckeL χ⁻¹ Ldual
    AnalyticOnNhd ℂ Z {w | a < w.re} ∧ (∃ w : ℂ, a < w.re ∧ Z w ≠ 0) ∧
      ∀ w : ℂ, 1 / 2 < w.re →
        LSeriesHasSum (fun n ↦ (realHeckeLogDerivCoefficient χ n : ℂ)) (1 / 2 + w)
          (-logDeriv Z w / 2 + (ε : ℂ) / (w - 1 / 2)) := by
  classical
  let ε : ℝ := if χ = 1 then 1 else 0
  let Z₁ := shiftedRegularizedFiniteHeckeL χ L
  let Z₂ := shiftedRegularizedFiniteHeckeL χ⁻¹ Ldual
  have hχinv : ∀ t, χ⁻¹ (τ t) = 1 := fun t ↦ by
    change (χ (τ t))⁻¹ = 1
    rw [hχ t, inv_one]
  have hZ₁ := shiftedRegularizedFiniteHeckeL_analyticOnNhd τ hτ χ hχ L hL hSeries
  have hZ₂ := shiftedRegularizedFiniteHeckeL_analyticOnNhd τ hτ χ⁻¹ hχinv Ldual hLdual hSeriesDual
  have hZ : AnalyticOnNhd ℂ (Z₁ * Z₂) {w | a < w.re} := fun w hw ↦ by
    have hw' : a < w.re := hw
    have hwr : -(1 / 2) < w.re := by linarith
    exact (hZ₁ w hwr).mul (hZ₂ w hwr)
  have hNZ (w : ℂ) (hw : 1 / 2 < w.re) : Z₁ w ≠ 0 ∧ Z₂ w ≠ 0 :=
    ⟨shiftedRegularizedFiniteHeckeL_ne_zero_of_half_lt_re χ L hL hSeries hw,
      shiftedRegularizedFiniteHeckeL_ne_zero_of_half_lt_re χ⁻¹ Ldual hLdual hSeriesDual hw⟩
  have hNZ₁ := hNZ 1 (by norm_num)
  have hZ0 : ∃ w : ℂ, a < w.re ∧ (Z₁ * Z₂) w ≠ 0 :=
    ⟨1, by simpa using ha'.trans (by norm_num : (1 / 2 : ℝ) < 1),
      mul_ne_zero hNZ₁.1 hNZ₁.2⟩
  have hs (w : ℂ) (hw : 1 / 2 < w.re) : 1 < (w + 1 / 2).re := by
    norm_num [Complex.add_re, Complex.div_re] at ⊢
    linarith
  have hS (w : ℂ) (hw : 1 / 2 < w.re) :
      LSeriesHasSum (fun n ↦ (realHeckeLogDerivCoefficient χ n : ℂ)) (1 / 2 + w)
        (-(logDeriv L (w + 1 / 2) + logDeriv Ldual (w + 1 / 2)) / 2) := by
    rw [add_comm (1 / 2 : ℂ) w]
    exact finiteHeckeL_negLogDeriv_hasSum_realCoefficient χ L Ldual hL hSeries hLdual
      hSeriesDual ⟨w + 1 / 2, hs w hw⟩
  have hLog (w : ℂ) (hw : 1 / 2 < w.re) :
      LSeries (fun n ↦ (realHeckeLogDerivCoefficient χ n : ℂ)) (1 / 2 + w) =
        -logDeriv (Z₁ * Z₂) w / 2 + (ε : ℂ) / (w - 1 / 2) := by
    obtain ⟨hw₁, hw₂⟩ := hNZ w hw
    have hwr : -(1 / 2) < w.re := by linarith
    rw [(hS w hw).LSeries_eq,
      logDeriv_mul w hw₁ hw₂ (hZ₁ w hwr).differentiableAt (hZ₂ w hwr).differentiableAt]
    dsimp only [Z₁, Z₂]
    rw [logDeriv_shiftedRegularizedFiniteHeckeL χ L hL hSeries hw,
      logDeriv_shiftedRegularizedFiniteHeckeL χ⁻¹ Ldual hLdual hSeriesDual hw]
    have he : χ⁻¹ = 1 ↔ χ = 1 := inv_eq_one
    rw [he]
    by_cases hχ₀ : χ = 1
    · simp only [ε, hχ₀, ite_true, Complex.ofReal_one]
      ring
    · simp [ε, hχ₀]
  refine ⟨hZ, hZ0, fun w hw ↦ ?_⟩
  have h := hS w hw
  have e := h.LSeries_eq.symm.trans (hLog w hw)
  exact e ▸ h

private theorem shiftedRegularizedFiniteHeckeL_ne_zero_of_heckeRieszControl
    (τ : ℝ≥0ˣ →ₜ* C[F]) (hτ : RightInverse τ (ideleClassNorm F))
    (χ : U[F]) (hχ : ∀ t, χ (τ t) = 1)
    (L Ldual : ℂ → ℂ) (hL : MeromorphicNFOn L univ)
    (hSeries : ∀ s : halfPlane, L s = finiteHeckeL χ s)
    (hLdual : MeromorphicNFOn Ldual univ)
    (hSeriesDual : ∀ s : halfPlane, Ldual s = finiteHeckeL χ⁻¹ s)
    {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1 / 2)
    (hBound : HeckeRieszLowerBound χ a ∨ HeckeRieszNegativeMass χ a)
    {z : ℂ} (hz : a < z.re) : shiftedRegularizedFiniteHeckeL χ L z ≠ 0 := by
  classical
  let ε : ℝ := if χ = 1 then 1 else 0
  let Z₁ := shiftedRegularizedFiniteHeckeL χ L
  let Z₂ := shiftedRegularizedFiniteHeckeL χ⁻¹ Ldual
  obtain ⟨hZ, hZ0, hS⟩ :=
    shiftedRegularizedFiniteHeckeL_real_logDerivData τ hτ χ hχ
      L Ldual hL hSeries hLdual hSeriesDual ha ha'
  have hLog (w : ℂ) (hw : 1 / 2 < w.re) := (hS w hw).LSeries_eq
  have hne : (Z₁ * Z₂) z ≠ 0 := by
    rcases hBound with ⟨C, hC⟩ | hNeg
    · exact ne_zero_of_realDirichletRieszMean_lower_bound (realHeckeLogDerivCoefficient χ)
        (ε := ε) ha ha' (fun w hw ↦ (hS w hw).summable) hC hZ hZ0 hLog hz
    · exact ne_zero_of_realDirichletRieszMean_integrable_negative_part
        (realHeckeLogDerivCoefficient χ) (ε := ε) ha ha'
        (fun w hw ↦ (hS w hw).summable) hNeg hZ hZ0 hLog hz
  exact left_ne_zero_of_mul hne

private theorem isEmpty_exteriorZeros_of_heckeRieszControl
    (τ : ℝ≥0ˣ →ₜ* C[F]) (hτ : RightInverse τ (ideleClassNorm F))
    {a α : ℝ} (ha : 0 ≤ a) (ha' : a < 1 / 2) (haα : a < α)
    (hBound : ∀ (χ : U[F]), (∀ t, χ (τ t) = 1) →
      HeckeRieszLowerBound χ a ∨ HeckeRieszNegativeMass χ a) :
    IsEmpty {p : {χ : U[F] // ∀ t : ℝ≥0ˣ, χ (τ t) = 1} × ℂ //
      0 < MeromorphicOn.divisor (continuedCompletedHeckeL p.1.val) univ p.2 ∧
        α ≤ |p.2.re - 1 / 2|} := by
  apply isEmpty_exteriorZeros_of_shiftedRegularizedFiniteHeckeL τ hτ ha haα
  intro χ hχ
  obtain ⟨L, hL, hSeries⟩ := finiteHeckeL_exists_continuation χ
  obtain ⟨Ldual, hLdual, hSeriesDual⟩ := finiteHeckeL_exists_continuation χ⁻¹
  exact ⟨L, hL, hSeries, fun z hz ↦
    shiftedRegularizedFiniteHeckeL_ne_zero_of_heckeRieszControl τ hτ χ hχ
      L Ldual hL hSeries hLdual hSeriesDual ha ha' (hBound χ hχ) hz⟩

/-- Paper: Theorem 12.5.1.1, pp. 519–520. The prime-ideal bound at one exponent
strictly below the strip width suffices for the exterior cancellation at that width.
Reconstruction: The manuscript states the trace formula. The hypothesis here is
the one-sided Riesz bound obtained from the ideal logarithmic derivative series
in (B.7.1.1), p. 643, and the negative-residue Laplace criterion.
Deviation: The Riesz bound is an additional hypothesis, and the conclusion is
the equivalent emptiness statement. -/
theorem isEmpty_exteriorZeros_of_heckeRieszLowerBound
    (τ : ℝ≥0ˣ →ₜ* C[F]) (hτ : RightInverse τ (ideleClassNorm F))
    {a α : ℝ} (ha : 0 ≤ a) (ha' : a < 1 / 2) (haα : a < α)
    (hBound : ∀ (χ : U[F]), (∀ t, χ (τ t) = 1) → HeckeRieszLowerBound χ a) :
    IsEmpty {p : {χ : U[F] // ∀ t : ℝ≥0ˣ, χ (τ t) = 1} × ℂ //
      0 < MeromorphicOn.divisor (continuedCompletedHeckeL p.1.val) univ p.2 ∧
        α ≤ |p.2.re - 1 / 2|} :=
  isEmpty_exteriorZeros_of_heckeRieszControl τ hτ ha ha' haα
    (fun χ hχ ↦ Or.inl (hBound χ hχ))

local notation "normOne" => (ideleClassNorm F).ker
local notation "normMod" => (continuousIdeleClassNorm F : C[F] →ₜ* ℝ≥0ˣ)
local notation "isNormMod" => (⟨isProperMap_ideleClassNorm F, ideleClassNorm_ne_one (F := F)⟩ :
  IsModulation normMod)
local notation "extOrd(" χ ", " s ")" =>
  MeromorphicOn.divisor (continuedCompletedHeckeL (F := F) χ) univ s
local notation "extZeros(" τ ", " α ")" =>
  {z : {χ : U[F] // ∀ t : ℝ≥0ˣ, χ (τ t) = 1} × ℂ //
    0 < extOrd(z.1.val, z.2) ∧ α ≤ |z.2.re - 1 / 2|}
local notation "extTerm(" φ ", " z ")" =>
  ((extOrd((z).val.1.val, (z).val.2) : ℤ) : ℂ) *
    modulatedFourierMellin normMod univ isNormMod (ideleClassTamagawaMeasure F)
      (φ : BruhatCompactSupport C[F]).val (ideleClassNormTwist (z).val.1.val ((z).val.2 - 1 / 2))

/-- Paper: Theorem 12.5.1.1, pp. 519–520. The exterior zero terms cancel at every
positive width under the one-sided prime-ideal Riesz bounds.
Reconstruction: The Riesz premise comes from the ideal series in (B.7.1.1),
p. 643, and reduces the trace comparison to a bound on prime-ideal data.
Deviation: The trace cancellation is conditional on the prime-ideal bound. -/
theorem traceFormula_exteriorZeros_of_heckeRieszLowerBounds
    (τ : ℝ≥0ˣ →ₜ* C[F]) (hτ : RightInverse τ (ideleClassNorm F))
    (hBound : ∀ (χ : U[F]), (∀ t, χ (τ t) = 1) →
      ∀ a : ℝ, 0 < a → a < 1 / 2 → HeckeRieszLowerBound χ a)
    (φ : BruhatCompactSupport C[F]) (hφ : ∀ g : normOne, φ.val g = 0)
    {α : ℝ} (hα : 0 < α) : HasSum (fun z : extZeros(τ, α) ↦ extTerm(φ, z)) 0 := by
  obtain ⟨a, ha, hlt⟩ := exists_between (lt_min hα (by norm_num : (0 : ℝ) < 1 / 2))
  have ha' : a < 1 / 2 := hlt.trans_le (min_le_right _ _)
  exact (hasSum_exteriorZeros_iff_isEmpty τ hτ α).mpr
    (isEmpty_exteriorZeros_of_heckeRieszLowerBound τ hτ ha.le ha' (hlt.trans_le (min_le_left _ _))
      (fun χ hχ ↦ hBound χ hχ a ha ha')) φ hφ

/-- Paper: Theorem 12.5.1.1, pp. 519–520. Prime-norm Riesz bounds suffice for
exterior-zero cancellation at every positive width.
Reconstruction: The input keeps the degree-one prime terms in the
logarithmic derivative series (B.7.1.1), p. 643.
Deviation: The cancellation is conditional on this degree-one bound. -/
theorem traceFormula_exteriorZeros_of_heckePrimeNormRieszLowerBounds
    (τ : ℝ≥0ˣ →ₜ* C[F]) (hτ : RightInverse τ (ideleClassNorm F))
    (hBound : ∀ (χ : U[F]), (∀ t, χ (τ t) = 1) →
      ∀ a : ℝ, 0 < a → a < 1 / 2 → HeckePrimeNormRieszLowerBound χ a)
    (φ : BruhatCompactSupport C[F]) (hφ : ∀ g : normOne, φ.val g = 0)
    {α : ℝ} (hα : 0 < α) : HasSum (fun z : extZeros(τ, α) ↦ extTerm(φ, z)) 0 :=
  traceFormula_exteriorZeros_of_heckeRieszLowerBounds τ hτ
    (fun χ hχ a ha ha' ↦ (heckeRieszLowerBound_iff_primeNorm χ ha).mpr (hBound χ hχ a ha ha'))
    φ hφ hα

/-- Paper: Theorem 12.5.1.1, pp. 519–520. Exterior zeros cancel if every
normalized character has finite damped negative Riesz mass.
Reconstruction: The correction is the transform of the negative part
of the Riesz mean obtained from (B.7.1.1), p. 643.
Deviation: Cancellation is conditional on the weighted integrability. -/
theorem traceFormula_exteriorZeros_of_heckePrimeNormRieszNegativeMass
    (τ : ℝ≥0ˣ →ₜ* C[F]) (hτ : RightInverse τ (ideleClassNorm F))
    (hNeg : ∀ (χ : U[F]), (∀ t, χ (τ t) = 1) →
      ∀ a : ℝ, 0 < a → a < 1 / 2 → HeckePrimeNormRieszNegativeMass χ a)
    (φ : BruhatCompactSupport C[F]) (hφ : ∀ g : normOne, φ.val g = 0)
    {α : ℝ} (hα : 0 < α) : HasSum (fun z : extZeros(τ, α) ↦ extTerm(φ, z)) 0 := by
  obtain ⟨a, ha, hlt⟩ := exists_between (lt_min hα (by norm_num : (0 : ℝ) < 1 / 2))
  have ha' : a < 1 / 2 := hlt.trans_le (min_le_right _ _)
  exact (hasSum_exteriorZeros_iff_isEmpty τ hτ α).mpr
    (isEmpty_exteriorZeros_of_heckeRieszControl τ hτ ha.le ha' (hlt.trans_le (min_le_left _ _))
      (fun χ hχ ↦ Or.inr ((heckeRieszNegativeMass_iff_primeNorm χ ha).mpr
        (hNeg χ hχ a ha ha')))) φ hφ

/-- Paper: Theorem 12.5.1.1, pp. 519–520. A compact signed ideal band with
finite weighted negative mass suffices for the exact exterior cancellation.
Reconstruction: The kernel is filtered by two shifted derivatives to cancel
the principal terms in the logarithmic derivative series (B.7.1.1), p. 643.
Deviation: The weighted negative mass is an extra arithmetic hypothesis. -/
theorem traceFormula_exteriorZeros_of_filteredHeckeBandNegativeMass
    (τ : ℝ≥0ˣ →ₜ* C[F]) (hτ : RightInverse τ (ideleClassNorm F))
    {K : ℝ → ℝ} (hK : ContDiff ℝ 2 K) (hKs : HasCompactSupport K)
    (hK₀ : ∀ y ≤ 0, K y = 0)
    (hKpos : ∀ x : ℝ, 0 < x →
      0 < (bilateralLaplace (fun y ↦ (K y : ℂ)) (-(x : ℂ))).re)
    (hKne : ∀ z : ℂ, 0 < z.re → z.re < 1 / 2 →
      bilateralLaplace (fun y ↦ (K y : ℂ)) (-z) ≠ 0)
    (hNeg : ∀ (χ : U[F]), (∀ t, χ (τ t) = 1) →
      ∀ a : ℝ, 0 < a → a < 1 / 2 →
        IntegrableOn (fun Y : ℝ ↦ max 0 (-(realDirichletBand (realHeckeLogDerivCoefficient χ)
          (iteratedShiftedDerivKernel (1 / 2) K) Y)) * Real.exp (-a * Y)) (Ioi 0))
    (φ : BruhatCompactSupport C[F]) (hφ : ∀ g : normOne, φ.val g = 0)
    {α : ℝ} (hα : 0 < α) : HasSum (fun z : extZeros(τ, α) ↦ extTerm(φ, z)) 0 := by
  classical
  obtain ⟨a, ha, hlt⟩ := exists_between (lt_min hα (by norm_num : (0 : ℝ) < 1 / 2))
  have ha' : a < 1 / 2 := hlt.trans_le (min_le_right _ _)
  let K₂ := iteratedShiftedDerivKernel (1 / 2) K
  let B (w : ℂ) := bilateralLaplace (fun y ↦ (K y : ℂ)) (-w)
  let B₂ (w : ℂ) := bilateralLaplace (fun y ↦ (K₂ y : ℂ)) (-w)
  obtain ⟨hKC, hK₂s, hK₂₀⟩ := iterated_shifted_deriv_real_compact_and_causal
    (1 / 2) hK hKs hK₀
  have hB (w : ℂ) : B₂ w = (w - 1 / 2) ^ 2 * B w := by
    simpa only [B₂, B, K₂, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
      using bilateralLaplace_iterated_shifted_deriv_real_compact (1 / 2) hK hKs w
  have hBpole : B₂ (1 / 2) = 0 := by rw [hB, sub_self]; simp
  have hBpos (x : ℝ) (hx : a < x) : B₂ x = 0 ∨ 0 < (B₂ x).re := by
    by_cases h : x = 1 / 2
    · left
      simpa only [h, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] using hBpole
    · right
      rw [hB, show (x : ℂ) - 1 / 2 = ((x - 1 / 2 : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      exact mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr h)) (hKpos x (ha.trans hx))
  refine (hasSum_exteriorZeros_iff_isEmpty τ hτ α).mpr
    (isEmpty_exteriorZeros_of_shiftedRegularizedFiniteHeckeL_on_strip τ hτ ha.le
      (hlt.trans_le (min_le_left _ _)) ?_) φ hφ
  intro χ hχ
  obtain ⟨L, hL, hSeries⟩ := finiteHeckeL_exists_continuation χ
  obtain ⟨Ldual, hLdual, hSeriesDual⟩ := finiteHeckeL_exists_continuation χ⁻¹
  obtain ⟨hZ, hZ0, hS⟩ :=
    shiftedRegularizedFiniteHeckeL_real_logDerivData τ hτ χ hχ
      L Ldual hL hSeries hLdual hSeriesDual ha.le ha'
  refine ⟨L, hL, hSeries, ?_⟩
  intro z hz hzu
  apply left_ne_zero_of_mul (b := shiftedRegularizedFiniteHeckeL χ⁻¹ Ldual z)
  have hz' : z ≠ 1 / 2 := fun e ↦ (ne_of_lt hzu) (by simpa using congrArg Complex.re e)
  have hn : B₂ z ≠ 0 := by
    rw [hB]
    exact mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr hz')) (hKne z (ha.trans hz) hzu)
  exact ne_zero_of_realDirichletBand_integrable_negative_part (realHeckeLogDerivCoefficient χ)
    hKC hK₂s hK₂₀ ha' (fun w hw ↦ (hS w hw).summable) (fun _ ↦ rfl)
    hBpole hBpos (hNeg χ hχ a ha ha') hZ hZ0 (fun w hw ↦ (hS w hw).LSeries_eq) hz hn

/-- Paper: Theorem 12.5.1.1, pp. 519–520. Weighted negative mass for one
fixed filtered ideal band suffices for exterior-zero cancellation.
Reconstruction: The four-box kernel is an explicit compact profile for the
logarithmic derivative series (B.7.1.1), p. 643.
Deviation: Finiteness of the weighted negative mass is an arithmetic hypothesis. -/
theorem traceFormula_exteriorZeros_of_fourBoxHeckeBandNegativeMass
    (τ : ℝ≥0ˣ →ₜ* C[F]) (hτ : RightInverse τ (ideleClassNorm F))
    (hNeg : ∀ (χ : U[F]), (∀ t, χ (τ t) = 1) →
      ∀ a : ℝ, 0 < a → a < 1 / 2 →
        IntegrableOn (fun Y : ℝ ↦ max 0 (-(realDirichletBand (realHeckeLogDerivCoefficient χ)
          (iteratedShiftedDerivKernel (1 / 2) fourBoxSpline) Y)) * Real.exp (-a * Y)) (Ioi 0))
    (φ : BruhatCompactSupport C[F]) (hφ : ∀ g : normOne, φ.val g = 0)
    {α : ℝ} (hα : 0 < α) : HasSum (fun z : extZeros(τ, α) ↦ extTerm(φ, z)) 0 :=
  traceFormula_exteriorZeros_of_filteredHeckeBandNegativeMass τ hτ
    contDiff_fourBoxSpline hasCompactSupport_fourBoxSpline fourBoxSpline_eq_zero_of_nonpos
    (fun _ hx ↦ bilateralLaplace_fourBoxSpline_re_pos hx)
    (fun _ hz _ ↦ bilateralLaplace_fourBoxSpline_ne_zero hz) hNeg φ hφ hα

/-- Paper: Theorem 12.5.1.1, pp. 519–520. The weighted negative mass at the
specified width suffices for exterior-zero cancellation at that width.
Reconstruction: The four-box profile filters the ideal logarithmic derivative
series (B.7.1.1), p. 643, and the Laplace argument includes the boundary line.
Deviation: Finiteness of the weighted negative mass is an arithmetic hypothesis. -/
theorem traceFormula_exteriorZeros_of_fourBoxHeckeBandNegativeMass_at_width
    (τ : ℝ≥0ˣ →ₜ* C[F]) (hτ : RightInverse τ (ideleClassNorm F))
    {α : ℝ} (hα : 0 < α) (hα' : α < 1 / 2)
    (hNeg : ∀ (χ : U[F]), (∀ t, χ (τ t) = 1) →
      IntegrableOn (fun Y : ℝ ↦ max 0 (-(realDirichletBand (realHeckeLogDerivCoefficient χ)
        (iteratedShiftedDerivKernel (1 / 2) fourBoxSpline) Y)) * Real.exp (-α * Y)) (Ioi 0))
    (φ : BruhatCompactSupport C[F]) (hφ : ∀ g : normOne, φ.val g = 0) :
    HasSum (fun z : extZeros(τ, α) ↦ extTerm(φ, z)) 0 := by
  classical
  let K₂ := iteratedShiftedDerivKernel (1 / 2) fourBoxSpline
  let B₂ (w : ℂ) := bilateralLaplace (fun y ↦ (K₂ y : ℂ)) (-w)
  let δ : ℝ := (1 / 2 - α) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  obtain ⟨hKC, hKs, hK₀⟩ := iterated_shifted_deriv_real_compact_and_causal
    (1 / 2) contDiff_fourBoxSpline hasCompactSupport_fourBoxSpline fourBoxSpline_eq_zero_of_nonpos
  have hB (w : ℂ) : B₂ w =
      (w - 1 / 2) ^ 2 * bilateralLaplace (fun y ↦ (fourBoxSpline y : ℂ)) (-w) := by
    simpa only [B₂, K₂, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
      using bilateralLaplace_iterated_shifted_deriv_real_compact (1 / 2)
        contDiff_fourBoxSpline hasCompactSupport_fourBoxSpline w
  have hBpole : B₂ (1 / 2) = 0 := by rw [hB, sub_self]; simp
  have hBpositive (x : ℝ) (hx : 0 < x) (hx' : x ≠ 1 / 2) : 0 < (B₂ (x : ℂ)).re := by
    rw [hB, show (x : ℂ) - 1 / 2 = ((x - 1 / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hx')) (bilateralLaplace_fourBoxSpline_re_pos hx)
  have hBpos (x : ℝ) (hx : α < x) : B₂ x = 0 ∨ 0 < (B₂ x).re := by
    by_cases h : x = 1 / 2
    · left
      simpa only [h, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] using hBpole
    · exact Or.inr (hBpositive x (hα.trans hx) h)
  have hBne (w : ℂ) (hw : 0 < w.re) (hw' : w.re < 1 / 2) : B₂ w ≠ 0 := by
    have hne : w ≠ (1 / 2 : ℂ) := fun h ↦ (ne_of_lt hw') (by simpa using congrArg Complex.re h)
    rw [hB]
    exact mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr hne)) (bilateralLaplace_fourBoxSpline_ne_zero hw)
  refine (hasSum_exteriorZeros_iff_isEmpty τ hτ α).mpr
    (isEmpty_exteriorZeros_of_shiftedRegularizedFiniteHeckeL_on_closed_strip τ hτ hα ?_) φ hφ
  intro χ hχ
  obtain ⟨L, hL, hSeries⟩ := finiteHeckeL_exists_continuation χ
  obtain ⟨Ldual, hLdual, hSeriesDual⟩ := finiteHeckeL_exists_continuation χ⁻¹
  obtain ⟨hZ, _, hS⟩ :=
    shiftedRegularizedFiniteHeckeL_real_logDerivData τ hτ χ hχ
      L Ldual hL hSeries hLdual hSeriesDual (a := 0) le_rfl (by norm_num)
  let Z := shiftedRegularizedFiniteHeckeL χ L * shiftedRegularizedFiniteHeckeL χ⁻¹ Ldual
  have hZ₀ : ∃ w : ℂ, α < w.re ∧ Z w ≠ 0 :=
    ⟨1, hα'.trans (by norm_num), mul_ne_zero
      (shiftedRegularizedFiniteHeckeL_ne_zero_of_half_lt_re χ L hL hSeries (by norm_num))
      (shiftedRegularizedFiniteHeckeL_ne_zero_of_half_lt_re χ⁻¹ Ldual hLdual hSeriesDual (by norm_num))⟩
  have hStrip := (integrable_abs_and_ne_zero_of_realDirichletBand_integrable_negative_part
    (realHeckeLogDerivCoefficient χ) hKC hKs hK₀ hα hα' hδ
    (fun w hw ↦ (hS w hw).summable) (fun _ ↦ rfl) hBpole hBpos
    (hBpositive α hα hα'.ne)
    (fun w hw hwδ ↦ hBne w (hα.trans hw) (by dsimp [δ] at hwδ; linarith))
    (hNeg χ hχ) hZ hZ₀ (fun w hw ↦ (hS w hw).LSeries_eq)).2
  exact ⟨L, hL, hSeries, fun z hz hz' ↦
    left_ne_zero_of_mul (b := shiftedRegularizedFiniteHeckeL χ⁻¹ Ldual z)
      (hStrip z hz (hBne z (hα.trans_le hz) hz'))⟩

open Classical in
private theorem exists_abs_sub_realHeckeBand_primeNorm_le (χ : U[F])
    {K : ℝ → ℝ} (hK : Continuous K) (hKs : HasCompactSupport K) (hK₀ : ∀ t ≤ 0, K t = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Y : ℝ,
      |realDirichletBand (realHeckeLogDerivCoefficient χ) K Y -
        realDirichletBand (fun n ↦ if n.Prime then realHeckeLogDerivCoefficient χ n else 0) K Y| ≤ C := by
  let c := realHeckeLogDerivCoefficient χ
  let prime (n : ℕ) := if n.Prime then c n else 0
  let tail (n : ℕ) := if n.Prime then 0 else c n
  let d : ℝ := Module.finrank ℚ F
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have hSplit : c = prime + tail := by
    funext n
    by_cases hp : n.Prime <;> simp [prime, tail, Pi.add_apply, hp]
  have hc (n : ℕ) : |c n| ≤ d * ArithmeticFunction.vonMangoldt n :=
    (Complex.abs_re_le_norm _).trans (heckeLogDerivCoefficient_le_vonMangoldt χ n)
  obtain ⟨M, hM, hBand⟩ := exists_abs_realDirichletBand_le_of_sum_abs_le_exp_half hK hKs hK₀
  obtain ⟨C, hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  refine ⟨M * (d * max 0 C), by positivity, fun Y ↦ ?_⟩
  let N := ⌊Real.exp Y⌋₊
  have hSum : (∑ n ∈ Finset.Ioc 0 N, |tail n|) ≤ d * max 0 C * Real.exp (Y / 2) := by
    have hCheb : Chebyshev.psi (Real.exp Y) - Chebyshev.theta (Real.exp Y) =
        ∑ n ∈ Finset.Ioc 0 N, if n.Prime then 0 else ArithmeticFunction.vonMangoldt n := by
      rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Finset.sum_filter]
      exact Finset.sum_congr rfl fun n _ ↦ by split_ifs <;> simp_all
    have hExp : Real.sqrt (Real.exp Y) = Real.exp (Y / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.exp_mul]; congr 1; ring
    calc
      _ ≤ ∑ n ∈ Finset.Ioc 0 N, d * (if n.Prime then 0 else ArithmeticFunction.vonMangoldt n) := by
        refine Finset.sum_le_sum fun n _ ↦ ?_
        by_cases h : n.Prime
        · simp [tail, h]
        · simpa [tail, h] using hc n
      _ = d * (Chebyshev.psi (Real.exp Y) - Chebyshev.theta (Real.exp Y)) := by
        rw [hCheb, Finset.mul_sum]
      _ ≤ d * (C * Real.sqrt (Real.exp Y)) := mul_le_mul_of_nonneg_left (hC _) hd
      _ ≤ _ := by
        rw [hExp, mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _)) hd
  change |realDirichletBand c K Y - realDirichletBand prime K Y| ≤ _
  rw [hSplit, realDirichletBand_add prime tail hK₀, add_sub_cancel_left]
  exact hBand tail (d * max 0 C) Y hSum

/-- On a compact causal Hecke band, composite norms do not affect finiteness of
the weighted negative mass at a positive exponent. -/
theorem realHeckeBandNegativeMass_iff_primeNorm (χ : U[F])
    {K : ℝ → ℝ} (hK : Continuous K) (hKs : HasCompactSupport K) (hK₀ : ∀ t ≤ 0, K t = 0)
    {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun y ↦ max 0 (-realDirichletBand (realHeckeLogDerivCoefficient χ) K y) *
      Real.exp (-a * y)) (Ioi 0) ↔
      IntegrableOn (fun y ↦ max 0 (-(realDirichletBand
        (fun n ↦ if n.Prime then realHeckeLogDerivCoefficient χ n else 0) K y)) *
        Real.exp (-a * y)) (Ioi 0) := by
  obtain ⟨C, hC, hErr⟩ := exists_abs_sub_realHeckeBand_primeNorm_le χ hK hKs hK₀
  exact integrableOn_weighted_negative_realDirichletBand_iff_of_abs_sub_le _ _ hK.measurable ha hC
    (fun y _ ↦ hErr y)

/-- Paper: Theorem 12.5.1.1, pp. 519–520. Weighted negative mass at the
specified width can be tested using only ideals of prime absolute norm.
Reconstruction: The compact four-box band for (B.7.1.1), p. 643, has a
uniformly bounded contribution from composite norms.
Deviation: Finiteness of the weighted negative mass is an arithmetic hypothesis. -/
theorem traceFormula_exteriorZeros_of_fourBoxHeckePrimeBandNegativeMass_at_width
    (τ : ℝ≥0ˣ →ₜ* C[F]) (hτ : RightInverse τ (ideleClassNorm F))
    {α : ℝ} (hα : 0 < α) (hα' : α < 1 / 2)
    (hNeg : ∀ (χ : U[F]), (∀ t, χ (τ t) = 1) →
      IntegrableOn (fun Y : ℝ ↦ max 0 (-(realDirichletBand
        (fun n ↦ if n.Prime then realHeckeLogDerivCoefficient χ n else 0)
        (iteratedShiftedDerivKernel (1 / 2) fourBoxSpline) Y)) * Real.exp (-α * Y)) (Ioi 0))
    (φ : BruhatCompactSupport C[F]) (hφ : ∀ g : normOne, φ.val g = 0) :
    HasSum (fun z : extZeros(τ, α) ↦ extTerm(φ, z)) 0 := by
  obtain ⟨hKC, hKs, hK₀⟩ := iterated_shifted_deriv_real_compact_and_causal
    (1 / 2) contDiff_fourBoxSpline hasCompactSupport_fourBoxSpline fourBoxSpline_eq_zero_of_nonpos
  refine traceFormula_exteriorZeros_of_fourBoxHeckeBandNegativeMass_at_width τ hτ hα hα'
    (fun χ hχ ↦ ?_) φ hφ
  exact (realHeckeBandNegativeMass_iff_primeNorm χ hKC hKs hK₀ hα).mpr (hNeg χ hχ)

end HeckeRiesz

end RiemannMasullo.Isolated
