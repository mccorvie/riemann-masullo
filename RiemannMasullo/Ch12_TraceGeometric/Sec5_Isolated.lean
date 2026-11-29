module

import Mathlib.Geometry.Manifold.PartitionOfUnity
import RiemannMasullo.AppC_LCTVS.Sec3a_part2
import RiemannMasullo.Ch10_TraceSpectral.Sec4a
import RiemannMasullo.Ch10_TraceSpectral.Sec4b_ProjectedKernels
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import RiemannMasullo.Ch12_TraceGeometric.Sec5

/-! # Isolated statements of §12.5

The projective strip kernel and its consequences for the smoothened geometric diagonal.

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

/-- Paper: (12.4.1.8)–(12.4.1.10), pp. 516–517, and (12.5.1.4), p. 520.
For two separated masks around the convolution, the projected trace differs from the
outer-mask trace by a pairing of the missing inner mask with the fixed projected convolution.
Reconstruction: The hypotheses express preservation of theta by convolution and separation
of the outer commutator from the inner transition. This is the trace identity on one width. -/
theorem separatedCutoff_trace_projectedConvolution {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (P C M B : H →L[ℂ] H) (hP : P * P = P) (hPCP : P * (C * P) = P * C)
    (hCP : IsNuclearOperator (C * P)) (hMC : IsNuclearOperator (M * C - C * M))
    (hBC : IsNuclearOperator (B * C - C * B))
    (hseparated : (M * C - C * M) * B = M * C - C * M) :
    ∃ (hPC : IsNuclearOperator (P * C)) (hT : IsNuclearOperator (M * C * B * P)),
      hilbertTrace ⟨_, hT⟩ =
        hilbertTrace ⟨_, mul_mem_nuclearEndomorphisms_left M ⟨_, hCP⟩⟩ -
        hilbertTrace ⟨_, mul_mem_nuclearEndomorphisms_left (M * (1 - B)) ⟨_, hPC⟩⟩ := by
  let left (A : H →L[ℂ] H) (T : nuclearEndomorphisms H) : nuclearEndomorphisms H :=
    ⟨A * T.val, mul_mem_nuclearEndomorphisms_left A T⟩
  let right (T : nuclearEndomorphisms H) (A : H →L[ℂ] H) : nuclearEndomorphisms H :=
    ⟨T.val * A, mul_mem_nuclearEndomorphisms_right A T⟩
  let CP : nuclearEndomorphisms H := ⟨C * P, hCP⟩
  let PC := left P CP
  have hPC : PC.val = P * C := hPCP
  have h_single (A : H →L[ℂ] H) (T : nuclearEndomorphisms H)
      (hT : T.val = C * A * P) : hilbertTrace T = hilbertTrace (left A PC) := by
    have hTP : right T P = T := Subtype.ext (by
      change T.val * P = T.val
      rw [hT, mul_assoc (C * A), hP])
    have hPT : left P T = right (right PC A) P := Subtype.ext (by
      change P * T.val = PC.val * A * P
      rw [hT, hPC]
      simp only [mul_assoc])
    have hPPC : left P (right PC A) = right PC A := Subtype.ext (by
      change P * (PC.val * A) = PC.val * A
      rw [hPC, ← mul_assoc, ← mul_assoc, hP])
    calc
      hilbertTrace T = hilbertTrace (right T P) := congrArg hilbertTrace hTP.symm
      _ = hilbertTrace (left P T) := (spectralRestriction_cyclic P T).symm
      _ = hilbertTrace (right (right PC A) P) := congrArg hilbertTrace hPT
      _ = hilbertTrace (left P (right PC A)) := (spectralRestriction_cyclic P _).symm
      _ = hilbertTrace (right PC A) := congrArg hilbertTrace hPPC
      _ = hilbertTrace (left A PC) := (spectralRestriction_cyclic A PC).symm
  let MC : nuclearEndomorphisms H := ⟨M * C - C * M, hMC⟩
  let BC : nuclearEndomorphisms H := ⟨B * C - C * B, hBC⟩
  let T_M := left M CP - right MC P
  let T_MB := left (M * B) CP - right (left M BC + right MC B) P
  have hM : T_M.val = C * M * P := by
    change M * (C * P) - (M * C - C * M) * P = C * M * P
    noncomm_ring
  have hMB : T_MB.val = C * (M * B) * P := by
    change (M * B) * (C * P) - (M * (B * C - C * B) + (M * C - C * M) * B) * P =
      C * (M * B) * P
    noncomm_ring
  let T := T_MB + (left M CP - T_M)
  have hT : T.val = M * C * B * P := by
    change T_MB.val + (M * (C * P) - T_M.val) = M * C * B * P
    rw [hMB, hM]
    calc
      _ = C * (M * B) * P + ((M * C - C * M) * B) * P := by
        rw [hseparated]
        noncomm_ring
      _ = _ := by noncomm_ring
  have hsub : left (M * B) PC - left M PC = -left (M * (1 - B)) PC := Subtype.ext (by
    change (M * B) * PC.val - M * PC.val = -(M * (1 - B) * PC.val)
    noncomm_ring)
  obtain ⟨tr, htr⟩ := hilbertTrace_linear (H := H)
  have hcalc : hilbertTrace T =
      hilbertTrace (left M CP) - hilbertTrace (left (M * (1 - B)) PC) := by
    have ht : hilbertTrace T =
        hilbertTrace T_MB + (hilbertTrace (left M CP) - hilbertTrace T_M) := by
      simp only [← htr, T, map_add, map_sub]
    have hdiff : hilbertTrace (left (M * B) PC) - hilbertTrace (left M PC) =
        -hilbertTrace (left (M * (1 - B)) PC) := by
      simp only [← htr, ← map_sub, ← map_neg, hsub]
    rw [ht, h_single _ _ hMB, h_single _ _ hM]
    linear_combination hdiff
  refine ⟨hPC ▸ PC.property, hT ▸ T.property, ?_⟩
  exact (congrArg hilbertTrace (Subtype.ext hT.symm)).trans
    (hcalc.trans (congrArg (fun N ↦ hilbertTrace (left M CP) - hilbertTrace N)
      (Subtype.ext (by change _ * PC.val = _ * (P * C); rw [hPC]))))

section SemilocalCutoffTransport

open IsDedekindDomain

/-- The scalar Mellin identity for rational semilocal Fourier followed by the prime-to-`P`
theta sum. The identity uses no division by zeta, so it holds at zeros as well.
This is the multiplier in the rational norm-radial presentation of the semilocal Fourier
transform, as in Connes–Consani, §4.4, (17)–(19), p. 468. -/
theorem riemannZeta_removedEuler_mul_sLocalFourier (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) {s : ℂ} (hs : 0 < s.re) (hs' : s.re < 1) :
    let a : ℂ → ℂ := fun z ↦ ∏ p ∈ P, (1 - (p : ℂ) ^ (-z))
    (riemannZeta s * a s) *
        ((Complex.Gammaℝ s / Complex.Gammaℝ (1 - s)) * (a (1 - s) / a s)) =
      riemannZeta (1 - s) * a (1 - s) := by
  dsimp only
  have hEuler : ∏ p ∈ P, (1 - (p : ℂ) ^ (-s)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro p hp
    have hprime := hP p hp
    have hnorm : ‖(p : ℂ) ^ (-s)‖ < 1 := by
      rw [Complex.norm_natCast_cpow_of_pos hprime.pos, Complex.neg_re]
      exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hprime.one_lt) (neg_lt_zero.mpr hs)
    intro h
    have heq : (p : ℂ) ^ (-s) = 1 := (sub_eq_zero.mp h).symm
    rw [heq, norm_one] at hnorm
    exact (lt_irrefl _ hnorm)
  have hs0 : s ≠ 0 := by
    intro h
    simp [h] at hs
  have hs₁ : 0 < (1 - s).re := by simpa using sub_pos.mpr hs'
  have hs₁0 : 1 - s ≠ 0 := by
    intro h
    simp [h] at hs₁
  rw [riemannZeta_def_of_ne_zero hs0, riemannZeta_def_of_ne_zero hs₁0,
    completedRiemannZeta_one_sub]
  field_simp [hEuler, Complex.Gammaℝ_ne_zero_of_re_pos hs,
    Complex.Gammaℝ_ne_zero_of_re_pos hs₁]

/-- For the comparison in §12.3, p. 514, and (12.4.1.8)–(12.4.1.10), pp. 516–517.
For an intertwining of the Fourier and convolution actions, only the two cutoff
commutators remain in the transport of the composed semilocal action. -/
private theorem sLocalCutoff_transport_sub_eq_mask_commutators
    {L G : Type*} [AddCommGroup L] [Module ℂ L] [AddCommGroup G] [Module ℂ G]
    (J : L →ₗ[ℂ] G) (fourier testAction spatial frequency : L →ₗ[ℂ] L)
    (reflect testAction' spatial' frequency' : G →ₗ[ℂ] G)
    (hFourier : J.comp fourier = reflect.comp J)
    (hAction : J.comp testAction = testAction'.comp J) :
    J.comp (spatial.comp (testAction.comp (fourier.comp (frequency.comp fourier)))) -
        (spatial'.comp (testAction'.comp (reflect.comp (frequency'.comp reflect)))).comp J =
      (J.comp spatial - spatial'.comp J).comp
        (testAction.comp (fourier.comp (frequency.comp fourier))) +
      (spatial'.comp (testAction'.comp reflect)).comp
        ((J.comp frequency - frequency'.comp J).comp fourier) := by
  ext x
  have hF (y : L) : J (fourier y) = reflect (J y) := LinearMap.congr_fun hFourier y
  have hC (y : L) : J (testAction y) = testAction' (J y) := LinearMap.congr_fun hAction y
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, map_sub]
  rw [hC, hF, hF x]
  abel


/-- For the comparison in §12.3, p. 514, the two Fourier transforms in the cutoff
composition can be transported through theta insertion at the good omitted places.
The spatial and frequency maps are inputs, and their commutators are retained. -/
theorem sLocalThetaToGlobal_cutoff_defect_eq_mask_commutators
    {S : Finset (HeightOneSpectrum (𝓞 F))}
    (hgood : ∀ v : HeightOneSpectrum (𝓞 F),
      v.asIdeal ∣ differentIdeal ℤ (𝓞 F) → v ∈ S)
    (localAction localSpatial localFrequency : SLocalAdelicThetaSpace F S →ₗ[ℂ]
      SLocalAdelicThetaSpace F S)
    (globalAction globalSpatial globalFrequency : GlobalAdelicThetaSpace F →ₗ[ℂ]
      GlobalAdelicThetaSpace F)
    (hAction : (sLocalThetaToGlobal F S).comp localAction =
      globalAction.comp (sLocalThetaToGlobal F S)) :
    let J := sLocalThetaToGlobal F S
    let localFourier := (existsUnique_sLocalThetaFourier (F := F) (S := S)).exists.choose
      |>.toLinearEquiv.toLinearMap
    let globalFourier := (existsUnique_globalThetaFourier (F := F)).exists.choose
      |>.toLinearEquiv.toLinearMap
    J.comp (localSpatial.comp (localAction.comp (localFourier.comp
        (localFrequency.comp localFourier)))) -
        (globalSpatial.comp (globalAction.comp (globalFourier.comp
          (globalFrequency.comp globalFourier)))).comp J =
      (J.comp localSpatial - globalSpatial.comp J).comp
        (localAction.comp (localFourier.comp (localFrequency.comp localFourier))) +
      (globalSpatial.comp (globalAction.comp globalFourier)).comp
        ((J.comp localFrequency - globalFrequency.comp J).comp localFourier) := by
  intro J localFourier globalFourier
  apply sLocalCutoff_transport_sub_eq_mask_commutators _ _ _ _ _ _ _ _ _ _ hAction
  apply LinearMap.ext
  intro x
  exact (sLocalThetaFourier_toGlobal hgood x).symm

end SemilocalCutoffTransport

section SeparatedCutoffConvergence

open Filter
open scoped Topology

private theorem separatedCutoff_trace_left_tendsto {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : ℕ → H →L[ℂ] H) (B : H →L[ℂ] H) (T : nuclearEndomorphisms H)
    (hA : ∀ x, Tendsto (fun n ↦ A n x) atTop (𝓝 (B x))) :
    Tendsto (fun n ↦ hilbertTrace ⟨_, mul_mem_nuclearEndomorphisms_left (A n) T⟩) atTop
      (𝓝 (hilbertTrace ⟨_, mul_mem_nuclearEndomorphisms_left B T⟩)) := by
  let L (S : H →L[ℂ] H) : nuclearEndomorphisms H :=
    ⟨S * T.val, mul_mem_nuclearEndomorphisms_left S T⟩
  let S : schattenClass H H 1 le_rfl :=
    ⟨T.val, (mem_traceClassOperators_iff_isNuclearOperator T.val).mpr T.property⟩
  obtain ⟨hseq, hlim, hnorm⟩ := tendsto_schattenNorm_comp_left S A B hA
  have htraceNorm : Tendsto (fun n ↦ traceNorm (L (A n) - L B)) atTop (𝓝 0) := by
    apply hnorm.congr
    intro n
    exact schattenNorm_one_eq_traceNorm (L (A n) - L B)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) htraceNorm
  obtain ⟨tr, htr⟩ := hilbertTrace_linear (H := H)
  change ‖hilbertTrace (L (A n)) - hilbertTrace (L B)‖ ≤ _
  rw [← htr _, ← htr _, ← map_sub, htr]
  exact norm_hilbertTrace_le _

/-- Paper: (12.4.1.8)–(12.4.1.10), pp. 516–517, and (12.5.1.4), p. 520.
The single-width projected trace converges along any simultaneous exhaustion
by separated cutoffs. The strong limits only concern the two multipliers. -/
theorem separatedCutoff_trace_projectedConvolution_tendsto {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (P C : H →L[ℂ] H) (M B : ℕ → H →L[ℂ] H)
    (hP : P * P = P) (hPCP : P * (C * P) = P * C) (hCP : IsNuclearOperator (C * P))
    (hMC : ∀ n, IsNuclearOperator (M n * C - C * M n))
    (hBC : ∀ n, IsNuclearOperator (B n * C - C * B n))
    (hseparated : ∀ n, (M n * C - C * M n) * B n = M n * C - C * M n)
    (hM : ∀ x, Tendsto (fun n ↦ M n x) atTop (𝓝 x))
    (hB : ∀ x, Tendsto (fun n ↦ B n x) atTop (𝓝 x))
    (hMnorm : ∀ n, ‖M n‖ ≤ 1) :
    ∃ hT : ∀ n, IsNuclearOperator (M n * C * B n * P),
      Tendsto (fun n ↦ hilbertTrace ⟨_, hT n⟩) atTop (𝓝 (hilbertTrace ⟨_, hCP⟩)) := by
  let CP : nuclearEndomorphisms H := ⟨C * P, hCP⟩
  have hPC : IsNuclearOperator (P * C) :=
    hPCP ▸ mul_mem_nuclearEndomorphisms_left P CP
  let PC : nuclearEndomorphisms H := ⟨P * C, hPC⟩
  choose hPC' hT heq using fun n ↦
    separatedCutoff_trace_projectedConvolution P C (M n) (B n) hP hPCP hCP
      (hMC n) (hBC n) (hseparated n)
  refine ⟨hT, ?_⟩
  have hOut := separatedCutoff_trace_left_tendsto M 1 CP hM
  have hIn : ∀ x, Tendsto (fun n ↦ (M n * (1 - B n)) x) atTop (𝓝 ((0 : H →L[ℂ] H) x)) := by
    intro x
    simp only [zero_apply]
    have hg : Tendsto (fun n ↦ (1 - B n) x) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := x)).sub (hB x)
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (tendsto_zero_iff_norm_tendsto_zero.mp hg)
    change ‖M n ((1 - B n) x)‖ ≤ ‖(1 - B n) x‖
    exact ((M n).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (hMnorm n))
  have hErr := separatedCutoff_trace_left_tendsto (fun n ↦ M n * (1 - B n)) 0 PC hIn
  have hone : (⟨_, mul_mem_nuclearEndomorphisms_left (1 : H →L[ℂ] H) CP⟩ :
      nuclearEndomorphisms H) = CP := Subtype.ext (one_mul _)
  rw [hone] at hOut
  have hzero : (⟨_, mul_mem_nuclearEndomorphisms_left (0 : H →L[ℂ] H) PC⟩ :
      nuclearEndomorphisms H) = 0 := Subtype.ext (zero_mul _)
  obtain ⟨tr, htr⟩ := hilbertTrace_linear (H := H)
  rw [hzero, ← htr 0, map_zero] at hErr
  simpa only [heq, sub_zero] using hOut.sub hErr

local notation "StripSpace(" α ", " s ")" =>
  CompactIntervalSobolev μ𝔽 (logIdeleClassNorm F) (-α) α s

/-- Paper: (12.5.1.4), p. 520. On the actual weighted strip space, the separated
two-cutoff traces of convolution after spectral projection tend to its uncut trace.
The commutator and separation assumptions concern the cutoff operators. -/
theorem separatedCutoff_stripTestAction_trace_tendsto (a : ℝ) {α s : ℝ}
    (hα : 0 ≤ α) (hs : 0 ≤ s) (φ : BruhatCompactSupport C𝔽)
    (M B : ℕ → StripSpace(α, s) →L[ℂ] StripSpace(α, s)) :
    let C : StripSpace(α, s) →L[ℂ] StripSpace(α, s) :=
      hardySobolevTestAction μ𝔽 m𝔽 (-α) α s ((neg_nonpos.mpr hα).trans hα) hs φ
    let P := spectralProjection (F := F) a hα hs
    (∀ n, IsNuclearOperator (M n * C - C * M n)) →
    (∀ n, IsNuclearOperator (B n * C - C * B n)) →
    (∀ n, (M n * C - C * M n) * B n = M n * C - C * M n) →
    (∀ x, Tendsto (fun n ↦ M n x) atTop (𝓝 x)) →
    (∀ x, Tendsto (fun n ↦ B n x) atTop (𝓝 x)) →
    (∀ n, ‖M n‖ ≤ 1) →
    ∃ (hCP : IsNuclearOperator (C * P)) (hT : ∀ n, IsNuclearOperator (M n * C * B n * P)),
      Tendsto (fun n ↦ hilbertTrace ⟨_, hT n⟩) atTop (𝓝 (hilbertTrace ⟨_, hCP⟩)) := by
  intro C P hMC hBC hseparated hM hB hMnorm
  have hP : P * P = P := by
    dsimp only [P, spectralProjection]
    exact Submodule.isIdempotentElem_starProjection _
  have hPCP : P * (C * P) = P * C :=
    spectralProjection_convolution_spectralProjection (F := F) a hα hs φ
  have hCP : IsNuclearOperator (C * P) :=
    (kernelLocalization_nuclear_iff hα hs _).mp
      (stripTestAction_spectralProjection_has_projectiveKernel a hα hs φ)
  exact ⟨hCP, separatedCutoff_trace_projectedConvolution_tendsto P C M B hP hPCP hCP
    hMC hBC hseparated hM hB hMnorm⟩

end SeparatedCutoffConvergence

section ObservedSourceTransport

/-- Keep the same spatial aperture in the transported and spectral traces in the comparison
of §12.3, p. 514, and (12.5.1.4), p. 520. Here T(1 − P) is the source-gated transport
on the theta space, V its bare source-plateau part, and G the convolution restored
away from the source wall. The omitted transport reduces to its separated error and
the spatial commutator with the outside filter D. -/
theorem observedSourceCutoff_trace_defect {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (P T V G M D : H →L[ℂ] H)
    (hPD : P * D = P * D * P) (hPT : P * T * (1 - P) = 0) (hDG : D * G = G * D)
    (obs bare dp gp : nuclearEndomorphisms H)
    (hobs : obs.val = M * T * (1 - P)) (hbare : bare.val = M * V * D)
    (hdp : dp.val = D * P) (hgp : gp.val = G * P) :
    ∃ wall : nuclearEndomorphisms H,
      wall.val = M * (T - V) * D * (1 - P) ∧
      hilbertTrace ⟨_, mul_mem_nuclearEndomorphisms_left D obs⟩ +
          hilbertTrace ⟨_, mul_mem_nuclearEndomorphisms_left (M * G) dp⟩ =
        hilbertTrace bare + hilbertTrace wall +
          hilbertTrace ⟨_, mul_mem_nuclearEndomorphisms_left (M * (G - V)) dp⟩ -
          hilbertTrace ⟨_, mul_mem_nuclearEndomorphisms_left
            ((1 - M) * (T - G) * (1 - P)) dp⟩ -
          hilbertTrace ⟨_, mul_mem_nuclearEndomorphisms_left ((1 - M) * D - D * (1 - M)) gp⟩ := by
  let left (A : H →L[ℂ] H) (X : nuclearEndomorphisms H) : nuclearEndomorphisms H :=
    ⟨A * X.val, mul_mem_nuclearEndomorphisms_left A X⟩
  let right (X : nuclearEndomorphisms H) (A : H →L[ℂ] H) : nuclearEndomorphisms H :=
    ⟨X.val * A, mul_mem_nuclearEndomorphisms_right A X⟩
  have hcycle (A : H →L[ℂ] H) (X : nuclearEndomorphisms H) :
      hilbertTrace (left A X) = hilbertTrace (right X A) :=
    spectralRestriction_cyclic A X
  let Q : H →L[ℂ] H := 1 - P
  let L : H →L[ℂ] H := 1 - M
  have hsplit (X : nuclearEndomorphisms H) : X = right X Q + right X P := Subtype.ext (by
    change X.val = X.val * (1 - P) + X.val * P
    noncomm_ring)
  have hPDQ : P * D * Q = 0 := by
    change P * D * (1 - P) = 0
    rw [mul_sub, mul_one, ← hPD, sub_self]
  have hQDQ : Q * D * Q = D * Q := by
    change (1 - P) * D * Q = D * Q
    rw [sub_mul, one_mul, sub_mul, hPDQ, sub_zero]
  let wall := right (right obs D) Q - right bare Q
  have hwall : wall.val = M * (T - V) * D * Q := by
    change obs.val * D * Q - bare.val * Q = _
    rw [hobs, hbare]
    change M * T * Q * D * Q - M * V * D * Q = _
    calc
      _ = M * T * (Q * D * Q) - M * V * D * Q := by noncomm_ring
      _ = _ := by rw [hQDQ]; noncomm_ring
  refine ⟨wall, hwall, ?_⟩
  change hilbertTrace (left D obs) + hilbertTrace (left (M * G) dp) =
    hilbertTrace bare + hilbertTrace wall + hilbertTrace (left (M * (G - V)) dp) -
      hilbertTrace (left (L * (T - G) * Q) dp) -
      hilbertTrace (left (L * D - D * L) gp)
  obtain ⟨tr, htr⟩ := hilbertTrace_linear (H := H)
  have hObsP : right (right obs D) P = left (M * T * Q) dp := Subtype.ext (by
    change obs.val * D * P = (M * T * Q) * dp.val
    rw [hobs, hdp]
    change M * T * Q * D * P = M * T * Q * (D * P)
    noncomm_ring)
  have hBareP : right bare P = left (M * V) dp := Subtype.ext (by
    change bare.val * P = (M * V) * dp.val
    rw [hbare, hdp]
    noncomm_ring)
  have hBareQ : hilbertTrace (right bare Q) =
      hilbertTrace bare - hilbertTrace (left (M * V) dp) := by
    have hsum : hilbertTrace bare =
        hilbertTrace (right bare Q) + hilbertTrace (right bare P) := by
      rw [← htr _, ← htr _, ← htr _, ← map_add, ← hsplit bare]
    rw [hBareP] at hsum
    linear_combination - hsum
  have hObsSplit : hilbertTrace (left D obs) =
      hilbertTrace wall + hilbertTrace (right bare Q) +
        hilbertTrace (left (M * T * Q) dp) := by
    have hc : hilbertTrace (left D obs) = hilbertTrace (right obs D) :=
      hcycle D obs
    rw [hc, hsplit (right obs D), hObsP]
    simp only [← htr, wall, map_add, map_sub]
    ring
  let all := left (T * Q) dp
  have hright : right dp (T * Q) = 0 := Subtype.ext (by
    change dp.val * (T * Q) = 0
    rw [hdp, mul_assoc, ← mul_assoc P]
    change D * (P * T * (1 - P)) = 0
    rw [hPT, mul_zero])
  have hall : hilbertTrace all = 0 := by
    change hilbertTrace (left (T * Q) dp) = 0
    rw [hcycle (T * Q) dp, hright, ← htr 0, map_zero]
  have hOmitted : left (M * T * Q) dp =
      all - left (L * (T - G) * Q) dp - left (L * G * Q) dp := Subtype.ext (by
    change M * T * Q * dp.val =
      T * Q * dp.val - (L * (T - G) * Q) * dp.val - (L * G * Q) * dp.val
    dsimp only [L]
    noncomm_ring)
  have hMDiff : left (M * G) dp - left (M * V) dp = left (M * (G - V)) dp := Subtype.ext (by
    change (M * G) * dp.val - (M * V) * dp.val = M * (G - V) * dp.val
    noncomm_ring)
  have hComm : left (L * G * Q) dp =
      left (L * D) gp - right (left L gp) D := Subtype.ext (by
    change (L * G * Q) * dp.val = (L * D) * gp.val - (L * gp.val) * D
    rw [hdp, hgp]
    calc
      _ = L * (G * D) * P - L * G * (P * D * P) := by
        dsimp only [Q]
        noncomm_ring
      _ = _ := by rw [← hPD, ← hDG]; noncomm_ring)
  have hCommDiff : left (L * D) gp - left D (left L gp) =
      left (L * D - D * L) gp := Subtype.ext (by
    change (L * D) * gp.val - D * (L * gp.val) = (L * D - D * L) * gp.val
    noncomm_ring)
  have hCommTr : hilbertTrace (left (L * G * Q) dp) =
      hilbertTrace (left (L * D - D * L) gp) := by
    calc
      _ = hilbertTrace (left (L * D) gp) - hilbertTrace (right (left L gp) D) := by
        rw [hComm]
        simp only [← htr, map_sub]
      _ = hilbertTrace (left (L * D) gp - left D (left L gp)) := by
        rw [← hcycle D (left L gp)]
        simp only [← htr, map_sub]
      _ = _ := congrArg hilbertTrace hCommDiff
  have hm : hilbertTrace (left (M * G) dp) - hilbertTrace (left (M * V) dp) =
      hilbertTrace (left (M * (G - V)) dp) := by
    rw [← htr _, ← htr _, ← map_sub, htr, hMDiff]
  rw [hObsSplit, hBareQ, hOmitted]
  simp only [← htr, map_sub] at hm hall hCommTr ⊢
  linear_combination hm + hall - hCommTr

end ObservedSourceTransport

end RiemannMasullo.Isolated
