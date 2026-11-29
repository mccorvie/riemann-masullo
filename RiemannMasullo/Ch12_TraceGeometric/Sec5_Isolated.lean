module

import Mathlib.Geometry.Manifold.PartitionOfUnity
public import RiemannMasullo.Ch12_TraceGeometric.Sec5_ArithmeticDiagonal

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

/-! ## Comparing inherited local geometric diagonals -/

section InheritedWidth

open Function IsDedekindDomain

variable {S : Finset (HeightOneSpectrum (𝓞 F))}

attribute [local instance] instSIdeleQuotientMeasurableSpaceSec1 instSIdeleQuotientBorelSpaceSec1
  instSIdeleQuotientT2Sec1 instSIdeleQuotientLocallyCompactSec1 instSIdeleQuotientSecondCountableSec1
  instSIdeleQuotientHaarMeasureSec1 instFiniteCompletionUnitsLocallyCompactSec4b
  instSpectralQuotientPolynormableSec3

local notation "Jₛ" => SIdeleQuotient F S
local notation "μJ" => sLocalQuotientTamagawaMeasure F S
local notation "volumeG" => ((normOneIdeleClassTamagawaMeasure F univ).toReal : ℂ)
local notation "volumeJ" => ((sLocalNormOneQuotientMeasure F S univ).toReal : ℂ)
local notation "hThree" => (le_rfl : (3 : ℝ) ≤ 3)
local notation "r₁" => (show (0 : ℝ) < 1 / 2 from by norm_num)
local notation "hStrip(" hβ ")" => (neg_nonpos.mpr hβ |>.trans hβ)
local notation "Q(" hβ ")" => spectralSobolevQuotient F (1 / 2) (hStrip(hβ)) hs₀(hThree)
local notation "tensorFor(" hβ "," φ ")" =>
  stripTestAction_spectralProjection_has_projectiveKernel (F := F) (1 / 2) hβ hs₀(hThree) φ
local notation "T(" φ "," hβ ")" =>
  (⟨spectralConvolution (F := F) (1 / 2) (hStrip(hβ)) hs₀(hThree) φ,
    spectralStripConvolution_nuclear_of_projectiveKernel hβ hs₁(hThree) φ (tensorFor(hβ,φ))⟩ :
    nuclearEndomorphisms (Q(hβ)))
local notation "globalGeomDiagonal(" U "," hβ "," φ ")" =>
  (fun x : C𝔽 ↦ dSequenceKernelSmoothening μ𝔽 U
    (globalStripGeometricKernel (F := F) (1 / 2) hβ hs₁(hThree) φ (tensorFor(hβ,φ))) (x, x))

/-- The norm-one-volume-normalized actual inherited local geometric diagonal of a fixed
arithmetic stage. The local kernel is the one produced by exact Haar descent. -/
def inheritedLocalStripGeometricScalar
    (D : ArithmeticSynchronizedStage F S) {β : ℝ} (hβ : 0 < β)
    (φ : BruhatCompactSupport C𝔽) (hφ : φ.val 1 = 0)
    (φJ : Jₛ → ℂ) (hcont : Continuous φJ) (hcompact : HasCompactSupport φJ)
    (hdesc : φ.val = φJ ∘ D.quotient) : ℂ :=
  let h := D.globalStripKernel_diagonal_descent r₁ hβ.le hs₁(hThree) φ hφ φJ hcont hcompact hdesc
    (tensorFor(hβ.le,φ))
  let k := h.choose
  volumeJ⁻¹ * ∫ y, dSequenceKernelSmoothening μJ D.localWindow
    (fun p ↦ φJ (p.1 * p.2⁻¹) -
      ((intervalSobolevDensity (-β) β 3 (logSIdeleQuotientNorm F S p.2) : ℝ) : ℂ) * k p)
    (y, y) ∂μJ

/-- The actual inherited local diagonal has the same normalized scalar as the global one. -/
private theorem inheritedLocalStripGeometricScalar_eq_normalized_global
    (D : ArithmeticSynchronizedStage F S) {β : ℝ} (hβ : 0 < β)
    (φ : BruhatCompactSupport C𝔽) (hφ : φ.val 1 = 0)
    (φJ : Jₛ → ℂ) (hcont : Continuous φJ) (hcompact : HasCompactSupport φJ)
    (hdesc : φ.val = φJ ∘ D.quotient) :
    inheritedLocalStripGeometricScalar D hβ φ hφ φJ hcont hcompact hdesc =
      volumeG⁻¹ * (∫ x, globalGeomDiagonal(D.globalWindow,hβ.le,φ) x ∂μ𝔽) := by
  let hK := tensorFor(hβ.le,φ)
  have h := (D.globalStripKernel_diagonal_descent r₁ hβ.le hs₁(hThree) φ hφ φJ hcont hcompact hdesc hK).choose_spec
  dsimp only at h
  obtain ⟨_, _, _, _, _, _, _, _, hNorm⟩ := h
  unfold inheritedLocalStripGeometricScalar
  exact hNorm.symm

/-- The projective global diagonal has the negative strip trace, using the common
zero sum and a nuclear witness supplied by the projective kernel. -/
private theorem projectiveStripDiagonal_eq_neg_trace
    (φ : BruhatCompactSupport C𝔽) (hφ : ∀ g : C₁, φ.val g = 0)
    {β : ℝ} (hβ : 0 < β) (U : ℕ → Set C𝔽) (hU : IsDPrimeSequence μ𝔽 U)
    (hBorel : ∀ n, MeasurableSet (U n)) :
    (∫ x, globalGeomDiagonal(U,hβ.le,φ) x ∂μ𝔽) = -hilbertTrace (T(φ,hβ.le)) := by
  obtain ⟨χ, hχ⟩ := exists_spectralBasepointChoice F
  have hDiag := (hasSum_stripZeros_neg_integral_smoothenedDiagonal φ hφ χ hχ hβ
    (le_rfl : (3 : ℝ) ≤ 3) (tensorFor(hβ.le,φ)) U hU hBorel).2.2
  have hTrace := (spectralStripConvolution_trace (F := F) (1 / 2) χ hχ hβ.le hs₁(hThree) φ
    (T(φ,hβ.le)) rfl).2
  exact neg_eq_iff_eq_neg.mp (hDiag.unique hTrace)

/-- The inherited local scalar is the normalized negative order-three strip trace. -/
theorem inheritedLocalStripGeometricScalar_eq_neg_trace
    (D : ArithmeticSynchronizedStage F S) {β : ℝ} (hβ : 0 < β)
    (φ : BruhatCompactSupport C𝔽) (hφ : ∀ g : C₁, φ.val g = 0)
    (φJ : Jₛ → ℂ) (hcont : Continuous φJ) (hcompact : HasCompactSupport φJ)
    (hdesc : φ.val = φJ ∘ D.quotient) :
    inheritedLocalStripGeometricScalar D hβ φ (hφ 1) φJ hcont hcompact hdesc =
      volumeG⁻¹ * (-hilbertTrace (T(φ,hβ.le))) := by
  rw [inheritedLocalStripGeometricScalar_eq_normalized_global]
  exact congrArg (fun z : ℂ ↦ volumeG⁻¹ * z)
    (projectiveStripDiagonal_eq_neg_trace φ hφ hβ D.globalWindow D.global_dPrime
      (fun n ↦ (D.isOpen_window n).1.measurableSet))

/-- Paper: Theorem 12.5.1.1, p. 520. Compare the inherited local geometric diagonals
at a narrow strip and at half-width one half, using the same arithmetic stage at both widths.
Reconstruction: The common-stage equality supplies the signed comparison in §12.3.
The inherited local geometric diagonals use Sobolev order three. -/
def InheritedLocalWidthComparison (F : Type*) [Field F] [NumberField F] : Prop :=
  ∀ (φ : BruhatCompactSupport (IdeleClassGroup (𝓞 F) F))
    (hφ : ∀ g : (ideleClassNorm F).ker, φ.val g = 0) {β : ℝ} (hβ : 0 < β),
    β < 1 / 2 →
    ∃ (S : Finset (HeightOneSpectrum (𝓞 F))) (D : ArithmeticSynchronizedStage F S)
      (φJ : SIdeleQuotient F S → ℂ) (hcont : Continuous φJ) (hcompact : HasCompactSupport φJ)
      (hdesc : φ.val = φJ ∘ D.quotient),
      inheritedLocalStripGeometricScalar D hβ φ (hφ 1) φJ hcont hcompact hdesc =
        inheritedLocalStripGeometricScalar D r₁ φ (hφ 1) φJ hcont hcompact hdesc

private theorem globalNormOneVolume_ne_zero : (volumeG : ℂ) ≠ 0 := by
  have hvol := normOneIdeleClassTamagawaMeasure_volume (F := F)
  have hpos : normOneIdeleClassTamagawaMeasure F univ ≠ 0 := by
    rw [hvol, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    have := NumberField.Units.regulator_pos F
    have := NumberField.classNumber_pos F
    have := NumberField.Units.torsionOrder_pos F
    have : 0 < Real.sqrt (Int.natAbs (NumberField.discr F) : ℝ) :=
      Real.sqrt_pos.mpr (by exact_mod_cast Int.natAbs_pos.mpr (NumberField.discr_ne_zero F))
    positivity
  have hfin : normOneIdeleClassTamagawaMeasure F univ ≠ ⊤ := by
    rw [hvol]
    exact ENNReal.ofReal_ne_top
  exact Complex.ofReal_ne_zero.mpr (ENNReal.toReal_ne_zero.mpr ⟨hpos, hfin⟩)

local notation "ord(" χ "," z ")" =>
  MeromorphicOn.divisor (continuedCompletedHeckeL (F := F) χ) univ z
local notation "extZeros(" τ "," α ")" =>
  {z : {χ : PontryaginDual C𝔽 // ∀ t : ℝ≥0ˣ, χ (τ t) = 1} × ℂ //
    0 < ord(z.1.val,z.2) ∧ α ≤ |z.2.re - 1 / 2|}
local notation "hm𝔽" =>
  (show IsModulation (G := C𝔽) m𝔽 from ⟨isProperMap_ideleClassNorm F, ideleClassNorm_ne_one (F := F)⟩)
local notation "zeroContribution(" φ "," z ")" =>
  (((ord((z).val.1.val,(z).val.2) : ℤ) : ℂ) * modulatedFourierMellin m𝔽 univ hm𝔽 μ𝔽
    (φ : BruhatCompactSupport C𝔽).val (ideleClassNormTwist (z).val.1.val ((z).val.2 - 1 / 2)))

/-- Paper: Theorem 12.5.1.1, p. 520. The common-stage width comparison implies the
exterior-zero cancellation.
Reconstruction: Transport the inherited local diagonals to the global traces, use the
wide trace identity at half-width one half, and choose a narrower strip with zero-free edges. -/
theorem traceFormula_exteriorZeros_of_inheritedLocalWidthComparison
    (hWidth : InheritedLocalWidthComparison F)
    (τ : ℝ≥0ˣ →ₜ* C𝔽) (hτ : RightInverse τ (ideleClassNorm F))
    (φ : BruhatCompactSupport C𝔽) (_hφ : ∀ g : C₁, φ.val g = 0) {α : ℝ} (hα : 0 < α) :
    HasSum (fun z : extZeros(τ,α) ↦ zeroContribution(φ,z)) 0 := by
  refine traceFormula_exteriorZeros_of_stripTrace τ hτ ?_ ?_ φ hα
  · intro β hβ ψ _
    exact tensorFor(hβ.le,ψ)
  · intro ψ hψ β hβ a b ha hb t ht
    by_cases hWide : 1 / 2 ≤ β
    · exact spectralStripTrace_eq_localTerms_of_half_le ψ hWide hs₁(hThree) a b ha hb t ht
    obtain ⟨S, D, ψJ, hc, hs, hd, hEq⟩ := hWidth ψ hψ hβ (lt_of_not_ge hWide)
    have hn := inheritedLocalStripGeometricScalar_eq_neg_trace D hβ ψ hψ ψJ hc hs hd
    have hw := inheritedLocalStripGeometricScalar_eq_neg_trace D r₁ ψ hψ ψJ hc hs hd
    have htEq : hilbertTrace (T(ψ,hβ.le)) = hilbertTrace (T(ψ,(r₁).le)) :=
      neg_injective (mul_left_cancel₀ (inv_ne_zero (globalNormOneVolume_ne_zero (F := F)))
        (hn.symm.trans (hEq.trans hw)))
    have htSelf : t = T(ψ,hβ.le) := Subtype.ext ht
    rw [htSelf, htEq]
    exact spectralStripTrace_eq_localTerms_of_half_le ψ (le_rfl : (1 / 2 : ℝ) ≤ 1 / 2) hs₁(hThree)
      a b ha hb (T(ψ,(r₁).le)) rfl

/-- Paper: Theorem 12.5.1.1, p. 520. The inherited local width comparison is equivalent
to the exterior-zero cancellation for all admissible tests and positive widths.
Reconstruction: The cancellation gives the narrow trace identity. A common arithmetic
stage then identifies the two inherited local scalars. -/
theorem inheritedLocalWidthComparison_iff_exteriorZeros
    (τ : ℝ≥0ˣ →ₜ* C𝔽) (hτ : RightInverse τ (ideleClassNorm F)) :
    InheritedLocalWidthComparison F ↔
      ∀ (φ : BruhatCompactSupport C𝔽), (∀ g : C₁, φ.val g = 0) →
        ∀ {α : ℝ}, 0 < α → HasSum (fun z : extZeros(τ,α) ↦ zeroContribution(φ,z)) 0 := by
  constructor
  · intro hWidth φ hφ α hα
    exact traceFormula_exteriorZeros_of_inheritedLocalWidthComparison hWidth τ hτ φ hφ hα
  · intro hCancel φ hφ β hβ _
    have hRef : (1 / 2 : ℝ) ≤ 1 / 2 := le_rfl
    obtain ⟨a, b, ha, hb, _, _⟩ := traceFormula_of_half_le τ hτ φ hRef
    have hNarrow := spectralStripTrace_eq_localTerms_of_exteriorZeros τ hτ hβ hs₁(hThree)
      (fun ψ hψ ↦ hCancel ψ hψ hβ) φ a b ha hb (T(φ,hβ.le)) rfl
    have hWide := spectralStripTrace_eq_localTerms_of_half_le φ hRef hs₁(hThree)
      a b ha hb (T(φ,(r₁).le)) rfl
    obtain ⟨S, D, φJ, hc, hs, hd⟩ := (eventually_arithmeticSynchronizedStage_testDescent φ).exists
    have hNarrowScalar := inheritedLocalStripGeometricScalar_eq_neg_trace D hβ φ hφ φJ hc hs hd
    have hWideScalar := inheritedLocalStripGeometricScalar_eq_neg_trace D r₁ φ hφ φJ hc hs hd
    have hTrace := congrArg (fun z : ℂ ↦ volumeG⁻¹ * (-z)) (hNarrow.trans hWide.symm)
    exact ⟨S, D, φJ, hc, hs, hd, hNarrowScalar.trans (hTrace.trans hWideScalar.symm)⟩

end InheritedWidth

/-! ## The bare convolution at finite smoothening scale -/

section FiniteDiagonalSmoothening

open Filter Topology
open scoped Pointwise

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [T2Space G] [LocallyCompactSpace G]
    [SecondCountableTopology G] (μ : Measure G) [μ.IsHaarMeasure]

/-- Paper: Definition 12.1.1.1, pp. 498–499, and (12.5.1.4), p. 520.
Reconstruction: At each finite product smoothening scale the bare convolution contributes
one scalar on the entire diagonal. The moving cutoff integrates this scalar over its
observation region before the smoothening limit. -/
theorem dSequenceAverage_convolution_diagonal
    (U : Set G) (φ : G → ℂ) (x : G) :
    dSequenceAverage (μ.prod μ) (U ×ˢ U) (fun p : G × G ↦ φ (p.1 * p.2⁻¹)) (x, x) =
      dSequenceAverage (μ.prod μ) (U ×ˢ U) (fun p : G × G ↦ φ (p.1 * p.2⁻¹)) (1, 1) := by
  change (⨍ y in (x, x) • (U ×ˢ U), φ (y.1 * y.2⁻¹) ∂(μ.prod μ)) =
    (⨍ y in (1 : G × G) • (U ×ˢ U), φ (y.1 * y.2⁻¹) ∂(μ.prod μ))
  rw [one_smul, setAverage_eq, setAverage_eq, measureReal_def, measureReal_def, measure_smul]
  let e := MeasurableEquiv.mulLeft (x, x)
  have he : MeasurePreserving e (μ.prod μ) (μ.prod μ) :=
    measurePreserving_mul_left (μ.prod μ) (x, x)
  change _ • (∫ y in e '' (U ×ˢ U), φ (y.1 * y.2⁻¹) ∂(μ.prod μ)) = _
  rw [he.setIntegral_image_emb e.measurableEmbedding]
  congr 2
  ext y
  change φ ((x * y.1) * (x * y.2)⁻¹) = φ (y.1 * y.2⁻¹)
  congr 1
  rw [mul_inv_rev]
  calc
    _ = (x * x⁻¹) * (y.1 * y.2⁻¹) := by ac_rfl
    _ = _ := by rw [mul_inv_cancel, one_mul]

/-- Paper: (12.5.1.4), p. 520.
Reconstruction: For a test vanishing in a neighborhood of the identity, the finite
bare convolution scalar eventually vanishes on the entire diagonal. -/
theorem eventually_dSequenceAverage_convolution_diagonal_eq_zero
    {U : ℕ → Set G} (hU : IsDPrimeSequence μ U) (hBorel : ∀ n, MeasurableSet (U n))
    {φ : G → ℂ} (hφ : ∀ᶠ u in 𝓝 (1 : G), φ u = 0) :
    ∀ᶠ n in atTop, ∀ x : G,
      dSequenceAverage (μ.prod μ) (U n ×ˢ U n) (fun p : G × G ↦ φ (p.1 * p.2⁻¹)) (x, x) = 0 := by
  have hV : {p : G × G | φ (p.1 * p.2⁻¹) = 0} ∈ 𝓝 ((1, 1) : G × G) := by
    exact ((continuous_fst.mul continuous_snd.inv).continuousAt.tendsto :
      Tendsto (fun p : G × G ↦ p.1 * p.2⁻¹) (𝓝 (1, 1)) (𝓝 ((1 : G) * 1⁻¹))).eventually
        (by simpa using hφ)
  obtain ⟨V₁, hV₁, V₂, hV₂, hV⟩ := mem_nhds_prod_iff.mp hV
  obtain ⟨N, hN⟩ := hU.2 (V₁ ∩ V₂) (inter_mem hV₁ hV₂)
  filter_upwards [eventually_ge_atTop N] with n hn x
  rw [dSequenceAverage_convolution_diagonal μ]
  change (⨍ y in (1 : G × G) • (U n ×ˢ U n), φ (y.1 * y.2⁻¹) ∂(μ.prod μ)) = 0
  rw [one_smul, setAverage_eq]
  have hInt : (∫ y in U n ×ˢ U n, φ (y.1 * y.2⁻¹) ∂(μ.prod μ)) = 0 := by
    calc
      _ = ∫ y in U n ×ˢ U n, (0 : ℂ) ∂(μ.prod μ) := by
        apply setIntegral_congr_fun ((hBorel n).prod (hBorel n))
        intro p hp
        have hsub := hU.1.2.1 hn
        exact hV ⟨(hN (hsub hp.1)).1, (hN (hsub hp.2)).2⟩
      _ = 0 := by simp
  rw [hInt, smul_zero]

/-- Paper: Definition 10.4.3.7(2), pp. 473–474, and (12.5.1.4), p. 520.
Reconstruction: At finite smoothening scale the averaged geometric diagonal is the
fixed bare scalar minus the averaged spectral diagonal. Subtracting the scalar
makes the formula exact before spatial exhaustion. -/
theorem dSequenceAverage_geometric_diagonal
    (U : Set G) (φ : G → ℂ) (κ : G × G → ℂ) (x : G)
    (hφ : IntegrableOn (fun p : G × G ↦ φ (p.1 * p.2⁻¹))
      ((x, x) • (U ×ˢ U)) (μ.prod μ))
    (hκ : IntegrableOn κ ((x, x) • (U ×ˢ U)) (μ.prod μ)) :
    dSequenceAverage (μ.prod μ) (U ×ˢ U) (fun p ↦ φ (p.1 * p.2⁻¹) - κ p) (x, x) =
      dSequenceAverage (μ.prod μ) (U ×ˢ U) (fun p ↦ φ (p.1 * p.2⁻¹)) (1, 1) -
        dSequenceAverage (μ.prod μ) (U ×ˢ U) κ (x, x) := by
  rw [← dSequenceAverage_convolution_diagonal μ U φ x]
  exact setAverage_sub hφ hκ

/-- Paper: (12.5.1.4), p. 520.
Reconstruction: If the averaged spectral diagonal is integrable, a nonzero
bare scalar makes the uncentered finite average nonintegrable over infinite
Haar volume. -/
theorem not_integrable_dSequenceAverage_geometric_diagonal
    (U : Set G) (φ : G → ℂ) (κ : G × G → ℂ) (hμ : μ univ = ⊤)
    (hφ : ∀ x : G, IntegrableOn (fun p : G × G ↦ φ (p.1 * p.2⁻¹))
      ((x, x) • (U ×ˢ U)) (μ.prod μ))
    (hκ : ∀ x : G, IntegrableOn κ ((x, x) • (U ×ˢ U)) (μ.prod μ))
    (hInt : Integrable (fun x : G ↦ dSequenceAverage (μ.prod μ) (U ×ˢ U) κ (x, x)) μ)
    (hScalar : dSequenceAverage (μ.prod μ) (U ×ˢ U)
      (fun p ↦ φ (p.1 * p.2⁻¹)) (1, 1) ≠ 0) :
    ¬ Integrable (fun x : G ↦ dSequenceAverage (μ.prod μ) (U ×ˢ U)
      (fun p ↦ φ (p.1 * p.2⁻¹) - κ p) (x, x)) μ := by
  intro hGeom
  have hConst : Integrable (fun _ : G ↦ dSequenceAverage (μ.prod μ) (U ×ˢ U)
      (fun p ↦ φ (p.1 * p.2⁻¹)) (1, 1)) μ := by
    refine (hGeom.add hInt).congr (Filter.Eventually.of_forall fun x ↦ ?_)
    change dSequenceAverage (μ.prod μ) (U ×ˢ U)
      (fun p ↦ φ (p.1 * p.2⁻¹) - κ p) (x, x) + _ = _
    rw [dSequenceAverage_geometric_diagonal μ U φ κ x (hφ x) (hκ x), sub_add_cancel]
  exact (integrable_const_iff_isFiniteMeasure hScalar).mp hConst |>.measure_univ_lt_top.ne hμ

private theorem integral_dSequenceAverage_diagonal_eq_prod
    (μ : Measure G) [μ.IsHaarMeasure] [SFinite μ]
    (V W : Set G) (g : G × G → ℂ)
    (hg : Integrable (fun z : G × (G × G) ↦ g (z.1 * z.2.1, z.1 * z.2.2))
      ((μ.restrict W).prod ((μ.prod μ).restrict (V ×ˢ V)))) :
    (∫ x in W, dSequenceAverage (μ.prod μ) (V ×ˢ V) g (x, x) ∂μ) =
      ((μ.prod μ).real (V ×ˢ V))⁻¹ •
        ∫ z : G × (G × G), g (z.1 * z.2.1, z.1 * z.2.2)
          ∂((μ.restrict W).prod ((μ.prod μ).restrict (V ×ˢ V))) := by
  have havg (x : G) : dSequenceAverage (μ.prod μ) (V ×ˢ V) g (x, x) =
      ((μ.prod μ).real (V ×ˢ V))⁻¹ • ∫ y in V ×ˢ V, g (x * y.1, x * y.2) ∂(μ.prod μ) := by
    rw [dSequenceAverage, setAverage_eq,
      show (μ.prod μ).real ((x, x) • (V ×ˢ V)) = (μ.prod μ).real (V ×ˢ V) by
        simp only [Measure.real, measure_smul]]
    congr 1
    exact (measurePreserving_smul (x, x) (μ.prod μ)).setIntegral_image_emb
      (measurableEmbedding_const_smul (x, x)) g (V ×ˢ V)
  simp_rw [havg]
  rw [integral_smul, ← integral_prod _ hg]

private theorem sum_norm_integral_shellWeights_le {X : Type*} [MeasurableSpace X]
    {ν : Measure X} {f : X → ℂ} (hf : Integrable f ν) (p : ℕ → X → ℝ)
    (hp : ∀ k, AEStronglyMeasurable (p k) ν) (hp₀ : ∀ k x, 0 ≤ p k x)
    (hp₁ : ∀ x, p 0 x ≤ 1) (hpmono : ∀ x, Antitone (fun k ↦ p k x)) (n : ℕ) :
    ∑ k ∈ Finset.range n, ‖∫ x, (p k x - p (k + 1) x) • f x ∂ν‖ ≤ ∫ x, ‖f x‖ ∂ν := by
  let g (k : ℕ) (x : X) := (p k x - p (k + 1) x) • f x
  have hnonneg (k : ℕ) (x : X) : 0 ≤ p k x - p (k + 1) x :=
    sub_nonneg.mpr (hpmono x (Nat.le_succ k))
  have hgi (k : ℕ) : Integrable (g k) ν := by
    refine hf.bdd_smul 1 ((hp k).sub (hp (k + 1))) (ae_of_all ν fun x ↦ ?_)
    change ‖p k x - p (k + 1) x‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_nonneg (hnonneg k x)]
    exact (sub_le_self _ (hp₀ (k + 1) x)).trans ((hpmono x (Nat.zero_le k)).trans (hp₁ x))
  change ∑ k ∈ Finset.range n, ‖∫ x, g k x ∂ν‖ ≤ _
  calc
    _ ≤ ∑ k ∈ Finset.range n, ∫ x, ‖g k x‖ ∂ν :=
      Finset.sum_le_sum fun k _ ↦ norm_integral_le_integral_norm _
    _ = ∫ x, ∑ k ∈ Finset.range n, ‖g k x‖ ∂ν := by
      rw [integral_finsetSum _ fun k _ ↦ (hgi k).norm]
    _ ≤ ∫ x, ‖f x‖ ∂ν := by
      apply integral_mono (integrable_finsetSum _ fun k _ ↦ (hgi k).norm) hf.norm
      intro x
      simp only [g, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hnonneg _ _)]
      rw [← Finset.sum_mul, Finset.sum_range_sub']
      exact mul_le_of_le_one_left (norm_nonneg _) ((sub_le_self _ (hp₀ n x)).trans (hp₁ x))

/-- Paper: (11.3.1.4), p. 494, and (12.5.1.4), p. 520.
For a decreasing sequence of normalized prefix weights, the integrated finite
product averages of the successive shell kernels have absolutely summable masses.
The bound is the product average of the absolute kernel integrated over the
observation aperture. The domination hypothesis is on the translated kernel
before either the aperture or the smoothening scale is removed.
Reconstruction: A normalized relative-idele lift gives prefix weights in
\([0,1]\). The estimate applies to such weights once their measurability and
the stated product integrability have been checked. -/
theorem summable_norm_integral_dSequenceAverage_shellDiagonal
    (μ : Measure G) [μ.IsHaarMeasure] [SFinite μ]
    (V W : Set G) (κ : G × G → ℂ) (p : ℕ → G × G → ℝ)
    (hp : ∀ k, Measurable (p k)) (hp₀ : ∀ k z, 0 ≤ p k z)
    (hp₁ : ∀ z, p 0 z ≤ 1) (hpmono : ∀ z, Antitone (fun k ↦ p k z))
    (hκ : Integrable (fun z : G × (G × G) ↦ κ (z.1 * z.2.1, z.1 * z.2.2))
      ((μ.restrict W).prod ((μ.prod μ).restrict (V ×ˢ V)))) :
    let shell (k : ℕ) (z : G × G) := (p (k + 1) z - p k z) • κ z
    let mass (k : ℕ) := ∫ x in W, dSequenceAverage (μ.prod μ) (V ×ˢ V) (shell k) (x, x) ∂μ
    Summable (fun k ↦ ‖mass k‖) ∧
      ∑' k, ‖mass k‖ ≤ ((μ.prod μ).real (V ×ˢ V))⁻¹ *
        ∫ z : G × (G × G), ‖κ (z.1 * z.2.1, z.1 * z.2.2)‖
          ∂((μ.restrict W).prod ((μ.prod μ).restrict (V ×ˢ V))) := by
  classical
  dsimp only
  let f (z : G × (G × G)) := κ (z.1 * z.2.1, z.1 * z.2.2)
  let weight (k : ℕ) (z : G × (G × G)) := p k (z.1 * z.2.1, z.1 * z.2.2)
  let ν := (μ.restrict W).prod ((μ.prod μ).restrict (V ×ˢ V))
  let c := ((μ.prod μ).real (V ×ˢ V))⁻¹
  let g (k : ℕ) (z : G × G) := (p (k + 1) z - p k z) • κ z
  have hweight (k : ℕ) : Measurable (weight k) := (hp k).comp
    ((measurable_fst.mul measurable_snd.fst).prodMk (measurable_fst.mul measurable_snd.snd))
  have hnonneg (k : ℕ) (z : G × (G × G)) : 0 ≤ weight k z - weight (k + 1) z :=
    sub_nonneg.mpr (hpmono (z.1 * z.2.1, z.1 * z.2.2) (Nat.le_succ k))
  have hneg (k : ℕ) : Integrable (fun z : G × (G × G) ↦ g k (z.1 * z.2.1, z.1 * z.2.2)) ν := by
    refine hκ.bdd_smul 1 (((hweight (k + 1)).sub (hweight k)).aestronglyMeasurable)
      (ae_of_all ν fun z ↦ ?_)
    change ‖weight (k + 1) z - weight k z‖ ≤ 1
    rw [Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (hnonneg k z)]
    exact (sub_le_self _ (hp₀ (k + 1) _)).trans
      ((hpmono _ (Nat.zero_le k)).trans (hp₁ _))
  have hmass (k : ℕ) :
      (∫ x in W, dSequenceAverage (μ.prod μ) (V ×ˢ V) (g k) (x, x) ∂μ) =
        -(c • ∫ z, (weight k z - weight (k + 1) z) • f z ∂ν) := by
    rw [integral_dSequenceAverage_diagonal_eq_prod μ V W (g k) (hneg k)]
    have hsign (z : G × (G × G)) :
        g k (z.1 * z.2.1, z.1 * z.2.2) = -((weight k z - weight (k + 1) z) • f z) := by
      change (weight (k + 1) z - weight k z) • f z =
        -((weight k z - weight (k + 1) z) • f z)
      rw [← neg_smul, neg_sub]
    simp only [hsign, integral_neg, smul_neg, ν, c]
  have hc : 0 ≤ c := inv_nonneg.mpr measureReal_nonneg
  have hbound (n : ℕ) :
      ∑ k ∈ Finset.range n,
          ‖∫ x in W, dSequenceAverage (μ.prod μ) (V ×ˢ V) (g k) (x, x) ∂μ‖ ≤
        c * ∫ z, ‖f z‖ ∂ν := by
    simp only [hmass, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left
      (sum_norm_integral_shellWeights_le hκ weight (fun k ↦ (hweight k).aestronglyMeasurable)
        (fun k z ↦ hp₀ k _) (fun z ↦ hp₁ _) (fun z ↦ hpmono _) n) hc
  exact ⟨summable_of_sum_range_le (fun _ ↦ norm_nonneg _) hbound,
    Real.tsum_le_of_sum_range_le (fun _ ↦ norm_nonneg _) hbound⟩

/-- Paper: (11.3.1.4), p. 494, and (12.5.1.4), p. 520.
At fixed observation and smoothening scales, the signed sum of the averaged
shell integrals is the averaged integral of the limiting prefix minus the
initial prefix. Reindexing the prefixes gives the same identity for any tail.
Reconstruction: This keeps the residual prefix when the limiting weight is
nonzero, as can happen when two lifts have identical divisorial labels. -/
theorem hasSum_integral_dSequenceAverage_shellDiagonal
    (μ : Measure G) [μ.IsHaarMeasure] [SFinite μ]
    (V W : Set G) (κ : G × G → ℂ) (p : ℕ → G × G → ℝ) (pLimit : G × G → ℝ)
    (hp : ∀ k, Measurable (p k)) (hp₀ : ∀ k z, 0 ≤ p k z)
    (hp₁ : ∀ z, p 0 z ≤ 1) (hpmono : ∀ z, Antitone (fun k ↦ p k z))
    (hlim : ∀ z, Tendsto (fun k ↦ p k z) atTop (𝓝 (pLimit z)))
    (hκ : Integrable (fun z : G × (G × G) ↦ κ (z.1 * z.2.1, z.1 * z.2.2))
      ((μ.restrict W).prod ((μ.prod μ).restrict (V ×ˢ V)))) :
    let shell (k : ℕ) (z : G × G) := (p (k + 1) z - p k z) • κ z
    let residual (z : G × G) := (pLimit z - p 0 z) • κ z
    HasSum (fun k ↦ ∫ x in W, dSequenceAverage (μ.prod μ) (V ×ˢ V) (shell k) (x, x) ∂μ)
      (∫ x in W, dSequenceAverage (μ.prod μ) (V ×ˢ V) residual (x, x) ∂μ) := by
  classical
  let m (z : G × (G × G)) := (z.1 * z.2.1, z.1 * z.2.2)
  let ν := (μ.restrict W).prod ((μ.prod μ).restrict (V ×ˢ V))
  let c := ((μ.prod μ).real (V ×ˢ V))⁻¹
  let f (k : ℕ) (z : G × G) := (p k z - p 0 z) • κ z
  let g (k : ℕ) (z : G × G) := (p (k + 1) z - p k z) • κ z
  let r (z : G × G) := (pLimit z - p 0 z) • κ z
  have hm : Measurable m :=
    (measurable_fst.mul measurable_snd.fst).prodMk (measurable_fst.mul measurable_snd.snd)
  have hp_le (k : ℕ) (z : G × G) : p k z ≤ 1 :=
    (hpmono z (Nat.zero_le k)).trans (hp₁ z)
  have hpLimit₀ (z : G × G) : 0 ≤ pLimit z := ge_of_tendsto' (hlim z) fun k ↦ hp₀ k z
  have hpLimit₁ (z : G × G) : pLimit z ≤ 1 := le_of_tendsto' (hlim z) fun k ↦ hp_le k z
  have hpLimit : Measurable pLimit := measurable_of_tendsto_metrizable hp (tendsto_pi_nhds.mpr hlim)
  have hbound {a b : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) (hb₀ : 0 ≤ b) (hb₁ : b ≤ 1) :
      ‖a - b‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have hi (a b : G × G → ℝ) (ha : Measurable a) (hb : Measurable b)
      (ha₀ : ∀ z, 0 ≤ a z) (ha₁ : ∀ z, a z ≤ 1)
      (hb₀ : ∀ z, 0 ≤ b z) (hb₁ : ∀ z, b z ≤ 1) :
      Integrable (fun z ↦ (a (m z) - b (m z)) • κ (m z)) ν :=
    hκ.bdd_smul 1 (((ha.sub hb).comp hm).aestronglyMeasurable)
      (ae_of_all ν fun z ↦ hbound (ha₀ (m z)) (ha₁ (m z)) (hb₀ (m z)) (hb₁ (m z)))
  have hf (k : ℕ) : Integrable (f k ∘ m) ν :=
    hi (p k) (p 0) (hp k) (hp 0) (hp₀ k) (hp_le k) (hp₀ 0) hp₁
  have hg (k : ℕ) : Integrable (g k ∘ m) ν :=
    hi (p (k + 1)) (p k) (hp (k + 1)) (hp k) (hp₀ (k + 1)) (hp_le (k + 1)) (hp₀ k) (hp_le k)
  have hr : Integrable (r ∘ m) ν := hi pLimit (p 0) hpLimit (hp 0) hpLimit₀ hpLimit₁ (hp₀ 0) hp₁
  have hconv : Tendsto (fun k ↦ ∫ z, f k (m z) ∂ν) atTop (𝓝 (∫ z, r (m z) ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun z ↦ ‖κ (m z)‖)
      (fun k ↦ (hf k).aestronglyMeasurable) hκ.norm (fun k ↦ ae_of_all ν fun z ↦ ?_)
      (ae_of_all ν fun z ↦ ?_)
    · simpa only [f, norm_smul] using
        mul_le_of_le_one_left (norm_nonneg (κ (m z)))
          (hbound (hp₀ k (m z)) (hp_le k (m z)) (hp₀ 0 (m z)) (hp₁ (m z)))
    · exact ((hlim (m z)).sub tendsto_const_nhds).smul tendsto_const_nhds
  have hmass (k : ℕ) : (∫ x in W, dSequenceAverage (μ.prod μ) (V ×ˢ V) (g k) (x, x) ∂μ) =
      c • ∫ z, g k (m z) ∂ν := integral_dSequenceAverage_diagonal_eq_prod μ V W (g k) (hg k)
  have hpartial (n : ℕ) : (∑ k ∈ Finset.range n,
      ∫ x in W, dSequenceAverage (μ.prod μ) (V ×ˢ V) (g k) (x, x) ∂μ) =
      c • ∫ z, f n (m z) ∂ν := by
    simp only [hmass, ← Finset.smul_sum]
    congr 1
    rw [← integral_finsetSum (μ := ν) (f := fun k z ↦ g k (m z)) _ (fun k _ ↦ hg k)]
    apply integral_congr_ae
    refine ae_of_all ν fun z ↦ ?_
    change (∑ k ∈ Finset.range n, (p (k + 1) (m z) - p k (m z)) • κ (m z)) =
      (p n (m z) - p 0 (m z)) • κ (m z)
    rw [← Finset.sum_smul]
    exact congrArg (fun x : ℝ ↦ x • κ (m z)) (Finset.sum_range_sub (fun k ↦ p k (m z)) n)
  let mass (k : ℕ) := ∫ x in W, dSequenceAverage (μ.prod μ) (V ×ˢ V) (g k) (x, x) ∂μ
  change HasSum mass (∫ x in W, dSequenceAverage (μ.prod μ) (V ×ˢ V) r (x, x) ∂μ)
  have hs := (summable_norm_integral_dSequenceAverage_shellDiagonal μ V W κ p
    hp hp₀ hp₁ hpmono hκ).1
  refine hasSum_of_subseq_of_summable (f := mass) hs tendsto_finset_range ?_
  change Tendsto (fun n ↦ ∑ k ∈ Finset.range n,
    ∫ x in W, dSequenceAverage (μ.prod μ) (V ×ˢ V) (g k) (x, x) ∂μ) atTop _
  rw [funext hpartial, integral_dSequenceAverage_diagonal_eq_prod μ V W r hr]
  exact tendsto_const_nhds.smul hconv

/-- Paper: (11.3.1.4), p. 494, and (12.5.1.4), p. 520.
The mass of the averaged shells beyond a given prefix is bounded by the
remaining loss of prefix weight times the absolute kernel. The lower profile
can be the limiting weight of the prefixes, including a nonzero collision term.
Reconstruction: This localizes the absolute shell budget to the part of the
translated kernel on which the remaining prefix weights can still change. -/
theorem tsum_norm_integral_dSequenceAverage_shellDiagonal_tail_le
    (μ : Measure G) [μ.IsHaarMeasure] [SFinite μ]
    (V W : Set G) (κ : G × G → ℂ) (p : ℕ → G × G → ℝ) (lower : G × G → ℝ)
    (hp : ∀ k, Measurable (p k)) (hLower : Measurable lower) (hLower₀ : ∀ z, 0 ≤ lower z)
    (hLower_le : ∀ k z, lower z ≤ p k z)
    (hp₁ : ∀ z, p 0 z ≤ 1) (hpmono : ∀ z, Antitone (fun k ↦ p k z))
    (hκ : Integrable (fun z : G × (G × G) ↦ κ (z.1 * z.2.1, z.1 * z.2.2))
      ((μ.restrict W).prod ((μ.prod μ).restrict (V ×ˢ V)))) (n : ℕ) :
    let shell (k : ℕ) (z : G × G) := (p (n + k + 1) z - p (n + k) z) • κ z
    let sample (z : G × (G × G)) := (z.1 * z.2.1, z.1 * z.2.2)
    ∑' k, ‖∫ x in W, dSequenceAverage (μ.prod μ) (V ×ˢ V) (shell k) (x, x) ∂μ‖ ≤
      ((μ.prod μ).real (V ×ˢ V))⁻¹ * ∫ z : G × (G × G),
        (p n (sample z) - lower (sample z)) * ‖κ (sample z)‖
          ∂((μ.restrict W).prod ((μ.prod μ).restrict (V ×ˢ V))) := by
  let sample (z : G × (G × G)) := (z.1 * z.2.1, z.1 * z.2.2)
  let ν := (μ.restrict W).prod ((μ.prod μ).restrict (V ×ˢ V))
  let loss (z : G × G) := p n z - lower z
  let r (k : ℕ) (z : G × G) := (p (n + k) z - lower z) / loss z
  let K (z : G × G) := loss z • κ z
  have hsample : Measurable sample :=
    (measurable_fst.mul measurable_snd.fst).prodMk (measurable_fst.mul measurable_snd.snd)
  have hloss : Measurable loss := (hp n).sub hLower
  have hloss₀ (z : G × G) : 0 ≤ loss z := sub_nonneg.mpr (hLower_le n z)
  have hloss₁ (z : G × G) : loss z ≤ 1 :=
    (sub_le_self _ (hLower₀ z)).trans ((hpmono z (Nat.zero_le n)).trans (hp₁ z))
  have hK : Integrable (K ∘ sample) ν :=
    hκ.bdd_smul 1 (hloss.comp hsample).aestronglyMeasurable
      (ae_of_all ν fun z ↦ by
        change ‖loss (sample z)‖ ≤ 1
        rw [Real.norm_eq_abs, abs_of_nonneg (hloss₀ (sample z))]
        exact hloss₁ (sample z))
  have hr (k : ℕ) : Measurable (r k) := ((hp (n + k)).sub hLower).div hloss
  have hr₀ (k : ℕ) (z : G × G) : 0 ≤ r k z :=
    div_nonneg (sub_nonneg.mpr (hLower_le _ z)) (hloss₀ z)
  have hr₁ (z : G × G) : r 0 z ≤ 1 := by
    change loss z / loss z ≤ 1
    by_cases hz : loss z = 0
    · simp [hz]
    · rw [div_self hz]
  have hrmono (z : G × G) : Antitone (fun k ↦ r k z) := by
    intro i j hij
    exact div_le_div_of_nonneg_right
      (sub_le_sub_right (hpmono z (Nat.add_le_add_left hij n)) _) (hloss₀ z)
  have hshell (k : ℕ) : (fun z ↦ (r (k + 1) z - r k z) • K z) =
      (fun z ↦ (p (n + k + 1) z - p (n + k) z) • κ z) := by
    funext z
    change (r (k + 1) z - r k z) • (loss z • κ z) = _
    rw [smul_smul]
    by_cases hz : loss z = 0
    · have hEq (j : ℕ) : p (n + j) z = lower z := le_antisymm
        ((hpmono z (Nat.le_add_right n j)).trans (sub_eq_zero.mp hz).le) (hLower_le _ z)
      have hEq' : p (n + k + 1) z = lower z := hEq (k + 1)
      rw [hz, mul_zero, zero_smul, hEq', hEq k, sub_self, zero_smul]
    · change (((p (n + k + 1) z - lower z) / loss z -
          (p (n + k) z - lower z) / loss z) * loss z) • κ z = _
      rw [← sub_div, div_mul_cancel₀ _ hz, sub_sub_sub_cancel_right]
  have hnorm (z : G × (G × G)) : ‖K (sample z)‖ =
      loss (sample z) * ‖κ (sample z)‖ := by
    change ‖loss (sample z) • κ (sample z)‖ = _
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hloss₀ (sample z))]
  have hbound := (summable_norm_integral_dSequenceAverage_shellDiagonal μ V W K r
    hr hr₀ hr₁ hrmono hK).2
  simpa only [hshell, hnorm, loss, sample, ν] using hbound

end FiniteDiagonalSmoothening

section BasisTraceClass

open scoped InnerProductSpace

/-- An endomorphism with summable norms on the columns of a Hilbert basis
is nuclear, with trace norm at most the sum of those norms. -/
private theorem traceNorm_le_tsum_norm_apply_hilbertBasis
    {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (e : HilbertBasis J ℂ H) (A : H →L[ℂ] H)
    (hA : Summable (fun j ↦ ‖A (e j)‖)) :
    ∃ h : IsNuclearOperator A, traceNorm ⟨A, h⟩ ≤ ∑' j, ‖A (e j)‖ := by
  let R (j : J) : nuclearEndomorphisms H :=
    ⟨(innerSL ℂ (e j)).smulRight (A (e j)), smulRight_mem_nuclearEndomorphisms _ _⟩
  have hnorm (j : J) : ‖(R j).val‖ = ‖A (e j)‖ := by
    change ‖(innerSL ℂ (e j)).smulRight (A (e j))‖ = _
    rw [ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm,
      e.orthonormal.norm_eq_one, one_mul]
  have hsum : Summable (fun j ↦ (R j).val) := hA.of_norm_bounded (fun j ↦ (hnorm j).le)
  have hpoint (x : H) : HasSum (fun j ↦ (R j).val x) (A x) := by
    simpa only [R, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      e.repr_apply_apply, map_smul] using A.hasSum (e.hasSum_repr x)
  have htotal : HasSum (fun j ↦ (R j).val) A := by
    suffices (∑' j, (R j).val) = A from this ▸ hsum.hasSum
    ext x
    exact ((ContinuousLinearMap.apply ℂ H x).hasSum hsum.hasSum).unique (hpoint x)
  refine traceNorm_le_of_hasSum R A htotal _ hA (fun j ↦ ?_)
  change traceNorm ⟨(innerSL ℂ (e j)).smulRight (A (e j)),
    smulRight_mem_nuclearEndomorphisms _ _⟩ ≤ ‖A (e j)‖
  rw [traceNorm_smulRight, innerSL_apply_norm, e.orthonormal.norm_eq_one, one_mul]

/-- Paper: (12.5.1.4), p. 520.
A summable square-root bound on the column energies yields a nuclear operator
and an explicit trace norm bound.
Reconstruction: For an accretive resolvent on a boundary-jet basis, the
real resolvent diagonal bounds the squared column norms. -/
theorem traceNorm_le_of_apply_hilbertBasis_sq_le
    {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (e : HilbertBasis J ℂ H) (A : H →L[ℂ] H)
    {C : ℝ} (hC : 0 ≤ C) (d : J → ℝ)
    (h : ∀ j, ‖A (e j)‖ ^ 2 ≤ C * d j)
    (hd : Summable (fun j ↦ Real.sqrt (d j))) :
    ∃ hA : IsNuclearOperator A, traceNorm ⟨A, hA⟩ ≤ Real.sqrt C * ∑' j, Real.sqrt (d j) := by
  have hb (j : J) : ‖A (e j)‖ ≤ Real.sqrt C * Real.sqrt (d j) := by
    calc
      _ = Real.sqrt (‖A (e j)‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (C * d j) := Real.sqrt_le_sqrt (h j)
      _ = _ := Real.sqrt_mul hC (d j)
  have hA := (hd.mul_left (Real.sqrt C)).of_nonneg_of_le (fun j ↦ norm_nonneg (A (e j))) hb
  obtain ⟨hN, hNle⟩ := traceNorm_le_tsum_norm_apply_hilbertBasis e A hA
  exact ⟨hN, hNle.trans ((hA.tsum_le_tsum hb (hd.mul_left (Real.sqrt C))).trans_eq tsum_mul_left)⟩

end BasisTraceClass

end RiemannMasullo.Isolated
