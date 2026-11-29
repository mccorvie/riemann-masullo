module

public import RiemannMasullo.Ch12_TraceGeometric.Sec4_WeightedProjectionDefectLimit
import RiemannMasullo.ForMathlib.Analysis.SpecialFunctions.MaskedTranslateEnergy

/-!
# The polar-free projection defect at positive Sobolev order

Phase 2 of the cofinal projection comparison of Theorem 12.4.1.1 at positive Sobolev order
(#7354): the trivial angular character, where the full band of order `s` is replaced by the
polar-free band `sLocalInvariantPWSobolev` of order `s`.

The route is the one of the comment "Cofinal weighted projection comparison on a fixed norm-one
type" on #7354. Write `P₀` for the projection of `W(0)` onto the polar-free band of order zero,
`u₀` for the unit vector of the order-zero polar line and `Q₀ = 1 - |u₀⟩⟨u₀|`. The difference of
the polar-free compressed traces of orders `s` and `0` is `tr ((J P_s - P₀ J) L A₀)`, and this is
`tr ((J P_s - J) L (A₀ Q₀))` (`hilbertTrace_polarDefect_eq_rankOneComplement`): the projection
defect of L12 for the operator `A₀ Q₀`, whose rows are those of `A₀` with their component along
`u₀` removed. The region bound of L12 then applies, with the band approximants corrected by their
exponential moment; the moment correction is exponentially small away from the band edge
`a = -N/2`, but it is of size `(1 + N²)^{s/2}` near it, so the lower region is widened to
`(-∞, -N/2 + T]` with `T = o(N)` and `e^{-T} (1 + N²)^{s/2} → 0`
(`tendsto_hilbertTrace_projectionDefect_of_columnRowBounds_polar`).
-/

public noncomputable section

open Filter Function IsDedekindDomain MeasureTheory NumberField Set
open scoped BigOperators ContDiff ENNReal InnerProductSpace NNReal NumberField.AdeleRing
  SchwartzMap Topology

namespace RiemannMasullo

section PolarGeneral

/-- Paper: Theorem 12.4.1.1, Step III, pp. 517–519. The polar-free projection defect as a full
projection defect. Let `J : E → F`, `L : F → E`, `Pₛ` on `E` and `P₀` on `F`, a nuclear `A` on
`F`, and `u₀ ∈ F` with `⟪u₀, J Pₛ f⟫ = 0` for all `f` and `A (P₀ - Q₀) = 0`, where
`Q₀ = 1 - |u₀⟩⟨u₀|`. Then `tr ((J Pₛ - P₀ J) L A) = tr ((J Pₛ - J) L (A Q₀))`.
The proof: `Q₀ (J Pₛ - J) = (J Pₛ - P₀ J) + (P₀ - Q₀) J`, and the trace of
`(P₀ - Q₀) J L A` is the trace of `J L A (P₀ - Q₀) = 0` (`spectralRestriction_cyclic`). -/
theorem hilbertTrace_polarDefect_eq_rankOneComplement
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (J : E →L[ℂ] F) (Lm : F →L[ℂ] E) (Ps : E →L[ℂ] E) (P0 : F →L[ℂ] F)
    (A : nuclearEndomorphisms F) (u0 : F)
    (hPs : ∀ f, ⟪u0, J (Ps f)⟫_ℂ = 0)
    (hA : A.val * (P0 - ((1 : F →L[ℂ] F) - (innerSL ℂ u0).smulRight u0)) = 0) :
    let Q0 : F →L[ℂ] F := 1 - (innerSL ℂ u0).smulRight u0
    let D := (J.comp Ps - P0.comp J).comp Lm
    let D' := (J.comp Ps - J).comp Lm
    let A' : nuclearEndomorphisms F := ⟨A.val * Q0, mul_mem_nuclearEndomorphisms_right Q0 A⟩
    hilbertTrace ⟨D * A.val, mul_mem_nuclearEndomorphisms_left D A⟩ =
      hilbertTrace ⟨D' * A'.val, mul_mem_nuclearEndomorphisms_left D' A'⟩ := by
  intro Q0 D D' A'
  obtain ⟨tr, htr⟩ := hilbertTrace_linear (H := F)
  let X : nuclearEndomorphisms F := ⟨D' * A.val, mul_mem_nuclearEndomorphisms_left D' A⟩
  have h1 : (⟨D' * A'.val, mul_mem_nuclearEndomorphisms_left D' A'⟩ : nuclearEndomorphisms F) =
      ⟨X.val * Q0, mul_mem_nuclearEndomorphisms_right Q0 X⟩ := by
    apply Subtype.ext
    change D' * (A.val * Q0) = D' * A.val * Q0
    rw [mul_assoc]
  have hQD : Q0 * D' = D + (P0 - Q0) * (J.comp Lm) := by
    ext x
    have hx := hPs (Lm x)
    simp only [Q0, D, D', ContinuousLinearMap.mul_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.one_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      map_sub]
    rw [hx, zero_smul, sub_zero]
    abel
  let Y : nuclearEndomorphisms F :=
    ⟨(J.comp Lm) * A.val, mul_mem_nuclearEndomorphisms_left (J.comp Lm) A⟩
  have hsplit : (⟨Q0 * X.val, mul_mem_nuclearEndomorphisms_left Q0 X⟩ : nuclearEndomorphisms F) =
      ⟨D * A.val, mul_mem_nuclearEndomorphisms_left D A⟩ +
        ⟨(P0 - Q0) * Y.val, mul_mem_nuclearEndomorphisms_left (P0 - Q0) Y⟩ := by
    apply Subtype.ext
    change Q0 * (D' * A.val) = D * A.val + (P0 - Q0) * ((J.comp Lm) * A.val)
    rw [← mul_assoc, hQD, add_mul, mul_assoc]
  have hzero : hilbertTrace
      (⟨(P0 - Q0) * Y.val, mul_mem_nuclearEndomorphisms_left (P0 - Q0) Y⟩ :
        nuclearEndomorphisms F) = 0 := by
    rw [spectralRestriction_cyclic (P0 - Q0) Y]
    have h0 : (⟨Y.val * (P0 - Q0), mul_mem_nuclearEndomorphisms_right (P0 - Q0) Y⟩ :
        nuclearEndomorphisms F) = 0 := by
      apply Subtype.ext
      change (J.comp Lm) * A.val * (P0 - Q0) = 0
      rw [mul_assoc, hA, mul_zero]
    rw [h0, ← htr, map_zero]
  rw [h1, ← spectralRestriction_cyclic Q0 X, hsplit, ← htr (_ + _), map_add, htr, htr, hzero,
    add_zero]

/-- `√(x + y) ≤ √x + √y`. -/
private theorem sqrt_add_le_sqrt_add_sqrt {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    √(x + y) ≤ √x + √y := by
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith [Real.sq_sqrt hx, Real.sq_sqrt hy, Real.sqrt_nonneg x, Real.sqrt_nonneg y]

/-- `x^{s/2} y^{-(s+2)/2} ≤ c^{s/2} y⁻¹` when `0 ≤ x ≤ c y`. -/
private theorem rpow_mul_rpow_neg_le_polar {s x y c : ℝ} (hs : 0 ≤ s) (hx : 0 ≤ x) (hy : 0 < y)
    (hc : 0 ≤ c) (hxy : x ≤ c * y) :
    x ^ (s / 2) * y ^ (-(s + 2) / 2) ≤ c ^ (s / 2) * y⁻¹ := by
  have h1 : x ^ (s / 2) ≤ c ^ (s / 2) * y ^ (s / 2) := by
    rw [← Real.mul_rpow hc hy.le]
    exact Real.rpow_le_rpow hx hxy (by positivity)
  have h2 : y ^ (s / 2) * y ^ (-(s + 2) / 2) = y⁻¹ := by
    rw [← Real.rpow_add hy, show s / 2 + -(s + 2) / 2 = -1 by ring, Real.rpow_neg_one]
  calc x ^ (s / 2) * y ^ (-(s + 2) / 2) ≤ c ^ (s / 2) * y ^ (s / 2) * y ^ (-(s + 2) / 2) :=
        mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hy.le _)
    _ = c ^ (s / 2) * y⁻¹ := by rw [mul_assoc, h2]

/-- The scalar estimate of the lower window `(-∞, -N/2 + T]`: for `M, T ≥ 0`,
`N ≥ 4 (M + T) + 4`, `∫_S col ≤ A N (1 + N²)^{s/2}`, and rows bounded by
`C_r (1 + u²)^{-(s+2)/2}` on `S ⊆ (-∞, -N/2 + T]` and vanishing below `-N/2 - M`,
`(∫_S col) (∫_S row) ≤ 16 · 16^{s/2} (M + T) A C_r / N`. -/
private theorem lowerWindow_mul_le {s : ℝ} (hs : 0 ≤ s) {A Cr M T N : ℝ} (hA : 0 ≤ A)
    (hCr : 0 ≤ Cr) (hM : 0 ≤ M) (hT : 0 ≤ T) (hN : 4 * (M + T) + 4 ≤ N) {S : Set ℝ}
    (hSm : MeasurableSet S) (hS : S ⊆ Iic (-(N / 2) + T)) {col row : ℝ → ℝ}
    (hX : ∫ u in S, col u ≤ A * N * (1 + N ^ 2) ^ (s / 2))
    (hrow : ∀ u ∈ S, 0 ≤ row u ∧ row u ≤ Cr * (1 + u ^ 2) ^ (-(s + 2) / 2))
    (hrow0 : ∀ u ∈ S, u < -(N / 2) - M → row u = 0) :
    (∫ u in S, col u) * (∫ u in S, row u) ≤ 16 * 16 ^ (s / 2) * (M + T) * A * Cr / N := by
  have hN0 : 0 < N := by linarith
  have hc : 0 ≤ Cr * (1 + N ^ 2 / 16) ^ (-(s + 2) / 2) := by positivity
  have hY : ∫ u in S, row u ≤ (M + T) * (Cr * (1 + N ^ 2 / 16) ^ (-(s + 2) / 2)) := by
    have hg : Integrable ((Icc (-(N / 2) - M) (-(N / 2) + T)).indicator
        fun _ : ℝ ↦ Cr * (1 + N ^ 2 / 16) ^ (-(s + 2) / 2)) :=
      (integrableOn_const measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc
    calc ∫ u in S, row u ≤ ∫ u, (Icc (-(N / 2) - M) (-(N / 2) + T)).indicator
          (fun _ ↦ Cr * (1 + N ^ 2 / 16) ^ (-(s + 2) / 2)) u := by
          refine (integral_mono_of_nonneg (ae_restrict_of_forall_mem hSm fun u hu ↦ (hrow u hu).1)
            hg.integrableOn (ae_restrict_of_forall_mem hSm fun u hu ↦ ?_)).trans
            (setIntegral_le_integral hg (Eventually.of_forall fun u ↦
              indicator_nonneg (fun _ _ ↦ hc) u))
          by_cases hlow : u < -(N / 2) - M
          · rw [hrow0 u hu hlow]
            exact indicator_nonneg (fun _ _ ↦ hc) u
          · push Not at hlow
            have hup : u ≤ -(N / 2) + T := hS hu
            rw [indicator_of_mem (show u ∈ Icc (-(N / 2) - M) (-(N / 2) + T) from ⟨hlow, hup⟩)]
            have hu2 : N ^ 2 / 16 ≤ u ^ 2 := by nlinarith
            exact (hrow u hu).2.trans (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)) hCr)
      _ = _ := by
          rw [integral_indicator_const _ measurableSet_Icc,
            Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]
          ring
  have hY0 : 0 ≤ ∫ u in S, row u := setIntegral_nonneg hSm fun u hu ↦ (hrow u hu).1
  have hinv : (1 + N ^ 2 / 16)⁻¹ ≤ 16 / N ^ 2 := by
    calc (1 + N ^ 2 / 16)⁻¹ ≤ (N ^ 2 / 16)⁻¹ := inv_anti₀ (by positivity) (by linarith)
      _ = 16 / N ^ 2 := inv_div _ _
  calc (∫ u in S, col u) * (∫ u in S, row u)
      ≤ (A * N * (1 + N ^ 2) ^ (s / 2)) *
          ((M + T) * (Cr * (1 + N ^ 2 / 16) ^ (-(s + 2) / 2))) :=
        mul_le_mul hX hY hY0 (by positivity)
    _ = A * N * (M + T) * Cr *
          ((1 + N ^ 2) ^ (s / 2) * (1 + N ^ 2 / 16) ^ (-(s + 2) / 2)) := by ring
    _ ≤ A * N * (M + T) * Cr * (16 ^ (s / 2) * (1 + N ^ 2 / 16)⁻¹) :=
        mul_le_mul_of_nonneg_left
          (rpow_mul_rpow_neg_le_polar hs (by positivity) (by positivity) (by norm_num)
            (by linarith)) (by positivity)
    _ ≤ A * N * (M + T) * Cr * (16 ^ (s / 2) * (16 / N ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinv (by positivity))
          (by positivity)
    _ = 16 * 16 ^ (s / 2) * (M + T) * A * Cr / N := by
        field_simp

/-- Paper: Theorem 12.4.1.1, Step III, pp. 517–519. The lower window `(-∞, -N/2 + T]` of the
polar-free projection-defect bound, the lower region of
`tendsto_sqrt_setIntegral_mul_sqrt_setIntegral_lowerRegion` widened by `T = o(N)`. Let `s ≥ 0`,
`H` rapidly decreasing, `M ≥ 0`, and let `N i → ∞` and `T i / N i → 0` along `l` with
`T i ≥ 0`. Let `m i` be masks with `‖m i‖ ≤ 1` vanishing for `|t| > N i`, and let
`S i ⊆ (-∞, -N i/2 + T i]` be measurable. If the column energies `col i` are measurable with
`0 ≤ col i u ≤ ∫ (1 + t²)^{s/2} ‖m i t‖² ‖H(t - u)‖² dt` for all `u`, and the row energies
satisfy `0 ≤ row i u ≤ C_r (1 + u²)^{-(s+2)/2}` on `S i` and vanish for `u < -N i/2 - M`, then
`√(∫_{S i} col i) √(∫_{S i} row i) → 0`. The product is `O((M + T) / N)`. -/
theorem tendsto_sqrt_setIntegral_mul_sqrt_setIntegral_lowerWindow {s : ℝ} (hs : 0 ≤ s)
    {H : ℝ → ℂ} (hH : ∀ K : ℕ, ∃ C, ∀ t, ‖H t‖ ≤ C * (1 + |t|) ^ (-(K : ℝ)))
    {ι : Type*} {l : Filter ι} {N T : ι → ℝ} (hN : Tendsto N l atTop)
    (hT : Tendsto (fun i ↦ T i / N i) l (𝓝 0)) (hT0 : ∀ᶠ i in l, 0 ≤ T i) {m : ι → ℝ → ℂ}
    (hm : ∀ᶠ i in l, ∀ t, ‖m i t‖ ≤ 1) (hm0 : ∀ᶠ i in l, ∀ t, N i < |t| → m i t = 0)
    {M : ℝ} (hM : 0 ≤ M) {S : ι → Set ℝ} (hSm : ∀ i, MeasurableSet (S i))
    (hS : ∀ᶠ i in l, S i ⊆ Iic (-(N i / 2) + T i)) {col row : ι → ℝ → ℝ} {Cr : ℝ}
    (hcolm : ∀ᶠ i in l, AEStronglyMeasurable (col i) volume)
    (hcol : ∀ᶠ i in l, ∀ u, 0 ≤ col i u ∧
      col i u ≤ ∫ t, (1 + t ^ 2) ^ (s / 2) * ‖m i t‖ ^ 2 * ‖H (t - u)‖ ^ 2)
    (hrow : ∀ᶠ i in l, ∀ u ∈ S i, 0 ≤ row i u ∧ row i u ≤ Cr * (1 + u ^ 2) ^ (-(s + 2) / 2))
    (hrow0 : ∀ᶠ i in l, ∀ u ∈ S i, u < -(N i / 2) - M → row i u = 0) :
    Tendsto (fun i ↦ √(∫ u in S i, col i u) * √(∫ u in S i, row i u)) l (𝓝 0) := by
  obtain ⟨A, hA, hTot⟩ := exists_integrable_and_integral_le_of_le_maskedEnergy hs hH
  set c : ℝ := 16 * 16 ^ (s / 2) * A * max Cr 0 with hc
  have hc0 : 0 ≤ c := by positivity
  -- The bound `c (M + T) / N → 0`.
  have hB : Tendsto (fun i ↦ √(c * (M / N i + T i / N i))) l (𝓝 0) := by
    have h1 : Tendsto (fun i ↦ M / N i) l (𝓝 0) := tendsto_const_nhds.div_atTop hN
    have h2 := (h1.add hT).const_mul c
    simp only [add_zero, mul_zero] at h2
    simpa using h2.sqrt
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hB
    (Eventually.of_forall fun i ↦ by positivity) ?_
  filter_upwards [hm, hm0, hS, hcol, hrow, hrow0, hT0, hcolm,
    hN.eventually_ge_atTop 1, (hT.const_mul 8).eventually (gt_mem_nhds (by norm_num : (8 : ℝ) * 0 < 1)),
    hN.eventually_ge_atTop (8 * M + 8)]
    with i hmi hm0i hSi hcoli hrowi hrow0i hT0i hcolmi hN1 hTN hNM
  have hNpos : 0 < N i := by linarith
  have hTle : 8 * T i ≤ N i := by
    have h := hTN
    rw [mul_div_assoc'] at h
    have := (div_lt_one hNpos).mp h
    linarith
  have hNi : 4 * (M + T i) + 4 ≤ N i := by linarith
  -- The column integral.
  have hX : ∫ u in S i, col i u ≤ A * N i * (1 + N i ^ 2) ^ (s / 2) := by
    obtain ⟨hint, hle⟩ := hTot (N i) hNpos.le (m i) hmi hm0i (col i) hcolmi
      (fun u ↦ (hcoli u).1) (fun u ↦ (hcoli u).2)
    exact (setIntegral_le_integral hint (Eventually.of_forall fun u ↦ (hcoli u).1)).trans hle
  have hX0 : 0 ≤ ∫ u in S i, col i u := setIntegral_nonneg (hSm i) fun u _ ↦ (hcoli u).1
  have hprod := lowerWindow_mul_le hs hA (le_max_right Cr 0) hM hT0i hNi (hSm i) hSi hX
    (fun u hu ↦ ⟨(hrowi u hu).1, (hrowi u hu).2.trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))⟩) hrow0i
  rw [← Real.sqrt_mul hX0]
  refine Real.sqrt_le_sqrt (hprod.trans (le_of_eq ?_))
  rw [hc]
  field_simp

/-- Paper: Theorem 12.4.1.1, Step III, pp. 517–519. The plateau region of the polar-free
projection-defect bound, with the moment correction of the band approximants. Let `s ≥ 0`, `H`
rapidly decreasing, `M` real, and let `N i → ∞` along `l`, with `T i ≥ M + 1` eventually and
`(1 + N i²)^{s/2} e^{-T i} → 0`. Let `m i` be masks with `‖m i‖ ≤ 1` and `m i t = 1` for
`|t| ≤ N i - 1`, and let `S i ⊆ [-N i/2 + T i, N i - √(N i)]` be measurable. Suppose that the
column energies are continuous with
`0 ≤ col i u ≤ 2 ∫ (1 + t²)^{s/2} ‖1 - m i t‖² ‖H(t - u)‖² dt + C_e e^{-(u + N i/2)} (1 + N i²)^{s/2}`
on `S i`, and that the row energies satisfy `0 ≤ row i u ≤ C_r (1 + u²)^{-(s+2)/2}` there. Then
`√(∫_{S i} col i) √(∫_{S i} row i) → 0`. The leakage part is
`tendsto_sqrt_setIntegral_mul_sqrt_setIntegral_plateauRegion`; the correction has integral at
most `C_e (1 + N²)^{s/2} e^{-T}` over `(-N/2 + T, ∞)`, and the rows have integral at most `C_r π`. -/
theorem tendsto_sqrt_setIntegral_mul_sqrt_setIntegral_plateauRegion_add {s : ℝ} (hs : 0 ≤ s)
    {H : ℝ → ℂ} (hH : ∀ K : ℕ, ∃ C, ∀ t, ‖H t‖ ≤ C * (1 + |t|) ^ (-(K : ℝ)))
    {ι : Type*} {l : Filter ι} {N T : ι → ℝ} (hN : Tendsto N l atTop) {m : ι → ℝ → ℂ}
    (hm : ∀ᶠ i in l, ∀ t, ‖m i t‖ ≤ 1) (hm1 : ∀ᶠ i in l, ∀ t, |t| ≤ N i - 1 → m i t = 1)
    (M : ℝ) (hTM : ∀ᶠ i in l, M + 1 ≤ T i)
    (hext : Tendsto (fun i ↦ (1 + N i ^ 2) ^ (s / 2) * Real.exp (-T i)) l (𝓝 0))
    {S : ι → Set ℝ} (hSm : ∀ i, MeasurableSet (S i))
    (hS : ∀ᶠ i in l, S i ⊆ Icc (-(N i / 2) + T i) (N i - √(N i))) {col row : ι → ℝ → ℝ}
    {Cr Ce : ℝ} (hCe : 0 ≤ Ce) (hcolc : ∀ᶠ i in l, Continuous (col i))
    (hcol : ∀ᶠ i in l, ∀ u ∈ S i, 0 ≤ col i u ∧
      col i u ≤ 2 * (∫ t, (1 + t ^ 2) ^ (s / 2) * ‖1 - m i t‖ ^ 2 * ‖H (t - u)‖ ^ 2) +
        Ce * Real.exp (-(u + N i / 2)) * (1 + N i ^ 2) ^ (s / 2))
    (hrow : ∀ᶠ i in l, ∀ u ∈ S i, 0 ≤ row i u ∧ row i u ≤ Cr * (1 + u ^ 2) ^ (-(s + 2) / 2)) :
    Tendsto (fun i ↦ √(∫ u in S i, col i u) * √(∫ u in S i, row i u)) l (𝓝 0) := by
  let g (i : ι) (u : ℝ) : ℝ := Ce * Real.exp (-(u + N i / 2)) * (1 + N i ^ 2) ^ (s / 2)
  let f₁ (i : ι) (u : ℝ) : ℝ := max (col i u - g i u) 0 / 2
  let f₂ (i : ι) (u : ℝ) : ℝ := min (col i u) (g i u)
  have hgc (i : ι) : Continuous (g i) := by fun_prop
  -- The leakage part.
  have hX : Tendsto (fun i ↦ √(∫ u in S i, f₁ i u) * √(∫ u in S i, row i u)) l (𝓝 0) := by
    refine tendsto_sqrt_setIntegral_mul_sqrt_setIntegral_plateauRegion hs hH hN hm hm1 M hSm
      ?_ ?_ hrow
    · filter_upwards [hS, hTM] with i hSi hTi u hu
      exact ⟨by linarith [(hSi hu).1], (hSi hu).2⟩
    · filter_upwards [hcol] with i hi u hu
      have hE : 0 ≤ ∫ t, (1 + t ^ 2) ^ (s / 2) * ‖1 - m i t‖ ^ 2 * ‖H (t - u)‖ ^ 2 :=
        integral_nonneg fun t ↦ by positivity
      refine ⟨by positivity, ?_⟩
      have h2 := (hi u hu).2
      change max (col i u - g i u) 0 / 2 ≤ _
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
      exact max_le (by simp only [g] at h2 ⊢; linarith) (by linarith)
  -- The row integral is bounded.
  set Cr' : ℝ := max Cr 0
  have hY : ∀ᶠ i in l, ∫ u in S i, row i u ≤ Cr' * Real.pi := by
    filter_upwards [hrow] with i hi
    have hint : Integrable fun u : ℝ ↦ Cr' * (1 + u ^ 2)⁻¹ :=
      integrable_inv_one_add_sq.const_mul _
    calc ∫ u in S i, row i u ≤ ∫ u in S i, Cr' * (1 + u ^ 2)⁻¹ := by
          refine integral_mono_of_nonneg (ae_restrict_of_forall_mem (hSm i) fun u hu ↦ (hi u hu).1)
            hint.integrableOn (ae_restrict_of_forall_mem (hSm i) fun u hu ↦ ?_)
          refine (hi u hu).2.trans ?_
          have h1 : (1 + u ^ 2) ^ (-(s + 2) / 2) ≤ (1 + u ^ 2)⁻¹ := by
            rw [← Real.rpow_neg_one]
            exact Real.rpow_le_rpow_of_exponent_le (by nlinarith [sq_nonneg u]) (by linarith)
          exact (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)).trans
            (mul_le_mul_of_nonneg_left h1 (le_max_right _ _))
      _ ≤ ∫ u, Cr' * (1 + u ^ 2)⁻¹ :=
          setIntegral_le_integral hint (Eventually.of_forall fun u ↦ by positivity)
      _ = Cr' * Real.pi := by rw [integral_const_mul, integral_univ_inv_one_add_sq]
  -- The correction part.
  have hZ : ∀ᶠ i in l, ∫ u in S i, f₂ i u ≤ Ce * ((1 + N i ^ 2) ^ (s / 2) * Real.exp (-T i)) := by
    filter_upwards [hS, hcol] with i hSi hi
    have hsub : S i ⊆ Ici (-(N i / 2) + T i) := fun u hu ↦ (hSi hu).1
    have hgi : IntegrableOn (g i) (Ici (-(N i / 2) + T i)) := by
      have h := ((integrableOn_exp_neg_Ioi (-(N i / 2) + T i)).mul_const
        (Ce * Real.exp (-(N i / 2)) * (1 + N i ^ 2) ^ (s / 2)))
      have h' : IntegrableOn (fun u : ℝ ↦ Real.exp (-u) *
          (Ce * Real.exp (-(N i / 2)) * (1 + N i ^ 2) ^ (s / 2))) (Ici (-(N i / 2) + T i)) :=
        (integrableOn_Ici_iff_integrableOn_Ioi eNorm_ne_top).mpr h
      refine h'.congr_fun (fun u _ ↦ ?_) measurableSet_Ici
      simp only [g, neg_add, Real.exp_add]
      ring
    calc ∫ u in S i, f₂ i u ≤ ∫ u in S i, g i u :=
          integral_mono_of_nonneg (ae_restrict_of_forall_mem (hSm i) fun u hu ↦
              le_min (hi u hu).1 (by positivity)) (hgi.mono_set hsub)
            (ae_restrict_of_forall_mem (hSm i) fun u _ ↦ min_le_right _ _)
      _ ≤ ∫ u in Ici (-(N i / 2) + T i), g i u :=
          setIntegral_mono_set hgi (ae_restrict_of_forall_mem measurableSet_Ici fun u _ ↦
            by positivity) (Eventually.of_forall hsub)
      _ = ∫ u in Ioi (-(N i / 2) + T i), Real.exp (-u) *
            (Ce * Real.exp (-(N i / 2)) * (1 + N i ^ 2) ^ (s / 2)) := by
          rw [integral_Ici_eq_integral_Ioi]
          refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
          simp only [g, neg_add, Real.exp_add]
          ring
      _ = Ce * ((1 + N i ^ 2) ^ (s / 2) * Real.exp (-T i)) := by
          rw [integral_mul_const, integral_exp_neg_Ioi]
          have he : Real.exp (-(-(N i / 2) + T i)) * Real.exp (-(N i / 2)) = Real.exp (-T i) := by
            rw [← Real.exp_add]
            ring_nf
          calc Real.exp (-(-(N i / 2) + T i)) * (Ce * Real.exp (-(N i / 2)) *
                (1 + N i ^ 2) ^ (s / 2))
              = Ce * (1 + N i ^ 2) ^ (s / 2) *
                  (Real.exp (-(-(N i / 2) + T i)) * Real.exp (-(N i / 2))) := by ring
            _ = _ := by rw [he]; ring
  -- The squeeze.
  have hlim : Tendsto (fun i ↦ √2 * (√(∫ u in S i, f₁ i u) * √(∫ u in S i, row i u)) +
      √(Ce * (Cr' * Real.pi) * ((1 + N i ^ 2) ^ (s / 2) * Real.exp (-T i)))) l (𝓝 0) := by
    have h := (hX.const_mul √2).add ((hext.const_mul (Ce * (Cr' * Real.pi))).sqrt)
    simpa using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun i ↦ by positivity) ?_
  filter_upwards [hS, hcol, hY, hZ, hrow, hcolc] with i hSi hi hYi hZi hri hci
  have hIcc : S i ⊆ Icc (-(N i / 2) + T i) (N i - √(N i)) := hSi
  have hf₁i : IntegrableOn (f₁ i) (S i) :=
    (Continuous.integrableOn_Icc ((((hci.sub (hgc i)).max continuous_const).div_const 2) :
      Continuous (f₁ i))).mono_set hIcc
  have hf₂i : IntegrableOn (f₂ i) (S i) :=
    (Continuous.integrableOn_Icc ((hci.min (hgc i)) : Continuous (f₂ i))).mono_set hIcc
  have hf₁0 : 0 ≤ ∫ u in S i, f₁ i u :=
    setIntegral_nonneg (hSm i) fun u _ ↦ by positivity
  have hf₂0 : 0 ≤ ∫ u in S i, f₂ i u :=
    setIntegral_nonneg (hSm i) fun u hu ↦ le_min (hi u hu).1 (by positivity)
  have hr0 : 0 ≤ ∫ u in S i, row i u := setIntegral_nonneg (hSm i) fun u hu ↦ (hri u hu).1
  have hcolEq : ∫ u in S i, col i u = 2 * (∫ u in S i, f₁ i u) + ∫ u in S i, f₂ i u := by
    rw [← integral_const_mul, ← integral_add (hf₁i.const_mul 2) hf₂i]
    congr 1
    funext u
    simp only [f₁, f₂]
    rcases le_total (col i u) (g i u) with h | h
    · rw [max_eq_right (by linarith), min_eq_left h]
      ring
    · rw [max_eq_left (by linarith), min_eq_right h]
      ring
  have hsq : √(∫ u in S i, col i u) ≤ √2 * √(∫ u in S i, f₁ i u) + √(∫ u in S i, f₂ i u) := by
    rw [hcolEq, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    exact sqrt_add_le_sqrt_add_sqrt (by positivity) hf₂0
  have hcorr : √(∫ u in S i, f₂ i u) * √(∫ u in S i, row i u) ≤
      √(Ce * (Cr' * Real.pi) * ((1 + N i ^ 2) ^ (s / 2) * Real.exp (-T i))) := by
    rw [← Real.sqrt_mul hf₂0]
    refine Real.sqrt_le_sqrt ?_
    calc (∫ u in S i, f₂ i u) * ∫ u in S i, row i u
        ≤ (Ce * ((1 + N i ^ 2) ^ (s / 2) * Real.exp (-T i))) * (Cr' * Real.pi) :=
          mul_le_mul hZi hYi hr0 (by positivity)
      _ = _ := by ring
  calc √(∫ u in S i, col i u) * √(∫ u in S i, row i u)
      ≤ (√2 * √(∫ u in S i, f₁ i u) + √(∫ u in S i, f₂ i u)) * √(∫ u in S i, row i u) :=
        mul_le_mul_of_nonneg_right hsq (Real.sqrt_nonneg _)
    _ = √2 * (√(∫ u in S i, f₁ i u) * √(∫ u in S i, row i u)) +
          √(∫ u in S i, f₂ i u) * √(∫ u in S i, row i u) := by ring
    _ ≤ _ := by linarith

/-- The partition of the centres used for the polar-free projection defect: `(-∞, c₁]`,
`(c₁, c₂]`, `(c₂, c₃]` and `(c₃, ∞)`. -/
private def polarDefectRegion (c₁ c₂ c₃ : ℝ) : Fin 4 → Set ℝ :=
  ![Iic c₁, Ioc c₁ c₂, Ioc c₂ c₃, Ioi c₃]

private theorem measurableSet_polarDefectRegion (c₁ c₂ c₃ : ℝ) (r : Fin 4) :
    MeasurableSet (polarDefectRegion c₁ c₂ c₃ r) := by
  fin_cases r
  · exact measurableSet_Iic
  · exact measurableSet_Ioc
  · exact measurableSet_Ioc
  · exact measurableSet_Ioi

private theorem sum_indicator_polarDefectRegion {c₁ c₂ c₃ : ℝ} (h₁₂ : c₁ ≤ c₂) (h₂₃ : c₂ ≤ c₃)
    (u : ℝ) : ∑ r, (polarDefectRegion c₁ c₂ c₃ r).indicator (fun _ ↦ (1 : ℂ)) u = 1 := by
  simp only [Fin.sum_univ_four, polarDefectRegion, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
    indicator_apply, mem_Iic, mem_Ioc, mem_Ioi]
  rcases le_or_gt u c₁ with h1 | h1
  · rw [ite_eq_left h1, ite_eq_right (fun h ↦ (not_lt.mpr h1) h.1),
      ite_eq_right (fun h ↦ by linarith [h.1]), ite_eq_right (fun h ↦ by linarith)]
    norm_num
  · rcases le_or_gt u c₂ with h2 | h2
    · rw [ite_eq_right (not_le.mpr h1), ite_eq_left ⟨h1, h2⟩,
        ite_eq_right (fun h ↦ by linarith [h.1]), ite_eq_right (fun h ↦ by linarith)]
      norm_num
    · rcases le_or_gt u c₃ with h3 | h3
      · rw [ite_eq_right (not_le.mpr h1), ite_eq_right (fun h ↦ by linarith [h.2]),
          ite_eq_left ⟨h2, h3⟩, ite_eq_right (not_lt.mpr h3)]
        norm_num
      · rw [ite_eq_right (not_le.mpr h1), ite_eq_right (fun h ↦ by linarith [h.2]),
          ite_eq_right (fun h ↦ by linarith [h.2]), ite_eq_left h3]
        norm_num

/-- Paper: Theorem 12.4.1.1, Step III, pp. 517–519. The projection defect for the polar-free
band tends to zero once its column and row energies are bounded on four regions of centres.
This is `tendsto_hilbertTrace_projectionDefect_of_columnRowBounds` with the lower region widened
to `(-∞, -N/2 + T]` and a moment correction in the plateau. Along a filter on which `N → ∞`, let
`T` satisfy `T / N → 0`, `T ≥ M + 1` eventually and `(1 + N²)^{s/2} e^{-T} → 0`. Let `J` be
injective, `P` idempotent, `R = 1 - P`, and let the nuclear `A` factor as `∑ⱼ Xⱼ Yⱼ` through
`L²(ℝ)` with continuous column and row vectors `col j u`, `row j u` of the analysis operators of
`(R L Xⱼ)*` and `Yⱼ J R`. Suppose that the columns are bounded by the masked energies `E_in(u)`
everywhere and by `2 E_out(u) + C_e e^{-(u + N/2)} (1 + N²)^{s/2}` on `[-N/2 + T, N - √N]`, for
masks `m` with `‖m‖ ≤ 1`, `m = 0` off `[-N, N]` and `m = 1` on `[-N + 1, N - 1]`, and that the rows
satisfy `‖row j u‖² ≤ C_r (1 + u²)^{-(s+2)/2}` and vanish for `u < -N/2 - M`. Then
`tr ((J P - J) L A) → 0`. -/
theorem tendsto_hilbertTrace_projectionDefect_of_columnRowBounds_polar
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {s : ℝ} (hs : 0 ≤ s) {n : ℕ} (H : Fin n → ℝ → ℂ)
    (hH : ∀ j, ∀ K : ℕ, ∃ C, ∀ t, ‖H j t‖ ≤ C * (1 + |t|) ^ (-(K : ℝ)))
    {ι : Type*} {l : Filter ι} {N T : ι → ℝ} (hN : Tendsto N l atTop)
    (hT : Tendsto (fun i ↦ T i / N i) l (𝓝 0)) {M : ℝ} (hM : 0 ≤ M)
    (hTM : ∀ᶠ i in l, M + 1 ≤ T i)
    (hext : Tendsto (fun i ↦ (1 + N i ^ 2) ^ (s / 2) * Real.exp (-T i)) l (𝓝 0))
    (m : ι → ℝ → ℂ)
    (hm : ∀ᶠ i in l, ∀ t, ‖m i t‖ ≤ 1) (hm0 : ∀ᶠ i in l, ∀ t, N i < |t| → m i t = 0)
    (hm1 : ∀ᶠ i in l, ∀ t, |t| ≤ N i - 1 → m i t = 1) (Cr Ce : ℝ) (hCe : 0 ≤ Ce)
    (J : ι → E →L[ℂ] F) (Lm : ι → F →L[ℂ] E) (P : ι → E →L[ℂ] E)
    (A : ι → nuclearEndomorphisms F)
    (hdata : ∀ᶠ i in l, ∃ (X : Fin n → Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] F)
      (Y : Fin n → F →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) (col row : Fin n → ℝ → E),
      Function.Injective (J i) ∧ P i * P i = P i ∧ (A i).val = ∑ j, (X j).comp (Y j) ∧
      (∀ j f, ((((1 : E →L[ℂ] E) - P i).comp ((Lm i).comp (X j))).adjoint f : ℝ → ℂ)
        =ᵐ[volume] fun u ↦ ⟪col j u, f⟫_ℂ) ∧
      (∀ j f, (((Y j).comp ((J i).comp ((1 : E →L[ℂ] E) - P i))) f : ℝ → ℂ)
        =ᵐ[volume] fun u ↦ ⟪row j u, f⟫_ℂ) ∧
      (∀ j, Continuous (col j) ∧ Continuous (row j)) ∧
      (∀ j u, ‖col j u‖ ^ 2 ≤ ∫ t, (1 + t ^ 2) ^ (s / 2) * ‖m i t‖ ^ 2 * ‖H j (t - u)‖ ^ 2) ∧
      (∀ j u, -(N i / 2) + T i ≤ u → u ≤ N i - √(N i) →
        ‖col j u‖ ^ 2 ≤ 2 * (∫ t, (1 + t ^ 2) ^ (s / 2) * ‖1 - m i t‖ ^ 2 * ‖H j (t - u)‖ ^ 2) +
          Ce * Real.exp (-(u + N i / 2)) * (1 + N i ^ 2) ^ (s / 2)) ∧
      (∀ j u, ‖row j u‖ ^ 2 ≤ Cr * (1 + u ^ 2) ^ (-(s + 2) / 2)) ∧
      (∀ j u, u < -(N i / 2) - M → row j u = 0)) :
    Tendsto (fun i ↦ hilbertTrace ⟨((J i).comp (P i) - J i).comp (Lm i) * (A i).val,
      mul_mem_nuclearEndomorphisms_left _ (A i)⟩) l (𝓝 0) := by
  classical
  obtain ⟨G, hG, hGp⟩ := Filter.eventually_iff_exists_mem.mp hdata
  choose! X Y col row hfacts using hGp
  let c₁ (i : ι) : ℝ := -(N i / 2) + T i
  let c₂ (i : ι) : ℝ := N i - √(N i)
  let c₃ (i : ι) : ℝ := N i + √(N i)
  let S (i : ι) (r : Fin 4) : Set ℝ := polarDefectRegion (c₁ i) (c₂ i) (c₃ i) r
  have hSm (i : ι) (r : Fin 4) : MeasurableSet (S i r) := measurableSet_polarDefectRegion _ _ _ r
  let g (i : ι) : ℝ := ∑ j, ∑ r, √(∫ u in S i r, ‖col i j u‖ ^ 2) *
    √(∫ u in S i r, ‖row i j u‖ ^ 2)
  have hG' : ∀ᶠ i in l, i ∈ G := hG
  have hT8 : ∀ᶠ i in l, 8 * T i ≤ N i := by
    filter_upwards [(hT.const_mul 8).eventually (gt_mem_nhds (by norm_num : (8 : ℝ) * 0 < 1)),
      hN.eventually_ge_atTop 1] with i hi hN1
    have hNpos : 0 < N i := by linarith
    rw [mul_div_assoc'] at hi
    have := (div_lt_one hNpos).mp hi
    linarith
  have hGood : ∀ᶠ i in l, i ∈ G ∧ 16 ≤ N i ∧ 8 * T i ≤ N i ∧ M + 1 ≤ T i :=
    hG'.and ((hN.eventually_ge_atTop 16).and (hT8.and hTM))
  have hRowInt : ∀ (Cr : ℝ) (f : ℝ → ℝ), Continuous f → (∀ u, 0 ≤ f u) →
      (∀ u, f u ≤ Cr * (1 + u ^ 2) ^ (-(s + 2) / 2)) → Integrable f := by
    intro Cr f hf hf0 hfle
    refine ((integrable_inv_one_add_sq).const_mul (max Cr 0)).mono' hf.aestronglyMeasurable
      (Eventually.of_forall fun u ↦ ?_)
    rw [Real.norm_of_nonneg (hf0 u)]
    have h1 : (1 + u ^ 2) ^ (-(s + 2) / 2) ≤ (1 + u ^ 2)⁻¹ := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le (by nlinarith [sq_nonneg u]) (by linarith)
    calc f u ≤ Cr * (1 + u ^ 2) ^ (-(s + 2) / 2) := hfle u
      _ ≤ max Cr 0 * (1 + u ^ 2) ^ (-(s + 2) / 2) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ ≤ max Cr 0 * (1 + u ^ 2)⁻¹ := mul_le_mul_of_nonneg_left h1 (le_max_right _ _)
  have hBound : ∀ᶠ i in l, ‖hilbertTrace ⟨((J i).comp (P i) - J i).comp (Lm i) * (A i).val,
      mul_mem_nuclearEndomorphisms_left _ (A i)⟩‖ ≤ g i := by
    filter_upwards [hGood, hm, hm0] with i hi hmi hm0i
    obtain ⟨hJ, hP, hA, hcol, hrow, hcont, hin, -, hrowle, -⟩ := hfacts i hi.1
    have hN0 : 0 ≤ N i := by linarith [hi.2.1]
    have hsq : √(N i) ≤ N i / 4 := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith [hi.2.1]
    have h₁₂ : c₁ i ≤ c₂ i := by
      simp only [c₁, c₂]
      nlinarith [hi.2.2.1]
    have h₂₃ : c₂ i ≤ c₃ i := by
      simp only [c₂, c₃]
      linarith [Real.sqrt_nonneg (N i)]
    refine norm_hilbertTrace_projectionDefect_le_sum_regions (J i) hJ (Lm i) (P i) hP (A i)
      (X i) (Y i) hA (S i) (hSm i) (sum_indicator_polarDefectRegion h₁₂ h₂₃) (col i) (row i) hcol
      hrow (fun j r ↦ ?_) (fun j r ↦ ?_)
    · obtain ⟨Aj, -, hAj⟩ := exists_integrable_and_integral_le_of_le_maskedEnergy hs (hH j)
      exact (hAj (N i) hN0 (m i) hmi hm0i (fun u ↦ ‖col i j u‖ ^ 2)
        ((hcont j).1.norm.pow 2).aestronglyMeasurable (fun u ↦ by positivity)
        (hin j)).1.integrableOn
    · exact (hRowInt Cr (fun u ↦ ‖row i j u‖ ^ 2) ((hcont j).2.norm.pow 2)
        (fun u ↦ by positivity) (hrowle j)).integrableOn
  refine squeeze_zero_norm' hBound ?_
  rw [show (0 : ℝ) = ∑ j : Fin n, (0 : ℝ) by simp]
  refine tendsto_finsetSum _ fun j _ ↦ ?_
  simp only [Fin.sum_univ_four]
  rw [show (0 : ℝ) = 0 + 0 + 0 + 0 by norm_num]
  have hfacts' : ∀ᶠ i in l, i ∈ G := hG'
  refine ((Tendsto.add ?_ ?_).add ?_).add ?_
  · refine tendsto_sqrt_setIntegral_mul_sqrt_setIntegral_lowerWindow hs (hH j) hN hT
      (hTM.mono fun i hi ↦ by linarith) hm hm0 hM (fun i ↦ hSm i 0)
      (Eventually.of_forall fun i u hu ↦ hu) (Cr := Cr) ?_ ?_ ?_ ?_
    · filter_upwards [hfacts'] with i hi
      exact (((hfacts i hi).2.2.2.2.2.1 j).1.norm.pow 2).aestronglyMeasurable
    · filter_upwards [hfacts'] with i hi u
      exact ⟨by positivity, (hfacts i hi).2.2.2.2.2.2.1 j u⟩
    · filter_upwards [hfacts'] with i hi u _
      exact ⟨by positivity, (hfacts i hi).2.2.2.2.2.2.2.2.1 j u⟩
    · filter_upwards [hfacts'] with i hi u _ hu
      rw [(hfacts i hi).2.2.2.2.2.2.2.2.2 j u hu, norm_zero]
      norm_num
  · refine tendsto_sqrt_setIntegral_mul_sqrt_setIntegral_plateauRegion_add hs (hH j) hN hm hm1 M
      hTM hext (fun i ↦ hSm i 1) (Eventually.of_forall fun i u hu ↦ ⟨hu.1.le, hu.2⟩)
      (Cr := Cr) hCe ?_ ?_ ?_
    · filter_upwards [hfacts'] with i hi
      exact ((hfacts i hi).2.2.2.2.2.1 j).1.norm.pow 2
    · filter_upwards [hfacts'] with i hi u hu
      exact ⟨by positivity, (hfacts i hi).2.2.2.2.2.2.2.1 j u hu.1.le hu.2⟩
    · filter_upwards [hfacts'] with i hi u _
      exact ⟨by positivity, (hfacts i hi).2.2.2.2.2.2.2.2.1 j u⟩
  · refine tendsto_sqrt_setIntegral_mul_sqrt_setIntegral_edgeRegion hs (hH j) hN hm
      (fun i ↦ hSm i 2) (Eventually.of_forall fun i u hu ↦ ⟨hu.1.le, hu.2⟩) (Cr := Cr) ?_ ?_
    · filter_upwards [hfacts'] with i hi u _
      exact ⟨by positivity, (hfacts i hi).2.2.2.2.2.2.1 j u⟩
    · filter_upwards [hfacts'] with i hi u _
      exact ⟨by positivity, (hfacts i hi).2.2.2.2.2.2.2.2.1 j u⟩
  · refine tendsto_sqrt_setIntegral_mul_sqrt_setIntegral_upperRegion hs (hH j) hN hm hm0
      (fun i ↦ hSm i 3) (Eventually.of_forall fun i u hu ↦ le_of_lt hu) (Cr := Cr) ?_ ?_
    · filter_upwards [hfacts'] with i hi u _
      exact ⟨by positivity, (hfacts i hi).2.2.2.2.2.2.1 j u⟩
    · filter_upwards [hfacts'] with i hi u _
      exact ⟨by positivity, (hfacts i hi).2.2.2.2.2.2.2.2.1 j u⟩

end PolarGeneral

end RiemannMasullo
