module

public import RiemannMasullo.Ch12_TraceGeometric.Sec4_WeightedProjectionDefectLimit
import RiemannMasullo.ForMathlib.Analysis.SpecialFunctions.MaskedTranslateEnergy
import RiemannMasullo.Ch12_TraceGeometric.Sec4_DefectRowColumnBounds
import RiemannMasullo.Ch12_TraceGeometric.Sec4_ReflectedAdjoint
import RiemannMasullo.Ch12_TraceGeometric.Sec4_SmoothPolarTraceEstimate
import RiemannMasullo.Ch12_TraceGeometric.Sec4_SmoothReflectedPolarShell
import RiemannMasullo.Ch12_TraceGeometric.Sec4_LevelPolarTransport
import RiemannMasullo.Ch12_TraceGeometric.Sec4_ReflectedCompactProfiles
import RiemannMasullo.ForMathlib.Analysis.Distribution.SchwartzSpace.TranslationContinuity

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
open scoped BigOperators ContDiff ENNReal FourierTransform InnerProductSpace NNReal NumberField.AdeleRing
  SchwartzMap Topology

namespace RiemannMasullo

section PolarGeneral

/-- Paper: Theorem 12.4.1.1, Step III, pp. 517–519. The polar-free projection defect as a full
projection defect. Let `J : E → F`, `L : F → E`, `Pₛ` on `E` and `P₀`, `Q₀` on `F`, and a nuclear
`A` on `F`, with `Q₀ J Pₛ = J Pₛ` and `A (P₀ - Q₀) = 0`. Then
`tr ((J Pₛ - P₀ J) L A) = tr ((J Pₛ - J) L (A Q₀))`. The proof:
`Q₀ (J Pₛ - J) = (J Pₛ - P₀ J) + (P₀ - Q₀) J`, and the trace of `(P₀ - Q₀) J L A` is the trace of
`J L A (P₀ - Q₀) = 0` (`spectralRestriction_cyclic`). It is used with `Q₀ = 1 - |u₀⟩⟨u₀|` for the
unit vector `u₀` of the order-zero polar line. -/
theorem hilbertTrace_polarDefect_eq_comp_complement
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (J : E →L[ℂ] F) (Lm : F →L[ℂ] E) (Ps : E →L[ℂ] E) (P0 Q0 : F →L[ℂ] F)
    (A : nuclearEndomorphisms F) (hQ : ∀ f, Q0 (J (Ps f)) = J (Ps f))
    (hA : A.val * (P0 - Q0) = 0) :
    let D := (J.comp Ps - P0.comp J).comp Lm
    let D' := (J.comp Ps - J).comp Lm
    let A' : nuclearEndomorphisms F := ⟨A.val * Q0, mul_mem_nuclearEndomorphisms_right Q0 A⟩
    hilbertTrace ⟨D * A.val, mul_mem_nuclearEndomorphisms_left D A⟩ =
      hilbertTrace ⟨D' * A'.val, mul_mem_nuclearEndomorphisms_left D' A'⟩ := by
  intro D D' A'
  obtain ⟨tr, htr⟩ := hilbertTrace_linear (H := F)
  let X : nuclearEndomorphisms F := ⟨D' * A.val, mul_mem_nuclearEndomorphisms_left D' A⟩
  have h1 : (⟨D' * A'.val, mul_mem_nuclearEndomorphisms_left D' A'⟩ : nuclearEndomorphisms F) =
      ⟨X.val * Q0, mul_mem_nuclearEndomorphisms_right Q0 X⟩ := by
    apply Subtype.ext
    change D' * (A.val * Q0) = D' * A.val * Q0
    rw [mul_assoc]
  have hQD : Q0 * D' = D + (P0 - Q0) * (J.comp Lm) := by
    ext x
    have hx := hQ (Lm x)
    simp only [D, D', ContinuousLinearMap.mul_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply, map_sub, hx]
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

/-- Paper: Theorem 12.4.1.1, Step III, p. 517. The complement of the polar line kills the full band
modulo its polar part: let `K ≤ V` be closed subspaces with `V = K ⊔ (V ⊓ Kᗮ)`, `P_K` the projection
onto `K` and `Q = 1 - P_{V ⊓ Kᗮ}`. Then `(P_K - Q) f ∈ Vᗮ` for every `f`, and `Q k = k` for
`k ∈ K`. -/
theorem starProjection_sub_complementLine_mem_orthogonal
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (K V : Submodule ℂ H) [K.HasOrthogonalProjection] [(V ⊓ Kᗮ).HasOrthogonalProjection]
    (hV : V = K ⊔ (V ⊓ Kᗮ)) (f : H) :
    (K.starProjection - ((1 : H →L[ℂ] H) - (V ⊓ Kᗮ).starProjection)) f ∈ Vᗮ := by
  set Ln : Submodule ℂ H := V ⊓ Kᗮ
  have hLK : Ln ≤ Kᗮ := inf_le_right
  have hKL : K ≤ Lnᗮ := by
    intro k hk
    exact (Submodule.mem_orthogonal' _ _).mpr fun l hl ↦
      Submodule.inner_right_of_mem_orthogonal hk (hLK hl)
  have heq : (K.starProjection - ((1 : H →L[ℂ] H) - Ln.starProjection)) f =
      (K.starProjection f - f) + Ln.starProjection f := by
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply]
    abel
  suffices hmem : (K.starProjection - ((1 : H →L[ℂ] H) - Ln.starProjection)) f ∈ (K ⊔ Ln)ᗮ by
    rwa [← hV] at hmem
  rw [← Submodule.inf_orthogonal, heq]
  refine ⟨Kᗮ.add_mem (by
      rw [← neg_sub]
      exact Kᗮ.neg_mem (K.sub_starProjection_mem_orthogonal f))
    (hLK (Ln.starProjection_apply_mem f)), ?_⟩
  have h1 : K.starProjection f ∈ Lnᗮ := hKL (K.starProjection_apply_mem f)
  have h2 : Ln.starProjection f - f ∈ Lnᗮ := by
    rw [← neg_sub]
    exact Lnᗮ.neg_mem (Ln.sub_starProjection_mem_orthogonal f)
  have h3 := Lnᗮ.add_mem h1 h2
  rwa [show K.starProjection f + (Ln.starProjection f - f) =
    K.starProjection f - f + Ln.starProjection f by abel] at h3

/-- `√(x + y) ≤ √x + √y`. -/
theorem sqrt_add_le_sqrt_add_sqrt_of_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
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
    exact sqrt_add_le_sqrt_add_sqrt_of_nonneg (by positivity) hf₂0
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

section WindowScale

/-- `√x / x → 0`. -/
theorem tendsto_sqrt_div_self_atTop : Tendsto (fun x : ℝ ↦ √x / x) atTop (𝓝 0) := by
  have h : Tendsto (fun x : ℝ ↦ (√x)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop)
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hs : 0 < √x := Real.sqrt_pos.mpr hx
  rw [eq_div_iff hx.ne']
  field_simp
  nlinarith [Real.sq_sqrt hx.le, Real.mul_self_sqrt hx.le]

/-- `(1 + x²)^{s/2} e^{-√x} → 0`: the exponential in `√x` beats every power of `x`. -/
theorem tendsto_one_add_sq_rpow_mul_exp_neg_sqrt {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun x : ℝ ↦ (1 + x ^ 2) ^ (s / 2) * Real.exp (-√x)) atTop (𝓝 0) := by
  set n : ℕ := ⌈2 * s⌉₊
  have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp Real.tendsto_sqrt_atTop).const_mul
    (2 ^ (s / 2))
  rw [mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun x ↦ by positivity) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hy : 1 ≤ √x := Real.one_le_sqrt.mpr hx
  have hx0 : 0 ≤ x := by linarith
  have hsq : √x ^ 2 = x := Real.sq_sqrt hx0
  simp only [Function.comp_apply]
  have h1 : (1 + x ^ 2) ^ (s / 2) ≤ (2 * x ^ 2) ^ (s / 2) :=
    Real.rpow_le_rpow (by positivity) (by nlinarith) (by positivity)
  have h2 : (2 * x ^ 2) ^ (s / 2) = 2 ^ (s / 2) * √x ^ (2 * s) := by
    have hx4 : x ^ 2 = √x ^ (4 : ℕ) := by
      rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, hsq]
    rw [Real.mul_rpow (by norm_num) (by positivity), hx4, ← Real.rpow_natCast,
      ← Real.rpow_mul (Real.sqrt_nonneg x)]
    congr 2
    push_cast
    ring
  have h3 : √x ^ (2 * s) ≤ √x ^ n := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hy (Nat.le_ceil _)
  calc (1 + x ^ 2) ^ (s / 2) * Real.exp (-√x) ≤ 2 ^ (s / 2) * √x ^ n * Real.exp (-√x) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        calc (1 + x ^ 2) ^ (s / 2) ≤ (2 * x ^ 2) ^ (s / 2) := h1
          _ = 2 ^ (s / 2) * √x ^ (2 * s) := h2
          _ ≤ 2 ^ (s / 2) * √x ^ n := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = 2 ^ (s / 2) * (√x ^ n * Real.exp (-√x)) := by ring

/-- Peetre's inequality for the weighted norm of a profile concentrated near `a`:
`∫ (1 + t²)^{s/2} ‖g‖² ≤ 2^{s/2} (1 + a²)^{s/2} ∫ (1 + (t - a)²)^{(s+2)/2} ‖g‖²`. -/
theorem integral_weight_le_peetre_moment {s : ℝ} (hs : 0 ≤ s) {g : ℝ → ℂ}
    (hg : AEStronglyMeasurable g volume) (a : ℝ)
    (hi : Integrable fun t ↦ (1 + (t - a) ^ 2) ^ ((s + 2) / 2) * ‖g t‖ ^ 2) :
    ∫ t, (1 + t ^ 2) ^ (s / 2) * ‖g t‖ ^ 2 ≤
      2 ^ (s / 2) * (1 + a ^ 2) ^ (s / 2) *
        ∫ t, (1 + (t - a) ^ 2) ^ ((s + 2) / 2) * ‖g t‖ ^ 2 := by
  have hpt (t : ℝ) : (1 + t ^ 2) ^ (s / 2) * ‖g t‖ ^ 2 ≤
      2 ^ (s / 2) * (1 + a ^ 2) ^ (s / 2) * ((1 + (t - a) ^ 2) ^ ((s + 2) / 2) * ‖g t‖ ^ 2) := by
    have h1 := rpow_one_add_sq_le_peetre hs t a
    have h2 : (1 + (t - a) ^ 2) ^ (s / 2) ≤ (1 + (t - a) ^ 2) ^ ((s + 2) / 2) :=
      Real.rpow_le_rpow_of_exponent_le (by nlinarith [sq_nonneg (t - a)]) (by linarith)
    calc (1 + t ^ 2) ^ (s / 2) * ‖g t‖ ^ 2
        ≤ 2 ^ (s / 2) * (1 + a ^ 2) ^ (s / 2) * (1 + (t - a) ^ 2) ^ ((s + 2) / 2) * ‖g t‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_right (h1.trans ?_) (by positivity)
          exact mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by ring
  have hdom : Integrable fun t ↦
      2 ^ (s / 2) * (1 + a ^ 2) ^ (s / 2) * ((1 + (t - a) ^ 2) ^ ((s + 2) / 2) * ‖g t‖ ^ 2) :=
    hi.const_mul _
  rw [← integral_const_mul]
  exact integral_mono_of_nonneg (Eventually.of_forall fun t ↦ by positivity) hdom
    (Eventually.of_forall hpt)

end WindowScale

section PolarTatePhase

set_option quotPrecheck false

variable {F : Type*} [Field F] [NumberField F]
variable {S : Finset (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F))}

local notation "Jₛ" => SIdeleQuotient F S
local notation "circleToComplex" => (⟨Circle.coeHom, continuous_subtype_val⟩ : Circle →ₜ* ℂ)
local notation "chartₛ(" χ ")" =>
  quasiCharacterNormTwist (G := Jₛ) (sIdeleQuotientNorm F S)
    (isProperMap_sIdeleQuotientNorm F S).continuous ((circleToComplex).comp χ)
local notation "phase(" χ ")" => fun ξ : ℝ ↦
  sLocalRhoFactor (chartₛ(χ) ((1 / 2 : ℂ) - ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I))

/-- The squared norm of an element of `L²(μ)` is the integral of its squared pointwise norm. -/
private theorem sq_norm_Lp_two_eq_integral_polar {X : Type*} [MeasurableSpace X]
    {μ : Measure X} (f : Lp ℂ 2 μ) : ‖f‖ ^ 2 = ∫ u, ‖f u‖ ^ 2 ∂μ := by
  rw [@norm_sq_eq_re_inner ℂ, MeasureTheory.L2.inner_def, ← integral_re (L2.integrable_inner f f)]
  exact integral_congr_ae (Eventually.of_forall fun u ↦ inner_self_eq_norm_sq (𝕜 := ℂ) (f u))

/-- A function with an `L²` norm bound `C ≠ ⊤` has square integrable norm, and the integral of
the square is at most `C.toReal ^ 2`. -/
private theorem integrable_sq_norm_and_integral_le_of_eLpNorm_le_polar {X : Type*}
    [MeasurableSpace X] {μ : Measure X} {f : X → ℂ} (hf : AEStronglyMeasurable f μ) {C : ℝ≥0∞}
    (hC : C ≠ ⊤) (hle : eLpNorm f 2 μ ≤ C) :
    Integrable (fun x ↦ ‖f x‖ ^ 2) μ ∧ ∫ x, ‖f x‖ ^ 2 ∂μ ≤ C.toReal ^ 2 := by
  have hmem : MemLp f 2 μ := hle.trans_lt hC.lt_top
  refine ⟨(memLp_two_iff_integrable_sq_norm hf).mp hmem, ?_⟩
  have h1 : ‖hmem.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
    rw [sq_norm_Lp_two_eq_integral_polar]
    refine integral_congr_ae ?_
    filter_upwards [hmem.coeFn_toLp] with x hx
    rw [hx]
  rw [← h1, Lp.norm_toLp]
  have h2 : (eLpNorm f 2 μ).toReal ≤ C.toReal := ENNReal.toReal_mono hC hle
  exact pow_le_pow_left₀ ENNReal.toReal_nonneg h2 2

/-- Paper: Theorem 12.4.1.1, pp. 515–519. The reflected coordinates of the local trace.
Peetre moments of `U* φ` from `L¹` bounds. Fix `U` as in `reflected_symm_ae_eq_fourierInv` and
`s : ℝ`, and let `K = ⌈(s+2)/2⌉`. There is `C ≥ 0` such that for every centre `u`, every `D`
and every square-integrable `φ` whose recentred moments `y ^ i φ(y + u)`, `i ≤ K`, are integrable
and differentiable with integrable derivatives and
`∫ ‖y ^ i φ(y + u)‖ + ∫ ‖(y ^ i φ(· + u))'‖ ≤ D`,
`∫ (1 + (t - u)²)^{(s+2)/2} ‖U* φ (t)‖² dt ≤ C D²`, the integrand being integrable. This is
`reflected_symm_row_exists_integral_peetre_mul_sq_norm_le` with the row replaced by any profile
with explicit `L¹` bounds. -/
theorem reflected_symm_exists_integral_peetre_mul_sq_norm_le_of_bounds (χ : PontryaginDual Jₛ)
    (U : Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ))
    (hU : ∀ v, ((𝓕 (U v) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume]
      fun ξ ↦ star (phase(χ) ξ) * ((𝓕 v : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ)
    (s : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ (u D : ℝ) (φ : ℝ → ℂ) (hφ : MemLp φ 2 volume),
      (∀ i ≤ ⌈(s + 2) / 2⌉₊, Integrable (fun y : ℝ ↦ y ^ i • φ (y + u))) →
      (∀ i ≤ ⌈(s + 2) / 2⌉₊, Differentiable ℝ (fun y : ℝ ↦ y ^ i • φ (y + u))) →
      (∀ i ≤ ⌈(s + 2) / 2⌉₊, Integrable (deriv (fun y : ℝ ↦ y ^ i • φ (y + u)))) →
      (∀ i ≤ ⌈(s + 2) / 2⌉₊, (∫ y, ‖y ^ i • φ (y + u)‖) +
        ∫ y, ‖deriv (fun y : ℝ ↦ y ^ i • φ (y + u)) y‖ ≤ D) →
      Integrable (fun t ↦ (1 + (t - u) ^ 2) ^ ((s + 2) / 2) *
          ‖((U.symm (hφ.toLp φ) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) t‖ ^ 2) ∧
        ∫ t, (1 + (t - u) ^ 2) ^ ((s + 2) / 2) *
          ‖((U.symm (hφ.toLp φ) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) t‖ ^ 2 ≤ C * D ^ 2 := by
  set K : ℕ := ⌈(s + 2) / 2⌉₊
  obtain ⟨B₀, hB₀, h₀⟩ := reflected_symm_exists_eLpNorm_centred_pow_mul_le χ U hU 0
  obtain ⟨B₁, hB₁, h₁⟩ := reflected_symm_exists_eLpNorm_centred_pow_mul_le χ U hU K
  refine ⟨2 ^ (K - 1) * (B₀.toReal ^ 2 + (B₁.toReal * (K + 1)) ^ 2), by positivity,
    fun u D φ hφ hi hd hd' hbd ↦ ?_⟩
  have hD : 0 ≤ D := (by positivity : (0 : ℝ) ≤ (∫ y, ‖y ^ 0 • φ (y + u)‖) +
    ∫ y, ‖deriv (fun y : ℝ ↦ y ^ 0 • φ (y + u)) y‖).trans (hbd 0 (Nat.zero_le _))
  -- The sums of the `L¹` bounds.
  have hsum (j : ℕ) (hj : j ≤ K) :
      ∑ i ∈ Finset.range (j + 1), ENNReal.ofReal
        ((∫ y, ‖y ^ i • φ (y + u)‖) + ∫ y, ‖deriv (fun y : ℝ ↦ y ^ i • φ (y + u)) y‖) ≤
      ENNReal.ofReal ((j + 1) * D) := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc ∑ i ∈ Finset.range (j + 1),
          ((∫ y, ‖y ^ i • φ (y + u)‖) + ∫ y, ‖deriv (fun y : ℝ ↦ y ^ i • φ (y + u)) y‖)
        ≤ ∑ _i ∈ Finset.range (j + 1), D :=
          Finset.sum_le_sum fun i hi' ↦ hbd i ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hi')).trans hj)
      _ = (j + 1) * D := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  have hE (j : ℕ) (hj : j ≤ K) (B : ℝ≥0∞) (hB : B ≠ ⊤)
      (hmomj : eLpNorm (fun t : ℝ ↦ ((2 * Real.pi * (t - u) : ℝ) : ℂ) ^ j *
          ((U.symm (hφ.toLp φ) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) t) 2 volume ≤
        B * ∑ i ∈ Finset.range (j + 1), ENNReal.ofReal
          ((∫ y, ‖y ^ i • φ (y + u)‖) + ∫ y, ‖deriv (fun y : ℝ ↦ y ^ i • φ (y + u)) y‖)) :
      eLpNorm (fun t : ℝ ↦ ((2 * Real.pi * (t - u) : ℝ) : ℂ) ^ j *
          ((U.symm (hφ.toLp φ) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) t) 2 volume ≤
        ENNReal.ofReal (B.toReal * ((j + 1) * D)) := by
    refine hmomj.trans ?_
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hB]
    exact mul_le_mul_of_nonneg_left (hsum j hj) (zero_le (a := B))
  set g : ℝ → ℂ := ((U.symm (hφ.toLp φ) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) with hg_def
  have hg : AEStronglyMeasurable g volume := Lp.aestronglyMeasurable _
  let x (t : ℝ) : ℝ := 2 * Real.pi * (t - u)
  have hm (j : ℕ) : AEStronglyMeasurable (fun t : ℝ ↦ ((x t : ℝ) : ℂ) ^ j * g t) volume :=
    (Continuous.aestronglyMeasurable (by fun_prop)).mul hg
  have hE₀ := hE 0 (Nat.zero_le _) B₀ hB₀ (h₀ u φ hφ (fun i hi' ↦ hi i (by omega))
    (fun i hi' ↦ hd i (by omega)) (fun i hi' ↦ hd' i (by omega)))
  have hE₁ := hE K le_rfl B₁ hB₁ (h₁ u φ hφ (fun i hi' ↦ hi i hi')
    (fun i hi' ↦ hd i hi') (fun i hi' ↦ hd' i hi'))
  obtain ⟨hi₀, hI₀⟩ := integrable_sq_norm_and_integral_le_of_eLpNorm_le_polar (hm 0)
    ENNReal.ofReal_ne_top hE₀
  obtain ⟨hi₁, hI₁⟩ := integrable_sq_norm_and_integral_le_of_eLpNorm_le_polar (hm K)
    ENNReal.ofReal_ne_top hE₁
  rw [ENNReal.toReal_ofReal (by positivity)] at hI₀ hI₁
  have hpt (t : ℝ) : (1 + (t - u) ^ 2) ^ ((s + 2) / 2) * ‖g t‖ ^ 2 ≤
      2 ^ (K - 1) * (‖((x t : ℝ) : ℂ) ^ 0 * g t‖ ^ 2 + ‖((x t : ℝ) : ℂ) ^ K * g t‖ ^ 2) := by
    have hpi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    have hx2 : (t - u) ^ 2 ≤ x t ^ 2 := by
      have : x t ^ 2 = (2 * Real.pi) ^ 2 * (t - u) ^ 2 := by simp only [x]; ring
      rw [this]
      exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ hpi)
    have hbase : (1 : ℝ) ≤ 1 + (t - u) ^ 2 := by nlinarith [sq_nonneg (t - u)]
    have h1 : (1 + (t - u) ^ 2) ^ ((s + 2) / 2) ≤ (1 + x t ^ 2) ^ K := by
      calc (1 + (t - u) ^ 2) ^ ((s + 2) / 2) ≤ (1 + (t - u) ^ 2) ^ (K : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hbase (Nat.le_ceil _)
        _ = (1 + (t - u) ^ 2) ^ K := Real.rpow_natCast _ _
        _ ≤ (1 + x t ^ 2) ^ K := pow_le_pow_left₀ (by positivity) (by linarith) K
    have h2 : (1 + x t ^ 2) ^ K ≤ 2 ^ (K - 1) * (1 ^ K + (x t ^ 2) ^ K) :=
      add_pow_le zero_le_one (sq_nonneg _) K
    have h3 : ‖((x t : ℝ) : ℂ) ^ K * g t‖ ^ 2 = (x t ^ 2) ^ K * ‖g t‖ ^ 2 := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, mul_pow, ← pow_mul,
        ← pow_mul, mul_comm K 2, pow_mul, sq_abs, ← pow_mul]
    rw [h3, pow_zero, one_mul]
    calc (1 + (t - u) ^ 2) ^ ((s + 2) / 2) * ‖g t‖ ^ 2
        ≤ (2 ^ (K - 1) * (1 ^ K + (x t ^ 2) ^ K)) * ‖g t‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (h1.trans h2) (by positivity)
      _ = _ := by rw [one_pow]; ring
  have hdom : Integrable fun t ↦
      2 ^ (K - 1) * (‖((x t : ℝ) : ℂ) ^ 0 * g t‖ ^ 2 + ‖((x t : ℝ) : ℂ) ^ K * g t‖ ^ 2) :=
    (hi₀.add hi₁).const_mul _
  have hmeas : AEStronglyMeasurable (fun t ↦ (1 + (t - u) ^ 2) ^ ((s + 2) / 2) * ‖g t‖ ^ 2)
      volume :=
    (Measurable.aestronglyMeasurable (by fun_prop)).mul (hg.norm.pow 2)
  have hint : Integrable (fun t ↦ (1 + (t - u) ^ 2) ^ ((s + 2) / 2) * ‖g t‖ ^ 2) :=
    hdom.mono' hmeas (Eventually.of_forall fun t ↦ by
      rw [Real.norm_of_nonneg (by positivity)]
      exact hpt t)
  refine ⟨hint, (integral_mono hint hdom hpt).trans ?_⟩
  rw [integral_const_mul, integral_add hi₀ hi₁]
  calc 2 ^ (K - 1) * ((∫ t, ‖((x t : ℝ) : ℂ) ^ 0 * g t‖ ^ 2) +
        ∫ t, ‖((x t : ℝ) : ℂ) ^ K * g t‖ ^ 2)
      ≤ 2 ^ (K - 1) * ((B₀.toReal * (((0 : ℕ) + 1 : ℝ) * D)) ^ 2 +
          (B₁.toReal * (((K : ℕ) + 1 : ℝ) * D)) ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add hI₀ hI₁) (by positivity)
    _ = 2 ^ (K - 1) * (B₀.toReal ^ 2 + (B₁.toReal * (K + 1)) ^ 2) * D ^ 2 := by push_cast; ring

end PolarTatePhase

section HalflineApproximants

/-- The smooth cutoff `β(n z) (1 - β(z - n))`, `β = Real.smoothTransition`: zero for `z ≤ 0` and
for `z ≥ n + 1`, one on `[1/n, n]`. -/
private def halflineCut (n z : ℝ) : ℝ :=
  Real.smoothTransition (n * z) * (1 - Real.smoothTransition (z - n))

private theorem halflineCut_nonneg (n z : ℝ) : 0 ≤ halflineCut n z :=
  mul_nonneg (Real.smoothTransition.nonneg _) (sub_nonneg.mpr (Real.smoothTransition.le_one _))

private theorem halflineCut_le_one (n z : ℝ) : halflineCut n z ≤ 1 := by
  unfold halflineCut
  have h1 := Real.smoothTransition.le_one (n * z)
  have h2 := Real.smoothTransition.nonneg (z - n)
  have h3 := Real.smoothTransition.nonneg (n * z)
  have h4 := Real.smoothTransition.le_one (z - n)
  nlinarith

private theorem halflineCut_of_nonpos {n z : ℝ} (hn : 0 ≤ n) (hz : z ≤ 0) :
    halflineCut n z = 0 := by
  unfold halflineCut
  rw [Real.smoothTransition.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hn hz), zero_mul]

private theorem halflineCut_of_le {n z : ℝ} (hz : n + 1 ≤ z) : halflineCut n z = 0 := by
  unfold halflineCut
  rw [Real.smoothTransition.one_of_one_le (show (1 : ℝ) ≤ z - n by linarith), sub_self, mul_zero]

private theorem halflineCut_eq_one {n z : ℝ} (h1 : 1 ≤ n * z) (h2 : z ≤ n) :
    halflineCut n z = 1 := by
  unfold halflineCut
  rw [Real.smoothTransition.one_of_one_le h1, Real.smoothTransition.zero_of_nonpos (by linarith),
    sub_zero, one_mul]

private theorem contDiff_smoothTransition_comp_mul (n : ℝ) :
    ContDiff ℝ (∞ : ℕ∞ω) (fun z : ℝ ↦ Real.smoothTransition (n * z)) :=
  (Real.smoothTransition.contDiff (n := ⊤)).comp (contDiff_const.mul contDiff_id)

private theorem contDiff_smoothTransition_comp_sub (n : ℝ) :
    ContDiff ℝ (∞ : ℕ∞ω) (fun z : ℝ ↦ Real.smoothTransition (z - n)) :=
  (Real.smoothTransition.contDiff (n := ⊤)).comp (contDiff_id.sub contDiff_const)

private theorem contDiff_halflineCut (n : ℝ) : ContDiff ℝ (∞ : ℕ∞ω) (halflineCut n) :=
  (contDiff_smoothTransition_comp_mul n).mul
    (contDiff_const.sub (contDiff_smoothTransition_comp_sub n))

/-- For every `z > 0` the cutoff is eventually one. -/
private theorem eventually_halflineCut_eq_one {z : ℝ} (hz : 0 < z) :
    ∀ᶠ n : ℕ in atTop, halflineCut n z = 1 := by
  filter_upwards [eventually_ge_atTop ⌈max z⁻¹ z⌉₊] with n hn
  have hn' : max z⁻¹ z ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hn)
  refine halflineCut_eq_one ?_ ((le_max_right _ _).trans hn')
  have h := (le_max_left z⁻¹ z).trans hn'
  rw [inv_le_iff_one_le_mul₀' hz] at h
  linarith [mul_comm (n : ℝ) z]

/-- The mass `∫ e^{-z} β(n z) (1 - β(z - n)) dz` of the cutoff profile. -/
private def halflineMass (n : ℝ) : ℝ := ∫ z, Real.exp (-z) * halflineCut n z

private theorem integrable_exp_neg_indicator_Ioi :
    Integrable ((Ioi (0 : ℝ)).indicator fun z ↦ Real.exp (-z)) :=
  (integrableOn_exp_neg_Ioi 0).integrable_indicator measurableSet_Ioi

private theorem integral_exp_neg_indicator_Ioi :
    ∫ z, (Ioi (0 : ℝ)).indicator (fun z ↦ Real.exp (-z)) z = 1 := by
  rw [integral_indicator measurableSet_Ioi, integral_exp_neg_Ioi_zero]

private theorem exp_neg_mul_halflineCut_le {n : ℝ} (hn : 0 ≤ n) (z : ℝ) :
    Real.exp (-z) * halflineCut n z ≤ (Ioi (0 : ℝ)).indicator (fun z ↦ Real.exp (-z)) z := by
  by_cases hz : 0 < z
  · rw [indicator_of_mem (show z ∈ Ioi (0 : ℝ) from hz)]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (halflineCut_le_one n z)
  · rw [halflineCut_of_nonpos hn (not_lt.mp hz), mul_zero]
    exact indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) z

private theorem tendsto_halflineMass :
    Tendsto (fun n : ℕ ↦ halflineMass n) atTop (𝓝 1) := by
  rw [← integral_exp_neg_indicator_Ioi]
  refine tendsto_integral_of_dominated_convergence _
    (fun n ↦ (Real.continuous_exp.comp continuous_neg).mul
      (contDiff_halflineCut n).continuous |>.aestronglyMeasurable)
    integrable_exp_neg_indicator_Ioi (fun n ↦ Eventually.of_forall fun z ↦ ?_)
    (Eventually.of_forall fun z ↦ ?_)
  · rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (halflineCut_nonneg _ _))]
    exact exp_neg_mul_halflineCut_le (Nat.cast_nonneg n) z
  · by_cases hz : 0 < z
    · rw [indicator_of_mem (show z ∈ Ioi (0 : ℝ) from hz)]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_halflineCut_eq_one hz] with n hn
      rw [hn, mul_one]
    · rw [indicator_of_notMem (show z ∉ Ioi (0 : ℝ) from hz)]
      refine tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ ?_)
      change 0 = Real.exp (-z) * halflineCut n z
      rw [halflineCut_of_nonpos (Nat.cast_nonneg n) (not_lt.mp hz), mul_zero]

/-- The half-line exponential `1_{[0, ∞)}(z) e^{-z/2}`. -/
private def halflineExp (z : ℝ) : ℝ := (Ici (0 : ℝ)).indicator (fun z ↦ Real.exp (-z / 2)) z

private theorem tendsto_integral_sq_halflineExp_sub :
    Tendsto (fun n : ℕ ↦ ∫ z, (halflineExp z -
      halflineCut n z * Real.exp (-z / 2) / halflineMass n) ^ 2) atTop (𝓝 0) := by
  have hm : ∀ᶠ n : ℕ in atTop, 1 / 2 ≤ halflineMass n :=
    tendsto_halflineMass.eventually (le_mem_nhds (by norm_num))
  let bound : ℝ → ℝ := fun z ↦ 9 * (Ioi (0 : ℝ)).indicator (fun z ↦ Real.exp (-z)) z
  have hbound : Integrable bound := integrable_exp_neg_indicator_Ioi.const_mul 9
  have hmeasE : Measurable halflineExp :=
    (Real.continuous_exp.comp (continuous_neg.div_const 2)).measurable.indicator measurableSet_Ici
  have h0 : ∀ᵐ z : ℝ ∂volume, z ∉ ({0} : Set ℝ) :=
    measure_eq_zero_iff_ae_notMem.1 (measure_singleton 0)
  rw [show (0 : ℝ) = ∫ _z : ℝ, (0 : ℝ) by simp]
  refine tendsto_integral_filter_of_dominated_convergence bound
    (Eventually.of_forall fun n ↦ ?_) ?_ hbound ?_
  · exact ((hmeasE.sub (((contDiff_halflineCut n).continuous.mul
      (Real.continuous_exp.comp (continuous_neg.div_const 2))).div_const _).measurable).pow_const
      2).aestronglyMeasurable
  · filter_upwards [hm] with n hn
    filter_upwards [h0] with z hz0
    have hc0 := halflineCut_nonneg n z
    have hc1 := halflineCut_le_one n z
    have hmpos : 0 < halflineMass n := by linarith
    by_cases hz : 0 < z
    · simp only [bound, halflineExp, indicator_of_mem (show z ∈ Ioi (0 : ℝ) from hz),
        indicator_of_mem (show z ∈ Ici (0 : ℝ) from hz.le)]
      have he : Real.exp (-z) = Real.exp (-z / 2) * Real.exp (-z / 2) := by
        rw [← Real.exp_add]; ring_nf
      have hq : halflineCut n z / halflineMass n ≤ 2 := by
        rw [div_le_iff₀ hmpos]; linarith
      have hq0 : 0 ≤ halflineCut n z / halflineMass n := div_nonneg hc0 hmpos.le
      have hE := (Real.exp_pos (-z / 2)).le
      rw [Real.norm_eq_abs, abs_pow, he, show halflineCut n z * Real.exp (-z / 2) / halflineMass n =
        (halflineCut n z / halflineMass n) * Real.exp (-z / 2) by ring]
      have habs : |Real.exp (-z / 2) - halflineCut n z / halflineMass n * Real.exp (-z / 2)| ≤
          3 * Real.exp (-z / 2) := by
        rw [abs_le]; constructor <;> nlinarith
      calc |Real.exp (-z / 2) - halflineCut n z / halflineMass n * Real.exp (-z / 2)| ^ 2
          ≤ (3 * Real.exp (-z / 2)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
        _ = 9 * (Real.exp (-z / 2) * Real.exp (-z / 2)) := by ring
    · have hzn : z < 0 := lt_of_le_of_ne (not_lt.mp hz) (fun h ↦ hz0 (by simp [h]))
      simp only [halflineExp, indicator_of_notMem (show z ∉ Ici (0 : ℝ) from not_le.mpr hzn),
        halflineCut_of_nonpos (Nat.cast_nonneg n) hzn.le, zero_mul, zero_div, sub_zero]
      have hb0 : 0 ≤ bound z :=
        mul_nonneg (by norm_num) (indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) z)
      simpa using hb0
  · filter_upwards [h0] with z hz0
    by_cases hz : 0 < z
    · simp only [halflineExp, indicator_of_mem (show z ∈ Ici (0 : ℝ) from hz.le)]
      have hcont : Tendsto (fun m : ℝ ↦ (Real.exp (-z / 2) - 1 * Real.exp (-z / 2) / m) ^ 2)
          (𝓝 1) (𝓝 0) := by
        have h := ((tendsto_const_nhds (x := Real.exp (-z / 2))).sub
          ((tendsto_const_nhds (x := 1 * Real.exp (-z / 2))).div (tendsto_id (x := 𝓝 (1 : ℝ)))
            one_ne_zero)).pow 2
        simpa using h
      refine (hcont.comp tendsto_halflineMass).congr' ?_
      filter_upwards [eventually_halflineCut_eq_one hz] with n hn
      simp only [Function.comp_apply, hn]
    · have hzn : z < 0 := lt_of_le_of_ne (not_lt.mp hz) (fun h ↦ hz0 (by simp [h]))
      refine tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ ?_)
      simp only [halflineExp, indicator_of_notMem (show z ∉ Ici (0 : ℝ) from not_le.mpr hzn),
        halflineCut_of_nonpos (Nat.cast_nonneg n) hzn.le, zero_mul, zero_div, sub_zero]
      norm_num

/-- `y^i e^{-y/2} ≤ 2^i i!` for `y ≥ 0`. -/
private theorem pow_mul_exp_neg_half_le {i : ℕ} {y : ℝ} (hy : 0 ≤ y) :
    y ^ i * Real.exp (-y / 2) ≤ 2 ^ i * i.factorial := by
  have h := Real.pow_div_factorial_le_exp (y / 2) (by linarith) i
  have hf : (0 : ℝ) < i.factorial := by exact_mod_cast Nat.factorial_pos i
  rw [div_le_iff₀ hf, div_pow] at h
  have h2 : y ^ i ≤ 2 ^ i * i.factorial * Real.exp (y / 2) := by
    have := mul_le_mul_of_nonneg_left h (show (0 : ℝ) ≤ 2 ^ i by positivity)
    rw [mul_div_cancel₀ _ (by positivity : (2 : ℝ) ^ i ≠ 0)] at this
    linarith
  calc y ^ i * Real.exp (-y / 2) ≤ 2 ^ i * i.factorial * Real.exp (y / 2) * Real.exp (-y / 2) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = 2 ^ i * i.factorial := by
        rw [mul_assoc, ← Real.exp_add, show y / 2 + -y / 2 = 0 by ring, Real.exp_zero, mul_one]

private theorem integrableOn_pow_mul_exp_neg_half (i : ℕ) :
    IntegrableOn (fun y : ℝ ↦ y ^ i * Real.exp (-y / 2)) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := (i : ℝ)) (p := 1) (b := 1 / 2)
    (by linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]) one_pos (by norm_num)
  refine h.congr_fun (fun y hy ↦ ?_) measurableSet_Ioi
  simp only [Real.rpow_natCast, Real.rpow_one]
  ring_nf

/-- The derivative of `β (n ·)` vanishes on `(-∞, 0]`, where `β (n ·)` attains its minimum. -/
private theorem deriv_smoothTransition_comp_mul_of_nonpos {n y : ℝ} (hn : 0 ≤ n) (hy : y ≤ 0) :
    deriv (fun z : ℝ ↦ Real.smoothTransition (n * z)) y = 0 := by
  have hmin : IsLocalMin (fun z : ℝ ↦ Real.smoothTransition (n * z)) y :=
    Eventually.of_forall fun z ↦ by
      simp only [Real.smoothTransition.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hn hy)]
      exact Real.smoothTransition.nonneg _
  exact hmin.deriv_eq_zero

/-- Smooth compactly supported approximants of the half-line exponential `1_{[0,∞)} e^{-y/2}`
in `L²` with exponential moment one and uniform `L¹` bounds on their polynomial moments and their
derivatives. -/
theorem exists_halflineExponential_smoothApproximants :
    ∃ D : ℕ → ℝ, ∀ ε : ℝ, 0 < ε → ∃ ρ : ℝ → ℝ,
      ContDiff ℝ (∞ : ℕ∞ω) ρ ∧ HasCompactSupport ρ ∧ (∀ y, y ≤ 0 → ρ y = 0) ∧
      (∫ y, Real.exp (-y / 2) * ρ y) = 1 ∧
      (∫ y, ((Ici (0 : ℝ)).indicator (fun y ↦ Real.exp (-y / 2)) y - ρ y) ^ 2) ≤ ε ∧
      ∀ i : ℕ, Integrable (fun y ↦ y ^ i * ρ y) ∧ Integrable (deriv fun y ↦ y ^ i * ρ y) ∧
        (∫ y, |y ^ i * ρ y|) + (∫ y, |deriv (fun y ↦ y ^ i * ρ y) y|) ≤ D i := by
  let P (i : ℕ) : ℝ := ∫ y in Ioi 0, y ^ i * Real.exp (-y / 2)
  let q (i : ℕ) (y : ℝ) : ℝ := i * y ^ (i - 1) * Real.exp (-y / 2) + y ^ i * Real.exp (-y / 2) / 2
  let Q (i : ℕ) : ℝ := ∫ y in Ioi 0, q i y
  refine ⟨fun i ↦ 2 * P i + 2 * (2 * (2 ^ i * i.factorial) + Q i), fun ε hε ↦ ?_⟩
  have hev : ∀ᶠ n : ℕ in atTop, 1 ≤ n ∧ 1 / 2 ≤ halflineMass n ∧
      ∫ z, (halflineExp z - halflineCut n z * Real.exp (-z / 2) / halflineMass n) ^ 2 ≤ ε :=
    (eventually_ge_atTop 1).and ((tendsto_halflineMass.eventually (le_mem_nhds (by norm_num))).and
      (tendsto_integral_sq_halflineExp_sub.eventually (ge_mem_nhds hε)))
  obtain ⟨n, hn1, hm, hL2⟩ := hev.exists
  set m := halflineMass n with hm_def
  have hmpos : 0 < m := by linarith
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  let ρ : ℝ → ℝ := fun y ↦ halflineCut n y * Real.exp (-y / 2) / m
  have hexpc : ContDiff ℝ (∞ : ℕ∞ω) (fun y : ℝ ↦ Real.exp (-y / 2)) :=
    Real.contDiff_exp.comp (contDiff_neg.div_const 2)
  have hρc : ContDiff ℝ (∞ : ℕ∞ω) ρ := ((contDiff_halflineCut n).mul hexpc).div_const m
  have hρ0 : ∀ y, y ≤ 0 → ρ y = 0 := fun y hy ↦ by
    simp only [ρ, halflineCut_of_nonpos hn0 hy, zero_mul, zero_div]
  have hρs : HasCompactSupport ρ := by
    refine HasCompactSupport.intro (isCompact_Icc (a := 0) (b := (n : ℝ) + 1)) fun y hy ↦ ?_
    simp only [mem_Icc, not_and_or, not_le] at hy
    rcases hy with hy | hy
    · exact hρ0 y hy.le
    · simp only [ρ, halflineCut_of_le hy.le, zero_mul, zero_div]
  refine ⟨ρ, hρc, hρs, hρ0, ?_, ?_, fun i ↦ ?_⟩
  · have h : (fun y ↦ Real.exp (-y / 2) * ρ y) = fun y ↦ Real.exp (-y) * halflineCut n y / m := by
      funext y
      simp only [ρ]
      rw [show Real.exp (-y) = Real.exp (-y / 2) * Real.exp (-y / 2) by
        rw [← Real.exp_add]; ring_nf]
      ring
    rw [h, integral_div]
    change halflineMass n / m = 1
    rw [← hm_def, div_self hmpos.ne']
  · simpa [halflineExp, ρ] using hL2
  -- The moments.
  let f : ℝ → ℝ := fun y ↦ y ^ i * ρ y
  have hfc : ContDiff ℝ (∞ : ℕ∞ω) f := (contDiff_id.pow i).mul hρc
  have hfs : HasCompactSupport f := hρs.mul_left
  have hfi : Integrable f := hfc.continuous.integrable_of_hasCompactSupport hfs
  have hfd : Continuous (deriv f) := hfc.continuous_deriv (by simp)
  have hfdi : Integrable (deriv f) := hfd.integrable_of_hasCompactSupport hfs.deriv
  refine ⟨hfi, hfdi, ?_⟩
  -- The integral of `|f|`.
  have hP : IntegrableOn (fun y : ℝ ↦ y ^ i * Real.exp (-y / 2)) (Ioi 0) :=
    integrableOn_pow_mul_exp_neg_half i
  have hPi : Integrable ((Ioi (0 : ℝ)).indicator fun y ↦ y ^ i * Real.exp (-y / 2)) :=
    hP.integrable_indicator measurableSet_Ioi
  have hf1 : ∫ y, |f y| ≤ 2 * P i := by
    have hle : ∀ y, |f y| ≤ 2 * (Ioi (0 : ℝ)).indicator (fun y ↦ y ^ i * Real.exp (-y / 2)) y := by
      intro y
      by_cases hy : 0 < y
      · rw [indicator_of_mem (show y ∈ Ioi (0 : ℝ) from hy)]
        simp only [f, ρ]
        have hc0 := halflineCut_nonneg n y
        have hc1 := halflineCut_le_one n y
        have hp0 : 0 ≤ y ^ i * Real.exp (-y / 2) := by positivity
        rw [abs_of_nonneg (by positivity)]
        rw [show y ^ i * (halflineCut n y * Real.exp (-y / 2) / m) =
          (halflineCut n y / m) * (y ^ i * Real.exp (-y / 2)) by ring]
        refine mul_le_mul_of_nonneg_right ?_ hp0
        rw [div_le_iff₀ hmpos]
        nlinarith
      · simp only [f, hρ0 y (not_lt.mp hy), mul_zero, abs_zero]
        exact mul_nonneg (by norm_num) (indicator_nonneg (fun y hy ↦ by
          have : 0 < y := hy
          positivity) y)
    calc ∫ y, |f y| ≤ ∫ y, 2 * (Ioi (0 : ℝ)).indicator
          (fun y ↦ y ^ i * Real.exp (-y / 2)) y :=
          integral_mono hfi.abs (hPi.const_mul 2) hle
      _ = 2 * P i := by rw [integral_const_mul, integral_indicator measurableSet_Ioi]
  -- The derivative.
  have hd1m : Monotone fun z : ℝ ↦ Real.smoothTransition (n * z) :=
    Real.smoothTransition.monotone.comp (monotone_id.const_mul hn0)
  have hd2m : Monotone fun z : ℝ ↦ Real.smoothTransition (z - n) :=
    Real.smoothTransition.monotone.comp fun a b hab ↦ sub_le_sub_right hab _
  have hd1i := integrable_deriv_of_monotone hd1m (m := 0) (M := 1)
    (fun _ ↦ Real.smoothTransition.nonneg _) (fun _ ↦ Real.smoothTransition.le_one _)
  have hd2i := integrable_deriv_of_monotone hd2m (m := 0) (M := 1)
    (fun _ ↦ Real.smoothTransition.nonneg _) (fun _ ↦ Real.smoothTransition.le_one _)
  have hd1b := integral_abs_deriv_le_of_monotone hd1m (m := 0) (M := 1)
    (fun _ ↦ Real.smoothTransition.nonneg _) (fun _ ↦ Real.smoothTransition.le_one _)
  have hd2b := integral_abs_deriv_le_of_monotone hd2m (m := 0) (M := 1)
    (fun _ ↦ Real.smoothTransition.nonneg _) (fun _ ↦ Real.smoothTransition.le_one _)
  have hqi : IntegrableOn (q i) (Ioi 0) := by
    have h1 : IntegrableOn (fun y : ℝ ↦ y ^ (i - 1) * Real.exp (-y / 2)) (Ioi 0) :=
      integrableOn_pow_mul_exp_neg_half (i - 1)
    refine IntegrableOn.congr_fun ((h1.const_mul (i : ℝ)).add (hP.div_const 2)) (fun y _ ↦ ?_)
      measurableSet_Ioi
    simp only [Pi.add_apply, q]
    ring
  have hQi : Integrable ((Ioi (0 : ℝ)).indicator (q i)) :=
    hqi.integrable_indicator measurableSet_Ioi
  set Si : ℝ := 2 ^ i * i.factorial
  have hderiv (y : ℝ) : |deriv f y| ≤ 2 * (Si * |deriv (fun z : ℝ ↦ Real.smoothTransition (n * z)) y| +
      Si * |deriv (fun z : ℝ ↦ Real.smoothTransition (z - n)) y| +
      (Ioi (0 : ℝ)).indicator (q i) y) := by
    have hβ1 : HasDerivAt (fun z : ℝ ↦ Real.smoothTransition (n * z))
        (deriv (fun z : ℝ ↦ Real.smoothTransition (n * z)) y) y :=
      ((contDiff_smoothTransition_comp_mul n).differentiable (by simp)).differentiableAt.hasDerivAt
    have hβ2 : HasDerivAt (fun z : ℝ ↦ Real.smoothTransition (z - n))
        (deriv (fun z : ℝ ↦ Real.smoothTransition (z - n)) y) y :=
      ((contDiff_smoothTransition_comp_sub n).differentiable (by simp)).differentiableAt.hasDerivAt
    have hcut : HasDerivAt (halflineCut n)
        (deriv (fun z : ℝ ↦ Real.smoothTransition (n * z)) y * (1 - Real.smoothTransition (y - n)) +
          Real.smoothTransition (n * y) * -deriv (fun z : ℝ ↦ Real.smoothTransition (z - n)) y) y :=
      hβ1.mul (hβ2.const_sub 1)
    have hexp : HasDerivAt (fun z : ℝ ↦ Real.exp (-z / 2)) (Real.exp (-y / 2) * (-1 / 2)) y :=
      ((hasDerivAt_neg y).div_const 2).exp
    have hf' := (hasDerivAt_pow i y).mul ((hcut.mul hexp).div_const m)
    rw [show deriv f y = _ from hf'.deriv]
    simp only [Pi.mul_apply]
    set d1 := deriv (fun z : ℝ ↦ Real.smoothTransition (n * z)) y
    set d2 := deriv (fun z : ℝ ↦ Real.smoothTransition (z - n)) y
    have hb1 := Real.smoothTransition.nonneg (n * y)
    have hb1' := Real.smoothTransition.le_one (n * y)
    have hb2 := Real.smoothTransition.nonneg (y - n)
    have hb2' := Real.smoothTransition.le_one (y - n)
    have hc0 := halflineCut_nonneg n y
    have hc1 := halflineCut_le_one n y
    have hE := (Real.exp_pos (-y / 2)).le
    have hm2 : 1 / m ≤ 2 := by rw [div_le_iff₀ hmpos]; linarith
    by_cases hy : 0 < y
    · rw [indicator_of_mem (show y ∈ Ioi (0 : ℝ) from hy)]
      have hS := pow_mul_exp_neg_half_le (i := i) hy.le
      have hp0 : 0 ≤ y ^ i * Real.exp (-y / 2) := by positivity
      have hyi : 0 ≤ (i : ℝ) * y ^ (i - 1) * Real.exp (-y / 2) := by positivity
      have hform : (i : ℝ) * y ^ (i - 1) * (halflineCut n y * Real.exp (-y / 2) / m) +
          y ^ i * (((d1 * (1 - Real.smoothTransition (y - n)) +
            Real.smoothTransition (n * y) * -d2) * Real.exp (-y / 2) +
            halflineCut n y * (Real.exp (-y / 2) * (-1 / 2))) / m) =
          (1 / m) * ((d1 * (1 - Real.smoothTransition (y - n)) -
            Real.smoothTransition (n * y) * d2) * (y ^ i * Real.exp (-y / 2)) +
            halflineCut n y * ((i : ℝ) * y ^ (i - 1) * Real.exp (-y / 2) -
              y ^ i * Real.exp (-y / 2) / 2)) := by
        ring
      rw [hform, abs_mul, abs_of_pos (by positivity : 0 < 1 / m)]
      refine mul_le_mul hm2 ?_ (abs_nonneg _) (by norm_num)
      have ht1 : |d1 * (1 - Real.smoothTransition (y - n)) * (y ^ i * Real.exp (-y / 2))| ≤
          Si * |d1| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - Real.smoothTransition (y - n)),
          abs_of_nonneg hp0]
        calc |d1| * (1 - Real.smoothTransition (y - n)) * (y ^ i * Real.exp (-y / 2))
            ≤ |d1| * 1 * Si :=
              mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)) hS hp0
                (by positivity)
          _ = Si * |d1| := by ring
      have ht2 : |Real.smoothTransition (n * y) * d2 * (y ^ i * Real.exp (-y / 2))| ≤ Si * |d2| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hb1, abs_of_nonneg hp0]
        calc Real.smoothTransition (n * y) * |d2| * (y ^ i * Real.exp (-y / 2))
            ≤ 1 * |d2| * Si :=
              mul_le_mul (mul_le_mul_of_nonneg_right hb1' (abs_nonneg _)) hS hp0 (by positivity)
          _ = Si * |d2| := by ring
      have ht3 : |halflineCut n y * ((i : ℝ) * y ^ (i - 1) * Real.exp (-y / 2) -
          y ^ i * Real.exp (-y / 2) / 2)| ≤ q i y := by
        rw [abs_mul, abs_of_nonneg hc0]
        have : |(i : ℝ) * y ^ (i - 1) * Real.exp (-y / 2) - y ^ i * Real.exp (-y / 2) / 2| ≤ q i y := by
          simp only [q]
          rw [abs_le]
          constructor <;> nlinarith
        nlinarith [abs_nonneg ((i : ℝ) * y ^ (i - 1) * Real.exp (-y / 2) -
          y ^ i * Real.exp (-y / 2) / 2)]
      calc |(d1 * (1 - Real.smoothTransition (y - n)) - Real.smoothTransition (n * y) * d2) *
            (y ^ i * Real.exp (-y / 2)) + halflineCut n y * ((i : ℝ) * y ^ (i - 1) *
              Real.exp (-y / 2) - y ^ i * Real.exp (-y / 2) / 2)|
          ≤ |d1 * (1 - Real.smoothTransition (y - n)) * (y ^ i * Real.exp (-y / 2))| +
            |Real.smoothTransition (n * y) * d2 * (y ^ i * Real.exp (-y / 2))| +
            |halflineCut n y * ((i : ℝ) * y ^ (i - 1) * Real.exp (-y / 2) -
              y ^ i * Real.exp (-y / 2) / 2)| := by
            rw [sub_mul]
            exact (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
        _ ≤ _ := by linarith
    · have hy' : y ≤ 0 := not_lt.mp hy
      rw [indicator_of_notMem (show y ∉ Ioi (0 : ℝ) from hy)]
      have hβy : Real.smoothTransition (n * y) = 0 :=
        Real.smoothTransition.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hn0 hy')
      rw [halflineCut_of_nonpos hn0 hy', hβy,
        show d1 = 0 from deriv_smoothTransition_comp_mul_of_nonpos hn0 hy']
      simp only [zero_mul, mul_zero, zero_add, neg_zero, mul_neg, add_zero, zero_div, abs_zero]
      positivity
  have hbi : Integrable fun y ↦ 2 * (Si * |deriv (fun z : ℝ ↦ Real.smoothTransition (n * z)) y| +
      Si * |deriv (fun z : ℝ ↦ Real.smoothTransition (z - n)) y| +
      (Ioi (0 : ℝ)).indicator (q i) y) :=
    (((hd1i.abs.const_mul Si).add (hd2i.abs.const_mul Si)).add hQi).const_mul 2
  have h2 : ∫ y, |deriv f y| ≤ 2 * (2 * Si + Q i) := by
    calc ∫ y, |deriv f y| ≤ ∫ y, 2 * (Si * |deriv (fun z : ℝ ↦ Real.smoothTransition (n * z)) y| +
          Si * |deriv (fun z : ℝ ↦ Real.smoothTransition (z - n)) y| +
          (Ioi (0 : ℝ)).indicator (q i) y) := integral_mono hfdi.abs hbi hderiv
      _ = 2 * (Si * (∫ y, |deriv (fun z : ℝ ↦ Real.smoothTransition (n * z)) y|) +
          Si * (∫ y, |deriv (fun z : ℝ ↦ Real.smoothTransition (z - n)) y|) + Q i) := by
          rw [integral_const_mul]
          congr 1
          rw [integral_add (f := fun y ↦ Si * |deriv (fun z : ℝ ↦ Real.smoothTransition (n * z)) y| +
              Si * |deriv (fun z : ℝ ↦ Real.smoothTransition (z - n)) y|)
              (g := (Ioi (0 : ℝ)).indicator (q i))
              ((hd1i.abs.const_mul Si).add (hd2i.abs.const_mul Si)) hQi,
            integral_add (f := fun y ↦ Si * |deriv (fun z : ℝ ↦ Real.smoothTransition (n * z)) y|)
              (g := fun y ↦ Si * |deriv (fun z : ℝ ↦ Real.smoothTransition (z - n)) y|)
              (hd1i.abs.const_mul Si) (hd2i.abs.const_mul Si),
            integral_const_mul, integral_const_mul, integral_indicator measurableSet_Ioi]
      _ ≤ 2 * (Si * 1 + Si * 1 + Q i) := by
          have hSi : 0 ≤ Si := by positivity
          have h1 := mul_le_mul_of_nonneg_left hd1b hSi
          have h2 := mul_le_mul_of_nonneg_left hd2b hSi
          linarith
      _ = 2 * (2 * Si + Q i) := by ring
  change (∫ y, |f y|) + (∫ y, |deriv f y|) ≤ 2 * P i + 2 * (2 * Si + Q i)
  linarith

end HalflineApproximants

section ReflectedApproximants

set_option quotPrecheck false

variable {F : Type*} [Field F] [NumberField F]
variable {S : Finset (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F))}

local notation "Jₛ" => SIdeleQuotient F S
local notation "circleToComplex" => (⟨Circle.coeHom, continuous_subtype_val⟩ : Circle →ₜ* ℂ)
local notation "chartₛ(" χ ")" =>
  quasiCharacterNormTwist (G := Jₛ) (sIdeleQuotientNorm F S)
    (isProperMap_sIdeleQuotientNorm F S).continuous ((circleToComplex).comp χ)
local notation "phase(" χ ")" => fun ξ : ℝ ↦
  sLocalRhoFactor (chartₛ(χ) ((1 / 2 : ℂ) - ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I))

/-- Paper: Theorem 12.4.1.1, Step III, pp. 517–519. Smooth compactly supported approximants of the
normalized half-line exponential `e_a` with uniformly bounded reflected Peetre moments. For `U` as
in `reflected_symm_ae_eq_fourierInv` and `s : ℝ` there is `C_ρ ≥ 0` such that for every `a` and
`ε > 0` there is a compactly supported Schwartz `ρ` supported in `[a, ∞)` with `⟪e_a, ρ⟫ = 1`,
`‖e_a - ρ‖² ≤ ε` and `∫ (1 + (t - a)²)^{(s+2)/2} ‖U* ρ (t)‖² dt ≤ C_ρ`. The approximant is the
translate by `a` of `exists_halflineExponential_smoothApproximants`, and the moment bound is
`reflected_symm_exists_integral_peetre_mul_sq_norm_le_of_bounds`. -/
theorem exists_halflineExponential_reflectedApproximants (χ : PontryaginDual Jₛ)
    (U : Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ))
    (hU : ∀ v, ((𝓕 (U v) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume]
      fun ξ ↦ star (phase(χ) ξ) * ((𝓕 v : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ)
    (s : ℝ) :
    ∃ Cρ, 0 ≤ Cρ ∧ ∀ (a ε : ℝ), 0 < ε → ∃ ρ : 𝓢(ℝ, ℂ), HasCompactSupport ρ ∧
      tsupport ρ ⊆ Ici a ∧ ⟪normalizedHalflineExponentialL2 a, ρ.toLp 2 (volume : Measure ℝ)⟫_ℂ = 1 ∧
      ‖normalizedHalflineExponentialL2 a - ρ.toLp 2 (volume : Measure ℝ)‖ ^ 2 ≤ ε ∧
      Integrable (fun t ↦ (1 + (t - a) ^ 2) ^ ((s + 2) / 2) *
        ‖(U.symm (ρ.toLp 2 (volume : Measure ℝ)) : ℝ → ℂ) t‖ ^ 2) ∧
      (∫ t, (1 + (t - a) ^ 2) ^ ((s + 2) / 2) * ‖(U.symm (ρ.toLp 2 (volume : Measure ℝ)) : ℝ → ℂ) t‖ ^ 2) ≤ Cρ := by
  obtain ⟨D, hD⟩ := exists_halflineExponential_smoothApproximants
  obtain ⟨Cm, hCm0, hmom⟩ := reflected_symm_exists_integral_peetre_mul_sq_norm_le_of_bounds χ U hU s
  set K : ℕ := ⌈(s + 2) / 2⌉₊
  set Dmax : ℝ := ∑ i ∈ Finset.range (K + 1), |D i|
  have hDmax (i : ℕ) (hi : i ≤ K) : D i ≤ Dmax :=
    (le_abs_self _).trans (Finset.single_le_sum (f := fun i ↦ |D i|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)))
  refine ⟨Cm * Dmax ^ 2, by positivity, fun a ε hε ↦ ?_⟩
  obtain ⟨ρ₀, hc, hcs, h0, h1, h2, hi⟩ := hD ε hε
  let ρf : ℝ → ℂ := fun y ↦ (ρ₀ (y - a) : ℂ)
  have hρfc : ContDiff ℝ (∞ : ℕ∞ω) ρf :=
    Complex.ofRealCLM.contDiff.comp (hc.comp (contDiff_id.sub contDiff_const))
  have hρfs : HasCompactSupport ρf := by
    have h : HasCompactSupport (fun y ↦ ρ₀ (y - a)) := by
      have hcomp : (fun y ↦ ρ₀ (y - a)) = ρ₀ ∘ Homeomorph.subRight a := rfl
      rw [hcomp]
      exact hcs.comp_homeomorph _
    exact h.comp_left Complex.ofReal_zero
  let ρ : 𝓢(ℝ, ℂ) := hρfs.toSchwartzMap hρfc
  have hρapp (y : ℝ) : ρ y = ρf y := rfl
  have hρL : ((ρ.toLp 2 (volume : Measure ℝ) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume] ρf :=
    SchwartzMap.coeFn_toLp ρ 2 volume
  -- The translated half-line exponential.
  have he (z : ℝ) : (Ici a).indicator (fun y : ℝ ↦ Real.exp ((a - y) / 2)) (z + a) =
      (Ici (0 : ℝ)).indicator (fun y ↦ Real.exp (-y / 2)) z := by
    by_cases hz : 0 ≤ z
    · rw [indicator_of_mem (show z + a ∈ Ici a by simp [hz]),
        indicator_of_mem (show z ∈ Ici (0 : ℝ) from hz)]
      congr 1
      ring
    · rw [indicator_of_notMem (show z + a ∉ Ici a by simp; linarith),
        indicator_of_notMem (show z ∉ Ici (0 : ℝ) from hz)]
  have hshift (Fn : ℝ → ℂ) : ∫ y, Fn y = ∫ z, Fn (z + a) :=
    (integral_add_right_eq_self Fn a).symm
  refine ⟨ρ, hρfs, ?_, ?_, ?_, ?_⟩
  · refine closure_minimal (fun y hy ↦ ?_) isClosed_Ici
    by_contra hya
    have hy' : y - a ≤ 0 := by simp only [mem_Ici, not_le] at hya; linarith
    exact hy (by rw [hρapp]; simp only [ρf, h0 _ hy', Complex.ofReal_zero])
  · obtain ⟨-, hin⟩ := normalizedHalflineExponentialL2_inner_spec a (ρ.toLp 2 (volume : Measure ℝ))
    rw [hin, integral_congr_ae (hρL.mono fun y hy ↦ by rw [hy]), hshift]
    simp only [ρf, add_sub_cancel_right, he]
    rw [show (1 : ℂ) = ((1 : ℝ) : ℂ) by simp, ← h1, ← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    by_cases hz : 0 ≤ z
    · simp only [indicator_of_mem (show z ∈ Ici (0 : ℝ) from hz), Complex.ofReal_mul]
    · simp only [indicator_of_notMem (show z ∉ Ici (0 : ℝ) from hz),
        h0 z (not_le.mp hz).le, Complex.ofReal_zero, mul_zero]
  · rw [@norm_sq_eq_re_inner ℂ, MeasureTheory.L2.inner_def,
      ← integral_re (L2.integrable_inner _ _)]
    have hpt : (fun y ↦ RCLike.re (⟪(normalizedHalflineExponentialL2 a - ρ.toLp 2 (volume : Measure ℝ) :
        Lp ℂ 2 (volume : Measure ℝ)) y, (normalizedHalflineExponentialL2 a - ρ.toLp 2 (volume : Measure ℝ) :
          Lp ℂ 2 (volume : Measure ℝ)) y⟫_ℂ)) =ᵐ[volume]
        fun y ↦ ((Ici a).indicator (fun y : ℝ ↦ Real.exp ((a - y) / 2)) y - ρ₀ (y - a)) ^ 2 := by
      filter_upwards [Lp.coeFn_sub (normalizedHalflineExponentialL2 a) (ρ.toLp 2 (volume : Measure ℝ)),
        normalizedHalflineExponentialL2_ae_eq a, hρL] with y h1' h2' h3'
      rw [h1', Pi.sub_apply, h2', h3', inner_self_eq_norm_sq (𝕜 := ℂ)]
      simp only [ρf, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [integral_congr_ae hpt]
    have h := hshift (fun y ↦ ((((Ici a).indicator (fun y : ℝ ↦ Real.exp ((a - y) / 2)) y -
      ρ₀ (y - a)) ^ 2 : ℝ) : ℂ))
    rw [integral_complex_ofReal, integral_complex_ofReal] at h
    have h' := Complex.ofReal_injective h
    rw [h']
    simp only [add_sub_cancel_right, he]
    exact h2
  -- The moments.
  have hφ : MemLp ρf 2 volume := ρ.memLp 2 volume
  have hform (i : ℕ) : (fun y : ℝ ↦ y ^ i • ρf (y + a)) = fun y ↦ ((y ^ i * ρ₀ y : ℝ) : ℂ) := by
    funext y
    simp only [ρf, add_sub_cancel_right, Complex.real_smul, Complex.ofReal_mul,
      Complex.ofReal_pow]
  have hderiv (i : ℕ) : deriv (fun y : ℝ ↦ y ^ i • ρf (y + a)) =
      fun y ↦ ((deriv (fun y ↦ y ^ i * ρ₀ y) y : ℝ) : ℂ) := by
    rw [hform i]
    funext y
    exact deriv_ofReal_comp _ y
  have hL : hφ.toLp ρf = ρ.toLp 2 (volume : Measure ℝ) := Lp.ext (hφ.coeFn_toLp.trans hρL.symm)
  have key := hmom a Dmax ρf hφ (fun i _ ↦ by rw [hform i]; exact (hi i).1.ofReal)
    (fun i _ ↦ by
      rw [hform i]
      exact Complex.ofRealCLM.differentiable.comp
        (((contDiff_id.pow i).mul hc).differentiable (by simp)))
    (fun i _ ↦ by rw [hderiv i]; exact (hi i).2.1.ofReal)
    (fun i hiK ↦ by
      have hpt (y : ℝ) : y ^ i • ρf (y + a) = ((y ^ i * ρ₀ y : ℝ) : ℂ) := congrFun (hform i) y
      rw [hderiv i]
      simp only [hpt, Complex.norm_real, Real.norm_eq_abs]
      exact (hi i).2.2.trans (hDmax i hiK))
  rw [hL] at key
  exact key

end ReflectedApproximants

section PolarQuotient

attribute [local instance] instSIdeleQuotientMeasurableSpaceSec1
  instSIdeleQuotientBorelSpaceSec1 instSIdeleQuotientT2Sec1
  instSIdeleQuotientLocallyCompactSec1 instSIdeleQuotientSecondCountableSec1
  instSIdeleQuotientHaarMeasureSec1

variable {F : Type*} [Field F] [NumberField F]
  {S : Finset (HeightOneSpectrum (𝓞 F))}

set_option quotPrecheck false

local notation "Iₛ" => (SAdeleRing F S)ˣ
local notation "Jₛ" => SIdeleQuotient F S
local notation "J₁" => MonoidHom.ker (sIdeleQuotientNorm F S)
local notation "μJ" => sLocalQuotientTamagawaMeasure F S
local notation "η" => sLocalNormOneQuotientMeasure F S
local notation "ℓ" => logSIdeleQuotientNorm F S
local notation "d" => (Real.sqrt (Measure.real η univ) : ℂ)
local notation "Bₛ" => SchwartzBruhat (Multiplicative (SAdeleRing F S))
local notation "ν(" s ")" => intervalSobolevMeasure μJ ℓ 0 0 s
local notation "W(" s ")" => CompactIntervalSobolev μJ ℓ 0 0 s
local notation "νR(" s ")" => intervalSobolevMeasure (volume : Measure ℝ) id 0 0 s
local notation "FlatW(" s ")" => Lp ℂ 2 (intervalSobolevMeasure (volume : Measure ℝ) id 0 0 s)
local notation "FlatL2" => Lp ℂ 2 (volume : Measure ℝ)
local notation "halfPos" => (show (0 : ℝ) < 1 / 2 by norm_num)
local notation "tests(" Λ ")" =>
  sLocalPWTests (F := F) (S := S) (T := S) le_rfl (sLocalPWProductRegion S Λ)
local notation "Θ(" t ", " w ")" =>
  Isolated.sLocalFullPWThetaSobolevMap (F := F) (S := S) (s := t) (a := 1 / 2) halfPos w
local notation "full(" t ", " ht ", " w ", " Λ ")" =>
  Isolated.sLocalFullPWSobolev (F := F) (S := S) (s := t) ht (a := 1 / 2) halfPos w Λ
local notation "polar(" t ", " ht ", " w ", " Λ ")" =>
  sLocalInvariantPWSobolev (F := F) (S := S) (s := t) ht (a := 1 / 2) halfPos w Λ
local notation "include₁" =>
  (ContinuousMonoidHom.mk (Subgroup.subtype (MonoidHom.ker (sIdeleQuotientNorm F S)))
    continuous_subtype_val : J₁ →ₜ* Jₛ)
local notation "circleToComplex" => (⟨Circle.coeHom, continuous_subtype_val⟩ : Circle →ₜ* ℂ)
local notation "chartₛ(" χ ")" =>
  quasiCharacterNormTwist (G := Jₛ) (sIdeleQuotientNorm F S)
    (isProperMap_sIdeleQuotientNorm F S).continuous ((circleToComplex).comp χ)
local notation "phase(" χ ")" => fun ξ : ℝ ↦
  sLocalRhoFactor (chartₛ(χ) ((1 / 2 : ℂ) - ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I))

/-- An almost-everywhere statement for the flat Sobolev measure holds for Lebesgue measure. -/
private theorem ae_volume_of_ae_flatSobolev_polar {s : ℝ} {P : ℝ → Prop}
    (h : ∀ᵐ x ∂νR(s), P x) : ∀ᵐ x ∂(volume : Measure ℝ), P x := by
  have hd : Measurable (intervalSobolevDensity 0 0 s) := by
    unfold intervalSobolevDensity
    fun_prop
  exact Isolated.levelPolarTransport_ae_of_withDensity hd.aemeasurable
    (fun x ↦ mul_pos (lt_max_of_lt_left (Real.exp_pos _))
      (Real.rpow_pos_of_pos (by positivity) _)) h

/-- Paper: Definition 11.2.1.3(1), p. 488. The inclusion `J : W(s) → W(0)` maps the polar-free
band of order `s` into the polar-free band of order zero: both are closures of the theta classes of
the same polar-free tests, which have the same representatives at all orders. -/
theorem inclusion_mem_sLocalInvariantPWSobolev {s : ℝ} (hs : 0 ≤ s) (ang : PontryaginDual J₁)
    (Λ : ℝ) (Jinc : W(s) →L[ℂ] W(0)) (hJ : ∀ f, (Jinc f : Jₛ → ℂ) =ᵐ[ν(0)] (f : Jₛ → ℂ))
    {p : W(s)} (hp : p ∈ polar(s, hs, ang, Λ)) : Jinc p ∈ polar(0, le_rfl, ang, Λ) := by
  rw [Isolated.sLocalInvariantPWSobolev_eq_closure_map] at hp ⊢
  set X := tests(Λ) ⊓ LinearMap.ker (Isolated.sAdelePolarValuesMap (F := F) (S := S))
  have hac : (ν(0) : Measure Jₛ) ≪ μJ := withDensity_absolutelyContinuous _ _
  have hcomp : (Jinc : W(s) →ₗ[ℂ] W(0)).comp Θ(s, ang) = Θ(0, ang) := by
    refine LinearMap.ext fun f ↦ Lp.ext ?_
    change (Jinc (Θ(s, ang) f) : Jₛ → ℂ) =ᵐ[ν(0)] (Θ(0, ang) f : Jₛ → ℂ)
    refine (hJ _).trans ?_
    have h1 := Isolated.sLocalFullPWThetaSobolevMap_apply (F := F) (S := S) (s := s) halfPos ang f
    have h2 := Isolated.sLocalFullPWThetaSobolevMap_apply (F := F) (S := S) (s := 0) halfPos ang f
    exact hac.ae_le (h1.trans h2.symm)
  have h1 : Jinc p ∈ ((X.map Θ(s, ang)).map (Jinc : W(s) →ₗ[ℂ] W(0))).topologicalClosure :=
    Submodule.topologicalClosure_map Jinc _ (Submodule.mem_map_of_mem hp)
  rwa [← Submodule.map_comp, hcomp] at h1

/-- The exponential moment of a translate: `∫ e^{-y/2} r(y - δ) dy = e^{-δ/2} ∫ e^{-y/2} r(y) dy`. -/
private theorem integral_exp_mul_translate (r : ℝ → ℂ) (δ : ℝ) :
    ∫ y, (Real.exp (-y / 2) : ℂ) * r (y - δ) =
      (Real.exp (-δ / 2) : ℂ) * ∫ y, (Real.exp (-y / 2) : ℂ) * r y := by
  have h := integral_sub_right_eq_self (μ := (volume : Measure ℝ))
    (fun y ↦ (Real.exp (-(y + δ) / 2) : ℂ) * r y) δ
  simp only [sub_add_cancel] at h
  rw [h, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  simp only
  rw [show -(y + δ) / 2 = -δ / 2 + -y / 2 by ring, Real.exp_add, Complex.ofReal_mul]
  ring

/-- Paper: Theorem 12.4.1.1, Step III, pp. 517–519. The polar-free form of L9 on the open
half-line: with the order-zero reflected coordinates `χ, Q, Lf, U` and the weighted lift `Ls` of
order `s`, a compactly supported Schwartz profile `r` supported in `(-log B, ∞)` whose exponential
moment `∫ e^{-y/2} r` vanishes has its weighted lift `Ls (U* r)` in the polar-free band of order
`s`: it is the order-`s` theta class of a polar-free test of the band
(`exists_sLocalPolarPW_reflectedSmoothGenerator`). -/
theorem weightedLift_reflected_mem_sLocalInvariantPWSobolev_of_tsupport_Ioi {s : ℝ}
    (hs : 0 ≤ s) (τ : ℝ≥0ˣ →ₜ* Iₛ) (hτ : RightInverse τ (sIdeleNorm F S))
    (ang : PontryaginDual J₁) (χ : PontryaginDual Jₛ) (hsec : ∀ t, χ (QuotientGroup.mk (τ t)) = 1)
    (Q : W(0) →L[ℂ] FlatL2)
    (Lf : FlatL2 →ₗᵢ[ℂ] W(0)) (U : FlatL2 ≃ₗᵢ[ℂ] FlatL2)
    (hLf : ∀ v, (Lf v : Jₛ → ℂ) =ᵐ[ν(0)] fun q ↦ d⁻¹ * (χ q : ℂ)⁻¹ * v (ℓ q))
    (hU : ∀ v, ((𝓕 (U v) : FlatL2) : ℝ → ℂ) =ᵐ[volume]
      fun ξ ↦ star (phase(χ) ξ) * ((𝓕 v : FlatL2) : ℝ → ℂ) ξ)
    (hT : sLocalFullReflectedGenAE τ ang χ (U.toLinearIsometry.toContinuousLinearMap.comp Q))
    {B : ℝ} (hB : 0 < B) (hRec : ∀ u ∈ full(0, le_rfl, ang, B), Lf (Q u) = u)
    (Ls : FlatW(s) →ₗᵢ[ℂ] W(s))
    (hLs : ∀ v, (Ls v : Jₛ → ℂ) =ᵐ[ν(s)] fun q ↦ d⁻¹ * (χ q : ℂ)⁻¹ * v (ℓ q))
    (r : 𝓢(ℝ, ℂ)) (hrc : HasCompactSupport r) (hrs : tsupport r ⊆ Ioi (-Real.log B))
    (hmom : ∫ y, (Real.exp (-y / 2) : ℂ) * r y = 0)
    (G : FlatW(s))
    (hG : (G : ℝ → ℂ) =ᵐ[volume] SchwartzMap.fourierMultiplierCLM ℂ (phase(χ)) r) :
    Ls G ∈ polar(s, hs, ang, B) := by
  obtain ⟨f, hfpolar, hf, hprofile⟩ :=
    exists_sLocalPolarPW_reflectedSmoothGenerator τ hτ χ hsec r (r.smooth ⊤) hrc hB hrs
      (fun _ ↦ hmom)
  have hTf : U (Q (Θ(0, ang) f)) = r.toLp 2 := by
    apply Lp.ext
    refine (hT f).trans ?_
    refine EventuallyEq.trans (ae_of_all _ fun x ↦ hprofile x) ?_
    exact (r.coeFn_toLp 2 volume).symm
  have hQf : Q (Θ(0, ang) f) =
      (SchwartzMap.fourierMultiplierCLM ℂ (phase(χ)) r).toLp 2 := by
    rw [← reflected_symm_toLp_schwartz χ U hU r, ← hTf, U.symm_apply_apply]
  have hGQ : (G : ℝ → ℂ) =ᵐ[volume] (Q (Θ(0, ang) f) : ℝ → ℂ) := by
    rw [hQf]
    exact hG.trans (SchwartzMap.coeFn_toLp _ 2 volume).symm
  rw [weightedLift_eq_sLocalFullPWThetaSobolevMap τ hτ ang χ Q Lf hLf hRec Ls hLs f hf G hGQ]
  let z : sAdelePolarSubspace F S := ⟨f, hfpolar⟩
  rw [show Θ(s, ang) f = sLocalPWThetaSobolevMap (F := F) (S := S) (s := s) halfPos ang z from
    Isolated.sLocalFullPWThetaSobolevMap_polar (F := F) (S := S) (s := s) halfPos ang z]
  exact sLocalInvariantPWSobolev_mem (F := F) (S := S) (s := s) hs halfPos ang B z hf

/-- Paper: Theorem 12.4.1.1, Step III, pp. 517–519. The polar-free form of L9: a compactly
supported Schwartz profile `r` supported in the closed half-line `[-log B, ∞)` with vanishing
exponential moment `∫ e^{-y/2} r` has its weighted lift `Ls (U* r)` in the polar-free band of order
`s` and radius `B`. The translates `r (· - δ)`, `δ > 0`, have vanishing moment too, lie in the
open half-line, and their lifts tend to `Ls (U* r)`. -/
theorem weightedLift_reflected_mem_sLocalInvariantPWSobolev {s : ℝ} (hs : 0 ≤ s)
    (τ : ℝ≥0ˣ →ₜ* Iₛ) (hτ : RightInverse τ (sIdeleNorm F S))
    (ang : PontryaginDual J₁) (χ : PontryaginDual Jₛ) (hsec : ∀ t, χ (QuotientGroup.mk (τ t)) = 1)
    (Q : W(0) →L[ℂ] FlatL2)
    (Lf : FlatL2 →ₗᵢ[ℂ] W(0)) (U : FlatL2 ≃ₗᵢ[ℂ] FlatL2)
    (hLf : ∀ v, (Lf v : Jₛ → ℂ) =ᵐ[ν(0)] fun q ↦ d⁻¹ * (χ q : ℂ)⁻¹ * v (ℓ q))
    (hU : ∀ v, ((𝓕 (U v) : FlatL2) : ℝ → ℂ) =ᵐ[volume]
      fun ξ ↦ star (phase(χ) ξ) * ((𝓕 v : FlatL2) : ℝ → ℂ) ξ)
    (hT : sLocalFullReflectedGenAE τ ang χ (U.toLinearIsometry.toContinuousLinearMap.comp Q))
    {B : ℝ} (hB : 0 < B) (hRec : ∀ u ∈ full(0, le_rfl, ang, B), Lf (Q u) = u)
    (Ls : FlatW(s) →ₗᵢ[ℂ] W(s))
    (hLs : ∀ v, (Ls v : Jₛ → ℂ) =ᵐ[ν(s)] fun q ↦ d⁻¹ * (χ q : ℂ)⁻¹ * v (ℓ q))
    (r : 𝓢(ℝ, ℂ)) (hrc : HasCompactSupport r) (hrs : tsupport r ⊆ Ici (-Real.log B))
    (hmom : ∫ y, (Real.exp (-y / 2) : ℂ) * r y = 0)
    (G : FlatW(s))
    (hG : (G : ℝ → ℂ) =ᵐ[volume] SchwartzMap.fourierMultiplierCLM ℂ (phase(χ)) r) :
    Ls G ∈ polar(s, hs, ang, B) := by
  have := hasTemperateGrowth_intervalSobolevMeasure s
  let M := SchwartzMap.fourierMultiplierCLM ℂ (phase(χ))
  let rδ (δ : ℝ) : 𝓢(ℝ, ℂ) := SchwartzMap.compSubConstCLM ℂ δ r
  let Gδ (δ : ℝ) : FlatW(s) := (M (rδ δ)).toLp 2 νR(s)
  have hMem (δ : ℝ) (hδ : 0 < δ) : Ls (Gδ δ) ∈ polar(s, hs, ang, B) := by
    have hcomp : (rδ δ : ℝ → ℂ) = r ∘ Homeomorph.subRight δ := rfl
    have hrcδ : HasCompactSupport (rδ δ) := by
      rw [hcomp]
      exact hrc.comp_homeomorph _
    have hrsδ : tsupport (rδ δ) ⊆ Ioi (-Real.log B) := by
      rw [hcomp, tsupport_comp_eq_preimage]
      intro x hx
      have hx' : x - δ ∈ Ici (-Real.log B) := hrs hx
      simp only [mem_Ici] at hx'
      simp only [mem_Ioi]
      linarith
    have hmomδ : ∫ y, (Real.exp (-y / 2) : ℂ) * rδ δ y = 0 := by
      have h := integral_exp_mul_translate (r : ℝ → ℂ) δ
      simp only [hmom, mul_zero] at h
      simpa only [rδ, SchwartzMap.compSubConstCLM_apply] using h
    refine weightedLift_reflected_mem_sLocalInvariantPWSobolev_of_tsupport_Ioi hs τ hτ ang χ hsec
      Q Lf U hLf hU hT hB hRec Ls hLs (rδ δ) hrcδ hrsδ hmomδ (Gδ δ) ?_
    exact ae_volume_of_ae_flatSobolev_polar (SchwartzMap.coeFn_toLp _ 2 νR(s))
  have hGeq : G = (M r).toLp 2 νR(s) := by
    apply Lp.ext
    refine EventuallyEq.trans ?_ (SchwartzMap.coeFn_toLp _ 2 νR(s)).symm
    exact (withDensity_absolutelyContinuous _ _).ae_le hG
  have hTend : Tendsto Gδ (𝓝[>] 0) (𝓝 G) := by
    rw [hGeq]
    have h1 : Tendsto rδ (𝓝 0) (𝓝 r) := SchwartzMap.tendsto_compSubConstCLM_nhds_zero r
    have h2 : Tendsto (fun δ ↦ M (rδ δ)) (𝓝 0) (𝓝 (M r)) := (M.continuous.tendsto r).comp h1
    have h3 : Tendsto Gδ (𝓝 0) (𝓝 ((M r).toLp 2 νR(s))) :=
      ((SchwartzMap.continuous_toLp (p := 2) (μ := νR(s))).tendsto (M r)).comp h2
    exact h3.mono_left nhdsWithin_le_nhds
  simp only [Isolated.sLocalInvariantPWSobolev_eq_closure_map] at hMem ⊢
  exact (Submodule.isClosed_topologicalClosure _).mem_of_tendsto
    ((Ls.continuous.tendsto G).comp hTend) (eventually_nhdsWithin_of_forall hMem)

/-- The logarithmic norm on the S-idèle quotient is measurable. -/
private theorem measurable_logNorm_polar : Measurable (ℓ : Jₛ → ℝ) := by
  have : OpensMeasurableSpace Jₛ := ⟨le_of_eq rfl⟩
  exact Real.measurable_log.comp (NNReal.continuous_coe.comp (Units.continuous_val.comp
    (continuousSIdeleQuotientNorm F S).continuous)).measurable

/-- An almost-everywhere statement for the order-zero quotient Sobolev measure holds for the
quotient Sobolev measure of every order. -/
private theorem ae_of_ae_zero_order_polar {s : ℝ} {P : Jₛ → Prop} (h : ∀ᵐ q ∂ν(0), P q) :
    ∀ᵐ q ∂ν(s), P q := by
  have h0 : ν(0) = μJ := by
    simp [intervalSobolevMeasure, intervalSobolevDensity_zero_zero]
  rw [h0] at h
  exact (withDensity_absolutelyContinuous _ _).ae_le h

/-- The logarithmic norm is quasi-measure-preserving from the quotient Sobolev measure of any
order to Lebesgue measure. -/
private theorem quasiMeasurePreserving_logNorm_polar
    (τ : ℝ≥0ˣ →ₜ* Iₛ) (hτ : RightInverse τ (sIdeleNorm F S)) (s : ℝ) :
    QuasiMeasurePreserving ℓ ν(s) (volume : Measure ℝ) := by
  have hμ : QuasiMeasurePreserving ℓ μJ (volume : Measure ℝ) := by
    refine ⟨measurable_logNorm_polar.aemeasurable, ?_⟩
    rw [sLocalLogNorm_map_tamagawa τ hτ]
    exact Measure.smul_absolutelyContinuous
  exact hμ.mono_left (withDensity_absolutelyContinuous _ _)

/-- The Hardy–Sobolev density `w_s` of the quotient Sobolev spaces, with base interval `[0, 0]`,
is positive. -/
theorem intervalSobolevDensity_zero_zero_pos (s t : ℝ) : 0 < intervalSobolevDensity 0 0 s t := by
  rw [intervalSobolevDensity_zero_zero]
  exact Real.rpow_pos_of_pos (by positivity) _

private theorem one_le_intervalSobolevDensity_polar {s : ℝ} (hs : 0 ≤ s) (t : ℝ) :
    1 ≤ intervalSobolevDensity 0 0 s t := by
  rw [intervalSobolevDensity_zero_zero]
  exact Real.one_le_rpow (by nlinarith [sq_nonneg t]) (by positivity)

private theorem continuous_inv_intervalSobolevDensity_polar (s : ℝ) :
    Continuous fun t : ℝ ↦ (intervalSobolevDensity 0 0 s t)⁻¹ := by
  simp only [intervalSobolevDensity_zero_zero]
  exact Continuous.inv₀ (Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inl (by positivity))
    fun t ↦ (Real.rpow_pos_of_pos (by positivity) _).ne'

/-- Paper: Theorem 12.4.1.1, pp. 515–519. The adjoint of the inclusion `J : W(s) → W(0)` does not
increase the norm of an order-zero lift: `‖J* Lf h‖ ≤ ‖h‖`. -/
theorem sq_norm_inclusion_adjoint_orderZeroLift_le {s : ℝ} (hs : 0 ≤ s)
    (τ : ℝ≥0ˣ →ₜ* Iₛ) (hτ : RightInverse τ (sIdeleNorm F S)) (χ : PontryaginDual Jₛ)
    (Lf : FlatL2 →ₗᵢ[ℂ] W(0))
    (hLf : ∀ v, (Lf v : Jₛ → ℂ) =ᵐ[ν(0)] fun q ↦ d⁻¹ * (χ q : ℂ)⁻¹ * v (ℓ q))
    (Jinc : W(s) →L[ℂ] W(0)) (hJ : ∀ f, (Jinc f : Jₛ → ℂ) =ᵐ[ν(0)] (f : Jₛ → ℂ)) (h : FlatL2) :
    ‖Jinc.adjoint (Lf h)‖ ^ 2 ≤ ‖h‖ ^ 2 := by
  let v : ℝ → ℂ := fun t ↦ (h : ℝ → ℂ) t * (((intervalSobolevDensity 0 0 s t)⁻¹ : ℝ) : ℂ)
  have hvm : AEStronglyMeasurable v volume :=
    (Lp.aestronglyMeasurable h).mul (Complex.continuous_ofReal.comp
      (continuous_inv_intervalSobolevDensity_polar s)).aestronglyMeasurable
  have hrep : ((Jinc.adjoint (Lf h) : W(s)) : Jₛ → ℂ) =ᵐ[ν(s)]
      fun q ↦ d⁻¹ * (χ q : ℂ)⁻¹ * v (ℓ q) := by
    filter_upwards [inclusion_adjoint_ae_eq_div_intervalSobolevDensity hs Jinc hJ (Lf h),
      ae_of_ae_zero_order_polar (hLf h)] with q h1 h2
    rw [h1, h2]
    simp only [v, Complex.ofReal_inv]
    field_simp
  obtain ⟨-, hnorm⟩ := integrable_and_sq_norm_eq_integral_of_ae_eq_logLift τ hτ χ _ hvm hrep
  rw [hnorm]
  have hh2 : Integrable fun t ↦ ‖(h : ℝ → ℂ) t‖ ^ 2 :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable h)).mp (Lp.memLp h)
  have hpt (t : ℝ) : (1 + t ^ 2) ^ (s / 2) * ‖v t‖ ^ 2 ≤ ‖(h : ℝ → ℂ) t‖ ^ 2 := by
    have hw := one_le_intervalSobolevDensity_polar hs t
    have hw0 := intervalSobolevDensity_zero_zero_pos s t
    rw [← intervalSobolevDensity_zero_zero]
    simp only [v, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_inv,
      abs_of_pos hw0, mul_pow]
    rw [show intervalSobolevDensity 0 0 s t * (‖(h : ℝ → ℂ) t‖ ^ 2 *
        (intervalSobolevDensity 0 0 s t)⁻¹ ^ 2) = ‖(h : ℝ → ℂ) t‖ ^ 2 *
        (intervalSobolevDensity 0 0 s t)⁻¹ by field_simp]
    exact mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ hw)
  have hmeas : AEStronglyMeasurable (fun t ↦ (1 + t ^ 2) ^ (s / 2) * ‖v t‖ ^ 2) volume :=
    (Continuous.aestronglyMeasurable (Continuous.rpow_const (by fun_prop)
      fun _ ↦ Or.inl (by positivity))).mul (hvm.norm.pow 2)
  have hint : Integrable (fun t ↦ (1 + t ^ 2) ^ (s / 2) * ‖v t‖ ^ 2) :=
    hh2.mono' hmeas (Eventually.of_forall fun t ↦ by
      rw [Real.norm_of_nonneg (by positivity)]
      exact hpt t)
  rw [sq_norm_Lp_two_eq_integral_polar h]
  exact integral_mono hint hh2 hpt

/-- Paper: Theorem 12.4.1.1, pp. 515–519. The row normalized at a centre `u`, for any profile with
finite Peetre moment about `u`: there is `C ≥ 0` (depending on `s` only) such that for every `g`
with `∫ (1 + (t - u)²)^{(s+2)/2} ‖g t‖² < ∞` and `G = g` almost everywhere,
`‖J* Lf g - w_s(u)⁻¹ Ls G‖² ≤ C (1 + u²)^{-(s+2)/2} ∫ (1 + (t - u)²)^{(s+2)/2} ‖g t‖²`. -/
theorem exists_sq_norm_inclusion_adjoint_lift_sub_le {s : ℝ} (hs : 0 ≤ s)
    (τ : ℝ≥0ˣ →ₜ* Iₛ) (hτ : RightInverse τ (sIdeleNorm F S)) (χ : PontryaginDual Jₛ)
    (Lf : FlatL2 →ₗᵢ[ℂ] W(0))
    (hLf : ∀ v, (Lf v : Jₛ → ℂ) =ᵐ[ν(0)] fun q ↦ d⁻¹ * (χ q : ℂ)⁻¹ * v (ℓ q))
    (Jinc : W(s) →L[ℂ] W(0)) (hJ : ∀ f, (Jinc f : Jₛ → ℂ) =ᵐ[ν(0)] (f : Jₛ → ℂ))
    (Ls : FlatW(s) →ₗᵢ[ℂ] W(s))
    (hLs : ∀ v, (Ls v : Jₛ → ℂ) =ᵐ[ν(s)] fun q ↦ d⁻¹ * (χ q : ℂ)⁻¹ * v (ℓ q)) :
    ∃ C, 0 ≤ C ∧ ∀ (u : ℝ) (g : FlatL2) (G : FlatW(s)), (G : ℝ → ℂ) =ᵐ[volume] (g : ℝ → ℂ) →
      Integrable (fun t ↦ (1 + (t - u) ^ 2) ^ ((s + 2) / 2) * ‖(g : ℝ → ℂ) t‖ ^ 2) →
      ‖Jinc.adjoint (Lf g) - ((((intervalSobolevDensity 0 0 s u)⁻¹ : ℝ)) : ℂ) • Ls G‖ ^ 2 ≤
        C * (1 + u ^ 2) ^ (-(s + 2) / 2) *
          ∫ t, (1 + (t - u) ^ 2) ^ ((s + 2) / 2) * ‖(g : ℝ → ℂ) t‖ ^ 2 := by
  obtain ⟨C₁, hC₁, hpeetre⟩ := exists_integral_weight_mul_sq_norm_mul_sq_inv_sub_le hs
  refine ⟨C₁, hC₁, fun u g G hG hmi ↦ ?_⟩
  set c : ℝ := (intervalSobolevDensity 0 0 s u)⁻¹ with hc_def
  let v : ℝ → ℂ := fun t ↦ (g : ℝ → ℂ) t * ((((intervalSobolevDensity 0 0 s t)⁻¹ - c : ℝ)) : ℂ)
  have hvm : AEStronglyMeasurable v volume :=
    (Lp.aestronglyMeasurable g).mul (Complex.continuous_ofReal.comp
      ((continuous_inv_intervalSobolevDensity_polar s).sub continuous_const)).aestronglyMeasurable
  have hGℓ : (fun q ↦ (G : ℝ → ℂ) (ℓ q)) =ᵐ[ν(s)] fun q ↦ (g : ℝ → ℂ) (ℓ q) :=
    (quasiMeasurePreserving_logNorm_polar τ hτ s).ae_eq_comp hG
  have hrep : ((Jinc.adjoint (Lf g) - (c : ℂ) • Ls G : W(s)) : Jₛ → ℂ) =ᵐ[ν(s)]
      fun q ↦ d⁻¹ * (χ q : ℂ)⁻¹ * v (ℓ q) := by
    filter_upwards [Lp.coeFn_sub (Jinc.adjoint (Lf g)) ((c : ℂ) • Ls G),
      Lp.coeFn_smul (c : ℂ) (Ls G),
      inclusion_adjoint_ae_eq_div_intervalSobolevDensity hs Jinc hJ (Lf g),
      ae_of_ae_zero_order_polar (hLf g), hLs G, hGℓ] with q h1 h2 h3 h4 h5 h6
    rw [h1, Pi.sub_apply, h3, h4, h2, Pi.smul_apply, h5, h6, smul_eq_mul]
    have hw0 : (intervalSobolevDensity 0 0 s (ℓ q) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (intervalSobolevDensity_zero_zero_pos s _).ne'
    simp only [v, Complex.ofReal_sub, Complex.ofReal_inv]
    field_simp
  obtain ⟨-, hnorm⟩ := integrable_and_sq_norm_eq_integral_of_ae_eq_logLift τ hτ χ _ hvm hrep
  rw [hnorm]
  have hcongr : (fun t ↦ (1 + t ^ 2) ^ (s / 2) * ‖v t‖ ^ 2) = fun t ↦
      (1 + t ^ 2) ^ (s / 2) * ‖(g : ℝ → ℂ) t‖ ^ 2 *
        ((intervalSobolevDensity 0 0 s t)⁻¹ - (intervalSobolevDensity 0 0 s u)⁻¹) ^ 2 := by
    funext t
    simp only [v, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, hc_def]
    ring
  rw [hcongr]
  exact (hpeetre u g (Lp.aestronglyMeasurable _) hmi).2

/-- Peetre's inequality moves the centre of a weighted moment from `a` to `u`:
`∫ (1 + (t - u)²)^p ‖g‖² ≤ 2^p (1 + (u - a)²)^p ∫ (1 + (t - a)²)^p ‖g‖²`. -/
private theorem integrable_and_integral_peetre_shift_le {p : ℝ} (hp : 0 ≤ p) {g : ℝ → ℂ}
    (hg : AEStronglyMeasurable g volume) (a u : ℝ)
    (hi : Integrable fun t ↦ (1 + (t - a) ^ 2) ^ p * ‖g t‖ ^ 2) :
    Integrable (fun t ↦ (1 + (t - u) ^ 2) ^ p * ‖g t‖ ^ 2) ∧
      ∫ t, (1 + (t - u) ^ 2) ^ p * ‖g t‖ ^ 2 ≤
        2 ^ p * (1 + (u - a) ^ 2) ^ p * ∫ t, (1 + (t - a) ^ 2) ^ p * ‖g t‖ ^ 2 := by
  have hpt (t : ℝ) : (1 + (t - u) ^ 2) ^ p * ‖g t‖ ^ 2 ≤
      2 ^ p * (1 + (u - a) ^ 2) ^ p * ((1 + (t - a) ^ 2) ^ p * ‖g t‖ ^ 2) := by
    have h := one_add_sq_le_two_mul_one_add_sq_mul_one_add_sq (t - u) (a - u)
    rw [show t - u - (a - u) = t - a by ring, show (a - u) ^ 2 = (u - a) ^ 2 by ring] at h
    have h' : (1 + (t - u) ^ 2) ^ p ≤ 2 ^ p * (1 + (u - a) ^ 2) ^ p * (1 + (t - a) ^ 2) ^ p := by
      rw [← Real.mul_rpow (by norm_num) (by positivity),
        ← Real.mul_rpow (by positivity) (by positivity)]
      exact Real.rpow_le_rpow (by positivity) h hp
    calc (1 + (t - u) ^ 2) ^ p * ‖g t‖ ^ 2
        ≤ 2 ^ p * (1 + (u - a) ^ 2) ^ p * (1 + (t - a) ^ 2) ^ p * ‖g t‖ ^ 2 :=
          mul_le_mul_of_nonneg_right h' (by positivity)
      _ = _ := by ring
  have hmeas : AEStronglyMeasurable (fun t ↦ (1 + (t - u) ^ 2) ^ p * ‖g t‖ ^ 2) volume :=
    (Continuous.aestronglyMeasurable (by fun_prop)).mul (hg.norm.pow 2)
  have hdom : Integrable fun t ↦
      2 ^ p * (1 + (u - a) ^ 2) ^ p * ((1 + (t - a) ^ 2) ^ p * ‖g t‖ ^ 2) := hi.const_mul _
  have hint : Integrable fun t ↦ (1 + (t - u) ^ 2) ^ p * ‖g t‖ ^ 2 :=
    hdom.mono' hmeas (Eventually.of_forall fun t ↦ by
      rw [Real.norm_of_nonneg (by positivity)]
      exact hpt t)
  refine ⟨hint, (integral_mono hint hdom hpt).trans (le_of_eq ?_)⟩
  rw [integral_const_mul]

/-- `e^{-x} (1 + x²)^p` is bounded on `[-M, ∞)`. -/
private theorem exists_exp_neg_mul_rpow_le {M p : ℝ} (hM : 0 ≤ M) (hp : 0 ≤ p) :
    ∃ K, 0 ≤ K ∧ ∀ x, -M ≤ x → Real.exp (-x) * (1 + x ^ 2) ^ p ≤ K := by
  set k : ℕ := ⌈2 * p⌉₊
  refine ⟨k.factorial * Real.exp (1 + 2 * M), by positivity, fun x hx ↦ ?_⟩
  have hb : 1 ≤ 1 + |x| := by linarith [abs_nonneg x]
  have h1 : (1 + x ^ 2) ^ p ≤ (1 + |x|) ^ k := by
    calc (1 + x ^ 2) ^ p ≤ ((1 + |x|) ^ 2) ^ p :=
          Real.rpow_le_rpow (by positivity) (by nlinarith [abs_nonneg x, sq_abs x]) hp
      _ = (1 + |x|) ^ (2 * p) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          norm_num
      _ ≤ (1 + |x|) ^ (k : ℝ) := Real.rpow_le_rpow_of_exponent_le hb (Nat.le_ceil _)
      _ = (1 + |x|) ^ k := Real.rpow_natCast _ _
  have h2 : (1 + |x|) ^ k ≤ k.factorial * Real.exp (1 + |x|) := by
    have h := Real.pow_div_factorial_le_exp (1 + |x|) (by positivity) k
    have hf : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
    rw [div_le_iff₀ hf] at h
    linarith
  have h3 : |x| ≤ x + 2 * M := by
    rcases le_total 0 x with h | h
    · rw [abs_of_nonneg h]; linarith
    · rw [abs_of_nonpos h]; linarith
  calc Real.exp (-x) * (1 + x ^ 2) ^ p ≤ Real.exp (-x) * (k.factorial * Real.exp (1 + |x|)) :=
        mul_le_mul_of_nonneg_left (h1.trans h2) (Real.exp_pos _).le
    _ = k.factorial * Real.exp (1 + |x| - x) := by
        rw [show 1 + |x| - x = -x + (1 + |x|) by ring, Real.exp_add (-x)]; ring
    _ ≤ k.factorial * Real.exp (1 + 2 * M) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)

/-- Paper: Theorem 12.4.1.1, Step III, pp. 517–519. The polar coefficient of a profile living
near `u`: if `‖φ y‖ ≤ C` on `[u - M, u + M]` and `φ = 0` off it, then
`|⟪e_a, φ⟫| ≤ 2 M C e^{M/2} e^{-(u - a)/2}` for the normalized half-line exponential `e_a`, and
`⟪e_a, φ⟫ = 0` when `u < a - M`. -/
theorem norm_inner_normalizedHalflineExponentialL2_le {a u M C : ℝ} (hM : 0 ≤ M) (hC : 0 ≤ C)
    {φ : ℝ → ℂ} (hφ : MemLp φ 2 volume)
    (hb : ∀ y, ‖φ y‖ ≤ C * (Icc (u - M) (u + M)).indicator (fun _ ↦ (1 : ℝ)) y) :
    ‖⟪normalizedHalflineExponentialL2 a, hφ.toLp φ⟫_ℂ‖ ≤
        2 * M * C * Real.exp (M / 2) * Real.exp (-(u - a) / 2) ∧
      (u < a - M → ⟪normalizedHalflineExponentialL2 a, hφ.toLp φ⟫_ℂ = 0) := by
  let e : ℝ → ℝ := (Ici a).indicator fun y ↦ Real.exp ((a - y) / 2)
  obtain ⟨-, hin⟩ := normalizedHalflineExponentialL2_inner_spec a (hφ.toLp φ)
  have hcongr : ∫ x, (e x : ℂ) * (hφ.toLp φ : ℝ → ℂ) x = ∫ x, (e x : ℂ) * φ x :=
    integral_congr_ae (by
      filter_upwards [hφ.coeFn_toLp] with x hx
      rw [hx])
  change ⟪normalizedHalflineExponentialL2 a, hφ.toLp φ⟫_ℂ =
    ∫ x, (e x : ℂ) * (hφ.toLp φ : ℝ → ℂ) x at hin
  rw [hcongr] at hin
  rw [hin]
  set K : ℝ := C * Real.exp (M / 2) * Real.exp (-(u - a) / 2)
  have hpt (x : ℝ) : ‖(e x : ℂ) * φ x‖ ≤
      K * (Icc (u - M) (u + M)).indicator (fun _ ↦ (1 : ℝ)) x := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    by_cases hx : x ∈ Icc (u - M) (u + M)
    · have hφx := hb x
      rw [indicator_of_mem hx, mul_one] at hφx ⊢
      have he : |e x| ≤ Real.exp (M / 2) * Real.exp (-(u - a) / 2) := by
        by_cases hxa : x ∈ Ici a
        · simp only [e, indicator_of_mem hxa, abs_of_pos (Real.exp_pos _)]
          rw [← Real.exp_add]
          exact Real.exp_le_exp.mpr (by linarith [hx.1])
        · simp only [e, indicator_of_notMem hxa, abs_zero]
          positivity
      calc |e x| * ‖φ x‖ ≤ (Real.exp (M / 2) * Real.exp (-(u - a) / 2)) * C :=
            mul_le_mul he hφx (norm_nonneg _) (by positivity)
        _ = K := by ring
    · have hφx := hb x
      rw [indicator_of_notMem hx, mul_zero] at hφx
      rw [indicator_of_notMem hx, mul_zero, norm_le_zero_iff.mp hφx, norm_zero, mul_zero]
  have hint : Integrable fun x ↦ K * (Icc (u - M) (u + M)).indicator (fun _ ↦ (1 : ℝ)) x :=
    ((integrableOn_const measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc).const_mul K
  refine ⟨?_, fun hu ↦ ?_⟩
  · calc ‖∫ x, (e x : ℂ) * φ x‖ ≤ ∫ x, ‖(e x : ℂ) * φ x‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ x, K * (Icc (u - M) (u + M)).indicator (fun _ ↦ (1 : ℝ)) x :=
          integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _) hint
            (Eventually.of_forall hpt)
      _ = 2 * M * C * Real.exp (M / 2) * Real.exp (-(u - a) / 2) := by
          rw [integral_const_mul, integral_indicator_const _ measurableSet_Icc,
            Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]
          ring
  · have hzero : ∀ x, (e x : ℂ) * φ x = 0 := by
      intro x
      by_cases hx : x ∈ Icc (u - M) (u + M)
      · have hxa : x ∉ Ici a := fun h ↦ by
          have : a ≤ x := h
          linarith [hx.2]
        simp only [e, indicator_of_notMem hxa, Complex.ofReal_zero, zero_mul]
      · have hφx := hb x
        rw [indicator_of_notMem hx, mul_zero] at hφx
        rw [norm_le_zero_iff.mp hφx, mul_zero]
    simp only [hzero, integral_zero]

/-- The algebra of the polar row: `T (y₁ - c y₂) - w (z₁ - c z₂)` is
`(T y₁ - w z₁) - c (T (y₂ - y₃) + (T y₃ - w z₂))`. -/
private theorem polarRow_split {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (T : F →L[ℂ] E) (y₁ y₂ y₃ : F) (z₁ z₂ : E)
    (c w : ℂ) :
    T (y₁ - c • y₂) - w • (z₁ - c • z₂) = (T y₁ - w • z₁) - c • (T (y₂ - y₃) + (T y₃ - w • z₂)) := by
  simp only [map_sub, map_smul]
  module

set_option maxHeartbeats 800000 in
/-- Paper: Theorem 12.4.1.1, Step III, pp. 517–519. The rows of the polar-free projection defect,
normalized at the centre. Let `φ_u(y) = b(y) conj(ψ(u - y))` be a row with a mask `b`, `ψ`
supported in `[-M, M]`, `e_a` the normalized half-line exponential, `c = ⟪e_a, φ_u⟫`, and let `ρ` be
an approximant of `e_a` with `‖e_a - ρ‖² ≤ (1 + a²)^{-(s+2)/2}` and Peetre moment
`∫ (1 + (t - a)²)^{(s+2)/2} ‖U* ρ‖² ≤ C_ρ`. Then the row with its `e_a` component removed,
`J* Lf (U* φ_u - c U* e_a)`, differs from the polar-free band vector
`w_s(u)⁻¹ Ls (U* φ_u - c U* ρ)` by at most `C (1 + u²)^{-(s+2)/2}` in squared norm, with `C`
uniform in `a`, `u`, the mask and `ρ`. The coefficient `c` is `O(e^{-(u-a)/2})` and vanishes for
`u < a - M`, which absorbs the Peetre loss from `a` to `u`. -/
theorem exists_sq_norm_inclusion_adjoint_polarRow_sub_le {s : ℝ} (hs : 0 ≤ s)
    (τ : ℝ≥0ˣ →ₜ* Iₛ) (hτ : RightInverse τ (sIdeleNorm F S)) (χ : PontryaginDual Jₛ)
    (U : FlatL2 ≃ₗᵢ[ℂ] FlatL2)
    (hU : ∀ v, ((𝓕 (U v) : FlatL2) : ℝ → ℂ) =ᵐ[volume]
      fun ξ ↦ star (phase(χ) ξ) * ((𝓕 v : FlatL2) : ℝ → ℂ) ξ)
    (Lf : FlatL2 →ₗᵢ[ℂ] W(0))
    (hLf : ∀ v, (Lf v : Jₛ → ℂ) =ᵐ[ν(0)] fun q ↦ d⁻¹ * (χ q : ℂ)⁻¹ * v (ℓ q))
    (Jinc : W(s) →L[ℂ] W(0)) (hJ : ∀ f, (Jinc f : Jₛ → ℂ) =ᵐ[ν(0)] (f : Jₛ → ℂ))
    (Ls : FlatW(s) →ₗᵢ[ℂ] W(s))
    (hLs : ∀ v, (Ls v : Jₛ → ℂ) =ᵐ[ν(s)] fun q ↦ d⁻¹ * (χ q : ℂ)⁻¹ * v (ℓ q))
    {ψ : ℝ → ℂ} (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) {M : ℝ} (hM : 0 ≤ M)
    (hψM : ∀ x, M < |x| → ψ x = 0) (Cρ : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ (a u : ℝ) (b : ℝ → ℂ), Differentiable ℝ b → (∀ y, ‖b y‖ ≤ 1) →
      Integrable (deriv b) → (∫ y, ‖deriv b y‖) ≤ 1 →
      ∀ (hφ : MemLp (fun y ↦ b y * star (ψ (u - y))) 2 volume) (G : FlatW(s)),
        (G : ℝ → ℂ) =ᵐ[volume] (U.symm (hφ.toLp _) : ℝ → ℂ) →
      ∀ (ρ : FlatL2) (Gρ : FlatW(s)), (Gρ : ℝ → ℂ) =ᵐ[volume] (U.symm ρ : ℝ → ℂ) →
        ‖normalizedHalflineExponentialL2 a - ρ‖ ^ 2 ≤ (1 + a ^ 2) ^ (-(s + 2) / 2) →
        Integrable (fun t ↦ (1 + (t - a) ^ 2) ^ ((s + 2) / 2) * ‖(U.symm ρ : ℝ → ℂ) t‖ ^ 2) →
        (∫ t, (1 + (t - a) ^ 2) ^ ((s + 2) / 2) * ‖(U.symm ρ : ℝ → ℂ) t‖ ^ 2) ≤ Cρ →
        ‖Jinc.adjoint (Lf (U.symm (hφ.toLp _)) -
            ⟪normalizedHalflineExponentialL2 a, hφ.toLp _⟫_ℂ •
              Lf (U.symm (normalizedHalflineExponentialL2 a))) -
          ((((intervalSobolevDensity 0 0 s u)⁻¹ : ℝ)) : ℂ) •
            Ls (G - ⟪normalizedHalflineExponentialL2 a, hφ.toLp _⟫_ℂ • Gρ)‖ ^ 2 ≤
          C * (1 + u ^ 2) ^ (-(s + 2) / 2) := by
  obtain ⟨Crow, hCrow0, hrow⟩ := exists_sq_norm_inclusion_adjoint_reflectedRow_sub_le hs τ hτ χ
    U hU Lf hLf Jinc hJ Ls hLs hψ hψc
  obtain ⟨C₁, hC₁, hlift⟩ := exists_sq_norm_inclusion_adjoint_lift_sub_le hs τ hτ χ Lf hLf Jinc
    hJ Ls hLs
  obtain ⟨Cψ, hCψ⟩ := hψ.continuous.bounded_above_of_compact_support hψc
  set p : ℝ := (s + 2) / 2 with hp_def
  have hp : 0 ≤ p := by positivity
  obtain ⟨K, hK0, hK⟩ := exists_exp_neg_mul_rpow_le hM hp
  set Cψ' : ℝ := max Cψ 0
  set Cc : ℝ := 2 * M * Cψ' * Real.exp (M / 2)
  set Cρ' : ℝ := max Cρ 0
  refine ⟨3 * Crow + 3 * Cc ^ 2 * K * 2 ^ p + 3 * Cc ^ 2 * K * C₁ * 2 ^ p * Cρ', by positivity,
    fun a u b hb hb1 hbi hbV hφ G hG ρ Gρ hGρ hρ hρi hρC ↦ ?_⟩
  have hneg (x : ℝ) (hx : 0 < x) : x ^ (-(s + 2) / 2) = (x ^ p)⁻¹ := by
    rw [neg_div, Real.rpow_neg hx.le]
  -- The three pieces, made opaque.
  have hsplit : Jinc.adjoint (Lf (U.symm (hφ.toLp _)) -
        ⟪normalizedHalflineExponentialL2 a, hφ.toLp _⟫_ℂ •
          Lf (U.symm (normalizedHalflineExponentialL2 a))) -
      ((((intervalSobolevDensity 0 0 s u)⁻¹ : ℝ)) : ℂ) •
        Ls (G - ⟪normalizedHalflineExponentialL2 a, hφ.toLp _⟫_ℂ • Gρ) =
      (Jinc.adjoint (Lf (U.symm (hφ.toLp _))) -
          ((((intervalSobolevDensity 0 0 s u)⁻¹ : ℝ)) : ℂ) • Ls G) -
        ⟪normalizedHalflineExponentialL2 a, hφ.toLp _⟫_ℂ •
          (Jinc.adjoint (Lf (U.symm (normalizedHalflineExponentialL2 a - ρ))) +
            (Jinc.adjoint (Lf (U.symm ρ)) -
              ((((intervalSobolevDensity 0 0 s u)⁻¹ : ℝ)) : ℂ) • Ls Gρ)) := by
    have e1 : Lf (U.symm (normalizedHalflineExponentialL2 a - ρ)) =
        Lf (U.symm (normalizedHalflineExponentialL2 a)) - Lf (U.symm ρ) := by
      rw [map_sub, map_sub]
    have e2 : Ls (G - ⟪normalizedHalflineExponentialL2 a, hφ.toLp _⟫_ℂ • Gρ) =
        Ls G - ⟪normalizedHalflineExponentialL2 a, hφ.toLp _⟫_ℂ • Ls Gρ := by
      rw [map_sub, map_smul]
    rw [e1, e2]
    exact polarRow_split _ _ _ _ _ _ _ _
  rw [hsplit]
  have hE1 := hrow u b hb hb1 hbi hbV hφ G hG
  have hE2a := (sq_norm_inclusion_adjoint_orderZeroLift_le hs τ hτ χ Lf hLf Jinc hJ
    (U.symm (normalizedHalflineExponentialL2 a - ρ)))
  rw [LinearIsometryEquiv.norm_map] at hE2a
  obtain ⟨hρu, hρuC⟩ := integrable_and_integral_peetre_shift_le hp (Lp.aestronglyMeasurable _) a u
    hρi
  have hE2b := hlift u (U.symm ρ) Gρ hGρ hρu
  generalize Jinc.adjoint (Lf (U.symm (hφ.toLp _))) -
      ((((intervalSobolevDensity 0 0 s u)⁻¹ : ℝ)) : ℂ) • Ls G = E1 at hE1 ⊢
  generalize Jinc.adjoint (Lf (U.symm (normalizedHalflineExponentialL2 a - ρ))) = E2a at hE2a ⊢
  generalize Jinc.adjoint (Lf (U.symm ρ)) -
      ((((intervalSobolevDensity 0 0 s u)⁻¹ : ℝ)) : ℂ) • Ls Gρ = E2b at hE2b ⊢
  have hE2b' : ‖E2b‖ ^ 2 ≤ C₁ * (1 + u ^ 2) ^ (-(s + 2) / 2) *
      (2 ^ p * (1 + (u - a) ^ 2) ^ p * Cρ') := by
    refine hE2b.trans ?_
    refine mul_le_mul_of_nonneg_left (hρuC.trans ?_) (by positivity)
    exact mul_le_mul_of_nonneg_left (hρC.trans (le_max_left _ _)) (by positivity)
  clear hE2b
  have hE2a' : ‖E2a‖ ^ 2 ≤ ‖normalizedHalflineExponentialL2 a - ρ‖ ^ 2 := hE2a
  clear hE2a
  -- The coefficient.
  have hφb : ∀ y, ‖b y * star (ψ (u - y))‖ ≤
      Cψ' * (Icc (u - M) (u + M)).indicator (fun _ ↦ (1 : ℝ)) y := by
    intro y
    rw [norm_mul, norm_star]
    by_cases hy : y ∈ Icc (u - M) (u + M)
    · rw [indicator_of_mem hy, mul_one]
      calc ‖b y‖ * ‖ψ (u - y)‖ ≤ 1 * Cψ' :=
            mul_le_mul (hb1 y) ((hCψ _).trans (le_max_left _ _)) (norm_nonneg _) zero_le_one
        _ = Cψ' := one_mul _
    · rw [indicator_of_notMem hy, mul_zero]
      have hy' : M < |u - y| := by
        by_contra h
        push Not at h
        rw [abs_le] at h
        exact hy ⟨by linarith [h.2], by linarith [h.1]⟩
      rw [hψM _ hy', norm_zero, mul_zero]
  obtain ⟨hcb, hc0⟩ := norm_inner_normalizedHalflineExponentialL2_le (a := a) hM
    (le_max_right Cψ 0) hφ hφb
  generalize ⟪normalizedHalflineExponentialL2 a, hφ.toLp _⟫_ℂ = c at *
  have hnorm : ‖E1 - c • (E2a + E2b)‖ ≤ ‖E1‖ + ‖c‖ * ‖E2a‖ + ‖c‖ * ‖E2b‖ := by
    calc ‖E1 - c • (E2a + E2b)‖ ≤ ‖E1‖ + ‖c • (E2a + E2b)‖ := norm_sub_le _ _
      _ ≤ ‖E1‖ + ‖c‖ * (‖E2a‖ + ‖E2b‖) := by
          rw [norm_smul]
          gcongr
          exact norm_add_le _ _
      _ = _ := by ring
  have hsq : ‖E1 - c • (E2a + E2b)‖ ^ 2 ≤
      3 * ‖E1‖ ^ 2 + 3 * (‖c‖ ^ 2 * ‖E2a‖ ^ 2) + 3 * (‖c‖ ^ 2 * ‖E2b‖ ^ 2) := by
    have h0 := norm_nonneg (E1 - c • (E2a + E2b))
    have := pow_le_pow_left₀ h0 hnorm 2
    nlinarith [sq_nonneg (‖E1‖ - ‖c‖ * ‖E2a‖), sq_nonneg (‖E1‖ - ‖c‖ * ‖E2b‖),
      sq_nonneg (‖c‖ * ‖E2a‖ - ‖c‖ * ‖E2b‖)]
  refine hsq.trans ?_
  have hpos : 0 < 1 + u ^ 2 := by positivity
  have hwpos : 0 ≤ (1 + u ^ 2) ^ (-(s + 2) / 2) := by positivity
  by_cases hu : u < a - M
  · have hc : c = 0 := hc0 hu
    rw [hc, norm_zero]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, mul_zero,
      add_zero]
    calc 3 * ‖E1‖ ^ 2 ≤ 3 * (Crow * (1 + u ^ 2) ^ (-(s + 2) / 2)) :=
          mul_le_mul_of_nonneg_left hE1 (by norm_num)
      _ ≤ _ := by nlinarith [mul_nonneg (by positivity : 0 ≤ 3 * Cc ^ 2 * K * 2 ^ p +
            3 * Cc ^ 2 * K * C₁ * 2 ^ p * Cρ') hwpos]
  · push Not at hu
    have hx : -M ≤ u - a := by linarith
    have hKx := hK (u - a) hx
    have hc2 : ‖c‖ ^ 2 ≤ Cc ^ 2 * Real.exp (-(u - a)) := by
      have h := pow_le_pow_left₀ (norm_nonneg _) hcb 2
      calc ‖c‖ ^ 2 ≤ (2 * M * Cψ' * Real.exp (M / 2) * Real.exp (-(u - a) / 2)) ^ 2 := h
        _ = Cc ^ 2 * (Real.exp (-(u - a) / 2) * Real.exp (-(u - a) / 2)) := by ring
        _ = Cc ^ 2 * Real.exp (-(u - a)) := by rw [← Real.exp_add]; ring_nf
    -- Peetre from `a` to `u`.
    have hpeet : (1 + u ^ 2) ^ p ≤ 2 ^ p * (1 + a ^ 2) ^ p * (1 + (u - a) ^ 2) ^ p := by
      rw [← Real.mul_rpow (by norm_num) (by positivity),
        ← Real.mul_rpow (by positivity) (by positivity)]
      exact Real.rpow_le_rpow (by positivity)
        (one_add_sq_le_two_mul_one_add_sq_mul_one_add_sq u a) hp
    have hup : 0 < (1 + u ^ 2) ^ p := Real.rpow_pos_of_pos hpos _
    have hap : 0 < (1 + a ^ 2) ^ p := Real.rpow_pos_of_pos (by positivity) _
    have hA : Real.exp (-(u - a)) * (1 + a ^ 2) ^ (-(s + 2) / 2) ≤
        K * 2 ^ p * (1 + u ^ 2) ^ (-(s + 2) / 2) := by
      rw [hneg _ (by positivity), hneg _ hpos]
      rw [show Real.exp (-(u - a)) * ((1 + a ^ 2) ^ p)⁻¹ =
          Real.exp (-(u - a)) / (1 + a ^ 2) ^ p by ring,
        show K * 2 ^ p * ((1 + u ^ 2) ^ p)⁻¹ = K * 2 ^ p / (1 + u ^ 2) ^ p by ring,
        div_le_div_iff₀ hap hup]
      calc Real.exp (-(u - a)) * (1 + u ^ 2) ^ p ≤
            Real.exp (-(u - a)) * (2 ^ p * (1 + a ^ 2) ^ p * (1 + (u - a) ^ 2) ^ p) :=
            mul_le_mul_of_nonneg_left hpeet (Real.exp_pos _).le
        _ = 2 ^ p * (1 + a ^ 2) ^ p * (Real.exp (-(u - a)) * (1 + (u - a) ^ 2) ^ p) := by ring
        _ ≤ 2 ^ p * (1 + a ^ 2) ^ p * K := mul_le_mul_of_nonneg_left hKx (by positivity)
        _ = _ := by ring
    have hE2a'' : ‖c‖ ^ 2 * ‖E2a‖ ^ 2 ≤ Cc ^ 2 * K * 2 ^ p * (1 + u ^ 2) ^ (-(s + 2) / 2) := by
      calc ‖c‖ ^ 2 * ‖E2a‖ ^ 2 ≤ (Cc ^ 2 * Real.exp (-(u - a))) * (1 + a ^ 2) ^ (-(s + 2) / 2) :=
            mul_le_mul hc2 (hE2a'.trans hρ) (by positivity) (by positivity)
        _ = Cc ^ 2 * (Real.exp (-(u - a)) * (1 + a ^ 2) ^ (-(s + 2) / 2)) := by ring
        _ ≤ Cc ^ 2 * (K * 2 ^ p * (1 + u ^ 2) ^ (-(s + 2) / 2)) :=
            mul_le_mul_of_nonneg_left hA (by positivity)
        _ = _ := by ring
    have hE2b'' : ‖c‖ ^ 2 * ‖E2b‖ ^ 2 ≤
        Cc ^ 2 * K * C₁ * 2 ^ p * Cρ' * (1 + u ^ 2) ^ (-(s + 2) / 2) := by
      calc ‖c‖ ^ 2 * ‖E2b‖ ^ 2 ≤ (Cc ^ 2 * Real.exp (-(u - a))) *
            (C₁ * (1 + u ^ 2) ^ (-(s + 2) / 2) * (2 ^ p * (1 + (u - a) ^ 2) ^ p * Cρ')) :=
            mul_le_mul hc2 hE2b' (by positivity) (by positivity)
        _ = Cc ^ 2 * C₁ * 2 ^ p * Cρ' * (1 + u ^ 2) ^ (-(s + 2) / 2) *
            (Real.exp (-(u - a)) * (1 + (u - a) ^ 2) ^ p) := by ring
        _ ≤ Cc ^ 2 * C₁ * 2 ^ p * Cρ' * (1 + u ^ 2) ^ (-(s + 2) / 2) * K :=
            mul_le_mul_of_nonneg_left hKx (by positivity)
        _ = _ := by ring
    nlinarith [hE1, hE2a'', hE2b'']

/-- A Schwartz profile supported in `[a, ∞)` and orthogonal to the normalized half-line exponential
`e_a` has vanishing exponential moment `∫ e^{-y/2} r`. -/
theorem integral_exp_mul_eq_zero_of_inner_eq_zero {a : ℝ} (r : 𝓢(ℝ, ℂ)) (hr : tsupport r ⊆ Ici a)
    (h : ⟪normalizedHalflineExponentialL2 a, r.toLp 2 (volume : Measure ℝ)⟫_ℂ = 0) :
    ∫ y, (Real.exp (-y / 2) : ℂ) * r y = 0 := by
  have hv : ∀ᵐ x : ℝ ∂volume, x < a → (r.toLp 2 (volume : Measure ℝ) : ℝ → ℂ) x = 0 := by
    filter_upwards [SchwartzMap.coeFn_toLp r 2 volume] with x hx hxa
    rw [hx]
    exact image_eq_zero_of_notMem_tsupport fun hm ↦ (not_le.mpr hxa) (hr hm)
  obtain ⟨-, hin⟩ := normalizedHalflineExponentialL2_inner_supported a _ hv
  rw [h] at hin
  have he : (Real.exp (a / 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  have h0 := (mul_eq_zero.mp hin.symm).resolve_left he
  rw [← h0]
  refine integral_congr_ae ?_
  filter_upwards [SchwartzMap.coeFn_toLp r 2 volume] with x hx
  rw [hx]

/-- The pairing with `e_a` of a combination of Schwartz profiles. -/
theorem inner_normalizedHalflineExponentialL2_toLp_sub_smul (a : ℝ) (f g : 𝓢(ℝ, ℂ)) (c : ℂ) :
    ⟪normalizedHalflineExponentialL2 a, (f - c • g).toLp 2 (volume : Measure ℝ)⟫_ℂ =
      ⟪normalizedHalflineExponentialL2 a, f.toLp 2 (volume : Measure ℝ)⟫_ℂ -
        c * ⟪normalizedHalflineExponentialL2 a, g.toLp 2 (volume : Measure ℝ)⟫_ℂ := by
  have h : (f - c • g).toLp 2 (volume : Measure ℝ) =
      f.toLp 2 (volume : Measure ℝ) - c • g.toLp 2 (volume : Measure ℝ) := by
    rw [← SchwartzMap.toLpCLM_apply (𝕜 := ℂ), map_sub, map_smul, SchwartzMap.toLpCLM_apply,
      SchwartzMap.toLpCLM_apply]
  rw [h, inner_sub_right, inner_smul_right]

end PolarQuotient

section PolarConcrete

variable {F : Type*} [Field F] [NumberField F]
  {S : Finset (HeightOneSpectrum (𝓞 F))}

set_option maxSynthPendingDepth 8
set_option quotPrecheck false

local notation "Iₛ" => (SAdeleRing F S)ˣ
local notation "Jₛ" => SIdeleQuotient F S
local notation "J₁" => MonoidHom.ker (sIdeleQuotientNorm F S)
local notation "Q" => continuousSIdeleQuotientNorm F S
local notation "ℓ" => logSIdeleQuotientNorm F S
local notation "μJ" => sLocalQuotientTamagawaMeasure F S
local notation "η" => sLocalNormOneQuotientMeasure F S
local notation "d" => (Real.sqrt (Measure.real η univ) : ℂ)
local notation "ν(" s ")" => intervalSobolevMeasure μJ ℓ 0 0 s
local notation "W(" s ")" => CompactIntervalSobolev μJ ℓ 0 0 s
local notation "νR(" s ")" => intervalSobolevMeasure (volume : Measure ℝ) id 0 0 s
local notation "FlatW(" s ")" => Lp ℂ 2 (intervalSobolevMeasure (volume : Measure ℝ) id 0 0 s)
local notation "FlatL2" => Lp ℂ 2 (volume : Measure ℝ)
local notation "halfPos" => (show (0 : ℝ) < 1 / 2 by norm_num)
local notation "full(" t ", " ht ", " w ", " Λ ")" =>
  Isolated.sLocalFullPWSobolev (F := F) (S := S) (s := t) ht (a := 1 / 2) halfPos w Λ
local notation "include₁" =>
  (ContinuousMonoidHom.mk (Subgroup.subtype (MonoidHom.ker (sIdeleQuotientNorm F S)))
    continuous_subtype_val : J₁ →ₜ* Jₛ)
local notation "expLog" => fun x : ℝ ↦ positiveRealLogEquiv.symm (Multiplicative.ofAdd x)
local notation "circleToComplex" => (⟨Circle.coeHom, continuous_subtype_val⟩ : Circle →ₜ* ℂ)
local notation "chartₛ(" χ ")" =>
  quasiCharacterNormTwist (G := Jₛ) (sIdeleQuotientNorm F S)
    (isProperMap_sIdeleQuotientNorm F S).continuous ((circleToComplex).comp χ)
local notation "phase(" χ ")" => fun ξ : ℝ ↦
  sLocalRhoFactor (chartₛ(χ) ((1 / 2 : ℂ) - ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I))
local notation "M(" χ ")" => SchwartzMap.fourierMultiplierCLM ℂ (phase(χ))
local notation "polar(" t ", " ht ", " w ", " Λ ")" =>
  sLocalInvariantPWSobolev (F := F) (S := S) (s := t) ht (a := 1 / 2) halfPos w Λ

attribute [local instance] instIdeleClassMeasurableSpaceSec1 instIdeleClassT2Sec1
  instIdeleClassLocallyCompactSec1 instSIdeleQuotientMeasurableSpaceSec1
  instNormOneSIdeleQuotientMeasurableSpaceSec1 instSAdeleMeasurableSpaceSec1
  instSIdeleLocallyCompactSec1 instFiniteCompletionUnitsLocallyCompactSec4b
  instSIdeleQuotientBorelSpaceSec1 instSIdeleQuotientT2Sec1
  instSIdeleQuotientLocallyCompactSec1 instSIdeleQuotientSecondCountableSec1
  instSIdeleQuotientHaarMeasureSec1

/-- The Tate-phase multiplier commutes with translations on Schwartz functions:
`M(χ) (r (· - a)) = (M(χ) r)(· - a)` almost everywhere. -/
private theorem fourierMultiplier_criticalPhase_compSub_ae_pc (χ : PontryaginDual Jₛ)
    (U : FlatL2 ≃ₗᵢ[ℂ] FlatL2)
    (hU : ∀ v, ((𝓕 (U v) : FlatL2) : ℝ → ℂ) =ᵐ[volume]
      fun ξ ↦ star (phase(χ) ξ) * ((𝓕 v : FlatL2) : ℝ → ℂ) ξ)
    (r : 𝓢(ℝ, ℂ)) (a : ℝ) :
    (M(χ) (SchwartzMap.compSubConstCLM ℂ a r) : ℝ → ℂ) =ᵐ[volume] fun t ↦ M(χ) r (t - a) := by
  have hmp := measurePreserving_add_right (volume : Measure ℝ) (-a)
  have h2 : (SchwartzMap.compSubConstCLM ℂ a r).toLp 2 (volume : Measure ℝ) =
      Lp.compMeasurePreserving (fun x : ℝ ↦ x + -a) hmp (r.toLp 2) := by
    apply Lp.ext
    refine (SchwartzMap.coeFn_toLp _ 2 volume).trans ?_
    refine EventuallyEq.trans ?_ (Lp.coeFn_compMeasurePreserving _ _).symm
    have h := hmp.quasiMeasurePreserving.ae_eq_comp (SchwartzMap.coeFn_toLp r 2 volume)
    filter_upwards [h] with x hx
    simp only [Function.comp_apply] at hx ⊢
    rw [hx, SchwartzMap.compSubConstCLM_apply, sub_eq_add_neg]
  have h1 := reflected_symm_toLp_schwartz χ U hU (SchwartzMap.compSubConstCLM ℂ a r)
  rw [h2, reflected_symm_comp_add_right χ U hU, reflected_symm_toLp_schwartz χ U hU r] at h1
  have h3 := (SchwartzMap.coeFn_toLp (M(χ) (SchwartzMap.compSubConstCLM ℂ a r)) 2
    (volume : Measure ℝ)).symm
  rw [← h1] at h3
  refine h3.trans ((Lp.coeFn_compMeasurePreserving _ _).trans ?_)
  have h := hmp.quasiMeasurePreserving.ae_eq_comp
    (SchwartzMap.coeFn_toLp (M(χ) r) 2 (volume : Measure ℝ))
  filter_upwards [h] with x hx
  simp only [Function.comp_apply] at hx ⊢
  rw [hx, sub_eq_add_neg]

/-- The logarithm of the norm of `τ (exp x)` is `x`. -/
private theorem logNorm_mk_expLog_defect_pc (τ : ℝ≥0ˣ →ₜ* Iₛ)
    (hτ : RightInverse τ (sIdeleNorm F S)) (x : ℝ) :
    ℓ (QuotientGroup.mk (τ (expLog x)) : Jₛ) = x := by
  have hn := (sIdeleQuotientNorm_mk F S (τ (expLog x))).trans (hτ (expLog x))
  change Real.log ((sIdeleQuotientNorm F S (QuotientGroup.mk (τ (expLog x)))).val : ℝ) = x
  rw [hn]
  have h := congrArg Multiplicative.toAdd
    (positiveRealLogEquiv.apply_symm_apply (Multiplicative.ofAdd x))
  exact (positiveRealLogEquiv_apply _).symm.trans h

/-- The norm of `τ (exp x)` is `exp x`. -/
private theorem norm_mk_expLog_defect_pc (τ : ℝ≥0ˣ →ₜ* Iₛ)
    (hτ : RightInverse τ (sIdeleNorm F S)) (x : ℝ) :
    (((Q) (QuotientGroup.mk (τ (expLog x)) : Jₛ)).val : ℝ) = Real.exp x := by
  have h := logNorm_mk_expLog_defect_pc τ hτ x
  have hpos : 0 < (((Q) (QuotientGroup.mk (τ (expLog x)) : Jₛ)).val : ℝ) :=
    NNReal.coe_pos.mpr (Units.zero_lt _)
  rw [← Real.exp_log hpos]
  congr 1

/-- An almost-everywhere statement for the flat Sobolev measure holds for Lebesgue measure. -/
private theorem ae_volume_of_ae_flatSobolev_defect_pc {s : ℝ} {P : ℝ → Prop}
    (h : ∀ᵐ x ∂νR(s), P x) : ∀ᵐ x ∂(volume : Measure ℝ), P x := by
  have hd : Measurable (intervalSobolevDensity 0 0 s) := by
    unfold intervalSobolevDensity
    fun_prop
  exact Isolated.levelPolarTransport_ae_of_withDensity hd.aemeasurable
    (fun x ↦ mul_pos (lt_max_of_lt_left (Real.exp_pos _))
      (Real.rpow_pos_of_pos (by positivity) _)) h

/-- The inclusion `W(s) → W(0)` is injective. -/
private theorem injective_inclusion_defect_pc {s : ℝ} (Jinc : W(s) →L[ℂ] W(0))
    (hJ : ∀ f, (Jinc f : Jₛ → ℂ) =ᵐ[ν(0)] (f : Jₛ → ℂ)) : Function.Injective Jinc := by
  intro f g hfg
  have hzero : ν(0) = μJ := by
    have hden (x : ℝ) : intervalSobolevDensity 0 0 0 x = 1 := by
      simp [intervalSobolevDensity]
    change (μJ).withDensity (fun q ↦ ENNReal.ofReal (intervalSobolevDensity 0 0 0 (ℓ q))) = μJ
    simp only [hden, ENNReal.ofReal_one]
    exact withDensity_one
  have hac : (ν(s) : Measure Jₛ) ≪ ν(0) := by
    rw [hzero]
    exact withDensity_absolutelyContinuous _ _
  apply Lp.ext
  have h1 : (f : Jₛ → ℂ) =ᵐ[ν(0)] g := by
    have h := hJ f
    rw [hfg] at h
    exact h.symm.trans (hJ g)
  exact hac.ae_eq h1

/-- A compactly supported function vanishes outside a centred interval. -/
private theorem exists_abs_bound_of_hasCompactSupport_pc {f : ℝ → ℂ} (hf : HasCompactSupport f) :
    ∃ R, 0 ≤ R ∧ ∀ x, R < |x| → f x = 0 := by
  obtain ⟨R, hR⟩ := hf.isCompact.isBounded.subset_closedBall 0
  refine ⟨max R 0, le_max_right _ _, fun x hx ↦ image_eq_zero_of_notMem_tsupport fun hmem ↦ ?_⟩
  have h := hR hmem
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at h
  linarith [le_max_left R 0]


set_option maxHeartbeats 3200000 in
/-- Paper: Theorem 12.4.1.1, Step III, pp. 517–519. The polar-free form of L12: in the trivial
angular character the polar-free projections of orders `s` and `0` give the same compressed
traces in the limit. Let `s ≥ 0`, `J : W(s) → W(0)` the inclusion, `L : W(0) → W(s)` the
multiplication by the indicator of the annulus `L⁻¹ ≤ |q| ≤ L` (for all large `L`), `P` and
`P₀` the orthogonal projections onto the polar-free bands `sLocalInvariantPWSobolev` of orders
`s` and `0` and radius `√L`, and `A₀ L` actual order-zero operators of the square-root path, as in
`tendsto_hilbertTrace_weightedProjectionDefect_sqrtPath` with the trivial angular character.
Then `tr ((J P - P₀ J) L A₀ L) → 0`.

The proof: with `Q₀ = 1 - |u₀⟩⟨u₀|` for the unit vector `u₀` of the order-zero polar line,
`tr ((J P - P₀ J) L A₀) = tr ((J P - J) L (A₀ Q₀))`
(`hilbertTrace_polarDefect_eq_comp_complement`). The operator `A₀ Q₀` has the flat factorization
of `A₀` with the rows `R J* Q₀ T* φ_u`, which differ from polar-free band vectors by
`O((1 + u²)^{-(s+2)/4})` (`exists_sq_norm_inclusion_adjoint_polarRow_sub_le`), and the columns of
`A₀`, whose polar-free band approximants carry a moment correction of size
`O(e^{-(u + N/2)/2} (1 + N²)^{s/4})`. The bound
`tendsto_hilbertTrace_projectionDefect_of_columnRowBounds_polar` with `N = log L` and
`T = √N` concludes.
Deviation: the angular type is trivial, the band is the polar-free band, and the path is the
square-root cofinal path of the order-zero theorem. -/
theorem tendsto_hilbertTrace_polarProjectionDefect_sqrtPath {s : ℝ} (hs : 0 ≤ s)
    (τ : ℝ≥0ˣ →ₜ* Iₛ) (hτ : RightInverse τ (sIdeleNorm F S))
    (Φ : BruhatCompactSupport Jₛ)
    (σ γ : ℝ × ℝ → Measure ℝ)
    (Jinc : ℝ → W(s) →L[ℂ] W(0)) (hJ : ∀ L f, (Jinc L f : Jₛ → ℂ) =ᵐ[ν(0)] (f : Jₛ → ℂ))
    (Llift : ℝ → W(0) →L[ℂ] W(s))
    (hL : ∀ᶠ L : ℝ in atTop, ∀ f, (Llift L f : Jₛ → ℂ) =ᵐ[ν(s)]
      {q : Jₛ | (((Q) q).val : ℝ) ∈ Icc L⁻¹ L}.indicator (f : Jₛ → ℂ))
    (A0 : ℝ → nuclearEndomorphisms W(0)) :
    let ε (p : ℝ × ℝ) := (1 + |p.1|)⁻¹
    let path (L : ℝ) := (L, Real.sqrt L)
    let N (q : Jₛ) : ℝ := ((Q) q).val
    let ρ (p : ℝ × ℝ) (q : Jₛ) := Isolated.avgCutoff (σ p) (N q) -
      Isolated.avgCutoff ((σ p).map (Inv.inv : ℝ → ℝ)) (N q)
    let b (p : ℝ × ℝ) (r : ℝ) : ℂ := Isolated.avgCutoff (γ p) r
    let Actual (L : ℝ) (Cn : nuclearEndomorphisms W(0)) : Prop :=
      ∃ (hρ : IsModulatedCutoff Q L (ε (path L)) (ρ (path L)))
        (χ : PontryaginDual Jₛ) (T : W(0) →L[ℂ] FlatL2) (M : FlatL2 →L[ℂ] FlatL2),
        χ.comp include₁ = 1 ∧ (∀ t, χ (QuotientGroup.mk (τ t)) = 1) ∧
        sLocalFullReflectedGenAE τ 1 χ T ∧
        (∀ r, (M r : ℝ → ℂ) =ᵐ[volume] fun x ↦ b (path L) (Real.exp (-x)) * r x) ∧
        L⁻¹ + ε (path L) < L - ε (path L) ∧
        sLocalReflectedPolarLineData (F := F) (S := S) 1 (Real.sqrt L) T ∧
        let R : W(0) →L[ℂ] W(0) :=
          lpCutoffMultiplier ν(0) (ρ (path L)) hρ.measurable hρ.abs_le_one
        let CΦ : W(0) →L[ℂ] W(0) := hardySobolevTestAction μJ Q 0 0 0 le_rfl le_rfl Φ
        Cn.val = (R.comp CΦ).comp (T.adjoint.comp (M.comp T))
    (∀ p, IsProbabilityMeasure (γ p) ∧ γ p (Icc (p.2 - ε p) p.2)ᶜ = 0) →
    (∀ p, ContDiff ℝ (∞ : ℕ∞ω) (b p)) →
    (∀ᶠ L : ℝ in atTop, Actual L (A0 L)) →
    let defectTrace (L : ℝ) : ℂ :=
      let K : Submodule ℂ W(s) := polar(s, hs, 1, Real.sqrt L)
      let K0 : Submodule ℂ W(0) := polar(0, le_rfl, 1, Real.sqrt L)
      letI : CompleteSpace K :=
        Isolated.completeSpace_sLocalInvariantPWSobolev (F := F) (S := S) hs halfPos (1 : PontryaginDual J₁) (Real.sqrt L)
      letI : CompleteSpace K0 :=
        Isolated.completeSpace_sLocalInvariantPWSobolev (F := F) (S := S) (s := 0) le_rfl halfPos (1 : PontryaginDual J₁) (Real.sqrt L)
      let E := ((Jinc L).comp K.starProjection - K0.starProjection.comp (Jinc L)).comp (Llift L)
      hilbertTrace ⟨E * (A0 L).val, mul_mem_nuclearEndomorphisms_left E (A0 L)⟩
    Tendsto defectTrace atTop (𝓝 0) := by
  intro ε path N ρ b Actual hγ hbs hAct defectTrace
  classical
  -- The flat factorization (L11).
  have h11 := exists_sLocalFullReflected_flatFactorization_orderZero τ hτ (1 : PontryaginDual J₁) Φ
  obtain ⟨χ₀, Lf, U₀, k, u₁, v₁, u₂, H, ψ, CH, Cψ, h11⟩ := h11
  obtain ⟨hχ₀, hsec₀, hLf, -, -, hkc, hu₁c, hv₁c, hu₂c, -, hH0, hH1, hψ0, hψ1, hCH, hCψ,
    hFac⟩ := h11
  -- The adjoint of the reflected coordinates (L10).
  have h10 := exists_sLocalFullReflectedCoordinates_adjoint_eq_lift τ hτ (1 : PontryaginDual J₁)
  obtain ⟨Qr, Lr, Ur, -, hr1, hr2⟩ := h10
  obtain ⟨hLr, hUr, -⟩ := hr1 χ₀ hχ₀ hsec₀
  -- The uniform reflected coordinates and the weighted lift.
  have hcoord := exists_sLocalFullReflectedCoordinates_uniform_orderZero (F := F) (S := S) τ hτ
    (1 : PontryaginDual J₁)
  obtain ⟨χc, Qc, Lfc, Uc, hcoord⟩ := hcoord
  obtain ⟨hχc, hsecc, -, -, hLfc, hUc, hTc, hBands⟩ := hcoord
  have hχeq : χc = χ₀ :=
    pontryaginDual_sIdeleQuotient_eq_of_section τ hτ (hχc.trans hχ₀.symm) hsecc hsec₀
  rw [hχeq] at hLfc hUc hTc
  obtain ⟨Ls, hLs⟩ := exists_sLocalWeightedLogCharacterLift τ hτ 0 0 s χ₀
  -- Supports of the compactly supported factors.
  let uu : Fin 2 → 𝓢(ℝ, ℂ) := ![u₁, u₂]
  have hHu : ∀ j : Fin 2, H j = M(χ₀) (uu j) := Fin.forall_fin_two.mpr ⟨hH0, hH1⟩
  have huuc : ∀ j : Fin 2, HasCompactSupport (uu j) := Fin.forall_fin_two.mpr ⟨hu₁c, hu₂c⟩
  have hψc : ∀ j : Fin 2, HasCompactSupport (ψ j) :=
    Fin.forall_fin_two.mpr ⟨hψ0 ▸ hv₁c, hψ1 ▸ hkc⟩
  obtain ⟨R₁, hR₁, hR₁z⟩ := exists_abs_bound_of_hasCompactSupport_pc (huuc 0)
  obtain ⟨R₂, hR₂, hR₂z⟩ := exists_abs_bound_of_hasCompactSupport_pc (huuc 1)
  obtain ⟨R₃, hR₃, hR₃z⟩ := exists_abs_bound_of_hasCompactSupport_pc (hψc 0)
  obtain ⟨R₄, hR₄, hR₄z⟩ := exists_abs_bound_of_hasCompactSupport_pc (hψc 1)
  let Msupp : ℝ := max (max R₁ R₂) (max R₃ R₄)
  have hMsupp : 0 ≤ Msupp := le_max_of_le_left (le_max_of_le_left hR₁)
  have huuz : ∀ (j : Fin 2) (x : ℝ), Msupp < |x| → uu j x = 0 := Fin.forall_fin_two.mpr
    ⟨fun x hx ↦ hR₁z x (lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hx),
     fun x hx ↦ hR₂z x (lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hx)⟩
  have hψz : ∀ (j : Fin 2) (x : ℝ), Msupp < |x| → ψ j x = 0 := Fin.forall_fin_two.mpr
    ⟨fun x hx ↦ hR₃z x (lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hx),
     fun x hx ↦ hR₄z x (lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hx)⟩
  -- The reflected kernels `ψ⋆ (x) = conj (ψ (-x))`.
  have hψsc (j : Fin 2) : HasCompactSupport (fun x ↦ star (ψ j (-x))) :=
    ((hψc j).comp_homeomorph (Homeomorph.neg ℝ)).comp_left (star_zero _)
  let ψs (j : Fin 2) : 𝓢(ℝ, ℂ) := (hψsc j).toSchwartzMap
    (Complex.conjCLE.contDiff.comp (((ψ j).smooth ⊤).comp contDiff_neg))
  -- The inclusions are all equal.
  have hJeq (L : ℝ) : Jinc L = Jinc 0 := by
    ext1 f
    exact Lp.ext ((hJ L f).trans (hJ 0 f).symm)
  -- Approximants of the half-line exponential.
  obtain ⟨Cρ, hCρ0, happrox⟩ := exists_halflineExponential_reflectedApproximants χ₀ Ur hUr s
  -- The row constants.
  choose Crow hCrow0 hCrow using fun j : Fin 2 ↦
    exists_sq_norm_inclusion_adjoint_polarRow_sub_le hs τ hτ χ₀ Ur hUr Lr hLr (Jinc 0) (hJ 0)
      Ls hLs ((ψ j).smooth 1) (hψc j) hMsupp (hψz j) Cρ
  let Cr : ℝ := ∑ j, Crow j
  have hCr (j : Fin 2) : Crow j ≤ Cr :=
    Finset.single_le_sum (fun j _ ↦ hCrow0 j) (Finset.mem_univ j)
  -- The column constants.
  choose Cu hCu using fun j : Fin 2 ↦ (uu j).continuous.bounded_above_of_compact_support (huuc j)
  let Cu' : ℝ := |Cu 0| + |Cu 1|
  have hCu' (j : Fin 2) (x : ℝ) : ‖uu j x‖ ≤ Cu' := by
    refine (hCu j x).trans ?_
    fin_cases j
    · exact (le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _))
    · exact (le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _))
  let Ce : ℝ := 2 * (2 * Msupp * Cu' * Real.exp (Msupp / 2)) ^ 2 * (2 ^ (s / 2) * Cρ)
  have hCe : 0 ≤ Ce := by positivity
  -- The flat masks.
  let σ' : ℝ → Jₛ := fun t ↦ QuotientGroup.mk (τ (expLog t))
  have hσ'c : Continuous σ' := QuotientGroup.continuous_mk.comp
    (τ.continuous.comp (positiveRealLogEquiv.symm.continuous.comp continuous_ofAdd))
  let ρf (L t : ℝ) : ℝ := ρ (path L) (σ' t)
  let mask (L t : ℝ) : ℂ := (Icc (-Real.log L) (Real.log L)).indicator (fun t ↦ (ρf L t : ℂ)) t
  have hρρf (L : ℝ) (q : Jₛ) : ρ (path L) q = ρf L (ℓ q) := by
    have hNq : N (σ' (ℓ q)) = N q := by
      change (((Q) (QuotientGroup.mk (τ (expLog (ℓ q))) : Jₛ)).val : ℝ) = N q
      rw [norm_mk_expLog_defect_pc τ hτ]
      exact Real.exp_log (NNReal.coe_pos.mpr (Units.zero_lt _))
    change _ = Isolated.avgCutoff (σ (path L)) (N (σ' (ℓ q))) -
      Isolated.avgCutoff ((σ (path L)).map (Inv.inv : ℝ → ℝ)) (N (σ' (ℓ q)))
    rw [hNq]
  have hmask : ∀ᶠ L : ℝ in atTop, (∀ t, ‖mask L t‖ ≤ 1) ∧
      (∀ t, |t| ≤ Real.log L - 1 → mask L t = 1) := by
    filter_upwards [hAct, eventually_ge_atTop (2 : ℝ)] with L hActL hL2
    obtain ⟨hρ, -⟩ := hActL
    refine ⟨fun t ↦ ?_, fun t ht ↦ ?_⟩
    · by_cases ht : t ∈ Icc (-Real.log L) (Real.log L)
      · simp only [mask, indicator_of_mem ht, Complex.norm_real, Real.norm_eq_abs]
        exact hρ.abs_le_one _
      · simp only [mask, indicator_of_notMem ht, norm_zero, zero_le_one]
    · have hlog : 0 < Real.log L := Real.log_pos (by linarith)
      have htI : t ∈ Icc (-Real.log L) (Real.log L) :=
        ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
      simp only [mask, indicator_of_mem htI]
      have hone := hρ.eq_one (x := σ' t) ?_
      · change ((ρ (path L) (σ' t) : ℝ) : ℂ) = 1
        rw [hone, Pi.one_apply, Complex.ofReal_one]
      · change (((Q) (σ' t)).val : ℝ) ∈ Icc (L⁻¹ + ε (path L)) (L - ε (path L))
        rw [norm_mk_expLog_defect_pc τ hτ]
        have hL0 : 0 < L := by linarith
        have hεle : ε (path L) ≤ L⁻¹ := by
          change (1 + |L|)⁻¹ ≤ L⁻¹
          exact inv_anti₀ hL0 (by rw [abs_of_pos hL0]; linarith)
        have hLinv : L⁻¹ ≤ 1 / 2 := by
          rw [inv_le_comm₀ hL0 (by norm_num)]
          linarith
        have he : 2 < Real.exp 1 := by
          have := Real.add_one_lt_exp (one_ne_zero (α := ℝ))
          linarith
        have ht1 : t ≤ Real.log L - 1 := le_trans (le_abs_self t) ht
        have ht2 : 1 - Real.log L ≤ t := by linarith [neg_abs_le t]
        constructor
        · have h1 : Real.exp (1 - Real.log L) ≤ Real.exp t := Real.exp_le_exp.mpr ht2
          rw [Real.exp_sub, Real.exp_log hL0] at h1
          have h2 : 2 / L ≤ Real.exp 1 / L := div_le_div_of_nonneg_right he.le hL0.le
          have h3 : 2 / L = L⁻¹ + L⁻¹ := by ring
          linarith
        · have h1 : Real.exp t ≤ Real.exp (Real.log L - 1) := Real.exp_le_exp.mpr ht1
          rw [Real.exp_sub, Real.exp_log hL0] at h1
          have h2 : L / Real.exp 1 ≤ L / 2 :=
            div_le_div_of_nonneg_left hL0.le (by norm_num) he.le
          linarith
  have hmask0 : ∀ᶠ L : ℝ in atTop, ∀ t, Real.log L < |t| → mask L t = 0 :=
    Eventually.of_forall fun L t ht ↦ indicator_of_notMem
      (fun (h : t ∈ Icc (-Real.log L) (Real.log L)) ↦ (not_le.mpr ht) (abs_le.mpr ⟨h.1, h.2⟩)) _
  have hHdecay (j : Fin 2) (K : ℕ) : ∃ C, ∀ t, ‖H j t‖ ≤ C * (1 + |t|) ^ (-(K : ℝ)) :=
    schwartz_norm_le_one_add_abs_rpow_neg (H j) K
  -- The polar-free bands and the complement of the polar line.
  let Kb (L : ℝ) : Submodule ℂ W(s) := polar(s, hs, 1, Real.sqrt L)
  have hKc (L : ℝ) : CompleteSpace (Kb L) :=
    Isolated.completeSpace_sLocalInvariantPWSobolev (F := F) (S := S) hs halfPos (1 : PontryaginDual J₁) (Real.sqrt L)
  let Pb (L : ℝ) : W(s) →L[ℂ] W(s) :=
    letI := hKc L
    (Kb L).starProjection
  let K0 (L : ℝ) : Submodule ℂ W(0) := polar(0, le_rfl, 1, Real.sqrt L)
  have hK0c (L : ℝ) : CompleteSpace (K0 L) :=
    Isolated.completeSpace_sLocalInvariantPWSobolev (F := F) (S := S) (s := 0) le_rfl halfPos (1 : PontryaginDual J₁) (Real.sqrt L)
  let V0 (L : ℝ) : Submodule ℂ W(0) := full(0, le_rfl, 1, Real.sqrt L)
  have hline (L : ℝ) : (V0 L ⊓ (K0 L)ᗮ).HasOrthogonalProjection :=
    Isolated.hasOrthogonalProjection_polarComplement (F := F) (S := S) (s := 0) le_rfl halfPos (1 : PontryaginDual J₁) (Real.sqrt L)
  let Q0 (L : ℝ) : W(0) →L[ℂ] W(0) :=
    letI := hline L
    1 - (V0 L ⊓ (K0 L)ᗮ).starProjection
  let A' (L : ℝ) : nuclearEndomorphisms W(0) :=
    ⟨(A0 L).val * Q0 L, mul_mem_nuclearEndomorphisms_right (Q0 L) (A0 L)⟩
  -- Step 1: the trace identity.
  have hEq : ∀ᶠ L : ℝ in atTop, defectTrace L =
      hilbertTrace ⟨((Jinc L).comp (Pb L) - Jinc L).comp (Llift L) * (A' L).val,
        mul_mem_nuclearEndomorphisms_left _ (A' L)⟩ := by
    filter_upwards [hAct, eventually_ge_atTop (2 : ℝ)] with L hActL hL2
    obtain ⟨hρ, χ, T, M, hχ, hsec, hGen, hM, -, hLine, hOp⟩ := hActL
    have hL0 : 0 < L := by linarith
    have hB : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL0
    let : IsProbabilityMeasure (γ (path L)) := (hγ (path L)).1
    have hbB : ∀ r, Real.sqrt L < r → b (path L) r = 0 := fun r hr ↦ by
      change (Isolated.avgCutoff (γ (path L)) r : ℂ) = 0
      rw [Isolated.avgCutoff_eq_zero _ (hγ (path L)).2 hr, Complex.ofReal_zero]
    have hTadj := ((hr2 (Real.sqrt L) hB).2 χ hχ hsec T hGen hLine.1).2
    have hMadj : M.adjoint = M :=
      adjoint_eq_self_of_ae_mul (g := fun x ↦ b (path L) (Real.exp (-x)))
        (fun x ↦ Complex.conj_ofReal _) M hM
    letI := hKc L
    letI := hK0c L
    letI := hline L
    have hPs : ∀ f, Q0 L (Jinc L (Pb L f)) = Jinc L (Pb L f) := by
      intro f
      have hmem : Jinc L (Pb L f) ∈ K0 L :=
        inclusion_mem_sLocalInvariantPWSobolev (F := F) (S := S) hs (1 : PontryaginDual J₁) _ (Jinc L) (hJ L)
          ((Kb L).starProjection_apply_mem f)
      have h0 : (V0 L ⊓ (K0 L)ᗮ).starProjection (Jinc L (Pb L f)) = 0 :=
        (Submodule.starProjection_apply_eq_zero_iff _).mpr ((Submodule.mem_orthogonal _ _).mpr
          fun l hl ↦ Submodule.inner_left_of_mem_orthogonal hmem hl.2)
      change Jinc L (Pb L f) - (V0 L ⊓ (K0 L)ᗮ).starProjection (Jinc L (Pb L f)) = _
      rw [h0, sub_zero]
    have hV : V0 L = K0 L ⊔ (V0 L ⊓ (K0 L)ᗮ) :=
      (Isolated.sLocalPWSobolev_polarComplement (F := F) (S := S) (s := 0) le_rfl halfPos
        (1 : PontryaginDual J₁) (Real.sqrt L)).2.1
    have hA : (A0 L).val * ((K0 L).starProjection - Q0 L) = 0 := by
      ext1 f
      have hg := starProjection_sub_complementLine_mem_orthogonal (K0 L) (V0 L) hV f
      have hMT : M (T (((K0 L).starProjection - Q0 L) f)) = 0 := by
        refine ext_inner_left ℂ fun w ↦ ?_
        rw [inner_zero_right, ← ContinuousLinearMap.adjoint_inner_left, hMadj,
          ← ContinuousLinearMap.adjoint_inner_left]
        have hvan : ∀ᵐ x : ℝ ∂volume, x < -Real.log (Real.sqrt L) →
            (M w : ℝ → ℂ) x = 0 := by
          filter_upwards [hM w] with x hx hlt
          rw [hx]
          have hb0 : b (path L) (Real.exp (-x)) = 0 := by
            refine hbB _ ?_
            have h1 : Real.exp (Real.log (Real.sqrt L)) < Real.exp (-x) :=
              Real.exp_lt_exp.mpr (by linarith)
            rwa [Real.exp_log hB] at h1
          rw [hb0, zero_mul]
        exact Submodule.inner_right_of_mem_orthogonal (hTadj (M w) hvan).1 hg
      rw [ContinuousLinearMap.zero_apply]
      change (A0 L).val (((K0 L).starProjection - Q0 L) f) = 0
      rw [hOp]
      simp only [ContinuousLinearMap.comp_apply, hMT, map_zero]
    exact hilbertTrace_polarDefect_eq_comp_complement (Jinc L) (Llift L) (Pb L)
      (K0 L).starProjection (Q0 L) (A0 L) hPs hA
  -- Step 2: the bound.
  have hTM : ∀ᶠ L : ℝ in atTop, Msupp + 1 ≤ √(Real.log L) :=
    (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop _
  have key := tendsto_hilbertTrace_projectionDefect_of_columnRowBounds_polar hs
    (fun j ↦ (H j : ℝ → ℂ)) hHdecay (N := fun L ↦ Real.log L) (T := fun L ↦ √(Real.log L))
    Real.tendsto_log_atTop (tendsto_sqrt_div_self_atTop.comp Real.tendsto_log_atTop) hMsupp hTM
    ((tendsto_one_add_sq_rpow_mul_exp_neg_sqrt hs).comp Real.tendsto_log_atTop) mask
    (hmask.mono fun _ h ↦ h.1) hmask0 (hmask.mono fun _ h ↦ h.2) Cr Ce hCe Jinc Llift Pb A' ?_
  · exact key.congr' (hEq.mono fun L h ↦ h.symm)
  have := hasTemperateGrowth_intervalSobolevMeasure s
  filter_upwards [hAct, eventually_ge_atTop (2 : ℝ), hL, hTM] with L hActL hL2 hLL hTML
  obtain ⟨hρ, χ, T, M, hχ, hsec, hGen, hM, -, hLine, hOp⟩ := hActL
  have hL0 : 0 < L := by linarith
  let B : ℝ := Real.sqrt L
  have hB : 0 < B := Real.sqrt_pos.mpr hL0
  have hlogB : Real.log B = Real.log L / 2 := Real.log_sqrt hL0.le
  let : IsProbabilityMeasure (γ (path L)) := (hγ (path L)).1
  have hbB : ∀ r, B < r → b (path L) r = 0 := fun r hr ↦ by
    change (Isolated.avgCutoff (γ (path L)) r : ℂ) = 0
    rw [Isolated.avgCutoff_eq_zero _ (hγ (path L)).2 hr, Complex.ofReal_zero]
  -- The spatial mask on the line.
  have hρfm : Measurable (ρf L) := hρ.measurable.comp hσ'c.measurable
  have hρfb : ∀ t, |ρf L t| ≤ 1 := fun t ↦ hρ.abs_le_one _
  have hρfT : ∀ t, Real.log L < t → ρf L t = 0 := by
    intro t ht
    by_contra hne
    have hmem : σ' t ∈ tsupport (ρ (path L)) := subset_closure (mem_support.mpr hne)
    have hle : (((Q) (σ' t)).val : ℝ) ≤ L := (hρ.support_subset hmem).2
    rw [norm_mk_expLog_defect_pc τ hτ] at hle
    have hlt := Real.exp_lt_exp.mpr ht
    rw [Real.exp_log hL0] at hlt
    linarith
  obtain ⟨Mρ, hMρ⟩ := exists_l2Multiplier (volume : Measure ℝ) (fun t ↦ (ρf L t : ℂ))
    (Complex.measurable_ofReal.comp hρfm).aestronglyMeasurable 1 (fun t ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact hρfb t)
  let R0 : W(0) →L[ℂ] W(0) :=
    lpCutoffMultiplier ν(0) (ρ (path L)) hρ.measurable hρ.abs_le_one
  have hR0 : ∀ v, (R0 v : Jₛ → ℂ) =ᵐ[ν(0)] fun q ↦ (ρf L (ℓ q) : ℂ) * v q := fun v ↦ by
    filter_upwards [lpCutoffMultiplier_apply ν(0) (ρ (path L)) hρ.measurable hρ.abs_le_one v]
      with q hq
    rw [hq, hρρf]
  have hFacL := hFac B hB χ hχ hsec T hGen hLine.1 (b (path L)) hbB M hM (ρf L)
    (Real.log L) hρfm hρfb hρfT R0 hR0 Mρ hMρ
  -- The polar line.
  have hTadj := ((hr2 B hB).2 χ hχ hsec T hGen hLine.1).2
  obtain ⟨u₀', hTu₀, hu₀n, hSpan, hu₀adj⟩ := hLine.2 rfl
  obtain ⟨u₀, hu₀def⟩ : ∃ u₀ : W(0), u₀ = u₀'.val := ⟨u₀'.val, rfl⟩
  rw [← hu₀def] at hTu₀ hu₀n hSpan hu₀adj
  set a : ℝ := -Real.log B with ha_def
  have ha : a = -(Real.log L / 2) := by rw [ha_def, hlogB]
  set r := normalizedHalflineExponentialL2 a with hr_def
  have hr0 : ∀ᵐ x : ℝ ∂volume, x < -Real.log B → r x = 0 :=
    normalizedHalflineExponentialL2_ae_zero_lt a
  have hu₀ : u₀ = Lr (Ur.symm r) := hu₀adj.symm.trans (hTadj r hr0).2.1
  letI := hKc L
  letI := hK0c L
  letI := hline L
  have hQ0 (w : W(0)) : Q0 L w = w - ⟪u₀, w⟫_ℂ • u₀ := by
    have hproj : (V0 L ⊓ (K0 L)ᗮ).starProjection w = ⟪u₀, w⟫_ℂ • u₀ := by
      refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ ?_
      · change _ ∈ (Isolated.sLocalFullPWSobolev (F := F) (S := S) (s := 0) le_rfl halfPos
          (1 : PontryaginDual J₁) B ⊓ (sLocalInvariantPWSobolev (F := F) (S := S) (s := 0)
            le_rfl halfPos (1 : PontryaginDual J₁) B)ᗮ)
        rw [hSpan]
        exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
      · intro v hv
        change v ∈ (Isolated.sLocalFullPWSobolev (F := F) (S := S) (s := 0) le_rfl halfPos
          (1 : PontryaginDual J₁) B ⊓ (sLocalInvariantPWSobolev (F := F) (S := S) (s := 0)
            le_rfl halfPos (1 : PontryaginDual J₁) B)ᗮ) at hv
        rw [hSpan] at hv
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
        rw [inner_smul_right, inner_sub_left, inner_smul_left, inner_self_eq_norm_sq_to_K, hu₀n,
          inner_conj_symm]
        simp
    change w - (V0 L ⊓ (K0 L)ᗮ).starProjection w = _
    rw [hproj]
  -- The approximant of `e_a`.
  obtain ⟨ρL, hρLc, hρLs, hρLin, hρLn, hρLmi, hρLm⟩ :=
    happrox a ((1 + a ^ 2) ^ (-(s + 2) / 2)) (by positivity)
  let Gρ : FlatW(s) := (M(χ₀) ρL).toLp 2 νR(s)
  have hGρ9 : (Gρ : ℝ → ℂ) =ᵐ[volume] M(χ₀) ρL :=
    ae_volume_of_ae_flatSobolev_defect_pc (SchwartzMap.coeFn_toLp _ 2 νR(s))
  have hGρ : (Gρ : ℝ → ℂ) =ᵐ[volume] (Ur.symm (ρL.toLp 2 (volume : Measure ℝ)) : ℝ → ℂ) := by
    rw [reflected_symm_toLp_schwartz χ₀ Ur hUr ρL]
    exact hGρ9.trans (SchwartzMap.coeFn_toLp _ 2 volume).symm
  -- Polar-free band vectors: profiles in `[a, ∞)` corrected by their `e_a` coefficient.
  have hcomb (f : 𝓢(ℝ, ℂ)) (hfc : HasCompactSupport f) (hfs : tsupport f ⊆ Ici a)
      (Gf : FlatW(s)) (hGf : (Gf : ℝ → ℂ) =ᵐ[volume] M(χ₀) f) :
      Ls (Gf - ⟪r, f.toLp 2 (volume : Measure ℝ)⟫_ℂ • Gρ) ∈ Kb L := by
    obtain ⟨c, hc⟩ : ∃ c : ℂ, c = ⟪r, f.toLp 2 (volume : Measure ℝ)⟫_ℂ := ⟨_, rfl⟩
    rw [← hc]
    have hcρ : HasCompactSupport (c • ρL : 𝓢(ℝ, ℂ)) :=
      hρLc.mono fun y hy h ↦ hy (by simp [h])
    have hs' : tsupport (f - c • ρL : 𝓢(ℝ, ℂ)) ⊆ Ici a := by
      refine closure_minimal (fun y hy ↦ ?_) isClosed_Ici
      by_contra hya
      apply hy
      have h1 : f y = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hya (hfs h)
      have h2 : ρL y = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hya (hρLs h)
      simp [h1, h2]
    have hin : ⟪r, (f - c • ρL).toLp 2 (volume : Measure ℝ)⟫_ℂ = 0 := by
      rw [inner_normalizedHalflineExponentialL2_toLp_sub_smul, hρLin, mul_one, hc, sub_self]
    refine weightedLift_reflected_mem_sLocalInvariantPWSobolev hs τ hτ (1 : PontryaginDual J₁) χ₀ hsec₀ Qc Lfc Uc
      hLfc hUc hTc hB (hBands B hB).1 Ls hLs (f - c • ρL) (hfc.sub hcρ) hs'
      (integral_exp_mul_eq_zero_of_inner_eq_zero _ hs' hin) _ ?_
    filter_upwards [ae_volume_of_ae_flatSobolev_defect_pc (Lp.coeFn_sub Gf (c • Gρ)),
      ae_volume_of_ae_flatSobolev_defect_pc (Lp.coeFn_smul c Gρ), hGf, hGρ9] with y h1 h2 h3 h4
    rw [h1, Pi.sub_apply, h2, Pi.smul_apply, h3, h4, map_sub, map_smul]
    simp only [SchwartzMap.sub_apply, SchwartzMap.smul_apply]
  -- The operators, columns and rows.
  let X (j : Fin 2) : FlatL2 →L[ℂ] W(0) := Lf.toContinuousLinearMap.comp (Mρ.comp (CH j))
  let Y (j : Fin 2) : W(0) →L[ℂ] FlatL2 := (Cψ j).comp (M.comp (T.comp (Q0 L)))
  let R' : W(s) →L[ℂ] W(s) := 1 - Pb L
  let Zc : FlatL2 →L[ℂ] W(s) := R'.comp ((Llift L).comp (Lf.toContinuousLinearMap.comp Mρ))
  let Zr : W(s) →L[ℂ] FlatL2 := M.comp (T.comp ((Q0 L).comp ((Jinc L).comp R')))
  let τH (j : Fin 2) (u : ℝ) : FlatL2 := (SchwartzMap.compSubConstCLM ℂ u (H j)).toLp 2
  let ψb (j : Fin 2) (u : ℝ) : FlatL2 := (SchwartzMap.compSubConstCLM ℂ u (ψs j)).toLp 2
  have hv (j : Fin 2) (u : ℝ) :
      (Mρ (τH j u) : ℝ → ℂ) =ᵐ[volume] fun t ↦ (ρf L t : ℂ) * H j (t - u) := by
    filter_upwards [hMρ (τH j u), SchwartzMap.coeFn_toLp
      (SchwartzMap.compSubConstCLM ℂ u (H j)) 2 (volume : Measure ℝ)] with t h1 h2
    rw [h1, h2, SchwartzMap.compSubConstCLM_apply]
  -- The row vectors are `R J* T* φ_u = R J* Lf (U* φ_u)`.
  let bb : ℝ → ℂ := fun y ↦ b (path L) (Real.exp (-y))
  have hbbS : ContDiff ℝ (∞ : ℕ∞ω) bb :=
    (hbs (path L)).comp (Real.contDiff_exp.comp contDiff_neg)
  have hbbC : Continuous bb := hbbS.continuous
  have hbbA : ∀ y, y < -(Real.log L / 2) → bb y = 0 := by
    intro y hy
    refine hbB _ ?_
    have h1 : Real.exp (Real.log B) < Real.exp (-y) := Real.exp_lt_exp.mpr (by linarith)
    rwa [Real.exp_log hB] at h1
  have hφ (j : Fin 2) (u : ℝ) := memLp_row hbbC (ψ j).continuous (hψc j) u 2
  have hMadj : M.adjoint = M :=
    adjoint_eq_self_of_ae_mul (g := fun x ↦ b (path L) (Real.exp (-x)))
      (fun x ↦ Complex.conj_ofReal _) M hM
  have hR'adj : R'.adjoint = R' :=
    ((IsSelfAdjoint.one (R := W(s) →L[ℂ] W(s))).sub (isSelfAdjoint_starProjection (Kb L))).adjoint_eq
  have hMψ (j : Fin 2) (u : ℝ) : M (ψb j u) = (hφ j u).toLp _ := by
    apply Lp.ext
    filter_upwards [hM (ψb j u), SchwartzMap.coeFn_toLp
      (SchwartzMap.compSubConstCLM ℂ u (ψs j)) 2 (volume : Measure ℝ),
      (hφ j u).coeFn_toLp] with y h1 h2 h3
    rw [h1, h2, h3, SchwartzMap.compSubConstCLM_apply]
    change bb y * star (ψ j (-(y - u))) = bb y * star (ψ j (u - y))
    rw [neg_sub]
  have hvan (j : Fin 2) (u : ℝ) : ∀ᵐ x : ℝ ∂volume, x < -Real.log B →
      ((hφ j u).toLp _ : ℝ → ℂ) x = 0 := by
    filter_upwards [(hφ j u).coeFn_toLp] with x hx hlt
    rw [hx, hbbA x (by rw [← hlogB]; exact hlt), zero_mul]
  have hQ0adj : (Q0 L).adjoint = Q0 L :=
    ((IsSelfAdjoint.one (R := W(0) →L[ℂ] W(0))).sub
      (isSelfAdjoint_starProjection (V0 L ⊓ (K0 L)ᗮ))).adjoint_eq
  have hrowEq (j : Fin 2) (u : ℝ) : Zr.adjoint (ψb j u) =
      R' ((Jinc L).adjoint (Q0 L (Lr (Ur.symm ((hφ j u).toLp _))))) := by
    simp only [Zr, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_apply, hMadj,
      hR'adj, hQ0adj, hMψ, (hTadj _ (hvan j u)).2.1]
  have hFacA : (A' L).val = ∑ j, (X j).comp (Y j) := by
    change (A0 L).val * Q0 L = _
    rw [hOp.trans hFacL]
    ext1 f
    simp only [Fin.sum_univ_two, X, Y, ContinuousLinearMap.mul_apply,
      ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply]
  refine ⟨X, Y, fun j u ↦ Zc (τH j u), fun j u ↦ Zr.adjoint (ψb j u),
    injective_inclusion_defect_pc (Jinc L) (hJ L), (Kb L).isIdempotentElem_starProjection.eq,
    hFacA, fun j f ↦ adjoint_comp_l2Convolution_ae Zc (H j) (CH j) (hCH j) f,
    fun j f ↦ l2Convolution_comp_apply_ae Zr (ψ j) (ψs j) (fun x ↦ rfl) (Cψ j) (hCψ j) f,
    fun j ↦ ⟨Zc.continuous.comp (continuous_toLp_compSubConstCLM (H j)),
      Zr.adjoint.continuous.comp (continuous_toLp_compSubConstCLM (ψs j))⟩, ?_, ?_, ?_, ?_⟩
  · -- Columns: the masked energy.
    intro j u
    exact sq_norm_complement_annularLift_orderZeroLift_maskedTranslate_le_indicator τ hτ χ₀ Lf
      hLf hL0 (Llift L) hLL (Kb L) (Mρ (τH j u)) (hv j u)
  · -- Columns on the plateau: the leakage and the moment correction.
    intro j u hu₁ _
    let rc : 𝓢(ℝ, ℂ) := SchwartzMap.compSubConstCLM ℂ u (uu j)
    let Gc : FlatW(s) := (M(χ₀) rc).toLp 2 νR(s)
    have hGc9 : (Gc : ℝ → ℂ) =ᵐ[volume] M(χ₀) rc :=
      ae_volume_of_ae_flatSobolev_defect_pc (SchwartzMap.coeFn_toLp _ 2 νR(s))
    have hGc : (Gc : ℝ → ℂ) =ᵐ[volume] fun t ↦ H j (t - u) := by
      refine hGc9.trans ?_
      rw [hHu j]
      exact fourierMultiplier_criticalPhase_compSub_ae_pc χ₀ Ur hUr (uu j) u
    have hrcc : HasCompactSupport rc := by
      have hcomp : (rc : ℝ → ℂ) = uu j ∘ Homeomorph.subRight u := rfl
      rw [hcomp]
      exact (huuc j).comp_homeomorph _
    have hrcs : tsupport rc ⊆ Ici (-Real.log B) := by
      refine closure_minimal (fun x hx ↦ ?_) isClosed_Ici
      have hx' : uu j (x - u) ≠ 0 := hx
      have habs : |x - u| ≤ Msupp := by
        by_contra hlt
        exact hx' (huuz j _ (not_le.mp hlt))
      rw [mem_Ici, hlogB]
      linarith [neg_abs_le (x - u)]
    have hk0 := hcomb rc hrcc hrcs Gc hGc9
    obtain ⟨c, hc_def⟩ : ∃ c : ℂ, c = ⟪r, rc.toLp 2 (volume : Measure ℝ)⟫_ℂ := ⟨_, rfl⟩
    have hk : Ls (Gc - c • Gρ) ∈ Kb L := by rw [hc_def]; exact hk0
    have hle := norm_one_sub_starProjection_apply_le (Kb L) (Llift L (Lf (Mρ (τH j u))))
      (Ls (Gc - c • Gρ)) hk
    have hEout := sq_norm_annularLift_orderZeroLift_maskedTranslate_sub_eq_indicator τ hτ χ₀ Lf
      hLf hL0 (Llift L) hLL Ls hLs (Mρ (τH j u)) (hv j u) Gc hGc
    have hGρn : ‖Ls Gρ‖ ^ 2 ≤ 2 ^ (s / 2) * (1 + a ^ 2) ^ (s / 2) * Cρ := by
      rw [sq_norm_weightedLift_eq τ hτ χ₀ Ls hLs Gρ]
      have hcongr : ∫ t, (1 + t ^ 2) ^ (s / 2) * ‖(Gρ : ℝ → ℂ) t‖ ^ 2 =
          ∫ t, (1 + t ^ 2) ^ (s / 2) *
            ‖(Ur.symm (ρL.toLp 2 (volume : Measure ℝ)) : ℝ → ℂ) t‖ ^ 2 :=
        integral_congr_ae (hGρ.mono fun t ht ↦ by simp only [ht])
      rw [hcongr]
      exact (integral_weight_le_peetre_moment hs (Lp.aestronglyMeasurable _) a hρLmi).trans
        (mul_le_mul_of_nonneg_left hρLm (by positivity))
    have hrcL : (rc.memLp 2 volume).toLp rc = rc.toLp 2 (volume : Measure ℝ) :=
      Lp.ext ((rc.memLp 2 volume).coeFn_toLp.trans (SchwartzMap.coeFn_toLp rc 2 volume).symm)
    have hcb := (norm_inner_normalizedHalflineExponentialL2_le (a := a) (u := u) (M := Msupp)
      (C := Cu') hMsupp (by positivity) (rc.memLp 2 volume) (fun y ↦ ?_)).1
    · rw [hrcL, ← hc_def] at hcb
      have hc2 : ‖c‖ ^ 2 ≤ (2 * Msupp * Cu' * Real.exp (Msupp / 2)) ^ 2 * Real.exp (-(u - a)) := by
        have h := pow_le_pow_left₀ (norm_nonneg _) hcb 2
        calc ‖c‖ ^ 2 ≤ (2 * Msupp * Cu' * Real.exp (Msupp / 2) * Real.exp (-(u - a) / 2)) ^ 2 := h
          _ = (2 * Msupp * Cu' * Real.exp (Msupp / 2)) ^ 2 *
              (Real.exp (-(u - a) / 2) * Real.exp (-(u - a) / 2)) := by ring
          _ = _ := by rw [← Real.exp_add]; ring_nf
      have hsplit : Llift L (Lf (Mρ (τH j u))) - Ls (Gc - c • Gρ) =
          (Llift L (Lf (Mρ (τH j u))) - Ls Gc) + c • Ls Gρ := by
        rw [map_sub, map_smul]
        abel
      have hnorm : ‖Zc (τH j u)‖ ≤ ‖Llift L (Lf (Mρ (τH j u))) - Ls Gc‖ + ‖c‖ * ‖Ls Gρ‖ := by
        refine hle.trans ?_
        rw [hsplit]
        exact (norm_add_le _ _).trans (by rw [norm_smul])
      have hsq : ‖Zc (τH j u)‖ ^ 2 ≤ 2 * ‖Llift L (Lf (Mρ (τH j u))) - Ls Gc‖ ^ 2 +
          2 * (‖c‖ ^ 2 * ‖Ls Gρ‖ ^ 2) := by
        have h0 := norm_nonneg (Zc (τH j u))
        have := pow_le_pow_left₀ h0 hnorm 2
        nlinarith [sq_nonneg (‖Llift L (Lf (Mρ (τH j u))) - Ls Gc‖ - ‖c‖ * ‖Ls Gρ‖)]
      refine hsq.trans ?_
      rw [hEout]
      have haN : (1 + a ^ 2) ^ (s / 2) ≤ (1 + Real.log L ^ 2) ^ (s / 2) :=
        Real.rpow_le_rpow (by positivity) (by rw [ha]; nlinarith) (by positivity)
      have hua : -(u - a) = -(u + Real.log L / 2) := by rw [ha]; ring
      have hcorr : 2 * (‖c‖ ^ 2 * ‖Ls Gρ‖ ^ 2) ≤
          Ce * Real.exp (-(u + Real.log L / 2)) * (1 + Real.log L ^ 2) ^ (s / 2) := by
        calc 2 * (‖c‖ ^ 2 * ‖Ls Gρ‖ ^ 2)
            ≤ 2 * (((2 * Msupp * Cu' * Real.exp (Msupp / 2)) ^ 2 * Real.exp (-(u - a))) *
                (2 ^ (s / 2) * (1 + a ^ 2) ^ (s / 2) * Cρ)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul hc2 hGρn (by positivity) (by positivity))
                (by norm_num)
          _ = Ce * Real.exp (-(u - a)) * (1 + a ^ 2) ^ (s / 2) := by ring
          _ ≤ Ce * Real.exp (-(u - a)) * (1 + Real.log L ^ 2) ^ (s / 2) :=
              mul_le_mul_of_nonneg_left haN (by positivity)
          _ = _ := by rw [hua]
      linarith
    · -- the profile `rc` lives on `[u - M, u + M]`
      have h := hCu' j (y - u)
      by_cases hy : y ∈ Icc (u - Msupp) (u + Msupp)
      · rw [indicator_of_mem hy, mul_one]
        exact h
      · rw [indicator_of_notMem hy, mul_zero]
        have hy' : Msupp < |y - u| := by
          by_contra hle'
          push Not at hle'
          rw [abs_le] at hle'
          exact hy ⟨by linarith [hle'.1], by linarith [hle'.2]⟩
        change ‖uu j (y - u)‖ ≤ 0
        rw [huuz j _ hy', norm_zero]
  · -- Rows: the bound normalized at the centre, after the polar correction.
    intro j u
    beta_reduce
    rw [hrowEq j u]
    have hcs : HasCompactSupport (fun y ↦ bb y * star (ψ j (u - y))) := by
      have h₁ : HasCompactSupport (fun y ↦ ψ j (u - y)) := by
        have hshift : (fun y : ℝ ↦ ψ j (u - y)) =
            ψ j ∘ ((Homeomorph.neg ℝ).trans (Homeomorph.addLeft u)) := by
          funext y
          simp [sub_eq_add_neg]
        rw [hshift]
        exact (hψc j).comp_homeomorph _
      exact (h₁.comp_left (star_zero _)).mul_left
    have hsm : ContDiff ℝ (∞ : ℕ∞ω) (fun y ↦ bb y * star (ψ j (u - y))) :=
      hbbS.mul (Complex.conjCLE.contDiff.comp
        (((ψ j).smooth ⊤).comp (contDiff_const.sub contDiff_id)))
    let φS : 𝓢(ℝ, ℂ) := hcs.toSchwartzMap hsm
    let G : FlatW(s) := (M(χ₀) φS).toLp 2 νR(s)
    have hG9 : (G : ℝ → ℂ) =ᵐ[volume] M(χ₀) φS :=
      ae_volume_of_ae_flatSobolev_defect_pc (SchwartzMap.coeFn_toLp _ 2 νR(s))
    have hφS : (hφ j u).toLp _ = φS.toLp 2 :=
      Lp.ext ((hφ j u).coeFn_toLp.trans (SchwartzMap.coeFn_toLp φS 2 volume).symm)
    have hG : (G : ℝ → ℂ) =ᵐ[volume] (Ur.symm ((hφ j u).toLp _) : ℝ → ℂ) := by
      rw [hφS, reflected_symm_toLp_schwartz χ₀ Ur hUr φS]
      exact hG9.trans (SchwartzMap.coeFn_toLp _ 2 volume).symm
    have hφSs : tsupport φS ⊆ Ici (-Real.log B) := by
      refine closure_minimal (fun x hx ↦ ?_) isClosed_Ici
      by_contra hxn
      have hlt : x < -Real.log B := not_le.mp hxn
      apply hx
      change bb x * _ = 0
      rw [hbbA x (by rw [← hlogB]; exact hlt), zero_mul]
    have hg : Lr (Ur.symm ((hφ j u).toLp _)) = T.adjoint ((hφ j u).toLp _) :=
      (hTadj _ (hvan j u)).2.1.symm
    have hcoef : ⟪u₀, Lr (Ur.symm ((hφ j u).toLp _))⟫_ℂ = ⟪r, (hφ j u).toLp _⟫_ℂ := by
      rw [hg, ContinuousLinearMap.adjoint_inner_right, hTu₀]
    rw [hQ0, hcoef, hu₀]
    have hk := hcomb φS hcs hφSs G hG9
    rw [← hφS] at hk
    obtain ⟨hbbI, hbbV⟩ := integrable_and_integral_norm_deriv_reflectedMask_le_one (γ (path L))
    have hbb1 : ∀ y, ‖bb y‖ ≤ 1 := fun y ↦ by
      change ‖(Isolated.avgCutoff (γ (path L)) (Real.exp (-y)) : ℂ)‖ ≤ 1
      rw [Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Isolated.avgCutoff_nonneg _ _)]
      exact Isolated.avgCutoff_le_one _ _
    have hbound := hCrow j a u bb (hbbS.differentiable (by simp)) hbb1 hbbI hbbV (hφ j u) G hG
      (ρL.toLp 2 (volume : Measure ℝ)) Gρ hGρ hρLn hρLmi hρLm
    rw [← hJeq L] at hbound
    have hle := norm_one_sub_starProjection_apply_le (Kb L)
      ((Jinc L).adjoint (Lr (Ur.symm ((hφ j u).toLp _)) -
        ⟪r, (hφ j u).toLp _⟫_ℂ • Lr (Ur.symm r)))
      ((((intervalSobolevDensity 0 0 s u)⁻¹ : ℝ) : ℂ) • Ls (G - ⟪r, (hφ j u).toLp _⟫_ℂ • Gρ))
      ((Kb L).smul_mem _ hk)
    calc _ ≤ _ := pow_le_pow_left₀ (norm_nonneg _) hle 2
      _ ≤ Crow j * (1 + u ^ 2) ^ (-(s + 2) / 2) := hbound
      _ ≤ Cr * (1 + u ^ 2) ^ (-(s + 2) / 2) :=
          mul_le_mul_of_nonneg_right (hCr j) (by positivity)
  · -- Rows vanish to the left of the frequency cutoff.
    intro j u hu
    beta_reduce
    rw [hrowEq j u, toLp_reflectedRow_eq_zero_of_lt hbbA
      (fun x hx ↦ hψz j x (by rw [abs_of_neg (by linarith)]; linarith)) hu (hφ j u),
      map_zero, map_zero, map_zero, map_zero, map_zero]

end PolarConcrete

section OrderZeroExplicit

set_option maxSynthPendingDepth 8
set_option quotPrecheck false

attribute [local instance] instSIdeleQuotientMeasurableSpaceSec1
  instNormOneSIdeleQuotientMeasurableSpaceSec1 instSIdeleQuotientBorelSpaceSec1
  instSIdeleQuotientT2Sec1 instSIdeleQuotientLocallyCompactSec1
  instSIdeleQuotientSecondCountableSec1 instSIdeleQuotientHaarMeasureSec1

variable {F : Type*} [Field F] [NumberField F]
  {S : Finset (HeightOneSpectrum (𝓞 F))}

local notation "I" => (SAdeleRing F S)ˣ
local notation "J" => SIdeleQuotient F S
local notation "J₁" => (sIdeleQuotientNorm F S).ker
local notation "m" => continuousSIdeleQuotientNorm F S
local notation "ℓ" => logSIdeleQuotientNorm F S
local notation "μJ" => sLocalQuotientTamagawaMeasure F S
local notation "ν₀" => intervalSobolevMeasure μJ ℓ 0 0 0
local notation "W₀" => CompactIntervalSobolev μJ ℓ 0 0 0
local notation "FlatL2" => Lp ℂ 2 (volume : Measure ℝ)
local notation "halfPos" => (show (0 : ℝ) < 1 / 2 by norm_num)
local notation "full(" B ")" =>
  Isolated.sLocalFullPWSobolev (F := F) (S := S) (s := 0) le_rfl halfPos
    (1 : PontryaginDual J₁) B
local notation "polar(" B ")" =>
  sLocalInvariantPWSobolev (F := F) (S := S) (s := 0) le_rfl halfPos
    (1 : PontryaginDual J₁) B
local notation "expLog" => fun x : ℝ ↦ positiveRealLogEquiv.symm (Multiplicative.ofAdd x)

/-- Paper: Theorem 12.4.1.1, pp. 515–519. `exists_sLocalSmoothPolarTraceDifference_tendsto_orderZero`
with the order-zero polar trace difference written out. A smooth frequency transition with
vanishing relative width preserves the order-zero polar trace correction.
Deviation: This compares the full and polar-free compressions in the trivial
character and assumes a centered spatial plateau along the given filter. -/
theorem exists_explicitPolarTraceDifference_tendsto_orderZero
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (τ : ℝ≥0ˣ →ₜ* I) (hτ : RightInverse τ (sIdeleNorm F S))
    (Φ : BruhatCompactSupport J) (B Tmax δ : ι → ℝ) (hB : ∀ i, 0 < B i)
    (ρ : ι → ℝ → ℝ) (hρm : ∀ i, Measurable (ρ i)) (hρ : ∀ i x, |ρ i x| ≤ 1)
    (hρT : ∀ i x, Tmax i < x → ρ i x = 0)
    (hOne : ∀ z, ∀ᶠ i in l, ρ i (z + -Real.log (B i)) = 1)
    (hWidth : Tendsto (fun i ↦ Real.sqrt (δ i / B i)) l (𝓝 0))
    (C : ι → nuclearEndomorphisms W₀) :
    let hρLog (i : ι) : Measurable (ρ i ∘ ℓ) := (hρm i).comp (Real.measurable_log.comp
      (NNReal.continuous_coe.comp (Units.continuous_val.comp (m).continuous)).measurable)
    let A : W₀ →L[ℂ] W₀ := hardySobolevTestAction μJ m 0 0 0 le_rfl le_rfl Φ
    let R (i : ι) : W₀ →L[ℂ] W₀ :=
      lpCutoffMultiplier ν₀ (ρ i ∘ ℓ) (hρLog i) (fun g ↦ hρ i (ℓ g))
    (∀ᶠ i in l, IsNuclearOperator ((R i).comp A) ∧ 0 ≤ δ i ∧ δ i < B i ∧
      ∃ (T : W₀ →L[ℂ] FlatL2) (M : FlatL2 →L[ℂ] FlatL2) (b : ℝ → ℝ),
        (∀ r, (M r : ℝ → ℂ) =ᵐ[volume] fun x ↦ (b (Real.exp (-x)) : ℂ) * r x) ∧
        (∀ r, 0 ≤ r → b r ∈ Icc (0 : ℝ) 1) ∧
        (∀ r, 0 ≤ r → r ≤ B i - δ i → b r = 1) ∧
        sLocalReflectedPolarLineData (F := F) (S := S) 1 (B i) T ∧
        (C i).val = ((R i).comp A).comp (T.adjoint.comp (M.comp T))) →
    ∃ k : 𝓢(ℝ, ℂ),
      (∀ x : ℝ, k x = ∫ h : J₁, Φ.val (h.val * QuotientGroup.mk (τ (expLog x)))
        ∂(sLocalNormOneQuotientMeasure F S)) ∧
      Tendsto (fun i ↦
        let Vfull : Submodule ℂ W₀ := full(B i)
        let Vpolar : Submodule ℂ W₀ := polar(B i)
        letI : CompleteSpace Vfull :=
          (show IsClosed (Vfull : Set W₀) from
            Submodule.isClosed_topologicalClosure _).completeSpace_coe
        letI : CompleteSpace Vpolar :=
          (show IsClosed (Vpolar : Set W₀) from
            Submodule.isClosed_topologicalClosure _).completeSpace_coe
        hilbertTrace (Isolated.nuclearCompress Vfull.starProjection (C i)) -
          hilbertTrace (Isolated.nuclearCompress Vpolar.starProjection (C i))) l
        (𝓝 (∫ t, k t * (Real.exp (-|t| / 2) : ℂ))) := by
  intro hρLog A R hC
  have hSharp :=
    @exists_sLocalFullPW_upperCutoff_trace_sub_polar_tendsto_orderZero F _ _ S ι l _
      τ hτ Φ B Tmax hB ρ hρm hρ hρT hOne
  obtain ⟨k, hk, Full, Polar, hComp, hLimit⟩ := hSharp
  refine ⟨k, hk, ?_⟩
  let smooth (i : ι) :=
    let Vfull : Submodule ℂ W₀ := full(B i)
    let Vpolar : Submodule ℂ W₀ := polar(B i)
    letI : CompleteSpace Vfull :=
      (show IsClosed (Vfull : Set W₀) from
        Submodule.isClosed_topologicalClosure _).completeSpace_coe
    letI : CompleteSpace Vpolar :=
      (show IsClosed (Vpolar : Set W₀) from
        Submodule.isClosed_topologicalClosure _).completeSpace_coe
    hilbertTrace (Isolated.nuclearCompress Vfull.starProjection (C i)) -
      hilbertTrace (Isolated.nuclearCompress Vpolar.starProjection (C i))
  let sharp (i : ι) := hilbertTrace (Full i) - hilbertTrace (Polar i)
  have hPerturb : ∀ᶠ i in l, ‖smooth i - sharp i‖ ≤ ‖A‖ * Real.sqrt (δ i / B i) := by
    filter_upwards [hC] with i hi
    obtain ⟨hN, hδ, hδB, T, M, b, hM, hb, hPlateau, hLineData, hOp⟩ := hi
    let Vfull : Submodule ℂ W₀ := full(B i)
    let Vpolar : Submodule ℂ W₀ := polar(B i)
    let : CompleteSpace Vfull :=
      (show IsClosed (Vfull : Set W₀) from Submodule.isClosed_topologicalClosure _).completeSpace_coe
    let : CompleteSpace Vpolar :=
      (show IsClosed (Vpolar : Set W₀) from Submodule.isClosed_topologicalClosure _).completeSpace_coe
    let D : nuclearEndomorphisms W₀ := ⟨(R i).comp A, hN⟩
    have hSub : Vpolar ≤ Vfull :=
      (Isolated.sLocalPWSobolev_polarComplement (F := F) (S := S) (s := 0)
        le_rfl halfPos (1 : PontryaginDual J₁) (B i)).1
    unfold sLocalReflectedPolarLineData at hLineData
    obtain ⟨u, huT, hu, hSpan, hAdj⟩ := hLineData.2 rfl
    have hFull : Isolated.nuclearCompress Vfull.starProjection D = Full i := by
      apply Subtype.ext
      exact (hComp i).1.symm
    have hPolar : Isolated.nuclearCompress Vpolar.starProjection D = Polar i := by
      apply Subtype.ext
      exact (hComp i).2.symm
    have hSharpEq : sharp i = ⟪u.val, (R i).comp A u.val⟫_ℂ := by
      change hilbertTrace (Full i) - hilbertTrace (Polar i) = _
      rw [← hFull, ← hPolar]
      exact Isolated.hilbertTrace_nuclearCompress_sub_eq_inner_of_complement_line
        D Vpolar Vfull hSub u.val hu hSpan
    let e := normalizedHalflineExponentialL2 (-Real.log (B i))
    have hTrace := norm_hilbertTrace_smoothPolarDifference_sub_inner_le
      ((R i).comp A) T M (C i) hOp Vpolar Vfull hSub u.val e hu hSpan huT hAdj hLineData.1
    have hShell : ‖M e - e‖ ≤ Real.sqrt (δ i / B i) :=
      Real.le_sqrt_of_sq_le
        (normalizedHalflineExponentialL2_sub_frequencyMultiplier_norm_sq_le hδ hδB M b hM hb hPlateau)
    have hR : ‖R i‖ ≤ 1 :=
      (exists_lpCutoffMultiplier ν₀ (ρ i ∘ ℓ) (hρLog i) (fun g ↦ hρ i (ℓ g))).choose_spec.1
    have hNorm : ‖(R i).comp A‖ ≤ ‖A‖ :=
      ((R i).opNorm_comp_le A).trans (mul_le_of_le_one_left (norm_nonneg A) hR)
    rw [hSharpEq]
    exact hTrace.trans (mul_le_mul hNorm hShell (norm_nonneg _) (norm_nonneg _))
  have hZero : Tendsto (fun i ↦ ‖smooth i - sharp i‖) l (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hPerturb
      (by simpa only [mul_zero] using hWidth.const_mul ‖A‖)
  have hDiff : Tendsto (fun i ↦ smooth i - sharp i) l (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr hZero
  have hSum := hDiff.add (show Tendsto sharp l _ from hLimit)
  simpa only [sub_add_cancel, zero_add] using hSum

end OrderZeroExplicit

end RiemannMasullo
