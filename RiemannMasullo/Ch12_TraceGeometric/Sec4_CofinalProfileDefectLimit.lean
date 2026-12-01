module

public import RiemannMasullo.Ch12_TraceGeometric.Sec4_PolarProjectionDefectLimit
import RiemannMasullo.Ch12_TraceGeometric.Sec4_ReflectedAdjoint
import RiemannMasullo.Ch12_TraceGeometric.Sec4_ReflectedRowBounds
import RiemannMasullo.ForMathlib.Analysis.SpecialFunctions.MaskedTranslateEnergy
import RiemannMasullo.ForMathlib.Analysis.Fourier.L2Convolution
import RiemannMasullo.ForMathlib.Analysis.Calculus.MonotoneDerivIntegral
import RiemannMasullo.Ch12_TraceGeometric.Sec4_AnnularWeightTransport
import RiemannMasullo.ForMathlib.Analysis.Distribution.SchwartzSpace.TranslationContinuity
import RiemannMasullo.Ch12_TraceGeometric.Sec4_DefectRowColumnBounds
import RiemannMasullo.Ch12_TraceGeometric.Sec4_LevelPolarTransport
import RiemannMasullo.Ch12_TraceGeometric.Sec4_SmoothPolarTraceEstimate
import RiemannMasullo.Ch12_TraceGeometric.Sec4_SmoothReflectedPolarShell
import RiemannMasullo.Ch12_TraceGeometric.Sec4_ReflectedCompactProfiles

/-!
# The projection defects along cofinal profiles

Lemmas L12 and L14 of the cofinal projection comparison of Theorem 12.4.1.1 at positive Sobolev
order (#7354), along every cofinal filter of the order-zero theorem
`exists_sLocalTrace_compressedTrace_sub_sharpMass_tendsto_zero_orderZero_of_survivalProfiles`
(mrshu, #7854), instead of the square-root path `(L, √L)` of
`tendsto_hilbertTrace_weightedProjectionDefect_sqrtPath` and
`tendsto_hilbertTrace_polarProjectionDefect_sqrtPath`.

In the reflected log coordinate `u` of the projection-defect bound, the spatial cutoff of radius
`p.1` is a mask on `[-N, N]` with `N = log p.1`, and the frequency cutoff of radius `p.2` puts the
floor of the rows at `a = -log p.2`. Along the square-root path `a = -N/2`, and the region lemmas of
`MaskedTranslateEnergy.lean` use that value in two places: the lower region bounds the whole
column energy against rows of size `(1 + a²)^{-(s+2)/2}`, which needs `|a| ≳ N`, and the plateau
region needs the lower end of the plateau at distance `√N` from the floor, which needs
`N + a ≥ √N`. Along a general cofinal filter neither holds (`p.2` may grow like `log p.1` or like
`p.1 / log p.1`). The bound `tendsto_hilbertTrace_projectionDefect_of_columnRowBounds_floor`
therefore uses six regions of centres, cut at `a - M`, `a + T`, `max (a + T) (-N/2)`, `N - √N`
and `N + √N`, with a window `T = o(|a|)`:

* below `a - M` the rows vanish;
* on the window `[a - M, a + T]` the columns are bounded crudely by `(1 + u²)^{s/2}` and the rows by
  `(1 + u²)^{-(s+2)/2}`, with `|u| ≍ |a|`, so the product is `O(((M + T)/a)²)`
  (`tendsto_sqrt_setIntegral_mul_sqrt_setIntegral_floorWindow`);
* on `(a + T, -N/2]`, near the lower end of the plateau, `|u| ≍ N` and the integrated leakage is
  `O((1 + N²)^{s/2})`, so the product is `O(1/N)`
  (`tendsto_sqrt_setIntegral_mul_sqrt_setIntegral_lowerPlateau`);
* on `(-N/2, N - √N]`, near the edge of the band and in the upper part of the plateau, the plateau,
  edge and upper lemmas of `MaskedTranslateEnergy.lean` apply unchanged.

The polar-free band adds to the columns the moment correction `C_e e^{-(u - a)} (1 + a²)^{s/2}`,
whose integral over `[a + T, ∞)` is `C_e (1 + a²)^{s/2} e^{-T} → 0`
(`tendsto_sqrt_setIntegral_mul_sqrt_setIntegral_add_floorCorrection`); the full band is the case
`C_e = 0`. The window is `T = √(-a)`.

The concrete lemmas are `tendsto_hilbertTrace_weightedProjectionDefect_of_profiles` and
`tendsto_hilbertTrace_polarProjectionDefect_of_profiles`: for any filter `l ≤ atTop ×ˢ atTop`
with `p.2 ≤ p.1` eventually, any modulated spatial cutoffs of radius `p.1` and width
`ε p ≤ (1 + |p.1|)⁻¹`, and any smooth antitone frequency profiles in `[0, 1]` vanishing above
`p.2`, the actual order-zero operators of mrshu's theorem have projection defects tending to zero.
Their proofs are those of the square-root versions, with the regions above.
-/

public noncomputable section

open Filter Function IsDedekindDomain MeasureTheory NumberField Set
open scoped BigOperators Convolution ContDiff ENNReal FourierTransform InnerProductSpace NNReal
  NumberField.AdeleRing SchwartzMap Topology

namespace RiemannMasullo

section ProfileGeneral

/-- Copy of the private `rpow_mul_rpow_neg_le` of `MaskedTranslateEnergy.lean`:
`x^{s/2} y^{-(s+2)/2} ≤ c^{s/2} y⁻¹` when `0 ≤ x ≤ c y`. -/
private theorem rpow_mul_rpow_neg_le_profile {s x y c : ℝ} (hs : 0 ≤ s) (hx : 0 ≤ x) (hy : 0 < y)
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

/-- Copy of the private `setIntegral_le_setIntegral_of_le` of `MaskedTranslateEnergy.lean`:
`∫_S f ≤ ∫_T g` when `S ⊆ T`, `0 ≤ f ≤ g` on `S`, `g ≥ 0` on `T` and `g` is integrable on `T`. -/
private theorem setIntegral_le_setIntegral_of_le_profile {S T : Set ℝ} (hS : MeasurableSet S)
    (hT : MeasurableSet T) (hST : S ⊆ T) {f g : ℝ → ℝ} (hg : IntegrableOn g T)
    (hf0 : ∀ u ∈ S, 0 ≤ f u) (hfg : ∀ u ∈ S, f u ≤ g u) (hg0 : ∀ u ∈ T, 0 ≤ g u) :
    ∫ u in S, f u ≤ ∫ u in T, g u :=
  (integral_mono_of_nonneg (ae_restrict_of_forall_mem hS hf0) (hg.mono_set hST)
    (ae_restrict_of_forall_mem hS hfg)).trans
    (setIntegral_mono_set hg (ae_restrict_of_forall_mem hT hg0)
      (Eventually.of_forall fun _ hu ↦ hST hu))

/-- Copy of the private `setIntegral_le_integral_of_le` of `MaskedTranslateEnergy.lean`:
`∫_S f ≤ ∫ g` when `0 ≤ f ≤ g` on `S` and `g ≥ 0` is integrable. -/
private theorem setIntegral_le_integral_of_le_profile {S : Set ℝ} (hS : MeasurableSet S)
    {f g : ℝ → ℝ} (hg : Integrable g) (hf0 : ∀ u ∈ S, 0 ≤ f u) (hfg : ∀ u ∈ S, f u ≤ g u)
    (hg0 : ∀ u, 0 ≤ g u) : ∫ u in S, f u ≤ ∫ u, g u :=
  (integral_mono_of_nonneg (ae_restrict_of_forall_mem hS hf0) hg.integrableOn
    (ae_restrict_of_forall_mem hS hfg)).trans
    (setIntegral_le_integral hg (Eventually.of_forall hg0))

/-- Copy of the private `setIntegral_Icc_const_le` of `MaskedTranslateEnergy.lean`: the integral
of a nonnegative constant over `[a, b]` is at most `L c` when `b - a ≤ L`. -/
private theorem setIntegral_Icc_const_le_profile {a b c L : ℝ} (hc : 0 ≤ c) (hL : b - a ≤ L)
    (hL0 : 0 ≤ L) : ∫ _ in Icc a b, c ≤ L * c := by
  rw [setIntegral_const, Real.volume_real_Icc, smul_eq_mul]
  exact mul_le_mul_of_nonneg_right (max_le hL hL0) hc

/-- Copy of the private `tendsto_sqrt_mul_sqrt_of_mul_le_div` of `MaskedTranslateEnergy.lean`:
if `0 ≤ X i`, `X i Y i ≤ c / N i` eventually and `N i → ∞`, then `√(X i) √(Y i) → 0`. -/
private theorem tendsto_sqrt_mul_sqrt_of_mul_le_div_profile {ι : Type*} {l : Filter ι}
    {N : ι → ℝ} (hN : Tendsto N l atTop) {X Y : ι → ℝ} (c : ℝ) (hX : ∀ᶠ i in l, 0 ≤ X i)
    (hXY : ∀ᶠ i in l, X i * Y i ≤ c / N i) :
    Tendsto (fun i ↦ √(X i) * √(Y i)) l (𝓝 0) := by
  have hB : Tendsto (fun i ↦ √(c / N i)) l (𝓝 0) := by
    have h := (tendsto_const_nhds (x := c)).div_atTop hN
    simpa using h.sqrt
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hB
    (Eventually.of_forall fun i ↦ by positivity) ?_
  filter_upwards [hX, hXY] with i hXi hXYi
  rw [← Real.sqrt_mul hXi]
  exact Real.sqrt_le_sqrt hXYi

/-- Copy of the private `sqrt_add_le_sqrt_add_sqrt` of `Sec4_PolarProjectionDefectLimit.lean`:
`√(x + y) ≤ √x + √y`. -/
private theorem sqrt_add_le_sqrt_add_sqrt_profile {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    √(x + y) ≤ √x + √y := by
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith [Real.sq_sqrt hx, Real.sq_sqrt hy, Real.sqrt_nonneg x, Real.sqrt_nonneg y]

/-- `x ≤ 2 x + 0 · c · d` for `x ≥ 0`. -/
private theorem le_two_mul_add_zero_mul_profile {x : ℝ} (hx : 0 ≤ x) (c d : ℝ) :
    x ≤ 2 * x + 0 * c * d := by
  rw [zero_mul, zero_mul, add_zero]
  linarith

/-- `(1 + x)^{-2} ≤ (1 + x²)⁻¹` for `x ≥ 0`. -/
private theorem one_add_rpow_neg_two_le_profile {x : ℝ} (hx : 0 ≤ x) :
    (1 + x) ^ (-((2 : ℕ) : ℝ)) ≤ (1 + x ^ 2)⁻¹ := by
  rw [Real.rpow_neg (by linarith), Real.rpow_natCast]
  exact inv_anti₀ (by positivity) (by nlinarith)

/-- Paper: Theorem 12.4.1.1, Step III, pp. 517–519. The region of the projection-defect bound
below the frequency floor: if the row energies vanish on `S i`, the product
`√(∫_{S i} col i) √(∫_{S i} row i)` is eventually zero. -/
theorem tendsto_sqrt_setIntegral_mul_sqrt_setIntegral_belowFloor {ι : Type*} {l : Filter ι}
    {S : ι → Set ℝ} (hSm : ∀ i, MeasurableSet (S i)) {col row : ι → ℝ → ℝ}
    (hrow0 : ∀ᶠ i in l, ∀ u ∈ S i, row i u = 0) :
    Tendsto (fun i ↦ √(∫ u in S i, col i u) * √(∫ u in S i, row i u)) l (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hrow0] with i hi
  have h : ∫ u in S i, row i u = ∫ _ in S i, (0 : ℝ) := setIntegral_congr_fun (hSm i) hi
  rw [h, integral_zero, Real.sqrt_zero, mul_zero]

/-- Paper: Theorem 12.4.1.1, Step III, pp. 517–519. The window `[a - M, a + T]` above the
frequency floor `a` of the projection-defect bound. Let `s ≥ 0`, `H` rapidly decreasing,
`M ≥ 0`, and let `a i → -∞` and `T i / a i → 0` along `l`, with `T i ≥ 0`. Let `m i` be masks with
`‖m i‖ ≤ 1`, and let `S i ⊆ [a i - M, a i + T i]` be measurable. If on `S i` the column energies
satisfy `0 ≤ col i u ≤ ∫ (1 + t²)^{s/2} ‖m i t‖² ‖H(t - u)‖² dt` and the row energies satisfy
`0 ≤ row i u ≤ C_r (1 + u²)^{-(s+2)/2}`, then `√(∫_{S i} col i) √(∫_{S i} row i) → 0`.

On the window `|a|/2 ≤ |u| ≤ 2|a|`, so the columns are at most `C (1 + 4a²)^{s/2}` and the rows at
most `C_r (1 + a²/4)^{-(s+2)/2}`; over a window of length `M + T` the product of the two integrals
is `O(((M + T)/a)²)`. Unlike `tendsto_sqrt_setIntegral_mul_sqrt_setIntegral_lowerRegion`, this
needs no relation between `a` and the radius `N` of the mask. -/
theorem tendsto_sqrt_setIntegral_mul_sqrt_setIntegral_floorWindow {s : ℝ} (hs : 0 ≤ s)
    {H : ℝ → ℂ} (hH : ∀ K : ℕ, ∃ C, ∀ t, ‖H t‖ ≤ C * (1 + |t|) ^ (-(K : ℝ)))
    {ι : Type*} {l : Filter ι} {a T : ι → ℝ} (ha : Tendsto a l atBot)
    (hT : Tendsto (fun i ↦ T i / a i) l (𝓝 0)) (hT0 : ∀ᶠ i in l, 0 ≤ T i) {m : ι → ℝ → ℂ}
    (hm : ∀ᶠ i in l, ∀ t, ‖m i t‖ ≤ 1) {M : ℝ} (hM : 0 ≤ M) {S : ι → Set ℝ}
    (hSm : ∀ i, MeasurableSet (S i)) (hS : ∀ᶠ i in l, S i ⊆ Icc (a i - M) (a i + T i))
    {col row : ι → ℝ → ℝ} {Cr : ℝ}
    (hcol : ∀ᶠ i in l, ∀ u ∈ S i, 0 ≤ col i u ∧
      col i u ≤ ∫ t, (1 + t ^ 2) ^ (s / 2) * ‖m i t‖ ^ 2 * ‖H (t - u)‖ ^ 2)
    (hrow : ∀ᶠ i in l, ∀ u ∈ S i, 0 ≤ row i u ∧ row i u ≤ Cr * (1 + u ^ 2) ^ (-(s + 2) / 2)) :
    Tendsto (fun i ↦ √(∫ u in S i, col i u) * √(∫ u in S i, row i u)) l (𝓝 0) := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_integral_weight_mul_sq_norm_mul_sq_norm_translate_le hs hH
  set Cr' : ℝ := max Cr 0 with hCr'_def
  have hCr' : 0 ≤ Cr' := le_max_right _ _
  set c : ℝ := 4 * 16 ^ (s / 2) * C₁ * Cr' with hc
  have hc0 : 0 ≤ c := by positivity
  have hr : Tendsto (fun i ↦ (M + T i) / a i) l (𝓝 0) := by
    have h1 : Tendsto (fun i ↦ M / a i) l (𝓝 0) := tendsto_const_nhds.div_atBot ha
    have h2 := h1.add hT
    rw [add_zero] at h2
    exact h2.congr fun i ↦ (add_div _ _ _).symm
  have hB : Tendsto (fun i ↦ √(c * ((M + T i) / a i) ^ 2)) l (𝓝 0) := by
    have h := ((hr.pow 2).const_mul c).sqrt
    simpa using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hB
    (Eventually.of_forall fun i ↦ by positivity) ?_
  have hTsmall : ∀ᶠ i in l, -(1 / 2) < T i / a i := hT.eventually (lt_mem_nhds (by norm_num))
  filter_upwards [hm, hS, hcol, hrow, hT0, hTsmall, ha.eventually_le_atBot (-(M + 1))]
    with i hmi hSi hcoli hrowi hT0i hTi hai
  have hneg : a i < 0 := by linarith
  have hTa : T i < -(1 / 2) * a i := (lt_div_iff_of_neg hneg).mp hTi
  have hgeom : ∀ u ∈ S i, a i ^ 2 / 4 ≤ u ^ 2 ∧ u ^ 2 ≤ 4 * a i ^ 2 := by
    intro u hu
    obtain ⟨h1, h2⟩ := hSi hu
    have hu0 : 0 ≤ -(a i) / 2 := by linarith
    have hu1 : -(a i) / 2 ≤ -u := by linarith
    have hu2 : -u ≤ -2 * a i := by linarith
    constructor
    · nlinarith [mul_le_mul hu1 hu1 hu0 (hu0.trans hu1)]
    · nlinarith [mul_le_mul hu2 hu2 (hu0.trans hu1) (by linarith : (0 : ℝ) ≤ -2 * a i)]
  have hlen : (a i + T i) - (a i - M) ≤ M + T i := by linarith
  have hX : ∫ u in S i, col i u ≤ (M + T i) * (C₁ * (1 + 4 * a i ^ 2) ^ (s / 2)) := by
    refine (setIntegral_le_setIntegral_of_le_profile (hSm i) measurableSet_Icc hSi
      (integrableOn_const measure_Icc_lt_top.ne) (fun u hu ↦ (hcoli u hu).1) (fun u hu ↦ ?_)
      (fun _ _ ↦ by positivity)).trans
      (setIntegral_Icc_const_le_profile (by positivity) hlen (by linarith))
    have hE := h₁ 1 (m i) hmi u
    rw [one_pow, mul_one] at hE
    exact (hcoli u hu).2.trans (hE.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (by linarith [(hgeom u hu).2]) (by positivity)) hC₁))
  have hY : ∫ u in S i, row i u ≤ (M + T i) * (Cr' * (1 + a i ^ 2 / 4) ^ (-(s + 2) / 2)) := by
    refine (setIntegral_le_setIntegral_of_le_profile (hSm i) measurableSet_Icc hSi
      (integrableOn_const measure_Icc_lt_top.ne) (fun u hu ↦ (hrowi u hu).1) (fun u hu ↦ ?_)
      (fun _ _ ↦ by positivity)).trans
      (setIntegral_Icc_const_le_profile (by positivity) hlen (by linarith))
    calc row i u ≤ Cr * (1 + u ^ 2) ^ (-(s + 2) / 2) := (hrowi u hu).2
      _ ≤ Cr' * (1 + u ^ 2) ^ (-(s + 2) / 2) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ ≤ Cr' * (1 + a i ^ 2 / 4) ^ (-(s + 2) / 2) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity)
            (by linarith [(hgeom u hu).1]) (by linarith)) hCr'
  have hX0 : 0 ≤ ∫ u in S i, col i u := setIntegral_nonneg (hSm i) fun u hu ↦ (hcoli u hu).1
  have hY0 : 0 ≤ ∫ u in S i, row i u := setIntegral_nonneg (hSm i) fun u hu ↦ (hrowi u hu).1
  have ha2 : 0 < a i ^ 2 := by nlinarith
  have hinv : (1 + a i ^ 2 / 4)⁻¹ ≤ 4 / a i ^ 2 := by
    calc (1 + a i ^ 2 / 4)⁻¹ ≤ (a i ^ 2 / 4)⁻¹ := inv_anti₀ (by positivity) (by linarith)
      _ = 4 / a i ^ 2 := inv_div _ _
  rw [← Real.sqrt_mul hX0]
  refine Real.sqrt_le_sqrt ?_
  calc (∫ u in S i, col i u) * (∫ u in S i, row i u)
      ≤ ((M + T i) * (C₁ * (1 + 4 * a i ^ 2) ^ (s / 2))) *
          ((M + T i) * (Cr' * (1 + a i ^ 2 / 4) ^ (-(s + 2) / 2))) :=
        mul_le_mul hX hY hY0 (by positivity)
    _ = (M + T i) ^ 2 * C₁ * Cr' *
          ((1 + 4 * a i ^ 2) ^ (s / 2) * (1 + a i ^ 2 / 4) ^ (-(s + 2) / 2)) := by ring
    _ ≤ (M + T i) ^ 2 * C₁ * Cr' * (16 ^ (s / 2) * (1 + a i ^ 2 / 4)⁻¹) :=
        mul_le_mul_of_nonneg_left
          (rpow_mul_rpow_neg_le_profile hs (by positivity) (by positivity) (by norm_num)
            (by linarith)) (by positivity)
    _ ≤ (M + T i) ^ 2 * C₁ * Cr' * (16 ^ (s / 2) * (4 / a i ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinv (by positivity))
          (by positivity)
    _ = c * ((M + T i) / a i) ^ 2 := by
        rw [hc, div_pow]
        ring

/-- Paper: Theorem 12.4.1.1, Step III, pp. 517–519. The lower end of the plateau in the
projection-defect bound. Let `s ≥ 0`, `H` rapidly decreasing, and let `N i → ∞` along `l`. Let
`m i` be masks with `‖m i‖ ≤ 1` and `m i t = 1` for `|t| ≤ N i - 1`, and let
`S i ⊆ [-N i + 1, -N i/2]` be measurable. If on `S i` the column energies satisfy
`0 ≤ col i u ≤ ∫ (1 + t²)^{s/2} ‖1 - m i t‖² ‖H(t - u)‖² dt` and the row energies satisfy
`0 ≤ row i u ≤ C_r (1 + u²)^{-(s+2)/2}`, then `√(∫_{S i} col i) √(∫_{S i} row i) → 0`.

The plateau leakage with `K = 2` bounds the columns by `2 C (1 + N²)^{s/2} (1 + (u + N - 1)²)⁻¹`,
whose integral is `2π C (1 + N²)^{s/2}`, and on `S i` the rows are at most
`C_r (1 + N²/4)^{-(s+2)/2}` over a length at most `N`; the product is `O(1/N)`. This region is
not needed along the square-root path, where `-N/2` is the frequency floor. -/
theorem tendsto_sqrt_setIntegral_mul_sqrt_setIntegral_lowerPlateau {s : ℝ} (hs : 0 ≤ s)
    {H : ℝ → ℂ} (hH : ∀ K : ℕ, ∃ C, ∀ t, ‖H t‖ ≤ C * (1 + |t|) ^ (-(K : ℝ)))
    {ι : Type*} {l : Filter ι} {N : ι → ℝ} (hN : Tendsto N l atTop) {m : ι → ℝ → ℂ}
    (hm : ∀ᶠ i in l, ∀ t, ‖m i t‖ ≤ 1) (hm1 : ∀ᶠ i in l, ∀ t, |t| ≤ N i - 1 → m i t = 1)
    {S : ι → Set ℝ} (hSm : ∀ i, MeasurableSet (S i))
    (hS : ∀ᶠ i in l, S i ⊆ Icc (-N i + 1) (-(N i / 2))) {col row : ι → ℝ → ℝ} {Cr : ℝ}
    (hcol : ∀ᶠ i in l, ∀ u ∈ S i, 0 ≤ col i u ∧
      col i u ≤ ∫ t, (1 + t ^ 2) ^ (s / 2) * ‖1 - m i t‖ ^ 2 * ‖H (t - u)‖ ^ 2)
    (hrow : ∀ᶠ i in l, ∀ u ∈ S i, 0 ≤ row i u ∧ row i u ≤ Cr * (1 + u ^ 2) ^ (-(s + 2) / 2)) :
    Tendsto (fun i ↦ √(∫ u in S i, col i u) * √(∫ u in S i, row i u)) l (𝓝 0) := by
  obtain ⟨C₂, hC₂, hleak⟩ := exists_integral_weight_mul_sq_norm_one_sub_mask_le hs hH 2
  set Cr' : ℝ := max Cr 0 with hCr'_def
  have hCr' : 0 ≤ Cr' := le_max_right _ _
  refine tendsto_sqrt_mul_sqrt_of_mul_le_div_profile hN
    (8 * Real.pi * 4 ^ (s / 2) * C₂ * Cr') ?_ ?_
  · filter_upwards [hcol] with i hi using setIntegral_nonneg (hSm i) fun u hu ↦ (hi u hu).1
  filter_upwards [hm, hm1, hS, hcol, hrow, hN.eventually_ge_atTop 2]
    with i hmi hm1i hSi hcoli hrowi hNi
  have hN0 : 0 < N i := by linarith
  have hw0 : 0 ≤ (1 + N i ^ 2) ^ (s / 2) := by positivity
  -- The columns.
  have hcolle : ∀ u ∈ S i,
      col i u ≤ 2 * C₂ * (1 + N i ^ 2) ^ (s / 2) * (1 + (u - (1 - N i)) ^ 2)⁻¹ := by
    intro u hu
    obtain ⟨h1, h2⟩ := hSi hu
    have habs : |u| ≤ N i - 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hE := hleak (N i) (m i) hmi hm1i u habs
    have hx0 : 0 ≤ N i - 1 + u := by linarith
    have hA : (1 + (N i - 1 - u)) ^ (-((2 : ℕ) : ℝ)) ≤ (1 + (N i - 1 + u)) ^ (-((2 : ℕ) : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by norm_num)
    have hB := one_add_rpow_neg_two_le_profile hx0
    have hsq : (N i - 1 + u) ^ 2 = (u - (1 - N i)) ^ 2 := by ring
    rw [hsq] at hB
    have hNu1 : 0 ≤ N i + u := by linarith
    have hNu2 : 0 ≤ N i - u := by linarith
    have hwu : (1 + u ^ 2) ^ (s / 2) ≤ (1 + N i ^ 2) ^ (s / 2) :=
      Real.rpow_le_rpow (by positivity) (by nlinarith [mul_nonneg hNu1 hNu2]) (by positivity)
    have hA0 : 0 ≤ (1 + (N i - 1 - u)) ^ (-((2 : ℕ) : ℝ)) := Real.rpow_nonneg (by linarith) _
    calc col i u ≤ _ := (hcoli u hu).2
      _ ≤ C₂ * (1 + u ^ 2) ^ (s / 2) * ((1 + (N i - 1 - u)) ^ (-((2 : ℕ) : ℝ)) +
            (1 + (N i - 1 + u)) ^ (-((2 : ℕ) : ℝ))) := hE
      _ ≤ C₂ * (1 + N i ^ 2) ^ (s / 2) * (2 * (1 + (u - (1 - N i)) ^ 2)⁻¹) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hwu hC₂)
            ((add_le_add (hA.trans hB) hB).trans_eq (two_mul _).symm)
            (add_nonneg hA0 (Real.rpow_nonneg (by linarith) _)) (mul_nonneg hC₂ hw0)
      _ = 2 * C₂ * (1 + N i ^ 2) ^ (s / 2) * (1 + (u - (1 - N i)) ^ 2)⁻¹ := by ring
  have hX : ∫ u in S i, col i u ≤ 2 * C₂ * (1 + N i ^ 2) ^ (s / 2) * Real.pi := by
    have hg : Integrable fun u : ℝ ↦
        2 * C₂ * (1 + N i ^ 2) ^ (s / 2) * (1 + (u - (1 - N i)) ^ 2)⁻¹ :=
      (integrable_inv_one_add_sq.comp_sub_right (1 - N i)).const_mul _
    calc ∫ u in S i, col i u
        ≤ ∫ u, 2 * C₂ * (1 + N i ^ 2) ^ (s / 2) * (1 + (u - (1 - N i)) ^ 2)⁻¹ :=
          setIntegral_le_integral_of_le_profile (hSm i) hg (fun u hu ↦ (hcoli u hu).1) hcolle
            (fun u ↦ by positivity)
      _ = _ := by
          rw [integral_const_mul,
            integral_sub_right_eq_self (fun u : ℝ ↦ (1 + u ^ 2)⁻¹) (1 - N i),
            integral_univ_inv_one_add_sq]
  -- The rows.
  have hY : ∫ u in S i, row i u ≤ N i * (Cr' * (1 + N i ^ 2 / 4) ^ (-(s + 2) / 2)) := by
    refine (setIntegral_le_setIntegral_of_le_profile (hSm i) measurableSet_Icc hSi
      (integrableOn_const measure_Icc_lt_top.ne) (fun u hu ↦ (hrowi u hu).1) (fun u hu ↦ ?_)
      (fun _ _ ↦ by positivity)).trans
      (setIntegral_Icc_const_le_profile (by positivity) (by linarith) hN0.le)
    obtain ⟨h1, h2⟩ := hSi hu
    have hv1 : N i / 2 ≤ -u := by linarith
    have hv0 : (0 : ℝ) ≤ N i / 2 := by linarith
    have hu2 : N i ^ 2 / 4 ≤ u ^ 2 := by nlinarith [mul_le_mul hv1 hv1 hv0 (hv0.trans hv1)]
    calc row i u ≤ Cr * (1 + u ^ 2) ^ (-(s + 2) / 2) := (hrowi u hu).2
      _ ≤ Cr' * (1 + u ^ 2) ^ (-(s + 2) / 2) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ ≤ Cr' * (1 + N i ^ 2 / 4) ^ (-(s + 2) / 2) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity)
            (by linarith) (by linarith)) hCr'
  have hY0 : 0 ≤ ∫ u in S i, row i u := setIntegral_nonneg (hSm i) fun u hu ↦ (hrowi u hu).1
  have hinv : (1 + N i ^ 2 / 4)⁻¹ ≤ 4 / N i ^ 2 := by
    calc (1 + N i ^ 2 / 4)⁻¹ ≤ (N i ^ 2 / 4)⁻¹ := inv_anti₀ (by positivity) (by linarith)
      _ = 4 / N i ^ 2 := inv_div _ _
  calc (∫ u in S i, col i u) * (∫ u in S i, row i u)
      ≤ (2 * C₂ * (1 + N i ^ 2) ^ (s / 2) * Real.pi) *
          (N i * (Cr' * (1 + N i ^ 2 / 4) ^ (-(s + 2) / 2))) :=
        mul_le_mul hX hY hY0 (by positivity)
    _ = 2 * C₂ * Real.pi * N i * Cr' *
          ((1 + N i ^ 2) ^ (s / 2) * (1 + N i ^ 2 / 4) ^ (-(s + 2) / 2)) := by ring
    _ ≤ 2 * C₂ * Real.pi * N i * Cr' * (4 ^ (s / 2) * (1 + N i ^ 2 / 4)⁻¹) :=
        mul_le_mul_of_nonneg_left
          (rpow_mul_rpow_neg_le_profile hs (by positivity) (by positivity) (by norm_num)
            (by linarith)) (by positivity)
    _ ≤ 2 * C₂ * Real.pi * N i * Cr' * (4 ^ (s / 2) * (4 / N i ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinv (by positivity))
          (by positivity)
    _ = 8 * Real.pi * 4 ^ (s / 2) * C₂ * Cr' / N i := by
        have hNne : N i ≠ 0 := hN0.ne'
        field_simp
        ring

/-- Paper: Theorem 12.4.1.1, Step III, pp. 517–519. A region of the projection-defect bound
above the window, with the moment correction of the polar-free band approximants. Let `s ≥ 0`,
let `(1 + a i²)^{s/2} e^{-T i} → 0` along `l`, and let `S i ⊆ [lo i, hi i] ∩ [a i + T i, ∞)` be
measurable. Suppose the column energies are continuous with
`0 ≤ col i u ≤ 2 E i u + C_e e^{-(u - a i)} (1 + a i²)^{s/2}` on `S i`, `E i ≥ 0` there, and the
rows satisfy `0 ≤ row i u ≤ C_r (1 + u²)^{-(s+2)/2}` there. If every `f` with `0 ≤ f ≤ E` on the
regions has `√(∫_{S i} f i) √(∫_{S i} row i) → 0`, then `√(∫_{S i} col i) √(∫_{S i} row i) → 0`.

This is `tendsto_sqrt_setIntegral_mul_sqrt_setIntegral_plateauRegion_add` with the floor `a`
in place of `-N/2` and the size `(1 + a²)^{s/2}` of the correction in place of `(1 + N²)^{s/2}`:
the correction has integral at most `C_e (1 + a²)^{s/2} e^{-T}` over `[a + T, ∞)`, and the rows
have integral at most `C_r π`. -/
theorem tendsto_sqrt_setIntegral_mul_sqrt_setIntegral_add_floorCorrection {s : ℝ} (hs : 0 ≤ s)
    {ι : Type*} {l : Filter ι} {a T lo hi : ι → ℝ}
    (hext : Tendsto (fun i ↦ (1 + a i ^ 2) ^ (s / 2) * Real.exp (-T i)) l (𝓝 0))
    {S : ι → Set ℝ} (hSm : ∀ i, MeasurableSet (S i))
    (hS : ∀ᶠ i in l, S i ⊆ Icc (lo i) (hi i)) (hSa : ∀ᶠ i in l, S i ⊆ Ici (a i + T i))
    {col row E : ι → ℝ → ℝ} {Cr Ce : ℝ} (hCe : 0 ≤ Ce)
    (hcolc : ∀ᶠ i in l, Continuous (col i))
    (hcol : ∀ᶠ i in l, ∀ u ∈ S i, 0 ≤ col i u ∧
      col i u ≤ 2 * E i u + Ce * Real.exp (-(u - a i)) * (1 + a i ^ 2) ^ (s / 2))
    (hE0 : ∀ᶠ i in l, ∀ u ∈ S i, 0 ≤ E i u)
    (hrow : ∀ᶠ i in l, ∀ u ∈ S i, 0 ≤ row i u ∧ row i u ≤ Cr * (1 + u ^ 2) ^ (-(s + 2) / 2))
    (hleak : ∀ f : ι → ℝ → ℝ, (∀ᶠ i in l, ∀ u ∈ S i, 0 ≤ f i u ∧ f i u ≤ E i u) →
      Tendsto (fun i ↦ √(∫ u in S i, f i u) * √(∫ u in S i, row i u)) l (𝓝 0)) :
    Tendsto (fun i ↦ √(∫ u in S i, col i u) * √(∫ u in S i, row i u)) l (𝓝 0) := by
  let g (i : ι) (u : ℝ) : ℝ := Ce * Real.exp (-(u - a i)) * (1 + a i ^ 2) ^ (s / 2)
  let f₁ (i : ι) (u : ℝ) : ℝ := max (col i u - g i u) 0 / 2
  let f₂ (i : ι) (u : ℝ) : ℝ := min (col i u) (g i u)
  have hgc (i : ι) : Continuous (g i) := by fun_prop
  -- The leakage part.
  have hX : Tendsto (fun i ↦ √(∫ u in S i, f₁ i u) * √(∫ u in S i, row i u)) l (𝓝 0) := by
    refine hleak f₁ ?_
    filter_upwards [hcol, hE0] with i hi hEi u hu
    refine ⟨by positivity, ?_⟩
    have h2 := (hi u hu).2
    have hE := hEi u hu
    change max (col i u - g i u) 0 / 2 ≤ _
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
    exact max_le (by simp only [g] at h2 ⊢; linarith) (by linarith)
  -- The row integral is bounded.
  set Cr' : ℝ := max Cr 0 with hCr'_def
  have hCr' : 0 ≤ Cr' := le_max_right _ _
  have hY : ∀ᶠ i in l, ∫ u in S i, row i u ≤ Cr' * Real.pi := by
    filter_upwards [hrow] with i hi
    have hint : Integrable fun u : ℝ ↦ Cr' * (1 + u ^ 2)⁻¹ :=
      integrable_inv_one_add_sq.const_mul _
    calc ∫ u in S i, row i u ≤ ∫ u in S i, Cr' * (1 + u ^ 2)⁻¹ := by
          refine integral_mono_of_nonneg
            (ae_restrict_of_forall_mem (hSm i) fun u hu ↦ (hi u hu).1)
            hint.integrableOn (ae_restrict_of_forall_mem (hSm i) fun u hu ↦ ?_)
          refine (hi u hu).2.trans ?_
          have h1 : (1 + u ^ 2) ^ (-(s + 2) / 2) ≤ (1 + u ^ 2)⁻¹ := by
            rw [← Real.rpow_neg_one]
            exact Real.rpow_le_rpow_of_exponent_le (by nlinarith [sq_nonneg u]) (by linarith)
          exact (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)).trans
            (mul_le_mul_of_nonneg_left h1 hCr')
      _ ≤ ∫ u, Cr' * (1 + u ^ 2)⁻¹ :=
          setIntegral_le_integral hint (Eventually.of_forall fun u ↦ by positivity)
      _ = Cr' * Real.pi := by rw [integral_const_mul, integral_univ_inv_one_add_sq]
  -- The correction part.
  have hZ : ∀ᶠ i in l, ∫ u in S i, f₂ i u ≤ Ce * ((1 + a i ^ 2) ^ (s / 2) * Real.exp (-T i)) := by
    filter_upwards [hSa, hcol] with i hSi hi
    have hgi : IntegrableOn (g i) (Ici (a i + T i)) := by
      have h := ((integrableOn_exp_neg_Ioi (a i + T i)).mul_const
        (Ce * Real.exp (a i) * (1 + a i ^ 2) ^ (s / 2)))
      have h' : IntegrableOn (fun u : ℝ ↦ Real.exp (-u) *
          (Ce * Real.exp (a i) * (1 + a i ^ 2) ^ (s / 2))) (Ici (a i + T i)) :=
        (integrableOn_Ici_iff_integrableOn_Ioi eNorm_ne_top).mpr h
      refine h'.congr_fun (fun u _ ↦ ?_) measurableSet_Ici
      simp only [g]
      rw [show -(u - a i) = -u + a i by ring, Real.exp_add]
      ring
    calc ∫ u in S i, f₂ i u ≤ ∫ u in S i, g i u :=
          integral_mono_of_nonneg (ae_restrict_of_forall_mem (hSm i) fun u hu ↦
              le_min (hi u hu).1 (by positivity)) (hgi.mono_set hSi)
            (ae_restrict_of_forall_mem (hSm i) fun u _ ↦ min_le_right _ _)
      _ ≤ ∫ u in Ici (a i + T i), g i u :=
          setIntegral_mono_set hgi (ae_restrict_of_forall_mem measurableSet_Ici fun u _ ↦
            by positivity) (Eventually.of_forall hSi)
      _ = ∫ u in Ioi (a i + T i), Real.exp (-u) *
            (Ce * Real.exp (a i) * (1 + a i ^ 2) ^ (s / 2)) := by
          rw [integral_Ici_eq_integral_Ioi]
          refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
          simp only [g]
          rw [show -(u - a i) = -u + a i by ring, Real.exp_add]
          ring
      _ = Ce * ((1 + a i ^ 2) ^ (s / 2) * Real.exp (-T i)) := by
          rw [integral_mul_const, integral_exp_neg_Ioi]
          have he : Real.exp (-(a i + T i)) * Real.exp (a i) = Real.exp (-T i) := by
            rw [← Real.exp_add]
            ring_nf
          calc Real.exp (-(a i + T i)) * (Ce * Real.exp (a i) * (1 + a i ^ 2) ^ (s / 2))
              = Ce * (1 + a i ^ 2) ^ (s / 2) * (Real.exp (-(a i + T i)) * Real.exp (a i)) := by
                ring
            _ = _ := by rw [he]; ring
  -- The squeeze.
  have hlim : Tendsto (fun i ↦ √2 * (√(∫ u in S i, f₁ i u) * √(∫ u in S i, row i u)) +
      √(Ce * (Cr' * Real.pi) * ((1 + a i ^ 2) ^ (s / 2) * Real.exp (-T i)))) l (𝓝 0) := by
    have h := (hX.const_mul √2).add ((hext.const_mul (Ce * (Cr' * Real.pi))).sqrt)
    simpa using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun i ↦ by positivity) ?_
  filter_upwards [hS, hcol, hY, hZ, hrow, hcolc] with i hSi hi hYi hZi hri hci
  have hf₁i : IntegrableOn (f₁ i) (S i) :=
    (Continuous.integrableOn_Icc ((((hci.sub (hgc i)).max continuous_const).div_const 2) :
      Continuous (f₁ i))).mono_set hSi
  have hf₂i : IntegrableOn (f₂ i) (S i) :=
    (Continuous.integrableOn_Icc ((hci.min (hgc i)) : Continuous (f₂ i))).mono_set hSi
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
    exact sqrt_add_le_sqrt_add_sqrt_profile (by positivity) hf₂0
  have hcorr : √(∫ u in S i, f₂ i u) * √(∫ u in S i, row i u) ≤
      √(Ce * (Cr' * Real.pi) * ((1 + a i ^ 2) ^ (s / 2) * Real.exp (-T i))) := by
    rw [← Real.sqrt_mul hf₂0]
    refine Real.sqrt_le_sqrt ?_
    calc (∫ u in S i, f₂ i u) * ∫ u in S i, row i u
        ≤ (Ce * ((1 + a i ^ 2) ^ (s / 2) * Real.exp (-T i))) * (Cr' * Real.pi) :=
          mul_le_mul hZi hYi hr0 (by positivity)
      _ = _ := by ring
  calc √(∫ u in S i, col i u) * √(∫ u in S i, row i u)
      ≤ (√2 * √(∫ u in S i, f₁ i u) + √(∫ u in S i, f₂ i u)) * √(∫ u in S i, row i u) :=
        mul_le_mul_of_nonneg_right hsq (Real.sqrt_nonneg _)
    _ = √2 * (√(∫ u in S i, f₁ i u) * √(∫ u in S i, row i u)) +
          √(∫ u in S i, f₂ i u) * √(∫ u in S i, row i u) := by ring
    _ ≤ _ := by linarith

/-- The partition of the centres used for the projection defect along cofinal profiles:
`(-∞, c₀)`, `[c₀, c₁]`, `(c₁, c₂]`, `(c₂, c₃]`, `(c₃, c₄]` and `(c₄, ∞)`. -/
private def floorRegion (c₀ c₁ c₂ c₃ c₄ : ℝ) : Fin 6 → Set ℝ :=
  ![Iio c₀, Icc c₀ c₁, Ioc c₁ c₂, Ioc c₂ c₃, Ioc c₃ c₄, Ioi c₄]

private theorem measurableSet_floorRegion (c₀ c₁ c₂ c₃ c₄ : ℝ) (r : Fin 6) :
    MeasurableSet (floorRegion c₀ c₁ c₂ c₃ c₄ r) := by
  fin_cases r
  · exact measurableSet_Iio
  · exact measurableSet_Icc
  · exact measurableSet_Ioc
  · exact measurableSet_Ioc
  · exact measurableSet_Ioc
  · exact measurableSet_Ioi

private theorem sum_indicator_floorRegion {c₀ c₁ c₂ c₃ c₄ : ℝ} (h₀₁ : c₀ ≤ c₁) (h₁₂ : c₁ ≤ c₂)
    (h₂₃ : c₂ ≤ c₃) (h₃₄ : c₃ ≤ c₄) (u : ℝ) :
    ∑ r, (floorRegion c₀ c₁ c₂ c₃ c₄ r).indicator (fun _ ↦ (1 : ℂ)) u = 1 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, floorRegion, Matrix.cons_val_zero,
    Matrix.cons_val_succ, indicator_apply, mem_Iio, mem_Icc, mem_Ioc, mem_Ioi, add_zero]
  rcases lt_or_ge u c₀ with h0 | h0
  · have e1 : ¬ c₀ ≤ u := not_le.mpr h0
    have e2 : ¬ c₁ < u := not_lt.mpr (by linarith)
    have e3 : ¬ c₂ < u := not_lt.mpr (by linarith)
    have e4 : ¬ c₃ < u := not_lt.mpr (by linarith)
    have e5 : ¬ c₄ < u := not_lt.mpr (by linarith)
    simp [h0, e1, e2, e3, e4, e5]
  have e0 : ¬ u < c₀ := not_lt.mpr h0
  rcases le_or_gt u c₁ with h1 | h1
  · have e2 : ¬ c₁ < u := not_lt.mpr h1
    have e3 : ¬ c₂ < u := not_lt.mpr (by linarith)
    have e4 : ¬ c₃ < u := not_lt.mpr (by linarith)
    have e5 : ¬ c₄ < u := not_lt.mpr (by linarith)
    simp [h0, h1, e0, e2, e3, e4, e5]
  have e1 : ¬ u ≤ c₁ := not_le.mpr h1
  rcases le_or_gt u c₂ with h2 | h2
  · have e3 : ¬ c₂ < u := not_lt.mpr h2
    have e4 : ¬ c₃ < u := not_lt.mpr (by linarith)
    have e5 : ¬ c₄ < u := not_lt.mpr (by linarith)
    simp [h0, h1, h2, e0, e1, e3, e4, e5]
  have e2 : ¬ u ≤ c₂ := not_le.mpr h2
  rcases le_or_gt u c₃ with h3 | h3
  · have e4 : ¬ c₃ < u := not_lt.mpr h3
    have e5 : ¬ c₄ < u := not_lt.mpr (by linarith)
    simp [h0, h1, h2, h3, e0, e1, e2, e4, e5]
  have e3 : ¬ u ≤ c₃ := not_le.mpr h3
  rcases le_or_gt u c₄ with h4 | h4
  · have e5 : ¬ c₄ < u := not_lt.mpr h4
    simp [h0, h1, h2, h3, h4, e0, e1, e2, e3, e5]
  have e4 : ¬ u ≤ c₄ := not_le.mpr h4
  simp [h0, h1, h2, h3, h4, e0, e1, e2, e3, e4]

/-- Paper: Theorem 12.4.1.1, Step III, pp. 517–519. The projection defect tends to zero along a
filter with a frequency floor of its own. This is
`tendsto_hilbertTrace_projectionDefect_of_columnRowBounds_polar` (and, with `C_e = 0`,
`tendsto_hilbertTrace_projectionDefect_of_columnRowBounds`) with the floor `-N/2` of the
square-root path replaced by an independent `a`. Along `l` let `N → ∞`, `a → -∞` with `-N ≤ a`,
and let the window `T` satisfy `T / a → 0`, `T ≥ M + 1` eventually and
`(1 + a²)^{s/2} e^{-T} → 0`. Let `J` be injective, `P` idempotent, `R = 1 - P`, and let the nuclear
`A` factor as `∑ⱼ Xⱼ Yⱼ` through `L²(ℝ)` with continuous column and row vectors `col j u`,
`row j u` of the analysis operators of `(R L Xⱼ)*` and `Yⱼ J R`. Suppose that the columns are
bounded by the masked energies `E_in(u)` everywhere and by
`2 E_out(u) + C_e e^{-(u - a)} (1 + a²)^{s/2}` on `[a + T, N - √N]`, for masks `m` with
`‖m‖ ≤ 1`, `m = 0` off `[-N, N]` and `m = 1` on `[-N + 1, N - 1]`, and that the rows satisfy
`‖row j u‖² ≤ C_r (1 + u²)^{-(s+2)/2}` and vanish for `u < a - M`. Then `tr ((J P - J) L A) → 0`.

The trace is split by the six regions cut at `a - M`, `a + T`, `max (a + T) (-N/2)`, `N - √N` and
`N + √N` (`norm_hilbertTrace_projectionDefect_le_sum_regions`): below the floor the rows vanish,
on the window `[a - M, a + T]` `tendsto_sqrt_setIntegral_mul_sqrt_setIntegral_floorWindow`
applies, on `(a + T, max (a + T) (-N/2)]` the lower plateau lemma and on
`(max (a + T) (-N/2), N - √N]` the plateau lemma, both with the correction split off
(`tendsto_sqrt_setIntegral_mul_sqrt_setIntegral_add_floorCorrection`), and the edge and upper
lemmas on the last two regions. -/
theorem tendsto_hilbertTrace_projectionDefect_of_columnRowBounds_floor
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {s : ℝ} (hs : 0 ≤ s) {n : ℕ} (H : Fin n → ℝ → ℂ)
    (hH : ∀ j, ∀ K : ℕ, ∃ C, ∀ t, ‖H j t‖ ≤ C * (1 + |t|) ^ (-(K : ℝ)))
    {ι : Type*} {l : Filter ι} {N a T : ι → ℝ} (hN : Tendsto N l atTop)
    (ha : Tendsto a l atBot) (haN : ∀ᶠ i in l, -N i ≤ a i)
    (hT : Tendsto (fun i ↦ T i / a i) l (𝓝 0)) {M : ℝ} (hM : 0 ≤ M)
    (hTM : ∀ᶠ i in l, M + 1 ≤ T i)
    (hext : Tendsto (fun i ↦ (1 + a i ^ 2) ^ (s / 2) * Real.exp (-T i)) l (𝓝 0))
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
      (∀ j u, a i + T i ≤ u → u ≤ N i - √(N i) →
        ‖col j u‖ ^ 2 ≤ 2 * (∫ t, (1 + t ^ 2) ^ (s / 2) * ‖1 - m i t‖ ^ 2 * ‖H j (t - u)‖ ^ 2) +
          Ce * Real.exp (-(u - a i)) * (1 + a i ^ 2) ^ (s / 2)) ∧
      (∀ j u, ‖row j u‖ ^ 2 ≤ Cr * (1 + u ^ 2) ^ (-(s + 2) / 2)) ∧
      (∀ j u, u < a i - M → row j u = 0)) :
    Tendsto (fun i ↦ hilbertTrace ⟨((J i).comp (P i) - J i).comp (Lm i) * (A i).val,
      mul_mem_nuclearEndomorphisms_left _ (A i)⟩) l (𝓝 0) := by
  classical
  obtain ⟨G, hG, hGp⟩ := Filter.eventually_iff_exists_mem.mp hdata
  choose! X Y col row hfacts using hGp
  let c₀ (i : ι) : ℝ := a i - M
  let c₁ (i : ι) : ℝ := a i + T i
  let c₂ (i : ι) : ℝ := max (a i + T i) (-(N i / 2))
  let c₃ (i : ι) : ℝ := N i - √(N i)
  let c₄ (i : ι) : ℝ := N i + √(N i)
  let S (i : ι) (r : Fin 6) : Set ℝ := floorRegion (c₀ i) (c₁ i) (c₂ i) (c₃ i) (c₄ i) r
  have hSm (i : ι) (r : Fin 6) : MeasurableSet (S i r) := measurableSet_floorRegion _ _ _ _ _ r
  let g (i : ι) : ℝ := ∑ j, ∑ r, √(∫ u in S i r, ‖col i j u‖ ^ 2) *
    √(∫ u in S i r, ‖row i j u‖ ^ 2)
  have hG' : ∀ᶠ i in l, i ∈ G := hG
  have hTa : ∀ᶠ i in l, a i + T i ≤ 0 := by
    have h1 : ∀ᶠ i in l, -(1 / 2) < T i / a i := hT.eventually (lt_mem_nhds (by norm_num))
    filter_upwards [h1, ha.eventually_lt_atBot 0] with i hi hai
    have := (lt_div_iff_of_neg hai).mp hi
    linarith
  have hGood : ∀ᶠ i in l, i ∈ G ∧ 16 ≤ N i ∧ a i + T i ≤ 0 ∧ M + 1 ≤ T i ∧ -N i ≤ a i :=
    hG'.and ((hN.eventually_ge_atTop 16).and (hTa.and (hTM.and haN)))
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
    obtain ⟨hGi, hN16, hTa0, hTMi, -⟩ := hi
    obtain ⟨hJ, hP, hA, hcol, hrow, hcont, hin, -, hrowle, -⟩ := hfacts i hGi
    have hN0 : 0 ≤ N i := by linarith
    have hsq : √(N i) ≤ N i / 4 := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith
    have h₀₁ : c₀ i ≤ c₁ i := by
      simp only [c₀, c₁]
      linarith
    have h₁₂ : c₁ i ≤ c₂ i := le_max_left _ _
    have h₂₃ : c₂ i ≤ c₃ i := by
      simp only [c₂, c₃]
      exact max_le (by linarith) (by linarith)
    have h₃₄ : c₃ i ≤ c₄ i := by
      simp only [c₃, c₄]
      linarith [Real.sqrt_nonneg (N i)]
    refine norm_hilbertTrace_projectionDefect_le_sum_regions (J i) hJ (Lm i) (P i) hP (A i)
      (X i) (Y i) hA (S i) (hSm i) (sum_indicator_floorRegion h₀₁ h₁₂ h₂₃ h₃₄) (col i) (row i)
      hcol hrow (fun j r ↦ ?_) (fun j r ↦ ?_)
    · obtain ⟨Aj, -, hAj⟩ := exists_integrable_and_integral_le_of_le_maskedEnergy hs (hH j)
      exact (hAj (N i) hN0 (m i) hmi hm0i (fun u ↦ ‖col i j u‖ ^ 2)
        ((hcont j).1.norm.pow 2).aestronglyMeasurable (fun u ↦ by positivity)
        (hin j)).1.integrableOn
    · exact (hRowInt Cr (fun u ↦ ‖row i j u‖ ^ 2) ((hcont j).2.norm.pow 2)
        (fun u ↦ by positivity) (hrowle j)).integrableOn
  refine squeeze_zero_norm' hBound ?_
  rw [show (0 : ℝ) = ∑ j : Fin n, (0 : ℝ) by simp]
  refine tendsto_finsetSum _ fun j _ ↦ ?_
  simp only [Fin.sum_univ_six]
  rw [show (0 : ℝ) = 0 + 0 + 0 + 0 + 0 + 0 by norm_num]
  have hfacts' : ∀ᶠ i in l, i ∈ G := hG'
  -- The column and row facts, region by region.
  have hin' : ∀ᶠ i in l, ∀ u, 0 ≤ ‖col i j u‖ ^ 2 ∧
      ‖col i j u‖ ^ 2 ≤ ∫ t, (1 + t ^ 2) ^ (s / 2) * ‖m i t‖ ^ 2 * ‖H j (t - u)‖ ^ 2 := by
    filter_upwards [hfacts'] with i hi u
    exact ⟨by positivity, (hfacts i hi).2.2.2.2.2.2.1 j u⟩
  have hrow' : ∀ᶠ i in l, ∀ u, 0 ≤ ‖row i j u‖ ^ 2 ∧
      ‖row i j u‖ ^ 2 ≤ Cr * (1 + u ^ 2) ^ (-(s + 2) / 2) := by
    filter_upwards [hfacts'] with i hi u
    exact ⟨by positivity, (hfacts i hi).2.2.2.2.2.2.2.2.1 j u⟩
  have hplat' : ∀ᶠ i in l, ∀ u, a i + T i ≤ u → u ≤ N i - √(N i) → 0 ≤ ‖col i j u‖ ^ 2 ∧
      ‖col i j u‖ ^ 2 ≤
        2 * (∫ t, (1 + t ^ 2) ^ (s / 2) * ‖1 - m i t‖ ^ 2 * ‖H j (t - u)‖ ^ 2) +
          Ce * Real.exp (-(u - a i)) * (1 + a i ^ 2) ^ (s / 2) := by
    filter_upwards [hfacts'] with i hi u hu₁ hu₂
    exact ⟨by positivity, (hfacts i hi).2.2.2.2.2.2.2.1 j u hu₁ hu₂⟩
  have hcolc' : ∀ᶠ i in l, Continuous fun u ↦ ‖col i j u‖ ^ 2 := by
    filter_upwards [hfacts'] with i hi
    exact ((hfacts i hi).2.2.2.2.2.1 j).1.norm.pow 2
  have hEout0 (i : ι) (u : ℝ) :
      0 ≤ ∫ t, (1 + t ^ 2) ^ (s / 2) * ‖1 - m i t‖ ^ 2 * ‖H j (t - u)‖ ^ 2 :=
    integral_nonneg fun t ↦ by positivity
  refine ((((Tendsto.add ?_ ?_).add ?_).add ?_).add ?_).add ?_
  · -- Below the floor: the rows vanish.
    refine tendsto_sqrt_setIntegral_mul_sqrt_setIntegral_belowFloor (fun i ↦ hSm i 0) ?_
    filter_upwards [hfacts'] with i hi u hu
    have hu' : u < a i - M := hu
    rw [(hfacts i hi).2.2.2.2.2.2.2.2.2 j u hu', norm_zero]
    norm_num
  · -- The window above the floor.
    refine tendsto_sqrt_setIntegral_mul_sqrt_setIntegral_floorWindow hs (hH j) ha hT
      (hTM.mono fun i hi ↦ by linarith) hm hM (fun i ↦ hSm i 1)
      (Eventually.of_forall fun i u hu ↦ hu) (Cr := Cr) ?_ ?_
    · filter_upwards [hin'] with i hi u _ using hi u
    · filter_upwards [hrow'] with i hi u _ using hi u
  · -- The lower end of the plateau.
    have hS2 : ∀ᶠ i in l, S i 2 ⊆ Icc (-N i + 1) (-(N i / 2)) := by
      filter_upwards [hTM, haN] with i hTi hai u hu
      have hu' : a i + T i < u ∧ u ≤ max (a i + T i) (-(N i / 2)) := hu
      refine ⟨by linarith [hu'.1], ?_⟩
      rcases le_max_iff.mp hu'.2 with h | h
      · exact absurd h (not_le.mpr hu'.1)
      · exact h
    have hS2' : ∀ᶠ i in l, S i 2 ⊆ Icc (a i + T i) (N i - √(N i)) := by
      filter_upwards [hS2, hN.eventually_ge_atTop 16] with i hSi hNi u hu
      have hu' : a i + T i < u ∧ u ≤ max (a i + T i) (-(N i / 2)) := hu
      have hsq : √(N i) ≤ N i / 4 := by
        rw [Real.sqrt_le_left (by positivity)]
        nlinarith
      exact ⟨hu'.1.le, by linarith [(hSi hu).2]⟩
    refine tendsto_sqrt_setIntegral_mul_sqrt_setIntegral_add_floorCorrection hs hext
      (fun i ↦ hSm i 2) hS2' (hS2'.mono fun i hi u hu ↦ (hi hu).1) hCe
      (E := fun i u ↦ ∫ t, (1 + t ^ 2) ^ (s / 2) * ‖1 - m i t‖ ^ 2 * ‖H j (t - u)‖ ^ 2) hcolc' ?_
      (Eventually.of_forall fun i u _ ↦ hEout0 i u) (hrow'.mono fun i hi u _ ↦ hi u)
      (fun f hf ↦ tendsto_sqrt_setIntegral_mul_sqrt_setIntegral_lowerPlateau hs (hH j) hN hm hm1
        (fun i ↦ hSm i 2) hS2 hf (hrow'.mono fun i hi u _ ↦ hi u))
    filter_upwards [hplat', hS2'] with i hi hSi u hu
    exact hi u (hSi hu).1 (hSi hu).2
  · -- The plateau.
    have hS3 : ∀ᶠ i in l, S i 3 ⊆ Icc (-(N i / 2)) (N i - √(N i)) := by
      filter_upwards with i u hu
      have hu' : max (a i + T i) (-(N i / 2)) < u ∧ u ≤ N i - √(N i) := hu
      exact ⟨(le_max_right _ _).trans hu'.1.le, hu'.2⟩
    have hS3a : ∀ᶠ i in l, S i 3 ⊆ Ici (a i + T i) := by
      filter_upwards with i u hu
      have hu' : max (a i + T i) (-(N i / 2)) < u ∧ u ≤ N i - √(N i) := hu
      exact (le_max_left _ _).trans hu'.1.le
    have hS3' : ∀ᶠ i in l, S i 3 ⊆ Icc (-(N i / 2) + -1 + 1) (N i - √(N i)) := by
      filter_upwards [hS3] with i hi u hu
      exact ⟨by linarith [(hi hu).1], (hi hu).2⟩
    refine tendsto_sqrt_setIntegral_mul_sqrt_setIntegral_add_floorCorrection hs hext
      (fun i ↦ hSm i 3) hS3 hS3a hCe
      (E := fun i u ↦ ∫ t, (1 + t ^ 2) ^ (s / 2) * ‖1 - m i t‖ ^ 2 * ‖H j (t - u)‖ ^ 2) hcolc' ?_
      (Eventually.of_forall fun i u _ ↦ hEout0 i u) (hrow'.mono fun i hi u _ ↦ hi u)
      (fun f hf ↦ tendsto_sqrt_setIntegral_mul_sqrt_setIntegral_plateauRegion hs (hH j) hN hm
        hm1 (-1) (fun i ↦ hSm i 3) hS3' hf (hrow'.mono fun i hi u _ ↦ hi u))
    filter_upwards [hplat', hS3, hS3a] with i hi hSi hSai u hu
    exact hi u (hSai hu) (hSi hu).2
  · -- The edge of the mask.
    refine tendsto_sqrt_setIntegral_mul_sqrt_setIntegral_edgeRegion hs (hH j) hN hm
      (fun i ↦ hSm i 4) (Eventually.of_forall fun i u hu ↦ ⟨hu.1.le, hu.2⟩) (Cr := Cr) ?_ ?_
    · filter_upwards [hin'] with i hi u _ using hi u
    · filter_upwards [hrow'] with i hi u _ using hi u
  · -- Above the mask.
    refine tendsto_sqrt_setIntegral_mul_sqrt_setIntegral_upperRegion hs (hH j) hN hm hm0
      (fun i ↦ hSm i 5) (Eventually.of_forall fun i u hu ↦ le_of_lt hu) (Cr := Cr) ?_ ?_
    · filter_upwards [hin'] with i hi u _ using hi u
    · filter_upwards [hrow'] with i hi u _ using hi u

end ProfileGeneral

section ProfileConcrete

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

/-- Copy of the private `fourierMultiplier_criticalPhase_compSub_ae` of
`Sec4_WeightedProjectionDefectLimit.lean`: the Tate-phase multiplier commutes with translations
on Schwartz functions, `M(χ) (r (· - a)) = (M(χ) r)(· - a)` almost everywhere. -/
private theorem fourierMultiplier_criticalPhase_compSub_ae_prof (χ : PontryaginDual Jₛ)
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

/-- Copy of the private `logNorm_mk_expLog_defect` of `Sec4_WeightedProjectionDefectLimit.lean`:
the logarithm of the norm of `τ (exp x)` is `x`. -/
private theorem logNorm_mk_expLog_prof (τ : ℝ≥0ˣ →ₜ* Iₛ)
    (hτ : RightInverse τ (sIdeleNorm F S)) (x : ℝ) :
    ℓ (QuotientGroup.mk (τ (expLog x)) : Jₛ) = x := by
  have hn := (sIdeleQuotientNorm_mk F S (τ (expLog x))).trans (hτ (expLog x))
  change Real.log ((sIdeleQuotientNorm F S (QuotientGroup.mk (τ (expLog x)))).val : ℝ) = x
  rw [hn]
  have h := congrArg Multiplicative.toAdd
    (positiveRealLogEquiv.apply_symm_apply (Multiplicative.ofAdd x))
  exact (positiveRealLogEquiv_apply _).symm.trans h

/-- Copy of the private `norm_mk_expLog_defect` of `Sec4_WeightedProjectionDefectLimit.lean`:
the norm of `τ (exp x)` is `exp x`. -/
private theorem norm_mk_expLog_prof (τ : ℝ≥0ˣ →ₜ* Iₛ)
    (hτ : RightInverse τ (sIdeleNorm F S)) (x : ℝ) :
    (((Q) (QuotientGroup.mk (τ (expLog x)) : Jₛ)).val : ℝ) = Real.exp x := by
  have h := logNorm_mk_expLog_prof τ hτ x
  have hpos : 0 < (((Q) (QuotientGroup.mk (τ (expLog x)) : Jₛ)).val : ℝ) :=
    NNReal.coe_pos.mpr (Units.zero_lt _)
  rw [← Real.exp_log hpos]
  congr 1

/-- Copy of the private `ae_volume_of_ae_flatSobolev_defect` of
`Sec4_WeightedProjectionDefectLimit.lean`: an almost-everywhere statement for the flat Sobolev
measure holds for Lebesgue measure. -/
private theorem ae_volume_of_ae_flatSobolev_prof {s : ℝ} {P : ℝ → Prop}
    (h : ∀ᵐ x ∂νR(s), P x) : ∀ᵐ x ∂(volume : Measure ℝ), P x := by
  have hd : Measurable (intervalSobolevDensity 0 0 s) := by
    unfold intervalSobolevDensity
    fun_prop
  exact Isolated.levelPolarTransport_ae_of_withDensity hd.aemeasurable
    (fun x ↦ mul_pos (lt_max_of_lt_left (Real.exp_pos _))
      (Real.rpow_pos_of_pos (by positivity) _)) h

/-- Copy of the private `injective_inclusion_defect` of
`Sec4_WeightedProjectionDefectLimit.lean`: the inclusion `W(s) → W(0)` is injective. -/
private theorem injective_inclusion_prof {s : ℝ} (Jinc : W(s) →L[ℂ] W(0))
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

/-- Copy of the private `exists_abs_bound_of_hasCompactSupport` of
`Sec4_WeightedProjectionDefectLimit.lean`: a compactly supported function vanishes outside a
centred interval. -/
private theorem exists_abs_bound_of_hasCompactSupport_prof {f : ℝ → ℂ}
    (hf : HasCompactSupport f) : ∃ R, 0 ≤ R ∧ ∀ x, R < |x| → f x = 0 := by
  obtain ⟨R, hR⟩ := hf.isCompact.isBounded.subset_closedBall 0
  refine ⟨max R 0, le_max_right _ _, fun x hx ↦ image_eq_zero_of_notMem_tsupport fun hmem ↦ ?_⟩
  have h := hR hmem
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at h
  linarith [le_max_left R 0]

/-- The scales of a cofinal filter `l ≤ atTop ×ˢ atTop` with `p.2 ≤ p.1` eventually, for the
projection-defect bound: `N = log p.1 → ∞`, the floor `a = -log p.2 → -∞` with `-N ≤ a`, and the
window `T = √(log p.2)`, with `T / a → 0`, `T ≥ M + 1` eventually and
`(1 + a²)^{s/2} e^{-T} → 0`. -/
private theorem profileScales {l : Filter (ℝ × ℝ)} (hl : l ≤ atTop ×ˢ atTop)
    (hRad : ∀ᶠ p in l, p.2 ≤ p.1) {s : ℝ} (hs : 0 ≤ s) (M : ℝ) :
    Tendsto (fun p : ℝ × ℝ ↦ Real.log p.1) l atTop ∧
      Tendsto (fun p : ℝ × ℝ ↦ -Real.log p.2) l atBot ∧
      (∀ᶠ p in l, -Real.log p.1 ≤ -Real.log p.2) ∧
      Tendsto (fun p : ℝ × ℝ ↦ √(Real.log p.2) / -Real.log p.2) l (𝓝 0) ∧
      (∀ᶠ p in l, M + 1 ≤ √(Real.log p.2)) ∧
      Tendsto (fun p : ℝ × ℝ ↦
        (1 + (-Real.log p.2) ^ 2) ^ (s / 2) * Real.exp (-√(Real.log p.2))) l (𝓝 0) := by
  have h1 : Tendsto (fun p : ℝ × ℝ ↦ p.1) l atTop := tendsto_fst.mono_left hl
  have h2 : Tendsto (fun p : ℝ × ℝ ↦ p.2) l atTop := tendsto_snd.mono_left hl
  have hlog2 : Tendsto (fun p : ℝ × ℝ ↦ Real.log p.2) l atTop := Real.tendsto_log_atTop.comp h2
  refine ⟨Real.tendsto_log_atTop.comp h1, tendsto_neg_atTop_atBot.comp hlog2, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hRad, h2.eventually_gt_atTop 0] with p hp hp2
    exact neg_le_neg (Real.log_le_log hp2 hp)
  · have h := (tendsto_sqrt_div_self_atTop.comp hlog2).neg
    rw [neg_zero] at h
    refine h.congr fun p ↦ ?_
    simp only [Function.comp_apply, div_neg]
  · exact (Real.tendsto_sqrt_atTop.comp hlog2).eventually_ge_atTop _
  · refine ((tendsto_one_add_sq_rpow_mul_exp_neg_sqrt hs).comp hlog2).congr fun p ↦ ?_
    simp only [Function.comp_apply, neg_sq]

set_option maxHeartbeats 800000 in
/-- Paper: Theorem 12.4.1.1, Steps II–III, pp. 515–519. Lemma L12 of the cofinal projection
comparison (#7354) along cofinal profiles: the weighted projection defect tends to zero along
every filter `l ≤ atTop ×ˢ atTop` with `p.2 ≤ p.1` eventually, for the actual order-zero
operators of the order-zero theorem
`exists_sLocalTrace_compressedTrace_sub_sharpMass_tendsto_zero_orderZero_of_survivalProfiles`
(mrshu, #7854). Let `s ≥ 0`, let `J : W(s) → W(0)` be the inclusion, `L p : W(0) → W(s)` the
multiplication by the indicator of the annulus `p.1⁻¹ ≤ |q| ≤ p.1` (eventually), `P p` the
orthogonal projection of `W(s)` onto the full band `Isolated.sLocalFullPWSobolev` of order `s`
and radius `p.2`, and let `A₀ p = R CΦ T* M T` for a modulated cutoff `R` of radius `p.1` and
width `ε p ≤ (1 + |p.1|)⁻¹`, a reflected contraction `T` and the frequency cutoff `M` by
`b₀ p (e^{-x})`, `b₀ p` smooth, antitone, with values in `[0, 1]` and vanishing above `p.2`.
Then `tr ((J P - J) L A₀) → 0` along `l`.

The proof is that of `tendsto_hilbertTrace_weightedProjectionDefect_sqrtPath` with the spatial
log radius `N = log p.1` and the frequency floor `a = -log p.2` independent:
`tendsto_hilbertTrace_projectionDefect_of_columnRowBounds_floor` with the window
`T = √(log p.2)` replaces `tendsto_hilbertTrace_projectionDefect_of_columnRowBounds`, whose
regions use `a = -N/2`.
Deviation: the angular type is a single norm-one character and the band is the full band; only
the properties of the profiles that the proof uses are assumed. -/
theorem tendsto_hilbertTrace_weightedProjectionDefect_of_profiles {s : ℝ} (hs : 0 ≤ s)
    (τ : ℝ≥0ˣ →ₜ* Iₛ) (hτ : RightInverse τ (sIdeleNorm F S))
    (Φ : BruhatCompactSupport Jₛ) (angular : PontryaginDual J₁)
    (ε : ℝ × ℝ → ℝ) (hε : ∀ p, 0 < ε p ∧ ε p ≤ (1 + |p.1|)⁻¹)
    (l : Filter (ℝ × ℝ)) (hl : l ≤ atTop ×ˢ atTop) (hRad : ∀ᶠ p in l, p.2 ≤ p.1)
    (ρ : ℝ × ℝ → Jₛ → ℝ) (b₀ : ℝ × ℝ → ℝ → ℝ)
    (hbSmooth : ∀ p, ContDiff ℝ (∞ : ℕ∞ω) (b₀ p)) (hbAnti : ∀ p, Antitone (b₀ p))
    (hb01 : ∀ p r, 0 ≤ b₀ p r ∧ b₀ p r ≤ 1) (hbHigh : ∀ p r, p.2 ≤ r → b₀ p r = 0)
    (Jinc : ℝ × ℝ → W(s) →L[ℂ] W(0))
    (hJ : ∀ᶠ p in l, ∀ f, (Jinc p f : Jₛ → ℂ) =ᵐ[ν(0)] (f : Jₛ → ℂ))
    (Llift : ℝ × ℝ → W(0) →L[ℂ] W(s))
    (hL : ∀ᶠ p in l, ∀ f, (Llift p f : Jₛ → ℂ) =ᵐ[ν(s)]
      {q : Jₛ | (((Q) q).val : ℝ) ∈ Icc p.1⁻¹ p.1}.indicator (f : Jₛ → ℂ))
    (A0 : ℝ × ℝ → nuclearEndomorphisms W(0)) :
    let b (p : ℝ × ℝ) (r : ℝ) : ℂ := b₀ p r
    let Actual (p : ℝ × ℝ) (Cn : nuclearEndomorphisms W(0)) : Prop :=
      ∃ (hρ : IsModulatedCutoff Q p.1 (ε p) (ρ p))
        (χ : PontryaginDual Jₛ) (T : W(0) →L[ℂ] FlatL2) (M : FlatL2 →L[ℂ] FlatL2),
        χ.comp include₁ = angular ∧ (∀ t, χ (QuotientGroup.mk (τ t)) = 1) ∧
        sLocalFullReflectedGenAE τ angular χ T ∧
        (∀ r, (M r : ℝ → ℂ) =ᵐ[volume] fun x ↦ b p (Real.exp (-x)) * r x) ∧
        p.1⁻¹ + ε p < p.1 - ε p ∧
        sLocalReflectedPolarLineData (F := F) (S := S) angular p.2 T ∧
        let R : W(0) →L[ℂ] W(0) := lpCutoffMultiplier ν(0) (ρ p) hρ.measurable hρ.abs_le_one
        let CΦ : W(0) →L[ℂ] W(0) := hardySobolevTestAction μJ Q 0 0 0 le_rfl le_rfl Φ
        Cn.val = (R.comp CΦ).comp (T.adjoint.comp (M.comp T))
    (∀ᶠ p in l, Actual p (A0 p)) →
    let defectTrace (p : ℝ × ℝ) : ℂ :=
      let K : Submodule ℂ W(s) := full(s, hs, angular, p.2)
      letI : CompleteSpace K :=
        (show IsClosed (K : Set W(s)) from
          Submodule.isClosed_topologicalClosure _).completeSpace_coe
      let E := ((Jinc p).comp K.starProjection - Jinc p).comp (Llift p)
      hilbertTrace ⟨E * (A0 p).val, mul_mem_nuclearEndomorphisms_left E (A0 p)⟩
    Tendsto defectTrace l (𝓝 0) := by
  intro b Actual hAct defectTrace
  classical
  -- The flat factorization (L11).
  have h11 := exists_sLocalFullReflected_flatFactorization_orderZero τ hτ angular Φ
  obtain ⟨χ₀, Lf, U₀, k, u₁, v₁, u₂, H, ψ, CH, Cψ, h11⟩ := h11
  obtain ⟨hχ₀, hsec₀, hLf, -, -, hkc, hu₁c, hv₁c, hu₂c, -, hH0, hH1, hψ0, hψ1, hCH, hCψ,
    hFac⟩ := h11
  -- The adjoint of the reflected coordinates (L10).
  have h10 := exists_sLocalFullReflectedCoordinates_adjoint_eq_lift τ hτ angular
  obtain ⟨Qr, Lr, Ur, -, hr1, hr2⟩ := h10
  obtain ⟨hLr, hUr, -⟩ := hr1 χ₀ hχ₀ hsec₀
  -- Band membership of weighted lifts (L9).
  have h9 := exists_sLocalFullReflectedCoordinates_weightedLift_mem hs τ hτ angular
  obtain ⟨χ₉, Q₉, Lf₉, U₉, Ls, h9⟩ := h9
  obtain ⟨hχ₉, hsec₉, -, -, -, -, hLs, hBand⟩ := h9
  have hχeq : χ₉ = χ₀ :=
    pontryaginDual_sIdeleQuotient_eq_of_section τ hτ (hχ₉.trans hχ₀.symm) hsec₉ hsec₀
  rw [hχeq] at hLs hBand
  -- Supports of the compactly supported factors.
  let uu : Fin 2 → 𝓢(ℝ, ℂ) := ![u₁, u₂]
  have hHu : ∀ j : Fin 2, H j = M(χ₀) (uu j) := Fin.forall_fin_two.mpr ⟨hH0, hH1⟩
  have huuc : ∀ j : Fin 2, HasCompactSupport (uu j) := Fin.forall_fin_two.mpr ⟨hu₁c, hu₂c⟩
  have hψc : ∀ j : Fin 2, HasCompactSupport (ψ j) :=
    Fin.forall_fin_two.mpr ⟨hψ0 ▸ hv₁c, hψ1 ▸ hkc⟩
  obtain ⟨R₁, hR₁, hR₁z⟩ := exists_abs_bound_of_hasCompactSupport_prof (huuc 0)
  obtain ⟨R₂, hR₂, hR₂z⟩ := exists_abs_bound_of_hasCompactSupport_prof (huuc 1)
  obtain ⟨R₃, hR₃, hR₃z⟩ := exists_abs_bound_of_hasCompactSupport_prof (hψc 0)
  obtain ⟨R₄, hR₄, hR₄z⟩ := exists_abs_bound_of_hasCompactSupport_prof (hψc 1)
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
  rcases l.eq_or_neBot with rfl | hlne
  · exact tendsto_bot
  obtain ⟨p₀, hp₀⟩ := hJ.exists
  have hJeq : ∀ᶠ p in l, Jinc p = Jinc p₀ := hJ.mono fun p hp ↦ by
    ext1 f
    exact Lp.ext ((hp f).trans (hp₀ f).symm)
  -- The row constants.
  choose Crow hCrow0 hCrow using fun j : Fin 2 ↦
    exists_sq_norm_inclusion_adjoint_reflectedRow_sub_le hs τ hτ χ₀ Ur hUr Lr hLr (Jinc p₀)
      hp₀ Ls hLs ((ψ j).smooth 1) (hψc j)
  let Cr : ℝ := ∑ j, Crow j
  have hCr (j : Fin 2) : Crow j ≤ Cr :=
    Finset.single_le_sum (fun j _ ↦ hCrow0 j) (Finset.mem_univ j)
  -- The scales of the filter.
  obtain ⟨hNlim, ha, haN, hT, hTM, hext⟩ := profileScales hl hRad hs Msupp
  have hp1 : ∀ᶠ p in l, (2 : ℝ) ≤ p.1 :=
    (tendsto_fst.mono_left hl).eventually (eventually_ge_atTop (2 : ℝ))
  have hp2 : ∀ᶠ p in l, (1 : ℝ) ≤ p.2 :=
    (tendsto_snd.mono_left hl).eventually (eventually_ge_atTop (1 : ℝ))
  -- The flat masks.
  let σ' : ℝ → Jₛ := fun t ↦ QuotientGroup.mk (τ (expLog t))
  have hσ'c : Continuous σ' := QuotientGroup.continuous_mk.comp
    (τ.continuous.comp (positiveRealLogEquiv.symm.continuous.comp continuous_ofAdd))
  let ρf (p : ℝ × ℝ) (t : ℝ) : ℝ := ρ p (σ' t)
  let mask (p : ℝ × ℝ) (t : ℝ) : ℂ :=
    (Icc (-Real.log p.1) (Real.log p.1)).indicator (fun t ↦ (ρf p t : ℂ)) t
  have hmask : ∀ᶠ p in l, (∀ t, ‖mask p t‖ ≤ 1) ∧
      (∀ t, |t| ≤ Real.log p.1 - 1 → mask p t = 1) := by
    filter_upwards [hAct, hp1] with p hActL hL2
    obtain ⟨hρ, -⟩ := hActL
    refine ⟨fun t ↦ ?_, fun t ht ↦ ?_⟩
    · by_cases ht : t ∈ Icc (-Real.log p.1) (Real.log p.1)
      · simp only [mask, indicator_of_mem ht, Complex.norm_real, Real.norm_eq_abs]
        exact hρ.abs_le_one _
      · simp only [mask, indicator_of_notMem ht, norm_zero, zero_le_one]
    · have hlog : 0 < Real.log p.1 := Real.log_pos (by linarith)
      have htI : t ∈ Icc (-Real.log p.1) (Real.log p.1) :=
        ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
      simp only [mask, indicator_of_mem htI]
      have hone := hρ.eq_one (x := σ' t) ?_
      · change ((ρ p (σ' t) : ℝ) : ℂ) = 1
        rw [hone, Pi.one_apply, Complex.ofReal_one]
      · change (((Q) (σ' t)).val : ℝ) ∈ Icc (p.1⁻¹ + ε p) (p.1 - ε p)
        rw [norm_mk_expLog_prof τ hτ]
        have hL0 : 0 < p.1 := by linarith
        have hεle : ε p ≤ p.1⁻¹ :=
          (hε p).2.trans (inv_anti₀ hL0 (by rw [abs_of_pos hL0]; linarith))
        have hLinv : p.1⁻¹ ≤ 1 / 2 := by
          rw [inv_le_comm₀ hL0 (by norm_num)]
          linarith
        have he : 2 < Real.exp 1 := by
          have := Real.add_one_lt_exp (one_ne_zero (α := ℝ))
          linarith
        have ht1 : t ≤ Real.log p.1 - 1 := le_trans (le_abs_self t) ht
        have ht2 : 1 - Real.log p.1 ≤ t := by linarith [neg_abs_le t]
        constructor
        · have h1 : Real.exp (1 - Real.log p.1) ≤ Real.exp t := Real.exp_le_exp.mpr ht2
          rw [Real.exp_sub, Real.exp_log hL0] at h1
          have h2 : 2 / p.1 ≤ Real.exp 1 / p.1 := div_le_div_of_nonneg_right he.le hL0.le
          have h3 : 2 / p.1 = p.1⁻¹ + p.1⁻¹ := by ring
          linarith
        · have h1 : Real.exp t ≤ Real.exp (Real.log p.1 - 1) := Real.exp_le_exp.mpr ht1
          rw [Real.exp_sub, Real.exp_log hL0] at h1
          have h2 : p.1 / Real.exp 1 ≤ p.1 / 2 :=
            div_le_div_of_nonneg_left hL0.le (by norm_num) he.le
          linarith
  have hmask0 : ∀ᶠ p in l, ∀ t, Real.log p.1 < |t| → mask p t = 0 :=
    Eventually.of_forall fun p t ht ↦ indicator_of_notMem
      (fun (h : t ∈ Icc (-Real.log p.1) (Real.log p.1)) ↦
        (not_le.mpr ht) (abs_le.mpr ⟨h.1, h.2⟩)) _
  have hHdecay (j : Fin 2) (K : ℕ) : ∃ C, ∀ t, ‖H j t‖ ≤ C * (1 + |t|) ^ (-(K : ℝ)) :=
    schwartz_norm_le_one_add_abs_rpow_neg (H j) K
  let Kb (p : ℝ × ℝ) : Submodule ℂ W(s) := full(s, hs, angular, p.2)
  have hKc (p : ℝ × ℝ) : CompleteSpace (Kb p) :=
    (show IsClosed (Kb p : Set W(s)) from
      Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let Pb (p : ℝ × ℝ) : W(s) →L[ℂ] W(s) :=
    letI := hKc p
    (Kb p).starProjection
  have key := tendsto_hilbertTrace_projectionDefect_of_columnRowBounds_floor hs
    (fun j ↦ (H j : ℝ → ℂ)) hHdecay hNlim ha haN hT hMsupp hTM hext mask
    (hmask.mono fun _ h ↦ h.1) hmask0 (hmask.mono fun _ h ↦ h.2) Cr 0 le_rfl Jinc Llift Pb A0 ?_
  · exact key
  have := hasTemperateGrowth_intervalSobolevMeasure s
  filter_upwards [hAct, hp1, hp2, hL, hTM, hJ, hJeq] with p hActL hL2 hB1 hLL hTMp hJp hJeqp
  obtain ⟨hρ, χ, T, M, hχ, hsec, hGen, hM, -, hLine, hOp⟩ := hActL
  have hL0 : 0 < p.1 := by linarith
  have hB : 0 < p.2 := by linarith
  have hbB : ∀ r, p.2 < r → b p r = 0 := fun r hr ↦ by
    change ((b₀ p r : ℝ) : ℂ) = 0
    rw [hbHigh p r hr.le, Complex.ofReal_zero]
  -- The spatial mask on the line.
  have hρfm : Measurable (ρf p) := hρ.measurable.comp hσ'c.measurable
  have hρfb : ∀ t, |ρf p t| ≤ 1 := fun t ↦ hρ.abs_le_one _
  have hρfT : ∀ t, Real.log p.1 < t → ρf p t = 0 := by
    intro t ht
    by_contra hne
    have hmem : σ' t ∈ tsupport (ρ p) := subset_closure (mem_support.mpr hne)
    have hle : (((Q) (σ' t)).val : ℝ) ≤ p.1 := (hρ.support_subset hmem).2
    rw [norm_mk_expLog_prof τ hτ] at hle
    have hlt := Real.exp_lt_exp.mpr ht
    rw [Real.exp_log hL0] at hlt
    linarith
  have hρρf : ∀ q : Jₛ, ρ p q = ρf p (ℓ q) := by
    obtain ⟨ρ', -, -, -, hρ'⟩ := hρ.exists_eq_comp_logNorm τ hτ
    intro q
    have h1 : ρ p q = ρ' (ℓ q) := congrFun hρ' q
    have h2 : ρf p (ℓ q) = ρ' (ℓ (QuotientGroup.mk (τ (expLog (ℓ q))) : Jₛ)) := congrFun hρ' _
    rw [h1, h2, logNorm_mk_expLog_prof τ hτ]
  obtain ⟨Mρ, hMρ⟩ := exists_l2Multiplier (volume : Measure ℝ) (fun t ↦ (ρf p t : ℂ))
    (Complex.measurable_ofReal.comp hρfm).aestronglyMeasurable 1 (fun t ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact hρfb t)
  let R0 : W(0) →L[ℂ] W(0) :=
    lpCutoffMultiplier ν(0) (ρ p) hρ.measurable hρ.abs_le_one
  have hR0 : ∀ v, (R0 v : Jₛ → ℂ) =ᵐ[ν(0)] fun q ↦ (ρf p (ℓ q) : ℂ) * v q := fun v ↦ by
    filter_upwards [lpCutoffMultiplier_apply ν(0) (ρ p) hρ.measurable hρ.abs_le_one v]
      with q hq
    rw [hq, hρρf]
  have hFacL := hFac p.2 hB χ hχ hsec T hGen hLine.1 (b p) hbB M hM (ρf p)
    (Real.log p.1) hρfm hρfb hρfT R0 hR0 Mρ hMρ
  -- The operators, columns and rows.
  let X (j : Fin 2) : FlatL2 →L[ℂ] W(0) := Lf.toContinuousLinearMap.comp (Mρ.comp (CH j))
  let Y (j : Fin 2) : W(0) →L[ℂ] FlatL2 := (Cψ j).comp (M.comp T)
  let := hKc p
  let R' : W(s) →L[ℂ] W(s) := 1 - Pb p
  let Zc : FlatL2 →L[ℂ] W(s) := R'.comp ((Llift p).comp (Lf.toContinuousLinearMap.comp Mρ))
  let Zr : W(s) →L[ℂ] FlatL2 := M.comp (T.comp ((Jinc p).comp R'))
  let τH (j : Fin 2) (u : ℝ) : FlatL2 := (SchwartzMap.compSubConstCLM ℂ u (H j)).toLp 2
  let ψb (j : Fin 2) (u : ℝ) : FlatL2 := (SchwartzMap.compSubConstCLM ℂ u (ψs j)).toLp 2
  have hv (j : Fin 2) (u : ℝ) :
      (Mρ (τH j u) : ℝ → ℂ) =ᵐ[volume] fun t ↦ (ρf p t : ℂ) * H j (t - u) := by
    filter_upwards [hMρ (τH j u), SchwartzMap.coeFn_toLp
      (SchwartzMap.compSubConstCLM ℂ u (H j)) 2 (volume : Measure ℝ)] with t h1 h2
    rw [h1, h2, SchwartzMap.compSubConstCLM_apply]
  -- The row vectors are `R J* T* φ_u = R J* Lf (U* φ_u)`.
  let bb : ℝ → ℂ := fun y ↦ b p (Real.exp (-y))
  have hbbS : ContDiff ℝ (∞ : ℕ∞ω) bb :=
    (Complex.ofRealCLM.contDiff.comp (hbSmooth p)).comp (Real.contDiff_exp.comp contDiff_neg)
  have hbbC : Continuous bb := hbbS.continuous
  have hbbA : ∀ y, y < -Real.log p.2 → bb y = 0 := by
    intro y hy
    refine hbB _ ?_
    have h1 : Real.exp (Real.log p.2) < Real.exp (-y) := Real.exp_lt_exp.mpr (by linarith)
    rwa [Real.exp_log hB] at h1
  have hφ (j : Fin 2) (u : ℝ) := memLp_row hbbC (ψ j).continuous (hψc j) u 2
  have hMadj : M.adjoint = M :=
    adjoint_eq_self_of_ae_mul (g := fun x ↦ b p (Real.exp (-x)))
      (fun x ↦ Complex.conj_ofReal _) M hM
  have hR'adj : R'.adjoint = R' :=
    ((IsSelfAdjoint.one (R := W(s) →L[ℂ] W(s))).sub
      (isSelfAdjoint_starProjection (Kb p))).adjoint_eq
  have hMψ (j : Fin 2) (u : ℝ) : M (ψb j u) = (hφ j u).toLp _ := by
    apply Lp.ext
    filter_upwards [hM (ψb j u), SchwartzMap.coeFn_toLp
      (SchwartzMap.compSubConstCLM ℂ u (ψs j)) 2 (volume : Measure ℝ),
      (hφ j u).coeFn_toLp] with y h1 h2 h3
    rw [h1, h2, h3, SchwartzMap.compSubConstCLM_apply]
    change bb y * star (ψ j (-(y - u))) = bb y * star (ψ j (u - y))
    rw [neg_sub]
  have hvan (j : Fin 2) (u : ℝ) : ∀ᵐ x : ℝ ∂volume, x < -Real.log p.2 →
      ((hφ j u).toLp _ : ℝ → ℂ) x = 0 := by
    filter_upwards [(hφ j u).coeFn_toLp] with x hx hlt
    rw [hx, hbbA x hlt, zero_mul]
  have hTadj := ((hr2 p.2 hB).2 χ hχ hsec T hGen hLine.1).2
  have hrowEq (j : Fin 2) (u : ℝ) : Zr.adjoint (ψb j u) =
      R' ((Jinc p).adjoint (Lr (Ur.symm ((hφ j u).toLp _)))) := by
    simp only [Zr, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_apply, hMadj,
      hR'adj, hMψ, (hTadj _ (hvan j u)).2.1]
  refine ⟨X, Y, fun j u ↦ Zc (τH j u), fun j u ↦ Zr.adjoint (ψb j u),
    injective_inclusion_prof (Jinc p) hJp, (Kb p).isIdempotentElem_starProjection.eq,
    hOp.trans hFacL, fun j f ↦ adjoint_comp_l2Convolution_ae Zc (H j) (CH j) (hCH j) f,
    fun j f ↦ l2Convolution_comp_apply_ae Zr (ψ j) (ψs j) (fun x ↦ rfl) (Cψ j) (hCψ j) f,
    fun j ↦ ⟨Zc.continuous.comp (continuous_toLp_compSubConstCLM (H j)),
      Zr.adjoint.continuous.comp (continuous_toLp_compSubConstCLM (ψs j))⟩, ?_, ?_, ?_, ?_⟩
  · -- Columns: the masked energy.
    intro j u
    exact sq_norm_complement_annularLift_orderZeroLift_maskedTranslate_le_indicator τ hτ χ₀ Lf
      hLf hL0 (Llift p) hLL (Kb p) (Mρ (τH j u)) (hv j u)
  · -- Columns above the window: the leakage.
    intro j u hu₁ _
    let rc : 𝓢(ℝ, ℂ) := SchwartzMap.compSubConstCLM ℂ u (uu j)
    let Gc : FlatW(s) := (M(χ₀) rc).toLp 2 νR(s)
    have hGc9 : (Gc : ℝ → ℂ) =ᵐ[volume] M(χ₀) rc :=
      ae_volume_of_ae_flatSobolev_prof (SchwartzMap.coeFn_toLp _ 2 νR(s))
    have hGc : (Gc : ℝ → ℂ) =ᵐ[volume] fun t ↦ H j (t - u) := by
      refine hGc9.trans ?_
      rw [hHu j]
      exact fourierMultiplier_criticalPhase_compSub_ae_prof χ₀ Ur hUr (uu j) u
    have hrcc : HasCompactSupport rc := by
      have hcomp : (rc : ℝ → ℂ) = uu j ∘ Homeomorph.subRight u := rfl
      rw [hcomp]
      exact (huuc j).comp_homeomorph _
    have hrcs : tsupport rc ⊆ Ici (-Real.log p.2) := by
      refine closure_minimal (fun x hx ↦ ?_) isClosed_Ici
      have hx' : uu j (x - u) ≠ 0 := hx
      have habs : |x - u| ≤ Msupp := by
        by_contra hlt
        exact hx' (huuz j _ (not_le.mp hlt))
      rw [mem_Ici]
      linarith [neg_abs_le (x - u)]
    have hGcK : Ls Gc ∈ Kb p := (hBand p.2 hB).2 rc hrcc hrcs Gc hGc9
    have hcol := sq_norm_complement_annularLift_orderZeroLift_maskedTranslate_le_of_mem_indicator
      τ hτ χ₀ Lf hLf hL0 (Llift p) hLL Ls hLs (Kb p) (Mρ (τH j u)) (hv j u) Gc hGc hGcK
    exact hcol.trans (le_two_mul_add_zero_mul_profile (integral_nonneg fun t ↦ by positivity) _ _)
  · -- Rows: the bound normalized at the centre.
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
      ae_volume_of_ae_flatSobolev_prof (SchwartzMap.coeFn_toLp _ 2 νR(s))
    have hφS : (hφ j u).toLp _ = φS.toLp 2 :=
      Lp.ext ((hφ j u).coeFn_toLp.trans (SchwartzMap.coeFn_toLp φS 2 volume).symm)
    have hG : (G : ℝ → ℂ) =ᵐ[volume] (Ur.symm ((hφ j u).toLp _) : ℝ → ℂ) := by
      rw [hφS, reflected_symm_toLp_schwartz χ₀ Ur hUr φS]
      exact hG9.trans (SchwartzMap.coeFn_toLp _ 2 volume).symm
    have hφSs : tsupport φS ⊆ Ici (-Real.log p.2) := by
      refine closure_minimal (fun x hx ↦ ?_) isClosed_Ici
      by_contra hxn
      have hlt : x < -Real.log p.2 := not_le.mp hxn
      apply hx
      change bb x * _ = 0
      rw [hbbA x hlt, zero_mul]
    have hGK : Ls G ∈ Kb p := (hBand p.2 hB).2 φS hcs hφSs G hG9
    obtain ⟨hbbI, hbbV⟩ := integrable_and_integral_norm_deriv_ofReal_le_one_of_monotone
      (f := fun y ↦ b₀ p (Real.exp (-y)))
      (fun y₁ y₂ h ↦ hbAnti p (Real.exp_le_exp.mpr (neg_le_neg h)))
      (fun y ↦ (hb01 p _).1) (fun y ↦ (hb01 p _).2)
    have hbb1 : ∀ y, ‖bb y‖ ≤ 1 := fun y ↦ by
      change ‖((b₀ p (Real.exp (-y)) : ℝ) : ℂ)‖ ≤ 1
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hb01 p _).1]
      exact (hb01 p _).2
    have hbound := hCrow j u bb (hbbS.differentiable (by simp)) hbb1 hbbI hbbV (hφ j u) G hG
    rw [← hJeqp] at hbound
    have hle := norm_one_sub_starProjection_apply_le (Kb p)
      ((Jinc p).adjoint (Lr (Ur.symm ((hφ j u).toLp _))))
      ((((intervalSobolevDensity 0 0 s u)⁻¹ : ℝ) : ℂ) • Ls G) ((Kb p).smul_mem _ hGK)
    calc ‖R' ((Jinc p).adjoint (Lr (Ur.symm ((hφ j u).toLp _))))‖ ^ 2
        ≤ ‖(Jinc p).adjoint (Lr (Ur.symm ((hφ j u).toLp _))) -
            (((intervalSobolevDensity 0 0 s u)⁻¹ : ℝ) : ℂ) • Ls G‖ ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hle 2
      _ ≤ Crow j * (1 + u ^ 2) ^ (-(s + 2) / 2) := hbound
      _ ≤ Cr * (1 + u ^ 2) ^ (-(s + 2) / 2) :=
          mul_le_mul_of_nonneg_right (hCr j) (by positivity)
  · -- Rows vanish to the left of the frequency cutoff.
    intro j u hu
    beta_reduce
    rw [hrowEq j u, toLp_reflectedRow_eq_zero_of_lt hbbA
      (fun x hx ↦ hψz j x (by rw [abs_of_neg (by linarith)]; linarith)) hu (hφ j u),
      map_zero, map_zero, map_zero, map_zero]

set_option maxHeartbeats 3200000 in
/-- Paper: Theorem 12.4.1.1, Step III, pp. 517–519. Lemma L14 of the cofinal projection
comparison (#7354) along cofinal profiles: in the trivial angular character the polar-free
projections of orders `s` and `0` give the same compressed traces in the limit, along every
filter `l ≤ atTop ×ˢ atTop` with `p.2 ≤ p.1` eventually. Let `s ≥ 0`, `J : W(s) → W(0)` the
inclusion, `L p : W(0) → W(s)` the multiplication by the indicator of the annulus
`p.1⁻¹ ≤ |q| ≤ p.1` (eventually), `P p` and `P₀ p` the orthogonal projections onto the polar-free
bands `sLocalInvariantPWSobolev` of orders `s` and `0` and radius `p.2`, and `A₀ p` the actual
order-zero operators of `tendsto_hilbertTrace_weightedProjectionDefect_of_profiles` with the
trivial angular character. Then `tr ((J P - P₀ J) L A₀) → 0` along `l`.

The proof is that of `tendsto_hilbertTrace_polarProjectionDefect_sqrtPath`: the trace is
`tr ((J P - J) L (A₀ Q₀))` for `Q₀ = 1 - |u₀⟩⟨u₀|`, `u₀` the unit vector of the order-zero polar
line (`hilbertTrace_polarDefect_eq_comp_complement`), and the columns carry the moment correction
`C_e e^{-(u - a)} (1 + a²)^{s/2}` with the floor `a = -log p.2`, which is kept in this form instead
of being bounded by `(1 + N²)^{s/2}`.
`tendsto_hilbertTrace_projectionDefect_of_columnRowBounds_floor` with `N = log p.1` and the window `T = √(log p.2)` concludes.
Deviation: the angular type is trivial and the band is the polar-free band; only the properties
of the profiles that the proof uses are assumed. -/
theorem tendsto_hilbertTrace_polarProjectionDefect_of_profiles {s : ℝ} (hs : 0 ≤ s)
    (τ : ℝ≥0ˣ →ₜ* Iₛ) (hτ : RightInverse τ (sIdeleNorm F S))
    (Φ : BruhatCompactSupport Jₛ)
    (ε : ℝ × ℝ → ℝ) (hε : ∀ p, 0 < ε p ∧ ε p ≤ (1 + |p.1|)⁻¹)
    (l : Filter (ℝ × ℝ)) (hl : l ≤ atTop ×ˢ atTop) (hRad : ∀ᶠ p in l, p.2 ≤ p.1)
    (ρ : ℝ × ℝ → Jₛ → ℝ) (b₀ : ℝ × ℝ → ℝ → ℝ)
    (hbSmooth : ∀ p, ContDiff ℝ (∞ : ℕ∞ω) (b₀ p)) (hbAnti : ∀ p, Antitone (b₀ p))
    (hb01 : ∀ p r, 0 ≤ b₀ p r ∧ b₀ p r ≤ 1) (hbHigh : ∀ p r, p.2 ≤ r → b₀ p r = 0)
    (Jinc : ℝ × ℝ → W(s) →L[ℂ] W(0))
    (hJ : ∀ᶠ p in l, ∀ f, (Jinc p f : Jₛ → ℂ) =ᵐ[ν(0)] (f : Jₛ → ℂ))
    (Llift : ℝ × ℝ → W(0) →L[ℂ] W(s))
    (hL : ∀ᶠ p in l, ∀ f, (Llift p f : Jₛ → ℂ) =ᵐ[ν(s)]
      {q : Jₛ | (((Q) q).val : ℝ) ∈ Icc p.1⁻¹ p.1}.indicator (f : Jₛ → ℂ))
    (A0 : ℝ × ℝ → nuclearEndomorphisms W(0)) :
    let b (p : ℝ × ℝ) (r : ℝ) : ℂ := b₀ p r
    let Actual (p : ℝ × ℝ) (Cn : nuclearEndomorphisms W(0)) : Prop :=
      ∃ (hρ : IsModulatedCutoff Q p.1 (ε p) (ρ p))
        (χ : PontryaginDual Jₛ) (T : W(0) →L[ℂ] FlatL2) (M : FlatL2 →L[ℂ] FlatL2),
        χ.comp include₁ = 1 ∧ (∀ t, χ (QuotientGroup.mk (τ t)) = 1) ∧
        sLocalFullReflectedGenAE τ 1 χ T ∧
        (∀ r, (M r : ℝ → ℂ) =ᵐ[volume] fun x ↦ b p (Real.exp (-x)) * r x) ∧
        p.1⁻¹ + ε p < p.1 - ε p ∧
        sLocalReflectedPolarLineData (F := F) (S := S) 1 p.2 T ∧
        let R : W(0) →L[ℂ] W(0) := lpCutoffMultiplier ν(0) (ρ p) hρ.measurable hρ.abs_le_one
        let CΦ : W(0) →L[ℂ] W(0) := hardySobolevTestAction μJ Q 0 0 0 le_rfl le_rfl Φ
        Cn.val = (R.comp CΦ).comp (T.adjoint.comp (M.comp T))
    (∀ᶠ p in l, Actual p (A0 p)) →
    let defectTrace (p : ℝ × ℝ) : ℂ :=
      let K : Submodule ℂ W(s) := polar(s, hs, 1, p.2)
      let K0 : Submodule ℂ W(0) := polar(0, le_rfl, 1, p.2)
      letI : CompleteSpace K :=
        Isolated.completeSpace_sLocalInvariantPWSobolev (F := F) (S := S) hs halfPos
          (1 : PontryaginDual J₁) p.2
      letI : CompleteSpace K0 :=
        Isolated.completeSpace_sLocalInvariantPWSobolev (F := F) (S := S) (s := 0) le_rfl
          halfPos (1 : PontryaginDual J₁) p.2
      let E := ((Jinc p).comp K.starProjection - K0.starProjection.comp (Jinc p)).comp (Llift p)
      hilbertTrace ⟨E * (A0 p).val, mul_mem_nuclearEndomorphisms_left E (A0 p)⟩
    Tendsto defectTrace l (𝓝 0) := by
  intro b Actual hAct defectTrace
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
  obtain ⟨R₁, hR₁, hR₁z⟩ := exists_abs_bound_of_hasCompactSupport_prof (huuc 0)
  obtain ⟨R₂, hR₂, hR₂z⟩ := exists_abs_bound_of_hasCompactSupport_prof (huuc 1)
  obtain ⟨R₃, hR₃, hR₃z⟩ := exists_abs_bound_of_hasCompactSupport_prof (hψc 0)
  obtain ⟨R₄, hR₄, hR₄z⟩ := exists_abs_bound_of_hasCompactSupport_prof (hψc 1)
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
  rcases l.eq_or_neBot with rfl | hlne
  · exact tendsto_bot
  obtain ⟨p₀, hp₀⟩ := hJ.exists
  have hJeq : ∀ᶠ p in l, Jinc p = Jinc p₀ := hJ.mono fun p hp ↦ by
    ext1 f
    exact Lp.ext ((hp f).trans (hp₀ f).symm)
  -- Approximants of the half-line exponential.
  obtain ⟨Cρ, hCρ0, happrox⟩ := exists_halflineExponential_reflectedApproximants χ₀ Ur hUr s
  -- The row constants.
  choose Crow hCrow0 hCrow using fun j : Fin 2 ↦
    exists_sq_norm_inclusion_adjoint_polarRow_sub_le hs τ hτ χ₀ Ur hUr Lr hLr (Jinc p₀) hp₀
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
  -- The scales of the filter.
  obtain ⟨hNlim, haLim, haN, hTLim, hTM, hext⟩ := profileScales hl hRad hs Msupp
  have hp1 : ∀ᶠ p in l, (2 : ℝ) ≤ p.1 :=
    (tendsto_fst.mono_left hl).eventually (eventually_ge_atTop (2 : ℝ))
  have hp2 : ∀ᶠ p in l, (1 : ℝ) ≤ p.2 :=
    (tendsto_snd.mono_left hl).eventually (eventually_ge_atTop (1 : ℝ))
  -- The flat masks.
  let σ' : ℝ → Jₛ := fun t ↦ QuotientGroup.mk (τ (expLog t))
  have hσ'c : Continuous σ' := QuotientGroup.continuous_mk.comp
    (τ.continuous.comp (positiveRealLogEquiv.symm.continuous.comp continuous_ofAdd))
  let ρf (p : ℝ × ℝ) (t : ℝ) : ℝ := ρ p (σ' t)
  let mask (p : ℝ × ℝ) (t : ℝ) : ℂ :=
    (Icc (-Real.log p.1) (Real.log p.1)).indicator (fun t ↦ (ρf p t : ℂ)) t
  have hmask : ∀ᶠ p in l, (∀ t, ‖mask p t‖ ≤ 1) ∧
      (∀ t, |t| ≤ Real.log p.1 - 1 → mask p t = 1) := by
    filter_upwards [hAct, hp1] with p hActL hL2
    obtain ⟨hρ, -⟩ := hActL
    refine ⟨fun t ↦ ?_, fun t ht ↦ ?_⟩
    · by_cases ht : t ∈ Icc (-Real.log p.1) (Real.log p.1)
      · simp only [mask, indicator_of_mem ht, Complex.norm_real, Real.norm_eq_abs]
        exact hρ.abs_le_one _
      · simp only [mask, indicator_of_notMem ht, norm_zero, zero_le_one]
    · have hlog : 0 < Real.log p.1 := Real.log_pos (by linarith)
      have htI : t ∈ Icc (-Real.log p.1) (Real.log p.1) :=
        ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
      simp only [mask, indicator_of_mem htI]
      have hone := hρ.eq_one (x := σ' t) ?_
      · change ((ρ p (σ' t) : ℝ) : ℂ) = 1
        rw [hone, Pi.one_apply, Complex.ofReal_one]
      · change (((Q) (σ' t)).val : ℝ) ∈ Icc (p.1⁻¹ + ε p) (p.1 - ε p)
        rw [norm_mk_expLog_prof τ hτ]
        have hL0 : 0 < p.1 := by linarith
        have hεle : ε p ≤ p.1⁻¹ :=
          (hε p).2.trans (inv_anti₀ hL0 (by rw [abs_of_pos hL0]; linarith))
        have hLinv : p.1⁻¹ ≤ 1 / 2 := by
          rw [inv_le_comm₀ hL0 (by norm_num)]
          linarith
        have he : 2 < Real.exp 1 := by
          have := Real.add_one_lt_exp (one_ne_zero (α := ℝ))
          linarith
        have ht1 : t ≤ Real.log p.1 - 1 := le_trans (le_abs_self t) ht
        have ht2 : 1 - Real.log p.1 ≤ t := by linarith [neg_abs_le t]
        constructor
        · have h1 : Real.exp (1 - Real.log p.1) ≤ Real.exp t := Real.exp_le_exp.mpr ht2
          rw [Real.exp_sub, Real.exp_log hL0] at h1
          have h2 : 2 / p.1 ≤ Real.exp 1 / p.1 := div_le_div_of_nonneg_right he.le hL0.le
          have h3 : 2 / p.1 = p.1⁻¹ + p.1⁻¹ := by ring
          linarith
        · have h1 : Real.exp t ≤ Real.exp (Real.log p.1 - 1) := Real.exp_le_exp.mpr ht1
          rw [Real.exp_sub, Real.exp_log hL0] at h1
          have h2 : p.1 / Real.exp 1 ≤ p.1 / 2 :=
            div_le_div_of_nonneg_left hL0.le (by norm_num) he.le
          linarith
  have hmask0 : ∀ᶠ p in l, ∀ t, Real.log p.1 < |t| → mask p t = 0 :=
    Eventually.of_forall fun p t ht ↦ indicator_of_notMem
      (fun (h : t ∈ Icc (-Real.log p.1) (Real.log p.1)) ↦ (not_le.mpr ht) (abs_le.mpr ⟨h.1, h.2⟩)) _
  have hHdecay (j : Fin 2) (K : ℕ) : ∃ C, ∀ t, ‖H j t‖ ≤ C * (1 + |t|) ^ (-(K : ℝ)) :=
    schwartz_norm_le_one_add_abs_rpow_neg (H j) K
  -- The polar-free bands and the complement of the polar line.
  let Kb (p : ℝ × ℝ) : Submodule ℂ W(s) := polar(s, hs, 1, p.2)
  have hKc (p : ℝ × ℝ) : CompleteSpace (Kb p) :=
    Isolated.completeSpace_sLocalInvariantPWSobolev (F := F) (S := S) hs halfPos
      (1 : PontryaginDual J₁) (p.2)
  let Pb (p : ℝ × ℝ) : W(s) →L[ℂ] W(s) :=
    letI := hKc p
    (Kb p).starProjection
  let K0 (p : ℝ × ℝ) : Submodule ℂ W(0) := polar(0, le_rfl, 1, p.2)
  have hK0c (p : ℝ × ℝ) : CompleteSpace (K0 p) :=
    Isolated.completeSpace_sLocalInvariantPWSobolev (F := F) (S := S) (s := 0) le_rfl halfPos
      (1 : PontryaginDual J₁) (p.2)
  let V0 (p : ℝ × ℝ) : Submodule ℂ W(0) := full(0, le_rfl, 1, p.2)
  have hline (p : ℝ × ℝ) : (V0 p ⊓ (K0 p)ᗮ).HasOrthogonalProjection :=
    Isolated.hasOrthogonalProjection_polarComplement (F := F) (S := S) (s := 0) le_rfl halfPos
      (1 : PontryaginDual J₁) (p.2)
  let Q0 (p : ℝ × ℝ) : W(0) →L[ℂ] W(0) :=
    letI := hline p
    1 - (V0 p ⊓ (K0 p)ᗮ).starProjection
  let A' (p : ℝ × ℝ) : nuclearEndomorphisms W(0) :=
    ⟨(A0 p).val * Q0 p, mul_mem_nuclearEndomorphisms_right (Q0 p) (A0 p)⟩
  -- Step 1: the trace identity.
  have hEq : ∀ᶠ p in l, defectTrace p =
      hilbertTrace ⟨((Jinc p).comp (Pb p) - Jinc p).comp (Llift p) * (A' p).val,
        mul_mem_nuclearEndomorphisms_left _ (A' p)⟩ := by
    filter_upwards [hAct, hp2, hJ] with p hActL hB1 hJp
    obtain ⟨hρ, χ, T, M, hχ, hsec, hGen, hM, -, hLine, hOp⟩ := hActL
    have hB : 0 < p.2 := by linarith
    have hbB : ∀ r, p.2 < r → b p r = 0 := fun r hr ↦ by
      change ((b₀ p r : ℝ) : ℂ) = 0
      rw [hbHigh p r hr.le, Complex.ofReal_zero]
    have hTadj := ((hr2 (p.2) hB).2 χ hχ hsec T hGen hLine.1).2
    have hMadj : M.adjoint = M :=
      adjoint_eq_self_of_ae_mul (g := fun x ↦ b p (Real.exp (-x)))
        (fun x ↦ Complex.conj_ofReal _) M hM
    letI := hKc p
    letI := hK0c p
    letI := hline p
    have hPs : ∀ f, Q0 p (Jinc p (Pb p f)) = Jinc p (Pb p f) := by
      intro f
      have hmem : Jinc p (Pb p f) ∈ K0 p :=
        inclusion_mem_sLocalInvariantPWSobolev (F := F) (S := S) hs (1 : PontryaginDual J₁) _
          (Jinc p) hJp
          ((Kb p).starProjection_apply_mem f)
      have h0 : (V0 p ⊓ (K0 p)ᗮ).starProjection (Jinc p (Pb p f)) = 0 :=
        (Submodule.starProjection_apply_eq_zero_iff _).mpr ((Submodule.mem_orthogonal _ _).mpr
          fun l hl ↦ Submodule.inner_left_of_mem_orthogonal hmem hl.2)
      change Jinc p (Pb p f) - (V0 p ⊓ (K0 p)ᗮ).starProjection (Jinc p (Pb p f)) = _
      rw [h0, sub_zero]
    have hV : V0 p = K0 p ⊔ (V0 p ⊓ (K0 p)ᗮ) :=
      (Isolated.sLocalPWSobolev_polarComplement (F := F) (S := S) (s := 0) le_rfl halfPos
        (1 : PontryaginDual J₁) (p.2)).2.1
    have hA : (A0 p).val * ((K0 p).starProjection - Q0 p) = 0 := by
      ext1 f
      have hg := starProjection_sub_complementLine_mem_orthogonal (K0 p) (V0 p) hV f
      have hMT : M (T (((K0 p).starProjection - Q0 p) f)) = 0 := by
        refine ext_inner_left ℂ fun w ↦ ?_
        rw [inner_zero_right, ← ContinuousLinearMap.adjoint_inner_left, hMadj,
          ← ContinuousLinearMap.adjoint_inner_left]
        have hvan : ∀ᵐ x : ℝ ∂volume, x < -Real.log (p.2) →
            (M w : ℝ → ℂ) x = 0 := by
          filter_upwards [hM w] with x hx hlt
          rw [hx]
          have hb0 : b p (Real.exp (-x)) = 0 := by
            refine hbB _ ?_
            have h1 : Real.exp (Real.log (p.2)) < Real.exp (-x) :=
              Real.exp_lt_exp.mpr (by linarith)
            rwa [Real.exp_log hB] at h1
          rw [hb0, zero_mul]
        exact Submodule.inner_right_of_mem_orthogonal (hTadj (M w) hvan).1 hg
      rw [ContinuousLinearMap.zero_apply]
      change (A0 p).val (((K0 p).starProjection - Q0 p) f) = 0
      rw [hOp]
      simp only [ContinuousLinearMap.comp_apply, hMT, map_zero]
    exact hilbertTrace_polarDefect_eq_comp_complement (Jinc p) (Llift p) (Pb p)
      (K0 p).starProjection (Q0 p) (A0 p) hPs hA
  -- Step 2: the bound.
  have key := tendsto_hilbertTrace_projectionDefect_of_columnRowBounds_floor hs
    (fun j ↦ (H j : ℝ → ℂ)) hHdecay hNlim haLim haN hTLim hMsupp hTM hext mask
    (hmask.mono fun _ h ↦ h.1) hmask0 (hmask.mono fun _ h ↦ h.2) Cr Ce hCe Jinc Llift Pb A' ?_
  · exact key.congr' (hEq.mono fun p h ↦ h.symm)
  have := hasTemperateGrowth_intervalSobolevMeasure s
  filter_upwards [hAct, hp1, hp2, hL, hTM, hJ, hJeq] with p hActL hL2 hB1 hLL hTML hJp hJeqp
  obtain ⟨hρ, χ, T, M, hχ, hsec, hGen, hM, -, hLine, hOp⟩ := hActL
  have hL0 : 0 < p.1 := by linarith
  have hB : 0 < p.2 := by linarith
  have hbB : ∀ r, p.2 < r → b p r = 0 := fun r hr ↦ by
    change ((b₀ p r : ℝ) : ℂ) = 0
    rw [hbHigh p r hr.le, Complex.ofReal_zero]
  -- The spatial mask on the line.
  have hρfm : Measurable (ρf p) := hρ.measurable.comp hσ'c.measurable
  have hρfb : ∀ t, |ρf p t| ≤ 1 := fun t ↦ hρ.abs_le_one _
  have hρfT : ∀ t, Real.log p.1 < t → ρf p t = 0 := by
    intro t ht
    by_contra hne
    have hmem : σ' t ∈ tsupport (ρ p) := subset_closure (mem_support.mpr hne)
    have hle : (((Q) (σ' t)).val : ℝ) ≤ p.1 := (hρ.support_subset hmem).2
    rw [norm_mk_expLog_prof τ hτ] at hle
    have hlt := Real.exp_lt_exp.mpr ht
    rw [Real.exp_log hL0] at hlt
    linarith
  have hρρf : ∀ q : Jₛ, ρ p q = ρf p (ℓ q) := by
    obtain ⟨ρ', -, -, -, hρ'⟩ := hρ.exists_eq_comp_logNorm τ hτ
    intro q
    have h1 : ρ p q = ρ' (ℓ q) := congrFun hρ' q
    have h2 : ρf p (ℓ q) = ρ' (ℓ (QuotientGroup.mk (τ (expLog (ℓ q))) : Jₛ)) := congrFun hρ' _
    rw [h1, h2, logNorm_mk_expLog_prof τ hτ]
  obtain ⟨Mρ, hMρ⟩ := exists_l2Multiplier (volume : Measure ℝ) (fun t ↦ (ρf p t : ℂ))
    (Complex.measurable_ofReal.comp hρfm).aestronglyMeasurable 1 (fun t ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact hρfb t)
  let R0 : W(0) →L[ℂ] W(0) :=
    lpCutoffMultiplier ν(0) (ρ p) hρ.measurable hρ.abs_le_one
  have hR0 : ∀ v, (R0 v : Jₛ → ℂ) =ᵐ[ν(0)] fun q ↦ (ρf p (ℓ q) : ℂ) * v q := fun v ↦ by
    filter_upwards [lpCutoffMultiplier_apply ν(0) (ρ p) hρ.measurable hρ.abs_le_one v]
      with q hq
    rw [hq, hρρf]
  have hFacL := hFac p.2 hB χ hχ hsec T hGen hLine.1 (b p) hbB M hM (ρf p)
    (Real.log p.1) hρfm hρfb hρfT R0 hR0 Mρ hMρ
  -- The polar line.
  have hTadj := ((hr2 p.2 hB).2 χ hχ hsec T hGen hLine.1).2
  obtain ⟨u₀', hTu₀, hu₀n, hSpan, hu₀adj⟩ := hLine.2 rfl
  obtain ⟨u₀, hu₀def⟩ : ∃ u₀ : W(0), u₀ = u₀'.val := ⟨u₀'.val, rfl⟩
  rw [← hu₀def] at hTu₀ hu₀n hSpan hu₀adj
  set a : ℝ := -Real.log p.2 with ha_def
  set r := normalizedHalflineExponentialL2 a with hr_def
  have hr0 : ∀ᵐ x : ℝ ∂volume, x < a → r x = 0 :=
    normalizedHalflineExponentialL2_ae_zero_lt a
  have hu₀ : u₀ = Lr (Ur.symm r) := hu₀adj.symm.trans (hTadj r hr0).2.1
  letI := hKc p
  letI := hK0c p
  letI := hline p
  have hQ0 (w : W(0)) : Q0 p w = w - ⟪u₀, w⟫_ℂ • u₀ := by
    have hproj : (V0 p ⊓ (K0 p)ᗮ).starProjection w = ⟪u₀, w⟫_ℂ • u₀ := by
      refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ ?_
      · change _ ∈ (Isolated.sLocalFullPWSobolev (F := F) (S := S) (s := 0) le_rfl halfPos
          (1 : PontryaginDual J₁) p.2 ⊓ (sLocalInvariantPWSobolev (F := F) (S := S) (s := 0)
            le_rfl halfPos (1 : PontryaginDual J₁) p.2)ᗮ)
        rw [hSpan]
        exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
      · intro v hv
        change v ∈ (Isolated.sLocalFullPWSobolev (F := F) (S := S) (s := 0) le_rfl halfPos
          (1 : PontryaginDual J₁) p.2 ⊓ (sLocalInvariantPWSobolev (F := F) (S := S) (s := 0)
            le_rfl halfPos (1 : PontryaginDual J₁) p.2)ᗮ) at hv
        rw [hSpan] at hv
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
        rw [inner_smul_right, inner_sub_left, inner_smul_left, inner_self_eq_norm_sq_to_K, hu₀n,
          inner_conj_symm]
        simp
    change w - (V0 p ⊓ (K0 p)ᗮ).starProjection w = _
    rw [hproj]
  -- The approximant of `e_a`.
  obtain ⟨ρL, hρLc, hρLs, hρLin, hρLn, hρLmi, hρLm⟩ :=
    happrox a ((1 + a ^ 2) ^ (-(s + 2) / 2)) (by positivity)
  let Gρ : FlatW(s) := (M(χ₀) ρL).toLp 2 νR(s)
  have hGρ9 : (Gρ : ℝ → ℂ) =ᵐ[volume] M(χ₀) ρL :=
    ae_volume_of_ae_flatSobolev_prof (SchwartzMap.coeFn_toLp _ 2 νR(s))
  have hGρ : (Gρ : ℝ → ℂ) =ᵐ[volume] (Ur.symm (ρL.toLp 2 (volume : Measure ℝ)) : ℝ → ℂ) := by
    rw [reflected_symm_toLp_schwartz χ₀ Ur hUr ρL]
    exact hGρ9.trans (SchwartzMap.coeFn_toLp _ 2 volume).symm
  -- Polar-free band vectors: profiles in `[a, ∞)` corrected by their `e_a` coefficient.
  have hcomb (f : 𝓢(ℝ, ℂ)) (hfc : HasCompactSupport f) (hfs : tsupport f ⊆ Ici a)
      (Gf : FlatW(s)) (hGf : (Gf : ℝ → ℂ) =ᵐ[volume] M(χ₀) f) :
      Ls (Gf - ⟪r, f.toLp 2 (volume : Measure ℝ)⟫_ℂ • Gρ) ∈ Kb p := by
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
    refine weightedLift_reflected_mem_sLocalInvariantPWSobolev hs τ hτ (1 : PontryaginDual J₁) χ₀
      hsec₀ Qc Lfc Uc
      hLfc hUc hTc hB (hBands p.2 hB).1 Ls hLs (f - c • ρL) (hfc.sub hcρ) hs'
      (integral_exp_mul_eq_zero_of_inner_eq_zero _ hs' hin) _ ?_
    filter_upwards [ae_volume_of_ae_flatSobolev_prof (Lp.coeFn_sub Gf (c • Gρ)),
      ae_volume_of_ae_flatSobolev_prof (Lp.coeFn_smul c Gρ), hGf, hGρ9] with y h1 h2 h3 h4
    rw [h1, Pi.sub_apply, h2, Pi.smul_apply, h3, h4, map_sub, map_smul]
    simp only [SchwartzMap.sub_apply, SchwartzMap.smul_apply]
  -- The operators, columns and rows.
  let X (j : Fin 2) : FlatL2 →L[ℂ] W(0) := Lf.toContinuousLinearMap.comp (Mρ.comp (CH j))
  let Y (j : Fin 2) : W(0) →L[ℂ] FlatL2 := (Cψ j).comp (M.comp (T.comp (Q0 p)))
  let R' : W(s) →L[ℂ] W(s) := 1 - Pb p
  let Zc : FlatL2 →L[ℂ] W(s) := R'.comp ((Llift p).comp (Lf.toContinuousLinearMap.comp Mρ))
  let Zr : W(s) →L[ℂ] FlatL2 := M.comp (T.comp ((Q0 p).comp ((Jinc p).comp R')))
  let τH (j : Fin 2) (u : ℝ) : FlatL2 := (SchwartzMap.compSubConstCLM ℂ u (H j)).toLp 2
  let ψb (j : Fin 2) (u : ℝ) : FlatL2 := (SchwartzMap.compSubConstCLM ℂ u (ψs j)).toLp 2
  have hv (j : Fin 2) (u : ℝ) :
      (Mρ (τH j u) : ℝ → ℂ) =ᵐ[volume] fun t ↦ (ρf p t : ℂ) * H j (t - u) := by
    filter_upwards [hMρ (τH j u), SchwartzMap.coeFn_toLp
      (SchwartzMap.compSubConstCLM ℂ u (H j)) 2 (volume : Measure ℝ)] with t h1 h2
    rw [h1, h2, SchwartzMap.compSubConstCLM_apply]
  -- The row vectors are `R J* T* φ_u = R J* Lf (U* φ_u)`.
  let bb : ℝ → ℂ := fun y ↦ b p (Real.exp (-y))
  have hbbS : ContDiff ℝ (∞ : ℕ∞ω) bb :=
    (Complex.ofRealCLM.contDiff.comp (hbSmooth p)).comp (Real.contDiff_exp.comp contDiff_neg)
  have hbbC : Continuous bb := hbbS.continuous
  have hbbA : ∀ y, y < a → bb y = 0 := by
    intro y hy
    refine hbB _ ?_
    have h1 : Real.exp (Real.log p.2) < Real.exp (-y) := Real.exp_lt_exp.mpr (by linarith)
    rwa [Real.exp_log hB] at h1
  have hφ (j : Fin 2) (u : ℝ) := memLp_row hbbC (ψ j).continuous (hψc j) u 2
  have hMadj : M.adjoint = M :=
    adjoint_eq_self_of_ae_mul (g := fun x ↦ b p (Real.exp (-x)))
      (fun x ↦ Complex.conj_ofReal _) M hM
  have hR'adj : R'.adjoint = R' :=
    ((IsSelfAdjoint.one (R := W(s) →L[ℂ] W(s))).sub
      (isSelfAdjoint_starProjection (Kb p))).adjoint_eq
  have hMψ (j : Fin 2) (u : ℝ) : M (ψb j u) = (hφ j u).toLp _ := by
    apply Lp.ext
    filter_upwards [hM (ψb j u), SchwartzMap.coeFn_toLp
      (SchwartzMap.compSubConstCLM ℂ u (ψs j)) 2 (volume : Measure ℝ),
      (hφ j u).coeFn_toLp] with y h1 h2 h3
    rw [h1, h2, h3, SchwartzMap.compSubConstCLM_apply]
    change bb y * star (ψ j (-(y - u))) = bb y * star (ψ j (u - y))
    rw [neg_sub]
  have hvan (j : Fin 2) (u : ℝ) : ∀ᵐ x : ℝ ∂volume, x < a →
      ((hφ j u).toLp _ : ℝ → ℂ) x = 0 := by
    filter_upwards [(hφ j u).coeFn_toLp] with x hx hlt
    rw [hx, hbbA x hlt, zero_mul]
  have hQ0adj : (Q0 p).adjoint = Q0 p :=
    ((IsSelfAdjoint.one (R := W(0) →L[ℂ] W(0))).sub
      (isSelfAdjoint_starProjection (V0 p ⊓ (K0 p)ᗮ))).adjoint_eq
  have hrowEq (j : Fin 2) (u : ℝ) : Zr.adjoint (ψb j u) =
      R' ((Jinc p).adjoint (Q0 p (Lr (Ur.symm ((hφ j u).toLp _))))) := by
    simp only [Zr, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_apply, hMadj,
      hR'adj, hQ0adj, hMψ, (hTadj _ (hvan j u)).2.1]
  have hFacA : (A' p).val = ∑ j, (X j).comp (Y j) := by
    change (A0 p).val * Q0 p = _
    rw [hOp.trans hFacL]
    ext1 f
    simp only [Fin.sum_univ_two, X, Y, ContinuousLinearMap.mul_apply,
      ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply]
  refine ⟨X, Y, fun j u ↦ Zc (τH j u), fun j u ↦ Zr.adjoint (ψb j u),
    injective_inclusion_prof (Jinc p) hJp, (Kb p).isIdempotentElem_starProjection.eq,
    hFacA, fun j f ↦ adjoint_comp_l2Convolution_ae Zc (H j) (CH j) (hCH j) f,
    fun j f ↦ l2Convolution_comp_apply_ae Zr (ψ j) (ψs j) (fun x ↦ rfl) (Cψ j) (hCψ j) f,
    fun j ↦ ⟨Zc.continuous.comp (continuous_toLp_compSubConstCLM (H j)),
      Zr.adjoint.continuous.comp (continuous_toLp_compSubConstCLM (ψs j))⟩, ?_, ?_, ?_, ?_⟩
  · -- Columns: the masked energy.
    intro j u
    exact sq_norm_complement_annularLift_orderZeroLift_maskedTranslate_le_indicator τ hτ χ₀ Lf
      hLf hL0 (Llift p) hLL (Kb p) (Mρ (τH j u)) (hv j u)
  · -- Columns on the plateau: the leakage and the moment correction.
    intro j u hu₁ _
    let rc : 𝓢(ℝ, ℂ) := SchwartzMap.compSubConstCLM ℂ u (uu j)
    let Gc : FlatW(s) := (M(χ₀) rc).toLp 2 νR(s)
    have hGc9 : (Gc : ℝ → ℂ) =ᵐ[volume] M(χ₀) rc :=
      ae_volume_of_ae_flatSobolev_prof (SchwartzMap.coeFn_toLp _ 2 νR(s))
    have hGc : (Gc : ℝ → ℂ) =ᵐ[volume] fun t ↦ H j (t - u) := by
      refine hGc9.trans ?_
      rw [hHu j]
      exact fourierMultiplier_criticalPhase_compSub_ae_prof χ₀ Ur hUr (uu j) u
    have hrcc : HasCompactSupport rc := by
      have hcomp : (rc : ℝ → ℂ) = uu j ∘ Homeomorph.subRight u := rfl
      rw [hcomp]
      exact (huuc j).comp_homeomorph _
    have hrcs : tsupport rc ⊆ Ici a := by
      refine closure_minimal (fun x hx ↦ ?_) isClosed_Ici
      have hx' : uu j (x - u) ≠ 0 := hx
      have habs : |x - u| ≤ Msupp := by
        by_contra hlt
        exact hx' (huuz j _ (not_le.mp hlt))
      rw [mem_Ici]
      linarith [neg_abs_le (x - u)]
    have hk0 := hcomb rc hrcc hrcs Gc hGc9
    obtain ⟨c, hc_def⟩ : ∃ c : ℂ, c = ⟪r, rc.toLp 2 (volume : Measure ℝ)⟫_ℂ := ⟨_, rfl⟩
    have hk : Ls (Gc - c • Gρ) ∈ Kb p := by rw [hc_def]; exact hk0
    have hle := norm_one_sub_starProjection_apply_le (Kb p) (Llift p (Lf (Mρ (τH j u))))
      (Ls (Gc - c • Gρ)) hk
    have hEout := sq_norm_annularLift_orderZeroLift_maskedTranslate_sub_eq_indicator τ hτ χ₀ Lf
      hLf hL0 (Llift p) hLL Ls hLs (Mρ (τH j u)) (hv j u) Gc hGc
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
      have hsplit : Llift p (Lf (Mρ (τH j u))) - Ls (Gc - c • Gρ) =
          (Llift p (Lf (Mρ (τH j u))) - Ls Gc) + c • Ls Gρ := by
        rw [map_sub, map_smul]
        abel
      have hnorm : ‖Zc (τH j u)‖ ≤ ‖Llift p (Lf (Mρ (τH j u))) - Ls Gc‖ + ‖c‖ * ‖Ls Gρ‖ := by
        refine hle.trans ?_
        rw [hsplit]
        exact (norm_add_le _ _).trans (by rw [norm_smul])
      have hsq : ‖Zc (τH j u)‖ ^ 2 ≤ 2 * ‖Llift p (Lf (Mρ (τH j u))) - Ls Gc‖ ^ 2 +
          2 * (‖c‖ ^ 2 * ‖Ls Gρ‖ ^ 2) := by
        have h0 := norm_nonneg (Zc (τH j u))
        have := pow_le_pow_left₀ h0 hnorm 2
        nlinarith [sq_nonneg (‖Llift p (Lf (Mρ (τH j u))) - Ls Gc‖ - ‖c‖ * ‖Ls Gρ‖)]
      refine hsq.trans ?_
      rw [hEout]
      have hcorr : 2 * (‖c‖ ^ 2 * ‖Ls Gρ‖ ^ 2) ≤
          Ce * Real.exp (-(u - a)) * (1 + a ^ 2) ^ (s / 2) := by
        calc 2 * (‖c‖ ^ 2 * ‖Ls Gρ‖ ^ 2)
            ≤ 2 * (((2 * Msupp * Cu' * Real.exp (Msupp / 2)) ^ 2 * Real.exp (-(u - a))) *
                (2 ^ (s / 2) * (1 + a ^ 2) ^ (s / 2) * Cρ)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul hc2 hGρn (by positivity) (by positivity))
                (by norm_num)
          _ = Ce * Real.exp (-(u - a)) * (1 + a ^ 2) ^ (s / 2) := by ring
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
      ae_volume_of_ae_flatSobolev_prof (SchwartzMap.coeFn_toLp _ 2 νR(s))
    have hφS : (hφ j u).toLp _ = φS.toLp 2 :=
      Lp.ext ((hφ j u).coeFn_toLp.trans (SchwartzMap.coeFn_toLp φS 2 volume).symm)
    have hG : (G : ℝ → ℂ) =ᵐ[volume] (Ur.symm ((hφ j u).toLp _) : ℝ → ℂ) := by
      rw [hφS, reflected_symm_toLp_schwartz χ₀ Ur hUr φS]
      exact hG9.trans (SchwartzMap.coeFn_toLp _ 2 volume).symm
    have hφSs : tsupport φS ⊆ Ici a := by
      refine closure_minimal (fun x hx ↦ ?_) isClosed_Ici
      by_contra hxn
      have hlt : x < a := not_le.mp hxn
      apply hx
      change bb x * _ = 0
      rw [hbbA x hlt, zero_mul]
    have hg : Lr (Ur.symm ((hφ j u).toLp _)) = T.adjoint ((hφ j u).toLp _) :=
      (hTadj _ (hvan j u)).2.1.symm
    have hcoef : ⟪u₀, Lr (Ur.symm ((hφ j u).toLp _))⟫_ℂ = ⟪r, (hφ j u).toLp _⟫_ℂ := by
      rw [hg, ContinuousLinearMap.adjoint_inner_right, hTu₀]
    rw [hQ0, hcoef, hu₀]
    have hk := hcomb φS hcs hφSs G hG9
    rw [← hφS] at hk
    obtain ⟨hbbI, hbbV⟩ := integrable_and_integral_norm_deriv_ofReal_le_one_of_monotone
      (f := fun y ↦ b₀ p (Real.exp (-y)))
      (fun y₁ y₂ h ↦ hbAnti p (Real.exp_le_exp.mpr (neg_le_neg h)))
      (fun y ↦ (hb01 p _).1) (fun y ↦ (hb01 p _).2)
    have hbb1 : ∀ y, ‖bb y‖ ≤ 1 := fun y ↦ by
      change ‖((b₀ p (Real.exp (-y)) : ℝ) : ℂ)‖ ≤ 1
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hb01 p _).1]
      exact (hb01 p _).2
    have hbound := hCrow j a u bb (hbbS.differentiable (by simp)) hbb1 hbbI hbbV (hφ j u) G hG
      (ρL.toLp 2 (volume : Measure ℝ)) Gρ hGρ hρLn hρLmi hρLm
    rw [← hJeqp] at hbound
    have hle := norm_one_sub_starProjection_apply_le (Kb p)
      ((Jinc p).adjoint (Lr (Ur.symm ((hφ j u).toLp _)) -
        ⟪r, (hφ j u).toLp _⟫_ℂ • Lr (Ur.symm r)))
      ((((intervalSobolevDensity 0 0 s u)⁻¹ : ℝ) : ℂ) • Ls (G - ⟪r, (hφ j u).toLp _⟫_ℂ • Gρ))
      ((Kb p).smul_mem _ hk)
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


end ProfileConcrete

end RiemannMasullo
