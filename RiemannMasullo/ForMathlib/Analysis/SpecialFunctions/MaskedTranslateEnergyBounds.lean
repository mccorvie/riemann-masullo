module

public import RiemannMasullo.ForMathlib.Analysis.SpecialFunctions.MaskedTranslateEnergy
import RiemannMasullo.ForMathlib.Analysis.SpecialFunctions.PeetreWeight

/-!
# Masked translate energies with explicit constants

`MaskedTranslateEnergy.lean` proves the energy and region estimates of the projection-defect
bound of Theorem 12.4.1.1 (#7354) for one rapidly decreasing function `H`, with constants that
exist for that `H`, and states the region estimates as limits. Summing the projection defects over
infinitely many angular types needs bounds that are uniform in `H`. This file gives the same
estimates in bounded form, with constants explicit in one polynomial decay constant of `H`:
if `‖H t‖ ≤ D (1 + |t|)^{-K'}` with `K'` large enough in terms of `s`, then

* the crude energy is at most `2^{s/2} π D² B² (1 + u²)^{s/2}`
  (`integral_weight_mul_sq_norm_mul_sq_norm_translate_le_of_decay`);
* the plateau leakage is at most
  `4 · 2^{s/2} π D² (1 + u²)^{s/2} ((1 + (N - 1 - u))^{-K} + (1 + (N - 1 + u))^{-K})`
  (`integral_weight_mul_sq_norm_one_sub_mask_le_of_decay`);
* the exterior energy is at most `2 D² (1 + N²)^{s/2} N (1 + (|u| - N))^{-K}`
  (`integral_weight_mul_sq_norm_mask_le_of_le_abs_of_decay`).

The region estimates are stated for column energies bounded pointwise by such expressions with a
constant `C`, and bound the product of the column and row integrals by `C C_r` times a rate:
`O(1/N)` on the lower, plateau, edge and upper regions of the square-root path
(`setIntegral_mul_setIntegral_le_lowerRegion`, `…_plateauRegion`, `…_edgeRegion`,
`…_upperRegion`), `O(((M + T) / a)²)` on the window above a frequency floor `a`
(`setIntegral_mul_setIntegral_le_floorWindow`), and `O(1/N)` near the lower end of the plateau
(`setIntegral_mul_setIntegral_le_lowerPlateau`). The moment correction of the polar-free band
splits off with an explicit bound (`sqrt_setIntegral_mul_sqrt_setIntegral_le_add_floorCorrection`).
The proofs are those of `MaskedTranslateEnergy.lean` and of the limit lemmas of
`Sec4_CofinalProfileDefectLimit.lean`, with the constants kept.
-/

public section

namespace RiemannMasullo

open MeasureTheory Filter Set
open scoped Topology

section MaskedTranslateEnergyBounds

/-! ### Pointwise bounds -/

/-- `(1 + p²)^{s/2} ≤ (1 + |p|)^s` for `s ≥ 0`. -/
private theorem one_add_sq_rpow_le_one_add_abs_rpow_aux {s : ℝ} (hs : 0 ≤ s) (p : ℝ) :
    (1 + p ^ 2) ^ (s / 2) ≤ (1 + |p|) ^ s := by
  have h1 : 1 + p ^ 2 ≤ (1 + |p|) ^ 2 := by
    nlinarith [abs_nonneg p, sq_abs p]
  calc (1 + p ^ 2) ^ (s / 2) ≤ ((1 + |p|) ^ 2) ^ (s / 2) :=
        Real.rpow_le_rpow (by positivity) h1 (by positivity)
    _ = (1 + |p|) ^ s := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        congr 1
        push_cast
        ring

/-- For `0 ≤ q ≤ p` and `K' ≥ s + K + 2`,
`(1 + p²)^{s/2} (1 + p)^{-K'} ≤ (1 + q)^{-K} (1 + p²)⁻¹`. -/
private theorem one_add_sq_rpow_mul_rpow_neg_le_aux {s K K' p q : ℝ} (hs : 0 ≤ s) (hK : 0 ≤ K)
    (hK' : s + K + 2 ≤ K') (hq : 0 ≤ q) (hqp : q ≤ p) :
    (1 + p ^ 2) ^ (s / 2) * (1 + p) ^ (-K') ≤ (1 + q) ^ (-K) * (1 + p ^ 2)⁻¹ := by
  have hp : 0 ≤ p := hq.trans hqp
  have hp1 : 0 < 1 + p := by linarith
  have h1 : (1 + p ^ 2) ^ (s / 2) ≤ (1 + p) ^ s := by
    simpa [abs_of_nonneg hp] using one_add_sq_rpow_le_one_add_abs_rpow_aux hs p
  have h2 : (1 + p) ^ s * (1 + p) ^ (-K') = (1 + p) ^ (-K) * (1 + p) ^ (s - K' + K) := by
    rw [← Real.rpow_add hp1, ← Real.rpow_add hp1]
    congr 1
    ring
  have h3 : (1 + p) ^ (-K) ≤ (1 + q) ^ (-K) :=
    Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)
  have h4 : (1 + p) ^ (s - K' + K) ≤ (1 + p ^ 2)⁻¹ := by
    calc (1 + p) ^ (s - K' + K) ≤ (1 + p) ^ (-2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ = ((1 + p) ^ 2)⁻¹ := by rw [Real.rpow_neg hp1.le, Real.rpow_two]
      _ ≤ (1 + p ^ 2)⁻¹ := inv_anti₀ (by positivity) (by nlinarith)
  calc (1 + p ^ 2) ^ (s / 2) * (1 + p) ^ (-K')
      ≤ (1 + p) ^ s * (1 + p) ^ (-K') :=
        mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hp1.le _)
    _ = (1 + p) ^ (-K) * (1 + p) ^ (s - K' + K) := h2
    _ ≤ (1 + q) ^ (-K) * (1 + p ^ 2)⁻¹ :=
        mul_le_mul h3 h4 (Real.rpow_nonneg hp1.le _) (Real.rpow_nonneg (by linarith) _)

/-- The weighted kernel bound: if `‖H x‖² ≤ C₀ (1 + |x|)^{-K'}` with `K' ≥ s + K + 2`, then for
`0 ≤ q ≤ |t - u|`,
`w(t) ‖H(t - u)‖² ≤ 2^{s/2} C₀ w(u) (1 + q)^{-K} (1 + (t - u)²)⁻¹`. -/
private theorem weight_mul_sq_norm_translate_le_aux {s : ℝ} (hs : 0 ≤ s) {H : ℝ → ℂ}
    {C₀ K K' : ℝ} (hH : ∀ x, ‖H x‖ ^ 2 ≤ C₀ * (1 + |x|) ^ (-K')) (hC₀ : 0 ≤ C₀) (hK : 0 ≤ K)
    (hK' : s + K + 2 ≤ K') {t u q : ℝ} (hq : 0 ≤ q) (hqp : q ≤ |t - u|) :
    (1 + t ^ 2) ^ (s / 2) * ‖H (t - u)‖ ^ 2 ≤
      2 ^ (s / 2) * C₀ * (1 + u ^ 2) ^ (s / 2) * (1 + q) ^ (-K) * (1 + (t - u) ^ 2)⁻¹ := by
  have hP := rpow_one_add_sq_le_peetre hs t u
  have hk := one_add_sq_rpow_mul_rpow_neg_le_aux hs hK hK' hq hqp
  rw [sq_abs] at hk
  calc (1 + t ^ 2) ^ (s / 2) * ‖H (t - u)‖ ^ 2
      ≤ (2 ^ (s / 2) * (1 + u ^ 2) ^ (s / 2) * (1 + (t - u) ^ 2) ^ (s / 2)) *
          (C₀ * (1 + |t - u|) ^ (-K')) :=
        mul_le_mul hP (hH _) (by positivity) (by positivity)
    _ = 2 ^ (s / 2) * C₀ * (1 + u ^ 2) ^ (s / 2) *
          ((1 + (t - u) ^ 2) ^ (s / 2) * (1 + |t - u|) ^ (-K')) := by ring
    _ ≤ 2 ^ (s / 2) * C₀ * (1 + u ^ 2) ^ (s / 2) *
          ((1 + q) ^ (-K) * (1 + (t - u) ^ 2)⁻¹) :=
        mul_le_mul_of_nonneg_left hk (by positivity)
    _ = _ := by ring

/-- A nonnegative function bounded by `c (1 + (t - u)²)⁻¹` has integral at most `c π`. -/
private theorem integral_le_mul_pi_of_le_aux {f : ℝ → ℝ} {c u : ℝ} (hf0 : ∀ t, 0 ≤ f t)
    (hf : ∀ t, f t ≤ c * (1 + (t - u) ^ 2)⁻¹) : ∫ t, f t ≤ c * Real.pi := by
  have hint : Integrable (fun t : ℝ ↦ c * (1 + (t - u) ^ 2)⁻¹) :=
    (integrable_inv_one_add_sq.comp_sub_right u).const_mul c
  calc ∫ t, f t ≤ ∫ t, c * (1 + (t - u) ^ 2)⁻¹ :=
        integral_mono_of_nonneg (Eventually.of_forall hf0) hint (Eventually.of_forall hf)
    _ = c * Real.pi := by
        rw [integral_const_mul, integral_sub_right_eq_self (fun t : ℝ ↦ (1 + t ^ 2)⁻¹) u,
          integral_univ_inv_one_add_sq]

/-- Polynomial decay of `H` gives the same decay of `‖H‖²`, with the constant squared. -/
private theorem sq_norm_le_of_decay_aux {H : ℝ → ℂ} {D K K' : ℝ} (hK : 0 ≤ K)
    (hH : ∀ t, ‖H t‖ ≤ D * (1 + |t|) ^ (-K')) (hKK : K ≤ K') (t : ℝ) :
    ‖H t‖ ^ 2 ≤ D ^ 2 * (1 + |t|) ^ (-K) := by
  have h1 : 1 ≤ 1 + |t| := by linarith [abs_nonneg t]
  have hA : 0 ≤ (1 + |t|) ^ (-K') := Real.rpow_nonneg (by linarith) _
  have hA1 : (1 + |t|) ^ (-K') ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith)
  have hAK : (1 + |t|) ^ (-K') ≤ (1 + |t|) ^ (-K) :=
    Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
  calc ‖H t‖ ^ 2 ≤ (D * (1 + |t|) ^ (-K')) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hH t) 2
    _ = D ^ 2 * ((1 + |t|) ^ (-K') * (1 + |t|) ^ (-K')) := by ring
    _ ≤ D ^ 2 * (1 * (1 + |t|) ^ (-K)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hA1 hAK hA zero_le_one) (sq_nonneg D)
    _ = D ^ 2 * (1 + |t|) ^ (-K) := by rw [one_mul]

/-! ### The three energy bounds -/

/-- The crude bound with an explicit constant. Let `s ≥ 0`, `K' ≥ s + 2`, and
`‖H t‖ ≤ D (1 + |t|)^{-K'}` for all `t`. For every `g` with `‖g‖ ≤ B` and every `u`,
`∫ (1 + t²)^{s/2} ‖g t‖² ‖H(t - u)‖² dt ≤ 2^{s/2} π D² B² (1 + u²)^{s/2}`. -/
theorem integral_weight_mul_sq_norm_mul_sq_norm_translate_le_of_decay {s : ℝ} (hs : 0 ≤ s)
    {H : ℝ → ℂ} {D K' : ℝ} (hK' : s + 2 ≤ K')
    (hH : ∀ t, ‖H t‖ ≤ D * (1 + |t|) ^ (-K')) {B : ℝ} {g : ℝ → ℂ} (hg : ∀ t, ‖g t‖ ≤ B)
    (u : ℝ) :
    ∫ t, (1 + t ^ 2) ^ (s / 2) * ‖g t‖ ^ 2 * ‖H (t - u)‖ ^ 2 ≤
      2 ^ (s / 2) * Real.pi * D ^ 2 * B ^ 2 * (1 + u ^ 2) ^ (s / 2) := by
  have hH₂ (x : ℝ) : ‖H x‖ ^ 2 ≤ D ^ 2 * (1 + |x|) ^ (-K') :=
    sq_norm_le_of_decay_aux (by linarith) hH le_rfl x
  refine (integral_le_mul_pi_of_le_aux (u := u)
    (c := 2 ^ (s / 2) * D ^ 2 * B ^ 2 * (1 + u ^ 2) ^ (s / 2))
    (fun t ↦ by positivity) fun t ↦ ?_).trans (le_of_eq (by ring))
  have hk := weight_mul_sq_norm_translate_le_aux hs hH₂ (sq_nonneg D) le_rfl
    (by linarith : s + 0 + 2 ≤ K') (t := t) (u := u) le_rfl (abs_nonneg (t - u))
  simp only [add_zero, neg_zero, Real.rpow_zero, mul_one] at hk
  have hg2 : ‖g t‖ ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hg t) 2
  calc (1 + t ^ 2) ^ (s / 2) * ‖g t‖ ^ 2 * ‖H (t - u)‖ ^ 2
      = ‖g t‖ ^ 2 * ((1 + t ^ 2) ^ (s / 2) * ‖H (t - u)‖ ^ 2) := by ring
    _ ≤ B ^ 2 * (2 ^ (s / 2) * D ^ 2 * (1 + u ^ 2) ^ (s / 2) * (1 + (t - u) ^ 2)⁻¹) :=
        mul_le_mul hg2 hk (by positivity) (by positivity)
    _ = _ := by ring

/-- Plateau leakage with an explicit constant. Let `s ≥ 0`, `K ≥ 0`, `K' ≥ s + K + 2`,
and `‖H t‖ ≤ D (1 + |t|)^{-K'}`. For every mask `m` with `‖m‖ ≤ 1` and `m t = 1` for
`|t| ≤ N - 1`, and every `u` with `|u| ≤ N - 1`,
`∫ (1 + t²)^{s/2} ‖1 - m t‖² ‖H(t - u)‖² dt ≤
4 · 2^{s/2} π D² (1 + u²)^{s/2} ((1 + (N - 1 - u))^{-K} + (1 + (N - 1 + u))^{-K})`. -/
theorem integral_weight_mul_sq_norm_one_sub_mask_le_of_decay {s : ℝ} (hs : 0 ≤ s)
    {H : ℝ → ℂ} {D K K' : ℝ} (hK : 0 ≤ K) (hK' : s + K + 2 ≤ K')
    (hH : ∀ t, ‖H t‖ ≤ D * (1 + |t|) ^ (-K')) {N : ℝ} {m : ℝ → ℂ} (hm : ∀ t, ‖m t‖ ≤ 1)
    (hm1 : ∀ t, |t| ≤ N - 1 → m t = 1) {u : ℝ} (hu : |u| ≤ N - 1) :
    ∫ t, (1 + t ^ 2) ^ (s / 2) * ‖1 - m t‖ ^ 2 * ‖H (t - u)‖ ^ 2 ≤
      4 * 2 ^ (s / 2) * Real.pi * D ^ 2 * (1 + u ^ 2) ^ (s / 2) *
        ((1 + (N - 1 - u)) ^ (-K) + (1 + (N - 1 + u)) ^ (-K)) := by
  set C₀ := D ^ 2 with hC₀_def
  have hC₀ : 0 ≤ C₀ := sq_nonneg D
  have hH₂ (x : ℝ) : ‖H x‖ ^ 2 ≤ C₀ * (1 + |x|) ^ (-K') :=
    sq_norm_le_of_decay_aux (by linarith) hH le_rfl x
  have hu' := abs_le.mp hu
  have hA : 0 ≤ (1 + (N - 1 - u)) ^ (-K) := Real.rpow_nonneg (by linarith) _
  have hB : 0 ≤ (1 + (N - 1 + u)) ^ (-K) := Real.rpow_nonneg (by linarith) _
  have key := integral_le_mul_pi_of_le_aux (u := u)
    (f := fun t ↦ (1 + t ^ 2) ^ (s / 2) * ‖1 - m t‖ ^ 2 * ‖H (t - u)‖ ^ 2)
    (c := 4 * 2 ^ (s / 2) * C₀ * (1 + u ^ 2) ^ (s / 2) *
      ((1 + (N - 1 - u)) ^ (-K) + (1 + (N - 1 + u)) ^ (-K)))
    (fun t ↦ by positivity) (fun t ↦ ?_)
  · exact key.trans (le_of_eq (by ring))
  · have h1m : ‖1 - m t‖ ^ 2 ≤ 4 := by
      have h2 : ‖1 - m t‖ ≤ 2 :=
        (norm_sub_le _ _).trans (by rw [norm_one]; linarith [hm t])
      nlinarith [norm_nonneg (1 - m t)]
    have hc : 0 ≤ 2 ^ (s / 2) * C₀ * (1 + u ^ 2) ^ (s / 2) * (1 + (t - u) ^ 2)⁻¹ := by
      positivity
    by_cases ht : |t| ≤ N - 1
    · rw [hm1 t ht, sub_self, norm_zero]
      have h0 : (1 + t ^ 2) ^ (s / 2) * (0 : ℝ) ^ 2 * ‖H (t - u)‖ ^ 2 = 0 := by ring
      rw [h0]
      positivity
    · push Not at ht
      rcases lt_abs.mp ht with ht | ht
      · have hk := weight_mul_sq_norm_translate_le_aux hs hH₂ hC₀ hK hK'
          (t := t) (u := u) (q := N - 1 - u) (by linarith)
          (by rw [abs_of_nonneg (by linarith)]; linarith)
        calc (1 + t ^ 2) ^ (s / 2) * ‖1 - m t‖ ^ 2 * ‖H (t - u)‖ ^ 2
            = ‖1 - m t‖ ^ 2 * ((1 + t ^ 2) ^ (s / 2) * ‖H (t - u)‖ ^ 2) := by ring
          _ ≤ 4 * (2 ^ (s / 2) * C₀ * (1 + u ^ 2) ^ (s / 2) *
                (1 + (N - 1 - u)) ^ (-K) * (1 + (t - u) ^ 2)⁻¹) :=
              mul_le_mul h1m hk (by positivity) (by norm_num)
          _ ≤ _ := by nlinarith
      · have hk := weight_mul_sq_norm_translate_le_aux hs hH₂ hC₀ hK hK'
          (t := t) (u := u) (q := N - 1 + u) (by linarith)
          (by rw [abs_of_nonpos (by linarith)]; linarith)
        calc (1 + t ^ 2) ^ (s / 2) * ‖1 - m t‖ ^ 2 * ‖H (t - u)‖ ^ 2
            = ‖1 - m t‖ ^ 2 * ((1 + t ^ 2) ^ (s / 2) * ‖H (t - u)‖ ^ 2) := by ring
          _ ≤ 4 * (2 ^ (s / 2) * C₀ * (1 + u ^ 2) ^ (s / 2) *
                (1 + (N - 1 + u)) ^ (-K) * (1 + (t - u) ^ 2)⁻¹) :=
              mul_le_mul h1m hk (by positivity) (by norm_num)
          _ ≤ _ := by nlinarith

/-- The exterior bound with an explicit constant. Let `s ≥ 0`, `0 ≤ K ≤ K'`, and
`‖H t‖ ≤ D (1 + |t|)^{-K'}`. For every `N ≥ 0`, every mask `m` with `‖m‖ ≤ 1` and `m t = 0` for
`|t| > N`, and every `u` with `|u| ≥ N`,
`∫ (1 + t²)^{s/2} ‖m t‖² ‖H(t - u)‖² dt ≤ 2 D² (1 + N²)^{s/2} N (1 + (|u| - N))^{-K}`. -/
theorem integral_weight_mul_sq_norm_mask_le_of_le_abs_of_decay {s : ℝ} (hs : 0 ≤ s)
    {H : ℝ → ℂ} {D K K' : ℝ} (hK : 0 ≤ K) (hKK : K ≤ K')
    (hH : ∀ t, ‖H t‖ ≤ D * (1 + |t|) ^ (-K')) {N : ℝ} (hN : 0 ≤ N) {m : ℝ → ℂ}
    (hm : ∀ t, ‖m t‖ ≤ 1) (hm0 : ∀ t, N < |t| → m t = 0) {u : ℝ} (hu : N ≤ |u|) :
    ∫ t, (1 + t ^ 2) ^ (s / 2) * ‖m t‖ ^ 2 * ‖H (t - u)‖ ^ 2 ≤
      2 * D ^ 2 * (1 + N ^ 2) ^ (s / 2) * N * (1 + (|u| - N)) ^ (-K) := by
  set C₀ := D ^ 2 with hC₀_def
  have hC₀ : 0 ≤ C₀ := sq_nonneg D
  have hH₂ (x : ℝ) : ‖H x‖ ^ 2 ≤ C₀ * (1 + |x|) ^ (-K) := sq_norm_le_of_decay_aux hK hH hKK x
  have hD' : 0 ≤ (1 + (|u| - N)) ^ (-K) := Real.rpow_nonneg (by linarith) _
  set c := (1 + N ^ 2) ^ (s / 2) * C₀ * (1 + (|u| - N)) ^ (-K) with hc_def
  have hc : 0 ≤ c := by positivity
  have hint : Integrable ((Icc (-N) N).indicator fun _ : ℝ ↦ c) :=
    (integrableOn_const measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc
  calc ∫ t, (1 + t ^ 2) ^ (s / 2) * ‖m t‖ ^ 2 * ‖H (t - u)‖ ^ 2
      ≤ ∫ t, (Icc (-N) N).indicator (fun _ ↦ c) t :=
        integral_mono_of_nonneg (Eventually.of_forall fun t ↦ by positivity) hint
          (Eventually.of_forall fun t ↦ ?_)
    _ = 2 * N * c := by
        rw [integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc_of_le (by linarith),
          smul_eq_mul]
        ring
    _ = _ := by rw [hc_def]; ring
  by_cases ht : t ∈ Icc (-N) N
  · rw [indicator_of_mem ht]
    have ht' : |t| ≤ N := abs_le.mpr ht
    have htN : t ^ 2 ≤ N ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg t) ht' 2
    have hw : (1 + t ^ 2) ^ (s / 2) ≤ (1 + N ^ 2) ^ (s / 2) :=
      Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
    have hm2 : ‖m t‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (hm t)
    have hdist : |u| - N ≤ |t - u| := by
      have h := abs_sub_abs_le_abs_sub u t
      rw [abs_sub_comm] at h
      linarith
    have hH' : ‖H (t - u)‖ ^ 2 ≤ C₀ * (1 + (|u| - N)) ^ (-K) :=
      (hH₂ _).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)) hC₀)
    calc (1 + t ^ 2) ^ (s / 2) * ‖m t‖ ^ 2 * ‖H (t - u)‖ ^ 2
        ≤ (1 + N ^ 2) ^ (s / 2) * 1 * (C₀ * (1 + (|u| - N)) ^ (-K)) :=
          mul_le_mul (mul_le_mul hw hm2 (by positivity) (by positivity)) hH' (by positivity)
            (by positivity)
      _ = c := by rw [hc_def]; ring
  · rw [indicator_of_notMem ht]
    have htN : N < |t| := by
      by_contra h
      push Not at h
      exact ht (abs_le.mp h)
    dsimp only
    rw [hm0 t htN, norm_zero]
    simp

/-! ### Region estimates -/

/-- The scalar estimate of the edge region `R3 = [N - √N, N + √N]`: for `N ≥ 4`, columns bounded
by `C₁ (1 + u²)^{s/2}` and rows bounded by `C_r (1 + u²)^{-(s+2)/2}` on `S ⊆ R3`,
`(∫_S col) (∫_S row) ≤ 16 · 16^{s/2} C₁ C_r / N`. -/
theorem setIntegral_mul_setIntegral_le_edgeRegion {s : ℝ} (hs : 0 ≤ s) {C₁ Cr N : ℝ} (hC₁ : 0 ≤ C₁)
    (hCr : 0 ≤ Cr) (hN : 4 ≤ N) {S : Set ℝ} (hSm : MeasurableSet S)
    (hS : S ⊆ Icc (N - √N) (N + √N)) {col row : ℝ → ℝ}
    (hcol : ∀ u ∈ S, 0 ≤ col u ∧ col u ≤ C₁ * (1 + u ^ 2) ^ (s / 2))
    (hrow : ∀ u ∈ S, 0 ≤ row u ∧ row u ≤ Cr * (1 + u ^ 2) ^ (-(s + 2) / 2)) :
    (∫ u in S, col u) * (∫ u in S, row u) ≤ 16 * 16 ^ (s / 2) * C₁ * Cr / N := by
  have hN0 : 0 < N := by linarith
  have hsq : √N * √N = N := Real.mul_self_sqrt hN0.le
  have hs0 : 0 ≤ √N := Real.sqrt_nonneg N
  have hs2 : 2 ≤ √N := by nlinarith
  have hlo : N / 2 ≤ N - √N := by nlinarith
  have hhi : N + √N ≤ 2 * N := by nlinarith
  have hBc0 : 0 ≤ C₁ * (1 + 4 * N ^ 2) ^ (s / 2) := by positivity
  have hBr0 : 0 ≤ Cr * (1 + N ^ 2 / 4) ^ (-(s + 2) / 2) := by positivity
  have hX : ∫ u in S, col u ≤ 2 * √N * (C₁ * (1 + 4 * N ^ 2) ^ (s / 2)) := by
    refine (setIntegral_le_setIntegral_of_subset_of_le hSm measurableSet_Icc hS
      (integrableOn_const measure_Icc_lt_top.ne) (fun u hu ↦ (hcol u hu).1) (fun u hu ↦ ?_)
      (fun _ _ ↦ hBc0)).trans
        (setIntegral_Icc_const_le_mul_of_sub_le hBc0 (by linarith) (by positivity))
    obtain ⟨h1, h2⟩ := hS hu
    have hu2 : u ^ 2 ≤ 4 * N ^ 2 := by nlinarith
    exact (hcol u hu).2.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)) hC₁)
  have hY : ∫ u in S, row u ≤ 2 * √N * (Cr * (1 + N ^ 2 / 4) ^ (-(s + 2) / 2)) := by
    refine (setIntegral_le_setIntegral_of_subset_of_le hSm measurableSet_Icc hS
      (integrableOn_const measure_Icc_lt_top.ne) (fun u hu ↦ (hrow u hu).1) (fun u hu ↦ ?_)
      (fun _ _ ↦ hBr0)).trans
        (setIntegral_Icc_const_le_mul_of_sub_le hBr0 (by linarith) (by positivity))
    obtain ⟨h1, h2⟩ := hS hu
    have hu2 : N ^ 2 / 4 ≤ u ^ 2 := by nlinarith
    exact (hrow u hu).2.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)) hCr)
  have hY0 : 0 ≤ ∫ u in S, row u := setIntegral_nonneg hSm fun u hu ↦ (hrow u hu).1
  have hinv : (1 + N ^ 2 / 4)⁻¹ ≤ 4 / N ^ 2 := by
    calc (1 + N ^ 2 / 4)⁻¹ ≤ (N ^ 2 / 4)⁻¹ := inv_anti₀ (by positivity) (by linarith)
      _ = 4 / N ^ 2 := inv_div _ _
  calc (∫ u in S, col u) * (∫ u in S, row u)
      ≤ (2 * √N * (C₁ * (1 + 4 * N ^ 2) ^ (s / 2))) *
          (2 * √N * (Cr * (1 + N ^ 2 / 4) ^ (-(s + 2) / 2))) :=
        mul_le_mul hX hY hY0 (by positivity)
    _ = 4 * (√N * √N) * C₁ * Cr *
          ((1 + 4 * N ^ 2) ^ (s / 2) * (1 + N ^ 2 / 4) ^ (-(s + 2) / 2)) := by ring
    _ ≤ 4 * (√N * √N) * C₁ * Cr * (16 ^ (s / 2) * (1 + N ^ 2 / 4)⁻¹) :=
        mul_le_mul_of_nonneg_left
          (rpow_mul_rpow_neg_le_rpow_mul_inv hs (by positivity) (by positivity) (by norm_num)
            (by linarith))
          (by positivity)
    _ ≤ 4 * (√N * √N) * C₁ * Cr * (16 ^ (s / 2) * (4 / N ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinv (by positivity))
          (by positivity)
    _ = 16 * 16 ^ (s / 2) * C₁ * Cr / N := by
        rw [hsq]
        field_simp
        ring

/-- The scalar estimate of the upper region `R4 = [N + √N, ∞)`: for `N ≥ 1`, columns bounded by
the exterior bound `C₃ (1 + N²)^{s/2} N (1 + (|u| - N))^{-6}` and rows bounded by
`C_r (1 + u²)^{-(s+2)/2}` on `S ⊆ R4`, `(∫_S col) (∫_S row) ≤ π² C₃ C_r / N`. -/
theorem setIntegral_mul_setIntegral_le_upperRegion {s : ℝ} (hs : 0 ≤ s) {C₃ Cr N : ℝ} (hC₃ : 0 ≤ C₃)
    (hCr : 0 ≤ Cr) (hN : 1 ≤ N) {S : Set ℝ} (hSm : MeasurableSet S) (hS : S ⊆ Ici (N + √N))
    {col row : ℝ → ℝ}
    (hcol : ∀ u ∈ S, 0 ≤ col u ∧
      col u ≤ C₃ * (1 + N ^ 2) ^ (s / 2) * N * (1 + (|u| - N)) ^ (-((6 : ℕ) : ℝ)))
    (hrow : ∀ u ∈ S, 0 ≤ row u ∧ row u ≤ Cr * (1 + u ^ 2) ^ (-(s + 2) / 2)) :
    (∫ u in S, col u) * (∫ u in S, row u) ≤ Real.pi ^ 2 * C₃ * Cr / N := by
  have hN0 : 0 < N := by linarith
  have hs0 : 0 ≤ √N := Real.sqrt_nonneg N
  have hsq : √N ^ 2 = N := Real.sq_sqrt hN0.le
  have hwN : 0 < (1 + N ^ 2) ^ (s / 2) := by positivity
  have h4 : (1 + √N) ^ (-(4 : ℝ)) ≤ (N ^ 2)⁻¹ := by
    rw [Real.rpow_neg (by positivity), Real.rpow_ofNat]
    refine inv_anti₀ (by positivity) ?_
    calc N ^ 2 = (√N ^ 2) ^ 2 := by rw [hsq]
      _ = √N ^ 4 := by ring
      _ ≤ (1 + √N) ^ 4 := pow_le_pow_left₀ hs0 (by linarith) 4
  have hc₁ : 0 ≤ C₃ * (1 + N ^ 2) ^ (s / 2) * N * (N ^ 2)⁻¹ := by positivity
  have hc₂ : 0 ≤ Cr * ((1 + N ^ 2) ^ (s / 2))⁻¹ := by positivity
  have hX : ∫ u in S, col u ≤ C₃ * (1 + N ^ 2) ^ (s / 2) * N * (N ^ 2)⁻¹ * Real.pi := by
    have hg : Integrable fun u : ℝ ↦
        C₃ * (1 + N ^ 2) ^ (s / 2) * N * (N ^ 2)⁻¹ * (1 + (u - N) ^ 2)⁻¹ :=
      (integrable_inv_one_add_sq.comp_sub_right N).const_mul _
    calc ∫ u in S, col u
        ≤ ∫ u, C₃ * (1 + N ^ 2) ^ (s / 2) * N * (N ^ 2)⁻¹ * (1 + (u - N) ^ 2)⁻¹ :=
          setIntegral_le_integral_of_le_of_nonneg hSm hg (fun u hu ↦ (hcol u hu).1)
            (fun u hu ↦ ?_) (fun u ↦ by positivity)
      _ = _ := by
          rw [integral_const_mul, integral_sub_right_eq_self (fun u : ℝ ↦ (1 + u ^ 2)⁻¹) N,
            integral_univ_inv_one_add_sq]
    have hu' : N + √N ≤ u := hS hu
    have hcu := (hcol u hu).2
    rw [abs_of_nonneg (by linarith : 0 ≤ u)] at hcu
    have hk := one_add_sq_rpow_mul_rpow_neg_le_aux (s := 0) (K := 4) (K' := 6) le_rfl (by norm_num)
      (by norm_num) hs0 (show √N ≤ u - N by linarith)
    simp only [zero_div, Real.rpow_zero, one_mul] at hk
    calc col u ≤ C₃ * (1 + N ^ 2) ^ (s / 2) * N * (1 + (u - N)) ^ (-((6 : ℕ) : ℝ)) := hcu
      _ = C₃ * (1 + N ^ 2) ^ (s / 2) * N * (1 + (u - N)) ^ (-(6 : ℝ)) := by norm_num
      _ ≤ C₃ * (1 + N ^ 2) ^ (s / 2) * N * ((1 + √N) ^ (-(4 : ℝ)) * (1 + (u - N) ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left hk (by positivity)
      _ ≤ C₃ * (1 + N ^ 2) ^ (s / 2) * N * ((N ^ 2)⁻¹ * (1 + (u - N) ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4 (by positivity))
            (by positivity)
      _ = _ := by ring
  have hY : ∫ u in S, row u ≤ Cr * ((1 + N ^ 2) ^ (s / 2))⁻¹ * Real.pi := by
    have hg : Integrable fun u : ℝ ↦ Cr * ((1 + N ^ 2) ^ (s / 2))⁻¹ * (1 + u ^ 2)⁻¹ :=
      integrable_inv_one_add_sq.const_mul _
    calc ∫ u in S, row u ≤ ∫ u, Cr * ((1 + N ^ 2) ^ (s / 2))⁻¹ * (1 + u ^ 2)⁻¹ :=
          setIntegral_le_integral_of_le_of_nonneg hSm hg (fun u hu ↦ (hrow u hu).1)
            (fun u hu ↦ ?_) (fun u ↦ by positivity)
      _ = _ := by rw [integral_const_mul, integral_univ_inv_one_add_sq]
    have hu' : N + √N ≤ u := hS hu
    have hu2 : N ^ 2 ≤ u ^ 2 := by nlinarith
    have hsplit : (1 + u ^ 2) ^ (-(s + 2) / 2) = ((1 + u ^ 2) ^ (s / 2))⁻¹ * (1 + u ^ 2)⁻¹ := by
      rw [show -(s + 2) / 2 = -(s / 2) + -1 by ring, Real.rpow_add (by positivity),
        Real.rpow_neg (by positivity), Real.rpow_neg_one]
    have hmono : ((1 + u ^ 2) ^ (s / 2))⁻¹ ≤ ((1 + N ^ 2) ^ (s / 2))⁻¹ :=
      inv_anti₀ hwN (Real.rpow_le_rpow (by positivity) (by linarith) (by positivity))
    calc row u ≤ Cr * (1 + u ^ 2) ^ (-(s + 2) / 2) := (hrow u hu).2
      _ = Cr * (((1 + u ^ 2) ^ (s / 2))⁻¹ * (1 + u ^ 2)⁻¹) := by rw [hsplit]
      _ ≤ Cr * (((1 + N ^ 2) ^ (s / 2))⁻¹ * (1 + u ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmono (by positivity)) hCr
      _ = _ := by ring
  have hY0 : 0 ≤ ∫ u in S, row u := setIntegral_nonneg hSm fun u hu ↦ (hrow u hu).1
  calc (∫ u in S, col u) * (∫ u in S, row u)
      ≤ (C₃ * (1 + N ^ 2) ^ (s / 2) * N * (N ^ 2)⁻¹ * Real.pi) *
          (Cr * ((1 + N ^ 2) ^ (s / 2))⁻¹ * Real.pi) :=
        mul_le_mul hX hY hY0 (by positivity)
    _ = Real.pi ^ 2 * C₃ * Cr / N := by
        field_simp

/-- The geometry of the plateau region: for `N ≥ 16 + 4 |M|` and
`u ∈ [-N/2 + M + 1, N - √N]`, `|u| ≤ N - 1` and both distances `1 + (N - 1 ∓ u)` to the ends of
the plateau are at least `√N`. -/
private theorem plateauRegion_bounds_aux {M N u : ℝ} (hN : 16 + 4 * |M| ≤ N)
    (hu : u ∈ Icc (-(N / 2) + M + 1) (N - √N)) :
    |u| ≤ N - 1 ∧ √N ≤ 1 + (N - 1 - u) ∧ √N ≤ 1 + (N - 1 + u) := by
  have hN0 : 0 ≤ N := by linarith [abs_nonneg M]
  have hsq : √N * √N = N := Real.mul_self_sqrt hN0
  have hs0 : 0 ≤ √N := Real.sqrt_nonneg N
  have hs4 : 4 ≤ √N := by nlinarith [abs_nonneg M]
  have hsN : √N ≤ N / 4 := by nlinarith
  have hM1 := le_abs_self M
  have hM2 := neg_abs_le M
  obtain ⟨h1, h2⟩ := hu
  exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- The scalar estimate of the plateau region `R2 = [-N/2 + M + 1, N - √N]`: for
`N ≥ 16 + 4 |M|`, columns bounded by the plateau leakage with `K = 2 (2 k₀ + 3)`, `k₀ ≥ s/2`, and
rows bounded by `C_r` on `S ⊆ R2`, `(∫_S col) (∫_S row) ≤ 8 · 2^{k₀} C₂ C_r / N`. -/
theorem setIntegral_mul_setIntegral_le_plateauRegion {s : ℝ} (hs : 0 ≤ s) {C₂ Cr M N : ℝ} {k₀ : ℕ}
    (hk₀ : s / 2 ≤ k₀) (hC₂ : 0 ≤ C₂) (hCr : 0 ≤ Cr) (hN : 16 + 4 * |M| ≤ N) {S : Set ℝ}
    (hSm : MeasurableSet S) (hS : S ⊆ Icc (-(N / 2) + M + 1) (N - √N)) {col row : ℝ → ℝ}
    (hcol : ∀ u ∈ S, 0 ≤ col u ∧ col u ≤ C₂ * (1 + u ^ 2) ^ (s / 2) *
      ((1 + (N - 1 - u)) ^ (-((2 * (2 * k₀ + 3) : ℕ) : ℝ)) +
        (1 + (N - 1 + u)) ^ (-((2 * (2 * k₀ + 3) : ℕ) : ℝ))))
    (hrow : ∀ u ∈ S, 0 ≤ row u ∧ row u ≤ Cr) :
    (∫ u in S, col u) * (∫ u in S, row u) ≤ 8 * 2 ^ k₀ * C₂ * Cr / N := by
  have hN1 : 1 ≤ N := by linarith [abs_nonneg M]
  have hN0 : 0 < N := by linarith
  have hs0 : 0 < √N := Real.sqrt_pos.mpr hN0
  have hsq : √N ^ 2 = N := Real.sq_sqrt hN0.le
  have hM1 := le_abs_self M
  have hM2 := neg_abs_le M
  -- Decay at distance `√N` from the plateau ends.
  have hpow : ∀ x : ℝ, √N ≤ x →
      x ^ (-((2 * (2 * k₀ + 3) : ℕ) : ℝ)) ≤ (N ^ (2 * k₀ + 3))⁻¹ := by
    intro x hx
    calc x ^ (-((2 * (2 * k₀ + 3) : ℕ) : ℝ))
        ≤ √N ^ (-((2 * (2 * k₀ + 3) : ℕ) : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos hs0 hx (by simp only [Left.neg_nonpos_iff, Nat.cast_nonneg])
      _ = (N ^ (2 * k₀ + 3))⁻¹ := by
          rw [Real.rpow_neg hs0.le, Real.rpow_natCast, pow_mul, hsq]
  -- The weight on the plateau.
  have hw : ∀ u : ℝ, |u| ≤ N - 1 → (1 + u ^ 2) ^ (s / 2) ≤ 2 ^ k₀ * (N ^ 2) ^ k₀ := by
    intro u hu
    have hu2 : u ^ 2 ≤ N ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg u) (by linarith) 2
    calc (1 + u ^ 2) ^ (s / 2) ≤ (1 + N ^ 2) ^ (s / 2) :=
          Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
      _ ≤ (1 + N ^ 2) ^ (k₀ : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by nlinarith) hk₀
      _ = (1 + N ^ 2) ^ k₀ := Real.rpow_natCast _ _
      _ ≤ (2 * N ^ 2) ^ k₀ := pow_le_pow_left₀ (by positivity) (by nlinarith) k₀
      _ = 2 ^ k₀ * (N ^ 2) ^ k₀ := mul_pow _ _ _
  have hBc0 : 0 ≤ C₂ * (2 ^ k₀ * (N ^ 2) ^ k₀) * (2 * (N ^ (2 * k₀ + 3))⁻¹) := by positivity
  have hlen : N - √N - (-(N / 2) + M + 1) ≤ 2 * N := by
    have : 0 ≤ √N := hs0.le
    linarith
  have hX : ∫ u in S, col u ≤
      2 * N * (C₂ * (2 ^ k₀ * (N ^ 2) ^ k₀) * (2 * (N ^ (2 * k₀ + 3))⁻¹)) := by
    refine (setIntegral_le_setIntegral_of_subset_of_le hSm measurableSet_Icc hS
      (integrableOn_const measure_Icc_lt_top.ne) (fun u hu ↦ (hcol u hu).1) (fun u hu ↦ ?_)
      (fun _ _ ↦ hBc0)).trans (setIntegral_Icc_const_le_mul_of_sub_le hBc0 hlen (by positivity))
    obtain ⟨hu1, hd1, hd2⟩ := plateauRegion_bounds_aux hN (hS hu)
    have hA := hpow _ hd1
    have hB := hpow _ hd2
    have hA0 : 0 ≤ (1 + (N - 1 - u)) ^ (-((2 * (2 * k₀ + 3) : ℕ) : ℝ)) :=
      Real.rpow_nonneg (hs0.le.trans hd1) _
    have hB0 : 0 ≤ (1 + (N - 1 + u)) ^ (-((2 * (2 * k₀ + 3) : ℕ) : ℝ)) :=
      Real.rpow_nonneg (hs0.le.trans hd2) _
    refine (hcol u hu).2.trans (mul_le_mul (mul_le_mul_of_nonneg_left (hw u hu1) hC₂)
      (by linarith) (by positivity) (by positivity))
  have hY : ∫ u in S, row u ≤ 2 * N * Cr :=
    (setIntegral_le_setIntegral_of_subset_of_le hSm measurableSet_Icc hS
      (integrableOn_const measure_Icc_lt_top.ne) (fun u hu ↦ (hrow u hu).1)
      (fun u hu ↦ (hrow u hu).2) (fun _ _ ↦ hCr)).trans
      (setIntegral_Icc_const_le_mul_of_sub_le hCr hlen (by positivity))
  have hY0 : 0 ≤ ∫ u in S, row u := setIntegral_nonneg hSm fun u hu ↦ (hrow u hu).1
  calc (∫ u in S, col u) * (∫ u in S, row u)
      ≤ (2 * N * (C₂ * (2 ^ k₀ * (N ^ 2) ^ k₀) * (2 * (N ^ (2 * k₀ + 3))⁻¹))) *
          (2 * N * Cr) :=
        mul_le_mul hX hY hY0 (by positivity)
    _ = 8 * 2 ^ k₀ * C₂ * Cr / N := by
        rw [show N ^ (2 * k₀ + 3) = (N ^ 2) ^ k₀ * N ^ 3 by ring]
        field_simp
        ring

/-- The scalar estimate of the lower region `R1 = (-∞, -N/2 + M + 1]`: for `M ≥ 0`,
`N ≥ 4 M + 4`, `∫_S col ≤ A N (1 + N²)^{s/2}`, and rows bounded by `C_r (1 + u²)^{-(s+2)/2}`
on `S ⊆ R1` and vanishing below `-N/2 - M`,
`(∫_S col) (∫_S row) ≤ 16 · 16^{s/2} (2 M + 1) A C_r / N`. -/
theorem setIntegral_mul_setIntegral_le_lowerRegion {s : ℝ} (hs : 0 ≤ s) {A Cr M N : ℝ} (hA : 0 ≤ A)
    (hCr : 0 ≤ Cr) (hM : 0 ≤ M) (hN : 4 * M + 4 ≤ N) {S : Set ℝ} (hSm : MeasurableSet S)
    (hS : S ⊆ Iic (-(N / 2) + M + 1)) {col row : ℝ → ℝ}
    (hX : ∫ u in S, col u ≤ A * N * (1 + N ^ 2) ^ (s / 2))
    (hrow : ∀ u ∈ S, 0 ≤ row u ∧ row u ≤ Cr * (1 + u ^ 2) ^ (-(s + 2) / 2))
    (hrow0 : ∀ u ∈ S, u < -(N / 2) - M → row u = 0) :
    (∫ u in S, col u) * (∫ u in S, row u) ≤ 16 * 16 ^ (s / 2) * (2 * M + 1) * A * Cr / N := by
  have hN0 : 0 < N := by linarith
  have hc : 0 ≤ Cr * (1 + N ^ 2 / 16) ^ (-(s + 2) / 2) := by positivity
  have hY : ∫ u in S, row u ≤ (2 * M + 1) * (Cr * (1 + N ^ 2 / 16) ^ (-(s + 2) / 2)) := by
    have hg : Integrable ((Icc (-(N / 2) - M) (-(N / 2) + M + 1)).indicator
        fun _ : ℝ ↦ Cr * (1 + N ^ 2 / 16) ^ (-(s + 2) / 2)) :=
      (integrableOn_const measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc
    calc ∫ u in S, row u ≤ ∫ u, (Icc (-(N / 2) - M) (-(N / 2) + M + 1)).indicator
          (fun _ ↦ Cr * (1 + N ^ 2 / 16) ^ (-(s + 2) / 2)) u :=
          setIntegral_le_integral_of_le_of_nonneg hSm hg (fun u hu ↦ (hrow u hu).1)
            (fun u hu ↦ ?_) (fun u ↦ indicator_nonneg (fun _ _ ↦ hc) u)
      _ = _ := by
          rw [integral_indicator_const _ measurableSet_Icc,
            Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]
          ring
    by_cases hlow : u < -(N / 2) - M
    · rw [hrow0 u hu hlow]
      exact indicator_nonneg (fun _ _ ↦ hc) u
    · push Not at hlow
      have hup : u ≤ -(N / 2) + M + 1 := hS hu
      rw [indicator_of_mem (show u ∈ Icc (-(N / 2) - M) (-(N / 2) + M + 1) from ⟨hlow, hup⟩)]
      have hu2 : N ^ 2 / 16 ≤ u ^ 2 := by nlinarith
      exact (hrow u hu).2.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)) hCr)
  have hY0 : 0 ≤ ∫ u in S, row u := setIntegral_nonneg hSm fun u hu ↦ (hrow u hu).1
  have hinv : (1 + N ^ 2 / 16)⁻¹ ≤ 16 / N ^ 2 := by
    calc (1 + N ^ 2 / 16)⁻¹ ≤ (N ^ 2 / 16)⁻¹ := inv_anti₀ (by positivity) (by linarith)
      _ = 16 / N ^ 2 := inv_div _ _
  calc (∫ u in S, col u) * (∫ u in S, row u)
      ≤ (A * N * (1 + N ^ 2) ^ (s / 2)) *
          ((2 * M + 1) * (Cr * (1 + N ^ 2 / 16) ^ (-(s + 2) / 2))) :=
        mul_le_mul hX hY hY0 (by positivity)
    _ = A * N * (2 * M + 1) * Cr *
          ((1 + N ^ 2) ^ (s / 2) * (1 + N ^ 2 / 16) ^ (-(s + 2) / 2)) := by ring
    _ ≤ A * N * (2 * M + 1) * Cr * (16 ^ (s / 2) * (1 + N ^ 2 / 16)⁻¹) :=
        mul_le_mul_of_nonneg_left
          (rpow_mul_rpow_neg_le_rpow_mul_inv hs (by positivity) (by positivity) (by norm_num)
            (by linarith))
          (by positivity)
    _ ≤ A * N * (2 * M + 1) * Cr * (16 ^ (s / 2) * (16 / N ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinv (by positivity))
          (by positivity)
    _ = 16 * 16 ^ (s / 2) * (2 * M + 1) * A * Cr / N := by
        field_simp


/-- `√(x + y) ≤ √x + √y`. -/
private theorem sqrt_add_le_sqrt_add_sqrt_aux {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    √(x + y) ≤ √x + √y := by
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith [Real.sq_sqrt hx, Real.sq_sqrt hy, Real.sqrt_nonneg x, Real.sqrt_nonneg y]

/-- `(1 + x)^{-2} ≤ (1 + x²)⁻¹` for `x ≥ 0`. -/
private theorem one_add_rpow_neg_two_le_aux {x : ℝ} (hx : 0 ≤ x) :
    (1 + x) ^ (-(2 : ℝ)) ≤ (1 + x ^ 2)⁻¹ := by
  rw [Real.rpow_neg (by linarith), Real.rpow_two]
  exact inv_anti₀ (by positivity) (by nlinarith)

/-- The scalar estimate of the window `[a - M, a + T]` above a frequency floor `a`: for
`M, T ≥ 0`, `a ≤ -(M + 1)` and `2 T < -a`, columns bounded by `C₁ (1 + u²)^{s/2}` and rows bounded
by `C_r (1 + u²)^{-(s+2)/2}` on `S ⊆ [a - M, a + T]`,
`(∫_S col) (∫_S row) ≤ 4 · 16^{s/2} C₁ C_r ((M + T) / a)²`. This is the estimate inside
`tendsto_sqrt_setIntegral_mul_sqrt_setIntegral_floorWindow`. -/
theorem setIntegral_mul_setIntegral_le_floorWindow {s : ℝ} (hs : 0 ≤ s) {C₁ Cr M T a : ℝ}
    (hC₁ : 0 ≤ C₁) (hCr : 0 ≤ Cr) (hM : 0 ≤ M) (hT0 : 0 ≤ T) (ha : a ≤ -(M + 1))
    (hTa : 2 * T < -a) {S : Set ℝ} (hSm : MeasurableSet S) (hS : S ⊆ Icc (a - M) (a + T))
    {col row : ℝ → ℝ} (hcol : ∀ u ∈ S, 0 ≤ col u ∧ col u ≤ C₁ * (1 + u ^ 2) ^ (s / 2))
    (hrow : ∀ u ∈ S, 0 ≤ row u ∧ row u ≤ Cr * (1 + u ^ 2) ^ (-(s + 2) / 2)) :
    (∫ u in S, col u) * (∫ u in S, row u) ≤ 4 * 16 ^ (s / 2) * C₁ * Cr * ((M + T) / a) ^ 2 := by
  have hneg : a < 0 := by linarith
  have hgeom : ∀ u ∈ S, a ^ 2 / 4 ≤ u ^ 2 ∧ u ^ 2 ≤ 4 * a ^ 2 := by
    intro u hu
    obtain ⟨h1, h2⟩ := hS hu
    have hu0 : 0 ≤ -a / 2 := by linarith
    have hu1 : -a / 2 ≤ -u := by linarith
    have hu2 : -u ≤ -2 * a := by linarith
    constructor
    · nlinarith [mul_le_mul hu1 hu1 hu0 (hu0.trans hu1)]
    · nlinarith [mul_le_mul hu2 hu2 (hu0.trans hu1) (by linarith : (0 : ℝ) ≤ -2 * a)]
  have hlen : (a + T) - (a - M) ≤ M + T := by linarith
  have hX : ∫ u in S, col u ≤ (M + T) * (C₁ * (1 + 4 * a ^ 2) ^ (s / 2)) := by
    refine (setIntegral_le_setIntegral_of_subset_of_le hSm measurableSet_Icc hS
      (integrableOn_const measure_Icc_lt_top.ne) (fun u hu ↦ (hcol u hu).1) (fun u hu ↦ ?_)
      (fun _ _ ↦ by positivity)).trans
      (setIntegral_Icc_const_le_mul_of_sub_le (by positivity) hlen (by linarith))
    exact (hcol u hu).2.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (by linarith [(hgeom u hu).2]) (by positivity)) hC₁)
  have hY : ∫ u in S, row u ≤ (M + T) * (Cr * (1 + a ^ 2 / 4) ^ (-(s + 2) / 2)) := by
    refine (setIntegral_le_setIntegral_of_subset_of_le hSm measurableSet_Icc hS
      (integrableOn_const measure_Icc_lt_top.ne) (fun u hu ↦ (hrow u hu).1) (fun u hu ↦ ?_)
      (fun _ _ ↦ by positivity)).trans
      (setIntegral_Icc_const_le_mul_of_sub_le (by positivity) hlen (by linarith))
    exact (hrow u hu).2.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos
      (by positivity) (by linarith [(hgeom u hu).1]) (by linarith)) hCr)
  have hY0 : 0 ≤ ∫ u in S, row u := setIntegral_nonneg hSm fun u hu ↦ (hrow u hu).1
  have ha2 : 0 < a ^ 2 := by nlinarith
  have hinv : (1 + a ^ 2 / 4)⁻¹ ≤ 4 / a ^ 2 := by
    calc (1 + a ^ 2 / 4)⁻¹ ≤ (a ^ 2 / 4)⁻¹ := inv_anti₀ (by positivity) (by linarith)
      _ = 4 / a ^ 2 := inv_div _ _
  calc (∫ u in S, col u) * (∫ u in S, row u)
      ≤ ((M + T) * (C₁ * (1 + 4 * a ^ 2) ^ (s / 2))) *
          ((M + T) * (Cr * (1 + a ^ 2 / 4) ^ (-(s + 2) / 2))) :=
        mul_le_mul hX hY hY0 (by positivity)
    _ = (M + T) ^ 2 * C₁ * Cr *
          ((1 + 4 * a ^ 2) ^ (s / 2) * (1 + a ^ 2 / 4) ^ (-(s + 2) / 2)) := by ring
    _ ≤ (M + T) ^ 2 * C₁ * Cr * (16 ^ (s / 2) * (1 + a ^ 2 / 4)⁻¹) :=
        mul_le_mul_of_nonneg_left
          (rpow_mul_rpow_neg_le_rpow_mul_inv hs (by positivity) (by positivity) (by norm_num)
            (by linarith)) (by positivity)
    _ ≤ (M + T) ^ 2 * C₁ * Cr * (16 ^ (s / 2) * (4 / a ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinv (by positivity))
          (by positivity)
    _ = 4 * 16 ^ (s / 2) * C₁ * Cr * ((M + T) / a) ^ 2 := by
        rw [div_pow]
        field_simp

/-- The scalar estimate of the lower end of the plateau, `[-N + 1, -N/2]`: for `N ≥ 2`, columns
bounded by the plateau leakage with `K = 2` and constant `C₂`, and rows bounded by
`C_r (1 + u²)^{-(s+2)/2}` on `S ⊆ [-N + 1, -N/2]`,
`(∫_S col) (∫_S row) ≤ 8 π 4^{s/2} C₂ C_r / N`. This is the estimate inside
`tendsto_sqrt_setIntegral_mul_sqrt_setIntegral_lowerPlateau`. -/
theorem setIntegral_mul_setIntegral_le_lowerPlateau {s : ℝ} (hs : 0 ≤ s) {C₂ Cr N : ℝ}
    (hC₂ : 0 ≤ C₂) (hCr : 0 ≤ Cr) (hN : 2 ≤ N) {S : Set ℝ} (hSm : MeasurableSet S)
    (hS : S ⊆ Icc (-N + 1) (-(N / 2))) {col row : ℝ → ℝ}
    (hcol : ∀ u ∈ S, 0 ≤ col u ∧ col u ≤ C₂ * (1 + u ^ 2) ^ (s / 2) *
      ((1 + (N - 1 - u)) ^ (-(2 : ℝ)) + (1 + (N - 1 + u)) ^ (-(2 : ℝ))))
    (hrow : ∀ u ∈ S, 0 ≤ row u ∧ row u ≤ Cr * (1 + u ^ 2) ^ (-(s + 2) / 2)) :
    (∫ u in S, col u) * (∫ u in S, row u) ≤ 8 * Real.pi * 4 ^ (s / 2) * C₂ * Cr / N := by
  have hN0 : 0 < N := by linarith
  have hw0 : 0 ≤ (1 + N ^ 2) ^ (s / 2) := by positivity
  have hcolle : ∀ u ∈ S,
      col u ≤ 2 * C₂ * (1 + N ^ 2) ^ (s / 2) * (1 + (u - (1 - N)) ^ 2)⁻¹ := by
    intro u hu
    obtain ⟨h1, h2⟩ := hS hu
    have hx0 : 0 ≤ N - 1 + u := by linarith
    have hA : (1 + (N - 1 - u)) ^ (-(2 : ℝ)) ≤ (1 + (N - 1 + u)) ^ (-(2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by norm_num)
    have hB := one_add_rpow_neg_two_le_aux hx0
    have hsq : (N - 1 + u) ^ 2 = (u - (1 - N)) ^ 2 := by ring
    rw [hsq] at hB
    have hNu1 : 0 ≤ N + u := by linarith
    have hNu2 : 0 ≤ N - u := by linarith
    have hwu : (1 + u ^ 2) ^ (s / 2) ≤ (1 + N ^ 2) ^ (s / 2) :=
      Real.rpow_le_rpow (by positivity) (by nlinarith [mul_nonneg hNu1 hNu2]) (by positivity)
    have hA0 : 0 ≤ (1 + (N - 1 - u)) ^ (-(2 : ℝ)) := Real.rpow_nonneg (by linarith) _
    calc col u ≤ _ := (hcol u hu).2
      _ ≤ C₂ * (1 + N ^ 2) ^ (s / 2) * (2 * (1 + (u - (1 - N)) ^ 2)⁻¹) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hwu hC₂)
            ((add_le_add (hA.trans hB) hB).trans_eq (two_mul _).symm)
            (add_nonneg hA0 (Real.rpow_nonneg (by linarith) _)) (mul_nonneg hC₂ hw0)
      _ = 2 * C₂ * (1 + N ^ 2) ^ (s / 2) * (1 + (u - (1 - N)) ^ 2)⁻¹ := by ring
  have hX : ∫ u in S, col u ≤ 2 * C₂ * (1 + N ^ 2) ^ (s / 2) * Real.pi := by
    have hg : Integrable fun u : ℝ ↦
        2 * C₂ * (1 + N ^ 2) ^ (s / 2) * (1 + (u - (1 - N)) ^ 2)⁻¹ :=
      (integrable_inv_one_add_sq.comp_sub_right (1 - N)).const_mul _
    calc ∫ u in S, col u
        ≤ ∫ u, 2 * C₂ * (1 + N ^ 2) ^ (s / 2) * (1 + (u - (1 - N)) ^ 2)⁻¹ :=
          setIntegral_le_integral_of_le_of_nonneg hSm hg (fun u hu ↦ (hcol u hu).1) hcolle
            (fun u ↦ by positivity)
      _ = _ := by
          rw [integral_const_mul,
            integral_sub_right_eq_self (fun u : ℝ ↦ (1 + u ^ 2)⁻¹) (1 - N),
            integral_univ_inv_one_add_sq]
  have hY : ∫ u in S, row u ≤ N * (Cr * (1 + N ^ 2 / 4) ^ (-(s + 2) / 2)) := by
    refine (setIntegral_le_setIntegral_of_subset_of_le hSm measurableSet_Icc hS
      (integrableOn_const measure_Icc_lt_top.ne) (fun u hu ↦ (hrow u hu).1) (fun u hu ↦ ?_)
      (fun _ _ ↦ by positivity)).trans
      (setIntegral_Icc_const_le_mul_of_sub_le (by positivity) (by linarith) hN0.le)
    obtain ⟨h1, h2⟩ := hS hu
    have hv1 : N / 2 ≤ -u := by linarith
    have hv0 : (0 : ℝ) ≤ N / 2 := by linarith
    have hu2 : N ^ 2 / 4 ≤ u ^ 2 := by nlinarith [mul_le_mul hv1 hv1 hv0 (hv0.trans hv1)]
    exact (hrow u hu).2.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos
      (by positivity) (by linarith) (by linarith)) hCr)
  have hY0 : 0 ≤ ∫ u in S, row u := setIntegral_nonneg hSm fun u hu ↦ (hrow u hu).1
  have hinv : (1 + N ^ 2 / 4)⁻¹ ≤ 4 / N ^ 2 := by
    calc (1 + N ^ 2 / 4)⁻¹ ≤ (N ^ 2 / 4)⁻¹ := inv_anti₀ (by positivity) (by linarith)
      _ = 4 / N ^ 2 := inv_div _ _
  calc (∫ u in S, col u) * (∫ u in S, row u)
      ≤ (2 * C₂ * (1 + N ^ 2) ^ (s / 2) * Real.pi) *
          (N * (Cr * (1 + N ^ 2 / 4) ^ (-(s + 2) / 2))) :=
        mul_le_mul hX hY hY0 (by positivity)
    _ = 2 * C₂ * Real.pi * N * Cr *
          ((1 + N ^ 2) ^ (s / 2) * (1 + N ^ 2 / 4) ^ (-(s + 2) / 2)) := by ring
    _ ≤ 2 * C₂ * Real.pi * N * Cr * (4 ^ (s / 2) * (1 + N ^ 2 / 4)⁻¹) :=
        mul_le_mul_of_nonneg_left
          (rpow_mul_rpow_neg_le_rpow_mul_inv hs (by positivity) (by positivity) (by norm_num)
            (by linarith)) (by positivity)
    _ ≤ 2 * C₂ * Real.pi * N * Cr * (4 ^ (s / 2) * (4 / N ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinv (by positivity))
          (by positivity)
    _ = 8 * Real.pi * 4 ^ (s / 2) * C₂ * Cr / N := by
        have hNne : N ≠ 0 := hN0.ne'
        field_simp
        ring

/-- The moment correction of the polar-free band splits off with an explicit bound. Let `s ≥ 0`,
`C_e, C_r ≥ 0`, and let `S ⊆ [lo, hi] ∩ [a + T, ∞)` be measurable. Suppose the column energy is
continuous with `0 ≤ col u ≤ 2 E u + C_e e^{-(u - a)} (1 + a²)^{s/2}` and `E u ≥ 0` on `S`, and
the rows satisfy `0 ≤ row u ≤ C_r (1 + u²)^{-(s+2)/2}` there. If every continuous `f` with
`0 ≤ f ≤ E` on `S` has `√(∫_S f) √(∫_S row) ≤ β`, then
`√(∫_S col) √(∫_S row) ≤ √2 β + √(C_e C_r π (1 + a²)^{s/2} e^{-T})`. This is the estimate inside
`tendsto_sqrt_setIntegral_mul_sqrt_setIntegral_add_floorCorrection`. -/
theorem sqrt_setIntegral_mul_sqrt_setIntegral_le_add_floorCorrection {s : ℝ} (hs : 0 ≤ s)
    {a T lo hi Cr Ce β : ℝ} (hCe : 0 ≤ Ce) (hCr : 0 ≤ Cr) {S : Set ℝ} (hSm : MeasurableSet S)
    (hS : S ⊆ Icc lo hi) (hSa : S ⊆ Ici (a + T)) {col row E : ℝ → ℝ} (hcolc : Continuous col)
    (hcol : ∀ u ∈ S, 0 ≤ col u ∧
      col u ≤ 2 * E u + Ce * Real.exp (-(u - a)) * (1 + a ^ 2) ^ (s / 2))
    (hE0 : ∀ u ∈ S, 0 ≤ E u)
    (hrow : ∀ u ∈ S, 0 ≤ row u ∧ row u ≤ Cr * (1 + u ^ 2) ^ (-(s + 2) / 2))
    (hleak : ∀ f : ℝ → ℝ, Continuous f → (∀ u ∈ S, 0 ≤ f u ∧ f u ≤ E u) →
      √(∫ u in S, f u) * √(∫ u in S, row u) ≤ β) :
    √(∫ u in S, col u) * √(∫ u in S, row u) ≤
      √2 * β + √(Ce * (Cr * Real.pi) * ((1 + a ^ 2) ^ (s / 2) * Real.exp (-T))) := by
  let g (u : ℝ) : ℝ := Ce * Real.exp (-(u - a)) * (1 + a ^ 2) ^ (s / 2)
  let f₁ (u : ℝ) : ℝ := max (col u - g u) 0 / 2
  let f₂ (u : ℝ) : ℝ := min (col u) (g u)
  have hgc : Continuous g := by fun_prop
  have hf₁c : Continuous f₁ := ((hcolc.sub hgc).max continuous_const).div_const 2
  have hX : √(∫ u in S, f₁ u) * √(∫ u in S, row u) ≤ β := by
    refine hleak f₁ hf₁c fun u hu ↦ ⟨by positivity, ?_⟩
    have h2 := (hcol u hu).2
    have hE := hE0 u hu
    change max (col u - g u) 0 / 2 ≤ _
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
    exact max_le (by simp only [g] at h2 ⊢; linarith) (by linarith)
  have hY : ∫ u in S, row u ≤ Cr * Real.pi := by
    have hint : Integrable fun u : ℝ ↦ Cr * (1 + u ^ 2)⁻¹ :=
      integrable_inv_one_add_sq.const_mul _
    calc ∫ u in S, row u ≤ ∫ u in S, Cr * (1 + u ^ 2)⁻¹ := by
          refine integral_mono_of_nonneg
            (ae_restrict_of_forall_mem hSm fun u hu ↦ (hrow u hu).1)
            hint.integrableOn (ae_restrict_of_forall_mem hSm fun u hu ↦ ?_)
          refine (hrow u hu).2.trans ?_
          have h1 : (1 + u ^ 2) ^ (-(s + 2) / 2) ≤ (1 + u ^ 2)⁻¹ := by
            rw [← Real.rpow_neg_one]
            exact Real.rpow_le_rpow_of_exponent_le (by nlinarith [sq_nonneg u]) (by linarith)
          exact mul_le_mul_of_nonneg_left h1 hCr
      _ ≤ ∫ u, Cr * (1 + u ^ 2)⁻¹ :=
          setIntegral_le_integral hint (Eventually.of_forall fun u ↦ by positivity)
      _ = Cr * Real.pi := by rw [integral_const_mul, integral_univ_inv_one_add_sq]
  have hgi : IntegrableOn g (Ici (a + T)) := by
    have h := ((integrableOn_exp_neg_Ioi (a + T)).mul_const
      (Ce * Real.exp a * (1 + a ^ 2) ^ (s / 2)))
    have h' : IntegrableOn (fun u : ℝ ↦ Real.exp (-u) *
        (Ce * Real.exp a * (1 + a ^ 2) ^ (s / 2))) (Ici (a + T)) :=
      (integrableOn_Ici_iff_integrableOn_Ioi eNorm_ne_top).mpr h
    refine h'.congr_fun (fun u _ ↦ ?_) measurableSet_Ici
    simp only [g]
    rw [show -(u - a) = -u + a by ring, Real.exp_add]
    ring
  have hZ : ∫ u in S, f₂ u ≤ Ce * ((1 + a ^ 2) ^ (s / 2) * Real.exp (-T)) := by
    calc ∫ u in S, f₂ u ≤ ∫ u in S, g u :=
          integral_mono_of_nonneg (ae_restrict_of_forall_mem hSm fun u hu ↦
              le_min (hcol u hu).1 (by positivity)) (hgi.mono_set hSa)
            (ae_restrict_of_forall_mem hSm fun u _ ↦ min_le_right _ _)
      _ ≤ ∫ u in Ici (a + T), g u :=
          setIntegral_mono_set hgi (ae_restrict_of_forall_mem measurableSet_Ici fun u _ ↦
            by positivity) (Eventually.of_forall hSa)
      _ = ∫ u in Ioi (a + T), Real.exp (-u) *
            (Ce * Real.exp a * (1 + a ^ 2) ^ (s / 2)) := by
          rw [integral_Ici_eq_integral_Ioi]
          refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
          simp only [g]
          rw [show -(u - a) = -u + a by ring, Real.exp_add]
          ring
      _ = Ce * ((1 + a ^ 2) ^ (s / 2) * Real.exp (-T)) := by
          rw [integral_mul_const, integral_exp_neg_Ioi]
          have he : Real.exp (-(a + T)) * Real.exp a = Real.exp (-T) := by
            rw [← Real.exp_add]
            ring_nf
          calc Real.exp (-(a + T)) * (Ce * Real.exp a * (1 + a ^ 2) ^ (s / 2))
              = Ce * (1 + a ^ 2) ^ (s / 2) * (Real.exp (-(a + T)) * Real.exp a) := by ring
            _ = _ := by rw [he]; ring
  have hf₁i : IntegrableOn f₁ S :=
    (Continuous.integrableOn_Icc hf₁c).mono_set hS
  have hf₂i : IntegrableOn f₂ S :=
    (Continuous.integrableOn_Icc (hcolc.min hgc)).mono_set hS
  have hf₂0 : 0 ≤ ∫ u in S, f₂ u :=
    setIntegral_nonneg hSm fun u hu ↦ le_min (hcol u hu).1 (by positivity)
  have hr0 : 0 ≤ ∫ u in S, row u := setIntegral_nonneg hSm fun u hu ↦ (hrow u hu).1
  have hcolEq : ∫ u in S, col u = 2 * (∫ u in S, f₁ u) + ∫ u in S, f₂ u := by
    rw [← integral_const_mul, ← integral_add (hf₁i.const_mul 2) hf₂i]
    congr 1
    funext u
    simp only [f₁, f₂]
    rcases le_total (col u) (g u) with h | h
    · rw [max_eq_right (by linarith), min_eq_left h]
      ring
    · rw [max_eq_left (by linarith), min_eq_right h]
      ring
  have hsq : √(∫ u in S, col u) ≤ √2 * √(∫ u in S, f₁ u) + √(∫ u in S, f₂ u) := by
    rw [hcolEq, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    exact sqrt_add_le_sqrt_add_sqrt_aux (by positivity) hf₂0
  have hcorr : √(∫ u in S, f₂ u) * √(∫ u in S, row u) ≤
      √(Ce * (Cr * Real.pi) * ((1 + a ^ 2) ^ (s / 2) * Real.exp (-T))) := by
    rw [← Real.sqrt_mul hf₂0]
    refine Real.sqrt_le_sqrt ?_
    calc (∫ u in S, f₂ u) * ∫ u in S, row u
        ≤ (Ce * ((1 + a ^ 2) ^ (s / 2) * Real.exp (-T))) * (Cr * Real.pi) :=
          mul_le_mul hZ hY hr0 (by positivity)
      _ = _ := by ring
  calc √(∫ u in S, col u) * √(∫ u in S, row u)
      ≤ (√2 * √(∫ u in S, f₁ u) + √(∫ u in S, f₂ u)) * √(∫ u in S, row u) :=
        mul_le_mul_of_nonneg_right hsq (Real.sqrt_nonneg _)
    _ = √2 * (√(∫ u in S, f₁ u) * √(∫ u in S, row u)) +
          √(∫ u in S, f₂ u) * √(∫ u in S, row u) := by ring
    _ ≤ _ := by
        have := mul_le_mul_of_nonneg_left hX (Real.sqrt_nonneg 2)
        linarith

end MaskedTranslateEnergyBounds

end RiemannMasullo
