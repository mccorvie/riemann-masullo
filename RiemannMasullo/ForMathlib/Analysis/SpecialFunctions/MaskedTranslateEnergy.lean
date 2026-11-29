module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import RiemannMasullo.ForMathlib.Analysis.SpecialFunctions.PeetreWeight

/-!
# Weighted energies of masked translates of a rapidly decreasing function

Let `s ≥ 0`, let `w(t) = (1 + t²)^{s/2}`, and let `H : ℝ → ℂ` decay rapidly:
`‖H t‖ ≤ C_K (1 + |t|)^{-K}` for every `K : ℕ`. For a mask `m : ℝ → ℂ` with `‖m‖ ≤ 1`, equal to
`1` on the plateau `|t| ≤ N - 1` and to `0` for `|t| > N`, consider the energies of the masked
translates of `H`,

* `E_in(u) = ∫ w(t) ‖m(t)‖² ‖H(t - u)‖² dt` (the mask kept),
* `E_out(u) = ∫ w(t) ‖1 - m(t)‖² ‖H(t - u)‖² dt` (the mask removed).

This file proves the bounds on these energies used in the cofinal projection comparison of
Theorem 12.4.1.1 at positive Sobolev order (#7354, lemma L8 of the plan):

* the crude bound `∫ w ‖g‖² ‖H(· - u)‖² ≤ C B² w(u)` for every `g` with `‖g‖ ≤ B`
  (`exists_integral_weight_mul_sq_norm_mul_sq_norm_translate_le`), in particular for `E_in`,
  `E_out` and the unmasked energy (`exists_integral_weight_mul_sq_norm_translate_le`);
* the plateau leakage `E_out(u) ≤ C w(u) ((1 + (N - 1 - u))^{-K} + (1 + (N - 1 + u))^{-K})` for
  `|u| ≤ N - 1` (`exists_integral_weight_mul_sq_norm_one_sub_mask_le`);
* the exterior bound `E_in(u) ≤ C (1 + N²)^{s/2} N (1 + (|u| - N))^{-K}` for `|u| ≥ N`
  (`exists_integral_weight_mul_sq_norm_mask_le_of_le_abs`);
* an integrable envelope of `E_in`, and hence a bound `∫ E_in ≤ A N (1 + N²)^{s/2}` for the total
  column energy (`exists_integral_weight_mul_sq_norm_mask_le_envelope`,
  `exists_integrable_and_integral_le_of_le_maskedEnergy`), and integrability on compact
  intervals of anything dominated by the crude bound
  (`integrableOn_Icc_of_le_integral_weight_mul_sq_norm_mul_sq_norm_translate`);
* the four region limits. The trace bound of the projection defect
  (`norm_hilbertTrace_projectionDefect_le_sum_factors`) is a sum over the factorizations of
  `√(Hilbert–Schmidt sum of a column factor) · √(Hilbert–Schmidt sum of a row factor)`, and for an
  analysis operator restricted to a set `S` of centres `u` the Hilbert–Schmidt sum is
  `∫ u in S, ‖e u‖²` (`hilbertSchmidt_analysisOperator`). The region lemmas therefore take a
  column energy `col u` and a row energy `row u`, bounded on the region by the energies of this
  file and by `C_r (1 + u²)^{-(s+2)/2}` respectively, and conclude
  `√(∫ u in S, col u) · √(∫ u in S, row u) → 0` along any filter on which `N → ∞`. With
  `a = -N/2` and the regions `R1 = (-∞, a + M + 1]`, `R2 = [a + M + 1, N - √N]`,
  `R3 = [N - √N, N + √N]`, `R4 = [N + √N, ∞)`, the products of the two integrals are `O(1/N)` in
  every region (`tendsto_sqrt_setIntegral_mul_sqrt_setIntegral_lowerRegion`,
  `…_plateauRegion`, `…_edgeRegion`, `…_upperRegion`).
-/

public section

namespace RiemannMasullo

open MeasureTheory Filter Set
open scoped Topology

section MaskedTranslateEnergy

/-! ### Pointwise bounds -/

/-- `(1 + p²)^{s/2} ≤ (1 + |p|)^s` for `s ≥ 0`. -/
private theorem one_add_sq_rpow_le_one_add_abs_rpow {s : ℝ} (hs : 0 ≤ s) (p : ℝ) :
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
private theorem one_add_sq_rpow_mul_rpow_neg_le {s K K' p q : ℝ} (hs : 0 ≤ s) (hK : 0 ≤ K)
    (hK' : s + K + 2 ≤ K') (hq : 0 ≤ q) (hqp : q ≤ p) :
    (1 + p ^ 2) ^ (s / 2) * (1 + p) ^ (-K') ≤ (1 + q) ^ (-K) * (1 + p ^ 2)⁻¹ := by
  have hp : 0 ≤ p := hq.trans hqp
  have hp1 : 0 < 1 + p := by linarith
  have h1 : (1 + p ^ 2) ^ (s / 2) ≤ (1 + p) ^ s := by
    simpa [abs_of_nonneg hp] using one_add_sq_rpow_le_one_add_abs_rpow hs p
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

/-- A rapidly decreasing function has rapidly decreasing square norm, with a nonnegative
constant. -/
private theorem exists_sq_norm_le_of_decay {H : ℝ → ℂ}
    (hH : ∀ K : ℕ, ∃ C, ∀ t, ‖H t‖ ≤ C * (1 + |t|) ^ (-(K : ℝ))) (K : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ t, ‖H t‖ ^ 2 ≤ C * (1 + |t|) ^ (-(K : ℝ)) := by
  obtain ⟨C, hC⟩ := hH K
  have hC0 : 0 ≤ C := by
    have h := hC 0
    simp only [abs_zero, add_zero, Real.one_rpow, mul_one] at h
    exact (norm_nonneg _).trans h
  refine ⟨C ^ 2, by positivity, fun t ↦ ?_⟩
  have hD0 : 0 ≤ (1 + |t|) ^ (-(K : ℝ)) := Real.rpow_nonneg (by positivity) _
  have hD1 : (1 + |t|) ^ (-(K : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [abs_nonneg t])
      (by simp only [Left.neg_nonpos_iff, Nat.cast_nonneg])
  calc ‖H t‖ ^ 2 ≤ (C * (1 + |t|) ^ (-(K : ℝ))) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hC t) 2
    _ = C ^ 2 * ((1 + |t|) ^ (-(K : ℝ)) * (1 + |t|) ^ (-(K : ℝ))) := by ring
    _ ≤ C ^ 2 * (1 + |t|) ^ (-(K : ℝ)) :=
        mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)

/-- The weighted kernel bound: if `‖H x‖² ≤ C₀ (1 + |x|)^{-K'}` with `K' ≥ s + K + 2`, then for
`0 ≤ q ≤ |t - u|`,
`w(t) ‖H(t - u)‖² ≤ 2^{s/2} C₀ w(u) (1 + q)^{-K} (1 + (t - u)²)⁻¹`. -/
private theorem weight_mul_sq_norm_translate_le {s : ℝ} (hs : 0 ≤ s) {H : ℝ → ℂ}
    {C₀ K K' : ℝ} (hH : ∀ x, ‖H x‖ ^ 2 ≤ C₀ * (1 + |x|) ^ (-K')) (hC₀ : 0 ≤ C₀) (hK : 0 ≤ K)
    (hK' : s + K + 2 ≤ K') {t u q : ℝ} (hq : 0 ≤ q) (hqp : q ≤ |t - u|) :
    (1 + t ^ 2) ^ (s / 2) * ‖H (t - u)‖ ^ 2 ≤
      2 ^ (s / 2) * C₀ * (1 + u ^ 2) ^ (s / 2) * (1 + q) ^ (-K) * (1 + (t - u) ^ 2)⁻¹ := by
  have hP := rpow_one_add_sq_le_peetre hs t u
  have hk := one_add_sq_rpow_mul_rpow_neg_le hs hK hK' hq hqp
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
private theorem integral_le_mul_pi_of_le {f : ℝ → ℝ} {c u : ℝ} (hf0 : ∀ t, 0 ≤ f t)
    (hf : ∀ t, f t ≤ c * (1 + (t - u) ^ 2)⁻¹) : ∫ t, f t ≤ c * Real.pi := by
  have hint : Integrable (fun t : ℝ ↦ c * (1 + (t - u) ^ 2)⁻¹) :=
    (integrable_inv_one_add_sq.comp_sub_right u).const_mul c
  calc ∫ t, f t ≤ ∫ t, c * (1 + (t - u) ^ 2)⁻¹ :=
        integral_mono_of_nonneg (Eventually.of_forall hf0) hint (Eventually.of_forall hf)
    _ = c * Real.pi := by
        rw [integral_const_mul, integral_sub_right_eq_self (fun t : ℝ ↦ (1 + t ^ 2)⁻¹) u,
          integral_univ_inv_one_add_sq]

/-! ### The three energy bounds -/

/-- The crude bound for the weighted energy of a modulated translate. Let `s ≥ 0` and let `H`
decay rapidly, `‖H t‖ ≤ C_K (1 + |t|)^{-K}` for every `K`. There is `C ≥ 0` such that for every
`g` with `‖g‖ ≤ B` and every `u`,
`∫ (1 + t²)^{s/2} ‖g t‖² ‖H(t - u)‖² dt ≤ C B² (1 + u²)^{s/2}`. With `g` a mask (`B = 1`) or one
minus a mask (`B = 2`) this bounds `E_in` and `E_out`. -/
theorem exists_integral_weight_mul_sq_norm_mul_sq_norm_translate_le {s : ℝ} (hs : 0 ≤ s)
    {H : ℝ → ℂ} (hH : ∀ K : ℕ, ∃ C, ∀ t, ‖H t‖ ≤ C * (1 + |t|) ^ (-(K : ℝ))) :
    ∃ C, 0 ≤ C ∧ ∀ (B : ℝ) (g : ℝ → ℂ), (∀ t, ‖g t‖ ≤ B) → ∀ u,
      ∫ t, (1 + t ^ 2) ^ (s / 2) * ‖g t‖ ^ 2 * ‖H (t - u)‖ ^ 2 ≤
        C * B ^ 2 * (1 + u ^ 2) ^ (s / 2) := by
  obtain ⟨C₀, hC₀, hH₂⟩ := exists_sq_norm_le_of_decay hH (⌈s⌉₊ + 2)
  refine ⟨2 ^ (s / 2) * C₀ * Real.pi, by positivity, fun B g hg u ↦ ?_⟩
  have hK' : s + 0 + 2 ≤ ((⌈s⌉₊ + 2 : ℕ) : ℝ) := by
    push_cast
    linarith [Nat.le_ceil s]
  have key := integral_le_mul_pi_of_le
    (f := fun t ↦ (1 + t ^ 2) ^ (s / 2) * ‖g t‖ ^ 2 * ‖H (t - u)‖ ^ 2)
    (c := 2 ^ (s / 2) * C₀ * B ^ 2 * (1 + u ^ 2) ^ (s / 2)) (u := u)
    (fun t ↦ by positivity) (fun t ↦ ?_)
  · exact key.trans (le_of_eq (by ring))
  · have hk := weight_mul_sq_norm_translate_le hs hH₂ hC₀ le_rfl hK' (t := t) (u := u) le_rfl
      (abs_nonneg (t - u))
    simp only [add_zero, neg_zero, Real.rpow_zero, mul_one] at hk
    have hg2 : ‖g t‖ ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hg t) 2
    calc (1 + t ^ 2) ^ (s / 2) * ‖g t‖ ^ 2 * ‖H (t - u)‖ ^ 2
        = ‖g t‖ ^ 2 * ((1 + t ^ 2) ^ (s / 2) * ‖H (t - u)‖ ^ 2) := by ring
      _ ≤ B ^ 2 * (2 ^ (s / 2) * C₀ * (1 + u ^ 2) ^ (s / 2) * (1 + (t - u) ^ 2)⁻¹) :=
          mul_le_mul hg2 hk (by positivity) (by positivity)
      _ = _ := by ring

/-- The crude bound for the unmasked weighted energy of a translate: for `s ≥ 0` and `H` rapidly
decreasing there is `C ≥ 0` with `∫ (1 + t²)^{s/2} ‖H(t - u)‖² dt ≤ C (1 + u²)^{s/2}` for all
`u`. -/
theorem exists_integral_weight_mul_sq_norm_translate_le {s : ℝ} (hs : 0 ≤ s)
    {H : ℝ → ℂ} (hH : ∀ K : ℕ, ∃ C, ∀ t, ‖H t‖ ≤ C * (1 + |t|) ^ (-(K : ℝ))) :
    ∃ C, 0 ≤ C ∧ ∀ u,
      ∫ t, (1 + t ^ 2) ^ (s / 2) * ‖H (t - u)‖ ^ 2 ≤ C * (1 + u ^ 2) ^ (s / 2) := by
  obtain ⟨C, hC, h⟩ := exists_integral_weight_mul_sq_norm_mul_sq_norm_translate_le hs hH
  refine ⟨C, hC, fun u ↦ ?_⟩
  simpa using h 1 (fun _ ↦ 1) (fun _ ↦ by simp) u

/-- Plateau leakage. Let `s ≥ 0`, `H` rapidly decreasing and `K : ℕ`. There is `C ≥ 0` such that
for every `N`, every mask `m` with `‖m‖ ≤ 1` and `m t = 1` for `|t| ≤ N - 1`, and every `u` with
`|u| ≤ N - 1`,
`∫ (1 + t²)^{s/2} ‖1 - m t‖² ‖H(t - u)‖² dt ≤
C (1 + u²)^{s/2} ((1 + (N - 1 - u))^{-K} + (1 + (N - 1 + u))^{-K})`. The two terms are the
distances from `u` to the two ends of the plateau. -/
theorem exists_integral_weight_mul_sq_norm_one_sub_mask_le {s : ℝ} (hs : 0 ≤ s)
    {H : ℝ → ℂ} (hH : ∀ K : ℕ, ∃ C, ∀ t, ‖H t‖ ≤ C * (1 + |t|) ^ (-(K : ℝ))) (K : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ (N : ℝ) (m : ℝ → ℂ), (∀ t, ‖m t‖ ≤ 1) → (∀ t, |t| ≤ N - 1 → m t = 1) →
      ∀ u, |u| ≤ N - 1 →
        ∫ t, (1 + t ^ 2) ^ (s / 2) * ‖1 - m t‖ ^ 2 * ‖H (t - u)‖ ^ 2 ≤
          C * (1 + u ^ 2) ^ (s / 2) *
            ((1 + (N - 1 - u)) ^ (-(K : ℝ)) + (1 + (N - 1 + u)) ^ (-(K : ℝ))) := by
  obtain ⟨C₀, hC₀, hH₂⟩ := exists_sq_norm_le_of_decay hH (⌈s⌉₊ + K + 2)
  refine ⟨4 * 2 ^ (s / 2) * C₀ * Real.pi, by positivity, fun N m hm hm1 u hu ↦ ?_⟩
  have hK' : s + (K : ℝ) + 2 ≤ ((⌈s⌉₊ + K + 2 : ℕ) : ℝ) := by
    push_cast
    linarith [Nat.le_ceil s]
  have hu' := abs_le.mp hu
  have hA : 0 ≤ (1 + (N - 1 - u)) ^ (-(K : ℝ)) := Real.rpow_nonneg (by linarith) _
  have hB : 0 ≤ (1 + (N - 1 + u)) ^ (-(K : ℝ)) := Real.rpow_nonneg (by linarith) _
  have key := integral_le_mul_pi_of_le (u := u)
    (f := fun t ↦ (1 + t ^ 2) ^ (s / 2) * ‖1 - m t‖ ^ 2 * ‖H (t - u)‖ ^ 2)
    (c := 4 * 2 ^ (s / 2) * C₀ * (1 + u ^ 2) ^ (s / 2) *
      ((1 + (N - 1 - u)) ^ (-(K : ℝ)) + (1 + (N - 1 + u)) ^ (-(K : ℝ))))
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
      · have hk := weight_mul_sq_norm_translate_le hs hH₂ hC₀ (Nat.cast_nonneg K) hK'
          (t := t) (u := u) (q := N - 1 - u) (by linarith)
          (by rw [abs_of_nonneg (by linarith)]; linarith)
        calc (1 + t ^ 2) ^ (s / 2) * ‖1 - m t‖ ^ 2 * ‖H (t - u)‖ ^ 2
            = ‖1 - m t‖ ^ 2 * ((1 + t ^ 2) ^ (s / 2) * ‖H (t - u)‖ ^ 2) := by ring
          _ ≤ 4 * (2 ^ (s / 2) * C₀ * (1 + u ^ 2) ^ (s / 2) *
                (1 + (N - 1 - u)) ^ (-(K : ℝ)) * (1 + (t - u) ^ 2)⁻¹) :=
              mul_le_mul h1m hk (by positivity) (by norm_num)
          _ ≤ _ := by nlinarith
      · have hk := weight_mul_sq_norm_translate_le hs hH₂ hC₀ (Nat.cast_nonneg K) hK'
          (t := t) (u := u) (q := N - 1 + u) (by linarith)
          (by rw [abs_of_nonpos (by linarith)]; linarith)
        calc (1 + t ^ 2) ^ (s / 2) * ‖1 - m t‖ ^ 2 * ‖H (t - u)‖ ^ 2
            = ‖1 - m t‖ ^ 2 * ((1 + t ^ 2) ^ (s / 2) * ‖H (t - u)‖ ^ 2) := by ring
          _ ≤ 4 * (2 ^ (s / 2) * C₀ * (1 + u ^ 2) ^ (s / 2) *
                (1 + (N - 1 + u)) ^ (-(K : ℝ)) * (1 + (t - u) ^ 2)⁻¹) :=
              mul_le_mul h1m hk (by positivity) (by norm_num)
          _ ≤ _ := by nlinarith

/-- The exterior bound. Let `s ≥ 0`, `H` rapidly decreasing and `K : ℕ`. There is `C ≥ 0` such
that for every `N ≥ 0`, every mask `m` with `‖m‖ ≤ 1` and `m t = 0` for `|t| > N`, and every `u`
with `|u| ≥ N`,
`∫ (1 + t²)^{s/2} ‖m t‖² ‖H(t - u)‖² dt ≤ C (1 + N²)^{s/2} N (1 + (|u| - N))^{-K}`. -/
theorem exists_integral_weight_mul_sq_norm_mask_le_of_le_abs {s : ℝ} (hs : 0 ≤ s)
    {H : ℝ → ℂ} (hH : ∀ K : ℕ, ∃ C, ∀ t, ‖H t‖ ≤ C * (1 + |t|) ^ (-(K : ℝ))) (K : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ N : ℝ, 0 ≤ N → ∀ m : ℝ → ℂ, (∀ t, ‖m t‖ ≤ 1) →
      (∀ t, N < |t| → m t = 0) → ∀ u, N ≤ |u| →
        ∫ t, (1 + t ^ 2) ^ (s / 2) * ‖m t‖ ^ 2 * ‖H (t - u)‖ ^ 2 ≤
          C * (1 + N ^ 2) ^ (s / 2) * N * (1 + (|u| - N)) ^ (-(K : ℝ)) := by
  obtain ⟨C₀, hC₀, hH₂⟩ := exists_sq_norm_le_of_decay hH K
  refine ⟨2 * C₀, by positivity, fun N hN m hm hm0 u hu ↦ ?_⟩
  have hD : 0 ≤ (1 + (|u| - N)) ^ (-(K : ℝ)) := Real.rpow_nonneg (by linarith) _
  set c := (1 + N ^ 2) ^ (s / 2) * C₀ * (1 + (|u| - N)) ^ (-(K : ℝ)) with hc_def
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
    have hH' : ‖H (t - u)‖ ^ 2 ≤ C₀ * (1 + (|u| - N)) ^ (-(K : ℝ)) :=
      (hH₂ _).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith)
          (by simp only [Left.neg_nonpos_iff, Nat.cast_nonneg])) hC₀)
    calc (1 + t ^ 2) ^ (s / 2) * ‖m t‖ ^ 2 * ‖H (t - u)‖ ^ 2
        ≤ (1 + N ^ 2) ^ (s / 2) * 1 * (C₀ * (1 + (|u| - N)) ^ (-(K : ℝ))) :=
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

end MaskedTranslateEnergy

end RiemannMasullo
