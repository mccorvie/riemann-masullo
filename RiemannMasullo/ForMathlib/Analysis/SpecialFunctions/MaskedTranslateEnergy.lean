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

The upper bounds need no measurability of `H` or of the mask: they dominate the integrand by an
explicit integrable function, and the Bochner integral of a non-integrable function is `0`.

On the rates of the plan. The plan gives `O(1/N)`, `O(N^{s+1-K})`, `O(1/√N)` and
`O(N^{s+1/2-K})` for `R1`–`R4`. In `R2` the nearer end of the plateau is only at distance
`√N - 1` from `u ≤ N - √N`, so the leakage gives a column integral `O(N^{s+1-K/2})`, not
`O(N^{s+1-K})`; since `K` is arbitrary this changes nothing, and the lemma chooses `K` itself.
In `R3` bounding both integrands on the interval of length `2√N` gives `O(1/N)`. In `R1` the
vanishing of the rows below `a - M` is essential, and in `R1`, `R3` and `R4` the row bound
`C_r (1 + u²)^{-(s+2)/2}` normalized at `u` is essential; with `C_r (1 + u²)^{-s/2}` only `R2`
goes through.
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

/-- The pointwise form of the crude bound: there is `C₀ ≥ 0` with
`w(t) ‖g t‖² ‖H(t - u)‖² ≤ 2^{s/2} C₀ B² w(u) (1 + (t - u)²)⁻¹` whenever `‖g‖ ≤ B`. -/
private theorem exists_weight_mul_sq_norm_mul_sq_norm_translate_le_pointwise {s : ℝ}
    (hs : 0 ≤ s) {H : ℝ → ℂ} (hH : ∀ K : ℕ, ∃ C, ∀ t, ‖H t‖ ≤ C * (1 + |t|) ^ (-(K : ℝ))) :
    ∃ C₀, 0 ≤ C₀ ∧ ∀ (B : ℝ) (g : ℝ → ℂ), (∀ t, ‖g t‖ ≤ B) → ∀ u t,
      (1 + t ^ 2) ^ (s / 2) * ‖g t‖ ^ 2 * ‖H (t - u)‖ ^ 2 ≤
        2 ^ (s / 2) * C₀ * B ^ 2 * (1 + u ^ 2) ^ (s / 2) * (1 + (t - u) ^ 2)⁻¹ := by
  obtain ⟨C₀, hC₀, hH₂⟩ := exists_sq_norm_le_of_decay hH (⌈s⌉₊ + 2)
  refine ⟨C₀, hC₀, fun B g hg u t ↦ ?_⟩
  have hK' : s + 0 + 2 ≤ ((⌈s⌉₊ + 2 : ℕ) : ℝ) := by
    push_cast
    linarith [Nat.le_ceil s]
  have hk := weight_mul_sq_norm_translate_le hs hH₂ hC₀ le_rfl hK' (t := t) (u := u) le_rfl
    (abs_nonneg (t - u))
  simp only [add_zero, neg_zero, Real.rpow_zero, mul_one] at hk
  have hg2 : ‖g t‖ ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hg t) 2
  calc (1 + t ^ 2) ^ (s / 2) * ‖g t‖ ^ 2 * ‖H (t - u)‖ ^ 2
      = ‖g t‖ ^ 2 * ((1 + t ^ 2) ^ (s / 2) * ‖H (t - u)‖ ^ 2) := by ring
    _ ≤ B ^ 2 * (2 ^ (s / 2) * C₀ * (1 + u ^ 2) ^ (s / 2) * (1 + (t - u) ^ 2)⁻¹) :=
        mul_le_mul hg2 hk (by positivity) (by positivity)
    _ = _ := by ring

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
  obtain ⟨C₀, hC₀, hpt⟩ := exists_weight_mul_sq_norm_mul_sq_norm_translate_le_pointwise hs hH
  refine ⟨2 ^ (s / 2) * C₀ * Real.pi, by positivity, fun B g hg u ↦ ?_⟩
  exact (integral_le_mul_pi_of_le (fun t ↦ by positivity) (hpt B g hg u)).trans
    (le_of_eq (by ring))

/-- The weighted energy of a modulated translate is finite: for `s ≥ 0`, `H` measurable and
rapidly decreasing, and `g` measurable and bounded, `t ↦ (1 + t²)^{s/2} ‖g t‖² ‖H(t - u)‖²` is
integrable for every `u`. -/
theorem integrable_weight_mul_sq_norm_mul_sq_norm_translate {s : ℝ} (hs : 0 ≤ s)
    {H : ℝ → ℂ} (hH : ∀ K : ℕ, ∃ C, ∀ t, ‖H t‖ ≤ C * (1 + |t|) ^ (-(K : ℝ)))
    (hHm : Measurable H) {B : ℝ} {g : ℝ → ℂ} (hgm : Measurable g) (hg : ∀ t, ‖g t‖ ≤ B)
    (u : ℝ) : Integrable fun t ↦ (1 + t ^ 2) ^ (s / 2) * ‖g t‖ ^ 2 * ‖H (t - u)‖ ^ 2 := by
  obtain ⟨C₀, hC₀, hpt⟩ := exists_weight_mul_sq_norm_mul_sq_norm_translate_le_pointwise hs hH
  have hdom : Integrable fun t : ℝ ↦
      2 ^ (s / 2) * C₀ * B ^ 2 * (1 + u ^ 2) ^ (s / 2) * (1 + (t - u) ^ 2)⁻¹ :=
    (integrable_inv_one_add_sq.comp_sub_right u).const_mul _
  have hmeas : Measurable fun t ↦ (1 + t ^ 2) ^ (s / 2) * ‖g t‖ ^ 2 * ‖H (t - u)‖ ^ 2 := by
    fun_prop
  refine hdom.mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun t ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact hpt B g hg u t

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

/-! ### The total column energy -/

/-- An envelope of the energy of a translate inside a mask supported in `[-N, N]`. Let `s ≥ 0`
and `H` rapidly decreasing. There is `A ≥ 0` such that for every `N ≥ 0`, every mask `m` with
`‖m‖ ≤ 1` and `m t = 0` for `|t| > N`, and every `u`,
`∫ (1 + t²)^{s/2} ‖m t‖² ‖H(t - u)‖² dt ≤
A (1 + N²)^{s/2} (1_{[-N, N]}(u) + N ((1 + (u - N)²)⁻¹ + (1 + (u + N)²)⁻¹))`.
The right side is integrable in `u` with integral `A (2 + 2π) N (1 + N²)^{s/2}`; inside `[-N, N]`
it is the crude bound, outside it the exterior bound with `K = 2`. -/
theorem exists_integral_weight_mul_sq_norm_mask_le_envelope {s : ℝ} (hs : 0 ≤ s)
    {H : ℝ → ℂ} (hH : ∀ K : ℕ, ∃ C, ∀ t, ‖H t‖ ≤ C * (1 + |t|) ^ (-(K : ℝ))) :
    ∃ A, 0 ≤ A ∧ ∀ N : ℝ, 0 ≤ N → ∀ m : ℝ → ℂ, (∀ t, ‖m t‖ ≤ 1) →
      (∀ t, N < |t| → m t = 0) → ∀ u,
        ∫ t, (1 + t ^ 2) ^ (s / 2) * ‖m t‖ ^ 2 * ‖H (t - u)‖ ^ 2 ≤
          A * (1 + N ^ 2) ^ (s / 2) * ((Icc (-N) N).indicator (fun _ ↦ 1) u +
            N * ((1 + (u - N) ^ 2)⁻¹ + (1 + (u + N) ^ 2)⁻¹)) := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_integral_weight_mul_sq_norm_mul_sq_norm_translate_le hs hH
  obtain ⟨C₃, hC₃, h₃⟩ := exists_integral_weight_mul_sq_norm_mask_le_of_le_abs hs hH 2
  refine ⟨C₁ + C₃, by positivity, fun N hN m hm hm0 u ↦ ?_⟩
  have hNk : 0 ≤ N * ((1 + (u - N) ^ 2)⁻¹ + (1 + (u + N) ^ 2)⁻¹) := by positivity
  by_cases hu : |u| ≤ N
  · have huN : u ^ 2 ≤ N ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg u) hu 2
    have hwu : (1 + u ^ 2) ^ (s / 2) ≤ (1 + N ^ 2) ^ (s / 2) :=
      Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
    rw [indicator_of_mem (abs_le.mp hu)]
    calc _ ≤ C₁ * 1 ^ 2 * (1 + u ^ 2) ^ (s / 2) := h₁ 1 m hm u
      _ ≤ (C₁ + C₃) * (1 + N ^ 2) ^ (s / 2) * 1 := by
          rw [one_pow, mul_one, mul_one]
          exact mul_le_mul (by linarith) hwu (by positivity) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · push Not at hu
    have hE := h₃ N hN m hm hm0 u hu.le
    simp only [Nat.cast_ofNat] at hE
    rw [indicator_of_notMem (fun h ↦ absurd (abs_le.mpr h) (not_le.mpr hu)), zero_add]
    have hy : (1 + (|u| - N)) ^ (-(2 : ℝ)) ≤ (1 + (u - N) ^ 2)⁻¹ + (1 + (u + N) ^ 2)⁻¹ := by
      have hk1 : 0 ≤ (1 + (u - N) ^ 2)⁻¹ := by positivity
      have hk2 : 0 ≤ (1 + (u + N) ^ 2)⁻¹ := by positivity
      rw [Real.rpow_neg (by linarith), Real.rpow_two]
      have h1 : ((1 + (|u| - N)) ^ 2)⁻¹ ≤ (1 + (|u| - N) ^ 2)⁻¹ :=
        inv_anti₀ (by positivity) (by nlinarith)
      have h2 : (1 + (|u| - N) ^ 2)⁻¹ ≤ (1 + (u - N) ^ 2)⁻¹ + (1 + (u + N) ^ 2)⁻¹ := by
        rcases le_or_gt 0 u with hu0 | hu0
        · rw [abs_of_nonneg hu0]
          linarith
        · rw [abs_of_neg hu0, show (-u - N) ^ 2 = (u + N) ^ 2 by ring]
          linarith
      exact h1.trans h2
    calc _ ≤ C₃ * (1 + N ^ 2) ^ (s / 2) * N * (1 + (|u| - N)) ^ (-(2 : ℝ)) := hE
      _ ≤ C₃ * (1 + N ^ 2) ^ (s / 2) * N * ((1 + (u - N) ^ 2)⁻¹ + (1 + (u + N) ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left hy (by positivity)
      _ ≤ _ := by
          have : 0 ≤ (1 + N ^ 2) ^ (s / 2) *
              (N * ((1 + (u - N) ^ 2)⁻¹ + (1 + (u + N) ^ 2)⁻¹)) := by positivity
          nlinarith

/-- The envelope of `exists_integral_weight_mul_sq_norm_mask_le_envelope` is nonnegative. -/
private theorem envelope_nonneg {s A N : ℝ} (hA : 0 ≤ A) (hN : 0 ≤ N) (u : ℝ) :
    0 ≤ A * (1 + N ^ 2) ^ (s / 2) * ((Icc (-N) N).indicator (fun _ ↦ (1 : ℝ)) u +
      N * ((1 + (u - N) ^ 2)⁻¹ + (1 + (u + N) ^ 2)⁻¹)) := by
  have hi : 0 ≤ (Icc (-N) N).indicator (fun _ ↦ (1 : ℝ)) u :=
    indicator_nonneg (fun _ _ ↦ zero_le_one) u
  positivity

/-- The envelope of `exists_integral_weight_mul_sq_norm_mask_le_envelope` is integrable, with
integral `A (2 + 2π) N (1 + N²)^{s/2}`. -/
private theorem integrable_envelope_and_integral_eq {s A N : ℝ} (hN : 0 ≤ N) :
    Integrable (fun u ↦ A * (1 + N ^ 2) ^ (s / 2) *
        ((Icc (-N) N).indicator (fun _ ↦ (1 : ℝ)) u +
          N * ((1 + (u - N) ^ 2)⁻¹ + (1 + (u + N) ^ 2)⁻¹))) ∧
      ∫ u, A * (1 + N ^ 2) ^ (s / 2) * ((Icc (-N) N).indicator (fun _ ↦ (1 : ℝ)) u +
          N * ((1 + (u - N) ^ 2)⁻¹ + (1 + (u + N) ^ 2)⁻¹)) =
        A * (2 + 2 * Real.pi) * N * (1 + N ^ 2) ^ (s / 2) := by
  have hi : Integrable ((Icc (-N) N).indicator fun _ : ℝ ↦ (1 : ℝ)) :=
    (integrableOn_const measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc
  have h1 : Integrable fun u : ℝ ↦ (1 + (u - N) ^ 2)⁻¹ :=
    integrable_inv_one_add_sq.comp_sub_right N
  have h2 : Integrable fun u : ℝ ↦ (1 + (u + N) ^ 2)⁻¹ :=
    integrable_inv_one_add_sq.comp_add_right N
  have h12 : Integrable fun u : ℝ ↦ N * ((1 + (u - N) ^ 2)⁻¹ + (1 + (u + N) ^ 2)⁻¹) :=
    (h1.add h2).const_mul N
  refine ⟨(hi.add h12).const_mul _, ?_⟩
  rw [integral_const_mul, integral_add hi h12, integral_const_mul, integral_add h1 h2,
    integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc_of_le (by linarith),
    smul_eq_mul, integral_sub_right_eq_self (fun u : ℝ ↦ (1 + u ^ 2)⁻¹) N,
    integral_add_right_eq_self (fun u : ℝ ↦ (1 + u ^ 2)⁻¹) N, integral_univ_inv_one_add_sq]
  ring

/-- The set integral of a function bounded on `S` by the energy inside a mask supported in
`[-N, N]` is at most `A N (1 + N²)^{s/2}`. -/
private theorem exists_setIntegral_le_of_le_maskedEnergy {s : ℝ} (hs : 0 ≤ s)
    {H : ℝ → ℂ} (hH : ∀ K : ℕ, ∃ C, ∀ t, ‖H t‖ ≤ C * (1 + |t|) ^ (-(K : ℝ))) :
    ∃ A, 0 ≤ A ∧ ∀ N : ℝ, 0 ≤ N → ∀ m : ℝ → ℂ, (∀ t, ‖m t‖ ≤ 1) →
      (∀ t, N < |t| → m t = 0) → ∀ S : Set ℝ, MeasurableSet S → ∀ f : ℝ → ℝ,
        (∀ u ∈ S, 0 ≤ f u ∧ f u ≤ ∫ t, (1 + t ^ 2) ^ (s / 2) * ‖m t‖ ^ 2 * ‖H (t - u)‖ ^ 2) →
          ∫ u in S, f u ≤ A * N * (1 + N ^ 2) ^ (s / 2) := by
  obtain ⟨A, hA, hE⟩ := exists_integral_weight_mul_sq_norm_mask_le_envelope hs hH
  refine ⟨A * (2 + 2 * Real.pi), by positivity, fun N hN m hm hm0 S hS f hf ↦ ?_⟩
  obtain ⟨hint, heq⟩ := integrable_envelope_and_integral_eq (s := s) (A := A) hN
  calc ∫ u in S, f u ≤ ∫ u, A * (1 + N ^ 2) ^ (s / 2) *
        ((Icc (-N) N).indicator (fun _ ↦ (1 : ℝ)) u +
          N * ((1 + (u - N) ^ 2)⁻¹ + (1 + (u + N) ^ 2)⁻¹)) :=
        (integral_mono_of_nonneg (ae_restrict_of_forall_mem hS fun u hu ↦ (hf u hu).1)
          hint.integrableOn (ae_restrict_of_forall_mem hS fun u hu ↦
            (hf u hu).2.trans (hE N hN m hm hm0 u))).trans
          (setIntegral_le_integral hint (Eventually.of_forall (envelope_nonneg hA hN)))
    _ = _ := by rw [heq]

/-- The total column energy. Let `s ≥ 0` and `H` rapidly decreasing. There is `A ≥ 0` such that
for every `N ≥ 0`, every mask `m` with `‖m‖ ≤ 1` and `m t = 0` for `|t| > N`, and every
measurable `f` with `0 ≤ f u ≤ ∫ (1 + t²)^{s/2} ‖m t‖² ‖H(t - u)‖² dt` for all `u`, `f` is
integrable and `∫ f ≤ A N (1 + N²)^{s/2}`. With `f u` the squared norm of the column at `u`,
this gives the Hilbert–Schmidt hypothesis of `hilbertSchmidt_analysisOperator` on every set of
centres. -/
theorem exists_integrable_and_integral_le_of_le_maskedEnergy {s : ℝ} (hs : 0 ≤ s)
    {H : ℝ → ℂ} (hH : ∀ K : ℕ, ∃ C, ∀ t, ‖H t‖ ≤ C * (1 + |t|) ^ (-(K : ℝ))) :
    ∃ A, 0 ≤ A ∧ ∀ N : ℝ, 0 ≤ N → ∀ m : ℝ → ℂ, (∀ t, ‖m t‖ ≤ 1) →
      (∀ t, N < |t| → m t = 0) → ∀ f : ℝ → ℝ, AEStronglyMeasurable f volume →
        (∀ u, 0 ≤ f u) →
        (∀ u, f u ≤ ∫ t, (1 + t ^ 2) ^ (s / 2) * ‖m t‖ ^ 2 * ‖H (t - u)‖ ^ 2) →
          Integrable f ∧ ∫ u, f u ≤ A * N * (1 + N ^ 2) ^ (s / 2) := by
  obtain ⟨A, hA, hE⟩ := exists_integral_weight_mul_sq_norm_mask_le_envelope hs hH
  refine ⟨A * (2 + 2 * Real.pi), by positivity, fun N hN m hm hm0 f hf hf0 hfE ↦ ?_⟩
  obtain ⟨hint, heq⟩ := integrable_envelope_and_integral_eq (s := s) (A := A) hN
  have hle : ∀ u, f u ≤ A * (1 + N ^ 2) ^ (s / 2) *
      ((Icc (-N) N).indicator (fun _ ↦ (1 : ℝ)) u +
        N * ((1 + (u - N) ^ 2)⁻¹ + (1 + (u + N) ^ 2)⁻¹)) :=
    fun u ↦ (hfE u).trans (hE N hN m hm hm0 u)
  have hfi : Integrable f := hint.mono' hf (Eventually.of_forall fun u ↦ by
    rw [Real.norm_of_nonneg (hf0 u)]
    exact hle u)
  refine ⟨hfi, ?_⟩
  calc ∫ u, f u ≤ _ := integral_mono hfi hint hle
    _ = _ := by rw [heq]

/-- A function dominated on a compact interval by the weighted energy of a modulated translate
is integrable there: for `s ≥ 0`, `H` rapidly decreasing, `‖g‖ ≤ B`, and `f` a.e. strongly
measurable on `[a, b]` with `‖f u‖ ≤ ∫ (1 + t²)^{s/2} ‖g t‖² ‖H(t - u)‖² dt` on `[a, b]`,
`f` is integrable on `[a, b]`. With `g = 1 - m` this applies to the columns of the plateau
region. -/
theorem integrableOn_Icc_of_le_integral_weight_mul_sq_norm_mul_sq_norm_translate {s : ℝ}
    (hs : 0 ≤ s) {H : ℝ → ℂ} (hH : ∀ K : ℕ, ∃ C, ∀ t, ‖H t‖ ≤ C * (1 + |t|) ^ (-(K : ℝ)))
    {B : ℝ} {g : ℝ → ℂ} (hg : ∀ t, ‖g t‖ ≤ B) {a b : ℝ} {f : ℝ → ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (Icc a b)))
    (hfE : ∀ u ∈ Icc a b,
      ‖f u‖ ≤ ∫ t, (1 + t ^ 2) ^ (s / 2) * ‖g t‖ ^ 2 * ‖H (t - u)‖ ^ 2) :
    IntegrableOn f (Icc a b) := by
  obtain ⟨C, hC, h⟩ := exists_integral_weight_mul_sq_norm_mul_sq_norm_translate_le hs hH
  refine IntegrableOn.of_bound measure_Icc_lt_top hf
    (C * B ^ 2 * (1 + (max |a| |b|) ^ 2) ^ (s / 2))
    (ae_restrict_of_forall_mem measurableSet_Icc fun u hu ↦ ?_)
  refine (hfE u hu).trans ((h B g hg u).trans ?_)
  have hu' : |u| ≤ max |a| |b| := abs_le_max_abs_abs hu.1 hu.2
  have hu2 : u ^ 2 ≤ (max |a| |b|) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg u) hu' 2
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)) (by positivity)

/-! ### Region integrals -/

/-- Comparison of set integrals: `∫_S f ≤ ∫_T g` when `S ⊆ T`, `0 ≤ f ≤ g` on `S`, `g ≥ 0` on
`T` and `g` is integrable on `T`. -/
theorem setIntegral_le_setIntegral_of_subset_of_le {S T : Set ℝ} (hS : MeasurableSet S)
    (hT : MeasurableSet T) (hST : S ⊆ T) {f g : ℝ → ℝ} (hg : IntegrableOn g T)
    (hf0 : ∀ u ∈ S, 0 ≤ f u) (hfg : ∀ u ∈ S, f u ≤ g u) (hg0 : ∀ u ∈ T, 0 ≤ g u) :
    ∫ u in S, f u ≤ ∫ u in T, g u :=
  (integral_mono_of_nonneg (ae_restrict_of_forall_mem hS hf0) (hg.mono_set hST)
    (ae_restrict_of_forall_mem hS hfg)).trans
    (setIntegral_mono_set hg (ae_restrict_of_forall_mem hT hg0)
      (Eventually.of_forall fun _ hu ↦ hST hu))

/-- Comparison of a set integral with a whole integral: `∫_S f ≤ ∫ g` when `0 ≤ f ≤ g` on `S`
and `g ≥ 0` is integrable. -/
theorem setIntegral_le_integral_of_le_of_nonneg {S : Set ℝ} (hS : MeasurableSet S)
    {f g : ℝ → ℝ} (hg : Integrable g) (hf0 : ∀ u ∈ S, 0 ≤ f u) (hfg : ∀ u ∈ S, f u ≤ g u)
    (hg0 : ∀ u, 0 ≤ g u) : ∫ u in S, f u ≤ ∫ u, g u :=
  (integral_mono_of_nonneg (ae_restrict_of_forall_mem hS hf0) hg.integrableOn
    (ae_restrict_of_forall_mem hS hfg)).trans
    (setIntegral_le_integral hg (Eventually.of_forall hg0))

/-- The integral of a nonnegative constant over `[a, b]` is at most `L c` when `b - a ≤ L`. -/
theorem setIntegral_Icc_const_le_mul_of_sub_le {a b c L : ℝ} (hc : 0 ≤ c) (hL : b - a ≤ L)
    (hL0 : 0 ≤ L) : ∫ _ in Icc a b, c ≤ L * c := by
  rw [setIntegral_const, Real.volume_real_Icc, smul_eq_mul]
  exact mul_le_mul_of_nonneg_right (max_le hL hL0) hc

/-- `x^{s/2} y^{-(s+2)/2} ≤ c^{s/2} y⁻¹` when `0 ≤ x ≤ c y`. -/
theorem rpow_mul_rpow_neg_le_rpow_mul_inv {s x y c : ℝ} (hs : 0 ≤ s) (hx : 0 ≤ x) (hy : 0 < y)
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

/-- If `0 ≤ X i` and `X i Y i ≤ c / N i` eventually, and `N i → ∞`, then `√(X i) √(Y i) → 0`. -/
theorem tendsto_sqrt_mul_sqrt_of_mul_le_div {ι : Type*} {l : Filter ι} {N : ι → ℝ}
    (hN : Tendsto N l atTop) {X Y : ι → ℝ} (c : ℝ) (hX : ∀ᶠ i in l, 0 ≤ X i)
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

/-- The scalar estimate of the edge region `R3 = [N - √N, N + √N]`: for `N ≥ 4`, columns bounded
by `C₁ (1 + u²)^{s/2}` and rows bounded by `C_r (1 + u²)^{-(s+2)/2}` on `S ⊆ R3`,
`(∫_S col) (∫_S row) ≤ 16 · 16^{s/2} C₁ C_r / N`. -/
private theorem edgeRegion_mul_le {s : ℝ} (hs : 0 ≤ s) {C₁ Cr N : ℝ} (hC₁ : 0 ≤ C₁)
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
private theorem upperRegion_mul_le {s : ℝ} (hs : 0 ≤ s) {C₃ Cr N : ℝ} (hC₃ : 0 ≤ C₃)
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
    have hk := one_add_sq_rpow_mul_rpow_neg_le (s := 0) (K := 4) (K' := 6) le_rfl (by norm_num)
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
private theorem plateauRegion_bounds {M N u : ℝ} (hN : 16 + 4 * |M| ≤ N)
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
private theorem plateauRegion_mul_le {s : ℝ} (hs : 0 ≤ s) {C₂ Cr M N : ℝ} {k₀ : ℕ}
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
    obtain ⟨hu1, hd1, hd2⟩ := plateauRegion_bounds hN (hS hu)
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
private theorem lowerRegion_mul_le {s : ℝ} (hs : 0 ≤ s) {A Cr M N : ℝ} (hA : 0 ≤ A)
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

/-! ### The four regions -/

/-- The lower region `R1 = (-∞, a + M + 1]`, `a = -N/2`, of the projection-defect trace bound.
Let `s ≥ 0`, `H` rapidly decreasing, `M ≥ 0`, and let `N i → ∞` along `l`. Let `m i` be masks with
`‖m i‖ ≤ 1` and `m i t = 0` for `|t| > N i`, and let `S i ⊆ (-∞, -N i/2 + M + 1]` be measurable.
Suppose that on `S i` the column energies satisfy
`0 ≤ col i u ≤ ∫ (1 + t²)^{s/2} ‖m i t‖² ‖H(t - u)‖² dt`, the row energies satisfy
`0 ≤ row i u ≤ C_r (1 + u²)^{-(s+2)/2}`, and the rows vanish for `u < -N i/2 - M`. Then
`√(∫_{S i} col i) √(∫_{S i} row i) → 0`.

The product of the two integrals is `O(1/N)`: the whole column energy is `O(N (1 + N²)^{s/2})`
(`exists_integrable_and_integral_le_of_le_maskedEnergy`), while the rows live on
`[a - M, a + M + 1]`, where `|u| ≥ N/4` and the row bound is `O((1 + N²)^{-(s+2)/2})`. Without the
vanishing of the rows below `a - M` the product would only be bounded. The form `√ · √` is the
form of one summand of `norm_hilbertTrace_projectionDefect_le_sum_factors` once its
Hilbert–Schmidt sums are written as integrals over the centres with
`hilbertSchmidt_analysisOperator`. -/
theorem tendsto_sqrt_setIntegral_mul_sqrt_setIntegral_lowerRegion {s : ℝ} (hs : 0 ≤ s)
    {H : ℝ → ℂ} (hH : ∀ K : ℕ, ∃ C, ∀ t, ‖H t‖ ≤ C * (1 + |t|) ^ (-(K : ℝ)))
    {ι : Type*} {l : Filter ι} {N : ι → ℝ} (hN : Tendsto N l atTop) {m : ι → ℝ → ℂ}
    (hm : ∀ᶠ i in l, ∀ t, ‖m i t‖ ≤ 1) (hm0 : ∀ᶠ i in l, ∀ t, N i < |t| → m i t = 0)
    {M : ℝ} (hM : 0 ≤ M) {S : ι → Set ℝ} (hSm : ∀ i, MeasurableSet (S i))
    (hS : ∀ᶠ i in l, S i ⊆ Iic (-(N i / 2) + M + 1)) {col row : ι → ℝ → ℝ} {Cr : ℝ}
    (hcol : ∀ᶠ i in l, ∀ u ∈ S i, 0 ≤ col i u ∧
      col i u ≤ ∫ t, (1 + t ^ 2) ^ (s / 2) * ‖m i t‖ ^ 2 * ‖H (t - u)‖ ^ 2)
    (hrow : ∀ᶠ i in l, ∀ u ∈ S i, 0 ≤ row i u ∧ row i u ≤ Cr * (1 + u ^ 2) ^ (-(s + 2) / 2))
    (hrow0 : ∀ᶠ i in l, ∀ u ∈ S i, u < -(N i / 2) - M → row i u = 0) :
    Tendsto (fun i ↦ √(∫ u in S i, col i u) * √(∫ u in S i, row i u)) l (𝓝 0) := by
  obtain ⟨A, hA, hTot⟩ := exists_setIntegral_le_of_le_maskedEnergy hs hH
  refine tendsto_sqrt_mul_sqrt_of_mul_le_div hN
    (16 * 16 ^ (s / 2) * (2 * M + 1) * A * max Cr 0) ?_ ?_
  · filter_upwards [hcol] with i hi using setIntegral_nonneg (hSm i) fun u hu ↦ (hi u hu).1
  · filter_upwards [hm, hm0, hS, hcol, hrow, hrow0, hN.eventually_ge_atTop (4 * M + 4)]
      with i hmi hm0i hSi hcoli hrowi hrow0i hNi
    refine lowerRegion_mul_le hs hA (le_max_right _ _) hM hNi (hSm i) hSi
      (hTot (N i) (by linarith) (m i) hmi hm0i (S i) (hSm i) (col i) hcoli)
      (fun u hu ↦ ⟨(hrowi u hu).1, (hrowi u hu).2.trans ?_⟩) hrow0i
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

/-- The plateau region `R2 = [a + M + 1, N - √N]`, `a = -N/2`, of the projection-defect trace
bound, for bounded rows. Let `s ≥ 0`, `H` rapidly decreasing, `M` real, and let `N i → ∞` along
`l`. Let `m i` be masks with `‖m i‖ ≤ 1` and `m i t = 1` for `|t| ≤ N i - 1`, and let
`S i ⊆ [-N i/2 + M + 1, N i - √(N i)]` be measurable. Suppose that on `S i` the column energies
satisfy `0 ≤ col i u ≤ ∫ (1 + t²)^{s/2} ‖1 - m i t‖² ‖H(t - u)‖² dt` (the column minus its
band approximant `τ_u H`) and the row energies satisfy `0 ≤ row i u ≤ C_r`. Then
`√(∫_{S i} col i) √(∫_{S i} row i) → 0`.

On the region `|u| ≤ N - 1` and both ends of the plateau are at distance at least `√N - 1`, so
the plateau leakage with `K = 2 (2 ⌈s/2⌉ + 3)` makes the columns `O(N^{-K/2} (1 + N²)^{s/2})`;
over a region of length at most `2N` the product of the two integrals is `O(1/N)`. Either row bound
`C_r (1 + u²)^{-s/2}` or `C_r (1 + u²)^{-(s+2)/2}` implies boundedness (for the second, see
`tendsto_sqrt_setIntegral_mul_sqrt_setIntegral_plateauRegion`). -/
theorem tendsto_sqrt_setIntegral_mul_sqrt_setIntegral_plateauRegion_of_le_const {s : ℝ}
    (hs : 0 ≤ s) {H : ℝ → ℂ} (hH : ∀ K : ℕ, ∃ C, ∀ t, ‖H t‖ ≤ C * (1 + |t|) ^ (-(K : ℝ)))
    {ι : Type*} {l : Filter ι} {N : ι → ℝ} (hN : Tendsto N l atTop) {m : ι → ℝ → ℂ}
    (hm : ∀ᶠ i in l, ∀ t, ‖m i t‖ ≤ 1) (hm1 : ∀ᶠ i in l, ∀ t, |t| ≤ N i - 1 → m i t = 1)
    (M : ℝ) {S : ι → Set ℝ} (hSm : ∀ i, MeasurableSet (S i))
    (hS : ∀ᶠ i in l, S i ⊆ Icc (-(N i / 2) + M + 1) (N i - √(N i))) {col row : ι → ℝ → ℝ}
    {Cr : ℝ}
    (hcol : ∀ᶠ i in l, ∀ u ∈ S i, 0 ≤ col i u ∧
      col i u ≤ ∫ t, (1 + t ^ 2) ^ (s / 2) * ‖1 - m i t‖ ^ 2 * ‖H (t - u)‖ ^ 2)
    (hrow : ∀ᶠ i in l, ∀ u ∈ S i, 0 ≤ row i u ∧ row i u ≤ Cr) :
    Tendsto (fun i ↦ √(∫ u in S i, col i u) * √(∫ u in S i, row i u)) l (𝓝 0) := by
  obtain ⟨C₂, hC₂, hleak⟩ :=
    exists_integral_weight_mul_sq_norm_one_sub_mask_le hs hH (2 * (2 * ⌈s / 2⌉₊ + 3))
  refine tendsto_sqrt_mul_sqrt_of_mul_le_div hN (8 * 2 ^ ⌈s / 2⌉₊ * C₂ * max Cr 0) ?_ ?_
  · filter_upwards [hcol] with i hi using setIntegral_nonneg (hSm i) fun u hu ↦ (hi u hu).1
  · filter_upwards [hm, hm1, hS, hcol, hrow, hN.eventually_ge_atTop (16 + 4 * |M|)]
      with i hmi hm1i hSi hcoli hrowi hNi
    exact plateauRegion_mul_le hs (Nat.le_ceil _) hC₂ (le_max_right _ _) hNi (hSm i) hSi
      (fun u hu ↦ ⟨(hcoli u hu).1, (hcoli u hu).2.trans
        (hleak (N i) (m i) hmi hm1i u (plateauRegion_bounds hNi (hSi hu)).1)⟩)
      (fun u hu ↦ ⟨(hrowi u hu).1, (hrowi u hu).2.trans (le_max_left _ _)⟩)

/-- The plateau region `R2 = [a + M + 1, N - √N]`, `a = -N/2`, of the projection-defect trace
bound, with the row bound `C_r (1 + u²)^{-(s+2)/2}` of the other regions. The hypotheses and the
conclusion are those of `tendsto_sqrt_setIntegral_mul_sqrt_setIntegral_plateauRegion_of_le_const`,
which only uses that the rows are bounded. -/
theorem tendsto_sqrt_setIntegral_mul_sqrt_setIntegral_plateauRegion {s : ℝ} (hs : 0 ≤ s)
    {H : ℝ → ℂ} (hH : ∀ K : ℕ, ∃ C, ∀ t, ‖H t‖ ≤ C * (1 + |t|) ^ (-(K : ℝ)))
    {ι : Type*} {l : Filter ι} {N : ι → ℝ} (hN : Tendsto N l atTop) {m : ι → ℝ → ℂ}
    (hm : ∀ᶠ i in l, ∀ t, ‖m i t‖ ≤ 1) (hm1 : ∀ᶠ i in l, ∀ t, |t| ≤ N i - 1 → m i t = 1)
    (M : ℝ) {S : ι → Set ℝ} (hSm : ∀ i, MeasurableSet (S i))
    (hS : ∀ᶠ i in l, S i ⊆ Icc (-(N i / 2) + M + 1) (N i - √(N i))) {col row : ι → ℝ → ℝ}
    {Cr : ℝ}
    (hcol : ∀ᶠ i in l, ∀ u ∈ S i, 0 ≤ col i u ∧
      col i u ≤ ∫ t, (1 + t ^ 2) ^ (s / 2) * ‖1 - m i t‖ ^ 2 * ‖H (t - u)‖ ^ 2)
    (hrow : ∀ᶠ i in l, ∀ u ∈ S i, 0 ≤ row i u ∧ row i u ≤ Cr * (1 + u ^ 2) ^ (-(s + 2) / 2)) :
    Tendsto (fun i ↦ √(∫ u in S i, col i u) * √(∫ u in S i, row i u)) l (𝓝 0) := by
  refine tendsto_sqrt_setIntegral_mul_sqrt_setIntegral_plateauRegion_of_le_const hs hH hN hm
    hm1 M hSm hS hcol (Cr := max Cr 0) ?_
  filter_upwards [hrow] with i hi u hu
  refine ⟨(hi u hu).1, (hi u hu).2.trans ?_⟩
  have h1 : (1 + u ^ 2) ^ (-(s + 2) / 2) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith) (by linarith)
  calc Cr * (1 + u ^ 2) ^ (-(s + 2) / 2) ≤ max Cr 0 * (1 + u ^ 2) ^ (-(s + 2) / 2) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    _ ≤ max Cr 0 * 1 := mul_le_mul_of_nonneg_left h1 (le_max_right _ _)
    _ = max Cr 0 := mul_one _

/-- The edge region `R3 = [N - √N, N + √N]` of the projection-defect trace bound. Let `s ≥ 0`,
`H` rapidly decreasing, and let `N i → ∞` along `l`. Let `m i` be masks with `‖m i‖ ≤ 1`, and let
`S i ⊆ [N i - √(N i), N i + √(N i)]` be measurable. Suppose that on `S i` the column energies
satisfy `0 ≤ col i u ≤ ∫ (1 + t²)^{s/2} ‖m i t‖² ‖H(t - u)‖² dt` and the row energies satisfy
`0 ≤ row i u ≤ C_r (1 + u²)^{-(s+2)/2}`. Then `√(∫_{S i} col i) √(∫_{S i} row i) → 0`.

Both integrands are bounded on an interval of length `2√N`, the columns by the crude bound
`O((1 + N²)^{s/2})` and the rows by `O((1 + N²)^{-(s+2)/2})`, so the product of the two integrals
is `O(1/N)`. This is better than the rate `O(1/√N)` of the plan, which bounds the column integral
by the whole column energy. The row bound normalized at `u` is needed here: with
`C_r (1 + u²)^{-s/2}` the product would only be bounded. -/
theorem tendsto_sqrt_setIntegral_mul_sqrt_setIntegral_edgeRegion {s : ℝ} (hs : 0 ≤ s)
    {H : ℝ → ℂ} (hH : ∀ K : ℕ, ∃ C, ∀ t, ‖H t‖ ≤ C * (1 + |t|) ^ (-(K : ℝ)))
    {ι : Type*} {l : Filter ι} {N : ι → ℝ} (hN : Tendsto N l atTop) {m : ι → ℝ → ℂ}
    (hm : ∀ᶠ i in l, ∀ t, ‖m i t‖ ≤ 1) {S : ι → Set ℝ} (hSm : ∀ i, MeasurableSet (S i))
    (hS : ∀ᶠ i in l, S i ⊆ Icc (N i - √(N i)) (N i + √(N i))) {col row : ι → ℝ → ℝ} {Cr : ℝ}
    (hcol : ∀ᶠ i in l, ∀ u ∈ S i, 0 ≤ col i u ∧
      col i u ≤ ∫ t, (1 + t ^ 2) ^ (s / 2) * ‖m i t‖ ^ 2 * ‖H (t - u)‖ ^ 2)
    (hrow : ∀ᶠ i in l, ∀ u ∈ S i, 0 ≤ row i u ∧ row i u ≤ Cr * (1 + u ^ 2) ^ (-(s + 2) / 2)) :
    Tendsto (fun i ↦ √(∫ u in S i, col i u) * √(∫ u in S i, row i u)) l (𝓝 0) := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_integral_weight_mul_sq_norm_mul_sq_norm_translate_le hs hH
  refine tendsto_sqrt_mul_sqrt_of_mul_le_div hN (16 * 16 ^ (s / 2) * C₁ * max Cr 0) ?_ ?_
  · filter_upwards [hcol] with i hi using setIntegral_nonneg (hSm i) fun u hu ↦ (hi u hu).1
  · filter_upwards [hm, hS, hcol, hrow, hN.eventually_ge_atTop 4]
      with i hmi hSi hcoli hrowi hNi
    refine edgeRegion_mul_le hs hC₁ (le_max_right _ _) hNi (hSm i) hSi
      (fun u hu ↦ ⟨(hcoli u hu).1, (hcoli u hu).2.trans ((h₁ 1 (m i) hmi u).trans_eq ?_)⟩)
      (fun u hu ↦ ⟨(hrowi u hu).1, (hrowi u hu).2.trans ?_⟩)
    · ring
    · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

/-- The upper region `R4 = [N + √N, ∞)` of the projection-defect trace bound. Let `s ≥ 0`, `H`
rapidly decreasing, and let `N i → ∞` along `l`. Let `m i` be masks with `‖m i‖ ≤ 1` and
`m i t = 0` for `|t| > N i`, and let `S i ⊆ [N i + √(N i), ∞)` be measurable. Suppose that on
`S i` the column energies satisfy `0 ≤ col i u ≤ ∫ (1 + t²)^{s/2} ‖m i t‖² ‖H(t - u)‖² dt` and
the row energies satisfy `0 ≤ row i u ≤ C_r (1 + u²)^{-(s+2)/2}`. Then
`√(∫_{S i} col i) √(∫_{S i} row i) → 0`.

The exterior bound with `K = 6` gives
`col ≤ C (1 + N²)^{s/2} N (1 + √N)^{-4} (1 + (u - N)²)⁻¹ ≤ C (1 + N²)^{s/2} N⁻¹ (1 + (u - N)²)⁻¹`,
and the rows are at most `C_r (1 + N²)^{-s/2} (1 + u²)⁻¹`, so the product of the two integrals is
at most `π² C C_r / N`. -/
theorem tendsto_sqrt_setIntegral_mul_sqrt_setIntegral_upperRegion {s : ℝ} (hs : 0 ≤ s)
    {H : ℝ → ℂ} (hH : ∀ K : ℕ, ∃ C, ∀ t, ‖H t‖ ≤ C * (1 + |t|) ^ (-(K : ℝ)))
    {ι : Type*} {l : Filter ι} {N : ι → ℝ} (hN : Tendsto N l atTop) {m : ι → ℝ → ℂ}
    (hm : ∀ᶠ i in l, ∀ t, ‖m i t‖ ≤ 1) (hm0 : ∀ᶠ i in l, ∀ t, N i < |t| → m i t = 0)
    {S : ι → Set ℝ} (hSm : ∀ i, MeasurableSet (S i))
    (hS : ∀ᶠ i in l, S i ⊆ Ici (N i + √(N i))) {col row : ι → ℝ → ℝ} {Cr : ℝ}
    (hcol : ∀ᶠ i in l, ∀ u ∈ S i, 0 ≤ col i u ∧
      col i u ≤ ∫ t, (1 + t ^ 2) ^ (s / 2) * ‖m i t‖ ^ 2 * ‖H (t - u)‖ ^ 2)
    (hrow : ∀ᶠ i in l, ∀ u ∈ S i, 0 ≤ row i u ∧ row i u ≤ Cr * (1 + u ^ 2) ^ (-(s + 2) / 2)) :
    Tendsto (fun i ↦ √(∫ u in S i, col i u) * √(∫ u in S i, row i u)) l (𝓝 0) := by
  obtain ⟨C₃, hC₃, h₃⟩ := exists_integral_weight_mul_sq_norm_mask_le_of_le_abs hs hH 6
  refine tendsto_sqrt_mul_sqrt_of_mul_le_div hN (Real.pi ^ 2 * C₃ * max Cr 0) ?_ ?_
  · filter_upwards [hcol] with i hi using setIntegral_nonneg (hSm i) fun u hu ↦ (hi u hu).1
  · filter_upwards [hm, hm0, hS, hcol, hrow, hN.eventually_ge_atTop 1]
      with i hmi hm0i hSi hcoli hrowi hNi
    refine upperRegion_mul_le hs hC₃ (le_max_right _ _) hNi (hSm i) hSi
      (fun u hu ↦ ⟨(hcoli u hu).1, (hcoli u hu).2.trans
        (h₃ (N i) (by linarith) (m i) hmi hm0i u ?_)⟩)
      (fun u hu ↦ ⟨(hrowi u hu).1, (hrowi u hu).2.trans ?_⟩)
    · have hu : N i + √(N i) ≤ u := hSi hu
      have := Real.sqrt_nonneg (N i)
      exact (by linarith : N i ≤ u).trans (le_abs_self u)
    · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

end MaskedTranslateEnergy

end RiemannMasullo
