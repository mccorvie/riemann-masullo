module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

open Filter
open scoped Topology

/-- Binomial averages with arbitrary starting indices recover the mass at one. -/
theorem RiemannMasullo.binomial_alias {ι : Type*} (a z : ι → ℂ)
    (ha : Summable (fun i => ‖a i‖)) (hz : ∀ i, ‖z i‖ ≤ 1)
    (start : ℕ → ℕ) :
    Tendsto (fun n : ℕ => (∑ j ∈ Finset.range (n + 1), (n.choose j : ℂ) *
      ∑' i, a i * z i ^ (start n + j)) / 2 ^ n)
      atTop (𝓝 (∑' i, if z i = 1 then a i else 0)) := by
  let p (i : ι) := (1 + z i) / 2
  have row (i : ι) (k : ℕ) : ‖a i * z i ^ k‖ ≤ ‖a i‖ := by
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (hz i))
  have hs (k : ℕ) : Summable (fun i => a i * z i ^ k) :=
    ha.of_norm_bounded fun i => row i k
  suffices lim : Tendsto (fun n : ℕ => ∑' i, a i * z i ^ start n * p i ^ n)
      atTop (𝓝 (∑' i, if z i = 1 then a i else 0)) by
    refine lim.congr fun n => ?_
    simp_rw [← tsum_mul_left]
    rw [← Summable.tsum_finsetSum (fun j _ => (hs (start n + j)).mul_left
      (n.choose j : ℂ)), ← tsum_div_const]
    refine tsum_congr fun i => ?_
    simp [p, div_pow, ← mul_div_assoc, add_comm (1 : ℂ) (z i), add_pow,
      pow_add, Finset.mul_sum, mul_assoc, mul_comm, mul_left_comm]
  have strict (i : ι) (h : z i ≠ 1) : ‖p i‖ < 1 := by
    have e : ‖1 + z i‖ ^ 2 + ‖z i - 1‖ ^ 2 = 2 + 2 * ‖z i‖ ^ 2 := by
      simp [Complex.sq_norm, Complex.normSq_apply]
      ring
    change ‖(1 + z i) / 2‖ < 1
    rw [norm_div, Complex.norm_two]
    nlinarith [sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h)),
      pow_le_one₀ (n := 2) (norm_nonneg _) (hz i), sq_nonneg (‖1 + z i‖ - 2)]
  have bound (n : ℕ) (i : ι) :
      ‖a i * z i ^ start n * p i ^ n‖ ≤ ‖a i‖ * ‖p i‖ ^ n := by
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_right (row i _) (pow_nonneg (norm_nonneg _) _)
  apply tendsto_tsum_of_dominated_convergence ha
  · intro i
    by_cases h : z i = 1
    · simp [p, h, one_add_one_eq_two]
    · rw [ite_eq_right h]
      apply squeeze_zero_norm (fun n => bound n i)
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (norm_nonneg _) (strict i h)).const_mul ‖a i‖
  · apply Eventually.of_forall
    intro n i
    have hp : ‖p i‖ ≤ 1 := by
      by_cases h : z i = 1
      · norm_num [p, h]
      · exact (strict i h).le
    exact (bound n i).trans
      (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hp))

#print axioms RiemannMasullo.binomial_alias
