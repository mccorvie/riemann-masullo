module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Coefficients and signed observations of one reflected prime boundary

For a real parameter `0 ≤ a < 1`, the bilateral shift coefficients are
`−a` at index `−1` and `(1 − a²) aⁿ` at each index `n ≥ 0`.
The formulas below sum their autocorrelations and the diagonal boundary
displacement. The final matrix identity retains both off-diagonal
observations of the signed rank-two fiber block.
-/

public section

namespace Masullo.PrimeBoundary

/-- Coefficient of a nonnegative shift in the rational one-prime factor. -/
def tail (a : ℝ) (n : ℕ) : ℝ := (1 - a ^ 2) * a ^ n

private theorem sq_lt_one {a : ℝ} (ha : 0 ≤ a) (h : a < 1) : a ^ 2 < 1 := by
  nlinarith [mul_pos (sub_pos.mpr h) (show 0 < 1 + a by linarith)]

/-- The nonnegative-shift part of the autocorrelation at lag `j`. -/
theorem hasSum_tail_autocorrelation {a : ℝ} (ha : 0 ≤ a) (h : a < 1) (j : ℕ) :
    HasSum (fun n : ℕ ↦ tail a n * tail a (n + j)) (tail a j) := by
  have hr := sq_lt_one ha h
  have hn : 1 - a ^ 2 ≠ 0 := ne_of_gt (sub_pos.mpr hr)
  have hg := (hasSum_geometric_of_lt_one (sq_nonneg a) hr).mul_left
    ((1 - a ^ 2) ^ 2 * a ^ j)
  convert hg using 1
  · funext n
    rw [show (a ^ 2) ^ n = (a ^ n) ^ 2 by rw [← pow_mul, Nat.mul_comm 2 n, pow_mul]]
    simp only [tail, pow_add]
    ring
  · unfold tail
    field_simp

/-- At lag zero the total squared coefficient mass, including index `−1`, is one. -/
theorem autocorrelation_zero {a : ℝ} (ha : 0 ≤ a) (h : a < 1) :
    (-a) ^ 2 + (∑' n : ℕ, tail a n * tail a n) = 1 := by
  have hg := (hasSum_tail_autocorrelation ha h 0).tsum_eq
  simp only [Nat.add_zero] at hg
  rw [hg]
  simp [tail]

/-- At any strictly positive lag the exceptional shift cancels the entire tail. -/
theorem autocorrelation_succ {a : ℝ} (ha : 0 ≤ a) (h : a < 1) (j : ℕ) :
    (-a) * tail a j + (∑' n : ℕ, tail a n * tail a (n + (j + 1))) = 0 := by
  rw [(hasSum_tail_autocorrelation ha h (j + 1)).tsum_eq]
  simp only [tail, pow_succ]
  ring

/-- The positive diagonal displacement mass is `a²`, equal to the loss
from the exceptional shift at index `−1`. -/
theorem hasSum_positive_displacement {a : ℝ} (ha : 0 ≤ a) (h : a < 1) :
    HasSum (fun n : ℕ ↦ (n : ℝ) * (tail a n) ^ 2) (a ^ 2) := by
  have hr := sq_lt_one ha h
  have hn : 1 - a ^ 2 ≠ 0 := ne_of_gt (sub_pos.mpr hr)
  have habs : ‖a ^ 2‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg a)] using hr
  have hg := (hasSum_coe_mul_geometric_of_norm_lt_one habs).mul_left ((1 - a ^ 2) ^ 2)
  convert hg using 1
  · funext n
    rw [show (a ^ 2) ^ n = (a ^ n) ^ 2 by rw [← pow_mul, Nat.mul_comm 2 n, pow_mul]]
    unfold tail
    ring
  · field_simp

/-- The first moment of the lagged autocorrelation equals exactly the prime
power coefficient. The first term is the exceptional shift at index `−1`;
the identity is the coefficient cancellation in the unrestricted boundary
trace against a translated convolution test. -/
theorem signed_lag_displacement {a : ℝ} (ha : 0 ≤ a) (h : a < 1) (j : ℕ) :
    (-1 : ℝ) * (-a) * tail a j +
      (∑' n : ℕ, (n : ℝ) * tail a n * tail a (n + (j + 1))) = a ^ (j + 1) := by
  have ht : HasSum (fun n : ℕ ↦ (n : ℝ) * tail a n * tail a (n + (j + 1)))
      (a ^ 2 * a ^ (j + 1)) := by
    convert (hasSum_positive_displacement ha h).mul_right (a ^ (j + 1)) using 1
    funext n
    simp only [tail, pow_add]
    ring
  rw [ht.tsum_eq]
  simp only [tail, pow_succ]
  ring

/-- The signed trace against a general two-by-two observation. In the real
fiber basis `a=p⁻¹ᐟ²` and `b=√(1−a²)`. The formula also allows complex
observers, with these parameters embedded in their coefficient ring. -/
theorem signed_block_trace {R : Type*} [CommRing R] (a b : R)
    (A : Matrix (Fin 2) (Fin 2) R) :
    Matrix.trace (A * !![-(a ^ 2), a * b; a * b, a ^ 2]) =
      a ^ 2 * (A 1 1 - A 0 0) + a * b * (A 0 1 + A 1 0) := by
  simp [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  ring

end Masullo.PrimeBoundary

#print axioms Masullo.PrimeBoundary.hasSum_tail_autocorrelation
#print axioms Masullo.PrimeBoundary.autocorrelation_zero
#print axioms Masullo.PrimeBoundary.autocorrelation_succ
#print axioms Masullo.PrimeBoundary.hasSum_positive_displacement
#print axioms Masullo.PrimeBoundary.signed_lag_displacement
#print axioms Masullo.PrimeBoundary.signed_block_trace
