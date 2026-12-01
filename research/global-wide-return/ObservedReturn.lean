module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Scalar bounds and projection algebra for observed return

Here `x` represents the logarithm of a block height. The log-power loss
is absorbed before optimizing the competition between the decay in height
and the aperture cutoff. The finite-sum estimate uses only nonnegative
majorants, so no sign assumption on the observed trace is needed.
-/

public section

namespace Masullo.ObservedReturn

/-- Tangent-line bound for the loss coming from logarithmic height factors. -/
theorem log_loss_le {x A : ℝ} (hx : 0 < x) (hA : 0 < A) :
    A * Real.log x ≤ x + A * Real.log A - A := by
  have h := Real.log_le_sub_one_of_pos (div_pos hx hA)
  rw [Real.log_div hx.ne' hA.ne'] at h
  have hp := mul_le_mul_of_nonneg_left h hA.le
  have hxdiv : A * (x / A) = x := by field_simp
  linarith only [hp, hxdiv]

/-- Height decay and aperture decay yield a square-root exponential gain. -/
theorem aperture_tradeoff {x T : ℝ} (hx : 0 < x) (hT : 0 ≤ T) :
    2 * Real.sqrt T ≤ x + T / x := by
  have hsq := sq_nonneg (x - Real.sqrt T)
  have hT' := Real.sq_sqrt hT
  have hdiv : T / x * x = T := div_mul_cancel₀ _ hx.ne'
  apply (le_of_mul_le_mul_right _ hx)
  nlinarith only [hsq, hT', hdiv]

/-- A uniform bound with an unused `exp (-b*x)` factor for summation. -/
theorem height_block_envelope {x A T : ℝ} (hx : 0 < x) (hA : 0 < A)
    (hT : 0 ≤ T) (b : ℝ) :
    Real.exp (-(b + 2) * x + A * Real.log x - T / x) ≤
      Real.exp (A * Real.log A - A - 2 * Real.sqrt T) * Real.exp (-b * x) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith only [log_loss_le hx hA, aperture_tradeoff hx hT]

/-- Summing the majorant on any finite family preserves the aperture gain. -/
theorem finite_block_bound {ι : Type*} (S : Finset ι) (x : ι → ℝ)
    {A T : ℝ} (hA : 0 < A) (hT : 0 ≤ T) (b : ℝ)
    (hx : ∀ i ∈ S, 0 < x i) :
    (∑ i ∈ S, Real.exp (-(b + 2) * x i + A * Real.log (x i) - T / x i)) ≤
      Real.exp (A * Real.log A - A - 2 * Real.sqrt T) *
        ∑ i ∈ S, Real.exp (-b * x i) := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun i hi ↦ height_block_envelope (hx i hi) hA hT b)

/-- An action preserving the kernel of an idempotent descends to its range. -/
theorem compression_of_invariant_kernel {E : Type*} [AddCommGroup E]
    (P C : E →+ E) (hP : ∀ x, P (P x) = P x)
    (hker : ∀ x, P x = 0 → P (C x) = 0) :
    P.comp C = (P.comp C).comp P := by
  ext x
  change P (C x) = P (C (P x))
  have hk : P (x - P x) = 0 := by rw [map_sub, hP, sub_self]
  simpa only [map_sub, sub_eq_zero] using hker _ hk

#print axioms log_loss_le
#print axioms aperture_tradeoff
#print axioms height_block_envelope
#print axioms finite_block_bound
#print axioms compression_of_invariant_kernel

end Masullo.ObservedReturn
