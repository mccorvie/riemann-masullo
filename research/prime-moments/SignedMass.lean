module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-! Finite signed-mass extraction for the positive quadrature in WindowOscillation. -/

public section
namespace Masullo.SignedMass

/-- A small signed average and a lower bound on total variation force both
one-sided masses. The three arrays may already include the quadrature weights. -/
theorem two_signs_of_variation {ι : Type*} (I : Finset ι)
    (pos neg : ι → ℝ) (signal noise : ℝ)
    (hvar : signal ≤ ∑ i ∈ I, (pos i + neg i))
    (hlow : -noise ≤ ∑ i ∈ I, (pos i - neg i))
    (hhigh : ∑ i ∈ I, (pos i - neg i) ≤ noise) :
    (signal - noise) / 2 ≤ ∑ i ∈ I, pos i ∧
      (signal - noise) / 2 ≤ ∑ i ∈ I, neg i := by
  rw [Finset.sum_add_distrib] at hvar
  rw [Finset.sum_sub_distrib] at hlow hhigh
  constructor <;> linarith

/-- A uniform block bound propagates through a nonnegative kernel envelope. -/
theorem block_envelope {ι : Type*} (I : Finset ι)
    (env mass : ι → ℝ) (b : ℝ)
    (he : ∀ i ∈ I, 0 ≤ env i) (hb : ∀ i ∈ I, mass i ≤ b) :
    ∑ i ∈ I, env i * mass i ≤ (∑ i ∈ I, env i) * b := by
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hb i hi) (he i hi)

end Masullo.SignedMass

#print axioms Masullo.SignedMass.two_signs_of_variation
#print axioms Masullo.SignedMass.block_envelope
