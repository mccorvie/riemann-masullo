module

public import Mathlib.NumberTheory.Primorial
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Two finite steps in the rational cutoff comparison

The primorial removes every integer shell strictly between one and its prime
bound (including the upper endpoint). The second estimate balances the loss of
a mollified observation against the error in approximating the original output.
-/

public section

namespace Masullo.CutoffReturn

/-- The primorial sieve leaves no nontrivial shell up to its cutoff. -/
theorem no_coprime_shell {n Y : ℕ} (hn : 1 < n) (hY : n ≤ Y) :
    ¬ n.Coprime (primorial Y) := by
  have hp := Nat.minFac_prime (Nat.ne_of_gt hn)
  have hle := (Nat.minFac_le (Nat.zero_lt_of_lt hn)).trans hY
  exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt (Nat.minFac_dvd n)
    (hp.dvd_primorial_iff.mpr hle)

/-- Any finite weighted seam sum supported on removed shells vanishes. -/
theorem sum_coprime_seam {E : Type*} [AddCommMonoid E] (I : Finset ℕ) (Y : ℕ)
    (g : ℕ → E) (hsupp : ∀ n ∈ I, g n ≠ 0 → 1 < n ∧ n ≤ Y) :
    ∑ n ∈ I.filter (fun n => n.Coprime (primorial Y)), g n = 0 := by
  apply Finset.sum_eq_zero
  intro n hn
  obtain ⟨hI, hcop⟩ := Finset.mem_filter.mp hn
  by_contra hne
  obtain ⟨hlo, hhi⟩ := hsupp n hI hne
  exact no_coprime_shell hlo hhi hcop

/-- Balancing an order-K loss against a Hölder error. The remaining exponent
is exact at the chosen logarithmic mollifier scale. -/
theorem two_scale_balance {A B K h d u : ℝ}
    (hu : (K + h) * u = d) (hBA : B ≤ A) :
    Real.exp (A + K * u - d) + Real.exp (B - h * u) ≤
      2 * Real.exp (A - h * u) := by
  have he : A + K * u - d = A - h * u := by
    rw [add_mul] at hu
    linarith
  rw [he, two_mul]
  exact add_le_add le_rfl (Real.exp_le_exp.mpr (sub_le_sub_right hBA (h * u)))

end Masullo.CutoffReturn

#print axioms Masullo.CutoffReturn.no_coprime_shell
#print axioms Masullo.CutoffReturn.sum_coprime_seam
#print axioms Masullo.CutoffReturn.two_scale_balance
