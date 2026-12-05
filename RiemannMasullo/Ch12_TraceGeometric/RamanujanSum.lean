module

public import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-! # Finite Ramanujan sums for the period-two test decomposition -/

public noncomputable section
open scoped BigOperators
namespace RiemannMasullo.Chapter12

/-- Classical Ramanujan sum `c_q(n) = ∑_{d | gcd(q, n)} d * μ(q / d)`. -/
@[expose] def ramanujanSum (q n : ℕ) : ℤ :=
  ∑ d ∈ Nat.divisors (Nat.gcd q n), (d : ℤ) * (ArithmeticFunction.moebius (q / d) : ℤ)

@[simp]
lemma ramanujanSum_one (n : ℕ) : ramanujanSum 1 n = 1 := by
  unfold ramanujanSum
  simp

end RiemannMasullo.Chapter12
