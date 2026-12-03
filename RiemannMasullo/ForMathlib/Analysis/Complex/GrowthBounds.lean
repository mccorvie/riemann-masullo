module

public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.Polynomial

/-!
# Elementary growth bounds for complex functions

Upper and lower bounds for complex polynomials far from the origin, a uniform bound for `r^{-w}`,
and nonnegativity of the order of a bounded meromorphic function. They are used for
Theorem 7.1.2.3 (#7279).
-/

@[expose] public noncomputable section

open Filter Function Set Topology
open scoped BigOperators

namespace RiemannMasullo

/-- A polynomial grows at most like its degree. -/
theorem polynomial_norm_eval_le_of_one_le_norm (P : Polynomial ℂ) {z : ℂ} (hz : 1 ≤ ‖z‖) :
    ‖P.eval z‖ ≤ (∑ i ∈ Finset.range (P.natDegree + 1), ‖P.coeff i‖) * ‖z‖ ^ P.natDegree := by
  rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hz (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))) (norm_nonneg _)

/-- A nonzero complex polynomial is bounded below outside a large disc. -/
theorem polynomial_exists_norm_ge (P : Polynomial ℂ) (hP : P ≠ 0) :
    ∃ R c : ℝ, 0 < c ∧ ∀ w : ℂ, R ≤ ‖w‖ → c ≤ ‖P.eval w‖ := by
  by_cases hd : 0 < P.degree
  · have ht := P.tendsto_norm_atTop hd (l := comap norm atTop) (z := id) tendsto_comap
    obtain ⟨R, hR⟩ :=
      eventually_atTop.mp (eventually_comap.mp (ht.eventually (eventually_ge_atTop 1)))
    exact ⟨R, 1, one_pos, fun w hw ↦ hR ‖w‖ hw w rfl⟩
  · push Not at hd
    have hc : P.coeff 0 ≠ 0 := fun h ↦
      hP (by rw [Polynomial.eq_C_of_degree_le_zero hd, h, map_zero])
    have he (w : ℂ) : P.eval w = P.coeff 0 := by
      conv_lhs => rw [Polynomial.eq_C_of_degree_le_zero hd]
      exact Polynomial.eval_C
    exact ⟨0, ‖P.coeff 0‖, norm_pos_iff.mpr hc, fun w _ ↦ (he w).symm ▸ le_rfl⟩

/-- `|r^{-w}|` is bounded uniformly for `r` in a compact interval of positive reals and
`|Re w| ≤ X`. -/
theorem norm_ofReal_cpow_neg_le {r r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r ∈ Icc r₁ r₂) {w : ℂ}
    {X : ℝ} (hw : |w.re| ≤ X) :
    ‖(r : ℂ) ^ (-w)‖ ≤ Real.exp (X * max |Real.log r₁| |Real.log r₂|) := by
  have hr0 : 0 < r := hr₁.trans_le hr.1
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hr0, Complex.neg_re, Real.rpow_def_of_pos hr0]
  apply Real.exp_le_exp.mpr
  have hlog : |Real.log r| ≤ max |Real.log r₁| |Real.log r₂| :=
    abs_le_max_abs_abs (Real.log_le_log hr₁ hr.1) (Real.log_le_log hr0 hr.2)
  calc Real.log r * -w.re ≤ |Real.log r * -w.re| := le_abs_self _
    _ = |Real.log r| * |w.re| := by rw [abs_mul, abs_neg]
    _ ≤ max |Real.log r₁| |Real.log r₂| * X :=
        mul_le_mul hlog hw (abs_nonneg _) ((abs_nonneg _).trans hlog)
    _ = _ := mul_comm _ _

/-- A meromorphic function bounded on a punctured neighbourhood has nonnegative order. -/
theorem meromorphicOrderAt_nonneg_of_eventually_norm_le {g : ℂ → ℂ} {x : ℂ} {M : ℝ}
    (hb : ∀ᶠ z in 𝓝[≠] x, ‖g z‖ ≤ M) :
    0 ≤ meromorphicOrderAt g x := by
  by_contra hneg
  push Not at hneg
  have ht := tendsto_cobounded_of_meromorphicOrderAt_neg hneg
  rw [← tendsto_norm_atTop_iff_cobounded] at ht
  obtain ⟨z, hz1, hz2⟩ := ((ht.eventually (eventually_gt_atTop M)).and hb).exists
  linarith

end RiemannMasullo
