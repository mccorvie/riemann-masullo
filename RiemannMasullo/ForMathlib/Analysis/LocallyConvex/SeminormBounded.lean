module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.LocallyConvex.Bounded

/-!
# Continuous seminorms on von Neumann bounded sets

A continuous seminorm is bounded on every von Neumann bounded set. It is used for the uniformity
on bounded sets of tests in Theorem 7.1.2.3 (#7279).
-/

@[expose] public section

namespace RiemannMasullo

/-- A continuous seminorm is bounded on every von Neumann bounded set. -/
theorem seminorm_exists_bound_of_isVonNBounded {E : Type*} [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] (q : Seminorm ℂ E) (hq : Continuous q) {B : Set E}
    (hB : Bornology.IsVonNBounded ℂ B) : ∃ C : ℝ, ∀ f ∈ B, q f ≤ C := by
  obtain ⟨r, hr, hball⟩ := (hB (q.ball_mem_nhds hq one_pos)).exists_pos
  have hr' : ((r : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have h := hball ((r : ℝ) : ℂ) (by rw [Complex.norm_real, Real.norm_of_nonneg hr.le])
  rw [Seminorm.smul_ball_zero hr'] at h
  exact ⟨‖((r : ℝ) : ℂ)‖ * 1, fun f hf ↦ ((Seminorm.mem_ball_zero (p := q)).mp (h hf)).le⟩

end RiemannMasullo
