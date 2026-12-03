module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Smooth trigonometric series

A trigonometric series `Σ_j c_j exp(-i T_j u)` on the real line whose coefficients decay faster
than every power of `|T_j|` is smooth (`contDiff_tsum_cexp`). It is used for the converse of
Theorem 7.1.2.3 (#7279).
-/

@[expose] public noncomputable section

open Filter Function Set Topology
open scoped BigOperators ContDiff

namespace RiemannMasullo

/-- The iterated derivatives of `u ↦ exp (a u)` on the real line. -/
private theorem iteratedDeriv_cexp_mul_ofReal (a : ℂ) (k : ℕ) :
    iteratedDeriv k (fun u : ℝ ↦ Complex.exp (a * u)) =
      fun u : ℝ ↦ a ^ k * Complex.exp (a * (u : ℂ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    funext u
    have h1 : HasDerivAt (fun u : ℝ ↦ a * (u : ℂ)) (a * 1) u :=
      ((hasDerivAt_id u).ofReal_comp).const_mul a
    rw [((h1.cexp).const_mul (a ^ k)).deriv]
    ring

/-- A trigonometric series `Σ_j c_j exp(-i T_j u)` whose coefficients decay faster than every
power of `|T_j|` is smooth on the real line. -/
theorem contDiff_tsum_cexp (c : ℕ → ℂ) (T : ℕ → ℝ)
    (hc : ∀ k : ℕ, Summable fun j ↦ ‖c j‖ * (1 + |T j|) ^ k) :
    ContDiff ℝ ∞ (fun u : ℝ ↦ ∑' j, c j * Complex.exp (-((T j : ℂ) * Complex.I) * u)) := by
  refine contDiff_tsum (v := fun k j ↦ ‖c j‖ * (1 + |T j|) ^ k) (fun j ↦ ?_) (fun k _ ↦ hc k)
    (fun k j u _ ↦ ?_)
  · exact contDiff_const.mul (Complex.contDiff_exp.comp
      (contDiff_const.mul Complex.ofRealCLM.contDiff))
  · rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    have hfun : (fun u : ℝ ↦ c j * Complex.exp (-((T j : ℂ) * Complex.I) * u)) =
        fun u ↦ c j * (fun u : ℝ ↦ Complex.exp (-((T j : ℂ) * Complex.I) * u)) u := rfl
    rw [hfun, iteratedDeriv_const_mul_field, iteratedDeriv_cexp_mul_ofReal]
    rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
    have hre : (-((T j : ℂ) * Complex.I) * (u : ℂ)).re = 0 := by simp
    rw [hre, Real.exp_zero, mul_one]
    gcongr
    linarith

end RiemannMasullo
