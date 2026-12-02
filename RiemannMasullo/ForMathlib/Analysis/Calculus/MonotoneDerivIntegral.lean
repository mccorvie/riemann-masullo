module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Complex.RealDeriv

/-!
# The derivative of a bounded monotone function is integrable

A monotone function `f : ℝ → ℝ` with values in `[m, M]` has an integrable derivative, and
`∫ |f'| ≤ M - m` (`integrable_deriv_of_monotone`, `integral_abs_deriv_le_of_monotone`). No
differentiability is assumed: where `f` is not differentiable, `deriv f` is zero. The proof bounds
`∫_{-n}^{n} f'` by `f n - f (-n)` with `MonotoneOn.intervalIntegral_deriv_mem_uIcc` and lets `n`
tend to infinity. The antitone case follows by negation, and the complex-valued versions
`x ↦ (f x : ℂ)` have the same derivative norms.
-/

@[expose] public section

open MeasureTheory Set Filter

namespace RiemannMasullo

/-- On `[-n, n]` the integral of the derivative of a monotone function `f` with values in
`[m, M]` is at most `M - m`. -/
private theorem intervalIntegral_norm_deriv_le_of_monotone {f : ℝ → ℝ} (hf : Monotone f)
    {m M : ℝ} (hm : ∀ x, m ≤ f x) (hM : ∀ x, f x ≤ M) (n : ℕ) :
    (∫ x in (-(n : ℝ))..(n : ℝ), ‖deriv f x‖) ≤ M - m := by
  have hle : (-(n : ℝ)) ≤ n := by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hmem := (hf.monotoneOn (uIcc (-(n : ℝ)) n)).intervalIntegral_deriv_mem_uIcc
  have hfab : f (-(n : ℝ)) ≤ f n := hf hle
  rw [uIcc_of_le (sub_nonneg.mpr hfab)] at hmem
  have hnorm : (fun x ↦ ‖deriv f x‖) = deriv f := by
    funext x
    rw [Real.norm_eq_abs, abs_of_nonneg hf.deriv_nonneg]
  rw [hnorm]
  linarith [hmem.2, hm (-(n : ℝ)), hM n]

/-- The derivative of a monotone function `f : ℝ → ℝ` with values in `[m, M]` is integrable.
No differentiability is assumed. -/
theorem integrable_deriv_of_monotone {f : ℝ → ℝ} (hf : Monotone f) {m M : ℝ}
    (hm : ∀ x, m ≤ f x) (hM : ∀ x, f x ≤ M) : Integrable (deriv f) := by
  refine integrable_of_intervalIntegral_norm_bounded (l := atTop) (a := fun n : ℕ ↦ -(n : ℝ))
    (b := fun n : ℕ ↦ (n : ℝ)) (M - m) (fun n ↦ ?_) ?_ tendsto_natCast_atTop_atTop
    (Eventually.of_forall (intervalIntegral_norm_deriv_le_of_monotone hf hm hM))
  · exact (hf.monotoneOn _).intervalIntegrable_deriv.1
  · exact tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop

/-- The total variation bound for a bounded monotone function: if `f : ℝ → ℝ` is monotone with
values in `[m, M]`, then `∫ |f'| ≤ M - m`. No differentiability is assumed. -/
theorem integral_abs_deriv_le_of_monotone {f : ℝ → ℝ} (hf : Monotone f) {m M : ℝ}
    (hm : ∀ x, m ≤ f x) (hM : ∀ x, f x ≤ M) : (∫ x, |deriv f x|) ≤ M - m := by
  have hi := (integrable_deriv_of_monotone hf hm hM).norm
  have ht := intervalIntegral_tendsto_integral (μ := volume) (l := atTop)
    (a := fun n : ℕ ↦ -(n : ℝ)) (b := fun n : ℕ ↦ (n : ℝ)) hi
    (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop) tendsto_natCast_atTop_atTop
  have h := le_of_tendsto' ht (intervalIntegral_norm_deriv_le_of_monotone hf hm hM)
  simpa only [Real.norm_eq_abs] using h

/-- The derivative of an antitone function `f : ℝ → ℝ` with values in `[m, M]` is integrable.
No differentiability is assumed. -/
theorem integrable_deriv_of_antitone {f : ℝ → ℝ} (hf : Antitone f) {m M : ℝ}
    (hm : ∀ x, m ≤ f x) (hM : ∀ x, f x ≤ M) : Integrable (deriv f) := by
  have hneg : Monotone (-f) := fun x y hxy ↦ neg_le_neg (hf hxy)
  have h := integrable_deriv_of_monotone hneg (m := -M) (M := -m)
    (fun x ↦ neg_le_neg (hM x)) (fun x ↦ neg_le_neg (hm x))
  rw [deriv.neg'] at h
  simpa using h.neg

/-- The total variation bound for a bounded antitone function: if `f : ℝ → ℝ` is antitone with
values in `[m, M]`, then `∫ |f'| ≤ M - m`. No differentiability is assumed. -/
theorem integral_abs_deriv_le_of_antitone {f : ℝ → ℝ} (hf : Antitone f) {m M : ℝ}
    (hm : ∀ x, m ≤ f x) (hM : ∀ x, f x ≤ M) : (∫ x, |deriv f x|) ≤ M - m := by
  have hneg : Monotone (-f) := fun x y hxy ↦ neg_le_neg (hf hxy)
  have h := integral_abs_deriv_le_of_monotone hneg (m := -M) (M := -m)
    (fun x ↦ neg_le_neg (hM x)) (fun x ↦ neg_le_neg (hm x))
  simp only [deriv.neg', abs_neg] at h
  linarith

/-- The derivative of the complexification `x ↦ (f x : ℂ)` of a real function is the
complexification of the derivative of `f`, at every point. -/
theorem deriv_ofReal_comp (f : ℝ → ℝ) (x : ℝ) :
    deriv (fun y ↦ (f y : ℂ)) x = ((deriv f x : ℝ) : ℂ) := by
  by_cases h : DifferentiableAt ℝ f x
  · exact h.hasDerivAt.ofReal_comp.deriv
  · have hre : (Complex.reCLM ∘ fun y ↦ (f y : ℂ)) = f := by
      funext y
      simp
    have h' : ¬ DifferentiableAt ℝ (fun y ↦ (f y : ℂ)) x := fun h' ↦
      h (hre ▸ Complex.reCLM.differentiableAt.comp x h')
    rw [deriv_zero_of_not_differentiableAt h', deriv_zero_of_not_differentiableAt h,
      Complex.ofReal_zero]

/-- If `f : ℝ → ℝ` is monotone with values in `[0, 1]`, then the derivative of `x ↦ (f x : ℂ)` is
integrable and `∫ ‖(f x : ℂ)'‖ ≤ 1`. No differentiability is assumed. -/
theorem integrable_and_integral_norm_deriv_ofReal_le_one_of_monotone {f : ℝ → ℝ}
    (hf : Monotone f) (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1) :
    Integrable (deriv fun y ↦ (f y : ℂ)) ∧ (∫ x, ‖deriv (fun y ↦ (f y : ℂ)) x‖) ≤ 1 := by
  have hd : deriv (fun y ↦ (f y : ℂ)) = fun x ↦ ((deriv f x : ℝ) : ℂ) :=
    funext (deriv_ofReal_comp f)
  rw [hd]
  refine ⟨(integrable_deriv_of_monotone hf h0 h1).ofReal, ?_⟩
  simpa only [Complex.norm_real, Real.norm_eq_abs, sub_zero] using
    integral_abs_deriv_le_of_monotone hf h0 h1

/-- If `f : ℝ → ℝ` is antitone with values in `[0, 1]`, then the derivative of `x ↦ (f x : ℂ)` is
integrable and `∫ ‖(f x : ℂ)'‖ ≤ 1`. No differentiability is assumed. -/
theorem integrable_and_integral_norm_deriv_ofReal_le_one_of_antitone {f : ℝ → ℝ}
    (hf : Antitone f) (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1) :
    Integrable (deriv fun y ↦ (f y : ℂ)) ∧ (∫ x, ‖deriv (fun y ↦ (f y : ℂ)) x‖) ≤ 1 := by
  have hd : deriv (fun y ↦ (f y : ℂ)) = fun x ↦ ((deriv f x : ℝ) : ℂ) :=
    funext (deriv_ofReal_comp f)
  rw [hd]
  refine ⟨(integrable_deriv_of_antitone hf h0 h1).ofReal, ?_⟩
  simpa only [Complex.norm_real, Real.norm_eq_abs, sub_zero] using
    integral_abs_deriv_le_of_antitone hf h0 h1

end RiemannMasullo
