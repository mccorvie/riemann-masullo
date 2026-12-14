module

public import RiemannMasullo.AppD_SchwartzBruhat.Sec3a
public import RiemannMasullo.AppC_LCTVS.Sec4
public import Mathlib.Geometry.Group.WordMetric

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import Mathlib.Analysis.MellinTransform
public import Mathlib.Analysis.Meromorphic.NormalForm
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.MellinInversion
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Integral.Asymptotics
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import RiemannMasullo.AppC_LCTVS.Sec5b
import RiemannMasullo.ForMathlib.Analysis.Calculus.IteratedDeriv.ExponentialWeight
import RiemannMasullo.ForMathlib.Analysis.Complex.PhragmenLindelof
import RiemannMasullo.ForMathlib.Analysis.LocallyConvex.HahnBanach
import RiemannMasullo.ForMathlib.Analysis.MellinTransform
import RiemannMasullo.ForMathlib.Analysis.Complex.VerticalCauchyIntegral
import RiemannMasullo.ForMathlib.Analysis.Complex.RectangleIntegral
import RiemannMasullo.ForMathlib.NumberTheory.Transcendental.Baker.Residue

/-!
# Mellin transforms and asymptotic Cauchy integrals

Masullo, §B.2, p. 719. A Schwartz–Bruhat function on the positive reals is
represented by its real-line Schwartz map in the coordinate `x = log t`.
Other functions on the positive reals are represented by functions on ℝ whose
values outside the positive reals are immaterial.
-/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped Asymptotics ContDiff ENNReal FourierTransform NNReal SchwartzMap Topology

namespace RiemannMasullo

-- Use the scalar instances from the Mellin theory throughout this section.
-- The character-space imports also provide them through the complex C*-algebra.
attribute [-instance] instCommCStarAlgebraComplex

local notation "verticalPoint" =>
  (fun (σ y : ℝ) ↦ (σ : ℂ) + (y : ℂ) * Complex.I)
local notation "verticalTrace" =>
  (fun (Φ : ℂ → ℂ) (σ : ℝ) (y : ℝ) ↦ Φ (verticalPoint σ y))
local notation "atAbsInfty" => (comap abs atTop)
local notation "openStrip" => (fun a b : ℝ ↦ Complex.re ⁻¹' Ioo a b)
local notation "closedStrip" => (fun a b : ℝ ↦ Complex.re ⁻¹' Icc a b)
set_option quotPrecheck false in
local notation "stripWithTop" =>
  (fun (a : ℝ) (b : WithTop ℝ) ↦ {s : ℂ | a < s.re ∧ (s.re : WithTop ℝ) < b})
set_option quotPrecheck false in
local notation "heightBound" =>
  (fun (Φ : ℂ → ℂ) (J : Set ℝ) (N : ℕ) (C : ℝ) ↦
    ∀ σ ∈ J, ∀ y : ℝ, y ≠ 0 → ‖Φ (verticalPoint σ y)‖ ≤ C / |y| ^ N)
set_option quotPrecheck false in
local notation "eventualHeightBound" =>
  (fun (Φ : ℂ → ℂ) (J : Set ℝ) (N : ℕ) ↦
    ∃ C > (0 : ℝ), ∀ᶠ y : ℝ in atAbsInfty, ∀ σ ∈ J,
      ‖Φ (verticalPoint σ y)‖ ≤ C / |y| ^ N)
set_option quotPrecheck false in
local notation "lpTail" =>
  (fun (p : ℝ) (N : ℕ) ↦ ∫ y : ℝ in {y | 1 / 2 ≤ |y|}, 1 / |y| ^ (p * (N : ℝ)))
local notation "logWeight" =>
  (fun (σ x : ℝ) ↦ (Real.exp (σ * x) : ℂ))
local notation "fromLog" => (fun (f : ℝ → ℂ) (t : ℝ) ↦ f (Real.log t))

/-- Paper: §B.2.1, p. 718. The half-plane Hardy condition is holomorphy
and a finite uniform bound on the vertical Lᵖ norms. -/
def MemLeftHardy (Φ : ℂ → ℂ) (b p : ℝ) : Prop :=
  0 < p ∧ DifferentiableOn ℂ Φ (Complex.re ⁻¹' Iio b) ∧
    ∃ C : ℝ≥0, ∀ σ < b, eLpNorm (verticalTrace Φ σ) (ENNReal.ofReal p) volume ≤ C

/-- Paper: §B.2.1, p. 718. At exponent one, the half-plane Hardy bound is
equivalent to a common finite bound on the integrals of the vertical absolute values.
Deviation: Sanity check for the extended-norm formulation. -/
theorem memLeftHardy_one_iff (Φ : ℂ → ℂ) (b : ℝ) :
    MemLeftHardy Φ b 1 ↔ DifferentiableOn ℂ Φ (Complex.re ⁻¹' Iio b) ∧
      ∃ C : ℝ, ∀ σ < b, Complex.VerticalIntegrable Φ σ ∧
        (∫ y : ℝ, ‖Φ (verticalPoint σ y)‖) ≤ C := by
  simp only [MemLeftHardy, zero_lt_one, true_and, ENNReal.ofReal_one,
    Complex.VerticalIntegrable]
  constructor
  · rintro ⟨hΦ, C, hC⟩
    refine ⟨hΦ, C, fun σ hσ ↦ ?_⟩
    have hLp := hC σ hσ
    have hInt : Integrable (verticalTrace Φ σ) :=
      memLp_one_iff_integrable.mp (memLp_iff.mpr (hLp.trans_lt ENNReal.coe_lt_top))
    refine ⟨hInt, ?_⟩
    rw [integral_norm_eq_lintegral_eNorm hInt.aestronglyMeasurable,
      ← eLpNorm_one_eq_lintegral_eNorm hInt.aestronglyMeasurable]
    exact ENNReal.toReal_mono ENNReal.coe_ne_top hLp
  · rintro ⟨hΦ, C, hC⟩
    refine ⟨hΦ, C.toNNReal, fun σ hσ ↦ ?_⟩
    obtain ⟨hInt, hBound⟩ := hC σ hσ
    rw [eLpNorm_one_eq_lintegral_eNorm hInt.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm hInt, ENNReal.ofNNReal_toNNReal]
    exact ENNReal.ofReal_le_ofReal hBound

/-- Paper: Definition B.2.1.1(1), p. 720. Every derivative of the logarithmic
profile decays faster than every exponential as the log coordinate tends to positive infinity. -/
def ForwardSemiExponentialDecay (f : 𝓢(ℝ, ℂ)) : Prop :=
  ∀ (j : ℕ) (A : ℝ), 0 < A →
    (iteratedDeriv j (f : ℝ → ℂ)) =O[atTop] fun x ↦ Real.exp (-A * x)

/-- Paper: Definition B.2.1.1(1), p. 720. Every derivative of the logarithmic
profile decays faster than every exponential as the log coordinate tends to negative infinity. -/
def BackwardSemiExponentialDecay (f : 𝓢(ℝ, ℂ)) : Prop :=
  ∀ (j : ℕ) (A : ℝ), 0 < A →
    (iteratedDeriv j (f : ℝ → ℂ)) =O[atBot] fun x ↦ Real.exp (A * x)

/-- Paper: Definition B.2.1.1(2), p. 720. Exponential decay requires
the two semi-exponential decay conditions on the logarithmic profile. -/
def ExponentialDecay (f : 𝓢(ℝ, ℂ)) : Prop :=
  ForwardSemiExponentialDecay f ∧ BackwardSemiExponentialDecay f

/-- Paper: Definition B.2.1.1, p. 720. The ordinary real Gaussian
satisfies all three decay conditions as a logarithmic profile.
Deviation: Sanity check for the three definitions. -/
theorem exists_gaussian_logProfile_exponentialDecay :
    ∃ f : 𝓢(ℝ, ℂ), (∀ x : ℝ, f x = Real.exp (-(x ^ 2))) ∧
      ForwardSemiExponentialDecay f ∧ BackwardSemiExponentialDecay f ∧
      ExponentialDecay f := by
  let G : ℝ → ℂ := fun x ↦ (Real.exp (-(x ^ 2)) : ℂ)
  -- Differentiating p(x) exp(-x²) replaces p by p' - 2Xp.
  have hderiv (j : ℕ) : ∃ p : Polynomial ℝ,
      iteratedDeriv j G = fun x ↦ (↑(p.eval x * Real.exp (-(x ^ 2))) : ℂ) := by
    induction j with
    | zero => exact ⟨1, by simp [G]⟩
    | succ j ih =>
      obtain ⟨p, hp⟩ := ih
      refine ⟨p.derivative - Polynomial.C 2 * Polynomial.X * p, ?_⟩
      rw [iteratedDeriv_succ, hp]
      funext x
      have hexp : HasDerivAt (fun y : ℝ ↦ Real.exp (-(y ^ 2)))
          (Real.exp (-(x ^ 2)) * -(2 * x)) x := by
        simpa using! (((hasDerivAt_id x).pow 2).neg).exp
      apply (((p.hasDerivAt x).mul hexp).ofReal_comp.deriv).trans
      congr 1
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      ring
  -- A Gaussian absorbs polynomial weights and any fixed exponential weight.
  have hbound (k j : ℕ) (A : ℝ) : ∃ C : ℝ, ∀ x : ℝ,
      ‖x‖ ^ k * ‖iteratedDeriv j G x‖ ≤ C * Real.exp (-A * |x|) := by
    obtain ⟨p, hp⟩ := hderiv j
    let M : ℝ := ∑ i ∈ p.support, ‖p.coeff i‖ * ((k + i).factorial : ℝ)
    have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ by positivity
    refine ⟨M * Real.exp ((A + 1) ^ 2 / 4), fun x ↦ ?_⟩
    have hpoly : ‖x‖ ^ k * ‖p.eval x‖ ≤ M * Real.exp |x| := by
      rw [Polynomial.eval_eq_sum, Polynomial.sum, Finset.sum_mul]
      refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      rw [norm_mul, norm_pow, ← mul_left_comm, ← pow_add, Real.norm_eq_abs x, mul_assoc]
      have hfact : (0 : ℝ) < (k + i).factorial := by positivity
      have hpow := (div_le_iff₀ hfact).mp
        (Real.pow_div_factorial_le_exp |x| (abs_nonneg x) (k + i))
      exact mul_le_mul_of_nonneg_left (by simpa only [mul_comm] using hpow) (norm_nonneg _)
    have hsquare : |x| + -(x ^ 2) ≤ (A + 1) ^ 2 / 4 + -A * |x| := by
      rw [← sq_abs x]
      nlinarith [sq_nonneg (|x| - (A + 1) / 2)]
    rw [hp, Complex.norm_real, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, ← mul_assoc]
    calc
      _ ≤ (M * Real.exp |x|) * Real.exp (-(x ^ 2)) :=
        mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le
      _ = M * Real.exp (|x| + -(x ^ 2)) := by rw [mul_assoc, ← Real.exp_add]
      _ ≤ M * Real.exp ((A + 1) ^ 2 / 4 + -A * |x|) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsquare) hM
      _ = _ := by rw [Real.exp_add, mul_assoc]
  have hsmooth : ContDiff ℝ ∞ G :=
    Complex.ofRealCLM.contDiff.comp (by fun_prop : ContDiff ℝ ∞ fun x : ℝ ↦ Real.exp (-(x ^ 2)))
  let f : 𝓢(ℝ, ℂ) := ⟨G, hsmooth, fun k j ↦ by
    obtain ⟨C, hC⟩ := hbound k j 0
    exact ⟨C, fun x ↦ by
      simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv, neg_zero, zero_mul,
        Real.exp_zero, mul_one] using hC x⟩⟩
  have hforward : ForwardSemiExponentialDecay f := by
    intro j A _
    change iteratedDeriv j G =O[atTop] _
    obtain ⟨C, hC⟩ := hbound 0 j A
    apply Asymptotics.IsBigO.of_bound C
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    simpa only [pow_zero, one_mul, abs_of_nonneg hx, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)] using hC x
  have hbackward : BackwardSemiExponentialDecay f := by
    intro j A _
    change iteratedDeriv j G =O[atBot] _
    obtain ⟨C, hC⟩ := hbound 0 j A
    apply Asymptotics.IsBigO.of_bound C
    filter_upwards [eventually_le_atBot (0 : ℝ)] with x hx
    simpa only [pow_zero, one_mul, abs_of_nonpos hx, neg_mul_neg, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)] using hC x
  exact ⟨f, fun _ ↦ rfl, hforward, hbackward, ⟨hforward, hbackward⟩⟩

/-- An extra exponential factor absorbs any prescribed polynomial weight at positive infinity. -/
private theorem forward_weighted_deriv_bound {f : 𝓢(ℝ, ℂ)} (hf : ForwardSemiExponentialDecay f)
    {A : ℝ} (hA : 0 ≤ A) (k j : ℕ) : ∃ B : ℝ, ∀ x : ℝ,
      |x| ^ k * Real.exp (A * x) * ‖iteratedDeriv j (f : ℝ → ℂ) x‖ ≤ B := by
  obtain ⟨C, hC, hdec⟩ := (hf j (A + 1) (by linarith)).exists_pos
  obtain ⟨R, hR⟩ := eventually_atTop.mp hdec.bound
  let G (x : ℝ) := |x| ^ k * Real.exp (A * x) * ‖iteratedDeriv j (f : ℝ → ℂ) x‖
  have hG : Continuous G := ((continuous_abs.pow _).mul (by fun_prop)).mul
    (f.smooth ⊤ |>.continuous_iteratedDeriv j (by simp)).norm
  obtain ⟨D, hD⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := R)).bddAbove_image hG.continuousOn
  let S := SchwartzMap.seminorm ℂ k j f
  refine ⟨max (max D S) (C * k.factorial), fun x ↦ ?_⟩
  by_cases hx : x ≤ 0
  · have e : Real.exp (A * x) ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hA hx)
    calc |x| ^ k * Real.exp (A * x) * ‖iteratedDeriv j (f : ℝ → ℂ) x‖
      _ ≤ |x| ^ k * ‖iteratedDeriv j (f : ℝ → ℂ) x‖ := by
        grw [e]; rw [mul_one]
      _ ≤ S := f.le_seminorm' ℂ k j x
      _ ≤ _ := (le_max_right _ _).trans (le_max_left _ _)
  by_cases hr : x ≤ R
  · exact (hD (mem_image_of_mem _ ⟨le_of_not_ge hx, hr⟩)).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hx0 : 0 ≤ x := le_of_not_ge hx
  have hd := hR x (le_of_not_ge hr)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le] at hd
  have hpow := (div_le_iff₀ (by positivity : (0 : ℝ) < k.factorial)).mp (Real.pow_div_factorial_le_exp x hx0 k)
  rw [abs_of_nonneg hx0]
  calc x ^ k * Real.exp (A * x) * ‖iteratedDeriv j (f : ℝ → ℂ) x‖
    _ ≤ (Real.exp x * k.factorial) * Real.exp (A * x) * (C * Real.exp (-(A + 1) * x)) := by gcongr
    _ = C * k.factorial := by
      calc _ = (C * k.factorial) * (Real.exp x * Real.exp (A * x) * Real.exp (-(A + 1) * x)) := by ring
        _ = _ := by rw [← Real.exp_add, ← Real.exp_add, show x + A * x + -(A + 1) * x = 0 by ring]; simp
    _ ≤ _ := le_max_right _ _

/-- Paper: Remark B.2.1.2, p. 720. Forward decay is equivalent to the
Schwartz condition on every nonnegatively weighted logarithmic profile. -/
theorem forwardSemiExponentialDecay_iff_weighted_schwartz (f : 𝓢(ℝ, ℂ)) :
    ForwardSemiExponentialDecay f ↔ ∀ A : ℝ, 0 ≤ A →
      ∃ g : 𝓢(ℝ, ℂ), ∀ x : ℝ, g x = logWeight A x * f x := by
  constructor
  · intro hf A hA
    let G : ℝ → ℂ := (fun y ↦ Real.exp (A * y)) • ⇑f
    have hG : ContDiff ℝ ∞ G := ContDiff.smul (by fun_prop) (f.smooth _)
    have bound (k n : ℕ) : ∃ B, ∀ x, ‖x‖ ^ k * ‖iteratedFDeriv ℝ n G x‖ ≤ B := by
      choose C hC using forward_weighted_deriv_bound hf hA k
      refine ⟨∑ i ∈ Finset.range (n + 1), ((n.choose i : ℝ) * |A| ^ i) * C (n - i), fun x ↦ ?_⟩
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
      apply (norm_iteratedDeriv_exp_smul_le A x k n f (f.smooth n)).trans
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_left (hC (n - i) x) (by positivity)
    refine ⟨⟨G, hG, bound⟩, fun x ↦ ?_⟩
    change Real.exp (A * x) • f x = _
    rw [Complex.real_smul]
  · intro hf j A hA
    obtain ⟨g, hg⟩ := hf A hA.le
    have hfg : (f : ℝ → ℂ) = (fun y ↦ Real.exp (-A * y)) • ⇑g := by
      funext x
      change f x = Real.exp (-A * x) • g x
      simp only [Complex.real_smul, hg, ← mul_assoc, ← Complex.ofReal_mul,
        ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, Complex.ofReal_one, one_mul]
    let B := ∑ i ∈ Finset.range (j + 1), ((j.choose i : ℝ) * |-A| ^ i) * SchwartzMap.seminorm ℂ 0 (j - i) g
    apply Asymptotics.IsBigO.of_bound B
    filter_upwards with x
    rw [hfg, Real.norm_of_nonneg (Real.exp_pos _).le]
    have upper := norm_iteratedDeriv_exp_smul_le (-A) x 0 j g (g.smooth j)
    simp only [pow_zero, one_mul] at upper
    apply upper.trans
    rw [show B * Real.exp (-A * x) = ∑ i ∈ Finset.range (j + 1),
      ((j.choose i : ℝ) * |-A| ^ i) * (Real.exp (-A * x) * SchwartzMap.seminorm ℂ 0 (j - i) g) from by
        unfold B
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        ring]
    apply Finset.sum_le_sum
    intro i _
    gcongr
    simpa using g.le_seminorm' ℂ 0 (j - i) x

private theorem backwardSemiExponentialDecay_iff_forward_of_reflection
    (f g : 𝓢(ℝ, ℂ)) (hg : ∀ x : ℝ, g x = f (-x)) :
    BackwardSemiExponentialDecay g ↔ ForwardSemiExponentialDecay f := by
  have normEq (n : ℕ) (x : ℝ) : ‖iteratedDeriv n (g : ℝ → ℂ) x‖ = ‖iteratedDeriv n (f : ℝ → ℂ) (-x)‖ := by
    rw [show (g : ℝ → ℂ) = fun y ↦ f (-y) from funext hg, iteratedDeriv_comp_neg]
    simp [norm_pow]
  constructor
  · intro h j A hA
    obtain ⟨C, hC⟩ := (h j A hA).bound
    apply Asymptotics.IsBigO.of_bound C
    filter_upwards [tendsto_neg_atTop_atBot.eventually hC] with x hx
    simpa only [normEq, neg_neg, mul_neg, neg_mul] using hx
  · intro h j A hA
    obtain ⟨C, hC⟩ := (h j A hA).bound
    apply Asymptotics.IsBigO.of_bound C
    filter_upwards [tendsto_neg_atBot_atTop.eventually hC] with x hx
    rw [normEq]
    simpa only [neg_mul_neg] using hx

/-- Paper: Remark B.2.1.2, p. 720. Backward decay is equivalent to the
Schwartz condition on every nonpositively weighted logarithmic profile. -/
theorem backwardSemiExponentialDecay_iff_weighted_schwartz (f : 𝓢(ℝ, ℂ)) :
    BackwardSemiExponentialDecay f ↔ ∀ A : ℝ, A ≤ 0 →
      ∃ g : 𝓢(ℝ, ℂ), ∀ x : ℝ, g x = logWeight A x * f x := by
  let R := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (F := ℂ)
    (ContinuousLinearEquiv.neg ℝ (M := ℝ))
  have hR (g : 𝓢(ℝ, ℂ)) (x : ℝ) : R g x = g (-x) := rfl
  rw [backwardSemiExponentialDecay_iff_forward_of_reflection (R f) f
    (fun x ↦ by rw [hR, neg_neg]), forwardSemiExponentialDecay_iff_weighted_schwartz]
  constructor
  · intro h A hA
    obtain ⟨g, hg⟩ := h (-A) (neg_nonneg.mpr hA)
    exact ⟨R g, fun x ↦ by simp only [hR, hg, neg_neg, neg_mul_neg]⟩
  · intro h A hA
    obtain ⟨g, hg⟩ := h (-A) (neg_nonpos.mpr hA)
    exact ⟨R g, fun x ↦ by simp only [hR, hg, neg_mul_neg]⟩

/-- Paper: Remark B.2.1.3, p. 720. One polynomial in the absolute logarithm
bounds the function on the entire positive half-line. -/
def HasLogPolynomialGrowth (φ : ℝ → ℂ) : Prop :=
  ∃ (N : ℕ) (C : ℝ), 0 < C ∧ ∀ t > 0, ‖φ t‖ ≤ C * (1 + |Real.log t|) ^ N

/-- Paper: Remark B.2.1.3, p. 720. The constant one satisfies the logarithmic
polynomial growth bound, including at the multiplicative identity. -/
theorem hasLogPolynomialGrowth_one : HasLogPolynomialGrowth (fun _ ↦ 1) := by
  refine ⟨0, 1, zero_lt_one, fun _ _ ↦ ?_⟩
  simp only [norm_one, pow_zero, mul_one, le_refl]

/-- Paper: Lemma B.2.1.4(1), p. 720. Backward semi-exponential decay makes the
zero extension smooth across the origin. -/
theorem contDiff_zeroExtension_of_backwardSemiExponentialDecay (f : 𝓢(ℝ, ℂ))
    (hf : BackwardSemiExponentialDecay f) :
    ContDiff ℝ ∞ ((Ioi (0 : ℝ)).indicator (fromLog f)) := by
  let G (a : ℝ) (j : ℕ) : ℝ → ℂ :=
    (Ioi (0 : ℝ)).indicator fun t ↦ t ^ a • iteratedDeriv j (f : ℝ → ℂ) (Real.log t)
  have G_eq (a : ℝ) (j : ℕ) {t : ℝ} (ht : 0 < t) :
      G a j t = t ^ a • iteratedDeriv j (f : ℝ → ℂ) (Real.log t) :=
    indicator_of_mem ht _
  have G_zero (a : ℝ) (j : ℕ) {t : ℝ} (ht : t ≤ 0) : G a j t = 0 :=
    indicator_of_notMem (show t ∉ Ioi (0 : ℝ) from ht.not_gt) _
  -- The extra two powers of t give a zero derivative at the origin.
  have hdecay (a : ℝ) (j : ℕ) (ha : a ≤ 0) : G a j =O[𝓝 0] (fun t : ℝ ↦ t ^ 2) := by
    rw [← nhdsLE_sup_nhdsGT, Asymptotics.isBigO_sup]
    constructor
    · apply (Asymptotics.isBigO_zero _ _).congr' _ EventuallyEq.rfl
      filter_upwards [self_mem_nhdsWithin (s := Iic (0 : ℝ))] with t ht
      exact (G_zero a j ht).symm
    · have hlog := isBigO_comp_log_rpow_of_isBigO_exp (hf j (2 - a) (by linarith))
        Real.tendsto_log_nhdsGT_zero self_mem_nhdsWithin
      apply ((Asymptotics.isBigO_refl (fun t : ℝ ↦ t ^ a) _).smul hlog).congr'
      · filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
        exact (G_eq a j ht).symm
      · filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
        rw [smul_eq_mul, ← Real.rpow_add ht, show a + (2 - a) = 2 by ring, Real.rpow_two]
  have hderiv (a : ℝ) (j : ℕ) (ha : a ≤ 0) (t : ℝ) :
      HasDerivAt (G a j) (G (a - 1) (j + 1) t + a • G (a - 1) j t) t := by
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · rw [G_zero _ _ ht.le, G_zero _ _ ht.le, smul_zero, add_zero]
      exact (hasDerivAt_const t (0 : ℂ)).congr_of_eventuallyEq
        ((eventually_lt_nhds ht).mono fun u hu ↦ G_zero a j hu.le)
    · simp only [G_zero _ _ le_rfl, smul_zero, add_zero, hasDerivAt_iff_isLittleO,
        sub_zero]
      exact (hdecay a j ha).trans_isLittleO (by
        simpa only [pow_one] using
          (Asymptotics.isLittleO_pow_pow (𝕜 := ℝ) (m := 1) (n := 2) (by decide)))
    · have hlog : HasDerivAt (fromLog (iteratedDeriv j (f : ℝ → ℂ)))
          (t⁻¹ • iteratedDeriv (j + 1) (f : ℝ → ℂ) (Real.log t)) t := by
        rw [iteratedDeriv_succ]
        exact ((f.smooth ⊤).differentiable_iteratedDeriv j
          (ENat.natCast_lt_of_coe_top_le_withTop le_rfl j)
          (Real.log t)).hasDerivAt.scomp t (Real.hasDerivAt_log ht.ne')
      have h := (Real.hasDerivAt_rpow_const (p := a) (Or.inl ht.ne')).smul hlog
      rw [G_eq _ _ ht, G_eq _ _ ht, smul_smul]
      rw [smul_smul, mul_comm (t ^ a) t⁻¹, ← div_eq_inv_mul, ← Real.rpow_sub_one ht.ne'] at h
      exact h.congr_of_eventuallyEq ((eventually_gt_nhds ht).mono fun u hu ↦ G_eq a j hu)
  have hsmooth (n : ℕ) (a : ℝ) (j : ℕ) (ha : a ≤ 0) : ContDiff ℝ n (G a j) := by
    induction n generalizing a j with
    | zero =>
      exact contDiff_zero.mpr (Differentiable.continuous fun t ↦ (hderiv a j ha t).differentiableAt)
    | succ n ih =>
      rw [Nat.cast_succ, contDiff_succ_iff_deriv]
      refine ⟨fun t ↦ (hderiv a j ha t).differentiableAt, by simp, ?_⟩
      rw [show deriv (G a j) = G (a - 1) (j + 1) + a • G (a - 1) j from
        funext fun t ↦ (hderiv a j ha t).deriv]
      have ha' : a - 1 ≤ 0 := by linarith
      exact (ih (a - 1) (j + 1) ha').add ((ih (a - 1) j ha').const_smul a)
  rw [contDiff_infty]
  intro n
  simpa only [G, Real.rpow_zero, one_smul, iteratedDeriv_zero] using hsmooth n 0 0 le_rfl

/-- Paper: Lemma B.2.1.4(1), p. 720. Every derivative of the zero extension
of a function with backward semi-exponential decay vanishes at zero. -/
theorem iteratedDeriv_zeroExtension_zero_of_backwardSemiExponentialDecay (f : 𝓢(ℝ, ℂ))
    (hf : BackwardSemiExponentialDecay f) (j : ℕ) :
    iteratedDeriv j ((Ioi (0 : ℝ)).indicator (fromLog f)) 0 = 0 := by
  let g : ℝ → ℂ := (Ioi (0 : ℝ)).indicator (fromLog f)
  have hg : EqOn g (fun _ ↦ 0) (Iio (0 : ℝ)) := by
    intro t ht
    exact indicator_of_notMem (not_lt_of_ge (mem_Iio.mp ht).le) _
  have hzero : EqOn (iteratedDeriv j g) (fun _ ↦ 0) (Iio (0 : ℝ)) := by
    intro t ht
    simpa only [iteratedDeriv_fun_const_zero] using (hg.iteratedDeriv_of_isOpen isOpen_Iio j) ht
  have hcont : Continuous (iteratedDeriv j g) :=
    (contDiff_zeroExtension_of_backwardSemiExponentialDecay f hf).continuous_iteratedDeriv j
      (by simp)
  exact hzero.closure hcont continuous_const (by simp [closure_Iio])

/-- Paper: Lemma B.2.1.4(2), p. 720. Inversion on the positive reals is
the continuous linear involution given by reflection of the logarithmic profile. -/
theorem exists_schwartzLogReflection :
    ∃ R : 𝓢(ℝ, ℂ) ≃L[ℂ] 𝓢(ℝ, ℂ), (∀ (f : 𝓢(ℝ, ℂ)) (x : ℝ), R f x = f (-x)) ∧
      Involutive R := by
  let T := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (F := ℂ) (ContinuousLinearEquiv.neg ℝ (M := ℝ))
  have hT (f : 𝓢(ℝ, ℂ)) (x : ℝ) : T f x = f (-x) := rfl
  have hinv (f : 𝓢(ℝ, ℂ)) : T (T f) = f := by ext x; simp only [hT, neg_neg]
  exact ⟨ContinuousLinearEquiv.equivOfInverse T T hinv hinv, hT, hinv⟩

/-- Paper: Lemma B.2.1.4(2), p. 720. Reflection interchanges forward
and backward semi-exponential decay. -/
theorem backwardSemiExponentialDecay_iff_forward_reflected
    (f g : 𝓢(ℝ, ℂ)) (hg : ∀ x : ℝ, g x = f (-x)) :
    BackwardSemiExponentialDecay g ↔ ForwardSemiExponentialDecay f :=
  backwardSemiExponentialDecay_iff_forward_of_reflection f g hg

/-- Paper: Lemma B.2.1.4(2), p. 720. Exponential decay is invariant under
reflection of the logarithmic profile. -/
theorem exponentialDecay_iff_reflected (f g : 𝓢(ℝ, ℂ)) (hg : ∀ x : ℝ, g x = f (-x)) :
    ExponentialDecay g ↔ ExponentialDecay f := by
  have hgf (x : ℝ) : f x = g (-x) := by simp [hg]
  have h₁ := backwardSemiExponentialDecay_iff_forward_reflected f g hg
  have h₂ := backwardSemiExponentialDecay_iff_forward_reflected g f hgf
  exact ⟨fun h ↦ ⟨h₁.mp h.2, h₂.mpr h.1⟩, fun h ↦ ⟨h₂.mp h.2, h₁.mpr h.1⟩⟩

/-- Signed Stirling numbers of the first kind, so that
`t^{-n} \sum_j s(n,j) f^{(j)}(\log t)` is the `n`-th derivative of `f \circ \log`. -/
private def sStir (n k : ℕ) : ℤ := (-1) ^ (n - k) * (Nat.stirlingFirst n k : ℤ)

private lemma sStir_succ_succ (n k : ℕ) :
    sStir (n + 1) (k + 1) = sStir n k - (n : ℤ) * sStir n (k + 1) := by
  dsimp only [sStir]
  have hsub : (n + 1) - (k + 1) = n - k := Nat.succ_sub_succ n k
  rw [hsub, Nat.stirlingFirst_succ_succ]
  push_cast
  by_cases hkn : n ≤ k
  · have hS2 : Nat.stirlingFirst n (k + 1) = 0 :=
      Nat.stirlingFirst_eq_zero_of_lt (by omega)
    have hnk : n - k = 0 := Nat.sub_eq_zero_of_le hkn
    simp [hS2, hnk]
  · have hsub' : n - (k + 1) + 1 = n - k := by omega
    have hsign : (-1 : ℤ) ^ (n - k) = - (-1 : ℤ) ^ (n - (k + 1)) := by
      rw [← hsub', pow_succ]
      ring
    rw [hsign]
    ring

private lemma sStir_rec (n k : ℕ) :
    sStir (n + 1) k =
      (if k = 0 then 0 else sStir n (k - 1)) - (n : ℤ) * sStir n k := by
  cases k with
  | zero =>
    have hL : sStir (n + 1) 0 = 0 := by
      dsimp only [sStir]
      rw [Nat.sub_zero, Nat.stirlingFirst_succ_zero, Nat.cast_zero, mul_zero]
    have hR : (n : ℤ) * sStir n 0 = 0 := by
      dsimp only [sStir, Nat.sub_zero]
      cases n with
      | zero => simp [Nat.stirlingFirst_zero]
      | succ n => rw [Nat.stirlingFirst_succ_zero, Nat.cast_zero, mul_zero, mul_zero]
    simp [hL, hR]
  | succ k =>
    simpa using sStir_succ_succ n k

private lemma sStir_sum_identity (n : ℕ) (d : ℕ → ℂ) :
    (∑ j ∈ Finset.range (n + 1),
        (((sStir n j : ℂ) * (-(n : ℂ))) * d j + (sStir n j : ℂ) * d (j + 1))) =
      ∑ k ∈ Finset.range (n + 2), (sStir (n + 1) k : ℂ) * d k := by
  have hzero : sStir n (n + 1) = 0 := by
    dsimp only [sStir]
    rw [Nat.stirlingFirst_eq_zero_of_lt (Nat.lt_succ_self n), Nat.cast_zero, mul_zero]
  have hfirst :
      (∑ j ∈ Finset.range (n + 1), ((sStir n j : ℂ) * (-(n : ℂ))) * d j) =
        ∑ k ∈ Finset.range (n + 2), ((sStir n k : ℂ) * (-(n : ℂ))) * d k := by
    conv_rhs => rw [Finset.sum_range_succ]
    simp [hzero]
  have hsecond :
      (∑ j ∈ Finset.range (n + 1), (sStir n j : ℂ) * d (j + 1)) =
        ∑ k ∈ Finset.range (n + 2),
          (if k = 0 then (0 : ℂ) else (sStir n (k - 1) : ℂ)) * d k := by
    have hIcc :
        (∑ j ∈ Finset.range (n + 1), (sStir n j : ℂ) * d (j + 1)) =
          ∑ k ∈ Finset.Icc 1 (n + 1), (sStir n (k - 1) : ℂ) * d k := by
      refine Finset.sum_nbij' (fun j => j + 1) (fun k => k - 1) ?_ ?_ ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_range, Finset.mem_Icc] at hj ⊢
        omega
      · intro k hk
        simp only [Finset.mem_range, Finset.mem_Icc] at hk ⊢
        omega
      · intro j _hj; simp
      · intro k hk
        simp only [Finset.mem_Icc] at hk
        exact Nat.sub_add_cancel hk.1
      · intro j _hj; simp
    have hsub : Finset.Icc 1 (n + 1) ⊆ Finset.range (n + 2) := by
      intro k hk
      simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢
      omega
    rw [hIcc]
    have hIf :
        (∑ k ∈ Finset.Icc 1 (n + 1), (sStir n (k - 1) : ℂ) * d k) =
          ∑ k ∈ Finset.Icc 1 (n + 1),
            (if k = 0 then (0 : ℂ) else (sStir n (k - 1) : ℂ)) * d k := by
      refine Finset.sum_congr rfl ?_
      intro k hk
      simp only [Finset.mem_Icc] at hk
      have hk0 : k ≠ 0 := by omega
      simp [hk0]
    rw [hIf]
    refine Finset.sum_subset hsub ?_
    intro k hk hk'
    simp only [Finset.mem_range, Finset.mem_Icc] at hk hk'
    have hk0 : k = 0 := by omega
    simp [hk0]
  rw [Finset.sum_add_distrib, hfirst, hsecond, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro k _hk
  have hrec : (sStir (n + 1) k : ℂ) =
      (if k = 0 then (0 : ℂ) else (sStir n (k - 1) : ℂ)) - (n : ℂ) * (sStir n k : ℂ) := by
    rw [sStir_rec]
    push_cast
    split_ifs <;> simp
  rw [hrec]
  ring

/-- The `n`-th derivative, on `(0, \infty)`, of `t \mapsto f(\log t)`. -/
private def prof (f : ℝ → ℂ) (n : ℕ) (s : ℝ) : ℂ :=
  ∑ j ∈ Finset.range (n + 1),
    (sStir n j : ℂ) * ((s ^ (-(n : ℤ)) : ℝ) : ℂ) * iteratedDeriv j f (Real.log s)

private lemma norm_sStir (n k : ℕ) : ‖(sStir n k : ℂ)‖ = (Nat.stirlingFirst n k : ℝ) := by
  have hnat : (sStir n k).natAbs = Nat.stirlingFirst n k := by
    dsimp [sStir]
    rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one, one_pow, one_mul,
      Int.natAbs_natCast]
  rw [Complex.norm_intCast, ← Int.cast_abs, Int.abs_eq_natAbs, hnat]
  simp

private lemma hasDerivAt_prof (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f) (n : ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (prof f n) (prof f (n + 1) t) t := by
  have hiter (j : ℕ) (y : ℝ) :
      HasDerivAt (iteratedDeriv j f) (iteratedDeriv (j + 1) f y) y := by
    have hdj : ContDiff ℝ (j + 1) f := hf.of_le (by simp)
    simpa [iteratedDeriv_succ] using (hdj.differentiable_iteratedDeriv' j y).hasDerivAt
  let term (j : ℕ) (s : ℝ) : ℂ :=
    (sStir n j : ℂ) * ((s ^ (-(n : ℤ)) : ℝ) : ℂ) * iteratedDeriv j f (Real.log s)
  have hterm (j : ℕ) :
      HasDerivAt (term j)
        ((sStir n j : ℂ) * ((t ^ (-((n + 1) : ℤ)) : ℝ) : ℂ) *
          ((-(n : ℂ)) * iteratedDeriv j f (Real.log t) +
            iteratedDeriv (j + 1) f (Real.log t))) t := by
    let c : ℂ := (sStir n j : ℂ)
    let u : ℝ → ℂ := fun s => ((s ^ (-(n : ℤ)) : ℝ) : ℂ)
    let v : ℝ → ℂ := fun s => iteratedDeriv j f (Real.log s)
    have hu := (hasDerivAt_zpow (-(n : ℤ)) t (Or.inl ht.ne')).ofReal_comp
    have hv : HasDerivAt v ((t⁻¹ : ℝ) • iteratedDeriv (j + 1) f (Real.log t)) t :=
      (hiter j (Real.log t)).scomp t (Real.hasDerivAt_log ht.ne')
    have hmul := ((hasDerivAt_const t c).mul hu).mul hv
    refine hmul.congr_deriv ?_
    have hpow : (↑((↑(-(n : ℤ)) : ℝ) * t ^ (-(n : ℤ) - 1)) : ℂ) =
        (-(n : ℂ)) * ↑(t ^ (-((n : ℤ) + 1))) := by
      rw [show (↑(-(n : ℤ)) : ℝ) = -(n : ℝ) by simp [Int.cast_neg, Int.cast_natCast]]
      rw [show -(n : ℤ) - 1 = -((n : ℤ) + 1) by ring]
      rw [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_natCast]
    have hinv : (t ^ (-(n : ℤ)) : ℝ) * t⁻¹ = t ^ (-((n + 1) : ℤ)) := by
      rw [← zpow_neg_one, ← zpow_add₀ ht.ne']
      congr 1
      ring
    have hsmul : (t⁻¹ : ℝ) • iteratedDeriv (j + 1) f (Real.log t) =
        ((t⁻¹ : ℝ) : ℂ) * iteratedDeriv (j + 1) f (Real.log t) := by
      simp [Complex.real_smul]
    set dj := iteratedDeriv j f (Real.log t)
    set djs := iteratedDeriv (j + 1) f (Real.log t)
    set pn := ((t ^ (-(n : ℤ)) : ℝ) : ℂ)
    set pn1 := ((t ^ (-((n + 1) : ℤ)) : ℝ) : ℂ)
    have hpn : pn * ((t⁻¹ : ℝ) : ℂ) = pn1 := by
      simpa [pn, pn1, Complex.ofReal_mul] using congrArg Complex.ofReal hinv
    simp only [c, v, zero_mul, zero_add, Pi.mul_apply]
    rw [hpow, hsmul]
    conv_lhs =>
      rhs
      rw [mul_assoc]
      arg 2
      rw [← mul_assoc]
    rw [hpn]
    ring
  have hsum := HasDerivAt.fun_sum (u := Finset.range (n + 1)) (fun j _hj => hterm j)
  change HasDerivAt (fun s => prof f n s) _ t
  simp only [prof] at hsum ⊢
  refine hsum.congr_deriv ?_
  have hfactor :
      (∑ j ∈ Finset.range (n + 1),
          (sStir n j : ℂ) * ((t ^ (-((n + 1) : ℤ)) : ℝ) : ℂ) *
            ((-(n : ℂ)) * iteratedDeriv j f (Real.log t) +
              iteratedDeriv (j + 1) f (Real.log t))) =
        ((t ^ (-((n + 1) : ℤ)) : ℝ) : ℂ) *
          ∑ j ∈ Finset.range (n + 1),
            ((sStir n j : ℂ) * (-(n : ℂ)) * iteratedDeriv j f (Real.log t) +
              (sStir n j : ℂ) * iteratedDeriv (j + 1) f (Real.log t)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro j _hj
    ring
  rw [hfactor]
  have hid := sStir_sum_identity n (fun j => iteratedDeriv j f (Real.log t))
  rw [hid, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro k _hk
  rw [show -((n : ℤ) + 1) = -((n + 1 : ℕ) : ℤ) by push_cast; rfl]
  ring

private lemma prof_zero (f : ℝ → ℂ) (t : ℝ) : prof f 0 t = f (Real.log t) := by
  simp [prof, sStir, Nat.stirlingFirst_zero, iteratedDeriv_zero]

/-- Exponential decay in both directions bounds every derivative against every exponential weight. -/
private theorem exp_mul_iteratedDeriv_bounded {f : 𝓢(ℝ, ℂ)} (hf : ExponentialDecay f)
    (j : ℕ) (c : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ y : ℝ,
      Real.exp (c * y) * ‖iteratedDeriv j (f : ℝ → ℂ) y‖ ≤ B := by
  let A := |c| + 1
  have hA : 0 < A := by positivity
  obtain ⟨Cf, Cf_pos, hfwd⟩ := (hf.1 j A hA).exists_pos
  obtain ⟨R, hR⟩ := eventually_atTop.mp hfwd.bound
  obtain ⟨Cb, Cb_pos, hbwd⟩ := (hf.2 j A hA).exists_pos
  obtain ⟨S, hS⟩ := eventually_atBot.mp hbwd.bound
  let R' := max R (0 : ℝ)
  let S' := min S (0 : ℝ)
  have hS'R' : S' ≤ R' := (min_le_right S 0).trans (le_max_right R 0)
  have : (Icc S' R').Nonempty := nonempty_Icc.mpr hS'R'
  let G (y : ℝ) := Real.exp (c * y) * ‖iteratedDeriv j (f : ℝ → ℂ) y‖
  have hGc : Continuous G := by
    have hcont : Continuous (iteratedDeriv j (f : ℝ → ℂ)) :=
      (f.smooth ⊤).continuous_iteratedDeriv j (by simp)
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_id')).mul hcont.norm
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := S') (b := R')).bddAbove_image hGc.continuousOn
  refine ⟨max (max Cf Cb) (max M 0), by positivity, fun y => ?_⟩
  by_cases hyR : R' ≤ y
  · have hy0 : 0 ≤ y := (le_max_right R 0).trans hyR
    have hyb := hR y ((le_max_left R 0).trans hyR)
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)] at hyb
    have htail : G y ≤ Cf := by
      calc
        G y ≤ Real.exp (c * y) * (Cf * Real.exp (-A * y)) :=
          mul_le_mul_of_nonneg_left hyb (Real.exp_nonneg _)
        _ = Cf * Real.exp ((c - A) * y) := by
          rw [mul_left_comm (Real.exp (c * y)) Cf, ← Real.exp_add]
          congr 1
          ring
        _ ≤ Cf := by
          rw [mul_le_iff_le_one_right Cf_pos, Real.exp_le_one_iff]
          have hcA : c - A ≤ 0 := by
            dsimp [A]
            linarith [le_abs_self c]
          exact mul_nonpos_of_nonpos_of_nonneg hcA hy0
    exact htail.trans ((le_max_left Cf Cb).trans (le_max_left _ _))
  · by_cases hyS : y ≤ S'
    · have hy0 : y ≤ 0 := hyS.trans (min_le_right S 0)
      have hyb := hS y (hyS.trans (min_le_left S 0))
      rw [Real.norm_of_nonneg (Real.exp_nonneg _)] at hyb
      have htail : G y ≤ Cb := by
        calc
          G y ≤ Real.exp (c * y) * (Cb * Real.exp (A * y)) :=
            mul_le_mul_of_nonneg_left hyb (Real.exp_nonneg _)
          _ = Cb * Real.exp ((c + A) * y) := by
            rw [mul_left_comm (Real.exp (c * y)) Cb, ← Real.exp_add]
            congr 1
            ring
          _ ≤ Cb := by
            rw [mul_le_iff_le_one_right Cb_pos, Real.exp_le_one_iff]
            have hcA : 0 ≤ c + A := by
              dsimp [A]
              linarith [neg_le_abs c]
            exact mul_nonpos_of_nonneg_of_nonpos hcA hy0
      exact htail.trans ((le_max_right Cf Cb).trans (le_max_left _ _))
    · have hyI : y ∈ Icc S' R' := ⟨le_of_not_ge hyS, le_of_not_ge hyR⟩
      exact (hM (mem_image_of_mem G hyI)).trans ((le_max_left M 0).trans (le_max_right _ _))

/-- Paper: Lemma B.2.1.4(3), p. 720. The zero extension of a function with
exponential decay is an ordinary Schwartz function on the real line. -/
theorem exists_schwartz_zeroExtension_of_exponentialDecay (f : 𝓢(ℝ, ℂ))
    (hf : ExponentialDecay f) :
    ∃ g : 𝓢(ℝ, ℂ), (g : ℝ → ℂ) = (Ioi (0 : ℝ)).indicator (fromLog f) := by
  let D (n : ℕ) (s : ℝ) : ℂ := if 0 < s then prof (⇑f) n s else 0
  have hAway (n : ℕ) {s : ℝ} (hs : s ≠ 0) : HasDerivAt (D n) (D (n + 1) s) s := by
    by_cases hs0 : 0 < s
    · have hprof := hasDerivAt_prof (⇑f) f.smooth' n hs0
      have heq : D n =ᶠ[𝓝 s] prof (⇑f) n := by
        filter_upwards [Ioi_mem_nhds hs0] with y hy
        have hy0 : 0 < y := hy
        simp [D, hy0]
      have hval : D (n + 1) s = prof (⇑f) (n + 1) s := by simp [D, hs0]
      rw [hval]
      exact hprof.congr_of_eventuallyEq heq
    · have hsneg : s < 0 := lt_of_le_of_ne (le_of_not_gt hs0) hs
      have heq : D n =ᶠ[𝓝 s] fun _ => (0 : ℂ) := by
        filter_upwards [Iio_mem_nhds hsneg] with y hy
        simp [D, not_lt.mpr hy.le]
      have hval : D (n + 1) s = 0 := by simp [D, not_lt.mpr hsneg.le]
      rw [hval]
      exact (hasDerivAt_const s (0 : ℂ)).congr_of_eventuallyEq heq
  have hNear (n : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ t, 0 < t → ‖prof (⇑f) n t‖ ≤ K * t := by
    have hB : ∀ j : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ y : ℝ,
        Real.exp ((-((n + 1 : ℕ) : ℝ)) * y) * ‖iteratedDeriv j (f : ℝ → ℂ) y‖ ≤ B :=
      fun j => exp_mul_iteratedDeriv_bounded hf j (-(n + 1 : ℕ))
    choose B hB0 hBy using hB
    refine ⟨∑ j ∈ Finset.range (n + 1), (Nat.stirlingFirst n j : ℝ) * B j,
      Finset.sum_nonneg fun j _ => mul_nonneg (by positivity) (hB0 j), fun t ht => ?_⟩
    have hzpos : 0 < t ^ (-(n : ℤ)) := zpow_pos ht _
    have hsplit : (t ^ (-(n : ℤ)) : ℝ) =
        t * Real.exp ((-((n + 1 : ℕ) : ℝ)) * Real.log t) := by
      have hexp : (t ^ (-(n : ℤ)) : ℝ) =
          Real.exp ((-(n : ℤ) : ℝ) * Real.log t) := by
        rw [← Real.exp_log hzpos, Real.log_zpow]
        simp [Int.cast_neg, Int.cast_natCast]
      rw [hexp]
      have hcoef : ((-(n : ℤ) : ℝ) * Real.log t) =
          Real.log t + (-((n + 1 : ℕ) : ℝ)) * Real.log t := by
        push_cast
        ring
      rw [hcoef, Real.exp_add, Real.exp_log ht]
    calc
      ‖prof (⇑f) n t‖
        ≤ ∑ j ∈ Finset.range (n + 1),
            ‖(sStir n j : ℂ)‖ * ‖((t ^ (-(n : ℤ)) : ℝ) : ℂ)‖ *
              ‖iteratedDeriv j (f : ℝ → ℂ) (Real.log t)‖ := by
            simpa [prof, norm_mul] using norm_sum_le (Finset.range (n + 1))
              (fun j => (sStir n j : ℂ) * ((t ^ (-(n : ℤ)) : ℝ) : ℂ) *
                iteratedDeriv j (f : ℝ → ℂ) (Real.log t))
      _ = ∑ j ∈ Finset.range (n + 1),
            (Nat.stirlingFirst n j : ℝ) * (t ^ (-(n : ℤ))) *
              ‖iteratedDeriv j (f : ℝ → ℂ) (Real.log t)‖ := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [norm_sStir, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hzpos]
      _ = ∑ j ∈ Finset.range (n + 1),
            (Nat.stirlingFirst n j : ℝ) * t *
              (Real.exp ((-((n + 1 : ℕ) : ℝ)) * Real.log t) *
                ‖iteratedDeriv j (f : ℝ → ℂ) (Real.log t)‖) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [hsplit]
            ring
      _ ≤ ∑ j ∈ Finset.range (n + 1), (Nat.stirlingFirst n j : ℝ) * t * B j := by
            refine Finset.sum_le_sum fun j _ => ?_
            have hnn : 0 ≤ (Nat.stirlingFirst n j : ℝ) * t := by positivity
            exact mul_le_mul_of_nonneg_left (hBy j (Real.log t)) hnn
      _ = (∑ j ∈ Finset.range (n + 1), (Nat.stirlingFirst n j : ℝ) * B j) * t := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => ?_
            ring
  have hCont (n : ℕ) : Continuous (D n) := by
    rw [continuous_iff_continuousAt]
    intro s
    by_cases hs0 : 0 < s
    · have hprof := (hasDerivAt_prof (⇑f) f.smooth' n hs0).continuousAt
      have heq : prof (⇑f) n =ᶠ[𝓝 s] D n := by
        filter_upwards [Ioi_mem_nhds hs0] with y hy
        have hy0 : 0 < y := hy
        simp [D, hy0]
      exact hprof.congr heq
    · by_cases hs : s = 0
      · subst hs
        obtain ⟨K, _hK0, hK⟩ := hNear n
        refine (Metric.continuousAt_iff).2 fun ε hε => ?_
        refine ⟨ε / (K + 1), by positivity, fun y hy => ?_⟩
        have hyabs : |y| < ε / (K + 1) := by simpa [Real.dist_eq] using hy
        have hzero : D n 0 = 0 := by simp [D]
        rw [hzero, dist_zero_right]
        by_cases hy0 : 0 < y
        · have hle : ‖D n y‖ ≤ K * y := by simpa [D, hy0] using hK y hy0
          calc
            ‖D n y‖ ≤ K * |y| := by simpa [abs_of_pos hy0] using hle
            _ ≤ (K + 1) * |y| :=
              mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
            _ < (K + 1) * (ε / (K + 1)) :=
              mul_lt_mul_of_pos_left hyabs (by positivity)
            _ = ε := by field_simp
        · have : D n y = 0 := by simp [D, hy0]
          simpa [this] using hε
      · have hsneg : s < 0 := lt_of_le_of_ne (le_of_not_gt hs0) hs
        have heq : D n =ᶠ[𝓝 s] fun _ => (0 : ℂ) := by
          filter_upwards [Iio_mem_nhds hsneg] with y hy
          simp [D, not_lt.mpr hy.le]
        exact continuousAt_const.congr heq.symm
  have hHas (n : ℕ) (s : ℝ) : HasDerivAt (D n) (D (n + 1) s) s := by
    by_cases hs : s = 0
    · subst hs
      exact hasDerivAt_of_hasDerivAt_of_ne (fun y hy => hAway n hy)
        (hCont n).continuousAt (hCont (n + 1)).continuousAt
    · exact hAway n hs
  have hIter : ∀ m, iteratedDeriv m (D 0) = D m := by
    intro m
    induction m with
    | zero => simp [iteratedDeriv_zero]
    | succ m ih =>
      rw [iteratedDeriv_succ, ih]
      ext s
      exact (hHas m s).deriv
  have hsmooth : ContDiff ℝ ∞ (D 0) := by
    refine contDiff_of_differentiable_iteratedDeriv (n := ⊤) ?_
    intro m _hm
    simpa [hIter m] using (show Differentiable ℝ (D m) from fun s => (hHas m s).differentiableAt)
  have hdecay : ∀ k n : ℕ, ∃ C : ℝ, ∀ x : ℝ,
      ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (D 0) x‖ ≤ C := by
    intro k n
    have hB : ∀ j : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ y : ℝ,
        Real.exp ((((k : ℝ) - n) * y)) * ‖iteratedDeriv j (f : ℝ → ℂ) y‖ ≤ B :=
      fun j => exp_mul_iteratedDeriv_bounded hf j ((k : ℝ) - n)
    choose B hB0 hBy using hB
    refine ⟨∑ j ∈ Finset.range (n + 1), (Nat.stirlingFirst n j : ℝ) * B j, fun x => ?_⟩
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, hIter n]
    by_cases hx : 0 < x
    · have hzpos : 0 < x ^ (-(n : ℤ)) := zpow_pos hx _
      have hpow : (x ^ k : ℝ) * (x ^ (-(n : ℤ)) : ℝ) =
          Real.exp ((((k : ℝ) - n) * Real.log x)) := by
        have hxk : (x ^ k : ℝ) = Real.exp ((k : ℝ) * Real.log x) := by
          rw [← Real.exp_log (pow_pos hx k), Real.log_pow]
        have hxn : (x ^ (-(n : ℤ)) : ℝ) =
            Real.exp ((-(n : ℤ) : ℝ) * Real.log x) := by
          rw [← Real.exp_log hzpos, Real.log_zpow]
          simp [Int.cast_neg, Int.cast_natCast]
        rw [hxk, hxn, ← Real.exp_add]
        congr 1
        push_cast
        ring
      have hnormx : ‖x‖ = x := by simp [Real.norm_eq_abs, abs_of_pos hx]
      rw [hnormx]
      calc
        x ^ k * ‖D n x‖
          = x ^ k * ‖prof (⇑f) n x‖ := by simp [D, hx]
        _ ≤ x ^ k * ∑ j ∈ Finset.range (n + 1),
              ‖(sStir n j : ℂ)‖ * ‖((x ^ (-(n : ℤ)) : ℝ) : ℂ)‖ *
                ‖iteratedDeriv j (f : ℝ → ℂ) (Real.log x)‖ := by
              gcongr
              simpa [prof, norm_mul] using norm_sum_le (Finset.range (n + 1))
                (fun j => (sStir n j : ℂ) * ((x ^ (-(n : ℤ)) : ℝ) : ℂ) *
                  iteratedDeriv j (f : ℝ → ℂ) (Real.log x))
        _ = ∑ j ∈ Finset.range (n + 1),
              (Nat.stirlingFirst n j : ℝ) *
                (x ^ k * (x ^ (-(n : ℤ))) * ‖iteratedDeriv j (f : ℝ → ℂ) (Real.log x)‖) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [norm_sStir, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hzpos]
              ring
        _ ≤ ∑ j ∈ Finset.range (n + 1), (Nat.stirlingFirst n j : ℝ) * B j := by
              refine Finset.sum_le_sum fun j _ => ?_
              rw [hpow]
              exact mul_le_mul_of_nonneg_left (hBy j (Real.log x)) (by positivity)
    · have hzero : D n x = 0 := by simp [D, hx]
      rw [hzero, norm_zero, mul_zero]
      exact Finset.sum_nonneg fun j _ => mul_nonneg (by positivity) (hB0 j)
  let g : 𝓢(ℝ, ℂ) := ⟨D 0, hsmooth, hdecay⟩
  refine ⟨g, ?_⟩
  ext t
  change D 0 t = (Ioi (0 : ℝ)).indicator (fromLog (⇑f)) t
  by_cases ht : 0 < t
  · simp [D, ht, prof_zero, mem_Ioi]
  · simp [D, ht, mem_Ioi]

/-- Paper: Lemma B.2.1.4(4), p. 720. Logarithmic differentiation preserves
forward semi-exponential decay. -/
theorem ForwardSemiExponentialDecay.deriv (f : 𝓢(ℝ, ℂ)) (hf : ForwardSemiExponentialDecay f) :
    ForwardSemiExponentialDecay (SchwartzMap.derivCLM ℂ ℂ f) := by
  intro j A hA
  rw [show (⇑(SchwartzMap.derivCLM ℂ ℂ f) : ℝ → ℂ) = _root_.deriv f from
    funext (SchwartzMap.derivCLM_apply ℂ f), ← iteratedDeriv_succ']
  exact hf (j + 1) A hA

/-- Paper: Lemma B.2.1.4(4), p. 720. Logarithmic differentiation preserves
backward semi-exponential decay. -/
theorem BackwardSemiExponentialDecay.deriv (f : 𝓢(ℝ, ℂ)) (hf : BackwardSemiExponentialDecay f) :
    BackwardSemiExponentialDecay (SchwartzMap.derivCLM ℂ ℂ f) := by
  intro j A hA
  rw [show (⇑(SchwartzMap.derivCLM ℂ ℂ f) : ℝ → ℂ) = _root_.deriv f from
    funext (SchwartzMap.derivCLM_apply ℂ f), ← iteratedDeriv_succ']
  exact hf (j + 1) A hA

/-- Paper: Lemma B.2.1.4(4), p. 720. Logarithmic differentiation preserves
exponential decay. -/
theorem ExponentialDecay.deriv (f : 𝓢(ℝ, ℂ)) (hf : ExponentialDecay f) :
    ExponentialDecay (SchwartzMap.derivCLM ℂ ℂ f) := by
  exact ⟨hf.1.deriv f, hf.2.deriv f⟩

private theorem fromLog_locallyIntegrable (f : 𝓢(ℝ, ℂ)) :
    LocallyIntegrableOn (fromLog f) (Ioi 0) volume :=
  (f.continuous.comp_continuousOn (Real.continuousOn_log.mono
    (fun _ hx ↦ ne_of_gt hx))).locallyIntegrableOn measurableSet_Ioi

private theorem isBigO_fromLog_atTop (f : 𝓢(ℝ, ℂ)) (hf : ForwardSemiExponentialDecay f)
    {A : ℝ} (hA : 0 < A) : (fromLog f) =O[atTop] (fun t ↦ t ^ (-A)) :=
  isBigO_comp_log_rpow_of_isBigO_exp (by simpa only [iteratedDeriv_zero] using hf 0 A hA)
    Real.tendsto_log_atTop (eventually_gt_atTop 0)

-- Equation (B.2.1.2) is Mathlib's `mellin`, with `MellinConvergent`
-- for absolute convergence and `HasMellin` for a convergent integral with a specified value.

/-- The Mellin integral of a logarithmic profile after the substitution `t = exp x`. -/
private theorem mellin_fromLog_eq_integral_exp (g : ℝ → ℂ) (s : ℂ) :
    mellin (fromLog g) s = ∫ x : ℝ, Complex.exp (s * x) * g x := by
  rw [mellin, ← integral_comp_exp]
  apply integral_congr_ae
  filter_upwards with x
  simp only [Real.log_exp, Complex.real_smul, smul_eq_mul]
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (Real.exp_pos x).ne'),
    ← Complex.ofReal_log (Real.exp_pos x).le, Real.log_exp]
  simp only [Complex.ofReal_exp, ← mul_assoc, ← Complex.exp_add]
  congr 2
  ring

/-- `|y| ^ (-q)` is integrable away from the origin when `q ≥ 2`. -/
private theorem integrableOn_one_div_abs_rpow_large {q : ℝ} (hq : 2 ≤ q) :
    IntegrableOn (fun y : ℝ ↦ 1 / |y| ^ q) {y | (1 / 2 : ℝ) ≤ |y|} := by
  let mid : Set ℝ := {y | (1 / 2 : ℝ) ≤ |y| ∧ |y| ≤ 1}
  let outer : Set ℝ := {y | (1 : ℝ) ≤ |y|}
  have hmid_eq : mid = Icc (-1) (-(1 / 2)) ∪ Icc (1 / 2) 1 := by
    ext y
    simp only [mid, Set.mem_ofPred, mem_union, mem_Icc]
    constructor
    · intro ⟨h1, h2⟩
      rcases le_total y 0 with hy | hy
      · left
        rw [abs_of_nonpos hy] at h1 h2
        exact ⟨by linarith, by linarith⟩
      · right
        rw [abs_of_nonneg hy] at h1 h2
        exact ⟨h1, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · have hy : y ≤ 0 := h2.trans (by norm_num)
        rw [abs_of_nonpos hy]
        exact ⟨by linarith, by linarith⟩
      · rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ y)]
        exact ⟨h1, h2⟩
  have hunion : {y | (1 / 2 : ℝ) ≤ |y|} = mid ∪ outer := by
    ext y
    simp only [mid, outer, Set.mem_ofPred, mem_union]
    constructor
    · intro hy
      exact (le_or_gt |y| 1).elim (fun h ↦ Or.inl ⟨hy, h⟩) (fun h ↦ Or.inr h.le)
    · rintro (⟨hy, _⟩ | hy)
      · exact hy
      · exact (by norm_num : (1 / 2 : ℝ) ≤ 1).trans hy
  have hmid : IntegrableOn (fun y : ℝ ↦ 1 / |y| ^ q) mid := by
    have hbase : Continuous fun y : ℝ ↦ |y| ^ q :=
      (Real.continuous_rpow_const (by linarith : 0 ≤ q)).comp continuous_abs
    have hcont : ContinuousOn (fun y : ℝ ↦ 1 / |y| ^ q) mid :=
      continuousOn_const.div hbase.continuousOn fun y hy ↦
        (Real.rpow_pos_of_pos (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) hy.1) q).ne'
    exact hcont.integrableOn_compact (by rw [hmid_eq]; exact isCompact_Icc.union isCompact_Icc)
  have houter : IntegrableOn (fun y : ℝ ↦ 1 / |y| ^ q) outer := by
    have hmeas : MeasurableSet outer := measurableSet_Ici.preimage continuous_abs.measurable
    rw [← integrable_indicator_iff hmeas]
    have hfun : Measurable fun y : ℝ ↦ 1 / |y| ^ q :=
      Measurable.div measurable_const
        (((Real.continuous_rpow_const (q := q) (by linarith : 0 ≤ q)).comp continuous_abs).measurable)
    apply Integrable.mono' (integrable_inv_one_add_sq.const_mul (2 : ℝ))
      (hfun.indicator hmeas).aestronglyMeasurable
    refine Eventually.of_forall fun y ↦ ?_
    by_cases hy : y ∈ outer
    · rw [indicator_of_mem hy, Real.norm_eq_abs]
      have hy1 : (1 : ℝ) ≤ |y| := hy
      have hval : 0 ≤ 1 / |y| ^ q := by positivity
      rw [abs_of_nonneg hval]
      have hpow : |y| ^ (2 : ℝ) ≤ |y| ^ q := Real.rpow_le_rpow_of_exponent_le hy1 hq
      have hinv : 1 / |y| ^ q ≤ 1 / |y| ^ (2 : ℝ) :=
        div_le_div_of_nonneg_left zero_le_one
          (Real.rpow_pos_of_pos (by linarith : (0 : ℝ) < |y|) 2) hpow
      have hy2 : (1 : ℝ) ≤ y ^ 2 := by
        have := pow_le_pow_left₀ (zero_le_one : (0 : ℝ) ≤ 1) hy1 2
        simpa using this
      have hsq : 1 / |y| ^ (2 : ℝ) ≤ 2 * (1 + y ^ 2)⁻¹ := by
        rw [← div_eq_mul_inv, Real.rpow_two, sq_abs]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [hy2]
      exact hinv.trans hsq
    · rw [indicator_of_notMem hy, norm_zero]
      positivity
  rw [hunion, integrableOn_union]
  exact ⟨hmid, houter⟩


section ForwardMellin

variable (f : 𝓢(ℝ, ℂ)) (hf : ForwardSemiExponentialDecay f)

include hf

/-- Paper: Proposition B.2.1.5, p. 721. The Mellin integral converges
absolutely in the open right half-plane. -/
theorem mellinConvergent_of_forwardSemiExponentialDecay (s : ℂ) (hs : 0 < s.re) :
    MellinConvergent (fromLog f) s := by
  obtain ⟨g, hg⟩ := (forwardSemiExponentialDecay_iff_weighted_schwartz f).mp hf s.re hs.le
  exact mellinConvergent_of_integrable_logWeight f s
    ((g.integrable (μ := volume)).congr (Eventually.of_forall hg))

/-- Paper: Proposition B.2.1.5(1), p. 721. The Mellin transform is
holomorphic in the open right half-plane. -/
theorem differentiableOn_mellin_of_forwardSemiExponentialDecay :
    DifferentiableOn ℂ (mellin (fromLog f)) (Complex.re ⁻¹' Ioi 0) := by
  intro s hs
  have hs' : 0 < s.re := hs
  apply DifferentiableAt.differentiableWithinAt
  apply mellin_differentiableAt_of_isBigO_rpow (b := 0) (fromLog_locallyIntegrable f)
    (isBigO_fromLog_atTop f hf (A := s.re + 1) (by linarith)) (lt_add_one _) _ hs'
  apply Asymptotics.IsBigO.of_bound (SchwartzMap.seminorm ℂ 0 0 f)
  filter_upwards with t
  simpa using f.norm_le_seminorm ℂ (Real.log t)

/-- The weighted derivatives have uniform polynomial bounds as the weight varies in a compact
interval of nonnegative exponents. -/
private theorem forward_uniform_weighted_deriv_bound (a b : ℝ) (ha : 0 ≤ a)
    (k j : ℕ) : ∃ B : ℝ, ∀ σ ∈ Icc a b, ∀ x : ℝ,
      |x| ^ k * Real.exp (σ * x) * ‖iteratedDeriv j (f : ℝ → ℂ) x‖ ≤ B := by
  obtain ⟨A, hA⟩ := forward_weighted_deriv_bound hf ha k j
  by_cases hab : a ≤ b
  · obtain ⟨D, hD⟩ := forward_weighted_deriv_bound hf (ha.trans hab) k j
    refine ⟨max A D, fun σ hσ x ↦ ?_⟩
    by_cases hx : 0 ≤ x
    · calc
        _ ≤ |x| ^ k * Real.exp (b * x) * ‖iteratedDeriv j (f : ℝ → ℂ) x‖ := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hσ.2 hx)) (by positivity))
            (norm_nonneg _)
        _ ≤ D := hD x
        _ ≤ _ := le_max_right _ _
    · calc
        _ ≤ |x| ^ k * Real.exp (a * x) * ‖iteratedDeriv j (f : ℝ → ℂ) x‖ := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right hσ.1 (le_of_not_ge hx)))
              (by positivity)) (norm_nonneg _)
        _ ≤ A := hA x
        _ ≤ _ := le_max_left _ _
  · exact ⟨A, fun σ hσ ↦ (hab (hσ.1.trans hσ.2)).elim⟩

omit hf in
private theorem verticalPoint_re (σ y : ℝ) : (verticalPoint σ y).re = σ := by
  rw [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

omit hf in
private theorem verticalPoint_im (σ y : ℝ) : (verticalPoint σ y).im = y := by
  rw [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

omit hf in
private theorem norm_exp_verticalPoint_mul (σ y x : ℝ) :
    ‖Complex.exp ((verticalPoint σ y) * ↑x)‖ = Real.exp (σ * x) := by
  rw [Complex.norm_exp, Complex.mul_re, verticalPoint_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero]

omit hf in
/-- In logarithmic coordinates the Mellin integral is the Laplace transform of the profile. -/
private theorem mellin_fromLog_eq_integral_cexp (s : ℂ) :
    mellin (fromLog f) s = ∫ x : ℝ, (f : ℝ → ℂ) x * Complex.exp (s * ↑x) := by
  have hsub := integral_comp_exp (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) • f (Real.log t))
  rw [mellin, ← hsub]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp only [Real.log_exp, Complex.real_smul, smul_eq_mul]
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (Real.exp_pos x).ne'),
    ← Complex.ofReal_log (Real.exp_pos x).le, Real.log_exp, Complex.ofReal_exp]
  rw [← mul_assoc, ← Complex.exp_add, mul_comm]
  congr 1
  ring_nf

/-- A uniform multiple of `(1 + x ^ 2)⁻¹` dominates every nonnegative weight in the interval. -/
private theorem weighted_iteratedDeriv_le_inv_one_add_sq (a b : ℝ) (ha : 0 ≤ a) (j : ℕ) :
    ∃ C : ℝ, ∀ σ ∈ Icc a b, ∀ x : ℝ,
      Real.exp (σ * x) * ‖iteratedDeriv j (f : ℝ → ℂ) x‖ ≤ C * (1 + x ^ 2)⁻¹ := by
  obtain ⟨B0, hB0⟩ := forward_uniform_weighted_deriv_bound f hf a b ha (0 : ℕ) j
  obtain ⟨B2, hB2⟩ := forward_uniform_weighted_deriv_bound f hf a b ha 2 j
  refine ⟨B0 + B2, fun σ hσ x ↦ ?_⟩
  rw [← div_eq_mul_inv]
  refine (le_div_iff₀ (by positivity)).mpr ?_
  have h0 : Real.exp (σ * x) * ‖iteratedDeriv j (f : ℝ → ℂ) x‖ ≤ B0 := by
    simpa using hB0 σ hσ x
  have h2 : x ^ 2 * (Real.exp (σ * x) * ‖iteratedDeriv j (f : ℝ → ℂ) x‖) ≤ B2 := by
    simpa [sq_abs, mul_assoc] using hB2 σ hσ x
  calc
    Real.exp (σ * x) * ‖iteratedDeriv j (f : ℝ → ℂ) x‖ * (1 + x ^ 2)
      = Real.exp (σ * x) * ‖iteratedDeriv j (f : ℝ → ℂ) x‖ +
          x ^ 2 * (Real.exp (σ * x) * ‖iteratedDeriv j (f : ℝ → ℂ) x‖) := by ring
    _ ≤ B0 + B2 := add_le_add h0 h2

private theorem integrable_weighted_iteratedDeriv_norm (a b : ℝ) (ha : 0 ≤ a) (j : ℕ)
    {σ : ℝ} (hσ : σ ∈ Icc a b) :
    Integrable (fun x : ℝ ↦ Real.exp (σ * x) * ‖iteratedDeriv j (f : ℝ → ℂ) x‖) := by
  obtain ⟨C, hC⟩ := weighted_iteratedDeriv_le_inv_one_add_sq f hf a b ha j
  have hmeas : AEStronglyMeasurable
      (fun x : ℝ ↦ Real.exp (σ * x) * ‖iteratedDeriv j (f : ℝ → ℂ) x‖) volume :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (((f.smooth ⊤).continuous_iteratedDeriv j (by simp)).norm)).aestronglyMeasurable
  exact (integrable_inv_one_add_sq.const_mul C).mono_nonneg hmeas
    (Eventually.of_forall fun _ ↦ by positivity)
    (Eventually.of_forall fun x ↦ hC σ hσ x)

private theorem integral_norm_weighted_iteratedDeriv_bound (a b : ℝ) (ha : 0 ≤ a) (j : ℕ) :
    ∃ C : ℝ, ∀ σ ∈ Icc a b,
      ∫ x : ℝ, Real.exp (σ * x) * ‖iteratedDeriv j (f : ℝ → ℂ) x‖ ≤ C := by
  obtain ⟨B, hB⟩ := weighted_iteratedDeriv_le_inv_one_add_sq f hf a b ha j
  refine ⟨B * Real.pi, fun σ hσ ↦ ?_⟩
  have hdom : Integrable (fun x : ℝ ↦ B * (1 + x ^ 2)⁻¹) := integrable_inv_one_add_sq.const_mul B
  refine (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ by positivity) hdom
    (Eventually.of_forall fun x ↦ hB σ hσ x)).trans ?_
  rw [integral_const_mul, integral_univ_inv_one_add_sq]

private theorem integrable_cexp_mul_iteratedDeriv (a b : ℝ) (ha : 0 ≤ a)
    (σ y : ℝ) (hσ : σ ∈ Icc a b) (j : ℕ) :
    Integrable (fun x : ℝ ↦
      iteratedDeriv j (f : ℝ → ℂ) x * Complex.exp ((verticalPoint σ y) * ↑x)) := by
  refine (integrable_weighted_iteratedDeriv_norm f hf a b ha j hσ).mono ?_ ?_
  · refine Continuous.aestronglyMeasurable ?_
    refine (((f.smooth ⊤).continuous_iteratedDeriv j (by simp))).mul ?_
    exact Complex.continuous_exp.comp
      (continuous_const.mul (Complex.ofRealCLM.continuous.comp continuous_id))
  · filter_upwards with x
    rw [norm_mul, norm_exp_verticalPoint_mul, mul_comm, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]

/-- One integration by parts against the exponential, with vanishing boundary terms. -/
private theorem integral_cexp_mul_iteratedDeriv_succ (a b : ℝ) (ha : 0 < a)
    (σ y : ℝ) (hσ : σ ∈ Icc a b) (j : ℕ) :
    ∫ x : ℝ, iteratedDeriv j (f : ℝ → ℂ) x * Complex.exp ((verticalPoint σ y) * ↑x) =
      (-(verticalPoint σ y))⁻¹ *
        ∫ x : ℝ, iteratedDeriv (j + 1) (f : ℝ → ℂ) x *
          Complex.exp ((verticalPoint σ y) * ↑x) := by
  let s := verticalPoint σ y
  let u := fun t : ℝ ↦ iteratedDeriv j (f : ℝ → ℂ) t
  let u' := fun t : ℝ ↦ iteratedDeriv (j + 1) (f : ℝ → ℂ) t
  let v := fun t : ℝ ↦ Complex.exp (s * ↑t)
  let v' := fun t : ℝ ↦ s * Complex.exp (s * ↑t)
  have hs0 : s ≠ 0 := by
    have hσpos : (0 : ℝ) < σ := lt_of_lt_of_le ha hσ.1
    intro hs
    have : σ = 0 := by simpa [s, hs] using (verticalPoint_re σ y).symm
    exact hσpos.ne' this
  have hu (x : ℝ) : HasDerivAt u (u' x) x := by
    dsimp [u, u']
    rw [iteratedDeriv_succ]
    exact (((f.smooth ⊤).differentiable_iteratedDeriv j
      (ENat.natCast_lt_of_coe_top_le_withTop le_rfl j)) x).hasDerivAt
  have hv (x : ℝ) : HasDerivAt v (v' x) x := by
    dsimp [v, v']
    have hlin : HasDerivAt (fun t : ℝ ↦ s * ↑t) s x := by
      simpa [mul_one] using ((hasDerivAt_id x).ofReal_comp.const_mul s)
    simpa [mul_comm] using hlin.cexp
  have huv : Integrable (u * v) :=
    integrable_cexp_mul_iteratedDeriv f hf a b ha.le σ y hσ j
  have hu'v : Integrable (u' * v) :=
    integrable_cexp_mul_iteratedDeriv f hf a b ha.le σ y hσ (j + 1)
  have huv' : Integrable (u * v') := by
    have hfun : u * v' = fun x ↦ s * (u x * v x) := by
      funext x; simp only [Pi.mul_apply, v']; ring
    rw [hfun]
    exact huv.const_mul s
  have hparts : ∫ x, u x * v' x = -∫ x, u' x * v x :=
    integral_mul_deriv_eq_deriv_mul_of_integrable (fun x _ ↦ hu x) (fun x _ ↦ hv x) huv' hu'v huv
  have hsmul : ∫ x, u x * v' x = s * ∫ x, u x * v x := by
    have hfun : (fun x ↦ u x * v' x) = fun x ↦ s * (u x * v x) := by
      funext x; simp only [v']; ring
    rw [hfun]
    exact integral_const_mul s fun x ↦ u x * v x
  rw [hsmul] at hparts
  calc
    ∫ x, u x * v x = s⁻¹ * (s * ∫ x, u x * v x) := by
      rw [← mul_assoc, inv_mul_cancel₀ hs0, one_mul]
    _ = s⁻¹ * (-∫ x, u' x * v x) := by rw [hparts]
    _ = (-s)⁻¹ * ∫ x, u' x * v x := by rw [mul_neg, ← neg_mul, ← inv_neg]

private theorem integral_cexp_mul_eq_inv_pow_iteratedDeriv (a b : ℝ) (ha : 0 < a)
    (σ y : ℝ) (hσ : σ ∈ Icc a b) (n : ℕ) :
    ∫ x : ℝ, (f : ℝ → ℂ) x * Complex.exp ((verticalPoint σ y) * ↑x) =
      (-(verticalPoint σ y))⁻¹ ^ n *
        ∫ x : ℝ, iteratedDeriv n (f : ℝ → ℂ) x * Complex.exp ((verticalPoint σ y) * ↑x) := by
  induction n with
  | zero => simp [iteratedDeriv_zero]
  | succ n ih =>
    rw [ih, integral_cexp_mul_iteratedDeriv_succ f hf a b ha σ y hσ n, ← mul_assoc, ← pow_succ]

/-- Paper: Proposition B.2.1.5(2), p. 721. For each positive integer
power, one constant gives the vertical decay bound throughout the prescribed closed strip. -/
theorem mellin_heightBound_of_forwardSemiExponentialDecay
    (a b : ℝ) (ha : 0 < a) (hab : a < b) (N : ℕ) (hN : 1 ≤ N) :
    ∃ C > (0 : ℝ), heightBound (mellin (fromLog f)) (Icc a b) N C := by
  -- The estimate does not use `a < b` or `1 ≤ N` beyond the stated range.
  have _ := hab
  have _ := hN
  obtain ⟨B, hB⟩ := integral_norm_weighted_iteratedDeriv_bound f hf a b ha.le N
  refine ⟨max B 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun σ hσ y hy ↦ ?_⟩
  let s := verticalPoint σ y
  have hmeq := mellin_fromLog_eq_integral_cexp f s
  have hiter := integral_cexp_mul_eq_inv_pow_iteratedDeriv f hf a b ha σ y hσ N
  have hreal : ∫ x : ℝ, ‖iteratedDeriv N (f : ℝ → ℂ) x * Complex.exp (s * ↑x)‖ ≤ max B 1 := by
    have hpoint (x : ℝ) : ‖iteratedDeriv N (f : ℝ → ℂ) x * Complex.exp (s * ↑x)‖ =
        Real.exp (σ * x) * ‖iteratedDeriv N (f : ℝ → ℂ) x‖ := by
      rw [norm_mul, norm_exp_verticalPoint_mul, mul_comm]
    rw [integral_congr_ae (Eventually.of_forall hpoint)]
    exact (hB σ hσ).trans (le_max_left _ _)
  have hdecay : ‖s‖⁻¹ ^ N ≤ (|y| ^ N)⁻¹ := by
    have him : |y| ≤ ‖s‖ := by
      rw [← verticalPoint_im σ y]
      exact Complex.abs_im_le_norm s
    rw [← inv_pow]
    exact pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg _))
      (inv_anti₀ (abs_pos.mpr hy) him) N
  calc
    ‖mellin (fromLog f) s‖
      = ‖(-s)⁻¹‖ ^ N * ‖∫ x : ℝ, iteratedDeriv N (f : ℝ → ℂ) x * Complex.exp (s * ↑x)‖ := by
        rw [hmeq, hiter, norm_mul, norm_pow]
    _ = ‖s‖⁻¹ ^ N * ‖∫ x : ℝ, iteratedDeriv N (f : ℝ → ℂ) x * Complex.exp (s * ↑x)‖ := by
        rw [norm_inv, norm_neg]
    _ ≤ ‖s‖⁻¹ ^ N * ∫ x : ℝ, ‖iteratedDeriv N (f : ℝ → ℂ) x * Complex.exp (s * ↑x)‖ := by
        exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _)
          (pow_nonneg (inv_nonneg.mpr (norm_nonneg _)) _)
    _ ≤ (|y| ^ N)⁻¹ * ∫ x : ℝ, ‖iteratedDeriv N (f : ℝ → ℂ) x * Complex.exp (s * ↑x)‖ := by
        exact mul_le_mul_of_nonneg_right hdecay (integral_nonneg fun _ ↦ norm_nonneg _)
    _ ≤ (|y| ^ N)⁻¹ * max B 1 := by
        exact mul_le_mul_of_nonneg_left hreal (inv_nonneg.mpr (pow_nonneg (abs_nonneg _) _))
    _ = max B 1 / |y| ^ N := by rw [inv_mul_eq_div]

/-- Paper: Proposition B.2.1.5(3), p. 721. The Lᵖ norms on the vertical
lines admit the displayed central and tail bound, uniformly in the abscissa.
Deviation: The constant from part (2) is supplied with its bound. -/
theorem mellin_verticalLp_of_forwardSemiExponentialDecay
    (a b : ℝ) (ha : 0 < a) (hab : a < b) (p : ℝ) (hp : 1 ≤ p)
    (N : ℕ) (hN : 1 < N) (C : ℝ) (hC : heightBound (mellin (fromLog f)) (Icc a b) N C) :
    ∃ B > (0 : ℝ), ∀ σ ∈ Icc a b,
      eLpNorm (verticalTrace (mellin (fromLog f)) σ) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal ((B ^ p + C ^ p * lpTail p N) ^ (1 / p)) := by
  by_cases hC0 : 0 ≤ C
  · obtain ⟨ga, hga⟩ := (forwardSemiExponentialDecay_iff_weighted_schwartz f).mp hf a ha.le
    obtain ⟨gb, hgb⟩ := (forwardSemiExponentialDecay_iff_weighted_schwartz f).mp hf b
      (ha.le.trans hab.le)
    have hdom : Integrable fun x : ℝ ↦ ‖ga x‖ + ‖gb x‖ :=
      ((ga.integrable (μ := volume)).norm.add (gb.integrable (μ := volume)).norm)
    let M : ℝ := ∫ x : ℝ, ‖ga x‖ + ‖gb x‖
    have hM0 : 0 ≤ M := integral_nonneg fun _ ↦ add_nonneg (norm_nonneg _) (norm_nonneg _)
    have hga_norm (x : ℝ) : ‖ga x‖ = Real.exp (a * x) * ‖f x‖ := by
      rw [hga, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hgb_norm (x : ℝ) : ‖gb x‖ = Real.exp (b * x) * ‖f x‖ := by
      rw [hgb, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hpoint (σ : ℝ) (hσ : σ ∈ Icc a b) (y : ℝ) :
        ‖mellin (fromLog f) (verticalPoint σ y)‖ ≤ M := by
      rw [mellin_fromLog_eq_integral_exp (⇑f)]
      refine norm_integral_le_of_norm_le hdom (Eventually.of_forall fun x ↦ ?_)
      rw [norm_mul, Complex.norm_exp]
      have hre : (((σ : ℂ) + (y : ℂ) * Complex.I) * (x : ℂ)).re = σ * x := by
        simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero,
          sub_zero, add_zero, mul_one]
      rw [hre]
      rcases le_total x 0 with hx | hx
      · exact (mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right hσ.1 hx)) (norm_nonneg _)).trans
          (by rw [← hga_norm]; exact le_add_of_nonneg_right (norm_nonneg _))
      · exact (mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hσ.2 hx)) (norm_nonneg _)).trans
          (by rw [← hgb_norm]; exact le_add_of_nonneg_left (norm_nonneg _))
    refine ⟨M + 1, by linarith, fun σ hσ ↦ ?_⟩
    let φ : ℝ → ℂ := verticalTrace (mellin (fromLog f)) σ
    have hcont : Continuous φ := by
      refine (differentiableOn_mellin_of_forwardSemiExponentialDecay f hf).continuousOn.comp_continuous
        (continuous_const.add (Continuous.mul Complex.continuous_ofReal continuous_const)) ?_
      intro y
      rw [Set.mem_preimage, Set.mem_Ioi]
      have hre : ((σ : ℂ) + (y : ℂ) * Complex.I).re = σ := by
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
      rw [hre]
      exact ha.trans_le hσ.1
    let center : Set ℝ := Icc (-(1 / 2 : ℝ)) (1 / 2)
    let tailSet : Set ℝ := {y | 1 / 2 ≤ |y|}
    let bound : ℝ → ℝ := fun y ↦
      center.indicator (fun _ ↦ M ^ p) y +
        tailSet.indicator (fun y ↦ C ^ p * (1 / |y| ^ (p * (N : ℝ)))) y
    have hpointwise (y : ℝ) : ‖φ y‖ ^ p ≤ bound y := by
      by_cases hy : |y| ≤ 1 / 2
      · have hmemc : y ∈ center := (abs_le.mp hy)
        have htailnn : 0 ≤ tailSet.indicator (fun y ↦ C ^ p * (1 / |y| ^ (p * (N : ℝ)))) y := by
          by_cases hyt : y ∈ tailSet
          · rw [indicator_of_mem hyt]
            positivity
          · rw [indicator_of_notMem hyt]
        calc ‖φ y‖ ^ p
          _ ≤ M ^ p := Real.rpow_le_rpow (norm_nonneg _) (hpoint σ hσ y) (by linarith)
          _ ≤ bound y := by
            have hb : bound y = M ^ p +
                tailSet.indicator (fun y ↦ C ^ p * (1 / |y| ^ (p * (N : ℝ)))) y := by
              simp [bound, indicator_of_mem hmemc]
            rw [hb]
            exact le_add_of_nonneg_right htailnn
      · have hy0 : y ≠ 0 := by
          intro hy0
          simp [hy0, abs_zero] at hy
        have hmemt : y ∈ tailSet := (lt_of_not_ge hy).le
        have hnot : y ∉ center := by
          intro hc
          exact hy (abs_le.mpr hc)
        have hrepr : (C / |y| ^ N) ^ p = C ^ p * (1 / |y| ^ (p * (N : ℝ))) := by
          have hyabs : 0 ≤ |y| := abs_nonneg y
          calc (C / |y| ^ N) ^ p
            _ = C ^ p / (|y| ^ N) ^ p := Real.div_rpow hC0 (pow_nonneg hyabs N) p
            _ = C ^ p / (|y| ^ (N : ℝ)) ^ p := by rw [← Real.rpow_natCast]
            _ = C ^ p / |y| ^ ((N : ℝ) * p) := by rw [← Real.rpow_mul hyabs]
            _ = C ^ p / |y| ^ (p * (N : ℝ)) := by rw [mul_comm]
            _ = C ^ p * (1 / |y| ^ (p * (N : ℝ))) := by rw [div_eq_mul_one_div]
        calc ‖φ y‖ ^ p
          _ ≤ (C / |y| ^ N) ^ p :=
            Real.rpow_le_rpow (norm_nonneg _) (hC σ hσ y hy0) (by linarith)
          _ = C ^ p * (1 / |y| ^ (p * (N : ℝ))) := hrepr
          _ = bound y := by simp [bound, indicator_of_notMem hnot, indicator_of_mem hmemt]
    have hcenterMeas : MeasurableSet center := measurableSet_Icc
    have htailMeas : MeasurableSet tailSet := measurableSet_Ici.preimage continuous_abs.measurable
    have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast Nat.succ_le_of_lt hN
    have hq : 2 ≤ p * (N : ℝ) := by
      simpa using (mul_le_mul hp hN2 zero_le_two (by linarith : (0 : ℝ) ≤ p))
    have htailOn : IntegrableOn (fun y : ℝ ↦ 1 / |y| ^ (p * (N : ℝ))) tailSet :=
      integrableOn_one_div_abs_rpow_large hq
    have htailScaled : IntegrableOn (fun y : ℝ ↦ C ^ p * (1 / |y| ^ (p * (N : ℝ)))) tailSet := by
      rw [IntegrableOn] at htailOn ⊢
      exact htailOn.const_mul (C ^ p)
    have hintCenter : Integrable (center.indicator fun _ : ℝ ↦ M ^ p) := by
      rw [integrable_indicator_iff hcenterMeas]
      exact integrableOn_const (by simp [center, Real.volume_Icc, ENNReal.ofReal_ne_top])
    have hintTail : Integrable (tailSet.indicator fun y : ℝ ↦
        C ^ p * (1 / |y| ^ (p * (N : ℝ)))) :=
      htailScaled.integrable_indicator htailMeas
    have hintBound : Integrable bound := hintCenter.add hintTail
    have hboundInt : ∫ y, bound y = M ^ p + C ^ p * lpTail p N := by
      have hsum : ∀ y, bound y = center.indicator (fun _ : ℝ ↦ M ^ p) y +
          tailSet.indicator (fun y : ℝ ↦ C ^ p * (1 / |y| ^ (p * (N : ℝ)))) y :=
        fun _ ↦ rfl
      rw [integral_congr_ae (Eventually.of_forall hsum), integral_add hintCenter hintTail]
      congr 1
      · rw [integral_indicator hcenterMeas, setIntegral_const,
          Real.volume_real_Icc_of_le (by norm_num : (-(1 / 2 : ℝ)) ≤ 1 / 2), smul_eq_mul]
        norm_num
      · rw [integral_indicator htailMeas, integral_const_mul]
    have hintφ : Integrable fun y : ℝ ↦ ‖φ y‖ ^ p := by
      apply Integrable.mono' hintBound
        (((Real.continuous_rpow_const (by linarith : 0 ≤ p)).comp hcont.norm).aestronglyMeasurable)
      refine Eventually.of_forall fun y ↦ ?_
      simp only [Function.comp_apply]
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
      exact hpointwise y
    have hppos : 0 < p := by linarith
    have hmem : MemLp φ (ENNReal.ofReal p) := by
      rw [← integrable_norm_rpow_iff hcont.aestronglyMeasurable
        (ne_of_gt (ENNReal.ofReal_pos.mpr hppos)) ENNReal.ofReal_ne_top]
      simpa [ENNReal.toReal_ofReal hppos.le] using hintφ
    rw [MemLp.eLpNorm_eq_integral_rpow_norm (ne_of_gt (ENNReal.ofReal_pos.mpr hppos))
      ENNReal.ofReal_ne_top hmem]
    simp only [ENNReal.toReal_ofReal hppos.le, inv_eq_one_div]
    refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) ?_ (by positivity))
    calc ∫ y, ‖φ y‖ ^ p
      _ ≤ ∫ y, bound y := integral_mono_of_nonneg
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hintBound
        (Eventually.of_forall hpointwise)
      _ = M ^ p + C ^ p * lpTail p N := hboundInt
      _ ≤ (M + 1) ^ p + C ^ p * lpTail p N :=
        add_le_add_left (Real.rpow_le_rpow hM0 (le_add_of_nonneg_right zero_le_one)
          (le_trans zero_le_one hp)) _
  · have hCneg : C < 0 := lt_of_not_ge hC0
    refine ⟨1, one_pos, fun σ hσ ↦ ?_⟩
    rw [eLpNorm_zero_of_ae_eNorm_zero (μ := volume)]
    · exact zero_le
    · have hne : ∀ᵐ y : ℝ ∂volume, y ≠ 0 := by
        rw [ae_iff]
        simp [measure_singleton]
      filter_upwards [hne] with y hy
      have hnorm0 : ‖mellin (fromLog f) (verticalPoint σ y)‖ = 0 := by
        have hlt : C / |y| ^ N < 0 :=
          div_neg_of_neg_of_pos hCneg (pow_pos (abs_pos.mpr hy) N)
        linarith [norm_nonneg (mellin (fromLog f) (verticalPoint σ y)), hC σ hσ y hy]
      rw [← ofReal_norm, hnorm0, ENNReal.ofReal_zero]

end ForwardMellin

/-- Paper: Lemma B.2.1.6, p. 722. Iterating the Euler derivative
before the exponential change of variables gives the ordinary iterated derivative afterwards. -/
theorem iterate_eulerDeriv_comp_exp (φ : ℝ → ℂ) (hφ : ContDiffOn ℝ ∞ φ (Ioi 0))
    (N : ℕ) (hN : 1 ≤ N) (x : ℝ) :
    ((fun g : ℝ → ℂ ↦ fun t ↦ (t : ℂ) * deriv g t)^[N]) φ (Real.exp x) =
      iteratedDeriv N (fun u : ℝ ↦ φ (Real.exp u)) x := by
  clear hN
  induction N generalizing φ x with
  | zero => simp
  | succ N ih =>
    have hderiv : ContDiffOn ℝ ∞ (fun t : ℝ ↦ (t : ℂ) * deriv φ t) (Ioi 0) :=
      (Complex.ofRealCLM.contDiff.contDiffOn).mul
        ((hφ.derivWithin (uniqueDiffOn_Ioi 0) le_rfl).congr
          fun t ht ↦ (derivWithin_of_isOpen isOpen_Ioi ht).symm)
    have hchain : (fun u : ℝ ↦ ((Real.exp u : ℝ) : ℂ) * deriv φ (Real.exp u)) =
        deriv (fun u : ℝ ↦ φ (Real.exp u)) := by
      funext u
      have hφu : HasDerivAt φ (deriv φ (Real.exp u)) (Real.exp u) :=
        ((hφ.differentiableOn (by simp)).differentiableAt
          (isOpen_Ioi.mem_nhds (Real.exp_pos u))).hasDerivAt
      have h := HasDerivAt.scomp u hφu (Real.hasDerivAt_exp u)
      exact (Complex.real_smul.symm.trans h.deriv.symm)
    rw [Function.iterate_succ_apply, ih _ hderiv, hchain, ← iteratedDeriv_succ']

section AsymptoticMellin

open Complex

private def cpowLog (a : ℂ) (n : ℕ) : ℝ → ℂ :=
  fun t => (t : ℂ) ^ a * (Real.log t : ℂ) ^ n

private def cpowLogInd (a : ℂ) (n : ℕ) : ℝ → ℂ :=
  (Ioc (0 : ℝ) 1).indicator (cpowLog a n)

private theorem continuousOn_cpowLog (a : ℂ) (n : ℕ) :
    ContinuousOn (cpowLog a n) (Ioi 0) := by
  refine ContinuousOn.mul ?_ ?_
  · intro t ht
    exact (continuousAt_ofReal_cpow_const t a (Or.inr ht.ne')).continuousWithinAt
  · refine ContinuousOn.pow ?_ _
    exact continuous_ofReal.comp_continuousOn
      (Real.continuousOn_log.mono fun t ht => ht.ne')

private theorem isBigO_cpowLog_nhdsGT (a : ℂ) (n : ℕ) {b : ℝ} (hb : -a.re < b) :
    cpowLog a n =O[𝓝[>] (0 : ℝ)] (fun t : ℝ => t ^ (-b)) := by
  refine Asymptotics.IsBigO.of_bound 1 ?_
  have hlim : Tendsto (fun t : ℝ => |Real.log t| ^ (n : ℝ) * t ^ (a.re + b)) (𝓝[>] 0) (𝓝 0) := by
    have hs : -(a.re + b) < 0 := by linarith
    refine (isLittleO_abs_log_rpow_rpow_nhdsGT_zero (n : ℝ) hs).tendsto_div_nhds_zero.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [div_eq_mul_inv, Real.rpow_neg ht.le, inv_inv]
  have hratio : (fun t : ℝ => ‖cpowLog a n t‖ / t ^ (-b)) =ᶠ[𝓝[>] 0]
      fun t => |Real.log t| ^ (n : ℝ) * t ^ (a.re + b) := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp only [cpowLog, norm_mul, norm_cpow_eq_rpow_re_of_pos ht, norm_pow, norm_real,
      Real.norm_eq_abs]
    rw [div_eq_mul_inv, ← Real.rpow_natCast |Real.log t| n, Real.rpow_neg ht.le, inv_inv,
      mul_right_comm, ← Real.rpow_add ht]
    ac_rfl
  have hlim' := hlim.congr' hratio.symm
  filter_upwards [hlim'.eventually (Iio_mem_nhds (zero_lt_one : (0 : ℝ) < 1)),
      self_mem_nhdsWithin] with t ht (hpos : 0 < t)
  have hden : 0 < t ^ (-b) := Real.rpow_pos_of_pos hpos _
  have hlt : ‖cpowLog a n t‖ / t ^ (-b) < 1 := ht
  rw [div_lt_one hden] at hlt
  have hnorm : ‖(t : ℝ) ^ (-b)‖ = t ^ (-b) :=
    Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _)
  simpa [hnorm, one_mul] using hlt.le

private theorem isBigO_cpowLogInd_nhdsGT (a : ℂ) (n : ℕ) {b : ℝ} (hb : -a.re < b) :
    cpowLogInd a n =O[𝓝[>] (0 : ℝ)] (fun t : ℝ => t ^ (-b)) := by
  have hEq : cpowLogInd a n =ᶠ[𝓝[>] (0 : ℝ)] cpowLog a n := by
    filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
    have ht' : t ∈ Ioc (0 : ℝ) 1 := ⟨ht.1, ht.2.le⟩
    simp [cpowLogInd, indicator_of_mem ht']
  exact (isBigO_cpowLog_nhdsGT a n hb).congr' hEq.symm .rfl

private theorem isBigO_cpowLogInd_atTop (a : ℂ) (n : ℕ) (c : ℝ) :
    cpowLogInd a n =O[atTop] (fun t : ℝ => t ^ c) := by
  refine Asymptotics.IsBigO.of_bound 0 ?_
  filter_upwards [eventually_gt_atTop 1] with t ht
  have hnot : t ∉ Ioc (0 : ℝ) 1 := fun h => lt_irrefl (1 : ℝ) (ht.trans_le h.2)
  simp [cpowLogInd, indicator_of_notMem hnot]

private theorem locallyIntegrableOn_indicator_Ioc {g : ℝ → ℂ} (hg : ContinuousOn g (Ioi 0)) :
    LocallyIntegrableOn ((Ioc (0 : ℝ) 1).indicator g) (Ioi 0) := by
  intro x hx
  have hx0 : 0 < x := hx
  refine ⟨Ioo (x / 2) (x + 1), mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds (by linarith) (by linarith)),
    ?_⟩
  have hIcc : Icc (x / 2) (x + 1) ⊆ Ioi 0 := by
    intro t ht
    exact lt_of_lt_of_le (half_pos hx0) ht.1
  have hgcont : ContinuousOn g (Icc (x / 2) (x + 1)) := hg.mono hIcc
  have hint : IntegrableOn g (Icc (x / 2) (x + 1)) :=
    hgcont.integrableOn_compact isCompact_Icc
  have hsub : Ioc (0 : ℝ) 1 ∩ Ioo (x / 2) (x + 1) ⊆ Icc (x / 2) (x + 1) := by
    intro t ht
    exact ⟨le_of_lt ht.2.1, le_of_lt ht.2.2⟩
  simpa using (integrableOn_indicator_iff measurableSet_Ioc.nullMeasurableSet).2 (hint.mono_set hsub)

private theorem locallyIntegrableOn_cpowLogInd (a : ℂ) (n : ℕ) :
    LocallyIntegrableOn (cpowLogInd a n) (Ioi 0) :=
  locallyIntegrableOn_indicator_Ioc (continuousOn_cpowLog a n)

private theorem log_mul_cpowLogInd (a : ℂ) (n : ℕ) :
    (fun t : ℝ => (Real.log t : ℂ) * cpowLogInd a n t) = cpowLogInd a (n + 1) := by
  funext t
  by_cases ht : t ∈ Ioc (0 : ℝ) 1
  · simp only [cpowLogInd, indicator_of_mem ht, cpowLog]
    calc
      (Real.log t : ℂ) * ((t : ℂ) ^ a * (Real.log t : ℂ) ^ n)
          = (t : ℂ) ^ a * ((Real.log t : ℂ) * (Real.log t : ℂ) ^ n) := by ring
      _ = (t : ℂ) ^ a * (Real.log t : ℂ) ^ (n + 1) := by rw [← pow_succ']
  · simp [cpowLogInd, indicator_of_notMem ht]

private theorem hasMellin_cpowLogInd (a : ℂ) (n : ℕ) {s : ℂ} (hs : 0 < s.re + a.re) :
    HasMellin (cpowLogInd a n) s
      ((-1 : ℂ) ^ n * (n.factorial : ℂ) * (s + a) ^ (-(n : ℤ) - 1)) := by
  have hhalf : IsOpen {z : ℂ | 0 < z.re + a.re} := by
    have hEq : {z : ℂ | 0 < z.re + a.re} = (fun z : ℂ => z.re + a.re) ⁻¹' Ioi 0 := by
      ext z; rfl
    rw [hEq]
    exact isOpen_Ioi.preimage (continuous_re.add continuous_const)
  have key : ∀ n : ℕ, ∀ s : ℂ, 0 < s.re + a.re →
      HasMellin (cpowLogInd a n) s (iteratedDeriv n (fun z : ℂ => (z + a)⁻¹) s) := by
    intro n
    induction n with
    | zero =>
      intro s hs
      have h0 := hasMellin_cpow_Ioc a hs
      have hfun : cpowLogInd a 0 = (Ioc (0 : ℝ) 1).indicator (fun t : ℝ => (t : ℂ) ^ a) := by
        funext t
        by_cases ht : t ∈ Ioc (0 : ℝ) 1
        · rw [cpowLogInd, indicator_of_mem ht, indicator_of_mem ht, cpowLog, pow_zero, mul_one]
        · rw [cpowLogInd, indicator_of_notMem ht, indicator_of_notMem ht]
      refine ⟨?_, ?_⟩
      · rw [hfun]; exact h0.1
      · rw [hfun, iteratedDeriv_zero, inv_eq_one_div]; exact h0.2
    | succ n ih =>
      intro s hs
      have hloc := locallyIntegrableOn_cpowLogInd a n
      have htop := isBigO_cpowLogInd_atTop a n (-(s.re + 1))
      set b0 : ℝ := (-a.re + s.re) / 2
      have hb0_lt : b0 < s.re := by dsimp [b0]; linarith
      have hb0_gt : -a.re < b0 := by dsimp [b0]; linarith
      have hbot := isBigO_cpowLogInd_nhdsGT a n hb0_gt
      have hder := mellin_hasDerivAt_of_isBigO_rpow (a := s.re + 1) (b := b0)
        hloc htop (by linarith) hbot hb0_lt
      have hsmul := log_mul_cpowLogInd a n
      have hHas : HasDerivAt (mellin (cpowLogInd a n)) (mellin (cpowLogInd a (n + 1)) s) s := by
        simpa [hsmul, real_smul] using hder.2
      have hconv : MellinConvergent (cpowLogInd a (n + 1)) s := by
        simpa [hsmul, real_smul] using hder.1
      have hagree : mellin (cpowLogInd a n) =ᶠ[𝓝 s]
          iteratedDeriv n (fun z : ℂ => (z + a)⁻¹) := by
        filter_upwards [hhalf.mem_nhds hs] with z hz
        exact (ih z hz).2
      refine ⟨hconv, ?_⟩
      rw [← hHas.deriv, hagree.deriv_eq, ← iteratedDeriv_succ]
  have hkey := key n s hs
  have hform : iteratedDeriv n (fun z : ℂ => (z + a)⁻¹) s =
      (-1 : ℂ) ^ n * (n.factorial : ℂ) * (s + a) ^ (-(n : ℤ) - 1) := by
    rw [iteratedDeriv_eq_iterate]
    have hlin := congr_fun (iter_deriv_inv_linear n (1 : ℂ) a) s
    simpa [show (-1 - (n : ℤ) = -(n : ℤ) - 1) by ring] using hlin
  simpa [hform] using hkey

private theorem hasMellin_finset_sum {ι : Type*} (p : Finset ι) (f : ι → ℝ → ℂ) (v : ι → ℂ)
    (s : ℂ) (h : ∀ i ∈ p, HasMellin (f i) s (v i)) :
    HasMellin (fun t => ∑ i ∈ p, f i t) s (∑ i ∈ p, v i) := by
  classical
  induction p using Finset.induction with
  | empty =>
    refine ⟨?_, ?_⟩
    · simp only [Finset.sum_empty, MellinConvergent, smul_zero]
      exact integrableOn_zero
    · simp [mellin, Finset.sum_empty]
  | insert i p hi ih =>
    have hfun : (fun t => ∑ j ∈ insert i p, f j t) = fun t => f i t + ∑ j ∈ p, f j t := by
      funext t
      rw [Finset.sum_insert hi]
    have hval : (∑ j ∈ insert i p, v j) = v i + ∑ j ∈ p, v j := Finset.sum_insert hi
    rw [hfun, hval]
    have hi' := h i (Finset.mem_insert_self i p)
    have hp := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    have Hadd := hasMellin_add hi'.1 hp.1
    rw [hi'.2, hp.2] at Hadd
    exact Hadd

private theorem exists_lt_withTop {x : ℝ} {b : WithTop ℝ} (hx : (x : WithTop ℝ) < b) :
    ∃ σ : ℝ, x < σ ∧ (σ : WithTop ℝ) < b := by
  cases b with
  | top =>
    exact ⟨x + 1, by linarith, WithTop.coe_lt_top _⟩
  | coe B =>
    have hxB : x < B := by simpa [WithTop.coe_lt_coe] using hx
    refine ⟨(x + B) / 2, by linarith, ?_⟩
    simpa [WithTop.coe_lt_coe] using (by linarith : (x + B) / 2 < B)

private theorem isOpen_reStrip (A : ℝ) (b : WithTop ℝ) :
    IsOpen {s : ℂ | A < s.re ∧ (s.re : WithTop ℝ) < b} := by
  have hset : IsOpen {x : ℝ | A < x ∧ (x : WithTop ℝ) < b} := by
    cases b with
    | top =>
      have hEq : {x : ℝ | A < x ∧ (x : WithTop ℝ) < ⊤} = Ioi A := by
        ext x
        simp [WithTop.coe_lt_top]
      rw [hEq]
      exact isOpen_Ioi
    | coe B =>
      have hEq : {x : ℝ | A < x ∧ (x : WithTop ℝ) < B} = Ioo A B := by
        ext x
        simp [WithTop.coe_lt_coe]
      rw [hEq]
      exact isOpen_Ioo
  convert hset.preimage continuous_re using 1
  ext s
  simp

/-- A weighted strip bound gives uniform inverse-power decay in the height. -/
private theorem mellinAsymptotic_height {F : ℂ → ℂ} {c d β : ℝ} {C : ℝ}
    (hβ : 0 ≤ β)
    (h : ∀ᶠ y : ℝ in atAbsInfty, ∀ σ ∈ Icc c d,
      ‖verticalPoint σ y‖ ^ β * ‖F (verticalPoint σ y)‖ ≤ C) :
    ∀ᶠ y : ℝ in atAbsInfty, ∀ σ ∈ Icc c d,
      ‖F (verticalPoint σ y)‖ ≤ max C 0 * |y| ^ (-β) := by
  have hy : Tendsto (abs : ℝ → ℝ) atAbsInfty atTop := tendsto_comap
  filter_upwards [h, hy.eventually (eventually_gt_atTop 0)] with y hFy hy0 σ hσ
  have hnorm : |y| ≤ ‖verticalPoint σ y‖ := by
    simpa only [verticalPoint_im] using abs_im_le_norm (verticalPoint σ y)
  rw [Real.rpow_neg hy0.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hy0 β), mul_comm]
  exact (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hy0.le hnorm hβ) (norm_nonneg _)).trans
    ((hFy σ hσ).trans (le_max_left _ _))

/-- Continuous vertical traces with power decay of exponent greater than one are integrable. -/
private theorem mellinAsymptotic_integrable {f : ℝ → ℂ} {C β : ℝ} (hβ : 1 < β)
    (hf : Continuous f) (hC : 0 ≤ C)
    (h : ∀ᶠ y : ℝ in atAbsInfty, ‖f y‖ ≤ C * |y| ^ (-β)) :
    Integrable f := by
  have hmodel : Integrable (fun y : ℝ ↦ (1 + ‖y‖) ^ (-β)) := by
    apply integrable_one_add_norm
    simpa using hβ
  apply hf.locallyIntegrable.integrable_of_isBigO_cocompact _ (hmodel.integrableAtFilter _)
  rw [cocompact_eq_atBot_atTop, ← comap_abs_atTop]
  apply Asymptotics.IsBigO.of_bound (C * (2 : ℝ) ^ β)
  have hy : Tendsto (abs : ℝ → ℝ) atAbsInfty atTop := tendsto_comap
  filter_upwards [h, hy.eventually (eventually_ge_atTop 1)] with y hFy hy1
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _), Real.norm_eq_abs]
  refine hFy.trans ?_
  rw [Real.rpow_neg (abs_nonneg _), Real.rpow_neg (by positivity : 0 ≤ 1 + |y|)]
  have hpos : 0 < |y| := zero_lt_one.trans_le hy1
  rw [← div_eq_mul_inv, ← div_eq_mul_inv,
    div_le_div_iff₀ (Real.rpow_pos_of_pos hpos _) (Real.rpow_pos_of_pos (by positivity) _),
    mul_assoc, ← Real.mul_rpow zero_le_two hpos.le]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (by linarith)
    (zero_le_one.trans hβ.le)) hC

/-- The Mellin kernel has constant modulus on a vertical line. -/
private theorem mellinAsymptotic_norm_kernel {t : ℝ} (ht : 0 < t) (σ y : ℝ) :
    ‖(t : ℂ) ^ (-verticalPoint σ y)‖ = t ^ (-σ) := by
  rw [norm_cpow_eq_rpow_re_of_pos ht, neg_re, verticalPoint_re]

open scoped Interval in
/-- The weighted Mellin integrand has vanishing horizontal integrals over the strip. -/
private theorem mellinAsymptotic_horizontal {F : ℂ → ℂ} {c d C β t : ℝ}
    (ht : 0 < t) (ht₁ : t ≤ 1) (hcd : c ≤ d) (hβ : 0 < β)
    (h : ∀ᶠ y : ℝ in atAbsInfty, ∀ σ ∈ Icc c d,
      ‖F (verticalPoint σ y)‖ ≤ C * |y| ^ (-β)) :
    Tendsto (fun y : ℝ ↦ ∫ x in c..d, (t : ℂ) ^ (-verticalPoint x y) * F (verticalPoint x y))
      atAbsInfty (𝓝 0) := by
  have habs : Tendsto (abs : ℝ → ℝ) atAbsInfty atTop := tendsto_comap
  apply squeeze_zero_norm'
  · filter_upwards [h] with y hy
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    have hx' := Ioc_subset_Icc_self ((uIoc_of_le hcd) ▸ hx)
    rw [norm_mul, mellinAsymptotic_norm_kernel ht]
    have hpow : t ^ (-x) ≤ t ^ (-d) :=
      Real.rpow_le_rpow_of_exponent_ge ht ht₁ (neg_le_neg hx'.2)
    exact mul_le_mul hpow (hy x hx') (norm_nonneg _) (Real.rpow_nonneg ht.le _)
  · simpa only [Function.comp_apply, mul_zero, zero_mul, mul_assoc] using
      (((tendsto_rpow_neg_atTop hβ).comp habs).const_mul (t ^ (-d) * C)).mul_const |d - c|

/-- Subtracting the Taylor polynomial of a pole numerator gives a holomorphic remainder. -/
private theorem mellinAsymptotic_polar {f G : ℂ → ℂ} {p : ℂ} {n : ℕ}
    (hG : AnalyticAt ℂ G p)
    (hf : f =ᶠ[𝓝[≠] p] fun z ↦ G z * (z - p) ^ (-(↑(n + 1) : ℤ))) :
    ∃ H : ℂ → ℂ, AnalyticAt ℂ H p ∧ f =ᶠ[𝓝[≠] p] fun z ↦ H z +
      ∑ j ∈ Finset.range (n + 1), iteratedDeriv j G p / (j.factorial : ℂ) *
        (z - p) ^ ((j : ℤ) - ↑(n + 1)) := by
  obtain ⟨r, hr, hGa⟩ := hG.exists_ball_analyticOnNhd
  have hp : p ∈ Metric.ball p r := Metric.mem_ball_self hr
  obtain ⟨H, hHd, hTaylor⟩ := Baker.holomorphic_taylor_expansion G (Metric.ball p r) p n
    Metric.isOpen_ball hGa.differentiableOn hp
  have hball : Metric.ball p r ∈ 𝓝[≠] p := mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds p hr)
  refine ⟨H, hHd.analyticAt (Metric.ball_mem_nhds p hr), ?_⟩
  filter_upwards [hf, hball, self_mem_nhdsWithin (a := p) (s := ({p}ᶜ : Set ℂ))] with z hz hzball hzne
  have hne : z - p ≠ 0 := sub_ne_zero.mpr (mem_compl_singleton_iff.mp hzne)
  have hpow (j : ℕ) :
      (z - p) ^ j * (z - p) ^ (-(↑(n + 1) : ℤ)) = (z - p) ^ ((j : ℤ) - ↑(n + 1)) := by
    rw [← zpow_natCast, ← zpow_add₀ hne, sub_eq_add_neg (j : ℤ)]
  have hrem : (z - p) ^ (n + 1) * H z * (z - p) ^ (-(↑(n + 1) : ℤ)) = H z := by
    rw [mul_right_comm, hpow, sub_self, zpow_zero, one_mul]
  rw [hz, hTaylor z hzball, add_mul, Finset.sum_mul, hrem, add_comm _ (H z)]
  simp only [mul_assoc, hpow]

/-- The rectangle integral is the sum of the coefficients of the simple-pole terms
in the Taylor expansions of the pole numerators, multiplied by 2πi. -/
private theorem mellinAsymptotic_rectangle {f : ℂ → ℂ} {z w : ℂ} (hz : z.re ≤ w.re) (hw : z.im ≤ w.im)
    (poles : Finset ℂ) (n : ℂ → ℕ) (G : ℂ → ℂ → ℂ)
    (hIn : ∀ α ∈ poles, -α ∈ Ioo z.re w.re ×ℂ Ioo z.im w.im)
    (hF : MeromorphicOn f (Icc z.re w.re ×ℂ Icc z.im w.im))
    (hReg : ∀ x ∈ Icc z.re w.re ×ℂ Icc z.im w.im, -x ∉ poles → AnalyticAt ℂ f x)
    (hG : ∀ α ∈ poles, AnalyticAt ℂ (G α) (-α))
    (he : ∀ α ∈ poles, f =ᶠ[𝓝[≠] (-α)] fun s ↦ G α s * (s - (-α)) ^ (-(↑(n α + 1) : ℤ))) :
    rectangleIntegral f z w =
      (2 * (Real.pi : ℂ) * I) *
        ∑ α ∈ poles, iteratedDeriv (n α) (G α) (-α) / ((n α).factorial : ℂ) := by
  classical
  let K := Icc z.re w.re ×ℂ Icc z.im w.im
  let U := Ioo z.re w.re ×ℂ Ioo z.im w.im
  choose! H hH hLocal using fun α hα ↦ mellinAsymptotic_polar (hG α hα) (he α hα)
  let P (α s : ℂ) :=
    ∑ j ∈ Finset.range (n α + 1), iteratedDeriv j (G α) (-α) / (j.factorial : ℂ) *
      (s - (-α)) ^ ((j : ℤ) - ↑(n α + 1))
  let Q (s : ℂ) := ∑ α ∈ poles, P α s
  let D (s : ℂ) := f s - Q s
  let R := toMeromorphicNFOn D K
  have hPan (α x : ℂ) (hne : x ≠ -α) : AnalyticAt ℂ (P α) x :=
    (Finset.range _).analyticAt_fun_sum fun j _ ↦ analyticAt_const.mul
      ((analyticAt_id.sub analyticAt_const).zpow (sub_ne_zero.mpr hne))
  have hQmero : MeromorphicOn Q K := by
    apply MeromorphicOn.fun_sum
    intro α _
    apply MeromorphicOn.fun_sum
    intro j _ x _
    exact (MeromorphicAt.const _ x).mul
      ((analyticAt_id.sub (analyticAt_const (v := -α))).meromorphicAt.fun_zpow _)
  have hDmero : MeromorphicOn D K := hF.fun_sub hQmero
  have hR : AnalyticOnNhd ℂ R K := by
    intro x hx
    have ho : 0 ≤ meromorphicOrderAt D x := by
      apply (hDmero x hx).meromorphicOrderAt_nonneg_iff.mpr
      by_cases hxp : -x ∈ poles
      · let Q' (s : ℂ) := ∑ α ∈ poles.erase (-x), P α s
        have hQ' : AnalyticAt ℂ Q' x :=
          (poles.erase (-x)).analyticAt_fun_sum fun α hα ↦
            hPan α x (fun h ↦ (Finset.mem_erase.mp hα).1 (by rw [h, neg_neg]))
        have hH' : AnalyticAt ℂ (H (-x)) x := by simpa only [neg_neg] using hH (-x) hxp
        have hLoc : f =ᶠ[𝓝[≠] x] fun s ↦ H (-x) s + P (-x) s := by
          simpa only [neg_neg, P] using hLocal (-x) hxp
        refine ⟨fun s ↦ H (-x) s - Q' s, hH'.sub hQ', ?_⟩
        filter_upwards [hLoc] with s hs
        have hsplit : P (-x) s + Q' s = Q s := Finset.add_sum_erase poles (fun α ↦ P α s) hxp
        change f s - Q s = H (-x) s - Q' s
        rw [← hsplit, hs]
        abel
      · exact ⟨D, (hReg x hx hxp).fun_sub (poles.analyticAt_fun_sum fun α hα ↦
          hPan α x (fun h ↦ hxp (by rw [h, neg_neg]; exact hα))), .rfl⟩
    exact (((hDmero x hx).meromorphicOrderAt_nonneg_iff_analyticAt_toMeromorphicNFAt).mp
      ho).congr (toMeromorphicNFOn_eq_toMeromorphicNFAt_on_nhds hDmero hx).symm
  have hR0 : rectangleIntegral R z w = 0 := by
    rw [rectangleIntegral_eq]
    exact Complex.integral_boundary_rect_eq_zero_of_differentiableOn R z w
      (by simpa only [K, uIcc_of_le hz, uIcc_of_le hw] using hR.differentiableOn)
  have hBd (α : ℂ) (hα : α ∈ poles) (x : ℂ) (hx : x ∈ K \ U) : x ≠ -α :=
    (ne_of_mem_of_not_mem (hIn α hα) hx.2).symm
  have hPbd : ∀ α ∈ poles, ContinuousOn (P α) (K \ U) :=
    fun α hα x hx ↦ (hPan α x (hBd α hα x hx)).continuousAt.continuousWithinAt
  have hEq : EqOn f (fun x ↦ R x + Q x) ((K \ U) \ (∅ : Set ℂ)) := by
    intro x hx
    have hnot : -x ∉ poles := fun h ↦ hBd (-x) h x hx.1 (neg_neg x).symm
    have hDa : AnalyticAt ℂ D x := (hReg x hx.1.1 hnot).fun_sub
      (poles.analyticAt_fun_sum fun α hα ↦ hPan α x (hBd α hα x hx.1))
    change f x = R x + Q x
    have hRD : R x = D x := by
      change toMeromorphicNFOn D K x = D x
      rw [toMeromorphicNFOn_eq_toMeromorphicNFAt hDmero hx.1.1,
        toMeromorphicNFAt_eq_self.mpr hDa.meromorphicNFAt]
    rw [hRD]
    exact (sub_add_cancel (f x) (Q x)).symm
  rw [rectangleIntegral_congr_off_countable hz hw countable_empty hEq,
    rectangleIntegral_add hz hw (hR.continuousOn.mono sdiff_subset)
      (continuousOn_finsetSum poles hPbd),
    hR0, zero_add, rectangleIntegral_finsetSum hz hw hPbd, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro α hα
  rw [show P α = fun s ↦ ∑ j ∈ Finset.range (n α + 1),
    iteratedDeriv j (G α) (-α) / (j.factorial : ℂ) *
      (s - (-α)) ^ ((j : ℤ) - ↑(n α + 1)) from rfl]
  rw [rectangleIntegral_finsetSum hz hw]
  · rw [Finset.sum_eq_single_of_mem (n α) (Finset.mem_range.mpr (Nat.lt_succ_self _))]
    · rw [rectangleIntegral_const_mul, show (n α : ℤ) - ↑(n α + 1) = -1 by omega]
      simp only [zpow_neg_one, rectangleIntegral_sub_inv (hIn α hα)]
      ring
    · intro j _ hj
      rw [rectangleIntegral_const_mul, rectangleIntegral_sub_zpow_of_ne (hIn α hα) (by
        exact fun h ↦ hj (by omega)), mul_zero]
  · intro j _
    exact continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).zpow₀ _
      fun x hx ↦ Or.inl (sub_ne_zero.mpr (hBd α hα x hx)))

open scoped Interval in
/-- Passing to the limit in the residue identity removes the horizontal sides. -/
private theorem mellinAsymptotic_limit {K : ℂ → ℂ} {c d : ℝ} {S : ℂ}
    (hc : Complex.VerticalIntegrable K c) (hd : Complex.VerticalIntegrable K d)
    (hh : Tendsto (fun y : ℝ ↦ ∫ x in c..d, K (verticalPoint x y)) atAbsInfty (𝓝 0))
    (hrect : ∀ᶠ T : ℝ in atTop,
      rectangleIntegral K ⟨c, -T⟩ ⟨d, T⟩ = 2 * (Real.pi : ℂ) * I * S) :
    (1 / (2 * Real.pi) : ℝ) • ((∫ y : ℝ, K (verticalPoint d y)) -
      (∫ y : ℝ, K (verticalPoint c y))) = S := by
  have ht : Tendsto (fun t : ℝ ↦ t) atTop atAbsInfty :=
    tendsto_comap_iff.mpr tendsto_abs_atTop_atTop
  have hn : Tendsto (fun t : ℝ ↦ -t) atTop atAbsInfty :=
    tendsto_comap_iff.mpr (by simpa [Function.comp_def] using tendsto_abs_atTop_atTop)
  have hv (x : ℝ) (hi : Complex.VerticalIntegrable K x) :=
    intervalIntegral_tendsto_integral hi tendsto_neg_atTop_atBot
      (tendsto_id : Tendsto id atTop (atTop : Filter ℝ))
  have hlim : Tendsto (fun T : ℝ ↦ rectangleIntegral K ⟨c, -T⟩ ⟨d, T⟩) atTop
      (𝓝 (I * (∫ y : ℝ, K (verticalPoint d y)) - I * (∫ y : ℝ, K (verticalPoint c y)))) := by
    simpa only [rectangleIntegral_eq, Function.comp_apply, id_eq, sub_zero, zero_add] using
      (((hh.comp hn).sub (hh.comp ht)).add ((hv d hd).const_mul I)).sub ((hv c hc).const_mul I)
  have hconst : (fun _ : ℝ ↦ 2 * (Real.pi : ℂ) * I * S) =ᶠ[atTop]
      fun T ↦ rectangleIntegral K ⟨c, -T⟩ ⟨d, T⟩ := hrect.mono fun _ h ↦ h.symm
  have he := tendsto_nhds_unique hlim (tendsto_const_nhds.congr' hconst)
  rw [← mul_sub, show 2 * (Real.pi : ℂ) * I * S = I * (2 * (Real.pi : ℂ) * S) by ring] at he
  rw [Complex.real_smul, mul_left_cancel₀ I_ne_zero he]
  push_cast
  field_simp [Real.pi_ne_zero]

/-- The Mellin weight is entire in the complex variable for positive t. -/
private theorem mellinAsymptotic_cpow_eq {t : ℝ} (ht : 0 < t) (z : ℂ) :
    (t : ℂ) ^ (-z) = exp (-(Real.log t : ℂ) * z) := by
  rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr ht.ne'), ← ofReal_log ht.le]
  ring_nf

/-- Applying the product rule to a pole numerator gives its power-log residue. -/
private theorem mellinAsymptotic_coefficient {G : ℂ → ℂ} {α : ℂ} {n : ℕ} {t : ℝ}
    (hG : AnalyticAt ℂ G (-α)) (ht : 0 < t) :
    iteratedDeriv n (fun z ↦ exp (-(Real.log t : ℂ) * z) * G z) (-α) / (n.factorial : ℂ) =
      ∑ j ∈ Finset.range (n + 1),
        ((n.choose j : ℂ) * iteratedDeriv (n - j) G (-α) * (-1 : ℂ) ^ j / (n.factorial : ℂ)) *
          (t : ℂ) ^ α * (Real.log t : ℂ) ^ j := by
  have he : AnalyticAt ℂ (fun z : ℂ ↦ exp (-(Real.log t : ℂ) * z)) (-α) :=
    (analyticAt_const.mul analyticAt_id).cexp
  rw [iteratedDeriv_fun_mul (he.contDiffAt) (hG.contDiffAt), Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [iteratedDeriv_cexp_const_mul]
  dsimp only
  rw [← mellinAsymptotic_cpow_eq ht, neg_neg, ← neg_one_mul (Real.log t : ℂ),
    mul_pow]
  ring

/-- Paper: Theorem B.2.1.7(1), p. 723. Moving the Mellin contour past its
prescribed poles gives a power-log expansion at zero with remainder of order
t to the power −A−ε. The polynomial bound is uniform only at large heights.
Deviation: As in part (2), the continuation uses meromorphic normal form
and the log degree is indexed from zero. -/
theorem exists_asymptoticExpansion_of_meromorphic_mellin
    (a A : ℝ) (b : WithTop ℝ) (ha : 0 < a) (hA : A < 0) (hab : (a : WithTop ℝ) < b)
    (φ : ℝ → ℂ) (hφ : ContDiffOn ℝ ∞ φ (Ioi 0))
    (hWeighted : ∀ σ : ℝ, a < σ → (σ : WithTop ℝ) < b →
      ∃ g : 𝓢(ℝ, ℂ), ∀ x : ℝ, g x = logWeight σ x * φ (Real.exp x))
    (poles : Finset ℂ) (m : ℂ → ℕ) (hm : ∀ α ∈ poles, 1 ≤ m α)
    (hpoles : ∀ α ∈ poles, (-α).re ∈ Ioc A a)
    (F : ℂ → ℂ) (hF : MeromorphicNFOn F (stripWithTop A b))
    (hMellin : ∀ s ∈ stripWithTop a b, HasMellin φ s (F s))
    (hOrder : ∀ α ∈ poles, meromorphicOrderAt F (-α) = -(m α : ℤ))
    (hOther : ∀ s ∈ stripWithTop A b, -s ∉ poles → 0 ≤ meromorphicOrderAt F s)
    (ε : ℝ) (hε : 0 < ε) (hAε : A + ε < 0)
    (hFree : ∀ α ∈ poles, A + ε < (-α).re)
    (B β : ℝ) (hB : a < B) (hBb : (B : WithTop ℝ) < b) (hβ : 1 < β)
    (hHeight : ∃ C : ℝ, ∀ᶠ y : ℝ in atAbsInfty, ∀ σ ∈ Icc (A + ε / 2) B,
      ‖verticalPoint σ y‖ ^ β * ‖F (verticalPoint σ y)‖ ≤ C) :
    ∃ c : ℂ → ℕ → ℂ, (∀ α ∈ poles, c α (m α - 1) ≠ 0) ∧
      (fun t : ℝ ↦ φ t -
        ∑ α ∈ poles, ∑ j ∈ Finset.range (m α), c α j * (t : ℂ) ^ α * (Real.log t : ℂ) ^ j)
        =O[𝓝[>] (0 : ℝ)] fun t ↦ t ^ (-A - ε) := by
  classical
  let L := A + ε
  have hLB : L < B := hAε.trans (ha.trans hB)
  have hAL : A < L := by dsimp [L]; linarith
  have hstrip (s : ℂ) (hs : s.re ∈ Icc L B) : s ∈ stripWithTop A b :=
    ⟨hAL.trans_le hs.1, (WithTop.coe_le_coe.mpr hs.2).trans_lt hBb⟩
  have hreal (α : ℂ) (hα : α ∈ poles) : (-α).re ∈ Ioo L B :=
    ⟨hFree α hα, (hpoles α hα).2.trans_lt hB⟩
  have hreg (s : ℂ) (hs : s.re ∈ Icc L B) (hnot : -s ∉ poles) : AnalyticAt ℂ F s :=
    (hF (hstrip s hs)).meromorphicOrderAt_nonneg_iff_analyticAt.mp (hOther s (hstrip s hs) hnot)
  let n (α : ℂ) := m α - 1
  have hn (α : ℂ) (hα : α ∈ poles) : n α + 1 = m α := Nat.sub_add_cancel (hm α hα)
  have hNumerator (α : ℂ) (hα : α ∈ poles) :
      ∃ G : ℂ → ℂ, AnalyticAt ℂ G (-α) ∧ G (-α) ≠ 0 ∧
        F =ᶠ[𝓝[≠] (-α)] fun s ↦ G s * (s - (-α)) ^ (-(↑(n α + 1) : ℤ)) := by
    have hαStrip := hstrip (-α) (Ioo_subset_Icc_self (hreal α hα))
    have hM := (hF hαStrip).meromorphicAt
    have hOrd : meromorphicOrderAt F (-α) = (((-(m α : ℤ)) : ℤ) : WithTop ℤ) := by
      push_cast
      exact hOrder α hα
    obtain ⟨G, hG, hGne, hEq⟩ := (meromorphicOrderAt_eq_int_iff hM).mp hOrd
    refine ⟨G, hG, hGne, hEq.mono ?_⟩
    intro s hs
    simpa only [smul_eq_mul, mul_comm, hn α hα] using hs
  choose! G hG hGne hLocal using hNumerator
  let c (α : ℂ) (j : ℕ) :=
    (n α).choose j * iteratedDeriv (n α - j) (G α) (-α) * (-1 : ℂ) ^ j / ((n α).factorial : ℂ)
  refine ⟨c, ?_, ?_⟩
  · intro α hα
    change c α (n α) ≠ 0
    simpa only [c, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, iteratedDeriv_zero] using
      div_ne_zero (mul_ne_zero (hGne α hα) (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)))
        (by exact_mod_cast (Nat.factorial_pos (n α)).ne')
  obtain ⟨C, hC⟩ := hHeight
  have hDecay : ∀ᶠ y : ℝ in atAbsInfty, ∀ σ ∈ Icc L B,
      ‖F (verticalPoint σ y)‖ ≤ max C 0 * |y| ^ (-β) :=
    (mellinAsymptotic_height (zero_le_one.trans hβ.le) hC).mono fun _ hy σ hσ ↦
      hy σ ⟨(show A + ε / 2 ≤ L by dsimp [L]; linarith).trans hσ.1, hσ.2⟩
  have hFint (σ : ℝ) (hσ : σ = L ∨ σ = B) : Complex.VerticalIntegrable F σ := by
    have hs : σ ∈ Icc L B := by
      rcases hσ with rfl | rfl
      · exact left_mem_Icc.mpr hLB.le
      · exact right_mem_Icc.mpr hLB.le
    have hc : Continuous (fun y : ℝ ↦ F (verticalPoint σ y)) := by
      apply continuous_iff_continuousAt.mpr
      intro y
      have hnot : -(verticalPoint σ y) ∉ poles := by
        intro hmem
        have h := hreal _ hmem
        rw [neg_neg, verticalPoint_re] at h
        rcases hσ with rfl | rfl
        · exact (lt_irrefl _ h.1)
        · exact (lt_irrefl _ h.2)
      have hp : Continuous (verticalPoint σ) := by fun_prop
      exact ContinuousAt.comp (f := verticalPoint σ) (g := F)
        (hreg (verticalPoint σ y) (by rwa [verticalPoint_re]) hnot).continuousAt hp.continuousAt
    exact mellinAsymptotic_integrable hβ hc (le_max_right C 0)
      (hDecay.mono fun _ hy ↦ hy σ hs)
  have hMB (y : ℝ) : HasMellin φ (verticalPoint B y) (F (verticalPoint B y)) :=
    hMellin _ ⟨by simpa only [verticalPoint_re] using hB, by simpa only [verticalPoint_re] using hBb⟩
  have hInvB (t : ℝ) (ht : 0 < t) : mellinInv B F t = φ t := by
    have hEq : (fun y : ℝ ↦ mellin φ (verticalPoint B y)) = fun y ↦ F (verticalPoint B y) :=
      funext fun y ↦ (hMB y).2
    have hvi : Complex.VerticalIntegrable (mellin φ) B := by
      unfold Complex.VerticalIntegrable
      rw [hEq]
      exact hFint B (Or.inr rfl)
    have hconv : MellinConvergent φ (B : ℂ) := by simpa using (hMB 0).1
    have hcont := hφ.continuousOn.continuousAt (isOpen_Ioi.mem_nhds ht)
    rw [← mellinInv_mellin_eq B φ ht hconv hvi hcont]
    simp only [mellinInv]
    congr 1
    apply integral_congr_ae
    filter_upwards with y
    change _ • F (verticalPoint B y) = _ • mellin φ (verticalPoint B y)
    rw [(hMB y).2]
  let D : ℝ := ‖(1 / (2 * Real.pi) : ℝ)‖ * ∫ y : ℝ, ‖F (verticalPoint L y)‖
  refine Asymptotics.IsBigO.of_bound D ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht
  let E (z : ℂ) := exp (-(Real.log t : ℂ) * z)
  let K (z : ℂ) := (t : ℂ) ^ (-z) * F z
  have hE (z : ℂ) : AnalyticAt ℂ E z := (analyticAt_const.mul analyticAt_id).cexp
  have hK (z : ℂ) : K z = E z * F z := by
    change (t : ℂ) ^ (-z) * F z = _
    rw [mellinAsymptotic_cpow_eq ht.1]
  have hKfun : K = fun z ↦ E z * F z := funext hK
  have hKint (σ : ℝ) (hσ : σ = L ∨ σ = B) : Complex.VerticalIntegrable K σ := by
    have hKernelContinuous : Continuous (fun y : ℝ ↦ (t : ℂ) ^ (-verticalPoint σ y)) := by
      simp_rw [mellinAsymptotic_cpow_eq ht.1]
      fun_prop
    unfold Complex.VerticalIntegrable
    refine ((hFint σ hσ).norm.const_mul (t ^ (-σ))).mono'
      (hKernelContinuous.aestronglyMeasurable.mul (hFint σ hσ).aestronglyMeasurable) (.of_forall ?_)
    intro y
    dsimp only [K]
    rw [norm_mul, mellinAsymptotic_norm_kernel ht.1]
  let S := ∑ α ∈ poles, iteratedDeriv (n α) (fun z ↦ E z * G α z) (-α) / ((n α).factorial : ℂ)
  have hT : ∀ᶠ T : ℝ in atTop, ∀ α ∈ poles, |(-α).im| < T :=
    (eventually_all_finset poles).2 fun α _ ↦ eventually_gt_atTop _
  have hrect : ∀ᶠ T : ℝ in atTop, rectangleIntegral K ⟨L, -T⟩ ⟨B, T⟩ =
      2 * (Real.pi : ℂ) * I * S := by
    filter_upwards [hT, eventually_ge_atTop (0 : ℝ)] with T hT hT0
    refine mellinAsymptotic_rectangle (f := K) hLB.le (neg_le_self hT0) poles n
      (fun α z ↦ E z * G α z) ?_ ?_ ?_ ?_ ?_
    · intro α hα
      have h := abs_lt.mp (hT α hα)
      exact ⟨hreal α hα, ⟨by linarith [h.1], h.2⟩⟩
    · intro z hz
      rw [hKfun]
      exact (hE z).meromorphicAt.mul ((hF (hstrip z hz.1)).meromorphicAt)
    · intro z hz hnot
      rw [hKfun]
      exact (hE z).mul (hreg z hz.1 hnot)
    · exact fun α hα ↦ (hE (-α)).mul (hG α hα)
    · intro α hα
      filter_upwards [hLocal α hα] with z hz
      rw [hK, hz, mul_assoc]
  have hshift := mellinAsymptotic_limit (hKint L (Or.inl rfl)) (hKint B (Or.inr rfl))
    (mellinAsymptotic_horizontal ht.1 ht.2.le hLB.le (zero_lt_one.trans hβ) hDecay) hrect
  have hinv : mellinInv B F t - mellinInv L F t = S := by
    simpa only [mellinInv, smul_eq_mul, smul_sub, K] using hshift
  have hS : S = ∑ α ∈ poles, ∑ j ∈ Finset.range (m α),
      c α j * (t : ℂ) ^ α * (Real.log t : ℂ) ^ j := by
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    rw [← hn α hα]
    exact mellinAsymptotic_coefficient (hG α hα) ht.1
  have hEq : φ t - (∑ α ∈ poles, ∑ j ∈ Finset.range (m α),
      c α j * (t : ℂ) ^ α * (Real.log t : ℂ) ^ j) = mellinInv L F t := by
    rw [← hS, ← hInvB t ht.1, ← hinv]
    ring
  simp only [hEq, Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _)]
  have hexp : -A - ε = -L := by dsimp [L]; ring
  rw [hexp, mellinInv, norm_smul]
  calc
    ‖(1 / (2 * Real.pi) : ℝ)‖ * ‖∫ y : ℝ, K (verticalPoint L y)‖ ≤
        ‖(1 / (2 * Real.pi) : ℝ)‖ * ∫ y : ℝ, ‖K (verticalPoint L y)‖ :=
      mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (norm_nonneg _)
    _ = D * t ^ (-L) := by
      simp only [K, norm_mul, mellinAsymptotic_norm_kernel ht.1, integral_const_mul, D]
      ring

/-- Paper: Theorem B.2.1.7(2), p. 723. A finite power-log expansion at zero
gives a meromorphic continuation, with poles of the prescribed orders.
Deviation: Meromorphic continuation is in normal form. The coefficients are
indexed by their logarithm degree, starting at zero. -/
theorem exists_meromorphic_mellin_of_asymptoticExpansion
    (a A : ℝ) (b : WithTop ℝ) (ha : 0 < a) (hA : A < 0) (hab : (a : WithTop ℝ) < b)
    (φ : ℝ → ℂ) (hφ : ContDiffOn ℝ ∞ φ (Ioi 0))
    (hWeighted : ∀ σ : ℝ, a < σ → (σ : WithTop ℝ) < b →
      ∃ g : 𝓢(ℝ, ℂ), ∀ x : ℝ, g x = logWeight σ x * φ (Real.exp x))
    (poles : Finset ℂ) (m : ℂ → ℕ) (hm : ∀ α ∈ poles, 1 ≤ m α)
    (hpoles : ∀ α ∈ poles, (-α).re ∈ Ioc A a) (c : ℂ → ℕ → ℂ)
    (hc : ∀ α ∈ poles, c α (m α - 1) ≠ 0)
    (hAsymptotic : (fun t : ℝ ↦ φ t -
      ∑ α ∈ poles, ∑ j ∈ Finset.range (m α), c α j * (t : ℂ) ^ α * (Real.log t : ℂ) ^ j)
      =O[𝓝[>] (0 : ℝ)] fun t ↦ t ^ (-A)) :
    ∃ F : ℂ → ℂ, MeromorphicNFOn F (stripWithTop A b) ∧
      (∀ s ∈ stripWithTop a b, HasMellin φ s (F s)) ∧
      (∀ α ∈ poles, meromorphicOrderAt F (-α) = -((m α : ℕ) : ℤ)) ∧
      ∀ s ∈ stripWithTop A b, -s ∉ poles → 0 ≤ meromorphicOrderAt F s := by
  classical
  -- Cut the power-log expansion off at 1. Its Mellin transform is an explicit
  -- rational function, and the remainder is holomorphic on the wider strip.
  let E : ℝ → ℂ := fun t =>
    ∑ α ∈ poles, ∑ j ∈ Finset.range (m α),
      c α j * (t : ℂ) ^ α * (Real.log t : ℂ) ^ j
  let cutoff : ℝ → ℂ := (Ioc (0 : ℝ) 1).indicator E
  let ψ : ℝ → ℂ := fun t => φ t - cutoff t
  let coeff (β : ℂ) (j : ℕ) : ℂ :=
    c β j * (-1 : ℂ) ^ j * ((j.factorial : ℕ) : ℂ)
  let P : ℂ → ℂ := fun z =>
    ∑ α ∈ poles, ∑ j ∈ Finset.range (m α),
      coeff α j * (z + α) ^ (-(j : ℤ) - 1)
  let F : ℂ → ℂ := fun z => if -z ∈ poles then 0 else mellin ψ z + P z
  have hEfun : E = ∑ α ∈ poles, ∑ j ∈ Finset.range (m α),
      fun t : ℝ => c α j * cpowLog α j t := by
    funext t
    simp only [E, cpowLog, Finset.sum_apply, mul_assoc]
  have hEcont : ContinuousOn E (Ioi 0) := by
    rw [hEfun]
    refine Finset.sum_induction _ (fun g => ContinuousOn g (Ioi 0))
      (fun _ _ hf hg => hf.add hg) continuousOn_const ?_
    intro α _hα
    refine Finset.sum_induction _ (fun g => ContinuousOn g (Ioi 0))
      (fun _ _ hf hg => hf.add hg) continuousOn_const ?_
    intro j _hj
    exact continuousOn_const.mul (continuousOn_cpowLog α j)
  have hψloc : LocallyIntegrableOn ψ (Ioi 0) :=
    (hφ.continuousOn.locallyIntegrableOn measurableSet_Ioi).sub
      (locallyIntegrableOn_indicator_Ioc hEcont)
  have hψφ : ψ =ᶠ[atTop] φ := by
    filter_upwards [eventually_gt_atTop 1] with t ht
    have hnot : t ∉ Ioc (0 : ℝ) 1 := fun h => lt_irrefl (1 : ℝ) (ht.trans_le h.2)
    simp [ψ, cutoff, indicator_of_notMem hnot]
  have hψE : ψ =ᶠ[𝓝[>] (0 : ℝ)] (fun t => φ t - E t) := by
    filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
    have ht' : t ∈ Ioc (0 : ℝ) 1 := ⟨ht.1, ht.2.le⟩
    simp [ψ, cutoff, indicator_of_mem ht']
  have hφtop : ∀ {σ : ℝ}, a < σ → (σ : WithTop ℝ) < b →
      φ =O[atTop] (fun t : ℝ => t ^ (-σ)) := by
    intro σ hσa hσb
    obtain ⟨g, hg⟩ := hWeighted σ hσa hσb
    have hprof : (fun x : ℝ => φ (Real.exp x)) =O[atTop] (fun x => Real.exp (-σ * x)) := by
      refine Asymptotics.IsBigO.of_bound (SchwartzMap.seminorm ℂ 0 0 g) ?_
      filter_upwards with x
      have hmul : φ (Real.exp x) = (Real.exp (-σ * x) : ℂ) * g x := by
        have hne : (Real.exp (σ * x) : ℂ) ≠ 0 := by
          exact_mod_cast Real.exp_ne_zero (σ * x)
        apply mul_left_cancel₀ hne
        calc
          (Real.exp (σ * x) : ℂ) * φ (Real.exp x) = g x := (hg x).symm
          _ = (Real.exp (σ * x) : ℂ) * ((Real.exp (-σ * x) : ℂ) * g x) := by
            rw [← mul_assoc, ← ofReal_mul, ← Real.exp_add]
            have hzero : σ * x + -σ * x = 0 := by ring
            rw [hzero, Real.exp_zero, ofReal_one, one_mul]
      rw [hmul]
      calc
        ‖(Real.exp (-σ * x) : ℂ) * g x‖ = Real.exp (-σ * x) * ‖g x‖ := by
          rw [norm_mul, norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
        _ ≤ Real.exp (-σ * x) * SchwartzMap.seminorm ℂ 0 0 g :=
          mul_le_mul_of_nonneg_left (g.norm_le_seminorm ℂ x) (Real.exp_nonneg _)
        _ = SchwartzMap.seminorm ℂ 0 0 g * ‖Real.exp (-σ * x)‖ := by
          rw [mul_comm, Real.norm_of_nonneg (Real.exp_nonneg _)]
    refine (isBigO_comp_log_rpow_of_isBigO_exp hprof Real.tendsto_log_atTop
      (eventually_gt_atTop 0)).congr' ?_ .rfl
    filter_upwards [eventually_gt_atTop 0] with t ht
    simp [Real.exp_log ht]
  have hpow : ∀ {p q : ℝ}, q ≤ p →
      (fun t : ℝ => t ^ p) =O[𝓝[>] (0 : ℝ)] (fun t => t ^ q) := by
    intro p q hpq
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
    have ht0 : 0 < t := ht.1
    have hle1 : t ≤ 1 := ht.2.le
    have hcmp : t ^ p ≤ t ^ q := by
      have happ : p = q + (p - q) := by ring
      rw [happ, Real.rpow_add ht0]
      have hsmall : t ^ (p - q) ≤ 1 := Real.rpow_le_one ht0.le hle1 (by linarith)
      calc
        t ^ q * t ^ (p - q) ≤ t ^ q * 1 :=
          mul_le_mul_of_nonneg_left hsmall (Real.rpow_nonneg ht0.le _)
        _ = t ^ q := mul_one _
    simpa [Real.norm_of_nonneg (Real.rpow_nonneg ht0.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg ht0.le _), one_mul] using hcmp
  have hψbot : ∀ {s : ℂ}, A < s.re →
      ψ =O[𝓝[>] (0 : ℝ)] (fun t : ℝ => t ^ (-((A + s.re) / 2))) := by
    intro s hsA
    have hrem := hAsymptotic.trans
      (hpow (p := -A) (q := -((A + s.re) / 2)) (by linarith))
    exact hrem.congr' hψE.symm .rfl
  have hψdecay : ∀ s : ℂ, A < s.re → (s.re : WithTop ℝ) < b →
      ∃ σ : ℝ, s.re < σ ∧ ψ =O[atTop] (fun t : ℝ => t ^ (-σ)) ∧
        ψ =O[𝓝[>] (0 : ℝ)] (fun t : ℝ => t ^ (-((A + s.re) / 2))) ∧
        (A + s.re) / 2 < s.re := by
    intro s hsA hsb
    have hx : ((max a s.re : ℝ) : WithTop ℝ) < b := by
      by_cases hsa : s.re ≤ a
      · rw [max_eq_left hsa]; exact hab
      · rw [max_eq_right (le_of_not_ge hsa)]; exact hsb
    obtain ⟨σ, hσgt, hσb⟩ := exists_lt_withTop hx
    have hσa : a < σ := lt_of_le_of_lt (le_max_left a s.re) hσgt
    have hσs : s.re < σ := lt_of_le_of_lt (le_max_right a s.re) hσgt
    refine ⟨σ, hσs, (hφtop hσa hσb).congr' hψφ.symm .rfl, hψbot hsA, by linarith⟩
  have hstrip : IsOpen (stripWithTop A b) := isOpen_reStrip A b
  have hHdiff : DifferentiableOn ℂ (mellin ψ) (stripWithTop A b) := by
    intro s hs
    obtain ⟨σ, hσs, htop, hbot, hb0⟩ := hψdecay s hs.1 hs.2
    exact (mellin_differentiableAt_of_isBigO_rpow hψloc htop hσs hbot hb0).differentiableWithinAt
  have hHanal : ∀ s ∈ stripWithTop A b, AnalyticAt ℂ (mellin ψ) s :=
    fun s hs => hHdiff.analyticAt (hstrip.mem_nhds hs)
  have hterm : ∀ β ∈ poles, ∀ j ∈ Finset.range (m β), ∀ s : ℂ, a < s.re →
      HasMellin ((Ioc (0 : ℝ) 1).indicator
        (fun t => c β j * (t : ℂ) ^ β * (Real.log t : ℂ) ^ j)) s
        (coeff β j * (s + β) ^ (-(j : ℤ) - 1)) := by
    intro β hβ j _hj s hs
    have hre : 0 < s.re + β.re := by
      have : -β.re ≤ a := by simpa [neg_re] using (hpoles β hβ).2
      linarith
    have hbase := hasMellin_cpowLogInd β j hre
    have hsm := hasMellin_const_smul hbase.1 (c β j)
    rw [hbase.2] at hsm
    have hfun : (fun t => (c β j) • cpowLogInd β j t) =
        (Ioc (0 : ℝ) 1).indicator
          (fun t => c β j * (t : ℂ) ^ β * (Real.log t : ℂ) ^ j) := by
      funext t
      by_cases ht : t ∈ Ioc (0 : ℝ) 1
      · simp [cpowLogInd, cpowLog, ht, indicator_of_mem, smul_eq_mul, mul_assoc]
      · simp [cpowLogInd, ht, indicator_of_notMem, smul_eq_mul]
    have hval : (c β j) • ((-1 : ℂ) ^ j * ((j.factorial : ℕ) : ℂ) *
        (s + β) ^ (-(j : ℤ) - 1)) = coeff β j * (s + β) ^ (-(j : ℤ) - 1) := by
      simp [coeff, smul_eq_mul, mul_assoc]
    rw [hfun, hval] at hsm
    exact hsm
  have hcutFun : cutoff = fun t =>
      ∑ α ∈ poles, ∑ j ∈ Finset.range (m α),
        (Ioc (0 : ℝ) 1).indicator
          (fun u => c α j * (u : ℂ) ^ α * (Real.log u : ℂ) ^ j) t := by
    funext t
    by_cases ht : t ∈ Ioc (0 : ℝ) 1
    · simp [cutoff, E, indicator_of_mem ht]
    · simp [cutoff, E, indicator_of_notMem ht]
  have hcut : ∀ s : ℂ, a < s.re → HasMellin cutoff s (P s) := by
    intro s hs
    have hsum := hasMellin_finset_sum poles
      (fun α t => ∑ j ∈ Finset.range (m α),
        (Ioc (0 : ℝ) 1).indicator
          (fun u => c α j * (u : ℂ) ^ α * (Real.log u : ℂ) ^ j) t)
      (fun α => ∑ j ∈ Finset.range (m α), coeff α j * (s + α) ^ (-(j : ℤ) - 1)) s
      ?_
    · rw [hcutFun]
      simpa [P, Finset.sum_apply] using hsum
    · intro α hα
      refine hasMellin_finset_sum (Finset.range (m α))
        (fun j t => (Ioc (0 : ℝ) 1).indicator
          (fun u => c α j * (u : ℂ) ^ α * (Real.log u : ℂ) ^ j) t)
        (fun j => coeff α j * (s + α) ^ (-(j : ℤ) - 1)) s ?_
      intro j hj
      simpa using hterm α hα j hj s hs
  have hsplit : ∀ s : ℂ, s ∈ stripWithTop a b → HasMellin φ s (mellin ψ s + P s) := by
    intro s hs
    obtain ⟨σ, hσs, hσb⟩ := exists_lt_withTop hs.2
    have htop : ψ =O[atTop] (fun t => t ^ (-σ)) :=
      (hφtop (hs.1.trans hσs) hσb).congr' hψφ.symm .rfl
    have hbot : ψ =O[𝓝[>] 0] (fun t => t ^ (-((A + s.re) / 2))) :=
      hψbot (lt_trans hA (lt_trans ha hs.1))
    have hψc : MellinConvergent ψ s :=
      mellinConvergent_of_isBigO_rpow hψloc htop hσs hbot (by linarith [hs.1, hA, ha])
    have hcu := hcut s hs.1
    have Hadd := hasMellin_add hψc hcu.1
    have hsum : (fun t => ψ t + cutoff t) = φ := by
      funext t; simp [ψ]
    rw [hsum, hcu.2] at Hadd
    exact Hadd
  have hPanal : ∀ {s : ℂ}, -s ∉ poles → AnalyticAt ℂ P s := by
    intro s hs
    have hPfun : P = ∑ α ∈ poles, ∑ j ∈ Finset.range (m α),
        fun z : ℂ => coeff α j * (z + α) ^ (-(j : ℤ) - 1) := by
      funext z
      simp [P, Finset.sum_apply]
    rw [hPfun]
    refine Finset.sum_induction _ (fun g => AnalyticAt ℂ g s)
      (fun _ _ hf hg => hf.add hg) analyticAt_const ?_
    intro α hα
    refine Finset.sum_induction _ (fun g => AnalyticAt ℂ g s)
      (fun _ _ hf hg => hf.add hg) analyticAt_const ?_
    intro j _hj
    refine analyticAt_const.mul ?_
    have hne : s + α ≠ 0 := by
      intro hzero
      apply hs
      have : s = -α := add_eq_zero_iff_eq_neg.mp hzero
      simpa [this] using hα
    exact ((analyticAt_id.add analyticAt_const).zpow hne)
  have hpoleClosed : IsClosed {z : ℂ | -z ∈ poles} := by
    have hEq : {z : ℂ | -z ∈ poles} = Neg.neg '' (poles : Set ℂ) := by
      ext z
      constructor
      · intro hz
        refine ⟨-z, by simpa using hz, by simp⟩
      · rintro ⟨α, hα, rfl⟩
        simpa using hα
    rw [hEq]
    exact (poles.finite_toSet.image Neg.neg).isClosed
  have hdecomp : ∀ α ∈ poles, ∃ G : ℂ → ℂ, AnalyticAt ℂ G (-α) ∧ G (-α) ≠ 0 ∧
      F =ᶠ[𝓝 (-α)] fun z => (z - (-α)) ^ (-(m α : ℤ)) • G z := by
    intro α hα
    have hk : (1 : ℕ) ≤ m α := hm α hα
    let x : ℂ := -α
    have hxstrip : x ∈ stripWithTop A b := by
      have hI := hpoles α hα
      refine ⟨by simpa [x, neg_re] using hI.1, ?_⟩
      exact lt_of_le_of_lt (WithTop.coe_le_coe.mpr (by simpa [x, neg_re] using hI.2)) hab
    let regular : ℂ → ℂ := fun z =>
      mellin ψ z + ∑ β ∈ poles.erase α, ∑ j ∈ Finset.range (m β),
        coeff β j * (z + β) ^ (-(j : ℤ) - 1)
    let singular : ℂ → ℂ := fun z =>
      ∑ j ∈ Finset.range (m α),
        c α j * (-1 : ℂ) ^ j * ((j.factorial : ℕ) : ℂ) * (z + α) ^ (m α - (j + 1))
    let G : ℂ → ℂ := fun z => (z + α) ^ (m α) * regular z + singular z
    have hreg : AnalyticAt ℂ regular x := by
      have hfun : regular = (fun z : ℂ => mellin ψ z) +
          ∑ β ∈ poles.erase α, ∑ j ∈ Finset.range (m β),
            fun z : ℂ => coeff β j * (z + β) ^ (-(j : ℤ) - 1) := by
        funext z
        simp [regular, Finset.sum_apply]
      rw [hfun]
      refine (hHanal x hxstrip).add ?_
      refine Finset.analyticAt_sum (poles.erase α) ?_
      intro β hβ
      have hβne : β ≠ α := (Finset.mem_erase.mp hβ).1
      refine Finset.analyticAt_sum (Finset.range (m β)) ?_
      intro j _hj
      refine analyticAt_const.mul ?_
      have hne : x + β ≠ 0 := by
        intro hzero
        apply hβne
        have h' : β + (-α) = 0 := by simpa [x, add_comm] using hzero
        exact (add_eq_zero_iff_eq_neg.mp h').trans (neg_neg α)
      exact ((analyticAt_id.add analyticAt_const).zpow hne)
    have hsingA : AnalyticAt ℂ singular x := by
      have hfun : singular = ∑ j ∈ Finset.range (m α),
          fun z : ℂ => c α j * (-1 : ℂ) ^ j * ((j.factorial : ℕ) : ℂ) *
            (z + α) ^ (m α - (j + 1)) := by
        funext z
        simp [singular, Finset.sum_apply]
      rw [hfun]
      refine Finset.analyticAt_sum (Finset.range (m α)) ?_
      intro j _hj
      exact analyticAt_const.mul ((analyticAt_id.add analyticAt_const).pow _)
    have hGanal : AnalyticAt ℂ G x :=
      (((analyticAt_id.add analyticAt_const).pow (m α)).mul hreg).add hsingA
    have hsingx : singular x = coeff α (m α - 1) := by
      have hmemj : m α - 1 ∈ Finset.range (m α) :=
        Finset.mem_range.mpr (Nat.sub_lt (Nat.lt_of_lt_of_le zero_lt_one hk) zero_lt_one)
      rw [show singular x = ∑ j ∈ Finset.range (m α),
          c α j * (-1 : ℂ) ^ j * ((j.factorial : ℕ) : ℂ) *
            (x + α) ^ (m α - (j + 1)) from rfl]
      rw [Finset.sum_eq_single_of_mem (m α - 1) hmemj]
      · rw [show m α - (m α - 1 + 1) = 0 by rw [Nat.sub_add_cancel hk, Nat.sub_self],
          pow_zero, mul_one]
      · intro j hj hjne
        have hjk : j < m α := Finset.mem_range.mp hj
        have hjl : j ≤ m α - 1 := Nat.le_sub_one_of_lt hjk
        have hjs : j < m α - 1 := lt_of_le_of_ne hjl hjne
        have hsucc : j + 1 < m α := by
          have hcancel : (m α - 1) + 1 = m α := Nat.sub_add_cancel hk
          simpa [hcancel] using Nat.add_lt_add_right hjs 1
        rw [show x + α = 0 by simp [x], zero_pow (Nat.ne_of_gt (Nat.sub_pos_of_lt hsucc)),
          mul_zero]
    have hGne : G x ≠ 0 := by
      have hzero : (x + α) ^ (m α) * regular x = 0 := by
        simp [x, zero_pow (Nat.one_le_iff_ne_zero.mp hk)]
      rw [show G x = (x + α) ^ (m α) * regular x + singular x from rfl, hzero, zero_add, hsingx]
      unfold coeff
      apply mul_ne_zero
      · apply mul_ne_zero
        · simpa using hc α hα
        · exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
      · exact_mod_cast (Nat.factorial_pos (m α - 1)).ne'
    have hiden : ∀ z, z ≠ x →
        mellin ψ z + P z = (z - x) ^ (-(m α : ℤ)) * G z := by
      intro z hz
      have hzα : z + α ≠ 0 := by
        intro hzero
        exact hz ((add_eq_zero_iff_eq_neg.mp hzero).trans (by simp [x]))
      have hshift : z - x = z + α := by simp [x]
      have hcancel : (z + α) ^ (-(m α : ℤ)) * ((z + α) ^ (m α) * regular z) = regular z := by
        have hmul : (z + α) ^ (-(m α : ℤ)) * (z + α) ^ ((m α : ℕ) : ℤ) = 1 := by
          rw [← zpow_add₀ hzα, neg_add_cancel, zpow_zero]
        calc
          (z + α) ^ (-(m α : ℤ)) * ((z + α) ^ (m α) * regular z)
              = ((z + α) ^ (-(m α : ℤ)) * (z + α) ^ ((m α : ℕ) : ℤ)) * regular z := by
                rw [← mul_assoc, ← zpow_natCast]
          _ = regular z := by rw [hmul, one_mul]
      have hsingmul : (z + α) ^ (-(m α : ℤ)) * singular z =
          ∑ j ∈ Finset.range (m α), coeff α j * (z + α) ^ (-(j : ℤ) - 1) := by
        simp only [singular, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hle : j + 1 ≤ m α := Nat.succ_le_of_lt (Finset.mem_range.mp hj)
        have hexp : (z + α) ^ (-(m α : ℤ)) * (z + α) ^ (m α - (j + 1)) =
            (z + α) ^ (-(j : ℤ) - 1) := by
          rw [← zpow_natCast, ← zpow_add₀ hzα]
          congr 1
          rw [Nat.cast_sub hle, Nat.cast_add, Nat.cast_one]
          ring
        calc
          (z + α) ^ (-(m α : ℤ)) *
              (c α j * (-1 : ℂ) ^ j * ((j.factorial : ℕ) : ℂ) *
                (z + α) ^ (m α - (j + 1)))
            = c α j * (-1 : ℂ) ^ j * ((j.factorial : ℕ) : ℂ) *
                ((z + α) ^ (-(m α : ℤ)) * (z + α) ^ (m α - (j + 1))) := by ring
          _ = coeff α j * (z + α) ^ (-(j : ℤ) - 1) := by rw [hexp]
      have hsplitP : P z =
          (∑ β ∈ poles.erase α, ∑ j ∈ Finset.range (m β),
            coeff β j * (z + β) ^ (-(j : ℤ) - 1)) +
          ∑ j ∈ Finset.range (m α), coeff α j * (z + α) ^ (-(j : ℤ) - 1) := by
        have hsum := Finset.sum_erase_add
          (f := fun β => ∑ j ∈ Finset.range (m β),
            coeff β j * (z + β) ^ (-(j : ℤ) - 1)) (s := poles) hα
        simpa [P, add_comm] using hsum.symm
      calc
        mellin ψ z + P z
            = regular z + ∑ j ∈ Finset.range (m α),
                coeff α j * (z + α) ^ (-(j : ℤ) - 1) := by
              simp only [regular, hsplitP, add_assoc]
        _ = regular z + (z + α) ^ (-(m α : ℤ)) * singular z := by rw [← hsingmul]
        _ = (z + α) ^ (-(m α : ℤ)) * ((z + α) ^ (m α) * regular z) +
              (z + α) ^ (-(m α : ℤ)) * singular z := by rw [hcancel]
        _ = (z - x) ^ (-(m α : ℤ)) * G z := by rw [← mul_add, hshift]
    let bad : Finset ℂ := (poles.erase α).image fun β => -β
    have hxbad : x ∉ (bad : Set ℂ) := by
      intro hx
      obtain ⟨β, hβ, hβx⟩ := Finset.mem_image.mp hx
      exact (Finset.mem_erase.mp hβ).1 (by simpa [x] using hβx)
    have havoid : {z : ℂ | z ∉ (bad : Set ℂ)} ∈ 𝓝 x :=
      (isOpen_compl_iff.mpr bad.finite_toSet.isClosed).mem_nhds hxbad
    have hEq : F =ᶠ[𝓝 x] fun z => (z - x) ^ (-(m α : ℤ)) • G z := by
      filter_upwards [havoid] with z hz
      by_cases hzx : z = x
      · subst hzx
        have hk0 : (-(m α : ℤ)) ≠ 0 := by
          intro hk0
          exact Nat.one_le_iff_ne_zero.mp hk (by exact_mod_cast neg_eq_zero.mp hk0)
        rw [sub_self, zero_zpow (-(m α : ℤ)) hk0, zero_smul]
        simp [F, x, hα]
      · have hnot : -z ∉ poles := by
          intro hzmem
          by_cases hαeq : -z = α
          · exact hzx (by simpa [x] using neg_eq_iff_eq_neg.mp hαeq)
          · exact hz (Finset.mem_image.mpr ⟨-z, Finset.mem_erase.mpr ⟨hαeq, hzmem⟩, by simp⟩)
        simp [F, hnot, smul_eq_mul, hiden z hzx]
    exact ⟨G, hGanal, hGne, hEq⟩
  refine ⟨F, ?_, ?_, ?_, ?_⟩
  · intro s hs
    by_cases hmem : -s ∈ poles
    · obtain ⟨α, hα, hsα⟩ : ∃ α ∈ poles, s = -α := ⟨-s, hmem, by simp⟩
      obtain ⟨G, hGan, hGne, hEq⟩ := hdecomp α hα
      rw [hsα]
      exact Or.inr ⟨(-(m α : ℤ)), G, hGan, hGne, hEq⟩
    · have hFeq : F =ᶠ[𝓝 s] fun z => mellin ψ z + P z := by
        filter_upwards [(isOpen_compl_iff.mpr hpoleClosed).mem_nhds (by simpa using hmem)] with z hz
        simp [F, show -z ∉ poles from by simpa using hz]
      exact (((hHanal s hs).add (hPanal hmem)).congr hFeq.symm).meromorphicNFAt
  · intro s hs
    have hnot : -s ∉ poles := by
      intro hmem
      have : s.re ≤ a := by simpa [neg_neg, neg_re] using (hpoles (-s) hmem).2
      exact (not_lt_of_ge this) hs.1
    simpa [F, hnot] using hsplit s hs
  · intro α hα
    obtain ⟨G, hGan, hGne, hEq⟩ := hdecomp α hα
    have hNF : MeromorphicNFAt F (-α) := Or.inr ⟨(-(m α : ℤ)), G, hGan, hGne, hEq⟩
    have hcast : (((-(m α : ℤ)) : ℤ) : WithTop ℤ) = -((m α : ℕ) : ℤ) := by
      simp
    rw [← hcast, meromorphicOrderAt_eq_int_iff hNF.meromorphicAt]
    exact ⟨G, hGan, hGne, hEq.filter_mono nhdsWithin_le_nhds⟩
  · intro s hs hnot
    have hFeq : F =ᶠ[𝓝 s] fun z => mellin ψ z + P z := by
      filter_upwards [(isOpen_compl_iff.mpr hpoleClosed).mem_nhds (by simpa using hnot)] with z hz
      simp [F, show -z ∉ poles from by simpa using hz]
    exact (((hHanal s hs).add (hPanal hnot)).congr hFeq.symm).meromorphicOrderAt_nonneg


end AsymptoticMellin

/-- Paper: Equation (B.2.1.19), p. 725. The logarithmic profile is
m-times continuously differentiable and its derivatives through order m vanish at infinity. -/
def MemLogContDiffZero (m : ℕ) (f : ℝ → ℂ) : Prop :=
  ContDiff ℝ (m : ℕ∞) f ∧
    ∀ j ≤ m, Tendsto (iteratedDeriv j f) (cocompact ℝ) (𝓝 0)

/-- Paper: Equation (B.2.1.19), p. 725. At order zero the condition
means that the logarithmic profile is a continuous map vanishing at infinity.
Deviation: Sanity check using Mathlib's bundled space. -/
theorem memLogContDiffZero_zero_iff (f : ℝ → ℂ) :
    MemLogContDiffZero 0 f ↔
      ∃ g : ZeroAtInftyContinuousMap ℝ ℂ, (g : ℝ → ℂ) = f := by
  constructor
  · rintro ⟨hc, ht⟩
    have hc' : Continuous f := by simpa using hc
    refine ⟨⟨⟨f, hc'⟩, ?_⟩, rfl⟩
    simpa using ht 0 le_rfl
  · rintro ⟨g, rfl⟩
    refine ⟨by simpa using g.continuous, ?_⟩
    intro j hj
    obtain rfl := Nat.le_zero.mp hj
    simpa using g.zero_at_infty'

/-- Paper: Equation (B.2.1.19), p. 725. The norm is the sum of the
supremum norms of the logarithmic derivatives through order m. -/
def logContDiffZeroNorm (m : ℕ) (f : {f : ℝ → ℂ // MemLogContDiffZero m f}) : ℝ :=
  ∑ j ∈ Finset.range (m + 1), sSup (range fun x : ℝ ↦ ‖iteratedDeriv j f.val x‖)

/-- Paper: Equation (B.2.1.19), p. 725. At order zero the norm is the
supremum of the absolute value on the positive reals.
Deviation: Sanity check for the logarithmic norm. -/
theorem logContDiffZeroNorm_zero (f : {f : ℝ → ℂ // MemLogContDiffZero 0 f}) :
    logContDiffZeroNorm 0 f = sSup (range fun x : ℝ ↦ ‖f.val x‖) := by
  simp [logContDiffZeroNorm]

/-- Paper: Equation (B.2.1.19), p. 725. The logarithmic Cᵐ₀ norm is complete.
A sequence uniformly Cauchy in each derivative through m has a limit in the
space, with uniform convergence in each of these derivatives. -/
theorem exists_memLogContDiffZero_of_uniformCauchy (m : ℕ) (f : ℕ → ℝ → ℂ)
    (hf : ∀ n, MemLogContDiffZero m (f n))
    (hCauchy : ∀ j ≤ m, UniformCauchySeqOn (fun n ↦ iteratedDeriv j (f n)) atTop univ) :
    ∃ g : ℝ → ℂ, MemLogContDiffZero m g ∧
      ∀ j ≤ m, TendstoUniformly (fun n ↦ iteratedDeriv j (f n)) (iteratedDeriv j g) atTop := by
  choose g hg using fun (j : ℕ) (hj : j ≤ m) (x : ℝ) ↦
    cauchySeq_tendsto_of_complete ((hCauchy j hj).cauchySeq (mem_univ x))
  have hUniform (j : ℕ) (hj : j ≤ m) :
      TendstoUniformly (fun n ↦ iteratedDeriv j (f n)) (g j hj) atTop :=
    tendstoUniformlyOn_univ.mp ((hCauchy j hj).tendstoUniformlyOn_of_tendsto fun x _ ↦ hg j hj x)
  have hContinuous (n j : ℕ) (hj : j ≤ m) : Continuous (iteratedDeriv j (f n)) :=
    (contDiff_nat_iff_iteratedDeriv.mp (hf n).1).1 j hj
  have hLimitContinuous (j : ℕ) (hj : j ≤ m) : Continuous (g j hj) :=
    (hUniform j hj).continuous (Eventually.of_forall fun n ↦ hContinuous n j hj).frequently
  -- Pass the fundamental theorem of calculus to the limit on each interval.
  have hDeriv (j : ℕ) (hj : j < m) (x : ℝ) :
      HasDerivAt (g j hj.le) (g (j + 1) hj x) x := by
    have hPrimitive (y : ℝ) :
        (∫ t in 0..y, g (j + 1) hj t) = g j hj.le y - g j hj.le 0 := by
      have hInt := TendstoUniformlyOn.tendsto_intervalIntegral_of_continuousOn
        (a := 0) (b := y) (μ := volume)
        (Eventually.of_forall fun n ↦ (hContinuous n (j + 1) hj).continuousOn)
        (hUniform (j + 1) hj).tendstoUniformlyOn
      refine tendsto_nhds_unique hInt (((hg j hj.le y).sub (hg j hj.le 0)).congr fun n ↦ ?_)
      symm
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ ?_)
        ((hContinuous n (j + 1) hj).intervalIntegrable _ _)
      rw [iteratedDeriv_succ]
      exact ((contDiff_nat_iff_iteratedDeriv.mp (hf n).1).2 j hj t).hasDerivAt
    have hcont := hLimitContinuous (j + 1) hj
    have hIntDeriv := intervalIntegral.integral_hasDerivAt_right
      (hcont.intervalIntegrable 0 x) hcont.aestronglyMeasurable.stronglyMeasurableAtFilter
      hcont.continuousAt
    exact (hIntDeriv.add_const (g j hj.le 0)).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ (eq_add_of_sub_eq (hPrimitive y).symm))
  have hIterated (j : ℕ) (hj : j ≤ m) :
      iteratedDeriv j (g 0 (Nat.zero_le m)) = g j hj := by
    induction j with
    | zero => exact iteratedDeriv_zero
    | succ j ih =>
      rw [iteratedDeriv_succ, ih (Nat.le_of_succ_le hj)]
      exact funext fun x ↦ (hDeriv j hj x).deriv
  refine ⟨g 0 (Nat.zero_le m), ⟨contDiff_nat_iff_iteratedDeriv.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩
  · intro j hj
    rw [hIterated j hj]
    exact hLimitContinuous j hj
  · intro j hj
    rw [hIterated j hj.le]
    exact fun x ↦ (hDeriv j hj x).differentiableAt
  · intro j hj
    rw [hIterated j hj]
    exact (hUniform j hj).tendsto_of_eventually_tendsto
      (Eventually.of_forall fun n ↦ (hf n).2 j hj) tendsto_const_nhds
  · intro j hj
    rw [hIterated j hj]
    exact hUniform j hj

/-- Paper: Equation (B.2.2.4), p. 732. An upward vertical line integral uses
the parameter y ↦ σ + iy and its differential i dy. -/
def verticalLineIntegral (Φ : ℂ → ℂ) (σ : ℝ) : ℂ :=
  Complex.I * ∫ y : ℝ, Φ (verticalPoint σ y)

open scoped Interval in
/-- Cauchy–Goursat on expanding rectangles allows a vertical contour to be shifted
across a strip of holomorphy when its horizontal boundary integrals tend to zero. -/
private theorem verticalIntegral_eq_of_contour_shift {K : ℂ → ℂ} {c d : ℝ} (hcd : c ≤ d)
    (hK : DifferentiableOn ℂ K (Complex.re ⁻¹' Icc c d))
    (hc : Complex.VerticalIntegrable K c) (hd : Complex.VerticalIntegrable K d)
    (hh : Tendsto (fun y : ℝ ↦ ∫ x in c..d, K (verticalPoint x y)) atAbsInfty (𝓝 0)) :
    verticalLineIntegral K d = verticalLineIntegral K c := by
  have hrect (t : ℝ) :
      (∫ x in c..d, K (verticalPoint x (-t))) - (∫ x in c..d, K (verticalPoint x t)) +
      Complex.I • (∫ y in -t..t, K (verticalPoint d y)) -
      Complex.I • (∫ y in -t..t, K (verticalPoint c y)) = 0 := by
    apply Complex.integral_boundary_rect_eq_zero_of_differentiableOn K (⟨c, -t⟩ : ℂ) (⟨d, t⟩ : ℂ)
    apply hK.mono
    intro w hw
    simpa only [uIcc_of_le hcd] using hw.1
  have ht : Tendsto (fun t : ℝ ↦ t) atTop atAbsInfty := by
    apply tendsto_comap_iff.mpr
    exact tendsto_abs_atTop_atTop
  have hn : Tendsto (fun t : ℝ ↦ -t) atTop atAbsInfty := by
    apply tendsto_comap_iff.mpr
    simpa [Function.comp_def] using tendsto_abs_atTop_atTop
  have hv (x : ℝ) (hi : Complex.VerticalIntegrable K x) :=
    intervalIntegral_tendsto_integral hi tendsto_neg_atTop_atBot (tendsto_id : Tendsto id atTop (atTop : Filter ℝ))
  have hlim := (((hh.comp hn).sub (hh.comp ht)).add ((hv d hd).const_smul Complex.I)).sub
    ((hv c hc).const_smul Complex.I)
  have heq := tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun t ↦ (hrect t).symm)
  simpa [verticalLineIntegral, sub_eq_zero] using heq

set_option quotPrecheck false in
local notation "extendedStrip" =>
  (fun a b : EReal ↦ {s : ℂ | (s.re : EReal) ∈ Ioo a b})

/-- A decay bound in the complex norm gives a uniform decay bound in height. -/
private theorem polynomialMellin_height_bound {F : ℂ → ℂ} {c d N : ℝ} (hN : 0 ≤ N)
    (h : BddAbove ((fun s : ℂ ↦ ‖s‖ ^ N * ‖F s‖) '' closedStrip c d)) :
    ∃ C ≥ (0 : ℝ), ∀ x ∈ Icc c d, ∀ y : ℝ, y ≠ 0 →
      ‖F (verticalPoint x y)‖ ≤ C / |y| ^ N := by
  obtain ⟨A, hA⟩ := h
  refine ⟨max A 0, le_max_right _ _, fun x hx y hy ↦ ?_⟩
  have hs : verticalPoint x y ∈ closedStrip c d := by
    change (verticalPoint x y).re ∈ Icc c d
    rwa [verticalPoint_re]
  have hle : |y| ≤ ‖verticalPoint x y‖ := by
    simpa only [verticalPoint_im] using Complex.abs_im_le_norm (verticalPoint x y)
  apply (le_div_iff₀ (Real.rpow_pos_of_pos (abs_pos.mpr hy) _)).mpr
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (abs_nonneg _) hle hN) (norm_nonneg _)).trans
    ((hA (mem_image_of_mem _ hs)).trans (le_max_left _ _))

/-- A continuous trace with inverse-power decay has every moment of order strictly below
the decay exponent minus one. -/
private theorem polynomialMellin_integrable_moment {g : ℝ → ℂ} (hg : Continuous g)
    {C N : ℝ} (hC : 0 ≤ C) (h : ∀ y ≠ 0, ‖g y‖ ≤ C / |y| ^ N)
    (m : ℕ) (hm : (m : ℝ) < N - 1) :
    Integrable (fun y : ℝ ↦ y ^ m • g y) := by
  have hq : 1 < N - (m : ℝ) := by linarith
  have hi : Integrable (fun y : ℝ ↦ (1 + ‖y‖) ^ (-(N - (m : ℝ)))) :=
    integrable_one_add_norm (by simpa using hq)
  apply Continuous.locallyIntegrable (by fun_prop) |>.integrable_of_isBigO_cocompact _
    (hi.integrableAtFilter _)
  apply Asymptotics.IsBigO.of_bound (C * (2 : ℝ) ^ (N - (m : ℝ)))
  rw [← Metric.cobounded_eq_cocompact, ← comap_norm_atTop]
  have hlarge : ∀ᶠ y : ℝ in comap norm atTop, 1 ≤ ‖y‖ :=
    tendsto_comap.eventually (eventually_ge_atTop 1)
  filter_upwards [hlarge] with y hy
  rw [Real.norm_eq_abs] at hy
  have hy0 : 0 < |y| := zero_lt_one.trans_le hy
  have hpow : |y| ^ (m : ℝ) / |y| ^ N = |y| ^ (-(N - (m : ℝ))) := by
    rw [← Real.rpow_sub hy0, neg_sub]
  have htail : |y| ^ (-(N - (m : ℝ))) ≤
      (1 + |y|) ^ (-(N - (m : ℝ))) * (2 : ℝ) ^ (N - (m : ℝ)) := by
    calc
      _ ≤ ((1 + |y|) / 2) ^ (-(N - (m : ℝ))) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
      _ = _ := by
        rw [Real.div_rpow (by positivity) (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
          div_inv_eq_mul]
  calc
    ‖y ^ m • g y‖ = |y| ^ (m : ℝ) * ‖g y‖ := by
      rw [norm_smul, norm_pow, Real.norm_eq_abs, Real.rpow_natCast]
    _ ≤ |y| ^ (m : ℝ) * (C / |y| ^ N) :=
      mul_le_mul_of_nonneg_left (h y (abs_pos.mp hy0)) (Real.rpow_nonneg (abs_nonneg _) _)
    _ = C * |y| ^ (-(N - (m : ℝ))) := by rw [← hpow]; ring
    _ ≤ _ := by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by positivity) _), Real.norm_eq_abs]
      calc
        _ ≤ C * ((1 + |y|) ^ (-(N - (m : ℝ))) * (2 : ℝ) ^ (N - (m : ℝ))) :=
          mul_le_mul_of_nonneg_left htail hC
        _ = _ := by ring

/-- Integrable moments give continuous Fourier derivatives vanishing at infinity. -/
private theorem polynomialMellin_fourier_regular {g : ℝ → ℂ} {m : ℕ}
    (h : ∀ j ≤ m, Integrable (fun y : ℝ ↦ y ^ j • g y)) :
    MemLogContDiffZero m (𝓕 g) := by
  have h' (j : ℕ) (hj : (j : ℕ∞) ≤ (m : ℕ∞)) :
      Integrable (fun y : ℝ ↦ y ^ j • g y) := h j (by exact_mod_cast hj)
  refine ⟨Real.contDiff_fourier (fun j hj ↦ ?_), fun j hj ↦ ?_⟩
  · simpa only [norm_smul, norm_pow] using (h' j hj).norm
  · rw [Real.iteratedDeriv_fourier h' (by exact_mod_cast hj)]
    exact Real.zero_at_infty_fourier _

/-- The inverse profile on a line is the Fourier transform of its rescaled trace.
Removing the real exponential weight identifies it with the same normalized contour integral. -/
private theorem polynomialMellin_fourier_eq_vertical (F : ℂ → ℂ) (σ x : ℝ) :
    logWeight (-σ) x * 𝓕 (fun y : ℝ ↦ F (verticalPoint σ ((2 * Real.pi) * y))) x =
      ((2 * Real.pi : ℝ)⁻¹ : ℝ) • ∫ y : ℝ, F (verticalPoint σ y) *
        Complex.exp (-(verticalPoint σ y) * (x : ℂ)) := by
  rw [Real.fourier_eq', ← integral_const_mul, ← abs_of_pos (show 0 < (2 * Real.pi)⁻¹ by positivity),
    ← Measure.integral_comp_mul_left]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [smul_eq_mul, Complex.ofReal_exp, mul_comm _ (F _), mul_left_comm _ (F _),
    ← Complex.exp_add]
  congr 2
  rw [Real.inner_apply]
  push_cast
  ring

open scoped Interval in
/-- The paper's rectangle argument applied to the exponentially weighted trace. -/
private theorem polynomialMellin_contour_shift {F : ℂ → ℂ} {c d C N : ℝ}
    (hcd : c ≤ d) (hN : 0 < N) (hC : 0 ≤ C)
    (hF : DifferentiableOn ℂ F (closedStrip c d))
    (h : ∀ σ ∈ Icc c d, ∀ y : ℝ, y ≠ 0 → ‖F (verticalPoint σ y)‖ ≤ C / |y| ^ N)
    (hc : Complex.VerticalIntegrable F c) (hd : Complex.VerticalIntegrable F d) (x : ℝ) :
    logWeight (-d) x * 𝓕 (fun y : ℝ ↦ F (verticalPoint d ((2 * Real.pi) * y))) x =
    logWeight (-c) x * 𝓕 (fun y : ℝ ↦ F (verticalPoint c ((2 * Real.pi) * y))) x := by
  let K (s : ℂ) := F s * Complex.exp (-s * (x : ℂ))
  have hnorm (σ y : ℝ) : ‖Complex.exp (-(verticalPoint σ y) * (x : ℂ))‖ =
      Real.exp (-σ * x) := by
    simp only [Complex.norm_exp, Complex.mul_re, Complex.neg_re, verticalPoint_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  have hKi (σ : ℝ) (hi : Complex.VerticalIntegrable F σ) : Complex.VerticalIntegrable K σ := by
    have hcont : Continuous (fun y : ℝ ↦ Complex.exp (-(verticalPoint σ y) * (x : ℂ))) := by
      fun_prop
    exact hi.mul_bdd hcont.aestronglyMeasurable
      (Eventually.of_forall fun y ↦ (hnorm σ y).le)
  have hK : DifferentiableOn ℂ K (closedStrip c d) := by
    exact hF.mul (by dsimp [K]; fun_prop)
  let A := Real.exp (max |c| |d| * |x|)
  have hA : 0 ≤ A := (Real.exp_pos _).le
  have hKA (σ : ℝ) (hσ : σ ∈ Icc c d) (y : ℝ) (hy : y ≠ 0) :
      ‖K (verticalPoint σ y)‖ ≤ A * C / |y| ^ N := by
    have hσabs : |σ| ≤ max |c| |d| := by
      apply abs_le.mpr
      exact ⟨(neg_le_neg ((neg_le_abs c).trans (le_max_left _ _))).trans (by simpa using hσ.1),
        hσ.2.trans ((le_abs_self d).trans (le_max_right _ _))⟩
    have hexp : Real.exp (-σ * x) ≤ A := by
      apply Real.exp_le_exp.mpr
      calc
        -σ * x ≤ |σ| * |x| := by simpa only [abs_mul, abs_neg] using le_abs_self (-σ * x)
        _ ≤ max |c| |d| * |x| := mul_le_mul_of_nonneg_right hσabs (abs_nonneg _)
    dsimp only [K]
    rw [norm_mul, hnorm]
    calc
      _ ≤ (C / |y| ^ N) * A :=
        mul_le_mul (h σ hσ y hy) hexp (Real.exp_pos _).le
          (div_nonneg hC (Real.rpow_nonneg (abs_nonneg _) _))
      _ = _ := by ring
  have hh : Tendsto (fun y : ℝ ↦ ∫ σ in c..d, K (verticalPoint σ y)) atAbsInfty (𝓝 0) := by
    have hy : Tendsto (abs : ℝ → ℝ) atAbsInfty atTop := tendsto_comap
    apply squeeze_zero_norm'
    · filter_upwards [hy.eventually (eventually_ge_atTop 1)] with y hy'
      have hy0 : y ≠ 0 := abs_pos.mp (zero_lt_one.trans_le hy')
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro σ hσ
      exact hKA σ (Ioc_subset_Icc_self ((uIoc_of_le hcd) ▸ hσ)) y hy0
    · simpa only [Function.comp_def, zero_mul] using
        (((tendsto_const_nhds (x := A * C)).div_atTop
          ((tendsto_rpow_atTop hN).comp hy)).mul_const |d - c|)
  have hEq := verticalIntegral_eq_of_contour_shift hcd hK (hKi c hc) (hKi d hd) hh
  have hi : (∫ y : ℝ, K (verticalPoint d y)) = ∫ y : ℝ, K (verticalPoint c y) :=
    mul_left_cancel₀ Complex.I_ne_zero hEq
  rw [polynomialMellin_fourier_eq_vertical, polynomialMellin_fourier_eq_vertical]
  exact congrArg (fun z : ℂ ↦ ((2 * Real.pi : ℝ)⁻¹ : ℝ) • z) hi

/-- Bounds from interior lines on either side give integrability of the profile, using the
right line on the positive half-line and the left line on the negative half-line. -/
private theorem polynomialMellin_integrable_profile {g : ℝ → ℂ} (hg : Continuous g)
    {c d C D : ℝ} (hc : 0 < c) (hd : d < 0)
    (hleft : ∀ x, ‖g x‖ ≤ C * Real.exp (c * x))
    (hright : ∀ x, ‖g x‖ ≤ D * Real.exp (d * x)) :
    Integrable g := by
  have hleft' : IntegrableOn g (Iic 0) :=
    ((integrableOn_exp_mul_Iic hc 0).const_mul C).mono'
      hg.aestronglyMeasurable (Eventually.of_forall hleft)
  have hright' : IntegrableOn g (Ioi 0) :=
    ((integrableOn_exp_mul_Ioi hd 0).const_mul D).mono'
      hg.aestronglyMeasurable (Eventually.of_forall hright)
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact hleft'.union hright'

/-- Paper: Proposition B.2.1.8, p. 725. Polynomial decay on bounded closed
substrips gives one continuous inverse for every admissible order. The inverse
is unique on the positive reals among continuous absolutely transformable inverses.
Square integrability for dt/t is expressed in logarithmic coordinates. -/
theorem exists_mellin_of_holomorphicOn_isPolynomialDecay
    (a b : EReal) (hab : a < b) (N : ℝ) (hN : 2 < N)
    (F : ℂ → ℂ) (hF : DifferentiableOn ℂ F (extendedStrip a b))
    (hBound : ∀ c d : ℝ, a < (c : EReal) → c ≤ d → (d : EReal) < b →
      BddAbove ((fun s : ℂ ↦ ‖s‖ ^ N * ‖F s‖) '' closedStrip c d)) :
    ∃ φ : ℝ → ℂ, (∀ s ∈ extendedStrip a b, HasMellin φ s (F s)) ∧
      (∀ m : ℕ, (m : ℝ) < N - 1 → ContDiffOn ℝ (m : ℕ∞) φ (Ioi 0) ∧
        ∀ σ : ℝ, (σ : EReal) ∈ Ioo a b →
          MemLogContDiffZero m (fun x : ℝ ↦ logWeight σ x * φ (Real.exp x)) ∧
          MemLp (fun x : ℝ ↦ logWeight σ x * φ (Real.exp x)) 2 volume) ∧
      ∀ ψ : ℝ → ℂ, ContinuousOn ψ (Ioi 0) → (∀ s ∈ extendedStrip a b, HasMellin ψ s (F s)) →
        EqOn ψ φ (Ioi 0) := by
  have hNpos : 0 < N := by linarith
  have h0 : ((0 : ℕ) : ℝ) < N - 1 := by push_cast; linarith
  obtain ⟨σ₀, hσ₀⟩ := EReal.exists_between_coe_real hab
  let k : ℝ := 2 * Real.pi
  have hk : 0 < k := by dsimp [k]; positivity
  have hpoint (σ : ℝ) (hσ : (σ : EReal) ∈ Ioo a b) (y : ℝ) :
      verticalPoint σ y ∈ extendedStrip a b := by
    change ((verticalPoint σ y).re : EReal) ∈ Ioo a b
    rwa [verticalPoint_re]
  have htrace (σ : ℝ) (hσ : (σ : EReal) ∈ Ioo a b) :
      Continuous (fun y : ℝ ↦ F (verticalPoint σ y)) :=
    hF.continuousOn.comp_continuous (by fun_prop) (hpoint σ hσ)
  have hmom (σ : ℝ) (hσ : (σ : EReal) ∈ Ioo a b) (j : ℕ) (hj : (j : ℝ) < N - 1) :
      Integrable (fun y : ℝ ↦ y ^ j • F (verticalPoint σ y)) := by
    obtain ⟨C, hC, h⟩ := polynomialMellin_height_bound hNpos.le
      (hBound σ σ hσ.1 le_rfl hσ.2)
    exact polynomialMellin_integrable_moment (htrace σ hσ) hC
      (h σ (mem_Icc.mpr ⟨le_rfl, le_rfl⟩)) j hj
  have htraceInt (σ : ℝ) (hσ : (σ : EReal) ∈ Ioo a b) :
      Complex.VerticalIntegrable F σ := by
    rw [Complex.VerticalIntegrable]
    simpa only [pow_zero, one_smul] using hmom σ hσ 0 h0
  let trace (σ y : ℝ) := F (verticalPoint σ (k * y))
  let G (σ : ℝ) := 𝓕 (trace σ)
  have hreg (σ : ℝ) (hσ : (σ : EReal) ∈ Ioo a b) (m : ℕ) (hm : (m : ℝ) < N - 1) :
      MemLogContDiffZero m (G σ) := by
    apply polynomialMellin_fourier_regular
    intro j hj
    have hj' : (j : ℝ) < N - 1 := (Nat.cast_le.mpr hj).trans_lt hm
    refine (((hmom σ hσ j hj').comp_mul_left' hk.ne').smul (k ^ j)⁻¹).congr
      (Eventually.of_forall fun y ↦ ?_)
    change (k ^ j)⁻¹ • ((k * y) ^ j • trace σ y) = y ^ j • trace σ y
    rw [mul_pow k y, ← mul_smul, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hk.ne'), one_mul]
  have hGcont (σ : ℝ) (hσ : (σ : EReal) ∈ Ioo a b) : Continuous (G σ) :=
    (hreg σ hσ 0 h0).1.continuous
  have hshiftOrdered (c d : ℝ) (hc : (c : EReal) ∈ Ioo a b) (hd : (d : EReal) ∈ Ioo a b)
      (hcd : c ≤ d) (x : ℝ) : logWeight (-d) x * G d x = logWeight (-c) x * G c x := by
    obtain ⟨C, hC, h⟩ := polynomialMellin_height_bound hNpos.le
      (hBound c d hc.1 hcd hd.2)
    apply polynomialMellin_contour_shift hcd hNpos hC _ h
      (htraceInt c hc) (htraceInt d hd) x
    refine hF.mono fun s hs ↦ ⟨hc.1.trans_le ?_, lt_of_le_of_lt ?_ hd.2⟩
    · exact_mod_cast hs.1
    · exact_mod_cast hs.2
  have hshift (σ τ : ℝ) (hσ : (σ : EReal) ∈ Ioo a b) (hτ : (τ : EReal) ∈ Ioo a b)
      (x : ℝ) : logWeight (-σ) x * G σ x = logWeight (-τ) x * G τ x := by
    rcases le_total σ τ with h | h
    · exact (hshiftOrdered σ τ hσ hτ h x).symm
    · exact hshiftOrdered τ σ hτ hσ h x
  have hweight (σ τ : ℝ) (hσ : (σ : EReal) ∈ Ioo a b) (hτ : (τ : EReal) ∈ Ioo a b)
      (x : ℝ) : logWeight (σ - τ) x * G τ x = G σ x := by
    have he (ρ : ℝ) : logWeight σ x * logWeight (-ρ) x = logWeight (σ - ρ) x := by
      dsimp only
      rw [← Complex.ofReal_mul, ← Real.exp_add, ← add_mul, ← sub_eq_add_neg]
    calc
      _ = logWeight σ x * (logWeight (-τ) x * G τ x) := by rw [← mul_assoc, he]
      _ = logWeight σ x * (logWeight (-σ) x * G σ x) := by rw [hshift σ τ hσ hτ x]
      _ = _ := by
        rw [← mul_assoc, he]
        simp
  -- Shift to a different neighboring line on each half of the log axis.
  have hGint (σ : ℝ) (hσ : (σ : EReal) ∈ Ioo a b) : Integrable (G σ) := by
    obtain ⟨c, hac, hcσ⟩ := EReal.exists_between_coe_real hσ.1
    obtain ⟨d, hσd, hdb⟩ := EReal.exists_between_coe_real hσ.2
    have hc : (c : EReal) ∈ Ioo a b := ⟨hac, hcσ.trans hσ.2⟩
    have hd : (d : EReal) ∈ Ioo a b := ⟨hσ.1.trans hσd, hdb⟩
    have hcs : c < σ := by exact_mod_cast hcσ
    have hsd : σ < d := by exact_mod_cast hσd
    have hGbound (τ : ℝ) (hτ : (τ : EReal) ∈ Ioo a b) (x : ℝ) :
        ‖G σ x‖ ≤ (∫ y : ℝ, ‖trace τ y‖) * Real.exp ((σ - τ) * x) := by
      rw [← hweight σ τ hσ hτ x, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]
      exact mul_le_mul_of_nonneg_right (Real.norm_fourier_le_integral_norm _ _) (Real.exp_pos _).le
    exact polynomialMellin_integrable_profile (hGcont σ hσ) (sub_pos.mpr hcs) (sub_neg.mpr hsd)
      (hGbound c hc) (hGbound d hd)
  have hGL2 (σ : ℝ) (hσ : (σ : EReal) ∈ Ioo a b) : MemLp (G σ) 2 volume := by
    apply (memLp_two_iff_integrable_sq_norm (hGint σ hσ).aestronglyMeasurable).mpr
    simpa only [pow_two] using (hGint σ hσ).norm.bdd_mul (hGint σ hσ).norm.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact Real.norm_fourier_le_integral_norm (trace σ) x)
  let g (x : ℝ) := logWeight (-σ₀) x * G σ₀ x
  let φ := fromLog g
  have hφWeight (σ : ℝ) (hσ : (σ : EReal) ∈ Ioo a b) :
      (fun x : ℝ ↦ logWeight σ x * φ (Real.exp x)) = G σ := by
    funext x
    simp only [φ, g, Real.log_exp]
    rw [hshift σ₀ σ hσ₀ hσ x, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
    simp
  have hφreg (m : ℕ) (hm : (m : ℝ) < N - 1) : ContDiffOn ℝ (m : ℕ∞) φ (Ioi 0) := by
    have hExp : ContDiff ℝ (m : ℕ∞) (fun x : ℝ ↦ Real.exp (-σ₀ * x)) := by fun_prop
    have hg : ContDiff ℝ (m : ℕ∞) g :=
      (Complex.ofRealCLM.contDiff.comp hExp).mul (hreg σ₀ hσ₀ m hm).1
    exact hg.comp_contDiffOn (Real.contDiffOn_log.mono fun t ht ↦ (mem_Ioi.mp ht).ne')
  have hφMellin (s : ℂ) (hs : s ∈ extendedStrip a b) : HasMellin φ s (F s) := by
    have hs' : (s.re : EReal) ∈ Ioo a b := hs
    refine ⟨mellinConvergent_of_integrable_logWeight g s ?_, ?_⟩
    · have he : (fun x : ℝ ↦ logWeight s.re x * g x) = G s.re := by
        simpa only [φ, Real.log_exp] using hφWeight s.re hs'
      exact he ▸ hGint s.re hs'
    · have htc : Continuous (trace s.re) := (htrace s.re hs').comp
          (show Continuous (fun y : ℝ ↦ k * y) by fun_prop)
      have hEq : 𝓕⁻ (G s.re) = trace s.re :=
        htc.fourierInv_fourier_eq ((htraceInt s.re hs').comp_mul_left' hk.ne') (hGint s.re hs')
      rw [mellin_eq_fourier]
      have hneg : (fun u : ℝ ↦ Real.exp (-s.re * u) • φ (Real.exp (-u))) =
          fun u : ℝ ↦ G s.re (-u) := by
        funext u
        simpa only [Complex.real_smul, smul_eq_mul, mul_neg, neg_mul] using
          congrFun (hφWeight s.re hs') (-u)
      rw [hneg, ← Real.fourierInv_eq_fourier_comp_neg, hEq]
      change F (verticalPoint s.re (k * (s.im / k))) = F s
      have hy : k * (s.im / k) = s.im := by rw [mul_comm, div_mul_cancel₀ _ hk.ne']
      rw [hy]
      exact congrArg F (Complex.re_add_im s)
  refine ⟨φ, hφMellin, fun m hm ↦ ⟨hφreg m hm, fun σ hσ ↦ ?_⟩, ?_⟩
  · rw [hφWeight σ hσ]
    exact ⟨hreg σ hσ m hm, hGL2 σ hσ⟩
  · have hinv (f : ℝ → ℂ) (hfc : ContinuousOn f (Ioi 0))
        (hf : ∀ s ∈ extendedStrip a b, HasMellin f s (F s)) {t : ℝ} (ht : 0 < t) :
        mellinInv σ₀ F t = f t := by
      have hline (y : ℝ) : mellin f (verticalPoint σ₀ y) = F (verticalPoint σ₀ y) :=
        (hf _ (hpoint σ₀ hσ₀ y)).2
      have hif : Complex.VerticalIntegrable (mellin f) σ₀ :=
        (htraceInt σ₀ hσ₀).congr (Eventually.of_forall fun y ↦ (hline y).symm)
      have hσ₀' : (σ₀ : ℂ) ∈ extendedStrip a b := by
        change (((σ₀ : ℂ).re : ℝ) : EReal) ∈ Ioo a b
        simpa only [Complex.ofReal_re, mem_Ioo] using hσ₀
      calc
        mellinInv σ₀ F t = mellinInv σ₀ (mellin f) t := by
          rw [mellinInv, mellinInv]
          congr 1
          refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
          exact congrArg (fun z : ℂ ↦ (t : ℂ) ^ (-(verticalPoint σ₀ y)) • z) (hline y).symm
        _ = f t := mellinInv_mellin_eq σ₀ f ht (hf _ hσ₀').1 hif
          (hfc.continuousAt (Ioi_mem_nhds ht))
    intro ψ hψ hψMellin t ht
    exact (hinv ψ hψ hψMellin ht).symm.trans
      (hinv φ (hφreg 0 h0).continuousOn hφMellin ht)

/-- Two-sided decay gives Schwartz profiles for weights of either sign. -/
private theorem exponentialDecay_weighted_schwartz (f : 𝓢(ℝ, ℂ)) (hf : ExponentialDecay f) (c : ℝ) :
    ∃ g : 𝓢(ℝ, ℂ), ∀ x : ℝ, g x = logWeight c x * f x := by
  by_cases hc : 0 ≤ c
  · exact (forwardSemiExponentialDecay_iff_weighted_schwartz f).mp hf.1 c hc
  obtain ⟨R, hR, _⟩ := exists_schwartzLogReflection
  have hr : ForwardSemiExponentialDecay (R f) :=
    (backwardSemiExponentialDecay_iff_forward_reflected (R f) f
      (fun x ↦ by rw [hR, neg_neg])).mp hf.2
  obtain ⟨g, hg⟩ := (forwardSemiExponentialDecay_iff_weighted_schwartz (R f)).mp hr (-c) (by linarith)
  exact ⟨R g, fun x ↦ by simp only [hR, hg, neg_neg, neg_mul_neg]⟩

/-- Paper: Remark B.2.1.2, p. 720. Two-sided decay is equivalent to the
Schwartz condition on the logarithmic profile at every real weight. -/
theorem exponentialDecay_iff_weighted_schwartz (f : 𝓢(ℝ, ℂ)) :
    ExponentialDecay f ↔ ∀ A : ℝ, ∃ g : 𝓢(ℝ, ℂ), ∀ x : ℝ, g x = logWeight A x * f x := by
  refine ⟨exponentialDecay_weighted_schwartz f, fun h ↦ ⟨?_, ?_⟩⟩
  · exact (forwardSemiExponentialDecay_iff_weighted_schwartz f).mpr fun A _ ↦ h A
  · obtain ⟨R, hR, _⟩ := exists_schwartzLogReflection
    apply (backwardSemiExponentialDecay_iff_forward_reflected (R f) f
      (fun x ↦ by rw [hR, neg_neg])).mpr
    refine (forwardSemiExponentialDecay_iff_weighted_schwartz (R f)).mpr fun A _ ↦ ?_
    obtain ⟨g, hg⟩ := h (-A)
    exact ⟨R g, fun x ↦ by simp only [hR, hg, neg_mul_neg]⟩

section ExponentialMellin

variable (f : 𝓢(ℝ, ℂ)) (hf : ExponentialDecay f)

include hf

/-- Paper: Equation (B.2.1.26), p. 727. The Mellin integral of an
exponentially decaying function converges absolutely at every complex exponent. -/
theorem mellinConvergent_of_exponentialDecay (s : ℂ) :
    MellinConvergent (fromLog f) s := by
  obtain ⟨g, hg⟩ := exponentialDecay_weighted_schwartz f hf s.re
  exact mellinConvergent_of_integrable_logWeight f s
    ((g.integrable (μ := volume)).congr (Eventually.of_forall hg))

/-- Paper: Proposition B.2.1.9(1), p. 727. The Mellin transform of an
exponentially decaying function is entire. -/
theorem differentiable_mellin_of_exponentialDecay :
    Differentiable ℂ (mellin (fromLog f)) := by
  intro s
  let A : ℝ := |s.re| + 1
  have hA : 0 < A := by dsimp [A]; positivity
  refine mellin_differentiableAt_of_isBigO_rpow (a := A) (b := -A)
    (fromLog_locallyIntegrable f) (isBigO_fromLog_atTop f hf.1 hA) ?_ ?_ ?_
  · dsimp [A]
    linarith [le_abs_self s.re]
  · apply isBigO_comp_log_rpow_of_isBigO_exp _ Real.tendsto_log_nhdsGT_zero
      self_mem_nhdsWithin
    simpa only [neg_neg, iteratedDeriv_zero] using hf.2 0 A hA
  · dsimp [A]
    linarith [neg_abs_le s.re]

/-- Paper: Proposition B.2.1.9(2), p. 727. The Mellin transform satisfies
every inverse-power height bound uniformly on each bounded closed strip. -/
theorem mellin_heightBound_of_exponentialDecay (a b : ℝ) (hab : a < b) (N : ℕ) (hN : 1 ≤ N) :
    ∃ C > (0 : ℝ), heightBound (mellin (fromLog f)) (Icc a b) N C := by
  -- Weight the profile so that the translated strip lies in the right half-plane.
  let c := a - 1
  obtain ⟨g, hg⟩ := exponentialDecay_weighted_schwartz f hf c
  have hgForward : ForwardSemiExponentialDecay g := by
    apply (forwardSemiExponentialDecay_iff_weighted_schwartz g).mpr
    intro A _
    obtain ⟨k, hk⟩ := exponentialDecay_weighted_schwartz f hf (A + c)
    refine ⟨k, fun x ↦ ?_⟩
    simp only [hk, hg, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, add_mul]
  obtain ⟨C, hC, hbound⟩ := mellin_heightBound_of_forwardSemiExponentialDecay g hgForward
    (a - c) (b - c) (by dsimp [c]; linarith) (sub_lt_sub_right hab c) N hN
  refine ⟨C, hC, fun σ hσ y hy ↦ ?_⟩
  have hshift : mellin (fromLog g) (verticalPoint (σ - c) y) =
      mellin (fromLog f) (verticalPoint σ y) := by
    rw [mellin_fromLog_eq_integral_cexp, mellin_fromLog_eq_integral_cexp]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only [hg, Complex.ofReal_exp, Complex.ofReal_mul]
    rw [mul_comm _ (f x), mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [← hshift]
  exact hbound (σ - c) ⟨sub_le_sub_right hσ.1 c, sub_le_sub_right hσ.2 c⟩ y hy

omit hf in
/-- A function on the line with a uniform bound and an inverse-power bound away from zero
satisfies the vertical `Lᵖ` bound of (B.2.1.28): the uniform bound is used where
`|y| < 1 / 2`, a set of measure one, and the inverse-power bound on the rest. -/
private theorem eLpNorm_le_of_bound_of_heightBound {g : ℝ → ℂ}
    (hg : AEStronglyMeasurable g volume) {p : ℝ} (hp : 1 ≤ p) {N : ℕ} (hN : 1 < N)
    {S C : ℝ} (hS : 0 ≤ S) (hC : 0 ≤ C) (hsup : ∀ y, ‖g y‖ ≤ S)
    (hdecay : ∀ y, y ≠ 0 → ‖g y‖ ≤ C / |y| ^ N) :
    eLpNorm g (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal ((S ^ p + C ^ p * lpTail p N) ^ (1 / p)) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = p * (N : ℝ) := ⟨_, rfl⟩
  have he2 : 2 ≤ e := by
    have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
    rw [he]
    nlinarith
  have hT : MeasurableSet {y : ℝ | 1 / 2 ≤ |y|} :=
    measurableSet_le measurable_const continuous_abs.measurable
  -- The tail is integrable: it is dominated by a multiple of `(1 + y ^ 2)⁻¹`.
  have htail : Integrable ({y : ℝ | 1 / 2 ≤ |y|}.indicator fun y : ℝ ↦ 1 / |y| ^ e) := by
    refine (integrable_inv_one_add_sq.const_mul ((2 : ℝ) ^ (e + 1))).mono'
      ((measurable_const.div (continuous_abs.measurable.pow_const e)).indicator
        hT).aestronglyMeasurable (Eventually.of_forall fun y ↦ ?_)
    have hy2 : (0 : ℝ) < 1 + y ^ 2 := by positivity
    by_cases hy : 1 / 2 ≤ |y|
    · have hypos : 0 < |y| := lt_of_lt_of_le (by norm_num) hy
      have hpow : 0 < |y| ^ e := Real.rpow_pos_of_pos hypos e
      have hkey : 1 + y ^ 2 ≤ (2 : ℝ) ^ (e + 1) * |y| ^ e := by
        have h1 : (2 * |y|) ^ (2 : ℝ) ≤ (2 * |y|) ^ e :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) he2
        rw [Real.rpow_two, Real.mul_rpow (by norm_num) (abs_nonneg y)] at h1
        rw [Real.rpow_add (by norm_num), Real.rpow_one, ← sq_abs y]
        nlinarith [mul_le_mul hy hy (by norm_num) (abs_nonneg y)]
      rw [indicator_of_mem (show y ∈ {y : ℝ | 1 / 2 ≤ |y|} from hy),
        Real.norm_of_nonneg (one_div_nonneg.mpr hpow.le), ← div_eq_mul_inv,
        div_le_div_iff₀ hpow hy2, one_mul]
      exact hkey
    · rw [indicator_of_notMem (show y ∉ {y : ℝ | 1 / 2 ≤ |y|} from hy), norm_zero]
      exact mul_nonneg (Real.rpow_nonneg (by norm_num) _) (inv_nonneg.mpr hy2.le)
  have hu : IntegrableOn (fun y : ℝ ↦ 1 / |y| ^ e) {y : ℝ | 1 / 2 ≤ |y|} :=
    (integrable_indicator_iff hT).mp htail
  have hvol : volume {y : ℝ | 1 / 2 ≤ |y|}ᶜ = 1 := by
    have hset : {y : ℝ | 1 / 2 ≤ |y|}ᶜ = Ioo (-(1 / 2)) (1 / 2) := by
      ext y
      simp only [mem_compl_iff, mem_ofPred_eq, not_le, mem_Ioo, abs_lt]
    rw [hset, Real.volume_Ioo]
    norm_num
  have hpt_in (y : ℝ) (hy : y ∈ {y : ℝ | 1 / 2 ≤ |y|}) :
      ‖g y‖ₑ ^ p ≤ ENNReal.ofReal (C ^ p * (1 / |y| ^ e)) := by
    have hypos : 0 < |y| := lt_of_lt_of_le (by norm_num) hy
    have hy0 : y ≠ 0 := abs_pos.mp hypos
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
    refine ENNReal.ofReal_le_ofReal ?_
    calc ‖g y‖ ^ p ≤ (C / |y| ^ N) ^ p :=
          Real.rpow_le_rpow (norm_nonneg _) (hdecay y hy0) hp0.le
      _ = C ^ p * (1 / |y| ^ e) := by
          rw [Real.div_rpow hC (pow_nonneg hypos.le _), he, mul_comm p,
            Real.rpow_natCast_mul hypos.le, mul_one_div]
  have hpt_out (y : ℝ) : ‖g y‖ₑ ^ p ≤ ENNReal.ofReal (S ^ p) := by
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _) (hsup y) hp0.le)
  have hSp : 0 ≤ S ^ p := Real.rpow_nonneg hS p
  have hCt : 0 ≤ C ^ p * lpTail p N :=
    mul_nonneg (Real.rpow_nonneg hC p) (integral_nonneg fun y ↦
      one_div_nonneg.mpr (Real.rpow_nonneg (abs_nonneg y) _))
  have hlin : ∫⁻ y, ‖g y‖ₑ ^ p ≤ ENNReal.ofReal (S ^ p + C ^ p * lpTail p N) := by
    have h1 : ∫⁻ y in {y : ℝ | 1 / 2 ≤ |y|}, ‖g y‖ₑ ^ p ≤
        ENNReal.ofReal (C ^ p * lpTail p N) := by
      refine (setLIntegral_mono' hT hpt_in).trans_eq ?_
      rw [← ofReal_integral_eq_lintegral_ofReal (Integrable.const_mul hu _)
        (Eventually.of_forall fun y ↦ mul_nonneg (Real.rpow_nonneg hC p)
          (one_div_nonneg.mpr (Real.rpow_nonneg (abs_nonneg y) _))),
        integral_const_mul, he]
    have h2 : ∫⁻ y in {y : ℝ | 1 / 2 ≤ |y|}ᶜ, ‖g y‖ₑ ^ p ≤ ENNReal.ofReal (S ^ p) := by
      refine (setLIntegral_mono' hT.compl fun y _ ↦ hpt_out y).trans_eq ?_
      rw [setLIntegral_const, hvol, mul_one]
    rw [← lintegral_add_compl _ hT, add_comm (S ^ p), ENNReal.ofReal_add hCt hSp]
    exact add_le_add h1 h2
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
    ENNReal.ofReal_ne_top hg, ENNReal.toReal_ofReal hp0.le,
    ← ENNReal.ofReal_rpow_of_nonneg (add_nonneg hSp hCt) (one_div_nonneg.mpr hp0.le)]
  exact ENNReal.rpow_le_rpow hlin (one_div_nonneg.mpr hp0.le)

omit hf in
/-- Two-sided exponential decay makes every symmetric exponential weight integrable. -/
private theorem integrable_exp_mul_abs_mul_norm_of_exponentialDecay (g : 𝓢(ℝ, ℂ))
    (hg : ExponentialDecay g) (c : ℝ) :
    Integrable fun x : ℝ ↦ Real.exp (c * |x|) * ‖g x‖ := by
  obtain ⟨G₁, hG₁⟩ := exponentialDecay_weighted_schwartz g hg c
  obtain ⟨G₂, hG₂⟩ := exponentialDecay_weighted_schwartz g hg (-c)
  refine ((G₁.integrable (μ := volume)).norm.add (G₂.integrable (μ := volume)).norm).mono'
    ((Real.continuous_exp.comp (continuous_const.mul continuous_abs)).mul
      g.continuous.norm).aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
  have e1 : ‖G₁ x‖ = Real.exp (c * x) * ‖g x‖ := by
    rw [hG₁, norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le]
  have e2 : ‖G₂ x‖ = Real.exp (-c * x) * ‖g x‖ := by
    rw [hG₂, norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le]
  change ‖Real.exp (c * |x|) * ‖g x‖‖ ≤ ‖G₁ x‖ + ‖G₂ x‖
  rw [e1, e2, Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)), ← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rcases abs_cases x with ⟨hx, _⟩ | ⟨hx, _⟩
  · rw [hx]
    linarith [Real.exp_pos (-c * x)]
  · rw [hx, mul_neg, ← neg_mul]
    linarith [Real.exp_pos (c * x)]

/-- Paper: Proposition B.2.1.9(3), p. 727. On a closed strip, the vertical
Lᵖ norms satisfy the bound with the exponentially weighted L¹ term.
Deviation: The L¹ term uses the logarithmic coordinate, and the constant from
part (2) is supplied with its bound. -/
theorem mellin_verticalLp_of_exponentialDecay
    (a b : ℝ) (hab : a < b) (p : ℝ) (hp : 1 ≤ p)
    (N : ℕ) (hN : 1 < N) (C : ℝ) (hC : heightBound (mellin (fromLog f)) (Icc a b) N C) :
    ∀ σ ∈ Icc a b,
      eLpNorm (verticalTrace (mellin (fromLog f)) σ) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal
          (((∫ x : ℝ, Real.exp ((max |a| |b| + (N : ℝ)) * |x|) * ‖f x‖) ^ p +
            C ^ p * lpTail p N) ^ (1 / p)) := by
  intro σ hσ
  have hC0 : 0 ≤ C := by
    have h := hC σ hσ 1 one_ne_zero
    rw [abs_one, one_pow, div_one] at h
    exact (norm_nonneg _).trans h
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = max |a| |b| + (N : ℝ) := ⟨_, rfl⟩
  have hInt : Integrable (fun x : ℝ ↦ Real.exp (c * |x|) * ‖f x‖) :=
    integrable_exp_mul_abs_mul_norm_of_exponentialDecay f hf c
  -- The Mellin integral is bounded by the weighted `L¹` norm at every height.
  have hsup (y : ℝ) : ‖mellin (fromLog f) ((σ : ℂ) + (y : ℂ) * Complex.I)‖ ≤
      ∫ x : ℝ, Real.exp (c * |x|) * ‖f x‖ := by
    rw [mellin_fromLog_eq_integral_exp]
    refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
      (Eventually.of_forall fun x ↦ norm_nonneg _) hInt (Eventually.of_forall fun x ↦ ?_))
    change ‖Complex.exp (((σ : ℂ) + (y : ℂ) * Complex.I) * (x : ℂ)) * f x‖ ≤
      Real.exp (c * |x|) * ‖f x‖
    have h1 : (((σ : ℂ) + (y : ℂ) * Complex.I) * (x : ℂ)).re = σ * x := by simp
    rw [norm_mul, Complex.norm_exp, h1]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
    have hσM : |σ| ≤ max |a| |b| := abs_le_max_abs_abs hσ.1 hσ.2
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    calc σ * x ≤ |σ * x| := le_abs_self _
      _ = |σ| * |x| := abs_mul σ x
      _ ≤ c * |x| := by
          rw [hc]
          exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg x)
  have hline : Continuous (fun y : ℝ ↦ (σ : ℂ) + (y : ℂ) * Complex.I) := by fun_prop
  have hres := eLpNorm_le_of_bound_of_heightBound
    (g := fun y : ℝ ↦ mellin (fromLog f) ((σ : ℂ) + (y : ℂ) * Complex.I))
    ((differentiable_mellin_of_exponentialDecay f hf).continuous.comp
      hline).aestronglyMeasurable hp hN
    (integral_nonneg fun x ↦ mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) hC0 hsup
    (hC σ hσ)
  rw [hc] at hres
  exact hres

omit hf in
/-- The exponential twist of an exponentially decaying profile is integrable at every
complex exponent. -/
private theorem integrable_cexp_mul_of_exponentialDecay (g : 𝓢(ℝ, ℂ)) (hg : ExponentialDecay g)
    (s : ℂ) : Integrable fun x : ℝ ↦ Complex.exp (s * x) * g x := by
  obtain ⟨G, hG⟩ := exponentialDecay_weighted_schwartz g hg s.re
  refine (G.integrable (μ := volume)).mono
    ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
      g.continuous).aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
  have hexp : ‖Complex.exp (s * x)‖ = Real.exp (s.re * x) := by
    rw [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero]
  rw [hG, norm_mul, norm_mul, hexp, Complex.norm_of_nonneg (Real.exp_pos _).le]

omit hf in
/-- One integration by parts against the exponential at an arbitrary complex exponent. Two-sided
decay makes both boundary terms vanish. -/
private theorem integral_cexp_mul_derivCLM_of_exponentialDecay (g : 𝓢(ℝ, ℂ))
    (hg : ExponentialDecay g) (s : ℂ) :
    ∫ x : ℝ, Complex.exp (s * x) * SchwartzMap.derivCLM ℂ ℂ g x =
      -s * ∫ x : ℝ, Complex.exp (s * x) * g x := by
  let u := fun x : ℝ ↦ Complex.exp (s * x)
  let u' := fun x : ℝ ↦ s * Complex.exp (s * x)
  have hu (x : ℝ) : HasDerivAt u (u' x) x := by
    have hlin : HasDerivAt (fun t : ℝ ↦ s * ↑t) s x := by
      simpa [mul_one] using ((hasDerivAt_id x).ofReal_comp.const_mul s)
    simpa [u, u', mul_comm] using hlin.cexp
  have hv (x : ℝ) : HasDerivAt (g : ℝ → ℂ) (SchwartzMap.derivCLM ℂ ℂ g x) x := by
    rw [SchwartzMap.derivCLM_apply]
    exact g.differentiableAt.hasDerivAt
  have huv : Integrable (u * (g : ℝ → ℂ)) := integrable_cexp_mul_of_exponentialDecay g hg s
  have huv' : Integrable (u * ⇑(SchwartzMap.derivCLM ℂ ℂ g)) :=
    integrable_cexp_mul_of_exponentialDecay _ (hg.deriv g) s
  have hu'v : Integrable (u' * (g : ℝ → ℂ)) := by
    have hfun : u' * (g : ℝ → ℂ) = fun x ↦ s * (u x * g x) := by
      funext x
      simp only [Pi.mul_apply, u, u']
      ring
    rw [hfun]
    exact huv.const_mul s
  have hparts : ∫ x, u x * SchwartzMap.derivCLM ℂ ℂ g x = -∫ x, u' x * g x :=
    integral_mul_deriv_eq_deriv_mul_of_integrable (fun x _ ↦ hu x) (fun x _ ↦ hv x) huv' hu'v huv
  have hsmul : ∫ x, u' x * g x = s * ∫ x, u x * g x := by
    have hfun : (fun x ↦ u' x * g x) = fun x ↦ s * (u x * g x) := by
      funext x
      simp only [u, u']
      ring
    rw [hfun]
    exact integral_const_mul s fun x ↦ u x * g x
  rw [hsmul] at hparts
  rw [neg_mul]
  exact hparts

omit hf in
/-- Iterating the integration by parts: the `N`th logarithmic derivative is again an
exponentially decaying profile, with no larger support, whose exponential twist integrates to
`(-s) ^ N` times that of the original profile. -/
private theorem exists_derivProfile_of_exponentialDecay (g : 𝓢(ℝ, ℂ))
    (hg : ExponentialDecay g) (N : ℕ) :
    ∃ h : 𝓢(ℝ, ℂ), ExponentialDecay h ∧ tsupport (h : ℝ → ℂ) ⊆ tsupport (g : ℝ → ℂ) ∧
      ∀ s : ℂ, ∫ x : ℝ, Complex.exp (s * x) * h x =
        (-s) ^ N * ∫ x : ℝ, Complex.exp (s * x) * g x := by
  induction N with
  | zero => exact ⟨g, hg, subset_rfl, fun s ↦ by rw [pow_zero, one_mul]⟩
  | succ N ih =>
    obtain ⟨h, hh, hsupp, hint⟩ := ih
    refine ⟨SchwartzMap.derivCLM ℂ ℂ h, hh.deriv h, ?_, fun s ↦ ?_⟩
    · rw [show (⇑(SchwartzMap.derivCLM ℂ ℂ h) : ℝ → ℂ) = _root_.deriv h from
        funext (SchwartzMap.derivCLM_apply ℂ h)]
      exact (tsupport_deriv_subset (f := (h : ℝ → ℂ))).trans hsupp
    · rw [integral_cexp_mul_derivCLM_of_exponentialDecay h hh s, hint s, pow_succ]
      ring

/-- Paper: Proposition B.2.1.9(4), p. 727. Support in t > 1 permits the
choice of one height-decay constant for the whole left half-plane. -/
theorem mellin_heightBound_left_of_exponentialDecay
    (hSupport : tsupport (f : ℝ → ℂ) ⊆ Ioi 0) (b : ℝ) (N : ℕ) (hN : 1 ≤ N) :
    ∃ C > (0 : ℝ), heightBound (mellin (fromLog f)) (Iic b) N C := by
  -- Integrate by parts `N` times: `(-s) ^ N * M(s)` is the twisted integral of the `N`th
  -- logarithmic derivative `h`, which still vanishes on the nonpositive half-line.
  obtain ⟨h, hh, hsupp, hint⟩ := exists_derivProfile_of_exponentialDecay f hf N
  obtain ⟨G, hG⟩ := exponentialDecay_weighted_schwartz h hh (max b 0)
  have hGint : Integrable (fun x : ℝ ↦ ‖G x‖) := (G.integrable (μ := volume)).norm
  refine ⟨(∫ x : ℝ, ‖G x‖) + 1,
    add_pos_of_nonneg_of_pos (integral_nonneg fun _ ↦ norm_nonneg _) one_pos, fun σ hσ y hy ↦ ?_⟩
  have hσb : σ ≤ b := hσ
  set s : ℂ := (σ : ℂ) + (y : ℂ) * Complex.I with hs
  have hre : s.re = σ := by simp [s]
  have him : s.im = y := by simp [s]
  -- On the support, `x > 0` and `σ ≤ b`, so the weight `exp (σ x)` is at most `exp (max b 0 * x)`.
  have hpoint (x : ℝ) : ‖Complex.exp (s * x) * h x‖ ≤ ‖G x‖ := by
    by_cases hx : 0 < x
    · have hexp : ‖Complex.exp (s * x)‖ = Real.exp (σ * x) := by
        rw [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
          sub_zero, hre]
      rw [hG, norm_mul, norm_mul, hexp, Complex.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (hσb.trans (le_max_left b 0)) hx.le)) (norm_nonneg _)
    · have hx0 : h x = 0 :=
        image_eq_zero_of_notMem_tsupport fun hmem ↦ hx (hSupport (hsupp hmem))
      rw [hx0, mul_zero, norm_zero]
      exact norm_nonneg _
  have hbound : ‖∫ x : ℝ, Complex.exp (s * x) * h x‖ ≤ ∫ x : ℝ, ‖G x‖ :=
    norm_integral_le_of_norm_le hGint (Eventually.of_forall hpoint)
  rw [hint s, ← mellin_fromLog_eq_integral_exp, norm_mul, norm_pow, norm_neg] at hbound
  have hy0 : 0 < |y| ^ N := pow_pos (abs_pos.mpr hy) N
  have hys : |y| ^ N ≤ ‖s‖ ^ N :=
    pow_le_pow_left₀ (abs_nonneg y) (him ▸ Complex.abs_im_le_norm s) N
  rw [le_div_iff₀ hy0]
  calc ‖mellin (fromLog f) s‖ * |y| ^ N
      ≤ ‖mellin (fromLog f) s‖ * ‖s‖ ^ N := mul_le_mul_of_nonneg_left hys (norm_nonneg _)
    _ = ‖s‖ ^ N * ‖mellin (fromLog f) s‖ := mul_comm _ _
    _ ≤ ∫ x : ℝ, ‖G x‖ := hbound
    _ ≤ (∫ x : ℝ, ‖G x‖) + 1 := le_add_of_nonneg_right zero_le_one

/-- Paper: Proposition B.2.1.9(4), p. 727. If the function is supported in
t > 1, its Mellin transform belongs to each left half-plane Hardy class with p ≥ 1. -/
theorem memLeftHardy_mellin_of_exponentialDecay
    (hSupport : tsupport (f : ℝ → ℂ) ⊆ Ioi 0) (b p : ℝ) (hp : 1 ≤ p) :
    MemLeftHardy (mellin (fromLog f)) b p := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hcont : Continuous (mellin (fromLog f)) :=
    (differentiable_mellin_of_exponentialDecay f hf).continuous
  refine ⟨hp0, (differentiable_mellin_of_exponentialDecay f hf).differentiableOn, ?_⟩
  -- A bound at every height: on the support the weight `exp (b x)` dominates `exp (σ x)`.
  have hInt : Integrable (fun x : ℝ ↦ Complex.exp ((b : ℂ) * x) * f x) :=
    integrable_cexp_mul_of_exponentialDecay f hf b
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = ∫ x : ℝ, ‖Complex.exp ((b : ℂ) * x) * f x‖ := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by
    rw [hK]
    exact integral_nonneg fun x ↦ norm_nonneg _
  have hsup (σ : ℝ) (hσ : σ ≤ b) (y : ℝ) :
      ‖mellin (fromLog f) ((σ : ℂ) + (y : ℂ) * Complex.I)‖ ≤ K := by
    rw [mellin_fromLog_eq_integral_exp, hK]
    refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
      (Eventually.of_forall fun x ↦ norm_nonneg _) hInt.norm (Eventually.of_forall fun x ↦ ?_))
    change ‖Complex.exp (((σ : ℂ) + (y : ℂ) * Complex.I) * (x : ℂ)) * f x‖ ≤
      ‖Complex.exp ((b : ℂ) * (x : ℂ)) * f x‖
    have h1 : (((σ : ℂ) + (y : ℂ) * Complex.I) * (x : ℂ)).re = σ * x := by simp
    have h2 : ((b : ℂ) * (x : ℂ)).re = b * x := by simp
    rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp, h1, h2]
    by_cases hx : f x = 0
    · rw [hx, norm_zero, mul_zero, mul_zero]
    · have hxpos : 0 < x := hSupport (subset_tsupport _ hx)
      exact mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hσ hxpos.le)) (norm_nonneg _)
  -- Together with the inverse-square height bound this gives one integrable majorant.
  obtain ⟨C, hC, hBound⟩ :=
    mellin_heightBound_left_of_exponentialDecay f hf hSupport b 2 one_le_two
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = 2 * K + 2 * C := ⟨_, rfl⟩
  have hD0 : 0 < D := by
    rw [hD]
    linarith
  have hpt (σ : ℝ) (hσ : σ ≤ b) (y : ℝ) :
      ‖mellin (fromLog f) ((σ : ℂ) + (y : ℂ) * Complex.I)‖ ≤ D * (1 + y ^ 2)⁻¹ := by
    have hy2 : (0 : ℝ) < 1 + y ^ 2 := by positivity
    obtain ⟨N, hN⟩ :
        ∃ N : ℝ, N = ‖mellin (fromLog f) ((σ : ℂ) + (y : ℂ) * Complex.I)‖ := ⟨_, rfl⟩
    have hN0 : 0 ≤ N := by
      rw [hN]
      exact norm_nonneg _
    rw [← hN, ← div_eq_mul_inv, le_div_iff₀ hy2, hD]
    by_cases hy : |y| ≤ 1
    · have h1 : y ^ 2 ≤ 1 := by
        rw [← sq_abs]
        exact pow_le_one₀ (abs_nonneg y) hy
      have h2 : N ≤ K := by
        rw [hN]
        exact hsup σ hσ y
      nlinarith [mul_nonneg hN0 (sub_nonneg.mpr h1)]
    · have hy1 : 1 < |y| := not_le.mp hy
      have hy0 : y ≠ 0 := by
        intro h
        rw [h, abs_zero] at hy1
        linarith
      have h1 : 1 ≤ y ^ 2 := by
        rw [← sq_abs]
        exact one_le_pow₀ hy1.le
      have hysq : (0 : ℝ) < y ^ 2 := by positivity
      have h2 : N * y ^ 2 ≤ C := by
        have h := hBound σ hσ y hy0
        rw [sq_abs] at h
        rw [hN]
        exact (le_div_iff₀ hysq).mp h
      nlinarith [mul_nonneg hN0 (sub_nonneg.mpr h1)]
  -- The majorant lies in every `Lᵖ` with `p ≥ 1`, since it is at most `D ^ p / (1 + y ^ 2)`.
  have hGcont : Continuous (fun y : ℝ ↦ D * (1 + y ^ 2)⁻¹) :=
    continuous_const.mul ((continuous_const.add (continuous_pow 2)).inv₀
      fun y ↦ (by positivity : (0 : ℝ) < 1 + y ^ 2).ne')
  have hGmem : MemLp (fun y : ℝ ↦ D * (1 + y ^ 2)⁻¹) (ENNReal.ofReal p) volume := by
    refine (integrable_norm_rpow_iff hGcont.aestronglyMeasurable
      (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top).mp ?_
    rw [ENNReal.toReal_ofReal hp0.le]
    refine (integrable_inv_one_add_sq.const_mul (D ^ p)).mono'
      (hGcont.norm.rpow_const fun y ↦ Or.inr hp0.le).aestronglyMeasurable
      (Eventually.of_forall fun y ↦ ?_)
    have hy2 : (0 : ℝ) < 1 + y ^ 2 := by positivity
    have hinv0 : 0 ≤ (1 + y ^ 2)⁻¹ := inv_nonneg.mpr hy2.le
    have hinv1 : (1 + y ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [sq_nonneg y])
    change ‖‖D * (1 + y ^ 2)⁻¹‖ ^ p‖ ≤ D ^ p * (1 + y ^ 2)⁻¹
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      Real.norm_of_nonneg (mul_nonneg hD0.le hinv0), Real.mul_rpow hD0.le hinv0]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_self_of_le_one hinv0 hinv1 hp)
      (Real.rpow_nonneg hD0.le _)
  refine ⟨(eLpNorm (fun y : ℝ ↦ D * (1 + y ^ 2)⁻¹) (ENNReal.ofReal p) volume).toNNReal,
    fun σ hσ ↦ ?_⟩
  rw [ENNReal.coe_toNNReal hGmem.eLpNorm_ne_top]
  have hline : Continuous (fun y : ℝ ↦ (σ : ℂ) + (y : ℂ) * Complex.I) := by fun_prop
  exact eLpNorm_mono_real (hcont.comp hline).aestronglyMeasurable fun y ↦ hpt σ hσ.le y

local notation "shiftedMellin" =>
  (fun (n : ℕ) (δ : ℝ) (s : ℂ) ↦ mellin (fromLog f) ((n : ℂ) + (δ : ℂ) * s))

variable (n : ℕ) (δ : ℝ) (hδ : δ = 1 ∨ δ = -1)

include hδ

/-- Paper: Corollary B.2.1.10(1), p. 729. The two shifts of the Mellin
variable, with and without reflection, give entire functions. -/
theorem differentiable_shiftedMellin_of_exponentialDecay :
    Differentiable ℂ (shiftedMellin n δ) := by
  have h : Differentiable ℂ (fun s : ℂ ↦ (n : ℂ) + (δ : ℂ) * s) := by fun_prop
  exact (differentiable_mellin_of_exponentialDecay f hf).comp h

/-- Paper: Corollary B.2.1.10(1), p. 729. Both shifted transforms are
bounded on each vertical strip of bounded width. -/
theorem bddAbove_norm_shiftedMellin_of_exponentialDecay (a b : ℝ) (hab : a < b) :
    BddAbove ((fun s : ℂ ↦ ‖shiftedMellin n δ s‖) '' closedStrip a b) := by
  have hcont : Continuous (mellin (fromLog f)) :=
    (differentiable_mellin_of_exponentialDecay f hf).continuous
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = max |a| |b| := ⟨_, rfl⟩
  have hM0 : 0 < M := by
    rw [hM, lt_max_iff, abs_pos, abs_pos]
    by_contra h
    rw [not_or, not_not, not_not] at h
    rw [h.1, h.2] at hab
    exact lt_irrefl _ hab
  -- Away from the real axis the height bound applies; near it the strip is compact.
  obtain ⟨C, hC, hBound⟩ := mellin_heightBound_of_exponentialDecay f hf
    ((n : ℝ) - M) ((n : ℝ) + M) (by linarith) 1 le_rfl
  obtain ⟨D, hD⟩ := (isCompact_Icc.reProdIm isCompact_Icc).exists_bound_of_continuousOn
    (s := Complex.reProdIm (Icc ((n : ℝ) - M) ((n : ℝ) + M)) (Icc (-1 : ℝ) 1))
    hcont.continuousOn
  refine ⟨max C D, ?_⟩
  rintro _ ⟨s, hs, rfl⟩
  change ‖mellin (fromLog f) ((n : ℂ) + (δ : ℂ) * s)‖ ≤ max C D
  obtain ⟨w, hw⟩ : ∃ w : ℂ, w = (n : ℂ) + (δ : ℂ) * s := ⟨_, rfl⟩
  rw [← hw]
  have hsre : |s.re| ≤ M := by
    rw [hM]
    exact abs_le_max_abs_abs hs.1 hs.2
  have hδs : |δ * s.re| ≤ M := by
    rcases hδ with rfl | rfl <;> simpa using hsre
  have hwre : w.re = (n : ℝ) + δ * s.re := by
    rw [hw]
    simp
  have hre : w.re ∈ Icc ((n : ℝ) - M) ((n : ℝ) + M) := by
    rw [hwre]
    have h := abs_le.mp hδs
    constructor <;> linarith
  by_cases him : |w.im| ≤ 1
  · exact (hD w (Complex.mem_reProdIm.mpr ⟨hre, abs_le.mp him⟩)).trans (le_max_right _ _)
  · have him' : 1 < |w.im| := not_le.mp him
    have hne : w.im ≠ 0 := by
      intro h
      rw [h, abs_zero] at him'
      linarith
    have h : ‖mellin (fromLog f) w‖ ≤ C / |w.im| ^ 1 := by
      simpa only [Complex.re_add_im] using hBound w.re hre w.im hne
    rw [pow_one] at h
    exact (h.trans (div_le_self hC.le him'.le)).trans (le_max_left _ _)

/-- Paper: Corollary B.2.1.10(1), p. 729. Both affine shifts satisfy
the vertical Lᵖ estimate with the original profile and the height-decay
constant on the translated or reflected interval of real parts. -/
theorem shiftedMellin_verticalLp_of_exponentialDecay
    (a b : ℝ) (hab : a < b) (N : ℕ) (hN : 1 < N)
    (C : ℝ) (hC : heightBound (mellin (fromLog f)) (uIcc (n + δ * a) (n + δ * b)) N C)
    (p : ℝ) (hp : 1 ≤ p) (σ : ℝ) (hσ : σ ∈ Icc a b) :
    eLpNorm (verticalTrace (shiftedMellin n δ) σ) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal
        (((∫ x : ℝ, Real.exp ((max |n + δ * a| |n + δ * b| + (N : ℝ)) * |x|) * ‖f x‖) ^ p +
          C ^ p * lpTail p N) ^ (1 / p)) := by
  have htrace : verticalTrace (shiftedMellin n δ) σ =
      verticalTrace (mellin (fromLog f)) (n + δ * σ) ∘ (fun y : ℝ ↦ δ * y) := by
    funext y
    change mellin (fromLog f) ((n : ℂ) + (δ : ℂ) * verticalPoint σ y) =
      mellin (fromLog f) (verticalPoint (n + δ * σ) (δ * y))
    congr 1
    push_cast
    ring
  have hline : Continuous (fun y : ℝ ↦ verticalPoint (n + δ * σ) y) := by fun_prop
  have hmeas : AEStronglyMeasurable (verticalTrace (mellin (fromLog f)) (n + δ * σ))
      volume :=
    ((differentiable_mellin_of_exponentialDecay f hf).continuous.comp hline).aestronglyMeasurable
  have hpres : MeasurePreserving (fun y : ℝ ↦ δ * y) volume volume := by
    rcases hδ with rfl | rfl
    · simp only [one_mul]
      exact MeasurePreserving.id (volume : Measure ℝ)
    · simpa only [neg_one_mul] using (Measure.measurePreserving_neg (volume : Measure ℝ))
  rw [htrace, eLpNorm_comp_measurePreserving hmeas hpres]
  rcases hδ with rfl | rfl
  · simp only [one_mul] at hC ⊢
    have hab' : (n : ℝ) + a < n + b := add_lt_add_of_le_of_lt le_rfl hab
    rw [uIcc_of_lt hab'] at hC
    exact mellin_verticalLp_of_exponentialDecay f hf _ _ hab' p hp N hN C hC _
      ⟨add_le_add le_rfl hσ.1, add_le_add le_rfl hσ.2⟩
  · simp only [neg_one_mul] at hC ⊢
    have hab' : (n : ℝ) + -b < n + -a := add_lt_add_of_le_of_lt le_rfl (neg_lt_neg hab)
    rw [uIcc_of_gt hab'] at hC
    rw [max_comm |(n : ℝ) + -a| |(n : ℝ) + -b|]
    exact mellin_verticalLp_of_exponentialDecay f hf _ _ hab' p hp N hN C hC _
      ⟨add_le_add le_rfl (neg_le_neg hσ.2), add_le_add le_rfl (neg_le_neg hσ.1)⟩

/-- Paper: Corollary B.2.1.10(2), p. 729. Multiplying either shifted Mellin
transform by a meromorphic function of polynomial growth gives rapid vertical decay. -/
theorem mul_shiftedMellin_eventualHeightBound (hn : 1 ≤ n)
    (a b : ℝ) (hab : a < b) (F : ℂ → ℂ)
    (hF : MeromorphicOn F (openStrip a b))
    (hPoles : {s : ℂ | s ∈ openStrip a b ∧ meromorphicOrderAt F s < 0}.Finite)
    (A B : ℝ) (hA : 0 < A) (hB : 0 < B)
    (hGrowth : ∀ᶠ y : ℝ in atAbsInfty, ∀ σ ∈ Ioo a b, ‖F (verticalPoint σ y)‖ ≤ A * |y| ^ B)
    (N : ℕ) :
    eventualHeightBound (fun s ↦ F s * shiftedMellin n δ s) (Ioo a b) N := by
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = max |a| |b| := ⟨_, rfl⟩
  have hM0 : 0 < M := by
    rw [hM, lt_max_iff, abs_pos, abs_pos]
    by_contra h
    rw [not_or, not_not, not_not] at h
    rw [h.1, h.2] at hab
    exact lt_irrefl _ hab
  -- A height bound of order `N + K` for the Mellin transform absorbs the growth `|y| ^ B`.
  obtain ⟨K, hK⟩ : ∃ K : ℕ, B ≤ K := exists_nat_ge B
  obtain ⟨C, hC, hBound⟩ := mellin_heightBound_of_exponentialDecay f hf
    ((n : ℝ) - M) ((n : ℝ) + M) (by linarith) (N + K) (by
      have hKpos : 0 < K := by exact_mod_cast hB.trans_le hK
      omega)
  have hy1 : ∀ᶠ y : ℝ in atAbsInfty, 1 ≤ |y| := tendsto_comap.eventually (eventually_ge_atTop 1)
  refine ⟨A * C, mul_pos hA hC, ?_⟩
  filter_upwards [hGrowth, hy1] with y hFy hy σ hσ
  have hypos : 0 < |y| := zero_lt_one.trans_le hy
  have hy0 : y ≠ 0 := abs_pos.mp hypos
  have hδy : δ * y ≠ 0 := mul_ne_zero (by rcases hδ with rfl | rfl <;> norm_num) hy0
  have habs : |δ * y| = |y| := by rcases hδ with rfl | rfl <;> simp
  have hσM : |δ * σ| ≤ M := by
    have h : |σ| ≤ M := by
      rw [hM]
      exact abs_le_max_abs_abs hσ.1.le hσ.2.le
    rcases hδ with rfl | rfl <;> simpa using h
  have hmem : (n : ℝ) + δ * σ ∈ Icc ((n : ℝ) - M) ((n : ℝ) + M) := by
    have h := abs_le.mp hσM
    constructor <;> linarith
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = ‖F ((σ : ℂ) + (y : ℂ) * Complex.I)‖ := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = ‖mellin (fromLog f)
      ((n : ℂ) + (δ : ℂ) * ((σ : ℂ) + (y : ℂ) * Complex.I))‖ := ⟨_, rfl⟩
  have hw0 : 0 ≤ w := by
    rw [hw]
    exact norm_nonneg _
  have hpowN : 0 < |y| ^ N := pow_pos hypos _
  have hrpow : |y| ^ B ≤ |y| ^ K := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hy hK
  have hu' : u ≤ A * |y| ^ K := by
    rw [hu]
    exact (hFy σ hσ).trans (mul_le_mul_of_nonneg_left hrpow hA.le)
  have hw' : w * (|y| ^ N * |y| ^ K) ≤ C := by
    have hpt : (n : ℂ) + (δ : ℂ) * ((σ : ℂ) + (y : ℂ) * Complex.I) =
        (((n : ℝ) + δ * σ : ℝ) : ℂ) + ((δ * y : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    have h : w ≤ C / |y| ^ (N + K) := by
      rw [hw, hpt, ← habs]
      exact hBound ((n : ℝ) + δ * σ) hmem (δ * y) hδy
    rw [← pow_add]
    exact (le_div_iff₀ (pow_pos hypos _)).mp h
  change ‖F ((σ : ℂ) + (y : ℂ) * Complex.I) * mellin (fromLog f)
    ((n : ℂ) + (δ : ℂ) * ((σ : ℂ) + (y : ℂ) * Complex.I))‖ ≤ A * C / |y| ^ N
  rw [norm_mul, ← hu, ← hw, le_div_iff₀ hpowN]
  calc u * w * |y| ^ N ≤ A * |y| ^ K * w * |y| ^ N :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hu' hw0) hpowN.le
    _ = A * (w * (|y| ^ N * |y| ^ K)) := by ring
    _ ≤ A * C := mul_le_mul_of_nonneg_left hw' hA.le

end ExponentialMellin

/-- Paper: Definition B.2.2.1, p. 730. A holomorphic function on an open
strip has uniform rapid decay in height on every closed interior strip. -/
def UniformlySchwartzOnStrip (Φ : ℂ → ℂ) (a b : ℝ) : Prop :=
  a < b ∧ DifferentiableOn ℂ Φ (openStrip a b) ∧
    ∀ ε > (0 : ℝ), a + ε < b - ε → ∀ N : ℕ, 1 ≤ N →
      eventualHeightBound Φ (Icc (a + ε) (b - ε)) N

/-- Paper: Definition B.2.2.1, p. 730. An entire function is Schwartz on
vertical strips if it has uniform rapid decay on every bounded open strip. -/
def SchwartzOnVerticalStrips (Φ : ℂ → ℂ) : Prop :=
  Differentiable ℂ Φ ∧ ∀ a b : ℝ, a < b → UniformlySchwartzOnStrip Φ a b

/-- Paper: Definition B.2.2.1, p. 730. A holomorphic function on a left
half-plane has uniform rapid decay in height on every smaller closed left half-plane. -/
def SchwartzOnLeftHalfPlane (Φ : ℂ → ℂ) (b : ℝ) : Prop :=
  DifferentiableOn ℂ Φ (Complex.re ⁻¹' Iio b) ∧
    ∀ ε > (0 : ℝ), ∀ N : ℕ, 1 ≤ N → eventualHeightBound Φ (Iic (b - ε)) N

/-- Restrict complex derivatives to the vertical line by the chain rule. -/
private theorem verticalTrace_deriv_bound_chain {Φ : ℂ → ℂ} {a b σ : ℝ}
    (hΦ : DifferentiableOn ℂ Φ (openStrip a b)) (hσ : σ ∈ Ioo a b) (j : ℕ) (y : ℝ) :
    iteratedDeriv j (verticalTrace Φ σ) y =
      Complex.I ^ j * iteratedDeriv j Φ (verticalPoint σ y) := by
  have hOpen : IsOpen (openStrip a b) := isOpen_Ioo.preimage Complex.continuous_re
  have hline (t : ℝ) : verticalPoint σ t ∈ openStrip a b := by
    change (verticalPoint σ t).re ∈ Ioo a b
    simpa using hσ
  have hiter (k : ℕ) : DifferentiableOn ℂ (iteratedDeriv k Φ) (openStrip a b) := by
    induction k with
    | zero => simpa only [iteratedDeriv_zero] using hΦ
    | succ k ih => rw [iteratedDeriv_succ]; exact ih.deriv hOpen
  induction j generalizing y with
  | zero => simp only [iteratedDeriv_zero, pow_zero, one_mul]
  | succ j ih =>
    rw [iteratedDeriv_succ, funext ih, iteratedDeriv_succ]
    have hinner : HasDerivAt (fun z : ℂ ↦ (σ : ℂ) + z * Complex.I) Complex.I (y : ℂ) := by
      simpa only [one_mul] using
        (((hasDerivAt_id' (y : ℂ)).mul_const Complex.I).const_add (σ : ℂ))
    have houter := ((hiter j _ (hline y)).differentiableAt (hOpen.mem_nhds (hline y))).hasDerivAt
    have h := (((houter.comp (y : ℂ) hinner).comp_ofReal).const_mul (Complex.I ^ j)).deriv
    calc
      _ = Complex.I ^ j * (deriv (iteratedDeriv j Φ) (verticalPoint σ y) * Complex.I) := h
      _ = _ := by rw [pow_succ]; ac_rfl

/-- Turn the eventual height estimate into a weighted bound on the whole closed substrip. -/
private theorem verticalTrace_deriv_bound_weight {Φ : ℂ → ℂ} {a b : ℝ}
    (hΦ : UniformlySchwartzOnStrip Φ a b) {ε : ℝ} (hε : 0 < ε) (hwidth : a + ε < b - ε)
    (N : ℕ) :
    ∃ M : ℝ, ∀ w : ℂ, w.re ∈ Icc (a + ε) (b - ε) →
      (1 + |w.im|) ^ N * ‖Φ w‖ ≤ M := by
  obtain ⟨C, hC, hTail⟩ := hΦ.2.2 ε hε hwidth (N + 1) (Nat.succ_pos _)
  obtain ⟨R, hR⟩ := eventually_atTop.mp (eventually_comap.mp hTail)
  let T := max R 1
  let W (w : ℂ) := (1 + |w.im|) ^ N * ‖Φ w‖
  have hW : ContinuousOn W (Complex.reProdIm (Icc (a + ε) (b - ε)) (Icc (-T) T)) := by
    apply (by fun_prop : Continuous (fun w : ℂ ↦ (1 + |w.im|) ^ N)).continuousOn.mul
    apply hΦ.2.1.continuousOn.norm.mono
    intro w hw
    have hre := (Complex.mem_reProdIm.mp hw).1
    exact ⟨by linarith [hre.1], by linarith [hre.2]⟩
  obtain ⟨B, hB⟩ := (isCompact_Icc.reProdIm isCompact_Icc).bddAbove_image hW
  refine ⟨max B (2 ^ N * C), ?_⟩
  intro w hw
  by_cases ht : T ≤ |w.im|
  · have h1 : 1 ≤ |w.im| := (le_max_right R 1).trans ht
    have hpos : 0 < |w.im| := zero_lt_one.trans_le h1
    have h := hR |w.im| ((le_max_left R 1).trans ht) w.im rfl w.re hw
    have hdecay : ‖Φ w‖ ≤ C / |w.im| ^ (N + 1) := by
      simpa only [Complex.re_add_im] using h
    calc
      (1 + |w.im|) ^ N * ‖Φ w‖ ≤ (2 * |w.im|) ^ N * (C / |w.im| ^ (N + 1)) :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) _) hdecay
          (norm_nonneg _) (by positivity)
      _ = 2 ^ N * (C / |w.im|) := by
        rw [mul_pow, pow_succ]
        field_simp
      _ ≤ 2 ^ N * C := mul_le_mul_of_nonneg_left (div_le_self hC.le h1) (by positivity)
      _ ≤ _ := le_max_right _ _
  · exact (hB (mem_image_of_mem W (Complex.mem_reProdIm.mpr
      ⟨hw, abs_le.mp (le_of_not_ge ht)⟩))).trans (le_max_left _ _)

/-- Paper: Definition B.2.2.1, p. 730. On each compact interior interval,
every height derivative of the vertical traces is bounded with every
polynomial weight, uniformly in both height and abscissa. -/
theorem UniformlySchwartzOnStrip.verticalTrace_deriv_bound {Φ : ℂ → ℂ} {a b : ℝ}
    (hΦ : UniformlySchwartzOnStrip Φ a b) {c d : ℝ} (hc : a < c) (hcd : c ≤ d)
    (hd : d < b) (N j : ℕ) :
    ∃ C : ℝ, ∀ σ ∈ Icc c d, ∀ y : ℝ,
      (1 + |y|) ^ N * ‖iteratedDeriv j (verticalTrace Φ σ) y‖ ≤ C := by
  let r := min (c - a) (b - d) / 3
  have hr : 0 < r := div_pos (lt_min (sub_pos.mpr hc) (sub_pos.mpr hd)) (by norm_num)
  have hl : a + r < c - r := by dsimp [r]; linarith [min_le_left (c - a) (b - d)]
  have hu : d + r < b - r := by dsimp [r]; linarith [min_le_right (c - a) (b - d)]
  obtain ⟨M, hbound⟩ := verticalTrace_deriv_bound_weight hΦ hr (by linarith) N
  refine ⟨j.factorial * ((1 + r) ^ N * M) / r ^ j, ?_⟩
  intro σ hσ y
  have hs : σ ∈ Ioo a b := ⟨hc.trans_le hσ.1, hσ.2.trans_lt hd⟩
  rw [verticalTrace_deriv_bound_chain hΦ.2.1 hs, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul]
  let z := verticalPoint σ y
  have hzre : z.re = σ := by simp [z]
  have hzim : z.im = y := by simp [z]
  have hball {w : ℂ} (hw : w ∈ Metric.closedBall z r) : w.re ∈ Icc (a + r) (b - r) := by
    have hdist := (Complex.abs_re_le_norm (w - z)).trans (mem_closedBall_iff_norm.mp hw)
    rw [Complex.sub_re, hzre, abs_le] at hdist
    exact ⟨by linarith [hσ.1, hdist.1], by linarith [hσ.2, hdist.2]⟩
  have hdiff := hΦ.2.1.diffContOnCl_ball (c := z) (R := r) fun w hw ↦
    show w.re ∈ Ioo a b from
      ⟨by linarith [(hball hw).1], by linarith [(hball hw).2]⟩
  have hcircle (w : ℂ) (hw : w ∈ Metric.sphere z r) :
      ‖Φ w‖ ≤ ((1 + r) ^ N * M) / (1 + |y|) ^ N := by
    have hdist := (Complex.abs_im_le_norm (w - z)).trans_eq (mem_sphere_iff_norm.mp hw)
    rw [Complex.sub_im, hzim, abs_sub_comm] at hdist
    have htriangle : |y| ≤ |y - w.im| + |w.im| := by
      simpa only [sub_zero] using abs_sub_le y w.im 0
    have hheight : 1 + |y| ≤ (1 + r) * (1 + |w.im|) := by
      nlinarith only [hdist, htriangle, mul_nonneg hr.le (abs_nonneg w.im)]
    apply (le_div_iff₀ (by positivity)).mpr
    calc
      ‖Φ w‖ * (1 + |y|) ^ N ≤ ‖Φ w‖ * ((1 + r) * (1 + |w.im|)) ^ N :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hheight _) (norm_nonneg _)
      _ = (1 + r) ^ N * ((1 + |w.im|) ^ N * ‖Φ w‖) := by rw [mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (hbound w (hball (Metric.sphere_subset_closedBall hw))) (by positivity)
  have hest := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j hr hdiff hcircle
  change (1 + |y|) ^ N * ‖iteratedDeriv j Φ z‖ ≤ _
  apply (mul_le_mul_of_nonneg_left hest (by positivity)).trans_eq
  field_simp

/-- Paper: Example B.2.2.2, p. 730. Exponentially decaying functions give
Mellin transforms that are Schwartz on vertical strips. -/
theorem schwartzOnVerticalStrips_mellin_of_exponentialDecay
    (f : 𝓢(ℝ, ℂ)) (hf : ExponentialDecay f) :
    SchwartzOnVerticalStrips (mellin (fromLog f)) := by
  refine ⟨differentiable_mellin_of_exponentialDecay f hf, fun a b hab ↦
    ⟨hab, (differentiable_mellin_of_exponentialDecay f hf).differentiableOn,
      fun ε _ hWidth N hN ↦ ?_⟩⟩
  obtain ⟨C, hC, hBound⟩ :=
    mellin_heightBound_of_exponentialDecay f hf (a + ε) (b - ε) hWidth N hN
  have hy : ∀ᶠ y : ℝ in atAbsInfty, 0 < |y| := tendsto_comap.eventually (eventually_gt_atTop 0)
  refine ⟨C, hC, ?_⟩
  filter_upwards [hy] with y hy σ hσ
  exact hBound σ hσ y (abs_pos.mp hy)

/-- Paper: Example B.2.2.2, p. 730. Exponentially decaying functions give
Mellin transforms that are uniformly Schwartz on each prescribed vertical strip. -/
theorem uniformlySchwartzOnStrip_mellin_of_exponentialDecay
    (f : 𝓢(ℝ, ℂ)) (hf : ExponentialDecay f) (a b : ℝ) (hab : a < b) :
    UniformlySchwartzOnStrip (mellin (fromLog f)) a b :=
  (schwartzOnVerticalStrips_mellin_of_exponentialDecay f hf).2 a b hab

/-- Paper: Definition B.2.2.1, p. 730. An exponentially decaying function
supported in t > 1 gives a Mellin transform that is Schwartz on each left half-plane.
Deviation: Sanity check using Proposition B.2.1.9(4). -/
theorem schwartzOnLeftHalfPlane_mellin_of_exponentialDecay
    (f : 𝓢(ℝ, ℂ)) (hf : ExponentialDecay f)
    (hSupport : tsupport (f : ℝ → ℂ) ⊆ Ioi 0) (b : ℝ) :
    SchwartzOnLeftHalfPlane (mellin (fromLog f)) b := by
  refine ⟨(differentiable_mellin_of_exponentialDecay f hf).differentiableOn,
    fun ε _ N hN ↦ ?_⟩
  obtain ⟨C, hC, hBound⟩ :=
    mellin_heightBound_left_of_exponentialDecay f hf hSupport (b - ε) N hN
  have hy : ∀ᶠ y : ℝ in atAbsInfty, 0 < |y| := tendsto_comap.eventually (eventually_gt_atTop 0)
  refine ⟨C, hC, ?_⟩
  filter_upwards [hy] with y hy σ hσ
  exact hBound σ hσ y (abs_pos.mp hy)

/-- Paper: Example B.2.2.2, p. 730. Forward decay gives uniform rapid
decay on every bounded strip strictly inside the right half-plane. -/
theorem uniformlySchwartzOnStrip_mellin_of_forwardSemiExponentialDecay
    (f : 𝓢(ℝ, ℂ)) (hf : ForwardSemiExponentialDecay f) (a b : ℝ) (ha : 0 < a) (hab : a < b) :
    UniformlySchwartzOnStrip (mellin (fromLog f)) a b := by
  refine ⟨hab, (differentiableOn_mellin_of_forwardSemiExponentialDecay f hf).mono ?_, ?_⟩
  · intro s hs
    exact ha.trans hs.1
  · intro ε hε hWidth N hN
    obtain ⟨C, hC, hBound⟩ :=
      mellin_heightBound_of_forwardSemiExponentialDecay f hf (a + ε) (b - ε)
        (ha.trans (lt_add_of_pos_right a hε)) hWidth N hN
    have hy : ∀ᶠ y : ℝ in atAbsInfty, 0 < |y| := tendsto_comap.eventually (eventually_gt_atTop 0)
    refine ⟨C, hC, ?_⟩
    filter_upwards [hy] with y hy σ hσ
    exact hBound σ hσ y (abs_pos.mp hy)

/-- Paper: Example B.2.2.2, p. 730. On the left half-plane the Mellin transform
of a backward-decaying input is the transform of its reflection at −s. -/
theorem hasMellin_of_backwardSemiExponentialDecay
    (f : 𝓢(ℝ, ℂ)) (hf : BackwardSemiExponentialDecay f) (s : ℂ) (hs : s.re < 0) :
    HasMellin (fromLog f) s (mellin (fromLog (fun x ↦ f (-x))) (-s)) := by
  obtain ⟨R, hR, _⟩ := exists_schwartzLogReflection
  have hforward : ForwardSemiExponentialDecay (R f) :=
    (backwardSemiExponentialDecay_iff_forward_reflected (R f) f
      (fun x ↦ by rw [hR, neg_neg])).mp hf
  have hconv := mellinConvergent_of_forwardSemiExponentialDecay (R f) hforward (-s)
    (by simpa only [Complex.neg_re, neg_pos] using hs)
  have hinv : (fun t : ℝ ↦ fromLog (R f) t⁻¹) = fromLog f := by
    funext t
    simp only [Real.log_inv, hR, neg_neg]
  refine ⟨?_, ?_⟩
  · rw [← hinv]
    have hchange := MellinConvergent.comp_rpow (f := fromLog (R f)) (s := s)
      (a := -1) (neg_ne_zero.mpr one_ne_zero)
    simp only [Real.rpow_neg_one, Complex.ofReal_neg, Complex.ofReal_one, div_neg, div_one] at hchange
    exact hchange.mpr hconv
  · rw [← hinv, mellin_comp_inv (fromLog (R f)) s]
    simp only [hR]

/-- Paper: Example B.2.2.2, p. 730. Backward decay gives holomorphy and
uniform rapid decay on bounded strips strictly inside the left half-plane. -/
theorem uniformlySchwartzOnStrip_mellin_of_backwardSemiExponentialDecay
    (f : 𝓢(ℝ, ℂ)) (hf : BackwardSemiExponentialDecay f) (a b : ℝ) (hab : a < b) (hb : b < 0) :
    UniformlySchwartzOnStrip (mellin (fromLog f)) a b := by
  obtain ⟨R, hR, _⟩ := exists_schwartzLogReflection
  have hfR : ForwardSemiExponentialDecay (R f) :=
    (backwardSemiExponentialDecay_iff_forward_reflected (R f) f
      (fun x ↦ by rw [hR, neg_neg])).mp hf
  have hReflect (s : ℂ) : mellin (fromLog f) s = mellin (fromLog (R f)) (-s) := by
    simpa only [Real.log_inv, neg_neg, hR] using (mellin_comp_inv (fromLog f) (-s)).symm
  refine ⟨hab, ?_, fun ε hε hWidth N hN ↦ ?_⟩
  · have hMaps : MapsTo (fun s : ℂ ↦ -s) (openStrip a b) (Complex.re ⁻¹' Ioi 0) := by
      intro s hs
      change a < s.re ∧ s.re < b at hs
      change 0 < (-s).re
      rw [Complex.neg_re]
      exact neg_pos.mpr (hs.2.trans hb)
    exact ((differentiableOn_mellin_of_forwardSemiExponentialDecay (R f) hfR).comp
      differentiable_neg.differentiableOn hMaps).congr (fun s _ ↦ hReflect s)
  · obtain ⟨C, hC, hBound⟩ := mellin_heightBound_of_forwardSemiExponentialDecay
      (R f) hfR (-(b - ε)) (-(a + ε)) (neg_pos.mpr ((sub_lt_self b hε).trans hb))
      (neg_lt_neg hWidth) N hN
    have hy : ∀ᶠ y : ℝ in atAbsInfty, 0 < |y| :=
      tendsto_comap.eventually (eventually_gt_atTop 0)
    refine ⟨C, hC, ?_⟩
    filter_upwards [hy] with y hy σ hσ
    have hv : -(verticalPoint σ y) = verticalPoint (-σ) (-y) := by
      simp only [Complex.ofReal_neg, neg_add, neg_mul]
    rw [hReflect, hv]
    simpa only [abs_neg] using
      hBound (-σ) ⟨neg_le_neg hσ.2, neg_le_neg hσ.1⟩ (-y) (neg_ne_zero.mpr (abs_pos.mp hy))

/-- The Mellin integral of a logarithmic profile after the substitution `t = exp x`. -/
private theorem mellin_logProfile_eq (g : ℝ → ℂ) (s : ℂ) :
    mellin (fromLog g) s = ∫ x : ℝ, Complex.exp (s * x) * g x := by
  rw [mellin, ← integral_comp_exp]
  apply integral_congr_ae
  filter_upwards with x
  simp only [Real.log_exp, Complex.real_smul, smul_eq_mul]
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (Real.exp_pos x).ne'),
    ← Complex.ofReal_log (Real.exp_pos x).le, Real.log_exp]
  simp only [Complex.ofReal_exp, ← mul_assoc, ← Complex.exp_add]
  congr 2
  ring

/-- Multiplication by the boundary polynomial preserves the Schwartz class. -/
private theorem weightedBoundaryBound (c : ℝ) (n : ℕ) (g : 𝓢(ℝ, ℂ)) :
    ∃ M : ℝ, ∀ y : ℝ, ‖((c : ℂ) + y * Complex.I) ^ n * g y‖ ≤ M := by
  let W (y : ℝ) := ((c : ℂ) + y * Complex.I) ^ n
  have hW : W.HasTemperateGrowth := by
    dsimp [W]
    fun_prop
  let h := SchwartzMap.smulLeftCLM ℂ W g
  refine ⟨SchwartzMap.seminorm ℂ 0 0 h, fun y ↦ ?_⟩
  simpa only [h, SchwartzMap.smulLeftCLM_apply_apply hW, smul_eq_mul, W] using h.norm_le_seminorm ℂ y

section UniformRiemannLebesgue

variable (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f) (a b : ℝ) (hab : a < b)
  (ha : ∃ g : 𝓢(ℝ, ℂ), ∀ x : ℝ, g x = logWeight a x * f x)
  (hb : ∃ g : 𝓢(ℝ, ℂ), ∀ x : ℝ, g x = logWeight b x * f x)

include hf hab ha hb

/-- Paper: Proposition B.2.2.3(1), p. 731. The two endpoint weights give one
integrable majorant for every Mellin integrand in the closed strip. -/
private theorem mellin_logProfile_dominated :
    ∃ B : ℝ → ℝ, Integrable B ∧ ∀ s ∈ closedStrip a b, ∀ x : ℝ,
      ‖Complex.exp (s * x) * f x‖ ≤ B x := by
  obtain ⟨g, hg⟩ := ha
  obtain ⟨h, hh⟩ := hb
  refine ⟨fun x ↦ ‖g x‖ + ‖h x‖, (g.integrable (μ := volume)).norm.add
    (h.integrable (μ := volume)).norm, ?_⟩
  intro s hs x
  have hnorm (r : ℝ) : ‖(Real.exp (r * x) : ℂ) * f x‖ = Real.exp (r * x) * ‖f x‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  change ‖Complex.exp (s * x) * f x‖ ≤ _
  simp only [norm_mul, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero]
  rcases le_total x 0 with hx | hx
  · apply le_add_of_le_of_nonneg _ (norm_nonneg _)
    rw [hg, hnorm]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right hs.1 hx))
      (norm_nonneg _)
  · apply le_add_of_nonneg_of_le (norm_nonneg _) _
    rw [hh, hnorm]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hs.2 hx))
      (norm_nonneg _)

/-- Paper: Proposition B.2.2.3(1), p. 731. The Mellin integral converges
absolutely throughout the closed strip of Schwartz weights. -/
theorem mellinConvergent_on_strip_of_weighted_schwartz (s : ℂ) (hs : s ∈ closedStrip a b) :
    MellinConvergent (fromLog f) s := by
  obtain ⟨B, hB, hbound⟩ := mellin_logProfile_dominated f hf a b hab ha hb
  have hsre : (s.re : ℂ) ∈ closedStrip a b := by
    simpa only [mem_preimage, Complex.ofReal_re] using hs
  apply mellinConvergent_of_integrable_logWeight f s
  refine hB.mono' ?_ (Eventually.of_forall fun x ↦ ?_)
  · exact ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).mul hf.continuous).aestronglyMeasurable
  · simpa only [Complex.ofReal_exp, Complex.ofReal_mul] using hbound (s.re : ℂ) hsre x

/-- Paper: Proposition B.2.2.3(1), p. 731. The Mellin transform is continuous
on the closed strip of Schwartz weights. -/
theorem continuousOn_mellin_of_weighted_schwartz :
    ContinuousOn (mellin (fromLog f)) (closedStrip a b) := by
  obtain ⟨B, hB, hbound⟩ := mellin_logProfile_dominated f hf a b hab ha hb
  change ContinuousOn (fun s ↦ mellin (fromLog f) s) (closedStrip a b)
  simp_rw [mellin_logProfile_eq]
  apply continuousOn_of_dominated (bound := B)
  · intro s _
    exact ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
      hf.continuous).aestronglyMeasurable
  · exact fun s hs ↦ Eventually.of_forall (hbound s hs)
  · exact hB
  · filter_upwards with x
    exact ((Complex.continuous_exp.comp (continuous_id.mul_const (x : ℂ))).mul_const
      (f x)).continuousOn

/-- Paper: Proposition B.2.2.3(1), p. 731. The Mellin transform restricts
to a Schwartz function on each vertical line of the closed strip. -/
theorem exists_schwartz_verticalTrace_mellin_of_weighted_schwartz (σ : ℝ) (hσ : σ ∈ Icc a b) :
    ∃ g : 𝓢(ℝ, ℂ), (g : ℝ → ℂ) = verticalTrace (mellin (fromLog f)) σ := by
  have endpoint (c : ℝ) (hc : ∃ g : 𝓢(ℝ, ℂ), ∀ x, g x = logWeight c x * f x) (j : ℕ) :
      ∃ g : 𝓢(ℝ, ℂ), ∀ x, g x = Real.exp (c * x) • iteratedDeriv j f x := by
    induction j with
    | zero =>
      obtain ⟨g, hg⟩ := hc
      exact ⟨g, fun x ↦ by simpa only [iteratedDeriv_zero, Complex.real_smul] using hg x⟩
    | succ j ih =>
      obtain ⟨g, hg⟩ := ih
      have hfun : (g : ℝ → ℂ) = fun x ↦ Real.exp (c * x) • iteratedDeriv j f x := funext hg
      refine ⟨SchwartzMap.derivCLM ℂ ℂ g - c • g, fun x ↦ ?_⟩
      have he : HasDerivAt (fun x : ℝ ↦ Real.exp (c * x)) (Real.exp (c * x) * c) x := by
        simpa only [id_eq, mul_one] using ((hasDerivAt_id x).const_mul c).exp
      have hd := (hf.differentiable_iteratedDeriv j
        (ENat.natCast_lt_of_coe_top_le_withTop le_rfl j) x).hasDerivAt
      have hprod : HasDerivAt (fun x ↦ Real.exp (c * x) • iteratedDeriv j f x)
          (Real.exp (c * x) • deriv (iteratedDeriv j f) x +
            (Real.exp (c * x) * c) • iteratedDeriv j f x) x := he.smul hd
      change SchwartzMap.derivCLM ℂ ℂ g x - c • g x = _
      rw [SchwartzMap.derivCLM_apply, hfun, hprod.deriv, iteratedDeriv_succ]
      simp only [smul_smul, mul_comm c (Real.exp (c * x)), add_sub_cancel_right]
  have bound (k j : ℕ) : ∃ C : ℝ, ∀ x : ℝ,
      |x| ^ k * Real.exp (σ * x) * ‖iteratedDeriv j f x‖ ≤ C := by
    obtain ⟨ga, hga⟩ := endpoint a ha j
    obtain ⟨gb, hgb⟩ := endpoint b hb j
    have le_seminorm (c : ℝ) (g : 𝓢(ℝ, ℂ))
        (hg : ∀ x, g x = Real.exp (c * x) • iteratedDeriv j f x) (x : ℝ) (hx : σ * x ≤ c * x) :
        |x| ^ k * Real.exp (σ * x) * ‖iteratedDeriv j f x‖ ≤ SchwartzMap.seminorm ℂ k 0 g := by
      calc
        _ ≤ |x| ^ k * Real.exp (c * x) * ‖iteratedDeriv j f x‖ := by gcongr
        _ = |x| ^ k * ‖g x‖ := by
          rw [hg, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_assoc]
        _ ≤ _ := by simpa only [Real.norm_eq_abs] using g.norm_pow_mul_le_seminorm ℂ k x
    refine ⟨max (SchwartzMap.seminorm ℂ k 0 ga) (SchwartzMap.seminorm ℂ k 0 gb), fun x ↦ ?_⟩
    rcases le_total x 0 with hx | hx
    · exact (le_seminorm a ga hga x (mul_le_mul_of_nonpos_right hσ.1 hx)).trans (le_max_left _ _)
    · exact (le_seminorm b gb hgb x (mul_le_mul_of_nonneg_right hσ.2 hx)).trans (le_max_right _ _)
  let F : ℝ → ℂ := (fun x ↦ Real.exp (σ * x)) • f
  have hF : ContDiff ℝ ∞ F := ContDiff.smul (by fun_prop) hf
  have decay (k n : ℕ) : ∃ C : ℝ, ∀ x : ℝ, ‖x‖ ^ k * ‖iteratedFDeriv ℝ n F x‖ ≤ C := by
    choose C hC using bound k
    refine ⟨∑ i ∈ Finset.range (n + 1), ((n.choose i : ℝ) * |σ| ^ i) * C (n - i), fun x ↦ ?_⟩
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
    apply (norm_iteratedDeriv_exp_smul_le σ x k n f (hf.of_le (by simp))).trans
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hC (n - i) x) (by positivity)
  let g : 𝓢(ℝ, ℂ) := ⟨F, hF, decay⟩
  have hg (x : ℝ) : g x = (Real.exp (σ * x) : ℂ) * f x := Complex.real_smul
  have hπ : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  let scale := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (2 * Real.pi)⁻¹ (inv_ne_zero hπ))
  refine ⟨SchwartzMap.compCLMOfContinuousLinearEquiv ℂ scale (𝓕⁻ g), ?_⟩
  funext y
  change 𝓕⁻ g (scale y) = mellin (fromLog f) (verticalPoint σ y)
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq', mellin_logProfile_eq]
  apply integral_congr_ae
  filter_upwards with x
  have hscale : 2 * Real.pi * scale y = y := by
    change 2 * Real.pi * (y * (2 * Real.pi)⁻¹) = y
    rw [mul_left_comm, mul_inv_cancel₀ hπ, mul_one]
  have hphase : 2 * Real.pi * (x * scale y) = y * x := by
    rw [mul_comm x (scale y), ← mul_assoc, hscale]
  have hexp : (↑(y * x) : ℂ) * Complex.I + ↑(σ * x) = verticalPoint σ y * (x : ℂ) := by
    push_cast
    ring
  rw [Real.inner_apply, hphase, smul_eq_mul, hg, Complex.ofReal_exp, ← mul_assoc,
    ← Complex.exp_add, hexp]

/-- Paper: Proposition B.2.2.3(1), p. 731. The Mellin transform is holomorphic
in the interior of the strip of Schwartz weights. -/
theorem differentiableOn_mellin_of_weighted_schwartz :
    DifferentiableOn ℂ (mellin (fromLog f)) (openStrip a b) := by
  have hloc : LocallyIntegrableOn (fun t ↦ f (Real.log t)) (Ioi 0) volume :=
    (hf.continuous.comp_continuousOn (Real.continuousOn_log.mono
      (fun x hx ↦ ne_of_gt hx))).locallyIntegrableOn measurableSet_Ioi
  have bound {c : ℝ} (hc : ∃ g : 𝓢(ℝ, ℂ), ∀ x : ℝ, g x = logWeight c x * f x)
      {l : Filter ℝ} (hl : ∀ᶠ t in l, 0 < t) :
      (fun t ↦ f (Real.log t)) =O[l] (fun t : ℝ ↦ t ^ (-c)) := by
    obtain ⟨g, hg⟩ := hc
    apply Asymptotics.IsBigO.of_bound (SchwartzMap.seminorm ℂ 0 0 g)
    filter_upwards [hl] with t ht
    rw [Real.norm_of_nonneg (Real.rpow_nonneg ht.le _), Real.rpow_neg ht.le, ← div_eq_mul_inv,
      le_div_iff₀ (Real.rpow_pos_of_pos ht _), Real.rpow_def_of_pos ht, mul_comm (Real.log t)]
    simpa only [hg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]
      using g.norm_le_seminorm ℂ (Real.log t)
  intro s hs
  apply DifferentiableAt.differentiableWithinAt
  exact mellin_differentiableAt_of_isBigO_rpow hloc
    (bound hb (eventually_gt_atTop 0)) hs.2
    (bound ha self_mem_nhdsWithin) hs.1

/-- Paper: Proposition B.2.2.3(2), p. 731. The rapid decay bound holds
uniformly across the full closed strip, including the two boundary lines. -/
theorem mellin_eventualHeightBound_of_weighted_schwartz (N : ℕ) (hN : 1 ≤ N) :
    eventualHeightBound (mellin (fromLog f)) (Icc a b) N := by
  let F := mellin (fromLog f)
  have hd : DiffContOnCl ℂ F (Complex.re ⁻¹' Ioo a b) := by
    refine ⟨differentiableOn_mellin_of_weighted_schwartz f hf a b hab ha hb, ?_⟩
    rw [Complex.closure_preimage_re, closure_Ioo hab.ne]
    exact continuousOn_mellin_of_weighted_schwartz f hf a b hab ha hb
  obtain ⟨B, hB, hbound⟩ := mellin_logProfile_dominated f hf a b hab ha hb
  have hM (z : ℂ) (hz : z.re ∈ Icc a b) : ‖F z‖ ≤ ∫ x, B x := by
    rw [show F z = _ from mellin_logProfile_eq f z]
    exact norm_integral_le_of_norm_le hB (Eventually.of_forall (hbound z hz))
  have edge (c : ℝ) (hc : c ∈ Icc a b) : ∃ C : ℝ, ∀ z : ℂ, z.re = c → ‖z ^ N * F z‖ ≤ C := by
    obtain ⟨g, hg⟩ := exists_schwartz_verticalTrace_mellin_of_weighted_schwartz f hf a b hab ha hb c hc
    obtain ⟨C, hC⟩ := weightedBoundaryBound c N g
    refine ⟨C, fun z hz ↦ ?_⟩
    have hy : (c : ℂ) + z.im * Complex.I = z := hz ▸ Complex.re_add_im z
    have hg' : g z.im = F ((c : ℂ) + z.im * Complex.I) := congrFun hg z.im
    simpa only [hg', hy] using hC z.im
  obtain ⟨A, hA⟩ := edge a (left_mem_Icc.mpr hab.le)
  obtain ⟨C, hC⟩ := edge b (right_mem_Icc.mpr hab.le)
  let D := max (max A C) 1
  refine ⟨D, zero_lt_one.trans_le (le_max_right _ _), ?_⟩
  have hy : ∀ᶠ y : ℝ in atAbsInfty, 0 < |y| := tendsto_comap.eventually (eventually_gt_atTop 0)
  filter_upwards [hy] with y hy σ hσ
  let z : ℂ := (σ : ℂ) + y * Complex.I
  have h := norm_pow_mul_le_on_verticalStrip hab hd hM N
    (fun w hw ↦ (hA w hw).trans (le_max_left A C))
    (fun w hw ↦ (hC w hw).trans (le_max_right A C)) z (by simpa [z] using hσ)
  change ‖F z‖ ≤ D / |y| ^ N
  rw [le_div_iff₀ (pow_pos hy N), mul_comm]
  have him : |y| ≤ ‖z‖ := by simpa [z] using Complex.abs_im_le_norm z
  calc
    |y| ^ N * ‖F z‖ ≤ ‖z‖ ^ N * ‖F z‖ :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) him N) (norm_nonneg _)
    _ = ‖z ^ N * F z‖ := by rw [norm_mul, norm_pow]
    _ ≤ D := h.trans (le_max_left _ _)

end UniformRiemannLebesgue

/-- Paper: Equation (B.2.2.4), p. 732. The normalized line integral is
the inverse Mellin integral evaluated at one.
Deviation: Sanity check for orientation and normalization. -/
theorem verticalLineIntegral_div_eq_mellinInv_one (Φ : ℂ → ℂ) (σ : ℝ)
    (hΦ : Complex.VerticalIntegrable Φ σ) :
    verticalLineIntegral Φ σ / (2 * (Real.pi : ℂ) * Complex.I) = mellinInv σ Φ 1 := by
  unfold verticalLineIntegral mellinInv
  simp only [Complex.ofReal_one, Complex.one_cpow, one_smul]
  rw [Complex.real_smul]
  push_cast
  field_simp

local notation "cauchyKernel" =>
  (fun (Φ : ℂ → ℂ) (N : ℕ) (z s : ℂ) ↦ Φ s / (s - z) ^ (N + 1))
local notation "normalizedCauchyIntegral" =>
  (fun (Φ : ℂ → ℂ) (N : ℕ) (σ : ℝ) (z : ℂ) ↦
    (Nat.factorial N : ℂ) / (2 * (Real.pi : ℂ) * Complex.I) *
      verticalLineIntegral (cauchyKernel Φ N z) σ)

/-- A continuous trace with inverse-square decay at both ends is integrable. -/
private theorem integrable_of_eventual_sq_decay {u : ℝ → ℂ} (hu : Continuous u) {C : ℝ} (hC : 0 < C)
    (h : ∀ᶠ y : ℝ in comap abs atTop, ‖u y‖ ≤ C / |y| ^ 2) : Integrable u := by
  apply hu.locallyIntegrable.integrable_of_isBigO_cocompact _
    (integrable_inv_one_add_sq.integrableAtFilter _)
  apply Asymptotics.IsBigO.of_bound (2 * C)
  have hf : comap (abs : ℝ → ℝ) atTop = cocompact ℝ := by
    rw [show (abs : ℝ → ℝ) = norm from funext fun x ↦ (Real.norm_eq_abs x).symm,
      comap_norm_atTop, Metric.cobounded_eq_cocompact]
  rw [← hf]
  have hlarge : ∀ᶠ y : ℝ in comap abs atTop, 1 ≤ |y| := tendsto_comap.eventually (eventually_ge_atTop 1)
  filter_upwards [h, hlarge] with y hy hy'
  apply hy.trans
  rw [Real.norm_of_nonneg (by positivity), ← div_eq_mul_inv, sq_abs]
  have hy2 : 1 ≤ y ^ 2 := by nlinarith [sq_abs y, sq_nonneg (|y| - 1)]
  apply (div_le_div_iff₀ (by linarith) (by positivity)).mpr
  nlinarith [mul_nonneg hC.le (sub_nonneg.mpr hy2)]

/-- Staying away from the real part of the pole gives a bounded Cauchy multiplier. -/
private theorem kernel_integrable_from_trace {Φ : ℂ → ℂ} {σ : ℝ} (h : Complex.VerticalIntegrable Φ σ)
    (N : ℕ) (z : ℂ) (hz : z.re ≠ σ) :
    Complex.VerticalIntegrable (fun s ↦ Φ s / (s - z) ^ (N + 1)) σ := by
  let w (y : ℝ) := (σ : ℂ) + y * Complex.I
  have hw (y : ℝ) : w y - z ≠ 0 := by
    intro h
    have hr := congrArg Complex.re (sub_eq_zero.mp h)
    exact hz (by simpa [w] using hr.symm)
  let K (y : ℝ) := ((w y - z) ^ (N + 1))⁻¹
  have hc : Continuous K := by
    apply Continuous.inv₀ _ fun y ↦ pow_ne_zero _ (hw y)
    dsimp [w]
    fun_prop
  have hbound (y : ℝ) : ‖K y‖ ≤ (|σ - z.re| ^ (N + 1))⁻¹ := by
    have hsep : |σ - z.re| ≤ ‖w y - z‖ := by simpa [w] using Complex.abs_re_le_norm (w y - z)
    rw [show ‖K y‖ = (‖w y - z‖ ^ (N + 1))⁻¹ by simp [K]]
    exact inv_anti₀ (pow_pos (abs_pos.mpr (sub_ne_zero.mpr hz.symm)) _)
      (pow_le_pow_left₀ (abs_nonneg _) hsep _)
  exact (h.bdd_mul hc.aestronglyMeasurable (Eventually.of_forall hbound)).congr
    (Eventually.of_forall fun y ↦ by simp [K, w, div_eq_inv_mul])

/-- Paper: Theorem B.2.2.4(1), p. 732. Every interior vertical trace is
absolutely integrable because it has inverse-square decay at large heights. -/
theorem UniformlySchwartzOnStrip.verticalIntegrable {Φ : ℂ → ℂ} {a b : ℝ} (hΦ : UniformlySchwartzOnStrip Φ a b)
    (σ : ℝ) (hσ : σ ∈ Ioo a b) : Complex.VerticalIntegrable Φ σ := by
  let δ := min (σ - a) (b - σ) / 2
  have hδ : 0 < δ := by dsimp [δ]; exact half_pos (lt_min (sub_pos.mpr hσ.1) (sub_pos.mpr hσ.2))
  have hleft : a + δ < σ := by dsimp [δ]; linarith [min_le_left (σ - a) (b - σ), hσ.1]
  have hright : σ < b - δ := by dsimp [δ]; linarith [min_le_right (σ - a) (b - σ), hσ.2]
  obtain ⟨C, hC, h⟩ := hΦ.2.2 δ hδ (hleft.trans hright) 2 (by norm_num)
  refine integrable_of_eventual_sq_decay ?_ hC ?_
  · apply hΦ.2.1.continuousOn.comp_continuous
    · fun_prop
    · intro y
      simpa using hσ
  · exact h.mono fun y hy ↦ hy σ ⟨hleft.le, hright.le⟩

section ContourShift

open scoped Interval

/-- The horizontal Cauchy integrals vanish when the numerator decays uniformly in height. -/
private theorem horizontalKernel_tendsto_zero {Φ : ℂ → ℂ} {c d : ℝ} (hcd : c ≤ d) {C : ℝ}
    (hd : ∀ᶠ y : ℝ in atAbsInfty, ∀ x ∈ Icc c d, ‖Φ (verticalPoint x y)‖ ≤ C / |y|) (N : ℕ) (z : ℂ) :
    Tendsto (fun y : ℝ ↦ ∫ x in c..d, Φ (verticalPoint x y) / (verticalPoint x y - z) ^ (N + 1))
      atAbsInfty (𝓝 0) := by
  have hy : Tendsto (abs : ℝ → ℝ) atAbsInfty atTop := tendsto_comap
  apply squeeze_zero_norm'
  · filter_upwards [hd, hy.eventually (eventually_ge_atTop (|z.im| + 1))] with y hφ hlarge
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    have im := Complex.abs_im_le_norm (verticalPoint x y - z)
    simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_I_im,
      Complex.ofReal_re, zero_add] at im
    have hsep : 1 ≤ ‖verticalPoint x y - z‖ := by linarith [abs_sub_abs_le_abs_sub y z.im]
    rw [norm_div, norm_pow]
    exact (div_le_self (norm_nonneg _) (one_le_pow₀ hsep)).trans
      (hφ x (Ioc_subset_Icc_self ((uIoc_of_le hcd) ▸ hx)))
  · simpa using ((tendsto_const_nhds (x := C)).div_atTop hy).mul_const |d - c|

end ContourShift

section CauchyStrip

variable {Φ : ℂ → ℂ} {a b : ℝ} (hΦ : UniformlySchwartzOnStrip Φ a b)

include hΦ

/-- Paper: Theorem B.2.2.4(1), p. 732. The Cauchy kernel is absolutely
integrable on each interior line off the real part of the evaluation point. -/
theorem cauchyKernel_verticalIntegrable_on_strip (σ : ℝ) (hσ : σ ∈ Ioo a b)
    (N : ℕ) (z : ℂ) (hz : z.re ≠ σ) :
    Complex.VerticalIntegrable (cauchyKernel Φ N z) σ := by
  exact kernel_integrable_from_trace (hΦ.verticalIntegrable σ hσ) N z hz

variable (ε : ℝ) (hε : 0 < ε) (hWidth : a + ε < b - ε) (N : ℕ) (z : ℂ)

include hε hWidth

/-- Paper: Theorem B.2.2.4(1), p. 732. The normalized right-line integral
minus the normalized left-line integral gives the derivative at a point between the lines. -/
theorem asymptoticCauchy_eq_iteratedDeriv (hz : z.re ∈ Ioo (a + ε) (b - ε)) :
    normalizedCauchyIntegral Φ N (b - ε) z - normalizedCauchyIntegral Φ N (a + ε) z =
      iteratedDeriv N Φ z := by
  let c := a + ε
  let d := b - ε
  have ha : a < c := by dsimp [c]; linarith
  have hb : d < b := by dsimp [d]; linarith
  have hc : c ∈ Ioo a b := ⟨ha, hWidth.trans hb⟩
  have hd : d ∈ Ioo a b := ⟨ha.trans hWidth, hb⟩
  let J (n : ℕ) (σ : ℝ) (w : ℂ) := normalizedCauchyIntegral Φ n σ w
  change J N d z - J N c z = iteratedDeriv N Φ z
  induction N generalizing z with
  | zero =>
    obtain ⟨C, hC, hdecay⟩ := hΦ.2.2 ε hε hWidth 1 le_rfl
    have hk (σ : ℝ) (hσ : σ ∈ Ioo a b) (hne : z.re ≠ σ) :
        Complex.VerticalIntegrable (fun w ↦ Φ w / (w - z)) σ := by
      simpa using cauchyKernel_verticalIntegrable_on_strip hΦ σ hσ 0 z hne
    have h := verticalCauchyIntegral_sub_eq hΦ.2.1 ha hb hz hC.le
      (by simpa only [pow_one] using hdecay) (hk c hc hz.1.ne') (hk d hd hz.2.ne)
    simp only [J, Nat.factorial_zero, Nat.cast_one, zero_add, pow_one, iteratedDeriv_zero,
      verticalLineIntegral]
    rw [← mul_sub, ← mul_sub, h]
    field_simp [Complex.I_ne_zero, Real.pi_ne_zero]
  | succ n ih =>
    have hJ (σ : ℝ) (hσ : σ ∈ Ioo a b) (hne : z.re ≠ σ) :
        HasDerivAt (J n σ) (J (n + 1) σ z) z := by
      have h := hasDerivAt_verticalCauchyIntegral hne (hΦ.verticalIntegrable σ hσ) n
        (cauchyKernel_verticalIntegrable_on_strip hΦ σ hσ n z hne)
      convert (h.const_mul Complex.I).const_mul ((n.factorial : ℂ) / (2 * (Real.pi : ℂ) * Complex.I)) using 1
      · rfl
      · simp only [J, verticalLineIntegral, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        ring
    have heq : (fun w ↦ J n d w - J n c w) =ᶠ[𝓝 z] iteratedDeriv n Φ :=
      ((isOpen_Ioo.preimage Complex.continuous_re).eventually_mem hz).mono fun w hw ↦ ih w hw
    rw [iteratedDeriv_succ, ← heq.deriv_eq]
    exact ((hJ d hd hz.2.ne).sub (hJ c hc hz.1.ne')).deriv.symm

/-- Paper: Theorem B.2.2.4(1), p. 732. The two normalized line integrals
agree when the evaluation point is outside the closed strip they bound. -/
theorem asymptoticCauchy_eq_zero (hz : z.re ∉ Icc (a + ε) (b - ε)) :
    normalizedCauchyIntegral Φ N (b - ε) z - normalizedCauchyIntegral Φ N (a + ε) z =
      0 := by
  let c := a + ε
  let d := b - ε
  have ha : a < c := by dsimp [c]; linarith
  have hb : d < b := by dsimp [d]; linarith
  have hcd : c < d := hWidth
  have hzc : z.re ≠ c := fun h ↦ hz (h ▸ left_mem_Icc.mpr hcd.le)
  have hzd : z.re ≠ d := fun h ↦ hz (h ▸ right_mem_Icc.mpr hcd.le)
  let K := cauchyKernel Φ N z
  have hdiff : DifferentiableOn ℂ K (Complex.re ⁻¹' Icc c d) := by
    apply (hΦ.2.1.mono (preimage_mono (Icc_subset_Ioo ha hb))).div
      ((differentiable_id.sub_const z).pow _).differentiableOn
    intro w hw
    exact pow_ne_zero _ (sub_ne_zero.mpr fun h ↦ hz (h ▸ hw))
  obtain ⟨C, _, hC⟩ := hΦ.2.2 ε hε hWidth 1 le_rfl
  have hh := horizontalKernel_tendsto_zero (Φ := Φ) hcd.le (C := C)
    (by simpa only [pow_one] using hC) N z
  have hv := verticalIntegral_eq_of_contour_shift hcd.le hdiff
    (cauchyKernel_verticalIntegrable_on_strip hΦ c ⟨ha, hcd.trans hb⟩ N z hzc)
    (cauchyKernel_verticalIntegrable_on_strip hΦ d ⟨ha.trans hcd, hb⟩ N z hzd) hh
  change _ * verticalLineIntegral K d - _ * verticalLineIntegral K c = 0
  rw [hv, sub_self]

end CauchyStrip

/-- Paper: Theorem B.2.2.4(2), p. 732. The vertical Cauchy integral on the
shifted half-plane boundary converges absolutely off the line. The proof
of convergence uses only the half-plane Schwartz estimate. -/
theorem cauchyKernel_verticalIntegrable_on_leftHalfPlane
    {Φ : ℂ → ℂ} {b : ℝ} (hΦ : SchwartzOnLeftHalfPlane Φ b)
    (ε : ℝ) (hε : 0 < ε) (N : ℕ) (z : ℂ) (hz : z.re ≠ b - ε) :
    Complex.VerticalIntegrable (cauchyKernel Φ N z) (b - ε) := by
  apply kernel_integrable_from_trace _ N z hz
  obtain ⟨C, hC, h⟩ := hΦ.2 ε hε 2 (by norm_num)
  apply integrable_of_eventual_sq_decay _ hC
  · exact h.mono fun y hy ↦ hy (b - ε) le_rfl
  · apply hΦ.1.continuousOn.comp_continuous
    · fun_prop
    · intro y
      simpa using (sub_lt_self b hε)

/-- The squared (L^2) norm of the simple Cauchy kernel on a line to the left of the pole. -/
private theorem asymptoticCauchy_leftHalfPlane_integral_sq {σ : ℝ} {z : ℂ}
    (hσ : σ < z.re) :
    (∫ y : ℝ, ‖(verticalPoint σ y - z)⁻¹‖ ^ 2) = Real.pi / (z.re - σ) := by
  let d := z.re - σ
  have hd : 0 < d := sub_pos.mpr hσ
  have hfactor (y : ℝ) :
      ‖(verticalPoint σ y - z)⁻¹‖ ^ 2 = d⁻¹ ^ 2 * (1 + ((y - z.im) / d) ^ 2)⁻¹ := by
    rw [norm_inv, inv_pow, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.mul_I_re, Complex.mul_I_im, neg_zero,
      add_zero, zero_add, ← pow_two]
    rw [show σ - z.re = -d by simp [d], neg_sq]
    rw [show d ^ 2 + (y - z.im) ^ 2 = d ^ 2 * (1 + ((y - z.im) / d) ^ 2) by
      field_simp [hd.ne'], mul_inv, inv_pow]
  simp_rw [hfactor, integral_const_mul]
  rw [integral_sub_right_eq_self (fun y : ℝ ↦ (1 + (y / d) ^ 2)⁻¹) z.im,
    Measure.integral_comp_div (fun y : ℝ ↦ (1 + y ^ 2)⁻¹) d, integral_univ_inv_one_add_sq,
    abs_of_pos hd, smul_eq_mul]
  change d⁻¹ ^ 2 * (d * Real.pi) = Real.pi / d
  field_simp [hd.ne']

/-- The Hardy bound and the simple Cauchy kernel control all orders as the line
moves to the left, where the distance from the pole eventually exceeds one. -/
private theorem asymptoticCauchy_leftHalfPlane_tendsto_zero {Φ : ℂ → ℂ} {c : ℝ}
    (hHardy : MemLeftHardy Φ c 2) (N : ℕ) (z : ℂ) :
    Tendsto (fun σ ↦ normalizedCauchyIntegral Φ N σ z) atBot (𝓝 0) := by
  obtain ⟨_, _, C, hC⟩ := hHardy
  let A : ℂ := (N.factorial : ℂ) / (2 * (Real.pi : ℂ) * Complex.I)
  have hgap : Tendsto (fun σ : ℝ ↦ z.re - σ) atBot atTop := by
    simpa only [sub_eq_add_neg] using
      tendsto_atTop_add_const_left atBot z.re tendsto_neg_atBot_atTop
  have hbound : Tendsto (fun σ : ℝ ↦ ‖A‖ * ((C : ℝ) * Real.sqrt (Real.pi / (z.re - σ))))
      atBot (𝓝 0) := by
    have h : Tendsto (fun σ : ℝ ↦ Real.pi / (z.re - σ)) atBot (𝓝 0) :=
      tendsto_const_nhds.div_atTop hgap
    simpa only [Real.sqrt_zero, mul_zero] using (h.sqrt.const_mul (C : ℝ)).const_mul ‖A‖
  apply squeeze_zero_norm' _ hbound
  filter_upwards [eventually_lt_atBot c, hgap.eventually (eventually_ge_atTop 1)] with σ hσ hsep
  have hσz : σ < z.re := by linarith
  let f := verticalTrace Φ σ
  let K (y : ℝ) := (verticalPoint σ y - z)⁻¹
  have hf_bound : eLpNorm f 2 volume ≤ C := by simpa using hC σ hσ
  have hf : MemLp f 2 volume :=
    memLp_iff.mpr (hf_bound.trans_lt ENNReal.coe_lt_top)
  have hnorm (y : ℝ) : 1 ≤ ‖verticalPoint σ y - z‖ := by
    have hre : |σ - z.re| ≤ ‖verticalPoint σ y - z‖ := by
      simpa using Complex.abs_re_le_norm (verticalPoint σ y - z)
    rw [abs_of_neg (sub_neg.mpr hσz), neg_sub] at hre
    exact hsep.trans hre
  have hK_cont : Continuous K := Continuous.inv₀ (by fun_prop)
    (fun y ↦ norm_pos_iff.mp (zero_lt_one.trans_le (hnorm y)))
  have hsq : (∫ y : ℝ, ‖K y‖ ^ 2) = Real.pi / (z.re - σ) :=
    asymptoticCauchy_leftHalfPlane_integral_sq hσz
  have hK : MemLp K 2 volume :=
    (memLp_two_iff_integrable_sq_norm hK_cont.aestronglyMeasurable).mpr
      (.of_integral_ne_zero (hsq ▸ (div_pos Real.pi_pos (sub_pos.mpr hσz)).ne'))
  have hprod : Integrable (fun y ↦ ‖f y‖ * ‖K y‖) :=
    memLp_one_iff_integrable.mp (hf.norm.mul hK.norm)
  have hCS := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (show MemLp f (ENNReal.ofReal 2) volume by simpa using hf)
    (show MemLp K (ENNReal.ofReal 2) volume by simpa using hK)
  have hf_le : Real.sqrt (∫ y : ℝ, ‖f y‖ ^ 2) ≤ C := by
    have h := ENNReal.toReal_mono ENNReal.coe_ne_top hf_bound
    rw [toReal_eLpNorm, lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp)
      hf.aestronglyMeasurable] at h
    simpa [Real.sqrt_eq_rpow] using h
  have hI : ‖∫ y : ℝ, f y / (verticalPoint σ y - z) ^ (N + 1)‖ ≤
      (C : ℝ) * Real.sqrt (Real.pi / (z.re - σ)) := by
    calc
      _ ≤ ∫ y, ‖f y‖ * ‖K y‖ := norm_integral_le_of_norm_le hprod <| .of_forall fun y ↦ by
        rw [norm_div, norm_pow, show ‖K y‖ = ‖verticalPoint σ y - z‖⁻¹ from norm_inv _,
          ← div_eq_mul_inv]
        apply div_le_div_of_nonneg_left (norm_nonneg _) (zero_lt_one.trans_le (hnorm y))
        rw [pow_succ]
        exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (hnorm y))
      _ ≤ Real.sqrt (∫ y : ℝ, ‖f y‖ ^ 2) * Real.sqrt (Real.pi / (z.re - σ)) := by
        simpa only [Real.rpow_two, ← Real.sqrt_eq_rpow, hsq] using hCS
      _ ≤ _ := mul_le_mul_of_nonneg_right hf_le (Real.sqrt_nonneg _)
  change ‖A * (Complex.I * ∫ y : ℝ, f y / (verticalPoint σ y - z) ^ (N + 1))‖ ≤ _
  simpa only [norm_mul, Complex.norm_I, one_mul] using
    mul_le_mul_of_nonneg_left hI (norm_nonneg A)

/-- The half-plane height bounds restrict to every strip with the same right edge. -/
private theorem leftHalfPlane_uniformlySchwartzOnStrip {Φ : ℂ → ℂ} {a b : ℝ}
    (hΦ : SchwartzOnLeftHalfPlane Φ b) (hab : a < b) : UniformlySchwartzOnStrip Φ a b := by
  refine ⟨hab, hΦ.1.mono (fun w hw ↦ hw.2), fun δ hδ _ n hn ↦ ?_⟩
  obtain ⟨C, hC, hdecay⟩ := hΦ.2 δ hδ n hn
  exact ⟨C, hC, hdecay.mono fun y hy σ hσ ↦ hy σ hσ.2⟩

/-- Paper: Theorem B.2.2.4(2), p. 732. With Hardy bounds on every smaller
half-plane, the upward-line integral recovers the derivative to its left. -/
theorem asymptoticCauchy_leftHalfPlane_eq_iteratedDeriv {Φ : ℂ → ℂ} {b : ℝ}
    (hΦ : SchwartzOnLeftHalfPlane Φ b) (hHardy : ∀ δ > 0, MemLeftHardy Φ (b - δ) 2)
    (ε : ℝ) (hε : 0 < ε) (N : ℕ) (z : ℂ) (hz : z.re < b - ε) :
    normalizedCauchyIntegral Φ N (b - ε) z = iteratedDeriv N Φ z := by
  have hEq : ∀ᶠ σ : ℝ in atBot,
      normalizedCauchyIntegral Φ N (b - ε) z - normalizedCauchyIntegral Φ N σ z =
        iteratedDeriv N Φ z := by
    filter_upwards [eventually_lt_atBot z.re] with σ hσ
    have ha : σ - ε < b := by linarith
    have hd : σ - ε + ε < b - ε := by linarith
    have hm : z.re ∈ Ioo (σ - ε + ε) (b - ε) := ⟨by linarith, hz⟩
    simpa only [sub_add_cancel] using
      asymptoticCauchy_eq_iteratedDeriv (leftHalfPlane_uniformlySchwartzOnStrip hΦ ha)
        ε hε hd N z hm
  have hlim := (tendsto_const_nhds (x := normalizedCauchyIntegral Φ N (b - ε) z)).sub
    (asymptoticCauchy_leftHalfPlane_tendsto_zero (hHardy ε hε) N z)
  simpa only [sub_zero] using tendsto_nhds_unique_of_eventuallyEq hlim tendsto_const_nhds hEq

/-- Paper: Theorem B.2.2.4(2), p. 732. With Hardy bounds on every smaller
half-plane, the same integral vanishes to the right of the integration line. -/
theorem asymptoticCauchy_leftHalfPlane_eq_zero {Φ : ℂ → ℂ} {b : ℝ}
    (hΦ : SchwartzOnLeftHalfPlane Φ b) (hHardy : ∀ δ > 0, MemLeftHardy Φ (b - δ) 2)
    (ε : ℝ) (hε : 0 < ε) (N : ℕ) (z : ℂ) (hz : b - ε < z.re) :
    normalizedCauchyIntegral Φ N (b - ε) z = 0 := by
  have hEq : ∀ᶠ σ : ℝ in atBot,
      normalizedCauchyIntegral Φ N (b - ε) z - normalizedCauchyIntegral Φ N σ z = 0 := by
    filter_upwards [eventually_lt_atBot (b - ε)] with σ hσ
    have ha : σ - ε < b := by linarith
    have hd : σ - ε + ε < b - ε := by simpa only [sub_add_cancel] using hσ
    have hm : z.re ∉ Icc (σ - ε + ε) (b - ε) := fun h ↦ hz.not_ge h.2
    simpa only [sub_add_cancel] using
      asymptoticCauchy_eq_zero (leftHalfPlane_uniformlySchwartzOnStrip hΦ ha) ε hε hd N z hm
  have hlim := (tendsto_const_nhds (x := normalizedCauchyIntegral Φ N (b - ε) z)).sub
    (asymptoticCauchy_leftHalfPlane_tendsto_zero (hHardy ε hε) N z)
  simpa only [sub_zero] using tendsto_nhds_unique_of_eventuallyEq hlim tendsto_const_nhds hEq

section InverseContour

variable {Φ : ℂ → ℂ} (hΦ : SchwartzOnVerticalStrips Φ)

include hΦ

/-- Paper: Remark B.2.2.5, p. 733. The inverse Mellin kernel is absolutely
integrable on any vertical line at each positive input. -/
theorem verticalIntegrable_mellinInv_of_schwartzOnVerticalStrips (c t : ℝ) (ht : 0 < t) :
    Complex.VerticalIntegrable (fun s ↦ Φ s * (t : ℂ) ^ (-s)) c := by
  have h := (hΦ.2 (c - 1) (c + 1) (by linarith)).verticalIntegrable c ⟨by linarith, by linarith⟩
  have hp : Continuous (fun y : ℝ ↦ (t : ℂ) ^ (-(verticalPoint c y))) :=
    Continuous.const_cpow (by fun_prop) (.inl (by exact_mod_cast ht.ne'))
  have bound (y : ℝ) : ‖(t : ℂ) ^ (-(verticalPoint c y))‖ ≤ t ^ (-c) := by
    simp [Complex.norm_cpow_eq_rpow_re_of_pos ht]
  exact (h.bdd_mul hp.aestronglyMeasurable (Eventually.of_forall bound)).congr
    (Eventually.of_forall fun y ↦ mul_comm _ _)

/-- Paper: Remark B.2.2.5, p. 733. The normalized inverse on the positive
half-line is independent of the real abscissa. -/
theorem mellinInv_eqOn_of_schwartzOnVerticalStrips (c d : ℝ) :
    EqOn (mellinInv c Φ) (mellinInv d Φ) (Ioi 0) := by
  intro t ht
  wlog hcd : c ≤ d generalizing c d
  · exact (this d c (le_of_not_ge hcd)).symm
  rcases hcd.eq_or_lt with rfl | hcd
  · rfl
  let K (s : ℂ) := Φ s * (t : ℂ) ^ (-s)
  have hK : Differentiable ℂ K :=
    hΦ.1.mul (differentiable_id.neg.const_cpow (.inl (Complex.ofReal_ne_zero.mpr ht.ne')))
  have hab : c - 1 < d + 1 := by linarith
  have hwidth : c - 1 + 1 < d + 1 - 1 := by linarith
  obtain ⟨C, hC, hdecay⟩ := (hΦ.2 (c - 1) (d + 1) hab).2.2 1 one_pos hwidth 1 le_rfl
  have hdecay' : ∀ᶠ y : ℝ in atAbsInfty, ∀ x ∈ Icc c d,
      ‖Φ (verticalPoint x y)‖ ≤ C / |y| := by
    simpa only [sub_add_cancel, add_sub_cancel_right, pow_one] using hdecay
  let M := max (t ^ (-c)) (t ^ (-d))
  have hM (x : ℝ) (hx : x ∈ Icc c d) (y : ℝ) :
      ‖(t : ℂ) ^ (-(verticalPoint x y))‖ ≤ M := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos ht]
    simp only [Complex.neg_re, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re,
      Complex.ofReal_im, neg_zero, add_zero]
    rcases le_total 1 t with h | h
    · exact (Real.rpow_le_rpow_of_exponent_le h (neg_le_neg hx.1)).trans (le_max_left _ _)
    · exact (Real.rpow_le_rpow_of_exponent_ge ht h (neg_le_neg hx.2)).trans (le_max_right _ _)
  have hh : Tendsto (fun y : ℝ ↦ ∫ x in c..d, K (verticalPoint x y)) atAbsInfty (𝓝 0) := by
    apply squeeze_zero_norm'
    · filter_upwards [hdecay'] with y hy
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro x hx
      have hx' : x ∈ Icc c d := Ioc_subset_Icc_self ((uIoc_of_le hcd.le) ▸ hx)
      dsimp only [K]
      rw [norm_mul]
      exact mul_le_mul (hy x hx') (hM x hx' y) (norm_nonneg _)
        (div_nonneg hC.le (abs_nonneg _))
    · have hy : Tendsto (abs : ℝ → ℝ) atAbsInfty atTop := tendsto_comap
      simpa only [zero_mul] using
        (((tendsto_const_nhds (x := C)).div_atTop hy).mul_const M).mul_const |d - c|
  have hv := verticalIntegral_eq_of_contour_shift hcd.le hK.differentiableOn
    (verticalIntegrable_mellinInv_of_schwartzOnVerticalStrips hΦ c t ht)
    (verticalIntegrable_mellinInv_of_schwartzOnVerticalStrips hΦ d t ht) hh
  rw [verticalLineIntegral, verticalLineIntegral] at hv
  have htrace := mul_left_cancel₀ Complex.I_ne_zero hv
  have hnormalize (σ : ℝ) :
      mellinInv σ Φ t = (1 / (2 * Real.pi)) • ∫ y : ℝ, K (verticalPoint σ y) := by
    rw [mellinInv]
    refine congrArg ((1 / (2 * Real.pi)) • ·) (integral_congr_ae ?_)
    exact Eventually.of_forall fun _ ↦ mul_comm _ _
  rw [hnormalize, hnormalize, htrace]

/-- Paper: Remark B.2.2.5, p. 733. The inverse Fourier integral on the line
of real part c is the c-weighted logarithmic profile of the inverse. -/
theorem exists_schwartz_weighted_mellinInv_of_schwartzOnVerticalStrips (c d : ℝ) :
    ∃ g : 𝓢(ℝ, ℂ), ∀ u : ℝ, g u = logWeight c u * mellinInv d Φ (Real.exp u) ∧
      g u = (1 / (2 * Real.pi)) •
        ∫ y : ℝ, Φ (verticalPoint c y) * Complex.exp (-Complex.I * y * u) := by
  let trace : 𝓢(ℝ, ℂ) :=
    { toFun := verticalTrace Φ c
      smooth' := by
        have hSmooth : ContDiff ℂ ∞ Φ := hΦ.1.contDiff
        have hLine : ContDiff ℝ ∞ (verticalPoint c) :=
          contDiff_const.add (Complex.ofRealCLM.contDiff.mul contDiff_const)
        exact (hSmooth.restrict_scalars ℝ).comp hLine
      decay' := by
        intro N j
        obtain ⟨C, hC⟩ := (hΦ.2 (c - 1) (c + 1) (by linarith)).verticalTrace_deriv_bound
          (c := c) (d := c) (by linarith) le_rfl (by linarith) N j
        refine ⟨C, fun y ↦ ?_⟩
        rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
        have hpow : |y| ^ N ≤ (1 + |y|) ^ N :=
          pow_le_pow_left₀ (abs_nonneg _) (by linarith) _
        exact (mul_le_mul_of_nonneg_right hpow (norm_nonneg _)).trans (hC c (by simp) y) }
  let scale : ℝ ≃L[ℝ] ℝ :=
    (LinearEquiv.smulOfNeZero ℝ ℝ (2 * Real.pi)⁻¹
      (inv_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero))).toContinuousLinearEquiv
  let g : 𝓢(ℝ, ℂ) :=
    (1 / (2 * Real.pi)) • SchwartzMap.compCLMOfContinuousLinearEquiv ℝ scale (𝓕 trace)
  refine ⟨g, fun u ↦ ?_⟩
  have hFourier : g u = (1 / (2 * Real.pi)) •
      ∫ y : ℝ, Φ (verticalPoint c y) * Complex.exp (-Complex.I * y * u) := by
    change (1 / (2 * Real.pi)) • (𝓕 trace) ((2 * Real.pi)⁻¹ * u) = _
    rw [SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul]
    congr 1
    apply integral_congr_ae
    refine Eventually.of_forall fun y ↦ ?_
    change Complex.exp _ * Φ (verticalPoint c y) =
      Φ (verticalPoint c y) * Complex.exp (-Complex.I * y * u)
    rw [mul_comm (Φ (verticalPoint c y))]
    congr 2
    push_cast
    field_simp [Real.pi_ne_zero]
  refine ⟨?_, hFourier⟩
  rw [← mellinInv_eqOn_of_schwartzOnVerticalStrips hΦ c d
    (show Real.exp u ∈ Ioi 0 from Real.exp_pos u), hFourier]
  change _ = logWeight c u • mellinInv c Φ (Real.exp u)
  rw [mellinInv, smul_comm (logWeight c u), ← integral_smul (logWeight c u)]
  congr 1
  apply integral_congr_ae
  refine Eventually.of_forall fun y ↦ ?_
  change Φ (verticalPoint c y) * Complex.exp (-Complex.I * y * u) =
    (Real.exp (c * u) : ℂ) * ((Real.exp u : ℂ) ^ (-(verticalPoint c y)) * Φ (verticalPoint c y))
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos u).ne'),
    ← Complex.ofReal_log (Real.exp_pos u).le, Real.log_exp, Complex.ofReal_exp, ← mul_assoc,
    ← Complex.exp_add, mul_comm (Φ (verticalPoint c y))]
  congr 2
  push_cast
  ring

/-- Paper: Remark B.2.2.5, p. 733. The logarithmic profile of the inverse
Mellin transform has two-sided exponential decay. -/
theorem exponentialDecay_mellinInv_of_schwartzOnVerticalStrips (c : ℝ) :
    ∃ g : 𝓢(ℝ, ℂ), ExponentialDecay g ∧ ∀ u : ℝ, g u = mellinInv c Φ (Real.exp u) := by
  obtain ⟨g, hg⟩ := exists_schwartz_weighted_mellinInv_of_schwartzOnVerticalStrips hΦ 0 c
  have hprofile (u : ℝ) : g u = mellinInv c Φ (Real.exp u) := by
    simpa only [zero_mul, Real.exp_zero, Complex.ofReal_one, one_mul] using (hg u).1
  refine ⟨g, (exponentialDecay_iff_weighted_schwartz g).2 ?_, hprofile⟩
  intro A
  obtain ⟨gA, hgA⟩ := exists_schwartz_weighted_mellinInv_of_schwartzOnVerticalStrips hΦ A c
  exact ⟨gA, fun u ↦ by simpa only [hprofile u] using (hgA u).1⟩

/-- Paper: Remark B.2.2.5, p. 733. The zero extension of the normalized
inverse from any vertical line is smooth on the real line. -/
theorem contDiff_zeroExtension_mellinInv_of_schwartzOnVerticalStrips (c : ℝ) :
    ContDiff ℝ ∞ ((Ioi (0 : ℝ)).indicator (mellinInv c Φ)) := by
  obtain ⟨f, hf, hprofile⟩ := exponentialDecay_mellinInv_of_schwartzOnVerticalStrips hΦ c
  obtain ⟨g, hg⟩ := exists_schwartz_zeroExtension_of_exponentialDecay f hf
  have heq : EqOn (fromLog f) (mellinInv c Φ) (Ioi 0) := by
    intro t ht
    simpa only [Real.exp_log (mem_Ioi.mp ht)] using hprofile (Real.log t)
  rw [← indicator_congr heq, ← hg]
  exact g.smooth'

/-- Paper: Remark B.2.2.5, p. 733. The normalized inverse extends by zero
to an additive Schwartz function. -/
theorem exists_schwartz_zeroExtension_mellinInv_of_schwartzOnVerticalStrips (c : ℝ) :
    ∃ g : 𝓢(ℝ, ℂ), (g : ℝ → ℂ) = (Ioi (0 : ℝ)).indicator (mellinInv c Φ) := by
  obtain ⟨f, hf, hf_exp⟩ := exponentialDecay_mellinInv_of_schwartzOnVerticalStrips hΦ c
  obtain ⟨g, hg⟩ := exists_schwartz_zeroExtension_of_exponentialDecay f hf
  refine ⟨g, hg.trans (Set.indicator_congr ?_)⟩
  intro t ht
  simpa only [Real.exp_log (Set.mem_Ioi.mp ht)] using hf_exp (Real.log t)

/-- Paper: Remark B.2.2.5, p. 733. Every derivative of the extended inverse
vanishes at zero. -/
theorem iteratedDeriv_zeroExtension_mellinInv_zero_of_schwartzOnVerticalStrips (c : ℝ) (j : ℕ) :
    iteratedDeriv j ((Ioi (0 : ℝ)).indicator (mellinInv c Φ)) 0 = 0 := by
  let f := (Ioi (0 : ℝ)).indicator (mellinInv c Φ)
  have hcont : Continuous (iteratedDeriv j f) :=
    (contDiff_zeroExtension_mellinInv_of_schwartzOnVerticalStrips hΦ c).continuous_iteratedDeriv
      j (by simp)
  have hzero : EqOn f (fun _ ↦ (0 : ℂ)) (Iio 0) := by
    intro t ht
    exact indicator_of_notMem (show t ∉ Ioi (0 : ℝ) from not_lt_of_gt ht) _
  have hsubset : Iio (0 : ℝ) ⊆ {t | iteratedDeriv j f t = 0} := by
    intro t ht
    exact (hzero.iteratedDeriv_of_isOpen isOpen_Iio j ht).trans iteratedDeriv_fun_const_zero
  exact closure_minimal hsubset (isClosed_eq hcont continuous_const)
    (by rw [closure_Iio]; exact mem_Iic.mpr le_rfl)

/-- Paper: Remark B.2.2.5, p. 733. The absolutely convergent Mellin transform
of the normalized inverse equals the given entire function at every point. -/
theorem hasMellin_mellinInv_of_schwartzOnVerticalStrips (c : ℝ) (s : ℂ) :
    HasMellin (mellinInv c Φ) s (Φ s) := by
  obtain ⟨g, hg⟩ := exists_schwartz_weighted_mellinInv_of_schwartzOnVerticalStrips hΦ s.re c
  have hgInt : Integrable (g : ℝ → ℂ) := g.integrable
  refine ⟨?_, ?_⟩
  · let f (u : ℝ) := mellinInv c Φ (Real.exp u)
    have hf := mellinConvergent_of_integrable_logWeight f s
      (hgInt.congr (Eventually.of_forall fun u ↦ (hg u).1))
    unfold MellinConvergent at hf ⊢
    refine (integrableOn_congr_fun (g := fun t : ℝ ↦ (t : ℂ) ^ (s - 1) • f (Real.log t))
      (fun t ht ↦ ?_) measurableSet_Ioi).mpr hf
    simp only [f, Real.exp_log ht]
  · let trace (y : ℝ) := Φ (verticalPoint s.re ((2 * Real.pi) * y))
    have hscale : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
    have htrace : Integrable trace :=
      ((hΦ.2 (s.re - 1) (s.re + 1) (by linarith)).verticalIntegrable s.re
        ⟨by linarith, by linarith⟩).comp_mul_left' hscale.ne'
    have hcont : Continuous trace := hΦ.1.continuous.comp (by fun_prop)
    -- Rescale the vertical trace to Mathlib's Fourier normalization.
    have hFourier : 𝓕 trace = (g : ℝ → ℂ) := by
      funext u
      rw [Real.fourier_eq', (hg u).2, one_div, ← abs_of_pos (inv_pos.mpr hscale),
        ← Measure.integral_comp_mul_left]
      apply integral_congr_ae
      refine Eventually.of_forall fun y ↦ ?_
      simp only [Real.inner_apply, trace, smul_eq_mul]
      rw [mul_comm (Φ _)]
      push_cast
      congr 2
      ring
    have hprofile :
        (fun u : ℝ ↦ Real.exp (-s.re * u) • mellinInv c Φ (Real.exp (-u))) =
          fun u ↦ g (-u) := by
      funext u
      simpa only [Complex.real_smul, mul_neg, neg_mul] using (hg (-u)).1.symm
    rw [mellin_eq_fourier, hprofile, ← Real.fourierInv_eq_fourier_comp_neg, ← hFourier,
      hcont.fourierInv_fourier_eq htrace (hFourier.symm ▸ hgInt)]
    change Φ (verticalPoint s.re ((2 * Real.pi) * (s.im / (2 * Real.pi)))) = Φ s
    rw [mul_div_cancel₀ _ hscale.ne']
    exact congrArg Φ (Complex.re_add_im s)

/-- Paper: Remark B.2.2.5, p. 733. A single first-order bound at every
nonzero height and every real abscissa forces the entire function to vanish. -/
theorem eq_zero_of_global_mellin_heightBound (C : ℝ) (hC : heightBound Φ univ 1 C) :
    Φ = 0 := by
  have hHeight (z : ℂ) (hz : z.im ≠ 0) : ‖Φ z‖ ≤ C / |z.im| := by
    simpa only [pow_one, Complex.re_add_im] using hC z.re (mem_univ _) z.im hz
  have hC₀ : 0 ≤ C :=
    (norm_nonneg (Φ Complex.I)).trans (by simpa using hHeight Complex.I (by simp))
  have hBound (z : ℂ) : ‖Φ z‖ ≤ 2 * C := by
    by_cases hy : |z.im| ≤ 1
    · -- The polynomial factor vanishes at the real endpoints of the circle.
      let g (s : ℂ) := ((s - (z.re : ℂ)) ^ 2 - 1) * Φ s
      have hg : Differentiable ℂ g :=
        (((differentiable_id.sub_const _).pow 2).sub_const 1).mul hΦ.1
      have hSphere (s : ℂ) (hs : s ∈ Metric.sphere (z.re : ℂ) 1) : ‖g s‖ ≤ 2 * C := by
        let w := s - (z.re : ℂ)
        have hw : ‖w‖ = 1 := by simpa [w, dist_eq_norm] using Metric.mem_sphere.mp hs
        have hConj : w * (starRingEnd ℂ) w = 1 := by
          rw [Complex.mul_conj', hw]
          norm_num
        have hFactor : ‖w ^ 2 - 1‖ = 2 * |s.im| := by
          have hDiff : w - (starRingEnd ℂ) w = 2 * (w.im : ℂ) * Complex.I :=
            RCLike.sub_conj w
          have hIm : w.im = s.im := by simp [w, Complex.sub_im]
          rw [← hConj, pow_two, ← mul_sub, hDiff, hIm]
          simp [hw, Complex.norm_real]
        change ‖(w ^ 2 - 1) * Φ s‖ ≤ _
        rw [norm_mul, hFactor]
        by_cases hs₀ : s.im = 0
        · simpa [hs₀] using (mul_nonneg zero_le_two hC₀)
        · rw [mul_assoc, mul_comm |s.im|]
          exact mul_le_mul_of_nonneg_left
            ((le_div_iff₀ (abs_pos.mpr hs₀)).mp (hHeight s hs₀)) zero_le_two
      have hw : z - (z.re : ℂ) = (z.im : ℂ) * Complex.I := by
        rw [sub_eq_iff_eq_add, add_comm, Complex.re_add_im]
      have hz : z ∈ Metric.closedBall (z.re : ℂ) 1 := by
        simpa [Metric.mem_closedBall, dist_eq_norm, hw, norm_mul, Complex.norm_real] using hy
      have hInside := Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_closedBall
        hg.diffContOnCl (fun s hs ↦ hSphere s (Metric.frontier_closedBall_subset_sphere hs))
        (subset_closure hz)
      have hFactor : (z - (z.re : ℂ)) ^ 2 - 1 = -((z.im ^ 2 + 1 : ℝ) : ℂ) := by
        rw [hw, mul_pow, Complex.I_sq]
        push_cast
        ring
      calc
        ‖Φ z‖ ≤ (z.im ^ 2 + 1) * ‖Φ z‖ :=
          le_mul_of_one_le_left (norm_nonneg _) (by linarith [sq_nonneg z.im])
        _ ≤ 2 * C := by
          simpa only [g, hFactor, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (show 0 ≤ z.im ^ 2 + 1 by positivity)] using hInside
    · have hy' : 1 < |z.im| := lt_of_not_ge hy
      have hz₀ : z.im ≠ 0 := by
        intro h
        norm_num [h] at hy'
      exact (hHeight z hz₀).trans ((div_le_self hC₀ hy'.le).trans (by linarith))
  have hRange : Bornology.IsBounded (range Φ) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨2 * C, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact hBound z
  have hConst (s t : ℂ) : Φ s = Φ t :=
    Differentiable.apply_eq_apply_of_bounded hΦ.1 hRange s t
  funext z
  change Φ z = 0
  apply norm_le_zero_iff.mp
  refine ge_of_tendsto (tendsto_id.const_div_atTop C) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
  rw [hConst z (verticalPoint 0 y)]
  simpa only [id_eq, pow_one, abs_of_pos hy] using hC 0 (mem_univ _) y hy.ne'

omit hΦ in
open scoped Interval in
/-- Shifting the contour gives a bound for the same inverse with a constant
independent of the new abscissa. -/
private theorem tsupport_mellinInv_of_exponentialType_shifted_bound
    (Φ : ℂ → ℂ) (hEntire : Differentiable ℂ Φ) (c R C t : ℝ) (hR : 0 ≤ R) (ht : 0 < t)
    (hBound : ∀ s : ℂ, ‖Φ s‖ ≤ C / (1 + ‖s‖) ^ 2 * Real.exp (R * |s.re|)) :
    ∃ D : ℝ, ∀ d : ℝ, ‖mellinInv c Φ t‖ ≤ D * Real.exp (R * |d| - d * Real.log t) := by
  let K (s : ℂ) := (t : ℂ) ^ (-s) * Φ s
  let A (x : ℝ) := C * Real.exp (R * |x| - x * Real.log t)
  let w (y : ℝ) := (1 + y ^ 2)⁻¹
  have hC : 0 ≤ C := by simpa using (norm_nonneg (Φ 0)).trans (hBound 0)
  have hK : Differentiable ℂ K :=
    (differentiable_id.neg.const_cpow (.inl (Complex.ofReal_ne_zero.mpr ht.ne'))).mul hEntire
  have hw : Integrable w := integrable_inv_one_add_sq
  have hTrace (x y : ℝ) : ‖K (verticalPoint x y)‖ ≤ A x * w y := by
    have hx : (verticalPoint x y).re = x := by simp
    have hy : |y| ≤ ‖verticalPoint x y‖ := by
      simpa using Complex.abs_im_le_norm (verticalPoint x y)
    have hdenom : 1 + y ^ 2 ≤ (1 + ‖verticalPoint x y‖) ^ 2 := calc
      1 + y ^ 2 ≤ (1 + |y|) ^ 2 := by nlinarith [sq_abs y, abs_nonneg y]
      _ ≤ _ := by gcongr
    dsimp only [K]
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.neg_re, hx,
      Real.rpow_def_of_pos ht]
    calc
      _ ≤ Real.exp (Real.log t * -x) *
          (C / (1 + ‖verticalPoint x y‖) ^ 2 * Real.exp (R * |x|)) := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        simpa only [hx] using hBound (verticalPoint x y)
      _ ≤ Real.exp (Real.log t * -x) * (C * w y * Real.exp (R * |x|)) := by
        rw [div_eq_mul_inv]
        gcongr
        exact inv_anti₀ (by positivity) hdenom
      _ = A x * w y := by
        dsimp only [A]
        rw [sub_eq_add_neg, Real.exp_add, show -(x * Real.log t) = Real.log t * -x by ring]
        ring
  have hInt (x : ℝ) : Complex.VerticalIntegrable K x := by
    have hCont : Continuous (fun y : ℝ ↦ K (verticalPoint x y)) :=
      hK.continuous.comp (by fun_prop)
    exact (hw.const_mul (A x)).mono' hCont.aestronglyMeasurable (Eventually.of_forall (hTrace x))
  have hsq : Tendsto (fun y : ℝ ↦ y ^ 2) atAbsInfty atTop :=
    ((tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).comp
      (tendsto_comap : Tendsto abs atAbsInfty atTop)).congr sq_abs
  have hwlim : Tendsto w atAbsInfty (𝓝 0) := by
    exact (tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_left atAbsInfty (1 : ℝ) hsq)).congr (fun _ ↦ rfl)
  have hOrdered (a b : ℝ) (hab : a ≤ b) : mellinInv b Φ t = mellinInv a Φ t := by
    let M := max |a| |b|
    let B := C * Real.exp ((R + |Real.log t|) * M)
    have hA (x : ℝ) (hx : x ∈ Icc a b) : A x ≤ B := by
      have hM : |x| ≤ M := abs_le.mpr
        ⟨by linarith [hx.1, neg_abs_le a, le_max_left |a| |b|],
         by linarith [hx.2, le_abs_self b, le_max_right |a| |b|]⟩
      have htLog : -(x * Real.log t) ≤ |x| * |Real.log t| := by
        simpa only [abs_neg, abs_mul] using le_abs_self (-(x * Real.log t))
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC
      calc
        R * |x| - x * Real.log t ≤ (R + |Real.log t|) * |x| := by linarith
        _ ≤ _ := mul_le_mul_of_nonneg_left hM (add_nonneg hR (abs_nonneg _))
    have hh : Tendsto (fun y : ℝ ↦ ∫ x in a..b, K (verticalPoint x y)) atAbsInfty (𝓝 0) := by
      have hlim : Tendsto (fun y ↦ B * w y * |b - a|) atAbsInfty (𝓝 0) := by
        simpa only [mul_zero, zero_mul] using (hwlim.const_mul B).mul_const |b - a|
      refine squeeze_zero_norm' (Eventually.of_forall fun y ↦ ?_) hlim
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx ↦ (hTrace x y).trans ?_
      exact mul_le_mul_of_nonneg_right (hA x (Ioc_subset_Icc_self ((uIoc_of_le hab) ▸ hx)))
        (by dsimp [w]; positivity)
    have heq := verticalIntegral_eq_of_contour_shift hab hK.differentiableOn (hInt a) (hInt b) hh
    have hIntegral : (∫ y : ℝ, K (verticalPoint b y)) = ∫ y : ℝ, K (verticalPoint a y) :=
      mul_left_cancel₀ Complex.I_ne_zero heq
    simpa only [mellinInv, smul_eq_mul, K] using
      congrArg (fun z : ℂ ↦ (1 / (2 * Real.pi)) • z) hIntegral
  let N : ℝ := 1 / (2 * Real.pi)
  have hN : 0 ≤ N := by dsimp [N]; positivity
  refine ⟨N * C * (∫ y : ℝ, w y), fun d ↦ ?_⟩
  have hShift : mellinInv c Φ t = mellinInv d Φ t :=
    (le_total c d).elim (fun h ↦ (hOrdered c d h).symm) (hOrdered d c)
  rw [hShift]
  change ‖N • ∫ y : ℝ, K (verticalPoint d y)‖ ≤ _
  rw [norm_smul, Real.norm_of_nonneg hN]
  calc
    _ ≤ N * (∫ y : ℝ, A d * w y) := mul_le_mul_of_nonneg_left
      ((norm_integral_le_integral_norm _).trans
        (integral_mono (hInt d).norm (hw.const_mul _) (hTrace d))) hN
    _ = _ := by rw [integral_const_mul]; dsimp [A]; ring

/-- Paper: Remark B.2.2.5, p. 733. Exponential type R in the real direction
with quadratic decay gives support of the inverse between exp(−R) and exp(R). -/
theorem tsupport_mellinInv_of_exponentialType (c R : ℝ) (hR : 0 ≤ R) (C : ℝ)
    (hBound : ∀ s : ℂ, ‖Φ s‖ ≤ C / (1 + ‖s‖) ^ 2 * Real.exp (R * |s.re|)) :
    tsupport ((Ioi (0 : ℝ)).indicator (mellinInv c Φ)) ⊆ Icc (Real.exp (-R)) (Real.exp R) := by
  apply closure_minimal ?_ isClosed_Icc
  intro t htSupport
  have ht : t ∈ Ioi (0 : ℝ) := by
    by_contra h
    exact htSupport (indicator_of_notMem h _)
  by_contra htInterval
  obtain ⟨D, hD⟩ := tsupport_mellinInv_of_exponentialType_shifted_bound Φ hΦ.1 c R C t hR ht hBound
  have hVanish (k : ℝ) (hk : k < 0)
      (h : ∀ᶠ d : ℝ in atTop, ‖mellinInv c Φ t‖ ≤ D * Real.exp (k * d)) :
      mellinInv c Φ t = 0 := by
    have hlim : Tendsto (fun d : ℝ ↦ D * Real.exp (k * d)) atTop (𝓝 0) := by
      simpa only [mul_zero, Function.comp_apply, id_eq] using (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg hk)).const_mul D
    exact norm_le_zero_iff.mp (ge_of_tendsto hlim h)
  apply htSupport
  rw [indicator_of_mem ht]
  rcases not_and_or.mp htInterval with hLower | hUpper
  · have hLog := (Real.log_lt_iff_lt_exp ht).2 (lt_of_not_ge hLower)
    apply hVanish (R + Real.log t) (by linarith)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with d hd
    have h := hD (-d)
    rw [abs_neg, abs_of_nonneg hd, show R * d - -d * Real.log t = (R + Real.log t) * d by ring] at h
    exact h
  · have hLog := (Real.lt_log_iff_exp_lt ht).2 (lt_of_not_ge hUpper)
    apply hVanish (R - Real.log t) (sub_neg.mpr hLog)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with d hd
    have h := hD d
    rw [abs_of_nonneg hd, mul_comm d (Real.log t), ← sub_mul] at h
    exact h

end InverseContour

/-- Apply the strip estimate to a compact interval of arbitrary placement. -/
private theorem closedSubstrip_decay {Φ : ℂ → ℂ} {a b c d : ℝ} (h : UniformlySchwartzOnStrip Φ a b)
    (ha : a < c) (hcd : c ≤ d) (hb : d < b) (n : ℕ) (hn : 1 ≤ n) :
    ∃ C > (0 : ℝ), ∀ᶠ y : ℝ in atAbsInfty, ∀ x ∈ Icc c d, ‖Φ (verticalPoint x y)‖ ≤ C / |y| ^ n := by
  let ε := min (c - a) (b - d) / 2
  have hε : 0 < ε := half_pos (lt_min (sub_pos.mpr ha) (sub_pos.mpr hb))
  have hl : a + ε < c := by dsimp [ε]; linarith [min_le_left (c - a) (b - d)]
  have hr : d < b - ε := by dsimp [ε]; linarith [min_le_right (c - a) (b - d)]
  obtain ⟨C, hC, h'⟩ := h.2.2 ε hε (hl.trans (hcd.trans_lt hr)) n hn
  exact ⟨C, hC, h'.mono fun y hy x hx ↦ hy x ⟨hl.le.trans hx.1, hx.2.trans hr.le⟩⟩

/-- A polynomial weight absorbs the inverse powers of the imaginary part at large heights. -/
private theorem pow_mul_bound_of_heightBound {Φ : ℂ → ℂ} {c d C x y : ℝ} {n : ℕ}
    (hx : x ∈ Icc c d) (hy : 1 ≤ |y|) (h : ‖Φ (verticalPoint x y)‖ ≤ C / |y| ^ n) :
    ‖(verticalPoint x y) ^ n * Φ (verticalPoint x y)‖ ≤ (max |c| |d| + 1) ^ n * C := by
  let M := max |c| |d|
  have hM : 0 ≤ M := (abs_nonneg c).trans (le_max_left _ _)
  have hxM : |x| ≤ M := abs_le.mpr ⟨by linarith [hx.1, neg_abs_le c, le_max_left |c| |d|],
    by linarith [hx.2, le_abs_self d, le_max_right |c| |d|]⟩
  have hb : ‖verticalPoint x y‖ ≤ (M + 1) * |y| := by
    calc ‖verticalPoint x y‖ ≤ |x| + |y| := by simpa using norm_add_le (x : ℂ) ((y : ℂ) * Complex.I)
      _ ≤ (M + 1) * |y| := by nlinarith [mul_nonneg hM (sub_nonneg.mpr hy)]
  rw [norm_mul, norm_pow]
  calc ‖verticalPoint x y‖ ^ n * ‖Φ (verticalPoint x y)‖ ≤ ((M + 1) * |y|) ^ n * (C / |y| ^ n) :=
      mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hb _) h (norm_nonneg _) (by positivity)
    _ = _ := by rw [mul_pow]; dsimp only [M]; field_simp [ne_of_gt (zero_lt_one.trans_le hy)]

/-- A continuous function bounded outside a bounded interval is bounded everywhere. -/
private theorem globally_bounded_of_height_bound {G : ℝ → ℂ} (hG : Continuous G) {C : ℝ}
    (h : ∀ᶠ y : ℝ in atAbsInfty, ‖G y‖ ≤ C) : ∃ D, ∀ y, ‖G y‖ ≤ D := by
  obtain ⟨R, hR⟩ := eventually_atTop.mp (eventually_comap.mp h)
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := -R) (b := R)).bddAbove_image hG.norm.continuousOn
  refine ⟨max B C, fun y ↦ ?_⟩
  by_cases hy : R ≤ |y|
  · exact (hR |y| hy y rfl).trans (le_max_right _ _)
  · exact (hB (mem_image_of_mem _ (abs_le.mp (le_of_not_ge hy)))).trans (le_max_left _ _)

/-- Bounds along selected horizontal lines above and below each point propagate through the strip. -/
private theorem norm_le_of_selected_rectangles {F : ℂ → ℂ} {c d B : ℝ} (hcd : c < d)
    (hF : DifferentiableOn ℂ F (Complex.re ⁻¹' Icc c d))
    (hedge : ∀ w : ℂ, w.re = c ∨ w.re = d → ‖F w‖ ≤ B)
    (T : ℤ → ℝ) (hMono : Monotone T)
    (hInf : Tendsto (fun k : ℤ ↦ |T k|) (comap abs atTop) atTop)
    (hT : ∀ᶠ k : ℤ in comap abs atTop, ∀ x ∈ Icc c d, ‖F (verticalPoint x (T k))‖ ≤ B)
    (z : ℂ) (hz : z.re ∈ Icc c d) : ‖F z‖ ≤ B := by
  have top : Tendsto (fun k : ℤ ↦ k) atTop (comap abs atTop) :=
    tendsto_comap_iff.mpr tendsto_abs_atTop_atTop
  have bot : Tendsto (fun k : ℤ ↦ k) atBot (comap abs atTop) :=
    tendsto_comap_iff.mpr tendsto_abs_atBot_atTop
  obtain ⟨u, hu, hTu⟩ : ∃ k, z.im < T k ∧ ∀ x ∈ Icc c d, ‖F (verticalPoint x (T k))‖ ≤ B := by
    have eventually := (hInf.comp top).eventually (eventually_gt_atTop (max z.im (-(T 0))))
    obtain ⟨k, hpos, hlarge, hhorizontal⟩ :=
      ((eventually_ge_atTop 0).and (eventually.and (top.eventually hT))).exists
    have h0 := hMono hpos
    refine ⟨k, ?_, hhorizontal⟩
    change max z.im (-(T 0)) < |T k| at hlarge
    rcases lt_abs.mp hlarge with h | h
    · exact (le_max_left _ _).trans_lt h
    · linarith [le_max_right z.im (-(T 0))]
  obtain ⟨l, hl, hTl⟩ : ∃ k, T k < z.im ∧ ∀ x ∈ Icc c d, ‖F (verticalPoint x (T k))‖ ≤ B := by
    have eventually := (hInf.comp bot).eventually (eventually_gt_atTop (max (-z.im) (T 0)))
    obtain ⟨k, hneg, hlarge, hhorizontal⟩ :=
      ((eventually_le_atBot 0).and (eventually.and (bot.eventually hT))).exists
    have h0 := hMono hneg
    refine ⟨k, ?_, hhorizontal⟩
    change max (-z.im) (T 0) < |T k| at hlarge
    rcases lt_abs.mp hlarge with h | h
    · linarith [le_max_right (-z.im) (T 0)]
    · linarith [le_max_left (-z.im) (T 0)]
  have hlu := hl.trans hu
  have cl := Complex.closure_reProdIm (Ioo c d) (Ioo (T l) (T u))
  rw [closure_Ioo hcd.ne, closure_Ioo hlu.ne] at cl
  apply Complex.norm_le_of_forall_mem_frontier_norm_le ((Metric.isBounded_Ioo c d).reProdIm (Metric.isBounded_Ioo (T l) (T u)))
  · apply DifferentiableOn.diffContOnCl
    rw [cl]
    exact hF.mono fun w hw ↦ hw.1
  · intro w hw
    rw [Complex.frontier_reProdIm, frontier_Ioo hcd, frontier_Ioo hlu, closure_Ioo hcd.ne,
      closure_Ioo hlu.ne] at hw
    rcases hw with hw | hw
    · have him : w.im = T l ∨ w.im = T u := hw.2
      have hxy : verticalPoint w.re w.im = w := Complex.re_add_im w
      rcases him with him | him
      · rw [← hxy, him]
        exact hTl _ hw.1
      · rw [← hxy, him]
        exact hTu _ hw.1
    · exact hedge w hw.1
  · rw [cl]
    exact ⟨hz, hl.le, hu.le⟩

/-- Multiplication by a polynomial gives a globally bounded vertical trace. -/
private theorem weighted_trace_bound {Φ : ℂ → ℂ} {x C : ℝ} {n : ℕ}
    (hc : Continuous (fun y : ℝ ↦ Φ (verticalPoint x y)))
    (h : ∀ᶠ y : ℝ in atAbsInfty, ‖Φ (verticalPoint x y)‖ ≤ C / |y| ^ n) :
    ∃ B, ∀ y : ℝ, ‖(verticalPoint x y) ^ n * Φ (verticalPoint x y)‖ ≤ B := by
  apply globally_bounded_of_height_bound (Continuous.mul (by fun_prop) hc)
  have hy : ∀ᶠ y : ℝ in atAbsInfty, 1 ≤ |y| := tendsto_comap.eventually (eventually_ge_atTop 1)
  filter_upwards [h, hy] with y hyφ hy'
  exact pow_mul_bound_of_heightBound (show x ∈ Icc x x from ⟨le_rfl, le_rfl⟩) hy' hyφ

section CauchySelectedHeights

variable {Φ : ℂ → ℂ} {a a' a'' b'' b' b : ℝ}
  (ha₁ : a < a'') (ha₂ : a'' < a') (hab : a' < b') (hb₁ : b' < b'') (hb₂ : b'' < b)
  (hΦ : DifferentiableOn ℂ Φ (openStrip a b))
  (hLeft : UniformlySchwartzOnStrip Φ a a') (hRight : UniformlySchwartzOnStrip Φ b' b)
  (T : ℤ → ℝ) (hMono : StrictMono T)
  (hInf : Tendsto (fun k : ℤ ↦ |T k|) (comap (abs : ℤ → ℤ) atTop) atTop)
  (hHeight : ∀ M : ℕ, 1 ≤ M → ∃ C > (0 : ℝ),
    ∀ᶠ k : ℤ in atAbsInfty, ∀ σ ∈ Icc a'' b'',
      ‖Φ (verticalPoint σ (T k))‖ ≤ C / |T k| ^ M)

include ha₁ ha₂ hab hb₁ hb₂ hΦ hLeft hRight hMono hInf hHeight

/-- Paper: Corollary B.2.2.6, p. 734. Rapid decay along the chosen horizontal
lines and near both vertical edges implies uniform rapid decay on every closed substrip. -/
theorem uniformlySchwartzOnStrip_of_selectedHeights : UniformlySchwartzOnStrip Φ a b := by
  have hmid := ha₂.trans (hab.trans hb₁)
  refine ⟨ha₁.trans (hmid.trans hb₂), hΦ, ?_⟩
  intro ε hε _ n hn
  let l := min (a + ε) a''
  let r := max (b - ε) b''
  obtain ⟨L, hL, left⟩ := closedSubstrip_decay hLeft
    (show a < l from lt_min (by linarith) ha₁) (min_le_right _ _) ha₂ n hn
  obtain ⟨R, hR, right⟩ := closedSubstrip_decay hRight hb₁ (le_max_right _ _)
    (show r < b from max_lt (by linarith) hb₂) n hn
  let F (z : ℂ) := z ^ n * Φ z
  have hcont (x : ℝ) (hx : x ∈ Ioo a b) : Continuous (fun y : ℝ ↦ Φ (verticalPoint x y)) :=
    hΦ.continuousOn.comp_continuous (by fun_prop) fun y ↦ by simpa using hx
  obtain ⟨A, hA⟩ := weighted_trace_bound (hcont a'' ⟨ha₁, hmid.trans hb₂⟩)
    (left.mono fun y hy ↦ hy a'' ⟨min_le_right _ _, le_rfl⟩)
  obtain ⟨B, hB⟩ := weighted_trace_bound (hcont b'' ⟨ha₁.trans hmid, hb₂⟩)
    (right.mono fun y hy ↦ hy b'' ⟨le_rfl, le_max_right _ _⟩)
  obtain ⟨C, _, hC⟩ := hHeight n hn
  let H := (max |a''| |b''| + 1) ^ n * C
  let D := max (max A B) H
  have hbound (z : ℂ) (hz : z.re ∈ Icc a'' b'') : ‖F z‖ ≤ D := by
    apply norm_le_of_selected_rectangles hmid (F := F) _ _ T hMono.monotone hInf _ z hz
    · exact ((differentiable_id.pow n).differentiableOn.mul hΦ).mono (preimage_mono (Icc_subset_Ioo ha₁ hb₂))
    · intro w hw
      rw [← Complex.re_add_im w]
      rcases hw with hw | hw
      · rw [hw]
        exact (hA w.im).trans ((le_max_left A B).trans (le_max_left _ _))
      · rw [hw]
        exact (hB w.im).trans ((le_max_right A B).trans (le_max_left _ _))
    · filter_upwards [hC, hInf.eventually (eventually_ge_atTop 1)] with k hk hy x hx
      exact (pow_mul_bound_of_heightBound hx hy (hk x hx)).trans (le_max_right _ _)
  let M := max (max L R) D
  refine ⟨M, hL.trans_le ((le_max_left L R).trans (le_max_left _ _)), ?_⟩
  have hy : ∀ᶠ y : ℝ in atAbsInfty, 0 < |y| := tendsto_comap.eventually (eventually_gt_atTop 0)
  filter_upwards [left, right, hy] with y hly hry hy x hx
  by_cases hl : x ≤ a''
  · exact (hly x ⟨(min_le_left _ _).trans hx.1, hl⟩).trans
      (div_le_div_of_nonneg_right ((le_max_left L R).trans (le_max_left _ _)) (by positivity))
  by_cases hr : b'' ≤ x
  · exact (hry x ⟨hr, hx.2.trans (le_max_left _ _)⟩).trans
      (div_le_div_of_nonneg_right ((le_max_right L R).trans (le_max_left _ _)) (by positivity))
  have hz : (verticalPoint x y).re ∈ Icc a'' b'' := by simpa using And.intro (le_of_not_ge hl) (le_of_not_ge hr)
  have him : |y| ≤ ‖verticalPoint x y‖ := by simpa using Complex.abs_im_le_norm (verticalPoint x y)
  rw [le_div_iff₀ (pow_pos hy _), mul_comm]
  calc |y| ^ n * ‖Φ (verticalPoint x y)‖ ≤ ‖verticalPoint x y‖ ^ n * ‖Φ (verticalPoint x y)‖ := by gcongr
    _ = ‖F (verticalPoint x y)‖ := by simp only [F, norm_mul, norm_pow]
    _ ≤ M := (hbound _ hz).trans (le_max_right _ _)

/-- Paper: Corollary B.2.2.6, p. 734. With the two edge bounds and the
selected horizontal heights, the vertical Cauchy kernel is absolutely integrable
on each interior line off the real part of the evaluation point. -/
theorem cauchyKernel_verticalIntegrable_of_selectedHeights (σ : ℝ) (hσ : σ ∈ Ioo a b)
    (N : ℕ) (z : ℂ) (hz : z.re ≠ σ) :
    Complex.VerticalIntegrable (cauchyKernel Φ N z) σ := by
  exact cauchyKernel_verticalIntegrable_on_strip
    (uniformlySchwartzOnStrip_of_selectedHeights ha₁ ha₂ hab hb₁ hb₂ hΦ hLeft hRight T hMono hInf hHeight)
    σ hσ N z hz

variable (ε : ℝ) (hε : 0 < ε) (hWidth : a + ε < b - ε) (N : ℕ) (z : ℂ)

include hε hWidth

/-- Paper: Corollary B.2.2.6, p. 734. Rapid decay near both edges and
along the selected horizontal lines gives the Cauchy derivative formula inside. -/
theorem asymptoticCauchy_eq_iteratedDeriv_of_selectedHeights (hz : z.re ∈ Ioo (a + ε) (b - ε)) :
    normalizedCauchyIntegral Φ N (b - ε) z - normalizedCauchyIntegral Φ N (a + ε) z =
      iteratedDeriv N Φ z := by
  exact asymptoticCauchy_eq_iteratedDeriv
    (uniformlySchwartzOnStrip_of_selectedHeights ha₁ ha₂ hab hb₁ hb₂ hΦ hLeft hRight T hMono hInf hHeight)
    ε hε hWidth N z hz

/-- Paper: Corollary B.2.2.6, p. 734. Under the same edge and height
conditions, the difference of the normalized integrals vanishes outside. -/
theorem asymptoticCauchy_eq_zero_of_selectedHeights (hz : z.re ∉ Icc (a + ε) (b - ε)) :
    normalizedCauchyIntegral Φ N (b - ε) z - normalizedCauchyIntegral Φ N (a + ε) z =
      0 := by
  exact asymptoticCauchy_eq_zero
    (uniformlySchwartzOnStrip_of_selectedHeights ha₁ ha₂ hab hb₁ hb₂ hΦ hLeft hRight T hMono hInf hHeight)
    ε hε hWidth N z hz

end CauchySelectedHeights

section RelativeCauchy

attribute [local instance] uniformContinuousConstSMul_of_continuousConstSMul

open UniformSpace
open scoped TensorProduct

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  (m : G →ₜ* ℝ≥0ˣ)

local notation "Γ" => PontryaginDual m.toMonoidHom.ker
-- The transform in Appendix D returns the character factor first.
local notation "relativeTensor" I =>
  Completion (InductiveTensor (SchwartzBruhat Γ) (SchwartzBergman I))

/-- Paper: Theorem B.2.3.1, p. 735. The pure-tensor law determines the continuous
character-coordinate map of Theorem D.3.3.13 on the completion.
Deviation: The printed formula puts the scalar factor first. The Lean uses the
character-first order returned by `modulatedFourierMellin_tensor`. -/
theorem existsUnique_relativeCauchyRealization (hm : IsModulation m) (hsurj : Surjective m)
    (I : Set ℝ) (hI : IsOpen I) (hInt : I.OrdConnected) (hne : I.Nonempty) :
    ∃! j : (relativeTensor I) →L[ℂ] (Γ → SchwartzBergman I),
      ∀ (u : SchwartzBruhat Γ) (h : SchwartzBergman I) (χ : Γ),
        j (Completion.coe' (α := InductiveTensor (SchwartzBruhat Γ) (SchwartzBergman I))
          (u ⊗ₜ[ℂ] h)) χ = u χ • h := by
  let B := SchwartzBergman I
  let T := InductiveTensor (SchwartzBruhat Γ) B
  let : T2Space (SchwartzBruhat Γ) := schwartzBruhat_t2_of_stages
  let hB := schwartzBergman_frechet I hI hInt hne
  let : TopologicalSpace.MetrizableSpace B := hB.choose_spec.2.1
  let : CompleteSpace B := hB.choose_spec.2.2
  let ev (χ : Γ) : SchwartzBruhat Γ →ₗ[ℂ] ℂ :=
    (LinearMap.proj χ).comp
      ((schwartzBruhatSubmodule Γ).subtype.comp (SchwartzBruhat.toSubmodule Γ).toLinearMap)
  have hev (χ : Γ) : Continuous (ev χ) :=
    SchwartzBruhat.continuous_of_continuous_comp_ofStage (ev χ) fun a e ↦
      continuous_schwartzBruhatStage_eval a e χ
  let L (χ : Γ) : T →ₗ[ℂ] B :=
    TensorProduct.lift ((LinearMap.lsmul ℂ B).comp (ev χ))
  have hL (χ : Γ) : Continuous (L χ) := by
    refine (continuous_inductiveTensor_iff (L χ)).mpr ⟨fun u ↦ ?_, fun h ↦ ?_⟩
    · change Continuous (fun h : B ↦ ev χ u • h)
      exact continuous_const_smul _
    · change Continuous (fun u : SchwartzBruhat Γ ↦ ev χ u • h)
      exact (hev χ).smul continuous_const
  -- Extend each character coordinate to the completion.
  let F (χ : Γ) : T →L[ℂ] B := ⟨L χ, hL χ⟩
  let j := ContinuousLinearMap.pi (fun χ ↦ (F χ).fromCompletion)
  have hj (u : SchwartzBruhat Γ) (h : B) (χ : Γ) :
      j (Completion.coe' (α := T) (u ⊗ₜ[ℂ] h)) χ = u χ • h :=
    (F χ).fromCompletion_apply_coe (u ⊗ₜ[ℂ] h)
  refine ⟨j, hj, fun k hk ↦ ?_⟩
  -- Agreement on pure tensors gives agreement on the dense algebraic tensor product.
  let J : T →L[ℂ] Completion T := Completion.toComplL
  have hall : (k.comp J).toLinearMap = (j.comp J).toLinearMap :=
    TensorProduct.ext' fun u h ↦ funext fun χ ↦ (hk u h χ).trans (hj u h χ).symm
  exact ContinuousLinearMap.ext
    (Completion.ext' k.continuous j.continuous (LinearMap.congr_fun hall))

/-- Paper: Theorem B.2.3.1, p. 735. Evaluation in the character coordinates of
Theorem D.3.3.13, with the scalar strip functions' existing zero extension. -/
def relativeCauchyTensorValue (hm : IsModulation m) (hsurj : Surjective m)
    (I : Set ℝ) (hI : IsOpen I) (hInt : I.OrdConnected) (hne : I.Nonempty)
    (Φ : relativeTensor I) (s : ℂ) (χ : Γ) : ℂ :=
  let j := (existsUnique_relativeCauchyRealization m hm hsurj I hI hInt hne).exists.choose
  (j Φ χ).val s

/-- Paper: Theorem B.2.3.1, p. 735. At each completed tensor the evaluation
agrees with any coordinate map satisfying the pure-tensor law of Theorem D.3.3.13. -/
theorem relativeCauchyTensorValue_eq_realization (hm : IsModulation m) (hsurj : Surjective m)
    (I : Set ℝ) (hI : IsOpen I) (hInt : I.OrdConnected) (hne : I.Nonempty)
    (j : (relativeTensor I) →L[ℂ] (Γ → SchwartzBergman I))
    (hj : ∀ (u : SchwartzBruhat Γ) (h : SchwartzBergman I) (χ : Γ),
      j (Completion.coe' (α := InductiveTensor (SchwartzBruhat Γ) (SchwartzBergman I))
        (u ⊗ₜ[ℂ] h)) χ = u χ • h)
    (Φ : relativeTensor I) (s : ℂ) (χ : Γ) :
    relativeCauchyTensorValue m hm hsurj I hI hInt hne Φ s χ = (j Φ χ).val s := by
  let H := existsUnique_relativeCauchyRealization m hm hsurj I hI hInt hne
  exact congrArg (fun q : (relativeTensor I) →L[ℂ] (Γ → SchwartzBergman I) ↦ (q Φ χ).val s)
    (H.unique H.exists.choose_spec hj)

/-- Paper: Theorem B.2.3.1, p. 735. On a pure tensor, the character value
is the product of the scalar strip value and the character profile. -/
theorem relativeCauchyTensorValue_tmul (hm : IsModulation m) (hsurj : Surjective m)
    (I : Set ℝ) (hI : IsOpen I) (hInt : I.OrdConnected) (hne : I.Nonempty)
    (h : SchwartzBergman I) (u : SchwartzBruhat Γ) (s : ℂ) (_hs : s.re ∈ I) (χ : Γ) :
    relativeCauchyTensorValue m hm hsurj I hI hInt hne
      (Completion.coe' (α := InductiveTensor (SchwartzBruhat Γ) (SchwartzBergman I)) (u ⊗ₜ[ℂ] h))
      s χ = h.val s * u χ := by
  have hv :=
    (existsUnique_relativeCauchyRealization m hm hsurj I hI hInt hne).exists.choose_spec u h χ
  exact (congrArg (fun b : SchwartzBergman I ↦ b.val s) hv).trans (mul_comm _ _)

/-- The largest Bruhat stage of a finitely generated discrete group gives lattice
and finite coordinates for its Schwartz–Bruhat space. -/
private theorem characterStage_wordLength_latticeCoordinates
    {A ι : Type*} [CommGroup A] [TopologicalSpace A] [DiscreteTopology A]
    [Finite ι] (S : Group.Generators A ι) :
    ∃ (r : ℕ) (F : Type) (_ : AddCommGroup F) (_ : Fintype F)
      (tF : TopologicalSpace F) (_ : @DiscreteTopology F tF)
      (c : A ≃* Multiplicative (ElementaryLieGroup 0 0 r F))
      (J : ElementarySchwartz 0 0 r F ≃L[ℂ] SchwartzBruhat A),
      ∀ f x, J f x = f (c x).toAdd := by
  classical
  let H : Subgroup A := ⊤
  let i : A ≃ₜ* H :=
    ⟨Subgroup.topEquiv.symm, continuous_id.subtype_mk _, continuous_subtype_val⟩
  have hgen : IsCompactlyGeneratedGroup A := by
    refine ⟨insert 1 (range S.val), ?_, ((finite_range S.val).insert 1).isCompact, ?_⟩
    · rw [nhds_discrete]
      exact mem_insert _ _
    · exact top_unique (S.closure_eq_top ▸ Subgroup.closure_mono (subset_insert _ _))
  let a : BruhatStructuralPair A :=
    ⟨(H, OrderDual.toDual ⊥), isOpen_univ, isCompactlyGeneratedGroup_of_continuousMulEquiv i hgen,
      isBruhatGoodSubgroup_bot_iff.mpr (isLocallyEuclidean_of_discrete A), bot_le⟩
  have ha (b : BruhatStructuralPair A) : b ≤ a := by
    change b.val.1 ≤ ⊤ ∧ (⊥ : Subgroup A) ≤ OrderDual.ofDual b.val.2
    exact ⟨le_top, bot_le⟩
  let p := (QuotientGroup.mk' _ : H →* a.quotient).comp i.toMulEquiv.toMonoidHom
  have hp : IsOpenQuotientMap p :=
    QuotientGroup.isOpenQuotientMap_mk.comp i.toHomeomorph.isOpenQuotientMap
  have hinj : Injective p := by
    apply (MonoidHom.ker_eq_bot_iff p).mp
    apply le_antisymm _ bot_le
    intro x hx
    exact (a.quotient_mk_eq_one (i x)).mp hx
  let q := (MulEquiv.ofBijective p ⟨hinj, hp.surjective⟩).toContinuousMulEquiv
    (fun _ ↦ hp.isQuotientMap.isOpen_preimage)
  obtain ⟨e⟩ := a.elementary
  let c := q.trans e.equiv
  have hdim (n : ℕ) (hs : Subsingleton (Fin n → ℝ)) : n = 0 := by
    by_contra hn
    let j : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
    exact zero_ne_one (congrFun (@Subsingleton.elim _ hs 0 1) j : (0 : ℝ) = 1)
  have hm : e.realDim = 0 := by
    apply hdim
    constructor
    intro x y
    let f (u : EuclideanSpace ℝ (Fin e.realDim)) : A :=
      c.symm (Multiplicative.ofAdd (u, 0, 0, 0))
    have hf : Continuous f :=
      c.symm.continuous.comp (continuous_id.prodMk continuous_const)
    have h := c.symm.injective (hf.isConst_of_preconnectedSpace
      (WithLp.toLp 2 x) (WithLp.toLp 2 y))
    exact congrArg (fun v ↦ v.toAdd.1.ofLp) h
  have hn : e.torusDim = 0 := by
    by_contra h
    let j : Fin e.torusDim := ⟨0, Nat.pos_of_ne_zero h⟩
    let f (u : AddCircle (1 : ℝ)) : A :=
      c.symm (Multiplicative.ofAdd (0, fun _ ↦ u, 0, 0))
    have hf : Continuous f := c.symm.continuous.comp
      (continuous_const.prodMk ((continuous_pi fun _ ↦ continuous_id).prodMk continuous_const))
    have h' := c.symm.injective (hf.isConst_of_preconnectedSpace 0 (↑(1 / 2 : ℝ)))
    have hz : (0 : AddCircle (1 : ℝ)) = ↑(1 / 2 : ℝ) :=
      congrArg (fun v ↦ v.toAdd.2.1 j) h'
    exact (by norm_num : (1 / 2 : ℝ) ≠ 0)
      ((AddCircle.coe_eq_zero_iff_of_mem_Ico (p := (1 : ℝ)) (by norm_num)).mp hz.symm)
  have hcount : Countable A := S.wordProd_surjective.countable
  have : SecondCountableTopology A := inferInstance
  let J : SchwartzBruhatStage e →ₗ[ℂ] SchwartzBruhat A := SchwartzBruhat.ofStage a e
  have hJ : Topology.IsEmbedding J := schwartzBruhatStage_isEmbedding a e
  have hs : Surjective J := by
    intro f
    let u := SchwartzBruhat.toSubmodule A f
    obtain ⟨b, e', s, hs⟩ := (mem_schwartzBruhatSubmodule_iff u.val).mp u.property
    obtain ⟨T, hT, _⟩ := schwartzBruhatStage_transition (ha b) e' e
    refine ⟨T s, SchwartzBruhat.ext fun x ↦ ?_⟩
    rw [show J (T s) x = schwartzBruhatStageRealization a e (T s) x from rfl, hT, hs]
    rfl
  let B := ContinuousLinearEquiv.ofIsHomeomorph (LinearEquiv.ofBijective J ⟨hJ.injective, hs⟩)
    (isHomeomorph_iff_isEmbedding_surjective.mpr ⟨hJ, hs⟩)
  have hB (f : SchwartzBruhatStage e) (x : A) : B f x = f (c x).toAdd := by
    change SchwartzBruhat.ofStage a e f x = _
    rw [SchwartzBruhat.ofStage_apply, schwartzBruhatStageRealization_apply,
      dite_eq_left (Subgroup.mem_top x)]
    rfl
  cases e with
  | @mk m n r F hF hFin tF hDisc w =>
    change m = 0 at hm
    change n = 0 at hn
    subst m
    subst n
    exact ⟨r, F, hF, hFin, tF, hDisc, c.toMulEquiv, B, hB⟩

/-- Applying a homomorphism to a shortest word bounds the norm of its image
by the word length times a uniform bound for the generator images. -/
private theorem characterStage_wordLength_norm_le
    {A ι E : Type*} [Group A] [NormedAddCommGroup E] [Finite ι]
    (S : Group.Generators A ι) (v : A →* Multiplicative E) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x, ‖(v x).toAdd‖ ≤ C * (S.wordLength x : ℝ) := by
  classical
  let := Fintype.ofFinite ι
  let C : ℝ := 1 + ∑ i, ‖(v (S.val i)).toAdd‖
  have hC : 1 ≤ C := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  have hgen (i : ι) : ‖(v (S.val i)).toAdd‖ ≤ C :=
    (Finset.single_le_sum (fun i _ ↦ norm_nonneg (v (S.val i)).toAdd) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left zero_le_one)
  have hword (w : List (ι × Bool)) : ‖(v (S.wordProd w)).toAdd‖ ≤ C * (w.length : ℝ) := by
    induction w with
    | nil => simp
    | cons b w ih =>
      rcases b with ⟨i, b⟩
      rw [S.wordProd_cons, map_mul, List.length_cons, Nat.cast_add,
        Nat.cast_one, mul_add, mul_one]
      change ‖(v (cond b (S.val i) (S.val i)⁻¹)).toAdd + (v (S.wordProd w)).toAdd‖ ≤
        C * (w.length : ℝ) + C
      rw [add_comm (C * (w.length : ℝ)) C]
      refine (norm_add_le _ _).trans (add_le_add ?_ ih)
      cases b <;> simpa using hgen i
  refine ⟨C, hC, fun x ↦ ?_⟩
  obtain ⟨w, hw, rfl⟩ := S.exists_isGeodesic x
  rw [hw.eq]
  exact hword w

/-- The word length of the element in lattice coordinates is bounded by the
lengths of the coordinate generators and of the finite factor. -/
private theorem characterStage_wordLength_le_norm
    {A ι : Type*} [CommGroup A] {r : ℕ} {F : Type*} [AddCommGroup F] [Fintype F]
    (S : Group.Generators A ι) (c : A ≃* Multiplicative (ElementaryLieGroup 0 0 r F)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x,
      1 + (S.wordLength x : ℝ) ≤
        C * (1 + ‖(WithLp.toLp 2 (fun k ↦ ((c x).toAdd.2.2.1 k : ℝ)) :
          EuclideanSpace ℝ (Fin r))‖) := by
  classical
  let g (k : Fin r) : A := c.symm (Multiplicative.ofAdd (0, 0, Pi.single k 1, 0))
  let h (b : F) : A := c.symm (Multiplicative.ofAdd (0, 0, 0, b))
  let L (x : A) : ℝ := S.wordLength x
  let _ := S.groupNorm.toNormedCommGroup
  have hzpow (x : A) (z : ℤ) : L (x ^ z) ≤ |(z : ℝ)| * L x := by
    change ‖x ^ z‖ ≤ |(z : ℝ)| * ‖x‖
    simpa only [Int.norm_eq_abs] using norm_zpow_le_mul_norm z x
  let B : ℝ := ∑ b, L (h b)
  let D : ℝ := ∑ k, L (g k)
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hD : 0 ≤ D := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  refine ⟨1 + B + D, by linarith, fun x ↦ ?_⟩
  let a := (c x).toAdd.2.2.1
  let b := (c x).toAdd.2.2.2
  let v : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 fun k ↦ (a k : ℝ)
  have hexp : (∏ k, g k ^ a k) * h b = x := by
    apply c.injective
    simp only [map_mul, map_prod, map_zpow, g, h, MulEquiv.apply_symm_apply]
    have hsum : (∑ k, a k • (0, 0, Pi.single k 1, 0) :
        ElementaryLieGroup 0 0 r F) = (0, 0, a, 0) := by
      refine Prod.ext (Subsingleton.elim _ _) (Prod.ext (Subsingleton.elim _ _) (Prod.ext ?_ ?_))
      · simp only [Prod.snd_sum, Prod.fst_sum, Prod.smul_snd, Prod.smul_fst]
        funext j
        simp [Finset.sum_apply, Pi.single_apply]
      · simp [Prod.snd_sum]
    apply Multiplicative.toAdd.injective
    change (∏ k, Multiplicative.ofAdd (0, 0, Pi.single k 1, 0) ^ a k).toAdd +
      (0, 0, 0, b) = (c x).toAdd
    rw [toAdd_prod]
    simp only [toAdd_zpow, toAdd_ofAdd, hsum]
    exact Prod.ext (Subsingleton.elim _ _) (Prod.ext (Subsingleton.elim _ _)
      (Prod.ext (add_zero a) (zero_add b)))
  have hg : L (∏ k, g k ^ a k) ≤ ‖v‖ * D := by
    change ‖∏ k, g k ^ a k‖ ≤ _
    refine (norm_prod_le Finset.univ (fun k ↦ g k ^ a k)).trans ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ ↦ (hzpow _ _).trans
      (mul_le_mul_of_nonneg_right (by simpa [v, Real.norm_eq_abs] using PiLp.norm_apply_le v k)
        (Nat.cast_nonneg _))
  have hb : L (h b) ≤ B :=
    Finset.single_le_sum (fun b _ ↦ Nat.cast_nonneg (S.wordLength (h b))) (Finset.mem_univ b)
  have hx : L x ≤ ‖v‖ * D + B := by
    rw [← hexp]
    change ‖(∏ k, g k ^ a k) * h b‖ ≤ _
    exact (norm_mul_le' (∏ k, g k ^ a k) (h b)).trans (add_le_add hg hb)
  change 1 + L x ≤ (1 + B + D) * (1 + ‖v‖)
  nlinarith only [hx, hD, mul_nonneg (show 0 ≤ 1 + B by linarith) (norm_nonneg v)]

/-- The existing elementary seminorms in discrete coordinates are suprema
of powers of the lattice norm, with a constant coming from the real factor. -/
private theorem characterStage_wordLength_latticeSeminorms
    {A : Type*} [CommGroup A] [TopologicalSpace A]
    {r : ℕ} {F : Type} [AddCommGroup F] [Fintype F] [TopologicalSpace F] [DiscreteTopology F]
    (c : A ≃* Multiplicative (ElementaryLieGroup 0 0 r F))
    (J : ElementarySchwartz 0 0 r F ≃L[ℂ] SchwartzBruhat A)
    (hJ : ∀ f x, J f x = f (c x).toAdd) :
    ∃ q : (ℕ × ℕ × (Fin 0 → ℕ) × (Fin 0 → ℕ)) → Seminorm ℂ (SchwartzBruhat A),
      WithSeminorms q ∧ ∀ i u,
      IsLUB (range fun x : A ↦ (1 + (0 : ℝ) ^ i.1) *
        (1 + ‖(WithLp.toLp 2 (fun k ↦ ((c x).toAdd.2.2.1 k : ℝ)) :
          EuclideanSpace ℝ (Fin r))‖ ^ i.2.1) * ‖u x‖) (q i u) := by
  obtain ⟨q, hq, hval⟩ := elementarySchwartz_withSeminorms_P1 (m := 0) (n := 0) (r := r) (F := F)
  let Q := SeminormFamily.comp q J.symm.toLinearMap
  have hQ : WithSeminorms Q := J.symm.toHomeomorph.isInducing.withSeminorms hq
  refine ⟨Q, hQ, fun i u ↦ ?_⟩
  let w (x : A) : ℝ := (1 + (0 : ℝ) ^ i.1) *
    (1 + ‖(WithLp.toLp 2 (fun k ↦ ((c x).toAdd.2.2.1 k : ℝ)) :
      EuclideanSpace ℝ (Fin r))‖ ^ i.2.1) * ‖u x‖
  have hw (x : A) : 0 ≤ w x := by dsimp [w]; positivity
  have he (x : A) : J.symm u (c x).toAdd = u x := by
    rw [← hJ, J.apply_symm_apply]
  have hcover (xt : EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin 0))
      (g : ElementaryLieGroup 0 0 r F) : elementaryCover xt g.2.2.1 g.2.2.2 = g :=
    Prod.ext (Subsingleton.elim _ _) (Prod.ext (Subsingleton.elim _ _) rfl)
  have hnorm (xt : EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin 0)) : ‖xt.1‖ = 0 := by
    rw [Subsingleton.elim xt.1 0, norm_zero]
  have hsup : ENNReal.ofReal (Q i u) = ⨆ x : A, ENNReal.ofReal (w x) := by
    change ENNReal.ofReal (q i (J.symm u)) = _
    rw [hval, Subsingleton.elim i.2.2.1 0, Subsingleton.elim i.2.2.2 0]
    simp only [hnorm, elementaryPartial_zero]
    refine le_antisymm (iSup_le fun xt ↦ iSup_le fun a ↦ iSup_le fun b ↦ ?_)
      (iSup_le fun x ↦ ?_)
    · let g : ElementaryLieGroup 0 0 r F := (0, 0, a, b)
      let x := c.symm (Multiplicative.ofAdd g)
      have hx : (c x).toAdd = g := congrArg Multiplicative.toAdd (c.apply_symm_apply _)
      have hxu : J.symm u (elementaryCover xt a b) = u x := by
        change J.symm u (elementaryCover xt g.2.2.1 g.2.2.2) = u x
        rw [hcover, ← hx, he]
      refine le_iSup_of_le x ?_
      simp only [w, hx, g, hxu]
      exact le_rfl
    · refine le_iSup_of_le 0 (le_iSup_of_le (c x).toAdd.2.2.1 (le_iSup_of_le (c x).toAdd.2.2.2 ?_))
      rw [hcover, he]
  change IsLUB (range w) (Q i u)
  refine ⟨?_, ?_⟩
  · rintro _ ⟨x, rfl⟩
    apply (ENNReal.ofReal_le_ofReal_iff (apply_nonneg _ _)).mp
    rw [hsup]
    exact le_iSup (fun x : A ↦ ENNReal.ofReal (w x)) x
  · intro M hM
    have hM0 : 0 ≤ M := (hw 1).trans (hM (mem_range_self 1))
    apply (ENNReal.ofReal_le_ofReal_iff hM0).mp
    rw [hsup]
    exact iSup_le fun x ↦ ENNReal.ofReal_le_ofReal (hM (mem_range_self x))

/-- Paper: §B.2.3, p. 735. A finite generating family on the discrete group A
gives the word-length seminorms defining its existing Schwartz–Bruhat topology. -/
theorem exists_characterStage_wordLength_seminorms
    {A ι : Type*} [CommGroup A] [TopologicalSpace A] [DiscreteTopology A]
    [Finite ι] (S : Group.Generators A ι) :
    ∃ p : ℕ → Seminorm ℂ (SchwartzBruhat A), WithSeminorms p ∧
      ∀ (j : ℕ) (u : SchwartzBruhat A),
        IsLUB (range fun χ : A ↦ (1 + (S.wordLength χ : ℝ)) ^ j * ‖u χ‖) (p j u) := by
  classical
  obtain ⟨r, F, _, _, _, _, c, J, hJ⟩ := characterStage_wordLength_latticeCoordinates S
  obtain ⟨q, hq, hqval⟩ := characterStage_wordLength_latticeSeminorms c J hJ
  let v : A →* Multiplicative (EuclideanSpace ℝ (Fin r)) :=
    { toFun := fun x ↦ Multiplicative.ofAdd (WithLp.toLp 2 fun k ↦ ((c x).toAdd.2.2.1 k : ℝ))
      map_one' := by ext k; simp
      map_mul' := fun x y ↦ by
        rw [map_mul]
        apply Multiplicative.toAdd.injective
        ext k
        exact Int.cast_add _ _ }
  let d (x : A) : ℝ := ‖(v x).toAdd‖
  let L (x : A) : ℝ := S.wordLength x
  let W (j : ℕ) (x : A) : ℝ := (1 + L x) ^ j
  let V (i : ℕ × ℕ × (Fin 0 → ℕ) × (Fin 0 → ℕ)) (x : A) : ℝ :=
    (1 + (0 : ℝ) ^ i.1) * (1 + d x ^ i.2.1)
  obtain ⟨C, hC, hC'⟩ := characterStage_wordLength_le_norm S c
  obtain ⟨D, hD, hD'⟩ := characterStage_wordLength_norm_le S v
  let index (j : ℕ) : ℕ × ℕ × (Fin 0 → ℕ) × (Fin 0 → ℕ) := (1, j, 0, 0)
  have hW (j : ℕ) (x : A) : W j x ≤ (C ^ j * 2 ^ (j - 1)) * V (index j) x := by
    change (1 + L x) ^ j ≤ _
    calc
      _ ≤ (C * (1 + d x)) ^ j := pow_le_pow_left₀ (by positivity) (hC' x) _
      _ = C ^ j * (1 + d x) ^ j := mul_pow _ _ _
      _ ≤ C ^ j * (2 ^ (j - 1) * (1 ^ j + d x ^ j)) :=
        mul_le_mul_of_nonneg_left (add_pow_le zero_le_one (norm_nonneg _) j)
          (pow_nonneg (zero_le_one.trans hC) _)
      _ = _ := by simp [V, index, mul_assoc]
  have hV (i : ℕ × ℕ × (Fin 0 → ℕ) × (Fin 0 → ℕ)) (x : A) :
      V i x ≤ (4 * D ^ i.2.1) * W i.2.1 x := by
    have hzero : (0 : ℝ) ^ i.1 ≤ 1 := pow_le_one₀ le_rfl (by norm_num)
    have hdx : 1 + d x ≤ D * (1 + L x) := by
      rw [mul_add, mul_one]
      exact add_le_add hD (hD' x)
    calc
      _ ≤ 2 * (1 + d x ^ i.2.1) :=
        mul_le_mul_of_nonneg_right (by linarith only [hzero]) (by dsimp [d]; positivity)
      _ ≤ 2 * (2 * (1 + d x) ^ i.2.1) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        simpa only [one_pow] using pow_add_pow_le' (n := i.2.1) zero_le_one (norm_nonneg (v x).toAdd)
      _ ≤ 2 * (2 * (D * (1 + L x)) ^ i.2.1) := by gcongr
      _ = _ := by rw [mul_pow]; dsimp [W]; ring
  let t (j : ℕ) (x : A) : Seminorm ℂ (SchwartzBruhat A) :=
    (Real.toNNReal (W j x)) •
      (normSeminorm ℂ ℂ).comp ((LinearMap.proj x).comp
        ((schwartzBruhatSubmodule A).subtype.comp (SchwartzBruhat.toSubmodule A).toLinearMap))
  have ht (j : ℕ) (x : A) (u : SchwartzBruhat A) : t j x u = W j x * ‖u x‖ := by
    change (↑(Real.toNNReal (W j x)) : ℝ) * ‖u x‖ = _
    rw [Real.coe_toNNReal _ (by dsimp [W, L]; positivity)]
  let Cj (j : ℕ) := Real.toNNReal (C ^ j * 2 ^ (j - 1))
  have hdom (j : ℕ) (x : A) : t j x ≤ Cj j • q (index j) := by
    intro u
    change t j x u ≤ (Cj j : ℝ) * q (index j) u
    rw [ht, Real.coe_toNNReal _ (by positivity)]
    calc
      _ ≤ (C ^ j * 2 ^ (j - 1)) * (V (index j) x * ‖u x‖) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hW j x) (norm_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_left ((hqval (index j) u).1 (mem_range_self x))
        (by positivity)
  have hbd (j : ℕ) : BddAbove (range (t j)) := ⟨Cj j • q (index j), by
    rintro _ ⟨x, rfl⟩
    exact hdom j x⟩
  let p (j : ℕ) := ⨆ x, t j x
  have hpval (j : ℕ) (u : SchwartzBruhat A) :
      IsLUB (range fun x : A ↦ W j x * ‖u x‖) (p j u) := by
    have hbu : BddAbove (range fun x : A ↦ W j x * ‖u x‖) := ⟨(Cj j • q (index j)) u, by
      rintro _ ⟨x, rfl⟩
      exact (ht j x u).ge.trans (hdom j x u)⟩
    change IsLUB _ ((⨆ x, t j x) u)
    rw [Seminorm.iSup_apply (hbd j)]
    exact (congrArg iSup (funext fun x ↦ ht j x u)).symm ▸ isLUB_ciSup hbu
  refine ⟨p, hq.congr ?_ ?_, hpval⟩
  · intro j
    refine ⟨{index j}, Cj j, ?_⟩
    rw [Finset.sup_singleton]
    exact ciSup_le (hdom j)
  · intro i
    let K := 4 * D ^ i.2.1
    refine ⟨{i.2.1}, K.toNNReal, ?_⟩
    rw [Finset.sup_singleton]
    intro u
    change q i u ≤ (↑K.toNNReal : ℝ) * p i.2.1 u
    rw [Real.coe_toNNReal _ (by positivity)]
    apply (hqval i u).2
    rintro _ ⟨x, rfl⟩
    change V i x * ‖u x‖ ≤ K * p i.2.1 u
    calc
      _ ≤ K * (W i.2.1 x * ‖u x‖) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hV i x) (norm_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_left ((hpval i.2.1 u).1 (mem_range_self x))
        (by positivity)

/-- A finite generating set enlarged by the identity is a compact generating
neighborhood in a discrete group. -/
private theorem characterStage_zeroExtension_compactlyGenerated
    {A : Type*} [Group A] [TopologicalSpace A] [DiscreteTopology A] [Group.FG A] :
    IsCompactlyGeneratedGroup A := by
  obtain ⟨U, hU, hfin⟩ := Group.fg_iff.mp (inferInstance : Group.FG A)
  refine ⟨insert 1 U, (isOpen_discrete _).mem_nhds (mem_insert _ _), (hfin.insert _).isCompact,
    top_unique (hU ▸ Subgroup.closure_mono (subset_insert _ _))⟩

/-- If a structural pair contains every other stage, its inclusion covers the
whole Schwartz–Bruhat space. -/
private theorem characterStage_zeroExtension_surjective
    {A : Type*} [CommGroup A] [TopologicalSpace A] [DiscreteTopology A]
    (b : BruhatStructuralPair A) (d : ElementaryLCAPresentation b.quotient)
    (hmax : ∀ c, c ≤ b) :
    Surjective (schwartzBruhatStageCLM b d) := by
  intro f
  obtain ⟨c, g, s, hs⟩ := (mem_schwartzBruhatSubmodule_iff (f : A → ℂ)).mp
    (SchwartzBruhat.toSubmodule A f).property
  obtain ⟨j, hj, _⟩ := schwartzBruhatStage_transition (hmax c) g d
  exact ⟨j s, SchwartzBruhat.coe_injective ((hj s).trans hs)⟩

/-- The structural pair with trivial kernel realizes the Schwartz space of a
finitely generated discrete subgroup as a closed stage of the ambient space. -/
private theorem characterStage_zeroExtension_of_discrete
    {A : Type*} [CommGroup A] [TopologicalSpace A] [DiscreteTopology A]
    (Λ : Subgroup A) (hΛ : Λ.FG) :
    ∃ i : SchwartzBruhat Λ →L[ℂ] SchwartzBruhat A, Topology.IsClosedEmbedding i ∧
      ∀ f : SchwartzBruhat Λ, (∀ χ : Λ, i f (χ : A) = f χ) ∧ ∀ χ ∉ Λ, i f χ = 0 := by
  classical
  let : Group.FG Λ := (Group.fg_iff_subgroup_fg Λ).mpr hΛ
  let t : (⊤ : Subgroup Λ) ≃* Λ := Subgroup.topEquiv
  let : Group.FG (⊤ : Subgroup Λ) := Group.fg_of_surjective (f := t.symm.toMonoidHom) t.symm.surjective
  let a : BruhatStructuralPair A :=
    ⟨(Λ, OrderDual.toDual ⊥), isOpen_discrete _, characterStage_zeroExtension_compactlyGenerated,
      isBruhatGoodSubgroup_bot_iff.mpr (isLocallyEuclidean_of_discrete A), bot_le⟩
  let b : BruhatStructuralPair Λ :=
    ⟨(⊤, OrderDual.toDual ⊥), isOpen_univ, characterStage_zeroExtension_compactlyGenerated,
      isBruhatGoodSubgroup_bot_iff.mpr (isLocallyEuclidean_of_discrete Λ), bot_le⟩
  obtain ⟨e⟩ := a.elementary
  -- Use the same elementary coordinates for the two quotients.
  let q : b.quotient ≃* a.quotient :=
    QuotientGroup.congr _ _ t (by
      change ((⊤ : Subgroup Λ).subtype.ker).map t.toMonoidHom = Λ.subtype.ker
      rw [Subgroup.ker_subtype, Subgroup.ker_subtype, Subgroup.map_bot])
  let : DiscreteTopology a.quotient := QuotientGroup.discreteTopology (isOpen_discrete _)
  let : DiscreteTopology b.quotient := QuotientGroup.discreteTopology (isOpen_discrete _)
  let q' : b.quotient ≃ₜ* a.quotient := ⟨q, continuous_of_discreteTopology, continuous_of_discreteTopology⟩
  let d : ElementaryLCAPresentation b.quotient := { e with equiv := q'.trans e.equiv }
  have hχ (s : SchwartzBruhatStage e) (χ : Λ) :
      schwartzBruhatStageRealization a e s (χ : A) = schwartzBruhatStageRealization b d s χ := by
    have ha := (schwartzBruhatStageRealization_apply a e s (χ : A)).trans
      (dite_eq_left (show (χ : A) ∈ a.val.1 from χ.property))
    have hb := (schwartzBruhatStageRealization_apply b d s χ).trans
      (dite_eq_left (show χ ∈ b.val.1 from Subgroup.mem_top χ))
    exact ha.trans hb.symm
  let ja := schwartzBruhatStageCLM a e
  let jb := schwartzBruhatStageCLM b d
  obtain ⟨ra, hra, _⟩ := schwartzBruhatStage_average_retraction a e
  obtain ⟨rb, hrb, _⟩ := schwartzBruhatStage_average_retraction b d
  have hsurj : Surjective jb := characterStage_zeroExtension_surjective b d fun c ↦
    ⟨(show c.val.1 ≤ (⊤ : Subgroup Λ) from le_top),
      (show (⊥ : Subgroup Λ) ≤ OrderDual.ofDual c.val.2 from bot_le)⟩
  have hrb' : LeftInverse rb jb := hrb
  have hb (f : SchwartzBruhat Λ) : jb (rb f) = f := hrb'.rightInverse_of_surjective hsurj f
  let i := ja.comp rb
  let r := jb.comp ra
  have hri : LeftInverse r i := by
    intro f
    change jb (ra (schwartzBruhatStageInclusion a e (rb f))) = f
    rw [hra, hb]
  let : T2Space (SchwartzBruhat A) := schwartzBruhat_t2_of_stages
  refine ⟨i, hri.isClosedEmbedding r.continuous i.continuous, fun f ↦ ⟨?_, ?_⟩⟩
  · intro χ
    calc
      i f (χ : A) = jb (rb f) χ := hχ (rb f) χ
      _ = f χ := congrArg (fun g : SchwartzBruhat Λ ↦ g χ) (hb f)
  · intro χ hχ
    change schwartzBruhatStageRealization a e (rb f) χ = 0
    exact (schwartzBruhatStageRealization_apply a e (rb f) χ).trans
      (dite_eq_right (show χ ∉ a.val.1 from hχ))

/-- Paper: §B.2.3, p. 735. The inclusion of a finitely generated character
subgroup's stage in the full Schwartz space extends its elements by zero. -/
theorem exists_characterStage_zeroExtension (hm : IsModulation m) (hsurj : Surjective m)
    (Λ : Subgroup Γ) (hΛ : Λ.FG) :
    ∃ i : SchwartzBruhat Λ →L[ℂ] SchwartzBruhat Γ, Topology.IsClosedEmbedding i ∧
      ∀ f : SchwartzBruhat Λ, (∀ χ : Λ, i f (χ : Γ) = f χ) ∧ ∀ χ ∉ Λ, i f χ = 0 := by
  -- Properness makes the kernel compact, so its dual is discrete.
  let : CompactSpace m.toMonoidHom.ker := isCompact_iff_compactSpace.mp hm.isCompact_ker
  exact characterStage_zeroExtension_of_discrete Λ hΛ

/-- Paper: Theorem B.2.3.1, p. 735. Every continuous seminorm of the
character stage has rapid height decay on every closed finite substrip of I.
The word-length seminorms generate the stage topology. -/
def CharacterStageStripDecay {Γ' : Type*} [CommGroup Γ'] [TopologicalSpace Γ']
    (Λ : Subgroup Γ') (I : Set ℝ) (F : ℂ → SchwartzBruhat Λ) : Prop :=
  ∀ c d : ℝ, c ≤ d → Icc c d ⊆ I → ∀ (p : Seminorm ℂ (SchwartzBruhat Λ)), Continuous p →
    ∀ M : ℕ, ∃ C : ℝ, ∀ σ ∈ Icc c d, ∀ y : ℝ,
      (1 + |y|) ^ M * p (F (verticalPoint σ y)) ≤ C

/-- Evaluation on a vertical line is continuous in the Bergman topology. -/
private theorem exists_relativeCauchy_characterStage_scalarEvaluation
    (I : Set ℝ) (hI : IsOpen I) (hInt : I.OrdConnected) (hne : I.Nonempty)
    (s : ℂ) (hs : s.re ∈ I) :
    ∃ L : SchwartzBergman I →L[ℂ] ℂ, ∀ f, L f = f.val s := by
  obtain ⟨T, hT, hEmb⟩ := schwartzBergman_schwartzLine_topology I hI hInt hne
  let a : I := ⟨s.re, hs⟩
  let L : SchwartzBergman I →ₗ[ℂ] ℂ := (LinearMap.proj s).comp (schwartzBergmanSubmodule I).subtype
  have hL (f : SchwartzBergman I) : T f a s.im = L f := by
    change T f a s.im = f.val s
    simpa only [a, weightedVerticalTrace, pow_zero, one_mul, Complex.re_add_im] using hT f a s.im
  let ev := (BoundedContinuousFunction.evalCLM ℂ s.im).comp
    (SchwartzMap.toBoundedContinuousFunctionCLM ℂ ℝ ℂ)
  exact ⟨⟨L, (ev.continuous.comp ((continuous_apply a).comp hEmb.continuous)).congr hL⟩, fun _ ↦ rfl⟩

/-- Contract finite tensors against a continuous scalar functional, then extend
the contraction to the completion using completeness of the remaining factor. -/
private theorem exists_relativeCauchy_characterStage_contractions
    {A B ι : Type*}
    [AddCommGroup A] [Module ℂ A] [UniformSpace A] [IsUniformAddGroup A]
    [PolynormableSpace ℂ A] [T2Space A] [CompleteSpace A] [ContinuousSMul ℂ A]
    [AddCommGroup B] [Module ℂ B] [UniformSpace B] [IsUniformAddGroup B]
    [PolynormableSpace ℂ B] [T2Space B] [CompleteSpace B] [ContinuousSMul ℂ B]
    (e : ι → B →L[ℂ] ℂ) :
    ∃ (U : ι → Completion (InductiveTensor A B) →L[ℂ] A)
      (V : (A →L[ℂ] ℂ) → Completion (InductiveTensor A B) →L[ℂ] B),
      (∀ p a b, V p (Completion.coe' (α := InductiveTensor A B) (a ⊗ₜ[ℂ] b)) = p a • b) ∧
      ∀ i p x, p (U i x) = e i (V p x) := by
  let X := InductiveTensor A B
  let U (i : ι) : X →L[ℂ] A := ⟨
    TensorProduct.lift (((LinearMap.lsmul ℂ A).comp (e i).toLinearMap).flip),
    (continuous_inductiveTensor_iff _).mpr
      ⟨fun a ↦ (e i).continuous.smul continuous_const, fun b ↦ continuous_const_smul (e i b)⟩⟩
  let V (p : A →L[ℂ] ℂ) : X →L[ℂ] B := ⟨
    TensorProduct.lift ((LinearMap.lsmul ℂ B).comp p.toLinearMap),
    (continuous_inductiveTensor_iff _).mpr
      ⟨fun a ↦ continuous_const_smul (p a), fun b ↦ p.continuous.smul continuous_const⟩⟩
  refine ⟨fun i ↦ (U i).fromCompletion, fun p ↦ (V p).fromCompletion,
    fun p _ _ ↦ (V p).fromCompletion_apply_coe _,
    fun i p x ↦ ?_⟩
  have he : (p.comp (U i)).toLinearMap = ((e i).comp (V p)).toLinearMap := by
    apply TensorProduct.ext'
    intro a b
    change p (e i b • a) = e i (p a • b)
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]
  apply Completion.induction_on
    (p := fun x ↦ p ((U i).fromCompletion x) = e i ((V p).fromCompletion x)) x
    (isClosed_eq (p.continuous.comp (U i).fromCompletion.continuous)
      ((e i).continuous.comp (V p).fromCompletion.continuous))
  intro z
  rw [(U i).fromCompletion_apply_coe, (V p).fromCompletion_apply_coe]
  exact LinearMap.congr_fun he z

/-- The defining scalar Bergman bounds imply bounds with the height weight. -/
private theorem exists_relativeCauchy_characterStage_scalarDecay
    {I : Set ℝ} (f : SchwartzBergman I) {c d : ℝ}
    (hcd : c ≤ d) (hsub : Icc c d ⊆ I) (M : ℕ) :
    ∃ C : ℝ, ∀ s : ℂ, s.re ∈ Icc c d → (1 + |s.im|) ^ M * ‖f.val s‖ ≤ C := by
  obtain ⟨A, hA⟩ := f.property.2.2 c d hcd hsub 0
  obtain ⟨B, hB⟩ := f.property.2.2 c d hcd hsub M
  refine ⟨2 ^ M * max A B, fun s hs ↦ ?_⟩
  have hzero : ‖f.val s‖ ≤ A := by
    simpa only [pow_zero, one_mul] using hA ⟨s, hs, rfl⟩
  have hpow : ‖s‖ ^ M * ‖f.val s‖ ≤ B := by
    simpa only [norm_mul, norm_pow] using hB ⟨s, hs, rfl⟩
  have him := Complex.abs_im_le_norm s
  by_cases hn : ‖s‖ ≤ 1
  · calc
      _ ≤ 2 ^ M * ‖f.val s‖ := by
        gcongr
        linarith
      _ ≤ _ := by gcongr; exact hzero.trans (le_max_left _ _)
  · calc
      _ ≤ (2 * ‖s‖) ^ M * ‖f.val s‖ := by
        gcongr
        linarith
      _ = 2 ^ M * (‖s‖ ^ M * ‖f.val s‖) := by rw [mul_pow, mul_assoc]
      _ ≤ _ := by gcongr; exact hpow.trans (le_max_right _ _)

/-- A structural stage on a discrete group is supported in a finitely
generated subgroup, and restriction to that subgroup is continuous. -/
private theorem exists_relativeCauchy_characterStage_restrict
    {A : Type*} [CommGroup A] [TopologicalSpace A] [DiscreteTopology A]
    (a : BruhatStructuralPair A) (e : ElementaryLCAPresentation a.quotient) :
    a.val.1.FG ∧ ∃ L : SchwartzBruhatStage e →L[ℂ] SchwartzBruhat a.val.1,
      (∀ f (χ : a.val.1), L f χ = schwartzBruhatStageCLM a e f (χ : A)) ∧
      ∀ f (χ : A), χ ∉ a.val.1 → schwartzBruhatStageCLM a e f χ = 0 := by
  classical
  let H := a.val.1
  let N := (OrderDual.ofDual a.val.2).comap H.subtype
  let : DiscreteTopology H := DiscreteTopology.of_continuous_injective continuous_subtype_val Subtype.val_injective
  obtain ⟨S, hS, hcompact, hgen⟩ := a.property.2.1
  have hfg : Group.FG H := Group.fg_iff.mpr ⟨S, hgen, isCompact_iff_finite.mp hcompact⟩
  refine ⟨(Group.fg_iff_subgroup_fg H).mp hfg, ?_⟩
  have hN : IsCompact (N : Set H) := by
    apply isCompact_iff_finite.mpr
    exact (isCompact_iff_finite.mp (compact_bruhat_kernel a)).preimage Subtype.val_injective.injOn
  have hgood : IsBruhatGoodSubgroup N := by
    let : CompactSpace (lcaAnnihilator N) :=
      isCompact_iff_compactSpace.mp (isCompact_lcaAnnihilator N (isOpen_discrete _))
    exact ⟨isClosed_discrete _, isOpen_lcaAnnihilator N hN, isCompactlyGeneratedGroup_of_compact⟩
  let top : H ≃* (⊤ : Subgroup H) := Subgroup.topEquiv.symm
  have htop : IsCompactlyGeneratedGroup (⊤ : Subgroup H) := by
    refine ⟨top.toMonoidHom '' S, (isOpen_discrete _).mem_nhds ?_,
      hcompact.image continuous_of_discreteTopology, ?_⟩
    · exact ⟨1, mem_of_mem_nhds hS, map_one top⟩
    · rw [← MonoidHom.map_closure, hgen]
      exact Subgroup.map_top_of_surjective _ top.surjective
  let b : BruhatStructuralPair H :=
    ⟨(⊤, OrderDual.toDual N), isOpen_univ, htop, hgood, le_top⟩
  have hmap : (N.comap (⊤ : Subgroup H).subtype).map Subgroup.topEquiv.toMonoidHom = N :=
    Subgroup.map_comap_eq_self_of_surjective Subgroup.topEquiv.surjective N
  let q₀ : b.quotient ≃* a.quotient :=
    QuotientGroup.congr _ _ Subgroup.topEquiv hmap
  let : DiscreteTopology b.quotient := QuotientGroup.discreteTopology (isOpen_discrete _)
  let : DiscreteTopology a.quotient := QuotientGroup.discreteTopology (isOpen_discrete _)
  let q : b.quotient ≃ₜ* a.quotient :=
    ⟨q₀, continuous_of_discreteTopology, continuous_of_discreteTopology⟩
  let e' : ElementaryLCAPresentation b.quotient := { e with equiv := q.trans e.equiv }
  refine ⟨schwartzBruhatStageCLM b e', ?_, ?_⟩
  · intro f χ
    change (show SchwartzBruhat H from schwartzBruhatStageInclusion b e' f) χ =
      (show SchwartzBruhat A from schwartzBruhatStageInclusion a e f) (χ : A)
    have hb : (χ : H) ∈ (⊤ : Subgroup H) := Subgroup.mem_top _
    have hq : q (QuotientGroup.mk ⟨χ, hb⟩) = QuotientGroup.mk χ := rfl
    calc
      _ = f (e'.equiv (QuotientGroup.mk ⟨χ, hb⟩)).toAdd :=
        (schwartzBruhatStageRealization_apply b e' f χ).trans (dite_eq_left hb)
      _ = f (e.equiv (QuotientGroup.mk χ)).toAdd :=
        congrArg (fun w : a.quotient ↦ f (e.equiv w).toAdd) hq
      _ = _ := ((schwartzBruhatStageRealization_apply a e f χ).trans
        (dite_eq_left χ.property)).symm
  · intro f χ hχ
    exact (schwartzBruhatStageRealization_apply a e f χ).trans (dite_eq_right hχ)

/-- Evaluation on the full character space is continuous by the continuity of
its restriction to every structural stage. -/
private theorem exists_relativeCauchy_characterStage_characterEvaluation
    {A : Type*} [CommGroup A] [TopologicalSpace A] :
    ∃ ev : A → StrongDual ℂ (SchwartzBruhat A), ∀ χ u, ev χ u = u χ := by
  let ev (χ : A) : SchwartzBruhat A →ₗ[ℂ] ℂ :=
    ((LinearMap.proj χ : (A → ℂ) →ₗ[ℂ] ℂ).comp (schwartzBruhatSubmodule A).subtype).comp
      (SchwartzBruhat.toSubmodule A).toLinearMap
  exact ⟨fun χ ↦ ⟨ev χ, SchwartzBruhat.continuous_of_continuous_comp_ofStage (ev χ)
    (fun a e ↦ continuous_schwartzBruhatStage_eval a e χ)⟩, fun _ _ ↦ rfl⟩

open Bornology in
/-- A map whose scalar contractions belong to the Bergman space has bounded
weighted images on every closed substrip. -/
private theorem exists_relativeCauchy_characterStage_weightedBounded
    {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [T2Space E] [PolynormableSpace ℂ E] {I : Set ℝ} (F : ℂ → E)
    (hF : ∀ p : StrongDual ℂ E, ∃ f : SchwartzBergman I,
      ∀ s : ℂ, s.re ∈ I → p (F s) = f.val s)
    (c d : ℝ) (hcd : c ≤ d) (hsub : Icc c d ⊆ I) (M : ℕ) :
    IsVonNBounded ℂ ((fun s : ℂ ↦ (((1 + |s.im|) ^ M : ℝ) : ℂ) • F s) ''
      (Complex.re ⁻¹' Icc c d)) := by
  apply (isVonNBounded_iff_dual_image _).mpr
  intro p
  obtain ⟨f, hf⟩ := hF p
  obtain ⟨C, hC⟩ := exists_relativeCauchy_characterStage_scalarDecay f hcd hsub M
  refine isBounded_iff_forall_norm_le.mpr ⟨C, ?_⟩
  rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
  rw [map_smul, smul_eq_mul, norm_mul, hf s (hsub hs), Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  exact hC s hs

open Bornology in
/-- Boundedness on one closed substrip puts its image in a structural stage.
The scalar identity theorem extends the corresponding projection identity to the
whole strip. -/
private theorem exists_relativeCauchy_characterStage_localize
    {A : Type*} [CommGroup A] [TopologicalSpace A] [DiscreteTopology A]
    [SecondCountableTopology A] {I : Set ℝ} (hI : IsOpen I) (hInt : I.OrdConnected)
    (hne : I.Nonempty) (F : ℂ → SchwartzBruhat A)
    (hF : ∀ p : StrongDual ℂ (SchwartzBruhat A), ∃ f : SchwartzBergman I,
      ∀ s : ℂ, s.re ∈ I → p (F s) = f.val s) :
    ∃ (Λ : Subgroup A) (_ : Λ.FG) (H : ℂ → SchwartzBruhat Λ),
      DifferentiableOn ℂ H (Complex.re ⁻¹' I) ∧ CharacterStageStripDecay Λ I H ∧
      ∀ s : ℂ, s.re ∈ I → (∀ χ : Λ, H s χ = F s χ) ∧ ∀ χ ∉ Λ, F s χ = 0 := by
  have hOpen : IsOpen (Complex.re ⁻¹' I) := hI.preimage Complex.continuous_re
  have hconv : Convex ℝ (Complex.re ⁻¹' I) := hInt.convex.linear_preimage Complex.reCLM.toLinearMap
  obtain ⟨x, hx⟩ := hne
  have hx' : (x : ℂ) ∈ Complex.re ⁻¹' I := by simpa only [mem_preimage, Complex.ofReal_re]
  have hconn := hconv.isConnected ⟨_, hx'⟩
  have hweak (p : StrongDual ℂ (SchwartzBruhat A)) :
      DifferentiableOn ℂ (p ∘ F) (Complex.re ⁻¹' I) := by
    obtain ⟨f, hf⟩ := hF p
    exact f.property.2.1.congr fun s hs ↦ hf s hs
  obtain ⟨c, d, hcd, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hI.mem_nhds hx)
  obtain ⟨l, hcl, hlx⟩ := exists_between hcd.1
  obtain ⟨r, hxr, hrd⟩ := exists_between hcd.2
  have hlr := hlx.trans hxr
  have hclosed : Icc l r ⊆ I := (Icc_subset_Ioo hcl hrd).trans hsub
  let : T2Space (SchwartzBruhat A) := schwartzBruhat_t2
  have hb : IsVonNBounded ℂ (F '' (Complex.re ⁻¹' Icc l r)) := by
    simpa only [pow_zero, Complex.ofReal_one, one_smul] using
      exists_relativeCauchy_characterStage_weightedBounded F hF l r hlr.le hclosed 0
  obtain ⟨a, e, C, _, hC⟩ := schwartzBruhat_bounded_image_stage hb
  obtain ⟨R, hR, _⟩ := schwartzBruhatStage_average_retraction a e
  obtain ⟨hfg, L, hL, hzero⟩ := exists_relativeCauchy_characterStage_restrict a e
  obtain ⟨ev, hev⟩ := exists_relativeCauchy_characterStage_characterEvaluation (A := A)
  let P := (schwartzBruhatStageCLM a e).comp R
  have hfix (s : ℂ) (hs : s.re ∈ Icc l r) : P (F s) = F s := by
    have hmem : F s ∈ (fun u ↦ schwartzBruhatStageInclusion a e u) '' C := by
      exact hC.symm ▸ mem_image_of_mem F hs
    obtain ⟨u, _, hu⟩ := hmem
    change schwartzBruhatStageCLM a e u = F s at hu
    rw [← hu]
    exact congrArg (schwartzBruhatStageCLM a e) (hR u)
  have hproj (s : ℂ) (hs : s.re ∈ I) : P (F s) = F s := by
    apply SchwartzBruhat.ext
    intro χ
    have heq : (ev χ ∘ P ∘ F) =ᶠ[𝓝 (x : ℂ)] (ev χ ∘ F) := by
      have ho := (isOpen_Ioo.preimage Complex.continuous_re).mem_nhds
        (show (x : ℂ) ∈ Complex.re ⁻¹' Ioo l r from by
          simpa only [mem_preimage, Complex.ofReal_re] using (show x ∈ Ioo l r from ⟨hlx, hxr⟩))
      filter_upwards [ho] with z hz
      exact congrArg (ev χ) (hfix z (Ioo_subset_Icc_self hz))
    have h := (hweak ((ev χ).comp P)).analyticOnNhd hOpen
    have h' := (hweak (ev χ)).analyticOnNhd hOpen
    have hEq := h.eqOn_of_preconnected_of_eventuallyEq h' hconn.isPreconnected hx' heq hs
    change ev χ (P (F s)) = ev χ (F s) at hEq
    simpa only [hev] using hEq
  let T := L.comp R
  let H := T ∘ F
  refine ⟨a.val.1, hfg, H, ?_, ?_, ?_⟩
  · let : T2Space (SchwartzBruhat a.val.1) := schwartzBruhat_t2_of_stages
    let : CompleteSpace (SchwartzBruhat a.val.1) := schwartzBruhat_complete
    let : ContinuousSMul ℂ (SchwartzBruhat a.val.1) :=
      (SchwartzBruhat.withSeminorms a.val.1).continuousSMul
    let : @QuasiCompleteSpace ℂ (SchwartzBruhat a.val.1) _
        (IsTopologicalAddGroup.rightUniformSpace _) _ _ := by
      rw [IsUniformAddGroup.rightUniformSpace_eq (G := SchwartzBruhat a.val.1)]
      infer_instance
    exact WeaklyHolomorphicOn.vectorHolomorphicOn hOpen hconn H fun p ↦ hweak (p.comp T)
  · intro c d hcd hsub p hp M
    have hb := (exists_relativeCauchy_characterStage_weightedBounded F hF c d hcd hsub M).image T
    have hbound := (WithSeminorms.isVonNBounded_iff_seminorm_bddAbove
      (PolynormableSpace.withSeminorms ℂ (SchwartzBruhat a.val.1))).mp hb ⟨p, hp⟩
    obtain ⟨C, hC⟩ := hbound
    refine ⟨C, fun σ hσ y ↦ ?_⟩
    have hz : verticalPoint σ y ∈ Complex.re ⁻¹' Icc c d := by
      simpa only [mem_preimage, verticalPoint_re] using hσ
    have hh := hC (mem_image_of_mem p (mem_image_of_mem T
      (mem_image_of_mem (fun s : ℂ ↦ (((1 + |s.im|) ^ M : ℝ) : ℂ) • F s) hz)))
    change p (T (_ • F (verticalPoint σ y))) ≤ C at hh
    rw [map_smul, map_smul_eq_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hh
    simpa only [H, Function.comp_apply, verticalPoint_im] using hh
  · intro s hs
    exact ⟨fun χ ↦ (hL (R (F s)) χ).trans (congrArg (fun f : SchwartzBruhat A ↦ f χ) (hproj s hs)),
      fun χ hχ ↦ (congrArg (fun f : SchwartzBruhat A ↦ f χ) (hproj s hs)).symm.trans
        (hzero (R (F s)) χ hχ)⟩

/-- Strip evaluation of a completed tensor takes values in the full character
space, with every continuous scalar contraction represented by a Bergman function. -/
private theorem exists_relativeCauchy_characterStage_ambient
    (hm : IsModulation m) (hsurj : Surjective m)
    (I : Set ℝ) (hI : IsOpen I) (hInt : I.OrdConnected) (hne : I.Nonempty)
    (Φ : relativeTensor I) :
    ∃ F : ℂ → SchwartzBruhat Γ,
      (∀ p : StrongDual ℂ (SchwartzBruhat Γ), ∃ f : SchwartzBergman I,
        ∀ s : ℂ, s.re ∈ I → p (F s) = f.val s) ∧
      ∀ s : ℂ, s.re ∈ I → ∀ χ : Γ,
        F s χ = relativeCauchyTensorValue m hm hsurj I hI hInt hne Φ s χ := by
  classical
  let A := SchwartzBruhat Γ
  let B := SchwartzBergman I
  let : CompactSpace m.toMonoidHom.ker := isCompact_iff_compactSpace.mp hm.isCompact_ker
  let : T2Space A := schwartzBruhat_t2_of_stages
  let : CompleteSpace A := schwartzBruhat_complete
  let : ContinuousSMul ℂ A := (SchwartzBruhat.withSeminorms Γ).continuousSMul
  have hB := schwartzBergman_frechet I hI hInt hne
  have hcomplete := hB.2.2.2
  rw [IsUniformAddGroup.rightUniformSpace_eq (G := SchwartzBergman I)] at hcomplete
  let : CompleteSpace B := hcomplete
  obtain ⟨S, _, hS⟩ := schwartzBergman_schwartzLine_topology I hI hInt hne
  let : T2Space B := hS.t2Space
  let Ω := Complex.re ⁻¹' I
  choose E hE using (fun s : Ω ↦
    exists_relativeCauchy_characterStage_scalarEvaluation I hI hInt hne s s.property)
  obtain ⟨U, V, hV, hcomm⟩ := exists_relativeCauchy_characterStage_contractions (A := A) E
  let F (s : ℂ) : A := if hs : s.re ∈ I then U ⟨s, hs⟩ Φ else 0
  have hf (p : StrongDual ℂ A) (s : ℂ) (hs : s.re ∈ I) : p (F s) = (V p Φ).val s := by
    exact (congrArg p (dite_eq_left hs)).trans ((hcomm ⟨s, hs⟩ p Φ).trans (hE ⟨s, hs⟩ _))
  refine ⟨F, fun p ↦ ⟨V p Φ, hf p⟩, ?_⟩
  obtain ⟨ev, hev⟩ := exists_relativeCauchy_characterStage_characterEvaluation (A := Γ)
  let j : (relativeTensor I) →L[ℂ] (Γ → SchwartzBergman I) :=
    ContinuousLinearMap.pi (fun χ : Γ ↦ V (ev χ))
  have hj (u : A) (h : B) (χ : Γ) :
      j (Completion.coe' (α := InductiveTensor A B) (u ⊗ₜ[ℂ] h)) χ = u χ • h :=
    (hV (ev χ) u h).trans (congrArg (· • h) (hev χ u))
  intro s hs χ
  exact (hev χ _).symm.trans ((hf (ev χ) s hs).trans
    (relativeCauchyTensorValue_eq_realization m hm hsurj I hI hInt hne j hj Φ s χ).symm)

/-- Paper: Theorem B.2.3.1, p. 735. The tensor has a holomorphic realization
with rapid strip decay in one finitely generated character subgroup. Its
extension by zero gives the tensor values at every character. -/
theorem exists_relativeCauchy_characterStage (hm : IsModulation m) (hsurj : Surjective m)
    (I : Set ℝ) (hI : IsOpen I) (hInt : I.OrdConnected) (hne : I.Nonempty)
    (Φ : relativeTensor I) :
    ∃ (Λ : Subgroup Γ) (_ : Λ.FG) (F : ℂ → SchwartzBruhat Λ),
      DifferentiableOn ℂ F (Complex.re ⁻¹' I) ∧ CharacterStageStripDecay Λ I F ∧
      ∀ s : ℂ, s.re ∈ I →
        (∀ χ : Λ, F s χ = relativeCauchyTensorValue m hm hsurj I hI hInt hne Φ s χ) ∧
        ∀ χ ∉ Λ, relativeCauchyTensorValue m hm hsurj I hI hInt hne Φ s χ = 0 := by
  let : CompactSpace m.toMonoidHom.ker := isCompact_iff_compactSpace.mp hm.isCompact_ker
  let : SecondCountableTopology m.toMonoidHom.ker := TopologicalSpace.Subtype.secondCountableTopology _
  let : SecondCountableTopology Circle :=
    inferInstanceAs (SecondCountableTopology (Metric.sphere (0 : ℂ) 1))
  let : SecondCountableTopology Γ :=
    (ContinuousMonoidHom.isEmbedding_toContinuousMap m.toMonoidHom.ker Circle).secondCountableTopology
  obtain ⟨F, hF, hval⟩ := exists_relativeCauchy_characterStage_ambient m hm hsurj I hI hInt hne Φ
  obtain ⟨Λ, hΛ, H, hH, hd, h⟩ := exists_relativeCauchy_characterStage_localize hI hInt hne F hF
  exact ⟨Λ, hΛ, H, hH, hd, fun s hs ↦
    ⟨fun χ ↦ ((h s hs).1 χ).trans (hval s hs χ),
      fun χ hχ ↦ (hval s hs χ).symm.trans ((h s hs).2 χ hχ)⟩⟩

/-- The zero extension of the derivative satisfies the strip's holomorphy and decay conditions. -/
private theorem relativeCauchy_tensor_derivative_mem (I : Set ℝ) (hI : IsOpen I)
    (hInt : I.OrdConnected) (f : SchwartzBergman I) :
    (Complex.re ⁻¹' I).indicator (deriv f.val) ∈ schwartzBergmanSubmodule I := by
  have hU := hI.preimage Complex.continuous_re
  refine ⟨fun z hz ↦ indicator_of_notMem hz _, ?_, ?_⟩
  · exact (f.property.2.1.deriv hU).congr (fun z hz ↦ indicator_of_mem hz _)
  · intro a b hab hsub k
    have ha := hsub (show a ∈ Icc a b from ⟨le_rfl, hab⟩)
    have hb := hsub (show b ∈ Icc a b from ⟨hab, le_rfl⟩)
    obtain ⟨l, _, hal, hl⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hI.mem_nhds ha)
    obtain ⟨_, r, hbr, hr⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hI.mem_nhds hb)
    obtain ⟨u, hlu, hua⟩ := exists_between hal.1
    obtain ⟨v, hbv, hvr⟩ := exists_between hbr.2
    have hu : u ∈ I := hl ⟨hlu, hua.trans hal.2⟩
    have hv : v ∈ I := hr ⟨hbr.1.trans hbv, hvr⟩
    have huv := hInt.out hu hv
    obtain ⟨c, huc, hca⟩ := exists_between hua
    obtain ⟨d, hbd, hdv⟩ := exists_between hbv
    obtain ⟨M, hM⟩ := verticalStrip_weighted_iteratedDeriv_bounded u v
      (hua.trans (hab.trans_lt hbv)) f.val
      (f.property.2.1.mono (preimage_mono (Ioo_subset_Icc_self.trans huv))) k
      (fun c d huc hcd hdv ↦
        (f.property.2.2 c d hcd.le ((Icc_subset_Icc huc.le hdv.le).trans huv) k).mono
          (image_mono (preimage_mono Ioo_subset_Icc_self)))
      1 c d huc (hca.trans (hab.trans_lt hbd)) hdv
    refine ⟨M, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    have hz' : z.re ∈ Icc a b := hz
    change ‖z ^ k * (Complex.re ⁻¹' I).indicator (deriv f.val) z‖ ≤ M
    rw [indicator_of_mem (show z ∈ Complex.re ⁻¹' I from hsub hz')]
    have hz'' : z ∈ Complex.re ⁻¹' Ioo c d := ⟨hca.trans_le hz'.1, hz'.2.trans_lt hbd⟩
    simpa only [iteratedDeriv_one] using hM (mem_image_of_mem _ hz'')

/-- Vertical Schwartz restriction makes strip differentiation continuous. -/
private theorem relativeCauchy_tensor_derivative_scalar (I : Set ℝ) (hI : IsOpen I)
    (hInt : I.OrdConnected) (hne : I.Nonempty) :
    ∃ d : SchwartzBergman I →L[ℂ] SchwartzBergman I,
      ∀ (f : SchwartzBergman I) (z : ℂ), z.re ∈ I → (d f).val z = deriv f.val z := by
  let U := Complex.re ⁻¹' I
  have hU : IsOpen U := hI.preimage Complex.continuous_re
  let d (f : SchwartzBergman I) : SchwartzBergman I :=
    ⟨U.indicator (deriv f.val), relativeCauchy_tensor_derivative_mem I hI hInt f⟩
  have hd (f : SchwartzBergman I) (z : ℂ) (hz : z.re ∈ I) :
      (d f).val z = deriv f.val z := indicator_of_mem (show z ∈ U from hz) _
  let L : SchwartzBergman I →ₗ[ℂ] SchwartzBergman I :=
    { toFun := d
      map_add' := by
        intro f g
        apply Subtype.ext
        funext z
        change U.indicator (deriv (f.val + g.val)) z =
          U.indicator (deriv f.val) z + U.indicator (deriv g.val) z
        by_cases hz : z ∈ U
        · simp only [indicator_of_mem hz]
          exact deriv_add (f.property.2.1.differentiableAt (hU.mem_nhds hz))
            (g.property.2.1.differentiableAt (hU.mem_nhds hz))
        · simp only [indicator_of_notMem hz, add_zero]
      map_smul' := by
        intro c f
        apply Subtype.ext
        funext z
        change U.indicator (deriv (c • f.val)) z = c • U.indicator (deriv f.val) z
        by_cases hz : z ∈ U
        · simp only [indicator_of_mem hz, deriv_const_smul_field]
        · simp only [indicator_of_notMem hz, smul_zero] }
  obtain ⟨T, hT, hEmb⟩ := schwartzBergman_schwartzLine_topology I hI hInt hne
  have htrace (f : SchwartzBergman I) (a : I) (x : ℝ) :
      T f a x = f.val (verticalPoint a x) := by
    simpa only [weightedVerticalTrace, pow_zero, one_mul] using hT f a x
  refine ⟨⟨L, hEmb.isInducing.continuous_iff.mpr (continuous_pi fun a ↦ ?_)⟩, hd⟩
  have hline (f : SchwartzBergman I) :
      T (d f) a = (-Complex.I) • SchwartzMap.derivCLM ℂ ℂ (T f a) := by
    ext x
    have hz : verticalPoint a x ∈ U := by
      change (verticalPoint a x).re ∈ I
      simpa only [Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im,
        neg_zero, add_zero] using a.property
    have hcomplex : HasDerivAt (fun w : ℂ ↦ (a.val : ℂ) + w * Complex.I)
        Complex.I (x : ℂ) := by
      simpa only [id_eq, one_mul] using
        (((hasDerivAt_id (x : ℂ)).mul_const Complex.I).const_add (a.val : ℂ))
    have hf := (f.property.2.1.differentiableAt (hU.mem_nhds hz)).hasDerivAt
    have hreal : HasDerivAt (fun y : ℝ ↦ f.val (verticalPoint a y))
        (deriv f.val (verticalPoint a x) * Complex.I) x :=
      (hf.comp (x : ℂ) hcomplex).comp_ofReal
    have hval : (T f a : ℝ → ℂ) = fun y ↦ f.val (verticalPoint a y) := funext (htrace f a)
    change T (d f) a x = (-Complex.I) • (SchwartzMap.derivCLM ℂ ℂ (T f a)) x
    rw [SchwartzMap.derivCLM_apply, hval, hreal.deriv, htrace, hd f _ hz]
    change deriv f.val (verticalPoint a x) =
      (-Complex.I) * (deriv f.val (verticalPoint a x) * Complex.I)
    rw [mul_comm (deriv f.val (verticalPoint a x)) Complex.I, ← mul_assoc,
      neg_mul, Complex.I_mul_I, neg_neg, one_mul]
  change Continuous (fun f ↦ T (d f) a)
  simp only [hline]
  exact ((SchwartzMap.derivCLM ℂ ℂ).continuous.comp
    ((continuous_apply a).comp hEmb.continuous)).const_smul (-Complex.I)

/-- Tensoring scalar differentiation with the identity intertwines character coordinates. -/
private theorem relativeCauchy_tensor_derivative_coordinate {X Y ι : Type*}
    [AddCommGroup X] [Module ℂ X] [TopologicalSpace X] [PolynormableSpace ℂ X] [T2Space X]
    [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y] [PolynormableSpace ℂ Y] [T2Space Y]
    (d : Y →L[ℂ] Y) (j : Completion (InductiveTensor X Y) →L[ℂ] (ι → Y))
    (c : X → ι → ℂ)
    (hj : ∀ x y i, j (Completion.coe' (α := InductiveTensor X Y) (x ⊗ₜ[ℂ] y)) i = c x i • y) :
    ∃ D : Completion (InductiveTensor X Y) →L[ℂ] Completion (InductiveTensor X Y),
      ∀ Φ i, j (D Φ) i = d (j Φ i) := by
  let e := ContinuousLinearMap.id ℂ X
  let L : InductiveTensor X Y →L[ℂ] InductiveTensor X Y :=
    ⟨inductiveTensorMap e.toLinearMap d.toLinearMap, inductiveTensorMap_continuous e d⟩
  let D := L.completion
  refine ⟨D, fun Φ χ ↦ ?_⟩
  let A := (ContinuousLinearMap.proj (R := ℂ) χ).comp j
  let E := A.comp D
  let F := d.comp A
  let J : InductiveTensor X Y →L[ℂ] Completion (InductiveTensor X Y) :=
    Completion.toComplL
  have hpure : (E.comp J).toLinearMap = (F.comp J).toLinearMap := by
    apply TensorProduct.ext'
    intro u h
    let t : InductiveTensor X Y := u ⊗ₜ[ℂ] h
    let t' : InductiveTensor X Y := u ⊗ₜ[ℂ] (d h)
    have hcoe := L.completion_apply_coe t
    have hmap : L t = t' := inductiveTensorMap_tmul e d u h
    change j (D (Completion.coe' t)) χ = d (j (Completion.coe' t) χ)
    calc
      _ = j (Completion.coe' (L t)) χ :=
        congrArg (fun v : Completion (InductiveTensor X Y) ↦ j v χ) hcoe
      _ = j (Completion.coe' t') χ := by rw [hmap]
      _ = c u χ • d h := hj u (d h) χ
      _ = d (j (Completion.coe' t) χ) := ((congrArg d (hj u h χ)).trans (map_smul d _ _)).symm
  exact Completion.induction_on (p := fun Φ ↦ E Φ = F Φ) Φ
    (isClosed_eq E.continuous F.continuous) (fun t ↦ LinearMap.congr_fun hpure t)

/-- A first-derivative operator gives every higher derivative on the same open set. -/
private theorem relativeCauchy_tensor_derivative_iterate {V ι : Type*}
    [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    (value : V → ℂ → ι → ℂ) {U : Set ℂ} (hU : IsOpen U)
    (D₁ : V →L[ℂ] V)
    (hD₁ : ∀ v z, z ∈ U → ∀ i, value (D₁ v) z i = deriv (fun w ↦ value v w i) z)
    (N : ℕ) :
    ∃ D : V →L[ℂ] V, ∀ v z, z ∈ U →
      ∀ i, value (D v) z i = iteratedDeriv N (fun w ↦ value v w i) z := by
  induction N with
  | zero =>
    exact ⟨ContinuousLinearMap.id ℂ V, fun v z _ i ↦ by simp only [
      ContinuousLinearMap.id_apply, iteratedDeriv_zero]⟩
  | succ N ih =>
    obtain ⟨D, hD⟩ := ih
    refine ⟨D₁.comp D, fun v z hz i ↦ ?_⟩
    rw [ContinuousLinearMap.comp_apply, hD₁ (D v) z hz i, iteratedDeriv_succ]
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [hU.mem_nhds hz] with w hw
    exact hD v w hw i

/-- Paper: Theorem B.2.3.1, p. 735. Differentiation in the strip variable acts
continuously and linearly on the completed tensor and differentiates each character slice. -/
theorem exists_relativeCauchy_tensor_derivative (hm : IsModulation m) (hsurj : Surjective m)
    (I : Set ℝ) (hI : IsOpen I) (hInt : I.OrdConnected) (hne : I.Nonempty)
    (N : ℕ) :
    ∃ D : (relativeTensor I) →L[ℂ] relativeTensor I,
      ∀ (Φ : relativeTensor I) (z : ℂ), z.re ∈ I → ∀ χ : Γ,
        relativeCauchyTensorValue m hm hsurj I hI hInt hne (D Φ) z χ =
          iteratedDeriv N (fun s ↦ relativeCauchyTensorValue m hm hsurj I hI hInt hne Φ s χ) z := by
  refine (relativeCauchy_tensor_derivative_scalar I hI hInt hne).elim fun d hd ↦ ?_
  let H := existsUnique_relativeCauchyRealization m hm hsurj I hI hInt hne
  let j := H.exists.choose
  refine (schwartzBergman_schwartzLine_topology I hI hInt hne).elim fun _ h ↦ ?_
  have hEmb := h.2
  let : T2Space (SchwartzBergman I) := hEmb.t2Space
  let : T2Space (SchwartzBruhat Γ) := schwartzBruhat_eval_t2
  have hcoord := relativeCauchy_tensor_derivative_coordinate
    (X := SchwartzBruhat Γ) (Y := SchwartzBergman I) d j (fun u χ ↦ u χ)
  refine (hcoord H.exists.choose_spec).elim fun D₁ hD₁ ↦ ?_
  have hderiv (Φ : relativeTensor I) (z : ℂ) (hz : z.re ∈ I) (χ : Γ) :
      relativeCauchyTensorValue m hm hsurj I hI hInt hne (D₁ Φ) z χ =
        deriv (fun s ↦ relativeCauchyTensorValue m hm hsurj I hI hInt hne Φ s χ) z := by
    change (j (D₁ Φ) χ).val z = deriv (j Φ χ).val z
    rw [hD₁ Φ χ, hd _ z hz]
  exact relativeCauchy_tensor_derivative_iterate
    (relativeCauchyTensorValue m hm hsurj I hI hInt hne)
    (hI.preimage Complex.continuous_re) D₁ hderiv N

variable {Λ : Subgroup (PontryaginDual m.toMonoidHom.ker)} (F : ℂ → SchwartzBruhat Λ)

/-- Paper: Theorem B.2.3.1, p. 735. J is the normalized upward-line integral
in the character stage. It converges absolutely in every continuous seminorm.
The real parameter y absorbs the factor i in ds. -/
def HasCharacterCauchyIntegral {Γ' : Type*} [CommGroup Γ'] [TopologicalSpace Γ']
    {Λ' : Subgroup Γ'} (f : ℂ → SchwartzBruhat Λ') (N : ℕ) (c : ℝ) (z : ℂ)
    (J : SchwartzBruhat Λ') : Prop :=
  let K (y : ℝ) := ((Nat.factorial N : ℂ) /
    (2 * Real.pi * (verticalPoint c y - z) ^ (N + 1))) • f (verticalPoint c y)
  (∀ p : Seminorm ℂ (SchwartzBruhat Λ'), Continuous p → Integrable (fun y ↦ p (K y))) ∧
    HasPettisIntegral (.positive volume) K J

/-- Integrals on bounded segments converge in a complete stage when every
continuous seminorm of the integrand is integrable. -/
private theorem exists_characterCauchyIntegral_pettis
    {E : Type*} [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
    [ContinuousSMul ℂ E] [PolynormableSpace ℂ E] [T2Space E] [CompleteSpace E]
    (K : ℝ → E) (hK : Continuous K)
    (hInt : ∀ p : Seminorm ℂ E, Continuous p → Integrable (fun y ↦ p (K y))) :
    PettisIntegrable (.positive volume) K := by
  have hi (φ : StrongDual ℂ E) : Integrable (fun y ↦ φ (K y)) :=
    (integrable_norm_iff (φ.continuous.comp hK).aestronglyMeasurable).mp
      (hInt ((normSeminorm ℂ ℂ).comp φ.toLinearMap) (continuous_norm.comp φ.continuous))
  let S (n : ℕ) : Set ℝ := Icc (-(n : ℝ)) n
  have hS (n : ℕ) : IsCompact (S n) := isCompact_Icc
  have hmono : Monotone S := fun _ _ h ↦
    Icc_subset_Icc (neg_le_neg (Nat.cast_le.mpr h)) (Nat.cast_le.mpr h)
  have hunion : ⋃ n, S n = univ := by
    apply eq_univ_of_forall
    intro y
    obtain ⟨n, hn⟩ := exists_nat_ge |y|
    exact mem_iUnion.mpr ⟨n, abs_le.mp hn⟩
  -- The restricted measure is finite, and the closed convex hull of the range is compact.
  have hsegments (n : ℕ) : ∃ a : E, ∀ φ : StrongDual ℂ E,
      φ a = ∫ y in S n, φ (K y) := by
    let μ := volume.restrict (S n)
    have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (hS n).measure_lt_top.ne
    have : ContinuousSMul ℝ E := IsScalarTower.continuousSMul ℂ
    have : LocallyConvexSpace ℝ E := (PolynormableSpace.withSeminorms ℂ E).toLocallyConvexSpace
    let C := closure (convexHull ℝ (insert 0 (K '' S n)))
    have hC : IsCompact C := isCompact_closure_of_totallyBounded_quasiComplete (𝕜 := ℂ)
      (((hS n).image hK).insert 0).totallyBounded.convexHull
    have hμ : ∀ᵐ y ∂μ, y ∈ S n := ae_restrict_mem (hS n).measurableSet
    obtain ⟨a, _, ha⟩ := exists_hasPettisIntegral_mem_smul_of_isCompact_convex μ
      (fun φ ↦ (hi φ).integrableOn) hC (convex_convexHull ..).closure
      (subset_closure (subset_convexHull _ _ (mem_insert _ _)))
      (hμ.mono fun y hy ↦ subset_closure (subset_convexHull _ _
        (mem_insert_of_mem _ (mem_image_of_mem K hy))))
    obtain ⟨_, he⟩ := ha
    exact ⟨a, fun φ ↦ LinearMap.congr_fun he φ⟩
  choose J hJ using hsegments
  have hcauchy : CauchySeq J := by
    apply (PolynormableSpace.hasBasis_zero_ball ℂ E).uniformity_of_nhds_zero_swapped.cauchySeq_iff'.mpr
    intro p hp
    have htail : Tendsto (fun n ↦ ∫ y in (S n)ᶜ, p (K y)) atTop (𝓝 0) := by
      simpa only [← compl_iUnion, hunion, compl_univ, setIntegral_empty] using
        tendsto_setIntegral_of_antitone (fun n ↦ (hS n).measurableSet.compl)
          (fun _ _ h ↦ compl_subset_compl.mpr (hmono h)) ⟨0, (hInt p hp).integrableOn⟩
    obtain ⟨r, hr⟩ := eventually_atTop.mp (htail.eventually (gt_mem_nhds zero_lt_one))
    refine ⟨r, fun n hn ↦ p.mem_ball_zero.mpr ?_⟩
    change p (J n - J r) < 1
    -- A functional attaining p reduces the difference bound to scalar integration.
    obtain ⟨φ, hφ, heq⟩ := exists_dual_norm_eq_seminorm p hp (J n - J r)
    rw [← heq, map_sub, hJ n φ, hJ r φ,
      ← setIntegral_sdiff (hS r).measurableSet (hi φ).integrableOn (hmono hn)]
    apply ((norm_integral_le_integral_norm _).trans ?_).trans_lt (hr r le_rfl)
    exact (integral_mono ((hi φ).norm.integrableOn) ((hInt p hp).integrableOn)
      (fun y ↦ hφ (K y))).trans
      (setIntegral_mono_set (hInt p hp).integrableOn
        (Eventually.of_forall fun y ↦ apply_nonneg p (K y))
        (Eventually.of_forall fun _ hy ↦ hy.2))
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨a, hi, LinearMap.ext fun φ ↦ ?_⟩
  change φ a = ∫ y, φ (K y)
  have hlim := tendsto_setIntegral_of_monotone (fun n ↦ (hS n).measurableSet) hmono
    (hi φ).integrableOn
  rw [hunion, setIntegral_univ] at hlim
  exact tendsto_nhds_unique ((φ.continuous.tendsto a).comp ha)
    (hlim.congr fun n ↦ (hJ n φ).symm)

/-- Off the pole, the normalized Cauchy kernel has integrable continuous
seminorms on a vertical trace with inverse-square decay. -/
private theorem exists_characterCauchyIntegral_kernel
    {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [ContinuousSMul ℂ E]
    (N : ℕ) (c : ℝ) (z : ℂ) (hz : z.re ≠ c) (g : ℝ → E) (hg : Continuous g)
    (hDecay : ∀ p : Seminorm ℂ E, Continuous p →
      ∃ C : ℝ, ∀ y : ℝ, (1 + |y|) ^ 2 * p (g y) ≤ C) :
    let a (y : ℝ) : ℂ := (Nat.factorial N : ℂ) / (2 * Real.pi * (verticalPoint c y - z) ^ (N + 1))
    let K (y : ℝ) := a y • g y
    Continuous K ∧ (∀ p : Seminorm ℂ E, Continuous p → Integrable (fun y ↦ p (K y))) := by
  intro a K
  have hsep (y : ℝ) : |c - z.re| ≤ ‖verticalPoint c y - z‖ := by
    simpa using Complex.abs_re_le_norm (verticalPoint c y - z)
  have hd : 0 < |c - z.re| := abs_pos.mpr (sub_ne_zero.mpr hz.symm)
  have hne (y : ℝ) : verticalPoint c y - z ≠ 0 :=
    norm_pos_iff.mp (hd.trans_le (hsep y))
  let B : ℝ := (Nat.factorial N : ℝ) / (2 * Real.pi * |c - z.re| ^ (N + 1))
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have ha : Continuous a := by
    have hline : Continuous (verticalPoint c) := by fun_prop
    let b : ℂ := 2 * Real.pi
    have hpow : Continuous (fun y : ℝ ↦ (verticalPoint c y - z) ^ (N + 1)) :=
      (hline.sub (continuous_const (y := z))).pow (N + 1)
    have hb : b ≠ 0 :=
      mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    exact (continuous_const (y := (N.factorial : ℂ))).div (hpow.const_mul b)
      (fun y ↦ mul_ne_zero hb (pow_ne_zero _ (hne y)))
  have hab (y : ℝ) : ‖a y‖ ≤ B := by
    simp only [a, B, norm_div, norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le (hsep y) _) (by positivity))
  have hK : Continuous K := ha.smul hg
  refine ⟨hK, fun p hp ↦ ?_⟩
  obtain ⟨C, hC⟩ := hDecay p hp
  refine ((integrable_inv_one_add_sq.const_mul C).const_mul B).mono_nonneg
    (hp.comp hK).aestronglyMeasurable (Eventually.of_forall fun y ↦ apply_nonneg p _)
    (Eventually.of_forall fun y ↦ ?_)
  have hbound : p (g y) ≤ C * (1 + y ^ 2)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    calc
      p (g y) * (1 + y ^ 2) ≤ p (g y) * (1 + |y|) ^ 2 :=
        mul_le_mul_of_nonneg_left (by nlinarith [abs_nonneg y, sq_abs y]) (apply_nonneg p _)
      _ ≤ C := (mul_comm ..).le.trans (hC y)
  change p (a y • g y) ≤ B * (C * (1 + y ^ 2)⁻¹)
  rw [map_smul_eq_mul]
  exact mul_le_mul (hab y) hbound (apply_nonneg p _) hB

/-- Paper: Theorem B.2.3.1, p. 735. On interior lines off z the normalized
integral exists in the same stage as F. -/
theorem exists_characterCauchyIntegral (hΛ : Λ.FG) (hm : IsModulation m) (hsurj : Surjective m)
    (I : Set ℝ) (hI : IsOpen I) (hInt : I.OrdConnected)
    (hF : DifferentiableOn ℂ F (Complex.re ⁻¹' I)) (hDecay : CharacterStageStripDecay Λ I F)
    (N : ℕ) (c : ℝ) (hc : c ∈ I) (z : ℂ) (hz : z.re ≠ c) :
    ∃ J, HasCharacterCauchyIntegral F N c z J := by
  let a (y : ℝ) : ℂ := (Nat.factorial N : ℂ) / (2 * Real.pi * (verticalPoint c y - z) ^ (N + 1))
  let g (y : ℝ) := F (verticalPoint c y)
  let K (y : ℝ) := a y • g y
  have hline : Continuous (verticalPoint c) := by fun_prop
  have hg : Continuous g :=
    hF.continuousOn.comp_continuous hline fun y ↦
      show (verticalPoint c y).re ∈ I by simpa using hc
  have hlineDecay (p : Seminorm ℂ (SchwartzBruhat Λ)) (hp : Continuous p) :
      ∃ C : ℝ, ∀ y : ℝ, (1 + |y|) ^ 2 * p (g y) ≤ C := by
    have hsubset : Icc c c ⊆ I := by simpa only [Icc_self, singleton_subset_iff] using hc
    obtain ⟨C, hC⟩ := hDecay c c le_rfl hsubset p hp 2
    exact ⟨C, fun y ↦ hC c (by simp) y⟩
  have hkernel : Continuous K ∧
      (∀ p : Seminorm ℂ (SchwartzBruhat Λ), Continuous p → Integrable (fun y ↦ p (K y))) :=
    exists_characterCauchyIntegral_kernel N c z hz g hg hlineDecay
  obtain ⟨hK, hIntK⟩ := hkernel
  have : CompactSpace m.toMonoidHom.ker := isCompact_iff_compactSpace.mp hm.isCompact_ker
  have : DiscreteTopology (PontryaginDual m.toMonoidHom.ker) := inferInstance
  have : LocallyCompactSpace Λ := inferInstance
  have : T2Space (SchwartzBruhat Λ) := schwartzBruhat_t2_of_stages
  have : CompleteSpace (SchwartzBruhat Λ) := schwartzBruhat_complete
  obtain ⟨J, hJ⟩ := exists_characterCauchyIntegral_pettis K hK hIntK
  exact ⟨J, hIntK, hJ⟩

/-- Paper: Theorem B.2.3.1, p. 735. Character evaluation commutes with the
normalized stage integral, and its scalar Cauchy integrand is absolutely integrable. -/
theorem HasCharacterCauchyIntegral.apply (hΛ : Λ.FG) (hm : IsModulation m) (hsurj : Surjective m)
    {N : ℕ} {c : ℝ} {z : ℂ} {J : SchwartzBruhat Λ} (hJ : HasCharacterCauchyIntegral F N c z J)
    (χ : Λ) :
    Complex.VerticalIntegrable (cauchyKernel (fun s ↦ F s χ) N z) c ∧
      J χ = normalizedCauchyIntegral (fun s ↦ F s χ) N c z := by
  let ev : SchwartzBruhat Λ →ₗ[ℂ] ℂ :=
    (LinearMap.proj χ).comp (schwartzBruhatSubmodule Λ).subtype
  let p : {p : Seminorm ℂ (schwartzBruhatSubmodule Λ) //
      ∀ (a : BruhatStructuralPair Λ) (e : ElementaryLCAPresentation a.quotient),
        Continuous (p ∘ schwartzBruhatStageInclusion a e)} :=
    ⟨(normSeminorm ℂ ℂ).comp ev, fun a e ↦ (continuous_schwartzBruhatStage_eval a e χ).norm⟩
  let L : StrongDual ℂ (SchwartzBruhat Λ) :=
    ⟨ev, (norm_withSeminorms ℂ ℂ).continuous_of_continuous_comp ev
      fun _ ↦ (withGeneratingSeminorms_spec _ _).continuous_seminorm p⟩
  let K (y : ℝ) : SchwartzBruhat Λ := ((Nat.factorial N : ℂ) /
    (2 * Real.pi * (verticalPoint c y - z) ^ (N + 1))) • F (verticalPoint c y)
  let k (y : ℝ) : ℂ := cauchyKernel (fun s ↦ F s χ) N z (verticalPoint c y)
  let weight : ℂ := (Nat.factorial N : ℂ) / (2 * Real.pi)
  have hEval (y : ℝ) : L (K y) = weight * k y := by
    change (Nat.factorial N : ℂ) / (2 * Real.pi * (verticalPoint c y - z) ^ (N + 1)) *
      F (verticalPoint c y) χ = weight * k y
    dsimp only [weight, k]
    rw [div_mul_eq_div_div, div_mul_eq_mul_div, mul_div_assoc]
  obtain ⟨_, hP⟩ := hJ
  change HasPettisIntegral (.positive volume) K J at hP
  obtain ⟨hInt, hP⟩ := hP
  have hL : Integrable (fun y ↦ L (K y)) := hInt L
  have hweight : IsUnit weight := isUnit_iff_ne_zero.mpr
    (div_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N))
      (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)))
  refine ⟨(integrable_const_mul_iff hweight k).mp (by simpa only [hEval] using hL), ?_⟩
  have h := congrArg (fun v : PettisWeakCompletion (SchwartzBruhat Λ) ↦
    (show Module.Dual ℂ (StrongDual ℂ (SchwartzBruhat Λ)) from v) L) hP
  change J χ = ∫ y : ℝ, L (K y) at h
  change J χ = (Nat.factorial N : ℂ) / (2 * Real.pi * Complex.I) *
    (Complex.I * ∫ y : ℝ, k y)
  rw [← mul_assoc, div_mul_eq_div_div, div_mul_cancel₀ _ Complex.I_ne_zero]
  simpa only [hEval, integral_const_mul] using h

/-- Evaluation at one character is continuous by continuity on the elementary stages. -/
private theorem relativeCauchy_continuous_eval
    {A : Type*} [CommGroup A] [TopologicalSpace A] (χ : A) :
    Continuous (fun g : SchwartzBruhat A ↦ g χ) := by
  let ev : SchwartzBruhat A →ₗ[ℂ] ℂ :=
    (LinearMap.proj χ).comp
      ((schwartzBruhatSubmodule A).subtype.comp (SchwartzBruhat.toSubmodule A).toLinearMap)
  exact SchwartzBruhat.continuous_of_continuous_comp_ofStage ev
    (fun a e ↦ continuous_schwartzBruhatStage_eval a e χ)

/-- A continuous scalar projection inherits the stage's closed-substrip estimates. -/
private theorem relativeCauchy_scalarDecay
    {A : Type*} [CommGroup A] [TopologicalSpace A] {L : Subgroup A}
    {g : ℂ → SchwartzBruhat L} {c d : ℝ} (hcd : c < d)
    (hDecay : CharacterStageStripDecay L (Ioo c d) g) (χ : L)
    (hχ : DifferentiableOn ℂ (fun s ↦ g s χ) (openStrip c d)) :
    UniformlySchwartzOnStrip (fun s ↦ g s χ) c d := by
  refine ⟨hcd, hχ, ?_⟩
  intro ε hε hwidth M _
  let ev : SchwartzBruhat L →ₗ[ℂ] ℂ :=
    (LinearMap.proj χ).comp (schwartzBruhatSubmodule L).subtype
  let p := (normSeminorm ℂ ℂ).comp ev
  obtain ⟨C, hC⟩ := hDecay (c + ε) (d - ε) hwidth.le
    (Icc_subset_Ioo (by linarith) (by linarith)) p
    (relativeCauchy_continuous_eval χ).norm M
  refine ⟨max C 1, zero_lt_one.trans_le (le_max_right _ _), ?_⟩
  have hy : ∀ᶠ y : ℝ in atAbsInfty, 0 < |y| :=
    tendsto_comap.eventually (eventually_gt_atTop 0)
  filter_upwards [hy] with y hy σ hσ
  rw [le_div_iff₀ (pow_pos hy M), mul_comm]
  exact ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg y)
    (le_add_of_nonneg_left zero_le_one) M) (norm_nonneg _)).trans (hC σ hσ y)).trans
    (le_max_left _ _)

section RelativeStrip
variable (hΛ : Λ.FG) (hm : IsModulation m) (hsurj : Surjective m)
  {a b u v : ℝ} (hau : a < u) (huv : u < v) (hvb : v < b)
  (hF : DifferentiableOn ℂ F (openStrip a b)) (hDecay : CharacterStageStripDecay Λ (Ioo a b) F)
  {N : ℕ} {z : ℂ} {Ju Jv : SchwartzBruhat Λ}
  (hJu : HasCharacterCauchyIntegral F N u z Ju) (hJv : HasCharacterCauchyIntegral F N v z Jv)

include hΛ hm hsurj hau huv hvb hF hDecay hJu hJv

/-- Paper: Theorem B.2.3.1(1), p. 735. Between any two permitted lines
the right integral minus the left integral gives the derivative in the stage. -/
theorem relativeCauchy_strip_eq_deriv (hz : z.re ∈ Ioo u v) :
    Jv - Ju = (deriv^[N] F) z := by
  let : CompactSpace m.toMonoidHom.ker := isCompact_iff_compactSpace.mp hm.isCompact_ker
  let : DiscreteTopology (PontryaginDual m.toMonoidHom.ker) := inferInstance
  let : LocallyCompactSpace Λ := inferInstance
  let : T2Space (SchwartzBruhat Λ) := schwartzBruhat_t2_of_stages
  let : CompleteSpace (SchwartzBruhat Λ) := schwartzBruhat_complete
  let : ContinuousSMul ℂ (SchwartzBruhat Λ) := (SchwartzBruhat.withSeminorms Λ).continuousSMul
  let : @QuasiCompleteSpace ℂ (SchwartzBruhat Λ) _
      (IsTopologicalAddGroup.rightUniformSpace _) _ _ := by
    rw [IsUniformAddGroup.rightUniformSpace_eq (G := SchwartzBruhat Λ)]
    infer_instance
  have hOpen : IsOpen (openStrip a b) := isOpen_Ioo.preimage Complex.continuous_re
  have hz' : z ∈ openStrip a b := ⟨hau.trans hz.1, hz.2.trans hvb⟩
  have hconv : Convex ℝ (openStrip a b) :=
    (convex_Ioo a b).linear_preimage Complex.reCLM.toLinearMap
  have hconn := hconv.isConnected ⟨z, hz'⟩
  have hcomp (L : StrongDual ℂ (SchwartzBruhat Λ)) {g : ℂ → SchwartzBruhat Λ}
      (hg : DifferentiableOn ℂ g (openStrip a b)) {w : ℂ} (hw : w ∈ openStrip a b) :
      HasDerivAt (L ∘ g) (L (deriv g w)) w := by
    have h := hg.hasFDerivAt (hOpen.mem_nhds hw)
    have hL : HasFDerivAt (L ∘ g) (L.comp (fderiv ℂ g w)) w := by
      apply HasFDerivAt.of_isLittleOTVS
      simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, map_sub] using
        L.isBigOTVS_comp.trans_isLittleOTVS h.isLittleOTVS
    exact hL.hasDerivAt
  have hweak : WeaklyHolomorphicOn F (openStrip a b) := fun L w hw ↦
    (hcomp L hF hw).differentiableAt.differentiableWithinAt
  have hdiff := (weaklyHolomorphicOn_iff_all_derivatives hOpen hconn F).mp hweak
  refine SchwartzBruhat.ext fun χ ↦ ?_
  obtain ⟨ev, hev⟩ := exists_relativeCauchy_characterStage_characterEvaluation (A := Λ)
  have hderiv (n : ℕ) :
      EqOn (iteratedDeriv n (ev χ ∘ F)) (ev χ ∘ deriv^[n] F) (openStrip a b) := by
    induction n with
    | zero => exact fun _ _ ↦ rfl
    | succ n ih =>
      intro w hw
      rw [iteratedDeriv_succ, (ih.eventuallyEq_of_mem (hOpen.mem_nhds hw)).deriv_eq]
      simpa only [Function.comp_apply, Function.iterate_succ_apply'] using
        (hcomp (ev χ) (hdiff n) hw).deriv
  have hfEval : ev χ ∘ F = fun s ↦ F s χ := funext fun s ↦ hev χ (F s)
  have hf : DifferentiableOn ℂ (fun s ↦ F s χ) (openStrip a b) := hfEval ▸ hweak (ev χ)
  have hχ : iteratedDeriv N (fun s ↦ F s χ) z = ((deriv^[N] F) z) χ := by
    simpa only [hfEval, Function.comp_apply, hev] using hderiv N hz'
  let ε := min (u - a) (b - v) / 2
  have hε : 0 < ε := half_pos (lt_min (sub_pos.mpr hau) (sub_pos.mpr hvb))
  have hl : a ≤ u - ε := by dsimp [ε]; linarith [min_le_left (u - a) (b - v)]
  have hr : v + ε ≤ b := by dsimp [ε]; linarith [min_le_right (u - a) (b - v)]
  have hsub := Ioo_subset_Ioo hl hr
  have hstrip := relativeCauchy_scalarDecay (show u - ε < v + ε by linarith)
    (fun c d hcd hI ↦ hDecay c d hcd (hI.trans hsub)) χ (hf.mono (preimage_mono hsub))
  have hwidth : u - ε + ε < v + ε - ε := by
    simpa only [sub_add_cancel, add_sub_cancel_right] using huv
  have hin : z.re ∈ Ioo (u - ε + ε) (v + ε - ε) := by
    simpa only [sub_add_cancel, add_sub_cancel_right] using hz
  change Jv χ - Ju χ = _
  rw [(hJv.apply m F hΛ hm hsurj χ).2, (hJu.apply m F hΛ hm hsurj χ).2, ← hχ]
  simpa only [sub_add_cancel, add_sub_cancel_right] using
    asymptoticCauchy_eq_iteratedDeriv hstrip ε hε hwidth N z hin

/-- Paper: Theorem B.2.3.1(1), p. 735. The difference of the two stage
integrals vanishes outside the closed intervening strip, even outside the original domain. -/
theorem relativeCauchy_strip_eq_zero (hz : z.re ∉ Icc u v) : Jv - Ju = 0 := by
  refine SchwartzBruhat.ext fun χ ↦ ?_
  let evₗ : SchwartzBruhat Λ →ₗ[ℂ] ℂ := {
    toFun f := f χ
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  have hev : Continuous evₗ := by
    apply SchwartzBruhat.continuous_of_continuous_comp_ofStage
    intro stage e
    change Continuous (fun f : SchwartzBruhatStage e ↦ SchwartzBruhat.ofStage stage e f χ)
    simpa only [SchwartzBruhat.ofStage_apply] using
      continuous_schwartzBruhatStage_eval stage e χ
  let ev : SchwartzBruhat Λ →L[ℂ] ℂ := ⟨evₗ, hev⟩
  let f : ℂ → ℂ := fun s ↦ F s χ
  let K := cauchyKernel f N z
  have hsub : Icc u v ⊆ Ioo a b := Icc_subset_Ioo hau hvb
  have hdiff : DifferentiableOn ℂ K (closedStrip u v) := by
    have hf : DifferentiableOn ℂ (ev ∘ F) (openStrip a b) := by
      intro w hw
      obtain ⟨L, hL⟩ := hF w hw
      refine ⟨ev.comp L, HasFDerivWithinAt.of_isLittleOTVS ?_⟩
      simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, map_sub] using
        ev.isBigOTVS_comp.trans_isLittleOTVS hL.isLittleOTVS
    apply (hf.mono (preimage_mono hsub)).div ((differentiable_id.sub_const z).pow _).differentiableOn
    intro w hw
    exact pow_ne_zero _ (sub_ne_zero.mpr fun h ↦ hz (h ▸ hw))
  let p : Seminorm ℂ (SchwartzBruhat Λ) := (normSeminorm ℂ ℂ).comp evₗ
  have hp (g : SchwartzBruhat Λ) : p g = ‖g χ‖ := rfl
  obtain ⟨C, hC⟩ := hDecay u v huv.le hsub p hev.norm 1
  have hdecay : ∀ᶠ y : ℝ in atAbsInfty, ∀ x ∈ Icc u v,
      ‖f (verticalPoint x y)‖ ≤ C / |y| := by
    filter_upwards [tendsto_comap.eventually (eventually_ge_atTop (1 : ℝ))] with y hy x hx
    apply (le_div_iff₀ (zero_lt_one.trans_le hy)).2
    rw [mul_comm]
    calc
      |y| * ‖f (verticalPoint x y)‖ ≤ (1 + |y|) * ‖f (verticalPoint x y)‖ :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (norm_nonneg _)
      _ ≤ C := by simpa only [pow_one, hp, f] using hC x hx y
  obtain ⟨hiu, hvalU⟩ := hJu.apply m F hΛ hm hsurj χ
  obtain ⟨hiv, hvalV⟩ := hJv.apply m F hΛ hm hsurj χ
  have hline := verticalIntegral_eq_of_contour_shift huv.le hdiff hiu hiv
    (horizontalKernel_tendsto_zero huv.le hdecay N z)
  change Jv χ - Ju χ = 0
  rw [hvalV, hvalU]
  change _ * verticalLineIntegral K v - _ * verticalLineIntegral K u = 0
  rw [hline, sub_self]

end RelativeStrip

/-- At horizontal distance at least one, the squared norm of a Cauchy kernel is
bounded by the translated and scaled order-zero kernel squared. -/
private theorem relativeCauchy_leftHalfPlane_kernel_bound (N : ℕ) (z : ℂ) (u : ℝ)
    (hu : 1 ≤ z.re - u) :
    let k := fun y : ℝ ↦ ((verticalPoint u y - z) ^ (N + 1))⁻¹
    MemLp k 2 volume ∧
      (∫ y : ℝ, ‖k y‖ ^ 2) ≤ Real.pi / (z.re - u) := by
  intro k
  let d := z.re - u
  have hd : 0 < d := zero_lt_one.trans_le hu
  have hsq (y : ℝ) : ‖verticalPoint u y - z‖ ^ 2 = d ^ 2 + (y - z.im) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re,
      Complex.ofReal_im, neg_zero, add_zero, Complex.sub_im, Complex.add_im,
      Complex.mul_I_im, zero_add, d]
    ring
  have hnorm (y : ℝ) : 1 ≤ ‖verticalPoint u y - z‖ := by
    have h := Complex.abs_re_le_norm (verticalPoint u y - z)
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re,
      Complex.ofReal_im, neg_zero, add_zero] at h
    rw [abs_of_nonpos (by linarith)] at h
    linarith
  let majorant := fun y : ℝ ↦ (d ^ 2)⁻¹ * (1 + (d⁻¹ * (y - z.im)) ^ 2)⁻¹
  have hmajorant (y : ℝ) : majorant y = (d ^ 2 + (y - z.im) ^ 2)⁻¹ := by
    dsimp [majorant]
    rw [← mul_inv, mul_add, mul_one]
    congr 1
    rw [mul_pow, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hd.ne', one_pow, one_mul]
  have hbound (y : ℝ) : ‖k y‖ ^ 2 ≤ majorant y := by
    rw [hmajorant, ← hsq]
    simp only [k, norm_inv, norm_pow, inv_pow]
    apply inv_anti₀ (pow_pos (zero_lt_one.trans_le (hnorm y)) 2)
    exact pow_le_pow_left₀ (norm_nonneg _) (by simpa only [pow_one] using
      (pow_le_pow_right₀ (hnorm y) (Nat.succ_le_succ (Nat.zero_le N)))) 2
  have hmeas : AEStronglyMeasurable k volume := by
    change AEStronglyMeasurable (fun y : ℝ ↦ ((verticalPoint u y - z) ^ (N + 1))⁻¹) volume
    fun_prop
  have hmajorantInt : Integrable majorant :=
    ((integrable_inv_one_add_mul_sq (inv_ne_zero hd.ne')).comp_sub_right z.im).const_mul _
  have hsqInt : Integrable (fun y : ℝ ↦ ‖k y‖ ^ 2) :=
    hmajorantInt.mono' (hmeas.norm.aemeasurable.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun y ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hbound y)
  refine ⟨(memLp_two_iff_integrable_sq_norm hmeas).2 hsqInt, ?_⟩
  calc
    (∫ y : ℝ, ‖k y‖ ^ 2) ≤ ∫ y : ℝ, majorant y :=
      integral_mono hsqInt hmajorantInt hbound
    _ = Real.pi / d := by
      change (∫ y : ℝ, (d ^ 2)⁻¹ * (1 + (d⁻¹ * (y - z.im)) ^ 2)⁻¹) = _
      rw [integral_const_mul,
        integral_sub_right_eq_self (fun t : ℝ ↦ (1 + (d⁻¹ * t) ^ 2)⁻¹) z.im,
        integral_univ_inv_one_add_mul_sq, abs_of_pos (inv_pos.mpr hd)]
      field_simp

/-- A uniform vertical L² bound makes the scalar Cauchy integral tend to zero
as the line moves to the left. -/
private theorem relativeCauchy_leftHalfPlane_tendsto_zero {f : ℂ → ℂ} {v : ℝ}
    (hHardy : MemLeftHardy f v 2) (N : ℕ) (z : ℂ) :
    Tendsto (fun u ↦ normalizedCauchyIntegral f N u z) atBot (𝓝 0) := by
  obtain ⟨_, _, C, hC⟩ := hHardy
  have hd : Tendsto (fun u : ℝ ↦ z.re - u) atBot atTop :=
    tendsto_atTop.2 fun r ↦ (eventually_le_atBot (z.re - r)).mono fun u hu ↦ by linarith
  have hlim : Tendsto (fun u : ℝ ↦ (C : ℝ) * √(Real.pi / (z.re - u))) atBot (𝓝 0) := by
    simpa only [Function.comp_apply, Real.sqrt_zero, mul_zero] using
      (Real.continuous_sqrt.continuousAt.tendsto.comp (hd.const_div_atTop Real.pi)).const_mul (C : ℝ)
  have hint : Tendsto (fun u : ℝ ↦ ∫ y : ℝ, cauchyKernel f N z (verticalPoint u y)) atBot (𝓝 0) := by
    apply squeeze_zero_norm' _ hlim
    filter_upwards [eventually_lt_atBot v, hd.eventually (eventually_ge_atTop 1)] with u huv hu
    let g := fun y : ℝ ↦ f (verticalPoint u y)
    let k := fun y : ℝ ↦ ((verticalPoint u y - z) ^ (N + 1))⁻¹
    have hgBound : eLpNorm g 2 volume ≤ (C : ℝ≥0∞) := by
      simpa only [ENNReal.ofReal_ofNat] using hC u huv
    have hgLp : MemLp g 2 volume :=
      memLp_iff.mpr (hgBound.trans_lt ENNReal.coe_lt_top)
    obtain ⟨hkLp, hkBound⟩ := relativeCauchy_leftHalfPlane_kernel_bound N z u hu
    have hgNorm : √(∫ y : ℝ, ‖g y‖ ^ 2) ≤ (C : ℝ) := by
      have hReal := ENNReal.toReal_mono ENNReal.coe_ne_top hgBound
      rw [toReal_eLpNorm, lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp)
        hgLp.aestronglyMeasurable] at hReal
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two, ENNReal.coe_toReal, Real.sqrt_eq_rpow,
        one_div] using hReal
    have hHolder := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
      (by simpa only [ENNReal.ofReal_ofNat] using hgLp)
      (by simpa only [ENNReal.ofReal_ofNat] using hkLp)
    calc
      ‖∫ y : ℝ, cauchyKernel f N z (verticalPoint u y)‖ ≤
          ∫ y : ℝ, ‖g y‖ * ‖k y‖ := by
        change ‖∫ y : ℝ, g y / (verticalPoint u y - z) ^ (N + 1)‖ ≤ _
        simp only [div_eq_mul_inv]
        simpa only [norm_mul] using
          norm_integral_le_integral_norm (fun y : ℝ ↦ g y * k y)
      _ ≤ √(∫ y : ℝ, ‖g y‖ ^ 2) * √(∫ y : ℝ, ‖k y‖ ^ 2) := by
        simpa only [Real.rpow_two, ← Real.sqrt_eq_rpow] using hHolder
      _ ≤ (C : ℝ) * √(Real.pi / (z.re - u)) :=
        mul_le_mul hgNorm (Real.sqrt_le_sqrt hkBound) (Real.sqrt_nonneg _) C.coe_nonneg
  simpa only [verticalLineIntegral, mul_zero] using
    (hint.const_mul Complex.I).const_mul ((Nat.factorial N : ℂ) / (2 * Real.pi * Complex.I))

section RelativeHalfPlane
variable (hΛ : Λ.FG) (hm : IsModulation m) (hsurj : Surjective m)
  {b : ℝ} (hF : DifferentiableOn ℂ F (Complex.re ⁻¹' Iio b))
  (hDecay : CharacterStageStripDecay Λ (Iio b) F)
  (hHardy : ∀ χ : Λ, ∀ δ > 0, MemLeftHardy (fun s ↦ F s χ) (b - δ) 2)
  {ε : ℝ} (hε : 0 < ε) {N : ℕ} {z : ℂ} {J : SchwartzBruhat Λ}
  (hJ : HasCharacterCauchyIntegral F N (b - ε) z J)

include hΛ hm hsurj hF hDecay hHardy hε hJ

/-- Paper: Theorem B.2.3.1(2), p. 735. Characterwise Hardy bounds on smaller
half-planes give the derivative in the stage to the left of a single contour. -/
theorem relativeCauchy_leftHalfPlane_eq_deriv (hz : z.re < b - ε) :
    J = (deriv^[N] F) z := by
  apply SchwartzBruhat.ext
  intro χ
  let L := fun u : ℝ ↦ normalizedCauchyIntegral (fun s ↦ F s χ) N u z
  have hlim : Tendsto L atBot (𝓝 0) :=
    relativeCauchy_leftHalfPlane_tendsto_zero (hHardy χ ε hε) N z
  have hv : b - ε < b := sub_lt_self _ hε
  have heq : (fun u ↦ J χ - L u) =ᶠ[atBot] fun _ ↦ ((deriv^[N] F) z) χ := by
    filter_upwards [eventually_lt_atBot z.re] with u hu
    have huv := hu.trans hz
    obtain ⟨Ju, hJu⟩ := exists_characterCauchyIntegral m F hΛ hm hsurj
      (Iio b) isOpen_Iio ordConnected_Iio hF hDecay N u (huv.trans hv) z hu.ne'
    have hsub : Ioo (u - 1) b ⊆ Iio b := fun _ hx ↦ hx.2
    have hstrip : CharacterStageStripDecay Λ (Ioo (u - 1) b) F :=
      fun c d hcd hcd' ↦ hDecay c d hcd (hcd'.trans hsub)
    have hdiff := relativeCauchy_strip_eq_deriv m F hΛ hm hsurj
      (sub_lt_self u zero_lt_one) huv hv (hF.mono (preimage_mono hsub)) hstrip hJu hJ ⟨hu, hz⟩
    have hχ : J χ - Ju χ = ((deriv^[N] F) z) χ :=
      congrArg (fun v : SchwartzBruhat Λ ↦ v χ) hdiff
    have hleft : Ju χ = L u := (HasCharacterCauchyIntegral.apply m F hΛ hm hsurj hJu χ).2
    exact (congrArg (fun x : ℂ ↦ J χ - x) hleft.symm).trans hχ
  have hlimSub : Tendsto (fun u ↦ J χ - L u) atBot (𝓝 (J χ)) := by
    simpa only [sub_zero] using hlim.const_sub (J χ)
  exact (tendsto_const_nhds_iff.mp (hlimSub.congr' heq)).symm

omit hΛ hm hsurj hF hDecay hHardy hε hJ in
/-- The simple Cauchy kernel on a line to the left of the pole has squared
`L²` norm `π / (z.re - u)`. Translate by `z.im` and scale by the distance to the line. -/
private theorem relativeCauchy_leftHalfPlane_eq_zero_reciprocal_L2
    {u : ℝ} {z : ℂ} (hu : u < z.re) :
    let g (y : ℝ) := (verticalPoint u y - z)⁻¹
    MemLp g 2 volume ∧ lpNorm g 2 volume = Real.sqrt (Real.pi / (z.re - u)) := by
  let d := z.re - u
  have hd : 0 < d := sub_pos.mpr hu
  let g (y : ℝ) := (verticalPoint u y - z)⁻¹
  change MemLp g 2 volume ∧ lpNorm g 2 volume = Real.sqrt (Real.pi / d)
  have hg : Continuous g := by
    apply Continuous.inv₀ (by fun_prop)
    intro y h
    exact hu.ne (by simpa [verticalPoint_re] using congrArg Complex.re (sub_eq_zero.mp h))
  have hsq (y : ℝ) :
      ‖g y‖ ^ 2 = (d ^ 2)⁻¹ * (1 + (d⁻¹ * (y - z.im)) ^ 2)⁻¹ := by
    rw [show g y = (verticalPoint u y - z)⁻¹ from rfl, norm_inv, inv_pow,
      Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      verticalPoint_re, verticalPoint_im, ← sq, ← sq, ← mul_inv]
    rw [show (u - z.re) ^ 2 = d ^ 2 by dsimp [d]; ring]
    congr 1
    field_simp [hd.ne']
  refine ⟨(memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).2 ?_, ?_⟩
  · simp only [hsq]
    exact ((integrable_inv_one_add_mul_sq (inv_ne_zero hd.ne')).comp_sub_right z.im).const_mul _
  · have hval : (∫ y, ‖g y‖ ^ 2) = Real.pi / d := by
      simp only [hsq, integral_const_mul]
      rw [integral_sub_right_eq_self (fun y : ℝ ↦ (1 + (d⁻¹ * y) ^ 2)⁻¹),
        integral_univ_inv_one_add_mul_sq, abs_of_pos (inv_pos.mpr hd)]
      field_simp [hd.ne']
    rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) hg.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, hval, Real.sqrt_eq_rpow, one_div]

omit hΛ hm hsurj hF hDecay hHardy hε hJ in
/-- The Hardy bound and Cauchy–Schwarz force the scalar Cauchy integral to
vanish in the limit as its line tends to the left, for every order. -/
private theorem relativeCauchy_leftHalfPlane_eq_zero_tendsto
    {Φ : ℂ → ℂ} {v : ℝ} (hΦ : MemLeftHardy Φ v 2) (N : ℕ) (z : ℂ) :
    Tendsto (fun u : ℝ ↦ ∫ y : ℝ, cauchyKernel Φ N z (verticalPoint u y)) atBot (𝓝 0) := by
  obtain ⟨_, _, C, hC⟩ := hΦ
  apply squeeze_zero_norm' (a := fun u ↦ (C : ℝ) * Real.sqrt (Real.pi / (z.re - u)))
  · filter_upwards [eventually_lt_atBot v, eventually_le_atBot (z.re - 1)] with u huv hu
    have huz : u < z.re := by linarith
    let f := verticalTrace Φ u
    let g₀ (y : ℝ) := (verticalPoint u y - z)⁻¹
    let g (y : ℝ) := ((verticalPoint u y - z) ^ (N + 1))⁻¹
    have hsep (y : ℝ) : 1 ≤ ‖verticalPoint u y - z‖ := by
      have hre := Complex.abs_re_le_norm (verticalPoint u y - z)
      rw [Complex.sub_re, verticalPoint_re, abs_of_neg (sub_neg.mpr huz)] at hre
      linarith
    have hg : Continuous g := by
      apply Continuous.inv₀ (by fun_prop)
      intro y
      exact pow_ne_zero _ (norm_pos_iff.mp (zero_lt_one.trans_le (hsep y)))
    have hle (y : ℝ) : ‖g y‖ ≤ ‖g₀ y‖ := by
      simp only [g, g₀, norm_inv, norm_pow]
      apply inv_anti₀ (zero_lt_one.trans_le (hsep y))
      simpa only [pow_one] using pow_le_pow_right₀ (hsep y) (Nat.le_add_left 1 N)
    have hfb : eLpNorm f 2 volume ≤ C := by
      simpa only [ENNReal.ofReal_ofNat] using hC u huv
    have hfLp : MemLp f 2 volume := memLp_iff.mpr (hfb.trans_lt ENNReal.coe_lt_top)
    obtain ⟨hg₀Lp, hg₀norm⟩ := relativeCauchy_leftHalfPlane_eq_zero_reciprocal_L2 huz
    have hgLp := hg₀Lp.mono hg.aestronglyMeasurable (Eventually.of_forall hle)
    have hfnorm : lpNorm f 2 volume ≤ (C : ℝ) :=
      ENNReal.toReal_mono ENNReal.coe_ne_top hfb
    have hgnorm : lpNorm g 2 volume ≤ Real.sqrt (Real.pi / (z.re - u)) := by
      rw [← hg₀norm]
      exact ENNReal.toReal_mono hg₀Lp.eLpNorm_ne_top (eLpNorm_mono hg.aestronglyMeasurable hle)
    calc
      _ ≤ ∫ y : ℝ, ‖cauchyKernel Φ N z (verticalPoint u y)‖ :=
        norm_integral_le_integral_norm _
      _ = ∫ y : ℝ, ‖f y‖ * ‖g y‖ := by simp only [f, g, div_eq_mul_inv, norm_mul]
      _ ≤ lpNorm f 2 volume * lpNorm g 2 volume := by
        rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) hfLp.aestronglyMeasurable,
          lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) hg.aestronglyMeasurable]
        simpa only [ENNReal.ofReal_ofNat, ENNReal.toReal_ofNat, one_div] using
          integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
            (by simpa only [ENNReal.ofReal_ofNat] using hfLp)
            (by simpa only [ENNReal.ofReal_ofNat] using hgLp)
      _ ≤ _ := mul_le_mul hfnorm hgnorm lpNorm_nonneg C.coe_nonneg
  · have hd : Tendsto (fun u : ℝ ↦ z.re - u) atBot atTop := by
      simpa only [sub_eq_add_neg] using
        (tendsto_atTop_add_const_left _ z.re tendsto_neg_atBot_atTop)
    have hdiv := (tendsto_const_nhds (x := Real.pi)).div_atTop hd
    simpa only [Function.comp_apply, Real.sqrt_zero, mul_zero] using
      ((Real.continuous_sqrt.tendsto 0).comp hdiv).const_mul (C : ℝ)

omit hΛ hm hsurj hF hDecay hHardy hε hJ in
/-- Contour shifting identifies the fixed exterior integral with each
left-line integral, so the characterwise Hardy limit gives zero. -/
private theorem relativeCauchy_leftHalfPlane_eq_zero_scalar
    {Φ : ℂ → ℂ} {b ε : ℝ} (hε : 0 < ε)
    (hStrip : ∀ a < b, UniformlySchwartzOnStrip Φ a b)
    (hHardy : MemLeftHardy Φ (b - ε) 2) (N : ℕ) {z : ℂ} (hz : b - ε < z.re) :
    (∫ y : ℝ, cauchyKernel Φ N z (verticalPoint (b - ε) y)) = 0 := by
  let K (u : ℝ) := ∫ y : ℝ, cauchyKernel Φ N z (verticalPoint u y)
  let A : ℂ := (Nat.factorial N : ℂ) / (2 * (Real.pi : ℂ) * Complex.I) * Complex.I
  have hA : A ≠ 0 := by
    have hfact : (Nat.factorial N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    dsimp [A]
    exact mul_ne_zero (div_ne_zero hfact (mul_ne_zero (mul_ne_zero two_ne_zero hpi) Complex.I_ne_zero))
      Complex.I_ne_zero
  have heq : (fun _ : ℝ ↦ K (b - ε)) =ᶠ[atBot] K := by
    filter_upwards [eventually_lt_atBot (b - ε)] with u hu
    have ha : u - ε < b := by linarith
    have hw : u - ε + ε < b - ε := by linarith
    have hout : z.re ∉ Icc (u - ε + ε) (b - ε) := fun h ↦ hz.not_ge h.2
    have h := sub_eq_zero.mp (asymptoticCauchy_eq_zero (hStrip (u - ε) ha) ε hε hw N z hout)
    rw [sub_add_cancel] at h
    apply mul_left_cancel₀ hA
    simpa only [A, K, verticalLineIntegral, mul_assoc] using h
  have hlim : Tendsto K atBot (𝓝 0) :=
    relativeCauchy_leftHalfPlane_eq_zero_tendsto hHardy N z
  exact tendsto_nhds_unique (tendsto_const_nhds.congr' heq) hlim

/-- Paper: Theorem B.2.3.1(2), p. 735. To the right of the contour the single
stage integral vanishes under the same characterwise Hardy bounds. -/
theorem relativeCauchy_leftHalfPlane_eq_zero (hz : b - ε < z.re) : J = 0 := by
  apply SchwartzBruhat.ext
  intro χ
  let L : SchwartzBruhat Λ →ₗ[ℂ] ℂ :=
    { toFun := fun f ↦ f χ
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let ev : StrongDual ℂ (SchwartzBruhat Λ) :=
    ⟨L, SchwartzBruhat.continuous_of_continuous_comp_ofStage L
      (fun a e ↦ continuous_schwartzBruhatStage_eval a e χ)⟩
  let Φ (s : ℂ) := ev (F s)
  let p : Seminorm ℂ (SchwartzBruhat Λ) := (normSeminorm ℂ ℂ).comp L
  have hp : Continuous p := ev.continuous.norm
  have hΦ : DifferentiableOn ℂ Φ (Complex.re ⁻¹' Iio b) := by
    intro s hs
    obtain ⟨D, hD⟩ := hF s hs
    refine ⟨ev.comp D, HasFDerivWithinAt.of_isLittleOTVS ?_⟩
    simpa only [Φ, Function.comp_def, ContinuousLinearMap.comp_apply, map_sub]
      using ev.isBigOTVS_comp.trans_isLittleOTVS hD.isLittleOTVS
  have hStrip (a : ℝ) (ha : a < b) : UniformlySchwartzOnStrip Φ a b := by
    refine ⟨ha, hΦ.mono (preimage_mono Ioo_subset_Iio_self), fun η hη hw M _ ↦ ?_⟩
    obtain ⟨C, hC⟩ := hDecay (a + η) (b - η) hw.le
      (fun _ hs ↦ hs.2.trans_lt (sub_lt_self b hη)) p hp M
    refine ⟨max C 1, zero_lt_one.trans_le (le_max_right _ _), ?_⟩
    filter_upwards [(tendsto_comap (f := abs)).eventually (eventually_gt_atTop (0 : ℝ))] with y hy σ hσ
    apply (le_div_iff₀ (pow_pos hy _)).2
    calc
      _ = |y| ^ M * ‖Φ (verticalPoint σ y)‖ := mul_comm _ _
      _ ≤ (1 + |y|) ^ M * ‖Φ (verticalPoint σ y)‖ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hy.le (by linarith) _) (norm_nonneg _)
      _ ≤ C := hC σ hσ y
      _ ≤ max C 1 := le_max_left _ _
  have hzero := relativeCauchy_leftHalfPlane_eq_zero_scalar hε hStrip (hHardy χ ε hε) N hz
  obtain ⟨_, hint⟩ := hJ.2
  have hval := congrArg (fun w : PettisWeakCompletion (SchwartzBruhat Λ) ↦
    (show Module.Dual ℂ (StrongDual ℂ (SchwartzBruhat Λ)) from w) ev) hint
  change J χ = ∫ y : ℝ, ((Nat.factorial N : ℂ) /
    (2 * (Real.pi : ℂ) * (verticalPoint (b - ε) y - z) ^ (N + 1))) *
      Φ (verticalPoint (b - ε) y) at hval
  change J χ = 0
  rw [hval]
  calc
    _ = ∫ y : ℝ, ((Nat.factorial N : ℂ) / (2 * (Real.pi : ℂ))) *
        cauchyKernel Φ N z (verticalPoint (b - ε) y) := by
      apply integral_congr_ae
      exact Eventually.of_forall fun y ↦ by dsimp only; simp only [div_eq_mul_inv, mul_inv_rev]; ring
    _ = 0 := by rw [integral_const_mul, hzero, mul_zero]

end RelativeHalfPlane

/-- A Schwartz–Bergman function satisfies the scalar contour estimates on a smaller strip. -/
private theorem relativeCauchy_strip_apply_schwartz {a b c d : ℝ}
    (hac : a ≤ c) (hcd : c < d) (hdb : d ≤ b) (f : SchwartzBergman (Ioo a b)) :
    UniformlySchwartzOnStrip f.val c d := by
  refine ⟨hcd, f.property.2.1.mono (preimage_mono (Ioo_subset_Ioo hac hdb)), ?_⟩
  intro δ hδ hwidth n _
  obtain ⟨C, hC⟩ := f.property.2.2 (c + δ) (d - δ) hwidth.le
    (Icc_subset_Ioo (hac.trans_lt (lt_add_of_pos_right c hδ))
      ((sub_lt_self d hδ).trans_le hdb)) n
  refine ⟨max C 1, zero_lt_one.trans_le (le_max_right _ _), ?_⟩
  have hy : ∀ᶠ y : ℝ in atAbsInfty, 0 < |y| := tendsto_comap.eventually (eventually_gt_atTop 0)
  filter_upwards [hy] with y hy σ hσ
  let w := verticalPoint σ y
  have hw : w ∈ Complex.re ⁻¹' Icc (c + δ) (d - δ) := by simpa [w] using hσ
  have him : |y| ≤ ‖w‖ := by simpa [w] using Complex.abs_im_le_norm w
  apply (le_div_iff₀ (pow_pos hy n)).mpr
  calc
    ‖f.val w‖ * |y| ^ n ≤ ‖f.val w‖ * ‖w‖ ^ n :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) him _) (norm_nonneg _)
    _ = ‖w ^ n * f.val w‖ := by rw [norm_mul, norm_pow, mul_comm]
    _ ≤ C := hC (mem_image_of_mem _ hw)
    _ ≤ max C 1 := le_max_left _ _

/-- Paper: Theorem B.2.3.1(1), p. 735. At every character, the difference of
the two normalized line integrals gives the scalar derivative between the lines
and zero outside, including outside the domain of the tensor. -/
theorem relativeCauchy_strip_apply (hm : IsModulation m) (hsurj : Surjective m)
    {a b u v : ℝ} (hau : a < u) (huv : u < v) (hvb : v < b)
    (Φ : relativeTensor (Ioo a b)) (N : ℕ) (z : ℂ) (hu : z.re ≠ u) (hv : z.re ≠ v) (χ : Γ) :
    let f := fun s ↦ relativeCauchyTensorValue m hm hsurj (Ioo a b) isOpen_Ioo ordConnected_Ioo
      (nonempty_Ioo.mpr (hau.trans (huv.trans hvb))) Φ s χ
    normalizedCauchyIntegral f N v z - normalizedCauchyIntegral f N u z =
      if z.re ∈ Ioo u v then iteratedDeriv N f z else 0 := by
  let hne := nonempty_Ioo.mpr (hau.trans (huv.trans hvb))
  let j := (existsUnique_relativeCauchyRealization m hm hsurj (Ioo a b)
    isOpen_Ioo ordConnected_Ioo hne).exists.choose
  let f := j Φ χ
  change normalizedCauchyIntegral f.val N v z - normalizedCauchyIntegral f.val N u z =
    if z.re ∈ Ioo u v then iteratedDeriv N f.val z else 0
  let ε := min (u - a) (b - v) / 2
  have hε : 0 < ε := half_pos (lt_min (sub_pos.mpr hau) (sub_pos.mpr hvb))
  have hleft : a ≤ u - ε := by dsimp [ε]; linarith [min_le_left (u - a) (b - v)]
  have hright : v + ε ≤ b := by dsimp [ε]; linarith [min_le_right (u - a) (b - v)]
  have hf := relativeCauchy_strip_apply_schwartz hleft (show u - ε < v + ε by linarith) hright f
  have hu' : u - ε + ε = u := sub_add_cancel u ε
  have hv' : v + ε - ε = v := add_sub_cancel_right v ε
  have hwidth : u - ε + ε < v + ε - ε := by simpa only [hu', hv'] using huv
  by_cases hz : z.re ∈ Ioo u v
  · rw [ite_eq_left hz]
    have hin : z.re ∈ Ioo (u - ε + ε) (v + ε - ε) := by simpa only [hu', hv'] using hz
    simpa only [hu', hv'] using asymptoticCauchy_eq_iteratedDeriv hf ε hε hwidth N z hin
  · rw [ite_eq_right hz]
    have hout : z.re ∉ Icc u v := fun h ↦ hz ⟨lt_of_le_of_ne h.1 hu.symm, lt_of_le_of_ne h.2 hv⟩
    have hout' : z.re ∉ Icc (u - ε + ε) (v + ε - ε) := by simpa only [hu', hv'] using hout
    simpa only [hu', hv'] using asymptoticCauchy_eq_zero hf ε hε hwidth N z hout'

/-- The squared norm of the first-order kernel integrates to `π / (z.re - u)`
on a line strictly to the left of the pole. -/
private theorem relativeCauchy_leftHalfPlane_apply_kernel_sq (z : ℂ) (u : ℝ) (hu : u < z.re) :
    (∫ y : ℝ, ‖(verticalPoint u y - z)⁻¹‖ ^ 2) = Real.pi / (z.re - u) := by
  let d := z.re - u
  have hd : 0 < d := sub_pos.mpr hu
  have hkernel (y : ℝ) :
      ‖(verticalPoint u y - z)⁻¹‖ ^ 2 =
        (d ^ 2)⁻¹ * (1 + (d⁻¹ * (y - z.im)) ^ 2)⁻¹ := by
    have hnorm : ‖verticalPoint u y - z‖ ^ 2 = d ^ 2 + (y - z.im) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [d, pow_two, sub_mul, mul_sub]
      ring
    rw [norm_inv, inv_pow, hnorm]
    field_simp [hd.ne']
  simp_rw [hkernel]
  rw [integral_const_mul,
    integral_sub_right_eq_self (fun y : ℝ ↦ (1 + (d⁻¹ * y) ^ 2)⁻¹) z.im,
    integral_univ_inv_one_add_mul_sq, abs_of_pos (inv_pos.mpr hd)]
  change (d ^ 2)⁻¹ * (Real.pi / d⁻¹) = Real.pi / d
  field_simp [hd.ne']

/-- Cauchy–Schwarz makes the moving left integral tend to zero under the Hardy bound.
Once the line is at distance at least one, the first-order kernel bounds all higher orders. -/
private theorem relativeCauchy_leftHalfPlane_apply_tendsto {f : ℂ → ℂ} {v : ℝ}
    (hHardy : MemLeftHardy f v 2) (N : ℕ) (z : ℂ) :
    Tendsto (fun u : ℝ ↦ normalizedCauchyIntegral f N u z) atBot (𝓝 0) := by
  obtain ⟨_, _, C, hC⟩ := hHardy
  have hdlim : Tendsto (fun u : ℝ ↦ z.re - u) atBot atTop := by
    simpa only [sub_eq_add_neg] using
      tendsto_atTop_add_const_left _ z.re
        (tendsto_neg_atBot_atTop : Tendsto (fun u : ℝ ↦ -u) atBot atTop)
  have hlim : Tendsto (fun u : ℝ ↦ (C : ℝ) * Real.sqrt (Real.pi / (z.re - u))) atBot (𝓝 0) := by
    have h := (tendsto_const_nhds (x := Real.pi)).div_atTop hdlim
    simpa only [Function.comp_apply, Real.sqrt_zero, mul_zero] using
      (Real.continuous_sqrt.continuousAt.tendsto.comp h).const_mul (C : ℝ)
  suffices h : Tendsto (fun u : ℝ ↦ ∫ y : ℝ, cauchyKernel f N z (verticalPoint u y)) atBot (𝓝 0) by
    simpa only [verticalLineIntegral, mul_zero] using
      (h.const_mul Complex.I).const_mul ((N.factorial : ℂ) / (2 * (Real.pi : ℂ) * Complex.I))
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_lt_atBot v, hdlim.eventually_ge_atTop 1] with u huv hd
  let w (y : ℝ) := verticalPoint u y - z
  let g (y : ℝ) := (w y)⁻¹
  have hsep (y : ℝ) : z.re - u ≤ ‖w y‖ := by
    simpa only [w, Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re,
      Complex.ofReal_im, neg_zero, add_zero, abs_sub_comm u z.re,
      abs_of_nonneg (by linarith : 0 ≤ z.re - u)] using Complex.abs_re_le_norm (w y)
  have hw (y : ℝ) : 1 ≤ ‖w y‖ := hd.trans (hsep y)
  have hg : Continuous g := Continuous.inv₀ (by dsimp only [w]; fun_prop)
    (fun y ↦ norm_pos_iff.mp (zero_lt_one.trans_le (hw y)))
  have hnorm : eLpNorm (verticalTrace f u) 2 volume ≤ C := by
    simpa only [ENNReal.ofReal_ofNat] using hC u huv
  have hLp : MemLp (verticalTrace f u) 2 volume :=
    memLp_iff.mpr (hnorm.trans_lt ENNReal.coe_lt_top)
  have hsq : (∫ y : ℝ, ‖g y‖ ^ 2) = Real.pi / (z.re - u) :=
    relativeCauchy_leftHalfPlane_apply_kernel_sq z u (by linarith)
  have hgLp : MemLp g 2 volume :=
    (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).2
      (.of_integral_ne_zero (by rw [hsq]; exact div_ne_zero Real.pi_ne_zero (by linarith)))
  have hbound : Real.sqrt (∫ y : ℝ, ‖f (verticalPoint u y)‖ ^ 2) ≤ (C : ℝ) := by
    apply ENNReal.ofReal_le_coe.mp
    simpa only [hLp.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num),
      ENNReal.toReal_ofNat, inv_eq_one_div, Real.rpow_two, ← Real.sqrt_eq_rpow] using hnorm
  have hHolder := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (by simpa only [ENNReal.ofReal_ofNat] using hLp :
      MemLp (verticalTrace f u) (ENNReal.ofReal 2) volume)
    (by simpa only [ENNReal.ofReal_ofNat] using hgLp : MemLp g (ENNReal.ofReal 2) volume)
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at hHolder
  calc
    _ ≤ ∫ y : ℝ, ‖f (verticalPoint u y)‖ * ‖g y‖ := by
      apply norm_integral_le_of_norm_le
        (by
          have hh := hLp.norm.mul hgLp.norm (r := 1)
          exact memLp_one_iff_integrable.mp hh)
      apply Eventually.of_forall
      intro y
      change ‖f (verticalPoint u y) / w y ^ (N + 1)‖ ≤ _
      rw [norm_div, norm_pow, show ‖g y‖ = ‖w y‖⁻¹ from norm_inv _, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left
        (inv_anti₀ (lt_of_lt_of_le zero_lt_one (hw y)) (le_self_pow₀ (hw y) (Nat.succ_ne_zero N)))
        (norm_nonneg _)
    _ ≤ Real.sqrt (∫ y : ℝ, ‖f (verticalPoint u y)‖ ^ 2) * Real.sqrt (Real.pi / (z.re - u)) := by
      simpa only [hsq] using hHolder
    _ ≤ _ := mul_le_mul_of_nonneg_right hbound (Real.sqrt_nonneg _)

/-- A Schwartz–Bergman coordinate has the decay required on every bounded substrip. -/
private theorem relativeCauchy_leftHalfPlane_apply_strip {a b : ℝ}
    (f : SchwartzBergman (Iio b)) (hab : a < b) :
    UniformlySchwartzOnStrip f.val a b := by
  refine ⟨hab, f.property.2.1.mono (preimage_mono Ioo_subset_Iio_self), fun η hη hwidth M _ ↦ ?_⟩
  have hsub : Icc (a + η) (b - η) ⊆ Iio b := fun _ hx ↦ hx.2.trans_lt (sub_lt_self _ hη)
  obtain ⟨C, hC⟩ := f.property.2.2 _ _ hwidth.le hsub M
  refine ⟨max C 1, zero_lt_one.trans_le (le_max_right _ _), ?_⟩
  filter_upwards [tendsto_comap.eventually (eventually_gt_atTop (0 : ℝ))] with y hy σ hσ
  let w : ℂ := verticalPoint σ y
  have hmem : w.re ∈ Icc (a + η) (b - η) := by simpa [w] using hσ
  have him : |y| ≤ ‖w‖ := by simpa [w] using Complex.abs_im_le_norm w
  change ‖f.val w‖ ≤ _
  rw [le_div_iff₀ (pow_pos hy _), mul_comm]
  calc
    |y| ^ M * ‖f.val w‖ ≤ ‖w‖ ^ M * ‖f.val w‖ :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) him _) (norm_nonneg _)
    _ = ‖w ^ M * f.val w‖ := by rw [norm_mul, norm_pow]
    _ ≤ max C 1 := (hC ⟨w, hmem, rfl⟩).trans (le_max_left _ _)

/-- Paper: Theorem B.2.3.1(2), p. 735. Under characterwise Hardy bounds, the
single normalized integral at each character recovers its derivative on the
interior side and vanishes on the exterior side. -/
theorem relativeCauchy_leftHalfPlane_apply (hm : IsModulation m) (hsurj : Surjective m)
    (b : ℝ) (Φ : relativeTensor (Iio b))
    (hHardy : ∀ χ : Γ, ∀ δ > 0,
      MemLeftHardy (fun s ↦ relativeCauchyTensorValue m hm hsurj (Iio b)
        isOpen_Iio ordConnected_Iio nonempty_Iio Φ s χ) (b - δ) 2)
    (ε : ℝ) (hε : 0 < ε) (N : ℕ) (z : ℂ) (hz : z.re ≠ b - ε) (χ : Γ) :
    let f := fun s ↦ relativeCauchyTensorValue m hm hsurj (Iio b)
      isOpen_Iio ordConnected_Iio nonempty_Iio Φ s χ
    normalizedCauchyIntegral f N (b - ε) z =
      if z.re < b - ε then iteratedDeriv N f z else 0 := by
  let j := (existsUnique_relativeCauchyRealization m hm hsurj (Iio b)
    isOpen_Iio ordConnected_Iio nonempty_Iio).exists.choose
  let f : SchwartzBergman (Iio b) := j Φ χ
  let J (u : ℝ) := normalizedCauchyIntegral f.val N u z
  let value := if z.re < b - ε then iteratedDeriv N f.val z else 0
  change J (b - ε) = value
  have hlim : Tendsto J atBot (𝓝 0) :=
    relativeCauchy_leftHalfPlane_apply_tendsto (f := f.val) (hHardy χ ε hε) N z
  have heq : (fun u : ℝ ↦ J (b - ε) - J u) =ᶠ[atBot] fun _ ↦ value := by
    filter_upwards [eventually_lt_atBot (min (b - ε) z.re)] with u hu
    have huv := hu.trans_le (min_le_left _ _)
    have huz := hu.trans_le (min_le_right _ _)
    have hwidth : u - ε + ε < b - ε := by rwa [sub_add_cancel]
    have hstrip := relativeCauchy_leftHalfPlane_apply_strip f (a := u - ε) (by linarith)
    by_cases h : z.re < b - ε
    · have hmem : z.re ∈ Ioo (u - ε + ε) (b - ε) := ⟨by rwa [sub_add_cancel], h⟩
      simpa only [J, value, ite_eq_left h, sub_add_cancel] using
        asymptoticCauchy_eq_iteratedDeriv hstrip ε hε hwidth N z hmem
    · have hgt : b - ε < z.re := lt_of_le_of_ne (le_of_not_gt h) hz.symm
      have hmem : z.re ∉ Icc (u - ε + ε) (b - ε) := fun hz' ↦ hgt.not_ge hz'.2
      simpa only [J, value, ite_eq_right h, sub_add_cancel] using
        asymptoticCauchy_eq_zero hstrip ε hε hwidth N z hmem
  have hright : Tendsto (fun u : ℝ ↦ J (b - ε) - J u) atBot (𝓝 (J (b - ε))) := by
    simpa only [sub_zero] using hlim.const_sub (J (b - ε))
  exact tendsto_nhds_unique hright (tendsto_const_nhds.congr' heq.symm)

/-- Evaluation at one character preserves differentiability. -/
private theorem relativeCauchy_selected_eval_differentiableOn
    {A : Type*} [CommGroup A] [TopologicalSpace A] {L : Subgroup A}
    {g : ℂ → SchwartzBruhat L} {U : Set ℂ} (hg : DifferentiableOn ℂ g U) (χ : L) :
    DifferentiableOn ℂ (fun s ↦ g s χ) U := by
  let ev : SchwartzBruhat L →L[ℂ] ℂ :=
    ⟨(LinearMap.proj χ).comp (schwartzBruhatSubmodule L).subtype,
      relativeCauchy_continuous_eval χ⟩
  change DifferentiableOn ℂ (ev ∘ g) U
  intro s hs
  obtain ⟨g', hg'⟩ := hg s hs
  refine ⟨ev.comp g', HasFDerivWithinAt.of_isLittleOTVS ?_⟩
  simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, map_sub] using
    ev.isBigOTVS_comp.trans_isLittleOTVS hg'.isLittleOTVS

/-- A weighted character integral is controlled by a common inverse-square
majorant on a vertical edge separated from the pole. -/
private theorem relativeCauchy_selected_integral_bound
    (g : ℂ → ℂ) (c : ℝ) (z : ℂ) {D w C : ℝ} (hD : 0 < D) (hw : 0 ≤ w)
    (hC : 0 ≤ C) (hsep : D ≤ |c - z.re|)
    (h : ∀ y : ℝ, (1 + |y|) ^ 2 * (w * ‖g (verticalPoint c y)‖) ≤ C) :
    w * ‖∫ y : ℝ, g (verticalPoint c y) / (verticalPoint c y - z)‖ ≤
      ∫ y : ℝ, (C / D) * (1 + y ^ 2)⁻¹ := by
  rw [← Complex.norm_of_nonneg hw, ← norm_mul, ← integral_const_mul]
  apply norm_integral_le_of_norm_le (integrable_inv_one_add_sq.const_mul _)
  refine Eventually.of_forall fun y ↦ ?_
  have hδ : D ≤ ‖verticalPoint c y - z‖ := hsep.trans (by
    simpa only [Complex.sub_re, verticalPoint_re] using
      Complex.abs_re_le_norm (verticalPoint c y - z))
  have hsq : 1 + y ^ 2 ≤ (1 + |y|) ^ 2 := by nlinarith [sq_abs y, abs_nonneg y]
  have hn : w * ‖g (verticalPoint c y)‖ ≤ C / (1 + y ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right hsq (by positivity)).trans (h y)
  rw [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg hw, ← mul_div_assoc]
  calc
    _ ≤ (C / (1 + y ^ 2)) / D := div_le_div₀ (by positivity) hn hD hδ
    _ = _ := by simp only [div_eq_mul_inv]; ring

/-- Take the weighted supremum of the scalar two-line formula on a compact
substrip between the two edge lines. -/
private theorem relativeCauchy_selected_middleBound
    {A : Type*} [CommGroup A] [TopologicalSpace A] {L : Subgroup A}
    {g : ℂ → SchwartzBruhat L} {a u₀ A₀ B₀ v₀ b : ℝ}
    (hau : a < u₀) (huA : u₀ < A₀) (hAB : A₀ ≤ B₀) (hBv : B₀ < v₀) (hvb : v₀ < b)
    (hscalar : ∀ χ : L, UniformlySchwartzOnStrip (fun s ↦ g s χ) a b)
    (p : Seminorm ℂ (SchwartzBruhat L)) (w : L → ℝ) (hw : ∀ χ, 0 ≤ w χ)
    (hp : ∀ q : SchwartzBruhat L, IsLUB (range fun χ ↦ w χ * ‖q χ‖) (p q))
    (C : ℝ) (hC : 0 ≤ C)
    (hedge : ∀ c ∈ ({u₀, v₀} : Set ℝ), ∀ y : ℝ,
      (1 + |y|) ^ 2 * p (g (verticalPoint c y)) ≤ C) :
    ∃ D, ∀ z : ℂ, z.re ∈ Icc A₀ B₀ → p (g z) ≤ D := by
  let δ := min (A₀ - u₀) (v₀ - B₀)
  have hδ : 0 < δ := lt_min (sub_pos.mpr huA) (sub_pos.mpr hBv)
  let R := ∫ y : ℝ, (C / δ) * (1 + y ^ 2)⁻¹
  refine ⟨(R + R) / (2 * Real.pi), fun z hz ↦ (hp (g z)).2 ?_⟩
  rintro _ ⟨χ, rfl⟩
  let f := fun s ↦ g s χ
  have huv := huA.trans (hAB.trans_lt hBv)
  have hz' : z.re ∈ Ioo u₀ v₀ := ⟨huA.trans_le hz.1, hz.2.trans_lt hBv⟩
  obtain ⟨C', hC', hdec⟩ := closedSubstrip_decay (hscalar χ) hau huv.le hvb 1 le_rfl
  have hint (c : ℝ) (hc : c ∈ Ioo a b) (hne : z.re ≠ c) :
      Complex.VerticalIntegrable (fun s ↦ f s / (s - z)) c := by
    simpa only [zero_add, pow_one] using
      cauchyKernel_verticalIntegrable_on_strip (hscalar χ) c hc 0 z hne
  have hEq := verticalCauchyIntegral_sub_eq (hscalar χ).2.1 hau hvb hz' hC'.le
    (by simpa only [pow_one] using hdec)
    (hint u₀ ⟨hau, huv.trans hvb⟩ hz'.1.ne')
    (hint v₀ ⟨hau.trans huv, hvb⟩ hz'.2.ne)
  have hbound (c : ℝ) (hc : c ∈ ({u₀, v₀} : Set ℝ)) (hsep : δ ≤ |c - z.re|) :
      w χ * ‖∫ y : ℝ, f (verticalPoint c y) / (verticalPoint c y - z)‖ ≤ R :=
    relativeCauchy_selected_integral_bound f c z hδ (hw χ) hC hsep fun y ↦
      (mul_le_mul_of_nonneg_left ((hp _).1 (mem_range_self χ)) (by positivity)).trans
        (hedge c hc y)
  have hdu : δ ≤ |u₀ - z.re| := by
    rw [abs_of_nonpos (sub_nonpos.mpr hz'.1.le)]
    dsimp [δ]
    linarith [min_le_left (A₀ - u₀) (v₀ - B₀), hz.1]
  have hdv : δ ≤ |v₀ - z.re| := by
    rw [abs_of_nonneg (sub_nonneg.mpr hz'.2.le)]
    dsimp [δ]
    linarith [min_le_right (A₀ - u₀) (v₀ - B₀), hz.2]
  rw [le_div_iff₀ (by positivity)]
  calc
    (w χ * ‖g z χ‖) * (2 * Real.pi) = w χ * ‖2 * (Real.pi : ℂ) * f z‖ := by
      simp only [norm_mul, Complex.norm_two, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, f]
      ring
    _ ≤ R + R := by
      rw [← hEq]
      exact (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (hw χ)).trans
        (by rw [mul_add]; exact add_le_add (hbound v₀ (by simp) hdv) (hbound u₀ (by simp) hdu))

/-- Weight by a polynomial and recover stage decay from the scalar Cauchy
representation and the two original stage estimates. -/
private theorem relativeCauchy_selected_stageDecay
    {A : Type*} [CommGroup A] [TopologicalSpace A] {L : Subgroup A}
    [DiscreteTopology L] (hL : L.FG) (g : ℂ → SchwartzBruhat L)
    {a a' u₀ v₀ b' b : ℝ}
    (hau : a < u₀) (hua : u₀ < a') (hab : a' < b') (hbv : b' < v₀) (hvb : v₀ < b)
    (hg : DifferentiableOn ℂ g (openStrip a b))
    (hLeft : CharacterStageStripDecay L (Ioo a a') g)
    (hRight : CharacterStageStripDecay L (Ioo b' b) g)
    (T : ℤ → ℝ) (hMono : StrictMono T) (hInf : Tendsto (fun k ↦ |T k|) atAbsInfty atTop)
    (hHeight : ∀ (χ : L) (M : ℕ), 1 ≤ M → ∃ C > (0 : ℝ),
      ∀ᶠ k : ℤ in atAbsInfty, ∀ σ ∈ Icc u₀ v₀,
        ‖g (verticalPoint σ (T k)) χ‖ ≤ C / (1 + |T k|) ^ M) :
    CharacterStageStripDecay L (Ioo a b) g := by
  have hab' := hau.trans (hua.trans (hab.trans (hbv.trans hvb)))
  let A₀ := (u₀ + a') / 2
  let B₀ := (b' + v₀) / 2
  have huA : u₀ < A₀ := by dsimp [A₀]; linarith
  have hAa : A₀ < a' := by dsimp [A₀]; linarith
  have hbB : b' < B₀ := by dsimp [B₀]; linarith
  have hBv : B₀ < v₀ := by dsimp [B₀]; linarith
  have hAB := hAa.trans (hab.trans hbB)
  obtain ⟨_, ⟨S⟩⟩ := Group.fg_iff_nonempty_finite_generators.mp
    ((Group.fg_iff_subgroup_fg L).mpr hL)
  obtain ⟨p, hp, hLUB⟩ := exists_characterStage_wordLength_seminorms S
  intro c d hcd hsub q hq M
  let shift : ℝ := a - 1
  let K : ℝ := b - shift + 1
  have hK : 0 ≤ K := by dsimp [K, shift]; linarith
  let P (s : ℂ) := (s - (shift : ℂ)) ^ M
  let f (s : ℂ) := P s • g s
  have hP (σ y : ℝ) (hσ : σ ∈ Icc a b) :
      ‖P (verticalPoint σ y)‖ ≤ K ^ M * (1 + |y|) ^ M := by
    rw [show P (verticalPoint σ y) = (verticalPoint (σ - shift) y) ^ M by
      push_cast; dsimp [P]; congr 1; ring, norm_pow, ← mul_pow]
    apply pow_le_pow_left₀ (norm_nonneg _) _ M
    calc
      ‖verticalPoint (σ - shift) y‖ ≤ |σ - shift| + |y| := by
        simpa only [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, mul_one]
          using norm_add_le ((σ - shift : ℝ) : ℂ) ((y : ℂ) * Complex.I)
      _ ≤ K * (1 + |y|) := by
        have hl : 0 ≤ σ - shift := by dsimp [shift]; linarith [hσ.1]
        rw [abs_of_nonneg hl]
        dsimp [K, shift]
        nlinarith [hσ.2, mul_nonneg (sub_nonneg.mpr hab'.le) (abs_nonneg y)]
  have hf (χ : L) : DifferentiableOn ℂ (fun s ↦ f s χ) (openStrip a b) := by
    change DifferentiableOn ℂ (fun s ↦ P s * g s χ) (openStrip a b)
    exact (((differentiable_id.sub_const (shift : ℂ)).pow M).differentiableOn).mul
      (relativeCauchy_selected_eval_differentiableOn hg χ)
  have hWeight {I : Set ℝ} (hI : I ⊆ Icc a b)
      (hDecay : CharacterStageStripDecay L I g) : CharacterStageStripDecay L I f := by
    intro l r hlr hlrI s hs n
    obtain ⟨C, hC⟩ := hDecay l r hlr hlrI s hs (n + M)
    refine ⟨K ^ M * C, fun σ hσ y ↦ ?_⟩
    change (1 + |y|) ^ n * s (P (verticalPoint σ y) • g (verticalPoint σ y)) ≤ _
    rw [map_smul_eq_mul]
    calc
      _ ≤ (1 + |y|) ^ n * ((K ^ M * (1 + |y|) ^ M) * s (g (verticalPoint σ y))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (hP σ y (hI (hlrI hσ))) (apply_nonneg _ _)) (by positivity)
      _ = K ^ M * ((1 + |y|) ^ (n + M) * s (g (verticalPoint σ y))) := by rw [pow_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hC σ hσ y) (pow_nonneg hK _)
  have hLeft' := hWeight (fun _ hx ↦ Ioo_subset_Icc_self
    (Ioo_subset_Ioo_right (hab.trans (hbv.trans hvb)).le hx)) hLeft
  have hRight' := hWeight (fun _ hx ↦ Ioo_subset_Icc_self
    (Ioo_subset_Ioo_left (hau.trans (hua.trans hab)).le hx)) hRight
  have hScalar (χ : L) : UniformlySchwartzOnStrip (fun s ↦ f s χ) a b := by
    apply uniformlySchwartzOnStrip_of_selectedHeights hau hua hab hbv hvb
      (hf χ)
      (relativeCauchy_scalarDecay (hau.trans hua) hLeft' χ ((hf χ).mono (preimage_mono
        (Ioo_subset_Ioo_right (hab.trans (hbv.trans hvb)).le))))
      (relativeCauchy_scalarDecay (hbv.trans hvb) hRight' χ ((hf χ).mono (preimage_mono
        (Ioo_subset_Ioo_left (hau.trans (hua.trans hab)).le)))) T hMono hInf
    intro n hn
    obtain ⟨C, hC, hT⟩ := hHeight χ (M + n) (by omega)
    refine ⟨K ^ M * C + 1, by positivity, ?_⟩
    filter_upwards [hT, hInf.eventually (eventually_gt_atTop 0)] with k hk hkpos σ hσ
    have ha : σ ∈ Icc a b := Icc_subset_Icc hau.le hvb.le hσ
    have hpos : 0 < 1 + |T k| := by positivity
    change ‖P (verticalPoint σ (T k)) * g (verticalPoint σ (T k)) χ‖ ≤ _
    rw [norm_mul]
    calc
      _ ≤ (K ^ M * (1 + |T k|) ^ M) * (C / (1 + |T k|) ^ (M + n)) :=
        mul_le_mul (hP σ _ ha) (hk σ hσ) (norm_nonneg _) (by positivity)
      _ = K ^ M * C / (1 + |T k|) ^ n := by
        rw [pow_add]; field_simp
      _ ≤ _ := div_le_div₀ (by positivity) (by linarith) (pow_pos hkpos _)
        (pow_le_pow_left₀ (abs_nonneg _) (le_add_of_nonneg_left zero_le_one) _)
  have hmiddle (j : ℕ) : ∃ C, ∀ σ ∈ Icc A₀ B₀, ∀ y : ℝ,
      (1 + |y|) ^ M * p j (g (verticalPoint σ y)) ≤ C := by
    obtain ⟨Cl, hCl⟩ := hLeft' u₀ u₀ le_rfl
      (Icc_subset_Ioo hau hua) (p j) (hp.continuous_seminorm j) 2
    obtain ⟨Cr, hCr⟩ := hRight' v₀ v₀ le_rfl
      (Icc_subset_Ioo hbv hvb) (p j) (hp.continuous_seminorm j) 2
    obtain ⟨D, hD⟩ := relativeCauchy_selected_middleBound hau huA hAB.le hBv hvb hScalar
      (p j) (fun χ ↦ (1 + (S.wordLength χ : ℝ)) ^ j) (fun _ ↦ by positivity) (hLUB j)
      (max 0 (max Cl Cr)) (le_max_left _ _) (by
        intro e he y
        rcases (show e = u₀ ∨ e = v₀ by simpa using he) with he | he
        · rw [he]
          exact (hCl u₀ ⟨le_rfl, le_rfl⟩ y).trans ((le_max_left _ _).trans (le_max_right _ _))
        · rw [he]
          exact (hCr v₀ ⟨le_rfl, le_rfl⟩ y).trans ((le_max_right _ _).trans (le_max_right _ _)))
    refine ⟨2 ^ M * D, fun σ hσ y ↦ ?_⟩
    have hre : 1 ≤ ‖verticalPoint σ y - (shift : ℂ)‖ := by
      have h := Complex.re_le_norm (verticalPoint σ y - (shift : ℂ))
      rw [Complex.sub_re, verticalPoint_re, Complex.ofReal_re] at h
      dsimp [shift] at h
      linarith [hσ.1, hau, huA]
    have him : |y| ≤ ‖verticalPoint σ y - (shift : ℂ)‖ := by
      simpa only [Complex.sub_im, Complex.ofReal_im, sub_zero, verticalPoint_im] using
        Complex.abs_im_le_norm (verticalPoint σ y - (shift : ℂ))
    have hz : (verticalPoint σ y).re ∈ Icc A₀ B₀ := by simpa only [verticalPoint_re] using hσ
    calc
      _ ≤ (2 * ‖verticalPoint σ y - (shift : ℂ)‖) ^ M * p j (g (verticalPoint σ y)) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) _)
          (apply_nonneg _ _)
      _ = 2 ^ M * p j (f (verticalPoint σ y)) := by
        dsimp [f, P]
        rw [map_smul_eq_mul, norm_pow, mul_pow, mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hD _ hz) (by positivity)
  refine hp.induction_add_of_continuous (motive := fun s ↦ ∃ C, ∀ σ ∈ Icc c d, ∀ y : ℝ,
    (1 + |y|) ^ M * s (g (verticalPoint σ y)) ≤ C) ?_ ?_ ?_ ?_ ?_ hq
  · intro j
    obtain ⟨Lm, hLm⟩ := hLeft (min c A₀) A₀ (min_le_right _ _)
      (Icc_subset_Ioo (lt_min (hsub ⟨le_rfl, hcd⟩).1 (hau.trans huA)) hAa)
      (p j) (hp.continuous_seminorm j) M
    obtain ⟨Rm, hRm⟩ := hRight B₀ (max d B₀) (le_max_right _ _)
      (Icc_subset_Ioo hbB (max_lt (hsub ⟨hcd, le_rfl⟩).2 (hBv.trans hvb)))
      (p j) (hp.continuous_seminorm j) M
    obtain ⟨Cm, hCm⟩ := hmiddle j
    refine ⟨max (max Lm Rm) Cm, fun σ hσ y ↦ ?_⟩
    by_cases hl : σ ≤ A₀
    · exact (hLm σ ⟨(min_le_left _ _).trans hσ.1, hl⟩ y).trans
        ((le_max_left _ _).trans (le_max_left _ _))
    by_cases hr : B₀ ≤ σ
    · exact (hRm σ ⟨hr, hσ.2.trans (le_max_left _ _)⟩ y).trans
        ((le_max_right _ _).trans (le_max_left _ _))
    · exact (hCm σ ⟨le_of_not_ge hl, le_of_not_ge hr⟩ y).trans (le_max_right _ _)
  · exact ⟨0, by simp⟩
  · rintro r s ⟨Cr, hr⟩ ⟨Cs, hs⟩
    exact ⟨Cr + Cs, fun σ hσ y ↦ by
      rw [add_apply, mul_add]
      exact add_le_add (hr σ hσ y) (hs σ hσ y)⟩
  · rintro r s hrs ⟨C, hC⟩
    exact ⟨C, fun σ hσ y ↦ (mul_le_mul_of_nonneg_left (hrs _) (by positivity)).trans (hC σ hσ y)⟩
  · rintro r C ⟨Cr, hr⟩
    refine ⟨(C : ℝ) * Cr, fun σ hσ y ↦ ?_⟩
    change (1 + |y|) ^ M * ((C : ℝ) * r (g (verticalPoint σ y))) ≤ _
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hr σ hσ y) C.coe_nonneg

/-- Paper: Corollary B.2.3.2, p. 737. Stage decay near both edges and
characterwise decay on one common sequence of horizontal segments give the
two-line identities in the stage and at each character on every permitted pair of lines. -/
theorem relativeCauchy_strip_of_selectedHeights (hΛ : Λ.FG) (hm : IsModulation m)
    (hsurj : Surjective m) {a a' u₀ v₀ b' b : ℝ}
    (hau : a < u₀) (hua : u₀ < a') (hab : a' < b') (hbv : b' < v₀) (hvb : v₀ < b)
    (hF : DifferentiableOn ℂ F (openStrip a b))
    (hLeft : CharacterStageStripDecay Λ (Ioo a a') F)
    (hRight : CharacterStageStripDecay Λ (Ioo b' b) F)
    (T : ℤ → ℝ) (hMono : StrictMono T) (hInf : Tendsto (fun k ↦ |T k|) atAbsInfty atTop)
    (hHeight : ∀ (χ : Λ) (M : ℕ), 1 ≤ M → ∃ C > (0 : ℝ),
      ∀ᶠ k : ℤ in atAbsInfty, ∀ σ ∈ Icc u₀ v₀,
        ‖F (verticalPoint σ (T k)) χ‖ ≤ C / (1 + |T k|) ^ M)
    (u v : ℝ) (hu : a < u) (huv : u < v) (hv : v < b) (N : ℕ) (z : ℂ)
    (hzu : z.re ≠ u) (hzv : z.re ≠ v) :
    ∃ Ju Jv : SchwartzBruhat Λ,
      HasCharacterCauchyIntegral F N u z Ju ∧ HasCharacterCauchyIntegral F N v z Jv ∧
      (Jv - Ju = if z.re ∈ Ioo u v then (deriv^[N] F) z else 0) ∧
      ∀ χ : Λ, let f := fun s ↦ F s χ
        normalizedCauchyIntegral f N v z - normalizedCauchyIntegral f N u z =
          if z.re ∈ Ioo u v then iteratedDeriv N f z else 0 := by
  let : CompactSpace m.toMonoidHom.ker := isCompact_iff_compactSpace.mp hm.isCompact_ker
  let : DiscreteTopology Γ := inferInstance
  have hDecay := relativeCauchy_selected_stageDecay hΛ F hau hua hab hbv hvb hF hLeft hRight
    T hMono hInf hHeight
  obtain ⟨Ju, hJu⟩ := exists_characterCauchyIntegral m F hΛ hm hsurj (Ioo a b)
    isOpen_Ioo ordConnected_Ioo hF hDecay N u ⟨hu, huv.trans hv⟩ z hzu
  obtain ⟨Jv, hJv⟩ := exists_characterCauchyIntegral m F hΛ hm hsurj (Ioo a b)
    isOpen_Ioo ordConnected_Ioo hF hDecay N v ⟨hu.trans huv, hv⟩ z hzv
  have hout (hz : z.re ∉ Ioo u v) : z.re ∉ Icc u v :=
    fun h ↦ hz ⟨h.1.lt_of_ne hzu.symm, h.2.lt_of_ne hzv⟩
  refine ⟨Ju, Jv, hJu, hJv, ?_, fun χ ↦ ?_⟩
  · by_cases hz : z.re ∈ Ioo u v
    · rw [ite_eq_left hz]
      exact relativeCauchy_strip_eq_deriv m F hΛ hm hsurj hu huv hv hF hDecay hJu hJv hz
    · rw [ite_eq_right hz]
      exact relativeCauchy_strip_eq_zero m F hΛ hm hsurj hu huv hv hF hDecay hJu hJv (hout hz)
  · dsimp only
    let ε := min (u - a) (b - v) / 2
    have hε : 0 < ε := half_pos (lt_min (sub_pos.mpr hu) (sub_pos.mpr hv))
    have hl : a ≤ u - ε := by dsimp [ε]; linarith [min_le_left (u - a) (b - v)]
    have hr : v + ε ≤ b := by dsimp [ε]; linarith [min_le_right (u - a) (b - v)]
    have hsub := Ioo_subset_Ioo hl hr
    have hχ := relativeCauchy_scalarDecay (show u - ε < v + ε by linarith)
      (fun c d hcd hI ↦ hDecay c d hcd (hI.trans hsub)) χ
      (relativeCauchy_selected_eval_differentiableOn (hF.mono (preimage_mono hsub)) χ)
    have he₁ : u - ε + ε = u := sub_add_cancel _ _
    have he₂ : v + ε - ε = v := add_sub_cancel_right _ _
    have hwidth : u - ε + ε < v + ε - ε := by rwa [he₁, he₂]
    by_cases hz : z.re ∈ Ioo u v
    · rw [ite_eq_left hz]
      simpa only [he₁, he₂] using
        asymptoticCauchy_eq_iteratedDeriv hχ ε hε hwidth N z (by rwa [he₁, he₂])
    · rw [ite_eq_right hz]
      simpa only [he₁, he₂] using
        asymptoticCauchy_eq_zero hχ ε hε hwidth N z (by rw [he₁, he₂]; exact hout hz)

end RelativeCauchy

end RiemannMasullo
