module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Half-line integrals of powers against complex exponentials

`∫_{t > 0} t ^ n e^(-z t) dt = n! / z ^ (n + 1)` for `Re z > 0`, and consequently the Fourier
transform of the one-sided profile `1_{t > 0} t ^ (p - 1) e^(-t) / (p - 1)!` is
`(1 + 2π i ξ) ^ (-p)`.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Complex
open scoped Topology FourierTransform

namespace RiemannMasullo

/-- A power times a decaying complex exponential is integrable on the positive half-line. -/
theorem integrableOn_pow_mul_cexp_neg {z : ℂ} (hz : 0 < z.re) (k : ℕ) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ k * cexp (-(z * t))) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (k : ℝ)) (b := z.re)
    (by have := (Nat.cast_nonneg k : (0 : ℝ) ≤ k); linarith) one_pos hz
  refine Integrable.mono' h (by fun_prop) (ae_restrict_of_forall_mem measurableSet_Ioi
    fun t (ht : 0 < t) ↦ le_of_eq ?_)
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.le, Complex.norm_exp,
    Real.rpow_natCast, Real.rpow_one]
  congr 2
  simp

/-- `∫_{t > 0} t ^ n e^(-z t) dt = n! / z ^ (n + 1)` for `Re z > 0`. -/
theorem integral_Ioi_pow_mul_cexp_neg {z : ℂ} (hz : 0 < z.re) (n : ℕ) :
    ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ n * cexp (-(z * t)) = (n.factorial : ℂ) / z ^ (n + 1) := by
  have hz0 : z ≠ 0 := fun h ↦ by rw [h, zero_re] at hz; exact lt_irrefl 0 hz
  induction n with
  | zero =>
    have h := integral_exp_mul_complex_Ioi (a := -z) (by simpa using hz) 0
    simp only [neg_mul, ofReal_zero, mul_zero, Complex.exp_zero] at h
    simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, zero_add, pow_one]
    rw [h]
    field_simp
  | succ n ih =>
    let u : ℝ → ℂ := fun t ↦ (t : ℂ) ^ (n + 1)
    let u' : ℝ → ℂ := fun t ↦ ((n + 1 : ℕ) : ℂ) * (t : ℂ) ^ n
    let v : ℝ → ℂ := fun t ↦ -cexp (-(z * t)) / z
    let v' : ℝ → ℂ := fun t ↦ cexp (-(z * t))
    have hu : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt u (u' t) t := fun t _ ↦ by
      simpa [u, u'] using (hasDerivAt_pow (n + 1) (t : ℂ)).comp_ofReal
    have hv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt v (v' t) t := fun t _ ↦ by
      have h1 : HasDerivAt (fun w : ℂ ↦ -(z * w)) (-z) (t : ℂ) := by
        simpa using (hasDerivAt_id (t : ℂ)).const_mul (-z)
      have h2 := ((h1.cexp).comp_ofReal).neg.div_const z
      convert h2 using 1
      simp only [v']
      field_simp
    have hint1 : IntegrableOn (u * v') (Ioi 0) := integrableOn_pow_mul_cexp_neg hz (n + 1)
    have hint2 : IntegrableOn (u' * v) (Ioi 0) := by
      have : IntegrableOn (fun t : ℝ ↦ (((n + 1 : ℕ) : ℂ)) * (-1 / z) *
          ((t : ℂ) ^ n * cexp (-(z * t)))) (Ioi 0) :=
        (integrableOn_pow_mul_cexp_neg hz n).const_mul _
      refine this.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
      simp only [Pi.mul_apply, u']
      ring
    have hcont : Continuous (u * v) := by
      simp only [u, v]; fun_prop
    have hzero : Tendsto (u * v) (𝓝[>] 0) (𝓝 0) := by
      have := hcont.tendsto 0
      simp only [Pi.mul_apply, u, v, ofReal_zero, ne_eq, Nat.add_eq_zero_iff, one_ne_zero,
        and_false, not_false_eq_true, zero_pow, zero_mul] at this
      exact this.mono_left nhdsWithin_le_nhds
    have hinf : Tendsto (u * v) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((n + 1 : ℕ) : ℝ) z.re hz).div_const
        ‖z‖
      rw [zero_div] at h
      refine h.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with t ht
      simp only [Pi.mul_apply, u, v]
      rw [norm_mul, norm_div, norm_neg, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.le,
        Complex.norm_exp, Real.rpow_natCast]
      have : (-(z * (t : ℂ))).re = -z.re * t := by simp
      rw [this]
      ring
    have hparts := integral_Ioi_mul_deriv_eq_deriv_mul hu hv hint1 hint2 hzero hinf
    have hcalc : (∫ t in Ioi (0 : ℝ), u' t * v t) =
        -((((n + 1 : ℕ) : ℂ)) / z) * ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ n * cexp (-(z * t)) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
      simp only [u']
      ring
    change (∫ t in Ioi (0 : ℝ), u t * v' t) = _
    rw [hparts, hcalc, ih, Nat.factorial_succ]
    push_cast
    field_simp
    ring

/-- The Fourier transform of `1_{t > 0} t ^ (p - 1) e^(-t) / (p - 1)!` is `(1 + 2π i ξ) ^ (-p)`. -/
theorem fourier_oneSidedGammaProfile (p : ℕ) (hp : 1 ≤ p) (ξ : ℝ) :
    𝓕 (fun t : ℝ ↦ (Ioi (0 : ℝ)).indicator
        (fun t ↦ (t : ℂ) ^ (p - 1) * cexp (-(t : ℂ)) / ((p - 1).factorial : ℂ)) t) ξ =
      (1 + 2 * Real.pi * I * ξ) ^ (-(p : ℤ)) := by
  set z : ℂ := 1 + 2 * Real.pi * I * ξ with hzdef
  have hz : 0 < z.re := by simp [z]
  rw [Real.fourier_eq']
  have key : (fun t : ℝ ↦ cexp (((-2 * Real.pi * inner ℝ t ξ : ℝ) : ℂ) * I) •
      (Ioi (0 : ℝ)).indicator (fun t ↦ (t : ℂ) ^ (p - 1) * cexp (-(t : ℂ)) /
        ((p - 1).factorial : ℂ)) t) =
      (Ioi (0 : ℝ)).indicator (fun t : ℝ ↦ ((p - 1).factorial : ℂ)⁻¹ *
        ((t : ℂ) ^ (p - 1) * cexp (-(z * t)))) := by
    funext t
    by_cases ht : t ∈ Ioi (0 : ℝ)
    · rw [indicator_of_mem ht, indicator_of_mem ht, smul_eq_mul]
      have he : cexp (((-2 * Real.pi * inner ℝ t ξ : ℝ) : ℂ) * I) * cexp (-(t : ℂ)) =
          cexp (-(z * t)) := by
        rw [← Complex.exp_add]
        congr 1
        simp only [z, Real.inner_apply]
        push_cast
        ring
      rw [div_eq_mul_inv, ← he]
      ring
    · rw [indicator_of_notMem ht, indicator_of_notMem ht, smul_zero]
  rw [key, integral_indicator measurableSet_Ioi, integral_const_mul,
    integral_Ioi_pow_mul_cexp_neg hz, Nat.sub_add_cancel hp]
  have hz0 : z ≠ 0 := fun h ↦ by rw [h, zero_re] at hz; exact lt_irrefl 0 hz
  have hf : ((p - 1).factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  rw [zpow_neg, zpow_natCast]
  field_simp

/-- The one-sided profile `1_{t > 0} t ^ (p - 1) e^(-t) / (p - 1)!` is integrable. -/
theorem integrable_oneSidedGammaProfile (p : ℕ) :
    Integrable (fun t : ℝ ↦ (Ioi (0 : ℝ)).indicator
      (fun t ↦ (t : ℂ) ^ (p - 1) * cexp (-(t : ℂ)) / ((p - 1).factorial : ℂ)) t) := by
  rw [integrable_indicator_iff measurableSet_Ioi]
  have : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (p - 1) * cexp (-(1 * (t : ℂ))) /
      ((p - 1).factorial : ℂ)) (Ioi 0) :=
    Integrable.div_const (integrableOn_pow_mul_cexp_neg (z := 1) (by simp) (p - 1)) _
  simpa using this

/-- The one-sided profile `1_{t > 0} t ^ (p - 1) e^(-t) / (p - 1)!` is square integrable. -/
theorem memLp_two_oneSidedGammaProfile (p : ℕ) :
    MemLp (fun t : ℝ ↦ (Ioi (0 : ℝ)).indicator
      (fun t ↦ (t : ℂ) ^ (p - 1) * cexp (-(t : ℂ)) / ((p - 1).factorial : ℂ)) t) 2 := by
  rw [memLp_two_iff_integrable_sq_norm (integrable_oneSidedGammaProfile p).aestronglyMeasurable]
  have h2 : Integrable (fun t : ℝ ↦ (Ioi (0 : ℝ)).indicator (fun t ↦
      ‖(t : ℂ) ^ (2 * (p - 1)) * cexp (-(2 * (t : ℂ)))‖ / ‖((p - 1).factorial : ℂ)‖ ^ 2) t) := by
    rw [integrable_indicator_iff measurableSet_Ioi]
    exact Integrable.div_const
      (integrableOn_pow_mul_cexp_neg (z := 2) (by simp) (2 * (p - 1))).norm _
  refine h2.congr (ae_of_all _ fun t ↦ ?_)
  by_cases ht : t ∈ Ioi (0 : ℝ)
  · simp only [indicator_of_mem ht]
    rw [norm_div, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_exp, Complex.norm_exp,
      div_pow, mul_pow, ← pow_mul, sq (Real.exp _), ← Real.exp_add]
    congr 3
    · ring
    · simp; ring
  · simp [indicator_of_notMem ht]

end RiemannMasullo
