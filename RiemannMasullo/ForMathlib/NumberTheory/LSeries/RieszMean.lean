module

public import Mathlib.NumberTheory.LSeries.Basic
public import RiemannMasullo.ForMathlib.Analysis.Fourier.StripLaplace
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import RiemannMasullo.ForMathlib.Analysis.MellinTransform.PositiveLaplace

/-! # Laplace transforms of logarithmic Dirichlet means -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace RiemannMasullo

private theorem shiftedRamp_integrand_eq_indicator (u : ℝ) (z : ℂ) :
    (fun y : ℝ ↦ (↑(max 0 (y - u)) : ℂ) * Complex.exp (-z * y)) =
      (Ioi u).indicator (fun y : ℝ ↦ (↑(y - u) : ℂ) * Complex.exp (-z * y)) := by
  funext y
  by_cases hy : y ∈ Ioi u
  · have hy' : u < y := hy
    simp [Set.indicator_of_mem hy, max_eq_right (sub_nonneg.mpr hy'.le)]
  · have hy' : ¬u < y := hy
    simp [Set.indicator_of_notMem hy, max_eq_left (sub_nonpos.mpr (le_of_not_gt hy'))]

private theorem integrableOn_shiftedRamp_mul_cexp {u : ℝ} (hu : 0 ≤ u) {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun y : ℝ ↦ (↑(y - u) : ℂ) * Complex.exp (-z * y)) (Ioi u) := by
  have h0 : IntegrableOn (fun y : ℝ ↦ y * Real.exp (-(z.re * y))) (Ioi 0) := by
    simpa only [Real.rpow_one, neg_mul] using
      (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 1) (by norm_num) one_pos hz)
  refine Integrable.mono' (h0.mono (Ioi_subset_Ioi hu) le_rfl) (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  have hy' : u < y := hy
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hy'.le), Complex.norm_exp]
  simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero, neg_mul]
  exact mul_le_mul_of_nonneg_right (sub_le_self y hu) (Real.exp_nonneg _)

/-- A shifted ramp times a decaying complex exponential is integrable. -/
theorem integrable_shiftedRamp_mul_cexp {u : ℝ} (hu : 0 ≤ u) {z : ℂ} (hz : 0 < z.re) :
    Integrable (fun y : ℝ ↦ (↑(max 0 (y - u)) : ℂ) * Complex.exp (-z * y)) := by
  rw [shiftedRamp_integrand_eq_indicator u z]
  exact (integrableOn_shiftedRamp_mul_cexp hu hz).integrable_indicator measurableSet_Ioi

/-- The Laplace transform of the shifted ramp `y ↦ max 0 (y - u)`. -/
theorem integral_shiftedRamp_mul_cexp {u : ℝ} (hu : 0 ≤ u) {z : ℂ} (hz : 0 < z.re) :
    (∫ y : ℝ, (↑(max 0 (y - u)) : ℂ) * Complex.exp (-z * y)) =
      Complex.exp (-z * u) / z ^ 2 := by
  have hz₀ : z ≠ 0 := fun h ↦ by simp [h] at hz
  let F (y : ℝ) : ℂ := -(((y : ℂ) - u) / z + 1 / z ^ 2) * Complex.exp (-z * y)
  have hderiv (y : ℝ) : HasDerivAt F ((↑(y - u) : ℂ) * Complex.exp (-z * y)) y := by
    have hy : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) 1 y := by
      simpa using (hasDerivAt_id (y : ℂ)).comp_ofReal
    have h₁ : HasDerivAt (fun x : ℝ ↦ -(((x : ℂ) - u) / z + 1 / z ^ 2)) (-(1 / z)) y :=
      (((hy.sub_const (u : ℂ)).div_const z).add_const (1 / z ^ 2)).neg
    have h₂ : HasDerivAt (fun x : ℝ ↦ Complex.exp (-z * x)) (Complex.exp (-z * y) * (-z)) y := by
      simpa only [mul_one] using (hy.const_mul (-z)).cexp
    convert h₁.mul h₂ using 1
    push_cast
    field_simp
    ring
  have he : Tendsto (fun y : ℝ ↦ Complex.exp (-z * y)) atTop (𝓝 0) := by
    rw [Complex.tendsto_exp_nhds_zero_iff]
    simpa only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero, id_eq] using tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hz)
  have hyexp : Tendsto (fun y : ℝ ↦ (y : ℂ) * Complex.exp (-z * y)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hTop : Tendsto (fun y : ℝ ↦ z.re * y) atTop atTop := tendsto_id.const_mul_atTop hz
    have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hTop).const_mul z.re⁻¹
    rw [mul_zero] at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with y hy
    simp only [Function.comp_apply, pow_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hy,
      Complex.norm_exp, Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero, neg_mul]
    rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hz.ne', one_mul]
  have hF : Tendsto F atTop (𝓝 0) := by
    have h := (hyexp.const_mul (-z⁻¹)).add (he.const_mul (-(-(u : ℂ) / z + 1 / z ^ 2)))
    simp only [mul_zero, add_zero] at h
    apply h.congr
    intro y
    dsimp only [F]
    simp only [div_eq_mul_inv]
    ring
  rw [shiftedRamp_integrand_eq_indicator u z, integral_indicator measurableSet_Ioi]
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun y _ ↦ hderiv y)
    (integrableOn_shiftedRamp_mul_cexp hu hz) hF]
  simp [F, div_eq_mul_inv, mul_comm]

/-- The absolute integral of the shifted ramp, depending only on the real part of `z`. -/
theorem integral_norm_shiftedRamp_mul_cexp {u : ℝ} (hu : 0 ≤ u) {z : ℂ} (hz : 0 < z.re) :
    (∫ y : ℝ, ‖(↑(max 0 (y - u)) : ℂ) * Complex.exp (-z * y)‖) =
      Real.exp (-z.re * u) / z.re ^ 2 := by
  have hR : ∀ y : ℝ, ‖(↑(max 0 (y - u)) : ℂ) * Complex.exp (-z * y)‖ =
      max 0 (y - u) * Real.exp (-z.re * y) := by
    intro y
    simp [Complex.norm_real, Real.norm_of_nonneg (le_max_left _ _),
      Complex.norm_exp, Complex.mul_re, neg_mul]
  have hC := integral_shiftedRamp_mul_cexp hu (z := (z.re : ℂ)) (by simpa using hz)
  simp_rw [← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_exp] at hC
  simp_rw [← Complex.ofReal_mul] at hC
  rw [integral_complex_ofReal, ← Complex.ofReal_pow, ← Complex.ofReal_div] at hC
  simp_rw [hR]
  exact Complex.ofReal_injective hC

/-- The logarithmic Riesz mean with half-power Dirichlet coefficients. -/
noncomputable def dirichletRieszMean (c : ℕ → ℂ) (Y : ℝ) : ℂ :=
  ∑' n : ℕ, LSeries.term c (1 / 2) n * (↑(max 0 (Y - Real.log n)) : ℂ)

private theorem term_mul_exp_neg_log (c : ℕ → ℂ) (z : ℂ) (n : ℕ) :
    LSeries.term c (1 / 2) n * Complex.exp (-z * (Real.log n : ℂ)) =
      LSeries.term c (1 / 2 + z) n := by
  by_cases h : n = 0
  · simp [h]
  have hn : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast h
  rw [LSeries.term_of_ne_zero h, LSeries.term_of_ne_zero h, Complex.ofReal_log hn.le,
    Complex.ofReal_natCast, Complex.cpow_def_of_ne_zero hn', Complex.cpow_def_of_ne_zero hn']
  simp only [div_eq_mul_inv, ← Complex.exp_neg]
  rw [mul_assoc, ← Complex.exp_add]
  congr 2
  ring

/-- The weighted Riesz mean is integrable in the convergence half-plane, where its
Laplace transform is the shifted Dirichlet series divided by `z ^ 2`. -/
theorem integrable_and_bilateralLaplace_dirichletRieszMean (c : ℕ → ℂ) {z : ℂ}
    (hz : 0 < z.re) (hc : LSeriesSummable c (1 / 2 + z)) :
    Integrable (fun y : ℝ ↦ dirichletRieszMean c y * Complex.exp (-z * (y : ℂ))) ∧
      bilateralLaplace (dirichletRieszMean c) (-z) = LSeries c (1 / 2 + z) / z ^ 2 := by
  let a (n : ℕ) := LSeries.term c (1 / 2) n
  let g (n : ℕ) (y : ℝ) := a n *
    ((↑(max 0 (y - Real.log n)) : ℂ) * Complex.exp (-z * (y : ℂ)))
  have hi (n : ℕ) : Integrable (g n) :=
    (integrable_shiftedRamp_mul_cexp (Real.log_natCast_nonneg n) hz).const_mul (a n)
  have hnorm (n : ℕ) : (∫ y, ‖g n y‖) = ‖LSeries.term c (1 / 2 + z) n‖ / z.re ^ 2 := by
    calc
      _ = ‖a n‖ * (∫ y : ℝ, ‖(↑(max 0 (y - Real.log n)) : ℂ) *
          Complex.exp (-z * (y : ℂ))‖) := by
        simp_rw [g, norm_mul (a n), integral_const_mul]
      _ = _ := by
        rw [integral_norm_shiftedRamp_mul_cexp (Real.log_natCast_nonneg n) hz, ← term_mul_exp_neg_log]
        simp only [a, norm_mul, Complex.norm_exp, Complex.mul_re, Complex.neg_re, Complex.ofReal_re,
          Complex.ofReal_im, mul_zero, sub_zero, mul_div_assoc]
  have hsum : Summable (fun n ↦ ∫ y, ‖g n y‖) := by
    have hc' : Summable (LSeries.term c (1 / 2 + z)) := hc
    simpa only [hnorm, div_eq_mul_inv] using hc'.norm.mul_right ((z.re ^ 2)⁻¹)
  have hgmeas (n : ℕ) : AEMeasurable (fun y ↦ ‖g n y‖ₑ) := (hi n).1.eNorm
  have hmass : (∫⁻ y, ∑' n, ‖g n y‖ₑ) < ∞ := by
    rw [lintegral_tsum hgmeas]
    have hn (n : ℕ) : (∫⁻ y, ‖g n y‖ₑ) = ENNReal.ofReal (∫ y, ‖g n y‖) := by
      rw [ofReal_integral_eq_lintegral_ofReal (hi n).norm (Filter.Eventually.of_forall
        fun y ↦ norm_nonneg _)]
      simp only [ofReal_norm]
    simp_rw [hn]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hsum]
    exact ENNReal.ofReal_lt_top
  have hInt : Integrable (fun y ↦ ∑' n, g n y) := by
    have hmeas : Measurable (fun y ↦ ∑' n, g n y) := Measurable.tsum fun n ↦ by
      dsimp only [g]
      fun_prop
    refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    exact (lintegral_mono fun _ ↦ eNorm_tsum_le_tsum_eNorm).trans_lt hmass
  have hseries (y : ℝ) : dirichletRieszMean c y * Complex.exp (-z * (y : ℂ)) = ∑' n, g n y := by
    simp_rw [dirichletRieszMean, ← tsum_mul_right, g, a, mul_assoc]
  have hval (n : ℕ) : (∫ y, g n y) = LSeries.term c (1 / 2 + z) n / z ^ 2 := by
    dsimp only [g]
    rw [integral_const_mul, integral_shiftedRamp_mul_cexp (Real.log_natCast_nonneg n) hz,
      ← term_mul_exp_neg_log]
    simp only [a, mul_div_assoc]
  refine ⟨hInt.congr (Filter.Eventually.of_forall fun y ↦ (hseries y).symm), ?_⟩
  rw [bilateralLaplace]
  simp_rw [hseries]
  rw [← integral_tsum_of_summable_integral_norm hi hsum]
  simp_rw [hval, div_eq_mul_inv, tsum_mul_right]
  rfl

/-- Real logarithmic Riesz means are the real counterparts of `dirichletRieszMean`. -/
noncomputable def realDirichletRieszMean (c : ℕ → ℝ) (Y : ℝ) : ℝ :=
  ∑' n : ℕ, c n / (n : ℝ) ^ (1 / 2 : ℝ) * max 0 (Y - Real.log n)

/-- The real Riesz mean is measurable in the log-radius. -/
theorem measurable_realDirichletRieszMean (c : ℕ → ℝ) : Measurable (realDirichletRieszMean c) := by
  unfold realDirichletRieszMean
  exact Measurable.tsum fun n ↦ by fun_prop

/-- Casting to the complex numbers agrees with the Riesz mean of the cast coefficients. -/
theorem ofReal_realDirichletRieszMean (c : ℕ → ℝ) (Y : ℝ) :
    (realDirichletRieszMean c Y : ℂ) = dirichletRieszMean (fun n ↦ (c n : ℂ)) Y := by
  unfold realDirichletRieszMean dirichletRieszMean
  rw [Complex.ofReal_tsum]
  refine tsum_congr fun n ↦ ?_
  by_cases hn : n = 0
  · subst n
    norm_num [Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)]
  rw [LSeries.term_of_ne_zero hn, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_cpow (Nat.cast_nonneg n), Complex.ofReal_natCast]
  norm_num

/-- Before log-radius zero every summand of a real Riesz mean vanishes. -/
theorem realDirichletRieszMean_eq_zero_of_nonpos (c : ℕ → ℝ) {Y : ℝ} (hY : Y ≤ 0) :
    realDirichletRieszMean c Y = 0 := by
  unfold realDirichletRieszMean
  trans ∑' _ : ℕ, (0 : ℝ)
  · refine tsum_congr fun n ↦ ?_
    simp [max_eq_left (sub_nonpos.mpr (hY.trans (Real.log_natCast_nonneg n)))]
  · simp

/-- The logarithmic ramp cuts off the Riesz mean at the ordinary radius `exp Y`. -/
theorem realDirichletRieszMean_eq_sum (c : ℕ → ℝ) (Y : ℝ) :
    realDirichletRieszMean c Y = ∑ n ∈ Finset.Ioc 0 ⌊Real.exp Y⌋₊,
      c n / (n : ℝ) ^ (1 / 2 : ℝ) * max 0 (Y - Real.log n) := by
  unfold realDirichletRieszMean
  refine tsum_eq_sum (s := Finset.Ioc 0 ⌊Real.exp Y⌋₊) fun n hn ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn₀
  · simp
  have hnpos : 0 < n := Nat.pos_of_ne_zero hn₀
  have hcut : ⌊Real.exp Y⌋₊ < n := lt_of_not_ge fun h ↦ hn (Finset.mem_Ioc.mpr ⟨hnpos, h⟩)
  have hy : Y ≤ Real.log n := (Real.le_log_iff_exp_le (by exact_mod_cast hnpos)).mpr
    (Nat.lt_of_floor_lt hcut).le
  rw [max_eq_left (sub_nonpos.mpr hy), mul_zero]

/-- The real Riesz mean is additive in its coefficients. -/
theorem realDirichletRieszMean_add (c d : ℕ → ℝ) (Y : ℝ) :
    realDirichletRieszMean (c + d) Y = realDirichletRieszMean c Y + realDirichletRieszMean d Y := by
  simp_rw [realDirichletRieszMean_eq_sum, Pi.add_apply, add_div, add_mul, Finset.sum_add_distrib]

/-- Absolute convergence at `1/2+a` gives an `exp(aY)` envelope for the real Riesz mean. -/
theorem abs_realDirichletRieszMean_le_of_LSeriesSummable (c : ℕ → ℝ) {a : ℝ}
    (ha : 0 < a) (hc : LSeriesSummable (fun n ↦ (c n : ℂ)) ((1 / 2 + a : ℝ) : ℂ)) (Y : ℝ) :
    |realDirichletRieszMean c Y| ≤
      ((∑' n, ‖LSeries.term (fun k ↦ (c k : ℂ)) ((1 / 2 + a : ℝ) : ℂ) n‖) / a) *
        Real.exp (a * Y) := by
  let S := Finset.Ioc 0 ⌊Real.exp Y⌋₊
  let W (n : ℕ) := ‖LSeries.term (fun k ↦ (c k : ℂ)) ((1 / 2 + a : ℝ) : ℂ) n‖
  let M := Real.exp (a * Y) / a
  have hM : 0 ≤ M := div_nonneg (Real.exp_nonneg _) ha.le
  have hS : Summable W := by
    have h : Summable (LSeries.term (fun k ↦ (c k : ℂ)) ((1 / 2 + a : ℝ) : ℂ)) := hc
    exact h.norm
  have hRamp (x : ℝ) : max 0 x ≤ Real.exp (a * x) / a := by
    refine max_le (by positivity) ((le_div_iff₀ ha).mpr ?_)
    rw [mul_comm x a]
    linarith [Real.add_one_le_exp (a * x)]
  have hTerm (n : ℕ) (hn : n ∈ S) :
      |c n / (n : ℝ) ^ (1 / 2 : ℝ) * max 0 (Y - Real.log n)| ≤ M * W n := by
    have hn' : 0 < n := (Finset.mem_Ioc.mp hn).1
    have hnR : 0 < (n : ℝ) := by exact_mod_cast hn'
    have hExp : Real.exp (a * (Y - Real.log n)) = Real.exp (a * Y) / (n : ℝ) ^ a := by
      rw [Real.rpow_def_of_pos hnR, mul_sub, Real.exp_sub, mul_comm (Real.log n) a]
    rw [abs_mul, abs_div, abs_of_nonneg (Real.rpow_nonneg hnR.le (1 / 2 : ℝ)),
      abs_of_nonneg (show (0 : ℝ) ≤ max 0 (Y - Real.log n) from le_max_left _ _)]
    calc
      _ ≤ (|c n| / (n : ℝ) ^ (1 / 2 : ℝ)) * (Real.exp (a * (Y - Real.log n)) / a) :=
        mul_le_mul_of_nonneg_left (hRamp _) (by positivity)
      _ = _ := by
        simp only [hExp, M, W, LSeries.norm_term_eq, hn'.ne', ite_false, Complex.norm_real,
          Real.norm_eq_abs, Complex.ofReal_re, Real.rpow_add hnR]
        ring
  rw [realDirichletRieszMean_eq_sum]
  change |∑ n ∈ S, c n / (n : ℝ) ^ (1 / 2 : ℝ) * max 0 (Y - Real.log n)| ≤
    ((∑' n, W n) / a) * Real.exp (a * Y)
  calc
    _ ≤ ∑ n ∈ S, |c n / (n : ℝ) ^ (1 / 2 : ℝ) * max 0 (Y - Real.log n)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ S, M * W n := Finset.sum_le_sum hTerm
    _ = M * ∑ n ∈ S, W n := (Finset.mul_sum ..).symm
    _ ≤ M * ∑' n, W n :=
      mul_le_mul_of_nonneg_left (hS.sum_le_tsum S (fun _ _ ↦ norm_nonneg _)) hM
    _ = _ := by dsimp only [M]; ring

/-- The real Riesz mean with a pole term subtracted is integrable on positive log-radii
after damping by any exponent beyond both the Dirichlet series and the pole. -/
theorem integrableOn_realDirichletRieszMean_sub_pole_mul_exp (c : ℕ → ℝ) (P : ℝ) {b : ℝ}
    (hb : 1 / 2 < b) (hc : LSeriesSummable (fun n ↦ (c n : ℂ)) (1 / 2 + (b : ℂ))) :
    IntegrableOn (fun y : ℝ ↦ (realDirichletRieszMean c y - P * Real.exp (y / 2)) *
      Real.exp (-b * y)) (Ioi 0) := by
  have h := (integrable_and_bilateralLaplace_dirichletRieszMean (fun n ↦ (c n : ℂ))
    (z := (b : ℂ)) (by simpa using (show (0 : ℝ) < b by linarith)) hc).1
  have hR : Integrable (fun y ↦ realDirichletRieszMean c y * Real.exp (-b * y)) := by
    simpa only [← ofReal_realDirichletRieszMean, ← Complex.ofReal_neg, ← Complex.ofReal_mul,
      ← Complex.ofReal_exp, RCLike.re_eq_complex_re, Complex.ofReal_re] using h.re
  have hP := (integrableOn_exp_mul_Ioi (sub_neg.mpr hb) 0).const_mul P
  refine Integrable.congr (hR.integrableOn.sub hP) (ae_of_all _ fun y ↦ ?_)
  change realDirichletRieszMean c y * Real.exp (-b * y) -
    P * Real.exp ((1 / 2 - b) * y) =
    (realDirichletRieszMean c y - P * Real.exp (y / 2)) * Real.exp (-b * y)
  rw [show (1 / 2 - b) * y = y / 2 + (-b * y) by ring, Real.exp_add]
  ring

open Complex in
private theorem ne_zero_of_realDirichletRieszMean_positive_measure
    (c : ℕ → ℝ) {a ε : ℝ} (ha : 0 ≤ a) (ha' : a < 1 / 2)
    (hc : ∀ w : ℂ, 1 / 2 < w.re → LSeriesSummable (fun n ↦ (c n : ℂ)) (1 / 2 + w))
    (hPositive : ∃ (μ : Measure ℝ) (D : ℂ → ℂ), AnalyticOnNhd ℂ D {w | a < w.re} ∧
      Integrable (fun y : ℝ ↦ Real.exp (-(1 : ℝ) * max 0 y)) μ ∧
      EqOn (fun w ↦ (∫ y : ℝ in Ioi 0,
        ((realDirichletRieszMean c y - 4 * ε * Real.exp (y / 2) : ℝ) : ℂ) *
          exp (-w * (y : ℂ))) + D w)
        (fun w ↦ ∫ y : ℝ, exp (-w * (max 0 y : ℝ)) ∂μ) {w | (1 : ℝ) < w.re})
    {Z : ℂ → ℂ} (hZ : AnalyticOnNhd ℂ Z {w | a < w.re})
    (hZ₀ : ∃ w : ℂ, a < w.re ∧ Z w ≠ 0)
    (hL : ∀ w : ℂ, 1 / 2 < w.re →
      LSeries (fun n ↦ (c n : ℂ)) (1 / 2 + w) = -logDeriv Z w / 2 + (ε : ℂ) / (w - 1 / 2))
    {z : ℂ} (hz : a < z.re) : Z z ≠ 0 := by
  let P (y : ℝ) := realDirichletRieszMean c y - 4 * ε * Real.exp (y / 2)
  have hab : a < 1 := ha'.trans (by norm_num)
  obtain ⟨μ, D, hD, hM, hEq⟩ := hPositive
  let A (w : ℂ) := 1 / (2 * w ^ 2)
  let E (w : ℂ) := -4 * (ε : ℂ) * (w + 1 / 2) / w ^ 2 + D w
  have hne (w : ℂ) (hw : a < w.re) : w ≠ 0 := fun h ↦ by
    rw [h] at hw
    exact (not_lt_of_ge ha) (by simpa using hw)
  have hA : AnalyticOnNhd ℂ A {w | a < w.re} := by
    intro w hw
    change AnalyticAt ℂ (fun v : ℂ ↦ 1 / (2 * v ^ 2)) w
    exact analyticAt_const.div (by fun_prop) (mul_ne_zero two_ne_zero (pow_ne_zero _ (hne w hw)))
  have hE : AnalyticOnNhd ℂ E {w | a < w.re} := by
    intro w hw
    change AnalyticAt ℂ (fun w : ℂ ↦ -4 * (ε : ℂ) * (w + 1 / 2) / w ^ 2 + D w) w
    have hden : AnalyticAt ℂ (fun v : ℂ ↦ v ^ (2 : ℕ)) w := by fun_prop
    exact ((by fun_prop : AnalyticAt ℂ (fun v : ℂ ↦ -4 * (ε : ℂ) * (v + 1 / 2)) w).div
      hden (pow_ne_zero 2 (hne w hw))).add (hD w hw)
  refine ne_zero_of_positive_laplace_logDeriv μ (fun y : ℝ ↦ max 0 y)
    (measurable_const.max measurable_id) (fun _ ↦ le_max_left _ _) hab hM hZ hZ₀ hA ?_ hE ?_
    hz (div_ne_zero one_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero _ (hne z hz))))
  · intro x hx
    have hxr : 0 < x := ha.trans_lt hx
    have hCast : A (x : ℂ) = ((1 / (2 * x ^ 2) : ℝ) : ℂ) := by
      simp only [A, ofReal_div, ofReal_one, ofReal_mul, ofReal_ofNat, ofReal_pow]
    rw [hCast, ofReal_re]
    positivity
  intro w hw
  have hw₁ : (1 : ℝ) < w.re := hw
  have hwσ : (1 / 2 : ℝ) < w.re := (by norm_num : (1 / 2 : ℝ) < 1).trans hw₁
  have hw₀ := hne w (hab.trans hw₁)
  have hwh : w - (1 / 2 : ℂ) ≠ 0 := sub_ne_zero.mpr fun h ↦
    (ne_of_gt hwσ) (by simpa using congrArg Complex.re h)
  let R := dirichletRieszMean (fun n ↦ (c n : ℂ))
  obtain ⟨hint, hTransform⟩ := integrable_and_bilateralLaplace_dirichletRieszMean
    (fun n ↦ (c n : ℂ)) (show 0 < w.re by linarith) (hc w hwσ)
  have hRval : (∫ y : ℝ in Ioi 0, R y * exp (-w * (y : ℂ))) =
      LSeries (fun n ↦ (c n : ℂ)) (1 / 2 + w) / w ^ 2 := by
    rw [← integral_indicator measurableSet_Ioi, ← hTransform, bilateralLaplace]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    by_cases hy : y ∈ Ioi (0 : ℝ)
    · simp only [indicator_of_mem hy, R]
    · have hRzero : R y = 0 := by
        rw [show R y = (realDirichletRieszMean c y : ℂ) from (ofReal_realDirichletRieszMean c y).symm,
          realDirichletRieszMean_eq_zero_of_nonpos c (le_of_not_gt hy), ofReal_zero]
      rw [indicator_of_notMem hy]
      change 0 = R y * _
      rw [hRzero, zero_mul]
  have hDexp : ((1 / 2 : ℂ) - w).re < 0 := by
    rw [sub_re, show (1 / 2 : ℂ).re = (1 / 2 : ℝ) by norm_num]
    exact sub_neg.mpr hwσ
  have hPoleInt := (integrableOn_exp_mul_complex_Ioi hDexp 0).const_mul (4 * (ε : ℂ))
  have hPoleVal : (∫ y : ℝ in Ioi 0, (4 * (ε : ℂ)) * exp (((1 / 2 : ℂ) - w) * y)) =
      4 * (ε : ℂ) / (w - 1 / 2) := by
    rw [integral_const_mul, integral_exp_mul_complex_Ioi hDexp]
    simp only [ofReal_zero, mul_zero, exp_zero]
    rw [show (1 / 2 : ℂ) - w = -(w - 1 / 2) by ring]
    rw [neg_div_neg_eq, mul_one_div]
  have hPval : (∫ y : ℝ in Ioi 0, (P y : ℂ) * exp (-w * (y : ℂ))) =
      LSeries (fun n ↦ (c n : ℂ)) (1 / 2 + w) / w ^ 2 - 4 * (ε : ℂ) / (w - 1 / 2) := by
    have he : (fun y : ℝ ↦ (P y : ℂ) * exp (-w * (y : ℂ))) =
        fun y : ℝ ↦ R y * exp (-w * (y : ℂ)) -
          (4 * (ε : ℂ)) * exp (((1 / 2 : ℂ) - w) * y) := by
      funext y
      dsimp only [P, R]
      push_cast
      rw [ofReal_realDirichletRieszMean, sub_mul, mul_assoc _ (exp _) (exp _), ← exp_add]
      congr 3
      ring
    rw [he, integral_sub hint.integrableOn hPoleInt, hRval, hPoleVal]
  change -A w * logDeriv Z w + E w = _
  rw [← hEq hw]
  change -A w * logDeriv Z w + E w =
    (∫ y : ℝ in Ioi 0, (P y : ℂ) * exp (-w * (y : ℂ))) + D w
  rw [hPval, hL w hwσ]
  dsimp only [A, E]
  generalize hp : w - (1 / 2 : ℂ) = p at hwh ⊢
  have hmid : w = p + 1 / 2 := by rw [← hp]; ring
  field_simp [hw₀, hwh]
  rw [hmid]
  ring

open Complex in
/-- A lower bound on a logarithmically weighted Dirichlet sum excludes zeros of
an analytic function whose negative logarithmic derivative supplies the series.
The parameter ε supplies the residue at the normalization point one half. -/
theorem ne_zero_of_realDirichletRieszMean_lower_bound
    (c : ℕ → ℝ) {a ε C : ℝ} (ha : 0 ≤ a) (ha' : a < 1 / 2)
    (hc : ∀ w : ℂ, 1 / 2 < w.re → LSeriesSummable (fun n ↦ (c n : ℂ)) (1 / 2 + w))
    (hLower : ∀ y > 0, 0 ≤ realDirichletRieszMean c y - 4 * ε * Real.exp (y / 2) +
      C * Real.exp (a * y))
    {Z : ℂ → ℂ} (hZ : AnalyticOnNhd ℂ Z {w | a < w.re})
    (hZ₀ : ∃ w : ℂ, a < w.re ∧ Z w ≠ 0)
    (hL : ∀ w : ℂ, 1 / 2 < w.re →
      LSeries (fun n ↦ (c n : ℂ)) (1 / 2 + w) = -logDeriv Z w / 2 + (ε : ℂ) / (w - 1 / 2))
    {z : ℂ} (hz : a < z.re) : Z z ≠ 0 := by
  let P (y : ℝ) := realDirichletRieszMean c y - 4 * ε * Real.exp (y / 2)
  have hP : Measurable P := (measurable_realDirichletRieszMean c).sub (by fun_prop)
  have hab : a < 1 := ha'.trans (by norm_num)
  have hs₁ : (1 / 2 : ℝ) < (1 : ℂ).re := by norm_num
  have hInt : IntegrableOn (fun y ↦ P y * Real.exp (-(1 : ℝ) * y)) (Ioi 0) :=
    integrableOn_realDirichletRieszMean_sub_pole_mul_exp c (4 * ε) (by norm_num) (hc 1 hs₁)
  obtain ⟨μ, hM, hEq⟩ := exists_positive_measure_laplace_eq_of_lower_bound hP hab hLower hInt
  refine ne_zero_of_realDirichletRieszMean_positive_measure c ha ha' hc
    ⟨μ, fun w ↦ (C : ℂ) / (w - a), ?_, hM, hEq⟩ hZ hZ₀ hL hz
  intro w hw
  have hwa : w - (a : ℂ) ≠ 0 := sub_ne_zero.mpr fun h ↦
    (ne_of_gt hw) (by simpa using congrArg Complex.re h)
  exact analyticAt_const.div (by fun_prop) hwa

open Complex in
/-- Integrability of the weighted negative part of the pole-subtracted Riesz
mean excludes zeros beyond the damping exponent. -/
theorem ne_zero_of_realDirichletRieszMean_integrable_negative_part
    (c : ℕ → ℝ) {a ε : ℝ} (ha : 0 ≤ a) (ha' : a < 1 / 2)
    (hc : ∀ w : ℂ, 1 / 2 < w.re → LSeriesSummable (fun n ↦ (c n : ℂ)) (1 / 2 + w))
    (hNeg : IntegrableOn (fun y : ℝ ↦
      max 0 (-(realDirichletRieszMean c y - 4 * ε * Real.exp (y / 2))) *
        Real.exp (-a * y)) (Ioi 0))
    {Z : ℂ → ℂ} (hZ : AnalyticOnNhd ℂ Z {w | a < w.re})
    (hZ₀ : ∃ w : ℂ, a < w.re ∧ Z w ≠ 0)
    (hL : ∀ w : ℂ, 1 / 2 < w.re →
      LSeries (fun n ↦ (c n : ℂ)) (1 / 2 + w) = -logDeriv Z w / 2 + (ε : ℂ) / (w - 1 / 2))
    {z : ℂ} (hz : a < z.re) : Z z ≠ 0 := by
  let P (y : ℝ) := realDirichletRieszMean c y - 4 * ε * Real.exp (y / 2)
  have hP : Measurable P := (measurable_realDirichletRieszMean c).sub (by fun_prop)
  have hab : a < 1 := ha'.trans (by norm_num)
  have hs₁ : (1 / 2 : ℝ) < (1 : ℂ).re := by norm_num
  have hInt : IntegrableOn (fun y ↦ P y * Real.exp (-(1 : ℝ) * y)) (Ioi 0) :=
    integrableOn_realDirichletRieszMean_sub_pole_mul_exp c (4 * ε) (by norm_num) (hc 1 hs₁)
  obtain ⟨μ, D, hM, hD, hEq⟩ :=
    exists_positive_measure_laplace_eq_of_integrable_negative_part hP hab hInt hNeg
  exact ne_zero_of_realDirichletRieszMean_positive_measure c ha ha' hc
    ⟨μ, D, hD, hM, hEq⟩ hZ hZ₀ hL hz

end RiemannMasullo
