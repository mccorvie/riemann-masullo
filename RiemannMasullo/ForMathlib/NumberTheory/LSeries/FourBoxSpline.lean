module

public import RiemannMasullo.ForMathlib.NumberTheory.LSeries.DirichletBand
import RiemannMasullo.ForMathlib.NumberTheory.LSeries.RieszMean

/-! # A compact kernel for the filtered Dirichlet band -/

public noncomputable section

open Complex Filter MeasureTheory Set
open scoped ContDiff Topology

namespace RiemannMasullo

private def positivePower (n : ℕ) (u x : ℝ) : ℝ := max 0 (x - u) ^ n

private theorem hasDerivAt_positivePower (n : ℕ) (u x : ℝ) :
    HasDerivAt (positivePower (n + 2) u) ((n + 2 : ℕ) * positivePower (n + 1) u x) x := by
  have hLeft (hx : x ≤ u) : HasDerivWithinAt (positivePower (n + 2) u)
      ((n + 2 : ℕ) * positivePower (n + 1) u x) (Iic u) x := by
    have hz (y : ℝ) (hy : y ≤ u) (k : ℕ) (hk : k ≠ 0) : positivePower k u y = 0 := by
      simp [positivePower, max_eq_left (sub_nonpos.mpr hy), zero_pow hk]
    rw [hz x hx (n + 1) (by omega), mul_zero]
    exact (hasDerivWithinAt_const x (Iic u) (0 : ℝ)).congr_of_mem
      (fun y hy ↦ hz y hy (n + 2) (by omega)) hx
  have hRight (hx : u ≤ x) : HasDerivWithinAt (positivePower (n + 2) u)
      ((n + 2 : ℕ) * positivePower (n + 1) u x) (Ici u) x := by
    have h := (((hasDerivAt_id x).sub_const u).pow (n + 2)).hasDerivWithinAt (s := Ici u)
    have he (y : ℝ) (hy : u ≤ y) : positivePower (n + 2) u y = (y - u) ^ (n + 2) := by
      simp [positivePower, max_eq_right (sub_nonneg.mpr hy)]
    have h' := h.congr_of_mem he hx
    simpa [positivePower, max_eq_right (sub_nonneg.mpr hx)] using h'
  rcases lt_trichotomy x u with h | rfl | h
  · exact (hLeft h.le).hasDerivAt (Iic_mem_nhds h)
  · exact hasDerivWithinAt_univ.mp (by simpa only [Iic_union_Ici] using (hLeft le_rfl).union (hRight le_rfl))
  · exact (hRight h.le).hasDerivAt (Ici_mem_nhds h)

private def splineDifference (n : ℕ) (x : ℝ) : ℝ :=
  positivePower n 0 x - 4 * positivePower n 1 x + 6 * positivePower n 2 x -
    4 * positivePower n 3 x + positivePower n 4 x

private theorem hasDerivAt_splineDifference (n : ℕ) (x : ℝ) :
    HasDerivAt (splineDifference (n + 2)) ((n + 2 : ℕ) * splineDifference (n + 1) x) x := by
  unfold splineDifference
  convert ((((hasDerivAt_positivePower n 0 x).sub ((hasDerivAt_positivePower n 1 x).const_mul 4)).add
    ((hasDerivAt_positivePower n 2 x).const_mul 6)).sub
    ((hasDerivAt_positivePower n 3 x).const_mul 4)).add (hasDerivAt_positivePower n 4 x) using 1
  ring

/-- The normalized spline of four unit boxes, written as a fourth difference of truncated cubics. -/
def fourBoxSpline (x : ℝ) : ℝ := splineDifference 3 x / 6

private theorem hasDerivAt_fourBoxSpline (x : ℝ) :
    HasDerivAt fourBoxSpline (splineDifference 2 x / 2) x := by
  change HasDerivAt (fun y ↦ splineDifference 3 y / 6) _ x
  convert (hasDerivAt_splineDifference 1 x).div_const 6 using 1
  push_cast
  ring

private theorem hasDerivAt_fourBoxSpline' (x : ℝ) :
    HasDerivAt (fun y ↦ splineDifference 2 y / 2) (splineDifference 1 x) x := by
  convert (hasDerivAt_splineDifference 0 x).div_const 2 using 1
  push_cast
  ring

theorem contDiff_fourBoxSpline : ContDiff ℝ 2 fourBoxSpline := by
  have hD : deriv fourBoxSpline = fun y ↦ splineDifference 2 y / 2 :=
    funext fun x ↦ (hasDerivAt_fourBoxSpline x).deriv
  have hD₂ : deriv (fun y ↦ splineDifference 2 y / 2) = splineDifference 1 :=
    funext fun x ↦ (hasDerivAt_fourBoxSpline' x).deriv
  have hC : Continuous (splineDifference 1) := by
    unfold splineDifference positivePower
    fun_prop
  rw [show (2 : ℕ∞ω) = 1 + 1 by norm_num, contDiff_succ_iff_deriv, hD, contDiff_one_iff_deriv, hD₂]
  exact ⟨fun x ↦ (hasDerivAt_fourBoxSpline x).differentiableAt, by simp,
    fun x ↦ (hasDerivAt_fourBoxSpline' x).differentiableAt, hC⟩

theorem fourBoxSpline_eq_zero_of_nonpos (x : ℝ) (hx : x ≤ 0) : fourBoxSpline x = 0 := by
  simp [fourBoxSpline, splineDifference, positivePower,
    max_eq_left hx, max_eq_left (show x - 1 ≤ 0 by linarith),
    max_eq_left (show x - 2 ≤ 0 by linarith), max_eq_left (show x - 3 ≤ 0 by linarith),
    max_eq_left (show x - 4 ≤ 0 by linarith)]

private theorem fourBoxSpline_eq_zero_of_ge_four (x : ℝ) (hx : 4 ≤ x) : fourBoxSpline x = 0 := by
  simp only [fourBoxSpline, splineDifference, positivePower,
    max_eq_right (show 0 ≤ x - 0 by linarith), max_eq_right (show 0 ≤ x - 1 by linarith),
    max_eq_right (show 0 ≤ x - 2 by linarith), max_eq_right (show 0 ≤ x - 3 by linarith),
    max_eq_right (show 0 ≤ x - 4 by linarith)]
  ring

theorem hasCompactSupport_fourBoxSpline : HasCompactSupport fourBoxSpline := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (0 : ℝ)) (b := 4)) ?_
  intro x hx
  constructor
  · by_contra! h
    exact hx (fourBoxSpline_eq_zero_of_nonpos x h.le)
  · by_contra! h
    exact hx (fourBoxSpline_eq_zero_of_ge_four x h.le)

private theorem iteratedShiftedDerivKernel_zero_fourBoxSpline :
    iteratedShiftedDerivKernel 0 fourBoxSpline = splineDifference 1 := by
  have hD : deriv fourBoxSpline = fun y ↦ splineDifference 2 y / 2 :=
    funext fun x ↦ (hasDerivAt_fourBoxSpline x).deriv
  ext x
  simp only [iteratedShiftedDerivKernel, zero_mul, sub_zero, hD]
  exact (hasDerivAt_fourBoxSpline' x).deriv

private theorem bilateralLaplace_splineDifference_one {z : ℂ} (hz : 0 < z.re) :
    bilateralLaplace (fun x ↦ (splineDifference 1 x : ℂ)) (-z) =
      (1 - exp (-z)) ^ 4 / z ^ 2 := by
  let f (u y : ℝ) := ((max 0 (y - u) : ℝ) : ℂ) * exp (-z * (y : ℂ))
  have hi (u : ℝ) (hu : 0 ≤ u) : Integrable (f u) := integrable_shiftedRamp_mul_cexp hu hz
  have h₀ := hi 0 (by norm_num)
  have h₁ := (hi 1 (by norm_num)).const_mul (4 : ℂ)
  have h₂ := (hi 2 (by norm_num)).const_mul (6 : ℂ)
  have h₃ := (hi 3 (by norm_num)).const_mul (4 : ℂ)
  have h₄ := hi 4 (by norm_num)
  have h01 : Integrable (fun y ↦ f 0 y - 4 * f 1 y) := h₀.sub h₁
  have h02 : Integrable (fun y ↦ f 0 y - 4 * f 1 y + 6 * f 2 y) := h01.add h₂
  have h03 : Integrable (fun y ↦ f 0 y - 4 * f 1 y + 6 * f 2 y - 4 * f 3 y) := h02.sub h₃
  have hDiff (y : ℝ) : (splineDifference 1 y : ℂ) * exp (-z * (y : ℂ)) =
      f 0 y - 4 * f 1 y + 6 * f 2 y - 4 * f 3 y + f 4 y := by
    unfold splineDifference positivePower f
    push_cast
    ring
  unfold bilateralLaplace
  simp_rw [hDiff]
  rw [integral_add h03 h₄, integral_sub h02 h₃, integral_add h01 h₂, integral_sub h₀ h₁]
  simp only [integral_const_mul]
  have hInt (n : ℕ) : (∫ y, f n y) = exp (-z) ^ n / z ^ 2 := by
    rw [show (∫ y, f n y) = exp (-z * (n : ℂ)) / z ^ 2 by
      simpa only [f, Complex.ofReal_natCast] using (integral_shiftedRamp_mul_cexp (u := (n : ℝ)) (by positivity) hz)]
    rw [← exp_nat_mul, mul_comm]
  rw [show (0 : ℝ) = ((0 : ℕ) : ℝ) by norm_num,
    show (1 : ℝ) = ((1 : ℕ) : ℝ) by norm_num,
    show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
    show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
    show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num]
  simp_rw [hInt]
  ring

theorem bilateralLaplace_fourBoxSpline {z : ℂ} (hz : 0 < z.re) :
    bilateralLaplace (fun x ↦ (fourBoxSpline x : ℂ)) (-z) =
      ((1 - exp (-z)) / z) ^ 4 := by
  have hz₀ : z ≠ 0 := fun h ↦ by simp [h] at hz
  have h := bilateralLaplace_iterated_shifted_deriv_real_compact 0 contDiff_fourBoxSpline
    hasCompactSupport_fourBoxSpline z
  rw [iteratedShiftedDerivKernel_zero_fourBoxSpline, bilateralLaplace_splineDifference_one hz,
    Complex.ofReal_zero, sub_zero] at h
  apply mul_left_cancel₀ (pow_ne_zero 2 hz₀)
  rw [← h]
  field_simp

theorem bilateralLaplace_fourBoxSpline_ne_zero {z : ℂ} (hz : 0 < z.re) :
    bilateralLaplace (fun x ↦ (fourBoxSpline x : ℂ)) (-z) ≠ 0 := by
  have hz₀ : z ≠ 0 := fun h ↦ by simp [h] at hz
  have he : exp (-z) ≠ 1 := by
    intro h
    have ht : ‖exp (-z)‖ < 1 := by
      rw [norm_exp, neg_re]
      exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hz)
    simp [h] at ht
  rw [bilateralLaplace_fourBoxSpline hz]
  exact pow_ne_zero _ (div_ne_zero (sub_ne_zero.mpr he.symm) hz₀)

theorem bilateralLaplace_fourBoxSpline_re_pos {x : ℝ} (hx : 0 < x) :
    0 < (bilateralLaplace (fun y ↦ (fourBoxSpline y : ℂ)) (-(x : ℂ))).re := by
  rw [bilateralLaplace_fourBoxSpline (by simpa using hx)]
  rw [← ofReal_neg, ← ofReal_exp, ← ofReal_one, ← ofReal_sub, ← ofReal_div, ← ofReal_pow, ofReal_re]
  exact pow_pos (div_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx))) hx) _

end RiemannMasullo
