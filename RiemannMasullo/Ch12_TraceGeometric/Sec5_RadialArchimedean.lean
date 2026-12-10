module

public import RiemannMasullo.AppB_AnalyticNT.Sec4b
import Mathlib.Analysis.Complex.Poisson
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # Archimedean contributions of a radial test supported above norm one -/

public noncomputable section

open MeasureTheory NumberField Set
open scoped ENNReal NNReal NumberField.AdeleRing

namespace RiemannMasullo

variable {F : Type*} [Field F] [NumberField F]

/-- The angular mean of the reciprocal squared distance to a point of the
open unit disk. The variable on the circle enters as a factor of the radius. -/
private theorem circle_mean_inverse_norm_sq {r : ℝ} (hr : 0 ≤ r) (hr₁ : r < 1) :
    (2 * Real.pi : ℂ)⁻¹ * (∫ θ in (0 : ℝ)..2 * Real.pi,
      ((‖1 - (r : ℂ) * circleMap 0 1 θ‖ ^ 2 : ℝ) : ℂ)⁻¹) = (1 - (r : ℂ)^2)⁻¹ := by
  let v := circleMap 0 1
  have hn (θ : ℝ) : ‖v θ‖ = 1 := by simp [v]
  have hw : (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by simpa [Real.norm_of_nonneg hr] using hr₁
  have h := (diffContOnCl_const (c := (1 : ℂ)) (s := Metric.ball (0 : ℂ) 1)
    (𝕜 := ℂ)).circleAverage_poissonKernel_smul' hw
  have hnorm (θ : ℝ) : ‖v θ - r‖ = ‖1 - (r : ℂ) * v θ‖ := by
    have hc : v θ * (starRingEnd ℂ) (v θ) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]; norm_num
    have he : v θ - (r : ℂ) = v θ * (starRingEnd ℂ) (1 - (r : ℂ) * v θ) := by
      simp only [map_sub, map_one, map_mul, Complex.conj_ofReal]
      linear_combination (r : ℂ) * hc
    rw [he, norm_mul, hn, one_mul, Complex.norm_conj]
  have hc : 1 - (r : ℂ)^2 ≠ 0 := by
    exact_mod_cast (show 1 - r^2 ≠ 0 by nlinarith [mul_pos (sub_pos.mpr hr₁) (show 0 < 1+r by positivity)])
  rw [Real.circleAverage_def] at h
  change (2 * Real.pi)⁻¹ • (∫ θ in (0 : ℝ)..2 * Real.pi,
    ((‖v θ - 0‖ ^ 2 - ‖(r : ℂ) - 0‖ ^ 2) / ‖(v θ - 0) - (r - 0)‖ ^ 2) • (1 : ℂ)) = 1 at h
  simp only [sub_zero, hn, one_pow, Complex.norm_real, Real.norm_of_nonneg hr,
    hnorm, Complex.real_smul, mul_one, Complex.ofReal_sub, Complex.ofReal_one,
    Complex.ofReal_pow, div_eq_mul_inv, intervalIntegral.integral_const_mul,
    Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat] at h
  apply (mul_left_cancel₀ hc)
  rw [mul_inv_cancel₀ hc]
  convert h using 1
  push_cast
  ring

/-- Paper: local identity in Theorem B.4.4.7, pp. 625–626. For a radial test
supported on positive logarithmic norms the real-place principal value has
the log-coordinate density exp(−x/2)/(1−exp(−2x)). -/
theorem realWeil_radial_above_one (w : InfinitePlace F) (hw : w.IsReal)
    (u : BruhatCompactSupport w.Completionˣ) (f : ℝ → ℂ) (hoff : ∀ x ≤ 0, f x = 0)
    (hu : ∀ x : w.Completionˣ, u.val x = f (Real.log ‖x.val‖)) :
    infiniteConnesWeilPrincipalValue w u = ∫ x in Ioi (0 : ℝ),
      (Real.exp (-(x/2)) : ℂ) * f x / (1 - (Real.exp (-(2*x)) : ℂ)) := by
  let e : ℝˣ →* w.Completionˣ :=
    Units.map (InfinitePlace.Completion.ringEquivRealOfIsReal hw).symm.toMonoidHom
  have hn (x : ℝˣ) : ‖(e x).val‖ = |x.val| :=
    (InfinitePlace.Completion.isometryEquivRealOfIsReal hw).symm.isometry.norm_map_of_map_zero
      (map_zero (InfinitePlace.Completion.ringEquivRealOfIsReal hw).symm) _
  have hab (y : ℝ) : u.val (e (Units.mk0 (Real.exp y) (Real.exp_pos y).ne')) = f y := by
    rw [hu, hn]
    simp [abs_of_pos (Real.exp_pos y)]
  have han (y : ℝ) : u.val (e (-Units.mk0 (Real.exp y) (Real.exp_pos y).ne')) = f y := by
    rw [hu, hn]
    simp [abs_of_pos (Real.exp_pos y)]
  have h0 : u.val 1 = 0 := by simpa [hu] using hoff 0 le_rfl
  let D (x : ℝ) := (Real.exp (-(x/2)) : ℂ) * f x / (1 - (Real.exp (-(2*x)) : ℂ))
  dsimp only [e] at hab han
  have h := idelicExplicitFormula_infiniteMatching_realLocal w hw u
  dsimp only at h
  change (∫ t in Ioi (0 : ℝ), _) - _ = -infiniteConnesWeilPrincipalValue w u at h
  simp only [h0, mul_zero, sub_zero, zero_div, zero_sub, hab, han, sub_self,
    add_zero, zero_div, mul_zero] at h
  have hp := integral_comp_mul_left_Ioi' D 0 (b := 1/2) (by norm_num)
  rw [mul_zero] at hp
  change _ = ∫ x in Ioi (0 : ℝ), D x
  rw [← hp, ← neg_inj, ← h, Complex.real_smul, ← integral_const_mul, ← integral_neg]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
  have hneg : f (-(x/2)) = 0 := hoff _ (by have := (show 0 < x from hx); linarith)
  simp only [hneg, add_zero, D]
  rw [show -(1/2 * x / 2) = -(x/4) by ring, show -(2*(1/2*x)) = -x by ring,
    show (1/2:ℝ)*x = x/2 by ring]
  push_cast
  ring

/-- Paper: local identity in Theorem B.4.4.7, pp. 625–626. The angular Poisson
integral of a radial test at a complex place leaves the log-coordinate
density exp(−x/2)/(1−exp(−x)) above norm one. -/
theorem complexWeil_radial_above_one (w : InfinitePlace F) (hw : w.IsComplex)
    (u : BruhatCompactSupport w.Completionˣ) (f : ℝ → ℂ) (hoff : ∀ x ≤ 0, f x = 0)
    (hu : ∀ x : w.Completionˣ, u.val x = f (2 * Real.log ‖x.val‖)) :
    infiniteConnesWeilPrincipalValue w u = ∫ x in Ioi (0 : ℝ),
      (Real.exp (-(x/2)) : ℂ) * f x / (1 - (Real.exp (-x) : ℂ)) := by
  let e : ℂˣ →* w.Completionˣ :=
    Units.map (InfinitePlace.Completion.ringEquivComplexOfIsComplex hw).symm.toMonoidHom
  have hn (x : ℂˣ) : ‖(e x).val‖ = ‖x.val‖ :=
    (InfinitePlace.Completion.isometryEquivComplexOfIsComplex hw).symm.isometry.norm_map_of_map_zero
      (map_zero (InfinitePlace.Completion.ringEquivComplexOfIsComplex hw).symm) _
  have hg (z : ℂ) : u.val (e (Units.mk0 (Complex.exp z) (Complex.exp_ne_zero z))) = f (2*z.re) := by
    rw [hu, hn]
    simp [Complex.norm_exp]
  have h0 : u.val 1 = 0 := by simp [hu, hoff]
  have h := idelicExplicitFormula_infiniteMatching_complexLocal w hw u
  dsimp only at h
  simp only [h0, mul_zero, zero_div, sub_zero, zero_sub, integral_neg, neg_inj] at h
  rw [← h]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  let r := Real.exp (-(t/2))
  have hr : 0 < r := Real.exp_pos _
  have h1 : r < 1 := Real.exp_lt_one_iff.mpr (by have := (show 0 < t from ht); linarith)
  have he (θ : ℝ) : Complex.exp (-(t/2 : ℂ) + θ * Complex.I) = (r : ℂ) * circleMap 0 1 θ := by
    simp [r, circleMap, Complex.exp_add, Complex.ofReal_exp]
  have hr2 : (r : ℂ)^2 = (Real.exp (-t) : ℂ) := by
    exact_mod_cast (show r^2 = Real.exp (-t) by rw [← Real.exp_nat_mul]; congr 1; ring)
  have hp (θ : ℝ) : u.val (e (Units.mk0 (Complex.exp ((t:ℂ)/2 + θ*Complex.I)) (Complex.exp_ne_zero _))) = f t := by
    rw [hg]
    congr 1
    simp [Complex.div_ofNat_re]
    ring
  have hm (θ : ℝ) : u.val (e (Units.mk0 (Complex.exp (-((t:ℂ)/2) + θ*Complex.I)) (Complex.exp_ne_zero _))) = 0 := by
    rw [hg, hoff]
    simp [Complex.div_ofNat_re]
    linarith [show 0 < t from ht]
  dsimp only [e] at hp hm
  simp_rw [hp, hm, add_zero, he, div_eq_mul_inv]
  rw [intervalIntegral.integral_const_mul, ← mul_assoc, mul_comm ((2*Real.pi : ℂ)⁻¹),
    mul_assoc, circle_mean_inverse_norm_sq hr.le h1, hr2]

end RiemannMasullo
