module

public import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # The real-axis kernel for two sharp log cutoffs -/

open Filter MeasureTheory Set
open scoped Topology FourierTransform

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
private theorem integrable_shiftedRamp_mul_cexp {u : ℝ} (hu : 0 ≤ u) {z : ℂ} (hz : 0 < z.re) :
    Integrable (fun y : ℝ ↦ (↑(max 0 (y - u)) : ℂ) * Complex.exp (-z * y)) := by
  rw [shiftedRamp_integrand_eq_indicator u z]
  exact (integrableOn_shiftedRamp_mul_cexp hu hz).integrable_indicator measurableSet_Ioi

/-- The Laplace transform of the shifted ramp `y ↦ max 0 (y - u)`. -/
private theorem integral_shiftedRamp_mul_cexp {u : ℝ} (hu : 0 ≤ u) {z : ℂ} (hz : 0 < z.re) :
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

/-- The upward negative-line Fourier–Laplace inverse of the lower log ramp. -/
private theorem lowerRamp_eq_negativeLine (δ y : ℝ) (hδ : 0 < δ) :
    ((max 0 y : ℝ) : ℂ) = (↑(2 * Real.pi) : ℂ)⁻¹ *
      ∫ t : ℝ, Complex.exp (-(((-δ : ℝ) : ℂ) + (t : ℂ) * Complex.I) * (y : ℂ)) /
        (((-δ : ℝ) : ℂ) + (t : ℂ) * Complex.I) ^ 2 := by
  let c : ℝ := 2 * Real.pi
  have hc : 0 < c := by dsimp [c]; positivity
  let g (x : ℝ) : ℂ := (↑(max 0 x) : ℂ) * Complex.exp (-(δ : ℂ) * (x : ℂ))
  let z (ξ : ℝ) : ℂ := (δ : ℂ) + (↑(c * ξ) : ℂ) * Complex.I
  have hzRe (ξ : ℝ) : (z ξ).re = δ := by simp [z]
  have hg : Integrable g := by
    simpa [g] using (integrable_shiftedRamp_mul_cexp (u := 0) le_rfl
      (z := (δ : ℂ)) (by simpa using hδ))
  have hgc : Continuous g := by
    apply Continuous.mul
    · exact Complex.continuous_ofReal.comp (continuous_const.max continuous_id)
    · fun_prop
  have hF (ξ : ℝ) : 𝓕 g ξ = 1 / (z ξ)^2 := by
    rw [Real.fourier_real_eq_integral_exp_smul]
    calc
      _ = ∫ x : ℝ, (↑(max 0 (x - 0)) : ℂ) * Complex.exp (-(z ξ) * (x : ℂ)) := by
        apply integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        simp only [smul_eq_mul, g, sub_zero, z]
        rw [mul_left_comm, ← Complex.exp_add]
        congr 2
        dsimp [c]
        push_cast
        ring
      _ = _ := by
        simpa using (integral_shiftedRamp_mul_cexp (u := 0) le_rfl
          (z := z ξ) (hzRe ξ ▸ hδ))
  have hFₙ (ξ : ℝ) : ‖1 / (z ξ)^2‖ = (δ^2 + (c * ξ)^2)⁻¹ := by
    rw [norm_div, norm_one, norm_pow, ← Complex.normSq_eq_norm_sq, one_div]
    congr 1
    simp [Complex.normSq_apply, z, pow_two]
  have hzC : Continuous z := by dsimp [z]; fun_prop
  have hFInt : Integrable (𝓕 g) := by
    rw [show 𝓕 g = (fun ξ : ℝ ↦ 1 / (z ξ)^2) from funext hF]
    have hb : c / δ ≠ 0 := div_ne_zero hc.ne' hδ.ne'
    refine ((integrable_inv_one_add_mul_sq hb).const_mul (δ^2)⁻¹).mono'
      ?_ ?_
    · exact (measurable_const.div (hzC.pow 2).measurable).aestronglyMeasurable
    · exact ae_of_all _ fun ξ ↦ by
        rw [hFₙ]
        have h₁ : 0 < 1 + ((c / δ) * ξ)^2 := by positivity
        have h₂ : 0 < δ^2 + (c * ξ)^2 := by positivity
        apply le_of_eq
        field_simp [hδ.ne', h₁.ne', h₂.ne']
  have hInv := hg.fourierInv_fourier_eq hFInt hgc.continuousAt (v := y)
  rw [Real.fourierInv_eq'] at hInv
  let k (t : ℝ) : ℂ :=
    Complex.exp (-(((-δ : ℝ) : ℂ) + (t : ℂ) * Complex.I) * (y : ℂ)) /
      (((-δ : ℝ) : ℂ) + (t : ℂ) * Complex.I)^2
  have hE (ξ : ℝ) :
      Complex.exp (↑(c * ξ * y) * Complex.I) * (1 / (z ξ)^2) =
        Complex.exp (-(δ : ℂ) * (y : ℂ)) * k ((-c) * ξ) := by
    have he : (((-δ : ℝ) : ℂ) + (↑((-c) * ξ) : ℂ) * Complex.I) = -(z ξ) := by
      dsimp [z]
      push_cast
      ring
    dsimp only [k]
    simp only [he, neg_sq, div_eq_mul_inv, one_mul, ← mul_assoc, ← Complex.exp_add]
    congr 2
    dsimp [z]
    push_cast
    ring
  have hInv' : (∫ ξ : ℝ, Complex.exp (↑(c * ξ * y) * Complex.I) * (1 / (z ξ)^2)) = g y := by
    rw [← hInv]
    apply integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    rw [hF]
    simp only [smul_eq_mul, Real.inner_apply]
    congr 2
    dsimp [c]
    push_cast
    ring
  simp_rw [hE] at hInv'
  rw [integral_const_mul, Measure.integral_comp_mul_left] at hInv'
  have hAbs : |(-c)⁻¹| = c⁻¹ := by
    rw [abs_inv, abs_neg, abs_of_pos hc]
  rw [hAbs, Complex.real_smul, Complex.ofReal_inv] at hInv'
  change (↑(max 0 y) : ℂ) = (c : ℂ)⁻¹ * ∫ t : ℝ, k t
  apply mul_left_cancel₀ (Complex.exp_ne_zero (-(δ : ℂ) * (y : ℂ)))
  simpa only [g, mul_comm (↑(max 0 y) : ℂ)] using hInv'.symm

private noncomputable def centeredRampKernel (a b r : ℝ) (s : ℂ) : ℂ :=
  dslope (fun z : ℂ ↦ Complex.exp (-z * b) - Complex.exp (-z * a)) 0 s *
    dslope (fun z : ℂ ↦ Complex.exp (z * r)) 0 s

private theorem continuous_centeredRampKernel (a b r : ℝ) :
    Continuous (centeredRampKernel a b r) := by
  have h {f : ℂ → ℂ} (hf : Differentiable ℂ f) : Continuous (dslope f 0) :=
    continuousOn_univ.mp ((continuousOn_dslope univ_mem).mpr
      ⟨hf.continuous.continuousOn, hf.differentiableAt⟩)
  exact (h (by fun_prop)).mul (h (by fun_prop))

private theorem centeredRampKernel_eq (a b r : ℝ) {s : ℂ} (hs : s ≠ 0) :
    centeredRampKernel a b r s =
      (Complex.exp (-s * b) - Complex.exp (-s * a)) * (Complex.exp (s * r) - 1) / s^2 := by
  simp only [centeredRampKernel, dslope_of_ne _ hs, slope_def_field, sub_zero, neg_zero,
      zero_mul, Complex.exp_zero, sub_self]
  ring

private def rampLine (δ t : ℝ) : ℂ := ((-δ : ℝ) : ℂ) + (t : ℂ) * Complex.I

private theorem rampLine_re (δ t : ℝ) : (rampLine δ t).re = -δ := by simp [rampLine]
private theorem rampLine_im (δ t : ℝ) : (rampLine δ t).im = t := by simp [rampLine]

private theorem norm_exp_mul_rampLine_le (x : ℝ) {δ : ℝ} (hδ : δ ∈ Icc 0 1) (t : ℝ) :
    ‖Complex.exp (rampLine δ t * x)‖ ≤ Real.exp |x| := by
  rw [Complex.norm_exp, Real.exp_le_exp]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, rampLine_re]
  calc
    -δ * x ≤ |-δ * x| := le_abs_self _
    _ ≤ |x| := by rw [abs_mul, abs_neg, abs_of_nonneg hδ.1]; exact mul_le_of_le_one_left (abs_nonneg _) hδ.2

private theorem centeredRampKernel_has_integrable_envelope (a b r : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ δ ∈ Icc (0 : ℝ) 1, ∀ t : ℝ,
      ‖centeredRampKernel a b r (rampLine δ t)‖ ≤ C * (1 + t^2)⁻¹ := by
  obtain ⟨L, hL⟩ := (isCompact_closedBall (0 : ℂ) 2).exists_bound_of_continuousOn
    (continuous_centeredRampKernel a b r).continuousOn
  let M := (Real.exp |b| + Real.exp |a|) * (Real.exp |r| + 1)
  let C := 2 * max 0 L + 2 * M
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C, hC, fun δ hδ t ↦ ?_⟩
  have hT : 0 < 1 + t ^ 2 := by positivity
  by_cases ht : |t| ≤ 1
  · have hs : ‖rampLine δ t‖ ≤ 2 := by
      calc
        _ ≤ δ + |t| := by
          simpa [rampLine, Complex.norm_real, norm_mul, abs_of_nonneg hδ.1] using
            (norm_add_le (((-δ : ℝ) : ℂ)) ((t : ℂ) * Complex.I))
        _ ≤ 2 := by linarith [hδ.2]
    have hp : ‖centeredRampKernel a b r (rampLine δ t)‖ ≤ max 0 L :=
      (hL _ (by simpa [Metric.mem_closedBall, dist_zero_right] using hs)).trans (le_max_right _ _)
    have ht2 : t^2 ≤ 1 := by
      nlinarith [sq_abs t, mul_nonneg (sub_nonneg.mpr ht) (show 0 ≤ 1 + |t| by positivity)]
    rw [← div_eq_mul_inv, le_div_iff₀ hT]
    calc
      _ ≤ max 0 L * 2 := by exact mul_le_mul hp (by linarith) hT.le (le_max_left _ _)
      _ ≤ C := by dsimp [C]; linarith
  · have ht1 : 1 < |t| := lt_of_not_ge ht
    have hs : rampLine δ t ≠ 0 := by
      intro h
      have := congrArg Complex.im h
      simp [rampLine_im] at this
      rw [this, abs_zero] at ht1
      exact (by norm_num : ¬ (1 : ℝ) < 0) ht1
    have hsNorm : |t| ≤ ‖rampLine δ t‖ := by simpa only [rampLine_im] using Complex.abs_im_le_norm (rampLine δ t)
    have hS : t^2 ≤ ‖rampLine δ t‖^2 := by
      nlinarith [sq_abs t, mul_nonneg (sub_nonneg.mpr hsNorm)
        (show 0 ≤ ‖rampLine δ t‖ + |t| by positivity)]
    have ht2 : 1 ≤ t^2 := by
      nlinarith [sq_abs t, mul_nonneg (sub_nonneg.mpr ht1.le) (show 0 ≤ 1 + |t| by positivity)]
    have hExp (x : ℝ) : ‖Complex.exp (-rampLine δ t * x)‖ ≤ Real.exp |x| := by
      simpa only [Complex.ofReal_neg, mul_neg, neg_mul, abs_neg] using
        (norm_exp_mul_rampLine_le (-x) hδ t)
    rw [centeredRampKernel_eq a b r hs, norm_div, norm_mul, norm_pow]
    have hp : ‖Complex.exp (-rampLine δ t * b) - Complex.exp (-rampLine δ t * a)‖ *
        ‖Complex.exp (rampLine δ t * r) - 1‖ ≤ M := by
      dsimp [M]
      apply mul_le_mul
      · exact (norm_sub_le _ _).trans (add_le_add (hExp b) (hExp a))
      · simpa only [norm_one] using (norm_sub_le (Complex.exp (rampLine δ t * r)) 1).trans
          (add_le_add (norm_exp_mul_rampLine_le r hδ t) (show ‖(1 : ℂ)‖ ≤ 1 by simp))
      · positivity
      · positivity
    refine (div_le_div_of_nonneg_right hp (by positivity)).trans ?_
    rw [← div_eq_mul_inv]
    refine (div_le_div_of_nonneg_left hM (by linarith : 0 < t ^ 2) hS).trans ?_
    rw [div_le_div_iff₀ (by linarith : 0 < t^2) hT]
    calc
      M * (1 + t ^ 2) ≤ (2 * M) * t ^ 2 := by nlinarith [mul_nonneg hM (sub_nonneg.mpr ht2)]
      _ ≤ C * t ^ 2 := mul_le_mul_of_nonneg_right (by dsimp [C]; linarith [le_max_left 0 L]) (sq_nonneg t)

private theorem tendsto_integral_centeredRampKernel (a b r : ℝ) :
    Tendsto (fun δ : ℝ ↦ ∫ t : ℝ, centeredRampKernel a b r (rampLine δ t)) (𝓝[>] 0)
      (𝓝 (∫ t : ℝ, centeredRampKernel a b r (rampLine 0 t))) := by
  obtain ⟨C, _, hC⟩ := centeredRampKernel_has_integrable_envelope a b r
  have he : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ ∈ Icc (0 : ℝ) 1 := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with δ h using ⟨h.1.le, h.2.le⟩
  apply tendsto_integral_filter_of_dominated_convergence (fun t : ℝ ↦ C * (1 + t^2)⁻¹)
  · exact Eventually.of_forall fun δ ↦ ((continuous_centeredRampKernel a b r).comp
      (show Continuous (rampLine δ) by unfold rampLine; fun_prop)).aestronglyMeasurable
  · exact he.mono fun δ hδ ↦ ae_of_all _ (hC δ hδ)
  · simpa only [one_mul] using ((integrable_inv_one_add_mul_sq (show (1 : ℝ) ≠ 0 by norm_num)).const_mul C)
  · exact ae_of_all _ fun t ↦ ((continuous_centeredRampKernel a b r).continuousAt.comp
      (show ContinuousAt (fun δ : ℝ ↦ rampLine δ t) 0 by unfold rampLine; fun_prop)).continuousWithinAt

private theorem integrable_lowerRampLine {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (y : ℝ) :
    Integrable (fun t : ℝ ↦ Complex.exp (-rampLine δ t * y) / (rampLine δ t)^2) := by
  have hd : (1 / δ : ℝ) ≠ 0 := one_div_ne_zero hδ.ne'
  have hB := ((integrable_inv_one_add_mul_sq hd).const_mul (Real.exp |y| / δ^2))
  refine hB.mono' ?_ (ae_of_all _ fun t ↦ ?_)
  · exact (show Continuous (fun t : ℝ ↦ Complex.exp (-rampLine δ t * y) / (rampLine δ t)^2) from by
      refine Continuous.div ?_ ?_ ?_
      · unfold rampLine; fun_prop
      · unfold rampLine; fun_prop
      · intro t
        apply pow_ne_zero
        intro h
        have := congrArg Complex.re h
        simp [rampLine_re, hδ.ne'] at this).aestronglyMeasurable
  · have hnorm : ‖rampLine δ t‖^2 = δ^2 + t^2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, rampLine_re, rampLine_im]
      ring
    have hb : ‖Complex.exp (-rampLine δ t * y)‖ ≤ Real.exp |y| := by
      simpa only [Complex.ofReal_neg, mul_neg, neg_mul, abs_neg] using
        (norm_exp_mul_rampLine_le (-y) (show δ ∈ Icc (0 : ℝ) 1 from ⟨hδ.le, hδ₁⟩) t)
    rw [norm_div, norm_pow, hnorm]
    refine (div_le_div_of_nonneg_right hb (by positivity)).trans (le_of_eq ?_)
    have hp : (0 : ℝ) < 1 + (1 / δ * t)^2 := by positivity
    have hq : (0 : ℝ) < δ^2 + t^2 := by positivity
    field_simp [hδ.ne', hp.ne', hq.ne']

private theorem centeredRampKernel_negativeLine (a b r : ℝ) {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1) :
    ((max 0 (b-r) : ℝ) : ℂ) - (max 0 (a-r) : ℝ) - (max 0 b : ℝ) + (max 0 a : ℝ) =
      (↑(2 * Real.pi) : ℂ)⁻¹ * ∫ t : ℝ, centeredRampKernel a b r (rampLine δ t) := by
  let k (y t : ℝ) := Complex.exp (-rampLine δ t * y) / (rampLine δ t)^2
  have hk (y : ℝ) : ((max 0 y : ℝ) : ℂ) = (↑(2 * Real.pi) : ℂ)⁻¹ * ∫ t : ℝ, k y t :=
    lowerRamp_eq_negativeLine δ y hδ
  have hInt (y : ℝ) : Integrable (k y) := integrable_lowerRampLine hδ hδ₁ y
  let m₁ (t : ℝ) := k (b-r) t - k (a-r) t
  let m₂ (t : ℝ) := m₁ t - k b t
  have h₁ : Integrable m₁ := (hInt (b-r)).sub (hInt (a-r))
  have h₂ : Integrable m₂ := h₁.sub (hInt b)
  have eh₁ : (∫ t, m₁ t) = (∫ t, k (b-r) t) - ∫ t, k (a-r) t :=
    integral_sub (hInt (b-r)) (hInt (a-r))
  have eh₂ : (∫ t, m₂ t) = (∫ t, m₁ t) - ∫ t, k b t :=
    integral_sub h₁ (hInt b)
  have eh₃ : (∫ t, m₂ t + k a t) = (∫ t, m₂ t) + ∫ t, k a t :=
    integral_add h₂ (hInt a)
  rw [hk (b-r), hk (a-r), hk b, hk a, ← mul_sub, ← mul_sub, ← mul_add,
    ← eh₁, ← eh₂, ← eh₃]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  let s := rampLine δ t
  have hs : s ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp [s, rampLine_re, hδ.ne'] at this
  change k (b-r) t - k (a-r) t - k b t + k a t = centeredRampKernel a b r s
  rw [centeredRampKernel_eq a b r hs]
  change Complex.exp (-s * ((b-r : ℝ) : ℂ)) / s^2 -
    Complex.exp (-s * ((a-r : ℝ) : ℂ)) / s^2 - Complex.exp (-s*b) / s^2 +
    Complex.exp (-s*a) / s^2 = _
  push_cast
  rw [show -s * ((b : ℂ)-r) = -s*b + s*r by ring,
    show -s * ((a : ℂ)-r) = -s*a + s*r by ring, Complex.exp_add, Complex.exp_add]
  ring

/-- The contact-subtracted difference of two lower log ramps is the real-axis
pairing with the centered oscillatory kernel. -/
public theorem centeredLowerRampDifference_eq_realIntegral (a b r : ℝ) :
    ((max 0 (b-r) : ℝ) : ℂ) - (max 0 (a-r) : ℝ) - (max 0 b : ℝ) + (max 0 a : ℝ) =
      (↑(2 * Real.pi) : ℂ)⁻¹ * ∫ t : ℝ,
        (Complex.exp (-((t : ℂ)*Complex.I)*a) - Complex.exp (-((t : ℂ)*Complex.I)*b)) *
          (Complex.exp (((t : ℂ)*Complex.I)*r) - 1) / (t : ℂ)^2 := by
  have hEv : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
  have hLim := (tendsto_integral_centeredRampKernel a b r).const_mul (↑(2 * Real.pi) : ℂ)⁻¹
  have hE := hEv.mono fun δ hδ ↦ (centeredRampKernel_negativeLine a b r hδ.1 hδ.2.le).symm
  have hConst : Tendsto (fun δ : ℝ ↦ (↑(2 * Real.pi) : ℂ)⁻¹ *
      ∫ t : ℝ, centeredRampKernel a b r (rampLine δ t)) (𝓝[>] 0)
      (𝓝 (((max 0 (b-r) : ℝ) : ℂ) - (max 0 (a-r) : ℝ) - (max 0 b : ℝ) + (max 0 a : ℝ))) :=
    tendsto_const_nhds.congr' (hE.mono fun _ h ↦ h.symm)
  rw [tendsto_nhds_unique hConst hLim]
  congr 1
  apply integral_congr_ae
  have hNe : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by rw [ae_iff]; simp
  filter_upwards [hNe] with t ht
  have hs : rampLine 0 t ≠ 0 := by
    intro h
    have h' := congrArg Complex.im h
    exact ht (by simpa only [rampLine_im, Complex.zero_im] using h')
  rw [centeredRampKernel_eq a b r hs]
  simp only [rampLine, neg_zero, Complex.ofReal_zero, zero_add, mul_pow, Complex.I_sq,
    mul_neg, mul_one, div_neg]
  ring

/-- The two contacts from the sharp reflected band combine to the Lebesgue
length of its overlap with the spatial observation interval. -/
public theorem sharpBand_contact_eq_overlap (a b c d : ℝ) (hab : a ≤ b) (hcd : c ≤ d) :
    max 0 (d - a) - max 0 (c - a) - (max 0 (d - b) - max 0 (c - b)) =
      (volume : Measure ℝ).real (Icc c d ∩ Ico a b) := by
  have hAE : (Icc c d ∩ Ico a b) =ᵐ[(volume : Measure ℝ)] (Icc c d ∩ Icc a b) := by
    filter_upwards [Ico_ae_eq_Icc (μ := (volume : Measure ℝ)) (a := a) (b := b)] with x hx
    change (x ∈ Icc c d ∧ x ∈ Ico a b) ↔ (x ∈ Icc c d ∧ x ∈ Icc a b)
    rw [hx]
  rw [measureReal_def, measure_congr hAE, ← measureReal_def, Icc_inter_Icc, Real.volume_real_Icc]
  rcases le_total a c with hac | hca
  · rcases le_total b d with hbd | hdb
    · rw [max_eq_left hac, min_eq_right hbd, max_eq_right (sub_nonneg.mpr (hac.trans hcd)),
        max_eq_right (sub_nonneg.mpr hac), max_eq_right (sub_nonneg.mpr hbd)]
      rcases le_total b c with hbc | hcb
      · rw [max_eq_right (sub_nonneg.mpr hbc), max_eq_right (sub_nonpos.mpr hbc)]
        ring
      · rw [max_eq_left (sub_nonpos.mpr hcb), max_eq_left (sub_nonneg.mpr hcb)]
        ring
    · rw [max_eq_left hac, min_eq_left hdb, max_eq_right (sub_nonneg.mpr (hac.trans hcd)),
        max_eq_right (sub_nonneg.mpr hac), max_eq_left (sub_nonpos.mpr hdb),
        max_eq_left (sub_nonpos.mpr (hcd.trans hdb)), max_eq_left (sub_nonneg.mpr hcd)]
      ring
  · rcases le_total b d with hbd | hdb
    · rw [max_eq_right hca, min_eq_right hbd, max_eq_right (sub_nonneg.mpr (hab.trans hbd)),
        max_eq_left (sub_nonpos.mpr hca), max_eq_right (sub_nonneg.mpr hbd),
        max_eq_left (sub_nonpos.mpr (hca.trans hab)), max_eq_left (sub_nonneg.mpr hab)]
      ring
    · rw [max_eq_right hca, min_eq_left hdb, max_eq_left (sub_nonpos.mpr hca),
        max_eq_left (sub_nonpos.mpr hdb), max_eq_left (sub_nonpos.mpr (hcd.trans hdb)), max_comm]
      ring

local notation "phase(" t "," x ")" => Complex.exp ((((t : ℝ) : ℂ) * Complex.I) * (x : ℂ))
local notation "edge(" a "," b "," t ")" =>
  (Complex.exp (-((t : ℂ) * Complex.I) * a) - Complex.exp (-((t : ℂ) * Complex.I) * b))
local notation "kernel(" a "," b "," r "," t ")" =>
  (edge(a,b,t) / (t : ℂ)^2 * (phase(t,r) - 1))

private theorem norm_centeredLogRamp_phase_sub_le (t x y : ℝ) :
    ‖phase(t,x) - phase(t,y)‖ ≤ min 2 (|t| * |x - y|) := by
  have hunit (u : ℝ) : ‖phase(t,u)‖ = 1 := by
    rw [show (t : ℂ) * Complex.I * (u : ℂ) = Complex.I * ((t * u : ℝ) : ℂ) by push_cast; ring]
    exact Complex.norm_exp_I_mul_ofReal _
  refine le_min ((norm_sub_le _ _).trans (by rw [hunit, hunit]; norm_num)) ?_
  have he : phase(t,x) - phase(t,y) = phase(t,y) * (phase(t,(x-y)) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]
    rw [show (t : ℂ) * Complex.I * (y : ℂ) + (t : ℂ) * Complex.I * ((x : ℂ) - (y : ℂ)) =
      (t : ℂ) * Complex.I * (x : ℂ) by ring]
  rw [he, norm_mul, hunit, one_mul]
  rw [show (t : ℂ) * Complex.I * ((x : ℂ) - (y : ℂ)) = Complex.I * ((t * (x-y) : ℝ) : ℂ) by
    push_cast; ring, ← abs_mul, ← Real.norm_eq_abs]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

private theorem norm_centeredLogRamp_realKernel_le (a b r t : ℝ) :
    ‖kernel(a,b,r,t)‖ ≤ (2 * (|a - b| * |r| + 4)) * (1 + t^2)⁻¹ := by
  by_cases ht : t = 0
  · subst t
    simp
    positivity
  have ht2 : 0 < t^2 := sq_pos_of_ne_zero ht
  have hd : 0 < 1 + t^2 := by positivity
  have hEdge : ‖edge(a,b,t)‖ ≤ min 2 (|t| * |a - b|) := by
    have h := norm_centeredLogRamp_phase_sub_le (-t) a b
    simpa only [Complex.ofReal_neg, neg_mul, abs_neg] using h
  have hPhase : ‖phase(t,r) - 1‖ ≤ min 2 (|t| * |r|) := by
    simpa only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_zero] using
      norm_centeredLogRamp_phase_sub_le t r 0
  rw [norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    div_mul_eq_mul_div, ← div_eq_mul_inv]
  by_cases hSmall : |t| ≤ 1
  · have hR : t^2 ≤ 1 := by
      nlinarith [sq_abs t, mul_nonneg (sub_nonneg.mpr hSmall) (show 0 ≤ 1 + |t| by positivity)]
    have hProd : ‖edge(a,b,t)‖ * ‖phase(t,r) - 1‖ ≤ (|a - b| * |r|) * t^2 := by
      calc
        _ ≤ (|t| * |a - b|) * (|t| * |r|) :=
          mul_le_mul (hEdge.trans (min_le_right _ _)) (hPhase.trans (min_le_right _ _))
            (norm_nonneg _) (by positivity)
        _ = _ := by rw [← sq_abs t]; ring
    refine ((div_le_iff₀ ht2).mpr hProd).trans ((le_div_iff₀ hd).mpr ?_)
    calc
      (|a - b| * |r|) * (1 + t^2) ≤ (|a - b| * |r|) * 2 :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ _ := by linarith
  · have hR : 1 ≤ t^2 := by
      have h := (lt_of_not_ge hSmall).le
      nlinarith [sq_abs t, mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 1 + |t| by positivity)]
    have hProd : ‖edge(a,b,t)‖ * ‖phase(t,r) - 1‖ ≤ 4 := by
      calc
        _ ≤ (2 : ℝ) * 2 := mul_le_mul (hEdge.trans (min_le_left _ _))
          (hPhase.trans (min_le_left _ _)) (norm_nonneg _) (by norm_num)
        _ = _ := by norm_num
    refine (div_le_div_of_nonneg_right hProd ht2.le).trans ?_
    rw [div_le_div_iff₀ ht2 hd]
    calc
      4 * (1 + t^2) ≤ (2 * 4) * t^2 := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg (abs_nonneg (a-b)) (abs_nonneg r)])
        (sq_nonneg t)

/-- The absolutely integrable real-axis kernel for two sharp log cutoffs can
be paired against an integrable amplitude with a finite absolute log moment. -/
public theorem centeredLowerRampDifference_integral_eq_realIntegral
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ] (a b : ℝ)
    {r : X → ℝ} (hr : Measurable r) {B : X → ℂ} (hB : Integrable B μ)
    (hMoment : Integrable (fun x ↦ |r x| * ‖B x‖) μ) :
    Integrable (fun p : X × ℝ ↦ B p.1 * kernel(a,b,r p.1,p.2)) (μ.prod volume) ∧
      (∫ x, B x * (((max 0 (b-r x) : ℝ) : ℂ) - (max 0 (a-r x) : ℝ) -
        (max 0 b : ℝ) + (max 0 a : ℝ)) ∂μ) =
        (↑(2 * Real.pi) : ℂ)⁻¹ * ∫ t : ℝ, (edge(a,b,t) / (t : ℂ)^2) *
          ∫ x, B x * (phase(t,r x) - 1) ∂μ := by
  let K (p : X × ℝ) := B p.1 * kernel(a,b,r p.1,p.2)
  let W (x : X) := 2 * (|a-b| * (|r x| * ‖B x‖) + 4 * ‖B x‖)
  have hW : Integrable W μ := ((hMoment.const_mul |a-b|).add (hB.norm.const_mul 4)).const_mul 2
  have hK : Integrable K (μ.prod volume) := by
    refine (hW.mul_prod integrable_inv_one_add_sq).mono' ?_ (ae_of_all _ fun p ↦ ?_)
    · have hM : Measurable (fun p : X × ℝ ↦ kernel(a,b,r p.1,p.2)) := by fun_prop
      exact (hB.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
        hM.aestronglyMeasurable
    · change ‖K p‖ ≤ W p.1 * (1 + p.2^2)⁻¹
      rw [show K p = B p.1 * kernel(a,b,r p.1,p.2) from rfl, norm_mul]
      refine (mul_le_mul_of_nonneg_left (norm_centeredLogRamp_realKernel_le a b (r p.1) p.2)
        (norm_nonneg _)).trans (le_of_eq ?_)
      unfold W
      ring
  refine ⟨hK, ?_⟩
  calc
    _ = ∫ x : X, (↑(2 * Real.pi) : ℂ)⁻¹ * (∫ t : ℝ, K (x,t)) ∂μ := by
      apply integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      rw [centeredLowerRampDifference_eq_realIntegral, mul_left_comm (B x), ← integral_const_mul (B x)]
      congr 1
      refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
      dsimp [K]
      ring
    _ = (↑(2 * Real.pi) : ℂ)⁻¹ * (∫ x : X, (∫ t : ℝ, K (x,t)) ∂μ) := integral_const_mul _ _
    _ = (↑(2 * Real.pi) : ℂ)⁻¹ * (∫ t : ℝ, (∫ x : X, K (x,t) ∂μ)) := by
      rw [← integral_prod K hK, integral_prod_symm K hK]
    _ = _ := by
      congr 1
      apply integral_congr_ae (ae_of_all _ fun t ↦ ?_)
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp [K]
      ring

/-- A summable series of absolute time integrals allows the centered orbit sum
to be taken under the time integral. -/
public theorem hasSum_integral_mul_centered
    {ι : Type*} [Countable ι] (K : ℝ → ℂ) (R : ι → ℝ → ℂ) (S : ℝ → ℂ)
    (hSeries : ∀ t : ℝ, HasSum (fun γ : ι ↦ R γ t) (S t))
    (hInt : ∀ γ : ι, Integrable (fun t : ℝ ↦ K t * (R γ t - R γ 0)))
    (hEnvelope : Summable (fun γ : ι ↦ ∫ t : ℝ, ‖K t * (R γ t - R γ 0)‖)) :
    HasSum (fun γ : ι ↦ ∫ t : ℝ, K t * (R γ t - R γ 0))
      (∫ t : ℝ, K t * (S t - S 0)) := by
  let F (γ : ι) (t : ℝ) := K t * (R γ t - R γ 0)
  have he : (fun t : ℝ ↦ ∑' γ : ι, F γ t) = fun t : ℝ ↦ K t * (S t - S 0) :=
    funext fun t ↦ (((hSeries t).sub (hSeries 0)).mul_left (K t)).tsum_eq
  rw [← he]
  exact hasSum_integral_of_summable_integral_norm (F := F) hInt hEnvelope

local notation "centeredEdge(" a "," b "," R "," t ")" =>
  (edge(a,b,t) / (t : ℂ)^2 * ((R : ℝ → ℂ) t - R 0))
set_option quotPrecheck false in
local notation "edgeIntegral(" a "," b "," R ")" =>
  ((↑(2 * Real.pi) : ℂ)⁻¹ * ∫ t : ℝ, centeredEdge(a,b,R,t))

/-- The two translated edges of a spatially observed sharp band can be summed
with the Weyl term under a single summable absolute time envelope. -/
public theorem hasSum_sharpBand_centeredLogRamp_with_contact
    {ι : Type*} [Countable ι] (R : ι → ℝ → ℂ) (S : ℝ → ℂ) (a b c d : ℝ)
    (hSeries : ∀ t : ℝ, HasSum (fun γ : ι ↦ R γ t) (S t))
    (hInt : ∀ γ : ι, Integrable (fun t : ℝ ↦ centeredEdge(c-a,d-a,R γ,t)) ∧
      Integrable (fun t : ℝ ↦ centeredEdge(c-b,d-b,R γ,t)))
    (hEnvelope : Summable (fun γ : ι ↦
      (∫ t : ℝ, ‖centeredEdge(c-a,d-a,R γ,t)‖) +
      (∫ t : ℝ, ‖centeredEdge(c-b,d-b,R γ,t)‖))) :
    let L : ℂ := ((volume : Measure ℝ).real (Icc c d ∩ Ico a b) : ℂ)
    HasSum (fun γ : ι ↦ R γ 0 * L +
      (edgeIntegral(c-a,d-a,R γ) - edgeIntegral(c-b,d-b,R γ)))
      (S 0 * L + (edgeIntegral(c-a,d-a,S) - edgeIntegral(c-b,d-b,S))) := by
  intro L
  let A (γ : ι) := ∫ t : ℝ, ‖centeredEdge(c-a,d-a,R γ,t)‖
  let B (γ : ι) := ∫ t : ℝ, ‖centeredEdge(c-b,d-b,R γ,t)‖
  have hA0 (γ : ι) : 0 ≤ A γ := integral_nonneg fun _ ↦ norm_nonneg _
  have hB0 (γ : ι) : 0 ≤ B γ := integral_nonneg fun _ ↦ norm_nonneg _
  have hA : Summable A := Summable.of_nonneg_of_le hA0
    (fun γ ↦ le_add_of_nonneg_right (hB0 γ)) hEnvelope
  have hB : Summable B := Summable.of_nonneg_of_le hB0
    (fun γ ↦ le_add_of_nonneg_left (hA0 γ)) hEnvelope
  have hl := hasSum_integral_mul_centered (fun t ↦ edge(c-a,d-a,t) / (t : ℂ)^2)
    R S hSeries (fun γ ↦ (hInt γ).1) hA
  have hr := hasSum_integral_mul_centered (fun t ↦ edge(c-b,d-b,t) / (t : ℂ)^2)
    R S hSeries (fun γ ↦ (hInt γ).2) hB
  exact ((hSeries 0).mul_right L).add
    ((hl.mul_left (↑(2 * Real.pi) : ℂ)⁻¹).sub (hr.mul_left (↑(2 * Real.pi) : ℂ)⁻¹))

end RiemannMasullo
