module

public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-! # Signed cube averages on the true diagonal

For Proposition 12.2.2.2(4), pp. 508–511, the quotient is the three-dimensional
real vector space with its maximum norm. Its open balls are cubes. A rank-one
kernel has zero averages over every centered product cube, whereas its averages
with the two-sheet indentation weight grow as the inverse fourth root of the radius.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped Pointwise ContDiff

namespace RiemannMasullo

namespace TrueDiagonal

local notation "X" => Fin 3 → ℝ

/-- The odd singular factor on the three-dimensional quotient. -/
def singularFactor (x : X) : ℝ := x 0 * ‖x‖ ^ (-(9/4 : ℝ))

private theorem singular_bound (x : X) : ‖singularFactor x‖ ≤ ‖x‖ ^ (-(5/4 : ℝ)) := by
  by_cases hx : x = 0
  · subst x; norm_num [singularFactor]
  have ht := norm_pos_iff.mpr hx
  calc
    _ = ‖x 0‖ * ‖x‖ ^ (-(9/4 : ℝ)) := by
      rw [singularFactor, norm_mul, Real.norm_eq_abs (‖x‖ ^ _),
        abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    _ ≤ ‖x‖ * ‖x‖ ^ (-(9/4 : ℝ)) := mul_le_mul_of_nonneg_right (norm_le_pi_norm x 0) (Real.rpow_nonneg (norm_nonneg _) _)
    _ = _ := by nth_rw 1 [← Real.rpow_one ‖x‖]; rw [← Real.rpow_add ht]; norm_num

private theorem singular_measurable : Measurable singularFactor := by
  unfold singularFactor
  fun_prop

/-- Its restriction to any bounded cube is square integrable. -/
theorem singularFactor_memLp (r : ℝ) : MemLp singularFactor 2 (volume.restrict (ball 0 r)) := by
  apply (memLp_two_iff_integrable_sq_norm singular_measurable.aestronglyMeasurable).mpr
  apply integrableOn_ball_of_norm_le_rpow (C := 1) (α := 5/2) (by simp) (by norm_num)
    (.of_forall fun x ↦ ?_) (singular_measurable.norm.pow_const 2).aestronglyMeasurable
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), one_mul]
  calc
    _ ≤ (‖x‖ ^ (-(5/4 : ℝ))) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (singular_bound x) 2
    _ = _ := by rw [← Real.rpow_mul_natCast (norm_nonneg _)]; norm_num

private theorem moment_integrable (r : ℝ) :
    IntegrableOn (fun x : X ↦ x 0 * singularFactor x) (ball 0 r) := by
  apply integrableOn_ball_of_norm_le_rpow (C := 1) (α := 1/4) (by simp) (by norm_num)
    (.of_forall fun x ↦ ?_) ((measurable_pi_apply 0).mul singular_measurable).aestronglyMeasurable
  by_cases hx : x = 0
  · subst x; norm_num [singularFactor]
  change ‖x 0 * singularFactor x‖ ≤ 1 * ‖x‖ ^ (-(1/4 : ℝ))
  rw [norm_mul, one_mul]
  calc
    _ ≤ ‖x‖ * ‖x‖ ^ (-(5/4 : ℝ)) := mul_le_mul (norm_le_pi_norm x 0) (singular_bound x) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by nth_rw 1 [← Real.rpow_one ‖x‖]; rw [← Real.rpow_add (norm_pos_iff.mpr hx)]; norm_num

private theorem volume_ball_neg (f : X → ℝ) (r : ℝ) (hf : ∀ x, f (-x) = -f x) :
    ∫ x in ball 0 r, f x = 0 := by
  have h := Measure.setIntegral_comp_smul (volume : Measure X) f (ball 0 r) (by norm_num : (-1 : ℝ) ≠ 0)
  simp only [neg_one_smul, hf, integral_neg, Module.finrank_fin_fun, smul_ball (by norm_num : (-1 : ℝ) ≠ 0), smul_zero] at h
  norm_num at h
  linarith

private def moment (r : ℝ) := ∫ x : X in ball 0 r, x 0 * singularFactor x

private theorem moment_pos : 0 < moment 1 := by
  unfold moment
  apply (setIntegral_pos_iff_support_of_nonneg_ae (.of_forall fun x ↦ ?_) (moment_integrable 1)).mpr
  · let U : Set X := ball (0 : X) 1 ∩ {x | 0 < x 0}
    have hU : IsOpen U := isOpen_ball.inter (isOpen_lt continuous_const (continuous_apply 0))
    have hn : U.Nonempty := by
      refine ⟨fun _ ↦ 1/2, ?_, by norm_num⟩
      rw [mem_ball_zero_iff, pi_norm_lt_iff (by norm_num)]
      intro i
      norm_num
    apply (hU.measure_pos volume hn).trans_le (measure_mono ?_)
    rintro x ⟨hb, hx⟩
    refine ⟨?_, hb⟩
    have hxn : x ≠ 0 := by intro h; simp [h] at hx
    exact (mul_pos hx (mul_pos hx (Real.rpow_pos_of_pos (norm_pos_iff.mpr hxn) _))).ne'
  · change 0 ≤ x 0 * (x 0 * ‖x‖ ^ _)
    rw [← mul_assoc]
    exact mul_nonneg (mul_self_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)

private theorem moment_homogeneous {r : ℝ} (hr : 0 < r) (x : X) :
    (r • x) 0 * singularFactor (r • x) = r ^ (-(1/4 : ℝ)) * (x 0 * singularFactor x) := by
  simp only [singularFactor, Pi.smul_apply, smul_eq_mul, norm_smul, Real.norm_eq_abs, abs_of_pos hr,
    Real.mul_rpow hr.le (norm_nonneg x)]
  have he : r ^ (-(1/4 : ℝ)) = r ^ 2 * r ^ (-(9/4 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hr]
    norm_num
  rw [he]
  ring

private theorem moment_scaled {r : ℝ} (hr : 0 < r) :
    moment r = r ^ 3 * (r ^ (-(1/4 : ℝ)) * moment 1) := by
  have h := Measure.setIntegral_comp_smul_of_pos (volume : Measure X)
    (fun x : X ↦ x 0 * singularFactor x) (ball 0 1) hr
  simp only [moment_homogeneous hr, integral_const_mul, smul_ball hr.ne', smul_zero, mul_one,
    Real.norm_eq_abs, abs_of_pos hr, Module.finrank_fin_fun, smul_eq_mul] at h
  change r ^ (-(1/4 : ℝ)) * moment 1 = (r ^ 3)⁻¹ * moment r at h
  rw [h, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hr.ne'), one_mul]

/-- A smooth compactly supported cutoff equal to one on the unit cube. -/
def cutoff : ContDiffBump (0 : X) := ⟨1, 2, by norm_num, by norm_num⟩

/-- The two factors of the rank-one quotient kernel. -/
def quotientFactor (x : X) : ℝ := cutoff x * singularFactor x

/-- The first indentation sheet carries this weight and the other carries its complement. -/
def firstSheet (x : X) : ℝ := 3/4 + (x 0 * cutoff x)/8

private theorem cutoff_one {x : X} {r : ℝ} (hx : x ∈ ball 0 r) (hr : r ≤ 1) : cutoff x = 1 :=
  cutoff.one_of_mem_closedBall (by simpa [cutoff, mem_closedBall, dist_zero_right] using (mem_ball_zero_iff.mp hx).le.trans hr)

/-- The two-sheet coefficient is smooth even at the singular point of the kernel. -/
theorem firstSheet_smooth : ContDiff ℝ ∞ firstSheet := by
  unfold firstSheet
  have hf : ContDiff ℝ ∞ (fun x : X ↦ cutoff x) := cutoff.contDiff
  fun_prop

/-- The two complementary coefficients are nonnegative on the whole chart. -/
theorem firstSheet_mem_Icc (x : X) : firstSheet x ∈ Icc (0 : ℝ) 1 := by
  by_cases h : x ∈ ball 0 2
  · have hcoord : |x 0| ≤ 2 := (norm_le_pi_norm x 0).trans (mem_ball_zero_iff.mp h).le
    have hm := mul_le_mul hcoord (cutoff.le_one (x := x)) (cutoff.nonneg (x := x)) (by norm_num)
    rw [← abs_of_nonneg (cutoff.nonneg (x := x)), ← abs_mul, mul_one] at hm
    obtain ⟨h₁,h₂⟩ := abs_le.mp hm
    constructor <;> unfold firstSheet <;> linarith
  · have h0 : cutoff x = 0 := cutoff.zero_of_le_dist (by simpa [cutoff, mem_ball, not_lt] using h)
    norm_num [firstSheet,h0]

/-- The singular factor cut off to the chart is globally square integrable. -/
theorem quotientFactor_memLp : MemLp quotientFactor 2 volume := by
  have h := (memLp_indicator_iff_restrict (μ := volume) (measurableSet_ball.nullMeasurableSet)).2
    (singularFactor_memLp 2)
  apply h.of_le (cutoff.continuous.measurable.mul singular_measurable).aestronglyMeasurable
  refine .of_forall fun x ↦ ?_
  change ‖cutoff x * singularFactor x‖ ≤ ‖(ball 0 2).indicator singularFactor x‖
  by_cases hb : x ∈ ball 0 2
  · rw [indicator_of_mem hb, norm_mul, Real.norm_eq_abs, abs_of_nonneg cutoff.nonneg]
    exact mul_le_of_le_one_left (norm_nonneg _) cutoff.le_one
  · have h0 : cutoff x = 0 := cutoff.zero_of_le_dist (by simpa [cutoff, mem_ball, not_lt] using hb)
    simp [h0,indicator_of_notMem hb]

private theorem linear_integral (r : ℝ) : ∫ x : X in ball 0 r, x 0 = 0 :=
  volume_ball_neg _ r (fun _ ↦ rfl)

private theorem singular_integral (r : ℝ) : ∫ x : X in ball 0 r, singularFactor x = 0 :=
  volume_ball_neg _ r (fun x ↦ by simp [singularFactor])

/-- Both averages are taken at the same point of the quotient and the same lift. -/
def cubeMean (r : ℝ) (k : X × X → ℝ) : ℝ :=
  (∫ p in ball (0 : X) r ×ˢ ball (0 : X) r, k p ∂volume.prod volume) / (volume.real (ball (0 : X) r)) ^ 2

/-- The real rank-one kernel on the quotient cube chart. -/
def quotientKernel (p : X × X) : ℝ := quotientFactor p.1 * cutoff p.2

/-- Its product with the overlap of the two indentation weights at the same lift. -/
def sameSheetKernel (p : X × X) : ℝ :=
  (firstSheet p.1 * firstSheet p.2 + (1-firstSheet p.1)*(1-firstSheet p.2)) * quotientKernel p

/-- The odd factor makes each centered quotient average vanish. -/
theorem quotientKernel_cubeMean_zero {r : ℝ} (hr : r ≤ 1) : cubeMean r quotientKernel = 0 := by
  let B := ball (0 : X) r
  have heq : ∫ p in B ×ˢ B, quotientKernel p ∂volume.prod volume =
      ∫ p in B ×ˢ B, singularFactor p.1 * (1 : ℝ) ∂volume.prod volume := by
    apply setIntegral_congr_fun (measurableSet_ball.prod measurableSet_ball)
    intro p hp
    simp [quotientKernel, quotientFactor, cutoff_one hp.1 hr, cutoff_one hp.2 hr]
  unfold cubeMean
  rw [heq, setIntegral_prod_mul singularFactor (fun _ : X ↦ (1 : ℝ)), singular_integral, zero_mul, zero_div]

private theorem sheet_integral {r : ℝ} (hr : r ≤ 1) :
    ∫ p in ball (0 : X) r ×ˢ ball (0 : X) r, sameSheetKernel p ∂volume.prod volume =
      (1/16 * moment r) * volume.real (ball (0 : X) r) := by
  let B := ball (0 : X) r
  let M := volume.restrict B
  have : IsFiniteMeasure M := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  let u (x : X) := 5/8 * singularFactor x + 1/16 * (x 0 * singularFactor x)
  let v (x : X) := 1/16 * singularFactor x + 1/32 * (x 0 * singularFactor x)
  have hf : Integrable singularFactor M := (singularFactor_memLp r).integrable (by norm_num)
  have hg : Integrable (fun x : X ↦ x 0 * singularFactor x) M := moment_integrable r
  have hu : Integrable u M := (hf.const_mul _).add (hg.const_mul _)
  have hv : Integrable v M := (hf.const_mul _).add (hg.const_mul _)
  have hy : Integrable (fun x : X ↦ x 0) M :=
    ((continuous_apply 0).continuousOn.integrableOn_compact (isCompact_closedBall (0 : X) r)).mono_set ball_subset_closedBall
  have heq : EqOn sameSheetKernel (fun p ↦ u p.1 * 1 + v p.1 * p.2 0) (B ×ˢ B) := by
    intro p hp
    simp only [sameSheetKernel, firstSheet, quotientKernel, quotientFactor, cutoff_one hp.1 hr,
      cutoff_one hp.2 hr, u, v, mul_one, one_mul]
    ring
  rw [setIntegral_congr_fun (measurableSet_ball.prod measurableSet_ball) heq,
    ← Measure.prod_restrict, integral_add (hu.mul_prod (integrable_const 1)) (hv.mul_prod hy),
    integral_prod_mul u (fun _ : X ↦ (1 : ℝ)), integral_prod_mul v (fun y : X ↦ y 0)]
  change (∫ x, u x ∂M) * (∫ _ : X in B, (1 : ℝ)) + (∫ x, v x ∂M) * (∫ x in B, x 0) = _
  rw [linear_integral, mul_zero, add_zero, setIntegral_const, smul_eq_mul, mul_one]
  congr 1
  change (∫ x, 5/8 * singularFactor x + 1/16 * (x 0 * singularFactor x) ∂M) = _
  rw [integral_add (hf.const_mul _) (hg.const_mul _),integral_const_mul,integral_const_mul]
  change 5/8 * (∫ x : X in ball 0 r, singularFactor x) + _ = _
  rw [singular_integral, mul_zero, zero_add]
  rfl

private theorem unit_volume_pos : 0 < volume.real (ball (0 : X) 1) :=
  ENNReal.toReal_pos (measure_ball_pos volume _ (by norm_num)).ne' measure_ball_lt_top.ne

/-- The mean on two copies of the same sheet diverges to positive infinity
while the corresponding quotient mean is zero at every radius up to one. -/
theorem sameSheetKernel_cubeMean_asymptotic :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 < r → r ≤ 1 →
      cubeMean r quotientKernel = 0 ∧ cubeMean r sameSheetKernel = C * r ^ (-(1/4 : ℝ)) := by
  refine ⟨moment 1 / (16 * volume.real (ball (0 : X) 1)), div_pos moment_pos
    (mul_pos (by norm_num) unit_volume_pos), fun r hr hr' ↦ ⟨quotientKernel_cubeMean_zero hr', ?_⟩⟩
  have hvol : volume.real (ball (0 : X) r) = r ^ 3 * volume.real (ball (0 : X) 1) := by
    rw [measureReal_def, Measure.addHaar_ball_of_pos volume _ hr, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), Module.finrank_fin_fun, measureReal_def]
  rw [cubeMean, sheet_integral hr', moment_scaled hr, hvol]
  field_simp [hr.ne', unit_volume_pos.ne']

/-- The centered lifted cube means tend to positive infinity as the radius shrinks. -/
theorem sameSheetKernel_cubeMean_tendsto :
    Tendsto (fun r ↦ cubeMean r sameSheetKernel) (𝓝[>] 0) atTop := by
  obtain ⟨C, hC, h⟩ := sameSheetKernel_cubeMean_asymptotic
  have ht := (tendsto_rpow_neg_nhdsGT_zero (by norm_num : -(1/4 : ℝ) < 0)).const_mul_atTop hC
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)] with r hr h1
  exact (h r hr h1.le).2.symm

end TrueDiagonal
end RiemannMasullo
