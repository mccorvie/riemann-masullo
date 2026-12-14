module

public import RiemannMasullo.AppA_AlgebraicNT.Sec5b
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! # Disc and rectangle averages at the origin -/

@[expose] public noncomputable section

namespace RiemannMasullo

open Filter MeasureTheory Set Topology
open scoped Pointwise

/-- Paper: Remark A.5.4.2, p. 705. In the example on p. 706 the function is the
indicator of the region between the parabolas. The complex coordinate gives the real
plane its Euclidean distance and Lebesgue measure. -/
def parabolicCuspIndicator (z : ℂ) : ℝ := if |z.im| < z.re ^ 2 then 1 else 0

/-- Paper: Remark A.5.4.2, p. 706. The indicator vanishes at the origin. -/
theorem parabolicCuspIndicator_zero : parabolicCuspIndicator 0 = 0 := by
  norm_num [parabolicCuspIndicator]

private theorem integral_abs_parabolicCuspIndicator (s : Set ℂ) :
    (∫ z in s, |parabolicCuspIndicator z|) = volume.real (s ∩ {z | |z.im| < z.re ^ 2}) := by
  classical
  have hmeas : MeasurableSet {z : ℂ | |z.im| < z.re ^ 2} :=
    measurableSet_lt Complex.continuous_im.abs.measurable
      (Complex.continuous_re.pow 2).measurable
  have hindicator : (fun z ↦ |parabolicCuspIndicator z|) =
      Set.indicator {z : ℂ | |z.im| < z.re ^ 2} (1 : ℂ → ℝ) := by
    funext z
    by_cases hz : |z.im| < z.re ^ 2 <;> simp [parabolicCuspIndicator, Set.indicator, hz]
  rw [hindicator, setIntegral_indicator hmeas]
  simp only [Pi.one_apply, setIntegral_const, smul_eq_mul, mul_one]

/-- Within the strip, the vertical slice at real coordinate `x` has length `2 * x ^ 2`. -/
private theorem volume_parabolicCusp_strip {r : ℝ} (hr : 0 < r) :
    volume ({z : ℂ | |z.re| < r} ∩ {z | |z.im| < z.re ^ 2}) =
      ENNReal.ofReal (4 * r ^ 3 / 3) := by
  let f : ℝ → ℝ := fun x ↦ x ^ 2
  let S := regionBetween (-f) f (Ioo (-r) r)
  have hf : Continuous f := continuous_id.pow 2
  have hS : MeasurableSet S :=
    measurableSet_regionBetween hf.neg.measurable hf.measurable measurableSet_Ioo
  have hcoordinates :
      {z : ℂ | |z.re| < r} ∩ {z | |z.im| < z.re ^ 2} =
        Complex.measurableEquivRealProd ⁻¹' S := by
    ext z
    change (|z.re| < r ∧ |z.im| < z.re ^ 2) ↔
      (z.re ∈ Ioo (-r) r ∧ z.im ∈ Ioo (-(z.re ^ 2)) (z.re ^ 2))
    rw [abs_lt, abs_lt]
    rfl
  have hle : -r ≤ r := by linarith
  have hfi : IntegrableOn f (Ioo (-r) r) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hle).mp (hf.intervalIntegrable _ _)
  rw [hcoordinates, Complex.volume_preserving_equiv_real_prod.measure_preimage hS.nullMeasurableSet,
    Measure.volume_eq_prod]
  change (volume.prod volume) (regionBetween (-f) f (Ioo (-r) r)) = _
  rw [volume_regionBetween_eq_integral hfi.neg hfi measurableSet_Ioo
    (fun x _ ↦ by change -(x ^ 2) ≤ x ^ 2; linarith [sq_nonneg x])]
  have hwidth : f - -f = fun x ↦ 2 * x ^ 2 := by
    funext x
    change x ^ 2 - -(x ^ 2) = _
    ring
  rw [hwidth, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hle,
    intervalIntegral.integral_const_mul, integral_pow]
  congr 1
  ring

/-- Paper: Remark A.5.4.2, p. 706. The mean absolute value on a disc of positive
radius centered at the origin is at most four times the radius divided by three pi. -/
theorem average_parabolicCuspIndicator_disc_le {r : ℝ} (hr : 0 < r) :
    (⨍ z in Metric.ball (0 : ℂ) r, |parabolicCuspIndicator z|) ≤ 4 * r / (3 * Real.pi) := by
  have hsub : Metric.ball (0 : ℂ) r ⊆ {z : ℂ | |z.re| < r} := fun z hz ↦
    (Complex.abs_re_le_norm z).trans_lt (mem_ball_zero_iff.mp hz)
  have harea : volume (Metric.ball (0 : ℂ) r ∩ {z | |z.im| < z.re ^ 2}) ≤
      ENNReal.ofReal (4 * r ^ 3 / 3) := by
    rw [← volume_parabolicCusp_strip hr]
    exact measure_mono (inter_subset_inter_left _ hsub)
  have hball : volume.real (Metric.ball (0 : ℂ) r) = r ^ 2 * Real.pi := by
    rw [measureReal_def, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hr.le]
    rfl
  rw [setAverage_eq, integral_abs_parabolicCuspIndicator, hball, smul_eq_mul, ← div_eq_inv_mul]
  apply (div_le_iff₀ (by positivity)).2
  calc
    _ ≤ 4 * r ^ 3 / 3 := by
      rw [measureReal_def, ← ENNReal.toReal_ofReal (by positivity : 0 ≤ 4 * r ^ 3 / 3)]
      exact ENNReal.toReal_mono ENNReal.ofReal_ne_top harea
    _ = 4 * r / (3 * Real.pi) * (r ^ 2 * Real.pi) := by
      field_simp [Real.pi_ne_zero]

/-- Paper: Remark A.5.4.2, p. 706. At the origin the mean absolute deviation on
Euclidean discs tends to zero as their radius decreases to zero. -/
theorem tendsto_average_parabolicCuspIndicator_disc :
    Tendsto (fun r : ℝ ↦ ⨍ z in Metric.ball (0 : ℂ) r,
      |parabolicCuspIndicator z - parabolicCuspIndicator 0|) (𝓝[>] 0) (𝓝 0) := by
  simp only [parabolicCuspIndicator_zero, sub_zero]
  have hcont : Continuous (fun r : ℝ ↦ 4 * r / (3 * Real.pi)) := by fun_prop
  have hlim : Tendsto (fun r : ℝ ↦ 4 * r / (3 * Real.pi)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero, zero_div] using
      (hcont.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · exact Eventually.of_forall fun _ ↦ average_nonneg fun _ ↦ abs_nonneg _
  · filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with r hr
    exact average_parabolicCuspIndicator_disc_le hr

/-- Paper: Remark A.5.4.2, p. 706. The rectangle at index k has horizontal
half-width r and vertical half-width r², for r equal to two to the power minus k. -/
def parabolicCuspRectangle (k : ℕ) : Set ℂ :=
  let r := (1 / 2 : ℝ) ^ k
  {z | |z.re| < r ∧ |z.im| < r ^ 2}

private theorem complexRectangle_preimage (a b : ℝ) :
    {z : ℂ | |z.re| < a ∧ |z.im| < b} =
      Complex.measurableEquivRealProd ⁻¹' (Ioo (-a) a ×ˢ Ioo (-b) b) := by
  ext z
  exact and_congr abs_lt abs_lt

private theorem volume_complexRectangle {a b : ℝ} (ha : 0 ≤ a) :
    volume {z : ℂ | |z.re| < a ∧ |z.im| < b} = ENNReal.ofReal (4 * a * b) := by
  rw [complexRectangle_preimage, Complex.volume_preserving_equiv_real_prod.measure_preimage
    (measurableSet_Ioo.prod measurableSet_Ioo).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo,
    ← ENNReal.ofReal_mul (by linarith : 0 ≤ a - -a)]
  congr 1
  ring

/-- Paper: Remark A.5.4.2, p. 706. The rectangle of half-widths r and r² has area 4r³. -/
theorem volume_parabolicCuspRectangle (k : ℕ) :
    volume (parabolicCuspRectangle k) = ENNReal.ofReal (4 * ((1 / 2 : ℝ) ^ k) ^ 3) := by
  let r := (1 / 2 : ℝ) ^ k
  change volume {z : ℂ | |z.re| < r ∧ |z.im| < r ^ 2} = ENNReal.ofReal (4 * r ^ 3)
  rw [volume_complexRectangle (by dsimp [r]; positivity)]
  congr 1
  ring

/-- Paper: Remark A.5.4.2, p. 706. On each rectangle the mean absolute deviation
from the value at the origin is one third. -/
theorem average_parabolicCuspIndicator_rectangle (k : ℕ) :
    (⨍ z in parabolicCuspRectangle k, |parabolicCuspIndicator z - parabolicCuspIndicator 0|) =
      1 / 3 := by
  let r := (1 / 2 : ℝ) ^ k
  have hr : 0 < r := by dsimp [r]; positivity
  have hinter : parabolicCuspRectangle k ∩ {z | |z.im| < z.re ^ 2} =
      {z : ℂ | |z.re| < r} ∩ {z | |z.im| < z.re ^ 2} := by
    ext z
    change ((|z.re| < r ∧ |z.im| < r ^ 2) ∧ |z.im| < z.re ^ 2) ↔
      (|z.re| < r ∧ |z.im| < z.re ^ 2)
    constructor
    · rintro ⟨⟨hx, _⟩, hy⟩
      exact ⟨hx, hy⟩
    · rintro ⟨hx, hy⟩
      have hsq : z.re ^ 2 < r ^ 2 := sq_lt_sq.mpr (by simpa only [abs_of_pos hr] using hx)
      exact ⟨⟨hx, hy.trans hsq⟩, hy⟩
  simp only [parabolicCuspIndicator_zero, sub_zero, setAverage_eq,
    integral_abs_parabolicCuspIndicator, hinter, measureReal_def,
    volume_parabolicCuspRectangle, volume_parabolicCusp_strip hr, smul_eq_mul, ← div_eq_inv_mul]
  change (ENNReal.ofReal (4 * r ^ 3 / 3)).toReal / (ENNReal.ofReal (4 * r ^ 3)).toReal = _
  rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)]
  field_simp [hr.ne']

/-- Taking pairwise differences doubles both half-widths of the centered rectangle. -/
private theorem parabolicCuspRectangle_sub_eq (k : ℕ) :
    parabolicCuspRectangle k - parabolicCuspRectangle k =
      let r := (1 / 2 : ℝ) ^ k
      {z | |z.re| < 2 * r ∧ |z.im| < 2 * r ^ 2} := by
  let r := (1 / 2 : ℝ) ^ k
  ext z
  change z ∈ parabolicCuspRectangle k - parabolicCuspRectangle k ↔
    |z.re| < 2 * r ∧ |z.im| < 2 * r ^ 2
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    change |x.re| < r ∧ |x.im| < r ^ 2 at hx
    change |y.re| < r ∧ |y.im| < r ^ 2 at hy
    rw [Complex.sub_re, Complex.sub_im]
    have hRe := abs_sub_le x.re 0 y.re
    have hIm := abs_sub_le x.im 0 y.im
    simp only [sub_zero, zero_sub, abs_neg] at hRe hIm
    exact ⟨hRe.trans_lt (by linarith [hx.1, hy.1]), hIm.trans_lt (by linarith [hx.2, hy.2])⟩
  · intro hz
    let w : ℂ := ⟨z.re / 2, z.im / 2⟩
    have hw : w ∈ parabolicCuspRectangle k := by
      change |z.re / 2| < r ∧ |z.im / 2| < r ^ 2
      rw [abs_div, abs_div, abs_of_pos (by norm_num : 0 < (2 : ℝ))]
      exact ⟨(div_lt_iff₀ (by norm_num)).mpr (by linarith [hz.1]),
        (div_lt_iff₀ (by norm_num)).mpr (by linarith [hz.2])⟩
    have hneg : -w ∈ parabolicCuspRectangle k := by
      change |w.re| < r ∧ |w.im| < r ^ 2 at hw
      change |(-w).re| < r ∧ |(-w).im| < r ^ 2
      simpa only [Complex.neg_re, Complex.neg_im, abs_neg] using hw
    refine ⟨w, hw, -w, hneg, Complex.ext ?_ ?_⟩
    · change z.re / 2 - -(z.re / 2) = z.re
      ring
    · change z.im / 2 - -(z.im / 2) = z.im
      ring

/-- Paper: Remark A.5.4.2, p. 706. The difference set of each rectangle has four
times the area of the rectangle itself. -/
theorem volume_parabolicCuspRectangle_sub (k : ℕ) :
    volume (parabolicCuspRectangle k - parabolicCuspRectangle k) =
      4 * volume (parabolicCuspRectangle k) := by
  let r := (1 / 2 : ℝ) ^ k
  rw [parabolicCuspRectangle_sub_eq]
  change volume {z : ℂ | |z.re| < 2 * r ∧ |z.im| < 2 * r ^ 2} = _
  rw [volume_complexRectangle (by dsimp [r]; positivity)]
  calc
    _ = ENNReal.ofReal (4 * (4 * r ^ 3)) := by
      congr 1
      ring
    _ = 4 * volume (parabolicCuspRectangle k) := by
      rw [volume_parabolicCuspRectangle]
      change ENNReal.ofReal (4 * (4 * r ^ 3)) = 4 * ENNReal.ofReal (4 * r ^ 3)
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4),
        show ENNReal.ofReal 4 = 4 by norm_num]

/-- Paper: Remark A.5.4.2, p. 706. The rectangles form a D′-sequence for planar
Lebesgue measure. The multiplicative type tag presents the additive group of the plane
in the notation of the section. -/
theorem isDPrimeSequence_parabolicCuspRectangle :
    IsDPrimeSequence ((volume : Measure ℂ).map Multiplicative.ofAdd)
      (fun k ↦ Multiplicative.ofAdd '' parabolicCuspRectangle k) := by
  let e : ℂ ≃ᵐ Multiplicative ℂ := MeasurableEquiv.multiplicative
  let μ := (volume : Measure ℂ).map e
  let U (k : ℕ) := e '' parabolicCuspRectangle k
  let r (k : ℕ) : ℝ := (1 / 2) ^ k
  change IsDPrimeSequence μ U
  have hr (k : ℕ) : 0 < r k := by dsimp [r]; positivity
  have hzero (k : ℕ) : (0 : ℂ) ∈ parabolicCuspRectangle k := by
    change |(0 : ℂ).re| < r k ∧ |(0 : ℂ).im| < r k ^ 2
    simpa only [Complex.zero_re, Complex.zero_im, abs_zero] using
      And.intro (hr k) (pow_pos (hr k) 2)
  have hopen (k : ℕ) : IsOpen (parabolicCuspRectangle k) := by
    change IsOpen {z : ℂ | |z.re| < r k ∧ |z.im| < r k ^ 2}
    exact (isOpen_lt Complex.continuous_re.abs continuous_const).inter
      (isOpen_lt Complex.continuous_im.abs continuous_const)
  have hanti : Antitone (fun k ↦ parabolicCuspRectangle k) := by
    intro k l hkl z hz
    have hrle : r l ≤ r k :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hkl
    change |z.re| < r l ∧ |z.im| < r l ^ 2 at hz
    exact ⟨hz.1.trans_le hrle, hz.2.trans_le ((sq_le_sq₀ (hr l).le (hr k).le).mpr hrle)⟩
  have hmass (s : Set ℂ) : μ (e '' s) = volume s := by
    change ((volume : Measure ℂ).map e) (e '' s) = _
    rw [e.map_apply, Set.preimage_image_eq _ e.injective]
  have hvol (k : ℕ) : μ (U k) = ENNReal.ofReal (4 * (r k) ^ 3) :=
    (hmass _).trans (volume_parabolicCuspRectangle k)
  have hpos (k : ℕ) : 0 < μ (U k) := by
    rw [hvol]
    exact ENNReal.ofReal_pos.mpr (by positivity)
  have hfinite (k : ℕ) : μ (U k) < ⊤ := by
    rw [hvol]
    exact ENNReal.ofReal_lt_top
  have hdiff (k : ℕ) : U k * (U k)⁻¹ = e '' (parabolicCuspRectangle k - parabolicCuspRectangle k) := by
    have hneg : e '' (-parabolicCuspRectangle k) = (U k)⁻¹ := by
      rw [← Set.image_neg_eq_neg, ← Set.image_inv_eq_inv, Set.image_image, Set.image_image]
      rfl
    rw [sub_eq_add_neg, ← hneg]
    exact (Set.image_image2_distrib (g := e) (g₁ := e) (g₂ := e)
      (f := (· + ·)) (f' := (· * ·)) (fun _ _ ↦ rfl)).symm
  have hdiffvol (k : ℕ) : μ (U k * (U k)⁻¹) = 4 * μ (U k) := by
    rw [hdiff k, hmass, volume_parabolicCuspRectangle_sub]
    exact congrArg (4 * ·) (hmass _).symm
  refine ⟨⟨fun k ↦ ⟨⟨0, hzero k, rfl⟩,
    (e.measurableSet_image.mpr (hopen k).measurableSet).nullMeasurableSet, hpos k, hfinite k⟩,
    fun k l hkl ↦ Set.image_mono (hanti hkl), 5, by norm_num, fun k ↦ ?_⟩, ?_⟩
  · have hmeas : MeasurableSet (U k * (U k)⁻¹) := by
      rw [hdiff k]
      apply e.measurableSet_image.mpr
      rw [sub_eq_add_neg]
      exact (hopen k).add_right.measurableSet
    rw [hdiffvol k]
    refine ⟨hmeas.nullMeasurableSet, ENNReal.mul_pos (by norm_num) (hpos k).ne', ?_⟩
    rw [mul_comm 4, mul_comm (ENNReal.ofReal 5)]
    exact ENNReal.mul_lt_mul_right (hpos k).ne' (hfinite k).ne (by norm_num)
  · intro W hW
    have he : Continuous e := continuous_id
    have hWpre : e ⁻¹' W ∈ 𝓝 (0 : ℂ) := he.continuousAt.preimage_mem_nhds hW
    obtain ⟨ε, hε, hεW⟩ := Metric.mem_nhds_iff.mp hWpre
    have htend : Tendsto r atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    obtain ⟨k, hk⟩ := (htend.eventually (gt_mem_nhds (half_pos hε))).exists
    refine ⟨k, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    apply hεW
    apply mem_ball_zero_iff.mpr
    change |z.re| < r k ∧ |z.im| < r k ^ 2 at hz
    have hrle : r k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hsq : r k ^ 2 ≤ r k := by
      rw [pow_two]
      exact mul_le_of_le_one_right (hr k).le hrle
    exact (Complex.norm_le_abs_re_add_abs_im z).trans_lt (by linarith [hz.1, hz.2])

end RiemannMasullo
