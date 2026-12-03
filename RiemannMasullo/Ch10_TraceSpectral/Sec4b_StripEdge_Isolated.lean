module

public import RiemannMasullo.Ch09_HardySobolev.Sec2

/-! # Mellin divided differences up to the strip edges

The geometric singleton blocks of Theorem 10.4.3.5(2) can be tested using the
first Mellin moment minus a divided difference of two retained values.
-/

@[expose] public noncomputable section

namespace RiemannMasullo.Isolated

open MeasureTheory Set
open scoped ENNReal

local notation "E[" z ", " x "]" => Complex.exp (z * (x : ℂ))
local notation "D[" a ", " b ", " x "]" => max (Real.exp (a * x)) (Real.exp (b * x))
local notation "R[" z ", " w ", " x "]" =>
  ((E[w, x] - E[z, x]) / (w - z) - (x : ℂ) * E[z, x])

private theorem norm_strip_exp_le {a b : ℝ} {z : ℂ} (hz : z.re ∈ Icc a b) (x : ℝ) :
    ‖E[z, x]‖ ≤ D[a, b, x] := by
  rw [Complex.norm_exp, Complex.mul_re]
  simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  rcases le_total 0 x with hx | hx
  · exact le_max_of_le_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hz.2 hx))
  · exact le_max_of_le_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right hz.1 hx))

/-- Paper: Theorem 10.4.3.5(2), p. 472. A first Mellin jet differs from the divided
 difference of two values by a uniformly controlled kernel throughout the closed strip.
 Deviation: This estimates the omitted jet at a simple zero, including on an edge. -/
theorem norm_stripMellin_dividedDifference_error_le {a b : ℝ} {z w : ℂ}
    (hz : z.re ∈ Icc a b) (hw : w.re ∈ Icc a b) (hwz : w ≠ z) (x : ℝ) :
    ‖R[z, w, x]‖ ≤ 3 * D[a, b, x] * |x| * min 1 (‖w - z‖ * |x|) := by
  let d := w - z
  let r := ‖d‖ * |x|
  let W := D[a, b, x]
  have hd : d ≠ 0 := sub_ne_zero.mpr hwz
  have hdpos : 0 < ‖d‖ := norm_pos_iff.mpr hd
  have hr : 0 ≤ r := mul_nonneg (norm_nonneg _) (abs_nonneg _)
  have hW : 0 ≤ W := (Real.exp_pos (a * x)).le.trans (le_max_left _ _)
  have hwExp : ‖E[w, x]‖ ≤ W := norm_strip_exp_le hw x
  have hzExp : ‖E[z, x]‖ ≤ W := norm_strip_exp_le hz x
  change ‖(E[w, x] - E[z, x]) / d - (x : ℂ) * E[z, x]‖ ≤ 3 * W * |x| * min 1 r
  by_cases hs : r ≤ 1
  · rw [min_eq_right hs]
    have he : E[w, x] = E[z, x] * Complex.exp (d * (x : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      dsimp [d]
      ring
    have hfactor : (E[w, x] - E[z, x]) / d - (x : ℂ) * E[z, x] =
        E[z, x] * (Complex.exp (d * (x : ℂ)) - 1 - d * (x : ℂ)) / d := by
      rw [he]
      field_simp [hd]
    have hc : ‖d * (x : ℂ)‖ = r := by simp [r, Complex.norm_real, Real.norm_eq_abs]
    have hrem := Complex.norm_exp_sub_one_sub_id_le (hc.trans_le hs)
    rw [hc] at hrem
    have hcancel : r ^ 2 / ‖d‖ = |x| * r := by
      dsimp [r]
      field_simp [hdpos.ne']
    calc
      _ = ‖E[z, x]‖ * ‖Complex.exp (d * (x : ℂ)) - 1 - d * (x : ℂ)‖ / ‖d‖ := by
        rw [hfactor, norm_div, norm_mul]
      _ ≤ W * r ^ 2 / ‖d‖ := div_le_div_of_nonneg_right
        (mul_le_mul hzExp hrem (norm_nonneg _) hW) hdpos.le
      _ = W * |x| * r := by rw [mul_div_assoc, hcancel, mul_assoc]
      _ ≤ 3 * W * |x| * r := by
        have hn : 0 ≤ W * |x| * r := mul_nonneg (mul_nonneg hW (abs_nonneg _)) hr
        nlinarith only [hn]
  · have hs' : 1 ≤ r := le_of_lt (lt_of_not_ge hs)
    rw [min_eq_left hs']
    have hrecip : 1 / ‖d‖ ≤ |x| := (div_le_iff₀ hdpos).mpr (by simpa [r, mul_comm] using hs')
    calc
      _ ≤ (‖E[w, x]‖ + ‖E[z, x]‖) / ‖d‖ + |x| * ‖E[z, x]‖ := by
        apply (norm_sub_le _ _).trans
        rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact add_le_add
          (div_le_div_of_nonneg_right (norm_sub_le E[w, x] E[z, x]) hdpos.le) le_rfl
      _ ≤ (W + W) / ‖d‖ + |x| * W := add_le_add
        (div_le_div_of_nonneg_right (add_le_add hwExp hzExp) hdpos.le)
        (mul_le_mul_of_nonneg_left hzExp (abs_nonneg _))
      _ = (W + W) * (1 / ‖d‖) + |x| * W := by ring
      _ ≤ (W + W) * |x| + |x| * W := add_le_add
        (mul_le_mul_of_nonneg_left hrecip (add_nonneg hW hW)) le_rfl
      _ = 3 * W * |x| * 1 := by ring

private theorem edge_exp_sq (a b x : ℝ) :
    D[a, b, x] ^ 2 = max (Real.exp (2 * a * x)) (Real.exp (2 * b * x)) := by
  have he (c : ℝ) : Real.exp (c * x) ^ 2 = Real.exp (2 * c * x) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  rcases le_total (a * x) (b * x) with h | h
  · rw [max_eq_right (Real.exp_le_exp.mpr h), he,
      max_eq_right (Real.exp_le_exp.mpr (by linarith))]
  · rw [max_eq_left (Real.exp_le_exp.mpr h), he,
      max_eq_left (Real.exp_le_exp.mpr (by linarith))]

local notation "P[" s ", " z ", " w ", " x "]" =>
  (x ^ 2 * min 1 (‖w - z‖ * |x|) ^ 2 * ((1 + x ^ 2) ^ (s / 2))⁻¹)

/-- Paper: Theorem 10.4.3.5(2), p. 472. For the sharp weighted strip, the squared reciprocal
 density cancels the growth from the two closed-strip Mellin values. The remaining majorant
 records the distance between the sites as a truncated first power before squaring. -/
theorem sq_stripMellin_dividedDifference_error_mul_inv_density_le {a b s : ℝ} {z w : ℂ}
    (hz : z.re ∈ Icc a b) (hw : w.re ∈ Icc a b) (hwz : w ≠ z) (x : ℝ) :
    ‖R[z, w, x]‖ ^ 2 * (intervalSobolevDensity a b s x)⁻¹ ≤ 9 * P[s, z, w, x] := by
  have hD : 0 < D[a, b, x] := (Real.exp_pos (a * x)).trans_le (le_max_left _ _)
  have hden : 0 < intervalSobolevDensity a b s x := by
    unfold intervalSobolevDensity
    exact mul_pos ((Real.exp_pos _).trans_le (le_max_left _ _))
      (Real.rpow_pos_of_pos (by positivity) _)
  calc
    _ ≤ (3 * D[a, b, x] * |x| * min 1 (‖w - z‖ * |x|)) ^ 2 *
        (intervalSobolevDensity a b s x)⁻¹ := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (norm_stripMellin_dividedDifference_error_le hz hw hwz x) 2)
      (inv_nonneg.mpr hden.le)
    _ = _ := by
      rw [intervalSobolevDensity, ← edge_exp_sq, mul_inv]
      calc
        _ = 9 * (|x| ^ 2) * min 1 (‖w - z‖ * |x|) ^ 2 *
            (D[a, b, x] ^ 2 * (D[a, b, x] ^ 2)⁻¹) * ((1 + x ^ 2) ^ (s / 2))⁻¹ := by ring
        _ = _ := by
          rw [mul_inv_cancel₀ (pow_ne_zero 2 hD.ne'), mul_one, sq_abs]
          ring

private theorem weighted_integral_mul_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f k : X → ℂ} {ρ : X → ℝ} (hρ : Measurable ρ) (hpos : ∀ x, 0 < ρ x)
    (hf : AEStronglyMeasurable f μ) (hk : AEStronglyMeasurable k μ)
    (hF : Integrable (fun x ↦ ‖f x‖ ^ 2 * ρ x) μ)
    (hK : Integrable (fun x ↦ ‖k x‖ ^ 2 * (ρ x)⁻¹) μ) :
    Integrable (fun x ↦ f x * k x) μ ∧
      ‖∫ x, f x * k x ∂μ‖ ≤ (Real.sqrt (∫ x, ‖f x‖ ^ 2 * ρ x ∂μ)) *
        Real.sqrt (∫ x, ‖k x‖ ^ 2 * (ρ x)⁻¹ ∂μ) := by
  let F : X → ℝ := fun x ↦ ‖f x‖ * Real.sqrt (ρ x)
  let K : X → ℝ := fun x ↦ ‖k x‖ / Real.sqrt (ρ x)
  have hF0 (x : X) : 0 ≤ F x := mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
  have hK0 (x : X) : 0 ≤ K x := div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
  have hFs (x : X) : ‖F x‖ ^ 2 = ‖f x‖ ^ 2 * ρ x := by
    rw [Real.norm_of_nonneg (hF0 x)]
    dsimp [F]
    rw [mul_pow, Real.sq_sqrt (hpos x).le]
  have hKs (x : X) : ‖K x‖ ^ 2 = ‖k x‖ ^ 2 * (ρ x)⁻¹ := by
    rw [Real.norm_of_nonneg (hK0 x)]
    dsimp [K]
    rw [div_pow, Real.sq_sqrt (hpos x).le, div_eq_mul_inv]
  have hLpF : MemLp F 2 μ := (memLp_two_iff_integrable_sq_norm
    (hf.norm.mul hρ.sqrt.aestronglyMeasurable)).2 (hF.congr (ae_of_all _ fun x ↦ (hFs x).symm))
  have hKm : AEStronglyMeasurable K μ :=
    (hk.norm.aemeasurable.div hρ.sqrt.aemeasurable).aestronglyMeasurable
  have hLpK : MemLp K 2 μ := (memLp_two_iff_integrable_sq_norm hKm).2
    (hK.congr (ae_of_all _ fun x ↦ (hKs x).symm))
  have hFK (x : X) : ‖f x * k x‖ = F x * K x := by
    rw [norm_mul]
    dsimp [F, K]
    field_simp [(Real.sqrt_pos.mpr (hpos x)).ne']
  have hFKi : Integrable (fun x ↦ F x * K x) μ := hLpF.integrable_mul hLpK
  have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (ae_of_all μ hF0) (ae_of_all μ hK0)
    (show MemLp F (ENNReal.ofReal 2) μ by simpa using hLpF)
    (show MemLp K (ENNReal.ofReal 2) μ by simpa using hLpK)
  have hFss (x : X) : F x ^ 2 = ‖f x‖ ^ 2 * ρ x := by
    simpa only [Real.norm_of_nonneg (hF0 x)] using hFs x
  have hKss (x : X) : K x ^ 2 = ‖k x‖ ^ 2 * (ρ x)⁻¹ := by
    simpa only [Real.norm_of_nonneg (hK0 x)] using hKs x
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow, hFss, hKss] at hholder
  exact ⟨(integrable_norm_iff (hf.mul hk)).mp (hFKi.congr (ae_of_all _ fun x ↦ (hFK x).symm)),
    (norm_integral_le_of_norm_le hFKi (ae_of_all _ fun x ↦ (hFK x).le)).trans hholder⟩

/-- Paper: Theorem 10.4.3.5(2), p. 472. For a measurable model with the sharp strip
 density, the divided-difference error in the first Mellin moment is bounded by the
 weighted norm and the square root of the truncated reciprocal-weight moment.
 The moment hypothesis can be checked on the pushforward of the measure by the log norm. -/
theorem norm_integral_stripMellin_dividedDifference_error_le {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {L : X → ℝ} (hL : Measurable L) {f : X → ℂ} (hf : AEStronglyMeasurable f μ)
    {a b s : ℝ} {z w : ℂ} (hz : z.re ∈ Icc a b) (hw : w.re ∈ Icc a b) (hwz : w ≠ z)
    (hW : Integrable (fun x ↦ ‖f x‖ ^ 2 * intervalSobolevDensity a b s (L x)) μ)
    (hP : Integrable (fun x ↦ P[s, z, w, L x]) μ) :
    Integrable (fun x ↦ f x * R[z, w, L x]) μ ∧
      ‖∫ x, f x * R[z, w, L x] ∂μ‖ ≤ 3 *
      Real.sqrt (∫ x, ‖f x‖ ^ 2 * intervalSobolevDensity a b s (L x) ∂μ) *
      Real.sqrt (∫ x, P[s, z, w, L x] ∂μ) := by
  let ρ := fun x : X ↦ intervalSobolevDensity a b s (L x)
  let k := fun x : X ↦ R[z, w, L x]
  have hρ : Measurable ρ := by
    unfold ρ intervalSobolevDensity
    fun_prop
  have hpos (x : X) : 0 < ρ x := by
    dsimp [ρ, intervalSobolevDensity]
    exact mul_pos ((Real.exp_pos _).trans_le (le_max_left _ _))
      (Real.rpow_pos_of_pos (by positivity) _)
  have hk : Measurable k := by
    unfold k
    fun_prop
  have hle (x : X) : ‖k x‖ ^ 2 * (ρ x)⁻¹ ≤ 9 * P[s, z, w, L x] :=
    sq_stripMellin_dividedDifference_error_mul_inv_density_le hz hw hwz (L x)
  have hwr (x : X) : 0 ≤ ‖k x‖ ^ 2 * (ρ x)⁻¹ := by positivity [hpos x]
  have hK : Integrable (fun x ↦ ‖k x‖ ^ 2 * (ρ x)⁻¹) μ :=
    (hP.const_mul 9).mono' ((hk.norm.pow_const 2).mul hρ.inv).aestronglyMeasurable
      (ae_of_all μ fun x ↦ by
        change ‖‖k x‖ ^ 2 * (ρ x)⁻¹‖ ≤ _
        rw [Real.norm_of_nonneg (hwr x)]
        exact hle x)
  obtain ⟨hi, hbound⟩ := weighted_integral_mul_le hρ hpos hf hk.aestronglyMeasurable hW hK
  refine ⟨hi, hbound.trans ?_⟩
  have hcompare := Real.sqrt_le_sqrt (integral_mono hK (hP.const_mul 9) hle)
  rw [integral_const_mul, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 9)] at hcompare
  have h3 : Real.sqrt (9 : ℝ) = 3 := by
    rw [← show (3 : ℝ) ^ 2 = 9 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h3] at hcompare
  calc
    _ ≤ Real.sqrt (∫ x, ‖f x‖ ^ 2 * ρ x ∂μ) * (3 * Real.sqrt (∫ x, P[s, z, w, L x] ∂μ)) :=
      mul_le_mul_of_nonneg_left hcompare (Real.sqrt_nonneg _)
    _ = _ := by dsimp [ρ]; ring

private theorem integrable_stripMellin_dividedDifference_majorant {s : ℝ} (hs : 3 < s)
    (z w : ℂ) : Integrable (fun x : ℝ ↦ P[s, z, w, x]) volume := by
  have hdim : ((Module.finrank ℝ ℝ : ℕ) : ℝ) < s - 2 := by
    rw [Module.finrank_self]
    push_cast
    linarith
  refine (integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := volume) hdim).mono'
    (by fun_prop) (ae_of_all _ fun x ↦ ?_)
  have hmin0 : 0 ≤ min 1 (‖w - z‖ * |x|) := le_min (by norm_num) (by positivity)
  have hmin1 : min 1 (‖w - z‖ * |x|) ≤ 1 := min_le_left _ _
  have hsquare : min 1 (‖w - z‖ * |x|) ^ 2 ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ hmin0 hmin1 2
  have hpos : 0 < 1 + x ^ 2 := by positivity
  have hpow : (1 + x ^ 2) ^ (-(s - 2) / 2) =
      (1 + x ^ 2) * ((1 + x ^ 2) ^ (s / 2))⁻¹ := by
    calc
      _ = (1 + x ^ 2) ^ (1 + -(s / 2)) := by congr 1; ring
      _ = _ := by rw [Real.rpow_add hpos, Real.rpow_one, Real.rpow_neg hpos.le]
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ P[s, z, w, x]),
    Real.norm_eq_abs, sq_abs, hpow]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  calc
    x ^ 2 * min 1 (‖w - z‖ * |x|) ^ 2 ≤ x ^ 2 * 1 :=
      mul_le_mul_of_nonneg_left hsquare (sq_nonneg _)
    _ ≤ 1 + x ^ 2 := by linarith

/-- Paper: Theorem 10.4.3.5(2), p. 472. If two closed-strip Mellin values vanish,
 the first moment at either site is bounded by the divided-difference error. This uses
 the sharp strip weight without a lower bound on distance to its boundary.
 Reconstruction: This is the analytic estimate used when testing a geometric block
 at a simple zero. The two values and the first moment may include a unitary character
 by absorbing it into the function. -/
theorem norm_stripMellin_firstMoment_le_of_vanishing {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {L : X → ℝ} (hL : Measurable L) {c : ℝ≥0∞}
    (hc : c ≠ ∞) (hmap : Measure.map L μ = c • (volume : Measure ℝ))
    {f : X → ℂ} (hf : AEStronglyMeasurable f μ) {a b s : ℝ} (hs : 3 < s)
    {z w : ℂ} (hz : z.re ∈ Icc a b) (hw : w.re ∈ Icc a b) (hwz : w ≠ z)
    (hW : Integrable (fun x ↦ ‖f x‖ ^ 2 * intervalSobolevDensity a b s (L x)) μ)
    (hIz : Integrable (fun x ↦ f x * E[z, L x]) μ)
    (hIw : Integrable (fun x ↦ f x * E[w, L x]) μ)
    (hVz : (∫ x, f x * E[z, L x] ∂μ) = 0)
    (hVw : (∫ x, f x * E[w, L x] ∂μ) = 0) :
    Integrable (fun x ↦ f x * ((L x : ℂ) * E[z, L x])) μ ∧
      ‖∫ x, f x * ((L x : ℂ) * E[z, L x]) ∂μ‖ ≤ 3 *
      Real.sqrt (∫ x, ‖f x‖ ^ 2 * intervalSobolevDensity a b s (L x) ∂μ) *
      Real.sqrt (∫ x, P[s, z, w, L x] ∂μ) := by
  have hP : Integrable (fun x ↦ P[s, z, w, L x]) μ := by
    have h : Integrable (fun x : ℝ ↦ P[s, z, w, x]) (Measure.map L μ) :=
      hmap ▸ (integrable_stripMellin_dividedDifference_majorant hs z w).smul_measure hc
    exact h.comp_measurable hL
  obtain ⟨hR, hbound⟩ :=
    norm_integral_stripMellin_dividedDifference_error_le hL hf hz hw hwz hW hP
  let Q : X → ℂ := fun x ↦ (f x * E[w, L x] - f x * E[z, L x]) / (w - z)
  have hQ : Integrable Q μ := (hIw.sub hIz).div_const _
  have hQzero : (∫ x, Q x ∂μ) = 0 := by
    dsimp [Q]
    rw [integral_div, integral_sub hIw hIz, hVw, hVz, sub_self, zero_div]
  have hsplit : (fun x ↦ f x * ((L x : ℂ) * E[z, L x])) =
      fun x ↦ Q x - f x * R[z, w, L x] := by
    funext x
    dsimp [Q]
    rw [← mul_sub, mul_div_assoc]
    ring
  rw [hsplit, integral_sub hQ hR, hQzero, zero_sub, norm_neg]
  exact ⟨hQ.sub hR, hbound⟩

end RiemannMasullo.Isolated
