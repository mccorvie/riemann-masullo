module

public import RiemannMasullo.Ch12_TraceGeometric.Sec4_ReflectedPolarVector
public import RiemannMasullo.ForMathlib.Analysis.Fourier.L2ConvolutionPhase
import Mathlib.MeasureTheory.Function.Holder
import RiemannMasullo.Ch12_TraceGeometric.Sec4_CenteredSpatialCutoff
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.Ring

/-! # Removing the spatial cutoff from the reflected polar pairing -/

public noncomputable section

open Filter Function MeasureTheory Set
open scoped Convolution ENNReal FourierTransform InnerProductSpace Topology

namespace RiemannMasullo

local notation "FlatL2" => Lp ℂ 2 (volume : Measure ℝ)
local notation "fourierL2" => Lp.fourierTransformₗᵢ ℝ ℂ
local notation "cmul" => ContinuousLinearMap.mul ℂ ℂ
local notation "e(" a ")" =>
  Set.indicator (Ici a) (fun y : ℝ ↦ Real.exp ((a - y) / 2))
local notation "flatProd" => Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)

private theorem integrable_normalizedHalflineExponential (a : ℝ) :
    Integrable (fun x ↦ (e(a) x : ℂ)) := by
  have h : IntegrableOn (fun y : ℝ ↦ Real.exp ((-(1 / 2 : ℝ)) * y)) (Ioi a) :=
    integrableOn_exp_mul_Ioi (a := -(1 / 2 : ℝ)) (by norm_num) a
  have h' : IntegrableOn (fun y : ℝ ↦ Real.exp ((a - y) / 2)) (Ioi a) := by
    have hh (y : ℝ) : Real.exp ((a - y) / 2) =
        Real.exp (a / 2) * Real.exp ((-(1 / 2 : ℝ)) * y) := by
      rw [← Real.exp_add]
      congr 1
      ring
    simp_rw [hh]
    exact h.const_mul _
  exact ((integrable_indicator_iff measurableSet_Ici).2
    ((integrableOn_Ici_iff_integrableOn_Ioi).2 h')).ofReal

private theorem norm_normalizedHalflineExponential_le_one (a x : ℝ) :
    ‖(e(a) x : ℂ)‖ ≤ 1 := by
  by_cases hx : x ∈ Ici a
  · rw [indicator_of_mem hx, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (by norm_num))
  · simp [indicator_of_notMem hx]

/-- The phase-free polar convolution pairing is independent of the position
of the half-line, and has the exponential autocorrelation value. -/
theorem exists_reflectedPolarConvolution_pairing
    (U : FlatL2 ≃ₗᵢ[ℂ] FlatL2) (m : ℝ → ℂ)
    (hU : ∀ v, (fourierL2 (U v) : ℝ → ℂ) =ᵐ[volume] fun ξ ↦
      star (m ξ) * (fourierL2 v : FlatL2) ξ)
    (hm : ∀ᵐ ξ ∂volume, ‖m ξ‖ = 1)
    {k q : ℝ → ℂ} (hk : Integrable k) (hq : Integrable q)
    (hphase : ∀ᵐ ξ ∂volume, 𝓕 q ξ = m ξ * 𝓕 k ξ) (a : ℝ) :
    ∃ v : FlatL2, (v : ℝ → ℂ) =ᵐ[volume] (q ⋆[cmul] fun x ↦ (e(a) x : ℂ)) ∧
      ⟪U.symm (normalizedHalflineExponentialL2 a), v⟫_ℂ =
        ∫ t, k t * (Real.exp (-|t| / 2) : ℂ) := by
  obtain ⟨v, w, hEq, hv, hw⟩ := exists_L2_convolution_phase_transfer U m hU hm hk hq
    (integrable_normalizedHalflineExponential a) (norm_normalizedHalflineExponential_le_one a) hphase
  refine ⟨v, hv, ?_⟩
  calc
    _ = ⟪normalizedHalflineExponentialL2 a, w⟫_ℂ := by
      rw [← U.inner_map_map, U.apply_symm_apply, hEq]
    _ = ∫ x, (e(a) x : ℂ) * (∫ t, k t * (e(a) (x - t) : ℂ)) := by
      rw [(normalizedHalflineExponentialL2_inner_spec a w).2]
      apply integral_congr_ae
      filter_upwards [hw] with x hx
      rw [hx]
      rfl
    _ = _ := integral_normalizedHalflineExponential_convolution_pairing a k hk

private theorem reflectedExp_add_of_nonnegative_lag {a u t : ℝ}
    (hu : a ≤ u) (ht : 0 ≤ t) :
    e(a) (u + t) = e(a) u * Real.exp (-t / 2) := by
  rw [indicator_of_mem (show u + t ∈ Ici a by
    exact hu.trans (le_add_of_nonneg_right ht)), indicator_of_mem hu,
    ← Real.exp_add]
  congr 1
  ring

/-- On nonnegative lags the input cutoff appears only in the source moment of
the normalized reflected exponential. The two-variable integrand is integrable. -/
private theorem reflectedExponential_positiveLag_sourceMoment
    (a : ℝ) (h β : ℝ → ℂ) (hh : Integrable h) (hSupport : ∀ t < 0, h t = 0)
    (hβm : Measurable β) (hβ : ∀ u, ‖β u‖ ≤ 1) :
    Integrable (fun p : ℝ × ℝ ↦ h p.2 * β p.1 * (e(a) p.1 : ℂ) *
      (e(a) (p.1 + p.2) : ℂ)) flatProd ∧
      (∫ p : ℝ × ℝ, h p.2 * β p.1 * (e(a) p.1 : ℂ) * (e(a) (p.1 + p.2) : ℂ)
        ∂flatProd) =
      (∫ t : ℝ, h t * (Real.exp (-t / 2) : ℂ)) *
        (∫ u : ℝ, β u * ((e(a) u * e(a) u : ℝ) : ℂ)) := by
  let H (t : ℝ) := h t * (Real.exp (-t / 2) : ℂ)
  let W (u : ℝ) := β u * ((e(a) u * e(a) u : ℝ) : ℂ)
  let decay (t : ℝ) : ℂ := Real.exp (-max 0 t / 2)
  have hdec : Continuous decay := Complex.continuous_ofReal.comp <|
    Real.continuous_exp.comp (((continuous_const.max continuous_id).neg).div_const 2)
  have hdecBound (t : ℝ) : ‖decay t‖ ≤ 1 := by
    rw [show decay t = (Real.exp (-max 0 t / 2) : ℂ) from rfl,
      Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (le_max_left 0 t)) (by norm_num))
  have hH : Integrable H := by
    refine (hh.mul_bdd hdec.aestronglyMeasurable (ae_of_all _ hdecBound)).congr ?_
    filter_upwards with t
    by_cases ht : 0 ≤ t
    · simp [H, decay, max_eq_right ht]
    · simp [H, hSupport t (lt_of_not_ge ht)]
  have hSquare : Integrable (fun u : ℝ ↦ ((e(a) u * e(a) u : ℝ) : ℂ)) := by
    have hReal : Integrable (fun u : ℝ ↦ e(a) u * e(a) u) := by
      simpa only [sub_zero] using integrable_normalizedHalflineExponential_mul_shift a 0
    exact hReal.ofReal
  have hW : Integrable W := hSquare.bdd_mul hβm.aestronglyMeasurable (ae_of_all _ hβ)
  have hFactor (p : ℝ × ℝ) :
      h p.2 * β p.1 * (e(a) p.1 : ℂ) * (e(a) (p.1 + p.2) : ℂ) = W p.1 * H p.2 := by
    by_cases ht : 0 ≤ p.2
    · by_cases hu : a ≤ p.1
      · rw [reflectedExp_add_of_nonnegative_lag hu ht]
        simp only [W, H, Complex.ofReal_mul]
        ring
      · have hz : e(a) p.1 = 0 := indicator_of_notMem hu _
        simp [W, hz]
    · simp [H, hSupport p.2 (lt_of_not_ge ht)]
  simp_rw [hFactor]
  exact ⟨hW.mul_prod hH, (integral_prod_mul W H).trans (mul_comm _ _)⟩

/-- Output-lag convolution form of the nonnegative-lag reflected pairing. -/
private theorem reflectedExponential_positiveLag_convolution_sourceMoment
    (a : ℝ) (h β : ℝ → ℂ) (hh : Integrable h) (hSupport : ∀ t < 0, h t = 0)
    (hβm : Measurable β) (hβ : ∀ u, ‖β u‖ ≤ 1) :
    (∫ x : ℝ, (e(a) x : ℂ) *
      (∫ t : ℝ, h t * β (x - t) * (e(a) (x - t) : ℂ))) =
      (∫ t : ℝ, h t * (Real.exp (-t / 2) : ℂ)) *
        (∫ u : ℝ, β u * ((e(a) u * e(a) u : ℝ) : ℂ)) := by
  let F (p : ℝ × ℝ) := h p.2 * β p.1 * (e(a) p.1 : ℂ) * (e(a) (p.1 + p.2) : ℂ)
  let G (p : ℝ × ℝ) := F (p.1 - p.2, p.2)
  have ⟨hF, hTrace⟩ := reflectedExponential_positiveLag_sourceMoment a h β hh hSupport hβm hβ
  have hShift : MeasurePreserving (fun p : ℝ × ℝ ↦ (p.1 - p.2, p.2))
      flatProd flatProd :=
    (Measure.measurePreserving_swap (μ := volume) (ν := volume)).comp
      (measurePreserving_prod_sub_swap volume volume)
  have hG : Integrable G flatProd :=
    hShift.integrable_comp_of_integrable hF
  calc
    _ = ∫ x : ℝ, ∫ t : ℝ, G (x, t) := by
      apply integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      rw [← integral_const_mul]
      apply integral_congr_ae (ae_of_all _ fun t ↦ ?_)
      simp only [G, F, sub_add_cancel]
      ring
    _ = ∫ t : ℝ, ∫ x : ℝ, G (x, t) := integral_integral_swap hG
    _ = ∫ t : ℝ, ∫ u : ℝ, F (u, t) := by
      exact integral_congr_ae (ae_of_all _ fun t ↦
        integral_sub_right_eq_self (μ := volume) (fun u : ℝ ↦ F (u, t)) t)
    _ = ∫ p : ℝ × ℝ, F p ∂flatProd := (integral_prod_symm F hF).symm
    _ = _ := hTrace

/-- The same identity for the unit L² vector used as the reflected polar line. -/
theorem normalizedHalflineExponentialL2_positiveLag_sourceMoment
    (a : ℝ) (h β : ℝ → ℂ) (hh : Integrable h) (hSupport : ∀ t < 0, h t = 0)
    (hβm : Measurable β) (hβ : ∀ u, ‖β u‖ ≤ 1) (v : FlatL2)
    (hv : (v : ℝ → ℂ) =ᵐ[volume]
      fun x ↦ ∫ t : ℝ, h t * β (x - t) * (e(a) (x - t) : ℂ)) :
    ⟪normalizedHalflineExponentialL2 a, v⟫_ℂ =
      (∫ t : ℝ, h t * (Real.exp (-t / 2) : ℂ)) *
        (∫ u : ℝ, β u * ((e(a) u * e(a) u : ℝ) : ℂ)) := by
  rw [(normalizedHalflineExponentialL2_inner_spec a v).2]
  refine (integral_congr_ae (hv.mono fun x hx ↦ congrArg ((e(a) x : ℂ) * ·) hx)).trans ?_
  exact reflectedExponential_positiveLag_convolution_sourceMoment a h β hh hSupport hβm hβ

private theorem reflectedExponentialConvolution_eq_setIntegral (q : ℝ → ℂ) (a x : ℝ) :
    (q ⋆[cmul] fun y ↦ (e(a) y : ℂ)) x =
      ∫ y in Ici a, q (x - y) * (Real.exp ((a - y) / 2) : ℂ) := by
  rw [convolution_mul_swap, ← integral_indicator measurableSet_Ici]
  apply integral_congr_ae
  refine ae_of_all _ fun y ↦ ?_
  by_cases hy : y ∈ Ici a
  · simp only [indicator_of_mem hy]
  · simp only [indicator_of_notMem hy, Complex.ofReal_zero, mul_zero]

private theorem reflectedExponentialConvolution_center (q : ℝ → ℂ) (a z : ℝ) :
    (q ⋆[cmul] fun y ↦ (e(a) y : ℂ)) (z + a) =
      (q ⋆[cmul] fun y ↦ (e(0) y : ℂ)) z := by
  have hE (x : ℝ) : e(a) (x + a) = e(0) x := by
    have hm : x + a ∈ Ici a ↔ x ∈ Ici (0 : ℝ) := by
      simpa only [mem_Ici, zero_add] using
        (add_le_add_iff_right a : 0 + a ≤ x + a ↔ 0 ≤ x)
    by_cases hx : x ∈ Ici (0 : ℝ)
    · simp only [indicator_of_mem (hm.mpr hx), indicator_of_mem hx]
      congr 1
      ring
    · simp only [indicator_of_notMem (mt hm.mp hx), indicator_of_notMem hx]
  simp only [MeasureTheory.convolution_def]
  apply integral_congr_ae
  refine ae_of_all _ fun t ↦ ?_
  change q t * (e(a) (z + a - t) : ℂ) = q t * (e(0) (z - t) : ℂ)
  rw [show z + a - t = z - t + a by ring, hE]

private theorem reflectedExp_nonneg (a x : ℝ) : 0 ≤ e(a) x := by
  by_cases hx : x ∈ Ici a
  · rw [indicator_of_mem hx]
    exact (Real.exp_pos _).le
  · rw [indicator_of_notMem hx]

private theorem norm_maskedReflectedConvolution_le
    {q : ℝ → ℂ} (hq : Integrable q) (a : ℝ) (β : ℝ → ℂ)
    (hβ : ∀ u, ‖β u‖ ≤ 1) (x : ℝ) :
    ‖(q ⋆[cmul] fun u ↦ β u * (e(a) u : ℂ)) x‖ ≤
      ‖((fun t ↦ (‖q t‖ : ℂ)) ⋆[cmul] fun u ↦ (e(a) u : ℂ)) x‖ := by
  have hMeas : Measurable (e(a)) :=
    (Real.continuous_exp.comp
      ((continuous_const.sub continuous_id).div_const 2)).measurable.indicator measurableSet_Ici
  have hInt : Integrable (fun t ↦ ‖q t‖ * e(a) (x - t)) := by
    refine hq.norm.mul_bdd (c := 1)
      (hMeas.comp (measurable_const.sub measurable_id)).aestronglyMeasurable ?_
    exact ae_of_all _ fun t ↦ by
      simpa only [Complex.norm_real, Real.norm_eq_abs] using
        norm_normalizedHalflineExponential_le_one a (x - t)
  simp only [MeasureTheory.convolution_def]
  change ‖∫ t, q t * (β (x - t) * (e(a) (x - t) : ℂ))‖ ≤
    ‖∫ t, (‖q t‖ : ℂ) * (e(a) (x - t) : ℂ)‖
  calc
    _ ≤ ∫ t, ‖q t‖ * e(a) (x - t) := by
      apply norm_integral_le_of_norm_le hInt
      filter_upwards with t
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (reflectedExp_nonneg a _)]
      exact mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_left (reflectedExp_nonneg a _) (hβ _)) (norm_nonneg _)
    _ = _ := by
      simp_rw [← Complex.ofReal_mul]
      rw [integral_complex_ofReal, Complex.norm_real,
        Real.norm_of_nonneg (integral_nonneg fun t ↦
          mul_nonneg (norm_nonneg _) (reflectedExp_nonneg a _))]

private theorem flatL2_norm_sq (v : FlatL2) : ‖v‖ ^ 2 = ∫ x, ‖v x‖ ^ 2 := by
  rw [@InnerProductSpace.norm_sq_eq_re_inner ℂ, L2.inner_def]
  simp_rw [inner_self_eq_norm_sq_to_K]
  norm_cast

private theorem exists_realSpatialMask (ρ : ℝ → ℝ) (hm : Measurable ρ)
    (hb : ∀ x, |ρ x| ≤ 1) :
    ∃ M : FlatL2 →L[ℂ] FlatL2,
      ∀ v, (M v : ℝ → ℂ) =ᵐ[volume] fun x ↦ (ρ x : ℂ) * v x := by
  let s (x : ℝ) : ℂ := ρ x
  have hs : MemLp s ∞ (volume : Measure ℝ) := memLp_top_of_bound
    (Complex.measurable_ofReal.comp hm).aestronglyMeasurable 1
    (ae_of_all _ fun x ↦ by simpa only [s, Complex.norm_real, Real.norm_eq_abs] using hb x)
  refine ⟨(cmul).holderL volume ∞ 2 2 (hs.toLp s), fun v ↦ ?_⟩
  exact ((cmul).coeFn_holder (r := 2) (hs.toLp s) v).trans
    (hs.coeFn_toLp.mono fun x hx ↦ congrArg (· * v x) hx)

private theorem norm_sq_masked_reflectedExponential_error
    (q : ℝ → ℂ) (a : ℝ) (ρ : ℝ → ℝ)
    (M : FlatL2 →L[ℂ] FlatL2) (v : FlatL2)
    (hM : (M v : ℝ → ℂ) =ᵐ[volume] fun x ↦ (ρ x : ℂ) * v x)
    (hv : (v : ℝ → ℂ) =ᵐ[volume] (q ⋆[cmul] fun y ↦ (e(a) y : ℂ))) :
    ‖M v - v‖ ^ 2 =
      ∫ z, (ρ (z + a) - 1) ^ 2 * ‖(q ⋆[cmul] fun y ↦ (e(0) y : ℂ)) z‖ ^ 2 := by
  let g := q ⋆[cmul] fun y ↦ (e(a) y : ℂ)
  calc
    ‖M v - v‖ ^ 2 = ∫ x, (ρ x - 1) ^ 2 * ‖g x‖ ^ 2 := by
      rw [flatL2_norm_sq]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_sub (M v) v, hM, hv]
        with x hsub hmask hx
      change (M v - v) x = M v x - v x at hsub
      change M v x = (ρ x : ℂ) * v x at hmask
      change v x = g x at hx
      rw [hsub, hmask, hx]
      calc
        ‖(ρ x : ℂ) * g x - g x‖ ^ 2 = ‖((ρ x - 1 : ℝ) : ℂ) * g x‖ ^ 2 := by
          rw [Complex.ofReal_sub, Complex.ofReal_one, sub_mul, one_mul]
        _ = _ := by rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    _ = ∫ z, (ρ (z + a) - 1) ^ 2 * ‖g (z + a)‖ ^ 2 :=
      (integral_add_right_eq_self (μ := volume) (fun x : ℝ ↦ (ρ x - 1) ^ 2 * ‖g x‖ ^ 2) a).symm
    _ = _ := by simp_rw [g, reflectedExponentialConvolution_center]

/-- The cutoff correction tends to the unmasked exponential pairing whenever
the masks eventually equal one at each fixed coordinate after centering.
The proof estimates the missed convolution row in L². -/
theorem tendsto_reflectedPolarConvolution_pairing
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (U : FlatL2 ≃ₗᵢ[ℂ] FlatL2) (m : ℝ → ℂ)
    (hU : ∀ v, (fourierL2 (U v) : ℝ → ℂ) =ᵐ[volume] fun ξ ↦
      star (m ξ) * (fourierL2 v : FlatL2) ξ)
    (hm : ∀ᵐ ξ ∂volume, ‖m ξ‖ = 1)
    {k q : ℝ → ℂ} (hk : Integrable k) (hq : Integrable q)
    (hphase : ∀ᵐ ξ ∂volume, 𝓕 q ξ = m ξ * 𝓕 k ξ)
    (a : ι → ℝ) (ρ : ι → ℝ → ℝ) (hρm : ∀ i, Measurable (ρ i))
    (hρ : ∀ i x, |ρ i x| ≤ 1) (hOne : ∀ z, ∀ᶠ i in l, ρ i (z + a i) = 1) :
    Tendsto (fun i ↦ ∫ x, (starRingEnd ℂ) (U.symm (normalizedHalflineExponentialL2 (a i)) x) *
        ((ρ i x : ℂ) * ∫ y in Ici (a i), q (x - y) * (Real.exp ((a i - y) / 2) : ℂ)))
      l (𝓝 (∫ t, k t * (Real.exp (-|t| / 2) : ℂ))) := by
  let g₀ := q ⋆[cmul] fun y ↦ (e(0) y : ℂ)
  have hg₀ : MemLp g₀ 2 volume := memLp_mul_convolution_two_of_integrable_of_bound hq
    (integrable_normalizedHalflineExponential 0) (norm_normalizedHalflineExponential_le_one 0)
  have hSq := tendsto_integral_sq_sub_mask_of_eventually_one (l := l)
    (fun i z ↦ ρ i (z + a i))
    (.of_forall fun i ↦ ((hρm i).comp (measurable_id.add measurable_const)).aestronglyMeasurable)
    (.of_forall fun i ↦ ae_of_all _ fun z ↦ hρ i (z + a i)) (ae_of_all _ hOne)
    (fun z ↦ ‖g₀ z‖ ^ 2) ((memLp_two_iff_integrable_sq_norm hg₀.aestronglyMeasurable).mp hg₀)
  have hSqrt := (Real.continuous_sqrt.tendsto (0 : ℝ)).comp hSq
  rw [Real.sqrt_zero] at hSqrt
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) (.of_forall fun i ↦ ?_) hSqrt
  obtain ⟨v, hv, hPair⟩ := exists_reflectedPolarConvolution_pairing
    U m hU hm hk hq hphase (a i)
  obtain ⟨M, hM⟩ := exists_realSpatialMask (ρ i) (hρm i) (hρ i)
  let w := U.symm (normalizedHalflineExponentialL2 (a i))
  have hMasked : (∫ x, (starRingEnd ℂ) (w x) *
      ((ρ i x : ℂ) * ∫ y in Ici (a i), q (x - y) * (Real.exp ((a i - y) / 2) : ℂ))) =
      ⟪w, M v⟫_ℂ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hM v, hv] with x hmrow hvrow
    change M v x = (ρ i x : ℂ) * v x at hmrow
    rw [RCLike.inner_apply', hmrow, hvrow, reflectedExponentialConvolution_eq_setIntegral]
  change ‖(∫ x, (starRingEnd ℂ) (w x) *
    ((ρ i x : ℂ) * ∫ y in Ici (a i), q (x - y) * (Real.exp ((a i - y) / 2) : ℂ))) -
    (∫ t, k t * (Real.exp (-|t| / 2) : ℂ))‖ ≤ _
  rw [hMasked, ← hPair, ← inner_sub_right]
  have hNorm : ‖w‖ = 1 := (U.symm.norm_map _).trans (norm_normalizedHalflineExponentialL2 (a i))
  have hErr := norm_sq_masked_reflectedExponential_error q (a i) (ρ i) M v (hM v) hv
  calc
    _ ≤ ‖w‖ * ‖M v - v‖ := norm_inner_le_norm _ _
    _ = ‖M v - v‖ := by rw [hNorm, one_mul]
    _ = _ := by
      change ‖M v - v‖ = Real.sqrt (∫ z, (ρ i (z + a i) - 1) ^ 2 *
        ‖(q ⋆[cmul] fun y ↦ (e(0) y : ℂ)) z‖ ^ 2)
      rw [← hErr]
      exact (Real.sqrt_sq (norm_nonneg _)).symm

/-- For nonnegative lags and a zero half-Mellin moment, a centered spatial
observer has zero limiting reflected polar pairing for any bounded family
of measurable source masks. -/
theorem tendsto_reflectedPolarConvolution_positiveLag_polarNull
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (U : FlatL2 ≃ₗᵢ[ℂ] FlatL2) (m : ℝ → ℂ)
    (hU : ∀ v, (fourierL2 (U v) : ℝ → ℂ) =ᵐ[volume] fun ξ ↦
      star (m ξ) * (fourierL2 v : FlatL2) ξ)
    (hm : ∀ᵐ ξ ∂volume, ‖m ξ‖ = 1)
    {k q : ℝ → ℂ} (hk : Integrable k) (hq : Integrable q)
    (hSupport : ∀ t < 0, k t = 0)
    (hNull : (∫ t : ℝ, k t * (Real.exp (-t / 2) : ℂ)) = 0)
    (hphase : ∀ᵐ ξ ∂volume, 𝓕 q ξ = m ξ * 𝓕 k ξ)
    (a : ι → ℝ) (ρ : ι → ℝ → ℝ) (hρm : ∀ i, Measurable (ρ i))
    (hρ : ∀ i x, |ρ i x| ≤ 1) (hOne : ∀ z, ∀ᶠ i in l, ρ i (z + a i) = 1)
    (β : ι → ℝ → ℂ) (hβm : ∀ i, Measurable (β i)) (hβ : ∀ i x, ‖β i x‖ ≤ 1) :
    Tendsto (fun i ↦ ∫ x, (starRingEnd ℂ) (U.symm (normalizedHalflineExponentialL2 (a i)) x) *
      ((ρ i x : ℂ) * (q ⋆[cmul] fun y ↦ β i y * (e(a i) y : ℂ)) x)) l (𝓝 0) := by
  let qAbs (t : ℝ) : ℂ := ‖q t‖
  let g₀ := qAbs ⋆[cmul] fun y ↦ (e(0) y : ℂ)
  have hg₀ : MemLp g₀ 2 volume :=
    memLp_mul_convolution_two_of_integrable_of_bound hq.norm.ofReal
      (integrable_normalizedHalflineExponential 0) (norm_normalizedHalflineExponential_le_one 0)
  have hWeight : Integrable (fun z ↦ ‖g₀ z‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm hg₀.aestronglyMeasurable).mp hg₀
  have hSq := tendsto_integral_sq_sub_mask_of_eventually_one (l := l)
    (fun i z ↦ ρ i (z + a i))
    (.of_forall fun i ↦ ((hρm i).comp (measurable_id.add measurable_const)).aestronglyMeasurable)
    (.of_forall fun i ↦ ae_of_all _ fun z ↦ hρ i (z + a i)) (ae_of_all _ hOne)
    (fun z ↦ ‖g₀ z‖ ^ 2) hWeight
  have hSqrt := (Real.continuous_sqrt.tendsto (0 : ℝ)).comp hSq
  rw [Real.sqrt_zero] at hSqrt
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) (.of_forall fun i ↦ ?_) hSqrt
  let f (y : ℝ) := β i y * (e(a i) y : ℂ)
  have hf : Integrable f :=
    (integrable_normalizedHalflineExponential (a i)).bdd_mul
      (hβm i).aestronglyMeasurable (ae_of_all _ (hβ i))
  have hfBound (y : ℝ) : ‖f y‖ ≤ 1 := by
    rw [show f y = β i y * (e(a i) y : ℂ) from rfl, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hβ i y)).trans
      (norm_normalizedHalflineExponential_le_one (a i) y)
  obtain ⟨v, w, hUw, hv, hw⟩ :=
    exists_L2_convolution_phase_transfer U m hU hm hk hq hf hfBound hphase
  obtain ⟨M, hM⟩ := exists_realSpatialMask (ρ i) (hρm i) (hρ i)
  let u := U.symm (normalizedHalflineExponentialL2 (a i))
  have hwRep : (w : ℝ → ℂ) =ᵐ[volume] fun x ↦
      ∫ t : ℝ, k t * β i (x - t) * (e(a i) (x - t) : ℂ) := by
    filter_upwards [hw] with x hx
    rw [hx, MeasureTheory.convolution_def]
    apply integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    change k t * (β i (x - t) * (e(a i) (x - t) : ℂ)) = _
    rw [mul_assoc]
  have hPair : ⟪u, v⟫_ℂ = 0 := by
    rw [← U.inner_map_map, show U u = normalizedHalflineExponentialL2 (a i) by
      exact U.apply_symm_apply _, hUw,
      normalizedHalflineExponentialL2_positiveLag_sourceMoment
        (a i) k (β i) hk hSupport (hβm i) (hβ i) w hwRep,
      hNull, zero_mul]
  let g := q ⋆[cmul] f
  have hMasked : (∫ x, (starRingEnd ℂ) (u x) * ((ρ i x : ℂ) * g x)) =
      ⟪u, M v⟫_ℂ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hM v, hv] with x hx hvx
    change M v x = (ρ i x : ℂ) * v x at hx
    rw [RCLike.inner_apply', hx, hvx]
  change ‖∫ x, (starRingEnd ℂ) (u x) * ((ρ i x : ℂ) * g x)‖ ≤ _
  rw [hMasked, show ⟪u, M v⟫_ℂ = ⟪u, M v - v⟫_ℂ by rw [inner_sub_right, hPair, sub_zero]]
  have hu : ‖u‖ = 1 := (U.symm.norm_map _).trans (norm_normalizedHalflineExponentialL2 (a i))
  have hErr : ‖M v - v‖ ^ 2 = ∫ x, (ρ i x - 1) ^ 2 * ‖g x‖ ^ 2 := by
    rw [flatL2_norm_sq]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (M v) v, hM v, hv] with x hSub hRow hV
    change (M v - v) x = M v x - v x at hSub
    change M v x = (ρ i x : ℂ) * v x at hRow
    change v x = g x at hV
    rw [hSub, hRow, hV]
    calc
      ‖(ρ i x : ℂ) * g x - g x‖ ^ 2 = ‖((ρ i x - 1 : ℝ) : ℂ) * g x‖ ^ 2 := by
        rw [Complex.ofReal_sub, Complex.ofReal_one, sub_mul, one_mul]
      _ = _ := by rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hRight : Integrable (fun z ↦ (ρ i (z + a i) - 1) ^ 2 * ‖g₀ z‖ ^ 2) := by
    have hMeas : Measurable (fun z ↦ ρ i (z + a i) - 1) :=
      ((hρm i).comp (measurable_id.add measurable_const)).sub measurable_const
    refine hWeight.bdd_mul (c := 4) (hMeas.pow_const 2).aestronglyMeasurable ?_
    filter_upwards with z
    rw [norm_pow]
    apply (pow_le_pow_left₀ (norm_nonneg _) (show ‖ρ i (z + a i) - 1‖ ≤ 2 from ?_) 2).trans
      (by norm_num : (2 : ℝ) ^ 2 ≤ 4)
    exact (norm_sub_le _ _).trans (by
      simp only [Real.norm_eq_abs, abs_one]
      linarith [hρ i (z + a i)])
  have hErrLe : ‖M v - v‖ ^ 2 ≤
      ∫ z, (ρ i (z + a i) - 1) ^ 2 * ‖g₀ z‖ ^ 2 := by
    rw [hErr, ← integral_add_right_eq_self (μ := volume)
      (fun x : ℝ ↦ (ρ i x - 1) ^ 2 * ‖g x‖ ^ 2) (a i)]
    apply integral_mono_of_nonneg (ae_of_all _ fun _ ↦ by positivity) hRight
    filter_upwards with z
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) (sq_nonneg _)
    change ‖(q ⋆[cmul] fun y ↦ β i y * (e(a i) y : ℂ)) (z + a i)‖ ≤ ‖g₀ z‖
    exact (norm_maskedReflectedConvolution_le hq (a i) (β i) (hβ i) (z + a i)).trans_eq
      (congrArg norm (reflectedExponentialConvolution_center qAbs (a i) z))
  exact (norm_inner_le_norm _ _).trans (by
    rw [hu, one_mul]
    exact Real.le_sqrt_of_sq_le hErrLe)

end RiemannMasullo
