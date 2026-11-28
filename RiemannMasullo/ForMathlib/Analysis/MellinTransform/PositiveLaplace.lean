module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Meromorphic.LogDeriv
import Mathlib.Analysis.Meromorphic.NormalForm
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import RiemannMasullo.ForMathlib.Analysis.MellinTransform.Holomorphic

/-! # Continuation of positive Laplace integrals -/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace RiemannMasullo

/-- A nonnegative measure with one positive exponential moment has exponential moments
throughout the positive real radius of any disk of holomorphic continuation of its transform
about zero. The initial agreement with the transform is only needed in a neighborhood of zero. -/
theorem integrable_exp_of_laplace_continuation {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (T : α → ℝ) (hT : Measurable T) (hT₀ : ∀ a, 0 ≤ T a)
    {s r x : ℝ} (hs : 0 < s) (hM : Integrable (fun a ↦ Real.exp (s * T a)) μ)
    {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G (Metric.ball 0 r))
    (heq : G =ᶠ[𝓝 (0 : ℂ)] fun z ↦ ∫ a, Complex.exp (z * (T a : ℂ)) ∂μ)
    (hx : 0 ≤ x) (hxr : x < r) : Integrable (fun a ↦ Real.exp (x * T a)) μ := by
  let b (n : ℕ) (a : α) := T a ^ n / (n.factorial : ℝ)
  let m (n : ℕ) := ∫ a, b n a ∂μ
  let p := FormalMultilinearSeries.ofScalars ℂ (fun n ↦ (m n : ℂ))
  have hb (n a) : 0 ≤ b n a := by dsimp [b]; positivity [hT₀ a]
  have hbm (n) : Measurable (b n) := (hT.pow_const n).div_const _
  have hm (n) : 0 ≤ m n := integral_nonneg (hb n)
  have hexp (u : ℝ) (a : α) : HasSum (fun n ↦ b n a * u ^ n) (Real.exp (u * T a)) := by
    rw [Real.exp_eq_exp_ℝ]
    convert NormedSpace.expSeries_div_hasSum_exp (u * T a) using 1
    funext n
    simp only [b, mul_pow]
    ring
  have hint (n) : Integrable (b n) μ := by
    refine (hM.mul_const ((s ^ n)⁻¹)).mono' (hbm n).aestronglyMeasurable (ae_of_all _ fun a ↦ ?_)
    rw [Real.norm_of_nonneg (hb n a), ← div_eq_mul_inv, le_div_iff₀ (pow_pos hs n)]
    exact (hexp s a).tsum_eq ▸ (hexp s a).summable.le_tsum n (fun k _ ↦ by positivity [hb k a])
  have hmass (u : ℝ) (hu : 0 ≤ u) :
      (∫⁻ a, ENNReal.ofReal (Real.exp (u * T a)) ∂μ) = ∑' n, ENNReal.ofReal (m n * u ^ n) := by
    calc
      _ = ∫⁻ a, ∑' n, ENNReal.ofReal (b n a * u ^ n) ∂μ := by
        apply lintegral_congr fun a ↦ ?_
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity [hb n a]) (hexp u a).summable,
          (hexp u a).tsum_eq]
      _ = ∑' n, ∫⁻ a, ENNReal.ofReal (b n a * u ^ n) ∂μ :=
        lintegral_tsum (fun n ↦ ((hbm n).mul measurable_const).ennreal_ofReal.aemeasurable)
      _ = _ := tsum_congr fun n ↦ by
        rw [← ofReal_integral_eq_lintegral_ofReal ((hint n).mul_const (u ^ n))
          (ae_of_all _ fun a ↦ by positivity [hb n a]), integral_mul_const]
  have hs₁ : Summable (fun n ↦ m n * s ^ n) := by
    have hf : (∑' n, ENNReal.ofReal (m n * s ^ n)) ≠ ∞ := by
      rw [← hmass s hs.le]
      exact (lintegral_ofReal_ne_top_iff_integrable hM.1 (ae_of_all _ fun _ ↦ Real.exp_nonneg _)).mpr hM
    have h := NNReal.summable_coe.mpr (ENNReal.summable_toNNReal_of_tsum_ne_top hf)
    change Summable (fun n ↦ (ENNReal.ofReal (m n * s ^ n)).toReal) at h
    simpa only [fun n ↦ ENNReal.toReal_ofReal (mul_nonneg (hm n) (pow_nonneg hs.le n))] using h
  let S : ℝ≥0 := ⟨s, hs.le⟩
  have hS_coe : (S : ℝ) = s := rfl
  have hS : 0 < S := hs
  have hp : HasFPowerSeriesOnBall (fun z : ℂ ↦ ∫ a, Complex.exp (z * (T a : ℂ)) ∂μ) p 0 S := by
    refine ⟨p.le_radius_of_summable (r := S) ?_, by exact_mod_cast hS, ?_⟩
    · simpa only [p, hS_coe, FormalMultilinearSeries.ofScalars_norm, Complex.norm_real,
        Real.norm_of_nonneg (hm _)] using hs₁
    intro z hz
    rw [Metric.eball_coe, Metric.mem_ball, dist_zero_right] at hz
    have hs' : ‖z‖ ≤ s := hz.le
    have hB := hasSum_integral_of_summable_integral_norm (μ := μ)
      (F := fun n a ↦ (b n a : ℂ) * z ^ n) (fun n ↦ (hint n).ofReal.mul_const _) ?_
    · simp only [integral_mul_const, integral_complex_ofReal] at hB
      change HasSum (fun n ↦ (m n : ℂ) * z ^ n) _ at hB
      have hC (a : α) : (∑' n, (b n a : ℂ) * z ^ n) = Complex.exp (z * (T a : ℂ)) := by
        rw [Complex.exp_eq_exp_ℂ, ← (NormedSpace.expSeries_div_hasSum_exp (z * (T a : ℂ))).tsum_eq]
        refine tsum_congr fun n ↦ ?_
        simp only [b, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast, mul_pow]
        ring
      simp_rw [hC] at hB
      simpa only [p, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, zero_add] using hB
    · apply hs₁.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      intro n
      simp_rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hb n _), norm_pow, integral_mul_const]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hs' n) (hm n)
  obtain ⟨r', hxr', hr'r⟩ := exists_between hxr
  let R : ℝ≥0 := ⟨r', hx.trans hxr'.le⟩
  have hR : 0 < R := hx.trans_lt hxr'
  have hGR := (hG.mono (Metric.closedBall_subset_ball hr'r)).hasFPowerSeriesOnBall hR
  have hGp := hGR.hasFPowerSeriesAt.eq_formalMultilinearSeries_of_eventually hp.hasFPowerSeriesAt heq
  rw [hGp] at hGR
  have hxR : (x : ℂ) ∈ Metric.eball 0 (R : ℝ≥0∞) := by
    rw [Metric.eball_coe, Metric.mem_ball, dist_zero_right, Complex.norm_real,
      Real.norm_of_nonneg hx]
    exact hxr'
  have hsum := Complex.hasSum_re (hGR.hasSum hxR)
  have hxs : Summable (fun n ↦ m n * x ^ n) := by
    simpa only [p, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul,
      ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re] using hsum.summable
  apply (lintegral_ofReal_ne_top_iff_integrable (hT.const_mul x).exp.aestronglyMeasurable
    (ae_of_all _ fun _ ↦ Real.exp_nonneg _)).mp
  rw [hmass x hx, ← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity [hm n]) hxs]
  exact ENNReal.ofReal_ne_top

/-- A positive Laplace integral that converges at a point to the left of `c` also
converges at every real point to the left of `c` inside a disk on which it continues
holomorphically. Agreement with the continuation is required only near `c`. -/
theorem integrable_exp_neg_of_laplace_continuation {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (T : α → ℝ) (hT : Measurable T) (hT₀ : ∀ a, 0 ≤ T a)
    {c₀ c r x : ℝ} (hc : c₀ < c) (hM : Integrable (fun a ↦ Real.exp (-c₀ * T a)) μ)
    {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G (Metric.ball (c : ℂ) r))
    (heq : G =ᶠ[𝓝 (c : ℂ)] fun z ↦ ∫ a, Complex.exp (-z * (T a : ℂ)) ∂μ)
    (hx : x ≤ c) (hxr : c - x < r) : Integrable (fun a ↦ Real.exp (-x * T a)) μ := by
  let w (a : α) : ℝ≥0 := ⟨Real.exp (-c * T a), Real.exp_nonneg _⟩
  have hw : Measurable w := (hT.const_mul (-c)).exp.subtype_mk
  let ν := μ.withDensity (fun a ↦ (w a : ℝ≥0∞))
  have hTilt (u : ℝ) : Integrable (fun a ↦ Real.exp (u * T a)) ν ↔
      Integrable (fun a ↦ Real.exp ((u - c) * T a)) μ := by
    rw [integrable_withDensity_iff_integrable_coe_smul hw]
    have he (a : α) : (w a : ℝ) • Real.exp (u * T a) = Real.exp ((u - c) * T a) := by
      change Real.exp (-c * T a) * Real.exp (u * T a) = _
      rw [← Real.exp_add]
      congr 1
      ring
    simp only [he]
  have hν : Integrable (fun a ↦ Real.exp ((c - c₀) * T a)) ν := by
    apply (hTilt _).mpr
    convert hM using 1
    funext a
    congr 1
    ring
  let R (z : ℂ) := (c : ℂ) - z
  have hR : Differentiable ℂ R := by dsimp [R]; fun_prop
  have hG' : DifferentiableOn ℂ (G ∘ R) (Metric.ball (0 : ℂ) r) := by
    apply hG.comp hR.differentiableOn
    intro z hz
    simp only [Metric.mem_ball, dist_eq_norm, R, sub_zero] at hz ⊢
    rwa [show (c : ℂ) - z - c = -z by ring, norm_neg]
  have hR' : Tendsto R (𝓝 (0 : ℂ)) (𝓝 (c : ℂ)) := by
    simpa [R] using (hR.continuous.continuousAt (x := (0 : ℂ))).tendsto
  have hEq' : G ∘ R =ᶠ[𝓝 (0 : ℂ)] fun z ↦ ∫ a, Complex.exp (z * (T a : ℂ)) ∂ν := by
    filter_upwards [heq.comp_tendsto hR'] with z hz
    change G (R z) = ∫ a, Complex.exp (-R z * (T a : ℂ)) ∂μ at hz
    change G (R z) = _
    rw [hz, integral_withDensity_eq_integral_smul hw]
    refine integral_congr_ae (ae_of_all _ fun a ↦ ?_)
    change Complex.exp (-R z * (T a : ℂ)) = (w a : ℝ) • Complex.exp (z * (T a : ℂ))
    rw [Complex.real_smul]
    change Complex.exp (-R z * (T a : ℂ)) = (Real.exp (-c * T a) : ℂ) * _
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    push_cast
    congr 1
    dsimp [R]
    ring
  have hi := integrable_exp_of_laplace_continuation ν T hT hT₀ (sub_pos.mpr hc) hν hG' hEq'
    (sub_nonneg.mpr hx) hxr
  convert (hTilt _).mp hi using 1
  funext a
  congr 1
  ring

private theorem analyticOnNhd_laplaceIntegral {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (T : α → ℝ) (hT : Measurable T) (a : ℝ)
    (hD : ∀ u : ℝ, a < u → Integrable (fun y ↦ Real.exp (-u * T y)) μ) :
    AnalyticOnNhd ℂ (fun z : ℂ ↦ ∫ y, Complex.exp (-z * (T y : ℂ)) ∂μ) {z | a < z.re} := by
  let N (y : α) := Real.exp (-T y)
  have hN (y : α) : 0 < N y := Real.exp_pos _
  have hpow (z : ℂ) (y : α) : (N y : ℂ) ^ z = Complex.exp (-z * (T y : ℂ)) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (hN y).ne'),
      ← Complex.ofReal_log (hN y).le, show Real.log (N y) = -T y by simp [N], Complex.ofReal_neg]
    congr 1
    ring
  have hint (z : ℂ) (hz : z.re ∈ Ioi a) : Integrable (fun y ↦ (1 : ℂ) * (N y : ℂ) ^ z) μ := by
    simp only [one_mul, hpow]
    have hm : Measurable (fun y ↦ Complex.exp (-z * (T y : ℂ))) :=
      Complex.continuous_exp.measurable.comp (hT.complex_ofReal.const_mul (-z))
    refine (hD _ hz).mono' hm.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    simp only [Complex.norm_exp, Complex.mul_re, Complex.neg_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero, le_refl]
  have h := analyticOnNhd_integral_mul_cpow_of_integrable μ (fun _ ↦ (1 : ℂ)) N
    hT.neg.exp hN isOpen_Ioi hint
  change AnalyticOnNhd ℂ _ (Complex.re ⁻¹' Ioi a)
  simpa only [one_mul, hpow] using h

/-- A positive Laplace integral converges at the left endpoint of a real interval
if its transform admits holomorphic continuation on a convex open neighborhood of
the interval, agreeing with the integral near its right endpoint. -/
theorem integrable_exp_neg_of_laplace_continuation_on_segment {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (T : α → ℝ) (hT : Measurable T) (hT₀ : ∀ a, 0 ≤ T a)
    {a b c₀ : ℝ} (hab : a < b) (hc₀ : c₀ < b)
    (hM : Integrable (fun y ↦ Real.exp (-c₀ * T y)) μ)
    {U : Set ℂ} (hU : IsOpen U) (hUc : Convex ℝ U)
    (hSeg : ∀ y ∈ Icc a b, (y : ℂ) ∈ U)
    {G : ℂ → ℂ} (hG : AnalyticOnNhd ℂ G U)
    (heq : G =ᶠ[𝓝 (b : ℂ)] fun z ↦ ∫ y, Complex.exp (-z * (T y : ℂ)) ∂μ) :
    Integrable (fun y ↦ Real.exp (-a * T y)) μ := by
  let D (u : ℝ) := Integrable (fun y ↦ Real.exp (-u * T y)) μ
  have hmono : Monotone D := by
    intro u v huv hu
    refine hu.mono' (hT.const_mul (-v)).exp.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_right (neg_le_neg huv) (hT₀ y)
  let S := {u : ℝ | a ≤ u ∧ D u}
  have hS : S.Nonempty := ⟨b, hab.le, hmono hc₀.le hM⟩
  have hSb : BddBelow S := ⟨a, fun _ hu ↦ hu.1⟩
  let σ := sInf S
  have haσ : a ≤ σ := le_csInf hS (fun _ hu ↦ hu.1)
  have hσb : σ < b := (csInf_le hSb (show max a c₀ ∈ S from
    ⟨le_max_left _ _, hmono (le_max_right _ _) hM⟩)).trans_lt (max_lt hab hc₀)
  have hD (u : ℝ) (hu : σ < u) : D u := by
    obtain ⟨v, hv, hvu⟩ := exists_lt_of_csInf_lt hS hu
    exact hmono hvu.le hv.2
  let H := {z : ℂ | σ < z.re}
  let L (z : ℂ) := ∫ y, Complex.exp (-z * (T y : ℂ)) ∂μ
  have hL : AnalyticOnNhd ℂ L H := analyticOnNhd_laplaceIntegral μ T hT σ hD
  let V := U ∩ H
  have hV : IsOpen V := hU.inter (isOpen_lt continuous_const Complex.continuous_re)
  have hbV : (b : ℂ) ∈ V := ⟨hSeg b ⟨hab.le, le_rfl⟩, by simpa [H] using hσb⟩
  have hEq : EqOn G L V :=
    (hG.mono inter_subset_left).eqOn_of_preconnected_of_eventuallyEq (hL.mono inter_subset_right)
      (hUc.inter (convex_halfSpace_re_gt σ)).isPreconnected hbV heq
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds (hSeg σ ⟨haσ, hσb.le⟩))
  let c := σ + r / 8
  have hdist : dist (c : ℂ) (σ : ℂ) = r / 8 := by
    rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      show c - σ = r / 8 by dsimp [c]; ring, abs_of_pos (by positivity)]
  have hσc : σ < c := by dsimp [c]; linarith
  have hcV : (c : ℂ) ∈ V :=
    ⟨hball (Metric.mem_ball.mpr (by rw [hdist]; linarith)), by simpa [H] using hσc⟩
  have hcball : Metric.ball (c : ℂ) (r / 2) ⊆ U := by
    intro z hz
    apply hball (Metric.mem_ball.mpr ?_)
    linarith [dist_triangle z (c : ℂ) (σ : ℂ), Metric.mem_ball.mp hz]
  let x := max a (σ - r / 4)
  have hx : x ≤ σ := max_le haσ (sub_le_self _ (by positivity))
  have hNear : G =ᶠ[𝓝 (c : ℂ)] L := by
    filter_upwards [hV.eventually_mem hcV] with z hz
    exact hEq hz
  have hxD : D x := integrable_exp_neg_of_laplace_continuation μ T hT hT₀
    (c₀ := (σ + c) / 2) (by linarith) (hD _ (by linarith))
    (hG.differentiableOn.mono hcball) hNear
    (hx.trans hσc.le) (by dsimp [c]; linarith [le_max_right a (σ - r / 4)])
  have hσx : σ ≤ x := csInf_le hSb ⟨le_max_left _ _, hxD⟩
  have hσa : σ = a := le_antisymm (by
    by_contra! h
    exact (not_lt_of_ge hσx) (max_lt h (sub_lt_self _ (by positivity)))) haσ
  have hxa : x = a := by dsimp [x]; rw [hσa, max_eq_left (sub_le_self _ (by positivity))]
  exact hxa ▸ hxD

/-- A meromorphic continuation of a positive Laplace integral has no poles in a
right half-plane if every real pole there has negative real values immediately
to its right. -/
theorem meromorphicOrderAt_nonneg_of_positive_laplace_continuation_or_real_negative
    {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (T : α → ℝ) (hT : Measurable T) (hT₀ : ∀ y, 0 ≤ T y)
    {a b : ℝ} (hab : a < b) (hM : Integrable (fun y ↦ Real.exp (-b * T y)) μ)
    {G : ℂ → ℂ} (hG : MeromorphicOn G {z | a < z.re})
    (hReal : ∀ x : ℝ, a < x → 0 ≤ meromorphicOrderAt G (x : ℂ) ∨
      ∀ᶠ u : ℝ in 𝓝[>] x, (G (u : ℂ)).re < 0)
    (heq : EqOn G (fun z ↦ ∫ y, Complex.exp (-z * (T y : ℂ)) ∂μ) {z | b < z.re})
    {z : ℂ} (hz : a < z.re) : 0 ≤ meromorphicOrderAt G z := by
  let D (u : ℝ) := Integrable (fun y ↦ Real.exp (-u * T y)) μ
  have hmono : Monotone D := by
    intro u v huv hu
    refine hu.mono' (hT.const_mul (-v)).exp.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_right (neg_le_neg huv) (hT₀ y)
  let S := {u : ℝ | a ≤ u ∧ D u}
  have hS : S.Nonempty := ⟨b, hab.le, hM⟩
  have hSb : BddBelow S := ⟨a, fun _ hu ↦ hu.1⟩
  let σ := sInf S
  have haσ : a ≤ σ := le_csInf hS (fun _ hu ↦ hu.1)
  have hσb : σ ≤ b := csInf_le hSb ⟨hab.le, hM⟩
  have hD (u : ℝ) (hu : σ < u) : D u := by
    obtain ⟨v, hv, hvu⟩ := exists_lt_of_csInf_lt hS hu
    exact hmono hvu.le hv.2
  let U := {w : ℂ | σ < w.re}
  let L (w : ℂ) := ∫ y, Complex.exp (-w * (T y : ℂ)) ∂μ
  have hL : AnalyticOnNhd ℂ L U := analyticOnNhd_laplaceIntegral μ T hT σ hD
  have hG' : MeromorphicOn G U := fun w hw ↦ hG w (haσ.trans_lt hw)
  have hEq (w : ℂ) (hw : w ∈ U) : G =ᶠ[𝓝[≠] w] L := by
    let c := b + 1
    have hbc : b < c := lt_add_one _
    have hc : (c : ℂ) ∈ U := by simpa [U] using hσb.trans_lt hbc
    have hOpen : IsOpen {q : ℂ | b < q.re} := isOpen_lt continuous_const Complex.continuous_re
    have hInit : G =ᶠ[𝓝 (c : ℂ)] L := by
      filter_upwards [hOpen.eventually_mem (show (c : ℂ) ∈ {q : ℂ | b < q.re} by simpa)] with q hq
      exact heq hq
    have h₁ : meromorphicOrderAt (G - L) (c : ℂ) = ⊤ := by
      apply meromorphicOrderAt_eq_top_iff.mpr
      exact (hInit.filter_mono nhdsWithin_le_nhds).mono fun _ h ↦ sub_eq_zero.mpr h
    have h₂ := (hG'.sub hL.meromorphicOn).meromorphicOrderAt_eq_top_of_isPreconnected
      (convex_halfSpace_re_gt σ).isPreconnected hc hw h₁
    exact (meromorphicOrderAt_eq_top_iff.mp h₂).mono fun _ h ↦ sub_eq_zero.mp h
  have hσa : σ = a := by
    apply le_antisymm _ haσ
    by_contra! hlt
    rcases hReal σ hlt with hReg | hNeg
    · obtain ⟨J, hJ, hGJ⟩ := (hG (σ : ℂ) (by simpa using hlt)).meromorphicOrderAt_nonneg_iff.mp hReg
      have hNearσ : ∀ᶠ w in 𝓝 (σ : ℂ), AnalyticAt ℂ J w ∧ (w ≠ (σ : ℂ) → G w = J w) := by
        filter_upwards [hJ.eventually_analyticAt, eventually_nhdsWithin_iff.mp hGJ] with w hw₁ hw₂
        exact ⟨hw₁, fun hw ↦ hw₂ (by simpa using hw)⟩
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hNearσ
      let c := σ + r / 8
      have hdist : dist (c : ℂ) (σ : ℂ) = r / 8 := by
        rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
          show c - σ = r / 8 by dsimp [c]; ring, abs_of_pos (by positivity)]
      have hσc : σ < c := by dsimp [c]; linarith
      have hcU : (c : ℂ) ∈ U := by simpa [U] using hσc
      have hcball : ∀ w ∈ Metric.ball (c : ℂ) (r / 2), AnalyticAt ℂ J w := by
        intro w hw
        refine (hball (Metric.mem_ball.mpr ?_)).1
        linarith [dist_triangle w (c : ℂ) (σ : ℂ), Metric.mem_ball.mp hw]
      have hcReg := hcball (c : ℂ) (Metric.mem_ball_self (by positivity))
      have hGJc : G =ᶠ[𝓝 (c : ℂ)] J := by
        have hcB : (c : ℂ) ∈ Metric.ball (σ : ℂ) r := by
          rw [Metric.mem_ball, hdist]
          linarith
        have hcNe : (c : ℂ) ∈ ({(σ : ℂ)}ᶜ : Set ℂ) := by simpa using hσc.ne'
        filter_upwards [Metric.isOpen_ball.eventually_mem hcB,
          isOpen_compl_singleton.eventually_mem hcNe] with w hw₁ hw₂
        exact (hball hw₁).2 (by simpa using hw₂)
      have hNear : J =ᶠ[𝓝 (c : ℂ)] L :=
        (hcReg.frequently_eq_iff_eventually_eq (hL _ hcU)).mp
          (((hGJc.filter_mono nhdsWithin_le_nhds).symm.trans (hEq _ hcU)).frequently)
      let x := max a (σ - r / 4)
      have hx : x < σ := max_lt hlt (sub_lt_self _ (by positivity))
      have hxD : D x := integrable_exp_neg_of_laplace_continuation μ T hT hT₀
        (c₀ := (σ + c) / 2) (by linarith) (hD _ (by linarith))
        (fun w hw ↦ (hcball w hw).differentiableAt.differentiableWithinAt) hNear
        (hx.le.trans hσc.le) (by dsimp [c]; linarith [le_max_right a (σ - r / 4)])
      exact (not_lt_of_ge (csInf_le hSb ⟨le_max_left _ _, hxD⟩)) hx
    · obtain ⟨c₁, hc₁, hNeg'⟩ := (nhdsGT_basis σ).eventually_iff.mp hNeg
      obtain ⟨c, hσc, hcc₁⟩ := exists_between hc₁
      have hcU : (c : ℂ) ∈ U := by simpa [U] using hσc
      have hmap : Tendsto Complex.ofReal (𝓝[>] c) (𝓝[≠] (c : ℂ)) := by
        refine tendsto_nhdsWithin_iff.mpr
          ⟨Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
        filter_upwards [self_mem_nhdsWithin (a := c) (s := Ioi c)] with y hy
        simpa using (show c < y from hy).ne'
      have hBad : ∀ᶠ y in 𝓝[>] c, False := by
        filter_upwards [(hEq _ hcU).comp_tendsto hmap, Ioo_mem_nhdsGT hcc₁] with y he hy
        have hneg := hNeg' (show y ∈ Ioo σ c₁ from ⟨hσc.trans hy.1, hy.2⟩)
        have hpos : 0 ≤ (L (y : ℂ)).re := by
          dsimp only [L]
          simp_rw [← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_exp]
          rw [integral_complex_ofReal, Complex.ofReal_re]
          exact integral_nonneg fun _ ↦ Real.exp_nonneg _
        change G (y : ℂ) = L (y : ℂ) at he
        rw [he] at hneg
        exact (not_lt_of_ge hpos) hneg
      obtain ⟨_, hfalse⟩ := hBad.exists
      exact hfalse
  have hzU : z ∈ U := by simpa [U, hσa] using hz
  exact (meromorphicOrderAt_congr (hEq _ hzU)).symm ▸ (hL _ hzU).meromorphicOrderAt_nonneg

/-- A meromorphic continuation of a positive Laplace integral to a right half-plane
has no poles there if it is holomorphic along the real part of that half-plane. -/
theorem meromorphicOrderAt_nonneg_of_positive_laplace_continuation {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (T : α → ℝ) (hT : Measurable T) (hT₀ : ∀ a, 0 ≤ T a)
    {a b : ℝ} (hab : a < b) (hM : Integrable (fun y ↦ Real.exp (-b * T y)) μ)
    {G : ℂ → ℂ} (hG : MeromorphicOn G {z | a < z.re})
    (hReal : ∀ x : ℝ, a < x → AnalyticAt ℂ G (x : ℂ))
    (heq : EqOn G (fun z ↦ ∫ y, Complex.exp (-z * (T y : ℂ)) ∂μ) {z | b < z.re})
    {z : ℂ} (hz : a < z.re) : 0 ≤ meromorphicOrderAt G z := by
  exact meromorphicOrderAt_nonneg_of_positive_laplace_continuation_or_real_negative
    μ T hT hT₀ hab hM hG (fun x hx ↦ Or.inl (hReal x hx).meromorphicOrderAt_nonneg) heq hz

/-- The normalized logarithmic derivative tends to the meromorphic order. -/
theorem tendsto_sub_mul_logDeriv_of_meromorphicOrderAt_eq_int
    {Z : ℂ → ℂ} {z : ℂ} {n : ℤ} (hZ : MeromorphicAt Z z)
    (hn : meromorphicOrderAt Z z = (n : WithTop ℤ)) :
    Tendsto (fun w ↦ (w - z) * logDeriv Z w) (𝓝[≠] z) (𝓝 (n : ℂ)) := by
  obtain ⟨J, hJa, hJ₀, hZJ⟩ := (meromorphicOrderAt_eq_int_iff hZ).mp hn
  let P (w : ℂ) := (w - z) ^ n
  have hZJ' : Z =ᶠ[𝓝[≠] z] P * J := by
    exact hZJ.mono fun w hw ↦ by simpa only [P, Pi.mul_apply, smul_eq_mul] using hw
  have hJnonzero : ∀ᶠ w in 𝓝[≠] z, J w ≠ 0 :=
    (hJa.continuousAt.eventually_ne hJ₀).filter_mono nhdsWithin_le_nhds
  have hJdiff : ∀ᶠ w in 𝓝[≠] z, AnalyticAt ℂ J w :=
    hJa.eventually_analyticAt.filter_mono nhdsWithin_le_nhds
  have hReg : AnalyticAt ℂ (fun w ↦ (n : ℂ) + (w - z) * logDeriv J w) z :=
    analyticAt_const.add ((by fun_prop : AnalyticAt ℂ (fun w : ℂ ↦ w - z) z).mul
      (hJa.deriv.div hJa hJ₀))
  have hlim : Tendsto (fun w ↦ (n : ℂ) + (w - z) * logDeriv J w) (𝓝[≠] z) (𝓝 (n : ℂ)) := by
    simpa only [sub_self, zero_mul, add_zero] using
      hReg.continuousAt.continuousWithinAt.tendsto
  apply hlim.congr'
  filter_upwards [logDeriv_congr_nhdsNE hZJ', hJnonzero, hJdiff,
    self_mem_nhdsWithin (a := z) (s := ({z}ᶜ : Set ℂ))] with w hl hj hd hw
  have hwz : w - z ≠ 0 := sub_ne_zero.mpr (by simpa using hw)
  have hdp : DifferentiableAt ℂ P w := by
    dsimp only [P]
    exact (differentiableAt_id.sub_const z).zpow (Or.inl hwz)
  have hlogp : logDeriv P w = (n : ℂ) / (w - z) := by
    dsimp only [P]
    have hsub : HasDerivAt (fun w : ℂ ↦ w - z) 1 w := (hasDerivAt_id w).sub_const z
    rw [logDeriv_fun_zpow hsub.differentiableAt, logDeriv_apply, hsub.deriv,
      one_div, div_eq_mul_inv]
  have hpne : P w ≠ 0 := zpow_ne_zero n hwz
  rw [hl, logDeriv_mul w hpne hj hdp hd.differentiableAt, hlogp]
  field_simp

/-- A positive Laplace transform excludes zeros detected by the coefficient of a
negative logarithmic derivative. At a real zero of the coefficient the product
has a removable singularity, so only nonzero coefficients need strict positivity. -/
theorem ne_zero_of_positive_laplace_logDeriv_of_positive_or_zero
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (T : X → ℝ)
    (hT : Measurable T) (hT₀ : ∀ x, 0 ≤ T x) {a b : ℝ}
    (hab : a < b) (hM : Integrable (fun y ↦ Real.exp (-b * T y)) μ)
    {Z A E : ℂ → ℂ} (hZ : AnalyticOnNhd ℂ Z {w | a < w.re})
    (hZ₀ : ∃ w : ℂ, a < w.re ∧ Z w ≠ 0)
    (hA : AnalyticOnNhd ℂ A {w | a < w.re})
    (hApos : ∀ x : ℝ, a < x → A (x : ℂ) = 0 ∨ 0 < (A (x : ℂ)).re)
    (hE : AnalyticOnNhd ℂ E {w | a < w.re})
    (heq : EqOn (fun w ↦ -A w * logDeriv Z w + E w)
      (fun w ↦ ∫ y, Complex.exp (-w * (T y : ℂ)) ∂μ) {w | b < w.re})
    {z : ℂ} (hz : a < z.re) (hzA : A z ≠ 0) : Z z ≠ 0 := by
  let U := {w : ℂ | a < w.re}
  let G (w : ℂ) := -A w * logDeriv Z w + E w
  have hZm : MeromorphicOn Z U := hZ.meromorphicOn
  have hG : MeromorphicOn G U := fun w hw ↦
    (((hA w hw).neg.meromorphicAt.mul (hZm w hw).logDeriv).add (hE w hw).meromorphicAt)
  obtain ⟨q, hq, hqZ⟩ := hZ₀
  have hqord : meromorphicOrderAt Z q = 0 :=
    (hZ q hq).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr hqZ
  have hZnt (w : ℂ) (hw : w ∈ U) : meromorphicOrderAt Z w ≠ ⊤ :=
    hZm.meromorphicOrderAt_ne_top_of_isPreconnected
      (convex_halfSpace_re_gt a).isPreconnected hq hw (by simp [hqord])
  have hZpos (w : ℂ) (hw : w ∈ U) (hzero : Z w = 0) :
      0 < meromorphicOrderAt Z w := by
    apply (tendsto_zero_iff_meromorphicOrderAt_pos (hZm w hw)).mp
    rw [← hzero]
    exact (hZ w hw).continuousAt.continuousWithinAt
  have hReal (x : ℝ) (hx : a < x) : 0 ≤ meromorphicOrderAt G (x : ℂ) ∨
      ∀ᶠ u : ℝ in 𝓝[>] x, (G (u : ℂ)).re < 0 := by
    let qₓ : ℂ := (x : ℂ)
    have hxU : qₓ ∈ U := by simpa [qₓ, U] using hx
    by_cases hzx : Z qₓ = 0
    · rcases hApos x hx with hvanish | hpositive
      · left
        have hAo : 0 < meromorphicOrderAt (-A) qₓ := by
          apply (tendsto_zero_iff_meromorphicOrderAt_pos (hA qₓ hxU).neg.meromorphicAt).mp
          have hAt : ContinuousWithinAt (-A) {qₓ}ᶜ qₓ :=
            (hA qₓ hxU).neg.continuousAt.continuousWithinAt
          simpa only [Pi.neg_apply, show A qₓ = 0 from hvanish, neg_zero] using hAt.tendsto
        have hLog := meromorphicOrderAt_logDeriv_eq_neg_one
          (hZpos qₓ hxU hzx).ne' (hZnt qₓ hxU)
        have hProd : 0 ≤ meromorphicOrderAt ((-A) * logDeriv Z) qₓ := by
          rw [meromorphicOrderAt_mul (hA qₓ hxU).neg.meromorphicAt (hZm qₓ hxU).logDeriv, hLog]
          by_cases htop : meromorphicOrderAt (-A) qₓ = ⊤
          · simp [htop]
          · obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp htop
            have hn' : (0 : ℤ) < n := by simpa only [← hn, WithTop.coe_pos] using hAo
            rw [← hn]
            exact WithTop.coe_nonneg.mpr (show 0 ≤ n + (-1) by omega)
        change 0 ≤ meromorphicOrderAt (((-A) * logDeriv Z) + E) qₓ
        exact (le_min hProd (hE qₓ hxU).meromorphicOrderAt_nonneg).trans
          (meromorphicOrderAt_add
            ((hA qₓ hxU).neg.meromorphicAt.mul (hZm qₓ hxU).logDeriv)
            (hE qₓ hxU).meromorphicAt)
      · right
        obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp (hZnt qₓ hxU)
        have hnpos : 0 < n := by simpa only [← hn, WithTop.coe_pos] using hZpos qₓ hxU hzx
        have hRes := tendsto_sub_mul_logDeriv_of_meromorphicOrderAt_eq_int (hZm qₓ hxU) hn.symm
        have hAt : Tendsto (fun w : ℂ ↦ -A w) (𝓝[≠] qₓ) (𝓝 (-A qₓ)) :=
          (hA qₓ hxU).neg.continuousAt.continuousWithinAt.tendsto
        have hEt : Tendsto (fun w : ℂ ↦ (w - qₓ) * E w) (𝓝[≠] qₓ) (𝓝 0) := by
          have hcont : AnalyticAt ℂ (fun w : ℂ ↦ (w - qₓ) * E w) qₓ :=
            (by fun_prop : AnalyticAt ℂ (fun w : ℂ ↦ w - qₓ) qₓ).mul (hE qₓ hxU)
          simpa only [sub_self, zero_mul] using hcont.continuousAt.continuousWithinAt.tendsto
        have hlim : Tendsto (fun w : ℂ ↦ (w - qₓ) * G w) (𝓝[≠] qₓ)
            (𝓝 (-A qₓ * (n : ℂ))) := by
          have h := (hAt.mul hRes).add hEt
          refine (by simpa only [add_zero] using h :
            Tendsto (fun w : ℂ ↦ -A w * ((w - qₓ) * logDeriv Z w) + (w - qₓ) * E w)
              (𝓝[≠] qₓ) (𝓝 (-A qₓ * (n : ℂ)))).congr' (Eventually.of_forall fun w ↦ ?_)
          dsimp only [G]
          ring
        have hmap : Tendsto Complex.ofReal (𝓝[>] x) (𝓝[≠] qₓ) := by
          refine tendsto_nhdsWithin_iff.mpr
            ⟨Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
          filter_upwards [self_mem_nhdsWithin (a := x) (s := Ioi x)] with y hy
          simpa [qₓ] using (show x < y from hy).ne'
        have hneg : (-A qₓ * (n : ℂ)).re < 0 := by
          have hnreal : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnpos
          simpa only [neg_mul, Complex.neg_re, Complex.mul_re, Complex.intCast_re,
            Complex.intCast_im, mul_zero, sub_zero, neg_lt_zero] using mul_pos hpositive hnreal
        have hneg' := (Complex.continuous_re.continuousAt.tendsto.comp (hlim.comp hmap)).eventually
          (eventually_lt_nhds hneg)
        filter_upwards [hneg', self_mem_nhdsWithin (a := x) (s := Ioi x)] with y hy hyx
        change (((y : ℂ) - qₓ) * G (y : ℂ)).re < 0 at hy
        have hy' : (y - x) * (G (y : ℂ)).re < 0 := by
          simpa only [qₓ, Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
            Complex.ofReal_im, sub_self, zero_mul, sub_zero] using hy
        exact neg_of_mul_neg_right hy' (sub_nonneg.mpr hyx.le)
    · left
      have hAnalytic : AnalyticAt ℂ G qₓ :=
        ((hA qₓ hxU).neg.mul ((hZ qₓ hxU).deriv.div (hZ qₓ hxU) hzx)).add (hE qₓ hxU)
      exact hAnalytic.meromorphicOrderAt_nonneg
  have hGord : 0 ≤ meromorphicOrderAt G z :=
    meromorphicOrderAt_nonneg_of_positive_laplace_continuation_or_real_negative
      μ T hT hT₀ hab hM hG hReal heq hz
  intro hzero
  have hN : meromorphicOrderAt (fun w ↦ -A w * logDeriv Z w) z = -1 := by
    change meromorphicOrderAt ((-A) * logDeriv Z) z = -1
    rw [meromorphicOrderAt_mul ((hA z hz).neg.meromorphicAt) (hZm z hz).logDeriv,
      (hA z hz).neg.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr
        (neg_ne_zero.mpr hzA), zero_add,
      meromorphicOrderAt_logDeriv_eq_neg_one (hZpos z hz hzero).ne' (hZnt z hz)]
  change 0 ≤ meromorphicOrderAt ((fun w ↦ -A w * logDeriv Z w) + E) z at hGord
  rw [meromorphicOrderAt_add_eq_left_of_lt (hE z hz).meromorphicAt
    (hN ▸ (show (-1 : WithTop ℤ) < 0 by decide).trans_le (hE z hz).meromorphicOrderAt_nonneg), hN] at hGord
  exact (by decide : ¬ (0 : WithTop ℤ) ≤ -1) hGord

/-- If a negative logarithmic derivative has a positive Laplace representation
up to an analytic correction, its analytic underlying function has no zeros
where the coefficient is nonzero. Positivity of the coefficient on the real
axis excludes negative residues there. -/
theorem ne_zero_of_positive_laplace_logDeriv
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (T : X → ℝ)
    (hT : Measurable T) (hT₀ : ∀ x, 0 ≤ T x) {a b : ℝ}
    (hab : a < b) (hM : Integrable (fun y ↦ Real.exp (-b * T y)) μ)
    {Z A E : ℂ → ℂ} (hZ : AnalyticOnNhd ℂ Z {w | a < w.re})
    (hZ₀ : ∃ w : ℂ, a < w.re ∧ Z w ≠ 0)
    (hA : AnalyticOnNhd ℂ A {w | a < w.re})
    (hApos : ∀ x : ℝ, a < x → 0 < (A (x : ℂ)).re)
    (hE : AnalyticOnNhd ℂ E {w | a < w.re})
    (heq : EqOn (fun w ↦ -A w * logDeriv Z w + E w)
      (fun w ↦ ∫ y, Complex.exp (-w * (T y : ℂ)) ∂μ) {w | b < w.re})
    {z : ℂ} (hz : a < z.re) (hzA : A z ≠ 0) : Z z ≠ 0 :=
  ne_zero_of_positive_laplace_logDeriv_of_positive_or_zero μ T hT hT₀ hab hM hZ hZ₀ hA
    (fun x hx ↦ Or.inr (hApos x hx)) hE heq hz hzA

open Complex in
/-- An exponential lower bound gives a positive measure for the Laplace transform
after adding the transform of the exponential majorant. -/
theorem exists_positive_measure_laplace_eq_of_lower_bound
    {P : ℝ → ℝ} (hP : Measurable P) {a b C : ℝ} (hab : a < b)
    (hLower : ∀ y > 0, 0 ≤ P y + C * Real.exp (a * y))
    (hInt : IntegrableOn (fun y ↦ P y * Real.exp (-b * y)) (Ioi 0)) :
    ∃ μ : Measure ℝ,
      Integrable (fun y : ℝ ↦ Real.exp (-b * max 0 y)) μ ∧
      EqOn (fun w ↦ (∫ y : ℝ in Ioi 0, (P y : ℂ) * exp (-w * (y : ℂ))) +
        (C : ℂ) / (w - a))
        (fun w ↦ ∫ y : ℝ, exp (-w * (max 0 y : ℝ)) ∂μ) {w | b < w.re} := by
  let d (y : ℝ) : ℝ≥0 := ⟨max 0 (P y + C * Real.exp (a * y)), le_max_left _ _⟩
  have hd : Measurable d := by
    apply Measurable.subtype_mk
    exact measurable_const.max (hP.add ((measurable_const.mul measurable_id).exp.const_mul C))
  let μ := (volume.restrict (Ioi (0 : ℝ))).withDensity (fun y ↦ (d y : ℝ≥0∞))
  let T (y : ℝ) := max 0 y
  have hd_eq {y : ℝ} (hy : 0 < y) : (d y : ℝ) = P y + C * Real.exp (a * y) :=
    max_eq_right (hLower y hy)
  have hT_eq {y : ℝ} (hy : 0 < y) : T y = y := max_eq_right hy.le
  have hM : Integrable (fun y ↦ Real.exp (-b * T y)) μ := by
    rw [integrable_withDensity_iff_integrable_coe_smul hd]
    have hAdd := hInt.add ((integrableOn_exp_mul_Ioi (sub_neg.mpr hab) 0).const_mul C)
    refine hAdd.congr ((ae_restrict_mem measurableSet_Ioi).mono fun y hy ↦ ?_)
    change P y * Real.exp (-b * y) + C * Real.exp ((a - b) * y) =
      (d y : ℝ) * Real.exp (-b * T y)
    rw [hd_eq hy, hT_eq hy, add_mul, mul_assoc, ← Real.exp_add]
    congr 3
    ring
  refine ⟨μ, hM, ?_⟩
  intro w hw
  have hwb : b < w.re := hw
  have hPint : IntegrableOn (fun y : ℝ ↦ (P y : ℂ) * exp (-w * (y : ℂ))) (Ioi 0) := by
    have hm : Measurable (fun y : ℝ ↦ (P y : ℂ) * exp (-w * (y : ℂ))) :=
      hP.complex_ofReal.mul (Complex.continuous_exp.measurable.comp
        (Complex.continuous_ofReal.measurable.const_mul (-w)))
    refine hInt.norm.mono' hm.aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioi).mono fun y hy ↦ ?_)
    have hy₀ : 0 ≤ y := (show 0 < y from hy).le
    simp only [norm_mul, norm_real, Real.norm_eq_abs, norm_exp, mul_re, neg_re,
      ofReal_re, ofReal_im, mul_zero, sub_zero, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hwb.le) hy₀)) (abs_nonneg _)
  have hwa : ((a : ℂ) - w).re < 0 := by
    rw [sub_re, ofReal_re]
    exact sub_neg.mpr (hab.trans hwb)
  have hEint := (integrableOn_exp_mul_complex_Ioi hwa 0).const_mul (C : ℂ)
  have hEval : (C : ℂ) / (w - a) = ∫ y : ℝ in Ioi 0, (C : ℂ) * exp (((a : ℂ) - w) * (y : ℂ)) := by
    rw [integral_const_mul, integral_exp_mul_complex_Ioi hwa]
    simp only [ofReal_zero, mul_zero, exp_zero]
    rw [show (a : ℂ) - w = -(w - a) by ring]
    simp only [div_eq_mul_inv, inv_neg, neg_mul, one_mul, neg_neg]
  change (∫ y : ℝ in Ioi 0, (P y : ℂ) * exp (-w * (y : ℂ))) + (C : ℂ) / (w - a) =
    ∫ y, exp (-w * (T y : ℂ)) ∂μ
  rw [hEval, ← integral_add hPint hEint, integral_withDensity_eq_integral_smul hd]
  refine integral_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono fun y hy ↦ ?_)
  change (P y : ℂ) * exp (-w * (y : ℂ)) +
    (C : ℂ) * exp (((a : ℂ) - w) * (y : ℂ)) = (d y : ℝ) • exp (-w * (T y : ℂ))
  rw [real_smul, hd_eq hy, hT_eq hy, ofReal_add, ofReal_mul, ofReal_exp, add_mul, mul_assoc,
    ← exp_add]
  congr 3
  push_cast
  ring

open Complex in
/-- If the negative part has a stronger exponential moment, it supplies a holomorphic
correction to the Laplace transform of the original real profile. -/
theorem exists_positive_measure_laplace_eq_of_integrable_negative_part
    {P : ℝ → ℝ} (hP : Measurable P) {a b : ℝ} (hab : a < b)
    (hInt : IntegrableOn (fun y ↦ P y * Real.exp (-b * y)) (Ioi 0))
    (hNeg : IntegrableOn (fun y ↦ max 0 (-P y) * Real.exp (-a * y)) (Ioi 0)) :
    ∃ (μ : Measure ℝ) (E : ℂ → ℂ),
      Integrable (fun y : ℝ ↦ Real.exp (-b * max 0 y)) μ ∧
      AnalyticOnNhd ℂ E {w : ℂ | a < w.re} ∧
      EqOn (fun w ↦ (∫ y : ℝ in Ioi 0, (P y : ℂ) * exp (-w * (y : ℂ))) + E w)
        (fun w ↦ ∫ y : ℝ, exp (-w * (max 0 y : ℝ)) ∂μ) {w : ℂ | b < w.re} := by
  let ν := volume.restrict (Ioi (0 : ℝ))
  let D (y : ℝ) := max 0 (-P y)
  let d (y : ℝ) : ℝ≥0 := ⟨max 0 (P y), le_max_left _ _⟩
  let μ := ν.withDensity (fun y ↦ (d y : ℝ≥0∞))
  let E (w : ℂ) := ∫ y, (D y : ℂ) * exp (-w * (y : ℂ)) ∂ν
  have hD : Measurable D := measurable_const.max hP.neg
  have hd : Measurable d := (measurable_const.max hP).subtype_mk
  have hParts (y : ℝ) : P y + D y = (d y : ℝ) := by
    change P y + max 0 (-P y) = max 0 (P y)
    rcases le_total 0 (P y) with h | h
    · simp [max_eq_right h, max_eq_left (neg_nonpos.mpr h)]
    · simp [max_eq_left h, max_eq_right (neg_nonneg.mpr h)]
  have hM : Integrable (fun y : ℝ ↦ Real.exp (-b * max 0 y)) μ := by
    rw [integrable_withDensity_iff_integrable_coe_smul hd]
    have hMeas : Measurable (fun y : ℝ ↦ (d y : ℝ) • Real.exp (-b * max 0 y)) := by
      change Measurable (fun y : ℝ ↦ max 0 (P y) * Real.exp (-b * max 0 y))
      exact (measurable_const.max hP).mul (by fun_prop)
    refine hInt.norm.mono' hMeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi (μ := volume)] with y hy
    have hy' : 0 < y := hy
    change ‖max 0 (P y) * Real.exp (-b * max 0 y)‖ ≤ ‖P y * Real.exp (-b * y)‖
    rw [max_eq_right hy'.le, norm_mul, norm_mul, Real.norm_of_nonneg (le_max_left _ _),
      Real.norm_of_nonneg (Real.exp_nonneg _), Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (max_le (abs_nonneg _) (le_abs_self _)) (Real.exp_nonneg _)
  have hWeighted {Q : ℝ → ℝ} (hQ : Measurable Q) {r : ℝ}
      (hR : Integrable (fun y ↦ Q y * Real.exp (-r * y)) ν) {w : ℂ} (hw : r ≤ w.re) :
      Integrable (fun y : ℝ ↦ (Q y : ℂ) * exp (-w * (y : ℂ))) ν := by
    have hm : Measurable (fun y : ℝ ↦ (Q y : ℂ) * exp (-w * (y : ℂ))) :=
      hQ.complex_ofReal.mul (Complex.continuous_exp.measurable.comp
        (Complex.continuous_ofReal.measurable.const_mul (-w)))
    refine hR.norm.mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi (μ := volume)] with y hy
    have hy' : 0 < y := hy
    simp only [norm_mul, norm_real, Real.norm_eq_abs, norm_exp, mul_re, neg_re,
      ofReal_re, ofReal_im, mul_zero, sub_zero, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hw) hy'.le)) (abs_nonneg _)
  have hE : AnalyticOnNhd ℂ E {w : ℂ | a < w.re} := by
    let N (y : ℝ) := Real.exp (-y)
    have hN (y : ℝ) : 0 < N y := Real.exp_pos _
    have hpow (w : ℂ) (y : ℝ) : (N y : ℂ) ^ w = exp (-w * (y : ℂ)) := by
      rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr (hN y).ne'), ← ofReal_log (hN y).le,
        show Real.log (N y) = -y by simp [N], ofReal_neg]
      congr 1
      ring
    have h (w : ℂ) (hw : w.re ∈ Ioi a) :
        Integrable (fun y ↦ (D y : ℂ) * (N y : ℂ) ^ w) ν := by
      simp_rw [hpow]
      exact hWeighted hD hNeg hw.le
    have hA := analyticOnNhd_integral_mul_cpow_of_integrable ν (fun y ↦ (D y : ℂ)) N
      measurable_id.neg.exp hN isOpen_Ioi h
    change AnalyticOnNhd ℂ E (Complex.re ⁻¹' Ioi a)
    simpa only [E, hpow] using hA
  refine ⟨μ, E, hM, hE, ?_⟩
  intro w hw
  have hwb : b < w.re := hw
  change (∫ y : ℝ, (P y : ℂ) * exp (-w * (y : ℂ)) ∂ν) +
    (∫ y : ℝ, (D y : ℂ) * exp (-w * (y : ℂ)) ∂ν) =
    ∫ y : ℝ, exp (-w * (max 0 y : ℝ)) ∂μ
  rw [← integral_add (hWeighted hP hInt hwb.le)
    (hWeighted hD hNeg (hab.trans hwb).le), integral_withDensity_eq_integral_smul hd]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi (μ := volume)] with y hy
  have hy' : 0 < y := hy
  rw [max_eq_right hy'.le]
  change (P y : ℂ) * exp (-w * (y : ℂ)) + (D y : ℂ) * exp (-w * (y : ℂ)) =
    ((d y : ℝ) : ℂ) * exp (-w * (y : ℂ))
  rw [← add_mul, ← ofReal_add, hParts]

end RiemannMasullo
