module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.NumberTheory.LSeries.Basic
public import RiemannMasullo.ForMathlib.Analysis.Fourier.StripLaplace
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import RiemannMasullo.ForMathlib.Analysis.MellinTransform.Holomorphic
import RiemannMasullo.ForMathlib.Analysis.MellinTransform.PositiveLaplace

/-! # Logarithmic Dirichlet bands and removal of their pole -/

@[expose] public noncomputable section

open Complex Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace RiemannMasullo


/-- The translates of a complex kernel weighted by half-power Dirichlet coefficients. -/
noncomputable def dirichletBand (c : ℕ → ℂ) (K : ℝ → ℂ) (Y : ℝ) : ℂ :=
  ∑' n : ℕ, LSeries.term c (1 / 2) n * K (Y - Real.log n)

/-- The translates of a real kernel weighted by half-power Dirichlet coefficients. -/
noncomputable def realDirichletBand (c : ℕ → ℝ) (K : ℝ → ℝ) (Y : ℝ) : ℝ :=
  ∑' n : ℕ, c n / (n : ℝ) ^ (1 / 2 : ℝ) * K (Y - Real.log n)

theorem measurable_realDirichletBand (c : ℕ → ℝ) {K : ℝ → ℝ} (hK : Measurable K) :
    Measurable (realDirichletBand c K) := by
  unfold realDirichletBand
  exact Measurable.tsum fun n ↦
    measurable_const.mul (hK.comp (measurable_id.sub_const _))

theorem realDirichletBand_eq_zero_of_nonpos (c : ℕ → ℝ) {K : ℝ → ℝ}
    (hK : ∀ t ≤ 0, K t = 0) {Y : ℝ} (hY : Y ≤ 0) : realDirichletBand c K Y = 0 := by
  unfold realDirichletBand
  simp_rw [hK _ (sub_nonpos.mpr (hY.trans (Real.log_natCast_nonneg _))), mul_zero, tsum_zero]

/-- A causal logarithmic kernel makes each real Dirichlet band a finite sum up to `exp Y`. -/
theorem realDirichletBand_eq_sum (c : ℕ → ℝ) {K : ℝ → ℝ} (hK : ∀ t ≤ 0, K t = 0) (Y : ℝ) :
    realDirichletBand c K Y = ∑ n ∈ Finset.Ioc 0 ⌊Real.exp Y⌋₊,
      c n / (n : ℝ) ^ (1 / 2 : ℝ) * K (Y - Real.log n) := by
  unfold realDirichletBand
  refine tsum_eq_sum (s := Finset.Ioc 0 ⌊Real.exp Y⌋₊) fun n hn ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn₀
  · simp
  have hnpos := Nat.pos_of_ne_zero hn₀
  have hcut : ⌊Real.exp Y⌋₊ < n := lt_of_not_ge fun h ↦ hn (Finset.mem_Ioc.mpr ⟨hnpos, h⟩)
  have hy : Y ≤ Real.log n := (Real.le_log_iff_exp_le (by exact_mod_cast hnpos)).mpr
    (Nat.lt_of_floor_lt hcut).le
  rw [hK _ (sub_nonpos.mpr hy), mul_zero]

/-- The Dirichlet band of a causal kernel is additive in its coefficients. -/
theorem realDirichletBand_add (c d : ℕ → ℝ) {K : ℝ → ℝ} (hK : ∀ t ≤ 0, K t = 0) (Y : ℝ) :
    realDirichletBand (c + d) K Y = realDirichletBand c K Y + realDirichletBand d K Y := by
  simp_rw [realDirichletBand_eq_sum _ hK, Pi.add_apply, add_div, add_mul, Finset.sum_add_distrib]

/-- A square-root bound on the absolute coefficient sum gives a uniform bound on the
band of a compact causal kernel. The multiplier depends only on the kernel. -/
theorem exists_abs_realDirichletBand_le_of_sum_abs_le_exp_half {K : ℝ → ℝ}
    (hK : Continuous K) (hKs : HasCompactSupport K) (hK₀ : ∀ t ≤ 0, K t = 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (c : ℕ → ℝ) (C Y : ℝ),
      (∑ n ∈ Finset.Ioc 0 ⌊Real.exp Y⌋₊, |c n|) ≤ C * Real.exp (Y / 2) →
      |realDirichletBand c K Y| ≤ M * C := by
  obtain ⟨H, hH⟩ := hKs.bddAbove
  have hKH (t : ℝ) (ht : H < t) : K t = 0 := by
    by_contra! hn
    exact ht.not_ge (hH (subset_closure (show t ∈ Function.support K from hn)))
  obtain ⟨M, hM⟩ := hK.abs.bddAbove_range_of_hasCompactSupport (hKs.comp_left abs_zero)
  let L := max 0 M
  have hL : 0 ≤ L := le_max_left _ _
  have hKM (t : ℝ) : |K t| ≤ L :=
    (hM (show |K t| ∈ range (fun x ↦ |K x|) from ⟨t, rfl⟩)).trans (le_max_right _ _)
  refine ⟨L * Real.exp (H / 2), mul_nonneg hL (Real.exp_nonneg _), fun c C Y hc ↦ ?_⟩
  let S := Finset.Ioc 0 ⌊Real.exp Y⌋₊
  have hTerm (n : ℕ) (hn : n ∈ S) :
      |c n / (n : ℝ) ^ (1 / 2 : ℝ) * K (Y - Real.log n)| ≤
      (L * Real.exp ((H - Y) / 2)) * |c n| := by
    have hnR : 0 < (n : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hn).1
    by_cases hk : H < Y - Real.log n
    · rw [hKH _ hk, mul_zero, abs_zero]
      positivity
    · have hp : (n : ℝ) ^ (1 / 2 : ℝ) = Real.exp (Real.log n / 2) := by
        rw [Real.rpow_def_of_pos hnR]
        congr 1
        ring
      have hi : ((n : ℝ) ^ (1 / 2 : ℝ))⁻¹ ≤ Real.exp ((H - Y) / 2) := by
        rw [hp, ← Real.exp_neg, Real.exp_le_exp]
        linarith [le_of_not_gt hk]
      rw [abs_mul, abs_div, abs_of_nonneg (Real.rpow_nonneg hnR.le _), div_eq_mul_inv]
      calc
        _ ≤ (|c n| * Real.exp ((H - Y) / 2)) * L :=
          mul_le_mul (mul_le_mul_of_nonneg_left hi (abs_nonneg _)) (hKM _)
            (abs_nonneg _) (by positivity)
        _ = _ := by ring
  rw [realDirichletBand_eq_sum c hK₀]
  calc
    _ ≤ ∑ n ∈ S, |c n / (n : ℝ) ^ (1 / 2 : ℝ) * K (Y - Real.log n)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ S, (L * Real.exp ((H - Y) / 2)) * |c n| := Finset.sum_le_sum hTerm
    _ = (L * Real.exp ((H - Y) / 2)) * ∑ n ∈ S, |c n| := (Finset.mul_sum ..).symm
    _ ≤ (L * Real.exp ((H - Y) / 2)) * (C * Real.exp (Y / 2)) :=
      mul_le_mul_of_nonneg_left hc (by positivity)
    _ = _ := by
      rw [show (L * Real.exp ((H - Y) / 2)) * (C * Real.exp (Y / 2)) =
        (L * C) * (Real.exp ((H - Y) / 2) * Real.exp (Y / 2)) by ring, ← Real.exp_add]
      ring_nf

/-- Bounded differences between real bands preserve weighted negative mass when
the damping exponent is positive. -/
theorem integrableOn_weighted_negative_realDirichletBand_iff_of_abs_sub_le (c d : ℕ → ℝ)
    {K : ℝ → ℝ} (hK : Measurable K) {a C : ℝ} (ha : 0 < a) (hC : 0 ≤ C)
    (hcd : ∀ y > 0, |realDirichletBand c K y - realDirichletBand d K y| ≤ C) :
    IntegrableOn (fun y ↦ max 0 (-realDirichletBand c K y) * Real.exp (-a * y)) (Ioi 0) ↔
      IntegrableOn (fun y ↦ max 0 (-realDirichletBand d K y) * Real.exp (-a * y)) (Ioi 0) := by
  have hStep {F G : ℝ → ℝ} (hG : Measurable G) (hFG : ∀ y > 0, F y - G y ≤ C)
      (h : IntegrableOn (fun y ↦ max 0 (-F y) * Real.exp (-a * y)) (Ioi 0)) :
      IntegrableOn (fun y ↦ max 0 (-G y) * Real.exp (-a * y)) (Ioi 0) := by
    have hE := (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0).const_mul C
    refine (h.add hE).mono' ?_ ?_
    · exact ((measurable_const.max hG.neg).mul (by fun_prop)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi (μ := volume)] with y hy
      have hy' : 0 < y := hy
      have hu : max 0 (-G y) ≤ max 0 (-F y) + C := by
        refine max_le (add_nonneg (le_max_left _ _) hC) ?_
        linarith [hFG y hy', le_max_right 0 (-F y)]
      rw [Real.norm_of_nonneg (by positivity)]
      simpa only [Pi.add_apply, add_mul] using mul_le_mul_of_nonneg_right hu (Real.exp_nonneg _)
  constructor
  · exact hStep (measurable_realDirichletBand d hK) (fun y hy ↦ (abs_le.mp (hcd y hy)).2)
  · refine hStep (measurable_realDirichletBand c hK) (fun y hy ↦ ?_)
    linarith [(abs_le.mp (hcd y hy)).1]

theorem ofReal_realDirichletBand (c : ℕ → ℝ) (K : ℝ → ℝ) (Y : ℝ) :
    (realDirichletBand c K Y : ℂ) = dirichletBand (fun n ↦ (c n : ℂ)) (fun y ↦ (K y : ℂ)) Y := by
  unfold realDirichletBand dirichletBand
  rw [Complex.ofReal_tsum]
  refine tsum_congr fun n ↦ ?_
  by_cases hn : n = 0
  · subst n
    norm_num [Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)]
  rw [LSeries.term_of_ne_zero hn, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_cpow (Nat.cast_nonneg n), Complex.ofReal_natCast]
  norm_num

private theorem band_term_mul_exp_neg_log (c : ℕ → ℂ) (z : ℂ) (n : ℕ) :
    LSeries.term c (1 / 2) n * exp (-z * (Real.log n : ℂ)) = LSeries.term c (1 / 2 + z) n := by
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

/-- An integrable weighted kernel and an absolutely convergent shifted Dirichlet series
give the product formula for the Laplace transform of the translated band. -/
theorem integrable_and_bilateralLaplace_dirichletBand (c : ℕ → ℂ) {K : ℝ → ℂ} (hKm : Measurable K)
    {z : ℂ} (hK : Integrable (fun y : ℝ ↦ K y * exp (-z * (y : ℂ))))
    (hc : LSeriesSummable c (1 / 2 + z)) :
    Integrable (fun y : ℝ ↦ dirichletBand c K y * exp (-z * (y : ℂ))) ∧
    bilateralLaplace (dirichletBand c K) (-z) = bilateralLaplace K (-z) * LSeries c (1 / 2 + z) := by
  let d (n : ℕ) := LSeries.term c (1 / 2 + z) n
  let p (y : ℝ) := K y * exp (-z * (y : ℂ))
  let g (n : ℕ) (y : ℝ) := d n * p (y - Real.log n)
  have hg (n : ℕ) (y : ℝ) :
      LSeries.term c (1 / 2) n * K (y - Real.log n) * exp (-z * (y : ℂ)) = g n y := by
    dsimp only [g, d, p]
    rw [← band_term_mul_exp_neg_log c z n]
    push_cast
    rw [mul_mul_mul_comm, ← exp_add]
    congr 2
    ring
  have hi (n : ℕ) : Integrable (g n) := (hK.comp_sub_right _).const_mul (d n)
  have hnorm (n : ℕ) : (∫ y, ‖g n y‖) = ‖d n‖ * ∫ t, ‖p t‖ := by
    simp only [g, norm_mul, integral_const_mul]
    exact congrArg (‖d n‖ * ·) (integral_sub_right_eq_self (fun t ↦ ‖p t‖) (Real.log n))
  have hsum : Summable (fun n ↦ ∫ y, ‖g n y‖) := by
    simp_rw [hnorm]
    exact hc.norm.mul_right _
  have hgmeas (n : ℕ) : AEMeasurable (fun y ↦ ‖g n y‖ₑ) := (hi n).1.eNorm
  have hmass : (∫⁻ y, ∑' n, ‖g n y‖ₑ) < ∞ := by
    rw [lintegral_tsum hgmeas]
    have hn (n : ℕ) : (∫⁻ y, ‖g n y‖ₑ) = ENNReal.ofReal (∫ y, ‖g n y‖) := by
      rw [ofReal_integral_eq_lintegral_ofReal (hi n).norm (ae_of_all _ fun y ↦ norm_nonneg (g n y))]
      simp only [ofReal_norm]
    simp_rw [hn]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hsum]
    exact ENNReal.ofReal_lt_top
  have hInt : Integrable (fun y ↦ ∑' n, g n y) := by
    have hp : Measurable p := hKm.mul
      (show Measurable (fun y : ℝ ↦ exp (-z * (y : ℂ))) by fun_prop)
    have hmeas (n : ℕ) : Measurable (g n) := by
      exact measurable_const.mul (hp.comp (measurable_id.sub_const _))
    refine ⟨(Measurable.tsum hmeas).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    exact (lintegral_mono fun _ ↦ eNorm_tsum_le_tsum_eNorm).trans_lt hmass
  have hseries (y : ℝ) : dirichletBand c K y * exp (-z * (y : ℂ)) = ∑' n, g n y := by
    simp_rw [dirichletBand, ← tsum_mul_right, hg]
  have hval (n : ℕ) : (∫ y, g n y) = d n * bilateralLaplace K (-z) := by
    simp only [g, integral_const_mul, bilateralLaplace]
    exact congrArg (d n * ·) (integral_sub_right_eq_self p (Real.log n))
  refine ⟨hInt.congr (ae_of_all _ fun y ↦ (hseries y).symm), ?_⟩
  change (∫ y : ℝ, dirichletBand c K y * exp (-z * (y : ℂ))) = _
  simp_rw [hseries]
  rw [← integral_tsum_of_summable_integral_norm hi hsum]
  simp_rw [hval, tsum_mul_right]
  exact mul_comm _ _

/-- The Laplace transform of a real compact continuous kernel band in the region of
absolute convergence of the shifted Dirichlet series. -/
theorem integrable_and_bilateralLaplace_realDirichletBand (c : ℕ → ℝ) {K : ℝ → ℝ}
    (hK : Continuous K) (hKc : HasCompactSupport K) {z : ℂ}
    (hc : LSeriesSummable (fun n ↦ (c n : ℂ)) (1 / 2 + z)) :
    Integrable (fun y : ℝ ↦ (realDirichletBand c K y : ℂ) * exp (-z * (y : ℂ))) ∧
    bilateralLaplace (fun y ↦ (realDirichletBand c K y : ℂ)) (-z) =
      bilateralLaplace (fun y ↦ (K y : ℂ)) (-z) * LSeries (fun n ↦ (c n : ℂ)) (1 / 2 + z) := by
  let Kc (y : ℝ) := (K y : ℂ)
  have hKc₁ : Continuous Kc := Complex.continuous_ofReal.comp hK
  have hKc₂ : HasCompactSupport Kc := hKc.comp_left Complex.ofReal_zero
  have hInt : Integrable (fun y : ℝ ↦ Kc y * exp (-z * (y : ℂ))) :=
    (hKc₁.mul (by fun_prop)).integrable_of_hasCompactSupport hKc₂.mul_right
  simpa only [ofReal_realDirichletBand] using
    integrable_and_bilateralLaplace_dirichletBand _ hKc₁.measurable hInt hc

/-- For a real exponential weight, the compact real band is integrable as a real function. -/
theorem integrable_realDirichletBand_mul_exp (c : ℕ → ℝ) {K : ℝ → ℝ}
    (hK : Continuous K) (hKc : HasCompactSupport K) {b : ℝ}
    (hc : LSeriesSummable (fun n ↦ (c n : ℂ)) (1 / 2 + (b : ℂ))) :
    Integrable (fun y : ℝ ↦ realDirichletBand c K y * Real.exp (-b * y)) := by
  have h := (integrable_and_bilateralLaplace_realDirichletBand c hK hKc hc).1
  simpa only [← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_exp,
    RCLike.re_eq_complex_re, Complex.ofReal_re] using h.re



private theorem bilateralLaplace_deriv_real_compact {K : ℝ → ℝ}
    (hK : ContDiff ℝ 1 K) (hKs : HasCompactSupport K) (z : ℂ) :
    bilateralLaplace (fun y ↦ ((deriv K y : ℝ) : ℂ)) (-z) =
      z * bilateralLaplace (fun y ↦ (K y : ℂ)) (-z) := by
  let u (y : ℝ) := (K y : ℂ)
  let du (y : ℝ) := ((deriv K y : ℝ) : ℂ)
  let v (y : ℝ) := exp (-z * (y : ℂ))
  let dv (y : ℝ) := -z * v y
  have hu (y : ℝ) : HasDerivAt u (du y) y :=
    ((hK.differentiable (by simp)) y).hasDerivAt.ofReal_comp
  have hv (y : ℝ) : HasDerivAt v (dv y) y := by
    have hy : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) 1 y := by
      simpa using (hasDerivAt_id (y : ℂ)).comp_ofReal
    simpa only [v, dv, mul_one, mul_comm] using (hy.const_mul (-z)).cexp
  have huC : Continuous u := continuous_ofReal.comp hK.continuous
  have hduC : Continuous du := continuous_ofReal.comp (hK.continuous_deriv (by simp))
  have hvC : Continuous v := by dsimp only [v]; fun_prop
  have hdvC : Continuous dv := continuous_const.mul hvC
  have huS : HasCompactSupport u := hKs.comp_left ofReal_zero
  have hduS : HasCompactSupport du := hKs.deriv.comp_left ofReal_zero
  have hi₁ : Integrable (u * dv) := (huC.mul hdvC).integrable_of_hasCompactSupport huS.mul_right
  have hi₂ : Integrable (du * v) := (hduC.mul hvC).integrable_of_hasCompactSupport hduS.mul_right
  have hi₃ : Integrable (u * v) := (huC.mul hvC).integrable_of_hasCompactSupport huS.mul_right
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun y _ ↦ hu y) (fun y _ ↦ hv y) hi₁ hi₂ hi₃
  change (∫ y : ℝ, u y * (-z * v y)) = -(∫ y : ℝ, du y * v y) at h
  simp_rw [mul_left_comm (u _) (-z), integral_const_mul, neg_mul] at h
  exact (neg_inj.mp h).symm

/-- A shifted derivative of a real compact kernel multiplies its Laplace transform by
the corresponding linear function. -/
theorem bilateralLaplace_shifted_deriv_real_compact (q : ℝ) {K : ℝ → ℝ}
    (hK : ContDiff ℝ 1 K) (hKs : HasCompactSupport K) (z : ℂ) :
    bilateralLaplace (fun y ↦ ((deriv K y - q * K y : ℝ) : ℂ)) (-z) =
      (z - (q : ℂ)) * bilateralLaplace (fun y ↦ (K y : ℂ)) (-z) := by
  let u (y : ℝ) := (K y : ℂ)
  let du (y : ℝ) := ((deriv K y : ℝ) : ℂ)
  let v (y : ℝ) := exp (-z * (y : ℂ))
  have huC : Continuous u := continuous_ofReal.comp hK.continuous
  have hduC : Continuous du := continuous_ofReal.comp (hK.continuous_deriv (by simp))
  have hvC : Continuous v := by dsimp only [v]; fun_prop
  have huS : HasCompactSupport u := hKs.comp_left ofReal_zero
  have hduS : HasCompactSupport du := hKs.deriv.comp_left ofReal_zero
  have hi₁ : Integrable (u * v) := (huC.mul hvC).integrable_of_hasCompactSupport huS.mul_right
  have hi₂ : Integrable (du * v) := (hduC.mul hvC).integrable_of_hasCompactSupport hduS.mul_right
  change (∫ y : ℝ, ((deriv K y - q * K y : ℝ) : ℂ) * v y) =
    (z - (q : ℂ)) * (∫ y : ℝ, u y * v y)
  push_cast
  change (∫ y : ℝ, (du y - (q : ℂ) * u y) * v y) = _
  simp_rw [sub_mul, mul_assoc]
  have hi₁' : Integrable (fun y ↦ u y * v y) := hi₁
  have hi₂' : Integrable (fun y ↦ du y * v y) := hi₂
  rw [integral_sub hi₂' (hi₁'.const_mul _), integral_const_mul]
  exact congrArg (fun x : ℂ ↦ x - (q : ℂ) * (∫ y : ℝ, u y * v y))
    (bilateralLaplace_deriv_real_compact hK hKs z)

/-- Apply the same shifted derivative twice to a real kernel. -/
noncomputable def iteratedShiftedDerivKernel (q : ℝ) (K : ℝ → ℝ) : ℝ → ℝ :=
  let K₁ (y : ℝ) := deriv K y - q * K y
  fun y ↦ deriv K₁ y - q * K₁ y

/-- Two shifted derivatives multiply the compact kernel's transform by a square. -/
theorem bilateralLaplace_iterated_shifted_deriv_real_compact (q : ℝ) {K : ℝ → ℝ}
    (hK : ContDiff ℝ 2 K) (hKs : HasCompactSupport K) (z : ℂ) :
    bilateralLaplace (fun y ↦ (iteratedShiftedDerivKernel q K y : ℂ)) (-z) =
      (z - (q : ℂ)) ^ 2 * bilateralLaplace (fun y ↦ (K y : ℂ)) (-z) := by
  let K₁ (y : ℝ) := deriv K y - q * K y
  have hK₀ : ContDiff ℝ 1 K := hK.of_le (by norm_num)
  have hKd : ContDiff ℝ 1 (deriv K) := hK.deriv'
  have hK₁ : ContDiff ℝ 1 K₁ := hKd.sub (contDiff_const.mul hK₀)
  have hK₁s : HasCompactSupport K₁ := hKs.deriv.sub (hKs.mul_left (f := fun _ ↦ q))
  change bilateralLaplace (fun y ↦ ((deriv K₁ y - q * K₁ y : ℝ) : ℂ)) (-z) = _
  rw [bilateralLaplace_shifted_deriv_real_compact q hK₁ hK₁s z]
  change (z - (q : ℂ)) * bilateralLaplace (fun y ↦ ((deriv K y - q * K y : ℝ) : ℂ)) (-z) = _
  rw [bilateralLaplace_shifted_deriv_real_compact q hK₀ hKs z, pow_two, mul_assoc]

private theorem deriv_eq_zero_of_nonpos_of_causal {K : ℝ → ℝ} (hK : ContDiff ℝ 1 K)
    (hK₀ : ∀ y ≤ 0, K y = 0) {y : ℝ} (hy : y ≤ 0) : deriv K y = 0 := by
  have hIncl : Iio (0 : ℝ) ⊆ {t | deriv K t = 0} := by
    intro t ht
    have ht' : t < 0 := ht
    have he : K =ᶠ[𝓝 t] (fun _ : ℝ ↦ 0) :=
      (eventually_lt_nhds ht').mono fun r hr ↦ hK₀ r hr.le
    simpa using he.deriv_eq
  have hClosed : IsClosed {t : ℝ | deriv K t = 0} :=
    isClosed_eq (hK.continuous_deriv (by simp)) continuous_const
  apply closure_minimal hIncl hClosed
  rw [closure_Iio]
  exact mem_Iic.mpr hy

/-- The twice-filtered kernel remains continuous, compactly supported, and zero on
the same nonpositive half-line. -/
theorem iterated_shifted_deriv_real_compact_and_causal (q : ℝ) {K : ℝ → ℝ}
    (hK : ContDiff ℝ 2 K) (hKs : HasCompactSupport K) (hK₀ : ∀ y ≤ 0, K y = 0) :
    Continuous (iteratedShiftedDerivKernel q K) ∧ HasCompactSupport (iteratedShiftedDerivKernel q K) ∧
      (∀ y ≤ 0, iteratedShiftedDerivKernel q K y = 0) := by
  let K₁ (y : ℝ) := deriv K y - q * K y
  have hK' : ContDiff ℝ 1 K := hK.of_le (by norm_num)
  have hK₁ : ContDiff ℝ 1 K₁ := hK.deriv'.sub (contDiff_const.mul hK')
  have hK₁s : HasCompactSupport K₁ := hKs.deriv.sub (hKs.mul_left (f := fun _ ↦ q))
  have hK₁₀ (y : ℝ) (hy : y ≤ 0) : K₁ y = 0 := by
    simp [K₁, hK₀ y hy, deriv_eq_zero_of_nonpos_of_causal hK' hK₀ hy]
  refine ⟨(hK₁.continuous_deriv (by simp)).sub (continuous_const.mul hK₁.continuous),
    hK₁s.deriv.sub (hK₁s.mul_left (f := fun _ ↦ q)), ?_⟩
  intro y hy
  change deriv K₁ y - q * K₁ y = 0
  simp [hK₁₀ y hy, deriv_eq_zero_of_nonpos_of_causal hK₁ hK₁₀ hy]


/-- The compact real kernel has an entire Laplace transform. -/
theorem analyticOnNhd_bilateralLaplace_real_compact {K : ℝ → ℝ}
    (hK : Continuous K) (hKs : HasCompactSupport K) :
    AnalyticOnNhd ℂ (fun z : ℂ ↦ bilateralLaplace (fun t ↦ (K t : ℂ)) (-z)) univ := by
  let N (t : ℝ) := Real.exp (-t)
  have hN (t : ℝ) : 0 < N t := Real.exp_pos _
  have hpow (w : ℂ) (t : ℝ) : (N t : ℂ) ^ w = exp (-w * (t : ℂ)) := by
    rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr (hN t).ne'), ← ofReal_log (hN t).le,
      show Real.log (N t) = -t by simp [N], ofReal_neg]
    congr 1
    ring
  have hInt (w : ℂ) (_ : w.re ∈ (univ : Set ℝ)) :
      Integrable (fun t ↦ (K t : ℂ) * (N t : ℂ) ^ w) := by
    simp_rw [hpow]
    exact ((continuous_ofReal.comp hK).mul (by fun_prop)).integrable_of_hasCompactSupport
      (hKs.comp_left ofReal_zero).mul_right
  have h := analyticOnNhd_integral_mul_cpow_of_integrable volume (fun t ↦ (K t : ℂ)) N
    measurable_id.neg.exp hN isOpen_univ hInt
  simpa only [bilateralLaplace, hpow, preimage_univ] using h

private theorem signedLaplace_realDirichletBand_eq_logDeriv
    (c : ℕ → ℝ) {K : ℝ → ℝ} (hK : Continuous K) (hKs : HasCompactSupport K)
    (hK₀ : ∀ t ≤ 0, K t = 0) {ε : ℝ}
    {B : ℂ → ℂ} (hB : ∀ w, B w = bilateralLaplace (fun t ↦ (K t : ℂ)) (-w))
    (hBpole : B (1 / 2) = 0) {Z : ℂ → ℂ} {w : ℂ} (hwσ : 1 / 2 < w.re)
    (hc : LSeriesSummable (fun n ↦ (c n : ℂ)) (1 / 2 + w))
    (hL : LSeries (fun n ↦ (c n : ℂ)) (1 / 2 + w) =
      -logDeriv Z w / 2 + (ε : ℂ) / (w - 1 / 2)) :
    (∫ y : ℝ in Ioi 0, (realDirichletBand c K y : ℂ) * exp (-w * (y : ℂ))) =
      -(B w / 2) * logDeriv Z w + (ε : ℂ) * dslope B (1 / 2 : ℂ) w := by
  let P := realDirichletBand c K
  have hwn : w ≠ 1 / 2 := fun he ↦ (ne_of_gt hwσ) (by simpa using congrArg Complex.re he)
  have hFactor : dslope B (1 / 2 : ℂ) w = B w / (w - 1 / 2) := by
    rw [dslope_of_ne _ hwn, slope_def_field, hBpole, sub_zero]
  have hTrans := (integrable_and_bilateralLaplace_realDirichletBand c hK hKs hc).2
  have hVal : (∫ y : ℝ in Ioi 0, (P y : ℂ) * exp (-w * (y : ℂ))) =
      B w * LSeries (fun n ↦ (c n : ℂ)) (1 / 2 + w) := by
    rw [hB w, ← hTrans, bilateralLaplace, ← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    by_cases hy : y ∈ Ioi (0 : ℝ)
    · simp only [indicator_of_mem hy, P]
    · have hPy : P y = 0 := realDirichletBand_eq_zero_of_nonpos c hK₀ (le_of_not_gt hy)
      rw [indicator_of_notMem hy]
      change 0 = (P y : ℂ) * _
      rw [hPy, ofReal_zero, zero_mul]
  rw [hVal, hL, hFactor]
  ring

/-- Finite weighted negative mass of a causal compact Dirichlet band excludes
zeros detected by its Laplace multiplier. Vanishing of the multiplier at one
half removes the principal-pole contribution. -/
theorem ne_zero_of_realDirichletBand_integrable_negative_part
    (c : ℕ → ℝ) {K : ℝ → ℝ} (hK : Continuous K) (hKs : HasCompactSupport K)
    (hK₀ : ∀ t ≤ 0, K t = 0) {a ε : ℝ} (ha' : a < 1 / 2)
    (hc : ∀ w : ℂ, 1 / 2 < w.re → LSeriesSummable (fun n ↦ (c n : ℂ)) (1 / 2 + w))
    {B : ℂ → ℂ} (hB : ∀ w, B w = bilateralLaplace (fun t ↦ (K t : ℂ)) (-w))
    (hBpole : B (1 / 2) = 0) (hBpos : ∀ x : ℝ, a < x → B x = 0 ∨ 0 < (B x).re)
    (hNeg : IntegrableOn (fun y : ℝ ↦ max 0 (-realDirichletBand c K y) *
      Real.exp (-a * y)) (Ioi 0))
    {Z : ℂ → ℂ} (hZ : AnalyticOnNhd ℂ Z {w | a < w.re})
    (hZ₀ : ∃ w : ℂ, a < w.re ∧ Z w ≠ 0)
    (hL : ∀ w : ℂ, 1 / 2 < w.re →
      LSeries (fun n ↦ (c n : ℂ)) (1 / 2 + w) = -logDeriv Z w / 2 + (ε : ℂ) / (w - 1 / 2))
    {z : ℂ} (hz : a < z.re) (hzB : B z ≠ 0) : Z z ≠ 0 := by
  let P := realDirichletBand c K
  let C := dslope B (1 / 2 : ℂ)
  let A (w : ℂ) := B w / 2
  have hBan : AnalyticOnNhd ℂ B univ := by
    rw [show B = _ from funext hB]
    exact analyticOnNhd_bilateralLaplace_real_compact hK hKs
  have hC : AnalyticOnNhd ℂ C {w | a < w.re} :=
    (hBan.dslope _).mono (subset_univ _)
  have hA : AnalyticOnNhd ℂ A {w | a < w.re} := fun w _ ↦
    (hBan w (mem_univ _)).div_const
  have hApos (x : ℝ) (hx : a < x) : A x = 0 ∨ 0 < (A x).re := by
    rcases hBpos x hx with h | h
    · exact Or.inl (by simp [A, h])
    · right
      simpa [A, Complex.div_re] using (half_pos h)
  have hab : a < 1 := ha'.trans (by norm_num)
  have hInt : IntegrableOn (fun y ↦ P y * Real.exp (-(1 : ℝ) * y)) (Ioi 0) :=
    (integrable_realDirichletBand_mul_exp c hK hKs (hc 1 (by norm_num))).integrableOn
  obtain ⟨μ, D, hM, hD, hEq⟩ :=
    exists_positive_measure_laplace_eq_of_integrable_negative_part
      (measurable_realDirichletBand c hK.measurable) hab hInt hNeg
  let E (w : ℂ) := (ε : ℂ) * C w + D w
  have hE : AnalyticOnNhd ℂ E {w | a < w.re} := fun w hw ↦
    (analyticAt_const.mul (hC w hw)).add (hD w hw)
  refine ne_zero_of_positive_laplace_logDeriv_of_positive_or_zero μ
    (fun t : ℝ ↦ max 0 t) (measurable_const.max measurable_id) (fun _ ↦ le_max_left _ _)
    hab hM hZ hZ₀ hA hApos hE ?_ hz (div_ne_zero hzB two_ne_zero)
  intro w hw
  have hw₁ : (1 : ℝ) < w.re := hw
  have hwσ : (1 / 2 : ℝ) < w.re := (by norm_num : (1 / 2 : ℝ) < 1).trans hw₁
  rw [← hEq hw]
  simp only [signedLaplace_realDirichletBand_eq_logDeriv
    c hK hKs hK₀ hB hBpole hwσ (hc w hwσ) (hL w hwσ), A, E, C, add_assoc]

/-- At the exact damping exponent, finite weighted negative mass gives finite
weighted absolute mass and excludes detected zeros on the closed half-plane. -/
theorem integrable_abs_and_ne_zero_of_realDirichletBand_integrable_negative_part
    (c : ℕ → ℝ) {K : ℝ → ℝ} (hK : Continuous K) (hKs : HasCompactSupport K)
    (hK₀ : ∀ t ≤ 0, K t = 0) {a₀ a δ ε : ℝ} (ha₀ : a₀ < a) (ha' : a < 1 / 2)
    (hδ : 0 < δ)
    (hc : ∀ w : ℂ, 1 / 2 < w.re → LSeriesSummable (fun n ↦ (c n : ℂ)) (1 / 2 + w))
    {B : ℂ → ℂ} (hB : ∀ w, B w = bilateralLaplace (fun t ↦ (K t : ℂ)) (-w))
    (hBpole : B (1 / 2) = 0) (hBpos : ∀ x : ℝ, a < x → B x = 0 ∨ 0 < (B x).re)
    (hBa : 0 < (B (a : ℂ)).re)
    (hBne : ∀ w : ℂ, a < w.re → w.re < a + δ → B w ≠ 0)
    (hNeg : IntegrableOn (fun y : ℝ ↦ max 0 (-realDirichletBand c K y) *
      Real.exp (-a * y)) (Ioi 0))
    {Z : ℂ → ℂ} (hZ : AnalyticOnNhd ℂ Z {w | a₀ < w.re})
    (hZ₀ : ∃ w : ℂ, a < w.re ∧ Z w ≠ 0)
    (hL : ∀ w : ℂ, 1 / 2 < w.re →
      LSeries (fun n ↦ (c n : ℂ)) (1 / 2 + w) = -logDeriv Z w / 2 + (ε : ℂ) / (w - 1 / 2)) :
    IntegrableOn (fun y : ℝ ↦ |realDirichletBand c K y| * Real.exp (-a * y)) (Ioi 0) ∧
      ∀ z : ℂ, a ≤ z.re → B z ≠ 0 → Z z ≠ 0 := by
  let P := realDirichletBand c K
  let A (w : ℂ) := B w / 2
  let E (w : ℂ) := (ε : ℂ) * dslope B (1 / 2 : ℂ) w
  have hBan : AnalyticOnNhd ℂ B univ := by
    rw [show B = _ from funext hB]
    exact analyticOnNhd_bilateralLaplace_real_compact hK hKs
  have hA : AnalyticOnNhd ℂ A {w | a₀ < w.re} := fun w _ ↦
    (hBan w (mem_univ _)).div_const
  have hE : AnalyticOnNhd ℂ E {w | a₀ < w.re} := fun w _ ↦
    analyticAt_const.mul ((hBan.dslope _) w (mem_univ _))
  have hApos (x : ℝ) (hx : a < x) : A x = 0 ∨ 0 < (A x).re := by
    rcases hBpos x hx with h | h
    · exact Or.inl (by simp [A, h])
    · right
      simpa [A, Complex.div_re] using (half_pos h)
  have hAa : 0 < (A (a : ℂ)).re := by
    simpa [A, Complex.div_re] using (half_pos hBa)
  have hab : a < 1 := ha'.trans (by norm_num)
  have hInt : IntegrableOn (fun y ↦ P y * Real.exp (-(1 : ℝ) * y)) (Ioi 0) :=
    (integrable_realDirichletBand_mul_exp c hK hKs (hc 1 (by norm_num))).integrableOn
  obtain ⟨μ, D, hM, hD, hDbdd, hAbs, hEq⟩ :=
    exists_positive_measure_laplace_eq_of_integrable_negative_part_with_boundary
      (measurable_realDirichletBand c hK.measurable) hab hInt hNeg
  have hEq' : EqOn (fun w ↦ -A w * logDeriv Z w + E w + D w)
      (fun w ↦ ∫ y : ℝ, exp (-w * (max 0 y : ℝ)) ∂μ) {w : ℂ | (1 : ℝ) < w.re} := by
    intro w hw
    have hwσ : (1 / 2 : ℝ) < w.re := (by norm_num : (1 / 2 : ℝ) < 1).trans hw
    rw [← hEq hw]
    simp only [signedLaplace_realDirichletBand_eq_logDeriv
      c hK hKs hK₀ hB hBpole hwσ (hc w hwσ) (hL w hwσ), A, E]
  obtain ⟨hBoundary, hNonzero⟩ :=
    positive_laplace_logDeriv_closed_moment_and_ne_zero μ (fun t : ℝ ↦ max 0 t)
      (measurable_const.max measurable_id) (fun _ ↦ le_max_left _ _) ha₀ hab hδ hM
      hZ hZ₀ hA hE hD (fun w hw _ ↦ hDbdd w hw.le) hApos hAa
      (fun w hw hwδ ↦ div_ne_zero (hBne w hw hwδ) two_ne_zero) hEq'
  exact ⟨hAbs hBoundary, fun z hz hNz ↦ hNonzero z hz (div_ne_zero hNz two_ne_zero)⟩

end RiemannMasullo
