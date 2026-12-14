module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Contour shifts on vertical lines

Uniform L¹ control on the vertical lines of a closed strip lets one shift the
vertical integral across the strip. Fubini provides sequences of heights where
the horizontal edge integrals tend to zero.
-/

public section

open Complex Filter MeasureTheory Set
open scoped ENNReal Topology

namespace RiemannMasullo

private theorem exists_right_small_of_integrable {g : ℝ → ℝ} (hg : Integrable g)
    (a ε : ℝ) (hε : 0 < ε) :
    ∃ y, a < y ∧ ‖g y‖ < ε := by
  by_contra! hab
  have hconst : IntegrableOn (fun _ : ℝ ↦ ε) (Ioi a) :=
    Integrable.mono' hg.norm.integrableOn aestronglyMeasurable_const
      ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun x hx ↦ by
        rw [Real.norm_of_nonneg hε.le]
        exact hab x hx))
  rcases (integrableOn_const_iff (C := ε)).1 hconst with hzero | hfin
  · exact hε.ne' (by simpa using hzero)
  · rw [Real.volume_Ioi] at hfin
    exact (lt_irrefl _) hfin

private theorem exists_large_cutoffs {g : ℝ → ℝ} (hg : Integrable g) :
    ∃ lo hi : ℕ → ℝ,
      Tendsto lo atTop atBot ∧ Tendsto hi atTop atTop ∧
      Tendsto (fun n ↦ ‖g (lo n)‖) atTop (𝓝 0) ∧ Tendsto (fun n ↦ ‖g (hi n)‖) atTop (𝓝 0) := by
  choose hi hhi hsmall using fun n : ℕ ↦
    exists_right_small_of_integrable hg n (1 / ((n : ℝ) + 1)) (by positivity)
  choose lo hlo hsmall' using fun n : ℕ ↦
    exists_right_small_of_integrable hg.comp_neg n (1 / ((n : ℝ) + 1)) (by positivity)
  have htop (f : ℕ → ℝ) (h : ∀ n : ℕ, (n : ℝ) < f n) : Tendsto f atTop atTop :=
    tendsto_atTop_mono (fun n ↦ (h n).le) tendsto_natCast_atTop_atTop
  have hlim (f : ℕ → ℝ) (h : ∀ n : ℕ, ‖g (f n)‖ < 1 / ((n : ℝ) + 1)) :
      Tendsto (fun n ↦ ‖g (f n)‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ (h n).le) tendsto_one_div_add_atTop_nhds_zero_nat
  exact ⟨fun n ↦ -lo n, hi, tendsto_neg_atTop_atBot.comp (htop lo hlo), htop hi hhi,
    hlim _ hsmall', hlim hi hsmall⟩

/-- An integrable family of vertical contours of a holomorphic function has constant
vertical integral across a closed strip. -/
theorem integral_vertical_eq_of_strip_L1 {G : ℂ → ℂ} {D : Set ℝ} {c d C : ℝ}
    (hG : DifferentiableOn ℂ G (Complex.re ⁻¹' D)) (hcd : c ≤ d) (hD : Icc c d ⊆ D)
    (hI : ∀ x ∈ Icc c d, Integrable (fun y : ℝ ↦ G (x + y * I)))
    (hC : ∀ x ∈ Icc c d, (∫ y : ℝ, ‖G (x + y * I)‖) ≤ C) :
    (∫ y : ℝ, G (c + y * I)) = ∫ y : ℝ, G (d + y * I) := by
  let F (p : ℝ × ℝ) := G (p.1 + p.2 * I)
  let μ := (volume : Measure ℝ).restrict (Icc c d)
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 isCompact_Icc.measure_lt_top.ne
  have hF : ContinuousOn F (Icc c d ×ˢ (univ : Set ℝ)) := by
    apply hG.continuousOn.comp (by fun_prop)
    intro p hp
    simpa using hD hp.1
  have hm : AEStronglyMeasurable F (μ.prod volume) := by
    simpa only [μ, ← Measure.prod_restrict, Measure.restrict_univ] using
      (hF.aestronglyMeasurable (measurableSet_Icc.prod MeasurableSet.univ) :
        AEStronglyMeasurable F (((volume : Measure ℝ).prod volume).restrict (Icc c d ×ˢ univ)))
  have hFm : Integrable F (μ.prod volume) := by
    refine (integrable_prod_iff hm).2 ⟨?_, ?_⟩
    · exact (ae_restrict_mem measurableSet_Icc).mono hI
    · refine (integrable_const C).mono' hm.norm.integral_prod_right' ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      exact hC x hx
  let g (y : ℝ) := ∫ x in Icc c d, ‖G (x + y * I)‖
  obtain ⟨lo, hi, hlo, hhi, hgl, hgh⟩ := exists_large_cutoffs
    (show Integrable g from hFm.integral_norm_prod_right)
  have hs {s : ℕ → ℝ} (h : Tendsto (fun n ↦ ‖g (s n)‖) atTop (𝓝 0)) :
      Tendsto (fun n ↦ ∫ x in c..d, G (x + s n * I)) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ h
    exact Eventually.of_forall fun n ↦ by
      rw [intervalIntegral.integral_of_le hcd, Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _),
        integral_Icc_eq_integral_Ioc]
      exact norm_integral_le_integral_norm _
  have hV {x : ℝ} (hx : x ∈ Icc c d) : Tendsto
      (fun n ↦ ∫ y in lo n..hi n, G (x + y * I)) atTop
        (𝓝 (∫ y : ℝ, G (x + y * I))) :=
    intervalIntegral_tendsto_integral (hI x hx) hlo hhi
  have hrect (n : ℕ) :
      (∫ x in c..d, G (x + lo n * I)) - (∫ x in c..d, G (x + hi n * I)) +
      I • (∫ y in lo n..hi n, G (d + y * I)) - I • (∫ y in lo n..hi n, G (c + y * I)) = 0 := by
    apply integral_boundary_rect_eq_zero_of_differentiableOn _ ⟨c, lo n⟩ ⟨d, hi n⟩
    apply hG.mono
    intro z hz
    exact hD ((uIcc_of_le hcd) ▸ hz.1)
  have h := (((hs hgl).sub (hs hgh)).add ((hV (right_mem_Icc.mpr hcd)).const_smul I)).sub
    ((hV (left_mem_Icc.mpr hcd)).const_smul I)
  have e := tendsto_nhds_unique h (tendsto_const_nhds.congr fun n ↦ (hrect n).symm)
  simp only [sub_zero, zero_add, smul_eq_mul] at e
  exact (mul_left_cancel₀ I_ne_zero (sub_eq_zero.mp e)).symm

end RiemannMasullo
