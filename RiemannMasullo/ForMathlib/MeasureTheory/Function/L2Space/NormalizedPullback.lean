module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import RiemannMasullo.ForMathlib.MeasureTheory.Function.L2Space

/-! # Normalized pullback for a scaled measure pushforward -/

open MeasureTheory Set Function
open scoped ENNReal NNReal InnerProductSpace

namespace RiemannMasullo

public noncomputable section

/-- A density pulled back from the target preserves the scalar in a measure pushforward. -/
theorem map_withDensity_comp_of_map_eq_smul {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
    {q : X → Y} (hq : Measurable q) {c : ℝ≥0∞}
    (hmap : μ.map q = c • ν) (w : Y → ℝ≥0∞) (hw : Measurable w) :
    (μ.withDensity (w ∘ q)).map q = c • ν.withDensity w := by
  rw [← withDensity_smul_measure c w]
  have hpres : MeasurePreserving q μ (c • ν) := ⟨hq, hmap⟩
  ext A hA
  rw [Measure.map_apply hq hA, withDensity_apply _ (hq hA), withDensity_apply _ hA,
    ← lintegral_indicator (hq hA) (w ∘ q), ← lintegral_indicator hA w]
  have heq : (q ⁻¹' A).indicator (w ∘ q) = (A.indicator w) ∘ q := by
    funext x
    by_cases hx : q x ∈ A
    · simp [hx, indicator_of_mem]
    · simp [hx, indicator_of_notMem]
  rw [heq]
  exact hpres.lintegral_comp (hw.indicator hA)

section Pullback

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} {q : X → Y} {c : ℝ≥0}

private def pullbackLpFun (h : MeasurePreserving q μ ((c : ℝ≥0∞) • ν))
    (f : Lp ℂ 2 ν) : Lp ℂ 2 μ :=
  ((Lp.memLp f).smul_measure_nnreal.comp_measurePreserving h).toLp ((f : Y → ℂ) ∘ q)

private theorem pullbackLpFun_ae (h : MeasurePreserving q μ ((c : ℝ≥0∞) • ν))
    (f : Lp ℂ 2 ν) : (pullbackLpFun h f : X → ℂ) =ᵐ[μ] (f : Y → ℂ) ∘ q :=
  MemLp.coeFn_toLp _

private def pullbackLpLinear (h : MeasurePreserving q μ ((c : ℝ≥0∞) • ν)) :
    Lp ℂ 2 ν →ₗ[ℂ] Lp ℂ 2 μ where
  toFun := pullbackLpFun h
  map_add' f g := by
    apply Lp.ext
    have hac : (c : ℝ≥0∞) • ν ≪ ν := Measure.smul_absolutelyContinuous
    have he := hac.ae_le (Lp.coeFn_add f g)
    filter_upwards [pullbackLpFun_ae h (f + g), pullbackLpFun_ae h f, pullbackLpFun_ae h g,
      Lp.coeFn_add (pullbackLpFun h f) (pullbackLpFun h g),
      h.quasiMeasurePreserving.ae_eq_comp he] with x ha hf hg hsum hr
    simpa only [ha, hf, hg, hsum, Function.comp_apply, Pi.add_apply] using hr
  map_smul' a f := by
    apply Lp.ext
    have hac : (c : ℝ≥0∞) • ν ≪ ν := Measure.smul_absolutelyContinuous
    have he := hac.ae_le (Lp.coeFn_smul a f)
    filter_upwards [pullbackLpFun_ae h (a • f), pullbackLpFun_ae h f,
      Lp.coeFn_smul a (pullbackLpFun h f), h.quasiMeasurePreserving.ae_eq_comp he]
      with x ha hf hs hr
    simpa only [ha, hf, hs, Function.comp_apply, Pi.smul_apply, RingHom.id_apply] using hr

private theorem norm_pullbackLpFun (h : MeasurePreserving q μ ((c : ℝ≥0∞) • ν))
    (f : Lp ℂ 2 ν) : ‖pullbackLpFun h f‖ = Real.sqrt (c : ℝ) * ‖f‖ := by
  have hmem := (Lp.memLp f).smul_measure_nnreal (c := c)
  have hsq₁ : ‖pullbackLpFun h f‖ ^ 2 = ∫ x, ‖f (q x)‖ ^ 2 ∂μ := by
    rw [← L2.integral_sq_norm (𝕜 := ℂ)]
    apply integral_congr_ae
    filter_upwards [pullbackLpFun_ae h f] with x hx
    rw [hx, Function.comp_apply]
  have hsq₂ : ‖f‖ ^ 2 = ∫ y, ‖f y‖ ^ 2 ∂ν :=
    (L2.integral_sq_norm (𝕜 := ℂ) f).symm
  have hcomp : (∫ x, ‖f (q x)‖ ^ 2 ∂μ) = ∫ y, ‖f y‖ ^ 2 ∂((c : ℝ≥0∞) • ν) := by
    have hm : AEStronglyMeasurable (fun y ↦ ‖f y‖ ^ 2) (μ.map q) := by
      rw [h.map_eq]
      exact hmem.aestronglyMeasurable.norm.pow 2
    rw [← h.map_eq]
    exact (integral_map h.measurable.aemeasurable hm).symm
  have hsq : ‖pullbackLpFun h f‖ ^ 2 = (Real.sqrt (c : ℝ) * ‖f‖) ^ 2 := by
    rw [hsq₁, hcomp, integral_smul_measure, mul_pow, Real.sq_sqrt c.coe_nonneg, hsq₂]
    simp
  exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp hsq

/-- Normalized pullback for a finite positive scalar pushforward of the weighted measure. -/
def normalizedLpPullback (h : MeasurePreserving q μ ((c : ℝ≥0∞) • ν)) (hc : c ≠ 0) :
    Lp ℂ 2 ν →ₗᵢ[ℂ] Lp ℂ 2 μ where
  toLinearMap := (Complex.ofReal (Real.sqrt (c : ℝ))⁻¹) • pullbackLpLinear h
  norm_map' f := by
    change ‖(Complex.ofReal (Real.sqrt (c : ℝ))⁻¹) • pullbackLpFun h f‖ = ‖f‖
    have hroot : 0 < Real.sqrt (c : ℝ) := Real.sqrt_pos.2
      (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hc))
    rw [norm_smul, norm_pullbackLpFun, Complex.norm_real, Real.norm_of_nonneg
      (inv_nonneg.mpr hroot.le), ← mul_assoc, inv_mul_cancel₀ hroot.ne', one_mul]

/-- A representative of the normalized pullback divides by the square root
of the measure pushforward factor. -/
theorem normalizedLpPullback_ae (h : MeasurePreserving q μ ((c : ℝ≥0∞) • ν)) (hc : c ≠ 0)
    (f : Lp ℂ 2 ν) :
    (normalizedLpPullback h hc f : X → ℂ) =ᵐ[μ]
      fun x ↦ (Complex.ofReal (Real.sqrt (c : ℝ))⁻¹) * f (q x) := by
  change ((Complex.ofReal (Real.sqrt (c : ℝ))⁻¹) • pullbackLpFun h f : Lp ℂ 2 μ) =ᵐ[μ] _
  filter_upwards [Lp.coeFn_smul (Complex.ofReal (Real.sqrt (c : ℝ))⁻¹) (pullbackLpFun h f),
    pullbackLpFun_ae h f] with x hs hf
  exact hs.trans (by rw [Pi.smul_apply, hf, Function.comp_apply, smul_eq_mul])

end Pullback

end

end RiemannMasullo
