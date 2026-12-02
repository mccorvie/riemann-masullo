module

public import Mathlib.Analysis.Distribution.TemperateGrowth
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-! # Temperate growth of a measure with a polynomially bounded density

If `μ` has temperate growth and `w` is a measurable function bounded by a polynomial in `‖x‖`,
then `μ.withDensity (ofReal ∘ w)` has temperate growth
(`hasTemperateGrowth_withDensity_ofReal`). Schwartz functions are then in every `Lᵖ` space of the
weighted measure, and `SchwartzMap.toLpCLM` applies to it.
-/

@[expose] public noncomputable section

open MeasureTheory Filter

namespace RiemannMasullo

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]

/-- A measure with temperate growth, weighted by a measurable density bounded by a polynomial in
`‖x‖`, has temperate growth. -/
theorem hasTemperateGrowth_withDensity_ofReal {μ : Measure E} [hμ : μ.HasTemperateGrowth]
    {w : E → ℝ} (hw : Measurable w) {C : ℝ} {k : ℕ} (hbound : ∀ x, w x ≤ C * (1 + ‖x‖) ^ k) :
    (μ.withDensity fun x ↦ ENNReal.ofReal (w x)).HasTemperateGrowth := by
  obtain ⟨n, hn⟩ := hμ.exists_integrable
  refine ⟨⟨n + k, ?_⟩⟩
  have hmeas : Measurable fun x ↦ ENNReal.ofReal (w x) := ENNReal.measurable_ofReal.comp hw
  rw [integrable_withDensity_iff_integrable_smul' hmeas
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine (hn.const_mul |C|).mono' ?_ (Eventually.of_forall fun x ↦ ?_)
  · exact ((ENNReal.measurable_toReal.comp hmeas).smul
      ((measurable_const.add measurable_norm).pow_const _)).aestronglyMeasurable
  · have h1 : 0 < 1 + ‖x‖ := by positivity
    simp only [ENNReal.toReal_ofReal', smul_eq_mul, norm_mul, Real.norm_eq_abs,
      abs_of_nonneg (le_max_right (w x) 0), abs_of_nonneg (Real.rpow_nonneg h1.le _)]
    have hw' : max (w x) 0 ≤ |C| * (1 + ‖x‖) ^ k :=
      max_le ((hbound x).trans (by gcongr; exact le_abs_self C)) (by positivity)
    calc max (w x) 0 * (1 + ‖x‖) ^ (-((n + k : ℕ) : ℝ))
        ≤ |C| * (1 + ‖x‖) ^ k * (1 + ‖x‖) ^ (-((n + k : ℕ) : ℝ)) := by gcongr
      _ = |C| * (1 + ‖x‖) ^ (-(n : ℝ)) := by
        rw [mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add h1]
        congr 2
        push_cast
        ring

end RiemannMasullo
