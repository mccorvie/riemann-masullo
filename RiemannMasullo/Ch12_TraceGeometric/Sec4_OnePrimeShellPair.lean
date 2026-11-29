module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp

/-! # Paired rows for the one-prime lower cutoff -/

@[expose] public noncomputable section

open Set MeasureTheory

namespace RiemannMasullo

/-- The additive cosine row after subtraction of its mean on the boundary cell
with lower endpoint a. In the one-prime model a is the reciprocal of the prime. -/
def onePrimeCenteredCosine (a u t : ℝ) : ℝ :=
  Real.cos (2 * Real.pi * u * t) -
    (1 - a)⁻¹ * ∫ y in a..1, Real.cos (2 * Real.pi * u * y)

private theorem onePrimeShellPair_removeConstant (a w c : ℝ) (F : ℝ → ℂ)
    (hF : Continuous F) (hmean : (∫ t in a..1, F t) = 0) :
    (∫ t in a..1, (Real.cos (w * t) - c) • F t) =
      ∫ t in a..1, Real.cos (w * t) • F t := by
  have hcos : Continuous (fun t : ℝ ↦ Real.cos (w * t)) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have hleft : IntervalIntegrable (fun t : ℝ ↦ Real.cos (w * t) • F t) volume a 1 :=
    (hcos.smul hF).intervalIntegrable a 1
  have hright : IntervalIntegrable (fun t : ℝ ↦ c • F t) volume a 1 :=
    ((show Continuous (fun _ : ℝ ↦ c) from continuous_const).smul hF).intervalIntegrable a 1
  simp only [sub_smul]
  rw [intervalIntegral.integral_sub hleft hright,
    intervalIntegral.integral_smul, hmean, smul_zero, sub_zero]

private theorem onePrimeShellPair_quadratic (a w B : ℝ) (ha₀ : 0 ≤ a) (ha : a ≤ 1)
    (hw : 0 ≤ w) (hB : 0 ≤ B) (F : ℝ → ℂ) (hF : Continuous F)
    (hmean : (∫ t in a..1, F t) = 0)
    (hbound : ∀ t ∈ Icc a 1, ‖F t‖ ≤ B) :
    ‖∫ t in a..1, Real.cos (w * t) • F t‖ ≤ w ^ 2 * B := by
  rw [← onePrimeShellPair_removeConstant a w 1 F hF hmean]
  calc
    _ ≤ (w ^ 2 * B) * |1 - a| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro t ht
      have ht' := uIoc_subset_uIcc ht
      rw [uIcc_of_le ha] at ht'
      have ht₀ := ha₀.trans ht'.1
      have hsq := pow_le_pow_left₀ (mul_nonneg hw ht₀)
        (mul_le_of_le_one_right hw ht'.2) 2
      have hcos : ‖Real.cos (w * t) - 1‖ ≤ w ^ 2 := by
        rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr (Real.cos_le_one _))]
        linarith [Real.one_sub_sq_div_two_le_cos (x := w * t), sq_nonneg w]
      rw [norm_smul]
      exact mul_le_mul hcos (hbound t ht') (norm_nonneg _) (sq_nonneg _)
    _ ≤ w ^ 2 * B := by
      rw [abs_of_nonneg (sub_nonneg.mpr ha)]
      exact mul_le_of_le_one_right (mul_nonneg (sq_nonneg _) hB) (by linarith)

private theorem onePrimeShellPair_inverse (a w B : ℝ) (ha₀ : 0 ≤ a) (ha : a ≤ 1)
    (hw : 0 < w) (hB : 0 ≤ B) (F : ℝ → ℂ) (hF : ContDiff ℝ 1 F)
    (hbound : ∀ t ∈ Icc a 1, ‖F t‖ ≤ B ∧ ‖deriv F t‖ ≤ B) :
    ‖∫ t in a..1, Real.cos (w * t) • F t‖ ≤ 3 * B / w := by
  let G (t : ℝ) := w⁻¹ * Real.sin (w * t)
  have hG (t : ℝ) : HasDerivAt G (Real.cos (w * t)) t := by
    have ht : HasDerivAt (fun x : ℝ ↦ w * x) w t := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul w
    convert (ht.sin).const_mul w⁻¹ using 1
    field_simp [hw.ne']
  have hnormG (t : ℝ) : ‖G t‖ ≤ w⁻¹ := by
    dsimp only [G]
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hw.le),
      Real.norm_eq_abs]
    exact mul_le_of_le_one_right (inv_nonneg.mpr hw.le) (Real.abs_sin_le_one _)
  have hcos : Continuous (fun t : ℝ ↦ Real.cos (w * t)) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have hparts := intervalIntegral.integral_smul_deriv_eq_deriv_smul
    (fun t _ ↦ hG t) (fun t _ ↦ (hF.differentiable (by simp) t).hasDerivAt)
    (hcos.intervalIntegrable a 1) (hF.continuous_deriv_one.intervalIntegrable a 1)
  have hrewrite :
      (∫ t in a..1, Real.cos (w * t) • F t) =
        G 1 • F 1 - G a • F a - ∫ t in a..1, G t • deriv F t := by
    rw [hparts]
    abel
  have hends (t : ℝ) (ht : t ∈ Icc a 1) : ‖G t • F t‖ ≤ w⁻¹ * B := by
    rw [norm_smul]
    exact mul_le_mul (hnormG t) (hbound t ht).1 (norm_nonneg _) (inv_nonneg.mpr hw.le)
  have hint : ‖∫ t in a..1, G t • deriv F t‖ ≤ w⁻¹ * B := by
    calc
      _ ≤ (w⁻¹ * B) * |1 - a| := by
        apply intervalIntegral.norm_integral_le_of_norm_le_const
        intro t ht
        have ht' := uIoc_subset_uIcc ht
        rw [uIcc_of_le ha] at ht'
        rw [norm_smul]
        exact mul_le_mul (hnormG t) (hbound t ht').2 (norm_nonneg _) (inv_nonneg.mpr hw.le)
      _ ≤ w⁻¹ * B := by
        rw [abs_of_nonneg (sub_nonneg.mpr ha)]
        exact mul_le_of_le_one_right (mul_nonneg (inv_nonneg.mpr hw.le) hB) (by linarith)
  rw [hrewrite]
  calc
    _ ≤ ‖G 1 • F 1 - G a • F a‖ + ‖∫ t in a..1, G t • deriv F t‖ := norm_sub_le _ _
    _ ≤ (‖G 1 • F 1‖ + ‖G a • F a‖) + ‖∫ t in a..1, G t • deriv F t‖ :=
      add_le_add (norm_sub_le _ _) le_rfl
    _ ≤ (w⁻¹ * B + w⁻¹ * B) + w⁻¹ * B :=
      add_le_add (add_le_add (hends 1 ⟨ha, le_rfl⟩) (hends a ⟨le_rfl, ha⟩)) hint
    _ = 3 * B / w := by rw [div_eq_mul_inv]; ring

/-- Paper: Theorem 12.4.1.1, p. 517. In the one-prime shell calculation, the
pairing against a centered cosine row grows at most quadratically at zero and
decays at least inversely at infinity. The derivative and value bounds on the
second row are both used in the integration by parts.
Deviation: The interval is allowed to have any lower endpoint in [0, 1]. -/
theorem onePrimeShellPair_norm_le (a u B : ℝ) (ha₀ : 0 ≤ a) (ha : a ≤ 1)
    (hu : 0 < u) (hB : 0 ≤ B) (F : ℝ → ℂ) (hF : ContDiff ℝ 1 F)
    (hmean : (∫ t in a..1, F t) = 0)
    (hbound : ∀ t ∈ Icc a 1, ‖F t‖ ≤ B ∧ ‖deriv F t‖ ≤ B) :
    ‖∫ t in a..1, onePrimeCenteredCosine a u t • F t‖ ≤
      ((2 * Real.pi) ^ 2 + 3 / (2 * Real.pi)) * B * min (u ^ 2) u⁻¹ := by
  change ‖∫ t in a..1, (Real.cos (2 * Real.pi * u * t) -
    (1 - a)⁻¹ * ∫ y in a..1, Real.cos (2 * Real.pi * u * y)) • F t‖ ≤ _
  rw [onePrimeShellPair_removeConstant a (2 * Real.pi * u) _ F hF.continuous hmean]
  have hπ : 0 < 2 * Real.pi := by positivity
  rcases le_total (u ^ 2) u⁻¹ with h | h
  · rw [min_eq_left h]
    refine (onePrimeShellPair_quadratic a _ B ha₀ ha (mul_nonneg hπ.le hu.le)
      hB F hF.continuous hmean (fun t ht ↦ (hbound t ht).1)).trans ?_
    calc
      (2 * Real.pi * u) ^ 2 * B = (2 * Real.pi) ^ 2 * B * u ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hB) (sq_nonneg _)
  · rw [min_eq_right h]
    refine (onePrimeShellPair_inverse a _ B ha₀ ha (mul_pos hπ hu) hB F hF hbound).trans ?_
    have hsplit : 3 * B / (2 * Real.pi * u) = (3 / (2 * Real.pi)) * B * u⁻¹ := by
      field_simp [hπ.ne', hu.ne']
    rw [hsplit]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (sq_nonneg _)) hB)
      (inv_nonneg.mpr hu.le)

end RiemannMasullo
