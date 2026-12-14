module

public import RiemannMasullo.ForMathlib.Analysis.Complex.RectangleInterpolation

/-!
# Parametric rectangle interpolation

Holomorphic dependence on a contour parameter and a characterization of the
rectangle interpolant through its Cauchy remainder.
-/

public section

open Complex Filter MeasureTheory Set
open scoped Topology

namespace RiemannMasullo

/-- A rectangle boundary lies in a closed ball with radius the sum of the coordinate bounds. -/
theorem rectBoundary_norm_le {x₁ x₂ y₁ y₂ : ℝ} (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂)
    {w : ℂ} (hw : w ∈ rectBoundary x₁ x₂ y₁ y₂) :
    ‖w‖ ≤ max |x₁| |x₂| + max |y₁| |y₂| := by
  obtain ⟨hre, him⟩ : w.re ∈ Icc x₁ x₂ ∧ w.im ∈ Icc y₁ y₂ := by
    rcases mem_rectBoundary_iff.mp hw with ⟨hre, he | he⟩ | ⟨him, he | he⟩
    · exact ⟨hre, by rw [he]; exact ⟨le_rfl, hy⟩⟩
    · exact ⟨hre, by rw [he]; exact ⟨hy, le_rfl⟩⟩
    · exact ⟨by rw [he]; exact ⟨le_rfl, hx⟩, him⟩
    · exact ⟨by rw [he]; exact ⟨hx, le_rfl⟩, him⟩
  exact (Complex.norm_le_abs_re_add_abs_im w).trans
    (add_le_add (abs_le_max_abs_abs hre.1 hre.2) (abs_le_max_abs_abs him.1 him.2))

/-- A parametric rectangle integral is holomorphic when its integrand is jointly
continuous on the contour and holomorphic in the parameter at every contour point. -/
theorem differentiableOn_rectangleIntegral_of_continuousOn
    {U : Set ℂ} (hU : IsOpen U) {K : ℂ → ℂ → ℂ}
    {x₁ x₂ y₁ y₂ : ℝ} (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂)
    (hc : ContinuousOn (fun p : ℂ × ℂ ↦ K p.1 p.2) (U ×ˢ rectBoundary x₁ x₂ y₁ y₂))
    (hd : ∀ w ∈ rectBoundary x₁ x₂ y₁ y₂, DifferentiableOn ℂ (fun u ↦ K u w) U) :
    DifferentiableOn ℂ (fun u ↦ rectangleIntegral (K u) ⟨x₁, y₁⟩ ⟨x₂, y₂⟩) U := by
  have hside (γ : ℝ → ℂ) (hγ : Continuous γ) (a b : ℝ) (hab : a ≤ b)
      (hmem : ∀ t ∈ Icc a b, γ t ∈ rectBoundary x₁ x₂ y₁ y₂) :
      DifferentiableOn ℂ (fun u ↦ ∫ t in a..b, K u (γ t)) U := by
    refine differentiableOn_intervalIntegral_of_continuousOn hU (F := fun u t ↦ K u (γ t))
      hab ?_ fun t ht ↦ hd _ (hmem t ht)
    have hm : Continuous (fun p : ℂ × ℝ ↦ (p.1, γ p.2)) :=
      continuous_fst.prodMk (hγ.comp continuous_snd)
    exact hc.comp hm.continuousOn (fun p hp ↦ ⟨hp.1, hmem _ hp.2⟩)
  have h1 := hside (fun x : ℝ ↦ (x : ℂ) + y₁ * I) (by fun_prop) x₁ x₂ hx fun t ht ↦
    mem_rectBoundary_horizontal ht (Or.inl rfl)
  have h2 := hside (fun x : ℝ ↦ (x : ℂ) + y₂ * I) (by fun_prop) x₁ x₂ hx fun t ht ↦
    mem_rectBoundary_horizontal ht (Or.inr rfl)
  have h3 := hside (fun y : ℝ ↦ (x₂ : ℂ) + y * I) (by fun_prop) y₁ y₂ hy fun t ht ↦
    mem_rectBoundary_vertical ht (Or.inr rfl)
  have h4 := hside (fun y : ℝ ↦ (x₁ : ℂ) + y * I) (by fun_prop) y₁ y₂ hy fun t ht ↦
    mem_rectBoundary_vertical ht (Or.inl rfl)
  simp only [rectangleIntegral_mk]
  exact (((h1.sub h2).add (h3.const_mul I)).sub (h4.const_mul I))

/-- On a zero-free contour the normalized Cauchy representation determines the
entire interpolation multiplier uniquely. In particular it evaluates to the divided
difference integral, including at points on the contour. -/
theorem rectInterpolant_eq_contour {Φ θ : ℂ → ℂ} (hΦ : Differentiable ℂ Φ)
    (hθ : Differentiable ℂ θ) {x₁ x₂ y₁ y₂ : ℝ} (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂)
    (hne : ∀ w ∈ rectBoundary x₁ x₂ y₁ y₂, θ w ≠ 0) (u : ℂ) :
    rectInterpolant Φ θ x₁ x₂ y₁ y₂ u =
      (2 * (Real.pi : ℂ) * I)⁻¹ *
        rectangleIntegral (fun w ↦ Φ w * dslope θ w u / θ w) ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ := by
  classical
  let S := rectBoundary x₁ x₂ y₁ y₂
  let c : ℂ := (2 * (Real.pi : ℂ) * I)⁻¹
  let A := rectInterpolant Φ θ x₁ x₂ y₁ y₂
  let R := rectCauchyRemainder Φ θ x₁ x₂ y₁ y₂
  let M (z : ℂ) := c * rectangleIntegral (fun w ↦ Φ w * dslope θ w z / θ w)
    ⟨x₁, y₁⟩ ⟨x₂, y₂⟩
  let E (z : ℂ) := c * rectangleIntegral (fun w ↦ Φ w / (θ w * (w - z)))
    ⟨x₁, y₁⟩ ⟨x₂, y₂⟩
  let J (z : ℂ) := if z ∈ S then (A z - M z) / θ z else E z - R z
  have hA : Differentiable ℂ A := differentiable_rectInterpolant hΦ hθ hx hy hne
  have hR : DifferentiableOn ℂ R Sᶜ := differentiableOn_rectCauchyRemainder hΦ hθ hx hy hne
  have hDs : Continuous (fun p : ℂ × ℂ ↦ dslope θ p.2 p.1) := by
    simpa only [Function.comp_def, Prod.fst_swap, Prod.snd_swap] using
      (continuous_dslope_uncurry hθ).comp continuous_swap
  have hM : Differentiable ℂ M := by
    apply differentiableOn_univ.mp
    apply DifferentiableOn.const_mul
    refine differentiableOn_rectangleIntegral_of_continuousOn isOpen_univ
      (K := fun z w ↦ Φ w * dslope θ w z / θ w) hx hy ?_ fun w _ ↦ ?_
    · exact ((hΦ.continuous.comp continuous_snd).mul hDs).continuousOn.div
        (hθ.continuous.comp continuous_snd).continuousOn (fun p hp ↦ hne _ hp.2)
    · exact (((differentiable_dslope_of_differentiable hθ w).const_mul _).div_const _).differentiableOn
  have hopen : IsOpen Sᶜ := (isClosed_rectBoundary ..).isOpen_compl
  have hE : DifferentiableOn ℂ E Sᶜ := by
    apply DifferentiableOn.const_mul
    refine differentiableOn_rectangleIntegral_of_continuousOn hopen
      (K := fun z w ↦ Φ w / (θ w * (w - z))) hx hy ?_ fun w hw ↦ ?_
    · refine (hΦ.continuous.comp continuous_snd).continuousOn.div
        (((hθ.continuous.comp continuous_snd).mul (continuous_snd.sub continuous_fst)).continuousOn) ?_
      exact fun p hp ↦ mul_ne_zero (hne _ hp.2)
        (sub_ne_zero.mpr fun h ↦ hp.1 (h ▸ hp.2))
    · refine (differentiableOn_const _).div
        ((differentiableOn_const _).mul ((differentiableOn_const _).sub differentiableOn_id)) ?_
      exact fun z hz ↦ mul_ne_zero (hne _ hw) (sub_ne_zero.mpr fun h ↦ hz (h ▸ hw))
  have hOff (z : ℂ) (hz : z ∉ S) : A z - M z = θ z * (E z - R z) := by
    have hn (w : ℂ) (hw : w ∈ S) : w - z ≠ 0 :=
      sub_ne_zero.mpr fun h ↦ hz (h ▸ hw)
    have hcongr : EqOn (fun w ↦ Φ w * dslope θ w z / θ w)
        (fun w ↦ Φ w / (w - z) - θ z * (Φ w / (θ w * (w - z)))) S := by
      intro w hw
      change Φ w * dslope θ w z / θ w = _
      have hwz := hn w hw
      have hzw : z - w ≠ 0 := sub_ne_zero.mpr (sub_ne_zero.mp hwz).symm
      have hθw := hne w hw
      rw [dslope_of_ne _ (sub_ne_zero.mp hzw), slope_def_field]
      field_simp [hwz, hzw, hθw]
      ring
    have h1 : ContinuousOn (fun w ↦ Φ w / (w - z)) S := fun w hw ↦
      (hΦ.continuous.continuousAt.div (continuousAt_id.sub continuousAt_const) (hn w hw)).continuousWithinAt
    have h2 : ContinuousOn (fun w ↦ Φ w / (θ w * (w - z))) S := fun w hw ↦
      (hΦ.continuous.continuousAt.div (hθ.continuous.continuousAt.mul
        (continuousAt_id.sub continuousAt_const)) (mul_ne_zero (hne w hw) (hn w hw))).continuousWithinAt
    rw [show A z = _ from rectInterpolant_eq_of_notMem hΦ hθ hx hy hne hz]
    dsimp only [M, E, c]
    rw [rectangleIntegral_congr_of_eqOn_rectBoundary hx hy hcongr,
      rectangleIntegral_sub_const_mul hx hy h1 h2, rectangleIntegral_div_sub hΦ hx hy hz]
    ring
  have hJ (z : ℂ) : A z - M z = θ z * J z := by
    by_cases hz : z ∈ S
    · change _ = θ z * (if z ∈ S then _ else _)
      rw [ite_eq_left hz, mul_comm, div_mul_cancel₀ _ (hne z hz)]
    · simpa only [J, ite_eq_right hz] using hOff z hz
  have hdJ : Differentiable ℂ J := by
    intro z
    by_cases hz : z ∈ S
    · apply (((hA z).sub (hM z)).div (hθ z) (hne z hz)).congr_of_eventuallyEq
      filter_upwards [hθ.continuous.continuousAt.eventually_ne (hne z hz)] with w hw
      change J w = (A w - M w) / θ w
      exact ((div_eq_iff hw).2 (by rw [mul_comm, ← hJ])).symm
    · apply ((hE.sub hR).differentiableAt (hopen.mem_nhds hz)).congr_of_eventuallyEq
      filter_upwards [hopen.mem_nhds hz] with w hw
      exact ite_eq_right hw
  let B := max |x₁| |x₂| + max |y₁| |y₂|
  have hB (w : ℂ) (hw : w ∈ S) : ‖w‖ ≤ B := rectBoundary_norm_le hx hy hw
  have hS : IsCompact S :=
    (isCompact_closedBall 0 B).of_isClosed_subset (isClosed_rectBoundary ..)
      fun w hw ↦ by simpa only [Metric.mem_closedBall, dist_zero_right] using hB w hw
  obtain ⟨D, hD⟩ := hS.exists_bound_of_continuousOn
    (hΦ.continuous.continuousOn.div hθ.continuous.continuousOn hne)
  let L := x₂ - x₁ + (y₂ - y₁)
  let C := (‖c‖ * (2 * L) + L / Real.pi) * max D 0
  have hC : 0 ≤ C := by
    have hL : 0 ≤ L := add_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)
    positivity
  have hfar (z : ℂ) (hz : B + 1 ≤ ‖z‖) : ‖J z‖ ≤ C / (‖z‖ - B) := by
    have hzS : z ∉ S := fun h ↦ by linarith [hB z h]
    have hK (w : ℂ) (hw : w ∈ S) : ‖Φ w / (θ w * (w - z))‖ ≤ max D 0 / (‖z‖ - B) := by
      rw [← div_div, norm_div]
      have hdist : ‖z‖ - B ≤ ‖w - z‖ := by
        rw [norm_sub_rev]
        linarith [norm_sub_norm_le z w, hB w hw]
      exact div_le_div₀ (by positivity) ((hD w hw).trans (le_max_left _ _)) (by linarith) hdist
    have hEr : ‖E z‖ ≤ ‖c‖ * (2 * L * (max D 0 / (‖z‖ - B))) := by
      change ‖c * rectangleIntegral _ _ _‖ ≤ _
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (norm_rectangleIntegral_le hx hy hK) (norm_nonneg _)
    have hRr : ‖R z‖ ≤ L / Real.pi * (max D 0 / (‖z‖ - B)) := norm_rectCauchyRemainder_le hx hy hK
    rw [show J z = E z - R z from ite_eq_right hzS]
    refine (norm_sub_le _ _).trans ((add_le_add hEr hRr).trans_eq ?_)
    dsimp [C]
    ring
  have hlim : Tendsto J (cocompact ℂ) (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [tendsto_norm_cocompact_atTop.eventually_ge_atTop (B + 1 + C / ε)] with z hz
    have hquot : 0 ≤ C / ε := div_nonneg hC hε.le
    have hzB : B + 1 ≤ ‖z‖ := by linarith
    rw [dist_zero_right]
    apply (hfar z hzB).trans_lt
    apply (div_lt_iff₀ (by linarith)).mpr
    have he : ε * (C / ε) = C := by field_simp
    calc
      C = ε * (C / ε) := he.symm
      _ < ε * (‖z‖ - B) := mul_lt_mul_of_pos_left (by linarith) hε
  have hu := hJ u
  rw [hdJ.apply_eq_of_tendsto_cocompact u hlim, mul_zero, sub_eq_zero] at hu
  exact hu

end RiemannMasullo
