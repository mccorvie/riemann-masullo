module

public import RiemannMasullo.Ch12_TraceGeometric.Sec4_WeightedProjectionDefectLimit
public import RiemannMasullo.ForMathlib.Analysis.SpecialFunctions.MaskedTranslateEnergyBounds

/-!
# An explicit bound for the projection defect along cofinal profiles

`tendsto_hilbertTrace_projectionDefect_of_columnRowBounds_floor`
(`Sec4_CofinalProfileDefectLimit.lean`) proves that the projection defect `tr ((J P - J) L A)`
tends to zero along a filter, for one family of rapidly decreasing column kernels `H j`. To sum
the defects over infinitely many angular types (#7354) one needs a bound that is uniform in the
kernels. This file states that limit in bounded form, at one stage: if
`‖H j t‖ ≤ D j (1 + |t|)^{-K₀}` with `K₀ = ⌈s⌉ + 4 ⌈s/2⌉ + 8`, then

`‖tr ((J P - J) L A)‖ ≤ Σⱼ (κ D j √C_r ((M + T) / (-a) + 1 / √N) +
  2 √(C_e C_r π (1 + a²)^{s/2} e^{-T}))`

for a constant `κ` that depends only on `s`
(`norm_hilbertTrace_projectionDefect_le_of_columnRowBounds_floor`). The six regions, the
hypotheses and the estimates are those of the limit lemma; the constants of the energies are those
of `MaskedTranslateEnergyBounds.lean`.
-/

public noncomputable section

open Filter Function MeasureTheory Set
open scoped BigOperators InnerProductSpace Topology

namespace RiemannMasullo

section DefectBoundExplicit

/-- The partition of the centres used for the projection defect along cofinal profiles:
`(-∞, c₀)`, `[c₀, c₁]`, `(c₁, c₂]`, `(c₂, c₃]`, `(c₃, c₄]` and `(c₄, ∞)`. -/
private def floorRegionExplicit (c₀ c₁ c₂ c₃ c₄ : ℝ) : Fin 6 → Set ℝ :=
  ![Iio c₀, Icc c₀ c₁, Ioc c₁ c₂, Ioc c₂ c₃, Ioc c₃ c₄, Ioi c₄]

private theorem floorRegionExplicit_apply (c₀ c₁ c₂ c₃ c₄ : ℝ) :
    floorRegionExplicit c₀ c₁ c₂ c₃ c₄ 0 = Iio c₀ ∧
      floorRegionExplicit c₀ c₁ c₂ c₃ c₄ 1 = Icc c₀ c₁ ∧
      floorRegionExplicit c₀ c₁ c₂ c₃ c₄ 2 = Ioc c₁ c₂ ∧
      floorRegionExplicit c₀ c₁ c₂ c₃ c₄ 3 = Ioc c₂ c₃ ∧
      floorRegionExplicit c₀ c₁ c₂ c₃ c₄ 4 = Ioc c₃ c₄ ∧
      floorRegionExplicit c₀ c₁ c₂ c₃ c₄ 5 = Ioi c₄ :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem measurableSet_floorRegionExplicit (c₀ c₁ c₂ c₃ c₄ : ℝ) (r : Fin 6) :
    MeasurableSet (floorRegionExplicit c₀ c₁ c₂ c₃ c₄ r) := by
  fin_cases r
  · exact measurableSet_Iio
  · exact measurableSet_Icc
  · exact measurableSet_Ioc
  · exact measurableSet_Ioc
  · exact measurableSet_Ioc
  · exact measurableSet_Ioi

private theorem sum_indicator_floorRegionExplicit {c₀ c₁ c₂ c₃ c₄ : ℝ} (h₀₁ : c₀ ≤ c₁)
    (h₁₂ : c₁ ≤ c₂) (h₂₃ : c₂ ≤ c₃) (h₃₄ : c₃ ≤ c₄) (u : ℝ) :
    ∑ r, (floorRegionExplicit c₀ c₁ c₂ c₃ c₄ r).indicator (fun _ ↦ (1 : ℂ)) u = 1 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, floorRegionExplicit, Matrix.cons_val_zero,
    Matrix.cons_val_succ, indicator_apply, mem_Iio, mem_Icc, mem_Ioc, mem_Ioi, add_zero]
  rcases lt_or_ge u c₀ with h0 | h0
  · have e1 : ¬ c₀ ≤ u := not_le.mpr h0
    have e2 : ¬ c₁ < u := not_lt.mpr (by linarith)
    have e3 : ¬ c₂ < u := not_lt.mpr (by linarith)
    have e4 : ¬ c₃ < u := not_lt.mpr (by linarith)
    have e5 : ¬ c₄ < u := not_lt.mpr (by linarith)
    simp [h0, e1, e2, e3, e4, e5]
  have e0 : ¬ u < c₀ := not_lt.mpr h0
  rcases le_or_gt u c₁ with h1 | h1
  · have e2 : ¬ c₁ < u := not_lt.mpr h1
    have e3 : ¬ c₂ < u := not_lt.mpr (by linarith)
    have e4 : ¬ c₃ < u := not_lt.mpr (by linarith)
    have e5 : ¬ c₄ < u := not_lt.mpr (by linarith)
    simp [h0, h1, e0, e2, e3, e4, e5]
  have e1 : ¬ u ≤ c₁ := not_le.mpr h1
  rcases le_or_gt u c₂ with h2 | h2
  · have e3 : ¬ c₂ < u := not_lt.mpr h2
    have e4 : ¬ c₃ < u := not_lt.mpr (by linarith)
    have e5 : ¬ c₄ < u := not_lt.mpr (by linarith)
    simp [h0, h1, h2, e0, e1, e3, e4, e5]
  have e2 : ¬ u ≤ c₂ := not_le.mpr h2
  rcases le_or_gt u c₃ with h3 | h3
  · have e4 : ¬ c₃ < u := not_lt.mpr h3
    have e5 : ¬ c₄ < u := not_lt.mpr (by linarith)
    simp [h0, h1, h2, h3, e0, e1, e2, e4, e5]
  have e3 : ¬ u ≤ c₃ := not_le.mpr h3
  rcases le_or_gt u c₄ with h4 | h4
  · have e5 : ¬ c₄ < u := not_lt.mpr h4
    simp [h0, h1, h2, h3, h4, e0, e1, e2, e3, e5]
  have e4 : ¬ u ≤ c₄ := not_le.mpr h4
  simp [h0, h1, h2, h3, h4, e0, e1, e2, e3, e4]

/-- From a bound `X Y ≤ c D² R x` on a product of nonnegative integrals,
`√X √Y ≤ √c D √R √x`. -/
private theorem sqrt_mul_sqrt_le_of_mul_le_explicit {X Y c D R x : ℝ} (hX : 0 ≤ X)
    (hc : 0 ≤ c) (hD : 0 ≤ D) (hR : 0 ≤ R) (h : X * Y ≤ c * D ^ 2 * R * x) :
    √X * √Y ≤ √c * D * √R * √x := by
  rw [← Real.sqrt_mul hX]
  calc √(X * Y) ≤ √(c * D ^ 2 * R * x) := Real.sqrt_le_sqrt h
    _ = √c * D * √R * √x := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_mul hc,
        Real.sqrt_sq hD]

/-- Rows bounded by `C_r (1 + u²)^{-(s+2)/2}` are integrable when continuous. -/
private theorem integrable_of_le_rowBound_explicit {s : ℝ} (hs : 0 ≤ s) (Cr : ℝ) (f : ℝ → ℝ)
    (hf : Continuous f) (hf0 : ∀ u, 0 ≤ f u)
    (hfle : ∀ u, f u ≤ Cr * (1 + u ^ 2) ^ (-(s + 2) / 2)) : Integrable f := by
  refine ((integrable_inv_one_add_sq).const_mul (max Cr 0)).mono' hf.aestronglyMeasurable
    (Eventually.of_forall fun u ↦ ?_)
  rw [Real.norm_of_nonneg (hf0 u)]
  have h1 : (1 + u ^ 2) ^ (-(s + 2) / 2) ≤ (1 + u ^ 2)⁻¹ := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by nlinarith [sq_nonneg u]) (by linarith)
  calc f u ≤ Cr * (1 + u ^ 2) ^ (-(s + 2) / 2) := hfle u
    _ ≤ max Cr 0 * (1 + u ^ 2) ^ (-(s + 2) / 2) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    _ ≤ max Cr 0 * (1 + u ^ 2)⁻¹ := mul_le_mul_of_nonneg_left h1 (le_max_right _ _)

/-- The window `[a - M, a + T]` above the frequency floor, in bounded form. -/
private theorem window_bound_explicit {s : ℝ} (hs : 0 ≤ s) {H : ℝ → ℂ} {D K₀ : ℝ}
    (hD : 0 ≤ D) (hK : s + 2 ≤ K₀) (hH : ∀ t, ‖H t‖ ≤ D * (1 + |t|) ^ (-K₀))
    {a T M Cr : ℝ} (hM : 0 ≤ M) (hTM : M + 1 ≤ T) (hTa : 2 * T < -a) (hCr : 0 ≤ Cr)
    {m : ℝ → ℂ} (hm : ∀ t, ‖m t‖ ≤ 1) {cf rf : ℝ → ℝ}
    (hcf : ∀ u, 0 ≤ cf u ∧
      cf u ≤ ∫ t, (1 + t ^ 2) ^ (s / 2) * ‖m t‖ ^ 2 * ‖H (t - u)‖ ^ 2)
    (hrf : ∀ u, 0 ≤ rf u ∧ rf u ≤ Cr * (1 + u ^ 2) ^ (-(s + 2) / 2)) :
    √(∫ u in Icc (a - M) (a + T), cf u) * √(∫ u in Icc (a - M) (a + T), rf u) ≤
      √(4 * 16 ^ (s / 2) * (2 ^ (s / 2) * Real.pi)) * (D * √Cr) * ((M + T) / -a) := by
  have ha0 : a < 0 := by linarith
  have hprod := setIntegral_mul_setIntegral_le_floorWindow hs (col := cf) (row := rf)
    (C₁ := 2 ^ (s / 2) * Real.pi * D ^ 2 * 1 ^ 2) (by positivity) hCr hM (by linarith)
    (by linarith) hTa measurableSet_Icc subset_rfl
    (fun u _ ↦ ⟨(hcf u).1, (hcf u).2.trans
      (integral_weight_mul_sq_norm_mul_sq_norm_translate_le_of_decay hs hK hH hm u)⟩)
    (fun u _ ↦ hrf u)
  have hX0 : 0 ≤ ∫ u in Icc (a - M) (a + T), cf u :=
    setIntegral_nonneg measurableSet_Icc fun u _ ↦ (hcf u).1
  have h := sqrt_mul_sqrt_le_of_mul_le_explicit (c := 4 * 16 ^ (s / 2) * (2 ^ (s / 2) * Real.pi))
    (x := ((M + T) / a) ^ 2) hX0 (by positivity) hD hCr (hprod.trans_eq (by ring))
  rw [Real.sqrt_sq_eq_abs, abs_div, abs_of_nonneg (show (0 : ℝ) ≤ M + T by linarith),
    abs_of_neg ha0] at h
  exact h.trans_eq (by ring)

/-- The lower end of the plateau, `(a + T, max (a + T) (-N/2)]`, in bounded form. -/
private theorem lowerPlateau_bound_explicit {s : ℝ} (hs : 0 ≤ s) {H : ℝ → ℂ} {D K₀ : ℝ}
    (hD : 0 ≤ D) (hK : s + 4 ≤ K₀) (hH : ∀ t, ‖H t‖ ≤ D * (1 + |t|) ^ (-K₀))
    {N a T M Cr Ce : ℝ} (hN : 20 ≤ N) (haN : -N ≤ a) (hTM : M + 1 ≤ T) (hM : 0 ≤ M)
    (hCr : 0 ≤ Cr) (hCe : 0 ≤ Ce) {m : ℝ → ℂ} (hm : ∀ t, ‖m t‖ ≤ 1)
    (hm1 : ∀ t, |t| ≤ N - 1 → m t = 1) {cf rf : ℝ → ℝ} (hcfc : Continuous cf)
    (hcf0 : ∀ u, 0 ≤ cf u)
    (hplat : ∀ u, a + T ≤ u → u ≤ N - √N →
      cf u ≤ 2 * (∫ t, (1 + t ^ 2) ^ (s / 2) * ‖1 - m t‖ ^ 2 * ‖H (t - u)‖ ^ 2) +
        Ce * Real.exp (-(u - a)) * (1 + a ^ 2) ^ (s / 2))
    (hrf : ∀ u, 0 ≤ rf u ∧ rf u ≤ Cr * (1 + u ^ 2) ^ (-(s + 2) / 2)) :
    √(∫ u in Ioc (a + T) (max (a + T) (-(N / 2))), cf u) *
        √(∫ u in Ioc (a + T) (max (a + T) (-(N / 2))), rf u) ≤
      √2 * (√(8 * Real.pi * 4 ^ (s / 2) * (4 * 2 ^ (s / 2) * Real.pi)) * (D * √Cr) * (√N)⁻¹) +
        √(Ce * (Cr * Real.pi) * ((1 + a ^ 2) ^ (s / 2) * Real.exp (-T))) := by
  have hN0 : 0 < N := by linarith
  have hsq : √N ≤ N / 4 := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  set S := Ioc (a + T) (max (a + T) (-(N / 2))) with hS_def
  have hS2 : S ⊆ Icc (-N + 1) (-(N / 2)) := by
    intro u hu
    have hu' : a + T < u ∧ u ≤ max (a + T) (-(N / 2)) := hu
    refine ⟨by linarith [hu'.1], ?_⟩
    rcases le_max_iff.mp hu'.2 with h | h
    · exact absurd h (not_le.mpr hu'.1)
    · exact h
  have hS2' : S ⊆ Icc (a + T) (N - √N) := fun u hu ↦
    ⟨(show a + T < u ∧ u ≤ max (a + T) (-(N / 2)) from hu).1.le,
      by linarith [(hS2 hu).2]⟩
  refine sqrt_setIntegral_mul_sqrt_setIntegral_le_add_floorCorrection hs hCe hCr
    measurableSet_Ioc hS2' (fun u hu ↦ (hS2' hu).1) hcfc
    (E := fun u ↦ ∫ t, (1 + t ^ 2) ^ (s / 2) * ‖1 - m t‖ ^ 2 * ‖H (t - u)‖ ^ 2)
    (fun u hu ↦ ⟨hcf0 u, hplat u (hS2' hu).1 (hS2' hu).2⟩)
    (fun u _ ↦ integral_nonneg fun t ↦ by positivity) (fun u _ ↦ hrf u) fun f _ hf ↦ ?_
  have hprod := setIntegral_mul_setIntegral_le_lowerPlateau hs (col := f) (row := rf)
    (C₂ := 4 * 2 ^ (s / 2) * Real.pi * D ^ 2) (by positivity) hCr (by linarith)
    measurableSet_Ioc hS2
    (fun u hu ↦ ⟨(hf u hu).1, (hf u hu).2.trans
      (integral_weight_mul_sq_norm_one_sub_mask_le_of_decay hs (K := 2) (by norm_num)
        (by linarith) hH hm hm1
        (abs_le.mpr ⟨by linarith [(hS2 hu).1], by linarith [(hS2 hu).2]⟩))⟩)
    (fun u _ ↦ hrf u)
  have hf0 : 0 ≤ ∫ u in S, f u := setIntegral_nonneg measurableSet_Ioc fun u hu ↦ (hf u hu).1
  have h := sqrt_mul_sqrt_le_of_mul_le_explicit
    (c := 8 * Real.pi * 4 ^ (s / 2) * (4 * 2 ^ (s / 2) * Real.pi)) hf0 (by positivity) hD hCr
    (x := N⁻¹) (hprod.trans_eq (by ring))
  rw [Real.sqrt_inv] at h
  exact h.trans_eq (by ring)

/-- The plateau `(max (a + T) (-N/2), N - √N]`, in bounded form. -/
private theorem plateau_bound_explicit {s : ℝ} (hs : 0 ≤ s) {H : ℝ → ℂ} {D K₀ : ℝ}
    (hD : 0 ≤ D) (hK : s + 2 * (2 * (⌈s / 2⌉₊ : ℝ) + 3) + 2 ≤ K₀)
    (hH : ∀ t, ‖H t‖ ≤ D * (1 + |t|) ^ (-K₀))
    {N a T Cr Ce : ℝ} (hN : 20 ≤ N) (hCr : 0 ≤ Cr) (hCe : 0 ≤ Ce) {m : ℝ → ℂ}
    (hm : ∀ t, ‖m t‖ ≤ 1) (hm1 : ∀ t, |t| ≤ N - 1 → m t = 1) {cf rf : ℝ → ℝ}
    (hcfc : Continuous cf) (hcf0 : ∀ u, 0 ≤ cf u)
    (hplat : ∀ u, a + T ≤ u → u ≤ N - √N →
      cf u ≤ 2 * (∫ t, (1 + t ^ 2) ^ (s / 2) * ‖1 - m t‖ ^ 2 * ‖H (t - u)‖ ^ 2) +
        Ce * Real.exp (-(u - a)) * (1 + a ^ 2) ^ (s / 2))
    (hrf : ∀ u, 0 ≤ rf u ∧ rf u ≤ Cr * (1 + u ^ 2) ^ (-(s + 2) / 2)) :
    √(∫ u in Ioc (max (a + T) (-(N / 2))) (N - √N), cf u) *
        √(∫ u in Ioc (max (a + T) (-(N / 2))) (N - √N), rf u) ≤
      √2 * (√(8 * 2 ^ ⌈s / 2⌉₊ * (4 * 2 ^ (s / 2) * Real.pi)) * (D * √Cr) * (√N)⁻¹) +
        √(Ce * (Cr * Real.pi) * ((1 + a ^ 2) ^ (s / 2) * Real.exp (-T))) := by
  have hN0 : 0 < N := by linarith
  have hsN1 : 1 ≤ √N := by
    rw [show (1 : ℝ) = √1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt (by linarith)
  have hk₀ : s / 2 ≤ (⌈s / 2⌉₊ : ℝ) := Nat.le_ceil _
  have hk₀0 : (0 : ℝ) ≤ ⌈s / 2⌉₊ := Nat.cast_nonneg _
  set S := Ioc (max (a + T) (-(N / 2))) (N - √N) with hS_def
  have hS3 : S ⊆ Icc (-(N / 2)) (N - √N) := fun u hu ↦
    ⟨(le_max_right _ _).trans (show max (a + T) (-(N / 2)) < u ∧ u ≤ N - √N from hu).1.le,
      (show max (a + T) (-(N / 2)) < u ∧ u ≤ N - √N from hu).2⟩
  have hS3a : S ⊆ Ici (a + T) := fun u hu ↦
    (le_max_left _ _).trans (show max (a + T) (-(N / 2)) < u ∧ u ≤ N - √N from hu).1.le
  refine sqrt_setIntegral_mul_sqrt_setIntegral_le_add_floorCorrection hs hCe hCr
    measurableSet_Ioc hS3 hS3a hcfc
    (E := fun u ↦ ∫ t, (1 + t ^ 2) ^ (s / 2) * ‖1 - m t‖ ^ 2 * ‖H (t - u)‖ ^ 2)
    (fun u hu ↦ ⟨hcf0 u, hplat u (hS3a hu) (hS3 hu).2⟩)
    (fun u _ ↦ integral_nonneg fun t ↦ by positivity) (fun u _ ↦ hrf u) fun f _ hf ↦ ?_
  have hprod := setIntegral_mul_setIntegral_le_plateauRegion hs (col := f) (row := rf)
    (C₂ := 4 * 2 ^ (s / 2) * Real.pi * D ^ 2) (M := -1) hk₀ (by positivity) hCr
    (by rw [abs_neg, abs_one]; linarith) measurableSet_Ioc
    (fun u hu ↦ ⟨by linarith [(hS3 hu).1], (hS3 hu).2⟩)
    (fun u hu ↦ ⟨(hf u hu).1, (hf u hu).2.trans
      (integral_weight_mul_sq_norm_one_sub_mask_le_of_decay hs
        (K := ((2 * (2 * ⌈s / 2⌉₊ + 3) : ℕ) : ℝ)) (by positivity) (by push_cast; linarith) hH
        hm hm1 (abs_le.mpr ⟨by linarith [(hS3 hu).1], by linarith [(hS3 hu).2]⟩))⟩)
    (fun u _ ↦ ⟨(hrf u).1, (hrf u).2.trans (mul_le_of_le_one_right hCr
      (Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith) (by linarith)))⟩)
  have hf0 : 0 ≤ ∫ u in S, f u := setIntegral_nonneg measurableSet_Ioc fun u hu ↦ (hf u hu).1
  have h := sqrt_mul_sqrt_le_of_mul_le_explicit
    (c := 8 * 2 ^ ⌈s / 2⌉₊ * (4 * 2 ^ (s / 2) * Real.pi)) hf0 (by positivity) hD hCr
    (x := N⁻¹) (hprod.trans_eq (by ring))
  rw [Real.sqrt_inv] at h
  exact h.trans_eq (by ring)

/-- The edge of the mask, `(N - √N, N + √N]`, in bounded form. -/
private theorem edge_bound_explicit {s : ℝ} (hs : 0 ≤ s) {H : ℝ → ℂ} {D K₀ : ℝ}
    (hD : 0 ≤ D) (hK : s + 2 ≤ K₀) (hH : ∀ t, ‖H t‖ ≤ D * (1 + |t|) ^ (-K₀))
    {N Cr : ℝ} (hN : 20 ≤ N) (hCr : 0 ≤ Cr) {m : ℝ → ℂ} (hm : ∀ t, ‖m t‖ ≤ 1) {cf rf : ℝ → ℝ}
    (hcf : ∀ u, 0 ≤ cf u ∧
      cf u ≤ ∫ t, (1 + t ^ 2) ^ (s / 2) * ‖m t‖ ^ 2 * ‖H (t - u)‖ ^ 2)
    (hrf : ∀ u, 0 ≤ rf u ∧ rf u ≤ Cr * (1 + u ^ 2) ^ (-(s + 2) / 2)) :
    √(∫ u in Ioc (N - √N) (N + √N), cf u) * √(∫ u in Ioc (N - √N) (N + √N), rf u) ≤
      √(16 * 16 ^ (s / 2) * (2 ^ (s / 2) * Real.pi)) * (D * √Cr) * (√N)⁻¹ := by
  have hN0 : 0 < N := by linarith
  have hprod := setIntegral_mul_setIntegral_le_edgeRegion hs (col := cf) (row := rf)
    (C₁ := 2 ^ (s / 2) * Real.pi * D ^ 2 * 1 ^ 2) (by positivity) hCr (by linarith)
    measurableSet_Ioc (fun u hu ↦ ⟨(show N - √N < u ∧ u ≤ N + √N from hu).1.le,
      (show N - √N < u ∧ u ≤ N + √N from hu).2⟩)
    (fun u _ ↦ ⟨(hcf u).1, (hcf u).2.trans
      (integral_weight_mul_sq_norm_mul_sq_norm_translate_le_of_decay hs hK hH hm u)⟩)
    (fun u _ ↦ hrf u)
  have hX0 : 0 ≤ ∫ u in Ioc (N - √N) (N + √N), cf u :=
    setIntegral_nonneg measurableSet_Ioc fun u _ ↦ (hcf u).1
  have h := sqrt_mul_sqrt_le_of_mul_le_explicit
    (c := 16 * 16 ^ (s / 2) * (2 ^ (s / 2) * Real.pi)) hX0 (by positivity) hD hCr
    (x := N⁻¹) (hprod.trans_eq (by ring))
  rw [Real.sqrt_inv] at h
  exact h.trans_eq (by ring)

/-- Above the mask, `(N + √N, ∞)`, in bounded form. -/
private theorem upper_bound_explicit {s : ℝ} (hs : 0 ≤ s) {H : ℝ → ℂ} {D K₀ : ℝ}
    (hD : 0 ≤ D) (hK : 6 ≤ K₀) (hH : ∀ t, ‖H t‖ ≤ D * (1 + |t|) ^ (-K₀))
    {N Cr : ℝ} (hN : 20 ≤ N) (hCr : 0 ≤ Cr) {m : ℝ → ℂ} (hm : ∀ t, ‖m t‖ ≤ 1)
    (hm0 : ∀ t, N < |t| → m t = 0) {cf rf : ℝ → ℝ}
    (hcf : ∀ u, 0 ≤ cf u ∧
      cf u ≤ ∫ t, (1 + t ^ 2) ^ (s / 2) * ‖m t‖ ^ 2 * ‖H (t - u)‖ ^ 2)
    (hrf : ∀ u, 0 ≤ rf u ∧ rf u ≤ Cr * (1 + u ^ 2) ^ (-(s + 2) / 2)) :
    √(∫ u in Ioi (N + √N), cf u) * √(∫ u in Ioi (N + √N), rf u) ≤
      √(Real.pi ^ 2 * 2) * (D * √Cr) * (√N)⁻¹ := by
  have hN0 : 0 < N := by linarith
  have hprod := setIntegral_mul_setIntegral_le_upperRegion hs (col := cf) (row := rf)
    (C₃ := 2 * D ^ 2) (by positivity) hCr (by linarith) measurableSet_Ioi
    (fun u hu ↦ le_of_lt (show N + √N < u from hu))
    (fun u hu ↦ ⟨(hcf u).1, (hcf u).2.trans
      (integral_weight_mul_sq_norm_mask_le_of_le_abs_of_decay hs (K := ((6 : ℕ) : ℝ))
        (by norm_num) (by push_cast; linarith) hH hN0.le hm hm0
        ((by linarith [Real.sqrt_nonneg N, (show N + √N < u from hu)] : N ≤ u).trans
          (le_abs_self u)))⟩)
    (fun u _ ↦ hrf u)
  have hX0 : 0 ≤ ∫ u in Ioi (N + √N), cf u :=
    setIntegral_nonneg measurableSet_Ioi fun u _ ↦ (hcf u).1
  have h := sqrt_mul_sqrt_le_of_mul_le_explicit (c := Real.pi ^ 2 * 2) hX0 (by positivity) hD
    hCr (x := N⁻¹) (hprod.trans_eq (by ring))
  rw [Real.sqrt_inv] at h
  exact h.trans_eq (by ring)

/-- The six region bounds add up to the bound of
`norm_hilbertTrace_projectionDefect_le_of_columnRowBounds_floor`. -/
private theorem six_regions_le_explicit {x₁ x₂ x₃ x₄ x₅ q₁ q₂ q₃ q₄ q₅ X r₁ r₂ c : ℝ}
    (hq₁ : 0 ≤ q₁) (hq₂ : 0 ≤ q₂) (hq₃ : 0 ≤ q₃) (hq₄ : 0 ≤ q₄) (hq₅ : 0 ≤ q₅) (hX : 0 ≤ X)
    (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (h₁ : x₁ ≤ q₁ * X * r₁) (h₂ : x₂ ≤ √2 * (q₂ * X * r₂) + c)
    (h₃ : x₃ ≤ √2 * (q₃ * X * r₂) + c) (h₄ : x₄ ≤ q₄ * X * r₂) (h₅ : x₅ ≤ q₅ * X * r₂) :
    0 + x₁ + x₂ + x₃ + x₄ + x₅ ≤ (q₁ + √2 * q₂ + √2 * q₃ + q₄ + q₅) * X * (r₁ + r₂) + 2 * c := by
  have hs2 : 0 ≤ √2 := Real.sqrt_nonneg 2
  have e₁ : q₁ * X * r₁ ≤ (q₁ + √2 * q₂ + √2 * q₃ + q₄ + q₅) * X * r₁ := by
    gcongr
    nlinarith [mul_nonneg hs2 hq₂, mul_nonneg hs2 hq₃]
  have e₂ : (√2 * q₂ + √2 * q₃ + q₄ + q₅) * X * r₂ ≤
      (q₁ + √2 * q₂ + √2 * q₃ + q₄ + q₅) * X * r₂ := by
    gcongr
    linarith
  nlinarith [e₁, e₂]

/-- Paper: Theorem 12.4.1.1, Step III, pp. 517–519.
The bounded form of `tendsto_hilbertTrace_projectionDefect_of_columnRowBounds_floor`. There is
`κ ≥ 0`, depending only on `s`, with the following property. Let `J` be injective, `P`
idempotent, `R = 1 - P`, and let the nuclear `A` factor as `∑ⱼ Xⱼ Yⱼ` through `L²(ℝ)` with
continuous column and row vectors `col j u`, `row j u` of the analysis operators of `(R L Xⱼ)*`
and `Yⱼ J R`. Let `0 ≤ M`, `20 ≤ N`, `-N ≤ a`, `M + 1 ≤ T` and `2 T < -a`, and let the mask `m`
satisfy `‖m‖ ≤ 1`, `m = 0` off `[-N, N]` and `m = 1` on `[-N + 1, N - 1]`. Suppose that the columns
are bounded by the masked energies `E_in(u)` of rapidly decreasing kernels `H j` everywhere and by
`2 E_out(u) + C_e e^{-(u - a)} (1 + a²)^{s/2}` on `[a + T, N - √N]`, and that the rows satisfy
`‖row j u‖² ≤ C_r (1 + u²)^{-(s+2)/2}` and vanish for `u < a - M`. If
`‖H j t‖ ≤ D j (1 + |t|)^{-(⌈s⌉ + 4 ⌈s/2⌉ + 8)}` for all `t`, then
`‖tr ((J P - J) L A)‖ ≤ Σⱼ (κ D j √C_r' ((M + T) / (-a) + 1 / √N) +
2 √(C_e C_r' π (1 + a²)^{s/2} e^{-T}))`, where `C_r' = max C_r 0`.
Reconstruction: this is the estimate inside the limit lemma, with its constants kept; the paper
gives no bound of the projection defect (its route has none), and summing the defects over the
angular types of a general test needs one that is uniform in the kernels. -/
theorem norm_hilbertTrace_projectionDefect_le_of_columnRowBounds_floor
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] {s : ℝ} (hs : 0 ≤ s) :
    ∃ κ : ℝ, 0 ≤ κ ∧ ∀ {n : ℕ} (H : Fin n → ℝ → ℂ),
      (∀ j, ∀ K : ℕ, ∃ C, ∀ t, ‖H j t‖ ≤ C * (1 + |t|) ^ (-(K : ℝ))) →
      ∀ D : Fin n → ℝ,
      (∀ j t, ‖H j t‖ ≤ D j * (1 + |t|) ^ (-((⌈s⌉₊ + 4 * ⌈s / 2⌉₊ + 8 : ℕ) : ℝ))) →
      ∀ {N a T M : ℝ}, 0 ≤ M → 20 ≤ N → -N ≤ a → M + 1 ≤ T → 2 * T < -a →
      ∀ m : ℝ → ℂ, (∀ t, ‖m t‖ ≤ 1) → (∀ t, N < |t| → m t = 0) →
      (∀ t, |t| ≤ N - 1 → m t = 1) →
      ∀ (Cr Ce : ℝ), 0 ≤ Ce →
      ∀ (J : E →L[ℂ] F) (Lm : F →L[ℂ] E) (P : E →L[ℂ] E) (A : nuclearEndomorphisms F)
        (X : Fin n → Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] F)
        (Y : Fin n → F →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) (col row : Fin n → ℝ → E),
      Function.Injective J → P * P = P → A.val = ∑ j, (X j).comp (Y j) →
      (∀ j f, ((((1 : E →L[ℂ] E) - P).comp (Lm.comp (X j))).adjoint f : ℝ → ℂ)
        =ᵐ[volume] fun u ↦ ⟪col j u, f⟫_ℂ) →
      (∀ j f, (((Y j).comp (J.comp ((1 : E →L[ℂ] E) - P))) f : ℝ → ℂ)
        =ᵐ[volume] fun u ↦ ⟪row j u, f⟫_ℂ) →
      (∀ j, Continuous (col j) ∧ Continuous (row j)) →
      (∀ j u, ‖col j u‖ ^ 2 ≤ ∫ t, (1 + t ^ 2) ^ (s / 2) * ‖m t‖ ^ 2 * ‖H j (t - u)‖ ^ 2) →
      (∀ j u, a + T ≤ u → u ≤ N - √N →
        ‖col j u‖ ^ 2 ≤ 2 * (∫ t, (1 + t ^ 2) ^ (s / 2) * ‖1 - m t‖ ^ 2 * ‖H j (t - u)‖ ^ 2) +
          Ce * Real.exp (-(u - a)) * (1 + a ^ 2) ^ (s / 2)) →
      (∀ j u, ‖row j u‖ ^ 2 ≤ Cr * (1 + u ^ 2) ^ (-(s + 2) / 2)) →
      (∀ j u, u < a - M → row j u = 0) →
      ‖hilbertTrace ⟨(J.comp P - J).comp Lm * A.val, mul_mem_nuclearEndomorphisms_left _ A⟩‖ ≤
        ∑ j, (κ * D j * √(max Cr 0) * ((M + T) / -a + (√N)⁻¹) +
          2 * √(Ce * (max Cr 0 * Real.pi) * ((1 + a ^ 2) ^ (s / 2) * Real.exp (-T)))) := by
  refine ⟨√(4 * 16 ^ (s / 2) * (2 ^ (s / 2) * Real.pi)) +
    √2 * √(8 * Real.pi * 4 ^ (s / 2) * (4 * 2 ^ (s / 2) * Real.pi)) +
    √2 * √(8 * 2 ^ ⌈s / 2⌉₊ * (4 * 2 ^ (s / 2) * Real.pi)) +
    √(16 * 16 ^ (s / 2) * (2 ^ (s / 2) * Real.pi)) + √(Real.pi ^ 2 * 2), by positivity, ?_⟩
  intro n H hH D hD N a T M hM hN haN hTM hTa m hm hm0 hm1 Cr Ce hCe J Lm P A X Y col row
    hJ hP hA hcol hrow hcont hin hplat hrowle hrow0
  have hK₀ : s + 2 * (2 * (⌈s / 2⌉₊ : ℝ) + 3) + 2 ≤ ((⌈s⌉₊ + 4 * ⌈s / 2⌉₊ + 8 : ℕ) : ℝ) := by
    have := Nat.le_ceil s
    push_cast
    linarith
  have hk₀0 : (0 : ℝ) ≤ ⌈s / 2⌉₊ := Nat.cast_nonneg _
  have hCr' : 0 ≤ max Cr 0 := le_max_right _ _
  have hD0 (j : Fin n) : 0 ≤ D j := by
    have h := hD j 0
    simp only [abs_zero, add_zero, Real.one_rpow, mul_one] at h
    exact (norm_nonneg _).trans h
  have hN0 : 0 < N := by linarith
  have hsq : √N ≤ N / 4 := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  have h₀₁ : a - M ≤ a + T := by linarith
  have h₁₂ : a + T ≤ max (a + T) (-(N / 2)) := le_max_left _ _
  have h₂₃ : max (a + T) (-(N / 2)) ≤ N - √N := max_le (by linarith) (by linarith)
  have h₃₄ : N - √N ≤ N + √N := by linarith [Real.sqrt_nonneg N]
  let S := floorRegionExplicit (a - M) (a + T) (max (a + T) (-(N / 2))) (N - √N) (N + √N)
  have hBound := norm_hilbertTrace_projectionDefect_le_sum_regions J hJ Lm P hP A X Y hA S
    (measurableSet_floorRegionExplicit _ _ _ _ _)
    (sum_indicator_floorRegionExplicit h₀₁ h₁₂ h₂₃ h₃₄)
    col row hcol hrow
    (fun j r ↦ by
      obtain ⟨Aj, -, hAj⟩ := exists_integrable_and_integral_le_of_le_maskedEnergy hs (hH j)
      exact (hAj N hN0.le m hm hm0 (fun u ↦ ‖col j u‖ ^ 2)
        ((hcont j).1.norm.pow 2).aestronglyMeasurable (fun u ↦ by positivity)
        (hin j)).1.integrableOn)
    (fun j r ↦ (integrable_of_le_rowBound_explicit hs Cr (fun u ↦ ‖row j u‖ ^ 2)
      ((hcont j).2.norm.pow 2) (fun u ↦ by positivity) (hrowle j)).integrableOn)
  refine hBound.trans (Finset.sum_le_sum fun j _ ↦ ?_)
  obtain ⟨e₀, e₁, e₂, e₃, e₄, e₅⟩ := floorRegionExplicit_apply (a - M) (a + T)
    (max (a + T) (-(N / 2))) (N - √N) (N + √N)
  simp only [Fin.sum_univ_six, S, e₀, e₁, e₂, e₃, e₄, e₅]
  have hrf (u : ℝ) : 0 ≤ ‖row j u‖ ^ 2 ∧ ‖row j u‖ ^ 2 ≤ max Cr 0 * (1 + u ^ 2) ^ (-(s + 2) / 2) :=
    ⟨by positivity, (hrowle j u).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))⟩
  have hcf (u : ℝ) : 0 ≤ ‖col j u‖ ^ 2 ∧
      ‖col j u‖ ^ 2 ≤ ∫ t, (1 + t ^ 2) ^ (s / 2) * ‖m t‖ ^ 2 * ‖H j (t - u)‖ ^ 2 :=
    ⟨by positivity, hin j u⟩
  have hcfc : Continuous fun u ↦ ‖col j u‖ ^ 2 := (hcont j).1.norm.pow 2
  have h0 : √(∫ u in Iio (a - M), ‖col j u‖ ^ 2) * √(∫ u in Iio (a - M), ‖row j u‖ ^ 2) = 0 := by
    have h : ∫ u in Iio (a - M), ‖row j u‖ ^ 2 = ∫ _ in Iio (a - M), (0 : ℝ) := by
      refine setIntegral_congr_fun measurableSet_Iio fun u hu ↦ ?_
      simp only [hrow0 j u hu, norm_zero]
      norm_num
    rw [h, integral_zero, Real.sqrt_zero, mul_zero]
  rw [h0]
  refine (six_regions_le_explicit (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) (mul_nonneg (hD0 j) (Real.sqrt_nonneg _))
    (div_nonneg (by linarith) (by linarith)) (inv_nonneg.mpr (Real.sqrt_nonneg _))
    (window_bound_explicit hs (hD0 j) (by linarith) (hD j) hM hTM hTa hCr' hm hcf hrf)
    (lowerPlateau_bound_explicit hs (hD0 j) (by linarith) (hD j) hN haN hTM hM hCr' hCe hm hm1
      hcfc (fun u ↦ by positivity) (hplat j) hrf)
    (plateau_bound_explicit hs (hD0 j) hK₀ (hD j) hN hCr' hCe hm hm1 hcfc
      (fun u ↦ by positivity) (hplat j) hrf)
    (edge_bound_explicit hs (hD0 j) (by linarith) (hD j) hN hCr' hm hcf hrf)
    (upper_bound_explicit hs (hD0 j) (by linarith) (hD j) hN hCr' hm hm0 hcf hrf)).trans_eq
    (by ring)

end DefectBoundExplicit

end RiemannMasullo
