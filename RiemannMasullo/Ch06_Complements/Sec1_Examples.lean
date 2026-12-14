module

public import RiemannMasullo.Ch06_Complements.Sec1
public import RiemannMasullo.ForMathlib.Analysis.Complex.RectangleInterpolation
public import RiemannMasullo.AppB_AnalyticNT.Sec3

/-! # Interpolation on a rectangle with two nodes

In the proof of Theorem 6.1.1.1 the polynomial Q has one factor for each of the two places.
The function h is the holomorphic extension of Hω/G, obtained by dividing QHω by QG,
which has no zeros on the closed rectangle. The positively oriented contour is its boundary.
-/

@[expose] public noncomputable section

open Complex Filter Set Topology

namespace RiemannMasullo

set_option quotPrecheck false

variable {l r a b : ℝ} {z₁ z₂ z : ℂ} {h : ℂ → ℂ}

local notation "K" => (Icc l r ×ℂ Icc a b)
local notation "Ω" => (Ioo l r ×ℂ Ioo a b)
local notation "C" => rectBoundary l r a b
local notation "inset(" δ ")" => (Icc (l + δ) (r - δ) ×ℂ Icc (a + δ) (b - δ))
local notation "P(" u ", " v ")" =>
  rectInterpolant h (fun s ↦ (s - u) * (s - v)) l r a b
local notation "integral(" u ", " v ")" =>
  (2 * (Real.pi : ℂ) * I)⁻¹ *
    rectangleIntegral (fun w ↦ h w / ((w - u) * (w - v))) ⟨l, a⟩ ⟨r, b⟩

private theorem twoNode_boundary_subset (hl : l ≤ r) (ha : a ≤ b) : C ⊆ K := by
  intro w hw
  change w.re ∈ Icc l r ∧ w.im ∈ Icc a b
  rcases mem_rectBoundary_iff.mp hw with ⟨hre, him | him⟩ | ⟨him, hre | hre⟩
  · exact ⟨hre, by rw [him]; exact left_mem_Icc.mpr ha⟩
  · exact ⟨hre, by rw [him]; exact right_mem_Icc.mpr ha⟩
  · exact ⟨by rw [hre]; exact left_mem_Icc.mpr hl, him⟩
  · exact ⟨by rw [hre]; exact right_mem_Icc.mpr hl, him⟩

private theorem twoNode_sub_ne_zero (hz : z ∈ Ω) {w : ℂ} (hw : w ∈ C) : w - z ≠ 0 := by
  rintro hzero
  have hzC : z ∈ C := sub_eq_zero.mp hzero ▸ hw
  rcases mem_rectBoundary_iff.mp hzC with ⟨_, h | h⟩ | ⟨_, h | h⟩
  · exact hz.2.1.ne' h
  · exact hz.2.2.ne h
  · exact hz.1.1.ne' h
  · exact hz.1.2.ne h

private theorem twoNode_continuousOn_cauchyKernel
    (hh : AnalyticOnNhd ℂ h K) (hz : z ∈ Ω) :
    ContinuousOn (fun w ↦ h w / (w - z)) C :=
  (hh.continuousOn.mono
    (twoNode_boundary_subset (hz.1.1.trans hz.1.2).le (hz.2.1.trans hz.2.2).le)).div
    (continuousOn_id.sub continuousOn_const) fun _ hw ↦ twoNode_sub_ne_zero hz hw

/-- Cauchy's formula on the rectangle, using the removable divided slope for the regular part. -/
private theorem twoNode_rectangleIntegral_cauchy (hh : AnalyticOnNhd ℂ h K) (hz : z ∈ Ω) :
    rectangleIntegral (fun w ↦ h w / (w - z)) ⟨l, a⟩ ⟨r, b⟩ =
      2 * (Real.pi : ℂ) * I * h z := by
  have hl := (hz.1.1.trans hz.1.2).le
  have ha := (hz.2.1.trans hz.2.2).le
  have hd := hh.dslope z
  have hzero : rectangleIntegral (dslope h z) ⟨l, a⟩ ⟨r, b⟩ = 0 := by
    rw [rectangleIntegral_mk]
    have hdiff : DifferentiableOn ℂ (dslope h z) (uIcc l r ×ℂ uIcc a b) := by
      simpa only [uIcc_of_le hl, uIcc_of_le ha] using hd.differentiableOn
    simpa only [smul_eq_mul] using
      Complex.integral_boundary_rect_eq_zero_of_differentiableOn (dslope h z)
        (⟨l, a⟩ : ℂ) (⟨r, b⟩ : ℂ) hdiff
  have hinv : ContinuousOn (fun w : ℂ ↦ (w - z)⁻¹) C :=
    (continuousOn_id.sub continuousOn_const).inv₀ fun _ hw ↦ twoNode_sub_ne_zero hz hw
  have hsplit : EqOn (fun w ↦ h w / (w - z))
      (fun w ↦ dslope h z w - (-h z) * (w - z)⁻¹) C := by
    intro w hw
    have hne := twoNode_sub_ne_zero hz hw
    change h w / (w - z) = dslope h z w - (-h z) * (w - z)⁻¹
    rw [dslope_of_ne _ (sub_ne_zero.mp hne), slope_def_field]
    ring
  rw [rectangleIntegral_congr_of_eqOn_rectBoundary hl ha hsplit,
    rectangleIntegral_sub_const_mul hl ha (hd.continuousOn.mono (twoNode_boundary_subset hl ha))
      hinv, hzero, rectangleIntegral_sub_inv (z := ⟨l, a⟩) (w := ⟨r, b⟩) hz]
  ring

/-- Paper: Example 6.1.1.3, p. 285. The first divided difference equals the normalized
boundary integral with one denominator factor for each node. -/
theorem twoNode_dividedDifference_integral (hh : AnalyticOnNhd ℂ h K)
    (h₁ : z₁ ∈ Ω) (h₂ : z₂ ∈ Ω) (hne : z₁ ≠ z₂) :
    (h z₂ - h z₁) / (z₂ - z₁) = integral(z₁, z₂) := by
  have hl := (h₁.1.1.trans h₁.1.2).le
  have ha := (h₁.2.1.trans h₁.2.2).le
  have hsub : EqOn (fun w ↦ h w / (w - z₂) - 1 * (h w / (w - z₁)))
      (fun w ↦ (z₂ - z₁) * (h w / ((w - z₁) * (w - z₂)))) C := by
    intro w hw
    have hne₁ := twoNode_sub_ne_zero h₁ hw
    have hne₂ := twoNode_sub_ne_zero h₂ hw
    field_simp
    ring
  have hd := rectangleIntegral_sub_const_mul hl ha
    (twoNode_continuousOn_cauchyKernel hh h₂) (twoNode_continuousOn_cauchyKernel hh h₁) 1
  rw [rectangleIntegral_congr_of_eqOn_rectBoundary hl ha hsub, rectangleIntegral_const_mul,
    twoNode_rectangleIntegral_cauchy hh h₁, twoNode_rectangleIntegral_cauchy hh h₂,
    one_mul, ← mul_sub] at hd
  apply (div_eq_iff (sub_ne_zero.mpr hne.symm)).2
  calc
    h z₂ - h z₁ = (2 * (Real.pi : ℂ) * I)⁻¹ * ((2 * (Real.pi : ℂ) * I) * (h z₂ - h z₁)) := by
      rw [inv_mul_cancel_left₀]
      simp [Real.pi_ne_zero, I_ne_zero]
    _ = _ := by rw [← hd]; ring

/-- The quadratic divided slope splits the interpolation integral into a Cauchy
kernel and the integral for the linear coefficient. -/
private theorem twoNodeInterpolant_affine (hh : AnalyticOnNhd ℂ h K)
    (h₁ : z₁ ∈ Ω) (h₂ : z₂ ∈ Ω) (s : ℂ) :
    P(z₁, z₂) s = h z₁ + (s - z₁) * integral(z₁, z₂) := by
  have hl := (h₁.1.1.trans h₁.1.2).le
  have ha := (h₁.2.1.trans h₁.2.2).le
  have hdivided (w : ℂ) :
      dslope (fun t ↦ (t - z₁) * (t - z₂)) w s = (w - z₂) + (s - z₁) := by
    by_cases hsw : s = w
    · subst s
      rw [dslope_same]
      have hd₁ := (hasDerivAt_id w).sub_const z₁
      have hd₂ := (hasDerivAt_id w).sub_const z₂
      simpa only [Pi.mul_def, id_eq, one_mul, mul_one] using (hd₁.mul hd₂).deriv
    · rw [dslope_of_ne _ hsw, slope_def_field]
      apply (div_eq_iff (sub_ne_zero.mpr hsw)).2
      ring
  have hsplit : EqOn
      (fun w ↦ h w * dslope (fun t ↦ (t - z₁) * (t - z₂)) w s / ((w - z₁) * (w - z₂)))
      (fun w ↦ h w / (w - z₁) + (s - z₁) * (h w / ((w - z₁) * (w - z₂)))) C := by
    intro w hw
    have hne₁ := twoNode_sub_ne_zero h₁ hw
    have hne₂ := twoNode_sub_ne_zero h₂ hw
    simp only [hdivided]
    field_simp
  have hcont : ContinuousOn (fun w ↦ h w / ((w - z₁) * (w - z₂))) C :=
    (hh.continuousOn.mono (twoNode_boundary_subset hl ha)).div
      (by fun_prop) fun _ hw ↦ mul_ne_zero (twoNode_sub_ne_zero h₁ hw) (twoNode_sub_ne_zero h₂ hw)
  have hboundary := reProdIm_diff_subset_rectBoundary l r a b
  have hπI : 2 * (Real.pi : ℂ) * I ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  rw [rectInterpolant_apply, rectangleIntegral_congr_of_eqOn_rectBoundary hl ha hsplit,
    rectangleIntegral_add (g := fun w ↦ (s - z₁) * (h w / ((w - z₁) * (w - z₂))))
      (z := ⟨l, a⟩) (w := ⟨r, b⟩) hl ha
      ((twoNode_continuousOn_cauchyKernel hh h₁).mono hboundary)
      ((continuousOn_const.mul hcont).mono hboundary),
    rectangleIntegral_const_mul, twoNode_rectangleIntegral_cauchy hh h₁,
    mul_add, inv_mul_cancel_left₀ hπI]
  ring

/-- Paper: Example 6.1.1.3, p. 285. For two distinct nodes the contour interpolant is
the affine polynomial with the displayed divided difference as its linear coefficient.
Deviation: The rectangle and its holomorphic scalar quotient h are explicit inputs, as
in the scalar interpolation step of the section proof. -/
theorem twoNodeInterpolant_distinct (hh : AnalyticOnNhd ℂ h K)
    (h₁ : z₁ ∈ Ω) (h₂ : z₂ ∈ Ω) (hne : z₁ ≠ z₂) (s : ℂ) :
    P(z₁, z₂) s = h z₁ + (s - z₁) * ((h z₂ - h z₁) / (z₂ - z₁)) := by
  rw [twoNodeInterpolant_affine hh h₁ h₂, twoNode_dividedDifference_integral hh h₁ h₂ hne]

/-- Paper: Example 6.1.1.3, p. 285. The interpolant takes the prescribed value at
each of the two distinct nodes. -/
theorem twoNodeInterpolant_values (hh : AnalyticOnNhd ℂ h K)
    (h₁ : z₁ ∈ Ω) (h₂ : z₂ ∈ Ω) (hne : z₁ ≠ z₂) :
    P(z₁, z₂) z₁ = h z₁ ∧ P(z₁, z₂) z₂ = h z₂ := by
  constructor
  · rw [twoNodeInterpolant_distinct hh h₁ h₂ hne, sub_self, zero_mul, add_zero]
  · rw [twoNodeInterpolant_distinct hh h₁ h₂ hne,
      mul_div_cancel₀ _ (sub_ne_zero.mpr hne.symm), add_sub_cancel]

/-- Paper: Example 6.1.1.3, p. 285. The rectangle extends at least δ beyond both
nodes in each coordinate, so each denominator factor has norm at least δ on its boundary. -/
theorem twoNode_boundary_distances {δ : ℝ} (hδ : 0 < δ)
    (h₁ : z₁ ∈ inset(δ)) (h₂ : z₂ ∈ inset(δ)) (w : ℂ) (hw : w ∈ C) :
    δ ≤ ‖w - z₁‖ ∧ δ ≤ ‖w - z₂‖ := by
  have hdist {p : ℂ} (hp : p ∈ inset(δ)) : δ ≤ ‖w - p‖ := by
    rcases mem_rectBoundary_iff.mp hw with ⟨_, hwa | hwb⟩ | ⟨_, hwl | hwr⟩
    · refine le_trans ?_ ((neg_le_abs _).trans (Complex.abs_im_le_norm _))
      rw [sub_im, hwa]
      linarith [hp.2.1]
    · refine le_trans ?_ ((le_abs_self _).trans (Complex.abs_im_le_norm _))
      rw [sub_im, hwb]
      linarith [hp.2.2]
    · refine le_trans ?_ ((neg_le_abs _).trans (Complex.abs_re_le_norm _))
      rw [sub_re, hwl]
      linarith [hp.1.1]
    · refine le_trans ?_ ((le_abs_self _).trans (Complex.abs_re_le_norm _))
      rw [sub_re, hwr]
      linarith [hp.1.2]
  exact ⟨hdist h₁, hdist h₂⟩

/-- Paper: Example 6.1.1.3, p. 285. For a node of multiplicity two the same boundary
integral gives the derivative at the node. -/
theorem twoNode_integral_repeated (hh : AnalyticOnNhd ℂ h K) (hz : z ∈ Ω) :
    integral(z, z) = deriv h z := by
  have hl := (hz.1.1.trans hz.1.2).le
  have ha := (hz.2.1.trans hz.2.2).le
  have hsplit : EqOn (fun w ↦ h w / ((w - z) * (w - z)))
      (fun w ↦ dslope h z w / (w - z) - (-h z) * (w - z) ^ (-2 : ℤ)) C := by
    intro w hw
    have hne := twoNode_sub_ne_zero hz hw
    change h w / ((w - z) * (w - z)) =
      dslope h z w / (w - z) - (-h z) * (w - z) ^ (-2 : ℤ)
    rw [dslope_of_ne _ (sub_ne_zero.mp hne), slope_def_field, zpow_neg, zpow_two]
    field_simp
    ring
  have hker : ContinuousOn (fun w : ℂ ↦ (w - z) ^ (-2 : ℤ)) C :=
    (continuousOn_id.sub continuousOn_const).zpow₀ _
      fun _ hw ↦ Or.inl (twoNode_sub_ne_zero hz hw)
  have hπI : 2 * (Real.pi : ℂ) * I ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  rw [rectangleIntegral_congr_of_eqOn_rectBoundary hl ha hsplit,
    rectangleIntegral_sub_const_mul hl ha (twoNode_continuousOn_cauchyKernel (hh.dslope z) hz) hker,
    rectangleIntegral_sub_zpow_of_ne (z := ⟨l, a⟩) (w := ⟨r, b⟩) hz (by norm_num),
    mul_zero, sub_zero, twoNode_rectangleIntegral_cauchy (hh.dslope z) hz,
    inv_mul_cancel_left₀ hπI, dslope_same]

/-- Paper: Example 6.1.1.3, p. 285. The divided difference is bounded by the perimeter
times the boundary supremum divided by 2πδ², independently of the separation of the nodes.
At coincident nodes the same integral bounds the derivative. -/
theorem twoNode_dividedDifference_bound (hh : AnalyticOnNhd ℂ h K) {δ : ℝ} (hδ : 0 < δ)
    (h₁ : z₁ ∈ inset(δ)) (h₂ : z₂ ∈ inset(δ)) :
    ‖if z₁ = z₂ then deriv h z₁ else (h z₂ - h z₁) / (z₂ - z₁)‖ ≤
      2 * ((r - l) + (b - a)) * (⨆ w : C, ‖h w.val‖) / (2 * Real.pi * δ ^ 2) := by
  have hl : l ≤ r := by linarith [h₁.1.1, h₁.1.2]
  have ha : a ≤ b := by linarith [h₁.2.1, h₁.2.2]
  have hInterior {w : ℂ} (hw : w ∈ inset(δ)) : w ∈ Ω :=
    ⟨⟨by linarith [hw.1.1], by linarith [hw.1.2]⟩,
      ⟨by linarith [hw.2.1], by linarith [hw.2.2]⟩⟩
  have hval : (if z₁ = z₂ then deriv h z₁ else (h z₂ - h z₁) / (z₂ - z₁)) =
      integral(z₁, z₂) := by
    by_cases hne : z₁ = z₂
    · subst z₂
      simpa only [ite_eq_left rfl, ite_true] using (twoNode_integral_repeated hh (hInterior h₁)).symm
    · simpa only [ite_eq_right hne] using
        twoNode_dividedDifference_integral hh (hInterior h₁) (hInterior h₂) hne
  obtain ⟨M, hM⟩ := (isCompact_Icc.reProdIm isCompact_Icc).exists_bound_of_continuousOn
    hh.continuousOn
  have hB : BddAbove (range (fun w : C ↦ ‖h w.val‖)) := by
    refine ⟨M, ?_⟩
    rintro _ ⟨w, rfl⟩
    exact hM _ (twoNode_boundary_subset hl ha w.property)
  have hnorm (w : ℂ) (hw : w ∈ C) :
      ‖h w / ((w - z₁) * (w - z₂))‖ ≤ (⨆ v : C, ‖h v.val‖) / δ ^ 2 := by
    obtain ⟨hd₁, hd₂⟩ := twoNode_boundary_distances hδ h₁ h₂ w hw
    have hden : δ ^ 2 ≤ ‖w - z₁‖ * ‖w - z₂‖ := by
      rw [pow_two]
      exact mul_le_mul hd₁ hd₂ hδ.le (norm_nonneg _)
    rw [norm_div, norm_mul]
    exact (div_le_div_of_nonneg_left (norm_nonneg _) (pow_pos hδ 2) hden).trans
      (div_le_div_of_nonneg_right (le_ciSup hB ⟨w, hw⟩) (sq_nonneg δ))
  rw [hval, norm_mul, norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Complex.norm_I, mul_one, Real.norm_of_nonneg Real.pi_pos.le]
  calc
    _ ≤ (2 * Real.pi)⁻¹ * (2 * ((r - l) + (b - a)) * ((⨆ w : C, ‖h w.val‖) / δ ^ 2)) :=
      mul_le_mul_of_nonneg_left (norm_rectangleIntegral_le hl ha hnorm) (by positivity)
    _ = _ := by
      field_simp [Real.pi_ne_zero, hδ.ne']

/-- Paper: Example 6.1.1.3, p. 285. When both places supply z, the interpolant is the
affine Taylor polynomial at z. -/
theorem twoNodeInterpolant_repeated (hh : AnalyticOnNhd ℂ h K) (hz : z ∈ Ω) (s : ℂ) :
    P(z, z) s = h z + (s - z) * deriv h z := by
  rw [twoNodeInterpolant_affine hh hz hz, twoNode_integral_repeated hh hz]

/-- The repeated-node interpolant is analytic by its affine formula. -/
private theorem twoNodeInterpolant_repeated_analyticAt (hh : AnalyticOnNhd ℂ h K)
    (hz : z ∈ Ω) : AnalyticAt ℂ P(z, z) z := by
  rw [show P(z, z) = (fun s ↦ h z + (s - z) * deriv h z) from
    funext (twoNodeInterpolant_repeated hh hz)]
  fun_prop

/-- Paper: Example 6.1.1.3, p. 285. At a repeated node the difference between the
holomorphic quotient and its interpolant vanishes to order at least two. -/
theorem twoNodeInterpolant_repeated_order (hh : AnalyticOnNhd ℂ h K) (hz : z ∈ Ω) :
    2 ≤ analyticOrderAt (fun s ↦ h s - P(z, z) s) z := by
  have hzK : z ∈ K := ⟨⟨hz.1.1.le, hz.1.2.le⟩, ⟨hz.2.1.le, hz.2.2.le⟩⟩
  have han := hh z hzK
  refine (natCast_le_analyticOrderAt (n := 2)
    (han.fun_sub (twoNodeInterpolant_repeated_analyticAt hh hz))).2 ?_
  refine ⟨dslope (dslope h z) z, (han.dslope z).dslope z, .of_forall ?_⟩
  intro s
  rw [twoNodeInterpolant_repeated hh hz, pow_two, mul_smul, sub_smul_dslope,
    dslope_same, smul_sub, sub_smul_dslope, smul_eq_mul]
  ring

/-- Paper: Example 6.1.1.3, p. 285. The germ Hω − PG equals (h − P)G and extends
holomorphically across the double pole of G.
Deviation: Holomorphy of the meromorphic difference is expressed by an analytic representative
of its punctured germ. -/
theorem twoNodeInterpolant_repeated_remainder
    (H G : ℂ → ℂ) (hh : AnalyticOnNhd ℂ h K) (hz : z ∈ Ω)
    (hG : MeromorphicAt G z) (hord : meromorphicOrderAt G z = -2)
    (hquot : h =ᶠ[𝓝[≠] z] fun s ↦ H s / G s) :
    let P := P(z, z)
    (fun s ↦ H s - P s * G s) =ᶠ[𝓝[≠] z] (fun s ↦ (h s - P s) * G s) ∧
      ∃ R : ℂ → ℂ, AnalyticAt ℂ R z ∧ R =ᶠ[𝓝[≠] z] (fun s ↦ H s - P s * G s) := by
  dsimp only
  have hGne : ∀ᶠ s in 𝓝[≠] z, G s ≠ 0 :=
    (meromorphicOrderAt_ne_top_iff_eventually_ne_zero hG).mp (by rw [hord]; norm_num)
  have hdiff : (fun s ↦ H s - P(z, z) s * G s) =ᶠ[𝓝[≠] z]
      (fun s ↦ (h s - P(z, z) s) * G s) := by
    filter_upwards [hquot, hGne] with s hs hGs
    have hH : h s * G s = H s := (eq_div_iff hGs).mp hs
    rw [← hH, sub_mul]
  refine ⟨hdiff, ?_⟩
  have hzK : z ∈ K := ⟨⟨hz.1.1.le, hz.1.2.le⟩, ⟨hz.2.1.le, hz.2.2.le⟩⟩
  have han := (hh z hzK).fun_sub (twoNodeInterpolant_repeated_analyticAt hh hz)
  obtain ⟨A, hA, hAf⟩ :=
    (natCast_le_analyticOrderAt (n := 2) han).mp (twoNodeInterpolant_repeated_order hh hz)
  obtain ⟨B, hB, -, hBf⟩ :=
    (meromorphicOrderAt_eq_int_iff (n := -2) hG).mp (by exact_mod_cast hord)
  refine ⟨fun s ↦ A s * B s, hA.fun_mul hB, EventuallyEq.trans ?_ hdiff.symm⟩
  filter_upwards [hAf.filter_mono nhdsWithin_le_nhds, hBf, self_mem_nhdsWithin] with s hs hBs hsz
  have hne := sub_ne_zero.mpr (mem_compl_singleton_iff.mp hsz)
  change A s * B s = (h s - P(z, z) s) * G s
  rw [hs, hBs, smul_eq_mul, smul_eq_mul, zpow_neg, zpow_two]
  field_simp

/-- If the punctured difference extends analytically, Cauchy–Goursat gives equal
integrals on sufficiently small circles. -/
private theorem twoNode_residue_eq_of_analytic_difference {f g R : ℂ → ℂ}
    (hg : MeromorphicAt g z) (hR : AnalyticAt ℂ R z)
    (he : R =ᶠ[𝓝[≠] z] fun w ↦ f w - g w) :
    complexResidue g z = complexResidue f z := by
  obtain ⟨δ, hδ, hsmall⟩ :=
    Metric.nhdsWithin_basis_ball.eventually_iff.mp (he.and hg.eventually_continuousAt)
  obtain ⟨ε, hε, hA⟩ := hR.exists_ball_analyticOnNhd
  unfold complexResidue Filter.limUnder
  apply congrArg Filter.lim
  apply Filter.map_congr
  filter_upwards [Ioo_mem_nhdsGT (lt_min hδ hε)] with t ht
  have htδ := ht.2.trans_le (min_le_left δ ε)
  have htε := ht.2.trans_le (min_le_right δ ε)
  have hsphere : Metric.sphere z t ⊆ Metric.ball z δ ∩ {z}ᶜ := by
    intro w hw
    have hd := Metric.mem_sphere.mp hw
    refine ⟨Metric.mem_ball.mpr (hd.trans_lt htδ), mem_compl_singleton_iff.mpr ?_⟩
    rintro rfl
    exact ht.1.ne (by simpa using hd)
  have hgC : ContinuousOn g (Metric.sphere z t) :=
    fun w hw ↦ (hsmall (hsphere hw)).2.continuousWithinAt
  have hRA := hA.mono (Metric.closedBall_subset_ball htε)
  have hRC := hRA.continuousOn.mono Metric.sphere_subset_closedBall
  have hzero : circleIntegral R z t = 0 :=
    Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable ht.1.le countable_empty
      hRA.continuousOn (fun w hw ↦ (hRA w (Metric.ball_subset_closedBall hw.1)).differentiableAt)
  have hint : circleIntegral f z t = circleIntegral g z t := calc
    _ = circleIntegral (fun w ↦ g w + R w) z t := by
      apply circleIntegral.integral_congr ht.1.le
      intro w hw
      change f w = g w + R w
      rw [(hsmall (hsphere hw)).1, add_sub_cancel]
    _ = _ := by
      rw [circleIntegral.integral_add (hgC.circleIntegrable ht.1.le)
        (hRC.circleIntegrable ht.1.le), hzero, add_zero]
  rw [hint]

/-- Paper: Example 6.1.1.3, p. 285. The quadratic polar coefficient of PG equals that
of Hω. Each is the residue after multiplication by s − z. -/
theorem twoNodeInterpolant_repeated_quadraticCoeff
    (H G : ℂ → ℂ) (hh : AnalyticOnNhd ℂ h K) (hz : z ∈ Ω)
    (hG : MeromorphicAt G z) (hord : meromorphicOrderAt G z = -2)
    (hquot : h =ᶠ[𝓝[≠] z] fun s ↦ H s / G s) :
    complexResidue (fun s ↦ (s - z) * (P(z, z) s * G s)) z =
      complexResidue (fun s ↦ (s - z) * H s) z := by
  obtain ⟨R, hR, he⟩ := (twoNodeInterpolant_repeated_remainder H G hh hz hG hord hquot).2
  have hsub : AnalyticAt ℂ (fun s : ℂ ↦ s - z) z := analyticAt_id.sub analyticAt_const
  have hPG := (twoNodeInterpolant_repeated_analyticAt hh hz).meromorphicAt.fun_mul hG
  apply twoNode_residue_eq_of_analytic_difference (hsub.meromorphicAt.fun_mul hPG)
    (hsub.fun_mul hR)
  filter_upwards [he] with s hs
  change (s - z) * R s = (s - z) * H s - (s - z) * (P(z, z) s * G s)
  rw [hs, mul_sub]

/-- Paper: Example 6.1.1.3, p. 285. The simple polar coefficient of PG equals the
residue of Hω. -/
theorem twoNodeInterpolant_repeated_residue
    (H G : ℂ → ℂ) (hh : AnalyticOnNhd ℂ h K) (hz : z ∈ Ω)
    (hG : MeromorphicAt G z) (hord : meromorphicOrderAt G z = -2)
    (hquot : h =ᶠ[𝓝[≠] z] fun s ↦ H s / G s) :
    complexResidue (fun s ↦ P(z, z) s * G s) z = complexResidue H z := by
  obtain ⟨R, hR, he⟩ := (twoNodeInterpolant_repeated_remainder H G hh hz hG hord hquot).2
  exact twoNode_residue_eq_of_analytic_difference
    ((twoNodeInterpolant_repeated_analyticAt hh hz).meromorphicAt.fun_mul hG) hR he

set_option quotPrecheck false in
local notation "nodeProduct" => (fun w : ℂ ↦ (w - z₁) * (w - z₂))

/-- Interpolate the analytic quotient of a pair of cleared meromorphic germs. -/
private theorem interpolate_cleared_pair (H G U V : ℂ → ℂ)
    (hU : AnalyticOnNhd ℂ U K) (hV : AnalyticOnNhd ℂ V K)
    (hUne : ∀ w ∈ K, U w ≠ 0) (hz₁ : z₁ ∈ Ω) (hz₂ : z₂ ∈ Ω)
    (hG : ∀ y ∈ Ω, G =ᶠ[𝓝[≠] y] fun w ↦ U w / nodeProduct w)
    (hH : ∀ y ∈ Ω, H =ᶠ[𝓝[≠] y] fun w ↦ V w / nodeProduct w) :
    let h := fun w ↦ V w / U w
    AnalyticOnNhd ℂ h K ∧
      (∀ y ∈ Ω, h =ᶠ[𝓝[≠] y] fun w ↦ H w / G w) ∧
      (∀ s, rectInterpolant h nodeProduct l r a b s = h z₁ + (s - z₁) *
        (if z₁ = z₂ then deriv h z₁ else (h z₂ - h z₁) / (z₂ - z₁))) ∧
      (z₁ = z₂ → MeromorphicAt G z₁ ∧ meromorphicOrderAt G z₁ = -2) := by
  intro h
  have hh : AnalyticOnNhd ℂ h K := hV.div hU hUne
  refine ⟨hh, ?_, ?_, ?_⟩
  · intro y hy
    have hne (z : ℂ) : ∀ᶠ w in 𝓝[≠] y, w ≠ z := by
      by_cases heq : y = z
      · subst z
        exact self_mem_nhdsWithin
      · exact (eventually_ne_nhds heq).filter_mono nhdsWithin_le_nhds
    filter_upwards [hH y hy, hG y hy, hne z₁, hne z₂] with w hHw hGw hw₁ hw₂
    rw [hHw, hGw]
    have hq := mul_ne_zero (sub_ne_zero.mpr hw₁) (sub_ne_zero.mpr hw₂)
    simp [h, div_div_div_cancel_right₀ hq]
  · intro s
    by_cases heq : z₁ = z₂
    · subst z₂
      simpa using twoNodeInterpolant_repeated hh hz₁ s
    · simpa [heq] using twoNodeInterpolant_distinct hh hz₁ hz₂ heq s
  · rintro rfl
    have hzK : z₁ ∈ K := ⟨⟨hz₁.1.1.le, hz₁.1.2.le⟩, ⟨hz₁.2.1.le, hz₁.2.2.le⟩⟩
    let q : ℂ → ℂ := (fun w : ℂ ↦ w - z₁) ^ 2
    have hq : MeromorphicAt q z₁ := (analyticAt_id.sub analyticAt_const).meromorphicAt.pow 2
    have hg : G =ᶠ[𝓝[≠] z₁] U / q := by
      filter_upwards [hG z₁ hz₁] with w hw
      simpa only [Pi.div_apply, q, Pi.pow_apply, pow_two, Pi.mul_apply] using hw
    refine ⟨((hU z₁ hzK).meromorphicAt.div hq).congr hg.symm, ?_⟩
    rw [meromorphicOrderAt_congr hg, meromorphicOrderAt_div (hU z₁ hzK).meromorphicAt hq,
      (hU z₁ hzK).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr (hUne z₁ hzK)]
    simp [q]

section MellinComponent

open Function IsDedekindDomain NumberField
open scoped NNReal

variable {F : Type*} [Field F] [NumberField F] {S : Finset (HeightOneSpectrum (𝓞 F))}
variable (τ : ℝ≥0ˣ →ₜ* SIdeleQuotient F S) (hτ : RightInverse τ (sIdeleQuotientNorm F S))

local notation "unitGroup" => ((v : S) →
  (Submonoid.ofClass (HeightOneSpectrum.adicCompletionIntegers F v.val)).units)

local notation "lift(" ω ")" => (existsUnique_sLocalNormSectionCharacter τ hτ (ω)).exists.choose
local notation "classNorm" => continuousSIdeleQuotientNorm F S

/-- Paper: Example 6.1.1.3, p. 285. Take a two-node rectangle on one candidate level,
the character component of the matching datum on its left chart, and the product
of the local cutoff transforms.
The analytic representatives of QG and QHω give the quotient at both nodes.
Deviation: The hypotheses on U and V are the cleared germs from the proof on p. 281. -/
theorem twoNodeInterpolant_clearedData
    (level : OpenSubgroup unitGroup) (ω : sLocalRelativeCharacterLevel (F := F) (S := S) level)
    (data : sLocalZetaMatching (F := F) (S := S) lift(ω.val))
    (g : (v : InfinitePlace F) → SchwartzBruhat (Multiplicative v.Completion)) (U V : ℂ → ℂ)
    (_left : r < 1) (_sameLevel : z₁.re = z₂.re)
    (_nodes : ∀ w ∈ K, sLocalArchimedeanPoleMultiplicity (F := F) (S := S) lift(ω.val) w =
      (if w = z₁ then 1 else 0) + (if w = z₂ then 1 else 0))
    (hU : AnalyticOnNhd ℂ U K) (hV : AnalyticOnNhd ℂ V K)
    (hUne : ∀ w ∈ K, U w ≠ 0) (hz₁ : z₁ ∈ Ω) (hz₂ : z₂ ∈ Ω) :
    let c : ℂ → QuasiCharacter (SIdeleQuotient F S) :=
      quasiCharacterNormTwist (G := SIdeleQuotient F S) (sIdeleQuotientNorm F S) (classNorm).continuous
        ((⟨Circle.coeHom, continuous_subtype_val⟩ : Circle →ₜ* ℂ).comp lift(ω.val))
    let bω : SchwartzBergman (Iio (1 : ℝ)) := data.val.2
    let H (s : ℂ) := (∏ v : S, (finiteLocalEulerFactor v.val (sLocalFiniteRestriction v (c s)))⁻¹) *
      sLocalRhoFactor (F := F) (S := S) (c s) * bω.val s
    let G (s : ℂ) := ∏ v : InfinitePlace F,
      infiniteLocalIdelicZFunction (F := F) v (g v) (sLocalInfiniteRestriction (F := F) (S := S) v (c s))
    (∀ y ∈ Ω, G =ᶠ[𝓝[≠] y] fun w ↦ U w / nodeProduct w) →
    (∀ y ∈ Ω, H =ᶠ[𝓝[≠] y] fun w ↦ V w / nodeProduct w) →
    let h := fun w ↦ V w / U w
    AnalyticOnNhd ℂ h K ∧
      (∀ y ∈ Ω, h =ᶠ[𝓝[≠] y] fun w ↦ H w / G w) ∧
      (∀ s, rectInterpolant h nodeProduct l r a b s = h z₁ + (s - z₁) *
        (if z₁ = z₂ then deriv h z₁ else (h z₂ - h z₁) / (z₂ - z₁))) ∧
      (z₁ = z₂ → MeromorphicAt G z₁ ∧ meromorphicOrderAt G z₁ = -2) := by
  intro c bω H G hG hH
  exact interpolate_cleared_pair H G U V hU hV hUne hz₁ hz₂ hG hH

end MellinComponent

end RiemannMasullo
