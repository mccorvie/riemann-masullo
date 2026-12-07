module

public import RiemannMasullo.Ch12_TraceGeometric.Sec5_WidthCurveCells
public import RiemannMasullo.Ch10_TraceSpectral.Sec4b_ProjectedKernels

/-! # Orbital kernel response of the unresolved width component

Test the two actual Haar kernels on the same symbolic column before orbital
smoothing or diagonal integration. The column is spectral at the wider width
and has geometric image at the narrower width.
-/

public noncomputable section
open MeasureTheory NumberField
open scoped NNReal NumberField.AdeleRing
namespace RiemannMasullo.Chapter12

set_option quotPrecheck false
attribute [local instance] instIdeleClassMeasurableSpaceSec1 instIdeleClassBorelSpaceSec1
  instIdeleClassT2Sec1 instIdeleClassLocallyCompactSec1 instIdeleClassSecondCountableSec1
  instIdeleClassHaarMeasureSec1
variable {F : Type*} [Field F] [NumberField F]
local notation "C𝔽" => IdeleClassGroup (𝓞 F) F
local notation "μ𝔽" => ideleClassTamagawaMeasure F
local notation "G(" h ")" => globalThetaSobolev F (1/2) (neg_le_self h) (by norm_num : (0:ℝ) ≤ 3)
local notation "C(" h ", " φ ")" => hardySobolevTestAction μ𝔽 (continuousIdeleClassNorm F)
  _ _ 3 (neg_le_self h) (by norm_num) φ
local notation "tensor(" h ", " φ ")" =>
  stripTestAction_spectralProjection_has_projectiveKernel (F := F) (1/2) h (by norm_num : (0:ℝ) ≤ 3) φ
local notation "specK(" h ", " φ ")" => globalStripSpectralKernel (F := F) (1/2) h
  (by norm_num : (1:ℝ) < 3) φ (tensor(h, φ))
local notation "geomK(" h ", " φ ")" => globalStripGeometricKernel (F := F) (1/2) h
  (by norm_num : (1:ℝ) < 3) φ (tensor(h, φ))

/-- On the entire unresolved column, the wider spectral Haar kernel and
the narrower geometric Haar kernel give the same function almost everywhere.
Each integral uses the wider representative of the very same input. -/
theorem widthResidual_spectral_eq_geometric_response {β γ : ℝ} (hβ : 0 ≤ β) (h : β ≤ γ)
    (φ : BruhatCompactSupport C𝔽) (x : G(hβ.trans h)ᗮ) :
    let J := stripWidthObservation (F := F) hβ h (by norm_num : (0:ℝ) ≤ 3)
    let e := J.ker.starProjection x
    let W := globalStripSpectralKernel (F := F) (1/2) (hβ.trans h) (by norm_num : (1:ℝ) < 3)
      φ (tensor(hβ.trans h, φ))
    let N := globalStripGeometricKernel (F := F) (1/2) hβ (by norm_num : (1:ℝ) < 3)
      φ (tensor(hβ, φ))
    ∀ᵐ z ∂μ𝔽, Integrable (fun y ↦ W (z,y) * e.val y) μ𝔽 ∧
      Integrable (fun y ↦ N (z,y) * e.val y) μ𝔽 ∧
      (∫ y, W (z,y) * e.val y ∂μ𝔽) = ∫ y, N (z,y) * e.val y ∂μ𝔽 := by
  intro J e W N
  let inc := stripWidthInclusion (F := F) (s := 3) hβ h
  have hzero : J e = 0 := J.ker.starProjection_apply_mem x
  rw [stripWidthObservation_apply] at hzero
  have he : inc e.val ∈ G(hβ) := (Submodule.Quotient.mk_eq_zero _).mp hzero
  have hw := spectralStripKernel_apply (F := F) (1/2) (hβ.trans h)
    (by norm_num : (1:ℝ) < 3) φ (tensor(hβ.trans h, φ)) e.val
  have hfix := spectralProjection_apply_of_mem (F := F) (1/2) (hβ.trans h)
    (by norm_num : (0:ℝ) ≤ 3) e.property
  have hn := geometricStripKernel_apply (F := F) (1/2) hβ (by norm_num : (1:ℝ) < 3)
    φ (by norm_num) (tensor(hβ, φ)) (inc e.val) he
  have hv := widthInclusion_haar_ae hβ h (by norm_num : (0:ℝ) ≤ 3) e.val
  have ha := widthInclusion_haar_ae hβ h (by norm_num : (0:ℝ) ≤ 3) (C(hβ.trans h, φ) e.val)
  rw [widthInclusion_testAction hβ h (by norm_num : (0:ℝ) ≤ 3) φ] at ha
  filter_upwards [hw, hn, ha] with z hz₁ hz₂ hz
  have hrow : (fun y ↦ N (z,y) * inc e.val y) =ᵐ[μ𝔽] fun y ↦ N (z,y) * e.val y :=
    hv.mono fun y hy ↦ congrArg (N (z,y) * ·) hy
  have hwval : (C(hβ.trans h, φ) (spectralProjection (F := F) (1/2) (hβ.trans h)
      (by norm_num : (0:ℝ) ≤ 3) e.val)) z = ∫ y, W (z,y) * e.val y ∂μ𝔽 := hz₁.2
  rw [hfix] at hwval
  exact ⟨hz₁.1, hz₂.1.congr hrow,
    hwval.symm.trans (hz.symm.trans (hz₂.2.2.trans (integral_congr_ae hrow)))⟩

set_option maxHeartbeats 650000 in
/-- For any wider source, including a lifted curve cell, the difference of
the two geometric Haar kernels acts by one narrower geometric projection
of the wider spectral input, followed by ordinary narrow convolution. -/
theorem width_geometricKernel_difference_apply {β γ : ℝ} (hβ : 0 ≤ β) (h : β < γ)
    (φ : BruhatCompactSupport C𝔽)
    (u : CompactIntervalSobolev μ𝔽 (logIdeleClassNorm F) (-γ) γ 3) :
    let inc := stripWidthInclusion (F := F) (s := 3) hβ h.le
    let v := inc ((G(hβ.trans h.le))ᗮ.starProjection u)
    let k (z y : C𝔽) := (geomK(hβ, φ)) (z,y) - (geomK(hβ.trans h.le, φ)) (z,y)
    ∀ᵐ z ∂μ𝔽, Integrable (fun y ↦ k z y * u y) μ𝔽 ∧
      (∫ y, k z y * u y ∂μ𝔽) = C(hβ, φ) ((G(hβ)).starProjection v) z := by
  intro inc v k
  let W := G(hβ.trans h.le)
  let N := G(hβ)
  let Q := Wᗮ.starProjection
  have hkill : Nᗮ.starProjection (inc (W.starProjection u)) = 0 :=
    Submodule.starProjection_orthogonal_apply_eq_zero
      (stripWidthInclusion_mem_globalTheta hβ h (by norm_num) (W.starProjection_apply_mem u))
  have hv : Nᗮ.starProjection v = Nᗮ.starProjection (inc u) := by
    change Nᗮ.starProjection (inc (Wᗮ.starProjection u)) = _
    rw [W.starProjection_orthogonal_val, map_sub, map_sub, hkill, sub_zero]
  have hdiff : v - Nᗮ.starProjection (inc u) = N.starProjection v := by
    rw [← hv, N.starProjection_orthogonal_val, sub_sub_cancel]
  have ha := widthInclusion_haar_ae hβ h.le (by norm_num : (0:ℝ) ≤ 3)
    (C(hβ.trans h.le, φ) (Q u))
  rw [widthInclusion_testAction hβ h.le (by norm_num : (0:ℝ) ≤ 3) φ] at ha
  have hi := widthInclusion_haar_ae hβ h.le (by norm_num : (0:ℝ) ≤ 3) u
  have hw := spectralStripKernel_apply (F := F) (1/2) (hβ.trans h.le)
    (by norm_num : (1:ℝ) < 3) φ (tensor(hβ.trans h.le, φ)) u
  have hn := spectralStripKernel_apply (F := F) (1/2) hβ
    (by norm_num : (1:ℝ) < 3) φ (tensor(hβ, φ)) (inc u)
  have hop : C(hβ, φ) (N.starProjection v) =
      C(hβ, φ) v - C(hβ, φ) (Nᗮ.starProjection (inc u)) :=
    (congrArg (C(hβ, φ)) hdiff.symm).trans ((C(hβ, φ)).map_sub _ _)
  have hsub : ∀ᵐ z ∂μ𝔽, C(hβ, φ) v z - C(hβ, φ) (Nᗮ.starProjection (inc u)) z =
      C(hβ, φ) (N.starProjection v) z := by
    rw [hop]
    exact (widthMeasure_ac (F := F) β 3 (by norm_num) false).ae_eq
      (Lp.coeFn_sub (C(hβ, φ) v) (C(hβ, φ) (Nᗮ.starProjection (inc u)))).symm
  filter_upwards [hw, hn, ha, hsub] with z hzW hzN hz hsz
  let fw := fun y ↦ (specK(hβ.trans h.le, φ)) (z,y) * u y
  let fn := fun y ↦ (specK(hβ, φ)) (z,y) * u y
  have hrow : (fun y ↦ (specK(hβ, φ)) (z,y) * inc u y) =ᵐ[μ𝔽] fn :=
    hi.mono fun y hy ↦ congrArg ((specK(hβ, φ)) (z,y) * ·) hy
  have hk : (fun y ↦ k z y * u y) = fun y ↦ fw y - fn y := by
    funext y
    dsimp only [k, globalStripGeometricKernel, fw, fn]
    ring
  have hwval : C(hβ.trans h.le, φ) (Q u) z = ∫ y, fw y ∂μ𝔽 := hzW.2
  have hnval : C(hβ, φ) (Nᗮ.starProjection (inc u)) z = ∫ y, fn y ∂μ𝔽 :=
    hzN.2.trans (integral_congr_ae hrow)
  rw [hk]
  exact ⟨hzW.1.sub (hzN.1.congr hrow), by
    rw [integral_sub hzW.1 (hzN.1.congr hrow), ← hwval, ← hnval, ← hz, hsz]⟩

/-- Integrate the width difference in its input coordinate on one orbital
cell. The same measurable set can subsequently be used for output averaging. -/
theorem width_geometricKernel_cell_apply {β γ : ℝ} (hβ : 0 ≤ β) (h : β < γ)
    (φ : BruhatCompactSupport C𝔽) {C : Set C𝔽} (hm : MeasurableSet C)
    (hf : intervalSobolevMeasure μ𝔽 (logIdeleClassNorm F) (-γ) γ 3 (dual := false) C ≠ ⊤) :
    let u := indicatorConstLp 2 hm hf (1 : ℂ)
    let v := stripWidthInclusion (F := F) (s := 3) hβ h.le ((G(hβ.trans h.le))ᗮ.starProjection u)
    let k (z y : C𝔽) := (geomK(hβ, φ)) (z,y) - (geomK(hβ.trans h.le, φ)) (z,y)
    ∀ᵐ z ∂μ𝔽, IntegrableOn (k z) C μ𝔽 ∧
      (∫ y in C, k z y ∂μ𝔽) = C(hβ, φ) ((G(hβ)).starProjection v) z := by
  intro u v k
  have hu : ⇑u =ᵐ[μ𝔽] C.indicator (fun _ ↦ (1 : ℂ)) :=
    (widthMeasure_ac (F := F) γ 3 (by norm_num) false).ae_eq indicatorConstLp_coeFn
  filter_upwards [width_geometricKernel_difference_apply hβ h φ u] with z hz
  have hk : (fun y ↦ k z y * u y) =ᵐ[μ𝔽] C.indicator (k z) := by
    filter_upwards [hu] with y hy
    by_cases hmem : y ∈ C <;> simp [hy, hmem]
  exact ⟨(integrable_indicator_iff hm).mp (hz.1.congr hk),
    (integral_indicator hm).symm.trans ((integral_congr_ae hk).symm.trans hz.2)⟩

/-- All countably addressed input cells share one full-measure set of output
addresses. The output measure may be a coupling of its two curve indices. -/
theorem width_geometricKernel_paired_cells {β γ : ℝ} (hβ : 0 ≤ β) (h : β < γ)
    (φ : BruhatCompactSupport C𝔽) {I₁ I₂ O₁ O₂ : Type*} [Countable I₁] [Countable I₂]
    [MeasurableSpace O₁] [MeasurableSpace O₂] (η : Measure (O₁ × O₂))
    (out : O₁ × O₂ → C𝔽) (hout : MeasurePreserving out η μ𝔽)
    (cell : I₁ × I₂ → Set C𝔽) (hm : ∀ a, MeasurableSet (cell a))
    (hf : ∀ a, intervalSobolevMeasure μ𝔽 (logIdeleClassNorm F) (-γ) γ 3 (dual := false)
      (cell a) ≠ ⊤) :
    let inc := stripWidthInclusion (F := F) (s := 3) hβ h.le
    let u (a : I₁ × I₂) := indicatorConstLp 2 (hm a) (hf a) (1 : ℂ)
    let v (a : I₁ × I₂) := inc ((G(hβ.trans h.le))ᗮ.starProjection (u a))
    let k (z y : C𝔽) := (geomK(hβ, φ)) (z,y) - (geomK(hβ.trans h.le, φ)) (z,y)
    ∀ᵐ b ∂η, ∀ a, IntegrableOn (k (out b)) (cell a) μ𝔽 ∧
      (∫ y in cell a, k (out b) y ∂μ𝔽) = C(hβ, φ) ((G(hβ)).starProjection (v a)) (out b) := by
  intro inc u v k
  exact hout.quasiMeasurePreserving.ae (p := fun z ↦ ∀ a,
    IntegrableOn (k z) (cell a) μ𝔽 ∧ (∫ y in cell a, k z y ∂μ𝔽) =
      C(hβ, φ) ((G(hβ)).starProjection (v a)) z)
    (ae_all_iff.mpr fun a ↦ width_geometricKernel_cell_apply hβ h φ (hm a) (hf a))

open scoped Pointwise in
/-- Haar mass on a smoothing square is the integral over its output cell of
the narrower geometric response to the same input cell. Dividing both sides
by the squared Haar mass gives the finite-scale average. -/
theorem width_geometricKernel_smoothing_square {β γ : ℝ} (hβ : 0 ≤ β) (h : β < γ)
    (φ : BruhatCompactSupport C𝔽) {V : Set C𝔽} (hm : MeasurableSet V)
    (hf : intervalSobolevMeasure μ𝔽 (logIdeleClassNorm F) (-γ) γ 3 (dual := false) V ≠ ⊤) :
    let u := indicatorConstLp 2 hm hf (1 : ℂ)
    let v := stripWidthInclusion (F := F) (s := 3) hβ h.le ((G(hβ.trans h.le))ᗮ.starProjection u)
    let k (p : C𝔽 × C𝔽) := (geomK(hβ, φ)) p - (geomK(hβ.trans h.le, φ)) p
    IntegrableOn k (V ×ˢ V) ((μ𝔽).prod μ𝔽) →
      (∫ p in V ×ˢ V, k p ∂((μ𝔽).prod μ𝔽)) =
        ∫ z in V, C(hβ, φ) ((G(hβ)).starProjection v) z ∂μ𝔽 := by
  intro u v k hint
  change Integrable k (((μ𝔽).prod μ𝔽).restrict (V ×ˢ V)) at hint
  rw [← Measure.prod_restrict] at hint ⊢
  rw [integral_prod k hint]
  exact integral_congr_ae (ae_restrict_of_ae
    ((width_geometricKernel_cell_apply hβ h φ hm hf).mono fun _ hz ↦ hz.2))

end RiemannMasullo.Chapter12
