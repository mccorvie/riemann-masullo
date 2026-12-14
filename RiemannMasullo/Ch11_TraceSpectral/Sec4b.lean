module

public import RiemannMasullo.Ch11_TraceSpectral.Sec4b_ProjectedKernels
public import RiemannMasullo.AppA_AlgebraicNT.Sec5b
public import RiemannMasullo.AppC_LCTVS.Sec3b
import RiemannMasullo.Ch11_TraceSpectral.Sec1

import all RiemannMasullo.Ch10_HardySobolev.Sec3
import RiemannMasullo.AppC_LCTVS.Sec2a_part2
public import RiemannMasullo.ForMathlib.Analysis.LocallyConvex.Completion

/-!
# Spectral kernels

Masullo, §11.4.3, p. 603. The first factor of a tensor is in the
reciprocal-weight Sobolev space. A kernel written as a function of `(x,y)`
has output coordinate `x` and input coordinate `y`.
-/

@[expose] public noncomputable section

open Filter Function MeasureTheory NumberField Set UniformSpace
open scoped NNReal NumberField.AdeleRing TensorProduct Topology

namespace RiemannMasullo

set_option quotPrecheck false

attribute [local instance] instIdeleClassMeasurableSpaceSec1 instIdeleClassBorelSpaceSec1
  instIdeleClassT2Sec1 instIdeleClassLocallyCompactSec1 instIdeleClassSecondCountableSec1
  instIdeleClassHaarMeasureSec1

attribute [local instance] uniformContinuousConstSMul_of_continuousConstSMul

variable {F : Type*} [Field F] [NumberField F]

local notation "C𝔽" => IdeleClassGroup (𝓞 F) F
local notation "C₁" => (ideleClassNorm F).ker
local notation "μ𝔽" => ideleClassTamagawaMeasure F
local notation "m𝔽" =>
  (continuousIdeleClassNorm F : C𝔽 →ₜ* ℝ≥0ˣ)
local notation "logNorm" => (logIdeleClassNorm F)
local notation "hStrip(" hα ")" => (neg_nonpos.mpr hα |>.trans hα)
local notation "hs₀(" hs ")" => (le_of_lt (zero_lt_one.trans hs))
local notation "w(" α ", " s ")" => (fun g : C𝔽 ↦ intervalSobolevDensity (-α) α s (logNorm g))
local notation "ν(" α ", " s ")" => ((μ𝔽).withDensity fun g ↦ ENNReal.ofReal (w(α, s) g))
local notation "ν'(" α ", " s ")" => ((μ𝔽).withDensity fun g ↦ ENNReal.ofReal (w(α, s) g)⁻¹)
local notation "W(" α ", " s ")" => CompactIntervalSobolev μ𝔽 logNorm (-α) α s
local notation "W'(" α ", " s ")" => CompactIntervalSobolev μ𝔽 logNorm (-α) α s true
local notation "Π(" E ", " G ")" => Completion (ProjectiveTensor E G)
local notation "Θ(" a ", " hα ", " hs ")" => globalThetaSobolev_prev F a (hStrip(hα)) hs
local notation "H(" a ", " hα ", " hs ")" => spectralSobolevQuotient F a (hStrip(hα)) hs
local notation "Q(" a ", " hα ", " hs ")" => (Θ(a, hα, hs)).mkQL
local notation "S(" a ", " hα ", " hs ")" =>
  (fun u : H(a, hα, hs) ↦
    ((Θ(a, hα, hs)).quotientEquivOrthogonal u).val)
local notation "A(" hα ", " hs ", " φ ")" =>
  hardySobolevTestAction μ𝔽 m𝔽 _ _ _ (hStrip(hα)) hs φ
local notation "Pspec(" a ", " hα ", " hs ")" => spectralProjection (F := F) a hα hs
local notation "Pgeom(" a ", " hα ", " hs ")" => geometricProjection (F := F) a hα hs

section ProjectiveKernels

variable {α s : ℝ} (hα : 0 ≤ α) (hs : 0 ≤ s)

local notation "T" =>
  (modulatedIntervalSobolev_dual m𝔽
    ⟨isProperMap_ideleClassNorm F, ideleClassNorm_ne_one (F := F)⟩
    μ𝔽 (-α) α s (hStrip(hα)) hs).exists.choose

/-- Paper: Theorem 11.4.3.1, p. 603.
The canonical projective kernel map applies the inverse Sobolev duality
to the first factor and sends the resulting tensor to an operator. -/
def sobolevProjectiveKernelOperator :
    Π(W'(α, s), W(α, s)) →L[ℂ] (W(α, s) →L[ℂ] W(α, s)) :=
  let f := (T).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let g := ContinuousLinearMap.id ℂ (W(α, s))
  completedProjectiveTensorToOperators.comp
    (⟨projectiveTensorMap f.toLinearMap g.toLinearMap,
      projectiveTensorMap_continuous f g⟩ :
        ProjectiveTensor W'(α, s) W(α, s) →L[ℂ]
          ProjectiveTensor (StrongDual ℂ W(α, s)) W(α, s)).completion

local notation "ξ" => sobolevProjectiveKernelOperator (F := F) hα hs

/-- The kernel composite of `sobolevProjectiveKernelOperator`, for general normed spaces,
evaluated on an elementary tensor. -/
private theorem sobolevProjectiveKernelOperator_tmul_aux {X E : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (e : StrongDual ℂ E ≃ₗᵢ[ℂ] X) (u : X) (v x : E) :
    (completedProjectiveTensorToOperators.comp
      (⟨projectiveTensorMap e.symm.toContinuousLinearEquiv.toContinuousLinearMap.toLinearMap
          (ContinuousLinearMap.id ℂ E).toLinearMap,
        projectiveTensorMap_continuous e.symm.toContinuousLinearEquiv.toContinuousLinearMap
          (ContinuousLinearMap.id ℂ E)⟩ :
          ProjectiveTensor X E →L[ℂ] ProjectiveTensor (StrongDual ℂ E) E).completion)
      ((show ProjectiveTensor X E from u ⊗ₜ[ℂ] v) : Completion (ProjectiveTensor X E)) x =
      e.symm u x • v := by
  exact congrArg (fun A : E →L[ℂ] E ↦ A x)
    ((congrArg completedProjectiveTensorToOperators
      (ContinuousLinearMap.completion_apply_coe _
        (show ProjectiveTensor X E from u ⊗ₜ[ℂ] v))).trans
      (completedProjectiveTensorToOperators_coe _))

/-- Paper: Theorem 11.4.3.1, p. 603.
On an elementary tensor the operator pairs the input with the reciprocal-weight
factor and scales the positive-weight factor. -/
theorem sobolevProjectiveKernelOperator_tmul
    (u : W'(α, s)) (v f : W(α, s)) :
    ξ (((show ProjectiveTensor W'(α, s) W(α, s) from u ⊗ₜ[ℂ] v) : Π(W'(α, s), W(α, s)))) f =
      spectralSobolevPairing (F := F) f u • v := by
  have hspec := ((modulatedIntervalSobolev_dual m𝔽
    ⟨isProperMap_ideleClassNorm F, ideleClassNorm_ne_one (F := F)⟩
    μ𝔽 (-α) α s (hStrip(hα)) hs).exists.choose_spec ((T).symm u) f).2
  rw [LinearIsometryEquiv.apply_symm_apply] at hspec
  have h := sobolevProjectiveKernelOperator_tmul_aux (T) u v f
  refine h.trans ?_
  rw [hspec]
  rfl

/-- Paper: Theorem 11.4.3.1, p. 603.
The canonical map from completed projective kernels to operators is injective. -/
theorem sobolevProjectiveKernelOperator_injective : Injective ξ := by
  have (V : Type _) [NormedAddCommGroup V] [NormedSpace ℂ V] :
      PolynormableSpace ℂ (StrongDual ℂ V) :=
    (norm_withSeminorms ℂ (StrongDual ℂ V)).toPolynormableSpace
  have (V : Type _) [UniformSpace V] : T2Space (Completion V) := inferInstance
  have inj {X E : Type _} [NormedAddCommGroup X] [NormedSpace ℂ X]
      [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
      (e : StrongDual ℂ E ≃ₗᵢ[ℂ] X) :
      let f := e.symm.toContinuousLinearEquiv.toContinuousLinearMap
      let i : ProjectiveTensor X E →L[ℂ] ProjectiveTensor (StrongDual ℂ E) E :=
        ⟨projectiveTensorMap f.toLinearMap (LinearMap.id : E →ₗ[ℂ] E),
          projectiveTensorMap_continuous f (ContinuousLinearMap.id ℂ E)⟩
      Injective ((completedProjectiveTensorToOperators (E := E) (F := E)).comp i.completion) := by
    intro f i
    let g := e.toContinuousLinearEquiv.toContinuousLinearMap
    let j : ProjectiveTensor (StrongDual ℂ E) E →L[ℂ] ProjectiveTensor X E :=
      ⟨projectiveTensorMap g.toLinearMap (LinearMap.id : E →ₗ[ℂ] E),
        projectiveTensorMap_continuous g (ContinuousLinearMap.id ℂ E)⟩
    have hi (z : ProjectiveTensor X E) : j (i z) = z := by
      induction z using TensorProduct.inductionOn with
      | tmul v x => exact congrArg (fun w : X ↦ w ⊗ₜ[ℂ] x) (e.apply_symm_apply v)
      | add x y hx hy =>
        exact (congrArg j (i.map_add x y)).trans
          ((j.map_add (i x) (i y)).trans (congrArg₂ (fun a b : ProjectiveTensor X E ↦ a + b) hx hy))
    have hji (z : Completion (ProjectiveTensor X E)) : j.completion (i.completion z) = z := by
      refine Completion.induction_on z (isClosed_eq (j.completion.continuous.comp i.completion.continuous)
        continuous_id) fun w ↦ ?_
      rw [i.completion_apply_coe, j.completion_apply_coe, hi]
    obtain ⟨t, ht, -⟩ := (exists_projectiveTensorCompletion_traceClassIsometry (E := E) (F := E)).2
    intro v w he
    have hh := t.injective (Subtype.ext ((ht (i.completion v)).trans (he.trans (ht (i.completion w)).symm)))
    exact (hji v).symm.trans ((congrArg j.completion hh).trans (hji w))
  exact inj (T)

end ProjectiveKernels

private theorem sobolevProjectiveKernel_transported_iff {X E : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (e : StrongDual ℂ E ≃ₗᵢ[ℂ] X) (A : E →L[ℂ] E) :
    let f := e.symm.toContinuousLinearEquiv.toContinuousLinearMap
    let i : ProjectiveTensor X E →L[ℂ] ProjectiveTensor (StrongDual ℂ E) E :=
      ⟨projectiveTensorMap f.toLinearMap (LinearMap.id : E →ₗ[ℂ] E),
        projectiveTensorMap_continuous f (ContinuousLinearMap.id ℂ E)⟩
    (∃ K, completedProjectiveTensorToOperators (i.completion K) = A) ↔ IsNuclearOperator A := by
  intro f i
  rw [isNuclearOperator_iff_isBanachNuclear, isBanachNuclear_iff_mem_range]
  constructor
  · rintro ⟨K, rfl⟩
    exact ⟨_, rfl⟩
  · rintro ⟨z, hz⟩
    have onto : Surjective i.completion := completedProjectiveTensorMap_surjective f
      (ContinuousLinearMap.id ℂ E) e.symm.toHomeomorph.isQuotientMap Topology.IsQuotientMap.id
    obtain ⟨K, hK⟩ := onto z
    exact ⟨K, (congrArg (completedProjectiveTensorToOperators (E := E) (F := E)) hK).trans hz⟩

/-- The unique weighted projective tensor represents a given operator exactly when it is nuclear. -/
theorem existsUnique_sobolevProjectiveKernel_iff_nuclear {α s : ℝ} (ha : 0 ≤ α) (hs : 0 ≤ s)
    (A : W(α, s) →L[ℂ] W(α, s)) :
    (∃! K, sobolevProjectiveKernelOperator (F := F) ha hs K = A) ↔ IsNuclearOperator A := by
  have h := sobolevProjectiveKernel_transported_iff
    ((modulatedIntervalSobolev_dual m𝔽 ⟨isProperMap_ideleClassNorm F, ideleClassNorm_ne_one (F := F)⟩
      μ𝔽 _ _ _ (hStrip(ha)) hs).exists.choose) A
  change (∃ K, sobolevProjectiveKernelOperator (F := F) ha hs K = A) ↔ IsNuclearOperator A at h
  refine ⟨fun hu ↦ h.mp hu.exists, fun hn ↦ ?_⟩
  obtain ⟨K, hK⟩ := h.mpr hn
  exact ⟨K, hK, fun L hL ↦ sobolevProjectiveKernelOperator_injective ha hs (hL.trans hK.symm)⟩

section FiniteTensors

variable {Z J E G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup G] [NormedSpace ℂ G]

/-- The sum over the jets at the zeros of a finite rectangle, used by
`Isolated.spectralStripGeometricKernel_cauchy` in the isolation file. -/
def spectralKernelRectangle (e : Z ↪ ℕ × ℕ) (N : Z → ℕ)
    (jet : (z : Z) → Fin (N z) → J) (u : J → E) (v : J → G) (ij : ℕ × ℕ) :
    Completion (ProjectiveTensor E G) :=
  ↑(∑ z ∈ ((Finset.Iic ij.1).product (Finset.Iic ij.2)).preimage e e.injective.injOn,
      ∑ m : Fin (N z), u (jet z m) ⊗ₜ[ℂ] v (jet z m) : ProjectiveTensor E G)

end FiniteTensors

section MeasurableKernels

variable {α s : ℝ}

local notation "L²mixed" => Lp ℂ 2 ((ν(α, s)).prod (ν'(α, s)))
local notation "integrates(" μ ", " B ", " k ")" =>
  (∀ u : W(α, s), ∀ᵐ x ∂μ,
    Integrable (fun y ↦ k (x, y) * u y) μ ∧
    (B u : C𝔽 → ℂ) x = ∫ y, k (x, y) * u y ∂μ)

section MixedProjectiveKernel

open scoped ENNReal NNReal

/-- Dividing a mixed-weight kernel by its input weight changes square integrability
from the reciprocal input measure to the positive input measure. -/
private theorem spectralStripKernel_hilbertSchmidt_memLp {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) [SFinite μ]
    (w : X → ℝ≥0) (hw : Measurable w) (hp : ∀ x, 0 < w x)
    {k : X × X → ℂ} (hm : StronglyMeasurable k)
    (hk : MemLp k 2 (ν.prod (μ.withDensity fun y ↦ ↑((w y)⁻¹)))) :
    MemLp (fun p : X × X ↦ ((w p.2 : ℝ)⁻¹) • k p) 2
      (ν.prod (μ.withDensity fun y ↦ ↑(w y))) := by
  have hmeas : Measurable fun p : X × X ↦ (w p.2 : ℝ)⁻¹ :=
    (NNReal.continuous_coe.measurable.comp (hw.comp measurable_snd)).inv
  have hw' : Measurable (fun y ↦ (w y : ℝ≥0∞)) := ENNReal.continuous_coe.measurable.comp hw
  have hwi : Measurable (fun y ↦ (((w y)⁻¹ : ℝ≥0) : ℝ≥0∞)) := by fun_prop
  have hw2 : Measurable (fun p : X × X ↦ w p.2) := hw.comp measurable_snd
  have him : Measurable (fun p : X × X ↦ (w p.2)⁻¹) := by fun_prop
  have hsq := (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hk
  rw [prod_withDensity_right (μ := ν) (ν := μ) hwi,
    integrable_withDensity_iff_integrable_smul him] at hsq
  apply (memLp_two_iff_integrable_sq_norm (f := fun p : X × X ↦ (w p.2 : ℝ)⁻¹ • k p)
    (hmeas.stronglyMeasurable.smul hm).aestronglyMeasurable).mpr
  rw [prod_withDensity_right (μ := ν) (ν := μ) hw',
    integrable_withDensity_iff_integrable_smul hw2]
  apply hsq.congr
  refine Filter.Eventually.of_forall fun p ↦ ?_
  change ((w p.2)⁻¹ : ℝ≥0) * (‖k p‖ ^ 2 : ℝ) = (w p.2 : ℝ) * ‖(w p.2 : ℝ)⁻¹ • k p‖ ^ 2
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (w p.2).coe_nonneg), NNReal.coe_inv]
  field_simp [(NNReal.coe_pos.mpr (hp p.2)).ne']

/-- Integration against the normalized kernel with the weighted measure realizes
the operator given by integration against the original kernel with Haar measure. -/
private theorem spectralStripKernel_hilbertSchmidt_operator {X : Type*} [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (μ ν : Measure X) [SFinite μ] [IsFiniteMeasureOnCompacts ν] [ν.InnerRegular] [SFinite ν]
    (w : X → ℝ≥0) (hw : Measurable w) (hp : ∀ x, 0 < w x)
    (hν : ν = μ.withDensity fun y ↦ ↑(w y))
    (op : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν) (k : X × X → ℂ) (hm : StronglyMeasurable k)
    (hk : MemLp k 2 (ν.prod (μ.withDensity fun y ↦ ↑((w y)⁻¹))))
    (hrow : ∀ u : Lp ℂ 2 ν, ∀ᵐ x ∂μ, op u x = ∫ y, k (x, y) * u y ∂μ) :
    let K (p : X × X) := ((w p.2 : ℝ)⁻¹) • k p
    ∃ h : MemLp K 2 (ν.prod ν), (integralKernelOperator ν (h.toLp K)).val = op := by
  intro K
  have hK : MemLp K 2 (ν.prod ν) := by
    simpa only [← hν] using spectralStripKernel_hilbertSchmidt_memLp μ ν w hw hp hm hk
  have integral_weighted (g : X → ℂ) : (∫ y, g y ∂ν) = ∫ y, w y • g y ∂μ := by
    rw [hν, integral_withDensity_eq_integral_smul hw]
  refine ⟨hK, ?_⟩
  ext u
  have hμν : ν ≪ μ := hν ▸ withDensity_absolutelyContinuous _ _
  filter_upwards [integralKernelOperator_apply ν (hK.toLp K) u,
    Measure.ae_ae_of_ae_prod hK.coeFn_toLp, hμν.ae_le (hrow u)] with x hx hrep hB
  rw [hx.2, hB]
  calc
    _ = ∫ y, K (x, y) * u y ∂ν :=
      integral_congr_ae (hrep.mono fun y hy ↦ congrArg (· * u y) hy)
    _ = ∫ y, k (x, y) * u y ∂μ := by
      rw [integral_weighted]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      change (w y : ℝ) • (((w y : ℝ)⁻¹ • k (x, y)) * u y) = _
      rw [← smul_mul_assoc, smul_smul, mul_inv_cancel₀ (NNReal.coe_pos.mpr (hp y)).ne', one_smul]

/-- Every nuclear Hilbert endomorphism is Hilbert–Schmidt. -/
private theorem sobolevProjectiveKernel_mem_hilbertSchmidt {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : H →L[ℂ] H) (hT : IsNuclearOperator T) : T ∈ hilbertSchmidtOperators H H := by
  obtain ⟨A, B, rfl⟩ := exists_hilbertSchmidt_factorization T hT
  let b := (exists_hilbertBasis (𝕜 := ℂ) (E := H)).choose_spec.choose
  apply (mem_hilbertSchmidtOperators_iff_summable_basis b _).2
  have hs := (mem_hilbertSchmidtOperators_iff_summable_basis b B.val).1 B.property
  apply (hs.mul_left (‖A.val‖ ^ 2)).of_nonneg_of_le (fun i ↦ sq_nonneg _)
  intro i
  simpa only [ContinuousLinearMap.comp_apply, mul_pow] using
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).2 (A.val.le_opNorm (B.val (b i)))

/-- A nuclear operator on a weighted L² space has a unique mixed-weight kernel
that realizes it by integration against the underlying measure. -/
private theorem sobolevProjectiveKernel_mixed_existsUnique {X : Type*} [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (μ ν : Measure X) [SFinite μ] [IsFiniteMeasureOnCompacts ν] [ν.InnerRegular] [SFinite ν]
    (w : X → ℝ≥0) (hw : Measurable w) (hp : ∀ x, 0 < w x)
    (hν : ν = μ.withDensity fun y ↦ ↑(w y))
    (T : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν) (hT : IsNuclearOperator T) :
    let ν' := μ.withDensity fun y ↦ ↑((w y)⁻¹)
    ∃! k : Lp ℂ 2 (ν.prod ν'), ∀ u : Lp ℂ 2 ν, ∀ᵐ x ∂μ,
      Integrable (fun y ↦ k (x, y) * u y) μ ∧ T u x = ∫ y, k (x, y) * u y ∂μ := by
  intro ν'
  let S : hilbertSchmidtOperators (Lp ℂ 2 ν) (Lp ℂ 2 ν) := ⟨T, sobolevProjectiveKernel_mem_hilbertSchmidt T hT⟩
  obtain ⟨K, hK⟩ := (bijective_integralKernelOperator ν).surjective S
  let raw (p : X × X) : ℂ := (w p.2 : ℝ) • K p
  have hraw : MemLp raw 2 (ν.prod ν') := by
    let v : X → ℝ≥0 := fun y ↦ (w y)⁻¹
    have hv : Measurable v := hw.inv
    have hKmem : MemLp (K : X × X → ℂ) 2 (ν.prod (μ.withDensity fun y ↦ ↑((v y)⁻¹))) := by
      simpa only [v, inv_inv, ← hν] using Lp.memLp K
    have h := spectralStripKernel_hilbertSchmidt_memLp μ ν v hv (fun y ↦ inv_pos.mpr (hp y))
      (Lp.stronglyMeasurable K) hKmem
    simpa only [v, NNReal.coe_inv, inv_inv, raw, ν'] using h
  let k := hraw.toLp raw
  have hrep : (k : X × X → ℂ) =ᵐ[ν.prod ν'] raw := hraw.coeFn_toLp
  have hμν : μ ≪ ν := by
    rw [hν]
    exact withDensity_absolutelyContinuous' (ENNReal.continuous_coe.measurable.comp hw).aemeasurable
      (.of_forall fun y ↦ ENNReal.coe_ne_zero.mpr (hp y).ne')
  have hμν' : μ ≪ ν' :=
    withDensity_absolutelyContinuous'
      (show Measurable (fun y ↦ (((w y)⁻¹ : ℝ≥0) : ℝ≥0∞)) by fun_prop).aemeasurable
      (.of_forall fun y ↦ ENNReal.coe_ne_zero.mpr (inv_pos.mpr (hp y)).ne')
  have hi (g : X → ℂ) : Integrable g ν ↔ Integrable (fun y ↦ w y • g y) μ := by
    rw [hν, integrable_withDensity_iff_integrable_smul hw]
  have hInt (g : X → ℂ) : (∫ y, g y ∂ν) = ∫ y, w y • g y ∂μ := by
    rw [hν, integral_withDensity_eq_integral_smul hw]
  refine ⟨k, ?_, ?_⟩
  · intro u
    have rows := integralKernelOperator_apply ν K u
    rw [hK] at rows
    filter_upwards [hμν.ae_le rows, hμν.ae_le (Measure.ae_ae_of_ae_prod hrep)] with x hx hxr
    have hrow : (fun y ↦ w y • (K (x, y) * u y)) =ᵐ[μ] fun y ↦ k (x, y) * u y := by
      filter_upwards [hμν'.ae_le hxr] with y hy
      rw [hy]
      change (w y : ℝ) • (K (x, y) * u y) = ((w y : ℝ) • K (x, y)) * u y
      rw [smul_mul_assoc]
    exact ⟨((hi _).1 hx.1).congr hrow, hx.2.trans ((hInt _).trans (integral_congr_ae hrow))⟩
  · intro b hb
    obtain ⟨h, he⟩ := spectralStripKernel_hilbertSchmidt_operator μ ν w hw hp hν T b
      (Lp.stronglyMeasurable b) (Lp.memLp b) (fun u ↦ (hb u).mono fun _ hu ↦ hu.2)
    have hequal : h.toLp _ = K := (bijective_integralKernelOperator ν).injective
      (Subtype.ext (he.trans (congrArg Subtype.val hK).symm))
    have hae : (fun p : X × X ↦ (w p.2 : ℝ)⁻¹ • b p) =ᵐ[ν.prod ν] K :=
      h.coeFn_toLp.symm.trans (by rw [hequal])
    have hac : ν.prod ν' ≪ ν.prod ν :=
      Measure.AbsolutelyContinuous.rfl.prod ((withDensity_absolutelyContinuous μ _).trans hμν)
    apply Lp.ext
    filter_upwards [hac.ae_le hae, hrep] with p hp' hk'
    rw [hk']
    change b p = (w p.2 : ℝ) • K p
    rw [← hp']
    rw [smul_smul, mul_inv_cancel₀ (NNReal.coe_pos.mpr (hp p.2)).ne', one_smul]

end MixedProjectiveKernel

/-- Paper: Theorem 11.4.3.1, p. 603. A projective tensor has a unique mixed-weight class representing its operator under Haar integration. -/
theorem sobolevProjectiveKernel_existsUnique_l2 (hα : 0 ≤ α) (hs : 0 ≤ s)
    (K : Π(W'(α, s), W(α, s))) :
    ∃! k : L²mixed, integrates(μ𝔽, sobolevProjectiveKernelOperator (F := F) hα hs K, k) :=
  by
    let ν := ν(α, s)
    let wi (y : C𝔽) := w(α, s) y
    have hp (y : C𝔽) : 0 < wi y := intervalSobolevDensity_pos' _ _ _ _
    let wNN (y : C𝔽) : ℝ≥0 := ⟨wi y, (hp y).le⟩
    have hw : Continuous wi :=
      (continuous_intervalSobolevDensity (-α) α s).comp (continuous_logModule' m𝔽)
    have hwNN : Continuous wNN := hw.subtype_mk _
    have hν : ν = (μ𝔽).withDensity (fun y ↦ (wNN y : ENNReal)) :=
      congrArg (μ𝔽).withDensity (funext fun y ↦ ENNReal.ofReal_eq_coe_nnreal (hp y).le)
    have hν' : ν'(α, s) = (μ𝔽).withDensity (fun y ↦ (((wNN y)⁻¹ : ℝ≥0) : ENNReal)) := by
      apply congrArg (μ𝔽).withDensity
      funext y
      exact ENNReal.ofReal_eq_coe_nnreal (inv_nonneg.mpr (hp y).le)
    let : IsLocallyFiniteMeasure ν := IsLocallyFiniteMeasure.withDensity_ofReal hw
    let op := sobolevProjectiveKernelOperator (F := F) hα hs K
    have hn : IsNuclearOperator op := (isNuclearOperator_iff_isBanachNuclear _).2
      ((isBanachNuclear_iff_mem_range _).2 ⟨_, rfl⟩)
    let pred (η : Measure C𝔽) := ∃! k : Lp ℂ 2 (ν.prod η), integrates(μ𝔽, op, k)
    change pred (ν'(α, s))
    rw [hν']
    exact sobolevProjectiveKernel_mixed_existsUnique μ𝔽 ν wNN hwNN.measurable hp hν op hn

/-- The product of two weighted square-integrable functions lies in the mixed product space. -/
private theorem sobolevProjectiveKernel_l2_tmul_memLp
    {F : Type*} [Field F] [NumberField F]
    {α s : ℝ}
    (v : (CompactIntervalSobolev (ideleClassTamagawaMeasure F) (fun g : IdeleClassGroup (𝓞 F) F ↦
        Real.log ((ideleClassNorm F g).val : ℝ)) (-α) α s true)) (u : (CompactIntervalSobolev
        (ideleClassTamagawaMeasure F) (fun g : IdeleClassGroup (𝓞 F) F ↦ Real.log ((ideleClassNorm F
        g).val : ℝ)) (-α) α s)) :
    MemLp (fun p : (IdeleClassGroup (𝓞 F) F) × (IdeleClassGroup (𝓞 F) F) ↦ v p.2 * u p.1) 2
      ((((ideleClassTamagawaMeasure F).withDensity fun g ↦ ENNReal.ofReal (intervalSobolevDensity
          (-α) α s (Real.log ((ideleClassNorm F g).val : ℝ))))).prod (((ideleClassTamagawaMeasure
          F).withDensity fun g ↦ ENNReal.ofReal (intervalSobolevDensity (-α) α s (Real.log
          ((ideleClassNorm F g).val : ℝ)))⁻¹))) := by
  have hu := Lp.memLp u
  have hv := Lp.memLp v
  have hm : AEStronglyMeasurable (fun p : (IdeleClassGroup (𝓞 F) F) × (IdeleClassGroup (𝓞 F) F) ↦ v
      p.2 * u p.1)
      ((((ideleClassTamagawaMeasure F).withDensity fun g ↦ ENNReal.ofReal (intervalSobolevDensity
          (-α) α s (Real.log ((ideleClassNorm F g).val : ℝ))))).prod (((ideleClassTamagawaMeasure
          F).withDensity fun g ↦ ENNReal.ofReal (intervalSobolevDensity (-α) α s (Real.log
          ((ideleClassNorm F g).val : ℝ)))⁻¹))) :=
    hv.aestronglyMeasurable.comp_snd.mul hu.aestronglyMeasurable.comp_fst
  refine (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num)
    (by norm_num) hm).mpr ?_
  simp only [eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (by positivity : 0 ≤ (2 : ENNReal).toReal)]
  simp_rw [mul_comm (‖v _‖ₑ ^ (2 : ENNReal).toReal)]
  rw [lintegral_prod_mul (f := fun x ↦ ‖u x‖ₑ ^ (2 : ENNReal).toReal)
    (g := fun y ↦ ‖v y‖ₑ ^ (2 : ENNReal).toReal)
    (by fun_prop) (by fun_prop)]
  exact ENNReal.mul_lt_top
    (lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top (by norm_num) (by norm_num) hu.eLpNorm_lt_top)
    (lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top (by norm_num) (by norm_num) hv.eLpNorm_lt_top)

/-- An almost-everywhere product representative integrates to the elementary tensor operator. -/
private theorem sobolevProjectiveKernel_l2_tmul_integrates
    {F : Type*} [Field F] [NumberField F] {α s : ℝ}
    (hα : 0 ≤ α) (hs : 0 ≤ s) (v : (CompactIntervalSobolev (ideleClassTamagawaMeasure F) (fun g :
        IdeleClassGroup (𝓞 F) F ↦ Real.log ((ideleClassNorm F g).val : ℝ)) (-α) α s true)) (u :
        (CompactIntervalSobolev (ideleClassTamagawaMeasure F) (fun g : IdeleClassGroup (𝓞 F) F ↦
        Real.log ((ideleClassNorm F g).val : ℝ)) (-α) α s))
    (k : Lp ℂ 2 ((((ideleClassTamagawaMeasure F).withDensity fun g ↦ ENNReal.ofReal
        (intervalSobolevDensity (-α) α s (Real.log ((ideleClassNorm F g).val : ℝ))))).prod
        (((ideleClassTamagawaMeasure F).withDensity fun g ↦ ENNReal.ofReal (intervalSobolevDensity
        (-α) α s (Real.log ((ideleClassNorm F g).val : ℝ)))⁻¹))))
    (hk : (k : (IdeleClassGroup (𝓞 F) F) × (IdeleClassGroup (𝓞 F) F) → ℂ)
        =ᵐ[(((ideleClassTamagawaMeasure F).withDensity fun g ↦ ENNReal.ofReal
        (intervalSobolevDensity (-α) α s (Real.log ((ideleClassNorm F g).val : ℝ))))).prod
        (((ideleClassTamagawaMeasure F).withDensity fun g ↦ ENNReal.ofReal (intervalSobolevDensity
        (-α) α s (Real.log ((ideleClassNorm F g).val : ℝ)))⁻¹))]
      (fun p ↦ v p.2 * u p.1)) :
    ∀ f : (CompactIntervalSobolev (ideleClassTamagawaMeasure F) (fun g : IdeleClassGroup (𝓞 F) F ↦
        Real.log ((ideleClassNorm F g).val : ℝ)) (-α) α s), ∀ᵐ x ∂(ideleClassTamagawaMeasure F),
      Integrable (fun y ↦ k (x, y) * f y) (ideleClassTamagawaMeasure F) ∧
      (sobolevProjectiveKernelOperator (F := F) hα hs
      ((show ProjectiveTensor (CompactIntervalSobolev (ideleClassTamagawaMeasure F) (fun g :
          IdeleClassGroup (𝓞 F) F ↦ Real.log ((ideleClassNorm F g).val : ℝ)) (-α) α s true)
          (CompactIntervalSobolev (ideleClassTamagawaMeasure F) (fun g : IdeleClassGroup (𝓞 F) F ↦
          Real.log ((ideleClassNorm F g).val : ℝ)) (-α) α s) from v ⊗ₜ[ℂ] u) :
        Completion (ProjectiveTensor (CompactIntervalSobolev (ideleClassTamagawaMeasure F) (fun g :
            IdeleClassGroup (𝓞 F) F ↦ Real.log ((ideleClassNorm F g).val : ℝ)) (-α) α s true)
            (CompactIntervalSobolev (ideleClassTamagawaMeasure F) (fun g : IdeleClassGroup (𝓞 F) F ↦
            Real.log ((ideleClassNorm F g).val : ℝ)) (-α) α s))) f : (IdeleClassGroup (𝓞 F) F) → ℂ)
            x = ∫ y, k (x, y) * f y ∂(ideleClassTamagawaMeasure F) := by
  have hw : Measurable ((fun g : IdeleClassGroup (𝓞 F) F ↦ intervalSobolevDensity (-α) α s (Real.log
      ((ideleClassNorm F g).val : ℝ)))) :=
    ((continuous_intervalSobolevDensity (-α) α s).comp
      (continuous_logModule' (continuousIdeleClassNorm F :
          IdeleClassGroup (𝓞 F) F →ₜ* ℝ≥0ˣ))).measurable
  have hp (x : (IdeleClassGroup (𝓞 F) F)) : 0 < (fun g : IdeleClassGroup (𝓞 F) F ↦
      intervalSobolevDensity (-α) α s (Real.log ((ideleClassNorm F g).val : ℝ))) x :=
      intervalSobolevDensity_pos' _ _ _ _
  have ha (p : (IdeleClassGroup (𝓞 F) F) → Prop) (h : ∀ᵐ x ∂((ideleClassTamagawaMeasure
      F).withDensity fun g ↦ ENNReal.ofReal (intervalSobolevDensity (-α) α s (Real.log
      ((ideleClassNorm F g).val : ℝ)))), p x) : ∀ᵐ x ∂(ideleClassTamagawaMeasure F), p x := by
    exact ((ae_withDensity_iff hw.ennreal_ofReal).mp h).mono
      (fun x hx ↦ hx (ne_of_gt (ENNReal.ofReal_pos.mpr (hp x))))
  have ha' (p : (IdeleClassGroup (𝓞 F) F) → Prop) (h : ∀ᵐ x ∂((ideleClassTamagawaMeasure
      F).withDensity fun g ↦ ENNReal.ofReal (intervalSobolevDensity (-α) α s (Real.log
      ((ideleClassNorm F g).val : ℝ)))⁻¹), p x) : ∀ᵐ x ∂(ideleClassTamagawaMeasure F), p x := by
    exact ((ae_withDensity_iff hw.inv.ennreal_ofReal).mp h).mono
      (fun x hx ↦ hx (ne_of_gt (ENNReal.ofReal_pos.mpr (inv_pos.mpr (hp x)))))
  have hk' := ha _ (Measure.ae_ae_of_ae_prod hk)
  intro f
  let T := (modulatedIntervalSobolev_dual (⟨ideleClassNorm F, (isProperMap_ideleClassNorm
      F).continuous⟩ : IdeleClassGroup (𝓞 F) F →ₜ* ℝ≥0ˣ)
    ⟨isProperMap_ideleClassNorm F, ideleClassNorm_ne_one (F := F)⟩
    (ideleClassTamagawaMeasure F) (-α) α s ((neg_nonpos.mpr hα).trans hα) hs).exists.choose
  have hi : Integrable (fun y ↦ f y * v y) (ideleClassTamagawaMeasure F) := by
    have hh := (spectralSobolevPairing_dual ((neg_nonpos.mpr hα).trans hα) hs (T.symm v) f).1
    simpa only [T, LinearIsometryEquiv.apply_symm_apply] using hh
  have hu := ha _ (Lp.coeFn_smul (spectralSobolevPairing (F := F) f v) u)
  filter_upwards [hk', hu] with x hx hux
  have he : (fun y ↦ k (x, y) * f y) =ᵐ[(ideleClassTamagawaMeasure F)] (fun y ↦ (f y * v y) * u x)
      := by
    filter_upwards [ha' _ hx] with y hy
    rw [hy]
    ring
  refine ⟨(hi.mul_const (u x)).congr he.symm, ?_⟩
  rw [sobolevProjectiveKernelOperator_tmul, hux, integral_congr_ae he, integral_mul_const]
  rfl

/-- Paper: Theorem 11.4.3.1, p. 603. An elementary Haar kernel evaluates its reciprocal-weight factor at the input and its primal factor at the output. -/
theorem sobolevProjectiveKernel_l2_tmul (hα : 0 ≤ α) (hs : 0 ≤ s)
    (v : W'(α, s)) (u : W(α, s)) :
    ∃ k : L²mixed,
      (k : C𝔽 × C𝔽 → ℂ) =ᵐ[(ν(α, s)).prod (ν'(α, s))] (fun p ↦ v p.2 * u p.1) ∧
      integrates(μ𝔽, sobolevProjectiveKernelOperator (F := F) hα hs
        ((show ProjectiveTensor W'(α, s) W(α, s) from v ⊗ₜ[ℂ] u) : Π(W'(α, s), W(α, s))), k) :=
  by
    let h := sobolevProjectiveKernel_l2_tmul_memLp (F := F) v u
    let k : L²mixed := h.toLp (fun p ↦ v p.2 * u p.1)
    refine ⟨k, ?_, ?_⟩
    · exact h.coeFn_toLp
    · exact sobolevProjectiveKernel_l2_tmul_integrates (F := F) hα hs v u k h.coeFn_toLp

/-- Paper: Theorem 11.4.3.1, p. 603. The output-first Haar kernel class of a projective tensor. -/
def sobolevProjectiveKernelClass (hα : 0 ≤ α) (hs : 0 ≤ s)
    (K : Π(W'(α, s), W(α, s))) : L²mixed :=
  (sobolevProjectiveKernel_existsUnique_l2 hα hs K).exists.choose

/-- Paper: Theorem 11.4.3.1, p. 603. The Haar action characterizes the mixed-weight class of a projective tensor. -/
theorem sobolevProjectiveKernelClass_spec (hα : 0 ≤ α) (hs : 0 ≤ s)
    (K : Π(W'(α, s), W(α, s))) (k : L²mixed) :
    integrates(μ𝔽, sobolevProjectiveKernelOperator (F := F) hα hs K, k) ↔
      k = sobolevProjectiveKernelClass hα hs K := by
  have hu := sobolevProjectiveKernel_existsUnique_l2 (F := F) hα hs K
  constructor
  · exact fun hk ↦ hu.unique hk hu.exists.choose_spec
  · rintro rfl
    exact hu.exists.choose_spec

/-- The continuous Sobolev density is locally bounded on the idèle class group. -/
theorem sobolevKernelWeight_locallyFinite (α s : ℝ) :
    IsLocallyFiniteMeasure (ν(α, s)) := by
  apply IsLocallyFiniteMeasure.withDensity_ofReal
  have ht : Continuous (fun g : C𝔽 ↦ Real.log ((ideleClassNorm F g).val : ℝ)) :=
    ((NNReal.continuous_coe.comp (Units.continuous_val.comp
      (isProperMap_ideleClassNorm F).continuous))).log fun g ↦
        ne_of_gt (NNReal.coe_pos.mpr (Units.zero_lt _))
  have hw : Continuous (intervalSobolevDensity (-α) α s) := by
    unfold intervalSobolevDensity
    refine Continuous.mul (by fun_prop) (Continuous.rpow_const (by fun_prop) fun t ↦ Or.inl ?_)
    positivity
  exact hw.comp ht

attribute [local instance] sobolevKernelWeight_locallyFinite

/-- Paper: Theorem 11.4.3.1, p. 603. A square-integrable representative gives the specified operator against the weighted input measure. -/
def IsSobolevHilbertSchmidtKernel (B : W(α, s) →L[ℂ] W(α, s))
    (k : C𝔽 × C𝔽 → ℂ) : Prop :=
  ∃ hk : MemLp k 2 ((ν(α, s)).prod (ν(α, s))),
    (integralKernelOperator (ν(α, s)) (hk.toLp k)).val = B

/-- Paper: Theorem 11.4.3.1, p. 603. The zero kernel represents the zero operator. -/
theorem isSobolevHilbertSchmidtKernel_zero :
    IsSobolevHilbertSchmidtKernel (0 : W(α, s) →L[ℂ] W(α, s)) 0 := by
  have hk : MemLp (0 : C𝔽 × C𝔽 → ℂ) 2 ((ν(α, s)).prod (ν(α, s))) := MemLp.zero
  refine ⟨hk, ?_⟩
  ext f
  have hz : hk.toLp (0 : C𝔽 × C𝔽 → ℂ) = 0 := MemLp.toLp_zero hk
  have h := integralKernelOperator_apply (ν(α, s)) (hk.toLp (0 : C𝔽 × C𝔽 → ℂ)) f
  rw [hz] at h ⊢
  have h0 := Measure.ae_ae_of_ae_prod
    (Lp.coeFn_zero ℂ 2 ((ν(α, s)).prod (ν(α, s))))
  filter_upwards [h, h0, Lp.coeFn_zero ℂ 2 (ν(α, s))] with x hx hx0 hf
  rw [hx.2, ContinuousLinearMap.zero_apply, hf]
  have : (fun y ↦ ((0 : Lp ℂ 2 ((ν(α, s)).prod (ν(α, s)))) : C𝔽 × C𝔽 → ℂ) (x, y) * f y)
      =ᵐ[ν(α, s)] fun _ ↦ 0 := by
    filter_upwards [hx0] with y hy
    rw [hy]; simp
  rw [integral_congr_ae this]
  simp

section MixedWeightKernel

open scoped ENNReal NNReal

/-- Normalize the mixed Sobolev kernel which realizes an operator by Haar integration. -/
private theorem spectralStripKernel_hilbertSchmidt_of_rows {α s : ℝ}
    (op : W(α, s) →L[ℂ] W(α, s))
    (k : Lp ℂ 2 ((ν(α, s)).prod (ν'(α, s))))
    (hrow : ∀ u : W(α, s), ∀ᵐ x ∂μ𝔽, op u x = ∫ y, k (x, y) * u y ∂μ𝔽) :
    IsSobolevHilbertSchmidtKernel (F := F) op
      (fun p : C𝔽 × C𝔽 ↦ ((w(α, s) p.2)⁻¹ : ℝ) • k p) := by
  let ν := ν(α, s)
  let wi (y : C𝔽) := w(α, s) y
  have hp (y : C𝔽) : 0 < wi y := intervalSobolevDensity_pos' _ _ _ _
  let wNN (y : C𝔽) : ℝ≥0 := ⟨wi y, (hp y).le⟩
  have hcont : Continuous wi :=
    (continuous_intervalSobolevDensity (-α) α s).comp (continuous_logModule' m𝔽)
  have hw : Continuous wNN := hcont.subtype_mk _
  have hν : ν = (μ𝔽).withDensity (fun y ↦ (wNN y : ENNReal)) :=
    congrArg (μ𝔽).withDensity (funext fun y ↦ ENNReal.ofReal_eq_coe_nnreal (hp y).le)
  have hν' : ν'(α, s) = (μ𝔽).withDensity (fun y ↦ (((wNN y)⁻¹ : ℝ≥0) : ENNReal)) := by
    apply congrArg (μ𝔽).withDensity
    funext y
    exact ENNReal.ofReal_eq_coe_nnreal (inv_nonneg.mpr (hp y).le)
  have hk : MemLp (k : C𝔽 × C𝔽 → ℂ) 2 (ν.prod ((μ𝔽).withDensity fun y ↦ ↑((wNN y)⁻¹))) :=
    (congrArg (fun η : Measure C𝔽 ↦ MemLp (k : C𝔽 × C𝔽 → ℂ) 2 (ν.prod η)) hν').mp (Lp.memLp k)
  exact spectralStripKernel_hilbertSchmidt_operator μ𝔽 ν wNN hw.measurable hp hν op k
    (Lp.stronglyMeasurable k) hk hrow

end MixedWeightKernel

open scoped InnerProductSpace ComplexConjugate ENNReal Pointwise

variable (a : ℝ) (hα : 0 ≤ α) (hs : 1 < s) (φ : BruhatCompactSupport (IdeleClassGroup (𝓞 F) F))

local notation "Ps(" h ")" => Pspec(a, h, hs₀(hs))
local notation "Pg(" h ")" => Pgeom(a, h, hs₀(hs))
local notation "B(" h ")" => A(h, hs₀(hs), φ)
local notation "T(" h ")" => (B(h)).comp Ps(h)
local notation "h₀" => (le_refl (0 : ℝ))
local notation "L²ν(" α ")" => Lp ℂ 2 ((ν(α, s)).prod (ν(α, s)))

/-- The full-space nuclearity of convolution after projection supplies its unique
projective tensor. At order greater than one it is the limit of the finite singular sums. -/
theorem stripTestAction_spectralProjection_has_projectiveKernel (a : ℝ) {α s : ℝ}
    (hα : 0 ≤ α) (hs : 0 ≤ s) (φ : BruhatCompactSupport C𝔽) :
    ∃ K, sobolevProjectiveKernelOperator (F := F) hα hs K =
      (A(hα, hs, φ)).comp (spectralProjection (F := F) a hα hs) :=
  ((existsUnique_sobolevProjectiveKernel_iff_nuclear hα hs _).mpr
    (stripTestAction_comp_spectralProjection_nuclear (F := F) a hα hs φ)).exists

local notation "witness(" h ")" =>
  stripTestAction_spectralProjection_has_projectiveKernel (F := F) a h hs₀(hs) φ
local notation "tensor(" h ")" => (witness(h)).choose
local notation "nuclearOp(" h ")" =>
  (⟨T(h), stripTestAction_comp_spectralProjection_nuclear (F := F) a h hs₀(hs) φ⟩ :
    nuclearEndomorphisms _)

section MellinCoordinates

local notation "shift(" b ", " t ")" => ((b : ℝ) : ℂ) + ((t : ℝ) : ℂ) * Complex.I
local notation "order(" χ ", " z ")" => meromorphicOrderAt (continuedCompletedHeckeL (F := F) χ) z
local notation "mult(" χ ", " z ")" => (order(χ, z)).untop₀.toNat
local notation "Z(" χ ", " α ")" => {z : PontryaginDual C₁ × ℝ × ℝ //
  z.2.1 ∈ Icc (-α) α ∧ 0 < order(χ z.1, shift(a + z.2.1, z.2.2))}
local notation "N(" χ ", " α ", " s ", " z ")" => spectralStripMultiplicity α s (z).val.2.1
  (mult(χ (z).val.1, shift(a + (z).val.2.1, (z).val.2.2)))
local notation "D" => spectralSobolevDualEmbedding F a (hStrip(hα)) hs₀(hs)
local notation "raw(" χ ", " j ")" =>
  spectralZeroJet (F := F) (χ (j).val.1) (j).val.2.1 (j).val.2.2.1 (j).val.2.2.2
local notation "jet(" z ", " m ")" => ⟨((z).val.1, (z).val.2.1, (z).val.2.2, (m).val), (m).isLt⟩
local notation "J(" χ ")" => SpectralStripJetIndex (F := F) χ a α s

/-- A quotient jet functional evaluates on a representative by its explicit Haar moment. -/
private theorem spectralStripJet_eval_mkQ
    (χ : PontryaginDual C₁ → PontryaginDual C𝔽)
    (j : J(χ)) (f : StrongDual ℂ H(a, hα, hs₀(hs)))
    (hf : D f = (spectralStripJet_memLp χ hα hs₀(hs) j).toLp (raw(χ, j))) (v : W(α, s)) :
    Integrable (fun y ↦ v y * raw(χ, j) y) μ𝔽 ∧
      f (Q(a, hα, hs₀(hs)) v) = ∫ y, v y * raw(χ, j) y ∂μ𝔽 := by
  have hw : Continuous w(α, s) :=
    (continuous_intervalSobolevDensity (-α) α s).comp (continuous_logModule' m𝔽)
  have habs : μ𝔽 ≪ ν'(α, s) :=
    withDensity_absolutelyContinuous' hw.measurable.inv.ennreal_ofReal.aemeasurable
      (.of_forall fun g ↦ (ENNReal.ofReal_pos.mpr (inv_pos.mpr (intervalSobolevDensity_pos' _ _ _ _))).ne')
  have hae : (D f : C𝔽 → ℂ) =ᵐ[μ𝔽] raw(χ, j) := by
    rw [hf]
    exact habs.ae_le (MemLp.coeFn_toLp _)
  have he := spectralSobolevPairing_dual (hStrip(hα)) hs₀(hs) (f.comp (Q(a, hα, hs₀(hs)))) v
  change Integrable (fun y ↦ v y * D f y) μ𝔽 ∧
      f (Q(a, hα, hs₀(hs)) v) = ∫ y, v y * D f y ∂μ𝔽 at he
  have hEq := hae.mono fun y hy ↦ congrArg (v y * ·) hy
  exact ⟨he.1.congr hEq, he.2.trans (integral_congr_ae hEq)⟩

/-- Translating a zero jet expands its Haar integral by the binomial theorem on `logNorm`. -/
private theorem integral_mul_translated_zeroJet_leibniz
    (η : PontryaginDual C𝔽) (b t : ℝ) (m : ℕ) (v : C𝔽 → ℂ)
    (hv : ∀ i : Fin (m + 1), Integrable (fun y ↦ v y * spectralZeroJet η b t i.val y) μ𝔽) (g : C𝔽) :
    ∫ y, v y * spectralZeroJet η b t m (g * y) ∂μ𝔽 =
      ∑ i : Fin (m + 1),
        (m.choose i.val : ℂ) *
          (ideleClassNormTwist η (shift(b, t)) g * (logNorm g : ℂ) ^ (m - i.val)) *
          ∫ y, v y * spectralZeroJet η b t i.val y ∂μ𝔽 := by
  let twist := ideleClassNormTwist (F := F) η (shift(b, t))
  have hlog (y : C𝔽) : (logNorm (g * y) : ℂ) = (logNorm y : ℂ) + (logNorm g : ℂ) := by
    dsimp only [logIdeleClassNorm]
    rw [map_mul, Units.val_mul, NNReal.coe_mul, Real.log_mul
      (NNReal.coe_ne_zero.2 (ideleClassNorm F g).ne_zero)
      (NNReal.coe_ne_zero.2 (ideleClassNorm F y).ne_zero), Complex.ofReal_add, add_comm]
  have hexp (y : C𝔽) : v y * spectralZeroJet η b t m (g * y) =
      ∑ i : Fin (m + 1),
        ((m.choose i.val : ℂ) * (twist g * (logNorm g : ℂ) ^ (m - i.val))) *
          (v y * spectralZeroJet η b t i.val y) := by
    change v y * (twist (g * y) * (logNorm (g * y) : ℂ) ^ m) = _
    rw [map_mul, hlog, add_pow, Finset.sum_range]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change v y * (twist g * twist y * ((logNorm y : ℂ) ^ i.val * (logNorm g : ℂ) ^ (m - i.val) *
      (m.choose i.val : ℂ))) =
      ((m.choose i.val : ℂ) * (twist g * (logNorm g : ℂ) ^ (m - i.val))) *
        (v y * (twist y * (logNorm y : ℂ) ^ i.val))
    ring
  simp_rw [hexp]
  rw [integral_finsetSum _ fun i _ ↦ (hv i).const_mul _]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_const_mul]

/-- Evaluating a bounded functional on a regularized Bruhat action integrates its values along the orbit. -/
private theorem bruhatRegularizedAction_eval_dual
    {G E : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (T : G →* (E →L[ℂ] E)) (hT : Continuous (fun p : G × E ↦ T p.1 p.2))
    (φ : BruhatCompactSupport G) (v : E) (ℓ : StrongDual ℂ E) :
    ℓ (bruhatRegularizedAction μ T hT φ v) = ∫ g, φ.val g * ℓ (T g v) ∂μ := by
  have hP := bruhatRegularizedAction_apply μ T hT φ v
  have he := congrArg (fun p : PettisWeakCompletion E ↦
    (show Module.Dual ℂ (StrongDual ℂ E) from p) ℓ) hP.2
  change ℓ (bruhatRegularizedAction μ T hT φ v) = ∫ g, ℓ (φ.val g • T g v) ∂μ at he
  exact he.trans (integral_congr_ae (.of_forall fun g ↦ map_smul ℓ (φ.val g) (T g v)))

/-- Integrating a product with a finite linear combination pulls the finite sum and scalar factors outside. -/
private theorem integral_mul_sum_leibniz {G ι : Type*} [MeasurableSpace G] [Fintype ι]
    (μ : Measure G) (φ : G → ℂ) (c : ι → ℂ) (h : ι → G → ℂ) (q : ι → ℂ)
    (hInt : ∀ i, Integrable (fun g ↦ φ g * h i g) μ)
    (f : G → ℂ) (hf : ∀ g, f g = ∑ i, c i * h i g * q i) :
    ∫ g, φ g * f g ∂μ = ∑ i, c i * (∫ g, φ g * h i g ∂μ) * q i := by
  have hrew (g : G) : φ g * f g = ∑ i, c i * (φ g * h i g) * q i := by
    rw [hf g, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  simp_rw [hrew]
  rw [integral_finsetSum _ fun i _ ↦ ((hInt i).const_mul _).mul_const _]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_mul_const, integral_const_mul]

/-- Paper: (11.4.3.1), p. 603. Each retained quotient jet of the convolution
is the Leibniz sum of the lower jets. The derivatives of the test multiplier
are its Mellin integrals with the corresponding powers of log norm. -/
theorem spectralQuotientKernel_jetLeibniz
    (χ : PontryaginDual C₁ → PontryaginDual C𝔽)
    (f : J(χ) → StrongDual ℂ H(a, hα, hs₀(hs)))
    (hj : ∀ j, D (f j) = (spectralStripJet_memLp χ hα hs₀(hs) j).toLp (raw(χ, j)))
    (φ : BruhatCompactSupport C𝔽) (z : Z(χ, α)) (m : Fin (N(χ, α, s, z)))
    (u : H(a, hα, hs₀(hs))) :
    f (jet(z, m)) (spectralConvolution (F := F) a (hStrip(hα)) hs₀(hs) φ u) =
      ∑ i : Fin (m.val + 1), (m.val.choose i.val : ℂ) *
        (∫ g : C𝔽, φ.val g * ideleClassNormTwist (χ z.val.1) (shift(z.val.2.1, z.val.2.2)) g *
           (logNorm g : ℂ) ^ (m.val - i.val) ∂μ𝔽) *
        f (jet(z, (⟨i.val, (Nat.le_of_lt_succ i.isLt).trans_lt m.isLt⟩ : Fin (N(χ, α, s, z))))) u := by
  let θ := Θ(a, hα, hs₀(hs))
  let v : W(α, s) := (θ.mkQ_surjective u).choose
  have hv : θ.mkQ v = u := (θ.mkQ_surjective u).choose_spec
  let η := χ z.val.1
  let b := z.val.2.1
  let t := z.val.2.2
  let twist := ideleClassNormTwist (F := F) η (shift(b, t))
  let sub (i : Fin (m.val + 1)) : Fin (N(χ, α, s, z)) :=
    ⟨i.val, (Nat.le_of_lt_succ i.isLt).trans_lt m.isLt⟩
  have heval (k : Fin (N(χ, α, s, z))) (w : W(α, s)) :
      Integrable (fun y ↦ w y * spectralZeroJet η b t k.val y) μ𝔽 ∧
        f (jet(z, k)) (Q(a, hα, hs₀(hs)) w) = ∫ y, w y * spectralZeroJet η b t k.val y ∂μ𝔽 :=
    spectralStripJet_eval_mkQ a hα hs χ (jet(z, k)) (f (jet(z, k))) (hj (jet(z, k))) w
  let T := hardySobolevTranslation μ𝔽 m𝔽 (-α) α s (hStrip(hα)) hs₀(hs)
  let ℓ := (f (jet(z, m))).comp θ.mkQL
  have hT (g : C𝔽) :
      ℓ (T g v) = ∑ i : Fin (m.val + 1),
        (m.val.choose i.val : ℂ) * (twist g * (logNorm g : ℂ) ^ (m.val - i.val)) *
          f (jet(z, sub i)) u := by
    let H (y : C𝔽) := v (g⁻¹ * y) * spectralZeroJet η b t m.val y
    have h1 : ℓ (T g v) = ∫ y, v y * spectralZeroJet η b t m.val (g * y) ∂μ𝔽 := calc
      ℓ (T g v) = ∫ y, T g v y * spectralZeroJet η b t m.val y ∂μ𝔽 := (heval m (T g v)).2
      _ = ∫ y, H y ∂μ𝔽 := integral_congr_ae
        ((hardySobolevTranslation_apply μ𝔽 m𝔽 (-α) α s (hStrip(hα)) hs₀(hs) g v).mono
          fun y hy ↦ congrArg (· * spectralZeroJet η b t m.val y) hy)
      _ = ∫ y, H (g * y) ∂μ𝔽 := (integral_mul_left_eq_self H g).symm
      _ = ∫ y, v y * spectralZeroJet η b t m.val (g * y) ∂μ𝔽 :=
        integral_congr_ae (.of_forall fun y ↦ congrArg (fun x ↦ v x * _) (inv_mul_cancel_left g y))
    exact h1.trans ((integral_mul_translated_zeroJet_leibniz η b t m.val v
      (fun i ↦ (heval (sub i) v).1) g).trans
      (Finset.sum_congr rfl fun i _ ↦ congrArg _
        ((heval (sub i) v).2.symm.trans (congrArg (f (jet(z, sub i))) hv))))
  have hφc : Continuous φ.val :=
    continuous_of_bruhatSmooth ((mem_bruhatSmoothSubmodule_iff _).mp φ.property.1)
  have hlogc : Continuous (fun g : C𝔽 ↦ (logNorm g : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_logModule' m𝔽)
  have hint (i : Fin (m.val + 1)) :
      Integrable (fun g : C𝔽 ↦ φ.val g * (twist g * (logNorm g : ℂ) ^ (m.val - i.val))) μ𝔽 :=
    (hφc.mul (twist.continuous.mul (hlogc.pow _))).integrable_of_hasCompactSupport
      ((show HasCompactSupport φ.val from φ.property.2).mul_right)
  have hconv : f (jet(z, m)) (spectralConvolution (F := F) a (hStrip(hα)) hs₀(hs) φ u) =
      ℓ (hardySobolevTestAction μ𝔽 m𝔽 (-α) α s (hStrip(hα)) hs₀(hs) φ v) :=
    congrArg (f (jet(z, m))) ((congrArg (spectralConvolution (F := F) a (hStrip(hα)) hs₀(hs) φ) hv.symm).trans
      (spectralConvolution_mkQ (F := F) a (hStrip(hα)) hs₀(hs) φ v))
  have he := bruhatRegularizedAction_eval_dual μ𝔽 T
    (exists_hardySobolevTranslation μ𝔽 m𝔽 (-α) α s (hStrip(hα)) hs₀(hs)).choose_spec.2 φ v ℓ
  have hsum := integral_mul_sum_leibniz μ𝔽 φ.val (fun i : Fin (m.val + 1) ↦ (m.val.choose i.val : ℂ))
    (fun i g ↦ twist g * (logNorm g : ℂ) ^ (m.val - i.val))
    (fun i ↦ f (jet(z, sub i)) u) hint (fun g ↦ ℓ (T g v)) hT
  exact (hconv.trans (he.trans hsum)).trans (Finset.sum_congr rfl fun i _ ↦
    congrArg (fun c : ℂ ↦ (m.val.choose i.val : ℂ) * c * f (jet(z, sub i)) u)
      (integral_congr_ae (.of_forall fun g ↦ (mul_assoc _ _ _).symm)))

end MellinCoordinates

/-- Paper: (11.4.3.7), p. 603. The isometric Hilbert–Schmidt correspondence
takes a square-integrable output-first kernel to integration in the input variable. -/
theorem hilbertSchmidtOperators_equiv_outputFirstKernel {D E : Type*}
    [TopologicalSpace D] [T2Space D] [LocallyCompactSpace D] [SecondCountableTopology D]
    [MeasurableSpace D] [BorelSpace D]
    [TopologicalSpace E] [T2Space E] [LocallyCompactSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E]
    (μ : Measure D) (ν : Measure E) [IsFiniteMeasureOnCompacts μ] [Measure.InnerRegular μ]
    [IsFiniteMeasureOnCompacts ν] [Measure.InnerRegular ν] :
    ∃ e : Lp ℂ 2 (ν.prod μ) ≃ₗ[ℂ] hilbertSchmidtOperators (Lp ℂ 2 μ) (Lp ℂ 2 ν),
      (∀ k, schattenNorm (e k) = ‖k‖) ∧
        ∀ (k : Lp ℂ 2 (ν.prod μ)) (h : Lp ℂ 2 μ), ∀ᵐ x ∂ν,
          Integrable (fun y ↦ k (x, y) * h y) μ ∧
          (e k).val h x = ∫ y, k (x, y) * h y ∂μ := by
  obtain ⟨e₀, hnorm, happly⟩ := hilbertSchmidtOperators_equiv_Lp_prod μ ν
  let hswap₁ := Measure.measurePreserving_swap (μ := μ) (ν := ν)
  let hswap₂ := Measure.measurePreserving_swap (μ := ν) (ν := μ)
  let s₁ : Lp ℂ 2 (ν.prod μ) →ₗᵢ[ℂ] Lp ℂ 2 (μ.prod ν) :=
    Lp.compMeasurePreservingₗᵢ ℂ Prod.swap hswap₁
  let s₂ : Lp ℂ 2 (μ.prod ν) →ₗᵢ[ℂ] Lp ℂ 2 (ν.prod μ) :=
    Lp.compMeasurePreservingₗᵢ ℂ Prod.swap hswap₂
  have h12 : s₁.toLinearMap.comp s₂.toLinearMap = LinearMap.id := by
    ext1 k
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving (s₂ k) hswap₁,
      hswap₁.quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving k hswap₂)] with p h1 h2
    exact h1.trans h2
  have h21 : s₂.toLinearMap.comp s₁.toLinearMap = LinearMap.id := by
    ext1 k
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving (s₁ k) hswap₂,
      hswap₂.quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving k hswap₁)] with p h1 h2
    exact h1.trans h2
  let swapEquiv : Lp ℂ 2 (ν.prod μ) ≃ₗ[ℂ] Lp ℂ 2 (μ.prod ν) :=
    LinearEquiv.ofLinearMap s₁.toLinearMap s₂.toLinearMap h12 h21
  refine ⟨swapEquiv.trans e₀, fun k ↦ (hnorm (s₁ k)).trans (s₁.norm_map k), fun k h ↦ ?_⟩
  have hkernel : ∀ᵐ p ∂(ν.prod μ), (s₁ k : D × E → ℂ) p.swap = k p :=
    hswap₂.quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving k hswap₁)
  filter_upwards [Measure.ae_ae_of_ae_prod hkernel, happly (s₁ k) h] with x hx ha
  have hmul : (fun y ↦ (s₁ k : D × E → ℂ) (y, x) * h y) =ᵐ[μ] fun y ↦ k (x, y) * h y :=
    hx.mono fun y hy ↦ congrArg (· * h y) hy
  exact ⟨ha.1.congr hmul, ha.2.trans (integral_congr_ae hmul)⟩

/-- Paper: Theorem 11.4.3.5, p. 604, and Theorem 11.4.3.1, p. 603. The
Appendix C operator of the weighted kernel is convolution on the spectral input. -/
theorem integralKernelOperator_projectedConvolutionWeightedKernel :
    (integralKernelOperator (ν(α, s)) (projectedConvolutionWeightedKernel a hα hs φ)).val = T(hα) := by
  apply ContinuousLinearMap.ext
  intro u
  apply Lp.ext
  let K := projectedConvolutionWeightedKernel a hα hs φ
  have hk := (projectedConvolution_existsUnique_weightedKernel a hα hs φ).exists.choose_spec u
  filter_upwards [integralKernelOperator_apply (ν(α, s)) K u, hk] with x hx hy
  exact hx.2.trans hy.2.symm

/-- Paper: Theorem 11.4.3.1, p. 603. Convolution after projection has a unique
output-first weighted Hilbert–Schmidt kernel, also for the strip in Theorem 11.4.3.5, p. 604. -/
theorem spectralKernel_existsUnique_weighted :
    ∃! k : L²ν(α), (integralKernelOperator (ν(α, s)) k).val = T(hα) := by
  let K := projectedConvolutionWeightedKernel a hα hs φ
  have hK := integralKernelOperator_projectedConvolutionWeightedKernel a hα hs φ
  refine ⟨K, hK, fun k hk ↦ (bijective_integralKernelOperator _).injective ?_⟩
  exact Subtype.ext (hk.trans hK.symm)

/-- Paper: Theorem 11.4.3.1, p. 603. As in Theorem 11.4.3.5, p. 604, take the kernel of
convolution after spectral projection with respect to the weighted measure on the input. -/
def globalWeightedSpectralKernel : L²ν(α) :=
  projectedConvolutionWeightedKernel a hα hs φ

local notation "Kν(" h ")" => globalWeightedSpectralKernel (F := F) a h hs φ

/-- Paper: Theorem 11.4.3.1, p. 603. The line Hilbert–Schmidt class of
convolution after input projection is unique up to weighted product-null sets. -/
theorem spectralLineKernel_existsUnique :
    ∃! k : L²ν(0), (integralKernelOperator (ν(0, s)) k).val = T(h₀) :=
  spectralKernel_existsUnique_weighted (F := F) a h₀ hs φ

/-- Paper: Theorem 11.4.3.1, p. 603. In particular for each biorthogonal basis
class, the orthogonal section gives the projection of any lift and minimizes its norm. -/
theorem spectralLineKernel_orthogonalLift
    (x : H(a, h₀, hs₀(hs))) (v : W(0, s)) (hv : Q(a, h₀, hs₀(hs)) v = x) :
    S(a, h₀, hs₀(hs)) x = Ps(h₀) v ∧
      ∀ u : W(0, s), Q(a, h₀, hs₀(hs)) u = x → ‖S(a, h₀, hs₀(hs)) x‖ ≤ ‖u‖ := by
  subst x
  have hrep := (spectralQuotient_orthogonalRepresentative (F := F) a h₀ hs₀(hs) v).1
  refine ⟨hrep, fun u hu ↦ ?_⟩
  exact (congrArg norm hrep).le.trans (spectralQuotient_orthogonalRepresentative_minNorm a h₀ hs₀(hs) v u hu).1

/-- Paper: Theorem 11.4.3.1, p. 603. Each biorthogonal line basis class
has its spectral projection as minimum-norm representative. -/
theorem spectralLineKernel_basisLift
    (χ : PontryaginDual C₁ → PontryaginDual C𝔽)
    (ψ : SpectralLineJetIndex χ a s → H(a, h₀, hs₀(hs)))
    (η : SpectralLineJetIndex χ a s → StrongDual ℂ H(a, h₀, hs₀(hs)))
    (_hb : IsSpectralMarkushevichBasis ψ η) (j : SpectralLineJetIndex χ a s)
    (v : W(0, s)) (hv : Q(a, h₀, hs₀(hs)) v = ψ j) :
    S(a, h₀, hs₀(hs)) (ψ j) = Ps(h₀) v ∧
      ∀ u : W(0, s), Q(a, h₀, hs₀(hs)) u = ψ j → ‖S(a, h₀, hs₀(hs)) (ψ j)‖ ≤ ‖u‖ :=
  spectralLineKernel_orthogonalLift a hs (ψ j) v hv

/-- Paper: (11.4.3.7), p. 603. The output singular function times the conjugate
input singular function is square-integrable for the weighted product measure. -/
theorem sobolevSingularKernel_memLp (u v : W(α, s)) :
    MemLp (fun p : C𝔽 × C𝔽 ↦ v p.1 * conj (u p.2)) 2 ((ν(α, s)).prod (ν(α, s))) := by
  have hu := Lp.memLp u
  have hv := Lp.memLp v
  have hm : AEStronglyMeasurable (fun p : C𝔽 × C𝔽 ↦ v p.1 * conj (u p.2))
      ((ν(α, s)).prod (ν(α, s))) :=
    hv.aestronglyMeasurable.comp_fst.mul
      (Complex.continuous_conj.comp_aestronglyMeasurable hu.aestronglyMeasurable.comp_snd)
  refine (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num) hm).mpr ?_
  have hconj (z : ℂ) : ‖conj z‖ₑ = ‖z‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm, Complex.norm_conj]
  simp only [eNorm_mul, hconj,
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity : 0 ≤ (2 : ENNReal).toReal)]
  rw [lintegral_prod_mul (f := fun x ↦ ‖v x‖ₑ ^ (2 : ENNReal).toReal)
    (g := fun y ↦ ‖u y‖ₑ ^ (2 : ENNReal).toReal) (by fun_prop) (by fun_prop)]
  exact ENNReal.mul_lt_top
    (lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top (by norm_num) (by norm_num) hv.eLpNorm_lt_top)
    (lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top (by norm_num) (by norm_num) hu.eLpNorm_lt_top)

local notation "dual(" h ")" =>
  (modulatedIntervalSobolev_dual m𝔽
    ⟨isProperMap_ideleClassNorm F, ideleClassNorm_ne_one (F := F)⟩ μ𝔽 _ _ _
    (hStrip(h)) hs₀(hs)).exists.choose
local notation "singTensor(" h ", " d ", " j ")" =>
  (((d).coeff (j : {n // (d).coeff n ≠ 0}) : ℂ) •
    ((show ProjectiveTensor _ _ from
      dual(h) (innerSL ℂ ((d).source j)) ⊗ₜ[ℂ] (d).target j) : Π(W'(_, s), W(_, s))))
local notation "singKernel(" d ", " j ")" => (((d).coeff (j : {n // (d).coeff n ≠ 0}) : ℂ) •
  (sobolevSingularKernel_memLp (F := F) ((d).source j) ((d).target j)).toLp _)

/-- The singular expansion used in the kernel theorems exists for every nuclear Hilbert endomorphism. -/
private theorem nonempty_kernelSingularExpansion {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (op : E →L[ℂ] E) (hop : IsNuclearOperator op) : Nonempty (SingularExpansion op) :=
  (isCompactOperator_iff_nonempty_singularExpansion op).mp
    (sobolevProjectiveKernel_mem_hilbertSchmidt op hop).1

/-- Sobolev duality carries a convergent series of singular tensors to the corresponding
series in the reciprocal-weight tensor space. -/
private theorem hasSum_singularTensors_of_duality {E X : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup X] [NormedSpace ℂ X] (e : StrongDual ℂ E ≃ₗᵢ[ℂ] X)
    {A : E →L[ℂ] E} (d : SingularExpansion A) (K : Π(X, E))
    (hsum : ∃ z : Π(StrongDual ℂ E, E), completedProjectiveTensorToOperators z = A ∧
      HasSum (fun j : {n // d.coeff n ≠ 0} ↦ Completion.coe' (α := ProjectiveTensor _ _)
        (((d.coeff j : ℂ) • innerSL ℂ (d.source j)) ⊗ₜ[ℂ] d.target j)) z) :
    let f := e.symm.toContinuousLinearEquiv.toContinuousLinearMap
    let back : ProjectiveTensor X E →L[ℂ] ProjectiveTensor (StrongDual ℂ E) E :=
      ⟨projectiveTensorMap f.toLinearMap (LinearMap.id : E →ₗ[ℂ] E),
        projectiveTensorMap_continuous f (ContinuousLinearMap.id ℂ E)⟩
    let op := completedProjectiveTensorToOperators.comp back.completion
    Injective op → op K = A →
      HasSum (fun j : {n // d.coeff n ≠ 0} ↦ (d.coeff j : ℂ) •
        Completion.coe' (α := ProjectiveTensor X E) (e (innerSL ℂ (d.source j)) ⊗ₜ[ℂ] d.target j)) K := by
  intro f back op hinj hK
  obtain ⟨z, hz, hseries⟩ := hsum
  let iso := TensorProduct.congr e.toLinearEquiv (LinearEquiv.refl ℂ E)
  let forward : ProjectiveTensor (StrongDual ℂ E) E →L[ℂ] ProjectiveTensor X E :=
    ⟨iso.toLinearMap, projectiveTensorMap_continuous
      e.toContinuousLinearEquiv.toContinuousLinearMap (ContinuousLinearMap.id ℂ E)⟩
  have hinv : back.completion (forward.completion z) = z := by
    refine Completion.induction_on z
      (isClosed_eq (back.completion.continuous.comp forward.completion.continuous) continuous_id)
      fun t ↦ ?_
    rw [forward.completion_apply_coe, back.completion_apply_coe]
    exact congrArg (Completion.coe' (α := ProjectiveTensor (StrongDual ℂ E) E)) (iso.symm_apply_apply t)
  have hlimit : forward.completion z = K :=
    hinj ((congrArg completedProjectiveTensorToOperators hinv).trans (hz.trans hK.symm))
  rw [← hlimit]
  refine (forward.completion.hasSum hseries).congr_fun fun j ↦ ?_
  let c : ℂ := d.coeff j
  let u := innerSL ℂ (d.source j)
  let v := d.target j
  let t : ProjectiveTensor (StrongDual ℂ E) E := (c • u) ⊗ₜ[ℂ] v
  refine Eq.trans ?_ (forward.completion_apply_coe t).symm
  refine (Completion.coe_smul c (show ProjectiveTensor X E from e u ⊗ₜ[ℂ] v)).symm.trans ?_
  apply congrArg (Completion.coe' (α := ProjectiveTensor X E))
  exact (TensorProduct.smul_tmul' c (e u) v).trans
    (congrArg (fun x : X ↦ x ⊗ₜ[ℂ] v) (e.map_smul c u).symm)

/-- Norm convergence of the pointwise finite singular sums gives a sum in product L². -/
private theorem hasSum_singularKernels {G J : Type*} [MeasurableSpace G] (ν : Measure G)
    (c : J → ℂ) (u v : J → Lp ℂ 2 ν)
    (hmem : ∀ j, MemLp (fun p : G × G ↦ v j p.1 * conj (u j p.2)) 2 (ν.prod ν))
    (K : Lp ℂ 2 (ν.prod ν))
    (h : Tendsto (fun I : Finset J ↦ eLpNorm (fun p : G × G ↦
      (∑ j ∈ I, c j * v j p.1 * conj (u j p.2)) - K p) 2 (ν.prod ν)) atTop (𝓝 0)) :
    HasSum (fun j ↦ c j • (hmem j).toLp _) K := by
  let term (j : J) := c j • (hmem j).toLp _
  let raw (j : J) (p : G × G) := c j * v j p.1 * conj (u j p.2)
  have hterm (j : J) : (term j : G × G → ℂ) =ᵐ[ν.prod ν] raw j := by
    filter_upwards [Lp.coeFn_smul (c j) ((hmem j).toLp _), (hmem j).coeFn_toLp] with p hp hj
    exact hp.trans (by simp only [Pi.smul_apply, smul_eq_mul, hj, raw, mul_assoc])
  apply tendsto_iff_edist_tendsto_0.mpr
  refine h.congr fun I ↦ ?_
  rw [Lp.edist_def]
  apply eLpNorm_congr_ae
  filter_upwards [Lp.coeFn_fun_finsetSum I term, (eventually_all_finset I).mpr fun j _ ↦ hterm j]
    with p hsum hp
  change (∑ j ∈ I, raw j p) - K p = (∑ j ∈ I, term j) p - K p
  rw [hsum]
  exact congrArg (· - K p) (Finset.sum_congr rfl fun j hj ↦ (hp j hj).symm)

/-- Both singular sums for a symmetric interval, in the Sobolev tensor and weighted kernel spaces. -/
private theorem spectralAmbientKernel_hasSum (d : SingularExpansion T(hα)) :
    HasSum (fun j ↦ singTensor(hα, d, j)) (tensor(hα)) ∧
      HasSum (fun j ↦ singKernel(d, j)) (Kν(hα)) :=
  ⟨hasSum_singularTensors_of_duality dual(hα) d (tensor(hα))
      (projectedConvolution_singularTensors_projective a hα hs φ d)
      (sobolevProjectiveKernelOperator_injective hα hs₀(hs)) (witness(hα)).choose_spec,
    hasSum_singularKernels (ν(α, s)) (fun j : {n // d.coeff n ≠ 0} ↦ (d.coeff j : ℂ))
      d.source d.target
      (fun j ↦ sobolevSingularKernel_memLp (F := F) (d.source j) (d.target j)) (Kν(hα))
      (projectedConvolution_singularTensors_L2 a hα hs φ d)⟩

/-- Paper: Theorem 11.4.3.1, p. 603. Every singular expansion on the full
line space sums to the projective tensor and to the weighted Hilbert–Schmidt kernel. -/
theorem spectralLineAmbientKernel_tendsto (d : SingularExpansion T(h₀)) :
    HasSum (fun j ↦ singTensor(h₀, d, j)) (tensor(h₀)) ∧
      HasSum (fun j ↦ singKernel(d, j)) (Kν(h₀)) :=
  spectralAmbientKernel_hasSum a h₀ hs φ d

/-- Paper: Theorem 11.4.3.1, p. 603. There is a full-space singular expansion
realizing both line kernel limits. -/
theorem spectralLineAmbientKernel_exists :
    ∃ d : SingularExpansion T(h₀),
      HasSum (fun j ↦ singTensor(h₀, d, j)) (tensor(h₀)) ∧
      HasSum (fun j ↦ singKernel(d, j)) (Kν(h₀)) :=
  let d : SingularExpansion T(h₀) := Classical.choice
    (nonempty_kernelSingularExpansion T(h₀) (stripTestAction_comp_spectralProjection_nuclear a h₀ hs₀(hs) φ))
  ⟨d, spectralLineAmbientKernel_tendsto a hs φ d⟩

/-- Paper: Theorem 11.4.3.1, p. 603. The projective and weighted kernel limits
on the full line space both induce convolution after projection. -/
theorem spectralLineAmbientKernel_operator :
    sobolevProjectiveKernelOperator (F := F) h₀ hs₀(hs) (tensor(h₀)) = T(h₀) ∧
      (integralKernelOperator (ν(0, s)) (Kν(h₀))).val = T(h₀) :=
  ⟨(witness(h₀)).choose_spec, integralKernelOperator_projectedConvolutionWeightedKernel a h₀ hs φ⟩

local notation "sharedHaar" => projectedConvolutionSpectralHaarKernel a hα hs φ

/-- Paper: Definition 11.4.3.2, p. 603. The Haar representative of the weighted
kernel belongs to the mixed space with reciprocal input density. -/
theorem projectedConvolutionSpectralHaarKernel_memLp :
    MemLp sharedHaar 2 ((ν(α, s)).prod (ν'(α, s))) := by
  let wi := w(α, s)
  have hp (y : C𝔽) : 0 < wi y := intervalSobolevDensity_pos' _ _ _ _
  let wiNN (y : C𝔽) : ℝ≥0 := ⟨wi y, (hp y).le⟩
  let v (y : C𝔽) : ℝ≥0 := (wiNN y)⁻¹
  have hw : Continuous wi :=
    (continuous_intervalSobolevDensity (-α) α s).comp (continuous_logModule' m𝔽)
  have hwNN : Continuous wiNN := hw.subtype_mk _
  have hm : Measurable v := hwNN.measurable.inv
  have hpv (y : C𝔽) : 0 < v y := inv_pos.mpr (hp y : 0 < wiNN y)
  let K := projectedConvolutionWeightedKernel a hα hs φ
  have hpos : ((μ𝔽).withDensity fun y ↦ (((v y)⁻¹ : ℝ≥0) : ENNReal)) = ν(α, s) := by
    apply congrArg (μ𝔽).withDensity
    funext y
    simp only [v, inv_inv]
    exact (ENNReal.ofReal_eq_coe_nnreal (hp y).le).symm
  have hneg : ((μ𝔽).withDensity fun y ↦ ((v y : ℝ≥0) : ENNReal)) = ν'(α, s) := by
    apply congrArg (μ𝔽).withDensity
    funext y
    exact (ENNReal.ofReal_eq_coe_nnreal (inv_nonneg.mpr (hp y).le)).symm
  have hK : MemLp (K : C𝔽 × C𝔽 → ℂ) 2 ((ν(α, s)).prod
      ((μ𝔽).withDensity fun y ↦ (((v y)⁻¹ : ℝ≥0) : ENNReal))) := by
    rw [hpos]
    exact Lp.memLp K
  let f (p : C𝔽 × C𝔽) : ℂ := (v p.2 : ℝ)⁻¹ • K p
  have hraw : MemLp f 2 ((ν(α, s)).prod
      ((μ𝔽).withDensity fun y ↦ ((v y : ℝ≥0) : ENNReal))) :=
    spectralStripKernel_hilbertSchmidt_memLp μ𝔽 (ν(α, s)) v hm hpv
      (Lp.stronglyMeasurable K) hK
  have hmem : MemLp f 2 ((ν(α, s)).prod (ν'(α, s))) :=
    (congrArg (fun η : Measure C𝔽 ↦ MemLp f 2 ((ν(α, s)).prod η)) hneg).mp hraw
  have hf : f = sharedHaar := by
    funext p
    change ((↑((wiNN p.2)⁻¹) : ℝ)⁻¹) • (K p) = (wi p.2 : ℂ) * K p
    rw [NNReal.coe_inv, inv_inv, Complex.real_smul]
    rfl
  exact (congrArg (fun k : C𝔽 × C𝔽 → ℂ ↦ MemLp k 2 ((ν(α, s)).prod (ν'(α, s)))) hf).mp hmem

/-- Paper: Definition 11.4.3.2, p. 603. The mixed-weight class of the shared Haar
kernel on a symmetric interval, including the singleton. -/
def globalStripSpectralKernel : L²mixed :=
  (projectedConvolutionSpectralHaarKernel_memLp a hα hs φ).toLp sharedHaar

/-- Paper: Definition 11.4.3.2, p. 603. The Haar spectral kernel on the line
uses the singleton weight. -/
def globalLineSpectralKernel : Lp ℂ 2 ((ν(0, s)).prod (ν'(0, s))) :=
  globalStripSpectralKernel (F := F) a h₀ hs φ

local notation "ks(" h ")" => globalStripSpectralKernel (F := F) a h hs φ

/-- Paper: Theorem 11.4.3.5, p. 604. The mixed class agrees Haar-almost everywhere
with the input density times the weighted spectral kernel. -/
theorem globalStripSpectralKernel_ae :
    (ks(hα) : C𝔽 × C𝔽 → ℂ) =ᵐ[(μ𝔽).prod μ𝔽] sharedHaar := by
  have hp (y : C𝔽) : 0 < w(α, s) y := intervalSobolevDensity_pos' _ _ _ _
  have hw : Continuous w(α, s) :=
    (continuous_intervalSobolevDensity (-α) α s).comp (continuous_logModule' m𝔽)
  have h₁ : μ𝔽 ≪ ν(α, s) := withDensity_absolutelyContinuous' hw.measurable.ennreal_ofReal.aemeasurable
    (.of_forall fun y ↦ (ENNReal.ofReal_pos.mpr (hp y)).ne')
  have h₂ : μ𝔽 ≪ ν'(α, s) := withDensity_absolutelyContinuous' hw.measurable.inv.ennreal_ofReal.aemeasurable
    (.of_forall fun y ↦ (ENNReal.ofReal_pos.mpr (inv_pos.mpr (hp y))).ne')
  exact (h₁.prod h₂).ae_eq (projectedConvolutionSpectralHaarKernel_memLp a hα hs φ).coeFn_toLp

/-- Paper: Theorem 11.4.3.1, p. 603. Changing the input measure to Haar
multiplies the weighted kernel by the density at the input. -/
theorem globalSpectralKernel_eq_weight_mul :
    ∀ᵐ p ∂((μ𝔽).prod μ𝔽), ks(hα) p = w(α, s) p.2 • Kν(hα) p := by
  filter_upwards [globalStripSpectralKernel_ae a hα hs φ] with p hp
  rw [hp, Complex.real_smul]
  rfl

/-- Paper: Definition 11.4.3.2, p. 603. The complementary Haar kernel is the
convolution kernel minus its shared spectral component for either weight.
This is the function `projectedConvolutionGeometricHaarKernel` of §11.4. -/
def globalStripGeometricKernel (p : C𝔽 × C𝔽) : ℂ :=
  φ.val (p.1 * p.2⁻¹) - sharedHaar p

/-- Paper: Definition 11.4.3.2, p. 603. The complementary line kernel uses
the same subtraction with the singleton weight. -/
def globalLineGeometricKernel : C𝔽 × C𝔽 → ℂ :=
  globalStripGeometricKernel (F := F) a h₀ hs φ

local notation "kg(" h ")" => globalStripGeometricKernel (F := F) a h hs φ

/-- Paper: Definition 11.4.3.2, p. 603. The complementary kernel agrees with
the geometric Haar kernel of Sec4a almost everywhere for product Haar measure. -/
theorem globalStripGeometricKernel_ae :
    kg(hα) =ᵐ[(μ𝔽).prod μ𝔽] projectedConvolutionGeometricHaarKernel a hα hs φ :=
  Filter.EventuallyEq.rfl

/-- Paper: Definition 11.4.3.2, p. 603. Both Haar representatives are measurable. -/
theorem globalStripKernels_measurable :
    Measurable (ks(hα) : C𝔽 × C𝔽 → ℂ) ∧ Measurable kg(hα) := by
  have hc := continuous_of_bruhatSmooth ((mem_bruhatSmoothSubmodule_iff _).mp φ.property.1)
  have hw := (continuous_intervalSobolevDensity (-α) α s).comp (continuous_logModule' m𝔽)
  have hK := (Lp.stronglyMeasurable (projectedConvolutionWeightedKernel a hα hs φ)).measurable
  exact ⟨(Lp.stronglyMeasurable _).measurable,
    (hc.comp (continuous_fst.mul continuous_snd.inv)).measurable.sub
      ((Complex.measurable_ofReal.comp (hw.measurable.comp measurable_snd)).mul hK)⟩

/-- Paper: Definition 11.4.3.2, p. 603. The two line representatives are measurable. -/
theorem globalLineKernels_measurable :
    Measurable (globalLineSpectralKernel (F := F) a hs φ : C𝔽 × C𝔽 → ℂ) ∧
      Measurable (globalLineGeometricKernel (F := F) a hs φ) :=
  globalStripKernels_measurable a h₀ hs φ

include hα hs in
/-- Paper: Remark 11.4.3.3, p. 603. The conjugate translate of the test divided
by the input density belongs to the weighted Hilbert space for every output point. -/
theorem spectralConvolutionRow_memLp (x : C𝔽) :
    MemLp (fun y ↦ conj (φ.val (x * y⁻¹)) / (w(α, s) y : ℂ)) 2 (ν(α, s)) := by
  have hφ := continuous_of_bruhatSmooth ((mem_bruhatSmoothSubmodule_iff _).mp φ.property.1)
  have hw : Continuous w(α, s) :=
    (continuous_intervalSobolevDensity (-α) α s).comp (continuous_logModule' m𝔽)
  have hφx : HasCompactSupport (fun y : C𝔽 ↦ φ.val (x * y⁻¹)) :=
    (show HasCompactSupport φ.val from φ.property.2).comp_homeomorph
      ((Homeomorph.inv C𝔽).trans (Homeomorph.mulLeft x))
  have hconj : HasCompactSupport (fun y : C𝔽 ↦ conj (φ.val (x * y⁻¹))) :=
    hφx.comp_left (map_zero _)
  have hsupport : HasCompactSupport (fun y ↦ conj (φ.val (x * y⁻¹)) / (w(α, s) y : ℂ)) := by
    simp only [div_eq_mul_inv]
    exact hconj.mul_right (f' := fun y ↦ (w(α, s) y : ℂ)⁻¹)
  exact ((Complex.continuous_conj.comp (hφ.comp (continuous_const.mul continuous_inv))).div
    (Complex.continuous_ofReal.comp hw)
    (fun y ↦ Complex.ofReal_ne_zero.mpr (intervalSobolevDensity_pos' _ _ _ _).ne')).memLp_of_hasCompactSupport
    hsupport

/-- Paper: Remark 11.4.3.3, p. 603. The Riesz vector for evaluation of
convolution at the output point x. -/
def spectralConvolutionRow (x : C𝔽) : W(α, s) :=
  (spectralConvolutionRow_memLp (F := F) hα hs φ x).toLp _

local notation "row" => spectralConvolutionRow (F := F) hα hs φ

/-- The almost-everywhere formula uniquely specifies each convolution row. -/
private theorem spectralConvolutionRow_eq_of_ae (x : C𝔽) (r : W(α, s))
    (hr : (r : C𝔽 → ℂ) =ᵐ[ν(α, s)] fun y ↦ conj (φ.val (x * y⁻¹)) / (w(α, s) y : ℂ)) :
    r = row x :=
  Lp.ext (hr.trans (spectralConvolutionRow_memLp hα hs φ x).coeFn_toLp.symm)

/-- Paper: Remark 11.4.3.3, p. 603. The Riesz row varies continuously in weighted L². -/
theorem spectralConvolutionRow_continuous : Continuous row := by
  obtain ⟨r, hc, hr, -⟩ := projectedConvolution_rows 0 hα hs φ
  exact (funext fun x ↦ spectralConvolutionRow_eq_of_ae hα hs φ x (r x) (hr x)) ▸ hc

/-- Paper: Remark 11.4.3.3, p. 603. Pairing with either projected Riesz row
gives the corresponding convolution integral at every output point. -/
theorem spectralConvolutionRow_projected (x : C𝔽) (u : W(α, s)) :
    ∀ P ∈ ({Ps(hα), Pg(hα)} : Set (W(α, s) →L[ℂ] W(α, s))),
      Integrable (fun y ↦ φ.val (x * y⁻¹) * P u y) μ𝔽 ∧
        ⟪P (row x), u⟫_ℂ = ∫ y, φ.val (x * y⁻¹) * P u y ∂μ𝔽 := by
  have hw : Measurable w(α, s) := ((continuous_intervalSobolevDensity (-α) α s).comp
    (continuous_logModule' m𝔽)).measurable
  have hp (y : C𝔽) : 0 < w(α, s) y := intervalSobolevDensity_pos' _ _ _ _
  have hfin : ∀ᵐ y ∂μ𝔽, ENNReal.ofReal (w(α, s) y) < ⊤ :=
    .of_forall fun _ ↦ ENNReal.ofReal_lt_top
  have hac : μ𝔽 ≪ ν(α, s) := withDensity_absolutelyContinuous' hw.ennreal_ofReal.aemeasurable
    (.of_forall fun y ↦ (ENNReal.ofReal_pos.mpr (hp y)).ne')
  have hpair (v : W(α, s)) :
      Integrable (fun y ↦ φ.val (x * y⁻¹) * v y) μ𝔽 ∧
        ⟪row x, v⟫_ℂ = ∫ y, φ.val (x * y⁻¹) * v y ∂μ𝔽 := by
    let f (y : C𝔽) := ⟪row x y, v y⟫_ℂ
    have he : (fun y ↦ (ENNReal.ofReal (w(α, s) y)).toReal • f y) =ᵐ[μ𝔽]
        (fun y ↦ φ.val (x * y⁻¹) * v y) := by
      filter_upwards [hac.ae_eq (spectralConvolutionRow_memLp hα hs φ x).coeFn_toLp] with y hy
      change row x y = _ at hy
      dsimp only [f]
      rw [ENNReal.toReal_ofReal (hp y).le, RCLike.inner_apply', hy, Complex.real_smul,
        map_div₀, Complex.conj_conj, Complex.conj_ofReal, ← mul_assoc,
        mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (hp y).ne')]
    refine ⟨((integrable_withDensity_iff_integrable_smul' hw.ennreal_ofReal hfin).mp
      (L2.integrable_inner (𝕜 := ℂ) (row x) v)).congr he, ?_⟩
    exact (L2.inner_def (row x) v).trans
      ((integral_withDensity_eq_integral_toReal_smul hw.ennreal_ofReal hfin f).trans (integral_congr_ae he))
  intro P hP
  rcases Set.mem_insert_iff.mp hP with rfl | hP
  · rw [show ⟪Ps(hα) (row x), u⟫_ℂ = ⟪row x, Ps(hα) u⟫_ℂ from
      (Θ(a, hα, hs₀(hs))).orthogonal.inner_starProjection_left_eq_right _ _]
    exact hpair _
  · obtain rfl := Set.mem_singleton_iff.mp hP
    rw [show ⟪Pg(hα) (row x), u⟫_ℂ = ⟪row x, Pg(hα) u⟫_ℂ from
      (Θ(a, hα, hs₀(hs))).inner_starProjection_left_eq_right _ _]
    exact hpair _

/-- Paper: Remark 11.4.3.3, p. 603. For each input the two continuous row
pairings represent convolution after the corresponding projection. -/
theorem spectralConvolutionRow_apply (u : W(α, s)) :
    ∀ᵐ x ∂μ𝔽, T(hα) u x = ⟪Ps(hα) (row x), u⟫_ℂ ∧
      (B(hα)).comp Pg(hα) u x = ⟪Pg(hα) (row x), u⟫_ℂ := by
  have hw : Measurable w(α, s) := ((continuous_intervalSobolevDensity (-α) α s).comp
    (continuous_logModule' m𝔽)).measurable
  have hac : μ𝔽 ≪ ν(α, s) := withDensity_absolutelyContinuous' hw.ennreal_ofReal.aemeasurable
    (.of_forall fun y ↦ (ENNReal.ofReal_pos.mpr (intervalSobolevDensity_pos' _ _ _ _)).ne')
  obtain ⟨r, -, hr, hspec, hgeom, -⟩ := projectedConvolution_rows a hα hs φ
  have he (x : C𝔽) : r x = row x := spectralConvolutionRow_eq_of_ae hα hs φ x (r x) (hr x)
  filter_upwards [hac.ae_eq (hspec u), hac.ae_eq (hgeom u)] with x hx hy
  exact ⟨hx.trans (congrArg (fun v : W(α, s) ↦ ⟪Ps(hα) v, u⟫_ℂ) (he x)),
    hy.trans (congrArg (fun v : W(α, s) ↦ ⟪Pg(hα) v, u⟫_ℂ) (he x))⟩

/-- Paper: Remark 11.4.3.3, p. 603. Almost every weighted spectral kernel row
agrees almost everywhere in the input with the conjugate projected Riesz row. -/
theorem spectralConvolutionRow_kernel :
    ∀ᵐ x ∂ν(α, s), ∀ᵐ y ∂ν(α, s), Kν(hα) (x, y) = conj (Ps(hα) (row x) y) := by
  obtain ⟨r, -, hr, -, -, hk⟩ := projectedConvolution_rows a hα hs φ
  filter_upwards [hk] with x hx
  rw [← spectralConvolutionRow_eq_of_ae hα hs φ x (r x) (hr x)]
  exact hx

local notation "haarAction(" α ", " k ", " op ")" =>
  (∀ u : W(α, s), ∀ᵐ x ∂μ𝔽, Integrable (fun y ↦ k (x, y) * u y) μ𝔽 ∧
    (op u : C𝔽 → ℂ) x = ∫ y, k (x, y) * u y ∂μ𝔽)

/-- Haar integration is invariant under the choice of representative of the mixed class. -/
private theorem globalSpectralKernel_haarAction :
    haarAction(α, ks(hα), T(hα)) := by
  intro u
  filter_upwards [Measure.ae_ae_of_ae_prod (globalStripSpectralKernel_ae a hα hs φ),
    projectedConvolutionSpectralHaarKernel_apply a hα hs φ u] with x hx hu
  have he : (fun y ↦ ks(hα) (x, y) * u y) =ᵐ[μ𝔽] (fun y ↦ sharedHaar (x, y) * u y) :=
    hx.mono fun y hy ↦ congrArg (· * u y) hy
  exact ⟨hu.1.congr he.symm, hu.2.trans (integral_congr_ae he.symm)⟩

/-- Paper: Remark 11.4.3.3, p. 603. Haar integration against the spectral
line kernel gives convolution after spectral projection on the full line space. -/
theorem spectralLineKernel_apply :
    haarAction(0, (globalLineSpectralKernel (F := F) a hs φ), T(h₀)) :=
  globalSpectralKernel_haarAction a h₀ hs φ

/-- Paper: Theorem 11.4.3.4, p. 603. On the full line space the complementary
Haar kernel acts as convolution after geometric projection. -/
theorem geometricLineKernel_apply :
    haarAction(0, (globalLineGeometricKernel (F := F) a hs φ), ((B(h₀)).comp Pg(h₀))) :=
  fun u ↦ (projectedConvolutionGeometricHaarKernel_apply a h₀ hs φ u).mono
    fun _ h ↦ ⟨h.1, h.2.1.symm⟩

/-- Paper: Theorem 11.4.3.1, p. 603. Dividing the Haar kernel by its input
weight represents the spectral line operator for weighted integration. -/
theorem spectralLineKernel_hilbertSchmidt :
    IsSobolevHilbertSchmidtKernel (F := F) T(h₀)
      (fun p ↦ (w(0, s) p.2)⁻¹ • globalLineSpectralKernel (F := F) a hs φ p) :=
  spectralStripKernel_hilbertSchmidt_of_rows _ _ (fun u ↦
    (spectralLineKernel_apply a hs φ u).mono fun _ hx ↦ hx.2)

local notation "shift(" b ", " t ")" => ((b : ℝ) : ℂ) + ((t : ℝ) : ℂ) * Complex.I
local notation "order(" χ ", " z ")" => meromorphicOrderAt (continuedCompletedHeckeL (F := F) χ) z
local notation "M(" χ ", " z ")" =>
  (∫ g : C𝔽, φ.val g * ideleClassNormTwist (F := F) χ z g ∂μ𝔽)
local notation "diagTerm(" d ", " j ", " x ")" =>
  (((d).coeff (j : {n // (d).coeff n ≠ 0}) : ℂ) * (d).target j x * conj ((d).source j x))

/-- Restriction to the norm-one classes and triviality on the norm section determine each lift. -/
private theorem spectralKernel_sectionLift_eq (τ : ℝ≥0ˣ →ₜ* C𝔽)
    (χ : PontryaginDual C₁ → PontryaginDual C𝔽) (hχ : IsSpectralBasepointChoice τ χ) :
    χ = fun ω ↦ spectralSectionLift τ hχ.1 ω := by
  have hlift := spectralSectionLift_spec τ hχ.1
  funext ω
  ext g : 1
  let t := ideleClassNorm F g
  let k : C₁ := ⟨g / τ t, by
    change ideleClassNorm F (g / τ t) = 1
    rw [map_div, hχ.1 t, div_self']⟩
  have hg : (k : C𝔽) * τ t = g := div_mul_cancel _ _
  have h₁ : χ ω (k : C𝔽) = ω k := DFunLike.congr_fun (hχ.2.1 ω) k
  have h₂ : spectralSectionLift τ hχ.1 ω (k : C𝔽) = ω k :=
    DFunLike.congr_fun (hlift.2.1 ω) k
  calc
    χ ω g = χ ω (k : C𝔽) * χ ω (τ t) := (congrArg (χ ω) hg.symm).trans (map_mul _ _ _)
    _ = ω k := by rw [h₁, hχ.2.2 ω t, mul_one]
    _ = spectralSectionLift τ hχ.1 ω (k : C𝔽) * spectralSectionLift τ hχ.1 ω (τ t) := by
      rw [h₂, hlift.2.2 ω t, mul_one]
    _ = spectralSectionLift τ hχ.1 ω g := (map_mul _ _ _).symm.trans (congrArg _ hg)

/-- Paper: Theorem 11.4.3.4, p. 603. The full-space nuclear trace is the
absolutely convergent sum over the distinct line zeros with the retained boundary multiplicities. -/
theorem spectralLineKernel_trace (τ : ℝ≥0ˣ →ₜ* C𝔽)
    (χ : PontryaginDual C₁ → PontryaginDual C𝔽) (_hχ : IsSpectralBasepointChoice τ χ) :
    let Z := {z : PontryaginDual C₁ × ℝ // 0 < order(χ z.1, shift(a, z.2))}
    let term := fun z : Z ↦
      (spectralBoundaryMultiplicity s (order(χ z.val.1, shift(a, z.val.2))).untop₀.toNat : ℂ) *
        M(χ z.val.1, shift(0, z.val.2))
    Summable (fun z ↦ ‖term z‖) ∧ HasSum term (hilbertTrace nuclearOp(h₀)) := by
  rw [spectralKernel_sectionLift_eq τ χ _hχ]
  obtain ⟨Q, S, -, hS, hsum, htrace, htraceS⟩ :=
    spectralLineConvolution_trace (F := F) a τ _hχ.1 hs φ
  let op (l : ℝ) (hl : l ≤ 0) :=
    (hardySobolevTestAction μ𝔽 m𝔽 l 0 s hl hs₀(hs) φ).comp
      (globalThetaSobolev_prev F a hl hs₀(hs)).orthogonal.starProjection
  have hOp : S.val = op 0 le_rfl := hS
  have hn : IsNuclearOperator (op 0 le_rfl) := by
    rw [← hOp]
    exact S.property
  have he : S = ⟨op 0 le_rfl, hn⟩ := Subtype.ext hOp
  have trace_congr {l r : ℝ} (e : l = r) (hl : l ≤ 0) (hr : r ≤ 0)
      (hL : IsNuclearOperator (op l hl)) (hR : IsNuclearOperator (op r hr)) :
      hilbertTrace ⟨op l hl, hL⟩ = hilbertTrace ⟨op r hr, hR⟩ := by
    subst r
    rfl
  have htr : hilbertTrace S = hilbertTrace nuclearOp(h₀) :=
    (congrArg (fun R ↦ hilbertTrace R) he).trans (trace_congr neg_zero.symm _ _ hn _)
  rw [← htraceS, htr] at htrace
  exact ⟨hsum, htrace⟩

/-- Paper: Theorem 11.4.3.4, p. 603. For any singular expansion the nuclear
diagonal is absolutely summable almost everywhere, integrable, and has integral the trace. -/
theorem spectralLineKernel_trace_diagonal (d : SingularExpansion T(h₀)) :
    (∀ᵐ x ∂ν(0, s), Summable (fun j ↦ ‖diagTerm(d, j, x)‖)) ∧
      Integrable (fun x ↦ ∑' j, ‖diagTerm(d, j, x)‖) (ν(0, s)) ∧
      Integrable (fun x ↦ ∑' j, diagTerm(d, j, x)) (ν(0, s)) ∧
      (∫ x, ∑' j, diagTerm(d, j, x) ∂ν(0, s)) = hilbertTrace nuclearOp(h₀) := by
  exact projectedConvolution_singularDiagonal_trace a h₀ hs φ d

/-- Paper: Theorem 11.4.3.4, p. 603. The line complementary action agrees
with convolution on the theta closure and vanishes on its orthogonal complement. -/
theorem geometricLineKernel_on_subspaces (u : W(0, s)) :
    (u ∈ Θ(a, h₀, hs₀(hs)) → B(h₀) (Pg(h₀) u) = B(h₀) u) ∧
      (u ∈ (Θ(a, h₀, hs₀(hs))).orthogonal → B(h₀) (Pg(h₀) u) = 0) := by
  constructor
  · intro hu
    rw [geometricProjection_apply_of_mem a h₀ hs₀(hs) hu]
  · intro hu
    have h : Pg(h₀) u = 0 := (Θ(a, h₀, hs₀(hs))).starProjection_apply_eq_zero_iff.mpr hu
    rw [h, map_zero]

section PositiveWidth

variable (hpos : 0 < α)

/-- Paper: Theorem 11.4.3.5, p. 604. In particular for each strip basis class,
the spectral projection of any representative is its minimum-norm lift. -/
theorem spectralStripKernel_orthogonalLift
    (x : H(a, hpos.le, hs₀(hs))) (v : W(α, s)) (hv : Q(a, hpos.le, hs₀(hs)) v = x) :
    S(a, hpos.le, hs₀(hs)) x = Ps(hpos.le) v ∧
      ∀ u : W(α, s), Q(a, hpos.le, hs₀(hs)) u = x → ‖S(a, hpos.le, hs₀(hs)) x‖ ≤ ‖u‖ := by
  subst x
  have hrep := (spectralQuotient_orthogonalRepresentative (F := F) a hpos.le hs₀(hs) v).1
  refine ⟨hrep, fun u hu ↦ ?_⟩
  exact (congrArg norm hrep).le.trans (spectralQuotient_orthogonalRepresentative_minNorm a hpos.le hs₀(hs) v u hu).1

/-- Paper: Theorem 11.4.3.5, p. 604. Each biorthogonal strip basis class
has its spectral projection as minimum-norm representative. -/
theorem spectralStripKernel_basisLift
    (χ : PontryaginDual C₁ → PontryaginDual C𝔽)
    (ψ : SpectralStripJetIndex χ a α s → H(a, hpos.le, hs₀(hs)))
    (η : SpectralStripJetIndex χ a α s → StrongDual ℂ H(a, hpos.le, hs₀(hs)))
    (_hb : IsSpectralMarkushevichBasis ψ η) (j : SpectralStripJetIndex χ a α s)
    (v : W(α, s)) (hv : Q(a, hpos.le, hs₀(hs)) v = ψ j) :
    S(a, hpos.le, hs₀(hs)) (ψ j) = Ps(hpos.le) v ∧
      ∀ u : W(α, s), Q(a, hpos.le, hs₀(hs)) u = ψ j → ‖S(a, hpos.le, hs₀(hs)) (ψ j)‖ ≤ ‖u‖ :=
  spectralStripKernel_orthogonalLift a hs hpos (ψ j) v hv

/-- Paper: Theorem 11.4.3.5, p. 604. Every strip singular expansion sums to the
projective tensor of convolution after projection and to its weighted product L² kernel. -/
theorem spectralStripAmbientKernel_tendsto (d : SingularExpansion T(hpos.le)) :
    HasSum (fun j ↦ singTensor(hpos.le, d, j)) (tensor(hpos.le)) ∧
      HasSum (fun j ↦ singKernel(d, j)) (Kν(hpos.le)) :=
  spectralAmbientKernel_hasSum a hpos.le hs φ d

/-- Paper: Theorem 11.4.3.5, p. 604. The two limits give the same full-space
strip operator, convolution after spectral projection. -/
theorem spectralStripAmbientKernel_operator :
    sobolevProjectiveKernelOperator (F := F) hpos.le hs₀(hs) (tensor(hpos.le)) = T(hpos.le) ∧
      (integralKernelOperator (ν(α, s)) (Kν(hpos.le))).val = T(hpos.le) :=
  ⟨(witness(hpos.le)).choose_spec, integralKernelOperator_projectedConvolutionWeightedKernel a hpos.le hs φ⟩

/-- Paper: Theorem 11.4.3.5, p. 604. A full-space singular expansion realizing
both kernel limits exists at every positive width. -/
theorem spectralStripAmbientKernel_exists :
    ∃ d : SingularExpansion T(hpos.le),
      HasSum (fun j ↦ singTensor(hpos.le, d, j)) (tensor(hpos.le)) ∧
      HasSum (fun j ↦ singKernel(d, j)) (Kν(hpos.le)) :=
  let d : SingularExpansion T(hpos.le) := Classical.choice
    (nonempty_kernelSingularExpansion T(hpos.le) (stripTestAction_comp_spectralProjection_nuclear a hpos.le hs₀(hs) φ))
  ⟨d, spectralStripAmbientKernel_tendsto a hs φ hpos d⟩

/-- Paper: Theorem 11.4.3.5, p. 604. The Haar kernel of the strip represents
convolution on projected inputs. -/
theorem spectralStripKernel_apply :
    haarAction(α, ks(hpos.le), T(hpos.le)) :=
  globalSpectralKernel_haarAction a hpos.le hs φ

/-- Paper: Theorem 11.4.3.5, p. 604. Dividing the Haar class by the strip
weight at the input gives a representative for weighted integration. -/
theorem spectralStripKernel_hilbertSchmidt :
    IsSobolevHilbertSchmidtKernel (F := F) T(hpos.le)
      (fun p ↦ (w(α, s) p.2)⁻¹ • ks(hpos.le) p) :=
  spectralStripKernel_hilbertSchmidt_of_rows _ _ (fun u ↦
    (spectralStripKernel_apply a hs φ hpos u).mono fun _ hx ↦ hx.2)

/-- Paper: Theorem 11.4.3.6, p. 604. The strip complementary Haar kernel
represents convolution after geometric projection on the entire space. -/
theorem geometricStripKernel_apply :
    haarAction(α, kg(hpos.le), ((B(hpos.le)).comp Pg(hpos.le))) :=
  fun u ↦ (projectedConvolutionGeometricHaarKernel_apply a hpos.le hs φ u).mono
    fun _ h ↦ ⟨h.1, h.2.1.symm⟩

/-- Paper: Theorem 11.4.3.6, p. 604. On the theta closure the complementary
strip operator is convolution itself. -/
theorem geometricStripKernel_on_theta (u : W(α, s)) (hu : u ∈ Θ(a, hpos.le, hs₀(hs))) :
    B(hpos.le) (Pg(hpos.le) u) = B(hpos.le) u := by
  rw [geometricProjection_apply_of_mem a hpos.le hs₀(hs) hu]

/-- Paper: Theorem 11.4.3.6, p. 604. The full-space strip trace sums the
Mellin values with full interior multiplicity and the retained count at either boundary. -/
theorem spectralStripKernel_trace (τ : ℝ≥0ˣ →ₜ* C𝔽)
    (χ : PontryaginDual C₁ → PontryaginDual C𝔽) (_hχ : IsSpectralBasepointChoice τ χ) :
    let Z := {z : PontryaginDual C₁ × ℝ × ℝ //
      z.2.1 ∈ Icc (-α) α ∧ 0 < order(χ z.1, shift(a + z.2.1, z.2.2))}
    let term := fun z : Z ↦
      (spectralStripMultiplicity α s z.val.2.1
        (order(χ z.val.1, shift(a + z.val.2.1, z.val.2.2))).untop₀.toNat : ℂ) *
          M(χ z.val.1, shift(z.val.2.1, z.val.2.2))
    Summable (fun z ↦ ‖term z‖) ∧ HasSum term (hilbertTrace nuclearOp(hpos.le)) := by
  rw [spectralKernel_sectionLift_eq τ χ _hχ]
  obtain ⟨Q, S, -, hS, hsum, htrace, htraceS⟩ :=
    spectralStripConvolution_trace (F := F) a τ _hχ.1 hpos hs φ
  have he : S = nuclearOp(hpos.le) := Subtype.ext hS
  rw [← htraceS, he] at htrace
  exact ⟨hsum, htrace⟩

/-- Paper: Theorem 11.4.3.6, p. 604. The integrable nuclear diagonal of
any singular expansion has the strip trace as its weighted integral. -/
theorem spectralStripKernel_trace_diagonal (d : SingularExpansion T(hpos.le)) :
    (∀ᵐ x ∂ν(α, s), Summable (fun j ↦ ‖diagTerm(d, j, x)‖)) ∧
      Integrable (fun x ↦ ∑' j, ‖diagTerm(d, j, x)‖) (ν(α, s)) ∧
      Integrable (fun x ↦ ∑' j, diagTerm(d, j, x)) (ν(α, s)) ∧
      (∫ x, ∑' j, diagTerm(d, j, x) ∂ν(α, s)) = hilbertTrace nuclearOp(hpos.le) := by
  exact projectedConvolution_singularDiagonal_trace a hpos.le hs φ d

end PositiveWidth

local notation "X₀" => Pgeom(0, hα, hs₀(hs))
local notation "Y₀" => Pspec(0, hα, hs₀(hs))
local notation "T₀" => (B(hα)).comp Y₀
local notation "N₀" =>
  (⟨T₀, stripTestAction_comp_spectralProjection_nuclear (F := F) 0 hα hs₀(hs) φ⟩ :
    nuclearEndomorphisms (W(α, s)))
local notation "kgeom" => globalStripGeometricKernel (F := F) 0 hα hs φ
local notation "kspec" => globalStripSpectralKernel (F := F) 0 hα hs φ

/-- Paper: Theorem 11.4.3.7, p. 604. For the untwisted theta closure the
Haar kernel of the geometric operator is the convolution kernel minus the
weighted spectral kernel multiplied by the input density. -/
theorem globalGeometricKernel_apply :
    haarAction(α, (fun p : C𝔽 × C𝔽 ↦ φ.val (p.1 * p.2⁻¹) -
      w(α, s) p.2 • globalWeightedSpectralKernel (F := F) 0 hα hs φ p), ((B(hα)).comp X₀)) := by
  have he (p : C𝔽 × C𝔽) : φ.val (p.1 * p.2⁻¹) -
      w(α, s) p.2 • globalWeightedSpectralKernel (F := F) 0 hα hs φ p = kgeom p := by
    rw [Complex.real_smul]
    rfl
  rw [funext he]
  exact fun u ↦ (projectedConvolutionGeometricHaarKernel_apply 0 hα hs φ u).mono
    fun _ h ↦ ⟨h.1, h.2.1.symm⟩

/-- Paper: Theorem 11.4.3.7, p. 604. For a nonzero test the untwisted
geometric operator is noncompact. -/
theorem globalGeometricKernel_not_compact (hφ : φ ≠ 0) :
    ¬ IsCompactOperator ((B(hα)).comp X₀) := by
  exact convolution_geometricProjection_not_compact hα hs φ hφ

/-- Paper: Theorem 11.4.3.7, p. 604. For a nonzero test the untwisted
geometric operator is nonnuclear. -/
theorem globalGeometricKernel_not_nuclear (hφ : φ ≠ 0) :
    ¬ IsNuclearOperator ((B(hα)).comp X₀) := by
  intro hn
  obtain ⟨U, hU, hc⟩ := hn.exists_isCompact_closure_image
  exact globalGeometricKernel_not_compact hα hs φ hφ
    ((isCompactOperator_iff_exists_mem_nhds_isCompact_closure_image _).mpr
      ⟨U, hU, hc⟩)

/-- Paper: Definition 11.4.3.8, p. 605. The untwisted spectral and geometric
Haar kernels are locally integrable on the product. -/
theorem globalKernels_locallyIntegrable :
    LocallyIntegrable (kspec : C𝔽 × C𝔽 → ℂ) ((μ𝔽).prod μ𝔽) ∧
      LocallyIntegrable kgeom ((μ𝔽).prod μ𝔽) := by
  let μ₂ := (μ𝔽).prod μ𝔽
  let f := projectedConvolutionSpectralHaarKernel (F := F) 0 hα hs φ
  have hw : Continuous w(α, s) := (continuous_intervalSobolevDensity (-α) α s).comp
    (continuous_logModule' m𝔽)
  have hp (y : C𝔽) : 0 < w(α, s) y := intervalSobolevDensity_pos' _ _ _ _
  have hwi : Continuous (fun y : C𝔽 ↦ (w(α, s) y)⁻¹) := hw.inv₀ fun y ↦ (hp y).ne'
  let : IsLocallyFiniteMeasure (ν'(α, s)) := IsLocallyFiniteMeasure.withDensity_ofReal hwi
  let ρ (p : C𝔽 × C𝔽) := w(α, s) p.1 * (w(α, s) p.2)⁻¹
  have hρ : Continuous ρ := (hw.comp continuous_fst).mul (hwi.comp continuous_snd)
  have hρ₀ (p : C𝔽 × C𝔽) : 0 < ρ p := mul_pos (hp p.1) (inv_pos.mpr (hp p.2))
  have hμ : (ν(α, s)).prod (ν'(α, s)) = μ₂.withDensity (fun p ↦ ENNReal.ofReal (ρ p)) := by
    rw [prod_withDensity hw.measurable.ennreal_ofReal hwi.measurable.ennreal_ofReal]
    exact congrArg μ₂.withDensity (funext fun p ↦ (ENNReal.ofReal_mul (hp p.1).le).symm)
  have hloc : LocallyIntegrable f μ₂ := by
    apply locallyIntegrable_iff.mpr
    intro K hK
    have hI := ((projectedConvolutionSpectralHaarKernel_memLp 0 hα hs φ).locallyIntegrable
      (by norm_num)).integrableOn_isCompact hK
    change Integrable f (((ν(α, s)).prod (ν'(α, s))).restrict K) at hI
    rw [hμ, restrict_withDensity hK.measurableSet] at hI
    have hfin : ∀ᵐ p ∂μ₂.restrict K, ENNReal.ofReal (ρ p) < ⊤ :=
      .of_forall fun _ ↦ ENNReal.ofReal_lt_top
    have hi := (integrable_withDensity_iff_integrable_smul' hρ.measurable.ennreal_ofReal hfin).mp hI
    have hcont : Continuous (fun p ↦ (ρ p)⁻¹) := hρ.inv₀ fun p ↦ (hρ₀ p).ne'
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hcont.continuousOn
    refine (hi.bdd_smul C hcont.aestronglyMeasurable
      ((ae_restrict_mem hK.measurableSet).mono fun p hp ↦ hC p hp)).congr (.of_forall fun p ↦ ?_)
    change (ρ p)⁻¹ • ((ENNReal.ofReal (ρ p)).toReal • f p) = f p
    rw [ENNReal.toReal_ofReal (hρ₀ p).le, smul_smul, inv_mul_cancel₀ (hρ₀ p).ne', one_smul]
  have hφ := continuous_of_bruhatSmooth ((mem_bruhatSmoothSubmodule_iff _).mp φ.property.1)
  have hconv : LocallyIntegrable (fun p : C𝔽 × C𝔽 ↦ φ.val (p.1 * p.2⁻¹)) μ₂ :=
    (hφ.comp (continuous_fst.mul continuous_snd.inv)).locallyIntegrable
  exact ⟨hloc.congr (globalStripSpectralKernel_ae 0 hα hs φ).symm, hconv.sub hloc⟩

section Diagonal

variable (U : ℕ → Set (IdeleClassGroup (𝓞 F) F))

/-- Paper: Definition 11.4.3.8, p. 605. Average a Haar kernel over the
translated product neighborhood centered at the diagonal point (x,x). -/
def haarKernelDiagonalAverage (k : C𝔽 × C𝔽 → ℂ) (n : ℕ) (x : C𝔽) : ℂ :=
  haarDiagonalAverage μ𝔽 U k n x

/-- Paper: Definition 11.4.3.8, p. 605. Changing a locally integrable Haar
kernel on a product-null set preserves each diagonal average at every center. -/
theorem haarKernelDiagonalAverage_congr {k l : C𝔽 × C𝔽 → ℂ} (heq : k =ᵐ[(μ𝔽).prod μ𝔽] l)
    (n : ℕ) (x : C𝔽) : haarKernelDiagonalAverage U k n x = haarKernelDiagonalAverage U l n x :=
  haarDiagonalAverage_congr_ae μ𝔽 U heq n x

/-- Paper: Definition 11.4.3.8, p. 605. Each product average of a locally
integrable kernel integrates over a finite rectangle at every center and is measurable in the center. -/
theorem haarKernelDiagonalAverage_integrableOn_measurable
    (hU : IsDPrimeSequence μ𝔽 U) (hc : IsCompact (closure (U 0)))
    (k : C𝔽 × C𝔽 → ℂ) (hk : LocallyIntegrable k ((μ𝔽).prod μ𝔽)) (n : ℕ) :
    (∀ x : C𝔽, IntegrableOn k ((x • U n) ×ˢ (x • U n)) ((μ𝔽).prod μ𝔽)) ∧
      Measurable (haarKernelDiagonalAverage U k n) := by
  have hcn : IsCompact (closure (U n)) :=
    hc.of_isClosed_subset isClosed_closure (closure_mono (hU.1.2.1 (Nat.zero_le n)))
  exact ⟨integrableOn_haarDiagonalAverage_rectangle μ𝔽 U hk n hcn,
    measurable_haarDiagonalAverage U hU hc k hk n⟩

/-- Paper: Definition 11.4.3.8, p. 605. The smoothed diagonal is the limit of
the product averages wherever that limit exists.
Deviation: The total function uses Lean's unspecified limit value elsewhere. -/
def haarKernelDiagonal (k : C𝔽 × C𝔽 → ℂ) (x : C𝔽) : ℂ :=
  smoothenedHaarDiagonal U k x

/-- Paper: Definition 11.4.3.8, p. 605. At a regular diagonal point, the limit
of the Haar averages equals the product-space smoothening of Appendix A. -/
theorem haarKernelDiagonal_eq_dSequenceSmoothening (k : C𝔽 × C𝔽 → ℂ) (x : C𝔽)
    (hx : (x, x) ∈ dSequenceRegularSet ((μ𝔽).prod μ𝔽) (fun n ↦ U n ×ˢ U n) k) :
    haarKernelDiagonal U k x =
      dSequenceSmoothening ((μ𝔽).prod μ𝔽) (fun n ↦ U n ×ˢ U n) k ⟨(x, x), hx⟩ := rfl

/-- Paper: Definition 11.4.3.8, p. 605. The diagonal averages and their
limits preserve constants. -/
theorem haarKernelDiagonal_const (hU : IsDPrimeSequence μ𝔽 U) (c : ℂ) (n : ℕ) (x : C𝔽) :
    haarKernelDiagonalAverage U (fun _ ↦ c) n x = c ∧ haarKernelDiagonal U (fun _ ↦ c) x = c := by
  have havg (k : ℕ) : haarKernelDiagonalAverage U (fun _ ↦ c) k x = c := by
    have hrect : (x, x) • (U k ×ˢ U k) = (x • U k) ×ˢ (x • U k) :=
      Set.prodMap_image_prod (x • ·) (x • ·) (U k) (U k)
    obtain ⟨-, -, hp, hf⟩ := hU.1.1 k
    rw [haarKernelDiagonalAverage, haarDiagonalAverage, dSequenceAverage, hrect]
    apply setAverage_const
    · rw [Measure.prod_prod, measure_smul]
      exact mul_ne_zero hp.ne' hp.ne'
    · rw [Measure.prod_prod, measure_smul]
      exact (ENNReal.mul_lt_top hf hf).ne
  refine ⟨havg n, ?_⟩
  change limUnder atTop (fun k ↦ haarKernelDiagonalAverage U (fun _ ↦ c) k x) = c
  rw [funext havg]
  exact tendsto_const_nhds.limUnder_eq

local notation "pH(" d ", " j ")" => (fun x : C𝔽 ↦ Real.sqrt (w(α, s) x) • (d).target j x)
local notation "qH(" d ", " j ")" => (fun x : C𝔽 ↦ Real.sqrt (w(α, s) x) • (d).source j x)
local notation "haarTerm(" d ", " j ", " x ")" => (((d).coeff (j : {n // (d).coeff n ≠ 0}) : ℂ) * pH(d, j) x * conj (qH(d, j) x))

section

/-- Multiplication by the square root of a positive density preserves the L² norm. -/
private theorem sqrtDensityIsometry {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (w : X → ℝ) (hw : Measurable w) (hp : ∀ x, 0 < w x) :
    let ν := μ.withDensity (fun x ↦ ENNReal.ofReal (w x))
    ∃ A : Lp ℂ 2 ν →ₗᵢ[ℂ] Lp ℂ 2 μ,
      ∀ f : Lp ℂ 2 ν, (A f : X → ℂ) =ᵐ[μ] fun x ↦ Real.sqrt (w x) • f x := by
  intro ν
  let raw (f : Lp ℂ 2 ν) (x : X) : ℂ := Real.sqrt (w x) • f x
  have hac : μ ≪ ν := withDensity_absolutelyContinuous' hw.ennreal_ofReal.aemeasurable
    (.of_forall fun x ↦ (ENNReal.ofReal_pos.mpr (hp x)).ne')
  have hmeas (f : Lp ℂ 2 ν) : StronglyMeasurable (raw f) :=
    hw.sqrt.stronglyMeasurable.smul (Lp.stronglyMeasurable f)
  have henorm (f : Lp ℂ 2 ν) : eLpNorm (raw f) 2 μ = eLpNorm f 2 ν := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) (hmeas f).aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) (Lp.aestronglyMeasurable f)]
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
    congr 1
    change (∫⁻ x, ‖raw f x‖ₑ ^ 2 ∂μ) =
      ∫⁻ x, ‖f x‖ₑ ^ 2 ∂(μ.withDensity (fun y ↦ ENNReal.ofReal (w y)))
    rw [lintegral_withDensity_eq_lintegral_mul μ hw.ennreal_ofReal
        ((Lp.stronglyMeasurable f).measurable.eNorm.pow_const 2)]
    apply lintegral_congr
    intro x
    dsimp only [raw, Pi.mul_apply]
    rw [eNorm_smul, mul_pow, Real.eNorm_eq_ofReal (Real.sqrt_nonneg _),
      ← ENNReal.ofReal_pow (Real.sqrt_nonneg _) 2, Real.sq_sqrt (hp x).le]
  let mem (f : Lp ℂ 2 ν) : MemLp (raw f) 2 μ := by
    exact (henorm f).trans_lt (Lp.memLp f).eLpNorm_lt_top
  let A (f : Lp ℂ 2 ν) : Lp ℂ 2 μ := (mem f).toLp (raw f)
  have hA (f : Lp ℂ 2 ν) : (A f : X → ℂ) =ᵐ[μ] raw f := (mem f).coeFn_toLp
  refine ⟨{ toFun := A
            map_add' := ?_
            map_smul' := ?_
            norm_map' := ?_ }, hA⟩
  · intro f g
    apply Lp.ext
    filter_upwards [hA (f + g), hA f, hA g, Lp.coeFn_add (A f) (A g),
      hac.ae_eq (Lp.coeFn_add f g)] with x hfg hf hg hsum hx
    simp only [hfg, hsum, Pi.add_apply, hf, hg, raw, hx, smul_add]
  · intro c f
    apply Lp.ext
    filter_upwards [hA (c • f), hA f, Lp.coeFn_smul c (A f),
      hac.ae_eq (Lp.coeFn_smul c f)] with x hcf hf hsmul hx
    simp only [RingHom.id_apply, hcf, hsmul, Pi.smul_apply, hf, raw, hx]
    exact smul_comm _ _ _
  · intro f
    change ‖A f‖ = ‖f‖
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (hA f), henorm]

end

/-- Paper: (11.4.3.3), p. 606. The conjugated singular tensors sum in product
Haar L² to the weighted kernel multiplied by the square root of both densities.
Multiplying this sum by the square root of the input-to-output density ratio
recovers the original Haar kernel. -/
theorem globalSpectralKernel_haar_singularExpansion (d : SingularExpansion T₀) :
    ∃ (terms : {j // d.coeff j ≠ 0} → Lp ℂ 2 ((μ𝔽).prod μ𝔽)) (S : Lp ℂ 2 ((μ𝔽).prod μ𝔽)),
      (∀ j, ∀ᵐ p ∂((μ𝔽).prod μ𝔽), terms j p = pH(d, j) p.1 * conj (qH(d, j) p.2)) ∧
      HasSum (fun j : {j // d.coeff j ≠ 0} ↦ (d.coeff j : ℂ) • terms j) S ∧
      ∀ᵐ p ∂((μ𝔽).prod μ𝔽),
        S p = Real.sqrt (w(α, s) p.1 * w(α, s) p.2) • globalWeightedSpectralKernel (F := F) 0 hα hs φ p ∧
        kspec p = Real.sqrt (w(α, s) p.2 / w(α, s) p.1) • S p := by
  let μ₂ := (μ𝔽).prod μ𝔽
  let ρ (p : C𝔽 × C𝔽) := w(α, s) p.1 * w(α, s) p.2
  have hw : Measurable w(α, s) := ((continuous_intervalSobolevDensity (-α) α s).comp
    (continuous_logModule' m𝔽)).measurable
  have hp (x : C𝔽) : 0 < w(α, s) x := intervalSobolevDensity_pos' _ _ _ _
  have hρ : (ν(α, s)).prod (ν(α, s)) = μ₂.withDensity (fun p ↦ ENNReal.ofReal (ρ p)) := by
    rw [prod_withDensity hw.ennreal_ofReal hw.ennreal_ofReal]
    exact congrArg μ₂.withDensity (funext fun p ↦ (ENNReal.ofReal_mul (hp p.1).le).symm)
  have hex := sqrtDensityIsometry μ₂ ρ ((hw.comp measurable_fst).mul (hw.comp measurable_snd))
    (fun p ↦ mul_pos (hp p.1) (hp p.2))
  dsimp only at hex
  rw [← hρ] at hex
  obtain ⟨A, hA⟩ := hex
  let J := {j // d.coeff j ≠ 0}
  let k (j : J) : L²ν(α) :=
    (sobolevSingularKernel_memLp (F := F) (d.source j) (d.target j)).toLp _
  let K := globalWeightedSpectralKernel (F := F) 0 hα hs φ
  have hac : μ𝔽 ≪ ν(α, s) := withDensity_absolutelyContinuous' hw.ennreal_ofReal.aemeasurable
    (.of_forall fun x ↦ (ENNReal.ofReal_pos.mpr (hp x)).ne')
  refine ⟨fun j ↦ A (k j), A K, ?_, ?_, ?_⟩
  · intro j
    filter_upwards [hA (k j), (hac.prod hac).ae_eq
      (sobolevSingularKernel_memLp (F := F) (d.source j) (d.target j)).coeFn_toLp] with p h₁ h₂
    rw [h₁, show k j p = d.target j p.1 * conj (d.source j p.2) from h₂]
    simp only [ρ, Real.sqrt_mul (hp p.1).le, Complex.real_smul, Complex.ofReal_mul, map_mul, Complex.conj_ofReal]
    ring
  · have h := A.toContinuousLinearMap.hasSum (spectralAmbientKernel_hasSum 0 hα hs φ d).2
    exact h.congr_fun fun j ↦ (A.map_smul (d.coeff j : ℂ) (k j)).symm
  · filter_upwards [hA K, globalSpectralKernel_eq_weight_mul 0 hα hs φ] with p h₁ h₂
    refine ⟨h₁, ?_⟩
    have hρp : ρ p = w(α, s) p.1 * w(α, s) p.2 := rfl
    rw [h₁, Real.sqrt_div (hp p.2).le, hρp, Real.sqrt_mul (hp p.1).le, smul_smul,
      ← mul_assoc, div_mul_cancel₀ _ (Real.sqrt_pos.2 (hp p.1)).ne', ← sq,
      Real.sq_sqrt (hp p.2).le]
    exact h₂

/-- The spectral square averages are independent of the chosen mixed-weight representative. -/
private theorem haarKernelDiagonalAverage_spectral_eq (n : ℕ) :
    haarKernelDiagonalAverage U kspec n =
      haarDiagonalAverage μ𝔽 U (projectedConvolutionSpectralHaarKernel 0 hα hs φ) n :=
  funext fun x ↦ haarKernelDiagonalAverage_congr U (globalStripSpectralKernel_ae 0 hα hs φ) n x

/-- On the diagonal the two square root factors give the full density. -/
private theorem spectralHaarDiagonalTerm_eq (d : SingularExpansion T₀)
    (j : {j // d.coeff j ≠ 0}) (x : C𝔽) :
    haarTerm(d, j, x) = w(α, s) x • diagTerm(d, j, x) := by
  simp only [Complex.real_smul, map_mul, Complex.conj_ofReal]
  rw [show (w(α, s) x : ℂ) = (Real.sqrt (w(α, s) x) : ℂ) ^ 2 by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (intervalSobolevDensity_pos' _ _ _ _).le]]
  ring

/-- Paper: (11.4.3.5), p. 607. For every test and admissible sequence,
the spectral and geometric averages converge almost everywhere to their singular
diagonal formulas. These formulas also identify the limits for different sequences. -/
theorem globalKernels_diagonal_tendsto (hU : IsDPrimeSequence μ𝔽 U) (hc : IsCompact (closure (U 0)))
    (d : SingularExpansion T₀) :
    ∀ᵐ x ∂μ𝔽, Summable (fun j ↦ ‖haarTerm(d, j, x)‖) ∧
      Tendsto (fun n ↦ haarKernelDiagonalAverage U kspec n x) atTop (𝓝 (∑' j, haarTerm(d, j, x))) ∧
      Tendsto (fun n ↦ haarKernelDiagonalAverage U kgeom n x) atTop (𝓝 (φ.val 1 - ∑' j, haarTerm(d, j, x))) := by
  have hw : Measurable w(α, s) := ((continuous_intervalSobolevDensity (-α) α s).comp
    (continuous_logModule' m𝔽)).measurable
  have hp (x : C𝔽) : 0 < w(α, s) x := intervalSobolevDensity_pos' _ _ _ _
  have hac : μ𝔽 ≪ ν(α, s) := withDensity_absolutelyContinuous' hw.ennreal_ofReal.aemeasurable
    (.of_forall fun x ↦ (ENNReal.ofReal_pos.mpr (hp x)).ne')
  filter_upwards [projectedConvolution_haarDiagonals hα hs φ U hU hc d,
    hac.ae_le (projectedConvolution_singularDiagonal_trace 0 hα hs φ d).1] with x hx ha
  have hsum : HasSum (fun j ↦ haarTerm(d, j, x))
      (smoothenedHaarDiagonal U (projectedConvolutionSpectralHaarKernel 0 hα hs φ) x) :=
    hx.2.2.1.congr_fun fun j ↦ by simp only [Complex.real_smul]
  refine ⟨?_, ?_, ?_⟩
  · simp only [spectralHaarDiagonalTerm_eq hα hs φ d, norm_smul, Real.norm_of_nonneg (hp x).le]
    exact ha.mul_left _
  · rw [hsum.tsum_eq]
    exact hx.1.congr fun n ↦ (congrFun (haarKernelDiagonalAverage_spectral_eq hα hs φ U n) x).symm
  · rw [hsum.tsum_eq, ← hx.2.2.2]
    exact hx.2.1

/-- Paper: (11.4.3.5), p. 607. The spectral Haar averages for every test
converge in L¹ to the differentiated spectral diagonal. -/
theorem globalSpectralKernel_diagonal_L1 (hU : IsDPrimeSequence μ𝔽 U) (hc : IsCompact (closure (U 0))) :
    (∀ n, Integrable (haarKernelDiagonalAverage U kspec n) μ𝔽) ∧
      Integrable (haarKernelDiagonal U kspec) μ𝔽 ∧
      Tendsto (fun n ↦ eLpNorm (haarKernelDiagonalAverage U kspec n - haarKernelDiagonal U kspec) 1 μ𝔽)
        atTop (𝓝 0) := by
  have havg := haarKernelDiagonalAverage_spectral_eq hα hs φ U
  have hd : haarKernelDiagonal U kspec =
      smoothenedHaarDiagonal U (projectedConvolutionSpectralHaarKernel 0 hα hs φ) := by
    funext x
    exact congrArg (limUnder atTop) (funext fun n ↦ congrFun (havg n) x)
  obtain ⟨hi, hn, ht⟩ := projectedConvolution_spectralAverage_tendsto_L1 hα hs φ U hU hc
  refine ⟨fun n ↦ (congrArg (Integrable · μ𝔽) (havg n)).mpr (hn n),
    (congrArg (Integrable · μ𝔽) hd).mpr hi, ?_⟩
  exact ht.congr fun n ↦ (congrArg₂ (fun f g ↦ eLpNorm (f - g) 1 μ𝔽) (havg n) hd).symm

local notation "away" => Disjoint (tsupport φ.val) (C₁ : Set C𝔽)
local notation "absTerm(" d ", " j ", " x ")" => (((d).coeff (j : {n // (d).coeff n ≠ 0}) : ℝ) * ‖pH(d, j) x‖ * ‖qH(d, j) x‖)

/-- Paper: Theorem 11.4.3.9, p. 607. Away from the norm-one subgroup the
absolute singular diagonal majorizes the geometric diagonal, with L¹ norm at most the nuclear norm. -/
theorem geometricKernelDiagonal_majorant (hU : IsDPrimeSequence μ𝔽 U) (hc : IsCompact (closure (U 0)))
    (hφ : away) (d : SingularExpansion T₀) :
    let g := fun x ↦ ∑' j, absTerm(d, j, x)
    (∀ᵐ x ∂μ𝔽, Summable (fun j ↦ absTerm(d, j, x)) ∧ ‖haarKernelDiagonal U kgeom x‖ ≤ g x) ∧
      Integrable g μ𝔽 ∧ (∫ x, g x ∂μ𝔽) ≤ traceNorm N₀ := by
  intro g
  let J := {j // d.coeff j ≠ 0}
  let P (j : J) := pH(d, j)
  let Q (j : J) := qH(d, j)
  let gEnorm (x : C𝔽) : ℝ≥0∞ := ∑' j : J, (d.coeff j : ℝ≥0∞) * ‖P j x‖ₑ * ‖Q j x‖ₑ
  have hb : AEMeasurable gEnorm μ𝔽 ∧
      (∀ᵐ x ∂μ𝔽, ‖haarKernelDiagonal U kgeom x‖ₑ ≤ gEnorm x) ∧
      (∫⁻ x, gEnorm x ∂μ𝔽) ≤ ENNReal.ofReal (traceNorm N₀) := by
    exact
      projectedConvolution_geometricDiagonal_majorant hα hs φ U hU hc hφ d
  have ht (j : J) (x : C𝔽) : ‖haarTerm(d, j, x)‖ = absTerm(d, j, x) := by
    let c : ℝ≥0 := d.coeff j
    change ‖(c : ℂ) * P j x * conj (Q j x)‖ = (c : ℝ) * ‖P j x‖ * ‖Q j x‖
    simp only [norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg c.coe_nonneg]
  have ha : ∀ᵐ x ∂μ𝔽, Summable (fun j : J ↦ absTerm(d, j, x)) :=
    (globalKernels_diagonal_tendsto hα hs φ U hU hc d).mono fun x hx ↦ by
      simpa only [ht] using hx.1
  have hnonneg (j : J) (x : C𝔽) : 0 ≤ absTerm(d, j, x) := by positivity
  have hg (x : C𝔽) : 0 ≤ g x := tsum_nonneg fun j ↦ hnonneg j x
  have he : (fun x ↦ ENNReal.ofReal (g x)) =ᵐ[μ𝔽] gEnorm := by
    filter_upwards [ha] with x hx
    rw [show g x = ∑' j : J, absTerm(d, j, x) from rfl, ENNReal.ofReal_tsum_of_nonneg
      (fun j ↦ hnonneg j x) hx]
    apply tsum_congr
    intro j
    have hcast (c : ℝ≥0) (u v : ℂ) :
        ENNReal.ofReal ((c : ℝ) * ‖u‖ * ‖v‖) = (c : ℝ≥0∞) * ‖u‖ₑ * ‖v‖ₑ := by
      rw [ENNReal.ofReal_mul (mul_nonneg c.coe_nonneg (norm_nonneg u)),
        ENNReal.ofReal_mul c.coe_nonneg, ENNReal.ofReal_coe_nnreal, ofReal_norm, ofReal_norm]
    exact hcast (d.coeff j) (P j x) (Q j x)
  have hlin : (∫⁻ x, ENNReal.ofReal (g x) ∂μ𝔽) ≤ ENNReal.ofReal (traceNorm N₀) :=
    (lintegral_congr_ae he).le.trans hb.2.2
  have hi : Integrable g μ𝔽 := by
    have hm : AEMeasurable g μ𝔽 := hb.1.ennreal_toReal.congr (he.mono fun x hx ↦ by
      exact (congrArg ENNReal.toReal hx.symm).trans (ENNReal.toReal_ofReal (hg x)))
    exact ⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (.of_forall hg)).mpr
      (hlin.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨?_, hi, ?_⟩
  · filter_upwards [ha, hb.2.1, he] with x hx hb' he'
    exact ⟨hx, (ENNReal.ofReal_le_ofReal_iff (hg x)).mp (by
      rw [ofReal_norm, he']
      exact hb')⟩
  · have htrace₀ : 0 ≤ traceNorm N₀ := by
      let : Norm (nuclearEndomorphisms (W(α, s))) := ⟨traceNorm⟩
      exact (traceNorm_normedSpaceCore (H := W(α, s))).norm_nonneg N₀
    apply (ENNReal.ofReal_le_ofReal_iff htrace₀).mp
    rw [ofReal_integral_eq_lintegral_ofReal hi (.of_forall hg)]
    exact hlin

local notation "densityRatioBound" =>
  Real.exp ((2 * α + s / 2) * sSup ((fun y ↦ |logNorm y|) '' U 0))
local notation "maximalMajorant(" d ")" => (fun x : C𝔽 ↦
  ∑' j : {n // (d).coeff n ≠ 0}, ((d).coeff j : ℝ≥0∞) *
    dSequenceMaximal μ𝔽 U pH(d, j) x * dSequenceMaximal μ𝔽 U qH(d, j) x)

section

/-- The logarithm of the polynomial factor in the Sobolev density has slope at most one. -/
private theorem logSobolevPolynomial_lipschitz :
    LipschitzWith 1 (fun t : ℝ ↦ Real.log (1 + t ^ 2)) := by
  have hderiv (t : ℝ) :
      HasDerivAt (fun u : ℝ ↦ Real.log (1 + u ^ 2)) (2 * t / (1 + t ^ 2)) t := by
    have hsq : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * t) t := by
      convert hasDerivAt_pow 2 t using 1
      norm_num
    exact (hsq.const_add 1).log (by positivity)
  refine lipschitzWith_of_nnNorm_deriv_le (fun t ↦ (hderiv t).differentiableAt) fun t ↦ ?_
  rw [(hderiv t).deriv]
  change |2 * t / (1 + t ^ 2)| ≤ 1
  rw [abs_div, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
    abs_of_pos (by positivity : 0 < 1 + t ^ 2), div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (|t| - 1), sq_abs t]

/-- For the symmetric interval the logarithmic Sobolev density has the indicated slope bound. -/
private theorem logSobolevDensity_sub_le {α s : ℝ} (hα : 0 ≤ α) (hs : 0 ≤ s) (u v : ℝ) :
    Real.log (intervalSobolevDensity (-α) α s v) -
        Real.log (intervalSobolevDensity (-α) α s u) ≤
      (2 * α + s / 2) * |v - u| := by
  have hlog (t : ℝ) :
      Real.log (intervalSobolevDensity (-α) α s t) =
        2 * α * |t| + s / 2 * Real.log (1 + t ^ 2) := by
    have hm : max (Real.exp (2 * (-α) * t)) (Real.exp (2 * α * t)) =
        Real.exp (2 * α * |t|) := by
      rcases le_total 0 t with ht | ht
      · rw [abs_of_nonneg ht, max_eq_right (Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hα ht]))]
      · rw [abs_of_nonpos ht, max_eq_left (Real.exp_le_exp.mpr (by nlinarith [mul_nonpos_of_nonneg_of_nonpos hα ht]))]
        congr 1
        ring
    rw [intervalSobolevDensity, hm, Real.log_mul (Real.exp_pos _).ne' (by positivity),
      Real.log_exp, Real.log_rpow (by positivity)]
  rw [hlog v, hlog u]
  have h₁ : |v| - |u| ≤ |v - u| :=
    (le_abs_self _).trans (abs_abs_sub_abs_le_abs_sub _ _)
  have h₂ : Real.log (1 + v ^ 2) - Real.log (1 + u ^ 2) ≤ |v - u| := by
    apply (le_abs_self _).trans
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using logSobolevPolynomial_lipschitz.dist_le_mul v u
  nlinarith [mul_nonneg hα (sub_nonneg.mpr h₁), mul_nonneg hs (sub_nonneg.mpr h₂)]

end

include hα hs in
/-- The Haar-to-weighted kernel factor is uniformly bounded on each averaging square. -/
private theorem spectralKernel_densityRatio_le (hU : IsDPrimeSequence μ𝔽 U)
    (hc : IsCompact (closure (U 0))) (n : ℕ) (x : C𝔽) {p : C𝔽 × C𝔽}
    (hp : p ∈ (x • U n) ×ˢ (x • U n)) :
    Real.sqrt (w(α, s) p.2 / w(α, s) p.1) ≤ densityRatioBound := by
  obtain ⟨r, hr, hr'⟩ := hp.1
  obtain ⟨t, ht, ht'⟩ := hp.2
  let δ := sSup ((fun y : C𝔽 ↦ |logNorm y|) '' U 0)
  have hb : BddAbove ((fun y : C𝔽 ↦ |logNorm y|) '' U 0) :=
    (hc.image ((continuous_logModule' m𝔽).abs)).bddAbove.mono (image_mono subset_closure)
  have hmax (y : C𝔽) (hy : y ∈ U n) : |logNorm y| ≤ δ :=
    le_csSup hb ⟨y, hU.1.2.1 (Nat.zero_le n) hy, rfl⟩
  have hl (a b : C𝔽) : logNorm (a * b) = logNorm a + logNorm b := by
    simp only [logIdeleClassNorm, map_mul, Units.val_mul, NNReal.coe_mul]
    exact Real.log_mul (NNReal.coe_pos.mpr (Units.zero_lt _)).ne'
      (NNReal.coe_pos.mpr (Units.zero_lt _)).ne'
  have hdist : |logNorm p.2 - logNorm p.1| ≤ 2 * δ := by
    change x * r = p.1 at hr'
    change x * t = p.2 at ht'
    rw [← hr', ← ht', hl, hl, add_sub_add_left_eq_sub]
    exact (abs_sub _ _).trans (by linarith [hmax r hr, hmax t ht])
  have hwp (y : C𝔽) : 0 < w(α, s) y := intervalSobolevDensity_pos' _ _ _ _
  have hs₀ := hs₀(hs)
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (div_pos (hwp p.2) (hwp p.1)),
    Real.log_div (hwp p.2).ne' (hwp p.1).ne']
  apply Real.exp_le_exp.mpr
  have h₁ := logSobolevDensity_sub_le hα hs₀ (logNorm p.1) (logNorm p.2)
  have h₂ := mul_le_mul_of_nonneg_left hdist (show 0 ≤ 2 * α + s / 2 by positivity)
  change _ ≤ (2 * α + s / 2) * δ
  linarith

/-- The strong maximal bound applies also when the supplied doubling constant gives equality. -/
private theorem spectralKernel_maximal_sq_le (hU : IsDPrimeSequence μ𝔽 U)
    (hc : IsCompact (closure (U 0))) {C : ℝ} (hC : 0 < C)
    (hbound : ∀ n, μ𝔽 (U n * (U n)⁻¹) ≤ ENNReal.ofReal C * μ𝔽 (U n))
    {f : C𝔽 → ℂ} (hf : MemLp f 2 μ𝔽) (hunit : eLpNorm f 2 μ𝔽 = 1) :
    (∫⁻ x, dSequenceMaximal μ𝔽 U f x ^ (2 : ℝ) ∂μ𝔽) ≤ ENNReal.ofReal (8 * C) := by
  refine ge_of_tendsto (x := 𝓝[Set.Ioi C] C)
    (f := fun D : ℝ ↦ ENNReal.ofReal (8 * D))
    ((ENNReal.continuous_ofReal.comp ((continuous_const (y := (8 : ℝ))).mul continuous_id)).continuousWithinAt) ?_
  filter_upwards [self_mem_nhdsWithin] with D hD
  have hCD : C < D := hD
  have hD₀ := hC.trans hCD
  have hstrict (n : ℕ) : μ𝔽 (U n * (U n)⁻¹) < ENNReal.ofReal D * μ𝔽 (U n) := by
    obtain ⟨-, -, hp, hf⟩ := hU.1.1 n
    apply (hbound n).trans_lt
    simpa only [mul_comm] using (ENNReal.mul_lt_mul_right hp.ne' hf.ne
      ((ENNReal.ofReal_lt_ofReal_iff hD₀).mpr hCD))
  have h := dSequenceMaximal_strong_global hU hc hD₀ hstrict (p := 2) (by norm_num)
    (show MemLp f (ENNReal.ofReal (2 : ℝ)) μ𝔽 by simpa using hf)
  norm_num [hunit, mul_comm] at h ⊢
  exact h

section

/-- An L² limit of finite kernel sums is bounded almost everywhere by the absolute series. -/
private theorem lpKernel_eNorm_le_sum {X J : Type*} [MeasurableSpace X] [Countable J]
    (μ : Measure X) (f : J → Lp ℂ 2 μ) (S : Lp ℂ 2 μ) (b : J → X → ℝ≥0∞)
    (h : HasSum f S) (hb : ∀ j, ∀ᵐ x ∂μ, ‖f j x‖ₑ ≤ b j x) :
    ∀ᵐ x ∂μ, ‖S x‖ₑ ≤ ∑' j, b j x := by
  obtain ⟨I, -, hI⟩ := (tendstoInMeasure_of_tendsto_Lp h).exists_seq_tendsto_ae'
  filter_upwards [hI, ae_all_iff.mpr hb,
    ae_all_iff.mpr (fun n ↦ Lp.coeFn_fun_finsetSum (I n) f)] with x hx hbx hxsum
  refine le_of_tendsto' hx.eNorm fun n ↦ ?_
  rw [hxsum n]
  exact (eNorm_sum_le_of_le _ fun j _ ↦ hbx j).trans (sum_le_tsum (I n))

/-- Normalizing a square to have mass one normalizes each coordinate separately. -/
private theorem normalizedMeasure_square {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [SFinite μ] (A : Set X) (hA : μ A ≠ 0) (hfin : μ A ≠ ⊤) :
    (((μ.prod μ) (A ×ˢ A))⁻¹ • (μ.prod μ).restrict (A ×ˢ A)) =
      ((μ A)⁻¹ • μ.restrict A).prod ((μ A)⁻¹ • μ.restrict A) := by
  rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul, ← Measure.prod_restrict,
    Measure.prod_prod, ENNReal.mul_inv (.inl hA) (.inl hfin)]

end

section

/-- The sum of the nonzero singular coefficients is the trace norm. -/
private theorem singularExpansion_tsum_coeff_enorm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (T : nuclearEndomorphisms E)
    (d : SingularExpansion T.val) :
    (∑' j : {j // d.coeff j ≠ 0}, (d.coeff j : ℝ≥0∞)) = ENNReal.ofReal (traceNorm T) := by
  let J := {j // d.coeff j ≠ 0}
  have hmem := (mem_traceClassOperators_iff_isNuclearOperator T.val).mpr T.property
  have hs : Summable (fun j : ℕ ↦ (d.coeff j : ℝ)) := by
    have h : Summable (fun j ↦ (approximationNumber T.val j) ^ (1 : ℝ)) := hmem.2
    simpa only [Real.rpow_one, ← d.coeff_eq_approximationNumber] using h
  have ht : (∑' j : ℕ, (d.coeff j : ℝ)) = traceNorm T := by
    simpa only [schattenNorm, Real.rpow_one, div_one, ← d.coeff_eq_approximationNumber] using
      schattenNorm_one_eq_traceNorm T
  have hsupport : Function.support (fun j ↦ (d.coeff j : ℝ)) ⊆ {j | d.coeff j ≠ 0} := by
    intro j hj hz
    exact hj (by simp [hz])
  change (∑' j : J, (d.coeff j : ℝ≥0∞)) = _
  calc
    _ = ∑' j : J, ENNReal.ofReal (d.coeff j : ℝ) := by simp only [ENNReal.ofReal_coe_nnreal]
    _ = ENNReal.ofReal (∑' j : J, (d.coeff j : ℝ)) :=
      (ENNReal.ofReal_tsum_of_nonneg (fun j : J ↦ (d.coeff j).2) (hs.subtype _)).symm
    _ = _ := congrArg ENNReal.ofReal ((tsum_subtype_eq_of_support_subset hsupport).trans ht)

end

section

/-- The normalized measure of an averaging square is the product of the
two normalized restrictions to its sides. -/
private theorem haarDiagonalAverage_eq_integral_normalized {G : Type*} [CommGroup G]
    [MeasurableSpace G] (μ : Measure G) [SFinite μ] (U : ℕ → Set G) (k : G × G → ℂ)
    (n : ℕ) (x : G) (hpos : μ (x • U n) ≠ 0) (hfin : μ (x • U n) ≠ ⊤) :
    let V := x • U n
    let ν := (μ V)⁻¹ • μ.restrict V
    haarDiagonalAverage μ U k n x = ∫ p, k p ∂(ν.prod ν) := by
  intro V ν
  have hprod : (x, x) • (U n ×ˢ U n) = V ×ˢ V :=
    Set.prodMap_image_prod (x • ·) (x • ·) (U n) (U n)
  rw [haarDiagonalAverage, dSequenceAverage, hprod, average_eq', Measure.restrict_apply_univ,
    normalizedMeasure_square μ V hpos hfin]

/-- The integral of a kernel bounded by a sum of absolute tensors is bounded by
the sum of the products of their one-variable integrals. -/
private theorem spectralKernel_integral_eNorm_le {X J : Type*} [MeasurableSpace X] [Countable J]
    (ν : Measure X) [SFinite ν] (k : X × X → ℂ) (P Q : J → X → ℂ) (c : J → ℝ≥0)
    (B : ℝ≥0∞) (hB : B ≠ ⊤)
    (hP : ∀ j, AEStronglyMeasurable (P j) ν) (hQ : ∀ j, AEStronglyMeasurable (Q j) ν)
    (hk : ∀ᵐ p ∂(ν.prod ν), ‖k p‖ₑ ≤ B *
      ∑' j, (c j : ℝ≥0∞) * ‖P j p.1‖ₑ * ‖Q j p.2‖ₑ) :
    ‖∫ p, (‖k p‖ : ℂ) ∂(ν.prod ν)‖ₑ ≤
      B * ∑' j, (c j : ℝ≥0∞) * (∫⁻ y, ‖P j y‖ₑ ∂ν) * (∫⁻ y, ‖Q j y‖ₑ ∂ν) := by
  let b (j : J) (p : X × X) := (c j : ℝ≥0∞) * ‖P j p.1‖ₑ * ‖Q j p.2‖ₑ
  have hb (j : J) : AEMeasurable (b j) (ν.prod ν) :=
    (((hP j).comp_fst.eNorm).const_mul _).mul (hQ j).comp_snd.eNorm
  have hnorm (z : ℂ) : ‖(‖z‖ : ℂ)‖ₑ = ‖z‖ₑ := by simp [← ofReal_norm]
  refine (eNorm_integral_le_lintegral_eNorm (μ := ν.prod ν) (fun p ↦ (‖k p‖ : ℂ))).trans ?_
  simp only [hnorm]
  refine (lintegral_mono_ae hk).trans_eq ?_
  change (∫⁻ p, B * ∑' j, b j p ∂(ν.prod ν)) = _
  rw [lintegral_const_mul' _ _ hB, lintegral_tsum hb]
  congr 1
  apply tsum_congr
  intro j
  simp only [b, mul_assoc]
  rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top, lintegral_prod_mul (hP j).eNorm (hQ j).eNorm]

end

/-- The Haar isometry and the absolute singular series bound the spectral kernel. -/
private theorem spectralKernel_eNorm_le_singularSeries (d : SingularExpansion T₀) :
    ∀ᵐ p ∂((μ𝔽).prod μ𝔽), ‖kspec p‖ₑ ≤
      ENNReal.ofReal (Real.sqrt (w(α, s) p.2 / w(α, s) p.1)) *
        ∑' j : {j // d.coeff j ≠ 0}, (d.coeff j : ℝ≥0∞) * ‖pH(d, j) p.1‖ₑ * ‖qH(d, j) p.2‖ₑ := by
  let J := {j // d.coeff j ≠ 0}
  let P (j : J) := pH(d, j)
  let Q (j : J) := qH(d, j)
  obtain ⟨terms, S, hterms, hsum, hS⟩ := globalSpectralKernel_haar_singularExpansion hα hs φ d
  let μ₂ := (μ𝔽).prod μ𝔽
  let b (j : J) (p : C𝔽 × C𝔽) := (d.coeff j : ℝ≥0∞) * ‖P j p.1‖ₑ * ‖Q j p.2‖ₑ
  have habs : ∀ᵐ p ∂μ₂, ‖S p‖ₑ ≤ ∑' j, b j p :=
    lpKernel_eNorm_le_sum μ₂ (fun j : J ↦ (d.coeff j : ℂ) • terms j) S b hsum fun j ↦ by
      filter_upwards [Lp.coeFn_smul (d.coeff j : ℂ) (terms j), hterms j] with p h₁ h₂
      have hfactor (c : ℝ≥0) (u v : ℂ) :
          ‖(c : ℂ) • (u * conj v)‖ₑ = (c : ℝ≥0∞) * ‖u‖ₑ * ‖v‖ₑ := by
        have hc' : ‖(c : ℂ)‖ₑ = (c : ℝ≥0∞) := by
          rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg c.coe_nonneg,
            ENNReal.ofReal_coe_nnreal]
        have hv : ‖conj v‖ₑ = ‖v‖ₑ := by rw [← ofReal_norm, Complex.norm_conj, ofReal_norm]
        simp only [eNorm_smul, eNorm_mul, hc', hv, mul_assoc]
      have h₂' : terms j p = P j p.1 * conj (Q j p.2) := h₂
      have he : ((d.coeff j : ℂ) • terms j : Lp ℂ 2 μ₂) p =
          (d.coeff j : ℂ) • (P j p.1 * conj (Q j p.2)) :=
        h₁.trans (congrArg (fun z : ℂ ↦ (d.coeff j : ℂ) • z) h₂')
      exact ((congrArg (fun z : ℂ ↦ ‖z‖ₑ) he).trans (hfactor (d.coeff j) _ _)).le
  filter_upwards [hS, habs] with p hp hs'
  have hcoef : ‖kspec p‖ₑ = ENNReal.ofReal (Real.sqrt (w(α, s) p.2 / w(α, s) p.1)) * ‖S p‖ₑ := by
    exact (congrArg (fun z : ℂ ↦ ‖z‖ₑ) hp.2).trans (by
      rw [eNorm_smul, Real.eNorm_eq_ofReal (Real.sqrt_nonneg _)])
  exact hcoef.le.trans (mul_le_mul' le_rfl hs')

/-- A pointwise bound for the spectral square averages from the normalized product measure. -/
private theorem spectralKernelDiagonalAverage_pointwise_bound (hU : IsDPrimeSequence μ𝔽 U)
    (hc : IsCompact (closure (U 0))) (d : SingularExpansion T₀)
    (hP : ∀ j : {j // d.coeff j ≠ 0}, MemLp pH(d, j) 2 μ𝔽)
    (hQ : ∀ j : {j // d.coeff j ≠ 0}, MemLp qH(d, j) 2 μ𝔽)
    (n : ℕ) (x : C𝔽) :
    ‖haarKernelDiagonalAverage U (fun p ↦ (‖kspec p‖ : ℂ)) n x‖ₑ ≤
      ENNReal.ofReal densityRatioBound * maximalMajorant(d) x := by
  let J := {j // d.coeff j ≠ 0}
  let P (j : J) := pH(d, j)
  let Q (j : J) := qH(d, j)
  let M := dSequenceMaximal μ𝔽 U
  let μ₂ := (μ𝔽).prod μ𝔽
  let B := ENNReal.ofReal densityRatioBound
  let b (j : J) (p : C𝔽 × C𝔽) := (d.coeff j : ℝ≥0∞) * ‖P j p.1‖ₑ * ‖Q j p.2‖ₑ
  let V := x • U n
  let R := V ×ˢ V
  let ν := (μ𝔽 V)⁻¹ • (μ𝔽).restrict V
  have hV : NullMeasurableSet V μ𝔽 := (hU.1.1 n).2.1.smul x
  have hV₀ : μ𝔽 V ≠ 0 := by
    change μ𝔽 (x • U n) ≠ 0
    rw [measure_smul]
    exact (hU.1.1 n).2.2.1.ne'
  have hV₁ : μ𝔽 V ≠ ⊤ := by
    change μ𝔽 (x • U n) ≠ ⊤
    rw [measure_smul]
    exact (hU.1.1 n).2.2.2.ne
  have hν : ν ≪ μ𝔽 := (show ν ≪ (μ𝔽).restrict V from Measure.smul_absolutelyContinuous).trans
    Measure.restrict_le_self.absolutelyContinuous
  have hν₂ : ν.prod ν ≪ μ₂ := hν.prod hν
  have hR : ∀ᵐ p ∂(ν.prod ν), p ∈ R := by
    rw [← normalizedMeasure_square μ𝔽 V hV₀ hV₁]
    exact Measure.smul_absolutelyContinuous.ae_le (ae_restrict_mem₀ (hV.prod hV))
  let k : C𝔽 × C𝔽 → ℂ := kspec
  have havg : haarKernelDiagonalAverage U (fun p ↦ (‖k p‖ : ℂ)) n x =
      ∫ p, (‖k p‖ : ℂ) ∂(ν.prod ν) :=
    haarDiagonalAverage_eq_integral_normalized μ𝔽 U (fun p ↦ (‖k p‖ : ℂ)) n x hV₀ hV₁
  have hk : ∀ᵐ p ∂(ν.prod ν), ‖k p‖ₑ ≤ B * ∑' j, b j p := by
    filter_upwards [hν₂.ae_le (spectralKernel_eNorm_le_singularSeries hα hs φ d), hR] with p hp hpR
    have hr : Real.sqrt (w(α, s) p.2 / w(α, s) p.1) ≤ densityRatioBound :=
      spectralKernel_densityRatio_le hα hs U hU hc n x hpR
    exact hp.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hr) le_rfl)
  refine (congrArg (fun z : ℂ ↦ ‖z‖ₑ) havg).le.trans ?_
  refine (spectralKernel_integral_eNorm_le ν k P Q (fun j ↦ d.coeff j) B ENNReal.ofReal_ne_top
    (fun j ↦ (hP j).aestronglyMeasurable.mono_ac hν)
    (fun j ↦ (hQ j).aestronglyMeasurable.mono_ac hν) hk).trans ?_
  refine mul_le_mul' le_rfl (tsum_le_tsum fun j ↦ ?_)
  have hmax (f : C𝔽 → ℂ) : (∫⁻ y, ‖f y‖ₑ ∂ν) ≤ M f x := by
    calc
      _ = ⨍⁻ y in V, ‖f y‖ₑ ∂μ𝔽 := (setLAverage_eq' μ𝔽 (fun y ↦ ‖f y‖ₑ) V).symm
      _ ≤ _ := le_iSup (fun m : ℕ ↦ ⨍⁻ y in x • U m, ‖f y‖ₑ ∂μ𝔽) n
  exact mul_le_mul' (mul_le_mul' le_rfl (hmax (P j))) (hmax (Q j))

/-- Paper: (11.4.3.4), p. 606. For every test, the absolute spectral average
at every index and center is bounded by the density-ratio bound times the maximal
majorant. The integral of the majorant is at most eight times the doubling
constant times the trace norm of convolution after spectral projection. -/
theorem spectralKernelDiagonalAverage_majorant (hU : IsDPrimeSequence μ𝔽 U)
    (hc : IsCompact (closure (U 0))) (C : ℝ) (hC : 0 < C)
    (hbound : ∀ n, μ𝔽 (U n * (U n)⁻¹) ≤ ENNReal.ofReal C * μ𝔽 (U n))
    (d : SingularExpansion T₀) :
    let H := maximalMajorant(d)
    AEMeasurable H μ𝔽 ∧ (∫⁻ x, H x ∂μ𝔽) ≤ ENNReal.ofReal (8 * C * traceNorm N₀) ∧
      ∀ (n : ℕ) (x : C𝔽),
        ‖haarKernelDiagonalAverage U (fun p ↦ (‖kspec p‖ : ℂ)) n x‖ₑ ≤
          ENNReal.ofReal densityRatioBound * H x := by
  intro H
  let J := {j // d.coeff j ≠ 0}
  let P (j : J) := pH(d, j)
  let Q (j : J) := qH(d, j)
  let M := dSequenceMaximal μ𝔽 U
  let D := ENNReal.ofReal (8 * C)
  have hw : Measurable w(α, s) := ((continuous_intervalSobolevDensity (-α) α s).comp
    (continuous_logModule' m𝔽)).measurable
  obtain ⟨A, hA⟩ := sqrtDensityIsometry μ𝔽 w(α, s) hw (fun y ↦ intervalSobolevDensity_pos' _ _ _ (logNorm y))
  have hunit (u : W(α, s)) (hu : ‖u‖ = 1) :
      let f (x : C𝔽) := Real.sqrt (w(α, s) x) • u x
      MemLp f 2 μ𝔽 ∧ eLpNorm f 2 μ𝔽 = 1 := by
    intro f
    have he : (A u : C𝔽 → ℂ) =ᵐ[μ𝔽] f := hA u
    refine ⟨MemLp.ae_eq he (Lp.memLp (A u)), ?_⟩
    rw [← eLpNorm_congr_ae he, ← Lp.eNorm_def, ← ofReal_norm, A.norm_map, hu, ENNReal.ofReal_one]
  have hP (j : J) := hunit (d.target j) (d.orthonormal_target.norm_eq_one j)
  have hQ (j : J) := hunit (d.source j) (d.orthonormal_source.norm_eq_one j)
  have hPm (j : J) : AEMeasurable (M (P j)) μ𝔽 :=
    dSequenceMaximal_aemeasurable hU.1 hc ((hP j).1.locallyIntegrable (by norm_num))
  have hQm (j : J) : AEMeasurable (M (Q j)) μ𝔽 :=
    dSequenceMaximal_aemeasurable hU.1 hc ((hQ j).1.locallyIntegrable (by norm_num))
  have hM (j : J) : (∫⁻ x, M (P j) x * M (Q j) x ∂μ𝔽) ≤ D := by
    have hp := spectralKernel_maximal_sq_le U hU hc hC hbound (hP j).1 (hP j).2
    have hq := spectralKernel_maximal_sq_le U hU hc hC hbound (hQ j).1 (hQ j).2
    refine (ENNReal.lintegral_mul_le_Lp_mul_Lq μ𝔽 Real.HolderConjugate.two_two (hPm j) (hQm j)).trans ?_
    calc
      _ ≤ D ^ (1 / 2 : ℝ) * D ^ (1 / 2 : ℝ) :=
        mul_le_mul' (ENNReal.rpow_le_rpow hp (by norm_num)) (ENNReal.rpow_le_rpow hq (by norm_num))
      _ = D := by rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num),
        show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, ENNReal.rpow_one]
  have hmeas (j : J) : AEMeasurable
      (fun x ↦ (d.coeff j : ℝ≥0∞) * M (P j) x * M (Q j) x) μ𝔽 :=
    ((hPm j).const_mul _).mul (hQm j)
  refine ⟨AEMeasurable.tsum hmeas, ?_, ?_⟩
  · change (∫⁻ x, ∑' j : J, (d.coeff j : ℝ≥0∞) * M (P j) x * M (Q j) x ∂μ𝔽) ≤ _
    rw [lintegral_tsum hmeas]
    calc
      _ = ∑' j : J, (d.coeff j : ℝ≥0∞) * ∫⁻ x, M (P j) x * M (Q j) x ∂μ𝔽 := by
        simp only [mul_assoc, lintegral_const_mul' _ _ ENNReal.coe_ne_top]
      _ ≤ ∑' j : J, (d.coeff j : ℝ≥0∞) * D :=
        tsum_le_tsum fun j ↦ mul_le_mul' le_rfl (hM j)
      _ = _ := by
        rw [ENNReal.tsum_mul_right, singularExpansion_tsum_coeff_enorm N₀ d]
        change ENNReal.ofReal (traceNorm N₀) * ENNReal.ofReal (8 * C) = _
        rw [← ENNReal.ofReal_mul' (by positivity : 0 ≤ 8 * C), mul_comm]
  · exact spectralKernelDiagonalAverage_pointwise_bound hα hs φ U hU hc d
      (fun j ↦ (hP j).1) (fun j ↦ (hQ j).1)

/-- Paper: Theorem 11.4.3.9, p. 607. For all sufficiently large indices, the
absolute geometric averages at every center are bounded by the integrable
majorant of (11.4.3.4) times the density-ratio bound. -/
theorem geometricKernelDiagonalAverage_majorant (hU : IsDPrimeSequence μ𝔽 U) (hc : IsCompact (closure (U 0)))
    (hφ : away) (d : SingularExpansion T₀) :
    let B := densityRatioBound
    let H := maximalMajorant(d)
    AEMeasurable H μ𝔽 ∧ (∫⁻ x, ENNReal.ofReal B * H x ∂μ𝔽) < ⊤ ∧
      ∀ᶠ n in atTop, ∀ x : C𝔽,
        ‖haarKernelDiagonalAverage U (fun p ↦ (‖kgeom p‖ : ℂ)) n x‖ₑ ≤ ENNReal.ofReal B * H x := by
  have bound := projectedConvolution_geometricAverage_majorant (F := F) hα hs φ U hU hc hφ d
  dsimp only at bound ⊢
  simp only [Complex.real_smul]
  refine ⟨bound.1, bound.2.1, ?_⟩
  filter_upwards [bound.2.2] with n hn
  intro x
  refine le_trans ?_ (hn x)
  have hk : kgeom = projectedConvolutionGeometricHaarKernel 0 hα hs φ := rfl
  have rect : (x, x) • (U n ×ˢ U n) = (x • U n) ×ˢ (x • U n) :=
    Set.prodMap_image_prod (x • ·) (x • ·) (U n) (U n)
  rw [← hk, haarKernelDiagonalAverage, haarDiagonalAverage, dSequenceAverage, rect,
    average_eq', laverage_eq']
  have norm_cast (z : ℂ) : ‖(‖z‖ : ℂ)‖ₑ = ‖z‖ₑ := by simp [← ofReal_norm]
  simpa only [norm_cast] using
    (eNorm_integral_le_lintegral_eNorm (μ := _) (fun p : C𝔽 × C𝔽 ↦ (‖kgeom p‖ : ℂ)))

/-- Paper: Theorem 11.4.3.9, p. 607. For tests supported away from norm one,
the geometric Haar averages eventually belong to L¹ and converge there to the smoothed diagonal. -/
theorem geometricKernelDiagonal_L1 (hU : IsDPrimeSequence μ𝔽 U) (hc : IsCompact (closure (U 0)))
    (hφ : away) :
    (∀ᶠ n in atTop, Integrable (haarKernelDiagonalAverage U kgeom n) μ𝔽) ∧
      Integrable (haarKernelDiagonal U kgeom) μ𝔽 ∧
      Tendsto (fun n ↦ eLpNorm (haarKernelDiagonalAverage U kgeom n - haarKernelDiagonal U kgeom) 1 μ𝔽)
        atTop (𝓝 0) := by
  obtain ⟨hdiag, havg, hlim⟩ := projectedConvolution_geometricAverage_tendsto_L1 hα hs φ U hU hc hφ
  exact ⟨havg, hdiag, hlim⟩

/-- Paper: Theorem 11.4.3.9, p. 607. The integral of the differentiated
untwisted geometric Haar kernel is the negative full-space spectral trace. -/
theorem integral_geometricKernelDiagonal (hU : IsDPrimeSequence μ𝔽 U) (hc : IsCompact (closure (U 0)))
    (hφ : away) : (∫ x, haarKernelDiagonal U kgeom x ∂μ𝔽) = -hilbertTrace N₀ := by
  obtain ⟨d⟩ := nonempty_kernelSingularExpansion T₀
    (stripTestAction_comp_spectralProjection_nuclear 0 hα hs₀(hs) φ)
  let f (x : C𝔽) : ℂ := ∑' j, diagTerm(d, j, x)
  have hzero : φ.val 1 = 0 := notMem_support.mp fun h ↦
    Set.disjoint_left.mp hφ (subset_tsupport _ h) (Subgroup.one_mem _)
  have hdiag : haarKernelDiagonal U kgeom =ᵐ[μ𝔽] fun x ↦ -(w(α, s) x • f x) := by
    filter_upwards [globalKernels_diagonal_tendsto hα hs φ U hU hc d] with x hx
    calc
      haarKernelDiagonal U kgeom x = φ.val 1 - ∑' j, haarTerm(d, j, x) := hx.2.2.limUnder_eq
      _ = -(w(α, s) x • f x) := by
        simp only [hzero, zero_sub, spectralHaarDiagonalTerm_eq hα hs φ d, tsum_const_smul'', f]
  have hw : Measurable w(α, s) := ((continuous_intervalSobolevDensity (-α) α s).comp
    (continuous_logModule' m𝔽)).measurable
  have hweight (x : C𝔽) : (ENNReal.ofReal (w(α, s) x)).toReal = w(α, s) x :=
    ENNReal.toReal_ofReal (intervalSobolevDensity_pos' _ _ _ _).le
  have hmeasure : (∫ x, f x ∂ν(α, s)) = ∫ x, w(α, s) x • f x ∂μ𝔽 := by
    simpa only [hweight] using
      (integral_withDensity_eq_integral_toReal_smul (μ := μ𝔽) hw.ennreal_ofReal
        (.of_forall fun _ ↦ ENNReal.ofReal_lt_top) f)
  rw [integral_congr_ae hdiag, integral_neg, ← hmeasure]
  exact congrArg Neg.neg (projectedConvolution_singularDiagonal_trace 0 hα hs φ d).2.2.2

end Diagonal

end MeasurableKernels

end RiemannMasullo
