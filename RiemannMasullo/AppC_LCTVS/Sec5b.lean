module

public import RiemannMasullo.AppC_LCTVS.Sec5a
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
public import Mathlib.MeasureTheory.VectorMeasure.WithDensity
public import Mathlib.Topology.LocallyFinsupp
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Tietze
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Thickening
import RiemannMasullo.ForMathlib.Analysis.Calculus.Deriv.Weak
import RiemannMasullo.ForMathlib.Analysis.Complex.RectangleIntegral
import RiemannMasullo.ForMathlib.Analysis.LocallyConvex.HahnBanach
import RiemannMasullo.ForMathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Analysis.Normed.Module.Connected
import RiemannMasullo.ForMathlib.Analysis.LocallyConvex.WeakSpace
import RiemannMasullo.ForMathlib.MeasureTheory.VectorMeasure.Integral

/-!
# Holomorphic and meromorphic vector-valued functions

Masullo, Appendix C, §§C.5.2–C.5.4. Functions on a subset of the plane are
represented by ambient functions restricted to that subset.
-/

@[expose] public noncomputable section

open Bornology Filter Function MeasureTheory Set Topology
open scoped ContDiff

namespace RiemannMasullo

attribute [local instance] IsTopologicalAddGroup.rightUniformSpace

section Holomorphy

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
variable {Ω : Set ℂ}

/-- Paper: Definition C.5.2.1(1), p. 964. Weak continuity is continuity after
evaluation by each continuous complex-linear functional. -/
def WeaklyContinuousOn (f : ℂ → E) (Ω : Set ℂ) : Prop :=
  ∀ φ : StrongDual ℂ E, ContinuousOn (φ ∘ f) Ω

/-- Paper: Definition C.5.2.1(1), p. 964. Testing continuity against the continuous
dual is equivalent to continuity into the weak topology. -/
theorem weaklyContinuousOn_iff_toWeakSpace (f : ℂ → E) :
    WeaklyContinuousOn f Ω ↔ ContinuousOn (toWeakSpace ℂ E ∘ f) Ω := by
  constructor
  · intro hf
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact WeakBilin.continuous_of_continuous_eval (topDualPairing ℂ E).flip
      fun φ ↦ (hf φ).domRestrict
  · intro hf φ
    exact (WeakBilin.eval_continuous (topDualPairing ℂ E).flip φ).comp_continuousOn hf

/-- Paper: Definition C.5.2.1(2), p. 964. Each scalar evaluation has continuous
complex derivatives through order `k`.
Deviation: Order zero is also defined and gives weak continuity. -/
def WeaklyContDiffOrderOn (k : ℕ) (f : ℂ → E) (Ω : Set ℂ) : Prop :=
  ∀ φ : StrongDual ℂ E, ContDiffOn ℂ k (φ ∘ f) Ω

/-- Paper: Definition C.5.2.1(3), p. 964. Weak holomorphy is weak differentiability
over the complex field as in §C.5.1. -/
abbrev WeaklyHolomorphicOn (f : ℂ → E) (Ω : Set ℂ) : Prop :=
  WeaklyDifferentiableOn ℂ f Ω

/-- Paper: Definition C.5.2.1(1–3), p. 964. Scalar testing on the complex line
recovers ordinary continuity, complex smoothness of the specified order, and holomorphy.
Deviation: This is a sanity check for the three weak definitions. -/
theorem weakComplexRegularity_iff (f : ℂ → ℂ) (k : ℕ) :
    (WeaklyContinuousOn f Ω ↔ ContinuousOn f Ω) ∧
      (WeaklyContDiffOrderOn k f Ω ↔ ContDiffOn ℂ k f Ω) ∧
      (WeaklyHolomorphicOn f Ω ↔ DifferentiableOn ℂ f Ω) := by
  refine ⟨⟨fun h ↦ h (ContinuousLinearMap.id ℂ ℂ), ?_⟩,
    ⟨fun h ↦ h (ContinuousLinearMap.id ℂ ℂ), ?_⟩,
    ⟨fun h ↦ h (ContinuousLinearMap.id ℂ ℂ), ?_⟩⟩
  · exact fun hf φ ↦ φ.continuous.comp_continuousOn hf
  · exact fun hf φ ↦ φ.contDiff.comp_contDiffOn hf
  · exact fun hf φ ↦ φ.differentiable.comp_differentiableOn hf

variable [ContinuousSMul ℂ E]

/-- Paper: Definition C.5.2.1(4), p. 964. Holomorphy is differentiability over
the complex field with values in the given topological vector space. -/
abbrev VectorHolomorphicOn (f : ℂ → E) (Ω : Set ℂ) : Prop :=
  DifferentiableOn ℂ f Ω

/-- Paper: (C.5.2.1), p. 965. On an open set, holomorphy means the complex
difference quotients have a limit in the target at every point. -/
theorem vectorHolomorphicOn_iff_tendsto (hΩ : IsOpen Ω) [IsTopologicalAddGroup E]
    (f : ℂ → E) :
    VectorHolomorphicOn f Ω ↔ ∀ z ∈ Ω, ∃ v : E,
      Tendsto (fun w ↦ (w - z)⁻¹ • (f w - f z)) (𝓝[≠] z) (𝓝 v) := by
  have slope_iff (z : ℂ) (v : E) : HasDerivAt f v z ↔
      Tendsto (fun w ↦ (w - z)⁻¹ • (f w - f z)) (𝓝[≠] z) (𝓝 v) := by
    rw [hasDerivAt_iff_hasFDerivAt, ← hasFDerivWithinAt_univ,
      ← hasFDerivWithinAt_sdiff_singleton_self, ← Set.compl_eq_univ_sdiff,
      hasFDerivWithinAt_iff_isLittleOTVS]
    change (fun w ↦ f w - f z - (w - z) • v) =o[ℂ; 𝓝[≠] z] (fun w ↦ w - z) ↔ _
    rw [Asymptotics.isLittleOTVS_iff_tendsto_inv_smul (by
      filter_upwards with w hw
      simp [sub_eq_zero.mp hw])]
    conv_rhs => rw [← tendsto_sub_nhds_zero_iff]
    apply tendsto_congr'
    filter_upwards [eventually_mem_nhdsWithin] with w hw
    simp [smul_sub, inv_smul_smul₀ (sub_ne_zero.mpr hw)]
  constructor
  · intro hf z hz
    obtain ⟨L, hL⟩ := hf z hz
    exact ⟨L 1, (slope_iff z _).mp (hL.hasFDerivAt (hΩ.mem_nhds hz)).hasDerivAt⟩
  · intro hf z hz
    obtain ⟨v, hv⟩ := hf z hz
    exact ⟨_, ((slope_iff z v).mpr hv).hasFDerivAt.hasFDerivWithinAt⟩

omit [ContinuousSMul ℂ E] in
/-- A continuous linear map sends the derivative of a vector-valued holomorphic
function to the derivative of the composite. -/
private theorem VectorHolomorphicOn.hasDerivAt_comp
    [IsTopologicalAddGroup E] {F : Type*} [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
    [IsTopologicalAddGroup F] [ContinuousSMul ℂ F] {f : ℂ → E}
    (hf : VectorHolomorphicOn f Ω) (hΩ : IsOpen Ω) (j : E →L[ℂ] F) (x : Ω) :
    HasDerivAt (j ∘ f) (j (deriv f x)) (x : ℂ) := by
  have h := hf.hasFDerivAt (hΩ.mem_nhds x.property)
  have hj : HasFDerivAt (j ∘ f) (j.comp (fderiv ℂ f x)) (x : ℂ) := by
    apply HasFDerivAt.of_isLittleOTVS
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, map_sub]
      using j.isBigOTVS_comp.trans_isLittleOTVS h.isLittleOTVS
  exact hj.hasDerivAt

/-- Paper: Remark C.5.2.2, p. 965. On a complex domain, holomorphy agrees with
the strong continuous differential of §C.5.1 in one complex variable. -/
theorem vectorHolomorphicOn_iff_vectorContDiffOn (hΩ : IsOpen Ω) (hconn : IsConnected Ω)
    [IsTopologicalAddGroup E] [T2Space E] [PolynormableSpace ℂ E] (f : ℂ → E) :
    VectorHolomorphicOn f Ω ↔ VectorContDiffOn (k := ℂ) Ω f := by
  clear hconn
  have scalar_remainder (x : Ω) (v : E) (φ : StrongDual ℂ E) :
      HasDerivWithinAt (φ ∘ f) (φ v) Ω (x : ℂ) ↔
        Tendsto (fun y : ℂ ↦ ((‖y - (x : ℂ)‖⁻¹ : ℝ) : ℂ) *
          (φ (f y) - φ (f x) - (y - (x : ℂ)) * φ v))
          (𝓝[Ω \ {(x : ℂ)}] (x : ℂ)) (𝓝 0) := by
    rw [hasDerivWithinAt_iff_hasFDerivWithinAt, ← hasFDerivWithinAt_sdiff_singleton_self,
      ← hasDerivWithinAt_iff_hasFDerivWithinAt, hasDerivWithinAt_iff_tendsto]
    conv_rhs => rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [Function.comp_apply, smul_eq_mul, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg _)]
  let ev (φ : StrongDual ℂ E) : PettisWeakCompletion E →L[ℂ] ℂ := WeakBilin.eval _ φ
  have heval (φ : StrongDual ℂ E) (v : E) : ev φ (toPettisWeakCompletion E v) = φ v := rfl
  let remainder (D : Ω × ℂ → E) (x : Ω) (y : ℂ) : PettisWeakCompletion E :=
    ((‖y - (x : ℂ)‖⁻¹ : ℝ) : ℂ) •
      (toPettisWeakCompletion E (f y) - toPettisWeakCompletion E (f x) -
        (toPettisWeakCompletion E ∘ D) (x, y - (x : ℂ)))
  constructor
  · intro hf
    have hcontinuous : Continuous (fun x : Ω ↦ deriv f x) := by
      rw [continuous_iff_continuousAt]
      intro x
      apply ((PolynormableSpace.withSeminorms ℂ E).tendsto_nhds _ _).2
      intro p ε hε
      -- Put the seminorm topology on a copy of E and pass to its Banach completion.
      let e : ULift.{0} E ≃ₗ[ℂ] E := ULift.moduleEquiv
      let q : Seminorm ℂ (ULift.{0} E) := p.val.comp e.toLinearMap
      let group : SeminormedAddCommGroup (ULift.{0} E) := q.toSeminormedAddCommGroup
      let : UniformSpace (ULift.{0} E) := group.toUniformSpace
      let : TopologicalSpace (ULift.{0} E) := group.toUniformSpace.toTopologicalSpace
      let : NormedSpace ℂ (ULift.{0} E) := ⟨fun c v ↦ (map_smul_eq_mul q c v).le⟩
      let j₀ := UniformSpace.Completion.toComplL (S := ℂ) (α := ULift.{0} E)
      have he : Continuous e.symm := by
        rw [continuous_iff_continuousAt]
        intro v
        apply Metric.tendsto_nhds.mpr
        intro r hr
        have hp : Continuous (fun y : E ↦ p.val (y - v)) :=
          p.property.comp (continuous_id.sub continuous_const)
        simp only [dist_eq_norm, ← map_sub]
        change ∀ᶠ y : E in 𝓝 v, p.val (y - v) < r
        exact (hp.continuousAt (x := v)).eventually_lt continuousAt_const (by simpa using hr)
      let j : E →L[ℂ] UniformSpace.Completion (ULift.{0} E) :=
        ⟨j₀.toLinearMap.comp e.symm.toLinearMap, j₀.continuous.comp he⟩
      have hg : DifferentiableOn ℂ (j ∘ f) Ω := fun y hy ↦
        (hf.hasDerivAt_comp hΩ j ⟨y, hy⟩).differentiableAt.differentiableWithinAt
      have hj (y : Ω) : deriv (j ∘ f) y = j (deriv f y) := (hf.hasDerivAt_comp hΩ j y).deriv
      have ht : Continuous (fun y : Ω ↦ j (deriv f y)) :=
        (continuousOn_iff_continuous_domRestrict.mp (hg.deriv hΩ).continuousOn).congr
          fun y ↦ hj y
      filter_upwards [Metric.tendsto_nhds.mp (ht.continuousAt (x := x)) ε hε] with y hy
      rw [dist_eq_norm, ← map_sub] at hy
      change ‖(↑(e.symm (deriv f y - deriv f x)) : UniformSpace.Completion (ULift.{0} E))‖ < ε at hy
      rwa [UniformSpace.Completion.norm_coe] at hy
    let D : Ω × ℂ → E := fun p ↦ p.2 • deriv f p.1
    have hD : Continuous D := continuous_snd.smul (hcontinuous.comp continuous_fst)
    refine ⟨D, hD, continuous_toPettisWeakCompletion.comp hD, fun x ↦ ?_⟩
    refine ⟨⟨(toPettisWeakCompletion E).comp
      ((LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight (deriv f x)), fun _ ↦ rfl⟩, ?_⟩
    apply (WeakBilin.tendsto_iff_forall_eval_tendsto _ injective_id).2
    intro φ
    change Tendsto (fun y ↦ ev φ (remainder D x y)) (𝓝[Ω \ {(x : ℂ)}] (x : ℂ)) (𝓝 (ev φ 0))
    simpa only [remainder, D, Function.comp_apply, map_zero, map_sub, map_smul, heval,
      smul_eq_mul] using (scalar_remainder x _ φ).mp (hf.hasDerivAt_comp hΩ φ x).hasDerivWithinAt
  · rintro ⟨D, hD, _, hweak⟩
    let d : Ω → E := fun x ↦ D (x, 1)
    have hd : Continuous d := hD.comp (continuous_id.prodMk continuous_const)
    have hscalar (φ : StrongDual ℂ E) (x : Ω) :
        HasDerivAt (φ ∘ f) (φ (d x)) (x : ℂ) := by
      obtain ⟨⟨L, hL⟩, hrem⟩ := hweak x
      have hdir (w : ℂ) : ev φ (toPettisWeakCompletion E (D (x, w))) = w * φ (d x) := by
        change ev φ ((toPettisWeakCompletion E ∘ D) (x, w)) = _
        rw [hL w, show L w = w • L 1 by rw [← map_smul, smul_eq_mul, mul_one], ← hL 1,
          map_smul, Function.comp_apply, heval, smul_eq_mul]
      apply HasDerivWithinAt.hasDerivAt _ (hΩ.mem_nhds x.property)
      apply (scalar_remainder x _ φ).mpr
      have h := (WeakBilin.tendsto_iff_forall_eval_tendsto _ injective_id).mp hrem φ
      change Tendsto (fun y ↦ ev φ (remainder D x y)) _ (𝓝 (ev φ 0)) at h
      simpa only [Function.comp_apply, remainder, map_zero, map_smul, map_sub, hdir, heval,
        smul_eq_mul] using h
    apply (vectorHolomorphicOn_iff_tendsto hΩ f).2
    intro z hz
    let x : Ω := ⟨z, hz⟩
    refine ⟨d x, ((PolynormableSpace.withSeminorms ℂ E).tendsto_nhds _ _).2 ?_⟩
    intro p ε hε
    have hnear : ∀ᶠ y : Ω in 𝓝 x, p.val (d y - d x) < ε / 2 :=
      (p.property.comp (hd.sub continuous_const)).continuousAt.eventually_lt
        continuousAt_const (by simpa [d] using half_pos hε)
    obtain ⟨r, hr, hcontrol⟩ := Metric.eventually_nhds_iff.mp hnear
    have hnear' : Ω ∩ Metric.ball z r ∈ 𝓝 z :=
      inter_mem (hΩ.mem_nhds hz) (Metric.ball_mem_nhds z hr)
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hnear'
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds z hδ),
      self_mem_nhdsWithin] with w hw hwz
    have hwz' : w - z ≠ 0 := sub_ne_zero.mpr hwz
    obtain ⟨φ, hφ, heq⟩ := exists_dual_norm_eq_seminorm p.val p.property
      ((w - z)⁻¹ • (f w - f z) - d x)
    -- Estimate the scalar remainder using a functional attaining its seminorm.
    let g (y : ℂ) := φ (f y) - y * φ (d x)
    have hg (y : ℂ) (hy : y ∈ Metric.ball z δ) :
        HasDerivAt g (φ (d ⟨y, (hball hy).1⟩ - d x)) y := by
      simpa [g, Pi.sub_def, Function.comp_apply, map_sub] using
        (hscalar φ ⟨y, (hball hy).1⟩).sub ((hasDerivAt_id' y).mul_const (φ (d x)))
    have hmean : ‖g w - g z‖ ≤ ε / 2 * ‖w - z‖ :=
      (convex_ball z δ).norm_image_sub_le_of_norm_deriv_le
        (fun y hy ↦ (hg y hy).differentiableAt) (fun y hy ↦ by
          rw [(hg y hy).deriv]
          exact (hφ _).trans (hcontrol (y := ⟨y, (hball hy).1⟩) (hball hy).2).le)
        (Metric.mem_ball_self hδ) hw
    rw [← heq]
    have hquot : φ ((w - z)⁻¹ • (f w - f z) - d x) = (w - z)⁻¹ • (g w - g z) := by
      simp only [g, map_sub, map_smul, smul_eq_mul]
      field_simp [hwz']
      ring
    rw [hquot, norm_smul, norm_inv]
    apply lt_of_le_of_lt _ (half_lt_self hε)
    exact (inv_mul_le_iff₀ (norm_pos_iff.mpr hwz')).2 (by simpa [mul_comm] using hmean)

end Holomorphy

/-! Remark C.5.2.3, p. 965, records Grothendieck's name “strongly differentiable”
for the complex differentiability of Definition C.5.2.1(4). -/

/-- Paper: Arc convention before Theorem C.5.2.4, p. 965. A finite partition
of the parameter interval into closed pieces witnesses piecewise continuous differentiability. -/
def IsPiecewiseC1OnUnitInterval {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (p : C(ℝ, V)) : Prop :=
  ∃ (n : ℕ) (t : Fin (n + 1) → ℝ),
    StrictMono t ∧ t 0 = 0 ∧ t (Fin.last n) = 1 ∧
      ∀ i : Fin n, ContDiffOn ℝ 1 p (Icc (t i.castSucc) (t i.succ))

/-- Paper: Arc convention before Theorem C.5.2.4, p. 965. A parametrized piecewise
continuously differentiable arc can have distinct endpoints.
Deviation: The parameter interval is normalized to `[0, 1]` and the map is extended
continuously to the real line. -/
structure ComplexArc where
  toContinuousMap : C(ℝ, ℂ)
  piecewiseContDiff : IsPiecewiseC1OnUnitInterval toContinuousMap

/-- Paper: Arc convention before Theorem C.5.2.4, p. 965. The trace is the image
of the parameter interval. -/
def ComplexArc.trace (γ : ComplexArc) : Set ℂ :=
  γ.toContinuousMap '' Icc 0 1

/-- Paper: Arc convention before Theorem C.5.2.4, p. 965. The contour measure is the
pushforward of the complex velocity times Lebesgue measure on the parameter interval. -/
def ComplexArc.measure (γ : ComplexArc) : ComplexMeasure ℂ :=
  ((volume.restrict (Icc (0 : ℝ) 1)).withDensityᵥ
    (deriv (fun t ↦ γ.toContinuousMap t))).map γ.toContinuousMap

/-- Paper: Arc convention before Theorem C.5.2.4, p. 965. The total variation
of the contour measure is at most the integral of speed along the parametrization. -/
theorem ComplexArc.variation_le_length (γ : ComplexArc) :
    γ.measure.variation univ ≤ ∫⁻ t in Icc (0 : ℝ) 1, ‖deriv γ.toContinuousMap t‖ₑ := by
  let μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  let v : ℝ → ℂ := deriv γ.toContinuousMap
  change ((μ.withDensityᵥ v).map γ.toContinuousMap).variation univ ≤ ∫⁻ t, ‖v t‖ₑ ∂μ
  calc
    _ ≤ ((μ.withDensityᵥ v).variation.map γ.toContinuousMap) univ :=
      VectorMeasure.variation_map_le _
    _ = (μ.withDensityᵥ v).variation univ := by
      rw [Measure.map_apply γ.toContinuousMap.continuous.measurable MeasurableSet.univ,
        preimage_univ]
    _ ≤ _ := by
      by_cases hv : Integrable v μ
      · rw [Measure.variation_withDensityᵥ hv, withDensity_apply _ MeasurableSet.univ,
          Measure.restrict_univ]
      · simp only [Measure.withDensityᵥ, dif_neg hv, VectorMeasure.variation_zero, zero_apply,
          zero_le]

/-- Paper: Contour convention before Theorem C.5.2.4, p. 965. A closed parametrized
piecewise continuously differentiable contour has equal endpoints. -/
structure ComplexContour where
  toContinuousMap : C(ℝ, ℂ)
  closed : toContinuousMap 1 = toContinuousMap 0
  piecewiseContDiff : ∃ (n : ℕ) (t : Fin (n + 1) → ℝ),
    StrictMono t ∧ t 0 = 0 ∧ t (Fin.last n) = 1 ∧
      ∀ i : Fin n, ContDiffOn ℝ 1 toContinuousMap (Icc (t i.castSucc) (t i.succ))

/-- Forget the endpoint condition of a closed contour. -/
def ComplexContour.toArc (γ : ComplexContour) : ComplexArc :=
  ⟨γ.toContinuousMap, γ.piecewiseContDiff⟩

/-- Paper: Contour convention before Theorem C.5.2.4, p. 965. A closed contour has
the trace of its parametrized arc. -/
def ComplexContour.trace (γ : ComplexContour) : Set ℂ := γ.toArc.trace

/-- Paper: Contour convention before Theorem C.5.2.4, p. 965. Integration around a
closed contour uses the measure of its parametrized arc. -/
def ComplexContour.measure (γ : ComplexContour) : ComplexMeasure ℂ := γ.toArc.measure

/-- The arc measure bound specialized to closed contours. -/
theorem ComplexContour.variation_le_length (γ : ComplexContour) :
    γ.measure.variation univ ≤ ∫⁻ t in Icc (0 : ℝ) 1, ‖deriv γ.toContinuousMap t‖ₑ :=
  γ.toArc.variation_le_length

/-- Paper: Winding number notation in Theorem C.5.4.1, p. 971. The winding number
off the trace is expressed by its normalized scalar contour integral.
Deviation: It is represented by its value in `ℂ`. -/
def ComplexContour.index (γ : ComplexContour) (z : ℂ) : ℂ :=
  (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
    (PettisMeasure.complex γ.measure).scalarIntegral (fun w ↦ (w - z)⁻¹)

/-- Paper: Contours in Theorem C.5.2.4, p. 965. A positively oriented simple
contour is injective before the repeated endpoint and has index zero or one off its trace. -/
def PositiveSimpleContour :=
  { γ : ComplexContour // InjOn γ.toContinuousMap (Ico 0 1) ∧
    ∀ z ∉ γ.trace, γ.index z = 0 ∨ γ.index z = 1 }

/-- Paper: Contour interior in Theorem C.5.2.4, p. 965. The interior of a positively
oriented simple contour consists of points off the trace with index one. -/
def PositiveSimpleContour.interior (γ : PositiveSimpleContour) : Set ℂ :=
  {z | z ∉ γ.val.trace ∧ γ.val.index z = 1}

/-- Paper: Contours in Theorem C.5.2.4, p. 965. The counterclockwise round circle has
the usual trace and interior, and its velocity measure gives the reciprocal integral.
Deviation: This is a sanity check for the contour, measure, and index definitions. -/
theorem exists_positiveSimpleContour_circle (z : ℂ) {r : ℝ} (hr : 0 < r) :
    ∃ γ : PositiveSimpleContour,
      (∀ t ∈ Icc (0 : ℝ) 1, γ.val.toContinuousMap t = circleMap z r (2 * Real.pi * t)) ∧
      γ.val.trace = Metric.sphere z r ∧ γ.interior = Metric.ball z r ∧ γ.val.index z = 1 ∧
      HasPettisIntegral (.complex γ.val.measure) (fun w ↦ (w - z)⁻¹)
        (2 * (Real.pi : ℂ) * Complex.I) := by
  let p (t : ℝ) := circleMap z r (2 * Real.pi * t)
  have hscale : ContDiff ℝ 1 (fun t : ℝ ↦ 2 * Real.pi * t) := contDiff_const.mul contDiff_id
  have hp : ContDiff ℝ 1 p := (contDiff_circleMap z r).comp hscale
  let γ : ComplexContour :=
    { toContinuousMap := ⟨p, hp.continuous⟩
      closed := by simpa [p] using periodic_circleMap z r 0
      piecewiseContDiff := by
        refine ⟨1, fun i ↦ (i.val : ℝ), ?_, by norm_num, by norm_num, fun _ ↦ hp.contDiffOn⟩
        intro i j hij
        change (i.val : ℝ) < (j.val : ℝ)
        exact_mod_cast (show i.val < j.val from hij) }
  have htrace : γ.trace = Metric.sphere z r := by
    change p '' Icc 0 1 = _
    simp only [p, ← image_image, image_mul_left_Icc' Real.two_pi_pos, mul_zero, mul_one]
    apply le_antisymm
    · rintro _ ⟨θ, _, rfl⟩
      exact circleMap_mem_sphere z hr.le θ
    · rw [← show circleMap z r '' Ioc 0 (2 * Real.pi) = Metric.sphere z r by
        simpa only [abs_of_pos hr] using image_circleMap_Ioc z r]
      exact image_mono Ioc_subset_Icc_self
  have hinj : InjOn γ.toContinuousMap (Ico 0 1) := by
    intro s hs t ht heq
    have hmaps : MapsTo (fun x : ℝ ↦ 2 * Real.pi * x) (Ico 0 1) (Ico 0 (2 * Real.pi)) := by
      intro x hx
      exact ⟨mul_nonneg Real.two_pi_pos.le hx.1, by
        simpa only [mul_one] using mul_lt_mul_of_pos_left hx.2 Real.two_pi_pos⟩
    have hang := (injOn_circleMap_of_abs_sub_le' (c := z) hr.ne'
      (a := 0) (b := 2 * Real.pi) (by simp)) (hmaps hs) (hmaps ht) heq
    exact mul_left_cancel₀ Real.two_pi_pos.ne' hang
  have hvel (t : ℝ) :
      deriv p t = (2 * Real.pi) • deriv (circleMap z r) (2 * Real.pi * t) := by
    rw [deriv_circleMap]
    exact ((hasDerivAt_circleMap z r (2 * Real.pi * t)).scomp t
      (by simpa only [mul_one] using (hasDerivAt_id' t).const_mul (2 * Real.pi))).deriv
  have hcontVel : Continuous (deriv p) := by
    rw [show deriv p = _ from funext hvel]
    simp only [deriv_circleMap]
    fun_prop
  let μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  let ν : ComplexMeasure ℝ := μ.withDensityᵥ (deriv p)
  have hvelInt : Integrable (deriv p) μ :=
    hcontVel.continuousOn.integrableOn_compact isCompact_Icc
  have hintegral {f : ℂ → ℂ} (hfm : Measurable f) (hfc : ContinuousOn f (Metric.sphere z r)) :
      Integrable f (PettisMeasure.complex γ.measure).variation ∧
        (PettisMeasure.complex γ.measure).scalarIntegral f = circleIntegral f z r := by
    have hcomp : ContinuousOn (f ∘ p) (Icc 0 1) :=
      hfc.comp hp.continuous.continuousOn (fun t _ ↦ circleMap_mem_sphere z hr.le _)
    have hfi : ν.Integrable (f ∘ p) := by
      change Integrable (f ∘ p) (μ.withDensityᵥ (deriv p)).variation
      rw [Measure.variation_withDensityᵥ hvelInt]
      exact (integrable_withDensity_iff_integrable_smul hcontVel.nnNorm.measurable).2
        ((hcontVel.norm.continuousOn.smul hcomp).integrableOn_compact isCompact_Icc)
    have hfm' := hfm.aestronglyMeasurable (μ := ν.variation.map p)
    refine ⟨hfi.map hfm', ?_⟩
    change (ν.map p).integral f (ContinuousLinearMap.mul ℝ ℂ) = _
    rw [VectorMeasure.integral_map hp.continuous.measurable hfm' hfi]
    change (μ.withDensityᵥ (deriv p)).integral (f ∘ p) (ContinuousLinearMap.mul ℝ ℂ) = _
    rw [VectorMeasure.integral_withDensityᵥ_mul hvelInt hcontVel.measurable hfi]
    change (∫ t in Icc (0 : ℝ) 1, f (p t) * deriv p t) = _
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    simp_rw [hvel, mul_smul_comm, mul_comm (f (p _))]
    let F (θ : ℝ) := deriv (circleMap z r) θ • f (circleMap z r θ)
    change (∫ t in (0 : ℝ)..1, (2 * Real.pi) • F (2 * Real.pi * t)) = _
    rw [intervalIntegral.integral_smul, intervalIntegral.smul_integral_comp_mul_left]
    simp [circleIntegral, F]
  have hkernel (w : ℂ) (hw : w ∉ Metric.sphere z r) :
      Integrable (fun v ↦ (v - w)⁻¹) (PettisMeasure.complex γ.measure).variation ∧
        (PettisMeasure.complex γ.measure).scalarIntegral (fun v ↦ (v - w)⁻¹) =
          circleIntegral (fun v ↦ (v - w)⁻¹) z r := by
    apply hintegral ((measurable_id.sub_const w).inv)
    exact (continuousOn_id.sub continuousOn_const).inv₀ fun v hv ↦
      sub_ne_zero.mpr (ne_of_mem_of_not_mem hv hw)
  have hconst : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  have hnotSphere {w : ℂ} (hw : w ∈ Metric.ball z r) : w ∉ Metric.sphere z r :=
    fun hs ↦ (Metric.mem_ball.mp hw).ne (Metric.mem_sphere.mp hs)
  have hballIndex (w : ℂ) (hw : w ∈ Metric.ball z r) : γ.index w = 1 := by
    rw [ComplexContour.index, (hkernel w (hnotSphere hw)).2,
      circleIntegral.integral_sub_inv_of_mem_ball hw, inv_mul_cancel₀ hconst]
  have houtIndex (w : ℂ) (hw : w ∉ Metric.closedBall z r) : γ.index w = 0 := by
    have hd : DifferentiableOn ℂ (fun v : ℂ ↦ (v - w)⁻¹) (Metric.closedBall z r) :=
      (differentiableOn_id.sub_const w).inv fun v hv ↦
        sub_ne_zero.mpr (ne_of_mem_of_not_mem hv hw)
    have hc : DiffContOnCl ℂ (fun v : ℂ ↦ (v - w)⁻¹) (Metric.ball z r) :=
      (show DifferentiableOn ℂ _ (closure (Metric.ball z r)) by
        rwa [closure_ball z hr.ne']).diffContOnCl
    rw [ComplexContour.index, (hkernel w (fun hs ↦ hw (Metric.sphere_subset_closedBall hs))).2,
      hc.circleIntegral_eq_zero hr.le, mul_zero]
  have houtside {w : ℂ} (hs : w ∉ Metric.sphere z r) (hb : w ∉ Metric.ball z r) :
      w ∉ Metric.closedBall z r := by
    intro hc
    apply hb
    rw [← Metric.closedBall_sdiff_sphere]
    exact ⟨hc, hs⟩
  let Γ : PositiveSimpleContour := ⟨γ, hinj, fun w hw ↦ by
    rw [htrace] at hw
    by_cases hb : w ∈ Metric.ball z r
    · exact Or.inr (hballIndex w hb)
    · exact Or.inl (houtIndex w (houtside hw hb))⟩
  have hz : z ∈ Metric.ball z r := Metric.mem_ball_self hr
  have hzs := hnotSphere hz
  refine ⟨Γ, fun _ _ ↦ rfl, htrace, ?_, hballIndex z hz, ?_⟩
  · ext w
    change w ∉ γ.trace ∧ γ.index w = 1 ↔ w ∈ Metric.ball z r
    rw [htrace]
    constructor
    · rintro ⟨hs, hi⟩
      by_contra hb
      exact zero_ne_one ((houtIndex w (houtside hs hb)).symm.trans hi)
    · exact fun hw ↦ ⟨hnotSphere hw, hballIndex w hw⟩
  · refine (pettisIntegral_complex_iff _ _ _).2.2.mpr ⟨(hkernel z hzs).1, ?_⟩
    rw [(hkernel z hzs).2, circleIntegral.integral_sub_inv_of_mem_ball hz]

section ContourIntegral

open Complex intervalIntegral Metric

private lemma ComplexArc.partition_nonempty
    {n : ℕ} {t : Fin (n + 1) → ℝ} (ht0 : t 0 = 0) (ht1 : t (Fin.last n) = 1) :
    0 < n := by
  cases n with
  | zero =>
    have : (0 : ℝ) = 1 := by simpa [Fin.last_zero, ht0] using ht1
    exact absurd this zero_ne_one
  | succ n => exact Nat.succ_pos n

private lemma ComplexArc.exists_piece
    {n : ℕ} {t : Fin (n + 1) → ℝ} (ht : StrictMono t) (ht0 : t 0 = 0)
    (ht1 : t (Fin.last n) = 1) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ∃ i : Fin n, s ∈ Icc (t i.castSucc) (t i.succ) := by
  have hn := ComplexArc.partition_nonempty ht0 ht1
  classical
  let S : Finset (Fin (n + 1)) := Finset.univ.filter (fun i => s ≤ t i)
  have hne : S.Nonempty := by
    refine ⟨Fin.last n, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    rw [ht1]
    exact hs.2
  have hmem := Finset.min'_mem S hne
  have hle : s ≤ t (S.min' hne) := (Finset.mem_filter.mp hmem).2
  have hpred (j : Fin (n + 1)) (hj : j < S.min' hne) : ¬ s ≤ t j := by
    intro hjs
    have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjs⟩
    exact (Finset.min'_le S j hjS).not_gt hj
  cases hmin : S.min' hne using Fin.cases with
  | zero =>
    have hs0 : s = 0 := le_antisymm (by simpa [hmin, ht0] using hle) hs.1
    refine ⟨⟨0, hn⟩, ?_, ?_⟩
    · simp [hs0, ht0]
    · have : t 0 ≤ t (Fin.succ (⟨0, hn⟩ : Fin n)) :=
        ht.monotone (Fin.zero_le _)
      simpa [hs0, ht0] using this
  | succ k =>
    refine ⟨k, ?_, ?_⟩
    · have hlt : k.castSucc < S.min' hne := by simpa [hmin] using k.castSucc_lt_succ
      exact (lt_of_not_ge (hpred k.castSucc hlt)).le
    · simpa [hmin] using hle

/-- The velocity of a piecewise `C¹` arc is integrable on the parameter interval. -/
lemma ComplexArc.integrable_deriv (g : ComplexArc) :
    Integrable (fun t : ℝ => deriv g.toContinuousMap t) (volume.restrict (Icc (0 : ℝ) 1)) := by
  obtain ⟨n, t, ht, ht0, ht1, hcd⟩ := g.piecewiseContDiff
  have hpiece (i : Fin n) :
      IntegrableOn (fun s : ℝ => deriv g.toContinuousMap s)
        (Icc (t i.castSucc) (t i.succ)) := by
    have hab : t i.castSucc < t i.succ := ht i.castSucc_lt_succ
    have hu : UniqueDiffOn ℝ (Icc (t i.castSucc) (t i.succ)) := uniqueDiffOn_Icc hab
    have hcont : ContinuousOn (derivWithin g.toContinuousMap (Icc (t i.castSucc) (t i.succ)))
        (Icc (t i.castSucc) (t i.succ)) :=
      (hcd i).continuousOn_derivWithin hu le_rfl
    have hint : IntegrableOn (derivWithin g.toContinuousMap (Icc (t i.castSucc) (t i.succ)))
        (Icc (t i.castSucc) (t i.succ)) :=
      hcont.integrableOn_compact isCompact_Icc
    have heq : EqOn (deriv g.toContinuousMap)
        (derivWithin g.toContinuousMap (Icc (t i.castSucc) (t i.succ)))
        (Ioo (t i.castSucc) (t i.succ)) := by
      intro s hs
      exact (derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)).symm
    have hioo : IntegrableOn (deriv g.toContinuousMap) (Ioo (t i.castSucc) (t i.succ)) :=
      (hint.mono_set Ioo_subset_Icc_self).congr_fun heq.symm measurableSet_Ioo
    exact (integrableOn_congr_set_ae (Ioo_ae_eq_Icc (a := t i.castSucc)
      (b := t i.succ))).1 hioo
  have hunion : IntegrableOn (fun s : ℝ => deriv g.toContinuousMap s)
      (⋃ i : Fin n, Icc (t i.castSucc) (t i.succ)) :=
    (integrableOn_finite_iUnion).2 hpiece
  refine hunion.mono_set ?_
  intro s hs
  obtain ⟨i, hi⟩ := ComplexArc.exists_piece ht ht0 ht1 hs
  exact mem_iUnion.2 ⟨i, hi⟩

/-- A piecewise continuously differentiable map is differentiable on the unit
interval away from its partition points. -/
private theorem ComplexArc.measure_reparam_differentiableAt
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {p : C(ℝ, V)} {n : ℕ} {t : Fin (n + 1) → ℝ}
    (ht : StrictMono t) (ht0 : t 0 = 0) (ht1 : t (Fin.last n) = 1)
    (hdiff : ∀ i : Fin n, ContDiffOn ℝ 1 p (Icc (t i.castSucc) (t i.succ)))
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hxt : x ∉ range t) :
    DifferentiableAt ℝ p x := by
  obtain ⟨i, hi⟩ := ComplexArc.exists_piece ht ht0 ht1 hx
  have ha := lt_of_le_of_ne hi.1 (fun h ↦ hxt ⟨i.castSucc, h⟩)
  have hb := lt_of_le_of_ne hi.2 (fun h ↦ hxt ⟨i.succ, h.symm⟩)
  exact ((hdiff i).differentiableOn one_ne_zero x hi).differentiableAt (Icc_mem_nhds ha hb)

/-- Evaluating the pushforward on a measurable set selects the corresponding
values of the velocity along the parameter interval. -/
private theorem ComplexArc.measure_reparam_apply (γ : ComplexArc) {S : Set ℂ}
    (hS : MeasurableSet S) :
    γ.measure S = ∫ t in Ioo (0 : ℝ) 1,
      (γ.toContinuousMap ⁻¹' S).indicator (deriv γ.toContinuousMap) t := by
  have hp := γ.toContinuousMap.continuous.measurable
  rw [ComplexArc.measure, VectorMeasure.map_apply _ hp hS,
    withDensityᵥ_apply γ.integrable_deriv (hp hS), ← MeasureTheory.integral_indicator (hp hS),
    integral_Icc_eq_integral_Ioo]

/-- Paper: Arc convention before Theorem C.5.2.4, p. 965. An increasing piecewise
continuously differentiable change of parameter preserves the oriented contour measure. -/
theorem ComplexArc.measure_reparam (γ η : ComplexArc) (σ : C(ℝ, ℝ))
    (hinc : StrictMonoOn σ (Icc 0 1)) (h0 : σ 0 = 0) (h1 : σ 1 = 1)
    (hpieces : IsPiecewiseC1OnUnitInterval σ)
    (heq : EqOn η.toContinuousMap (γ.toContinuousMap ∘ σ) (Icc 0 1)) :
    η.measure = γ.measure := by
  obtain ⟨n, t, ht, ht0, ht1, htdiff⟩ := hpieces
  obtain ⟨m, u, hu, hu0, hu1, hudiff⟩ := γ.piecewiseContDiff
  let I := Ioo (0 : ℝ) 1
  have hmono : StrictMonoOn σ I := hinc.mono Ioo_subset_Icc_self
  have himage : σ '' I = I := by
    rw [show σ '' I = Ioo (σ 0) (σ 1) from
      σ.continuous.continuousOn.image_Ioo_of_strictMonoOn zero_le_one hinc, h0, h1]
  have hmaps : MapsTo σ I I := image_subset_iff.mp himage.le
  -- Discard the junctions of σ and the preimages of the junctions of γ.
  let B := range t ∪ (I ∩ σ ⁻¹' range u)
  let A := I \ B
  have hB : B.Finite := (finite_range t).union
    (Finite.of_injOn (f := σ) (s := I ∩ σ ⁻¹' range u) (fun _ hx ↦ hx.2)
      (hmono.injOn.mono inter_subset_left) (finite_range u))
  have hA : MeasurableSet A := measurableSet_Ioo.diff hB.measurableSet
  have hAae : A =ᵐ[volume] I :=
    sdiff_ae_eq_self.mpr (measure_mono_null inter_subset_right (hB.measure_zero volume))
  have himageAE : σ '' A =ᵐ[volume] I := by
    rw [← himage]
    apply (image_mono sdiff_subset).eventuallySubset.antisymm
    apply ae_subset.mpr
    refine measure_mono_null ?_ ((hB.image σ).measure_zero volume)
    rintro y ⟨⟨x, hx, rfl⟩, hy⟩
    refine ⟨x, ?_, rfl⟩
    by_contra hxb
    exact hy ⟨x, show x ∈ A from ⟨hx, hxb⟩, rfl⟩
  have hσ (x : ℝ) (hx : x ∈ A) : HasDerivAt σ (deriv σ x) x :=
    (ComplexArc.measure_reparam_differentiableAt ht ht0 ht1 htdiff
      (Ioo_subset_Icc_self hx.1) (fun hxt ↦ hx.2 (Or.inl hxt))).hasDerivAt
  ext S hS
  rw [η.measure_reparam_apply hS, γ.measure_reparam_apply hS]
  rw [← setIntegral_congr_set hAae, ← setIntegral_congr_set himageAE]
  rw [integral_image_eq_integral_deriv_smul_of_monotoneOn hA
    (fun x hx ↦ (hσ x hx).hasDerivWithinAt) (hmono.monotoneOn.mono sdiff_subset)]
  apply setIntegral_congr_fun hA
  intro x hx
  have hxI : x ∈ I := hx.1
  have hlocal := heq.eventuallyEq_of_mem (Icc_mem_nhds hxI.1 hxI.2)
  have hg := (ComplexArc.measure_reparam_differentiableAt hu hu0 hu1 hudiff
    (Ioo_subset_Icc_self (hmaps hxI)) (fun hxu ↦ hx.2 (Or.inr ⟨hxI, hxu⟩))).hasDerivAt
  have hchain := ((hg.scomp x (hσ x hx)).congr_of_eventuallyEq hlocal).deriv
  have he : η.toContinuousMap x = γ.toContinuousMap (σ x) := heq (Ioo_subset_Icc_self hxI)
  classical
  simp only [Set.indicator_apply, mem_preimage, ← he]
  split_ifs <;> simp only [hchain, smul_zero]

/-- The arc measure reparametrization identity specialized to closed contours. -/
theorem ComplexContour.measure_reparam (γ η : ComplexContour) (σ : C(ℝ, ℝ))
    (hinc : StrictMonoOn σ (Icc 0 1)) (h0 : σ 0 = 0) (h1 : σ 1 = 1)
    (hpieces : IsPiecewiseC1OnUnitInterval σ)
    (heq : EqOn η.toContinuousMap (γ.toContinuousMap ∘ σ) (Icc 0 1)) :
    η.measure = γ.measure :=
  γ.toArc.measure_reparam η.toArc σ hinc h0 h1 hpieces heq

/-- Paper: Arc convention before Theorem C.5.2.4, p. 965. The variation of the arc measure
vanishes off its trace. -/
lemma ComplexArc.variation_compl_trace (g : ComplexArc) :
    (PettisMeasure.complex g.measure).variation (g.trace)ᶜ = 0 := by
  let p : ℝ → ℂ := g.toContinuousMap
  let m : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  let n : ComplexMeasure ℝ := m.withDensityᵥ (deriv p)
  have hvel : Integrable (deriv p) m := g.integrable_deriv
  have hvar : n.variation = m.withDensity (fun t => ‖deriv p t‖ₑ) :=
    Measure.variation_withDensityᵥ hvel
  have htrace : IsClosed g.trace :=
    (isCompact_Icc.image g.toContinuousMap.continuous).isClosed
  let pre : Set ℝ := Set.preimage p (g.traceᶜ)
  have hpre : MeasurableSet pre :=
    g.toContinuousMap.continuous.measurable (htrace.measurableSet.compl)
  have hzero_m : m pre = 0 := by
    rw [Measure.restrict_apply' measurableSet_Icc]
    convert measure_empty (μ := volume)
    ext t
    simp only [pre, mem_inter_iff, mem_preimage, mem_compl_iff, mem_empty_iff_false, iff_false,
      not_and]
    intro ht htI
    exact ht ⟨t, htI, rfl⟩
  have hzero_n : n.variation pre = 0 := by
    rw [hvar, withDensity_apply (fun t => ‖deriv p t‖ₑ) hpre]
    exact setLIntegral_measure_zero _ _ hzero_m
  have hmap : (n.variation.map p) (g.traceᶜ) = 0 := by
    rw [Measure.map_apply g.toContinuousMap.continuous.measurable htrace.measurableSet.compl]
    exact hzero_n
  have hle : (n.map p).variation (g.traceᶜ) ≤ (n.variation.map p) (g.traceᶜ) :=
    VectorMeasure.variation_map_le _
  exact le_antisymm (hle.trans_eq hmap) bot_le

/-- Paper: Arc convention before Theorem C.5.2.4, p. 965. A function continuous on the
trace is integrable against the arc variation. Its scalar integral is the integral of
the parametrized function times the velocity. -/
lemma ComplexArc.scalarIntegral_eq_intervalIntegral (g : ComplexArc) {f : ℂ → ℂ}
    (hf : ContinuousOn f g.trace) :
    Integrable f (PettisMeasure.complex g.measure).variation ∧
      (PettisMeasure.complex g.measure).scalarIntegral f =
        ∫ t in (0 : ℝ)..1, f (g.toContinuousMap t) * deriv g.toContinuousMap t := by
  let p : C(ℝ, ℂ) := g.toContinuousMap
  let m : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  let n : ComplexMeasure ℝ := m.withDensityᵥ (deriv (p : ℝ → ℂ))
  have hvel : Integrable (deriv (p : ℝ → ℂ)) m := g.integrable_deriv
  have hclosed : IsClosed g.trace :=
    (isCompact_Icc.image p.continuous).isClosed
  let fRes : C(g.trace, ℂ) :=
    ⟨fun z => f z.1, ContinuousOn.comp_continuous hf continuous_subtype_val (fun z => z.2)⟩
  obtain ⟨F, hF⟩ := ContinuousMap.exists_restrict_eq hclosed fRes
  have hagree (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : F (p t) = f (p t) := by
    have hw : p t ∈ g.trace := ⟨t, ht, rfl⟩
    have := congrFun (congrArg ContinuousMap.toFun hF) ⟨p t, hw⟩
    simpa [fRes] using this
  have hcomp : ContinuousOn (fun t : ℝ => F (p t)) (Icc (0 : ℝ) 1) :=
    F.continuous.comp_continuousOn p.continuous.continuousOn
  have hbdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (0 : ℝ) 1, ‖F (p t)‖ ≤ C := by
    have hne : (Icc (0 : ℝ) 1).Nonempty := nonempty_Icc.2 zero_le_one
    obtain ⟨t, ht, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hcomp.norm
    exact ⟨‖F (p t)‖, norm_nonneg _, fun s hs => hmax hs⟩
  obtain ⟨C, hC0, hC⟩ := hbdd
  have hsmul : Integrable (fun t => ‖deriv (p : ℝ → ℂ) t‖ • F (p t)) m := by
    refine (hvel.norm.const_mul C).mono'
      (((aestronglyMeasurable_deriv (p : ℝ → ℂ) m).norm.smul
        (hcomp.aestronglyMeasurable measurableSet_Icc))) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    exact (mul_le_mul_of_nonneg_left (hC t ht) (norm_nonneg _)).trans_eq (mul_comm _ _)
  have hfi : n.Integrable (F ∘ p) := by
    change Integrable (F ∘ p) n.variation
    rw [Measure.variation_withDensityᵥ hvel]
    exact (integrable_withDensity_iff_integrable_smul (measurable_deriv (p : ℝ → ℂ)).nnnorm).2
      hsmul
  have hfm : AEStronglyMeasurable F ((n.variation).map p) :=
    F.continuous.aestronglyMeasurable
  have hmeasure : g.measure = n.map (p : ℝ → ℂ) := rfl
  have hint : (n.map p).integral F (ContinuousLinearMap.mul ℝ ℂ) =
      ∫ t in (0 : ℝ)..1, F (p t) * deriv (p : ℝ → ℂ) t := by
    rw [VectorMeasure.integral_map p.continuous.measurable hfm hfi]
    have hn : n = m.withDensityᵥ (deriv (p : ℝ → ℂ)) := rfl
    have hmul := VectorMeasure.integral_withDensityᵥ_mul (μ := m) (f := F ∘ (p : ℝ → ℂ))
      (g := deriv (p : ℝ → ℂ)) hvel (measurable_deriv _) hfi
    rw [hn]
    change (m.withDensityᵥ (deriv (p : ℝ → ℂ))).integral (F ∘ (p : ℝ → ℂ))
      (ContinuousLinearMap.mul ℝ ℂ) = _
    rw [hmul]
    change (∫ x in Icc (0 : ℝ) 1, (F ∘ (p : ℝ → ℂ)) x * deriv (p : ℝ → ℂ) x) = _
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    rfl
  have hae : f =ᵐ[(PettisMeasure.complex g.measure).variation] (F : ℂ → ℂ) := by
    have hsupp : ∀ᵐ w ∂(PettisMeasure.complex g.measure).variation, w ∈ g.trace := by
      rw [ae_iff]
      exact g.variation_compl_trace
    filter_upwards [hsupp] with w hw
    have := congrFun (congrArg ContinuousMap.toFun hF) ⟨w, hw⟩
    simpa [fRes] using this.symm
  refine ⟨?_, ?_⟩
  · exact (hfi.map hfm).congr hae.symm
  · have hcongr := VectorMeasure.integral_congr_ae (μ := g.measure)
      (B := ContinuousLinearMap.mul ℝ ℂ) hae
    rw [PettisMeasure.scalarIntegral, hcongr, hmeasure, hint]
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall ?_)
    intro t ht
    have ht' : t ∈ Icc (0 : ℝ) 1 := by
      rw [uIoc_of_le zero_le_one] at ht
      exact Ioc_subset_Icc_self ht
    rw [hagree t ht']

/-- The velocity of a piecewise `C¹` contour is integrable on the parameter interval. -/
lemma ComplexContour.integrable_deriv (g : ComplexContour) :
    Integrable (fun t : ℝ => deriv g.toContinuousMap t) (volume.restrict (Icc (0 : ℝ) 1)) :=
  g.toArc.integrable_deriv

/-- The contour variation is supported on the trace. -/
lemma ComplexContour.variation_compl_trace (g : ComplexContour) :
    (PettisMeasure.complex g.measure).variation (g.trace)ᶜ = 0 :=
  g.toArc.variation_compl_trace

/-- A function continuous on the trace is integrable against the contour variation, and its
scalar integral is the parameter integral against the velocity. -/
lemma ComplexContour.scalarIntegral_eq_intervalIntegral (g : ComplexContour) {f : ℂ → ℂ}
    (hf : ContinuousOn f g.trace) :
    Integrable f (PettisMeasure.complex g.measure).variation ∧
      (PettisMeasure.complex g.measure).scalarIntegral f =
        ∫ t in (0 : ℝ)..1, f (g.toContinuousMap t) * deriv g.toContinuousMap t :=
  g.toArc.scalarIntegral_eq_intervalIntegral hf

private lemma sub_eq_mul_intervalIntegral_deriv {Ω : Set ℂ} (hΩ : IsOpen Ω) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g Ω) {w z : ℂ}
    (hseg : ∀ t ∈ Icc (0 : ℝ) 1, w + (t : ℂ) * (z - w) ∈ Ω) :
    g z - g w = (z - w) * ∫ t in (0 : ℝ)..1, deriv g (w + (t : ℂ) * (z - w)) := by
  let p (t : ℝ) : ℂ := w + (t : ℂ) * (z - w)
  have hp (t : ℝ) : HasDerivAt p (z - w) t := by
    have hid : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) t := by
      simpa using (hasDerivAt_id t).ofReal_comp
    simpa [p, one_mul] using (hid.mul_const (z - w)).const_add w
  have hcomp (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (g ∘ p) (deriv g (p t) * (z - w)) t := by
    have hgt : HasDerivAt g (deriv g (p t)) (p t) :=
      (hg.differentiableAt (hΩ.mem_nhds (hseg t ht))).hasDerivAt
    simpa using (hgt.complexToReal_fderiv.comp_hasDerivAt t (hp t))
  have hderiv_cont : ContinuousOn (deriv g) Ω :=
    (hg.contDiffOn hΩ).continuousOn_deriv_of_isOpen hΩ le_rfl
  have hpath : ContinuousOn p (Icc (0 : ℝ) 1) := by fun_prop
  have hI : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  have hint : IntervalIntegrable (fun t => deriv g (p t) * (z - w)) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [hI]
    exact (hderiv_cont.comp hpath fun t ht => hseg t ht).mul continuousOn_const
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := g ∘ p) (f' := fun t => deriv g (p t) * (z - w))
    (fun t ht => hcomp t (by simpa [hI] using ht)) hint
  have hends : (g ∘ p) 1 - (g ∘ p) 0 = g z - g w := by simp [p]
  rw [← hends, ← hFTC, intervalIntegral.integral_mul_const, mul_comm]

private lemma norm_dslope_le_on {Ω : Set ℂ} (hΩ : IsOpen Ω) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g Ω) {M : Set ℂ} (hM : IsCompact M) (hMΩ : M ⊆ Ω) :
    ∃ C, ∀ w ∈ M, ∀ z ∈ M, ‖dslope g w z‖ ≤ C := by
  obtain ⟨δ, hδ, hthick⟩ := hM.exists_cthickening_subset_open hΩ hMΩ
  have hδ2 : 0 < δ / 2 := half_pos hδ
  have hthick2 : cthickening (δ / 2) M ⊆ Ω :=
    (cthickening_mono (half_le_self hδ.le) M).trans hthick
  have hKc : IsCompact (cthickening (δ / 2) M) := hM.cthickening
  have hderiv_cont : ContinuousOn (fun ξ => ‖deriv g ξ‖) (cthickening (δ / 2) M) :=
    ((hg.contDiffOn hΩ).continuousOn_deriv_of_isOpen hΩ le_rfl).norm.mono hthick2
  have hB : ∃ B, ∀ ξ ∈ cthickening (δ / 2) M, ‖deriv g ξ‖ ≤ B := by
    by_cases hne : (cthickening (δ / 2) M).Nonempty
    · obtain ⟨ξ, hξ, hmax⟩ := hKc.exists_isMaxOn hne hderiv_cont
      exact ⟨‖deriv g ξ‖, fun η hη => hmax hη⟩
    · exact ⟨0, fun ξ hξ => (hne ⟨ξ, hξ⟩).elim⟩
  obtain ⟨B, hB⟩ := hB
  have hg_cont : ContinuousOn (fun ξ => ‖g ξ‖) M := hg.continuousOn.norm.mono hMΩ
  have hG : ∃ G, ∀ ξ ∈ M, ‖g ξ‖ ≤ G := by
    by_cases hne : M.Nonempty
    · obtain ⟨ξ, hξ, hmax⟩ := hM.exists_isMaxOn hne hg_cont
      exact ⟨‖g ξ‖, fun η hη => hmax hη⟩
    · exact ⟨0, fun ξ hξ => (hne ⟨ξ, hξ⟩).elim⟩
  obtain ⟨G, hG⟩ := hG
  refine ⟨max B (4 * G / δ), fun w hw z hz => ?_⟩
  have hmem_seg {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hclose : ‖z - w‖ < δ / 2) :
      w + (t : ℂ) * (z - w) ∈ cthickening (δ / 2) M := by
    refine (thickening_subset_cthickening (δ / 2) M) ?_
    rw [mem_thickening_iff]
    refine ⟨w, hw, ?_⟩
    rw [dist_eq_norm, add_sub_cancel_left, Complex.norm_mul, Complex.norm_real,
      Real.norm_eq_abs]
    have ht1' : |t| ≤ 1 := abs_le.mpr ⟨by linarith, ht1⟩
    calc |t| * ‖z - w‖ ≤ 1 * ‖z - w‖ :=
        mul_le_mul_of_nonneg_right ht1' (norm_nonneg _)
      _ = ‖z - w‖ := by ring
      _ < δ / 2 := hclose
  by_cases hclose : ‖z - w‖ < δ / 2
  · have hseg : ∀ t ∈ Icc (0 : ℝ) 1, w + (t : ℂ) * (z - w) ∈ Ω :=
      fun t ht => hthick2 (hmem_seg ht.1 ht.2 hclose)
    by_cases hzw : z = w
    · rw [hzw, dslope_same]
      exact (hB w (self_subset_cthickening M hw)).trans (le_max_left _ _)
    · have hsub := sub_eq_mul_intervalIntegral_deriv hΩ hg hseg
      have heq : dslope g w z =
          ∫ t in (0 : ℝ)..1, deriv g (w + (t : ℂ) * (z - w)) := by
        rw [dslope_of_ne _ hzw]
        simp only [slope, vsub_eq_sub, smul_eq_mul]
        rw [hsub]
        field_simp [sub_ne_zero.mpr hzw]
      rw [heq]
      have hle_int := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
        (C := B) (f := fun t : ℝ => deriv g (w + (t : ℂ) * (z - w))) (fun t ht => ?_)
      · have hB1 : B * |1 - 0| = B := by simp
        exact (hle_int.trans_eq hB1).trans (le_max_left _ _)
      · rw [uIoc_of_le zero_le_one] at ht
        exact hB _ (hmem_seg (le_of_lt ht.1) ht.2 hclose)
  · have hfar : δ / 2 ≤ ‖z - w‖ := le_of_not_gt hclose
    have hzw : z ≠ w := by
      intro h
      subst h
      simp at hfar
      linarith
    rw [dslope_of_ne _ hzw]
    simp only [slope, vsub_eq_sub, smul_eq_mul, norm_mul, norm_inv]
    rw [← div_eq_inv_mul]
    have hnum : ‖g z - g w‖ ≤ 2 * G := by
      calc ‖g z - g w‖ ≤ ‖g z‖ + ‖g w‖ := norm_sub_le _ _
        _ ≤ G + G := add_le_add (hG z hz) (hG w hw)
        _ = 2 * G := by ring
    have hpos : 0 < ‖z - w‖ := lt_of_lt_of_le hδ2 hfar
    have hG0 : 0 ≤ 2 * G := le_trans (norm_nonneg _) hnum
    calc ‖g z - g w‖ / ‖z - w‖ ≤ (2 * G) / ‖z - w‖ :=
          div_le_div_of_nonneg_right hnum hpos.le
      _ ≤ (2 * G) / (δ / 2) := div_le_div_of_nonneg_left hG0 hδ2 hfar
      _ = 4 * G / δ := by ring
      _ ≤ max B (4 * G / δ) := le_max_right _ _

end ContourIntegral

/-- The velocity is integrable on the parameter interval of a piecewise `C¹` contour. -/
private theorem ComplexContour.integrableOn_deriv (γ : ComplexContour) :
    IntegrableOn (deriv (fun t ↦ γ.toContinuousMap t)) (Icc (0 : ℝ) 1) := by
  obtain ⟨n, t, ht, hstart, hend, hdiff⟩ := γ.piecewiseContDiff
  rw [integrableOn_congr_set_ae Ioo_ae_eq_Icc.symm]
  apply IntegrableOn.mono_set (t := ⋃ i : Fin n, Icc (t i.castSucc) (t i.succ))
  · apply integrableOn_finite_iUnion.mpr
    intro i
    have hi := ht i.castSucc_lt_succ
    have hc := (hdiff i).continuousOn_derivWithin (uniqueDiffOn_Icc hi) le_rfl
    rw [integrableOn_congr_set_ae Ioo_ae_eq_Icc.symm]
    exact ((hc.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self).congr_fun
      (fun _ hx ↦ derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)) measurableSet_Ioo
  · intro x hx
    classical
    let s := Finset.univ.filter (fun j : Fin (n + 1) ↦ x ≤ t j)
    have hlast : Fin.last n ∈ s := by simp [s, hend, hx.2.le]
    let j := s.min' ⟨_, hlast⟩
    have hj : j ∈ s := Finset.min'_mem _ _
    have hjx : x ≤ t j := (Finset.mem_filter.mp hj).2
    have hne : j ≠ 0 := by
      intro h
      rw [h, hstart] at hjx
      exact hx.1.not_ge hjx
    obtain ⟨i, hi⟩ := Fin.eq_succ_of_ne_zero hne
    refine mem_iUnion.mpr ⟨i, le_of_lt (lt_of_not_ge ?_), hi ▸ hjx⟩
    intro hxi
    have himem : i.castSucc ∈ s := by simp [s, hxi]
    exact i.castSucc_lt_succ.not_ge (hi ▸ Finset.min'_le s _ himem)

/-- A function continuous on the trace is integrable against the contour measure, and
its scalar integral is the parameter integral weighted by the contour velocity. -/
private theorem ComplexContour.scalarIntegral_eq_integral (γ : ComplexContour) {g : ℂ → ℂ}
    (hg : ContinuousOn g γ.trace) :
    Integrable g (PettisMeasure.complex γ.measure).variation ∧
      (PettisMeasure.complex γ.measure).scalarIntegral g =
        ∫ t in Icc (0 : ℝ) 1, g (γ.toContinuousMap t) * deriv (fun s ↦ γ.toContinuousMap s) t := by
  classical
  let p : ℝ → ℂ := γ.toContinuousMap
  let μ := volume.restrict (Icc (0 : ℝ) 1)
  let ν : ComplexMeasure ℝ := μ.withDensityᵥ (deriv p)
  have hp : Measurable p := γ.toContinuousMap.continuous.measurable
  have hv : Integrable (deriv p) μ := γ.integrableOn_deriv
  have hvm : Measurable (deriv p) := measurable_deriv _
  have htrace : IsCompact γ.trace :=
    isCompact_Icc.image γ.toContinuousMap.continuous
  have hpre : ∀ᵐ t ∂μ, p t ∈ γ.trace :=
    (ae_restrict_mem measurableSet_Icc).mono fun t ht ↦ mem_image_of_mem p ht
  have hν := Measure.variation_withDensityᵥ hv
  have hνμ : ν.variation ≪ μ := hν ▸ withDensity_absolutelyContinuous _ _
  have htraceAE : ∀ᵐ z ∂ν.variation.map p, z ∈ γ.trace :=
    (ae_map_iff hp.aemeasurable htrace.isClosed.measurableSet).2 (hνμ.ae_le hpre)
  let g₀ := γ.trace.piecewise g 0
  have hg₀ : Measurable g₀ :=
    hg.measurable_piecewise continuousOn_const htrace.isClosed.measurableSet
  have heq : g₀ =ᵐ[ν.variation.map p] g :=
    htraceAE.mono fun z hz ↦ piecewise_eq_of_mem _ _ _ hz
  have hgmap : AEStronglyMeasurable g (ν.variation.map p) :=
    hg₀.aestronglyMeasurable.congr heq
  obtain ⟨C, hC⟩ := (htrace.image_of_continuousOn hg).isBounded.exists_norm_le
  have : IsFiniteMeasure ν.variation := by
    change IsFiniteMeasure (μ.withDensityᵥ (deriv p)).variation
    rw [hν]
    exact isFiniteMeasure_withDensity hv.hasFiniteIntegral.ne
  have hgi : ν.Integrable (g ∘ p) := by
    have hpre' : ∀ᵐ t ∂ν.variation, p t ∈ γ.trace := hνμ.ae_le hpre
    exact Integrable.of_bound (hgmap.comp_measurable hp) C
      (hpre'.mono fun t ht ↦ hC _ (mem_image_of_mem _ ht))
  refine ⟨hgi.map hgmap, ?_⟩
  change (ν.map p).integral g (ContinuousLinearMap.mul ℝ ℂ) = _
  rw [VectorMeasure.integral_map hp hgmap hgi]
  exact VectorMeasure.integral_withDensityᵥ_mul hv hvm hgi

/-- A continuous scalar function on the trace gives an integrable velocity-weighted
function on the parameter interval. -/
private theorem ComplexContour.integrableOn_mul_deriv (γ : ComplexContour) {g : ℂ → ℂ}
    (hg : ContinuousOn g γ.trace) :
    IntegrableOn (fun t ↦ g (γ.toContinuousMap t) * deriv (fun s ↦ γ.toContinuousMap s) t)
      (Icc (0 : ℝ) 1) := by
  have hc := hg.comp γ.toContinuousMap.continuous.continuousOn
    (fun t ht ↦ mem_image_of_mem γ.toContinuousMap ht)
  obtain ⟨C, hC⟩ := (isCompact_Icc.image_of_continuousOn hc).isBounded.exists_norm_le
  exact γ.integrableOn_deriv.bdd_mul (hc.aestronglyMeasurable measurableSet_Icc)
    ((ae_restrict_mem measurableSet_Icc).mono fun t ht ↦ hC _ (mem_image_of_mem _ ht))

section RectangleContour

open Complex Metric intervalIntegral

/-- The four affine sides of the counterclockwise unit square, each traversed
in one quarter of the parameter interval. -/
private def squareSide (i : Fin 4) (t : ℝ) : ℂ :=
  ![⟨4 * t, 0⟩, ⟨1, 4 * t - 1⟩, ⟨3 - 4 * t, 1⟩, ⟨0, 4 - 4 * t⟩] i

private def squarePath (t : ℝ) : ℂ :=
  if t ≤ 1 / 4 then squareSide 0 t else if t ≤ 1 / 2 then squareSide 1 t
  else if t ≤ 3 / 4 then squareSide 2 t else squareSide 3 t

@[local fun_prop] private lemma ofReal_contDiff_one : ContDiff ℝ 1 Complex.ofReal :=
  Complex.ofRealCLM.contDiff

private lemma squareSide_smooth (i : Fin 4) : ContDiff ℝ 1 (squareSide i) := by
  change ContDiff ℝ 1 (fun t ↦ squareSide i t)
  unfold squareSide
  fin_cases i <;> simp [Complex.mk_eq_add_mul_I] <;> fun_prop

private lemma squarePath_continuous : Continuous squarePath := by
  unfold squarePath
  refine Continuous.if_le (squareSide_smooth 0).continuous ?_ continuous_id continuous_const
    (fun t ht ↦ by norm_num [show t = 1 / 4 from ht, squareSide])
  refine Continuous.if_le (squareSide_smooth 1).continuous ?_ continuous_id continuous_const
    (fun t ht ↦ by norm_num [show t = 1 / 2 from ht, squareSide])
  exact Continuous.if_le (squareSide_smooth 2).continuous (squareSide_smooth 3).continuous
    continuous_id continuous_const (fun t ht ↦ by norm_num [show t = 3 / 4 from ht, squareSide])

private lemma squarePath_eqOn_side (i : Fin 4) :
    EqOn squarePath (squareSide i) (Icc (i.val / 4 : ℝ) ((i.val + 1) / 4)) := by
  intro t ht
  obtain ⟨hl, hr⟩ := ht
  fin_cases i <;> norm_num at hl hr ⊢ <;> unfold squarePath <;> split_ifs <;>
    first | rfl | exfalso; linarith | apply Complex.ext <;> norm_num [squareSide] <;> linarith

private lemma squarePath_injOn : InjOn squarePath (Ico 0 1) := by
  intro s hs t ht he
  obtain ⟨hs₀, hs₁⟩ := hs
  obtain ⟨ht₀, ht₁⟩ := ht
  unfold squarePath at he
  split_ifs at he <;> obtain ⟨h₁, h₂⟩ := Complex.ext_iff.mp he <;>
    norm_num [squareSide] at h₁ <;> norm_num [squareSide] at h₂ <;> linarith

/-- Stretch the unit square to a rectangle with the specified lower left
and upper right corners. -/
private def stretchSquare (z w u : ℂ) : ℂ :=
  ⟨z.re + (w.re - z.re) * u.re, z.im + (w.im - z.im) * u.im⟩

private lemma stretchSquare_smooth (z w : ℂ) : ContDiff ℝ 1 (stretchSquare z w) := by
  have hre : ContDiff ℝ 1 Complex.re := Complex.reCLM.contDiff
  have him : ContDiff ℝ 1 Complex.im := Complex.imCLM.contDiff
  unfold stretchSquare
  simp only [Complex.mk_eq_add_mul_I]
  fun_prop

private lemma stretchSquare_injective {z w : ℂ} (hx : z.re < w.re) (hy : z.im < w.im) :
    Injective (stretchSquare z w) := by
  intro a b h
  have ⟨h₁, h₂⟩ := Complex.ext_iff.mp h
  exact Complex.ext (mul_left_cancel₀ (sub_pos.mpr hx).ne' (add_left_cancel h₁))
    (mul_left_cancel₀ (sub_pos.mpr hy).ne' (add_left_cancel h₂))

private def rectangleContour (z w : ℂ) : ComplexContour where
  toContinuousMap := ⟨stretchSquare z w ∘ squarePath,
    (stretchSquare_smooth z w).continuous.comp squarePath_continuous⟩
  closed := by norm_num [squarePath, squareSide, Function.comp_def]
  piecewiseContDiff := by
    refine ⟨4, fun i ↦ i.val / (4 : ℝ), fun i j hij ↦ ?_, by norm_num, by norm_num, fun i ↦ ?_⟩
    · exact div_lt_div_of_pos_right (Nat.cast_lt.mpr hij) (by norm_num)
    · apply ((stretchSquare_smooth z w).comp (squareSide_smooth i)).contDiffOn.congr
      intro t ht
      exact congrArg (stretchSquare z w) (squarePath_eqOn_side i (by simpa using ht))

private lemma squarePath_trace :
    squarePath '' Icc 0 1 = (Icc 0 1 ×ℂ Icc 0 1) \ (Ioo 0 1 ×ℂ Ioo 0 1) := by
  ext u
  constructor
  · rintro ⟨t, ⟨hl, hr⟩, rfl⟩
    unfold squarePath
    split_ifs <;> simp [squareSide, Complex.mem_reProdIm] <;> constructor <;> linarith
  · rintro ⟨⟨⟨hx, hx'⟩, ⟨hy, hy'⟩⟩, hout⟩
    have boundary : u.im = 0 ∨ u.re = 1 ∨ u.im = 1 ∨ u.re = 0 := by
      by_contra! h
      exact hout ⟨⟨hx.lt_of_ne h.2.2.2.symm, hx'.lt_of_ne h.2.1⟩,
        hy.lt_of_ne h.1.symm, hy'.lt_of_ne h.2.2.1⟩
    rcases boundary with h | h | h | h
    · refine ⟨u.re / 4, ⟨by linarith, by linarith⟩, ?_⟩
      rw [squarePath_eqOn_side 0 (by norm_num; constructor <;> linarith : u.re / 4 ∈ _)]
      apply Complex.ext <;> simp [squareSide, h]
      ring
    · refine ⟨(u.im + 1) / 4, ⟨by linarith, by linarith⟩, ?_⟩
      rw [squarePath_eqOn_side 1 (by norm_num; constructor <;> linarith : (u.im + 1) / 4 ∈ _)]
      apply Complex.ext <;> simp [squareSide, h]
      ring
    · refine ⟨(3 - u.re) / 4, ⟨by linarith, by linarith⟩, ?_⟩
      rw [squarePath_eqOn_side 2 (by norm_num; constructor <;> linarith : (3 - u.re) / 4 ∈ _)]
      apply Complex.ext <;> simp [squareSide, h]
      ring
    · refine ⟨(4 - u.im) / 4, ⟨by linarith, by linarith⟩, ?_⟩
      rw [squarePath_eqOn_side 3 (by norm_num; constructor <;> linarith : (4 - u.im) / 4 ∈ _)]
      apply Complex.ext <;> simp [squareSide, h]
      ring

private lemma rectangleContour_trace {z w : ℂ} (hx : z.re < w.re) (hy : z.im < w.im) :
    (rectangleContour z w).trace = (Complex.Rectangle z w) \ (Ioo z.re w.re ×ℂ Ioo z.im w.im) := by
  change (stretchSquare z w ∘ squarePath) '' Icc 0 1 = _
  rw [image_comp, squarePath_trace]
  have coord (a b u : ℝ) (hab : a < b) :
      (a + (b - a) * u ∈ Icc a b ↔ u ∈ Icc 0 1) ∧
      (a + (b - a) * u ∈ Ioo a b ↔ u ∈ Ioo 0 1) := by
    have hle : a + (b - a) * u ≤ b ↔ u ≤ 1 := by
      calc a + (b - a) * u ≤ b ↔ (b - a) * u ≤ (b - a) * 1 := by constructor <;> intro h <;> linarith
           _ ↔ _ := mul_le_mul_iff_right₀ (sub_pos.mpr hab)
    have hlt : a + (b - a) * u < b ↔ u < 1 := by
      calc a + (b - a) * u < b ↔ (b - a) * u < (b - a) * 1 := by constructor <;> intro h <;> linarith
           _ ↔ _ := mul_lt_mul_iff_right₀ (sub_pos.mpr hab)
    simp [Set.mem_Icc, Set.mem_Ioo, hle, hlt, sub_pos.mpr hab]
  have he (v : ℂ) : stretchSquare z w v ∈ Rectangle z w \ (Ioo z.re w.re ×ℂ Ioo z.im w.im) ↔
      v ∈ (Icc 0 1 ×ℂ Icc 0 1) \ (Ioo 0 1 ×ℂ Ioo 0 1) := by
    simp only [Rectangle, uIcc_of_le hx.le, uIcc_of_le hy.le, Set.mem_sdiff, mem_reProdIm,
      stretchSquare, (coord _ _ _ hx).1, (coord _ _ _ hy).1, (coord _ _ _ hx).2, (coord _ _ _ hy).2]
  apply Subset.antisymm
  · rintro _ ⟨v, hv, rfl⟩
    exact (he v).mpr hv
  · intro u hu
    let v : ℂ := ⟨(u.re - z.re) / (w.re - z.re), (u.im - z.im) / (w.im - z.im)⟩
    have huv : stretchSquare z w v = u := by
      apply Complex.ext <;> dsimp [stretchSquare, v] <;> field_simp [sub_pos.mpr hx |>.ne', sub_pos.mpr hy |>.ne'] <;> ring
    exact ⟨v, (he v).mp (huv ▸ hu), huv⟩

/-- Integrating on an affine reparametrization of a straight side is a real
change of variable. Only the open parameter interval contributes. -/
private lemma integral_affine_side {p l : ℝ → ℂ} {a b m d lo hi : ℝ} {v : ℂ}
    (hab : a ≤ b) (hp : EqOn p (fun t ↦ l (m * t + d)) (Icc a b))
    (hl : ∀ t, HasDerivAt l v t) (hlo : m * a + d = lo) (hhi : m * b + d = hi) (g : ℂ → ℂ) :
    (∫ t in a..b, g (p t) * deriv p t) = (∫ u in lo..hi, g (l u)) * v := by
  calc
    _ = ∫ t in a..b, m • (g (l (m * t + d)) * v) := by
      apply integral_congr_Ioo_of_le hab
      intro t ht
      have hnear := hp.eventuallyEq_of_mem (Icc_mem_nhds ht.1 ht.2)
      have hdt : HasDerivAt (fun t : ℝ ↦ m * t + d) m t := by
        simpa using ((hasDerivAt_id' t).const_mul m).add_const d
      have hvel := ((hl _).scomp t hdt).congr_of_eventuallyEq hnear
      simp [hp (Ioo_subset_Icc_self ht), hvel.deriv, Complex.real_smul, mul_left_comm]
    _ = _ := by
      rw [intervalIntegral.integral_smul, smul_integral_comp_mul_add (fun t ↦ g (l t) * v),
        hlo, hhi, intervalIntegral.integral_mul_const]

private lemma rectangleContour_integral (z w : ℂ) {g : ℂ → ℂ}
    (hg : ContinuousOn g (rectangleContour z w).trace) :
    (PettisMeasure.complex (rectangleContour z w).measure).scalarIntegral g = rectangleIntegral g z w := by
  let p : ℝ → ℂ := (rectangleContour z w).toContinuousMap
  let F (t : ℝ) := g (p t) * deriv p t
  have hside (i : Fin 4) :
      EqOn p (fun t ↦ stretchSquare z w (squareSide i t)) (Icc (i.val / 4 : ℝ) ((i.val + 1) / 4)) :=
    fun _ ht ↦ congrArg (stretchSquare z w) (squarePath_eqOn_side i ht)
  let H (y x : ℝ) := (x : ℂ) + y * I
  let V (x y : ℝ) := (x : ℂ) + y * I
  have hH (y x : ℝ) : HasDerivAt (H y) 1 x := by
    simpa [H] using Complex.ofRealCLM.hasDerivAt.add_const ((y : ℂ) * I) (x := x)
  have hV (x y : ℝ) : HasDerivAt (V x) I y := by
    simpa [V] using (Complex.ofRealCLM.hasDerivAt.mul_const I).const_add (x : ℂ) (x := y)
  let dx := w.re - z.re
  let dy := w.im - z.im
  have h₀ : (∫ t in (0 : ℝ)..1/4, F t) = (∫ u in z.re..w.re, g (H z.im u)) * 1 := by
    apply integral_affine_side (m := 4 * dx) (d := z.re) (by norm_num) _ (hH _) _ _ g
    · intro t ht
      rw [hside 0 (by simpa using ht)]
      apply Complex.ext <;> simp [stretchSquare, squareSide, H, dx]
      ring
    all_goals dsimp [dx]; ring
  have h₁ : (∫ t in (1/4 : ℝ)..1/2, F t) = (∫ u in z.im..w.im, g (V w.re u)) * I := by
    apply integral_affine_side (m := 4 * dy) (d := z.im - dy) (by norm_num) _ (hV _) _ _ g
    · intro t ht
      rw [hside 1 (by norm_num; exact ht)]
      apply Complex.ext <;> simp [stretchSquare, squareSide, V, dy]
      ring
    all_goals dsimp [dy]; ring
  have h₂ : (∫ t in (1/2 : ℝ)..3/4, F t) = (∫ u in w.re..z.re, g (H w.im u)) * 1 := by
    apply integral_affine_side (m := -(4 * dx)) (d := z.re + 3 * dx) (by norm_num) _ (hH _) _ _ g
    · intro t ht
      rw [hside 2 (by norm_num; exact ht)]
      apply Complex.ext <;> simp [stretchSquare, squareSide, H, dx]
      ring
    all_goals dsimp [dx]; ring
  have h₃ : (∫ t in (3/4 : ℝ)..1, F t) = (∫ u in w.im..z.im, g (V z.re u)) * I := by
    apply integral_affine_side (m := -(4 * dy)) (d := z.im + 4 * dy) (by norm_num) _ (hV _) _ _ g
    · intro t ht
      rw [hside 3 (by norm_num; exact ht)]
      apply Complex.ext <;> simp [stretchSquare, squareSide, V, dy]
      ring
    all_goals dsimp [dy]; ring
  have hi {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) : IntervalIntegrable F volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
      (((rectangleContour z w).integrableOn_mul_deriv hg).mono_set (Icc_subset_Icc ha hb))
  rw [((rectangleContour z w).scalarIntegral_eq_intervalIntegral hg).2]
  change (∫ t in (0 : ℝ)..1, F t) = _
  rw [← integral_add_adjacent_intervals (hi (by norm_num) (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num))
        (hi (by norm_num) (by norm_num) (by norm_num)),
    ← integral_add_adjacent_intervals (hi (by norm_num) (by norm_num : (0 : ℝ) ≤ 1/4) (by norm_num))
        (hi (by norm_num) (by norm_num) (by norm_num)),
    ← integral_add_adjacent_intervals (hi (by norm_num) (by norm_num : (1/2 : ℝ) ≤ 3/4) (by norm_num))
        (hi (by norm_num) (by norm_num) (by norm_num)), h₀, h₁, h₂, h₃]
  simp only [rectangleIntegral, Complex.wedgeIntegral, H, V, smul_eq_mul]
  ring

private lemma exists_rectangleContour_ordered {z w : ℂ} (hx : z.re < w.re) (hy : z.im < w.im) :
    ∃ γ : PositiveSimpleContour, γ.val.trace ⊆ Rectangle z w ∧ γ.interior ⊆ Rectangle z w ∧
      ∀ g : ℂ → ℂ, ContinuousOn g (Rectangle z w) →
        (PettisMeasure.complex γ.val.measure).scalarIntegral g = rectangleIntegral g z w := by
  classical
  let p := rectangleContour z w
  let B := Ioo z.re w.re ×ℂ Ioo z.im w.im
  have ht : p.trace = Rectangle z w \ B := rectangleContour_trace hx hy
  have htR : p.trace ⊆ Rectangle z w := ht ▸ sdiff_subset
  have hindex (u : ℂ) (hu : u ∉ p.trace) :
      p.index u = if u ∈ Rectangle z w then 1 else 0 := by
    have hk : ContinuousOn (fun v ↦ (v - u)⁻¹) p.trace :=
      (continuousOn_id.sub continuousOn_const).inv₀ fun v hv ↦ sub_ne_zero.mpr (ne_of_mem_of_not_mem hv hu)
    rw [ComplexContour.index, rectangleContour_integral z w hk]
    split_ifs with h
    · have hin : u ∈ B := by by_contra hn; exact hu (ht ▸ ⟨h, hn⟩)
      rw [rectangleIntegral_sub_inv hin, inv_mul_cancel₀ (by simp [Real.pi_ne_zero, I_ne_zero])]
    · have hd : DifferentiableOn ℂ (fun v : ℂ ↦ (v - u)⁻¹) (Rectangle z w) :=
        (differentiableOn_id.sub_const u).inv fun v hv ↦ sub_ne_zero.mpr (ne_of_mem_of_not_mem hv h)
      rw [rectangleIntegral, wedgeIntegral_add_wedgeIntegral_eq,
        integral_boundary_rect_eq_zero_of_differentiableOn _ z w hd, mul_zero]
  have hinj : InjOn p.toContinuousMap (Ico 0 1) :=
    (stretchSquare_injective hx hy).comp_injOn squarePath_injOn
  let γ : PositiveSimpleContour := ⟨p, hinj, fun u hu ↦ by
    rw [hindex u hu]; split <;> simp⟩
  refine ⟨γ, htR, fun u hu ↦ ?_, fun g hg ↦ rectangleContour_integral z w (hg.mono htR)⟩
  by_contra h
  have := hu.2
  change p.index u = 1 at this
  simp [hindex u hu.1, h] at this

end RectangleContour

/-- A nondegenerate rectangle admits a positively oriented simple boundary contour.
Its scalar integral agrees, up to orientation, with the sum of the two wedge
integrals around the rectangle. -/
theorem exists_positiveSimpleContour_rectangle (z w : ℂ) (hre : z.re ≠ w.re) (him : z.im ≠ w.im) :
    ∃ γ : PositiveSimpleContour, γ.val.trace ⊆ Complex.Rectangle z w ∧
      γ.interior ⊆ Complex.Rectangle z w ∧
      ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧
        ∀ g : ℂ → ℂ, ContinuousOn g (Complex.Rectangle z w) →
          (PettisMeasure.complex γ.val.measure).scalarIntegral g =
            ε * (Complex.wedgeIntegral z w g + Complex.wedgeIntegral w z g) := by
  wlog hx : z.re < w.re generalizing z w
  · obtain ⟨γ, ht, hi, ε, hε, h⟩ := this w z hre.symm him.symm (lt_of_le_of_ne (le_of_not_gt hx) hre.symm)
    have hR : Complex.Rectangle w z = Complex.Rectangle z w := by
      simp only [Complex.Rectangle, uIcc_comm w.re z.re, uIcc_comm w.im z.im]
    rw [hR] at ht hi h
    exact ⟨γ, ht, hi, ε, hε, fun g hg ↦ (h g hg).trans (by rw [add_comm])⟩
  rcases lt_or_gt_of_ne him with hy | hy
  · obtain ⟨γ, ht, hi, h⟩ := exists_rectangleContour_ordered hx hy
    exact ⟨γ, ht, hi, 1, Or.inl rfl, fun g hg ↦ by simpa [rectangleIntegral] using h g hg⟩
  · let a : ℂ := ⟨z.re, w.im⟩
    let b : ℂ := ⟨w.re, z.im⟩
    obtain ⟨γ, ht, hi, h⟩ := exists_rectangleContour_ordered (z := a) (w := b) hx hy
    have hR : Complex.Rectangle a b = Complex.Rectangle z w := by
      simp only [a, b, Complex.Rectangle, uIcc_comm w.im z.im]
    rw [hR] at ht hi h
    refine ⟨γ, ht, hi, -1, Or.inr rfl, fun g hg ↦ ?_⟩
    rw [h g hg, rectangleIntegral_eq, Complex.wedgeIntegral_add_wedgeIntegral_eq]
    simp only [a, b, intervalIntegral.integral_symm w.im z.im, smul_eq_mul]
    ring

/-- Vanishing scalar integrals on simple contours imply complex differentiability
by the rectangular form of Morera's theorem. -/
private theorem differentiableOn_of_scalarIntegral_eq_zero {U : Set ℂ} (hU : IsOpen U)
    {g : ℂ → ℂ} (hg : ContinuousOn g U)
    (hzero : ∀ γ : PositiveSimpleContour, γ.val.trace ⊆ U → γ.interior ⊆ U →
      (PettisMeasure.complex γ.val.measure).scalarIntegral g = 0) : DifferentiableOn ℂ g U := by
  refine (Complex.isConservativeOn_and_continuousOn_iff_isDifferentiableOn hU).1 ⟨?_, hg⟩
  intro z w hrect
  rw [← add_eq_zero_iff_eq_neg]
  by_cases hre : z.re = w.re
  · rw [Complex.wedgeIntegral_add_wedgeIntegral_eq]
    simp [hre]
  by_cases him : z.im = w.im
  · rw [Complex.wedgeIntegral_add_wedgeIntegral_eq]
    simp [him]
  obtain ⟨γ, htrace, hinterior, ε, hε, heq⟩ := exists_positiveSimpleContour_rectangle z w hre him
  have h := hzero γ (htrace.trans hrect) (hinterior.trans hrect)
  rw [heq g (hg.mono hrect)] at h
  have hε₀ : ε ≠ 0 := by rcases hε with rfl | rfl <;> simp
  exact (mul_eq_zero.mp h).resolve_left hε₀

section Criteria

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℂ E] [T2Space E] [PolynormableSpace ℂ E]
variable {Ω : Set ℂ} (hΩ : IsOpen Ω) (hconn : IsConnected Ω) (f : ℂ → E)
include hΩ hconn

section ScalarCauchy

omit hΩ hconn
open Metric Complex

private lemma ComplexContour.compact_trace (γ : ComplexContour) : IsCompact γ.trace :=
  isCompact_Icc.image γ.toContinuousMap.continuous

private lemma ComplexContour.ae_mem_trace (γ : ComplexContour) :
    ∀ᵐ w ∂γ.measure.variation, w ∈ γ.trace := by
  rw [ae_iff]
  exact γ.variation_compl_trace

private lemma ComplexContour.scalarIntegral_const_mul (γ : ComplexContour) (c : ℂ) (g : ℂ → ℂ) :
    (PettisMeasure.complex γ.measure).scalarIntegral (fun w ↦ c * g w) =
      c * (PettisMeasure.complex γ.measure).scalarIntegral g := by
  simp only [PettisMeasure.scalarIntegral, VectorMeasure.integral_eq_setToFun]
  apply setToFun_smul _ _ c g
  intro a s z
  simp [VectorMeasure.transpose, mul_left_comm]

private lemma ComplexContour.scalarIntegral_sub (γ : ComplexContour) {g h : ℂ → ℂ}
    (hg : ContinuousOn g γ.trace) (hh : ContinuousOn h γ.trace) :
    (PettisMeasure.complex γ.measure).scalarIntegral (fun w ↦ g w - h w) =
      (PettisMeasure.complex γ.measure).scalarIntegral g -
        (PettisMeasure.complex γ.measure).scalarIntegral h :=
  VectorMeasure.integral_fun_sub (γ.scalarIntegral_eq_intervalIntegral hg).1
    (γ.scalarIntegral_eq_intervalIntegral hh).1

/-- Bounded convergence for kernels continuous on the contour trace. -/
private lemma ComplexContour.tendsto_scalarIntegral (γ : ComplexContour) {l : Filter ℂ}
    [l.IsCountablyGenerated] {K : ℂ → ℂ → ℂ} {k : ℂ → ℂ}
    (hc : ∀ᶠ z in l, ContinuousOn (K z) γ.trace)
    (hb : ∃ C : ℝ, ∀ᶠ z in l, ∀ w ∈ γ.trace, ‖K z w‖ ≤ C)
    (ht : ∀ w ∈ γ.trace, Tendsto (fun z ↦ K z w) l (𝓝 (k w))) :
    Tendsto (fun z ↦ (PettisMeasure.complex γ.measure).scalarIntegral (K z)) l
      (𝓝 ((PettisMeasure.complex γ.measure).scalarIntegral k)) := by
  have : IsFiniteMeasure γ.measure.variation :=
    (integrable_const_iff_isFiniteMeasure (one_ne_zero : (1 : ℂ) ≠ 0)).mp
      (γ.scalarIntegral_eq_intervalIntegral continuousOn_const).1
  apply VectorMeasure.tendsto_integral_filter_of_norm_le_const
  · exact hc.mono fun z hz ↦ (γ.scalarIntegral_eq_intervalIntegral hz).1.aestronglyMeasurable
  · obtain ⟨C, hC⟩ := hb
    exact ⟨C, hC.mono fun z hz ↦ γ.ae_mem_trace.mono (hz ·)⟩
  · exact γ.ae_mem_trace.mono (ht ·)

/-- A locally uniformly bounded family of holomorphic kernels may be differentiated
under the contour integral. Cauchy's estimate bounds the difference quotients. -/
private lemma ComplexContour.differentiableOn_scalarIntegral (γ : ComplexContour) {U : Set ℂ}
    (hU : IsOpen U) {K : ℂ → ℂ → ℂ} (hc : ∀ z ∈ U, ContinuousOn (K z) γ.trace)
    (hd : ∀ w ∈ γ.trace, DifferentiableOn ℂ (fun z ↦ K z w) U)
    (hb : ∀ M : Set ℂ, IsCompact M → M ⊆ U → ∃ C : ℝ, ∀ z ∈ M, ∀ w ∈ γ.trace, ‖K z w‖ ≤ C) :
    DifferentiableOn ℂ (fun z ↦ (PettisMeasure.complex γ.measure).scalarIntegral (K z)) U := by
  intro x hx
  obtain ⟨r, hr, hball⟩ := nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hx)
  obtain ⟨C, hC⟩ := hb _ (isCompact_closedBall x r) hball
  have hr' := half_pos hr
  have hsmall : ball x (r / 2) ⊆ closedBall x r :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (half_le_self hr.le))
  have hderiv (w : ℂ) (hw : w ∈ γ.trace) (y : ℂ) (hy : y ∈ ball x (r / 2)) :
      ‖deriv (fun z ↦ K z w) y‖ ≤ C / (r / 2) := by
    have hs : closedBall y (r / 2) ⊆ closedBall x r :=
      closedBall_subset_closedBall' (by have := mem_ball.mp hy; linarith)
    apply norm_deriv_le_of_forall_mem_sphere_norm_le hr'
      ((hd w hw).diffContOnCl_ball (hs.trans hball))
    exact fun z hz ↦ hC z (hs (sphere_subset_closedBall hz)) w hw
  let Q (y w : ℂ) := slope (fun z ↦ K z w) x y
  have hnear : ∀ᶠ y in 𝓝[≠] x, y ∈ ball x (r / 2) :=
    mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hr')
  have hQ : Tendsto (fun y ↦ (PettisMeasure.complex γ.measure).scalarIntegral (Q y)) (𝓝[≠] x)
      (𝓝 ((PettisMeasure.complex γ.measure).scalarIntegral (fun w ↦ deriv (fun z ↦ K z w) x))) := by
    apply γ.tendsto_scalarIntegral
    · filter_upwards [hnear] with y hy
      exact continuousOn_const.mul ((hc y (hball (hsmall hy))).sub (hc x hx))
    · refine ⟨C / (r / 2), ?_⟩
      filter_upwards [hnear, self_mem_nhdsWithin] with y hy hyx
      intro w hw
      have hs := (convex_ball x (r / 2)).norm_image_sub_le_of_norm_deriv_le
        (fun z hz ↦ (hd w hw).differentiableAt (hU.mem_nhds (hball (hsmall hz))))
        (hderiv w hw) (mem_ball_self hr') hy
      change ‖slope (fun z ↦ K z w) x y‖ ≤ _
      rw [slope_def_field, norm_div]
      exact (div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hyx))).mpr hs
    · exact fun w hw ↦ ((hd w hw).differentiableAt (hU.mem_nhds hx)).hasDerivAt.tendsto_slope
  apply DifferentiableAt.differentiableWithinAt
  apply HasDerivAt.differentiableAt
  apply hasDerivAt_iff_tendsto_slope.mpr
  apply hQ.congr'
  filter_upwards [hnear] with y hy
  simp only [Q, slope, vsub_eq_sub, smul_eq_mul]
  rw [γ.scalarIntegral_const_mul, γ.scalarIntegral_sub (hc y (hball (hsmall hy))) (hc x hx)]

private lemma ComplexContour.continuousOn_inv_sub (γ : ComplexContour) {z : ℂ} (hz : z ∉ γ.trace) :
    ContinuousOn (fun w ↦ (w - z)⁻¹) γ.trace :=
  (continuousOn_id.sub continuousOn_const).inv₀ fun _ hw ↦ sub_ne_zero.mpr (ne_of_mem_of_not_mem hw hz)

private lemma ComplexContour.differentiableOn_cauchyTransform (γ : ComplexContour) {g : ℂ → ℂ}
    (hg : ContinuousOn g γ.trace) : DifferentiableOn ℂ
      (fun z ↦ (PettisMeasure.complex γ.measure).scalarIntegral (fun w ↦ (w - z)⁻¹ * g w)) γ.traceᶜ := by
  apply γ.differentiableOn_scalarIntegral γ.compact_trace.isClosed.isOpen_compl
  · exact fun z hz ↦ (γ.continuousOn_inv_sub hz).mul hg
  · intro w hw
    exact ((differentiableOn_const w).sub differentiableOn_id |>.inv fun z hz ↦
      sub_ne_zero.mpr (ne_of_mem_of_not_mem hw hz)).mul (differentiableOn_const (g w))
  · intro M hM hs
    have hc : ContinuousOn (fun p : ℂ × ℂ ↦ (p.2 - p.1)⁻¹ * g p.2) (M ×ˢ γ.trace) :=
      (((continuousOn_snd (s := M ×ˢ γ.trace)).sub continuousOn_fst).inv₀ fun p hp ↦
        sub_ne_zero.mpr (ne_of_mem_of_not_mem hp.2 (hs hp.1))).mul
        (hg.comp continuousOn_snd mapsTo_snd_prod)
    obtain ⟨C, hC⟩ := (hM.prod γ.compact_trace).exists_bound_of_continuousOn hc
    exact ⟨C, fun z hz w hw ↦ hC (z, w) ⟨hz, hw⟩⟩

private lemma ComplexContour.tendsto_cauchyTransform (γ : ComplexContour) {g : ℂ → ℂ}
    (hg : ContinuousOn g γ.trace) : Tendsto
      (fun z ↦ (PettisMeasure.complex γ.measure).scalarIntegral (fun w ↦ (w - z)⁻¹ * g w))
      (cocompact ℂ) (𝓝 0) := by
  have hzero : (PettisMeasure.complex γ.measure).scalarIntegral (fun _ ↦ 0) = 0 :=
    VectorMeasure.integral_zero
  have : (cocompact ℂ).IsCountablyGenerated := by
    rw [← cobounded_eq_cocompact]
    infer_instance
  rw [← hzero]
  apply γ.tendsto_scalarIntegral
  · filter_upwards [γ.compact_trace.compl_mem_cocompact] with z hz
    exact (γ.continuousOn_inv_sub hz).mul hg
  · obtain ⟨R, hR⟩ := γ.compact_trace.exists_bound_of_continuousOn (f := id) continuousOn_id
    obtain ⟨C, hC⟩ := γ.compact_trace.exists_bound_of_continuousOn hg
    refine ⟨C, ?_⟩
    filter_upwards [tendsto_norm_cocompact_atTop.eventually_ge_atTop (R + 1)] with z hz
    intro w hw
    have hzw := norm_sub_norm_le z w
    rw [norm_sub_rev] at hzw
    have h1 : 1 ≤ ‖w - z‖ := by have := hR w hw; change ‖w‖ ≤ R at this; linarith
    rw [norm_mul, norm_inv]
    exact (mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ h1) (norm_nonneg (g w))).trans
      ((one_mul _).le.trans (hC w hw))
  · intro w _
    rw [← cobounded_eq_cocompact]
    simpa using ((tendsto_inv₀_cobounded.comp (tendsto_const_sub_cobounded w)).mul_const (g w))

private lemma ComplexContour.differentiableOn_dslopeIntegral (γ : ComplexContour) {U : Set ℂ}
    (hU : IsOpen U) (htr : γ.trace ⊆ U) {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g U) :
    DifferentiableOn ℂ (fun z ↦ (PettisMeasure.complex γ.measure).scalarIntegral (dslope g z)) U := by
  have hd := (hg.analyticOnNhd hU).dslope
  apply γ.differentiableOn_scalarIntegral hU
  · exact fun z _ ↦ (hd z).differentiableOn.continuousOn.mono htr
  · intro w _
    apply (hd w).differentiableOn.congr
    intro z _
    rcases eq_or_ne w z with rfl | hne
    · rfl
    · rw [dslope_of_ne _ hne, dslope_of_ne _ hne.symm, slope_comm]
  · intro M hM hs
    obtain ⟨C, hC⟩ := norm_dslope_le_on hU hg (hM.union γ.compact_trace) (union_subset hs htr)
    exact ⟨C, fun z hz w hw ↦ hC z (.inl hz) w (.inr hw)⟩

private lemma PositiveSimpleContour.continuousAt_index (γ : PositiveSimpleContour) {x : ℂ}
    (hx : x ∉ γ.val.trace) : ContinuousAt γ.val.index x := by
  have hd := γ.val.differentiableOn_cauchyTransform (continuousOn_const (c := (1 : ℂ)))
  change ContinuousAt (fun y ↦ _ * (PettisMeasure.complex γ.val.measure).scalarIntegral (fun w ↦ (w - y)⁻¹)) x
  simpa only [mul_one] using
    (hd.continuousOn.continuousAt (γ.val.compact_trace.isClosed.isOpen_compl.mem_nhds hx)).const_mul
      (2 * (Real.pi : ℂ) * I)⁻¹

/-- The index is locally constant off the trace, since it is continuous there and takes
only two values. -/
private lemma PositiveSimpleContour.eventually_index_eq (γ : PositiveSimpleContour) {x : ℂ}
    (hx : x ∉ γ.val.trace) : ∀ᶠ y in 𝓝 x, γ.val.index y = γ.val.index x := by
  have htr := γ.val.compact_trace.isClosed.isOpen_compl.mem_nhds hx
  have hc := γ.continuousAt_index hx
  rcases γ.property.2 x hx with h | h
  · filter_upwards [htr, hc.eventually_ne (h ▸ zero_ne_one)] with y hy hn using
      ((γ.property.2 y hy).resolve_right hn).trans h.symm
  · filter_upwards [htr, hc.eventually_ne (h ▸ one_ne_zero)] with y hy hn using
      ((γ.property.2 y hy).resolve_left hn).trans h.symm

private lemma PositiveSimpleContour.eventually_index_zero (γ : PositiveSimpleContour) :
    ∀ᶠ y in cocompact ℂ, γ.val.index y = 0 := by
  have ht : Tendsto γ.val.index (cocompact ℂ) (𝓝 0) := by
    change Tendsto (fun y ↦ _ * (PettisMeasure.complex γ.val.measure).scalarIntegral (fun w ↦ (w - y)⁻¹)) _ _
    simpa only [mul_one, mul_zero] using
      (γ.val.tendsto_cauchyTransform (continuousOn_const (c := (1 : ℂ)))).const_mul
        (2 * (Real.pi : ℂ) * I)⁻¹
  filter_upwards [γ.val.compact_trace.compl_mem_cocompact, ht.eventually_ne zero_ne_one]
    with y hy hn using (γ.property.2 y hy).resolve_right hn

private lemma ComplexContour.scalarIntegral_dslope (γ : ComplexContour) {g : ℂ → ℂ}
    (hg : ContinuousOn g γ.trace) {x : ℂ} (hx : x ∉ γ.trace) :
    (PettisMeasure.complex γ.measure).scalarIntegral (dslope g x) =
      (PettisMeasure.complex γ.measure).scalarIntegral (fun w ↦ (w - x)⁻¹ * g w) -
        g x * (2 * (Real.pi : ℂ) * I) * γ.index x := by
  have hk := γ.continuousOn_inv_sub hx
  have hc : (2 * (Real.pi : ℂ) * I) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  rw [ComplexContour.index, mul_assoc, mul_inv_cancel_left₀ hc, ← γ.scalarIntegral_const_mul,
    ← γ.scalarIntegral_sub (g := fun w ↦ (w - x)⁻¹ * g w) (h := fun w ↦ g x * (w - x)⁻¹) (hk.mul hg) (continuousOn_const.mul hk)]
  apply VectorMeasure.integral_congr_ae
  filter_upwards [γ.ae_mem_trace] with w hw
  rw [dslope_of_ne g (ne_of_mem_of_not_mem hw hx)]
  simp only [slope, vsub_eq_sub, smul_eq_mul]
  ring

/-- Dixon's argument for a finite weighted family. Glue the integral of the divided
difference to the exterior Cauchy transform wherever the total index vanishes. -/
private lemma sum_scalarIntegral_dslope_eq_zero {ι : Type*} (s : Finset ι)
    (γ : ι → PositiveSimpleContour) (c : ι → ℂ) {U : Set ℂ} (hU : IsOpen U)
    (htr : ∀ i ∈ s, (γ i).val.trace ⊆ U)
    (hind : ∀ x ∉ U, ∑ i ∈ s, c i * (γ i).val.index x = 0)
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g U) {z : ℂ} (hz : z ∈ U) :
    ∑ i ∈ s, c i * (PettisMeasure.complex (γ i).val.measure).scalarIntegral (dslope g z) = 0 := by
  classical
  let A (x : ℂ) := ∑ i ∈ s, c i * (PettisMeasure.complex (γ i).val.measure).scalarIntegral
    (fun w ↦ (w - x)⁻¹ * g w)
  let B (x : ℂ) := ∑ i ∈ s, c i * (PettisMeasure.complex (γ i).val.measure).scalarIntegral (dslope g x)
  let J (x : ℂ) := ∑ i ∈ s, c i * (γ i).val.index x
  have hc i (hi : i ∈ s) := hg.continuousOn.mono (htr i hi)
  have hBA (x) (hx : ∀ i ∈ s, x ∉ (γ i).val.trace) (hj : J x = 0) : B x = A x := by
    calc
      B x = A x - (g x * (2 * (Real.pi : ℂ) * I)) * J x := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i hi
        rw [(γ i).val.scalarIntegral_dslope (hc i hi) (hx i hi)]
        ring
      _ = A x := by rw [hj, mul_zero, sub_zero]
  let F x := if x ∈ U then B x else A x
  have hFA (x) (hx : ∀ i ∈ s, x ∉ (γ i).val.trace) (hj : J x = 0) : F x = A x := by
    simp [F, hBA x hx hj]
  have hd : Differentiable ℂ F := by
    intro x
    by_cases hx : x ∈ U
    · have hdB : DifferentiableOn ℂ B U := DifferentiableOn.fun_sum fun i hi ↦
        ((γ i).val.differentiableOn_dslopeIntegral hU (htr i hi) hg).const_mul _
      apply (hdB.differentiableAt (hU.mem_nhds hx)).congr_of_eventuallyEq
      filter_upwards [hU.mem_nhds hx] with y hy using ite_eq_left hy
    · have hxt (i) (hi : i ∈ s) : x ∉ (γ i).val.trace := fun h ↦ hx (htr i hi h)
      have hdA : DifferentiableAt ℂ A x := DifferentiableAt.fun_sum fun i hi ↦
        (((γ i).val.differentiableOn_cauchyTransform (hc i hi)).differentiableAt
          ((γ i).val.compact_trace.isClosed.isOpen_compl.mem_nhds (hxt i hi))).const_mul _
      apply hdA.congr_of_eventuallyEq
      have ht := (s.eventually_all).mpr fun i hi ↦
        (γ i).val.compact_trace.isClosed.isOpen_compl.mem_nhds (hxt i hi)
      have hj := (s.eventually_all).mpr fun i hi ↦ (γ i).eventually_index_eq (hxt i hi)
      filter_upwards [ht, hj] with y hy hyj
      exact hFA y hy ((Finset.sum_congr rfl fun i hi ↦ congrArg (c i * ·) (hyj i hi)).trans (hind x hx))
  have ht : Tendsto A (cocompact ℂ) (𝓝 0) := by
    simpa [A] using tendsto_finsetSum s fun i hi ↦
      ((γ i).val.tendsto_cauchyTransform (hc i hi)).const_mul (c i)
  have htF : Tendsto F (cocompact ℂ) (𝓝 0) := by
    apply ht.congr'
    have htr' := s.eventually_all.mpr fun i _ ↦ (γ i).val.compact_trace.compl_mem_cocompact
    have hind' := s.eventually_all.mpr fun i _ ↦ (γ i).eventually_index_zero
    filter_upwards [htr', hind'] with x hx hj
    exact (hFA x hx (Finset.sum_eq_zero fun i hi ↦ by rw [hj i hi, mul_zero])).symm
  simpa [F, hz, B] using hd.apply_eq_of_tendsto_cocompact z htF

/-- Cauchy–Goursat for a null-homologous weighted family, obtained by applying the
divided-difference formula to the function `w ↦ (w - z) * g w`. -/
private lemma sum_scalarIntegral_eq_zero {ι : Type*} (s : Finset ι)
    (γ : ι → PositiveSimpleContour) (c : ι → ℂ) {U : Set ℂ} (hU : IsOpen U)
    (htr : ∀ i ∈ s, (γ i).val.trace ⊆ U)
    (hind : ∀ x ∉ U, ∑ i ∈ s, c i * (γ i).val.index x = 0)
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g U) :
    ∑ i ∈ s, c i * (PettisMeasure.complex (γ i).val.measure).scalarIntegral g = 0 := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
  · simp
  let z := (γ i).val.toContinuousMap 0
  have hz : z ∈ U := htr i hi ⟨0, by simp, rfl⟩
  let G (w : ℂ) := (w - z) * g w
  have he : dslope G z = g := by
    funext w
    rcases eq_or_ne w z with rfl | hne
    · have h := ((hasDerivAt_id' z).sub_const z).fun_mul (hg.differentiableAt (hU.mem_nhds hz)).hasDerivAt
      simpa [dslope_same, G] using h.deriv
    · simp [dslope_of_ne _ hne, slope, G, sub_ne_zero.mpr hne, smul_eq_mul]
  rw [← he]
  exact sum_scalarIntegral_dslope_eq_zero s γ c hU htr hind ((differentiableOn_id.sub_const z).mul hg) hz

/-- Paper: Theorem C.5.2.4(1–2), p. 965. Scalar Cauchy–Goursat for a simple contour
of index zero outside the open set of holomorphy.
Deviation: The conclusion uses the parameter integral and the hypothesis uses the
index outside the domain. -/
theorem PositiveSimpleContour.integral_eq_zero_of_index_eq_zero (γ : PositiveSimpleContour)
    {U : Set ℂ} (hU : IsOpen U) (htrace : γ.val.trace ⊆ U)
    (hindex : ∀ z ∉ U, γ.val.index z = 0) {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g U) :
    (∫ t in Icc (0 : ℝ) 1, g (γ.val.toContinuousMap t) *
      deriv (fun s ↦ γ.val.toContinuousMap s) t) = 0 := by
  rw [← (γ.val.scalarIntegral_eq_integral (hg.continuousOn.mono htrace)).2]
  simpa using sum_scalarIntegral_eq_zero ({γ} : Finset PositiveSimpleContour) id (fun _ ↦ 1) hU
    (by simpa using htrace) (by simpa using hindex) hg

private lemma PositiveSimpleContour.scalar_cauchy {U : Set ℂ} (hU : IsOpen U)
    (γ : PositiveSimpleContour) (htr : γ.val.trace ⊆ U) (hint : γ.interior ⊆ U)
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g U) {z : ℂ} (hz : z ∈ γ.interior) :
    g z = (2 * (Real.pi : ℂ) * I)⁻¹ *
      (PettisMeasure.complex γ.val.measure).scalarIntegral (fun w ↦ (w - z)⁻¹ * g w) := by
  let c : ℂ := 2 * (Real.pi : ℂ) * I
  have hc : c ≠ 0 := by simp [c, Real.pi_ne_zero, I_ne_zero]
  have hzero := sum_scalarIntegral_dslope_eq_zero ({γ} : Finset PositiveSimpleContour) id (fun _ ↦ 1) hU
    (by simpa using htr) (by
      intro x hx
      have hxt : x ∉ γ.val.trace := fun h ↦ hx (htr h)
      simpa using (γ.property.2 x hxt).resolve_right (fun h ↦ hx (hint ⟨hxt, h⟩))) hg (hint hz)
  simp only [Finset.sum_singleton, id_eq, one_mul] at hzero
  rw [γ.val.scalarIntegral_dslope (hg.continuousOn.mono htr) hz.1, hz.2, mul_one] at hzero
  rw [sub_eq_zero.mp hzero, mul_comm (g z), inv_mul_cancel_left₀ hc]

end ScalarCauchy

/-- Paper: Theorem C.5.2.4(1–2), p. 965. Weak holomorphy is equivalent to weak
continuity and vanishing weak Pettis integrals around simple contours in the domain. -/
theorem weaklyHolomorphicOn_iff_contourIntegral_eq_zero :
    WeaklyHolomorphicOn f Ω ↔ WeaklyContinuousOn f Ω ∧
      ∀ γ : PositiveSimpleContour, γ.val.trace ⊆ Ω → γ.interior ⊆ Ω →
        ∃ hi : PettisWeaklyIntegrable (.complex γ.val.measure) f,
          pettisWeakIntegral (.complex γ.val.measure) f hi = 0 := by
  constructor
  · intro hf
    have hc : WeaklyContinuousOn f Ω := fun φ ↦ (hf φ).continuousOn
    refine ⟨hc, fun γ htrace hinterior ↦ ?_⟩
    have hscalar (φ : StrongDual ℂ E) := γ.val.scalarIntegral_eq_integral ((hc φ).mono htrace)
    refine ⟨fun φ ↦ (hscalar φ).1, LinearMap.ext fun φ ↦ ?_⟩
    change (PettisMeasure.complex γ.val.measure).scalarIntegral (φ ∘ f) = 0
    rw [(hscalar φ).2]
    apply γ.integral_eq_zero_of_index_eq_zero hΩ htrace _ (hf φ)
    intro z hz
    have hzt : z ∉ γ.val.trace := fun h ↦ hz (htrace h)
    exact (γ.property.2 z hzt).resolve_right fun h ↦ hz (hinterior ⟨hzt, h⟩)
  · rintro ⟨hc, hzero⟩ φ
    apply differentiableOn_of_scalarIntegral_eq_zero hΩ (hc φ)
    intro γ htrace hinterior
    obtain ⟨hi, h⟩ := hzero γ htrace hinterior
    exact congrArg (fun v : PettisWeakCompletion E ↦
      (show Module.Dual ℂ (StrongDual ℂ E) from v) φ) h

/-- Paper: Theorem C.5.2.4(1,3), p. 965. Weak holomorphy is equivalent to weak
continuity and the Cauchy formula in the algebraic dual of the continuous dual. -/
theorem weaklyHolomorphicOn_iff_weak_cauchyIntegral :
    WeaklyHolomorphicOn f Ω ↔ WeaklyContinuousOn f Ω ∧
      ∀ (γ : PositiveSimpleContour), γ.val.trace ⊆ Ω → γ.interior ⊆ Ω →
        ∀ z ∈ γ.interior,
          ∃ hi : PettisWeaklyIntegrable (.complex γ.val.measure) (fun w ↦ (w - z)⁻¹ • f w),
            toPettisWeakCompletion E (f z) =
              (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
                pettisWeakIntegral (.complex γ.val.measure) (fun w ↦ (w - z)⁻¹ • f w) hi := by
  constructor
  · intro hf
    refine ⟨fun φ ↦ (hf φ).continuousOn, ?_⟩
    intro γ htr hint z hz
    have hi : PettisWeaklyIntegrable (.complex γ.val.measure) (fun w ↦ (w - z)⁻¹ • f w) := by
      intro φ
      simp only [map_smul, smul_eq_mul]
      exact (γ.val.scalarIntegral_eq_intervalIntegral
        ((γ.val.continuousOn_inv_sub hz.1).mul ((hf φ).continuousOn.mono htr))).1
    refine ⟨hi, LinearMap.ext fun φ ↦ ?_⟩
    change φ (f z) = _ * (PettisMeasure.complex γ.val.measure).scalarIntegral
      (fun w ↦ φ ((w - z)⁻¹ • f w))
    simp only [map_smul, smul_eq_mul]
    exact γ.scalar_cauchy hΩ htr hint (hf φ) hz
  · rintro ⟨hc, hformula⟩ φ x hx
    obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hΩ.mem_nhds hx)
    obtain ⟨γ, _, htrace, hinterior, _, _⟩ := exists_positiveSimpleContour_circle x hr
    have htr : γ.val.trace ⊆ Ω := htrace ▸ Metric.sphere_subset_closedBall.trans hball
    have hint : γ.interior ⊆ Ω := hinterior ▸ Metric.ball_subset_closedBall.trans hball
    have hnb : γ.interior ∈ 𝓝 x := hinterior ▸ Metric.ball_mem_nhds x hr
    have hxtr : x ∉ γ.val.trace := (mem_of_mem_nhds hnb).1
    have hd := (γ.val.differentiableOn_cauchyTransform ((hc φ).mono htr)).differentiableAt
      (γ.val.compact_trace.isClosed.isOpen_compl.mem_nhds hxtr)
    apply DifferentiableAt.differentiableWithinAt
    apply (hd.const_mul (2 * (Real.pi : ℂ) * Complex.I)⁻¹).congr_of_eventuallyEq
    filter_upwards [hnb] with z hz
    obtain ⟨hi, he⟩ := hformula γ htr hint z hz
    have he' := congrArg (fun v : PettisWeakCompletion E ↦
      (show Module.Dual ℂ (StrongDual ℂ E) from v) φ) he
    change φ (f z) = _ * (PettisMeasure.complex γ.val.measure).scalarIntegral
      (fun w ↦ φ ((w - z)⁻¹ • f w)) at he'
    simpa only [Function.comp_apply, map_smul, smul_eq_mul] using he'

/-- Paper: Remark C.5.2.5, p. 966. Under weak holomorphy the vanishing contour
integral has an `E`-valued Pettis representative. -/
theorem WeaklyHolomorphicOn.hasPettisIntegral_zero (hf : WeaklyHolomorphicOn f Ω)
    (γ : PositiveSimpleContour) (htrace : γ.val.trace ⊆ Ω) (hint : γ.interior ⊆ Ω) :
    HasPettisIntegral (.complex γ.val.measure) f 0 := by
  obtain ⟨hi, hzero⟩ :=
    ((weaklyHolomorphicOn_iff_contourIntegral_eq_zero hΩ hconn f).mp hf).2 γ htrace hint
  exact ⟨hi, (map_zero (toPettisWeakCompletion E)).trans hzero.symm⟩

/-- Paper: Remark C.5.2.5, p. 966. The unnormalized Cauchy integral represents
`2πi` times the value at the enclosed point, even without quasi-completeness. -/
theorem WeaklyHolomorphicOn.hasPettisIntegral_cauchy (hf : WeaklyHolomorphicOn f Ω)
    (γ : PositiveSimpleContour) (htrace : γ.val.trace ⊆ Ω) (hint : γ.interior ⊆ Ω)
    {z : ℂ} (hz : z ∈ γ.interior) :
    HasPettisIntegral (.complex γ.val.measure) (fun w ↦ (w - z)⁻¹ • f w)
      ((2 * (Real.pi : ℂ) * Complex.I) • f z) := by
  obtain ⟨hi, hformula⟩ :=
    ((weaklyHolomorphicOn_iff_weak_cauchyIntegral hΩ hconn f).mp hf).2 γ htrace hint z hz
  have hc : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  refine ⟨hi, ?_⟩
  rw [map_smul, hformula, smul_inv_smul₀ hc]

variable [QuasiCompleteSpace ℂ E]

-- Retain the domain and target space hypotheses in the existing signature.
set_option linter.unusedSectionVars false in
/-- Paper: Theorem C.5.2.6(1–2), p. 966. Weak holomorphy is equivalent to
continuous complex differentiability of every finite order of each scalar evaluation. -/
theorem weaklyHolomorphicOn_iff_scalar_contDiffOn :
    WeaklyHolomorphicOn f Ω ↔ ∀ k : ℕ, 1 ≤ k → WeaklyContDiffOrderOn k f Ω := by
  constructor
  · intro hf k _ φ
    exact (hf φ).contDiffOn hΩ
  · intro hf φ
    exact (hf 1 le_rfl φ).differentiableOn_one

omit hconn in
/-- Scalar holomorphy makes the vector difference quotients Cauchy in the target
topology. Quasi-completeness gives their limit in the original space. -/
private theorem differentiableOn_of_weaklyHolomorphicOn (hf : WeaklyHolomorphicOn f Ω) :
    DifferentiableOn ℂ f Ω := by
  let : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
  apply (vectorHolomorphicOn_iff_tendsto hΩ f).mpr
  intro z hz
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hΩ.mem_nhds hz)
  let K := Metric.closedBall z r
  let S := K ∩ {z}ᶜ
  let q := slope f z
  -- The slopes of q control the difference between two quotients near z.
  let D := (fun p : ℂ × ℂ ↦ slope q p.1 p.2) '' (S ×ˢ S)
  have hscalar (φ : StrongDual ℂ E) : AnalyticOnNhd ℂ (dslope (φ ∘ f) z) Ω :=
    ((hf φ).analyticOnNhd hΩ).dslope z
  have heval (φ : StrongDual ℂ E) {w : ℂ} (hw : w ∈ S) :
      φ (q w) = dslope (φ ∘ f) z w := by
    rw [dslope_of_ne _ (show w ≠ z from hw.2)]
    exact (φ.toLinearMap.slope_comp f z w).symm
  have hK : IsCompact K := isCompact_closedBall z r
  have hq : IsVonNBounded ℂ (q '' S) := by
    apply (isVonNBounded_iff_dual_image _).mpr
    intro φ
    refine (hK.image_of_continuousOn ((hscalar φ).continuousOn.mono hball)).isBounded.subset ?_
    rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    exact ⟨w, hw.1, (heval φ hw).symm⟩
  have hD : IsVonNBounded ℂ D := by
    apply (isVonNBounded_iff_dual_image _).mpr
    intro φ
    let g := dslope (φ ∘ f) z
    have hderiv : IsBounded (deriv g '' K) :=
      (hK.image_of_continuousOn ((hscalar φ).deriv.continuousOn.mono hball)).isBounded
    obtain ⟨C, hC⟩ := hderiv.exists_norm_le
    refine isBounded_iff_forall_norm_le.mpr ⟨max C 0, ?_⟩
    rintro _ ⟨_, ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩, rfl⟩
    change ‖φ (slope q u v)‖ ≤ max C 0
    rcases eq_or_ne v u with rfl | hne
    · simp
    have hmean := (convex_closedBall z r).norm_image_sub_le_of_norm_deriv_le
      (f := g) (C := max C 0) (fun w hw ↦ (hscalar φ w (hball hw)).differentiableAt)
      (fun w hw ↦ (hC _ ⟨w, hw, rfl⟩).trans (le_max_left _ _)) hu.1 hv.1
    rw [slope_def_module, map_smul, map_sub, heval φ hu, heval φ hv, norm_smul, norm_inv]
    exact (inv_mul_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hne))).mpr
      (by simpa [g, mul_comm] using hmean)
  let l := 𝓝[≠] z
  have hS : ∀ᶠ w in l, w ∈ S :=
    inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds z hr)) self_mem_nhdsWithin
  have hc : Cauchy (map q l) := by
    rw [IsUniformAddGroup.cauchy_map_iff_tendsto_swapped]
    refine ⟨inferInstance, ?_⟩
    have hfst : Tendsto (Prod.fst : ℂ × ℂ → ℂ) (l ×ˢ l) (𝓝 z) :=
      tendsto_fst.mono_right nhdsWithin_le_nhds
    have hsnd : Tendsto (Prod.snd : ℂ × ℂ → ℂ) (l ×ˢ l) (𝓝 z) :=
      tendsto_snd.mono_right nhdsWithin_le_nhds
    have hmem : ∀ᶠ p : ℂ × ℂ in l ×ˢ l, slope q p.1 p.2 ∈ D :=
      (hS.prod_mk hS).mono fun p hp ↦ ⟨p, hp, rfl⟩
    have hsub : Tendsto (fun p : ℂ × ℂ ↦ p.2 - p.1) (l ×ˢ l) (𝓝 0) := by
      simpa only [sub_self] using hsnd.sub hfst
    simpa only [Pi.smul_def', sub_smul_slope, vsub_eq_sub] using
      hD.smul_tendsto_zero hmem hsub
  obtain ⟨v, _, hv⟩ := (QuasiCompleteSpace.quasiComplete hq.closure isClosed_closure)
    (map q l) hc (le_principal_iff.mpr (mem_map.mpr
      (mem_of_superset hS fun w hw ↦ subset_closure (mem_image_of_mem q hw))))
  exact ⟨v, by simpa only [Tendsto, l, q, slope_fun_def, vsub_eq_sub] using hv⟩

/-- Paper: Theorem C.5.2.6(1,3), p. 966. Weak holomorphy is equivalent to the
existence of complex derivatives in the original target of every order. -/
theorem weaklyHolomorphicOn_iff_all_derivatives :
    WeaklyHolomorphicOn f Ω ↔ ∀ k : ℕ, DifferentiableOn ℂ (deriv^[k] f) Ω := by
  clear hconn
  constructor
  · intro hf k
    apply differentiableOn_of_weaklyHolomorphicOn hΩ
    induction k with
    | zero => exact hf
    | succ k ih =>
        rw [Function.iterate_succ_apply']
        intro φ
        refine ((ih φ).deriv hΩ).congr fun z hz ↦ ?_
        exact (VectorHolomorphicOn.hasDerivAt_comp
          (differentiableOn_of_weaklyHolomorphicOn hΩ _ ih) hΩ φ ⟨z, hz⟩).deriv.symm
  · intro hf φ z hz
    exact (VectorHolomorphicOn.hasDerivAt_comp (f := f) (hf 0) hΩ φ
      ⟨z, hz⟩).differentiableAt.differentiableWithinAt

omit hΩ hconn in
/-- The scalar contour integral of a derivative vanishes when its primitive is
defined and differentiable near the trace. -/
private theorem ComplexContour.integral_eq_zero_of_hasDerivAt (γ : ComplexContour) {g g' : ℂ → ℂ}
    (hg : ∀ w ∈ γ.trace, HasDerivAt g (g' w) w) (hg' : ContinuousOn g' γ.trace) :
    (∫ t in Icc (0 : ℝ) 1, g' (γ.toContinuousMap t) *
      deriv (fun s ↦ γ.toContinuousMap s) t) = 0 := by
  obtain ⟨n, t, ht, hstart, hend, hdiff⟩ := γ.piecewiseContDiff
  let p : ℝ → ℂ := γ.toContinuousMap
  let v (s : ℝ) := g' (p s) * deriv p s
  let a (k : ℕ) : ℝ := t ⟨min k n, by omega⟩
  have ha₀ : a 0 = 0 := by simpa [a] using hstart
  have han : a n = 1 := by simpa [a, Fin.last] using hend
  have hpiece (k : ℕ) (hk : k < n) :
      IntervalIntegrable v volume (a k) (a (k + 1)) ∧
        (∫ s in a k..a (k + 1), v s) = g (p (a (k + 1))) - g (p (a k)) := by
    let i : Fin n := ⟨k, hk⟩
    have h₀ : a k = t i.castSucc := by simp [a, i, min_eq_left hk.le]
    have h₁ : a (k + 1) = t i.succ := by simp [a, i, min_eq_left (by omega : k + 1 ≤ n)]
    have hle := (ht i.castSucc_lt_succ).le
    have hsub : Icc (t i.castSucc) (t i.succ) ⊆ Icc 0 1 := by
      rw [← hstart, ← hend]
      exact Icc_subset_Icc (ht.monotone (Fin.zero_le _)) (ht.monotone (Fin.le_last _))
    have hmaps : MapsTo p (Icc (t i.castSucc) (t i.succ)) γ.trace :=
      fun _ hs ↦ mem_image_of_mem p (hsub hs)
    rw [h₀, h₁]
    have hint : IntervalIntegrable v volume (t i.castSucc) (t i.succ) :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hle).mpr
        ((γ.integrableOn_mul_deriv hg').mono_set hsub)
    refine ⟨hint, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      (f := g ∘ p) hle ?_ ?_ hint⟩
    · have hc : ContinuousOn g γ.trace := fun w hw ↦ (hg w hw).continuousAt.continuousWithinAt
      exact hc.comp γ.toContinuousMap.continuous.continuousOn hmaps
    · intro s hs
      have hp := ((hdiff i).differentiableOn (by simp) s (Ioo_subset_Icc_self hs)).differentiableAt
        (Icc_mem_nhds hs.1 hs.2)
      simpa only [v, smul_eq_mul, mul_comm] using
        (hg (p s) (hmaps (Ioo_subset_Icc_self hs))).scomp s hp.hasDerivAt
  change (∫ s in Icc (0 : ℝ) 1, v s) = 0
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    ← ha₀, ← han, ← intervalIntegral.sum_integral_adjacent_intervals (fun k hk ↦ (hpiece k hk).1)]
  calc
    _ = ∑ k ∈ Finset.range n, (g (p (a (k + 1))) - g (p (a k))) :=
      Finset.sum_congr rfl fun k hk ↦ (hpiece k (Finset.mem_range.mp hk)).2
    _ = 0 := by
      rw [Finset.sum_range_sub (fun k ↦ g (p (a k))), ha₀, han]
      exact sub_eq_zero.mpr (congrArg g γ.closed)

omit hΩ hconn in
/-- The scalar Cauchy kernel times a holomorphic function is integrable on the trace.
Its integral is given by Cauchy–Goursat and integration by parts. -/
private theorem PositiveSimpleContour.scalarIntegral_cauchy_derivative (γ : PositiveSimpleContour)
    {U : Set ℂ} (hU : IsOpen U) (htrace : γ.val.trace ⊆ U) (hinterior : γ.interior ⊆ U)
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g U) {z : ℂ} (hz : z ∈ γ.interior) (k : ℕ) :
    Integrable (fun w ↦ ((w - z) ^ (k + 1))⁻¹ * g w)
      (PettisMeasure.complex γ.val.measure).variation ∧
    (PettisMeasure.complex γ.val.measure).scalarIntegral (fun w ↦ ((w - z) ^ (k + 1))⁻¹ * g w) =
      (2 * (Real.pi : ℂ) * Complex.I / (k.factorial : ℂ)) * iteratedDeriv k g z := by
  let K (n : ℕ) (w : ℂ) := ((w - z) ^ (n + 1))⁻¹
  let J (q : ℂ → ℂ) := ∫ t in Icc (0 : ℝ) 1,
    q (γ.val.toContinuousMap t) * deriv (fun s ↦ γ.val.toContinuousMap s) t
  let c : ℂ := 2 * (Real.pi : ℂ) * Complex.I
  have hz' : z ∉ γ.val.trace := hz.1
  have hne (w : ℂ) (hw : w ∈ γ.val.trace) : w - z ≠ 0 :=
    sub_ne_zero.mpr (ne_of_mem_of_not_mem hw hz')
  have hK (n : ℕ) : ContinuousOn (K n) γ.val.trace :=
    ((continuousOn_id.sub continuousOn_const).pow _).inv₀ fun w hw ↦ pow_ne_zero _ (hne w hw)
  have hJ_add {q r : ℂ → ℂ} (hq : ContinuousOn q γ.val.trace)
      (hr : ContinuousOn r γ.val.trace) : J (fun w ↦ q w + r w) = J q + J r := by
    simp only [J, add_mul]
    exact integral_add (γ.val.integrableOn_mul_deriv hq) (γ.val.integrableOn_mul_deriv hr)
  have hJ_sub {q r : ℂ → ℂ} (hq : ContinuousOn q γ.val.trace)
      (hr : ContinuousOn r γ.val.trace) : J (fun w ↦ q w - r w) = J q - J r := by
    simp only [J, sub_mul]
    exact integral_sub (γ.val.integrableOn_mul_deriv hq) (γ.val.integrableOn_mul_deriv hr)
  have hJ_mul (b : ℂ) (q : ℂ → ℂ) : J (fun w ↦ b * q w) = b * J q := by
    simp only [J, mul_assoc, integral_const_mul]
  have hindex : ∀ w ∉ U, γ.val.index w = 0 := by
    intro w hw
    have hwt : w ∉ γ.val.trace := fun h ↦ hw (htrace h)
    exact (γ.property.2 w hwt).resolve_right fun h ↦ hw (hinterior ⟨hwt, h⟩)
  have hJ_zero : J (K 0) = c := by
    have hc : c ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
    have hi := hz.2
    change c⁻¹ * (PettisMeasure.complex γ.val.measure).scalarIntegral (fun w ↦ (w - z)⁻¹) = 1 at hi
    have hK₀ : K 0 = fun w ↦ (w - z)⁻¹ := by ext w; simp [K]
    rw [← hK₀, (γ.val.scalarIntegral_eq_integral (hK 0)).2] at hi
    exact (inv_mul_eq_iff_eq_mul₀ hc).mp (show c⁻¹ * J (K 0) = 1 from hi) |>.trans (mul_one c)
  have hformula (n : ℕ) (q : ℂ → ℂ) (hq : DifferentiableOn ℂ q U) :
      J (fun w ↦ K n w * q w) = (c / (n.factorial : ℂ)) * iteratedDeriv n q z := by
    induction n generalizing q with
    | zero =>
      have hds := (Complex.differentiableOn_dslope (hU.mem_nhds (hinterior hz))).2 hq
      have heq : J (fun w ↦ K 0 w * q w) =
          J (fun w ↦ dslope q z w + q z * K 0 w) := by
        apply setIntegral_congr_fun measurableSet_Icc
        intro t ht
        have hwt : γ.val.toContinuousMap t ∈ γ.val.trace := mem_image_of_mem _ ht
        have hw := ne_of_mem_of_not_mem hwt hz'
        simp only [K, zero_add, pow_one, dslope_of_ne q hw, slope_def_field, div_eq_mul_inv]
        ring
      have hconst : ContinuousOn (fun w ↦ q z * K 0 w) γ.val.trace :=
        continuousOn_const.mul (hK 0)
      rw [heq, hJ_add (hds.continuousOn.mono htrace) hconst, hJ_mul, hJ_zero]
      rw [show J (dslope q z) = 0 from γ.integral_eq_zero_of_index_eq_zero hU htrace hindex hds]
      simp [mul_comm]
    | succ n ih =>
      have hq' := hq.deriv hU
      have hleft : ContinuousOn (fun w ↦ K n w * deriv q w) γ.val.trace :=
        (hK n).mul (hq'.continuousOn.mono htrace)
      have hright : ContinuousOn (fun w ↦ (n + 1 : ℂ) * (K (n + 1) w * q w)) γ.val.trace :=
        continuousOn_const.mul ((hK (n + 1)).mul (hq.continuousOn.mono htrace))
      have hpart : J (fun w ↦ K n w * deriv q w) =
          (n + 1 : ℂ) * J (fun w ↦ K (n + 1) w * q w) := by
        apply sub_eq_zero.mp
        rw [← hJ_mul (n + 1 : ℂ) (fun w ↦ K (n + 1) w * q w), ← hJ_sub hleft hright]
        apply γ.val.integral_eq_zero_of_hasDerivAt (g := fun w ↦ K n w * q w)
          _ (hleft.sub hright)
        intro w hw
        have hker : HasDerivAt (K n) (-(n + 1 : ℂ) * K (n + 1) w) w := by
          have h := (hasDerivAt_zpow (-((n + 1 : ℕ) : ℤ)) (w - z)
            (.inl (hne w hw))).comp_sub_const w z
          have hexp : -((n + 1 : ℕ) : ℤ) - 1 = -((n + 1 + 1 : ℕ) : ℤ) := by omega
          rw [hexp] at h
          simp only [zpow_neg, zpow_natCast, Int.cast_neg, Int.cast_natCast] at h
          simpa only [K, Nat.cast_add, Nat.cast_one] using h
        change HasDerivAt (fun u ↦ K n u * q u)
          (K n w * deriv q w - (n + 1 : ℂ) * (K (n + 1) w * q w)) w
        convert hker.mul (hq.hasDerivAt (hU.mem_nhds (htrace hw))) using 1
        ring
      rw [ih (deriv q) hq', ← iteratedDeriv_succ'] at hpart
      have hn : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      apply (mul_left_cancel₀ hn)
      rw [← hpart, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
      have hfact : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
      field_simp [hn, hfact]
  obtain ⟨hi, heq⟩ := γ.val.scalarIntegral_eq_integral (g := fun w ↦ K k w * g w)
    ((hK k).mul (hg.continuousOn.mono htrace))
  exact ⟨hi, heq.trans (hformula k g hg)⟩

-- Retain the domain and target space hypotheses in the existing signature.
set_option linter.unusedSectionVars false in
/-- Paper: (C.5.2.4), p. 966. The higher derivatives are given by Pettis
contour integrals with the Cauchy kernel and the factorial factor. -/
theorem hasPettisIntegral_cauchy_derivative (hf : ∀ k : ℕ, DifferentiableOn ℂ (deriv^[k] f) Ω)
    (γ : PositiveSimpleContour) (htrace : γ.val.trace ⊆ Ω) (hinterior : γ.interior ⊆ Ω)
    {z : ℂ} (hz : z ∈ γ.interior) (k : ℕ) :
    HasPettisIntegral (.complex γ.val.measure) (fun w ↦ ((w - z) ^ (k + 1))⁻¹ • f w)
      ((2 * (Real.pi : ℂ) * Complex.I / (k.factorial : ℂ)) • (deriv^[k] f) z) := by
  have hhol (φ : StrongDual ℂ E) : DifferentiableOn ℂ (φ ∘ f) Ω := fun w hw ↦
    (VectorHolomorphicOn.hasDerivAt_comp (hf 0) hΩ φ ⟨w, hw⟩).differentiableAt.differentiableWithinAt
  have hderiv (φ : StrongDual ℂ E) (n : ℕ) :
      EqOn (iteratedDeriv n (φ ∘ f)) (φ ∘ deriv^[n] f) Ω := by
    induction n with
    | zero => exact fun _ _ ↦ rfl
    | succ n ih =>
      intro w hw
      rw [iteratedDeriv_succ, (ih.eventuallyEq_of_mem (hΩ.mem_nhds hw)).deriv_eq]
      simpa only [Function.comp_apply, Function.iterate_succ_apply'] using
        (VectorHolomorphicOn.hasDerivAt_comp (hf n) hΩ φ ⟨w, hw⟩).deriv
  have hscalar (φ : StrongDual ℂ E) :=
    γ.scalarIntegral_cauchy_derivative hΩ htrace hinterior (hhol φ) hz k
  refine ⟨fun φ ↦ ?_, LinearMap.ext fun φ ↦ ?_⟩
  · simpa only [map_smul, smul_eq_mul, Function.comp_apply] using (hscalar φ).1
  · change φ ((2 * (Real.pi : ℂ) * Complex.I / (k.factorial : ℂ)) • (deriv^[k] f) z) =
      (PettisMeasure.complex γ.val.measure).scalarIntegral
        (fun w ↦ φ (((w - z) ^ (k + 1))⁻¹ • f w))
    simp only [map_smul, smul_eq_mul]
    have h := (hscalar φ).2
    rw [hderiv φ k (hinterior hz)] at h
    exact h.symm

omit [ContinuousSMul ℂ E] [T2Space E] hΩ [QuasiCompleteSpace ℂ E] hconn in
/-- Uniform convergence in a polynormable space is seminorm-smallness of the difference. -/
private theorem tendstoUniformlyOn_of_forall_continuous_seminorm
    {ι : Type*} {l : Filter ι} {F : ι → ℂ → E} {g : ℂ → E} {s : Set ℂ}
    (h : ∀ q : Seminorm ℂ E, Continuous q → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ i in l, ∀ x ∈ s, q (F i x - g x) < ε) :
    TendstoUniformlyOn F g l s := by
  have : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
  have hbasis := (PolynormableSpace.hasBasis_zero_ball ℂ E).uniformity_of_nhds_zero
  rw [hbasis.tendstoUniformlyOn_iff_of_uniformity]
  intro p hp
  filter_upwards [h p hp 1 zero_lt_one] with i hi x hx
  simpa [Seminorm.mem_ball_zero] using hi x hx

omit [IsTopologicalAddGroup E] [ContinuousSMul ℂ E] [T2Space E] [QuasiCompleteSpace ℂ E] hconn in
/-- Paper: Remark C.5.2.7(1), p. 966. Weak holomorphy gives continuity in the target topology. -/
theorem WeaklyHolomorphicOn.continuousOn_of_open (hf : WeaklyHolomorphicOn f Ω) :
    ContinuousOn f Ω := by
  intro z hz
  rw [continuousWithinAt_iff_continuousAt (hΩ.mem_nhds hz)]
  unfold ContinuousAt
  rw [(PolynormableSpace.withSeminorms ℂ E).tendsto_nhds f (f z)]
  intro q ε hε
  obtain ⟨R, hR, hsub⟩ := (Metric.nhds_basis_closedBall.mem_iff.mp (hΩ.mem_nhds hz))
  have hsphere : Metric.sphere z R ⊆ Ω := Metric.sphere_subset_closedBall.trans hsub
  have hbdd : IsVonNBounded ℂ (f '' Metric.sphere z R) := by
    refine isVonNBounded_of_dual_bounded fun φ ↦ ?_
    obtain ⟨C, hC⟩ :=
      ((isCompact_sphere z R).image_of_continuousOn
        ((hf φ).continuousOn.mono hsphere)).isBounded.exists_norm_le
    refine ⟨C, fun y hy ↦ ?_⟩
    obtain ⟨ξ, hξ, rfl⟩ := hy
    exact hC ((φ ∘ f) ξ) ⟨ξ, hξ, rfl⟩
  obtain ⟨M, hM⟩ :=
    ((PolynormableSpace.withSeminorms ℂ E).isVonNBounded_iff_seminorm_bddAbove.mp hbdd q)
  let C := max M 1
  have hC (w) (hw : w ∈ Metric.sphere z R) : q.1 (f w) ≤ C :=
    le_max_of_le_left (hM (mem_image_of_mem q.1 (mem_image_of_mem f hw)))
  have hCpos : 0 < C := lt_max_of_lt_right zero_lt_one
  let δ := min (R / 2) (ε * R / (2 * C))
  have hδ : 0 < δ := by
    refine lt_min (half_pos hR) (div_pos (mul_pos hε hR) (mul_pos two_pos hCpos))
  filter_upwards [Metric.ball_mem_nhds z hδ] with w hw
  rcases eq_or_ne w z with rfl | hwz
  · simpa using hε
  · have hwR : dist w z < R / 2 := lt_of_lt_of_le (Metric.mem_ball.mp hw) (min_le_left _ _)
    have hwball : w ∈ Metric.ball z R := Metric.mem_ball.mpr (hwR.trans (half_lt_self hR))
    obtain ⟨φ, hφ, heq⟩ := exists_dual_norm_eq_seminorm q.1 q.2 (f w - f z)
    have hd : DifferentiableOn ℂ (φ ∘ f) (Metric.closedBall z R) := (hf φ).mono hsub
    have hIw := hd.circleIntegral_sub_inv_smul hwball
    have hIz := hd.circleIntegral_sub_inv_smul (Metric.mem_ball_self hR)
    simp only [smul_eq_mul] at hIw hIz
    have hcont (c : ℂ) (hc : c ∈ Metric.ball z R) :
        ContinuousOn (fun ξ : ℂ ↦ (ξ - c)⁻¹ * (φ ∘ f) ξ) (Metric.sphere z R) := by
      refine ContinuousOn.mul ?_ (((hf φ).continuousOn).mono hsphere)
      refine (continuousOn_id.sub continuousOn_const).inv₀ fun ξ hξ hzero ↦ ?_
      have hξeq : ξ = c := sub_eq_zero.mp hzero
      rw [hξeq] at hξ
      exact Metric.sphere_disjoint_ball.notMem_of_mem_left hξ hc
    have hint (c : ℂ) (hc : c ∈ Metric.ball z R) :
        CircleIntegrable (fun ξ : ℂ ↦ (ξ - c)⁻¹ * (φ ∘ f) ξ) z R :=
      (hcont c hc).circleIntegrable hR.le
    have hdiffint := circleIntegral.integral_sub (hint w hwball) (hint z (Metric.mem_ball_self hR))
    have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hval : φ (f w) - φ (f z) =
        (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          ∮ ξ in C(z, R), ((ξ - w)⁻¹ - (ξ - z)⁻¹) * (φ ∘ f) ξ := by
      have hker :
          (∮ ξ in C(z, R), ((ξ - w)⁻¹ - (ξ - z)⁻¹) * (φ ∘ f) ξ) =
            (∮ ξ in C(z, R), (ξ - w)⁻¹ * (φ ∘ f) ξ) -
              ∮ ξ in C(z, R), (ξ - z)⁻¹ * (φ ∘ f) ξ := by
        have hfun :
            (fun ξ ↦ ((ξ - w)⁻¹ - (ξ - z)⁻¹) * (φ ∘ f) ξ) =
              fun ξ ↦ (ξ - w)⁻¹ * (φ ∘ f) ξ - (ξ - z)⁻¹ * (φ ∘ f) ξ := by
          funext ξ
          exact sub_mul _ _ _
        rw [circleIntegral.integral_congr hR.le (fun ξ _ ↦ congrFun hfun ξ)]
        exact hdiffint
      rw [hker, hIw, hIz, mul_sub]
      field_simp [h2pi]
      rfl
    set d := dist w z
    have hdpos : 0 < R - d := by linarith [hwR]
    have hbound : ∀ ξ ∈ Metric.sphere z R,
        ‖((ξ - w)⁻¹ - (ξ - z)⁻¹) * φ (f ξ)‖ ≤ d * C / ((R - d) * R) := by
      intro ξ hξ
      have hξz : ‖ξ - z‖ = R := by simpa [Metric.mem_sphere, dist_eq_norm] using hξ
      have hξw : R - d ≤ ‖ξ - w‖ := by
        have : ‖ξ - z‖ - ‖w - z‖ ≤ ‖(ξ - z) - (w - z)‖ := norm_sub_norm_le _ _
        simpa [sub_sub_sub_cancel_left, dist_eq_norm, d, hξz] using this
      have hpos : 0 < ‖ξ - w‖ := hdpos.trans_le hξw
      have hne : ξ - w ≠ 0 := norm_ne_zero_iff.mp hpos.ne'
      have hnez : ξ - z ≠ 0 := norm_ne_zero_iff.mp (hξz.trans_ne hR.ne')
      have halg : (ξ - w)⁻¹ - (ξ - z)⁻¹ = (w - z) / ((ξ - w) * (ξ - z)) := by
        field_simp [hne, hnez]
        ring
      have hwd : ‖w - z‖ = d := by simp [d, dist_eq_norm]
      rw [norm_mul, halg, norm_div, norm_mul, hξz, hwd]
      have hle : ‖φ (f ξ)‖ ≤ C := (hφ _).trans (hC _ hξ)
      calc
        d / (‖ξ - w‖ * R) * ‖φ (f ξ)‖ ≤ d / (‖ξ - w‖ * R) * C := by gcongr
        _ ≤ d / ((R - d) * R) * C := by gcongr
        _ = d * C / ((R - d) * R) := by ring
    have hintle := circleIntegral.norm_integral_le_of_norm_le_const hR.le hbound
    rw [← heq, map_sub, hval, norm_mul]
    have hinv : ‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹‖ = (2 * Real.pi)⁻¹ := by simp
    rw [hinv]
    calc
      (2 * Real.pi)⁻¹ * ‖∮ ξ in C(z, R), ((ξ - w)⁻¹ - (ξ - z)⁻¹) * (φ ∘ f) ξ‖
          ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * R * (d * C / ((R - d) * R))) := by
            gcongr
            exact hintle
      _ = d * C / (R - d) := by
        field_simp [Real.pi_ne_zero, hR.ne', hdpos.ne']
      _ < ε := by
        rw [div_lt_iff₀ hdpos]
        have hdist : d * (2 * C) < ε * R :=
          (lt_div_iff₀ (mul_pos two_pos hCpos)).mp
            (lt_of_lt_of_le (Metric.mem_ball.mp hw) (min_le_right _ _))
        nlinarith [hdist, hwR, hε]

omit hconn in
/-- Lift a first scalar derivative by restricting to a smooth real curve inside the domain. -/
private theorem WeaklyHolomorphicOn.exists_eval_deriv (hf : WeaklyHolomorphicOn f Ω)
    {z : ℂ} (hz : z ∈ Ω) : ∃ b : E, ∀ φ : StrongDual ℂ E, φ b = deriv (φ ∘ f) z := by
  obtain ⟨R, hR, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hΩ.mem_nhds hz)
  let c (t : ℝ) : ℂ := z + ((R * Real.sin t : ℝ) : ℂ)
  have hc (t) : c t ∈ Ω := by
    apply hsub
    simp only [c, Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
      Real.norm_eq_abs, abs_mul, abs_of_pos hR]
    exact mul_le_of_le_one_right hR.le (Real.abs_sin_le_one t)
  have hdiff : ContDiff ℝ 2 c := by
    apply contDiff_const.add
    exact Complex.ofRealCLM.contDiff.comp (contDiff_const.mul Real.contDiff_sin)
  obtain ⟨v, hv⟩ := exists_hasDerivAt_eval_zero_of_contDiff (F := f ∘ c)
    (fun φ ↦ (((hf φ).contDiffOn hΩ).restrict_scalars ℝ).comp_contDiff hdiff hc) inferInstance
  refine ⟨(R : ℂ)⁻¹ • v, fun φ ↦ ?_⟩
  have hc' : HasDerivAt c (R : ℂ) 0 := by
    simpa [c] using (((Real.hasDerivAt_sin 0).const_mul R).ofReal_comp.const_add z)
  have hd : HasDerivAt (φ ∘ f) (deriv (φ ∘ f) z) (c 0) := by
    simpa [c] using ((hf φ).differentiableAt (hΩ.mem_nhds hz)).hasDerivAt
  have he := (hv φ).unique (hd.scomp 0 hc')
  rw [map_smul, he, inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr hR.ne')]

omit hconn in
/-- Iteration gives vector representatives for all scalar derivatives on the open set. -/
private theorem WeaklyHolomorphicOn.exists_eval_iteratedDeriv (hf : WeaklyHolomorphicOn f Ω)
    (k : ℕ) : ∃ g : ℂ → E, WeaklyHolomorphicOn g Ω ∧
      ∀ φ : StrongDual ℂ E, EqOn (φ ∘ g) (iteratedDeriv k (φ ∘ f)) Ω := by
  classical
  induction k with
  | zero => exact ⟨f, hf, fun φ ↦ by simp [Set.EqOn]⟩
  | succ k ih =>
    obtain ⟨g, hg, he⟩ := ih
    let b (z : ℂ) : E := if hz : z ∈ Ω then (hg.exists_eval_deriv hΩ g hz).choose else 0
    have hb (φ : StrongDual ℂ E) : EqOn (φ ∘ b) (deriv (φ ∘ g)) Ω := by
      intro z hz
      simpa only [comp_apply, b, dite_eq_left hz] using (hg.exists_eval_deriv hΩ g hz).choose_spec φ
    exact ⟨b, fun φ ↦ ((hg φ).deriv hΩ).congr (hb φ), fun φ ↦ by
      rw [iteratedDeriv_succ]
      exact (hb φ).trans ((he φ).deriv hΩ)⟩

omit [IsTopologicalAddGroup E] [ContinuousSMul ℂ E] [T2Space E] [QuasiCompleteSpace ℂ E] hconn in
/-- The Taylor errors on a closed subdisc remain bounded even after multiplication
by the truncation index: this can be tested on each functional separately. -/
private theorem WeaklyHolomorphicOn.bounded_taylorErrors (hf : WeaklyHolomorphicOn f Ω)
    {z : ℂ} {a : ℕ → E}
    (ha : ∀ (φ : StrongDual ℂ E) k, φ (a k) = iteratedDeriv k (φ ∘ f) z / k.factorial)
    {r : ℝ} (hr : 0 < r) (hs : Metric.closedBall z r ⊆ Ω) :
    IsVonNBounded ℂ (range fun x : ℕ × Metric.closedBall z r ↦ (x.1 : ℂ) •
      ((∑ k ∈ Finset.range x.1, ((x.2 : ℂ) - z) ^ k • a k) - f x.2)) := by
  obtain ⟨δ, hδ, hlarge⟩ := (isCompact_closedBall z r).exists_cthickening_subset_open hΩ hs
  rw [cthickening_closedBall hδ.le hr.le] at hlarge
  let R : NNReal := ⟨δ + r, by positivity⟩
  let ρ : NNReal := ⟨δ / 2 + r, by positivity⟩
  have hρ : ρ < R := by change δ / 2 + r < δ + r; linarith
  apply isVonNBounded_of_dual_bounded
  intro φ
  have hd : DifferentiableOn ℂ (φ ∘ f) (Metric.closedBall z R) := (hf φ).mono hlarge
  have hps := hd.hasFPowerSeriesOnBall (show 0 < R by change 0 < δ + r; positivity)
  rw [hps.hasFPowerSeriesAt.eq_formalMultilinearSeries hps.analyticAt.hasFPowerSeriesAt] at hps
  obtain ⟨t, ht, C, hC, hest⟩ := hps.uniform_geometric_approx (ENNReal.coe_lt_coe.mpr hρ)
  obtain ⟨M, hM⟩ := (tendsto_self_mul_const_pow_of_lt_one ht.1.le ht.2).bddAbove_range
  refine ⟨C * M, ?_⟩
  rintro _ ⟨⟨n, w⟩, rfl⟩
  have hw : (w : ℂ) - z ∈ Metric.ball 0 ρ := by
    rw [Metric.mem_ball, dist_zero_right]
    have hle := Metric.mem_closedBall.mp w.property
    rw [dist_eq_norm] at hle
    change _ < δ / 2 + r
    linarith
  have he := hest _ hw n
  simp only [add_sub_cancel, FormalMultilinearSeries.partialSum,
    FormalMultilinearSeries.ofScalars_apply_eq, comp_apply, smul_eq_mul] at he
  simp only [map_smul, map_sub, map_sum, ha, smul_eq_mul, norm_mul, Complex.norm_natCast]
  rw [norm_sub_rev]
  calc
    _ ≤ (n : ℝ) * (C * t ^ n) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
      simpa only [mul_comm] using he
    _ = C * ((n : ℝ) * t ^ n) := by ring
    _ ≤ C * M := mul_le_mul_of_nonneg_left (hM (mem_range_self n)) hC.le

/-- Paper: Theorem C.5.2.6(1,4), p. 966. Weak holomorphy is equivalent to a
power series at every center that converges uniformly to the function on each closed
disc about that center contained in the domain. -/
theorem weaklyHolomorphicOn_iff_taylor :
    WeaklyHolomorphicOn f Ω ↔ ∀ z ∈ Ω, ∃ a : ℕ → E,
      ∀ r : ℝ, 0 < r → Metric.closedBall z r ⊆ Ω →
        TendstoUniformlyOn (fun n w ↦ ∑ k ∈ Finset.range n, (w - z) ^ k • a k)
          f atTop (Metric.closedBall z r) := by
  classical
  clear hconn
  constructor
  · intro hf z hz
    choose g _ he using hf.exists_eval_iteratedDeriv hΩ f
    let a (k : ℕ) : E := (k.factorial : ℂ)⁻¹ • g k z
    have ha (φ : StrongDual ℂ E) (k : ℕ) : φ (a k) = iteratedDeriv k (φ ∘ f) z / k.factorial := by
      simp only [a, map_smul, smul_eq_mul, div_eq_inv_mul]
      rw [show φ (g k z) = _ from he k φ hz]
    refine ⟨a, fun r hr hs ↦ ?_⟩
    have hb := hf.bounded_taylorErrors hΩ f ha hr hs
    apply tendstoUniformlyOn_of_forall_continuous_seminorm
    intro q hq ε hε
    obtain ⟨M, hM⟩ := (PolynormableSpace.withSeminorms ℂ E).isVonNBounded_iff_seminorm_bddAbove.mp
      hb ⟨q, hq⟩
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop (M / ε),
      eventually_gt_atTop 0] with n hn hn₀ w hw
    have h := hM (mem_image_of_mem _ (mem_range_self (n, ⟨w, hw⟩)))
    change q ((n : ℂ) • _) ≤ M at h
    rw [map_smul_eq_mul, Complex.norm_natCast] at h
    exact lt_of_mul_lt_mul_left (h.trans_lt ((div_lt_iff₀ hε).mp hn)) (by positivity)
  · intro h φ z hz
    obtain ⟨a, ha⟩ := h z hz
    obtain ⟨r, hr, hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hΩ.mem_nhds hz)
    have : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
    have hlim : TendstoUniformlyOn
        (fun n w ↦ ∑ k ∈ Finset.range n, (w - z) ^ k * φ (a k)) (φ ∘ f) atTop
        (Metric.closedBall z r) := by
      simpa only [comp_def, map_sum, map_smul, smul_eq_mul] using
        φ.uniformContinuous.comp_tendstoUniformlyOn (ha r hr hs)
    have hd := (hlim.mono Metric.ball_subset_closedBall).tendstoLocallyUniformlyOn.differentiableOn
      (Eventually.of_forall fun n ↦ (Differentiable.fun_sum fun i _ ↦
        ((differentiable_id.sub_const z).pow i).mul_const (φ (a i))).differentiableOn) Metric.isOpen_ball
    exact (hd.differentiableAt (Metric.ball_mem_nhds z hr)).differentiableWithinAt

/-- Paper: Theorem C.5.2.6(4), p. 966. Every coefficient sequence giving the
Taylor expansion at a center equals the iterated derivatives there divided by the factorials. -/
theorem vectorTaylorCoeff_eq_deriv (hf : WeaklyHolomorphicOn f Ω) {z : ℂ} (hz : z ∈ Ω)
    (a : ℕ → E) (ha : ∀ r : ℝ, 0 < r → Metric.closedBall z r ⊆ Ω →
      TendstoUniformlyOn (fun n w ↦ ∑ j ∈ Finset.range n, (w - z) ^ j • a j)
        f atTop (Metric.closedBall z r)) (k : ℕ) :
    a k = (k.factorial : ℂ)⁻¹ • (deriv^[k] f) z := by
  have hdiff : ∀ m : ℕ, DifferentiableOn ℂ (deriv^[m] f) Ω :=
    (weaklyHolomorphicOn_iff_all_derivatives hΩ hconn f).mp hf
  let _ : SeparatingDual ℂ E := polynormableSpace_separatingDual ℂ E
  refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr fun φ ↦ ?_
  have hderiv (n : ℕ) : EqOn (iteratedDeriv n (φ ∘ f)) (φ ∘ deriv^[n] f) Ω := by
    induction n with
    | zero => exact fun _ _ ↦ rfl
    | succ n ih =>
      intro w hw
      rw [iteratedDeriv_succ, (ih.eventuallyEq_of_mem (hΩ.mem_nhds hw)).deriv_eq]
      simpa only [Function.comp_apply, Function.iterate_succ_apply'] using
        (VectorHolomorphicOn.hasDerivAt_comp (hdiff n) hΩ φ ⟨w, hw⟩).deriv
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hΩ.mem_nhds hz)
  have : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
  let : UniformSpace ℂ := PseudoMetricSpace.toUniformSpace
  have hscalar : TendstoUniformlyOn
      (fun n w ↦ ∑ j ∈ Finset.range n, (w - z) ^ j * φ (a j)) (φ ∘ f) atTop
      (Metric.sphere z r) := by
    have h1 := φ.uniformContinuous.comp_tendstoUniformlyOn
      ((ha r hr hball).mono Metric.sphere_subset_closedBall)
    simpa only [Function.comp_def, map_sum, map_smul, smul_eq_mul] using h1
  have hne (w : ℂ) (hw : w ∈ Metric.sphere z r) : w - z ≠ 0 :=
    sub_ne_zero.mpr (Metric.ne_of_mem_sphere hw hr.ne')
  let term (j : ℕ) (w : ℂ) := (w - z) ^ ((j : ℤ) - (k : ℤ) - 1) • φ (a j)
  have hterm (j : ℕ) : ContinuousOn (term j) (Metric.sphere z r) :=
    ((continuousOn_id.sub continuousOn_const).zpow₀ _ fun w hw ↦ Or.inl (hne w hw)).smul
      continuousOn_const
  have hweighted : TendstoUniformlyOn (fun n w ↦ ∑ j ∈ Finset.range n, term j w)
      (fun w ↦ (1 / (w - z) ^ (k + 1)) • (φ ∘ f) w) atTop (Metric.sphere z r) := by
    rw [Metric.tendstoUniformlyOn_iff] at hscalar ⊢
    intro ε hε
    have hbound : 0 < r ^ (-(k : ℤ) - 1) := zpow_pos hr _
    filter_upwards [hscalar (ε / r ^ (-(k : ℤ) - 1)) (div_pos hε hbound)] with n hn w hw
    have hsum : ∑ j ∈ Finset.range n, term j w =
        (w - z) ^ (-(k : ℤ) - 1) * ∑ j ∈ Finset.range n, (w - z) ^ j * φ (a j) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      have hexp : (j : ℤ) - (k : ℤ) - 1 = (-(k : ℤ) - 1) + (j : ℤ) := by omega
      simp [term, hexp, zpow_add₀ (hne w hw), smul_eq_mul, mul_assoc]
    have hker : (1 / (w - z) ^ (k + 1)) • (φ ∘ f) w = (w - z) ^ (-(k : ℤ) - 1) * (φ ∘ f) w := by
      rw [smul_eq_mul, one_div, ← zpow_natCast, ← zpow_neg]
      congr 2
      omega
    have hnorm : ‖w - z‖ = r := by simpa only [dist_eq_norm] using Metric.mem_sphere.mp hw
    rw [hsum, hker, dist_eq_norm, ← mul_sub, norm_mul, norm_zpow, hnorm, ← dist_eq_norm,
      ← lt_div_iff₀' hbound]
    exact hn w hw
  have hlim := hweighted.tendsto_circleIntegral_of_continuousOn hr.le
    (Eventually.of_forall fun n ↦ continuousOn_finsetSum _ fun j _ ↦ hterm j)
  have hintegral (j : ℕ) : circleIntegral (term j) z r =
      if j = k then (2 * (Real.pi : ℂ) * Complex.I) * φ (a k) else 0 := by
    dsimp only [term]
    rw [circleIntegral.integral_smul_const]
    split_ifs with hj
    · subst hj
      rw [show (j : ℤ) - (j : ℤ) - 1 = (-1 : ℤ) by omega]
      simp only [zpow_neg_one, circleIntegral.integral_sub_center_inv z hr.ne', smul_eq_mul]
    · have hpow : (j : ℤ) - (k : ℤ) - 1 ≠ -1 := by omega
      rw [circleIntegral.integral_sub_zpow_of_ne hpow, zero_smul]
  have heventual : ∀ᶠ n : ℕ in atTop, circleIntegral (fun w ↦ ∑ j ∈ Finset.range n, term j w) z r =
      (2 * (Real.pi : ℂ) * Complex.I) * φ (a k) := by
    filter_upwards [eventually_gt_atTop k] with n hn
    rw [circleIntegral.integral_fun_sum fun j _ ↦ ContinuousOn.circleIntegrable hr.le (hterm j)]
    simp only [hintegral]
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hj'
      simp [hj']
    · exact fun h ↦ (h (Finset.mem_range.mpr hn)).elim
  have hcirc : circleIntegral (fun w ↦ (1 / (w - z) ^ (k + 1)) • (φ ∘ f) w) z r =
      (2 * (Real.pi : ℂ) * Complex.I) * φ (a k) :=
    tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (heventual.mono fun _ hn ↦ hn.symm))
  have hcauchy := DifferentiableOn.circleIntegral_one_div_sub_center_pow_smul hr k ((hf φ).mono hball)
  rw [hcirc, hderiv k hz, smul_eq_mul, div_eq_mul_inv] at hcauchy
  have hc : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  apply mul_left_cancel₀ hc
  rw [map_smul, smul_eq_mul]
  calc (2 * (Real.pi : ℂ) * Complex.I) * φ (a k)
      = (2 * (Real.pi : ℂ) * Complex.I * (k.factorial : ℂ)⁻¹) * φ ((deriv^[k] f) z) := hcauchy
    _ = (2 * (Real.pi : ℂ) * Complex.I) * ((k.factorial : ℂ)⁻¹ * φ ((deriv^[k] f) z)) := by ring

omit hΩ hconn in
/-- The Taylor series of a Banach-valued holomorphic function converges uniformly
on every smaller open disc. -/
private theorem taylor_uniformlyOn_normed {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] [CompleteSpace F] {g : ℂ → F} {z : ℂ} {R r : NNReal} (hr : r < R)
    (hg : DifferentiableOn ℂ g (Metric.closedBall z R)) :
    TendstoUniformlyOn
      (fun n w ↦ ∑ k ∈ Finset.range n,
        ((w - z) ^ k / (k.factorial : ℂ)) • iteratedDeriv k g z)
      g atTop (Metric.ball z r) := by
  have hR : 0 < R := lt_of_le_of_lt zero_le hr
  have hs := hg.hasFPowerSeriesOnBall hR
  have hu := hs.tendstoUniformlyOn' (show (r : ENNReal) < R from by exact_mod_cast hr)
  convert hu using 1
  funext n w
  simp only [FormalMultilinearSeries.partialSum]
  apply Finset.sum_congr rfl
  intro k hk
  have he := hs.factorial_smul (w - z) k
  rw [iteratedDeriv_eq_iteratedFDeriv]
  have hm := ((iteratedFDeriv ℂ k g z).map_smul_univ (fun _ ↦ w - z) (fun _ ↦ 1))
  simp only [smul_eq_mul, mul_one, Finset.prod_const, Finset.card_fin] at hm
  rw [hm] at he
  have hn : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  apply (smul_right_injective F hn)
  rw [← Nat.cast_smul_eq_nsmul ℂ] at he
  simpa [div_eq_mul_inv, smul_smul, mul_comm, mul_left_comm, mul_assoc, hn] using he.symm

/-- Paper: (C.5.2.5), p. 966. The Taylor coefficients are the vector derivatives
at the center divided by the corresponding factorials. -/
theorem tendstoUniformlyOn_taylor_derivatives (hf : ∀ k : ℕ,
    DifferentiableOn ℂ (deriv^[k] f) Ω) {z : ℂ} {r : ℝ} (hr : 0 < r)
    (hdisc : Metric.closedBall z r ⊆ Ω) :
    TendstoUniformlyOn
      (fun n w ↦ ∑ k ∈ Finset.range n,
        ((w - z) ^ k / (k.factorial : ℂ)) • (deriv^[k] f) z)
      f atTop (Metric.closedBall z r) := by
  obtain ⟨δ, hδ, hδsub⟩ := (isCompact_closedBall z r).exists_thickening_subset_open hΩ hdisc
  rw [thickening_closedBall hδ hr.le z] at hδsub
  let R : NNReal := ⟨r + δ / 2, by positivity⟩
  let R' : NNReal := ⟨r + δ / 4, by positivity⟩
  have hRR : R' < R := by change r + δ / 4 < r + δ / 2; linarith
  have hball : Metric.closedBall z (R : ℝ) ⊆ Ω :=
    (Metric.closedBall_subset_ball (by change r + δ / 2 < δ + r; linarith)).trans hδsub
  have hball' : Metric.closedBall z r ⊆ Metric.ball z (R' : ℝ) :=
    Metric.closedBall_subset_ball (by change r < r + δ / 4; linarith)
  rw [IsTopologicalAddGroup.tendstoUniformlyOn_iff _ _ _ _ rfl]
  intro u hu
  obtain ⟨p, hp, hpu⟩ := (PolynormableSpace.hasBasis_zero_ball ℂ E).mem_iff.mp hu
  -- Pass to the Banach completion of the seminormed quotient associated to p.
  let e : ULift.{0} E ≃ₗ[ℂ] E := ULift.moduleEquiv
  let q : Seminorm ℂ (ULift.{0} E) := p.comp e.toLinearMap
  let group : SeminormedAddCommGroup (ULift.{0} E) := q.toSeminormedAddCommGroup
  let : UniformSpace (ULift.{0} E) := group.toUniformSpace
  let : TopologicalSpace (ULift.{0} E) := group.toUniformSpace.toTopologicalSpace
  let : NormedSpace ℂ (ULift.{0} E) := ⟨fun c v ↦ (map_smul_eq_mul q c v).le⟩
  let j₀ := UniformSpace.Completion.toComplL (S := ℂ) (α := ULift.{0} E)
  have he : Continuous e.symm := by
    rw [continuous_iff_continuousAt]
    intro v
    apply Metric.tendsto_nhds.mpr
    intro a ha
    have hp' : Continuous (fun y : E ↦ p (y - v)) :=
      hp.comp (continuous_id.sub continuous_const)
    simp only [dist_eq_norm, ← map_sub]
    change ∀ᶠ y : E in 𝓝 v, p (y - v) < a
    exact (hp'.continuousAt (x := v)).eventually_lt continuousAt_const (by simpa using ha)
  let j : E →L[ℂ] UniformSpace.Completion (ULift.{0} E) :=
    ⟨j₀.toLinearMap.comp e.symm.toLinearMap, j₀.continuous.comp he⟩
  have hcomp (k : ℕ) (w : Ω) :
      HasDerivAt (j ∘ deriv^[k] f) (j (deriv (deriv^[k] f) w)) (w : ℂ) := by
    have h := (hf k).hasFDerivAt (hΩ.mem_nhds w.property)
    have hj : HasFDerivAt (j ∘ deriv^[k] f) (j.comp (fderiv ℂ (deriv^[k] f) w)) (w : ℂ) := by
      apply HasFDerivAt.of_isLittleOTVS
      simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, map_sub]
        using j.isBigOTVS_comp.trans_isLittleOTVS h.isLittleOTVS
    exact hj.hasDerivAt
  have hiter (k : ℕ) (w : Ω) : iteratedDeriv k (j ∘ f) w = j ((deriv^[k] f) w) := by
    induction k generalizing w with
    | zero => simp
    | succ k ih =>
      rw [iteratedDeriv_succ, Function.iterate_succ_apply']
      have heq : iteratedDeriv k (j ∘ f) =ᶠ[𝓝 (w : ℂ)] (j ∘ deriv^[k] f) := by
        filter_upwards [hΩ.mem_nhds w.property] with x hx
        exact ih ⟨x, hx⟩
      rw [heq.deriv_eq]
      exact (hcomp k w).deriv
  have hdiff : DifferentiableOn ℂ (j ∘ f) (Metric.closedBall z R) := by
    intro w hw
    exact (hcomp 0 ⟨w, hball hw⟩).differentiableAt.differentiableWithinAt
  have huni := (taylor_uniformlyOn_normed hRR hdiff).mono hball'
  have hmetric := Metric.tendstoUniformlyOn_iff.mp huni 1 zero_lt_one
  filter_upwards [hmetric] with n hn w hw
  apply hpu
  rw [Seminorm.mem_ball_zero]
  have hw' := hn w hw
  rw [dist_comm, dist_eq_norm] at hw'
  have hz : z ∈ Ω := hdisc (Metric.mem_closedBall_self hr.le)
  simp only [hiter _ ⟨z, hz⟩, ← map_smul, ← map_sum, Function.comp_apply, ← map_sub] at hw'
  change ‖(↑(e.symm ((∑ k ∈ Finset.range n, ((w - z) ^ k / (k.factorial : ℂ)) •
    (deriv^[k] f) z) - f w)) : UniformSpace.Completion (ULift.{0} E))‖ < 1 at hw'
  rwa [UniformSpace.Completion.norm_coe] at hw'

/-- Paper: Theorem C.5.2.6, p. 966. In the quasi-complete case weak holomorphy
implies holomorphy in the target topology. -/
theorem WeaklyHolomorphicOn.vectorHolomorphicOn (hf : WeaklyHolomorphicOn f Ω) :
    VectorHolomorphicOn f Ω := by
  exact (weaklyHolomorphicOn_iff_all_derivatives hΩ hconn f).mp hf 0

omit [QuasiCompleteSpace ℂ E] in
/-- Paper: (C.5.2.6), p. 967. The weak derivative evaluates each continuous
linear functional to the corresponding scalar complex derivative. -/
theorem WeaklyHolomorphicOn.existsUnique_weakDerivative (hf : WeaklyHolomorphicOn f Ω)
    {z : ℂ} (hz : z ∈ Ω) (k : ℕ) :
    ∃! v : PettisWeakCompletion E, ∀ φ : StrongDual ℂ E,
      (show Module.Dual ℂ (StrongDual ℂ E) from v) φ = iteratedDeriv k (φ ∘ f) z := by
  clear hconn
  -- (C.5.2.6) defines the weak derivative in (E')* by scalar differentiation.
  let v : Module.Dual ℂ (StrongDual ℂ E) :=
    { toFun := fun φ ↦ iteratedDeriv k (φ ∘ f) z
      map_add' := fun φ ψ ↦ by
        have hφ : ContDiffAt ℂ k (φ ∘ f) z :=
          ((hf φ).contDiffOn hΩ).contDiffAt (hΩ.mem_nhds hz)
        have hψ : ContDiffAt ℂ k (ψ ∘ f) z :=
          ((hf ψ).contDiffOn hΩ).contDiffAt (hΩ.mem_nhds hz)
        have hsum : (φ + ψ) ∘ f = (φ ∘ f) + (ψ ∘ f) := by
          ext w
          simp
        rw [hsum]
        exact iteratedDeriv_add hφ hψ
      map_smul' := fun c φ ↦ by
        have hsmul : (c • φ) ∘ f = c • (φ ∘ f) := by
          ext w
          simp
        rw [hsmul]
        exact iteratedDeriv_const_smul_field c (φ ∘ f) }
  refine ⟨v, fun _ ↦ rfl, fun w hw ↦ ?_⟩
  apply LinearMap.ext
  intro φ
  exact hw φ

end Criteria

section Meromorphy

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℂ E]
variable {Ω D : Set ℂ} {f : ℂ → E} {z : ℂ}

/-- Paper: Definition C.5.3.1, p. 968. A representative is holomorphic off a relatively
closed discrete exceptional set. At each omission a nonnegative power of the local coordinate
times the function extends holomorphically. -/
def IsVectorMeromorphicOn (f : ℂ → E) (Ω D : Set ℂ) : Prop :=
  D ⊆ Ω ∧ IsDiscrete D ∧ IsOpen (Ω \ D) ∧ VectorHolomorphicOn f (Ω \ D) ∧
    ∀ z ∈ D, ∃ (n : ℕ) (r : ℝ) (g : ℂ → E),
      0 < r ∧ Metric.ball z r \ {z} ⊆ Ω \ D ∧ VectorHolomorphicOn g (Metric.ball z r) ∧
      EqOn g (fun w ↦ (w - z) ^ n • f w) (Metric.ball z r \ {z})

/-- Paper: (C.5.3.2), p. 968. The coefficients vanish below a signed integer bound.
The Laurent partial sums converge to the function uniformly on compact subsets of a punctured disc. -/
def HasVectorLaurentSeriesAt (f : ℂ → E) (z : ℂ) (a : ℤ → E) : Prop :=
  ∃ (N : ℤ) (r : ℝ), 0 < r ∧ (∀ k < N, a k = 0) ∧
    ∀ K : Set ℂ, K ⊆ Metric.ball z r \ {z} → IsCompact K →
      TendstoUniformlyOn
        (fun n w ↦ ∑ j ∈ Finset.range n, (w - z) ^ (N + (j : ℤ)) • a (N + (j : ℤ)))
        f atTop K

/-- Paper: Definition C.5.3.1(1), p. 968. Finite order is the least Laurent exponent
whose coefficient is nonzero. -/
def HasVectorMeromorphicOrderAt (f : ℂ → E) (z : ℂ) (k : ℤ) : Prop :=
  ∃ a : ℤ → E, HasVectorLaurentSeriesAt f z a ∧ a k ≠ 0 ∧ ∀ j < k, a j = 0

/-- Paper: Definition C.5.3.1(2), p. 968. A point is a pole if its Laurent order
is strictly negative. -/
def IsVectorPoleAt (f : ℂ → E) (z : ℂ) : Prop :=
  ∃ k : ℤ, k < 0 ∧ HasVectorMeromorphicOrderAt f z k

/-- Paper: Definition C.5.3.1, p. 968. The reciprocal is meromorphic with a simple
pole at zero and Laurent coefficient one at exponent minus one.
Deviation: This is a sanity check for meromorphy, the Laurent expansion, and order. -/
theorem vectorMeromorphic_inv :
    IsVectorMeromorphicOn (fun w : ℂ ↦ w⁻¹) univ {0} ∧
      HasVectorLaurentSeriesAt (fun w : ℂ ↦ w⁻¹) 0 (fun k ↦ if k = -1 then 1 else 0) ∧
      HasVectorMeromorphicOrderAt (fun w : ℂ ↦ w⁻¹) 0 (-1) ∧
      IsVectorPoleAt (fun w : ℂ ↦ w⁻¹) 0 := by
  let a : ℤ → ℂ := fun k ↦ if k = -1 then 1 else 0
  have hsum (n : ℕ) (hn : 1 ≤ n) (w : ℂ) :
      ∑ j ∈ Finset.range n, (w - 0) ^ (-1 + (j : ℤ)) • a (-1 + (j : ℤ)) = w⁻¹ := by
    rw [Finset.sum_eq_single 0]
    · simp [a]
    · intro j _ hj
      have : (-1 + (j : ℤ)) ≠ -1 := by omega
      simp [a, this]
    · intro h
      exact absurd (Finset.mem_range.mpr hn) h
  have hL : HasVectorLaurentSeriesAt (fun w : ℂ ↦ w⁻¹) 0 a := by
    refine ⟨-1, 1, one_pos, fun k hk ↦ ?_, fun K _ _ ↦ ?_⟩
    · simp [a, hk.ne]
    · intro u hu
      filter_upwards [eventually_ge_atTop 1] with n hn x _
      rw [hsum n hn x]
      exact @refl_mem_uniformity ℂ (IsTopologicalAddGroup.rightUniformSpace ℂ) _ _ hu
  have hO : HasVectorMeromorphicOrderAt (fun w : ℂ ↦ w⁻¹) 0 (-1) :=
    ⟨a, hL, by simp [a], fun j hj ↦ by simp [a, hj.ne]⟩
  refine ⟨⟨subset_univ _, Set.subsingleton_singleton.isDiscrete,
    isOpen_univ.sdiff isClosed_singleton, fun w hw ↦ ?_, ?_⟩, hL, hO, ⟨-1, by norm_num, hO⟩⟩
  · have hw0 : w ≠ 0 := hw.2
    exact (differentiableAt_inv (𝕜 := ℂ) hw0).differentiableWithinAt
  · rintro z rfl
    refine ⟨1, 1, fun _ ↦ 1, one_pos, fun w hw ↦ ⟨mem_univ w, hw.2⟩,
      differentiableOn_const 1, fun w hw ↦ ?_⟩
    have hw0 : w ≠ 0 := hw.2
    simp [hw0]

variable [T2Space E] [PolynormableSpace ℂ E] [QuasiCompleteSpace ℂ E]
/-! ### Local Laurent expansions -/

/-- Integer powers of the local coordinate are continuous away from the center. -/
private theorem continuousOn_zpow_sub {z : ℂ} {e : ℤ} {s : Set ℂ}
    (hs : ∀ w ∈ s, w - z ≠ 0) : ContinuousOn (fun w ↦ (w - z) ^ e) s := by
  rcases le_or_gt 0 e with hpos | hneg
  · have heq : ∀ w : ℂ, (w - z) ^ e = (w - z) ^ (e.toNat : ℕ) := fun w =>
      (congrArg (fun x : ℤ => (w - z) ^ x) (Int.toNat_of_nonneg hpos).symm).trans
        (zpow_natCast (w - z) e.toNat)
    simp only [heq]
    exact (continuousOn_id.sub continuousOn_const).pow _
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, e = -(((m + 1 : ℕ) : ℕ) : ℤ) :=
      ⟨(-e - 1).toNat, by
        have h1 : (((-e - 1).toNat : ℕ) : ℤ) = -e - 1 :=
          Int.toNat_of_nonneg (show (0 : ℤ) ≤ -e - 1 by omega)
        push_cast
        rw [h1]
        omega⟩
    have heq : ∀ w : ℂ, (w - z) ^ e = ((w - z) ^ (m + 1 : ℕ))⁻¹ := by
      intro w
      rw [hm, zpow_neg, zpow_natCast]
    simp only [heq]
    exact ContinuousOn.inv₀ ((continuousOn_id.sub continuousOn_const).pow _)
      (fun w hw => pow_ne_zero (m + 1) (hs w hw))

omit [ContinuousSMul ℂ E] [T2Space E] [PolynormableSpace ℂ E] [QuasiCompleteSpace ℂ E] in
/-- A holomorphic function is weakly holomorphic. -/
private theorem vectorHolomorphicOn_weaklyHolomorphic {U : Set ℂ} (hU : IsOpen U)
    {g : ℂ → E} (hg : VectorHolomorphicOn g U) : WeaklyHolomorphicOn g U := by
  intro φ v hv
  have h := VectorHolomorphicOn.hasDerivAt_comp hg hU φ ⟨v, hv⟩
  exact h.differentiableAt.differentiableWithinAt

omit [ContinuousSMul ℂ E] [T2Space E] [QuasiCompleteSpace ℂ E] in
/-- Uniform convergence in the target is preserved by multiplication with a scalar
function bounded on the set. -/
private theorem TendstoUniformlyOn.bounded_smul {ι : Type*} {l : Filter ι}
    {F : ι → ℂ → E} {g : ℂ → E} {s : Set ℂ} (h : TendstoUniformlyOn F g l s)
    (c : ℂ → ℂ) (hB : ∃ B : ℝ, ∀ w ∈ s, ‖c w‖ ≤ B) :
    TendstoUniformlyOn (fun i w ↦ c w • F i w) (fun w ↦ c w • g w) l s := by
  have : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
  rw [IsTopologicalAddGroup.tendstoUniformlyOn_iff _ _ _ _ rfl] at h ⊢
  intro u hu
  obtain ⟨B, hB⟩ := hB
  obtain ⟨q, hq, hqu⟩ := (PolynormableSpace.hasBasis_zero_ball ℂ E).mem_iff.mp hu
  let δ : ℝ := 1 / (max B 1)
  have hδ : 0 < δ := by positivity
  filter_upwards [h (q.ball 0 δ) (q.ball_mem_nhds hq hδ)] with i hi w hw
  apply hqu
  rw [Seminorm.mem_ball_zero, ← smul_sub]
  have hlt : q (F i w - g w) < δ := by simpa [Seminorm.mem_ball_zero] using hi w hw
  calc q (c w • (F i w - g w))
      = ‖c w‖ * q (F i w - g w) := map_smul_eq_mul q _ _
    _ ≤ max B 1 * q (F i w - g w) :=
        mul_le_mul_of_nonneg_right ((hB w hw).trans (le_max_left _ _)) (apply_nonneg q _)
    _ < max B 1 * δ := mul_lt_mul_of_pos_left hlt (by positivity)
    _ = 1 := by
        simp only [δ]
        exact mul_div_cancel₀ 1 (by positivity)

omit [ContinuousSMul ℂ E] [T2Space E] [PolynormableSpace ℂ E] [QuasiCompleteSpace ℂ E] in
/-- On a circle in the punctured disc of convergence, integrating a scalar evaluation
of the function against the local coordinate to the power `-k - 1` gives `2πi`
times the scalar evaluation of the Laurent coefficient at `k`. -/
private theorem circleIntegral_dual_laurentCoeff {a : ℤ → E}
    {N : ℤ} {r R : ℝ} (hR : 0 < R) (hRr : R < r) (hzero : ∀ k < N, a k = 0)
    (hconv : ∀ K : Set ℂ, K ⊆ Metric.ball z r \ {z} → IsCompact K →
      TendstoUniformlyOn
        (fun n w ↦ ∑ j ∈ Finset.range n, (w - z) ^ (N + (j : ℤ)) • a (N + (j : ℤ)))
        f atTop K)
    (φ : StrongDual ℂ E) (k : ℤ) :
    circleIntegral (fun w ↦ (w - z) ^ (-k - 1) * φ (f w)) z R =
      (2 * (Real.pi : ℂ) * Complex.I) * φ (a k) := by
  have hne (w : ℂ) (hw : w ∈ Metric.sphere z R) : w - z ≠ 0 :=
    sub_ne_zero.mpr (Metric.ne_of_mem_sphere hw hR.ne')
  have hsub : Metric.sphere z R ⊆ Metric.ball z r \ {z} := by
    intro w hw
    exact ⟨Metric.mem_ball.mpr ((Metric.mem_sphere.mp hw).trans_lt hRr),
      sub_ne_zero.mp (hne w hw)⟩
  have : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
  let : UniformSpace ℂ := PseudoMetricSpace.toUniformSpace
  have hscalar := φ.uniformContinuous.comp_tendstoUniformlyOn
    (hconv _ hsub (isCompact_sphere z R))
  let term (j : ℕ) (w : ℂ) := (w - z) ^ (N + (j : ℤ) - k - 1) • φ (a (N + (j : ℤ)))
  have hterm (j : ℕ) : ContinuousOn (term j) (Metric.sphere z R) :=
    ((continuousOn_id.sub continuousOn_const).zpow₀ _ fun w hw ↦ Or.inl (hne w hw)).smul
      continuousOn_const
  have hweighted : TendstoUniformlyOn (fun n w ↦ ∑ j ∈ Finset.range n, term j w)
      (fun w ↦ (w - z) ^ (-k - 1) * φ (f w)) atTop (Metric.sphere z R) := by
    rw [Metric.tendstoUniformlyOn_iff] at hscalar ⊢
    intro ε hε
    have hbound : 0 < R ^ (-k - 1) := zpow_pos hR _
    filter_upwards [hscalar (ε / R ^ (-k - 1)) (div_pos hε hbound)] with n hn w hw
    have hsum :
        ∑ j ∈ Finset.range n, term j w =
          (w - z) ^ (-k - 1) * φ (∑ j ∈ Finset.range n,
            (w - z) ^ (N + (j : ℤ)) • a (N + (j : ℤ))) := by
      rw [map_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      have hexp : N + (j : ℤ) - k - 1 = (-k - 1) + (N + (j : ℤ)) := by omega
      simp [term, hexp, zpow_add₀ (hne w hw), smul_eq_mul, mul_assoc]
    have hnorm : ‖w - z‖ = R := by simpa only [dist_eq_norm] using Metric.mem_sphere.mp hw
    rw [hsum, dist_eq_norm, ← mul_sub, norm_mul, norm_zpow, hnorm, ← dist_eq_norm,
      ← lt_div_iff₀' hbound]
    exact hn w hw
  have hlim := hweighted.tendsto_circleIntegral_of_continuousOn hR.le
    (Eventually.of_forall fun n ↦ continuousOn_finsetSum _ fun j _ ↦ hterm j)
  have hintegral (j : ℕ) : circleIntegral (term j) z R =
      if N + (j : ℤ) = k then (2 * (Real.pi : ℂ) * Complex.I) * φ (a k) else 0 := by
    dsimp only [term]
    rw [circleIntegral.integral_smul_const]
    split_ifs with hj
    · rw [hj, show k - k - 1 = (-1 : ℤ) by omega]
      simp only [zpow_neg_one, circleIntegral.integral_sub_center_inv z hR.ne', smul_eq_mul]
    · have hpow : N + (j : ℤ) - k - 1 ≠ -1 := by omega
      rw [circleIntegral.integral_sub_zpow_of_ne hpow, zero_smul]
  -- Only the summand whose shifted exponent is minus one contributes.
  have heventual : ∀ᶠ n : ℕ in atTop, circleIntegral (fun w ↦ ∑ j ∈ Finset.range n, term j w)
      z R = (2 * (Real.pi : ℂ) * Complex.I) * φ (a k) := by
    filter_upwards [eventually_gt_atTop (k - N).toNat] with n hn
    rw [circleIntegral.integral_fun_sum fun j _ ↦ ContinuousOn.circleIntegrable hR.le (hterm j)]
    simp only [hintegral]
    by_cases hk : N ≤ k
    · have hj : N + ((k - N).toNat : ℤ) = k := by omega
      rw [Finset.sum_eq_single (k - N).toNat]
      · rw [ite_eq_left hj]
      · intro j _ hj'
        have : N + (j : ℤ) ≠ k := by omega
        simp [this]
      · exact fun h ↦ (h (Finset.mem_range.mpr hn)).elim
    · have hak : a k = 0 := hzero k (lt_of_not_ge hk)
      have hj (j : ℕ) : N + (j : ℤ) ≠ k := by omega
      simp [hj, hak]
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (heventual.mono fun _ hn ↦ hn.symm))

omit [ContinuousSMul ℂ E] [QuasiCompleteSpace ℂ E] in
/-- A vector Laurent series is determined by its scalarizations, each of which is
recovered from a circle integral. -/
private theorem HasVectorLaurentSeriesAt.unique {a b : ℤ → E}
    (ha : HasVectorLaurentSeriesAt f z a) (hb : HasVectorLaurentSeriesAt f z b) : a = b := by
  let _ : SeparatingDual ℂ E := polynormableSpace_separatingDual ℂ E
  obtain ⟨Na, ra, hra, hza, hconva⟩ := ha
  obtain ⟨Nb, rb, hrb, hzb, hconvb⟩ := hb
  have hmin : 0 < min ra rb := lt_min hra hrb
  have hR : 0 < min ra rb / 2 := by positivity
  have hRa : min ra rb / 2 < ra := (half_lt_self hmin).trans_le (min_le_left _ _)
  have hRb : min ra rb / 2 < rb := (half_lt_self hmin).trans_le (min_le_right _ _)
  have hc : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  ext k
  rw [SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)]
  intro φ
  exact mul_left_cancel₀ hc
    ((circleIntegral_dual_laurentCoeff hR hRa hza hconva φ k).symm.trans
      (circleIntegral_dual_laurentCoeff hR hRb hzb hconvb φ k))

omit [ContinuousSMul ℂ E] [T2Space E] [QuasiCompleteSpace ℂ E] in
/-- A holomorphic Taylor expansion, divided by a power of the local coordinate,
is a Laurent expansion of the cleared function. -/
private theorem hasVectorLaurentSeriesAt_of_taylor {g : ℂ → E} {b : ℕ → E} {n : ℕ} {r : ℝ}
    (hr : 0 < r)
    (hb : ∀ ρ : ℝ, 0 < ρ → Metric.closedBall z ρ ⊆ Metric.ball z r →
      TendstoUniformlyOn (fun m w ↦ ∑ k ∈ Finset.range m, (w - z) ^ k • b k)
        g atTop (Metric.closedBall z ρ))
    (heq : EqOn g (fun w ↦ (w - z) ^ n • f w) (Metric.ball z r \ {z})) :
    HasVectorLaurentSeriesAt f z
      (fun k : ℤ ↦ if -(n : ℤ) ≤ k then b (k + n).toNat else 0) := by
  let N : ℤ := -(n : ℤ)
  let a : ℤ → E := fun k ↦ if N ≤ k then b (k - N).toNat else 0
  have ha_eq : a = fun k : ℤ ↦ if -(n : ℤ) ≤ k then b (k + n).toNat else 0 := by
    funext k
    simp only [a, N, sub_eq_add_neg, neg_neg]
  rw [← ha_eq]
  refine ⟨N, r, hr, fun k hk ↦ by simp [a, hk.not_ge], fun K hK hKcomp ↦ ?_⟩
  obtain ⟨ρ, hρ0, hρr, hKρ⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ < r ∧ K ⊆ Metric.closedBall z ρ := by
    rcases K.eq_empty_or_nonempty with rfl | hne
    · exact ⟨r / 2, by positivity, by linarith, by simp⟩
    · obtain ⟨w, hw, hmax⟩ := hKcomp.exists_isMaxOn hne
        (continuous_id.dist continuous_const).continuousOn
      exact ⟨dist w z, dist_pos.mpr (hK hw).2, Metric.mem_ball.mp (hK hw).1,
        fun x hx ↦ Metric.mem_closedBall.mpr (hmax hx)⟩
  have huni := (hb ρ hρ0 (Metric.closedBall_subset_ball hρr)).mono hKρ
  let c : ℂ → ℂ := fun w ↦ (w - z) ^ N
  have hcne : ∀ w ∈ K, w - z ≠ 0 := fun w hw ↦ sub_ne_zero.mpr (hK hw).2
  have hB : ∃ B : ℝ, ∀ w ∈ K, ‖c w‖ ≤ B :=
    ⟨_, hKcomp.exists_bound_of_continuousOn (continuousOn_zpow_sub hcne) |>.choose_spec⟩
  have hsmul := TendstoUniformlyOn.bounded_smul huni c hB
  have hpartial : ∀ m : ℕ, EqOn
      (fun w ↦ c w • ∑ j ∈ Finset.range m, (w - z) ^ j • b j)
      (fun w ↦ ∑ j ∈ Finset.range m, (w - z) ^ (N + (j : ℤ)) • a (N + (j : ℤ))) K := by
    intro m w hw
    show c w • (∑ j ∈ Finset.range m, (w - z) ^ j • b j) =
      ∑ j ∈ Finset.range m, (w - z) ^ (N + (j : ℤ)) • a (N + (j : ℤ))
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hle : N ≤ N + (j : ℤ) := by omega
    have hidx : (N + (j : ℤ) - N).toNat = j := by
      rw [add_sub_cancel_left, Int.toNat_natCast]
    simp only [a, ite_eq_left hle, hidx, smul_smul]
    rw [← zpow_natCast (w - z) j, zpow_add₀ (hcne w hw)]
  have hlim : EqOn (fun w ↦ c w • g w) f K := by
    intro w hw
    show c w • g w = f w
    have hgw : g w = (w - z) ^ n • f w := heq ⟨(hK hw).1, (hK hw).2⟩
    have hne := hcne w hw
    rw [hgw]
    change (w - z) ^ N • ((w - z) ^ n • f w) = f w
    rw [smul_smul, ← zpow_natCast (w - z) n, ← zpow_add₀ hne]
    have hexp : N + (n : ℤ) = 0 := by simp [N]
    rw [hexp, zpow_zero, one_smul]
  exact TendstoUniformlyOn.congr_right
    (TendstoUniformlyOn.congr hsmul (Eventually.of_forall hpartial)) hlim

/-- Paper: Definition C.5.3.1, p. 968. Each point in the domain of a meromorphic
representative has a unique local Laurent expansion. -/
theorem IsVectorMeromorphicOn.existsUnique_laurentSeries (hΩ : IsOpen Ω)
    (hf : IsVectorMeromorphicOn f Ω D) (hz : z ∈ Ω) :
    ∃! a : ℤ → E, HasVectorLaurentSeriesAt f z a := by
  have : IsOpen Ω := hΩ
  suffices ∃ a : ℤ → E, HasVectorLaurentSeriesAt f z a by
    obtain ⟨a, ha⟩ := this
    exact existsUnique_of_exists_of_unique ⟨a, ha⟩ fun a₁ a₂ ha₁ ha₂ ↦
      HasVectorLaurentSeriesAt.unique ha₁ ha₂
  by_cases hzD : z ∈ D
  · obtain ⟨n, r, g, hr, -, hg, heq⟩ := hf.2.2.2.2 z hzD
    have hweak : WeaklyHolomorphicOn g (Metric.ball z r) :=
      vectorHolomorphicOn_weaklyHolomorphic Metric.isOpen_ball hg
    obtain ⟨b, hb⟩ :=
      (weaklyHolomorphicOn_iff_taylor Metric.isOpen_ball (Metric.isConnected_ball hr) g).mp
      hweak z (Metric.mem_ball_self hr)
    exact ⟨_, hasVectorLaurentSeriesAt_of_taylor hr hb heq⟩
  · have hopen : IsOpen (Ω \ D) := hf.2.2.1
    obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_ball.mem_iff.mp (hopen.mem_nhds ⟨hz, hzD⟩)
    have hg : VectorHolomorphicOn f (Metric.ball z r) := hf.2.2.2.1.mono hsub
    have hweak : WeaklyHolomorphicOn f (Metric.ball z r) :=
      vectorHolomorphicOn_weaklyHolomorphic Metric.isOpen_ball hg
    obtain ⟨b, hb⟩ :=
      (weaklyHolomorphicOn_iff_taylor Metric.isOpen_ball (Metric.isConnected_ball hr) f).mp
      hweak z (Metric.mem_ball_self hr)
    have heq : EqOn f (fun w ↦ (w - z) ^ (0 : ℕ) • f w) (Metric.ball z r \ {z}) := by
      intro w _
      simp
    exact ⟨_, hasVectorLaurentSeriesAt_of_taylor hr hb heq⟩

open Classical in
/-- If `f` has a Laurent series `a` at `z` whose coefficients vanish below `M`,
then multiplying `f` by `(w - z) ^ (-M)` and setting the value at `z` to `a M`
gives a holomorphic function on a disc about `z`. -/
private theorem HasVectorLaurentSeriesAt.exists_holomorphic_mul_zpow {a : ℤ → E}
    (ha : HasVectorLaurentSeriesAt f z a) {M : ℤ} (hM : ∀ k < M, a k = 0) :
    ∃ r : ℝ, 0 < r ∧
      VectorHolomorphicOn (fun w ↦ if w = z then a M else (w - z) ^ (-M) • f w)
        (Metric.ball z r) := by
  obtain ⟨N, r, hr, hzero, hconv⟩ := ha
  let g (w : ℂ) : E := if w = z then a M else (w - z) ^ (-M) • f w
  refine ⟨r, hr, differentiableOn_of_weaklyHolomorphicOn Metric.isOpen_ball g fun φ ↦ ?_⟩
  let T (n : ℕ) (w : ℂ) : ℂ := ∑ m ∈ Finset.range n, (w - z) ^ m * φ (a (M + (m : ℤ)))
  have hT_diff (n : ℕ) : Differentiable ℂ (T n) :=
    Differentiable.fun_sum fun m _ ↦ ((differentiable_id.sub_const z).pow m).mul_const _
  have : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
  let : UniformSpace ℂ := PseudoMetricSpace.toUniformSpace
  have hT_unif : ∀ K : Set ℂ, K ⊆ Metric.ball z r \ {z} → IsCompact K →
      TendstoUniformlyOn T (φ ∘ g) atTop K := by
    intro K hK hKcomp
    have hne : ∀ w ∈ K, w - z ≠ 0 := fun w hw ↦ sub_ne_zero.mpr (hK hw).2
    have hB : ∃ B : ℝ, ∀ w ∈ K, ‖(w - z) ^ (-M)‖ ≤ B :=
      ⟨_, (hKcomp.exists_bound_of_continuousOn (continuousOn_zpow_sub hne)).choose_spec⟩
    have hmul : TendstoUniformlyOn
        (fun n w ↦ (w - z) ^ (-M) * ∑ j ∈ Finset.range n,
          (w - z) ^ (N + (j : ℤ)) * φ (a (N + (j : ℤ))))
        (φ ∘ g) atTop K := by
      have h1 := TendstoUniformlyOn.bounded_smul (hconv K hK hKcomp) (fun w ↦ (w - z) ^ (-M)) hB
      have h2 := φ.uniformContinuous.comp_tendstoUniformlyOn h1
      refine (h2.congr (Eventually.of_forall fun n w _ ↦ ?_)).congr_right fun w hw ↦ ?_
      · simp [Function.comp_apply, map_smul, map_sum, smul_eq_mul]
      · simp [Function.comp_apply, g, show w ≠ z from (hK hw).2, map_smul, smul_eq_mul]
    rcases le_or_gt N M with hNM | hMN
    · let d : ℕ := (M - N).toNat
      have hd : N + (d : ℤ) = M := by dsimp [d]; omega
      rw [Metric.tendstoUniformlyOn_iff] at hmul ⊢
      intro ε hε
      filter_upwards [(tendsto_add_atTop_nat d).eventually (hmul ε hε)] with n hn w hw
      have hEq : T n w = (w - z) ^ (-M) * ∑ j ∈ Finset.range (n + d),
          (w - z) ^ (N + (j : ℤ)) * φ (a (N + (j : ℤ))) := by
        rw [add_comm n d, Finset.sum_range_add, mul_add]
        have hhead : ∑ j ∈ Finset.range d, (w - z) ^ (N + (j : ℤ)) * φ (a (N + (j : ℤ))) = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by
            have hlt : N + (j : ℤ) < M := by
              have := Finset.mem_range.mp hj
              omega
            simp [hM _ hlt]
        rw [hhead, mul_zero, zero_add, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        have hexp1 : N + ((d + m : ℕ) : ℤ) = M + (m : ℤ) := by omega
        have hexp2 : -M + (M + (m : ℤ)) = (m : ℤ) := by omega
        rw [hexp1, ← mul_assoc, ← zpow_add₀ (hne w hw), hexp2, zpow_natCast]
      rw [hEq]
      exact hn w hw
    · let d : ℕ := (N - M).toNat
      have hd : M + (d : ℤ) = N := by dsimp [d]; omega
      rw [Metric.tendstoUniformlyOn_iff] at hmul ⊢
      intro ε hε
      filter_upwards [(tendsto_sub_atTop_nat d).eventually (hmul ε hε),
        eventually_ge_atTop d] with n hn hnd w hw
      have hEq : T n w = (w - z) ^ (-M) * ∑ j ∈ Finset.range (n - d),
          (w - z) ^ (N + (j : ℤ)) * φ (a (N + (j : ℤ))) := by
        have hn' : n = d + (n - d) := by omega
        dsimp only [T]
        conv_lhs => rw [hn', Finset.sum_range_add]
        have hhead : ∑ m ∈ Finset.range d, (w - z) ^ m * φ (a (M + (m : ℤ))) = 0 :=
          Finset.sum_eq_zero fun m hm ↦ by
            have hlt : M + (m : ℤ) < N := by
              have := Finset.mem_range.mp hm
              omega
            simp [hzero _ hlt]
        rw [hhead, zero_add, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hexp1 : M + ((d + j : ℕ) : ℤ) = N + (j : ℤ) := by omega
        have hexp2 : -M + (N + (j : ℤ)) = ((d + j : ℕ) : ℤ) := by omega
        rw [hexp1, ← mul_assoc, ← zpow_add₀ (hne w hw), hexp2, zpow_natCast]
      rw [hEq]
      exact hn w hw
  have hT_pt : ∀ w ∈ Metric.ball z r, Tendsto (fun n ↦ T n w) atTop (𝓝 (φ (g w))) := by
    intro w hw
    rcases eq_or_ne w z with rfl | hwz
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      dsimp only [T, g]
      rw [ite_eq_left rfl, Finset.sum_eq_single 0]
      · simp
      · intro m _ hm
        simp [zero_pow hm]
      · intro h0
        exact (h0 (Finset.mem_range.mpr hn)).elim
    · exact (hT_unif {w} (singleton_subset_iff.mpr ⟨hw, hwz⟩) isCompact_singleton).tendsto_at
        (mem_singleton w)
  intro w₀ hw₀
  let ρ : ℝ := (dist w₀ z + r) / 2
  have hρ : 0 < ρ := by
    have : 0 ≤ dist w₀ z := dist_nonneg
    dsimp [ρ]; linarith
  have hρr : ρ < r := by
    have : dist w₀ z < r := Metric.mem_ball.mp hw₀
    dsimp [ρ]; linarith
  have hw₀ρ : w₀ ∈ Metric.ball z ρ := by
    have : dist w₀ z < r := Metric.mem_ball.mp hw₀
    rw [Metric.mem_ball]; dsimp [ρ]; linarith
  have hsp_sub : Metric.sphere z ρ ⊆ Metric.ball z r \ {z} := fun ξ hξ ↦
    ⟨Metric.mem_ball.mpr ((Metric.mem_sphere.mp hξ).trans_lt hρr),
      Metric.ne_of_mem_sphere hξ hρ.ne'⟩
  have hsp : TendstoUniformlyOn T (φ ∘ g) atTop (Metric.sphere z ρ) :=
    hT_unif (Metric.sphere z ρ) hsp_sub (isCompact_sphere z ρ)
  have hcont : ContinuousOn (φ ∘ g) (Metric.sphere z ρ) :=
    hsp.continuousOn (Frequently.of_forall fun n ↦ (hT_diff n).continuous.continuousOn)
  have hci : CircleIntegrable (φ ∘ g) z ρ := hcont.circleIntegrable hρ.le
  have hcauchy_eq : ∀ w ∈ Metric.ball z ρ,
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (∮ ξ in C(z, ρ), (ξ - w)⁻¹ • (φ ∘ g) ξ) = φ (g w) := by
    intro w hw
    have hδ : 0 < ρ - dist w z := sub_pos.mpr (Metric.mem_ball.mp hw)
    have hdist (ξ : ℂ) (hξ : ξ ∈ Metric.sphere z ρ) : ρ - dist w z ≤ ‖ξ - w‖ := by
      have h1 : dist ξ z ≤ dist ξ w + dist w z := dist_triangle ξ w z
      rw [Metric.mem_sphere.mp hξ, dist_eq_norm] at h1
      linarith
    have hne (ξ : ℂ) (hξ : ξ ∈ Metric.sphere z ρ) : ξ - w ≠ 0 :=
      norm_pos_iff.mp (hδ.trans_le (hdist ξ hξ))
    have hweighted : TendstoUniformlyOn (fun n ξ ↦ (ξ - w)⁻¹ • T n ξ)
        (fun ξ ↦ (ξ - w)⁻¹ • (φ ∘ g) ξ) atTop (Metric.sphere z ρ) := by
      rw [Metric.tendstoUniformlyOn_iff] at hsp ⊢
      intro ε hε
      filter_upwards [hsp (ε * (ρ - dist w z)) (mul_pos hε hδ)] with n hn ξ hξ
      rw [dist_eq_norm, ← smul_sub, norm_smul, norm_inv]
      calc ‖ξ - w‖⁻¹ * ‖(φ ∘ g) ξ - T n ξ‖
          ≤ (ρ - dist w z)⁻¹ * ‖(φ ∘ g) ξ - T n ξ‖ :=
            mul_le_mul_of_nonneg_right (inv_anti₀ hδ (hdist ξ hξ)) (norm_nonneg _)
        _ < (ρ - dist w z)⁻¹ * (ε * (ρ - dist w z)) := by
            rw [← dist_eq_norm]
            exact mul_lt_mul_of_pos_left (hn ξ hξ) (inv_pos.mpr hδ)
        _ = ε := by field_simp [hδ.ne']
    have hlim := hweighted.tendsto_circleIntegral_of_continuousOn hρ.le
      (Eventually.of_forall fun n ↦
        ((continuousOn_id.sub continuousOn_const).inv₀ hne).smul
          (hT_diff n).continuous.continuousOn)
    have hci_T (n : ℕ) : (∮ ξ in C(z, ρ), (ξ - w)⁻¹ • T n ξ) =
        (2 * (Real.pi : ℂ) * Complex.I) • T n w :=
      (hT_diff n).differentiableOn.circleIntegral_sub_inv_smul hw
    have hlim2 : Tendsto (fun n ↦ ∮ ξ in C(z, ρ), (ξ - w)⁻¹ • T n ξ) atTop
        (𝓝 ((2 * (Real.pi : ℂ) * Complex.I) • φ (g w))) := by
      simp_rw [hci_T]
      exact (hT_pt w (Metric.ball_subset_ball hρr.le hw)).const_smul _
    have heq := tendsto_nhds_unique hlim hlim2
    have hc : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
    rw [heq, smul_eq_mul, inv_mul_cancel_left₀ hc]
  have hw₀_not_sp : w₀ ∉ Metric.sphere z |ρ| := by
    rw [abs_of_pos hρ, Metric.mem_sphere]
    exact (Metric.mem_ball.mp hw₀ρ).ne
  have hderiv : DifferentiableAt ℂ
      (fun w ↦ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (∮ ξ in C(z, ρ), (ξ - w)⁻¹ • (φ ∘ g) ξ)) w₀ :=
    ((Complex.hasDerivAt_circleIntegral_sub_inv_smul hci hw₀_not_sp).const_mul _).differentiableAt
  exact (hderiv.congr_of_eventuallyEq
    (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hw₀ρ)
      fun w hw ↦ (hcauchy_eq w hw).symm)).differentiableWithinAt

/-- Paper: Definition C.5.3.1, p. 968. On a relatively closed discrete exceptional
set, the local Laurent criterion is equivalent to pole clearing. -/
theorem isVectorMeromorphicOn_iff_laurentSeries (hΩ : IsOpen Ω) (hDΩ : D ⊆ Ω)
    (hD : IsDiscrete D) (hopen : IsOpen (Ω \ D)) :
    IsVectorMeromorphicOn f Ω D ↔ VectorHolomorphicOn f (Ω \ D) ∧
      ∀ z ∈ D, ∃ a : ℤ → E, HasVectorLaurentSeriesAt f z a := by
  classical
  constructor
  · intro hf
    exact ⟨hf.2.2.2.1, fun w hw ↦ (hf.existsUnique_laurentSeries hΩ (hDΩ hw)).exists⟩
  · rintro ⟨hhol, hlaurent⟩
    refine ⟨hDΩ, hD, hopen, hhol, fun w hw ↦ ?_⟩
    obtain ⟨a, ha⟩ := hlaurent w hw
    have ⟨N, _, _, hzero, _⟩ := ha
    let n : ℕ := (-N).toNat
    have hM : ∀ k < -(n : ℤ), a k = 0 := fun k hk ↦ hzero k (by dsimp [n] at hk; omega)
    obtain ⟨r₁, hr₁, hg₁⟩ := ha.exists_holomorphic_mul_zpow hM
    obtain ⟨V, hV, hVD⟩ := isDiscrete_iff_forall_mem_exists_isOpen.mp hD w hw
    have hwV : w ∈ V := (show w ∈ V ∩ D by rw [hVD]; exact mem_singleton w).1
    obtain ⟨r₂, hr₂, hball₂⟩ := Metric.mem_nhds_iff.mp
      (inter_mem (hΩ.mem_nhds (hDΩ hw)) (hV.mem_nhds hwV))
    let r : ℝ := min r₁ r₂
    have hr : 0 < r := lt_min hr₁ hr₂
    have hsub : Metric.ball w r \ {w} ⊆ Ω \ D := by
      intro x hx
      have hx₂ := hball₂ (Metric.ball_subset_ball (min_le_right _ _) hx.1)
      exact ⟨hx₂.1, fun hxD ↦ hx.2 (hVD ▸ (show x ∈ V ∩ D from ⟨hx₂.2, hxD⟩))⟩
    refine ⟨n, r, fun x ↦ if x = w then a (-(n : ℤ)) else (x - w) ^ (-(-(n : ℤ))) • f x,
      hr, hsub, hg₁.mono (Metric.ball_subset_ball (min_le_left _ _)), fun x hx ↦ ?_⟩
    simp [show x ≠ w from hx.2]

/-- Paper: Coefficient notation in Lemma C.5.3.2, p. 969. A coefficient is read
from the local Laurent expansion, with existence supplied as evidence. -/
def vectorLaurentCoeff (h : ∃ a : ℤ → E, HasVectorLaurentSeriesAt f z a) (k : ℤ) : E :=
  Classical.choose h k

omit [ContinuousSMul ℂ E] [T2Space E] [PolynormableSpace ℂ E] [QuasiCompleteSpace ℂ E] in
/-- On a circle in the punctured disc, integrating a scalar evaluation of the
Laurent expansion against the local coordinate to the power `-k - 1` gives
`2πi` times the scalar evaluation of the coefficient at `k`. -/
private theorem HasVectorLaurentSeriesAt.circleIntegral_coeff {a : ℤ → E}
    {N : ℤ} {r R : ℝ} (hR : 0 < R) (hRr : R < r) (hzero : ∀ k < N, a k = 0)
    (hconv : ∀ K : Set ℂ, K ⊆ Metric.ball z r \ {z} → IsCompact K →
      TendstoUniformlyOn
        (fun n w ↦ ∑ j ∈ Finset.range n, (w - z) ^ (N + (j : ℤ)) • a (N + (j : ℤ)))
        f atTop K)
    (φ : StrongDual ℂ E) (k : ℤ) :
    circleIntegral (fun w ↦ (w - z) ^ (-k - 1) * φ (f w)) z R =
      (2 * (Real.pi : ℂ) * Complex.I) * φ (a k) := by
  have hne (w : ℂ) (hw : w ∈ Metric.sphere z R) : w - z ≠ 0 :=
    sub_ne_zero.mpr (Metric.ne_of_mem_sphere hw hR.ne')
  have hsub : Metric.sphere z R ⊆ Metric.ball z r \ {z} := by
    intro w hw
    exact ⟨Metric.mem_ball.mpr ((Metric.mem_sphere.mp hw).trans_lt hRr),
      sub_ne_zero.mp (hne w hw)⟩
  have : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
  let : UniformSpace ℂ := PseudoMetricSpace.toUniformSpace
  have hscalar := φ.uniformContinuous.comp_tendstoUniformlyOn
    (hconv _ hsub (isCompact_sphere z R))
  let term (j : ℕ) (w : ℂ) := (w - z) ^ (N + (j : ℤ) - k - 1) • φ (a (N + (j : ℤ)))
  have hterm (j : ℕ) : ContinuousOn (term j) (Metric.sphere z R) :=
    ((continuousOn_id.sub continuousOn_const).zpow₀ _ fun w hw ↦ Or.inl (hne w hw)).smul
      continuousOn_const
  have hweighted : TendstoUniformlyOn (fun n w ↦ ∑ j ∈ Finset.range n, term j w)
      (fun w ↦ (w - z) ^ (-k - 1) * φ (f w)) atTop (Metric.sphere z R) := by
    rw [Metric.tendstoUniformlyOn_iff] at hscalar ⊢
    intro ε hε
    have hbound : 0 < R ^ (-k - 1) := zpow_pos hR _
    filter_upwards [hscalar (ε / R ^ (-k - 1)) (div_pos hε hbound)] with n hn w hw
    have hsum :
        ∑ j ∈ Finset.range n, term j w =
          (w - z) ^ (-k - 1) * φ (∑ j ∈ Finset.range n,
            (w - z) ^ (N + (j : ℤ)) • a (N + (j : ℤ))) := by
      rw [map_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      have hexp : N + (j : ℤ) - k - 1 = (-k - 1) + (N + (j : ℤ)) := by omega
      simp [term, hexp, zpow_add₀ (hne w hw), smul_eq_mul, mul_assoc]
    have hnorm : ‖w - z‖ = R := by simpa only [dist_eq_norm] using Metric.mem_sphere.mp hw
    rw [hsum, dist_eq_norm, ← mul_sub, norm_mul, norm_zpow, hnorm, ← dist_eq_norm,
      ← lt_div_iff₀' hbound]
    exact hn w hw
  have hlim := hweighted.tendsto_circleIntegral_of_continuousOn hR.le
    (Eventually.of_forall fun n ↦ continuousOn_finsetSum _ fun j _ ↦ hterm j)
  have hintegral (j : ℕ) : circleIntegral (term j) z R =
      if N + (j : ℤ) = k then (2 * (Real.pi : ℂ) * Complex.I) * φ (a k) else 0 := by
    dsimp only [term]
    rw [circleIntegral.integral_smul_const]
    split_ifs with hj
    · rw [hj, show k - k - 1 = (-1 : ℤ) by omega]
      simp only [zpow_neg_one, circleIntegral.integral_sub_center_inv z hR.ne', smul_eq_mul]
    · have hpow : N + (j : ℤ) - k - 1 ≠ -1 := by omega
      rw [circleIntegral.integral_sub_zpow_of_ne hpow, zero_smul]
  -- Only the summand whose exponent is shifted to minus one contributes.
  have heventual : ∀ᶠ n : ℕ in atTop, circleIntegral (fun w ↦ ∑ j ∈ Finset.range n, term j w)
      z R = (2 * (Real.pi : ℂ) * Complex.I) * φ (a k) := by
    filter_upwards [eventually_gt_atTop (k - N).toNat] with n hn
    rw [circleIntegral.integral_fun_sum fun j _ ↦ ContinuousOn.circleIntegrable hR.le (hterm j)]
    simp only [hintegral]
    by_cases hk : N ≤ k
    · have hj : N + ((k - N).toNat : ℤ) = k := by omega
      rw [Finset.sum_eq_single (k - N).toNat]
      · rw [ite_eq_left hj]
      · intro j _ hj'
        have : N + (j : ℤ) ≠ k := by omega
        simp [this]
      · exact fun h ↦ (h (Finset.mem_range.mpr hn)).elim
    · have hak : a k = 0 := hzero k (lt_of_not_ge hk)
      have hj (j : ℕ) : N + (j : ℤ) ≠ k := by omega
      simp [hj, hak]
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (heventual.mono fun _ hn ↦ hn.symm))

-- Retain the target space hypotheses in the existing signature.
set_option linter.unusedSectionVars false in
/-- Paper: Coefficient notation in Lemma C.5.3.2, p. 969. Reading a coefficient
from a specified expansion reproduces the coefficient at the requested exponent.
Deviation: This is a sanity check for the coefficient operation. -/
theorem vectorLaurentCoeff_eq {a : ℤ → E} (ha : HasVectorLaurentSeriesAt f z a)
    (h : ∃ a : ℤ → E, HasVectorLaurentSeriesAt f z a) (k : ℤ) :
    vectorLaurentCoeff h k = a k := by
  change Classical.choose h k = a k
  obtain ⟨M, s, hs, hbzero, hbconv⟩ := Classical.choose_spec h
  obtain ⟨N, r, hr, hazero, haconv⟩ := ha
  let R := min r s / 2
  have hR : 0 < R := half_pos (lt_min hr hs)
  have hRmin : R < min r s := half_lt_self (lt_min hr hs)
  have hfactor : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  let : SeparatingDual ℂ E := polynormableSpace_separatingDual ℂ E
  refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr fun φ ↦ ?_
  have hbcoeff := HasVectorLaurentSeriesAt.circleIntegral_coeff hR
    (hRmin.trans_le (min_le_right r s)) hbzero hbconv φ k
  have hacoeff := HasVectorLaurentSeriesAt.circleIntegral_coeff hR
    (hRmin.trans_le (min_le_left r s)) hazero haconv φ k
  exact mul_left_cancel₀ hfactor (hbcoeff.symm.trans hacoeff)

/-- The denominator in the Taylor kernel accounts for the power used to clear the pole. -/
private theorem laurentKernel_mul_pow {x : ℂ} (hx : x ≠ 0) (n j : ℕ) :
    (x ^ (j + 1))⁻¹ * x ^ n = x ^ (-((j : ℤ) - n) - 1) := by
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ hx]
  congr 1
  omega

omit [ContinuousSMul ℂ E] [T2Space E] [PolynormableSpace ℂ E] [QuasiCompleteSpace ℂ E] in
/-- Clearing a pole shifts the Laurent exponent `j - n` to the Taylor exponent `j`. -/
private theorem HasVectorLaurentSeriesAt.coeff_eq_derivative_of_cleared {a : ℤ → E}
    (ha : HasVectorLaurentSeriesAt f z a) (φ : StrongDual ℂ E) (n j : ℕ)
    {q : ℂ → ℂ} {s : ℝ} (hs : 0 < s) (hq : DifferentiableOn ℂ q (Metric.ball z s))
    (heq : EqOn q (fun w ↦ (w - z) ^ n * φ (f w)) (Metric.ball z s \ {z})) :
    φ (a ((j : ℤ) - n)) = iteratedDeriv j q z / (j.factorial : ℂ) := by
  obtain ⟨N, r, hr, hzero, hconv⟩ := ha
  let R := min r s / 2
  have hR : 0 < R := half_pos (lt_min hr hs)
  have hRr : R < r := (half_lt_self (lt_min hr hs)).trans_le (min_le_left _ _)
  have hRs : R < s := (half_lt_self (lt_min hr hs)).trans_le (min_le_right _ _)
  have hcauchy := DifferentiableOn.circleIntegral_one_div_sub_center_pow_smul hR j
    (hq.mono (Metric.closedBall_subset_ball hRs))
  have hlocal := HasVectorLaurentSeriesAt.circleIntegral_coeff hR hRr hzero hconv φ ((j : ℤ) - n)
  have hkernel := circleIntegral.integral_congr (c := z) hR.le
    (f := fun w ↦ (w - z) ^ (-((j : ℤ) - n) - 1) * φ (f w))
    (g := fun w ↦ (1 / (w - z) ^ (j + 1)) • q w) (by
      intro w hw
      have hwz := Metric.ne_of_mem_sphere hw hR.ne'
      dsimp only
      rw [smul_eq_mul, one_div, heq ⟨Metric.mem_ball.mpr ((Metric.mem_sphere.mp hw).trans_lt hRs), hwz⟩]
      dsimp only
      rw [← mul_assoc, laurentKernel_mul_pow (sub_ne_zero.mpr hwz)])
  rw [← hkernel, hlocal, smul_eq_mul, div_mul_eq_mul_div, mul_div_assoc] at hcauchy
  exact mul_left_cancel₀
    (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero) hcauchy

omit [ContinuousSMul ℂ E] [T2Space E] [PolynormableSpace ℂ E] [QuasiCompleteSpace ℂ E] in
/-- If the Laurent series has a nonzero negative term, its first nonzero term gives a pole. -/
private theorem HasVectorLaurentSeriesAt.eq_zero_of_not_pole {a : ℤ → E}
    (ha : HasVectorLaurentSeriesAt f z a) (hz : ¬ IsVectorPoleAt f z) {k : ℤ} (hk : k < 0) :
    a k = 0 := by
  classical
  by_contra hne
  obtain ⟨N, _, _, hzero, _⟩ := (show HasVectorLaurentSeriesAt f z a from ha)
  obtain ⟨m, hm, hmin⟩ := Int.exists_least_of_bdd (P := fun j ↦ a j ≠ 0)
    ⟨N, fun j hj ↦ le_of_not_gt fun h ↦ hj (hzero j h)⟩ ⟨k, hne⟩
  exact hz ⟨m, (hmin k hne).trans_lt hk, ⟨a, ha, hm, fun j hj ↦ by
    by_contra hj'
    exact hj.not_ge (hmin j hj')⟩⟩

omit [ContinuousSMul ℂ E] [T2Space E] [PolynormableSpace ℂ E] [QuasiCompleteSpace ℂ E] in
/-- At a removable point, each scalar evaluation extends across the center with
value equal to the scalar evaluation of the Laurent coefficient at zero. -/
private theorem HasVectorLaurentSeriesAt.exists_analyticAt_of_not_pole {a : ℤ → E}
    (ha : HasVectorLaurentSeriesAt f z a) (hz : ¬ IsVectorPoleAt f z)
    {h : ℂ → E} {s : ℝ} (hs : 0 < s) (hh : VectorHolomorphicOn h (Metric.ball z s))
    {n : ℕ} (heq : EqOn h (fun w ↦ (w - z) ^ n • f w) (Metric.ball z s \ {z}))
    (φ : StrongDual ℂ E) :
    ∃ q : ℂ → ℂ, AnalyticAt ℂ q z ∧ q z = φ (a 0) ∧ q =ᶠ[𝓝[≠] z] φ ∘ f := by
  let b := φ ∘ h
  have hb : DifferentiableOn ℂ b (Metric.ball z s) := fun w hw ↦
    (VectorHolomorphicOn.hasDerivAt_comp hh Metric.isOpen_ball φ ⟨w, hw⟩).differentiableAt.differentiableWithinAt
  have hbe : EqOn b (fun w ↦ (w - z) ^ n * φ (f w)) (Metric.ball z s \ {z}) := by
    intro w hw
    simp [b, heq hw, smul_eq_mul]
  have hbz := hb.analyticAt (Metric.ball_mem_nhds z hs)
  have hord : (n : ENat) ≤ analyticOrderAt b z := by
    apply (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hbz).mpr
    intro j hj
    have hj' : (j : ℤ) - n < 0 := by omega
    have hcoeff := ha.coeff_eq_derivative_of_cleared φ n j hs hb hbe
    rw [ha.eq_zero_of_not_pole hz hj', map_zero] at hcoeff
    exact (div_eq_zero_iff.mp hcoeff.symm).resolve_right (by exact_mod_cast Nat.factorial_ne_zero j)
  obtain ⟨q, hq, hqeq⟩ := (natCast_le_analyticOrderAt hbz).mp hord
  obtain ⟨t, ht, hball⟩ := Metric.mem_nhds_iff.mp
    (hq.eventually_analyticAt.and (hqeq.and (Metric.ball_mem_nhds z hs)))
  have hdiff : DifferentiableOn ℂ q (Metric.ball z t) :=
    fun w hw ↦ (hball hw).1.differentiableAt.differentiableWithinAt
  have hqf : EqOn q (φ ∘ f) (Metric.ball z t \ {z}) := by
    intro w hw
    apply mul_left_cancel₀ (pow_ne_zero n (sub_ne_zero.mpr (show w ≠ z from hw.2)))
    exact ((hball hw.1).2.1.symm).trans (hbe ⟨(hball hw.1).2.2, hw.2⟩)
  refine ⟨q, hq, ?_, ?_⟩
  · symm
    simpa using ha.coeff_eq_derivative_of_cleared φ 0 0 ht hdiff (by
      intro w hw
      simpa using hqf hw)
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds z ht),
      self_mem_nhdsWithin] with w hw hwz
    exact hqf ⟨hw, hwz⟩

omit [IsTopologicalAddGroup E] [ContinuousSMul ℂ E] [T2Space E] [PolynormableSpace ℂ E]
  [QuasiCompleteSpace ℂ E] in
/-- Every point in the domain has a pole-clearing power on a disc whose puncture
lies in the original domain of holomorphy. -/
private theorem IsVectorMeromorphicOn.exists_cleared (hf : IsVectorMeromorphicOn f Ω D)
    (hz : z ∈ Ω) :
    ∃ (n : ℕ) (r : ℝ) (h : ℂ → E),
      0 < r ∧ Metric.ball z r \ {z} ⊆ Ω \ D ∧ VectorHolomorphicOn h (Metric.ball z r) ∧
      EqOn h (fun w ↦ (w - z) ^ n • f w) (Metric.ball z r \ {z}) := by
  obtain ⟨_, _, hopen, hhol, hclear⟩ := hf
  by_cases hzD : z ∈ D
  · exact hclear z hzD
  · obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds ⟨hz, hzD⟩)
    exact ⟨0, r, f, hr, sdiff_subset.trans hball, hhol.mono hball, fun w _ ↦ by simp⟩

/-- Filling each removable exceptional point with the constant Laurent coefficient
gives a holomorphic representative on the open complement of the exceptional poles. -/
private theorem IsVectorMeromorphicOn.exists_holomorphic_representative (hΩ : IsOpen Ω)
    (hf : IsVectorMeromorphicOn f Ω D) :
    let U := Ω \ (D ∩ {w | IsVectorPoleAt f w})
    IsOpen U ∧ ∃ g : ℂ → E, EqOn g f (Ω \ D) ∧ VectorHolomorphicOn g U := by
  classical
  intro U
  obtain ⟨hDΩ, _, hopen, hhol, hclear⟩ := (show IsVectorMeromorphicOn f Ω D from hf)
  have hsub : Ω \ D ⊆ U := fun _ hw ↦ ⟨hw.1, fun hp ↦ hw.2 hp.1⟩
  have hU : IsOpen U := isOpen_iff_mem_nhds.mpr fun w hw ↦ by
    by_cases hwD : w ∈ D
    · obtain ⟨_, r, _, hr, hball, _, _⟩ := hclear w hwD
      apply mem_of_superset (Metric.ball_mem_nhds w hr)
      intro u hu
      rcases eq_or_ne u w with rfl | huw
      · exact hw
      · exact hsub (hball ⟨hu, huw⟩)
    · exact mem_of_superset (hopen.mem_nhds ⟨hw.1, hwD⟩) hsub
  let a (w : ℂ) (hw : w ∈ D) : ℤ → E := (hf.existsUnique_laurentSeries hΩ (hDΩ hw)).exists.choose
  let g (w : ℂ) := if hw : w ∈ D then a w hw 0 else f w
  have hgf : EqOn g f (Ω \ D) := fun w hw ↦ dite_eq_right hw.2
  refine ⟨hU, g, hgf, differentiableOn_of_weaklyHolomorphicOn hU g ?_⟩
  intro φ w hw
  apply DifferentiableAt.differentiableWithinAt
  by_cases hwD : w ∈ D
  · obtain ⟨n, r, h, hr, hball, hh, heq⟩ := hclear w hwD
    have ha : HasVectorLaurentSeriesAt f w (a w hwD) := Classical.choose_spec (ExistsUnique.exists
      (hf.existsUnique_laurentSeries hΩ (hDΩ hwD)))
    obtain ⟨q, hq, hqval, hqf⟩ := ha.exists_analyticAt_of_not_pole
      (fun hp ↦ hw.2 ⟨hwD, hp⟩) hr hh heq φ
    apply hq.differentiableAt.congr_of_eventuallyEq
    filter_upwards [eventually_nhdsWithin_iff.mp hqf, Metric.ball_mem_nhds w hr] with u hu hub
    rcases eq_or_ne u w with rfl | huw
    · simpa [g, hwD] using hqval.symm
    · rw [Function.comp_apply, hgf (hball ⟨hub, huw⟩)]
      exact (hu huw).symm
  · have hw' : w ∈ Ω \ D := ⟨hw.1, hwD⟩
    apply (VectorHolomorphicOn.hasDerivAt_comp hhol hopen φ ⟨w, hw'⟩).differentiableAt.congr_of_eventuallyEq
    filter_upwards [hopen.mem_nhds hw'] with u hu
    exact congrArg φ (hgf hu)

/-- Adding the pole-clearing exponents gives a common power which clears both germs. -/
private theorem IsVectorMeromorphicOn.linearCombination {g : ℂ → E} {D' : Set ℂ}
    (hf : IsVectorMeromorphicOn f Ω D) (hg : IsVectorMeromorphicOn g Ω D') (a b : ℂ) :
    IsVectorMeromorphicOn (a • f + b • g) Ω (D ∪ D') := by
  have hsub := union_subset hf.1 hg.1
  have hdom : Ω \ (D ∪ D') = (Ω \ D) ∩ (Ω \ D') := by ext; simp; tauto
  have hopen : IsOpen (Ω \ (D ∪ D')) := hdom ▸ hf.2.2.1.inter hg.2.2.1
  have hpunct {D₀ : Set ℂ} {F : ℂ → E} (hF : IsVectorMeromorphicOn F Ω D₀)
      (x : ℂ) (hx : x ∈ Ω) : ∀ᶠ y in 𝓝[≠] x, y ∉ D₀ := by
    obtain ⟨_, r, _, hr, hs, _, _⟩ := hF.exists_cleared hx
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x hr), self_mem_nhdsWithin]
      with y hy hyx using (hs ⟨hy, hyx⟩).2
  refine ⟨hsub, isDiscrete_iff_nhdsNE.mpr (fun x hx ↦ ?_), hopen, ?_, fun x hx ↦ ?_⟩
  · rw [← disjoint_iff, disjoint_principal_right]
    filter_upwards [hpunct hf x (hsub hx), hpunct hg x (hsub hx)] with y hy hy' using
      fun h ↦ h.elim hy hy'
  · apply differentiableOn_of_weaklyHolomorphicOn hopen
    intro φ
    have h₁ := (vectorHolomorphicOn_weaklyHolomorphic hf.2.2.1 hf.2.2.2.1 φ).mono
      (hdom ▸ inter_subset_left)
    have h₂ := (vectorHolomorphicOn_weaklyHolomorphic hg.2.2.1 hg.2.2.2.1 φ).mono
      (hdom ▸ inter_subset_right)
    simpa [Function.comp_def] using (h₁.const_mul a).fun_add (h₂.const_mul b)
  · obtain ⟨n, r, F, hr, hs, hF, heF⟩ := hf.exists_cleared (hsub hx)
    obtain ⟨m, t, G, ht, htS, hG, heG⟩ := hg.exists_cleared (hsub hx)
    let B := Metric.ball x (min r t)
    have h₁ : B ⊆ Metric.ball x r := Metric.ball_subset_ball (min_le_left _ _)
    have h₂ : B ⊆ Metric.ball x t := Metric.ball_subset_ball (min_le_right _ _)
    refine ⟨n + m, min r t, fun y ↦ (a * (y - x) ^ m) • F y + (b * (y - x) ^ n) • G y,
      lt_min hr ht, fun y hy ↦ hdom ▸ ⟨hs ⟨h₁ hy.1, hy.2⟩, htS ⟨h₂ hy.1, hy.2⟩⟩, ?_, ?_⟩
    · apply differentiableOn_of_weaklyHolomorphicOn Metric.isOpen_ball
      intro φ
      have hp (j : ℕ) (c : ℂ) : DifferentiableOn ℂ (fun y ↦ c * (y - x) ^ j) B :=
        ((differentiableOn_id.sub_const x).pow j).const_mul c
      simpa [Function.comp_def] using
        ((hp m a).fun_mul ((vectorHolomorphicOn_weaklyHolomorphic Metric.isOpen_ball hF φ).mono h₁)).fun_add
          ((hp n b).fun_mul ((vectorHolomorphicOn_weaklyHolomorphic Metric.isOpen_ball hG φ).mono h₂))
    · intro y hy
      simp [heF ⟨h₁ hy.1, hy.2⟩, heG ⟨h₂ hy.1, hy.2⟩, pow_add, smul_add, smul_smul,
        mul_assoc, mul_comm, mul_left_comm]

section MeromorphicClasses

/-- Paper: Definition C.5.3.1, p. 968. The zero function with no exceptional
points represents the zero meromorphic function. -/
theorem isVectorMeromorphicOn_zero (hΩ : IsOpen Ω) :
    IsVectorMeromorphicOn (0 : ℂ → E) Ω ∅ :=
  ⟨empty_subset Ω, Set.subsingleton_empty.isDiscrete, sdiff_empty ▸ hΩ,
    differentiableOn_const 0, fun _ h ↦ h.elim⟩

variable (E) in
/-- Paper: Definition C.5.3.1, p. 968. The meromorphic vector space consists of the
classes in the quotient by equality off a relatively closed discrete set in `Ω`
which have a meromorphic representative. Its operations are induced by pointwise operations. -/
def vectorMeromorphicSpace (hΩ : IsOpen Ω) : Submodule ℂ (Germ (codiscreteWithin Ω) E) :=
  Submodule.ofLinearComb
    {u | ∃ (f : ℂ → E) (D : Set ℂ), IsVectorMeromorphicOn f Ω D ∧ Germ.ofFun f = u}
    ⟨0, 0, ∅, isVectorMeromorphicOn_zero hΩ, rfl⟩
    (by
      rintro _ ⟨f, D, hf, rfl⟩ _ ⟨g, D', hg, rfl⟩ a b
      exact ⟨a • f + b • g, D ∪ D', hf.linearCombination hg a b, rfl⟩)

/-- Paper: Definition C.5.3.1, p. 968. A meromorphic pair determines its class. -/
def IsVectorMeromorphicOn.toClass (hf : IsVectorMeromorphicOn f Ω D) (hΩ : IsOpen Ω) :
    vectorMeromorphicSpace E hΩ :=
  ⟨Germ.ofFun f, f, D, hf, rfl⟩

/-- Paper: Definition C.5.3.1, p. 968. Equality of classes is precisely agreement
on the common domain of the two representatives. -/
theorem IsVectorMeromorphicOn.toClass_eq_iff (hΩ : IsOpen Ω) {g : ℂ → E} {D' : Set ℂ}
    (hf : IsVectorMeromorphicOn f Ω D) (hg : IsVectorMeromorphicOn g Ω D') :
    hf.toClass hΩ = hg.toClass hΩ ↔ EqOn f g (Ω \ (D ∪ D')) := by
  rw [Subtype.ext_iff]
  change (f : Germ (codiscreteWithin Ω) E) = g ↔ _
  rw [Germ.coe_eq, eventuallyEq_codiscreteWithin_iff_forall_eventually_nhdsNE]
  constructor
  · intro h x hx
    have hfx : ContinuousAt f x :=
      hf.2.2.2.1.continuousOn.continuousAt (hf.2.2.1.mem_nhds ⟨hx.1, fun hD ↦ hx.2 (Or.inl hD)⟩)
    have hgx : ContinuousAt g x :=
      hg.2.2.2.1.continuousOn.continuousAt (hg.2.2.1.mem_nhds ⟨hx.1, fun hD ↦ hx.2 (Or.inr hD)⟩)
    have hev : f =ᶠ[𝓝[≠] x] g := by
      filter_upwards [h x hx.1, mem_nhdsWithin_of_mem_nhds (hΩ.mem_nhds hx.1)] with y hy hyΩ
      exact hy hyΩ
    exact tendsto_nhds_unique (hfx.tendsto.mono_left nhdsWithin_le_nhds)
      ((hgx.tendsto.mono_left nhdsWithin_le_nhds).congr' hev.symm)
  · intro heq x hx
    obtain ⟨_, r₁, _, hr₁, hs₁, _, _⟩ := hf.exists_cleared hx
    obtain ⟨_, r₂, _, hr₂, hs₂, _, _⟩ := hg.exists_cleared hx
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x (lt_min hr₁ hr₂)),
      self_mem_nhdsWithin] with y hy hyx _
    have h1 := hs₁ ⟨Metric.ball_subset_ball (min_le_left _ _) hy, hyx⟩
    have h2 := hs₂ ⟨Metric.ball_subset_ball (min_le_right _ _) hy, hyx⟩
    exact heq ⟨h1.1, fun hD ↦ hD.elim h1.2 h2.2⟩

/-- Paper: Definition C.5.3.1, p. 968. The coefficient of a class is obtained from
the Laurent series of a representative at the given point. -/
def vectorMeromorphicCoeff {hΩ : IsOpen Ω} (u : vectorMeromorphicSpace E hΩ)
    (z : Ω) (k : ℤ) : E :=
  let hf := u.property.choose_spec.choose_spec.1
  vectorLaurentCoeff (hf.existsUnique_laurentSeries hΩ z.property).exists k

omit [ContinuousSMul ℂ E] [T2Space E] [PolynormableSpace ℂ E] [QuasiCompleteSpace ℂ E] in
/-- Functions that agree on a punctured neighborhood share the same Laurent series. -/
private theorem HasVectorLaurentSeriesAt.congr_eventuallyEq {g : ℂ → E} {a : ℤ → E}
    (ha : HasVectorLaurentSeriesAt f z a) (hfg : f =ᶠ[𝓝[≠] z] g) :
    HasVectorLaurentSeriesAt g z a := by
  obtain ⟨N, r₁, hr₁, hzero, hconv⟩ := ha
  rw [eventuallyEq_iff_exists_mem] at hfg
  obtain ⟨s, hs, heqs⟩ := hfg
  obtain ⟨r₂, hr₂, hball⟩ := Metric.mem_nhdsWithin_iff.mp hs
  refine ⟨N, min r₁ r₂, lt_min hr₁ hr₂, hzero, fun K hK hKcomp ↦ ?_⟩
  have hK₁ : K ⊆ Metric.ball z r₁ \ {z} := fun w hw ↦
    ⟨Metric.ball_subset_ball (min_le_left _ _) (hK hw).1, (hK hw).2⟩
  have hKg : EqOn f g K := fun w hw ↦
    heqs (hball ⟨Metric.ball_subset_ball (min_le_right _ _) (hK hw).1, (hK hw).2⟩)
  exact (hconv K hK₁ hKcomp).congr_right hKg

/-- Paper: Definition C.5.3.1, p. 968. Every representative gives the same
coefficient at each signed index. -/
theorem IsVectorMeromorphicOn.coeff_toClass (hΩ : IsOpen Ω) (hf : IsVectorMeromorphicOn f Ω D)
    (z : Ω) (k : ℤ) :
    vectorMeromorphicCoeff (hf.toClass hΩ) z k =
      vectorLaurentCoeff (hf.existsUnique_laurentSeries hΩ z.property).exists k := by
  let u := hf.toClass hΩ
  let g := u.property.choose
  let D' := u.property.choose_spec.choose
  have hg : IsVectorMeromorphicOn g Ω D' := u.property.choose_spec.choose_spec.1
  have hgerm : Germ.ofFun g = Germ.ofFun f := u.property.choose_spec.choose_spec.2
  have hev : g =ᶠ[𝓝[≠] (z : ℂ)] f := by
    have hcod : g =ᶠ[codiscreteWithin Ω] f := Germ.coe_eq.mp hgerm
    rw [eventuallyEq_codiscreteWithin_iff_forall_eventually_nhdsNE] at hcod
    filter_upwards [hcod z z.property, mem_nhdsWithin_of_mem_nhds (hΩ.mem_nhds z.property)]
      with w hw hwΩ
    exact hw hwΩ
  obtain ⟨a, ha⟩ := (hf.existsUnique_laurentSeries hΩ z.property).exists
  have hga : HasVectorLaurentSeriesAt g z a := ha.congr_eventuallyEq hev.symm
  change vectorLaurentCoeff (hg.existsUnique_laurentSeries hΩ z.property).exists k =
    vectorLaurentCoeff (hf.existsUnique_laurentSeries hΩ z.property).exists k
  rw [vectorLaurentCoeff_eq hga, vectorLaurentCoeff_eq ha]

/-- Paper: Definition C.5.3.1, p. 968. At an ordinary point the negative coefficients
vanish and the nonnegative coefficients are the Taylor coefficients. -/
theorem IsVectorMeromorphicOn.coeff_of_regular (hΩ : IsOpen Ω)
    (hf : IsVectorMeromorphicOn f Ω D) (z : Ω) (hz : (z : ℂ) ∉ D) (k : ℤ) :
    vectorMeromorphicCoeff (hf.toClass hΩ) z k =
      if k < 0 then 0 else (k.toNat.factorial : ℂ)⁻¹ • (deriv^[k.toNat] f) z := by
  rw [hf.coeff_toClass hΩ z k]
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_ball.mem_iff.mp (hf.2.2.1.mem_nhds ⟨z.property, hz⟩)
  have hweak : WeaklyHolomorphicOn f (Metric.ball (z : ℂ) r) :=
    vectorHolomorphicOn_weaklyHolomorphic Metric.isOpen_ball (hf.2.2.2.1.mono hsub)
  obtain ⟨b, hb⟩ :=
    (weaklyHolomorphicOn_iff_taylor Metric.isOpen_ball (Metric.isConnected_ball hr) f).mp
      hweak z (Metric.mem_ball_self hr)
  have heq : EqOn f (fun w ↦ (w - (z : ℂ)) ^ (0 : ℕ) • f w)
      (Metric.ball (z : ℂ) r \ {(z : ℂ)}) := fun _ _ ↦ by simp
  have ha := hasVectorLaurentSeriesAt_of_taylor hr hb heq
  rw [vectorLaurentCoeff_eq ha]
  split_ifs with h1 h2
  · exfalso; omega
  · have hk : (k + (0 : ℕ)).toNat = k.toNat := by simp
    rw [hk]
    exact vectorTaylorCoeff_eq_deriv Metric.isOpen_ball (Metric.isConnected_ball hr) f
      hweak (Metric.mem_ball_self hr) b hb k.toNat
  · rfl
  · exfalso; omega

/-- Paper: Definition C.5.3.1(1), p. 968. The order is the first exponent with
nonzero coefficient, with value positive infinity for the zero germ. -/
def vectorMeromorphicOrder {hΩ : IsOpen Ω} (u : vectorMeromorphicSpace E hΩ) (z : Ω) :
    WithTop ℤ :=
  open Classical in
  if h : ∃ j, IsLeast {k | vectorMeromorphicCoeff u z k ≠ 0} j then (h.choose : ℤ) else ⊤

/-- Paper: Definition C.5.3.1(1), p. 968. Finite class order agrees with the
least nonzero Laurent exponent of any representative. -/
theorem IsVectorMeromorphicOn.order_toClass_eq_int (hΩ : IsOpen Ω)
    (hf : IsVectorMeromorphicOn f Ω D) (z : Ω) (j : ℤ) :
    vectorMeromorphicOrder (hf.toClass hΩ) z = j ↔ HasVectorMeromorphicOrderAt f z j := by
  classical
  obtain ⟨a, ha⟩ := (hf.existsUnique_laurentSeries hΩ z.property).exists
  have hcoeff (k : ℤ) : vectorMeromorphicCoeff (hf.toClass hΩ) z k = a k := by
    rw [hf.coeff_toClass hΩ z k, vectorLaurentCoeff_eq ha]
  have hleast : IsLeast {k | a k ≠ 0} j ↔ HasVectorMeromorphicOrderAt f z j := by
    constructor
    · rintro ⟨hj, hlb⟩
      exact ⟨a, ha, hj, fun k hk ↦ by_contra fun hk0 ↦ hk.not_ge (hlb hk0)⟩
    · rintro ⟨b, hb, hbj, hbelow⟩
      have hab : b = a := hb.unique ha
      subst hab
      exact ⟨hbj, fun k hk ↦ le_of_not_gt fun hlt ↦ hk (hbelow k hlt)⟩
  rw [← hleast]
  simp only [vectorMeromorphicOrder, hcoeff]
  split_ifs with h
  · rw [WithTop.coe_eq_coe]
    exact ⟨fun heq ↦ heq ▸ h.choose_spec, fun hj ↦ h.choose_spec.unique hj⟩
  · exact ⟨fun htop ↦ (WithTop.top_ne_coe htop).elim, fun hj ↦ (h ⟨j, hj⟩).elim⟩

/-- Paper: Definition C.5.3.1(1), p. 968. Infinite order means the representative
is identically zero on some punctured neighborhood of the point. -/
theorem IsVectorMeromorphicOn.order_toClass_eq_top (hΩ : IsOpen Ω)
    (hf : IsVectorMeromorphicOn f Ω D) (z : Ω) :
    vectorMeromorphicOrder (hf.toClass hΩ) z = ⊤ ↔ f =ᶠ[𝓝[≠] (z : ℂ)] 0 := by
  classical
  obtain ⟨a, ha⟩ := (hf.existsUnique_laurentSeries hΩ z.property).exists
  have hcoeff (k : ℤ) : vectorMeromorphicCoeff (hf.toClass hΩ) z k = a k := by
    rw [hf.coeff_toClass hΩ z k, vectorLaurentCoeff_eq ha]
  have htop_iff : vectorMeromorphicOrder (hf.toClass hΩ) z = ⊤ ↔ ∀ k : ℤ, a k = 0 := by
    simp only [vectorMeromorphicOrder, hcoeff]
    split_ifs with h
    · constructor
      · intro heq; exact (WithTop.coe_ne_top heq).elim
      · intro hall
        exact (h.choose_spec.1 (hall h.choose)).elim
    · constructor
      · intro _ k
        by_contra hk
        have ⟨N, _, _, hzero, _⟩ := ha
        obtain ⟨m, hm, hmin⟩ := Int.exists_least_of_bdd (P := fun j ↦ a j ≠ 0)
          ⟨N, fun j hj ↦ le_of_not_gt fun hlt ↦ hj (hzero j hlt)⟩ ⟨k, hk⟩
        exact h ⟨m, hm, fun j hj ↦ hmin j hj⟩
      · intro _; rfl
  rw [htop_iff]
  constructor
  · intro hall
    have ⟨N, r, hr, _, hconv⟩ := ha
    refine Filter.eventually_of_mem (inter_mem
      (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (z : ℂ) hr)) self_mem_nhdsWithin) ?_
    intro w hw
    have hpt := (hconv {w} (singleton_subset_iff.mpr hw) isCompact_singleton).tendsto_at
      (mem_singleton w)
    have hzero_sum : (fun n : ℕ ↦ ∑ j ∈ Finset.range n,
        (w - (z : ℂ)) ^ (N + (j : ℤ)) • a (N + (j : ℤ))) = fun _ ↦ 0 := by
      ext n; simp [hall]
    rw [hzero_sum] at hpt
    exact tendsto_nhds_unique hpt tendsto_const_nhds
  · intro hzero
    have h0 : HasVectorLaurentSeriesAt (0 : ℂ → E) z (fun _ ↦ 0) := by
      refine ⟨0, 1, one_pos, fun _ _ ↦ rfl, fun K _ _ ↦ ?_⟩
      intro u hu
      filter_upwards with _ _ _
      simp only [smul_zero, Finset.sum_const_zero, Pi.zero_apply]
      exact @refl_mem_uniformity E (IsTopologicalAddGroup.rightUniformSpace E) _ _ hu
    have hfa : HasVectorLaurentSeriesAt f z (fun _ ↦ 0) := h0.congr_eventuallyEq hzero.symm
    intro k
    exact congrFun (ha.unique hfa) k

/-- Paper: Definition C.5.3.1, p. 968. At a point of finite order the germ cleared
by the opposite power has a holomorphic extension with the leading coefficient as its value. -/
theorem IsVectorMeromorphicOn.regularize_finite_order (hΩ : IsOpen Ω)
    (hf : IsVectorMeromorphicOn f Ω D) (z : Ω) {j : ℤ}
    (hj : vectorMeromorphicOrder (hf.toClass hΩ) z = j) :
    ∃ (r : ℝ) (g : ℂ → E), 0 < r ∧ VectorHolomorphicOn g (Metric.ball (z : ℂ) r) ∧
      EqOn g (fun w ↦ (w - (z : ℂ)) ^ (-j) • f w) (Metric.ball (z : ℂ) r \ {(z : ℂ)}) ∧
      g z = vectorMeromorphicCoeff (hf.toClass hΩ) z j ∧ g z ≠ 0 := by
  classical
  obtain ⟨a, ha, haj, hbelow⟩ := (hf.order_toClass_eq_int hΩ z j).mp hj
  obtain ⟨r, hr, hg⟩ := ha.exists_holomorphic_mul_zpow hbelow
  refine ⟨r, fun w ↦ if w = (z : ℂ) then a j else (w - (z : ℂ)) ^ (-j) • f w, hr, hg,
    fun w hw ↦ ite_eq_right hw.2, ?_, ?_⟩
  · dsimp only
    rw [ite_eq_left rfl, hf.coeff_toClass hΩ z j, vectorLaurentCoeff_eq ha]
  · dsimp only
    rwa [ite_eq_left rfl]

/-- Paper: Definition C.5.3.1(2), p. 968. The actual poles of a class are the
points of its domain with strictly negative order. -/
def vectorMeromorphicPoles {hΩ : IsOpen Ω} (u : vectorMeromorphicSpace E hΩ) : Set ℂ :=
  {w | ∃ hw : w ∈ Ω, vectorMeromorphicOrder u ⟨w, hw⟩ < 0}

/-- Paper: Definition C.5.3.1, p. 968. The constant Laurent coefficient supplies
the value at every regular point, including removable omissions.
Deviation: The ambient function also takes the constant Laurent coefficient at a pole
and is zero outside the domain. Its restriction to the pole-free domain represents the class. -/
def vectorMeromorphicValue {hΩ : IsOpen Ω} (u : vectorMeromorphicSpace E hΩ) (w : ℂ) : E :=
  open Classical in
  if hw : w ∈ Ω then vectorMeromorphicCoeff u ⟨w, hw⟩ 0 else 0

/-- Paper: Definition C.5.3.1, p. 968. Filling removable omissions gives a
representative defined on precisely the complement of the actual poles. Its restriction
there is unique by the common-domain criterion. -/
theorem vectorMeromorphicValue_represents {hΩ : IsOpen Ω} (u : vectorMeromorphicSpace E hΩ) :
    ∃ h : IsVectorMeromorphicOn (vectorMeromorphicValue u) Ω (vectorMeromorphicPoles u),
      h.toClass hΩ = u := by
  classical
  rcases u with ⟨_, f, D, hf, rfl⟩
  let u : vectorMeromorphicSpace E hΩ := hf.toClass hΩ
  let P : Set ℂ := vectorMeromorphicPoles u
  have hP_eq : P = D ∩ {w | IsVectorPoleAt f w} := by
    ext w
    simp only [P, vectorMeromorphicPoles, mem_ofPred_eq, mem_inter_iff]
    constructor
    · rintro ⟨hwΩ, hlt⟩
      have hpole : IsVectorPoleAt f w := by
        cases hord : vectorMeromorphicOrder u ⟨w, hwΩ⟩ with
        | top => rw [hord] at hlt; exact (not_top_lt hlt).elim
        | coe j =>
          rw [hord, ← WithTop.coe_zero, WithTop.coe_lt_coe] at hlt
          exact ⟨j, hlt, (hf.order_toClass_eq_int hΩ ⟨w, hwΩ⟩ j).mp hord⟩
      have hwD : w ∈ D := by
        by_contra hnD
        obtain ⟨j, hj, a, ha, haj, _⟩ := hpole
        have hcoeff := hf.coeff_of_regular hΩ ⟨w, hwΩ⟩ hnD j
        rw [hf.coeff_toClass hΩ ⟨w, hwΩ⟩ j, vectorLaurentCoeff_eq ha, ite_eq_left hj] at hcoeff
        exact haj hcoeff
      exact ⟨hwD, hpole⟩
    · rintro ⟨hwD, j, hj, hord⟩
      refine ⟨hf.1 hwD, ?_⟩
      rw [(hf.order_toClass_eq_int hΩ ⟨w, hf.1 hwD⟩ j).mpr hord, ← WithTop.coe_zero,
        WithTop.coe_lt_coe]
      exact hj
  have hPD : P ⊆ D := by rw [hP_eq]; exact inter_subset_left
  obtain ⟨hU, g, hgf, hg⟩ := hf.exists_holomorphic_representative hΩ
  have hU_eq : Ω \ P = Ω \ (D ∩ {w | IsVectorPoleAt f w}) := by rw [hP_eq]
  have hval_eq_g : EqOn (vectorMeromorphicValue u) g (Ω \ P) := by
    intro w hw
    have hwU : w ∈ Ω \ (D ∩ {w | IsVectorPoleAt f w}) := hU_eq ▸ hw
    obtain ⟨r₁, hr₁, hball₁⟩ := Metric.nhds_basis_ball.mem_iff.mp (hU.mem_nhds hwU)
    have hweak : WeaklyHolomorphicOn g (Metric.ball w r₁) :=
      vectorHolomorphicOn_weaklyHolomorphic Metric.isOpen_ball (hg.mono hball₁)
    obtain ⟨b, hb⟩ :=
      (weaklyHolomorphicOn_iff_taylor Metric.isOpen_ball (Metric.isConnected_ball hr₁) g).mp
        hweak w (Metric.mem_ball_self hr₁)
    have hb0 : b 0 = g w := by
      simpa using vectorTaylorCoeff_eq_deriv Metric.isOpen_ball (Metric.isConnected_ball hr₁) g
        hweak (Metric.mem_ball_self hr₁) b hb 0
    have hga := hasVectorLaurentSeriesAt_of_taylor hr₁ hb
      (n := 0) (fun x _ ↦ by simp : EqOn g (fun x ↦ (x - w) ^ (0 : ℕ) • g x) (Metric.ball w r₁ \ {w}))
    obtain ⟨_, r₂, _, hr₂, hsub₂, _, _⟩ := hf.exists_cleared hw.1
    have hev : g =ᶠ[𝓝[≠] w] f := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds w hr₂),
        self_mem_nhdsWithin] with x hx hxw
      exact hgf (hsub₂ ⟨hx, hxw⟩)
    have hfa := hga.congr_eventuallyEq hev
    simp only [vectorMeromorphicValue, dite_eq_left hw.1]
    rw [hf.coeff_toClass hΩ ⟨w, hw.1⟩ 0, vectorLaurentCoeff_eq hfa]
    simpa using hb0
  have hval_eq_f : EqOn (vectorMeromorphicValue u) f (Ω \ D) := fun w hw ↦
    (hval_eq_g ⟨hw.1, fun hP ↦ hw.2 (hPD hP)⟩).trans (hgf hw)
  have hmer : IsVectorMeromorphicOn (vectorMeromorphicValue u) Ω P := by
    refine ⟨hPD.trans hf.1, hf.2.1.mono hPD, hU_eq.symm ▸ hU,
      (hU_eq.symm ▸ hg).congr hval_eq_g, fun w hw ↦ ?_⟩
    obtain ⟨n, r, h, hr, hsub, hh, heq⟩ := hf.2.2.2.2 w (hPD hw)
    refine ⟨n, r, h, hr, hsub.trans (sdiff_subset_sdiff Subset.rfl hPD), hh, fun x hx ↦ ?_⟩
    rw [heq hx]
    dsimp only
    rw [hval_eq_f (hsub hx)]
  refine ⟨hmer, (hmer.toClass_eq_iff hΩ hf).mpr ?_⟩
  intro w hw
  exact hval_eq_f ⟨hw.1, fun hwD ↦ hw.2 (Or.inr hwD)⟩

/-- Paper: Lemma C.5.3.3(1), p. 970. Adding Laurent series on a common punctured disc
and scaling their coefficients gives linearity of coefficient extraction.
Deviation: The numbered linearity statement singles out index minus one. The same
coefficient calculation at every index defines the pole-bound subspaces below. -/
theorem vectorMeromorphicCoeff_isLinear {hΩ : IsOpen Ω} (z : Ω) (k : ℤ) :
    IsLinearMap ℂ (fun u : vectorMeromorphicSpace E hΩ ↦ vectorMeromorphicCoeff u z k) := by
  have hlin (u v : vectorMeromorphicSpace E hΩ) (a b : ℂ) :
      vectorMeromorphicCoeff (a • u + b • v) z k =
        a • vectorMeromorphicCoeff u z k + b • vectorMeromorphicCoeff v z k := by
    rcases u with ⟨_, f, D, hf, rfl⟩
    rcases v with ⟨_, g, D', hg, rfl⟩
    have h := hf.linearCombination hg a b
    have hcls : a • hf.toClass hΩ + b • hg.toClass hΩ = h.toClass hΩ := Subtype.ext rfl
    change vectorMeromorphicCoeff (a • hf.toClass hΩ + b • hg.toClass hΩ) z k =
      a • vectorMeromorphicCoeff (hf.toClass hΩ) z k + b • vectorMeromorphicCoeff (hg.toClass hΩ) z k
    rw [hcls, h.coeff_toClass, hf.coeff_toClass, hg.coeff_toClass]
    let := polynormableSpace_separatingDual ℂ E
    apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
    intro φ
    have hev {f₀ : ℂ → E} {D₀ : Set ℂ} (hf₀ : IsVectorMeromorphicOn f₀ Ω D₀) :
        ∀ᶠ R in 𝓝[>] (0 : ℝ),
          CircleIntegrable (fun w ↦ (w - (z : ℂ)) ^ (-k - 1) * φ (f₀ w)) (z : ℂ) R ∧
          circleIntegral (fun w ↦ (w - (z : ℂ)) ^ (-k - 1) * φ (f₀ w)) (z : ℂ) R =
            (2 * (Real.pi : ℂ) * Complex.I) *
              φ (vectorLaurentCoeff (hf₀.existsUnique_laurentSeries hΩ z.property).exists k) := by
      let hL := (hf₀.existsUnique_laurentSeries hΩ z.property).exists
      obtain ⟨N, r, hr, hzero, hconv⟩ := hL.choose_spec
      obtain ⟨_, t, _, ht, hpunct, _, _⟩ := hf₀.exists_cleared z.property
      filter_upwards [Ioo_mem_nhdsGT (lt_min hr ht)] with R hR
      have hne : ∀ w ∈ Metric.sphere (z : ℂ) R, w - (z : ℂ) ≠ 0 := fun w hw ↦
        sub_ne_zero.mpr (Metric.ne_of_mem_sphere hw hR.1.ne')
      have hcont : ContinuousOn (fun w ↦ (w - (z : ℂ)) ^ (-k - 1) * φ (f₀ w))
          (Metric.sphere (z : ℂ) R) :=
        (continuousOn_zpow_sub hne).mul
          ((φ.continuous.comp_continuousOn hf₀.2.2.2.1.continuousOn).mono fun w hw ↦
            hpunct ⟨Metric.mem_ball.mpr ((Metric.mem_sphere.mp hw).trans_lt (lt_min_iff.mp hR.2).2),
              Metric.ne_of_mem_sphere hw hR.1.ne'⟩)
      refine ⟨hcont.circleIntegrable hR.1.le, ?_⟩
      simpa [vectorLaurentCoeff, hL] using
        HasVectorLaurentSeriesAt.circleIntegral_coeff hR.1 (lt_min_iff.mp hR.2).1 hzero hconv φ k
    obtain ⟨R, ⟨hfi, hfr⟩, ⟨hgi, hgr⟩, _, hcr⟩ :=
      ((hev hf).and ((hev hg).and (hev h))).exists
    have he : (fun w ↦ (w - (z : ℂ)) ^ (-k - 1) * φ ((a • f + b • g) w)) =
        fun w ↦ a • ((w - (z : ℂ)) ^ (-k - 1) * φ (f w)) +
          b • ((w - (z : ℂ)) ^ (-k - 1) * φ (g w)) := by
      ext w
      simp [map_add, map_smul, smul_eq_mul]
      ring
    have hadd := circleIntegral.integral_add (hfi.const_smul (a := a)) (hgi.const_smul (a := b))
    simp only [Pi.smul_apply] at hadd
    rw [he, hadd, circleIntegral.integral_smul, circleIntegral.integral_smul, hfr, hgr] at hcr
    have hc : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
    apply mul_left_cancel₀ hc
    rw [← hcr, map_add, map_smul, map_smul]
    simp only [smul_eq_mul]
    ring
  refine ⟨fun u v ↦ ?_, fun c u ↦ ?_⟩
  · simpa using hlin u v 1 1
  · simpa using hlin u 0 c 0

/-- Paper: Lemma C.5.3.3(1), p. 970. The signed Laurent coefficient as a complex-linear
map on meromorphic classes. At index minus one it is the residue map (C.5.3.6). -/
def vectorMeromorphicCoeffLinearMap (hΩ : IsOpen Ω) (z : Ω) (k : ℤ) :
    vectorMeromorphicSpace E hΩ →ₗ[ℂ] E :=
  (vectorMeromorphicCoeff_isLinear z k).mk' _

/-- Paper: Lemma C.5.3.3(2–3), p. 970. Classes whose poles at the points of `A`
have order at most the given bound form a subspace. It is cut out by vanishing
of the Laurent coefficients below the negative bound. -/
def vectorPoleBoundSubmodule (hΩ : IsOpen Ω) (A : Set Ω) (bound : Ω → ℕ) :
    Submodule ℂ (vectorMeromorphicSpace E hΩ) :=
  ⨅ z : A, ⨅ j : {j : ℤ // j < -(bound z.val : ℤ)},
    (vectorMeromorphicCoeffLinearMap (E := E) hΩ z.val j.val).ker

/-- Paper: Lemma C.5.3.3(2–3), p. 970. The bound on the pole order allows regular
points and the zero germ. A zero bound requires regularity. -/
theorem mem_vectorPoleBoundSubmodule_iff (hΩ : IsOpen Ω) (A : Set Ω) (bound : Ω → ℕ)
    (u : vectorMeromorphicSpace E hΩ) :
    u ∈ vectorPoleBoundSubmodule hΩ A bound ↔
      ∀ z ∈ A, ((-(bound z : ℤ) : ℤ) : WithTop ℤ) ≤ vectorMeromorphicOrder u z := by
  classical
  simp only [vectorPoleBoundSubmodule, Submodule.mem_iInf, LinearMap.mem_ker]
  constructor
  · intro hmem w hw
    have hvan : ∀ j : ℤ, j < -(bound w : ℤ) → vectorMeromorphicCoeff u w j = 0 :=
      fun j hj ↦ hmem ⟨w, hw⟩ ⟨j, hj⟩
    simp only [vectorMeromorphicOrder]
    split_ifs with h
    · rw [WithTop.coe_le_coe]
      by_contra hlt
      exact h.choose_spec.1 (hvan h.choose (lt_of_not_ge hlt))
    · exact le_top
  · rintro hmem ⟨w, hw⟩ ⟨j, hj⟩
    change vectorMeromorphicCoeff u w j = 0
    have hord := hmem w hw
    simp only [vectorMeromorphicOrder] at hord ⊢
    split_ifs at hord with h
    · rw [WithTop.coe_le_coe] at hord
      by_contra hne
      exact (hj.trans_le hord).not_ge (h.choose_spec.2 hne)
    · by_contra hne
      rcases u with ⟨_, f, D, hf, rfl⟩
      obtain ⟨a, ha⟩ := (hf.existsUnique_laurentSeries hΩ w.property).exists
      have ⟨N, _, _, hzero, _⟩ := ha
      have hcoeff (k : ℤ) : vectorMeromorphicCoeff (hf.toClass hΩ) w k = a k := by
        rw [hf.coeff_toClass hΩ w k, vectorLaurentCoeff_eq ha]
      obtain ⟨m, hm, hmin⟩ := Int.exists_least_of_bdd
        (P := fun k ↦ vectorMeromorphicCoeff (hf.toClass hΩ) w k ≠ 0)
        ⟨N, fun k hk ↦ le_of_not_gt fun hlt ↦ hk ((hcoeff k).trans (hzero k hlt))⟩ ⟨j, hne⟩
      exact h ⟨m, hm, hmin⟩

end MeromorphicClasses

/-- Paper: Lemma C.5.3.2, p. 969. On a filled contour in the domain enclosing only
the designated possible pole, integration of the Cauchy kernel against the extended
representative gives the corresponding Laurent coefficient. -/
theorem hasPettisIntegral_laurentCoeff (hΩ : IsOpen Ω) (hconn : IsConnected Ω)
    (hf : IsVectorMeromorphicOn f Ω D) (γ : PositiveSimpleContour)
    (htrace : γ.val.trace ⊆ Ω) (hinterior : γ.interior ⊆ Ω) (hz : z ∈ γ.interior)
    (havoid : ∀ w ∈ γ.val.trace, ¬ IsVectorPoleAt f w)
    (honly : ∀ w ∈ γ.interior, IsVectorPoleAt f w → w = z) (k : ℤ) :
    ∃ g : ℂ → E, EqOn g f (Ω \ D) ∧
      VectorHolomorphicOn g (Ω \ {w | IsVectorPoleAt f w}) ∧
      HasPettisIntegral (.complex γ.val.measure) (fun w ↦ ((w - z) ^ (k + 1))⁻¹ • g w)
        ((2 * (Real.pi : ℂ) * Complex.I) •
          vectorLaurentCoeff (hf.existsUnique_laurentSeries hΩ (hinterior hz)).exists k) := by
  classical
  clear hconn
  let U := Ω \ (D ∩ {w | IsVectorPoleAt f w})
  obtain ⟨hU, g, hgf, hg⟩ : IsOpen U ∧ ∃ g, EqOn g f (Ω \ D) ∧ VectorHolomorphicOn g U :=
    hf.exists_holomorphic_representative hΩ
  refine ⟨g, hgf, hg.mono (fun w hw ↦ ⟨hw.1, fun hp ↦ hw.2 hp.2⟩), ?_⟩
  have htraceU : γ.val.trace ⊆ U := fun w hw ↦ ⟨htrace hw, fun hp ↦ havoid w hw hp.2⟩
  obtain ⟨n, r, h, hr, hpunct, hh, hclear⟩ := hf.exists_cleared (hinterior hz)
  let V := U ∪ Metric.ball z r
  have hV : IsOpen V := hU.union Metric.isOpen_ball
  have htr : γ.val.trace ⊆ V := htraceU.trans subset_union_left
  have hint : γ.interior ⊆ V := by
    intro w hw
    rcases eq_or_ne w z with rfl | hwz
    · exact Or.inr (Metric.mem_ball_self hr)
    · exact Or.inl ⟨hinterior hw, fun hp ↦ hwz (honly w hw hp.2)⟩
  let a := (hf.existsUnique_laurentSeries hΩ (hinterior hz)).exists.choose
  have ha : HasVectorLaurentSeriesAt f z a := Classical.choose_spec
    (hf.existsUnique_laurentSeries hΩ (hinterior hz)).exists
  let m := n + k.natAbs
  let j := (k + (m : ℤ)).toNat
  have hj : (j : ℤ) - (m : ℤ) = k := by dsimp [j, m]; omega
  let μ := PettisMeasure.complex γ.val.measure
  let c : ℂ := 2 * (Real.pi : ℂ) * Complex.I
  have hscalar (φ : StrongDual ℂ E) :
      Integrable (fun w ↦ ((w - z) ^ (k + 1))⁻¹ * φ (g w)) μ.variation ∧
      μ.scalarIntegral (fun w ↦ ((w - z) ^ (k + 1))⁻¹ * φ (g w)) = c * φ (a k) := by
    -- The extra power ensures the shifted exponent is a natural number for every `k`.
    let q (w : ℂ) := (w - z) ^ k.natAbs * φ (h w)
    let p (w : ℂ) := (w - z) ^ m * φ (g w)
    let Q := update p z (q z)
    have hQq : EqOn Q q (Metric.ball z r) := by
      intro w hw
      rcases eq_or_ne w z with rfl | hwz
      · exact update_self _ _ _
      · have hw' : w ∈ Metric.ball z r \ {z} := ⟨hw, hwz⟩
        rw [show Q w = p w from update_of_ne hwz _ _]
        simp [p, q, m, pow_add, hclear hw', hgf (hpunct hw'), smul_eq_mul, mul_assoc, mul_left_comm]
    have hdiff (f₀ : ℂ → E) {S : Set ℂ} (hS : IsOpen S) (hf₀ : VectorHolomorphicOn f₀ S)
        (l : ℕ) : DifferentiableOn ℂ (fun w ↦ (w - z) ^ l * φ (f₀ w)) S := by
      apply ((differentiableOn_id.sub_const z).pow l).mul
      intro w hw
      exact (VectorHolomorphicOn.hasDerivAt_comp hf₀ hS φ ⟨w, hw⟩).differentiableAt.differentiableWithinAt
    have hQball : DifferentiableOn ℂ Q (Metric.ball z r) :=
      (hdiff h Metric.isOpen_ball hh _).congr hQq
    have hQV : DifferentiableOn ℂ Q V := by
      intro w hw
      by_cases hwball : w ∈ Metric.ball z r
      · exact (hQball.differentiableAt (Metric.isOpen_ball.mem_nhds hwball)).differentiableWithinAt
      · have hwU : w ∈ U := hw.resolve_right hwball
        have hwz : w ≠ z := fun he ↦ hwball (he ▸ Metric.mem_ball_self hr)
        apply DifferentiableAt.differentiableWithinAt
        apply ((hdiff g hU hg m).differentiableAt (hU.mem_nhds hwU)).congr_of_eventuallyEq
        filter_upwards [isOpen_ne.mem_nhds hwz] with u hu
        exact update_of_ne hu _ _
    have hcoeff := ha.coeff_eq_derivative_of_cleared φ m j hr hQball (by
      intro w hw
      simp only [Q, update_of_ne (show w ≠ z from hw.2), p, hgf (hpunct hw)])
    rw [hj] at hcoeff
    have hker : (fun w ↦ ((w - z) ^ (j + 1))⁻¹ * Q w) =ᵐ[γ.val.measure.variation]
        fun w ↦ ((w - z) ^ (k + 1))⁻¹ * φ (g w) := by
      filter_upwards [γ.val.ae_mem_trace] with w hw
      have hwz := ne_of_mem_of_not_mem hw hz.1
      rw [show Q w = p w from update_of_ne hwz _ _]
      dsimp only [p]
      rw [← mul_assoc, laurentKernel_mul_pow (sub_ne_zero.mpr hwz), hj, ← zpow_neg]
      congr 2
      omega
    obtain ⟨hi, heq⟩ := γ.scalarIntegral_cauchy_derivative hV htr hint hQV hz j
    refine ⟨hi.congr hker, ?_⟩
    have hcongr : μ.scalarIntegral (fun w ↦ ((w - z) ^ (j + 1))⁻¹ * Q w) =
        μ.scalarIntegral (fun w ↦ ((w - z) ^ (k + 1))⁻¹ * φ (g w)) :=
      VectorMeasure.integral_congr_ae hker
    rw [← hcongr, heq, hcoeff]
    simp only [c, div_eq_mul_inv]
    ring
  refine ⟨fun φ ↦ ?_, LinearMap.ext fun φ ↦ ?_⟩
  · simpa only [map_smul, smul_eq_mul, Function.comp_apply] using (hscalar φ).1
  · change φ (c • a k) = μ.scalarIntegral (fun w ↦ φ (((w - z) ^ (k + 1))⁻¹ • g w))
    simpa only [map_smul, smul_eq_mul] using (hscalar φ).2.symm

/-- Paper: Lemma C.5.3.2, p. 969. The coefficient integral on meromorphic classes
uses their unique holomorphic values on the pole-free trace. -/
theorem hasPettisIntegral_vectorMeromorphicCoeff (hΩ : IsOpen Ω) (hconn : IsConnected Ω)
    (u : vectorMeromorphicSpace E hΩ) (γ : PositiveSimpleContour)
    (htrace : γ.val.trace ⊆ Ω) (hint : γ.interior ⊆ Ω) (z : Ω) (hz : (z : ℂ) ∈ γ.interior)
    (havoid : Disjoint γ.val.trace (vectorMeromorphicPoles u))
    (honly : γ.interior ∩ vectorMeromorphicPoles u ⊆ {(z : ℂ)}) (k : ℤ) :
    HasPettisIntegral (.complex γ.val.measure)
      (fun w ↦ ((w - (z : ℂ)) ^ (k + 1))⁻¹ • vectorMeromorphicValue u w)
      ((2 * (Real.pi : ℂ) * Complex.I) • vectorMeromorphicCoeff u z k) := by
  obtain ⟨hmer, hclass⟩ := vectorMeromorphicValue_represents u
  have hpole_iff {w : ℂ} (hw : w ∈ Ω) :
      IsVectorPoleAt (vectorMeromorphicValue u) w ↔ w ∈ vectorMeromorphicPoles u := by
    constructor
    · rintro ⟨j, hj, hord⟩
      refine ⟨hw, ?_⟩
      have h1 := (hmer.order_toClass_eq_int hΩ ⟨w, hw⟩ j).mpr hord
      rw [hclass] at h1
      rw [h1, ← WithTop.coe_zero, WithTop.coe_lt_coe]
      exact hj
    · rintro ⟨_, hlt⟩
      cases hord : vectorMeromorphicOrder u ⟨w, hw⟩ with
      | top => rw [hord] at hlt; exact (not_top_lt hlt).elim
      | coe j =>
        rw [hord, ← WithTop.coe_zero, WithTop.coe_lt_coe] at hlt
        rw [← hclass] at hord
        exact ⟨j, hlt, (hmer.order_toClass_eq_int hΩ ⟨w, hw⟩ j).mp hord⟩
  obtain ⟨g, hgf, _, hpi⟩ := hasPettisIntegral_laurentCoeff hΩ hconn hmer γ htrace hint hz
    (fun w hw hp ↦ havoid.notMem_of_mem_left hw ((hpole_iff (htrace hw)).mp hp))
    (fun w hw hp ↦ mem_singleton_iff.mp (honly ⟨hw, (hpole_iff (hint hw)).mp hp⟩)) k
  have hcoeff : vectorLaurentCoeff (hmer.existsUnique_laurentSeries hΩ (hint hz)).exists k =
      vectorMeromorphicCoeff u z k :=
    (hmer.coeff_toClass hΩ z k).symm.trans (congrArg (fun v ↦ vectorMeromorphicCoeff v z k) hclass)
  rw [hcoeff] at hpi
  refine ⟨fun φ ↦ ?_, LinearMap.ext fun φ ↦ ?_⟩
  · refine (hpi.1 φ).congr ?_
    filter_upwards [γ.val.ae_mem_trace] with w hw
    rw [hgf ⟨htrace hw, havoid.notMem_of_mem_left hw⟩]
  · have h2 := congrArg (fun L : PettisWeakCompletion E ↦
        (show Module.Dual ℂ (StrongDual ℂ E) from L) φ) hpi.2
    change φ ((2 * (Real.pi : ℂ) * Complex.I) • vectorMeromorphicCoeff u z k) =
      (PettisMeasure.complex γ.val.measure).scalarIntegral
        (fun w ↦ φ (((w - (z : ℂ)) ^ (k + 1))⁻¹ • vectorMeromorphicValue u w))
    refine h2.trans (VectorMeasure.integral_congr_ae ?_)
    filter_upwards [γ.val.ae_mem_trace] with w hw
    rw [hgf ⟨htrace hw, havoid.notMem_of_mem_left hw⟩]

/-- Paper: (C.5.3.5), p. 970. The residue is the coefficient of exponent minus one. -/
def vectorResidue (h : ∃ a : ℤ → E, HasVectorLaurentSeriesAt f z a) : E :=
  vectorLaurentCoeff h (-1)

/-- Paper: (C.5.3.5), p. 970. The residue of the reciprocal at zero is one.
Deviation: This is a sanity check for the residue operation. -/
theorem vectorResidue_inv
    (h : ∃ a : ℤ → ℂ, HasVectorLaurentSeriesAt (fun w : ℂ ↦ w⁻¹) 0 a) :
    vectorResidue h = 1 := by
  have : @QuasiCompleteSpace ℂ ℂ _ (IsTopologicalAddGroup.rightUniformSpace ℂ) _ _ := by
    convert (inferInstance : @QuasiCompleteSpace ℂ ℂ _ PseudoMetricSpace.toUniformSpace _ _)
    exact IsUniformAddGroup.rightUniformSpace_eq
  exact (vectorLaurentCoeff_eq vectorMeromorphic_inv.2.1 h (-1)).trans (by simp)

/-- All sufficiently small circles recover the residue and lie in the regular domain. -/
private theorem IsVectorMeromorphicOn.eventually_circleIntegral_residue (hf : IsVectorMeromorphicOn f Ω D)
    (hΩ : IsOpen Ω) (hz : z ∈ Ω) (φ : StrongDual ℂ E) :
    ∀ᶠ R in 𝓝[>] (0 : ℝ), CircleIntegrable (φ ∘ f) z R ∧
      circleIntegral (φ ∘ f) z R = (2 * (Real.pi : ℂ) * Complex.I) *
        φ (vectorResidue (hf.existsUnique_laurentSeries hΩ hz).exists) := by
  let h := (hf.existsUnique_laurentSeries hΩ hz).exists
  obtain ⟨N, r, hr, hzero, hconv⟩ := h.choose_spec
  obtain ⟨_, t, _, ht, hpunct, _, _⟩ := hf.exists_cleared hz
  filter_upwards [Ioo_mem_nhdsGT (lt_min hr ht)] with R hR
  refine ⟨ContinuousOn.circleIntegrable hR.1.le
    ((φ.continuous.comp_continuousOn hf.2.2.2.1.continuousOn).mono fun y hy ↦
      hpunct ⟨Metric.mem_ball.mpr ((Metric.mem_sphere.mp hy).trans_lt (lt_min_iff.mp hR.2).2),
        Metric.ne_of_mem_sphere hy hR.1.ne'⟩), ?_⟩
  simpa [vectorResidue, vectorLaurentCoeff, h, Function.comp_def] using
    HasVectorLaurentSeriesAt.circleIntegral_coeff hR.1 (lt_min_iff.mp hR.2).1 hzero hconv φ (-1)

/-- Paper: (C.5.3.5), p. 970. A holomorphic change of coordinate preserves the
residue of the differential when its coefficient is multiplied by the coordinate derivative. -/
theorem vectorResidue_change_coord {ψ : ℂ → ℂ} (hψ : AnalyticAt ℂ ψ z) (hd : deriv ψ z ≠ 0)
    (h : ∃ a : ℤ → E, HasVectorLaurentSeriesAt f (ψ z) a) :
    ∃ h' : ∃ b : ℤ → E,
        HasVectorLaurentSeriesAt (fun w ↦ deriv ψ w • f (ψ w)) z b,
      vectorResidue h' = vectorResidue h := by
  classical
  let a := h.choose
  have ha : HasVectorLaurentSeriesAt f (ψ z) a := h.choose_spec
  have ⟨N, r, hr, hzero, hconv⟩ := ha
  let n : ℕ := (-N).toNat
  have hbelow : ∀ k < -(n : ℤ), a k = 0 := fun k hk ↦ hzero k (by dsimp [n] at hk; omega)
  obtain ⟨r₁, hr₁, hg⟩ := ha.exists_holomorphic_mul_zpow hbelow
  let g (y : ℂ) : E := if y = ψ z then a (-(n : ℤ)) else (y - ψ z) ^ (-(-(n : ℤ))) • f y
  have hg_hol : VectorHolomorphicOn g (Metric.ball (ψ z) r₁) := hg
  obtain ⟨s₀, hs₀, hψ_an⟩ := Metric.mem_nhds_iff.mp hψ.eventually_analyticAt
  have hψ_diff : DifferentiableOn ℂ ψ (Metric.ball z s₀) :=
    fun w hw ↦ (hψ_an hw).differentiableAt.differentiableWithinAt
  let q := dslope ψ z
  have hq_diff : DifferentiableOn ℂ q (Metric.ball z s₀) :=
    (Complex.differentiableOn_dslope (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hs₀))).mpr hψ_diff
  have hqz : q z = deriv ψ z := dslope_same ψ z
  have hq_cont : ContinuousAt q z :=
    hq_diff.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hs₀))
  have hψ_cont : ContinuousAt ψ z := hψ.continuousAt
  have hq_ne_ev : ∀ᶠ w in 𝓝 z, q w ≠ 0 :=
    hq_cont.eventually_ne (hqz.symm ▸ hd)
  have hψ_mem_ev : ∀ᶠ w in 𝓝 z, ψ w ∈ Metric.ball (ψ z) (min r r₁) :=
    hψ_cont.eventually (Metric.ball_mem_nhds (ψ z) (lt_min hr hr₁))
  obtain ⟨s, hs, hs_prop⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (Metric.ball_mem_nhds z hs₀) (hq_ne_ev.and hψ_mem_ev))
  have hq_ne {w : ℂ} (hw : w ∈ Metric.ball z s) : q w ≠ 0 := (hs_prop hw).2.1
  have hψ_ball {w : ℂ} (hw : w ∈ Metric.ball z s) : ψ w ∈ Metric.ball (ψ z) r₁ :=
    Metric.ball_subset_ball (min_le_right _ _) (hs_prop hw).2.2
  have hψ_sub (w : ℂ) : (w - z) * q w = ψ w - ψ z := by
    simpa [q, smul_eq_mul] using sub_smul_dslope ψ z w
  have hψ_ne {w : ℂ} (hw : w ∈ Metric.ball z s) (hwz : w ≠ z) : ψ w ≠ ψ z := by
    intro heq
    have hmul : (w - z) * q w = 0 := (hψ_sub w).trans (sub_eq_zero.mpr heq)
    exact (mul_ne_zero (sub_ne_zero.mpr hwz) (hq_ne hw)) hmul
  let H (w : ℂ) : E := (deriv ψ w / (q w) ^ n) • g (ψ w)
  have hH_weak : WeaklyHolomorphicOn H (Metric.ball z s) := by
    intro φ
    have hdψ : DifferentiableOn ℂ (deriv ψ) (Metric.ball z s) :=
      (hψ_diff.deriv Metric.isOpen_ball).mono (fun w hw ↦ (hs_prop hw).1)
    have hq_s : DifferentiableOn ℂ q (Metric.ball z s) :=
      hq_diff.mono (fun w hw ↦ (hs_prop hw).1)
    have hquot : DifferentiableOn ℂ (fun w ↦ deriv ψ w / (q w) ^ n) (Metric.ball z s) :=
      hdψ.div (hq_s.pow n) (fun w hw ↦ pow_ne_zero n (hq_ne hw))
    have hcomp : DifferentiableOn ℂ (fun w ↦ φ (g (ψ w))) (Metric.ball z s) :=
      (vectorHolomorphicOn_weaklyHolomorphic Metric.isOpen_ball hg_hol φ).comp
        (hψ_diff.mono (fun w hw ↦ (hs_prop hw).1)) (fun w hw ↦ hψ_ball hw)
    simpa [H, Function.comp_def, map_smul, smul_eq_mul] using hquot.fun_mul hcomp
  obtain ⟨t, ht⟩ := (weaklyHolomorphicOn_iff_taylor Metric.isOpen_ball
    (Metric.isConnected_ball hs) H).mp hH_weak z (Metric.mem_ball_self hs)
  have hHeq : EqOn H (fun w ↦ (w - z) ^ n • (deriv ψ w • f (ψ w))) (Metric.ball z s \ {z}) := by
    intro w hw
    have hne := hψ_ne hw.1 hw.2
    have hqn : (q w) ^ n ≠ 0 := pow_ne_zero n (hq_ne hw.1)
    simp only [H, g, ite_eq_right hne, neg_neg, zpow_natCast, ← hψ_sub w, mul_pow, smul_smul]
    congr 1
    field_simp [hqn]
  have h' : ∃ b : ℤ → E, HasVectorLaurentSeriesAt (fun w ↦ deriv ψ w • f (ψ w)) z b :=
    ⟨_, hasVectorLaurentSeriesAt_of_taylor hs ht hHeq⟩
  refine ⟨h', ?_⟩
  let b := h'.choose
  have hb : HasVectorLaurentSeriesAt (fun w ↦ deriv ψ w • f (ψ w)) z b := h'.choose_spec
  obtain ⟨Nb, rb, hrb, hbzero, hbconv⟩ := hb
  let := polynormableSpace_separatingDual ℂ E
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
  intro φ
  change φ (b (-1)) = φ (a (-1))
  have hgφ : DifferentiableOn ℂ (φ ∘ g) (Metric.ball (ψ z) r₁) :=
    vectorHolomorphicOn_weaklyHolomorphic Metric.isOpen_ball hg_hol φ
  have hgφ_eq : EqOn (φ ∘ g) (fun y ↦ (y - ψ z) ^ n * φ (f y)) (Metric.ball (ψ z) r₁ \ {ψ z}) := by
    intro y hy
    simp [g, show y ≠ ψ z from hy.2, zpow_natCast, map_smul, smul_eq_mul]
  let P (y : ℂ) : ℂ := ∑ j ∈ Finset.range n, (y - ψ z) ^ j * φ (a ((j : ℤ) - n))
  have hP_diff : Differentiable ℂ P :=
    Differentiable.fun_sum fun j _ ↦ ((differentiable_id.sub_const _).pow j).mul_const _
  have hsub_an : AnalyticAt ℂ (fun y ↦ φ (g y) - P y) (ψ z) :=
    (hgφ.sub hP_diff.differentiableOn).analyticAt (Metric.ball_mem_nhds (ψ z) hr₁)
  have hP_deriv (j : ℕ) (hj : j < n) : iteratedDeriv j P (ψ z) = (j.factorial : ℂ) * φ (a ((j : ℤ) - n)) := by
    have hP_eq : P = fun y ↦ ∑ m ∈ Finset.range n, (fun w ↦ (w - ψ z) ^ m * φ (a ((m : ℤ) - n))) y := rfl
    rw [hP_eq, iteratedDeriv_fun_sum (fun m _ ↦ (((contDiff_id.sub contDiff_const).pow m).mul contDiff_const).contDiffAt)]
    rw [Finset.sum_eq_single j]
    · have h1 : (fun w ↦ (w - ψ z) ^ j * φ (a ((j : ℤ) - n))) =
          φ (a ((j : ℤ) - n)) • (fun w ↦ (w - ψ z) ^ j) := by ext w; simp [mul_comm]
      rw [h1, iteratedDeriv_const_smul_field, iteratedDeriv_comp_sub_const j (· ^ j) (ψ z)]
      simp [Nat.descFactorial_self, mul_comm]
    · intro m _ hmj
      have h1 : (fun w ↦ (w - ψ z) ^ m * φ (a ((m : ℤ) - n))) =
          φ (a ((m : ℤ) - n)) • (fun w ↦ (w - ψ z) ^ m) := by ext w; simp [mul_comm]
      rw [h1, iteratedDeriv_const_smul_field, iteratedDeriv_comp_sub_const j (· ^ m) (ψ z)]
      simp; omega
    · intro hjn
      exact (hjn (Finset.mem_range.mpr hj)).elim
  have hord : (n : ENat) ≤ analyticOrderAt (fun y ↦ φ (g y) - P y) (ψ z) := by
    apply (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hsub_an).mpr
    intro j hj
    have hdiff_sub : iteratedDeriv j (fun y ↦ φ (g y) - P y) (ψ z) =
        iteratedDeriv j (φ ∘ g) (ψ z) - iteratedDeriv j P (ψ z) :=
      iteratedDeriv_fun_sub
        ((hgφ.analyticAt (Metric.ball_mem_nhds (ψ z) hr₁)).contDiffAt.of_le le_top)
        (hP_diff.contDiff.contDiffAt.of_le le_top)
    rw [hdiff_sub, hP_deriv j hj]
    have hc := ha.coeff_eq_derivative_of_cleared φ n j hr₁ hgφ hgφ_eq
    have hfac : (j.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
    rw [hc, mul_div_cancel₀ _ hfac, sub_self]
  obtain ⟨Q, hQ_an, hQ_ev⟩ := (natCast_le_analyticOrderAt hsub_an).mp hord
  obtain ⟨r₃, hr₃, hQ_ball⟩ := Metric.mem_nhds_iff.mp
    (hQ_an.eventually_analyticAt.and (hQ_ev.and (Metric.ball_mem_nhds (ψ z) hr₁)))
  obtain ⟨s₁, hs₁, hs₁_prop⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (Metric.ball_mem_nhds z (lt_min hs hrb))
      (hψ_cont.eventually (Metric.ball_mem_nhds (ψ z) hr₃)))
  let R := s₁ / 2
  have hR : 0 < R := half_pos hs₁
  have hRs₁ : R < s₁ := half_lt_self hs₁
  have hRcb : Metric.closedBall z R ⊆ Metric.ball z s₁ := Metric.closedBall_subset_ball hRs₁
  have hRs : Metric.closedBall z R ⊆ Metric.ball z s := fun w hw ↦
    Metric.ball_subset_ball (min_le_left _ _) (hs₁_prop (hRcb hw)).1
  have hRrb : R < rb := by
    have := (hs₁_prop (Metric.mem_ball_self hs₁)).1
    have hsub : Metric.closedBall z R ⊆ Metric.ball z rb := fun w hw ↦
      Metric.ball_subset_ball (min_le_right _ _) (hs₁_prop (hRcb hw)).1
    have hpt : z + (R : ℂ) ∈ Metric.closedBall z R := by
      simp [Metric.mem_closedBall, dist_eq_norm, abs_of_pos hR]
    have := Metric.mem_ball.mp (hsub hpt)
    simpa [dist_eq_norm, abs_of_pos hR] using this
  have hLHS : ∮ w in C(z, R), deriv ψ w * φ (f (ψ w)) =
      (2 * (Real.pi : ℂ) * Complex.I) * φ (b (-1)) := by
    simpa [Function.comp_def, map_smul, smul_eq_mul] using
      HasVectorLaurentSeriesAt.circleIntegral_coeff hR hRrb hbzero hbconv φ (-1)
  have hsplit : ∀ w ∈ Metric.sphere z R,
      deriv ψ w * φ (f (ψ w)) =
        (∑ j ∈ Finset.range n,
          deriv ψ w * (ψ w - ψ z) ^ ((j : ℤ) - n) * φ (a ((j : ℤ) - n))) +
        deriv ψ w * Q (ψ w) := by
    intro w hw
    have hwcb : w ∈ Metric.closedBall z R := Metric.sphere_subset_closedBall hw
    have hws : w ∈ Metric.ball z s := hRs hwcb
    have hwz : w ≠ z := Metric.ne_of_mem_sphere hw hR.ne'
    have hψne : ψ w - ψ z ≠ 0 := sub_ne_zero.mpr (hψ_ne hws hwz)
    have hψ3 : ψ w ∈ Metric.ball (ψ z) r₃ := (hs₁_prop (hRcb hwcb)).2
    have h1 : φ (g (ψ w)) - P (ψ w) = (ψ w - ψ z) ^ n * Q (ψ w) := by
      simpa [smul_eq_mul] using (hQ_ball hψ3).2.1
    have h2 : φ (g (ψ w)) = (ψ w - ψ z) ^ n * φ (f (ψ w)) :=
      hgφ_eq ⟨(hQ_ball hψ3).2.2, hψ_ne hws hwz⟩
    have h3 : φ (f (ψ w)) =
        (∑ j ∈ Finset.range n, (ψ w - ψ z) ^ ((j : ℤ) - n) * φ (a ((j : ℤ) - n))) + Q (ψ w) := by
      apply mul_left_cancel₀ (pow_ne_zero n hψne)
      rw [← h2, mul_add, ← h1, Finset.mul_sum]
      have hP_rw : ∑ j ∈ Finset.range n,
          (ψ w - ψ z) ^ n * ((ψ w - ψ z) ^ ((j : ℤ) - n) * φ (a ((j : ℤ) - n))) = P (ψ w) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← mul_assoc, ← zpow_natCast, ← zpow_add₀ hψne, add_sub_cancel, zpow_natCast]
      rw [hP_rw, add_sub_cancel]
    rw [h3, mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hQ_hol : DifferentiableOn ℂ (fun w ↦ deriv ψ w * Q (ψ w)) (Metric.ball z s₁) := by
    have hdψ : DifferentiableOn ℂ (deriv ψ) (Metric.ball z s₁) :=
      (hψ_diff.deriv Metric.isOpen_ball).mono fun w hw ↦
        (hs_prop (Metric.ball_subset_ball (min_le_left _ _) (hs₁_prop hw).1)).1
    have hQ_d : DifferentiableOn ℂ Q (Metric.ball (ψ z) r₃) :=
      fun y hy ↦ (hQ_ball hy).1.differentiableAt.differentiableWithinAt
    have hψ_s1 : DifferentiableOn ℂ ψ (Metric.ball z s₁) :=
      hψ_diff.mono fun w hw ↦
        (hs_prop (Metric.ball_subset_ball (min_le_left _ _) (hs₁_prop hw).1)).1
    exact hdψ.mul (hQ_d.comp hψ_s1 fun w hw ↦ (hs₁_prop hw).2)
  have hQ_int : (∮ w in C(z, R), deriv ψ w * Q (ψ w)) = 0 :=
    Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hR.le Set.countable_empty
      (hQ_hol.continuousOn.mono hRcb) fun w hw ↦
        hQ_hol.differentiableAt (Metric.isOpen_ball.mem_nhds (hRcb (Metric.ball_subset_closedBall hw.1)))
  have hterm_cont (j : ℕ) : ContinuousOn
      (fun w ↦ deriv ψ w * (ψ w - ψ z) ^ ((j : ℤ) - n) * φ (a ((j : ℤ) - n)))
      (Metric.sphere z R) := by
    have hdψ : ContinuousOn (deriv ψ) (Metric.sphere z R) :=
      ((hψ_diff.deriv Metric.isOpen_ball).continuousOn).mono fun w hw ↦
        (hs_prop (hRs (Metric.sphere_subset_closedBall hw))).1
    have hψc : ContinuousOn ψ (Metric.sphere z R) :=
      hψ_diff.continuousOn.mono fun w hw ↦
        (hs_prop (hRs (Metric.sphere_subset_closedBall hw))).1
    have hzpow : ContinuousOn (fun w ↦ (ψ w - ψ z) ^ ((j : ℤ) - n)) (Metric.sphere z R) :=
      (hψc.sub continuousOn_const).zpow₀ _ fun w hw ↦
        Or.inl (sub_ne_zero.mpr (hψ_ne (hRs (Metric.sphere_subset_closedBall hw))
          (Metric.ne_of_mem_sphere hw hR.ne')))
    exact (hdψ.mul hzpow).mul continuousOn_const
  have hterm_int (j : ℕ) (hj : j ∈ Finset.range n) :
      (∮ w in C(z, R), deriv ψ w * (ψ w - ψ z) ^ ((j : ℤ) - n) * φ (a ((j : ℤ) - n))) =
        if j + 1 = n then (2 * (Real.pi : ℂ) * Complex.I) * φ (a (-1)) else 0 := by
    have hjlt : j < n := Finset.mem_range.mp hj
    split_ifs with hjn
    · have hexp : (j : ℤ) - n = -1 := by omega
      rw [hexp]
      have hcongr : EqOn (fun w ↦ deriv ψ w * (ψ w - ψ z) ^ (-1 : ℤ) * φ (a (-1)))
          (fun w ↦ φ (a (-1)) • ((w - z)⁻¹ • (deriv ψ w / q w))) (Metric.sphere z R) := by
        intro w hw
        have hws := hRs (Metric.sphere_subset_closedBall hw)
        have hqw : q w ≠ 0 := hq_ne hws
        have hwz : w - z ≠ 0 := sub_ne_zero.mpr (Metric.ne_of_mem_sphere hw hR.ne')
        simp only [zpow_neg_one, ← hψ_sub w, smul_eq_mul]
        field_simp [hqw, hwz]
      rw [circleIntegral.integral_congr hR.le hcongr, circleIntegral.integral_smul]
      have hquot : DifferentiableOn ℂ (fun w ↦ deriv ψ w / q w) (Metric.closedBall z R) := by
        have hdψ := (hψ_diff.deriv Metric.isOpen_ball).mono fun w hw ↦ (hs_prop (hRs hw)).1
        have hqd := hq_diff.mono fun w hw ↦ (hs_prop (hRs hw)).1
        exact hdψ.div hqd fun w hw ↦ hq_ne (hRs hw)
      have hcauchy := hquot.circleIntegral_sub_inv_smul (Metric.mem_ball_self hR)
      rw [hcauchy, hqz, div_self hd, smul_eq_mul, smul_eq_mul, mul_one, mul_comm]
    · let e : ℤ := (j : ℤ) - n
      have hene : (e : ℂ) + 1 ≠ 0 := by
        have h1 : e + 1 ≠ 0 := by dsimp [e]; omega
        exact_mod_cast h1
      let F (w : ℂ) : ℂ := ((e + 1 : ℂ)⁻¹ * φ (a e)) * (ψ w - ψ z) ^ (e + 1)
      change (∫ θ in (0 : ℝ)..2 * Real.pi, deriv (circleMap z R) θ •
        (deriv ψ (circleMap z R θ) * (ψ (circleMap z R θ) - ψ z) ^ e * φ (a e))) = 0
      have hint : IntervalIntegrable (fun θ ↦ deriv (circleMap z R) θ •
          (deriv ψ (circleMap z R θ) * (ψ (circleMap z R θ) - ψ z) ^ e * φ (a e)))
          volume 0 (2 * Real.pi) := by
        have hcont_θ : Continuous (fun θ : ℝ ↦ deriv (circleMap z R) θ •
            (deriv ψ (circleMap z R θ) * (ψ (circleMap z R θ) - ψ z) ^ e * φ (a e))) := by
          have hd_cm : Continuous (fun θ : ℝ ↦ deriv (circleMap z R) θ) := by
            simp_rw [deriv_circleMap]
            exact (continuous_circleMap 0 R).mul continuous_const
          have hcm_comp : Continuous (fun θ : ℝ ↦
              deriv ψ (circleMap z R θ) * (ψ (circleMap z R θ) - ψ z) ^ e * φ (a e)) :=
            (hterm_cont j).comp_continuous (continuous_circleMap z R) (circleMap_mem_sphere z hR.le)
          exact hd_cm.smul hcm_comp
        exact hcont_θ.intervalIntegrable 0 (2 * Real.pi)
      have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F ∘ circleMap z R)
        (a := 0) (b := 2 * Real.pi) (fun θ _ ↦ ?_) hint
      · rw [hFTC]
        simp [Function.comp_apply, circleMap, Complex.exp_two_pi_mul_I]
      · have hmem : circleMap z R θ ∈ Metric.sphere z R := circleMap_mem_sphere z hR.le θ
        have hws : circleMap z R θ ∈ Metric.ball z s := hRs (Metric.sphere_subset_closedBall hmem)
        have hψne : ψ (circleMap z R θ) - ψ z ≠ 0 :=
          sub_ne_zero.mpr (hψ_ne hws (Metric.ne_of_mem_sphere hmem hR.ne'))
        have hψd : HasDerivAt ψ (deriv ψ (circleMap z R θ)) (circleMap z R θ) :=
          (hψ_diff.differentiableAt (Metric.isOpen_ball.mem_nhds (hs_prop hws).1)).hasDerivAt
        have hpow : HasDerivAt (fun w ↦ (ψ w - ψ z) ^ (e + 1))
            (((e + 1 : ℤ) : ℂ) * (ψ (circleMap z R θ) - ψ z) ^ (e + 1 - 1) *
              deriv ψ (circleMap z R θ)) (circleMap z R θ) := by
          simpa [Function.comp_def] using
            (hasDerivAt_zpow (e + 1) (ψ (circleMap z R θ) - ψ z) (Or.inl hψne)).comp
              (circleMap z R θ) (hψd.sub_const (ψ z))
        have hFd : HasDerivAt F
            (deriv ψ (circleMap z R θ) * (ψ (circleMap z R θ) - ψ z) ^ e * φ (a e))
            (circleMap z R θ) := by
          convert hpow.const_mul (((e + 1 : ℂ)⁻¹ * φ (a e))) using 1
          have hsub : e + 1 - 1 = e := by omega
          rw [hsub]
          have hcast : ((e + 1 : ℤ) : ℂ) = (e : ℂ) + 1 := by push_cast; ring
          rw [hcast]
          field_simp [hene]
        have hcm : HasDerivAt (circleMap z R) (deriv (circleMap z R) θ) θ :=
          (hasDerivAt_circleMap z R θ).deriv ▸ hasDerivAt_circleMap z R θ
        simpa only [smul_eq_mul, mul_comm] using hFd.scomp θ hcm
  have hRHS : (∮ w in C(z, R), deriv ψ w * φ (f (ψ w))) =
      (2 * (Real.pi : ℂ) * Complex.I) * φ (a (-1)) := by
    rw [circleIntegral.integral_congr hR.le hsplit]
    have hsum_ci : CircleIntegrable (fun w ↦ ∑ j ∈ Finset.range n,
        deriv ψ w * (ψ w - ψ z) ^ ((j : ℤ) - n) * φ (a ((j : ℤ) - n))) z R :=
      (continuousOn_finsetSum _ fun j _ ↦ hterm_cont j).circleIntegrable hR.le
    have hQ_ci : CircleIntegrable (fun w ↦ deriv ψ w * Q (ψ w)) z R :=
      (hQ_hol.continuousOn.mono (Metric.sphere_subset_closedBall.trans hRcb)).circleIntegrable hR.le
    rw [circleIntegral.integral_add hsum_ci hQ_ci, hQ_int, add_zero,
      circleIntegral.integral_fun_sum fun j _ ↦ (hterm_cont j).circleIntegrable hR.le]
    rw [Finset.sum_congr rfl fun j hj ↦ hterm_int j hj]
    rcases Nat.eq_zero_or_pos n with hn0 | hn_pos
    · have ha1 : a (-1) = 0 := hbelow (-1) (by omega)
      simp [hn0, ha1]
    · rw [Finset.sum_eq_single (n - 1)]
      · have h1 : n - 1 + 1 = n := by omega
        rw [ite_eq_left h1]
      · intro j hj hne
        have : j + 1 ≠ n := by
          have := Finset.mem_range.mp hj
          omega
        simp [this]
      · intro hnot
        exact (hnot (Finset.mem_range.mpr (by omega))).elim
  have hc : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  exact mul_left_cancel₀ hc (hLHS.symm.trans hRHS)

/-- Paper: Lemma C.5.3.3(1), p. 970. The residue preserves complex linear
combinations of meromorphic classes. -/
theorem vectorResidue_linear (hΩ : IsOpen Ω) (hconn : IsConnected Ω) (hz : z ∈ Ω)
    (u v : vectorMeromorphicSpace E hΩ) (a b : ℂ) :
    vectorMeromorphicCoeff (a • u + b • v) ⟨z, hz⟩ (-1) =
      a • vectorMeromorphicCoeff u ⟨z, hz⟩ (-1) + b • vectorMeromorphicCoeff v ⟨z, hz⟩ (-1) := by
  clear hconn
  rcases u with ⟨_, f, D, hf, rfl⟩
  rcases v with ⟨_, g, D', hg, rfl⟩
  have h := hf.linearCombination hg a b
  change vectorMeromorphicCoeff (h.toClass hΩ) _ _ =
    a • vectorMeromorphicCoeff (hf.toClass hΩ) _ _ + b • vectorMeromorphicCoeff (hg.toClass hΩ) _ _
  rw [h.coeff_toClass, hf.coeff_toClass, hg.coeff_toClass]
  change vectorResidue _ = a • vectorResidue _ + b • vectorResidue _
  let := polynormableSpace_separatingDual ℂ E
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
  intro φ
  obtain ⟨R, ⟨hfi, hfr⟩, ⟨hgi, hgr⟩, _, hlin⟩ :=
    ((hf.eventually_circleIntegral_residue hΩ hz φ).and
      ((hg.eventually_circleIntegral_residue hΩ hz φ).and
        (h.eventually_circleIntegral_residue hΩ hz φ))).exists
  have he : φ ∘ (a • f + b • g) = fun y ↦ a • (φ ∘ f) y + b • (φ ∘ g) y := by
    ext y
    simp
  have hadd := circleIntegral.integral_add (hfi.const_smul (a := a)) (hgi.const_smul (a := b))
  simp only [Pi.smul_apply] at hadd
  rw [he, hadd,
    circleIntegral.integral_smul, circleIntegral.integral_smul, hfr, hgr] at hlin
  have hc : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  apply mul_left_cancel₀ hc
  rw [← hlin, map_add, map_smul, map_smul]
  simp only [smul_eq_mul]
  ring

/-- Paper: Lemma C.5.3.3(2), p. 970. Integrating the extended representative on
a filled contour in the domain gives the residue at the enclosed point, provided
the trace and the rest of the interior are regular. -/
theorem hasPettisIntegral_vectorResidue (hΩ : IsOpen Ω) (hconn : IsConnected Ω)
    (hf : IsVectorMeromorphicOn f Ω D) (γ : PositiveSimpleContour)
    (htrace : γ.val.trace ⊆ Ω) (hinterior : γ.interior ⊆ Ω) (hz : z ∈ γ.interior)
    (havoid : ∀ w ∈ γ.val.trace, ¬ IsVectorPoleAt f w)
    (honly : ∀ w ∈ γ.interior, IsVectorPoleAt f w → w = z) :
    ∃ g : ℂ → E, EqOn g f (Ω \ D) ∧
      VectorHolomorphicOn g (Ω \ {w | IsVectorPoleAt f w}) ∧
      HasPettisIntegral (.complex γ.val.measure) g
        ((2 * (Real.pi : ℂ) * Complex.I) •
          vectorResidue (hf.existsUnique_laurentSeries hΩ (hinterior hz)).exists) := by
  simpa [vectorResidue] using
    hasPettisIntegral_laurentCoeff hΩ hconn hf γ htrace hinterior hz havoid honly (-1)

/-- Paper: Lemma C.5.3.3(2), p. 970. On the fixed-contour subspace the normalized
Pettis integral of the filled representative is the restriction of the linear residue map. -/
theorem hasPettisIntegral_vectorResidue_onSubmodule (hΩ : IsOpen Ω) (hconn : IsConnected Ω)
    (γ : PositiveSimpleContour) (htrace : γ.val.trace ⊆ Ω) (hint : γ.interior ⊆ Ω)
    (z : Ω) (hz : (z : ℂ) ∈ γ.interior)
    (u : vectorPoleBoundSubmodule (E := E) hΩ
      {w | (w : ℂ) ∈ γ.val.trace ∪ (γ.interior \ {(z : ℂ)})} 0) :
    HasPettisIntegral (.complex γ.val.measure) (vectorMeromorphicValue u.val)
      ((2 * (Real.pi : ℂ) * Complex.I) • vectorMeromorphicCoeffLinearMap hΩ z (-1) u.val) := by
  have hmem := (mem_vectorPoleBoundSubmodule_iff hΩ _ 0 u.val).mp u.property
  have hnotpole (w : Ω) (hw : (w : ℂ) ∈ γ.val.trace ∪ (γ.interior \ {(z : ℂ)})) :
      (w : ℂ) ∉ vectorMeromorphicPoles u.val := by
    rintro ⟨_, hlt⟩
    have h0 := hmem w hw
    simp only [Pi.zero_apply, Nat.cast_zero, neg_zero, WithTop.coe_zero] at h0
    exact hlt.not_ge h0
  have havoid : Disjoint γ.val.trace (vectorMeromorphicPoles u.val) :=
    disjoint_left.mpr fun w hw ↦ hnotpole ⟨w, htrace hw⟩ (Or.inl hw)
  have honly : γ.interior ∩ vectorMeromorphicPoles u.val ⊆ {(z : ℂ)} := by
    rintro w ⟨hw, hp⟩
    by_contra hne
    exact hnotpole ⟨w, hint hw⟩ (Or.inr ⟨hw, hne⟩) hp
  simpa [vectorMeromorphicCoeffLinearMap] using
    hasPettisIntegral_vectorMeromorphicCoeff hΩ hconn u.val γ htrace hint z hz havoid honly (-1)

/-- Paper: Lemma C.5.3.3(3), p. 970. On the subspace of functions with a pole
of order at most `k`, the divided derivative of order `k-1` of the germ multiplied
by the `k`th power of the coordinate tends to the residue. -/
theorem tendsto_deriv_cleared_vectorResidue (hΩ : IsOpen Ω) (hconn : IsConnected Ω)
    (z : Ω) (k : ℕ) (hk : 1 ≤ k)
    (u : vectorPoleBoundSubmodule (E := E) hΩ {z} (fun _ ↦ k)) :
    Tendsto (fun w ↦ ((k - 1).factorial : ℂ)⁻¹ •
      (deriv^[k - 1] (fun ξ : ℂ ↦ (ξ - (z : ℂ)) ^ k • vectorMeromorphicValue u.val ξ)) w)
      (𝓝[≠] (z : ℂ)) (𝓝 (vectorMeromorphicCoeffLinearMap hΩ z (-1) u.val)) := by
  classical
  clear hconn
  obtain ⟨hmer, hclass⟩ := vectorMeromorphicValue_represents u.val
  obtain ⟨a, ha⟩ := (hmer.existsUnique_laurentSeries hΩ z.property).exists
  have hcoeff (j : ℤ) : vectorMeromorphicCoeff u.val z j = a j := by
    rw [← hclass, hmer.coeff_toClass hΩ z j, vectorLaurentCoeff_eq ha]
  have hord := (mem_vectorPoleBoundSubmodule_iff hΩ {z} (fun _ ↦ k) u.val).mp u.property z rfl
  have hbelow : ∀ j < -(k : ℤ), a j = 0 := by
    intro j hj
    rw [← hcoeff j]
    have hu := u.property
    simp only [vectorPoleBoundSubmodule, Submodule.mem_iInf, LinearMap.mem_ker] at hu
    exact hu ⟨z, rfl⟩ ⟨j, hj⟩
  obtain ⟨r, hr, hg⟩ := ha.exists_holomorphic_mul_zpow hbelow
  let g (ξ : ℂ) : E := if ξ = (z : ℂ) then a (-(k : ℤ)) else (ξ - (z : ℂ)) ^ (-(-(k : ℤ))) •
    vectorMeromorphicValue u.val ξ
  let f₀ (ξ : ℂ) : E := (ξ - (z : ℂ)) ^ k • vectorMeromorphicValue u.val ξ
  have hgf₀ : EqOn g f₀ (Metric.ball (z : ℂ) r \ {(z : ℂ)}) := by
    intro ξ hξ
    simp [g, f₀, show ξ ≠ (z : ℂ) from hξ.2, zpow_natCast]
  have hg_weak : WeaklyHolomorphicOn g (Metric.ball (z : ℂ) r) :=
    vectorHolomorphicOn_weaklyHolomorphic Metric.isOpen_ball hg
  have hg_all : ∀ m : ℕ, DifferentiableOn ℂ (deriv^[m] g) (Metric.ball (z : ℂ) r) :=
    (weaklyHolomorphicOn_iff_all_derivatives Metric.isOpen_ball (Metric.isConnected_ball hr) g).mp
      hg_weak
  have hiter_eq : ∀ m : ℕ, EqOn (deriv^[m] g) (deriv^[m] f₀) (Metric.ball (z : ℂ) r \ {(z : ℂ)}) := by
    intro m
    induction m with
    | zero => exact hgf₀
    | succ m ih =>
      intro ξ hξ
      have hopen : IsOpen (Metric.ball (z : ℂ) r \ {(z : ℂ)}) :=
        Metric.isOpen_ball.sdiff isClosed_singleton
      have hev : deriv^[m] g =ᶠ[𝓝 ξ] deriv^[m] f₀ :=
        Filter.eventually_of_mem (hopen.mem_nhds hξ) ih
      simp only [Function.iterate_succ_apply']
      have hfd : HasFDerivAt (deriv^[m] g) (fderiv ℂ (deriv^[m] g) ξ) ξ :=
        (hg_all m).hasFDerivAt (Metric.isOpen_ball.mem_nhds hξ.1)
      have hfd' : HasFDerivAt (deriv^[m] f₀) (fderiv ℂ (deriv^[m] g) ξ) ξ :=
        hfd.congr_of_eventuallyEq hev.symm
      change fderiv ℂ (deriv^[m] g) ξ 1 = fderiv ℂ (deriv^[m] f₀) ξ 1
      rw [hfd'.fderiv]
  have hg_deriv : DifferentiableOn ℂ (deriv^[k - 1] g) (Metric.ball (z : ℂ) r) :=
    hg_all (k - 1)
  have hg_cont : ContinuousAt (deriv^[k - 1] g) (z : ℂ) :=
    (WeaklyHolomorphicOn.continuousOn_of_open Metric.isOpen_ball (deriv^[k - 1] g)
      (vectorHolomorphicOn_weaklyHolomorphic Metric.isOpen_ball hg_deriv)).continuousAt
      (Metric.ball_mem_nhds (z : ℂ) hr)
  have hval : ((k - 1).factorial : ℂ)⁻¹ • (deriv^[k - 1] g) (z : ℂ) =
      vectorMeromorphicCoeffLinearMap hΩ z (-1) u.val := by
    change _ = vectorMeromorphicCoeff u.val z (-1)
    rw [hcoeff (-1)]
    let := polynormableSpace_separatingDual ℂ E
    apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
    intro φ
    have hiter_phi : ∀ m : ℕ, ∀ w ∈ Metric.ball (z : ℂ) r,
        φ ((deriv^[m] g) w) = iteratedDeriv m (φ ∘ g) w := by
      intro m
      induction m with
      | zero => intro w _; simp
      | succ m ih =>
        intro w hw
        have hm_hol : VectorHolomorphicOn (deriv^[m] g) (Metric.ball (z : ℂ) r) :=
          (weaklyHolomorphicOn_iff_all_derivatives Metric.isOpen_ball
            (Metric.isConnected_ball hr) g).mp hg_weak m
        have hd := (VectorHolomorphicOn.hasDerivAt_comp hm_hol Metric.isOpen_ball φ ⟨w, hw⟩).deriv
        have hev : (φ ∘ deriv^[m] g) =ᶠ[𝓝 w] iteratedDeriv m (φ ∘ g) :=
          Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hw) fun y hy ↦ ih y hy
        rw [Function.iterate_succ_apply', iteratedDeriv_succ, ← hd, hev.deriv_eq]
    have hcleared := ha.coeff_eq_derivative_of_cleared φ k (k - 1) hr (hg_weak φ) (by
      intro w hw
      simp [g, show w ≠ (z : ℂ) from hw.2, zpow_natCast, map_smul, smul_eq_mul])
    have hexp : ((k - 1 : ℕ) : ℤ) - (k : ℤ) = -1 := by omega
    rw [hexp] at hcleared
    rw [map_smul, smul_eq_mul, hiter_phi (k - 1) z (Metric.mem_ball_self hr), hcleared, div_eq_inv_mul]
  have htend : Tendsto (fun w ↦ ((k - 1).factorial : ℂ)⁻¹ • (deriv^[k - 1] g) w)
      (𝓝[≠] (z : ℂ)) (𝓝 (vectorMeromorphicCoeffLinearMap hΩ z (-1) u.val)) := by
    rw [← hval]
    exact (hg_cont.tendsto.const_smul _).mono_left nhdsWithin_le_nhds
  refine htend.congr' ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (z : ℂ) hr),
    self_mem_nhdsWithin] with w hw hwz
  exact congrArg (((k - 1).factorial : ℂ)⁻¹ • ·) (hiter_eq (k - 1) ⟨hw, hwz⟩)

section Postcomposition

variable {F : Type*} [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
  [IsTopologicalAddGroup F] [ContinuousSMul ℂ F] [T2Space F] [PolynormableSpace ℂ F]
  [QuasiCompleteSpace ℂ F]

/-- Paper: Lemma C.5.3.3(4), p. 970. A continuous linear image is meromorphic
with the same allowed exceptional set. -/
theorem IsVectorMeromorphicOn.postcomp (hf : IsVectorMeromorphicOn f Ω D) (T : E →L[ℂ] F) :
    IsVectorMeromorphicOn (T ∘ f) Ω D := by
  have hcomp : ∀ {U : Set ℂ} {g : ℂ → E}, IsOpen U → VectorHolomorphicOn g U →
      VectorHolomorphicOn (T ∘ g) U := by
    intro U g hU hg x hx
    have h := hg.hasFDerivAt (hU.mem_nhds hx)
    have hj : HasFDerivAt (T ∘ g) (T.comp (fderiv ℂ g x)) x := by
      apply HasFDerivAt.of_isLittleOTVS
      simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, map_sub]
        using T.isBigOTVS_comp.trans_isLittleOTVS h.isLittleOTVS
    exact ⟨_, hj.hasFDerivWithinAt⟩
  obtain ⟨hDΩ, hDd, hopen, hhol, hclear⟩ := id hf
  refine ⟨hDΩ, hDd, hopen, hcomp hopen hhol, fun w hw ↦ ?_⟩
  obtain ⟨n, r, g, hr, hsub, hg, heq⟩ := hclear w hw
  refine ⟨n, r, T ∘ g, hr, hsub, hcomp Metric.isOpen_ball hg, fun x hx ↦ ?_⟩
  simp only [Function.comp_apply]
  rw [heq hx, map_smul]

/-- Paper: Lemma C.5.3.3(4), p. 970. Applying a continuous complex-linear map
preserves meromorphy and sends each Laurent coefficient to its image. -/
theorem IsVectorMeromorphicOn.laurentCoeff_comp_continuousLinearMap
    (hΩ : IsOpen Ω) (hz : z ∈ Ω)
    (hf : IsVectorMeromorphicOn f Ω D) (T : E →L[ℂ] F) (k : ℤ) :
    ∃ h : IsVectorMeromorphicOn (T ∘ f) Ω D,
      vectorLaurentCoeff (h.existsUnique_laurentSeries hΩ hz).exists k =
        T (vectorLaurentCoeff (hf.existsUnique_laurentSeries hΩ hz).exists k) := by
  have hmer := hf.postcomp T
  refine ⟨hmer, ?_⟩
  obtain ⟨a, ha⟩ := (hf.existsUnique_laurentSeries hΩ hz).exists
  have : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
  have : IsUniformAddGroup F := isUniformAddGroup_of_addCommGroup
  have hu : UniformContinuous T :=
    uniformContinuous_of_continuousAt_zero T.toAddMonoidHom T.continuous.continuousAt
  have hTa : HasVectorLaurentSeriesAt (T ∘ f) z (T ∘ a) := by
    obtain ⟨N, r, hr, hN, hconv⟩ := ha
    refine ⟨N, r, hr, fun k hk ↦ by simp [hN k hk], fun K hK hKc ↦ ?_⟩
    have := hu.comp_tendstoUniformlyOn (hconv K hK hKc)
    refine this.congr (Eventually.of_forall fun n w _ ↦ ?_)
    simp [map_sum, map_smul]
  have e1 := vectorLaurentCoeff_eq hTa (hmer.existsUnique_laurentSeries hΩ hz).exists k
  have e2 := vectorLaurentCoeff_eq ha (hf.existsUnique_laurentSeries hΩ hz).exists k
  rw [e1, e2]
  rfl

/-- Paper: Lemma C.5.3.3(4), p. 970. Postcomposition by a continuous linear map
takes a meromorphic class to a meromorphic class. -/
theorem vectorMeromorphicSpace_map_mem (hΩ : IsOpen Ω) (T : E →L[ℂ] F)
    (u : vectorMeromorphicSpace E hΩ) : Germ.map T u.val ∈ vectorMeromorphicSpace F hΩ := by
  rcases u with ⟨_, f, D, hf, rfl⟩
  exact ⟨T ∘ f, D, hf.postcomp T, rfl⟩

/-- Paper: Lemma C.5.3.3(4), p. 970. Postcomposition is linear on meromorphic classes. -/
theorem vectorMeromorphicPostcomp_isLinear (hΩ : IsOpen Ω) (T : E →L[ℂ] F) :
    IsLinearMap ℂ (fun u : vectorMeromorphicSpace E hΩ ↦
      (⟨Germ.map T u.val, vectorMeromorphicSpace_map_mem hΩ T u⟩ : vectorMeromorphicSpace F hΩ)) := by
  refine ⟨fun u v ↦ Subtype.ext ?_, fun c u ↦ Subtype.ext ?_⟩
  · rcases u with ⟨_, f, D, hf, rfl⟩
    rcases v with ⟨_, g, D', hg, rfl⟩
    change Germ.ofFun (T ∘ (f + g)) = Germ.ofFun (T ∘ f + T ∘ g)
    congr 1; ext w; exact T.map_add (f w) (g w)
  · rcases u with ⟨_, f, D, hf, rfl⟩
    change Germ.ofFun (T ∘ (c • f)) = Germ.ofFun (c • (T ∘ f))
    congr 1; ext w; exact T.map_smul c (f w)

/-- Paper: Lemma C.5.3.3(4), p. 970. The operator on classes induced by a continuous
linear map acts by postcomposition on representatives. -/
def vectorMeromorphicPostcomp (hΩ : IsOpen Ω) (T : E →L[ℂ] F) :
    vectorMeromorphicSpace E hΩ →ₗ[ℂ] vectorMeromorphicSpace F hΩ :=
  (vectorMeromorphicPostcomp_isLinear hΩ T).mk' _

/-- Paper: Lemma C.5.3.3(4), p. 970. The residue of a postcomposition equals the
postcomposition of the residue as linear maps on the source meromorphic space. -/
theorem vectorResidue_comp_continuousLinearMap (hΩ : IsOpen Ω) (hconn : IsConnected Ω)
    (z : Ω) (T : E →L[ℂ] F) :
    (vectorMeromorphicCoeffLinearMap hΩ z (-1)).comp (vectorMeromorphicPostcomp hΩ T) =
      T.toLinearMap.comp (vectorMeromorphicCoeffLinearMap hΩ z (-1)) := by
  apply LinearMap.ext
  rintro ⟨_, f, D, hf, rfl⟩
  obtain ⟨hg, heq⟩ := hf.laurentCoeff_comp_continuousLinearMap hΩ z.property T (-1)
  change vectorMeromorphicCoeff (hg.toClass hΩ) z (-1) =
    T (vectorMeromorphicCoeff (hf.toClass hΩ) z (-1))
  rwa [hg.coeff_toClass, hf.coeff_toClass]

end Postcomposition

end Meromorphy

/-- Paper: Arc convention before Theorem C.5.2.4, p. 965. Restrict the ambient
parametrization to the closed parameter interval of the curve. -/
def PositiveSimpleContour.onInterval (γ : PositiveSimpleContour) :
    Icc (0 : ℝ) 1 → ℂ :=
  fun t ↦ γ.val.toContinuousMap t

/-- Paper: Cycle convention before Theorem C.5.4.1, p. 971. A cycle is a finite formal
integer combination of positively oriented simple curves parametrized on `[0, 1]`. -/
def ComplexContourCycle := Set.range PositiveSimpleContour.onInterval →₀ ℤ

instance : AddCommGroup ComplexContourCycle :=
  inferInstanceAs (AddCommGroup (Set.range PositiveSimpleContour.onInterval →₀ ℤ))

/-- Include one parametrized contour with its integer multiplicity. -/
def ComplexContourCycle.single (γ : PositiveSimpleContour) (n : ℤ) : ComplexContourCycle :=
  Finsupp.single ⟨γ.onInterval, γ, rfl⟩ n

/-- Ambient extensions of the same parametrized curve give the same cycle term. -/
theorem ComplexContourCycle.single_congr {γ η : PositiveSimpleContour}
    (h : EqOn γ.val.toContinuousMap η.val.toContinuousMap (Icc 0 1)) (n : ℤ) :
    ComplexContourCycle.single γ n = ComplexContourCycle.single η n := by
  apply congrArg (fun p : Set.range PositiveSimpleContour.onInterval ↦ Finsupp.single p n)
  exact Subtype.ext (funext fun t ↦ h t.property)

/-- Choose one ambient extension of each interval curve with nonzero coefficient.
This lets the trace, measure and winding number use the existing contour operations. -/
def ComplexContourCycle.terms (Γ : ComplexContourCycle) : PositiveSimpleContour →₀ ℤ :=
  Finsupp.mapDomain (fun p : Set.range PositiveSimpleContour.onInterval ↦ p.property.choose) Γ

/-- Paper: Cycle convention before Theorem C.5.4.1, p. 971. The trace of a cycle
is the union of the traces of its terms with nonzero coefficients. -/
def ComplexContourCycle.trace (Γ : ComplexContourCycle) : Set ℂ :=
  ⋃ γ ∈ Γ.terms.support, γ.val.trace

/-- Paper: (C.5.4.1), p. 971. Integration over a cycle uses the integer-weighted
sum of the contour measures. -/
def ComplexContourCycle.measure (Γ : ComplexContourCycle) : ComplexMeasure ℂ :=
  Γ.terms.sum (fun γ n ↦ n • γ.val.measure)

/-- Paper: Winding number in Theorem C.5.4.1, p. 971. The index of a cycle off its
trace is the integer-weighted sum of the indices of its constituent contours. -/
def ComplexContourCycle.index (Γ : ComplexContourCycle) (z : ℂ) : ℂ :=
  Γ.terms.sum (fun γ n ↦ n • γ.val.index z)

/-- Paper: Cycle convention before Theorem C.5.4.1, p. 971. A cycle with one
contour and nonzero multiplicity has its trace and scales its measure and index.
Deviation: This is a sanity check for the cycle operations. -/
theorem complexContourCycle_single (γ : PositiveSimpleContour) {n : ℤ} (hn : n ≠ 0) (z : ℂ) :
    let Γ := ComplexContourCycle.single γ n
    Γ.trace = γ.val.trace ∧ Γ.measure = n • γ.val.measure ∧ Γ.index z = n • γ.val.index z := by
  let path : Set.range PositiveSimpleContour.onInterval := ⟨γ.onInterval, γ, rfl⟩
  let η := path.property.choose
  have heq : EqOn η.val.toContinuousMap γ.val.toContinuousMap (Icc 0 1) :=
    fun x hx ↦ congrFun path.property.choose_spec ⟨x, hx⟩
  have htrace : η.val.trace = γ.val.trace := Set.EqOn.image_eq heq
  have hid : IsPiecewiseC1OnUnitInterval (ContinuousMap.id ℝ) := by
    refine ⟨1, fun i ↦ (i.val : ℝ), ?_, by norm_num, ?_, fun _ ↦ contDiff_id.contDiffOn⟩
    · intro i j hij
      change (i.val : ℝ) < (j.val : ℝ)
      exact_mod_cast (show i.val < j.val from hij)
    · norm_num [Fin.last]
  have hmeasure := γ.val.measure_reparam η.val (ContinuousMap.id ℝ)
    (strictMono_id.strictMonoOn _) rfl rfl hid heq
  have hindex : η.val.index z = γ.val.index z := by rw [ComplexContour.index, hmeasure]; rfl
  have ht : (ComplexContourCycle.single γ n).terms = Finsupp.single η n :=
    Finsupp.mapDomain_single
  refine ⟨?_, ?_, ?_⟩
  · simp [ComplexContourCycle.trace, ht, Finsupp.support_single _ hn, htrace]
  · simp [ComplexContourCycle.measure, ht, Finsupp.sum_single_index, hmeasure]
  · simp [ComplexContourCycle.index, ht, Finsupp.sum_single_index, hindex]

section ResidueTheorem

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℂ E] [T2Space E] [PolynormableSpace ℂ E]
  [QuasiCompleteSpace ℂ E]
variable {Ω D : Set ℂ} {f : ℂ → E}

/-- The closure of the set on which a null-homologous cycle has nonzero index
is a compact subset of its domain. -/
private theorem ComplexContourCycle.compact_index_support (Γ : ComplexContourCycle)
    (htrace : Γ.trace ⊆ Ω) (hnull : ∀ x ∉ Ω, Γ.index x = 0) :
    IsCompact (tsupport Γ.index) ∧ tsupport Γ.index ⊆ Ω := by
  classical
  have ho : ∀ᶠ x in cocompact ℂ, Γ.index x = 0 := by
    filter_upwards [Γ.terms.support.eventually_all.mpr fun γ _ ↦ γ.eventually_index_zero] with x hx
    exact Finset.sum_eq_zero fun γ hγ ↦ by simp [hx γ hγ]
  refine ⟨hasCompactSupport_iff_eventuallyEq.mpr (by rwa [coclosedCompact_eq_cocompact]), ?_⟩
  intro x hx
  by_contra h
  have hloc := Γ.terms.support.eventually_all.mpr fun γ hγ ↦ γ.eventually_index_eq (x := x)
    (fun hxt ↦ h (htrace (mem_iUnion₂.mpr ⟨γ, hγ, hxt⟩)))
  apply (notMem_tsupport_iff_eventuallyEq.mpr ?_) hx
  filter_upwards [hloc] with y hy
  exact (Finset.sum_congr rfl fun γ hγ ↦ congrArg (Γ.terms γ • ·) (hy γ hγ)).trans (hnull x h)

/-- A regular point has a Taylor expansion and hence cannot have negative order. -/
private theorem IsVectorMeromorphicOn.not_pole_of_regular (hf : IsVectorMeromorphicOn f Ω D)
    {x : ℂ} (hx : x ∈ Ω \ D) : ¬ IsVectorPoleAt f x := by
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (hf.2.2.1.mem_nhds hx)
  have hw := vectorHolomorphicOn_weaklyHolomorphic Metric.isOpen_ball (hf.2.2.2.1.mono hsub)
  obtain ⟨b, hb⟩ := (weaklyHolomorphicOn_iff_taylor Metric.isOpen_ball
    (Metric.isConnected_ball hr) f).mp hw x (Metric.mem_ball_self hr)
  have he : EqOn f (fun w ↦ (w - x) ^ (0 : ℕ) • f w) (Metric.ball x r \ {x}) := by
    intro _ _; simp
  have ha := hasVectorLaurentSeriesAt_of_taylor hr hb he
  rintro ⟨k, hk, a, hL, hne, -⟩
  rw [hL.unique ha] at hne
  simp [hk.not_ge] at hne

private theorem ComplexContourCycle.finite_poles (Γ : ComplexContourCycle)
    (hf : IsVectorMeromorphicOn f Ω D) (htrace : Γ.trace ⊆ Ω)
    (hnull : ∀ x ∉ Ω, Γ.index x = 0) :
    {x : Ω | IsVectorPoleAt f x ∧ Γ.index x ≠ 0}.Finite := by
  obtain ⟨hK, hsub⟩ := Γ.compact_index_support htrace hnull
  let K := tsupport Γ.index
  have hKD : (K \ (Ω \ D)).Finite :=
    (hK.inter_right hf.2.2.1.isClosed_compl).finite (hf.2.1.mono (fun x hx ↦ by
      by_contra hn
      exact hx.2 ⟨hsub hx.1, hn⟩))
  refine (hKD.preimage Subtype.val_injective.injOn).subset ?_
  intro x hx
  exact ⟨subset_tsupport _ hx.2, fun h ↦ hf.not_pole_of_regular h hx.1⟩

/-- Integration against the cycle measure sums the ordinary contour integrals
with their integer multiplicities. -/
private theorem ComplexContourCycle.scalarIntegral_eq_sum (Γ : ComplexContourCycle)
    {q : ℂ → ℂ} (hq : ContinuousOn q Γ.trace) :
    Integrable q (PettisMeasure.complex Γ.measure).variation ∧
      (PettisMeasure.complex Γ.measure).scalarIntegral q =
        ∑ γ ∈ Γ.terms.support, (Γ.terms γ : ℂ) * (PettisMeasure.complex γ.val.measure).scalarIntegral q := by
  have hi γ (hγ : γ ∈ Γ.terms.support) : γ.val.measure.Integrable q :=
    (γ.val.scalarIntegral_eq_intervalIntegral (hq.mono (subset_iUnion₂_of_subset γ hγ Subset.rfl))).1
  have hm : Γ.measure = ∑ γ ∈ Γ.terms.support, (Γ.terms γ : ℝ) • γ.val.measure := by
    exact Finset.sum_congr rfl fun γ _ ↦ (Int.cast_smul_eq_zsmul ℝ (Γ.terms γ) γ.val.measure).symm
  have hscaled γ (hγ : γ ∈ Γ.terms.support) := (hi γ hγ).smul_vectorMeasure (Γ.terms γ : ℝ)
  refine ⟨?_, ?_⟩
  · change Γ.measure.Integrable q
    rw [hm]
    exact VectorMeasure.Integrable.finsetSum_vectorMeasure hscaled
  · simp only [PettisMeasure.scalarIntegral, hm, VectorMeasure.integral_finsetSum_vectorMeasure hscaled,
      VectorMeasure.integral_smul_vectorMeasure, Complex.real_smul, Complex.ofReal_intCast]

/-- An isolating circle gives the residue of any representative which agrees
with the original function off the exceptional set. -/
private theorem IsVectorMeromorphicOn.exists_residue_circle (hf : IsVectorMeromorphicOn f Ω D)
    (hΩ : IsOpen Ω) (hconn : IsConnected Ω) {g : ℂ → E} (hgf : EqOn g f (Ω \ D)) (z : Ω) :
    ∃ γ : PositiveSimpleContour, γ.val.trace ⊆ Ω \ D ∧ γ.val.index z = 1 ∧
      (∀ x ∉ Ω \ (D ∩ {w | IsVectorPoleAt f w}), x ≠ z → γ.val.index x = 0) ∧
      ∀ φ : StrongDual ℂ E, (PettisMeasure.complex γ.val.measure).scalarIntegral (φ ∘ g) =
        (2 * (Real.pi : ℂ) * Complex.I) * φ (vectorResidue (hf.existsUnique_laurentSeries hΩ z.2).exists) := by
  obtain ⟨_, r, _, hr, hsub, _, _⟩ := hf.exists_cleared z.2
  obtain ⟨γ, _, htr, hin, hidx, _⟩ := exists_positiveSimpleContour_circle (z : ℂ) (half_pos hr)
  have ht : γ.val.trace ⊆ Ω \ D := by
    rw [htr]
    exact fun _ hw ↦ hsub ⟨Metric.mem_ball.mpr ((Metric.mem_sphere.mp hw).trans_lt (half_lt_self hr)),
      Metric.ne_of_mem_sphere hw (half_pos hr).ne'⟩
  have hi {w : ℂ} (hw : w ∈ γ.interior) (hne : w ≠ z) : w ∈ Ω \ D :=
    hsub ⟨Metric.ball_subset_ball (half_le_self hr.le) (hin ▸ hw), hne⟩
  have hΩi : γ.interior ⊆ Ω := fun w hw ↦ by
    rcases eq_or_ne w (z : ℂ) with rfl | hne
    · exact z.2
    · exact (hi hw hne).1
  have href : z.val ∈ γ.interior := hin ▸ Metric.mem_ball_self (half_pos hr)
  obtain ⟨G, hGf, _, hG⟩ := hasPettisIntegral_vectorResidue hΩ hconn hf γ
    (ht.trans sdiff_subset) hΩi href (fun _ hw ↦ hf.not_pole_of_regular (ht hw))
    (fun _ hw hp ↦ by_contra fun hne ↦ hf.not_pole_of_regular (hi hw hne) hp)
  refine ⟨γ, ht, hidx, ?_, fun φ ↦ ?_⟩
  · intro x hx hne
    have hnot (h : x ∈ Ω \ D) := hx ⟨h.1, fun h' ↦ h.2 h'.1⟩
    have hxt : x ∉ γ.val.trace := fun h ↦ hnot (ht h)
    exact (γ.property.2 x hxt).resolve_right fun h ↦ hnot (hi ⟨hxt, h⟩ hne)
  · have he := congrArg (fun L : PettisWeakCompletion E ↦
      (show Module.Dual ℂ (StrongDual ℂ E) from L) φ) hG.2
    change φ (_ • _) = (PettisMeasure.complex γ.val.measure).scalarIntegral (φ ∘ G) at he
    rw [map_smul, smul_eq_mul] at he
    rw [he]
    apply VectorMeasure.integral_congr_ae
    filter_upwards [γ.val.ae_mem_trace] with w hw using congrArg φ ((hgf (ht hw)).trans (hGf (ht hw)).symm)

/-- Paper: Theorem C.5.4.1, p. 971. Integrating the extended representative around a
null-homologous cycle disjoint from the actual poles gives the finite sum of their
residues weighted by winding numbers, with normalization `1/(2πi)`. -/
theorem vectorResidueTheorem (hΩ : IsOpen Ω) (hconn : IsConnected Ω)
    (hf : IsVectorMeromorphicOn f Ω D) (Γ : ComplexContourCycle) (htrace : Γ.trace ⊆ Ω)
    (hnull : ∀ z ∉ Ω, Γ.index z = 0)
    (havoid : ∀ z ∈ Γ.trace, ¬ IsVectorPoleAt f z) :
    ∃ (g : ℂ → E) (S : Finset Ω),
      EqOn g f (Ω \ D) ∧ VectorHolomorphicOn g (Ω \ {z | IsVectorPoleAt f z}) ∧
      (∀ z : Ω, z ∈ S ↔ IsVectorPoleAt f z ∧ Γ.index z ≠ 0) ∧
      HasPettisIntegral (.complex Γ.measure) g
        ((2 * (Real.pi : ℂ) * Complex.I) •
          ∑ z ∈ S, Γ.index z • vectorResidue (hf.existsUnique_laurentSeries hΩ z.property).exists) :=
  by
  classical
  let U := Ω \ (D ∩ {z | IsVectorPoleAt f z})
  obtain ⟨hU, g, heq, hg⟩ := hf.exists_holomorphic_representative hΩ
  have htr : Γ.trace ⊆ U := fun x hx ↦ ⟨htrace hx, fun hp ↦ havoid x hx hp.2⟩
  let S := (Γ.finite_poles hf htrace hnull).toFinset
  have hS (x : Ω) : x ∈ S ↔ IsVectorPoleAt f x ∧ Γ.index x ≠ 0 := Set.Finite.mem_toFinset _
  refine ⟨g, S, heq, hg.mono (fun x hx ↦ ⟨hx.1, fun hp ↦ hx.2 hp.2⟩), hS, ?_⟩
  choose σ hσtr hσone hσzero hσint using hf.exists_residue_circle hΩ hconn heq
  -- Subtract a small circle around each pole with its original winding number.
  let γ : Γ.terms.support ⊕ S → PositiveSimpleContour := Sum.elim Subtype.val (fun z ↦ σ z.val)
  let c : Γ.terms.support ⊕ S → ℂ := Sum.elim (fun i ↦ (Γ.terms i.val : ℂ)) (fun z ↦ -Γ.index z.val)
  have ht (i : Γ.terms.support ⊕ S) (_ : i ∈ Finset.univ) : (γ i).val.trace ⊆ U := by
    cases i with
    | inl i => exact (subset_iUnion₂_of_subset i.val i.2 Subset.rfl).trans htr
    | inr z => exact fun w hw ↦ ⟨(hσtr _ hw).1, fun hp ↦ (hσtr _ hw).2 hp.1⟩
  have hind (x : ℂ) (hx : x ∉ U) : ∑ i, c i * (γ i).val.index x = 0 := by
    rw [Fintype.sum_sum_type]
    simp only [c, γ, Sum.elim_inl, Sum.elim_inr, neg_mul, Finset.sum_neg_distrib]
    rw [Finset.sum_coe_sort Γ.terms.support (fun i ↦ (Γ.terms i : ℂ) * i.val.index x),
      Finset.sum_coe_sort S (fun z ↦ Γ.index z * (σ z).val.index x)]
    have hfirst : (∑ i ∈ Γ.terms.support, (Γ.terms i : ℂ) * i.val.index x) = Γ.index x := by
      simp [ComplexContourCycle.index, Finsupp.sum, zsmul_eq_mul]
    rw [hfirst, ← sub_eq_add_neg, sub_eq_zero]
    by_cases hxΩ : x ∈ Ω
    · let z : Ω := ⟨x, hxΩ⟩
      have hp : IsVectorPoleAt f x := by by_contra hn; exact hx ⟨hxΩ, fun h ↦ hn h.2⟩
      rw [Finset.sum_eq_single z, hσone, mul_one]
      · intro y _ hy
        rw [hσzero y x hx (fun h ↦ hy (Subtype.ext h.symm)), mul_zero]
      · intro hz
        have h0 : Γ.index x = 0 := by by_contra h; exact hz ((hS z).mpr ⟨hp, h⟩)
        simp [z, h0]
    · rw [hnull x hxΩ]
      exact (Finset.sum_eq_zero fun z _ ↦ by rw [hσzero z x hx (fun h ↦ hxΩ (h ▸ z.2)), mul_zero]).symm
  let C : ℂ := 2 * (Real.pi : ℂ) * Complex.I
  let res (z : Ω) := vectorResidue (hf.existsUnique_laurentSeries hΩ z.2).exists
  have hsc (φ : StrongDual ℂ E) := vectorHolomorphicOn_weaklyHolomorphic hU hg φ
  have hm (φ : StrongDual ℂ E) := Γ.scalarIntegral_eq_sum ((hsc φ).continuousOn.mono htr)
  refine ⟨fun φ ↦ (hm φ).1, LinearMap.ext fun φ ↦ ?_⟩
  change φ (C • ∑ z ∈ S, Γ.index z • res z) = (PettisMeasure.complex Γ.measure).scalarIntegral (φ ∘ g)
  have h := sum_scalarIntegral_eq_zero Finset.univ γ c hU ht hind (hsc φ)
  rw [Fintype.sum_sum_type] at h
  simp only [c, γ, Sum.elim_inl, Sum.elim_inr, neg_mul,
    Finset.sum_neg_distrib, ← sub_eq_add_neg, sub_eq_zero, hσint] at h
  rw [Finset.sum_coe_sort Γ.terms.support (fun i ↦ (Γ.terms i : ℂ) *
    (PettisMeasure.complex i.val.measure).scalarIntegral (φ ∘ g)),
    Finset.sum_coe_sort S (fun z ↦ Γ.index z * (C * φ (res z)))] at h
  rw [(hm φ).2, h, map_smul, smul_eq_mul, map_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun z _ ↦ by rw [map_smul, smul_eq_mul]; ring

/-- Paper: Theorem C.5.4.1, p. 971. On the subspace of classes regular on the trace,
the normalized cycle integral and the finite index-weighted residue sum give the same
linear map to the range space. -/
theorem vectorResidueTheorem_onSubmodule (hΩ : IsOpen Ω) (hconn : IsConnected Ω)
    (Γ : ComplexContourCycle) (htrace : Γ.trace ⊆ Ω) (hnull : ∀ w ∉ Ω, Γ.index w = 0) :
    let V := vectorPoleBoundSubmodule (E := E) hΩ {z | (z : ℂ) ∈ Γ.trace} 0
    ∃ L : V →ₗ[ℂ] E, ∀ u : V,
      HasPettisIntegral (.complex Γ.measure) (vectorMeromorphicValue u.val)
        ((2 * (Real.pi : ℂ) * Complex.I) • L u) ∧
      ∃ S : Finset Ω, (∀ z : Ω, z ∈ S ↔ (z : ℂ) ∈ vectorMeromorphicPoles u.val ∧ Γ.index z ≠ 0) ∧
        L u = ∑ z ∈ S, Γ.index z • vectorMeromorphicCoeffLinearMap hΩ z (-1) u.val := by
  classical
  intro V
  have hpole_iff (u : vectorMeromorphicSpace E hΩ) {w : ℂ} (hw : w ∈ Ω) :
      IsVectorPoleAt (vectorMeromorphicValue u) w ↔ w ∈ vectorMeromorphicPoles u := by
    obtain ⟨hmer, hclass⟩ := vectorMeromorphicValue_represents u
    constructor
    · rintro ⟨j, hj, hord⟩
      refine ⟨hw, ?_⟩
      have h1 := (hmer.order_toClass_eq_int hΩ ⟨w, hw⟩ j).mpr hord
      rw [hclass] at h1
      rw [h1, ← WithTop.coe_zero, WithTop.coe_lt_coe]
      exact hj
    · rintro ⟨_, hlt⟩
      cases hord : vectorMeromorphicOrder u ⟨w, hw⟩ with
      | top => rw [hord] at hlt; exact (not_top_lt hlt).elim
      | coe j =>
        rw [hord, ← WithTop.coe_zero, WithTop.coe_lt_coe] at hlt
        rw [← hclass] at hord
        exact ⟨j, hlt, (hmer.order_toClass_eq_int hΩ ⟨w, hw⟩ j).mp hord⟩
  have hfin (u : V) : {z : Ω | (z : ℂ) ∈ vectorMeromorphicPoles u.val ∧ Γ.index z ≠ 0}.Finite := by
    obtain ⟨hmer, _⟩ := vectorMeromorphicValue_represents u.val
    refine (Γ.finite_poles hmer htrace hnull).subset ?_
    intro z hz
    exact ⟨(hpole_iff u.val z.property).mpr hz.1, hz.2⟩
  let S (u : V) : Finset Ω := (hfin u).toFinset
  have hS (u : V) (z : Ω) : z ∈ S u ↔ (z : ℂ) ∈ vectorMeromorphicPoles u.val ∧ Γ.index z ≠ 0 :=
    Set.Finite.mem_toFinset _
  have hsum_sup (u : V) {T : Finset Ω} (hST : S u ⊆ T) :
      ∑ z ∈ S u, Γ.index z • vectorMeromorphicCoeffLinearMap hΩ z (-1) u.val =
        ∑ z ∈ T, Γ.index z • vectorMeromorphicCoeffLinearMap hΩ z (-1) u.val := by
    refine Finset.sum_subset hST fun z _ hzS ↦ ?_
    by_cases hidx : Γ.index z = 0
    · simp [hidx]
    · have hnp : (z : ℂ) ∉ vectorMeromorphicPoles u.val := fun hp ↦ hzS ((hS u z).mpr ⟨hp, hidx⟩)
      have hge : (0 : WithTop ℤ) ≤ vectorMeromorphicOrder u.val z :=
        le_of_not_gt fun hlt ↦ hnp ⟨z.property, hlt⟩
      have h0 : vectorMeromorphicCoeff u.val z (-1) = 0 := by
        have hmem := (mem_vectorPoleBoundSubmodule_iff hΩ {z} 0 u.val).mpr
          (fun w hw ↦ by subst hw; simpa using hge)
        simp only [vectorPoleBoundSubmodule, Submodule.mem_iInf, LinearMap.mem_ker] at hmem
        exact hmem ⟨z, rfl⟩ ⟨-1, by norm_num⟩
      change Γ.index z • vectorMeromorphicCoeff u.val z (-1) = 0
      rw [h0, smul_zero]
  let L : V →ₗ[ℂ] E :=
    { toFun := fun u ↦ ∑ z ∈ S u, Γ.index z • vectorMeromorphicCoeffLinearMap hΩ z (-1) u.val
      map_add' := fun u v ↦ by
        let T := S (u + v) ∪ S u ∪ S v
        rw [hsum_sup (u + v) (Finset.subset_union_left.trans Finset.subset_union_left),
          hsum_sup u (Finset.subset_union_right.trans Finset.subset_union_left),
          hsum_sup v Finset.subset_union_right, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        rw [Submodule.coe_add, map_add, smul_add]
      map_smul' := fun c u ↦ by
        let T := S (c • u) ∪ S u
        rw [hsum_sup (c • u) Finset.subset_union_left,
          hsum_sup u Finset.subset_union_right, RingHom.id_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        rw [Submodule.coe_smul, map_smul, smul_comm] }
  refine ⟨L, fun u ↦ ?_⟩
  refine ⟨?_, S u, hS u, rfl⟩
  obtain ⟨hmer, hclass⟩ := vectorMeromorphicValue_represents u.val
  have hmem := (mem_vectorPoleBoundSubmodule_iff hΩ {z | (z : ℂ) ∈ Γ.trace} 0 u.val).mp u.property
  have havoid : ∀ w ∈ Γ.trace, ¬ IsVectorPoleAt (vectorMeromorphicValue u.val) w := by
    intro w hw hp
    have h0 := hmem ⟨w, htrace hw⟩ hw
    simp only [Pi.zero_apply, Nat.cast_zero, neg_zero, WithTop.coe_zero] at h0
    exact (((hpole_iff u.val (htrace hw)).mp hp).2).not_ge h0
  obtain ⟨g, S', hgf, _, hS', hpi⟩ :=
    vectorResidueTheorem hΩ hconn hmer Γ htrace hnull havoid
  have hSeq : S' = S u := by
    ext z
    rw [hS' z, hS u z, hpole_iff u.val z.property]
  have hval_eq : (∑ z ∈ S', Γ.index z •
      vectorResidue (hmer.existsUnique_laurentSeries hΩ z.property).exists) = L u := by
    rw [hSeq]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    change Γ.index z • vectorLaurentCoeff (hmer.existsUnique_laurentSeries hΩ z.property).exists (-1) =
      Γ.index z • vectorMeromorphicCoeff u.val z (-1)
    exact congrArg (Γ.index z • ·)
      ((hmer.coeff_toClass hΩ z (-1)).symm.trans (congrArg (fun v ↦ vectorMeromorphicCoeff v z (-1)) hclass))
  rw [hval_eq] at hpi
  have htr_sub : Γ.trace ⊆ Ω \ vectorMeromorphicPoles u.val := fun w hw ↦
    ⟨htrace hw, fun hp ↦ havoid w hw ((hpole_iff u.val (htrace hw)).mpr hp)⟩
  have hcont (φ : StrongDual ℂ E) : ContinuousOn (φ ∘ vectorMeromorphicValue u.val) Γ.trace :=
    (φ.continuous.comp_continuousOn hmer.2.2.2.1.continuousOn).mono htr_sub
  refine ⟨fun φ ↦ (Γ.scalarIntegral_eq_sum (hcont φ)).1, LinearMap.ext fun φ ↦ ?_⟩
  have h2 := congrArg (fun M : PettisWeakCompletion E ↦
      (show Module.Dual ℂ (StrongDual ℂ E) from M) φ) hpi.2
  change φ ((2 * (Real.pi : ℂ) * Complex.I) • L u) =
    (PettisMeasure.complex Γ.measure).scalarIntegral (φ ∘ g) at h2
  have hg_cont : ContinuousOn (φ ∘ g) Γ.trace :=
    (hcont φ).congr fun w hw ↦ congrArg φ (hgf (htr_sub hw))
  change φ ((2 * (Real.pi : ℂ) * Complex.I) • L u) =
    (PettisMeasure.complex Γ.measure).scalarIntegral (φ ∘ vectorMeromorphicValue u.val)
  rw [h2, (Γ.scalarIntegral_eq_sum hg_cont).2, (Γ.scalarIntegral_eq_sum (hcont φ)).2]
  refine Finset.sum_congr rfl fun γ hγ ↦ congrArg ((Γ.terms γ : ℂ) * ·) ?_
  refine VectorMeasure.integral_congr_ae ?_
  filter_upwards [γ.val.ae_mem_trace] with w hw
  exact congrArg φ (hgf (htr_sub (mem_iUnion₂.mpr ⟨γ, hγ, hw⟩)))

/-- Fill a single isolated puncture by lifting the bounded scalar extensions to
the quasi-complete target. -/
private theorem exists_holomorphic_on_puncture_ball {x : ℂ} {r : ℝ} (hr : 0 < r)
    (hf : VectorHolomorphicOn f (Metric.ball x r \ {x}))
    (hb : IsVonNBounded ℂ (f '' (Metric.ball x r \ {x}))) :
    ∃ F : ℂ → E, VectorHolomorphicOn F (Metric.ball x r) ∧ EqOn F f (Metric.ball x r \ {x}) := by
  have ho := Metric.isOpen_ball (x := x) (ε := r)
  have hp := ho.sdiff (isClosed_singleton (x := x))
  have hscalar (φ : StrongDual ℂ E) := vectorHolomorphicOn_weaklyHolomorphic hp hf φ
  have hfill (φ : StrongDual ℂ E) : ContDiffOn ℂ 1 (φ ∘ f) (Metric.ball x r \ {x}) ∧
      ∃ q : ℂ → ℂ, ContDiffOn ℂ 1 q (Metric.ball x r) ∧ EqOn q (φ ∘ f) (Metric.ball x r \ {x}) := by
    obtain ⟨C, hC⟩ := ((NormedSpace.isVonNBounded_iff ℂ).mp (hb.image φ)).exists_norm_le
    have hbd : BddAbove (norm ∘ (φ ∘ f) '' (Metric.ball x r \ {x})) :=
      ⟨C, fun _ ⟨w, hw, he⟩ ↦ he ▸ hC _ ⟨f w, ⟨w, hw, rfl⟩, rfl⟩⟩
    have hext := Complex.differentiableOn_update_limUnder_of_bddAbove (Metric.ball_mem_nhds x hr)
      (hscalar φ) hbd
    exact ⟨(hscalar φ).contDiffOn hp, _, hext.contDiffOn ho, fun y hy ↦ update_of_ne hy.2 _ _⟩
  obtain ⟨F, _, heq, hF, _⟩ := exists_weaklyContDiffOn_extension_puncture
    ho (Metric.mem_ball_self hr) f hfill inferInstance
  exact ⟨F, differentiableOn_of_weaklyHolomorphicOn ho F (fun φ ↦
    ((weaklyContDiffOn_iff_scalar ho F).mp hF φ).differentiableOn_one), heq⟩

/-- Paper: Lemma C.5.4.2, p. 972. A locally bounded holomorphic function off a
relatively closed discrete subset extends holomorphically and uniquely to the domain. -/
theorem existsUnique_vectorHolomorphicOn_extension (hΩ : IsOpen Ω) (hconn : IsConnected Ω)
    (hDΩ : D ⊆ Ω) (hD : IsDiscrete D) (hopen : IsOpen (Ω \ D))
    (hf : VectorHolomorphicOn f (Ω \ D))
    (hb : ∀ z ∈ Ω, ∃ r : ℝ, 0 < r ∧ Metric.ball z r ⊆ Ω ∧
      IsVonNBounded ℂ (f '' (Metric.ball z r \ D))) :
    ∃ g : ℂ → E, VectorHolomorphicOn g Ω ∧ EqOn g f (Ω \ D) ∧
      ∀ g' : ℂ → E, VectorHolomorphicOn g' Ω → EqOn g' f (Ω \ D) → EqOn g' g Ω := by
  classical
  let S := Ω \ D
  have hloc (x : ℂ) (hx : x ∈ D) :
      ∃ r > 0, Metric.ball x r \ {x} ⊆ S ∧
        ∃ F : ℂ → E, VectorHolomorphicOn F (Metric.ball x r) ∧ EqOn F f (Metric.ball x r \ {x}) := by
    obtain ⟨V, hV, he⟩ := isDiscrete_iff_forall_mem_exists_isOpen.mp hD x hx
    have hxV : x ∈ V := (show x ∈ V ∩ D by rw [he]; exact mem_singleton _).1
    obtain ⟨t, ht, hball, hbd⟩ := hb x (hDΩ hx)
    obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.mp
      (inter_mem (Metric.ball_mem_nhds x ht) (hV.mem_nhds hxV))
    have hs (y : ℂ) (hy : y ∈ Metric.ball x r \ {x}) : y ∈ Metric.ball x t \ D :=
      ⟨(hrV hy.1).1, fun hyD ↦ hy.2 (he ▸ (show y ∈ V ∩ D from ⟨(hrV hy.1).2, hyD⟩))⟩
    have hS : Metric.ball x r \ {x} ⊆ S := fun y hy ↦ ⟨hball (hs y hy).1, (hs y hy).2⟩
    exact ⟨r, hr, hS, exists_holomorphic_on_puncture_ball hr (hf.mono hS)
      (hbd.subset (image_mono (fun y hy ↦ hs y hy)))⟩
  choose r hr hsub F hF heq using hloc
  let g (x : ℂ) := if h : x ∈ D then F x h x else f x
  have hgf : EqOn g f S := fun x hx ↦ dite_eq_right hx.2
  have hgF {x : ℂ} (hx : x ∈ D) : EqOn g (F x hx) (Metric.ball x (r x hx)) := by
    intro y hy
    rcases eq_or_ne y x with rfl | hyx
    · exact dite_eq_left hx
    · exact (hgf (hsub x hx ⟨hy, hyx⟩)).trans (heq x hx ⟨hy, hyx⟩).symm
  have hdiff {x : ℂ} (hx : x ∈ D) : DifferentiableAt ℂ g x :=
    ((hF x hx).congr (hgF hx)).differentiableAt (Metric.ball_mem_nhds _ (hr x hx))
  have hdense : Ω ⊆ closure S := by
    have hcnt := HereditarilyLindelofSpace.isLindelof D
    have hcl := (hcnt.countable_of_isDiscrete hD).dense_compl ℝ
    simpa [S, sdiff_eq, hcl.closure_eq] using (hΩ.inter_closure (t := Dᶜ))
  have hgS : VectorHolomorphicOn g S := hf.congr hgf
  have hg : VectorHolomorphicOn g Ω := by
    intro x hx
    by_cases h : x ∈ D
    · exact (hdiff h).differentiableWithinAt
    · exact (hgS.differentiableAt (hopen.mem_nhds ⟨hx, h⟩)).differentiableWithinAt
  exact ⟨g, hg, hgf, fun g' hg' he ↦
    (he.trans hgf.symm).of_subset_closure hg'.continuousOn hg.continuousOn sdiff_subset hdense⟩

omit [ContinuousSMul ℂ E] [T2Space E] [PolynormableSpace ℂ E] [QuasiCompleteSpace ℂ E] in
/-- Each scalar evaluation of a vector meromorphic germ is meromorphic. -/
private theorem IsVectorMeromorphicOn.meromorphicOn_eval (hf : IsVectorMeromorphicOn f Ω D)
    (φ : StrongDual ℂ E) : MeromorphicOn (φ ∘ f) Ω := by
  intro x hx
  obtain ⟨n, r, F, hr, _, hF, hEq⟩ := hf.exists_cleared hx
  apply MeromorphicAt.iff_eventuallyEq_zpow_smul_analyticAt.mpr
  have hd := vectorHolomorphicOn_weaklyHolomorphic Metric.isOpen_ball hF φ
  refine ⟨-(n : ℤ), φ ∘ F, hd.analyticOnNhd Metric.isOpen_ball x (Metric.mem_ball_self hr), ?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x hr),
    self_mem_nhdsWithin] with y hy hyx
  have hne := pow_ne_zero n (sub_ne_zero.mpr (show y ≠ x from hyx))
  simp [Function.comp_apply, hEq ⟨hy, hyx⟩, zpow_neg, hne]

/-- Paper: Lemma C.5.4.3, p. 973. Two meromorphic functions that agree on a
nonempty disc give the same meromorphic class. -/
theorem IsVectorMeromorphicOn.eqOn_of_eqOn_ball (hΩ : IsOpen Ω) (hconn : IsConnected Ω)
    {g : ℂ → E} {D' : Set ℂ} (hf : IsVectorMeromorphicOn f Ω D)
    (hg : IsVectorMeromorphicOn g Ω D') {z : ℂ} {r : ℝ}
    (hr : 0 < r) (hball : Metric.ball z r ⊆ Ω \ (D ∪ D'))
    (heq : EqOn f g (Metric.ball z r)) :
    hf.toClass hΩ = hg.toClass hΩ := by
  apply (hf.toClass_eq_iff hΩ hg).2
  let := polynormableSpace_separatingDual ℂ E
  intro x hx
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
  intro φ
  let q := (φ ∘ f) - (φ ∘ g)
  have hq : MeromorphicOn q Ω := (hf.meromorphicOn_eval φ).sub (hg.meromorphicOn_eval φ)
  have hz : z ∈ Ω := (hball (Metric.mem_ball_self hr)).1
  have hzero : meromorphicOrderAt q z = ⊤ := meromorphicOrderAt_eq_top_iff.mpr <| by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds z hr)] with y hy
    simp [q, heq hy]
  have hlocal := meromorphicOrderAt_eq_top_iff.mp
    (hq.meromorphicOrderAt_eq_top_of_isPreconnected hconn.isPreconnected hz hx.1 hzero)
  have hc₁ := (φ.continuous.comp_continuousOn hf.2.2.2.1.continuousOn).continuousAt
    (hf.2.2.1.mem_nhds ⟨hx.1, fun h ↦ hx.2 (Or.inl h)⟩)
  have hc₂ := (φ.continuous.comp_continuousOn hg.2.2.2.1.continuousOn).continuousAt
    (hg.2.2.1.mem_nhds ⟨hx.1, fun h ↦ hx.2 (Or.inr h)⟩)
  exact sub_eq_zero.mp (((hc₁.sub hc₂).eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
    (g := (0 : ℂ → ℂ)) continuousAt_const).mp hlocal).eq_of_nhds

section MeromorphicTopology

variable (hΩ : IsOpen Ω)

variable (E) in
/-- Paper: Discussion after Lemma C.5.4.3, p. 973. A fixed-divisor stage consists of
meromorphic classes whose pole orders are bounded by the prescribed locally finite divisor.
The zero-divisor stage is the space of holomorphic functions. -/
def VectorMeromorphicStage (hΩ : IsOpen Ω) (δ : locallyFinsuppWithin Ω ℕ) :=
  ↥(vectorPoleBoundSubmodule (E := E) hΩ univ (fun z ↦ δ z))

variable (δ : locallyFinsuppWithin Ω ℕ)

instance : AddCommGroup (VectorMeromorphicStage E hΩ δ) :=
  inferInstanceAs (AddCommGroup ↥(vectorPoleBoundSubmodule (E := E) hΩ univ (fun z ↦ δ z)))

instance : Module ℂ (VectorMeromorphicStage E hΩ δ) :=
  inferInstanceAs (Module ℂ ↥(vectorPoleBoundSubmodule (E := E) hΩ univ (fun z ↦ δ z)))

/-- Paper: Discussion after Lemma C.5.4.3, p. 973. Forgetting the fixed divisor
includes its stage linearly into the full meromorphic space. -/
def vectorMeromorphicStageIncl :
    VectorMeromorphicStage E hΩ δ →ₗ[ℂ] vectorMeromorphicSpace E hΩ :=
  (vectorPoleBoundSubmodule (E := E) hΩ univ (fun z ↦ δ z)).subtype

/-- Paper: Discussion after Lemma C.5.4.3, p. 973. A fixed-divisor stage carries
uniform convergence on compact subsets of the domain away from the support of the divisor. -/
instance vectorMeromorphicStageUniformSpace : UniformSpace (VectorMeromorphicStage E hΩ δ) :=
  UniformSpace.comap (fun u : VectorMeromorphicStage E hΩ δ ↦
    UniformOnFun.ofFun {K : Set ℂ | IsCompact K ∧ K ⊆ Ω \ δ.support}
      (vectorMeromorphicValue (vectorMeromorphicStageIncl hΩ δ u))) inferInstance

/-- Paper: Discussion after Lemma C.5.4.3, p. 973. Convergence in a stage is tested
on each compact set away from the allowed poles, including all compact subsets of the
domain for the zero divisor. -/
theorem tendsto_vectorMeromorphicStage_iff {ι : Type*} {l : Filter ι}
    (u : ι → VectorMeromorphicStage E hΩ δ) (v : VectorMeromorphicStage E hΩ δ) :
    Tendsto u l (𝓝 v) ↔ ∀ K : Set ℂ, IsCompact K → K ⊆ Ω \ δ.support →
      TendstoUniformlyOn (fun i ↦ vectorMeromorphicValue (vectorMeromorphicStageIncl hΩ δ (u i)))
        (vectorMeromorphicValue (vectorMeromorphicStageIncl hΩ δ v)) l K := by
  let 𝔖 : Set (Set ℂ) := {K : Set ℂ | IsCompact K ∧ K ⊆ Ω \ δ.support}
  let ev : VectorMeromorphicStage E hΩ δ → UniformOnFun ℂ E 𝔖 :=
    fun x ↦ UniformOnFun.ofFun 𝔖 (vectorMeromorphicValue (vectorMeromorphicStageIncl hΩ δ x))
  have hind : (vectorMeromorphicStageUniformSpace hΩ δ).toTopologicalSpace =
      TopologicalSpace.induced ev inferInstance :=
    UniformSpace.toTopologicalSpace_comap
  rw [show (𝓝 v) = Filter.comap ev (𝓝 (ev v)) from by rw [nhds_induced], tendsto_comap_iff,
    UniformOnFun.tendsto_iff_tendstoUniformlyOn]
  exact ⟨fun h K hK hsub ↦ h K ⟨hK, hsub⟩, fun h K hK ↦ h K hK.1 hK.2⟩

/-- Paper: Discussion after Lemma C.5.4.3, p. 973. The Holdgrün topology is the final
locally convex topology for all the inclusions of fixed-divisor stages. -/
instance vectorMeromorphicHoldgrunTopology : TopologicalSpace (vectorMeromorphicSpace E hΩ) :=
  locallyConvexFinalTopology (fun δ : locallyFinsuppWithin Ω ℕ ↦ vectorMeromorphicStageIncl hΩ δ)

omit δ in
/-- Zero meromorphic class has zero filled value everywhere. -/
private theorem vectorMeromorphicValue_zero (w : ℂ) :
    vectorMeromorphicValue (0 : vectorMeromorphicSpace E hΩ) w = 0 := by
  classical
  by_cases hw : w ∈ Ω
  · simp only [vectorMeromorphicValue, dite_eq_left hw]
    exact (vectorMeromorphicCoeffLinearMap (E := E) hΩ ⟨w, hw⟩ 0).map_zero
  · simp [vectorMeromorphicValue, hw]

omit δ in
/-- Filled values add pointwise. -/
private theorem vectorMeromorphicValue_add (u v : vectorMeromorphicSpace E hΩ) (w : ℂ) :
    vectorMeromorphicValue (u + v) w =
      vectorMeromorphicValue u w + vectorMeromorphicValue v w := by
  classical
  by_cases hw : w ∈ Ω
  · simp only [vectorMeromorphicValue, dite_eq_left hw]
    exact (vectorMeromorphicCoeffLinearMap (E := E) hΩ ⟨w, hw⟩ 0).map_add u v
  · simp [vectorMeromorphicValue, hw]

omit δ in
/-- Filled values scale pointwise. -/
private theorem vectorMeromorphicValue_smul (c : ℂ) (u : vectorMeromorphicSpace E hΩ) (w : ℂ) :
    vectorMeromorphicValue (c • u) w = c • vectorMeromorphicValue u w := by
  classical
  by_cases hw : w ∈ Ω
  · simp only [vectorMeromorphicValue, dite_eq_left hw]
    exact (vectorMeromorphicCoeffLinearMap (E := E) hΩ ⟨w, hw⟩ 0).map_smul c u
  · simp [vectorMeromorphicValue, hw]

/-- A class in a fixed-divisor stage has all its actual poles in the divisor support. -/
private theorem vectorMeromorphicStage_poles_subset (u : VectorMeromorphicStage E hΩ δ) :
    vectorMeromorphicPoles (vectorMeromorphicStageIncl hΩ δ u) ⊆ δ.support := by
  intro w ⟨hw, hlt⟩
  have hmem := (mem_vectorPoleBoundSubmodule_iff hΩ univ (fun z ↦ δ z)
    (vectorMeromorphicStageIncl hΩ δ u)).mp u.property ⟨w, hw⟩ (mem_univ _)
  have hlt' : ((-(δ w : ℤ) : ℤ) : WithTop ℤ) < (0 : WithTop ℤ) := hmem.trans_lt hlt
  rw [← WithTop.coe_zero, WithTop.coe_lt_coe] at hlt'
  change δ w ≠ 0
  omega

/-- Around any point of the domain there is a closed disc inside the domain meeting
the support of a locally finite divisor at most at its center. -/
private theorem exists_isolating_closedBall {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (δ : locallyFinsuppWithin Ω ℕ) {z : ℂ} (hz : z ∈ Ω) :
    ∃ r > 0, Metric.closedBall z r ⊆ Ω ∧ Metric.closedBall z r ∩ δ.support ⊆ {z} := by
  obtain ⟨t, ht, hfin⟩ := δ.supportLocallyFiniteWithinDomain z hz
  let F : Set ℂ := (t ∩ δ.support) \ {z}
  have hF_closed : IsClosed F := (hfin.sdiff).isClosed
  have hzF : z ∉ F := fun h ↦ h.2 rfl
  have hnhds : t ∩ Ω ∩ Fᶜ ∈ 𝓝 z :=
    inter_mem (inter_mem ht (hΩ.mem_nhds hz)) (hF_closed.isOpen_compl.mem_nhds hzF)
  obtain ⟨r, hr, hcb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hnhds
  refine ⟨r, hr, fun w hw ↦ (hcb hw).1.2, fun w hw ↦ ?_⟩
  by_contra hne
  exact (hcb hw.1).2 ⟨⟨(hcb hw.1).1.1, hw.2⟩, hne⟩

/-- The complement of a locally finite divisor support in the open domain is open. -/
private theorem vectorMeromorphicStage_isOpen_sdiff_support {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (δ : locallyFinsuppWithin Ω ℕ) : IsOpen (Ω \ δ.support) := by
  refine isOpen_iff_mem_nhds.mpr fun z hz ↦ ?_
  obtain ⟨r, hr, hcb, hisol⟩ := exists_isolating_closedBall hΩ δ hz.1
  refine Filter.mem_of_superset (Metric.closedBall_mem_nhds z hr) fun w hw ↦ ⟨hcb hw, ?_⟩
  intro hws
  have hwz : w = z := mem_singleton_iff.mp (hisol ⟨hw, hws⟩)
  exact hz.2 (hwz ▸ hws)

/-- The filled representative of a stage element is holomorphic off the divisor support. -/
private theorem vectorMeromorphicStage_value_holomorphic (u : VectorMeromorphicStage E hΩ δ) :
    VectorHolomorphicOn (vectorMeromorphicValue (vectorMeromorphicStageIncl hΩ δ u))
      (Ω \ δ.support) := by
  obtain ⟨hmer, _⟩ := vectorMeromorphicValue_represents (vectorMeromorphicStageIncl hΩ δ u)
  exact hmer.2.2.2.1.mono (sdiff_subset_sdiff Subset.rfl (vectorMeromorphicStage_poles_subset hΩ δ u))

/-- On a half-radius closed disc, any continuous seminorm of a holomorphic function
is bounded by twice its supremum on the outer circle. -/
private theorem vectorHolomorphicOn_seminorm_le_two_mul_sphere {g : ℂ → E} {z : ℂ} {r : ℝ}
    (hr : 0 < r) {U : Set ℂ} (hU : IsOpen U) (hcb : Metric.closedBall z r ⊆ U)
    (hg : VectorHolomorphicOn g U) (p : Seminorm ℂ E) (hp : Continuous p)
    {w : ℂ} (hw : w ∈ Metric.closedBall z (r / 2)) :
    p (g w) ≤ 2 * ⨆ ξ : Metric.sphere z r, p (g ξ) := by
  obtain ⟨φ, hφ_le, hφ_eq⟩ := exists_dual_norm_eq_seminorm p hp (g w)
  let M : ℝ := ⨆ ξ : Metric.sphere z r, p (g ξ)
  have hcont : Continuous (fun ξ : Metric.sphere z r ↦ p (g ξ)) :=
    (hp.comp_continuousOn (WeaklyHolomorphicOn.continuousOn_of_open hU g
      (vectorHolomorphicOn_weaklyHolomorphic hU hg))).comp_continuous
        continuous_subtype_val (fun ξ ↦ hcb (Metric.sphere_subset_closedBall ξ.property))
  have : CompactSpace (Metric.sphere z r) := isCompact_iff_compactSpace.mp (isCompact_sphere z r)
  have hbdd : BddAbove (range fun ξ : Metric.sphere z r ↦ p (g ξ)) :=
    (isCompact_range hcont).bddAbove
  have hw_ball : w ∈ Metric.ball z r := by
    rw [Metric.mem_ball]
    have := Metric.mem_closedBall.mp hw
    linarith
  have hcauchy := ((vectorHolomorphicOn_weaklyHolomorphic hU hg φ).mono hcb).circleIntegral_sub_inv_smul hw_ball
  simp only [Function.comp_apply] at hcauchy
  have hbound : ∀ ξ ∈ Metric.sphere z r, ‖(ξ - w)⁻¹ • φ (g ξ)‖ ≤ (r / 2)⁻¹ * M := by
    intro ξ hξ
    have hdist : r / 2 ≤ ‖ξ - w‖ := by
      have h1 : dist ξ z ≤ dist ξ w + dist w z := dist_triangle ξ w z
      rw [Metric.mem_sphere.mp hξ, dist_eq_norm] at h1
      have h2 : dist w z ≤ r / 2 := Metric.mem_closedBall.mp hw
      linarith
    rw [norm_smul, norm_inv]
    refine mul_le_mul (inv_anti₀ (half_pos hr) hdist)
      ((hφ_le (g ξ)).trans (le_ciSup hbdd ⟨ξ, hξ⟩)) (norm_nonneg _) (inv_nonneg.mpr (half_pos hr).le)
  have hint := circleIntegral.norm_integral_le_of_norm_le_const hr.le hbound
  rw [hcauchy, norm_smul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, hφ_eq] at hint
  have hpi : 0 < 2 * Real.pi := by positivity
  have hrhs : 2 * Real.pi * r * ((r / 2)⁻¹ * M) = 2 * Real.pi * (2 * M) := by
    field_simp [hr.ne']
  rw [hrhs] at hint
  exact le_of_mul_le_mul_left hint hpi

/-- Each continuous seminorm of any Laurent coefficient is controlled by the supremum
of the seminorm on an isolating circle in the stage. -/
private theorem vectorMeromorphicStage_coeff_bound (z : Ω) {r : ℝ} (hr : 0 < r)
    (hdisc : Metric.closedBall (z : ℂ) r ⊆ Ω)
    (hisol : Metric.closedBall (z : ℂ) r ∩ δ.support ⊆ {(z : ℂ)})
    (p : Seminorm ℂ E) (hp : Continuous p) (u : VectorMeromorphicStage E hΩ δ) (k : ℤ) :
    let v := vectorMeromorphicStageIncl hΩ δ u
    p (vectorMeromorphicCoeff v z k) ≤ r ^ (-k) *
      ⨆ w : Metric.sphere (z : ℂ) r, p (vectorMeromorphicValue v w) := by
  let v := vectorMeromorphicStageIncl hΩ δ u
  obtain ⟨φ, hφ_le, hφ_eq⟩ := exists_dual_norm_eq_seminorm p hp (vectorMeromorphicCoeff v z k)
  obtain ⟨hmer, hclass⟩ := vectorMeromorphicValue_represents v
  let hL := (hmer.existsUnique_laurentSeries hΩ z.property).exists
  let a := hL.choose
  have ha : HasVectorLaurentSeriesAt (vectorMeromorphicValue v) (z : ℂ) a := hL.choose_spec
  obtain ⟨N, r₀, hr₀, hzero, hconv⟩ := ha
  have hak : vectorMeromorphicCoeff v z k = a k := by
    have h1 := (hmer.coeff_toClass hΩ z k).symm.trans
      (congrArg (fun x ↦ vectorMeromorphicCoeff x z k) hclass)
    exact h1.symm
  let ρ := min r r₀ / 2
  have hρ : 0 < ρ := half_pos (lt_min hr hr₀)
  have hρr : ρ < r := (half_lt_self (lt_min hr hr₀)).trans_le (min_le_left _ _)
  have hρr₀ : ρ < r₀ := (half_lt_self (lt_min hr hr₀)).trans_le (min_le_right _ _)
  have hsmall := HasVectorLaurentSeriesAt.circleIntegral_coeff hρ hρr₀ hzero hconv φ k
  have hU_open : IsOpen (Ω \ δ.support) := vectorMeromorphicStage_isOpen_sdiff_support hΩ δ
  have hhol_v : VectorHolomorphicOn (vectorMeromorphicValue v) (Ω \ δ.support) :=
    vectorMeromorphicStage_value_holomorphic hΩ δ u
  have hφ_hol : DifferentiableOn ℂ (φ ∘ vectorMeromorphicValue v) (Ω \ δ.support) :=
    vectorHolomorphicOn_weaklyHolomorphic hU_open hhol_v φ
  have hann_sub : Metric.closedBall (z : ℂ) r \ Metric.ball (z : ℂ) ρ ⊆ Ω \ δ.support := by
    intro w hw
    have hwz : w ≠ (z : ℂ) := by
      rintro rfl
      exact hw.2 (Metric.mem_ball_self hρ)
    refine ⟨hdisc hw.1, fun hws ↦ hwz (mem_singleton_iff.mp (hisol ⟨hw.1, hws⟩))⟩
  have hker_diff : DifferentiableOn ℂ
      (fun w ↦ (w - (z : ℂ)) ^ (-k - 1) * φ (vectorMeromorphicValue v w))
      ((Ω \ δ.support) \ {(z : ℂ)}) := by
    have h1 : DifferentiableOn ℂ (fun w ↦ (w - (z : ℂ)) ^ (-k - 1)) ((Ω \ δ.support) \ {(z : ℂ)}) :=
      fun w hw ↦ by
        simpa [Function.comp_def] using
          ((hasDerivAt_zpow (-k - 1) (w - (z : ℂ)) (Or.inl (sub_ne_zero.mpr hw.2))).comp
            w ((hasDerivAt_id w).sub_const (z : ℂ))).differentiableAt.differentiableWithinAt
    exact h1.fun_mul (hφ_hol.mono sdiff_subset)
  have hann_sub' : Metric.closedBall (z : ℂ) r \ Metric.ball (z : ℂ) ρ ⊆ (Ω \ δ.support) \ {(z : ℂ)} := by
    intro w hw
    exact ⟨hann_sub hw, fun h ↦ hw.2 (h ▸ Metric.mem_ball_self hρ)⟩
  have heq_int : (∮ w in C((z : ℂ), r), (w - (z : ℂ)) ^ (-k - 1) * φ (vectorMeromorphicValue v w)) =
      ∮ w in C((z : ℂ), ρ), (w - (z : ℂ)) ^ (-k - 1) * φ (vectorMeromorphicValue v w) := by
    refine Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable hρ hρr.le
      Set.countable_empty (hker_diff.continuousOn.mono hann_sub') fun w hw ↦ ?_
    have hmem : w ∈ (Ω \ δ.support) \ {(z : ℂ)} :=
      hann_sub' ⟨Metric.ball_subset_closedBall hw.1.1, fun hb ↦ hw.1.2 (Metric.ball_subset_closedBall hb)⟩
    exact hker_diff.differentiableAt ((hU_open.sdiff isClosed_singleton).mem_nhds hmem)
  have hcircle : (∮ w in C((z : ℂ), r), (w - (z : ℂ)) ^ (-k - 1) * φ (vectorMeromorphicValue v w)) =
      (2 * (Real.pi : ℂ) * Complex.I) * φ (vectorMeromorphicCoeff v z k) := by
    rw [heq_int, hsmall, hak]
  let M : ℝ := ⨆ w : Metric.sphere (z : ℂ) r, p (vectorMeromorphicValue v w)
  have hsp_sub : Metric.sphere (z : ℂ) r ⊆ Ω \ δ.support := fun w hw ↦
    hann_sub ⟨Metric.sphere_subset_closedBall hw, by
      rw [Metric.mem_ball, Metric.mem_sphere.mp hw]; exact hρr.not_gt⟩
  have hcont : Continuous (fun w : Metric.sphere (z : ℂ) r ↦ p (vectorMeromorphicValue v w)) :=
    (hp.comp_continuousOn (WeaklyHolomorphicOn.continuousOn_of_open hU_open _
      (vectorHolomorphicOn_weaklyHolomorphic hU_open hhol_v))).comp_continuous
        continuous_subtype_val (fun w ↦ hsp_sub w.property)
  have : CompactSpace (Metric.sphere (z : ℂ) r) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have hbdd : BddAbove (range fun w : Metric.sphere (z : ℂ) r ↦ p (vectorMeromorphicValue v w)) :=
    (isCompact_range hcont).bddAbove
  have hbound : ∀ w ∈ Metric.sphere (z : ℂ) r,
      ‖(w - (z : ℂ)) ^ (-k - 1) * φ (vectorMeromorphicValue v w)‖ ≤ r ^ (-k - 1) * M := by
    intro w hw
    have hnorm : ‖w - (z : ℂ)‖ = r := by simpa only [dist_eq_norm] using Metric.mem_sphere.mp hw
    rw [norm_mul, norm_zpow, hnorm]
    exact mul_le_mul_of_nonneg_left
      ((hφ_le (vectorMeromorphicValue v w)).trans (le_ciSup hbdd ⟨w, hw⟩)) (zpow_nonneg hr.le _)
  have hint := circleIntegral.norm_integral_le_of_norm_le_const hr.le hbound
  rw [hcircle, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, hφ_eq] at hint
  have hpi : 0 < 2 * Real.pi := by positivity
  have hexp : r * r ^ (-k - 1) = r ^ (-k) := by
    rw [← zpow_one_add₀ hr.ne']
    congr 1; omega
  have hrhs : 2 * Real.pi * r * (r ^ (-k - 1) * M) = 2 * Real.pi * (r ^ (-k) * M) := by
    calc 2 * Real.pi * r * (r ^ (-k - 1) * M)
        = 2 * Real.pi * ((r * r ^ (-k - 1)) * M) := by ring
      _ = 2 * Real.pi * (r ^ (-k) * M) := by rw [hexp]
  rw [hrhs] at hint
  exact le_of_mul_le_mul_left hint hpi

/-- Local basis of zero neighborhoods in a fixed-divisor stage via compact sets
off the divisor support, continuous seminorms on the range, and positive radii. -/
private theorem vectorMeromorphicStage_hasBasis_zero :
    (𝓝 (0 : VectorMeromorphicStage E hΩ δ)).HasBasis
      (fun t : Set ℂ × {p : Seminorm ℂ E // Continuous p} × ℝ ↦
        (IsCompact t.1 ∧ t.1 ⊆ Ω \ δ.support) ∧ 0 < t.2.2)
      (fun t ↦ {u : VectorMeromorphicStage E hΩ δ |
        ∀ w ∈ t.1, t.2.1.val (vectorMeromorphicValue (vectorMeromorphicStageIncl hΩ δ u) w) < t.2.2}) := by
  let 𝔖 : Set (Set ℂ) := {K : Set ℂ | IsCompact K ∧ K ⊆ Ω \ δ.support}
  have h𝔖_ne : 𝔖.Nonempty := ⟨∅, isCompact_empty, empty_subset _⟩
  have h𝔖_dir : DirectedOn (· ⊆ ·) 𝔖 := fun K₁ hK₁ K₂ hK₂ ↦
    ⟨K₁ ∪ K₂, ⟨hK₁.1.union hK₂.1, union_subset hK₁.2 hK₂.2⟩, subset_union_left, subset_union_right⟩
  let ev : VectorMeromorphicStage E hΩ δ → UniformOnFun ℂ E 𝔖 :=
    fun x ↦ UniformOnFun.ofFun 𝔖 (vectorMeromorphicValue (vectorMeromorphicStageIncl hΩ δ x))
  have hnhds_eq : (𝓝 (0 : VectorMeromorphicStage E hΩ δ)) = Filter.comap ev (𝓝 (ev 0)) := by
    rw [nhds_induced]
  rw [hnhds_eq]
  have hE_unif : (uniformity E).HasBasis
      (fun pr : {p : Seminorm ℂ E // Continuous p} × ℝ ↦ 0 < pr.2)
      (fun pr ↦ {x : E × E | pr.1.val (x.2 - x.1) < pr.2}) := by
    have : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
    rw [uniformity_eq_comap_nhds_zero' E]
    refine ((PolynormableSpace.hasBasis_zero_ball ℂ E).comap (fun x : E × E ↦ x.2 + -x.1)).to_hasBasis ?_ ?_
    · intro p hp
      exact ⟨(⟨p, hp⟩, 1), one_pos, fun x hx ↦ by simpa [Seminorm.mem_ball_zero, sub_eq_add_neg] using hx⟩
    · rintro ⟨⟨p, hp⟩, ε⟩ hε
      have hmem : p.ball 0 ε ∈ 𝓝 (0 : E) := Seminorm.ball_mem_nhds hp hε
      obtain ⟨q, hq, hq_sub⟩ := (PolynormableSpace.hasBasis_zero_ball ℂ E).mem_iff.mp hmem
      exact ⟨q, hq, fun x hx ↦ by simpa [Seminorm.mem_ball_zero, sub_eq_add_neg] using hq_sub hx⟩
  have hU_basis := UniformOnFun.hasBasis_uniformity_of_basis ℂ E 𝔖 h𝔖_ne h𝔖_dir hE_unif
  have hN_basis := (nhds_basis_uniformity (x := ev 0) hU_basis).comap ev
  refine hN_basis.to_hasBasis ?_ ?_
  · rintro ⟨K, ⟨p, ε⟩⟩ ⟨hK, hε⟩
    refine ⟨(K, p, ε), ⟨hK, hε⟩, fun u hu w hw ↦ ?_⟩
    have h0 : vectorMeromorphicValue (0 : vectorMeromorphicSpace E hΩ) w = 0 :=
      vectorMeromorphicValue_zero hΩ w
    change p.val (vectorMeromorphicValue (vectorMeromorphicStageIncl hΩ δ 0) w -
      vectorMeromorphicValue (vectorMeromorphicStageIncl hΩ δ u) w) < ε
    rw [map_zero, h0, zero_sub, map_neg_eq_map]
    exact hu w hw
  · rintro ⟨K, p, ε⟩ ⟨hK, hε⟩
    refine ⟨(K, (p, ε)), ⟨hK, hε⟩, fun u hu w hw ↦ ?_⟩
    have h0 : vectorMeromorphicValue (0 : vectorMeromorphicSpace E hΩ) w = 0 :=
      vectorMeromorphicValue_zero hΩ w
    have h1 : p.val (vectorMeromorphicValue (vectorMeromorphicStageIncl hΩ δ 0) w -
        vectorMeromorphicValue (vectorMeromorphicStageIncl hΩ δ u) w) < ε := hu w hw
    rw [map_zero, h0, zero_sub, map_neg_eq_map] at h1
    exact h1

/-- The stage uniformity respects its additive group (available before the public instance). -/
private theorem vectorMeromorphicStage_isUniformAddGroup_aux :
    IsUniformAddGroup (VectorMeromorphicStage E hΩ δ) := by
  classical
  let : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
  let K := {s : Set ℂ | IsCompact s ∧ s ⊆ Ω \ δ.support}
  let ev : VectorMeromorphicStage E hΩ δ →+ UniformOnFun ℂ E K :=
    { toFun := fun u ↦ UniformOnFun.ofFun K
        (vectorMeromorphicValue (vectorMeromorphicStageIncl hΩ δ u))
      map_zero' := by
        apply (UniformOnFun.toFun K).injective
        funext w
        change vectorMeromorphicValue (vectorMeromorphicStageIncl hΩ δ 0) w = 0
        rw [map_zero, vectorMeromorphicValue_zero]
      map_add' := fun u v ↦ by
        apply (UniformOnFun.toFun K).injective
        funext w
        change vectorMeromorphicValue (vectorMeromorphicStageIncl hΩ δ (u + v)) w =
          vectorMeromorphicValue (vectorMeromorphicStageIncl hΩ δ u) w +
          vectorMeromorphicValue (vectorMeromorphicStageIncl hΩ δ v) w
        rw [map_add, vectorMeromorphicValue_add] }
  exact IsUniformAddGroup.comap ev

/-- Every Laurent coefficient map is continuous on every fixed-divisor stage. -/
private theorem vectorMeromorphicStage_continuous_coeff (z : Ω) (k : ℤ) :
    Continuous ((vectorMeromorphicCoeffLinearMap (E := E) hΩ z k).comp
      (vectorMeromorphicStageIncl hΩ δ)) := by
  have : IsUniformAddGroup (VectorMeromorphicStage E hΩ δ) :=
    vectorMeromorphicStage_isUniformAddGroup_aux hΩ δ
  let L := (vectorMeromorphicCoeffLinearMap (E := E) hΩ z k).comp
    (vectorMeromorphicStageIncl hΩ δ)
  refine continuous_of_continuousAt_zero L.toAddMonoidHom ?_
  rw [ContinuousAt, map_zero]
  refine ((vectorMeromorphicStage_hasBasis_zero hΩ δ).tendsto_iff
    (PolynormableSpace.hasBasis_zero_ball ℂ E)).mpr fun p hp ↦ ?_
  obtain ⟨r, hr, hdisc, hisol⟩ := exists_isolating_closedBall hΩ δ z.property
  have hsp_sub : Metric.sphere (z : ℂ) r ⊆ Ω \ δ.support := fun w hw ↦
    ⟨hdisc (Metric.sphere_subset_closedBall hw), fun hws ↦
      Metric.ne_of_mem_sphere hw hr.ne' (mem_singleton_iff.mp (hisol ⟨Metric.sphere_subset_closedBall hw, hws⟩))⟩
  let c : ℝ := 2 * r ^ (-k)
  have hc : 0 < c := by positivity
  refine ⟨(Metric.sphere (z : ℂ) r, ⟨p, hp⟩, c⁻¹),
    ⟨⟨isCompact_sphere _ _, hsp_sub⟩, inv_pos.mpr hc⟩, fun u hu ↦ ?_⟩
  rw [Seminorm.mem_ball_zero]
  have hbd := vectorMeromorphicStage_coeff_bound hΩ δ z hr hdisc hisol p hp u k
  have hsup : (⨆ w : Metric.sphere (z : ℂ) r, p (vectorMeromorphicValue (vectorMeromorphicStageIncl hΩ δ u) w)) ≤
      c⁻¹ :=
    Real.iSup_le (fun w ↦ (hu w.val w.property).le) (inv_nonneg.mpr hc.le)
  calc p (L u)
      ≤ r ^ (-k) * ⨆ w : Metric.sphere (z : ℂ) r,
          p (vectorMeromorphicValue (vectorMeromorphicStageIncl hΩ δ u) w) := hbd
    _ ≤ r ^ (-k) * c⁻¹ := mul_le_mul_of_nonneg_left hsup (zpow_nonneg hr.le _)
    _ = 1 / 2 := by dsimp [c]; field_simp [(zpow_pos hr (-k)).ne']
    _ < 1 := by norm_num

omit δ in
/-- Every Laurent coefficient map is continuous in the Holdgrün topology. -/
private theorem continuous_vectorMeromorphicCoeff (z : Ω) (k : ℤ) :
    Continuous (vectorMeromorphicCoeffLinearMap (E := E) hΩ z k) := by
  have hD : WithSeminorms (Subtype.val :
      {p : Seminorm ℂ (vectorMeromorphicSpace E hΩ) //
        ∀ δ : locallyFinsuppWithin Ω ℕ, Continuous (p ∘ vectorMeromorphicStageIncl hΩ δ)} →
      Seminorm ℂ (vectorMeromorphicSpace E hΩ)) := ⟨rfl⟩
  let := hD.isTopologicalAddGroup
  exact (PolynormableSpace.withSeminorms ℂ E).continuous_of_continuous_comp
    (vectorMeromorphicCoeffLinearMap (E := E) hΩ z k) fun p ↦
    hD.continuous_seminorm ⟨p.val.comp (vectorMeromorphicCoeffLinearMap (E := E) hΩ z k),
      fun δ ↦ p.property.comp (vectorMeromorphicStage_continuous_coeff hΩ δ z k)⟩

/-- Power-series tail representation of the Weierstrass elementary factor on the disc of radius `3/4`:
the tail is holomorphic, bounded by `2 ‖u‖^(n+1)` on `‖u‖ ≤ 1/2`, and its exponential equals
`(1 - u) * exp (∑_{j=1}^n u^j / j)`. -/
private theorem weierstrass_tail_properties (n : ℕ) :
    let g (u : ℂ) : ℂ := - ∑' k : ℕ, u ^ (n + 1 + k) / ((n + 1 + k : ℕ) : ℂ)
    DifferentiableOn ℂ g (Metric.ball 0 (3 / 4)) ∧
    (∀ u : ℂ, ‖u‖ ≤ 1 / 2 → ‖g u‖ ≤ 2 * ‖u‖ ^ (n + 1)) ∧
    (∀ u ∈ Metric.ball (0 : ℂ) (3 / 4),
      (1 - u) * Complex.exp (∑ j ∈ Finset.range n, u ^ (j + 1) / ((j + 1 : ℕ) : ℂ)) =
        Complex.exp (g u)) := by
  intro g
  have hterm_le (m : ℕ) {r : ℝ} (hr0 : 0 ≤ r) {u : ℂ} (hu : ‖u‖ ≤ r) (k : ℕ) :
      ‖u ^ (m + 1 + k) / ((m + 1 + k : ℕ) : ℂ)‖ ≤ r ^ (m + 1 + k) := by
    rw [norm_div, norm_pow, Complex.norm_natCast]
    have hge : (1 : ℝ) ≤ (m + 1 + k : ℕ) := by exact_mod_cast (by omega : 1 ≤ m + 1 + k)
    calc ‖u‖ ^ (m + 1 + k) / (m + 1 + k : ℕ)
        ≤ ‖u‖ ^ (m + 1 + k) / 1 :=
          div_le_div_of_nonneg_left (pow_nonneg (norm_nonneg _) _) one_pos hge
      _ = ‖u‖ ^ (m + 1 + k) := div_one _
      _ ≤ r ^ (m + 1 + k) := pow_le_pow_left₀ (norm_nonneg _) hu _
  have hsumm_r (m : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
      Summable (fun k : ℕ ↦ r ^ (m + 1 + k)) := by
    have : (fun k : ℕ ↦ r ^ (m + 1 + k)) = fun k ↦ r ^ (m + 1) * r ^ k := by
      ext k; rw [pow_add]
    rw [this]
    exact (summable_geometric_of_lt_one hr0 hr1).mul_left _
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 (3 / 4)) := by
    refine (Complex.differentiableOn_tsum_of_summable_norm
      (hsumm_r n (r := 3 / 4) (by norm_num) (by norm_num))
      (fun k ↦ ((differentiable_id.pow _).div_const _).differentiableOn)
      Metric.isOpen_ball
      (fun k u hu ↦ hterm_le n (r := 3 / 4) (by norm_num) (le_of_lt (by simpa using hu)) k)).neg
  have hg_bound : ∀ u : ℂ, ‖u‖ ≤ 1 / 2 → ‖g u‖ ≤ 2 * ‖u‖ ^ (n + 1) := by
    intro u hu
    rw [show g u = - ∑' k : ℕ, u ^ (n + 1 + k) / ((n + 1 + k : ℕ) : ℂ) from rfl, norm_neg]
    have hs : Summable (fun k : ℕ ↦ ‖u‖ ^ (n + 1 + k)) :=
      hsumm_r n (norm_nonneg u) (hu.trans_lt (by norm_num))
    have hnorm_s : Summable (fun k : ℕ ↦ ‖u ^ (n + 1 + k) / ((n + 1 + k : ℕ) : ℂ)‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ hterm_le n (norm_nonneg u) le_rfl k) hs
    calc ‖∑' k : ℕ, u ^ (n + 1 + k) / ((n + 1 + k : ℕ) : ℂ)‖
        ≤ ∑' k : ℕ, ‖u ^ (n + 1 + k) / ((n + 1 + k : ℕ) : ℂ)‖ := norm_tsum_le_tsum_norm hnorm_s
      _ ≤ ∑' k : ℕ, ‖u‖ ^ (n + 1 + k) :=
        hnorm_s.tsum_le_tsum (fun k ↦ hterm_le n (norm_nonneg u) le_rfl k) hs
      _ = ‖u‖ ^ (n + 1) * ∑' k : ℕ, ‖u‖ ^ k := by
        simp_rw [pow_add, tsum_mul_left]
      _ = ‖u‖ ^ (n + 1) * (1 - ‖u‖)⁻¹ := by
        rw [tsum_geometric_of_lt_one (norm_nonneg u) (hu.trans_lt (by norm_num))]
      _ ≤ ‖u‖ ^ (n + 1) * 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (norm_nonneg u) _)
        rw [inv_le_comm₀ (by linarith) (by norm_num)]
        linarith
      _ = 2 * ‖u‖ ^ (n + 1) := mul_comm _ _
  have hfactor : ∀ u ∈ Metric.ball (0 : ℂ) (3 / 4),
      (1 - u) * Complex.exp (∑ j ∈ Finset.range n, u ^ (j + 1) / ((j + 1 : ℕ) : ℂ)) =
        Complex.exp (g u) := by
    let S (u : ℂ) : ℂ := ∑' k : ℕ, u ^ (k + 1) / ((k + 1 : ℕ) : ℂ)
    have hS_summ (u : ℂ) (hu : u ∈ Metric.ball (0 : ℂ) (3 / 4)) :
        Summable (fun k : ℕ ↦ u ^ (k + 1) / ((k + 1 : ℕ) : ℂ)) := by
      refine Summable.of_norm_bounded (hsumm_r 0 (r := 3 / 4) (by norm_num) (by norm_num)) fun k ↦ ?_
      have h1 := hterm_le 0 (r := 3 / 4) (by norm_num) (le_of_lt (by simpa using hu)) k
      simpa [zero_add, add_comm] using h1
    have hS_diff : DifferentiableOn ℂ S (Metric.ball 0 (3 / 4)) := by
      refine Complex.differentiableOn_tsum_of_summable_norm
        (hsumm_r 0 (r := 3 / 4) (by norm_num) (by norm_num))
        (fun k ↦ ((differentiable_id.pow _).div_const _).differentiableOn)
        Metric.isOpen_ball fun k u hu ↦ ?_
      have h1 := hterm_le 0 (r := 3 / 4) (by norm_num) (le_of_lt (by simpa using hu)) k
      simpa [zero_add, add_comm] using h1
    have hS_deriv (u : ℂ) (hu : u ∈ Metric.ball (0 : ℂ) (3 / 4)) :
        HasDerivAt S (1 - u)⁻¹ u := by
      have hhs := Complex.hasSum_deriv_of_summable_norm
        (F := fun (k : ℕ) (w : ℂ) ↦ w ^ (k + 1) / ((k + 1 : ℕ) : ℂ))
        (hsumm_r 0 (r := 3 / 4) (by norm_num) (by norm_num))
        (fun k ↦ ((differentiable_id.pow _).div_const _).differentiableOn)
        Metric.isOpen_ball
        (fun k w hw ↦ by
          have h1 := hterm_le 0 (r := 3 / 4) (by norm_num) (le_of_lt (by simpa using hw)) k
          simpa [zero_add, add_comm] using h1) hu
      have hterm_d (k : ℕ) : deriv (fun w : ℂ ↦ w ^ (k + 1) / ((k + 1 : ℕ) : ℂ)) u = u ^ k := by
        have hd : HasDerivAt (fun w : ℂ ↦ w ^ (k + 1) / ((k + 1 : ℕ) : ℂ)) (u ^ k) u := by
          convert (hasDerivAt_pow (k + 1) u).div_const ((k + 1 : ℕ) : ℂ) using 1
          have hne : ((k + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
          simp only [add_tsub_cancel_right]
          field_simp [hne]
        exact hd.deriv
      simp_rw [hterm_d] at hhs
      have hgeom : HasSum (fun k : ℕ ↦ u ^ k) (1 - u)⁻¹ :=
        hasSum_geometric_of_norm_lt_one (lt_trans (by simpa using hu) (by norm_num))
      have hderiv_eq : deriv S u = (1 - u)⁻¹ := hhs.unique hgeom
      rw [← hderiv_eq]
      exact (hS_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hu)).hasDerivAt
    let Φ (u : ℂ) : ℂ := (1 - u) * Complex.exp (S u)
    have hΦ_deriv (u : ℂ) (hu : u ∈ Metric.ball (0 : ℂ) (3 / 4)) : deriv Φ u = 0 := by
      have h1 : HasDerivAt (fun w : ℂ ↦ 1 - w) (-1) u := (hasDerivAt_id u).const_sub 1
      have h2 : HasDerivAt (fun w : ℂ ↦ Complex.exp (S w)) (Complex.exp (S u) * (1 - u)⁻¹) u :=
        (hS_deriv u hu).cexp
      have hprod := h1.fun_mul h2
      have hne : 1 - u ≠ 0 := sub_ne_zero.mpr fun heq ↦ by
        have : ‖u‖ < 3 / 4 := by simpa using hu
        rw [← heq, norm_one] at this; linarith
      rw [hprod.deriv]
      field_simp [hne]
      ring
    have hΦ_const : ∀ u ∈ Metric.ball (0 : ℂ) (3 / 4), Φ u = 1 := by
      intro u hu
      have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) (3 / 4) := Metric.mem_ball_self (by norm_num)
      have hdiff : ∀ w ∈ Metric.ball (0 : ℂ) (3 / 4), DifferentiableAt ℂ Φ w := fun w hw ↦
        ((differentiableAt_const 1).sub differentiableAt_id).mul
          (hS_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hw)).cexp
      have hle := (convex_ball (0 : ℂ) (3 / 4)).norm_image_sub_le_of_norm_deriv_le
        hdiff (fun w hw ↦ by rw [hΦ_deriv w hw, norm_zero]) h0 hu
      rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hle
      have hΦ0 : Φ 0 = 1 := by
        simp only [Φ, S, sub_zero, one_mul]
        have : (∑' k : ℕ, (0 : ℂ) ^ (k + 1) / ((k + 1 : ℕ) : ℂ)) = 0 := by
          simp [zero_pow (Nat.succ_ne_zero _)]
        rw [this, Complex.exp_zero]
      exact hle.trans hΦ0
    intro u hu
    have hS_split : S u = (∑ j ∈ Finset.range n, u ^ (j + 1) / ((j + 1 : ℕ) : ℂ)) - g u := by
      have hsplit := (hS_summ u hu).sum_add_tsum_nat_add n
      dsimp only [S, g]
      rw [sub_neg_eq_add, ← hsplit]
      congr 1
      refine tsum_congr fun k ↦ ?_
      have hexp : k + n + 1 = n + 1 + k := by omega
      rw [hexp]
    have h1 := hΦ_const u hu
    dsimp only [Φ] at h1
    rw [hS_split, Complex.exp_sub, div_eq_mul_inv, ← Complex.exp_neg, ← mul_assoc] at h1
    calc (1 - u) * Complex.exp (∑ j ∈ Finset.range n, u ^ (j + 1) / ((j + 1 : ℕ) : ℂ))
        = (1 - u) * Complex.exp (∑ j ∈ Finset.range n, u ^ (j + 1) / ((j + 1 : ℕ) : ℂ)) *
            Complex.exp (-g u) * Complex.exp (g u) := by
          rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
      _ = 1 * Complex.exp (g u) := by rw [h1]
      _ = Complex.exp (g u) := one_mul _
  exact ⟨hg_diff, hg_bound, hfactor⟩

/-- Every compact subset of the domain meets the support of a locally finite divisor
in finitely many points. -/
private theorem locallyFinsuppWithin_finite_inter_compact {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (δ : locallyFinsuppWithin Ω ℕ) {K : Set ℂ} (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    (K ∩ δ.support).Finite := by
  classical
  have hcov : ∀ z ∈ K, ∃ r > 0, Metric.ball z r ∩ δ.support ⊆ {z} := by
    intro z hz
    obtain ⟨r, hr, _, hisol⟩ := exists_isolating_closedBall hΩ δ (hKΩ hz)
    exact ⟨r, hr, (inter_subset_inter_left _ Metric.ball_subset_closedBall).trans hisol⟩
  choose r hr hisol using fun z : K ↦ hcov z.val z.property
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun z : K ↦ Metric.ball z.val (r z))
    (fun _ ↦ Metric.isOpen_ball) (fun w hw ↦ mem_iUnion.mpr ⟨⟨w, hw⟩, Metric.mem_ball_self (hr ⟨w, hw⟩)⟩)
  refine (s.image Subtype.val).finite_toSet.subset ?_
  rintro w ⟨hwK, hws⟩
  obtain ⟨z, hzs, hwz⟩ := mem_iUnion₂.mp (hs hwK)
  have heq : w = z.val := mem_singleton_iff.mp (hisol z ⟨hwz, hws⟩)
  exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨z, hzs, heq.symm⟩)

/-- Weierstrass theorem on an arbitrary open subset `Ω ⊆ ℂ`: every locally finite
nonnegative divisor is the zero divisor of a holomorphic function on `Ω`. -/
private theorem exists_holomorphic_with_divisor {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (δ : locallyFinsuppWithin Ω ℕ) :
    ∃ ψ : ℂ → ℂ, DifferentiableOn ℂ ψ Ω ∧
      ∀ z ∈ Ω, analyticOrderAt ψ z = (δ z : ENat) := by
  classical
  have hprod_order : ∀ (s : Finset ℕ) (F : ℕ → ℂ → ℂ) (z : ℂ),
      (∀ i ∈ s, AnalyticAt ℂ (F i) z) →
      analyticOrderAt (fun w ↦ ∏ i ∈ s, F i w) z = ∑ i ∈ s, analyticOrderAt (F i) z := by
    intro s F z hF
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty, Finset.sum_empty]
      exact analyticOrderAt_eq_zero.mpr (Or.inr one_ne_zero)
    | @insert a s ha ih =>
      have hFa : AnalyticAt ℂ (F a) z := hF a (Finset.mem_insert_self a s)
      have hFs : AnalyticAt ℂ (fun w ↦ ∏ i ∈ s, F i w) z :=
        Finset.analyticAt_fun_prod s fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
      have heq : (fun w ↦ ∏ i ∈ insert a s, F i w) = (F a) * (fun w ↦ ∏ i ∈ s, F i w) := by
        ext w; simp [Finset.prod_insert ha]
      rw [heq, analyticOrderAt_mul hFa hFs, Finset.sum_insert ha,
        ih (fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))]
  by_cases hfin : δ.support.Finite
  · let S : Finset ℂ := hfin.toFinset
    have hprod_diff : ∀ T : Finset ℂ, Differentiable ℂ (fun w : ℂ ↦ ∏ a ∈ T, (w - a) ^ (δ a)) := by
      intro T
      induction T using Finset.induction_on with
      | empty => simp
      | @insert a T ha ih =>
        have heq : (fun w : ℂ ↦ ∏ b ∈ insert a T, (w - b) ^ (δ b)) =
            fun w ↦ (w - a) ^ (δ a) * ∏ b ∈ T, (w - b) ^ (δ b) := by
          ext w; exact Finset.prod_insert ha
        rw [heq]
        exact ((differentiable_id.sub_const a).pow (δ a)).fun_mul ih
    refine ⟨fun w ↦ ∏ a ∈ S, (w - a) ^ (δ a), (hprod_diff S).differentiableOn, fun z hz ↦ ?_⟩
    · have hS_order : ∀ (T : Finset ℂ),
          analyticOrderAt (fun w ↦ ∏ a ∈ T, (w - a) ^ (δ a)) z =
            ∑ a ∈ T, if a = z then (δ a : ENat) else 0 := by
        intro T
        induction T using Finset.induction_on with
        | empty =>
          simp only [Finset.prod_empty, Finset.sum_empty]
          exact analyticOrderAt_eq_zero.mpr (Or.inr one_ne_zero)
        | @insert a T ha ih =>
          have hFa : AnalyticAt ℂ (fun w ↦ (w - a) ^ (δ a)) z :=
            ((analyticAt_id.sub analyticAt_const).pow (δ a))
          have hFT : AnalyticAt ℂ (fun w ↦ ∏ b ∈ T, (w - b) ^ (δ b)) z :=
            Finset.analyticAt_fun_prod T fun b _ ↦ (analyticAt_id.sub analyticAt_const).pow (δ b)
          have heq : (fun w ↦ ∏ b ∈ insert a T, (w - b) ^ (δ b)) =
              (fun w ↦ (w - a) ^ (δ a)) * (fun w ↦ ∏ b ∈ T, (w - b) ^ (δ b)) := by
            ext w; simp [Finset.prod_insert ha]
          rw [heq, analyticOrderAt_mul hFa hFT, Finset.sum_insert ha, ih]
          congr 1
          split_ifs with haz
          · subst haz
            exact (hFa.analyticOrderAt_eq_natCast).mpr
              ⟨fun _ ↦ 1, analyticAt_const, one_ne_zero, Eventually.of_forall fun w ↦ by simp⟩
          · exact analyticOrderAt_eq_zero.mpr (Or.inr (pow_ne_zero _ (sub_ne_zero.mpr (Ne.symm haz))))
      rw [hS_order S]
      by_cases hzS : z ∈ S
      · rw [Finset.sum_eq_single z]
        · simp
        · intro a _ haz; simp [haz]
        · intro h; exact (h hzS).elim
      · have hδ0 : δ z = 0 := notMem_support.mp fun h ↦ hzS (hfin.mem_toFinset.mpr h)
        rw [hδ0, Nat.cast_zero]
        exact Finset.sum_eq_zero fun a ha ↦ ite_eq_right fun (haz : a = z) ↦ hzS (haz ▸ ha)
  · -- Infinite support case: enumerate zeros with multiplicity and build Weierstrass product.
    have hcount_supp : δ.support.Countable := by
      let Km (m : ℕ) : Set ℂ :=
        Metric.closedBall 0 (m : ℝ) ∩
          {w : ℂ | Ωᶜ.Nonempty → (1 : ℝ) / ((m : ℝ) + 1) ≤ Metric.infDist w Ωᶜ}
      have hKm_comp (m : ℕ) : IsCompact (Km m) := by
        refine (isCompact_closedBall (0 : ℂ) (m : ℝ)).inter_right ?_
        by_cases hne : Ωᶜ.Nonempty
        · have : {w : ℂ | Ωᶜ.Nonempty → (1 : ℝ) / ((m : ℝ) + 1) ≤ Metric.infDist w Ωᶜ} =
              (fun w ↦ Metric.infDist w Ωᶜ) ⁻¹' Ici ((1 : ℝ) / ((m : ℝ) + 1)) := by
            ext w; simp [hne]
          rw [this]
          exact isClosed_Ici.preimage (Metric.continuous_infDist_pt Ωᶜ)
        · have : {w : ℂ | Ωᶜ.Nonempty → (1 : ℝ) / ((m : ℝ) + 1) ≤ Metric.infDist w Ωᶜ} = univ := by
            ext w; simp [hne]
          rw [this]; exact isClosed_univ
      have hKm_sub (m : ℕ) : Km m ⊆ Ω := by
        intro w hw
        by_contra hwΩ
        have hne : Ωᶜ.Nonempty := ⟨w, hwΩ⟩
        have hpos : (0 : ℝ) < (1 : ℝ) / ((m : ℝ) + 1) := by positivity
        have hle := hw.2 hne
        rw [Metric.infDist_zero_of_mem hwΩ] at hle
        linarith
      have hsub : δ.support ⊆ ⋃ m : ℕ, (Km m ∩ δ.support) := by
        intro z hz
        have hzΩ : z ∈ Ω := δ.supportWithinDomain hz
        obtain ⟨m₁, hm₁⟩ := exists_nat_ge ‖z‖
        by_cases hne : Ωᶜ.Nonempty
        · have hd_pos : 0 < Metric.infDist z Ωᶜ := by
            obtain ⟨b, hb, hdist⟩ := hΩ.isClosed_compl.exists_infDist_eq_dist hne z
            rw [hdist, dist_pos]
            intro heq; exact hb (heq ▸ hzΩ)
          obtain ⟨m₂, hm₂⟩ := exists_nat_one_div_lt hd_pos
          let m := max m₁ m₂
          refine mem_iUnion.mpr ⟨m, ⟨?_, fun _ ↦ ?_⟩, hz⟩
          · rw [Metric.mem_closedBall, dist_zero_right]
            exact hm₁.trans (Nat.cast_le.mpr (le_max_left _ _))
          · exact (one_div_le_one_div_of_le (by positivity)
              (by exact_mod_cast Nat.add_le_add_right (le_max_right m₁ m₂) 1)).trans hm₂.le
        · refine mem_iUnion.mpr ⟨m₁, ⟨?_, fun h ↦ (hne h).elim⟩, hz⟩
          rw [Metric.mem_closedBall, dist_zero_right]; exact hm₁
      exact (Set.countable_iUnion fun m ↦
        (locallyFinsuppWithin_finite_inter_compact hΩ δ (hKm_comp m) (hKm_sub m)).countable).mono hsub
    let I := Σ z : δ.support, Fin (δ z.val)
    have : Countable δ.support := hcount_supp.to_subtype
    have : Countable I := inferInstance
    have hinf_supp : Infinite δ.support := Set.infinite_coe_iff.mpr hfin
    have : Infinite I := Infinite.of_injective
      (fun z : δ.support ↦ (⟨z, ⟨0, Nat.pos_of_ne_zero z.property⟩⟩ : I))
      (fun x y h ↦ by simpa using congrArg Sigma.fst h)
    obtain ⟨e⟩ : Nonempty (ℕ ≃ I) := nonempty_equiv_of_countable
    let a (n : ℕ) : ℂ := (e n).1.val
    have ha_supp (n : ℕ) : a n ∈ δ.support := (e n).1.property
    have ha_Ω (n : ℕ) : a n ∈ Ω := δ.supportWithinDomain (ha_supp n)
    have ha_fin_compact (K : Set ℂ) (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
        {n : ℕ | a n ∈ K}.Finite := by
      have hKfin := locallyFinsuppWithin_finite_inter_compact hΩ δ hK hKΩ
      let S : Set I := {i : I | i.1.val ∈ K}
      have hS_fin : S.Finite := by
        have h1 : S = ⋃ z ∈ (K ∩ δ.support), {i : I | i.1.val = z} := by
          ext i
          simp only [S, mem_ofPred_eq, mem_iUnion, mem_inter_iff, exists_prop]
          exact ⟨fun h ↦ ⟨i.1.val, ⟨h, i.1.property⟩, rfl⟩, fun ⟨_, hz, heq⟩ ↦ heq ▸ hz.1⟩
        rw [h1]
        refine hKfin.biUnion fun z _ ↦ ?_
        by_cases hz : z ∈ δ.support
        · refine (Set.finite_range fun j : Fin (δ z) ↦ (⟨⟨z, hz⟩, j⟩ : I)).subset ?_
          rintro ⟨⟨z', hz'⟩, j⟩ h
          change z' = z at h
          subst h
          exact ⟨j, rfl⟩
        · exact Set.finite_empty.subset fun i hi ↦ (hz (hi ▸ i.1.property)).elim
      have hpre : {n : ℕ | a n ∈ K} = e ⁻¹' S := rfl
      rw [hpre]
      exact hS_fin.preimage e.injective.injOn
    -- Define the elementary Weierstrass ratio `u n w` and factor `f n w`.
    let useBdy (n : ℕ) : Prop := Ωᶜ.Nonempty ∧ Metric.infDist (a n) Ωᶜ ≤ 1
    let bpt (n : ℕ) (h : useBdy n) : ℂ :=
      (hΩ.isClosed_compl.exists_infDist_eq_dist h.1 (a n)).choose
    have hbpt_mem (n : ℕ) (h : useBdy n) : bpt n h ∈ Ωᶜ :=
      (hΩ.isClosed_compl.exists_infDist_eq_dist h.1 (a n)).choose_spec.1
    have hbpt_dist (n : ℕ) (h : useBdy n) : Metric.infDist (a n) Ωᶜ = dist (a n) (bpt n h) :=
      (hΩ.isClosed_compl.exists_infDist_eq_dist h.1 (a n)).choose_spec.2
    let Efac (n : ℕ) (u : ℂ) : ℂ :=
      (1 - u) * Complex.exp (∑ j ∈ Finset.range n, u ^ (j + 1) / ((j + 1 : ℕ) : ℂ))
    let u (n : ℕ) (w : ℂ) : ℂ :=
      if h : useBdy n then (a n - bpt n h) / (w - bpt n h)
      else if a n = 0 then 1 else w / a n
    let f (n : ℕ) (w : ℂ) : ℂ :=
      if h : useBdy n then Efac n ((a n - bpt n h) / (w - bpt n h))
      else if a n = 0 then w else Efac n (w / a n)
    let tail (n : ℕ) (x : ℂ) : ℂ := - ∑' k : ℕ, x ^ (n + 1 + k) / ((n + 1 + k : ℕ) : ℂ)
    let g (n : ℕ) (w : ℂ) : ℂ := tail n (u n w)
    have hf_diff (n : ℕ) : DifferentiableOn ℂ (f n) Ω := by
      dsimp only [f]
      split_ifs with hb ha0
      · have hne : ∀ w ∈ Ω, w - bpt n hb ≠ 0 := fun w hw ↦
          sub_ne_zero.mpr fun heq ↦ hbpt_mem n hb (heq ▸ hw)
        have hu_d : DifferentiableOn ℂ (fun w ↦ (a n - bpt n hb) / (w - bpt n hb)) Ω :=
          (differentiableOn_const _).div (differentiableOn_id.sub_const _) hne
        have hexp_d : DifferentiableOn ℂ
            (fun w ↦ Complex.exp (∑ j ∈ Finset.range n,
              ((a n - bpt n hb) / (w - bpt n hb)) ^ (j + 1) / ((j + 1 : ℕ) : ℂ))) Ω :=
          (DifferentiableOn.fun_sum fun j _ ↦ (hu_d.pow (j + 1)).div_const _).cexp
        exact ((differentiableOn_const 1).sub hu_d).fun_mul hexp_d
      · exact differentiableOn_id
      · have hu_d : DifferentiableOn ℂ (fun w ↦ w / a n) Ω :=
          differentiableOn_id.div_const _
        have hexp_d : DifferentiableOn ℂ
            (fun w ↦ Complex.exp (∑ j ∈ Finset.range n,
              (w / a n) ^ (j + 1) / ((j + 1 : ℕ) : ℂ))) Ω :=
          (DifferentiableOn.fun_sum fun j _ ↦ (hu_d.pow (j + 1)).div_const _).cexp
        exact ((differentiableOn_const 1).sub hu_d).fun_mul hexp_d
    have hf_order (n : ℕ) (z : ℂ) (hz : z ∈ Ω) :
        analyticOrderAt (f n) z = if a n = z then 1 else 0 := by
      have hfan : AnalyticAt ℂ (f n) z := (hf_diff n).analyticAt (hΩ.mem_nhds hz)
      split_ifs with haz
      · subst haz
        by_cases hb : useBdy n
        · have hne_ab : a n - bpt n hb ≠ 0 :=
            sub_ne_zero.mpr fun heq ↦ hbpt_mem n hb (heq ▸ hz)
          let q (w : ℂ) : ℂ := (w - bpt n hb)⁻¹ *
            Complex.exp (∑ j ∈ Finset.range n,
              ((a n - bpt n hb) / (w - bpt n hb)) ^ (j + 1) / ((j + 1 : ℕ) : ℂ))
          have hq_d : DifferentiableOn ℂ q Ω := by
            have hne : ∀ w ∈ Ω, w - bpt n hb ≠ 0 := fun w hw ↦
              sub_ne_zero.mpr fun heq ↦ hbpt_mem n hb (heq ▸ hw)
            have hu_d : DifferentiableOn ℂ (fun w ↦ (a n - bpt n hb) / (w - bpt n hb)) Ω :=
              (differentiableOn_const _).div (differentiableOn_id.sub_const _) hne
            exact ((differentiableOn_id.sub_const _).inv hne).fun_mul
              ((DifferentiableOn.fun_sum fun j _ ↦ (hu_d.pow (j + 1)).div_const _).cexp)
          have hq_an : AnalyticAt ℂ q (a n) := hq_d.analyticAt (hΩ.mem_nhds hz)
          have hq_ne : q (a n) ≠ 0 := mul_ne_zero (inv_ne_zero hne_ab) (Complex.exp_ne_zero _)
          have hev : ∀ᶠ w in 𝓝 (a n), f n w = (w - a n) ^ 1 • q w := by
            filter_upwards [hΩ.mem_nhds hz] with w hw
            have hwb : w - bpt n hb ≠ 0 := sub_ne_zero.mpr fun heq ↦ hbpt_mem n hb (heq ▸ hw)
            simp only [f, dite_eq_left hb, Efac, q, pow_one, smul_eq_mul]
            have h1 : 1 - (a n - bpt n hb) / (w - bpt n hb) = (w - a n) * (w - bpt n hb)⁻¹ := by
              field_simp [hwb]; ring
            rw [h1, mul_assoc]
          exact (hfan.analyticOrderAt_eq_natCast).mpr ⟨q, hq_an, hq_ne, hev⟩
        · by_cases ha0 : a n = 0
          · have hfeq : f n = fun w ↦ w := by ext w; simp [f, hb, ha0]
            exact (hfan.analyticOrderAt_eq_natCast).mpr
              ⟨fun _ ↦ 1, analyticAt_const, one_ne_zero,
                Eventually.of_forall fun w ↦ by simp [hfeq, ha0]⟩
          · let q (w : ℂ) : ℂ := (-(a n)⁻¹) *
              Complex.exp (∑ j ∈ Finset.range n, (w / a n) ^ (j + 1) / ((j + 1 : ℕ) : ℂ))
            have hq_an : AnalyticAt ℂ q (a n) :=
              ((differentiable_const _).fun_mul
                ((Differentiable.fun_sum fun j _ ↦
                  ((differentiable_id.div_const _).pow (j + 1)).div_const _).cexp)).analyticAt _
            have hq_ne : q (a n) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero ha0)) (Complex.exp_ne_zero _)
            have hev : ∀ᶠ w in 𝓝 (a n), f n w = (w - a n) ^ 1 • q w := by
              filter_upwards with w
              simp only [f, hb, ha0, ↓reduceDIte, ↓reduceIte, Efac, q, pow_one, smul_eq_mul]
              have h1 : 1 - w / a n = (w - a n) * (-(a n)⁻¹) := by field_simp [ha0]; ring
              rw [h1, mul_assoc]
            exact (hfan.analyticOrderAt_eq_natCast).mpr ⟨q, hq_an, hq_ne, hev⟩
      · refine analyticOrderAt_eq_zero.mpr (Or.inr ?_)
        dsimp only [f]
        split_ifs with hb ha0
        · apply mul_ne_zero _ (Complex.exp_ne_zero _)
          have hwb : z - bpt n hb ≠ 0 := sub_ne_zero.mpr fun heq ↦ hbpt_mem n hb (heq ▸ hz)
          have h1 : 1 - (a n - bpt n hb) / (z - bpt n hb) = (z - a n) / (z - bpt n hb) := by
            field_simp [hwb]; ring
          rw [h1]
          exact div_ne_zero (sub_ne_zero.mpr (Ne.symm haz)) hwb
        · exact fun hz0 ↦ haz (ha0.trans hz0.symm)
        · apply mul_ne_zero _ (Complex.exp_ne_zero _)
          have h1 : 1 - z / a n = (a n - z) / a n := by field_simp [ha0]
          rw [h1]
          exact div_ne_zero (sub_ne_zero.mpr haz) ha0
    -- Uniform smallness of `u n` on any compact subset of `Ω`.
    have hsmall (K : Set ℂ) (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
        ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ w ∈ K, ‖u n w‖ ≤ 1 / 2 := by
      obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
      let R' : ℝ := max R 0
      have hR_le : ∀ w ∈ K, ‖w‖ ≤ R' := fun w hw ↦ by
        have := Metric.mem_closedBall.mp (hR hw)
        rw [dist_zero_right] at this
        exact this.trans (le_max_left _ _)
      have hbad_fin : {n : ℕ | ¬ ∀ w ∈ K, ‖u n w‖ ≤ 1 / 2}.Finite := by
        by_cases hne : Ωᶜ.Nonempty
        · have hd : ∃ d > 0, ∀ w ∈ K, d ≤ Metric.infDist w Ωᶜ := by
            rcases K.eq_empty_or_nonempty with rfl | hKne
            · exact ⟨1, one_pos, fun _ h ↦ h.elim⟩
            · obtain ⟨w₀, hw₀, hmin⟩ := hK.exists_isMinOn hKne
                (Metric.continuous_infDist_pt Ωᶜ).continuousOn
              have hd_pos : 0 < Metric.infDist w₀ Ωᶜ := by
                obtain ⟨b, hb, hdist⟩ := hΩ.isClosed_compl.exists_infDist_eq_dist hne w₀
                rw [hdist, dist_pos]
                intro heq; exact hb (heq ▸ hKΩ hw₀)
              exact ⟨Metric.infDist w₀ Ωᶜ, hd_pos, fun w hw ↦ hmin hw⟩
          obtain ⟨d, hd_pos, hd_le⟩ := hd
          let M : Set ℂ := Metric.closedBall 0 (max (2 * R') (R' + 3)) ∩
            {x : ℂ | min (d / 2) 1 ≤ Metric.infDist x Ωᶜ}
          have hM_comp : IsCompact M :=
            (isCompact_closedBall (0 : ℂ) _).inter_right
              (isClosed_Ici.preimage (Metric.continuous_infDist_pt Ωᶜ))
          have hM_sub : M ⊆ Ω := by
            intro x hx
            by_contra hxΩ
            have hpos : 0 < min (d / 2) 1 := lt_min (half_pos hd_pos) one_pos
            have hle : min (d / 2) 1 ≤ Metric.infDist x Ωᶜ := hx.2
            rw [Metric.infDist_zero_of_mem (show x ∈ Ωᶜ from hxΩ)] at hle
            linarith
          refine (ha_fin_compact M hM_comp hM_sub).subset ?_
          intro n hn
          simp only [mem_ofPred_eq, not_forall, not_le] at hn
          obtain ⟨w, hwK, hgt⟩ := hn
          by_cases hb : useBdy n
          · have hu_eq : u n w = (a n - bpt n hb) / (w - bpt n hb) := dite_eq_left hb
            rw [hu_eq, norm_div, ← dist_eq_norm, ← dist_eq_norm] at hgt
            have hwb_pos : 0 < dist w (bpt n hb) :=
              dist_pos.mpr fun heq ↦ hbpt_mem n hb (heq ▸ hKΩ hwK)
            have hlt : dist w (bpt n hb) < 2 * dist (a n) (bpt n hb) := by
              have := (lt_div_iff₀ hwb_pos).mp hgt
              linarith
            have hdist_le1 : dist (a n) (bpt n hb) ≤ 1 := by
              rw [← hbpt_dist n hb]; exact hb.2
            have hd_wb : d ≤ dist w (bpt n hb) :=
              (hd_le w hwK).trans (Metric.infDist_le_dist_of_mem (hbpt_mem n hb))
            refine ⟨?_, ?_⟩
            · rw [Metric.mem_closedBall, dist_zero_right]
              have htri : ‖a n‖ ≤ dist (a n) (bpt n hb) + dist (bpt n hb) w + ‖w‖ := by
                have h1 : dist (a n) 0 ≤ dist (a n) (bpt n hb) + dist (bpt n hb) 0 := dist_triangle _ _ _
                have h2 : dist (bpt n hb) 0 ≤ dist (bpt n hb) w + dist w 0 := dist_triangle _ _ _
                rw [dist_zero_right, dist_zero_right] at h1 h2
                linarith
              rw [dist_comm (bpt n hb) w] at htri
              have hwR := hR_le w hwK
              exact (by linarith : ‖a n‖ ≤ R' + 3).trans (le_max_right _ _)
            · change min (d / 2) 1 ≤ Metric.infDist (a n) Ωᶜ
              rw [hbpt_dist n hb]
              exact (min_le_left _ _).trans (by linarith)
          · have hdist_gt : 1 < Metric.infDist (a n) Ωᶜ := by
              by_contra hle
              exact hb ⟨hne, le_of_not_gt hle⟩
            refine ⟨?_, (min_le_right _ _).trans hdist_gt.le⟩
            rw [Metric.mem_closedBall, dist_zero_right]
            by_cases ha0 : a n = 0
            · rw [ha0, norm_zero]
              exact le_trans (by positivity) (le_max_left _ _)
            · have hu_eq : u n w = w / a n := by simp [u, hb, ha0]
              rw [hu_eq, norm_div] at hgt
              have ha_pos : 0 < ‖a n‖ := norm_pos_iff.mpr ha0
              have := (lt_div_iff₀ ha_pos).mp hgt
              have hwR := hR_le w hwK
              exact (by linarith : ‖a n‖ ≤ 2 * R').trans (le_max_left _ _)
        · let M : Set ℂ := Metric.closedBall 0 (2 * R')
          have hM_comp : IsCompact M := isCompact_closedBall 0 _
          have hM_sub : M ⊆ Ω := fun x _ ↦ by
            by_contra hxΩ; exact hne ⟨x, hxΩ⟩
          refine (ha_fin_compact M hM_comp hM_sub).subset ?_
          intro n hn
          simp only [mem_ofPred_eq, not_forall, not_le] at hn
          obtain ⟨w, hwK, hgt⟩ := hn
          have hb : ¬ useBdy n := fun h ↦ hne h.1
          change a n ∈ M
          rw [Metric.mem_closedBall, dist_zero_right]
          by_cases ha0 : a n = 0
          · rw [ha0, norm_zero]; positivity
          · have hu_eq : u n w = w / a n := by simp [u, hb, ha0]
            rw [hu_eq, norm_div] at hgt
            have ha_pos : 0 < ‖a n‖ := norm_pos_iff.mpr ha0
            have := (lt_div_iff₀ ha_pos).mp hgt
            have hwR := hR_le w hwK
            linarith
      obtain ⟨N₀, hN₀⟩ := hbad_fin.bddAbove
      refine ⟨N₀ + 1, fun n hn ↦ ?_⟩
      by_contra hbad
      have := hN₀ hbad
      omega
    -- Define `ψ` globally as the limit of partial products.
    let ψ (w : ℂ) : ℂ := limUnder atTop fun N : ℕ ↦ ∏ n ∈ Finset.range N, f n w
    have hlocal (z : ℂ) (hz : z ∈ Ω) :
        ∃ (r : ℝ) (N₀ : ℕ) (G : ℂ → ℂ), 0 < r ∧ Metric.ball z r ⊆ Ω ∧
          DifferentiableOn ℂ G (Metric.ball z r) ∧
          (∀ n ≥ N₀, a n ≠ z) ∧
          EqOn ψ (fun w ↦ (∏ n ∈ Finset.range N₀, f n w) * Complex.exp (G w)) (Metric.ball z r) := by
      obtain ⟨r, hr, hcb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hΩ.mem_nhds hz)
      obtain ⟨N₀, hN₀⟩ := hsmall (Metric.closedBall z r) (isCompact_closedBall z r) hcb
      let G (w : ℂ) : ℂ := ∑' k : ℕ, g (N₀ + k) w
      have hg_bound (k : ℕ) (w : ℂ) (hw : w ∈ Metric.ball z r) :
          ‖g (N₀ + k) w‖ ≤ (1 / 2 : ℝ) ^ (N₀ + k) := by
        have hu_le : ‖u (N₀ + k) w‖ ≤ 1 / 2 :=
          hN₀ (N₀ + k) (Nat.le_add_right _ _) w (Metric.ball_subset_closedBall hw)
        calc ‖g (N₀ + k) w‖ ≤ 2 * ‖u (N₀ + k) w‖ ^ (N₀ + k + 1) :=
              (weierstrass_tail_properties (N₀ + k)).2.1 _ hu_le
          _ ≤ 2 * (1 / 2 : ℝ) ^ (N₀ + k + 1) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hu_le _) (by norm_num)
          _ = (1 / 2 : ℝ) ^ (N₀ + k) := by rw [pow_succ]; ring
      have hg_diff (k : ℕ) : DifferentiableOn ℂ (g (N₀ + k)) (Metric.ball z r) := by
        have hball_sub : Metric.ball z r ⊆ Ω := Metric.ball_subset_closedBall.trans hcb
        have hu_d : DifferentiableOn ℂ (u (N₀ + k)) (Metric.ball z r) := by
          dsimp only [u]
          split_ifs with hb ha0
          · have hne : ∀ w ∈ Metric.ball z r, w - bpt (N₀ + k) hb ≠ 0 := fun w hw ↦
              sub_ne_zero.mpr fun heq ↦ hbpt_mem _ hb (heq ▸ hball_sub hw)
            exact (differentiableOn_const _).div (differentiableOn_id.sub_const _) hne
          · exact differentiableOn_const 1
          · exact differentiableOn_id.div_const _
        exact (weierstrass_tail_properties (N₀ + k)).1.comp hu_d fun w hw ↦ by
          have hu_le : ‖u (N₀ + k) w‖ ≤ 1 / 2 :=
            hN₀ (N₀ + k) (Nat.le_add_right _ _) w (Metric.ball_subset_closedBall hw)
          simpa using hu_le.trans_lt (by norm_num)
      have hsumm : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (N₀ + k)) := by
        have : (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (N₀ + k)) = fun k ↦ (1 / 2 : ℝ) ^ N₀ * (1 / 2 : ℝ) ^ k := by
          ext k; rw [pow_add]
        rw [this]
        exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
      have hG_diff : DifferentiableOn ℂ G (Metric.ball z r) :=
        Complex.differentiableOn_tsum_of_summable_norm hsumm hg_diff Metric.isOpen_ball hg_bound
      have hno_zero : ∀ n ≥ N₀, a n ≠ z := by
        intro n hn heq
        have hu_le : ‖u n z‖ ≤ 1 / 2 := hN₀ n hn z (Metric.mem_closedBall_self hr.le)
        have hu1 : u n z = 1 := by
          dsimp only [u]
          split_ifs with hb ha0
          · rw [heq]
            have hne : z - bpt n hb ≠ 0 := sub_ne_zero.mpr fun h ↦ hbpt_mem n hb (h ▸ hz)
            exact div_self hne
          · rfl
          · rw [heq]; exact div_self (heq ▸ ha0)
        rw [hu1, norm_one] at hu_le
        linarith
      have hψ_eq : EqOn ψ (fun w ↦ (∏ n ∈ Finset.range N₀, f n w) * Complex.exp (G w)) (Metric.ball z r) := by
        intro w hw
        have hf_exp (n : ℕ) (hn : N₀ ≤ n) : f n w = Complex.exp (g n w) := by
          have hu_le : ‖u n w‖ ≤ 1 / 2 := hN₀ n hn w (Metric.ball_subset_closedBall hw)
          have hf_eq_E : f n w = Efac n (u n w) := by
            dsimp only [f, u]
            split_ifs with hb ha0
            · rfl
            · exfalso
              have : ‖(1 : ℂ)‖ ≤ 1 / 2 := by simpa [u, hb, ha0] using hu_le
              rw [norm_one] at this; linarith
            · rfl
          rw [hf_eq_E]
          exact (weierstrass_tail_properties n).2.2 (u n w)
            (by simpa using hu_le.trans_lt (by norm_num))
        have hsum_tend : Tendsto (fun m : ℕ ↦ ∑ k ∈ Finset.range m, g (N₀ + k) w) atTop (𝓝 (G w)) :=
          (Summable.of_norm_bounded hsumm fun k ↦ hg_bound k w hw).hasSum.tendsto_sum_nat
        have hprod_tend : Tendsto (fun N : ℕ ↦ ∏ n ∈ Finset.range N, f n w) atTop
            (𝓝 ((∏ n ∈ Finset.range N₀, f n w) * Complex.exp (G w))) := by
          have h1 : Tendsto (fun N : ℕ ↦ (∏ n ∈ Finset.range N₀, f n w) *
              Complex.exp (∑ k ∈ Finset.range (N - N₀), g (N₀ + k) w)) atTop
              (𝓝 ((∏ n ∈ Finset.range N₀, f n w) * Complex.exp (G w))) :=
            (Complex.continuous_exp.continuousAt.tendsto.comp
              (hsum_tend.comp (tendsto_sub_atTop_nat N₀))).const_mul _
          refine h1.congr' ?_
          filter_upwards [eventually_ge_atTop N₀] with N hN
          have hN' : N = N₀ + (N - N₀) := by omega
          conv_rhs => rw [hN', Finset.prod_range_add]
          congr 1
          rw [Complex.exp_sum]
          exact Finset.prod_congr rfl fun k _ ↦ (hf_exp (N₀ + k) (Nat.le_add_right _ _)).symm
        exact hprod_tend.limUnder_eq
      exact ⟨r, N₀, G, hr, Metric.ball_subset_closedBall.trans hcb, hG_diff, hno_zero, hψ_eq⟩
    refine ⟨ψ, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
    · obtain ⟨r, N₀, G, hr, hsub, hG, _, heq⟩ := hlocal z hz
      have hprod_d : ∀ T : Finset ℕ,
          DifferentiableOn ℂ (fun w ↦ ∏ n ∈ T, f n w) (Metric.ball z r) := by
        intro T
        induction T using Finset.induction_on with
        | empty => simp
        | @insert m T hm ih =>
          have h1 : (fun w ↦ ∏ n ∈ insert m T, f n w) = fun w ↦ f m w * ∏ n ∈ T, f n w := by
            ext w; exact Finset.prod_insert hm
          rw [h1]
          exact ((hf_diff m).mono hsub).fun_mul ih
      exact (((hprod_d (Finset.range N₀)).fun_mul hG.cexp).differentiableAt
        (Metric.ball_mem_nhds z hr)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Metric.ball_mem_nhds z hr) heq) |>.differentiableWithinAt
    · obtain ⟨r, N₀, G, hr, hsub, hG, hno_zero, heq⟩ := hlocal z hz
      have hev : ψ =ᶠ[𝓝 z] fun w ↦ (∏ n ∈ Finset.range N₀, f n w) * Complex.exp (G w) :=
        Filter.eventually_of_mem (Metric.ball_mem_nhds z hr) heq
      rw [analyticOrderAt_congr hev]
      have hprod_an : AnalyticAt ℂ (fun w ↦ ∏ n ∈ Finset.range N₀, f n w) z :=
        Finset.analyticAt_fun_prod _ fun n _ ↦ ((hf_diff n).mono hsub).analyticAt (Metric.ball_mem_nhds z hr)
      have hexp_an : AnalyticAt ℂ (fun w ↦ Complex.exp (G w)) z :=
        hG.cexp.analyticAt (Metric.ball_mem_nhds z hr)
      have hexp_ord : analyticOrderAt (fun w ↦ Complex.exp (G w)) z = 0 :=
        analyticOrderAt_eq_zero.mpr (Or.inr (Complex.exp_ne_zero _))
      have hmul_eq : (fun w ↦ (∏ n ∈ Finset.range N₀, f n w) * Complex.exp (G w)) =
          (fun w ↦ ∏ n ∈ Finset.range N₀, f n w) * (fun w ↦ Complex.exp (G w)) := rfl
      rw [hmul_eq, analyticOrderAt_mul hprod_an hexp_an, hexp_ord, add_zero,
        hprod_order (Finset.range N₀) f z fun n _ ↦ ((hf_diff n).mono hsub).analyticAt (Metric.ball_mem_nhds z hr)]
      simp_rw [hf_order _ z hz]
      have hcard : ((Finset.range N₀).filter fun n ↦ a n = z).card = δ z := by
        by_cases hzs : z ∈ δ.support
        · rw [← Fintype.card_fin (δ z)]
          refine Finset.card_bij
            (fun n hn ↦ Fin.cast (congrArg δ (Finset.mem_filter.mp hn).2) (e n).2)
            (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
          · intro n₁ hn₁ n₂ hn₂ hcast
            have h1 : (e n₁).1 = ⟨z, hzs⟩ := Subtype.ext (Finset.mem_filter.mp hn₁).2
            have h2 : (e n₂).1 = ⟨z, hzs⟩ := Subtype.ext (Finset.mem_filter.mp hn₂).2
            have hval : (e n₁).2.val = (e n₂).2.val := congrArg Fin.val hcast
            apply e.injective
            rcases he1 : e n₁ with ⟨x₁, j₁⟩
            rcases he2 : e n₂ with ⟨x₂, j₂⟩
            rw [he1] at h1 hval
            rw [he2] at h2 hval
            dsimp only at h1 h2 hval
            subst h1; subst h2
            exact congrArg (Sigma.mk _) (Fin.ext hval)
          · intro j _
            let n := e.symm ⟨⟨z, hzs⟩, j⟩
            have han : a n = z := by simp [a, n]
            have hn_lt : n < N₀ := by_contra fun hge ↦ hno_zero n (not_lt.mp hge) han
            refine ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hn_lt, han⟩, ?_⟩
            apply Fin.ext
            simp only [Fin.val_cast]
            change (e n).2.val = j.val
            generalize he : e n = p
            have hp : p = ⟨⟨z, hzs⟩, j⟩ := he.symm.trans (e.apply_symm_apply _)
            subst hp
            rfl
        · have hempty : ((Finset.range N₀).filter fun n ↦ a n = z) = ∅ := by
            ext n; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
            intro _ heq; exact hzs (heq ▸ ha_supp n)
          rw [hempty, Finset.card_empty, notMem_support.mp hzs]
      rw [← hcard, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- Multiplying a meromorphic representative by a holomorphic function on `Ω` preserves
meromorphy with the same exceptional set. -/
private theorem IsVectorMeromorphicOn.smul_holomorphic {f : ℂ → E} {D : Set ℂ}
    {ψ : ℂ → ℂ} (hΩ : IsOpen Ω) (hf : IsVectorMeromorphicOn f Ω D) (hψ : DifferentiableOn ℂ ψ Ω) :
    IsVectorMeromorphicOn (fun w ↦ ψ w • f w) Ω D := by
  refine ⟨hf.1, hf.2.1, hf.2.2.1, ?_, fun z hz ↦ ?_⟩
  · refine differentiableOn_of_weaklyHolomorphicOn hf.2.2.1 _ fun φ ↦ ?_
    simpa [Function.comp_def, map_smul, smul_eq_mul] using
      (hψ.mono sdiff_subset).fun_mul (vectorHolomorphicOn_weaklyHolomorphic hf.2.2.1 hf.2.2.2.1 φ)
  · obtain ⟨n, r, g, hr, hsub, hg, heq⟩ := hf.2.2.2.2 z hz
    obtain ⟨r₁, hr₁, hball₁⟩ := Metric.nhds_basis_ball.mem_iff.mp (hΩ.mem_nhds (hf.1 hz))
    let r' := min r r₁
    have hr' : 0 < r' := lt_min hr hr₁
    refine ⟨n, r', fun w ↦ ψ w • g w, hr',
      (sdiff_subset_sdiff (Metric.ball_subset_ball (min_le_left _ _)) Subset.rfl).trans hsub, ?_, ?_⟩
    · refine differentiableOn_of_weaklyHolomorphicOn Metric.isOpen_ball _ fun φ ↦ ?_
      have hψb := hψ.mono ((Metric.ball_subset_ball (min_le_right r r₁)).trans hball₁)
      have hgb := (vectorHolomorphicOn_weaklyHolomorphic Metric.isOpen_ball hg φ).mono
        (Metric.ball_subset_ball (min_le_left r r₁))
      simpa [Function.comp_def, map_smul, smul_eq_mul] using hψb.fun_mul hgb
    · intro w hw
      have hw' : w ∈ Metric.ball z r \ {z} := ⟨Metric.ball_subset_ball (min_le_left _ _) hw.1, hw.2⟩
      simp only [heq hw', smul_comm (ψ w)]

/-- Multiplication by a holomorphic function on `Ω` defines a continuous linear endomorphism
of the meromorphic space in the Holdgrün topology. -/
private theorem exists_mulHolomorphic_endomorphism {ψ : ℂ → ℂ} (hψ : DifferentiableOn ℂ ψ Ω) :
    ∃ M : vectorMeromorphicSpace E hΩ →ₗ[ℂ] vectorMeromorphicSpace E hΩ,
      Continuous M ∧
      (∀ (u : vectorMeromorphicSpace E hΩ) (w : ℂ), w ∈ Ω \ vectorMeromorphicPoles u →
        vectorMeromorphicValue (M u) w = ψ w • vectorMeromorphicValue u w) ∧
      (∀ (δ' : locallyFinsuppWithin Ω ℕ) (u : VectorMeromorphicStage E hΩ δ'),
        M (vectorMeromorphicStageIncl hΩ δ' u) ∈ vectorPoleBoundSubmodule (E := E) hΩ univ (fun z ↦ δ' z)) ∧
      (∀ (u : vectorMeromorphicSpace E hΩ) (z : Ω),
        ∀ (m : ℕ), (∀ j < -(m : ℤ), vectorMeromorphicCoeff u z j = 0) →
          analyticOrderAt ψ z = (m : ENat) →
          ∀ j < (0 : ℤ), vectorMeromorphicCoeff (M u) z j = 0) := by
  have hmem (u : vectorMeromorphicSpace E hΩ) :
      Germ.map₂ (· • ·) (Germ.ofFun ψ) u.val ∈ vectorMeromorphicSpace E hΩ := by
    rcases u with ⟨_, f, D, hf, rfl⟩
    exact ⟨fun w ↦ ψ w • f w, D, hf.smul_holomorphic hΩ hψ, rfl⟩
  let M : vectorMeromorphicSpace E hΩ →ₗ[ℂ] vectorMeromorphicSpace E hΩ :=
    { toFun := fun u ↦ ⟨Germ.map₂ (· • ·) (Germ.ofFun ψ) u.val, hmem u⟩
      map_add' := fun u v ↦ Subtype.ext <| by
        rcases u with ⟨_, f, D, hf, rfl⟩
        rcases v with ⟨_, g, D', hg, rfl⟩
        change Germ.ofFun (fun w ↦ ψ w • (f w + g w)) = Germ.ofFun (fun w ↦ ψ w • f w + ψ w • g w)
        congr 1; ext w; exact smul_add (ψ w) (f w) (g w)
      map_smul' := fun c u ↦ Subtype.ext <| by
        rcases u with ⟨_, f, D, hf, rfl⟩
        change Germ.ofFun (fun w ↦ ψ w • (c • f w)) = Germ.ofFun (fun w ↦ c • (ψ w • f w))
        congr 1; ext w; exact smul_comm (ψ w) c (f w) }
  have hM_toClass {f : ℂ → E} {D : Set ℂ} (hf : IsVectorMeromorphicOn f Ω D) :
      M (hf.toClass hΩ) = (hf.smul_holomorphic hΩ hψ).toClass hΩ := Subtype.ext rfl
  have hM_val (u : vectorMeromorphicSpace E hΩ) (w : ℂ) (hw : w ∈ Ω \ vectorMeromorphicPoles u) :
      vectorMeromorphicValue (M u) w = ψ w • vectorMeromorphicValue u w := by
    obtain ⟨hmer, hcl⟩ := vectorMeromorphicValue_represents u
    have hMcl : M u = (hmer.smul_holomorphic hΩ hψ).toClass hΩ :=
      (congrArg M hcl.symm).trans (hM_toClass hmer)
    conv_lhs => rw [vectorMeromorphicValue, dite_eq_left hw.1]
    rw [hMcl, (hmer.smul_holomorphic hΩ hψ).coeff_of_regular hΩ ⟨w, hw.1⟩ hw.2 0]
    simp
  have hM_stage (δ' : locallyFinsuppWithin Ω ℕ) (u : VectorMeromorphicStage E hΩ δ') :
      M (vectorMeromorphicStageIncl hΩ δ' u) ∈ vectorPoleBoundSubmodule (E := E) hΩ univ (fun z ↦ δ' z) := by
    simp only [vectorPoleBoundSubmodule, Submodule.mem_iInf, LinearMap.mem_ker]
    rintro ⟨z, _⟩ ⟨j, hj⟩
    change vectorMeromorphicCoeff (M (vectorMeromorphicStageIncl hΩ δ' u)) z j = 0
    obtain ⟨hmer, hcl⟩ := vectorMeromorphicValue_represents (vectorMeromorphicStageIncl hΩ δ' u)
    obtain ⟨a, ha⟩ := (hmer.existsUnique_laurentSeries hΩ z.property).exists
    have hbelow : ∀ k < -(δ' z.val : ℤ), a k = 0 := by
      intro k hk
      have h1 : vectorMeromorphicCoeff (vectorMeromorphicStageIncl hΩ δ' u) z k = a k :=
        ((hmer.coeff_toClass hΩ z k).symm.trans
          (congrArg (fun x ↦ vectorMeromorphicCoeff x z k) hcl)).symm.trans (vectorLaurentCoeff_eq ha _ k)
      rw [← h1]
      have hu := u.property
      simp only [vectorPoleBoundSubmodule, Submodule.mem_iInf, LinearMap.mem_ker] at hu
      exact hu ⟨z, mem_univ _⟩ ⟨k, hk⟩
    obtain ⟨r₁, hr₁, hg⟩ := ha.exists_holomorphic_mul_zpow hbelow
    obtain ⟨r₂, hr₂, hball₂⟩ := Metric.nhds_basis_ball.mem_iff.mp (hΩ.mem_nhds z.property)
    let r := min r₁ r₂
    have hr : 0 < r := lt_min hr₁ hr₂
    let G (w : ℂ) : E := ψ w • (if w = (z : ℂ) then a (-(δ' z.val : ℤ))
      else (w - (z : ℂ)) ^ (-(-(δ' z.val : ℤ))) • vectorMeromorphicValue (vectorMeromorphicStageIncl hΩ δ' u) w)
    have hGw : WeaklyHolomorphicOn G (Metric.ball (z : ℂ) r) := by
      intro φ
      have hψb : DifferentiableOn ℂ ψ (Metric.ball (z : ℂ) r) :=
        hψ.mono ((Metric.ball_subset_ball (min_le_right r₁ r₂)).trans hball₂)
      have hgb : DifferentiableOn ℂ (fun w ↦ φ (if w = (z : ℂ) then a (-(δ' z.val : ℤ))
          else (w - (z : ℂ)) ^ (-(-(δ' z.val : ℤ))) •
            vectorMeromorphicValue (vectorMeromorphicStageIncl hΩ δ' u) w)) (Metric.ball (z : ℂ) r) :=
        (vectorHolomorphicOn_weaklyHolomorphic Metric.isOpen_ball hg φ).mono
          (Metric.ball_subset_ball (min_le_left r₁ r₂))
      have hmul : (φ ∘ G) = fun w ↦ ψ w * φ (if w = (z : ℂ) then a (-(δ' z.val : ℤ))
          else (w - (z : ℂ)) ^ (-(-(δ' z.val : ℤ))) •
            vectorMeromorphicValue (vectorMeromorphicStageIncl hΩ δ' u) w) := by
        ext w; simp only [Function.comp_apply, G, map_smul, smul_eq_mul]
      rw [hmul]
      exact hψb.fun_mul hgb
    obtain ⟨b, hb⟩ := (weaklyHolomorphicOn_iff_taylor Metric.isOpen_ball
      (Metric.isConnected_ball hr) G).mp hGw z.val (Metric.mem_ball_self hr)
    have hEq : EqOn G (fun w ↦ (w - (z : ℂ)) ^ (δ' z.val) •
        (ψ w • vectorMeromorphicValue (vectorMeromorphicStageIncl hΩ δ' u) w))
        (Metric.ball (z : ℂ) r \ {(z : ℂ)}) := by
      intro w hw
      simp [G, show w ≠ (z : ℂ) from hw.2, zpow_natCast, smul_comm (ψ w)]
    have hL := hasVectorLaurentSeriesAt_of_taylor hr hb hEq
    have hMcl : M (vectorMeromorphicStageIncl hΩ δ' u) = (hmer.smul_holomorphic hΩ hψ).toClass hΩ :=
      (congrArg M hcl.symm).trans (hM_toClass hmer)
    rw [hMcl, (hmer.smul_holomorphic hΩ hψ).coeff_toClass hΩ z j, vectorLaurentCoeff_eq hL]
    simp [show j < -(δ' z.val : ℤ) from hj]
  have hM_clear (u : vectorMeromorphicSpace E hΩ) (z : Ω) (m : ℕ)
      (hm : ∀ j < -(m : ℤ), vectorMeromorphicCoeff u z j = 0)
      (hord : analyticOrderAt ψ z = (m : ENat)) (j : ℤ) (hj : j < 0) :
      vectorMeromorphicCoeff (M u) z j = 0 := by
    obtain ⟨hmer, hcl⟩ := vectorMeromorphicValue_represents u
    obtain ⟨a, ha⟩ := (hmer.existsUnique_laurentSeries hΩ z.property).exists
    have hbelow : ∀ k < -(m : ℤ), a k = 0 := by
      intro k hk
      have h1 : vectorMeromorphicCoeff u z k = a k :=
        ((hmer.coeff_toClass hΩ z k).symm.trans
          (congrArg (fun x ↦ vectorMeromorphicCoeff x z k) hcl)).symm.trans (vectorLaurentCoeff_eq ha _ k)
      rw [← h1]; exact hm k hk
    obtain ⟨r₁, hr₁, hg⟩ := ha.exists_holomorphic_mul_zpow hbelow
    have hψan : AnalyticAt ℂ ψ z := hψ.analyticAt (hΩ.mem_nhds z.property)
    obtain ⟨q, hq_an, _, hq_ev⟩ := (hψan.analyticOrderAt_eq_natCast).mp hord
    obtain ⟨r₂, hr₂, hq_ball⟩ := Metric.mem_nhds_iff.mp (hq_an.eventually_analyticAt.and hq_ev)
    let r := min r₁ r₂
    have hr : 0 < r := lt_min hr₁ hr₂
    let G (w : ℂ) : E := q w • (if w = (z : ℂ) then a (-(m : ℤ))
      else (w - (z : ℂ)) ^ (-(-(m : ℤ))) • vectorMeromorphicValue u w)
    have hGw : WeaklyHolomorphicOn G (Metric.ball (z : ℂ) r) := by
      intro φ
      have hqd : DifferentiableOn ℂ q (Metric.ball (z : ℂ) r) := fun w hw ↦
        (hq_ball (Metric.ball_subset_ball (min_le_right _ _) hw)).1.differentiableAt.differentiableWithinAt
      have hgb : DifferentiableOn ℂ (fun w ↦ φ (if w = (z : ℂ) then a (-(m : ℤ))
          else (w - (z : ℂ)) ^ (-(-(m : ℤ))) • vectorMeromorphicValue u w)) (Metric.ball (z : ℂ) r) :=
        (vectorHolomorphicOn_weaklyHolomorphic Metric.isOpen_ball hg φ).mono
          (Metric.ball_subset_ball (min_le_left r₁ r₂))
      have hmul : (φ ∘ G) = fun w ↦ q w * φ (if w = (z : ℂ) then a (-(m : ℤ))
          else (w - (z : ℂ)) ^ (-(-(m : ℤ))) • vectorMeromorphicValue u w) := by
        ext w; simp only [Function.comp_apply, G, map_smul, smul_eq_mul]
      rw [hmul]
      exact hqd.fun_mul hgb
    obtain ⟨b, hb⟩ := (weaklyHolomorphicOn_iff_taylor Metric.isOpen_ball
      (Metric.isConnected_ball hr) G).mp hGw z.val (Metric.mem_ball_self hr)
    have hEq : EqOn G (fun w ↦ (w - (z : ℂ)) ^ (0 : ℕ) • (ψ w • vectorMeromorphicValue u w))
        (Metric.ball (z : ℂ) r \ {(z : ℂ)}) := by
      intro w hw
      have hψw : ψ w = (w - (z : ℂ)) ^ m * q w :=
        (hq_ball (Metric.ball_subset_ball (min_le_right _ _) hw.1)).2
      simp only [G, show w ≠ (z : ℂ) from hw.2, ↓reduceIte, neg_neg, zpow_natCast, pow_zero,
        hψw, smul_smul, one_mul]
      rw [mul_comm]
    have hL := hasVectorLaurentSeriesAt_of_taylor hr hb hEq
    have hMcl : M u = (hmer.smul_holomorphic hΩ hψ).toClass hΩ :=
      (congrArg M hcl.symm).trans (hM_toClass hmer)
    rw [hMcl, (hmer.smul_holomorphic hΩ hψ).coeff_toClass hΩ z j, vectorLaurentCoeff_eq hL]
    simp [hj]
  have hM_cont : Continuous M := by
    have hD : WithSeminorms (Subtype.val :
        {p : Seminorm ℂ (vectorMeromorphicSpace E hΩ) //
          ∀ δ' : locallyFinsuppWithin Ω ℕ, Continuous (p ∘ vectorMeromorphicStageIncl hΩ δ')} →
        Seminorm ℂ (vectorMeromorphicSpace E hΩ)) := ⟨rfl⟩
    let := hD.isTopologicalAddGroup
    refine hD.continuous_of_continuous_comp M fun p ↦ ?_
    refine hD.continuous_seminorm ⟨p.val.comp M, fun δ' ↦ ?_⟩
    have : IsUniformAddGroup (VectorMeromorphicStage E hΩ δ') :=
      vectorMeromorphicStage_isUniformAddGroup_aux hΩ δ'
    let Mδ : VectorMeromorphicStage E hΩ δ' →ₗ[ℂ] VectorMeromorphicStage E hΩ δ' :=
      { toFun := fun u ↦ ⟨M (vectorMeromorphicStageIncl hΩ δ' u), hM_stage δ' u⟩
        map_add' := fun u v ↦ Subtype.ext (by
          change M (vectorMeromorphicStageIncl hΩ δ' (u + v)) =
            M (vectorMeromorphicStageIncl hΩ δ' u) + M (vectorMeromorphicStageIncl hΩ δ' v)
          rw [map_add, map_add])
        map_smul' := fun c u ↦ Subtype.ext (by
          change M (vectorMeromorphicStageIncl hΩ δ' (c • u)) =
            c • M (vectorMeromorphicStageIncl hΩ δ' u)
          rw [map_smul, map_smul]) }
    have hMδ_cont : Continuous Mδ := by
      refine continuous_of_continuousAt_zero Mδ.toAddMonoidHom ?_
      rw [ContinuousAt, map_zero]
      refine ((vectorMeromorphicStage_hasBasis_zero hΩ δ').tendsto_iff
        (vectorMeromorphicStage_hasBasis_zero hΩ δ')).mpr ?_
      rintro ⟨K, q, ε⟩ ⟨⟨hK, hKsub⟩, hε⟩
      have hψ_cont : ContinuousOn ψ K := hψ.continuousOn.mono (hKsub.trans sdiff_subset)
      obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hψ_cont
      let C' : ℝ := max C 1
      have hC' : 0 < C' := by positivity
      refine ⟨(K, q, ε / C'), ⟨⟨hK, hKsub⟩, div_pos hε hC'⟩, fun u hu w hw ↦ ?_⟩
      have hw_reg : w ∈ Ω \ vectorMeromorphicPoles (vectorMeromorphicStageIncl hΩ δ' u) :=
        ⟨(hKsub hw).1, fun hp ↦ (hKsub hw).2 (vectorMeromorphicStage_poles_subset hΩ δ' u hp)⟩
      change q.val (vectorMeromorphicValue (M (vectorMeromorphicStageIncl hΩ δ' u)) w) < ε
      rw [hM_val _ w hw_reg, map_smul_eq_mul]
      calc ‖ψ w‖ * q.val (vectorMeromorphicValue (vectorMeromorphicStageIncl hΩ δ' u) w)
          ≤ C' * q.val (vectorMeromorphicValue (vectorMeromorphicStageIncl hΩ δ' u) w) :=
            mul_le_mul_of_nonneg_right ((hC w hw).trans (le_max_left _ _)) (apply_nonneg q.val _)
        _ < C' * (ε / C') := mul_lt_mul_of_pos_left (hu w hw) hC'
        _ = ε := mul_div_cancel₀ ε hC'.ne'
    exact (p.property δ').comp hMδ_cont
  exact ⟨M, hM_cont, hM_val, hM_stage, hM_clear⟩

/-- Construct a topological linear isomorphism between any fixed-divisor stage and
the holomorphic stage, implemented by multiplication by a Weierstrass function for `δ`. -/
private theorem exists_stage_equiv_holomorphic_via_mul :
    ∃ (M : vectorMeromorphicSpace E hΩ →ₗ[ℂ] vectorMeromorphicSpace E hΩ)
      (e : VectorMeromorphicStage E hΩ δ ≃L[ℂ] VectorMeromorphicStage E hΩ 0),
      Continuous M ∧
      ∀ u : VectorMeromorphicStage E hΩ δ,
        vectorMeromorphicStageIncl hΩ 0 (e u) = M (vectorMeromorphicStageIncl hΩ δ u) := by
  classical
  obtain ⟨ψ, hψ, hord⟩ := exists_holomorphic_with_divisor hΩ δ
  obtain ⟨M, hM_cont, hM_val, _, hM_clear⟩ := exists_mulHolomorphic_endomorphism (E := E) hΩ hψ
  have : IsUniformAddGroup (VectorMeromorphicStage E hΩ δ) :=
    vectorMeromorphicStage_isUniformAddGroup_aux hΩ δ
  have : IsUniformAddGroup (VectorMeromorphicStage E hΩ 0) :=
    vectorMeromorphicStage_isUniformAddGroup_aux hΩ 0
  have hM_to0 (u : VectorMeromorphicStage E hΩ δ) :
      M (vectorMeromorphicStageIncl hΩ δ u) ∈ vectorPoleBoundSubmodule (E := E) hΩ univ (fun _ ↦ 0) := by
    simp only [vectorPoleBoundSubmodule, Submodule.mem_iInf, LinearMap.mem_ker]
    rintro ⟨z, _⟩ ⟨j, hj⟩
    have hj0 : j < 0 := by simpa using hj
    have hu := u.property
    simp only [vectorPoleBoundSubmodule, Submodule.mem_iInf, LinearMap.mem_ker] at hu
    exact hM_clear (vectorMeromorphicStageIncl hΩ δ u) z (δ z.val)
      (fun k hk ↦ hu ⟨z, mem_univ _⟩ ⟨k, hk⟩) (hord z.val z.property) j hj0
  let fwd : VectorMeromorphicStage E hΩ δ →ₗ[ℂ] VectorMeromorphicStage E hΩ 0 :=
    { toFun := fun u ↦ ⟨M (vectorMeromorphicStageIncl hΩ δ u), hM_to0 u⟩
      map_add' := fun u v ↦ Subtype.ext (by
        change M (vectorMeromorphicStageIncl hΩ δ (u + v)) =
          M (vectorMeromorphicStageIncl hΩ δ u) + M (vectorMeromorphicStageIncl hΩ δ v)
        rw [map_add, map_add])
      map_smul' := fun c u ↦ Subtype.ext (by
        change M (vectorMeromorphicStageIncl hΩ δ (c • u)) =
          c • M (vectorMeromorphicStageIncl hΩ δ u)
        rw [map_smul, map_smul]) }
  have hψ_ne_off {w : ℂ} (hw : w ∈ Ω \ δ.support) : ψ w ≠ 0 := by
    have h0 : analyticOrderAt ψ w = 0 := by
      rw [hord w hw.1, notMem_support.mp hw.2, Nat.cast_zero]
    exact (analyticOrderAt_eq_zero.mp h0).resolve_left
      (not_not.mpr (hψ.analyticAt (hΩ.mem_nhds hw.1)))
  have hsupp0 : (0 : locallyFinsuppWithin Ω ℕ).support = ∅ := by
    ext w; simp [Function.mem_support]
  have hdiv_mer (v : VectorMeromorphicStage E hΩ 0) :
      IsVectorMeromorphicOn (fun w ↦ (ψ w)⁻¹ • vectorMeromorphicValue (vectorMeromorphicStageIncl hΩ 0 v) w)
        Ω δ.support := by
    have hU_open : IsOpen (Ω \ δ.support) := vectorMeromorphicStage_isOpen_sdiff_support hΩ δ
    have hv_hol : VectorHolomorphicOn (vectorMeromorphicValue (vectorMeromorphicStageIncl hΩ 0 v)) Ω := by
      have h1 := vectorMeromorphicStage_value_holomorphic hΩ 0 v
      rwa [hsupp0, sdiff_empty] at h1
    refine ⟨δ.supportWithinDomain, δ.discreteSupport, hU_open, ?_, fun z hz ↦ ?_⟩
    · refine differentiableOn_of_weaklyHolomorphicOn hU_open _ fun φ ↦ ?_
      have hψ_inv : DifferentiableOn ℂ (fun w ↦ (ψ w)⁻¹) (Ω \ δ.support) :=
        (hψ.mono sdiff_subset).inv fun w hw ↦ hψ_ne_off hw
      simpa [Function.comp_def, map_smul, smul_eq_mul] using
        hψ_inv.fun_mul ((vectorHolomorphicOn_weaklyHolomorphic hΩ hv_hol φ).mono sdiff_subset)
    · have hzΩ : z ∈ Ω := δ.supportWithinDomain hz
      obtain ⟨r₀, hr₀, hcb₀, hisol₀⟩ := exists_isolating_closedBall hΩ δ hzΩ
      have hψan : AnalyticAt ℂ ψ z := hψ.analyticAt (hΩ.mem_nhds hzΩ)
      obtain ⟨q, hq_an, hqz_ne, hq_ev⟩ := (hψan.analyticOrderAt_eq_natCast).mp (hord z hzΩ)
      obtain ⟨r₁, hr₁, hq_ball⟩ := Metric.mem_nhds_iff.mp
        (hq_an.eventually_analyticAt.and ((hq_an.continuousAt.eventually_ne hqz_ne).and hq_ev))
      let r := min r₀ r₁
      have hr : 0 < r := lt_min hr₀ hr₁
      have hball_sub : Metric.ball z r \ {z} ⊆ Ω \ δ.support := fun w hw ↦ by
        have hwcb : w ∈ Metric.closedBall z r₀ :=
          Metric.ball_subset_closedBall (Metric.ball_subset_ball (min_le_left _ _) hw.1)
        exact ⟨hcb₀ hwcb, fun hws ↦ hw.2 (mem_singleton_iff.mp (hisol₀ ⟨hwcb, hws⟩))⟩
      refine ⟨δ z, r, fun w ↦ (q w)⁻¹ • vectorMeromorphicValue (vectorMeromorphicStageIncl hΩ 0 v) w,
        hr, hball_sub, ?_, ?_⟩
      · refine differentiableOn_of_weaklyHolomorphicOn Metric.isOpen_ball _ fun φ ↦ ?_
        have hqd : DifferentiableOn ℂ q (Metric.ball z r) := fun w hw ↦
          (hq_ball (Metric.ball_subset_ball (min_le_right _ _) hw)).1.differentiableAt.differentiableWithinAt
        have hqinv : DifferentiableOn ℂ (fun w ↦ (q w)⁻¹) (Metric.ball z r) :=
          hqd.inv fun w hw ↦ (hq_ball (Metric.ball_subset_ball (min_le_right _ _) hw)).2.1
        have hvb := (vectorHolomorphicOn_weaklyHolomorphic hΩ hv_hol φ).mono
          ((Metric.ball_subset_ball (min_le_left r₀ r₁)).trans (Metric.ball_subset_closedBall.trans hcb₀))
        simpa [Function.comp_def, map_smul, smul_eq_mul] using hqinv.fun_mul hvb
      · intro w hw
        have hψw : ψ w = (w - z) ^ (δ z) * q w :=
          (hq_ball (Metric.ball_subset_ball (min_le_right _ _) hw.1)).2.2
        have hpow_ne : (w - z) ^ (δ z) ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hw.2)
        dsimp only
        rw [smul_smul, hψw, mul_inv, ← mul_assoc, mul_inv_cancel₀ hpow_ne, one_mul]
  have hdiv_mem (v : VectorMeromorphicStage E hΩ 0) :
      (hdiv_mer v).toClass hΩ ∈ vectorPoleBoundSubmodule (E := E) hΩ univ (fun z ↦ δ z) := by
    simp only [vectorPoleBoundSubmodule, Submodule.mem_iInf, LinearMap.mem_ker]
    rintro ⟨z, _⟩ ⟨j, hj⟩
    change vectorMeromorphicCoeff ((hdiv_mer v).toClass hΩ) z j = 0
    by_cases hzs : (z : ℂ) ∈ δ.support
    · have hψan : AnalyticAt ℂ ψ z := hψ.analyticAt (hΩ.mem_nhds z.property)
      obtain ⟨q, hq_an, hqz_ne, hq_ev⟩ := (hψan.analyticOrderAt_eq_natCast).mp (hord z.val z.property)
      obtain ⟨r₁, hr₁, hq_ball⟩ := Metric.mem_nhds_iff.mp
        (hq_an.eventually_analyticAt.and ((hq_an.continuousAt.eventually_ne hqz_ne).and hq_ev))
      obtain ⟨r₂, hr₂, hball₂⟩ := Metric.nhds_basis_ball.mem_iff.mp (hΩ.mem_nhds z.property)
      let r := min r₁ r₂
      have hr : 0 < r := lt_min hr₁ hr₂
      let G (w : ℂ) : E := (q w)⁻¹ • vectorMeromorphicValue (vectorMeromorphicStageIncl hΩ 0 v) w
      have hv_hol : VectorHolomorphicOn (vectorMeromorphicValue (vectorMeromorphicStageIncl hΩ 0 v)) Ω := by
        have h1 := vectorMeromorphicStage_value_holomorphic hΩ 0 v
        rwa [hsupp0, sdiff_empty] at h1
      have hGw : WeaklyHolomorphicOn G (Metric.ball (z : ℂ) r) := by
        intro φ
        have hqd : DifferentiableOn ℂ q (Metric.ball (z : ℂ) r) := fun w hw ↦
          (hq_ball (Metric.ball_subset_ball (min_le_left _ _) hw)).1.differentiableAt.differentiableWithinAt
        have hqinv : DifferentiableOn ℂ (fun w ↦ (q w)⁻¹) (Metric.ball (z : ℂ) r) :=
          hqd.inv fun w hw ↦ (hq_ball (Metric.ball_subset_ball (min_le_left _ _) hw)).2.1
        have hvb : DifferentiableOn ℂ (φ ∘ vectorMeromorphicValue (vectorMeromorphicStageIncl hΩ 0 v))
            (Metric.ball (z : ℂ) r) :=
          (vectorHolomorphicOn_weaklyHolomorphic hΩ hv_hol φ).mono
            ((Metric.ball_subset_ball (min_le_right r₁ r₂)).trans hball₂)
        simpa [G, Function.comp_def, map_smul, smul_eq_mul] using hqinv.fun_mul hvb
      obtain ⟨b, hb⟩ := (weaklyHolomorphicOn_iff_taylor Metric.isOpen_ball
        (Metric.isConnected_ball hr) G).mp hGw z.val (Metric.mem_ball_self hr)
      have hEq : EqOn G (fun w ↦ (w - (z : ℂ)) ^ (δ z.val) •
          ((ψ w)⁻¹ • vectorMeromorphicValue (vectorMeromorphicStageIncl hΩ 0 v) w))
          (Metric.ball (z : ℂ) r \ {(z : ℂ)}) := by
        intro w hw
        have hψw : ψ w = (w - (z : ℂ)) ^ (δ z.val) * q w :=
          (hq_ball (Metric.ball_subset_ball (min_le_left _ _) hw.1)).2.2
        have hpow_ne : (w - (z : ℂ)) ^ (δ z.val) ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hw.2)
        dsimp only [G]
        rw [smul_smul, hψw, mul_inv, ← mul_assoc, mul_inv_cancel₀ hpow_ne, one_mul]
      have hL := hasVectorLaurentSeriesAt_of_taylor hr hb hEq
      rw [(hdiv_mer v).coeff_toClass hΩ z j, vectorLaurentCoeff_eq hL]
      simp [show j < -(δ z.val : ℤ) from hj]
    · rw [(hdiv_mer v).coeff_of_regular hΩ z hzs j]
      have hδ0 : δ z.val = 0 := notMem_support.mp hzs
      have hj0 : j < 0 := by omega
      simp [hj0]
  let invFun : VectorMeromorphicStage E hΩ 0 → VectorMeromorphicStage E hΩ δ :=
    fun v ↦ ⟨(hdiv_mer v).toClass hΩ, hdiv_mem v⟩
  have hinv_val (v : VectorMeromorphicStage E hΩ 0) {w : ℂ} (hw : w ∈ Ω \ δ.support) :
      vectorMeromorphicValue (vectorMeromorphicStageIncl hΩ δ (invFun v)) w =
        (ψ w)⁻¹ • vectorMeromorphicValue (vectorMeromorphicStageIncl hΩ 0 v) w := by
    change vectorMeromorphicValue ((hdiv_mer v).toClass hΩ) w = _
    conv_lhs => rw [vectorMeromorphicValue, dite_eq_left hw.1]
    rw [(hdiv_mer v).coeff_of_regular hΩ ⟨w, hw.1⟩ hw.2 0]
    simp
  have hleft : Function.LeftInverse invFun fwd := by
    intro u
    apply Subtype.ext
    change (hdiv_mer (fwd u)).toClass hΩ = vectorMeromorphicStageIncl hΩ δ u
    obtain ⟨hmer, hcl⟩ := vectorMeromorphicValue_represents (vectorMeromorphicStageIncl hΩ δ u)
    rw [← hcl, (hdiv_mer (fwd u)).toClass_eq_iff hΩ hmer]
    intro w hw
    have hw_reg : w ∈ Ω \ vectorMeromorphicPoles (vectorMeromorphicStageIncl hΩ δ u) :=
      ⟨hw.1, fun hp ↦ hw.2 (Or.inr hp)⟩
    have hw_off : w ∈ Ω \ δ.support := ⟨hw.1, fun hs ↦ hw.2 (Or.inl hs)⟩
    change (ψ w)⁻¹ • vectorMeromorphicValue (M (vectorMeromorphicStageIncl hΩ δ u)) w = _
    rw [hM_val _ w hw_reg, smul_smul, inv_mul_cancel₀ (hψ_ne_off hw_off), one_smul]
  have hright : Function.RightInverse invFun fwd := by
    intro v
    apply Subtype.ext
    change M (vectorMeromorphicStageIncl hΩ δ (invFun v)) = vectorMeromorphicStageIncl hΩ 0 v
    obtain ⟨hmer1, hcl1⟩ := vectorMeromorphicValue_represents (M (vectorMeromorphicStageIncl hΩ δ (invFun v)))
    obtain ⟨hmer2, hcl2⟩ := vectorMeromorphicValue_represents (vectorMeromorphicStageIncl hΩ 0 v)
    rw [← hcl1, ← hcl2, hmer1.toClass_eq_iff hΩ hmer2]
    intro w hw
    have hcont1 : ContinuousAt (vectorMeromorphicValue (M (vectorMeromorphicStageIncl hΩ δ (invFun v)))) w :=
      hmer1.2.2.2.1.continuousOn.continuousAt
        (hmer1.2.2.1.mem_nhds ⟨hw.1, fun hp ↦ hw.2 (Or.inl hp)⟩)
    have hcont2 : ContinuousAt (vectorMeromorphicValue (vectorMeromorphicStageIncl hΩ 0 v)) w :=
      hmer2.2.2.2.1.continuousOn.continuousAt
        (hmer2.2.2.1.mem_nhds ⟨hw.1, fun hp ↦ hw.2 (Or.inr hp)⟩)
    obtain ⟨r, hr, hcb, hisol⟩ := exists_isolating_closedBall hΩ δ hw.1
    have hev : vectorMeromorphicValue (M (vectorMeromorphicStageIncl hΩ δ (invFun v))) =ᶠ[𝓝[≠] w]
        vectorMeromorphicValue (vectorMeromorphicStageIncl hΩ 0 v) := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds w hr),
        self_mem_nhdsWithin] with x hx hxw
      have hx_off : x ∈ Ω \ δ.support :=
        ⟨hcb hx, fun hxs ↦ hxw (mem_singleton_iff.mp (hisol ⟨hx, hxs⟩))⟩
      have hx_reg : x ∈ Ω \ vectorMeromorphicPoles (vectorMeromorphicStageIncl hΩ δ (invFun v)) :=
        ⟨hx_off.1, fun hp ↦ hx_off.2 (vectorMeromorphicStage_poles_subset hΩ δ (invFun v) hp)⟩
      rw [hM_val _ x hx_reg, hinv_val v hx_off, smul_smul, mul_inv_cancel₀ (hψ_ne_off hx_off), one_smul]
    exact tendsto_nhds_unique (hcont1.tendsto.mono_left nhdsWithin_le_nhds)
      ((hcont2.tendsto.mono_left nhdsWithin_le_nhds).congr' hev.symm)
  let eqv : VectorMeromorphicStage E hΩ δ ≃ₗ[ℂ] VectorMeromorphicStage E hΩ 0 :=
    LinearEquiv.ofLinearMap fwd
      { toFun := invFun
        map_add' := fun v₁ v₂ ↦ by
          apply hleft.injective
          rw [hright, map_add, hright, hright]
        map_smul' := fun c v ↦ by
          apply hleft.injective
          rw [hright, map_smul, hright, RingHom.id_apply] }
      (LinearMap.ext hright) (LinearMap.ext hleft)
  have hfwd_cont : Continuous fwd := by
    refine continuous_of_continuousAt_zero fwd.toAddMonoidHom ?_
    rw [ContinuousAt, map_zero]
    refine ((vectorMeromorphicStage_hasBasis_zero hΩ δ).tendsto_iff
      (vectorMeromorphicStage_hasBasis_zero hΩ 0)).mpr ?_
    rintro ⟨L, p, ε⟩ ⟨⟨hL, hLsub⟩, hε⟩
    have hLΩ : L ⊆ Ω := hLsub.trans sdiff_subset
    have hF_fin : (L ∩ δ.support).Finite := locallyFinsuppWithin_finite_inter_compact hΩ δ hL hLΩ
    let F : Finset ℂ := hF_fin.toFinset
    choose r hr hcb hisol using fun z : F ↦
      exists_isolating_closedBall hΩ δ (hLΩ (hF_fin.mem_toFinset.mp z.property).1)
    let Uopen : Set ℂ := ⋃ z : F, Metric.ball z.val (r z / 2)
    have hUopen : IsOpen Uopen := isOpen_iUnion fun _ ↦ Metric.isOpen_ball
    let L' : Set ℂ := L \ Uopen
    have hL'_comp : IsCompact L' := hL.diff hUopen
    have hL'_sub : L' ⊆ Ω \ δ.support := fun w hw ↦ ⟨hLΩ hw.1, fun hws ↦ by
      have hwF : w ∈ F := hF_fin.mem_toFinset.mpr ⟨hw.1, hws⟩
      exact hw.2 (mem_iUnion.mpr ⟨⟨w, hwF⟩, Metric.mem_ball_self (half_pos (hr ⟨w, hwF⟩))⟩)⟩
    let S : Set ℂ := ⋃ z : F, Metric.sphere z.val (r z)
    have hS_comp : IsCompact S := isCompact_iUnion fun z ↦ isCompact_sphere z.val (r z)
    have hS_sub : S ⊆ Ω \ δ.support := fun w hw ↦ by
      obtain ⟨z, hzw⟩ := mem_iUnion.mp hw
      have hcbz := hcb z (Metric.sphere_subset_closedBall hzw)
      exact ⟨hcbz, fun hws ↦ Metric.ne_of_mem_sphere hzw (hr z).ne'
        (mem_singleton_iff.mp (hisol z ⟨Metric.sphere_subset_closedBall hzw, hws⟩))⟩
    let K : Set ℂ := L' ∪ S
    have hK_comp : IsCompact K := hL'_comp.union hS_comp
    have hK_sub : K ⊆ Ω \ δ.support := union_subset hL'_sub hS_sub
    obtain ⟨C, hC⟩ := hK_comp.exists_bound_of_continuousOn (hψ.continuousOn.mono (hK_sub.trans sdiff_subset))
    let C' : ℝ := max C 1
    have hC' : 0 < C' := by positivity
    refine ⟨(K, p, ε / (3 * C')), ⟨⟨hK_comp, hK_sub⟩, by positivity⟩, fun u hu w hwL ↦ ?_⟩
    have hval_hol : VectorHolomorphicOn (vectorMeromorphicValue (vectorMeromorphicStageIncl hΩ 0 (fwd u))) Ω := by
      have h1 := vectorMeromorphicStage_value_holomorphic hΩ 0 (fwd u)
      rwa [hsupp0, sdiff_empty] at h1
    have hK_bd (ξ : ℂ) (hξ : ξ ∈ K) :
        p.val (vectorMeromorphicValue (vectorMeromorphicStageIncl hΩ 0 (fwd u)) ξ) < ε / 3 := by
      have hξ_reg : ξ ∈ Ω \ vectorMeromorphicPoles (vectorMeromorphicStageIncl hΩ δ u) :=
        ⟨(hK_sub hξ).1, fun hp ↦ (hK_sub hξ).2 (vectorMeromorphicStage_poles_subset hΩ δ u hp)⟩
      change p.val (vectorMeromorphicValue (M (vectorMeromorphicStageIncl hΩ δ u)) ξ) < ε / 3
      rw [hM_val _ ξ hξ_reg, map_smul_eq_mul]
      calc ‖ψ ξ‖ * p.val (vectorMeromorphicValue (vectorMeromorphicStageIncl hΩ δ u) ξ)
          ≤ C' * p.val (vectorMeromorphicValue (vectorMeromorphicStageIncl hΩ δ u) ξ) :=
            mul_le_mul_of_nonneg_right ((hC ξ hξ).trans (le_max_left _ _)) (apply_nonneg p.val _)
        _ < C' * (ε / (3 * C')) := mul_lt_mul_of_pos_left (hu ξ hξ) hC'
        _ = ε / 3 := by field_simp [hC'.ne']
    change p.val (vectorMeromorphicValue (vectorMeromorphicStageIncl hΩ 0 (fwd u)) w) < ε
    by_cases hwU : w ∈ Uopen
    · obtain ⟨z, hwz⟩ := mem_iUnion.mp hwU
      have hbd := vectorHolomorphicOn_seminorm_le_two_mul_sphere (hr z) hΩ (hcb z) hval_hol
        p.val p.property (Metric.ball_subset_closedBall hwz)
      have hsup : (⨆ ξ : Metric.sphere z.val (r z),
          p.val (vectorMeromorphicValue (vectorMeromorphicStageIncl hΩ 0 (fwd u)) ξ.val)) ≤ ε / 3 :=
        Real.iSup_le (fun ξ ↦ (hK_bd ξ.val (Or.inr (mem_iUnion.mpr ⟨z, ξ.property⟩))).le) (by positivity)
      linarith
    · exact (hK_bd w (Or.inl ⟨hwL, hwU⟩)).trans (by linarith)
  have hinv_cont : Continuous eqv.symm := by
    refine continuous_of_continuousAt_zero eqv.symm.toAddMonoidHom ?_
    rw [ContinuousAt, map_zero]
    refine ((vectorMeromorphicStage_hasBasis_zero hΩ 0).tendsto_iff
      (vectorMeromorphicStage_hasBasis_zero hΩ δ)).mpr ?_
    rintro ⟨K, p, ε⟩ ⟨⟨hK, hKsub⟩, hε⟩
    have hψ_inv_cont : ContinuousOn (fun w ↦ (ψ w)⁻¹) K :=
      (hψ.continuousOn.mono (hKsub.trans sdiff_subset)).inv₀ fun w hw ↦ hψ_ne_off (hKsub hw)
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hψ_inv_cont
    let C' : ℝ := max C 1
    have hC' : 0 < C' := by positivity
    have hKsub0 : K ⊆ Ω \ (0 : locallyFinsuppWithin Ω ℕ).support := by
      rw [hsupp0, sdiff_empty]
      exact hKsub.trans sdiff_subset
    refine ⟨(K, p, ε / C'), ⟨⟨hK, hKsub0⟩, div_pos hε hC'⟩, fun v hv w hw ↦ ?_⟩
    change p.val (vectorMeromorphicValue (vectorMeromorphicStageIncl hΩ δ (invFun v)) w) < ε
    rw [hinv_val v (hKsub hw), map_smul_eq_mul]
    calc ‖(ψ w)⁻¹‖ * p.val (vectorMeromorphicValue (vectorMeromorphicStageIncl hΩ 0 v) w)
        ≤ C' * p.val (vectorMeromorphicValue (vectorMeromorphicStageIncl hΩ 0 v) w) :=
          mul_le_mul_of_nonneg_right ((hC w hw).trans (le_max_left _ _)) (apply_nonneg p.val _)
      _ < C' * (ε / C') := mul_lt_mul_of_pos_left (hv w hw) hC'
      _ = ε := mul_div_cancel₀ ε hC'.ne'
  exact ⟨M, ⟨eqv, hfwd_cont, hinv_cont⟩, hM_cont, fun _ ↦ rfl⟩

/-- Paper: Discussion after Lemma C.5.4.3, p. 973. The fixed-divisor stage is
linearly homeomorphic to the zero-divisor stage of holomorphic functions. -/
theorem vectorMeromorphicStage_equiv_holomorphic (hconn : IsConnected Ω) :
    Nonempty (VectorMeromorphicStage E hΩ δ ≃L[ℂ] VectorMeromorphicStage E hΩ 0) := by
  clear hconn
  obtain ⟨_, e, _, _⟩ := exists_stage_equiv_holomorphic_via_mul (E := E) hΩ δ
  exact ⟨e⟩

/-- Every stage inclusion is continuous into the Holdgrün topology. -/
private theorem continuous_vectorMeromorphicStageIncl :
    Continuous (vectorMeromorphicStageIncl (E := E) hΩ δ) := by
  have : IsUniformAddGroup (VectorMeromorphicStage E hΩ δ) :=
    vectorMeromorphicStage_isUniformAddGroup_aux hΩ δ
  have hD : WithSeminorms (Subtype.val :
      {p : Seminorm ℂ (vectorMeromorphicSpace E hΩ) //
        ∀ δ' : locallyFinsuppWithin Ω ℕ, Continuous (p ∘ vectorMeromorphicStageIncl hΩ δ')} →
      Seminorm ℂ (vectorMeromorphicSpace E hΩ)) := ⟨rfl⟩
  let := hD.isTopologicalAddGroup
  exact hD.continuous_of_continuous_comp (vectorMeromorphicStageIncl hΩ δ) fun p ↦ p.property δ

omit δ in
/-- Every meromorphic class lies in some fixed-divisor stage (determined by its own poles). -/
private theorem exists_stage_mem (u : vectorMeromorphicSpace E hΩ) :
    ∃ (δ : locallyFinsuppWithin Ω ℕ) (u' : VectorMeromorphicStage E hΩ δ),
      vectorMeromorphicStageIncl hΩ δ u' = u := by
  classical
  obtain ⟨hmer, _⟩ := vectorMeromorphicValue_represents u
  let ordNat (z : Ω) : ℕ :=
    match vectorMeromorphicOrder u z with
    | ⊤ => 0
    | (k : ℤ) => (-k).toNat
  let f (w : ℂ) : ℕ := if hw : w ∈ Ω then ordNat ⟨w, hw⟩ else 0
  have hsupp_eq : Function.support f = vectorMeromorphicPoles u := by
    ext w
    simp only [Function.mem_support, f, vectorMeromorphicPoles, mem_ofPred_eq]
    by_cases hw : w ∈ Ω
    · simp only [hw, exists_true_left]
      cases hord : vectorMeromorphicOrder u ⟨w, hw⟩ with
      | top => simp [ordNat, hord]
      | coe k =>
        simp only [ordNat, hord]
        change (-k).toNat ≠ 0 ↔ ((k : ℤ) : WithTop ℤ) < ((0 : ℤ) : WithTop ℤ)
        rw [WithTop.coe_lt_coe]
        omega
    · simp [hw]
  have hsupp_sub : Function.support f ⊆ Ω := hsupp_eq ▸ hmer.1
  have hsupp_loc : ∀ z ∈ Ω, ∃ t ∈ 𝓝 z, (t ∩ Function.support f).Finite := by
    intro z hz
    rw [hsupp_eq]
    by_cases hzp : z ∈ vectorMeromorphicPoles u
    · obtain ⟨_, r, _, hr, hsub, _, _⟩ := hmer.2.2.2.2 z hzp
      refine ⟨Metric.ball z r, Metric.ball_mem_nhds z hr, (Set.finite_singleton z).subset ?_⟩
      rintro w ⟨hwb, hwp⟩
      by_contra hne
      exact (hsub ⟨hwb, hne⟩).2 hwp
    · refine ⟨Ω \ vectorMeromorphicPoles u, hmer.2.2.1.mem_nhds ⟨hz, hzp⟩, ?_⟩
      have hempty : (Ω \ vectorMeromorphicPoles u) ∩ vectorMeromorphicPoles u = ∅ := by
        ext w; simp
      rw [hempty]
      exact Set.finite_empty
  let δ : locallyFinsuppWithin Ω ℕ := ⟨f, hsupp_sub, hsupp_loc⟩
  have hu_mem : u ∈ vectorPoleBoundSubmodule (E := E) hΩ univ (fun z ↦ δ z) := by
    refine (mem_vectorPoleBoundSubmodule_iff hΩ univ (fun z ↦ δ z) u).mpr fun z _ ↦ ?_
    change (-(f z.val : ℤ) : WithTop ℤ) ≤ vectorMeromorphicOrder u z
    simp only [f, dite_eq_left z.property]
    cases hord : vectorMeromorphicOrder u z with
    | top => exact le_top
    | coe k =>
      change ((-(ordNat z : ℤ) : ℤ) : WithTop ℤ) ≤ ((k : ℤ) : WithTop ℤ)
      rw [WithTop.coe_le_coe]
      simp only [ordNat, hord]
      omega
  exact ⟨δ, ⟨u, hu_mem⟩, rfl⟩

omit δ in
/-- For `z ∈ Ω` and `m : ℕ`, the single principal term `v ↦ ((w - z) ^ (m + 1))⁻¹ • v`
defines a linear map `E →ₗ[ℂ] vectorMeromorphicSpace E hΩ` with exact pole `-(m + 1)` at `z`,
no poles elsewhere, and value `((w - z) ^ (m + 1))⁻¹ • v` off `{z}`. -/
private theorem exists_singlePrincipalTerm (z : Ω) (m : ℕ) :
    ∃ S : E →ₗ[ℂ] vectorMeromorphicSpace E hΩ,
      (∀ (v : E) (w : ℂ), w ∈ Ω \ {(z : ℂ)} →
        vectorMeromorphicValue (S v) w = ((w - (z : ℂ)) ^ (m + 1))⁻¹ • v) ∧
      (∀ (v : E) (j : ℤ),
        vectorMeromorphicCoeff (S v) z j = if j = -((m + 1 : ℕ) : ℤ) then v else 0) ∧
      (∀ (v : E) (z' : Ω), z' ≠ z → ∀ j < (0 : ℤ),
        vectorMeromorphicCoeff (S v) z' j = 0) := by
  let f (v : E) (w : ℂ) : E := ((w - (z : ℂ)) ^ (m + 1))⁻¹ • v
  have hf (v : E) : IsVectorMeromorphicOn (f v) Ω {(z : ℂ)} := by
    refine ⟨singleton_subset_iff.mpr z.property,
      isDiscrete_iff_discreteTopology.mpr inferInstance,
      hΩ.sdiff isClosed_singleton, ?_, ?_⟩
    · refine differentiableOn_of_weaklyHolomorphicOn (hΩ.sdiff isClosed_singleton) _ fun φ ↦ ?_
      have hne : ∀ w ∈ Ω \ {(z : ℂ)}, (w - (z : ℂ)) ^ (m + 1) ≠ 0 :=
        fun w hw ↦ pow_ne_zero _ (sub_ne_zero.mpr hw.2)
      have hsc : DifferentiableOn ℂ (fun w ↦ ((w - (z : ℂ)) ^ (m + 1))⁻¹) (Ω \ {(z : ℂ)}) :=
        ((differentiableOn_id.sub_const _).pow (m + 1)).inv hne
      have hcomp : (φ ∘ f v) = fun w ↦ ((w - (z : ℂ)) ^ (m + 1))⁻¹ * φ v := by
        ext w; simp [f, map_smul, smul_eq_mul]
      rw [hcomp]
      exact hsc.fun_mul (differentiableOn_const (φ v))
    · intro w hw
      have hwz : w = (z : ℂ) := mem_singleton_iff.mp hw
      subst hwz
      obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_ball.mem_iff.mp (hΩ.mem_nhds z.property)
      refine ⟨m + 1, r, fun _ ↦ v, hr, sdiff_subset_sdiff hball Subset.rfl,
        differentiableOn_const v, fun x hx ↦ ?_⟩
      have hne : (x - (z : ℂ)) ^ (m + 1) ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hx.2)
      simp only [f, smul_smul, mul_inv_cancel₀ hne, one_smul]
  let S : E →ₗ[ℂ] vectorMeromorphicSpace E hΩ :=
    { toFun := fun v ↦ (hf v).toClass hΩ
      map_add' := fun v₁ v₂ ↦ Subtype.ext <| by
        change Germ.ofFun (f (v₁ + v₂)) = Germ.ofFun (f v₁ + f v₂)
        congr 1; ext w; simp [f, smul_add]
      map_smul' := fun c v ↦ Subtype.ext <| by
        change Germ.ofFun (f (c • v)) = Germ.ofFun (fun w ↦ c • f v w)
        congr 1; ext w; simp [f, smul_comm _ c] }
  refine ⟨S, ?_, ?_, ?_⟩
  · intro v w hw
    simp only [vectorMeromorphicValue, dite_eq_left hw.1]
    change vectorMeromorphicCoeff ((hf v).toClass hΩ) ⟨w, hw.1⟩ 0 = _
    rw [(hf v).coeff_of_regular hΩ ⟨w, hw.1⟩ hw.2 0]
    simp [f]
  · intro v j
    change vectorMeromorphicCoeff ((hf v).toClass hΩ) z j = _
    let b (n : ℕ) : E := if n = 0 then v else 0
    have hb : ∀ r₁ > 0, Metric.closedBall (z : ℂ) r₁ ⊆ Metric.ball (z : ℂ) 1 →
        TendstoUniformlyOn (fun n w ↦ ∑ k ∈ Finset.range n, (w - (z : ℂ)) ^ k • b k)
          (fun _ ↦ v) atTop (Metric.closedBall (z : ℂ) r₁) := by
      intro r₁ _ _ u hu
      refine Filter.eventually_atTop.mpr ⟨1, fun n hn w _ ↦ ?_⟩
      have hsum : (∑ k ∈ Finset.range n, (w - (z : ℂ)) ^ k • b k) = v := by
        rw [Finset.sum_eq_single 0]
        · simp [b]
        · intro k _ hk; simp [b, hk]
        · intro h0; exact (h0 (Finset.mem_range.mpr (by omega))).elim
      dsimp only
      rw [hsum]
      exact refl_mem_uniformity hu
    have hEq : EqOn (fun _ ↦ v) (fun w ↦ (w - (z : ℂ)) ^ (m + 1) • f v w)
        (Metric.ball (z : ℂ) 1 \ {(z : ℂ)}) := by
      intro w hw
      have hne : (w - (z : ℂ)) ^ (m + 1) ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hw.2)
      simp only [f, smul_smul, mul_inv_cancel₀ hne, one_smul]
    have hL := hasVectorLaurentSeriesAt_of_taylor one_pos hb hEq
    rw [(hf v).coeff_toClass hΩ z j, vectorLaurentCoeff_eq hL]
    dsimp only [b]
    by_cases hlt : j < -((m + 1 : ℕ) : ℤ)
    · rw [ite_eq_right (by omega : ¬ -((m + 1 : ℕ) : ℤ) ≤ j),
        ite_eq_right (by omega : j ≠ -((m + 1 : ℕ) : ℤ))]
    · by_cases heq : j = -((m + 1 : ℕ) : ℤ)
      · subst heq; simp
      · rw [ite_eq_left (by omega : -((m + 1 : ℕ) : ℤ) ≤ j),
          ite_eq_right (by omega : (j + ((m + 1 : ℕ) : ℤ)).toNat ≠ 0),
          ite_eq_right heq]
  · intro v z' hz' j hj
    change vectorMeromorphicCoeff ((hf v).toClass hΩ) z' j = 0
    have hne : (z' : ℂ) ∉ ({(z : ℂ)} : Set ℂ) := fun h ↦ hz' (Subtype.ext (mem_singleton_iff.mp h))
    rw [(hf v).coeff_of_regular hΩ z' hne j]
    simp [hj]

omit δ in
/-- The Holdgrün topology induces the compact-convergence topology on the holomorphic stage `δ = 0`. -/
private theorem vectorMeromorphicStage_isEmbedding_zero :
    Topology.IsEmbedding (vectorMeromorphicStageIncl (E := E) hΩ 0) := by
  classical
  have : IsUniformAddGroup (VectorMeromorphicStage E hΩ 0) :=
    vectorMeromorphicStage_isUniformAddGroup_aux hΩ 0
  have hD : WithSeminorms (Subtype.val :
      {p : Seminorm ℂ (vectorMeromorphicSpace E hΩ) //
        ∀ δ' : locallyFinsuppWithin Ω ℕ, Continuous (p ∘ vectorMeromorphicStageIncl hΩ δ')} →
      Seminorm ℂ (vectorMeromorphicSpace E hΩ)) := ⟨rfl⟩
  let := hD.isTopologicalAddGroup
  have hincl_cont : Continuous (vectorMeromorphicStageIncl (E := E) hΩ 0) :=
    continuous_vectorMeromorphicStageIncl hΩ 0
  refine ⟨Topology.isInducing_iff_nhds.mpr fun x ↦ le_antisymm
    (tendsto_iff_comap.mp hincl_cont.continuousAt.tendsto) ?_, Subtype.val_injective⟩
  -- Reduce `comap (incl 0) (𝓝 (incl 0 x)) ≤ 𝓝 x` to `x = 0` by translation invariance.
  suffices hzero : Filter.comap (vectorMeromorphicStageIncl (E := E) hΩ 0) (𝓝 0) ≤ 𝓝 0 by
    intro s hs
    have hs0 : (fun y : VectorMeromorphicStage E hΩ 0 ↦ y + x) ⁻¹' s ∈ 𝓝 0 := by
      have hcont : ContinuousAt (fun y : VectorMeromorphicStage E hΩ 0 ↦ y + x) 0 :=
        (continuous_id.add continuous_const).continuousAt
      rw [ContinuousAt, zero_add] at hcont
      exact hcont hs
    obtain ⟨t, ht, hts⟩ := Filter.mem_comap.mp (hzero hs0)
    have ht' : (fun z : vectorMeromorphicSpace E hΩ ↦ z - vectorMeromorphicStageIncl hΩ 0 x) ⁻¹' t ∈
        𝓝 (vectorMeromorphicStageIncl hΩ 0 x) := by
      have hcont : ContinuousAt
          (fun z : vectorMeromorphicSpace E hΩ ↦ z - vectorMeromorphicStageIncl hΩ 0 x)
          (vectorMeromorphicStageIncl hΩ 0 x) :=
        (continuous_id.sub continuous_const).continuousAt
      rw [ContinuousAt, sub_self] at hcont
      exact hcont ht
    refine Filter.mem_comap.mpr ⟨_, ht', fun y hy ↦ ?_⟩
    have hmem : y - x ∈ vectorMeromorphicStageIncl hΩ 0 ⁻¹' t := by
      change vectorMeromorphicStageIncl hΩ 0 (y - x) ∈ t
      rw [map_sub]
      exact hy
    have h1 := hts hmem
    change (y - x) + x ∈ s at h1
    rwa [sub_add_cancel] at h1
  -- Check every basic zero-neighborhood `(K, p, ε)` in `Stage 0`.
  intro s hs
  obtain ⟨⟨K, p, ε⟩, ⟨⟨hK, hKsub⟩, hε⟩, hsub_s⟩ :=
    (vectorMeromorphicStage_hasBasis_zero hΩ 0).mem_iff.mp hs
  have hKΩ : K ⊆ Ω := hKsub.trans sdiff_subset
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · refine Filter.mem_comap.mpr ⟨univ, Filter.univ_mem, fun u _ ↦ hsub_s fun w hw ↦ hw.elim⟩
  -- Build a relatively compact open neighborhood `K ⊆ U ⊆ L ⊆ Ω` with `L` compact.
  have hball_cov : ∀ w : K, ∃ r > 0, Metric.closedBall w.val r ⊆ Ω := fun w ↦
    Metric.nhds_basis_closedBall.mem_iff.mp (hΩ.mem_nhds (hKΩ w.property))
  choose rcov hrcov_pos hrcov_sub using hball_cov
  obtain ⟨scov, hscov⟩ := hK.elim_finite_subcover (fun w : K ↦ Metric.ball w.val (rcov w))
    (fun _ ↦ Metric.isOpen_ball) (fun w hw ↦ mem_iUnion.mpr ⟨⟨w, hw⟩, Metric.mem_ball_self (hrcov_pos ⟨w, hw⟩)⟩)
  let U : Set ℂ := ⋃ w ∈ scov, Metric.ball w.val (rcov w)
  let L : Set ℂ := ⋃ w ∈ scov, Metric.closedBall w.val (rcov w)
  have hU_open : IsOpen U := isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball
  have hKU : K ⊆ U := hscov
  have hUL : U ⊆ L := iUnion₂_mono fun w _ ↦ Metric.ball_subset_closedBall
  have hL_comp : IsCompact L := scov.isCompact_biUnion fun w _ ↦ isCompact_closedBall _ _
  have hLΩ : L ⊆ Ω := iUnion₂_subset fun w _ ↦ hrcov_sub w
  -- Mittag-Leffler principal part subtraction on `L`.
  choose S hS_val hS_coeff_self hS_coeff_other using
    fun (z : Ω) (m : ℕ) ↦ exists_singlePrincipalTerm (E := E) hΩ z m
  let ordBound (u : vectorMeromorphicSpace E hΩ) (z : Ω) : ℕ :=
    match vectorMeromorphicOrder u z with
    | ⊤ => 0
    | (k : ℤ) => (-k).toNat
  have hordBound_coeff (u : vectorMeromorphicSpace E hΩ) (z : Ω) (j : ℤ)
      (hj : j < -(ordBound u z : ℤ)) : vectorMeromorphicCoeff u z j = 0 := by
    have hle : (-(ordBound u z : ℤ) : WithTop ℤ) ≤ vectorMeromorphicOrder u z := by
      cases hord : vectorMeromorphicOrder u z with
      | top => exact le_top
      | coe k =>
        change ((-(ordBound u z : ℤ) : ℤ) : WithTop ℤ) ≤ ((k : ℤ) : WithTop ℤ)
        rw [WithTop.coe_le_coe]
        simp only [ordBound, hord]
        omega
    have hmem : u ∈ vectorPoleBoundSubmodule (E := E) hΩ {z} (fun _ ↦ ordBound u z) :=
      (mem_vectorPoleBoundSubmodule_iff hΩ {z} (fun _ ↦ ordBound u z) u).mpr fun w hw ↦ by
        have hwz : w = z := mem_singleton_iff.mp hw
        subst hwz; exact hle
    simp only [vectorPoleBoundSubmodule, Submodule.mem_iInf, LinearMap.mem_ker] at hmem
    exact hmem ⟨z, mem_singleton z⟩ ⟨j, hj⟩
  have hordBound_eq_zero (u : vectorMeromorphicSpace E hΩ) (z : Ω)
      (hz : (z : ℂ) ∉ vectorMeromorphicPoles u) : ordBound u z = 0 := by
    cases hord : vectorMeromorphicOrder u z with
    | top => simp [ordBound, hord]
    | coe k =>
      simp only [ordBound, hord]
      have hge : 0 ≤ k := by
        by_contra hlt
        push Not at hlt
        refine hz ⟨z.property, ?_⟩
        rw [hord]
        change ((k : ℤ) : WithTop ℤ) < ((0 : ℤ) : WithTop ℤ)
        exact WithTop.coe_lt_coe.mpr hlt
      omega
  have hpoles_fin (u : vectorMeromorphicSpace E hΩ) :
      ({z : Ω | (z : ℂ) ∈ L ∩ vectorMeromorphicPoles u}).Finite := by
    obtain ⟨δu, u', hu'⟩ := exists_stage_mem hΩ u
    have hsub : L ∩ vectorMeromorphicPoles u ⊆ L ∩ δu.support :=
      inter_subset_inter_right L (hu' ▸ vectorMeromorphicStage_poles_subset hΩ δu u')
    exact ((locallyFinsuppWithin_finite_inter_compact hΩ δu hL_comp hLΩ).subset hsub).preimage
      Subtype.val_injective.injOn
  let Fu (u : vectorMeromorphicSpace E hΩ) : Finset Ω := (hpoles_fin u).toFinset
  let PPsum (F : Finset Ω) (N : Ω → ℕ) (u : vectorMeromorphicSpace E hΩ) :
      vectorMeromorphicSpace E hΩ :=
    ∑ z ∈ F, ∑ m ∈ Finset.range (N z), S z m (vectorMeromorphicCoeff u z (-((m + 1 : ℕ) : ℤ)))
  have hPPsum_eq (u : vectorMeromorphicSpace E hΩ) (F : Finset Ω) (N : Ω → ℕ)
      (hFu : Fu u ⊆ F) (hFL : ∀ z ∈ F, (z : ℂ) ∈ L) (hN : ∀ z ∈ F, ordBound u z ≤ N z) :
      PPsum F N u = PPsum (Fu u) (ordBound u) u := by
    have hinner (z : Ω) (hzF : z ∈ F) :
        (∑ m ∈ Finset.range (N z), S z m (vectorMeromorphicCoeff u z (-((m + 1 : ℕ) : ℤ)))) =
        ∑ m ∈ Finset.range (ordBound u z), S z m (vectorMeromorphicCoeff u z (-((m + 1 : ℕ) : ℤ))) := by
      refine (Finset.sum_subset (Finset.range_mono (hN z hzF)) fun m _ hm ↦ ?_).symm
      have hge : ordBound u z ≤ m := Nat.le_of_not_lt (Finset.mem_range.not.mp hm)
      have hlt : -((m + 1 : ℕ) : ℤ) < -(ordBound u z : ℤ) := by omega
      rw [hordBound_coeff u z _ hlt, map_zero]
    calc PPsum F N u
        = ∑ z ∈ F, ∑ m ∈ Finset.range (ordBound u z),
            S z m (vectorMeromorphicCoeff u z (-((m + 1 : ℕ) : ℤ))) :=
          Finset.sum_congr rfl fun z hz ↦ hinner z hz
      _ = PPsum (Fu u) (ordBound u) u := by
          refine (Finset.sum_subset hFu fun z hzF hzFu ↦ ?_).symm
          have hz_np : (z : ℂ) ∉ vectorMeromorphicPoles u := fun hp ↦
            hzFu ((hpoles_fin u).mem_toFinset.mpr ⟨hFL z hzF, hp⟩)
          rw [hordBound_eq_zero u z hz_np, Finset.range_zero, Finset.sum_empty]
  let PP : vectorMeromorphicSpace E hΩ →ₗ[ℂ] vectorMeromorphicSpace E hΩ :=
    { toFun := fun u ↦ PPsum (Fu u) (ordBound u) u
      map_add' := fun u v ↦ by
        let F : Finset Ω := Fu u ∪ Fu v ∪ Fu (u + v)
        let N (z : Ω) : ℕ := max (max (ordBound u z) (ordBound v z)) (ordBound (u + v) z)
        have hFL : ∀ z ∈ F, (z : ℂ) ∈ L := by
          intro z hz
          simp only [F, Finset.mem_union] at hz
          rcases hz with (hz | hz) | hz
          · exact ((hpoles_fin u).mem_toFinset.mp hz).1
          · exact ((hpoles_fin v).mem_toFinset.mp hz).1
          · exact ((hpoles_fin (u + v)).mem_toFinset.mp hz).1
        have h1 := hPPsum_eq (u + v) F N Finset.subset_union_right hFL (fun z _ ↦ le_max_right _ _)
        have h2 := hPPsum_eq u F N (Finset.subset_union_left.trans Finset.subset_union_left) hFL
          (fun z _ ↦ (le_max_left _ _).trans (le_max_left _ _))
        have h3 := hPPsum_eq v F N (Finset.subset_union_right.trans Finset.subset_union_left) hFL
          (fun z _ ↦ (le_max_right _ _).trans (le_max_left _ _))
        rw [← h1, ← h2, ← h3]
        simp only [PPsum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
        have hc := (vectorMeromorphicCoeffLinearMap (E := E) hΩ z (-((m + 1 : ℕ) : ℤ))).map_add u v
        change vectorMeromorphicCoeff (u + v) z (-((m + 1 : ℕ) : ℤ)) =
          vectorMeromorphicCoeff u z (-((m + 1 : ℕ) : ℤ)) +
          vectorMeromorphicCoeff v z (-((m + 1 : ℕ) : ℤ)) at hc
        rw [hc, map_add]
      map_smul' := fun c u ↦ by
        let F : Finset Ω := Fu u ∪ Fu (c • u)
        let N (z : Ω) : ℕ := max (ordBound u z) (ordBound (c • u) z)
        have hFL : ∀ z ∈ F, (z : ℂ) ∈ L := by
          intro z hz
          rcases Finset.mem_union.mp hz with hz | hz
          · exact ((hpoles_fin u).mem_toFinset.mp hz).1
          · exact ((hpoles_fin (c • u)).mem_toFinset.mp hz).1
        have h1 := hPPsum_eq (c • u) F N Finset.subset_union_right hFL (fun z _ ↦ le_max_right _ _)
        have h2 := hPPsum_eq u F N Finset.subset_union_left hFL (fun z _ ↦ le_max_left _ _)
        rw [← h1, ← h2]
        simp only [PPsum, Finset.smul_sum, RingHom.id_apply]
        refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
        have hc := (vectorMeromorphicCoeffLinearMap (E := E) hΩ z (-((m + 1 : ℕ) : ℤ))).map_smul c u
        change vectorMeromorphicCoeff (c • u) z (-((m + 1 : ℕ) : ℤ)) =
          c • vectorMeromorphicCoeff u z (-((m + 1 : ℕ) : ℤ)) at hc
        rw [hc, map_smul] }
  let R : vectorMeromorphicSpace E hΩ →ₗ[ℂ] vectorMeromorphicSpace E hΩ := LinearMap.id - PP
  have hR_hol (u : vectorMeromorphicSpace E hΩ) :
      VectorHolomorphicOn (vectorMeromorphicValue (R u)) U := by
    obtain ⟨hmer, _⟩ := vectorMeromorphicValue_represents (R u)
    refine hmer.2.2.2.1.mono fun w hwU ↦ ⟨hLΩ (hUL hwU), fun hwp ↦ ?_⟩
    let z : Ω := ⟨w, hLΩ (hUL hwU)⟩
    have hcoeff_zero (j : ℤ) (hj : j < 0) : vectorMeromorphicCoeff (R u) z j = 0 := by
      let m : ℕ := (-j - 1).toNat
      have hjm : j = -((m + 1 : ℕ) : ℤ) := by omega
      let F : Finset Ω := insert z (Fu u)
      let N (x : Ω) : ℕ := max (ordBound u x) (m + 1)
      have hFL : ∀ x ∈ F, (x : ℂ) ∈ L := fun x hx ↦ by
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hUL hwU
        · exact ((hpoles_fin u).mem_toFinset.mp hx).1
      have hPeq : PP u = PPsum F N u :=
        (hPPsum_eq u F N (Finset.subset_insert z _) hFL (fun x _ ↦ le_max_left _ _)).symm
      have hcoeff_sub : vectorMeromorphicCoeff (R u) z j =
          vectorMeromorphicCoeff u z j - vectorMeromorphicCoeff (PP u) z j :=
        (vectorMeromorphicCoeffLinearMap (E := E) hΩ z j).map_sub u (PP u)
      rw [hcoeff_sub, hPeq]
      have hcoeff_PP : vectorMeromorphicCoeff (PPsum F N u) z j = vectorMeromorphicCoeff u z j := by
        change vectorMeromorphicCoeffLinearMap (E := E) hΩ z j (PPsum F N u) = _
        simp only [PPsum, map_sum]
        rw [Finset.sum_eq_single z]
        · rw [Finset.sum_eq_single m]
          · change vectorMeromorphicCoeff (S z m (vectorMeromorphicCoeff u z (-((m + 1 : ℕ) : ℤ)))) z j = _
            rw [hS_coeff_self, ite_eq_left hjm, ← hjm]
          · intro k _ hkm
            change vectorMeromorphicCoeff (S z k (vectorMeromorphicCoeff u z (-((k + 1 : ℕ) : ℤ)))) z j = 0
            rw [hS_coeff_self, ite_eq_right (by omega)]
          · intro hm; exact (hm (Finset.mem_range.mpr (lt_of_lt_of_le (Nat.lt_succ_self m) (le_max_right _ _)))).elim
        · intro x _ hxz
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          exact hS_coeff_other x k _ z (Ne.symm hxz) j hj
        · intro hzF; exact (hzF (Finset.mem_insert_self z _)).elim
      rw [hcoeff_PP, sub_self]
    have hmem : R u ∈ vectorPoleBoundSubmodule (E := E) hΩ {z} (fun _ ↦ 0) := by
      simp only [vectorPoleBoundSubmodule, Submodule.mem_iInf, LinearMap.mem_ker]
      rintro ⟨z', hz'⟩ ⟨j, hj⟩
      have hzz : z' = z := mem_singleton_iff.mp hz'
      subst hzz
      exact hcoeff_zero j (by simpa using hj)
    have hge := (mem_vectorPoleBoundSubmodule_iff hΩ {z} (fun _ ↦ 0) (R u)).mp hmem z (mem_singleton z)
    exact hwp.2.not_ge (by simpa using hge)
  have hR_zero (u : VectorMeromorphicStage E hΩ 0) :
      R (vectorMeromorphicStageIncl hΩ 0 u) = vectorMeromorphicStageIncl hΩ 0 u := by
    have hsupp0 : (0 : locallyFinsuppWithin Ω ℕ).support = ∅ := by ext w; simp [Function.mem_support]
    have hFu0 : Fu (vectorMeromorphicStageIncl hΩ 0 u) = ∅ := by
      ext z
      simp only [Fu, Set.Finite.mem_toFinset, mem_ofPred_eq, mem_inter_iff, Finset.notMem_empty,
        iff_false, not_and]
      intro _ hp
      have h1 := vectorMeromorphicStage_poles_subset hΩ 0 u hp
      rw [hsupp0] at h1
      exact h1
    change vectorMeromorphicStageIncl hΩ 0 u - PP (vectorMeromorphicStageIncl hΩ 0 u) = _
    have hPP0 : PP (vectorMeromorphicStageIncl hΩ 0 u) = 0 := by
      change PPsum (Fu (vectorMeromorphicStageIncl hΩ 0 u)) _ _ = 0
      rw [hFu0]; simp [PPsum]
    rw [hPP0, sub_zero]
  -- Build the continuous seminorm `Q u := ⨆ w : K, p (val (R u) w)`.
  have : Nonempty K := hKne.to_subtype
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hcont_K (u : vectorMeromorphicSpace E hΩ) :
      Continuous (fun w : K ↦ p.val (vectorMeromorphicValue (R u) w.val)) :=
    (p.property.comp_continuousOn (WeaklyHolomorphicOn.continuousOn_of_open hU_open _
      (vectorHolomorphicOn_weaklyHolomorphic hU_open (hR_hol u)))).comp_continuous
      continuous_subtype_val (fun w ↦ hKU w.property)
  have hbdd_K (u : vectorMeromorphicSpace E hΩ) :
      BddAbove (range fun w : K ↦ p.val (vectorMeromorphicValue (R u) w.val)) :=
    (isCompact_range (hcont_K u)).bddAbove
  let valLin (w : ℂ) : vectorMeromorphicSpace E hΩ →ₗ[ℂ] E :=
    { toFun := fun u ↦ vectorMeromorphicValue u w
      map_add' := fun u v ↦ vectorMeromorphicValue_add hΩ u v w
      map_smul' := fun c u ↦ vectorMeromorphicValue_smul hΩ c u w }
  let Q : Seminorm ℂ (vectorMeromorphicSpace E hΩ) :=
    { toFun := fun u ↦ ⨆ w : K, p.val (vectorMeromorphicValue (R u) w.val)
      map_zero' := by
        simp only [map_zero, vectorMeromorphicValue_zero]
        exact ciSup_const
      add_le' := fun u v ↦ ciSup_le fun w ↦ by
        have h1 : vectorMeromorphicValue (R (u + v)) w.val =
            vectorMeromorphicValue (R u) w.val + vectorMeromorphicValue (R v) w.val := by
          rw [map_add, vectorMeromorphicValue_add]
        rw [h1]
        exact (map_add_le_add p.val _ _).trans
          (add_le_add (le_ciSup (hbdd_K u) w) (le_ciSup (hbdd_K v) w))
      neg' := fun u ↦ by
        congr 1; ext w
        have h1 : vectorMeromorphicValue (R (-u)) w.val = -vectorMeromorphicValue (R u) w.val := by
          change valLin w.val (R (-u)) = -valLin w.val (R u)
          rw [map_neg, map_neg]
        rw [h1, map_neg_eq_map]
      smul' := fun c u ↦ by
        by_cases hc : c = 0
        · subst hc
          simp only [zero_smul, map_zero, vectorMeromorphicValue_zero, norm_zero, zero_mul]
          exact ciSup_const
        · have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
          have hval_eq (w : K) : p.val (vectorMeromorphicValue (R (c • u)) w.val) =
              ‖c‖ * p.val (vectorMeromorphicValue (R u) w.val) := by
            rw [map_smul, vectorMeromorphicValue_smul, map_smul_eq_mul]
          refine le_antisymm ?_ ?_
          · exact ciSup_le fun w ↦ by
              rw [hval_eq w]
              exact mul_le_mul_of_nonneg_left (le_ciSup (hbdd_K u) w) hc_pos.le
          · rw [← le_div_iff₀' hc_pos]
            refine ciSup_le fun w ↦ (le_div_iff₀' hc_pos).mpr ?_
            rw [← hval_eq w]
            exact le_ciSup (hbdd_K (c • u)) w }
  -- Show `Q ∘ incl δ'` is continuous on every stage `δ'`.
  have hQ_stage (δ' : locallyFinsuppWithin Ω ℕ) :
      Continuous (Q ∘ vectorMeromorphicStageIncl hΩ δ') := by
    have : IsUniformAddGroup (VectorMeromorphicStage E hΩ δ') :=
      vectorMeromorphicStage_isUniformAddGroup_aux hΩ δ'
    let q : Seminorm ℂ (VectorMeromorphicStage E hΩ δ') := Q.comp (vectorMeromorphicStageIncl hΩ δ')
    have hq_zero (η : ℝ) (hη : 0 < η) :
        {u : VectorMeromorphicStage E hΩ δ' | q u < η} ∈ 𝓝 0 := by
      have hFδ_fin : ({z : Ω | (z : ℂ) ∈ L ∩ δ'.support}).Finite :=
        (locallyFinsuppWithin_finite_inter_compact hΩ δ' hL_comp hLΩ).preimage
          Subtype.val_injective.injOn
      let Fδ : Finset Ω := hFδ_fin.toFinset
      let FK : Finset Ω := Fδ.filter fun z ↦ (z : ℂ) ∈ K
      have hisol_K : ∀ z : FK, ∃ r > 0, Metric.closedBall (z.val : ℂ) r ⊆ U ∧
          Metric.closedBall (z.val : ℂ) r ∩ δ'.support ⊆ {(z.val : ℂ)} := by
        intro z
        have hzK : (z.val : ℂ) ∈ K := (Finset.mem_filter.mp z.property).2
        obtain ⟨r₁, hr₁, _, hisol₁⟩ := exists_isolating_closedBall hΩ δ' z.val.property
        obtain ⟨r₂, hr₂, hcb₂⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU_open.mem_nhds (hKU hzK))
        refine ⟨min r₁ r₂, lt_min hr₁ hr₂,
          (Metric.closedBall_subset_closedBall (min_le_right _ _)).trans hcb₂,
          (inter_subset_inter_left _ (Metric.closedBall_subset_closedBall (min_le_left _ _))).trans hisol₁⟩
      choose rK hrK_pos hrK_sub hrK_isol using hisol_K
      let Uopen : Set ℂ := ⋃ z : FK, Metric.ball (z.val : ℂ) (rK z / 2)
      let K' : Set ℂ := K \ Uopen
      let Ssp : Set ℂ := ⋃ z : FK, Metric.sphere (z.val : ℂ) (rK z)
      let Mcomp : Set ℂ := K' ∪ Ssp
      have hK'_comp : IsCompact K' := hK.diff (isOpen_iUnion fun _ ↦ Metric.isOpen_ball)
      have hK'_sub : K' ⊆ Ω \ δ'.support := by
        rintro w ⟨hwK, hwU⟩
        refine ⟨hKΩ hwK, fun hws ↦ hwU ?_⟩
        have hwFδ : (⟨w, hKΩ hwK⟩ : Ω) ∈ Fδ := hFδ_fin.mem_toFinset.mpr ⟨hUL (hKU hwK), hws⟩
        have hwFK : (⟨w, hKΩ hwK⟩ : Ω) ∈ FK := Finset.mem_filter.mpr ⟨hwFδ, hwK⟩
        exact mem_iUnion.mpr ⟨⟨⟨w, hKΩ hwK⟩, hwFK⟩, Metric.mem_ball_self (half_pos (hrK_pos _))⟩
      have hSsp_comp : IsCompact Ssp := isCompact_iUnion fun z ↦ isCompact_sphere _ _
      have hSsp_sub : Ssp ⊆ Ω \ δ'.support := by
        intro w hw
        obtain ⟨z, hzw⟩ := mem_iUnion.mp hw
        have hcb := hrK_sub z (Metric.sphere_subset_closedBall hzw)
        exact ⟨hLΩ (hUL hcb), fun hws ↦ Metric.ne_of_mem_sphere hzw (hrK_pos z).ne'
          (mem_singleton_iff.mp (hrK_isol z ⟨Metric.sphere_subset_closedBall hzw, hws⟩))⟩
      have hM_comp : IsCompact Mcomp := hK'_comp.union hSsp_comp
      have hM_sub : Mcomp ⊆ Ω \ δ'.support := union_subset hK'_sub hSsp_sub
      -- Uniform bounds for `((ξ - z) ^ (m + 1))⁻¹` on `Mcomp`.
      have hC_ex : ∀ (z : Fδ) (m : ℕ), ∃ C > 0,
          ∀ ξ ∈ Mcomp, ‖((ξ - (z.val : ℂ)) ^ (m + 1))⁻¹‖ ≤ C := by
        intro z m
        have hzs : (z.val : ℂ) ∈ δ'.support := (hFδ_fin.mem_toFinset.mp z.property).2
        have hne : ∀ ξ ∈ Mcomp, (ξ - (z.val : ℂ)) ^ (m + 1) ≠ 0 := fun ξ hξ ↦
          pow_ne_zero _ (sub_ne_zero.mpr fun heq ↦ (hM_sub hξ).2 (heq ▸ hzs))
        have hcont : ContinuousOn (fun ξ : ℂ ↦ ((ξ - (z.val : ℂ)) ^ (m + 1))⁻¹) Mcomp :=
          ((continuousOn_id.sub continuousOn_const).pow (m + 1)).inv₀ hne
        obtain ⟨C, hC⟩ := hM_comp.exists_bound_of_continuousOn hcont
        exact ⟨max C 1, by positivity, fun ξ hξ ↦ (hC ξ hξ).trans (le_max_left _ _)⟩
      choose C hC_pos hC_bd using hC_ex
      let T (u : VectorMeromorphicStage E hΩ δ') : ℝ :=
        ∑ z ∈ Fδ.attach, ∑ m ∈ Finset.range (δ' z.val.val),
          C z m * p.val (vectorMeromorphicCoeff (vectorMeromorphicStageIncl hΩ δ' u) z.val (-((m + 1 : ℕ) : ℤ)))
      have hsum_cont : ∀ {ι : Type} (s : Finset ι) (F : ι → VectorMeromorphicStage E hΩ δ' → ℝ),
          (∀ i ∈ s, Continuous (F i)) → Continuous (fun u ↦ ∑ i ∈ s, F i u) := by
        intro ι s F hF
        induction s using Finset.induction_on with
        | empty => simpa using continuous_const
        | @insert a s ha ih =>
          have heq : (fun u ↦ ∑ i ∈ insert a s, F i u) = fun u ↦ F a u + ∑ i ∈ s, F i u := by
            ext u; exact Finset.sum_insert ha
          rw [heq]
          exact (hF a (Finset.mem_insert_self a s)).add
            (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))
      have hT_cont : Continuous T := by
        change Continuous fun u ↦ ∑ z ∈ Fδ.attach, ∑ m ∈ Finset.range (δ' z.val.val),
          C z m * p.val (vectorMeromorphicCoeff (vectorMeromorphicStageIncl hΩ δ' u) z.val (-((m + 1 : ℕ) : ℤ)))
        refine hsum_cont Fδ.attach _ fun z _ ↦ ?_
        refine hsum_cont (Finset.range (δ' z.val.val)) _ fun m _ ↦ ?_
        exact continuous_const.mul (p.property.comp (vectorMeromorphicStage_continuous_coeff hΩ δ' z.val _))
      have hT_zero : T 0 = 0 := by
        simp only [T, map_zero]
        refine Finset.sum_eq_zero fun z _ ↦ Finset.sum_eq_zero fun m _ ↦ ?_
        have h0 : vectorMeromorphicCoeff (0 : vectorMeromorphicSpace E hΩ) z.val (-((m + 1 : ℕ) : ℤ)) = 0 :=
          (vectorMeromorphicCoeffLinearMap (E := E) hΩ z.val _).map_zero
        rw [h0, map_zero, mul_zero]
      have hT_nhds : {u : VectorMeromorphicStage E hΩ δ' | T u < η / 8} ∈ 𝓝 0 := by
        have h1 : IsOpen {u : VectorMeromorphicStage E hΩ δ' | T u < η / 8} :=
          isOpen_Iio.preimage hT_cont
        exact h1.mem_nhds (by change T 0 < η / 8; rw [hT_zero]; positivity)
      have hM_nhds : {u : VectorMeromorphicStage E hΩ δ' |
          ∀ ξ ∈ Mcomp, p.val (vectorMeromorphicValue (vectorMeromorphicStageIncl hΩ δ' u) ξ) < η / 8} ∈ 𝓝 0 :=
        (vectorMeromorphicStage_hasBasis_zero hΩ δ').mem_of_mem (i := (Mcomp, p, η / 8))
          ⟨⟨hM_comp, hM_sub⟩, by positivity⟩
      refine Filter.mem_of_superset (inter_mem hM_nhds hT_nhds) fun u ⟨huM, huT⟩ ↦ ?_
      -- Rewrite `PP (incl δ' u)` using `Fδ` and `δ'`.
      let v := vectorMeromorphicStageIncl hΩ δ' u
      have hPP_v : PP v = PPsum Fδ (fun z ↦ δ' z.val) v := by
        refine (hPPsum_eq v Fδ (fun z ↦ δ' z.val) ?_ ?_ ?_).symm
        · intro z hz
          have ⟨hzL, hzp⟩ := (hpoles_fin v).mem_toFinset.mp hz
          exact hFδ_fin.mem_toFinset.mpr ⟨hzL, vectorMeromorphicStage_poles_subset hΩ δ' u hzp⟩
        · intro z hz; exact (hFδ_fin.mem_toFinset.mp hz).1
        · intro z _
          have hge := (mem_vectorPoleBoundSubmodule_iff hΩ univ (fun z ↦ δ' z) v).mp u.property z (mem_univ _)
          cases hord : vectorMeromorphicOrder v z with
          | top => simp [ordBound, hord]
          | coe k =>
            rw [hord, WithTop.coe_le_coe] at hge
            simp only [ordBound, hord]
            omega
      have hR_val_bd (ξ : ℂ) (hξ : ξ ∈ Mcomp) :
          p.val (vectorMeromorphicValue (R v) ξ) < η / 4 := by
        have hval_eq : vectorMeromorphicValue (R v) ξ =
            vectorMeromorphicValue v ξ -
            ∑ z ∈ Fδ.attach, ∑ m ∈ Finset.range (δ' z.val.val),
              ((ξ - (z.val : ℂ)) ^ (m + 1))⁻¹ •
                vectorMeromorphicCoeff v z.val (-((m + 1 : ℕ) : ℤ)) := by
          change valLin ξ (v - PP v) = _
          rw [map_sub, hPP_v]
          simp only [PPsum, map_sum]
          congr 1
          rw [← Finset.sum_attach Fδ]
          refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
          have hzs : (z.val : ℂ) ∈ δ'.support := (hFδ_fin.mem_toFinset.mp z.property).2
          have hξne : ξ ≠ (z.val : ℂ) := fun heq ↦ (hM_sub hξ).2 (heq ▸ hzs)
          exact hS_val z.val m _ ξ ⟨(hM_sub hξ).1, hξne⟩
        rw [hval_eq, sub_eq_add_neg]
        have htri : p.val (vectorMeromorphicValue v ξ +
            -∑ z ∈ Fδ.attach, ∑ m ∈ Finset.range (δ' z.val.val),
              ((ξ - (z.val : ℂ)) ^ (m + 1))⁻¹ •
                vectorMeromorphicCoeff v z.val (-((m + 1 : ℕ) : ℤ))) ≤
            p.val (vectorMeromorphicValue v ξ) + T u := by
          refine (map_add_le_add p.val _ _).trans ?_
          rw [map_neg_eq_map]
          have hpsum : ∀ {ι : Type} (s : Finset ι) (F : ι → E),
              p.val (∑ i ∈ s, F i) ≤ ∑ i ∈ s, p.val (F i) := by
            intro ι s F
            induction s using Finset.induction_on with
            | empty => simp
            | @insert a s ha ih =>
              rw [Finset.sum_insert ha, Finset.sum_insert ha]
              exact (map_add_le_add p.val _ _).trans (add_le_add le_rfl ih)
          dsimp only [T]
          refine add_le_add le_rfl ((hpsum _ _).trans (Finset.sum_le_sum fun z _ ↦ ?_))
          refine (hpsum _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
          rw [map_smul_eq_mul]
          exact mul_le_mul_of_nonneg_right (hC_bd z m ξ hξ) (apply_nonneg p.val _)
        have h1 := huM ξ hξ
        have h2 : T u < η / 8 := huT
        linarith
      -- Deduce `q u = Q v ≤ η / 2 < η` via `vectorHolomorphicOn_seminorm_le_two_mul_sphere`.
      change Q v < η
      have hle : Q v ≤ η / 2 := ciSup_le fun w ↦ by
        by_cases hwU : w.val ∈ Uopen
        · obtain ⟨z, hwz⟩ := mem_iUnion.mp hwU
          have hbd := vectorHolomorphicOn_seminorm_le_two_mul_sphere (hrK_pos z) hU_open
            (hrK_sub z) (hR_hol v) p.val p.property (Metric.ball_subset_closedBall hwz)
          have hsup : (⨆ ξ : Metric.sphere (z.val : ℂ) (rK z),
              p.val (vectorMeromorphicValue (R v) ξ.val)) ≤ η / 4 :=
            Real.iSup_le (fun ξ ↦ (hR_val_bd ξ.val (Or.inr (mem_iUnion.mpr ⟨z, ξ.property⟩))).le) (by positivity)
          linarith
        · exact (hR_val_bd w.val (Or.inl ⟨w.property, hwU⟩)).le.trans (by linarith)
      linarith
    -- Deduce global continuity of the seminorm `q` from continuity at `0`.
    rw [continuous_iff_continuousAt]
    intro u₀
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro η hη
    have hmem : (fun u : VectorMeromorphicStage E hΩ δ' ↦ u - u₀) ⁻¹' {v | q v < η} ∈ 𝓝 u₀ := by
      have hcont : ContinuousAt (fun u : VectorMeromorphicStage E hΩ δ' ↦ u - u₀) u₀ :=
        (continuous_id.sub continuous_const).continuousAt
      rw [ContinuousAt, sub_self] at hcont
      exact hcont (hq_zero η hη)
    filter_upwards [hmem] with u hu
    rw [Real.dist_eq]
    have h1 : q u - q u₀ ≤ q (u - u₀) := by
      have := map_add_le_add q (u - u₀) u₀
      rw [sub_add_cancel] at this; linarith
    have h2 : q u₀ - q u ≤ q (u - u₀) := by
      have := map_add_le_add q (u₀ - u) u
      rw [sub_add_cancel, map_sub_rev] at this; linarith
    exact lt_of_le_of_lt (abs_sub_le_iff.mpr ⟨h1, h2⟩) hu
  -- `Q` is continuous in the Holdgrün topology, and its `ε`-ball pulls back into `s`.
  have hQ_cont : Continuous Q := hD.continuous_seminorm ⟨Q, hQ_stage⟩
  have hQ_nhds : Q.ball 0 ε ∈ 𝓝 (0 : vectorMeromorphicSpace E hΩ) :=
    Seminorm.ball_mem_nhds hQ_cont hε
  refine Filter.mem_comap.mpr ⟨Q.ball 0 ε, hQ_nhds, fun u hu ↦ hsub_s fun w hw ↦ ?_⟩
  rw [mem_preimage, Seminorm.mem_ball_zero] at hu
  have h1 : p.val (vectorMeromorphicValue (vectorMeromorphicStageIncl hΩ 0 u) w) =
      p.val (vectorMeromorphicValue (R (vectorMeromorphicStageIncl hΩ 0 u)) w) := by
    rw [hR_zero u]
  rw [h1]
  exact (le_ciSup (hbdd_K (vectorMeromorphicStageIncl hΩ 0 u)) ⟨w, hw⟩).trans_lt hu

/-- Paper: Discussion after Lemma C.5.4.3, p. 973. The Holdgrün topology induces
the compact convergence topology of each stage. -/
theorem vectorMeromorphicStage_isEmbedding (hconn : IsConnected Ω) :
    Topology.IsEmbedding (vectorMeromorphicStageIncl (E := E) hΩ δ) := by
  clear hconn
  obtain ⟨M, e, hM_cont, hcomm⟩ := exists_stage_equiv_holomorphic_via_mul (E := E) hΩ δ
  have h0_emb : Topology.IsEmbedding (vectorMeromorphicStageIncl (E := E) hΩ 0) :=
    vectorMeromorphicStage_isEmbedding_zero hΩ
  have hf_le : (inferInstance : TopologicalSpace (VectorMeromorphicStage E hΩ δ)) ≤
      TopologicalSpace.induced (vectorMeromorphicStageIncl (E := E) hΩ δ)
        (inferInstance : TopologicalSpace (vectorMeromorphicSpace E hΩ)) :=
    continuous_iff_le_induced.mp (continuous_vectorMeromorphicStageIncl hΩ δ)
  have hM_le : (inferInstance : TopologicalSpace (vectorMeromorphicSpace E hΩ)) ≤
      TopologicalSpace.induced M (inferInstance : TopologicalSpace (vectorMeromorphicSpace E hΩ)) :=
    continuous_iff_le_induced.mp hM_cont
  have hle2 : TopologicalSpace.induced (vectorMeromorphicStageIncl (E := E) hΩ δ)
        (inferInstance : TopologicalSpace (vectorMeromorphicSpace E hΩ)) ≤
      (inferInstance : TopologicalSpace (VectorMeromorphicStage E hΩ δ)) := by
    have h1 := induced_mono (g := vectorMeromorphicStageIncl (E := E) hΩ δ) hM_le
    rw [induced_compose] at h1
    have hcomp_eq : M ∘ vectorMeromorphicStageIncl (E := E) hΩ δ =
        vectorMeromorphicStageIncl (E := E) hΩ 0 ∘ e :=
      funext fun u ↦ (hcomm u).symm
    have hcomp_ind : Topology.IsInducing (vectorMeromorphicStageIncl (E := E) hΩ 0 ∘ e) :=
      h0_emb.isInducing.comp e.toHomeomorph.isInducing
    rw [hcomp_eq, ← hcomp_ind.eq_induced] at h1
    exact h1
  exact ⟨⟨le_antisymm hf_le hle2⟩, Subtype.val_injective⟩

omit δ in
/-- A series of Holdgrün-continuous seminorms that vanishes eventually on every fixed-divisor stage
sums to a Holdgrün-continuous seminorm dominating each term. -/
private theorem exists_tsum_seminorm_of_stage_eventually_zero
    (s : ℕ → Seminorm ℂ (vectorMeromorphicSpace E hΩ))
    (hzero : ∀ δ : locallyFinsuppWithin Ω ℕ, ∃ N : ℕ, ∀ n ≥ N,
      ∀ u : VectorMeromorphicStage E hΩ δ, s n (vectorMeromorphicStageIncl hΩ δ u) = 0)
    (hcont : ∀ (n : ℕ) (δ : locallyFinsuppWithin Ω ℕ),
      Continuous (s n ∘ vectorMeromorphicStageIncl hΩ δ)) :
    ∃ P : Seminorm ℂ (vectorMeromorphicSpace E hΩ),
      (∀ δ : locallyFinsuppWithin Ω ℕ, Continuous (P ∘ vectorMeromorphicStageIncl hΩ δ)) ∧
      (∀ n u, s n u ≤ P u) := by
  have hev (u : vectorMeromorphicSpace E hΩ) : ∃ N : ℕ, ∀ n ≥ N, s n u = 0 := by
    obtain ⟨δu, u', hu'⟩ := exists_stage_mem hΩ u
    obtain ⟨N, hN⟩ := hzero δu
    exact ⟨N, fun n hn ↦ hu' ▸ hN n hn u'⟩
  have htsum_eq (u : vectorMeromorphicSpace E hΩ) (N : ℕ) (hN : ∀ n ≥ N, s n u = 0) :
      (∑' n : ℕ, s n u) = ∑ n ∈ Finset.range N, s n u :=
    tsum_eq_sum fun n hn ↦ hN n (Nat.le_of_not_lt (Finset.mem_range.not.mp hn))
  let P : Seminorm ℂ (vectorMeromorphicSpace E hΩ) :=
    { toFun := fun u ↦ ∑' n : ℕ, s n u
      map_zero' := by simp [map_zero]
      add_le' := fun u v ↦ by
        obtain ⟨Nu, hNu⟩ := hev u
        obtain ⟨Nv, hNv⟩ := hev v
        obtain ⟨Nuv, hNuv⟩ := hev (u + v)
        let N := max (max Nu Nv) Nuv
        rw [htsum_eq (u + v) N (fun n hn ↦ hNuv n (le_trans (le_max_right _ _) hn)),
          htsum_eq u N (fun n hn ↦ hNu n (le_trans ((le_max_left _ _).trans (le_max_left _ _)) hn)),
          htsum_eq v N (fun n hn ↦ hNv n (le_trans ((le_max_right _ _).trans (le_max_left _ _)) hn)),
          ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun n _ ↦ map_add_le_add (s n) u v
      neg' := fun u ↦ by simp [map_neg_eq_map]
      smul' := fun c u ↦ by
        obtain ⟨Nu, hNu⟩ := hev u
        obtain ⟨Ncu, hNcu⟩ := hev (c • u)
        let N := max Nu Ncu
        rw [htsum_eq (c • u) N (fun n hn ↦ hNcu n (le_trans (le_max_right _ _) hn)),
          htsum_eq u N (fun n hn ↦ hNu n (le_trans (le_max_left _ _) hn)),
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun n _ ↦ map_smul_eq_mul (s n) c u }
  refine ⟨P, fun δ ↦ ?_, fun n u ↦ ?_⟩
  · obtain ⟨N, hN⟩ := hzero δ
    have heq : (P ∘ vectorMeromorphicStageIncl hΩ δ) =
        fun u ↦ ∑ n ∈ Finset.range N, s n (vectorMeromorphicStageIncl hΩ δ u) := by
      ext u
      exact htsum_eq (vectorMeromorphicStageIncl hΩ δ u) N (fun n hn ↦ hN n hn u)
    rw [heq]
    have hsum_cont : ∀ (t : Finset ℕ), Continuous (fun u ↦ ∑ n ∈ t, s n (vectorMeromorphicStageIncl hΩ δ u)) := by
      intro t
      induction t using Finset.induction_on with
      | empty => simpa using continuous_const
      | @insert a t ha ih =>
        have h1 : (fun u ↦ ∑ n ∈ insert a t, s n (vectorMeromorphicStageIncl hΩ δ u)) =
            fun u ↦ s a (vectorMeromorphicStageIncl hΩ δ u) + ∑ n ∈ t, s n (vectorMeromorphicStageIncl hΩ δ u) := by
          ext u; exact Finset.sum_insert ha
        rw [h1]
        exact (hcont a δ).add ih
    exact hsum_cont (Finset.range N)
  · obtain ⟨Nu, hNu⟩ := hev u
    let N := max Nu (n + 1)
    change s n u ≤ ∑' k : ℕ, s k u
    rw [htsum_eq u N (fun k hk ↦ hNu k (le_trans (le_max_left _ _) hk))]
    exact Finset.single_le_sum (fun k _ ↦ apply_nonneg (s k) u)
      (Finset.mem_range.mpr (lt_of_lt_of_le (Nat.lt_succ_self n) (le_max_right _ _)))

/-- Paper: Discussion after Lemma C.5.4.3, p. 973. A bounded set of meromorphic
functions is contained and bounded in a single fixed-divisor stage. -/
theorem vectorMeromorphic_bounded_in_stage (hconn : IsConnected Ω)
    (B : Set (vectorMeromorphicSpace E hΩ)) (hB : IsVonNBounded ℂ B) :
    ∃ (δ : locallyFinsuppWithin Ω ℕ) (S : Set (VectorMeromorphicStage E hΩ δ)),
      IsVonNBounded ℂ S ∧ vectorMeromorphicStageIncl hΩ δ '' S = B := by
  classical
  have hD : WithSeminorms (Subtype.val :
      {p : Seminorm ℂ (vectorMeromorphicSpace E hΩ) //
        ∀ δ' : locallyFinsuppWithin Ω ℕ, Continuous (p ∘ vectorMeromorphicStageIncl hΩ δ')} →
      Seminorm ℂ (vectorMeromorphicSpace E hΩ)) := ⟨rfl⟩
  have hB_semi : ∀ (P : Seminorm ℂ (vectorMeromorphicSpace E hΩ)),
      (∀ δ' : locallyFinsuppWithin Ω ℕ, Continuous (P ∘ vectorMeromorphicStageIncl hΩ δ')) →
      ∃ C > 0, ∀ u ∈ B, P u < C := fun P hP ↦
    (hD.isVonNBounded_iff_seminorm_bounded.mp hB) ⟨P, hP⟩
  have hlt_exists (u : vectorMeromorphicSpace E hΩ) (z : Ω) (N : ℕ)
      (h : vectorMeromorphicOrder u z < (-(N : ℤ) : WithTop ℤ)) :
      ∃ k : ℤ, k < -(N : ℤ) ∧ vectorMeromorphicCoeff u z k ≠ 0 := by
    by_contra hall
    push Not at hall
    have hmem : u ∈ vectorPoleBoundSubmodule (E := E) hΩ {z} (fun _ ↦ N) := by
      simp only [vectorPoleBoundSubmodule, Submodule.mem_iInf, LinearMap.mem_ker]
      rintro ⟨z', hz'⟩ ⟨k, hk⟩
      have hzz : z' = z := mem_singleton_iff.mp hz'
      subst hzz
      exact hall k hk
    exact h.not_ge ((mem_vectorPoleBoundSubmodule_iff hΩ {z} (fun _ ↦ N) u).mp hmem z (mem_singleton z))
  have hsep_semi (x : E) (hx : x ≠ 0) : ∃ p : Seminorm ℂ E, Continuous p ∧ 0 < p x := by
    have hmem : {y : E | y ≠ x} ∈ 𝓝 (0 : E) := isOpen_ne.mem_nhds hx.symm
    obtain ⟨p, hp, hsub⟩ := (PolynormableSpace.hasBasis_zero_ball ℂ E).mem_iff.mp hmem
    refine ⟨p, hp, ?_⟩
    by_contra hle
    exact hsub (by simpa [Seminorm.mem_ball_zero] using (not_lt.mp hle).trans_lt one_pos) rfl
  -- (A1) Pole orders of elements of `B` are uniformly bounded at every `z ∈ Ω`.
  have hA1 : ∀ z : Ω, ∃ N : ℕ, ∀ u ∈ B, (-(N : ℤ) : WithTop ℤ) ≤ vectorMeromorphicOrder u z := by
    intro z
    by_contra h
    push Not at h
    choose u huB huord using h
    choose k hklt hk_ne using fun n ↦ hlt_exists (u n) z n (huord n)
    choose p hp_cont hp_pos using fun n ↦ hsep_semi _ (hk_ne n)
    let c (n : ℕ) : NNReal := ⟨(n : ℝ) / p n (vectorMeromorphicCoeff (u n) z (k n)), by
      exact div_nonneg (Nat.cast_nonneg n) (hp_pos n).le⟩
    let s (n : ℕ) : Seminorm ℂ (vectorMeromorphicSpace E hΩ) :=
      c n • ((p n).comp (vectorMeromorphicCoeffLinearMap (E := E) hΩ z (k n)))
    have hs_zero : ∀ δ' : locallyFinsuppWithin Ω ℕ, ∃ N : ℕ, ∀ n ≥ N,
        ∀ v : VectorMeromorphicStage E hΩ δ', s n (vectorMeromorphicStageIncl hΩ δ' v) = 0 := by
      intro δ'
      refine ⟨δ' z.val, fun n hn v ↦ ?_⟩
      have hkn : k n < -(δ' z.val : ℤ) := lt_of_lt_of_le (hklt n) (by omega)
      have hv := v.property
      simp only [vectorPoleBoundSubmodule, Submodule.mem_iInf, LinearMap.mem_ker] at hv
      have h0 : vectorMeromorphicCoeff (vectorMeromorphicStageIncl hΩ δ' v) z (k n) = 0 :=
        hv ⟨z, mem_univ _⟩ ⟨k n, hkn⟩
      change (c n : ℝ) * p n (vectorMeromorphicCoeff (vectorMeromorphicStageIncl hΩ δ' v) z (k n)) = 0
      rw [h0, map_zero, mul_zero]
    have hs_cont (n : ℕ) (δ' : locallyFinsuppWithin Ω ℕ) :
        Continuous (s n ∘ vectorMeromorphicStageIncl hΩ δ') :=
      continuous_const.mul ((hp_cont n).comp (vectorMeromorphicStage_continuous_coeff hΩ δ' z (k n)))
    obtain ⟨P, hP_cont, hP_ge⟩ := exists_tsum_seminorm_of_stage_eventually_zero hΩ s hs_zero hs_cont
    obtain ⟨C, _, hC⟩ := hB_semi P hP_cont
    obtain ⟨n, hn⟩ := exists_nat_gt C
    have hsn : s n (u n) = (n : ℝ) := by
      change ((n : ℝ) / p n (vectorMeromorphicCoeff (u n) z (k n))) *
          p n (vectorMeromorphicCoeff (u n) z (k n)) = (n : ℝ)
      exact div_mul_cancel₀ _ (hp_pos n).ne'
    have hlt := hC (u n) (huB n)
    have hge := hP_ge n (u n)
    linarith
  -- (A2) The union of pole sets of elements of `B` meets every compact subset of `Ω` finitely.
  have hA2 : ∀ K : Set ℂ, IsCompact K → K ⊆ Ω →
      (K ∩ ⋃ u ∈ B, vectorMeromorphicPoles u).Finite := by
    intro K hK hKΩ
    by_contra hinf
    let S_poles : Set ℂ := K ∩ ⋃ u ∈ B, vectorMeromorphicPoles u
    have : Infinite S_poles := Set.infinite_coe_iff.mpr hinf
    let emb : ℕ ↪ S_poles := Infinite.natEmbedding S_poles
    let z (n : ℕ) : ℂ := (emb n).val
    have hz_inj : Function.Injective z := Subtype.val_injective.comp emb.injective
    have hzK (n : ℕ) : z n ∈ K := (emb n).property.1
    let zΩ (n : ℕ) : Ω := ⟨z n, hKΩ (hzK n)⟩
    have hz_ex (n : ℕ) : ∃ u ∈ B, vectorMeromorphicOrder u (zΩ n) < 0 := by
      obtain ⟨u, huB, hzp⟩ := mem_iUnion₂.mp (emb n).property.2
      exact ⟨u, huB, hzp.2⟩
    choose u huB huord using hz_ex
    choose k hklt hk_ne using fun n ↦ hlt_exists (u n) (zΩ n) 0 (by simpa using huord n)
    choose p hp_cont hp_pos using fun n ↦ hsep_semi _ (hk_ne n)
    let c (n : ℕ) : NNReal := ⟨(n : ℝ) / p n (vectorMeromorphicCoeff (u n) (zΩ n) (k n)), by
      exact div_nonneg (Nat.cast_nonneg n) (hp_pos n).le⟩
    let s (n : ℕ) : Seminorm ℂ (vectorMeromorphicSpace E hΩ) :=
      c n • ((p n).comp (vectorMeromorphicCoeffLinearMap (E := E) hΩ (zΩ n) (k n)))
    have hs_zero : ∀ δ' : locallyFinsuppWithin Ω ℕ, ∃ N : ℕ, ∀ n ≥ N,
        ∀ v : VectorMeromorphicStage E hΩ δ', s n (vectorMeromorphicStageIncl hΩ δ' v) = 0 := by
      intro δ'
      have hfin_K : (K ∩ δ'.support).Finite :=
        locallyFinsuppWithin_finite_inter_compact hΩ δ' hK hKΩ
      have hfin_n : ({n : ℕ | z n ∈ δ'.support}).Finite := by
        have hsub : {n : ℕ | z n ∈ δ'.support} ⊆ z ⁻¹' (K ∩ δ'.support) :=
          fun n hn ↦ ⟨hzK n, hn⟩
        exact (hfin_K.preimage hz_inj.injOn).subset hsub
      let N : ℕ := hfin_n.toFinset.sup id + 1
      refine ⟨N, fun n hn v ↦ ?_⟩
      have hnot : z n ∉ δ'.support := by
        intro hmem
        have hle : n ≤ hfin_n.toFinset.sup id :=
          Finset.le_sup (f := id) (hfin_n.mem_toFinset.mpr hmem)
        omega
      have hδ0 : δ' (z n) = 0 := notMem_support.mp hnot
      have hkn : k n < -(δ' (zΩ n).val : ℤ) := by simpa [zΩ, hδ0] using hklt n
      have hv := v.property
      simp only [vectorPoleBoundSubmodule, Submodule.mem_iInf, LinearMap.mem_ker] at hv
      have h0 : vectorMeromorphicCoeff (vectorMeromorphicStageIncl hΩ δ' v) (zΩ n) (k n) = 0 :=
        hv ⟨zΩ n, mem_univ _⟩ ⟨k n, hkn⟩
      change (c n : ℝ) * p n (vectorMeromorphicCoeff (vectorMeromorphicStageIncl hΩ δ' v) (zΩ n) (k n)) = 0
      rw [h0, map_zero, mul_zero]
    have hs_cont (n : ℕ) (δ' : locallyFinsuppWithin Ω ℕ) :
        Continuous (s n ∘ vectorMeromorphicStageIncl hΩ δ') :=
      continuous_const.mul ((hp_cont n).comp (vectorMeromorphicStage_continuous_coeff hΩ δ' (zΩ n) (k n)))
    obtain ⟨P, hP_cont, hP_ge⟩ := exists_tsum_seminorm_of_stage_eventually_zero hΩ s hs_zero hs_cont
    obtain ⟨C, _, hC⟩ := hB_semi P hP_cont
    obtain ⟨n, hn⟩ := exists_nat_gt C
    have hsn : s n (u n) = (n : ℝ) := by
      change ((n : ℝ) / p n (vectorMeromorphicCoeff (u n) (zΩ n) (k n))) *
          p n (vectorMeromorphicCoeff (u n) (zΩ n) (k n)) = (n : ℝ)
      exact div_mul_cancel₀ _ (hp_pos n).ne'
    have hlt := hC (u n) (huB n)
    have hge := hP_ge n (u n)
    linarith
  -- Assemble the bounding divisor `δ` and the preimage `S = incl δ ⁻¹' B`.
  choose N hN using hA1
  let f (w : ℂ) : ℕ :=
    if hw : w ∈ Ω then (if ∃ u ∈ B, w ∈ vectorMeromorphicPoles u then N ⟨w, hw⟩ else 0) else 0
  have hsupp_sub : Function.support f ⊆ Ω := fun w hw ↦ by
    by_contra hwΩ
    exact hw (by simp [f, hwΩ])
  have hsupp_poles : Function.support f ⊆ ⋃ u ∈ B, vectorMeromorphicPoles u := fun w hw ↦ by
    by_cases hwΩ : w ∈ Ω
    · simp only [Function.mem_support, f, dite_eq_left hwΩ] at hw
      split_ifs at hw with hex
      · obtain ⟨u, huB, hup⟩ := hex
        exact mem_biUnion huB hup
      · exact (hw rfl).elim
    · exact (hw (by simp [f, hwΩ])).elim
  have hsupp_loc : ∀ z ∈ Ω, ∃ t ∈ 𝓝 z, (t ∩ Function.support f).Finite := by
    intro z hz
    obtain ⟨r, hr, hcb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hΩ.mem_nhds hz)
    refine ⟨Metric.closedBall z r, Metric.closedBall_mem_nhds z hr,
      (hA2 _ (isCompact_closedBall z r) hcb).subset (inter_subset_inter_right _ hsupp_poles)⟩
  let δ : locallyFinsuppWithin Ω ℕ := ⟨f, hsupp_sub, hsupp_loc⟩
  have hB_mem : ∀ u ∈ B, u ∈ vectorPoleBoundSubmodule (E := E) hΩ univ (fun z ↦ δ z) := by
    intro u huB
    refine (mem_vectorPoleBoundSubmodule_iff hΩ univ (fun z ↦ δ z) u).mpr fun z _ ↦ ?_
    change (-(f z.val : ℤ) : WithTop ℤ) ≤ vectorMeromorphicOrder u z
    by_cases hzp : (z : ℂ) ∈ vectorMeromorphicPoles u
    · have hex : ∃ v ∈ B, (z : ℂ) ∈ vectorMeromorphicPoles v := ⟨u, huB, hzp⟩
      simp only [f, dite_eq_left z.property, ite_eq_left hex]
      exact hN z u huB
    · have hge0 : (0 : WithTop ℤ) ≤ vectorMeromorphicOrder u z :=
        le_of_not_gt fun hlt ↦ hzp ⟨z.property, hlt⟩
      have hneg_le0 : (-(f z.val : ℤ) : WithTop ℤ) ≤ (0 : WithTop ℤ) := by
        change ((-(f z.val : ℤ) : ℤ) : WithTop ℤ) ≤ ((0 : ℤ) : WithTop ℤ)
        rw [WithTop.coe_le_coe]
        omega
      exact hneg_le0.trans hge0
  let S : Set (VectorMeromorphicStage E hΩ δ) := vectorMeromorphicStageIncl hΩ δ ⁻¹' B
  have hS_img : vectorMeromorphicStageIncl hΩ δ '' S = B := by
    ext u
    simp only [S, mem_image, mem_preimage]
    exact ⟨fun ⟨v, hv, hvu⟩ ↦ hvu ▸ hv, fun huB ↦ ⟨⟨u, hB_mem u huB⟩, huB, rfl⟩⟩
  have hemb := vectorMeromorphicStage_isEmbedding (E := E) hΩ δ hconn
  have hS_bd : IsVonNBounded ℂ S := by
    intro V hV
    have hV_comap : V ∈ Filter.comap (vectorMeromorphicStageIncl hΩ δ) (𝓝 0) := by
      have h0 := hemb.isInducing.nhds_eq_comap (x := (0 : VectorMeromorphicStage E hΩ δ))
      rw [map_zero] at h0
      rwa [← h0]
    obtain ⟨W, hW, hWV⟩ := Filter.mem_comap.mp hV_comap
    have h0V : (0 : VectorMeromorphicStage E hΩ δ) ∈ V := mem_of_mem_nhds hV
    filter_upwards [hB hW] with c hc
    intro u hu
    obtain ⟨w, hwW, hcw⟩ := hc hu
    by_cases hc0 : c = 0
    · subst hc0
      dsimp only at hcw
      rw [zero_smul] at hcw
      have hu0 : u = 0 := hemb.injective (by rw [← hcw, map_zero])
      exact ⟨0, h0V, by dsimp only; rw [zero_smul, hu0]⟩
    · refine ⟨c⁻¹ • u, hWV ?_, smul_inv_smul₀ hc0 u⟩
      change vectorMeromorphicStageIncl hΩ δ (c⁻¹ • u) ∈ W
      rw [map_smul, ← hcw, inv_smul_smul₀ hc0]
      exact hwW
  exact ⟨δ, S, hS_bd, hS_img⟩

/-- Paper: Discussion after Lemma C.5.4.3, p. 973. The Holdgrün topology is Hausdorff. -/
theorem vectorMeromorphicSpace_t2Space (hconn : IsConnected Ω) :
    T2Space (vectorMeromorphicSpace E hΩ) := by
  obtain ⟨z₀, hz₀⟩ := hconn.nonempty
  let Φ : vectorMeromorphicSpace E hΩ → (ℤ → E) :=
    fun u k ↦ vectorMeromorphicCoeffLinearMap (E := E) hΩ ⟨z₀, hz₀⟩ k u
  have hΦ_cont : Continuous Φ :=
    continuous_pi fun k ↦ continuous_vectorMeromorphicCoeff hΩ ⟨z₀, hz₀⟩ k
  have hΦ_inj : Function.Injective Φ := by
    intro u v huv
    apply sub_eq_zero.mp
    have hzero (k : ℤ) : vectorMeromorphicCoeff (u - v) ⟨z₀, hz₀⟩ k = 0 := by
      have h1 := congrFun huv k
      change vectorMeromorphicCoeffLinearMap hΩ ⟨z₀, hz₀⟩ k u =
        vectorMeromorphicCoeffLinearMap hΩ ⟨z₀, hz₀⟩ k v at h1
      have h2 := (vectorMeromorphicCoeffLinearMap (E := E) hΩ ⟨z₀, hz₀⟩ k).map_sub u v
      rw [h1, sub_self] at h2
      exact h2
    obtain ⟨hmer, hclass⟩ := vectorMeromorphicValue_represents (u - v)
    have htop : vectorMeromorphicOrder (hmer.toClass hΩ) ⟨z₀, hz₀⟩ = ⊤ := by
      rw [hclass]
      classical
      simp only [vectorMeromorphicOrder, hzero, ne_eq, not_true_eq_false]
      split_ifs with h
      · exact (h.choose_spec.1).elim
      · rfl
    have hev : vectorMeromorphicValue (u - v) =ᶠ[𝓝[≠] z₀] 0 :=
      (hmer.order_toClass_eq_top hΩ ⟨z₀, hz₀⟩).mp htop
    obtain ⟨_, r₁, _, hr₁, hpunct, _, _⟩ := hmer.exists_cleared hz₀
    obtain ⟨s, hs, heqs⟩ := eventuallyEq_iff_exists_mem.mp hev
    obtain ⟨r₂, hr₂, hball⟩ := Metric.mem_nhdsWithin_iff.mp hs
    let r := min r₁ r₂
    have hr : 0 < r := lt_min hr₁ hr₂
    let c : ℂ := z₀ + (r / 2 : ℝ)
    have hball_sub : Metric.ball c (r / 4) ⊆ Metric.ball z₀ r \ {z₀} := by
      intro w hw
      have hwc : dist w c < r / 4 := Metric.mem_ball.mp hw
      have hcz : dist c z₀ = r / 2 := by
        simp [c, dist_eq_norm, abs_of_pos hr]
      refine ⟨Metric.mem_ball.mpr ?_, fun hwz ↦ ?_⟩
      · calc dist w z₀ ≤ dist w c + dist c z₀ := dist_triangle w c z₀
          _ < r / 4 + r / 2 := by linarith
          _ < r := by linarith
      · rw [hwz, dist_comm, hcz] at hwc
        linarith
    have hball_dom : Metric.ball c (r / 4) ⊆ Ω \ (vectorMeromorphicPoles (u - v) ∪ ∅) := by
      rw [union_empty]
      exact hball_sub.trans fun w hw ↦
        hpunct ⟨Metric.ball_subset_ball (min_le_left _ _) hw.1, hw.2⟩
    have heq_ball : EqOn (vectorMeromorphicValue (u - v)) (0 : ℂ → E) (Metric.ball c (r / 4)) :=
      fun w hw ↦ heqs (hball ⟨Metric.ball_subset_ball (min_le_right _ _) (hball_sub hw).1,
        (hball_sub hw).2⟩)
    have h0eq := hmer.eqOn_of_eqOn_ball hΩ hconn (isVectorMeromorphicOn_zero hΩ)
      (by positivity : (0 : ℝ) < r / 4) hball_dom heq_ball
    rw [hclass] at h0eq
    exact h0eq
  exact T2Space.of_injective_continuous hΦ_inj hΦ_cont

/-- Paper: Discussion after Lemma C.5.4.3, p. 973. The Holdgrün topology is locally convex. -/
theorem vectorMeromorphicSpace_polynormable :
    PolynormableSpace ℂ (vectorMeromorphicSpace E hΩ) := by
  have hW : WithSeminorms (Subtype.val :
      {p : Seminorm ℂ (vectorMeromorphicSpace E hΩ) //
        ∀ δ : locallyFinsuppWithin Ω ℕ, Continuous (p ∘ vectorMeromorphicStageIncl hΩ δ)} →
      Seminorm ℂ (vectorMeromorphicSpace E hΩ)) := ⟨rfl⟩
  exact hW.toPolynormableSpace

/-- Paper: Discussion after Lemma C.5.4.3, p. 973. Each fixed-divisor stage is
quasi-complete, including the space of holomorphic functions with locally uniform convergence. -/
theorem vectorMeromorphicStage_quasiComplete (hconn : IsConnected Ω) :
    QuasiCompleteSpace ℂ (VectorMeromorphicStage E hΩ δ) := by
  classical
  clear hconn
  let U : Set ℂ := Ω \ δ.support
  have hU : IsOpen U := vectorMeromorphicStage_isOpen_sdiff_support hΩ δ
  have : LocallyCompactSpace ↥U := hU.locallyCompactSpace
  have : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
  have : IsUniformAddGroup C(↥U, E) := isUniformAddGroup_continuousMap ↥U E
  have : IsUniformAddGroup (VectorMeromorphicStage E hΩ δ) :=
    vectorMeromorphicStage_isUniformAddGroup_aux hΩ δ
  let Φ : VectorMeromorphicStage E hΩ δ →ₗ[ℂ] C(↥U, E) :=
    { toFun := fun u ↦
        ⟨fun w : ↥U ↦ vectorMeromorphicValue (vectorMeromorphicStageIncl hΩ δ u) w.val,
          (WeaklyHolomorphicOn.continuousOn_of_open hU _
            (vectorHolomorphicOn_weaklyHolomorphic hU
              (vectorMeromorphicStage_value_holomorphic hΩ δ u))).comp_continuous
            continuous_subtype_val (fun w ↦ w.property)⟩
      map_add' := fun u v ↦ ContinuousMap.ext fun w ↦ by
        change vectorMeromorphicValue (vectorMeromorphicStageIncl hΩ δ (u + v)) w.val = _
        rw [map_add, vectorMeromorphicValue_add]; rfl
      map_smul' := fun c u ↦ ContinuousMap.ext fun w ↦ by
        change vectorMeromorphicValue (vectorMeromorphicStageIncl hΩ δ (c • u)) w.val = _
        rw [map_smul, vectorMeromorphicValue_smul]; rfl }
  have hΦ_unif : IsUniformInducing Φ := by
    let 𝔖₁ : Set (Set ℂ) := {K : Set ℂ | IsCompact K ∧ K ⊆ U}
    let 𝔖₂ : Set (Set ↥U) := {K : Set ↥U | IsCompact K}
    have h1_ne : 𝔖₁.Nonempty := ⟨∅, isCompact_empty, empty_subset _⟩
    have h1_dir : DirectedOn (· ⊆ ·) 𝔖₁ := fun K₁ hK₁ K₂ hK₂ ↦
      ⟨K₁ ∪ K₂, ⟨hK₁.1.union hK₂.1, union_subset hK₁.2 hK₂.2⟩, subset_union_left, subset_union_right⟩
    have h2_ne : 𝔖₂.Nonempty := ⟨∅, isCompact_empty⟩
    have h2_dir : DirectedOn (· ⊆ ·) 𝔖₂ := fun K₁ hK₁ K₂ hK₂ ↦
      ⟨K₁ ∪ K₂, hK₁.union hK₂, subset_union_left, subset_union_right⟩
    have hb1 : (Filter.comap (Prod.map Φ Φ) (uniformity C(↥U, E))).HasBasis
        (fun SV : Set ↥U × Set (E × E) ↦ SV.1 ∈ 𝔖₂ ∧ SV.2 ∈ uniformity E)
        (fun SV ↦ (Prod.map (ContinuousMap.toUniformOnFunIsCompact ∘ Φ)
          (ContinuousMap.toUniformOnFunIsCompact ∘ Φ)) ⁻¹' UniformOnFun.gen 𝔖₂ SV.1 SV.2) := by
      have hC : uniformity C(↥U, E) = Filter.comap
          (Prod.map ContinuousMap.toUniformOnFunIsCompact ContinuousMap.toUniformOnFunIsCompact)
          (uniformity (UniformOnFun ↥U E 𝔖₂)) :=
        ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isUniformInducing.comap_uniformity.symm
      rw [hC, Filter.comap_comap]
      exact (UniformOnFun.hasBasis_uniformity ↥U E 𝔖₂ h2_ne h2_dir).comap _
    have hb2 : (uniformity (VectorMeromorphicStage E hΩ δ)).HasBasis
        (fun SV : Set ↥U × Set (E × E) ↦ SV.1 ∈ 𝔖₂ ∧ SV.2 ∈ uniformity E)
        (fun SV ↦ (Prod.map (ContinuousMap.toUniformOnFunIsCompact ∘ Φ)
          (ContinuousMap.toUniformOnFunIsCompact ∘ Φ)) ⁻¹' UniformOnFun.gen 𝔖₂ SV.1 SV.2) := by
      have hS : uniformity (VectorMeromorphicStage E hΩ δ) = Filter.comap
          (Prod.map (fun u ↦ UniformOnFun.ofFun 𝔖₁ (vectorMeromorphicValue (vectorMeromorphicStageIncl hΩ δ u)))
            (fun u ↦ UniformOnFun.ofFun 𝔖₁ (vectorMeromorphicValue (vectorMeromorphicStageIncl hΩ δ u))))
          (uniformity (UniformOnFun ℂ E 𝔖₁)) := rfl
      rw [hS]
      refine ((UniformOnFun.hasBasis_uniformity ℂ E 𝔖₁ h1_ne h1_dir).comap _).to_hasBasis ?_ ?_
      · rintro ⟨K, V⟩ ⟨⟨hK, hKU⟩, hV⟩
        let K' : Set ↥U := Subtype.val ⁻¹' K
        have hK' : IsCompact K' := Topology.IsInducing.subtypeVal.isCompact_preimage'
          hK (by simpa [Subtype.range_coe] using hKU)
        refine ⟨(K', V), ⟨hK', hV⟩, fun ⟨u, v⟩ h x hx ↦ ?_⟩
        exact h ⟨x, hKU hx⟩ hx
      · rintro ⟨K', V⟩ ⟨hK', hV⟩
        refine ⟨(Subtype.val '' K', V), ⟨⟨hK'.image continuous_subtype_val,
          Subtype.coe_image_subset U K'⟩, hV⟩, fun ⟨u, v⟩ h x hx ↦ ?_⟩
        exact h x.val ⟨x, hx, rfl⟩
    exact ⟨hb1.eq_of_same_basis hb2⟩
  have hΦ_inj : Function.Injective Φ := by
    intro u v huv
    apply Subtype.ext
    change vectorMeromorphicStageIncl hΩ δ u = vectorMeromorphicStageIncl hΩ δ v
    obtain ⟨hmer_u, hcl_u⟩ := vectorMeromorphicValue_represents (vectorMeromorphicStageIncl hΩ δ u)
    obtain ⟨hmer_v, hcl_v⟩ := vectorMeromorphicValue_represents (vectorMeromorphicStageIncl hΩ δ v)
    rw [← hcl_u, ← hcl_v, hmer_u.toClass_eq_iff hΩ hmer_v]
    intro w hw
    have hu_cont : ContinuousAt (vectorMeromorphicValue (vectorMeromorphicStageIncl hΩ δ u)) w :=
      hmer_u.2.2.2.1.continuousOn.continuousAt
        (hmer_u.2.2.1.mem_nhds ⟨hw.1, fun hp ↦ hw.2 (Or.inl hp)⟩)
    have hv_cont : ContinuousAt (vectorMeromorphicValue (vectorMeromorphicStageIncl hΩ δ v)) w :=
      hmer_v.2.2.2.1.continuousOn.continuousAt
        (hmer_v.2.2.1.mem_nhds ⟨hw.1, fun hp ↦ hw.2 (Or.inr hp)⟩)
    obtain ⟨r, hr, hcb, hisol⟩ := exists_isolating_closedBall hΩ δ hw.1
    have hev : vectorMeromorphicValue (vectorMeromorphicStageIncl hΩ δ u) =ᶠ[𝓝[≠] w]
        vectorMeromorphicValue (vectorMeromorphicStageIncl hΩ δ v) := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds w hr),
        self_mem_nhdsWithin] with x hx hxw
      have hxU : x ∈ U := ⟨hcb hx, fun hxs ↦ hxw (mem_singleton_iff.mp (hisol ⟨hx, hxs⟩))⟩
      exact congrFun (congrArg DFunLike.coe huv) ⟨x, hxU⟩
    exact tendsto_nhds_unique (hu_cont.tendsto.mono_left nhdsWithin_le_nhds)
      ((hv_cont.tendsto.mono_left nhdsWithin_le_nhds).congr' hev.symm)
  have hΦ_closed : IsClosed (range Φ) := by
    rw [← closure_subset_iff_isClosed]
    intro f hf
    let l : Filter (VectorMeromorphicStage E hΩ δ) := Filter.comap Φ (𝓝 f)
    have : l.NeBot := Filter.comap_neBot fun t ht ↦ by
      obtain ⟨y, hy, ⟨u, rfl⟩⟩ := mem_closure_iff_nhds.mp hf t ht
      exact ⟨u, hy⟩
    have hl : Tendsto Φ l (𝓝 f) := tendsto_comap
    let F : ℂ → E := fun w ↦ if hw : w ∈ U then f ⟨w, hw⟩ else 0
    have hF_unif (K : Set ℂ) (hK : IsCompact K) (hKU : K ⊆ U) :
        TendstoUniformlyOn (fun u : VectorMeromorphicStage E hΩ δ ↦
          vectorMeromorphicValue (vectorMeromorphicStageIncl hΩ δ u)) F l K := by
      let K' : Set ↥U := Subtype.val ⁻¹' K
      have hK' : IsCompact K' := Topology.IsInducing.subtypeVal.isCompact_preimage'
        hK (by simpa [Subtype.range_coe] using hKU)
      have h1 : Tendsto (ContinuousMap.toUniformOnFunIsCompact ∘ Φ) l
          (𝓝 (ContinuousMap.toUniformOnFunIsCompact f)) :=
        ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isUniformInducing.isInducing.continuous.continuousAt.tendsto.comp hl
      have h2 := (UniformOnFun.tendsto_iff_tendstoUniformlyOn.mp h1) K' hK'
      intro V hV
      filter_upwards [h2 V hV] with u hu x hx
      simpa [F, hKU hx, Φ] using hu ⟨x, hKU hx⟩ hx
    have hF_hol : VectorHolomorphicOn F U := by
      refine differentiableOn_of_weaklyHolomorphicOn hU F fun φ ↦ ?_
      have hloc : TendstoLocallyUniformlyOn
          (fun u : VectorMeromorphicStage E hΩ δ ↦ φ ∘ vectorMeromorphicValue (vectorMeromorphicStageIncl hΩ δ u))
          (φ ∘ F) l U := by
        rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hU]
        intro K hKU hK
        exact φ.uniformContinuous.comp_tendstoUniformlyOn (hF_unif K hK hKU)
      exact hloc.differentiableOn (Eventually.of_forall fun u ↦
        vectorHolomorphicOn_weaklyHolomorphic hU (vectorMeromorphicStage_value_holomorphic hΩ δ u) φ) hU
    have hF_clear : ∀ z ∈ δ.support, ∃ (r : ℝ) (G : ℂ → E),
        0 < r ∧ Metric.ball z r \ {z} ⊆ U ∧ VectorHolomorphicOn G (Metric.ball z r) ∧
        EqOn G (fun w ↦ (w - z) ^ (δ z) • F w) (Metric.ball z r \ {z}) := by
      intro z hz
      have hzΩ : z ∈ Ω := δ.supportWithinDomain hz
      obtain ⟨r₀, hr₀, hcb₀, hisol₀⟩ := exists_isolating_closedBall hΩ δ hzΩ
      let r : ℝ := r₀ / 2
      have hr : 0 < r := half_pos hr₀
      have hrr₀ : r < r₀ := half_lt_self hr₀
      have hcb_ball : Metric.closedBall z r ⊆ Metric.ball z r₀ := Metric.closedBall_subset_ball hrr₀
      have hball_sub : Metric.ball z r₀ \ {z} ⊆ U := fun w hw ↦
        ⟨hcb₀ (Metric.ball_subset_closedBall hw.1), fun hws ↦
          hw.2 (mem_singleton_iff.mp (hisol₀ ⟨Metric.ball_subset_closedBall hw.1, hws⟩))⟩
      have hsp_sub : Metric.sphere z r ⊆ U := fun w hw ↦
        hball_sub ⟨hcb_ball (Metric.sphere_subset_closedBall hw), Metric.ne_of_mem_sphere hw hr.ne'⟩
      have hbd : IsVonNBounded ℂ ((fun w ↦ (w - z) ^ (δ z) • F w) '' (Metric.ball z (r / 2) \ {z})) := by
        refine (PolynormableSpace.withSeminorms ℂ E).isVonNBounded_iff_seminorm_bounded.mpr fun p ↦ ?_
        have hp : Continuous p.val := p.property
        have hF_cont : ContinuousOn F U :=
          WeaklyHolomorphicOn.continuousOn_of_open hU F (vectorHolomorphicOn_weaklyHolomorphic hU hF_hol)
        have hsp_cont : Continuous (fun ξ : Metric.sphere z r ↦ p.val ((ξ.val - z) ^ (δ z) • F ξ.val)) :=
          (hp.comp_continuousOn (((continuousOn_id.sub continuousOn_const).pow (δ z)).smul hF_cont)).comp_continuous
            continuous_subtype_val (fun ξ ↦ hsp_sub ξ.property)
        have : CompactSpace (Metric.sphere z r) := isCompact_iff_compactSpace.mp (isCompact_sphere z r)
        have hsp_bdd : BddAbove (range fun ξ : Metric.sphere z r ↦ p.val ((ξ.val - z) ^ (δ z) • F ξ.val)) :=
          (isCompact_range hsp_cont).bddAbove
        let M : ℝ := ⨆ ξ : Metric.sphere z r, p.val ((ξ.val - z) ^ (δ z) • F ξ.val)
        refine ⟨2 * max M 0 + 1, by positivity, fun y hy ↦ ?_⟩
        obtain ⟨w, hw, rfl⟩ := hy
        have hwU : w ∈ U := hball_sub ⟨Metric.ball_subset_ball (by linarith) hw.1, hw.2⟩
        have hw_cb : w ∈ Metric.closedBall z (r / 2) := Metric.ball_subset_closedBall hw.1
        have hK_comp : IsCompact (insert w (Metric.sphere z r)) := (isCompact_sphere z r).insert w
        have hK_sub : insert w (Metric.sphere z r) ⊆ U := insert_subset hwU hsp_sub
        let Rpow : ℝ := max (r ^ (δ z)) 1
        have hRpow : 0 < Rpow := by positivity
        have hε_pos : (0 : ℝ) < 1 / (4 * Rpow) := by positivity
        have hV : {x : E × E | p.val (x.2 - x.1) < 1 / (4 * Rpow)} ∈ uniformity E := by
          rw [uniformity_eq_comap_nhds_zero' E]
          have hpre : (fun x : E × E ↦ x.2 + -x.1) ⁻¹' p.val.ball 0 (1 / (4 * Rpow)) =
              {x : E × E | p.val (x.2 - x.1) < 1 / (4 * Rpow)} := by
            ext x; simp [sub_eq_add_neg]
          rw [← hpre]
          exact Filter.preimage_mem_comap (Seminorm.ball_mem_nhds hp hε_pos)
        obtain ⟨u, hu⟩ := (hF_unif (insert w (Metric.sphere z r)) hK_comp hK_sub _ hV).exists
        let v := vectorMeromorphicStageIncl hΩ δ u
        obtain ⟨hmer_v, hcl_v⟩ := vectorMeromorphicValue_represents v
        obtain ⟨a, ha⟩ := (hmer_v.existsUnique_laurentSeries hΩ hzΩ).exists
        have hbelow : ∀ j < -(δ z : ℤ), a j = 0 := by
          intro j hj
          have h1 : vectorMeromorphicCoeff v ⟨z, hzΩ⟩ j = a j := by
            have := (hmer_v.coeff_toClass hΩ ⟨z, hzΩ⟩ j).symm.trans
              (congrArg (fun x ↦ vectorMeromorphicCoeff x ⟨z, hzΩ⟩ j) hcl_v)
            exact this.symm.trans (vectorLaurentCoeff_eq ha _ j)
          rw [← h1]
          have hmem := u.property
          simp only [vectorPoleBoundSubmodule, Submodule.mem_iInf, LinearMap.mem_ker] at hmem
          exact hmem ⟨⟨z, hzΩ⟩, mem_univ _⟩ ⟨j, hj⟩
        obtain ⟨r_u, hr_u, hGu⟩ := ha.exists_holomorphic_mul_zpow hbelow
        let Gu (ξ : ℂ) : E := if ξ = z then a (-(δ z : ℤ)) else
          (ξ - z) ^ (δ z) • vectorMeromorphicValue v ξ
        have hGu_hol : VectorHolomorphicOn Gu (Metric.ball z r₀) := by
          refine differentiableOn_of_weaklyHolomorphicOn Metric.isOpen_ball Gu fun φ ↦ ?_
          intro ξ hξ
          by_cases hξz : ξ = z
          · subst hξz
            have h1 := (vectorHolomorphicOn_weaklyHolomorphic Metric.isOpen_ball hGu φ).differentiableAt
              (Metric.ball_mem_nhds ξ hr_u)
            refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)).differentiableWithinAt
            by_cases hy : y = ξ <;> simp [Gu, hy, zpow_natCast]
          · have hξU : ξ ∈ U := hball_sub ⟨hξ, hξz⟩
            have h1 := (((differentiableOn_id.sub_const z).pow (δ z)).fun_mul
              (vectorHolomorphicOn_weaklyHolomorphic hU (vectorMeromorphicStage_value_holomorphic hΩ δ u) φ)).differentiableAt
              (hU.mem_nhds hξU)
            refine (h1.congr_of_eventuallyEq ?_).differentiableWithinAt
            filter_upwards [isOpen_ne.mem_nhds hξz] with y hy
            simp [Gu, v, hy, map_smul, smul_eq_mul]
        have hGu_bd := vectorHolomorphicOn_seminorm_le_two_mul_sphere hr Metric.isOpen_ball
          hcb_ball hGu_hol p.val hp hw_cb
        have hsp_le : (⨆ ξ : Metric.sphere z r, p.val (Gu ξ.val)) ≤ max M 0 + 1 / 4 := by
          refine Real.iSup_le (fun ξ ↦ ?_) (by positivity)
          have hξne : ξ.val ≠ z := Metric.ne_of_mem_sphere ξ.property hr.ne'
          have hξ_norm : ‖ξ.val - z‖ = r := by
            simpa only [dist_eq_norm] using Metric.mem_sphere.mp ξ.property
          have hdiff : p.val (vectorMeromorphicValue v ξ.val - F ξ.val) < 1 / (4 * Rpow) :=
            hu ξ.val (mem_insert_of_mem w ξ.property)
          have htri : p.val (Gu ξ.val) ≤ p.val ((ξ.val - z) ^ (δ z) • F ξ.val) +
              p.val ((ξ.val - z) ^ (δ z) • (vectorMeromorphicValue v ξ.val - F ξ.val)) := by
            have heq : Gu ξ.val = (ξ.val - z) ^ (δ z) • F ξ.val +
                (ξ.val - z) ^ (δ z) • (vectorMeromorphicValue v ξ.val - F ξ.val) := by
              simp [Gu, hξne, ← smul_add]
            rw [heq]
            exact map_add_le_add p.val _ _
          have hterm1 : p.val ((ξ.val - z) ^ (δ z) • F ξ.val) ≤ max M 0 :=
            (le_ciSup hsp_bdd ξ).trans (le_max_left _ _)
          have hterm2 : p.val ((ξ.val - z) ^ (δ z) • (vectorMeromorphicValue v ξ.val - F ξ.val)) ≤ 1 / 4 := by
            rw [map_smul_eq_mul, norm_pow, hξ_norm]
            calc r ^ (δ z) * p.val (vectorMeromorphicValue v ξ.val - F ξ.val)
                ≤ Rpow * (1 / (4 * Rpow)) :=
                  mul_le_mul (le_max_left _ _) hdiff.le (apply_nonneg p.val _) hRpow.le
              _ = 1 / 4 := by field_simp [hRpow.ne']
          linarith
        have hw_diff : p.val (vectorMeromorphicValue v w - F w) < 1 / (4 * Rpow) :=
          hu w (mem_insert w _)
        have hw_norm : ‖w - z‖ ≤ r := by
          have := Metric.mem_closedBall.mp hw_cb
          rw [dist_eq_norm] at this; linarith
        have hw_tri : p.val ((w - z) ^ (δ z) • F w) ≤
            p.val (Gu w) + p.val ((w - z) ^ (δ z) • (F w - vectorMeromorphicValue v w)) := by
          have heq : (w - z) ^ (δ z) • F w = Gu w +
              (w - z) ^ (δ z) • (F w - vectorMeromorphicValue v w) := by
            simp [Gu, show w ≠ z from hw.2, ← smul_add]
          rw [heq]
          exact map_add_le_add p.val _ _
        have hw_err : p.val ((w - z) ^ (δ z) • (F w - vectorMeromorphicValue v w)) ≤ 1 / 4 := by
          rw [map_smul_eq_mul, norm_pow, map_sub_rev p.val]
          have hpow : ‖w - z‖ ^ (δ z) ≤ Rpow :=
            (pow_le_pow_left₀ (norm_nonneg _) hw_norm _).trans (le_max_left _ _)
          calc ‖w - z‖ ^ (δ z) * p.val (vectorMeromorphicValue v w - F w)
              ≤ Rpow * (1 / (4 * Rpow)) :=
                mul_le_mul hpow hw_diff.le (apply_nonneg p.val _) hRpow.le
            _ = 1 / 4 := by field_simp [hRpow.ne']
        linarith
      have hF_punct_hol : VectorHolomorphicOn (fun w ↦ (w - z) ^ (δ z) • F w)
          (Metric.ball z (r / 2) \ {z}) := by
        refine differentiableOn_of_weaklyHolomorphicOn (Metric.isOpen_ball.sdiff isClosed_singleton) _ fun φ ↦ ?_
        have hsub : Metric.ball z (r / 2) \ {z} ⊆ U := fun w hw ↦
          hball_sub ⟨Metric.ball_subset_ball (by linarith) hw.1, hw.2⟩
        have h1 := ((differentiableOn_id.sub_const z).pow (δ z)).fun_mul
          ((vectorHolomorphicOn_weaklyHolomorphic hU hF_hol φ).mono hsub)
        simpa [Function.comp_def, map_smul, smul_eq_mul] using h1
      obtain ⟨G, hG_hol, hG_eq⟩ := exists_holomorphic_on_puncture_ball (half_pos hr) hF_punct_hol hbd
      exact ⟨r / 2, G, half_pos hr, fun w hw ↦
        hball_sub ⟨Metric.ball_subset_ball (by linarith) hw.1, hw.2⟩, hG_hol, hG_eq⟩
    have hF_mer : IsVectorMeromorphicOn F Ω δ.support := by
      refine ⟨δ.supportWithinDomain, δ.discreteSupport, hU, hF_hol, fun z hz ↦ ?_⟩
      obtain ⟨r, G, hr, hsub, hG, hEq⟩ := hF_clear z hz
      exact ⟨δ z, r, G, hr, hsub, hG, hEq⟩
    let v : vectorMeromorphicSpace E hΩ := hF_mer.toClass hΩ
    have hv_mem : v ∈ vectorPoleBoundSubmodule (E := E) hΩ univ (fun z ↦ δ z) := by
      simp only [vectorPoleBoundSubmodule, Submodule.mem_iInf, LinearMap.mem_ker]
      rintro ⟨z, _⟩ ⟨j, hj⟩
      change vectorMeromorphicCoeff v z j = 0
      by_cases hzs : (z : ℂ) ∈ δ.support
      · obtain ⟨r, G, hr, _, hG, hEq⟩ := hF_clear z.val hzs
        have hGw : WeaklyHolomorphicOn G (Metric.ball (z : ℂ) r) :=
          vectorHolomorphicOn_weaklyHolomorphic Metric.isOpen_ball hG
        obtain ⟨b, hb⟩ := (weaklyHolomorphicOn_iff_taylor Metric.isOpen_ball
          (Metric.isConnected_ball hr) G).mp hGw z.val (Metric.mem_ball_self hr)
        have ha := hasVectorLaurentSeriesAt_of_taylor hr hb hEq
        rw [hF_mer.coeff_toClass hΩ z j, vectorLaurentCoeff_eq ha]
        simp [show j < -(δ z.val : ℤ) from hj]
      · rw [hF_mer.coeff_of_regular hΩ z hzs j]
        have hδ0 : δ z.val = 0 := notMem_support.mp hzs
        have hjlt : j < 0 := by omega
        simp [hjlt]
    refine ⟨⟨v, hv_mem⟩, ContinuousMap.ext fun w ↦ ?_⟩
    change vectorMeromorphicValue v w.val = f w
    have hwΩ : w.val ∈ Ω := w.property.1
    have hws : w.val ∉ δ.support := w.property.2
    simp only [vectorMeromorphicValue, dite_eq_left hwΩ]
    rw [hF_mer.coeff_of_regular hΩ ⟨w.val, hwΩ⟩ hws 0]
    simp [F, w.property]
  refine ⟨fun {s} hs_bd hs_cl ↦ ?_⟩
  have hΦ_cont : Continuous Φ := hΦ_unif.isInducing.continuous
  let ΦL : VectorMeromorphicStage E hΩ δ →L[ℂ] C(↥U, E) := ⟨Φ, hΦ_cont⟩
  have hΦ_emb : Topology.IsClosedEmbedding Φ :=
    ⟨⟨hΦ_unif.isInducing, hΦ_inj⟩, hΦ_closed⟩
  have hcomplete : IsComplete (Φ '' s) :=
    (continuousMap_quasiComplete (X := ↥U) (E := E) inferInstance).quasiComplete
      (hs_bd.image ΦL) (hΦ_emb.isClosedMap s hs_cl)
  exact hΦ_unif.isComplete_iff.mp hcomplete

/-- Paper: Discussion after Lemma C.5.4.3, p. 973. The meromorphic function space
with the Holdgrün topology is quasi-complete. -/
theorem vectorMeromorphicSpace_quasiComplete (hconn : IsConnected Ω) :
    letI := vectorMeromorphicSpace_polynormable (E := E) hΩ
    letI := PolynormableSpace.isTopologicalAddGroup ℂ (vectorMeromorphicSpace E hΩ)
    QuasiCompleteSpace ℂ (vectorMeromorphicSpace E hΩ) := by
  let := vectorMeromorphicSpace_polynormable (E := E) hΩ
  let := PolynormableSpace.isTopologicalAddGroup ℂ (vectorMeromorphicSpace E hΩ)
  have : IsUniformAddGroup (vectorMeromorphicSpace E hΩ) := isUniformAddGroup_of_addCommGroup
  refine ⟨fun {B} hB hB_cl ↦ ?_⟩
  obtain ⟨δ, S, hS_bd, hS_img⟩ := vectorMeromorphic_bounded_in_stage hΩ hconn B hB
  have : IsUniformAddGroup (VectorMeromorphicStage E hΩ δ) :=
    vectorMeromorphicStage_isUniformAddGroup_aux hΩ δ
  have hemb := vectorMeromorphicStage_isEmbedding (E := E) hΩ δ hconn
  have hS_eq : S = vectorMeromorphicStageIncl hΩ δ ⁻¹' B := by
    rw [← hS_img, Set.preimage_image_eq S hemb.injective]
  have hS_cl : IsClosed S := hS_eq ▸ hB_cl.preimage hemb.continuous
  have hS_comp : IsComplete S :=
    (vectorMeromorphicStage_quasiComplete hΩ δ hconn).quasiComplete hS_bd hS_cl
  have hunif : IsUniformInducing (vectorMeromorphicStageIncl (E := E) hΩ δ) :=
    AddMonoidHom.isUniformInducing_of_isInducing
      (f := (vectorMeromorphicStageIncl (E := E) hΩ δ).toAddMonoidHom) hemb.isInducing
  rw [← hS_img]
  exact hunif.isComplete_iff.mpr hS_comp

attribute [instance] vectorMeromorphicSpace_polynormable

instance : IsTopologicalAddGroup (vectorMeromorphicSpace E hΩ) :=
  PolynormableSpace.isTopologicalAddGroup ℂ _

/-- The additive uniformity of the Holdgrün topology. -/
instance vectorMeromorphicSpaceUniformSpace : UniformSpace (vectorMeromorphicSpace E hΩ) :=
  IsTopologicalAddGroup.rightUniformSpace _

instance : IsUniformAddGroup (vectorMeromorphicSpace E hΩ) :=
  isUniformAddGroup_of_addCommGroup

/-- The compact-convergence uniformity on a stage respects its additive group. -/
instance vectorMeromorphicStageIsUniformAddGroup : IsUniformAddGroup (VectorMeromorphicStage E hΩ δ) := by
  classical
  let : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
  let K := {s : Set ℂ | IsCompact s ∧ s ⊆ Ω \ δ.support}
  let ev : VectorMeromorphicStage E hΩ δ →+ UniformOnFun ℂ E K :=
    { toFun := fun u ↦ UniformOnFun.ofFun K
        (vectorMeromorphicValue (vectorMeromorphicStageIncl hΩ δ u))
      map_zero' := by
        apply (UniformOnFun.toFun K).injective
        funext w
        change vectorMeromorphicValue (vectorMeromorphicStageIncl hΩ δ 0) w = 0
        rw [map_zero]
        by_cases hw : w ∈ Ω
        · simp only [vectorMeromorphicValue, dite_eq_left hw]
          exact
            (vectorMeromorphicCoeffLinearMap (E := E) hΩ ⟨w, hw⟩ 0).map_zero
        · simp [vectorMeromorphicValue, hw]
      map_add' := by
        intro u v
        apply (UniformOnFun.toFun K).injective
        funext w
        change vectorMeromorphicValue (vectorMeromorphicStageIncl hΩ δ (u + v)) w =
          vectorMeromorphicValue (vectorMeromorphicStageIncl hΩ δ u) w +
          vectorMeromorphicValue (vectorMeromorphicStageIncl hΩ δ v) w
        rw [map_add]
        by_cases hw : w ∈ Ω
        · simp only [vectorMeromorphicValue, dite_eq_left hw]
          exact
            (vectorMeromorphicCoeffLinearMap (E := E) hΩ ⟨w, hw⟩ 0).map_add
              (vectorMeromorphicStageIncl hΩ δ u) (vectorMeromorphicStageIncl hΩ δ v)
        · simp [vectorMeromorphicValue, hw] }
  exact IsUniformAddGroup.comap ev

variable [hc : Fact (IsConnected Ω)]

instance : T2Space (vectorMeromorphicSpace E hΩ) :=
  vectorMeromorphicSpace_t2Space hΩ hc.out

instance : T2Space (VectorMeromorphicStage E hΩ δ) :=
  (vectorMeromorphicStage_isEmbedding hΩ δ hc.out).t2Space

instance : PolynormableSpace ℂ (VectorMeromorphicStage E hΩ δ) :=
  (vectorMeromorphicStage_isEmbedding hΩ δ hc.out).isInducing.polynormableSpace

instance : QuasiCompleteSpace ℂ (vectorMeromorphicSpace E hΩ) :=
  vectorMeromorphicSpace_quasiComplete hΩ hc.out

instance : QuasiCompleteSpace ℂ (VectorMeromorphicStage E hΩ δ) :=
  vectorMeromorphicStage_quasiComplete hΩ δ hc.out

/-- Paper: Discussion after Lemma C.5.4.3, p. 973. Each continuous seminorm of a
residue is bounded by the radius times the supremum of the seminorm on an isolating circle. -/
theorem vectorMeromorphicStage_residue_bound (z : Ω) {r : ℝ} (hr : 0 < r)
    (hdisc : Metric.closedBall (z : ℂ) r ⊆ Ω)
    (hisol : Metric.closedBall (z : ℂ) r ∩ δ.support ⊆ {(z : ℂ)})
    (p : Seminorm ℂ E) (hp : Continuous p) (u : VectorMeromorphicStage E hΩ δ) :
    let v := vectorMeromorphicStageIncl hΩ δ u
    p (vectorMeromorphicCoeff v z (-1)) ≤ r *
      ⨆ w : Metric.sphere (z : ℂ) r, p (vectorMeromorphicValue v w) := by
  simpa using vectorMeromorphicStage_coeff_bound hΩ δ z hr hdisc hisol p hp u (-1)

/-- Paper: Discussion after Lemma C.5.4.3, p. 975. Taking the residue at a fixed
point is continuous in the Holdgrün topology. -/
theorem continuous_vectorMeromorphicResidue (hconn : IsConnected Ω) (z : Ω) :
    Continuous (vectorMeromorphicCoeffLinearMap (E := E) hΩ z (-1)) := by
  clear hconn
  exact continuous_vectorMeromorphicCoeff hΩ z (-1)

end MeromorphicTopology

end ResidueTheorem


namespace VectorMeromorphy

/-- A compatible additive uniformity gives the same quasi-completeness used by
the vector-valued meromorphy declarations. Enable it with
`open scoped RiemannMasullo.VectorMeromorphy`. -/
scoped instance (priority := low) quasiCompleteSpace_rightUniformity
    {F : Type*} [u : UniformSpace F] [AddCommGroup F] [i : IsUniformAddGroup F] [Module ℂ F]
    [h : QuasiCompleteSpace ℂ F] :
    @QuasiCompleteSpace ℂ F _ (IsTopologicalAddGroup.rightUniformSpace F) _ _ := by
  rwa [@IsUniformAddGroup.rightUniformSpace_eq F u _ i]

end VectorMeromorphy

end RiemannMasullo
