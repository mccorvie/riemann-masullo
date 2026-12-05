module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Complex.Basic

/-!
# Measure-preserving entrance: the properties a Hilbert curve could supply

These results use an explicit measure-preserving map, not the assertion that a map is
space-filling. No injectivity or measurable inverse is assumed. Mathlib supplies the L²
linear isometry, so no new decorator class or auxiliary channel is needed for this entrance.
Densities pull back exactly. The adjoint of the entrance recovers source L² classes.

This file does not construct a Hilbert curve or prove its measure-preserving property.
It does not identify the source's full space with a rectangle or the represented range
with the divisor-coordinate model. A map witnessing those identifications is still needed.
The lifted operator is zero on the orthogonal complement of the entrance range, not a
unitary extension to the whole parameter space, and no trace or limiting claim is made.
-/

open MeasureTheory

public noncomputable section
namespace RiemannMasullo.Chapter12

/-- A finite-measure curve entrance can be certified by its preimage masses on a generating
π-system of cells. Nested geometric cells are a candidate, but their generation and mass
identities must actually be supplied. Equal mass of individual sample points is not enough. -/
theorem curveEntrance_measurePreserving_of_cells {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] {ν : Measure X} {μ : Measure Y}
    [IsFiniteMeasure ν] (H : X → Y) (hH : Measurable H) (C : Set (Set Y))
    (hgen : ‹MeasurableSpace Y› = MeasurableSpace.generateFrom C) (hC : IsPiSystem C)
    (hcells : ∀ s ∈ C, ν (H ⁻¹' s) = μ s) (hmass : ν Set.univ = μ Set.univ) :
    MeasurePreserving H ν μ := by
  haveI : IsFiniteMeasure (ν.map H) := by
    constructor
    rw [Measure.map_apply hH MeasurableSet.univ, Set.preimage_univ]
    exact measure_lt_top _ _
  refine ⟨hH, MeasureTheory.ext_of_generate_finite C hgen hC ?_ ?_⟩
  · intro s hs
    have hms : MeasurableSet s := by
      rw [hgen]
      exact MeasurableSpace.measurableSet_generateFrom hs
    rw [Measure.map_apply hH hms]
    exact hcells s hs
  · rw [Measure.map_apply hH MeasurableSet.univ, Set.preimage_univ]
    exact hmass

/-- A measure-preserving map pulls densities back exactly. This needs no injectivity,
strictly positive density, or finite total mass. Rectangle scaling belongs in the measures. -/
theorem curveEntrance_withDensity {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {ν : Measure X} {μ : Measure Y} {H : X → Y} (hH : MeasurePreserving H ν μ)
    (w : Y → ENNReal) (hw : Measurable w) :
    MeasurePreserving H (ν.withDensity (w ∘ H)) (μ.withDensity w) := by
  refine ⟨hH.measurable, ?_⟩
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply hH.measurable hs, withDensity_apply _ (hH.measurable hs),
    withDensity_apply _ hs]
  exact (hH.restrict_preimage hs).lintegral_comp hw

/-- The actual L² pullback is norm-preserving without an inverse map of points. -/
theorem curveEntrance_norm {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {ν : Measure X} {μ : Measure Y} {H : X → Y} (hH : MeasurePreserving H ν μ)
    (u : Lp ℂ 2 μ) :
    ‖Lp.compMeasurePreservingₗᵢ ℂ H hH u‖ = ‖u‖ :=
  (Lp.compMeasurePreservingₗᵢ ℂ H hH).norm_map u

/-- Preservation of the Hilbert pairing on actual L² classes. -/
theorem curveEntrance_inner {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {ν : Measure X} {μ : Measure Y} {H : X → Y} (hH : MeasurePreserving H ν μ)
    (u v : Lp ℂ 2 μ) :
    inner ℂ (Lp.compMeasurePreservingₗᵢ ℂ H hH u)
      (Lp.compMeasurePreservingₗᵢ ℂ H hH v) = inner ℂ u v :=
  (Lp.compMeasurePreservingₗᵢ ℂ H hH).inner_map_map u v

/-- Pairing preservation for representatives, including integrability on both sides.
Unlike an integral change-of-variables lemma requiring a measurable embedding, this
uses the measurability supplied by the L² hypotheses and works for noninjective maps. -/
theorem curveEntrance_integral_pairing {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {ν : Measure X} {μ : Measure Y} {H : X → Y} (hH : MeasurePreserving H ν μ)
    (f g : Y → ℂ) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun y => star (f y) * g y) μ ∧
      Integrable (fun x => star (f (H x)) * g (H x)) ν ∧
      (∫ x, star (f (H x)) * g (H x) ∂ν) = ∫ y, star (f y) * g y ∂μ := by
  have hi := hf.star.integrable_mul hg
  change Integrable (fun y => star (f y) * g y) μ at hi
  have hm : AEStronglyMeasurable (fun y => star (f y) * g y) (ν.map H) := by
    rw [hH.map_eq]
    exact hi.aestronglyMeasurable
  have he := integral_map hH.measurable.aemeasurable hm
  rw [hH.map_eq] at he
  exact ⟨hi, hH.integrable_comp_of_integrable hi, he.symm⟩

/-- Recover the original L² class by the bounded adjoint, with no inverse of curve points.
The recovery is only a left inverse; no surjectivity onto parameter-space L² is claimed. -/
theorem curveEntrance_adjoint_recover {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {ν : Measure X} {μ : Measure Y} {H : X → Y} (hH : MeasurePreserving H ν μ) :
    (Lp.compMeasurePreservingₗᵢ ℂ H hH).toContinuousLinearMap.adjoint.comp
      (Lp.compMeasurePreservingₗᵢ ℂ H hH).toContinuousLinearMap =
        ContinuousLinearMap.id ℂ (Lp ℂ 2 μ) := by
  let E : Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 ν := Lp.compMeasurePreservingₗᵢ ℂ H hH
  change E.toContinuousLinearMap.adjoint.comp E.toContinuousLinearMap = _
  simpa only [ContinuousLinearMap.one_def] using E.adjoint_comp_self

/-- Projecting curve parameters to any closed cell space splits the original
pairing into the retained pairing and the pairing of the two detail terms. -/
theorem curveEntrance_pairing_coarse_detail {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] {ν : Measure X} {μ : Measure Y}
    {H : X → Y} (hH : MeasurePreserving H ν μ)
    (K : Submodule ℂ (Lp ℂ 2 ν)) [K.HasOrthogonalProjection] (u v : Lp ℂ 2 μ) :
    let x := Lp.compMeasurePreservingₗᵢ ℂ H hH u
    let y := Lp.compMeasurePreservingₗᵢ ℂ H hH v
    inner ℂ u v = inner ℂ (K.starProjection x) (K.starProjection y) +
      inner ℂ (x - K.starProjection x) (y - K.starProjection y) := by
  intro x y
  have hx : K.starProjection x + (x - K.starProjection x) = x := by abel
  have hy : K.starProjection y + (y - K.starProjection y) = y := by abel
  have hxDetail : inner ℂ (x - K.starProjection x) (K.starProjection y) = 0 :=
    K.starProjection_inner_eq_zero x _ (K.starProjection_apply_mem y)
  have hyDetail : inner ℂ (K.starProjection x) (y - K.starProjection y) = 0 := by
    rw [← inner_conj_symm, K.starProjection_inner_eq_zero y _ (K.starProjection_apply_mem x),
      map_zero]
  calc
    inner ℂ u v = inner ℂ x y := (curveEntrance_inner hH u v).symm
    _ = inner ℂ (K.starProjection x + (x - K.starProjection x))
          (K.starProjection y + (y - K.starProjection y)) := by rw [hx, hy]
    _ = _ := by simp only [inner_add_left, inner_add_right, hxDetail, hyDetail, add_zero, zero_add]

/-- An oblique decoration keeps the unresolved component as a vector.
After an intertwining operation the retained data update by the visible action.
The unresolved vector receives the propagated remainder and the lift defect. -/
theorem decoration_pass_forward
    {V U : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
    (observe : V →ₗ[ℂ] U) (lift : U →ₗ[ℂ] V)
    (act : V →ₗ[ℂ] V) (visible : U →ₗ[ℂ] U)
    (hlift : observe.comp lift = LinearMap.id)
    (hact : observe.comp act = visible.comp observe)
    (v : V) :
    let a := observe v
    let r := v - lift a
    let a' := visible a
    let r' := act r + (act (lift a) - lift a')
    observe r = 0 ∧ observe (act v) = a' ∧ observe r' = 0 ∧
      act v = lift a' + r' := by
  intro a r a' r'
  have hl (u : U) : observe (lift u) = u := LinearMap.congr_fun hlift u
  have ha (w : V) : observe (act w) = visible (observe w) := LinearMap.congr_fun hact w
  have hr : observe r = 0 := by simp [r, a, hl]
  refine ⟨hr, ha v, ?_, ?_⟩
  · simp [r', a', ha, hl, hr]
  · dsimp only [r', r]
    rw [map_sub]
    abel

section OperatorLift

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

/-- Once a source-compatible isometric entrance is known, bounded source operators lift
exactly on its range by `E A E*`. This does not identify that lift with a preselected shift. -/
theorem isometricEntrance_lift_intertwines (E : V →ₗᵢ[ℂ] W) (A : V →L[ℂ] V) :
    ((E.toContinuousLinearMap.comp A).comp E.toContinuousLinearMap.adjoint).comp
        E.toContinuousLinearMap = E.toContinuousLinearMap.comp A := by
  have hrec (u : V) : E.toContinuousLinearMap.adjoint (E u) = u := by
    have h := congrArg (fun T : V →L[ℂ] V => T u) E.adjoint_comp_self
    change E.toContinuousLinearMap.adjoint (E u) = u at h
    exact h
  ext u
  simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap, hrec]

/-- The lifted action preserves the source's observable pairings on represented inputs. -/
theorem isometricEntrance_lift_pairing (E : V →ₗᵢ[ℂ] W) (A : V →L[ℂ] V) (u v : V) :
    inner ℂ (E u) (((E.toContinuousLinearMap.comp A).comp E.toContinuousLinearMap.adjoint) (E v)) =
      inner ℂ u (A v) := by
  have h := congrArg (fun T : V →L[ℂ] W => T v) (isometricEntrance_lift_intertwines E A)
  change inner ℂ (E u) _ = _
  rw [show ((E.toContinuousLinearMap.comp A).comp E.toContinuousLinearMap.adjoint) (E v) =
    E (A v) from h]
  exact E.inner_map_map u (A v)

end OperatorLift
end RiemannMasullo.Chapter12
