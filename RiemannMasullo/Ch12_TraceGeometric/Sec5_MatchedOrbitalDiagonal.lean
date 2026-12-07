module

public import RiemannMasullo.AppC_LCTVS.Sec3b_HilbertSchmidtProduct

/-! # Matched coordinates for the orbital diagonal

The retained orbital term in the p. 520 comparison integrates a smoothed kernel at
`(x, x)). Two coordinate traversals can use different parameters for the same orbital
point. The measure on pairs of parameters must match their *images* and carry the
orbital measure. This gives an exact change of coordinates for the integrable
diagonal supplied by the existing comparison.

The lemma below is a measure identity. It applies to an already chosen representative
of the smoothed kernel; it does not construct the coordinate measure or compute the
annular trace.
-/

public section

open MeasureTheory

namespace RiemannMasullo.Chapter12

/-- A joint parameter measure supported on pairs with the same orbital image
preserves the integral of an integrable orbital diagonal if its first image
has the orbital measure. The two parameter types may differ. -/
theorem matchedOrbitalDiagonal_integrable_integral
    {X A B : Type*} [MeasurableSpace X] [MeasurableSpace A] [MeasurableSpace B]
    {mu : Measure X} {eta : Measure (A × B)} {left : A → X} {right : B → X}
    (hleft : MeasurePreserving (fun z : A × B ↦ left z.1) eta mu)
    (hmatch : ∀ᵐ z ∂eta, left z.1 = right z.2)
    (K : X → X → ℂ) (hK : Integrable (fun x ↦ K x x) mu) :
    Integrable (fun z : A × B ↦ K (left z.1) (right z.2)) eta ∧
      (∫ z : A × B, K (left z.1) (right z.2) ∂eta) = ∫ x, K x x ∂mu := by
  have heq : (fun z : A × B ↦ K (left z.1) (left z.1)) =ᵐ[eta]
      (fun z : A × B ↦ K (left z.1) (right z.2)) :=
    hmatch.mono fun z hz ↦ congrArg (K (left z.1)) hz
  have hKmap : Integrable (fun x ↦ K x x)
      (Measure.map (fun z : A × B ↦ left z.1) eta) := by
    rw [hleft.map_eq]
    exact hK
  refine ⟨(hKmap.comp_measurable hleft.measurable).congr heq, ?_⟩
  rw [← integral_congr_ae heq, ← hleft.map_eq]
  exact (integral_map hleft.measurable.aemeasurable hKmap.aestronglyMeasurable).symm

/-- The trace of a product of two Hilbert-Schmidt kernels can be computed with
independent measure-preserving parameters for its two integration variables.
The second factor uses the same two orbital points in reverse order. This form
uses the product of the parameter measures and only integrates an integrable
kernel product. -/
theorem hilbertTrace_kernelProduct_in_orbitalCoordinates
    {X A B : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure X) [IsFiniteMeasureOnCompacts μ] [Measure.InnerRegular μ]
    (ν : Measure A) (ω : Measure B) [SFinite ν] [SFinite ω]
    {left : A → X} {right : B → X}
    (hleft : MeasurePreserving left ν μ) (hright : MeasurePreserving right ω μ)
    (a b : Lp ℂ 2 (μ.prod μ)) :
    Integrable (fun z : A × B ↦ a (left z.1, right z.2) * b (right z.2, left z.1))
      (ν.prod ω) ∧
    hilbertTrace ⟨(integralKernelOperator μ a).val.comp (integralKernelOperator μ b).val,
      nuclear_hilbertSchmidt_comp _ _⟩ =
      ∫ z : A × B, a (left z.1, right z.2) * b (right z.2, left z.1) ∂(ν.prod ω) := by
  have hab : Integrable (fun z : X × X ↦ a z * b z.swap) (μ.prod μ) :=
    (Lp.memLp a).integrable_mul ((Lp.memLp b).comp_measurePreserving
      (Measure.measurePreserving_swap (μ := μ) (ν := μ)))
  have hp := hleft.prod hright
  have hmap : Integrable (fun z : X × X ↦ a z * b z.swap)
      (Measure.map (Prod.map left right) (ν.prod ω)) := by
    rw [hp.map_eq]
    exact hab
  refine ⟨hmap.comp_measurable hp.measurable, ?_⟩
  rw [hilbertTrace_integralKernelOperator_comp_of_hilbertSchmidt]
  have htransport := integral_map hp.measurable.aemeasurable hmap.aestronglyMeasurable
  rw [hp.map_eq] at htransport
  exact htransport


/-- A measure-preserving curve through the two orbital parameter spaces
carries the trace pairing of the two Hilbert-Schmidt factors. -/
theorem hilbertTrace_kernelProduct_along_orbitalCurve
    {X A B C : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    (μ : Measure X) [IsFiniteMeasureOnCompacts μ] [Measure.InnerRegular μ]
    {ν : Measure A} {ω : Measure B} [SFinite ν] [SFinite ω] {τ : Measure C}
    {left : A → X} {right : B → X} {curve : C → A × B}
    (hleft : MeasurePreserving left ν μ) (hright : MeasurePreserving right ω μ)
    (hcurve : MeasurePreserving curve τ (ν.prod ω))
    (a b : Lp ℂ 2 (μ.prod μ)) :
    let pair (z : A × B) := a (left z.1, right z.2) * b (right z.2, left z.1)
    Integrable (pair ∘ curve) τ ∧
      hilbertTrace ⟨(integralKernelOperator μ a).val.comp (integralKernelOperator μ b).val,
        nuclear_hilbertSchmidt_comp _ _⟩ = ∫ t, pair (curve t) ∂τ := by
  intro pair
  obtain ⟨hInt, hTrace⟩ :=
    hilbertTrace_kernelProduct_in_orbitalCoordinates μ ν ω hleft hright a b
  have hmapped : Integrable pair (Measure.map curve τ) := by
    rw [hcurve.map_eq]
    exact hInt
  refine ⟨hmapped.comp_measurable hcurve.measurable, hTrace.trans ?_⟩
  have h := integral_map hcurve.measurable.aemeasurable hmapped.aestronglyMeasurable
  simpa only [hcurve.map_eq] using h

end RiemannMasullo.Chapter12
