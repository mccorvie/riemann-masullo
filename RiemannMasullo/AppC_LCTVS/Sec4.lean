module

public import RiemannMasullo.AppC_LCTVS.Sec3a_part2
public import RiemannMasullo.AppD_SchwartzBruhat.Sec1a
public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Complex
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Lebesgue
public import Mathlib.MeasureTheory.VectorMeasure.Integral
public import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.PSeries
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.Module.Star
import RiemannMasullo.ForMathlib.Analysis.LocallyConvex.HahnBanach
import RiemannMasullo.ForMathlib.Analysis.LocallyConvex.SeparatingDual
import RiemannMasullo.ForMathlib.MeasureTheory.Measure.RegularDomination
import RiemannMasullo.ForMathlib.MeasureTheory.VectorMeasure.Integral
import RiemannMasullo.ForMathlib.MeasureTheory.VectorMeasure.WithDensityVec

/-!
# Integration in the sense of Pettis

Masullo, Appendix C, §C.4. We use the continuous-seminorm formulation of local convexity
from §C.1. The complex absolutely convex hull is the real convex hull of the complex balanced hull.
-/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set Topology UniformSpace
open scoped Pointwise ENNReal

namespace RiemannMasullo

attribute [local instance] uniformContinuousConstSMul_of_continuousConstSMul

section WeakCompletion

variable (E : Type*) [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
variable {F : Type*} [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]

section

local notation "evalPairing" =>
  (LinearMap.id : Module.Dual ℂ (StrongDual ℂ E) →ₗ[ℂ] Module.Dual ℂ (StrongDual ℂ E))

/-- Paper: Remark C.4.1.3, p. 925. The algebraic dual of the continuous dual
carries the topology of pointwise convergence on the continuous dual. -/
def PettisWeakCompletion := WeakBilin evalPairing

instance : AddCommGroup (PettisWeakCompletion E) :=
  inferInstanceAs (AddCommGroup (WeakBilin evalPairing))

instance : Module ℂ (PettisWeakCompletion E) :=
  inferInstanceAs (Module ℂ (WeakBilin evalPairing))

instance : Module ℝ (PettisWeakCompletion E) :=
  inferInstanceAs (Module ℝ (WeakBilin evalPairing))

instance : IsScalarTower ℝ ℂ (PettisWeakCompletion E) :=
  inferInstanceAs (IsScalarTower ℝ ℂ (WeakBilin evalPairing))

instance : TopologicalSpace (PettisWeakCompletion E) :=
  inferInstanceAs (TopologicalSpace (WeakBilin evalPairing))

instance : IsTopologicalAddGroup (PettisWeakCompletion E) :=
  inferInstanceAs (IsTopologicalAddGroup (WeakBilin evalPairing))

instance : ContinuousSMul ℂ (PettisWeakCompletion E) :=
  inferInstanceAs (ContinuousSMul ℂ (WeakBilin evalPairing))

instance : LocallyConvexSpace ℝ (PettisWeakCompletion E) :=
  inferInstanceAs (LocallyConvexSpace ℝ (WeakBilin evalPairing))

instance : T2Space (PettisWeakCompletion E) :=
  (WeakBilin.isEmbedding (B := evalPairing) Function.injective_id).t2Space

instance : PolynormableSpace ℂ (PettisWeakCompletion E) :=
  (LinearMap.weakBilin_withSeminorms evalPairing).toPolynormableSpace

end

/-- Paper: Remark C.4.1.3, p. 925. Evaluation at a continuous functional is a
continuous linear coordinate on the weak completion. -/
def PettisWeakCompletion.eval (φ : StrongDual ℂ E) : PettisWeakCompletion E →L[ℂ] ℂ :=
  WeakBilin.eval LinearMap.id φ

/-- Paper: Remark C.4.1.3, p. 925. A net converges in the weak completion
if and only if each coordinate converges. -/
theorem PettisWeakCompletion.tendsto_iff {ι : Type*} {l : Filter ι}
    {a : ι → PettisWeakCompletion E} {z : PettisWeakCompletion E} :
    Tendsto a l (𝓝 z) ↔ ∀ φ, Tendsto (fun i ↦ PettisWeakCompletion.eval E φ (a i)) l
      (𝓝 (PettisWeakCompletion.eval E φ z)) :=
  WeakBilin.tendsto_iff_forall_eval_tendsto _ Function.injective_id

/-- Paper: Remark C.4.1.3, p. 925. Two elements of the weak completion are equal
if their coordinates agree. -/
@[ext] theorem PettisWeakCompletion.ext {a b : PettisWeakCompletion E}
    (h : ∀ φ, PettisWeakCompletion.eval E φ a = PettisWeakCompletion.eval E φ b) : a = b :=
  LinearMap.ext h

/-- Paper: (C.4.1.1), p. 924. The canonical map into the weak completion
takes each vector to evaluation at that vector. -/
def toPettisWeakCompletion : E →ₗ[ℂ] PettisWeakCompletion E :=
  (topDualPairing ℂ E).flip

/-- Paper: (C.4.1.1), p. 924. Evaluating the image of a vector at a
continuous functional returns that functional's value on the vector. -/
theorem toPettisWeakCompletion_apply (x : E) (φ : StrongDual ℂ E) :
    (show Module.Dual ℂ (StrongDual ℂ E) from toPettisWeakCompletion E x) φ = φ x := by
  rfl

variable {E}
variable [IsTopologicalAddGroup E] [ContinuousSMul ℂ E] [PolynormableSpace ℂ E] [T2Space E]

/-- Paper: Lemma C.4.1.1, p. 924. The canonical weak-completion map embeds
the weak topology on the source into the topology of pointwise convergence. -/
theorem isEmbedding_toPettisWeakCompletion :
    IsEmbedding (fun x : WeakSpace ℂ E ↦ toPettisWeakCompletion E ((toWeakSpace ℂ E).symm x)) := by
  letI := polynormableSpace_separatingDual ℂ E
  exact IsInducing.isEmbedding ⟨induced_compose.symm⟩

/-- Paper: Lemma C.4.1.1(1), p. 924. The canonical map into the weak
completion is also continuous for the given topology on the source. -/
theorem continuous_toPettisWeakCompletion :
    Continuous (toPettisWeakCompletion E) := by
  exact WeakBilin.continuous_of_continuous_eval _ fun φ ↦ φ.continuous

variable [IsTopologicalAddGroup F] [ContinuousSMul ℂ F] [PolynormableSpace ℂ F] [T2Space F]

/-- Paper: Lemma C.4.1.1(2), p. 924. Precomposition by a continuous linear map
is continuous between the continuous duals with their weak-star topologies. -/
theorem continuous_weakDual_precomp (T : E →L[ℂ] F) :
    Continuous (fun φ : WeakDual ℂ F ↦
      StrongDual.toWeakDual ((WeakDual.toStrongDual φ).comp T)) := by
  apply WeakDual.continuous_of_continuous_eval
  intro x
  exact WeakDual.eval_continuous (T x)

/-- Paper: Lemma C.4.1.1(2), p. 924. The algebraic transpose of precomposition
by a continuous linear map is continuous between the weak completions. -/
theorem continuous_weakCompletion_transpose (T : E →L[ℂ] F) :
    Continuous (fun a : PettisWeakCompletion E ↦
      (show PettisWeakCompletion F from
        a.comp (ContinuousLinearMap.precomp ℂ T : StrongDual ℂ F →L[ℂ] StrongDual ℂ E).toLinearMap)) := by
  apply WeakBilin.continuous_of_continuous_eval
  intro φ
  exact WeakBilin.eval_continuous (B := LinearMap.id) ((ContinuousLinearMap.precomp ℂ T :
    StrongDual ℂ F →L[ℂ] StrongDual ℂ E) φ)

/-- Paper: Lemma C.4.1.1(2), p. 924. Evaluation intertwines a continuous
linear map with the algebraic transpose of its continuous dual map. -/
theorem toPettisWeakCompletion_natural (T : E →L[ℂ] F) (x : E) :
    toPettisWeakCompletion F (T x) =
      (show PettisWeakCompletion F from
        (toPettisWeakCompletion E x).comp
          (ContinuousLinearMap.precomp ℂ T : StrongDual ℂ F →L[ℂ] StrongDual ℂ E).toLinearMap) := by
  rfl

omit [IsTopologicalAddGroup E] [ContinuousSMul ℂ E] [PolynormableSpace ℂ E] [T2Space E] in
/-- Paper: Lemma C.4.1.2, p. 924. Evaluations at vectors are dense in the pointwise topology
on the algebraic dual of the continuous dual. -/
private theorem denseRange_toPettisWeakCompletion : DenseRange (toPettisWeakCompletion E) := by
  classical
  intro a
  -- Evaluation realizes the prescribed values on each finite span of functionals.
  have matchFinite (s : Finset (StrongDual ℂ E)) :
      ∃ x : E, ∀ φ ∈ s, φ x = (show Module.Dual ℂ (StrongDual ℂ E) from a) φ := by
    let W := Submodule.span ℂ (s : Set (StrongDual ℂ E))
    let : AddCommGroup W := inferInstance
    let F : E →ₗ[ℂ] Module.Dual ℂ W := W.subtype.dualMap.comp (toPettisWeakCompletion E)
    have hF : Injective F.flip := by
      intro φ ψ h
      apply Subtype.ext
      exact ContinuousLinearMap.ext fun x ↦ LinearMap.congr_fun h x
    have hsurj : Surjective F := (LinearMap.flip_injective_iff₂ (B := F)).mp hF
    obtain ⟨x, hx⟩ := hsurj (W.subtype.dualMap a)
    exact ⟨x, fun φ hφ ↦ LinearMap.congr_fun hx ⟨φ, Submodule.subset_span hφ⟩⟩
  choose x hx using matchFinite
  apply mem_closure_of_tendsto (f := fun s ↦ toPettisWeakCompletion E (x s)) (b := atTop)
  · apply (PettisWeakCompletion.tendsto_iff E).2
    intro φ
    exact tendsto_atTop_of_eventually_const (i₀ := {φ}) fun s hs ↦
      hx s φ (Finset.singleton_subset_iff.mp hs)
  · exact Eventually.of_forall fun s ↦ mem_range_self (x s)

/-- Paper: Lemma C.4.1.2, p. 924. Completing the weak space gives the
pointwise-topologized algebraic dual, compatibly with the canonical map. -/
theorem completion_weakSpace_eq_pettisWeakCompletion :
    letI := IsTopologicalAddGroup.rightUniformSpace (WeakSpace ℂ E)
    haveI : IsUniformAddGroup (WeakSpace ℂ E) := isUniformAddGroup_of_addCommGroup
    ∃ e : Completion (WeakSpace ℂ E) ≃L[ℂ] PettisWeakCompletion E,
      ∀ x : E, e (toWeakSpace ℂ E x) = toPettisWeakCompletion E x := by
  let := IsTopologicalAddGroup.rightUniformSpace (WeakSpace ℂ E)
  let := isUniformAddGroup_of_addCommGroup (G := WeakSpace ℂ E)
  let := IsTopologicalAddGroup.rightUniformSpace (PettisWeakCompletion E)
  let := isUniformAddGroup_of_addCommGroup (G := PettisWeakCompletion E)
  -- The algebraic dual is closed in the complete product of scalar coordinate spaces.
  let eval : PettisWeakCompletion E →+ (StrongDual ℂ E → ℂ) :=
    ⟨⟨fun a φ ↦ (show Module.Dual ℂ (StrongDual ℂ E) from a) φ, rfl⟩, fun _ _ ↦ rfl⟩
  have hev : IsUniformInducing eval := AddMonoidHom.isUniformInducing_of_isInducing ⟨rfl⟩
  let : CompleteSpace (PettisWeakCompletion E) :=
    hev.completeSpace (LinearMap.isClosed_range_coe _ _ _).isComplete
  -- Extend evaluation. Its range is dense and complete, hence it is surjective.
  let jLin := (toPettisWeakCompletion E).comp (toWeakSpace ℂ E).symm.toLinearMap
  have hj : IsInducing jLin := ⟨induced_compose.symm⟩
  let j : WeakSpace ℂ E →L[ℂ] PettisWeakCompletion E := ⟨jLin, hj.continuous⟩
  have hi : IsUniformInducing j := AddMonoidHom.isUniformInducing_of_isInducing hj
  have he : IsUniformInducing j.fromCompletion := Completion.isUniformInducing_extension hi
  have hr : DenseRange j.fromCompletion := by
    apply Dense.mono _ denseRange_toPettisWeakCompletion
    rintro _ ⟨x, rfl⟩
    exact ⟨(toWeakSpace ℂ E x : Completion (WeakSpace ℂ E)), j.fromCompletion_apply_coe _⟩
  have hs : Surjective j.fromCompletion := by
    rw [← range_eq_univ, ← he.isComplete_range.isClosed.closure_eq, hr.closure_range]
  have hh : IsHomeomorph j.fromCompletion :=
    isHomeomorph_iff_isEmbedding_surjective.mpr ⟨he.isUniformEmbedding.isEmbedding, hs⟩
  exact ⟨.ofIsHomeomorph (.ofBijective j.fromCompletion.toLinearMap hh.bijective) hh,
    fun x ↦ j.fromCompletion_apply_coe (toWeakSpace ℂ E x)⟩

-- The first closure assertion of C.4.1.2(1) is Mathlib's Convex.toWeakSpace_closure.

/-- Paper: Lemma C.4.1.2(1), p. 924. If the closure of a convex set in the
given topology is compact, its image is the closure in the weak completion. -/
theorem image_closure_eq_closure_weakCompletion {s : Set E} (hs : Convex ℝ s)
    (hc : IsCompact (closure s)) :
    toPettisWeakCompletion E '' closure s = closure (toPettisWeakCompletion E '' s) := by
  exact image_closure_of_isCompact hc
    (continuous_toPettisWeakCompletion (E := E)).continuousOn

/-- Paper: Lemma C.4.1.2(2), p. 924. Evaluation into the strong bidual is injective.
Composing it with the inclusion into the algebraic dual of the continuous dual gives the
weak-completion map. In a normed space the evaluation is `NormedSpace.inclusionInDoubleDualLi`. -/
theorem toPettisWeakCompletion_eq_inclusionInDoubleDual :
    let cE : E →ₗ[ℂ] StrongDual ℂ (StrongDual ℂ E) := ContinuousLinearMap.applyₗ ℂ (RingHom.id ℂ)
    toPettisWeakCompletion E = (ContinuousLinearMap.coeLM ℂ).comp cE ∧ Injective cE := by
  refine ⟨rfl, fun x y h ↦ ?_⟩
  exact (isEmbedding_toPettisWeakCompletion (E := E)).injective
    (congrArg ContinuousLinearMap.toLinearMap h)

end WeakCompletion

section Integrals

variable {X : Type*} [MeasurableSpace X]
variable {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]

/-- Paper: Definition C.4.2.1, p. 925. The scalar integrals can use a positive
measure or a finite complex measure.
Deviation: The constructors accept measures on arbitrary measurable spaces.
The Radon applications assume regularity of the variation. -/
inductive PettisMeasure (X : Type*) [MeasurableSpace X] where
  | positive (μ : Measure X)
  | complex (μ : ComplexMeasure X)

/-- Paper: Definition C.4.2.1, p. 925. Measurability and absolute
integrability use the positive measure or the variation of the complex measure. -/
def PettisMeasure.variation : PettisMeasure X → Measure X
  | .positive μ => μ
  | .complex μ => μ.variation

/-- Paper: (C.4.2.1), p. 926. Scalar integration uses the Bochner integral
for positive measures and the vector-measure integral with complex multiplication
for complex measures. -/
def PettisMeasure.scalarIntegral (μ : PettisMeasure X) (f : X → ℂ) : ℂ :=
  match μ with
  | .positive ν => ∫ x, f x ∂ν
  | .complex ν => ν.integral f (ContinuousLinearMap.mul ℝ ℂ)

/-- Paper: Definition C.4.2.1, p. 925. For a complex point mass the variation
is the point mass weighted by the modulus, while the integral uses the complex weight.
Deviation: This is a sanity check for the measure representation. -/
theorem pettisMeasure_complex_dirac [MeasurableSingletonClass X] (x : X) (c : ℂ) (f : X → ℂ) :
    let μ : PettisMeasure X := .complex (VectorMeasure.dirac x c)
    μ.variation = ENNReal.ofReal ‖c‖ • Measure.dirac x ∧
      μ.scalarIntegral f = c * f x := by
  refine ⟨?_, ?_⟩
  · change (VectorMeasure.dirac x c).variation = _
    rw [VectorMeasure.variation_dirac, ofReal_norm]
  · change (VectorMeasure.dirac x c).integral f (ContinuousLinearMap.mul ℝ ℂ) = _
    rw [VectorMeasure.integral_dirac]
    simp [mul_comm]

/-- Paper: Definition C.4.2.1(1), p. 925. A function is weakly measurable
when every continuous linear functional gives a scalar measurable function.
Deviation: Almost-everywhere measurability on the Borel space represents measurability
for the completed measure. -/
def PettisWeaklyMeasurable (μ : PettisMeasure X) (f : X → E) : Prop :=
  ∀ φ : StrongDual ℂ E, AEMeasurable (fun x ↦ φ (f x)) μ.variation

/-- Paper: Definition C.4.2.1(2), p. 925. A function is weakly integrable when
every continuous linear functional gives an integrable scalar function. -/
def PettisWeaklyIntegrable (μ : PettisMeasure X) (f : X → E) : Prop :=
  ∀ φ : StrongDual ℂ E, Integrable (fun x ↦ φ (f x)) μ.variation

/-- Paper: (C.4.2.1), p. 926. The scalar integrals of a weakly integrable
function are additive in the continuous functional. -/
theorem pettisScalarIntegral_add (μ : PettisMeasure X) (f : X → E)
    (hf : PettisWeaklyIntegrable μ f) (φ ψ : StrongDual ℂ E) :
    μ.scalarIntegral (fun x ↦ (φ + ψ) (f x)) =
      μ.scalarIntegral (fun x ↦ φ (f x)) + μ.scalarIntegral (fun x ↦ ψ (f x)) := by
  cases μ with
  | positive ν => exact integral_add (hf φ) (hf ψ)
  | complex ν => exact VectorMeasure.integral_fun_add (hf φ) (hf ψ)

/-- Paper: (C.4.2.1), p. 926. The scalar integrals of a weakly integrable
function are complex homogeneous in the continuous functional. -/
theorem pettisScalarIntegral_smul (μ : PettisMeasure X) (f : X → E)
    (hf : PettisWeaklyIntegrable μ f) (c : ℂ) (φ : StrongDual ℂ E) :
    μ.scalarIntegral (fun x ↦ (c • φ) (f x)) =
      c • μ.scalarIntegral (fun x ↦ φ (f x)) := by
  cases μ with
  | positive ν => exact integral_smul c (fun x ↦ φ (f x))
  | complex ν =>
    simp only [PettisMeasure.scalarIntegral, VectorMeasure.integral_eq_setToFun]
    apply setToFun_smul _ _ c (fun x ↦ φ (f x))
    intro a s z
    simp [VectorMeasure.transpose, mul_left_comm]

/-- Paper: (C.4.2.1), p. 926. The weak integral is the algebraic linear
functional on the continuous dual obtained by scalar integration. -/
def pettisWeakIntegral (μ : PettisMeasure X) (f : X → E)
    (hf : PettisWeaklyIntegrable μ f) : PettisWeakCompletion E :=
  (show Module.Dual ℂ (StrongDual ℂ E) from
    { toFun := fun φ ↦ μ.scalarIntegral (fun x ↦ φ (f x))
      map_add' := pettisScalarIntegral_add μ f hf
      map_smul' := pettisScalarIntegral_smul μ f hf })

/-- Paper: (C.4.2.1), p. 926. Evaluating the weak integral gives the scalar
integral of the functional applied to the integrand. -/
theorem pettisWeakIntegral_apply (μ : PettisMeasure X) (f : X → E)
    (hf : PettisWeaklyIntegrable μ f) (φ : StrongDual ℂ E) :
    (show Module.Dual ℂ (StrongDual ℂ E) from pettisWeakIntegral μ f hf) φ =
      μ.scalarIntegral (fun x ↦ φ (f x)) := rfl

/-- Paper: Definition C.4.2.1(3), p. 926. A weakly integrable function has
Pettis integral `a` if evaluation at `a` represents its weak integral. -/
def HasPettisIntegral (μ : PettisMeasure X) (f : X → E) (a : E) : Prop :=
  ∃ hf : PettisWeaklyIntegrable μ f, toPettisWeakCompletion E a = pettisWeakIntegral μ f hf

/-- Paper: Definition C.4.2.1(3), p. 926. A function is Pettis integrable
if a vector represents its weak integral. -/
def PettisIntegrable (μ : PettisMeasure X) (f : X → E) : Prop :=
  ∃ a, HasPettisIntegral μ f a

/-- Paper: Definition C.4.2.1(3), p. 926. In the usual subsetwise sense, every set
measurable for the completed variation measure has a representing vector. -/
def PettisIntegrableOnMeasurableSets (μ : PettisMeasure X) (f : X → E) : Prop :=
  ∀ s : Set X, NullMeasurableSet s μ.variation → PettisIntegrable μ (s.indicator f)

/-- Paper: Definition C.4.2.1(3), p. 926. Taking the whole space in the subsetwise
definition gives a representing vector for the original function. -/
theorem PettisIntegrableOnMeasurableSets.integrable {μ : PettisMeasure X} {f : X → E}
    (hf : PettisIntegrableOnMeasurableSets μ f) : PettisIntegrable μ f := by
  simpa using hf univ MeasurableSet.univ.nullMeasurableSet

/-- Paper: Definition C.4.2.1(3), p. 926. The Pettis integral is the
representing vector, defined for Pettis integrable functions. -/
def pettisIntegral (μ : PettisMeasure X) (f : X → E)
    (hf : PettisIntegrable μ f) : E :=
  Classical.choose hf

/-- Paper: Definition C.4.2.1(3), p. 926. The chosen Pettis integral
represents the weak integral. -/
theorem hasPettisIntegral_pettisIntegral (μ : PettisMeasure X) (f : X → E)
    (hf : PettisIntegrable μ f) :
    HasPettisIntegral μ f (pettisIntegral μ f hf) :=
  Classical.choose_spec hf

/-- Paper: Definition C.4.2.1(3), p. 926. The representing vector is unique
in a Hausdorff locally convex space. -/
theorem HasPettisIntegral.unique
    [IsTopologicalAddGroup E] [ContinuousSMul ℂ E] [PolynormableSpace ℂ E] [T2Space E]
    {μ : PettisMeasure X} {f : X → E} {a b : E}
    (ha : HasPettisIntegral μ f a) (hb : HasPettisIntegral μ f b) :
    a = b := by
  obtain ⟨hf, ha⟩ := ha
  obtain ⟨_, hb⟩ := hb
  let := polynormableSpace_separatingDual ℂ E
  refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).2 fun φ ↦ ?_
  have h := ha.trans hb.symm
  exact congrArg (fun z : PettisWeakCompletion E ↦
    (show Module.Dual ℂ (StrongDual ℂ E) from z) φ) h

/-- Paper: Definition C.4.2.1(1), p. 925. For complex-valued functions on a
positive measure space, weak measurability is scalar almost-everywhere measurability.
Deviation: This is a sanity check for the definition. -/
theorem pettisWeaklyMeasurable_complex_iff (μ : Measure X) (f : X → ℂ) :
    PettisWeaklyMeasurable (.positive μ) f ↔ AEMeasurable f μ :=
  ⟨fun h ↦ h (ContinuousLinearMap.id ℂ ℂ), fun h φ ↦ φ.continuous.measurable.comp_aemeasurable h⟩

/-- Paper: Definition C.4.2.1(2)–(3), p. 926. The weak and Pettis constructions
specialize to scalar integrability and scalar integration for complex-valued functions.
Deviation: This is a sanity check for the definitions. -/
theorem pettisIntegral_complex_iff (μ : PettisMeasure X) (f : X → ℂ) (a : ℂ) :
    (PettisWeaklyIntegrable μ f ↔ Integrable f μ.variation) ∧
      (PettisIntegrable μ f ↔ Integrable f μ.variation) ∧
      (HasPettisIntegral μ f a ↔ Integrable f μ.variation ∧ a = μ.scalarIntegral f) := by
  have hW : PettisWeaklyIntegrable μ f ↔ Integrable f μ.variation :=
    ⟨fun h ↦ h (ContinuousLinearMap.id ℂ ℂ), fun h φ ↦ φ.integrable_comp h⟩
  have hφ (φ : StrongDual ℂ ℂ) (z : ℂ) : φ z = φ 1 * z := by
    have h := φ.map_smul z 1
    simp only [smul_eq_mul, mul_one] at h
    rw [h, mul_comm]
  have hS (hf : PettisWeaklyIntegrable μ f) (φ : StrongDual ℂ ℂ) :
      μ.scalarIntegral (fun x ↦ φ (f x)) = φ 1 * μ.scalarIntegral f := by
    have e : (fun x ↦ φ (f x)) = fun x ↦ (φ 1 • ContinuousLinearMap.id ℂ ℂ) (f x) := by
      funext x
      rw [hφ φ (f x)]
      simp
    rw [e, pettisScalarIntegral_smul μ f hf]
    rfl
  have hP (b : ℂ) :
      HasPettisIntegral μ f b ↔ Integrable f μ.variation ∧ b = μ.scalarIntegral f := by
    constructor
    · rintro ⟨hf, h⟩
      exact ⟨hW.1 hf, congrArg (fun z : PettisWeakCompletion ℂ ↦
        (show Module.Dual ℂ (StrongDual ℂ ℂ) from z) (ContinuousLinearMap.id ℂ ℂ)) h⟩
    · rintro ⟨hi, rfl⟩
      refine ⟨hW.2 hi, LinearMap.ext fun φ ↦ ?_⟩
      change φ (μ.scalarIntegral f) = μ.scalarIntegral (fun x ↦ φ (f x))
      rw [hS (hW.2 hi) φ, hφ φ]
  exact ⟨hW, ⟨fun ⟨b, h⟩ ↦ ((hP b).1 h).1, fun hi ↦ ⟨_, (hP _).2 ⟨hi, rfl⟩⟩⟩, hP a⟩

/-- Paper: Remark C.4.2.2, p. 926. The Bochner integral of an integrable
Banach-space-valued function is also its Pettis integral. -/
theorem Integrable.hasPettisIntegral {B : Type*} [NormedAddCommGroup B]
    [NormedSpace ℂ B] [CompleteSpace B] {μ : Measure X} {f : X → B}
    (hf : Integrable f μ) : HasPettisIntegral (.positive μ) f (∫ x, f x ∂μ) := by
  refine ⟨fun φ ↦ φ.integrable_comp hf, ?_⟩
  refine LinearMap.ext fun φ ↦ ?_
  exact (φ.integral_comp_comm hf).symm

/-- Paper: Lemma C.4.3.7, p. 932. The polar density is one for a positive measure
and is the Radon–Nikodym derivative against total variation for a complex measure. -/
def PettisMeasure.polarDensity : PettisMeasure X → X → ℂ
  | .positive _ => 1
  | .complex μ => μ.rnDeriv μ.variation

/-- Paper: Lemma C.4.3.7, p. 932. The polar density has modulus one
almost everywhere for the variation measure. -/
theorem PettisMeasure.norm_polarDensity_ae (μ : PettisMeasure X) :
    ∀ᵐ x ∂μ.variation, ‖μ.polarDensity x‖ = 1 := by
  cases μ with
  | positive ν =>
    exact ae_of_all ν fun _ ↦ norm_one
  | complex ν =>
    change ∀ᵐ x ∂ν.variation, ‖ν.rnDeriv ν.variation x‖ = 1
    have hbound : ν.variation ≤ ν.re.totalVariation + ν.im.totalVariation := by
      apply VectorMeasure.variation_le_of_forall_eNorm_le
      intro s _
      calc
        ‖ν s‖ₑ ≤ ‖ν.re s‖ₑ + ‖ν.im s‖ₑ := by
          rw [← ofReal_norm, Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs,
            ← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (Complex.norm_le_abs_re_add_abs_im _)
        _ ≤ (ν.re.totalVariation + ν.im.totalVariation) s :=
          add_le_add (ν.re.eNorm_le_totalVariation s) (ν.im.eNorm_le_totalVariation s)
    have : IsFiniteMeasure ν.variation := isFiniteMeasure_of_le _ hbound
    -- Both signed components are absolutely continuous with respect to the variation.
    have hdensity : ν.variation.withDensityᵥ (ν.rnDeriv ν.variation) = ν := by
      have hac := (ComplexMeasure.absolutelyContinuous_ennreal_iff ν _).mp ν.absolutelyContinuous
      have hsing (s : SignedMeasure X) (hs : s ≪ᵥ ν.variation.toENNRealVectorMeasure) :
          s.singularPart ν.variation = 0 :=
        (s.eq_singularPart 0 (s.rnDeriv ν.variation) VectorMeasure.MutuallySingular.zero_left
          (by rw [zero_add, s.withDensityᵥ_rnDeriv_eq _ hs])).symm
      have hzero : ν.singularPart ν.variation = 0 := by
        simp only [ComplexMeasure.singularPart, hsing _ hac.1, hsing _ hac.2]
        rfl
      have : ComplexMeasure.HaveLebesgueDecomposition ν ν.variation :=
        ⟨inferInstance, inferInstance⟩
      simpa only [hzero, zero_add] using
        (ComplexMeasure.singularPart_add_withDensity_rnDeriv_eq (c := ν) (μ := ν.variation))
    have hi := ν.integrable_rnDeriv ν.variation
    have hvar : ν.variation.withDensity (fun x ↦ ‖ν.rnDeriv ν.variation x‖ₑ) = ν.variation :=
      (Measure.variation_withDensityᵥ hi).symm.trans (congrArg VectorMeasure.variation hdensity)
    have hae := (withDensity_eq_iff_of_sigmaFinite hi.aemeasurable.eNorm
      (aemeasurable_const (b := (1 : ℝ≥0∞)))).mp (hvar.trans withDensity_one.symm)
    filter_upwards [hae] with x hx
    simpa only [toReal_eNorm, ENNReal.toReal_one] using congrArg ENNReal.toReal hx

/-- Paper: Lemma C.4.3.7, p. 932. Weighting the variation of a complex measure
by its Radon–Nikodym derivative recovers the original measure. -/
private theorem PettisMeasure.scalarIntegral_eq_integral_polarDensity_withDensity
    {Y : Type*} [MeasurableSpace Y] (ν : ComplexMeasure Y) :
    ν.variation.withDensityᵥ (ν.rnDeriv ν.variation) = ν := by
  have hle : ν.variation ≤ ν.re.totalVariation + ν.im.totalVariation := by
    refine VectorMeasure.variation_le_of_forall_eNorm_le fun s _ ↦ ?_
    rw [add_apply]
    calc
      ‖ν s‖ₑ ≤ ‖ν.re s‖ₑ + ‖ν.im s‖ₑ := by
        simp only [ComplexMeasure.re_apply, ComplexMeasure.im_apply, ← ofReal_norm,
          Real.norm_eq_abs, ← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (Complex.norm_le_abs_re_add_abs_im _)
      _ ≤ ν.re.totalVariation s + ν.im.totalVariation s :=
        add_le_add (SignedMeasure.eNorm_le_totalVariation ν.re s)
          (SignedMeasure.eNorm_le_totalVariation ν.im s)
  let : IsFiniteMeasure ν.variation := isFiniteMeasure_of_le _ hle
  let : ν.HaveLebesgueDecomposition ν.variation := ⟨inferInstance, inferInstance⟩
  have hsing (s : SignedMeasure Y) (hs : s ≪ᵥ ν.ennrealVariation) :
      s.singularPart ν.variation = 0 := by
    have hs' : s.totalVariation ≪ ν.variation := by
      simpa only [VectorMeasure.ennrealVariation,
        VectorMeasure.ennrealToMeasure_toENNRealVectorMeasure] using
        (s.absolutelyContinuous_ennreal_iff _).mp hs
    obtain ⟨hpos, hneg⟩ := (s.totalVariation_absolutelyContinuous_iff _).mp hs'
    rw [SignedMeasure.singularPart,
      Measure.toSignedMeasure_congr (Measure.singularPart_eq_zero_of_ac hpos),
      Measure.toSignedMeasure_congr (Measure.singularPart_eq_zero_of_ac hneg), sub_self]
  have hac := (ν.absolutelyContinuous_ennreal_iff ν.ennrealVariation).mp ν.absolutelyContinuous
  have hzero : ν.singularPart ν.variation = 0 := by
    rw [ComplexMeasure.singularPart, hsing _ hac.1, hsing _ hac.2]
    rfl
  simpa only [hzero, zero_add] using
    (ComplexMeasure.singularPart_add_withDensity_rnDeriv_eq (c := ν) (μ := ν.variation))

/-- Paper: Lemma C.4.3.7, p. 932. Scalar integration against the original measure
is integration against variation with the polar density. -/
theorem PettisMeasure.scalarIntegral_eq_integral_polarDensity (μ : PettisMeasure X)
    (g : X → ℂ) (hg : Integrable g μ.variation) :
    μ.scalarIntegral g = ∫ x, μ.polarDensity x * g x ∂μ.variation := by
  cases μ with
  | positive ν =>
    change (∫ x, g x ∂ν) = ∫ x, 1 * g x ∂ν
    simp only [one_mul]
  | complex ν =>
    change ν.integral g (ContinuousLinearMap.mul ℝ ℂ) =
      ∫ x, ν.rnDeriv ν.variation x * g x ∂ν.variation
    have hν := PettisMeasure.scalarIntegral_eq_integral_polarDensity_withDensity ν
    have hmeas : Measurable (ν.rnDeriv ν.variation) :=
      Complex.equivRealProdCLM.symm.continuous.measurable.comp
        ((SignedMeasure.measurable_rnDeriv ν.re _).prodMk
          (SignedMeasure.measurable_rnDeriv ν.im _))
    have hg' : (ν.variation.withDensityᵥ (ν.rnDeriv ν.variation)).Integrable g := by
      rw [hν]
      exact hg
    calc
      ν.integral g (ContinuousLinearMap.mul ℝ ℂ) =
          (ν.variation.withDensityᵥ (ν.rnDeriv ν.variation)).integral g
            (ContinuousLinearMap.mul ℝ ℂ) :=
        congrArg (fun m : ComplexMeasure X ↦ m.integral g (ContinuousLinearMap.mul ℝ ℂ)) hν.symm
      _ = ∫ x, g x * ν.rnDeriv ν.variation x ∂ν.variation :=
        VectorMeasure.integral_withDensityᵥ_mul (ν.integrable_rnDeriv _) hmeas hg'
      _ = ∫ x, ν.rnDeriv ν.variation x * g x ∂ν.variation :=
        integral_congr_ae (ae_of_all _ fun x ↦ mul_comm _ _)

/-- Paper: Remark C.4.2.2, p. 926. For a Bochner integrable function and a set measurable
in the completion, the Pettis integral on the set is the Bochner integral weighted
by the polar density against variation. Taking the whole space gives the domain integral. -/
theorem Integrable.hasPettisIntegral_indicator {B : Type*} [NormedAddCommGroup B]
    [NormedSpace ℂ B] [CompleteSpace B] {μ : PettisMeasure X} {f : X → B}
    (hf : Integrable f μ.variation) {s : Set X} (hs : NullMeasurableSet s μ.variation) :
    HasPettisIntegral μ (s.indicator f) (∫ x in s, μ.polarDensity x • f x ∂μ.variation) := by
  have hsf := hf.indicator₀ hs
  have hd : AEStronglyMeasurable μ.polarDensity μ.variation := by
    cases μ with
    | positive ν => exact aestronglyMeasurable_const
    | complex ν => exact (ν.integrable_rnDeriv ν.variation).aestronglyMeasurable
  have hw : Integrable (fun x ↦ μ.polarDensity x • s.indicator f x) μ.variation :=
    hsf.bdd_smul 1 hd (μ.norm_polarDensity_ae.mono fun _ hx ↦ hx.le)
  refine ⟨fun φ ↦ φ.integrable_comp hsf, LinearMap.ext fun φ ↦ ?_⟩
  change φ (∫ x in s, μ.polarDensity x • f x ∂μ.variation) =
    μ.scalarIntegral (fun x ↦ φ (s.indicator f x))
  rw [μ.scalarIntegral_eq_integral_polarDensity _ (φ.integrable_comp hsf),
    ← integral_indicator₀ hs, Set.indicator_smul, ← φ.integral_comp_comm hw]
  simp only [map_smul, smul_eq_mul]

/-- Paper: Remark C.4.2.2, p. 926. Weak measurability in a separable Banach space gives
strong measurability for the completion. -/
theorem PettisWeaklyMeasurable.aestronglyMeasurable {B : Type*} [NormedAddCommGroup B]
    [NormedSpace ℂ B] [CompleteSpace B] [TopologicalSpace.SeparableSpace B] {μ : PettisMeasure X} {f : X → B}
    (hf : PettisWeaklyMeasurable μ f) : AEStronglyMeasurable f μ.variation := by
  -- Hahn–Banach gives one norm-attaining functional for each point of a dense sequence.
  let d := TopologicalSpace.denseSeq B
  choose φ hφnorm hφeval using fun n ↦ exists_dual_vector'' ℂ (d n)
  have hbound (z : B) (n : ℕ) : ‖φ n z‖ ≤ ‖z‖ := by
    simpa only [one_mul] using (φ n).le_of_opNorm_le (hφnorm n) z
  have hnorm (z : B) : ‖z‖ = ⨆ n, ‖φ n z‖ := by
    refine le_antisymm ?_ (ciSup_le (hbound z))
    let s := ⨆ n, ‖φ n z‖
    change ‖z‖ ≤ s
    have hclosed : IsClosed {w : B | ‖w‖ ≤ s + ‖w - z‖} :=
      isClosed_le continuous_norm (continuous_const.add (continuous_id.sub continuous_const).norm)
    suffices h : ‖z‖ ≤ s + ‖z - z‖ by
      simpa only [sub_self, norm_zero, add_zero] using h
    have hbdd : BddAbove (range fun n ↦ ‖φ n z‖) := ⟨‖z‖, forall_mem_range.2 (hbound z)⟩
    refine (TopologicalSpace.denseRange_denseSeq B).induction_on
      (p := fun w ↦ ‖w‖ ≤ s + ‖w - z‖) z hclosed fun n ↦ ?_
    calc
      ‖d n‖ = ‖φ n (d n)‖ := by rw [hφeval, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)]
      _ ≤ ‖φ n z‖ + ‖φ n (d n - z)‖ := by
        simpa only [map_sub] using norm_le_insert' (φ n (d n)) (φ n z)
      _ ≤ s + ‖d n - z‖ := add_le_add (le_ciSup hbdd n) (hbound (d n - z) n)
  -- Preimages of norm balls are measurable for the completed variation measure.
  let balls := range (fun p : B × ℝ ↦ Metric.ball p.1 p.2)
  have hballs : TopologicalSpace.IsTopologicalBasis balls := by
    refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · rintro _ ⟨p, rfl⟩
      exact Metric.isOpen_ball
    · intro b u hb hu
      obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hu b hb
      exact ⟨_, ⟨(b, r), rfl⟩, Metric.mem_ball_self hr, hsub⟩
  have hnull : @NullMeasurable X B _ (borel B) f μ.variation := by
    rw [hballs.borel_eq_generateFrom]
    apply nullMeasurable_generateFrom
    rintro _ ⟨⟨b, r⟩, rfl⟩
    have hdist : AEMeasurable (fun x ↦ ‖f x - b‖) μ.variation := by
      simp only [hnorm]
      exact AEMeasurable.iSup fun n ↦ by
        simp only [map_sub]
        exact ((hf (φ n)).sub_const (φ n b)).norm
    simpa only [Metric.ball, dist_eq_norm, Iio, preimage_ofPred_eq] using
      hdist.nullMeasurableSet_preimage (s := Iio r) measurableSet_Iio
  borelize B
  exact hnull.aemeasurable.aestronglyMeasurable

/-- Paper: Remark C.4.2.2, p. 926. For a weakly measurable function into a separable
Banach space, Bochner integrability is equivalent to finiteness of the norm integral. -/
theorem PettisWeaklyMeasurable.integrable_iff {B : Type*} [NormedAddCommGroup B]
    [NormedSpace ℂ B] [CompleteSpace B] [TopologicalSpace.SeparableSpace B] {μ : PettisMeasure X} {f : X → B}
    (hf : PettisWeaklyMeasurable μ f) :
    Integrable f μ.variation ↔ (∫⁻ x, ‖f x‖ₑ ∂μ.variation) < ∞ := by
  exact ⟨Integrable.hasFiniteIntegral, fun h ↦ ⟨hf.aestronglyMeasurable, h⟩⟩

-- For continuous compactly supported functions, the criterion is met by
-- Continuous.integrable_of_hasCompactSupport applied to the variation measure.

/-- An absolutely summable scalar series for each functional identifies the Pettis integral
of a function against weighted point masses with the sum of its weighted values. -/
private theorem pettisIntegral_subseries_sumDirac {B : Type*} [NormedAddCommGroup B]
    [NormedSpace ℂ B] (c : ℕ → ℝ≥0∞) (hc : ∀ n, c n ≠ ∞) (g w : ℕ → B) {a : B}
    (hw : HasSum w a) (hweight : ∀ n, (c n).toReal • g n = w n)
    (habs : ∀ φ : StrongDual ℂ B, Summable (fun n ↦ ‖φ (w n)‖)) :
    HasPettisIntegral (.positive (Measure.sum fun n ↦ c n • Measure.dirac n)) g a := by
  have hterm (φ : StrongDual ℂ B) (n : ℕ) : (c n).toReal • φ (g n) = φ (w n) := by
    rw [← φ.map_smul_of_tower, hweight]
  have hscalar (φ : StrongDual ℂ B) : Summable (fun n ↦ (c n).toReal * ‖φ (g n)‖) :=
    (habs φ).congr fun n ↦ by rw [← hterm, norm_smul, Real.norm_of_nonneg ENNReal.toReal_nonneg]
  refine ⟨fun φ ↦ integrable_sum_dirac (x := fun n : ℕ ↦ n) hc (hscalar φ),
    LinearMap.ext fun φ ↦ ?_⟩
  change φ a = ∫ n, φ (g n) ∂Measure.sum (fun n ↦ c n • Measure.dirac n)
  have hint := hasSum_integral_sum_dirac (x := fun n : ℕ ↦ n) (f := fun n ↦ φ (g n))
    hc (hscalar φ)
  exact (φ.hasSum hw).unique (by simpa only [hterm] using hint)

/-- Paper: Remark C.4.2.2, p. 926. The discrete measure gives mass 2⁻ᵏ to index k.
The scaled basis vectors in ℓ² have the indicated subseries as Pettis
integrals on all subsets, while the integral of the norm is infinite.
Deviation: The paper's positive indices are written as n + 1. -/
theorem pettisIntegral_subseries_norm_lintegral_infinite :
    let μ := Measure.sum fun n : ℕ ↦ ((2 : ℝ≥0∞) ^ (n + 1))⁻¹ • Measure.dirac n
    let f := fun n : ℕ ↦ lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (2 ^ (n + 1) / (n + 1 : ℂ))
    let v := fun n : ℕ ↦ lp.single (E := fun _ : ℕ ↦ ℂ) 2 n ((n + 1 : ℂ)⁻¹)
    (∀ s : Set ℕ, ∃ a, HasSum (s.indicator v) a ∧ HasPettisIntegral (.positive μ) (s.indicator f) a) ∧
      (∫⁻ n, ‖f n‖ₑ ∂μ) = ∞ := by
  classical
  intro μ f v
  let c (n : ℕ) : ℝ≥0∞ := ((2 : ℝ≥0∞) ^ (n + 1))⁻¹
  have hc (n : ℕ) : c n ≠ ∞ := ENNReal.inv_ne_top.mpr (by positivity)
  have hweighted (n : ℕ) : (c n).toReal • f n = v n := by
    simp only [c, f, v, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat,
      ← lp.single_smul, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow,
      Complex.ofReal_ofNat]
    rw [div_eq_mul_inv, ← mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero (n + 1) (by norm_num : (2 : ℂ) ≠ 0)), one_mul]
  have hnorm (n : ℕ) : ‖((n : ℂ) + 1)⁻¹‖ = ((n : ℝ) + 1)⁻¹ := by
    rw [norm_inv, ← Nat.cast_succ, Complex.norm_natCast, Nat.cast_succ]
  constructor
  · intro s
    let b (n : ℕ) : ℂ := ((n : ℂ) + 1)⁻¹
    have hb : Memℓp b 2 := by
      apply memℓp_gen
      simpa only [b, hnorm, ENNReal.toReal_ofNat, Real.rpow_two, inv_pow, Function.comp_def,
        Nat.cast_succ] using
        (Real.summable_nat_pow_inv.mpr (by decide : 1 < 2)).comp_injective Nat.succ_injective
    let L := lp (fun _ : ℕ ↦ ℂ) 2
    let a : L := ⟨s.indicator b, hb.mono' (norm_indicator_le_norm_self b)⟩
    have hsingle (n : ℕ) : lp.single 2 n (a n) = s.indicator v n := by
      change lp.single 2 n (s.indicator b n) = s.indicator v n
      by_cases hn : n ∈ s <;> simp [hn, b, v]
    have ha : HasSum (s.indicator v) a := by
      simpa only [hsingle] using lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ∞) a
    refine ⟨a, ha, pettisIntegral_subseries_sumDirac c hc (s.indicator f) (s.indicator v) ha
      (fun n ↦ ?_) (fun φ ↦ ?_)⟩
    · change (c n).toReal • s.indicator f n = s.indicator v n
      by_cases hn : n ∈ s
      · simpa only [indicator_of_mem hn] using hweighted n
      · simp only [indicator_of_notMem hn, smul_zero]
    · let y := (InnerProductSpace.toDual ℂ L).symm φ
      have hi (n : ℕ) : inner ℂ (y n) (a n) = φ (s.indicator v n) := by
        rw [← lp.inner_single_right n (a n) y, hsingle]
        exact InnerProductSpace.toDual_symm_apply
      -- Cauchy–Schwarz for the coordinates of `y` and `a`.
      simpa only [hi] using (lp.summable_inner (𝕜 := ℂ) y a).norm
  · change (∫⁻ n, ‖f n‖ₑ ∂Measure.sum (fun n ↦ c n • Measure.dirac n)) = ∞
    rw [lintegral_sum_measure]
    simp only [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
    by_contra hfinite
    have hs := ENNReal.summable_toReal hfinite
    apply Real.not_summable_natCast_inv
    apply (summable_nat_add_iff 1).mp
    refine hs.congr fun n ↦ ?_
    rw [ENNReal.toReal_mul, toReal_eNorm, ← Real.norm_of_nonneg ENNReal.toReal_nonneg,
      ← norm_smul, hweighted]
    simp only [v, lp.norm_single (show 0 < (2 : ℝ≥0∞) by norm_num), hnorm, Nat.cast_succ]

end Integrals

section Criteria

variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [MeasurableSpace X] [BorelSpace X]
variable {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℂ E] [PolynormableSpace ℂ E] [T2Space E]

/-- Adjoining zero to a nonempty set preserves its balanced hull. -/
private theorem balancedHull_insert_zero_of_nonempty {V : Type*} [AddCommGroup V] [Module ℂ V]
    {s : Set V} (hs : s.Nonempty) : balancedHull ℂ (insert 0 s) = balancedHull ℂ s := by
  have hb := balancedHull.balanced (𝕜 := ℂ) s
  exact le_antisymm (hb.balancedHull_subset_of_subset
    (insert_subset (hb.zero_mem (hs.mono (subset_balancedHull ℂ))) (subset_balancedHull ℂ)))
    (balancedHull_mono (subset_insert _ _))

/-- Paper: Lemma C.4.3.1, p. 927. On an empty domain the weak integral is zero. -/
theorem pettisWeakIntegral_eq_zero_of_isEmpty [IsEmpty X]
    (μ : ComplexMeasure X) [IsFiniteMeasure μ.variation] [μ.variation.Regular]
    (f : X → E) (hf : Continuous f) (hi : PettisWeaklyIntegrable (.complex μ) f) :
    pettisWeakIntegral (.complex μ) f hi = 0 := by
  apply LinearMap.ext
  intro φ
  change μ.integral (fun x ↦ φ (f x)) (ContinuousLinearMap.mul ℝ ℂ) = 0
  exact VectorMeasure.integral_of_isEmpty

open scoped ComplexOrder in
/-- Paper: Lemma C.4.3.1, p. 927. The weak integral lies in the closed
absolutely convex hull of the nonempty image, scaled by the total variation mass. -/
theorem pettisWeakIntegral_mem_smul_closedAbsConvexHull [Nonempty X]
    (μ : ComplexMeasure X) [IsFiniteMeasure μ.variation] [μ.variation.Regular]
    (f : X → E) (hf : Continuous f) (hi : PettisWeaklyIntegrable (.complex μ) f) :
    pettisWeakIntegral (.complex μ) f hi ∈
      (μ.variation univ).toReal •
        closure (convexHull ℝ (balancedHull ℂ (range (toPettisWeakCompletion E ∘ f)))) := by
  rw [← balancedHull_insert_zero_of_nonempty (range_nonempty (toPettisWeakCompletion E ∘ f))]
  let D := StrongDual ℂ E
  let B : Module.Dual ℂ D →ₗ[ℂ] D →ₗ[ℂ] ℂ := .id
  let S := range (toPettisWeakCompletion E ∘ f)
  let C := closure (convexHull ℝ (balancedHull ℂ (insert 0 S)))
  let v := pettisWeakIntegral (.complex μ) f hi
  let d := (μ.variation univ).toReal
  have hB : B.Nondegenerate := LinearMap.Nondegenerate.id
  have hbip : B.flip.polar (B.polar S) = C := by
    -- Give both sides of the algebraic duality their weak topologies.
    let : TopologicalSpace (Module.Dual ℂ D) := inferInstanceAs (TopologicalSpace (WeakBilin B))
    let : TopologicalSpace D := inferInstanceAs (TopologicalSpace (WeakBilin B.flip))
    have : PolynormableSpace ℂ (Module.Dual ℂ D) := B.weakBilin_withSeminorms.toPolynormableSpace
    have : PolynormableSpace ℂ D := B.flip.weakBilin_withSeminorms.toPolynormableSpace
    have : T2Space (Module.Dual ℂ D) := (WeakBilin.isEmbedding (B := B) Function.injective_id).t2Space
    have : T2Space D := (WeakBilin.isEmbedding (LinearMap.ker_eq_bot.mp
      (LinearMap.separatingLeft_iff_ker_eq_bot.mp (LinearMap.flip_separatingLeft.mpr hB.2)))).t2Space
    rw [bipolar_eq_weakClosure_absConvexHull B hB S]
    congr 1
    refine (absConvexHull_eq_convexHull_balancedHull ℂ (s := insert 0 S)).trans ?_
    exact le_antisymm
      (convexHull_min (subset_convexHull ..) (convex_RCLike_iff_convex_real.2 (convex_convexHull ..)))
      (convexHull_min (subset_convexHull ..) ((convex_convexHull ℂ _).lift ℝ))
  have hzero : (0 : PettisWeakCompletion E) ∈ C :=
    subset_closure (subset_convexHull _ _ (subset_balancedHull _ (mem_insert _ _)))
  by_cases hz : μ.variation univ = 0
  · have hμ : μ = 0 := VectorMeasure.variation_eq_zero.mp (Measure.measure_univ_eq_zero.mp hz)
    subst μ
    have hv : v = 0 := by
      apply LinearMap.ext
      intro φ
      change (0 : ComplexMeasure X).integral (fun x ↦ φ (f x)) (ContinuousLinearMap.mul ℝ ℂ) = 0
      simp
    exact ⟨0, hzero, (smul_zero _).trans hv.symm⟩
  have hd : 0 < d := ENNReal.toReal_pos hz (measure_ne_top _ _)
  refine ⟨d⁻¹ • v, ?_, smul_inv_smul₀ hd.ne' _⟩
  change d⁻¹ • v ∈ C
  rw [← hbip]
  intro φ hφ
  change ‖d⁻¹ • μ.integral (fun x ↦ φ (f x)) (ContinuousLinearMap.mul ℝ ℂ)‖ ≤ 1
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd), inv_mul_le_iff₀ hd, mul_one]
  have h := VectorMeasure.norm_integral_le_of_norm_le_const (μ := μ)
    (B := ContinuousLinearMap.mul ℝ ℂ) (f := fun x ↦ φ (f x))
    (ae_of_all _ fun x ↦ show ‖φ (f x)‖ ≤ 1 from hφ _ ⟨x, rfl⟩)
  simpa [d, Measure.real] using h

/-- Paper: Theorem C.4.3.2(1), p. 928. The closed convex hull of the image in
the weak completion consists of the weak integrals against Radon probability measures. -/
theorem closedConvexHull_eq_pettisWeakIntegrals_probability [CompactSpace X]
    (f : X → E) (hf : Continuous f) :
    let hull := closedConvexHull ℝ (range (toPettisWeakCompletion E ∘ f))
    hull = {a | ∃ μ : Measure X, μ.Regular ∧ μ univ = 1 ∧
      ∃ hi : PettisWeaklyIntegrable (.positive μ) f,
        pettisWeakIntegral (.positive μ) f hi = a} := by
  let B : Module.Dual ℂ (StrongDual ℂ E) →ₗ[ℂ] Module.Dual ℂ (StrongDual ℂ E) := .id
  let g (φ : StrongDual ℂ E) : BoundedContinuousFunction X ℂ :=
    BoundedContinuousFunction.mkOfCompact ⟨fun x ↦ φ (f x), φ.continuous.comp hf⟩
  have hi (μ : Measure X) [IsFiniteMeasure μ] : PettisWeaklyIntegrable (.positive μ) f :=
    fun φ ↦ (g φ).integrable (μ := μ)
  let barycenter (p : ProbabilityMeasure X) : PettisWeakCompletion E :=
    pettisWeakIntegral (.positive (p : Measure X)) f (hi p)
  have hcont : Continuous barycenter := by
    apply WeakBilin.continuous_of_continuous_eval B
    intro φ
    rw [continuous_iff_continuousAt]
    intro p
    exact (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp
      (tendsto_id (x := 𝓝 p)) (g φ)
  have hconv : Convex ℝ (range barycenter) := by
    rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ a b ha hb hab
    let μ := ENNReal.ofReal a • (p : Measure X)
    let ν := ENNReal.ofReal b • (q : Measure X)
    let r : ProbabilityMeasure X := ⟨μ + ν, ⟨by simp [μ, ν, ← ENNReal.ofReal_add ha hb, hab]⟩⟩
    refine ⟨r, LinearMap.ext fun φ ↦ ?_⟩
    change ∫ x, g φ x ∂(μ + ν) =
      a • (∫ x, g φ x ∂(p : Measure X)) + b • (∫ x, g φ x ∂(q : Measure X))
    have hp : Integrable (g φ) (p : Measure X) := hi p φ
    have hq : Integrable (g φ) (q : Measure X) := hi q φ
    rw [integral_add_measure (hp.smul_measure ENNReal.ofReal_ne_top)
      (hq.smul_measure ENNReal.ofReal_ne_top)]
    simp [ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb]
  have hsubset : range (toPettisWeakCompletion E ∘ f) ⊆ range barycenter := by
    rintro _ ⟨x, rfl⟩
    exact ⟨⟨Measure.dirac x, Measure.dirac.isProbabilityMeasure⟩,
      LinearMap.ext fun φ ↦ integral_dirac (g φ) x⟩
  apply le_antisymm
  · intro a ha
    obtain ⟨p, rfl⟩ := closedConvexHull_min hsubset hconv (isCompact_range hcont).isClosed ha
    -- Use a regular representative of the probability measure with the same moments.
    obtain ⟨ν, hνreg, hνfin, hν⟩ := (p : Measure X).exists_regular_eq_of_compactSpace
    refine ⟨ν, hνreg, ?_, hi ν, LinearMap.ext fun φ ↦ ?_⟩
    · apply (ENNReal.toReal_eq_one_iff _).mp
      simpa [measureReal_def] using (hν (1 : BoundedContinuousFunction X ℝ)).symm
    · change (∫ x, g φ x ∂ν) = ∫ x, g φ x ∂(p : Measure X)
      apply Complex.ext
      · let gre := BoundedContinuousFunction.mkOfCompact
          ⟨fun x ↦ (g φ x).re, Complex.continuous_re.comp (g φ).continuous⟩
        exact (integral_re (hi ν φ)).symm.trans ((hν gre).symm.trans (integral_re (hi p φ)))
      · let gim := BoundedContinuousFunction.mkOfCompact
          ⟨fun x ↦ (g φ x).im, Complex.continuous_im.comp (g φ).continuous⟩
        exact (integral_im (hi ν φ)).symm.trans ((hν gim).symm.trans (integral_im (hi p φ)))
  · rintro _ ⟨μ, _, hμ, h, rfl⟩
    have : IsProbabilityMeasure μ := ⟨hμ⟩
    -- A separating functional would give a scalar bound violated by its own integral.
    by_contra hnot
    obtain ⟨l, r, hl, hr⟩ := RCLike.geometric_hahn_banach_closed_point (𝕜 := ℂ)
      convex_closedConvexHull isClosed_closedConvexHull hnot
    obtain ⟨φ, rfl⟩ := B.dualEmbedding_surjective l
    have hle : ∀ x, (φ (f x)).re ≤ r := fun x ↦
      (hl _ (subset_closedConvexHull (mem_range_self x))).le
    have hφi : Integrable (fun x ↦ φ (f x)) μ := h φ
    have hb := integral_mono hφi.re (integrable_const r) hle
    rw [integral_re hφi, integral_const, probReal_univ, one_smul] at hb
    change r < RCLike.re (∫ x, φ (f x) ∂μ) at hr
    exact hr.not_ge hb

/-- Paper: Theorem C.4.3.2(1), p. 928. The closed convex hull of the
image in the weak completion is compact. -/
theorem isCompact_closedConvexHull_weakCompletion_range [CompactSpace X]
    (f : X → E) (hf : Continuous f) :
    IsCompact (closedConvexHull ℝ (range (toPettisWeakCompletion E ∘ f))) := by
  let : UniformSpace (PettisWeakCompletion E) :=
    IsTopologicalAddGroup.rightUniformSpace (PettisWeakCompletion E)
  let : IsUniformAddGroup (PettisWeakCompletion E) := isUniformAddGroup_of_addCommGroup
  -- The algebraic dual is a closed subspace of the complete product of scalar spaces.
  let eval : PettisWeakCompletion E →+ (StrongDual ℂ E → ℂ) :=
    (LinearMap.ltoFun ℂ (StrongDual ℂ E) ℂ ℂ).toAddMonoidHom
  have hev : IsUniformInducing eval := AddMonoidHom.isUniformInducing_of_isInducing ⟨rfl⟩
  let : CompleteSpace (PettisWeakCompletion E) :=
    hev.completeSpace (LinearMap.isClosed_range_coe _ _ _).isComplete
  let : ContinuousSMul ℝ (PettisWeakCompletion E) := IsScalarTower.continuousSMul ℂ
  have hCompact := isCompact_range (continuous_toPettisWeakCompletion.comp hf)
  rw [closedConvexHull_eq_closure_convexHull]
  exact hCompact.totallyBounded.convexHull.closure.isCompact_of_isClosed isClosed_closure

omit [IsTopologicalAddGroup E] [ContinuousSMul ℂ E] [PolynormableSpace ℂ E] [T2Space E] in
/-- On a compact parameter space, points of the closed convex hull of the evaluations
and zero have the same scalar moments as a regular subprobability measure. -/
private theorem exists_pettis_subprobability_of_mem_hull {Y : Type*}
    [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (g : Y → E) (hg : Continuous g) {a : PettisWeakCompletion E}
    (ha : a ∈ closure (convexHull ℝ (insert 0 (range (toPettisWeakCompletion E ∘ g))))) :
    ∃ ν : Measure Y, ν.Regular ∧ ν univ ≤ 1 ∧ ∀ φ : StrongDual ℂ E,
      (show Module.Dual ℂ (StrongDual ℂ E) from a) φ = ∫ y, φ (g y) ∂ν := by
  let t (φ : StrongDual ℂ E) := BoundedContinuousFunction.mkOfCompact
    (⟨fun y ↦ φ (g y), φ.continuous.comp hg⟩ : C(Y, ℂ))
  let M := {p : FiniteMeasure Y | p.mass ≤ 1}
  let moments (p : FiniteMeasure Y) (φ : StrongDual ℂ E) := ∫ y, t φ y ∂(p : Measure Y)
  have hm : Continuous moments := by
    apply continuous_pi
    intro φ
    rw [continuous_iff_continuousAt]
    intro p
    exact (FiniteMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp
      (tendsto_id (x := 𝓝 p)) (t φ)
  have hcompact : IsCompact (moments '' M) :=
    (isCompact_setOfPred_finiteMeasure_le_of_compactSpace Y 1).image hm
  have hconv : Convex ℝ (moments '' M) := by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ b c hb hc hbc
    let m := ENNReal.ofReal b • (p : Measure Y)
    let n := ENNReal.ofReal c • (q : Measure Y)
    let r : FiniteMeasure Y := ⟨m + n, ⟨by
      simp only [m, n, add_apply, smul_apply, smul_eq_mul]
      finiteness⟩⟩
    refine ⟨r, ?_, ?_⟩
    · change r.mass ≤ 1
      rw [← ENNReal.coe_le_coe, FiniteMeasure.ennreal_mass]
      change (m + n) univ ≤ 1
      simp only [m, n, add_apply, smul_apply, smul_eq_mul,
        ← FiniteMeasure.ennreal_mass]
      calc
        _ ≤ ENNReal.ofReal b * 1 + ENNReal.ofReal c * 1 := by
          gcongr
          · exact_mod_cast (show p.mass ≤ 1 from hp)
          · exact_mod_cast (show q.mass ≤ 1 from hq)
        _ = 1 := by simp [← ENNReal.ofReal_add hb hc, hbc]
    · funext φ
      change ∫ y, t φ y ∂(m + n) = b • moments p φ + c • moments q φ
      rw [integral_add_measure (((t φ).integrable (μ := (p : Measure Y))).smul_measure
        ENNReal.ofReal_ne_top) (((t φ).integrable (μ := (q : Measure Y))).smul_measure
        ENNReal.ofReal_ne_top)]
      simp [moments, ENNReal.toReal_ofReal hb, ENNReal.toReal_ofReal hc]
  let ev : PettisWeakCompletion E →ₗ[ℝ] (StrongDual ℂ E → ℂ) :=
    (LinearMap.ltoFun ℂ (StrongDual ℂ E) ℂ ℂ).restrictScalars ℝ
  have hev : Continuous ev := continuous_induced_dom
  have hsub : insert 0 (range (toPettisWeakCompletion E ∘ g)) ⊆ ev ⁻¹' (moments '' M) := by
    rintro z (rfl | ⟨y, rfl⟩)
    · refine ⟨0, by simp [M], funext fun φ ↦ ?_⟩
      exact integral_zero_measure _
    · let p : FiniteMeasure Y := ⟨Measure.dirac y, inferInstance⟩
      refine ⟨p, ?_, funext fun φ ↦ integral_dirac (t φ) y⟩
      change (Measure.dirac y univ).toNNReal ≤ 1
      simp
  obtain ⟨p, hp, heq⟩ := closure_minimal (convexHull_min hsub (hconv.linear_preimage ev))
    (hcompact.isClosed.preimage hev) ha
  -- Regularization preserves the mass and the real and imaginary parts of each moment.
  obtain ⟨ν, hνreg, hνfin, hν⟩ := Measure.exists_regular_eq_of_compactSpace (p : Measure Y)
  refine ⟨ν, hνreg, ?_, fun φ ↦ ?_⟩
  · have hmass : (p : Measure Y) univ = ν univ := by
      apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
      simpa [measureReal_def] using hν (1 : BoundedContinuousFunction Y ℝ)
    rw [← hmass, ← FiniteMeasure.ennreal_mass]
    exact_mod_cast (show p.mass ≤ 1 from hp)
  · calc
      _ = ∫ y, t φ y ∂(p : Measure Y) := (congrFun heq φ).symm
      _ = ∫ y, t φ y ∂ν := by
        have hpint := (t φ).integrable (μ := (p : Measure Y))
        have hνint := (t φ).integrable (μ := ν)
        apply Complex.ext
        · let u := BoundedContinuousFunction.mkOfCompact
            ⟨fun y ↦ (t φ y).re, Complex.continuous_re.comp (t φ).continuous⟩
          exact (integral_re hpint).symm.trans ((hν u).trans (integral_re hνint))
        · let u := BoundedContinuousFunction.mkOfCompact
            ⟨fun y ↦ (t φ y).im, Complex.continuous_im.comp (t φ).continuous⟩
          exact (integral_im hpint).symm.trans ((hν u).trans (integral_im hνint))

/-- Paper: Theorem C.4.3.2(2), p. 928. The closed absolutely convex hull of the
image in the weak completion consists of the weak integrals against complex
Radon measures of total variation at most one when the domain is nonempty. -/
theorem closedAbsConvexHull_eq_pettisWeakIntegrals_unitBall [CompactSpace X] [Nonempty X]
    (f : X → E) (hf : Continuous f) :
    let hull := closure (convexHull ℝ (balancedHull ℂ (range (toPettisWeakCompletion E ∘ f))))
    hull = {a | ∃ μ : ComplexMeasure X, μ.variation.Regular ∧ μ.variation univ ≤ 1 ∧
      ∃ hi : PettisWeaklyIntegrable (.complex μ) f,
        pettisWeakIntegral (.complex μ) f hi = a} := by
  rw [← balancedHull_insert_zero_of_nonempty (range_nonempty (toPettisWeakCompletion E ∘ f))]
  apply Subset.antisymm
  · intro a ha
    -- Realize every balanced generator using a point of the closed complex unit disk.
    let D := Metric.closedBall (0 : ℂ) 1
    let Y := X × D
    let : CompactSpace D := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    let q : Y → X := Prod.fst
    let w : Y → ℂ := fun y ↦ y.2.val
    have hq : Continuous q := continuous_fst
    have hw : Continuous w := continuous_subtype_val.comp continuous_snd
    have hw1 (y : Y) : ‖w y‖ ≤ 1 := by
      simpa only [D, Metric.mem_closedBall, dist_zero_right] using y.2.property
    let g (y : Y) := w y • f (q y)
    have hg : Continuous g := hw.smul (hf.comp hq)
    have hsub : balancedHull ℂ (insert 0 (range (toPettisWeakCompletion E ∘ f))) ⊆
        insert 0 (range (toPettisWeakCompletion E ∘ g)) := by
      intro v hv
      obtain ⟨c, hc, u, hu, rfl⟩ := mem_balancedHull_iff.mp hv
      rcases hu with rfl | ⟨x, rfl⟩
      · simp
      · refine mem_insert_of_mem _ ⟨(x, ⟨c, by simpa [D] using hc⟩), ?_⟩
        exact (toPettisWeakCompletion E).map_smul _ _
    let : MeasurableSpace Y := borel Y
    let : BorelSpace Y := ⟨rfl⟩
    obtain ⟨ν, hνreg, hνmass, hm⟩ := exists_pettis_subprobability_of_mem_hull g hg
      (closure_mono (convexHull_mono hsub) ha)
    have : IsFiniteMeasure ν := ⟨hνmass.trans_lt (by simp)⟩
    -- Weight the subprobability by its disk coordinate and project back to X.
    have hwi : Integrable w ν := hw.integrable_of_hasCompactSupport (.of_compactSpace _)
    let η := ν.withDensityᵥ w
    let μ := η.map q
    have hvar : η.variation ≤ ν := by
      rw [show η.variation = _ from Measure.variation_withDensityᵥ hwi]
      refine (withDensity_mono (g := 1) (ae_of_all _ fun y ↦ ?_)).trans_eq withDensity_one
      change (↑‖w y‖₊ : ℝ≥0∞) ≤ 1
      exact_mod_cast (show ‖w y‖₊ ≤ 1 from hw1 y)
    have hdom : μ.variation ≤ ν.map q :=
      VectorMeasure.variation_map_le.trans (Measure.map_mono hvar hq.measurable)
    have : (ν.map q).InnerRegular := Measure.InnerRegular.map_of_continuous hq
    have : IsFiniteMeasure η.variation := isFiniteMeasure_of_le ν hvar
    have : IsFiniteMeasure μ.variation := isFiniteMeasure_of_le (ν.map q) hdom
    have hi : PettisWeaklyIntegrable (.complex μ) f := fun φ ↦
      show Integrable (fun x ↦ φ (f x)) μ.variation from
        (φ.continuous.comp hf).integrable_of_hasCompactSupport (.of_compactSpace _)
    refine ⟨μ, regular_of_le_finite_regular _ _ hdom,
      (hdom univ).trans (by simpa [Measure.map_apply hq.measurable] using hνmass), hi, ?_⟩
    apply LinearMap.ext
    intro φ
    let t := BoundedContinuousFunction.mkOfCompact
      (⟨fun x ↦ φ (f x), φ.continuous.comp hf⟩ : C(X, ℂ))
    have ht := t.continuous.comp hq
    change μ.integral t (ContinuousLinearMap.mul ℝ ℂ) = _
    rw [hm φ, VectorMeasure.integral_map hq.measurable t.continuous.aestronglyMeasurable
      (show η.Integrable (t ∘ q) from ht.integrable_of_hasCompactSupport (.of_compactSpace _))]
    change (ν.withDensityᵥ w).integral (t ∘ q) (ContinuousLinearMap.mul ℝ ℂ) = _
    rw [integral_withDensityᵥ_mul hwi ht.stronglyMeasurable (norm_nonneg t)
      (fun y ↦ t.norm_coe_le_norm (q y))]
    apply integral_congr_ae
    exact ae_of_all _ fun y ↦ by simp [g, t, mul_comm, smul_eq_mul]
  · rintro a ⟨μ, hreg, hmass, hi, rfl⟩
    have : IsFiniteMeasure μ.variation := ⟨hmass.trans_lt (by simp)⟩
    obtain ⟨u, hu, heq⟩ := pettisWeakIntegral_mem_smul_closedAbsConvexHull μ f hf hi
    rw [← heq, balancedHull_insert_zero_of_nonempty (range_nonempty (toPettisWeakCompletion E ∘ f))]
    have : ContinuousSMul ℝ (PettisWeakCompletion E) := IsScalarTower.continuousSMul ℂ
    refine (convex_convexHull ℝ _).closure.smul_mem_of_zero_mem ?_ hu ?_
    · exact subset_closure (subset_convexHull _ _
        ((balancedHull.balanced _).zero_mem ((range_nonempty _).mono (subset_balancedHull ℂ))))
    · exact ⟨ENNReal.toReal_nonneg, by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hmass⟩

/-- Paper: Theorem C.4.3.2(2), p. 928. On an empty compact space the image of the
variation unit ball under integration is the singleton consisting of zero. -/
theorem pettisWeakIntegrals_unitBall_eq_singleton_of_isEmpty [CompactSpace X] [IsEmpty X]
    (f : X → E) (hf : Continuous f) :
    {a | ∃ μ : ComplexMeasure X, μ.variation.Regular ∧ μ.variation univ ≤ 1 ∧
      ∃ hi : PettisWeaklyIntegrable (.complex μ) f, pettisWeakIntegral (.complex μ) f hi = a} =
      {0} := by
  ext a
  simp only [mem_ofPred_eq, mem_singleton_iff]
  constructor
  · rintro ⟨μ, hreg, hmass, hi, rfl⟩
    have : IsFiniteMeasure μ.variation := ⟨hmass.trans_lt (by simp)⟩
    exact pettisWeakIntegral_eq_zero_of_isEmpty μ f hf hi
  · rintro rfl
    have hi : PettisWeaklyIntegrable (.complex (0 : ComplexMeasure X)) f := fun φ ↦ by
      change Integrable (fun x ↦ φ (f x)) ((0 : ComplexMeasure X).variation)
      rw [VectorMeasure.variation_zero]
      exact integrable_zero_measure
    have hvar : (0 : ComplexMeasure X).variation = 0 := VectorMeasure.variation_zero
    have hreg : (0 : ComplexMeasure X).variation.Regular := hvar ▸ inferInstanceAs
      ((0 : Measure X).Regular)
    have : IsFiniteMeasure (0 : ComplexMeasure X).variation := hvar ▸ inferInstanceAs
      (IsFiniteMeasure (0 : Measure X))
    exact ⟨0, hreg, by simp [hvar], hi, pettisWeakIntegral_eq_zero_of_isEmpty 0 f hf hi⟩

set_option linter.unusedSectionVars false in
/-- Paper: Theorem C.4.3.2(2), p. 928. The closed absolutely convex hull of the
nonempty image in the weak completion is compact. -/
theorem isCompact_closedAbsConvexHull_weakCompletion_range [CompactSpace X] [Nonempty X]
    (f : X → E) (hf : Continuous f) :
    IsCompact (closure (convexHull ℝ
      (balancedHull ℂ (range (toPettisWeakCompletion E ∘ f))))) := by
  rw [← balancedHull_insert_zero_of_nonempty (range_nonempty (toPettisWeakCompletion E ∘ f))]
  let K := Metric.closedBall (0 : ℂ) 1 • insert 0 (range f)
  have hK : IsCompact K := (isCompact_closedBall _ _).smul_set ((isCompact_range hf).insert 0)
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let : MeasurableSpace K := borel K
  let : BorelSpace K := ⟨rfl⟩
  have hrange : range (toPettisWeakCompletion E ∘ (Subtype.val : K → E)) =
      balancedHull ℂ (insert 0 (range (toPettisWeakCompletion E ∘ f))) := by
    rw [range_comp, Subtype.range_coe]
    change (toPettisWeakCompletion E) '' image2 (· • ·) _ _ = _
    rw [image_image2_distrib_right (f' := (· • ·))
      (fun c x ↦ (toPettisWeakCompletion E).map_smul c x),
      image_insert_eq, (toPettisWeakCompletion E).map_zero, ← range_comp]
    ext z
    rw [mem_balancedHull_iff (𝕜 := ℂ) (E := PettisWeakCompletion E)]
    simp only [image2_smul, Set.mem_smul, Metric.mem_closedBall, dist_zero_right, mem_smul_set]
  let : ContinuousSMul ℝ (PettisWeakCompletion E) := IsScalarTower.continuousSMul ℂ
  rw [← hrange, ← closedConvexHull_eq_closure_convexHull]
  exact isCompact_closedConvexHull_weakCompletion_range Subtype.val continuous_subtype_val

/-- Paper: Theorem C.4.3.2(2), p. 928. Vague convergence of Radon
measures on a compact space gives pointwise convergence of their weak integrals. -/
theorem tendsto_pettisWeakIntegral_of_vague [CompactSpace X] {ι : Type*}
    {l : Filter ι} (μ : ι → PettisMeasure X) (ν : PettisMeasure X)
    (hμ : ∀ i, (μ i).variation.Regular) [ν.variation.Regular]
    (f : X → E) (hf : Continuous f)
    (hv : ∀ g : C(X, ℂ), Tendsto (fun i ↦ (μ i).scalarIntegral g) l
      (𝓝 (ν.scalarIntegral g))) :
    ∃ hi : ∀ i, PettisWeaklyIntegrable (μ i) f,
      ∃ hj : PettisWeaklyIntegrable ν f,
        Tendsto (fun i ↦ pettisWeakIntegral (μ i) f (hi i)) l
          (𝓝 (pettisWeakIntegral ν f hj)) := by
  have h (m : PettisMeasure X) [m.variation.Regular] : PettisWeaklyIntegrable m f :=
    fun φ ↦ (φ.continuous.comp hf).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hi (i : ι) : PettisWeaklyIntegrable (μ i) f := by
    let := hμ i
    exact h (μ i)
  exact ⟨hi, h ν, (PettisWeakCompletion.tendsto_iff E).2
    fun φ ↦ hv ⟨_, φ.continuous.comp hf⟩⟩

/-- Each continuous scalar coordinate on a compact domain inherits an integrable
majorant from the densities. -/
private theorem tendsto_pettisWeakIntegral_of_density_bound [CompactSpace X]
    (ν : Measure X) (f : X → E) (hf : Continuous f)
    (d : ℕ → X → ℂ) (h : X → ℂ) (H : X → ℝ) (hd : ∀ n, AEMeasurable (d n) ν)
    (hlim : ∀ᵐ x ∂ν, Tendsto (fun n ↦ d n x) atTop (𝓝 (h x)))
    (hbound : ∀ n, ∀ᵐ x ∂ν, ‖d n x‖ ≤ H x) (hi : Integrable H ν) :
    ∃ hn : ∀ n, PettisWeaklyIntegrable (.positive ν) (fun x ↦ d n x • f x),
      ∃ hg : PettisWeaklyIntegrable (.positive ν) (fun x ↦ h x • f x),
        Tendsto (fun n ↦ pettisWeakIntegral (.positive ν) (fun x ↦ d n x • f x) (hn n))
          atTop (𝓝 (pettisWeakIntegral (.positive ν) (fun x ↦ h x • f x) hg)) := by
  have htest (φ : StrongDual ℂ E) :
      (∀ n, Integrable (fun x ↦ d n x * φ (f x)) ν) ∧
        Integrable (fun x ↦ h x * φ (f x)) ν ∧
        Tendsto (fun n ↦ ∫ x, d n x * φ (f x) ∂ν) atTop
          (𝓝 (∫ x, h x * φ (f x) ∂ν)) := by
    let q := BoundedContinuousFunction.mkOfCompact
      (⟨fun x ↦ φ (f x), φ.continuous.comp hf⟩ : C(X, ℂ))
    have hm (n : ℕ) : AEStronglyMeasurable (fun x ↦ d n x * φ (f x)) ν :=
      (hd n).aestronglyMeasurable.mul q.continuous.aestronglyMeasurable
    have hb (n : ℕ) : ∀ᵐ x ∂ν, ‖d n x * φ (f x)‖ ≤ ‖q‖ * H x := by
      filter_upwards [hbound n] with x hx
      rw [norm_mul]
      exact (mul_le_mul hx (q.norm_coe_le_norm x) (norm_nonneg _) ((norm_nonneg _).trans hx)).trans_eq
        (mul_comm _ _)
    have hl : ∀ᵐ x ∂ν, Tendsto (fun n ↦ d n x * φ (f x)) atTop
        (𝓝 (h x * φ (f x))) := hlim.mono fun x hx ↦ hx.mul_const _
    have hmajor := hi.const_mul ‖q‖
    exact ⟨fun n ↦ hmajor.mono' (hm n) (hb n),
      ⟨aestronglyMeasurable_of_tendsto_ae atTop hm hl,
        hasFiniteIntegral_of_dominated_convergence hmajor.2 hb hl⟩,
      tendsto_integral_of_dominated_convergence _ hm hmajor hb hl⟩
  have hn (n : ℕ) : PettisWeaklyIntegrable (.positive ν) (fun x ↦ d n x • f x) := fun φ ↦ by
    change Integrable (fun x ↦ φ (d n x • f x)) ν
    simpa only [map_smul, smul_eq_mul] using (htest φ).1 n
  have hg : PettisWeaklyIntegrable (.positive ν) (fun x ↦ h x • f x) := fun φ ↦ by
    change Integrable (fun x ↦ φ (h x • f x)) ν
    simpa only [map_smul, smul_eq_mul] using (htest φ).2.1
  refine ⟨hn, hg, (PettisWeakCompletion.tendsto_iff E).2 fun φ ↦ ?_⟩
  change Tendsto (fun n ↦ ∫ x, φ (d n x • f x) ∂ν) atTop
    (𝓝 (∫ x, φ (h x • f x) ∂ν))
  simpa only [map_smul, smul_eq_mul] using (htest φ).2.2

/-- Paper: Remark C.4.3.3, p. 929. Increasing nonnegative densities with an integrable
limit give pointwise convergence of the weighted barycentres in the weak completion.
Continuous scalar tests give vague convergence of the measures.
Deviation: The pointwise increase and limit may be taken off a common null set. -/
theorem tendsto_pettisWeakIntegral_of_monotone_density [CompactSpace X]
    (ν : Measure X) [IsFiniteMeasure ν] [ν.Regular] (f : X → E) (hf : Continuous f)
    (d : ℕ → X → ℝ) (h : X → ℝ) (hd : ∀ n, AEMeasurable (d n) ν)
    (hinc : ∀ᵐ x ∂ν, (∀ n, 0 ≤ d n x) ∧ Monotone (fun n ↦ d n x) ∧
      Tendsto (fun n ↦ d n x) atTop (𝓝 (h x))) (hi : Integrable h ν) :
    let F := fun n x ↦ (d n x : ℂ) • f x
    let G := fun x ↦ (h x : ℂ) • f x
    ∃ hn : ∀ n, PettisWeaklyIntegrable (.positive ν) (F n),
      ∃ hg : PettisWeaklyIntegrable (.positive ν) G,
        Tendsto (fun n ↦ pettisWeakIntegral (.positive ν) (F n) (hn n)) atTop
          (𝓝 (pettisWeakIntegral (.positive ν) G hg)) := by
  apply tendsto_pettisWeakIntegral_of_density_bound ν f hf
    (fun n x ↦ (d n x : ℂ)) (fun x ↦ (h x : ℂ)) h
  · exact fun n ↦ Complex.continuous_ofReal.measurable.comp_aemeasurable (hd n)
  · exact hinc.mono fun x hx ↦ Complex.continuous_ofReal.continuousAt.tendsto.comp hx.2.2
  · intro n
    filter_upwards [hinc] with x hx
    rw [Complex.norm_real, Real.norm_of_nonneg (hx.1 n)]
    exact ge_of_tendsto hx.2.2 (eventually_atTop.2 ⟨n, fun m hm ↦ hx.2.1 hm⟩)
  · exact hi

/-- Paper: Remark C.4.3.3, p. 929. Almost everywhere convergence of complex densities
with a common integrable majorant gives convergence of the weighted weak integrals.
Taking continuous scalar tests gives vague convergence. -/
theorem tendsto_pettisWeakIntegral_of_dominated_density [CompactSpace X]
    (ν : Measure X) [IsFiniteMeasure ν] [ν.Regular] (f : X → E) (hf : Continuous f)
    (d : ℕ → X → ℂ) (h : X → ℂ) (H : X → ℝ) (hd : ∀ n, AEMeasurable (d n) ν)
    (hlim : ∀ᵐ x ∂ν, Tendsto (fun n ↦ d n x) atTop (𝓝 (h x)))
    (hbound : ∀ n, ∀ᵐ x ∂ν, ‖d n x‖ ≤ H x) (hi : Integrable H ν) :
    let F := fun n x ↦ d n x • f x
    let G := fun x ↦ h x • f x
    ∃ hn : ∀ n, PettisWeaklyIntegrable (.positive ν) (F n),
      ∃ hg : PettisWeaklyIntegrable (.positive ν) G,
        Tendsto (fun n ↦ pettisWeakIntegral (.positive ν) (F n) (hn n)) atTop
          (𝓝 (pettisWeakIntegral (.positive ν) G hg)) := by
  exact tendsto_pettisWeakIntegral_of_density_bound ν f hf d h H hd hlim hbound hi

section Nets

omit [PolynormableSpace ℂ E] [T2Space E] in
/-- Paper: Remark C.4.3.4, p. 929. The range of every Cauchy sequence in a topological
complex vector space is bounded in the sense of von Neumann. -/
theorem isVonNBounded_range_of_cauchySeq (u : ℕ → E) :
    letI := IsTopologicalAddGroup.rightUniformSpace E
    CauchySeq u → Bornology.IsVonNBounded ℂ (range u) := by
  let := IsTopologicalAddGroup.rightUniformSpace E
  let := isUniformAddGroup_of_addCommGroup (G := E)
  exact fun hu ↦ hu.totallyBounded_range.isVonNBounded ℂ

/-- Paper: Remark C.4.3.4, p. 929. The reciprocal net on the positive reals converges to
zero and has unbounded range. Its tail starting at one is bounded. -/
theorem reciprocal_net_tendsto_unbounded :
    let z := fun a : Set.Ioi (0 : ℝ) ↦ ((a.val : ℂ)⁻¹)
    Tendsto z atTop (𝓝 0) ∧ ¬ Bornology.IsBounded (range z) ∧
      Bornology.IsBounded (z '' {a | 1 ≤ a.val}) := by
  intro z
  have hz (a : Ioi (0 : ℝ)) : ‖z a‖ = a.val⁻¹ := by
    change ‖((a.val : ℂ)⁻¹)‖ = _
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg a.property.le]
  refine ⟨?_, ?_, ?_⟩
  · have hcoe : Tendsto (Subtype.val : Ioi (0 : ℝ) → ℝ) atTop atTop := by
      refine tendsto_atTop.2 fun b ↦ eventually_atTop.2
        ⟨⟨max 1 b, zero_lt_one.trans_le (le_max_left _ _)⟩, fun a ha ↦ ?_⟩
      exact (le_max_right 1 b).trans ha
    simpa only [z, Function.comp_def, Complex.ofReal_inv, Complex.ofReal_zero] using
      (tendsto_inv_atTop_zero.comp hcoe).ofReal
  · intro hbounded
    obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hbounded
    let t := max R 0 + 1
    have ht : 0 < t := (le_max_right R 0).trans_lt (lt_add_one _)
    let a : Ioi (0 : ℝ) := ⟨t⁻¹, inv_pos.mpr ht⟩
    have h := hR (z a) (mem_range_self a)
    rw [hz] at h
    change (t⁻¹)⁻¹ ≤ R at h
    rw [inv_inv] at h
    exact (not_lt_of_ge h) ((le_max_left R 0).trans_lt (lt_add_one _))
  · refine isBounded_iff_forall_norm_le.mpr ⟨1, ?_⟩
    rintro _ ⟨a, ha, rfl⟩
    rw [hz]
    exact inv_le_one_of_one_le₀ ha

/-- Paper: Remark C.4.3.4, p. 929. In an infinite-dimensional metrizable nuclear space,
order the nonzero points of the first basic neighbourhood by the largest index of a
neighbourhood containing them. The resulting net converges to zero and has no bounded tail. -/
theorem nuclear_neighbourhood_net_no_bounded_tail [TopologicalSpace.MetrizableSpace E]
    (hE : IsNuclearTVS.{0} E) (hdim : ¬ FiniteDimensional ℂ E)
    (U : ℕ → Set E) (hU : (𝓝 (0 : E)).HasBasis (fun _ : ℕ ↦ True) U)
    (hdec : Antitone U) (hconv : ∀ n, Convex ℝ (U n)) :
    let J := {x : E // x ∈ U 0 ∧ x ≠ 0}
    let rank := fun j : J ↦ sSup {n : ℕ | j.val ∈ U n}
    letI : Preorder J := Preorder.lift rank
    Nonempty J ∧ IsDirectedOrder J ∧ Tendsto (Subtype.val : J → E) atTop (𝓝 0) ∧
      ∀ j : J, ¬ Bornology.IsVonNBounded ℂ (Subtype.val '' Ici j) := by
  intro J rank
  let : Preorder J := Preorder.lift rank
  let : UniformSpace E := IsTopologicalAddGroup.rightUniformSpace E
  let : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
  have hmem (n : ℕ) : U n ∈ 𝓝 (0 : E) := hU.mem_iff.mpr ⟨n, trivial, Subset.rfl⟩
  have hex (n : ℕ) : ∃ j : J, j.val ∈ U n := by
    by_contra! h
    have hsub : U n ⊆ {0} := by
      intro x hx
      by_contra hne
      exact h ⟨x, hdec (Nat.zero_le n) hx, hne⟩ hx
    exact hdim (FiniteDimensional.of_totallyBounded_nhds_zero ℂ (hmem n)
      ((finite_singleton (0 : E)).totallyBounded.subset hsub))
  have hrank (j : J) (n : ℕ) : j.val ∈ U n ↔ n ≤ rank j := by
    have hopen : ({j.val}ᶜ : Set E) ∈ 𝓝 (0 : E) :=
      isOpen_compl_singleton.mem_nhds (by simpa using j.property.2.symm)
    obtain ⟨k, -, hk⟩ := hU.mem_iff.mp hopen
    have hb : BddAbove {m : ℕ | j.val ∈ U m} := by
      refine ⟨k, fun m hm ↦ le_of_lt (lt_of_not_ge fun hkm ↦ ?_)⟩
      exact (hk (hdec hkm hm)) (mem_singleton _)
    have hr : j.val ∈ U (rank j) := Nat.sSup_mem ⟨0, j.property.1⟩ hb
    exact ⟨le_csSup hb, fun hn ↦ hdec hn hr⟩
  obtain ⟨j₀, -⟩ := hex 0
  have : Nonempty J := ⟨j₀⟩
  have : IsDirectedOrder J := ⟨fun j k ↦ by
    rcases le_total (rank j) (rank k) with h | h
    · exact ⟨k, h, le_rfl⟩
    · exact ⟨j, le_rfl, h⟩⟩
  refine ⟨inferInstance, inferInstance, ?_, ?_⟩
  · apply hU.tendsto_right_iff.mpr
    intro n _
    obtain ⟨j, hj⟩ := hex n
    exact eventually_atTop.2 ⟨j, fun k hk ↦ (hrank k n).mpr ((hrank j n).mp hj |>.trans hk)⟩
  · intro j htail
    have hsub : U (rank j) ⊆ insert 0 ((Subtype.val : J → E) '' Ici j) := by
      intro x hx
      by_cases hzero : x = 0
      · exact mem_insert_iff.mpr (Or.inl hzero)
      · let k : J := ⟨x, hdec (Nat.zero_le _) hx, hzero⟩
        exact mem_insert_of_mem _ ⟨k, (hrank k (rank j)).mp hx, rfl⟩
    have hb := (htail.insert 0).subset hsub
    exact hdim (FiniteDimensional.of_totallyBounded_nhds_zero ℂ (hmem (rank j))
      ((isPrecompactInCompletion_iff_totallyBounded _).mp
        (isPrecompactInCompletion_of_isNuclearTVS E hE hb)))

open scoped UniformConvergenceCLM in
/-- Paper: Remark C.4.3.4, p. 929. On any infinite-dimensional Hilbert space there is a
strong-operator Cauchy net indexed by finite-dimensional subspaces, with no limit and
no bounded tail. -/
theorem exists_strongOperator_cauchy_net_no_limit {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (hdim : ¬ FiniteDimensional ℂ H) :
    let I := {V : Submodule ℂ H // FiniteDimensional ℂ V}
    ∃ A : I → (H →Lₚₜ[ℂ] H), Cauchy (Filter.map A atTop) ∧
      (¬ ∃ T, Tendsto A atTop (𝓝 T)) ∧
      ∀ i, ¬ Bornology.IsVonNBounded ℂ (A '' Ici i) := by
  classical
  intro I
  have : Nonempty I := ⟨⟨⊥, inferInstance⟩⟩
  have : IsDirectedOrder I := ⟨fun i j ↦ by
    have := i.property
    have := j.property
    refine ⟨⟨i.val ⊔ j.val, inferInstance⟩, ?_, ?_⟩
    · exact le_sup_left (a := i.val) (b := j.val)
    · exact le_sup_right (a := i.val) (b := j.val)⟩
  -- Prescribe values on a countably infinite part of a Hamel basis.
  let ι := Module.Free.ChooseBasisIndex ℂ H
  let b := Module.Free.chooseBasis ℂ H
  have : Infinite ι := by
    rcases finite_or_infinite ι with h | h
    · exact (hdim b.finiteDimensional_of_finite).elim
    · exact h
  let e := Infinite.natEmbedding ι
  let values : ι → ℂ :=
    Function.extend e (fun n ↦ (n : ℂ) * (‖b (e n)‖ : ℂ)) (fun _ ↦ 0)
  let φ : H →ₗ[ℂ] ℂ := b.constr ℂ values
  have hφ : ¬ Continuous φ := by
    intro hcont
    let L : H →L[ℂ] ℂ := ⟨φ, hcont⟩
    obtain ⟨n, hn⟩ := exists_nat_gt ‖L‖
    have hval : φ (b (e n)) = (n : ℂ) * (‖b (e n)‖ : ℂ) := by
      change b.constr ℂ values (b (e n)) = _
      rw [b.constr_basis]
      exact e.injective.extend_apply _ _ _
    have hb := L.le_opNorm (b (e n))
    change ‖φ (b (e n))‖ ≤ ‖L‖ * ‖b (e n)‖ at hb
    rw [hval, norm_mul, Complex.norm_natCast, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg _)] at hb
    exact (not_le_of_gt hn) (le_of_mul_le_mul_right hb (norm_pos_iff.mpr (b.ne_zero _)))
  let w := b (e 0)
  have hw : 0 < ‖w‖ := norm_pos_iff.mpr (b.ne_zero _)
  -- Extend each finite-dimensional restriction by composing with orthogonal projection.
  let A (i : I) : H →Lₚₜ[ℂ] H := by
    have := i.property
    let L := φ.comp i.val.subtype
    let Li : i.val →L[ℂ] ℂ := ⟨L, L.continuous_of_finiteDimensional⟩
    exact (Li.comp i.val.orthogonalProjectionOnto).smulRight w
  have hpoint (x : H) : Tendsto (fun i ↦ A i x) atTop (𝓝 (φ x • w)) := by
    let i : I := ⟨ℂ ∙ x, inferInstance⟩
    refine tendsto_atTop_of_eventually_const (i₀ := i) fun j hj ↦ ?_
    have := j.property
    have hx : x ∈ j.val := hj (Submodule.mem_span_singleton_self x)
    have hp : (j.val.orthogonalProjectionOnto x : H) = x :=
      congrArg Subtype.val (j.val.orthogonalProjectionOnto_mem_subspace_eq_self ⟨x, hx⟩)
    change φ (j.val.orthogonalProjectionOnto x : H) • w = φ x • w
    rw [hp]
  have hc : Cauchy (Filter.map A atTop) := by
    apply (PointwiseConvergenceCLM.isUniformEmbedding_coeFn
      (RingHom.id ℂ) H H).isUniformInducing.cauchy_map_iff.mp
    rw [Filter.map_map]
    exact (tendsto_pi_nhds.mpr hpoint).cauchy_map
  have hnolimit : ¬ ∃ T, Tendsto A atTop (𝓝 T) := by
    rintro ⟨T, hT⟩
    have hTx (x : H) : T x = φ x • w := tendsto_nhds_unique
      (PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.mp hT x) (hpoint x)
    let L : H →L[ℂ] H := T
    have hb (x : H) : ‖φ x‖ ≤ (‖L‖ / ‖w‖) * ‖x‖ := by
      have h := L.le_opNorm x
      change ‖T x‖ ≤ ‖L‖ * ‖x‖ at h
      rw [hTx, norm_smul] at h
      rw [div_mul_eq_mul_div]
      exact (le_div_iff₀ hw).mpr h
    exact hφ (φ.mkContinuous _ hb).continuous
  refine ⟨A, hc, hnolimit, fun i hbounded ↦ ?_⟩
  have hcomplete := (hilbert_pointwiseOperators_quasiComplete H).quasiComplete
    hbounded.closure isClosed_closure
  have hmem : Filter.map A atTop ≤ 𝓟 (closure (A '' Ici i)) := by
    rw [le_principal_iff, mem_map]
    exact eventually_atTop.2 ⟨i, fun j hj ↦ subset_closure (mem_image_of_mem A hj)⟩
  obtain ⟨T, -, hT⟩ := hcomplete _ hc hmem
  exact hnolimit ⟨T, hT⟩

end Nets

/-- Paper: (C.4.3.3), p. 931. On a nonempty domain, the weak integral of a continuous
compactly supported function lies in the closed absolutely convex hull of its image
scaled by the total variation on its support. -/
theorem pettisWeakIntegral_mem_smul_closedAbsConvexHull_tsupport [Nonempty X]
    (μ : ComplexMeasure X) [IsFiniteMeasure μ.variation] [μ.variation.Regular]
    (f : X → E) (hf : Continuous f) (hc : HasCompactSupport f) :
    ∃ hi : PettisWeaklyIntegrable (.complex μ) f, pettisWeakIntegral (.complex μ) f hi ∈
      (μ.variation (tsupport f)).toReal •
        closure (convexHull ℝ (balancedHull ℂ (range (toPettisWeakCompletion E ∘ f)))) := by
  have hK : MeasurableSet (tsupport f) := (show IsCompact (tsupport f) from hc).measurableSet
  let ν := μ.restrict (tsupport f)
  have hν : ν.variation = μ.variation.restrict (tsupport f) := VectorMeasure.variation_restrict hK
  have hle : ν.variation ≤ μ.variation := hν ▸ Measure.restrict_le_self
  have : IsFiniteMeasure ν.variation := isFiniteMeasure_of_le _ hle
  have : ν.variation.Regular := hν ▸ Measure.Regular.restrict_of_measure_ne_top (measure_ne_top _ _)
  have hi : PettisWeaklyIntegrable (.complex μ) f := fun φ ↦
    show Integrable (fun x ↦ φ (f x)) μ.variation from
    (φ.continuous.comp hf).integrable_of_hasCompactSupport (hc.comp_left φ.map_zero)
  have hj : PettisWeaklyIntegrable (.complex ν) f := fun φ ↦ (hi φ).mono_measure hle
  have heq : pettisWeakIntegral (.complex μ) f hi = pettisWeakIntegral (.complex ν) f hj := by
    apply LinearMap.ext
    intro φ
    have hind : (tsupport f).indicator (fun x ↦ φ (f x)) = fun x ↦ φ (f x) := by
      apply indicator_eq_self.2 (support_subset_iff'.2 fun x hx ↦ ?_)
      rw [image_eq_zero_of_notMem_tsupport hx, map_zero]
    change μ.integral _ _ = (μ.restrict (tsupport f)).integral _ _
    rw [← VectorMeasure.integral_indicator hK, hind]
  have hmass : ν.variation univ = μ.variation (tsupport f) := by
    rw [hν, Measure.restrict_apply_univ]
  refine ⟨hi, ?_⟩
  rw [heq, ← hmass]
  exact pettisWeakIntegral_mem_smul_closedAbsConvexHull ν f hf hj

/-- Paper: Theorem C.4.3.5, p. 931. A continuous compactly supported function
into a quasi-complete space is Pettis integrable against a finite complex Radon measure. -/
theorem pettisIntegrable_of_continuous_hasCompactSupport
    (μ : ComplexMeasure X) [IsFiniteMeasure μ.variation] [μ.variation.Regular]
    (f : X → E) (hf : Continuous f) (hc : HasCompactSupport f) :
    letI := IsTopologicalAddGroup.rightUniformSpace E
    QuasiCompleteSpace ℂ E → PettisIntegrable (.complex μ) f := by
  let : UniformSpace E := IsTopologicalAddGroup.rightUniformSpace E
  have : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
  intro hE
  have : LocallyConvexSpace ℝ E := (PolynormableSpace.withSeminorms ℂ E).toLocallyConvexSpace
  have : ContinuousSMul ℝ E := IsScalarTower.continuousSMul ℂ
  let L := toPettisWeakCompletion E
  have hL : Continuous L := continuous_toPettisWeakCompletion (E := E)
  have hi : PettisWeaklyIntegrable (.complex μ) f := fun φ ↦
    show Integrable (fun x ↦ φ (f x)) μ.variation from
    (φ.continuous.comp hf).integrable_of_hasCompactSupport (hc.comp_left φ.map_zero)
  let K := Metric.closedBall (0 : ℂ) 1 • insert 0 (range f)
  let H := closure (convexHull ℝ K)
  have hK : IsCompact K := (isCompact_closedBall (0 : ℂ) 1).smul_set ((hc.isCompact_range hf).insert 0)
  have hH : IsCompact H := isCompact_closure_of_totallyBounded_quasiComplete (𝕜 := ℂ)
    hK.totallyBounded.convexHull
  have hconv : Convex ℝ (L '' H) := (convex_convexHull ℝ K).closure.linear_image (L.restrictScalars ℝ)
  have hsub : closure (convexHull ℝ (balancedHull ℂ (insert 0 (range (L ∘ f))))) ⊆ L '' H := by
    apply closure_minimal _ (hH.image hL).isClosed
    apply convexHull_min _ hconv
    intro z hz
    obtain ⟨r, hr, a, ha, rfl⟩ := mem_balancedHull_iff.mp hz
    have hA : insert 0 (range (L ∘ f)) ⊆ L '' insert 0 (range f) := by
      rintro _ (rfl | ⟨x, rfl⟩)
      · exact ⟨0, mem_insert _ _, L.map_zero⟩
      · exact ⟨f x, mem_insert_of_mem _ ⟨x, rfl⟩, rfl⟩
    obtain ⟨b, hb, rfl⟩ := hA ha
    refine ⟨r • b, subset_closure (subset_convexHull _ _ ?_), L.map_smul _ _⟩
    exact ⟨r, by simpa using hr, b, hb, rfl⟩
  rcases isEmpty_or_nonempty X with h | h
  · refine ⟨0, hi, L.map_zero.trans (LinearMap.ext fun φ ↦ ?_)⟩
    change 0 = μ.integral (fun x ↦ φ (f x)) (ContinuousLinearMap.mul ℝ ℂ)
    simp [VectorMeasure.eq_zero_of_isEmpty μ]
  rw [balancedHull_insert_zero_of_nonempty (range_nonempty (L ∘ f))] at hsub
  obtain ⟨v, hv, he⟩ := pettisWeakIntegral_mem_smul_closedAbsConvexHull μ f hf hi
  obtain ⟨u, _, rfl⟩ := hsub hv
  refine ⟨(μ.variation univ).toReal • u, hi, ?_⟩
  exact ((L.restrictScalars ℝ).map_smul _ _).trans he

/-- Represent a weighted Pettis integral on a completed-measurable set by applying
the compact-support criterion to a finite complex density measure. -/
private theorem pettisIntegrable_indicator_smul_of_polarDensity
    (m : Measure X) [m.Regular] (f : X → E) (hf : Continuous f) (hc : HasCompactSupport f)
    (d : X → ℂ) (hd : AEMeasurable d (m.restrict (tsupport f)))
    (hunit : ∀ᵐ x ∂(m.restrict (tsupport f)), ‖d x‖ = 1)
    (s : Set X) (hs : NullMeasurableSet s m) :
    letI := IsTopologicalAddGroup.rightUniformSpace E
    QuasiCompleteSpace ℂ E → PettisIntegrable (.positive m) (s.indicator (fun x ↦ d x • f x)) := by
  intro hE
  let K := tsupport f
  let t := s ∩ K
  let ν := m.restrict t
  have ht : NullMeasurableSet t m := hs.inter (show IsCompact K from hc).measurableSet.nullMeasurableSet
  have hfin : m t ≠ ∞ := ne_top_of_le_ne_top (show IsCompact K from hc).measure_ne_top
    (measure_mono inter_subset_right)
  have : ν.Regular := Measure.Regular.restrict_of_measure_ne_top hfin
  have : IsFiniteMeasure ν := ⟨(Measure.restrict_apply_univ t).trans_lt hfin.lt_top⟩
  have hle : ν ≤ m.restrict K := Measure.restrict_mono_set m inter_subset_right
  have hdν : AEMeasurable d ν := hd.mono_measure hle
  let d' := hdν.mk d
  have hde : d =ᵐ[ν] d' := hdν.ae_eq_mk
  have hu : ∀ᵐ x ∂ν, ‖d x‖ = 1 := hunit.filter_mono (ae_mono hle)
  have hu' : ∀ᵐ x ∂ν, ‖d' x‖ = 1 := by
    filter_upwards [hde, hu] with x hx hux
    rwa [← hx]
  have hdi : Integrable d' ν := (integrable_const (1 : ℝ)).mono'
    hdν.measurable_mk.aestronglyMeasurable (hu'.mono fun _ hx ↦ hx.le)
  -- The density defines a finite complex measure whose variation is exactly the restriction.
  let η := ν.withDensityᵥ d'
  have hvar : η.variation = ν := by
    rw [show η.variation = _ from Measure.variation_withDensityᵥ hdi]
    conv_rhs => rw [← withDensity_one (μ := ν)]
    apply withDensity_congr_ae
    filter_upwards [hu'] with x hx
    simp only [← ofReal_norm, hx, ENNReal.ofReal_one, Pi.one_apply]
  have : IsFiniteMeasure η.variation := hvar ▸ ‹IsFiniteMeasure ν›
  have : η.variation.Regular := hvar ▸ ‹ν.Regular›
  obtain ⟨a, ha, hrep⟩ := pettisIntegrable_of_continuous_hasCompactSupport η f hf hc hE
  have hscalar (φ : StrongDual ℂ E) :
      (fun x ↦ φ (s.indicator (fun x ↦ d x • f x) x)) =
        t.indicator (fun x ↦ d x * φ (f x)) := by
    funext x
    by_cases hsx : x ∈ s
    · by_cases hKx : x ∈ K
      · simp [t, hsx, hKx, smul_eq_mul]
      · simp [t, hsx, hKx, image_eq_zero_of_notMem_tsupport (show x ∉ tsupport f from hKx)]
    · simp [t, hsx]
  have hi : PettisWeaklyIntegrable (.positive m) (s.indicator (fun x ↦ d x • f x)) := by
    intro φ
    have hg : Integrable (fun x ↦ φ (f x)) ν := hvar ▸ ha φ
    change Integrable _ m
    rw [hscalar φ, integrable_indicator_iff₀ ht]
    exact hg.bdd_mul hdν.aestronglyMeasurable (hu.mono fun _ hx ↦ hx.le)
  refine ⟨a, hi, LinearMap.ext fun φ ↦ ?_⟩
  change φ a = ∫ x, φ (s.indicator (fun x ↦ d x • f x) x) ∂m
  rw [hscalar φ, integral_indicator₀ ht]
  calc
    φ a = η.integral (fun x ↦ φ (f x)) (ContinuousLinearMap.mul ℝ ℂ) :=
      congrArg (fun z : PettisWeakCompletion E ↦ PettisWeakCompletion.eval E φ z) hrep
    _ = ∫ x, φ (f x) * d' x ∂ν :=
      VectorMeasure.integral_withDensityᵥ_mul hdi hdν.measurable_mk (ha φ)
    _ = ∫ x, d x * φ (f x) ∂ν := integral_congr_ae (hde.mono fun x hx ↦ by
      change φ (f x) * d' x = d x * φ (f x)
      rw [hx, mul_comm])

/-- Paper: Theorem C.4.3.5 and Remark C.4.3.6, p. 931. A continuous compactly supported
function into a quasi-complete space has a Pettis integral on each completed-measurable
set. The positive case allows infinite total mass. -/
theorem pettisIntegrableOnMeasurableSets_of_continuous_hasCompactSupport
    (μ : PettisMeasure X) [μ.variation.Regular] (f : X → E) (hf : Continuous f)
    (hc : HasCompactSupport f) :
    letI := IsTopologicalAddGroup.rightUniformSpace E
    QuasiCompleteSpace ℂ E → PettisIntegrableOnMeasurableSets μ f := by
  intro hE s hs
  let d := μ.polarDensity
  have hd : AEMeasurable d μ.variation := by
    cases μ with
    | positive m => exact aemeasurable_const
    | complex ν => exact (ν.integrable_rnDeriv ν.variation).aemeasurable
  obtain ⟨a, hweak, hrep⟩ := pettisIntegrable_indicator_smul_of_polarDensity μ.variation f hf hc
    d hd.restrict (μ.norm_polarDensity_ae.filter_mono (ae_mono Measure.restrict_le_self)) s hs hE
  have hi : PettisWeaklyIntegrable μ (s.indicator f) := by
    intro φ
    change Integrable (φ ∘ s.indicator f) μ.variation
    rw [← indicator_comp_of_zero φ.map_zero]
    exact ((φ.continuous.comp hf).integrable_of_hasCompactSupport (hc.comp_left φ.map_zero)).indicator₀ hs
  refine ⟨a, hi, LinearMap.ext fun φ ↦ ?_⟩
  change φ a = μ.scalarIntegral (fun x ↦ φ (s.indicator f x))
  rw [μ.scalarIntegral_eq_integral_polarDensity _ (hi φ)]
  have h := congrArg (fun z : PettisWeakCompletion E ↦ PettisWeakCompletion.eval E φ z) hrep
  change φ a = ∫ x, φ (s.indicator (fun x ↦ d x • f x) x) ∂μ.variation at h
  simpa only [indicator_smul, map_smul, smul_eq_mul] using h

/-- Paper: Theorem C.4.3.5, p. 931. For a locally finite
complex Radon integral, the polar density on the compact support suffices to
represent the integral on every set measurable for the completed variation. -/
theorem pettisIntegrableOnMeasurableSets_of_polarDensity_on_compactSupport
    (m : Measure X) [m.Regular] (f : X → E) (hf : Continuous f) (hc : HasCompactSupport f)
    (d : X → ℂ) (hd : AEMeasurable d (m.restrict (tsupport f)))
    (hunit : ∀ᵐ x ∂(m.restrict (tsupport f)), ‖d x‖ = 1) :
    letI := IsTopologicalAddGroup.rightUniformSpace E
    QuasiCompleteSpace ℂ E →
      PettisIntegrableOnMeasurableSets (.positive m) (fun x ↦ d x • f x) := by
  intro hE s hs
  exact pettisIntegrable_indicator_smul_of_polarDensity m f hf hc d hd hunit s hs hE

/-- Paper: Lemma C.4.3.7, p. 932. A weakly integrable function with values
in a reflexive Banach space has a representing vector on every variation-measurable set,
including the whole space. -/
theorem pettisIntegrable_of_reflexive
    {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B]
    (hB : Surjective (NormedSpace.inclusionInDoubleDual ℂ B))
    (μ : ComplexMeasure X) [IsFiniteMeasure μ.variation] [μ.variation.Regular]
    (f : X → B) (hf : PettisWeaklyIntegrable (.complex μ) f) :
    PettisIntegrableOnMeasurableSets (.complex μ) f := by
  intro s hs
  have hsf : PettisWeaklyIntegrable (.complex μ) (s.indicator f) := by
    intro φ
    refine ((hf φ).indicator₀ hs).congr (ae_of_all _ fun x ↦ ?_)
    by_cases hx : x ∈ s <;> simp [hx]
  generalize s.indicator f = g at hsf ⊢
  -- Test each functional against g as an element of L¹ of the variation measure.
  let T : StrongDual ℂ B →ₗ[ℂ] Lp ℂ 1 μ.variation :=
    { toFun := fun φ ↦ (hsf φ).toL1 _
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hrep (φ : StrongDual ℂ B) : ⇑(T φ) =ᵐ[μ.variation] fun x ↦ φ (g x) :=
    (hsf φ).coeFn_toL1
  have hT : Continuous T := by
    apply T.continuous_of_seq_closed_graph
    intro u φ y hu hy
    apply Lp.ext
    -- Pointwise convergence and L¹ convergence must yield the same limit in measure.
    have hpoint : TendstoInMeasure μ.variation (fun n x ↦ u n (g x)) atTop (fun x ↦ φ (g x)) := by
      apply tendstoInMeasure_of_tendsto_ae (μ := μ.variation)
        (fun n ↦ (hsf (u n)).aestronglyMeasurable)
      exact Eventually.of_forall fun x ↦
        ((NormedSpace.inclusionInDoubleDual ℂ B (g x)).continuous.tendsto φ).comp hu
    have hlim := (tendstoInMeasure_of_tendsto_Lp hy).congr_left (fun n ↦ hrep (u n))
    exact (tendstoInMeasure_ae_unique hlim hpoint).trans (hrep φ).symm
  let L : Module.Dual ℂ (StrongDual ℂ B) := pettisWeakIntegral (.complex μ) g hsf
  have hL : Continuous L := by
    apply ((VectorMeasure.continuous_integral (μ := μ)
      (B := ContinuousLinearMap.mul ℝ ℂ)).comp hT).congr
    intro φ
    exact VectorMeasure.integral_congr_ae (hrep φ)
  obtain ⟨b, hb⟩ := hB (⟨L, hL⟩ : StrongDual ℂ (StrongDual ℂ B))
  exact ⟨b, hsf, congrArg ContinuousLinearMap.toLinearMap hb⟩

variable {F : Type*} [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
  [IsTopologicalAddGroup F] [ContinuousSMul ℂ F] [PolynormableSpace ℂ F] [T2Space F]

/-- Paper: Lemma C.4.3.8, p. 932. A continuous linear map preserves weak
integrability, and its transposed continuous dual map transports the weak integral. -/
theorem pettisWeakIntegral_comp_continuousLinearMap
    (μ : ComplexMeasure X) [IsFiniteMeasure μ.variation] [μ.variation.Regular]
    (f : X → E) (hf : PettisWeaklyIntegrable (.complex μ) f) (T : E →L[ℂ] F) :
    ∃ hTf : PettisWeaklyIntegrable (.complex μ) (T ∘ f),
      pettisWeakIntegral (.complex μ) (T ∘ f) hTf =
        (show PettisWeakCompletion F from
          (pettisWeakIntegral (.complex μ) f hf).comp
            (ContinuousLinearMap.precomp ℂ T : StrongDual ℂ F →L[ℂ] StrongDual ℂ E).toLinearMap) :=
  ⟨fun φ ↦ hf (φ.comp T), rfl⟩

/-- Paper: Lemma C.4.3.8, p. 932. A continuous linear map takes a Pettis
integral to the Pettis integral of the composed function. -/
theorem HasPettisIntegral.comp_continuousLinearMap
    {μ : ComplexMeasure X} [IsFiniteMeasure μ.variation] [μ.variation.Regular]
    {f : X → E} {a : E} (hf : HasPettisIntegral (.complex μ) f a) (T : E →L[ℂ] F) :
    HasPettisIntegral (.complex μ) (T ∘ f) (T a) := by
  obtain ⟨hf, h⟩ := hf
  refine ⟨fun φ ↦ hf (φ.comp T), LinearMap.ext fun φ ↦ ?_⟩
  exact congrArg (fun z : PettisWeakCompletion E ↦
    (show Module.Dual ℂ (StrongDual ℂ E) from z) (φ.comp T)) h

/-- Paper: Lemma C.4.3.8, p. 932. On every variation-measurable set the composite
is weakly integrable and its weak integral is the transpose applied to the weak
integral of the original function on that set. -/
theorem pettisWeakIntegral_indicator_comp_continuousLinearMap
    (μ : ComplexMeasure X) [IsFiniteMeasure μ.variation] [μ.variation.Regular]
    (f : X → E) (hf : PettisWeaklyIntegrable (.complex μ) f) (T : E →L[ℂ] F)
    (s : Set X) (hs : NullMeasurableSet s μ.variation) :
    ∃ hsf : PettisWeaklyIntegrable (.complex μ) (s.indicator f),
      ∃ hsT : PettisWeaklyIntegrable (.complex μ) (s.indicator (T ∘ f)),
        pettisWeakIntegral (.complex μ) (s.indicator (T ∘ f)) hsT =
          (show PettisWeakCompletion F from
            (pettisWeakIntegral (.complex μ) (s.indicator f) hsf).comp
              (ContinuousLinearMap.precomp ℂ T : StrongDual ℂ F →L[ℂ] StrongDual ℂ E).toLinearMap) := by
  have hsf : PettisWeaklyIntegrable (.complex μ) (s.indicator f) := by
    intro φ
    change Integrable (φ ∘ s.indicator f) μ.variation
    rw [← indicator_comp_of_zero φ.map_zero]
    exact (hf φ).indicator₀ hs
  refine ⟨hsf, ?_⟩
  rw [indicator_comp_of_zero T.map_zero]
  exact pettisWeakIntegral_comp_continuousLinearMap μ (s.indicator f) hsf T

/-- Paper: Lemma C.4.3.8, p. 932. If the original integral on a measurable set
is represented by a vector, its image represents the integral of the composite there. -/
theorem HasPettisIntegral.indicator_comp_continuousLinearMap
    {μ : ComplexMeasure X} [IsFiniteMeasure μ.variation] [μ.variation.Regular]
    {f : X → E} (hf : PettisWeaklyIntegrable (.complex μ) f) {s : Set X}
    (hs : NullMeasurableSet s μ.variation) {a : E}
    (ha : HasPettisIntegral (.complex μ) (s.indicator f) a) (T : E →L[ℂ] F) :
    HasPettisIntegral (.complex μ) (s.indicator (T ∘ f)) (T a) := by
  rw [indicator_comp_of_zero T.map_zero]
  exact ha.comp_continuousLinearMap T

private theorem HasPettisIntegral.eNorm_test_le_lintegral
    {μ : ComplexMeasure X} {f : X → E} {a : E}
    (ha : HasPettisIntegral (.complex μ) f a) (φ : StrongDual ℂ E) :
    ‖φ a‖ₑ ≤ ∫⁻ x, ‖φ (f x)‖ₑ ∂μ.variation := by
  have h := LinearMap.congr_fun ha.choose_spec φ
  change φ a = μ.integral (fun x ↦ φ (f x)) (ContinuousLinearMap.mul ℝ ℂ) at h
  rw [h]
  simpa only [← ofReal_norm, ContinuousLinearMap.opNorm_mul, ENNReal.ofReal_one, one_mul]
    using (VectorMeasure.eNorm_integral_le_lintegral_eNorm (μ := μ)
      (B := ContinuousLinearMap.mul ℝ ℂ) (f := fun x ↦ φ (f x)))

/-- Paper: Lemma C.4.3.9, p. 933. A continuous seminorm of a represented integral
is bounded by the nonnegative extended integral of the measurable seminorm of the
integrand against total variation. -/
theorem HasPettisIntegral.seminorm_le_lintegral
    {μ : ComplexMeasure X} [IsFiniteMeasure μ.variation] [μ.variation.Regular]
    {f : X → E} {a : E} (ha : HasPettisIntegral (.complex μ) f a)
    (p : Seminorm ℂ E) (hp : Continuous p) (hm : AEMeasurable (fun x ↦ p (f x)) μ.variation) :
    ENNReal.ofReal (p a) ≤ ∫⁻ x, ENNReal.ofReal (p (f x)) ∂μ.variation := by
  obtain ⟨φ, hφ, heq⟩ := exists_dual_norm_eq_seminorm p hp a
  rw [← heq, ofReal_norm]
  exact (ha.eNorm_test_le_lintegral φ).trans
    (lintegral_mono fun x ↦ by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hφ _))

/-- Paper: Remark C.4.3.10, p. 933. The integral of any measurable majorant
of the seminorm almost everywhere bounds the seminorm of the Pettis integral. -/
theorem HasPettisIntegral.seminorm_le_lintegral_majorant
    {μ : ComplexMeasure X} [IsFiniteMeasure μ.variation] [μ.variation.Regular]
    {f : X → E} {a : E} (ha : HasPettisIntegral (.complex μ) f a)
    (p : Seminorm ℂ E) (hp : Continuous p) (g : X → ℝ≥0∞) (hg : AEMeasurable g μ.variation)
    (hbound : ∀ᵐ x ∂μ.variation, ENNReal.ofReal (p (f x)) ≤ g x) :
    ENNReal.ofReal (p a) ≤ ∫⁻ x, g x ∂μ.variation := by
  obtain ⟨φ, hφ, heq⟩ := exists_dual_norm_eq_seminorm p hp a
  rw [← heq, ofReal_norm]
  refine (ha.eNorm_test_le_lintegral φ).trans (lintegral_mono_ae ?_)
  exact hbound.mono fun x hx ↦
    (show ‖φ (f x)‖ₑ ≤ ENNReal.ofReal (p (f x)) by
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hφ _)).trans hx

/-- Paper: Lemma C.4.3.11, p. 933. An operator-valued function that is weakly
measurable on each vector and has integrable operator norm admits a bounded
operator whose values are the Pettis integrals on those vectors. The operator norm
is absolutely integrable with respect to the variation of the complex measure. -/
theorem exists_hasPettisIntegral_apply
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (μ : ComplexMeasure X) [IsFiniteMeasure μ.variation] [μ.variation.Regular]
    (f : X → H →L[ℂ] H)
    (hf : ∀ u, PettisWeaklyMeasurable (.complex μ) (fun x ↦ f x u))
    (hnorm : Integrable (fun x ↦ ‖f x‖) μ.variation) :
    ∃ A : H →L[ℂ] H, ∀ u, HasPettisIntegral (.complex μ) (fun x ↦ f x u) (A u) := by
  have hpoint (u : H) (φ : StrongDual ℂ H) (x : X) :
      ‖φ (f x u)‖ ≤ (‖φ‖ * ‖u‖) * ‖f x‖ := calc
    ‖φ (f x u)‖ ≤ ‖φ‖ * ‖f x u‖ := φ.le_opNorm _
    _ ≤ ‖φ‖ * (‖f x‖ * ‖u‖) :=
      mul_le_mul_of_nonneg_left ((f x).le_opNorm u) (norm_nonneg _)
    _ = _ := by ring
  have hi (u : H) : PettisWeaklyIntegrable (.complex μ) (fun x ↦ f x u) :=
    fun φ ↦ (hnorm.const_mul (‖φ‖ * ‖u‖)).mono' (hf u φ).aestronglyMeasurable
      (Eventually.of_forall (hpoint u φ))
  -- Use Riesz representation on the conjugate of a bidual functional.
  have hH : Surjective (NormedSpace.inclusionInDoubleDual ℂ H) := by
    intro l
    let d := InnerProductSpace.toDual ℂ H
    let g : StrongDual ℂ H := (starL ℂ (A := ℂ)).toContinuousLinearMap.comp
      (l.comp d.toLinearIsometry.toContinuousLinearMap)
    obtain ⟨z, hz⟩ := d.surjective g
    refine ⟨z, ContinuousLinearMap.ext fun φ ↦ ?_⟩
    obtain ⟨y, rfl⟩ := d.surjective φ
    change inner ℂ y z = l (d y)
    rw [← inner_conj_symm]
    change starRingEnd ℂ (d z y) = l (d y)
    rw [hz]
    change starRingEnd ℂ (starRingEnd ℂ (l (d y))) = l (d y)
    simp
  choose a ha using fun u ↦ (pettisIntegrable_of_reflexive hH μ (fun x ↦ f x u) (hi u)).integrable
  have heval (u : H) (φ : StrongDual ℂ H) :
      φ (a u) = (PettisMeasure.complex μ).scalarIntegral (fun x ↦ φ (f x u)) := by
    obtain ⟨_, h⟩ := ha u
    exact congrArg (fun z : PettisWeakCompletion H ↦
      (show Module.Dual ℂ (StrongDual ℂ H) from z) φ) h
  let L : H →ₗ[ℂ] H :=
    { toFun := a
      map_add' := fun u v ↦ by
        apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).2
        intro φ
        simp only [map_add, heval]
        exact VectorMeasure.integral_fun_add (hi u φ) (hi v φ)
      map_smul' := fun c u ↦ by
        apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).2
        intro φ
        simp only [RingHom.id_apply, map_smul, heval]
        exact pettisScalarIntegral_smul (.complex μ) (fun x ↦ f x u) (hi u) c φ }
  -- Bound the representing vectors by integrating against the variation of μ.
  let C := ∫ x, ‖f x‖ ∂μ.variation
  have hC : 0 ≤ C := integral_nonneg fun x ↦ norm_nonneg _
  have hL (u : H) : ‖L u‖ ≤ C * ‖u‖ := by
    apply NormedSpace.norm_le_dual_bound (𝕜 := ℂ) _ (mul_nonneg hC (norm_nonneg _))
    intro φ
    change ‖φ (a u)‖ ≤ _
    rw [heval]
    change ‖μ.integral (fun x ↦ φ (f x u)) (ContinuousLinearMap.mul ℝ ℂ)‖ ≤ _
    calc
      _ ≤ ‖ContinuousLinearMap.mul ℝ ℂ‖ * ∫ x, ‖φ (f x u)‖ ∂μ.variation :=
        VectorMeasure.norm_integral_le_integral_norm
      _ ≤ ∫ x, ‖φ (f x u)‖ ∂μ.variation :=
        mul_le_of_le_one_left (integral_nonneg fun x ↦ norm_nonneg _)
          (ContinuousLinearMap.opNorm_mul_le ℝ ℂ)
      _ ≤ ∫ x, (‖φ‖ * ‖u‖) * ‖f x‖ ∂μ.variation :=
        integral_mono (hi u φ).norm (hnorm.const_mul _) (hpoint u φ)
      _ = _ := by
        rw [integral_const_mul]
        ring
  exact ⟨L.mkContinuous C hL, ha⟩

/-- Paper: Lemma C.4.3.11, p. 933. By (C.4.3.14) and the last sentence of the proof,
the operator obtained by integrating the orbits on a completed-measurable set
has operator norm bounded by the integral of the operator norm there. -/
theorem exists_hasPettisIntegral_apply_indicator_norm_le
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (μ : ComplexMeasure X) [IsFiniteMeasure μ.variation] [μ.variation.Regular]
    (f : X → H →L[ℂ] H)
    (hf : ∀ u, PettisWeaklyMeasurable (.complex μ) (fun x ↦ f x u))
    (hnorm : Integrable (fun x ↦ ‖f x‖) μ.variation)
    (s : Set X) (hs : NullMeasurableSet s μ.variation) :
    ∃ A : H →L[ℂ] H, (∀ u, HasPettisIntegral (.complex μ) (s.indicator (fun x ↦ f x u)) (A u)) ∧
      ‖A‖ ≤ ∫ x in s, ‖f x‖ ∂μ.variation := by
  let g := s.indicator f
  have horbit (u : H) : (fun x ↦ g x u) = s.indicator (fun x ↦ f x u) := by
    funext x
    by_cases hx : x ∈ s <;> simp [g, hx]
  have hnormg : (fun x ↦ ‖g x‖) = s.indicator (fun x ↦ ‖f x‖) := by
    funext x
    by_cases hx : x ∈ s <;> simp [g, hx]
  have hgi : Integrable (fun x ↦ ‖g x‖) μ.variation :=
    hnormg ▸ hnorm.indicator₀ hs
  have hgm (u : H) : PettisWeaklyMeasurable (.complex μ) (fun x ↦ g x u) := by
    intro φ
    change AEMeasurable (φ ∘ fun x ↦ g x u) μ.variation
    rw [horbit, ← indicator_comp_of_zero φ.map_zero]
    exact ((hf u φ).aestronglyMeasurable.indicator₀ hs).aemeasurable
  obtain ⟨A, hA⟩ := exists_hasPettisIntegral_apply μ g hgm hgi
  refine ⟨A, fun u ↦ horbit u ▸ hA u, ?_⟩
  rw [← integral_indicator₀ hs, ← hnormg]
  apply A.opNorm_le_bound (integral_nonneg fun _ ↦ norm_nonneg _)
  intro u
  have hgu := hgi.mul_const ‖u‖
  have hbound := (hA u).seminorm_le_lintegral_majorant (normSeminorm ℂ H) continuous_norm
    (fun x ↦ ENNReal.ofReal (‖g x‖ * ‖u‖)) hgu.aemeasurable.ennreal_ofReal
    (ae_of_all _ fun x ↦ ENNReal.ofReal_le_ofReal ((g x).le_opNorm u))
  rw [← ofReal_integral_eq_lintegral_ofReal hgu
    (ae_of_all _ fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)), integral_mul_const] at hbound
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg
    (integral_nonneg fun _ ↦ norm_nonneg _) (norm_nonneg _))).mp hbound

/-- Paper: Lemma C.4.3.12, p. 934. Uniform convergence of a net of continuous
Pettis integrable functions implies convergence of their Pettis integrals
against the fixed finite complex measure. -/
theorem tendsto_pettisIntegral_of_tendstoUniformly
    {ι : Type*} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    (μ : ComplexMeasure X) [IsFiniteMeasure μ.variation] [μ.variation.Regular]
    (f : ι → X → E) (g : X → E) (hf : ∀ i, Continuous (f i)) (hg : Continuous g)
    (hfi : ∀ i, PettisIntegrable (.complex μ) (f i))
    (hgi : PettisIntegrable (.complex μ) g) :
    letI := IsTopologicalAddGroup.rightUniformSpace E
    TendstoUniformly f g atTop →
      Tendsto (fun i ↦ pettisIntegral (.complex μ) (f i) (hfi i)) atTop
        (𝓝 (pettisIntegral (.complex μ) g hgi)) := by
  let : UniformSpace E := IsTopologicalAddGroup.rightUniformSpace E
  intro hfg
  let a (i : ι) := pettisIntegral (.complex μ) (f i) (hfi i)
  let b := pettisIntegral (.complex μ) g hgi
  change Tendsto a atTop (𝓝 b)
  have eval_integral {u : X → E} {z : E} {hu : PettisWeaklyIntegrable (.complex μ) u}
      (h : toPettisWeakCompletion E z = pettisWeakIntegral (.complex μ) u hu)
      (φ : StrongDual ℂ E) :
      φ z = μ.integral (fun x ↦ φ (u x)) (ContinuousLinearMap.mul ℝ ℂ) :=
    congrArg (fun w : PettisWeakCompletion E ↦
      (show Module.Dual ℂ (StrongDual ℂ E) from w) φ) h
  obtain ⟨hweakg, hrepg⟩ := hasPettisIntegral_pettisIntegral (.complex μ) g hgi
  rw [← tendsto_sub_nhds_zero_iff]
  refine (PolynormableSpace.hasBasis_zero_ball ℂ E).tendsto_right_iff.mpr ?_
  intro p hp
  -- Use the total variation mass to choose a uniform bound on the integrands.
  let mass := μ.variation.real univ
  have hmass : 0 < mass + 1 := add_pos_of_nonneg_of_pos measureReal_nonneg one_pos
  let δ := (mass + 1)⁻¹
  have hδ : 0 < δ := inv_pos.mpr hmass
  have huniform := (IsTopologicalAddGroup.tendstoUniformly_iff f g atTop rfl).mp hfg
    (p.ball 0 δ) (Seminorm.ball_mem_nhds hp hδ)
  filter_upwards [huniform] with i hi
  obtain ⟨hweakf, hrepf⟩ := hasPettisIntegral_pettisIntegral (.complex μ) (f i) (hfi i)
  -- Test the difference of the integrals with a functional that attains the seminorm.
  obtain ⟨φ, hφ, heq⟩ := exists_dual_norm_eq_seminorm p hp (a i - b)
  have hbound := VectorMeasure.norm_integral_le_of_norm_le_const
    (B := ContinuousLinearMap.mul ℝ ℂ) (f := fun x ↦ φ (f i x) - φ (g x))
    (ae_of_all μ.variation fun x ↦ by
      rw [← map_sub]
      exact (hφ _).trans (p.mem_ball_zero.mp (hi x)).le)
  rw [VectorMeasure.integral_fun_sub (hweakf φ) (hweakg φ),
    ← eval_integral hrepf φ, ← eval_integral hrepg φ, ← map_sub] at hbound
  apply p.mem_ball_zero.mpr
  calc
    p (a i - b) = ‖φ (a i - b)‖ := heq.symm
    _ ≤ δ * mass := by simpa only [ContinuousLinearMap.opNorm_mul, mul_one] using hbound
    _ < δ * (mass + 1) := mul_lt_mul_of_pos_left (lt_add_one mass) hδ
    _ = 1 := inv_mul_cancel₀ hmass.ne'

-- Remark C.4.3.13, p. 934, applies completeness of Hilbert and operator-norm spaces
-- and hilbert_pointwiseOperators_quasiComplete for the strong operator topology.

end Criteria

section Fubini

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℂ E] [PolynormableSpace ℂ E] [T2Space E]
variable {X Y : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [SigmaCompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y] [SigmaCompactSpace Y]
  [MeasurableSpace Y] [BorelSpace Y]

section

private theorem measurable_pettisPolarDensity {Z : Type*} [MeasurableSpace Z]
    (μ : PettisMeasure Z) : Measurable μ.polarDensity := by
  cases μ with
  | positive m => exact measurable_const
  | complex m =>
    exact Complex.equivRealProdCLM.symm.continuous.measurable.comp
      ((SignedMeasure.measurable_rnDeriv m.re _).prodMk
        (SignedMeasure.measurable_rnDeriv m.im _))

end

/-- Paper: Lemma C.4.4.1, p. 935. The Radon product lives on the Borel sets of the
product topology. -/
local instance pettisRadonProductMeasurableSpaceSec4 : MeasurableSpace (X × Y) := borel (X × Y)

/-- Paper: Lemma C.4.4.1, p. 935. The positive Radon product is the regular measure
on the topological Borel space whose values on open rectangles are the products
of the factor measures. -/
def IsPettisRadonProduct (μ : Measure X) (ν : Measure Y) (ρ : Measure (X × Y)) : Prop :=
  ρ.Regular ∧ ∀ U : Set X, IsOpen U → ∀ V : Set Y, IsOpen V → ρ (U ×ˢ V) = μ U * ν V

/-- Restriction of the topological Radon product to the rectangle σ-algebra
recovers the ordinary product of the two measures. -/
theorem IsPettisRadonProduct.trim_eq_prod {μ : Measure X} {ν : Measure Y}
    [μ.Regular] [ν.Regular] {ρ : Measure (X × Y)} (hρ : IsPettisRadonProduct μ ν ρ) :
    ρ.trim (prod_le_borel_prod (α := X) (β := Y)) = μ.prod ν := by
  symm
  refine Measure.prod_eq_generateFrom (BorelSpace.measurable_eq (α := X)).symm
    (BorelSpace.measurable_eq (α := Y)).symm isPiSystem_isOpen isPiSystem_isOpen
    μ.finiteSpanningSetsInOpen ν.finiteSpanningSetsInOpen ?_
  intro U hU V hV
  have hrect := (show IsOpen U from hU).measurableSet.prod (show IsOpen V from hV).measurableSet
  rw [trim_measurableSet_eq _ hrect]
  exact hρ.2 U hU V hV

section RadonProductConstruction

private theorem isOpen_section_measure_gt (ν : Measure Y) [ν.Regular]
    {U : Set (X × Y)} (hU : IsOpen U) (r : ℝ≥0∞) :
    IsOpen {x : X | r < ν (Prod.mk x ⁻¹' U)} := by
  apply isOpen_iff_mem_nhds.2
  intro x hx
  have hs : IsOpen (Prod.mk x ⁻¹' U) := hU.preimage (continuous_const.prodMk continuous_id)
  obtain ⟨K, hKs, hK, hr⟩ := hs.exists_lt_isCompact (μ := ν) hx
  obtain ⟨V, W, hV, _, hxV, hKW, hVW⟩ :=
    generalized_tube_lemma (isCompact_singleton (x := x)) hK hU (by
      rintro ⟨x', y⟩ ⟨hx', hy⟩
      change x' = x at hx'
      subst x'
      exact hKs hy)
  exact mem_of_superset (hV.mem_nhds (hxV (mem_singleton _))) fun x' hx' ↦
    hr.trans_le (measure_mono fun y hy ↦ hVW ⟨hx', hKW hy⟩)

private theorem measurable_map_pettisSection (ν : Measure Y) [ν.Regular] :
    Measurable (fun x : X ↦ ν.map (Prod.mk x)) := by
  let : BorelSpace (X × Y) := ⟨rfl⟩
  have hm (x : X) : Measurable (Prod.mk x : Y → X × Y) :=
    (continuous_const.prodMk continuous_id).measurable
  have hfinite (τ : Measure Y) [IsFiniteMeasure τ] [τ.Regular] :
      Measurable (fun x : X ↦ τ.map (Prod.mk x)) := by
    let : ∀ x : X, IsFiniteMeasure (τ.map (Prod.mk x)) := fun _ ↦ inferInstance
    apply Measurable.measure_of_isPiSystem rfl isPiSystem_isOpen
    · intro U hU
      have hU' : IsOpen U := hU
      simp_rw [Measure.map_apply (hm _) hU'.measurableSet]
      exact measurable_of_Ioi fun r ↦ (isOpen_section_measure_gt τ hU' r).measurableSet
    · simp only [Measure.map_apply (hm _) MeasurableSet.univ, preimage_univ]
      exact measurable_const
  let τ (n : ℕ) := ν.restrict (spanningSets ν n)
  have hτ (n : ℕ) : Measurable (fun x : X ↦ (τ n).map (Prod.mk x)) := by
    let : IsFiniteMeasure (τ n) :=
      ⟨(Measure.restrict_apply_univ _).trans_lt (measure_spanningSets_lt_top ν n)⟩
    let : (τ n).Regular :=
      Measure.Regular.restrict_of_measure_ne_top (measure_spanningSets_lt_top ν n).ne
    exact hfinite (τ n)
  refine Measure.measurable_of_measurable_coe _ fun U hU ↦ ?_
  have heq (x : X) : ν.map (Prod.mk x) U = ⨆ n, (τ n).map (Prod.mk x) U := by
    simp only [Measure.map_apply (hm x) hU, τ, Measure.restrict_apply (hm x hU)]
    rw [← (monotone_const.inter (monotone_spanningSets ν)).measure_iUnion,
      ← inter_iUnion, iUnion_spanningSets, inter_univ]
  simp_rw [heq]
  exact Measurable.iSup fun n ↦ (Measure.measurable_coe hU).comp (hτ n)

-- Each open union has a countable subunion of full measure within it.
private theorem ae_countable_open_subcover (μ : Measure X) [μ.Regular]
    {ι : Type*} (U : ι → Set X) (hU : ∀ i, IsOpen (U i)) :
    ∃ C : Set ι, C.Countable ∧ ∀ᵐ x ∂μ, x ∈ ⋃ i, U i → ∃ i ∈ C, x ∈ U i := by
  let A := ⋃ i, U i
  let B (n : ℕ) := A ∩ compactCovering X n
  have hBm (n : ℕ) : MeasurableSet (B n) :=
    (isOpen_iUnion hU).measurableSet.inter (isCompact_compactCovering X n).measurableSet
  have hBf (n : ℕ) : μ (B n) ≠ ∞ :=
    ne_top_of_le_ne_top (isCompact_compactCovering X n).measure_ne_top (measure_mono inter_subset_right)
  obtain ⟨ε, -, hε, hlim⟩ := exists_seq_strictAnti_tendsto' (zero_lt_one : (0 : ℝ≥0∞) < 1)
  choose K hKB hK hdiff using fun p : ℕ × ℕ ↦
    (hBm p.1).exists_isCompact_sdiff_lt (hBf p.1) (hε p.2).1.ne'
  let S := ⋃ p, K p
  have hS : IsSigmaCompact S := isSigmaCompact_iUnion_of_isCompact _ hK
  have hSsub : S ⊆ A := iUnion_subset fun p ↦ (hKB p).trans inter_subset_left
  obtain ⟨C, hC, hcover⟩ := hS.isLindelof.elim_countable_subcover U hU hSsub
  refine ⟨C, hC, ?_⟩
  have hnull (n : ℕ) : μ (B n \ S) = 0 := by
    by_contra h
    have ht : ∀ᶠ m in atTop, ε m < μ (B n \ S) :=
      hlim (Iio_mem_nhds (pos_iff_ne_zero.mpr h))
    obtain ⟨m, hm⟩ := ht.exists
    exact (hm.trans_le (measure_mono (sdiff_subset_sdiff_right (subset_iUnion K (n, m))))).not_gt
      (hdiff (n, m))
  have hnull' : μ (A \ S) = 0 := by
    have hBA : ⋃ n, B n = A := by rw [← inter_iUnion, iUnion_compactCovering, inter_univ]
    rw [← hBA, iUnion_sdiff]
    exact measure_iUnion_null hnull
  have hae : ∀ᵐ x ∂μ, x ∉ A \ S := by
    simpa only [ae_iff, not_not, ofPred_mem_eq] using hnull'
  filter_upwards [hae] with x hx hxA
  have hxS : x ∈ S := by
    by_contra h
    exact hx ⟨hxA, h⟩
  have := hcover hxS
  simpa only [mem_iUnion, exists_prop] using this

-- Compact inner regularity lets the integral commute with directed suprema
-- of lower semicontinuous functions, including uncountably indexed families.
private theorem pettis_lintegral_iSup_of_isOpen (μ : Measure X) [μ.Regular]
    {ι : Type*} [Nonempty ι] (F : ι → X → ℝ≥0∞) (hdir : Directed (· ≤ ·) F)
    (hopen : ∀ i r, IsOpen {x | r < F i x}) :
    (∫⁻ x, ⨆ i, F i x ∂μ) = ⨆ i, ∫⁻ x, F i x ∂μ := by
  classical
  obtain ⟨D, hD, hDense⟩ := TopologicalSpace.exists_countable_dense ℝ≥0∞
  let : Countable D := hD.to_subtype
  choose C hC hCae using fun r : D ↦
    ae_countable_open_subcover μ (fun i ↦ {x | (r : ℝ≥0∞) < F i x}) (fun i ↦ hopen i r)
  let I := ⋃ r : D, C r
  have hI : I.Countable := countable_iUnion hC
  have hF (i : ι) : Measurable (F i) := measurable_of_Ioi fun r ↦ (hopen i r).measurableSet
  let g : ℕ → ι := enumerateCountable hI (Classical.choice ‹Nonempty ι›)
  have hg : I ⊆ range g := subset_range_enumerate _ _
  choose upper hleft hright using hdir
  let j (n : ℕ) : ι := Nat.rec (g 0) (fun n prev ↦ upper prev (g (n + 1))) n
  have hj : Monotone (F ∘ j) := monotone_nat_of_le_succ fun n ↦ hleft (j n) (g (n + 1))
  have hgj (n : ℕ) : F (g n) ≤ F (j n) := by
    cases n with
    | zero => exact le_rfl
    | succ n => exact hright (j n) (g (n + 1))
  have heq : (fun x ↦ ⨆ n, F (j n) x) =ᵐ[μ] fun x ↦ ⨆ i, F i x := by
    filter_upwards [ae_all_iff.2 hCae] with x hx
    apply le_antisymm (iSup_le fun n ↦ le_iSup (fun i ↦ F i x) (j n))
    by_contra! h
    obtain ⟨r, hr, hrx⟩ := hDense.exists_mem_open isOpen_Ioo (nonempty_Ioo.mpr h)
    obtain ⟨i, hi⟩ := lt_iSup_iff.mp hrx.2
    obtain ⟨k, hk, hrk⟩ := hx ⟨r, hr⟩ (mem_iUnion.mpr ⟨i, hi⟩)
    obtain ⟨n, hn⟩ := hg (mem_iUnion.mpr ⟨⟨r, hr⟩, hk⟩)
    exact hrk.not_ge (hn ▸ (hgj n x).trans
      ((le_iSup (fun n ↦ F (j n) x) n).trans hrx.1.le))
  apply le_antisymm
  · rw [← lintegral_congr_ae heq, lintegral_iSup (fun n ↦ hF (j n)) hj]
    exact iSup_le fun n ↦ le_iSup (fun i ↦ ∫⁻ x, F i x ∂μ) (j n)
  · exact iSup_le fun i ↦ lintegral_mono fun x ↦ le_iSup (fun i ↦ F i x) i

private theorem isPettisRadonProduct_bind (μ : Measure X) (ν : Measure Y)
    [μ.Regular] [ν.Regular] :
    IsPettisRadonProduct μ ν (μ.bind fun x ↦ ν.map (Prod.mk x)) := by
  let : BorelSpace (X × Y) := ⟨rfl⟩
  let ρ := μ.bind fun x ↦ ν.map (Prod.mk x)
  have hm (x : X) : Measurable (Prod.mk x : Y → X × Y) :=
    (continuous_const.prodMk continuous_id).measurable
  have happly {U : Set (X × Y)} (hU : MeasurableSet U) :
      ρ U = ∫⁻ x, ν (Prod.mk x ⁻¹' U) ∂μ := by
    rw [Measure.bind_apply hU (measurable_map_pettisSection ν).aemeasurable]
    simp only [Measure.map_apply (hm _) hU]
  have hrect {U : Set X} {V : Set Y} (hU : MeasurableSet U) (hV : MeasurableSet V) :
      ρ (U ×ˢ V) = μ U * ν V := by
    have heq : (fun x : X ↦ ν (Prod.mk x ⁻¹' (U ×ˢ V))) = U.indicator (fun _ ↦ ν V) := by
      funext x
      by_cases hx : x ∈ U <;> simp [hx]
    rw [happly (prod_le_borel_prod _ (hU.prod hV)), heq, lintegral_indicator hU,
      setLIntegral_const, mul_comm]
  have hcomp (K : Set (X × Y)) (hK : IsCompact K) : ρ K < ∞ := by
    have hX := hK.image continuous_fst
    have hY := hK.image continuous_snd
    exact (measure_mono subset_prod).trans_lt <| by
      rw [hrect hX.measurableSet hY.measurableSet]
      exact ENNReal.mul_lt_top hX.measure_lt_top hY.measure_lt_top
  have hintermediate {K U : Set (X × Y)} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
      ∃ V, IsOpen V ∧ K ⊆ V ∧ IsCompact (closure V) ∧ closure V ⊆ U := by
    obtain ⟨W, hWo, hKW, hWc⟩ := exists_isOpen_superset_and_isCompact_closure hK
    obtain ⟨V, hVo, hKV, hVW⟩ := hK.exists_isOpen_closure_subset
      ((hU.inter hWo).mem_nhdsSet.2 (subset_inter hKU hKW))
    exact ⟨V, hVo, hKV, hWc.of_isClosed_subset isClosed_closure
      ((hVW.trans inter_subset_right).trans subset_closure), hVW.trans inter_subset_left⟩
  have hinner : ρ.InnerRegularWRT IsCompact IsOpen := by
    intro U hU r hr
    let ι := {V : Set (X × Y) // IsOpen V ∧ IsCompact (closure V) ∧ closure V ⊆ U}
    let : Nonempty ι := ⟨⟨∅, isOpen_empty, by simp, by simp⟩⟩
    let F (i : ι) (x : X) := ν (Prod.mk x ⁻¹' (i : Set (X × Y)))
    have hF : Directed (· ≤ ·) F := by
      intro i j
      let k : ι := ⟨i.val ∪ j.val, i.2.1.union j.2.1, by
        rw [closure_union]
        exact ⟨i.2.2.1.union j.2.2.1, union_subset i.2.2.2 j.2.2.2⟩⟩
      exact ⟨k, fun x ↦ measure_mono (preimage_mono subset_union_left),
        fun x ↦ measure_mono (preimage_mono subset_union_right)⟩
    have hsup (x : X) : ν (Prod.mk x ⁻¹' U) = ⨆ i, F i x := by
      apply le_antisymm ?_ (iSup_le fun i ↦
        measure_mono (preimage_mono (subset_closure.trans i.2.2.2)))
      by_contra! h
      have hs := hU.preimage (continuous_const.prodMk continuous_id : Continuous (Prod.mk x))
      obtain ⟨K, hKU, hK, hlt⟩ := hs.exists_lt_isCompact h
      obtain ⟨V, hVo, hKV, hVc, hVU⟩ := hintermediate
        (hK.image (continuous_const.prodMk continuous_id : Continuous (Prod.mk x))) hU
        (image_subset_iff.mpr hKU)
      let i : ι := ⟨V, hVo, hVc, hVU⟩
      exact hlt.not_ge ((measure_mono (image_subset_iff.mp hKV)).trans
        (le_iSup (F · x) i))
    rw [happly hU.measurableSet] at hr
    simp_rw [hsup] at hr
    rw [pettis_lintegral_iSup_of_isOpen μ F hF
      (fun i r ↦ isOpen_section_measure_gt ν i.2.1 r)] at hr
    obtain ⟨i, hi⟩ := lt_iSup_iff.mp hr
    rw [← happly i.2.1.measurableSet] at hi
    exact ⟨closure i.val, i.2.2.2, i.2.2.1, hi.trans_le (measure_mono subset_closure)⟩
  have houter : ρ.OuterRegular := by
    choose V hVo hKV hVc using fun n ↦
      exists_isOpen_superset_and_isCompact_closure (isCompact_compactCovering (X × Y) n)
    apply Measure.OuterRegular.of_restrict (s := V) ?_ hVo
    · rw [← iUnion_compactCovering (X × Y)]
      exact iUnion_mono hKV
    intro n
    let : IsFiniteMeasure (ρ.restrict (V n)) := ⟨by
      rw [Measure.restrict_apply_univ]
      exact (measure_mono subset_closure).trans_lt (hcomp _ (hVc n))⟩
    apply (Measure.InnerRegularWRT.weaklyRegular_of_finite _ ?_).toOuterRegular
    intro U hU r hr
    rw [Measure.restrict_apply hU.measurableSet] at hr
    obtain ⟨K, hK, hKc, hrK⟩ := hinner (hU.inter (hVo n)) r hr
    refine ⟨K, hK.trans inter_subset_left, hKc.isClosed, ?_⟩
    rwa [Measure.restrict_apply hKc.measurableSet, inter_eq_left.mpr (hK.trans inter_subset_right)]
  let : IsFiniteMeasureOnCompacts ρ := ⟨fun {K} ↦ hcomp K⟩
  let : ρ.OuterRegular := houter
  exact ⟨⟨hinner⟩, fun U hU V hV ↦ hrect hU.measurableSet hV.measurableSet⟩

private theorem pettisRadonProduct_unique (μ : Measure X) (ν : Measure Y)
    [μ.Regular] [ν.Regular] {ρ τ : Measure (X × Y)}
    (hρ : IsPettisRadonProduct μ ν ρ) (hτ : IsPettisRadonProduct μ ν τ) : ρ = τ := by
  let : BorelSpace (X × Y) := ⟨rfl⟩
  let : ρ.Regular := hρ.1
  let : τ.Regular := hτ.1
  have hle {ρ τ : Measure (X × Y)} [ρ.Regular]
      (heq : ρ.trim (prod_le_borel_prod (α := X) (β := Y)) =
        τ.trim (prod_le_borel_prod (α := X) (β := Y))) (U : Set (X × Y)) (hU : IsOpen U) :
      ρ U ≤ τ U := by
    by_contra! h
    obtain ⟨K, hKU, hK, hlt⟩ := hU.exists_lt_isCompact h
    choose V W hVo hWo hxV hxW hVW using fun z : K ↦ isOpen_prod_iff.mp hU _ _ (hKU z.2)
    obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun z : K ↦ V z ×ˢ W z)
      (fun z ↦ (hVo z).prod (hWo z)) (fun z hz ↦ mem_iUnion.mpr ⟨⟨z, hz⟩, hxV _, hxW _⟩)
    let R := ⋃ z ∈ t, V z ×ˢ W z
    have hRm : MeasurableSet[MeasurableSpace.prod ‹_› ‹_›] R :=
      Finset.measurableSet_biUnion _ fun z _ ↦ (hVo z).measurableSet.prod (hWo z).measurableSet
    have hR : ρ R = τ R := by
      have := congrArg (fun m : @Measure (X × Y) (MeasurableSpace.prod ‹_› ‹_›) ↦ m R) heq
      simpa only [trim_measurableSet_eq _ hRm] using this
    exact hlt.not_ge ((measure_mono ht).trans (hR.le.trans
      (measure_mono (iUnion₂_subset fun z _ ↦ hVW z))))
  have heq := hρ.trim_eq_prod.trans hτ.trim_eq_prod.symm
  exact Measure.OuterRegular.ext_isOpen fun U hU ↦ (hle heq U hU).antisymm (hle heq.symm U hU)

end RadonProductConstruction

/-- Paper: Lemma C.4.4.1, p. 935. On the locally compact Hausdorff σ-compact factors
there is a unique Radon product of the two positive Radon measures. -/
theorem existsUnique_pettisRadonProduct (μ : Measure X) (ν : Measure Y) [μ.Regular] [ν.Regular] :
    ∃! ρ : Measure (X × Y), IsPettisRadonProduct μ ν ρ := by
  refine ⟨_, isPettisRadonProduct_bind μ ν, ?_⟩
  exact fun ρ hρ ↦ pettisRadonProduct_unique μ ν hρ (isPettisRadonProduct_bind μ ν)

/-- Paper: Lemma C.4.4.1, p. 935. For two point masses the Radon product is the
point mass at the ordered pair. -/
theorem isPettisRadonProduct_dirac (x : X) (y : Y) :
    IsPettisRadonProduct (Measure.dirac x) (Measure.dirac y) (Measure.dirac (x, y)) := by
  classical
  let : BorelSpace (X × Y) := ⟨rfl⟩
  let z : X × Y := (x, y)
  let : (Measure.dirac z).OuterRegular := ⟨by
    intro A hA r hr
    by_cases hz : z ∈ A
    · exact ⟨univ, subset_univ _, isOpen_univ, by simpa [Measure.dirac_apply_of_mem hz] using hr⟩
    · refine ⟨{z}ᶜ, ?_, isClosed_singleton.isOpen_compl, ?_⟩
      · intro a ha
        exact fun haz ↦ hz ((mem_singleton_iff.mp haz) ▸ ha)
      · simpa [Measure.dirac_apply' z hA, Measure.dirac_apply' z
          isClosed_singleton.isOpen_compl.measurableSet, hz] using hr⟩
  refine ⟨⟨?_⟩, ?_⟩
  · intro U hU r hr
    have hz : z ∈ U := by
      by_contra hz
      rw [Measure.dirac_apply' z hU.measurableSet, indicator_of_notMem hz] at hr
      exact (not_lt_zero : ¬ r < 0) hr
    refine ⟨{z}, singleton_subset_iff.mpr hz, isCompact_singleton, ?_⟩
    rw [Measure.dirac_apply_of_mem (mem_singleton z)]
    rwa [Measure.dirac_apply_of_mem hz] at hr
  · intro U hU V hV
    rw [Measure.dirac_apply' _ (hU.prod hV).measurableSet, Measure.dirac_apply' _ hU.measurableSet,
      Measure.dirac_apply' _ hV.measurableSet]
    by_cases hx : x ∈ U <;> by_cases hy : y ∈ V <;> simp [hx, hy]

section RadonProductIntegration

private theorem pettisRadonProduct_eq_bind (μ : Measure X) (ν : Measure Y)
    [μ.Regular] [ν.Regular] {ρ : Measure (X × Y)} (hρ : IsPettisRadonProduct μ ν ρ) :
    ρ = μ.bind (fun x ↦ ν.map (Prod.mk x)) :=
  pettisRadonProduct_unique μ ν hρ (isPettisRadonProduct_bind μ ν)

private theorem pettisRadonProduct_integral_left (μ : Measure X) (ν : Measure Y)
    [μ.Regular] [ν.Regular] {ρ : Measure (X × Y)} (hρ : IsPettisRadonProduct μ ν ρ)
    {g : X × Y → ℂ} (hg : Integrable g ρ) :
    Integrable (fun x ↦ ∫ y, g (x, y) ∂ν) μ ∧
      (∫ z, g z ∂ρ) = ∫ x, ∫ y, g (x, y) ∂ν ∂μ := by
  let : BorelSpace (X × Y) := ⟨rfl⟩
  let κ : ProbabilityTheory.Kernel X (X × Y) :=
    ⟨fun x ↦ ν.map (Prod.mk x), measurable_map_pettisSection ν⟩
  have hcomp : (κ.comp (ProbabilityTheory.Kernel.const Unit μ)) () = ρ :=
    (Measure.comp_eq_comp_const_apply (κ := κ) (μ := μ)).symm.trans
      (pettisRadonProduct_eq_bind μ ν hρ).symm
  have hi : Integrable g ((κ.comp (ProbabilityTheory.Kernel.const Unit μ)) ()) :=
    hcomp.symm ▸ hg
  have hslice : ∀ᵐ x ∂μ, (∫ z, g z ∂κ x) = ∫ y, g (x, y) ∂ν := by
    have ha : ∀ᵐ x ∂μ, Integrable g (κ x) := hi.ae_of_comp
    filter_upwards [ha] with x hx
    exact integral_map ((continuous_const.prodMk continuous_id).measurable.aemeasurable)
      hx.aestronglyMeasurable
  refine ⟨hi.integral_comp.congr hslice, ?_⟩
  rw [← hcomp, ProbabilityTheory.Kernel.integral_comp hi,
    ProbabilityTheory.Kernel.const_apply]
  exact integral_congr_ae hslice

private theorem pettisRadonProduct_integrable_mul (μ : Measure X) (ν : Measure Y)
    [μ.Regular] [ν.Regular] {ρ : Measure (X × Y)} (hρ : IsPettisRadonProduct μ ν ρ)
    {g : X × Y → ℂ} (hg : Integrable g ρ)
    {a : X → ℂ} {b : Y → ℂ} (ha : Measurable a) (hb : Measurable b)
    (ha₁ : ∀ᵐ x ∂μ, ‖a x‖ ≤ 1) (hb₁ : ∀ᵐ y ∂ν, ‖b y‖ ≤ 1) :
    Integrable (fun z ↦ (a z.1 * b z.2) * g z) ρ := by
  let : BorelSpace (X × Y) := ⟨rfl⟩
  let d (z : X × Y) := a z.1 * b z.2
  have hd : Measurable d :=
    (ha.comp continuous_fst.measurable).mul (hb.comp continuous_snd.measurable)
  have hbound : ∀ᵐ z ∂ρ, ‖d z‖ ≤ 1 := by
    rw [ae_iff, pettisRadonProduct_eq_bind μ ν hρ]
    have hS : MeasurableSet {z | ¬‖d z‖ ≤ 1} :=
      (measurableSet_le hd.norm measurable_const).compl
    rw [Measure.bind_apply hS (measurable_map_pettisSection ν).aemeasurable]
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [ha₁] with x hx
    have hm : Measurable (Prod.mk x : Y → X × Y) :=
      (continuous_const.prodMk continuous_id).measurable
    rw [Pi.zero_apply, Measure.map_apply hm hS]
    apply (ae_iff (p := fun y ↦ ‖d (x, y)‖ ≤ 1)).mp
    filter_upwards [hb₁] with y hy
    calc
      ‖d (x, y)‖ = ‖a x‖ * ‖b y‖ := norm_mul _ _
      _ ≤ 1 * ‖b y‖ := mul_le_mul_of_nonneg_right hx (norm_nonneg _)
      _ ≤ 1 := by simpa only [one_mul] using hy
  exact hg.bdd_mul hd.aestronglyMeasurable hbound

private theorem pettisRadonProduct_scalarIntegral_left
    (μ : PettisMeasure X) (ν : PettisMeasure Y) [μ.variation.Regular] [ν.variation.Regular]
    {ρ : Measure (X × Y)} (hρ : IsPettisRadonProduct μ.variation ν.variation ρ)
    {g : X × Y → ℂ} (hg : Integrable g ρ)
    (hsec : ∀ x, Integrable (fun y ↦ g (x, y)) ν.variation) :
    Integrable (fun x ↦ ν.scalarIntegral (fun y ↦ g (x, y))) μ.variation ∧
      (∫ z, (μ.polarDensity z.1 * ν.polarDensity z.2) * g z ∂ρ) =
        μ.scalarIntegral (fun x ↦ ν.scalarIntegral (fun y ↦ g (x, y))) := by
  have hν (x : X) : ν.scalarIntegral (fun y ↦ g (x, y)) =
      ∫ y, ν.polarDensity y * g (x, y) ∂ν.variation :=
    ν.scalarIntegral_eq_integral_polarDensity _ (hsec x)
  have hμd := measurable_pettisPolarDensity μ
  have hνd := measurable_pettisPolarDensity ν
  have hμ₁ := μ.norm_polarDensity_ae.mono fun _ h ↦ h.le
  have hν₁ := ν.norm_polarDensity_ae.mono fun _ h ↦ h.le
  have hb : Integrable (fun z ↦ ν.polarDensity z.2 * g z) ρ := by
    simpa only [one_mul] using pettisRadonProduct_integrable_mul μ.variation ν.variation hρ hg
      (a := fun _ ↦ 1) measurable_const hνd (ae_of_all _ fun _ ↦ norm_one.le) hν₁
  have hi : Integrable (fun x ↦ ν.scalarIntegral (fun y ↦ g (x, y))) μ.variation := by
    simp_rw [hν]
    exact (pettisRadonProduct_integral_left μ.variation ν.variation hρ hb).1
  refine ⟨hi, ?_⟩
  rw [μ.scalarIntegral_eq_integral_polarDensity _ hi]
  calc
    _ = ∫ x, ∫ y, (μ.polarDensity x * ν.polarDensity y) * g (x, y) ∂ν.variation ∂μ.variation :=
      (pettisRadonProduct_integral_left μ.variation ν.variation hρ
        (pettisRadonProduct_integrable_mul μ.variation ν.variation hρ hg hμd hνd hμ₁ hν₁)).2
    _ = _ := by simp_rw [mul_assoc, integral_const_mul, ← hν]

private theorem pettisRadonProduct_scalarIntegral_right
    (μ : PettisMeasure X) (ν : PettisMeasure Y) [μ.variation.Regular] [ν.variation.Regular]
    {ρ : Measure (X × Y)} (hρ : IsPettisRadonProduct μ.variation ν.variation ρ)
    {g : X × Y → ℂ} (hg : Integrable g ρ)
    (hsec : ∀ y, Integrable (fun x ↦ g (x, y)) μ.variation) :
    Integrable (fun y ↦ μ.scalarIntegral (fun x ↦ g (x, y))) ν.variation ∧
      (∫ z, (μ.polarDensity z.1 * ν.polarDensity z.2) * g z ∂ρ) =
        ν.scalarIntegral (fun y ↦ μ.scalarIntegral (fun x ↦ g (x, y))) := by
  let : BorelSpace (X × Y) := ⟨rfl⟩
  let : BorelSpace (Y × X) := ⟨rfl⟩
  let e := Homeomorph.prodComm X Y
  have he : MeasurableEmbedding e := e.toMeasurableEquiv.measurableEmbedding
  let : ρ.Regular := hρ.1
  have hswap : IsPettisRadonProduct ν.variation μ.variation (ρ.map e) := by
    refine ⟨Measure.Regular.map e, fun V hV U hU ↦ ?_⟩
    rw [Measure.map_apply he.measurable (hV.prod hU).measurableSet]
    have hrect : e ⁻¹' (V ×ˢ U) = U ×ˢ V :=
      Set.ext fun _ ↦ and_comm
    rw [hrect, hρ.2 U hU V hV, mul_comm]
  have hgs : Integrable (fun z : Y × X ↦ g z.swap) (ρ.map e) :=
    he.integrable_map_iff.mpr hg
  obtain ⟨hi, h⟩ := pettisRadonProduct_scalarIntegral_left ν μ hswap hgs hsec
  refine ⟨hi, ?_⟩
  rw [he.integral_map] at h
  change (∫ z, (ν.polarDensity z.2 * μ.polarDensity z.1) * g z ∂ρ) =
    ν.scalarIntegral (fun y ↦ μ.scalarIntegral (fun x ↦ g (x, y))) at h
  simpa only [mul_comm (ν.polarDensity _) (μ.polarDensity _)] using h

end RadonProductIntegration

/-- Paper: Lemma C.4.4.1, p. 935. Both outer maps are weakly integrable, and both iterated
weak integrals equal the product integral. On the topological Borel product of the
variations, the product integral has density equal to the product of the polar densities.
For mixed factors with infinite product variation, this density defines the scalar
integral on absolutely integrable tests.
Almost-everywhere scalar measurability implements each measure's completion. -/
theorem pettisWeakIntegral_prod
    (μ : PettisMeasure X) (ν : PettisMeasure Y) [μ.variation.Regular] [ν.variation.Regular]
    (ρ : Measure (X × Y)) (hρ : IsPettisRadonProduct μ.variation ν.variation ρ)
    (f : X × Y → E) (hf : PettisWeaklyIntegrable (.positive ρ) f)
    (hx : ∀ x, PettisIntegrable ν (fun y ↦ f (x, y)))
    (hy : ∀ y, PettisIntegrable μ (fun x ↦ f (x, y))) :
    let weighted := fun z : X × Y ↦ (μ.polarDensity z.1 * ν.polarDensity z.2) • f z
    let fx := fun x ↦ pettisIntegral ν (fun y ↦ f (x, y)) (hx x)
    let fy := fun y ↦ pettisIntegral μ (fun x ↦ f (x, y)) (hy y)
    ∃ hw : PettisWeaklyIntegrable (.positive ρ) weighted,
      ∃ hfx : PettisWeaklyIntegrable μ fx, ∃ hfy : PettisWeaklyIntegrable ν fy,
        pettisWeakIntegral (.positive ρ) weighted hw = pettisWeakIntegral ν fy hfy ∧
        pettisWeakIntegral (.positive ρ) weighted hw = pettisWeakIntegral μ fx hfx := by
  intro weighted fx fy
  have hleft (φ : StrongDual ℂ E) :=
    pettisRadonProduct_scalarIntegral_left μ ν hρ (hf φ) fun x ↦
      (hasPettisIntegral_pettisIntegral ν _ (hx x)).choose φ
  have hright (φ : StrongDual ℂ E) :=
    pettisRadonProduct_scalarIntegral_right μ ν hρ (hf φ) fun y ↦
      (hasPettisIntegral_pettisIntegral μ _ (hy y)).choose φ
  have hφx (φ : StrongDual ℂ E) : (fun x ↦ φ (fx x)) =
      fun x ↦ ν.scalarIntegral (fun y ↦ φ (f (x, y))) :=
    funext fun x ↦ LinearMap.congr_fun (hasPettisIntegral_pettisIntegral ν _ (hx x)).choose_spec φ
  have hφy (φ : StrongDual ℂ E) : (fun y ↦ φ (fy y)) =
      fun y ↦ μ.scalarIntegral (fun x ↦ φ (f (x, y))) :=
    funext fun y ↦ LinearMap.congr_fun (hasPettisIntegral_pettisIntegral μ _ (hy y)).choose_spec φ
  have htest (φ : StrongDual ℂ E) : (fun z ↦ φ (weighted z)) =
      fun z ↦ (μ.polarDensity z.1 * ν.polarDensity z.2) * φ (f z) := by
    funext z
    exact φ.map_smul _ _
  have hw : PettisWeaklyIntegrable (.positive ρ) weighted := by
    intro φ
    change Integrable (fun z ↦ φ (weighted z)) ρ
    rw [htest]
    exact pettisRadonProduct_integrable_mul μ.variation ν.variation hρ (hf φ)
      (measurable_pettisPolarDensity μ) (measurable_pettisPolarDensity ν)
      (μ.norm_polarDensity_ae.mono fun _ h ↦ h.le) (ν.norm_polarDensity_ae.mono fun _ h ↦ h.le)
  have hfx : PettisWeaklyIntegrable μ fx := fun φ ↦ (hφx φ).symm ▸ (hleft φ).1
  have hfy : PettisWeaklyIntegrable ν fy := fun φ ↦ (hφy φ).symm ▸ (hright φ).1
  refine ⟨hw, hfx, hfy, LinearMap.ext fun φ ↦ ?_, LinearMap.ext fun φ ↦ ?_⟩
  · change (∫ z, φ (weighted z) ∂ρ) = ν.scalarIntegral (fun y ↦ φ (fy y))
    rw [htest, hφy]
    exact (hright φ).2
  · change (∫ z, φ (weighted z) ∂ρ) = μ.scalarIntegral (fun x ↦ φ (fx x))
    rw [htest, hφx]
    exact (hleft φ).2

private theorem pettisIntegral_fibre_continuous_hasCompactSupport
    (ν : PettisMeasure Y) [ν.variation.Regular] {f : X × Y → E}
    (hf : Continuous f) (hc : HasCompactSupport f) :
    letI := IsTopologicalAddGroup.rightUniformSpace E
    QuasiCompleteSpace ℂ E →
      ∃ hx : ∀ x, PettisIntegrable ν (fun y ↦ f (x, y)),
        Continuous (fun x ↦ pettisIntegral ν _ (hx x)) ∧
        HasCompactSupport (fun x ↦ pettisIntegral ν _ (hx x)) := by
  intro hE
  let K := Prod.snd '' tsupport f
  have hK : IsCompact K := hc.image continuous_snd
  have hzero (x : X) {y : Y} (hy : y ∉ K) : f (x, y) = 0 :=
    image_eq_zero_of_notMem_tsupport fun h ↦ hy ⟨(x, y), h, rfl⟩
  have hcf (x : X) : HasCompactSupport (fun y ↦ f (x, y)) :=
    hK.of_isClosed_subset (isClosed_tsupport _) <|
      closure_minimal (fun y hy ↦ by by_contra h; exact hy (hzero x h)) hK.isClosed
  let hx (x : X) : PettisIntegrable ν (fun y ↦ f (x, y)) :=
    (pettisIntegrableOnMeasurableSets_of_continuous_hasCompactSupport ν _
      (hf.comp (continuous_const.prodMk continuous_id)) (hcf x) hE).integrable
  let a (x : X) := pettisIntegral ν _ (hx x)
  have ha (x : X) : HasPettisIntegral ν (fun y ↦ f (x, y)) (a x) :=
    hasPettisIntegral_pettisIntegral ν _ (hx x)
  have heval (x : X) (φ : StrongDual ℂ E) :
      φ (a x) = ∫ y, ν.polarDensity y * φ (f (x, y)) ∂ν.variation :=
    (LinearMap.congr_fun (ha x).choose_spec φ).trans
      (ν.scalarIntegral_eq_integral_polarDensity _ ((ha x).choose φ))
  refine ⟨hx, ?_, ?_⟩
  · change Continuous a
    refine continuous_iff_continuousAt.2 fun x ↦ ?_
    rw [ContinuousAt, ← tendsto_sub_nhds_zero_iff]
    refine (PolynormableSpace.hasBasis_zero_ball ℂ E).tendsto_right_iff.mpr ?_
    intro p hp
    let M := (ν.variation K).toReal
    let δ := (M + 1)⁻¹
    have hM : 0 ≤ M := ENNReal.toReal_nonneg
    have hM₁ : 0 < M + 1 := add_pos_of_nonneg_of_pos hM one_pos
    have hδ : 0 < δ := inv_pos.mpr hM₁
    -- A tube around the compact fibre gives a uniform seminorm bound.
    let U : Set (X × Y) := {z | p (f z - f (x, z.2)) < δ}
    have hU : IsOpen U := isOpen_lt
      (hp.comp (hf.sub (hf.comp (continuous_const.prodMk continuous_snd)))) continuous_const
    have hsub : ({x} : Set X) ×ˢ K ⊆ U := by
      rintro ⟨u, y⟩ ⟨hu, _⟩
      change u = x at hu
      subst u
      change p (f (x, y) - f (x, y)) < δ
      rwa [sub_self, map_zero]
    obtain ⟨V, W, hVo, _, hxV, hKW, hVW⟩ :=
      generalized_tube_lemma isCompact_singleton hK hU hsub
    filter_upwards [hVo.mem_nhds (hxV (mem_singleton x))] with u hu
    obtain ⟨φ, hφ, heq⟩ := exists_dual_norm_eq_seminorm p hp (a u - a x)
    have hi (t : X) : Integrable (fun y ↦ ν.polarDensity y * φ (f (t, y))) ν.variation :=
      ((ha t).choose φ).bdd_mul (measurable_pettisPolarDensity ν).aestronglyMeasurable
        (ν.norm_polarDensity_ae.mono fun _ h ↦ h.le)
    have htest : φ (a u - a x) =
        ∫ y, ν.polarDensity y * φ (f (u, y) - f (x, y)) ∂ν.variation := by
      rw [map_sub, heval, heval, ← integral_sub (hi u) (hi x)]
      simp only [map_sub, mul_sub]
    have hbound : ENNReal.ofReal (p (a u - a x)) ≤ ENNReal.ofReal (δ * M) := calc
      _ = ‖∫ y, ν.polarDensity y * φ (f (u, y) - f (x, y)) ∂ν.variation‖ₑ := by
        rw [← heq, ofReal_norm, htest]
      _ ≤ ∫⁻ y, ‖ν.polarDensity y * φ (f (u, y) - f (x, y))‖ₑ ∂ν.variation :=
        eNorm_integral_le_lintegral_eNorm _
      _ ≤ ∫⁻ y, K.indicator (fun _ ↦ ENNReal.ofReal δ) y ∂ν.variation := by
        apply lintegral_mono_ae
        filter_upwards [ν.norm_polarDensity_ae] with y hy
        rw [← ofReal_norm, norm_mul, hy, one_mul]
        by_cases hyK : y ∈ K
        · rw [indicator_of_mem hyK]
          exact ENNReal.ofReal_le_ofReal ((hφ _).trans (hVW ⟨hu, hKW hyK⟩).le)
        · simp only [indicator_of_notMem hyK, hzero u hyK, hzero x hyK, sub_self, map_zero,
            norm_zero, ENNReal.ofReal_zero, le_rfl]
      _ = _ := by
        rw [lintegral_indicator hK.measurableSet, setLIntegral_const,
          ENNReal.ofReal_mul hδ.le, ENNReal.ofReal_toReal hK.measure_ne_top]
    apply p.mem_ball_zero.mpr
    have hle := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hδ.le hM)).mp hbound
    calc
      p (a u - a x) ≤ δ * M := hle
      _ < δ * (M + 1) := mul_lt_mul_of_pos_left (lt_add_one M) hδ
      _ = 1 := inv_mul_cancel₀ hM₁.ne'
  · change HasCompactSupport a
    let L := Prod.fst '' tsupport f
    have hL : IsCompact L := hc.image continuous_fst
    apply hL.of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ hL.isClosed
    intro x hx'
    by_contra h
    apply hx'
    let := polynormableSpace_separatingDual ℂ E
    apply SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℂ)
    intro φ
    have hz (y : Y) : f (x, y) = 0 :=
      image_eq_zero_of_notMem_tsupport fun hxy ↦ h ⟨(x, y), hxy, rfl⟩
    simp [heval, hz]

/-- Paper: Remark C.4.4.2, p. 936. A continuous compactly supported function with
quasi-complete target has represented integrals on every fibre. These define continuous
compactly supported maps in the original topology. Their outer integrals and the product
integral are represented by the same vector. -/
theorem exists_hasPettisIntegral_prod_of_continuous_hasCompactSupport
    (μ : PettisMeasure X) (ν : PettisMeasure Y) [μ.variation.Regular] [ν.variation.Regular]
    (ρ : Measure (X × Y)) (hρ : IsPettisRadonProduct μ.variation ν.variation ρ)
    (f : X × Y → E) (hf : Continuous f) (hc : HasCompactSupport f) :
    letI := IsTopologicalAddGroup.rightUniformSpace E
    QuasiCompleteSpace ℂ E →
      ∃ (fx : CompactlySupportedContinuousMap X E) (fy : CompactlySupportedContinuousMap Y E),
        (∀ x, HasPettisIntegral ν (fun y ↦ f (x, y)) (fx x)) ∧
        (∀ y, HasPettisIntegral μ (fun x ↦ f (x, y)) (fy y)) ∧
        ∃ a : E, HasPettisIntegral μ fx a ∧ HasPettisIntegral ν fy a ∧
          HasPettisIntegral (.positive ρ)
            (fun z ↦ (μ.polarDensity z.1 * ν.polarDensity z.2) • f z) a := by
  intro hE
  let : BorelSpace (X × Y) := ⟨rfl⟩
  let : ρ.Regular := hρ.1
  obtain ⟨hx, hxc, hxK⟩ := pettisIntegral_fibre_continuous_hasCompactSupport ν hf hc hE
  obtain ⟨hy, hyc, hyK⟩ := pettisIntegral_fibre_continuous_hasCompactSupport
    (X := Y) (Y := X) μ (hf.comp continuous_swap) (hc.comp_homeomorph (Homeomorph.prodComm Y X)) hE
  let fx : CompactlySupportedContinuousMap X E := ⟨⟨_, hxc⟩, hxK⟩
  let fy : CompactlySupportedContinuousMap Y E := ⟨⟨_, hyc⟩, hyK⟩
  have hfweak : PettisWeaklyIntegrable (.positive ρ) f := fun φ ↦
    show Integrable (fun z ↦ φ (f z)) ρ from
      (φ.continuous.comp hf).integrable_of_hasCompactSupport (hc.comp_left φ.map_zero)
  obtain ⟨hw, _, hfy, hprodY, hprodX⟩ := pettisWeakIntegral_prod μ ν ρ hρ f hfweak hx hy
  obtain ⟨a, ha⟩ := (pettisIntegrableOnMeasurableSets_of_continuous_hasCompactSupport μ fx
    fx.continuous fx.hasCompactSupport hE).integrable
  have hrep := ha.choose_spec.trans hprodX.symm
  exact ⟨fx, fy, fun x ↦ hasPettisIntegral_pettisIntegral ν _ (hx x),
    fun y ↦ hasPettisIntegral_pettisIntegral μ _ (hy y),
    a, ha, ⟨hfy, hrep.trans hprodY⟩, ⟨hw, hrep⟩⟩

end Fubini

section Weil

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
variable {H : Subgroup G}

local instance pettisWeilQuotientMeasurableSpace : MeasurableSpace (G ⧸ H) := borel _

-- Theorem C.4.4.3 is weilQuotientMeasure_existsUnique and weilQuotientIntegral_L1
-- from §D.1.2, with the exceptional set in the L¹ formula measured on the quotient.

/-- Paper: Lemma C.4.4.4, p. 938. For a Haar-measurable function whose nonzero set
is a countable union of measurable sets of finite measure, finiteness of the iterated
norm integral implies integrability on the group and Weil's formula. -/
theorem integrable_of_weilNormIntegral_of_sigmaFinite_support
    (hH : IsClosed (H : Set G)) (μG : Measure G) (μH : Measure H) (ν : Measure (G ⧸ H))
    [μG.IsHaarMeasure] [μG.Regular] [μH.IsHaarMeasure] [μH.Regular]
    (hν : IsWeilQuotientMeasure H μG μH ν) {f : G → ℂ} (hf : AEMeasurable f μG)
    (hs : ∃ s : ℕ → Set G, (∀ n, NullMeasurableSet (s n) μG ∧ μG (s n) < ∞) ∧
      Function.support f = ⋃ n, s n)
    (hfin : (∫⁻ q, ∫⁻ h : H, ‖f (q.out * (h : G))‖ₑ ∂μH ∂ν) < ∞) :
    Integrable f μG ∧ (∫ x, f x ∂μG) = ∫ q, lcaCosetIntegral H μH f q ∂ν := by
  obtain ⟨s, hs, hcover⟩ := hs
  let S := Function.support f
  have hSm : NullMeasurableSet S μG := by
    change NullMeasurableSet (Function.support f) μG
    rw [hcover]
    exact NullMeasurableSet.iUnion (fun n ↦ (hs n).1)
  let : SigmaFinite (μG.restrict S) := by
    refine ⟨⟨⟨fun n ↦ s n ∪ Sᶜ, fun _ ↦ trivial, fun n ↦ ?_, ?_⟩⟩⟩
    · rw [Measure.restrict_apply₀' hSm, union_inter_distrib_right, compl_inter_self, union_empty]
      exact (measure_mono inter_subset_left).trans_lt (hs n).2
    · rw [← iUnion_union, ← hcover]
      exact union_compl_self S
  exact integrable_of_weilNormIntegral_of_sigmaFinite_restrict H hH μG μH ν hν hf
    (by simpa only [eNorm_eq_nnNorm] using hfin)

/-- Paper: Lemma C.4.4.5(1)–(2), p. 938. Pettis integrable coset sections of
a weakly integrable function descend to a unique weakly integrable quotient
function. Its weak integral equals the original weak integral. -/
theorem existsUnique_pettisWeakIntegral_weil
    {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℂ E] [PolynormableSpace ℂ E] [T2Space E]
    (hH : IsClosed (H : Set G)) {μG : Measure G} {μH : Measure H}
    {ν : Measure (G ⧸ H)} [μG.IsHaarMeasure] [μG.Regular] [μH.IsHaarMeasure] [μH.Regular]
    (hν : IsWeilQuotientMeasure H μG μH ν) (f : G → E)
    (hf : PettisWeaklyIntegrable (.positive μG) f)
    (hsec : ∀ g : G, PettisIntegrable (.positive μH) (fun h : H ↦ f (g * h))) :
    ∃! F : G ⧸ H → E,
      (∀ g : G, F (QuotientGroup.mk g) =
        pettisIntegral (.positive μH) (fun h : H ↦ f (g * h)) (hsec g)) ∧
      ∃ hF : PettisWeaklyIntegrable (.positive ν) F,
        pettisWeakIntegral (.positive μG) f hf = pettisWeakIntegral (.positive ν) F hF := by
  let F (q : G ⧸ H) :=
    pettisIntegral (.positive μH) (fun h : H ↦ f (q.out * h)) (hsec q.out)
  have hscalar (g : G) (φ : StrongDual ℂ E) :
      φ (pettisIntegral (.positive μH) (fun h : H ↦ f (g * h)) (hsec g)) =
        ∫ h : H, φ (f (g * h)) ∂μH := by
    obtain ⟨_, heq⟩ := hasPettisIntegral_pettisIntegral (.positive μH) _ (hsec g)
    exact LinearMap.congr_fun heq φ
  have hF_scalar (φ : StrongDual ℂ E) :
      (fun q ↦ φ (F q)) = lcaCosetIntegral H μH (fun g ↦ φ (f g)) :=
    funext fun q ↦ hscalar q.out φ
  have hF_mk (g : G) : F (QuotientGroup.mk g) =
      pettisIntegral (.positive μH) (fun h : H ↦ f (g * h)) (hsec g) := by
    let := polynormableSpace_separatingDual ℂ E
    refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).2 fun φ ↦ ?_
    have hg : Integrable (fun h : H ↦ φ (f (g * h))) μH :=
      (hasPettisIntegral_pettisIntegral (.positive μH) _ (hsec g)).choose φ
    rw [congrFun (hF_scalar φ) (QuotientGroup.mk g), hscalar]
    exact lcaCosetIntegral_mk H μH (fun x ↦ φ (f x)) g hg
  have hweil (φ : StrongDual ℂ E) := weilQuotientIntegral_L1 H hH μG μH ν hν (hf φ)
  have hF : PettisWeaklyIntegrable (.positive ν) F := by
    intro φ
    change Integrable (fun q ↦ φ (F q)) ν
    rw [hF_scalar]
    exact (hweil φ).2.1
  refine ⟨F, ⟨hF_mk, hF, LinearMap.ext fun φ ↦ ?_⟩, ?_⟩
  · change (∫ g, φ (f g) ∂μG) = ∫ q, φ (F q) ∂ν
    rw [hF_scalar]
    exact (hweil φ).2.2
  · rintro F' ⟨hF'_mk, _⟩
    funext q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    exact (hF'_mk g).trans (hF_mk g).symm

end Weil

end RiemannMasullo
