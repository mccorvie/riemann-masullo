module

public import RiemannMasullo.AppC_LCTVS.Sec4
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Compactness.Paracompact
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import RiemannMasullo.ForMathlib.Topology.ContinuousMap.CompactlySupported
public import Mathlib.Topology.Sets.Compacts
public import RiemannMasullo.ForMathlib.Topology.UniformSpace.CompactConvergence
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Data.Finsupp.ToDFinsupp
import RiemannMasullo.ForMathlib.Analysis.Calculus.FDeriv.Partial
import RiemannMasullo.ForMathlib.Analysis.Calculus.Deriv.Weak
import RiemannMasullo.ForMathlib.Analysis.Normed.Module.Seminorm.DirectSum
import RiemannMasullo.ForMathlib.Topology.Compactness.LocallyCompact
import RiemannMasullo.ForMathlib.Topology.Compactness.Paracompact
import RiemannMasullo.ForMathlib.Topology.ContinuousMap.LocallyConvex
import RiemannMasullo.ForMathlib.Topology.ContinuousMap.Sigma
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import RiemannMasullo.ForMathlib.Analysis.LocallyConvex.HahnBanach

/-!
# Vector-valued continuous and differentiable functions

Masullo, Appendix C, §C.5.1. Mathlib supplies topological support, compactly supported
continuous maps as a vector space, and the compact-open topology on continuous maps.
The topology of the compactly supported space is specified explicitly.
-/

@[expose] public noncomputable section

open Bornology Filter Function MeasureTheory Set TopologicalSpace Topology
open scoped CompactlySupported DirectSum ContDiff

namespace RiemannMasullo

section CompactSupport

variable {X E : Type*} [TopologicalSpace X] [AddCommGroup E] [Module ℂ E]
  [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℂ E]

/-- Paper: §C.5.1, p. 940. The extension by zero at infinity is continuous there
exactly when the function is uniformly small outside some compact set for each tolerance. -/
theorem continuousAt_zeroExtension_infty_iff [T2Space X] [LocallyCompactSpace X] (f : C(X, ℂ)) :
    ContinuousAt (fun z : OnePoint X ↦ z.elim 0 f) OnePoint.infty ↔
      ∀ ε : ℝ, 0 < ε → ∃ K : Set X, IsCompact K ∧ ∀ x ∉ K, ‖f x‖ < ε := by
  rw [OnePoint.continuousAt_infty', coclosedCompact_eq_cocompact]
  change Tendsto (fun x : X ↦ f x) (cocompact X) (𝓝 (0 : ℂ)) ↔ _
  rw [hasBasis_cocompact.tendsto_iff Metric.nhds_basis_ball]
  simp only [mem_compl_iff, Metric.mem_ball, dist_zero_right]

/-- Paper: Definition C.5.1.1, p. 942. The fixed-support stage consists of compactly
supported continuous maps that vanish off the given compact set. -/
def compactSupportStage (K : Compacts X) : Submodule ℂ C_c(X, E) :=
  ⨅ (x : X) (_ : x ∉ (K : Set X)), LinearMap.ker
    ({ toFun := fun f ↦ f x
       map_add' := fun f g ↦ CompactlySupportedContinuousMap.add_apply x f g
       map_smul' := fun c f ↦ CompactlySupportedContinuousMap.smul_apply c f x } : C_c(X, E) →ₗ[ℂ] E)

/-- Paper: Definition C.5.1.1, p. 942. On a fixed-support stage, uniform convergence
is induced by restriction to the compact set, where the compact-open topology is uniform. -/
@[instance_reducible]
def compactSupportStageTopology (K : Compacts X) :
    TopologicalSpace (compactSupportStage (E := E) K) :=
  TopologicalSpace.induced
    (fun f : compactSupportStage (E := E) K ↦ f.val.toContinuousMap.comp
      (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(K : Set X), X))) inferInstance

/-- Paper: Definition C.5.1.1, p. 942. The topology on compactly supported maps is
the final locally convex topology of the compact support stages with uniform convergence. -/
@[instance_reducible]
def compactSupportLCTopology (X E : Type*) [TopologicalSpace X] [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℂ E] :
    TopologicalSpace C_c(X, E) :=
  letI (K : Compacts X) : TopologicalSpace (compactSupportStage (E := E) K) :=
    compactSupportStageTopology K
  locallyConvexFinalTopology (fun K : Compacts X ↦ (compactSupportStage (E := E) K).subtype)

variable [T2Space X] [LocallyCompactSpace X] [T2Space E] [PolynormableSpace ℂ E]

/-- Paper: Definition C.5.1.1, p. 942. For a compact set in a Hausdorff space, vanishing
off the set is equivalent to having topological support contained in it. -/
theorem mem_compactSupportStage_iff (K : Compacts X) (f : C_c(X, E)) :
    f ∈ compactSupportStage K ↔ tsupport (f : X → E) ⊆ (K : Set X) := by
  rw [tsupport, K.isCompact.isClosed.closure_subset_iff, Function.support_subset_iff']
  simp only [compactSupportStage, Submodule.mem_iInf, LinearMap.mem_ker]
  rfl

/-- Paper: Definition C.5.1.1, p. 942. Whole-space restriction on a compact domain
identifies the fixed-support topology with the topology on continuous maps. -/
theorem compactSupportStageTopology_univ [CompactSpace X] :
    let K : Compacts X := ⟨univ, isCompact_univ⟩
    compactSupportStageTopology (E := E) K =
      TopologicalSpace.induced
        (fun f : compactSupportStage (E := E) K ↦ f.val.toContinuousMap) inferInstance := by
  intro K
  let restrictUniv : C(X, E) ≃ₜ C(↥(univ : Set X), E) :=
    (Homeomorph.Set.univ X).symm.arrowCongr (Homeomorph.refl E)
  change TopologicalSpace.induced
    (restrictUniv ∘ fun f : compactSupportStage (E := E) K ↦ f.val.toContinuousMap) _ = _
  rw [← induced_compose, ← restrictUniv.isInducing.eq_induced]

private theorem isEmbedding_compactSupportStage_toContinuousMap (K : Compacts X) :
    letI := compactSupportStageTopology (E := E) K
    IsEmbedding (fun f : compactSupportStage (E := E) K ↦ f.val.toContinuousMap) := by
  let := compactSupportStageTopology (E := E) K
  let inclusion (f : compactSupportStage (E := E) K) := f.val.toContinuousMap
  have hCont : Continuous inclusion := by
    apply ContinuousMap.continuous_compactOpen.mpr
    intro L hL U hU
    let val : ↥(K : Set X) → X := Subtype.val
    let restrict : compactSupportStage (E := E) K → C(↥(K : Set X), E) :=
      fun f ↦ f.val.toContinuousMap.comp ⟨val, continuous_subtype_val⟩
    have hRestrict : Continuous restrict := continuous_induced_dom
    have hPreimage : IsCompact (val ⁻¹' L) :=
      K.isCompact.isClosed.isClosedEmbedding_subtypeVal.isCompact_preimage hL
    have hZero (f : compactSupportStage (E := E) K) {x : X} (hx : x ∉ (K : Set X)) :
        f.val x = 0 :=
      image_eq_zero_of_notMem_tsupport fun hs ↦
        hx ((mem_compactSupportStage_iff K f.val).mp f.property hs)
    -- Off the supporting set, the compact-open condition only tests the value zero.
    have hMapsTo (f : compactSupportStage (E := E) K) :
        MapsTo (inclusion f) L U ↔
          MapsTo (restrict f) (val ⁻¹' L) U ∧
            ∀ x ∈ L, x ∉ (K : Set X) → (0 : E) ∈ U := by
      constructor
      · intro hf
        refine ⟨fun x hx ↦ hf hx, fun x hx hxK ↦ ?_⟩
        rw [← hZero f hxK]
        exact hf hx
      · rintro ⟨hf, hOutside⟩ x hx
        change f.val x ∈ U
        by_cases hxK : x ∈ (K : Set X)
        · exact hf (show ⟨x, hxK⟩ ∈ val ⁻¹' L from hx)
        · rw [hZero f hxK]
          exact hOutside x hx hxK
    simp_rw [hMapsTo]
    exact ((ContinuousMap.isOpen_setOfPred_mapsTo hPreimage hU).preimage hRestrict).inter
      isOpen_const
  let val : C(↥(K : Set X), X) := ⟨Subtype.val, continuous_subtype_val⟩
  refine ⟨IsInducing.of_comp hCont (ContinuousMap.continuous_precomp val) ⟨rfl⟩, ?_⟩
  intro f g h
  exact Subtype.ext (DFunLike.ext _ _ fun x ↦ congrArg (fun u : C(X, E) ↦ u x) h)

/-- Paper: Definition C.5.1.1, p. 942. For compact X, the inductive limit topology
agrees with the topology induced by the inclusion into continuous maps. -/
theorem compactSupportLCTopology_of_compact [CompactSpace X] :
    compactSupportLCTopology X E =
      TopologicalSpace.induced (CompactlySupportedContinuousMap.toContinuousMap :
        C_c(X, E) → C(X, E)) inferInstance := by
  let inclusion : C_c(X, E) →ₗ[ℂ] C(X, E) :=
    { toFun := CompactlySupportedContinuousMap.toContinuousMap
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let : TopologicalSpace C_c(X, E) := induced inclusion inferInstance
  let := polynormableSpace_continuousMap ℂ X E
  let : PolynormableSpace ℂ C_c(X, E) := PolynormableSpace.induced inclusion
  let (K : Compacts X) := compactSupportStageTopology (E := E) K
  have hStage (K : Compacts X) : Continuous (compactSupportStage (E := E) K).subtype :=
    continuous_induced_rng.mpr (isEmbedding_compactSupportStage_toContinuousMap (E := E) K).continuous
  -- Every map belongs to the whole-space stage.
  let K : Compacts X := ⟨univ, isCompact_univ⟩
  let lift : C_c(X, E) → compactSupportStage (E := E) K :=
    fun f ↦ ⟨f, (mem_compactSupportStage_iff K f).mpr (subset_univ _)⟩
  have hLift : Continuous lift := by
    change Continuous[_, compactSupportStageTopology (E := E) K] lift
    rw [compactSupportStageTopology_univ]
    exact continuous_induced_rng.mpr continuous_induced_dom
  have hContinuous : (fun p : Seminorm ℂ C_c(X, E) ↦
      ∀ K, Continuous (p ∘ (compactSupportStage (E := E) K).subtype)) =
      (fun p : Seminorm ℂ C_c(X, E) ↦ Continuous p) := by
    funext p
    exact propext ⟨fun hp ↦ (hp K).comp hLift, fun hp K ↦ hp.comp (hStage K)⟩
  change (SeminormFamily.moduleFilterBasis
    (Subtype.val : {p : Seminorm ℂ C_c(X, E) //
      ∀ K, Continuous (p ∘ (compactSupportStage (E := E) K).subtype)} → _)).topology =
    induced inclusion inferInstance
  rw [hContinuous]
  exact (PolynormableSpace.withSeminorms ℂ C_c(X, E)).withSeminorms_eq.symm

section

omit [T2Space X] [LocallyCompactSpace X] [T2Space E]

omit [PolynormableSpace ℂ E] in
private theorem continuous_of_continuous_comp_compactSupportStage
    {F : Type*} [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [PolynormableSpace ℂ F]
    (f : C_c(X, E) →ₗ[ℂ] F)
    (hf : ∀ K : Compacts X, Continuous[compactSupportStageTopology (E := E) K, _]
      (f ∘ (compactSupportStage (E := E) K).subtype)) :
    Continuous[compactSupportLCTopology X E, _] f := by
  let := compactSupportLCTopology X E
  let (K : Compacts X) := compactSupportStageTopology (E := E) K
  let P : SeminormFamily ℂ C_c(X, E)
      {p : Seminorm ℂ C_c(X, E) // ∀ K : Compacts X,
        Continuous (p ∘ (compactSupportStage (E := E) K).subtype)} := Subtype.val
  have hP : WithSeminorms P := ⟨rfl⟩
  have := hP.isTopologicalAddGroup
  apply (PolynormableSpace.withSeminorms ℂ F).continuous_of_continuous_comp
  intro p
  exact hP.continuous_seminorm ⟨p.val.comp f, fun K ↦ p.property.comp (hf K)⟩

omit [PolynormableSpace ℂ E] in
private theorem continuous_compactSupportStage_eval (K : Compacts X) (x : X) :
    Continuous[compactSupportStageTopology (E := E) K, _]
      (fun f : compactSupportStage (E := E) K ↦ f.val x) := by
  let := compactSupportStageTopology (E := E) K
  by_cases hx : x ∈ (K : Set X)
  · let restrict (f : compactSupportStage (E := E) K) : C(↥(K : Set X), E) :=
      f.val.toContinuousMap.comp ⟨Subtype.val, continuous_subtype_val⟩
    have hr : Continuous restrict := continuous_induced_dom
    exact (continuous_eval_const (⟨x, hx⟩ : ↥(K : Set X))).comp hr
  · apply continuous_const.congr
    intro f
    have hf := f.property
    simp only [compactSupportStage, Submodule.mem_iInf, LinearMap.mem_ker] at hf
    exact (hf x hx).symm

private theorem continuous_compactSupport_eval (x : X) :
    Continuous[compactSupportLCTopology X E, _] (fun f : C_c(X, E) ↦ f x) := by
  let ev : C_c(X, E) →ₗ[ℂ] E :=
    { toFun := fun f ↦ f x
      map_add' := fun f g ↦ CompactlySupportedContinuousMap.add_apply x f g
      map_smul' := fun c f ↦ CompactlySupportedContinuousMap.smul_apply c f x }
  exact continuous_of_continuous_comp_compactSupportStage ev
    (fun K ↦ continuous_compactSupportStage_eval K x)

end

/-- Paper: Definition C.5.1.1, p. 942. Continuous seminorms generate the locally
convex inductive limit topology on compactly supported maps. -/
theorem compactSupportLCTopology_polynormable :
    letI := compactSupportLCTopology X E
    PolynormableSpace ℂ C_c(X, E) := by
  let := compactSupportLCTopology X E
  let (K : Compacts X) := compactSupportStageTopology (E := E) K
  let P : SeminormFamily ℂ C_c(X, E)
      {p : Seminorm ℂ C_c(X, E) // ∀ K : Compacts X,
        Continuous (p ∘ (compactSupportStage (E := E) K).subtype)} := Subtype.val
  exact (show WithSeminorms P from ⟨rfl⟩).toPolynormableSpace

/-- Paper: Lemma C.5.1.3(1), p. 942. The inductive limit topology on compactly supported
continuous maps is Hausdorff. -/
theorem compactSupportLCTopology_t2 :
    @T2Space C_c(X, E) (compactSupportLCTopology X E) := by
  let := compactSupportLCTopology X E
  exact T2Space.of_injective_continuous (f := fun f : C_c(X, E) ↦ (f : X → E))
    DFunLike.coe_injective (continuous_pi fun x ↦ continuous_compactSupport_eval x)

/-- Paper: Remark C.5.1.2, p. 942. Inclusion of the inductive limit into the
compact-open continuous-map space is continuous. -/
theorem continuous_compactSupport_toContinuousMap :
    Continuous[compactSupportLCTopology X E, _]
      (CompactlySupportedContinuousMap.toContinuousMap : C_c(X, E) → C(X, E)) := by
  let (K : Compacts X) := compactSupportStageTopology (E := E) K
  let := polynormableSpace_continuousMap ℂ X E
  let inclusion : C_c(X, E) →ₗ[ℂ] C(X, E) :=
    { toFun := CompactlySupportedContinuousMap.toContinuousMap
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact continuous_of_continuous_comp_compactSupportStage inclusion
    (fun K ↦ (isEmbedding_compactSupportStage_toContinuousMap (E := E) K).continuous)

/-- Paper: Lemma C.5.1.3(1), p. 942. The fixed-support stage embeds with its
uniform-convergence topology into the inductive limit. -/
theorem isEmbedding_compactSupportStage (K : Compacts X) :
    letI := compactSupportLCTopology X E
    letI := compactSupportStageTopology (E := E) K
    IsEmbedding ((compactSupportStage (E := E) K).subtype : _ → C_c(X, E)) := by
  let := compactSupportLCTopology X E
  let (L : Compacts X) := compactSupportStageTopology (E := E) L
  let restrict : compactSupportStage (E := E) K →ₗ[ℂ] C(↥(K : Set X), E) :=
    { toFun := fun f ↦ f.val.toContinuousMap.comp ⟨Subtype.val, continuous_subtype_val⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have := isTopologicalAddGroup_induced restrict
  let P : SeminormFamily ℂ C_c(X, E)
      {p : Seminorm ℂ C_c(X, E) // ∀ L : Compacts X,
        Continuous (p ∘ (compactSupportStage (E := E) L).subtype)} := Subtype.val
  have hP : WithSeminorms P := ⟨rfl⟩
  refine IsEmbedding.of_comp (hP.continuous_of_continuous_comp _ fun p ↦ p.property K)
    (continuous_compactSupport_toContinuousMap (X := X) (E := E)) ?_
  exact isEmbedding_compactSupportStage_toContinuousMap K

/-- Paper: Lemma C.5.1.3(1), p. 942. The continuous maps supported in a fixed compact
set form a closed subset in the inductive limit topology. -/
theorem isClosed_compactSupportStage (K : Compacts X) :
    letI := compactSupportLCTopology X E
    IsClosed (compactSupportStage (E := E) K : Set C_c(X, E)) := by
  let := compactSupportLCTopology X E
  simp only [compactSupportStage, Submodule.coe_iInf]
  exact isClosed_iInter fun x ↦ isClosed_iInter fun _ ↦
    isClosed_eq (continuous_compactSupport_eval (E := E) x) continuous_const

private theorem continuous_compactSupport_of_mem_stage {A : Type*} [TopologicalSpace A]
    (f : A → C_c(X, E)) (K : Compacts X) (hK : ∀ a, f a ∈ compactSupportStage K)
    (hf : Continuous (fun a ↦ (f a).toContinuousMap)) :
    Continuous[_, compactSupportLCTopology X E] f := by
  let := compactSupportLCTopology X E
  let := compactSupportStageTopology (E := E) K
  let lift (a : A) : compactSupportStage (E := E) K := ⟨f a, hK a⟩
  have hlift : Continuous lift :=
    (isEmbedding_compactSupportStage_toContinuousMap (E := E) K).isInducing.continuous_iff.mpr hf
  exact (isEmbedding_compactSupportStage (E := E) K).continuous.comp hlift

omit [T2Space X] [LocallyCompactSpace X] [T2Space E] [PolynormableSpace ℂ E] in
private theorem mem_compactSupportStage_iff_eq_zero (K : Compacts X) (f : C_c(X, E)) :
    f ∈ compactSupportStage K ↔ ∀ x ∉ (K : Set X), f x = 0 := by
  simp only [compactSupportStage, Submodule.mem_iInf, LinearMap.mem_ker]
  rfl

private theorem continuous_compactSupport_sigma_restrict_stage {I : Type*} (Y : I → Type*)
    [∀ i, TopologicalSpace (Y i)] [∀ i, T2Space (Y i)] [∀ i, LocallyCompactSpace (Y i)]
    (K : Compacts (Σ i, Y i)) (i : I) (r : compactSupportStage (E := E) K → C_c(Y i, E))
    (hr : ∀ f y, r f y = f.val ⟨i, y⟩) :
    Continuous[compactSupportStageTopology K, compactSupportLCTopology (Y i) E] r := by
  let := compactSupportStageTopology (E := E) K
  let L : Compacts (Y i) := ⟨Sigma.mk i ⁻¹' (K : Set (Σ j, Y j)),
    IsClosedEmbedding.sigmaMk.isCompact_preimage K.isCompact⟩
  apply continuous_compactSupport_of_mem_stage r L
  · intro f
    apply (mem_compactSupportStage_iff_eq_zero L _).2
    intro y hy
    rw [hr]
    exact (mem_compactSupportStage_iff_eq_zero K _).1 f.property _ hy
  · have hc := (ContinuousMap.continuous_precomp
      (⟨Sigma.mk i, continuous_sigmaMk⟩ : C(Y i, (Σ j, Y j)))).comp
        (isEmbedding_compactSupportStage_toContinuousMap (E := E) K).continuous
    exact hc.congr fun f ↦ ContinuousMap.ext fun y ↦ (hr f y).symm

private theorem continuous_compactSupport_sigma_single {I : Type*} (Y : I → Type*)
    [∀ i, TopologicalSpace (Y i)] [∀ i, T2Space (Y i)] [∀ i, LocallyCompactSpace (Y i)]
    (j : I) (T : C_c(Y j, E) →ₗ[ℂ] C_c((Σ i, Y i), E))
    (hsame : ∀ f y, T f ⟨j, y⟩ = f y)
    (hother : ∀ f i, i ≠ j → ∀ y, T f ⟨i, y⟩ = 0) :
    Continuous[compactSupportLCTopology (Y j) E, compactSupportLCTopology (Σ i, Y i) E] T := by
  let := compactSupportLCTopology (Σ i, Y i) E
  have := compactSupportLCTopology_polynormable (X := Σ i, Y i) (E := E)
  apply continuous_of_continuous_comp_compactSupportStage
  intro K
  let := compactSupportStageTopology (E := E) K
  let L : Compacts (Σ i, Y i) :=
    ⟨Sigma.mk j '' (K : Set (Y j)), K.isCompact.image continuous_sigmaMk⟩
  apply continuous_compactSupport_of_mem_stage _ L
  · intro f
    apply (mem_compactSupportStage_iff_eq_zero L _).2
    rintro ⟨i, y⟩ hy
    by_cases hij : i = j
    · subst i
      rw [Function.comp_apply, hsame]
      exact (mem_compactSupportStage_iff_eq_zero K _).1 f.property y (fun h ↦ hy ⟨y, h, rfl⟩)
    · exact hother f.val i hij y
  · apply continuous_continuousMap_sigma_of_components
    intro i
    by_cases hij : i = j
    · subst i
      apply (isEmbedding_compactSupportStage_toContinuousMap (E := E) K).continuous.congr
      intro f
      exact ContinuousMap.ext fun y ↦ (hsame f.val y).symm
    · apply (continuous_const (y := (0 : C(Y i, E)))).congr
      intro f
      exact ContinuousMap.ext fun y ↦ (hother f.val i hij y).symm

/-- Paper: Lemma C.5.1.3(2), p. 942. Restriction to each summand identifies compactly
supported maps on a topological disjoint union with the locally convex direct sum. -/
theorem compactSupport_sigma {I : Type*} (Y : I → Type*) [∀ i, TopologicalSpace (Y i)]
    [∀ i, T2Space (Y i)] [∀ i, LocallyCompactSpace (Y i)] :
    letI := compactSupportLCTopology (Σ i, Y i) E
    letI (i : I) := compactSupportLCTopology (Y i) E
    letI : DecidableEq I := Classical.decEq I
    letI := locallyConvexFinalTopology (DirectSum.lof ℂ I (fun i ↦ C_c(Y i, E)))
    ∃ e : C_c((Σ i, Y i), E) ≃L[ℂ] (⨁ i, C_c(Y i, E)),
      ∀ f i y, (e f i) y = f ⟨i, y⟩ := by
  classical
  let := compactSupportLCTopology (Σ i, Y i) E
  let (i : I) := compactSupportLCTopology (Y i) E
  let D := ⨁ i, C_c(Y i, E)
  let lof := DirectSum.lof ℂ I (fun i ↦ C_c(Y i, E))
  let : TopologicalSpace D := locallyConvexFinalTopology lof
  let P : SeminormFamily ℂ D {p : Seminorm ℂ D // ∀ i, Continuous (p ∘ lof i)} := Subtype.val
  have hP : WithSeminorms P := ⟨rfl⟩
  have := hP.toPolynormableSpace
  have := hP.isTopologicalAddGroup
  let (i : I) := compactSupportLCTopology_polynormable (X := Y i) (E := E)
  let (i : I) := PolynormableSpace.isTopologicalAddGroup ℂ C_c(Y i, E)
  have hlof (i : I) : Continuous (lof i) := hP.continuous_of_continuous_comp _ fun p ↦ p.property i
  obtain ⟨e, he⟩ := exists_compactSupport_sigma_linearEquiv ℂ Y E
  have forward : Continuous e := by
    apply continuous_of_continuous_comp_compactSupportStage e.toLinearMap
    intro K
    let := compactSupportStageTopology (E := E) K
    obtain ⟨s, t, hs, _, hst⟩ := K.isCompact.sigma_exists_finite_sigma_eq
    -- A compact stage meets only finitely many components.
    have hsupp (f : compactSupportStage (E := E) K) : (e f.val).support ⊆ hs.toFinset := by
      intro i hi
      by_contra hout
      apply DFinsupp.mem_support_iff.mp hi
      apply DFunLike.ext
      intro y
      rw [he]
      apply (mem_compactSupportStage_iff_eq_zero K _).1 f.property
      exact fun hk ↦ hout (hs.mem_toFinset.mpr ((hst.symm ▸ hk : ⟨i, y⟩ ∈ s.sigma t).1))
    apply (continuous_finsetSum hs.toFinset (fun i _ ↦ (hlof i).comp
      (continuous_compactSupport_sigma_restrict_stage Y K i (fun f ↦ e f.val i)
        (fun f y ↦ he f.val i y)))).congr
    intro f
    calc
      ∑ i ∈ hs.toFinset, lof i (e f.val i) =
          ∑ i ∈ (e f.val).support, lof i (e f.val i) :=
        (Finset.sum_subset (hsupp f) (fun i _ hi ↦ by
          rw [DFinsupp.notMem_support_iff.mp hi, map_zero])).symm
      _ = e f.val := DirectSum.sum_support_of _
  have hinv (g : D) (i : I) (y : Y i) : e.symm g ⟨i, y⟩ = g i y := by
    rw [← he, e.apply_symm_apply]
  have backward : Continuous e.symm := by
    have := compactSupportLCTopology_polynormable (X := Σ i, Y i) (E := E)
    apply (PolynormableSpace.withSeminorms ℂ C_c((Σ i, Y i), E)).continuous_of_continuous_comp
      e.symm.toLinearMap
    intro p
    apply hP.continuous_seminorm ⟨p.val.comp e.symm.toLinearMap, fun j ↦ ?_⟩
    apply p.property.comp (continuous_compactSupport_sigma_single Y j
      (e.symm.toLinearMap.comp (lof j)) (fun f y ↦ ?_) (fun f i hi y ↦ ?_))
    · change e.symm (lof j f) ⟨j, y⟩ = f y
      rw [hinv, DirectSum.lof_apply]
    · change e.symm (lof j f) ⟨i, y⟩ = 0
      rw [hinv, show lof j f i = 0 from DFinsupp.single_eq_of_ne hi]
      rfl
  exact ⟨⟨e, forward, backward⟩, he⟩

omit [T2Space X] [LocallyCompactSpace X] [T2Space E] [PolynormableSpace ℂ E] in
/-- Along a sequence visiting each compact set finitely often, a single continuous seminorm
dominates any prescribed sequence of continuous evaluation seminorms. -/
private theorem exists_compactSupport_seminorm_dominating_evals (x : ℕ → X)
    (hx : ∀ K : Set X, IsCompact K → (x ⁻¹' K).Finite)
    (q : ℕ → Seminorm ℂ E) (hq : ∀ n, Continuous (q n)) :
    ∃ Q : Seminorm ℂ C_c(X, E), Continuous[compactSupportLCTopology X E, _] Q ∧
      ∀ (f : C_c(X, E)) n, q n (f (x n)) ≤ Q f := by
  classical
  let := compactSupportLCTopology X E
  let (K : Compacts X) := compactSupportStageTopology (E := E) K
  have hfin (f : C_c(X, E)) : (support fun n ↦ f (x n)).Finite :=
    (hx _ f.hasCompactSupport).subset fun _ hn ↦ subset_tsupport f hn
  -- Compact support makes the evaluation sequence a vector in the algebraic direct sum.
  let v : C_c(X, E) →ₗ[ℂ] (⨁ _ : ℕ, E) :=
    { toFun := fun f ↦ (Finsupp.ofSupportFinite _ (hfin f)).toDFinsupp
      map_add' := fun f g ↦ DFinsupp.ext fun n ↦ CompactlySupportedContinuousMap.add_apply _ f g
      map_smul' := fun c f ↦ DFinsupp.ext fun n ↦ CompactlySupportedContinuousMap.smul_apply c f _ }
  let Q := (directSumSeminorm q).comp v
  let P : SeminormFamily ℂ C_c(X, E)
      {p : Seminorm ℂ C_c(X, E) // ∀ K : Compacts X,
        Continuous (p ∘ (compactSupportStage (E := E) K).subtype)} := Subtype.val
  have hP : WithSeminorms P := ⟨rfl⟩
  refine ⟨Q, hP.continuous_seminorm ⟨Q, fun K ↦ ?_⟩, fun f n ↦ ?_⟩
  · let s := (hx K K.isCompact).toFinset
    have hs (f : compactSupportStage (E := E) K) : (v f.val).support ⊆ s := by
      intro n hn
      apply (hx K K.isCompact).mem_toFinset.mpr
      by_contra hout
      have hf := f.property
      simp only [compactSupportStage, Submodule.mem_iInf, LinearMap.mem_ker] at hf
      exact (DFinsupp.mem_support_iff.mp hn) (hf (x n) hout)
    apply (continuous_finsetSum s fun n _ ↦
      (hq n).comp (continuous_compactSupportStage_eval K (x n))).congr
    exact fun f ↦ (directSumSeminorm_apply q (v f.val) s (hs f)).symm
  · change q n ((v f) n) ≤ directSumSeminorm q (v f)
    simpa only [Finset.sum_singleton] using sum_le_directSumSeminorm q (v f) {n}

/-- Paper: Lemma C.5.1.3(4), p. 942. For a paracompact domain, the supports of all maps
in a bounded family in the inductive limit lie in a single compact set. -/
theorem compactSupport_bounded_subset_stage [ParacompactSpace X] :
    letI := compactSupportLCTopology X E
    ∀ B : Set C_c(X, E), IsVonNBounded ℂ B →
      ∃ K : Compacts X, B ⊆ (compactSupportStage (E := E) K : Set C_c(X, E)) := by
  classical
  let := compactSupportLCTopology X E
  let := compactSupportLCTopology_polynormable (X := X) (E := E)
  intro B hB
  by_contra hstage
  let S := {x : X | ∃ f ∈ B, f x ≠ 0}
  have hS (K : Set X) (hK : IsCompact K) : ¬ S ⊆ K := by
    intro hSK
    apply hstage
    refine ⟨⟨K, hK⟩, fun f hf ↦ ?_⟩
    apply (mem_compactSupportStage_iff _ f).mpr
    exact hK.isClosed.closure_subset_iff.mpr fun y hy ↦ hSK ⟨f, hf, hy⟩
  obtain ⟨x, hxS, hx⟩ := exists_seq_finite_preimage_of_not_subset_compact hS
  choose f hf hfx using hxS
  -- Normalize a separating seminorm to reach n on the nth selected function.
  have hsep (n : ℕ) : ∃ q : Seminorm ℂ E, Continuous q ∧ (n : ℝ) ≤ q (f n (x n)) := by
    obtain ⟨p, hp⟩ := (PolynormableSpace.withSeminorms ℂ E).separating_of_T1 _ (hfx n)
    have hpos : 0 < p.val (f n (x n)) := lt_of_le_of_ne (apply_nonneg _ _) hp.symm
    let w : NNReal := ⟨(n : ℝ) / p.val (f n (x n)), div_nonneg (Nat.cast_nonneg n) hpos.le⟩
    refine ⟨w • p.val, ?_, ?_⟩
    · exact (continuous_const.mul p.property : Continuous (fun z ↦ (w : ℝ) * p.val z))
    · change (n : ℝ) ≤ ((n : ℝ) / p.val (f n (x n))) * p.val (f n (x n))
      rw [div_mul_cancel₀ _ hpos.ne']
  choose q hq hlarge using hsep
  obtain ⟨Q, hQ, hdom⟩ := exists_compactSupport_seminorm_dominating_evals x hx q hq
  have hbounded := (PolynormableSpace.withSeminorms ℂ C_c(X, E)).isVonNBounded_iff_seminorm_bounded.mp hB
  obtain ⟨R, _, hR⟩ := hbounded ⟨Q, hQ⟩
  obtain ⟨n, hn⟩ := exists_nat_gt R
  exact (not_lt_of_ge hn.le) (((hlarge n).trans (hdom (f n) n)).trans_lt (hR (f n) (hf n)))

/-- Paper: Lemma C.5.1.3(5), p. 942. Compactly supported continuous maps are dense
among continuous maps for the compact-open topology. -/
theorem denseRange_compactSupport_toContinuousMap :
    DenseRange (CompactlySupportedContinuousMap.toContinuousMap : C_c(X, E) → C(X, E)) := by
  let : Module ℝ E := Module.restrictScalars ℝ ℂ E
  let : IsScalarTower ℝ ℂ E := IsScalarTower.restrictScalars ℝ ℂ E
  let : ContinuousSMul ℝ E := IsScalarTower.continuousSMul ℂ
  exact denseRange_toContinuousMap_of_real_smul

/-- Paper: Lemma C.5.1.3(6), p. 942. The compact-open continuous-map space of a
quasi-complete locally convex target has its topology generated by continuous seminorms. -/
theorem continuousMap_polynormable :
    letI := IsTopologicalAddGroup.rightUniformSpace E
    QuasiCompleteSpace ℂ E → PolynormableSpace ℂ C(X, E) := by
  intro _
  exact polynormableSpace_continuousMap ℂ X E

/-- Paper: Lemma C.5.1.3(6), p. 942. The compact-open continuous-map space of a
quasi-complete locally convex target is quasi-complete. Mathlib supplies Hausdorffness. -/
theorem continuousMap_quasiComplete :
    letI := IsTopologicalAddGroup.rightUniformSpace E
    QuasiCompleteSpace ℂ E → QuasiCompleteSpace ℂ C(X, E) := by
  let := IsTopologicalAddGroup.rightUniformSpace E
  intro hE
  refine ⟨fun {s} hb hs ↦ isComplete_continuousMap_of_isComplete_eval hs fun x ↦ ?_⟩
  exact hE.quasiComplete (hb.image (ContinuousMap.evalCLM ℂ x)).closure isClosed_closure

private theorem isClosed_range_compactSupportStage_toContinuousMap (K : Compacts X) :
    IsClosed (range fun f : compactSupportStage (E := E) K ↦ f.val.toContinuousMap) := by
  have hrange : (range fun f : compactSupportStage (E := E) K ↦ f.val.toContinuousMap) =
      {f : C(X, E) | MapsTo f (K : Set X)ᶜ {0}} := by
    ext f
    constructor
    · rintro ⟨g, rfl⟩ x hx
      have hs := (mem_compactSupportStage_iff K g.val).mp g.property
      exact image_eq_zero_of_notMem_tsupport fun h ↦ hx (hs h)
    · intro hf
      have hs : tsupport f ⊆ (K : Set X) := by
        rw [tsupport, K.isCompact.isClosed.closure_subset_iff, Function.support_subset_iff']
        exact fun x hx ↦ hf hx
      let g : C_c(X, E) := ⟨f, K.isCompact.of_isClosed_subset (isClosed_tsupport f) hs⟩
      exact ⟨⟨g, (mem_compactSupportStage_iff K g).mpr hs⟩, rfl⟩
  rw [hrange]
  exact ContinuousMap.isClosed_setOfPred_mapsTo isClosed_singleton _

/-- Paper: Lemma C.5.1.3(3), p. 942. For a paracompact domain and quasi-complete
target, the inductive limit of compact support stages is quasi-complete. -/
theorem compactSupport_quasiComplete [ParacompactSpace X] :
    letI := IsTopologicalAddGroup.rightUniformSpace E
    letI := compactSupportLCTopology X E
    letI := compactSupportLCTopology_polynormable (X := X) (E := E)
    letI := PolynormableSpace.isTopologicalAddGroup ℂ C_c(X, E)
    letI := IsTopologicalAddGroup.rightUniformSpace C_c(X, E)
    QuasiCompleteSpace ℂ E → QuasiCompleteSpace ℂ C_c(X, E) := by
  let := IsTopologicalAddGroup.rightUniformSpace E
  have : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
  have := isUniformAddGroup_continuousMap X E
  let := compactSupportLCTopology X E
  let := compactSupportLCTopology_polynormable (X := X) (E := E)
  let := PolynormableSpace.isTopologicalAddGroup ℂ C_c(X, E)
  let := IsTopologicalAddGroup.rightUniformSpace C_c(X, E)
  have : IsUniformAddGroup C_c(X, E) := isUniformAddGroup_of_addCommGroup
  intro hE
  refine ⟨fun {B} hb hclosed ↦ ?_⟩
  obtain ⟨K, hK⟩ := compactSupport_bounded_subset_stage B hb
  let inclusion : C_c(X, E) →L[ℂ] C(X, E) :=
    { toFun := CompactlySupportedContinuousMap.toContinuousMap
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := continuous_compactSupport_toContinuousMap }
  let stage := compactSupportStage (E := E) K
  have : IsUniformAddGroup stage := .comap stage.subtype
  let j := inclusion.toLinearMap.comp stage.subtype
  have hj : IsClosedEmbedding j := by
    refine ⟨?_, isClosed_range_compactSupportStage_toContinuousMap K⟩
    change @IsEmbedding _ _ (induced stage.subtype (compactSupportLCTopology X E)) _ j
    have ht : compactSupportStageTopology (E := E) K =
        induced stage.subtype (compactSupportLCTopology X E) := by
      let := compactSupportStageTopology (E := E) K
      exact (isEmbedding_compactSupportStage (E := E) K).isInducing.eq_induced
    rw [← ht]
    exact isEmbedding_compactSupportStage_toContinuousMap K
  let S : Set stage := Subtype.val ⁻¹' B
  have hS : Subtype.val '' S = B := Subtype.coe_image_of_subset hK
  have hjS : j '' S = inclusion '' B := by
    rw [← hS, image_image]
    rfl
  have complete : IsComplete (j '' S) := (continuousMap_quasiComplete hE).quasiComplete
    (hjS ▸ hb.image inclusion) (hj.isClosedMap _ (hclosed.preimage continuous_subtype_val))
  rw [← hS]
  exact Subtype.isComplete_iff.mp ((AddMonoidHom.isUniformInducing_of_isInducing
    (f := j) hj.isInducing).isComplete_iff.mp complete)

/-- Paper: Example C.5.1.5, p. 944. Positive integer translates of a nonzero continuous
map supported in the unit interval converge to zero in the compact-open topology.
Deviation: The same formulation covers the scalar example and its Fréchet-valued version. -/
theorem compactSupport_translate_tendsto_compactOpen (f : C_c(ℝ, E)) (hf : f ≠ 0)
    (hK : tsupport (f : ℝ → E) ⊆ Icc 0 1)
    (g : ℕ → C_c(ℝ, E)) (hg : ∀ n x, g n x = f (x - n)) :
    Tendsto (fun n ↦ (g n).toContinuousMap) atTop (𝓝 0) := by
  apply ContinuousMap.tendsto_nhds_compactOpen.mpr
  intro K hcompact U _ hU
  obtain ⟨R, hR⟩ := hcompact.bddAbove
  obtain ⟨N, hN⟩ := exists_nat_gt R
  filter_upwards [eventually_ge_atTop N] with n hn x hx
  have hneg : x - n < 0 := sub_neg.mpr ((hR hx).trans_lt (hN.trans_le (Nat.cast_le.mpr hn)))
  have hout : x - n ∉ tsupport (f : ℝ → E) := fun hs ↦ hneg.not_ge (hK hs).1
  change g n x ∈ U
  rw [hg, image_eq_zero_of_notMem_tsupport hout]
  exact hU hx

/-- Paper: Example C.5.1.5, p. 944. Positive integer translates of a nonzero continuous
map supported in the unit interval have no limit in the inductive limit topology.
Deviation: The same formulation covers the scalar example and its Fréchet-valued version. -/
theorem compactSupport_translate_no_inductiveLimit (hE : IsFrechetTVS E)
    (f : C_c(ℝ, E)) (hf : f ≠ 0) (hK : tsupport (f : ℝ → E) ⊆ Icc 0 1)
    (g : ℕ → C_c(ℝ, E)) (hg : ∀ n x, g n x = f (x - n)) :
    letI := compactSupportLCTopology ℝ E
    ¬ ∃ a : C_c(ℝ, E), Tendsto g atTop (𝓝 a) := by
  let := compactSupportLCTopology ℝ E
  let := compactSupportLCTopology_polynormable (X := ℝ) (E := E)
  let := PolynormableSpace.isTopologicalAddGroup ℂ C_c(ℝ, E)
  rintro ⟨a, ha⟩
  obtain ⟨K, hKr⟩ := compactSupport_bounded_subset_stage (range g) (ha.isVonNBounded_range ℂ)
  obtain ⟨R, hR⟩ := K.isCompact.bddAbove
  obtain ⟨y, hy⟩ : ∃ y : ℝ, f y ≠ 0 := by
    by_contra! h
    exact hf (CompactlySupportedContinuousMap.ext h)
  have hy0 : 0 ≤ y := (hK (subset_tsupport f hy)).1
  obtain ⟨n, hn⟩ := exists_nat_gt R
  have hnz : g n (y + n) ≠ 0 := by simpa only [hg, add_sub_cancel_right] using hy
  have hmem := (mem_compactSupportStage_iff K (g n)).mp (hKr (mem_range_self n))
    (subset_tsupport (g n) hnz)
  exact (hn.trans_le (le_add_of_nonneg_left hy0)).not_ge (hR hmem)

/-- Restriction of the fixed-support stage has closed range because its image is the set
of maps vanishing on the boundary of the compact set. -/
private theorem compactSupportStage_isFrechetTVS_isClosed_range_restrict
    {X E : Type*} [TopologicalSpace X] [T2Space X] [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℂ E] [T2Space E]
    (K : Compacts X) :
    IsClosed (range fun f : compactSupportStage (E := E) K ↦ f.val.toContinuousMap.comp
      (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(K : Set X), X))) := by
  classical
  let S := (K : Set X)
  let boundary : Set S := Subtype.val ⁻¹' frontier S
  have hS : IsClosed S := K.isCompact.isClosed
  have hRange : (range fun f : compactSupportStage (E := E) K ↦ f.val.toContinuousMap.comp
      (⟨Subtype.val, continuous_subtype_val⟩ : C(↥S, X))) =
      {f : C(↥S, E) | MapsTo f boundary {0}} := by
    ext f
    constructor
    · rintro ⟨g, rfl⟩ x hx
      have hz : EqOn (g.val : X → E) (fun _ ↦ 0) Sᶜ :=
        fun _ ↦ (mem_compactSupportStage_iff_eq_zero K g.val).mp g.property _
      have hfront : (x : X) ∈ frontier S := hx
      rw [frontier_eq_closure_inter_closure] at hfront
      exact hz.closure g.val.continuous continuous_const hfront.2
    · intro hf
      let extend (x : X) : E := if hx : x ∈ S then f ⟨x, hx⟩ else 0
      have hExtend (x : S) : extend x = f x := dite_eq_left x.property
      have hOn : ContinuousOn extend S := continuousOn_iff_continuous_domRestrict.mpr
        (f.continuous.congr fun x ↦ (hExtend x).symm)
      have hZero : EqOn extend (fun _ ↦ 0) (closure Sᶜ) := by
        intro x hx
        by_cases hxS : x ∈ S
        · have hfront : x ∈ frontier S := by
            rw [frontier_eq_closure_inter_closure]
            exact ⟨subset_closure hxS, hx⟩
          exact (hExtend ⟨x, hxS⟩).trans (hf (show (⟨x, hxS⟩ : S) ∈ boundary from hfront))
        · exact dite_eq_right hxS
      have hCont : Continuous extend := by
        rw [← continuousOn_univ, ← union_compl_self S]
        exact (hOn.union_of_isClosed (continuousOn_const.congr hZero) hS isClosed_closure).mono
          (union_subset_union_right S subset_closure)
      have hOutside : EqOn extend (fun _ ↦ 0) Sᶜ := hZero.mono subset_closure
      have hSupport : tsupport extend ⊆ S := by
        rw [tsupport, hS.closure_subset_iff, Function.support_subset_iff']
        exact fun _ hx ↦ hOutside hx
      let g : C_c(X, E) := ⟨⟨extend, hCont⟩,
        K.isCompact.of_isClosed_subset (isClosed_tsupport extend) hSupport⟩
      have hg : g ∈ compactSupportStage K := (mem_compactSupportStage_iff_eq_zero K g).mpr
        (fun _ hx ↦ hOutside hx)
      exact ⟨⟨g, hg⟩, ContinuousMap.ext hExtend⟩
  rw [hRange]
  exact ContinuousMap.isClosed_setOfPred_mapsTo isClosed_singleton boundary

/-- Paper: Example C.5.1.5, p. 944. A compact-support stage of a Fréchet-valued
function space is Fréchet for its uniform topology. -/
theorem compactSupportStage_isFrechetTVS [ParacompactSpace X] (K : Compacts X) (hE : IsFrechetTVS E) :
    letI := compactSupportStageTopology (E := E) K
    IsFrechetTVS (compactSupportStage (E := E) K) := by
  let := compactSupportStageTopology (E := E) K
  obtain ⟨hAdd, hpoly, hmetric, hcomplete⟩ := hE
  let : IsTopologicalAddGroup E := hAdd
  let : PolynormableSpace ℂ E := hpoly
  let : MetrizableSpace E := hmetric
  let : UniformSpace E := IsTopologicalAddGroup.rightUniformSpace E
  let : CompleteSpace E := hcomplete
  let : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
  let : (uniformity E).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  let : MetrizableSpace C(↥(K : Set X), E) := UniformSpace.metrizableSpace
  let : IsUniformAddGroup C(↥(K : Set X), E) := isUniformAddGroup_continuousMap _ E
  let : PolynormableSpace ℂ C(↥(K : Set X), E) := polynormableSpace_continuousMap ℂ _ E
  let restrict : compactSupportStage (E := E) K →ₗ[ℂ] C(↥(K : Set X), E) :=
    { toFun := fun f ↦ f.val.toContinuousMap.comp ⟨Subtype.val, continuous_subtype_val⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hInducing : IsInducing restrict := ⟨rfl⟩
  have hEmbedding : IsEmbedding restrict := by
    refine ⟨hInducing, fun f g h ↦ Subtype.ext (CompactlySupportedContinuousMap.ext fun x ↦ ?_)⟩
    by_cases hx : x ∈ (K : Set X)
    · exact congrArg (fun u : C(↥(K : Set X), E) ↦ u ⟨x, hx⟩) h
    · rw [(mem_compactSupportStage_iff_eq_zero K f.val).mp f.property x hx,
        (mem_compactSupportStage_iff_eq_zero K g.val).mp g.property x hx]
  let : IsTopologicalAddGroup (compactSupportStage (E := E) K) :=
    hInducing.isTopologicalAddGroup restrict
  refine ⟨inferInstance, PolynormableSpace.induced restrict, hEmbedding.metrizableSpace, ?_⟩
  let : UniformSpace (compactSupportStage (E := E) K) :=
    IsTopologicalAddGroup.rightUniformSpace _
  let : IsUniformAddGroup (compactSupportStage (E := E) K) := isUniformAddGroup_of_addCommGroup
  exact (AddMonoidHom.isUniformInducing_of_isInducing (f := restrict) hInducing).completeSpace
    (compactSupportStage_isFrechetTVS_isClosed_range_restrict (E := E) K).isComplete

omit [T2Space X] [LocallyCompactSpace X] [T2Space E] [PolynormableSpace ℂ E] in
/-- Taking the supremum of a continuous seminorm over all points gives a continuous
seminorm on the inductive limit of compact support stages. -/
private theorem compactSupport_locallyFinite_sequence_sup_seminorm [Nonempty X]
    (q : Seminorm ℂ E) (hq : Continuous q) :
    ∃ Q : Seminorm ℂ C_c(X, E), Continuous[compactSupportLCTopology X E, _] Q ∧
      ∀ (f : C_c(X, E)) x, q (f x) ≤ Q f := by
  let eval (x : X) : C_c(X, E) →ₗ[ℂ] E :=
    { toFun := fun f ↦ f x
      map_add' := fun f g ↦ CompactlySupportedContinuousMap.add_apply x f g
      map_smul' := fun c f ↦ CompactlySupportedContinuousMap.smul_apply c f x }
  let p (x : X) := q.comp (eval x)
  have hb (f : C_c(X, E)) : BddAbove (range fun x ↦ p x f) := by
    obtain ⟨r, hr⟩ := (f.hasCompactSupport.image (hq.comp f.continuous)).bddAbove
    refine ⟨max r 0, forall_mem_range.mpr fun x ↦ ?_⟩
    change q (f x) ≤ max r 0
    by_cases hx : x ∈ tsupport (f : X → E)
    · exact (hr ⟨x, hx, rfl⟩).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hx, map_zero]
      exact le_max_right _ _
  let Q : Seminorm ℂ C_c(X, E) := ⨆ x, p x
  have hQ (f : C_c(X, E)) : Q f = ⨆ x, q (f x) :=
    Seminorm.iSup_apply (Seminorm.bddAbove_range_iff.mpr hb)
  let := compactSupportLCTopology X E
  let (K : Compacts X) := compactSupportStageTopology (E := E) K
  let P : SeminormFamily ℂ C_c(X, E)
      {p : Seminorm ℂ C_c(X, E) // ∀ K : Compacts X,
        Continuous (p ∘ (compactSupportStage (E := E) K).subtype)} := Subtype.val
  have hP : WithSeminorms P := ⟨rfl⟩
  refine ⟨Q, hP.continuous_seminorm ⟨Q, fun K ↦ ?_⟩, fun f x ↦ ?_⟩
  -- On each stage, a compact-open neighborhood on the supporting set bounds the supremum.
  · let stage := compactSupportStage (E := E) K
    let restrict : stage →ₗ[ℂ] C(↥(K : Set X), E) :=
      { toFun := fun f ↦ f.val.toContinuousMap.comp ⟨Subtype.val, continuous_subtype_val⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have := isTopologicalAddGroup_induced restrict
    have hrestrict : Continuous restrict := continuous_induced_dom
    change Continuous (Q.comp stage.subtype)
    apply Seminorm.continuous_of_forall'
    intro r hr
    let V : Set E := q ⁻¹' Iio r
    let N := {f : C(↥(K : Set X), E) | MapsTo f univ V}
    have hN : IsOpen N := ContinuousMap.isOpen_setOfPred_mapsTo isCompact_univ
      (isOpen_Iio.preimage hq)
    refine Filter.mem_of_superset ((hN.preimage hrestrict).mem_nhds ?_) ?_
    · change restrict 0 ∈ N
      rw [map_zero]
      intro x _
      change q (0 : E) < r
      rwa [map_zero]
    · intro f hf
      have hf' : MapsTo (restrict f) univ V := hf
      rw [Seminorm.mem_closedBall_zero]
      change Q f.val ≤ r
      rw [hQ]
      apply ciSup_le
      intro x
      by_cases hx : x ∈ (K : Set X)
      · exact (show q (f.val x) < r from hf' (mem_univ ⟨x, hx⟩)).le
      · rw [(mem_compactSupportStage_iff_eq_zero K f.val).mp f.property x hx, map_zero]
        exact hr.le
  · rw [hQ]
    exact le_ciSup (hb f) x

/-- Paper: Example C.5.1.5, p. 944. A locally finite sequence of nonempty open sets
supports a sequence converging to zero on compact sets but failing to tend to zero in
the locally convex inductive limit. -/
theorem compactSupport_locallyFinite_sequence [Nontrivial E] (hE : IsFrechetTVS E)
    (U : ℕ → Set X) (hU : ∀ n, IsOpen (U n)) (hne : ∀ n, (U n).Nonempty)
    (hfin : LocallyFinite U) :
    ∃ f : ℕ → C_c(X, E), (∀ n, tsupport ((f n) : X → E) ⊆ U n) ∧
      Tendsto (fun n ↦ (f n).toContinuousMap) atTop (𝓝 0) ∧
      ¬ Tendsto f atTop (@nhds _ (compactSupportLCTopology X E) 0) := by
  classical
  choose x hx using hne
  obtain ⟨e, he⟩ := exists_ne (0 : E)
  let : Module ℝ E := Module.restrictScalars ℝ ℂ E
  let : IsScalarTower ℝ ℂ E := IsScalarTower.restrictScalars ℝ ℂ E
  let : ContinuousSMul ℝ E := IsScalarTower.continuousSMul ℂ
  have hbump (n : ℕ) :
      ∃ g : C_c(X, E), tsupport (g : X → E) ⊆ U n ∧ g (x n) = e := by
    obtain ⟨φ, hφ, hcompact, hsub, _⟩ :=
      exists_continuousMap_one_of_isCompact_subset_isOpen isCompact_singleton (hU n)
        (singleton_subset_iff.mpr (hx n))
    let g : C_c(X, E) :=
      ⟨⟨fun y ↦ φ y • e, φ.continuous.smul continuous_const⟩,
        (show HasCompactSupport (φ : X → ℝ) from hcompact).smul_right⟩
    refine ⟨g, (tsupport_smul_subset_left (φ : X → ℝ) (fun _ ↦ e)).trans hsub, ?_⟩
    change φ (x n) • e = e
    rw [hφ (mem_singleton (x n)), Pi.one_apply, one_smul]
  choose f hfs hfx using hbump
  refine ⟨f, hfs, ?_, ?_⟩
  · apply ContinuousMap.tendsto_nhds_compactOpen.mpr
    intro K hK V _ hV
    rw [← Nat.cofinite_eq_atTop]
    filter_upwards [(hfin.finite_nonempty_inter_compact hK).eventually_cofinite_notMem] with n hn y hy
    change f n y ∈ V
    rw [image_eq_zero_of_notMem_tsupport (fun hs ↦ hn ⟨y, hfs n hs, hy⟩)]
    exact hV hy
  · let : Nonempty X := ⟨x 0⟩
    let := compactSupportLCTopology X E
    have hpoly : PolynormableSpace ℂ E := hE.choose_spec.1
    obtain ⟨q, hq⟩ := hpoly.withSeminorms'.separating_of_T1 e he
    have hpos : 0 < q.val e := lt_of_le_of_ne (apply_nonneg _ _) hq.symm
    obtain ⟨Q, hQ, hle⟩ := compactSupport_locallyFinite_sequence_sup_seminorm (X := X)
      q.val q.property
    intro hlim
    have hsmall := ((hQ.tendsto' 0 0 (map_zero Q)).comp hlim).eventually_lt_const hpos
    obtain ⟨n, hn⟩ := hsmall.exists
    have hlarge := hle (f n) (x n)
    rw [hfx n] at hlarge
    exact (not_lt_of_ge hlarge) hn

end CompactSupport

section Differentials

variable {k V E : Type*} [RCLike k] [NormedAlgebra k ℂ]
  [NormedAddCommGroup V] [NormedSpace k V]
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]

local instance : Module k (PettisWeakCompletion E) :=
  Module.compHom (PettisWeakCompletion E) (algebraMap k ℂ)

/-- Paper: Definition C.5.1.6, p. 945. Weak differentiability means that every
continuous complex-linear functional gives a scalar differentiable function.
Deviation: The definitions also accept a general normed source over the base field. -/
def WeaklyDifferentiableOn (k : Type*) [RCLike k] [NormedAlgebra k ℂ]
    [NormedSpace k V] (f : V → E) (Ω : Set V) : Prop :=
  ∀ φ : StrongDual ℂ E, DifferentiableOn k (φ ∘ f) Ω

/-- Paper: Definition C.5.1.6, p. 945. A weak differential represents all scalar
differentials when evaluated on continuous complex-linear functionals.
Deviation: The differential is specified by its graph property on an ambient function. -/
def HasWeakDifferentialOn (k : Type*) [RCLike k] [NormedAlgebra k ℂ]
    [NormedSpace k V] {Ω : Set V} (f : V → E) (D : Ω × V → PettisWeakCompletion E) : Prop :=
  ∀ (φ : StrongDual ℂ E) (x : Ω), ∃ L : V →L[k] ℂ,
    HasFDerivWithinAt (φ ∘ f) L Ω x ∧
      ∀ v, (show Module.Dual ℂ (StrongDual ℂ E) from D (x, v)) φ = L v

/-- Paper: Definition C.5.1.6, p. 945. Weak continuous differentiability requires a
weak differential that is jointly continuous for the pointwise topology of the weak completion. -/
def WeaklyContDiffOn (k : Type*) [RCLike k] [NormedAlgebra k ℂ]
    [NormedSpace k V] (f : V → E) (Ω : Set V) : Prop :=
  ∃ D : Ω × V → PettisWeakCompletion E, HasWeakDifferentialOn k f D ∧ Continuous D

/-- Paper: Definition C.5.1.6, p. 945. On an open set, weak differentiability is
equivalent to existence of a unique weak differential. -/
theorem weaklyDifferentiableOn_iff_existsUnique {Ω : Set V} (hΩ : IsOpen Ω) (f : V → E) :
    WeaklyDifferentiableOn k f Ω ↔
      ∃! D : Ω × V → PettisWeakCompletion E, HasWeakDifferentialOn k f D := by
  constructor
  · intro hf
    let D (p : Ω × V) : Module.Dual ℂ (StrongDual ℂ E) :=
      { toFun := fun φ ↦ fderivWithin k (φ ∘ f) Ω p.1 p.2
        map_add' := fun φ ψ ↦ by
          change fderivWithin k ((φ ∘ f) + (ψ ∘ f)) Ω p.1 p.2 = _
          rw [fderivWithin_add (hΩ.uniqueDiffOn p.1 p.1.property)
            (hf φ p.1 p.1.property) (hf ψ p.1 p.1.property)]
          rfl
        map_smul' := fun c φ ↦ by
          change fderivWithin k (c • (φ ∘ f)) Ω p.1 p.2 = _
          rw [fderivWithin_const_smul (hΩ.uniqueDiffOn p.1 p.1.property)
            (hf φ p.1 p.1.property)]
          rfl }
    refine ⟨D, fun φ x ↦ ⟨_, (hf φ x x.property).hasFDerivWithinAt, fun _ ↦ rfl⟩, ?_⟩
    intro D' hD'
    funext ⟨x, v⟩
    apply LinearMap.ext
    intro φ
    obtain ⟨L, hL, heval⟩ := hD' φ x
    rw [heval, ← hL.fderivWithin (hΩ.uniqueDiffOn x x.property)]
    rfl
  · rintro ⟨D, hD, _⟩ φ x hx
    obtain ⟨L, hL, _⟩ := hD φ ⟨x, hx⟩
    exact hL.differentiableWithinAt

/-- Paper: Definition C.5.1.6, p. 945. Weak continuous differentiability on an open
set means continuous differentiability of each scalar evaluation.
The source is finite-dimensional, as in the paper (k^d): for an infinite-dimensional normed
source, joint continuity of the scalar derivatives does not give continuity in operator norm. -/
theorem weaklyContDiffOn_iff_scalar [FiniteDimensional k V] {Ω : Set V} (hΩ : IsOpen Ω)
    (f : V → E) :
    WeaklyContDiffOn k f Ω ↔ ∀ φ : StrongDual ℂ E, ContDiffOn k 1 (φ ∘ f) Ω := by
  have hEval {D : Ω × V → PettisWeakCompletion E}
      (hD : HasWeakDifferentialOn k f D) (φ : StrongDual ℂ E) (x : Ω) (v : V) :
      (WeakBilin.eval _ φ : PettisWeakCompletion E →L[ℂ] ℂ) (D (x, v)) =
        fderivWithin k (φ ∘ f) Ω x v := by
    obtain ⟨L, hL, heval⟩ := hD φ x
    rw [hL.fderivWithin (hΩ.uniqueDiffOn x x.property)]
    exact heval v
  constructor
  · rintro ⟨D, hD, hDc⟩ φ
    have hDiff : DifferentiableOn k (φ ∘ f) Ω := by
      intro x hx
      obtain ⟨_, hL, _⟩ := hD φ ⟨x, hx⟩
      exact hL.differentiableWithinAt
    have hCont : ContinuousOn (fderivWithin k (φ ∘ f) Ω) Ω := by
      apply continuousOn_clm_apply.mpr
      intro v
      apply continuousOn_iff_continuous_domRestrict.mpr
      change Continuous (fun x : Ω ↦ fderivWithin k (φ ∘ f) Ω x v)
      let ev : PettisWeakCompletion E →L[ℂ] ℂ := WeakBilin.eval _ φ
      exact (ev.continuous.comp (hDc.comp (continuous_id.prodMk continuous_const))).congr
        (fun x ↦ hEval hD φ x v)
    simpa using (contDiffOn_succ_iff_fderivWithin (n := 0) hΩ.uniqueDiffOn).2
      ⟨hDiff, by simp, contDiffOn_zero.mpr hCont⟩
  · intro hf
    have hDiff : WeaklyDifferentiableOn k f Ω := fun φ ↦ (hf φ).differentiableOn (by simp)
    obtain ⟨D, hD, _⟩ := (weaklyDifferentiableOn_iff_existsUnique hΩ f).mp hDiff
    refine ⟨D, hD, WeakBilin.continuous_of_continuous_eval _ ?_⟩
    intro φ
    have hCont : Continuous (fun x : Ω ↦ fderivWithin k (φ ∘ f) Ω x) :=
      continuousOn_iff_continuous_domRestrict.mp
        ((hf φ).continuousOn_fderivWithin hΩ.uniqueDiffOn le_rfl)
    exact ((hCont.comp continuous_fst).clm_apply continuous_snd).congr
      (fun p ↦ (hEval hD φ p.1 p.2).symm)

/-- Paper: Remark C.5.1.7, p. 945. At each base point ordinary scalar differentiability
is characterized by a linear differential and a normalized remainder tending to zero. -/
theorem scalarDifferentiableOn_iff_remainder {d : ℕ} {Ω : Set (EuclideanSpace k (Fin d))}
    (hΩ : IsOpen Ω) (f : EuclideanSpace k (Fin d) → ℂ) :
    DifferentiableOn k f Ω ↔ ∀ x ∈ Ω, ∃ L : EuclideanSpace k (Fin d) →L[k] ℂ,
      Tendsto (fun v ↦ (f (x + v) - f x - L v) / (‖v‖ : ℂ))
        (𝓝[≠] 0) (𝓝 0) := by
  have hRemainder (x : EuclideanSpace k (Fin d)) (L : EuclideanSpace k (Fin d) →L[k] ℂ) :
      HasFDerivAt f L x ↔
        Tendsto (fun v ↦ (f (x + v) - f x - L v) / (‖v‖ : ℂ)) (𝓝[≠] 0) (𝓝 0) := by
    let remainder (v : EuclideanSpace k (Fin d)) := f (x + v) - f x - L v
    have hAtZero : remainder 0 = 0 := by simp [remainder]
    have hzero (v : EuclideanSpace k (Fin d)) (hv : (‖v‖ : ℂ) = 0) : remainder v = 0 := by
      have hv' : v = 0 := by simpa only [Complex.ofReal_eq_zero, norm_eq_zero] using hv
      exact hv' ▸ hAtZero
    change HasFDerivAt f L x ↔ Tendsto (fun v ↦ remainder v / (‖v‖ : ℂ)) (𝓝[≠] 0) (𝓝 0)
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, ← nhdsNE_sup_pure,
      Asymptotics.isLittleO_sup, Asymptotics.isLittleO_pure, and_iff_left hAtZero,
      ← Asymptotics.isLittleO_iff_tendsto hzero]
    simp only [Asymptotics.isLittleO_iff, Complex.norm_real, norm_norm, remainder]
  constructor
  · intro hf x hx
    obtain ⟨L, hL⟩ := (hf x hx).differentiableAt (hΩ.mem_nhds hx)
    exact ⟨L, (hRemainder x L).mp hL⟩
  · intro hf x hx
    obtain ⟨L, hL⟩ := hf x hx
    exact ((hRemainder x L).mpr hL).hasFDerivWithinAt.differentiableWithinAt

/-- The differential varies continuously near a base point and direction by the Cauchy
integral formula on a common disc in the complex line parameter. -/
private theorem continuous_complexDifferential_at {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {Ω : Set X} (hΩ : IsOpen Ω) {f : X → ℂ}
    (hf : DifferentiableOn ℂ f Ω) {x : X} (hx : x ∈ Ω) (v : X) :
    ContinuousAt (fun p : X × X ↦ fderiv ℂ f p.1 p.2) (x, v) := by
  let line (p : (X × X) × ℂ) : X := p.1.1 + p.2 • p.1.2
  have hline : Continuous line := by
    dsimp [line]
    fun_prop
  have hpre : line ⁻¹' Ω ∈ 𝓝 ((x, v), (0 : ℂ)) :=
    hline.continuousAt.preimage_mem_nhds (hΩ.mem_nhds (by simpa [line] using hx))
  rw [nhds_prod_eq] at hpre
  obtain ⟨U, hU, W, hW, hUW⟩ := mem_prod_iff.mp hpre
  obtain ⟨r, hr, hrW⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hW
  have hmap (y : U) {z : ℂ} (hz : z ∈ Metric.closedBall 0 r) :
      line (y.val, z) ∈ Ω :=
    hUW (show (y.val, z) ∈ U ×ˢ W from ⟨y.property, hrW hz⟩)
  let g (y : U) (z : ℂ) := f (line (y.val, z))
  have hslice (y : U) : DifferentiableOn ℂ (g y) (Metric.closedBall 0 r) := by
    refine hf.comp ?_ (fun _ hz ↦ hmap y hz)
    change DifferentiableOn ℂ (fun z : ℂ ↦ y.val.1 + z • y.val.2) _
    fun_prop
  let J (y : U) := circleIntegral (fun z ↦ (1 / (z - 0) ^ 2) • g y z) 0 r
  have hIntegral : Continuous J := by
    simp only [J, circleIntegral, deriv_circleMap, sub_zero]
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    have hcircle : Continuous (fun p : U × ℝ ↦ circleMap 0 r p.2) :=
      (continuous_circleMap 0 r).comp continuous_snd
    have hkernel : Continuous (fun p : U × ℝ ↦ 1 / (circleMap 0 r p.2) ^ 2) :=
      continuous_const.div (hcircle.pow 2) (fun p ↦
        pow_ne_zero 2 (circleMap_ne_mem_ball (Metric.mem_ball_self hr) p.2))
    have hvalues : Continuous (fun p : U × ℝ ↦ g p.1 (circleMap 0 r p.2)) :=
      hf.continuousOn.comp_continuous
        (hline.comp ((continuous_subtype_val.comp continuous_fst).prodMk hcircle))
        (fun p ↦ hmap p.1 (circleMap_mem_closedBall 0 hr.le p.2))
    exact (hcircle.mul continuous_const).smul (hkernel.smul hvalues)
  let a : ℂ := 2 * (Real.pi : ℂ) * Complex.I
  have ha : a ≠ 0 := by simp [a, Real.pi_ne_zero, Complex.I_ne_zero]
  have hcont : Continuous (fun y : U ↦ fderiv ℂ f y.val.1 y.val.2) := by
    refine ((continuous_const (y := a⁻¹)).smul hIntegral).congr fun y ↦ ?_
    have hy : y.val.1 ∈ Ω := by
      simpa only [line, zero_smul, add_zero] using hmap y (Metric.mem_closedBall_self hr.le)
    have hd : HasDerivAt (g y) (fderiv ℂ f y.val.1 y.val.2) 0 :=
      ((hf _ hy).differentiableAt (hΩ.mem_nhds hy)).hasFDerivAt.hasLineDerivAt y.val.2
    have hCauchy : J y = a • deriv (g y) 0 :=
      (hslice y).deriv_eq_smul_circleIntegral hr
    change a⁻¹ • J y = fderiv ℂ f y.val.1 y.val.2
    rw [hCauchy, hd.deriv, inv_smul_smul₀ ha]
  have hlocal : ContinuousOn (fun p : X × X ↦ fderiv ℂ f p.1 p.2) U :=
    continuousOn_iff_continuous_domRestrict.mpr hcont
  exact hlocal.continuousAt hU

/-- Paper: Remark C.5.1.7, p. 945. On an open complex domain the ordinary scalar
differential is jointly continuous in the base point and direction. -/
theorem continuous_complexDifferential {d : ℕ} {Ω : Set (EuclideanSpace ℂ (Fin d))}
    (hΩ : IsOpen Ω) {f : EuclideanSpace ℂ (Fin d) → ℂ} (hf : DifferentiableOn ℂ f Ω) :
    Continuous (fun z : Ω × EuclideanSpace ℂ (Fin d) ↦ fderiv ℂ f z.1 z.2) := by
  rw [continuous_iff_continuousAt]
  intro z
  let toAmbient (p : Ω × EuclideanSpace ℂ (Fin d)) :=
    ((p.1 : EuclideanSpace ℂ (Fin d)), p.2)
  have hcoe : Continuous toAmbient :=
    (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  exact ContinuousAt.comp (f := toAmbient) (x := z)
    (continuous_complexDifferential_at hΩ hf z.1.property z.2) hcoe.continuousAt

/-- Paper: Remark C.5.1.7, p. 945. Over the complex field the differential in a
direction is the sum of its coordinate partial derivatives times the direction coordinates. -/
theorem complexDifferential_eq_sum_partials {d : ℕ} {Ω : Set (EuclideanSpace ℂ (Fin d))}
    (hΩ : IsOpen Ω) {f : EuclideanSpace ℂ (Fin d) → ℂ} (hf : DifferentiableOn ℂ f Ω)
    {x : EuclideanSpace ℂ (Fin d)} (hx : x ∈ Ω) (v : EuclideanSpace ℂ (Fin d)) :
    fderiv ℂ f x v = ∑ i, fderiv ℂ f x (EuclideanSpace.single i 1) * v i := by
  have hcoord : (∑ i : Fin d, v i • EuclideanSpace.single i (1 : ℂ)) = v := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (Fin d) ℂ).sum_repr v
  calc
    fderiv ℂ f x v = fderiv ℂ f x (∑ i : Fin d, v i • EuclideanSpace.single i (1 : ℂ)) := by
      rw [hcoord]
    _ = ∑ i : Fin d, fderiv ℂ f x (EuclideanSpace.single i 1) * v i := by
      simp only [map_sum, map_smul, smul_eq_mul, mul_comm]

/-- Paper: Definition C.5.1.8(1), p. 946. The continuous differential in the weak
completion is linear in the direction and has a vanishing normalized remainder there. -/
def HasWeakCompletionDifferentialOn {Ω : Set V} (f : V → E)
    (D : Ω × V → PettisWeakCompletion E) : Prop :=
  Continuous D ∧ ∀ x : Ω,
    (∃ L : V →ₗ[k] PettisWeakCompletion E, ∀ v, D (x, v) = L v) ∧
    Tendsto (fun y : V ↦ ((‖y - (x : V)‖⁻¹ : ℝ) : ℂ) •
      (toPettisWeakCompletion E (f y) - toPettisWeakCompletion E (f x) - D (x, y - (x : V))))
      (𝓝[Ω \ {(x : V)}] (x : V)) (𝓝 0)

/-- Paper: Definition C.5.1.8(2), p. 946. Weak directional derivatives are the limits
of directional difference quotients on the punctured line inside the domain. -/
def HasWeakDirectionalDerivativesOn {Ω : Set V} (f : V → E)
    (D : Ω × V → PettisWeakCompletion E) : Prop :=
  ∀ (x : Ω) (v : V),
    Tendsto (fun h : k ↦ algebraMap k ℂ h⁻¹ •
      toPettisWeakCompletion E (f ((x : V) + h • v) - f x))
      (𝓝[{h : k | h ≠ 0 ∧ (x : V) + h • v ∈ Ω}] 0) (𝓝 (D (x, v)))

/-- Paper: Definition C.5.1.8(2), p. 946. Gâteaux differentiability in the weak
completion means that every directional limit exists there. -/
def WeakGateauxDifferentiableOn (Ω : Set V) (f : V → E) : Prop :=
  ∃ D : Ω × V → PettisWeakCompletion E, HasWeakDirectionalDerivativesOn (k := k) f D

/-- Paper: Definition C.5.1.8(3), p. 946. A strong continuous differential is a
jointly continuous vector-valued lift of the differential in the weak completion. -/
def HasStrongDifferentialOn {Ω : Set V} (f : V → E) (D : Ω × V → E) : Prop :=
  Continuous D ∧ HasWeakCompletionDifferentialOn (k := k) f (toPettisWeakCompletion E ∘ D)

/-- Paper: Definition C.5.1.8(3), p. 946. Strong continuous differentiability means
that such a differential exists and takes values in the original space. -/
def VectorContDiffOn (Ω : Set V) (f : V → E) : Prop :=
  ∃ D : Ω × V → E, HasStrongDifferentialOn (k := k) f D

/-- Paper: Definition C.5.1.8, p. 946. The identity on the complex line has the
identity differential and the expected directional limits in the weak completion. -/
theorem vectorDifferentials_complex_id :
    let D : ↥(univ : Set ℂ) × ℂ → PettisWeakCompletion ℂ :=
      fun xv ↦ toPettisWeakCompletion ℂ xv.2
    HasWeakCompletionDifferentialOn (k := ℂ) id D ∧
      HasWeakDirectionalDerivativesOn (k := ℂ) id D ∧
      WeakGateauxDifferentiableOn (k := ℂ) univ (id : ℂ → ℂ) ∧
      HasStrongDifferentialOn (k := ℂ) (Ω := (univ : Set ℂ)) id Prod.snd ∧
      VectorContDiffOn (k := ℂ) univ (id : ℂ → ℂ) := by
  let L := toPettisWeakCompletion ℂ
  let D (p : ↥(univ : Set ℂ) × ℂ) := L p.2
  have hc : HasWeakCompletionDifferentialOn (k := ℂ) id D := by
    refine ⟨(continuous_toPettisWeakCompletion (E := ℂ)).comp continuous_snd, fun x ↦ ?_⟩
    refine ⟨⟨L, fun _ ↦ rfl⟩, ?_⟩
    simpa [D, L, map_sub] using
      (tendsto_const_nhds (x := (0 : PettisWeakCompletion ℂ))
        (f := 𝓝[(univ : Set ℂ) \ {(x : ℂ)}] (x : ℂ)))
  have hd : HasWeakDirectionalDerivativesOn (k := ℂ) id D := by
    intro x v
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hn : h ≠ 0 := hh.1
    change L v = algebraMap ℂ ℂ h⁻¹ • L ((x : ℂ) + h • v - x)
    rw [add_sub_cancel_left, map_smul]
    exact (inv_smul_smul₀ hn (L v)).symm
  have hs : HasStrongDifferentialOn (k := ℂ) (Ω := (univ : Set ℂ)) id Prod.snd :=
    ⟨continuous_snd, hc⟩
  exact ⟨hc, hd, ⟨D, hd⟩, hs, ⟨Prod.snd, hs⟩⟩

variable {d : ℕ}

local notation "W" => EuclideanSpace k (Fin d)

/-- Paper: Remark C.5.1.9, p. 947. The extension of the evaluation map from the
completion embeds its weak topology into the algebraic dual of the continuous dual. -/
theorem exists_completion_toPettisWeakCompletion [IsTopologicalAddGroup E] [ContinuousSMul ℂ E]
    [PolynormableSpace ℂ E] [T2Space E] :
    letI := IsTopologicalAddGroup.rightUniformSpace E
    haveI : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
    haveI := uniformContinuousConstSMul_of_continuousConstSMul ℂ E
    ∃ j : UniformSpace.Completion E →L[ℂ] PettisWeakCompletion E,
      (∀ x : E, j x = toPettisWeakCompletion E x) ∧
        IsEmbedding (fun x : WeakSpace ℂ (UniformSpace.Completion E) ↦
          j ((toWeakSpace ℂ (UniformSpace.Completion E)).symm x)) := by
  let := IsTopologicalAddGroup.rightUniformSpace E
  have : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
  have := uniformContinuousConstSMul_of_continuousConstSMul ℂ E
  -- Every continuous dual functional on E extends uniquely to the completion.
  let e : StrongDual ℂ E ≃ StrongDual ℂ (UniformSpace.Completion E) :=
    { toFun := ContinuousLinearMap.fromCompletion
      invFun := fun ψ ↦ ψ.comp (UniformSpace.Completion.toComplL : E →L[ℂ] UniformSpace.Completion E)
      left_inv := fun φ ↦ ContinuousLinearMap.ext fun x ↦ φ.fromCompletion_apply_coe x
      right_inv := fun ψ ↦ ContinuousLinearMap.fromCompletion_unique _ ψ fun _ ↦ rfl }
  let jLin : UniformSpace.Completion E →ₗ[ℂ] PettisWeakCompletion E :=
    { toFun := fun x ↦
        (show Module.Dual ℂ (StrongDual ℂ E) from
          { toFun := fun φ ↦ (e φ) x
            map_add' := fun φ ψ ↦ congrArg (fun f : StrongDual ℂ (UniformSpace.Completion E) ↦ f x)
              (ContinuousLinearMap.fromCompletion_unique (φ + ψ) (e φ + e ψ) fun a ↦ by
                simp [e])
            map_smul' := fun c φ ↦ congrArg (fun f : StrongDual ℂ (UniformSpace.Completion E) ↦ f x)
              (ContinuousLinearMap.fromCompletion_unique (c • φ) (c • e φ) fun a ↦ by
                simp [e]) })
      map_add' := fun x y ↦ LinearMap.ext fun φ ↦ (e φ).map_add x y
      map_smul' := fun c x ↦ LinearMap.ext fun φ ↦ (e φ).map_smul c x }
  let j : UniformSpace.Completion E →L[ℂ] PettisWeakCompletion E :=
    ⟨jLin, WeakBilin.continuous_of_continuous_eval _ fun φ ↦ (e φ).continuous⟩
  have hcoe (x : E) : j x = toPettisWeakCompletion E x :=
    LinearMap.ext fun φ ↦ φ.fromCompletion_apply_coe x
  have hind : IsInducing (fun x : WeakSpace ℂ (UniformSpace.Completion E) ↦
      j ((toWeakSpace ℂ (UniformSpace.Completion E)).symm x)) := by
    let hPi : (StrongDual ℂ (UniformSpace.Completion E) → ℂ) ≃ₜ (StrongDual ℂ E → ℂ) :=
      { toFun := fun g φ ↦ g (e φ)
        invFun := fun g ψ ↦ g (e.symm ψ)
        left_inv := fun g ↦ funext fun ψ ↦ congrArg g (e.apply_symm_apply ψ)
        right_inv := fun g ↦ funext fun φ ↦ congrArg g (e.symm_apply_apply φ)
        continuous_toFun := continuous_pi fun φ ↦ continuous_apply (e φ)
        continuous_invFun := continuous_pi fun ψ ↦ continuous_apply (e.symm ψ) }
    refine ⟨?_⟩
    change _ = induced (fun x : WeakSpace ℂ (UniformSpace.Completion E) ↦
      j ((toWeakSpace ℂ (UniformSpace.Completion E)).symm x))
      (induced (fun a : PettisWeakCompletion E ↦ fun φ ↦
        (show Module.Dual ℂ (StrongDual ℂ E) from a) φ) inferInstance)
    rw [induced_compose]
    change _ = induced (hPi ∘ fun x : WeakSpace ℂ (UniformSpace.Completion E) ↦
      fun ψ : StrongDual ℂ (UniformSpace.Completion E) ↦
        ψ ((toWeakSpace ℂ (UniformSpace.Completion E)).symm x)) inferInstance
    rw [← induced_compose, ← hPi.isInducing.eq_induced]
    rfl
  -- The completion of a polynormable space is polynormable, so its continuous dual separates points.
  have hExtSem (r : Seminorm ℂ E) (hr : Continuous r) :
      ∃ q : Seminorm ℂ (UniformSpace.Completion E), Continuous q ∧ ∀ a : E, q a = r a := by
    let qf : UniformSpace.Completion E → ℝ := UniformSpace.Completion.extension (r : E → ℝ)
    have hqf : Continuous qf := UniformSpace.Completion.continuous_extension
    have hqcoe (a : E) : qf a = r a :=
      UniformSpace.Completion.extension_coe
        (Seminorm.uniformContinuous_of_continuousAt_zero hr.continuousAt) a
    have hqadd (a b : UniformSpace.Completion E) : qf (a + b) ≤ qf a + qf b := by
      refine UniformSpace.Completion.induction_on₂ a b
        (isClosed_le (hqf.comp (continuous_fst.add continuous_snd))
          ((hqf.comp continuous_fst).add (hqf.comp continuous_snd))) fun u v ↦ ?_
      rw [← UniformSpace.Completion.coe_add, hqcoe, hqcoe, hqcoe]
      exact map_add_le_add r u v
    have hqsmul (c : ℂ) (a : UniformSpace.Completion E) : qf (c • a) = ‖c‖ * qf a := by
      refine UniformSpace.Completion.induction_on a
        (isClosed_eq (hqf.comp (continuous_const_smul c)) (continuous_const.mul hqf)) fun u ↦ ?_
      rw [← UniformSpace.Completion.coe_smul, hqcoe, hqcoe, map_smul_eq_mul]
    exact ⟨Seminorm.of qf hqadd hqsmul, hqf, hqcoe⟩
  have hPoly : PolynormableSpace ℂ (UniformSpace.Completion E) := by
    let p : SeminormFamily ℂ (UniformSpace.Completion E)
        {q : Seminorm ℂ (UniformSpace.Completion E) // Continuous q} := Subtype.val
    refine ⟨(p.withSeminorms_iff_nhds_eq_iInf).mpr (le_antisymm ?_ ?_)⟩
    · exact le_iInf fun q ↦ tendsto_iff_comap.mp (q.property.tendsto' 0 0 (map_zero q.val))
    · intro U hU
      obtain ⟨V, hV, hclosed, hVU⟩ := exists_mem_nhds_isClosed_subset hU
      have hpre : ((↑) : E → UniformSpace.Completion E) ⁻¹' V ∈ 𝓝 (0 : E) :=
        (UniformSpace.Completion.continuous_coe (α := E)).continuousAt.preimage_mem_nhds
          (by simpa using hV)
      obtain ⟨r, hr, hrV⟩ := (PolynormableSpace.hasBasis_zero_ball ℂ E).mem_iff.mp hpre
      obtain ⟨q, hq, hcoe⟩ := hExtSem r hr
      have hqV : q.ball 0 1 ⊆ V := by
        intro x hx
        have hx' : x ∈ {y : UniformSpace.Completion E | 1 ≤ q y} ∪ V := by
          refine UniformSpace.Completion.induction_on x
            ((isClosed_le continuous_const hq).union hclosed) fun a ↦ ?_
          by_cases ha : q a < 1
          · exact Or.inr (hrV (r.mem_ball_zero.mpr ((hcoe a) ▸ ha)))
          · exact Or.inl (le_of_not_gt ha)
        exact hx'.resolve_left (not_le_of_gt (q.mem_ball_zero.mp hx))
      apply iInf_le (fun i ↦ (𝓝 0).comap (p i)) ⟨q, hq⟩
      refine mem_comap.mpr ⟨Metric.ball 0 1, Metric.ball_mem_nhds _ one_pos, ?_⟩
      change q ⁻¹' Metric.ball 0 1 ⊆ U
      rw [← q.ball_zero_eq_preimage_ball]
      exact hqV.trans hVU
  have hinj : Injective j := by
    refine (injective_iff_map_eq_zero j).mpr fun x hx ↦ ?_
    by_contra hx0
    obtain ⟨q, hqx⟩ := (PolynormableSpace.withSeminorms ℂ (UniformSpace.Completion E)).separating_of_T1
      x hx0
    obtain ⟨ψ, _, hψ⟩ := exists_dual_norm_eq_seminorm q.val q.property x
    have hzero : ψ x = 0 := by
      have h := congrArg (fun z : PettisWeakCompletion E ↦
        (show Module.Dual ℂ (StrongDual ℂ E) from z) (e.symm ψ)) hx
      change (e (e.symm ψ)) x = 0 at h
      rwa [e.apply_symm_apply] at h
    rw [hzero, norm_zero] at hψ
    exact hqx hψ.symm
  exact ⟨j, hcoe, ⟨hind, fun a b hab ↦ (toWeakSpace ℂ _).symm.injective (hinj hab)⟩⟩

/-- Paper: Remark C.5.1.10, p. 947. Real Gâteaux differentiability on the complex
plane need not give complex differentiability. -/
theorem exists_realGateaux_not_complexDifferentiable :
    ∃ f : ℂ → ℂ, WeakGateauxDifferentiableOn (k := ℝ) univ f ∧ ¬ Differentiable ℂ f := by
  refine ⟨starRingEnd ℂ, ⟨fun xv ↦ toPettisWeakCompletion ℂ (starRingEnd ℂ xv.2), fun x v ↦ ?_⟩, ?_⟩
  · apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hn : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.1
    change toPettisWeakCompletion ℂ (starRingEnd ℂ v) =
      ((h⁻¹ : ℝ) : ℂ) • toPettisWeakCompletion ℂ
        (starRingEnd ℂ ((x : ℂ) + h • v) - starRingEnd ℂ x)
    rw [map_add, add_sub_cancel_left, Complex.real_smul, map_mul, Complex.conj_ofReal,
      ← smul_eq_mul, (toPettisWeakCompletion ℂ).map_smul, Complex.ofReal_inv]
    exact (inv_smul_smul₀ hn _).symm
  · intro hdiff
    have hd : HasDerivAt (starRingEnd ℂ) (deriv (starRingEnd ℂ) 0) 0 := (hdiff 0).hasDerivAt
    have hsl := hd.tendsto_slope_zero
    have hreal : Tendsto (fun r : ℝ ↦ (r : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨(Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun r hr ↦ Complex.ofReal_ne_zero.mpr hr⟩
    have himag : Tendsto (fun r : ℝ ↦ (r : ℂ) * Complex.I) (𝓝[≠] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_nhdsWithin_of_forall fun r hr ↦
        mul_ne_zero (Complex.ofReal_ne_zero.mpr hr) Complex.I_ne_zero⟩
      have h : Continuous (fun r : ℝ ↦ (r : ℂ) * Complex.I) :=
        Complex.continuous_ofReal.mul continuous_const
      simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
    have h1 : deriv (starRingEnd ℂ) 0 = 1 := by
      refine tendsto_nhds_unique (hsl.comp hreal) (tendsto_const_nhds.congr' ?_)
      filter_upwards [self_mem_nhdsWithin] with r hr
      have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
      simp [Function.comp_apply, hr']
    have h2 : deriv (starRingEnd ℂ) 0 = -1 := by
      refine tendsto_nhds_unique (hsl.comp himag) (tendsto_const_nhds.congr' ?_)
      filter_upwards [self_mem_nhdsWithin] with r hr
      have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
      simp only [Function.comp_apply, zero_add, map_zero, sub_zero, map_mul, Complex.conj_ofReal,
        Complex.conj_I, smul_eq_mul, mul_neg, mul_inv]
      field_simp [hr']
    have h12 : (1 : ℂ) = -1 := h1.symm.trans h2
    norm_num at h12

/-- Paper: Remark C.5.1.10, p. 947. For a scalar function of one complex variable
the complex Gâteaux condition is ordinary complex differentiability. -/
theorem weakGateaux_complex_iff_differentiableOn {Ω : Set ℂ} (hΩ : IsOpen Ω) (f : ℂ → ℂ) :
    WeakGateauxDifferentiableOn (k := ℂ) Ω f ↔ DifferentiableOn ℂ f Ω := by
  constructor
  · rintro ⟨D, hD⟩ x hx
    have h := (WeakBilin.tendsto_iff_forall_eval_tendsto _ injective_id).1
      (hD ⟨x, hx⟩ 1) (ContinuousLinearMap.id ℂ ℂ)
    change Tendsto (fun h : ℂ ↦ h⁻¹ * (f (x + h • (1 : ℂ)) - f x))
      (𝓝[{h : ℂ | h ≠ 0 ∧ x + h • (1 : ℂ) ∈ Ω}] 0)
      (𝓝 ((show Module.Dual ℂ (StrongDual ℂ ℂ) from D (⟨x, hx⟩, 1)) (ContinuousLinearMap.id ℂ ℂ)))
      at h
    have hmem : {t : ℂ | x + t ∈ Ω} ∈ 𝓝 (0 : ℂ) :=
      (hΩ.preimage (continuous_const.add continuous_id)).mem_nhds (by simpa using hx)
    have hfilt : 𝓝[{h : ℂ | h ≠ 0 ∧ x + h • (1 : ℂ) ∈ Ω}] (0 : ℂ) = 𝓝[≠] 0 := by
      have hs : {h : ℂ | h ≠ 0 ∧ x + h • (1 : ℂ) ∈ Ω} = {0}ᶜ ∩ {t : ℂ | x + t ∈ Ω} := by
        ext t; simp
      rw [hs, nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds hmem)]
    rw [hfilt] at h
    have hd : HasDerivAt f ((show Module.Dual ℂ (StrongDual ℂ ℂ) from D (⟨x, hx⟩, 1))
        (ContinuousLinearMap.id ℂ ℂ)) x :=
      hasDerivAt_iff_tendsto_slope_zero.mpr (by simpa [smul_eq_mul] using h)
    exact hd.differentiableAt.differentiableWithinAt
  · intro hf
    refine ⟨fun xv ↦ toPettisWeakCompletion ℂ (xv.2 * deriv f xv.1), fun x v ↦ ?_⟩
    apply (PettisWeakCompletion.tendsto_iff ℂ).2
    intro φ
    have hdx : HasDerivAt f (deriv f x) ((x : ℂ) + (0 : ℂ) • v) := by
      simpa only [zero_smul, add_zero] using
        ((hf x x.property).differentiableAt (hΩ.mem_nhds x.property)).hasDerivAt
    have hline : HasDerivAt (fun t : ℂ ↦ φ (f ((x : ℂ) + t • v))) (φ (v * deriv f x)) 0 := by
      have h1 : HasDerivAt (fun t : ℂ ↦ (x : ℂ) + t • v) v 0 := by
        simpa using ((hasDerivAt_id' (0 : ℂ)).smul_const v).const_add (x : ℂ)
      have h2 : HasDerivAt (fun t : ℂ ↦ f ((x : ℂ) + t • v)) (deriv f x * v) 0 :=
        hdx.comp 0 h1
      simpa only [mul_comm, Function.comp_def] using φ.hasFDerivAt.comp_hasDerivAt 0 h2
    have hslope := hline.tendsto_slope_zero
    have hfilt : 𝓝[{h : ℂ | h ≠ 0 ∧ (x : ℂ) + h • v ∈ Ω}] 0 ≤ 𝓝[≠] 0 :=
      nhdsWithin_mono _ fun _ ht ↦ ht.1
    change Tendsto (fun h : ℂ ↦ h⁻¹ * φ (f ((x : ℂ) + h • v) - f x))
      (𝓝[{h : ℂ | h ≠ 0 ∧ (x : ℂ) + h • v ∈ Ω}] 0) (𝓝 (φ (v * deriv f x)))
    simpa only [zero_add, zero_smul, zero_mul, add_zero, smul_eq_mul, map_sub] using
      hslope.mono_left hfilt

/-- Paper: Lemma C.5.1.12, p. 947. The scalar weak differential and the differential
from the weak-completion remainder agree at each base point and direction. -/
theorem hasWeakCompletionDifferentialOn_iff {Ω : Set W} (hΩ : IsOpen Ω) (f : W → E)
    (D : Ω × W → PettisWeakCompletion E) :
    HasWeakCompletionDifferentialOn (k := k) f D ↔
      HasWeakDifferentialOn k f D ∧ Continuous D := by
  let ev (φ : StrongDual ℂ E) : PettisWeakCompletion E →ₗ[k] ℂ :=
    { toFun := fun z ↦ (show Module.Dual ℂ (StrongDual ℂ E) from z) φ
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun c z ↦ by
        change algebraMap k ℂ c * _ = c • _
        rw [Algebra.smul_def] }
  let rem (x : Ω) (y : W) : PettisWeakCompletion E :=
    ((‖y - (x : W)‖⁻¹ : ℝ) : ℂ) •
      (toPettisWeakCompletion E (f y) - toPettisWeakCompletion E (f x) - D (x, y - (x : W)))
  have scalar (x : Ω) (φ : StrongDual ℂ E) (L : W →L[k] ℂ)
      (heval : ∀ v, ev φ (D (x, v)) = L v) :
      HasFDerivWithinAt (φ ∘ f) L Ω x ↔
        Tendsto (fun y ↦ ev φ (rem x y)) (𝓝[Ω \ {(x : W)}] (x : W)) (𝓝 0) := by
    rw [← hasFDerivWithinAt_sdiff_singleton_self, hasFDerivWithinAt_iff_tendsto]
    conv_rhs => rw [tendsto_zero_iff_norm_tendsto_zero]
    change _ ↔ Tendsto (fun y ↦ ‖((‖y - (x : W)‖⁻¹ : ℝ) : ℂ) *
      (φ (f y) - φ (f x) - ev φ (D (x, y - (x : W))))‖) _ _
    simp only [heval, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_inv,
      abs_of_nonneg (norm_nonneg _), Function.comp_apply]
  constructor
  · rintro ⟨hc, h⟩
    refine ⟨fun φ x ↦ ?_, hc⟩
    obtain ⟨⟨A, hA⟩, hrem⟩ := h x
    let L : W →L[k] ℂ := ((ev φ).comp A).toContinuousLinearMap
    have heval (v : W) : ev φ (D (x, v)) = L v := by
      rw [hA]
      rfl
    refine ⟨L, (scalar x φ L heval).2 ?_, heval⟩
    exact ((WeakBilin.tendsto_iff_forall_eval_tendsto _ injective_id).1 hrem) φ
  · rintro ⟨h, hc⟩
    refine ⟨hc, fun x ↦ ?_⟩
    have eval_eq (φ : StrongDual ℂ E) (v : W) :
        ev φ (D (x, v)) = fderivWithin k (φ ∘ f) Ω x v := by
      obtain ⟨L, hL, heval⟩ := h φ x
      rw [hL.fderivWithin (hΩ.uniqueDiffOn x x.property)]
      exact heval v
    constructor
    · refine ⟨{ toFun := fun v ↦ D (x, v)
                map_add' := fun v w ↦ ?_
                map_smul' := fun c v ↦ ?_ }, fun _ ↦ rfl⟩
      · apply LinearMap.ext
        intro φ
        change ev φ (D (x, v + w)) = ev φ (D (x, v) + D (x, w))
        rw [map_add, eval_eq, eval_eq, eval_eq, map_add]
      · apply LinearMap.ext
        intro φ
        change ev φ (D (x, c • v)) = algebraMap k ℂ c * ev φ (D (x, v))
        rw [eval_eq, eval_eq, map_smul, Algebra.smul_def]
    · apply (WeakBilin.tendsto_iff_forall_eval_tendsto _ injective_id).2
      intro φ
      obtain ⟨L, hL, heval⟩ := h φ x
      exact (scalar x φ L heval).1 hL

/-- Paper: Lemma C.5.1.12, p. 947. A continuous differential in the weak completion
gives the weak Gâteaux derivatives, with derivative zero in the zero direction. -/
theorem HasWeakCompletionDifferentialOn.hasWeakDirectionalDerivativesOn {Ω : Set W}
    (hΩ : IsOpen Ω) {f : W → E} {D : Ω × W → PettisWeakCompletion E}
    (hD : HasWeakCompletionDifferentialOn (k := k) f D) :
    HasWeakDirectionalDerivativesOn (k := k) f D := by
  intro x v
  apply (WeakBilin.tendsto_iff_forall_eval_tendsto _ injective_id).2
  intro φ
  obtain ⟨L, hL, heval⟩ := ((hasWeakCompletionDifferentialOn_iff hΩ f D).1 hD).1 φ x
  have hline := ((hL.hasFDerivAt (hΩ.mem_nhds x.property)).hasLineDerivAt v).tendsto_slope_zero
  have hfilter : 𝓝[{h : k | h ≠ 0 ∧ (x : W) + h • v ∈ Ω}] 0 ≤ 𝓝[≠] 0 :=
    nhdsWithin_mono _ fun _ ht ↦ ht.1
  change Tendsto (fun h : k ↦ algebraMap k ℂ h⁻¹ * φ (f ((x : W) + h • v) - f x))
    _ (𝓝 ((show Module.Dual ℂ (StrongDual ℂ E) from D (x, v)) φ))
  rw [heval]
  simpa only [Function.comp_apply, Algebra.smul_def, map_sub] using hline.mono_left hfilter

variable [IsTopologicalAddGroup E] [ContinuousSMul ℂ E] [PolynormableSpace ℂ E] [T2Space E]

/-- Paper: Lemma C.5.1.13(1), p. 948. On each closed ball in the domain the normalized
differences of distinct points form a bounded set in the given topology. -/
def LocallyBoundedDifferenceQuotients (f : W → E) (Ω : Set W) : Prop :=
  ∀ (c : W) (r : ℝ), Metric.closedBall c r ⊆ Ω →
    IsVonNBounded ℂ {z : E | ∃ x ∈ Metric.closedBall c r, ∃ y ∈ Metric.closedBall c r,
      x ≠ y ∧ z = ((‖y - x‖⁻¹ : ℝ) : ℂ) • (f y - f x)}

/-- Paper: Lemma C.5.1.13(1), p. 948. A weakly continuously differentiable map
has bounded normalized differences on each closed ball in its domain. -/
theorem WeaklyContDiffOn.locallyBoundedDifferenceQuotients {Ω : Set W} (hΩ : IsOpen Ω)
    (hd : 1 ≤ d) {f : W → E} (hf : WeaklyContDiffOn k f Ω) :
    LocallyBoundedDifferenceQuotients f Ω := by
  intro c r hball
  apply isVonNBounded_of_dual_bounded
  intro φ
  have hφ : ContDiffOn k 1 (φ ∘ f) Ω := (weaklyContDiffOn_iff_scalar hΩ f).mp hf φ
  have hcont : ContinuousOn (fderivWithin k (φ ∘ f) Ω) (Metric.closedBall c r) :=
    (hφ.continuousOn_fderivWithin hΩ.uniqueDiffOn le_rfl).mono hball
  obtain ⟨C, hC⟩ := ((isCompact_closedBall c r).image_of_continuousOn hcont).isBounded.exists_norm_le
  refine ⟨max C 0, ?_⟩
  rintro _ ⟨x, hx, y, hy, hxy, rfl⟩
  have hdiff (z : W) (hz : z ∈ Metric.closedBall c r) : DifferentiableAt k (φ ∘ f) z :=
    (hφ.differentiableOn_one z (hball hz)).differentiableAt (hΩ.mem_nhds (hball hz))
  have hbound (z : W) (hz : z ∈ Metric.closedBall c r) : ‖fderiv k (φ ∘ f) z‖ ≤ max C 0 := by
    have heq : fderiv k (φ ∘ f) z = fderivWithin k (φ ∘ f) Ω z :=
      (fderivWithin_of_isOpen hΩ (hball hz)).symm
    rw [heq]
    exact (hC _ (mem_image_of_mem _ hz)).trans (le_max_left _ _)
  have hmean := (convex_closedBall c r).norm_image_sub_le_of_norm_fderiv_le hdiff hbound hx hy
  have hpos : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hxy))
  change ‖φ (((‖y - x‖⁻¹ : ℝ) : ℂ) • (f y - f x))‖ ≤ max C 0
  rw [map_smul, map_sub φ, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
  exact (inv_mul_le_iff₀ hpos).mpr (by simpa only [mul_comm, Function.comp_apply] using hmean)

/-- Paper: Lemma C.5.1.13(1), p. 948. A weakly continuously differentiable
vector-valued map is continuous for the given topology. -/
theorem WeaklyContDiffOn.continuousOn {Ω : Set W} (hΩ : IsOpen Ω)
    (hd : 1 ≤ d) {f : W → E}
    (hf : WeaklyContDiffOn k f Ω) : ContinuousOn f Ω := by
  obtain ⟨D, hD, _⟩ := hf
  intro x hx
  apply Filter.tendsto_of_seq_tendsto
  intro u hu
  have hux : Tendsto u atTop (𝓝 x) := hu.mono_right nhdsWithin_le_nhds
  let r (n : ℕ) : ℂ := ‖u n - x‖
  let q (n : ℕ) := (r n)⁻¹ • (f (u n) - f x)
  have hr (n : ℕ) : ‖r n‖ = ‖u n - x‖ := by
    simp [r]
  -- Each scalar derivative bounds the normalized increments along the sequence.
  have hq : IsVonNBounded ℂ (range q) := by
    apply (isVonNBounded_iff_dual_image _).2
    intro φ
    obtain ⟨L, hL, _⟩ := hD φ ⟨x, hx⟩
    obtain ⟨C, hC, hbound⟩ := (hL.hasFDerivAt (hΩ.mem_nhds hx)).isBigO_sub.exists_pos
    have hev : ∀ᶠ n in atTop, ‖φ (q n)‖ ≤ C := by
      filter_upwards [hux.eventually hbound.bound] with n hn
      simp only [q, map_smul, map_sub, norm_smul, norm_inv, hr]
      by_cases hzero : u n = x
      · simp [hzero, hC.le]
      · have hpos : 0 < ‖u n - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzero)
        exact (inv_mul_le_iff₀ hpos).mpr (by simpa [mul_comm, Function.comp_apply] using hn)
    obtain ⟨M, hM⟩ := (isBoundedUnder_of_eventually_le hev).bddAbove_range
    refine isBounded_iff_forall_norm_le.mpr ⟨M, ?_⟩
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    exact hM (mem_range_self n)
  have hrt : Tendsto r atTop (𝓝 0) := by
    have hz : Tendsto (fun n ↦ ‖u n - x‖) atTop (𝓝 0) := by
      simpa using (hux.sub (tendsto_const_nhds (x := x))).norm
    simpa [r, Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp hz
  apply tendsto_sub_nhds_zero_iff.mp
  apply (hq.smul_tendsto_zero (Eventually.of_forall fun n ↦ mem_range_self n) hrt).congr
  intro n
  change r n • ((r n)⁻¹ • (f (u n) - f x)) = f (u n) - f x
  by_cases hn : u n = x
  · simp [hn]
  · exact smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hn))) _

/-- Paper: Lemma C.5.1.13(2), p. 948. A jointly continuous vector-valued weak
differential is a strong continuous differential. -/
theorem hasStrongDifferentialOn_of_weak {Ω : Set W} (hΩ : IsOpen Ω)
    (hd : 1 ≤ d) {f : W → E}
    {D : Ω × W → E} (hD : HasWeakDifferentialOn k f (toPettisWeakCompletion E ∘ D))
    (hc : Continuous D) : HasStrongDifferentialOn (k := k) f D := by
  refine ⟨hc, (hasWeakCompletionDifferentialOn_iff hΩ f _).2 ⟨hD, ?_⟩⟩
  exact (continuous_toPettisWeakCompletion (E := E)).comp hc

/-- Paper: Lemma C.5.1.13(2), p. 948. The normalized remainder at each base
point tends to zero in the given topology of the range, for arbitrary increments
remaining in the open domain. -/
theorem HasStrongDifferentialOn.tendsto_remainder {Ω : Set W} (hΩ : IsOpen Ω) (hd : 1 ≤ d)
    {f : W → E} {D : Ω × W → E} (hD : HasStrongDifferentialOn (k := k) f D) (x : Ω) :
    Tendsto (fun y : W ↦ ((‖y - (x : W)‖⁻¹ : ℝ) : ℂ) •
      (f y - f x - D (x, y - (x : W)))) (𝓝[Ω \ {(x : W)}] (x : W)) (𝓝 0) := by
  have hweak : HasWeakDifferentialOn k f (toPettisWeakCompletion E ∘ D) :=
    ((hasWeakCompletionDifferentialOn_iff hΩ f _).1 hD.2).1
  have hinj : Injective (toPettisWeakCompletion E) := fun a b hab ↦
    (toWeakSpace ℂ E).injective
      ((isEmbedding_toPettisWeakCompletion (E := E)).injective (by simpa using hab))
  have hzero (z : Ω) : D (z, 0) = 0 := by
    obtain ⟨⟨L, hL⟩, _⟩ := hD.2.2 z
    apply hinj
    change (toPettisWeakCompletion E ∘ D) (z, 0) = toPettisWeakCompletion E 0
    rw [hL 0, map_zero, map_zero]
  have hsmul (z : Ω) (c : k) (v : W) : D (z, c • v) = algebraMap k ℂ c • D (z, v) := by
    obtain ⟨⟨L, hL⟩, _⟩ := hD.2.2 z
    apply hinj
    change (toPettisWeakCompletion E ∘ D) (z, c • v) =
      toPettisWeakCompletion E (algebraMap k ℂ c • D (z, v))
    rw [hL (c • v), map_smul, map_smul, ← hL v]
    rfl
  apply ((PolynormableSpace.withSeminorms ℂ E).tendsto_nhds _ _).2
  intro p ε hε
  let F : Ω × W → ℝ := fun q ↦ p.val (D (q.1, q.2) - D (x, q.2))
  have hF : Continuous F :=
    p.property.comp (hD.1.sub (hD.1.comp (continuous_const.prodMk continuous_snd)))
  -- Joint continuity on the compact unit sphere controls the differential variation near x.
  have hsub : ({x} : Set Ω) ×ˢ Metric.sphere (0 : W) 1 ⊆ F ⁻¹' Iio (ε / 2) := by
    rintro ⟨z, u⟩ ⟨hz, _⟩
    obtain rfl : z = x := mem_singleton_iff.mp hz
    simpa [F] using half_pos hε
  obtain ⟨U, V, hUo, _, hxU, hSV, hUV⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_sphere (0 : W) 1) (isOpen_Iio.preimage hF) hsub
  have hU_nhds : U ∈ 𝓝 x := hUo.mem_nhds (hxU (mem_singleton x))
  obtain ⟨r₁, hr₁, hr₁U⟩ := Metric.mem_nhds_iff.mp hU_nhds
  obtain ⟨r₂, hr₂, hr₂Ω⟩ := Metric.mem_nhds_iff.mp (hΩ.mem_nhds x.property)
  let r := min r₁ r₂
  have hr : 0 < r := lt_min hr₁ hr₂
  have hrΩ : Metric.ball (x : W) r ⊆ Ω :=
    (Metric.ball_subset_ball (min_le_right _ _)).trans hr₂Ω
  have hcontrol (z : W) (hz : z ∈ Metric.ball (x : W) r) (v : W) :
      p.val (D (⟨z, hrΩ hz⟩, v) - D (x, v)) ≤ (ε / 2) * ‖v‖ := by
    by_cases hv : v = 0
    · simp [hv, hzero]
    · have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      let u : W := (algebraMap ℝ k ‖v‖⁻¹) • v
      have hu : u ∈ Metric.sphere (0 : W) 1 := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_algebraMap',
          Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hvpos.le), inv_mul_cancel₀ hvpos.ne']
      have hvu : (algebraMap ℝ k ‖v‖) • u = v := by
        simp only [u, smul_smul, ← map_mul, mul_inv_cancel₀ hvpos.ne', map_one, one_smul]
      have hzU : (⟨z, hrΩ hz⟩ : Ω) ∈ U := by
        apply hr₁U
        change dist z (x : W) < r₁
        exact (Metric.mem_ball.mp hz).trans_le (min_le_left _ _)
      have hlt : p.val (D (⟨z, hrΩ hz⟩, u) - D (x, u)) < ε / 2 :=
        hUV (show ((⟨z, hrΩ hz⟩ : Ω), u) ∈ U ×ˢ V from ⟨hzU, hSV hu⟩)
      have hscale : D (⟨z, hrΩ hz⟩, v) - D (x, v) =
          algebraMap k ℂ (algebraMap ℝ k ‖v‖) • (D (⟨z, hrΩ hz⟩, u) - D (x, u)) := by
        rw [smul_sub, ← hsmul ⟨z, hrΩ hz⟩ (algebraMap ℝ k ‖v‖) u,
          ← hsmul x (algebraMap ℝ k ‖v‖) u, hvu]
      rw [hscale, map_smul_eq_mul, norm_algebraMap', norm_algebraMap',
        Real.norm_eq_abs, abs_of_nonneg hvpos.le, mul_comm]
      exact mul_le_mul_of_nonneg_right hlt.le hvpos.le
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (x : W) hr),
    self_mem_nhdsWithin] with y hyb hyΩ
  have hne : y ≠ (x : W) := hyΩ.2
  have hpos : 0 < ‖y - (x : W)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  let rem : E := ((‖y - (x : W)‖⁻¹ : ℝ) : ℂ) • (f y - f x - D (x, y - (x : W)))
  obtain ⟨φ, hφ, heq⟩ := exists_dual_norm_eq_seminorm p.val p.property rem
  obtain ⟨Lx, _, hevalx⟩ := hweak φ x
  have hevalx' (v : W) : φ (D (x, v)) = Lx v := hevalx v
  let g (z : W) : ℂ := φ (f z) - Lx z
  have hgderiv (z : W) (hz : z ∈ Metric.ball (x : W) r) :
      ∃ Lz : W →L[k] ℂ, HasFDerivAt g (Lz - Lx) z ∧
        ∀ v, φ (D (⟨z, hrΩ hz⟩, v)) = Lz v := by
    obtain ⟨Lz, hLz, hevalz⟩ := hweak φ ⟨z, hrΩ hz⟩
    exact ⟨Lz, (hLz.hasFDerivAt (hΩ.mem_nhds (hrΩ hz))).sub Lx.hasFDerivAt, hevalz⟩
  have hdiff (z : W) (hz : z ∈ Metric.ball (x : W) r) : DifferentiableAt k g z := by
    obtain ⟨Lz, hLz, _⟩ := hgderiv z hz
    exact hLz.differentiableAt
  have hbound (z : W) (hz : z ∈ Metric.ball (x : W) r) : ‖fderiv k g z‖ ≤ ε / 2 := by
    obtain ⟨Lz, hLz, hevalz⟩ := hgderiv z hz
    rw [hLz.fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (half_pos hε).le fun v ↦ ?_
    change ‖Lz v - Lx v‖ ≤ (ε / 2) * ‖v‖
    rw [← hevalz v, ← hevalx' v, ← map_sub]
    exact (hφ _).trans (hcontrol z hz v)
  have hmean := (convex_ball (x : W) r).norm_image_sub_le_of_norm_fderiv_le hdiff hbound
    (Metric.mem_ball_self hr) hyb
  change p.val (rem - 0) < ε
  rw [sub_zero, ← heq]
  have hscalar : φ rem = ((‖y - (x : W)‖⁻¹ : ℝ) : ℂ) * (g y - g x) := by
    simp only [rem, g, map_smul, map_sub, smul_eq_mul, hevalx']
    ring
  rw [hscalar, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr hpos.le)]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  exact (inv_mul_le_iff₀ hpos).mpr (by simpa only [mul_comm] using hmean)

/-- Paper: Lemma C.5.1.13(2), p. 948. Directional difference quotients converge in
the given vector topology to the jointly continuous vector-valued weak differential. -/
theorem tendsto_directional_of_weakDifferential {Ω : Set W} (hΩ : IsOpen Ω)
    (hd : 1 ≤ d) {f : W → E}
    {D : Ω × W → E} (hD : HasWeakDifferentialOn k f (toPettisWeakCompletion E ∘ D))
    (hc : Continuous D) (x : Ω) (v : W) :
    Tendsto (fun h : k ↦ algebraMap k ℂ h⁻¹ • (f ((x : W) + h • v) - f x))
      (𝓝[{h : k | h ≠ 0 ∧ (x : W) + h • v ∈ Ω}] 0) (𝓝 (D (x, v))) := by
  let line (t : k) := (x : W) + t • v
  have hline (t : k) : HasDerivAt line v t := by
    simpa [line] using ((hasDerivAt_id' t).smul_const v).const_add (x : W)
  have hlim : Tendsto line (𝓝 0) (𝓝 (x : W)) := by
    simpa [line] using (hline 0).continuousAt.tendsto
  apply ((PolynormableSpace.withSeminorms ℂ E).tendsto_nhds _ _).2
  intro p ε hε
  -- Joint continuity bounds the variation of the differential in this seminorm.
  have hc' : Continuous (fun y : Ω ↦ p.val (D (y, v) - D (x, v))) :=
    p.property.comp ((hc.comp (continuous_id.prodMk continuous_const)).sub continuous_const)
  have hnear : ∀ᶠ y : Ω in 𝓝 x, p.val (D (y, v) - D (x, v)) < ε / 2 :=
    hc'.continuousAt.eventually_lt continuousAt_const (by simpa using half_pos hε)
  obtain ⟨r, hr, hcontrol⟩ := Metric.eventually_nhds_iff.mp hnear
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp
    ((hlim.eventually (hΩ.mem_nhds x.property)).and
      (hlim.eventually (Metric.ball_mem_nhds (x : W) hr)))
  let B := Metric.ball (0 : k) δ
  have hin (t : k) (ht : t ∈ B) : line t ∈ Ω := (hball t ht).1
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : k) hδ),
    self_mem_nhdsWithin] with h hb hh
  have hn : h ≠ 0 := hh.1
  obtain ⟨φ, hφ, heq⟩ := exists_dual_norm_eq_seminorm p.val p.property
    (algebraMap k ℂ h⁻¹ • (f (line h) - f x) - D (x, v))
  -- Apply the scalar mean-value estimate after subtracting the tangent at zero.
  let g (t : k) := φ (f (line t)) - t • φ (D (x, v))
  have hderiv (t : k) (ht : t ∈ B) :
      HasDerivAt g (φ (D (⟨line t, hin t ht⟩, v) - D (x, v))) t := by
    obtain ⟨L, hL, heval⟩ := hD φ ⟨line t, hin t ht⟩
    have hL' := (hL.hasFDerivAt (hΩ.mem_nhds (hin t ht))).comp_hasDerivAt t (hline t)
    have he : φ (D (⟨line t, hin t ht⟩, v)) = L v := heval v
    simpa [g, Function.comp_def, Pi.sub_def, map_sub, he] using
      hL'.sub ((hasDerivAt_id' t).smul_const (φ (D (x, v))))
  have hmean := (convex_ball (0 : k) δ).norm_image_sub_le_of_norm_deriv_le
    (fun t ht ↦ (hderiv t ht).differentiableAt) (fun t ht ↦ by
      rw [(hderiv t ht).deriv]
      exact (hφ _).trans (hcontrol (y := ⟨line t, hin t ht⟩) (hball t ht).2).le)
    (Metric.mem_ball_self hδ) hb
  change p.val (algebraMap k ℂ h⁻¹ • (f (line h) - f x) - D (x, v)) < ε
  rw [← heq]
  have hscalar : φ (algebraMap k ℂ h⁻¹ • (f (line h) - f x) - D (x, v)) =
      h⁻¹ • (g h - g 0) := by
    simp [g, line, map_sub, Algebra.smul_def, mul_sub, hn, sub_right_comm]
  rw [hscalar, norm_smul, norm_inv]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  exact (inv_mul_le_iff₀ (norm_pos_iff.mpr hn)).2 (by simpa [mul_comm] using hmean)

end Differentials

section PartialDifferentials

variable {k E : Type*} [RCLike k] [NormedAlgebra k ℂ] {d : ℕ}
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]

local notation "V" => EuclideanSpace k (Fin d)

/-- Paper: Definition C.5.1.14, p. 951. Every scalar evaluation has a derivative
along the specified standard coordinate line at every point of the domain. -/
def WeaklyPartialDifferentiableOn (i : Fin d) (f : V → E) (Ω : Set V) : Prop :=
  ∀ (φ : StrongDual ℂ E) (x : Ω),
    DifferentiableWithinAt k (fun t : k ↦ φ (f ((x : V) + t • EuclideanSpace.single i 1)))
      {t | (x : V) + t • EuclideanSpace.single i 1 ∈ Ω} 0

/-- Paper: Definition C.5.1.14, p. 951. The weak partial derivative evaluated at a
functional is the ordinary partial derivative of the scalar evaluation. -/
def HasWeakPartialOn {Ω : Set V} (i : Fin d) (f : V → E)
    (D : Ω → PettisWeakCompletion E) : Prop :=
  ∀ (φ : StrongDual ℂ E) (x : Ω),
    HasDerivWithinAt (fun t : k ↦ φ (f ((x : V) + t • EuclideanSpace.single i 1)))
      ((show Module.Dual ℂ (StrongDual ℂ E) from D x) φ)
      {t | (x : V) + t • EuclideanSpace.single i 1 ∈ Ω} 0

/-- Paper: Definition C.5.1.14, p. 951. On an open set, weak differentiability in a
coordinate direction is equivalent to existence of a unique weak partial derivative. -/
theorem weaklyPartialDifferentiableOn_iff_existsUnique {Ω : Set V} (hΩ : IsOpen Ω)
    (i : Fin d) (f : V → E) :
    WeaklyPartialDifferentiableOn i f Ω ↔
      ∃! D : Ω → PettisWeakCompletion E, HasWeakPartialOn i f D := by
  let line (x : Ω) (t : k) := (x : V) + t • EuclideanSpace.single i 1
  let S (x : Ω) := line x ⁻¹' Ω
  have huniq (x : Ω) : UniqueDiffWithinAt k (S x) 0 := by
    have hc : Continuous (line x) := continuous_const.add (continuous_id.smul continuous_const)
    exact (hΩ.preimage hc).uniqueDiffWithinAt (by simp [line])
  constructor
  · intro hf
    let D (x : Ω) : Module.Dual ℂ (StrongDual ℂ E) :=
      { toFun := fun φ ↦ derivWithin (fun t ↦ φ (f (line x t))) (S x) 0
        map_add' := fun φ ψ ↦ by
          change derivWithin ((fun t ↦ φ (f (line x t))) + (fun t ↦ ψ (f (line x t)))) (S x) 0 = _
          exact derivWithin_add (hf φ x) (hf ψ x)
        map_smul' := fun c φ ↦ by
          change derivWithin (c • (fun t ↦ φ (f (line x t)))) (S x) 0 = _
          exact derivWithin_const_smul c (hf φ x) }
    refine ⟨D, fun φ x ↦ (hf φ x).hasDerivWithinAt, ?_⟩
    intro D' hD'
    funext x
    apply LinearMap.ext
    intro φ
    exact ((hD' φ x).derivWithin (huniq x)).symm
  · rintro ⟨D, hD, _⟩ φ x
    exact (hD φ x).differentiableWithinAt

/-- Paper: Lemma C.5.1.15, p. 951. A weak differential is jointly continuous
exactly when each weak coordinate partial exists and is continuous. -/
theorem weaklyContDiffOn_iff_continuous_weakPartials {Ω : Set V} (hΩ : IsOpen Ω)
    (hd : 1 ≤ d) (f : V → E) :
    WeaklyContDiffOn k f Ω ↔
      ∀ i : Fin d, ∃ D : Ω → PettisWeakCompletion E, HasWeakPartialOn i f D ∧ Continuous D := by
  classical
  let e (i : Fin d) := EuclideanSpace.single i (1 : k)
  constructor
  · rintro ⟨D, hD, hc⟩ i
    refine ⟨fun x ↦ D (x, e i), ?_, hc.comp (continuous_id.prodMk continuous_const)⟩
    intro φ x
    obtain ⟨L, hL, heval⟩ := hD φ x
    rw [heval (e i)]
    exact hL.hasLineDerivWithinAt (e i)
  · intro h
    choose P hP hPc using h
    let D (p : Ω × V) : PettisWeakCompletion E := ∑ i, algebraMap k ℂ (p.2 i) • P i p.1
    refine ⟨D, ?_, continuous_finsetSum _ fun i _ ↦ ?_⟩
    · intro φ x
      let ev : PettisWeakCompletion E →L[ℂ] ℂ := WeakBilin.eval _ φ
      let a (i : Fin d) (y : V) := if hy : y ∈ Ω then ev (P i ⟨y, hy⟩) else 0
      have hval (i : Fin d) (y : Ω) : a i y = ev (P i y) := dite_eq_left y.property
      have hc (i : Fin d) : ContinuousAt (a i) (x : V) := by
        apply ContinuousOn.continuousAt (s := Ω) _ (hΩ.mem_nhds x.property)
        apply continuousOn_iff_continuous_domRestrict.mpr
        change Continuous (fun y : Ω ↦ a i y)
        simp_rw [hval]
        exact ev.continuous.comp (hPc i)
      have ha (i : Fin d) : ∀ᶠ y in 𝓝 (x : V),
          HasLineDerivAt k (φ ∘ f) (a i y) y (e i) := by
        filter_upwards [hΩ.mem_nhds x.property] with y hy
        have hp : HasLineDerivWithinAt k (φ ∘ f) (ev (P i ⟨y, hy⟩)) Ω y (e i) := hP i φ ⟨y, hy⟩
        simpa only [a, dite_eq_left hy] using hp.hasLineDerivAt (hΩ.mem_nhds hy)
      refine ⟨_, (hasFDerivAt_of_continuous_coordinate_derivatives a ha hc).hasFDerivWithinAt,
        fun v ↦ ?_⟩
      change ev (∑ i, algebraMap k ℂ (v i) • P i x) = _
      rw [map_sum]
      simp only [map_smul, sum_apply, ContinuousLinearMap.smulRight_apply, hval, Algebra.smul_def]
      rfl
    · exact ((continuous_algebraMap k ℂ).comp
        ((EuclideanSpace.proj (𝕜 := k) i).continuous.comp continuous_snd)).smul
        ((hPc i).comp continuous_fst)

/-- Paper: Lemma C.5.1.16(1), p. 952. Evaluating a weak directional limit at a
continuous functional gives the scalar line derivative in that direction. -/
theorem HasWeakDirectionalDerivativesOn.hasDerivWithinAt
    {W : Type*} [NormedAddCommGroup W] [NormedSpace k W] {Ω : Set W}
    {f : W → E} {D : Ω × W → PettisWeakCompletion E}
    (hD : HasWeakDirectionalDerivativesOn (k := k) f D)
    (φ : StrongDual ℂ E) (x : Ω) (v : W) :
    HasDerivWithinAt (fun t : k ↦ φ (f ((x : W) + t • v)))
      ((show Module.Dual ℂ (StrongDual ℂ E) from D (x, v)) φ)
      ((fun t : k ↦ (x : W) + t • v) ⁻¹' Ω) 0 := by
  apply hasDerivWithinAt_iff_tendsto_slope.mpr
  have h := (WeakBilin.tendsto_iff_forall_eval_tendsto _ injective_id).1 (hD x v) φ
  change Tendsto (fun h : k ↦ algebraMap k ℂ h⁻¹ * φ (f ((x : W) + h • v) - f x))
    (𝓝[{h : k | h ≠ 0 ∧ (x : W) + h • v ∈ Ω}] 0)
    (𝓝 ((show Module.Dual ℂ (StrongDual ℂ E) from D (x, v)) φ)) at h
  have hs : ((fun t : k ↦ (x : W) + t • v) ⁻¹' Ω) \ {0} =
      {t : k | t ≠ 0 ∧ (x : W) + t • v ∈ Ω} := by
    ext t
    simp [and_comm]
  rw [hs, slope_fun_def]
  simpa only [sub_zero, vsub_eq_sub, zero_smul, add_zero, Algebra.smul_def,
    map_sub] using! h

/-- Paper: Lemma C.5.1.16(1), p. 952. Weak Gâteaux differentiability gives weak
differentiability in each standard coordinate direction. -/
theorem WeakGateauxDifferentiableOn.weaklyPartialDifferentiableOn {Ω : Set V}
    (hΩ : IsOpen Ω) {f : V → E} (hf : WeakGateauxDifferentiableOn (k := k) Ω f) (i : Fin d) :
    WeaklyPartialDifferentiableOn i f Ω := by
  obtain ⟨D, hD⟩ := hf
  intro φ x
  exact (hD.hasDerivWithinAt φ x (EuclideanSpace.single i 1)).differentiableWithinAt

/-- Continuity of a weak directional derivative on the coordinate slices suffices to
identify all its values with the scalar Fréchet differentials. -/
theorem HasWeakDirectionalDerivativesOn.hasWeakDifferentialOn {Ω : Set V} (hΩ : IsOpen Ω)
    (hd : 1 ≤ d) {f : V → E} {D : Ω × V → PettisWeakCompletion E}
    (hD : HasWeakDirectionalDerivativesOn (k := k) f D)
    (hc : ∀ i : Fin d, Continuous (fun x : Ω ↦ D (x, EuclideanSpace.single i 1))) :
    HasWeakDifferentialOn k f D := by
  have hf : WeaklyContDiffOn k f Ω := (weaklyContDiffOn_iff_continuous_weakPartials hΩ hd f).2
    fun i ↦ ⟨_, fun φ x ↦ hD.hasDerivWithinAt φ x (EuclideanSpace.single i 1), hc i⟩
  obtain ⟨_, hA, _⟩ := hf
  intro φ x
  obtain ⟨L, hL, _⟩ := hA φ x
  refine ⟨L, hL, fun v ↦ ?_⟩
  have hline : HasLineDerivWithinAt k (φ ∘ f)
      ((show Module.Dual ℂ (StrongDual ℂ E) from D (x, v)) φ) Ω x v := hD.hasDerivWithinAt φ x v
  exact (hline.hasLineDerivAt (hΩ.mem_nhds x.property)).unique
    ((hL.hasFDerivAt (hΩ.mem_nhds x.property)).hasLineDerivAt v)

/-- Paper: Lemma C.5.1.16(2), p. 952. A jointly continuous weak Gâteaux derivative
is the weak differential. -/
theorem hasWeakDifferentialOn_of_continuous_directional {Ω : Set V} (hΩ : IsOpen Ω)
    (hd : 1 ≤ d) {f : V → E} {D : Ω × V → PettisWeakCompletion E}
    (hD : HasWeakDirectionalDerivativesOn (k := k) f D) (hc : Continuous D) :
    HasWeakDifferentialOn k f D := by
  exact hD.hasWeakDifferentialOn hΩ hd fun _ ↦ hc.comp (continuous_id.prodMk continuous_const)

variable [IsTopologicalAddGroup E] [ContinuousSMul ℂ E] [PolynormableSpace ℂ E] [T2Space E]

/-- Paper: Lemma C.5.1.16(3), p. 952. An E-valued weak Gâteaux derivative continuous
in the base point for each direction is the strong continuous differential. -/
theorem hasStrongDifferentialOn_of_basepoint_continuous_directional {Ω : Set V}
    (hΩ : IsOpen Ω) (hd : 1 ≤ d) {f : V → E} {D : Ω × V → E}
    (hD : HasWeakDirectionalDerivativesOn (k := k) f (toPettisWeakCompletion E ∘ D))
    (hc : ∀ v : V, Continuous (fun x : Ω ↦ D (x, v))) :
    HasStrongDifferentialOn (k := k) f D := by
  classical
  have hp : ∀ i : Fin d, ∃ P : Ω → PettisWeakCompletion E,
      HasWeakPartialOn i f P ∧ Continuous P := by
    intro i
    refine ⟨fun x ↦ toPettisWeakCompletion E (D (x, EuclideanSpace.single i 1)), ?_,
      (continuous_toPettisWeakCompletion (E := E)).comp (hc _)⟩
    exact fun φ x ↦ hD.hasDerivWithinAt φ x _
  obtain ⟨A, hA, hAc⟩ := (weaklyContDiffOn_iff_continuous_weakPartials hΩ hd f).2 hp
  have hweak : HasWeakDifferentialOn k f (toPettisWeakCompletion E ∘ D) := by
    intro φ x
    obtain ⟨L, hL, hLA⟩ := hA φ x
    refine ⟨L, hL, fun v ↦ ?_⟩
    have hline := hD.hasDerivWithinAt φ x v
    have hline' := hL.hasLineDerivWithinAt v
    have hu : UniqueDiffWithinAt k ((fun t : k ↦ (x : V) + t • v) ⁻¹' Ω) 0 := by
      apply (hΩ.preimage (continuous_const.add (continuous_id.smul continuous_const))).uniqueDiffWithinAt
      simpa using x.property
    exact (hline.derivWithin hu).symm.trans (hline'.derivWithin hu)
  have hinj : Function.Injective (toPettisWeakCompletion E) := by
    intro a b hab
    apply (toWeakSpace ℂ E).injective
    apply (isEmbedding_toPettisWeakCompletion (E := E)).injective
    simpa using hab
  have hformula (x : Ω) (v : V) :
      D (x, v) = ∑ i : Fin d, algebraMap k ℂ (v i) • D (x, EuclideanSpace.single i 1) := by
    apply hinj
    apply LinearMap.ext
    intro φ
    obtain ⟨L, _, hL⟩ := hweak φ x
    change φ (D (x, v)) = φ (∑ i : Fin d, algebraMap k ℂ (v i) • D (x, EuclideanSpace.single i 1))
    simp only [map_sum, map_smul]
    have hv (w : V) : φ (D (x, w)) = L w := hL w
    simp only [hv]
    have hcoord : (∑ i : Fin d, (v i) • EuclideanSpace.single i (1 : k)) = v := by
      ext j
      simp [PiLp.single_apply, Pi.single_apply, Finset.sum_ite_eq']
    calc
      L v = L (∑ i : Fin d, (v i) • EuclideanSpace.single i (1 : k)) := by rw [hcoord]
      _ = ∑ i : Fin d, algebraMap k ℂ (v i) • L (EuclideanSpace.single i 1) := by
        simp [map_sum, map_smul, Algebra.smul_def, smul_eq_mul]
  apply hasStrongDifferentialOn_of_weak hΩ hd hweak
  apply (continuous_finsetSum _ fun i _ ↦ ?_).congr
  · exact fun p ↦ (hformula p.1 p.2).symm
  · exact ((continuous_algebraMap k ℂ).comp
      ((EuclideanSpace.proj (𝕜 := k) i).continuous.comp continuous_snd)).smul
      ((hc _).comp continuous_fst)

/-- Paper: Lemma C.5.1.17(1), p. 954. Precomposition with a differentiable map
preserves weak differentiability. -/
theorem WeaklyDifferentiableOn.comp {Ω₁ Ω₂ : Set V} (hΩ₁ : IsOpen Ω₁) (hΩ₂ : IsOpen Ω₂)
    {f : V → E} {g : V → V} (hf : WeaklyDifferentiableOn k f Ω₂)
    (hg : DifferentiableOn k g Ω₁) (hmap : MapsTo g Ω₁ Ω₂) :
    WeaklyDifferentiableOn k (f ∘ g) Ω₁ := by
  intro φ
  exact (hf φ).comp hg hmap

/-- Paper: Lemma C.5.1.17(2), p. 954. Precomposition by a continuously differentiable
map gives a strong continuous differential with the stated base point and direction. -/
theorem HasStrongDifferentialOn.comp_weak {Ω₁ Ω₂ : Set V}
    (hΩ₁ : IsOpen Ω₁) (hΩ₂ : IsOpen Ω₂) {f : V → E} {g : V → V} {D : Ω₂ × V → E}
    (hD : HasStrongDifferentialOn (k := k) f D)
    (hg : ContDiffOn k 1 g Ω₁) (hmap : MapsTo g Ω₁ Ω₂) :
    HasStrongDifferentialOn (k := k) (f ∘ g) (fun xv : Ω₁ × V ↦
      D (⟨g xv.1, hmap xv.1.property⟩, fderivWithin k g Ω₁ xv.1 xv.2)) := by
  have hc1 : Continuous (fun xv : Ω₁ × V ↦ (⟨g xv.1, hmap xv.1.property⟩ : Ω₂)) :=
    ((continuousOn_iff_continuous_domRestrict.mp hg.continuousOn).comp continuous_fst).subtype_mk
      fun xv ↦ hmap xv.1.property
  have hc2 : Continuous (fun xv : Ω₁ × V ↦ fderivWithin k g Ω₁ xv.1 xv.2) :=
    ((continuousOn_iff_continuous_domRestrict.mp
      (hg.continuousOn_fderivWithin hΩ₁.uniqueDiffOn le_rfl)).comp continuous_fst).clm_apply
      continuous_snd
  have hc : Continuous (fun xv : Ω₁ × V ↦
      D (⟨g xv.1, hmap xv.1.property⟩, fderivWithin k g Ω₁ xv.1 xv.2)) :=
    hD.1.comp (hc1.prodMk hc2)
  refine ⟨hc, (hasWeakCompletionDifferentialOn_iff (k := k) hΩ₁ (f ∘ g) _).2 ⟨?_, ?_⟩⟩
  · intro φ x
    have hf := ((hasWeakCompletionDifferentialOn_iff (k := k) hΩ₂ f _).1 hD.2).1
    obtain ⟨L, hL, heval⟩ := hf φ ⟨g x, hmap x.property⟩
    refine ⟨L.comp (fderivWithin k g Ω₁ x),
      hL.comp (x : V) (hg.differentiableOn_one x x.property).hasFDerivWithinAt hmap, fun v ↦ ?_⟩
    exact heval (fderivWithin k g Ω₁ x v)
  · exact (continuous_toPettisWeakCompletion (E := E)).comp hc

/-- Paper: Lemma C.5.1.19, p. 955. Along a differentiable curve with continuous velocity
on the closed interval, the composite has vector derivative given by the differential on
the velocity. This derivative is continuous there and its Pettis integral is the endpoint
difference. -/
theorem HasStrongDifferentialOn.hasDerivWithinAt_curve
    {a₀ b₀ a b : ℝ} (hab : a ≤ b) (hinterval : Icc a b ⊆ Ioo a₀ b₀)
    {Ω U : Set V} (hΩ : IsOpen Ω) (hU : IsOpen U) (hsub : U ⊆ Ω)
    {f : V → E} {D : U × V → E} (hD : HasStrongDifferentialOn (k := k) f D)
    {γ : ℝ → V} (hγ : DifferentiableOn ℝ γ (Ioo a₀ b₀))
    (hvel : ContinuousOn (deriv γ) (Icc a b))
    (hγΩ : MapsTo γ (Ioo a₀ b₀) Ω) (hγU : MapsTo γ (Icc a b) U) (hd : 1 ≤ d) :
    letI := IsTopologicalAddGroup.rightUniformSpace E
    letI := Module.restrictScalars ℝ ℂ E
    haveI := IsScalarTower.restrictScalars ℝ ℂ E
    haveI : ContinuousSMul ℝ E := IsScalarTower.continuousSMul ℂ
    QuasiCompleteSpace ℂ E →
      ∃ G : ℝ → E, (∀ t (ht : t ∈ Icc a b), G t = D (⟨γ t, hγU ht⟩, deriv γ t)) ∧
        (∀ t ∈ Icc a b, HasDerivAt (f ∘ γ) (G t) t) ∧ ContinuousOn G (Icc a b) ∧
        HasPettisIntegral (.positive (volume.restrict (Icc a b))) G (f (γ b) - f (γ a)) := by
  classical
  let := IsTopologicalAddGroup.rightUniformSpace E
  let := Module.restrictScalars ℝ ℂ E
  have := IsScalarTower.restrictScalars ℝ ℂ E
  have : ContinuousSMul ℝ E := IsScalarTower.continuousSMul ℂ
  intro _
  -- The continuous ring homomorphism ℝ → k → ℂ coincides with Complex.ofReal.
  have hAlg (r : ℝ) : algebraMap k ℂ (algebraMap ℝ k r) = (r : ℂ) := by
    let alg : ℝ →+* ℂ := (algebraMap k ℂ).comp (algebraMap ℝ k)
    have halg : Continuous alg := (continuous_algebraMap k ℂ).comp (continuous_algebraMap ℝ k)
    exact congrFun (Rat.denseRange_cast.equalizer halg Complex.continuous_ofReal
      (funext fun q ↦ by simp [alg])) r
  have : IsScalarTower ℝ k ℂ := ⟨fun r c z ↦ by
    simp only [Algebra.smul_def, map_mul, hAlg, mul_assoc]
    rfl⟩
  have hweak : HasWeakDifferentialOn k f (toPettisWeakCompletion E ∘ D) :=
    ((hasWeakCompletionDifferentialOn_iff hU f _).1 hD.2).1
  have hinj : Injective (toPettisWeakCompletion E) := fun a b hab ↦
    (toWeakSpace ℂ E).injective
      ((isEmbedding_toPettisWeakCompletion (E := E)).injective (by simpa using hab))
  let G (t : ℝ) : E := if ht : t ∈ Icc a b then D (⟨γ t, hγU ht⟩, deriv γ t) else 0
  have hG_eq (t : ℝ) (ht : t ∈ Icc a b) : G t = D (⟨γ t, hγU ht⟩, deriv γ t) :=
    dite_eq_left ht
  have hG_cont : ContinuousOn G (Icc a b) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have hγc : Continuous (fun t : Icc a b ↦ (⟨γ t, hγU t.property⟩ : U)) :=
      (continuousOn_iff_continuous_domRestrict.mp (hγ.continuousOn.mono hinterval)).subtype_mk
        fun t ↦ hγU t.property
    have hvc : Continuous (fun t : Icc a b ↦ deriv γ t) :=
      continuousOn_iff_continuous_domRestrict.mp hvel
    exact (hD.1.comp (hγc.prodMk hvc)).congr fun t ↦ (hG_eq t t.property).symm
  -- Strong remainder at each point along the curve gives the vector derivative along γ.
  have hG_deriv (t : ℝ) (ht : t ∈ Icc a b) : HasDerivAt (f ∘ γ) (G t) t := by
    let x : U := ⟨γ t, hγU ht⟩
    let L : V →L[ℝ] E :=
      { toFun := fun v ↦ D (x, v)
        map_add' := fun v w ↦ hinj <| LinearMap.ext fun φ ↦ by
          obtain ⟨Lφ, _, hLφ⟩ := hweak φ x
          change φ (D (x, v + w)) = φ (D (x, v) + D (x, w))
          rw [map_add, show φ (D (x, v + w)) = Lφ (v + w) from hLφ (v + w),
            show φ (D (x, v)) = Lφ v from hLφ v, show φ (D (x, w)) = Lφ w from hLφ w, map_add]
        map_smul' := fun r v ↦ hinj <| LinearMap.ext fun φ ↦ by
          obtain ⟨Lφ, _, hLφ⟩ := hweak φ x
          have hv : r • v = algebraMap ℝ k r • v := by rw [algebraMap_smul]
          change φ (D (x, r • v)) = φ ((r : ℂ) • D (x, v))
          rw [hv, show φ (D (x, algebraMap ℝ k r • v)) = Lφ (algebraMap ℝ k r • v) from hLφ _,
            map_smul, map_smul, show φ (D (x, v)) = Lφ v from hLφ v, Algebra.smul_def, hAlg r,
            smul_eq_mul]
        cont := hD.1.comp (continuous_const.prodMk continuous_id) }
    have hrem := hD.tendsto_remainder hU hd x
    have hfilt : 𝓝[U \ {(x : V)}] (x : V) = 𝓝[≠] (x : V) := by
      have hs : U \ {(x : V)} = {(x : V)}ᶜ ∩ U := by
        ext y; simp [and_comm]
      rw [hs, nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds (hU.mem_nhds x.property))]
    rw [hfilt] at hrem
    let rem (y : V) : E := ‖y - (x : V)‖⁻¹ • (f y - f x - L (y - (x : V)))
    have hrem_nhds : Tendsto rem (𝓝 (x : V)) (𝓝 0) := by
      rw [← nhdsNE_sup_pure, tendsto_sup]
      refine ⟨hrem, ?_⟩
      simpa [rem] using tendsto_pure_nhds rem (x : V)
    have hγt : HasDerivAt γ (deriv γ t) t :=
      ((hγ t (hinterval ht)).differentiableAt (isOpen_Ioo.mem_nhds (hinterval ht))).hasDerivAt
    have hslope : Tendsto (fun s : ℝ ↦ (s - t)⁻¹ • (γ s - γ t)) (𝓝[≠] t) (𝓝 (deriv γ t)) := by
      simpa only [slope_fun_def, vsub_eq_sub] using hγt.tendsto_slope
    have hrem_comp : Tendsto (fun s : ℝ ↦ rem (γ s)) (𝓝[≠] t) (𝓝 0) :=
      (hrem_nhds.comp hγt.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    have hterm1 : Tendsto (fun s : ℝ ↦ ((s - t)⁻¹ * ‖γ s - γ t‖) • rem (γ s)) (𝓝[≠] t) (𝓝 0) := by
      apply ((PolynormableSpace.withSeminorms ℂ E).tendsto_nhds _ 0).2
      intro p ε hε
      have hp0 : Tendsto (fun s : ℝ ↦ p.val (rem (γ s))) (𝓝[≠] t) (𝓝 0) := by
        simpa only [map_zero, Function.comp_def] using (p.property.tendsto 0).comp hrem_comp
      have hprod : Tendsto (fun s : ℝ ↦ ‖(s - t)⁻¹ • (γ s - γ t)‖ * p.val (rem (γ s)))
          (𝓝[≠] t) (𝓝 0) := by
        simpa only [mul_zero] using hslope.norm.mul hp0
      filter_upwards [hprod.eventually (gt_mem_nhds hε)] with s hs
      have hnorm : ‖(((s - t)⁻¹ * ‖γ s - γ t‖ : ℝ) : ℂ)‖ = ‖(s - t)⁻¹ • (γ s - γ t)‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (norm_nonneg _),
          norm_smul, Real.norm_eq_abs]
      change p.val ((((s - t)⁻¹ * ‖γ s - γ t‖ : ℝ) : ℂ) • rem (γ s) - 0) < ε
      rw [sub_zero, map_smul_eq_mul, hnorm]
      exact hs
    have hterm2 : Tendsto (fun s : ℝ ↦ L ((s - t)⁻¹ • (γ s - γ t) - deriv γ t))
        (𝓝[≠] t) (𝓝 0) := by
      have hsub0 : Tendsto (fun s : ℝ ↦ (s - t)⁻¹ • (γ s - γ t) - deriv γ t) (𝓝[≠] t) (𝓝 0) := by
        simpa only [sub_self] using hslope.sub_const (deriv γ t)
      simpa only [map_zero, Function.comp_def] using (L.continuous.tendsto 0).comp hsub0
    have hquot_ne : Tendsto (fun s : ℝ ↦ (s - t)⁻¹ • (f (γ s) - f (γ t) - (s - t) • G t))
        (𝓝[≠] t) (𝓝 0) := by
      have hsum : Tendsto (fun s : ℝ ↦ ((s - t)⁻¹ * ‖γ s - γ t‖) • rem (γ s) +
          L ((s - t)⁻¹ • (γ s - γ t) - deriv γ t)) (𝓝[≠] t) (𝓝 0) := by
        simpa only [add_zero] using hterm1.add hterm2
      refine hsum.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hst : s - t ≠ 0 := sub_ne_zero.mpr hs
      rw [hG_eq t ht]
      change ((s - t)⁻¹ * ‖γ s - γ t‖) • rem (γ s) + L ((s - t)⁻¹ • (γ s - γ t) - deriv γ t) =
        (s - t)⁻¹ • (f (γ s) - f (γ t) - (s - t) • L (deriv γ t))
      rw [map_sub, map_smul, smul_sub (s - t)⁻¹, inv_smul_smul₀ hst, ← add_sub_assoc]
      congr 1
      by_cases hγeq : γ s = γ t
      · simp [rem, x, hγeq]
      · have hn : ‖γ s - γ t‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hγeq)
        change ((s - t)⁻¹ * ‖γ s - γ t‖) • (‖γ s - γ t‖⁻¹ • (f (γ s) - f (γ t) - L (γ s - γ t))) +
          (s - t)⁻¹ • L (γ s - γ t) = (s - t)⁻¹ • (f (γ s) - f (γ t))
        rw [smul_smul, mul_assoc, mul_inv_cancel₀ hn, mul_one, smul_sub, sub_add_cancel]
    have hquot : Tendsto (fun s : ℝ ↦ (s - t)⁻¹ • (f (γ s) - f (γ t) - (s - t) • G t))
        (𝓝 t) (𝓝 0) := by
      rw [← nhdsNE_sup_pure, tendsto_sup]
      refine ⟨hquot_ne, ?_⟩
      simpa using tendsto_pure_nhds
        (fun s : ℝ ↦ (s - t)⁻¹ • (f (γ s) - f (γ t) - (s - t) • G t)) t
    refine ⟨(Asymptotics.isLittleOTVS_iff_tendsto_inv_smul ?_).mpr ?_⟩
    · refine Eventually.of_forall fun p hp ↦ ?_
      have hpeq : p.1 = p.2 := sub_eq_zero.mp hp
      simp [hpeq]
    · rw [Filter.prod_pure]
      simpa [Function.comp_def, ContinuousLinearMap.toSpanSingleton_apply] using hquot
  refine ⟨G, hG_eq, hG_deriv, hG_cont, ?_⟩
  have hwi : PettisWeaklyIntegrable (.positive (volume.restrict (Icc a b))) G := fun φ ↦
    (φ.continuous.comp_continuousOn hG_cont).integrableOn_Icc
  refine ⟨hwi, LinearMap.ext fun φ ↦ ?_⟩
  change φ (f (γ b) - f (γ a)) = ∫ t in Icc a b, φ (G t)
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  have hscalar_deriv (t : ℝ) (ht : t ∈ uIcc a b) :
      HasDerivAt (φ ∘ f ∘ γ) (φ (G t)) t := by
    rw [uIcc_of_le hab] at ht
    obtain ⟨Lφ, hLφ, hevalφ⟩ := hweak φ ⟨γ t, hγU ht⟩
    have hLφ' : HasFDerivAt (φ ∘ f) (Lφ.restrictScalars ℝ) (γ t) :=
      (hLφ.hasFDerivAt (hU.mem_nhds (hγU ht))).restrictScalars ℝ
    have hγt : HasDerivAt γ (deriv γ t) t :=
      ((hγ t (hinterval ht)).differentiableAt (isOpen_Ioo.mem_nhds (hinterval ht))).hasDerivAt
    have h := hLφ'.comp_hasDerivAt t hγt
    refine h.congr_deriv ?_
    rw [hG_eq t ht]
    exact (hevalφ (deriv γ t)).symm
  have hint : IntervalIntegrable (fun t ↦ φ (G t)) volume a b :=
    (φ.continuous.comp_continuousOn hG_cont).intervalIntegrable_of_Icc hab
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hscalar_deriv hint, map_sub]
  rfl

/-- Paper: Theorem C.5.1.21(1, 2), p. 956. Strong continuous differentiability
is equivalent to a weak differential with a jointly continuous vector-valued lift. -/
theorem vectorContDiffOn_iff_weakDifferential {Ω : Set V} (hΩ : IsOpen Ω)
    (hd : 1 ≤ d) (f : V → E) :
    VectorContDiffOn (k := k) Ω f ↔
      ∃ D : Ω × V → E, HasWeakDifferentialOn k f (toPettisWeakCompletion E ∘ D) ∧
        Continuous D := by
  constructor
  · rintro ⟨D, hD⟩
    -- Lemma C.5.1.12 turns the strong remainder into the scalar weak differential.
    exact ⟨D, ((hasWeakCompletionDifferentialOn_iff hΩ f _).1 hD.2).1, hD.1⟩
  · rintro ⟨D, hD, hc⟩
    -- Lemma C.5.1.13(2): a continuous E-valued weak differential is strong.
    exact ⟨D, hasStrongDifferentialOn_of_weak hΩ hd hD hc⟩

/-- Paper: Theorem C.5.1.21(1, 3), p. 956. Strong continuous differentiability
is equivalent to weak coordinate partials with continuous vector-valued lifts. -/
theorem vectorContDiffOn_iff_weakPartials {Ω : Set V} (hΩ : IsOpen Ω)
    (hd : 1 ≤ d) (f : V → E) :
    VectorContDiffOn (k := k) Ω f ↔
      ∀ i : Fin d, ∃ D : Ω → E, HasWeakPartialOn i f (toPettisWeakCompletion E ∘ D) ∧
        Continuous D := by
  rw [vectorContDiffOn_iff_weakDifferential hΩ hd f]
  let e (i : Fin d) := EuclideanSpace.single i (1 : k)
  constructor
  · rintro ⟨D, hD, hc⟩ i
    refine ⟨fun x ↦ D (x, e i), ?_, hc.comp (continuous_id.prodMk continuous_const)⟩
    intro φ x
    obtain ⟨L, hL, heval⟩ := hD φ x
    change HasLineDerivWithinAt k (φ ∘ f) (φ (D (x, e i))) Ω (x : V) (e i)
    rw [show φ (D (x, e i)) = L (e i) from heval (e i)]
    exact hL.hasLineDerivWithinAt (e i)
  · intro h
    choose P hP hPc using h
    obtain ⟨_, hWeak, _⟩ := (weaklyContDiffOn_iff_continuous_weakPartials hΩ hd f).2
      (fun i ↦ ⟨_, hP i, continuous_toPettisWeakCompletion.comp (hPc i)⟩)
    let D (p : Ω × V) : E := ∑ i, algebraMap k ℂ (p.2 i) • P i p.1
    refine ⟨D, ?_, continuous_finsetSum _ fun i _ ↦ ?_⟩
    · intro φ x
      obtain ⟨L, hL, _⟩ := hWeak φ x
      refine ⟨L, hL, fun v ↦ ?_⟩
      have hpartial (i : Fin d) : φ (P i x) = L (e i) := by
        have hp : HasLineDerivWithinAt k (φ ∘ f) (φ (P i x)) Ω (x : V) (e i) :=
          hP i φ x
        have hx := hΩ.mem_nhds x.property
        exact (hp.hasLineDerivAt hx).unique ((hL.hasFDerivAt hx).hasLineDerivAt (e i))
      have hcoord : (∑ i, v i • e i) = v := by
        simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, e] using
          (EuclideanSpace.basisFun (Fin d) k).sum_repr v
      change φ (∑ i, algebraMap k ℂ (v i) • P i x) = L v
      calc
        _ = L (∑ i, v i • e i) := by
          simp only [map_sum, map_smul, hpartial, Algebra.smul_def, Algebra.algebraMap_self_apply]
        _ = L v := congrArg L hcoord
    · exact ((continuous_algebraMap k ℂ).comp
        ((EuclideanSpace.proj (𝕜 := k) i).continuous.comp continuous_snd)).smul
        ((hPc i).comp continuous_fst)

/-- Paper: Theorem C.5.1.21(1, 4), p. 956. Strong continuous differentiability
is equivalent to jointly continuous vector-valued lifts of the weak directional limits. -/
theorem vectorContDiffOn_iff_weakDirectional {Ω : Set V} (hΩ : IsOpen Ω)
    (hd : 1 ≤ d) (f : V → E) :
    VectorContDiffOn (k := k) Ω f ↔
      ∃ D : Ω × V → E,
        HasWeakDirectionalDerivativesOn (k := k) f (toPettisWeakCompletion E ∘ D) ∧
          Continuous D := by
  constructor
  · rintro ⟨D, hc, hD⟩
    exact ⟨D, hD.hasWeakDirectionalDerivativesOn hΩ, hc⟩
  · rintro ⟨D, hD, hc⟩
    exact ⟨D, hasStrongDifferentialOn_of_basepoint_continuous_directional hΩ hd hD
      (fun _ ↦ hc.comp (continuous_id.prodMk continuous_const))⟩

open scoped Uniformity in
omit [ContinuousSMul ℂ E] [T2Space E] in
/-- Scalar `C¹` extensions bound the vector difference quotients on any closed ball
in the extension domain, giving uniform continuity on the part where they agree with
the scalar evaluations. -/
private theorem uniformContinuousOn_of_scalar_extensions
    {Ω S : Set k} (hΩ : IsOpen Ω) {x : k} {r : ℝ} (hball : Metric.closedBall x r ⊆ Ω)
    (hS : S ⊆ Metric.closedBall x r) {f : k → E}
    (hf : ∀ φ : StrongDual ℂ E, ∃ g : k → ℂ, ContDiffOn k 1 g Ω ∧ EqOn g (φ ∘ f) S) :
    letI := IsTopologicalAddGroup.rightUniformSpace E
    UniformContinuousOn f S := by
  let := IsTopologicalAddGroup.rightUniformSpace E
  let : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
  let c (p : k × k) : ℂ := algebraMap k ℂ (p.2 - p.1)
  let q (p : k × k) : E := (c p)⁻¹ • (f p.2 - f p.1)
  let D := q '' (S ×ˢ S)
  have hD : IsVonNBounded ℂ D := by
    apply isVonNBounded_of_dual_bounded
    intro φ
    obtain ⟨g, hg, heq⟩ := hf φ
    obtain ⟨C, hC⟩ := ((isCompact_closedBall x r).image_of_continuousOn
      ((hg.continuousOn_deriv_of_isOpen hΩ le_rfl).mono hball)).isBounded.exists_norm_le
    refine ⟨max C 0, ?_⟩
    rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    rcases eq_or_ne v u with rfl | hne
    · simp [q]
    have hmean := (convex_closedBall x r).norm_image_sub_le_of_norm_deriv_le
      (f := g) (C := max C 0)
      (fun w hw ↦ (hg.differentiableOn_one w (hball hw)).differentiableAt
        (hΩ.mem_nhds (hball hw)))
      (fun w hw ↦ (hC _ (mem_image_of_mem _ hw)).trans (le_max_left _ _)) (hS hu) (hS hv)
    have hpos : 0 < ‖v - u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    change ‖φ ((algebraMap k ℂ (v - u))⁻¹ • (f v - f u))‖ ≤ max C 0
    rw [map_smul, map_sub φ, norm_smul, norm_inv, norm_algebraMap',
      ← show g v = φ (f v) from heq hv, ← show g u = φ (f u) from heq hu]
    exact (inv_mul_le_iff₀ hpos).mpr (by simpa only [mul_comm] using hmean)
  let l := 𝓤 k ⊓ 𝓟 (S ×ˢ S)
  have hc' : Tendsto (fun p : k × k ↦ p.2 - p.1) l (𝓝 0) := by
    apply Tendsto.mono_left _ (inf_le_left : l ≤ 𝓤 k)
    rw [uniformity_eq_comap_nhds_zero]
    exact tendsto_comap
  have hc : Tendsto c l (𝓝 0) := by
    simpa only [c, Function.comp_def, map_zero] using
      ((continuous_algebraMap k ℂ).tendsto 0).comp hc'
  have hq : ∀ᶠ p in l, q p ∈ D :=
    mem_of_superset (le_principal_iff.mp (inf_le_right : l ≤ 𝓟 (S ×ˢ S)))
      fun p hp ↦ mem_image_of_mem q hp
  rw [UniformContinuousOn, uniformity_eq_comap_nhds_zero E, tendsto_comap_iff]
  apply (hD.smul_tendsto_zero hq hc).congr
  rintro ⟨u, v⟩
  rcases eq_or_ne v u with rfl | hne
  · simp [q]
  · have hne' : c (u, v) ≠ 0 := by
      simpa only [c, map_zero] using (algebraMap k ℂ).injective.ne (sub_ne_zero.mpr hne)
    exact smul_inv_smul₀ hne' _

/-- Paper: Lemma C.5.1.22, p. 957. If all scalar evaluations extend with one
continuous derivative, the vector-valued function extends uniquely as a continuous map
on the open domain and that extension is weakly continuously differentiable.
Deviation: Uniqueness is on the domain of extension. Values outside it are immaterial. -/
theorem exists_weaklyContDiffOn_extension_puncture {Ω : Set k} (hΩ : IsOpen Ω)
    {x₀ : k} (hx₀ : x₀ ∈ Ω) (f : k → E)
    (hf : ∀ φ : StrongDual ℂ E, ContDiffOn k 1 (φ ∘ f) (Ω \ {x₀}) ∧
      ∃ g : k → ℂ, ContDiffOn k 1 g Ω ∧ EqOn g (φ ∘ f) (Ω \ {x₀})) :
    letI := IsTopologicalAddGroup.rightUniformSpace E
    QuasiCompleteSpace ℂ E →
      ∃ F : k → E, ContinuousOn F Ω ∧ EqOn F f (Ω \ {x₀}) ∧ WeaklyContDiffOn k F Ω ∧
        ∀ G : k → E, ContinuousOn G Ω → EqOn G f (Ω \ {x₀}) → EqOn G F Ω := by
  classical
  let := IsTopologicalAddGroup.rightUniformSpace E
  let : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
  intro hcomplete
  let S := Ω \ {x₀}
  have hS : IsOpen S := hΩ.sdiff isClosed_singleton
  have hlocal {x : k} {r : ℝ} {T : Set k} (hball : Metric.closedBall x r ⊆ Ω)
      (hT : T ⊆ Metric.closedBall x r) (hTS : T ⊆ S) : UniformContinuousOn f T :=
    uniformContinuousOn_of_scalar_extensions hΩ hball hT fun φ ↦
      (hf φ).2.imp fun _ ⟨hg, heq⟩ ↦ ⟨hg, heq.mono hTS⟩
  have hcont : ContinuousOn f S := by
    intro x hx
    obtain ⟨r, hr, hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hS.mem_nhds hx)
    exact ((hlocal (hb.trans sdiff_subset) Subset.rfl hb).continuousOn x
      (Metric.mem_closedBall_self hr.le)).mono_of_mem_nhdsWithin
        (mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds x hr))
  let l := 𝓝[S] x₀
  have hl : l.NeBot := by
    change (𝓝[Ω ∩ {x₀}ᶜ] x₀).NeBot
    rw [nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds (hΩ.mem_nhds hx₀))]
    infer_instance
  obtain ⟨r, hr, hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hΩ.mem_nhds hx₀)
  let T := Metric.closedBall x₀ r ∩ S
  have hT : T ∈ l :=
    inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds x₀ hr)) self_mem_nhdsWithin
  have hu := hlocal hb (T := T) inter_subset_left inter_subset_right
  have hc : Cauchy (map f l) := by
    refine cauchy_map_iff.mpr ⟨hl, hu.mono_left (le_inf ?_ ?_)⟩
    · exact (Filter.prod_mono nhdsWithin_le_nhds nhdsWithin_le_nhds).trans cauchy_nhds.2
    · rw [← prod_principal_principal]
      exact Filter.prod_mono (le_principal_iff.mpr hT) (le_principal_iff.mpr hT)
  have htb : TotallyBounded (f '' T) := by
    rw [← range_domRestrict, ← image_univ]
    have hsub : TotallyBounded (univ : Set T) :=
      (totallyBounded_preimage isUniformEmbedding_subtype_val.isUniformInducing
        (isCompact_closedBall x₀ r).totallyBounded).subset (fun y _ ↦ y.property.1)
    exact hsub.image hu.restrict
  obtain ⟨v, _, hv⟩ := hcomplete.quasiComplete (htb.isVonNBounded ℂ).closure
    isClosed_closure (map f l) hc (le_principal_iff.mpr (mem_map.mpr
      (mem_of_superset hT fun x hx ↦ subset_closure (mem_image_of_mem f hx))))
  let F := update f x₀ v
  have hF : ContinuousOn F Ω := continuousOn_update_iff.mpr ⟨hcont, fun _ ↦ hv⟩
  have heq : EqOn F f S := fun x hx ↦ update_of_ne hx.2 _ _
  have hdense : Ω ⊆ closure S := by
    intro x hx
    rcases eq_or_ne x x₀ with rfl | hne
    · exact mem_closure_iff_nhdsWithin_neBot.mpr hl
    · exact subset_closure ⟨hx, hne⟩
  refine ⟨F, hF, heq, (weaklyContDiffOn_iff_scalar hΩ F).mpr ?_, ?_⟩
  · intro φ
    obtain ⟨g, hg, hgEq⟩ := (hf φ).2
    have hscalar : EqOn (φ ∘ F) g S := fun x hx ↦
      (congrArg φ (heq hx)).trans (hgEq hx).symm
    exact hg.congr (hscalar.of_subset_closure (φ.continuous.comp_continuousOn hF)
      hg.continuousOn sdiff_subset hdense)
  · intro G hG hg
    exact (hg.trans heq.symm).of_subset_closure hG hF sdiff_subset hdense

end PartialDifferentials

section HigherDifferentiability

variable {k E : Type*} [RCLike k] [NormedAlgebra k ℂ] {d : ℕ}
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]

local notation "V" => EuclideanSpace k (Fin d)

/-- Paper: Definition C.5.1.23, p. 958. At order zero each closed ball in the domain
has a bounded set containing all its normalized differences. At successor
order each weak partial has a continuous vector-valued lift of the preceding order. -/
def VectorContDiffOrderOn (f : V → E) (Ω : Set V) : ℕ → Prop
  | 0 => LocallyBoundedDifferenceQuotients f Ω
  | m + 1 => ∀ i : Fin d, ∃ g : V → E,
      HasWeakPartialOn i f (fun x : Ω ↦ toPettisWeakCompletion E (g x)) ∧
        ContinuousOn g Ω ∧ VectorContDiffOrderOn g Ω m

/-- Paper: Definition C.5.1.23, p. 958. Smoothness in the sense of
this definition requires every order, including its bounded-difference order zero. -/
def VectorSmoothOn (f : V → E) (Ω : Set V) : Prop :=
  ∀ m : ℕ, VectorContDiffOrderOn f Ω m

variable [IsTopologicalAddGroup E] [ContinuousSMul ℂ E] [PolynormableSpace ℂ E] [T2Space E]

/-- Paper: Definition C.5.1.23, p. 958. The zero map has every order of differentiability. -/
theorem vectorContDiffOrderOn_zero (Ω : Set V) (m : ℕ) :
    VectorContDiffOrderOn (0 : V → E) Ω m := by
  induction m with
  | zero =>
    intro c r hB
    show IsVonNBounded ℂ _
    refine (Bornology.isVonNBounded_singleton (0 : E)).subset ?_
    rintro z ⟨x, -, y, -, -, rfl⟩
    simp
  | succ m ih =>
    intro i
    refine ⟨0, ?_, continuousOn_const, ih⟩
    intro φ x
    simp only [Pi.zero_apply, map_zero]
    exact hasDerivWithinAt_const _ _ _

/-- Paper: Definition C.5.1.23, p. 958. The order condition is preserved by addition. -/
theorem VectorContDiffOrderOn.add {Ω : Set V} {m : ℕ} {f g : V → E}
    (hf : VectorContDiffOrderOn f Ω m) (hg : VectorContDiffOrderOn g Ω m) :
    VectorContDiffOrderOn (f + g) Ω m := by
  induction m generalizing f g with
  | zero =>
    unfold VectorContDiffOrderOn at hf hg ⊢
    intro c r hB
    refine ((hf c r hB).add (hg c r hB)).subset ?_
    rintro z ⟨x, hx, y, hy, hxy, rfl⟩
    refine ⟨_, ⟨x, hx, y, hy, hxy, rfl⟩, _, ⟨x, hx, y, hy, hxy, rfl⟩, ?_⟩
    simp only [Pi.add_apply, ← smul_add]
    congr 1
    abel
  | succ m ih =>
    intro i
    obtain ⟨gf, hgf, cf, of⟩ := hf i
    obtain ⟨gg, hgg, cg, og⟩ := hg i
    refine ⟨gf + gg, ?_, cf.add cg, ih of og⟩
    intro φ x
    simp only [Pi.add_apply, map_add]
    convert ((hgf φ x).hasFDerivWithinAt.add (hgg φ x).hasFDerivWithinAt).hasDerivWithinAt
      using 1
    simp
    rfl

/-- Paper: Definition C.5.1.23, p. 958. The order condition is preserved by complex
scalar multiplication. -/
theorem VectorContDiffOrderOn.smul {Ω : Set V} {m : ℕ} {f : V → E}
    (c : ℂ) (hf : VectorContDiffOrderOn f Ω m) : VectorContDiffOrderOn (c • f) Ω m := by
  induction m generalizing f with
  | zero =>
    unfold VectorContDiffOrderOn at hf ⊢
    intro a r hB
    refine ((hf a r hB).image (c • ContinuousLinearMap.id ℂ E)).subset ?_
    rintro z ⟨x, hx, y, hy, hxy, rfl⟩
    refine ⟨_, ⟨x, hx, y, hy, hxy, rfl⟩, ?_⟩
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, Pi.smul_apply,
      ← smul_sub]
    exact smul_comm _ _ _
  | succ m ih =>
    intro i
    obtain ⟨gf, hgf, cf, of⟩ := hf i
    refine ⟨c • gf, ?_, cf.const_smul c, ih of⟩
    intro φ x
    simp only [Pi.smul_apply, map_smul]
    convert ((hgf φ x).hasFDerivWithinAt.const_smul c).hasDerivWithinAt using 1
    simp
    rfl

/-- Paper: Definition C.5.1.23, p. 958. The order condition defines a submodule of
ambient functions. Restriction of this submodule gives the space on the open set. -/
def vectorContDiffOrderSubmodule (Ω : Set V) (m : ℕ) : Submodule ℂ (V → E) where
  carrier := { f | VectorContDiffOrderOn f Ω m }
  zero_mem' := vectorContDiffOrderOn_zero Ω m
  add_mem' := VectorContDiffOrderOn.add
  smul_mem' := fun c _ hf ↦ VectorContDiffOrderOn.smul c hf

/-- Paper: Definition C.5.1.23, p. 958. The order-m space consists of the restrictions
of ambient maps with the order-m property on the open set. -/
def vectorContDiffOrderSpace (Ω : Set V) (m : ℕ) : Submodule ℂ (Ω → E) :=
  (vectorContDiffOrderSubmodule (E := E) Ω m).map (LinearMap.pi fun x : Ω ↦ LinearMap.proj (x : V))

/-- Paper: Definition C.5.1.23, p. 958. The smooth space is the intersection
of the order-m spaces for all natural numbers m. -/
def vectorSmoothSpace (Ω : Set V) : Submodule ℂ (Ω → E) :=
  ⨅ m : ℕ, vectorContDiffOrderSpace (E := E) Ω m

/-- Paper: Definition C.5.1.23, p. 958. Constant vector-valued functions are smooth. -/
theorem vectorSmoothOn_const (Ω : Set V) (z : E) :
    VectorSmoothOn (fun _ : V ↦ z) Ω := by
  have key : ∀ (m : ℕ) (z : E), VectorContDiffOrderOn (fun _ : V ↦ z) Ω m := by
    intro m
    induction m with
    | zero =>
      intro z c r hB
      show IsVonNBounded ℂ _
      refine (Bornology.isVonNBounded_singleton (0 : E)).subset ?_
      rintro w ⟨x, -, y, -, -, rfl⟩
      simp
    | succ m ih =>
      intro z i
      refine ⟨fun _ ↦ 0, ?_, continuousOn_const, ih 0⟩
      intro φ x
      simp only [map_zero]
      exact hasDerivWithinAt_const _ _ _
  exact fun m ↦ key m z

/-- Paper: Definition C.5.1.23, p. 958. Restricting a constant map gives a member of
the smooth submodule and of every finite-order submodule. -/
theorem const_mem_vectorSmoothSpace (Ω : Set V) (z : E) :
    (fun _ : Ω ↦ z) ∈ vectorSmoothSpace Ω ∧
      ∀ m : ℕ, (fun _ : Ω ↦ z) ∈ vectorContDiffOrderSpace Ω m ∧
        (fun _ : V ↦ z) ∈ vectorContDiffOrderSubmodule Ω m := by
  have h3 (m : ℕ) : (fun _ : V ↦ z) ∈ vectorContDiffOrderSubmodule Ω m :=
    vectorSmoothOn_const Ω z m
  have h2 (m : ℕ) : (fun _ : Ω ↦ z) ∈ vectorContDiffOrderSpace Ω m :=
    Submodule.mem_map.mpr ⟨_, h3 m, rfl⟩
  exact ⟨Submodule.mem_iInf _ |>.mpr h2, fun m ↦ ⟨h2 m, h3 m⟩⟩

/-- Paper: Theorem C.5.1.24, p. 959. Ordinary scalar differentiability of order
m + 1 for every evaluation gives vector order m, including in dimension zero. -/
theorem vectorContDiffOrderOn_of_scalar {Ω : Set V} (hΩ : IsOpen Ω) (f : V → E) (m : ℕ)
    (hf : ∀ φ : StrongDual ℂ E, ContDiffOn k (m + 1 : ℕ) (φ ∘ f) Ω) :
    letI := IsTopologicalAddGroup.rightUniformSpace E
    QuasiCompleteSpace ℂ E → VectorContDiffOrderOn f Ω m := by
  classical
  let := IsTopologicalAddGroup.rightUniformSpace E
  intro hcomplete
  induction m generalizing f with
  | zero =>
    by_cases hd : 1 ≤ d
    · exact ((weaklyContDiffOn_iff_scalar hΩ f).mpr
        (fun φ ↦ by simpa using hf φ)).locallyBoundedDifferenceQuotients hΩ hd
    · have hd0 : d = 0 := by omega
      subst hd0
      intro c r _
      refine (Bornology.isVonNBounded_empty (𝕜 := ℂ) (E := E)).subset ?_
      rintro z ⟨x, -, y, -, hxy, -⟩
      exact (hxy (Subsingleton.elim x y)).elim
  | succ m ih =>
    intro i
    have hd : 1 ≤ d := Fin.pos i
    let e : V := EuclideanSpace.single i (1 : k)
    -- At each point, quasi-completeness lifts the directional derivative into E.
    have hexists (x : Ω) : ∃ z : E, ∀ φ : StrongDual ℂ E,
        HasDerivAt (fun t : k ↦ φ (f ((x : V) + t • e))) (φ z) 0 := by
      let line (t : k) : V := (x : V) + t • e
      let S : Set k := line ⁻¹' Ω
      have hline_cd : ContDiff k 2 line :=
        contDiff_const.add (contDiff_id.smul contDiff_const)
      have hS : IsOpen S := hΩ.preimage hline_cd.continuous
      have hzero : (0 : k) ∈ S := by simp [S, line, x.property]
      have hscalar (φ : StrongDual ℂ E) : ContDiffOn k 2 (φ ∘ f ∘ line) S := by
        have h2 : ContDiffOn k 2 (φ ∘ f) Ω :=
          (hf φ).of_le (by exact_mod_cast (show 2 ≤ m + 1 + 1 by omega))
        exact h2.comp hline_cd.contDiffOn fun _ ht ↦ ht
      obtain ⟨r, hr, hrS⟩ := Metric.mem_nhds_iff.mp (hS.mem_nhds hzero)
      let bump : ContDiffBump (0 : ℝ) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
      let u (t : ℝ) : k := (t * bump t) • (1 : k)
      have huS (t : ℝ) : u t ∈ S := by
        by_cases ht : ‖t‖ < r
        · apply hrS
          rw [Metric.mem_ball, dist_zero_right, show ‖u t‖ = ‖t‖ * bump t by
            simp [u, norm_smul, Real.norm_eq_abs, abs_of_nonneg bump.nonneg]]
          exact (mul_le_of_le_one_right (norm_nonneg _) bump.le_one).trans_lt ht
        · have hb : bump t = 0 := bump.zero_of_le_dist (by simpa using le_of_not_gt ht)
          simpa only [u, hb, mul_zero, zero_smul] using hzero
      have hu : ContDiff ℝ 2 u := (contDiff_id.mul bump.contDiff).smul contDiff_const
      have hderiv : HasDerivAt u (1 : k) 0 := by
        have h : HasDerivAt (fun t : ℝ ↦ t • (1 : k)) (1 : k) 0 := by
          simpa only [one_smul] using (hasDerivAt_id' (0 : ℝ)).smul_const (1 : k)
        apply h.congr_of_eventuallyEq
        filter_upwards [bump.eventuallyEq_one] with t ht
        change bump t = 1 at ht
        simp only [u, ht, mul_one]
      have hu0 : u 0 = 0 := by simp [u]
      obtain ⟨z, hz⟩ := exists_hasDerivAt_eval_zero_of_contDiff (F := f ∘ line ∘ u)
        (fun φ ↦ (hscalar φ).restrict_scalars ℝ |>.comp_contDiff hu huS) hcomplete
      refine ⟨z, fun φ ↦ ?_⟩
      have hφ := ((hscalar φ).differentiableOn (by simp) 0 hzero).differentiableAt
        (hS.mem_nhds hzero)
      have hcomp := hφ.hasDerivAt.scomp_of_eq 0 hderiv hu0.symm
      have heq : φ z = deriv (φ ∘ f ∘ line) 0 := by
        simpa only [one_smul] using (hz φ).unique hcomp
      exact hφ.hasDerivAt.congr_deriv heq.symm
    choose a ha using hexists
    let g (x : V) : E := if hx : x ∈ Ω then a ⟨x, hx⟩ else 0
    have hg_deriv (φ : StrongDual ℂ E) (x : Ω) :
        HasDerivAt (fun t : k ↦ φ (f ((x : V) + t • e))) (φ (g x)) 0 := by
      simpa only [g, dite_eq_left x.property] using ha x φ
    have hgs (φ : StrongDual ℂ E) : ContDiffOn k (m + 1 : ℕ) (φ ∘ g) Ω := by
      have hfd : ContDiffOn k (m + 1 : ℕ) (fderivWithin k (φ ∘ f) Ω) Ω :=
        (hf φ).fderivWithin hΩ.uniqueDiffOn (by norm_cast)
      have hev : ContDiffOn k (m + 1 : ℕ) (fun x : V ↦ fderivWithin k (φ ∘ f) Ω x e) Ω :=
        (ContinuousLinearMap.apply k ℂ e).contDiff.comp_contDiffOn hfd
      refine hev.congr fun x hx ↦ ?_
      have hdiff : DifferentiableWithinAt k (φ ∘ f) Ω x :=
        (hf φ).differentiableOn (by simp) x hx
      have hline := (hdiff.hasFDerivWithinAt.hasFDerivAt (hΩ.mem_nhds hx)).hasLineDerivAt e
      exact (hg_deriv φ ⟨x, hx⟩).unique hline
    have hgc : ContinuousOn g Ω := by
      have hweak : WeaklyContDiffOn k g Ω :=
        (weaklyContDiffOn_iff_scalar hΩ g).mpr fun φ ↦
          (hgs φ).of_le (by exact_mod_cast (show 1 ≤ m + 1 by omega))
      exact hweak.continuousOn hΩ hd
    exact ⟨g, fun φ x ↦ (hg_deriv φ x).hasDerivWithinAt, hgc, ih g hgs⟩

omit [IsTopologicalAddGroup E] [ContinuousSMul ℂ E] [PolynormableSpace ℂ E] [T2Space E] in
/-- Each order condition depends only on the values on the domain. -/
private theorem VectorContDiffOrderOn.congr {Ω : Set V} {m : ℕ} {g₁ g₂ : V → E}
    (hg₁ : VectorContDiffOrderOn g₁ Ω m) (heq : EqOn g₂ g₁ Ω) :
    VectorContDiffOrderOn g₂ Ω m := by
  cases m with
  | zero =>
    intro c r hball
    refine (hg₁ c r hball).subset ?_
    rintro _ ⟨x, hx, y, hy, hxy, rfl⟩
    exact ⟨x, hx, y, hy, hxy, by rw [heq (hball hx), heq (hball hy)]⟩
  | succ m =>
    intro i
    obtain ⟨a, ha, hc, hm⟩ := hg₁ i
    refine ⟨a, fun ψ x ↦ (ha ψ x).congr (fun t ht ↦ congrArg ψ (heq ht)) ?_, hc, hm⟩
    simpa only [zero_smul, add_zero] using congrArg ψ (heq x.property)

/-- Paper: Corollary C.5.1.25, p. 960. In a quasi-complete range, vector smoothness
is equivalent to ordinary scalar smoothness over the base field for every evaluation. -/
theorem vectorSmoothOn_iff_scalar {Ω : Set V} (hΩ : IsOpen Ω) (f : V → E) :
    letI := IsTopologicalAddGroup.rightUniformSpace E
    QuasiCompleteSpace ℂ E →
      (VectorSmoothOn f Ω ↔ ∀ φ : StrongDual ℂ E, ContDiffOn k ∞ (φ ∘ f) Ω) := by
  classical
  let := IsTopologicalAddGroup.rightUniformSpace E
  intro hcomplete
  constructor
  · intro hf φ
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · rw [eq_const_of_subsingleton (φ ∘ f) 0]
      exact contDiffOn_const
    have hinj : Injective (toPettisWeakCompletion E) := fun a b hab ↦
      (toWeakSpace ℂ E).injective
        ((isEmbedding_toPettisWeakCompletion (E := E)).injective (by simpa using hab))
    have hstep : ∀ (n : ℕ) (g : V → E), VectorSmoothOn g Ω → ContDiffOn k n (φ ∘ g) Ω := by
      intro n
      induction n with
      | zero =>
        intro g hg
        have hweak : WeaklyContDiffOn k g Ω := by
          apply (weaklyContDiffOn_iff_continuous_weakPartials hΩ hd g).mpr
          intro i
          obtain ⟨a, ha, hc, _⟩ := hg 1 i
          refine ⟨fun x : Ω ↦ toPettisWeakCompletion E (a x), ha,
            (continuous_toPettisWeakCompletion (E := E)).comp
              (continuousOn_iff_continuous_domRestrict.mp hc)⟩
        exact ((weaklyContDiffOn_iff_scalar hΩ g).mp hweak φ).of_le (by simp)
      | succ n ih =>
        intro g hg
        have hweak : WeaklyContDiffOn k g Ω := by
          apply (weaklyContDiffOn_iff_continuous_weakPartials hΩ hd g).mpr
          intro i
          obtain ⟨a, ha, hc, _⟩ := hg 1 i
          refine ⟨fun x : Ω ↦ toPettisWeakCompletion E (a x), ha,
            (continuous_toPettisWeakCompletion (E := E)).comp
              (continuousOn_iff_continuous_domRestrict.mp hc)⟩
        have hC1 : ContDiffOn k 1 (φ ∘ g) Ω := (weaklyContDiffOn_iff_scalar hΩ g).mp hweak φ
        have hdiff : DifferentiableOn k (φ ∘ g) Ω := hC1.differentiableOn_one
        choose gi hgi _ _ using fun i : Fin d ↦ hg 1 i
        have hgi_smooth (i : Fin d) : VectorSmoothOn (gi i) Ω := by
          intro m
          obtain ⟨a, ha, _, hm⟩ := hg (m + 1) i
          refine hm.congr fun x hx ↦ hinj ?_
          obtain ⟨D, _, huniq⟩ := (weaklyPartialDifferentiableOn_iff_existsUnique hΩ i g).mp
            (fun ψ y ↦ (hgi i ψ y).differentiableWithinAt)
          have h1 := huniq (fun y : Ω ↦ toPettisWeakCompletion E (gi i y)) (hgi i)
          have h2 := huniq (fun y : Ω ↦ toPettisWeakCompletion E (a y)) ha
          exact congrFun (h1.trans h2.symm) ⟨x, hx⟩
        have hgi_cd (i : Fin d) : ContDiffOn k n (φ ∘ gi i) Ω := ih (gi i) (hgi_smooth i)
        have hfd_eq : EqOn (fderivWithin k (φ ∘ g) Ω)
            (fun x : V ↦ ∑ i : Fin d,
              (ContinuousLinearMap.smulRightL k V ℂ (EuclideanSpace.proj (𝕜 := k) i)) (φ (gi i x)))
            Ω := by
          intro x hx
          apply ContinuousLinearMap.ext
          intro v
          have hcoord : (∑ i : Fin d, v i • EuclideanSpace.single i (1 : k)) = v := by
            simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
              (EuclideanSpace.basisFun (Fin d) k).sum_repr v
          have hpartial (i : Fin d) :
              fderivWithin k (φ ∘ g) Ω x (EuclideanSpace.single i 1) = φ (gi i x) := by
            have hx_nhds := hΩ.mem_nhds hx
            have h1 := ((hdiff x hx).hasFDerivWithinAt.hasFDerivAt hx_nhds).hasLineDerivAt
              (EuclideanSpace.single i 1)
            have hline_nhds : {t : k | x + t • EuclideanSpace.single i (1 : k) ∈ Ω} ∈ 𝓝 (0 : k) :=
              (hΩ.preimage (continuous_const.add (continuous_id.smul continuous_const))).mem_nhds
                (by simpa using hx)
            have h2 := (hgi i φ ⟨x, hx⟩).hasDerivAt hline_nhds
            exact h1.unique h2
          calc
            fderivWithin k (φ ∘ g) Ω x v
              = fderivWithin k (φ ∘ g) Ω x (∑ i : Fin d, v i • EuclideanSpace.single i (1 : k)) :=
                by rw [hcoord]
            _ = ∑ i : Fin d, v i • fderivWithin k (φ ∘ g) Ω x (EuclideanSpace.single i 1) := by
                simp only [map_sum, map_smul]
            _ = ∑ i : Fin d, v i • φ (gi i x) := by
                simp_rw [hpartial]
            _ = _ := by
                simp [ContinuousLinearMap.smulRightL_apply_apply]
        have hfd_cd : ContDiffOn k n (fderivWithin k (φ ∘ g) Ω) Ω := by
          refine (ContDiffOn.sum fun i _ ↦ ?_).congr hfd_eq
          exact (ContinuousLinearMap.smulRightL k V ℂ
            (EuclideanSpace.proj (𝕜 := k) i)).contDiff.comp_contDiffOn (hgi_cd i)
        simpa only [Nat.cast_succ] using
          (contDiffOn_succ_iff_fderivWithin hΩ.uniqueDiffOn).mpr ⟨hdiff, by simp, hfd_cd⟩
    exact contDiffOn_infty.mpr fun n ↦ hstep n f hf
  · intro hf m
    exact vectorContDiffOrderOn_of_scalar hΩ f m (fun φ ↦ (hf φ).of_le (by simp)) hcomplete

/-- Paper: Corollary C.5.1.25, p. 960. In one complex variable, smoothness with
quasi-complete range is equivalent to having a complex derivative at each point.
On a complex domain this is the holomorphy of Definition C.5.2.1(4). -/
theorem vectorSmoothOn_one_complex_iff_differentiableOn {Ω : Set ℂ} (hΩ : IsOpen Ω) (f : ℂ → E) :
    letI := IsTopologicalAddGroup.rightUniformSpace E
    QuasiCompleteSpace ℂ E →
      (VectorSmoothOn (fun z : EuclideanSpace ℂ (Fin 1) ↦ f (z 0))
        ((fun z : EuclideanSpace ℂ (Fin 1) ↦ z 0) ⁻¹' Ω) ↔ DifferentiableOn ℂ f Ω) := by
  let := IsTopologicalAddGroup.rightUniformSpace E
  intro hcomplete
  let e : EuclideanSpace ℂ (Fin 1) ≃L[ℂ] ℂ := PiLp.equivOfUnique 2 ℂ (fun _ : Fin 1 ↦ ℂ)
  change VectorSmoothOn (f ∘ e) (e ⁻¹' Ω) ↔ DifferentiableOn ℂ f Ω
  have hopen : IsOpen (e ⁻¹' Ω) := hΩ.preimage e.continuous
  have hd : 1 ≤ (1 : ℕ) := le_rfl
  constructor
  · intro hf
    have hfirst : VectorContDiffOn (k := ℂ) (e ⁻¹' Ω) (f ∘ e) := by
      apply (vectorContDiffOn_iff_weakPartials hopen hd _).mpr
      intro i
      obtain ⟨g, hg, hgc, _⟩ := hf 1 i
      exact ⟨fun x ↦ g x, hg, continuousOn_iff_continuous_domRestrict.mp hgc⟩
    obtain ⟨D, hD, hDc⟩ := (vectorContDiffOn_iff_weakDifferential hopen hd _).mp hfirst
    intro x hx
    let y : e ⁻¹' Ω := ⟨e.symm x, by simpa only [mem_preimage, e.apply_symm_apply] using hx⟩
    let v := e.symm 1
    have hlim := tendsto_directional_of_weakDifferential hopen hd hD hDc y v
    have hline (t : ℂ) : e ((y : EuclideanSpace ℂ (Fin 1)) + t • v) = x + t := by
      simp [y, v]
    change Tendsto (fun t : ℂ ↦ algebraMap ℂ ℂ t⁻¹ • (f (e ((y : EuclideanSpace ℂ (Fin 1)) +
      t • v)) - f (e y))) (𝓝[{t : ℂ | t ≠ 0 ∧ e ((y : EuclideanSpace ℂ (Fin 1)) +
        t • v) ∈ Ω}] 0) (𝓝 (D (y, v))) at hlim
    simp only [hline, y, ContinuousLinearEquiv.apply_symm_apply, Algebra.algebraMap_self_apply] at hlim
    have hmem : {t : ℂ | x + t ∈ Ω} ∈ 𝓝 (0 : ℂ) :=
      (hΩ.preimage (continuous_const.add continuous_id)).mem_nhds (by simpa using hx)
    have hfilter : 𝓝[{t : ℂ | t ≠ 0 ∧ x + t ∈ Ω}] (0 : ℂ) = 𝓝[≠] 0 := by
      change 𝓝[({0}ᶜ : Set ℂ) ∩ {t : ℂ | x + t ∈ Ω}] (0 : ℂ) = 𝓝[≠] 0
      exact nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds hmem)
    rw [hfilter] at hlim
    have hshift : Filter.map (fun t : ℂ ↦ x + t) (𝓝[≠] 0) = 𝓝[≠] x := by simp
    have hslope : Tendsto (fun w : ℂ ↦ (w - x)⁻¹ • (f w - f x)) (𝓝[≠] x) (𝓝 (D (y, v))) := by
      rw [← hshift, tendsto_map'_iff]
      change Tendsto (fun t : ℂ ↦ (x + t - x)⁻¹ • (f (x + t) - f x)) (𝓝[≠] 0) _
      simpa only [add_sub_cancel_left] using hlim
    suffices hderiv : HasDerivAt f (D (y, v)) x from
      hderiv.hasFDerivAt.hasFDerivWithinAt.differentiableWithinAt
    rw [hasDerivAt_iff_hasFDerivAt, ← hasFDerivWithinAt_univ,
      ← hasFDerivWithinAt_sdiff_singleton_self, ← Set.compl_eq_univ_sdiff,
      hasFDerivWithinAt_iff_isLittleOTVS]
    change (fun w ↦ f w - f x - (w - x) • D (y, v)) =o[ℂ; 𝓝[≠] x] (fun w ↦ w - x)
    apply (Asymptotics.isLittleOTVS_iff_tendsto_inv_smul (by
      filter_upwards with w hw
      simp [sub_eq_zero.mp hw])).mpr
    have hrem := hslope.sub (tendsto_const_nhds (x := D (y, v)))
    rw [sub_self] at hrem
    apply hrem.congr'
    filter_upwards [eventually_mem_nhdsWithin] with w hw
    simp [smul_sub, inv_smul_smul₀ (sub_ne_zero.mpr hw)]
  · intro hf
    apply (vectorSmoothOn_iff_scalar hopen _ hcomplete).mpr
    intro φ
    have hφ : DifferentiableOn ℂ (φ ∘ f) Ω := by
      intro x hx
      refine ⟨φ.comp (fderivWithin ℂ f Ω x), .of_isLittleOTVS ?_⟩
      simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, map_sub] using
        φ.isBigOTVS_comp.trans_isLittleOTVS (hf x hx).hasFDerivWithinAt.isLittleOTVS
    exact (hφ.contDiffOn hΩ).comp (s := e ⁻¹' Ω) e.contDiff.contDiffOn (fun _ hz ↦ hz)

section RealDirectionalDerivatives

local notation "Vℝ" => EuclideanSpace ℝ (Fin d)

/-- Paper: Corollary C.5.1.25, p. 960. The family starts at the
original map. Prepending a direction differentiates along that real line in the
given topology of the range. Only values on the domain enter the test. -/
def HasIteratedRealDirectionalDerivativesOn (f : Vℝ → E) (Ω : Set Vℝ)
    (D : List Vℝ → Vℝ → E) : Prop :=
  EqOn (D []) f Ω ∧ ∀ (vs : List Vℝ) (v : Vℝ) (x : Vℝ), x ∈ Ω →
    Tendsto (fun t : ℝ ↦ ((t⁻¹ : ℝ) : ℂ) • (D vs (x + t • v) - D vs x))
      (𝓝[{t : ℝ | t ≠ 0 ∧ x + t • v ∈ Ω}] 0) (𝓝 (D (v :: vs) x))

/-- Applying a continuous functional to the strong quotient gives the weak partial. -/
private theorem HasIteratedRealDirectionalDerivativesOn.hasWeakPartialOn {Ω : Set Vℝ}
    {f : Vℝ → E} {D : List Vℝ → Vℝ → E}
    (hD : HasIteratedRealDirectionalDerivativesOn f Ω D) (vs : List Vℝ) (i : Fin d) :
    HasWeakPartialOn i (D vs)
      (fun x : Ω ↦ toPettisWeakCompletion E (D (EuclideanSpace.single i 1 :: vs) x)) := by
  let A (p : Ω × Vℝ) := toPettisWeakCompletion E (D (p.2 :: vs) p.1)
  have hA : HasWeakDirectionalDerivativesOn (k := ℝ) (D vs) A := by
    intro x v
    simpa only [A, Function.comp_def, map_smul, Complex.coe_algebraMap] using
      (continuous_toPettisWeakCompletion.tendsto _).comp (hD.2 vs v x x.property)
  exact fun φ x ↦ hA.hasDerivWithinAt φ x (EuclideanSpace.single i 1)

/-- A smooth map is continuous, and its strong derivative in a fixed direction is smooth. -/
private theorem vectorSmoothOn_directionalStep {Ω : Set Vℝ} (hΩ : IsOpen Ω) (hd : 1 ≤ d)
    {f : Vℝ → E} (hf : VectorSmoothOn f Ω) :
    ContinuousOn f Ω ∧ ∀ v : Vℝ, ∃ g : Vℝ → E, VectorSmoothOn g Ω ∧ ∀ x : Ω,
      Tendsto (fun t : ℝ ↦ ((t⁻¹ : ℝ) : ℂ) • (f ((x : Vℝ) + t • v) - f x))
        (𝓝[{t : ℝ | t ≠ 0 ∧ (x : Vℝ) + t • v ∈ Ω}] 0) (𝓝 (g x)) := by
  classical
  let e (i : Fin d) := EuclideanSpace.single i (1 : ℝ)
  choose g hg hgc _ using fun i : Fin d ↦ hf 1 i
  have hinj : Injective (toPettisWeakCompletion E) := fun a b hab ↦
    (toWeakSpace ℂ E).injective
      ((isEmbedding_toPettisWeakCompletion (E := E)).injective (by simpa using hab))
  have hgs (i : Fin d) : VectorSmoothOn (g i) Ω := by
    intro m
    obtain ⟨a, ha, _, hm⟩ := hf (m + 1) i
    obtain ⟨_, _, huniq⟩ := (weaklyPartialDifferentiableOn_iff_existsUnique hΩ i f).mp
      (fun φ x ↦ (hg i φ x).differentiableWithinAt)
    have hg' := huniq _ (hg i)
    have ha' := huniq _ ha
    exact hm.congr fun x hx ↦ hinj (congrFun (hg'.trans ha'.symm) ⟨x, hx⟩)
  have hfirst : VectorContDiffOn (k := ℝ) Ω f :=
    (vectorContDiffOn_iff_weakPartials hΩ hd f).mpr
      (fun i ↦ ⟨fun x ↦ g i x, hg i, continuousOn_iff_continuous_domRestrict.mp (hgc i)⟩)
  obtain ⟨A, hA, hAc⟩ := (vectorContDiffOn_iff_weakDifferential hΩ hd f).mp hfirst
  have hweak : WeaklyContDiffOn ℝ f Ω :=
    ⟨_, hA, continuous_toPettisWeakCompletion.comp hAc⟩
  refine ⟨hweak.continuousOn hΩ hd, fun v ↦ ?_⟩
  let G : Vℝ → E := ∑ i : Fin d, (v i : ℂ) • g i
  have hG (m : ℕ) : VectorContDiffOrderOn G Ω m :=
    (vectorContDiffOrderSubmodule Ω m).sum_mem fun i _ ↦
      (vectorContDiffOrderSubmodule Ω m).smul_mem (v i : ℂ) (hgs i m)
  refine ⟨G, hG, fun x ↦ ?_⟩
  have heq : A (x, v) = G x := by
    apply hinj
    apply PettisWeakCompletion.ext
    intro φ
    obtain ⟨L, hL, hval⟩ := hA φ x
    have hx := hΩ.mem_nhds x.property
    have hpartial (i : Fin d) : φ (g i x) = L (e i) := by
      have hp : HasLineDerivWithinAt ℝ (φ ∘ f) (φ (g i x)) Ω (x : Vℝ) (e i) := hg i φ x
      exact (hp.hasLineDerivAt hx).unique ((hL.hasFDerivAt hx).hasLineDerivAt (e i))
    have hcoord : (∑ i, v i • e i) = v := by
      simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, e] using
        (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v
    change φ (A (x, v)) = φ (G x)
    calc
      _ = L v := hval v
      _ = L (∑ i, v i • e i) := congrArg L hcoord.symm
      _ = _ := by simp only [G, Finset.sum_apply, Pi.smul_apply, map_sum, map_smul,
        hpartial, Complex.real_smul, smul_eq_mul]
  rw [← heq]
  exact tendsto_directional_of_weakDifferential hΩ hd hA hAc x v

/-- Paper: Corollary C.5.1.25, p. 960. Real vector smoothness
agrees with existence and continuity of all iterated strong directional derivatives. -/
theorem vectorSmoothOn_real_iff_continuous_iteratedDirectional {Ω : Set Vℝ}
    (hΩ : IsOpen Ω) (f : Vℝ → E) :
    VectorSmoothOn f Ω ↔ ∃ D : List Vℝ → Vℝ → E,
      HasIteratedRealDirectionalDerivativesOn f Ω D ∧ ∀ vs, ContinuousOn (D vs) Ω := by
  classical
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [eq_const_of_subsingleton f 0]
    refine ⟨fun _ ↦ ?_, fun _ ↦ vectorSmoothOn_const Ω (f 0)⟩
    refine ⟨fun vs _ ↦ if vs.isEmpty then f 0 else 0, ⟨fun _ _ ↦ rfl, ?_⟩,
      fun _ ↦ continuousOn_const⟩
    intro vs v x _
    simp only [sub_self, smul_zero]
    exact tendsto_const_nhds
  constructor
  · intro hf
    let S := {g : Vℝ → E // VectorSmoothOn g Ω}
    have hexists (g : S) (v : Vℝ) : ∃ a : S, ∀ x : Ω,
        Tendsto (fun t : ℝ ↦ ((t⁻¹ : ℝ) : ℂ) • (g.val ((x : Vℝ) + t • v) - g.val x))
          (𝓝[{t : ℝ | t ≠ 0 ∧ (x : Vℝ) + t • v ∈ Ω}] 0) (𝓝 (a.val x)) := by
      obtain ⟨a, ha, hlim⟩ := (vectorSmoothOn_directionalStep hΩ hd g.property).2 v
      exact ⟨⟨a, ha⟩, hlim⟩
    choose next hnext using hexists
    let G : List Vℝ → S := List.rec ⟨f, hf⟩ (fun v _ g ↦ next g v)
    refine ⟨fun vs ↦ (G vs).val, ⟨fun _ _ ↦ rfl, ?_⟩, fun vs ↦
      (vectorSmoothOn_directionalStep hΩ hd (G vs).property).1⟩
    intro vs v x hx
    exact hnext (G vs) v ⟨x, hx⟩
  · rintro ⟨D, hD, hc⟩
    have horder (m : ℕ) (vs : List Vℝ) : VectorContDiffOrderOn (D vs) Ω m := by
      induction m generalizing vs with
      | zero =>
        apply WeaklyContDiffOn.locallyBoundedDifferenceQuotients hΩ hd
        apply (weaklyContDiffOn_iff_continuous_weakPartials hΩ hd (D vs)).mpr
        intro i
        exact ⟨_, hD.hasWeakPartialOn vs i, continuous_toPettisWeakCompletion.comp
          (continuousOn_iff_continuous_domRestrict.mp (hc _))⟩
      | succ m ih =>
        intro i
        exact ⟨D (EuclideanSpace.single i 1 :: vs), hD.hasWeakPartialOn vs i, hc _, ih _⟩
    exact fun m ↦ (horder m []).congr hD.1.symm

/-- Paper: Corollary C.5.1.25, p. 960. For quasi-complete range,
weak continuity in the base point of each iterated vector derivative suffices. -/
theorem vectorSmoothOn_real_iff_weaklyContinuous_iteratedDirectional {Ω : Set Vℝ}
    (hΩ : IsOpen Ω) (f : Vℝ → E) :
    letI := IsTopologicalAddGroup.rightUniformSpace E
    QuasiCompleteSpace ℂ E → (VectorSmoothOn f Ω ↔ ∃ D : List Vℝ → Vℝ → E,
      HasIteratedRealDirectionalDerivativesOn f Ω D ∧
        ∀ (vs : List Vℝ) (φ : StrongDual ℂ E), ContinuousOn (φ ∘ D vs) Ω) := by
  intro _
  rw [vectorSmoothOn_real_iff_continuous_iteratedDirectional hΩ f]
  constructor
  · rintro ⟨D, hD, hc⟩
    exact ⟨D, hD, fun vs φ ↦ φ.continuous.comp_continuousOn (hc vs)⟩
  · rintro ⟨D, hD, hc⟩
    refine ⟨D, hD, fun vs ↦ ?_⟩
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · rw [eq_const_of_subsingleton (D vs) 0]
      exact continuousOn_const
    apply WeaklyContDiffOn.continuousOn hΩ hd
    apply (weaklyContDiffOn_iff_continuous_weakPartials hΩ hd (D vs)).mpr
    intro i
    refine ⟨_, hD.hasWeakPartialOn vs i, ?_⟩
    apply WeakBilin.continuous_of_continuous_eval _
    intro φ
    exact continuousOn_iff_continuous_domRestrict.mp (hc (EuclideanSpace.single i 1 :: vs) φ)

end RealDirectionalDerivatives

end HigherDifferentiability

end RiemannMasullo
