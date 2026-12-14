module

public import RiemannMasullo.AppC_LCTVS.Sec1
public import Mathlib.Analysis.LocallyConvex.Barrelled
public import Mathlib.Analysis.LocallyConvex.Polar
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
import Mathlib.Analysis.LocallyConvex.WeakDual
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Module.Dual
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.Normed.Operator.Completeness
import Mathlib.Topology.Algebra.Module.UniformConvergence
import Mathlib.Topology.Baire.CompleteMetrizable
import RiemannMasullo.ForMathlib.Analysis.LocallyConvex.BanachSteinhaus
import RiemannMasullo.ForMathlib.Analysis.LocallyConvex.HahnBanach
import RiemannMasullo.ForMathlib.Analysis.LocallyConvex.WeakSpace
import RiemannMasullo.ForMathlib.Analysis.Normed.Module.WeakDual

/-!
# Mapping spaces and topologies of a duality

Masullo, Appendix C, §§C.2.1–C.2.2. The family `S` specifies which sets are used to test
uniform convergence. We use Mathlib's `UniformOnFun` for functions, `UniformConvergenceCLM`
for continuous linear maps, and `WeakBilin` and `LinearMap.polar` for a bilinear pairing.
As in §C.1, `PolynormableSpace ℂ` expresses local convexity of the complex vector topology.
-/

@[expose] public noncomputable section

open Set Filter Topology Bornology
open scoped UniformConvergence UniformConvergenceCLM Pointwise

namespace RiemannMasullo

section Functions

variable {X F : Type*} [AddCommGroup F] [Module ℂ F] [UniformSpace F] [IsUniformAddGroup F]
variable (S : Set (Set X)) (hne : S.Nonempty) (hdir : DirectedOn (· ⊆ ·) S)

include hne hdir in
/-- Paper: (C.2.1.1)–(C.2.1.2), p. 840. A basic zero-neighborhood consists of the functions
that map one member of the directed family into a basic zero-neighborhood in the target. -/
theorem uniformOnFun_zero_basis {ι : Type*} {p : ι → Prop} {V : ι → Set F}
    (hV : (𝓝 0).HasBasis p V) :
    (𝓝 (0 : X →ᵤ[S] F)).HasBasis (fun a : Set X × ι ↦ a.1 ∈ S ∧ p a.2)
      (fun a ↦ {f | MapsTo (UniformOnFun.toFun S f) a.1 (V a.2)}) := by
  exact UniformOnFun.hasBasis_nhds_zero_of_basis S hne hdir hV

include hne hdir in
/-- Paper: §C.2.1, p. 840. The prescribed zero-neighborhood basis determines the
topology on the whole function space when every translation is continuous. -/
theorem uniformOnFun_topology_unique (t : TopologicalSpace (X →ᵤ[S] F))
    (hzero : (@nhds _ t 0).HasBasis
      (fun a : Set X × Set F ↦ a.1 ∈ S ∧ a.2 ∈ 𝓝 (0 : F))
      (fun a ↦ {f | MapsTo (UniformOnFun.toFun S f) a.1 a.2}))
    (htranslate : ∀ h : X →ᵤ[S] F, @Continuous _ _ t t (fun f ↦ h + f)) :
    t = UniformOnFun.topologicalSpace X F S := by
  have hzero_eq : @nhds _ t 0 = @nhds _ (UniformOnFun.topologicalSpace X F S) 0 :=
    hzero.eq_of_same_basis (uniformOnFun_zero_basis S hne hdir (𝓝 (0 : F)).basis_sets)
  refine TopologicalSpace.ext_nhds fun h ↦ ?_
  have hmap : map (fun f ↦ h + f) (@nhds _ t 0) = @nhds _ t h := by
    let e : @Homeomorph (X →ᵤ[S] F) (X →ᵤ[S] F) t t :=
      { Equiv.addLeft h with
        continuous_toFun := htranslate h
        continuous_invFun := htranslate (-h) }
    have he : map (fun f ↦ h + f) (@nhds _ t 0) = @nhds _ t (h + 0) :=
      e.map_nhds_eq 0
    simpa only [add_zero] using he
  rw [← hmap, hzero_eq]
  exact @map_add_left_nhds_zero _ (UniformOnFun.topologicalSpace X F S)
    inferInstance inferInstance h

/-- Paper: §C.2.1, p. 840. For arbitrary tests the topology is unchanged on passing to
finite unions of tests, including the empty union. -/
theorem uniformOnFun_topology_finiteUnions :
    UniformOnFun.topologicalSpace X F {U | ∃ A : Finset S, U = ⋃ a ∈ A, (a : Set X)} =
      UniformOnFun.topologicalSpace X F S := by
  let T : Set (Set X) := {U | ∃ A : Finset S, U = ⋃ a ∈ A, (a : Set X)}
  change UniformOnFun.topologicalSpace X F T = _
  apply le_antisymm
  · apply continuous_id_iff_le.mp
    refine (UniformOnFun.uniformContinuous_ofFun_toFun_of_subset F S T ?_).continuous
    intro U hU
    exact ⟨{⟨U, hU⟩}, by simp⟩
  · apply continuous_id_iff_le.mp
    refine (UniformOnFun.uniformContinuous_ofFun_toFun F T S ?_).continuous
    rintro U ⟨A, rfl⟩
    exact ⟨Subtype.val '' (A : Set S), Set.image_subset_iff.mpr (fun a _ ↦ a.property),
      A.finite_toSet.image _, (Set.sUnion_image _ _).symm.subset⟩

include hne hdir in
/-- Paper: §C.2.1, p. 840. Passing to a cofinal subfamily leaves the topology of
uniform convergence unchanged. -/
theorem uniformOnFun_topology_eq_of_cofinal (S' : Set (Set X)) (hsub : S' ⊆ S)
    (hcof : ∀ T ∈ S, ∃ T' ∈ S', T ⊆ T') :
    UniformOnFun.topologicalSpace X F S' = UniformOnFun.topologicalSpace X F S := by
  apply le_antisymm
  · apply continuous_id_iff_le.mp
    exact (UniformOnFun.uniformContinuous_ofFun_toFun F S S' fun T hT ↦ by
      obtain ⟨T', hT', hTT'⟩ := hcof T hT
      exact ⟨{T'}, singleton_subset_iff.mpr hT', finite_singleton T', by simpa using hTT'⟩).continuous
  · exact continuous_id_iff_le.mp
      (UniformOnFun.uniformContinuous_ofFun_toFun_of_subset F S' S hsub).continuous

include hne hdir in
/-- Paper: §C.2.1, p. 840. The induced topology makes a subspace a topological vector
space precisely when every member maps each test set into a bounded subset of F.
Addition is already continuous for the induced additive uniformity. -/
theorem uniformOnFun_submodule_continuousSMul_iff [ContinuousSMul ℂ F]
    (L : Submodule ℂ (X →ᵤ[S] F)) :
    ContinuousSMul ℂ L ↔ ∀ f ∈ L, ∀ T ∈ S, IsVonNBounded ℂ (UniformOnFun.toFun S f '' T) := by
  refine ⟨?_, UniformOnFun.continuousSMul_submodule_of_image_bounded ℂ X F L⟩
  intro hL f hf T hT V hV
  have hTV : {g : X →ᵤ[S] F | MapsTo (UniformOnFun.toFun S g) T V} ∈ 𝓝 0 :=
    (uniformOnFun_zero_basis S hne hdir (𝓝 (0 : F)).basis_sets).mem_of_mem (i := (T, V))
      ⟨hT, hV⟩
  have hsmul : Tendsto (fun c : ℂ ↦ ((c • (⟨f, hf⟩ : L) : L) : X →ᵤ[S] F)) (𝓝 0) (𝓝 0) :=
    (continuous_subtype_val.comp (continuous_id.smul continuous_const)).tendsto' _ _ (by simp)
  apply (absorbs_iff_eventually_nhds_zero (mem_of_mem_nhds hV)).2
  filter_upwards [hsmul.eventually_mem hTV] with c hc
  rintro _ ⟨x, hx, rfl⟩
  exact hc hx

variable [TopologicalSpace X] [PolynormableSpace ℂ F] [T2Space F]
variable (L : Submodule ℂ (X →ᵤ[S] F)) (hdense : Dense (⋃₀ S))
variable (hc : ∀ f ∈ L, Continuous (UniformOnFun.toFun S f))
variable (hb : ∀ f ∈ L, ∀ T ∈ S, IsVonNBounded ℂ (UniformOnFun.toFun S f '' T))

include hne hdir hdense hc hb in
/-- Paper: Lemma C.2.1.1, p. 840. Uniform convergence on the given sets separates the
continuous functions in the subspace when the union is dense. -/
theorem uniformOnFun_submodule_t2 : T2Space L := by
  -- Restriction to the dense union is injective on continuous functions.
  let restrict : L → (⋃₀ S → F) := fun f ↦ (⋃₀ S).domRestrict (UniformOnFun.toFun S f)
  apply T2Space.of_injective_continuous (f := restrict)
  · intro f g hfg
    apply Subtype.ext
    refine Continuous.ext_on hdense (hc f f.property) (hc g g.property) ?_
    intro x hx
    exact congrFun hfg ⟨x, hx⟩
  · exact UniformOnFun.uniformContinuous_restrict_toFun.continuous.comp continuous_subtype_val

open scoped ComplexOrder in
include hne hdir hdense hc hb in
/-- Paper: Lemma C.2.1.1, p. 840. The induced topology on the subspace is a locally convex
vector topology when each of its functions has bounded image on each test set. -/
theorem uniformOnFun_submodule_polynormable : PolynormableSpace ℂ L := by
  let : Module ℝ F := Module.restrictScalars ℝ ℂ F
  let : IsScalarTower ℝ ℂ F := IsScalarTower.restrictScalars ℝ ℂ F
  let : Module ℝ L := Module.restrictScalars ℝ ℂ L
  let : IsScalarTower ℝ ℂ L := IsScalarTower.restrictScalars ℝ ℂ L
  have : ContinuousSMul ℂ L := UniformOnFun.continuousSMul_submodule_of_image_bounded ℂ X F L hb
  have hRealSMul : ContinuousSMul ℝ L := IsScalarTower.continuousSMul ℂ
  have : LocallyConvexSpace ℝ F := (PolynormableSpace.withSeminorms ℂ F).toLocallyConvexSpace
  have : LocallyConvexSpace ℂ L := by
    have hBasis := (uniformOnFun_zero_basis S hne hdir
      (LocallyConvexSpace.convex_basis_zero ℝ F)).comap (Subtype.val : L → X →ᵤ[S] F)
    have hZero : 𝓝 (0 : L) = comap (Subtype.val : L → X →ᵤ[S] F) (𝓝 0) := by
      rw [nhds_subtype]
      rfl
    rw [← hZero] at hBasis
    refine LocallyConvexSpace.ofBasisZero ℂ L _ _ hBasis ?_
    rintro ⟨T, V⟩ ⟨_, _, hV⟩
    apply convex_of_nonneg_surjective_algebraMap ℂ
      (fun z hz ↦ RCLike.nonneg_iff_exists_ofReal.mp (show 0 ≤ z from hz))
    intro f hf g hg a b ha hb' hab x hx
    exact hV (hf hx) (hg hx) ha hb' hab
  exact @LocallyConvexSpace.toPolynormableSpace ℂ L _ _ _ _ ‹Module ℝ L› _ hRealSMul _ _ _

end Functions

section MappingSpaces

variable {E F : Type*} [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [ContinuousSMul ℂ E] [T2Space E]
  [AddCommGroup F] [Module ℂ F] [UniformSpace F] [IsUniformAddGroup F]
  [PolynormableSpace ℂ F] [T2Space F]
variable (S : Set (Set E)) (hb : ∀ T ∈ S, IsVonNBounded ℂ T)
  (hdense : Dense (Submodule.span ℂ (⋃₀ S) : Set E))

include hb hdense in
/-- Paper: Lemma C.2.1.2, p. 841. The topology of uniform convergence on bounded sets from
the given family is Hausdorff if their union spans a dense subspace. -/
theorem uniformConvergenceCLM_t2_of_dense_span : T2Space (E →Lᵤ[ℂ, S] F) := by
  let restrict : (E →Lᵤ[ℂ, S] F) → (⋃₀ S → F) := fun f ↦ (⋃₀ S).domRestrict f
  apply T2Space.of_injective_continuous (f := restrict)
  · intro f g hfg
    exact ContinuousLinearMap.ext_on hdense fun x hx ↦ congrFun hfg ⟨x, hx⟩
  · exact UniformOnFun.uniformContinuous_restrict_toFun.continuous.comp
      (UniformConvergenceCLM.isEmbedding_coeFn (RingHom.id ℂ) F S).continuous

/-- Paper: (C.2.1.4), p. 841. Take the supremum of a continuous target seminorm after
evaluation at each point of a bounded test set. -/
def mappingSeminorm (T : {T : Set E // IsVonNBounded ℂ T})
    (p : {p : Seminorm ℂ F // Continuous p}) : Seminorm ℂ (E →L[ℂ] F) :=
  ⨆ x : T.val, p.val.comp ((ContinuousLinearMap.coeLM ℂ (R := ℂ) (M := E) (N₃ := F)).flip (x : E))

/-- Paper: (C.2.1.4), p. 841. The value of the mapping seminorm at f is the supremum of
p(f(x)) on the test set. -/
theorem mappingSeminorm_apply (T : {T : Set E // IsVonNBounded ℂ T})
    (p : {p : Seminorm ℂ F // Continuous p}) (f : E →L[ℂ] F) :
    mappingSeminorm T p f = ⨆ x : T.val, p.val (f x) := by
  unfold mappingSeminorm
  apply Seminorm.iSup_apply
  apply Seminorm.bddAbove_range_iff.mpr
  intro g
  obtain ⟨r, _, hr⟩ :=
    ((PolynormableSpace.withSeminorms ℂ F).image_isVonNBounded_iff_seminorm_bounded g).mp
      (T.2.image g) p
  exact ⟨r, forall_mem_range.mpr fun x ↦ (hr x x.2).le⟩

include hb hdense in
/-- Paper: (C.2.1.4), p. 841. The seminorms indexed by test sets and generating target
seminorms generate the topology of uniform convergence on S. -/
theorem uniformConvergenceCLM_withSeminorms {ι : Type*} (p : SeminormFamily ℂ F ι)
    (hp : WithSeminorms p) :
    WithSeminorms (E := E →Lᵤ[ℂ, S] F) (fun a : S × ι ↦
      mappingSeminorm ⟨a.1.val, hb _ a.1.property⟩ ⟨p a.2, hp.continuous_seminorm a.2⟩) := by
  let q : SeminormFamily ℂ (E →Lᵤ[ℂ, S] F) (S × ι) := fun a ↦
    mappingSeminorm ⟨a.1.val, hb _ a.1.property⟩ ⟨p a.2, hp.continuous_seminorm a.2⟩
  have hq (a : S × ι) (f : E →Lᵤ[ℂ, S] F) :
      q a f = ⨆ x : a.1.val, p a.2 (f x) :=
    mappingSeminorm_apply _ _ f
  change WithSeminorms q
  rw [q.withSeminorms_iff_nhds_eq_iInf]
  refine le_antisymm (le_iInf fun a ↦ ?_) ?_
  · rw [((Metric.nhds_basis_ball (x := (0 : ℝ))).comap (q a)).ge_iff]
    intro r hr
    rw [← (q a).ball_zero_eq_preimage_ball]
    -- A smaller ball leaves room for the supremum to attain its upper bound.
    have hball : (p a.2).ball 0 (r / 2) ∈ 𝓝 0 :=
      Seminorm.ball_mem_nhds (hp.continuous_seminorm a.2) (half_pos hr)
    filter_upwards [UniformConvergenceCLM.eventually_nhds_zero_mapsTo
      (RingHom.id ℂ) a.1.property hball] with f hf
    apply (q a).mem_ball_zero.mpr
    rw [hq]
    exact (Real.iSup_le (fun x ↦ ((p a.2).mem_ball_zero.mp (hf x.2)).le)
      (half_pos hr).le).trans_lt (half_lt_self hr)
  · rw [UniformConvergenceCLM.nhds_zero_eq_of_basis (RingHom.id ℂ) F S hp.hasBasis_zero_ball]
    simp only [le_iInf_iff, le_principal_iff]
    intro T hT ir hr
    have hball (i : ι) : (q (⟨T, hT⟩, i)).ball 0 ir.2 ∈ ⨅ a, comap (q a) (𝓝 0) := by
      rw [(q (⟨T, hT⟩, i)).ball_zero_eq_preimage_ball]
      apply mem_iInf_of_mem (f := fun a ↦ comap (q a) (𝓝 (0 : ℝ))) (⟨T, hT⟩, i)
      exact preimage_mem_comap (Metric.ball_mem_nhds (0 : ℝ) hr)
    have hFin : (⋂ i ∈ ir.1, (q (⟨T, hT⟩, i)).ball 0 ir.2) ∈
        ⨅ a, comap (q a) (𝓝 0) := ir.1.iInter_mem_sets.mpr fun i _ ↦ hball i
    refine mem_of_superset hFin ?_
    intro f hf x hx
    apply (ir.1.sup p).mem_ball_zero.mpr
    apply Seminorm.finset_sup_apply_lt hr
    intro i hi
    obtain ⟨r, _, hbound⟩ :=
      (hp.image_isVonNBounded_iff_seminorm_bounded f).mp ((hb T hT).image f) i
    have hxle : p i (f x) ≤ q (⟨T, hT⟩, i) f := by
      rw [hq]
      exact le_ciSup (f := fun y : T ↦ p i (f y))
        ⟨r, forall_mem_range.mpr fun y ↦ (hbound y y.2).le⟩ ⟨x, hx⟩
    exact hxle.trans_lt ((q (⟨T, hT⟩, i)).mem_ball_zero.mp (mem_iInter₂.mp hf i hi))

include hb hdense in
/-- Paper: Lemma C.2.1.2, p. 841. The same family gives a locally convex vector topology on
continuous linear maps into a Hausdorff locally convex target. -/
theorem uniformConvergenceCLM_polynormable : PolynormableSpace ℂ (E →Lᵤ[ℂ, S] F) := by
  exact (uniformConvergenceCLM_withSeminorms S hb hdense _
    (PolynormableSpace.withSeminorms ℂ F)).toPolynormableSpace

-- Example C.2.1.3 (p. 841) comments on the prevalence of these topologies.

/-- Paper: Definition C.2.1.4, p. 841. The S-dual is the continuous dual with uniform
convergence on S.
Deviation: The type alias also makes sense for arbitrary testing families, including sets that are unbounded
or whose union does not span a dense subspace. -/
abbrev SDual (E : Type*) [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    (S : Set (Set E)) := E →Lᵤ[ℂ, S] ℂ

/-- Paper: Definition C.2.1.4, p. 841. Testing on finite subsets gives the weak dual topology. -/
theorem sDual_finite_eq_weak :
    (inferInstance : TopologicalSpace (SDual E {T | T.Finite})) =
      (inferInstance : TopologicalSpace (WeakDual ℂ E)) := by
  have h := (PointwiseConvergenceCLM.equivWeakDual ℂ E).toHomeomorph.isInducing.eq_induced
  exact h.trans (@induced_id (WeakDual ℂ E) inferInstance)

/-- Paper: Definition C.2.1.4, p. 841. Testing on all von Neumann bounded sets gives the
strong dual topology. -/
theorem sDual_bounded_eq_strong :
    (inferInstance : TopologicalSpace (SDual E {T | IsVonNBounded ℂ T})) =
      (inferInstance : TopologicalSpace (StrongDual ℂ E)) := rfl

-- The convex-closure identity recalled on p. 842 is Mathlib's `Convex.toWeakSpace_closure`.

/-- Paper: Definition C.2.1.5, p. 842. In the S-topology on continuous linear maps, a
zero-neighborhood basis tests images of members of S against zero-neighborhoods in F.
The three choices in the definition are finite, precompact, and von Neumann bounded sets. -/
theorem uniformConvergenceCLM_zero_basis (hne : S.Nonempty) (hdir : DirectedOn (· ⊆ ·) S) :
    (𝓝 (0 : E →Lᵤ[ℂ, S] F)).HasBasis
      (fun a : Set E × Set F ↦ a.1 ∈ S ∧ a.2 ∈ 𝓝 0)
      (fun a ↦ {f | MapsTo f a.1 a.2}) :=
  UniformConvergenceCLM.hasBasis_nhds_zero (RingHom.id ℂ) F S hne hdir

/-- Paper: Definition C.2.1.5(2), p. 842. The γ-topology on continuous linear maps tests
uniform convergence on all subsets with compact closure in the completion of the source.
For scalar-valued maps this gives the γ-dual of Definition C.2.1.4. -/
abbrev PrecompactConvergenceCLM (E F : Type*) [AddCommGroup E] [Module ℂ E] [UniformSpace E]
    [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] :=
  E →Lᵤ[ℂ, {T | IsPrecompactInCompletion T}] F

/-- Paper: Definition C.2.1.5(2), p. 842. For a complete Hausdorff source, precompact
convergence agrees with uniform convergence on compact sets. -/
theorem precompactConvergenceCLM_eq_compact [CompleteSpace E] :
    (inferInstance : TopologicalSpace (PrecompactConvergenceCLM E F)) =
      (inferInstance : TopologicalSpace (E →Lᵤ[ℂ, {T | IsCompact T}] F)) := by
  let precompact : Set (Set E) := {T | IsPrecompactInCompletion T}
  let compact : Set (Set E) := {T | IsCompact T}
  have hpre (T : Set E) : T ∈ precompact ↔ TotallyBounded T :=
    isPrecompactInCompletion_iff_totallyBounded T
  have hne : precompact.Nonempty := ⟨∅, (hpre ∅).2 totallyBounded_empty⟩
  have hdir : DirectedOn (· ⊆ ·) precompact :=
    directedOn_of_sup_mem fun A B hA hB ↦
      (hpre (A ∪ B)).2 (TotallyBounded.union ((hpre A).1 hA) ((hpre B).1 hB))
  have hsub : compact ⊆ precompact := fun T hT ↦
    (hpre T).2 (show IsCompact T from hT).totallyBounded
  have hcof : ∀ T ∈ precompact, ∃ K ∈ compact, T ⊆ K := by
    intro T hT
    have hclosure : TotallyBounded (closure T) := totallyBounded_closure.2 ((hpre T).1 hT)
    exact ⟨closure T, hclosure.isCompact_of_isClosed isClosed_closure, subset_closure⟩
  have h := uniformOnFun_topology_eq_of_cofinal (F := F) precompact hne hdir compact hsub hcof
  change UniformConvergenceCLM.instTopologicalSpace (RingHom.id ℂ) F precompact =
    UniformConvergenceCLM.instTopologicalSpace (RingHom.id ℂ) F compact
  rw [UniformConvergenceCLM.topologicalSpace_eq, UniformConvergenceCLM.topologicalSpace_eq]
  exact congrArg (TopologicalSpace.induced (fun f : E →L[ℂ] F ↦ (f : E → F))) h.symm

end MappingSpaces

section OperatorNorm

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Paper: Remark C.2.1.6, p. 842. The operator norm is the supremum of the image norms
over the closed unit ball of the source. -/
theorem opNorm_eq_sup_closedUnitBall (f : E →L[ℂ] F) :
    ‖f‖ = ⨆ x : Metric.closedBall (0 : E) 1, ‖f x‖ := by
  rw [← f.sSup_unitClosedBall_eq_norm, sSup_image']

/-- Paper: Remark C.2.1.6, p. 842. The operator-norm balls form a zero-neighborhood basis
for uniform convergence on all bounded subsets of a normed space. -/
theorem boundedConvergenceCLM_opNorm_basis :
    let S := {T : Set E | IsVonNBounded ℂ T}
    (𝓝 (0 : E →Lᵤ[ℂ, S] F)).HasBasis (fun r : ℝ ↦ 0 < r)
      (fun r ↦ {f | ‖(UniformConvergenceCLM.ofFun (RingHom.id ℂ) F S).symm f‖ < r}) := by
  -- Mathlib equips ordinary continuous linear maps with the bounded-convergence topology.
  change (𝓝 (0 : E →L[ℂ] F)).HasBasis (fun r : ℝ ↦ 0 < r) (fun r ↦ {f | ‖f‖ < r})
  exact NormedAddGroup.nhds_zero_basis_norm_lt

end OperatorNorm

section Equicontinuity

variable {E F : Type*} [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [PolynormableSpace ℂ E] [T2Space E]
  [AddCommGroup F] [Module ℂ F] [UniformSpace F] [IsUniformAddGroup F]
  [PolynormableSpace ℂ F] [T2Space F]

/-- Paper: Remark C.2.1.6, p. 842. Composing each generating seminorm of F with each
single-point evaluation generates the pointwise topology on continuous linear maps. -/
theorem pointwiseConvergenceCLM_withSeminorms {ι : Type*} (p : SeminormFamily ℂ F ι)
    (hp : WithSeminorms p) :
    WithSeminorms (fun a : E × ι ↦ (p a.2).comp
      (PointwiseConvergenceCLM.evalCLM (RingHom.id ℂ) F a.1).toLinearMap) := by
  let coeToPi := LinearMap.pi fun x : E ↦
    (PointwiseConvergenceCLM.evalCLM (RingHom.id ℂ) F x).toLinearMap
  have hcoe : IsInducing coeToPi :=
    (PointwiseConvergenceCLM.isEmbedding_coeFn (RingHom.id ℂ) E F).isInducing
  have hpi := withSeminorms_pi fun _ : E ↦ hp
  exact (hcoe.withSeminorms hpi).congr_equiv (Equiv.sigmaEquivProd E ι).symm

/-- Paper: §C.2.1, p. 842. For a quasi-complete source, a pointwise bounded family of
operators is bounded for uniform convergence on any family of bounded testing sets. -/
theorem uniformConvergenceCLM_bounded_of_pointwise [QuasiCompleteSpace ℂ E]
    (S : Set (Set E)) (hb : ∀ T ∈ S, IsVonNBounded ℂ T) (H : Set (E →L[ℂ] F))
    (hH : IsVonNBounded ℂ ((UniformConvergenceCLM.ofFun (RingHom.id ℂ) F {T | T.Finite}) '' H)) :
    IsVonNBounded ℂ ((UniformConvergenceCLM.ofFun (RingHom.id ℂ) F S) '' H) := by
  have hpoint (x : E) : IsVonNBounded ℂ (range fun f : H ↦ f.val x) := by
    have hx := UniformConvergenceCLM.isVonNBounded_image2_apply hH
      (show {x} ∈ {T : Set E | T.Finite} from finite_singleton x)
    apply hx.subset
    rintro _ ⟨f, rfl⟩
    exact mem_image2_of_mem (mem_image_of_mem _ f.property) (mem_singleton x)
  apply UniformConvergenceCLM.isVonNBounded_iff.mpr
  intro T hT
  apply (isVonNBounded_image2_apply_of_pointwise (fun f : H ↦ f.val) hpoint (hb T hT)).subset
  rintro _ ⟨_, ⟨f, hf, rfl⟩, x, hx, rfl⟩
  exact mem_image2_of_mem (mem_range_self (⟨f, hf⟩ : H)) hx

/-- Paper: §C.2.1, p. 842. If the testing sets cover the source, every family
bounded for uniform convergence on those sets is bounded for pointwise convergence. -/
theorem uniformConvergenceCLM_pointwise_bounded_of_cover
    (S : Set (Set E)) (hcover : ⋃₀ S = univ) (H : Set (E →L[ℂ] F))
    (hH : IsVonNBounded ℂ ((UniformConvergenceCLM.ofFun (RingHom.id ℂ) F S) '' H)) :
    IsVonNBounded ℂ ((UniformConvergenceCLM.ofFun (RingHom.id ℂ) F {T | T.Finite}) '' H) := by
  let := UniformConvergenceCLM.continuousEvalConst (RingHom.id ℂ) F S hcover
  let j : (E →Lᵤ[ℂ, S] F) →L[ℂ] (E →Lₚₜ[ℂ] F) :=
    ⟨LinearMap.id, PointwiseConvergenceCLM.continuous_of_continuous_eval
      (fun x ↦ continuous_eval_const x)⟩
  have h := hH.image j
  rw [image_image] at h
  exact h

-- Retain the existing hypotheses. The argument works for any cover of a barrelled source.
set_option linter.unusedSectionVars false in
set_option linter.unusedVariables false in
/-- Paper: Lemma C.2.1.7, p. 843. For a barrelled source and quasi-complete target, uniform
convergence on a directed cover by bounded subsets gives a quasi-complete mapping space. -/
theorem uniformConvergenceCLM_quasiComplete [BarrelledSpace ℂ E] [QuasiCompleteSpace ℂ F]
    (S : Set (Set E)) (hdir : DirectedOn (· ⊆ ·) S) (hcover : ⋃₀ S = univ)
    (hb : ∀ T ∈ S, IsVonNBounded ℂ T) : QuasiCompleteSpace ℂ (E →Lᵤ[ℂ, S] F) := by
  refine ⟨fun {A} hA hAc ↦ completeSpace_coe_iff_isComplete.mp ⟨fun {l} hl ↦ ?_⟩⟩
  have := hl.1
  let g : A → E →L[ℂ] F := fun a ↦ (UniformConvergenceCLM.ofFun (RingHom.id ℂ) F S).symm a.val
  have hind := UniformConvergenceCLM.isUniformInducing_coeFn (RingHom.id ℂ) F S
  have heval (x : E) : UniformContinuous (fun f : E →Lᵤ[ℂ, S] F ↦ f x) :=
    (UniformOnFun.uniformContinuous_eval hcover x).comp hind.uniformContinuous
  have hbounded (x : E) : IsVonNBounded ℂ (range fun a : A ↦ g a x) := by
    let ev : (E →Lᵤ[ℂ, S] F) →L[ℂ] F :=
      ⟨{ toFun := fun f ↦ f x
         map_add' := fun _ _ ↦ rfl
         map_smul' := fun _ _ ↦ rfl }, (heval x).continuous⟩
    change IsVonNBounded ℂ (range (ev ∘ (Subtype.val : A → _)))
    rw [range_comp, Subtype.range_coe]
    exact hA.image ev
  -- Quasi-completeness of the target gives a limit at each point.
  have hlimit (x : E) : ∃ y, Tendsto (fun a : A ↦ g a x) l (𝓝 y) := by
    let gx : A → F := fun a ↦ g a x
    have hc : Cauchy (l.map gx) := hl.map ((heval x).comp uniformContinuous_subtype_val)
    have hmem : l.map gx ≤ 𝓟 (closure (range gx)) := by
      rw [le_principal_iff, mem_map]
      exact Eventually.of_forall fun a ↦ subset_closure (mem_range_self a)
    obtain ⟨y, _, hy⟩ := QuasiCompleteSpace.quasiComplete (hbounded x).closure isClosed_closure
      _ hc hmem
    exact ⟨y, hy⟩
  choose f hf using hlimit
  have hpoint : Tendsto (fun a x ↦ g a x) l (𝓝 f) := tendsto_pi_nhds.mpr hf
  -- Banach–Steinhaus makes the pointwise limit continuous.
  let G : E →L[ℂ] F := ⟨linearMapOfTendsto f (fun a ↦ (g a).toLinearMap) hpoint,
    hpoint.continuous_of_equicontinuous (PolynormableSpace.banach_steinhaus hbounded).equicontinuous⟩
  let G' := UniformConvergenceCLM.ofFun (RingHom.id ℂ) F S G
  have hG : Tendsto (Subtype.val : A → E →Lᵤ[ℂ, S] F) l (𝓝 G') := by
    apply (UniformConvergenceCLM.tendsto_iff_tendstoUniformlyOn _ _ S).mpr
    intro T hT
    have hc := hl.map (hind.uniformContinuous.comp uniformContinuous_subtype_val)
    have hu : UniformCauchySeqOn (fun a x ↦ g a x) l T := fun U hU ↦
      cauchy_map_iff'.mp hc (UniformOnFun.gen_mem_uniformity F S hT hU)
    exact hu.tendstoUniformlyOn_of_tendsto fun x _ ↦ hf x
  have hGA := hAc.mem_of_tendsto hG (Eventually.of_forall Subtype.property)
  exact ⟨⟨G', hGA⟩, tendsto_subtype_rng.mpr hG⟩

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Paper: Remark C.2.1.8, p. 843. The strong operator topology on the bounded operators
of any Hilbert space is quasi-complete. -/
theorem hilbert_pointwiseOperators_quasiComplete : QuasiCompleteSpace ℂ (H →Lₚₜ[ℂ] H) := by
  constructor
  intro s hs hclosed
  -- Uniform boundedness turns the bounds on evaluations into an operator-norm bound.
  have hnorm : Bornology.IsBounded (α := H →L[ℂ] H) s := by
    obtain ⟨C, hC⟩ := banach_steinhaus (g := fun f : s ↦ (f.val : H →L[ℂ] H)) fun x ↦ by
      let ev := PointwiseConvergenceCLM.evalCLM (RingHom.id ℂ) H x
      obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp ((NormedSpace.isVonNBounded_iff ℂ).mp
        (hs.image ev))
      exact ⟨M, fun f ↦ hM (ev f.val) (mem_image_of_mem ev f.property)⟩
    exact isBounded_iff_forall_norm_le.mpr ⟨C, fun f hf ↦ hC ⟨f, hf⟩⟩
  -- The image is closed in the complete product of copies of H.
  have hcoe := PointwiseConvergenceCLM.isUniformEmbedding_coeFn (RingHom.id ℂ) H H
  apply hcoe.isUniformInducing.isComplete_iff.mp
  apply IsClosed.isComplete
  apply ContinuousLinearMap.isClosed_image_coe_of_bounded_of_weak_closed hnorm
  rw [hcoe.isEmbedding.isInducing.eq_induced] at hclosed
  exact isClosed_induced_iff'.mp hclosed

-- The operator-norm completeness and quasi-completeness in Remark C.2.1.8 are already
-- stated in §C.1 as the last two conclusions of `hilbert_quasiComplete_examples`.

/-- Paper: Remark C.2.1.8, p. 843. Every complex Fréchet space is barrelled. -/
theorem isFrechetTVS_barrelled {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    (hX : IsFrechetTVS X) : BarrelledSpace ℂ X := by
  obtain ⟨hadd, hpoly, hmetric, hcomplete⟩ := hX
  let : UniformSpace X := IsTopologicalAddGroup.rightUniformSpace X
  have : IsUniformAddGroup X := isUniformAddGroup_of_addCommGroup
  have : CompleteSpace X := hcomplete
  have : (uniformity X).IsCountablyGenerated := by
    rw [uniformity_eq_comap_nhds_zero X]
    infer_instance
  have : BaireSpace X := BaireSpace.of_completelyPseudoMetrizable
  exact BaireSpace.instBarrelledSpace

variable (A : Set (E →L[ℂ] F))
  (heq : EquicontinuousAt (fun f : A ↦ (f.val : E → F)) 0)

/-- Paper: §C.2.1, p. 843. Equicontinuity at zero means there is one source
zero-neighborhood that every map sends into the prescribed target zero-neighborhood. -/
theorem equicontinuousAt_zero_iff_mapsTo :
    EquicontinuousAt (fun f : A ↦ (f.val : E → F)) 0 ↔
      ∀ V ∈ 𝓝 (0 : F), ∃ U ∈ 𝓝 (0 : E), ∀ f ∈ A, MapsTo f U V := by
  have hb : (uniformity F).HasBasis (fun V : Set F ↦ V ∈ 𝓝 (0 : F))
      (fun V ↦ (fun x : F × F ↦ x.2 - x.1) ⁻¹' V) := by
    rw [uniformity_eq_comap_nhds_zero]
    exact (𝓝 (0 : F)).basis_sets.comap _
  rw [hb.equicontinuousAt_iff_right]
  refine forall₂_congr fun V _ ↦ ?_
  simp only [mem_preimage, map_zero, sub_zero, Filter.eventually_iff_exists_mem]
  constructor
  · rintro ⟨U, hU, h⟩
    exact ⟨U, hU, fun f hf x hx ↦ h x hx ⟨f, hf⟩⟩
  · rintro ⟨U, hU, h⟩
    exact ⟨U, hU, fun x hx f ↦ h f f.2 hx⟩

-- Retain the paper's dense-span hypothesis. Boundedness follows test set by test set.
set_option linter.unusedVariables false in
include heq in
/-- Paper: Lemma C.2.1.9(1), p. 844. An equicontinuous set is bounded for uniform
convergence on bounded test sets whose union spans a dense subspace. -/
theorem equicontinuous_isVonNBounded_uniformConvergenceCLM
    (S : Set (Set E)) (hb : ∀ T ∈ S, IsVonNBounded ℂ T)
    (hdense : Dense (Submodule.span ℂ (⋃₀ S) : Set E)) :
    IsVonNBounded ℂ ((UniformConvergenceCLM.ofFun (RingHom.id ℂ) F S) '' A) := by
  apply UniformConvergenceCLM.isVonNBounded_iff.mpr
  intro T hT V hV
  obtain ⟨U, hU, hmaps⟩ := (equicontinuousAt_zero_iff_mapsTo A).mp heq V hV
  apply (absorbs_iff_eventually_nhds_zero (mem_of_mem_nhds hV)).mpr
  filter_upwards [(hb T hT hU).eventually_nhds_zero (mem_of_mem_nhds hU)] with c hc
  rintro _ ⟨_, ⟨f, hf, rfl⟩, x, hx, rfl⟩
  change c • f x ∈ V
  rw [← map_smul]
  exact hmaps f hf (hc hx)

include heq in
set_option linter.unusedSectionVars false in
/-- Paper: Lemma C.2.1.9(2), p. 844. Pointwise and precompact convergence induce the
same topology on each equicontinuous set of operators. -/
theorem equicontinuous_induced_pointwise_eq_precompact :
    TopologicalSpace.induced (Subtype.val : A → E →L[ℂ] F)
        (inferInstance : TopologicalSpace (E →Lₚₜ[ℂ] F)) =
      TopologicalSpace.induced (Subtype.val : A → E →L[ℂ] F)
        (inferInstance : TopologicalSpace (PrecompactConvergenceCLM E F)) := by
  have hu : UniformEquicontinuous (fun f : A ↦ (f.val : E → F)) :=
    uniformEquicontinuous_of_equicontinuousAt_zero (fun f : A ↦ f.val) heq
  let pointwise : A → E →Lₚₜ[ℂ] F :=
    UniformConvergenceCLM.ofFun (RingHom.id ℂ) F {s | s.Finite} ∘ Subtype.val
  let precompact : A → PrecompactConvergenceCLM E F :=
    UniformConvergenceCLM.ofFun (RingHom.id ℂ) F {s | IsPrecompactInCompletion s} ∘ Subtype.val
  change TopologicalSpace.induced pointwise inferInstance =
    TopologicalSpace.induced precompact inferInstance
  refine TopologicalSpace.ext_nhds fun f ↦ eq_of_forall_le_iff fun l ↦ ?_
  rw [nhds_induced, nhds_induced, ← tendsto_iff_comap, ← tendsto_iff_comap,
    PointwiseConvergenceCLM.tendsto_iff_forall_tendsto,
    UniformConvergenceCLM.tendsto_iff_tendstoUniformlyOn]
  constructor
  · intro h s hs U hU
    have hs' := (isPrecompactInCompletion_iff_totallyBounded s).1 hs
    obtain ⟨V, hV, hVsymm, hVU⟩ := comp_comp_symm_mem_uniformity_sets hU
    obtain ⟨W, hW, hWV⟩ := (uniformity E).basis_sets.uniformEquicontinuous_iff_left.mp hu V hV
    -- Pointwise convergence controls all the centers of a finite cover at once.
    obtain ⟨t, ht, hcover⟩ := hs' W hW
    have htend : ∀ᶠ g in l, ∀ y ∈ t, (f.val y, g.val y) ∈ V :=
      ht.eventually_all.mpr fun y _ ↦ (Uniform.tendsto_nhds_right.mp (h y)).eventually_mem hV
    filter_upwards [htend] with g hg x hx
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hcover hx)
    exact hVU (SetRel.prodMk_mem_comp (SetRel.prodMk_mem_comp (hWV x y hxy f) (hg y hy))
      (SetRel.symm V (hWV x y hxy g)))
  · intro h x
    exact (h {x} ((isPrecompactInCompletion_iff_totallyBounded {x}).2
      (totallyBounded_singleton x))).tendsto_at (mem_singleton x)

end Equicontinuity

section Bornologies

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [PolynormableSpace ℂ E] [T2Space E]

/-- Paper: §C.2.2.1, p. 844. A polar testing family is nonempty, directed by
inclusion, and weakly bounded member by member. Each nonzero rescaling lies in a member. -/
def IsPolarTestingFamily {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    (S : Set (Set E)) : Prop :=
  S.Nonempty ∧ DirectedOn (· ⊆ ·) S ∧
    (∀ T ∈ S, IsVonNBounded ℂ (toWeakSpace ℂ E '' T)) ∧
    ∀ T ∈ S, ∀ c : ℂ, c ≠ 0 → ∃ U ∈ S, c • T ⊆ U

/-- Paper: §C.2.2.1, p. 844. The sets of a polar bornology are exactly the subsets
of members of a polar testing family that covers the space. -/
def IsPolarBornology {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    (B : Set (Set E)) : Prop :=
  ∃ S : Set (Set E), IsPolarTestingFamily S ∧ ⋃₀ S = univ ∧ B = {T | ∃ U ∈ S, T ⊆ U}

/-- Paper: §C.2.2.1, p. 844. The downward closure of a covering testing family gives
the bounded sets of a bornology in Mathlib's sense. -/
theorem IsPolarBornology.exists_bornology {B : Set (Set E)} (hB : IsPolarBornology B) :
    ∃ b : Bornology E, ∀ T : Set E, @Bornology.IsBounded E b T ↔ T ∈ B := by
  obtain ⟨S, ⟨hne, hdir, _, _⟩, hcover, rfl⟩ := hB
  refine ⟨Bornology.ofBounded {T | ∃ U ∈ S, T ⊆ U} ?_ ?_ ?_ ?_,
    fun _ ↦ Bornology.isBounded_ofBounded_iff _⟩
  · obtain ⟨U, hU⟩ := hne
    exact ⟨U, hU, empty_subset U⟩
  · rintro T ⟨U, hU, hTU⟩ V hVT
    exact ⟨U, hU, hVT.trans hTU⟩
  · rintro T₁ ⟨U₁, hU₁, hT₁⟩ T₂ ⟨U₂, hU₂, hT₂⟩
    obtain ⟨U, hU, h₁, h₂⟩ := hdir U₁ hU₁ U₂ hU₂
    exact ⟨U, hU, union_subset (hT₁.trans h₁) (hT₂.trans h₂)⟩
  · intro x
    obtain ⟨U, hU, hx⟩ := sUnion_eq_univ_iff.mp hcover x
    exact ⟨U, hU, singleton_subset_iff.mpr hx⟩

/-- Paper: §C.2.2.1, p. 844. Finite subsets form a polar bornology. -/
theorem isPolarBornology_finite : IsPolarBornology {T : Set E | T.Finite} := by
  refine ⟨{T : Set E | T.Finite}, ?_, sUnion_finite_eq_univ, ?_⟩
  · refine ⟨⟨∅, finite_empty⟩, ?_, ?_, ?_⟩
    · intro T hT U hU
      exact ⟨T ∪ U, Set.Finite.union hT hU, subset_union_left, subset_union_right⟩
    · intro T hT
      exact (Set.Finite.image (toWeakSpace ℂ E) hT).isVonNBounded
    · intro T hT c _
      exact ⟨c • T, Set.Finite.smul_set hT, Subset.rfl⟩
  · ext T
    exact ⟨fun hT ↦ ⟨T, hT, Subset.rfl⟩, fun ⟨U, hU, hTU⟩ ↦ Set.Finite.subset hU hTU⟩

/-- Paper: §C.2.2.1, p. 844. Precompact subsets form a polar bornology. -/
theorem isPolarBornology_precompact :
    IsPolarBornology {T : Set E | IsPrecompactInCompletion T} := by
  let S : Set (Set E) := {T | IsPrecompactInCompletion T}
  have hpre (T : Set E) : T ∈ S ↔ TotallyBounded T :=
    isPrecompactInCompletion_iff_totallyBounded T
  refine ⟨S, ⟨⟨∅, (hpre ∅).2 totallyBounded_empty⟩, ?_, ?_, ?_⟩, ?_, ?_⟩
  · exact directedOn_of_sup_mem fun A B hA hB ↦
      (hpre (A ∪ B)).2 (((hpre A).1 hA).union ((hpre B).1 hB))
  · intro T hT
    exact (((hpre T).1 hT).isVonNBounded ℂ).image (toWeakSpaceCLM ℂ E)
  · intro T hT c _
    refine ⟨c • T, (hpre (c • T)).2 ?_, Subset.rfl⟩
    rw [← Set.image_smul]
    exact ((hpre T).1 hT).image
      ((uniformContinuousConstSMul_of_continuousConstSMul ℂ E).uniformContinuous_const_smul c)
  · exact sUnion_eq_univ_iff.mpr fun x ↦
      ⟨{x}, (hpre {x}).2 (totallyBounded_singleton x), mem_singleton x⟩
  · change S = {T | ∃ U ∈ S, T ⊆ U}
    ext T
    exact ⟨fun hT ↦ ⟨T, hT, Subset.rfl⟩,
      fun ⟨U, hU, hTU⟩ ↦ (hpre T).2 (TotallyBounded.subset hTU ((hpre U).1 hU))⟩

/-- Paper: §C.2.2.1, p. 844. Von Neumann bounded subsets form a polar bornology. -/
theorem isPolarBornology_bounded : IsPolarBornology {T : Set E | IsVonNBounded ℂ T} := by
  refine ⟨{T : Set E | IsVonNBounded ℂ T}, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · exact ⟨∅, isVonNBounded_empty ℂ E⟩
  · exact directedOn_of_sup_mem fun _ _ ↦ IsVonNBounded.union
  · intro T hT
    exact IsVonNBounded.image hT (toWeakSpaceCLM ℂ E)
  · intro T hT c _
    exact ⟨c • T, IsVonNBounded.image hT (c • ContinuousLinearMap.id ℂ E), Subset.rfl⟩
  · exact sUnion_eq_univ_iff.mpr fun x ↦ ⟨{x}, isVonNBounded_singleton x, mem_singleton x⟩
  · ext T
    change IsVonNBounded ℂ T ↔ ∃ U, IsVonNBounded ℂ U ∧ T ⊆ U
    exact ⟨fun hT ↦ ⟨T, hT, Subset.rfl⟩, fun ⟨_, hU, hTU⟩ ↦ hU.subset hTU⟩

/-- Paper: §C.2.2.1, p. 844. Enlarge a testing family by all finite unions of
nonzero scalar multiples of its members. -/
def polarTestingHull (S : Set (Set E)) : Set (Set E) :=
  {T | ∃ A : Finset (ℂˣ × S), T = ⋃ a ∈ A, (a.1 : ℂ) • (a.2 : Set E)}

/-- Paper: §C.2.2.1, p. 844. Finite unions of rescaled bounded tests form a directed,
scalar-stable testing family. -/
theorem isPolarTestingFamily_hull (S : Set (Set E)) (hb : ∀ T ∈ S, IsVonNBounded ℂ T) :
    IsPolarTestingFamily (polarTestingHull S) := by
  classical
  refine ⟨⟨∅, ⟨∅, by simp⟩⟩, directedOn_of_sup_mem ?_, ?_, ?_⟩
  · rintro _ _ ⟨A, rfl⟩ ⟨D, rfl⟩
    refine ⟨A ∪ D, ?_⟩
    change (⋃ a ∈ (A : Set (ℂˣ × S)), _) ∪ (⋃ a ∈ (D : Set (ℂˣ × S)), _) =
      ⋃ a ∈ ((A ∪ D : Finset (ℂˣ × S)) : Set (ℂˣ × S)), _
    rw [Finset.coe_union, Set.biUnion_union]
  · rintro _ ⟨A, rfl⟩
    apply IsVonNBounded.image _ (toWeakSpaceCLM ℂ E)
    apply (isVonNBounded_biUnion A.finite_toSet).2
    intro a _
    exact (hb _ a.2.property).image ((a.1 : ℂ) • ContinuousLinearMap.id ℂ E)
  · rintro _ ⟨A, rfl⟩ c hc
    let e : ℂˣ × S → ℂˣ × S := fun a ↦ (Units.mk0 c hc * a.1, a.2)
    refine ⟨_, ⟨A.image e, rfl⟩, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨a, ha, hx⟩ := mem_iUnion₂.mp hx
    refine mem_iUnion₂.mpr ⟨e a, Finset.mem_image_of_mem e ha, ?_⟩
    exact (mul_smul c (a.1 : ℂ) (a.2 : Set E)).symm ▸ smul_mem_smul_set hx

/-- Paper: §C.2.2.1, p. 844. Closing the family of Definition C.2.1.5 under finite
unions and nonzero rescaling gives the same topology on continuous linear maps. -/
theorem uniformConvergenceCLM_polarTestingHull {F : Type*} [AddCommGroup F] [Module ℂ F]
    [UniformSpace F] [IsUniformAddGroup F] [PolynormableSpace ℂ F] [T2Space F]
    (S : Set (Set E)) (hb : ∀ T ∈ S, IsVonNBounded ℂ T)
    (hdense : Dense (Submodule.span ℂ (⋃₀ S) : Set E)) :
    (inferInstance : TopologicalSpace (E →Lᵤ[ℂ, polarTestingHull S] F)) =
      (inferInstance : TopologicalSpace (E →Lᵤ[ℂ, S] F)) := by
  let H := polarTestingHull S
  apply le_antisymm
  · apply UniformConvergenceCLM.topologicalSpace_mono (RingHom.id ℂ) F
    intro T hT
    exact ⟨{(1, ⟨T, hT⟩)}, by simp⟩
  · apply continuous_id_iff_le.mp
    let f : (E →Lᵤ[ℂ, S] F) →ₗ[ℂ] (E →Lᵤ[ℂ, H] F) := LinearMap.id
    apply continuous_of_tendsto_nhds_zero f
    have hH := isPolarTestingFamily_hull S hb
    have hbasis := UniformConvergenceCLM.hasBasis_nhds_zero (RingHom.id ℂ) F H hH.1 hH.2.1
    refine hbasis.tendsto_right_iff.mpr ?_
    rintro ⟨T, V⟩ ⟨⟨A, rfl⟩, hV⟩
    have htest : ∀ᶠ g : E →Lᵤ[ℂ, S] F in 𝓝 0, ∀ a ∈ A,
        MapsTo g (a.2 : Set E) ((fun z : F ↦ (a.1 : ℂ) • z) ⁻¹' V) := by
      refine A.eventually_all.mpr fun a _ ↦ ?_
      apply UniformConvergenceCLM.eventually_nhds_zero_mapsTo (RingHom.id ℂ) a.2.property
      have hc : Continuous (fun z : F ↦ (a.1 : ℂ) • z) := by
        let : ContinuousSMul ℂ F := PolynormableSpace.continuousSMul ℂ F
        exact continuous_const_smul _
      exact hc.continuousAt.preimage_mem_nhds (by simpa only [smul_zero] using hV)
    filter_upwards [htest] with g hg x hx
    obtain ⟨a, ha, y, hy, rfl⟩ := mem_iUnion₂.mp hx
    change g ((a.1 : ℂ) • y) ∈ V
    rw [map_smul]
    exact hg a ha hy

/-- Paper: §C.2.2.1, p. 844. The scaled coordinate functionals on ℓ² converge uniformly to
zero on every finite set of finitely supported vectors. They all take the value one on
the vector with coordinates `2⁻ʲ`. -/
theorem scaledCoordinateFunctionals_finiteTests :
    let H := lp (fun _ : ℕ+ ↦ ℂ) 2
    let T (n : ℕ+) : H →L[ℂ] ℂ := (2 : ℂ) ^ (n : ℕ) • lp.evalCLM ℂ _ 2 n
    (∀ S : Set H, S.Finite → (∀ x ∈ S, (Function.support (fun j ↦ x j)).Finite) →
      TendstoUniformlyOn (fun n x ↦ T n x) 0 atTop S) ∧
      ∃ u : H, (∀ j, u j = ((2 : ℂ) ^ (j : ℕ))⁻¹) ∧ ∀ n, T n u = 1 := by
  dsimp only
  have hT (n : ℕ+) (x : lp (fun _ : ℕ+ ↦ ℂ) 2) :
      ((2 : ℂ) ^ (n : ℕ) • lp.evalCLM ℂ _ 2 n) x = (2 : ℂ) ^ (n : ℕ) * x n := rfl
  constructor
  · intro S hS hsupp
    have hfin := hS.biUnion hsupp
    obtain ⟨m, hm⟩ := hfin.bddAbove
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    have hm' : m < Nat.succPNat (m : ℕ) := Nat.lt_succ_self _
    filter_upwards [eventually_ge_atTop (Nat.succPNat (m : ℕ))] with n hn x hx
    have hzero : x n = 0 := by
      by_contra hne
      exact (hm'.trans_le hn).not_ge (hm (mem_iUnion₂.mpr ⟨x, hx, hne⟩))
    simpa only [hT, hzero, mul_zero, Pi.zero_apply, dist_self] using hε
  · let u : ℕ+ → ℂ := fun j ↦ ((2 : ℂ) ^ (j : ℕ))⁻¹
    have hsum : Summable (fun n : ℕ ↦ ((1 : ℝ) / 4) ^ n) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    have hu : Memℓp u 2 := by
      apply memℓp_gen
      have h := hsum.comp_injective PNat.coe_injective
      refine h.congr fun j ↦ ?_
      change ((1 : ℝ) / 4) ^ (j : ℕ) = ‖u j‖ ^ (2 : ENNReal).toReal
      rw [show (2 : ENNReal).toReal = 2 by norm_num, Real.rpow_two]
      rw [show ‖u j‖ = ((1 : ℝ) / 2) ^ (j : ℕ) by
        simp [u, norm_inv, norm_pow, div_eq_mul_inv, inv_pow]]
      rw [pow_right_comm]
      norm_num
    refine ⟨⟨u, hu⟩, fun _ ↦ rfl, fun n ↦ ?_⟩
    rw [hT]
    exact mul_inv_cancel₀ (pow_ne_zero _ (by norm_num))

/-- Paper: (C.2.2.4), p. 845. A linear functional is continuous precisely when it belongs
to the absolute polar of some member of a given zero-neighborhood basis. -/
theorem continuous_iff_mem_polar_of_basis {ι : Type*} {p : ι → Prop} {U : ι → Set E}
    (hU : (𝓝 0).HasBasis p U) (l : Module.Dual ℂ E) :
    Continuous l ↔ ∃ i, p i ∧ l ∈ (Module.Dual.eval ℂ E).polar (U i) := by
  constructor
  · intro hl
    have h : l ⁻¹' Metric.closedBall 0 1 ∈ 𝓝 (0 : E) :=
      hl.continuousAt.preimage_mem_nhds (by simpa using Metric.closedBall_mem_nhds (0 : ℂ) one_pos)
    obtain ⟨i, hi, hsub⟩ := hU.mem_iff.1 h
    refine ⟨i, hi, (LinearMap.polar_mem_iff _ _ _).2 fun x hx ↦ ?_⟩
    simpa using hsub hx
  · rintro ⟨i, hi, hl⟩
    have hp : Continuous ((normSeminorm ℂ ℂ).comp l) := by
      refine Seminorm.continuous' (r := 1) (Filter.mem_of_superset (hU.mem_of_mem hi) ?_)
      intro x hx
      simpa [Seminorm.mem_closedBall] using (LinearMap.polar_mem_iff _ _ _).1 hl x hx
    refine continuous_of_continuousAt_zero l ?_
    rw [ContinuousAt, map_zero, tendsto_zero_iff_norm_tendsto_zero]
    have h := hp.tendsto 0
    rw [map_zero] at h
    exact h

end Bornologies

section Duality

open scoped ComplexOrder

variable {E F : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
variable (B : E →ₗ[ℂ] F →ₗ[ℂ] ℂ)

/-- Paper: Theorem C.2.2.1, p. 845. For a separating bilinear pairing the absolute bipolar
of a set is the weak closure of the convex circled hull after adjoining zero. The displayed
formula also applies to the empty set. -/
theorem bipolar_eq_weakClosure_absConvexHull [TopologicalSpace E] [PolynormableSpace ℂ E]
    [T2Space E] [TopologicalSpace F] [PolynormableSpace ℂ F] [T2Space F]
    (hB : B.Nondegenerate) (A : Set E) :
    B.flip.polar (B.polar A) =
      closure (X := WeakBilin B) (absConvexHull ℂ (insert 0 A)) := by
  let C : Set (WeakBilin B) := closure (X := WeakBilin B) (absConvexHull ℂ (insert 0 A))
  have hsub : insert 0 A ⊆ C := subset_absConvexHull.trans (subset_closure (X := WeakBilin B))
  apply Subset.antisymm
  · intro x hx
    by_contra hxC
    let : Module ℝ (WeakBilin B) := Module.restrictScalars ℝ ℂ _
    let : IsScalarTower ℝ ℂ (WeakBilin B) := IsScalarTower.restrictScalars ℝ ℂ _
    let : LocallyConvexSpace ℝ (WeakBilin B) := B.weakBilin_withSeminorms.toLocallyConvexSpace
    have hC : AbsConvex ℂ C := AbsConvex.closure (E := WeakBilin B) absConvex_absConvexHull
    obtain ⟨f, r, hfr, hrx⟩ := RCLike.geometric_hahn_banach_closed_point (𝕜 := ℂ)
      (E := WeakBilin B) (hC.2.lift ℝ) isClosed_closure hxC
    obtain ⟨y, hy⟩ := (B.rightDualEquiv hB.2).surjective f
    change WeakBilin.eval B y = f at hy
    subst f
    -- Rotate each pairing value on C to the nonnegative real axis.
    have hnorm (z : WeakBilin B) (hz : z ∈ C) : ‖B z y‖ < r := by
      obtain ⟨c, hc, hcz⟩ := RCLike.exists_norm_eq_mul_self (B z y)
      have h := hfr (c • z) (balanced_iff_smul_mem.mp hC.1 hc.le hz)
      rw [map_smul, smul_eq_mul] at h
      change RCLike.re (c * B z y) < r at h
      simpa only [← hcz, RCLike.ofReal_re] using h
    have hr : 0 < r := (norm_nonneg _).trans_lt (hnorm 0 (hsub (mem_insert _ _)))
    have hscale (z : E) : ‖B z ((r : ℂ)⁻¹ • y)‖ = ‖B z y‖ / r := by
      rw [map_smul, smul_eq_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hr, div_eq_inv_mul]
    have hy' : (r : ℂ)⁻¹ • y ∈ B.polar A := by
      intro z hz
      rw [hscale, div_le_iff₀ hr, one_mul]
      exact (hnorm z (hsub (mem_insert_of_mem _ hz))).le
    have hbound := hx _ hy'
    change ‖B x ((r : ℂ)⁻¹ • y)‖ ≤ 1 at hbound
    rw [hscale, div_le_iff₀ hr, one_mul] at hbound
    change r < (B x y).re at hrx
    exact (hrx.trans_le (Complex.re_le_norm _)).not_ge hbound
  · exact closure_minimal (X := WeakBilin B)
      (absConvexHull_min (insert_subset (B.flip.zero_mem_polar _) (B.subset_bipolar A))
        (LinearMap.polar_AbsConvex _)) (B.flip.polar_isClosed (B.polar A))

/-- Paper: §C.2.2.1, p. 844. The absolute polar of a set absorbs the opposite space
exactly when the set is bounded for the weak topology of the pairing. -/
theorem absorbent_polar_iff_weakly_bounded (A : Set E) :
    Absorbent ℂ (B.polar A) ↔ IsVonNBounded (E := WeakBilin B) ℂ A := by
  have hweak := WithSeminorms.isVonNBounded_iff_seminorm_bounded (E := WeakBilin B)
    (s := A) B.weakBilin_withSeminorms
  refine Iff.trans ?_ hweak.symm
  change Absorbent ℂ (B.polar A) ↔ ∀ y : F, ∃ r > 0, ∀ x ∈ A, ‖B x y‖ < r
  constructor
  · intro h y
    obtain ⟨r, hr⟩ := absorbs_iff_norm.mp (h y)
    let c : ℂ := (max r 1 : ℝ)
    have hc : ‖c‖ = max r 1 := Complex.norm_of_nonneg (zero_le_one.trans (le_max_right _ _))
    have hy := hr c (hc ▸ le_max_left r 1) (mem_singleton y)
    obtain ⟨z, hz, rfl⟩ := hy
    refine ⟨‖c‖ + 1, by positivity, fun x hx ↦ ?_⟩
    rw [map_smul, norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg c) (hz x hx)).trans_lt (lt_add_one _)
  · intro h y
    obtain ⟨r, hr, hbound⟩ := h y
    refine absorbs_iff_norm.mpr ⟨r, fun c hc ↦ singleton_subset_iff.mpr ?_⟩
    have hcn : 0 < ‖c‖ := hr.trans_le hc
    rw [mem_smul_set_iff_inv_smul_mem₀ (norm_pos_iff.mp hcn)]
    intro x hx
    rw [map_smul, norm_smul, norm_inv, ← div_eq_inv_mul, div_le_iff₀ hcn, one_mul]
    exact (hbound x hx).le.trans hc

/-- Paper: §C.2.2.1, p. 845. A weakly bounded test set defines a seminorm by taking the
supremum of the absolute values of the pairing over that set. -/
def polarSeminorm (A : {A : Set F // IsVonNBounded (E := WeakBilin B.flip) ℂ A}) :
    Seminorm ℂ E :=
  ⨆ y : A.val, (normSeminorm ℂ ℂ).comp (B.flip (y : F))

/-- Paper: §C.2.2.1, p. 845. The empty test gives the zero seminorm. -/
theorem polarSeminorm_empty :
    polarSeminorm B ⟨∅, isVonNBounded_empty ℂ (WeakBilin B.flip)⟩ = 0 := by
  let : IsEmpty (↥(∅ : Set F)) := ⟨fun y ↦ y.property⟩
  change (⨆ y : (∅ : Set F), (normSeminorm ℂ ℂ).comp (B.flip (y : F))) = 0
  rw [iSup_of_empty', Seminorm.sSup_empty, Seminorm.bot_eq_zero]

/-- Paper: §C.2.2.1, p. 845. The closed unit ball of the seminorm of a weakly bounded set
is exactly its absolute polar. -/
theorem polarSeminorm_closedUnitBall
    (A : {A : Set F // IsVonNBounded (E := WeakBilin B.flip) ℂ A}) :
    (polarSeminorm B A).closedBall 0 1 = B.flip.polar A.val := by
  have hbounded : BddAbove (range fun y : A.val ↦ (normSeminorm ℂ ℂ).comp (B.flip (y : F))) := by
    apply Seminorm.bddAbove_range_iff.mpr
    intro x
    obtain ⟨r, hr⟩ := (NormedSpace.image_isVonNBounded_iff ℂ).mp
      (A.property.image (WeakBilin.eval B.flip x))
    exact ⟨r, forall_mem_range.mpr fun y ↦ hr (y : F) y.property⟩
  rw [polarSeminorm, Seminorm.closedBall_iSup hbounded 0 one_pos]
  ext x
  simp only [mem_iInter, Seminorm.mem_closedBall_zero, LinearMap.polar_mem_iff,
    Seminorm.comp_apply, coe_normSeminorm]
  exact ⟨fun h y hy ↦ h ⟨y, hy⟩, fun h y ↦ h y y.property⟩

/-- Paper: §C.2.2.1, p. 845. The polar topology on E tests the functions
y ↦ B(x,y) for uniform convergence on the chosen subsets of F. -/
@[instance_reducible]
def polarTopology (S : Set (Set F)) : TopologicalSpace E :=
  TopologicalSpace.induced (fun x ↦ UniformOnFun.ofFun S (fun y ↦ B x y))
    (UniformOnFun.topologicalSpace F ℂ S)

/-- Paper: §C.2.2.1, p. 844. Testing a pairing on finite subsets gives its weak topology. -/
theorem polarTopology_finite_eq_weak :
    polarTopology B {A | A.Finite} = WeakBilin.instTopologicalSpace B := by
  rw [polarTopology, (UniformOnFun.isEmbedding_toFun_finite F ℂ).eq_induced, induced_compose]
  rfl

section PolarBasis

variable (S : Set (Set F)) (hB : B.Nondegenerate) (hne : S.Nonempty)
  (hdir : DirectedOn (· ⊆ ·) S) (hb : ∀ T ∈ S, IsVonNBounded (E := WeakBilin B.flip) ℂ T)

include hB hne hdir hb

omit hB hne hdir hb in
/-- Positive dilations of a polar replace the unit bound by the dilation factor. -/
private theorem mem_real_smul_polar_iff (T : Set F) (r : ℝ) (hr : 0 < r) (x : E) :
    x ∈ (r : ℂ) • B.flip.polar T ↔ ∀ y ∈ T, ‖B x y‖ ≤ r := by
  have hne' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  rw [mem_smul_set_iff_inv_smul_mem₀ hne']
  change (∀ y ∈ T, ‖B ((r : ℂ)⁻¹ • x) y‖ ≤ 1) ↔ _
  simp_rw [map_smul B, LinearMap.smul_apply, norm_smul, norm_inv, Complex.norm_of_nonneg hr.le,
    ← div_eq_inv_mul, div_le_iff₀ hr, one_mul]

/-- Paper: §C.2.2.1, p. 845. Positive dilations of polars of members of the directed
testing family form a neighborhood basis at zero. -/
theorem polarTopology_zero_basis_smul :
    (@nhds E (polarTopology B S) 0).HasBasis
      (fun a : Set F × ℝ ↦ a.1 ∈ S ∧ 0 < a.2)
      (fun a ↦ (a.2 : ℂ) • B.flip.polar a.1) := by
  let ev (x : E) := UniformOnFun.ofFun S (B x)
  change (@nhds E (TopologicalSpace.induced ev _) 0).HasBasis _ _
  have he : ev 0 = 0 := by
    simp only [ev, map_zero]
    rfl
  rw [nhds_induced, he]
  have H := (uniformOnFun_zero_basis S hne hdir
    (Metric.nhds_basis_closedBall (x := (0 : ℂ)))).comap ev
  refine H.congr (fun _ ↦ Iff.rfl) ?_
  rintro ⟨T, r⟩ ⟨_, hr⟩
  ext x
  change (∀ y ∈ T, B x y ∈ Metric.closedBall 0 r) ↔ x ∈ (r : ℂ) • B.flip.polar T
  rw [mem_real_smul_polar_iff B T r hr x]
  simp only [mem_closedBall_zero_iff]

/-- Paper: §C.2.2.1, p. 845. If each nonzero scalar multiple of a test lies in a
test, the polars themselves form a neighborhood basis at zero. -/
theorem polarTopology_zero_basis
    (hscalar : ∀ T ∈ S, ∀ c : ℂ, c ≠ 0 → ∃ U ∈ S, c • T ⊆ U) :
    (@nhds E (polarTopology B S) 0).HasBasis (· ∈ S) B.flip.polar := by
  refine (polarTopology_zero_basis_smul B S hB hne hdir hb).to_hasBasis ?_ ?_
  · rintro ⟨T, r⟩ ⟨hT, hr⟩
    have hn : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    obtain ⟨U, hU, hsub⟩ := hscalar T hT (r : ℂ)⁻¹ (inv_ne_zero hn)
    refine ⟨U, hU, fun x hx ↦ (mem_real_smul_polar_iff B T r hr x).2 fun y hy ↦ ?_⟩
    have h := hx _ (hsub (smul_mem_smul_set hy))
    change ‖B x ((r : ℂ)⁻¹ • y)‖ ≤ 1 at h
    rwa [map_smul, norm_smul, norm_inv, Complex.norm_of_nonneg hr.le, ← div_eq_inv_mul,
      div_le_iff₀ hr, one_mul] at h
  · intro T hT
    refine ⟨(T, 1), ⟨hT, one_pos⟩, ?_⟩
    change ((1 : ℝ) : ℂ) • B.flip.polar T ⊆ B.flip.polar T
    simp

/-- Paper: §C.2.2.1, p. 845. The polar topology is Hausdorff exactly when the
union of the tests separates points of E. -/
theorem polarTopology_t2Space_iff :
    @T2Space E (polarTopology B S) ↔ ∀ x : E, (∀ y ∈ ⋃₀ S, B x y = 0) → x = 0 := by
  let : TopologicalSpace E := polarTopology B S
  let ev (x : E) (T : S) := UniformFun.ofFun (fun y : (T : Set F) ↦ B x y)
  have hind : IsInducing ev :=
    UniformOnFun.isUniformInducing_pi_restrict.isInducing.comp
      (show IsInducing (fun x : E ↦ UniformOnFun.ofFun S (B x)) from ⟨rfl⟩)
  constructor
  · intro hT x hx
    let : T2Space E := hT
    apply hind.injective
    funext T
    apply UniformFun.ofFun.injective
    funext y
    change B x y = B 0 y
    have hy := hx y (mem_sUnion.mpr ⟨T, T.property, y.property⟩)
    simpa only [map_zero, LinearMap.zero_apply] using hy
  · intro hsep
    refine (IsEmbedding.mk hind fun x z h ↦ sub_eq_zero.mp (hsep (x - z) ?_)).t2Space
    intro y hy
    obtain ⟨T, hT, hyT⟩ := mem_sUnion.mp hy
    have heq := congrFun (UniformFun.ofFun.injective (congrFun h ⟨T, hT⟩)) ⟨y, hyT⟩
    change B x y = B z y at heq
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero.mpr heq]

end PolarBasis

/-- Paper: §C.2.2.2, p. 846. A topology on E is consistent with the pairing if its
continuous linear functionals are exactly the evaluations against elements of F. -/
def IsConsistentWithDuality (t : TopologicalSpace E) : Prop :=
  ∀ l : Module.Dual ℂ E, @Continuous E ℂ t _ l ↔ l ∈ range B.flip

/-- Paper: §C.2.2.2, p. 846. The weak topology of a separating pairing is consistent. -/
theorem weakTopology_isConsistentWithDuality (hB : B.Nondegenerate) :
    IsConsistentWithDuality B (WeakBilin.instTopologicalSpace B) := by
  intro l
  constructor
  · intro hl
    obtain ⟨y, hy⟩ := LinearMap.dualEmbedding_surjective B
      (⟨l, hl⟩ : StrongDual ℂ (WeakBilin B))
    refine ⟨y, LinearMap.ext fun x ↦ ?_⟩
    exact congrArg (fun φ : StrongDual ℂ (WeakBilin B) ↦ φ x) hy
  · rintro ⟨y, rfl⟩
    exact WeakBilin.eval_continuous B y

/-- Paper: §C.2.2.2, p. 846. The Mackey topology on E is uniform convergence on the
convex circled subsets of F which are compact for the opposite weak topology. -/
@[instance_reducible]
def mackeyTopology : TopologicalSpace E :=
  polarTopology B {A | AbsConvex ℂ A ∧ IsCompact (X := WeakBilin B.flip) A}

/-- For a consistent topology, the elements of the paired space dominated by a continuous
seminorm form a weakly compact set. -/
private theorem isCompact_dualSeminormBall [t : TopologicalSpace E] [PolynormableSpace ℂ E]
    (h : IsConsistentWithDuality B t) (p : Seminorm ℂ E) (hp : Continuous p) :
    IsCompact (X := WeakBilin B.flip) {y | ∀ x, ‖B x y‖ ≤ p x} := by
  let D : Set (E → ℂ) := univ.pi fun x ↦ Metric.closedBall 0 (p x)
  let ev : WeakBilin B.flip → (E → ℂ) := fun y x ↦ B x y
  have hD : IsCompact D := isCompact_univ_pi fun _ ↦ isCompact_closedBall _ _
  have hev : IsInducing ev := ⟨rfl⟩
  apply hev.isCompact_iff.mpr
  have himage : ev '' {y | ∀ x, ‖B x y‖ ≤ p x} =
      D ∩ range ((↑) : Module.Dual ℂ E → E → ℂ) := by
    ext f
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨fun x _ ↦ mem_closedBall_zero_iff.mpr (hy x), ⟨B.flip y, rfl⟩⟩
    · rintro ⟨hf, l, rfl⟩
      have hb (x : E) : ‖l x‖ ≤ p x := mem_closedBall_zero_iff.mp (hf x (mem_univ x))
      have hl : Continuous l := by
        let : IsTopologicalAddGroup E := PolynormableSpace.isTopologicalAddGroup ℂ E
        apply WithSeminorms.continuous_of_continuous_comp (norm_withSeminorms ℂ ℂ) l
        exact fun _ ↦ Seminorm.continuous_of_le hp hb
      obtain ⟨y, rfl⟩ := (h l).mp hl
      exact ⟨y, hb, rfl⟩
  rw [himage]
  exact hD.inter_right (LinearMap.isClosed_range_coe E ℂ (RingHom.id ℂ))

/-- Under a consistent topology, each continuous seminorm is attained by evaluating against
an absolutely convex weakly compact set of the paired space. -/
private theorem exists_mackeyDisk [t : TopologicalSpace E] [PolynormableSpace ℂ E]
    (h : IsConsistentWithDuality B t) (p : Seminorm ℂ E) (hp : Continuous p) :
    ∃ A : Set F, AbsConvex ℂ A ∧ IsCompact (X := WeakBilin B.flip) A ∧
      ∀ x : E, ∃ y ∈ A, ‖B x y‖ = p x := by
  let A : Set F := {y | ∀ x, ‖B x y‖ ≤ p x}
  refine ⟨A, ?_, isCompact_dualSeminormBall B h p hp, ?_⟩
  · let q (x : E) : Seminorm ℂ F := (normSeminorm ℂ ℂ).comp (B x)
    have hA : A = ⋂ x, (q x).closedBall 0 (p x) := by
      ext y
      simp [A, q]
    rw [hA]
    exact ⟨balanced_iInter fun x ↦ (q x).balanced_closedBall_zero (p x),
      convex_iInter fun x ↦ convex_RCLike_iff_convex_real.mpr ((q x).convex_closedBall 0 (p x))⟩
  · intro x
    obtain ⟨φ, hφ, hφx⟩ := exists_dual_norm_eq_seminorm p hp x
    obtain ⟨y, hy⟩ := (h φ.toLinearMap).mp φ.continuous
    refine ⟨y, fun z ↦ ?_, ?_⟩
    · rw [← LinearMap.flip_apply B, hy]
      exact hφ z
    · rw [← LinearMap.flip_apply B, hy]
      exact hφx

/-- Weakly compact absolutely convex tests are directed by inclusion. -/
private theorem mackeyTests_directed :
    DirectedOn (· ⊆ ·) {A : Set F | AbsConvex ℂ A ∧ IsCompact (X := WeakBilin B.flip) A} := by
  intro A hA D hD
  rcases A.eq_empty_or_nonempty with rfl | hAn
  · exact ⟨D, hD, empty_subset _, Subset.rfl⟩
  rcases D.eq_empty_or_nonempty with rfl | hDn
  · exact ⟨A, hA, Subset.rfl, empty_subset _⟩
  refine ⟨A + D, ⟨⟨hA.1.1.add hD.1.1, hA.1.2.add hD.1.2⟩, hA.2.add hD.2⟩, ?_, ?_⟩
  · intro y hy
    simpa only [add_zero] using add_mem_add hy (hD.1.1.zero_mem hDn)
  · intro y hy
    simpa only [zero_add] using add_mem_add (hA.1.1.zero_mem hAn) hy

/-- Every Mackey-continuous linear functional is an evaluation against the paired space. -/
private theorem mem_range_flip_of_mackeyContinuous (l : Module.Dual ℂ E)
    (hl : @Continuous _ _ (mackeyTopology B) _ l) : l ∈ range B.flip := by
  let K : Set (Set F) := {A | AbsConvex ℂ A ∧ IsCompact (X := WeakBilin B.flip) A}
  have hzero : ({0} : Set F) ∈ K :=
    ⟨⟨balanced_zero, convex_singleton _⟩, isCompact_singleton⟩
  have hdir : DirectedOn (· ⊆ ·) K := mackeyTests_directed B
  let : TopologicalSpace E := mackeyTopology B
  let ev (x : E) := UniformOnFun.ofFun K (B x)
  have hn : {x : E | ‖l x‖ < 1} ∈ 𝓝 0 := by
    simpa only [map_zero, Metric.ball, dist_zero_right, Set.preimage_ofPred_eq] using
      hl.continuousAt (x := 0).preimage_mem_nhds (Metric.ball_mem_nhds (l 0) one_pos)
  change _ ∈ @nhds _ (TopologicalSpace.induced ev inferInstance) 0 at hn
  rw [nhds_induced] at hn
  obtain ⟨⟨A, ε⟩, ⟨hA, hε⟩, hbound⟩ :=
    ((UniformOnFun.hasBasis_nhds_of_basis F ℂ K (ev 0) ⟨{0}, hzero⟩ hdir
      Metric.uniformity_basis_dist).comap ev).mem_iff.mp hn
  obtain ⟨D, hD, hAD, h0D⟩ := hdir A hA {0} hzero
  let P := (Module.Dual.eval ℂ E).flip
  let j := B.flip
  let : TopologicalSpace F := WeakBilin.instTopologicalSpace B.flip
  have hj : @Continuous F (Module.Dual ℂ E) (WeakBilin.instTopologicalSpace B.flip)
      (WeakBilin.instTopologicalSpace P) j :=
    WeakBilin.continuous_of_continuous_eval P fun x ↦ WeakBilin.eval_continuous B.flip x
  have hP : P.Nondegenerate := ⟨LinearMap.SeparatingLeft.id, LinearMap.SeparatingLeft.eval⟩
  let : TopologicalSpace (Module.Dual ℂ E) := WeakBilin.instTopologicalSpace P
  let : PolynormableSpace ℂ (Module.Dual ℂ E) := P.weakBilin_withSeminorms.toPolynormableSpace
  let : T2Space (WeakBilin P) := (WeakBilin.isEmbedding (B := P) fun _ _ h ↦ h).t2Space
  let : T2Space (Module.Dual ℂ E) := inferInstanceAs (T2Space (WeakBilin P))
  -- The bipolar of the image of the disk is the disk itself in the algebraic dual.
  have heq : P.flip.polar (P.polar (j '' D)) = j '' D := by
    let C : Set (WeakBilin P) := j '' D
    have hzero' : 0 ∈ C := ⟨0, h0D (mem_singleton 0), map_zero j⟩
    have hconv : AbsConvex ℂ C := ⟨hD.1.1.image j, hD.1.2.linear_image j⟩
    have hclosed : IsClosed C := (hD.2.image hj).isClosed
    let : TopologicalSpace E := WeakBilin.instTopologicalSpace P.flip
    let : PolynormableSpace ℂ E := P.flip.weakBilin_withSeminorms.toPolynormableSpace
    let : T2Space E := (WeakBilin.isEmbedding
      (LinearMap.ker_eq_bot.mp (LinearMap.separatingRight_iff_flip_ker_eq_bot.mp hP.2))).t2Space
    calc
      _ = closure (X := WeakBilin P) (absConvexHull ℂ (insert 0 C)) :=
        bipolar_eq_weakClosure_absConvexHull P hP _
      _ = C := by rw [insert_eq_of_mem hzero', hconv.absConvexHull_eq, hclosed.closure_eq]
  let c : ℂ := (ε / 2 : ℝ)
  have hc : ‖c‖ = ε / 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (half_pos hε).le]
  have hcl : c • l ∈ j '' D := by
    rw [← heq]
    intro x hx
    have hxD (y : F) (hy : y ∈ D) : ‖B x y‖ ≤ 1 := hx (j y) (mem_image_of_mem j hy)
    have hl' : ‖l (c • x)‖ < 1 := hbound fun y hy ↦ by
      change dist (B (c • x) y) (B 0 y) < ε
      rw [map_zero B, LinearMap.zero_apply, dist_zero_right, map_smul, LinearMap.smul_apply,
        smul_eq_mul, norm_mul, hc]
      exact (mul_le_of_le_one_right (half_pos hε).le (hxD y (hAD hy))).trans_lt (half_lt_self hε)
    change ‖(c • l) x‖ ≤ 1
    rw [LinearMap.smul_apply, ← map_smul]
    exact hl'.le
  obtain ⟨y, _, hy⟩ := hcl
  have hc₀ : c ≠ 0 := norm_pos_iff.mp (hc ▸ half_pos hε)
  refine ⟨c⁻¹ • y, ?_⟩
  change B.flip y = c • l at hy
  rw [map_smul, hy, inv_smul_smul₀ hc₀]

/-- Paper: Mackey–Arens Theorem (§C.2.2.2), p. 846. A Hausdorff locally convex topology on E
is consistent exactly when it is finer than the weak topology and coarser than the Mackey
topology. In Lean's order on topologies the finer topology is the smaller element. -/
theorem isConsistentWithDuality_iff_mackey_le_le_weak (hB : B.Nondegenerate)
    [t : TopologicalSpace E] [PolynormableSpace ℂ E] [T2Space E] :
    IsConsistentWithDuality B t ↔
      mackeyTopology B ≤ t ∧ t ≤ WeakBilin.instTopologicalSpace B := by
  constructor
  · intro h
    refine ⟨?_, continuous_id_iff_le.mp (WeakBilin.continuous_of_continuous_eval B fun y ↦
      (h (B.flip y)).mpr (mem_range_self y))⟩
    let K : Set (Set F) := {A | AbsConvex ℂ A ∧ IsCompact (X := WeakBilin B.flip) A}
    let ev (x : E) := UniformOnFun.ofFun K (B x)
    let : IsTopologicalAddGroup E := PolynormableSpace.isTopologicalAddGroup ℂ E
    apply continuous_id_iff_le.mp
    apply (@continuous_iff_continuousAt E E (mackeyTopology B) t id).mpr
    intro x
    suffices hx : Tendsto (fun z : E ↦ z - x) (@nhds E (mackeyTopology B) x) (𝓝 0) by
      change Tendsto (fun z : E ↦ z) (@nhds E (mackeyTopology B) x) (@nhds E t x)
      simpa only [sub_add_cancel, zero_add] using hx.add_const x
    change Tendsto _ (@nhds E (TopologicalSpace.induced ev inferInstance) x) _
    rw [nhds_induced]
    refine (PolynormableSpace.hasBasis_zero_ball ℂ E).tendsto_right_iff.mpr fun p hp ↦ ?_
    obtain ⟨A, hA, hcompact, hattain⟩ := exists_mackeyDisk B h p hp
    have hnear := UniformOnFun.gen_mem_nhds ℂ K (ev x) (s := A) ⟨hA, hcompact⟩
      (Metric.uniformity_basis_dist.mem_iff.mpr ⟨1, one_pos, Subset.rfl⟩)
    filter_upwards [preimage_mem_comap hnear] with z hz
    obtain ⟨y, hy, hEq⟩ := hattain (z - x)
    have hlt : dist (B x y) (B z y) < 1 := hz y hy
    rw [dist_comm, dist_eq_norm, ← LinearMap.sub_apply, ← map_sub, hEq] at hlt
    exact p.mem_ball_zero.mpr hlt
  · rintro ⟨hM, hw⟩ l
    exact ⟨fun hl ↦ mem_range_flip_of_mackeyContinuous B l
        (@Continuous.comp E E ℂ (mackeyTopology B) t _ id l hl (continuous_id_iff_le.mpr hM)),
      fun hl ↦ @Continuous.comp E E ℂ t (WeakBilin.instTopologicalSpace B) _ id l
        ((weakTopology_isConsistentWithDuality B hB l).mpr hl) (continuous_id_iff_le.mpr hw)⟩

/-- Paper: §C.2.2.2, p. 846. A subset of a Hausdorff locally convex space is
bounded exactly when its image in the weak topology is bounded. -/
theorem isVonNBounded_iff_weak [TopologicalSpace E] [PolynormableSpace ℂ E] [T2Space E]
    (A : Set E) : IsVonNBounded ℂ A ↔ IsVonNBounded ℂ (toWeakSpace ℂ E '' A) := by
  refine ⟨fun h ↦ h.image (toWeakSpaceCLM ℂ E), fun h ↦ isVonNBounded_of_dual_bounded ?_⟩
  intro f
  let ev : WeakSpace ℂ E →L[ℂ] ℂ := WeakBilin.eval (topDualPairing ℂ E).flip f
  obtain ⟨C, hC⟩ := (NormedSpace.image_isVonNBounded_iff ℂ).mp (h.image ev)
  exact ⟨C, fun x hx ↦ hC _ (mem_image_of_mem (toWeakSpace ℂ E) hx)⟩

/-- The p-th power of the quasi-norm gives a metric for `0 < p < 1`. -/
private theorem exists_lp_quasinorm_metric (p : ENNReal) (hp : 0 < p) (hp' : p < 1) :
    ∃ m : MetricSpace (lp (fun _ : ℕ ↦ ℂ) p),
      ∀ x y, m.dist x y = ‖x - y‖ ^ p.toReal := by
  let X := lp (fun _ : ℕ ↦ ℂ) p
  have hp₀ : 0 < p.toReal := ENNReal.toReal_pos hp.ne' (hp'.trans ENNReal.one_lt_top).ne
  have hp₁ : p.toReal ≤ 1 := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top hp'.le
  let d (x y : X) := ‖x - y‖ ^ p.toReal
  have htriangle (x y z : X) : d x z ≤ d x y + d y z := by
    change ‖x - z‖ ^ p.toReal ≤ ‖x - y‖ ^ p.toReal + ‖y - z‖ ^ p.toReal
    rw [← ((lp.hasSum_norm hp₀ (x - y)).add (lp.hasSum_norm hp₀ (y - z))).tsum_eq,
      lp.norm_rpow_eq_tsum hp₀ (x - z)]
    refine Summable.tsum_le_tsum ?_ (lp.memℓp _ |>.summable hp₀)
      ((lp.memℓp _ |>.summable hp₀).add (lp.memℓp _ |>.summable hp₀))
    intro i
    change ‖x i - z i‖ ^ p.toReal ≤ ‖x i - y i‖ ^ p.toReal + ‖y i - z i‖ ^ p.toReal
    rw [← sub_add_sub_cancel (x i) (y i) (z i)]
    exact (Real.rpow_le_rpow (norm_nonneg _) (norm_add_le _ _) hp₀.le).trans
      (Real.rpow_add_le_add_rpow (norm_nonneg _) (norm_nonneg _) hp₀.le hp₁)
  let m : MetricSpace X :=
    { dist := d
      dist_self := fun x ↦ by
        change ‖x - x‖ ^ p.toReal = 0
        rw [sub_self, lp.norm_zero, Real.zero_rpow hp₀.ne']
      dist_comm := fun x y ↦ by
        change ‖x - y‖ ^ p.toReal = ‖y - x‖ ^ p.toReal
        rw [← neg_sub x y, lp.norm_neg]
      dist_triangle := htriangle
      eq_of_dist_eq_zero := fun {x y} h ↦ by
        change ‖x - y‖ ^ p.toReal = 0 at h
        rw [Real.rpow_eq_zero (lp.norm_nonneg' _) hp₀.ne', lp.norm_eq_zero_iff] at h
        exact sub_eq_zero.mp h }
  exact ⟨m, fun _ _ ↦ rfl⟩

/-- A quasi-norm Cauchy sequence has a coordinatewise limit in the same sequence space. -/
private theorem lp_quasinorm_complete (p : ENNReal) (hp₀ : 0 < p.toReal)
    [MetricSpace (lp (fun _ : ℕ ↦ ℂ) p)]
    (hdist : ∀ x y : lp (fun _ : ℕ ↦ ℂ) p, dist x y = ‖x - y‖ ^ p.toReal) :
    CompleteSpace (lp (fun _ : ℕ ↦ ℂ) p) := by
  have hp : p ≠ 0 := (ENNReal.toReal_pos_iff.mp hp₀).1.ne'
  apply Metric.complete_of_cauchySeq_tendsto
  intro u hu
  have hcoord (i : ℕ) : CauchySeq (fun n ↦ u n i) := by
    refine Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (ε ^ p.toReal) (Real.rpow_pos_of_pos hε _)
    refine ⟨N, fun n hn k hk ↦ ?_⟩
    rw [dist_eq_norm]
    have hnk := hN n hn k hk
    rw [hdist] at hnk
    exact (lp.norm_apply_le_norm hp (u n - u k) i).trans_lt
      ((Real.rpow_lt_rpow_iff (lp.norm_nonneg' _) hε.le hp₀).mp hnk)
  choose f hf using fun i ↦ cauchySeq_tendsto_of_complete (hcoord i)
  -- Each finite sum preserves the bound on Cauchy differences in the limit.
  have hsum (n : ℕ) (C : ℝ) (hC : ∀ᶠ k in atTop, dist (u n) (u k) ≤ C) (s : Finset ℕ) :
      ∑ i ∈ s, ‖u n i - f i‖ ^ p.toReal ≤ C := by
    refine le_of_tendsto (tendsto_finsetSum s fun i _ ↦
      ((hf i).const_sub (u n i)).norm.rpow_const (Or.inr hp₀.le)) (hC.mono fun k hk ↦ ?_)
    rw [hdist] at hk
    exact (lp.sum_rpow_le_norm_rpow hp₀ (u n - u k) s).trans hk
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu 1 one_pos
  have hmem : Memℓp f p := by
    have hd : Memℓp (fun i ↦ u N i - f i) p :=
      memℓp_gen' (hsum N 1 ((eventually_ge_atTop N).mono fun k hk ↦ (hN N le_rfl k hk).le))
    have heq : (⇑(u N) - fun i ↦ u N i - f i) = f := funext fun i ↦ sub_sub_cancel _ _
    rw [← heq]
    exact (lp.memℓp (u N)).sub hd
  refine ⟨⟨f, hmem⟩, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
  obtain ⟨M, hM⟩ := Metric.cauchySeq_iff.mp hu (ε / 2) (half_pos hε)
  filter_upwards [eventually_ge_atTop M] with n hn
  rw [hdist, lp.norm_rpow_eq_tsum hp₀]
  change (∑' i : ℕ, ‖u n i - f i‖ ^ p.toReal) < ε
  have hsum' : Summable (fun i : ℕ ↦ ‖u n i - f i‖ ^ p.toReal) :=
    (lp.memℓp (u n - (⟨f, hmem⟩ : lp (fun _ : ℕ ↦ ℂ) p))).summable hp₀
  have hn' : ∀ᶠ k in atTop, dist (u n) (u k) ≤ ε / 2 :=
    (eventually_ge_atTop M).mono fun k hk ↦ (hM n hn k hk).le
  exact (hsum'.tsum_le_of_sum_le (hsum n _ hn')).trans_lt (half_lt_self hε)

/-- The metric and quasi-norm balls generate the same topology. -/
private theorem lp_quasinorm_metric_topology (p : ENNReal) (hp₀ : 0 < p.toReal)
    [MetricSpace (lp (fun _ : ℕ ↦ ℂ) p)]
    (hdist : ∀ x y : lp (fun _ : ℕ ↦ ℂ) p, dist x y = ‖x - y‖ ^ p.toReal) :
    TopologicalSpace.generateFrom {U : Set (lp (fun _ : ℕ ↦ ℂ) p) |
      ∃ a : lp (fun _ : ℕ ↦ ℂ) p, ∃ r : ℝ, 0 < r ∧ U = {x | ‖x - a‖ < r}} =
      inferInstanceAs (TopologicalSpace (lp (fun _ : ℕ ↦ ℂ) p)) := by
  let X := lp (fun _ : ℕ ↦ ℂ) p
  let G : Set (Set X) := {U | ∃ a : X, ∃ r : ℝ, 0 < r ∧ U = {x | ‖x - a‖ < r}}
  change TopologicalSpace.generateFrom G = _
  have hball (a : X) (r : ℝ) (hr : 0 < r) : Metric.ball a (r ^ p.toReal) =
      {x | ‖x - a‖ < r} := by
    ext x
    rw [Metric.mem_ball, hdist, Real.rpow_lt_rpow_iff (lp.norm_nonneg' _) hr.le hp₀]
    rfl
  refine le_antisymm ?_ (le_generateFrom ?_)
  · intro U hU
    refine (@isOpen_iff_mem_nhds X (TopologicalSpace.generateFrom G) U).mpr fun a ha ↦ ?_
    obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp hU a ha
    let r := ε ^ p.toReal⁻¹
    have hr : 0 < r := Real.rpow_pos_of_pos hε _
    have heq : r ^ p.toReal = ε := Real.rpow_inv_rpow hε.le hp₀.ne'
    have hgen : Metric.ball a ε ∈ G := ⟨a, r, hr, heq ▸ hball a r hr⟩
    exact mem_of_superset ((@isOpen_iff_mem_nhds X (TopologicalSpace.generateFrom G) _).mp
      (TopologicalSpace.isOpen_generateFrom_of_mem hgen) a (Metric.mem_ball_self hε)) hsub
  · rintro U ⟨a, r, hr, rfl⟩
    rw [← hball a r hr]
    exact Metric.isOpen_ball

/-- For exponents below one the quasi-norm bounds the ℓ¹ norm. -/
private theorem lp_norm_one_le_quasinorm (p : ENNReal) (hp : 0 < p) (hp' : p < 1)
    (x : lp (fun _ : ℕ ↦ ℂ) p) : ‖lp.linearMapOfLE ℂ _ hp'.le x‖ ≤ ‖x‖ := by
  let j := lp.linearMapOfLE ℂ (fun _ : ℕ ↦ ℂ) hp'.le
  change ‖j x‖ ≤ ‖x‖
  obtain rfl | hx := eq_or_ne x 0
  · rw [map_zero, lp.norm_zero, lp.norm_zero]
  have hp₀ : 0 < p.toReal := ENNReal.toReal_pos hp.ne' (hp'.trans ENNReal.one_lt_top).ne
  have hp₁ : p.toReal ≤ 1 := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top hp'.le
  have hx₀ : 0 < ‖x‖ := (lp.norm_nonneg' x).lt_of_ne (Ne.symm (mt lp.norm_eq_zero_iff.mp hx))
  let c : ℂ := (‖x‖⁻¹ : ℝ)
  let z := c • x
  have hc : ‖c‖ = ‖x‖⁻¹ := Complex.norm_of_nonneg (inv_nonneg.mpr hx₀.le)
  have hz : ‖z‖ = 1 := by
    change ‖c • x‖ = 1
    rw [lp.norm_const_smul hp.ne', hc, inv_mul_cancel₀ hx₀.ne']
  have hsum : HasSum (fun i ↦ ‖z i‖) ‖j z‖ := by
    change HasSum (fun i ↦ ‖j z i‖) ‖j z‖
    simpa only [ENNReal.toReal_one, Real.rpow_one] using
      lp.hasSum_norm (p := 1) (by simp) (j z)
  have hle := hasSum_le (fun i ↦ Real.self_le_rpow_of_le_one (norm_nonneg (z i))
    ((lp.norm_apply_le_norm hp.ne' z i).trans_eq hz) hp₁) hsum (lp.hasSum_norm hp₀ z)
  rw [hz, Real.one_rpow] at hle
  change ‖j (c • x)‖ ≤ 1 at hle
  rwa [map_smul, norm_smul, hc, ← div_eq_inv_mul, div_le_iff₀ hx₀, one_mul] at hle

/-- Finite coordinate truncations converge for the quasi-norm metric. -/
private theorem lp_quasinorm_hasSum_single (p : ENNReal) (hp₀ : 0 < p.toReal)
    [MetricSpace (lp (fun _ : ℕ ↦ ℂ) p)]
    (hdist : ∀ x y : lp (fun _ : ℕ ↦ ℂ) p, dist x y = ‖x - y‖ ^ p.toReal)
    (x : lp (fun _ : ℕ ↦ ℂ) p) :
    HasSum (fun i : ℕ ↦ lp.single p i (x i)) x := by
  have h : Tendsto (fun I : Finset ℕ ↦ ∑ i ∈ I, ‖x i‖ ^ p.toReal) atTop
      (𝓝 (‖x‖ ^ p.toReal)) := lp.hasSum_norm hp₀ x
  rw [HasSum, Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp h ε hε] with s hs
  rw [dist_comm, hdist, lp.norm_compl_sum_single hp₀]
  rw [dist_comm, Real.dist_eq] at hs
  exact (le_abs_self _).trans_lt hs

/-- A common positive multiple of each coordinate unit vector fits in any prescribed metric ball
after translation to its center. -/
private theorem lp_quasinorm_small_single (p : ENNReal) (hp₀ : 0 < p.toReal)
    [MetricSpace (lp (fun _ : ℕ ↦ ℂ) p)]
    (hdist : ∀ x y : lp (fun _ : ℕ ↦ ℂ) p, dist x y = ‖x - y‖ ^ p.toReal)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (x : lp (fun _ : ℕ ↦ ℂ) p) (i : ℕ),
      x + (c : ℂ) • lp.single p i (1 : ℂ) ∈ Metric.ball x δ := by
  have hp : 0 < p := (ENNReal.toReal_pos_iff.mp hp₀).1
  let c := (δ / 2) ^ p.toReal⁻¹
  have hc : 0 < c := Real.rpow_pos_of_pos (half_pos hδ) _
  refine ⟨c, hc, fun x i ↦ ?_⟩
  rw [Metric.mem_ball, hdist, add_sub_cancel_left, lp.norm_const_smul hp.ne',
    lp.norm_single hp, norm_one, mul_one, Complex.norm_of_nonneg hc.le]
  change ((δ / 2) ^ p.toReal⁻¹) ^ p.toReal < δ
  rw [Real.rpow_inv_rpow (half_pos hδ).le hp₀.ne']
  exact half_lt_self hδ

/-- A quasi-norm continuous functional is represented by its bounded coordinate coefficients. -/
private theorem lp_quasinorm_isConsistent (p : ENNReal) (hp₀ : 0 < p.toReal)
    [MetricSpace (lp (fun _ : ℕ ↦ ℂ) p)]
    (hdist : ∀ x y : lp (fun _ : ℕ ↦ ℂ) p, dist x y = ‖x - y‖ ^ p.toReal)
    (B : lp (fun _ : ℕ ↦ ℂ) p →ₗ[ℂ] lp (fun _ : ℕ ↦ ℂ) ⊤ →ₗ[ℂ] ℂ)
    (hcont : ∀ a, Continuous (B.flip a))
    (hsingle : ∀ i (z : ℂ) a, B (lp.single p i z) a = z * a i) :
    IsConsistentWithDuality B inferInstance := by
  intro l
  refine ⟨?_, fun ⟨a, ha⟩ ↦ ha ▸ hcont a⟩
  intro hl
  let e (i : ℕ) : lp (fun _ : ℕ ↦ ℂ) p := lp.single p i 1
  have hnear : l ⁻¹' Metric.ball (0 : ℂ) 1 ∈ 𝓝 0 :=
    hl.continuousAt.preimage_mem_nhds (by rw [map_zero]; exact Metric.ball_mem_nhds _ one_pos)
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp hnear
  obtain ⟨c, hc, hcδ⟩ := lp_quasinorm_small_single p hp₀ hdist hδ
  have ha (i : ℕ) : ‖l (e i)‖ ≤ 1 / c := by
    have hci : (c : ℂ) • e i ∈ Metric.ball 0 δ := by simpa only [zero_add] using hcδ 0 i
    have hi : l ((c : ℂ) • e i) ∈ Metric.ball (0 : ℂ) 1 := hsub hci
    rw [mem_ball_zero_iff, map_smul, norm_smul, Complex.norm_of_nonneg hc.le] at hi
    exact (le_div_iff₀ hc).mpr (by simpa only [mul_comm] using hi.le)
  let a : lp (fun _ : ℕ ↦ ℂ) ⊤ :=
    ⟨fun i ↦ l (e i), memℓp_infty ⟨1 / c, forall_mem_range.mpr ha⟩⟩
  refine ⟨a, LinearMap.ext fun x ↦ ?_⟩
  let s (I : Finset ℕ) := ∑ i ∈ I, lp.single p i (x i)
  have hs : Tendsto s atTop (𝓝 x) := lp_quasinorm_hasSum_single p hp₀ hdist x
  apply tendsto_nhds_unique ((hcont a).continuousAt.tendsto.comp hs)
  refine (hl.continuousAt.tendsto.comp hs).congr fun I ↦ ?_
  change l (s I) = B.flip a (s I)
  dsimp only [s]
  rw [map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have heq : lp.single p i (x i) = x i • e i := by
    change lp.single p i (x i) = x i • lp.single (E := fun _ : ℕ ↦ ℂ) p i (1 : ℂ)
    rw [← lp.single_smul (E := fun _ : ℕ ↦ ℂ), smul_eq_mul, mul_one]
  rw [LinearMap.flip_apply, hsingle, heq, map_smul, smul_eq_mul]

/-- A weakly compact family of coefficient sequences is bounded for the ℓ∞ norm. -/
private theorem lp_quasinorm_weakCompact_coefficients (p : ENNReal) (hp₀ : 0 < p.toReal)
    [MetricSpace (lp (fun _ : ℕ ↦ ℂ) p)] [BaireSpace (lp (fun _ : ℕ ↦ ℂ) p)]
    (hdist : ∀ x y : lp (fun _ : ℕ ↦ ℂ) p, dist x y = ‖x - y‖ ^ p.toReal)
    (B : lp (fun _ : ℕ ↦ ℂ) p →ₗ[ℂ] lp (fun _ : ℕ ↦ ℂ) ⊤ →ₗ[ℂ] ℂ)
    (hcont : ∀ a, Continuous (B.flip a))
    (hsingle : ∀ i (z : ℂ) a, B (lp.single p i z) a = z * a i)
    (K : Set (lp (fun _ : ℕ ↦ ℂ) ⊤)) (hK : IsCompact (X := WeakBilin B.flip) K) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ a ∈ K, ‖a‖ ≤ M := by
  let X := lp (fun _ : ℕ ↦ ℂ) p
  let C (n : ℕ) : Set X := {x | ∀ a ∈ K, ‖B x a‖ ≤ n}
  have hclosed (n : ℕ) : IsClosed (C n) := by
    have heq : C n = ⋂ a ∈ K, {x | ‖B x a‖ ≤ (n : ℝ)} := by
      ext x
      simp only [C, mem_ofPred_eq, mem_iInter]
      rfl
    rw [heq]
    exact isClosed_biInter fun a _ ↦ isClosed_le (hcont a).norm continuous_const
  have hcover : (⋃ n : ℕ, C n) = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨M, hM⟩ := (hK.image (WeakBilin.eval_continuous B.flip x)).isBounded.exists_norm_le
    obtain ⟨n, hn⟩ := exists_nat_ge M
    exact mem_iUnion.mpr ⟨n, fun a ha ↦ (hM _ (mem_image_of_mem _ ha)).trans hn⟩
  obtain ⟨n, x, hx⟩ := nonempty_interior_of_iUnion_of_closed hclosed hcover
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  obtain ⟨c, hc, hsmall⟩ := lp_quasinorm_small_single p hp₀ hdist hδ
  refine ⟨(2 * n) / c, div_nonneg (by positivity) hc.le, fun a ha ↦ ?_⟩
  apply lp.norm_le_of_forall_le (div_nonneg (by positivity) hc.le)
  intro i
  let e : X := lp.single p i 1
  have h₁ : ‖B (x + (c : ℂ) • e) a‖ ≤ n := hsub (hsmall x i) a ha
  have h₂ : ‖B x a‖ ≤ n := interior_subset hx a ha
  have hdiff : B (x + (c : ℂ) • e) a - B x a = (c : ℂ) * a i := by
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      add_sub_cancel_left, e, hsingle, one_mul]
  have hle := (norm_sub_le (B (x + (c : ℂ) • e) a) (B x a)).trans (add_le_add h₁ h₂)
  rw [hdiff, norm_mul, Complex.norm_of_nonneg hc.le, ← two_mul] at hle
  exact (le_div_iff₀ hc).mpr (by simpa only [mul_comm] using hle)

/-- Normalized initial coordinate blocks tend to zero in ℓ¹ and stay a fixed
distance from zero in the quasi-norm metric. -/
private theorem lp_quasinorm_metric_topology_ne_induced (p : ENNReal) (hp' : p < 1)
    (hp₀ : 0 < p.toReal) [MetricSpace (lp (fun _ : ℕ ↦ ℂ) p)]
    (hdist : ∀ x y : lp (fun _ : ℕ ↦ ℂ) p, dist x y = ‖x - y‖ ^ p.toReal) :
    inferInstanceAs (TopologicalSpace (lp (fun _ : ℕ ↦ ℂ) p)) ≠
      TopologicalSpace.induced (lp.linearMapOfLE ℂ (fun _ : ℕ ↦ ℂ) hp'.le) inferInstance := by
  let j := lp.linearMapOfLE ℂ (fun _ : ℕ ↦ ℂ) hp'.le
  let c (n : ℕ) := ((n + 1 : ℕ) : ℝ) ^ (-p.toReal⁻¹)
  let w (n : ℕ) := ∑ i ∈ Finset.range (n + 1), lp.single p i (c n : ℂ)
  have hc (n : ℕ) : 0 ≤ c n := Real.rpow_nonneg (by positivity) _
  have hp₁ : p.toReal < 1 := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_strict_mono ENNReal.one_ne_top hp'
  have hwp (n : ℕ) : ‖w n‖ ^ p.toReal = 1 := by
    dsimp only [w]
    rw [lp.norm_sum_single hp₀]
    simp only [Complex.norm_of_nonneg (hc n), Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hn : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
    dsimp only [c]
    rw [← Real.rpow_mul hn.le, neg_mul, inv_mul_cancel₀ hp₀.ne',
      Real.rpow_neg_one, mul_inv_cancel₀ hn.ne']
  have hw₁ (n : ℕ) : ‖j (w n)‖ = ((n + 1 : ℕ) : ℝ) ^ (1 - p.toReal⁻¹) := by
    have hsingle (i : ℕ) (z : ℂ) : j (lp.single p i z) = lp.single 1 i z :=
      lp.ext rfl
    have hsum := lp.norm_sum_single (p := 1) (by simp)
      (fun _ : ℕ ↦ (c n : ℂ)) (Finset.range (n + 1))
    simp only [ENNReal.toReal_one, Real.rpow_one, Complex.norm_of_nonneg (hc n), Finset.sum_const,
      Finset.card_range, nsmul_eq_mul] at hsum
    rw [show j (w n) = ∑ i ∈ Finset.range (n + 1), lp.single 1 i (c n : ℂ) by
      simp only [w, map_sum, hsingle], hsum]
    have hn : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
    dsimp only [c]
    calc
      _ = ((n + 1 : ℕ) : ℝ) ^ (1 : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (-p.toReal⁻¹) := by
        rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hn, sub_eq_add_neg]
  have hlim : Tendsto (j ∘ w) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp_rw [Function.comp_apply, hw₁]
    have hpos : 0 < p.toReal⁻¹ - 1 := sub_pos.mpr ((one_lt_inv₀ hp₀).2 hp₁)
    have hd := (tendsto_rpow_neg_atTop hpos).comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1))
    change Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (-(p.toReal⁻¹ - 1))) atTop (𝓝 0) at hd
    simpa only [neg_sub] using hd
  intro heq
  have ht : Tendsto w atTop (@nhds _ (TopologicalSpace.induced j inferInstance) 0) := by
    rw [nhds_induced, map_zero]
    exact tendsto_comap_iff.mpr hlim
  change inferInstanceAs (TopologicalSpace (lp (fun _ : ℕ ↦ ℂ) p)) =
    TopologicalSpace.induced j inferInstance at heq
  rw [← heq] at ht
  obtain ⟨n, hn⟩ := (Metric.tendsto_nhds.mp ht 1 one_pos).exists
  rw [hdist, sub_zero, hwp] at hn
  exact lt_irrefl _ hn

/-- Paper: §C.2.2.2, p. 846. For 0 < p < 1 the quasi-norm and Mackey topologies on
ℓᵖ have the same dual ℓ∞ under the coordinate pairing. The Mackey topology is induced
by the inclusion into ℓ¹ and is strictly coarser than the quasi-norm topology. -/
theorem lp_quasinorm_strictly_finer_than_mackey (p : ENNReal) (hp : 0 < p) (hp' : p < 1) :
    let seq := fun _ : ℕ ↦ ℂ
    let incl := lp.linearMapOfLE ℂ seq hp'.le
    let pair : lp seq 1 →L[ℂ] lp seq ⊤ →L[ℂ] ℂ :=
      lp.dualPairing 1 ⊤ (fun _ ↦ ContinuousLinearMap.mul ℂ ℂ) (K := 1)
        (fun _ ↦ ContinuousLinearMap.opNorm_mul_le ℂ ℂ)
    let B := pair.toLinearMap₁₂.comp incl
    let q := TopologicalSpace.generateFrom {U : Set (lp seq p) | ∃ a : lp seq p, ∃ r : ℝ,
      0 < r ∧ U = {x | ‖x - a‖ < r}}
    let t := TopologicalSpace.induced incl inferInstance
    B.Nondegenerate ∧ IsConsistentWithDuality B q ∧ IsConsistentWithDuality B t ∧
      mackeyTopology B = t ∧ q < t := by
  let seq := fun _ : ℕ ↦ ℂ
  let X := lp seq p
  let X₁ := lp seq 1
  let Xtop := lp seq ⊤
  let incl : X →ₗ[ℂ] X₁ := lp.linearMapOfLE ℂ seq hp'.le
  let pair : X₁ →L[ℂ] Xtop →L[ℂ] ℂ :=
    lp.dualPairing 1 ⊤ (fun _ ↦ ContinuousLinearMap.mul ℂ ℂ) (K := 1)
      (fun _ ↦ ContinuousLinearMap.opNorm_mul_le ℂ ℂ)
  let B := pair.toLinearMap₁₂.comp incl
  let q := TopologicalSpace.generateFrom {U : Set X | ∃ a : X, ∃ r : ℝ,
    0 < r ∧ U = {x | ‖x - a‖ < r}}
  let t := TopologicalSpace.induced incl inferInstance
  change B.Nondegenerate ∧ IsConsistentWithDuality B q ∧ IsConsistentWithDuality B t ∧
    mackeyTopology B = t ∧ q < t
  have hp₀ : 0 < p.toReal := ENNReal.toReal_pos hp.ne' (hp'.trans ENNReal.one_lt_top).ne
  obtain ⟨m, hm⟩ := exists_lp_quasinorm_metric p hp hp'
  let : MetricSpace X := m
  let : TopologicalSpace X := m.toUniformSpace.toTopologicalSpace
  have hdist (x y : X) : dist x y = ‖x - y‖ ^ p.toReal := hm x y
  let : CompleteSpace X := lp_quasinorm_complete p hp₀ hdist
  have hq : q = inferInstanceAs (TopologicalSpace X) := lp_quasinorm_metric_topology p hp₀ hdist
  have hpair (x : X) (a : Xtop) : B x a = ∑' i : ℕ, x i * a i := rfl
  have hsingle (i : ℕ) (z : ℂ) (a : Xtop) : B (lp.single p i z) a = z * a i := by
    rw [hpair, tsum_eq_single i]
    · rw [lp.single_apply_self (E := seq)]
    · intro k hk
      rw [lp.single_apply_ne (E := seq) p i z hk, zero_mul]
  have hB : B.Nondegenerate := by
    constructor
    · intro x hx
      apply lp.ext
      funext i
      change x i = 0
      have hi := hx (lp.single (E := seq) ⊤ i (1 : ℂ))
      rw [hpair, tsum_eq_single i] at hi
      · simpa only [lp.single_apply_self (E := seq), mul_one] using hi
      · intro k hk
        rw [lp.single_apply_ne (E := seq) ⊤ i (1 : ℂ) hk, mul_zero]
    · intro a ha
      apply lp.ext
      funext i
      change a i = 0
      simpa only [hsingle, one_mul] using ha (lp.single (E := seq) p i (1 : ℂ))
  have hjq : Continuous (incl : X → X₁) := by
    refine Metric.continuous_iff.mpr fun x ε hε ↦
      ⟨ε ^ p.toReal, Real.rpow_pos_of_pos hε _, fun y hy ↦ ?_⟩
    rw [hdist] at hy
    rw [dist_eq_norm, ← map_sub]
    exact (lp_norm_one_le_quasinorm p hp hp' (y - x)).trans_lt
      ((Real.rpow_lt_rpow_iff (lp.norm_nonneg' _) hε.le hp₀).mp hy)
  have hqt : q ≤ t := by
    rw [hq]
    exact continuous_id_iff_le.mp (continuous_induced_rng.mpr hjq)
  have hqc (a : Xtop) : Continuous (B.flip a) := (pair.flip a).continuous.comp hjq
  have hConsq : IsConsistentWithDuality B q :=
    hq.symm ▸ lp_quasinorm_isConsistent p hp₀ hdist B hqc hsingle
  have hjt : @Continuous X X₁ t _ incl := continuous_induced_dom
  have hConst : IsConsistentWithDuality B t := by
    intro l
    constructor
    · intro hl
      exact (hConsq l).mp
        (@Continuous.comp X X ℂ q t _ id l hl (continuous_id_iff_le.mpr hqt))
    · rintro ⟨a, rfl⟩
      exact @Continuous.comp X X₁ ℂ t _ _ incl (pair.flip a) (pair.flip a).continuous hjt
  -- Mackey–Arens applies to the topology induced from the ℓ¹ norm.
  have hM₁ : mackeyTopology B ≤ t := by
    let : TopologicalSpace X := t
    let : PolynormableSpace ℂ X :=
      (incl.withSeminorms_induced (norm_withSeminorms ℂ X₁)).toPolynormableSpace
    have hinj : Function.Injective incl := fun _ _ h ↦ lp.ext (funext fun i ↦
      congrArg (fun y : X₁ ↦ y i) h)
    let : T2Space X := hinj.isEmbedding_induced.t2Space
    exact ((isConsistentWithDuality_iff_mackey_le_le_weak B hB).mp hConst).1
  -- Baire bounds the ℓ∞ norms on each weakly compact test.
  have hM₂ : t ≤ mackeyTopology B := by
    have hcoeff := lp_quasinorm_weakCompact_coefficients p hp₀ hdist B hqc hsingle
    have hpairOp : ‖pair‖ ≤ 1 :=
      lp.norm_dualPairing (fun _ ↦ ContinuousLinearMap.mul ℂ ℂ)
        (K := 1) (fun _ ↦ ContinuousLinearMap.opNorm_mul_le ℂ ℂ)
    have hnorm (x : X) (a : Xtop) : ‖B x a‖ ≤ ‖incl x‖ * ‖a‖ := by
      have hle : ‖pair (incl x)‖ ≤ ‖incl x‖ := by
        calc
          _ ≤ ‖pair‖ * ‖incl x‖ := pair.le_opNorm _
          _ ≤ ‖incl x‖ := mul_le_of_le_one_left (norm_nonneg _) hpairOp
      exact ((pair (incl x)).le_opNorm a).trans
        (mul_le_mul_of_nonneg_right hle (norm_nonneg a))
    let K : Set (Set Xtop) := {A | AbsConvex ℂ A ∧ IsCompact (X := WeakBilin B.flip) A}
    let : TopologicalSpace X := t
    apply continuous_id_iff_le.mp
    change @Continuous X X t (TopologicalSpace.induced
      (fun x : X ↦ UniformOnFun.ofFun K (B x)) inferInstance) id
    apply continuous_induced_rng.mpr
    change Continuous (fun x : X ↦ UniformOnFun.ofFun K (B x))
    refine continuous_iff_continuousAt.mpr fun x ↦ ?_
    refine UniformOnFun.tendsto_iff_tendstoUniformlyOn.mpr fun A hA ↦ ?_
    obtain ⟨M, hM, hbound⟩ := hcoeff A hA.2
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_
    have hM' : 0 < M + 1 := by positivity
    have hclose := Metric.continuousAt_iff'.mp (hjt.continuousAt (x := x))
      (ε / (M + 1)) (div_pos hε hM')
    filter_upwards [hclose] with z hz a ha
    change dist (B x a) (B z a) < ε
    rw [dist_comm, dist_eq_norm, ← LinearMap.sub_apply, ← map_sub]
    rw [dist_eq_norm, ← map_sub] at hz
    exact (hnorm (z - x) a).trans_lt
      ((mul_le_mul_of_nonneg_left ((hbound a ha).trans (le_add_of_nonneg_right zero_le_one))
        (norm_nonneg (incl (z - x)))).trans_lt ((lt_div_iff₀ hM').mp hz))
  refine ⟨hB, hConsq, hConst, le_antisymm hM₁ hM₂, lt_of_le_of_ne hqt ?_⟩
  rw [hq]
  exact lp_quasinorm_metric_topology_ne_induced p hp' hp₀ hdist

/-- Paper: §C.2.2.2, p. 846. The strong topology of the duality is uniform convergence
on all subsets of the opposite member that are bounded for its weak topology. -/
@[instance_reducible]
def strongDualityTopology : TopologicalSpace E :=
  polarTopology B {A | IsVonNBounded (E := WeakBilin B.flip) ℂ A}

/-- Paper: §C.2.2.2, p. 846. The strong topology is finer than the Mackey topology. -/
theorem strongDualityTopology_le_mackeyTopology (hB : B.Nondegenerate) :
    strongDualityTopology B ≤ mackeyTopology B := by
  have hsub : {A : Set F | AbsConvex ℂ A ∧ IsCompact (X := WeakBilin B.flip) A} ⊆
      {A | IsVonNBounded (E := WeakBilin B.flip) ℂ A} :=
    fun A hA ↦ IsCompact.isVonNBounded (E := WeakBilin B.flip) ℂ hA.2
  exact induced_mono (UniformSpace.toTopologicalSpace_mono (UniformOnFun.mono le_rfl hsub))

/-- Paper: §C.2.2.2, p. 846. A Hausdorff locally convex space is barrelled precisely when
every closed, convex, circled, absorbent set is a neighborhood of zero. -/
theorem barrelledSpace_iff_barrels_mem_nhds [TopologicalSpace E] [PolynormableSpace ℂ E]
    [T2Space E] :
    BarrelledSpace ℂ E ↔
      ∀ U : Set E, IsClosed U → AbsConvex ℂ U → Absorbent ℂ U → U ∈ 𝓝 0 := by
  let : Module ℝ E := Module.restrictScalars ℝ ℂ E
  let : IsScalarTower ℝ ℂ E := IsScalarTower.restrictScalars ℝ ℂ E
  let : IsTopologicalAddGroup E := PolynormableSpace.isTopologicalAddGroup ℂ E
  constructor
  · intro h U hClosed hConvex hAbsorbent
    let : ContinuousSMul ℝ E := IsScalarTower.continuousSMul ℂ
    have hConvexReal : Convex ℝ U := hConvex.2.lift ℝ
    have hAbsorbentReal : Absorbent ℝ U := by
      intro x
      apply (hAbsorbent x).restrict_scalars
      change Tendsto (fun r : ℝ ↦ (r : ℂ) * 1) (cobounded ℝ) (cobounded ℂ)
      simpa only [mul_one] using Complex.isometry_ofReal.antilipschitzWith.tendsto_cobounded
    let p := gaugeSeminorm hConvex.1 hConvexReal hAbsorbentReal
    -- Each nonnegative sublevel of the gauge is an intersection of closed dilates.
    have hp : LowerSemicontinuous p := by
      rw [lowerSemicontinuous_iff_isClosed_preimage]
      intro r
      change IsClosed {x : E | gauge U x ≤ r}
      by_cases hr : 0 ≤ r
      · rw [setOfPred_gauge_le_eq hConvexReal hAbsorbentReal.zero_mem hAbsorbentReal hr]
        exact isClosed_iInter fun t ↦ isClosed_iInter fun ht ↦
          hClosed.smul_of_ne_zero (hr.trans_lt ht).ne'
      · rw [show {x : E | gauge U x ≤ r} = ∅ from
          eq_empty_iff_forall_notMem.mpr fun x hx ↦ hr ((gauge_nonneg x).trans hx)]
        exact isClosed_empty
    refine Filter.mem_of_superset
      ((Seminorm.continuous_iff (p := p) one_pos).mp (p.continuous_of_lowerSemicontinuous hp)) ?_
    rw [p.ball_zero_eq]
    exact setOfPred_gauge_lt_one_subset_self hConvexReal hAbsorbentReal.zero_mem hAbsorbentReal
  · intro h
    refine ⟨fun p hp ↦ Seminorm.continuous' (r := 1) (h (p.closedBall 0 1) ?_ ?_ ?_)⟩
    · rw [p.closedBall_zero_eq]
      exact hp.isClosed_preimage 1
    · exact ⟨p.balanced_closedBall_zero 1,
        convex_RCLike_iff_convex_real.mpr (p.convex_closedBall 0 1)⟩
    · exact p.absorbent_closedBall_zero one_pos

/-- The evaluation pairing with the continuous dual separates both spaces. -/
private theorem topDualPairing_nondegenerate [TopologicalSpace E]
    [PolynormableSpace ℂ E] [T2Space E] : (topDualPairing ℂ E).Nondegenerate := by
  refine ⟨StrongDual.dualPairing_separatingLeft ℂ E, fun x hx ↦ ?_⟩
  by_contra hne
  have hx' : x ∉ ({0} : Set E) := by simpa using hne
  obtain ⟨f, _, hf⟩ := exists_dual_norm_le_one_lt_of_notMem isClosed_singleton
    ⟨balanced_zero, convex_singleton _⟩ (mem_singleton (0 : E)) hx'
  have hzero : f x = 0 := hx f
  exact (not_lt_of_ge zero_le_one) (by simpa only [hzero, norm_zero] using hf)

/-- The polar topology is induced by an additive map to the uniform convergence space. -/
private theorem polarTopology_isTopologicalAddGroup (S : Set (Set F)) :
    @IsTopologicalAddGroup E (polarTopology B S) _ := by
  let ev : E →+ (F →ᵤ[S] ℂ) :=
    ⟨⟨fun x ↦ UniformOnFun.ofFun S (B x), by rw [map_zero]; rfl⟩,
      fun x y ↦ by
        change UniformOnFun.ofFun S (B (x + y)) =
          UniformOnFun.ofFun S (B x) + UniformOnFun.ofFun S (B y)
        rw [map_add]
        rfl⟩
  exact isTopologicalAddGroup_induced ev

/-- Polars of weakly bounded sets form a zero-neighborhood basis for the strong topology. -/
private theorem strongDualityTopology_zero_basis (hB : B.Nondegenerate) :
    (@nhds E (strongDualityTopology B) 0).HasBasis
      (fun A : Set F ↦ IsVonNBounded (E := WeakBilin B.flip) ℂ A) B.flip.polar := by
  apply polarTopology_zero_basis B {A | IsVonNBounded (E := WeakBilin B.flip) ℂ A} hB
  · exact ⟨∅, isVonNBounded_empty ℂ (WeakBilin B.flip)⟩
  · exact directedOn_of_sup_mem fun _ _ ↦ IsVonNBounded.union (E := WeakBilin B.flip)
  · exact fun _ hA ↦ hA
  · intro A hA c _
    exact ⟨c • A, hA.image (c • ContinuousLinearMap.id ℂ (WeakBilin B.flip)), Subset.rfl⟩

/-- A closed absolutely convex set containing zero equals its evaluation bipolar. -/
private theorem topDual_bipolar_eq_of_isClosed [TopologicalSpace E] [PolynormableSpace ℂ E]
    {U : Set E} (hclosed : IsClosed U) (habs : AbsConvex ℂ U) (hzero : 0 ∈ U) :
    (topDualPairing ℂ E).polar (StrongDual.polar ℂ U) = U := by
  refine Subset.antisymm (fun x hx ↦ ?_) ((topDualPairing ℂ E).flip.subset_bipolar U)
  by_contra hnot
  obtain ⟨f, hf, hfx⟩ := exists_dual_norm_le_one_lt_of_notMem hclosed habs hzero hnot
  exact hfx.not_ge (hx f hf)

/-- Paper: §C.2.2.2, p. 846. The given topology on E equals its strong topology for
the pairing with its continuous dual exactly when E is barrelled. -/
theorem strongDualityTopology_eq_iff_barrelled [t : TopologicalSpace E]
    [PolynormableSpace ℂ E] [T2Space E] :
    strongDualityTopology (topDualPairing ℂ E).flip = t ↔ BarrelledSpace ℂ E := by
  let P := (topDualPairing ℂ E).flip
  have hP : P.Nondegenerate :=
    ⟨(topDualPairing_nondegenerate (E := E)).2, StrongDual.dualPairing_separatingLeft ℂ E⟩
  have hbasis := strongDualityTopology_zero_basis P hP
  rw [barrelledSpace_iff_barrels_mem_nhds]
  change strongDualityTopology P = t ↔ _
  constructor
  · intro heq U hclosed habs habsorb
    have hU : P.flip.polar (P.polar U) = U :=
      topDual_bipolar_eq_of_isClosed hclosed habs habsorb.zero_mem
    have hb := (absorbent_polar_iff_weakly_bounded P.flip (P.polar U)).mp
      (hU.symm ▸ habsorb)
    have hpolar := hbasis.mem_of_mem (i := P.polar U) hb
    rwa [heq, hU] at hpolar
  · intro h
    refine le_antisymm ((strongDualityTopology_le_mackeyTopology P hP).trans ?_) ?_
    · apply ((isConsistentWithDuality_iff_mackey_le_le_weak P hP).mp ?_).1
      intro l
      exact ⟨fun hl ↦ ⟨⟨l, hl⟩, rfl⟩, fun ⟨f, hf⟩ ↦ hf ▸ f.continuous⟩
    · have ht : @IsTopologicalAddGroup E t _ := PolynormableSpace.isTopologicalAddGroup ℂ E
      have hβ : @IsTopologicalAddGroup E (strongDualityTopology P) _ :=
        polarTopology_isTopologicalAddGroup P _
      refine (le_iff_nhds t (strongDualityTopology P)).mpr fun x ↦ ?_
      rw [← @map_add_left_nhds_zero _ t _ ht x,
        ← @map_add_left_nhds_zero _ (strongDualityTopology P) _ hβ x]
      apply Filter.map_mono
      apply hbasis.ge_iff.mpr
      intro (A : Set (StrongDual ℂ E)) hA
      refine h (P.flip.polar A) ?_ (LinearMap.polar_AbsConvex A)
        ((absorbent_polar_iff_weakly_bounded P.flip A).mpr hA)
      rw [LinearMap.polar_eq_biInter_preimage]
      exact isClosed_biInter fun f _ ↦
        Metric.isClosed_closedBall.preimage (f : StrongDual ℂ E).continuous

/-- Paper: §C.2.2.2, p. 846. The strong and Mackey topologies on the dual agree exactly
when each bounded set of E lies in a weakly compact, convex, circled set of E. -/
theorem strongDualityTopology_eq_mackeyTopology_iff [TopologicalSpace E]
    [PolynormableSpace ℂ E] [T2Space E] :
    strongDualityTopology (topDualPairing ℂ E) = mackeyTopology (topDualPairing ℂ E) ↔
      ∀ A : Set E, IsVonNBounded ℂ A →
        ∃ K : Set E, A ⊆ K ∧ AbsConvex ℂ K ∧ IsCompact (toWeakSpace ℂ E '' K) := by
  let P := topDualPairing ℂ E
  let W : Set (Set E) := {A | IsVonNBounded (E := WeakBilin P.flip) ℂ A}
  let D : Set (Set E) := {A | AbsConvex ℂ A ∧ IsCompact (X := WeakBilin P.flip) A}
  have hP := topDualPairing_nondegenerate (E := E)
  have himage (A : Set E) :
      toWeakSpace ℂ E '' A = (A : Set (WeakSpace ℂ E)) := image_id A
  have hb (A : Set E) : IsVonNBounded ℂ A ↔ A ∈ W := by
    change IsVonNBounded ℂ A ↔ IsVonNBounded (E := WeakSpace ℂ E) ℂ A
    simpa only [himage] using isVonNBounded_iff_weak A
  constructor
  · intro heq A hA
    have hzero : ({0} : Set E) ∈ D :=
      ⟨⟨balanced_zero, convex_singleton _⟩, isCompact_singleton⟩
    have hdir : DirectedOn (· ⊆ ·) D := mackeyTests_directed P
    have hM : (@nhds _ (mackeyTopology P) 0).HasBasis (· ∈ D) P.flip.polar := by
      apply polarTopology_zero_basis P D hP ⟨{0}, hzero⟩ hdir
      · exact fun K hK ↦ IsCompact.isVonNBounded (E := WeakBilin P.flip) ℂ hK.2
      · intro K hK c _
        exact ⟨c • K, ⟨⟨hK.1.1.smul c, hK.1.2.smul c⟩, hK.2.smul c⟩, Subset.rfl⟩
    have hpolar := (strongDualityTopology_zero_basis P hP).mem_of_mem ((hb A).mp hA)
    change strongDualityTopology P = mackeyTopology P at heq
    rw [heq] at hpolar
    obtain ⟨K₀, hK₀, hsub⟩ := hM.mem_iff.mp hpolar
    obtain ⟨K, hK, hK₀K, hzeroK⟩ := hdir K₀ hK₀ {0} hzero
    have hsub' : P.flip.polar K ⊆ P.flip.polar A := (P.flip.polar_antitone hK₀K).trans hsub
    let : T2Space (WeakBilin P.flip) := (WeakBilin.isEmbedding
      (LinearMap.ker_eq_bot.mp (LinearMap.separatingRight_iff_flip_ker_eq_bot.mp hP.2))).t2Space
    have hKclosed : IsClosed (X := WeakSpace ℂ E) K := hK.2.isClosed
    have hKn : IsClosed K := hKclosed.preimage (toWeakSpaceCLM ℂ E).continuous
    have hbipolar : P.polar (P.flip.polar K) = K :=
      topDual_bipolar_eq_of_isClosed hKn hK.1 (hzeroK (mem_singleton 0))
    refine ⟨K, (P.flip.subset_bipolar A).trans ((P.polar_antitone hsub').trans ?_), hK.1, ?_⟩
    · exact hbipolar.subset
    · rw [himage]
      exact hK.2
  · intro h
    have hsub : D ⊆ W :=
      fun K hK ↦ IsCompact.isVonNBounded (E := WeakBilin P.flip) ℂ hK.2
    have hcof : ∀ A ∈ W, ∃ K ∈ D, A ⊆ K := by
      intro A hA
      obtain ⟨K, hAK, habs, hK⟩ := h A ((hb A).mpr hA)
      rw [himage] at hK
      exact ⟨K, ⟨habs, hK⟩, hAK⟩
    have heq := uniformOnFun_topology_eq_of_cofinal (F := ℂ) W
      ⟨∅, isVonNBounded_empty ℂ (WeakBilin P.flip)⟩
      (directedOn_of_sup_mem fun _ _ ↦ IsVonNBounded.union (E := WeakBilin P.flip))
      D hsub hcof
    exact congrArg (TopologicalSpace.induced (fun f : StrongDual ℂ E ↦ (P f : E → ℂ))) heq.symm

/-- Paper: §C.2.2.2, p. 848. No weakly compact subset of the barrelled Banach space c₀
contains its closed unit ball. -/
theorem c0_closedUnitBall_not_subset_weakCompact :
    let X := ZeroAtInftyContinuousMap ℕ ℂ
    ¬ ∃ K : Set X, Metric.closedBall (0 : X) 1 ⊆ K ∧ IsCompact (toWeakSpace ℂ X '' K) := by
  dsimp only
  rintro ⟨K, hK, hcompact⟩
  let X := ZeroAtInftyContinuousMap ℕ ℂ
  let truncation (n : ℕ) : X :=
    { toContinuousMap := ⟨fun j ↦ if j ≤ n then 1 else 0, continuous_of_discreteTopology⟩
      zero_at_infty' := by
        rw [Filter.cocompact_eq_cofinite, Nat.cofinite_eq_atTop]
        exact tendsto_atTop_of_eventually_const (i₀ := n + 1) fun j hj ↦
          ite_eq_right fun h ↦ Nat.not_succ_le_self n (hj.trans h) }
  have hball (n : ℕ) : truncation n ∈ Metric.closedBall (0 : X) 1 := by
    rw [mem_closedBall_zero_iff, ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
    apply (BoundedContinuousFunction.norm_le zero_le_one).mpr
    intro j
    change ‖(if j ≤ n then (1 : ℂ) else 0)‖ ≤ 1
    split <;> simp
  let weakSeq (n : ℕ) := toWeakSpace ℂ X (truncation n)
  obtain ⟨x, _, hx⟩ := hcompact.exists_mapClusterPt (f := atTop) (u := weakSeq)
    (tendsto_principal.mpr (Eventually.of_forall fun n ↦ mem_image_of_mem _ (hK (hball n))))
  let y := (toWeakSpace ℂ X).symm x
  have hones (j : ℕ) : y j = 1 := by
    let ev : X →L[ℂ] ℂ :=
      ({ toFun := fun u ↦ u j
         map_add' := fun _ _ ↦ rfl
         map_smul' := fun _ _ ↦ rfl } : X →ₗ[ℂ] ℂ).mkContinuous 1
        (fun u ↦ by
          change ‖u.toBCF j‖ ≤ 1 * ‖u.toBCF‖
          rw [one_mul]
          exact u.toBCF.norm_coe_le_norm j)
    let e : WeakSpace ℂ X → ℂ := WeakBilin.eval (topDualPairing ℂ X).flip ev
    have he : Continuous e := WeakBilin.eval_continuous (topDualPairing ℂ X).flip ev
    have hcluster := hx.continuousAt_comp he.continuousAt
    change e x = 1
    apply mem_singleton_iff.mp
    apply isClosed_singleton.mem_of_mapClusterPt hcluster
    filter_upwards [eventually_ge_atTop j] with n hn
    exact mem_singleton_iff.mpr (ite_eq_left hn)
  have hconst : Tendsto (fun _ : ℕ ↦ (1 : ℂ)) (cocompact ℕ) (𝓝 0) :=
    (ZeroAtInftyContinuousMapClass.zero_at_infty y).congr hones
  rw [Filter.cocompact_eq_cofinite, Nat.cofinite_eq_atTop] at hconst
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hconst)

end Duality

section Compactology

open scoped ComplexOrder

variable (E : Type*) [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]

/-- Paper: Lemma C.2.2.2, p. 849. The equicontinuous compactology consists of all
weak-star closed, convex, circled, equicontinuous subsets of the continuous dual. -/
def equicontinuousCompactology : Set (Set (WeakDual ℂ E)) :=
  {A | EquicontinuousAt (fun l : A ↦ (l.val : E → ℂ)) 0 ∧ AbsConvex ℂ A ∧ IsClosed A}

variable [IsTopologicalAddGroup E] [PolynormableSpace ℂ E] [T2Space E]

/-- Paper: Lemma C.2.2.2, p. 849. The polar of every zero-neighborhood belongs to the
equicontinuous compactology. -/
theorem polar_mem_equicontinuousCompactology (U : Set E) (hU : U ∈ 𝓝 0) :
    StrongDual.toWeakDual '' (StrongDual.polar ℂ U) ∈ equicontinuousCompactology E := by
  let B : E →ₗ[ℂ] WeakDual ℂ E →ₗ[ℂ] ℂ :=
    (topDualPairing ℂ E).flip.compl₂ WeakDual.toStrongDual.toLinearMap
  have hpolar : StrongDual.toWeakDual '' StrongDual.polar ℂ U = B.polar U :=
    StrongDual.toWeakDual.image_eq_preimage_symm _
  rw [hpolar]
  refine ⟨?_, LinearMap.polar_AbsConvex (B := B) U, ?_⟩
  · rw [Metric.equicontinuousAt_iff_right]
    intro ε hε
    obtain ⟨a, ha, haε⟩ := NormedField.exists_norm_lt ℂ hε
    have hnear : a • U ∈ 𝓝 (0 : E) := by
      simpa using smul_mem_nhds_smul₀ (norm_pos_iff.mp ha) hU
    filter_upwards [hnear] with x hx φ
    obtain ⟨y, hy, rfl⟩ := hx
    change dist (φ.val 0) (φ.val (a • y)) < ε
    rw [map_zero, dist_zero_left, map_smul, norm_smul]
    exact (mul_le_of_le_one_right ha.le (φ.property y hy)).trans_lt haε
  · rw [B.polar_eq_biInter_preimage]
    exact isClosed_biInter fun x _ ↦
      Metric.isClosed_closedBall.preimage (WeakDual.eval_continuous x)

omit [T2Space E] in
/-- The bipolar of a closed absolutely convex zero-neighborhood is contained in it. -/
lemma topDual_bipolar_subset (U : Set E) (hU : U ∈ 𝓝 0) (hc : IsClosed U)
    (ha : AbsConvex ℂ U) :
    (topDualPairing ℂ E).polar (StrongDual.polar ℂ U) ⊆ U := by
  let : Module ℝ E := Module.restrictScalars ℝ ℂ E
  let : IsScalarTower ℝ ℂ E := IsScalarTower.restrictScalars ℝ ℂ E
  let : LocallyConvexSpace ℝ E := (PolynormableSpace.withSeminorms ℂ E).toLocallyConvexSpace
  intro x hx
  by_contra hxU
  obtain ⟨f, r, hfr, hrx⟩ := RCLike.geometric_hahn_banach_closed_point (𝕜 := ℂ)
    (ha.2.lift ℝ) hc hxU
  have hnorm (z : E) (hz : z ∈ U) : ‖f z‖ < r := by
    obtain ⟨c, hc, hcz⟩ := RCLike.exists_norm_eq_mul_self (f z)
    have h := hfr (c • z) (balanced_iff_smul_mem.mp ha.1 hc.le hz)
    rw [map_smul, smul_eq_mul] at h
    change RCLike.re (c * f z) < r at h
    simpa only [← hcz, RCLike.ofReal_re] using h
  have hr : 0 < r := (norm_nonneg _).trans_lt (hnorm 0 (mem_of_mem_nhds hU))
  have hf : (r : ℂ)⁻¹ • f ∈ StrongDual.polar ℂ U := by
    intro z hz
    change ‖(r : ℂ)⁻¹ * f z‖ ≤ 1
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr,
      ← div_eq_inv_mul, div_le_iff₀ hr, one_mul]
    exact (hnorm z hz).le
  have hbound := hx _ hf
  change ‖(r : ℂ)⁻¹ * f x‖ ≤ 1 at hbound
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr,
      ← div_eq_inv_mul, div_le_iff₀ hr, one_mul] at hbound
  change r < (f x).re at hrx
  exact (hrx.trans_le (Complex.re_le_norm _)).not_ge hbound

/-- The polar of a zero-neighborhood is weakly closed, absolutely convex and equicontinuous. -/
lemma topDual_polar_equicontinuousCompactology (U : Set E) (hU : U ∈ 𝓝 0) :
    StrongDual.toWeakDual '' (StrongDual.polar ℂ U) ∈ equicontinuousCompactology E := by
  let : UniformSpace E := IsTopologicalAddGroup.rightUniformSpace E
  have : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
  let A : Set (WeakDual ℂ E) := StrongDual.toWeakDual '' (StrongDual.polar ℂ U)
  have hA : A = (topDualPairing ℂ E).flip.polar U := by
    ext l
    constructor
    · rintro ⟨f, hf, rfl⟩
      exact hf
    · intro hl
      exact ⟨WeakDual.toStrongDual l, hl, WeakDual.toWeakDual_toStrongDual l⟩
  change EquicontinuousAt (fun l : A ↦ (l.val : E → ℂ)) 0 ∧ AbsConvex ℂ A ∧ IsClosed A
  refine ⟨?_, hA ▸ LinearMap.polar_AbsConvex _, hA ▸ LinearMap.polar_isClosed _ _⟩
  apply (equicontinuousAt_zero_iff_mapsTo (E := E) (F := ℂ) A).2
  intro V hV
  obtain ⟨ε, hε, hεV⟩ := Metric.mem_nhds_iff.mp hV
  let c : ℂ := (ε / 2 : ℝ)
  have hc : c ≠ 0 := by simp [c, ne_of_gt hε]
  refine ⟨c • U, (set_smul_mem_nhds_zero_iff hc).2 hU, ?_⟩
  intro f hf x hx
  obtain ⟨y, hy, rfl⟩ := hx
  apply hεV
  have hfy : ‖f y‖ ≤ 1 := by
    have hf' : f ∈ (topDualPairing ℂ E).flip.polar U := hA ▸ hf
    exact hf' y hy
  rw [Metric.mem_ball, dist_zero_right, map_smul, smul_eq_mul, norm_mul]
  have hc' : ‖c‖ = ε / 2 := by simp [c, hε.le]
  rw [hc']
  nlinarith [norm_nonneg (f y)]

/-- Paper: Lemma C.2.2.2, p. 849. The polars in E of the members of the equicontinuous
compactology form a zero-neighborhood basis for the original topology on E. -/
theorem nhds_zero_hasBasis_equicontinuousCompactology :
    (𝓝 (0 : E)).HasBasis (· ∈ equicontinuousCompactology E)
      (fun A ↦ (topDualPairing ℂ E).polar (WeakDual.toStrongDual '' A)) := by
  let : Module ℝ E := Module.restrictScalars ℝ ℂ E
  let : IsScalarTower ℝ ℂ E := IsScalarTower.restrictScalars ℝ ℂ E
  let : LocallyConvexSpace ℝ E := (PolynormableSpace.withSeminorms ℂ E).toLocallyConvexSpace
  have : LocallyConvexSpace ℂ E := by
    apply LocallyConvexSpace.ofBasisZero ℂ E _ _ (LocallyConvexSpace.convex_basis_zero ℝ E)
    intro s hs
    apply convex_of_nonneg_surjective_algebraMap ℂ
      (fun z hz ↦ RCLike.nonneg_iff_exists_ofReal.mp (show 0 ≤ z from hz))
    exact hs.2
  refine ⟨fun V ↦ ⟨?_, ?_⟩⟩
  · intro hV
    obtain ⟨U, ⟨hU, hclosed, habs⟩, hUV⟩ := (nhds_hasBasis_absConvex_closed ℂ E).mem_iff.mp hV
    refine ⟨StrongDual.toWeakDual '' (StrongDual.polar ℂ U),
      topDual_polar_equicontinuousCompactology E U hU, ?_⟩
    have heq : WeakDual.toStrongDual '' (StrongDual.toWeakDual '' (StrongDual.polar ℂ U)) =
        StrongDual.polar ℂ U := by
      ext f
      constructor
      · rintro ⟨l, ⟨g, hg, rfl⟩, rfl⟩
        simpa only [StrongDual.toStrongDual_toWeakDual] using hg
      · intro hf
        exact ⟨StrongDual.toWeakDual f, ⟨f, hf, rfl⟩, StrongDual.toStrongDual_toWeakDual f⟩
    rw [heq]
    exact (topDual_bipolar_subset E U hU hclosed habs).trans hUV
  · rintro ⟨A, hA, hAV⟩
    apply mem_of_superset _ hAV
    have hb : (uniformity ℂ).HasBasis (fun V : Set ℂ ↦ V ∈ 𝓝 (0 : ℂ))
        (fun V ↦ (fun x : ℂ × ℂ ↦ x.2 - x.1) ⁻¹' V) := by
      rw [uniformity_eq_comap_nhds_zero]
      exact (𝓝 (0 : ℂ)).basis_sets.comap _
    have heq := hb.equicontinuousAt_iff_right.mp hA.1
    obtain ⟨U, hU, hmaps⟩ := eventually_iff_exists_mem.mp
      (heq (Metric.closedBall 0 1) (Metric.closedBall_mem_nhds 0 one_pos))
    apply mem_of_superset hU
    intro x hx f hf
    obtain ⟨l, hl, rfl⟩ := hf
    have h := hmaps x hx ⟨l, hl⟩
    change ‖WeakDual.toStrongDual l x‖ ≤ 1
    simpa only [mem_preimage, map_zero, sub_zero, Metric.mem_closedBall, dist_zero_right,
      WeakDual.toStrongDual_apply] using h

/-- An equicontinuous family in the weak dual lies in the polar of a zero-neighborhood. -/
private theorem exists_weakDual_polar_superset (U : Set (WeakDual ℂ E))
    (hU : EquicontinuousAt (fun φ : U ↦ (φ.val : E → ℂ)) 0) :
    ∃ V ∈ 𝓝 (0 : E), U ⊆ StrongDual.toWeakDual '' (StrongDual.polar ℂ V) := by
  let V : Set E := {x | ∀ φ ∈ U, ‖φ x‖ ≤ 1}
  refine ⟨V, ?_, ?_⟩
  · filter_upwards [Metric.equicontinuousAt_iff_right.mp hU 1 one_pos] with x hx
    intro φ hφ
    have h := hx ⟨φ, hφ⟩
    simpa only [map_zero, dist_zero_left] using h.le
  · intro φ hφ
    exact ⟨φ.toStrongDual, fun x hx ↦ hx φ hφ, WeakDual.toWeakDual_toStrongDual φ⟩

/-- Paper: §C.2.2.3, p. 848. The weak-star closed convex circled hull of an
equicontinuous set with zero adjoined belongs to the equicontinuous compactology. -/
theorem weakDual_closedHull_mem_equicontinuousCompactology (U : Set (WeakDual ℂ E))
    (hU : EquicontinuousAt (fun φ : U ↦ (φ.val : E → ℂ)) 0) :
    closure (absConvexHull ℂ (insert 0 U)) ∈ equicontinuousCompactology E := by
  obtain ⟨V, hV, hsub⟩ := exists_weakDual_polar_superset E U hU
  have hP := polar_mem_equicontinuousCompactology E V hV
  have hzero : (0 : WeakDual ℂ E) ∈ StrongDual.toWeakDual '' (StrongDual.polar ℂ V) :=
    ⟨0, StrongDual.zero_mem_polar ℂ V, map_zero StrongDual.toWeakDual⟩
  let H := closure (absConvexHull ℂ (insert 0 U))
  have hHull : H ⊆ StrongDual.toWeakDual '' (StrongDual.polar ℂ V) :=
    closure_minimal (absConvexHull_min (insert_subset hzero hsub) hP.2.1) hP.2.2
  exact ⟨hP.1.comp (fun φ : H ↦ ⟨φ.val, hHull φ.property⟩),
    AbsConvex.closure absConvex_absConvexHull, isClosed_closure⟩

/-- Paper: §C.2.2.3, p. 848. Each member of the equicontinuous compactology is
weak-star compact. -/
theorem isCompact_of_mem_equicontinuousCompactology {U : Set (WeakDual ℂ E)}
    (hU : U ∈ equicontinuousCompactology E) : IsCompact U := by
  let : ContinuousSMul ℂ E := PolynormableSpace.continuousSMul ℂ E
  obtain ⟨V, hV, hsub⟩ := exists_weakDual_polar_superset E U hU.1
  have hpolar : StrongDual.toWeakDual '' (StrongDual.polar ℂ V) = WeakDual.polar ℂ V :=
    StrongDual.toWeakDual.image_eq_preimage_symm _
  exact (isCompact_weakDual_polar hV).of_isClosed_subset hU.2.2 (hpolar ▸ hsub)

end Compactology

-- The kernel isomorphism on p. 850 and its null-net criterion are stated in Sec2a_part2
-- after the projective tensor product. The one-factor nuclearity result is euclideanSchwartz_nuclear.

end RiemannMasullo
