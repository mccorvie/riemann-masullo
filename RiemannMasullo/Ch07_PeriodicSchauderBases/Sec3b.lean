module

public import RiemannMasullo.AppC_LCTVS.Sec4
import Mathlib.Analysis.Convex.TotallyBounded
public import RiemannMasullo.Ch07_PeriodicSchauderBases.Sec3a
public import RiemannMasullo.AppD_SchwartzBruhat.Sec1d
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient

import RiemannMasullo.ForMathlib.Analysis.LocallyConvex.SeparatingDual

/-! # Pettis averaging, invariants and isotypes -/

@[expose] public noncomputable section

namespace RiemannMasullo

open Bornology Filter Function MeasureTheory Set Topology
open scoped InnerProductSpace NNReal

section Isotypes

variable {G E : Type*} [Monoid G] [TopologicalSpace G]
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]

/-- Paper: Corollary 7.3.3.3(2), p. 337. An isotypic subspace is the common
eigenspace for the given character. For the trivial character it is the
fixed subspace in Lemma 7.3.3.1(2) and for the regular action it is the
isotype of Terminology 7.3.2.1. -/
def actionIsotype (ρ : G →* (E →L[ℂ] E)) (ω : PontryaginDual G) : Submodule ℂ E :=
  ⨅ g : G, LinearMap.ker ((ρ g).toLinearMap - (ω g : ℂ) • LinearMap.id)

/-- Paper: Corollary 7.3.3.3(2), p. 337. A vector lies in the isotype exactly
when every group element acts on it by the specified character value. -/
theorem mem_actionIsotype (ρ : G →* (E →L[ℂ] E)) (ω : PontryaginDual G) (u : E) :
    u ∈ actionIsotype ρ ω ↔ ∀ g : G, ρ g u = (ω g : ℂ) • u := by
  simp [actionIsotype, Submodule.mem_iInf, sub_eq_zero]

/-- Paper: Lemma 7.3.3.1(2), p. 334 and Corollary 7.3.3.3(2), p. 337.
The isotypic subspace is closed in the original topology. -/
theorem isClosed_actionIsotype [T2Space E] [ContinuousSMul ℂ E] (ρ : G →* (E →L[ℂ] E)) (ω : PontryaginDual G) :
    IsClosed (actionIsotype ρ ω : Set E) := by
  rw [actionIsotype, Submodule.coe_iInf]
  refine isClosed_iInter fun g ↦ ?_
  rw [← LinearMap.eqLocus_eq_ker_sub]
  exact isClosed_eq (ρ g).continuous (continuous_const_smul (ω g : ℂ))

variable [MeasurableSpace G]

/-- Paper: (7.3.3.6), p. 337. See also (7.3.3.1), (7.3.3.9) and (7.3.3.14). An unnormalized
isotypic averaging operator represents the integrals of the character-twisted
orbits against every continuous linear functional. The trivial character
gives the untwisted average. -/
def IsPettisIsotypicAverageOn (μ : Measure G) (X : Set G)
    (ρ : G →* (E →L[ℂ] E)) (ω : PontryaginDual G) (P : E →L[ℂ] E) : Prop :=
  ∀ u : E, HasPettisIntegral (.positive (μ.restrict X))
    (fun g : G ↦ star (ω g : ℂ) • ρ g u) (P u)

/-- Paper: (7.3.3.5), p. 336. The untwisted average of a fixed vector equals
the vector times the mass of the compact group. -/
theorem IsPettisIsotypicAverageOn.apply_fixed [T2Space E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℂ E] [LocallyConvexSpace ℝ E] (μ : Measure G) [IsFiniteMeasure μ]
    (ρ : G →* (E →L[ℂ] E)) (P : E →L[ℂ] E)
    (hP : IsPettisIsotypicAverageOn μ univ ρ 1 P) (u : E) (hu : ∀ g, ρ g u = u) :
    P u = μ.real univ • u := by
  have : SeparatingDual ℂ E := locallyConvexSpace_separatingDual ℂ E
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).2
  intro φ
  obtain ⟨_, he⟩ := hP u
  have h := LinearMap.congr_fun he φ
  change φ (P u) = ∫ g, φ (star ((1 : PontryaginDual G) g : ℂ) • ρ g u)
    ∂(μ.restrict univ) at h
  calc
    φ (P u) = μ.real univ • φ u := by
      simpa only [Measure.restrict_univ, PontryaginDual.one_apply, Circle.coe_one, star_one,
        one_smul, hu, integral_const] using h
    _ = φ (μ.real univ • u) := ((φ.restrictScalars ℝ).map_smul _ _).symm

end Isotypes

open scoped Pointwise in
/-- A weakly integrable map taking values almost everywhere in a compact convex set
containing zero has a Pettis integral in the set scaled by the total measure. -/
theorem exists_hasPettisIntegral_mem_smul_of_isCompact_convex {X E : Type*} [MeasurableSpace X]
    [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] (μ : Measure X) [IsFiniteMeasure μ]
    {f : X → E} (hi : PettisWeaklyIntegrable (.positive μ) f) {C : Set E} (hc : IsCompact C)
    (hconv : Convex ℝ C) (hzero : 0 ∈ C) (hmem : ∀ᵐ x ∂μ, f x ∈ C) :
    ∃ v ∈ μ.real univ • C, HasPettisIntegral (.positive μ) f v := by
  let L := toPettisWeakCompletion E
  let B : Module.Dual ℂ (StrongDual ℂ E) →ₗ[ℂ] (StrongDual ℂ E) →ₗ[ℂ] ℂ := .id
  have : T2Space (PettisWeakCompletion E) :=
    (WeakBilin.isEmbedding (B := B) Function.injective_id).t2Space
  have hL : Continuous L := WeakBilin.continuous_of_continuous_eval B fun φ ↦ φ.continuous
  let w := pettisWeakIntegral (.positive μ) f hi
  let d := μ.real univ
  by_cases hz : μ = 0
  · subst μ
    refine ⟨0, ⟨0, hzero, smul_zero _⟩, hi, ?_⟩
    apply LinearMap.ext
    intro φ
    change φ 0 = ∫ x, φ (f x) ∂(0 : Measure X)
    simp
  have : NeZero μ := ⟨hz⟩
  have hd : 0 < d := measureReal_univ_pos
  have hw : d⁻¹ • w ∈ L '' C := by
    by_contra hn
    obtain ⟨l, r, hl, hr⟩ := RCLike.geometric_hahn_banach_closed_point (𝕜 := ℂ)
      (hconv.linear_image (L.restrictScalars ℝ)) (hc.image hL).isClosed hn
    obtain ⟨φ, hφ⟩ := (B.rightDualEquiv LinearMap.SeparatingRight.id).surjective l
    change WeakBilin.eval B φ = l at hφ
    subst l
    have hs : ∀ᵐ x ∂μ, (φ (f x)).re ≤ r := hmem.mono fun x hx ↦
      (hl (L (f x)) ⟨f x, hx, rfl⟩).le
    have hφi : Integrable (fun x ↦ φ (f x)) μ := hi φ
    have hb := integral_mono_ae hφi.re (integrable_const r) hs
    rw [integral_re hφi, integral_const] at hb
    change r < (d⁻¹ • ∫ x, φ (f x) ∂μ).re at hr
    rw [Complex.real_smul, Complex.re_ofReal_mul, lt_inv_mul_iff₀ hd] at hr
    exact hr.not_ge hb
  obtain ⟨u, hu, he⟩ := hw
  refine ⟨d • u, ⟨u, hu, rfl⟩, hi, ?_⟩
  exact ((L.restrictScalars ℝ).map_smul d u).trans (he ▸ smul_inv_smul₀ hd.ne' w)

open scoped Pointwise in
/-- Integration of a jointly continuous family of linear operators against a finite
positive measure concentrated on a compact set gives a continuous linear operator. -/
theorem existsUnique_pettisIntegral_continuousFamily {X E : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E] [T2Space E]
    [ContinuousSMul ℂ E] [LocallyConvexSpace ℝ E] [QuasiCompleteSpace ℂ E] [SeparatingDual ℂ E]
    (μ : Measure X) [IsFiniteMeasure μ] {K : Set X} (hK : IsCompact K) (hμ : ∀ᵐ x ∂μ, x ∈ K)
    (A : X → E →L[ℂ] E) (hA : Continuous fun p : X × E ↦ A p.1 p.2) :
    ∃! P : E →L[ℂ] E, ∀ u, HasPettisIntegral (.positive μ) (fun x ↦ A x u) (P u) := by
  have : ContinuousSMul ℝ E := IsScalarTower.continuousSMul ℂ
  let C (u : E) := closure (convexHull ℝ (insert 0 ((fun x ↦ A x u) '' K)))
  have hi (u : E) : PettisWeaklyIntegrable (.positive μ) (fun x ↦ A x u) := by
    intro φ
    have hcont : Continuous (fun x ↦ φ (A x u)) :=
      φ.continuous.comp (hA.comp (continuous_id.prodMk continuous_const))
    obtain ⟨r, hr⟩ := hK.exists_bound_of_continuousOn hcont.continuousOn
    exact (integrable_const (μ := μ) r).mono' hcont.aestronglyMeasurable (hμ.mono hr)
  have hP (u : E) : ∃ v ∈ μ.real univ • C u,
      HasPettisIntegral (.positive μ) (fun x ↦ A x u) v := by
    have hc : IsCompact (insert 0 ((fun x ↦ A x u) '' K)) :=
      (hK.image (hA.comp (continuous_id.prodMk continuous_const))).insert 0
    apply exists_hasPettisIntegral_mem_smul_of_isCompact_convex μ (hi u)
      (isCompact_closure_of_totallyBounded_quasiComplete (𝕜 := ℂ) hc.totallyBounded.convexHull)
      (convex_convexHull ..).closure (subset_closure (subset_convexHull _ _ (mem_insert _ _)))
    exact hμ.mono fun x hx ↦ subset_closure (subset_convexHull _ _
      (mem_insert_of_mem _ ⟨x, hx, rfl⟩))
  choose P hbound hP using hP
  have hdual {v : E} {f : X → E} (h : HasPettisIntegral (.positive μ) f v) (φ : StrongDual ℂ E) :
      φ v = ∫ x, φ (f x) ∂μ := by
    obtain ⟨_, he⟩ := h
    exact congrArg (fun z : PettisWeakCompletion E ↦
      (show Module.Dual ℂ (StrongDual ℂ E) from z) φ) he
  let L : E →ₗ[ℂ] E :=
    { toFun := P
      map_add' := by
        intro u v
        apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).2
        intro φ
        rw [map_add, hdual (hP (u + v)), hdual (hP u), hdual (hP v)]
        simp only [map_add]
        exact integral_add (hi u φ) (hi v φ)
      map_smul' := by
        intro c u
        apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).2
        intro φ
        rw [map_smul, hdual (hP (c • u)), hdual (hP u)]
        simp only [map_smul, integral_smul, RingHom.id_apply] }
  have hcont : Continuous L := by
    apply continuous_of_tendsto_nhds_zero L
    apply (nhds_hasBasis_absConvex_closed ℝ E).tendsto_right_iff.2
    intro V hV
    let d := μ.real univ
    have hF : Continuous (fun p : X × E ↦ d • A p.1 p.2) := hA.const_smul d
    obtain ⟨U, W, _, hopen, hU, hW, hprod⟩ :=
      generalized_tube_lemma hK (isCompact_singleton (x := (0 : E)))
      (isOpen_interior.preimage hF) (by
        rintro ⟨x, u⟩ ⟨_, hu⟩
        have hu' : u = 0 := hu
        simpa [hu'] using mem_interior_iff_mem_nhds.mpr hV.1)
    filter_upwards [hopen.mem_nhds (hW (mem_singleton _))] with u hu
    obtain ⟨v, hv, he⟩ := hbound u
    change P u ∈ V
    rw [← he]
    apply (closure_minimal (t := (fun z : E ↦ d • z) ⁻¹' V) _
      (hV.2.1.preimage (continuous_const_smul d))) hv
    apply convexHull_min _ (hV.2.2.2.smul_preimage d)
    rintro _ (rfl | ⟨x, hx, rfl⟩)
    · simpa using mem_of_mem_nhds hV.1
    · exact interior_subset (s := V) (hprod (show (x, u) ∈ U ×ˢ W from ⟨hU hx, hu⟩))
  refine ⟨⟨L, hcont⟩, hP, fun Q hQ ↦ ?_⟩
  ext u
  exact (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).2 fun φ ↦
    (hdual (hQ u) φ).trans (hdual (hP u) φ).symm

section Averaging

variable {G E : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G] [LocallyCompactSpace G]
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [T2Space E] [ContinuousSMul ℂ E] [LocallyConvexSpace ℝ E]
  [hE : QuasiCompleteSpace ℂ E]
  (μ : Measure G) [hμ : μ.IsHaarMeasure]
  (ρ : G →* (E →L[ℂ] E))
  (hρ : Continuous (fun p : G × E ↦ ρ p.1 p.2))

include hE hμ hρ

/-- Paper: Lemma 7.3.3.1(1), p. 334. On a compact group the orbit integrals
give a unique continuous linear averaging operator, under equicontinuity
or sequential equicontinuity on a bornological space. -/
theorem existsUnique_compactActionAverage [CompactSpace G]
    (h : EquicontinuousAt (fun g : G ↦ (ρ g : E → E)) 0 ∨
      ((∀ p : Seminorm ℂ E, (∀ B : Set E, IsVonNBounded ℂ B → BddAbove (p '' B)) →
          Continuous p) ∧
        ∀ (u : ℕ → E) (v : E), Tendsto u atTop (𝓝 v) →
          TendstoUniformly (fun n g ↦ ρ g (u n)) (fun g ↦ ρ g v) atTop)) :
    ∃! P : E →L[ℂ] E, IsPettisIsotypicAverageOn μ univ ρ 1 P := by
  have : SeparatingDual ℂ E := locallyConvexSpace_separatingDual ℂ E
  simpa [IsPettisIsotypicAverageOn] using
    existsUnique_pettisIntegral_continuousFamily μ (K := univ) isCompact_univ
      (ae_of_all _ fun _ ↦ mem_univ _) (fun g ↦ ρ g) hρ

/-- Paper: Corollary 7.3.3.3(1), p. 337. The character-weighted orbit integrals give a
unique continuous linear operator. Terminology 7.3.3.2 on p. 337 also admits the
equicontinuous case of Lemma 7.3.3.1. -/
theorem existsUnique_compactActionIsotypicAverage [CompactSpace G]
    (h : EquicontinuousAt (fun g : G ↦ (ρ g : E → E)) 0 ∨
      ((∀ p : Seminorm ℂ E, (∀ B : Set E, IsVonNBounded ℂ B → BddAbove (p '' B)) →
          Continuous p) ∧
        ∀ (u : ℕ → E) (v : E), Tendsto u atTop (𝓝 v) →
          TendstoUniformly (fun n g ↦ ρ g (u n)) (fun g ↦ ρ g v) atTop))
    (ω : PontryaginDual G) :
    ∃! P : E →L[ℂ] E, IsPettisIsotypicAverageOn μ univ ρ ω P := by
  have : SeparatingDual ℂ E := locallyConvexSpace_separatingDual ℂ E
  let A (g : G) := star (ω g : ℂ) • ρ g
  have hA : Continuous (fun p : G × E ↦ A p.1 p.2) :=
    (show Continuous (fun p : G × E ↦ star (ω p.1 : ℂ)) from by fun_prop).smul hρ
  simpa [IsPettisIsotypicAverageOn, A] using
    existsUnique_pettisIntegral_continuousFamily μ (K := univ) isCompact_univ
      (ae_of_all _ fun _ ↦ mem_univ _) A hA

end Averaging

section InvariantTests

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] (k : Subgroup G) (hk : IsCompact (k : Set G))
  (hG : IsCompactlyGeneratedGroup G) (hann : IsCompactlyGeneratedGroup (lcaAnnihilator k))

include hk hG hann

/-- Paper: Remark 7.3.3.2, p. 335. The k-invariant tests form a closed subspace
of the Schwartz–Bruhat space on G. -/
theorem isClosed_schwartzBruhatInvariantSubmodule :
    IsClosed (schwartzBruhatInvariantSubmodule k : Set (SchwartzBruhat G)) := by
  have hEval (x : G) : Continuous (fun f : SchwartzBruhat G ↦ f x) := by
    let ev : SchwartzBruhat G →ₗ[ℂ] ℂ :=
      (LinearMap.proj x).comp (schwartzBruhatSubmodule G).subtype
    refine (norm_withSeminorms ℂ ℂ).continuous_of_continuous_comp ev fun _ ↦ ?_
    refine schwartzBruhat_continuous_seminorm ((normSeminorm ℂ ℂ).comp ev) fun a e ↦ ?_
    exact (continuous_schwartzBruhatStage_eval a e x).norm
  have hSet : (schwartzBruhatInvariantSubmodule k : Set (SchwartzBruhat G)) =
      ⋂ (x : G) (u : k), {f : SchwartzBruhat G | f (x * u.val) = f x} := by
    ext f
    simp only [SetLike.mem_coe, mem_schwartzBruhatInvariantSubmodule_iff, mem_iInter, mem_ofPred_eq]
  rw [hSet]
  exact isClosed_iInter fun x ↦ isClosed_iInter fun u ↦ isClosed_eq (hEval (x * u.val)) (hEval x)

/-- Pullback from the full structural stage with kernel `k` identifies that stage with the
`k`-invariant tests. Its inverse is the stage retraction given by averaging over `k`. -/
private theorem invariantSchwartzBruhat_stage_equiv :
    ∃ (a : BruhatStructuralPair G) (e : ElementaryLCAPresentation a.quotient),
      Nonempty (SchwartzBruhatStage e ≃L[ℂ] schwartzBruhatInvariantSubmodule k) := by
  classical
  let top : (⊤ : Subgroup G) ≃ₜ* G :=
    { Subgroup.topEquiv with
      continuous_toFun := continuous_subtype_val
      continuous_invFun := continuous_id.subtype_mk _ }
  let a : BruhatStructuralPair G :=
    ⟨(⊤, OrderDual.toDual k), isOpen_univ,
      isCompactlyGeneratedGroup_of_continuousMulEquiv top.symm hG,
      ⟨hk.isClosed, isOpen_lcaAnnihilator k hk, hann⟩, le_top⟩
  let e := Classical.choice a.elementary
  let M := schwartzBruhatInvariantSubmodule k
  let pullback : SchwartzBruhatStage e →L[ℂ] M := (schwartzBruhatStageCLM a e).codRestrict M (by
    intro f
    apply (mem_schwartzBruhatInvariantSubmodule_iff k _).mpr
    intro x u
    change schwartzBruhatStageRealization a e f (x * u.val) =
      schwartzBruhatStageRealization a e f x
    rw [mul_comm x u.val]
    exact stage_realization_mul_kernel a e f u.property x)
  obtain ⟨R, hR, hAverage⟩ := schwartzBruhatStage_average_retraction a e
  let descend := R.comp M.subtypeL
  have hleft (f : SchwartzBruhatStage e) : descend (pullback f) = f := hR f
  have hright (f : M) : pullback (descend f) = f := by
    apply Subtype.ext
    apply SchwartzBruhat.ext
    intro x
    change schwartzBruhatStageRealization a e (R f.val) x = f.val x
    rw [hAverage]
    let : MeasurableSpace k := borel k
    let : BorelSpace k := ⟨rfl⟩
    let : CompactSpace k := isCompact_iff_compactSpace.mp hk
    let U : TopologicalSpace.PositiveCompacts k := ⟨⟨univ, isCompact_univ⟩, by simp⟩
    let : IsProbabilityMeasure (Measure.haarMeasure U) := ⟨Measure.haarMeasure_self⟩
    change (if x ∈ (⊤ : Subgroup G) then ∫ u : k, f.val (u.val * x) ∂Measure.haarMeasure U
      else 0) = f.val x
    rw [ite_eq_left (Subgroup.mem_top x)]
    have hinv (u : k) : f.val (u.val * x) = f.val x := by
      rw [mul_comm u.val x]
      exact (mem_schwartzBruhatInvariantSubmodule_iff k f.val).mp f.property x u
    simp only [hinv, integral_const, probReal_univ, one_smul]
  exact ⟨a, e, ⟨ContinuousLinearEquiv.equivOfInverse pullback descend hleft hright⟩⟩

/-- Paper: Remark 7.3.3.2, p. 335. The space of k-invariant Schwartz–Bruhat
functions on G is Fréchet. -/
theorem invariantSchwartzBruhat_frechet : IsFrechetTVS (schwartzBruhatInvariantSubmodule k) := by
  obtain ⟨_, e, ⟨stageEquiv⟩⟩ := invariantSchwartzBruhat_stage_equiv k hk hG hann
  obtain ⟨_, _, hmet, hcomplete⟩ : IsFrechetTVS (SchwartzBruhatStage e) :=
    elementarySchwartz_isFrechet
  refine ⟨inferInstance, inferInstance, stageEquiv.symm.toHomeomorph.isEmbedding.metrizableSpace, ?_⟩
  let M := schwartzBruhatInvariantSubmodule k
  let : UniformSpace M := IsTopologicalAddGroup.rightUniformSpace M
  let : IsUniformAddGroup M := isUniformAddGroup_of_addCommGroup
  rw [IsUniformAddGroup.rightUniformSpace_eq] at hcomplete
  exact ((AddMonoidHom.isUniformInducing_of_isInducing (f := stageEquiv.toContinuousLinearMap)
    stageEquiv.toHomeomorph.isEmbedding.isInducing).completeSpace_congr
    stageEquiv.surjective).mp hcomplete

/-- Paper: Remark 7.3.3.2, p. 335. The space of k-invariant Schwartz–Bruhat
functions on G is nuclear. -/
theorem invariantSchwartzBruhat_nuclear.{v} :
    IsNuclearTVS.{v} (schwartzBruhatInvariantSubmodule k) := by
  obtain ⟨_, e, ⟨stageEquiv⟩⟩ := invariantSchwartzBruhat_stage_equiv k hk hG hann
  exact nuclear_of_equiv stageEquiv
    (elementarySchwartz_nuclear : IsNuclearTVS.{v} (SchwartzBruhatStage e))

section

omit hk hG hann in
/-- The full structural stage whose kernel is the given good subgroup. -/
private def invariantFullStage (K : Subgroup G) (hgen : IsCompactlyGeneratedGroup G)
    (hgood : IsBruhatGoodSubgroup K) : BruhatStructuralPair G :=
  ⟨(⊤, OrderDual.toDual K), isOpen_univ,
    isCompactlyGeneratedGroup_of_continuousMulEquiv
      (show G ≃ₜ* (⊤ : Subgroup G) from
        ⟨Subgroup.topEquiv.symm, continuous_id.subtype_mk _, continuous_subtype_val⟩) hgen,
    hgood, le_top⟩

omit hk hG hann in
/-- In a full stage the structural quotient is the quotient of the ambient group. -/
private theorem invariantFullStage_quotient (K : Subgroup G) (hgen : IsCompactlyGeneratedGroup G)
    (hgood : IsBruhatGoodSubgroup K) :
    ∃ w : (invariantFullStage K hgen hgood).quotient ≃ₜ* G ⧸ K,
      ∀ x : G, w (QuotientGroup.mk ⟨x, Subgroup.mem_top x⟩) = QuotientGroup.mk x := by
  let N := K.comap (⊤ : Subgroup G).subtype
  let w := QuotientGroup.congr N K Subgroup.topEquiv (by
    ext x
    constructor
    · rintro ⟨y, hy, he⟩
      have h : (y : G) = x := he
      exact h ▸ hy
    · intro hx
      exact ⟨⟨x, Subgroup.mem_top x⟩, hx, rfl⟩)
  exact ⟨{ w with
    continuous_toFun := (QuotientGroup.isQuotientMap_mk N).continuous_iff.mpr
      (QuotientGroup.continuous_mk.comp continuous_subtype_val)
    continuous_invFun := (QuotientGroup.isQuotientMap_mk K).continuous_iff.mpr
      (QuotientGroup.continuous_mk.comp (continuous_id.subtype_mk _)) },
    fun _ ↦ rfl⟩

omit hk hG hann in
/-- The maximal stage on an elementary group exhausts its Schwartz–Bruhat space. -/
private theorem invariantFullStage_elementary_equiv (e : ElementaryLCAPresentation G) :
    ∃ I : SchwartzBruhatStage e ≃L[ℂ] SchwartzBruhat G,
      ∀ f (x : G), I f x = f (e.equiv x).toAdd := by
  obtain ⟨hgen, heucl⟩ := (lca_elementary_iff (G := G)).mpr ⟨e⟩
  let hgood := (isBruhatGoodSubgroup_bot_iff (G := G)).mpr heucl
  let a := invariantFullStage ⊥ hgen hgood
  obtain ⟨w, hw⟩ := invariantFullStage_quotient (⊥ : Subgroup G) hgen hgood
  let v : (G ⧸ (⊥ : Subgroup G)) ≃ₜ* G :=
    { QuotientGroup.quotientBot with
      continuous_toFun := (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr continuous_id
      continuous_invFun := QuotientGroup.continuous_mk }
  let d : ElementaryLCAPresentation a.quotient := { e with equiv := (w.trans v).trans e.equiv }
  let j : SchwartzBruhatStage e →L[ℂ] SchwartzBruhat G := schwartzBruhatStageCLM a d
  have hsurj : Surjective j := by
    intro f
    obtain ⟨b, e', s, hs⟩ := (mem_schwartzBruhatSubmodule_iff f.val).mp f.property
    have hba : b ≤ a := ⟨le_top, bot_le (a := OrderDual.ofDual b.val.2)⟩
    obtain ⟨L, hL, _⟩ := schwartzBruhatStage_transition hba e' d
    exact ⟨L s, Subtype.ext ((hL s).trans hs)⟩
  obtain ⟨R, hR, _⟩ := schwartzBruhatStage_average_retraction a d
  have hleft : LeftInverse R j := hR
  refine ⟨ContinuousLinearEquiv.equivOfInverse j R hleft (hleft.rightInverse_of_surjective hsurj),
    fun f x ↦ ?_⟩
  change schwartzBruhatStageRealization a d f x = _
  rw [schwartzBruhatStageRealization_apply, dite_eq_left (show x ∈ a.val.1 from Subgroup.mem_top x)]
  change f (e.equiv (v (w (QuotientGroup.mk ⟨x, Subgroup.mem_top x⟩)))).toAdd = _
  rw [hw]
  rfl

end

/-- Paper: Remark 7.3.3.2, p. 335. Pullback along the quotient map identifies
the Schwartz–Bruhat space on G/k with the k-invariant tests on G. -/
theorem exists_invariantSchwartzBruhat_pullback_equiv :
    ∃ e : SchwartzBruhat (G ⧸ k) ≃L[ℂ] schwartzBruhatInvariantSubmodule k,
      ∀ f x, (e f).val x = f (QuotientGroup.mk x) := by
  classical
  let Q := G ⧸ k
  let : T1Space Q := QuotientGroup.t1Space_iff.mpr hk.isClosed
  let hgood : IsBruhatGoodSubgroup k := ⟨hk.isClosed, isOpen_lcaAnnihilator k hk, hann⟩
  let a := invariantFullStage k hG hgood
  let e := Classical.choice a.elementary
  obtain ⟨w, hw⟩ := invariantFullStage_quotient k hG hgood
  let d : ElementaryLCAPresentation Q := { e with equiv := w.symm.trans e.equiv }
  obtain ⟨J, hJ⟩ := invariantFullStage_elementary_equiv d
  let M := schwartzBruhatInvariantSubmodule k
  let j : SchwartzBruhatStage e →L[ℂ] M := (schwartzBruhatStageCLM a e).codRestrict M (by
    intro f
    apply (mem_schwartzBruhatInvariantSubmodule_iff k _).mpr
    intro x u
    change schwartzBruhatStageRealization a e f (x * u.val) =
      schwartzBruhatStageRealization a e f x
    rw [mul_comm x u.val]
    exact stage_realization_mul_kernel a e f u.property x)
  obtain ⟨R, hR, havg⟩ := schwartzBruhatStage_average_retraction a e
  let r := R.comp M.subtypeL
  have hleft : LeftInverse r j := hR
  have hright : RightInverse r j := by
    intro f
    apply Subtype.ext
    apply SchwartzBruhat.ext
    intro x
    change schwartzBruhatStageRealization a e (R f.val) x = f.val x
    rw [havg]
    let : MeasurableSpace k := borel k
    let : BorelSpace k := ⟨rfl⟩
    let : CompactSpace k := isCompact_iff_compactSpace.mp hk
    let U : TopologicalSpace.PositiveCompacts k := ⟨⟨univ, isCompact_univ⟩, by simp⟩
    let : IsProbabilityMeasure (Measure.haarMeasure U) := ⟨Measure.haarMeasure_self⟩
    change (if x ∈ (⊤ : Subgroup G) then ∫ u : k, f.val (u.val * x) ∂Measure.haarMeasure U
      else 0) = f.val x
    rw [ite_eq_left (Subgroup.mem_top x)]
    have hinv (u : k) : f.val (u.val * x) = f.val x := by
      rw [mul_comm u.val x]
      exact (mem_schwartzBruhatInvariantSubmodule_iff k f.val).mp f.property x u
    simp only [hinv, integral_const, probReal_univ, one_smul]
  let A := ContinuousLinearEquiv.equivOfInverse j r hleft hright
  refine ⟨J.symm.trans A, fun f x ↦ ?_⟩
  change schwartzBruhatStageRealization a e (J.symm f) x = f (QuotientGroup.mk x)
  rw [schwartzBruhatStageRealization_apply, dite_eq_left (show x ∈ a.val.1 from Subgroup.mem_top x)]
  have he := hJ (J.symm f) (QuotientGroup.mk x)
  rw [J.apply_symm_apply, ← hw x] at he
  change f (w (QuotientGroup.mk ⟨x, Subgroup.mem_top x⟩)) =
    J.symm f (e.equiv (w.symm (w (QuotientGroup.mk ⟨x, Subgroup.mem_top x⟩)))).toAdd at he
  rw [w.symm_apply_apply] at he
  exact he.symm.trans (congrArg f (hw x))

/-- Paper: Remark 7.3.3.2, p. 335. If the quotient is infinite, the topology of
the invariant Schwartz–Bruhat space cannot be given by a Banach norm. -/
theorem invariantSchwartzBruhat_not_normable [Infinite (G ⧸ k)] :
    ¬ IsNormableSpace ℂ (schwartzBruhatInvariantSubmodule k) := by
  classical
  intro h
  let Q := G ⧸ k
  let : T1Space Q := QuotientGroup.t1Space_iff.mpr hk.isClosed
  obtain ⟨e, _⟩ := exists_invariantSchwartzBruhat_pullback_equiv k hk hG hann
  let V := SchwartzBruhat Q
  let : IsNormableSpace ℂ V := e.isNormableSpace
  let : T2Space V := schwartzBruhat_t2_of_stages
  let : SeminormedAddCommGroup V := IsNormableSpace.toSeminormedAddCommGroup ℂ V
  let : NormedSpace ℂ V := IsNormableSpace.toNormedSpace ℂ V
  let : MontelSpace ℂ V := schwartzBruhat_montel
  have hC : IsCompact (Metric.closedBall (0 : V) 1) :=
    MontelSpace.isCompact_of_isClosed_of_isVonNBounded ℂ Metric.isClosed_closedBall
      (NormedSpace.isVonNBounded_closedBall ℂ V 1)
  let : FiniteDimensional ℂ V := FiniteDimensional.of_totallyBounded_nhds_zero ℂ
    (Metric.closedBall_mem_nhds 0 zero_lt_one) hC.totallyBounded
  let n := Module.finrank ℂ V + 1
  let x (i : Fin n) : Q := Infinite.natEmbedding Q i.val
  have hx : Injective x := fun _ _ he ↦ Fin.ext ((Infinite.natEmbedding Q).injective he)
  have htest (i : Fin n) : ∃ f : V, f (x i) = 1 ∧ ∀ j, j ≠ i → f (x j) = 0 := by
    let S := x '' {j | j ≠ i}
    have hS : S.Finite := (Set.toFinite {j | j ≠ i}).image x
    have hi : x i ∈ Sᶜ := fun ⟨j, hj, he⟩ ↦ hj (hx he)
    obtain ⟨f, _, hf, he⟩ := schwartzBruhat_exists_local_unit hS.isClosed.isOpen_compl hi
    exact ⟨f, he.eq_of_nhds, fun j hj ↦ image_eq_zero_of_notMem_tsupport fun ht ↦
      hf ht (mem_image_of_mem x hj)⟩
  choose f hf hz using htest
  have hli : LinearIndependent ℂ f := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    let ev : V →ₗ[ℂ] ℂ := (LinearMap.proj (x i)).comp (schwartzBruhatSubmodule Q).subtype
    have he := congrArg ev hc
    rw [map_sum, map_zero, Finset.sum_eq_single i] at he
    · simpa only [map_smul, smul_eq_mul, show ev (f i) = 1 from hf i, mul_one] using he
    · intro j _ hji
      simp only [map_smul, show ev (f j) = 0 from hz j i (Ne.symm hji), smul_zero]
    · simp
  have hle := hli.fintype_card_le_finrank
  rw [Fintype.card_fin] at hle
  exact Nat.not_succ_le_self _ hle

end InvariantTests

section CompactAverageProperties

variable {G E : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [T2Space E] [ContinuousSMul ℂ E] [LocallyConvexSpace ℝ E]
  (μ : Measure G) [hμ : μ.IsHaarMeasure]
  (ρ : G →* (E →L[ℂ] E)) (hρ : Continuous (fun p : G × E ↦ ρ p.1 p.2))
  (ω : PontryaginDual G) (P : E →L[ℂ] E)
  (hP : IsPettisIsotypicAverageOn μ univ ρ ω P)

include hμ hρ hP

omit hμ hρ [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [BorelSpace G]
  [T2Space E] [ContinuousSMul ℂ E] [LocallyConvexSpace ℝ E] in
/-- Testing the average against a continuous functional gives its scalar integral. -/
private theorem compactActionAverage_dual_apply (u : E) (φ : StrongDual ℂ E) :
    φ (P u) = ∫ g, star (ω g : ℂ) * φ (ρ g u) ∂μ := by
  obtain ⟨hi, he⟩ := hP u
  have h := congrArg (fun z : PettisWeakCompletion E ↦
    (show Module.Dual ℂ (StrongDual ℂ E) from z) φ) he
  change φ (P u) = ∫ g, φ (star (ω g : ℂ) • ρ g u) ∂μ.restrict univ at h
  simpa only [Measure.restrict_univ, map_smul, smul_eq_mul] using h

omit hρ [CompactSpace G] [T2Space G] in
/-- Translating a twisted orbit integral multiplies it by the character. -/
private theorem compactActionAverage_mem_isotype (u : E) : P u ∈ actionIsotype ρ ω := by
  apply (mem_actionIsotype ..).2
  intro k
  have : SeparatingDual ℂ E := locallyConvexSpace_separatingDual ℂ E
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).2
  intro φ
  have h := compactActionAverage_dual_apply μ ρ ω P hP u (φ.comp (ρ k))
  rw [map_smul, compactActionAverage_dual_apply μ ρ ω P hP u φ, smul_eq_mul,
    ← integral_const_mul, ← integral_mul_left_eq_self (μ := μ)
      (fun g ↦ (ω k : ℂ) * (star (ω g : ℂ) * φ (ρ g u))) k]
  refine h.trans (integral_congr_ae (ae_of_all _ fun g ↦ ?_))
  simp only [ContinuousLinearMap.comp_apply, map_mul, Circle.coe_mul, star_mul',
    mul_apply_eq_comp]
  rw [mul_assoc (star (ω k : ℂ)), ← mul_assoc (ω k : ℂ)]
  simp [← Circle.coe_inv_eq_conj]

omit hρ hμ [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [BorelSpace G] in
/-- On the isotype the average acts by the total mass of the group. -/
private theorem compactActionAverage_apply_isotype {u : E} (hu : u ∈ actionIsotype ρ ω) :
    P u = (μ.real univ : ℂ) • u := by
  have : SeparatingDual ℂ E := locallyConvexSpace_separatingDual ℂ E
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).2
  intro φ
  rw [compactActionAverage_dual_apply μ ρ ω P hP u φ]
  simp [((mem_actionIsotype ..).1 hu), ← Circle.coe_inv_eq_conj,
    Complex.real_smul]

/-- Paper: Lemma 7.3.3.1(2), p. 334 and Corollary 7.3.3.3(2), p. 337.
The average surjects onto the isotype, including the fixed subspace
when the character is trivial. -/
theorem compactActionAverage_range : LinearMap.range P.toLinearMap = actionIsotype ρ ω := by
  apply le_antisymm
  · rintro _ ⟨u, rfl⟩
    exact compactActionAverage_mem_isotype μ ρ ω P hP u
  · intro u hu
    refine ⟨(μ.real univ : ℂ)⁻¹ • u, ?_⟩
    have hmass : (μ.real univ : ℂ) ≠ 0 := by exact_mod_cast measureReal_univ_pos.ne'
    change P ((μ.real univ : ℂ)⁻¹ • u) = u
    rw [map_smul, compactActionAverage_apply_isotype μ ρ ω P hP hu, smul_smul,
      inv_mul_cancel₀ hmass, one_smul]

/-- Paper: Lemma 7.3.3.1(2), p. 334 and Corollary 7.3.3.3(2), p. 337.
Dividing the average by the total mass gives an idempotent. -/
theorem compactActionAverage_idempotent :
    let Q : E →L[ℂ] E := (μ.real univ)⁻¹ • P
    Q.comp Q = Q := by
  ext u
  let c : ℝ := μ.real univ
  have hc : c ≠ 0 := (measureReal_univ_pos (μ := μ)).ne'
  change (↑c⁻¹ : ℂ) • P ((↑c⁻¹ : ℂ) • P u) = (↑c⁻¹ : ℂ) • P u
  rw [map_smul, compactActionAverage_apply_isotype μ ρ ω P hP
    (compactActionAverage_mem_isotype μ ρ ω P hP u)]
  change (↑c⁻¹ : ℂ) • ((↑c⁻¹ : ℂ) • (c : ℂ) • P u) = _
  rw [smul_smul (↑c⁻¹ : ℂ) (c : ℂ), ← Complex.ofReal_mul, inv_mul_cancel₀ hc,
    Complex.ofReal_one, one_smul]

/-- Paper: (7.3.3.2), p. 335 and (7.3.3.7), p. 337. The averaging operator
induces the norm isomorphism from the quotient by its kernel to the
isotypic subspace with its inherited topology. -/
theorem compactActionAverage_quotient_equiv :
    ∃ e : (E ⧸ P.ker) ≃L[ℂ] actionIsotype ρ ω,
      ∀ u : E, (e (P.ker.mkQ u) : E) = P u := by
  let S := actionIsotype ρ ω
  let c : ℂ := μ.real univ
  have hc : c ≠ 0 := by
    dsimp [c]
    exact_mod_cast (measureReal_univ_pos (μ := μ)).ne'
  have hmem (u : E) : P u ∈ S := compactActionAverage_mem_isotype μ ρ ω P hP u
  let A := P.codRestrict S hmem
  let F := P.ker.liftQL A (by
    intro u hu
    exact Subtype.ext (show P u = 0 from hu))
  let J := P.ker.mkQL.comp (c⁻¹ • S.subtypeL)
  have hfix {u : E} (hu : u ∈ S) : P (c⁻¹ • u) = u := by
    rw [map_smul, compactActionAverage_apply_isotype μ ρ ω P hP hu]
    change c⁻¹ • c • u = u
    rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
  have hleft : LeftInverse J F := by
    intro q
    obtain ⟨u, rfl⟩ := P.ker.mkQ_surjective q
    apply (Submodule.Quotient.eq P.ker).mpr
    change P (c⁻¹ • P u - u) = 0
    rw [map_sub, hfix (hmem u), sub_self]
  have hright : RightInverse J F := fun y ↦ Subtype.ext (hfix y.property)
  exact ⟨ContinuousLinearEquiv.equivOfInverse F J hleft hright, fun _ ↦ rfl⟩

omit hρ [CompactSpace G] [T2Space G] in
/-- Applying the average after an action multiplies the average by the character. -/
private theorem compactActionAverage_apply_action (g : G) (u : E) :
    P (ρ g u) = (ω g : ℂ) • P u := by
  have : SeparatingDual ℂ E := locallyConvexSpace_separatingDual ℂ E
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).2
  intro φ
  rw [map_smul, compactActionAverage_dual_apply μ ρ ω P hP (ρ g u) φ,
    compactActionAverage_dual_apply μ ρ ω P hP u φ, smul_eq_mul, ← integral_const_mul,
    ← integral_mul_right_eq_self (μ := μ) (fun a ↦ (ω g : ℂ) * (star (ω a : ℂ) * φ (ρ a u))) g]
  apply integral_congr_ae (ae_of_all _ fun a ↦ ?_)
  simp only [map_mul, Circle.coe_mul, star_mul', mul_apply_eq_comp]
  rw [mul_assoc (star (ω a : ℂ)), mul_left_comm (ω g : ℂ) (star (ω a : ℂ)),
    ← mul_assoc (ω g : ℂ)]
  simp [← Circle.coe_inv_eq_conj]

/-- Paper: Lemma 7.3.3.1(3), p. 334 and Corollary 7.3.3.3(3), p. 337.
The kernel of the averaging operator is the closed span of the differences
for the character-twisted action. -/
theorem compactActionAverage_ker :
    P.ker = (Submodule.span ℂ
      (range fun p : G × E ↦ p.2 - star (ω p.1 : ℂ) • ρ p.1 p.2)).topologicalClosure := by
  let D := range fun p : G × E ↦ p.2 - star (ω p.1 : ℂ) • ρ p.1 p.2
  let S := (Submodule.span ℂ D).topologicalClosure
  have hdiff (g : G) (u : E) : u - star (ω g : ℂ) • ρ g u ∈ S :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨(g, u), rfl⟩)
  apply le_antisymm
  · intro u hu
    change u ∈ S
    by_contra h
    obtain ⟨φ, hφ, hS⟩ := exists_dual_eq_zero_on_submodule_of_notMem S
      (Submodule.isClosed_topologicalClosure _) h
    have horbit (g : G) : φ u = star (ω g : ℂ) * φ (ρ g u) := by
      simpa only [map_sub, map_smul, smul_eq_mul, sub_eq_zero] using hS _ (hdiff g u)
    have hv := compactActionAverage_dual_apply μ ρ ω P hP u φ
    change P u = 0 at hu
    simp only [hu, map_zero, ← horbit, integral_const, Complex.real_smul] at hv
    exact hφ ((mul_eq_zero.mp hv.symm).resolve_left
      (by exact_mod_cast (measureReal_univ_pos (μ := μ)).ne'))
  · apply Submodule.topologicalClosure_minimal _ _ P.isClosed_ker
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨g, u⟩, rfl⟩
    change P (u - star (ω g : ℂ) • ρ g u) = 0
    rw [map_sub, map_smul, compactActionAverage_apply_action μ ρ ω P hP, smul_smul]
    simp [← Circle.coe_inv_eq_conj]

end CompactAverageProperties

section HilbertProjectors

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  (m : G →ₜ* ℝ≥0ˣ) (hm : IsModulation m) (hsurj : Surjective m)
  (ν : Measure G) [ν.IsHaarMeasure]
  (ν₁ : Measure m.toMonoidHom.ker) [ν₁.IsHaarMeasure]

local notation "K" => m.toMonoidHom.ker
local notation "ρ₁" => MonoidHom.comp (regularL2Action ν) (Subgroup.subtype K)

include hm hsurj

/-- Paper: Corollary 7.3.3.4, p. 338. The unnormalized Hilbert operator
is also the Pettis operator for the restricted regular action. -/
theorem regularIsotypicIntegral_isPettisAverage (ω : PontryaginDual K) :
    IsPettisIsotypicAverageOn ν₁ univ ρ₁ ω (regularIsotypicIntegral m hm ν ν₁ ω) := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp
    (hm.1.isCompact_preimage (isCompact_singleton (x := 1)))
  intro f
  let U (k : K) := star (ω k : ℂ) • ρ₁ k f
  have hU : Continuous U :=
    (show Continuous (fun k : K ↦ star (ω k : ℂ)) by fun_prop).smul
      (((existsUnique_regularL2_action ν).exists.choose_spec.1 f).comp continuous_subtype_val)
  have hi := hU.integrable_of_hasCompactSupport (μ := ν₁) (HasCompactSupport.of_compactSpace _)
  have htrans (k : K) : U k = star (ω k : ℂ) • regularTranslate ν (k : G) f :=
    congrArg (star (ω k : ℂ) • ·) (regularL2Action_apply ν (k : G) f)
  have he : regularIsotypicIntegral m hm ν ν₁ ω f = ∫ k, U k ∂ν₁ := by
    simp_rw [htrans]
    exact regularIsotypicIntegral_eq_bochner m hm ν ν₁ ω f (by rwa [← funext htrans])
  rw [Measure.restrict_univ, he]
  refine ⟨fun φ ↦ (φ.integrable_comp hi), ?_⟩
  apply LinearMap.ext
  intro φ
  exact (φ.integral_comp_comm hi).symm

/-- Paper: Corollary 7.3.3.4, p. 338. The normalized average is the
orthogonal projection onto the isotype. The projected vector lies in
the isotype and the difference is perpendicular to that entire subspace. -/
theorem regularIsotypicIntegral_orthogonalProjection (ω : PontryaginDual K)
    (f : RegularL2 ν) :
    let S := actionIsotype ρ₁ ω
    let p := (ν₁.real univ)⁻¹ • regularIsotypicIntegral m hm ν ν₁ ω f
    p ∈ S ∧ f - p ∈ Sᗮ := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp
    (hm.1.isCompact_preimage (isCompact_singleton (x := 1)))
  let P := regularIsotypicIntegral m hm ν ν₁ ω
  have hP := regularIsotypicIntegral_isPettisAverage m hm hsurj ν ν₁ ω
  let c := ν₁.real univ
  have hc : c ≠ 0 := (measureReal_univ_pos (μ := ν₁)).ne'
  change ((c⁻¹ : ℝ) : ℂ) • P f ∈ actionIsotype ρ₁ ω ∧ f - ((c⁻¹ : ℝ) : ℂ) • P f ∈ (actionIsotype ρ₁ ω)ᗮ
  have hmem : P f ∈ actionIsotype ρ₁ ω := by
    letI : NormedSpace ℝ (RegularL2 ν) := NormedSpace.complexToReal
    exact compactActionAverage_mem_isotype ν₁ ρ₁ ω P hP f
  refine ⟨Submodule.smul_mem _ _ hmem, ?_⟩
  rw [Submodule.mem_orthogonal]
  intro u hu
  have ht (k : K) : star (ω k : ℂ) * ⟪u, ρ₁ k f⟫_ℂ = ⟪u, f⟫_ℂ := by
    have h := regularL2Action_inner ν (k : G) u f
    change ⟪ρ₁ k u, ρ₁ k f⟫_ℂ = _ at h
    rwa [((mem_actionIsotype ..).1 hu k), inner_smul_left] at h
  have hav := compactActionAverage_dual_apply ν₁ ρ₁ ω P hP f (innerSL ℂ u)
  change ⟪u, P f⟫_ℂ = ∫ k : K, star (ω k : ℂ) * ⟪u, ρ₁ k f⟫_ℂ ∂ν₁ at hav
  simp only [ht, integral_const, Complex.real_smul] at hav
  rw [inner_sub_right, inner_smul_right, hav, Complex.ofReal_inv]
  change ⟪u, f⟫_ℂ - (c : ℂ)⁻¹ * ((c : ℂ) * ⟪u, f⟫_ℂ) = 0
  rw [← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hc), one_mul, sub_self]

/-- Paper: Corollary 7.3.3.4, p. 338. Distinct isotypic subspaces of Haar L²
are orthogonal. -/
theorem regularL2_isotypes_orthogonal (ω χ : PontryaginDual K) (h : ω ≠ χ) :
    ∀ f ∈ actionIsotype ρ₁ ω, ∀ g ∈ actionIsotype ρ₁ χ, ⟪f, g⟫_ℂ = 0 := by
  obtain ⟨k, hk⟩ : ∃ k : K, ω k ≠ χ k := by
    by_contra! he
    exact h (DFunLike.ext _ _ he)
  intro f hf g hg
  have hi := regularL2Action_inner ν (k : G) f g
  change ⟪ρ₁ k f, ρ₁ k g⟫_ℂ = _ at hi
  rw [((mem_actionIsotype ..).1 hf k), ((mem_actionIsotype ..).1 hg k),
    inner_smul_left, inner_smul_right, ← mul_assoc] at hi
  have hne : star (ω k : ℂ) * (χ k : ℂ) ≠ 1 := by
    intro he
    apply hk
    apply Subtype.coe_injective
    apply mul_left_cancel₀ (a := star (ω k : ℂ)) (by simp)
    exact (show star (ω k : ℂ) * (ω k : ℂ) = 1 by simp [← Circle.coe_inv_eq_conj]).trans he.symm
  change star (ω k : ℂ) * (χ k : ℂ) * ⟪f, g⟫_ℂ = ⟪f, g⟫_ℂ at hi
  exact (mul_eq_zero.mp (show (star (ω k : ℂ) * (χ k : ℂ) - 1) * ⟪f, g⟫_ℂ = 0 by
    rw [sub_mul, hi, one_mul, sub_self])).resolve_left (sub_ne_zero.mpr hne)

end HilbertProjectors

section IsotypicSpan

variable {G E : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [AddCommGroup E] [Module ℂ E]
  [UniformSpace E] [IsUniformAddGroup E] [T2Space E] [ContinuousSMul ℂ E]
  [LocallyConvexSpace ℝ E] [QuasiCompleteSpace ℂ E]

/-- Paper: Text after Corollary 7.3.3.4, p. 338. The algebraic sum of the character
spaces is dense for a compact abelian action satisfying either averaging hypothesis. -/
theorem compactAction_isotypes_dense (ρ : G →* (E →L[ℂ] E))
    (hρ : Continuous fun p : G × E ↦ ρ p.1 p.2)
    (h : EquicontinuousAt (fun g : G ↦ (ρ g : E → E)) 0 ∨
      ((∀ p : Seminorm ℂ E, (∀ B : Set E, IsVonNBounded ℂ B → BddAbove (p '' B)) →
          Continuous p) ∧
        ∀ (u : ℕ → E) (v : E), Tendsto u atTop (𝓝 v) →
          TendstoUniformly (fun n g ↦ ρ g (u n)) (fun g ↦ ρ g v) atTop)) :
    (⨆ ω : PontryaginDual G, actionIsotype ρ ω).topologicalClosure = ⊤ := by
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let μ : Measure G := Measure.haar
  let S := ⨆ ω : PontryaginDual G, actionIsotype ρ ω
  apply top_unique
  intro u _
  change u ∈ S.topologicalClosure
  by_contra hu
  obtain ⟨φ, hφu, hφ⟩ := exists_dual_eq_zero_on_submodule_of_notMem S.topologicalClosure
    (Submodule.isClosed_topologicalClosure S) hu
  let f (g : G) := φ (ρ g u)
  have hf : Continuous f := φ.continuous.comp (hρ.comp (continuous_id.prodMk continuous_const))
  have hFourier (ω : PontryaginDual G) : lcaFourier μ f ω = 0 := by
    obtain ⟨P, hP, _⟩ := existsUnique_compactActionIsotypicAverage μ ρ hρ h ω
    have hmem := compactActionAverage_mem_isotype μ ρ ω P hP u
    have hz := hφ (P u) (S.le_topologicalClosure ((le_iSup (actionIsotype ρ) ω) hmem))
    rw [compactActionAverage_dual_apply μ ρ ω P hP u φ] at hz
    simpa only [lcaFourier, f, mul_comm] using hz
  have hzero : f = 0 := Measure.eq_of_ae_eq
    (ae_eq_zero_of_lcaFourier_eq_zero μ
      (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) hFourier)
    hf continuous_const
  exact hφu (by simpa only [f, map_one, one_apply_eq_self, Pi.zero_apply]
    using congrFun hzero 1)

end IsotypicSpan

section FiniteDimensional

variable {G E : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G]
  [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℂ E] [T2Space E]
  (ρ : G →* (E →L[ℂ] E)) (hρ : Continuous fun p : G × E ↦ ρ p.1 p.2)

include hρ

/-- Pointwise fixed-vector equations define a closed kernel, even when the
original compact group need not be Hausdorff. -/
private theorem finiteDimensionalAction_isClosed_kernel : IsClosed (ρ.ker : Set G) := by
  have hker : (ρ.ker : Set G) = ⋂ u : E, {g : G | ρ g u = u} := by
    ext g
    simp only [SetLike.mem_coe, MonoidHom.mem_ker, mem_iInter, mem_ofPred_eq]
    exact ⟨fun h u ↦ by rw [h, one_apply_eq_self],
      fun h ↦ ContinuousLinearMap.ext h⟩
  rw [hker]
  exact isClosed_iInter fun u ↦ isClosed_eq
    (hρ.comp (continuous_id.prodMk continuous_const)) continuous_const

/-- Paper: Example 7.3.3.5, p. 339. The kernel of the action is compact. -/
theorem finiteDimensionalAction_isCompact_kernel : IsCompact (ρ.ker : Set G) := by
  exact (finiteDimensionalAction_isClosed_kernel ρ hρ).isCompact

/-- The action and its joint continuity descend along the open quotient map. -/
private theorem finiteDimensionalAction_descends :
    ∃ σ : (G ⧸ ρ.ker) →* (E →L[ℂ] E), Injective σ ∧
      Continuous (fun p : (G ⧸ ρ.ker) × E ↦ σ p.1 p.2) ∧
      σ.comp (QuotientGroup.mk' ρ.ker) = ρ := by
  let σ := QuotientGroup.lift ρ.ker ρ le_rfl
  have hq : IsOpenQuotientMap (QuotientGroup.mk : G → G ⧸ ρ.ker) :=
    QuotientGroup.isOpenQuotientMap_mk
  refine ⟨σ, (QuotientGroup.injective_lift_iff _ _ _).mpr rfl, ?_, rfl⟩
  exact (hq.prodMap IsOpenQuotientMap.id).isQuotientMap.continuous_iff.mpr hρ

/-- On a Hausdorff compact group, density of the character spaces gives a
basis of eigenvectors by finite dimensionality. -/
private theorem finiteDimensionalAction_basis_of_t2 [T2Space G] :
    ∃ b : Module.Basis (Fin (Module.finrank ℂ E)) ℂ E,
      ∀ i, ∃ ω : PontryaginDual G, b i ∈ actionIsotype ρ ω := by
  let : UniformSpace E := IsTopologicalAddGroup.rightUniformSpace E
  let : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
  let : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  let : IsNormableSpace ℂ E := isNormableSpace_of_finiteDimensional
  let : LocallyConvexSpace ℝ E := (PolynormableSpace.withSeminorms ℂ E).toLocallyConvexSpace
  have hequi : EquicontinuousAt (fun g : G ↦ (ρ g : E → E)) 0 := by
    apply ((𝓝 (0 : E)).basis_sets.uniformity_of_nhds_zero).equicontinuousAt_iff_right.mpr
    intro V hV
    obtain ⟨W, hWV, hW, h0⟩ := mem_nhds_iff.mp hV
    obtain ⟨_, U, _, hU, hG, h0U, hprod⟩ := generalized_tube_lemma
      (isCompact_univ (X := G)) (isCompact_singleton (x := (0 : E))) (hW.preimage hρ) (by
        rintro ⟨g, u⟩ ⟨_, hu⟩
        have hu' : u = 0 := hu
        simpa [hu'] using h0)
    filter_upwards [hU.mem_nhds (h0U (mem_singleton _))] with u hu g
    change ρ g u - ρ g 0 ∈ V
    rw [map_zero, sub_zero]
    exact hWV (show (g, u) ∈ (fun p : G × E ↦ ρ p.1 p.2) ⁻¹' W from
      hprod ⟨hG (mem_univ g), hu⟩)
  let S : Set E := ⋃ ω : PontryaginDual G, (actionIsotype ρ ω : Set E)
  have hS : Submodule.span ℂ S = ⊤ := by
    have h := compactAction_isotypes_dense ρ hρ (Or.inl hequi)
    rw [show Submodule.span ℂ S = ⨆ ω : PontryaginDual G, actionIsotype ρ ω by
      simp only [S, Submodule.span_iUnion, Submodule.span_eq]]
    exact (Submodule.isClosed_of_finiteDimensional _).submodule_topologicalClosure_eq.symm.trans h
  have hdim : Module.finrank ℂ (Submodule.span ℂ S) = Module.finrank ℂ E := by
    rw [hS, finrank_top]
  obtain ⟨f, hf, hspan, hli⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ S
  let b := Module.Basis.mk hli (by rw [hspan, hS])
  refine ⟨b.reindex (finCongr hdim), fun i ↦ ?_⟩
  simpa only [Module.Basis.reindex_apply, b, Module.Basis.mk_apply, SetLike.mem_coe] using
    (mem_iUnion.mp (hf ((finCongr hdim).symm i)))

/-- A faithful action gives a finite set of characters that separates points,
by reading the eigenvalues of its action on a basis. -/
private theorem finiteDimensionalAction_quotient_locallyEuclidean
    (hclosed : IsClosed (ρ.ker : Set G)) : IsLocallyEuclidean (G ⧸ ρ.ker) := by
  let Q := G ⧸ ρ.ker
  let : T1Space Q := QuotientGroup.t1Space_iff.mpr hclosed
  obtain ⟨σ, hσinj, hσ, _⟩ := finiteDimensionalAction_descends ρ hρ
  obtain ⟨b, hb⟩ := finiteDimensionalAction_basis_of_t2 σ hσ
  choose χ hχ using hb
  let f : Q →ₜ* (Fin (Module.finrank ℂ E) → Circle) :=
    ⟨{ toFun := fun g i ↦ χ i g
       map_one' := funext fun i ↦ map_one (χ i)
       map_mul' := fun g h ↦ funext fun i ↦ map_mul (χ i) g h },
      continuous_pi fun i ↦ (χ i).continuous⟩
  have hker : f.toMonoidHom.ker = ⊥ := by
    apply le_antisymm _ bot_le
    intro g hg
    apply Subgroup.mem_bot.mpr
    apply hσinj
    rw [map_one]
    apply ContinuousLinearMap.coe_injective
    apply b.ext
    intro i
    have hgi : χ i g = 1 := congrFun (show f g = 1 from hg) i
    change σ g (b i) = b i
    rw [(mem_actionIsotype σ (χ i) _).mp (hχ i) g, hgi, Circle.coe_one, one_smul]
  apply isLocallyEuclidean_of_discrete_torus_kernel f
  rw [hker]
  infer_instance

/-- Paper: Example 7.3.3.5, p. 339. The annihilator of the action kernel is
finitely generated in the character group. -/
theorem finiteDimensionalAction_kernel_annihilator_fg : (lcaAnnihilator ρ.ker).FG := by
  let Q := G ⧸ ρ.ker
  have hc := finiteDimensionalAction_isClosed_kernel ρ hρ
  let : T1Space Q := QuotientGroup.t1Space_iff.mpr hc
  let : DiscreteTopology (PontryaginDual Q) :=
    (compactSpace_iff_discretePontryaginDual (G := Q)).mp inferInstance
  obtain ⟨S, _, hS, hgen⟩ := isCompactlyGeneratedGroup_dual_of_isLocallyEuclidean
    (finiteDimensionalAction_quotient_locallyEuclidean ρ hρ hc)
  let : Group.FG (PontryaginDual Q) := Group.fg_iff.mpr ⟨S, hgen, hS.finite_of_discrete⟩
  let q : G →ₜ* Q := ⟨QuotientGroup.mk' ρ.ker, QuotientGroup.continuous_mk⟩
  have hmem (ψ : PontryaginDual G) :
      ψ ∈ lcaAnnihilator ρ.ker ↔ ∀ x : ρ.ker, ψ x.val = 1 := by
    change PontryaginDual.map (⟨ρ.ker.subtype, continuous_subtype_val⟩ : ρ.ker →ₜ* G) ψ = 1 ↔ _
    exact ⟨fun he x ↦ DFunLike.congr_fun he x, fun he ↦ DFunLike.ext _ _ he⟩
  let pull : PontryaginDual Q →* lcaAnnihilator ρ.ker :=
    (PontryaginDual.map q).codRestrict (lcaAnnihilator ρ.ker) (fun χ ↦
      (hmem _).mpr fun x ↦ by
        change χ (QuotientGroup.mk x.val) = 1
        rw [(QuotientGroup.eq_one_iff x.val).mpr x.property, map_one])
  apply (Group.fg_iff_subgroup_fg _).mp (Group.fg_of_surjective (f := pull) ?_)
  intro ψ
  have hker : ρ.ker ≤ ψ.val.toMonoidHom.ker := fun g hg ↦
    (hmem ψ.val).mp ψ.property ⟨g, hg⟩
  let χ : PontryaginDual Q :=
    ⟨QuotientGroup.lift ρ.ker ψ.val.toMonoidHom hker,
      (QuotientGroup.isQuotientMap_mk ρ.ker).continuous_iff.mpr ψ.val.continuous⟩
  exact ⟨χ, Subtype.ext (DFunLike.ext _ _ fun _ ↦ rfl)⟩

/-- Paper: Example 7.3.3.5, p. 339. The quotient by the action kernel is a torus
times a finite abelian group. -/
theorem finiteDimensionalAction_quotient :
    ∃ e : ElementaryLCAPresentation (G ⧸ ρ.ker), e.realDim = 0 ∧ e.latticeRank = 0 := by
  classical
  let Q := G ⧸ ρ.ker
  have hc := finiteDimensionalAction_isClosed_kernel ρ hρ
  let : T1Space Q := QuotientGroup.t1Space_iff.mpr hc
  obtain ⟨e⟩ := lca_elementary_iff.mp ⟨isCompactlyGeneratedGroup_of_compact (G := Q),
    finiteDimensionalAction_quotient_locallyEuclidean ρ hρ hc⟩
  refine ⟨e, ?_, ?_⟩
  · by_contra hn
    let i : Fin e.realDim := ⟨0, Nat.pos_of_ne_zero hn⟩
    let f (x : Q) : ℝ := (e.equiv x).toAdd.1 i
    have hcont : Continuous f := (PiLp.continuous_apply 2 _ i).comp
      (continuous_fst.comp (continuous_toAdd.comp e.equiv.continuous))
    have hsurj : Surjective f := by
      intro r
      refine ⟨e.equiv.symm (Multiplicative.ofAdd (EuclideanSpace.single i r, 0, 0, 0)), ?_⟩
      simp [f]
    exact (not_compactSpace_iff.mpr (inferInstance : NoncompactSpace ℝ))
      ⟨(range_eq_univ.2 hsurj) ▸ isCompact_range hcont⟩
  · by_contra hn
    let i : Fin e.latticeRank := ⟨0, Nat.pos_of_ne_zero hn⟩
    let f (x : Q) : ℤ := (e.equiv x).toAdd.2.2.1 i
    have hcont : Continuous f := (continuous_apply i).comp
      (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp
      (continuous_toAdd.comp e.equiv.continuous))))
    have hsurj : Surjective f := by
      intro z
      refine ⟨e.equiv.symm (Multiplicative.ofAdd (0, 0, Pi.single i z, 0)), ?_⟩
      simp [f]
    exact (not_compactSpace_iff.mpr (inferInstance : NoncompactSpace ℤ))
      ⟨(range_eq_univ.2 hsurj) ▸ isCompact_range hcont⟩

/-- Paper: Example 7.3.3.5, p. 339. The quotient acts faithfully and continuously
and its pullback along the quotient map is the original action. -/
theorem finiteDimensionalAction_faithful_quotient :
    ∃ σ : (G ⧸ ρ.ker) →* (E →L[ℂ] E), Injective σ ∧
      Continuous (fun p : (G ⧸ ρ.ker) × E ↦ σ p.1 p.2) ∧
      σ.comp (QuotientGroup.mk' ρ.ker) = ρ := by
  exact finiteDimensionalAction_descends ρ hρ

/-- Paper: Example 7.3.3.5, p. 339. A finite-dimensional complex representation
of a compact abelian group has a basis of character eigenvectors. -/
theorem finiteDimensionalAction_exists_eigenbasis :
    ∃ b : Module.Basis (Fin (Module.finrank ℂ E)) ℂ E,
      ∀ i, ∃ ω : PontryaginDual G, b i ∈ actionIsotype ρ ω := by
  let Q := G ⧸ ρ.ker
  let : T1Space Q := QuotientGroup.t1Space_iff.mpr (finiteDimensionalAction_isClosed_kernel ρ hρ)
  obtain ⟨σ, _, hσ, hcomp⟩ := finiteDimensionalAction_faithful_quotient ρ hρ
  obtain ⟨b, hb⟩ := finiteDimensionalAction_basis_of_t2 σ hσ
  let q : G →ₜ* Q := ⟨QuotientGroup.mk' ρ.ker, QuotientGroup.continuous_mk⟩
  refine ⟨b, fun i ↦ ?_⟩
  obtain ⟨ω, hω⟩ := hb i
  refine ⟨ω.comp q, (mem_actionIsotype ..).2 fun g ↦ ?_⟩
  have hg : σ (q g) = ρ g := DFunLike.congr_fun hcomp g
  rw [← hg]
  exact (mem_actionIsotype ..).mp hω (q g)

/-- Paper: Example 7.3.3.5, p. 339. Only finitely many characters have a nonzero
isotype in a finite-dimensional representation. -/
theorem finiteDimensionalAction_finite_isotypes :
    {ω : PontryaginDual G | actionIsotype ρ ω ≠ ⊥}.Finite := by
  classical
  obtain ⟨b, hb⟩ := finiteDimensionalAction_exists_eigenbasis ρ hρ
  choose χ hχ using hb
  refine (finite_range χ).subset ?_
  intro ω hω
  obtain ⟨u, hu, hu0⟩ := (Submodule.ne_bot_iff _).mp hω
  have hex : ∃ i, b.coord i u ≠ 0 := by
    by_contra! hn
    apply hu0
    apply b.repr.injective
    ext i
    rw [map_zero, Finsupp.zero_apply]
    exact hn i
  obtain ⟨i, hi⟩ := hex
  refine ⟨i, DFunLike.ext _ _ fun g ↦ ?_⟩
  apply Subtype.coe_injective
  apply mul_right_cancel₀ hi
  have hcoord : (b.coord i).comp (ρ g).toLinearMap = (χ i g : ℂ) • b.coord i := by
    apply b.ext
    intro j
    change b.coord i (ρ g (b j)) = (χ i g : ℂ) * b.coord i (b j)
    rw [(mem_actionIsotype ..).mp (hχ j) g, map_smul, smul_eq_mul]
    by_cases hij : j = i
    · rw [hij]
    · rw [b.coord_apply, b.repr_self, Finsupp.single_eq_of_ne (Ne.symm hij), mul_zero, mul_zero]
  calc
    (χ i g : ℂ) * b.coord i u = b.coord i (ρ g u) :=
      (LinearMap.congr_fun hcoord u).symm
    _ = (ω g : ℂ) * b.coord i u := by
      rw [(mem_actionIsotype ..).mp hu g, map_smul, smul_eq_mul]

end FiniteDimensional

section FiniteRegular

variable {G : Type*} [Group G] [Fintype G] [TopologicalSpace G] [DiscreteTopology G]

/-- Paper: Example 7.3.3.6, p. 340. In coefficient coordinates on the finite group
algebra, the normalized character average is the weighted sum of left translations. -/
def finiteRegularIsotypicProjector (ω : PontryaginDual G) : (G → ℂ) →L[ℂ] (G → ℂ) :=
  (Fintype.card G : ℂ)⁻¹ • ∑ g : G, star (ω g : ℂ) •
    (ContinuousLinearEquiv.piCongrLeft ℂ (fun _ : G ↦ ℂ) (Equiv.mulLeft g)).toContinuousLinearMap

/-- The permutation of coefficient coordinates acts by precomposition with
the inverse left translation. -/
private theorem finiteRegular_translate_apply (g : G) (u : G → ℂ) (x : G) :
    (ContinuousLinearEquiv.piCongrLeft ℂ (fun _ : G ↦ ℂ)
      (Equiv.mulLeft g)).toContinuousLinearMap u x = u (g⁻¹ * x) := by
  change Equiv.piCongrLeft (fun _ : G ↦ ℂ) (Equiv.mulLeft g) u x = _
  rw [Equiv.piCongrLeft_apply_eq_cast]
  rfl

/-- Paper: Example 7.3.3.6, p. 340. At coordinate x the translate by g reads the
input coefficient at g⁻¹x. -/
theorem finiteRegularIsotypicProjector_apply (ω : PontryaginDual G) (u : G → ℂ) (x : G) :
    finiteRegularIsotypicProjector ω u x =
      (Fintype.card G : ℂ)⁻¹ * ∑ g : G, star (ω g : ℂ) * u (g⁻¹ * x) := by
  let ev : (G → ℂ) →ₗ[ℂ] ℂ := LinearMap.proj x
  change ev (finiteRegularIsotypicProjector ω u) = _
  simp only [finiteRegularIsotypicProjector, smul_apply,
    sum_apply, map_smul, map_sum, smul_eq_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro g _
  exact congrArg (star (ω g : ℂ) * ·) (finiteRegular_translate_apply g u x)

/-- Paper: Example 7.3.3.6, p. 340. For every one-dimensional unitary character the
finite average projects onto its common eigenspace under the regular action. -/
theorem finiteRegularIsotypicProjector_isProj (ω : PontryaginDual G) :
    LinearMap.IsProj (⨅ g : G, LinearMap.ker
      ((ContinuousLinearEquiv.piCongrLeft ℂ (fun _ : G ↦ ℂ) (Equiv.mulLeft g)).toLinearMap -
        (ω g : ℂ) • LinearMap.id)) (finiteRegularIsotypicProjector ω) := by
  classical
  let S : Submodule ℂ (G → ℂ) := ⨅ g : G, LinearMap.ker
    ((ContinuousLinearEquiv.piCongrLeft ℂ (fun _ : G ↦ ℂ) (Equiv.mulLeft g)).toLinearMap -
      (ω g : ℂ) • LinearMap.id)
  have hmem (u : G → ℂ) : u ∈ S ↔ ∀ g x : G, u (g⁻¹ * x) = (ω g : ℂ) * u x := by
    simp only [S, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.id_apply, sub_eq_zero, funext_iff, Pi.smul_apply, smul_eq_mul]
    have htranslate (g x : G) :
        (ContinuousLinearEquiv.piCongrLeft ℂ (fun _ : G ↦ ℂ)
          (Equiv.mulLeft g)).toLinearMap u x = u (g⁻¹ * x) :=
      finiteRegular_translate_apply g u x
    simp only [htranslate]
  have hunit (g : G) : star (ω g : ℂ) * (ω g : ℂ) = 1 := by
    simp [← Circle.coe_inv_eq_conj]
  refine ⟨fun u ↦ (hmem _).2 fun k x ↦ ?_, fun u hu ↦ ?_⟩
  · have hreindex :
        (∑ g : G, star (ω g : ℂ) * u (g⁻¹ * (k⁻¹ * x))) =
          (ω k : ℂ) * ∑ g : G, star (ω g : ℂ) * u (g⁻¹ * x) := by
      rw [Finset.mul_sum]
      apply Fintype.sum_equiv (Equiv.mulLeft k)
      intro g
      change star (ω g : ℂ) * u (g⁻¹ * (k⁻¹ * x)) =
        (ω k : ℂ) * (star (ω (k * g) : ℂ) * u ((k * g)⁻¹ * x))
      rw [map_mul, Circle.coe_mul, star_mul', mul_inv_rev, mul_assoc (g⁻¹) (k⁻¹) x,
        mul_assoc (star (ω k : ℂ)), ← mul_assoc (ω k : ℂ),
        mul_comm (ω k : ℂ) (star (ω k : ℂ)), hunit, one_mul]
    rw [finiteRegularIsotypicProjector_apply, finiteRegularIsotypicProjector_apply,
      hreindex, mul_left_comm (ω k : ℂ)]
  · funext x
    rw [finiteRegularIsotypicProjector_apply]
    simp only [(hmem u).mp hu, ← mul_assoc, hunit, one_mul, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    rw [inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_mul]

variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [hμ : μ.IsHaarMeasure]

include hμ

/-- Paper: Example 7.3.3.6, p. 340. Every Haar measure on a finite group is a
unique positive multiple of counting measure. -/
theorem finiteGroup_haar_eq_smul_count :
    ∃! r : ℝ≥0, 0 < r ∧ μ = r • Measure.count := by
  let r := (μ {(1 : G)}).toNNReal
  have hfin : μ {(1 : G)} ≠ ⊤ := (isCompact_singleton.measure_lt_top (μ := μ)).ne
  have hr₀ : (r : ENNReal) = μ {(1 : G)} := ENNReal.coe_toNNReal hfin
  have hpos : 0 < r := by
    apply ENNReal.coe_pos.mp
    rw [hr₀]
    exact (isOpen_discrete ({(1 : G)} : Set G)).measure_pos μ
      (singleton_nonempty 1)
  refine ⟨r, ⟨hpos, Measure.ext_of_singleton fun g ↦ ?_⟩, fun s hs ↦ ?_⟩
  · rw [Measure.haar_singleton μ, Measure.coe_nnreal_smul_apply, Measure.count_singleton, mul_one,
      hr₀]
  · apply ENNReal.coe_injective
    rw [hr₀, hs.2, Measure.coe_nnreal_smul_apply, Measure.count_singleton, mul_one]

/-- Paper: Example 7.3.3.6, p. 340. The Haar integral divided by the total mass
agrees with the same finite projector for every choice of Haar measure. -/
theorem finiteRegularIsotypicProjector_eq_haar (ω : PontryaginDual G) (u : G → ℂ) (x : G) :
    finiteRegularIsotypicProjector ω u x =
      (μ.real univ : ℂ)⁻¹ * ∫ g, star (ω g : ℂ) * u (g⁻¹ * x) ∂μ := by
  obtain ⟨r, ⟨hr, hμr⟩, _⟩ := finiteGroup_haar_eq_smul_count μ
  have hr₀ : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hmass : μ.real univ = (r : ℝ) * Fintype.card G := by
    rw [hμr, measureReal_def, Measure.coe_nnreal_smul_apply, ENNReal.toReal_mul, ENNReal.coe_toReal]
    change (r : ℝ) * Measure.count.real (univ : Set G) = _
    rw [Measure.count_real_univ, Nat.card_eq_fintype_card]
  let s := ∑ g : G, star (ω g : ℂ) * u (g⁻¹ * x)
  rw [finiteRegularIsotypicProjector_apply, hmass, hμr, integral_smul_nnreal_measure, integral_count]
  change (Fintype.card G : ℂ)⁻¹ * s =
    ((↑((r : ℝ) * (Fintype.card G : ℝ))) : ℂ)⁻¹ * ((r : ℂ) * s)
  rw [Complex.ofReal_mul, Complex.ofReal_natCast, mul_inv_rev, mul_assoc ((Fintype.card G : ℂ)⁻¹),
    ← mul_assoc (r : ℂ)⁻¹, inv_mul_cancel₀ hr₀, one_mul]

end FiniteRegular

section SubsetAveraging

variable {G E : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G] [LocallyCompactSpace G]
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [T2Space E] [ContinuousSMul ℂ E] [LocallyConvexSpace ℝ E]
  [hE : QuasiCompleteSpace ℂ E]
  (μ : Measure G) [hμ : μ.IsHaarMeasure]
  (ρ : G →* (E →L[ℂ] E))
  (hρ : Continuous (fun p : G × E ↦ ρ p.1 p.2))

include hE hμ hρ

/-- Paper: Lemma 7.3.3.7(1), p. 340. On a relatively compact locally
closed subset with nonempty interior, averaging the action gives a unique
continuous linear operator under either of the stated continuity conditions
on compact subsets. -/
theorem existsUnique_relativelyCompactActionAverage
    (X : Set G) (hX : IsCompact (closure X)) (hlc : IsLocallyClosed X)
    (hint : (interior X).Nonempty)
    (h : (∀ K : Set G, IsCompact K →
        EquicontinuousAt (fun g : K ↦ (ρ g : E → E)) 0) ∨
      ((∀ p : Seminorm ℂ E, (∀ B : Set E, IsVonNBounded ℂ B → BddAbove (p '' B)) →
          Continuous p) ∧
        ∀ (u : ℕ → E) (v : E), Tendsto u atTop (𝓝 v) →
          ∀ K : Set G, IsCompact K →
            TendstoUniformlyOn (fun n g ↦ ρ g (u n)) (fun g ↦ ρ g v) atTop K)) :
    ∃! P : E →L[ℂ] E, IsPettisIsotypicAverageOn μ X ρ 1 P := by
  have : SeparatingDual ℂ E := locallyConvexSpace_separatingDual ℂ E
  have : IsFiniteMeasure (μ.restrict X) := isFiniteMeasure_restrict.2
    ((measure_mono subset_closure).trans_lt (hX.measure_lt_top (μ := μ))).ne
  have hμX : ∀ᵐ x ∂μ.restrict X, x ∈ closure X :=
    (ae_restrict_iff isClosed_closure.measurableSet).2 (ae_of_all _ fun _ hx ↦ subset_closure hx)
  simpa [IsPettisIsotypicAverageOn] using
    existsUnique_pettisIntegral_continuousFamily (μ.restrict X) hX hμX (fun g ↦ ρ g) hρ

/-- Paper: Corollary 7.3.3.8(1), p. 342. The character-weighted Pettis integrals
over a relatively compact Borel set with nonempty interior determine a unique continuous
linear operator. -/
theorem existsUnique_relativelyCompactActionIsotypicAverage
    (X : Set G) (hX : IsCompact (closure X)) (hBorel : MeasurableSet X)
    (hint : (interior X).Nonempty)
    (hborn : ∀ p : Seminorm ℂ E, (∀ B : Set E, IsVonNBounded ℂ B → BddAbove (p '' B)) →
      Continuous p)
    (hseq : ∀ (u : ℕ → E) (v : E), Tendsto u atTop (𝓝 v) →
      ∀ K : Set G, IsCompact K →
        TendstoUniformlyOn (fun n g ↦ ρ g (u n)) (fun g ↦ ρ g v) atTop K)
    (ω : PontryaginDual G) :
    ∃! P : E →L[ℂ] E, IsPettisIsotypicAverageOn μ X ρ ω P := by
  have : SeparatingDual ℂ E := locallyConvexSpace_separatingDual ℂ E
  have : IsFiniteMeasure (μ.restrict X) := isFiniteMeasure_restrict.2
    ((measure_mono subset_closure).trans_lt (hX.measure_lt_top (μ := μ))).ne
  have hμX : ∀ᵐ x ∂μ.restrict X, x ∈ closure X :=
    (ae_restrict_iff isClosed_closure.measurableSet).2 (ae_of_all _ fun _ hx ↦ subset_closure hx)
  let A (g : G) := star (ω g : ℂ) • ρ g
  have hA : Continuous (fun p : G × E ↦ A p.1 p.2) :=
    (show Continuous (fun p : G × E ↦ star (ω p.1 : ℂ)) from by fun_prop).smul hρ
  simpa [IsPettisIsotypicAverageOn, A] using
    existsUnique_pettisIntegral_continuousFamily (μ.restrict X) hX hμX A hA

end SubsetAveraging

section SubsetSpaces

variable {G E : Type*} [Monoid G] [TopologicalSpace G]
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  (X : Set G) (ρ : G →* (E →L[ℂ] E)) (ω : PontryaginDual G)

/-- Paper: Corollary 7.3.3.8(2), p. 342. The common eigenspace for the elements
of X specializes at the trivial character to the fixed space of Lemma 7.3.3.7(2). -/
def actionIsotypeOn : Submodule ℂ E :=
  ⨅ g : X, LinearMap.ker ((ρ g.val).toLinearMap - (ω g.val : ℂ) • LinearMap.id)

/-- Paper: Corollary 7.3.3.8(2), p. 342. Membership tests the character equation
at every element of X. -/
theorem mem_actionIsotypeOn (u : E) :
    u ∈ actionIsotypeOn X ρ ω ↔ ∀ g ∈ X, ρ g u = (ω g : ℂ) • u := by
  simp only [actionIsotypeOn, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply,
    LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero, ContinuousLinearMap.coe_coe,
    Subtype.forall]

/-- Paper: Corollary 7.3.3.8(2), p. 342. The common eigenspace is closed in E. -/
theorem isClosed_actionIsotypeOn [T2Space E] [ContinuousSMul ℂ E] :
    IsClosed (actionIsotypeOn X ρ ω : Set E) := by
  rw [actionIsotypeOn, Submodule.coe_iInf]
  refine isClosed_iInter fun g ↦ ?_
  rw [← LinearMap.eqLocus_eq_ker_sub]
  exact isClosed_eq (ρ g.val).continuous (continuous_const_smul (ω g.val : ℂ))

/-- Paper: Corollary 7.3.3.8(3), p. 342. This is the algebraic span of the
differences for the twisted action on X, including the untwisted span of Lemma 7.3.3.7(3). -/
def actionDifferenceSpanOn : Submodule ℂ E :=
  Submodule.span ℂ (range fun p : X × E ↦ p.2 - star (ω p.1.val : ℂ) • ρ p.1.val p.2)

/-- Paper: Corollary 7.3.3.8(3), p. 342. The difference span lies in a submodule
exactly when each individual twisted difference belongs to it. -/
theorem actionDifferenceSpanOn_le_iff (S : Submodule ℂ E) :
    actionDifferenceSpanOn X ρ ω ≤ S ↔
      ∀ g ∈ X, ∀ u : E, u - star (ω g : ℂ) • ρ g u ∈ S := by
  rw [actionDifferenceSpanOn, Submodule.span_le]
  constructor
  · intro h g hg u
    exact h ⟨(⟨g, hg⟩, u), rfl⟩
  · rintro h _ ⟨⟨⟨g, hg⟩, u⟩, rfl⟩
    exact h g hg u

/-- Paper: Corollary 7.3.3.8(3), p. 342. The intrinsic closure of the difference
span agrees with its weak closure, also for the trivial character in Lemma 7.3.3.7(3). -/
theorem actionDifferenceSpanOn_weakClosure [IsTopologicalAddGroup E] [T2Space E]
    [ContinuousSMul ℂ E] [LocallyConvexSpace ℝ E] :
    let V := actionDifferenceSpanOn X ρ ω
    toWeakSpace ℂ E '' (V.topologicalClosure : Set E) = closure (toWeakSpace ℂ E '' (V : Set E)) := by
  exact ((actionDifferenceSpanOn X ρ ω).restrictScalars ℝ).convex.toWeakSpace_closure ℂ

end SubsetSpaces

section SubsetAverageProperties

variable {G E : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [T2Space E] [ContinuousSMul ℂ E] [LocallyConvexSpace ℝ E]
  (μ : Measure G) [hμ : μ.IsHaarMeasure] (ρ : G →* (E →L[ℂ] E))
  (hρ : Continuous fun p : G × E ↦ ρ p.1 p.2) (ω : PontryaginDual G) (P : E →L[ℂ] E)

include hμ hρ

omit hμ hρ [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [BorelSpace G]
  [T2Space E] [ContinuousSMul ℂ E] [LocallyConvexSpace ℝ E] in
/-- Test the restricted Pettis integral against a continuous functional. -/
private theorem subsetActionAverage_dual_apply (X : Set G)
    (hP : IsPettisIsotypicAverageOn μ X ρ ω P) (u : E) (φ : StrongDual ℂ E) :
    φ (P u) = ∫ g in X, star (ω g : ℂ) * φ (ρ g u) ∂μ := by
  obtain ⟨_, he⟩ := hP u
  have h := LinearMap.congr_fun he φ
  change φ (P u) = ∫ g in X, φ (star (ω g : ℂ) • ρ g u) ∂μ at h
  simpa only [map_smul, smul_eq_mul] using h

omit hμ hρ [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [BorelSpace G] in
/-- The twisted orbit of an eigenvector is constant on the averaging set. -/
private theorem subsetActionAverage_apply_isotype (X : Set G) (hm : MeasurableSet X)
    (hP : IsPettisIsotypicAverageOn μ X ρ ω P) (u : E) (hu : u ∈ actionIsotypeOn X ρ ω) :
    P u = (μ.real X : ℂ) • u := by
  have : SeparatingDual ℂ E := locallyConvexSpace_separatingDual ℂ E
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).2
  intro φ
  have hc : (fun g ↦ star (ω g : ℂ) * φ (ρ g u)) =ᵐ[μ.restrict X] fun _ ↦ φ u :=
    (ae_restrict_mem (μ := μ) hm).mono fun g hg ↦ by
      change star (ω g : ℂ) * φ (ρ g u) = φ u
      rw [(mem_actionIsotypeOn X ρ ω u).mp hu g hg, map_smul, smul_eq_mul, ← mul_assoc]
      simp [← Circle.coe_inv_eq_conj]
  rw [subsetActionAverage_dual_apply μ ρ ω P X hP u φ, integral_congr_ae hc, integral_const,
    measureReal_restrict_apply_univ, Complex.real_smul, map_smul, smul_eq_mul]

/-- Paper: Lemma 7.3.3.7(2), p. 340. On the X-fixed vectors the average acts by
the mass of X. Corollary 7.3.3.8(2) gives the same scalar on the X-character space. -/
theorem relativelyCompactActionAverage_apply_isotype
    (X : Set G) (hX : IsCompact (closure X)) (hm : MeasurableSet X) (hi : (interior X).Nonempty)
    (hP : IsPettisIsotypicAverageOn μ X ρ ω P) (u : E) (hu : u ∈ actionIsotypeOn X ρ ω) :
    P u = (μ.real X : ℂ) • u := by
  exact subsetActionAverage_apply_isotype μ ρ ω P X hm hP u hu

/-- Paper: Lemma 7.3.3.7(2), p. 340. For a compact subgroup of positive ambient
Haar measure the normalized average projects onto the fixed space, or onto the
character space for the weighted average of Corollary 7.3.3.8(2). -/
theorem compactSubgroupActionAverage_isProj
    (H : Subgroup G) (hc : IsCompact (H : Set G)) (hm : 0 < μ (H : Set G))
    (hP : IsPettisIsotypicAverageOn μ H ρ ω P) :
    LinearMap.IsProj (actionIsotypeOn (H : Set G) ρ ω) ((μ.real H)⁻¹ • P) := by
  have hH : MeasurableSet (H : Set G) := hc.isClosed.measurableSet
  have hmass : μ.real (H : Set G) ≠ 0 :=
    (ENNReal.toReal_pos hm.ne' (hc.measure_lt_top (μ := μ)).ne).ne'
  have hmem (u : E) : P u ∈ actionIsotypeOn (H : Set G) ρ ω := by
    apply (mem_actionIsotypeOn ..).2
    intro k hk
    have : SeparatingDual ℂ E := locallyConvexSpace_separatingDual ℂ E
    apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).2
    intro φ
    have hpre : (k * ·) ⁻¹' (H : Set G) = (H : Set G) := by
      ext g
      change k * g ∈ H ↔ g ∈ H
      exact ⟨fun hg ↦ inv_mul_cancel_left k g ▸ H.mul_mem (H.inv_mem hk) hg, H.mul_mem hk⟩
    have ht := (measurePreserving_mul_left μ k).restrict_preimage hH
    rw [hpre] at ht
    let F (g : G) := (ω k : ℂ) * (star (ω g : ℂ) * φ (ρ g u))
    have htrans : (∫ g in H, F (k * g) ∂μ) = ∫ g in H, F g ∂μ :=
      ht.integral_comp (MeasurableEquiv.mulLeft k).measurableEmbedding F
    have h := subsetActionAverage_dual_apply μ ρ ω P H hP u (φ.comp (ρ k))
    rw [map_smul, subsetActionAverage_dual_apply μ ρ ω P H hP u φ, smul_eq_mul,
      ← integral_const_mul]
    change φ (ρ k (P u)) = ∫ g in H, F g ∂μ
    rw [← htrans]
    refine h.trans (integral_congr_ae (ae_of_all _ fun g ↦ ?_))
    simp only [F, ContinuousLinearMap.comp_apply, map_mul, Circle.coe_mul, star_mul',
      mul_apply_eq_comp]
    rw [mul_assoc (star (ω k : ℂ)), ← mul_assoc (ω k : ℂ)]
    simp [← Circle.coe_inv_eq_conj]
  refine ⟨fun u ↦ ?_, fun u hu ↦ ?_⟩
  · change ((↑((μ.real (H : Set G))⁻¹) : ℂ) • P u) ∈ actionIsotypeOn (H : Set G) ρ ω
    exact Submodule.smul_mem _ _ (hmem u)
  · change ((↑((μ.real (H : Set G))⁻¹) : ℂ) • P u) = u
    rw [subsetActionAverage_apply_isotype μ ρ ω P H hH hP u hu, Complex.ofReal_inv,
      smul_smul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hmass), one_smul]

/-- Paper: Lemma 7.3.3.7(3), p. 340. The kernel lies in the closed span of the
differences. Corollary 7.3.3.8(3) uses the differences of the character-twisted action. -/
theorem relativelyCompactActionAverage_ker_le
    (X : Set G) (hX : IsCompact (closure X)) (hm : MeasurableSet X) (hi : (interior X).Nonempty)
    (hP : IsPettisIsotypicAverageOn μ X ρ ω P) :
    P.ker ≤ (actionDifferenceSpanOn X ρ ω).topologicalClosure := by
  let S := (actionDifferenceSpanOn X ρ ω).topologicalClosure
  have hdiff (g : G) (hg : g ∈ X) (u : E) : u - star (ω g : ℂ) • ρ g u ∈ S :=
    (actionDifferenceSpanOn_le_iff X ρ ω S).mp (Submodule.le_topologicalClosure _) g hg u
  intro u hu
  change u ∈ S
  by_contra h
  obtain ⟨φ, hφ, hS⟩ := exists_dual_eq_zero_on_submodule_of_notMem S
    (Submodule.isClosed_topologicalClosure _) h
  have horbit : (fun g ↦ star (ω g : ℂ) * φ (ρ g u)) =ᵐ[μ.restrict X] fun _ ↦ φ u :=
    (ae_restrict_mem (μ := μ) hm).mono fun g hg ↦ by
      have he : φ u = star (ω g : ℂ) * φ (ρ g u) := by
        simpa only [map_sub, map_smul, smul_eq_mul, sub_eq_zero] using hS _ (hdiff g hg u)
      exact he.symm
  have hv := subsetActionAverage_dual_apply μ ρ ω P X hP u φ
  change P u = 0 at hu
  rw [hu, map_zero, integral_congr_ae horbit, integral_const, measureReal_restrict_apply_univ,
    Complex.real_smul] at hv
  have hmass : 0 < μ.real X := ENNReal.toReal_pos
    (μ.measure_pos_of_nonempty_interior hi).ne'
    ((measure_mono subset_closure).trans_lt (hX.measure_lt_top (μ := μ))).ne
  exact hφ ((mul_eq_zero.mp hv.symm).resolve_left (Complex.ofReal_ne_zero.mpr hmass.ne'))

/-- Paper: Lemma 7.3.3.7(3), p. 340. For a compact subgroup of positive ambient
Haar measure the kernel is the closed difference span. Corollary 7.3.3.8(3)
gives the equality for the twisted differences. -/
theorem compactSubgroupActionAverage_ker
    (H : Subgroup G) (hc : IsCompact (H : Set G)) (hm : 0 < μ (H : Set G))
    (hP : IsPettisIsotypicAverageOn μ H ρ ω P) :
    P.ker = (actionDifferenceSpanOn (H : Set G) ρ ω).topologicalClosure := by
  let : CompactSpace H := isCompact_iff_compactSpace.mp hc
  have hH : MeasurableSet (H : Set G) := hc.isClosed.measurableSet
  let ν : Measure H := μ.comap H.subtype
  have hj : MeasurableEmbedding H.subtype := MeasurableEmbedding.subtype_coe hH
  let : ν.IsMulLeftInvariant := Measure.IsMulLeftInvariant.comap μ (f := H.subtype) hj
  have hmass : ν univ = μ (H : Set G) := by
    change (μ.comap H.subtype) univ = _
    rw [hj.comap_apply, image_univ]
    exact congrArg μ (Subtype.range_coe (s := (H : Set G)))
  let : ν.IsHaarMeasure := Measure.isHaarMeasure_of_isCompact_nonempty_interior ν univ
    isCompact_univ (by simp) (by rw [hmass]; exact hm.ne')
    (by rw [hmass]; exact (hc.measure_lt_top (μ := μ)).ne)
  let ρH := ρ.comp H.subtype
  let ωH : PontryaginDual H := ω.comp ⟨H.subtype, continuous_subtype_val⟩
  have hρH : Continuous (fun p : H × E ↦ ρH p.1 p.2) :=
    hρ.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  have hPH : IsPettisIsotypicAverageOn ν univ ρH ωH P := by
    intro u
    rw [Measure.restrict_univ]
    obtain ⟨hi, he⟩ := hP u
    refine ⟨fun φ ↦ (integrableOn_iff_comap_subtypeVal hH).mp (hi φ), ?_⟩
    apply LinearMap.ext
    intro φ
    change φ (P u) = ∫ g : H, φ (star (ω g.val : ℂ) • ρ g.val u) ∂ν
    exact (LinearMap.congr_fun he φ).trans
      (integral_subtype_comap hH (fun g : G ↦ φ (star (ω g : ℂ) • ρ g u))).symm
  exact compactActionAverage_ker ν ρH hρH ωH P hPH

end SubsetAverageProperties

end RiemannMasullo
