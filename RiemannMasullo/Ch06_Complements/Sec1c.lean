module

public import RiemannMasullo.Ch06_Complements.Sec1b

import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Topology.Algebra.Group.OpenMapping
import Mathlib.Topology.Algebra.IsOpenUnits
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import RiemannMasullo.ForMathlib.MeasureTheory.Measure.Haar.Basic
import RiemannMasullo.Ch07_PeriodicSchauderBases.Sec4
import RiemannMasullo.ForMathlib.NumberTheory.NumberField.Completion.FinitePlace
import RiemannMasullo.ForMathlib.Topology.Algebra.OpenSubgroup

/-!
# The Second Structure Theorem relative to the norm-one characters

Masullo, §6.1, pp. 293–297. The finite set `S` indexes the finite places.
The character-valued charts use the completed inductive tensor product and the
character-coordinate map of §B.2.3. In the library's Fourier–Mellin transform the
character factor comes first.
-/

@[expose] public noncomputable section

open Function IsDedekindDomain MeasureTheory NumberField Set Topology UniformSpace
open scoped NNReal

namespace RiemannMasullo

set_option quotPrecheck false

attribute [local instance] uniformContinuousConstSMul_of_continuousConstSMul

variable {F : Type*} [Field F] [NumberField F]
variable {S : Finset (HeightOneSpectrum (𝓞 F))}

local notation "Jₛ" => SIdeleQuotient F S
local notation "mₛ" => continuousSIdeleQuotientNorm F S
local notation "Ω" => PontryaginDual (sIdeleQuotientNorm F S).ker
local notation "tests" => SchwartzBruhat (Multiplicative (SAdeleRing F S))
local notation "Θₛ" => SLocalAdelicThetaSpace F S
local notation "I₊" => Ioi (0 : ℝ)
local notation "I₋" => Iio (1 : ℝ)
local notation "I₀" => Ioo (0 : ℝ) 1
local notation "chart(" B ")" => Completion (InductiveTensor (SchwartzBruhat Ω) (SchwartzBergman B))
local notation "pairs" => chart(I₊) × chart(I₋)

local notation "surjₛ" => (sIdeleQuotientNormSection_rightInverse F S).surjective
local notation "modₛ" => (show IsModulation mₛ from
  ⟨isProperMap_sIdeleQuotientNorm F S, (surjₛ).exists.mp (exists_ne (1 : ℝ≥0ˣ))⟩)
local notation "coord(" B ", " ho ", " hc ", " hn ")" =>
  (existsUnique_relativeCauchyRealization mₛ modₛ surjₛ B ho hc hn).exists.choose
local notation "coord₊" => coord(I₊, isOpen_Ioi, ordConnected_Ioi, nonempty_Ioi)
local notation "coord₋" => coord(I₋, isOpen_Iio, ordConnected_Iio, nonempty_Iio)
local notation "coord₀" => coord(I₀, isOpen_Ioo, ordConnected_Ioo, nonempty_Ioo.mpr zero_lt_one)
local notation "twist(" χ ", " s ")" => quasiCharacterNormTwist (sIdeleQuotientNorm F S) (mₛ).continuous
  ((⟨Circle.coeHom, continuous_subtype_val⟩ : Circle →ₜ* ℂ).comp (χ)) (s)

variable (τ : ℝ≥0ˣ →ₜ* SIdeleQuotient F S) (hτ : RightInverse τ (sIdeleQuotientNorm F S))

local notation "liftχ(" ω ")" => (existsUnique_sLocalNormSectionCharacter τ hτ (ω)).exists.choose
local notation "ρ(" ω ", " s ")" => sLocalRhoFactor (F := F) (S := S) (twist(liftχ(ω), s))

local notation "finiteUnits" => (v : S) →
  (Submonoid.ofClass (HeightOneSpectrum.adicCompletionIntegers F v.val)).units

/-- Paper: §6.1.1, p. 293. The character group Λ of a finite-unit level is
the annihilator in the norm-one dual of the image of the open subgroup V. -/
def sLocalRelativeCharacterLevel (V : OpenSubgroup finiteUnits) : Subgroup Ω :=
  lcaAnnihilator (Subgroup.closure {k : (sIdeleQuotientNorm F S).ker |
    ∃ u : V, k.val = QuotientGroup.mk (sFiniteUnitIdele u.val)})

/-- Paper: §6.1.1, p. 293. The characters of Λ are precisely those whose
normalized extensions are trivial on every unit of V. -/
theorem mem_sLocalRelativeCharacterLevel_iff (V : OpenSubgroup finiteUnits) (ω : Ω) :
    ω ∈ sLocalRelativeCharacterLevel V ↔
      ∀ u : V, liftχ(ω) (QuotientGroup.mk (sFiniteUnitIdele u.val)) = 1 := by
  let K := (sIdeleQuotientNorm F S).ker
  let : CompactSpace K := isCompact_iff_compactSpace.mp (modₛ).isCompact_ker
  have he (k : K) : liftχ(ω) k.val = ω k :=
    DFunLike.congr_fun (existsUnique_sLocalNormSectionCharacter τ hτ ω).exists.choose_spec.1 k
  rw [sLocalRelativeCharacterLevel, mem_lcaAnnihilator_iff]
  constructor
  · intro h u
    let k : K := ⟨QuotientGroup.mk (sFiniteUnitIdele u.val), sFiniteUnitIdele_norm_one u.val⟩
    exact (he k).trans (h ⟨k, Subgroup.subset_closure ⟨u, rfl⟩⟩)
  · intro h
    have hle : Subgroup.closure {k : K | ∃ u : V,
        k.val = QuotientGroup.mk (sFiniteUnitIdele u.val)} ≤ ω.toMonoidHom.ker := by
      apply (Subgroup.closure_le _).mpr
      rintro k ⟨u, hu⟩
      change ω k = 1
      rw [← he k, hu]
      exact h u
    exact fun k ↦ hle k.property

section CompactlyGeneratedDual

private theorem quotientDual_compactlyGenerated_of_surjective
    {A B : Type*} [CommGroup A] [CommGroup B]
    [TopologicalSpace A] [TopologicalSpace B] [IsTopologicalGroup A] [IsTopologicalGroup B]
    [T2Space A] [T2Space B] [LocallyCompactSpace A] [LocallyCompactSpace B]
    [SigmaCompactSpace A] (f : A →ₜ* B) (hf : Surjective f) (hA : IsLocallyEuclidean A) :
    IsCompactlyGeneratedGroup (PontryaginDual B) := by
  let N := f.toMonoidHom.ker
  have hN : IsClosed (N : Set A) := isClosed_singleton.preimage f.continuous
  let : IsClosed (N : Set A) := hN
  let q := QuotientGroup.isQuotientMap_mk N
  let hq := (f.toMonoidHom.isOpenMap_of_sigmaCompact hf f.continuous).isQuotientMap f.continuous hf
  let e₀ := QuotientGroup.quotientKerEquivOfSurjective f.toMonoidHom hf
  let e : A ⧸ N ≃ₜ* B := e₀.toContinuousMulEquiv fun U ↦
    ((q.isOpen_preimage (s := e₀ ⁻¹' U)).symm.trans hq.isOpen_preimage)
  let pre := PontryaginDual.map (⟨e.toMonoidHom, e.continuous⟩ : A ⧸ N →ₜ* B)
  let post := PontryaginDual.map (⟨e.symm.toMonoidHom, e.symm.continuous⟩ : B →ₜ* A ⧸ N)
  let d : PontryaginDual B ≃ₜ* PontryaginDual (A ⧸ N) :=
    { __ := pre.toMonoidHom
      invFun := post
      left_inv := fun χ ↦ PontryaginDual.ext fun x ↦ congrArg χ (e.apply_symm_apply x)
      right_inv := fun χ ↦ PontryaginDual.ext fun x ↦ congrArg χ (e.symm_apply_apply x)
      continuous_toFun := pre.continuous
      continuous_invFun := post.continuous }
  obtain ⟨k, _⟩ := lcaQuotientDual_equiv_annihilator N hN
  have hL : IsClosed (lcaAnnihilator N : Set (PontryaginDual A)) :=
    isClosed_singleton.preimage (PontryaginDual.map
      (⟨N.subtype, continuous_subtype_val⟩ : N →ₜ* A)).continuous
  exact isCompactlyGeneratedGroup_of_continuousMulEquiv (d.trans k).symm
    (isCompactlyGeneratedGroup_closedSubgroup
      (isCompactlyGeneratedGroup_dual_of_isLocallyEuclidean hA) _ hL)

private theorem fg_of_discrete_compactlyGenerated {G : Type*} [CommGroup G] [TopologicalSpace G]
    [DiscreteTopology G] (L : Subgroup G) (hL : IsCompactlyGeneratedGroup L) : L.FG := by
  obtain ⟨K, _, hK, he⟩ := hL
  refine L.fg_iff.mpr ⟨L.subtype '' K, ?_, hK.finite_of_discrete.image _⟩
  rw [← MonoidHom.map_closure, he, Subgroup.map_top, L.range_subtype]

end CompactlyGeneratedDual

private theorem infiniteAdeleUnits_locallyEuclidean :
    IsLocallyEuclidean (InfiniteAdeleRing F)ˣ := by
  let A := InfiniteAdeleRing F
  let : T2Space A := inferInstanceAs (T2Space ((w : InfinitePlace F) → w.Completion))
  let : T2Space Aˣ := Units.isEmbedding_embedProduct.t2Space
  let (w : InfinitePlace F) : LocallyCompactSpace w.Completionˣ :=
    (IsOpenUnits.isOpenEmbedding_unitsVal (M := w.Completion)).locallyCompactSpace
  let : LocallyCompactSpace Aˣ := (ContinuousMulEquiv.piUnits (M := fun w : InfinitePlace F ↦ w.Completion)).toHomeomorph.isOpenEmbedding.locallyCompactSpace
  let embed (w : InfinitePlace F) : A →* ℂ :=
    (InfinitePlace.Completion.extensionEmbedding w).toMonoidHom.comp (Pi.evalMonoidHom _ w)
  let g (w : InfinitePlace F) : Aˣ →ₜ* ℂˣ := ⟨Units.map (embed w),
    ((InfinitePlace.Completion.isometry_extensionEmbedding w).continuous.comp
      (continuous_apply w)).units_map _⟩
  let e := toEuclidean (E := ℂ)
  have hC : IsLocallyEuclidean ℂˣ := ⟨_, ⟨(e.toHomeomorph.isOpenEmbedding.comp
    (IsOpenUnits.isOpenEmbedding_unitsVal (M := ℂ))).singletonChartedSpace⟩⟩
  obtain ⟨W,hW,hw⟩ := exists_nhds_one_of_isLocallyEuclidean hC
  let U : Set Aˣ := {u | ∀ w, g w u ∈ W}
  have hU : U ∈ 𝓝 1 := Filter.eventually_all.mpr fun w ↦
    ((g w).continuous.tendsto' _ _ (map_one (g w))).eventually hW
  apply isLocallyEuclidean_of_noSmallCyclicSubgroups hU
  intro u hu
  apply Units.ext
  funext w
  have hgu := hw (g w u) fun n ↦ by rw [← map_pow]; exact hu n w
  exact (InfinitePlace.Completion.extensionEmbedding w).injective
    ((congrArg Units.val hgu).trans (map_one (InfinitePlace.Completion.extensionEmbedding w)).symm)

section QuotientByFiniteUnitLevel

private theorem quotientProduct_surjective {A B Y : Type*} [CommGroup A] [CommGroup B] [CommGroup Y]
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace Y] [IsTopologicalGroup B]
    (W : Subgroup B) (j : A × B →ₜ* Y) (hj : Surjective j)
    (hunit : ∀ b ∈ W, j (1, b) = 1) : ∃ f : A × (B ⧸ W) →ₜ* Y, Surjective f := by
  let p : A × B →* A × (B ⧸ W) := (MonoidHom.id A).prodMap (QuotientGroup.mk' W)
  have hp : IsOpenQuotientMap p := IsOpenQuotientMap.id.prodMap QuotientGroup.isOpenQuotientMap_mk
  have hk : p.ker ≤ j.toMonoidHom.ker := by
    intro a ha
    have ha₁ : a.1 = 1 := congrArg Prod.fst ha
    have ha₂ : a.2 ∈ W := (QuotientGroup.eq_one_iff _).mp (congrArg Prod.snd ha)
    have he : a = (1, a.2) := Prod.ext ha₁ rfl
    exact (congrArg j he).trans (hunit _ ha₂)
  let f₀ : A × (B ⧸ W) →* Y := p.liftOfRightInverseAux (surjInv hp.surjective)
    (rightInverse_surjInv hp.surjective) j.toMonoidHom hk
  have hcomp : f₀ ∘ p = j := funext fun a ↦ MonoidHom.liftOfRightInverseAux_comp_apply _ _ _ _ hk a
  let f : A × (B ⧸ W) →ₜ* Y := ⟨f₀, hp.isQuotientMap.continuous_iff.mpr (hcomp ▸ j.continuous)⟩
  have hf : Surjective f := fun k ↦ by
    obtain ⟨a, rfl⟩ := hj k
    exact ⟨p a, congrFun hcomp a⟩
  exact ⟨f, hf⟩

end QuotientByFiniteUnitLevel

/-- Paper: §6.1.1, p. 293. The character group at each finite-unit level is
finitely generated. -/
theorem sLocalRelativeCharacterLevel_fg (V : OpenSubgroup finiteUnits) :
    (sLocalRelativeCharacterLevel V).FG := by
  let K := (sIdeleQuotientNorm F S).ker
  let : CompactSpace K := isCompact_iff_compactSpace.mp (modₛ).isCompact_ker
  let A := (InfiniteAdeleRing F)ˣ
  let : T2Space (InfiniteAdeleRing F) := inferInstanceAs (T2Space ((w : InfinitePlace F) → w.Completion))
  let : T2Space A := Units.isEmbedding_embedProduct.t2Space
  let B := (v : S) → (v.val.adicCompletion F)ˣ
  let R := (SAdeleRing F S)ˣ
  let E := ContinuousMulEquiv.piUnits (M := fun v : S ↦ v.val.adicCompletion F)
  let e : R ≃ₜ* A × B := (ContinuousMulEquiv.prodUnits (InfiniteAdeleRing F) _).trans
    (ContinuousMulEquiv.mk' ((Homeomorph.refl A).prodCongr E.toHomeomorph)
      (fun x y ↦ Prod.ext rfl (map_mul E x.2 y.2)))
  let i : finiteUnits →ₜ* B :=
    ⟨{ toFun := fun u v ↦ (u v).val, map_one' := rfl, map_mul' := fun _ _ ↦ rfl },
      continuous_pi fun v ↦ continuous_subtype_val.comp (continuous_apply v)⟩
  have hi : IsOpenEmbedding i := IsOpenEmbedding.piMap fun (v : S) ↦
    (Submonoid.isOpen_units (Valued.isOpen_valuationSubring (v.val.adicCompletion F))).isOpenEmbedding_subtypeVal
  let W := V.toSubgroup.map i.toMonoidHom
  have hW : IsOpen (W : Set B) := hi.isOpenMap _ V.isOpen
  let : DiscreteTopology (B ⧸ W) := QuotientGroup.discreteTopology hW
  let (v : S) : CompactSpace ↥(Submonoid.ofClass (v.val.adicCompletionIntegers F)).units :=
    isCompact_iff_compactSpace.mp (Submonoid.units_isCompact
      (isCompact_iff_compactSpace.mpr (compactSpace_adicCompletionIntegers v.val)))
  let : CompactSpace finiteUnits := Pi.compactSpace
  let H := V.toSubgroup.map (finiteUnitToNormOne (F := F) (S := S)).toMonoidHom
  have hH : IsCompact (H : Set K) := by
    change IsCompact (finiteUnitToNormOne '' (V : Set finiteUnits))
    exact ((isCompact_univ : IsCompact (univ : Set finiteUnits)).of_isClosed_subset
      V.isClosed (subset_univ _)).image finiteUnitToNormOne.continuous
  let : IsClosed (H : Set K) := hH.isClosed
  let qK : K →ₜ* K ⧸ H := ⟨QuotientGroup.mk' H, QuotientGroup.continuous_mk⟩
  have he (u : finiteUnits) : (e.symm (1, i u)) = sFiniteUnitIdele u := rfl
  have hHdef : (H : Set K) = {k : K | ∃ u : V, k.val = QuotientGroup.mk (sFiniteUnitIdele u.val)} := by
    ext k
    exact ⟨fun ⟨u, hu, he⟩ ↦ ⟨⟨u, hu⟩, (congrArg Subtype.val he).symm⟩,
      fun ⟨u, hu⟩ ↦ ⟨u.val, u.property, Subtype.ext hu.symm⟩⟩
  obtain ⟨τ, hτ⟩ := sIdeleQuotientNorm_exists_section F S
  let M := mₛ
  have hsection (t : ℝ≥0ˣ) : M (τ t) = t := hτ t
  have hnorm (g : Jₛ) : g / τ (M g) ∈ K := by
    change M (g / τ (M g)) = 1
    rw [map_div, hsection, div_self']
  let r : Jₛ →ₜ* K :=
    ⟨{ toFun := fun g ↦ ⟨g / τ (M g), hnorm g⟩
       map_one' := Subtype.ext (by simp)
       map_mul' := fun g h ↦ Subtype.ext (by simp [mul_div_mul_comm]) },
      (continuous_id.div' (τ.continuous.comp M.continuous)).subtype_mk hnorm⟩
  have hr (x : K) : r x.val = x := by
    apply Subtype.ext
    change x.val / τ (M x.val) = x.val
    have hx : M x.val = 1 := x.property
    rw [hx, map_one, div_one]
  let qR : R →ₜ* Jₛ := ⟨QuotientGroup.mk' _, QuotientGroup.continuous_mk⟩
  let j := qK.comp (r.comp (qR.comp (⟨e.symm.toMonoidHom, e.symm.continuous⟩ : A × B →ₜ* R)))
  have hr_surj : Surjective r := fun x ↦ ⟨x.val, hr x⟩
  have hj : Surjective j := QuotientGroup.mk_surjective.comp
    (hr_surj.comp (QuotientGroup.mk_surjective.comp e.symm.surjective))
  have hunit (b : B) (hb : b ∈ W) : j (1, b) = 1 := by
    obtain ⟨u, hu, rfl⟩ := hb
    change qK (r (qR (e.symm (1, i u)))) = 1
    rw [he]
    have hq : qR (sFiniteUnitIdele u) = (finiteUnitToNormOne u).val := rfl
    rw [hq, hr]
    exact (QuotientGroup.eq_one_iff _).mpr ⟨u, hu, rfl⟩
  obtain ⟨f, hf⟩ := quotientProduct_surjective W j hj hunit
  let (w : InfinitePlace F) : SecondCountableTopology w.Completion :=
    (InfinitePlace.Completion.isometry_extensionEmbedding w).isEmbedding.secondCountableTopology
  let (v : S) : ProperSpace (v.val.adicCompletion F) := properSpace_adicCompletion v.val
  let (v : S) : SecondCountableTopology (v.val.adicCompletion F)ˣ :=
    Units.isEmbedding_val₀.secondCountableTopology
  let (w : InfinitePlace F) : SecondCountableTopology w.Completionˣ :=
    Units.isEmbedding_val₀.secondCountableTopology
  let : SecondCountableTopology A :=
    (ContinuousMulEquiv.piUnits (M := fun w : InfinitePlace F ↦ w.Completion)).toHomeomorph.isEmbedding.secondCountableTopology
  let : SecondCountableTopology B :=
    inferInstanceAs (SecondCountableTopology ((v : S) → (v.val.adicCompletion F)ˣ))
  let (w : InfinitePlace F) : LocallyCompactSpace w.Completionˣ :=
    (IsOpenUnits.isOpenEmbedding_unitsVal (M := w.Completion)).locallyCompactSpace
  let : LocallyCompactSpace A := (ContinuousMulEquiv.piUnits (M := fun w : InfinitePlace F ↦ w.Completion)).toHomeomorph.isOpenEmbedding.locallyCompactSpace
  have hloc : IsLocallyEuclidean (A × (B ⧸ W)) := by
    obtain ⟨U, hU, hpow⟩ := exists_nhds_one_of_isLocallyEuclidean (infiniteAdeleUnits_locallyEuclidean (F := F))
    refine isLocallyEuclidean_of_noSmallCyclicSubgroups (prod_mem_nhds hU ((isOpen_discrete _).mem_nhds
      (mem_singleton (1 : B ⧸ W)))) fun a ha ↦ Prod.ext (hpow a.1 fun n ↦ (ha n).1) ?_
    exact mem_singleton_iff.mp (show a.2 ∈ ({1} : Set (B ⧸ W)) by simpa only [pow_one] using (ha 1).2)
  have hcg := quotientDual_compactlyGenerated_of_surjective f hf hloc
  obtain ⟨L, _⟩ := lcaQuotientDual_equiv_annihilator H hH.isClosed
  rw [sLocalRelativeCharacterLevel, ← hHdef, Subgroup.closure_eq]
  exact fg_of_discrete_compactlyGenerated _ (isCompactlyGeneratedGroup_of_continuousMulEquiv L hcg)

private theorem finiteUnits_openSubgroup_of_characters (t : Finset Ω) :
    ∃ V : OpenSubgroup finiteUnits, ∀ ω ∈ t, ∀ u : V, ω (finiteUnitToNormOne u.val) = 1 := by
  let (v : S) : CompactSpace ↥(Submonoid.ofClass (v.val.adicCompletionIntegers F)).units :=
    isCompact_iff_compactSpace.mp (Submonoid.units_isCompact
      (isCompact_iff_compactSpace.mpr (compactSpace_adicCompletionIntegers v.val)))
  let (v : S) : TotallyDisconnectedSpace ↥(Submonoid.ofClass (v.val.adicCompletionIntegers F)).units :=
    ⟨isTotallyDisconnected_of_image (Units.continuous_val.comp continuous_subtype_val).continuousOn
      (Units.val_injective.comp Subtype.val_injective) (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩
  let : CompactSpace finiteUnits := Pi.compactSpace
  let : TotallyDisconnectedSpace finiteUnits := inferInstanceAs
    (TotallyDisconnectedSpace ((v : S) → ↥(Submonoid.ofClass (v.val.adicCompletionIntegers F)).units))
  have ha : Circle.centeredArc (Real.pi / 2) ∈ 𝓝 (1 : Circle) := by
    simpa using Circle.hasBasis_centeredArc_div_two_pow.mem_of_mem (i := 0) trivial
  let W : Set finiteUnits := {u | ∀ ω : t, ω.val (finiteUnitToNormOne u) ∈ Circle.centeredArc (Real.pi / 2)}
  have hW : W ∈ 𝓝 1 := Filter.eventually_all.mpr fun ω ↦ by
    let χ := ω.val.comp finiteUnitToNormOne
    exact (χ.continuous.tendsto' _ _ (map_one χ)).eventually ha
  obtain ⟨V, _, hV⟩ := exists_compact_openSubgroup_sub_mem_nhds hW
  refine ⟨V, fun ω hω u ↦ Circle.eq_one_of_forall_pow_mem_centeredArc_pi_div_two ?_⟩
  intro k _
  rw [← map_pow, ← map_pow]
  exact hV (V.pow_mem u.property k) ⟨ω, hω⟩

/-- Paper: §6.1.1, p. 293. Every finitely generated subgroup of norm-one
characters is contained in one finite-unit level. -/
theorem sLocalRelativeCharacterLevel_cofinal (Λ : Subgroup Ω) (hΛ : Λ.FG) :
    ∃ V : OpenSubgroup finiteUnits, Λ ≤ sLocalRelativeCharacterLevel V := by
  classical
  obtain ⟨t, ht, hfin⟩ := Λ.fg_iff.mp hΛ
  obtain ⟨V, hV⟩ := finiteUnits_openSubgroup_of_characters hfin.toFinset
  refine ⟨V, ?_⟩
  rw [← ht]
  apply (Subgroup.closure_le _).mpr
  intro ω hω
  obtain ⟨τ, hτ⟩ := sIdeleQuotientNorm_exists_section F S
  apply (mem_sLocalRelativeCharacterLevel_iff τ hτ V ω).mpr
  intro u
  exact (DFunLike.congr_fun
    (existsUnique_sLocalNormSectionCharacter τ hτ ω).exists.choose_spec.1
      (finiteUnitToNormOne u.val)).trans (hV ω (hfin.mem_toFinset.mpr hω) u)

/-- Paper: §6.1.1, p. 293. The chart at level V consists of the completed
character tensors with zero component outside Λ. -/
def sLocalRelativeChartLevel (V : OpenSubgroup finiteUnits) (B : Set ℝ)
    (ho : IsOpen B) (hc : B.OrdConnected) (hn : B.Nonempty) : Submodule ℂ chart(B) :=
  ⨅ ω ∉ sLocalRelativeCharacterLevel V,
    LinearMap.ker ((LinearMap.proj ω).comp (coord(B, ho, hc, hn)).toLinearMap)

/-- Paper: §6.1.1, p. 293. A chart belongs to the stage of V exactly when
its scalar strip functions vanish off the dual of the level quotient. -/
theorem mem_sLocalRelativeChartLevel_iff (V : OpenSubgroup finiteUnits) (B : Set ℝ)
    (ho : IsOpen B) (hc : B.OrdConnected) (hn : B.Nonempty) (a : chart(B)) :
    a ∈ sLocalRelativeChartLevel V B ho hc hn ↔
      ∀ ω ∉ sLocalRelativeCharacterLevel V, coord(B, ho, hc, hn) a ω = 0 := by
  exact (Submodule.mem_iInf _).trans (forall_congr' fun _ ↦
    (Submodule.mem_iInf _).trans (forall_congr' fun _ ↦ LinearMap.mem_ker))

/-- Paper: §6.1.1, p. 293. On a finite-unit level the chart topology is generated
by the suprema on compact weight intervals with arbitrary polynomial weights in
character word length and vertical height. -/
theorem sLocalRelativeChartLevel_withSeminorms (V : OpenSubgroup finiteUnits) (B : Set ℝ)
    (ho : IsOpen B) (hc : B.OrdConnected) (hn : B.Nonempty)
    {ι : Type*} [Finite ι] (gen : Group.Generators (sLocalRelativeCharacterLevel V) ι) :
    let E := sLocalRelativeChartLevel V B ho hc hn
    let intervals := {d : ℝ × ℝ // d.1 ≤ d.2 ∧ Icc d.1 d.2 ⊆ B}
    ∃ p : intervals × ℕ × ℕ → Seminorm ℂ E, WithSeminorms p ∧
      ∀ (d : intervals) (j N : ℕ) (a : E),
        IsLUB {r : ℝ | ∃ (ω : sLocalRelativeCharacterLevel V) (s : ℂ),
          s.re ∈ Icc d.val.1 d.val.2 ∧ r =
            (1 + (gen.wordLength ω : ℝ)) ^ j * (1 + |s.im|) ^ N *
              ‖(coord(B, ho, hc, hn) a.val ω.val).val s‖} (p (d, j, N) a) := by
  exact relativeChart_stage_presentation (G := Jₛ) mₛ modₛ surjₛ B ho hc hn
    (sIdeleQuotientNormSection F S) (sIdeleQuotientNormSection_rightInverse F S)
    (sLocalRelativeCharacterLevel (F := F) (S := S) V) (sLocalRelativeCharacterLevel_fg (F := F) (S := S) V)
    gen (sLocalRelativeChartLevel (F := F) (S := S) V B ho hc hn)
    (mem_sLocalRelativeChartLevel_iff (F := F) (S := S) V B ho hc hn)
    (D := Ω) (A := sLocalRelativeCharacterLevel (F := F) (S := S) V)
    gen (sLocalRelativeChartLevel (F := F) (S := S) V B ho hc hn)
    (fun a w s ↦ (coord(B, ho, hc, hn) a.val w.val).val s)
    LinearMap.id IsInducing.id (Equiv.refl _) (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)

section RelativeChartReflection

open scoped TensorProduct

/-- Reflecting a closed substrip preserves rapid decay since the polynomial weights at
`z` and `1 - z` bound each other up to a constant and a weight of degree zero. -/
private theorem relativeBergman_reflect_mem {I J : Set ℝ}
    (hIJ : ∀ x : ℝ, 1 - x ∈ I ↔ x ∈ J) (u : SchwartzBergman I) :
    (fun z ↦ u.val (1 - z)) ∈ schwartzBergmanSubmodule J := by
  have href (z : ℂ) : 1 - z ∈ Complex.re ⁻¹' I ↔ z ∈ Complex.re ⁻¹' J := by
    simpa only [mem_preimage, Complex.sub_re, Complex.one_re] using hIJ z.re
  refine ⟨fun z hz ↦ u.property.1 (mt (href z).mp hz),
    u.property.2.1.comp (by fun_prop) (fun z hz ↦ (href z).mpr hz), ?_⟩
  intro a b hab hsub N
  have hi : Icc (1-b) (1-a) ⊆ I := by
    intro x hx
    have h : 1 - x ∈ J := hsub ⟨by linarith [hx.2], by linarith [hx.1]⟩
    simpa only [sub_sub_cancel] using (hIJ (1-x)).mpr h
  obtain ⟨A, hA⟩ := u.property.2.2 (1-b) (1-a) (by linarith) hi 0
  obtain ⟨B, hB⟩ := u.property.2.2 (1-b) (1-a) (by linarith) hi N
  refine ⟨2 ^ N * max A B, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  let w := 1 - z
  have hw : w ∈ Complex.re ⁻¹' Icc (1-b) (1-a) := by
    change 1-b ≤ (1-z).re ∧ (1-z).re ≤ 1-a
    simp only [Complex.sub_re, Complex.one_re]
    exact ⟨sub_le_sub_left hz.2 _, sub_le_sub_left hz.1 _⟩
  have hbound : ‖z‖ ≤ 1 + ‖w‖ := by simpa [w] using norm_sub_le (1 : ℂ) w
  change ‖z ^ N * u.val w‖ ≤ _
  rw [norm_mul, norm_pow]
  rcases le_total ‖w‖ 1 with h | h
  · have hA' : ‖u.val w‖ ≤ A := by simpa using hA (mem_image_of_mem _ hw)
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (by linarith : ‖z‖ ≤ 2) N)
      (hA'.trans (le_max_left _ _)) (norm_nonneg _) (by positivity)
  · have hB' := hB (mem_image_of_mem _ hw)
    rw [norm_mul, norm_pow] at hB'
    calc
      _ ≤ (2 * ‖w‖) ^ N * ‖u.val w‖ := by gcongr; linarith
      _ = 2 ^ N * (‖w‖ ^ N * ‖u.val w‖) := by rw [mul_pow, mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hB'.trans (le_max_right _ _)) (by positivity)

/-- On each vertical trace the strip reflection is the continuous Schwartz pullback by negation. -/
private theorem relativeBergman_reflect_continuous {I J : Set ℝ}
    (hI : IsOpen I) (hJ : IsOpen J) (cI : OrdConnected I) (cJ : OrdConnected J)
    (nI : I.Nonempty) (nJ : J.Nonempty) (hIJ : ∀ x ∈ J, 1 - x ∈ I)
    (R : SchwartzBergman I → SchwartzBergman J)
    (hR : ∀ f z, (R f).val z = f.val (1 - z)) : Continuous R := by
  obtain ⟨T, hT, eT⟩ := schwartzBergman_schwartzLine_topology I hI cI nI
  obtain ⟨V, hV, eV⟩ := schwartzBergman_schwartzLine_topology J hJ cJ nJ
  let N := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.neg ℝ : ℝ ≃L[ℝ] ℝ) (F := ℂ)
  apply eV.continuous_iff.mpr
  apply continuous_pi
  intro a
  let b : I := ⟨1 - a.val, hIJ a.val a.property⟩
  have heq (f : SchwartzBergman I) : V (R f) a = N (T f b) := by
    ext x
    change V (R f) a x = T f b (-x)
    rw [hV, hT]
    simp only [weightedVerticalTrace, pow_zero, one_mul, hR, b, Complex.ofReal_sub,
      Complex.ofReal_one, Complex.ofReal_neg, neg_mul]
    apply congrArg f.val
    ring
  exact (N.continuous.comp ((continuous_apply b).comp eT.continuous)).congr fun f ↦ (heq f).symm

/-- Reflection exchanges the two half-plane spaces, including their vertical-trace topologies. -/
theorem relativeBergman_reflection :
    ∃ e : SchwartzBergman I₋ ≃L[ℂ] SchwartzBergman I₊, (∀ (v : SchwartzBergman I₋) z, (e v).val z = v.val (1 - z)) ∧
      ∀ (u : SchwartzBergman I₊) z, (e.symm u).val z = u.val (1 - z) := by
  have hl (x : ℝ) : 1 - x ∈ I₋ ↔ x ∈ I₊ := by
    simp [mem_Iio, mem_Ioi]
  have hr (x : ℝ) : 1 - x ∈ I₊ ↔ x ∈ I₋ := by
    simp [mem_Iio, mem_Ioi]
  let R (v : SchwartzBergman I₋) : SchwartzBergman I₊ := ⟨_, relativeBergman_reflect_mem hl v⟩
  let L (u : SchwartzBergman I₊) : SchwartzBergman I₋ := ⟨_, relativeBergman_reflect_mem hr u⟩
  let e : SchwartzBergman I₋ ≃ₗ[ℂ] SchwartzBergman I₊ :=
    { toFun := R
      invFun := L
      left_inv := fun v ↦ Subtype.ext (funext fun z ↦ congrArg v.val (sub_sub_cancel 1 z))
      right_inv := fun u ↦ Subtype.ext (funext fun z ↦ congrArg u.val (sub_sub_cancel 1 z))
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have cp := relativeBergman_reflect_continuous isOpen_Iio isOpen_Ioi
    ordConnected_Iio ordConnected_Ioi ⟨0, by norm_num⟩ ⟨1, by norm_num⟩
    (fun x ↦ (hl x).mpr) R (fun _ _ ↦ rfl)
  have cm := relativeBergman_reflect_continuous isOpen_Ioi isOpen_Iio
    ordConnected_Ioi ordConnected_Iio ⟨1, by norm_num⟩ ⟨0, by norm_num⟩
    (fun x ↦ (hr x).mpr) L (fun _ _ ↦ rfl)
  exact ⟨⟨e, cp, cm⟩, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

section CompletedTensorCongruence

private theorem chart_tensor_congr {A₁ B₁ A₂ B₂ : Type*}
    [AddCommGroup A₁] [Module ℂ A₁] [TopologicalSpace A₁] [PolynormableSpace ℂ A₁] [T2Space A₁]
    [AddCommGroup B₁] [Module ℂ B₁] [TopologicalSpace B₁] [PolynormableSpace ℂ B₁] [T2Space B₁]
    [AddCommGroup A₂] [Module ℂ A₂] [TopologicalSpace A₂] [PolynormableSpace ℂ A₂] [T2Space A₂]
    [AddCommGroup B₂] [Module ℂ B₂] [TopologicalSpace B₂] [PolynormableSpace ℂ B₂] [T2Space B₂]
    (e : A₁ ≃L[ℂ] A₂) (v : B₁ ≃L[ℂ] B₂) :
    ∃ M : Completion (InductiveTensor A₁ B₁) ≃L[ℂ] Completion (InductiveTensor A₂ B₂), ∀ a b,
      M (Completion.coe' (α := InductiveTensor A₁ B₁) (a ⊗ₜ[ℂ] b)) =
        Completion.coe' (α := InductiveTensor A₂ B₂) (e a ⊗ₜ[ℂ] v b) := by
  let L : InductiveTensor A₁ B₁ →L[ℂ] InductiveTensor A₂ B₂ :=
    ⟨inductiveTensorMap e.toLinearMap v.toLinearMap, inductiveTensorMap_continuous e.toContinuousLinearMap v.toContinuousLinearMap⟩
  let R : InductiveTensor A₂ B₂ →L[ℂ] InductiveTensor A₁ B₁ :=
    ⟨inductiveTensorMap e.symm.toLinearMap v.symm.toLinearMap, inductiveTensorMap_continuous e.symm.toContinuousLinearMap v.symm.toContinuousLinearMap⟩
  let J := TensorProduct.congr e.toLinearEquiv v.toLinearEquiv
  have hr (x : Completion (InductiveTensor A₁ B₁)) : R.completion (L.completion x) = x := by
    refine Completion.induction_on (p := fun z ↦ R.completion (L.completion z) = z) x
      (isClosed_eq (R.completion.continuous.comp L.completion.continuous) continuous_id) fun a ↦ ?_
    rw [ContinuousLinearMap.completion_apply_coe, ContinuousLinearMap.completion_apply_coe]
    exact congrArg Completion.coe' (J.symm_apply_apply a)
  have hl (x : Completion (InductiveTensor A₂ B₂)) : L.completion (R.completion x) = x := by
    refine Completion.induction_on (p := fun z ↦ L.completion (R.completion z) = z) x
      (isClosed_eq (L.completion.continuous.comp R.completion.continuous) continuous_id) fun a ↦ ?_
    rw [ContinuousLinearMap.completion_apply_coe, ContinuousLinearMap.completion_apply_coe]
    exact congrArg Completion.coe' (J.apply_symm_apply a)
  exact ⟨ContinuousLinearEquiv.equivOfInverse L.completion R.completion hr hl,
    fun a b ↦ L.completion_apply_coe (a ⊗ₜ[ℂ] b)⟩

end CompletedTensorCongruence

section TensorCoordinateCongruence

private theorem tensorEquiv_coordinate_law {X Y Z I : Type*}
    [AddCommGroup X] [Module ℂ X] [TopologicalSpace X] [PolynormableSpace ℂ X] [T2Space X]
    [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y] [PolynormableSpace ℂ Y] [T2Space Y]
    [AddCommGroup Z] [Module ℂ Z] [TopologicalSpace Z] [PolynormableSpace ℂ Z] [T2Space Z]
    (P : X ≃L[ℂ] X) (Q : Y ≃L[ℂ] Z)
    (ev : X → I → ℂ) (w : I → I) (hP : ∀ x i, ev (P x) i = ev x (w i))
    (j₁ : Completion (InductiveTensor X Y) →L[ℂ] (I → Y))
    (j₂ : Completion (InductiveTensor X Z) →L[ℂ] (I → Z))
    (h₁ : ∀ x y i, j₁ (Completion.coe' (α := InductiveTensor X Y) (x ⊗ₜ[ℂ] y)) i = ev x i • y)
    (h₂ : ∀ x z i, j₂ (Completion.coe' (α := InductiveTensor X Z) (x ⊗ₜ[ℂ] z)) i = ev x i • z) :
    ∃ J : Completion (InductiveTensor X Y) ≃L[ℂ] Completion (InductiveTensor X Z),
      ∀ c i, j₂ (J c) i = Q (j₁ c (w i)) := by
  obtain ⟨J, hJ⟩ := chart_tensor_congr P Q
  refine ⟨J, fun c i ↦ ?_⟩
  let L := j₂.comp J.toContinuousLinearMap
  let R := (ContinuousLinearMap.pi fun i : I ↦ Q.toContinuousLinearMap.comp (ContinuousLinearMap.proj (w i))).comp j₁
  suffices he : L = R from congrFun (DFunLike.congr_fun he c) i
  apply relativeTensor_hom_ext
  intro x y
  funext i
  change j₂ (J (Completion.coe' (α := InductiveTensor X Y) (x ⊗ₜ[ℂ] y))) i =
    Q (j₁ (Completion.coe' (α := InductiveTensor X Y) (x ⊗ₜ[ℂ] y)) (w i))
  rw [hJ, h₂, h₁, map_smul, hP]

end TensorCoordinateCongruence

section CharacterInversion

private theorem schwartzBruhat_inversion_equiv {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] :
    ∃ E : SchwartzBruhat G ≃L[ℂ] SchwartzBruhat G, ∀ f : SchwartzBruhat G, ∀ w, E f w = f w⁻¹ := by
  let v : G ≃ₜ* G := ⟨MulEquiv.inv _, continuous_inv, continuous_inv⟩
  obtain ⟨P, hP⟩ := exists_schwartzBruhat_comp_equivCLM v
  have hPP (x : SchwartzBruhat G) : P (P x) = x := by
    apply (SchwartzBruhat.toSubmodule G).injective
    apply Subtype.ext
    funext w
    change P (P x) w = x w
    exact (hP (P x) w).trans ((hP x (v w)).trans (congrArg x (inv_inv w)))
  exact ⟨ContinuousLinearEquiv.equivOfInverse P P hPP hPP, hP⟩

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  (m : G →ₜ* ℝ≥0ˣ) (hm : IsModulation m) (hsurj : Surjective m)

local notation "K" => m.toMonoidHom.ker
local notation "X" => SchwartzBruhat (PontryaginDual K)
local notation "CP" => Completion (InductiveTensor X (SchwartzBergman I₊))
local notation "CM" => Completion (InductiveTensor X (SchwartzBergman I₋))
local notation "j₊" => (existsUnique_relativeCauchyRealization m hm hsurj I₊ isOpen_Ioi ordConnected_Ioi nonempty_Ioi).exists.choose
local notation "j₋" => (existsUnique_relativeCauchyRealization m hm hsurj I₋ isOpen_Iio ordConnected_Iio nonempty_Iio).exists.choose

private theorem relativeChartReflection_generic :
    ∃ J : CP ≃L[ℂ] CM, ∀ (c : CP) (ω : PontryaginDual K) (s : ℂ),
      (j₋ (J c) ω).val s = (j₊ c ω⁻¹).val (1 - s) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hm.isCompact_ker
  let : T2Space X := schwartzBruhat_t2_of_stages
  let : TopologicalSpace.MetrizableSpace (SchwartzBergman I₊) :=
    (schwartzBergman_frechet I₊ isOpen_Ioi ordConnected_Ioi nonempty_Ioi).2.2.1
  let : TopologicalSpace.MetrizableSpace (SchwartzBergman I₋) :=
    (schwartzBergman_frechet I₋ isOpen_Iio ordConnected_Iio nonempty_Iio).2.2.1
  refine (schwartzBruhat_inversion_equiv (G := PontryaginDual K)).elim fun P hP ↦ ?_
  refine relativeBergman_reflection.elim fun e h ↦ ?_
  have he := h.2
  have hplus : ∀ (x : X) (y : SchwartzBergman I₊) (ω : PontryaginDual K),
      j₊ (Completion.coe' (α := InductiveTensor X (SchwartzBergman I₊)) (x ⊗ₜ[ℂ] y)) ω = x ω • y :=
    (existsUnique_relativeCauchyRealization m hm hsurj I₊ isOpen_Ioi ordConnected_Ioi nonempty_Ioi).exists.choose_spec
  have hminus : ∀ (x : X) (y : SchwartzBergman I₋) (ω : PontryaginDual K),
      j₋ (Completion.coe' (α := InductiveTensor X (SchwartzBergman I₋)) (x ⊗ₜ[ℂ] y)) ω = x ω • y :=
    (existsUnique_relativeCauchyRealization m hm hsurj I₋ isOpen_Iio ordConnected_Iio nonempty_Iio).exists.choose_spec
  refine (tensorEquiv_coordinate_law P e.symm (fun f ω ↦ f ω) Inv.inv hP j₊ j₋ hplus hminus).elim
    fun J hJ ↦ ?_
  exact ⟨J, fun c ω s ↦ (congrArg (fun b : SchwartzBergman I₋ ↦ b.val s) (hJ c ω)).trans (he _ s)⟩

end CharacterInversion

/-- Inverting the character and reflecting the spectral parameter identifies the two half-plane charts. -/
theorem relativeChartReflection :
    ∃ J : chart(I₊) ≃L[ℂ] chart(I₋), ∀ (c : chart(I₊)) (ω : Ω) (s : ℂ) (_hs : s.re ∈ I₋),
      (coord₋ (J c) ω).val s = (coord₊ c ω⁻¹).val (1 - s) := by
  exact (relativeChartReflection_generic mₛ modₛ surjₛ).elim fun J h ↦ ⟨J, fun c ω s _ ↦ h c ω s⟩

end RelativeChartReflection

section RelativeWeightedTheta

attribute [local instance] instSIdeleQuotientMeasurableSpaceSec4

local notation "decay(" B ")" => ModulatedExponentialDecay mₛ B
local notation "Mellin(" B ", " f ", " χ ", " s ", " hs ")" =>
  modulatedFourierMellin mₛ B modₛ (sLocalQuotientTamagawaMeasure F S) (f)
    ⟨twist(χ, s), by
      change quasiCharacterAbscissa _ _ _ (twist(χ, s)) ∈ B
      rw [quasiCharacterAbscissa_of_unitary_twist _ _ _ _ (χ) (s) (fun _ ↦ rfl)]
      exact hs⟩

/-- Section-normalized character extension commutes with inversion. -/
theorem normSectionCharacter_inv (ω : Ω) : liftχ(ω⁻¹) = liftχ(ω)⁻¹ := by
  have H := existsUnique_sLocalNormSectionCharacter τ hτ ω⁻¹
  apply H.unique H.exists.choose_spec
  refine ⟨?_, ?_⟩
  · ext1 u
    change (liftχ(ω) u.val)⁻¹ = (ω u)⁻¹
    exact congrArg Inv.inv (normSectionCharacter_on_ker τ hτ ω u)
  · intro t
    change (liftχ(ω) (τ t))⁻¹ = 1
    rw [(existsUnique_sLocalNormSectionCharacter τ hτ ω).exists.choose_spec.2 t, inv_one]

private theorem normalizedTwist_product (ω : Ω) (s : ℂ)
    (u : (sIdeleQuotientNorm F S).ker) (t : ℝ≥0ˣ) :
    twist(liftχ(ω), s) (u.val * τ t) = (ω u : ℂ) * ((t.val : ℝ) : ℂ) ^ s := by
  let χ := liftχ(ω)
  let n := sIdeleQuotientNorm F S
  have hN : n (u.val * τ t) = t := (map_mul n _ _).trans
    ((congrArg₂ (· * ·) u.property (hτ t)).trans (one_mul t))
  have hχt : χ (τ t) = 1 := (existsUnique_sLocalNormSectionCharacter τ hτ ω).exists.choose_spec.2 t
  have hχ : χ (u.val * τ t) = ω u := (map_mul χ _ _).trans
    ((congrArg₂ (· * ·) (normSectionCharacter_on_ker τ hτ ω u) hχt).trans (mul_one (ω u)))
  exact congrArg₂ (fun (v : Circle) (x : ℝ≥0ˣ) ↦ (v : ℂ) * ((x.val : ℝ) : ℂ) ^ s) hχ hN

/-- The relative Mellin equivalence realizes the transform of a decay function in each character coordinate. -/
theorem relativeMellinEquiv (B : Set ℝ) (ho : IsOpen B) (hc : B.OrdConnected)
    (hn : B.Nonempty) :
    ∃ e : decay(B) ≃L[ℂ] chart(B), Injective (coord(B, ho, hc, hn)) ∧
      ∀ (f : decay(B)) (ω : Ω) (s : ℂ) (hs : s.re ∈ B),
        (coord(B, ho, hc, hn) (e f) ω).val s = Mellin(B, f, liftχ(ω), s, hs) := by
  let μ := sLocalQuotientTamagawaMeasure F S
  let : BorelSpace Jₛ := ⟨rfl⟩
  let : μ.IsHaarMeasure := (sLocalQuotientTamagawaMeasure_isWeil (F := F) (S := S)).1
  let Q := coordinate_mellin_of_modulation mₛ modₛ surjₛ B ho hc hn τ hτ μ
  refine Q.elim fun e h ↦ ⟨e, h.1, fun f ω s hs ↦ ?_⟩
  let hM := h.2
  let c := twist(liftχ(ω), s)
  have hcs : c ∈ relativeVerticalStrip (mₛ).toMonoidHom (modₛ).1 (modₛ).2 B :=
    unitaryNormTwist_mem_relativeVerticalStrip mₛ modₛ B liftχ(ω) s hs
  exact (hM f ⟨c, hcs⟩ ω s hs (normalizedTwist_product τ hτ ω s)).symm

private theorem relativeThetaToDecay :
    ∃ T : Θₛ →L[ℂ] decay(I₊), ∀ (f : tests) (g : Jₛ),
      (T (Submodule.Quotient.mk f)).val g = sLocalAdelicThetaOnClasses F S f g := by
  refine (sLocalAdelicTheta_continuous_weighted (F := F) (S := S)
    I₊ isOpen_Ioi ordConnected_Ioi nonempty_Ioi (Subset.rfl)).elim fun A hA ↦ ?_
  let K := LinearMap.ker (sLocalAdelicTheta F S)
  have hK : K ≤ A.ker := by
    intro f hf
    apply LinearMap.mem_ker.mpr
    apply Subtype.ext
    funext g
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective g
    change (A f).val (QuotientGroup.mk x) = 0
    exact (hA f _).trans ((sLocalAdelicThetaOnClasses_mk F S f x).trans
      (DFunLike.congr_fun (LinearMap.mem_ker.mp hf) x))
  exact ⟨K.liftQL A hK, hA⟩

private theorem relativeMellin_theta_mk (B : Set ℝ) (hB : B ⊆ I₊)
    (f : tests) (a : decay(B)) (ha : ∀ g, a.val g = sLocalAdelicThetaOnClasses F S f g)
    (ω : Ω) (s : ℂ) (hs : s.re ∈ B) :
    Mellin(B, a, liftχ(ω), s, hs) = sLocalIdelicZFunction f (twist(liftχ(ω), s)) := by
  have hp := hB hs
  let c := twist(liftχ(ω), s)
  change (∫ g : Jₛ, a.val g * c g ∂(sLocalQuotientTamagawaMeasure F S)) = sLocalIdelicZFunction f c
  have he : (∫ g : Jₛ, a.val g * c g ∂(sLocalQuotientTamagawaMeasure F S)) = sLocalThetaMellinIntegral f c :=
    integral_congr_ae (.of_forall fun g ↦ congrArg (· * c g) (ha g))
  exact he.trans ((sLocalThetaMellinIntegral_eq_zeta f ⟨liftχ(ω), s, hp, rfl⟩).trans
    (sLocalIdelicZFunction_eq_integral f ⟨liftχ(ω), s, hp, rfl⟩).symm)

private theorem relativeMellin_pair_of_theta
    (E : decay(I₊) ≃L[ℂ] chart(I₊))
    (hE : ∀ (f : decay(I₊)) (ω : Ω) (s : ℂ) (hs : s.re ∈ I₊),
      (coord₊ (E f) ω).val s = Mellin(I₊, f, liftχ(ω), s, hs))
    (J : chart(I₊) ≃L[ℂ] chart(I₋))
    (hJ : ∀ (c : chart(I₊)) (ω : Ω) (s : ℂ), s.re ∈ I₋ →
      (coord₋ (J c) ω).val s = (coord₊ c ω⁻¹).val (1 - s))
    (f : tests) (a b : decay(I₊))
    (ha : ∀ g, a.val g = sLocalAdelicThetaOnClasses F S f g)
    (hb : ∀ g, b.val g = sLocalAdelicThetaOnClasses F S (sAdeleSchwartzFourier f) g)
    (ω : Ω) :
    (coord₊ (E a) ω, coord₋ (J (E b)) ω) = sLocalZetaPair liftχ(ω) (Submodule.Quotient.mk f) := by
  have hpair := sLocalZetaPair_mk (F := F) (S := S) liftχ(ω) f
  apply Prod.ext
  · apply relativeBergman_ext
    intro s hs
    exact (hE a ω s hs).trans ((relativeMellin_theta_mk τ hτ I₊ Subset.rfl f a ha ω s hs).trans
      (hpair.1 hs).symm)
  · apply relativeBergman_ext
    intro s hs
    have hpos : (1 - s).re ∈ I₊ := by
      simpa only [mem_Ioi, Complex.sub_re, Complex.one_re] using sub_pos.mpr hs
    have hθ := relativeMellin_theta_mk τ hτ I₊ Subset.rfl (sAdeleSchwartzFourier f) b hb ω⁻¹
      (1 - s) hpos
    have hinv : sLocalIdelicZFunction (sAdeleSchwartzFourier f) (twist(liftχ(ω⁻¹), 1 - s)) =
        sLocalIdelicZFunction (sAdeleSchwartzFourier f) (twist(liftχ(ω)⁻¹, 1 - s)) :=
      congrArg (fun χ : PontryaginDual Jₛ ↦ sLocalIdelicZFunction (sAdeleSchwartzFourier f)
        (twist(χ, 1 - s))) (normSectionCharacter_inv τ hτ ω)
    exact (hJ (E b) ω s hs).trans ((hE b ω⁻¹ _ hpos).trans (hθ.trans (hinv.trans (hpair.2 hs).symm)))

private theorem relativeTheta_to_positivePair :
    ∃ V : Θₛ →L[ℂ] decay(I₊) × decay(I₊), ∀ (f : tests) (g : Jₛ),
      (V (Submodule.Quotient.mk f)).1.val g = sLocalAdelicThetaOnClasses F S f g ∧
      (V (Submodule.Quotient.mk f)).2.val g = sLocalAdelicThetaOnClasses F S (sAdeleSchwartzFourier f) g := by
  refine (relativeThetaToDecay (F := F) (S := S)).elim fun T hT ↦ ?_
  let H := existsUnique_sLocalThetaFourier (F := F) (S := S)
  let Four := H.exists.choose
  let V := T.prod (T.comp Four.toContinuousLinearMap)
  refine ⟨V, fun f g ↦ ⟨hT f g, ?_⟩⟩
  exact (congrArg (fun x : Θₛ ↦ (T x).val g) (H.exists.choose_spec.2 f)).trans
    (hT (sAdeleSchwartzFourier f) g)

section WeightedThetaInj

private theorem injective_quotient_of_function_evaluations {E G W : Type*}
    [AddCommGroup E] [Module ℂ E] [TopologicalSpace G] [TopologicalSpace E]
    (θ : E →ₗ[ℂ] C(G, ℂ)) (T : E ⧸ θ.ker → W) (ev : W → G → ℂ)
    (h : ∀ f g, ev (T (Submodule.Quotient.mk f)) g = θ f g) : Injective T := by
  intro x y he
  revert he
  refine Submodule.Quotient.induction_on _ x fun f ↦ ?_
  refine Submodule.Quotient.induction_on _ y fun g hT ↦ ?_
  apply (Submodule.Quotient.eq θ.ker).mpr
  apply LinearMap.mem_ker.mpr
  rw [map_sub, sub_eq_zero]
  exact ContinuousMap.ext fun z ↦ (h f z).symm.trans ((congrArg (fun w ↦ ev w z) hT).trans (h g z))

end WeightedThetaInj

local notation "PositiveMellin(" E ")" =>
  ∀ (f : decay(I₊)) (ω : Ω) (s : ℂ) (hs : s.re ∈ I₊),
    (coord₊ ((E) f) ω).val s = Mellin(I₊, f, liftχ(ω), s, hs)
local notation "ReflectedCharts(" J ")" =>
  ∀ (c : chart(I₊)) (ω : Ω) (s : ℂ), s.re ∈ I₋ →
    (coord₋ ((J) c) ω).val s = (coord₊ c ω⁻¹).val (1 - s)
local notation "ThetaOnFunctions(" V ")" =>
  ∀ (f : tests) (g : Jₛ),
    ((V) (Submodule.Quotient.mk f)).1.val g = sLocalAdelicThetaOnClasses F S f g ∧
    ((V) (Submodule.Quotient.mk f)).2.val g = sLocalAdelicThetaOnClasses F S (sAdeleSchwartzFourier f) g
local notation "RelativeZetaOnTests(" U ")" =>
  ∀ (f : tests) (ω : Ω),
    (coord₊ ((U) (Submodule.Quotient.mk f)).1 ω, coord₋ ((U) (Submodule.Quotient.mk f)).2 ω) =
      sLocalZetaPair liftχ(ω) (Submodule.Quotient.mk f)

attribute [local instance 2000] Prod.instModule in
/-- The relative zeta pair factors through the two decay functions, Mellin transformation and reflection. -/
theorem relativeZetaPair_model :
    ∃ (E : decay(I₊) ≃L[ℂ] chart(I₊)), Injective (coord₊) ∧ PositiveMellin(E) ∧
    ∃ (J : chart(I₊) ≃L[ℂ] chart(I₋)), ReflectedCharts(J) ∧
    ∃ (V : Θₛ →L[ℂ] decay(I₊) × decay(I₊)), ThetaOnFunctions(V) ∧
    ∃ U : Θₛ →L[ℂ] pairs, RelativeZetaOnTests(U) ∧ Injective U ∧
      ∀ x, U x = (E (V x).1, J (E (V x).2)) := by
  refine (relativeMellinEquiv τ hτ I₊ isOpen_Ioi ordConnected_Ioi nonempty_Ioi).elim fun E hE ↦ ?_
  refine (relativeChartReflection (F := F) (S := S)).elim fun J hJ ↦ ?_
  refine (relativeTheta_to_positivePair (F := F) (S := S)).elim fun V hV ↦ ?_
  let U := (E.prodCongr (E.trans J)).toContinuousLinearMap.comp V
  have hApp (x : Θₛ) : U x = (E (V x).1, J (E (V x).2)) := rfl
  have hfst : Injective (fun x : Θₛ ↦ (V x).1) :=
    injective_quotient_of_function_evaluations (sLocalAdelicTheta F S) (fun x : Θₛ ↦ (V x).1)
      (fun w u ↦ w.val (QuotientGroup.mk u))
      (fun f u ↦ ((hV f _).1).trans (sLocalAdelicThetaOnClasses_mk F S f u))
  have hU : Injective U := fun x y h ↦ hfst (E.injective (congrArg Prod.fst
    ((hApp x).symm.trans (h.trans (hApp y)))))
  refine ⟨E,hE.1,hE.2,J,hJ,V,hV,U,fun f ω ↦ ?_,hU,hApp⟩
  exact relativeMellin_pair_of_theta τ hτ E hE.2 J hJ f _ _ (fun g ↦ (hV f g).1) (fun g ↦ (hV f g).2) ω

end RelativeWeightedTheta

/-- Paper: Theorem 6.1.1.1, p. 279. The scalar zeta pairs of §4.4.1 for the
section-normalized characters assemble uniquely into a continuous linear map
from the full theta quotient to the two character-valued charts.
Deviation: The completed tensors use the character-first order of
`modulatedFourierMellin_tensor`. -/
theorem existsUnique_sLocalRelativeZetaPair :
    ∃! U : Θₛ →L[ℂ] pairs, ∀ (f : tests) (ω : Ω),
      (coord₊ (U (Submodule.Quotient.mk f)).1 ω, coord₋ (U (Submodule.Quotient.mk f)).2 ω) =
        sLocalZetaPair liftχ(ω) (Submodule.Quotient.mk f) := by
  refine (relativeMellinEquiv τ hτ I₊ isOpen_Ioi ordConnected_Ioi nonempty_Ioi).elim fun E hEp ↦ ?_
  refine (relativeMellinEquiv τ hτ I₋ isOpen_Iio ordConnected_Iio nonempty_Iio).elim fun _ hEm ↦ ?_
  refine (relativeChartReflection (F := F) (S := S)).elim fun J hJ ↦ ?_
  refine (relativeTheta_to_positivePair (F := F) (S := S)).elim fun V hV ↦ ?_
  let U := (E.prodCongr (E.trans J)).toContinuousLinearMap.comp V
  have hU (f : tests) (ω : Ω) :
      (coord₊ (U (Submodule.Quotient.mk f)).1 ω, coord₋ (U (Submodule.Quotient.mk f)).2 ω) =
        sLocalZetaPair liftχ(ω) (Submodule.Quotient.mk f) :=
    relativeMellin_pair_of_theta τ hτ E hEp.2 J hJ f _ _ (fun g ↦ (hV f g).1) (fun g ↦ (hV f g).2) ω
  refine ⟨U, hU, fun T hT ↦ ContinuousLinearMap.ext ?_⟩
  intro x
  refine Submodule.Quotient.induction_on _ x fun f ↦ ?_
  apply Prod.ext
  · exact hEp.1 (funext fun ω ↦ congrArg Prod.fst ((hT f ω).trans (hU f ω).symm))
  · exact hEm.1 (funext fun ω ↦ congrArg Prod.snd ((hT f ω).trans (hU f ω).symm))

/-- Paper: Theorem 6.1.1.1, p. 279. The two simultaneous Mellin coordinates
of a theta class form the map U. -/
def sLocalRelativeZetaPair : Θₛ →L[ℂ] pairs :=
  (existsUnique_sLocalRelativeZetaPair τ hτ).exists.choose

private theorem sLocalZetaPair_eq_zetaIntegral (χ : PontryaginDual Jₛ) (f : tests)
    (a : SchwartzBergman I₊) (b : SchwartzBergman I₋)
    (h : (a, b) = sLocalZetaPair χ (Submodule.Quotient.mk f)) :
    EqOn a.val (fun s ↦ sLocalIdelicZetaIntegral f (twist(χ, s))) (Complex.re ⁻¹' I₊) ∧
      EqOn b.val (fun s ↦ sLocalIdelicZetaIntegral (sAdeleSchwartzFourier f) (twist(χ⁻¹, 1 - s)))
        (Complex.re ⁻¹' I₋) := by
  obtain ⟨h₁, h₂⟩ := sLocalZetaPair_mk χ f
  have ha := congrArg (fun z : SchwartzBergman I₊ × SchwartzBergman I₋ ↦ z.1.val) h
  have hb := congrArg (fun z : SchwartzBergman I₊ × SchwartzBergman I₋ ↦ z.2.val) h
  constructor
  · intro s hs
    exact (congrFun ha s).trans ((h₁ hs).trans (sLocalIdelicZFunction_eq_integral f ⟨χ, s, hs, rfl⟩))
  · intro s hs
    have hpos : (1 - s).re ∈ I₊ := by simpa only [mem_Ioi, Complex.sub_re, Complex.one_re] using sub_pos.mpr hs
    exact (congrFun hb s).trans ((h₂ hs).trans
      (sLocalIdelicZFunction_eq_integral _ ⟨χ⁻¹, 1 - s, hpos, rfl⟩))

/-- Paper: Theorem 6.1.1.1, p. 279. On a representative the first chart is the
zeta integral of the test function. The second is the zeta integral of its
additive Fourier transform at the inverse character and the reflected exponent. -/
theorem sLocalRelativeZetaPair_mk (f : tests) (ω : Ω) :
    let p := sLocalRelativeZetaPair τ hτ (Submodule.Quotient.mk f)
    let χ := liftχ(ω)
    EqOn (coord₊ p.1 ω).val (fun s ↦ sLocalIdelicZetaIntegral f (twist(χ, s)))
        (Complex.re ⁻¹' I₊) ∧
      EqOn (coord₋ p.2 ω).val
        (fun s ↦ sLocalIdelicZetaIntegral (sAdeleSchwartzFourier f) (twist(χ⁻¹, 1 - s)))
        (Complex.re ⁻¹' I₋) := by
  exact sLocalZetaPair_eq_zetaIntegral liftχ(ω) f _ _
    ((existsUnique_sLocalRelativeZetaPair τ hτ).exists.choose_spec f ω)

/-- Paper: Theorem 6.1.1.1, p. 279. The matching subspace W consists of the
pairs whose component at every norm-one character belongs to its scalar
matching subspace of §4.4.1. -/
def sLocalRelativeZetaMatching : Submodule ℂ pairs :=
  ⨅ ω : Ω, (sLocalZetaMatching liftχ(ω)).comap
    (((LinearMap.proj ω).comp (coord₊).toLinearMap).prodMap
      ((LinearMap.proj ω).comp (coord₋).toLinearMap))

/-- Paper: Theorem 6.1.1.1, p. 279. Membership in W is the pointwise
functional equation on the common open strip at every norm-one character. -/
theorem mem_sLocalRelativeZetaMatching_iff (p : pairs) :
    p ∈ sLocalRelativeZetaMatching τ hτ ↔ ∀ (ω : Ω) (s : ℂ), s.re ∈ I₀ →
      (coord₊ p.1 ω).val s = ρ(ω, s) * (coord₋ p.2 ω).val s := by
  exact (Submodule.mem_iInf _).trans (forall_congr' fun ω ↦ mem_sLocalZetaMatching liftχ(ω) _)

/-- Paper: Theorem 6.1.2.1, p. 285. Subtracting the rho multiple of the
second restriction from the first gives the unique continuous linear overlap
difference on the character-valued charts. -/
theorem existsUnique_sLocalRelativeCechDifference :
    ∃! D : pairs →L[ℂ] chart(I₀), ∀ (p : pairs) (ω : Ω) (s : ℂ), s.re ∈ I₀ →
      (coord₀ (D p) ω).val s = (coord₊ p.1 ω).val s - ρ(ω, s) * (coord₋ p.2 ω).val s := by
  let t := (sIdeleQuotientNormSection F S)
  have ht := sIdeleQuotientNormSection_rightInverse F S
  have he := (relativeChart_coordinates_properties mₛ modₛ surjₛ I₀ isOpen_Ioo ordConnected_Ioo
    (nonempty_Ioo.mpr zero_lt_one) t ht).1
  refine (relative_chart_restriction mₛ modₛ surjₛ (I := I₊) (J := I₀) (fun _ h ↦ h.1)
    isOpen_Ioi ordConnected_Ioi nonempty_Ioi isOpen_Ioo ordConnected_Ioo (nonempty_Ioo.mpr zero_lt_one)).elim fun R hR ↦ ?_
  refine (sLocalRelativeRho_multiplier τ hτ I₋ I₀ isOpen_Iio ordConnected_Iio nonempty_Iio
    isOpen_Ioo ordConnected_Ioo (nonempty_Ioo.mpr zero_lt_one) (fun _ h ↦ h.2) (fun _ h ↦ h.1)).elim fun M hM ↦ ?_
  exact chart_difference_of_coordinate_maps (A := chart(I₊)) (B := chart(I₋)) (C := chart(I₀)) (D := Ω)
    coord₊ coord₋ coord₀ he (fun w z ↦ ρ(w,z)) R hR M hM

/-- Paper: Theorem 6.1.2.1, p. 285. The map Δ sends a chart pair to its
difference on the overlap strip. -/
def sLocalRelativeCechDifference : pairs →L[ℂ] chart(I₀) :=
  (existsUnique_sLocalRelativeCechDifference τ hτ).exists.choose

end RiemannMasullo
