module

public import RiemannMasullo.AppD_SchwartzBruhat.Sec2a

import RiemannMasullo.AppD_SchwartzBruhat.Sec1b
import RiemannMasullo.ForMathlib.Topology.Algebra.PontryaginDual.Real

/-! # Lifting homomorphisms from the real line and the integers -/

public section

namespace RiemannMasullo

section RealLift

open Function Set Topology

/-- The subgroup where the two maps into the common codomain agree. -/
private def liftPullback {G H A : Type*} [Group G] [Group A] [Monoid H]
    [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace A]
    (q : G →ₜ* H) (a : A →ₜ* H) : Subgroup (G × A) :=
  (q.toMonoidHom.comp (MonoidHom.fst G A)).eqLocus
    (a.toMonoidHom.comp (MonoidHom.snd G A))

/-- The second projection of a pullback of an open surjection is an open surjection. -/
private theorem liftPullback_isOpenQuotientMap {G H A : Type*} [Group G] [Group A] [Monoid H]
    [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace A]
    (q : G →ₜ* H) (a : A →ₜ* H) (hq : IsOpenMap q) (hs : Surjective q) :
    IsOpenQuotientMap (fun x : liftPullback q a ↦ x.val.2) := by
  refine ⟨?_, continuous_snd.comp continuous_subtype_val, ?_⟩
  · intro t
    obtain ⟨x, hx⟩ := hs (a t)
    exact ⟨⟨(x, t), hx⟩, rfl⟩
  · intro S hS
    obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.mp hS
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨U, V, hU, hV, hxU, hxV, hUV⟩ :=
      isOpen_prod_iff.mp hW x.val.1 x.val.2 hx
    refine Filter.mem_of_superset
      ((hV.inter ((hq U hU).preimage a.continuous)).mem_nhds
        ⟨hxV, x.val.1, hxU, x.property⟩) ?_
    rintro t ⟨htV, y, hy, he⟩
    exact ⟨⟨(y, t), he⟩, hUV ⟨hy, htV⟩, rfl⟩

/-- Pullback along an open quotient identifies its dual with a closed subgroup. -/
private theorem dual_map_isClosedEmbedding {G H : Type*} [CommGroup G] [CommGroup H]
    [TopologicalSpace G] [TopologicalSpace H] [IsTopologicalGroup G]
    [T2Space G] [T2Space H] [LocallyCompactSpace G]
    (q : G →ₜ* H) (hq : IsOpenQuotientMap q) :
    IsClosedEmbedding (PontryaginDual.map q) := by
  let K := q.toMonoidHom.ker
  have hK : IsClosed (K : Set G) := isClosed_eq q.continuous continuous_const
  let e : G ⧸ K ≃ₜ* H :=
    (QuotientGroup.quotientKerEquivOfSurjective q.toMonoidHom hq.surjective).toContinuousMulEquiv
      fun _ ↦ (QuotientGroup.isQuotientMap_mk K).isCoinducing.isOpen_preimage.symm.trans
        hq.isQuotientMap.isCoinducing.isOpen_preimage
  obtain ⟨d, hd⟩ := lcaQuotientDual_equiv_annihilator K hK
  let qDual := PontryaginDual.map (e : G ⧸ K →ₜ* H)
  let qDualInv := PontryaginDual.map (e.symm : H →ₜ* G ⧸ K)
  let u : PontryaginDual H ≃ₜ PontryaginDual (G ⧸ K) :=
    { toFun := qDual
      invFun := qDualInv
      left_inv := fun χ ↦ PontryaginDual.ext fun y ↦ congrArg χ (e.apply_symm_apply y)
      right_inv := fun χ ↦ PontryaginDual.ext fun x ↦ congrArg χ (e.symm_apply_apply x)
      continuous_toFun := qDual.continuous
      continuous_invFun := qDualInv.continuous }
  have hAnn : IsClosed (lcaAnnihilator K : Set (PontryaginDual G)) :=
    isClosed_eq (PontryaginDual.map (⟨K.subtype, continuous_subtype_val⟩ : K →ₜ* G)).continuous
      continuous_const
  have heq : (PontryaginDual.map q : PontryaginDual H → PontryaginDual G) =
      Subtype.val ∘ d ∘ u := by
    funext χ
    exact PontryaginDual.ext fun x ↦ (hd (u χ) x).symm
  rw [heq]
  exact hAnn.isClosedEmbedding_subtypeVal.comp
    (d.toHomeomorph.isClosedEmbedding.comp u.isClosedEmbedding)

/-- A closed copy of the real line in a locally Euclidean LCA group has a
continuous homomorphic retraction, obtained from a nonzero Euclidean coordinate. -/
private theorem exists_real_retraction {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] (he : IsLocallyEuclidean G)
    (i : Multiplicative ℝ →ₜ* G) (hi : IsClosedEmbedding i) :
    ∃ r : G →ₜ* Multiplicative ℝ, LeftInverse r i := by
  obtain ⟨m, n, D, _, _, _, ⟨e⟩⟩ := lca_equiv_real_torus_discrete he
  let E := EuclideanSpace ℝ (Fin m)
  let T := Fin n → AddCircle (1 : ℝ)
  let v : Multiplicative ℝ →ₜ* Multiplicative (E × T × D) :=
    (e : G →ₜ* Multiplicative (E × T × D)).comp i
  let vAdd : ℝ →+ E × T × D := AddMonoidHom.toMultiplicative.symm v.toMonoidHom
  have hcont : Continuous vAdd := v.continuous
  let L : ℝ →L[ℝ] E :=
    ((AddMonoidHom.fst E (T × D)).comp vAdd).toRealLinearMap hcont.fst
  have hL (t : ℝ) : L t = t • L 1 := by
    simpa only [smul_eq_mul, mul_one] using L.map_smul t (1 : ℝ)
  have hne : L 1 ≠ 0 := by
    intro hz
    -- Connectedness kills the discrete coordinate. A zero real coordinate would
    -- place the whole closed image in the compact torus.
    have hD : ∀ t : ℝ, (vAdd t).2.2 = 0 := by
      have hClopen : IsClopen ((fun t ↦ (vAdd t).2.2) ⁻¹' ({0} : Set D)) :=
        (isClopen_discrete _).preimage hcont.snd.snd
      have hAll := hClopen.eq_univ ⟨0, by simp⟩
      exact fun t ↦ show t ∈ (fun t ↦ (vAdd t).2.2) ⁻¹' ({0} : Set D) by
        rw [hAll]
        exact mem_univ t
    let K : Set (Multiplicative (E × T × D)) :=
      ({0} : Set E) ×ˢ (univ : Set T) ×ˢ ({0} : Set D)
    have hK : IsCompact K :=
      isCompact_singleton.prod (isCompact_univ.prod isCompact_singleton)
    have hv : IsClosedEmbedding v := e.toHomeomorph.isClosedEmbedding.comp hi
    have hall : v ⁻¹' K = univ := by
      apply eq_univ_of_forall
      intro t
      exact ⟨(hL t.toAdd).trans (by rw [hz, smul_zero]), mem_univ _, hD t.toAdd⟩
    have hCompact := hv.isCompact_preimage hK
    rw [hall] at hCompact
    exact noncompact_univ ℝ hCompact
  obtain ⟨j, hj⟩ : ∃ j : Fin m, (L 1) j ≠ 0 := by
    by_contra! h
    exact hne (PiLp.ext h)
  let F : E →L[ℝ] ℝ := ((L 1) j)⁻¹ • EuclideanSpace.proj j
  let rAdd : Additive G →+ ℝ :=
    F.toLinearMap.toAddMonoidHom.comp ((AddMonoidHom.fst E (T × D)).comp
      (MulEquiv.toAdditiveLeft e.toMulEquiv).toAddMonoidHom)
  refine ⟨⟨AddMonoidHom.toMultiplicativeRight rAdd, F.continuous.comp e.continuous.fst⟩,
    fun t ↦ ?_⟩
  apply Multiplicative.toAdd.injective
  change ((L 1) j)⁻¹ * (L t.toAdd) j = t.toAdd
  rw [hL t.toAdd]
  change ((L 1) j)⁻¹ * (t.toAdd * (L 1) j) = t.toAdd
  rw [mul_left_comm, inv_mul_cancel₀ hj, mul_one]

/-- Restrict to an open compactly generated subgroup, retract the dual map in
Euclidean coordinates, and transpose the retraction by Pontryagin biduality. -/
private theorem exists_real_section_of_openQuotient {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
    (q : G →ₜ* Multiplicative ℝ) (hq : IsOpenQuotientMap q) :
    ∃ b : Multiplicative ℝ →ₜ* G, RightInverse b q := by
  obtain ⟨H, _⟩ := exists_openCompactlyGeneratedSubgroup_contains (G := G)
    (isCompact_singleton (x := 1))
  let incl : H.val →ₜ* G := ⟨H.val.subtype, continuous_subtype_val⟩
  have hiOpen := H.property.1.isOpenEmbedding_subtypeVal
  let qH := q.comp incl
  have hOpen : IsOpenMap qH := hq.isOpenMap.comp hiOpen.isOpenMap
  let J : OpenSubgroup (Multiplicative ℝ) :=
    ⟨qH.toMonoidHom.range, by
      change IsOpen (Set.range qH)
      rw [← Set.image_univ]
      exact hOpen _ isOpen_univ⟩
  have : PreconnectedSpace (Multiplicative ℝ) := inferInstanceAs (PreconnectedSpace ℝ)
  have hFull : (J : Set (Multiplicative ℝ)) = univ :=
    J.isClopen.eq_univ ⟨1, J.one_mem⟩
  have hSurj : Surjective qH := fun t ↦
    show t ∈ (J : Set (Multiplicative ℝ)) from hFull ▸ mem_univ t
  let : LocallyCompactSpace H.val := hiOpen.locallyCompactSpace
  have hLoc := (isCompactlyGeneratedGroup_iff_dual_locallyEuclidean (G := H.val)).mp H.property.2
  obtain ⟨freq, _⟩ := exists_realPontryaginDualEquiv
  let f : Multiplicative ℝ →ₜ* PontryaginDual (Multiplicative ℝ) := freq
  let i := (PontryaginDual.map qH).comp f
  have hi : IsClosedEmbedding i :=
    (dual_map_isClosedEmbedding qH ⟨hSurj, qH.continuous, hOpen⟩).comp
      freq.toHomeomorph.isClosedEmbedding
  obtain ⟨r, hr⟩ := exists_real_retraction hLoc i hi
  let retract := f.comp r
  have hret (χ : PontryaginDual (Multiplicative ℝ)) : retract (PontryaginDual.map qH χ) = χ := by
    obtain ⟨t, rfl⟩ := freq.surjective χ
    exact congrArg freq (hr t)
  obtain ⟨eH, heH⟩ := pontryaginDual_bidual (G := H.val)
  obtain ⟨eR, heR⟩ := pontryaginDual_bidual (G := Multiplicative ℝ)
  let evalR : Multiplicative ℝ →ₜ* PontryaginDual (PontryaginDual (Multiplicative ℝ)) := eR
  let recoverH : PontryaginDual (PontryaginDual H.val) →ₜ* H.val := eH.symm
  let dualSection := (PontryaginDual.map retract).comp evalR
  let b := recoverH.comp dualSection
  refine ⟨incl.comp b, fun t ↦ ?_⟩
  apply eR.injective
  apply PontryaginDual.ext
  intro χ
  change eR (qH (b t)) χ = eR t χ
  rw [heR, heR]
  change PontryaginDual.map qH χ (b t) = χ t
  rw [← heH]
  have hb : eH (b t) = dualSection t := eH.apply_symm_apply _
  rw [hb]
  change eR t (retract (PontryaginDual.map qH χ)) = χ t
  rw [hret, heR]

end RealLift

variable {X Y : Type*} [AddCommGroup X] [TopologicalSpace X] [tgX : IsTopologicalAddGroup X]
  [t2X : T2Space X] [lcX : LocallyCompactSpace X] [AddCommGroup Y] [TopologicalSpace Y]
  [tgY : IsTopologicalAddGroup Y] [t2Y : T2Space Y] [lcY : LocallyCompactSpace Y]

include tgX t2X lcX tgY t2Y lcY

/-- Paper: Remark D.2.1.2, p. 1064. Every continuous homomorphism from the real
line lifts through a continuous open surjective homomorphism of Hausdorff locally
compact abelian groups. -/
theorem exists_real_hom_lift_of_open_surjective (q : X →ₜ+ Y) (hq : IsOpenMap q)
    (hs : Function.Surjective q) (a : ℝ →ₜ+ Y) :
    ∃ b : ℝ →ₜ+ X, q.comp b = a := by
  let q' : Multiplicative X →ₜ* Multiplicative Y :=
    ⟨AddMonoidHom.toMultiplicative q.toAddMonoidHom, q.continuous⟩
  let a' : Multiplicative ℝ →ₜ* Multiplicative Y :=
    ⟨AddMonoidHom.toMultiplicative a.toAddMonoidHom, a.continuous⟩
  let : T2Space (Multiplicative X) := t2X
  let : T2Space (Multiplicative Y) := t2Y
  let : T2Space (Multiplicative ℝ) := inferInstanceAs (T2Space ℝ)
  let P := liftPullback q' a'
  have hP : IsClosed (P : Set (Multiplicative X × Multiplicative ℝ)) :=
    isClosed_eq (q'.continuous.comp continuous_fst) (a'.continuous.comp continuous_snd)
  let : LocallyCompactSpace P := hP.locallyCompactSpace
  let p : P →ₜ* Multiplicative ℝ :=
    ⟨(MonoidHom.snd _ _).comp P.subtype, continuous_snd.comp continuous_subtype_val⟩
  obtain ⟨s, hs'⟩ := exists_real_section_of_openQuotient p
    (liftPullback_isOpenQuotientMap q' a' hq hs)
  let fst : P →ₜ* Multiplicative X :=
    ⟨(MonoidHom.fst _ _).comp P.subtype, continuous_fst.comp continuous_subtype_val⟩
  let b : ℝ →ₜ+ X := ⟨AddMonoidHom.toMultiplicative.symm (fst.comp s).toMonoidHom,
    fst.continuous.comp s.continuous⟩
  refine ⟨b, ContinuousAddMonoidHom.ext fun t ↦ ?_⟩
  let z := s (Multiplicative.ofAdd t)
  have hz : q' z.val.1 = a' (p z) := z.property
  exact hz.trans (congrArg a' (hs' (Multiplicative.ofAdd t)))

/-- Paper: Remark D.2.1.2, p. 1064. Every continuous homomorphism from the
discrete integers lifts through a continuous open surjective homomorphism of
Hausdorff locally compact abelian groups. -/
theorem exists_int_hom_lift_of_open_surjective (q : X →ₜ+ Y) (hq : IsOpenMap q)
    (hs : Function.Surjective q) (a : ℤ →ₜ+ Y) :
    ∃ b : ℤ →ₜ+ X, q.comp b = a := by
  -- Surjectivity is enough to lift the generator of the discrete source.
  obtain ⟨x, hx⟩ := hs (a 1)
  let b : ℤ →ₜ+ X := ⟨zmultiplesHom X x, continuous_of_discreteTopology⟩
  refine ⟨b, ContinuousAddMonoidHom.toAddMonoidHom_injective (AddMonoidHom.ext_int ?_)⟩
  change q ((1 : ℤ) • x) = a 1
  simpa only [one_zsmul] using hx

end RiemannMasullo
