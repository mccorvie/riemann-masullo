module

public import RiemannMasullo.Ch02_AdelicTheta.Sec2a
public import RiemannMasullo.Ch03_IdelicZeta.Sec1
public import RiemannMasullo.AppD_SchwartzBruhat.Sec3b
import RiemannMasullo.Ch02_AdelicTheta.Sec3_QuotientMeasure
import RiemannMasullo.Ch04_ThetaZSpaces.Sec2b_IsotypicAverages
import RiemannMasullo.ForMathlib.NumberTheory.NumberField.Completion.FinitePlace
import RiemannMasullo.ForMathlib.MeasureTheory.Measure.Count
import RiemannMasullo.ForMathlib.Topology.Covering.AddCircle
import RiemannMasullo.AppC_LCTVS.Sec2a_part2
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! # Periodization of compactly supported idelic tests

Masullo, Proposition 6.2.1.1 and the integrated translation action, p. 286.
-/

@[expose] public noncomputable section

namespace RiemannMasullo

open Function IsDedekindDomain MeasureTheory NumberField Set Topology
open scoped NumberField.AdeleRing ContDiff

set_option quotPrecheck false

variable (F : Type*) [Field F] [NumberField F]
local notation "Places" => HeightOneSpectrum (𝓞 F)
variable (S : Finset (HeightOneSpectrum (𝓞 F)))
local notation "G" => (SAdeleRing F S)ˣ
local notation "Γ" => (Set.integer (S : Set Places) F)ˣ
local notation "J" => SIdeleQuotient F S
local notation "Eₛ(" T ")" => SchwartzBruhat (Multiplicative (SAdeleRing F T))

local instance instT2SIdeleCh06Sec1 : T2Space G :=
  (sIdeleGroup_description F S).2.1

local instance instLocallyCompactSIdeleCh06Sec1 : LocallyCompactSpace G :=
  (sIdeleGroup_description F S).2.2.1

local notation "D" => BruhatCompactSupport G
local notation "classOf" => (QuotientGroup.mk : G → J)

/-- Paper: §6.2.1, p. 285. The S-local arithmetic difference space is the algebraic
complex span of the differences between additive tests and their translates by S-units. -/
def sLocalThetaDifferenceSpan : Submodule ℂ (Eₛ(S)) :=
  Submodule.span ℂ (Set.range fun p : Γ × Eₛ(S) ↦
    p.2 - schwartzBruhatUnitTranslate (R := SAdeleRing F S) (sUnitEmbedding F S p.1) p.2)

/-- Paper: §6.2.1, p. 285. Left translation by the inverse in the argument preserves
the space of compactly supported Bruhat tests on the ideles. -/
theorem sIdeleTest_translate_mem (y : G) (h : D) :
    (fun x ↦ h.val (y⁻¹ * x)) ∈ bruhatCompactSupportSubmodule G := by
  refine ⟨(mem_bruhatSmoothSubmodule_iff _).mpr fun p ↦ ?_, ?_⟩
  · let f : ↥(bruhatSmoothSubmodule : Submodule ℂ (G → ℂ)) := ⟨h.val, h.property.1⟩
    obtain ⟨g, hg, _⟩ := bruhatFirstOrder_translate (1 : LCATopologicalLie G) f y
    rw [← funext hg]
    exact (mem_bruhatSmoothSubmodule_iff _).mp g.property p
  · exact h.property.2.comp_homeomorph (Homeomorph.mulLeft y⁻¹)

/-- Paper: §6.2.1, p. 285. Left translation acts linearly on idelic tests. -/
theorem sIdeleTest_translate_isLinear (y : G) :
    IsLinearMap ℂ (fun h : D ↦ (⟨_, sIdeleTest_translate_mem F S y h⟩ : D)) := by
  exact ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- Paper: §6.2.1, p. 285. Left translation on idelic tests sends h to x ↦ h(y⁻¹x). -/
def sIdeleTestTranslate (y : G) : D →ₗ[ℂ] D :=
  IsLinearMap.mk' _ (sIdeleTest_translate_isLinear F S y)

/-- Paper: §6.2.1, p. 285. Evaluation of a translated idelic test uses the inverse
of the translating idele. -/
theorem sIdeleTestTranslate_apply (y : G) (h : D) (x : G) :
    (sIdeleTestTranslate F S y h).val x = h.val (y⁻¹ * x) := by
  rfl

/-- Regard an S-unit as an element of the projected diagonal subgroup. -/
def sUnitDiagonalEquiv : Γ ≃ sProjectedDiagonal F S :=
  Equiv.ofBijective (fun u ↦ ⟨sUnitEmbedding F S u, ⟨_, ⟨u, rfl⟩, rfl⟩⟩) (by
    constructor
    · intro u v huv
      apply Units.ext
      apply (sAdele_additive_quotient F S).1
      exact congrArg (fun x : sProjectedDiagonal F S ↦ x.val.val) huv
    · rintro ⟨x, ⟨_, ⟨u, rfl⟩, rfl⟩⟩
      exact ⟨u, rfl⟩)

/-- A compact set meets the discrete diagonal in finitely many points. -/
private theorem sUnitEmbedding_finite_preimage (K : Set G) (hK : IsCompact K) :
    ((sUnitEmbedding F S) ⁻¹' K).Finite := by
  let : DiscreteTopology (sProjectedDiagonal F S) := discreteTopology_sProjectedDiagonal
  have hc : IsCompact ((Subtype.val : sProjectedDiagonal F S → G) ⁻¹' K) :=
    isClosed_sProjectedDiagonal.isClosedEmbedding_subtypeVal.isCompact_preimage hK
  change ((sUnitDiagonalEquiv F S) ⁻¹' (Subtype.val ⁻¹' K)).Finite
  exact hc.finite_of_discrete.preimage (sUnitDiagonalEquiv F S).injective.injOn

private theorem sIdeleTest_orbit_summable (h : D) (x : G) :
    Summable (fun γ : Γ ↦ h.val (sUnitEmbedding F S γ * x)) := by
  classical
  have hfin := sUnitEmbedding_finite_preimage F S _
    ((Homeomorph.mulRight x).isCompact_preimage.mpr h.property.2)
  exact (hasSum_sum_of_ne_finset_zero (s := hfin.toFinset) fun γ hγ ↦
    image_eq_zero_of_notMem_tsupport (fun hm ↦ hγ (hfin.mem_toFinset.mpr hm))).summable

private theorem sIdeleTest_orbit_factors (h : D) :
    FactorsThrough (fun x : G ↦ ∑' γ : Γ, h.val (sUnitEmbedding F S γ * x)) classOf := by
  intro a b hab
  obtain ⟨u, hu⟩ := (sUnitDiagonalEquiv F S).surjective ⟨a⁻¹ * b, QuotientGroup.eq.mp hab⟩
  have huval : sUnitEmbedding F S u = a⁻¹ * b := congrArg Subtype.val hu
  rw [show b = a * sUnitEmbedding F S u by rw [huval, mul_inv_cancel_left]]
  refine ((Equiv.mulRight u).tsum_eq (fun ξ ↦ h.val (sUnitEmbedding F S ξ * a))).symm.trans ?_
  apply tsum_congr
  intro ξ
  change h.val (sUnitEmbedding F S (ξ * u) * a) = _
  rw [map_mul, mul_assoc, mul_comm (sUnitEmbedding F S u) a]

section

open scoped ENNReal

section ElementaryDescent
variable {m n r m' n' r' : ℕ} {F F' : Type*}
  [AddCommGroup F] [TopologicalSpace F] [DiscreteTopology F]
  [AddCommGroup F'] [TopologicalSpace F'] [DiscreteTopology F']

/-- On a neighborhood of the origin the elementary cover is injective. -/
private theorem ideleElementaryCover_injOn :
    ∃ W ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)),
      InjOn (elementaryCoverZeroHom (r := r) (F := F)) W := by
  let W := ⋂ i : Fin n, (fun v : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) ↦ v.2 i) ⁻¹'
    Ioo (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1)
  have hW : IsOpen W := isOpen_iInter_of_finite fun i ↦ isOpen_Ioo.preimage
    ((PiLp.continuous_apply 2 _ i).comp continuous_snd)
  have hzero : 0 ∈ W := by simp [W]; norm_num
  refine ⟨W, hW.mem_nhds hzero, fun x hx y hy h ↦ Prod.ext (congrArg (fun v : ElementaryLieGroup m n r F ↦ v.1) h) ?_⟩
  apply PiLp.ext
  intro i
  apply AddCircle.injOn_coe_Ico (1 : ℝ) (-(1 / 2 : ℝ))
    (Ioo_subset_Ico_self (mem_iInter.mp hx i)) (Ioo_subset_Ico_self (mem_iInter.mp hy i))
  exact congrArg (fun v : ElementaryLieGroup m n r F ↦ v.2.1 i) h

/-- Openness of the homomorphism makes its linear lift between universal covers surjective. -/
private theorem ideleElementaryHom_cover_rightInverse
    (a : ElementaryLieGroup m n r F →+ ElementaryLieGroup m' n' r' F')
    (ha : Continuous a) (hao : IsOpenMap a) :
    ∃ lift : (EuclideanSpace ℝ (Fin m') × EuclideanSpace ℝ (Fin n')) →L[ℝ]
      (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)),
      ∀ v, a (elementaryCover (lift v) 0 0) = elementaryCover v 0 0 := by
  let c := elementaryCoverZeroHom (m := m) (n := n) (r := r) (F := F)
  let d := elementaryCoverZeroHom (m := m') (n := n') (r := r') (F := F')
  let A := a.comp c
  have hA : Continuous A := ha.comp elementaryCoverZeroHom_continuous_isOpenMap.1
  let R := (AddMonoidHom.fst _ _).comp A
  let T := (AddMonoidHom.fst _ _).comp ((AddMonoidHom.snd _ _).comp A)
  choose l hl using fun i : Fin n' ↦ exists_addCircle_coe_linearMap_eq
    ((Pi.evalAddMonoidHom _ i).comp T) ((continuous_apply i).comp hA.snd.fst)
  let L := (R.toRealLinearMap hA.fst).prod ((EuclideanSpace.equiv (Fin n') ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi l))
  have hL (v) : d (L v) = A v := by
    refine Prod.ext rfl (Prod.ext (funext fun i ↦ hl i v) ?_)
    have h := hA.snd.snd.isConst_of_preconnectedSpace v 0
    rw [map_zero A] at h
    exact h.symm
  obtain ⟨W, hW, hi⟩ := ideleElementaryCover_injOn (m := m') (n := n') (r := r') (F := F')
  have hpre : L ⁻¹' W ∈ 𝓝 0 := L.continuous.continuousAt.preimage_mem_nhds (L.map_zero.symm ▸ hW)
  have hopen : IsOpenMap A := hao.comp elementaryCoverZeroHom_continuous_isOpenMap.2
  have him : A '' (L ⁻¹' W) ∈ 𝓝 0 := A.map_zero ▸ hopen.image_mem_nhds hpre
  have hd : Continuous d := elementaryCoverZeroHom_continuous_isOpenMap.1
  have hV : d ⁻¹' (A '' (L ⁻¹' W)) ∈ 𝓝 0 := hd.continuousAt.preimage_mem_nhds (d.map_zero.symm ▸ him)
  have hs : L.range = ⊤ := L.range.eq_top_of_nonempty_interior' ⟨0, mem_interior_iff_mem_nhds.mpr (by
    filter_upwards [hW, hV] with x hx hdx
    rcases hdx with ⟨u, hu, he⟩
    exact ⟨u, hi hu hx ((hL u).trans he)⟩)⟩
  obtain ⟨lift, hJ⟩ := L.exists_rightInverse_of_surjective hs
  refine ⟨lift, fun x ↦ (hL (lift x)).symm.trans (congrArg d ?_)⟩
  exact DFunLike.congr_fun hJ x

/-- Smoothness on the cover descends through an open surjective elementary homomorphism. -/
private theorem ideleContDiff_of_comp_elementaryHom [Finite F] {p : ℕ∞}
    (a : ElementaryLieGroup m n r F →+ ElementaryLieGroup m' n' r' F')
    (ha : Continuous a) (hao : IsOpenMap a) (hs : Surjective a)
    {f : ElementaryLieGroup m' n' r' F' → ℂ}
    (hf : ∀ z b, ContDiff ℝ p (fun u ↦ f (a (elementaryCover u z b))))
    (z : Fin r' → ℤ) (b : F') : ContDiff ℝ p (fun v ↦ f (elementaryCover v z b)) := by
  obtain ⟨lift, hJ⟩ := ideleElementaryHom_cover_rightInverse a ha hao
  obtain ⟨u, hu⟩ := hs (elementaryCover 0 z b)
  obtain ⟨t, ht⟩ := elementaryCover_surjective u.2.2.1 u.2.2.2 u.1 u.2.1
  have hshift (v) : elementaryCover (lift v + (u.1,t)) u.2.2.1 u.2.2.2 = elementaryCover (lift v) 0 0 + u := by
    rw [← show elementaryCover (u.1, t) u.2.2.1 u.2.2.2 = u from ht]
    simp [elementaryCover, Pi.add_def, Pi.zero_def]
  have he (v) : a (elementaryCover (lift v + (u.1, t)) u.2.2.1 u.2.2.2) = elementaryCover v z b := by
    rw [hshift, map_add, hJ, hu]
    simp [elementaryCover, Pi.add_def, Pi.zero_def]
  simp_rw [← he]
  exact (hf u.2.2.1 u.2.2.2).comp (lift.contDiff.add contDiff_const)
end ElementaryDescent
/-- Compact support bounds every polynomially weighted partial on an elementary group.
The lift in the torus coordinates need not be compactly supported. -/
private theorem ideleElementarySchwartz_of_compactSupport {m n r : ℕ} {F : Type*}
    [AddCommGroup F] [TopologicalSpace F] [DiscreteTopology F] [Finite F]
    (f : ElementaryLieGroup m n r F → ℂ) (hc : HasCompactSupport f)
    (hf : ∀ a b, ContDiff ℝ (∞ : ℕ∞ω) (fun u ↦ f (elementaryCover u a b))) :
    f ∈ elementarySchwartzSubmodule m n r F := by
  classical
  refine ⟨hf, fun ⟨α, β, γ, δ⟩ ↦ ?_⟩
  let X := EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)
  let Index := (Fin r → ℤ) × F
  let q : X × Index → ElementaryLieGroup m n r F := fun p ↦ elementaryCover p.1 p.2.1 p.2.2
  have hqW : IsOpenQuotientMap (fun u : EuclideanSpace ℝ (Fin n) ↦ fun i ↦ (u i : AddCircle (1 : ℝ))) :=
    (IsOpenQuotientMap.piMap fun _ ↦ QuotientAddGroup.isOpenQuotientMap_mk).comp
      (PiLp.homeomorph 2 (fun _ : Fin n ↦ ℝ)).isOpenQuotientMap
  have hq : IsOpenQuotientMap q :=
    (Homeomorph.prodAssoc _ _ Index).isOpenQuotientMap.comp
      ((IsOpenQuotientMap.id.prodMap hqW).prodMap IsOpenQuotientMap.id)
  let P (u : X) (a : Fin r → ℤ) (b : F) :=
    ((∏ i, (u.1 i : ℂ) ^ α i) * (∏ i, (a i : ℂ) ^ δ i)) * elementaryPartial f β γ u a b
  have hP (a : Fin r → ℤ) (b : F) : Continuous (fun u : X ↦ P u a b) := by
    have hpartial := (elementaryPartial_descends f β γ a b (hf a b)).1.continuous
    exact ((continuous_finsetProd _ fun i _ ↦ ((Complex.continuous_ofReal.comp
      ((PiLp.continuous_apply 2 _ i).comp continuous_fst)).pow _)).mul continuous_const).mul hpartial
  let W (y : ElementaryLieGroup m n r F) := P (y.1,
    (elementaryCover_surjective y.2.2.1 y.2.2.2 y.1 y.2.1).choose) y.2.2.1 y.2.2.2
  have hW (u : X) (a : Fin r → ℤ) (b : F) : W (elementaryCover u a b) = P u a b := by
    apply congrArg (fun z : ℂ ↦ ((∏ i, (u.1 i : ℂ) ^ α i) * (∏ i, (a i : ℂ) ^ δ i)) * z)
    apply (elementaryPartial_descends f β γ a b (hf a b)).2
    exact (elementaryCover_surjective a b u.1 (fun i ↦ (u.2 i : AddCircle (1 : ℝ)))).choose_spec
  have hcont : Continuous W := hq.continuous_comp_iff.mp (continuous_prod_of_discrete_right.mpr
    fun d ↦ (hP d.1 d.2).congr (fun u ↦ (hW u d.1 d.2).symm))
  obtain ⟨R, hR⟩ := hc.exists_bound_of_continuousOn hcont.continuousOn
  apply lt_of_le_of_lt (b := (R.toNNReal : ℝ≥0∞)) _ ENNReal.coe_lt_top
  refine iSup_le fun u ↦ iSup_le fun a ↦ iSup_le fun b ↦ ENNReal.coe_le_coe.mpr ?_
  change ‖P u a b‖₊ ≤ R.toNNReal
  by_cases hx : elementaryCover u a b ∈ tsupport f
  · exact_mod_cast (show ‖P u a b‖ ≤ (R.toNNReal : ℝ) from
      (hW u a b) ▸ (hR _ hx).trans (Real.le_coe_toNNReal R))
  · have hcq : Continuous (fun v : X ↦ elementaryCover v a b) :=
      hq.continuous.comp (continuous_id.prodMk (continuous_const (y := (a,b))))
    have hu : u ∉ tsupport (fun v : X ↦ f (elementaryCover v a b)) :=
      fun h ↦ hx (tsupport_comp_subset_preimage f hcq h)
    have h0 (j : ℕ) : iteratedFDeriv ℝ j (fun v : X ↦ f (elementaryCover v a b)) u = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h ↦ hu (tsupport_iteratedFDeriv_subset j h))
    have hdirs (v : List X) : iteratedFDeriv ℝ v.length (fun x : X ↦ f (elementaryCover x a b)) u v.get = 0 := by
      rw [h0 v.length]
      rfl
    have hz : elementaryPartial f β γ u a b = 0 := hdirs _
    simp [P, hz]

section FixedQuotient
variable {H : Type*} [CommGroup H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
  [LocallyCompactSpace H]

/-- On any structural quotient to which a smooth function descends, its descent is smooth
at every order, even when the original finite-order witnesses use different kernels. -/
private theorem ideleBruhatSmooth_fixed_quotient {f : H → ℂ} (hf : IsBruhatSmooth f)
    (a : BruhatStructuralPair H) (e : ElementaryLCAPresentation a.quotient)
    {f₀ : a.quotient → ℂ} (h₀ : ∀ x : a.val.1, f₀ (QuotientGroup.mk x) = f x.val)
    (z : Fin e.latticeRank → ℤ) (t : e.finiteFactor) :
    ContDiff ℝ (∞ : ℕ∞ω) (fun v ↦ f₀ (e.equiv.symm (Multiplicative.ofAdd (elementaryCover v z t)))) := by
  apply contDiff_infty.mpr
  intro p
  obtain ⟨k, hk, _, hd⟩ := hf p
  let k₀ := OrderDual.ofDual a.val.2
  let b : BruhatStructuralPair H := ⟨(a.val.1, OrderDual.toDual (k₀ ⊓ k)), a.property.1, a.property.2.1,
    isBruhatGoodSubgroup_inf a.property.2.2.1 hk, inf_le_left.trans a.property.2.2.2⟩
  obtain ⟨g, hg, hgd⟩ := bruhatContDiff_descend_of_le hk hd b (show k₀ ⊓ k ≤ k from inf_le_right)
  let d := Classical.choice b.elementary
  let q : b.quotient →* a.quotient := QuotientGroup.map _ _ (MonoidHom.id a.val.1) (fun _ h ↦ h.1)
  have hq : IsOpenQuotientMap q := QuotientGroup.isOpenQuotientMap_mk.of_comp_iff.mp
    (show IsOpenQuotientMap (QuotientGroup.mk : a.val.1 → a.quotient) from QuotientGroup.isOpenQuotientMap_mk)
  let A := AddMonoidHom.toMultiplicative.symm
    (e.equiv.toMonoidHom.comp (q.comp d.equiv.symm.toMonoidHom))
  have hc : Continuous A := e.equiv.continuous.comp (hq.continuous.comp d.equiv.symm.continuous)
  have ho : IsOpenMap A := e.equiv.toHomeomorph.isOpenMap.comp
    (hq.isOpenMap.comp d.equiv.symm.toHomeomorph.isOpenMap)
  have hsur : Surjective A := e.equiv.surjective.comp (hq.surjective.comp d.equiv.symm.surjective)
  let F := fun v ↦ f₀ (e.equiv.symm (Multiplicative.ofAdd v))
  apply ideleContDiff_of_comp_elementaryHom A hc ho hsur (f := F) _ z t
  intro z' t'
  have hdesc (v : b.quotient) : f₀ (q v) = g v := by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective v
    exact (h₀ x).trans (hg x).symm
  have heq (v) : F (A v) = g (d.equiv.symm (Multiplicative.ofAdd v)) := by
    change f₀ (e.equiv.symm (e.equiv _)) = _
    rw [e.equiv.symm_apply_apply]
    exact hdesc _
  simp_rw [heq]
  exact hgd d z' t'
/-- Every smooth compactly supported function is the realization of an elementary Schwartz stage. -/
private theorem ideleBruhatCompactSupport_mem_schwartz {f : H → ℂ} (hf : f ∈ bruhatCompactSupportSubmodule H) :
    f ∈ schwartzBruhatSubmodule H := by
  classical
  have h := (mem_bruhatSmoothSubmodule_iff f).mp hf.1
  obtain ⟨k, hk, _, hd⟩ := h 0
  have hkC : IsCompact (k : Set H) := (lcaDualAnnihilator_annihilator k hk.1) ▸
    isCompact_lcaDualAnnihilator (lcaAnnihilator k) hk.2.1
  obtain ⟨L, hL⟩ := exists_openCompactlyGeneratedSubgroup_contains (hf.2.union hkC)
  let a : BruhatStructuralPair H := ⟨(L.val, OrderDual.toDual k), L.property.1, L.property.2, hk,
    fun _ hx ↦ hL (Or.inr hx)⟩
  let e := Classical.choice a.elementary
  obtain ⟨f₀, h₀, _⟩ := hd a rfl
  let φ := fun y ↦ f₀ (e.equiv.symm (Multiplicative.ofAdd y))
  let q : a.val.1 → ElementaryLieGroup e.realDim e.torusDim e.latticeRank e.finiteFactor :=
    fun x ↦ (e.equiv (QuotientGroup.mk x)).toAdd
  have hq : Continuous q := continuous_toAdd.comp (e.equiv.continuous.comp QuotientGroup.continuous_mk)
  have hs : Surjective q := fun y ↦ (e.equiv.surjective.comp QuotientGroup.mk_surjective) (Multiplicative.ofAdd y)
  have he (x : a.val.1) : φ (q x) = f x.val := by
    change f₀ (e.equiv.symm (e.equiv _)) = _
    rw [e.equiv.symm_apply_apply, h₀]
  have hc : HasCompactSupport φ := by
    have hc' := (L.val.isClosed_of_isOpen L.property.1).isClosedEmbedding_subtypeVal.isCompact_preimage hf.2
    apply HasCompactSupport.intro (hc'.image hq)
    intro y hy
    obtain ⟨x, rfl⟩ := hs y
    exact (he x).trans (image_eq_zero_of_notMem_tsupport fun hx ↦ hy ⟨x, hx, rfl⟩)
  let s : SchwartzBruhatStage e := ⟨φ, ideleElementarySchwartz_of_compactSupport φ hc
    (ideleBruhatSmooth_fixed_quotient h a e h₀)⟩
  refine (mem_schwartzBruhatSubmodule_iff f).mpr ⟨a, e, s, funext fun x ↦ ?_⟩
  rw [schwartzBruhatStageRealization_apply]
  split_ifs with hx
  · exact he ⟨x, hx⟩
  · exact (image_eq_zero_of_notMem_tsupport fun ht ↦ hx (hL (Or.inl ht))).symm
end FixedQuotient

end

/-- Paper: Proposition 6.2.1.1, p. 286. The orbit sum of an idelic test is a
Bruhat test with compact support on the quotient. -/
theorem sIdeleTest_periodization_mem (h : D) :
    (fun q : J ↦ ∑' γ : Γ, h.val (sUnitEmbedding F S γ * q.out)) ∈
      bruhatCompactSupportSubmodule J := by
  let Δ := sProjectedDiagonal F S
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let : DiscreteTopology Δ := discreteTopology_sProjectedDiagonal
  let : (Measure.count : Measure Δ).IsHaarMeasure := count_isHaarMeasure_of_discreteTopology
  let : (Measure.count : Measure Δ).Regular := count_regular_of_discreteTopology
  let : Countable F := Countable.of_moduleFinite (R := ℚ)
  let : Countable Γ := Units.val_injective.countable
  let : Countable Δ := Countable.of_equiv Γ (sUnitDiagonalEquiv F S)
  let f : SchwartzBruhat G := ⟨h.val, ideleBruhatCompactSupport_mem_schwartz h.property⟩
  let g := schwartzBruhatCosetIntegral Δ Measure.count isClosed_sProjectedDiagonal f
  have hg (q : J) : g q = ∑' γ : Γ, h.val (sUnitEmbedding F S γ * q.out) := by
    calc
      g q = g (classOf q.out) := congrArg (fun t : J ↦ g t) (QuotientGroup.out_eq' q).symm
      _ = _ := ?_
    dsimp only [g]
    rw [schwartzBruhatCosetIntegral_mk]
    rw [integral_countable ((lcaCosetIntegral_mem_schwartzBruhat Δ Measure.count
      isClosed_sProjectedDiagonal f).1 q.out)]
    simp only [count_real_singleton, one_smul]
    rw [← (sUnitDiagonalEquiv F S).tsum_eq]
    exact tsum_congr fun u ↦ congrArg h.val (mul_comm _ _)
  refine ⟨?_, ?_⟩
  · rw [← funext hg]
    exact (mem_bruhatSmoothSubmodule_iff _).mpr (schwartzBruhat_isBruhatSmooth g)
  · refine HasCompactSupport.intro (h.property.2.image QuotientGroup.continuous_mk) fun q hq ↦ ?_
    calc
      _ = ∑' _ : Γ, (0 : ℂ) := tsum_congr fun u ↦ ?_
      _ = 0 := tsum_zero
    apply image_eq_zero_of_notMem_tsupport
    intro hu
    apply hq
    refine ⟨_, hu, ?_⟩
    have hu₀ : classOf (sUnitEmbedding F S u) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr ((sUnitDiagonalEquiv F S) u).property
    rw [QuotientGroup.mk_mul, hu₀, one_mul]
    exact QuotientGroup.out_eq' q

/-- Paper: §6.2.1, p. 285. Periodization on the idelic quotient is linear in the test. -/
theorem sIdeleTest_periodization_isLinear :
    IsLinearMap ℂ (fun h : D ↦ (⟨_, sIdeleTest_periodization_mem F S h⟩ : BruhatCompactSupport J)) := by
  refine ⟨fun f g ↦ Subtype.ext (funext fun q ↦ ?_), fun c f ↦ Subtype.ext (funext fun q ↦ ?_)⟩
  · exact (sIdeleTest_orbit_summable F S f q.out).tsum_add
      (sIdeleTest_orbit_summable F S g q.out)
  · exact tsum_mul_left

/-- Paper: §6.2.1, p. 285. Periodization sums a compactly supported idelic test over
the S-unit orbit of a representative of each class. -/
def sIdeleTestPeriodization : D →ₗ[ℂ] BruhatCompactSupport J :=
  IsLinearMap.mk' _ (sIdeleTest_periodization_isLinear F S)

/-- Paper: §6.2.1, p. 285. The orbit sum converges to the periodized value for every
representative of the class. -/
theorem sIdeleTestPeriodization_hasSum (h : D) (x : G) :
    HasSum (fun γ : Γ ↦ h.val (sUnitEmbedding F S γ * x))
      ((sIdeleTestPeriodization F S h).val (classOf x)) := by
  have hx : classOf (classOf x).out = classOf x := QuotientGroup.out_eq' _
  have he := sIdeleTest_orbit_factors F S h hx
  dsimp only at he
  change HasSum (fun γ : Γ ↦ h.val (sUnitEmbedding F S γ * x))
    (∑' γ : Γ, h.val (sUnitEmbedding F S γ * (classOf x).out))
  exact he.symm ▸ (sIdeleTest_orbit_summable F S h x).hasSum

local notation "testDifferences(" A ")" =>
  (⨆ γ ∈ A, LinearMap.range (LinearMap.id -
    sIdeleTestTranslate F S (sUnitEmbedding F S γ)))

/-- Bruhat differentiability of a fixed order is preserved by products. -/
private theorem ideleBruhatContDiff_mul {A : Type*} [CommGroup A] [TopologicalSpace A]
    [IsTopologicalGroup A] [T2Space A] [LocallyCompactSpace A] {p : ℕ} {f g : A → ℂ}
    (hf : IsBruhatContDiff p f) (hg : IsBruhatContDiff p g) :
    IsBruhatContDiff p (f * g) := by
  obtain ⟨k, hk, hfk, hfd⟩ := hf
  obtain ⟨l, hl, hgl, hgd⟩ := hg
  refine ⟨k ⊓ l, isBruhatGoodSubgroup_inf hk hl, ?_, ?_⟩
  · intro h x
    exact congrArg₂ (· * ·) (hfk ⟨h, h.property.1⟩ x) (hgl ⟨h, h.property.2⟩ x)
  · intro a ha
    obtain ⟨f₀, hf₀, hfSmooth⟩ := bruhatContDiff_descend_of_le hk hfd a (ha ▸ inf_le_left)
    obtain ⟨g₀, hg₀, hgSmooth⟩ := bruhatContDiff_descend_of_le hl hgd a (ha ▸ inf_le_right)
    exact ⟨f₀ * g₀, fun x ↦ congrArg₂ (· * ·) (hf₀ x) (hg₀ x),
      fun e z d ↦ (hfSmooth e z d).mul (hgSmooth e z d)⟩

/-- Products of compactly supported idelic tests are again tests. -/
private theorem sIdeleTest_mul_mem (f g : D) :
    f.val * g.val ∈ bruhatCompactSupportSubmodule G := by
  refine ⟨(mem_bruhatSmoothSubmodule_iff _).mpr fun p ↦ ?_, f.property.2.mul_right⟩
  exact ideleBruhatContDiff_mul ((mem_bruhatSmoothSubmodule_iff _).mp f.property.1 p)
    ((mem_bruhatSmoothSubmodule_iff _).mp g.property.1 p)

private def sIdeleTest_eval (x : G) : D →ₗ[ℂ] ℂ where
  toFun f := f.val x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- There is a nonnegative test with real part at least one on any given compact set. -/
private theorem sIdeleTest_exists_majorant (K : Set G) (hK : IsCompact K) :
    ∃ a : D, (∀ x, a.val x = ((a.val x).re : ℂ) ∧ 0 ≤ (a.val x).re) ∧
      ∀ x ∈ K, 1 ≤ (a.val x).re := by
  classical
  have hbump (x : G) : ∃ b : SchwartzBruhat G,
      HasCompactSupport b.val ∧ b.val =ᶠ[𝓝 x] 1 := by
    obtain ⟨b, hb, -, hlocal⟩ := schwartzBruhat_exists_local_unit (x := x) isOpen_univ (mem_univ x)
    exact ⟨b, hb, hlocal⟩
  choose b hb hlocal using hbump
  have hsq : ContDiff ℝ (∞ : ℕ∞ω) (fun z : ℂ ↦ (Complex.normSq z : ℂ)) := by
    simp only [Complex.normSq_apply]
    exact Complex.ofRealCLM.contDiff.comp
      ((Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
        (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff))
  choose c hc using fun x ↦ compact_schwartzBruhat_comp (hb x) hsq (by simp)
  let a (x : G) : D := ⟨(c x).val,
    (mem_bruhatSmoothSubmodule_iff _).mpr (schwartzBruhat_isBruhatSmooth (c x)),
    (hc x).symm ▸ (hb x).comp_left (by simp)⟩
  have ha (x y : G) : (a x).val y = (Complex.normSq (b x y) : ℂ) :=
    congrFun (hc x) y
  let U (x : G) := interior {y | b x y = 1}
  have hU (x : G) : x ∈ U x := mem_interior_iff_mem_nhds.mpr (hlocal x)
  obtain ⟨I, hI⟩ := hK.elim_finite_subcover U (fun _ ↦ isOpen_interior)
    (fun x _ ↦ mem_iUnion.mpr ⟨x, hU x⟩)
  have hsum (y : G) : (∑ x ∈ I, a x : D).val y = ↑(∑ x ∈ I, Complex.normSq (b x y)) := by
    change sIdeleTest_eval F S y (∑ x ∈ I, a x) = _
    rw [map_sum]
    change (∑ x ∈ I, (a x).val y) = _
    simp only [ha, Complex.ofReal_sum]
  refine ⟨∑ x ∈ I, a x, fun y ↦ ?_, fun y hy ↦ ?_⟩
  · rw [hsum, Complex.ofReal_re]
    exact ⟨rfl, Finset.sum_nonneg fun x _ ↦ Complex.normSq_nonneg _⟩
  · obtain ⟨x, hx⟩ := mem_iUnion.mp (hI hy)
    obtain ⟨hxI, hxy⟩ := mem_iUnion.mp hx
    have hby : b x y = 1 := interior_subset hxy
    rw [hsum, Complex.ofReal_re]
    simpa only [hby, Complex.normSq_one] using
      Finset.single_le_sum (fun i _ ↦ Complex.normSq_nonneg (b i y)) hxI

/-- A smooth reciprocal on the real half-line starting at one, extended at zero. -/
theorem exists_smoothRe_reciprocal :
    ∃ r : ℂ → ℂ, ContDiff ℝ (∞ : ℕ∞ω) r ∧ r 0 = 0 ∧
      ∀ z, 1 ≤ z.re → r z = ((z.re)⁻¹ : ℝ) := by
  let a (z : ℂ) := Real.smoothTransition (2 * z.re - 1)
  let b (z : ℂ) := (1 - a z) + a z * z.re
  have ha : ContDiff ℝ (∞ : ℕ∞ω) a := by
    exact Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul Complex.reCLM.contDiff).sub contDiff_const)
  have hb (z : ℂ) : 0 < b z := by
    by_cases hz : z.re ≤ 1 / 2
    · have h : a z = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
      simp [b, h]
    · by_cases he : a z = 1
      · simp [b, he]
        linarith
      · have hlt : a z < 1 := lt_of_le_of_ne (Real.smoothTransition.le_one _) he
        exact add_pos_of_pos_of_nonneg (sub_pos.mpr hlt)
          (mul_nonneg (Real.smoothTransition.nonneg _) (by linarith))
  refine ⟨fun z ↦ (↑(a z / b z) : ℂ), Complex.ofRealCLM.contDiff.comp (ha.div ?_ fun z ↦ (hb z).ne'),
    ?_, ?_⟩
  · exact (contDiff_const.sub ha).add (ha.mul Complex.reCLM.contDiff)
  · simp [a, Real.smoothTransition.zero_of_nonpos (show (2 : ℝ) * (0 : ℂ).re - 1 ≤ 0 by norm_num)]
  · intro z hz
    have he : a z = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    simp [b, he, one_div]

open scoped Pointwise in
/-- Only finitely many translates of one compact set can meet another. -/
theorem sUnitEmbedding_exists_finite_translates (K L : Set G)
    (hK : IsCompact K) (hL : IsCompact L) :
    ∃ A : Finset Γ, ∀ γ (x : G), x ∈ K → sUnitEmbedding F S γ * x ∈ L → γ ∈ A := by
  classical
  have hfin := sUnitEmbedding_finite_preimage F S (L * K⁻¹) (hL.mul hK.inv)
  refine ⟨hfin.toFinset, fun γ x hx hγ ↦ hfin.mem_toFinset.mpr ?_⟩
  exact ⟨sUnitEmbedding F S γ * x, hγ, x⁻¹, by simpa only [mem_inv, inv_inv] using hx,
    mul_inv_cancel_right _ _⟩

/-- Paper: Theorem 6.2.1.2, p. 289. Given a compact set of idelic lifts, there is a
compactly supported test whose periodization equals one on their quotient classes. -/
theorem sIdeleTest_exists_cutoff (K : Set G) (hK : IsCompact K) :
    ∃ b : D, ∀ x ∈ K, (sIdeleTestPeriodization F S b).val (classOf x) = 1 := by
  classical
  obtain ⟨a, ha, haK⟩ := sIdeleTest_exists_majorant F S K hK
  let L := tsupport a.val
  have hL : IsCompact L := a.property.2
  obtain ⟨A, hA⟩ := sUnitEmbedding_exists_finite_translates F S L L hL hL
  let t : D := ∑ γ ∈ A, sIdeleTestTranslate F S (sUnitEmbedding F S γ)⁻¹ a
  have ht (x : G) (hx : x ∈ L) :
      t.val x = (sIdeleTestPeriodization F S a).val (classOf x) := by
    have hs : HasSum (fun γ : Γ ↦ a.val (sUnitEmbedding F S γ * x))
        (∑ γ ∈ A, a.val (sUnitEmbedding F S γ * x)) :=
      hasSum_sum_of_ne_finset_zero fun γ hγ ↦
        image_eq_zero_of_notMem_tsupport (fun hy ↦ hγ (hA γ x hx hy))
    refine Eq.trans ?_ (hs.unique (sIdeleTestPeriodization_hasSum F S a x))
    change sIdeleTest_eval F S x (∑ γ ∈ A, sIdeleTestTranslate F S (sUnitEmbedding F S γ)⁻¹ a) = _
    rw [map_sum]
    change (∑ γ ∈ A, (sIdeleTestTranslate F S (sUnitEmbedding F S γ)⁻¹ a).val x) = _
    exact Finset.sum_congr rfl fun γ _ ↦ by rw [sIdeleTestTranslate_apply, inv_inv]
  obtain ⟨r, hr, hr₀, hr₁⟩ := exists_smoothRe_reciprocal
  obtain ⟨u, hu⟩ := compact_schwartzBruhat_comp (f := ⟨t.val,
    ideleBruhatCompactSupport_mem_schwartz t.property⟩) t.property.2 hr hr₀
  let v : D := ⟨u.val, (mem_bruhatSmoothSubmodule_iff _).mpr (schwartzBruhat_isBruhatSmooth u),
    hu.symm ▸ t.property.2.comp_left hr₀⟩
  refine ⟨⟨a.val * v.val, sIdeleTest_mul_mem F S a v⟩, fun x hx ↦ ?_⟩
  let s (y : G) : ℂ := (sIdeleTestPeriodization F S a).val (classOf y)
  have hs := sIdeleTestPeriodization_hasSum F S a x
  have hre : HasSum (fun γ : Γ ↦ (a.val (sUnitEmbedding F S γ * x)).re) (s x).re :=
    (Complex.reCLM.hasSum hs)
  have hs₁ : 1 ≤ (s x).re := by
    refine (haK x hx).trans ?_
    rw [← hre.tsum_eq]
    simpa only [map_one, one_mul] using
      hre.summable.le_tsum (1 : Γ) (fun γ _ ↦ (ha _).2)
  have hsReal : ((s x).re : ℂ) = s x := by
    have hrSum := Complex.ofRealCLM.hasSum hre
    exact (hrSum.congr_fun (g := fun γ : Γ ↦ a.val (sUnitEmbedding F S γ * x))
      (fun γ ↦ (ha (sUnitEmbedding F S γ * x)).1)).unique hs
  have hinv (γ : Γ) : s (sUnitEmbedding F S γ * x) = s x := by
    have hc : classOf (sUnitEmbedding F S γ) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr ((sUnitDiagonalEquiv F S) γ).property
    simp only [s, QuotientGroup.mk_mul, hc, one_mul]
  have hprod (γ : Γ) :
      (a.val * v.val) (sUnitEmbedding F S γ * x) =
        a.val (sUnitEmbedding F S γ * x) * (s x)⁻¹ := by
    let y := sUnitEmbedding F S γ * x
    change a.val y * u.val y = a.val y * (s x)⁻¹
    by_cases hy : y ∈ L
    · rw [congrFun hu y, Function.comp_apply, ht y hy]
      change a.val y * r (s y) = _
      rw [hinv γ, hr₁ _ hs₁, Complex.ofReal_inv, hsReal]
    · rw [image_eq_zero_of_notMem_tsupport hy, zero_mul, zero_mul]
  have hsum := (hs.mul_right (s x)⁻¹).congr_fun hprod
  have hne : s x ≠ 0 := fun h ↦ by simp only [h, Complex.zero_re] at hs₁; norm_num at hs₁
  exact (sIdeleTestPeriodization_hasSum F S _ x).unique ((mul_inv_cancel₀ hne) ▸ hsum)

private theorem sIdeleTestTranslate_mul (u v : G) (f : D) :
    sIdeleTestTranslate F S (u * v) f =
      sIdeleTestTranslate F S u (sIdeleTestTranslate F S v f) := by
  apply Subtype.ext
  funext x
  simp only [sIdeleTestTranslate_apply, mul_inv_rev, mul_assoc]

/-- Paper: Proposition 6.2.1.1, p. 286. The difference for any S-unit belongs to the
sum of the difference ranges for a finite generating set. -/
theorem sIdeleTest_sub_translate_mem (A : Finset Γ)
    (hA : Subgroup.closure (A : Set Γ) = ⊤) (γ : Γ) (f : D) :
    f - sIdeleTestTranslate F S (sUnitEmbedding F S γ) f ∈ testDifferences(A) := by
  have hγ : γ ∈ Subgroup.closure (A : Set Γ) := hA.symm ▸ Subgroup.mem_top γ
  revert f
  induction hγ using Subgroup.closure_induction with
  | mem a ha =>
      intro f
      exact Submodule.mem_iSup_of_mem a (Submodule.mem_iSup_of_mem ha ⟨f, rfl⟩)
  | one =>
      intro f
      have he : sIdeleTestTranslate F S (1 : G) f = f := Subtype.ext (funext fun x ↦ by
        rw [sIdeleTestTranslate_apply, inv_one, one_mul])
      rw [map_one, he, sub_self]
      exact (testDifferences(A)).zero_mem
  | mul a b _ _ ha hb =>
      intro f
      rw [map_mul, sIdeleTestTranslate_mul, ← sub_add_sub_cancel f
        (sIdeleTestTranslate F S (sUnitEmbedding F S b) f)]
      exact (testDifferences(A)).add_mem (hb f) (ha _)
  | inv a _ ha =>
      intro f
      have he : sIdeleTestTranslate F S (sUnitEmbedding F S a)
          (sIdeleTestTranslate F S (sUnitEmbedding F S a⁻¹) f) = f := by
        rw [← sIdeleTestTranslate_mul, ← map_mul, mul_inv_cancel, map_one]
        exact Subtype.ext (funext fun x ↦ by rw [sIdeleTestTranslate_apply, inv_one, one_mul])
      simpa only [he, neg_sub] using
        (testDifferences(A)).neg_mem (ha (sIdeleTestTranslate F S (sUnitEmbedding F S a⁻¹) f))

/-- Paper: Proposition 6.2.1.1, p. 286. For any finite generating set of the S-units,
the sum of its difference ranges is the entire kernel on idelic tests. -/
theorem sIdeleTestPeriodization_ker (A : Finset Γ) (hA : Subgroup.closure (A : Set Γ) = ⊤) :
    (sIdeleTestPeriodization F S).ker = testDifferences(A) := by
  classical
  apply le_antisymm
  · intro f hf
    let K := tsupport f.val
    obtain ⟨b, hb⟩ := sIdeleTest_exists_cutoff F S K f.property.2
    let L := tsupport b.val
    obtain ⟨B, hB⟩ := sUnitEmbedding_exists_finite_translates F S L K b.property.2 f.property.2
    let c (γ : Γ) : D := ⟨b.val * (sIdeleTestTranslate F S (sUnitEmbedding F S γ)⁻¹ f).val,
      sIdeleTest_mul_mem F S b (sIdeleTestTranslate F S (sUnitEmbedding F S γ)⁻¹ f)⟩
    have hc (γ : Γ) (x : G) : (c γ).val x = b.val x * f.val (sUnitEmbedding F S γ * x) := by
      change b.val x * (sIdeleTestTranslate F S (sUnitEmbedding F S γ)⁻¹ f).val x = _
      rw [sIdeleTestTranslate_apply, inv_inv]
    have hz (x : G) : ∑ γ ∈ B, (c γ).val x = 0 := by
      simp_rw [hc, ← Finset.mul_sum]
      by_cases hx : x ∈ L
      · have hs : HasSum (fun γ : Γ ↦ f.val (sUnitEmbedding F S γ * x))
            (∑ γ ∈ B, f.val (sUnitEmbedding F S γ * x)) :=
          hasSum_sum_of_ne_finset_zero fun γ hγ ↦
            image_eq_zero_of_notMem_tsupport (fun hy ↦ hγ (hB γ x hx hy))
        have he := hs.unique (sIdeleTestPeriodization_hasSum F S f x)
        have hf' := congrArg (fun g : BruhatCompactSupport J ↦ g.val (classOf x))
          (LinearMap.mem_ker.mp hf)
        rw [he, hf']
        exact mul_zero _
      · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
    have he (x : G) : ∑ γ ∈ B, (sIdeleTestTranslate F S (sUnitEmbedding F S γ) (c γ)).val x = f.val x := by
      have hval (γ : Γ) : (sIdeleTestTranslate F S (sUnitEmbedding F S γ) (c γ)).val x =
          b.val (sUnitEmbedding F S γ⁻¹ * x) * f.val x := by
        rw [sIdeleTestTranslate_apply, hc, mul_inv_cancel_left, map_inv]
      simp_rw [hval, ← Finset.sum_mul]
      by_cases hx : x ∈ K
      · have hs : HasSum (fun γ : Γ ↦ b.val (sUnitEmbedding F S γ⁻¹ * x))
            (∑ γ ∈ B, b.val (sUnitEmbedding F S γ⁻¹ * x)) :=
          hasSum_sum_of_ne_finset_zero fun γ hγ ↦
            image_eq_zero_of_notMem_tsupport (fun hy ↦ hγ
              (hB γ (sUnitEmbedding F S γ⁻¹ * x) hy
                (by rw [map_inv, mul_inv_cancel_left]; exact hx)))
        have hsum := (Equiv.inv Γ).hasSum_iff.mpr (sIdeleTestPeriodization_hasSum F S b x)
        rw [hs.unique hsum, hb x hx, one_mul]
      · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]
    have hdecomp : f = -(∑ γ ∈ B, (c γ - sIdeleTestTranslate F S (sUnitEmbedding F S γ) (c γ))) := by
      apply Subtype.ext
      funext x
      change f.val x = sIdeleTest_eval F S x
        (-(∑ γ ∈ B, (c γ - sIdeleTestTranslate F S (sUnitEmbedding F S γ) (c γ))))
      rw [map_neg, map_sum]
      change f.val x = -(∑ γ ∈ B, ((c γ).val x -
        (sIdeleTestTranslate F S (sUnitEmbedding F S γ) (c γ)).val x))
      rw [Finset.sum_sub_distrib, hz x, he x, zero_sub, neg_neg]
    rw [hdecomp]
    exact (testDifferences(A)).neg_mem ((testDifferences(A)).sum_mem fun γ _ ↦
      sIdeleTest_sub_translate_mem F S A hA γ (c γ))
  · refine iSup_le fun γ ↦ iSup_le fun _ ↦ ?_
    rintro g ⟨f, rfl⟩
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, map_sub, sub_eq_zero]
    apply Subtype.ext
    funext q
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    have hs := (Equiv.mulLeft γ⁻¹).hasSum_iff.mpr (sIdeleTestPeriodization_hasSum F S f x)
    have he (ξ : Γ) : f.val (sUnitEmbedding F S (γ⁻¹ * ξ) * x) =
        (sIdeleTestTranslate F S (sUnitEmbedding F S γ) f).val (sUnitEmbedding F S ξ * x) := by
      rw [sIdeleTestTranslate_apply, map_mul, map_inv, mul_assoc]
    exact (hs.congr_fun fun ξ ↦ (he ξ).symm).unique (sIdeleTestPeriodization_hasSum F S _ x)

section TestPeriodizationContinuity

/-- Stagewise continuity suffices for a complex linear functional on Bruhat tests. -/
private theorem continuous_bruhatTest_functional {H : Type*} [CommGroup H] [TopologicalSpace H]
    [IsTopologicalGroup H] [T2Space H] [LocallyCompactSpace H]
    (L : BruhatCompactSupport H →ₗ[ℂ] ℂ)
    (hL : ∀ (a : BruhatStructuralPair H) (e : ElementaryLCAPresentation a.quotient) (C : TopologicalSpace.Compacts H),
      Continuous (L ∘ bruhatCompactSupportStageInclusion a e C)) : Continuous L := by
  let Tests := {p : Seminorm ℂ (bruhatCompactSupportSubmodule H) //
    ∀ (a : BruhatStructuralPair H) (e : ElementaryLCAPresentation a.quotient) (C : TopologicalSpace.Compacts H),
      Continuous (p ∘ bruhatCompactSupportStageInclusion a e C)}
  let p : Tests := ⟨(normSeminorm ℂ ℂ).comp L, fun a e C ↦ (hL a e C).norm⟩
  have gen := withGeneratingSeminorms_spec _ (Subtype.val : Tests → _)
  exact (norm_withSeminorms ℂ ℂ).continuous_of_continuous_comp L
    fun _ ↦ gen.continuous_seminorm p

/-- A linear functional that sums evaluations over a locally finite family is continuous. -/
private theorem continuous_bruhatTest_orbit {H ι : Type*} [CommGroup H] [TopologicalSpace H]
    [IsTopologicalGroup H] [T2Space H] [LocallyCompactSpace H]
    (L : BruhatCompactSupport H →ₗ[ℂ] ℂ) (r : ι → H)
    (hL : ∀ f, HasSum (fun i ↦ f.val (r i)) (L f))
    (hfin : ∀ C : TopologicalSpace.Compacts H, ∃ B : Finset ι, ∀ i, r i ∈ (C : Set H) → i ∈ B) :
    Continuous L := by
  apply continuous_bruhatTest_functional
  intro a e C
  obtain ⟨B, hB⟩ := hfin C
  let j := bruhatCompactSupportStageInclusion a e C
  have he (f : bruhatCompactSupportStage a e C) :
      L (j f) = ∑ i ∈ B, schwartzBruhatStageRealization a e f.val (r i) := by
    have hsupp : tsupport (j f).val ⊆ (C : Set H) :=
      (mem_bruhatCompactSupportStage_iff a e C f.val).mp f.property
    have hz : ∀ i ∉ B, (j f).val (r i) = 0 := fun i hi ↦
      image_eq_zero_of_notMem_tsupport fun hx ↦ hi (hB i (hsupp hx))
    exact (hL (j f)).unique (hasSum_sum_of_ne_finset_zero hz)
  exact (continuous_finsetSum B fun i _ ↦
    (continuous_schwartzBruhatStage_eval a e (r i)).comp continuous_subtype_val).congr
      (fun f ↦ (he f).symm)

/-- At a fixed class, the periodization is a continuous linear functional on tests. -/
private theorem continuous_sIdeleTestPeriodization_eval (x : G) :
    Continuous (fun h : D ↦ (sIdeleTestPeriodization F S h).val (classOf x)) := by
  let P := sIdeleTestPeriodization F S
  let e (f : BruhatCompactSupport J) := f.val (classOf x)
  let L : D →ₗ[ℂ] ℂ :=
    { toFun := fun h ↦ e (P h)
      map_add' := fun h k ↦ congrArg e (map_add P h k)
      map_smul' := fun c h ↦ congrArg e (map_smul P c h) }
  change Continuous L
  refine continuous_bruhatTest_orbit L (fun γ : Γ ↦ sUnitEmbedding F S γ * x)
    (fun h ↦ sIdeleTestPeriodization_hasSum F S h x) fun C ↦ ?_
  obtain ⟨B, hB⟩ := sUnitEmbedding_exists_finite_translates F S {x} C
    isCompact_singleton C.isCompact
  exact ⟨B, fun γ hγ ↦ hB γ x rfl hγ⟩

end TestPeriodizationContinuity

/-- Paper: Proposition 6.2.1.1, p. 286. The algebraic sum of the generator difference
ranges is closed in the Bruhat test-function topology on the ideles. -/
theorem isClosed_sIdeleTest_differenceSum (A : Finset Γ) (hA : Subgroup.closure (A : Set Γ) = ⊤) :
    IsClosed ((testDifferences(A) : Submodule ℂ D) : Set D) := by
  let T : G → Set D := fun x ↦ {h | (sIdeleTestPeriodization F S h).val (classOf x) = 0}
  have hT : IsClosed (⋂ x, T x) :=
    isClosed_iInter fun x ↦ isClosed_eq (continuous_sIdeleTestPeriodization_eval F S x) continuous_const
  have hset : (⋂ x, T x) = ((sIdeleTestPeriodization F S).ker : Set D) := by
    refine Set.ext fun h ↦ ?_
    constructor
    · intro hh
      apply LinearMap.mem_ker.mpr
      apply Subtype.ext
      funext q
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
      exact mem_iInter.mp hh x
    · intro hh
      refine mem_iInter.mpr fun x ↦ ?_
      exact congrArg (fun g : BruhatCompactSupport J ↦ g.val (classOf x)) (LinearMap.mem_ker.mp hh)
  have hker : IsClosed ((sIdeleTestPeriodization F S).ker : Set D) :=
    Eq.mp (congrArg IsClosed hset) hT
  exact Eq.mp (congrArg (fun W : Submodule ℂ D ↦ IsClosed (W : Set D))
    (sIdeleTestPeriodization_ker F S A hA)) hker

attribute [local instance] instMeasurableSpaceSAdeleRing in
/-- The units of the S-adeles carry the Borel measurable structure. -/
theorem sIdeleTest_borelSpace : BorelSpace G := by
  let (v : S) : ProperSpace (v.val.adicCompletion F) := properSpace_adicCompletion v.val
  let (w : InfinitePlace F) : SecondCountableTopology w.Completion :=
    (InfinitePlace.Completion.isometry_extensionEmbedding w).isEmbedding.secondCountableTopology
  exact sIdele_borelSpace F S

/-- A compactly supported Bruhat test on an LCA group is continuous. -/
theorem bruhatCompactSupport_continuous_value {H : Type*} [CommGroup H] [TopologicalSpace H]
    [IsTopologicalGroup H] [T2Space H] [LocallyCompactSpace H] (h : BruhatCompactSupport H) :
    Continuous h.val :=
  continuous_schwartzBruhat_apply (⟨h.val, ideleBruhatCompactSupport_mem_schwartz h.property⟩ :
    SchwartzBruhat H)

/-- Paper: Equation (6.2.1.1), p. 286. Integrating the translates of an additive
test against a compactly supported idelic test gives an additive Schwartz–Bruhat function. -/
theorem sLocalTestConvolution_mem (h : D) (f : Eₛ(S)) :
    (fun x ↦ ∫ y : G, h.val y * schwartzBruhatUnitTranslate y f x
      ∂sMultiplicativeTamagawaMeasure F S) ∈ schwartzBruhatSubmodule
        (Multiplicative (SAdeleRing F S)) := by
  let : MeasurableSpace (SAdeleRing F S) := instMeasurableSpaceSAdeleRing F S
  let μ := sMultiplicativeTamagawaMeasure F S
  let : BorelSpace G := sIdeleTest_borelSpace F S
  let : μ.IsHaarMeasure := sMultiplicativeTamagawaMeasure_isHaarMeasure
  let : T2Space (Eₛ(S)) := (sAdeleSchwartz_nuclear.{_, 0} F S).1
  let : PolynormableSpace ℂ (Eₛ(S)) := (sAdeleSchwartz_nuclear.{_, 0} F S).2.1
  let : LocallyConvexSpace ℝ (Eₛ(S)) := (PolynormableSpace.withSeminorms ℂ (Eₛ(S))).toLocallyConvexSpace
  let : ContinuousSMul ℝ (Eₛ(S)) := IsScalarTower.continuousSMul ℂ
  let : CompleteSpace (Eₛ(S)) := sAdeleSchwartz_complete F S
  let v (y : G) : Eₛ(S) := h.val y • schwartzBruhatUnitTranslate y f
  have hv : Continuous v := (bruhatCompactSupport_continuous_value h).smul
    (continuous_sAdeleSchwartz_unitTranslate.comp (continuous_id.prodMk (continuous_const (y := f))))
  let K := tsupport h.val
  have hK : IsCompact K := h.property.2
  let ν := μ.restrict K
  let : IsFiniteMeasure ν := ⟨by simpa [ν] using hK.measure_lt_top (μ := μ)⟩
  have hcs : HasCompactSupport v := by
    apply HasCompactSupport.intro hK
    intro y hy
    simp [v, image_eq_zero_of_notMem_tsupport hy]
  have hi (δ : StrongDual ℂ (Eₛ(S))) : Integrable (fun y ↦ δ (v y)) μ :=
    (δ.continuous.comp hv).integrable_of_hasCompactSupport (hcs.comp_left δ.map_zero)
  let C := closure (convexHull ℝ (insert 0 (v '' K)))
  have hC : IsCompact C :=
    ((hK.image hv).insert 0).totallyBounded.convexHull.closure.isCompact_of_isClosed isClosed_closure
  obtain ⟨u, -, hu⟩ := exists_hasPettisIntegral_mem_smul_of_isCompact_convex ν
    (fun δ ↦ (hi δ).integrableOn) hC (convex_convexHull ..).closure
    (subset_closure (subset_convexHull _ _ (mem_insert _ _)))
    ((ae_restrict_mem hK.measurableSet).mono fun y hy ↦
      subset_closure (subset_convexHull _ _ (mem_insert_of_mem _ ⟨y, hy, rfl⟩)))
  have he (x : Multiplicative (SAdeleRing F S)) :
      u x = ∫ y : G, h.val y * schwartzBruhatUnitTranslate y f x ∂μ := by
    let ev : Eₛ(S) →ₗ[ℂ] ℂ :=
      (LinearMap.proj x).comp (schwartzBruhatSubmodule (Multiplicative (SAdeleRing F S))).subtype
    have hev : Continuous ev := (norm_withSeminorms ℂ ℂ).continuous_of_continuous_comp ev
      fun _ ↦ schwartzBruhat_evalNorm_continuous x
    let δ : StrongDual ℂ (Eₛ(S)) := ⟨ev, hev⟩
    have hd := congrArg (fun z : PettisWeakCompletion (Eₛ(S)) ↦
      (show Module.Dual ℂ (StrongDual ℂ (Eₛ(S))) from z) δ) hu.2
    change u x = ∫ y in K, h.val y * schwartzBruhatUnitTranslate y f x ∂μ at hd
    exact hd.trans (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
      rw [image_eq_zero_of_notMem_tsupport hy, zero_mul])
  rw [show (fun x ↦ ∫ y : G, h.val y * schwartzBruhatUnitTranslate y f x ∂μ) = u.val from
    (funext he).symm]
  exact u.property

/-- Paper: Equation (6.2.1.1), p. 286. The integrated translation action π(h)f uses
multiplicative Haar measure on the ideles. -/
def sLocalTestConvolution (h : D) (f : Eₛ(S)) : Eₛ(S) :=
  ⟨_, sLocalTestConvolution_mem F S h f⟩

end RiemannMasullo
