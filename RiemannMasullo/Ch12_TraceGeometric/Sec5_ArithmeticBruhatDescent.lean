module

public import RiemannMasullo.AppD_SchwartzBruhat.Sec3b
public import RiemannMasullo.Ch06_LocalGlobal.Sec1

/-! # Descent of global Bruhat tests at arithmetic stages -/

public noncomputable section

open Filter Function IsDedekindDomain NumberField Set Topology
open scoped ClassGroup NNReal NumberField.AdeleRing

namespace RiemannMasullo

set_option quotPrecheck false

variable {F : Type*} [Field F] [NumberField F]

local notation "Vf" => HeightOneSpectrum (𝓞 F)
local notation "I𝔽" => IdeleGroup (𝓞 F) F
local notation "C𝔽" => IdeleClassGroup (𝓞 F) F

local instance instBruhatDescentIdeleClassTopologicalGroup : IsTopologicalGroup C𝔽 := by
  let : IsTopologicalGroup I𝔽 := (ideleGroup_topology F).2.2.1
  infer_instance

local instance instBruhatDescentIdeleClassT2 : T2Space C𝔽 := (ideleGroup_quotient.{_, 0} F).2.2.2.2.2.1
local instance instBruhatDescentIdeleClassLocallyCompact : LocallyCompactSpace C𝔽 := (ideleGroup_quotient.{_, 0} F).2.2.2.2.2.2.1

/-- Enlarging the set of places shrinks the outside integral unit subgroup. -/
private theorem outsideIntegralIdeleUnits_antitone :
    Antitone (outsideIntegralIdeleUnits F : Finset Vf → Subgroup I𝔽) := by
  intro S T hST g hg
  obtain ⟨hArch, hT, hInt⟩ := (mem_outsideIntegralIdeleUnits_iff g).mp hg
  refine (mem_outsideIntegralIdeleUnits_iff g).mpr ⟨hArch, fun v hv ↦ hT v (hST hv), ?_⟩
  intro v hv
  by_cases hvT : v ∈ T
  · have h₁ := hT v hvT
    have h₂ : (g⁻¹).val.2 v = 1 := by
      have h := congrArg (fun a : AdeleRing (𝓞 F) F ↦ a.2 v) (Units.inv_mul g)
      change (g⁻¹).val.2 v * g.val.2 v = 1 at h
      simpa only [h₁, mul_one] using h
    rw [h₁, h₂]
    exact ⟨one_mem _, one_mem _⟩
  · exact hInt v hvT

/-- Each identity neighborhood in the ideles contains all integral units outside a finite set. -/
private theorem exists_outsideIntegralIdeleUnits_subset_nhds_one {W : Set I𝔽}
    (hW : W ∈ 𝓝 (1 : I𝔽)) :
    ∃ S : Finset Vf, (outsideIntegralIdeleUnits F S : Set I𝔽) ⊆ W := by
  classical
  let : T2Space I𝔽 := (ideleGroup_topology F).1
  obtain ⟨O, hOW, hO, hOne⟩ := mem_nhds_iff.mp hW
  suffices ∃ S : Finset Vf, (outsideIntegralIdeleUnits F S : Set I𝔽) ⊆ O from
    this.imp fun _ hS ↦ hS.trans hOW
  by_contra hNone
  let B (S : Finset Vf) := (outsideIntegralIdeleUnits F S : Set I𝔽) ∩ Oᶜ
  have hDirected : Directed (· ⊇ ·) B := fun S T ↦
    ⟨S ∪ T, fun _ hx ↦ ⟨outsideIntegralIdeleUnits_antitone (F := F)
      Finset.subset_union_left hx.1, hx.2⟩, fun _ hx ↦
      ⟨outsideIntegralIdeleUnits_antitone (F := F) Finset.subset_union_right hx.1, hx.2⟩⟩
  have hNonempty (S : Finset Vf) : (B S).Nonempty := by
    obtain ⟨g, hg, hgO⟩ := Set.not_subset.mp (fun hs ↦ hNone ⟨S, hs⟩)
    exact ⟨g, hg, hgO⟩
  have hCompact (S : Finset Vf) : IsCompact (B S) :=
    (outsideIntegralIdeleUnits_isCompact (F := F) (S := S)).inter_right hO.isClosed_compl
  obtain ⟨g, hg⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed B
    hDirected hNonempty hCompact (fun S ↦ (hCompact S).isClosed)
  have hgB (S : Finset Vf) : g ∈ B S := mem_iInter.mp hg S
  have hgArch : g.val.1 = 1 := (mem_outsideIntegralIdeleUnits_iff g).mp (hgB ∅).1 |>.1
  have hgFin (v : Vf) : g.val.2 v = 1 :=
    (mem_outsideIntegralIdeleUnits_iff g).mp (hgB {v}).1 |>.2.1 v (Finset.mem_singleton_self v)
  have hgOne : g = 1 := Units.ext (Prod.ext hgArch (Subtype.ext (funext hgFin)))
  exact (hgB ∅).2 (hgOne ▸ hOne)

/-- Paper: Theorem 12.5.1.1, p. 520. Every global compact Bruhat test is fixed by the
outside integral units at all sufficiently large finite sets of places. -/
theorem eventually_globalBruhatTest_outsideIntegralIdeleUnits_invariant
    (φ : BruhatCompactSupport C𝔽) :
    ∀ᶠ S : Finset Vf in atTop, ∀ (a : outsideIntegralIdeleUnits F S) (x : C𝔽),
      φ.val (QuotientGroup.mk a.val * x) = φ.val x := by
  obtain ⟨k, hk, hFix, _⟩ := ((mem_bruhatSmoothSubmodule_iff _).mp φ.property.1) 0
  let A : OpenCompactlyGeneratedSubgroups (PontryaginDual C𝔽) := ⟨lcaAnnihilator (G := C𝔽) k, hk.2⟩
  let : LocallyCompactSpace A.val := A.property.1.isOpenEmbedding_subtypeVal.locallyCompactSpace
  obtain ⟨γ, _, _, hγ, _⟩ := lca_dualSubgroup_quotient (G := C𝔽) A
  have hKer : γ.toMonoidHom.ker = k := hγ.trans (lcaDualAnnihilator_annihilator (G := C𝔽) k hk.1)
  obtain ⟨N, hN, hPow⟩ := exists_nhds_one_of_isLocallyEuclidean (G := PontryaginDual A.val)
    ((isCompactlyGeneratedGroup_iff_dual_locallyEuclidean (G := A.val)).mp A.property.2)
  let j : I𝔽 →ₜ* C𝔽 := ⟨QuotientGroup.mk' _, continuous_quotient_mk'⟩
  let p := γ.comp j
  have hAt : ContinuousAt (p : I𝔽 → PontryaginDual A.val) 1 := p.continuous.continuousAt
  have hN' : N ∈ 𝓝 (p 1) := p.map_one.symm ▸ hN
  have hPre : p ⁻¹' N ∈ 𝓝 (1 : I𝔽) := hAt.preimage_mem_nhds hN'
  obtain ⟨T, hT⟩ := exists_outsideIntegralIdeleUnits_subset_nhds_one hPre
  filter_upwards [eventually_ge_atTop T] with S hTS a x
  have ha : (a : I𝔽) ∈ outsideIntegralIdeleUnits F T :=
    outsideIntegralIdeleUnits_antitone (F := F) hTS a.property
  have h₁ : p a.val = 1 := hPow _ fun n ↦ by
    rw [← map_pow]
    exact hT ((outsideIntegralIdeleUnits F T).pow_mem ha n)
  have hjγ : j a.val ∈ γ.toMonoidHom.ker := MonoidHom.mem_ker.mpr h₁
  have hj : j a.val ∈ k := hKer ▸ hjγ
  exact hFix ⟨j a.val, hj⟩ x


section Descent

variable {S : Finset (HeightOneSpectrum (𝓞 F))}

local notation "Jₛ" => SIdeleQuotient F S

private local instance : SecondCountableTopology C𝔽 := by
  let := idele_secondCountable F
  exact inferInstanceAs (SecondCountableTopology
    (IdeleGroup (𝓞 F) F ⧸ IdeleGroup.principalSubgroup (𝓞 F) F))

/-- The arithmetic map specified on integral representatives has kernel given by
classes of outside integral idelic units. -/
private theorem arithmeticQuotient_ker_iff_outsideIntegralIdeleUnits
    (hPic : Subsingleton (CommRing.Pic ((S : Set Vf).integer F)))
    (q : C𝔽 →ₜ* Jₛ)
    (hqrep : ∀ u : (integralAdelesOutside F S)ˣ,
      q (QuotientGroup.mk (integralIdeleInsertion F S u)) =
        QuotientGroup.mk (Units.map
          ((adeleProjection F S).comp (integralAdelesOutside F S).subtype).toMonoidHom u))
    (c : C𝔽) : q c = 1 ↔ ∃ v : outsideIntegralIdeleUnits F S, QuotientGroup.mk v.val = c := by
  let := hPic
  obtain ⟨e, he, _⟩ := sIdeleClassGroup_equiv_of_classNumberOne F S
  let A := integralAdelesOutside F S
  let i := integralIdeleInsertion F S
  let r := Units.map (adeleProjection F S).toMonoidHom
  let p := Units.map ((adeleProjection F S).comp A.subtype).toMonoidHom
  let d := Units.map (integralAdeleDiagonal F S).toMonoidHom
  have hqu (u : Aˣ) : q (QuotientGroup.mk (i u)) = QuotientGroup.mk (p u) := hqrep u
  have hrep (x : C𝔽) : ∃ u : Aˣ, QuotientGroup.mk (i u) = x := by
    obtain ⟨y, rfl⟩ := e.surjective x
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective y
    exact ⟨u, (he u).symm⟩
  constructor
  · intro hc
    obtain ⟨u, rfl⟩ := hrep c
    rw [hqu] at hc
    obtain ⟨v, hv, hpv⟩ := (QuotientGroup.eq_one_iff (p u)).mp hc
    let x := i u / i v
    have hx : x ∈ outsideIntegralIdeleUnits F S := by
      refine ⟨i.range.div_mem ⟨u, rfl⟩ ⟨v, rfl⟩, ?_⟩
      change r (i u / i v) = 1
      rw [map_div]
      change p u / p v = 1
      rw [hpv, div_self']
    have hprincipal : (QuotientGroup.mk (i v) : C𝔽) = 1 := by
      change v ∈ d.range at hv
      obtain ⟨v₀, rfl⟩ := hv
      exact (QuotientGroup.eq_one_iff _).mpr
        ⟨Units.map ((S : Set Vf).integer F).val.toRingHom.toMonoidHom v₀, Units.ext rfl⟩
    let Q := QuotientGroup.mk' (IdeleGroup.principalSubgroup (𝓞 F) F)
    refine ⟨⟨x, hx⟩, ?_⟩
    change Q (i v) = 1 at hprincipal
    change Q (i u / i v) = Q (i u)
    rw [map_div, hprincipal, div_one]
  · rintro ⟨v, rfl⟩
    obtain ⟨u, hu⟩ := v.property.1
    have hup : p u = 1 := by
      change r (i u) = 1
      rw [hu]
      exact v.property.2
    rw [← hu, hqu, hup]
    rfl

set_option maxHeartbeats 2000000 in
/-- At a class-number-one stage, an outside-unit-invariant global Bruhat test descends
to a continuous compactly supported function on the S-idele quotient. -/
theorem globalBruhatTest_descends_arithmeticQuotient
    (hPic : Subsingleton (CommRing.Pic ((S : Set Vf).integer F)))
    (q : C𝔽 →ₜ* Jₛ) (hq : IsOpenQuotientMap q)
    (hqrep : ∀ u : (integralAdelesOutside F S)ˣ,
      q (QuotientGroup.mk (integralIdeleInsertion F S u)) =
        QuotientGroup.mk (Units.map
          ((adeleProjection F S).comp (integralAdelesOutside F S).subtype).toMonoidHom u))
    (φ : BruhatCompactSupport C𝔽)
    (hOutside : ∀ (a : outsideIntegralIdeleUnits F S) (c : C𝔽),
      φ.val (QuotientGroup.mk a.val * c) = φ.val c) :
    ∃ φJ : Jₛ → ℂ, Continuous φJ ∧ HasCompactSupport φJ ∧ φ.val = φJ ∘ q := by
  let r (y : Jₛ) := (hq.surjective y).choose
  have hr (y : Jₛ) : q (r y) = y := (hq.surjective y).choose_spec
  let φJ := φ.val ∘ r
  have hdesc (x : C𝔽) : φ.val x = φJ (q x) := by
    have hmem : q (x / r (q x)) = 1 := by rw [map_div, hr, div_self']
    obtain ⟨v, hv⟩ :=
      (arithmeticQuotient_ker_iff_outsideIntegralIdeleUnits hPic q hqrep _).mp hmem
    calc
      φ.val x = φ.val (QuotientGroup.mk v.val * r (q x)) :=
        congrArg φ.val (by rw [hv, div_mul_cancel])
      _ = φJ (q x) := hOutside v _
  have hφ : Continuous φ.val := by
    let m : C𝔽 →ₜ* ℝ≥0ˣ := continuousIdeleClassNorm F
    have hm : IsModulation (G := C𝔽) m := by
      change IsProperMap (ideleClassNorm F) ∧ ∃ g, ideleClassNorm F g ≠ 1
      exact ⟨isProperMap_ideleClassNorm F, ideleClassNorm_ne_one (F := F)⟩
    have hms : Surjective m := (ideleGroup_quotient.{_, 0} F).2.2.2.2.2.2.2.2.2.1
    let d := bruhatCompactSupportToModulatedExponentialDecay (G := C𝔽) m univ hm hms φ
    let f := modulatedExponentialDecayTwist (G := C𝔽) m univ ⟨0, mem_univ (0 : ℝ)⟩ d
    have he (x : C𝔽) : (f : C𝔽 → ℂ) x = φ.val x := by
      change modulationWeight m 0 φ.val x = φ.val x
      rw [modulationWeight_zero]
    exact (schwartzBruhat_continuous f).congr he
  refine ⟨φJ, hq.isQuotientMap.continuous_iff.mpr (hφ.congr hdesc), ?_, funext hdesc⟩
  apply HasCompactSupport.intro (φ.property.2.image q.continuous)
  intro y hy
  apply notMem_support.mp
  intro hny
  exact hy ⟨r y, subset_tsupport _ hny, hr y⟩


end Descent

end RiemannMasullo
