module

public import RiemannMasullo.AppA_AlgebraicNT.Sec5a_LocalQuotient
public import RiemannMasullo.Ch03_IdelicZeta.Sec3
import Mathlib.Topology.Algebra.Nonarchimedean.TotallyDisconnected
import RiemannMasullo.AppA_AlgebraicNT.Sec2b
import RiemannMasullo.AppD_SchwartzBruhat.Sec1a
import RiemannMasullo.ForMathlib.MeasureTheory.Measure.Count
import RiemannMasullo.ForMathlib.NumberTheory.NumberField.Completion.FinitePlace
import RiemannMasullo.ForMathlib.Topology.Algebra.Group.Units

/-! # Synchronized arithmetic differentiation sequences -/

public noncomputable section

open Filter Function IsDedekindDomain MeasureTheory NumberField Set Topology
open scoped ClassGroup ENNReal NNReal NumberField.AdeleRing Pointwise

namespace RiemannMasullo

set_option quotPrecheck false in
local notation "OutsideUnits(" F "," S ")" =>
  ((v : {v : HeightOneSpectrum (𝓞 F) // v ∉ S}) → (v.val.adicCompletionIntegers F)ˣ)

section MeasureTransport

variable {X Y : Type*} [CommGroup X] [TopologicalSpace X] [IsTopologicalGroup X]
  [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]
  [CommGroup Y] [TopologicalSpace Y] [IsTopologicalGroup Y]
  [MeasurableSpace Y] [BorelSpace Y]

omit [IsTopologicalGroup X] [T2Space X] [LocallyCompactSpace X]
  [SecondCountableTopology X] [IsTopologicalGroup Y] in
private theorem map_normalized_restriction_equiv (e : X ≃ₜ* Y)
    (μ : Measure X) (U : Set X) :
    ((μ U)⁻¹ • μ.restrict U).map e =
      ((μ.map e) (e '' U))⁻¹ • (μ.map e).restrict (e '' U) := by
  let m : MeasurableEmbedding (e : X → Y) := e.toHomeomorph.measurableEmbedding
  rw [Measure.map_smul _ m.measurable.aemeasurable, m.restrict_map,
    m.map_apply, preimage_image_eq _ e.injective]

end MeasureTransport

section ProductTransport

variable {X Y G : Type*}
  [CommGroup X] [TopologicalSpace X] [IsTopologicalGroup X]
  [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [CommGroup Y] [TopologicalSpace Y] [IsTopologicalGroup Y]
  [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
  [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]

variable (H : Subgroup (X × Y)) (L : Subgroup X) [DiscreteTopology H] [DiscreteTopology L]

local instance instMeasurableSpaceG : MeasurableSpace ((X × Y) ⧸ H) := borel _
local instance instMeasurableSpaceJ : MeasurableSpace (X ⧸ L) := borel _

/-- Transfer the synchronized product-quotient construction across a
topological group isomorphism and a compatible native Haar measure. -/
private theorem exists_synchronized_DPrimeSequence_of_productEquiv
    (hH : IsClosed (H : Set (X × Y))) (hL : IsClosed (L : Set X))
    (e : ((X × Y) ⧸ H) ≃ₜ* G) (q : G →ₜ* (X ⧸ L))
    (hcomm : ∀ x : X × Y, q (e (QuotientGroup.mk x)) = QuotientGroup.mk x.1)
    (μX : Measure X) (μY : Measure Y) [μX.IsHaarMeasure] [μY.IsHaarMeasure]
    (μG : Measure G) [μG.IsHaarMeasure] [μG.Regular] (μJ : Measure (X ⧸ L))
    (hJ : IsWeilQuotientMeasure L μX Measure.count μJ)
    {A : ℕ → Set X} {K : ℕ → Set Y}
    (hA : IsDPrimeSequence μX A) (hB : IsDPrimeSequence μY K)
    (hAo : ∀ n, IsOpen (A n)) (hBo : ∀ n, IsOpen (K n)) :
    ∃ (U : ℕ → Set G) (V : ℕ → Set (X ⧸ L)),
      IsDPrimeSequence μG U ∧ IsDPrimeSequence μJ V ∧
      (∀ n, IsOpen (U n) ∧ IsOpen (V n)) ∧ (∀ n, q '' U n = V n) ∧
      ∀ n, ((μG (U n))⁻¹ • μG.restrict (U n)).map q = (μJ (V n))⁻¹ • μJ.restrict (V n) := by
  let Q := (X × Y) ⧸ H
  let : BorelSpace Q := ⟨rfl⟩
  let : BorelSpace (X ⧸ L) := ⟨rfl⟩
  let μ := μX.prod μY
  let ν : Measure Q := μG.map e.symm
  let : ν.IsHaarMeasure := e.symm.isHaarMeasure_map μG
  let : ν.Regular := Measure.Regular.map e.symm.toHomeomorph
  let : (Measure.count : Measure H).IsHaarMeasure := count_isHaarMeasure_of_discreteTopology
  let : (Measure.count : Measure H).Regular := count_regular_of_discreteTopology
  obtain ⟨ν₀, hWeil, _⟩ := weilQuotientMeasure_existsUnique H hH μ (Measure.count : Measure H)
  let : ν₀.IsHaarMeasure := hWeil.1
  let : ν₀.Regular := hWeil.2.1
  let c := ν.haarScalarFactor ν₀
  have hc : c ≠ 0 := (Measure.haarScalarFactor_pos_of_isHaarMeasure ν ν₀).ne'
  have hscale : (c : ℝ≥0∞) • ν₀ = ν := by
    simpa only [ENNReal.smul_def] using (Measure.isMulLeftInvariant_eq_smul_of_regular ν ν₀).symm
  let qQ : Q → X ⧸ L := q ∘ e
  have hqQ : Measurable qQ := q.continuous.measurable.comp e.continuous.measurable
  have hcommQ : qQ ∘ QuotientGroup.mk' H = (QuotientGroup.mk' L) ∘ Prod.fst := funext hcomm
  obtain ⟨m, hU, hV, hO, hM⟩ :=
    exists_synchronized_open_DPrimeSequence_of_quotient_product H L hH hL μX μY
      inferInstance inferInstance hWeil hJ (ENNReal.coe_ne_zero.mpr hc) ENNReal.coe_ne_top
      one_ne_zero ENNReal.one_ne_top qQ hqQ hcommQ
      hA hB hAo hBo
  simp only [hscale, one_smul] at hU hV hM
  let U₀ (n : ℕ) := (QuotientGroup.mk' H) '' (A (n + m) ×ˢ K (n + m))
  let U (n : ℕ) := e '' U₀ n
  let V (n : ℕ) := (QuotientGroup.mk' L) '' A (n + m)
  have hmass : ν.map e = μG := e.toHomeomorph.toMeasurableEquiv.map_map_symm
  have he : MeasurableEmbedding (e : Q → G) := e.toHomeomorph.measurableEmbedding
  have hPre : IsDPrimeSequence (μG.comap e.toMonoidHom) U₀ := by
    change IsDPrimeSequence (μG.comap (e : Q → G)) U₀
    rwa [← hmass, he.comap_map]
  obtain ⟨hGlobal, hGlobalOpen⟩ := IsDPrimeSequence.image_of_isOpenEmbedding e.toMonoidHom
    e.toHomeomorph.isOpenEmbedding μG hPre (fun n ↦ (hO n).1)
  refine ⟨U, V, hGlobal, hV, fun n ↦ ⟨hGlobalOpen n, (hO n).2⟩, ?_, ?_⟩
  · intro n
    change q '' (e '' ((QuotientGroup.mk' H) '' (A (n + m) ×ˢ K (n + m)))) =
      (QuotientGroup.mk' L) '' A (n + m)
    rw [Set.image_image, Set.image_image]
    ext z
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p.1, hp.1, (hcomm p).symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨(x, 1), ⟨hx, (hB.1.1 _).1⟩, hcomm (x, 1)⟩
  · intro n
    have he := map_normalized_restriction_equiv e ν (U₀ n)
    rw [hmass] at he
    change ((μG (e '' U₀ n))⁻¹ • μG.restrict (e '' U₀ n)).map q = _
    have hm_q : Measurable (q : G → X ⧸ L) := q.continuous.measurable
    have hm_e : Measurable (e : Q → G) := e.continuous.measurable
    rw [← he, Measure.map_map hm_q hm_e]
    exact hM n

end ProductTransport

section Outside

variable {F : Type*} [Field F] [NumberField F]

private theorem finitePlaces_countable_arithmeticDPrime : Countable (HeightOneSpectrum (𝓞 F)) := by
  have hF : Countable F := (Module.finBasis ℚ F).equivFun.injective.countable
  have hO : Countable (𝓞 F) := (RingOfIntegers.coe_injective (K := F)).countable
  have h : Surjective (fun s : Finset (𝓞 F) ↦ Ideal.span (s : Set (𝓞 F))) :=
    fun I ↦ IsNoetherian.noetherian I
  have hI : Countable (Ideal (𝓞 F)) := h.countable
  exact (show Injective (HeightOneSpectrum.asIdeal (R := 𝓞 F)) from fun _ _ h ↦
    HeightOneSpectrum.ext h).countable

/-- The compact integral outside coordinate factor is second countable
and totally disconnected. -/
private theorem outsideIntegralUnitCoordinates_topology (S : Finset (HeightOneSpectrum (𝓞 F))) :
    CompactSpace (OutsideUnits(F,S)) ∧
      SecondCountableTopology (OutsideUnits(F,S)) ∧
      TotallyDisconnectedSpace (OutsideUnits(F,S)) := by
  classical
  let I := {v : HeightOneSpectrum (𝓞 F) // v ∉ S}
  let O (v : I) := v.val.adicCompletionIntegers F
  let : Countable (HeightOneSpectrum (𝓞 F)) := finitePlaces_countable_arithmeticDPrime
  let (v : I) : CompactSpace (O v) := compactSpace_adicCompletionIntegers v.val
  let (v : I) : CompactSpace (O v)ˣ := compactSpace_units_of_compactSpace (O v)
  let (v : I) : ProperSpace (v.val.adicCompletion F) := properSpace_adicCompletion v.val
  let (v : I) : SecondCountableTopology (v.val.adicCompletion F) := secondCountable_of_proper
  let (v : I) : SecondCountableTopology (O v) :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let (v : I) : SecondCountableTopology (O v)ˣ :=
    Units.isEmbedding_embedProduct.secondCountableTopology
  let (v : I) : TotallyDisconnectedSpace (O v) := by
    change TotallyDisconnectedSpace (v.val.adicCompletionIntegers F)
    infer_instance
  let (v : I) : TotallyDisconnectedSpace (O v)ˣ :=
    ⟨isTotallyDisconnected_of_image Units.continuous_val.continuousOn Units.val_injective
      (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩
  change CompactSpace ((v : I) → (O v)ˣ) ∧ SecondCountableTopology ((v : I) → (O v)ˣ) ∧
    TotallyDisconnectedSpace ((v : I) → (O v)ˣ)
  exact ⟨inferInstance, inferInstance, inferInstance⟩

/-- For the compact outside integral unit factor, the D′ sequence can be
taken to be open subgroups for a regular probability Haar measure. Its
difference set is identical to the subgroup at every stage. -/
private theorem exists_outsideIntegralUnitCoordinates_probability_DPrime
    (S : Finset (HeightOneSpectrum (𝓞 F))) :
    let K := OutsideUnits(F,S)
    let : MeasurableSpace K := borel K
    ∃ μ : Measure K, μ.IsHaarMeasure ∧ μ.Regular ∧ IsProbabilityMeasure μ ∧
      ∃ U : ℕ → OpenSubgroup K,
        IsDPrimeSequence μ (fun n ↦ (U n : Set K)) ∧
          ∀ n, (U n : Set K) * (U n : Set K)⁻¹ = (U n : Set K) ∧
            μ ((U n : Set K) * (U n : Set K)⁻¹) < 2 * μ (U n) := by
  intro K
  let : MeasurableSpace K := borel K
  obtain ⟨hK, hS, hD⟩ := outsideIntegralUnitCoordinates_topology S
  let : CompactSpace K := hK
  let : SecondCountableTopology K := hS
  let : TotallyDisconnectedSpace K := hD
  let : BorelSpace K := ⟨rfl⟩
  let K₀ : TopologicalSpace.PositiveCompacts K := ⟨⟨univ, isCompact_univ⟩, by simp⟩
  let μ : Measure K := Measure.haarMeasure K₀
  let : μ.IsHaarMeasure := by dsimp [μ]; infer_instance
  let : μ.Regular := by dsimp [μ]; infer_instance
  let : IsProbabilityMeasure μ := ⟨show μ (K₀ : Set K) = 1 from Measure.haarMeasure_self⟩
  obtain ⟨U, hU, _⟩ := exists_isDDoublePrimeSequence_of_totallyDisconnected μ
  refine ⟨μ, inferInstance, inferInstance, inferInstance, U, hU.1, fun n ↦ ?_⟩
  have he : (U n : Set K) * (U n : Set K)⁻¹ = (U n : Set K) := by
    rw [show (U n : Set K)⁻¹ = (U n : Set K) from inv_coe_set]
    exact (U n).toSubgroup.toSubmonoid.coe_mul_self_eq
  refine ⟨he, ?_⟩
  rw [he, two_mul]
  exact ENNReal.lt_add_right (hU.1.1.1 n).2.2.2.ne (hU.1.1.1 n).2.2.1.ne'

end Outside

section Arithmetic

variable {F : Type*} [Field F] [NumberField F]
  {S : Finset (HeightOneSpectrum (𝓞 F))}

local notation "Vf" => HeightOneSpectrum (𝓞 F)
local notation "Aₛ" => SAdeleRing F S
local notation "Iₛ" => (SAdeleRing F S)ˣ
local notation "Jₛ" => SIdeleQuotient F S
local notation "C𝔽" => IdeleClassGroup (𝓞 F) F
local notation "L" => sProjectedDiagonal F S

set_option quotPrecheck false in
local notation "B" => OutsideUnits(F,S)
local notation "μG" => ideleClassTamagawaMeasure F
local notation "μJ" => sLocalQuotientTamagawaMeasure F S
local notation "μI" => sMultiplicativeTamagawaMeasure F S

private local instance : MeasurableSpace C𝔽 := borel _
private local instance : MeasurableSpace Jₛ := borel _
private local instance : MeasurableSpace Aₛ := instMeasurableSpaceSAdeleRing F S
private local instance : BorelSpace C𝔽 := ⟨rfl⟩

private local instance : T2Space C𝔽 := (ideleGroup_quotient.{_, 0} F).2.2.2.2.2.1
private local instance : LocallyCompactSpace C𝔽 :=
  (ideleGroup_quotient.{_, 0} F).2.2.2.2.2.2.1

private local instance : T2Space Iₛ := (sIdeleGroup_description F S).2.1
private local instance : LocallyCompactSpace Iₛ := (sIdeleGroup_description F S).2.2.1

private local instance : SecondCountableTopology Iₛ := by
  let (v : S) : ProperSpace (v.val.adicCompletion F) := properSpace_adicCompletion v.val
  let (v : S) : SecondCountableTopology (v.val.adicCompletion F) := secondCountable_of_proper
  let (w : InfinitePlace F) : SecondCountableTopology w.Completion :=
    (InfinitePlace.Completion.isometry_extensionEmbedding w).isEmbedding.secondCountableTopology
  let : SecondCountableTopology Aₛ := inferInstanceAs (SecondCountableTopology
    (((w : InfinitePlace F) → w.Completion) × ((v : S) → v.val.adicCompletion F)))
  exact (sIdeleGroup_description F S).1.secondCountableTopology

/-- At a class-number-one stage, the global class quotient is the counted quotient
of the S-ideles times outside units, and the local quotient is first projection. -/
private theorem exists_arithmeticQuotientProductChart
    (hPic : Subsingleton (CommRing.Pic ((S : Set Vf).integer F))) :
    ∃ (H : Subgroup (Iₛ × B)) (e : ((Iₛ × B) ⧸ H) ≃ₜ* C𝔽) (q : C𝔽 →ₜ* Jₛ),
      IsClosed (H : Set (Iₛ × B)) ∧ DiscreteTopology H ∧ IsOpenQuotientMap q ∧
      (∀ x : Iₛ × B, q (e (QuotientGroup.mk x)) = QuotientGroup.mk x.1) ∧
      (∀ x, sIdeleQuotientNorm F S (q x) = ideleClassNorm F x) ∧
      ∀ u : (integralAdelesOutside F S)ˣ,
        q (QuotientGroup.mk ((Units.map (integralAdelesOutside F S).subtype.toMonoidHom u))) =
          QuotientGroup.mk (Units.map
            ((adeleProjection F S).comp (integralAdelesOutside F S).subtype).toMonoidHom u) := by
  let := hPic
  obtain ⟨e₀, he₀mk, he₀⟩ := sIdeleClassGroup_equiv_of_classNumberOne F S
  let R := integralAdelesOutside F S
  let R' := (v : {v : Vf // v ∉ S}) → v.val.adicCompletionIntegers F
  let p := Units.map ((adeleProjection F S).comp R.subtype).toMonoidHom
  let d := Units.map (integralAdeleDiagonal F S).toMonoidHom
  let D := d.range
  obtain ⟨f, hf, hf', hcoord⟩ := integralAdelesOutside_factors F S
  let E : R ≃ₜ* (Aₛ × R') :=
    { f.toMulEquiv with continuous_toFun := hf, continuous_invFun := hf' }
  let b : R'ˣ ≃ₜ* B :=
    ContinuousMulEquiv.piUnits (M := fun v : {v : Vf // v ∉ S} ↦ v.val.adicCompletionIntegers F)
  let E₂ : Iₛ × R'ˣ ≃ₜ* Iₛ × B :=
    ContinuousMulEquiv.mk' ((Homeomorph.refl Iₛ).prodCongr b.toHomeomorph)
      (fun x y ↦ Prod.ext rfl (map_mul b x.2 y.2))
  let U : Rˣ ≃ₜ* (Iₛ × B) :=
    ((Units.mapContinuousMulEquiv E).trans (ContinuousMulEquiv.prodUnits _ _)).trans E₂
  have hp (u : Rˣ) : (U u).1 = p u := Units.ext (hcoord u.val).1
  let Gproj : (Iₛ × B) →* C𝔽 :=
    e₀.toMulEquiv.toMonoidHom.comp ((QuotientGroup.mk' D).comp U.symm.toMulEquiv.toMonoidHom)
  have hGproj : IsOpenQuotientMap Gproj :=
    e₀.toHomeomorph.isOpenQuotientMap.comp
      (QuotientGroup.isOpenQuotientMap_mk.comp U.symm.toHomeomorph.isOpenQuotientMap)
  let H := Gproj.ker
  have hH : IsClosed (H : Set (Iₛ × B)) := isClosed_eq hGproj.continuous continuous_const
  have hker (x : Iₛ × B) : x ∈ H ↔ ∃ u, U (d u) = x := by
    change e₀ (QuotientGroup.mk (U.symm x)) = 1 ↔ _
    rw [← map_one e₀, e₀.injective.eq_iff, QuotientGroup.eq_one_iff]
    constructor
    · rintro ⟨u, hu⟩
      exact ⟨u, (congrArg U hu).trans (U.apply_symm_apply x)⟩
    · rintro ⟨u, hu⟩
      exact ⟨u, (U.symm_apply_apply (d u)).symm.trans (congrArg U.symm hu)⟩
  have hfirst : H.map (MonoidHom.fst Iₛ B) ≤ L := by
    rintro y ⟨x, hx, rfl⟩
    obtain ⟨u, rfl⟩ := (hker x).1 hx
    change (U (d u)).1 ∈ D.map p
    exact ⟨d u, ⟨u, rfl⟩, (hp (d u)).symm⟩
  have hd : Injective (p.comp d) := fun _ _ h ↦ Units.ext ((sAdele_additive_quotient F S).1
    (congrArg Units.val h))
  let : DiscreteTopology L := discreteTopology_sProjectedDiagonal
  let fH : H → L := fun x ↦ ⟨x.val.1, hfirst ⟨x.val, x.property, rfl⟩⟩
  have hDisc : DiscreteTopology H := .of_continuous_injective
    ((continuous_fst.comp continuous_subtype_val).subtype_mk _) (f := fH) (by
      intro x y h
      obtain ⟨u, hu⟩ := (hker x.val).1 x.property
      obtain ⟨v, hv⟩ := (hker y.val).1 y.property
      have he : x.val.1 = y.val.1 := congrArg Subtype.val h
      rw [← hu, ← hv, hp, hp] at he
      have huv := hd he
      exact Subtype.ext (hu.symm.trans (huv ▸ hv)))
  let e₁ := QuotientGroup.quotientKerEquivOfSurjective Gproj hGproj.surjective
  have he₁ : (e₁ : ((Iₛ × B) ⧸ H) → C𝔽) ∘ QuotientGroup.mk' H = Gproj := rfl
  have he₁o : IsOpenQuotientMap e₁ :=
    QuotientGroup.isOpenQuotientMap_mk.of_comp_iff.mp (he₁.symm ▸ hGproj)
  let e : ((Iₛ × B) ⧸ H) ≃ₜ* C𝔽 :=
    ContinuousMulEquiv.mk' (e₁.toEquiv.toHomeomorphOfContinuousOpen he₁o.continuous he₁o.isOpenMap)
      (map_mul e₁)
  let π := QuotientGroup.map H L (MonoidHom.fst Iₛ B)
    (fun x hx ↦ hfirst ⟨x, hx, rfl⟩)
  let q₀ : C𝔽 →* Jₛ := π.comp e.symm.toMulEquiv.toMonoidHom
  have hcomm (x : Iₛ × B) : q₀ (Gproj x) = QuotientGroup.mk x.1 := by
    change π (e.symm (e (QuotientGroup.mk x))) = _
    rw [e.symm_apply_apply]
    rfl
  have hq₀ : IsOpenQuotientMap q₀ := by
    apply hGproj.of_comp_iff.mp
    have heq : (q₀ : C𝔽 → Jₛ) ∘ Gproj = (QuotientGroup.mk' L) ∘ Prod.fst := funext hcomm
    rw [heq]
    exact QuotientGroup.isOpenQuotientMap_mk.comp isOpenQuotientMap_fst
  let q : C𝔽 →ₜ* Jₛ := ⟨q₀, hq₀.continuous⟩
  refine ⟨H, e, q, hH, hDisc, hq₀, hcomm, ?_, ?_⟩
  · intro x
    obtain ⟨z, rfl⟩ := hGproj.surjective x
    change sIdeleQuotientNorm F S (q₀ (Gproj z)) =
      ideleClassNorm F (e₀ (QuotientGroup.mk (U.symm z)))
    rw [hcomm, he₀, sIdeleQuotientNorm_mk]
    change sIdeleNorm F S z.1 = sIdeleNorm F S (p (U.symm z))
    rw [← hp, U.apply_symm_apply]
  · intro u
    have hreps : Gproj (U u) = QuotientGroup.mk ((Units.map (integralAdelesOutside F S).subtype.toMonoidHom u)) := by
      change e₀ (QuotientGroup.mk (U.symm (U u))) = _
      rw [U.symm_apply_apply]
      exact he₀mk u
    change q₀ (QuotientGroup.mk ((Units.map (integralAdelesOutside F S).subtype.toMonoidHom u))) = QuotientGroup.mk (p u)
    rw [← hreps, hcomm, hp]

/-- Paper: Definition A.5.2.1, p. 569, and (12.5.1.4), p. 520.
At a class-number-one stage, both native quotients admit open D′-sequences
whose normalized restricted Haar measures agree under the arithmetic map.
Deviation: The sequences use shrinking archimedean neighborhoods and
finite-place open subgroups in place of the printed logarithmic families. -/
theorem exists_synchronized_arithmetic_DPrimeSequence
    (hPic : Subsingleton (CommRing.Pic ((S : Set Vf).integer F))) :
    let : MeasurableSpace C𝔽 := borel _
    let : MeasurableSpace Jₛ := borel _
    ∃ (q : C𝔽 →ₜ* Jₛ) (U : ℕ → Set C𝔽) (V : ℕ → Set Jₛ),
      IsOpenQuotientMap q ∧ (∀ x, sIdeleQuotientNorm F S (q x) = ideleClassNorm F x) ∧
      (∀ u : (integralAdelesOutside F S)ˣ,
        q (QuotientGroup.mk (Units.map (integralAdelesOutside F S).subtype.toMonoidHom u)) =
          QuotientGroup.mk (Units.map
            ((adeleProjection F S).comp (integralAdelesOutside F S).subtype).toMonoidHom u)) ∧
      IsDPrimeSequence μG U ∧ IsDPrimeSequence μJ V ∧
      (∀ n, IsOpen (U n) ∧ IsOpen (V n)) ∧ (∀ n, q '' U n = V n) ∧
      ∀ n, (((μG) (U n))⁻¹ • (μG).restrict (U n)).map q =
        ((μJ) (V n))⁻¹ • (μJ).restrict (V n) := by
  intro _ _
  let B₀ := OutsideUnits(F,S)
  obtain ⟨hBc, hBs, _⟩ := outsideIntegralUnitCoordinates_topology (F := F) S
  let : CompactSpace B₀ := hBc
  let : SecondCountableTopology B₀ := hBs
  let : MeasurableSpace B₀ := borel _
  let : BorelSpace B₀ := ⟨rfl⟩
  obtain ⟨μB, hμB, _, _, K, hK, _⟩ :=
    exists_outsideIntegralUnitCoordinates_probability_DPrime (F := F) S
  let : μB.IsHaarMeasure := hμB
  let : BorelSpace Iₛ := sIdeleGroup_borelSpace
  let : (μI).IsHaarMeasure := sMultiplicativeTamagawaMeasure_isHaarMeasure
  obtain ⟨A, hA, hAo⟩ := exists_open_DPrimeSequence_sIdeles F S μI
  obtain ⟨H, e, q, hH, hHD, hq, hcomm, hnorm, hrep⟩ :=
    exists_arithmeticQuotientProductChart hPic
  let : DiscreteTopology H := hHD
  let : DiscreteTopology L := discreteTopology_sProjectedDiagonal
  let : (μG).IsHaarMeasure := (ideleClassTamagawaMeasure_isWeil F).1
  let : (μG).Regular := (ideleClassTamagawaMeasure_isWeil F).2.1
  obtain ⟨U, V, hU, hV, hO, hi, hm⟩ := exists_synchronized_DPrimeSequence_of_productEquiv H L hH
    (isClosed_sProjectedDiagonal (F := F) (S := S)) e q hcomm μI μB μG μJ
    (sLocalQuotientTamagawaMeasure_isWeil (F := F) (S := S)) hA hK hAo (fun n ↦ (K n).isOpen)
  exact ⟨q, U, V, hq, hnorm, hrep, hU, hV, hO, hi, hm⟩

end Arithmetic

end RiemannMasullo
