module

public import RiemannMasullo.Ch04_ThetaZSpaces.Sec4
import RiemannMasullo.Ch06_Complements.Sec1
import RiemannMasullo.Ch07_PeriodicSchauderBases.Sec4

/-! # Closedness of the global polar theta image at a finite-unit level -/

@[expose] public noncomputable section

open Filter Function IsDedekindDomain NumberField Set Topology UniformSpace
open scoped NNReal NumberField.AdeleRing

namespace RiemannMasullo

set_option quotPrecheck false

variable {F : Type*} [Field F] [NumberField F]
variable {S : Finset (HeightOneSpectrum (𝓞 F))}

local notation "C𝔽" => IdeleClassGroup (𝓞 F) F
local notation "finiteUnits" => outsideIntegralIdeleUnits F ∅
local notation "polarTheta" =>
  (fun f : adelePolarSubspace F ↦ (adelicThetaLinearMap F f.val : C𝔽 → ℂ))

attribute [local instance] instIdeleClassT2ThetaSec4 instIdeleClassLocallyCompactThetaSec4
attribute [local instance] uniformContinuousConstSMul_of_continuousConstSMul

local notation "Θₛ" => SLocalAdelicThetaSpace F S
local notation "Qₛ" => (LinearMap.ker (sLocalAdelicTheta F S)).mkQ
local notation "Q" => (LinearMap.ker (adelicThetaLinearMap F)).mkQ
local notation "θ" => (LinearMap.ker (adelicThetaLinearMap F)).liftQ (adelicThetaLinearMap F) le_rfl
local notation "polarAt(" V ")" =>
  {h : ↥(globalFiniteUnitDecayLevel V) | h.val.val ∈ Set.range polarTheta}
local notation "localUnits(" S ")" => (v : ↥S) →
  (Submonoid.ofClass (HeightOneSpectrum.adicCompletionIntegers F v.val)).units
local notation "τ(" S ")" => sIdeleQuotientNormSection F S
local notation "hτ(" S ")" => sIdeleQuotientNormSection_rightInverse F S
local notation "U(" S ")" => sLocalRelativeZetaPair τ(S) hτ(S)
local notation "rightAt(" S ", " W ")" =>
  sLocalRelativeChartLevel (F := F) (S := S) W (Ioi (0 : ℝ)) isOpen_Ioi ordConnected_Ioi nonempty_Ioi
local notation "leftAt(" S ", " W ")" =>
  sLocalRelativeChartLevel (F := F) (S := S) W (Iio (1 : ℝ)) isOpen_Iio ordConnected_Iio nonempty_Iio
local notation "restrictAt(" S ", " W ")" =>
  (sLocalRelativeZetaMatching_exterior_isInducing τ(S) hτ(S) W).choose

local notation "mₛ" => continuousSIdeleQuotientNorm F S
local notation "Ω" => PontryaginDual (sIdeleQuotientNorm F S).ker
local notation "I₊" => Ioi (0 : ℝ)
local notation "I₋" => Iio (1 : ℝ)
local notation "chart(" B ")" => Completion (InductiveTensor (SchwartzBruhat Ω) (SchwartzBergman B))
local notation "pairs" => chart(I₊) × chart(I₋)

local notation "surjₛ" => (sIdeleQuotientNormSection_rightInverse F S).surjective
local notation "modₛ" => (show IsModulation mₛ from
  ⟨isProperMap_sIdeleQuotientNorm F S, (surjₛ).exists.mp (exists_ne (1 : ℝ≥0ˣ))⟩)
local notation "coord(" B ", " ho ", " hc ", " hn ")" =>
  (existsUnique_relativeCauchyRealization mₛ modₛ surjₛ B ho hc hn).exists.choose
local notation "coord₊" => coord(I₊, isOpen_Ioi, ordConnected_Ioi, nonempty_Ioi)
local notation "coord₋" => coord(I₋, isOpen_Iio, ordConnected_Iio, nonempty_Iio)

/-- Finitely many finite coordinates already distinguish every integral unit outside V
from the identity. Enlarge this set to contain the different and kill the Picard group. -/
private theorem globalPolarTheta_fixedLevel_places (V : OpenSubgroup finiteUnits) :
    ∃ S : Finset (HeightOneSpectrum (𝓞 F)),
      Subsingleton (CommRing.Pic ((S : Set (HeightOneSpectrum (𝓞 F))).integer F)) ∧
      (∀ v, v.asIdeal ∣ differentIdeal ℤ (𝓞 F) → v ∈ S) ∧
      outsideIntegralIdeleUnits F S ≤ V.toSubgroup.map (finiteUnits).subtype := by
  classical
  let : CompactSpace finiteUnits := isCompact_iff_compactSpace.mp outsideIntegralIdeleUnits_isCompact
  let B (v : HeightOneSpectrum (𝓞 F)) := {g : finiteUnits | g.val.val.2 v ≠ 1}
  have hopen (v) : IsOpen (B v) := isOpen_ne_fun ((RestrictedProduct.continuous_eval v).comp
      (continuous_snd.comp ((Units.continuous_val (M := 𝔸[F])).comp continuous_subtype_val))) continuous_const
  have hcover : (V : Set finiteUnits)ᶜ ⊆ ⋃ v, B v := by
    intro g hg
    by_contra hn
    have hg1 : g = 1 := by
      apply Subtype.ext
      apply Units.ext
      refine Prod.ext ((mem_outsideIntegralIdeleUnits_iff _).mp g.property).1 (DFunLike.ext _ _ fun v ↦ ?_)
      exact not_ne_iff.mp (fun h ↦ hn (mem_iUnion.mpr ⟨v, h⟩))
    exact hg (hg1 ▸ V.one_mem)
  obtain ⟨T, hT⟩ := V.isOpen.isClosed_compl.isCompact.elim_finite_subcover B hopen hcover
  let D := (Ideal.finite_factors (differentIdeal_ne_bot (A := ℤ) (B := 𝓞 F))).toFinset
  obtain ⟨S, hTS, hPic⟩ := (picard_uniformization F (T ∪ D)).1
  refine ⟨S, hPic, fun v hv ↦ hTS (Finset.mem_union_right _ (by simpa [D] using hv)), ?_⟩
  intro g hg
  obtain ⟨ha, hs, ho⟩ := (mem_outsideIntegralIdeleUnits_iff _).mp hg
  let u : finiteUnits := ⟨g, (mem_outsideIntegralIdeleUnits_iff (S := ∅) g).mpr (by
      refine ⟨ha, by simp, fun v _ ↦ ?_⟩
      by_cases hv : v ∈ S
      · have h := (mem_outsideIntegralIdeleUnits_iff _).mp ((outsideIntegralIdeleUnits F S).inv_mem hg)
        rw [hs v hv, h.2.1 v hv]
        exact ⟨one_mem _, one_mem _⟩
      · exact ho v hv)⟩
  refine ⟨u, ?_, rfl⟩
  by_contra hn
  obtain ⟨v, hv, hne⟩ := mem_iUnion₂.mp (hT hn)
  exact hne (hs v (hTS (Finset.mem_union_left _ hv)))

/-- Pull the global level back to the finite units at S by insertion. -/
private theorem globalPolarTheta_fixedLevel_localUnits (V : OpenSubgroup finiteUnits) :
    ∃ W : OpenSubgroup (localUnits(S)), ∀ u : W,
      sIdeleInsertion F S (sFiniteUnitIdele u.val) ∈ V.toSubgroup.map (finiteUnits).subtype := by
  let s : (localUnits(S)) →ₜ* (SAdeleRing F S)ˣ :=
    let e := ContinuousMulEquiv.prodUnits (InfiniteAdeleRing F) ((v : S) → v.val.adicCompletion F)
    let b := ContinuousMulEquiv.piUnits (M := fun v : S ↦ v.val.adicCompletion F)
    { toFun := sFiniteUnitIdele
      map_one' := Units.ext rfl
      map_mul' := fun _ _ ↦ Units.ext (Prod.ext (one_mul _).symm rfl)
      continuous_toFun := e.symm.continuous.comp (continuous_const.prodMk
        (b.symm.continuous.comp (continuous_pi fun v ↦ continuous_subtype_val.comp (continuous_apply v)))) }
  let i := (sIdeleInsertion F S).comp s.toMonoidHom
  have h (u : localUnits(S)) (v : HeightOneSpectrum (𝓞 F)) :
      (i u).val.2 v ∈ v.adicCompletionIntegers F := by
    change (sIdeleInsertion F S (s u)).val.2 v ∈ _
    by_cases hv : v ∈ S
    · rw [(sIdeleInsertion_apply F S (s u)).2.1 ⟨v, hv⟩]
      exact (u ⟨v, hv⟩).property.1
    · rw [(sIdeleInsertion_apply F S (s u)).2.2 v hv]
      exact one_mem _
  have hi (u : localUnits(S)) : i u ∈ finiteUnits := by
    apply (mem_outsideIntegralIdeleUnits_iff _).mpr
    exact ⟨(sIdeleInsertion_apply F S (s u)).1, by simp, fun v _ ↦ ⟨h u v, (map_inv i u) ▸ h u⁻¹ v⟩⟩
  let j : (localUnits(S)) →ₜ* finiteUnits := ⟨i.codRestrict _ hi,
    ((isClosedEmbedding_sIdeleInsertion F S).continuous.comp s.continuous).subtype_mk hi⟩
  exact ⟨V.comap j.toMonoidHom j.continuous, fun u ↦ ⟨j u.val, u.property, rfl⟩⟩

/-- The scalar zeta pair factors through the full theta quotient. -/
private theorem globalPolarTheta_fixedLevel_scalar_congr (χ : PontryaginDual (SIdeleQuotient F S))
    (t f : SchwartzBruhat (Multiplicative (SAdeleRing F S)))
    (h : (LinearMap.ker (sLocalAdelicTheta F S)).mkQ t = Submodule.Quotient.mk f) :
    sLocalZetaPair χ (Submodule.Quotient.mk t) = sLocalZetaPair χ (Submodule.Quotient.mk f) := by
  obtain ⟨P, -, hP⟩ := exists_sLocalThetaToHomogeneousProduct (F := F) (S := S)
  let K := (sIdeleQuotientNorm F S).ker
  let η := χ.comp (⟨K.subtype, continuous_subtype_val⟩ : K →ₜ* SIdeleQuotient F S)
  have hh := (hP t η).symm.trans ((congrArg (fun x : Θₛ ↦ P x η) h).trans (hP f η))
  exact congrArg (sLocalZetaPair χ) hh

/-- Translation by a norm-one unit acts on each scalar chart by its character
value. A nontrivial value forces a fixed pair to vanish. -/
private theorem globalPolarTheta_fixedLevel_scalar_zero (χ : PontryaginDual (SIdeleQuotient F S))
    (a : (SAdeleRing F S)ˣ) (f : SchwartzBruhat (Multiplicative (SAdeleRing F S)))
    (hunit : sIdeleQuotientNorm F S (QuotientGroup.mk a) = 1)
    (hne : (χ (QuotientGroup.mk a) : ℂ) ≠ 1)
    (hq : sLocalZetaPair χ (Submodule.Quotient.mk (schwartzBruhatUnitTranslate a f)) =
      sLocalZetaPair χ (Submodule.Quotient.mk f)) :
    sLocalZetaPair χ (Submodule.Quotient.mk f) = 0 := by
  let scalar := sLocalZetaPair χ (Submodule.Quotient.mk f)
  let g : SIdeleQuotient F S := QuotientGroup.mk a
  have htr := sLocalZetaPair_translate χ a f
  have vanish {I : Set ℝ} (p : SchwartzBergman I)
      (hp : ∀ z ∈ Complex.re ⁻¹' I, p.val z = (χ g : ℂ) * p.val z) : p = 0 := by
    apply Subtype.ext
    funext z
    by_cases hz : z ∈ Complex.re ⁻¹' I
    · exact (mul_eq_zero.mp (show ((χ g : ℂ) - 1) * p.val z = 0 by
        rw [sub_mul, one_mul, ← hp z hz, sub_self])).resolve_left (sub_ne_zero.mpr hne)
    · exact p.property.1 hz
  have fixValue (z : ℂ) (w : ℂ)
      (h : w = (χ g : ℂ) * (((sIdeleQuotientNorm F S g).val : ℝ) : ℂ) ^ z * w) :
      w = (χ g : ℂ) * w := by
    have hg : sIdeleQuotientNorm F S g = 1 := hunit
    simpa only [hg, Units.val_one, NNReal.coe_one, Complex.ofReal_one,
        Complex.one_cpow, mul_one] using h
  apply Prod.ext
  · exact vanish scalar.1 fun z hz ↦ fixValue z _
      ((congrArg (fun p : SchwartzBergman I₊ × SchwartzBergman I₋ ↦ p.1.val z) hq.symm).trans (htr.1 hz))
  · exact vanish scalar.2 fun z hz ↦ fixValue z _
      ((congrArg (fun p : SchwartzBergman I₊ × SchwartzBergman I₋ ↦ p.2.val z) hq.symm).trans (htr.2 hz))

/-- On both charts membership in the level is vanishing of all off-level coordinates. -/
private theorem globalPolarTheta_fixedLevel_supportedPair (W : OpenSubgroup (localUnits(S)))
    (p : pairs) (h : ∀ (ω : Ω), ω ∉ sLocalRelativeCharacterLevel W →
      (coord₊ p.1 ω, coord₋ p.2 ω) = 0) :
    p.1 ∈ rightAt(S, W) ∧ p.2 ∈ leftAt(S, W) :=
  ⟨(mem_sLocalRelativeChartLevel_iff (F := F) (S := S) W I₊ isOpen_Ioi ordConnected_Ioi
      nonempty_Ioi p.1).mpr (fun ω hω ↦ congrArg Prod.fst (h ω hω)),
    (mem_sLocalRelativeChartLevel_iff (F := F) (S := S) W I₋ isOpen_Iio ordConnected_Iio
      nonempty_Iio p.2).mpr (fun ω hω ↦ congrArg Prod.snd (h ω hω))⟩

/-- Read common support of the relative pair from its scalar coordinates. -/
private theorem globalPolarTheta_fixedLevel_chartSupport (W : OpenSubgroup (localUnits(S)))
    (f : SchwartzBruhat (Multiplicative (SAdeleRing F S)))
    (h : ∀ (ω : PontryaginDual (sIdeleQuotientNorm F S).ker),
      ω ∉ sLocalRelativeCharacterLevel W →
      sLocalZetaPair (existsUnique_sLocalNormSectionCharacter τ(S) hτ(S) ω).exists.choose
        (Submodule.Quotient.mk f) = 0) :
    (U(S) (Submodule.Quotient.mk f)).1 ∈ rightAt(S, W) ∧
      (U(S) (Submodule.Quotient.mk f)).2 ∈ leftAt(S, W) := by
  apply globalPolarTheta_fixedLevel_supportedPair W
  intro ω hω
  unfold sLocalRelativeZetaPair
  exact ((existsUnique_sLocalRelativeZetaPair τ(S) hτ(S)).exists.choose_spec f ω).trans (h ω hω)

/-- A locally fixed test class has zero Mellin pair at a character which is
nontrivial on its stabilizer. Translation multiplies both coordinates by the
same nontrivial scalar. -/
private theorem globalPolarTheta_fixedLevel_vanishing
    (W : OpenSubgroup (localUnits(S))) (f : SchwartzBruhat (Multiplicative (SAdeleRing F S)))
    (hfix : ∀ u : W, (LinearMap.ker (sLocalAdelicTheta F S)).mkQ
      (schwartzBruhatUnitTranslate (sFiniteUnitIdele u.val) f) = Submodule.Quotient.mk f) :
    (U(S) (Submodule.Quotient.mk f)).1 ∈ rightAt(S, W) ∧
      (U(S) (Submodule.Quotient.mk f)).2 ∈ leftAt(S, W) := by
  let K := (sIdeleQuotientNorm F S).ker
  have hzero (ω : PontryaginDual K) (hω : ω ∉ sLocalRelativeCharacterLevel W) :
      let χ := (existsUnique_sLocalNormSectionCharacter τ(S) hτ(S) ω).exists.choose
      sLocalZetaPair χ (Submodule.Quotient.mk f) = 0 := by
    intro χ
    have hn : ¬ ∀ u : W, χ (QuotientGroup.mk (sFiniteUnitIdele u.val)) = 1 :=
      fun h ↦ hω ((mem_sLocalRelativeCharacterLevel_iff τ(S) hτ(S) W ω).mpr h)
    obtain ⟨u, hu⟩ := not_forall.mp hn
    let a := sFiniteUnitIdele u.val
    let g : SIdeleQuotient F S := QuotientGroup.mk a
    have hunit : sIdeleQuotientNorm F S g = 1 := by
      apply Units.ext
      simp only [g, sIdeleQuotientNorm_mk, sIdeleNorm, MonoidHom.mul_apply, MonoidHom.pow_apply,
        MonoidHom.finsetProd_apply, Units.val_mul, Units.coe_prod, Units.val_pow_eq_pow_val]
      change (∏ w : InfinitePlace F, ‖(1 : w.Completion)‖₊ ^ w.mult) *
        ∏ v : S, ‖(u.val v).val.val‖₊ = 1
      have h (v : S) : ‖(u.val v).val.val‖₊ = 1 := NNReal.eq
        (Valued.toNormedField.norm_eq_one_iff.mpr
          (HeightOneSpectrum.adicCompletionIntegers.mem_units_iff_valued_eq_one.mp (u.val v).property))
      simp [h]
    have hu' : (χ g : ℂ) ≠ 1 := fun hh ↦ hu (Subtype.ext hh)
    have hq := globalPolarTheta_fixedLevel_scalar_congr χ _ f (hfix u)
    exact globalPolarTheta_fixedLevel_scalar_zero χ a f hunit hu' hq
  exact globalPolarTheta_fixedLevel_chartSupport (F := F) (S := S) W f hzero

/-- Insertion reflects invariance under the finite S-units at the chosen level. -/
private theorem globalPolarTheta_fixedLevel_localFix (V : OpenSubgroup finiteUnits)
    (W : OpenSubgroup (localUnits(S)))
    (hW : ∀ u : W, sIdeleInsertion F S (sFiniteUnitIdele u.val) ∈ V.toSubgroup.map (finiteUnits).subtype)
    (f : SchwartzBruhat (Multiplicative (SAdeleRing F S)))
    (hx : ∀ v : V, (existsUnique_globalThetaAction (F := F)).exists.choose
      (QuotientGroup.mk v.val.val) (sLocalThetaToGlobal F S (Submodule.Quotient.mk f)) =
      sLocalThetaToGlobal F S (Submodule.Quotient.mk f))
    (u : W) : (LinearMap.ker (sLocalAdelicTheta F S)).mkQ
      (schwartzBruhatUnitTranslate (sFiniteUnitIdele u.val) f) = Submodule.Quotient.mk f := by
  let a := sFiniteUnitIdele u.val
  let g := sIdeleInsertion F S a
  obtain ⟨v, hv, he⟩ := hW u
  change v.val = g at he
  have h₀ : g ∈ (integralIdeleInsertion F ∅).range := he ▸ v.property.1
  have hg : g ∈ (integralIdeleInsertion F S).range :=
    (integralIdeleInsertion_exhaustive F).1 (Finset.empty_subset S) h₀
  obtain ⟨b, hb⟩ := hg
  have hproj : Units.map (adeleProjection F S).toMonoidHom g = a :=
    Units.ext (Prod.ext (sIdeleInsertion_apply F S a).1 (funext (sIdeleInsertion_apply F S a).2.1))
  have H := sLocalThetaToGlobal_equivariant b f
  dsimp only at H
  rw [hb, hproj] at H
  apply sLocalThetaToGlobal_injective
  refine H.trans ?_
  have h := hx ⟨v, hv⟩
  rw [sLocalThetaToGlobal_mk, (existsUnique_globalThetaAction (F := F)).exists.choose_spec.2] at h
  rw [← he]
  exact h

/-- Invariance of the theta function puts its class in the range of insertion
by Theorem 5.1.2.1(2). The lift retains the global level invariance. -/
private theorem globalPolarTheta_fixedLevel_lift (V : OpenSubgroup finiteUnits)
    (hPic : Subsingleton (CommRing.Pic ((S : Set (HeightOneSpectrum (𝓞 F))).integer F)))
    (hV : outsideIntegralIdeleUnits F S ≤ V.toSubgroup.map (finiteUnits).subtype)
    (h : polarAt(V)) (f : adelePolarSubspace F) (hf : polarTheta f = h.val.val.val) :
    ∃ k : SchwartzBruhat (Multiplicative (SAdeleRing F S)), sLocalThetaToGlobal F S (Qₛ k) = Q f.val ∧
      ∀ v : V, (existsUnique_globalThetaAction (F := F)).exists.choose
        (QuotientGroup.mk v.val.val) (sLocalThetaToGlobal F S (Qₛ k)) = sLocalThetaToGlobal F S (Qₛ k) := by
  let ρ := (existsUnique_globalThetaAction (F := F)).exists.choose
  have hfix (v : V) : ρ (QuotientGroup.mk v.val.val) (Q f.val) = Q f.val := by
    refine ((existsUnique_globalThetaAction (F := F)).exists.choose_spec.2 v.val.val f.val).trans ?_
    apply (Submodule.Quotient.eq _).mpr
    rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
    apply ContinuousMap.ext
    intro g
    change adelicTheta (schwartzBruhatUnitTranslate _ f.val) g = adelicTheta f.val g
    rw [adelicTheta_unitTranslate]
    have hg := (mem_globalFiniteUnitDecayLevel_iff V h.val.val).mp h.val.property v⁻¹ g
    change h.val.val.val ((QuotientGroup.mk (v.val.val⁻¹) : C𝔽) * g) = _ at hg
    rw [QuotientGroup.mk_inv] at hg
    exact (congrFun hf _).trans (hg.trans (congrFun hf g).symm)
  have hmem : Q f.val ∈ Set.range (sLocalThetaToGlobal F S) := by
    apply (sLocalThetaToGlobal_range_eq_invariants hPic).symm.subset
    intro g
    obtain ⟨u, hu, he⟩ := hV g.property
    exact he ▸ hfix ⟨u, hu⟩
  obtain ⟨x, hx⟩ := hmem
  obtain ⟨k, hk⟩ := (LinearMap.ker (sLocalAdelicTheta F S)).mkQ_surjective x
  have hi := (congrArg (sLocalThetaToGlobal F S) hk).trans hx
  exact ⟨k, hi, fun v ↦ by rw [hi]; exact hfix v⟩

section FixedLevelExterior

open MeasureTheory
open scoped TensorProduct

section ExteriorTransport

/-- Restrict the Fourier transform on a compact group to characters pulled back from
a quotient. In physical variables this is integration along the kernel. -/
private theorem globalPolarTheta_angularPullback {G H : Type*}
    [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [CommGroup H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H] [T2Space H]
    (p : G →ₜ* H) (hp : Surjective p) :
    ∃ R : SchwartzBruhat (PontryaginDual G) →L[ℂ] SchwartzBruhat (PontryaginDual H),
      ∀ f w, R f w = f (w.comp p) := by
  let N := p.toMonoidHom.ker
  have hN : IsClosed (N : Set G) := isClosed_singleton.preimage p.continuous
  let : IsClosed (N : Set G) := hN
  let : CompactSpace N := isCompact_iff_compactSpace.mp hN.isCompact
  let e₀ := QuotientGroup.quotientKerEquivOfSurjective p.toMonoidHom hp
  have hcont : Continuous e₀ := (QuotientGroup.isQuotientMap_mk N).continuous_iff.mpr p.continuous
  let e : G ⧸ N ≃ₜ* H :=
    { e₀ with
      continuous_toFun := hcont
      continuous_invFun := (Continuous.homeoOfEquivCompactToT2 (f := e₀.toEquiv) hcont).symm.continuous }
  let d : PontryaginDual H ≃ₜ* PontryaginDual (G ⧸ N) :=
    { __ := (PontryaginDual.map (⟨e.toMonoidHom, e.continuous⟩ : G ⧸ N →ₜ* H)).toMonoidHom
      invFun := fun w ↦ w.comp ⟨e.symm.toMonoidHom, e.symm.continuous⟩
      left_inv := fun w ↦ PontryaginDual.ext fun x ↦ congrArg w (e.apply_symm_apply x)
      right_inv := fun w ↦ PontryaginDual.ext fun x ↦ congrArg w (e.symm_apply_apply x)
      continuous_toFun := (PontryaginDual.map _).continuous
      continuous_invFun := (PontryaginDual.map _).continuous }
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let : MeasurableSpace (G ⧸ N) := borel _
  let : BorelSpace (G ⧸ N) := ⟨rfl⟩
  let μ : Measure G := Measure.haar
  let η : Measure N := Measure.haar
  obtain ⟨ν, hν, -⟩ := weilQuotientMeasure_existsUnique N hN μ η
  let : ν.IsHaarMeasure := hν.1
  let : ν.Regular := hν.2.1
  obtain ⟨C, hC⟩ := exists_schwartzBruhat_comp_equivCLM d
  obtain ⟨A, hA⟩ := schwartzBruhat_fourier_equiv μ
  obtain ⟨B, hB⟩ := schwartzBruhat_fourier_equiv ν
  obtain ⟨I, hI⟩ := schwartzBruhatCosetIntegral_continuousLinear N η hN
  refine ⟨C.comp (B.toContinuousLinearMap.comp (I.comp A.symm.toContinuousLinearMap)), fun f w ↦ ?_⟩
  let u := A.symm f
  change C (B (I u)) w = _
  rw [hC, (hB (I u)).2, hI]
  exact (lcaFourier_cosetIntegral N hN μ η ν hν (hA u).1 (d w)).trans
    (((hA u).2 _).symm.trans (congrArg (fun v : SchwartzBruhat (PontryaginDual G) ↦ v (w.comp p))
      (A.apply_symm_apply f)))

/-- Changing the angular factor in a completed Mellin chart pulls back its character coordinates. -/
private theorem globalPolarTheta_transportChart {A D : Type*} [CommGroup A] [TopologicalSpace A]
    [CommGroup D] [TopologicalSpace D] [T2Space (SchwartzBruhat A)] [T2Space (SchwartzBruhat D)]
    (B : Set ℝ) [T2Space (SchwartzBergman B)]
    (P : SchwartzBruhat A →L[ℂ] SchwartzBruhat D) (i : D → A) (hP : ∀ f w, P f w = f (i w))
    (a : Completion (InductiveTensor (SchwartzBruhat A) (SchwartzBergman B)) →L[ℂ] (A → SchwartzBergman B))
    (d : Completion (InductiveTensor (SchwartzBruhat D) (SchwartzBergman B)) →L[ℂ] (D → SchwartzBergman B))
    (ha : ∀ u v w, a (Completion.coe' (α := InductiveTensor _ _) (u ⊗ₜ[ℂ] v)) w = u w • v)
    (hd : ∀ u v w, d (Completion.coe' (α := InductiveTensor _ _) (u ⊗ₜ[ℂ] v)) w = u w • v) :
    ∃ T : Completion (InductiveTensor (SchwartzBruhat A) (SchwartzBergman B)) →L[ℂ]
      Completion (InductiveTensor (SchwartzBruhat D) (SchwartzBergman B)), ∀ x w, d (T x) w = a x (i w) := by
  let J := ContinuousLinearMap.id ℂ (SchwartzBergman B)
  let L : InductiveTensor (SchwartzBruhat A) (SchwartzBergman B) →L[ℂ]
      InductiveTensor (SchwartzBruhat D) (SchwartzBergman B) :=
    ⟨inductiveTensorMap P.toLinearMap J.toLinearMap, inductiveTensorMap_continuous P J⟩
  refine ⟨L.completion, fun x w ↦ ?_⟩
  let T := InductiveTensor (SchwartzBruhat A) (SchwartzBergman B)
  let u := ((ContinuousLinearMap.proj (R := ℂ) w).comp d).comp L.completion
  let v := (ContinuousLinearMap.proj (R := ℂ) (i w)).comp a
  have h : (u.comp (Completion.toComplL : T →L[ℂ] _)).toLinearMap =
      (v.comp Completion.toComplL).toLinearMap := by
    apply TensorProduct.ext'
    intro f g
    change d (L.completion (Completion.coe' (f ⊗ₜ[ℂ] g))) w = a _ _
    refine (congrArg (fun t ↦ d t w) (L.completion_apply_coe (f ⊗ₜ[ℂ] g))).trans ?_
    exact (hd (P f) g w).trans ((congrArg (· • g) (hP f w)).trans (ha f g (i w)).symm)
  exact Completion.ext' u.continuous v.continuous (LinearMap.congr_fun h) x

end ExteriorTransport

section ExteriorEstimates

/-- Seminorm estimates on differences transfer uniform continuity between two maps. -/
private theorem uniformContinuous_of_seminorm_comparison {X E ι : Type*} [UniformSpace X]
    [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
    (p : ι → Seminorm ℂ E) (hp : WithSeminorms p) (f g : X → E) (hg : UniformContinuous g)
    (h : ∀ i, ∃ C : ℝ, ∀ x y, p i (f x - f y) ≤ C * p i (g x - g y)) :
    UniformContinuous f := by
  change Tendsto (Prod.map f f) (uniformity X) (uniformity E)
  change Tendsto (Prod.map g g) (uniformity X) (uniformity E) at hg
  rw [uniformity_eq_comap_nhds_zero E, tendsto_comap_iff] at hg ⊢
  apply (hp.tendsto_nhds _ _).mpr
  intro i ε hε
  obtain ⟨C, hC⟩ := h i
  have hpos : 0 < max C 1 := zero_lt_one.trans_le (le_max_right _ _)
  have he := (hp.tendsto_nhds _ _).mp hg i (ε / max C 1) (div_pos hε hpos)
  simp only [sub_zero] at he ⊢
  filter_upwards [he] with z hz
  exact ((hC _ _).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (apply_nonneg _ _))).trans_lt
    ((lt_div_iff₀' hpos).mp hz)

/-- A bound for the reciprocal on each substrip dominates the corresponding
weighted supremum of the difference by that of the multiplied difference. -/
private theorem globalPolarTheta_weighted_comparison {X Y I A Z : Type*} [UniformSpace X]
    [AddCommGroup Y] [Module ℂ Y] [UniformSpace Y] [IsUniformAddGroup Y]
    (D : I → Set Z) (wt : I → A → Z → ℝ) (hw : ∀ i a z, 0 ≤ wt i a z)
    (ev : A → Z → Y →ₗ[ℂ] ℂ) (p : I → Seminorm ℂ Y) (hp : WithSeminorms p)
    (hval : ∀ i y, IsLUB {r : ℝ | ∃ a z, z ∈ D i ∧ r = wt i a z * ‖ev a z y‖} (p i y))
    (f g : X → Y) (hg : UniformContinuous g) (M : A → Z → ℂ)
    (he : ∀ x i a z, z ∈ D i → ev a z (g x) = M a z * ev a z (f x))
    (hb : ∀ i, ∃ C ≥ (0 : ℝ), ∀ a z, z ∈ D i → M a z ≠ 0 ∧ ‖(M a z)⁻¹‖ ≤ C) :
    UniformContinuous f := by
  apply uniformContinuous_of_seminorm_comparison p hp f g hg
  intro i
  obtain ⟨C, hC, hbound⟩ := hb i
  refine ⟨C, fun x y ↦ (hval i (f x - f y)).2 ?_⟩
  rintro _ ⟨a, z, hz, rfl⟩
  obtain ⟨hne, hM⟩ := hbound a z hz
  have hgz : ev a z (g x - g y) = M a z * ev a z (f x - f y) := by
    rw [map_sub, map_sub, mul_sub, he x i a z hz, he y i a z hz]
  have hd : ev a z (f x - f y) = (M a z)⁻¹ * ev a z (g x - g y) := by
    rw [hgz, inv_mul_cancel_left₀ hne]
  rw [hd, norm_mul, mul_left_comm]
  exact mul_le_mul hM ((hval i _).1 ⟨a, z, hz, rfl⟩) (mul_nonneg (hw i a z) (norm_nonneg _)) hC

/-- On a supported chart the defining joint seminorms compare two maps by
the reciprocal of the multiplier on each closed substrip. -/
private theorem globalPolarTheta_uniform_on_chart {X Y A : Type*} [UniformSpace X]
    [AddCommGroup Y] [Module ℂ Y] [UniformSpace Y] [IsUniformAddGroup Y]
    [Group A] (B : Set ℝ) (Λ : Subgroup A) (E : Submodule ℂ Y)
    (j : Y →ₗ[ℂ] (A → SchwartzBergman B)) (hs : ∀ y, y ∈ E ↔ ∀ w ∉ Λ, j y w = 0)
    (hfg : Λ.FG) (hpresent : ∀ {n : ℕ} (gen : Group.Generators Λ (Fin n)),
      let D := {d : ℝ × ℝ // d.1 ≤ d.2 ∧ Icc d.1 d.2 ⊆ B}
      ∃ p : D × ℕ × ℕ → Seminorm ℂ E, WithSeminorms p ∧ ∀ (d : D) (u v : ℕ) (y : E),
        IsLUB {r : ℝ | ∃ (w : Λ) (z : ℂ), z.re ∈ Icc d.val.1 d.val.2 ∧
          r = (1 + (gen.wordLength w : ℝ)) ^ u * (1 + |z.im|) ^ v * ‖(j y.val w.val).val z‖} (p (d,u,v) y))
    (f g : X → Y) (hf : ∀ x, f x ∈ E) (hg : UniformContinuous g) (M : A → ℂ → ℂ)
    (he : ∀ x w (z : ℂ), z.re ∈ B → (j (g x) w).val z = M w z * (j (f x) w).val z)
    (hb : ∀ a b : ℝ, a ≤ b → Icc a b ⊆ B → ∃ C ≥ (0 : ℝ), ∀ w (z : ℂ), z.re ∈ Icc a b →
      M w z ≠ 0 ∧ ‖(M w z)⁻¹‖ ≤ C) : UniformContinuous f := by
  have hmem (x) : g x ∈ E := by
    apply (hs _).mpr
    intro w hw
    have hzero := (hs _).mp (hf x) w hw
    apply Subtype.ext
    funext z
    by_cases hz : z.re ∈ B
    · rw [he x w z hz, hzero]
      exact mul_zero _
    · exact (j (g x) w).property.1 hz
  let f' (x) : E := ⟨f x, hf x⟩
  let g' (x) : E := ⟨g x, hmem x⟩
  let : IsUniformAddGroup E := IsUniformAddGroup.comap E.subtype
  obtain ⟨_, ⟨gen⟩⟩ := Group.fg_iff_nonempty_finite_generators.mp ((Group.fg_iff_subgroup_fg Λ).mpr hfg)
  obtain ⟨p, hp, hval⟩ := hpresent gen
  let obs (a : Λ) (z : ℂ) : E →ₗ[ℂ] ℂ := (LinearMap.proj z).comp ((schwartzBergmanSubmodule B).subtype.comp
    ((LinearMap.proj a.val).comp (j.comp E.subtype)))
  let D := {d : ℝ × ℝ // d.1 ≤ d.2 ∧ Icc d.1 d.2 ⊆ B}
  let strip (i : D × ℕ × ℕ) := Complex.re ⁻¹' Icc i.1.val.1 i.1.val.2
  let wt (i : D × ℕ × ℕ) (a : Λ) (z : ℂ) :=
    (1 + (gen.wordLength a : ℝ)) ^ i.2.1 * (1 + |z.im|) ^ i.2.2
  apply uniformContinuous_subtype_val.comp (f := f')
  refine globalPolarTheta_weighted_comparison strip wt (fun i a z ↦ by dsimp [wt]; positivity)
    obs p hp (fun i y ↦ hval i.1 i.2.1 i.2.2 y) f' g' (hg.subtype_mk hmem)
    (fun a z ↦ M a.val z) (fun x i a z hz ↦ he x a.val z (i.1.property.2 hz)) ?_
  intro i
  obtain ⟨C, hC, h⟩ := hb _ _ i.1.property.1 i.1.property.2
  exact ⟨C, hC, fun a z hz ↦ h a.val z hz⟩

/-- Multiplication by an exterior factor can be inverted in the joint level topology
when its reciprocal is bounded independently of the character on each closed substrip. -/
private theorem globalPolarTheta_uniform_of_multiplier {X : Type*} [UniformSpace X]
    (W : OpenSubgroup (localUnits(S))) (B : Set ℝ) (ho : IsOpen B)
    (hc : B.OrdConnected) (hn : B.Nonempty) (f g : X → chart(B))
    (hf : ∀ x, f x ∈ sLocalRelativeChartLevel (F := F) (S := S) W B ho hc hn)
    (hg : UniformContinuous g) (M : Ω → ℂ → ℂ)
    (he : ∀ x w (z : ℂ), z.re ∈ B →
      (coord(B, ho, hc, hn) (g x) w).val z = M w z * (coord(B, ho, hc, hn) (f x) w).val z)
    (hb : ∀ a b : ℝ, a ≤ b → Icc a b ⊆ B → ∃ C ≥ (0 : ℝ), ∀ w (z : ℂ), z.re ∈ Icc a b →
      M w z ≠ 0 ∧ ‖(M w z)⁻¹‖ ≤ C) : UniformContinuous f := by
  let j := coord(B, ho, hc, hn)
  with_reducible_and_instances
    exact globalPolarTheta_uniform_on_chart (X := X) (Y := chart(B)) (A := Ω) B
      (sLocalRelativeCharacterLevel (F := F) (S := S) W)
      (sLocalRelativeChartLevel (F := F) (S := S) W B ho hc hn)
      j.toLinearMap (mem_sLocalRelativeChartLevel_iff (F := F) (S := S) W B ho hc hn)
      (sLocalRelativeCharacterLevel_fg (F := F) (S := S) W)
      (fun {_} gen ↦ sLocalRelativeChartLevel_withSeminorms (F := F) (S := S) W B ho hc hn gen)
      f g hf hg M he hb

end ExteriorEstimates

section QuotientMellin

variable {G H : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [CommGroup H] [TopologicalSpace H] [IsTopologicalGroup H]
  [T2Space H] [LocallyCompactSpace H] [SecondCountableTopology H]
variable (m : G →ₜ* ℝ≥0ˣ) (n : H →ₜ* ℝ≥0ˣ)

local notation "KG" => m.toMonoidHom.ker
local notation "KH" => n.toMonoidHom.ker
local notation "twist(" χ ", " z ")" => quasiCharacterNormTwist m.toMonoidHom m.continuous
  ((⟨Circle.coeHom, continuous_subtype_val⟩ : Circle →ₜ* ℂ).comp χ) z

/-- Projecting the compact norm kernel transports the all-weight Mellin transform
continuously to the quotient chart, with the pullback of each normalized character. -/
private theorem globalPolarTheta_quotientMellin
    (hm : IsModulation m) (hn : IsModulation n) (hsur : Surjective n)
    (σ : ℝ≥0ˣ →ₜ* G) (hσ : RightInverse σ m)
    (q : G →ₜ* H) (hq : Surjective q) (hqm : ∀ g, n (q g) = m g)
    (χ : PontryaginDual KH → PontryaginDual H)
    (hχ : ∀ w (k : KH), χ w k.val = w k) (hsec : ∀ w t, χ w (q (σ t)) = 1)
    (μ : Measure G) [μ.IsHaarMeasure] (B : Set ℝ) (ho : IsOpen B) (hc : B.OrdConnected) (hne : B.Nonempty) :
    let j := (existsUnique_relativeCauchyRealization n hn hsur B ho hc hne).exists.choose
    ∃ T : ModulatedExponentialDecay m univ →L[ℂ]
        Completion (InductiveTensor (SchwartzBruhat (PontryaginDual KH)) (SchwartzBergman B)),
      ∀ f w (z : ℂ), z.re ∈ B → (j (T f) w).val z =
        ∫ g, f.val g * twist((χ w).comp q, z) g ∂μ := by
  intro j
  let : CompactSpace KG := isCompact_iff_compactSpace.mp hm.isCompact_ker
  let : CompactSpace KH := isCompact_iff_compactSpace.mp hn.isCompact_ker
  let : T2Space (SchwartzBruhat (PontryaginDual KG)) := schwartzBruhat_t2_of_stages
  let : T2Space (SchwartzBruhat (PontryaginDual KH)) := schwartzBruhat_t2_of_stages
  let : TopologicalSpace.MetrizableSpace (SchwartzBergman B) := (schwartzBergman_frechet B ho hc hne).choose_spec.2.1
  let p := normKernelMap q m.toMonoidHom n.toMonoidHom hqm
  have hp : Surjective p := by
    intro k
    obtain ⟨g, hg⟩ := hq k.val
    exact ⟨⟨g, (hqm g).symm.trans ((congrArg n hg).trans k.property)⟩, Subtype.ext hg⟩
  refine (globalPolarTheta_angularPullback (G := KG) (H := KH) p hp).elim fun P hP ↦ ?_
  refine (existsUnique_modulatedFourierMellin_compactHaar m hm σ hσ μ).exists.elim fun μ₁ heq ↦ ?_
  have hμ₁ := heq.1
  have hμ := heq.2
  let := hμ₁
  refine (modulatedMellin_tensor_equiv m hm hσ.surjective B ho hc hne σ hσ μ₁ μ hμ).elim fun A h ↦ ?_
  refine h.elim fun j₁ h ↦ ?_
  have hj₁ := h.2.1
  have hA := h.2.2
  refine (globalPolarTheta_transportChart B P (fun w ↦ w.comp p) hP j₁ j hj₁
    (existsUnique_relativeCauchyRealization n hn hsur B ho hc hne).exists.choose_spec).elim fun R hR ↦ ?_
  refine (modulatedExponentialDecay_exists_weightMap m univ B 0 (fun _ _ ↦ trivial)).elim fun i hi ↦ ?_
  refine ⟨R.comp (A.toContinuousLinearMap.comp i), fun f w z hz ↦ ?_⟩
  let η := (χ w).comp q
  let c := twist(η, z)
  have hz' := unitaryNormTwist_mem_relativeVerticalStrip m hm B η z hz
  have hsplit (k : KG) (t : ℝ≥0ˣ) :
      c (k.val * σ t) = ((w.comp p) k : ℂ) * ((t.val : ℝ) : ℂ) ^ z := by
    change (η (k.val * σ t) : ℂ) * (((m (k.val * σ t)).val : ℝ) : ℂ) ^ z = _
    rw [map_mul η, show η (σ t) = 1 from hsec w t, mul_one,
      show η k.val = w (p k) from hχ w (p k), map_mul m, show m k.val = 1 from k.property, hσ t, one_mul]
    rfl
  have h := hA (i f) ⟨c, hz'⟩ (w.comp p) z hz hsplit
  change (j (R (A (i f))) w).val z = _
  rw [hR, ← h]
  change (∫ g, (i f).val g * c g ∂μ) = _
  rw [hi, modulationWeight_zero]

end QuotientMellin

local notation "m𝔽" => (⟨ideleClassNorm F, (isProperMap_ideleClassNorm F).continuous⟩ : C𝔽 →ₜ* ℝ≥0ˣ)
local notation "allWeights" => ModulatedExponentialDecay m𝔽 (univ : Set ℝ)
local notation "Jₛ" => SIdeleQuotient F S
local notation "σ𝔽" => (⟨(QuotientGroup.mk' _).comp (canonicalIdeleNormSection F),
  QuotientGroup.continuous_mk.comp (canonicalIdeleNormSection_continuous F)⟩ : ℝ≥0ˣ →ₜ* C𝔽)
local notation "ψ(" w ")" => (existsUnique_sLocalNormSectionCharacter τ(S) hτ(S) w).exists.choose

/-- The Picard-trivial stage gives a norm-preserving quotient of global idele classes.
It sends the global norm section to the chosen local section. -/
private theorem globalPolarTheta_stage_projection
    (hPic : Subsingleton (CommRing.Pic ((S : Set (HeightOneSpectrum (𝓞 F))).integer F))) :
    ∃ q : C𝔽 →ₜ* Jₛ, Surjective q ∧
      (∀ g, mₛ (q g) = m𝔽 g) ∧ (∀ t, q (σ𝔽 t) = τ(S) t) ∧
      ∀ c, q ((sIdeleClassGroup_openEmbedding F S).choose c) = sIdeleClassGroupProjection F S c := by
  let := hPic
  obtain ⟨e, he, hn⟩ := sIdeleClassGroup_equiv_of_classNumberOne F S
  let π : SIdeleClassGroup F S →ₜ* Jₛ := ⟨sIdeleClassGroupProjection F S, (sIdeleClassGroup_projection F S).continuous⟩
  let q := π.comp (⟨e.symm.toMonoidHom, e.symm.continuous⟩ : C𝔽 →ₜ* SIdeleClassGroup F S)
  have hqe (c) : q (e c) = π c := congrArg π (e.symm_apply_apply c)
  refine ⟨q, (sIdeleClassGroup_projection F S).surjective.comp e.symm.surjective, fun g ↦ ?_, fun t ↦ ?_, fun c ↦ ?_⟩
  · exact (sIdeleQuotientNorm_projection F S (e.symm g)).trans
      ((hn (e.symm g)).symm.trans (congrArg (ideleClassNorm F) (e.apply_symm_apply g)))
  · let s := canonicalIdeleNormSection F
    have hi : s t ∈ range (integralIdeleInsertion F S) := by
      apply (mem_range_integralIdeleInsertion F S _).mpr
      intro v _
      have hmem (u : ℝ≥0ˣ) : (s u).val.2 v ∈ v.adicCompletionIntegers F := by
        rw [canonicalIdeleNormSection_finite]
        exact (v.adicCompletionIntegers F).one_mem
      refine ⟨hmem t, ?_⟩
      change ((s t)⁻¹).val.2 v ∈ _
      rw [← map_inv]
      exact hmem t⁻¹
    obtain ⟨u, hu⟩ := hi
    change q (QuotientGroup.mk (s t)) = _
    rw [← hu, sIdeleQuotientNormSection_apply]
    refine (congrArg q (he u).symm).trans ((hqe _).trans ?_)
    exact congrArg (fun g ↦ QuotientGroup.mk (Units.map (adeleProjection F S).toMonoidHom g)) hu
  · obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective c
    rw [(sIdeleClassGroup_openEmbedding F S).choose_spec.2.2, ← he]
    exact hqe _

/-- The global Mellin transform of an all-weight function, expressed in the compact
character coordinates of the local quotient on an exterior strip. -/
private theorem globalPolarTheta_stage_mellin
    (q : C𝔽 →ₜ* Jₛ) (hq : Surjective q) (hnorm : ∀ g, mₛ (q g) = m𝔽 g)
    (hsec : ∀ t, q (σ𝔽 t) = τ(S) t)
    (B : Set ℝ) (ho : IsOpen B) (hc : B.OrdConnected) (hn : B.Nonempty) :
    ∃ T : allWeights →L[ℂ] chart(B), ∀ f w (z : ℂ), z.re ∈ B →
      (coord(B, ho, hc, hn) (T f) w).val z =
        ∫ g, f.val g * ideleClassNormTwist (ψ(w).comp q) z g ∂ideleClassTamagawaMeasure F := by
  let : SecondCountableTopology (IdeleGroup (𝓞 F) F) := idele_secondCountable F
  let : SecondCountableTopology C𝔽 := (ideleGroup_quotient.{_, 0} F).2.2.2.2.1.secondCountableTopology
  let : MeasurableSpace C𝔽 := borel _
  let : BorelSpace C𝔽 := ⟨rfl⟩
  let μ := ideleClassTamagawaMeasure F
  let : μ.IsHaarMeasure := (ideleClassTamagawaMeasure_isWeil F).1
  have hσ : RightInverse σ𝔽 m𝔽 := canonicalIdeleNormSection_rightInverse F
  have hm : IsModulation m𝔽 := ⟨isProperMap_ideleClassNorm F,
    hσ.surjective.exists.mp (exists_ne (1 : ℝ≥0ˣ))⟩
  exact globalPolarTheta_quotientMellin m𝔽 mₛ hm modₛ surjₛ σ𝔽 hσ q hq hnorm
    (fun w ↦ ψ(w)) (fun w k ↦ DFunLike.congr_fun
      (existsUnique_sLocalNormSectionCharacter τ(S) hτ(S) w).exists.choose_spec.1 k)
    (fun w t ↦ (congrArg ψ(w) (hsec t)).trans
      ((existsUnique_sLocalNormSectionCharacter τ(S) hτ(S) w).exists.choose_spec.2 t))
    μ B ho hc hn

local notation "E(" χ ", " z ")" => reciprocalPartialHeckeEulerProduct χ S z *
  (finiteHeckeL_exists_continuation χ).choose z
local notation "extR" => coord(Ioi (1 : ℝ), isOpen_Ioi, ordConnected_Ioi, nonempty_Ioi)
local notation "extL" => coord(Iio (0 : ℝ), isOpen_Iio, ordConnected_Iio, nonempty_Iio)
local notation "Mellin(" f ", " χ ", " z ")" =>
  ∫ g, (f : C𝔽 → ℂ) g * ideleClassNormTwist χ z g ∂ideleClassTamagawaMeasure F

/-- The two global exterior coordinates of a representative of a polar theta function
are evaluations of its single all-weight Mellin transform. -/
private theorem globalPolarTheta_mellin_of_class (f : SchwartzBruhat (Multiplicative 𝔸[F]))
    (k : adelePolarSubspace F) (hk : Q f = Q k.val) (χ : PontryaginDual C𝔽) :
    let g := globalZetaPair χ (Submodule.Quotient.mk f)
    let M := fun z ↦ Mellin(polarTheta k, χ, z)
    EqOn M g.1.val (Complex.re ⁻¹' Ioi 1) ∧ EqOn M g.2.val (Complex.re ⁻¹' Iio 0) := by
  obtain ⟨a, b, hab, -⟩ := globalThetaFourier_weightedInversion (F := F)
  obtain ⟨h₀, hF⟩ := (mem_adelePolarSubspace _).mp k.property
  have h := globalThetaMellinIntegral_eq_continuation_of_vanishing f
    ((hab f).1.symm.trans ((congrArg a hk).trans ((hab k.val).1.trans h₀)))
    ((hab f).2.symm.trans ((congrArg b hk).trans ((hab k.val).2.trans hF)))
  have he (z : ℂ) : Mellin(polarTheta k, χ, z) = globalIdelicZFunction f (ideleClassNormTwist χ z) := by
    refine Eq.trans ?_ (congrFun h _)
    exact integral_congr_ae (.of_forall fun x ↦ congrArg (· * _) (congrArg (fun t ↦ θ t x) hk.symm))
  refine ⟨fun z hz ↦ (he z).trans ((globalZetaPair_mk χ f).1 hz).symm, fun z hz ↦ ?_⟩
  have hdual : dualQuasiCharacter (ideleClassNorm F) (m𝔽).continuous (ideleClassNormTwist χ z) =
      ideleClassNormTwist χ⁻¹ (1-z) := by
    ext1 g
    let n : ℂ := (((ideleClassNorm F g).val : ℝ) : ℂ)
    have hn : n ≠ 0 := Complex.ofReal_ne_zero.mpr (NNReal.coe_ne_zero.mpr (ideleClassNorm F g).ne_zero)
    change n * ideleClassNormTwist χ z g⁻¹ = _
    rw [map_inv]
    change n * ((χ g : ℂ) * n ^ z)⁻¹ = (χ g : ℂ)⁻¹ * n ^ (1-z)
    rw [mul_inv_rev, Complex.cpow_sub 1 z hn, Complex.cpow_one, div_eq_mul_inv]
    ac_rfl
  have hfe := globalIdelicZFunction_functionalEquation f (ideleClassNormTwist χ z)
  rw [hdual] at hfe
  exact (he z).trans (hfe.trans ((globalZetaPair_mk χ f).2 hz).symm)

/-- At every character the two restricted coordinates multiply back to the Mellin
transform of the given polar theta function, independently of its representative. -/
private theorem globalPolarTheta_lift_coordinates (V : OpenSubgroup finiteUnits)
    (W : OpenSubgroup (localUnits(S))) (hD : ∀ v, v.asIdeal ∣ differentIdeal ℤ (𝓞 F) → v ∈ S)
    (q : C𝔽 →ₜ* Jₛ) (hq : ∀ c, q ((sIdeleClassGroup_openEmbedding F S).choose c) = sIdeleClassGroupProjection F S c)
    (h : polarAt(V)) (x : Θₛ) (hx : ∃ f : adelePolarSubspace F,
      polarTheta f = h.val.val.val ∧ sLocalThetaToGlobal F S x = Q f.val) (w : Ω) :
    let χ := ψ(w).comp q
    let p := restrictAt(S, W) (U(S) x)
    (∀ z : ℂ, 1 < z.re → Mellin(h.val.val.val, χ, z) = E(χ, z) * (extR p.1 w).val z) ∧
      ∀ z : ℂ, z.re < 0 → Mellin(h.val.val.val, χ, z) = E(χ⁻¹, 1-z) * (extL p.2 w).val z := by
  intro χ p
  refine hx.elim fun k hrep ↦ ?_
  have hk := hrep.1
  have hxk := hrep.2
  refine ((LinearMap.ker (sLocalAdelicTheta F S)).mkQ_surjective x).elim fun f hf ↦ ?_
  let t := sAdeleSchwartzToGlobal F S f
  have ht : Q t = Q k.val := (congrArg (sLocalThetaToGlobal F S) hf).trans hxk
  have hpair := globalPolarTheta_mellin_of_class t k ht χ
  refine ((sLocal_character_extension_iff (F := F) (S := S) ψ(w) χ).mp (fun c ↦ congrArg ψ(w) (hq c))).elim fun hu hr ↦ ?_
  have he := globalZetaPair_stage_coordinates (F := F) (S := S) χ hu ψ(w) hr hD f
  let coords (v : Θₛ) := (coord₊ (U(S) v).1 w, coord₋ (U(S) v).2 w)
  have hU : coords x = sLocalZetaPair ψ(w) (Submodule.Quotient.mk f) :=
    (congrArg coords hf.symm).trans ((existsUnique_sLocalRelativeZetaPair τ(S) hτ(S)).exists.choose_spec f w)
  have hres := (sLocalRelativeZetaMatching_exterior_isInducing τ(S) hτ(S) W).choose_spec.1 (U(S) x) w
  constructor
  · intro z hz
    refine (congrArg (fun v : C𝔽 → ℂ ↦ Mellin(v, χ, z)) hk.symm).trans ?_
    exact ((hpair.1 hz).trans (he.1 hz)).trans (congrArg (E(χ, z) * ·)
      ((congrArg (fun a : SchwartzBergman I₊ × SchwartzBergman I₋ ↦ a.1.val z) hU.symm).trans
        (hres.1 hz).symm))
  · intro z hz
    refine (congrArg (fun v : C𝔽 → ℂ ↦ Mellin(v, χ, z)) hk.symm).trans ?_
    exact ((hpair.2 hz).trans (he.2 hz)).trans (congrArg (E(χ⁻¹, 1-z) * ·)
      ((congrArg (fun a : SchwartzBergman I₊ × SchwartzBergman I₋ ↦ a.2.val z) hU.symm).trans
        (hres.2 hz).symm))

/-- A strip coordinate supported on a set of labels retains that support after restriction. -/
private theorem globalPolarTheta_support_of_restriction {A : Type*} {B₀ B₁ : Set ℝ}
    {Λ : Set A} (u : A → SchwartzBergman B₀) (v : A → SchwartzBergman B₁)
    (h : ∀ w, EqOn (v w).val (u w).val (Complex.re ⁻¹' B₁)) (hu : ∀ w ∉ Λ, u w = 0) :
    ∀ w ∉ Λ, v w = 0 := by
  intro w hw
  apply Subtype.ext
  funext z
  by_cases hz : z.re ∈ B₁
  · exact (h w hz).trans (congrArg (fun f : SchwartzBergman B₀ ↦ f.val z) (hu w hw))
  · exact (v w).property.1 hz

/-- Exterior restriction preserves vanishing of every off-level character. -/
private theorem globalPolarTheta_restricted_support (W : OpenSubgroup (localUnits(S))) (x : pairs)
    (hx : x.1 ∈ rightAt(S, W) ∧ x.2 ∈ leftAt(S, W)) :
    let p := restrictAt(S, W) x
    p.1 ∈ sLocalRelativeChartLevel (F := F) (S := S) W (Ioi (1 : ℝ)) isOpen_Ioi ordConnected_Ioi nonempty_Ioi ∧
      p.2 ∈ sLocalRelativeChartLevel (F := F) (S := S) W (Iio (0 : ℝ)) isOpen_Iio ordConnected_Iio nonempty_Iio := by
  intro p
  have hr := (sLocalRelativeZetaMatching_exterior_isInducing τ(S) hτ(S) W).choose_spec.1 x
  constructor
  · apply (mem_sLocalRelativeChartLevel_iff (F := F) (S := S) W (Ioi (1 : ℝ))
      isOpen_Ioi ordConnected_Ioi nonempty_Ioi p.1).mpr
    exact globalPolarTheta_support_of_restriction (coord₊ x.1) (extR p.1) (fun w ↦ (hr w).1)
      ((mem_sLocalRelativeChartLevel_iff (F := F) (S := S) W I₊
        isOpen_Ioi ordConnected_Ioi nonempty_Ioi x.1).mp hx.1)
  · apply (mem_sLocalRelativeChartLevel_iff (F := F) (S := S) W (Iio (0 : ℝ))
      isOpen_Iio ordConnected_Iio nonempty_Iio p.2).mpr
    exact globalPolarTheta_support_of_restriction (coord₋ x.2) (extL p.2) (fun w ↦ (hr w).2)
      ((mem_sLocalRelativeChartLevel_iff (F := F) (S := S) W I₋
        isOpen_Iio ordConnected_Iio nonempty_Iio x.2).mp hx.2)

/-- On the two exterior half-planes the local pair of a lifted polar class is
uniformly continuous in its global all-weight theta function. These are the
joint exterior estimates of p. 220, after division by the exterior Euler products
on the right and on the reflected left. -/
private theorem globalPolarTheta_fixedLevel_exterior (V : OpenSubgroup finiteUnits)
    (W : OpenSubgroup (localUnits(S)))
    (hPic : Subsingleton (CommRing.Pic ((S : Set (HeightOneSpectrum (𝓞 F))).integer F)))
    (hD : ∀ v, v.asIdeal ∣ differentIdeal ℤ (𝓞 F) → v ∈ S)
    (hV : outsideIntegralIdeleUnits F S ≤ V.toSubgroup.map (finiteUnits).subtype)
    (lift : polarAt(V) → Θₛ)
    (hlift : ∀ h, ∃ f : adelePolarSubspace F,
      polarTheta f = h.val.val.val ∧ sLocalThetaToGlobal F S (lift h) = Q f.val)
    (_hsupport : ∀ h, (U(S) (lift h)).1 ∈ rightAt(S, W) ∧ (U(S) (lift h)).2 ∈ leftAt(S, W)) :
    UniformContinuous (fun h ↦ restrictAt(S, W) (U(S) (lift h))) := by
  -- The containment was used to construct the lift. Its class and support suffice here.
  clear hV
  refine (globalPolarTheta_stage_projection (F := F) (S := S) hPic).elim fun q hq ↦ ?_
  let p (h : polarAt(V)) := restrictAt(S, W) (U(S) (lift h))
  have hp (h : polarAt(V)) := globalPolarTheta_restricted_support (F := F) (S := S) W (U(S) (lift h)) (_hsupport h)
  have he (h : polarAt(V)) := globalPolarTheta_lift_coordinates (F := F) (S := S) V W hD q hq.2.2.2 h (lift h) (hlift h)
  have hval : UniformContinuous (fun h : polarAt(V) ↦ (h.val.val : allWeights)) :=
    uniformContinuous_subtype_val.comp uniformContinuous_subtype_val
  refine (globalPolarTheta_stage_mellin (F := F) (S := S) q hq.1 hq.2.1 hq.2.2.1
    (Ioi (1 : ℝ)) isOpen_Ioi ordConnected_Ioi nonempty_Ioi).elim fun R hR ↦ ?_
  refine (globalPolarTheta_stage_mellin (F := F) (S := S) q hq.1 hq.2.1 hq.2.2.1
    (Iio (0 : ℝ)) isOpen_Iio ordConnected_Iio nonempty_Iio).elim fun L hL ↦ ?_
  let χ (w : Ω) := ψ(w).comp q
  refine UniformContinuous.prodMk (f₁ := fun h ↦ (p h).1) (f₂ := fun h ↦ (p h).2) ?_ ?_
  · apply globalPolarTheta_uniform_of_multiplier (F := F) (S := S) W (Ioi (1 : ℝ)) isOpen_Ioi ordConnected_Ioi nonempty_Ioi
      (fun h ↦ (p h).1) (fun h ↦ R h.val.val) (fun h ↦ (hp h).1) (R.uniformContinuous.comp hval)
      (fun w z ↦ E(χ w, z)) (fun h w z hz ↦ (hR h.val.val w z hz).trans ((he h w).1 z hz))
    intro a b hab hsub
    have ha : 1 < a := hsub (left_mem_Icc.mpr hab)
    exact ⟨‖E((1 : PontryaginDual C𝔽), (a : ℂ))‖, norm_nonneg _, fun w z hz ↦
      globalZetaPair_exteriorEuler_inv_le_untwisted (S := S) (χ w) a ha z hz.1⟩
  · apply globalPolarTheta_uniform_of_multiplier (F := F) (S := S) W (Iio (0 : ℝ)) isOpen_Iio ordConnected_Iio nonempty_Iio
      (fun h ↦ (p h).2) (fun h ↦ L h.val.val) (fun h ↦ (hp h).2) (L.uniformContinuous.comp hval)
      (fun w z ↦ E((χ w)⁻¹, 1-z)) (fun h w z hz ↦ (hL h.val.val w z hz).trans ((he h w).2 z hz))
    intro a b hab hsub
    have hb : b < 0 := hsub (right_mem_Icc.mpr hab)
    refine ⟨‖E((1 : PontryaginDual C𝔽), ((1-b : ℝ) : ℂ))‖, norm_nonneg _, fun w z hz ↦
      globalZetaPair_exteriorEuler_inv_le_untwisted (S := S) (χ w)⁻¹ (1-b) (by linarith only [hb]) (1-z) ?_⟩
    rw [Complex.sub_re, Complex.one_re]
    exact sub_le_sub_left hz.2 1

end FixedLevelExterior

/-- Uniform control after restriction implies uniform control in the source of
an embedded linear pair, on each matching level where restriction induces the topology. -/
private theorem globalPolarTheta_fixedLevel_uniformLift
    {X A B C D : Type*} [UniformSpace X]
    [AddCommGroup A] [Module ℂ A] [UniformSpace A] [IsUniformAddGroup A]
    [AddCommGroup B] [Module ℂ B] [UniformSpace B] [IsUniformAddGroup B]
    [AddCommGroup C] [Module ℂ C] [UniformSpace C] [IsUniformAddGroup C]
    [AddCommGroup D] [Module ℂ D] [UniformSpace D] [IsUniformAddGroup D]
    (u : A →L[ℂ] B × C) (r : B × C →L[ℂ] D)
    (M : Submodule ℂ (B × C)) (N : Submodule ℂ B) (P : Submodule ℂ C)
    (hu : IsClosedEmbedding u) (hm : u.toLinearMap.range = M)
    (hr : IsInducing (fun y : {y : B × C | y ∈ M ∧ y.1 ∈ N ∧ y.2 ∈ P} ↦ r y.val))
    (lift : X → A) (hp : ∀ x, (u (lift x)).1 ∈ N ∧ (u (lift x)).2 ∈ P)
    (he : UniformContinuous (fun x ↦ r (u (lift x)))) : UniformContinuous lift := by
  let L := M ⊓ N.prod P
  let : IsUniformAddGroup L := IsUniformAddGroup.comap L.subtype
  let f (x : X) : L := ⟨u (lift x), hm.le ⟨lift x, rfl⟩, hp x⟩
  have hi : IsUniformInducing (r.toLinearMap.comp L.subtype) :=
    AddMonoidHom.isUniformInducing_of_isInducing (f := r.toLinearMap.comp L.subtype) hr
  have hf : UniformContinuous f := hi.uniformContinuous_iff.mpr he
  exact (AddMonoidHom.isUniformInducing_of_isInducing (f := u) hu.isInducing).uniformContinuous_iff.mpr
    (uniformContinuous_subtype_val.comp hf)

/-- A Cauchy filter of polar functions with uniformly continuous local lifts
converges to an inserted theta class. Point evaluation identifies its function,
and the two continuous zero-orbit functionals identify it as polar. -/
private theorem globalPolarTheta_fixedLevel_of_uniformLift (V : OpenSubgroup finiteUnits)
    (lift : polarAt(V) → Θₛ)
    (hlift : ∀ h, ∃ f : adelePolarSubspace F,
      polarTheta f = h.val.val.val ∧ sLocalThetaToGlobal F S (lift h) = Q f.val)
    (hu : @UniformContinuous _ _ _ (IsTopologicalAddGroup.rightUniformSpace Θₛ) lift) :
    IsClosed polarAt(V) := by
  let : UniformSpace Θₛ := IsTopologicalAddGroup.rightUniformSpace _
  let : CompleteSpace Θₛ := sLocalAdelicThetaSpace_complete
  apply isClosed_of_closure_subset
  intro h hh
  let l := comap (Subtype.val : polarAt(V) → _) (𝓝 h)
  have : NeBot l := mem_closure_iff_comap_neBot.mp hh
  have ht : Tendsto (Subtype.val : polarAt(V) → _) l (𝓝 h) := tendsto_comap
  have hc : Cauchy l := isUniformEmbedding_subtype_val.isUniformInducing.cauchy_map_iff.mp ht.cauchy_map
  obtain ⟨x, hx⟩ := cauchy_map_iff_exists_tendsto.mp (hc.map hu)
  let i := sLocalThetaToGlobal F S
  have hi : Tendsto (i ∘ lift) l (𝓝 (i x)) := sLocalThetaToGlobal_continuous.continuousAt.tendsto.comp hx
  obtain ⟨f, hf⟩ := (LinearMap.ker (adelicThetaLinearMap F)).mkQ_surjective (i x)
  obtain ⟨a, b, hab, -⟩ := globalThetaFourier_weightedInversion (F := F)
  have hzero (d : GlobalAdelicThetaSpace F →L[ℂ] ℂ)
      (hd : ∀ k : adelePolarSubspace F, d (Q k.val) = 0) :
      d (Q f) = 0 := by
    rw [hf]
    apply tendsto_nhds_unique (d.continuous.continuousAt.tendsto.comp hi)
    apply tendsto_const_nhds.congr
    intro y
    obtain ⟨k, -, hk⟩ := hlift y
    exact (congrArg d hk |>.trans (hd k)).symm
  have hf₀ : f ∈ adelePolarSubspace F := (mem_adelePolarSubspace _).mpr
    ⟨(hab f).1.symm.trans (hzero a fun k ↦
        (hab k.val).1.trans ((mem_adelePolarSubspace _).mp k.property).1),
      (hab f).2.symm.trans (hzero b fun k ↦
        (hab k.val).2.trans ((mem_adelePolarSubspace _).mp k.property).2)⟩
  refine ⟨⟨f, hf₀⟩, funext fun g ↦ ?_⟩
  have hev : Continuous (fun y : GlobalAdelicThetaSpace F ↦ θ y g) :=
    (LinearMap.ker (adelicThetaLinearMap F)).isQuotientMap_mkQ.continuous_iff.mpr (adelicTheta_eval_continuous g)
  change θ (Q f) g = h.val.val g
  rw [hf]
  apply tendsto_nhds_unique (hev.continuousAt.tendsto.comp hi)
  let m := (⟨ideleClassNorm F, (isProperMap_ideleClassNorm F).continuous⟩ : C𝔽 →ₜ* ℝ≥0ˣ)
  let : SecondCountableTopology (IdeleGroup (𝓞 F) F) := idele_secondCountable F
  let : SecondCountableTopology C𝔽 := (ideleGroup_quotient.{_, 0} F).2.2.2.2.1.secondCountableTopology
  have heval : Continuous (fun h : ↥(globalFiniteUnitDecayLevel V) ↦ h.val.val g) :=
    (continuous_modulatedExponentialDecay_eval m univ univ_nonempty g).comp
      (continuous_subtype_val (p := fun z ↦ z ∈ globalFiniteUnitDecayLevel V))
  apply (heval.continuousAt.tendsto.comp ht).congr
  intro y
  obtain ⟨k, hk, hi⟩ := hlift y
  exact (congrFun hk g).symm.trans (congrArg (fun z ↦ θ z g) hi.symm)

/-- At a common character level Corollary 6.1.1.2 lifts uniform control from the
exterior pair to the local theta quotient. -/
private theorem globalPolarTheta_fixedLevel_localUniform {X : Type*} [UniformSpace X]
    (W : OpenSubgroup (localUnits(S))) (lift : X → Θₛ)
    (hp : ∀ x, (U(S) (lift x)).1 ∈ rightAt(S, W) ∧ (U(S) (lift x)).2 ∈ leftAt(S, W))
    (he : UniformContinuous (fun x ↦ restrictAt(S, W) (U(S) (lift x)))) :
    @UniformContinuous _ _ _ (IsTopologicalAddGroup.rightUniformSpace Θₛ) lift := by
  let : UniformSpace Θₛ := IsTopologicalAddGroup.rightUniformSpace _
  let : IsUniformAddGroup Θₛ := isUniformAddGroup_of_addCommGroup
  exact globalPolarTheta_fixedLevel_uniformLift (U(S)) restrictAt(S, W)
    (sLocalRelativeZetaMatching τ(S) hτ(S)) (rightAt(S, W)) (leftAt(S, W))
    (sLocalRelativeZetaPair_isClosedEmbedding τ(S) hτ(S)) (sLocalRelativeZetaPair_range τ(S) hτ(S))
    (sLocalRelativeZetaMatching_exterior_isInducing τ(S) hτ(S) W).choose_spec.2 lift hp he

/-- Paper: Theorem 4.4.1.6(2), p. 218.
The two-moment theta image is closed in the all-weight function space at each open
finite-unit level. -/
theorem globalPolarTheta_fixedLevel_isClosed (V : OpenSubgroup finiteUnits) :
    IsClosed {h : ↥(globalFiniteUnitDecayLevel V) | h.val.val ∈ Set.range polarTheta} := by
  obtain ⟨S, hPic, hD, hV⟩ := globalPolarTheta_fixedLevel_places V
  let units := globalPolarTheta_fixedLevel_localUnits (F := F) (S := S) V
  let W := units.choose
  let f (h : polarAt(V)) : adelePolarSubspace F := h.property.choose
  have hf (h : polarAt(V)) : polarTheta (f h) = h.val.val.val := h.property.choose_spec
  let get (h : polarAt(V)) := globalPolarTheta_fixedLevel_lift (S := S) V hPic hV h (f h) (hf h)
  let lift (h : polarAt(V)) : SLocalAdelicThetaSpace F S :=
    (LinearMap.ker (sLocalAdelicTheta F S)).mkQ (get h).choose
  have hlift (h : polarAt(V)) := And.intro (hf h) (get h).choose_spec.1
  have hrep (h : polarAt(V)) : ∃ k : adelePolarSubspace F,
      polarTheta k = h.val.val.val ∧ sLocalThetaToGlobal F S (lift h) = Q k.val := ⟨f h, hlift h⟩
  have hfix (h : polarAt(V)) := globalPolarTheta_fixedLevel_localFix (F := F) (S := S) V W
    units.choose_spec (get h).choose (get h).choose_spec.2
  have hp (h : polarAt(V)) := globalPolarTheta_fixedLevel_vanishing (F := F) (S := S) W (get h).choose (hfix h)
  exact globalPolarTheta_fixedLevel_of_uniformLift V lift hrep
    (globalPolarTheta_fixedLevel_localUniform W lift hp
      (globalPolarTheta_fixedLevel_exterior V W hPic hD hV lift hrep hp))

end RiemannMasullo
