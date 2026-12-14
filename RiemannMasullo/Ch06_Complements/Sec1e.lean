module

public import RiemannMasullo.Ch06_Complements.Sec1d

import RiemannMasullo.ForMathlib.Analysis.Complex.PhragmenLindelof
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Data.Set.FiniteExhaustion
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import RiemannMasullo.ForMathlib.Analysis.LocallyConvex.FrechetProjections
import RiemannMasullo.ForMathlib.Analysis.LocallyConvex.Completion

/-! # Closed embedding and exterior restriction

Masullo, §6.1, pp. 293–297. -/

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

local notation "twist(" χ ", " s ")" => quasiCharacterNormTwist (sIdeleQuotientNorm F S) (mₛ).continuous
  ((⟨Circle.coeHom, continuous_subtype_val⟩ : Circle →ₜ* ℂ).comp (χ)) (s)

variable (τ : ℝ≥0ˣ →ₜ* SIdeleQuotient F S) (hτ : RightInverse τ (sIdeleQuotientNorm F S))

local notation "liftχ(" ω ")" => (existsUnique_sLocalNormSectionCharacter τ hτ (ω)).exists.choose
local notation "ρ(" ω ", " s ")" => sLocalRhoFactor (F := F) (S := S) (twist(liftχ(ω), s))

local notation "finiteUnits" => (v : S) →
  (Submonoid.ofClass (HeightOneSpectrum.adicCompletionIntegers F v.val)).units

section RelativePairEmbedding

section FrechetProjections

private theorem schwartz_frechet_of_fg {D : Type*} [CommGroup D] [TopologicalSpace D] [DiscreteTopology D]
    (h : Group.FG D) : IsFrechetTVS (SchwartzBruhat D) := by
  obtain ⟨n, ⟨gen⟩⟩ := Group.fg_iff_nonempty_finite_generators.mp h
  exact (exists_characterStage_wordLength_seminorms gen).elim fun p hp ↦ schwartz_word_frechet hp.1

private theorem completedInductive_frechet {A B : Type*}
    [AddCommGroup A] [Module ℂ A] [TopologicalSpace A] [PolynormableSpace ℂ A] [T2Space A]
    [AddCommGroup B] [Module ℂ B] [TopologicalSpace B] [PolynormableSpace ℂ B] [T2Space B]
    (hA : IsFrechetTVS A) (hB : IsFrechetTVS B) :
    IsFrechetTVS (Completion (InductiveTensor A B)) := by
  let T := InductiveTensor A B
  let P := ProjectiveTensor A B
  let : TopologicalSpace.MetrizableSpace A := hA.2.2.1
  let : TopologicalSpace.MetrizableSpace B := hB.2.2.1
  obtain ⟨U,hU⟩ := (𝓝 (0:A)).exists_antitone_basis
  obtain ⟨V,hV⟩ := (𝓝 (0:B)).exists_antitone_basis
  let : (𝓝 (0:P)).IsCountablyGenerated := (projectiveTensor_zero_basis hU.1 hV.1).isCountablyGenerated
  have e := inductiveTensor_to_projectiveTensor_of_frechet hA hB
  let : (𝓝 (0:T)).IsCountablyGenerated := by
    rw [e.isInducing.nhds_eq_comap]
    exact Filter.comap.isCountablyGenerated (𝓝 (0:P)) _
  let : (uniformity T).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  let : T2Space P := projectiveTensor_t2
  let : T2Space T := e.isEmbedding.t2Space
  let : MetricSpace T := UniformSpace.metricSpace T
  let : PolynormableSpace ℂ (Completion T) := polynormableSpace_completion
  refine ⟨inferInstance, inferInstance, inferInstance, ?_⟩
  rw [IsUniformAddGroup.rightUniformSpace_eq]
  infer_instance

private theorem isFrechetTVS_range_of_leftInverse {X Y : Type*}
    [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
    (I : X →L[ℂ] Y) (R : Y →L[ℂ] X) (h : LeftInverse R I) (hX : IsFrechetTVS X) :
    IsFrechetTVS (I.comp R).toLinearMap.range := by
  let W := (I.comp R).toLinearMap.range
  let A := I.codRestrict W (fun x ↦ ⟨I x, congrArg I (h x)⟩)
  let B := R.comp W.subtypeL
  have hBA (x : X) : B (A x) = x := h x
  have hAB (y : W) : A (B y) = y := by
    apply Subtype.ext
    obtain ⟨x, hx⟩ := y.property
    change I (R y.val) = y.val
    exact (congrArg (fun v : Y ↦ I (R v)) hx.symm).trans ((congrArg I (h (R x))).trans hx)
  let e : W ≃L[ℂ] X := ContinuousLinearEquiv.equivOfInverse B A hAB hBA
  exact isFrechetTVS_of_closedEmbedding e.toContinuousLinearMap e.toHomeomorph.isClosedEmbedding hX

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  (m : G →ₜ* ℝ≥0ˣ) (hm : IsModulation m) (hsurj : Surjective m)
  (B : Set ℝ) (ho : IsOpen B) (hc : B.OrdConnected) (hn : B.Nonempty)

local notation "K" => m.toMonoidHom.ker
local notation "Γ" => PontryaginDual K
local notation "T" => Completion (InductiveTensor (SchwartzBruhat Γ) (SchwartzBergman B))
local notation "coords" => (existsUnique_relativeCauchyRealization m hm hsurj B ho hc hn).exists.choose

private theorem relativeChart_projection (L : Subgroup Γ) (hL : L.FG) :
    ∃ P : T →L[ℂ] T, IsFrechetTVS P.toLinearMap.range ∧
      ∀ x w, coords (P x) w = @ite _ (w ∈ L) (Classical.propDecidable _) (coords x w) 0 := by
  classical
  let : CompactSpace K := isCompact_iff_compactSpace.mp hm.isCompact_ker
  let : SecondCountableTopology K := TopologicalSpace.Subtype.secondCountableTopology _
  let : SecondCountableTopology Circle := inferInstanceAs (SecondCountableTopology (Metric.sphere (0 : ℂ) 1))
  let : SecondCountableTopology Γ := (ContinuousMonoidHom.isEmbedding_toContinuousMap K Circle).secondCountableTopology
  let : T2Space (SchwartzBruhat Γ) := schwartzBruhat_t2_of_stages
  let : T2Space (SchwartzBruhat L) := schwartzBruhat_t2_of_stages
  let : TopologicalSpace.MetrizableSpace (SchwartzBergman B) := (schwartzBergman_frechet B ho hc hn).2.2.1
  let : PolynormableSpace ℂ T := polynormableSpace_completion
  let : IsTopologicalAddGroup T := PolynormableSpace.isTopologicalAddGroup ℂ _
  have hF := schwartz_frechet_of_fg ((Group.fg_iff_subgroup_fg L).mpr hL)
  have hT := completedInductive_frechet hF (schwartzBergman_frechet B ho hc hn)
  refine (chart_angular_restriction m hm L).elim fun R hR ↦ ?_
  refine (exists_characterStage_zeroExtension m hm hsurj L hL).elim fun I hI ↦ ?_
  have hr : LeftInverse R I := fun x ↦ (SchwartzBruhat.toSubmodule L).injective
    (Subtype.ext (funext fun w ↦ (hR (I x) w).trans ((hI.2 x).1 w)))
  have hIR (x : SchwartzBruhat Γ) (w : Γ) : I (R x) w = if w ∈ L then x w else 0 := by
    split_ifs with h
    · exact ((hI.2 _).1 ⟨w,h⟩).trans (hR x ⟨w,h⟩)
    · exact (hI.2 _).2 w h
  refine (completedTensor_left_retract I R hr (L : Set Γ) (fun x w ↦ x w)
    hIR coords (existsUnique_relativeCauchyRealization m hm hsurj B ho hc hn).exists.choose_spec).elim
    fun i h ↦ h.elim fun r he ↦ ?_
  exact ⟨i.comp r, isFrechetTVS_range_of_leftInverse i r he.1 hT, he.2.2⟩

end FrechetProjections

section ChartProjectionChain

private theorem fg_subgroup_chain {D : Type*} [Group D] [Countable D] :
    ∃ L : ℕ → Subgroup D, Monotone L ∧ (∀ n, (L n).FG) ∧
      ∀ Λ : Subgroup D, Λ.FG → ∃ n, Λ ≤ L n := by
  classical
  let E := Set.Countable.finiteExhaustion (Set.to_countable (univ : Set D))
  let L (n : ℕ) := Subgroup.closure (E n)
  refine ⟨L, fun _ _ h ↦ Subgroup.closure_mono (E.mono h),
    fun n ↦ (L n).fg_iff.mpr ⟨E n, rfl, E.finite n⟩, ?_⟩
  intro Λ hΛ
  obtain ⟨t, ht, hfin⟩ := Λ.fg_iff.mp hΛ
  let : TopologicalSpace D := ⊥
  let : DiscreteTopology D := ⟨rfl⟩
  obtain ⟨J, hJ⟩ := hfin.isCompact.elim_finite_subcover E (fun _ ↦ isOpen_discrete _) (by simp)
  refine ⟨J.sup id, ht ▸ Subgroup.closure_mono ?_⟩
  intro x hx
  obtain ⟨j, hj, h⟩ := mem_iUnion₂.mp (hJ hx)
  exact E.mono (Finset.le_sup (f := id) hj) h

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  (m : G →ₜ* ℝ≥0ˣ) (hm : IsModulation m) (hsurj : Surjective m)

local notation "K" => m.toMonoidHom.ker
local notation "Γ" => PontryaginDual K

private theorem projection_chain_of_fg_support {D B W : Type*} [Group D] [Zero B]
    [AddCommGroup W] [Module ℂ W] [TopologicalSpace W]
    (j : W → D → B) (hj : Injective j) (L : ℕ → Subgroup D) (hL : Monotone L)
    (hstage : ∀ n, ∃ Q : W →L[ℂ] W, IsFrechetTVS Q.toLinearMap.range ∧
      ∀ a w, j (Q a) w = @ite _ (w ∈ L n) (Classical.propDecidable _) (j a w) 0)
    (hsupport : ∀ a, ∃ n, ∀ w ∉ L n, j a w = 0) :
    ∃ Q : ℕ → W →L[ℂ] W, (∀ n, IsFrechetTVS (Q n).toLinearMap.range) ∧
      (∀ n a w, j (Q n a) w = @ite _ (w ∈ L n) (Classical.propDecidable _) (j a w) 0) ∧
      (∀ n k, n ≤ k → ∀ a, Q k (Q n a) = Q n a) ∧ ∀ a, ∃ n, ∀ k ≥ n, Q k a = a := by
  choose Q hF hQ using hstage
  refine ⟨Q, hF, hQ, fun n k hnk a ↦ hj (funext fun w ↦ ?_), fun a ↦ ?_⟩
  · refine (hQ k (Q n a) w).trans ?_
    by_cases hw : w ∈ L k
    · exact ite_eq_left hw
    · have hwn : w ∉ L n := fun h ↦ hw (hL hnk h)
      exact (ite_eq_right hw).trans ((hQ n a w).trans (ite_eq_right hwn)).symm
  · obtain ⟨n, hn⟩ := hsupport a
    refine ⟨n, fun k hnk ↦ hj (funext fun w ↦ ?_)⟩
    by_cases hw : w ∈ L k
    · exact (hQ k a w).trans (ite_eq_left hw)
    · exact ((hQ k a w).trans (ite_eq_right hw)).trans (hn w (fun h ↦ hw (hL hnk h))).symm

private theorem relativeChart_projection_chain (L : ℕ → Subgroup Γ) (hL : Monotone L)
    (hfg : ∀ n, (L n).FG) (hcover : ∀ Λ : Subgroup Γ, Λ.FG → ∃ n, Λ ≤ L n)
    (B : Set ℝ) (ho : IsOpen B) (hc : B.OrdConnected) (hn : B.Nonempty) :
    let W := Completion (InductiveTensor (SchwartzBruhat Γ) (SchwartzBergman B))
    let j := (existsUnique_relativeCauchyRealization m hm hsurj B ho hc hn).exists.choose
    Injective j → ∃ Q : ℕ → W →L[ℂ] W,
      (∀ n, IsFrechetTVS (Q n).toLinearMap.range) ∧
      (∀ n a w, j (Q n a) w = @ite _ (w ∈ L n) (Classical.propDecidable _) (j a w) 0) ∧
      (∀ n k, n ≤ k → ∀ a, Q k (Q n a) = Q n a) ∧
      ∀ a, ∃ n, ∀ k ≥ n, Q k a = a := by
  intro W j hj
  refine projection_chain_of_fg_support j hj L hL (fun n ↦ relativeChart_projection m hm hsurj B ho hc hn (L n) (hfg n)) ?_
  intro a
  refine (exists_relativeCauchy_characterStage m hm hsurj B ho hc hn a).elim fun Λ hΛ ↦ ?_
  refine hΛ.elim fun hf hzero ↦ ?_
  refine hzero.elim fun _ h ↦ ?_
  refine (hcover Λ hf).elim fun n hn ↦ ⟨n, fun w hw ↦ ?_⟩
  exact relativeBergman_ext (fun s hs ↦ (h.2.2 s hs).2 w (fun h ↦ hw (hn h)))

end ChartProjectionChain

section ChartPairTopology

private theorem barrelled_pair {A B : Type*}
    [AddCommGroup A] [Module ℂ A] [TopologicalSpace A] [IsTopologicalAddGroup A] [BarrelledSpace ℂ A]
    [AddCommGroup B] [Module ℂ B] [TopologicalSpace B] [IsTopologicalAddGroup B] [BarrelledSpace ℂ B] :
    BarrelledSpace ℂ (A × B) := by
  refine ⟨fun p hp ↦ ?_⟩
  let L := LinearMap.inl ℂ A B
  let R := LinearMap.inr ℂ A B
  have hL : Continuous L := continuous_id.prodMk continuous_const
  have hR : Continuous R := continuous_const.prodMk continuous_id
  have hql := BarrelledSpace.continuous_of_lowerSemicontinuous (p.comp L) (hp.comp hL)
  have hqr := BarrelledSpace.continuous_of_lowerSemicontinuous (p.comp R) (hp.comp hR)
  let q := (p.comp L).comp (LinearMap.fst ℂ A B) + (p.comp R).comp (LinearMap.snd ℂ A B)
  have hq : Continuous q := (hql.comp continuous_fst).add (hqr.comp continuous_snd)
  refine Seminorm.continuous_of_le hq fun y ↦ ?_
  have hy : L y.1 + R y.2 = y := by simp [L, R]
  calc
    p y = p (L y.1 + R y.2) := congrArg p hy.symm
    _ ≤ q y := map_add_le_add p (L y.1) (R y.2)

private theorem frechet_product {A B : Type*}
    [AddCommGroup A] [Module ℂ A] [TopologicalSpace A]
    [AddCommGroup B] [Module ℂ B] [TopologicalSpace B]
    (hA : IsFrechetTVS A) (hB : IsFrechetTVS B) : IsFrechetTVS (A × B) := by
  obtain ⟨ha, hapa, hma, hca⟩ := hA
  obtain ⟨hb, hapb, hmb, hcb⟩ := hB
  let : UniformSpace A := IsTopologicalAddGroup.rightUniformSpace A
  let : UniformSpace B := IsTopologicalAddGroup.rightUniformSpace B
  let : IsUniformAddGroup A := isUniformAddGroup_of_addCommGroup
  let : IsUniformAddGroup B := isUniformAddGroup_of_addCommGroup
  let : CompleteSpace A := hca
  let : CompleteSpace B := hcb
  refine ⟨inferInstance, inferInstance, inferInstance, ?_⟩
  rw [IsUniformAddGroup.rightUniformSpace_eq]
  infer_instance

private theorem frechet_submodule_product {A B : Type*}
    [AddCommGroup A] [Module ℂ A] [TopologicalSpace A] [IsTopologicalAddGroup A]
    [AddCommGroup B] [Module ℂ B] [TopologicalSpace B] [IsTopologicalAddGroup B]
    (P : Submodule ℂ A) (Q : Submodule ℂ B) (hP : IsFrechetTVS P) (hQ : IsFrechetTVS Q) :
    IsFrechetTVS (P.prod Q : Submodule ℂ (A × B)) := by
  let E := P.prodEquiv Q
  have h₁ : Continuous E := ((continuous_fst.comp continuous_subtype_val).subtype_mk
    (fun x : P.prod Q ↦ x.property.1)).prodMk ((continuous_snd.comp continuous_subtype_val).subtype_mk
    (fun x : P.prod Q ↦ x.property.2))
  have h₂ : Continuous E.symm :=
    ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)).subtype_mk
      (fun x : P × Q ↦ ⟨x.1.property, x.2.property⟩)
  let e : P.prod Q ≃L[ℂ] P × Q := ⟨E, h₁, h₂⟩
  exact isFrechetTVS_of_closedEmbedding e.toContinuousLinearMap e.toHomeomorph.isClosedEmbedding
    (frechet_product hP hQ)

end ChartPairTopology

private theorem frechet_submodule_intersect_closed {Y : Type*} [AddCommGroup Y] [Module ℂ Y]
    [TopologicalSpace Y] [IsTopologicalAddGroup Y] (F U : Submodule ℂ Y)
    (hF : IsFrechetTVS F) (hU : IsClosed (U : Set Y)) : IsFrechetTVS (F ⊓ U : Submodule ℂ Y) := by
  let i := Submodule.inclusion (show F ⊓ U ≤ F from inf_le_left)
  have he : IsEmbedding i := IsEmbedding.subtypeVal.of_comp_iff.mp IsEmbedding.subtypeVal
  have hr : range i = {x : F | x.val ∈ U} := by
    ext x
    exact ⟨fun ⟨y, h⟩ ↦ h ▸ y.property.2, fun hx ↦ ⟨⟨x.val, x.property, hx⟩, rfl⟩⟩
  exact isFrechetTVS_of_closedEmbedding ⟨i, he.continuous⟩
    ⟨he, hr ▸ hU.preimage continuous_subtype_val⟩ hF

section PairProjectionProduct

private theorem product_frechet_projections {A B : Type*}
    [AddCommGroup A] [Module ℂ A] [TopologicalSpace A] [IsTopologicalAddGroup A]
    [AddCommGroup B] [Module ℂ B] [TopologicalSpace B] [IsTopologicalAddGroup B]
    (P : ℕ → A →L[ℂ] A) (Q : ℕ → B →L[ℂ] B)
    (hP : ∀ n, IsFrechetTVS (P n).toLinearMap.range)
    (hQ : ∀ n, IsFrechetTVS (Q n).toLinearMap.range)
    (hPcomp : ∀ n k, n ≤ k → ∀ a, P k (P n a) = P n a)
    (hQcomp : ∀ n k, n ≤ k → ∀ b, Q k (Q n b) = Q n b)
    (hPa : ∀ a, ∃ n, ∀ k ≥ n, P k a = a) (hQa : ∀ b, ∃ n, ∀ k ≥ n, Q k b = b) :
    let R (n : ℕ) := (P n).prodMap (Q n)
    (∀ n, IsFrechetTVS (R n).toLinearMap.range) ∧
    (∀ n k, n ≤ k → ∀ z, R k (R n z) = R n z) ∧
    ∀ z, ∃ n, ∀ k ≥ n, R k z = z := by
  dsimp only
  refine ⟨fun n ↦ ?_, fun n k h z ↦ Prod.ext (hPcomp n k h z.1) (hQcomp n k h z.2), fun z ↦ ?_⟩
  · change IsFrechetTVS ((P n).toLinearMap.prodMap (Q n).toLinearMap).range
    rw [LinearMap.range_prodMap]
    exact frechet_submodule_product _ _ (hP n) (hQ n)
  · obtain ⟨a, ha⟩ := hPa z.1
    obtain ⟨b, hb⟩ := hQa z.2
    exact ⟨max a b, fun n hn ↦ Prod.ext (ha n ((le_max_left _ _).trans hn)) (hb n ((le_max_right _ _).trans hn))⟩

end PairProjectionProduct


private theorem mem_of_pair_eq {T : Type*} (P : T → Prop) {a b : T} (h : a = b) (hb : P b) : P a :=
  h.symm ▸ hb

private theorem isClosed_of_coordinate_conditions {Y C ι : Type*} [TopologicalSpace Y]
    [TopologicalSpace C] (Z : Set Y) (e : ι → Y → C) (he : ∀ w, Continuous (e w))
    (W : ι → Set C) (hW : ∀ w, IsClosed (W w))
    (hZ : ∀ y, y ∈ Z ↔ ∀ w, e w y ∈ W w) : IsClosed Z := by
  have h : Z = ⋂ w, e w ⁻¹' W w := by
    ext y
    simp only [Set.mem_iInter, Set.mem_preimage]
    exact hZ y
  exact h.symm ▸ isClosed_iInter fun w ↦ (hW w).preimage (he w)

section RelativeProjectionPairGeneric

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  (m : G →ₜ* ℝ≥0ˣ) (hm : IsModulation m) (hsurj : Surjective m)

local notation "dualK" => PontryaginDual m.toMonoidHom.ker
local notation "A" => Completion (InductiveTensor (SchwartzBruhat dualK) (SchwartzBergman I₊))
local notation "B" => Completion (InductiveTensor (SchwartzBruhat dualK) (SchwartzBergman I₋))
local notation "jP" => (existsUnique_relativeCauchyRealization m hm hsurj I₊ isOpen_Ioi ordConnected_Ioi nonempty_Ioi).exists.choose
local notation "jM" => (existsUnique_relativeCauchyRealization m hm hsurj I₋ isOpen_Iio ordConnected_Iio nonempty_Iio).exists.choose

private theorem relativeProjectionPair (hp : Injective (jP)) (hm' : Injective (jM)) :
    ∃ (L : ℕ → Subgroup dualK) (Q : ℕ → (A × B) →L[ℂ] (A × B)),
      (∀ n, IsFrechetTVS (Q n).toLinearMap.range) ∧
      (∀ n k, n ≤ k → ∀ p, Q k (Q n p) = Q n p) ∧
      (∀ p, ∃ N, ∀ n ≥ N, Q n p = p) ∧
      (∀ n p w, jP (Q n p).1 w = @ite _ (w ∈ L n) (Classical.propDecidable _) (jP p.1 w) 0) ∧
      ∀ n p w, jM (Q n p).2 w = @ite _ (w ∈ L n) (Classical.propDecidable _) (jM p.2 w) 0 := by
  let : Countable dualK := normOne_dual_countable m hm
  let : PolynormableSpace ℂ A := polynormableSpace_completion
  let : PolynormableSpace ℂ B := polynormableSpace_completion
  let : IsTopologicalAddGroup A := PolynormableSpace.isTopologicalAddGroup ℂ _
  let : IsTopologicalAddGroup B := PolynormableSpace.isTopologicalAddGroup ℂ _
  refine (fg_subgroup_chain (D := dualK)).elim fun L hL ↦ ?_
  refine (relativeChart_projection_chain m hm hsurj L hL.1 hL.2.1 hL.2.2
    I₊ isOpen_Ioi ordConnected_Ioi nonempty_Ioi hp).elim fun P hP ↦ ?_
  refine (relativeChart_projection_chain m hm hsurj L hL.1 hL.2.1 hL.2.2
    I₋ isOpen_Iio ordConnected_Iio nonempty_Iio hm').elim fun M hM ↦ ?_
  let Q (n : ℕ) : (A × B) →L[ℂ] (A × B) := (P n).prodMap (M n)
  let hQ := product_frechet_projections P M hP.1 hM.1 hP.2.2.1 hM.2.2.1 hP.2.2.2 hM.2.2.2
  exact ⟨L,Q,hQ.1,hQ.2.1,hQ.2.2,fun n p w ↦ hP.2.1 n p.1 w,fun n p w ↦ hM.2.1 n p.2 w⟩

private theorem relativeClosedEmbedding_from_chart_range {X : Type*}
    [AddCommGroup X] [Module ℂ X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [PolynormableSpace ℂ X]
    (σ : ℝ≥0ˣ →ₜ* G) (hσ : RightInverse σ m)
    (u : X →L[ℂ] (A × B)) (hu : Injective u) (hX : IsLFSpace X)
    (W : dualK → Submodule ℂ (SchwartzBergman I₊ × SchwartzBergman I₋))
    (hW : ∀ w, IsClosed (W w : Set (SchwartzBergman I₊ × SchwartzBergman I₋)))
    (hrange : ∀ p, p ∈ u.toLinearMap.range ↔ ∀ w, (jP p.1 w, jM p.2 w) ∈ W w) :
    IsClosedEmbedding u := by
  have hP := relativeChart_coordinates_properties m hm hsurj I₊ isOpen_Ioi ordConnected_Ioi nonempty_Ioi σ hσ
  have hM := relativeChart_coordinates_properties m hm hsurj I₋ isOpen_Iio ordConnected_Iio nonempty_Iio σ hσ
  let : PolynormableSpace ℂ A := polynormableSpace_completion
  let : PolynormableSpace ℂ B := polynormableSpace_completion
  let : IsTopologicalAddGroup A := PolynormableSpace.isTopologicalAddGroup ℂ _
  let : IsTopologicalAddGroup B := PolynormableSpace.isTopologicalAddGroup ℂ _
  let : BarrelledSpace ℂ A := hP.2
  let : BarrelledSpace ℂ B := hM.2
  let : BarrelledSpace ℂ (A × B) := barrelled_pair
  let : ContinuousSMul ℂ (A × B) := PolynormableSpace.continuousSMul ℂ _
  let e (w : dualK) (p : A × B) : SchwartzBergman I₊ × SchwartzBergman I₋ := (jP p.1 w, jM p.2 w)
  have he (w : dualK) : Continuous (e w) :=
    (((continuous_apply w).comp (jP).continuous).comp continuous_fst).prodMk
      (((continuous_apply w).comp (jM).continuous).comp continuous_snd)
  have hclosed : IsClosed (range u) :=
    isClosed_of_coordinate_conditions (u.toLinearMap.range : Set (A × B)) e he (fun w ↦ (W w : Set (SchwartzBergman I₊ × SchwartzBergman I₋))) hW hrange
  refine (relativeProjectionPair m hm hsurj hP.1 hM.1).elim fun L hL ↦ ?_
  refine hL.elim fun Q hQ ↦ ?_
  refine closedEmbedding_of_frechet_projections u hu hX hclosed Q
    (fun n ↦ frechet_submodule_intersect_closed _ _ (hQ.1 n) hclosed) hQ.2.1 hQ.2.2.1
    fun n p hp ↦ (hrange _).mpr fun w ↦ ?_
  have hfl := hQ.2.2.2.1 n p w
  have hfr := hQ.2.2.2.2 n p w
  by_cases hw : w ∈ L n
  · have h : e w (Q n p) = e w p := Prod.ext (hfl.trans (ite_eq_left hw)) (hfr.trans (ite_eq_left hw))
    exact mem_of_pair_eq (fun z ↦ z ∈ W w) h ((hrange p).mp hp w)
  · have h : e w (Q n p) = 0 := Prod.ext (hfl.trans (ite_eq_right hw)) (hfr.trans (ite_eq_right hw))
    exact mem_of_pair_eq (fun z ↦ z ∈ W w) h (W w).zero_mem

end RelativeProjectionPairGeneric

private theorem relativePair_mem_range (p : pairs) :
    p ∈ (sLocalRelativeZetaPair τ hτ).toLinearMap.range ↔
      ∀ ω : Ω, (coord₊ p.1 ω, coord₋ p.2 ω) ∈ sLocalZetaMatching liftχ(ω) := by
  exact (SetLike.ext_iff.mp (sLocalRelativeZetaPair_range τ hτ) p).trans
    ((mem_sLocalRelativeZetaMatching_iff τ hτ p).trans (forall_congr' fun w ↦
      (mem_sLocalZetaMatching liftχ(w) (coord₊ p.1 w, coord₋ p.2 w)).symm))

private theorem relative_scalar_matching_closed (χ : PontryaginDual Jₛ) :
    IsClosed (sLocalZetaMatching χ : Set (SchwartzBergman I₊ × SchwartzBergman I₋)) := by
  rw [← sLocalZetaPair_range χ]
  exact sLocalZetaPair_isClosed_range χ

end RelativePairEmbedding

/-- Paper: Theorem 6.1.1.1, p. 279. The simultaneous Mellin pair is a
topological embedding with closed range for the theta quotient topology. -/
theorem sLocalRelativeZetaPair_isClosedEmbedding :
    IsClosedEmbedding (sLocalRelativeZetaPair τ hτ) := by
  let : PolynormableSpace ℂ Θₛ := sLocalAdelicThetaSpace_polynormable
  exact relativeClosedEmbedding_from_chart_range (G := Jₛ) mₛ modₛ surjₛ (X := Θₛ) τ hτ
    (sLocalRelativeZetaPair τ hτ) (relativeZetaPair_injective τ hτ) (sLocalAdelicThetaSpace_lf (F := F) (S := S))
    (fun w ↦ sLocalZetaMatching liftχ(w)) (fun w ↦ relative_scalar_matching_closed (F := F) (S := S) liftχ(w))
    (relativePair_mem_range τ hτ)

local notation "exteriorPairs" => chart(Ioi (1 : ℝ)) × chart(Iio (0 : ℝ))
local notation "ext₊" => coord(Ioi (1 : ℝ), isOpen_Ioi, ordConnected_Ioi, nonempty_Ioi)
local notation "ext₋" => coord(Iio (0 : ℝ), isOpen_Iio, ordConnected_Iio, nonempty_Iio)

section ReflectedRho
open Filter
open scoped NumberField.AdeleRing
local notation "sRho(" χ "," z ")" => sLocalRhoFactor (F := F) (S := S) (twist(χ,z))

/-- On the overlap the rho factor and its reflection at the inverse character multiply to one. -/
theorem decayFourier_rho_mul_reflect (χ : PontryaginDual Jₛ) (z : ℂ)
    (hz : z.re ∈ I₀) :
    sRho(χ, z) * sRho(χ⁻¹, 1-z) = 1 := by
  have hneg : (QuotientGroup.mk (-1 : (SAdeleRing F S)ˣ) : Jₛ) = 1 := by
    refine (sIdeleQuotient_mk_eq_one F S _).2 ⟨-1, ?_⟩
    apply Units.ext
    simp
  have hdual (w : ℂ) := dual_sLocal_chart (S := S) χ w
  have hpos : 0 < (1-z).re := by simpa only [Complex.sub_re, Complex.one_re] using sub_pos.mpr hz.2
  have h₁ : ContinuousAt (fun w ↦ sRho(χ, w)) z := by
    have h := sLocalRhoFactor_iteratedDeriv_analyticOn (F := F) (S := S) χ 0 z hz.1
    rw [iteratedDeriv_zero] at h
    exact h.continuousAt
  have h₂ : ContinuousAt (fun w ↦ sRho(χ⁻¹, w)) (1-z) := by
    have h := sLocalRhoFactor_iteratedDeriv_analyticOn (F := F) (S := S) χ⁻¹ 0 (1-z) hpos
    rw [iteratedDeriv_zero] at h
    exact h.continuousAt
  have he : (fun w ↦ sRho(χ,w) * sRho(χ⁻¹, 1-w)) =ᶠ[𝓝[≠] z] (fun _ ↦ 1 : ℂ → ℂ) := by
    filter_upwards [nhdsNE_le_codiscrete z (sLocalRhoFactor_mul_dual χ)] with w hw
    dsimp only at hw
    rw [hdual w, hneg, map_one] at hw
    exact hw
  exact tendsto_nhds_unique_of_eventuallyEq
    (h₁.mul (h₂.comp (continuousAt_const.sub continuousAt_id))).continuousWithinAt
    tendsto_const_nhds he

end ReflectedRho

private theorem sLocal_chart_exterior_restriction :
    ∃ r : pairs →L[ℂ] exteriorPairs, ∀ (p : pairs) (ω : Ω),
      EqOn (ext₊ (r p).1 ω).val (coord₊ p.1 ω).val (Complex.re ⁻¹' Ioi 1) ∧
      EqOn (ext₋ (r p).2 ω).val (coord₋ p.2 ω).val (Complex.re ⁻¹' Iio 0) := by
  refine (relative_chart_restriction mₛ modₛ surjₛ (Ioi_subset_Ioi zero_le_one)
    isOpen_Ioi ordConnected_Ioi nonempty_Ioi isOpen_Ioi ordConnected_Ioi nonempty_Ioi).elim fun A hA ↦ ?_
  refine (relative_chart_restriction mₛ modₛ surjₛ (Iio_subset_Iio zero_le_one)
    isOpen_Iio ordConnected_Iio nonempty_Iio isOpen_Iio ordConnected_Iio nonempty_Iio).elim fun B hB ↦ ?_
  exact ⟨A.prodMap B, fun p w ↦ ⟨hA p.1 w, hB p.2 w⟩⟩


section ExteriorMaximum
open Filter Complex

private theorem weighted_height_gluing {a b : ℝ} (hb : 1 < b) (ha : 0 < a) (hab : a ≤ b)
    (D R ρ : ℂ → ℂ) (L C c : ℝ) (m j N : ℕ) (hL : 1 ≤ L) (hC : 0 ≤ C) (hc : 0 < c)
    (hD : Differentiable ℂ D) (hR : DifferentiableOn ℂ R {z | -(1/2:ℝ) < z.re})
    (he : ∀ z : ℂ, 0 < z.re → D z * ρ z = R z)
    (hlo : ∀ z : ℂ, a ≤ z.re → c ≤ ‖D z‖)
    (hd : ∀ z : ℂ, z.re ∈ Icc (1/3:ℝ) b → ‖D z‖ ≤ C*L^m*(1+|z.im|)^m)
    (hr : ∀ z : ℂ, z.re ∈ Icc (-(1/4):ℝ) (1/3) → ‖R z‖ ≤ C*L^m*(1+|z.im|)^m)
    (p : SchwartzBergman (Ioi (0:ℝ))) (q : SchwartzBergman (Iio (1:ℝ)))
    (hmatch : ∀ z : ℂ, z.re ∈ Ioo (0:ℝ) 1 → p.val z = ρ z * q.val z)
    (B : ℝ) (hB : 0 ≤ B)
    (hLeft : ∀ z : ℂ, z.re = -(1/4:ℝ) → L^(j+m)*(1+|z.im|)^(N+m)*‖q.val z‖ ≤ B)
    (hRight : ∀ z : ℂ, z.re = b → L^(j+m)*(1+|z.im|)^(N+m)*‖p.val z‖ ≤ B) :
    ∀ z : ℂ, z.re ∈ Icc a b → L^j*(1+|z.im|)^N*‖p.val z‖ ≤ (2^N * (3+|b|)^N * C / c)*B := by
  classical
  let P : Set ℂ := {z | 0 < z.re}
  let Q : Set ℂ := {z | z.re < 1}
  let U : Set ℂ := {z | -(1/2:ℝ) < z.re}
  have hPo : IsOpen P := isOpen_Ioi.preimage Complex.continuous_re
  have hQo : IsOpen Q := isOpen_Iio.preimage Complex.continuous_re
  have hUo : IsOpen U := isOpen_Ioi.preimage Complex.continuous_re
  let F := P.piecewise (D*p.val) (R*q.val)
  have hright (z : ℂ) (hz : z ∈ P) : F z = D z * p.val z := piecewise_eq_of_mem _ _ _ hz
  have hleft (z : ℂ) (hz : z ∈ Q) : F z = R z * q.val z := by
    by_cases hp : z ∈ P
    · rw [hright _ hp,hmatch _ ⟨hp,hz⟩,← mul_assoc,he _ hp]
    · exact piecewise_eq_of_notMem _ _ _ hp
  have hf : DifferentiableOn ℂ F U := by
    intro z hz
    by_cases h : z ∈ P
    · refine (((hD z).mul ((p.property.2.1 z h).differentiableAt (hPo.mem_nhds h))).congr_of_eventuallyEq ?_).differentiableWithinAt
      filter_upwards [hPo.mem_nhds h] with u hu using hright u hu
    · have hq : z ∈ Q := (le_of_not_gt (show ¬0<z.re from h)).trans_lt zero_lt_one
      refine ((((hR z hz).differentiableAt (hUo.mem_nhds hz)).mul
        ((q.property.2.1 z hq).differentiableAt (hQo.mem_nhds hq))).congr_of_eventuallyEq ?_).differentiableWithinAt
      filter_upwards [hQo.mem_nhds hq] with u hu using hleft u hu
  let K := 3+|b|
  have hK : 0≤K := by dsimp [K]; positivity
  have hs (z : ℂ) (hz : z.re ∈ Icc (-(1/4):ℝ) b) : ‖z+2‖ ≤ K*(1+|z.im|) := by
    have h₁ := norm_add_le z (2:ℂ)
    have h₂ := Complex.norm_le_abs_re_add_abs_im z
    have hb' : |z.re| ≤ 1+|b| := abs_le.mpr ⟨by linarith [abs_nonneg b,hz.1],by linarith [le_abs_self b,hz.2]⟩
    rw [Complex.norm_ofNat] at h₁
    dsimp only [K]
    nlinarith only [h₁,h₂,hb',abs_nonneg z.im,mul_nonneg (abs_nonneg b) (abs_nonneg z.im)]
  let G (z : ℂ) := (L^j:ℝ) * (z+2)^N * F z
  have hnorm (z : ℂ) : ‖G z‖ = L^j*‖z+2‖^N*‖F z‖ := by
    simp only [G,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg (show 0≤L by linarith)]
  have hG : DifferentiableOn ℂ G U := (((differentiable_const _).differentiableOn.mul
    ((differentiable_id.add_const _).pow _).differentiableOn).mul hf)
  have hbound (z : ℂ) (hz : z.re ∈ Icc (-(1/4):ℝ) b) (f : ℂ)
      (h : ‖F z‖ ≤ C*L^m*(1+|z.im|)^m*‖f‖) :
      ‖G z‖ ≤ K^N*C * (L^(j+m)*(1+|z.im|)^(N+m)*‖f‖) := by
    rw [hnorm]
    calc _ ≤ L^j*(K*(1+|z.im|))^N*(C*L^m*(1+|z.im|)^m*‖f‖) := by
            gcongr; exact hs z hz
      _ = _ := by rw [mul_pow,pow_add,pow_add]; ring
  have hrightB (z : ℂ) (hz : z.re ∈ Icc (1/3:ℝ) b) :
      ‖G z‖ ≤ K^N*C*(L^(j+m)*(1+|z.im|)^(N+m)*‖p.val z‖) := by
    apply hbound z ⟨by linarith [hz.1],hz.2⟩
    rw [hright _ (show 0 < z.re by linarith [hz.1]),norm_mul]
    exact mul_le_mul_of_nonneg_right (hd z hz) (norm_nonneg _)
  have hleftB (z : ℂ) (hz : z.re ∈ Icc (-(1/4):ℝ) (1/3)) :
      ‖G z‖ ≤ K^N*C*(L^(j+m)*(1+|z.im|)^(N+m)*‖q.val z‖) := by
    apply hbound z ⟨hz.1,by linarith [hz.2]⟩
    rw [hleft _ (show z.re < 1 by linarith [hz.2]),norm_mul]
    exact mul_le_mul_of_nonneg_right (hr z hz) (norm_nonneg _)
  obtain ⟨E,hE⟩ := bergman_abs_height_bounded p (a := 1/3) (b := b) (by linarith)
    (fun x hx ↦ (show 0<(1/3:ℝ) by norm_num).trans_le hx.1) (N+m)
  obtain ⟨V,hV⟩ := bergman_abs_height_bounded q (a := -(1/4)) (b := 1/3) (by norm_num)
    (fun x hx ↦ hx.2.trans_lt (by norm_num)) (N+m)
  have hkc : 0 ≤ K^N*C := mul_nonneg (pow_nonneg hK _) hC
  have hLj : 0 ≤ L^(j+m) := pow_nonneg (by linarith) _
  have hwhole (z : ℂ) (hz : z.re ∈ Icc (-(1/4):ℝ) b) : ‖G z‖ ≤ K^N*C*(L^(j+m)*max E V) := by
    rcases le_total (1/3:ℝ) z.re with h|h
    · refine (hrightB _ ⟨h,hz.2⟩).trans (mul_le_mul_of_nonneg_left ?_ hkc)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left ((hE z ⟨h,hz.2⟩).trans (le_max_left _ _)) hLj
    · refine (hleftB _ ⟨hz.1,h⟩).trans (mul_le_mul_of_nonneg_left ?_ hkc)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left ((hV z ⟨hz.1,h⟩).trans (le_max_right _ _)) hLj
  have hedgeL (z : ℂ) (hz : z.re = -(1/4:ℝ)) : ‖G z‖ ≤ K^N*C*B :=
    (hleftB z ⟨hz.ge,by linarith⟩).trans (mul_le_mul_of_nonneg_left (hLeft z hz) hkc)
  have hedgeR (z : ℂ) (hz : z.re = b) : ‖G z‖ ≤ K^N*C*B :=
    (hrightB z ⟨by linarith,hz.le⟩).trans (mul_le_mul_of_nonneg_left (hRight z hz) hkc)
  intro z hz
  have hdom : (Complex.re ⁻¹' Icc (-(1/4):ℝ) b) ⊆ U := fun y hy ↦ by
    change -(1/2:ℝ)<y.re; linarith [hy.1]
  have hPL := norm_pow_mul_le_on_verticalStrip (F := G) (by linarith : -(1/4:ℝ)<b)
    ((hG.mono ((closure_minimal (preimage_mono Ioo_subset_Icc_self) (isClosed_Icc.preimage Complex.continuous_re)).trans hdom)).diffContOnCl)
    hwhole 0 (by simpa using hedgeL) (by simpa using hedgeR) z ⟨by linarith [hz.1],hz.2⟩
  simp only [pow_zero,one_mul] at hPL
  rw [hnorm,hright _ (ha.trans_le hz.1),norm_mul] at hPL
  have hs' : 1+|z.im| ≤ 2*‖z+2‖ := by
    have h₁ := Complex.re_le_norm (z+2)
    have h₂ := Complex.abs_im_le_norm (z+2)
    rw [show (z+2).re = z.re+2 by simp] at h₁
    rw [show (z+2).im = z.im by simp] at h₂
    linarith [hz.1]
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hc).mpr
  calc _ ≤ (L^j*(2*‖z+2‖)^N*‖p.val z‖)*‖D z‖ := by gcongr <;> first | exact hs' | exact hlo z hz.1
    _ = 2^N*(L^j*‖z+2‖^N*(‖D z‖*‖p.val z‖)) := by rw [mul_pow]; ring
    _ ≤ 2^N*(K^N*C*B) := mul_le_mul_of_nonneg_left hPL (by positivity)
    _ = _ := by dsimp [K]; ring

end ExteriorMaximum

section UniformExteriorBound
local notation "Γ" => PontryaginDual (sIdeleQuotientNorm F S).ker

private theorem exterior_bound_of_clearing {A : Type*} (len : A → ℕ) (rho rhoBase : A → ℂ → ℂ)
    (hbase : ∀ w z, rho w z = rhoBase w z)
    (hclear : ∃ D R : A → ℂ → ℂ, (∀ a, Differentiable ℂ (D a)) ∧
      (∀ a, DifferentiableOn ℂ (R a) {z | -(1/2:ℝ) < z.re}) ∧
      (∀ l r : ℝ, ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ (a : A) (z : ℂ), z.re ∈ Icc l r →
        ‖D a z‖ ≤ C*(1+(len a:ℝ)+|z.im|)^N) ∧
      (∀ l : ℝ, 0 < l → ∃ c > (0:ℝ), ∀ (a : A) (z : ℂ), l ≤ z.re → c ≤ ‖D a z‖) ∧
      (∀ l r : ℝ, -(1/2:ℝ) < l → ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ (a : A) (z : ℂ), z.re ∈ Icc l r →
        ‖R a z‖ ≤ C*(1+(len a:ℝ)+|z.im|)^N) ∧
      ∀ a (z : ℂ), 0 < z.re → D a z*rhoBase a z = R a z)
    {a b : ℝ} (ha : 0<a) (hb : 1<b) (hab : a ≤ b) (j N : ℕ) :
    ∃ (K : ℝ) (m : ℕ), 0≤K ∧ ∀ (w : A) (p : SchwartzBergman I₊) (q : SchwartzBergman I₋) (B : ℝ),
      (∀ z : ℂ, z.re ∈ I₀ → p.val z = rho w z*q.val z) → 0≤B →
      (∀ z : ℂ, z.re= -(1/4:ℝ) → (1+(len w:ℝ))^(j+m)*(1+|z.im|)^(N+m)*‖q.val z‖ ≤ B) →
      (∀ z : ℂ, z.re=b → (1+(len w:ℝ))^(j+m)*(1+|z.im|)^(N+m)*‖p.val z‖ ≤ B) →
      ∀ z : ℂ, z.re ∈ Icc a b → (1+(len w:ℝ))^j*(1+|z.im|)^N*‖p.val z‖ ≤ K*B := by
  obtain ⟨D,R,hD,hR,hdu,hlo,hru,he⟩ := hclear
  obtain ⟨C,k,hC,hd⟩ := hdu (1/3) b
  obtain ⟨C',k',hC',hr⟩ := hru (-(1/4)) (1/3) (by norm_num)
  obtain ⟨c,hc,hlo⟩ := hlo a ha
  let M := max C C'
  let s := max k k'
  have hM : 0≤M := hC.trans (le_max_left _ _)
  have hbound (w : A) (z : ℂ) (L : ℝ) (i : ℕ) (hL : 0≤L) (hle : L≤M) (hi : i≤s) :
      L*(1+(len w:ℝ)+|z.im|)^i ≤ M*(1+(len w:ℝ))^s*(1+|z.im|)^s := by
    let x := (len w:ℝ)
    have hx : 0 ≤ x := Nat.cast_nonneg _
    have hbase : 1 + x + |z.im| ≤ (1+x)*(1+|z.im|) := by nlinarith [mul_nonneg hx (abs_nonneg z.im)]
    have hw : (1+x+|z.im|)^i ≤ ((1+x)*(1+|z.im|))^s :=
      (pow_le_pow_right₀ (show 1 ≤ 1+x+|z.im| by linarith [abs_nonneg z.im]) hi).trans (pow_le_pow_left₀ (by positivity) hbase _)
    simpa only [mul_pow,mul_assoc] using mul_le_mul hle hw (pow_nonneg (by positivity) _) hM
  refine ⟨2^N*(3+|b|)^N*M/c,s,by positivity,fun w p q B hmatch hB hL hU ↦ ?_⟩
  exact weighted_height_gluing hb ha hab (D w) (R w) (fun z ↦ rho w z) _ M c s j N (by linarith [Nat.cast_nonneg (α := ℝ) (len w)]) hM hc
    (hD w) (hR w) (fun z hz ↦ (congrArg (fun v ↦ D w z * v) (hbase w z)).trans (he w z hz)) (hlo w)
    (fun z hz ↦ (hd w z hz).trans (hbound w z _ _ hC (le_max_left _ _) (le_max_left _ _)))
    (fun z hz ↦ (hr w z hz).trans (hbound w z _ _ hC' (le_max_right _ _) (le_max_right _ _)))
    p q hmatch B hB hL hU

private theorem uniform_matching_exterior_bound (Λ : Subgroup Γ)
    {n : ℕ} (gen : Group.Generators Λ (Fin n)) {a b : ℝ} (ha : 0<a) (hb : 1<b) (hab : a ≤ b) (j N : ℕ) :
    ∃ (K : ℝ) (m : ℕ), 0≤K ∧ ∀ (w : Λ) (p : SchwartzBergman I₊) (q : SchwartzBergman I₋) (B : ℝ),
      (∀ z : ℂ, z.re ∈ I₀ → p.val z = ρ(w.val,z)*q.val z) → 0≤B →
      (∀ z : ℂ, z.re= -(1/4:ℝ) → (1+(gen.wordLength w:ℝ))^(j+m)*(1+|z.im|)^(N+m)*‖q.val z‖ ≤ B) →
      (∀ z : ℂ, z.re=b → (1+(gen.wordLength w:ℝ))^(j+m)*(1+|z.im|)^(N+m)*‖p.val z‖ ≤ B) →
      ∀ z : ℂ, z.re ∈ Icc a b → (1+(gen.wordLength w:ℝ))^j*(1+|z.im|)^N*‖p.val z‖ ≤ K*B := by
  refine (normalized_character_hom τ hτ).elim fun χ hχ ↦ ?_
  exact exterior_bound_of_clearing gen.wordLength (fun w z ↦ ρ(w.val,z))
    (fun w z ↦ sLocalRhoFactor (F := F) (S := S) (twist(χ w.val,z)))
    (fun w z ↦ congrArg (fun η : PontryaginDual Jₛ ↦ sLocalRhoFactor (F := F) (S := S) (twist(η,z))) (hχ w.val).symm)
    (level_cleared_rho (F := F) (S := S) gen (χ.comp Λ.subtype)) ha hb hab j N
end UniformExteriorBound

private theorem inducing_of_pair_seminorm_domination {X A B Y I J : Type*}
    [AddCommGroup X] [Module ℂ X] [tX : TopologicalSpace X]
    [AddCommGroup A] [Module ℂ A] [TopologicalSpace A]
    [AddCommGroup B] [Module ℂ B] [TopologicalSpace B]
    [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y] [PolynormableSpace ℂ Y]
    (a : X →ₗ[ℂ] A) (b : X →ₗ[ℂ] B) (ht : IsInducing (fun x ↦ (a x,b x)))
    (r : X →L[ℂ] Y) (p : I → Seminorm ℂ A) (q : J → Seminorm ℂ B) (hp : WithSeminorms p) (hq : WithSeminorms q)
    (ha : ∀ i, ∃ l : Seminorm ℂ Y, Continuous l ∧ ∀ x, p i (a x) ≤ l (r x))
    (hb : ∀ i, ∃ l : Seminorm ℂ Y, Continuous l ∧ ∀ x, q i (b x) ≤ l (r x)) :
    IsInducing r := by
  have hte := ht.eq_induced
  have forward : tX ≤ TopologicalSpace.induced (r : X → Y) inferInstance := continuous_iff_le_induced.mp r.continuous
  let R : X →ₗ[ℂ] Y := r.toLinearMap
  let u := TopologicalSpace.induced (R : X → Y) inferInstance
  have hu := R.withSeminorms_induced (PolynormableSpace.withSeminorms ℂ Y)
  have htop : @IsTopologicalAddGroup X u _ := hu.isTopologicalAddGroup
  have hr : @Continuous X Y u _ r := continuous_iff_le_induced.mpr le_rfl
  have hca : @Continuous X A u _ a := by
    letI : TopologicalSpace X := u
    letI : IsTopologicalAddGroup X := htop
    apply hp.continuous_of_continuous_comp a
    intro i
    obtain ⟨l,hl,h⟩ := ha i
    exact Seminorm.continuous_of_le (q := l.comp R) (hl.comp hr) h
  have hcb : @Continuous X B u _ b := by
    letI : TopologicalSpace X := u
    letI : IsTopologicalAddGroup X := htop
    apply hq.continuous_of_continuous_comp b
    intro i
    obtain ⟨l,hl,h⟩ := hb i
    exact Seminorm.continuous_of_le (q := l.comp R) (hl.comp hr) h
  have back : u ≤ TopologicalSpace.induced (fun x ↦ (a x,b x)) inferInstance :=
    continuous_iff_le_induced.mp (hca.prodMk hcb)
  letI : TopologicalSpace X := tX
  exact ⟨le_antisymm forward (back.trans_eq hte.symm)⟩

section ExteriorComparison

private theorem reflected_exterior_bound {A : Type*} [Group A] (L : A → ℝ) (hL : ∀ w, L w⁻¹ = L w)
    (ρ : A → ℂ → ℂ) (hρ : ∀ w (z : ℂ), z.re ∈ I₀ → ρ w⁻¹ z*ρ w (1-z) = 1)
    (e : SchwartzBergman I₋ ≃L[ℂ] SchwartzBergman I₊)
    (he : ∀ f z, (e f).val z = f.val (1-z)) (he' : ∀ f z, (e.symm f).val z = f.val (1-z))
    (a b : ℝ) (hab : a ≤ b) (hb : b<1) (j N : ℕ)
    (hpos : ∃ (K : ℝ) (m : ℕ), 0≤K ∧ ∀ (w : A) (p : SchwartzBergman I₊) (q : SchwartzBergman I₋) (C : ℝ),
      (∀ z : ℂ, z.re ∈ I₀ → p.val z = ρ w z*q.val z) → 0≤C →
      (∀ z : ℂ, z.re = -(1/4:ℝ) → L w^(j+m)*(1+|z.im|)^(N+m)*‖q.val z‖ ≤ C) →
      (∀ z : ℂ, z.re = (max (1-a) 2) → L w^(j+m)*(1+|z.im|)^(N+m)*‖p.val z‖ ≤ C) →
      ∀ z : ℂ, z.re ∈ Icc (1-b) (max (1-a) 2) → L w^j*(1+|z.im|)^N*‖p.val z‖ ≤ K*C) :
    ∃ (K : ℝ) (m : ℕ), 0≤K ∧ ∀ (w : A) (p : SchwartzBergman I₊) (q : SchwartzBergman I₋) (C : ℝ),
      (∀ z : ℂ, z.re ∈ I₀ → p.val z = ρ w z*q.val z) → 0≤C →
      (∀ z : ℂ, z.re = 1-(max (1-a) 2) → L w^(j+m)*(1+|z.im|)^(N+m)*‖q.val z‖ ≤ C) →
      (∀ z : ℂ, z.re = 1+1/4 → L w^(j+m)*(1+|z.im|)^(N+m)*‖p.val z‖ ≤ C) →
      ∀ z : ℂ, z.re ∈ Icc a b → L w^j*(1+|z.im|)^N*‖q.val z‖ ≤ K*C := by
  obtain ⟨K,m,hK,h⟩ := hpos
  refine ⟨K,m,hK,fun w p q C hp hC hqL hpR z hz ↦ ?_⟩
  have hIm (v : ℂ) : |(1-v).im| = |v.im| := by simp
  have hRe (v : ℂ) : (1-v).re = 1-v.re := by simp
  have hflip (v : ℂ) (hv : v.re ∈ I₀) : (e q).val v = ρ w⁻¹ v*(e.symm p).val v := by
    have hv' : (1-v).re ∈ I₀ := by rw [hRe]; exact ⟨by linarith [hv.2],by linarith [hv.1]⟩
    rw [he,he',hp _ hv',← mul_assoc,hρ _ _ hv,one_mul]
  have hz' : (1-z).re ∈ Icc (1-b) (max (1-a) 2) := by
    rw [hRe]; exact ⟨by linarith [hz.2],(sub_le_sub_left hz.1 _).trans (le_max_left _ _)⟩
  have hh := h w⁻¹ (e q) (e.symm p) C hflip hC (fun v hv ↦ ?_) (fun v hv ↦ ?_) (1-z) hz'
  · simpa only [he,hL,hIm,sub_sub_cancel] using hh
  · rw [he',hL,← hIm v]
    exact hpR _ (by rw [hRe,hv]; ring)
  · rw [he,hL,← hIm v]
    exact hqL _ (by rw [hRe,hv])

private theorem domination_by_two_lines {W X Y A : Type*}
    [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
    (r : W → X × Y) (left : Y → A → ℂ → ℂ) (right : X → A → ℂ → ℂ)
    (g : W → A → ℂ → ℂ) (len : A → ℝ) (strip : Set ℝ) (j N : ℕ) (p : W → ℝ)
    (hp : ∀ x, IsLUB {v : ℝ | ∃ (a : A) (z:ℂ),z.re∈strip ∧ v=len a^j*(1+|z.im|)^N*‖g x a z‖} (p x))
    (L R : ℝ) (K : ℝ) (m : ℕ) (hK : 0≤K)
    (h : ∀ x a C, 0≤C →
      (∀ z : ℂ, z.re=L → len a^(j+m)*(1+|z.im|)^(N+m)*‖left (r x).2 a z‖ ≤ C) →
      (∀ z : ℂ, z.re=R → len a^(j+m)*(1+|z.im|)^(N+m)*‖right (r x).1 a z‖ ≤ C) →
      ∀ z : ℂ, z.re∈strip → len a^j*(1+|z.im|)^N*‖g x a z‖ ≤ K*C)
    (q : Seminorm ℂ Y) (hq : Continuous q)
    (hqB : ∀ x a (z:ℂ),z.re=L → len a^(j+m)*(1+|z.im|)^(N+m)*‖left x a z‖ ≤ q x)
    (v : Seminorm ℂ X) (hv : Continuous v)
    (hvB : ∀ x a (z:ℂ),z.re=R → len a^(j+m)*(1+|z.im|)^(N+m)*‖right x a z‖ ≤ v x) :
    ∃ t : Seminorm ℂ (X × Y), Continuous t ∧ ∀ x, p x ≤ t (r x) := by
  let t := q.comp (LinearMap.snd ℂ X Y) + v.comp (LinearMap.fst ℂ X Y)
  have ht : Continuous t := (hq.comp continuous_snd).add (hv.comp continuous_fst)
  let c : ℝ≥0 := ⟨K,hK⟩
  refine ⟨c • t, continuous_const.mul ht,fun x ↦ (hp x).2 ?_⟩
  rintro _ ⟨a,z,hz,rfl⟩
  exact h x a (t (r x)) (apply_nonneg _ _) (fun z h ↦ (hqB _ _ _ h).trans
    (le_add_of_nonneg_right (apply_nonneg _ _))) (fun z h ↦ (hvB _ _ _ h).trans
    (le_add_of_nonneg_left (apply_nonneg _ _))) z hz

end ExteriorComparison

section ExteriorStage
local notation "ds(" I ")" => {d : ℝ × ℝ // d.1 ≤ d.2 ∧ Icc d.1 d.2 ⊆ (I : Set ℝ)}
/-- The joint word-length and vertical-height suprema present the chart topology. -/
private def exteriorChartPresentation (I : Set ℝ) (X A : Type*) [AddCommGroup X]
    [Module ℂ X] [TopologicalSpace X] (len : A → ℕ) (evaluate : X → A → SchwartzBergman I) : Prop :=
  ∃ p : ds(I) × ℕ × ℕ → Seminorm ℂ X, WithSeminorms p ∧
    ∀ (d : ds(I)) (k N : ℕ) (x : X), IsLUB {r : ℝ | ∃ (w : A) (z : ℂ), z.re ∈ Icc d.val.1 d.val.2 ∧
      r = (1+(len w:ℝ))^k*(1+|z.im|)^N*‖(evaluate x w).val z‖} (p (d,k,N) x)

local notation "profile[" I "," X "," A "," len "," e "]" => exteriorChartPresentation I X A len e

private def levelChartCoordinate (V : OpenSubgroup finiteUnits) (B : Set ℝ)
    (ho : IsOpen B) (hc : B.OrdConnected) (hn : B.Nonempty) (x : chart(B))
    (w : sLocalRelativeCharacterLevel (F := F) (S := S) V) : SchwartzBergman B :=
  coord(B,ho,hc,hn) x w.val

private theorem supported_chart_presentation (V : OpenSubgroup finiteUnits)
    (B : Set ℝ) (ho : IsOpen B) (hc : B.OrdConnected) (hn : B.Nonempty) {n : ℕ}
    (gen : Group.Generators (sLocalRelativeCharacterLevel (F := F) (S := S) V) (Fin n)) :
    exteriorChartPresentation B (sLocalRelativeChartLevel (F := F) (S := S) V B ho hc hn)
      (sLocalRelativeCharacterLevel (F := F) (S := S) V) gen.wordLength
      (fun x ↦ levelChartCoordinate (F := F) (S := S) V B ho hc hn x.val) := by
  unfold exteriorChartPresentation levelChartCoordinate
  with_reducible exact sLocalRelativeChartLevel_withSeminorms (F := F) (S := S) V B ho hc hn gen

private theorem exterior_stage_line_seminorm {X A : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    {B : Set ℝ} (len : A → ℕ) (f : X → A → SchwartzBergman B) (h : profile[B,X,A,len,f])
    {v : ℝ} (hv : v ∈ B) (j N : ℕ) :
    ∃ q : Seminorm ℂ X, Continuous q ∧ ∀ x w (z : ℂ), z.re = v →
      (1+(len w:ℝ))^j*(1+|z.im|)^N*‖(f x w).val z‖ ≤ q x := by
  obtain ⟨p,hp,hf⟩ := h
  let d : ds(B) := ⟨(v,v),le_rfl,by simpa only [Icc_self,singleton_subset_iff] using hv⟩
  exact ⟨p (d,j,N),hp.continuous_seminorm _,fun x w z hz ↦ (hf d j N x).1 ⟨w,z,⟨hz.ge,hz.le⟩,rfl⟩⟩

private theorem exterior_stage_inducing {W P N X Y A : Type*} [Group A]
    [AddCommGroup W] [Module ℂ W] [TopologicalSpace W]
    [AddCommGroup P] [Module ℂ P] [TopologicalSpace P]
    [AddCommGroup N] [Module ℂ N] [TopologicalSpace N]
    [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
    (a : W →ₗ[ℂ] P) (b : W →ₗ[ℂ] N) (hab : IsInducing (fun x ↦ (a x,b x))) (r : W →L[ℂ] X×Y)
    (len : A → ℕ) (hinv : ∀ w, len w⁻¹ = len w) (ρ : A → ℂ → ℂ)
    (hρ : ∀ w (z : ℂ), z.re∈I₀ → ρ w⁻¹ z*ρ w (1-z)=1)
    (p : P → A → SchwartzBergman I₊) (q : N → A → SchwartzBergman I₋)
    (u : X → A → SchwartzBergman (Ioi (1:ℝ))) (v : Y → A → SchwartzBergman (Iio (0:ℝ)))
    (hp : profile[I₊,P,A,len,p]) (hq : profile[I₋,N,A,len,q])
    (hu : profile[Ioi (1:ℝ),X,A,len,u]) (hv : profile[Iio (0:ℝ),Y,A,len,v])
    (hs : ∀ x w (z:ℂ), z.re∈I₀ → (p (a x) w).val z = ρ w z*(q (b x) w).val z)
    (hur : ∀ x w, EqOn (u (r x).1 w).val (p (a x) w).val (Complex.re ⁻¹' Ioi 1))
    (hvr : ∀ x w, EqOn (v (r x).2 w).val (q (b x) w).val (Complex.re ⁻¹' Iio 0))
    (hB : ∀ {l t : ℝ}, 0<l → 1<t → l≤t → ∀ j N : ℕ,
      ∃ (K:ℝ) (m:ℕ), 0≤K ∧ ∀ w (f : SchwartzBergman I₊) (g : SchwartzBergman I₋) (C:ℝ),
        (∀ z:ℂ,z.re∈I₀ → f.val z = ρ w z*g.val z) → 0≤C →
        (∀ z:ℂ,z.re= -(1/4:ℝ) → (1+(len w:ℝ))^(j+m)*(1+|z.im|)^(N+m)*‖g.val z‖ ≤ C) →
        (∀ z:ℂ,z.re=t → (1+(len w:ℝ))^(j+m)*(1+|z.im|)^(N+m)*‖f.val z‖ ≤ C) →
        ∀ z:ℂ,z.re∈Icc l t → (1+(len w:ℝ))^j*(1+|z.im|)^N*‖f.val z‖ ≤ K*C) :
    IsInducing r := by
  let : PolynormableSpace ℂ X := hu.elim fun _ h ↦ h.1.toPolynormableSpace
  let : PolynormableSpace ℂ Y := hv.elim fun _ h ↦ h.1.toPolynormableSpace
  obtain ⟨P',hP,huP⟩ := hp
  obtain ⟨N',hN,huN⟩ := hq
  apply inducing_of_pair_seminorm_domination a b hab r P' N' hP hN
  · rintro ⟨d,j,n⟩
    let t := max d.val.2 2
    have hT : 1<t := (by norm_num : (1:ℝ)<2).trans_le (le_max_right _ _)
    have hD : d.val.2 ≤ t := le_max_left _ _
    have hl : 0<d.val.1 := d.property.2 (left_mem_Icc.mpr d.property.1)
    obtain ⟨K,m,hK,h⟩ := hB hl hT (d.property.1.trans hD) j n
    obtain ⟨Q,hQ,hqb⟩ := exterior_stage_line_seminorm len v hv (v := -(1/4)) (by norm_num) (j+m) (n+m)
    obtain ⟨V,hV,hvb⟩ := exterior_stage_line_seminorm len u hu hT (j+m) (n+m)
    refine domination_by_two_lines r (fun x w ↦ (v x w).val) (fun x w ↦ (u x w).val)
      (fun x w ↦ (p (a x) w).val) (fun w ↦ 1+(len w:ℝ)) (Icc d.val.1 d.val.2) j n
      (fun x ↦ P' (d,j,n) (a x)) (fun x ↦ huP d j n (a x)) (-(1/4)) t K m hK ?_ Q hQ hqb V hV hvb
    intro x w C hC hq hp z hz
    refine h w _ _ C (hs x w) hC ?_ ?_ z ⟨hz.1,hz.2.trans hD⟩
    · intro y hy
      rw [← hvr x w (show y.re<0 by rw [hy]; norm_num)]
      exact hq y hy
    · intro y hy
      rw [← hur x w (show 1<y.re by rwa [hy])]
      exact hp y hy
  · rintro ⟨d,j,n⟩
    let t := max (1-d.val.1) 2
    have hT : 1<t := (by norm_num : (1:ℝ)<2).trans_le (le_max_right _ _)
    have hD : 1-d.val.1 ≤ t := le_max_left _ _
    have hr : d.val.2<1 := d.property.2 (right_mem_Icc.mpr d.property.1)
    have hred := hB (sub_pos.mpr hr) hT ((sub_le_sub_left d.property.1 _).trans hD) j n
    obtain ⟨e,he,he'⟩ := relativeBergman_reflection
    obtain ⟨K,m,hK,h⟩ := reflected_exterior_bound (fun w ↦ 1+(len w:ℝ))
      (fun w ↦ by rw [hinv]) ρ hρ e he he' _ _ d.property.1 hr j n hred
    have hL : 1-t<0 := sub_neg.mpr hT
    have hU : (1:ℝ)<1+1/4 := by norm_num
    obtain ⟨Q,hQ,hqb⟩ := exterior_stage_line_seminorm len v hv hL (j+m) (n+m)
    obtain ⟨V,hV,hvb⟩ := exterior_stage_line_seminorm len u hu hU (j+m) (n+m)
    refine domination_by_two_lines r (fun x w ↦ (v x w).val) (fun x w ↦ (u x w).val)
      (fun x w ↦ (q (b x) w).val) (fun w ↦ 1+(len w:ℝ)) (Icc d.val.1 d.val.2) j n
      (fun x ↦ N' (d,j,n) (b x)) (fun x ↦ huN d j n (b x)) (1-t) (1+1/4) K m hK ?_ Q hQ hqb V hV hvb
    intro x w C hC hq hp z hz
    refine h w _ _ C (hs x w) hC ?_ ?_ z hz
    · intro y hy
      rw [← hvr x w (show y.re<0 by rwa [hy])]
      exact hq y hy
    · intro y hy
      rw [← hur x w (show 1<y.re by rwa [hy])]
      exact hp y hy



section ExteriorSubmodules

private theorem inducing_on_restricted_pair {P N X Y : Type*}
    [AddCommGroup P] [Module ℂ P] [TopologicalSpace P]
    [AddCommGroup N] [Module ℂ N] [TopologicalSpace N]
    [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
    (U : Submodule ℂ (P×N)) (A : Submodule ℂ P) (B : Submodule ℂ N)
    (C : Submodule ℂ X) (D : Submodule ℂ Y) (r : P×N →L[ℂ] X×Y)
    (hr : ∀ x : (U ⊓ A.prod B : Submodule ℂ (P×N)), (r x.val).1 ∈ C ∧ (r x.val).2 ∈ D)
    (h : ∀ (a : (U ⊓ A.prod B : Submodule ℂ (P×N)) →ₗ[ℂ] A) (b : (U ⊓ A.prod B : Submodule ℂ (P×N)) →ₗ[ℂ] B)
      (q : (U ⊓ A.prod B : Submodule ℂ (P×N)) →L[ℂ] C×D), IsInducing (fun x ↦ (a x,b x)) →
      (∀ x, (a x).val=x.val.1) → (∀ x, (b x).val=x.val.2) →
      (∀ x, (q x).1.val=(r x.val).1) → (∀ x, (q x).2.val=(r x.val).2) → IsInducing q) :
    IsInducing (fun x : (U ⊓ A.prod B : Submodule ℂ (P×N)) ↦ r x.val) := by
  let W := U ⊓ A.prod B
  let a := ((LinearMap.fst ℂ P N).comp W.subtype).codRestrict A (fun x ↦ x.property.2.1)
  let b := ((LinearMap.snd ℂ P N).comp W.subtype).codRestrict B (fun x ↦ x.property.2.2)
  let c := ((ContinuousLinearMap.fst ℂ X Y).comp (r.comp W.subtypeL)).codRestrict C (fun x ↦ (hr x).1)
  let d := ((ContinuousLinearMap.snd ℂ X Y).comp (r.comp W.subtypeL)).codRestrict D (fun x ↦ (hr x).2)
  have hi : IsInducing (fun z : A×B ↦ (z.1.val,z.2.val)) := IsInducing.subtypeVal.prodMap IsInducing.subtypeVal
  have hcd : IsInducing (fun z : C×D ↦ (z.1.val,z.2.val)) := IsInducing.subtypeVal.prodMap IsInducing.subtypeVal
  have hab : IsInducing (fun x : W ↦ (a x,b x)) := hi.of_comp_iff.mp IsInducing.subtypeVal
  exact hcd.comp (h a b (c.prod d) hab (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl))

end ExteriorSubmodules

/-- Apply the two-line estimate to the restrictions of a pair of supported charts. -/
private theorem inducing_of_exterior_chart_restrictions
    (P N X Y A : Type*) [Group A]
    [AddCommGroup P] [Module ℂ P] [TopologicalSpace P]
    [AddCommGroup N] [Module ℂ N] [TopologicalSpace N]
    [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
    (U : Submodule ℂ (P × N)) (P₀ : Submodule ℂ P) (N₀ : Submodule ℂ N)
    (X₀ : Submodule ℂ X) (Y₀ : Submodule ℂ Y) (r : P × N →L[ℂ] X × Y)
    (len : A → ℕ) (hinv : ∀ w, len w⁻¹ = len w) (rho : A → ℂ → ℂ)
    (hdual : ∀ w (z : ℂ), z.re ∈ I₀ → rho w⁻¹ z * rho w (1-z) = 1)
    (p : P → A → SchwartzBergman I₊) (q : N → A → SchwartzBergman I₋)
    (u : X → A → SchwartzBergman (Ioi (1:ℝ))) (v : Y → A → SchwartzBergman (Iio (0:ℝ)))
    (hp : profile[I₊,P₀,A,len,fun x : P₀ ↦ p x.val])
    (hq : profile[I₋,N₀,A,len,fun x : N₀ ↦ q x.val])
    (hu : profile[Ioi (1:ℝ),X₀,A,len,fun x : X₀ ↦ u x.val])
    (hv : profile[Iio (0:ℝ),Y₀,A,len,fun x : Y₀ ↦ v x.val])
    (hsupp : ∀ x : P × N, x.1 ∈ P₀ → x.2 ∈ N₀ → (r x).1 ∈ X₀ ∧ (r x).2 ∈ Y₀)
    (hmatch : ∀ x ∈ U, ∀ w (z : ℂ), z.re ∈ I₀ → (p x.1 w).val z = rho w z * (q x.2 w).val z)
    (hres : ∀ x w, EqOn (u (r x).1 w).val (p x.1 w).val (Complex.re ⁻¹' Ioi 1) ∧
      EqOn (v (r x).2 w).val (q x.2 w).val (Complex.re ⁻¹' Iio 0))
    (hB : ∀ {l t : ℝ}, 0<l → 1<t → l≤t → ∀ j N : ℕ,
      ∃ (K:ℝ) (m:ℕ), 0≤K ∧ ∀ w (f : SchwartzBergman I₊) (g : SchwartzBergman I₋) (C:ℝ),
        (∀ z:ℂ,z.re∈I₀ → f.val z = rho w z*g.val z) → 0≤C →
        (∀ z:ℂ,z.re= -(1/4:ℝ) → (1+(len w:ℝ))^(j+m)*(1+|z.im|)^(N+m)*‖g.val z‖ ≤ C) →
        (∀ z:ℂ,z.re=t → (1+(len w:ℝ))^(j+m)*(1+|z.im|)^(N+m)*‖f.val z‖ ≤ C) →
        ∀ z:ℂ,z.re∈Icc l t → (1+(len w:ℝ))^j*(1+|z.im|)^N*‖f.val z‖ ≤ K*C) :
    IsInducing (fun x : {x : P × N | x ∈ U ∧ x.1 ∈ P₀ ∧ x.2 ∈ N₀} ↦ r x.val) := by
  let W := U ⊓ P₀.prod N₀
  refine inducing_on_restricted_pair U P₀ N₀ X₀ Y₀ r
    (fun x ↦ hsupp x.val x.property.2.1 x.property.2.2) ?_
  intro a b R hab ha hb hc hd
  refine exterior_stage_inducing (W := W) (P := P₀) (N := N₀) (X := X₀) (Y := Y₀) (A := A)
    a b hab R len hinv rho hdual (fun x ↦ p x.val) (fun x ↦ q x.val)
    (fun x ↦ u x.val) (fun x ↦ v x.val) hp hq hu hv ?_ ?_ ?_ hB
  · intro x w z hz
    rw [ha, hb]
    exact hmatch x.val x.property.1 w z hz
  · intro x w
    rw [hc, ha]
    exact (hres x.val w).1
  · intro x w
    rw [hd, hb]
    exact (hres x.val w).2

private theorem support_of_scalar_restriction {A : Type*} {I J : Set ℝ} (V : Set A)
    (a : A → SchwartzBergman I) (b : A → SchwartzBergman J)
    (ha : ∀ w ∉ V, a w = 0) (h : ∀ w, EqOn (b w).val (a w).val (Complex.re ⁻¹' J)) :
    ∀ w ∉ V, b w = 0 := fun w hw ↦ relativeBergman_ext fun z hz ↦
      (h w hz).trans (congrArg (fun f : SchwartzBergman I ↦ f.val z) (ha w hw))

private theorem exterior_restriction_support (V : OpenSubgroup finiteUnits)
    (r : pairs →L[ℂ] exteriorPairs)
    (hr : ∀ (p : pairs) (ω : Ω),
      EqOn (ext₊ (r p).1 ω).val (coord₊ p.1 ω).val (Complex.re ⁻¹' Ioi 1) ∧
      EqOn (ext₋ (r p).2 ω).val (coord₋ p.2 ω).val (Complex.re ⁻¹' Iio 0))
    (x : pairs) (hP : x.1 ∈ sLocalRelativeChartLevel V I₊ isOpen_Ioi ordConnected_Ioi nonempty_Ioi)
    (hN : x.2 ∈ sLocalRelativeChartLevel V I₋ isOpen_Iio ordConnected_Iio nonempty_Iio) :
    (r x).1 ∈ sLocalRelativeChartLevel V (Ioi (1:ℝ)) isOpen_Ioi ordConnected_Ioi nonempty_Ioi ∧
    (r x).2 ∈ sLocalRelativeChartLevel V (Iio (0:ℝ)) isOpen_Iio ordConnected_Iio nonempty_Iio := by
  exact ⟨(mem_sLocalRelativeChartLevel_iff (F := F) (S := S) V (Ioi (1:ℝ)) isOpen_Ioi ordConnected_Ioi nonempty_Ioi ((r x).1)).mpr
    (support_of_scalar_restriction (sLocalRelativeCharacterLevel (F := F) (S := S) V) (coord₊ x.1) (ext₊ (r x).1)
      ((mem_sLocalRelativeChartLevel_iff (F := F) (S := S) V I₊ isOpen_Ioi ordConnected_Ioi nonempty_Ioi x.1).mp hP) (fun w ↦ (hr x w).1)),
    (mem_sLocalRelativeChartLevel_iff (F := F) (S := S) V (Iio (0:ℝ)) isOpen_Iio ordConnected_Iio nonempty_Iio ((r x).2)).mpr
    (support_of_scalar_restriction (sLocalRelativeCharacterLevel (F := F) (S := S) V) (coord₋ x.2) (ext₋ (r x).2)
      ((mem_sLocalRelativeChartLevel_iff (F := F) (S := S) V I₋ isOpen_Iio ordConnected_Iio nonempty_Iio x.2).mp hN) (fun w ↦ (hr x w).2))⟩

private theorem exterior_inducing_with_generators (V : OpenSubgroup finiteUnits)
    {n : ℕ} (gen : Group.Generators (sLocalRelativeCharacterLevel (F := F) (S := S) V) (Fin n))
    (r : pairs →L[ℂ] exteriorPairs)
    (hr : ∀ (p : pairs) (ω : Ω),
      EqOn (ext₊ (r p).1 ω).val (coord₊ p.1 ω).val (Complex.re ⁻¹' Ioi 1) ∧
      EqOn (ext₋ (r p).2 ω).val (coord₋ p.2 ω).val (Complex.re ⁻¹' Iio 0)) :
    let level := {p : pairs | p ∈ sLocalRelativeZetaMatching τ hτ ∧
      p.1 ∈ sLocalRelativeChartLevel V I₊ isOpen_Ioi ordConnected_Ioi nonempty_Ioi ∧
      p.2 ∈ sLocalRelativeChartLevel V I₋ isOpen_Iio ordConnected_Iio nonempty_Iio}
    IsInducing (fun p : level ↦ r p.val) := by
  let Λ := sLocalRelativeCharacterLevel (F := F) (S := S) V
  let A := sLocalRelativeChartLevel (F := F) (S := S) V I₊ isOpen_Ioi ordConnected_Ioi nonempty_Ioi
  let B := sLocalRelativeChartLevel (F := F) (S := S) V I₋ isOpen_Iio ordConnected_Iio nonempty_Iio
  let C := sLocalRelativeChartLevel (F := F) (S := S) V (Ioi (1:ℝ)) isOpen_Ioi ordConnected_Ioi nonempty_Ioi
  let D := sLocalRelativeChartLevel (F := F) (S := S) V (Iio (0:ℝ)) isOpen_Iio ordConnected_Iio nonempty_Iio
  have hp := supported_chart_presentation (F := F) (S := S) V I₊ isOpen_Ioi ordConnected_Ioi nonempty_Ioi gen
  have hq := supported_chart_presentation (F := F) (S := S) V I₋ isOpen_Iio ordConnected_Iio nonempty_Iio gen
  have hu := supported_chart_presentation (F := F) (S := S) V (Ioi (1:ℝ)) isOpen_Ioi ordConnected_Ioi nonempty_Ioi gen
  have hv := supported_chart_presentation (F := F) (S := S) V (Iio (0:ℝ)) isOpen_Iio ordConnected_Iio nonempty_Iio gen
  have hdual (w : Λ) (z : ℂ) (hz : z.re ∈ I₀) : ρ(w.val⁻¹,z) * ρ(w.val,1-z) = 1 :=
    (congrArg (fun c : PontryaginDual Jₛ ↦ sLocalRhoFactor (F := F) (S := S) (twist(c,z))*ρ(w.val,1-z))
      (normSectionCharacter_inv τ hτ w.val)).trans
      ((congrArg (fun c : PontryaginDual Jₛ ↦
        sLocalRhoFactor (F := F) (S := S) (twist(liftχ(w.val)⁻¹,z)) *
        sLocalRhoFactor (F := F) (S := S) (twist(c,1-z)) = 1) (inv_inv liftχ(w.val))).mp
          (decayFourier_rho_mul_reflect (S := S) liftχ(w.val)⁻¹ z hz))
  have applyStage := inducing_of_exterior_chart_restrictions (chart(I₊)) (chart(I₋))
    (chart(Ioi (1:ℝ))) (chart(Iio (0:ℝ))) Λ (sLocalRelativeZetaMatching (F := F) (S := S) τ hτ)
    A B C D r gen.wordLength gen.wordLength_inv (fun w z ↦ ρ(w.val,z)) hdual
  have applyEstimates := applyStage
    (levelChartCoordinate (F := F) (S := S) V I₊ isOpen_Ioi ordConnected_Ioi nonempty_Ioi)
    (levelChartCoordinate (F := F) (S := S) V I₋ isOpen_Iio ordConnected_Iio nonempty_Iio)
    (levelChartCoordinate (F := F) (S := S) V (Ioi (1:ℝ)) isOpen_Ioi ordConnected_Ioi nonempty_Ioi)
    (levelChartCoordinate (F := F) (S := S) V (Iio (0:ℝ)) isOpen_Iio ordConnected_Iio nonempty_Iio) hp hq hu hv
  have hs := exterior_restriction_support (F := F) (S := S) V r hr
  have hm (x : pairs) (hx : x ∈ sLocalRelativeZetaMatching τ hτ) (w : Λ) :=
    (mem_sLocalRelativeZetaMatching_iff (F := F) (S := S) τ hτ x).mp hx w.val
  have hb {l t : ℝ} (hl : 0 < l) (ht : 1 < t) (hle : l ≤ t) (j N : ℕ) :=
    uniform_matching_exterior_bound (F := F) (S := S) τ hτ Λ gen hl ht hle j N
  exact applyEstimates hs hm (fun x w ↦ hr x w.val) (fun hl ht h j N ↦ hb hl ht h j N)

end ExteriorStage

/-- Paper: Corollary 6.1.1.2, p. 283. On the matching pairs supported on the
characters trivial on a fixed open subgroup of the finite units, restriction to
the two exterior half-planes induces the original topology. Both restricted
charts still carry the joint character and height topology. -/
theorem sLocalRelativeZetaMatching_exterior_isInducing (V : OpenSubgroup finiteUnits) :
    let level := {p : pairs | p ∈ sLocalRelativeZetaMatching τ hτ ∧
      p.1 ∈ sLocalRelativeChartLevel V I₊ isOpen_Ioi ordConnected_Ioi nonempty_Ioi ∧
      p.2 ∈ sLocalRelativeChartLevel V I₋ isOpen_Iio ordConnected_Iio nonempty_Iio}
    ∃ r : pairs →L[ℂ] exteriorPairs,
      (∀ (p : pairs) (ω : Ω),
        EqOn (ext₊ (r p).1 ω).val (coord₊ p.1 ω).val (Complex.re ⁻¹' Ioi 1) ∧
        EqOn (ext₋ (r p).2 ω).val (coord₋ p.2 ω).val (Complex.re ⁻¹' Iio 0)) ∧
      IsInducing (fun p : level ↦ r p.val) := by
  refine (sLocal_chart_exterior_restriction (F := F) (S := S)).elim fun r hr ↦ ?_
  let Λ := sLocalRelativeCharacterLevel (F := F) (S := S) V
  have hfg : Λ.FG := sLocalRelativeCharacterLevel_fg (F := F) (S := S) V
  refine (Group.fg_iff_nonempty_finite_generators.mp ((Group.fg_iff_subgroup_fg Λ).mpr hfg)).elim fun n h ↦ ?_
  exact h.elim fun gen ↦ ⟨r, hr, exterior_inducing_with_generators τ hτ V gen r hr⟩

/-- Paper: Corollary 6.1.1.2, p. 283. Every finite product of the local
principal value operators is a closed embedding on the S-local theta quotient.
A place may occur in several factors. -/
theorem sLocalThetaPrincipalValue_list_isClosedEmbedding
    (factors : List {T : Finset (HeightOneSpectrum (𝓞 F)) // T ⊆ S}) :
    IsClosedEmbedding ((factors.map (fun T ↦ sLocalThetaPrincipalValue F T.property)).prod :
      Θₛ →ₗ[ℂ] Θₛ) := by
  induction factors with
  | nil => exact IsClosedEmbedding.id
  | cons T factors ih => exact (sLocalThetaPrincipalValue_isClosedEmbedding (F := F) T.property).comp ih

/-- Paper: Corollary 6.1.1.2, p. 283. Every finite product of the global
principal value operators, counting repeated places, is a closed embedding on
the global theta quotient. -/
theorem globalThetaPrincipalValue_list_isClosedEmbedding
    (factors : List (Finset (HeightOneSpectrum (𝓞 F)))) :
    IsClosedEmbedding ((factors.map (globalThetaPrincipalValue F)).prod :
      GlobalAdelicThetaSpace F →ₗ[ℂ] GlobalAdelicThetaSpace F) := by
  induction factors with
  | nil => exact IsClosedEmbedding.id
  | cons T factors ih => exact (globalThetaPrincipalValue_isClosedEmbedding (F := F) T).comp ih

end RiemannMasullo
