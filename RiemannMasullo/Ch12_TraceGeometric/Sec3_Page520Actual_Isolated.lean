module

public import RiemannMasullo.Ch12_TraceGeometric.Sec3_Page520_Isolated
public import RiemannMasullo.Ch12_TraceGeometric.Sec4_ConcreteCofinalAnnularFamily
import RiemannMasullo.Ch12_TraceGeometric.Sec3_GlobalStripShells
import RiemannMasullo.Ch12_TraceGeometric.Sec4_SharpMassSmallRadius
import RiemannMasullo.Ch12_TraceGeometric.Sec4_SmoothRadiusLawCofinal
import RiemannMasullo.Ch10_TraceSpectral.Sec4b_ProjectedKernels
import RiemannMasullo.AppA_AlgebraicNT.Sec5a

/-! # Actual choices for the three steps of p. 520

Masullo, §12.5, pp. 519–520, with §12.3, p. 514, Theorem 12.4.1.1, pp. 514–519, and
Theorem 11.3.2.1, p. 495.

`Sec3_Page520_Isolated.lean` (#7930) states the shell step, the local step and the comparison step
of the proof on p. 520 as propositions about one set of choices (`Page520Datum`), and proves
`traceFormula_exteriorZeros_iff_page520`: wherever the shell step and the local step can be
realized for every test vanishing on the norm-one classes and every half-width, the conclusion of
`traceFormula_exteriorZeros` (the `sorry` of #5571) holds exactly when the comparison step does.
This file realizes the two steps with actual choices, so that hypothesis is discharged:

* `exists_page520Hypotheses_superset`: for every test, every finite set of places lies in a
  saturated finite set meeting the hypotheses of the first paragraph of p. 520
  (`Page520Hypotheses`). The finite set of the shell step depends on the lift, so the base is
  chosen after the lift, containing it; each condition of p. 520 survives enlarging the base
  (`page520Hypotheses_mono`), and the invariance of a Bruhat test under the integral unit ideles
  outside a finite set is `exists_outsideIntegralIdeleUnits_invariant`.
* `exists_isFundamentalDomain_sProjectedDiagonal`: a Borel fundamental domain of the projected
  `S`-units, which the local step needs.
* `exists_page520Datum_shellStep_localStep`: for every test vanishing on the norm-one classes and
  every half-width there are choices that satisfy the shell step and the local step, and they are
  the actual ones (`Page520Datum.IsActual`): the canonical invariant lift of #7898 with its
  diagonal indentation situation (#7922), and the traces of the smooth annular kernels of
  Theorem 12.4.1.1 along the path `L ↦ (L, √L)` (#7854, on which #7884 is stacked), whose
  small-radius hypothesis is discharged by #7924.
* `traceFormula_exteriorZeros_iff_page520_actual` and
  `traceFormula_exteriorZeros_iff_forall_page520_actual`: with no further hypothesis, the
  conclusion of `traceFormula_exteriorZeros` holds exactly when, for every test and half-width,
  some, or equivalently every, actual datum satisfies the comparison step.
* `exists_page520Datum_comparisonStep_iff`: at a half-width with no zeros on the edges of the
  strip, an actual datum satisfies the comparison step exactly when the exterior zero terms of the
  test sum to zero.

The traces of the local step are the diagonal integrals `∫ K(x, x)` of the actual smooth annular
kernels (`exists_sLocalTrace_sqrtPath_annularOrbitKernelFamily`), not the traces of their
compressions to the full Paley–Wiener band
(`exists_sLocalTrace_sqrtPath_compressedTrace_sub_sharpMass_tendsto_zero_noSharp`): the latter
is proved only for tests of a single angular type. Given the local step, a change of the traces
by `o(1)` along the filter does not change the comparison step, so the choice does not change any
of the equivalences. Nothing imports this file; it imports `Sec3_Page520_Isolated`, whose
definitions it uses. -/

@[expose] public noncomputable section

open Filter Function IsDedekindDomain MeasureTheory NumberField Set
open scoped ENNReal NNReal NumberField.AdeleRing Topology

namespace RiemannMasullo.Isolated

set_option quotPrecheck false

attribute [local instance] instIdeleClassMeasurableSpaceSec1 instIdeleClassBorelSpaceSec1
  instIdeleClassT2Sec1 instIdeleClassLocallyCompactSec1 instIdeleClassSecondCountableSec1
  instIdeleClassHaarMeasureSec1 instFiniteCompletionUnitsLocallyCompactSec4b
  instSpectralQuotientPolynormableSec3 instSIdeleQuotientMeasurableSpaceSec1
  instNormOneSIdeleQuotientMeasurableSpaceSec1 instSIdeleLocallyCompactSec1
  instSIdeleT2Sec4 instIdeleMeasurableSpaceSec1a instSAdeleMeasurableSpaceSec1
  instSIdeleQuotientBorelSpaceSec1 instSIdeleQuotientT2Sec1
  instSIdeleQuotientLocallyCompactSec1 instSIdeleQuotientSecondCountableSec1

variable {F : Type*} [Field F] [NumberField F]

local notation "V" => HeightOneSpectrum (𝓞 F)
local notation "I𝔽" => IdeleGroup (𝓞 F) F
local notation "H𝔽" => IdeleGroup.principalSubgroup (𝓞 F) F
local notation "C𝔽" => IdeleClassGroup (𝓞 F) F
local notation "C₁" => (ideleClassNorm F).ker
local notation "μ𝔽" => ideleClassTamagawaMeasure F
local notation "m𝔽" => (continuousIdeleClassNorm F : C𝔽 →ₜ* ℝ≥0ˣ)
local notation "hm𝔽" => (⟨isProperMap_ideleClassNorm F, ideleClassNorm_ne_one (F := F)⟩ :
  IsModulation m𝔽)
local notation "M(" φ ", " c ")" =>
  modulatedFourierMellin m𝔽 univ hm𝔽 μ𝔽 (φ : BruhatCompactSupport C𝔽).val c
local notation "twist(" χ ", " s ")" => ideleClassNormTwist (F := F) χ s
local notation "ord(" χ ", " s ")" =>
  MeromorphicOn.divisor (continuedCompletedHeckeL (F := F) χ) univ s
local notation "exteriorZeros(" τ ", " α ")" =>
  {z : {χ : PontryaginDual C𝔽 // ∀ t : ℝ≥0ˣ, χ (τ t) = 1} × ℂ //
    0 < ord(z.1.val, z.2) ∧ α ≤ |z.2.re - 1 / 2|}
local notation "zeroTerm(" φ ", " z ")" =>
  ((ord((z).val.1.val, (z).val.2) : ℤ) : ℂ) * M(φ, twist((z).val.1.val, (z).val.2 - 1 / 2))
local notation "normR(" g ")" => (((ideleClassNorm F g).val : ℝ))

attribute [local instance] instIdeleT2Page520 instIdeleLocallyCompactPage520
  instIdeleSecondCountablePage520 instIdeleBorelPage520

section Base

/-- Paper: (6.1.2.2), p. 288. Enlarging the finite set of places shrinks the group of idele
units that are one at the infinite places and at the places of the set and integral units
elsewhere. -/
theorem outsideIntegralIdeleUnits_antitone {S S' : Finset V} (h : S ⊆ S') :
    outsideIntegralIdeleUnits F S' ≤ outsideIntegralIdeleUnits F S := by
  intro g hg
  obtain ⟨h1, h2, h3⟩ := (mem_outsideIntegralIdeleUnits_iff g).1 hg
  refine (mem_outsideIntegralIdeleUnits_iff g).2 ⟨h1, fun w hw ↦ h2 w (h hw), fun w hw ↦ ?_⟩
  by_cases hw' : w ∈ S'
  · have hg1 : g.val.2 w = 1 := h2 w hw'
    have hmul : g.val.2 w * (g⁻¹).val.2 w = 1 :=
      congrArg (fun x : AdeleRing (𝓞 F) F ↦ x.2 w) (Units.mul_inv g)
    have hginv : (g⁻¹).val.2 w = 1 := by rwa [hg1, one_mul] at hmul
    rw [hg1, hginv]
    exact ⟨one_mem _, one_mem _⟩
  · exact h3 w hw'

/-- Paper: Theorem 12.5.1.1, p. 520, first paragraph. The hypotheses that p. 520 places on the
finite set of places survive enlarging it, as long as the larger ring of `S`-integers still has
trivial Picard group: the ramified places stay in the set, the test stays invariant under the
smaller group of outside integral unit ideles, and the support bound still holds at the places
left outside. -/
theorem page520Hypotheses_mono {φ : BruhatCompactSupport C𝔽} {S S' : Finset V}
    (hS : Page520Hypotheses φ S) (h : S ⊆ S')
    (hPic : Subsingleton (CommRing.Pic ((S' : Set V).integer F))) :
    Page520Hypotheses φ S' := by
  obtain ⟨-, hRam, hOut, B, hB, hBS⟩ := hS
  exact ⟨hPic, fun v hv ↦ h (hRam v hv),
    fun a c ↦ hOut ⟨a.val, outsideIntegralIdeleUnits_antitone h a.property⟩ c,
    B, hB, fun v hv ↦ hBS v fun hv' ↦ hv (h hv')⟩

/-- A Hecke character unramified at every finite place outside `T` is trivial on the classes of
the outside integral unit ideles of `T`. -/
private theorem heckeCharacter_outsideIntegralIdeleUnits_eq_one {T : Finset V}
    {c : HeckeCharacter (𝓞 F) F} (hc : c ∈ unramifiedOutside F T)
    (a : outsideIntegralIdeleUnits F T) :
    c (QuotientGroup.mk a.val) = 1 := by
  classical
  obtain ⟨h1, hT, hout⟩ := (mem_outsideIntegralIdeleUnits_iff a.val).1 a.property
  obtain ⟨-, heq⟩ := heckeCharacter_eq_prod_restrictions F c a.val
  rw [heq]
  have harch (w : InfinitePlace F) : infinitePlaceRestriction F w c
      (Units.map ((Pi.evalRingHom _ w).comp (RingHom.fst _ _)).toMonoidHom a.val) = 1 := by
    have hu : Units.map ((Pi.evalRingHom _ w).comp (RingHom.fst _ _)).toMonoidHom a.val = 1 :=
      Units.ext (by
        change a.val.val.1 w = 1
        rw [h1]
        rfl)
    rw [hu, map_one]
  have hfin (v : V) : finitePlaceRestriction F v c
      (Units.map ((RestrictedProduct.evalRingHom (fun w : V ↦ w.adicCompletion F) v).comp
        (RingHom.snd _ _)).toMonoidHom a.val) = 1 := by
    by_cases hv : v ∈ T
    · have hu : Units.map ((RestrictedProduct.evalRingHom (fun w : V ↦ w.adicCompletion F) v).comp
          (RingHom.snd _ _)).toMonoidHom a.val = 1 :=
        Units.ext (hT v hv)
      rw [hu, map_one]
    · have hmul (x y : I𝔽) (hxy : x * y = 1) : x.val.2 v * y.val.2 v = 1 :=
        congrArg (fun z : AdeleRing (𝓞 F) F ↦ z.2 v) (congrArg Units.val hxy)
      let u : (v.adicCompletionIntegers F)ˣ :=
        ⟨⟨a.val.val.2 v, (hout v hv).1⟩, ⟨(a.val⁻¹).val.2 v, (hout v hv).2⟩,
          Subtype.ext (hmul _ _ (mul_inv_cancel a.val)),
          Subtype.ext (hmul _ _ (inv_mul_cancel a.val))⟩
      have hu : Units.map ((RestrictedProduct.evalRingHom (fun w : V ↦ w.adicCompletion F) v).comp
          (RingHom.snd _ _)).toMonoidHom a.val =
          Units.map (v.adicCompletionIntegers F).subtype.toMonoidHom u :=
        Units.ext rfl
      rw [hu]
      exact (mem_unramifiedOutside_iff F T c).1 hc v hv u
  simp only [harch, hfin, Finset.prod_const_one, finprod_one, mul_one]

/-- Paper: Definition D.1.5.3(1), p. 762, and §3.1.2, p. 121. Every compactly supported Bruhat
test on the idele classes is invariant under the classes of the integral unit ideles outside some
finite set of places, and so outside every larger one. A Bruhat test is fixed by a good
subgroup `k`, which is the annihilator of the characters trivial on it. These are generated by
a compact set, which lies in the open set of characters unramified outside a single finite set
(`isOpen_unramifiedOutside`, `iUnion_unramifiedOutside`); such characters are trivial on the
classes of the outside integral unit ideles, which therefore lie in `k`. -/
theorem exists_outsideIntegralIdeleUnits_invariant (φ : BruhatCompactSupport C𝔽) :
    ∃ T : Finset V, ∀ S : Finset V, T ⊆ S → ∀ (a : outsideIntegralIdeleUnits F S) (c : C𝔽),
      φ.val (QuotientGroup.mk a.val * c) = φ.val c := by
  classical
  obtain ⟨k, hk, hfix, -⟩ := ((mem_bruhatSmoothSubmodule_iff _).1 φ.property.1) 0
  let D := lcaAnnihilator k
  obtain ⟨C, -, hC, hgen⟩ := hk.2.2
  let toComplex : Circle →ₜ* ℂ := ⟨Circle.coeHom, continuous_subtype_val⟩
  let e (χ : D) : HeckeCharacter (𝓞 F) F := toComplex.comp χ.val
  have he : Continuous e :=
    (ContinuousMonoidHom.continuous_comp_right toComplex).comp continuous_subtype_val
  let W (T : Finset V) : Set D := e ⁻¹' (unramifiedOutside F T : Set (HeckeCharacter (𝓞 F) F))
  have hWo (T : Finset V) : IsOpen (W T) := (unramifiedOutside F T).isOpen.preimage he
  have hmono {T T' : Finset V} (hTT' : T ⊆ T') : W T ⊆ W T' := by
    intro χ hχ
    change ∀ v ∉ T, (e χ).IsUnramifiedAt v at hχ
    change ∀ v ∉ T', (e χ).IsUnramifiedAt v
    exact fun v hv ↦ hχ v fun hvT ↦ hv (hTT' hvT)
  have hcover : C ⊆ ⋃ T, W T := by
    intro χ _
    have hmem : e χ ∈ (⋃ T : Finset V,
        (unramifiedOutside F T : Set (HeckeCharacter (𝓞 F) F))) := by
      rw [iUnion_unramifiedOutside F]
      exact mem_univ _
    obtain ⟨T, hT⟩ := mem_iUnion.mp hmem
    exact mem_iUnion.mpr ⟨T, hT⟩
  have hdir : Directed (· ⊆ ·) W := fun T T' ↦
    ⟨T ∪ T', hmono Finset.subset_union_left, hmono Finset.subset_union_right⟩
  obtain ⟨T₀, hT₀⟩ := hC.elim_directed_cover W hWo hcover hdir
  let ev (x : C𝔽) : D →* Circle := ⟨⟨fun χ ↦ χ.val x, rfl⟩, fun _ _ ↦ rfl⟩
  let P : Subgroup D := ⨅ a : outsideIntegralIdeleUnits F T₀, (ev (QuotientGroup.mk a.val)).ker
  have hCP : C ⊆ P := by
    intro χ hχ
    refine Subgroup.mem_iInf.mpr fun a ↦ ?_
    change χ.val (QuotientGroup.mk a.val) = 1
    apply Circle.coe_injective
    exact heckeCharacter_outsideIntegralIdeleUnits_eq_one (hT₀ hχ) a
  have hP : ⊤ ≤ P := hgen ▸ (Subgroup.closure_le _).mpr hCP
  refine ⟨T₀, fun S hS a c ↦ ?_⟩
  have ha : (QuotientGroup.mk a.val : C𝔽) ∈ k := by
    rw [← lcaDualAnnihilator_annihilator k hk.1, mem_lcaDualAnnihilator_iff]
    intro χ
    exact Subgroup.mem_iInf.mp (hP (Subgroup.mem_top χ))
      ⟨a.val, outsideIntegralIdeleUnits_antitone hS a.property⟩
  exact hfix ⟨_, ha⟩ c

/-- Only finitely many finite places contain the different, that is, ramify over `ℚ`. -/
private theorem finite_setOf_differentIdeal_le :
    {v : V | differentIdeal ℤ (𝓞 F) ≤ v.asIdeal}.Finite :=
  (Ideal.finite_factors (differentIdeal_ne_bot (A := ℤ) (B := 𝓞 F))).subset
    fun _ hv ↦ Ideal.dvd_iff_le.mpr hv

/-- Only finitely many finite places have residue cardinality below a given bound. -/
private theorem finite_setOf_absNorm_lt (B : ℝ) :
    {v : V | (v.asIdeal.absNorm : ℝ) < B}.Finite :=
  (Ring.HasFiniteQuotients.finite_absNorm_heightOneSpectrum_le (S := 𝓞 F) ⌈B⌉₊).subset
    fun v hv ↦ by
      change v.asIdeal.absNorm ≤ ⌈B⌉₊
      exact_mod_cast (le_of_lt hv).trans (Nat.le_ceil B)

/-- The support of a compactly supported test has norm and inverse norm bounded. -/
private theorem exists_tsupport_norm_bound (φ : BruhatCompactSupport C𝔽) :
    ∃ B : ℝ, ∀ g ∈ tsupport φ.val, normR(g) < B ∧ (normR(g))⁻¹ < B := by
  have hc : Continuous (fun g : C𝔽 ↦ normR(g)) :=
    NNReal.continuous_coe.comp (Units.continuous_val.comp
      (isProperMap_ideleClassNorm F).continuous)
  have hc' : Continuous (fun g : C𝔽 ↦ (normR(g))⁻¹) :=
    hc.inv₀ fun g ↦ (NNReal.coe_pos.mpr (Units.zero_lt _)).ne'
  obtain ⟨M₁, hM₁⟩ := φ.property.2.exists_bound_of_continuousOn hc.continuousOn
  obtain ⟨M₂, hM₂⟩ := φ.property.2.exists_bound_of_continuousOn hc'.continuousOn
  refine ⟨max M₁ M₂ + 1, fun g hg ↦ ⟨?_, ?_⟩⟩
  · have h := (le_abs_self _).trans (Real.norm_eq_abs _ ▸ hM₁ g hg)
    linarith [le_max_left M₁ M₂]
  · have h := (le_abs_self _).trans (Real.norm_eq_abs _ ▸ hM₂ g hg)
    linarith [le_max_right M₁ M₂]

/-- Paper: Theorem 12.5.1.1, p. 520, first paragraph, with Remark A.1.5.3, p. 544. For every
test, every finite set `T` of places lies in a finite set `S` that is saturated (closed under the
places over the same rational prime) and meets the hypotheses of p. 520 for the test
(`Page520Hypotheses`): trivial Picard group of the `S`-integers, the ramified places, invariance
under the outside integral unit ideles, and the support bound.
Reconstruction: p. 520 chooses the base from the test alone. The shell step needs a base that
contains a finite set depending on the lift (`globalStripGeometricKernel_offBase_shells_eq_zero`),
so the base is chosen after the lift: the union of `T`, the ramified places, a set outside which
the test is invariant (`exists_outsideIntegralIdeleUnits_invariant`) and the places of residue
cardinality below the support bound, enlarged to a saturated set with trivial Picard group
(`exists_saturated_subsingleton_picard_superset`); every condition survives the enlargement
(`page520Hypotheses_mono`).
Deviation: as in `Page520Hypotheses`, the places where the character is ramified enter through the
invariance of the test under the outside integral unit ideles. -/
theorem exists_page520Hypotheses_superset (φ : BruhatCompactSupport C𝔽) (T : Finset V) :
    ∃ S : Finset V, T ⊆ S ∧ (∀ v ∈ S, ∀ w : V, w.under (𝓞 ℚ) = v.under (𝓞 ℚ) → w ∈ S) ∧
      Page520Hypotheses φ S := by
  classical
  obtain ⟨T₁, hT₁⟩ := exists_outsideIntegralIdeleUnits_invariant φ
  obtain ⟨B, hB⟩ := exists_tsupport_norm_bound φ
  let S₀ : Finset V := T ∪ T₁ ∪ (finite_setOf_differentIdeal_le (F := F)).toFinset ∪
    (finite_setOf_absNorm_lt (F := F) B).toFinset
  obtain ⟨S, hS₀, hSat, hPic⟩ := exists_saturated_subsingleton_picard_superset S₀
  have hsub {v : V} (hv : v ∈ S₀) : v ∈ S := hS₀ hv
  refine ⟨S, fun v hv ↦ hsub (by simp [S₀, hv]), hSat, hPic,
    fun v hv ↦ hsub (by simp [S₀, hv]),
    hT₁ S (fun v hv ↦ hsub (by simp [S₀, hv])), B, hB, fun v hv ↦ ?_⟩
  by_contra hlt
  exact hv (hsub (by simp [S₀, not_le.mp hlt]))

end Base

section FundamentalDomain

attribute [local instance] instSIdeleSecondCountableSec1

/-- Paper: Remark 12.2.1.4, p. 507, and Lemma A.5.2.10, p. 572. The projected `S`-units have a
Borel fundamental domain in the `S`-ideles: a Borel transversal of their orbits
(`exists_borel_orbit_transversal`). It is a hypothesis of the local step of Theorem 12.4.1.1
(`exists_sLocalTrace_sqrtPath_annularOrbitKernelFamily`). -/
theorem exists_isFundamentalDomain_sProjectedDiagonal (S : Finset V) :
    ∃ D : Set (SAdeleRing F S)ˣ,
      IsFundamentalDomain (sProjectedDiagonal F S) D (sMultiplicativeTamagawaMeasure F S) := by
  let : BorelSpace (SAdeleRing F S)ˣ := sIdeleGroup_borelSpace
  let : DiscreteTopology (sProjectedDiagonal F S) := discreteTopology_sProjectedDiagonal
  let : Countable (sProjectedDiagonal F S) :=
    TopologicalSpace.separableSpace_iff_countable.mp inferInstance
  let : IsClosed ((sProjectedDiagonal F S : Subgroup (SAdeleRing F S)ˣ) :
    Set (SAdeleRing F S)ˣ) := isClosed_sProjectedDiagonal
  obtain ⟨Δ, hΔm, -, hΔb⟩ := exists_borel_orbit_transversal (H := sProjectedDiagonal F S)
    (X := (SAdeleRing F S)ˣ) MeasurableSet.empty (Set.injOn_empty _)
  refine ⟨Δ, IsFundamentalDomain.mk' hΔm.nullMeasurableSet fun x ↦ ?_⟩
  obtain ⟨y, hy⟩ := hΔb.surjective
    (Quotient.mk (MulAction.orbitRel (sProjectedDiagonal F S) (SAdeleRing F S)ˣ) x)
  obtain ⟨h, hh⟩ := Quotient.eq.mp hy
  have hh' : h • x = y.val := hh
  refine ⟨h, show h • x ∈ Δ by rw [hh']; exact y.property, fun h' hh₂ ↦ ?_⟩
  have hh₂' : h' • x ∈ Δ := hh₂
  have hsame : (⟨h' • x, hh₂'⟩ : Δ) = y :=
    hΔb.injective ((Quotient.sound
      (s := MulAction.orbitRel (sProjectedDiagonal F S) (SAdeleRing F S)ˣ) (a := h' • x) (b := x)
      ⟨h', rfl⟩).trans hy.symm)
  have hxy : (h' : (SAdeleRing F S)ˣ) * x = (h : (SAdeleRing F S)ˣ) * x :=
    (congrArg Subtype.val hsame).trans hh'.symm
  exact Subtype.ext (mul_right_cancel hxy)

end FundamentalDomain

section Actual

local notation "hs₁(" hs ")" => (lt_of_lt_of_le (by norm_num : (1 : ℝ) < 3) hs)
local notation "hs₀(" hs ")" => (le_of_lt (zero_lt_one.trans hs₁(hs)))
local notation "hStrip(" hα ")" => (neg_nonpos.mpr hα |>.trans hα)
local notation "stripK(" hα ", " hs ", " φ ")" =>
  (∃ K, sobolevProjectiveKernelOperator (F := F) hα hs₀(hs) K =
    (hardySobolevTestAction μ𝔽 m𝔽 _ _ _ (hStrip(hα)) hs₀(hs) φ).comp
      (spectralProjection (F := F) (1 / 2) hα hs₀(hs)))

open scoped ContDiff in
/-- Paper: Theorem 12.5.1.1, pp. 519–520, with Theorem 11.3.2.1, p. 495, Proposition 12.2.2.2(2),
p. 508, and Theorem 12.4.1.1, pp. 514–519. A datum of p. 520 is *actual* when its choices are the
objects that the library constructs for the shell step and the local step, not arbitrary ones:
* the base `S` is saturated (closed under the places over the same rational prime);
* the measure on the ideles is the multiplicative Tamagawa measure, the indentation is
  normalized (12.2.2.2) and constant along the canonical norm section, the domain lies in the
  `S`-local stratum and forms, with some `U`, a diagonal indentation situation (Situation
  12.2.2.1) whose image in the idele classes is the D′-sequence of the datum;
* the filter is the image of `atTop` under the square-root path `L ↦ (L, √L)`, and the trace at
  `(λ, λ′)` is the integral, for the Sobolev weight of order `s`, of the diagonal of the smooth
  annular kernel `K(x, y) = √(N x N y) κ(x, y) / (c_S w_s(ℓ y))` of Theorem 12.4.1.1. Here `κ` is
  the periodization over the projected `S`-units of the cutoff kernel of the lift `f` of the
  datum, with the radial cutoff `ρ` the difference of the averaged cutoffs of a smooth
  probability law `σ` on `[λ - ε, λ]` and of its image under inversion, and the frequency
  cutoff the averaged cutoff of a smooth probability law `γ` on `[λ′ - ε, λ′]`,
  `ε = 1/(1 + |λ|)`.
Reconstruction: p. 520 names only the base, the test and the kernel. The shell side is the
canonical invariant lift of #7898 with the situation of `exists_sLocal_diagonalIndentationSituation`
(`exists_normSection_invariant_globalStripGeometricKernel_offBase_shells_eq_zero`, #7922). The
local side is the explicit cofinal family of `exists_sLocalTrace_sqrtPath_annularOrbitKernelFamily`
(#7854).
Deviation: The trace is the diagonal integral `∫ K(x, x)` of the actual kernel, not the trace of
its compression to the full Paley–Wiener band that the docstring of `Page520Datum` intends: #7884
compares those compressed traces with the sharp masses only for tests of a single angular type.
Given the local step, a change of the traces by `o(1)` along the filter does not change the
comparison step, so the two readings give the same comparison step. -/
def Page520Datum.IsActual {φ : BruhatCompactSupport C𝔽} {β : ℝ} {hβ : 0 < β}
    (d : Page520Datum φ hβ) : Prop :=
  (∀ v ∈ d.S, ∀ w : V, w.under (𝓞 ℚ) = v.under (𝓞 ℚ) → w ∈ d.S) ∧
  d.μ = multiplicativeTamagawaMeasure F ∧ IsIndentation H𝔽 Measure.count d.b ∧
  (∀ (t : ℝ≥0ˣ) (x : I𝔽), d.b (x * canonicalIdeleNormSection F t) = d.b x) ∧
  (∃ U : ℕ → Set I𝔽, IsDiagonalIndentationSituation H𝔽 d.μ d.D U ∧
    d.U = fun n ↦ QuotientGroup.mk' H𝔽 '' U n) ∧
  d.D ⊆ sLocalDivisorialStratum F d.S ∧
  d.l = map (fun L : ℝ ↦ (L, Real.sqrt L)) atTop ∧
  let ε (p : ℝ × ℝ) := (1 + |p.1|)⁻¹
  let N (q : SIdeleQuotient F d.S) : ℝ := (continuousSIdeleQuotientNorm F d.S q).val
  let ℓ := logSIdeleQuotientNorm F d.S
  let ν := intervalSobolevMeasure (sLocalQuotientTamagawaMeasure F d.S) ℓ 0 0 d.s
  ∃ (σ γ : ℝ × ℝ → Measure ℝ) (κ : ℝ × ℝ → SIdeleQuotient F d.S → SIdeleQuotient F d.S → ℂ),
    (∀ p, IsProbabilityMeasure (σ p) ∧ IsProbabilityMeasure (γ p) ∧
      σ p (Icc (p.1 - ε p) p.1)ᶜ = 0 ∧ γ p (Icc (p.2 - ε p) p.2)ᶜ = 0) ∧
    let ρ (p : ℝ × ℝ) (q : SIdeleQuotient F d.S) := avgCutoff (σ p) (N q) -
      avgCutoff ((σ p).map (Inv.inv : ℝ → ℝ)) (N q)
    let w (p : ℝ × ℝ) (r : ℝ) : ℂ := avgCutoff (γ p) r
    (∀ p, ContDiff ℝ (∞ : ℕ∞ω) (avgCutoff (σ p)) ∧ ContDiff ℝ (∞ : ℕ∞ω) (w p)) ∧
    (∀ p (x y : (SAdeleRing F d.S)ˣ), κ p (QuotientGroup.mk x) (QuotientGroup.mk y) =
      ∑' ξ : sProjectedDiagonal F d.S, sLocalTraceCutoffKernel d.f
        (fun z ↦ (ρ p (QuotientGroup.mk z) : ℂ))
        (fun z ↦ w p ((∏ v : InfinitePlace F, ‖(z : SAdeleRing F d.S).1 v‖ ^ InfinitePlace.mult v) *
          ∏ v : d.S, ‖(z : SAdeleRing F d.S).2 v‖)) x (ξ.val * y).val) ∧
    ∀ p, d.trace p = ∫ q, (Real.sqrt (N q * N q) : ℂ) * κ p q q /
      ((sLocalTraceMeasureFactor d.S : ℂ) * (intervalSobolevDensity 0 0 d.s (ℓ q) : ℂ)) ∂ν

/-- Paper: Theorem 12.5.1.1, pp. 519–520, with Theorem 11.3.2.1, p. 495, and Theorem 12.4.1.1,
pp. 514–519. For every test vanishing on the norm-one classes and every half-width `β > 0` there
is an actual datum (`Page520Datum.IsActual`) that satisfies the shell step and the local step of
p. 520. The base is chosen after the lift: the canonical invariant lift has a finite set `T` of
places outside which its shells vanish, and the base is a saturated set containing `T` that meets
the hypotheses of p. 520 (`exists_page520Hypotheses_superset`). The shell step is then
`exists_normSection_invariant_globalStripGeometricKernel_offBase_shells_eq_zero` (#7922), and the
local step is `exists_sLocalTrace_sqrtPath_annularOrbitKernelFamily` (#7854) for a lift of the test
(`exists_sLocalTraceLift`), with its small-radius hypothesis supplied by
`exists_sLocalTraceSharpMass_smallRadius_bound` (#7924), a Borel fundamental domain of the
projected `S`-units and the projection of the canonical norm section.
Reconstruction: p. 520 fixes the base from the test before choosing the lift; for a base fixed
first the shell step can fail (see `Sec3_GlobalStripShells`). This is the hypothesis of
`traceFormula_exteriorZeros_iff_page520`, for actual choices.
Deviation: The global Sobolev order is `s = 3`. The traces are the diagonal integrals of the
actual smooth annular kernels, not the traces of their compressions to the full band (see
`Page520Datum.IsActual`); the latter are compared with the sharp masses only for tests of a single
angular type, and every test is allowed here. -/
theorem exists_page520Datum_shellStep_localStep (φ : BruhatCompactSupport C𝔽)
    (hφ : ∀ g : C₁, φ.val g = 0) {β : ℝ} (hβ : 0 < β) :
    ∃ d : Page520Datum φ hβ, d.IsActual ∧ Page520ShellStep d ∧ Page520LocalStep d := by
  classical
  have hs : (3 : ℝ) ≤ 3 := le_rfl
  have hK : stripK(hβ.le, hs, φ) :=
    stripTestAction_spectralProjection_has_projectiveKernel (1 / 2) hβ.le hs₀(hs) φ
  obtain ⟨χ, hχ⟩ := exists_spectralBasepointChoice F
  obtain ⟨b, hb, hbinv, T, hT⟩ :=
    exists_normSection_invariant_globalStripGeometricKernel_offBase_shells_eq_zero φ hφ hβ hs hK
      χ hχ
  obtain ⟨S, hTS, hSat, hS⟩ := exists_page520Hypotheses_superset φ T
  have hPic := hS.1
  have hRam := hS.2.1
  have hOut := hS.2.2.1
  obtain ⟨D, U, hSit, hDS, hrest⟩ := hT S hTS hSat hPic
  dsimp only at hrest
  have hcut := hrest.2.1
  obtain ⟨f, hf⟩ := exists_sLocalTraceLift hPic φ hOut
  obtain ⟨Dₛ, hDₛ⟩ := exists_isFundamentalDomain_sProjectedDiagonal S
  let π := Units.map (adeleProjection F S).toMonoidHom
  let τₛ : ℝ≥0ˣ →ₜ* (SAdeleRing F S)ˣ := ⟨π.comp (canonicalIdeleNormSection F),
    (Continuous.units_map _ (continuous_adeleProjection F S)).comp
      (canonicalIdeleNormSection_continuous F)⟩
  have hτₛ : RightInverse τₛ (sIdeleNorm F S) := sIdeleNorm_project_canonicalSection F S
  obtain ⟨σ, γ, κ, hlaw, hrest'⟩ :=
    exists_sLocalTrace_sqrtPath_annularOrbitKernelFamily φ hPic hRam hOut f hf τₛ hτₛ Dₛ hDₛ
      (s := 3) (by norm_num) (exists_sLocalTraceSharpMass_smallRadius_bound f)
  obtain ⟨hsmooth, hκ, -, hlim⟩ := hrest'
  have hH : IsClosed (H𝔽 : Set I𝔽) := (ideleGroup_quotient.{_, 0} F).2.1
  let : DiscreteTopology H𝔽 :=
    isDiscrete_iff_discreteTopology.mp (ideleGroup_quotient.{_, 0} F).2.2.1
  let : (multiplicativeTamagawaMeasure F).IsHaarMeasure :=
    (multiplicativeTamagawaMeasures_existsUnique F).exists.choose_spec.1
  have hUq : IsDPrimeSequence μ𝔽 (fun n ↦ QuotientGroup.mk' H𝔽 '' U n) :=
    IsDiagonalIndentationSituation.quotient H𝔽 hH (ideleClassTamagawaMeasure_isWeil F) hSit
  have hUB (n : ℕ) : MeasurableSet (QuotientGroup.mk' H𝔽 '' U n) :=
    (QuotientGroup.isOpenMap_coe (U n) (hSit.2.2 n).2.1).measurableSet
  let N (q : SIdeleQuotient F S) : ℝ := (continuousSIdeleQuotientNorm F S q).val
  let ℓ := logSIdeleQuotientNorm F S
  let ν := intervalSobolevMeasure (sLocalQuotientTamagawaMeasure F S) ℓ 0 0 3
  let trace (p : ℝ × ℝ) : ℂ := ∫ q, (Real.sqrt (N q * N q) : ℂ) * κ p q q /
    ((sLocalTraceMeasureFactor S : ℂ) * (intervalSobolevDensity 0 0 3 (ℓ q) : ℂ)) ∂ν
  let d : Page520Datum φ hβ :=
    { S := S, hS := hS, f := f, hf := hf, s := 3, hs := hs, hK := hK,
      U := fun n ↦ QuotientGroup.mk' H𝔽 '' U n, hU := hUq, hBorel := hUB,
      μ := multiplicativeTamagawaMeasure F, D := D, b := b,
      l := map (fun L : ℝ ↦ (L, Real.sqrt L)) atTop, trace := trace }
  refine ⟨d, ⟨hSat, rfl, hb, hbinv, ⟨U, hSit, rfl⟩, hDS, rfl, σ, γ, κ, hlaw, hsmooth, hκ,
    fun _ ↦ rfl⟩, hcut, inferInstance, symmetricRadiusPath_cofinal, ?_⟩
  exact tendsto_map'_iff.mpr hlim

end Actual

section Corollaries

/-- Paper: Theorem 12.5.1.1, pp. 519–520, with §12.3, p. 514, Theorem 12.4.1.1, p. 514, and
Theorem 11.3.2.1, p. 495. Fix a norm section `τ`. With no further hypothesis, the conclusion of
`traceFormula_exteriorZeros` holds for every test and every half-width exactly when, for every
test vanishing on the norm-one classes and every half-width, some choices satisfy the shell step,
the local step and the comparison step of p. 520. This is `traceFormula_exteriorZeros_iff_page520`
with its hypothesis discharged by `exists_page520Datum_shellStep_localStep`.
Reconstruction: the three steps are those of `Sec3_Page520_Isolated`.
Deviation: none beyond those of the three steps. -/
theorem traceFormula_exteriorZeros_iff_page520_unconditional (τ : ℝ≥0ˣ →ₜ* C𝔽)
    (hτ : RightInverse τ (ideleClassNorm F)) :
    (∀ φ : BruhatCompactSupport C𝔽, (∀ g : C₁, φ.val g = 0) → ∀ {α : ℝ}, 0 < α →
      HasSum (fun z : exteriorZeros(τ, α) ↦ zeroTerm(φ, z)) 0) ↔
    ∀ φ : BruhatCompactSupport C𝔽, (∀ g : C₁, φ.val g = 0) → ∀ {β : ℝ} (hβ : 0 < β),
      ∃ d : Page520Datum φ hβ,
        Page520ShellStep d ∧ Page520LocalStep d ∧ Page520ComparisonStep d :=
  traceFormula_exteriorZeros_iff_page520 τ hτ fun φ hφ _ hβ ↦
    let ⟨d, _, h₂, h₄⟩ := exists_page520Datum_shellStep_localStep φ hφ hβ
    ⟨d, h₂, h₄⟩

/-- Paper: Theorem 12.5.1.1, pp. 519–520. Fix a norm section `τ`. With no further hypothesis, the
conclusion of `traceFormula_exteriorZeros` holds for every test and every half-width exactly when
every choice that satisfies the shell step and the local step also satisfies the comparison step.
This is `traceFormula_exteriorZeros_iff_forall_page520` with its hypothesis discharged by
`exists_page520Datum_shellStep_localStep`.
Reconstruction: the three steps are those of `Sec3_Page520_Isolated`.
Deviation: none beyond those of the three steps. -/
theorem traceFormula_exteriorZeros_iff_forall_page520_unconditional (τ : ℝ≥0ˣ →ₜ* C𝔽)
    (hτ : RightInverse τ (ideleClassNorm F)) :
    (∀ φ : BruhatCompactSupport C𝔽, (∀ g : C₁, φ.val g = 0) → ∀ {α : ℝ}, 0 < α →
      HasSum (fun z : exteriorZeros(τ, α) ↦ zeroTerm(φ, z)) 0) ↔
    ∀ φ : BruhatCompactSupport C𝔽, (∀ g : C₁, φ.val g = 0) → ∀ {β : ℝ} (hβ : 0 < β)
      (d : Page520Datum φ hβ),
        Page520ShellStep d → Page520LocalStep d → Page520ComparisonStep d :=
  traceFormula_exteriorZeros_iff_forall_page520 τ hτ fun φ hφ _ hβ ↦
    let ⟨d, _, h₂, h₄⟩ := exists_page520Datum_shellStep_localStep φ hφ hβ
    ⟨d, h₂, h₄⟩

/-- Paper: Theorem 12.5.1.1, pp. 519–520, with §12.3, p. 514, Theorem 12.4.1.1, p. 514, and
Theorem 11.3.2.1, p. 495. Fix a norm section `τ`. With no further hypothesis, the conclusion of
`traceFormula_exteriorZeros` (the `sorry` of #5571) holds for every test and every half-width
exactly when, for every test vanishing on the norm-one classes and every half-width, an actual
datum (`Page520Datum.IsActual`) satisfies the shell step, the local step and the comparison step.
So the argument of p. 520, made precise with actual choices, proves the exterior cancellation
exactly when its §12.3 step holds for those choices.
Reconstruction: the three steps are those of `Sec3_Page520_Isolated`, the actual choices those of
`exists_page520Datum_shellStep_localStep`.
Deviation: The traces of the actual datum are the diagonal integrals of the actual smooth
annular kernels, not the traces of their compressions to the full band (see
`Page520Datum.IsActual`). -/
theorem traceFormula_exteriorZeros_iff_page520_actual (τ : ℝ≥0ˣ →ₜ* C𝔽)
    (hτ : RightInverse τ (ideleClassNorm F)) :
    (∀ φ : BruhatCompactSupport C𝔽, (∀ g : C₁, φ.val g = 0) → ∀ {α : ℝ}, 0 < α →
      HasSum (fun z : exteriorZeros(τ, α) ↦ zeroTerm(φ, z)) 0) ↔
    ∀ φ : BruhatCompactSupport C𝔽, (∀ g : C₁, φ.val g = 0) → ∀ {β : ℝ} (hβ : 0 < β),
      ∃ d : Page520Datum φ hβ, d.IsActual ∧
        Page520ShellStep d ∧ Page520LocalStep d ∧ Page520ComparisonStep d := by
  constructor
  · intro hX φ hφ β hβ
    obtain ⟨d, hA, h₂, h₄⟩ := exists_page520Datum_shellStep_localStep φ hφ hβ
    exact ⟨d, hA, h₂, h₄,
      (traceFormula_exteriorZeros_iff_forall_page520_unconditional τ hτ).mp hX φ hφ hβ d h₂ h₄⟩
  · intro h
    refine (traceFormula_exteriorZeros_iff_page520_unconditional τ hτ).mpr fun φ hφ β hβ ↦ ?_
    obtain ⟨d, -, h₂, h₄, h₃⟩ := h φ hφ hβ
    exact ⟨d, h₂, h₄, h₃⟩

/-- Paper: Theorem 12.5.1.1, pp. 519–520. Fix a norm section `τ`. With no further hypothesis, the
conclusion of `traceFormula_exteriorZeros` holds for every test and every half-width exactly when
every actual datum (`Page520Datum.IsActual`) that satisfies the shell step and the local step
also satisfies the comparison step.
Reconstruction: the three steps are those of `Sec3_Page520_Isolated`.
Deviation: as in `traceFormula_exteriorZeros_iff_page520_actual`. -/
theorem traceFormula_exteriorZeros_iff_forall_page520_actual (τ : ℝ≥0ˣ →ₜ* C𝔽)
    (hτ : RightInverse τ (ideleClassNorm F)) :
    (∀ φ : BruhatCompactSupport C𝔽, (∀ g : C₁, φ.val g = 0) → ∀ {α : ℝ}, 0 < α →
      HasSum (fun z : exteriorZeros(τ, α) ↦ zeroTerm(φ, z)) 0) ↔
    ∀ φ : BruhatCompactSupport C𝔽, (∀ g : C₁, φ.val g = 0) → ∀ {β : ℝ} (hβ : 0 < β)
      (d : Page520Datum φ hβ), d.IsActual →
        Page520ShellStep d → Page520LocalStep d → Page520ComparisonStep d := by
  constructor
  · intro hX φ hφ β hβ d _ h₂ h₄
    exact (traceFormula_exteriorZeros_iff_forall_page520_unconditional τ hτ).mp hX φ hφ hβ d h₂ h₄
  · intro h
    refine (traceFormula_exteriorZeros_iff_page520_actual τ hτ).mpr fun φ hφ β hβ ↦ ?_
    obtain ⟨d, hA, h₂, h₄⟩ := exists_page520Datum_shellStep_localStep φ hφ hβ
    exact ⟨d, hA, h₂, h₄, h φ hφ hβ d hA h₂ h₄⟩

/-- Paper: Theorem 12.5.1.1, p. 520, with (12.5.1.4), p. 520, and Theorem B.4.4.7, p. 623. Fix a
norm section `τ`, a test vanishing on the norm-one classes and a half-width `β > 0` such that no
completed Hecke L-function of a character trivial on `τ` vanishes on the edges `|Re s − 1/2| = β`.
There is an actual datum (`Page520Datum.IsActual`) that satisfies the shell step and the local
step, and for it the comparison step holds exactly when the zero terms of the test outside the
open strip of half-width `β` sum to zero: the conclusion of `traceFormula_exteriorZeros` for this
test and half-width. This is `page520ComparisonStep_iff` for the datum of
`exists_page520Datum_shellStep_localStep`.
Reconstruction: the three steps are those of `Sec3_Page520_Isolated`.
Deviation: The edge condition is that of `page520ComparisonStep_iff`; some half-width in every
interval `(0, α]` satisfies it. The traces are as in `Page520Datum.IsActual`. -/
theorem exists_page520Datum_comparisonStep_iff (τ : ℝ≥0ˣ →ₜ* C𝔽)
    (hτ : RightInverse τ (ideleClassNorm F)) {φ : BruhatCompactSupport C𝔽}
    (hφ : ∀ g : C₁, φ.val g = 0) {β : ℝ} (hβ : 0 < β)
    (hedge : ∀ χ : PontryaginDual C𝔽, (∀ t, χ (τ t) = 1) →
      ∀ z : ℂ, 0 < ord(χ, z) → |z.re - 1 / 2| ≠ β) :
    ∃ d : Page520Datum φ hβ, d.IsActual ∧ Page520ShellStep d ∧ Page520LocalStep d ∧
      (Page520ComparisonStep d ↔ HasSum (fun z : exteriorZeros(τ, β) ↦ zeroTerm(φ, z)) 0) := by
  obtain ⟨d, hA, h₂, h₄⟩ := exists_page520Datum_shellStep_localStep φ hφ hβ
  exact ⟨d, hA, h₂, h₄, page520ComparisonStep_iff τ hτ hφ d h₂ h₄ hedge⟩

end Corollaries

end RiemannMasullo.Isolated
