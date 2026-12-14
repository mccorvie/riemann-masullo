module

import RiemannMasullo.ForMathlib.Analysis.LocallyConvex.MittagLefflerLift
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

import all RiemannMasullo.Ch04_ThetaZSpaces.Sec1
import all RiemannMasullo.Ch04_ThetaZSpaces.Sec2
import all RiemannMasullo.Ch04_ThetaZSpaces.Sec5
import RiemannMasullo.Ch05_LocalGlobal.Sec2
import RiemannMasullo.Ch05_LocalGlobal.Sec3
import all RiemannMasullo.Ch08_SchauderBasesZeta.Sec2

public import RiemannMasullo.Ch08_SchauderBasesZeta.Sec3
import RiemannMasullo.ForMathlib.NumberTheory.NumberField.Completion.FinitePlace
import RiemannMasullo.ForMathlib.MeasureTheory.Integral.ProdPi
import RiemannMasullo.ForMathlib.Analysis.SpecialFunctions.Complex.ExpPolynomial

import all RiemannMasullo.Ch03_IdelicZeta.Sec3

/-! # §8.4 and §8.3.3 Paley–Wiener levels and archimedean principal parts

The finsets in this file list the finite places. Each S-local stage also
contains all the archimedean places. The PW constructions use the restriction
of the character to the norm-one group, which determines its theta isotype.
-/

@[expose] public noncomputable section

open Filter Function IsDedekindDomain NumberField Set Topology
open scoped NNReal NumberField.AdeleRing

namespace RiemannMasullo

set_option quotPrecheck false
set_option Elab.async false

variable {F : Type*} [Field F] [NumberField F]
variable {S T R : Finset (HeightOneSpectrum (𝓞 F))}

local notation "C₁" => (ideleClassNorm F).ker
local notation "V" => HeightOneSpectrum (𝓞 F)
local notation "J(" T ")" => SIdeleQuotient F T
local notation "m(" T ")" => sIdeleQuotientNorm F T
local notation "J₁(" T ")" => (m(T)).ker
local notation "B(" T ")" => SchwartzBruhat (Multiplicative (SAdeleRing F T))
local notation "Θ(" T ", " ω ")" => SLocalHomogeneousThetaSpace F T ω
local notation "q(" T ", " ω ")" => (LinearMap.ker (sLocalHomogeneousAdelicTheta F T ω)).mkQ
local notation "Z₀(" T ")" => sAdelePolarSubspace F T
local notation "Π(" h ")" => sAdeleSchwartzTransition F h
local notation "PicTrivial" => Subsingleton (CommRing.Pic ((S : Set V).integer F))
local notation "A(" T ", " ω ")" =>
  (existsUnique_sLocalHomogeneousThetaAction (F := F) (S := T) ω).exists.choose
local notation "PV(" h ", " ω ")" => sLocalHomogeneousThetaPrincipalValue (F := F) h ω
local notation "count(" S ")" => (Fintype.card (InfinitePlace F) + Finset.card S)
local notation "size(" R ")" => (∏ v ∈ R, (v.asIdeal.absNorm : ℝ))
local notation "large(" g ")" => (1 ≤ ((m(T) g).val : ℝ))
local notation "descend(" h ", " ω ", " hu ")" =>
  sLocalNormOneCharacter (F := F) T ω
    (NormOneCharacterUnramifiedOutside.mono (F := F) hu h)
local notation "onComponent(" c ", " ω ")" =>
  (normOneRestriction (m(S)) c =
    (⟨Circle.coeHom, continuous_subtype_val⟩ : Circle →ₜ* ℂ).comp ω)

/-- Paper: Definition 8.4.1.1(1), p. 464.
The Fourier box bounds the normalized absolute value at every selected place. -/
def sLocalPWBox (_S : Finset V) (X : ℝ) : Set (SAdeleRing F _S) :=
  {x | (∀ w : InfinitePlace F, ‖x.1 w‖ ^ w.mult ≤ X) ∧ ∀ v : _S, ‖x.2 v‖ ≤ X}

/-- Paper: Definition 8.4.1.1(1), p. 464.
The Fourier box is compact. -/
theorem isCompact_sLocalPWBox (X : ℝ) : IsCompact (sLocalPWBox S X) := by
  let A (w : InfinitePlace F) := {z : w.Completion | ‖z‖ ^ w.mult ≤ X}
  let D (v : S) := Metric.closedBall (0 : v.val.adicCompletion F) X
  have hA (w : InfinitePlace F) : IsCompact (A w) := by
    have he := InfinitePlace.Completion.isometry_extensionEmbedding w
    let : ProperSpace w.Completion :=
      LipschitzWith.properSpace he.isClosedEmbedding.isProperMap he.lipschitzWith
    refine (isCompact_closedBall (0 : w.Completion) (max 1 X)).of_isClosed_subset
      (isClosed_le (continuous_norm.pow w.mult) continuous_const) ?_
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right]
    by_cases h : ‖z‖ ≤ 1
    · exact h.trans (le_max_left _ _)
    · exact ((le_self_pow₀ (le_of_not_ge h) w.mult_ne_zero).trans hz).trans (le_max_right _ _)
  have hD (v : S) : IsCompact (D v) := by
    let := properSpace_adicCompletion v.val (K := F)
    exact isCompact_closedBall _ _
  have hbox : sLocalPWBox S X = (univ.pi A) ×ˢ (univ.pi D) := by
    apply Set.ext
    intro z
    simp only [sLocalPWBox, A, D, mem_ofPred_eq, mem_prod, Set.mem_pi, mem_univ, forall_const,
      Metric.mem_closedBall, dist_zero_right]
  rw [hbox]
  exact (isCompact_univ_pi hA).prod (isCompact_univ_pi hD)

local notation "inBand(" K ", " f ")" =>
  (HasCompactSupport (sAdeleSchwartzFourier f).val ∧
    tsupport (sAdeleSchwartzFourier f).val ⊆ Multiplicative.toAdd ⁻¹' K)

/-- Paper: Definition 8.4.2.1(1), p. 470. The inserted tests have base Fourier
support in the given region. -/
def sLocalPWTests (hST : S ⊆ T) (K : Set (SAdeleRing F S)) : Submodule ℂ (B(T)) :=
  (Submodule.span ℂ {f : B(S) |
    tsupport (sAdeleSchwartzFourier f).val ⊆ Multiplicative.toAdd ⁻¹' K}).map (Π(hST))

/-- Paper: Definition 8.4.2.1(1), p. 470. A test in the region is the insertion
of one base test whose Fourier transform is supported there. -/
theorem mem_sLocalPWTests (hST : S ⊆ T) (K : Set (SAdeleRing F S)) (f : B(T)) :
    f ∈ sLocalPWTests hST K ↔ ∃ g : B(S), Π(hST) g = f ∧
      tsupport (sAdeleSchwartzFourier g).val ⊆ Multiplicative.toAdd ⁻¹' K := by
  let hF := sLocal_fourier_continuousLinear (F := F) (S := S)
  let A : B(S) →L[ℂ] B(S) := hF.choose
  have hA (g : B(S)) : A g = sAdeleSchwartzFourier g := hF.choose_spec g
  let L : B(S) →ₗ[ℂ] (Multiplicative (SAdeleRing F S) → ℂ) :=
    (schwartzBruhatSubmodule _).subtype.comp A.toLinearMap
  have hL (g : B(S)) : L g = (sAdeleSchwartzFourier g).val :=
    congrArg (fun f : B(S) ↦ f.val) (hA g)
  let U := Multiplicative.toAdd ⁻¹' K
  let supported : Submodule ℂ (Multiplicative (SAdeleRing F S) → ℂ) :=
    { carrier := {u | tsupport u ⊆ U}
      zero_mem' := by simp
      add_mem' := fun hx hy ↦ (tsupport_add _ _).trans (union_subset hx hy)
      smul_mem' := fun c x hx ↦ (tsupport_smul_subset_right (fun _ ↦ c) x).trans hx }
  have hset : {g : B(S) | tsupport (sAdeleSchwartzFourier g).val ⊆ U} = (supported.comap L : Set _) := by
    ext g
    change (tsupport (sAdeleSchwartzFourier g).val ⊆ U) ↔ tsupport (L g) ⊆ U
    rw [hL]
  change f ∈ (Submodule.span ℂ {g : B(S) | tsupport (sAdeleSchwartzFourier g).val ⊆ U}).map _ ↔ _
  rw [hset, Submodule.span_eq]
  constructor
  · rintro ⟨g, hg, rfl⟩
    refine ⟨g, rfl, ?_⟩
    change tsupport (L g) ⊆ U at hg
    rwa [hL] at hg
  · rintro ⟨g, rfl, hg⟩
    refine ⟨g, ?_, rfl⟩
    change tsupport (L g) ⊆ U
    rwa [hL]

/-- Paper: Definition 8.4.1.1(1), p. 464. Integer insertion sends tests with compact
base Fourier support in the specified region to the compact generators at the larger stage. -/
def sLocalPWCompactTests (hST : S ⊆ T) (K : Set (SAdeleRing F S)) : Submodule ℂ (B(T)) :=
  (Submodule.span ℂ {f : B(S) | inBand(K, f)}).map (Π(hST))

/-- The compactly supported functions with support in a fixed set form a submodule.
Consequently, taking the span of their preimages under a linear map preserves the set. -/
private theorem mem_sLocalPWTests_map_span {G E E' : Type*} [TopologicalSpace G]
    [AddCommMonoid E] [Module ℂ E] [AddCommMonoid E'] [Module ℂ E']
    (s : Set G) (L : E →ₗ[ℂ] (G → ℂ)) (φ : E → G → ℂ) (hL : ∀ g, L g = φ g)
    (j : E →ₗ[ℂ] E') (f : E') :
    f ∈ (Submodule.span ℂ {g : E | HasCompactSupport (φ g) ∧ tsupport (φ g) ⊆ s}).map j ↔
      ∃ g, j g = f ∧ HasCompactSupport (φ g) ∧ tsupport (φ g) ⊆ s := by
  obtain rfl : φ = L := (funext hL).symm
  let Q : Submodule ℂ (G → ℂ) :=
    { carrier := {g | HasCompactSupport g ∧ tsupport g ⊆ s}
      zero_mem' := ⟨HasCompactSupport.zero, by simp⟩
      add_mem' := by
        rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
        exact ⟨hx.add hy, (tsupport_add x y).trans (union_subset hx' hy')⟩
      smul_mem' := by
        rintro c x ⟨hx, hx'⟩
        exact ⟨hx.smul_left (f := fun _ ↦ c), (tsupport_smul_subset_right (fun _ ↦ c) x).trans hx'⟩ }
  have hgen : {g : E | HasCompactSupport (L g) ∧ tsupport (L g) ⊆ s} = (Q.comap L : Set E) := rfl
  rw [hgen, Submodule.span_eq]
  exact ⟨fun ⟨g, hg, hf⟩ ↦ ⟨g, hf, hg⟩, fun ⟨g, hf, hg⟩ ↦ ⟨g, hg, hf⟩⟩

/-- Paper: Definition 8.4.1.1(1), p. 464. Each compact generator is the insertion
of a single base test with compact Fourier support in the region. -/
theorem mem_sLocalPWCompactTests (hST : S ⊆ T) (K : Set (SAdeleRing F S)) (f : B(T)) :
    f ∈ sLocalPWCompactTests hST K ↔ ∃ g : B(S), Π(hST) g = f ∧ inBand(K, g) := by
  let hF := sLocal_fourier_continuousLinear (F := F) (S := S)
  let A : B(S) →L[ℂ] B(S) := hF.choose
  have hA (g : B(S)) : A g = sAdeleSchwartzFourier g := hF.choose_spec g
  let L : B(S) →ₗ[ℂ] (Multiplicative (SAdeleRing F S) → ℂ) :=
    (schwartzBruhatSubmodule _).subtype.comp A.toLinearMap
  have hL (g : B(S)) : L g = (sAdeleSchwartzFourier g).val :=
    congrArg (fun f : B(S) ↦ f.val) (hA g)
  unfold sLocalPWCompactTests
  exact mem_sLocalPWTests_map_span (Multiplicative.toAdd ⁻¹' K) L
    (fun g : B(S) ↦ (sAdeleSchwartzFourier g).val) hL (Π(hST)) f

/-- Dirac support supplies a compactly supported test with prescribed value one. -/
private theorem sLocalPWTests_moments_surjective_bump
    {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] (x : G) (U : Set G) (hU : U ∈ 𝓝 x) :
    ∃ f : SchwartzBruhat G, HasCompactSupport f.val ∧ tsupport f.val ⊆ U ∧ f x = 1 := by
  classical
  obtain ⟨U₀, hVU, hV, hxV⟩ := mem_nhds_iff.mp hU
  obtain ⟨C, hC, hxC, hCV⟩ := exists_compact_subset hV hxV
  obtain ⟨δ, hδ, hvan, -⟩ := schwartzBruhat_dirac_support x
  have hex : ∃ f : SchwartzBruhat G, tsupport f.val ⊆ interior C ∧ f x ≠ 0 := by
    by_contra! hn
    have hxvan : x ∈ schwartzBruhatVanishingLocus δ := by
      apply Set.mem_sUnion.mpr
      refine ⟨interior C, ⟨isOpen_interior, ?_⟩, hxC⟩
      intro f hf
      rw [hδ]
      exact hn f hf
    rw [hvan] at hxvan
    exact hxvan (Set.mem_singleton x)
  obtain ⟨f, hf, hfx⟩ := hex
  have hc : HasCompactSupport f.val :=
    hC.of_isClosed_subset isClosed_closure (hf.trans interior_subset)
  refine ⟨(f x)⁻¹ • f, hc.smul_left (f := fun _ ↦ (f x)⁻¹), ?_, ?_⟩
  · exact (tsupport_smul_subset_right (fun _ ↦ (f x)⁻¹) f.val).trans
      (hf.trans (interior_subset.trans (hCV.trans hVU)))
  · change (f x)⁻¹ * f x = 1
    exact inv_mul_cancel₀ hfx

/-- Modulating a nonzero bump by a character can make its integral nonzero
without enlarging its support. -/
private theorem sLocalPWTests_moments_surjective_zero_bump_modulate
    {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (μ : MeasureTheory.Measure G) [μ.IsHaarMeasure]
    (p : SchwartzBruhat G) (hp : p ≠ 0) :
    ∃ h : SchwartzBruhat G, tsupport h.val ⊆ tsupport p.val ∧
      MeasureTheory.integral μ h.val ≠ 0 := by
  obtain ⟨L, hL⟩ := schwartzBruhat_fourier_equiv μ
  obtain ⟨χ, hχ⟩ : ∃ χ, L p χ ≠ 0 := by
    by_contra! hall
    exact hp (L.map_eq_zero_iff.mp (Subtype.ext (funext hall)))
  let h : SchwartzBruhat G := ⟨_, pontryaginDual_mul_schwartzBruhat χ⁻¹ p⟩
  refine ⟨h, tsupport_mul_subset_right, ?_⟩
  rw [(hL p).2 χ] at hχ
  intro he
  apply hχ
  refine (MeasureTheory.integral_congr_ae ?_).trans he
  exact .of_forall fun x ↦ by
    change p x * star (χ x : ℂ) = (((χ x)⁻¹ : Circle) : ℂ) * p x
    rw [Circle.coe_inv_eq_conj, Complex.star_def, mul_comm]

/-- Paper: Definitions 8.4.1.1(1) and 8.4.2.1(1), pp. 464, 470.
Every neighborhood of zero contains the support of a compact Schwartz–Bruhat
bump vanishing at zero and having nonzero additive Tamagawa integral.
One can place a nonnegative bump near a nonzero point in the neighborhood. -/
theorem sLocalPWTests_moments_surjective_zero_bump
    {F : Type*} [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) (K : Set (SAdeleRing F S)) (hK : K ∈ 𝓝 0) :
    ∃ h : SchwartzBruhat (Multiplicative (SAdeleRing F S)),
      HasCompactSupport h.val ∧ tsupport h.val ⊆ Multiplicative.toAdd ⁻¹' K ∧
      h (Multiplicative.ofAdd 0) = 0 ∧
      MeasureTheory.integral (sAdditiveTamagawaMeasure F S)
        (fun x ↦ h (Multiplicative.ofAdd x)) ≠ 0 := by
  classical
  let A := SAdeleRing F S
  let G := Multiplicative A
  let w : InfinitePlace F := Classical.arbitrary _
  have hi := InfinitePlace.Completion.isometry_extensionEmbedding w
  let : NontriviallyNormedField w.Completion := ⟨⟨2, by
    rw [← hi.norm_map_of_map_zero (map_zero _) (2 : w.Completion), map_ofNat]
    norm_num⟩⟩
  let j (z : w.Completion) : A := (Pi.single w z, 0)
  have hj : Continuous j := (continuous_single w).prodMk continuous_const
  have h0 : j 0 = 0 := by
    change (Pi.single w 0, (0 : (v : S) → v.val.adicCompletion F)) = (0, 0)
    rw [Pi.single_zero]
  have hnear : ∀ᶠ z in 𝓝[≠] (0 : w.Completion), j z ∈ interior K :=
    ((hj.tendsto' _ _ h0).mono_left nhdsWithin_le_nhds) (interior_mem_nhds.mpr hK)
  obtain ⟨z, hzK, hz⟩ := (hnear.and (self_mem_nhdsWithin :
    {0}ᶜ ∈ 𝓝[≠] (0 : w.Completion))).exists
  have hjz : j z ≠ 0 := by
    intro he
    have hz0 : Pi.single w z w = (0 : w.Completion) := congrArg (fun a : A ↦ a.1 w) he
    exact hz (Set.mem_singleton_iff.mpr ((Pi.single_eq_same w z).symm.trans hz0))
  let (v : HeightOneSpectrum (𝓞 F)) : MeasurableSpace (v.adicCompletion F) := borel _
  let (v : InfinitePlace F) : MeasurableSpace v.Completion := borel _
  let : MeasurableSpace (InfiniteAdeleRing F) :=
    inferInstanceAs (MeasurableSpace ((v : InfinitePlace F) → v.Completion))
  let : MeasurableSpace A := inferInstanceAs
    (MeasurableSpace (InfiniteAdeleRing F × ((v : S) → v.val.adicCompletion F)))
  let (v : S) : ProperSpace (v.val.adicCompletion F) := properSpace_adicCompletion v.val
  let (v : InfinitePlace F) : SecondCountableTopology v.Completion :=
    (InfinitePlace.Completion.isometry_extensionEmbedding v).isEmbedding.secondCountableTopology
  let : SecondCountableTopology G := inferInstanceAs (SecondCountableTopology
    (((v : InfinitePlace F) → v.Completion) × ((v : S) → v.val.adicCompletion F)))
  let μ : MeasureTheory.Measure G := sAdditiveTamagawaMeasure F S
  obtain ⟨hT₂, hLC, hBor, hHaar, -⟩ := sAdele_fourierMeasure (F := F) (S := S)
  let : T2Space G := hT₂
  let : LocallyCompactSpace G := hLC
  let : BorelSpace G := hBor
  let : μ.IsHaarMeasure := hHaar
  let U : Set G := (Multiplicative.toAdd ⁻¹' interior K) ∩ {Multiplicative.ofAdd (0 : A)}ᶜ
  have hU : IsOpen U := (isOpen_interior.preimage continuous_toAdd).inter isClosed_singleton.isOpen_compl
  obtain ⟨p, hpc, hpU, hpx⟩ := sLocalPWTests_moments_surjective_bump
    (Multiplicative.ofAdd (j z)) U (hU.mem_nhds ⟨hzK, hjz⟩)
  have hp : p ≠ 0 := fun he ↦ zero_ne_one ((congrArg
    (fun f : SchwartzBruhat G ↦ f (Multiplicative.ofAdd (j z))) he).symm.trans hpx)
  obtain ⟨h, hs, hI⟩ := sLocalPWTests_moments_surjective_zero_bump_modulate μ p hp
  refine ⟨h, hpc.of_isClosed_subset isClosed_closure hs, fun x hx ↦
    interior_subset (hpU (hs hx)).1, ?_, hI⟩
  exact image_eq_zero_of_notMem_tsupport fun hx ↦ (hpU (hs hx)).2 rfl

open MeasureTheory in
/-- Paper: Definitions 8.4.1.1(1) and 8.4.2.1(1), pp. 464, 470.
Insertion of integer-ring indicators multiplies the Fourier value at zero by
one nonzero scalar, independent of the test.
The scalar is the product of the additive Tamagawa volumes of the inserted rings. -/
private theorem sLocalPWTests_moments_surjective_transition
    {F : Type*} [Field F] [NumberField F]
    {S T : Finset (HeightOneSpectrum (𝓞 F))} (hST : S ⊆ T) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ g : SchwartzBruhat (Multiplicative (SAdeleRing F S)),
      sAdeleSchwartzFourier (sAdeleSchwartzTransition F hST g) (Multiplicative.ofAdd 0) =
        c * sAdeleSchwartzFourier g (Multiplicative.ofAdd 0) := by
  classical
  obtain ⟨D, hd, rfl⟩ : ∃ D : Finset (HeightOneSpectrum (𝓞 F)),
      Disjoint S D ∧ T = S ∪ D :=
    ⟨T \ S, Finset.disjoint_sdiff, (Finset.union_sdiff_of_subset hST).symm⟩
  let (w : InfinitePlace F) : MeasurableSpace w.Completion := borel _
  let (w : InfinitePlace F) : BorelSpace w.Completion := ⟨rfl⟩
  let (v : HeightOneSpectrum (𝓞 F)) : MeasurableSpace (v.adicCompletion F) := borel _
  let (v : HeightOneSpectrum (𝓞 F)) : BorelSpace (v.adicCompletion F) := ⟨rfl⟩
  let (v : HeightOneSpectrum (𝓞 F)) : ProperSpace (v.adicCompletion F) := properSpace_adicCompletion v
  let μ := finiteLocalAdditiveTamagawaMeasure F
  let (v : HeightOneSpectrum (𝓞 F)) : (μ v).IsAddHaarMeasure :=
    finiteLocalAdditiveTamagawaMeasure_isAddHaar F v
  let b (v : D) := (v.val.adicCompletionIntegers F : Set (v.val.adicCompletion F)).indicator (fun _ ↦ (1 : ℂ))
  refine ⟨∏ v : D, ∫ x, b v x ∂μ v, Finset.prod_ne_zero_iff.mpr ?_, fun g ↦ ?_⟩
  · intro v _
    let O := (v.val.adicCompletionIntegers F : Set (v.val.adicCompletion F))
    have ho : IsOpen O := Valued.isOpen_valuationSubring _
    have hc : IsCompact O := isCompact_iff_compactSpace.mpr (compactSpace_adicCompletionIntegers v.val)
    have hm : 0 < (μ v).real O := ENNReal.toReal_pos
      (ho.measure_pos (μ v) ⟨0, (v.val.adicCompletionIntegers F).zero_mem⟩).ne'
      (hc.measure_ne_top (μ := μ v))
    change (∫ x, O.indicator (fun _ ↦ (1 : ℂ)) x ∂μ v) ≠ 0
    rw [integral_indicator_const _ ho.measurableSet, Complex.real_smul, mul_one]
    exact Complex.ofReal_ne_zero.mpr hm.ne'
  rw [sAdeleSchwartzFourier_apply_zero, sAdeleSchwartzFourier_apply_zero, mul_comm]
  let (w : InfinitePlace F) : SigmaFinite (infiniteLocalAdditiveTamagawaMeasure F w) := by
    rw [infiniteLocalAdditiveTamagawaMeasure]
    split_ifs with hw
    · exact (InfinitePlace.Completion.isometryEquivRealOfIsReal hw).symm.toHomeomorph.measurableEmbedding.sigmaFinite_map
    · rw [two_nsmul]
      exact (InfinitePlace.Completion.isometryEquivComplexOfIsComplex
        (InfinitePlace.not_isReal_iff_isComplex.mp hw)).symm.toHomeomorph.measurableEmbedding.sigmaFinite_map
  apply integral_prod_piFinsetUnion (Measure.pi (infiniteLocalAdditiveTamagawaMeasure F)) μ hd
    (fun z ↦ g (Multiplicative.ofAdd z)) b
  intro a x y
  rw [sAdeleSchwartzTransition_apply]
  let X (v : HeightOneSpectrum (𝓞 F)) := v.adicCompletion F
  let t := MeasurableEquiv.piFinsetUnion X hd (x, y)
  have hmem : (∀ w : ↥(S ∪ D), w.val ∉ S → t w ∈ w.val.adicCompletionIntegers F) ↔
      ∀ v : D, y v ∈ v.val.adicCompletionIntegers F := by
    constructor
    · intro h v
      have hv := h ⟨v.val, Finset.mem_union_right S v.property⟩
        (fun hs ↦ Finset.disjoint_left.mp hd hs v.property)
      simpa only [t, MeasurableEquiv.piFinsetUnion_right X hd v.property] using hv
    · intro h w hw
      have hv := (Finset.mem_union.mp w.property).resolve_left hw
      simpa only [t, MeasurableEquiv.piFinsetUnion_right X hd hv] using! h ⟨w.val, hv⟩
  change (if _ then g (Multiplicative.ofAdd (a, fun v : S ↦ t ⟨v.val, hST v.property⟩)) else 0) = _
  have hx : (fun v : S ↦ t ⟨v.val, hST v.property⟩) = x :=
    funext fun v ↦ MeasurableEquiv.piFinsetUnion_left X hd v.property _
  simp only [b, indicator_apply, Fintype.prod_boole, mul_ite, mul_one, mul_zero]
  exact if_congr hmem (congrArg (fun u ↦ g (Multiplicative.ofAdd (a, u))) hx) rfl

/-- Paper: Definitions 8.4.1.1(1) and 8.4.2.1(1), pp. 464, 470.
The two moments on the inserted test space can be specified independently whenever
the Fourier region contains a neighborhood of zero, as both positive levels do. -/
theorem sLocalPWCompactTests_moments_surjective (hST : S ⊆ T) (K : Set (SAdeleRing F S))
    (hK : K ∈ 𝓝 0) (a b : ℂ) :
    ∃ f ∈ sLocalPWCompactTests hST K, f (Multiplicative.ofAdd 0) = a ∧
      sAdeleSchwartzFourier f (Multiplicative.ofAdd 0) = b := by
  let G := Multiplicative (SAdeleRing F S)
  have hG := sAdele_fourierMeasure (F := F) (S := S)
  let : T2Space G := hG.1
  let : LocallyCompactSpace G := hG.2.1
  have hK' : Multiplicative.toAdd ⁻¹' K ∈ 𝓝 (Multiplicative.ofAdd (0 : SAdeleRing F S)) :=
    continuous_toAdd.continuousAt.preimage_mem_nhds hK
  obtain ⟨p, hpc, hpK, hp0⟩ :=
    sLocalPWTests_moments_surjective_bump (Multiplicative.ofAdd 0) _ hK'
  obtain ⟨q, hqc, hqK, hq0, hqI⟩ :=
    sLocalPWTests_moments_surjective_zero_bump S K hK
  obtain ⟨c, hc, htrans⟩ := sLocalPWTests_moments_surjective_transition (F := F) hST
  obtain ⟨L, hL⟩ := sLocal_fourier_continuousLinear (F := F) (S := S)
  let I := sAdeleSchwartzFourier q (Multiplicative.ofAdd 0)
  have hI : I ≠ 0 := by
    simpa only [I, sAdeleSchwartzFourier_apply_zero] using hqI
  let d := b / c
  let e := (a - d * sAdeleSchwartzFourier p (Multiplicative.ofAdd 0)) / I
  let u := e • q + d • p
  have hu0 : u (Multiplicative.ofAdd 0) = d := by
    change e * q (Multiplicative.ofAdd 0) + d * p (Multiplicative.ofAdd 0) = d
    rw [hq0, hp0, mul_zero, mul_one, zero_add]
  have huF : sAdeleSchwartzFourier u (Multiplicative.ofAdd 0) = a := by
    rw [← hL u]
    change L (e • q + d • p) (Multiplicative.ofAdd 0) = a
    rw [map_add, map_smul, map_smul]
    change e * L q (Multiplicative.ofAdd 0) + d * L p (Multiplicative.ofAdd 0) = a
    rw [hL q, hL p]
    change (a - d * sAdeleSchwartzFourier p (Multiplicative.ofAdd 0)) / I * I +
      d * sAdeleSchwartzFourier p (Multiplicative.ofAdd 0) = a
    rw [div_mul_cancel₀ _ hI, sub_add_cancel]
  have huc : HasCompactSupport u.val :=
    (hqc.smul_left (f := fun _ ↦ e)).add (hpc.smul_left (f := fun _ ↦ d))
  have huK : tsupport u.val ⊆ Multiplicative.toAdd ⁻¹' K :=
    (tsupport_add _ _).trans (union_subset
      ((tsupport_smul_subset_right (fun _ ↦ e) q.val).trans hqK)
      ((tsupport_smul_subset_right (fun _ ↦ d) p.val).trans hpK))
  let g := sAdeleSchwartzFourier (sAdeleSchwartzFourier (sAdeleSchwartzFourier u))
  have hgF : sAdeleSchwartzFourier g = u := by
    apply Subtype.ext
    funext x
    change sAdeleSchwartzFourier (sAdeleSchwartzFourier
      (sAdeleSchwartzFourier (sAdeleSchwartzFourier u))) x = u x
    exact (sLocal_fourier_inversion (sAdeleSchwartzFourier (sAdeleSchwartzFourier u))
      x.toAdd).trans ((sLocal_fourier_inversion u (-x.toAdd)).trans
        (congrArg (fun y ↦ u (Multiplicative.ofAdd y)) (neg_neg x.toAdd)))
  have hg0 : g (Multiplicative.ofAdd 0) = a := by
    simpa only [g, sLocal_fourier_inversion, neg_zero] using huF
  refine ⟨sAdeleSchwartzTransition F hST g,
    (mem_sLocalPWCompactTests hST K _).mpr ⟨g, rfl, ?_⟩, ?_, ?_⟩
  · rw [hgF]
    exact ⟨huc, huK⟩
  · rw [sAdeleSchwartzTransition_apply]
    rw [ite_eq_left (show ∀ w : T, w.val ∉ S →
      (0 : SAdeleRing F T).2 w ∈ w.val.adicCompletionIntegers F from
      fun w _ ↦ (w.val.adicCompletionIntegers F).zero_mem)]
    exact hg0
  · rw [htrans g, hgF, hu0]
    exact mul_div_cancel₀ b hc

/-- Paper: Definition 8.4.2.1(1), p. 470. The two evaluations on the entire
region test space attain every pair, already on compact Fourier witnesses. -/
theorem sLocalPWTests_moments_surjective (hST : S ⊆ T) (K : Set (SAdeleRing F S))
    (hK : K ∈ 𝓝 0) (a b : ℂ) :
    ∃ f ∈ sLocalPWTests hST K, f (Multiplicative.ofAdd 0) = a ∧
      sAdeleSchwartzFourier f (Multiplicative.ofAdd 0) = b := by
  obtain ⟨f, hf, h₁, h₂⟩ := sLocalPWCompactTests_moments_surjective hST K hK a b
  obtain ⟨g, hgf, -, hband⟩ := (mem_sLocalPWCompactTests hST K f).mp hf
  exact ⟨f, (mem_sLocalPWTests hST K f).mpr ⟨g, hgf, hband⟩, h₁, h₂⟩

local notation "level(" h ", " K ", " D ", " ω ")" =>
  (((sLocalPWCompactTests h K ⊓ D).map (q(_, ω))).topologicalClosure)

/-- Paper: Definition 8.4.1.1(2), p. 464.
The absolute PW level is the closure of the theta image of box-limited tests.
The test constraint is the whole space or the common kernel of the two zero evaluations. -/
def sLocalAbsolutePW (hST : S ⊆ T) (X : ℝ) (D : Submodule ℂ (B(T)))
    (ω : PontryaginDual J₁(T)) : Submodule ℂ (Θ(T, ω)) :=
  level(hST, sLocalPWBox S X, D, ω)

/-- Paper: Definition 8.4.1.1(2), p. 464.
The theta class of an inserted box-limited test satisfying the chosen test constraint
belongs to the absolute level. -/
theorem sLocalAbsolutePW_mk_mem (hST : S ⊆ T) (X : ℝ) (D : Submodule ℂ (B(T)))
    (ω : PontryaginDual J₁(T)) (f : B(S)) (_hf : inBand(sLocalPWBox S X, f))
    (_hD : Π(hST) f ∈ D) : q(T, ω) (Π(hST) f) ∈ sLocalAbsolutePW hST X D ω :=
  Submodule.le_topologicalClosure _
    (Submodule.mem_map_of_mem ⟨Submodule.mem_map_of_mem (Submodule.subset_span _hf), _hD⟩)

section LocalFourierSupport

open Classical

/-- Paper: Definition 8.4.1.1(2), p. 464. Fourier transformation multiplies
the base transform by the integer-ring mass times the inverse-different indicator
at each added place. -/
theorem sLocalPW_fourier_insertion {S T : Finset V} (hST : S ⊆ T)
    (g : B(S)) (y : SAdeleRing F T) :
    let yS : SAdeleRing F S := (y.1, fun w : S ↦ y.2 ⟨w.val, hST w.property⟩)
    sAdeleSchwartzFourier (Π(hST) g) (Multiplicative.ofAdd y) =
      sAdeleSchwartzFourier g (Multiplicative.ofAdd yS) *
        ∏ v : {v : T // v.val ∉ S},
          if ‖y.2 v.val‖ ≤ (v.val.val.asIdeal.absNorm : ℝ) ^
              multiplicity v.val.val.asIdeal (differentIdeal ℤ (𝓞 F)) then
            (((finiteLocalAdditiveTamagawaMeasure F v.val.val).real
              (v.val.val.adicCompletionIntegers F : Set (v.val.val.adicCompletion F))) : ℂ)
          else 0 := by
  intro yS
  let (w : InfinitePlace F) : MeasurableSpace w.Completion := borel _
  let (v : HeightOneSpectrum (𝓞 F)) : MeasurableSpace (v.adicCompletion F) := borel _
  let (w : InfinitePlace F) : BorelSpace w.Completion := ⟨rfl⟩
  let (v : HeightOneSpectrum (𝓞 F)) : BorelSpace (v.adicCompletion F) := ⟨rfl⟩
  let (v : HeightOneSpectrum (𝓞 F)) : ProperSpace (v.adicCompletion F) :=
    properSpace_adicCompletion v
  let (w : InfinitePlace F) : SecondCountableTopology w.Completion :=
    (InfinitePlace.Completion.isometry_extensionEmbedding w).isEmbedding.secondCountableTopology
  let (w : InfinitePlace F) : (infiniteLocalAdditiveTamagawaMeasure F w).IsAddHaarMeasure :=
    infiniteLocalAdditiveTamagawaMeasure_haar F w
  let (v : HeightOneSpectrum (𝓞 F)) :
      (finiteLocalAdditiveTamagawaMeasure F v).IsAddHaarMeasure :=
    finiteLocalAdditiveTamagawaMeasure_isAddHaar F v
  let : MeasurableSpace (InfiniteAdeleRing F) :=
    inferInstanceAs (MeasurableSpace ((w : InfinitePlace F) → w.Completion))
  let (w : InfinitePlace F) :
      MeasureTheory.SigmaFinite (infiniteLocalAdditiveTamagawaMeasure F w) :=
    inferInstanceAs (MeasureTheory.SigmaFinite (infiniteLocalAdditiveTamagawaMeasure F w))
  let (v : HeightOneSpectrum (𝓞 F)) :
      MeasureTheory.SigmaFinite (finiteLocalAdditiveTamagawaMeasure F v) :=
    inferInstanceAs (MeasureTheory.SigmaFinite (finiteLocalAdditiveTamagawaMeasure F v))
  let μArch := MeasureTheory.Measure.pi (infiniteLocalAdditiveTamagawaMeasure F)
  let μS := MeasureTheory.Measure.pi (fun w : S ↦ finiteLocalAdditiveTamagawaMeasure F w.val)
  let μT := MeasureTheory.Measure.pi (fun v : T ↦ finiteLocalAdditiveTamagawaMeasure F v.val)
  let μP := MeasureTheory.Measure.pi (fun v : {v : T // v.val ∈ S} ↦
    finiteLocalAdditiveTamagawaMeasure F v.val.val)
  let μU := MeasureTheory.Measure.pi (fun v : {v : T // v.val ∉ S} ↦
    finiteLocalAdditiveTamagawaMeasure F v.val.val)
  let eS : S ≃ {v : T // v.val ∈ S} :=
    { toFun := fun w ↦ ⟨⟨w.val, hST w.property⟩, w.property⟩
      invFun := fun v ↦ ⟨v.val.val, v.property⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  let B : T → Type _ := fun v ↦ v.val.adicCompletion F
  let e1 : ((v : T) → B v) ≃ᵐ
      ((v : {v : T // v.val ∈ S}) → B v.val) × ((v : {v : T // v.val ∉ S}) → B v.val) :=
    MeasurableEquiv.piEquivPiSubtypeProd B (fun v : T ↦ v.val ∈ S)
  let e2 : ((w : S) → B ⟨w.val, hST w.property⟩) ≃ᵐ ((v : {v : T // v.val ∈ S}) → B v.val) :=
    MeasurableEquiv.piCongrLeft (fun v : {v : T // v.val ∈ S} ↦ B v.val) eS
  let eFin : (((w : S) → B ⟨w.val, hST w.property⟩) ×
      ((v : {v : T // v.val ∉ S}) → B v.val)) ≃ᵐ ((v : T) → B v) :=
    (e2.prodCongr (MeasurableEquiv.refl _)).trans e1.symm
  let eTotal : (SAdeleRing F S × ((v : {v : T // v.val ∉ S}) → B v.val)) ≃ᵐ SAdeleRing F T :=
    (MeasurableEquiv.prodAssoc).trans ((MeasurableEquiv.refl _).prodCongr eFin)
  have he1 : MeasureTheory.MeasurePreserving e1 μT (μP.prod μU) :=
    MeasureTheory.measurePreserving_piEquivPiSubtypeProd
      (fun v : T ↦ finiteLocalAdditiveTamagawaMeasure F v.val) (fun v : T ↦ v.val ∈ S)
  have he2 : MeasureTheory.MeasurePreserving e2 μS μP :=
    MeasureTheory.measurePreserving_piCongrLeft
      (fun v : {v : T // v.val ∈ S} ↦ finiteLocalAdditiveTamagawaMeasure F v.val.val) eS
  have heFin : MeasureTheory.MeasurePreserving eFin (μS.prod μU) μT :=
    he1.symm.comp (he2.prod (MeasureTheory.MeasurePreserving.id μU))
  have heTotal : MeasureTheory.MeasurePreserving eTotal ((μArch.prod μS).prod μU) (μArch.prod μT) :=
    ((MeasureTheory.MeasurePreserving.id μArch).prod heFin).comp
      (MeasureTheory.measurePreserving_prodAssoc μArch μS μU)
  let Φ : SAdeleRing F T → ℂ := fun x ↦
    (Π(hST) g) (Multiplicative.ofAdd x) * star (sAdeleStandardCharacter F T (x * y) : ℂ)
  let H : SAdeleRing F S → ℂ := fun xS ↦
    g (Multiplicative.ofAdd xS) * star (sAdeleStandardCharacter F S (xS * yS) : ℂ)
  let b : (v : {v : T // v.val ∉ S}) → B v.val → ℂ := fun v xv ↦
    ((v.val.val.adicCompletionIntegers F : Set (B v.val)).indicator (fun _ ↦ (1 : ℂ)) xv) *
      star (finiteLocalStandardCharacter F v.val.val (xv * y.2 v.val) : ℂ)
  have hΦ (p : SAdeleRing F S × ((v : {v : T // v.val ∉ S}) → B v.val)) :
      Φ (eTotal p) = H p.1 * ∏ v : {v : T // v.val ∉ S}, b v (p.2 v) := by
    rcases p with ⟨⟨aArch, aS⟩, aU⟩
    let x := eTotal ((aArch, aS), aU)
    have hx1 : x.1 = aArch := rfl
    have hxS (w : S) : x.2 ⟨w.val, hST w.property⟩ = aS w := by
      change (e1.symm (e2 aS, aU)) ⟨w.val, hST w.property⟩ = aS w
      have hw : e1.symm (e2 aS, aU) (eS w).val = (e2 aS) (eS w) := by
        change (Equiv.piEquivPiSubtypeProd (fun v : T ↦ v.val ∈ S) B).symm
          (e2 aS, aU) (eS w).val = _
        simp [Equiv.piEquivPiSubtypeProd_symm_apply, (eS w).property]
      refine hw.trans ?_
      exact Equiv.piCongrLeft_apply_apply (fun v : {v : T // v.val ∈ S} ↦ B v.val) eS aS w
    have hxU (v : {v : T // v.val ∉ S}) : x.2 v.val = aU v := by
      change (Equiv.piEquivPiSubtypeProd (fun v : T ↦ v.val ∈ S) B).symm (e2 aS, aU) v.val = aU v
      simp [Equiv.piEquivPiSubtypeProd_symm_apply, v.property]
    have hproj : (x.1, fun w : S ↦ x.2 ⟨w.val, hST w.property⟩) = (aArch, aS) :=
      Prod.ext hx1 (funext hxS)
    have htrans : (Π(hST) g) (Multiplicative.ofAdd x) =
        g (Multiplicative.ofAdd (aArch, aS)) *
          ∏ v : {v : T // v.val ∉ S},
            ((v.val.val.adicCompletionIntegers F : Set (B v.val)).indicator
              (fun _ ↦ (1 : ℂ)) (aU v)) := by
      rw [sAdeleSchwartzTransition_apply, hproj]
      by_cases hmem : ∀ w : T, w.val ∉ S → x.2 w ∈ w.val.adicCompletionIntegers F
      · rw [ite_eq_left hmem]
        have hprod : (∏ v : {v : T // v.val ∉ S},
            ((v.val.val.adicCompletionIntegers F : Set (B v.val)).indicator
              (fun _ ↦ (1 : ℂ)) (aU v))) = 1 := by
          refine Finset.prod_eq_one fun v _ ↦ Set.indicator_of_mem ?_ _
          rw [← hxU v]
          exact hmem v.val v.property
        rw [hprod, mul_one]
      · rw [ite_eq_right hmem]
        push Not at hmem
        rcases hmem with ⟨w, hwS, hxw⟩
        have hprod : (∏ v : {v : T // v.val ∉ S},
            ((v.val.val.adicCompletionIntegers F : Set (B v.val)).indicator
              (fun _ ↦ (1 : ℂ)) (aU v))) = 0 := by
          refine Finset.prod_eq_zero (Finset.mem_univ (⟨w, hwS⟩ : {v : T // v.val ∉ S})) ?_
          apply Set.indicator_of_notMem
          simpa only [SetLike.mem_coe, ← hxU ⟨w, hwS⟩] using hxw
        rw [hprod, mul_zero]
    have hchar : (sAdeleStandardCharacter F T (x * y) : ℂ) =
        (sAdeleStandardCharacter F S ((aArch, aS) * yS) : ℂ) *
          ∏ v : {v : T // v.val ∉ S},
            (finiteLocalStandardCharacter F v.val.val (aU v * y.2 v.val) : ℂ) := by
      unfold sAdeleStandardCharacter
      have hsplit := Fintype.prod_subtype_mul_prod_subtype (fun v : T ↦ v.val ∈ S)
        (fun v : T ↦ finiteLocalStandardCharacter F v.val ((x * y).2 v))
      have hfst : (∏ w : InfinitePlace F,
          adeleStandardCharacter F (Pi.single w ((x * y).1 w), 0)) =
          (∏ w : InfinitePlace F,
            adeleStandardCharacter F (Pi.single w (((aArch, aS) * yS).1 w), 0)) := by
        refine Finset.prod_congr rfl fun w _ ↦ ?_
        rw [Prod.fst_mul, Prod.fst_mul, hx1]
      have hsub : (∏ v : {v : T // v.val ∈ S},
          finiteLocalStandardCharacter F v.val.val ((x * y).2 v.val)) =
          ∏ w : S, finiteLocalStandardCharacter F w.val (((aArch, aS) * yS).2 w) := by
        refine Fintype.prod_equiv eS.symm _ _ fun v ↦ ?_
        change finiteLocalStandardCharacter F v.val.val (x.2 v.val * y.2 v.val) =
          finiteLocalStandardCharacter F v.val.val (aS ⟨v.val.val, v.property⟩ * y.2 v.val)
        rw [← hxS ⟨v.val.val, v.property⟩]
      have hsnd : (∏ v : {v : T // v.val ∉ S},
          finiteLocalStandardCharacter F v.val.val ((x * y).2 v.val)) =
          ∏ v : {v : T // v.val ∉ S},
            finiteLocalStandardCharacter F v.val.val (aU v * y.2 v.val) := by
        refine Finset.prod_congr rfl fun v _ ↦ ?_
        change finiteLocalStandardCharacter F v.val.val (x.2 v.val * y.2 v.val) = _
        rw [hxU v]
      have hcoe : (↑(∏ v : {v : T // v.val ∉ S},
            finiteLocalStandardCharacter F v.val.val (aU v * y.2 v.val)) : ℂ) =
          ∏ v : {v : T // v.val ∉ S},
            (finiteLocalStandardCharacter F v.val.val (aU v * y.2 v.val) : ℂ) :=
        map_prod Circle.coeHom _ Finset.univ
      rw [← hsplit, hfst, hsub, hsnd]
      simp only [Circle.coe_mul]
      rw [← mul_assoc]
      exact congrArg (fun z : ℂ ↦ _ * z) hcoe
    have hstar : star (sAdeleStandardCharacter F T (x * y) : ℂ) =
        star (sAdeleStandardCharacter F S ((aArch, aS) * yS) : ℂ) *
          ∏ v : {v : T // v.val ∉ S},
            star (finiteLocalStandardCharacter F v.val.val (aU v * y.2 v.val) : ℂ) := by
      rw [hchar, star_mul', star_prod]
    dsimp only [Φ]
    rw [htrans, hstar, Finset.prod_mul_distrib]
    dsimp only [H, b]
    ring
  have hfact : sAdeleSchwartzFourier (Π(hST) g) (Multiplicative.ofAdd y) =
      sAdeleSchwartzFourier g (Multiplicative.ofAdd yS) *
        ∏ v : {v : T // v.val ∉ S},
          tamagawaFourier (finiteLocalAdditiveTamagawaMeasure F v.val.val)
            (finiteLocalStandardCharacter F v.val.val)
            ((v.val.val.adicCompletionIntegers F : Set (B v.val)).indicator fun _ ↦ (1 : ℂ))
            (y.2 v.val) := by
    calc
      sAdeleSchwartzFourier (Π(hST) g) (Multiplicative.ofAdd y)
        = ∫ x : SAdeleRing F T, Φ x ∂(μArch.prod μT) := rfl
      _ = ∫ p : SAdeleRing F S × ((v : {v : T // v.val ∉ S}) → B v.val), Φ (eTotal p)
            ∂((μArch.prod μS).prod μU) := (heTotal.integral_comp' Φ).symm
      _ = ∫ p : SAdeleRing F S × ((v : {v : T // v.val ∉ S}) → B v.val),
            H p.1 * ∏ v : {v : T // v.val ∉ S}, b v (p.2 v) ∂((μArch.prod μS).prod μU) := by
          refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hΦ)
      _ = (∫ xS : SAdeleRing F S, H xS ∂(μArch.prod μS)) *
            ∫ aU : (v : {v : T // v.val ∉ S}) → B v.val,
              ∏ v : {v : T // v.val ∉ S}, b v (aU v) ∂μU :=
          MeasureTheory.integral_prod_mul (μ := μArch.prod μS) (ν := μU) H
            (fun aU ↦ ∏ v : {v : T // v.val ∉ S}, b v (aU v))
      _ = sAdeleSchwartzFourier g (Multiplicative.ofAdd yS) *
            ∏ v : {v : T // v.val ∉ S},
              tamagawaFourier (finiteLocalAdditiveTamagawaMeasure F v.val.val)
                (finiteLocalStandardCharacter F v.val.val)
                ((v.val.val.adicCompletionIntegers F : Set (B v.val)).indicator fun _ ↦ (1 : ℂ))
                (y.2 v.val) :=
          congrArg₂ (· * ·) rfl (MeasureTheory.integral_fintype_prod_eq_prod b)
  rw [hfact]
  congr 1
  apply Finset.prod_congr rfl
  intro v _
  rw [finiteLocalTamagawaFourier_integers, MeasureTheory.measureReal_def,
    finiteLocalAdditiveTamagawaMeasure_integers]
  by_cases hv : ‖y.2 v.val‖ ≤ (v.val.val.asIdeal.absNorm : ℝ) ^
      multiplicity v.val.val.asIdeal (differentIdeal ℤ (𝓞 F))
  · simp [hv, Set.indicator]
  · simp [hv, Set.indicator]

private theorem sLocalAbsolutePW_fourier_transition_support {S T : Finset V} (hST : S ⊆ T)
    (g : B(S)) (y : SAdeleRing F T)
    (hy : sAdeleSchwartzFourier (Π(hST) g) (Multiplicative.ofAdd y) ≠ 0) :
    let yS : SAdeleRing F S := (y.1, fun w : S ↦ y.2 ⟨w.val, hST w.property⟩)
    sAdeleSchwartzFourier g (Multiplicative.ofAdd yS) ≠ 0 ∧
      ∀ v : {v : T // v.val ∉ S},
        ‖y.2 v.val‖ ≤
          (v.val.val.asIdeal.absNorm : ℝ) ^ multiplicity v.val.val.asIdeal (differentIdeal ℤ (𝓞 F)) := by
  intro yS
  rw [sLocalPW_fourier_insertion] at hy
  refine ⟨left_ne_zero_of_mul hy, fun v ↦ ?_⟩
  by_contra hv
  apply right_ne_zero_of_mul hy
  exact Finset.prod_eq_zero (Finset.mem_univ v) (if_neg hv)

end LocalFourierSupport

section AbsoluteLevels

open Classical

/-- Paper: Proposition 8.4.1.2(1), p. 465.
Increasing the box size enlarges each of the two absolute PW levels. -/
theorem sLocalAbsolutePW_mono (hST : S ⊆ T) {X Y : ℝ} (_hXY : X ≤ Y)
    (D : Submodule ℂ (B(T))) (ω : PontryaginDual J₁(T)) :
    sLocalAbsolutePW hST X D ω ≤ sLocalAbsolutePW hST Y D ω := by
  have hbox : sLocalPWBox S X ⊆ sLocalPWBox S Y := fun _ hx ↦
    ⟨fun w ↦ (hx.1 w).trans _hXY, fun v ↦ (hx.2 v).trans _hXY⟩
  have hgen : {f : B(S) | inBand(sLocalPWBox S X, f)} ⊆
      {f : B(S) | inBand(sLocalPWBox S Y, f)} :=
    fun _ hf ↦ ⟨hf.1, hf.2.trans (Set.preimage_mono hbox)⟩
  have htests : sLocalPWCompactTests hST (sLocalPWBox S X) ≤ sLocalPWCompactTests hST (sLocalPWBox S Y) :=
    Submodule.map_mono (Submodule.span_mono hgen)
  exact Submodule.topologicalClosure_mono (Submodule.map_mono (inf_le_inf htests le_rfl))

private theorem sLocalZeroMomentTheta_eq_top_of_translate
    {E W : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup W] [Module ℂ W]
    (p : E →ₗ[ℂ] ℂ × ℂ) (θ : E →ₗ[ℂ] W) (t : E → E)
    (a b : ℂ) (ha : a ≠ 1) (hab : a ≠ b)
    (hp : ∀ f, p (t f) = ((p f).1, b * (p f).2)) (hθ : ∀ f, θ (t f) = a • θ f) :
    p.ker.map θ.ker.mkQ = ⊤ := by
  apply top_unique
  rintro x -
  obtain ⟨f, rfl⟩ := θ.ker.mkQ_surjective x
  -- The first difference kills evaluation at zero. The second kills the Fourier value at zero.
  let k := t f - f
  let h := t k - b • k
  have hk : (p k).1 = 0 := by simp [k, hp]
  have hh : h ∈ p.ker := by
    change p (t k - b • k) = 0
    rw [map_sub, map_smul, hp, sub_eq_zero]
    exact Prod.ext (by simp [hk]) (by simp)
  have hθk : θ k = (a - 1) • θ f := by simp [k, hθ, sub_smul]
  have hθh : θ h = ((a - b) * (a - 1)) • θ f := by
    change θ (t k - b • k) = _
    rw [map_sub, map_smul, hθ, ← sub_smul, hθk, smul_smul]
  let c := (a - b) * (a - 1)
  have hc : c ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hab) (sub_ne_zero.mpr ha)
  refine ⟨c⁻¹ • h, p.ker.smul_mem _ hh, ?_⟩
  simp only [Submodule.mkQ_apply, Submodule.Quotient.eq]
  change θ (c⁻¹ • h - f) = 0
  rw [map_sub, map_smul, hθh]
  change c⁻¹ • (c • θ f) - θ f = 0
  rw [inv_smul_smul₀ hc, sub_self]

open MeasureTheory in
private theorem sLocalZeroMomentTheta_eq_top_fourier {F : Type*} [Field F] [NumberField F]
    {T : Finset (HeightOneSpectrum (𝓞 F))} (u : (SAdeleRing F T)ˣ) :
    ∃ b : ℝ≥0, ∀ f : SchwartzBruhat (Multiplicative (SAdeleRing F T)),
      sAdeleSchwartzFourier (schwartzBruhatUnitTranslate u f) (Multiplicative.ofAdd 0) =
        ((b : ℝ) : ℂ) * sAdeleSchwartzFourier f (Multiplicative.ofAdd 0) := by
  let A := SAdeleRing F T
  let G := Multiplicative A
  let (w : InfinitePlace F) : MeasurableSpace w.Completion := borel _
  let (v : HeightOneSpectrum (𝓞 F)) : MeasurableSpace (v.adicCompletion F) := borel _
  let : MeasurableSpace (InfiniteAdeleRing F) :=
    inferInstanceAs (MeasurableSpace ((w : InfinitePlace F) → w.Completion))
  let : MeasurableSpace A :=
    inferInstanceAs (MeasurableSpace (InfiniteAdeleRing F × ((v : T) → v.val.adicCompletion F)))
  let μ : Measure G := sAdditiveTamagawaMeasure F T
  obtain ⟨hT₂, hLC, hBor, hHaar, hReg⟩ := sAdele_fourierMeasure (F := F) (S := T)
  let : T2Space G := hT₂
  let : LocallyCompactSpace G := hLC
  let : BorelSpace G := hBor
  let : μ.IsHaarMeasure := hHaar
  let : μ.Regular := hReg
  let d : G ≃ₜ* G :=
    { toFun := fun x ↦ Multiplicative.ofAdd ((↑u⁻¹ : A) * x.toAdd)
      invFun := fun x ↦ Multiplicative.ofAdd ((u : A) * x.toAdd)
      left_inv := fun x ↦ Multiplicative.ext (by simp [← mul_assoc])
      right_inv := fun x ↦ Multiplicative.ext (by simp [← mul_assoc])
      map_mul' := fun x y ↦ Multiplicative.ext (mul_add _ _ _)
      continuous_toFun := continuous_ofAdd.comp (continuous_const.mul continuous_toAdd)
      continuous_invFun := continuous_ofAdd.comp (continuous_const.mul continuous_toAdd) }
  -- Dilation sends additive Haar measure to a nonnegative multiple of itself.
  let ν := μ.map d
  let : ν.IsHaarMeasure := d.isHaarMeasure_map μ
  let : ν.Regular := Measure.Regular.map d.toHomeomorph
  refine ⟨ν.haarScalarFactor μ, fun f ↦ ?_⟩
  rw [sAdeleSchwartzFourier_apply_zero, sAdeleSchwartzFourier_apply_zero]
  change (∫ x : G, f (d.toHomeomorph.toMeasurableEquiv x) ∂μ) = _ * ∫ x : G, f x ∂μ
  rw [← integral_map_equiv d.toHomeomorph.toMeasurableEquiv (fun x ↦ f x)]
  change (∫ x : G, f x ∂ν) = _
  calc
    _ = ∫ x : G, f x ∂(ν.haarScalarFactor μ • μ) :=
      congrArg (fun m : Measure G ↦ ∫ x : G, f x ∂m)
        (Measure.isMulLeftInvariant_eq_smul_of_regular ν μ)
    _ = _ := by
      rw [integral_smul_nnreal_measure]
      rfl

/-- Paper: Proposition 8.4.1.2(1), p. 466.
For a nontrivial norm-one character the tests with both zero moments
have the same homogeneous theta image as the unrestricted tests. -/
theorem sLocalZeroMomentTheta_eq_top (ω : PontryaginDual J₁(T)) (_hω : ω ≠ 1) :
    (Z₀(T)).map (q(T, ω)) = ⊤ := by
  have hex : ∃ h : J₁(T), (ω h : ℂ) ≠ 1 :=
    not_forall.mp fun hall ↦ _hω (PontryaginDual.ext fun x ↦ Subtype.ext (hall x))
  obtain ⟨h, hh⟩ := hex
  obtain ⟨u, hu⟩ := QuotientGroup.mk_surjective h.val
  obtain ⟨b, hb⟩ := sLocalZeroMomentTheta_eq_top_fourier u
  have hne : (ω h : ℂ) ≠ ((b : ℝ) : ℂ) := by
    intro he
    have hb1 : (b : ℝ) = 1 :=
      (Real.norm_of_nonneg b.property).symm.trans
        ((Complex.norm_real _).symm.trans ((congrArg norm he).symm.trans (Circle.norm_coe _)))
    exact hh (he.trans (by exact_mod_cast hb1))
  apply sLocalZeroMomentTheta_eq_top_of_translate
    ((sAdelePolarValues_isLinear (F := F) (S := T)).mk' _)
    (sLocalHomogeneousAdelicTheta F T ω)
    (schwartzBruhatUnitTranslate u) (ω h : ℂ) ((b : ℝ) : ℂ) hh hne
  · intro f
    apply Prod.ext
    · exact congrArg f (congrArg Multiplicative.ofAdd (mul_zero _))
    · exact hb f
  · exact sLocalHomogeneousTheta_unitTranslate ω h u hu


/-- Fourier inversion gives a continuous inverse on the local test space. -/
private theorem sLocalAbsolutePW_fourier_inv (f : B(S)) :
    sAdeleSchwartzFourier (sAdeleSchwartzFourier (sAdeleSchwartzFourier
      (sAdeleSchwartzFourier f))) = f := by
  apply Subtype.ext
  funext x
  exact (sLocal_fourier_inversion (sAdeleSchwartzFourier (sAdeleSchwartzFourier f))
    x.toAdd).trans ((sLocal_fourier_inversion f (-x.toAdd)).trans
      (congrArg (fun y ↦ f (Multiplicative.ofAdd y)) (neg_neg x.toAdd)))

private theorem sLocalAbsolutePW_transition_self (f : B(S)) : sAdeleSchwartzTransition F (le_rfl (a := S)) f = f := by
  classical
  apply Subtype.ext
  funext x
  rw [← show Multiplicative.ofAdd x.toAdd = x from rfl, sAdeleSchwartzTransition_apply,
    ite_eq_left (fun w hw ↦ (hw w.property).elim)]

/-- Tests with compact Fourier support approximate every local test. -/
private theorem sLocalAbsolutePW_fourier_compact_seq (f : B(S)) :
    ∃ fₙ : ℕ → B(S), (∀ n, HasCompactSupport (sAdeleSchwartzFourier (fₙ n)).val) ∧
      Tendsto fₙ atTop (𝓝 f) := by
  obtain ⟨L, hL⟩ := sLocal_fourier_continuousLinear (F := F) (S := S)
  obtain ⟨u, hu, ht⟩ := exists_sAdeleSchwartz_compact_support_seq (sAdeleSchwartzFourier f)
  let M := L.comp (L.comp L)
  have hM (g : B(S)) : M g = sAdeleSchwartzFourier (sAdeleSchwartzFourier (sAdeleSchwartzFourier g)) := by
    change L (L (L g)) = _
    rw [hL, hL, hL]
  refine ⟨M ∘ u, fun n ↦ ?_, ?_⟩
  · change HasCompactSupport (sAdeleSchwartzFourier (M (u n))).val
    rw [hM, sLocalAbsolutePW_fourier_inv]
    exact hu n
  · have he := M.continuous.continuousAt.tendsto.comp ht
    rwa [hM, sLocalAbsolutePW_fourier_inv] at he

/-- The two zero moments can be imposed by subtracting fixed tests whose Fourier
transforms are compactly supported. -/
private theorem sLocalAbsolutePW_fourier_compact_seq_polar (f : Z₀(S)) :
    ∃ fₙ : ℕ → B(S), (∀ n, fₙ n ∈ Z₀(S) ∧ HasCompactSupport (sAdeleSchwartzFourier (fₙ n)).val) ∧
      Tendsto fₙ atTop (𝓝 f.val) := by
  obtain ⟨L, hL⟩ := sLocal_fourier_continuousLinear (F := F) (S := S)
  let P (g : B(S)) := g (Multiplicative.ofAdd 0)
  let Q (g : B(S)) := L g (Multiplicative.ofAdd 0)
  let K : Set (SAdeleRing F S) := univ
  obtain ⟨a, haK, haP, haQ⟩ := sLocalPWCompactTests_moments_surjective (F := F) (S := S) (T := S)
    le_rfl K univ_mem 1 0
  obtain ⟨b, hbK, hbP, hbQ⟩ := sLocalPWCompactTests_moments_surjective (F := F) (S := S) (T := S)
    le_rfl K univ_mem 0 1
  have hc (z : B(S)) (hz : z ∈ sLocalPWCompactTests le_rfl K) :
      HasCompactSupport (L z).val := by
    obtain ⟨w, hw, hwc, -⟩ := (mem_sLocalPWCompactTests le_rfl K z).mp hz
    rw [sLocalAbsolutePW_transition_self] at hw
    rw [hL, ← hw]
    exact hwc
  obtain ⟨u, hu, ht⟩ := sLocalAbsolutePW_fourier_compact_seq f.val
  let r (g : B(S)) := g - P g • a - Q g • b
  have hP : Continuous P := continuous_sAdeleSchwartz_eval 0
  have hQ : Continuous Q := hP.comp L.continuous
  have hr : Continuous r := (continuous_id.sub (hP.smul continuous_const)).sub (hQ.smul continuous_const)
  have hf := (mem_sAdelePolarSubspace f.val).mp f.property
  have hrf : r f.val = f.val := by
    change f.val - (f.val (Multiplicative.ofAdd 0)) • a - (L f.val (Multiplicative.ofAdd 0)) • b = f.val
    rw [hL, hf.1, hf.2, zero_smul, zero_smul, sub_zero, sub_zero]
  refine ⟨r ∘ u, fun n ↦ ?_, ?_⟩
  · have he : L (r (u n)) = L (u n) - P (u n) • L a - Q (u n) • L b := by
      change L (u n - P (u n) • a - Q (u n) • b) = _
      simp only [map_sub, map_smul]
    change r (u n) ∈ Z₀(S) ∧ HasCompactSupport (sAdeleSchwartzFourier (r (u n))).val
    constructor
    · apply (mem_sAdelePolarSubspace _).mpr
      constructor
      · change P (u n) - P (u n) * a (Multiplicative.ofAdd 0) -
          Q (u n) * b (Multiplicative.ofAdd 0) = 0
        rw [haP, hbP, mul_one, mul_zero, sub_self, sub_zero]
      · rw [← hL, he]
        change Q (u n) - P (u n) * L a (Multiplicative.ofAdd 0) -
          Q (u n) * L b (Multiplicative.ofAdd 0) = 0
        rw [hL, hL, haQ, hbQ, mul_zero, mul_one, sub_zero, sub_self]
    · rw [← hL, he]
      have huc : HasCompactSupport (L (u n)).val := (hL (u n)).symm ▸ hu n
      exact (huc.sub ((hc a haK).smul_left (f := fun _ ↦ P (u n)))).sub
        ((hc b hbK).smul_left (f := fun _ ↦ Q (u n)))
  · have h := hr.continuousAt.tendsto.comp ht
    rwa [hrf] at h

/-- A compact set is contained in a sufficiently large Fourier box. -/
private theorem sLocalAbsolutePW_compact_box {K : Set (Multiplicative (SAdeleRing F S))}
    (hK : IsCompact K) : ∃ X > 0, K ⊆ Multiplicative.toAdd ⁻¹' sLocalPWBox S X := by
  let N (x : SAdeleRing F S) :=
    (∑ w : InfinitePlace F, ‖x.1 w‖ ^ w.mult) + ∑ v : S, ‖x.2 v‖
  have hN : Continuous N := (continuous_finsetSum _ fun w _ ↦
    ((continuous_apply w).comp continuous_fst).norm.pow w.mult).add
      (continuous_finsetSum _ fun v _ ↦ ((continuous_apply v).comp continuous_snd).norm)
  obtain ⟨R, hR⟩ := (hK.image (hN.comp continuous_toAdd)).bddAbove
  refine ⟨max R 1, zero_lt_one.trans_le (le_max_right _ _), fun x hx ↦ ?_⟩
  have hxR : N x.toAdd ≤ max R 1 := (hR (mem_image_of_mem _ hx)).trans (le_max_left _ _)
  refine ⟨fun w ↦ ?_, fun v ↦ ?_⟩
  · exact (Finset.single_le_sum (fun i _ ↦ by positivity) (Finset.mem_univ w)).trans
      ((le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)).trans hxR)
  · exact (Finset.single_le_sum (fun i _ ↦ norm_nonneg _) (Finset.mem_univ v)).trans
      ((le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ by positivity)).trans hxR)

private theorem sLocalAbsolutePW_insert_polar (hST : S ⊆ T) (f : B(S)) :
    Π(hST) f ∈ Z₀(T) ↔ f ∈ Z₀(S) := by
  classical
  obtain ⟨c, hc, hF⟩ := sLocalPWTests_moments_surjective_transition (F := F) hST
  have h0 : Π(hST) f (Multiplicative.ofAdd 0) = f (Multiplicative.ofAdd 0) := by
    rw [sAdeleSchwartzTransition_apply, ite_eq_left (fun w _ ↦ (w.val.adicCompletionIntegers F).zero_mem)]
    rfl
  rw [mem_sAdelePolarSubspace, mem_sAdelePolarSubspace, h0, hF, mul_eq_zero, or_iff_right hc]

open MeasureTheory in
/-- On the trivial local component the theta kernel has both moments zero, as
seen by continuing the class into the global trivial-character residue map. -/
private theorem sLocalAbsolutePW_trivial_kernel_polar (f : B(T))
    (hf : f ∈ (sLocalHomogeneousAdelicTheta F T 1).ker) :
    f ∈ Z₀(T) := by
  let c : unramifiedOutside F T := ⟨1, (mem_unramifiedOutside_iff F T 1).mpr (fun _ _ _ ↦ rfl)⟩
  have hc : ∀ x : C₁, c.val x.val = ((1 : PontryaginDual C₁) x : ℂ) := fun _ ↦ rfl
  let hω : NormOneCharacterUnramifiedOutside (F := F) 1 T := ⟨c, hc⟩
  have htriv : sLocalNormOneCharacter (F := F) T 1 hω = 1 := by
    apply PontryaginDual.ext
    intro y
    apply Subtype.ext
    have h := sLocalNormOneCharacter_eq_sIdeleRestriction 1 c hc y
    obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective y.val
    rw [← hg, sIdeleRestriction_mk] at h
    exact h
  have hf' : f ∈ (sLocalHomogeneousAdelicTheta F T
      (sLocalNormOneCharacter (F := F) T 1 hω)).ker := by rw [htriv]; exact hf
  let G := sAdeleSchwartzToGlobal F T f
  have hG : G ∈ (homogeneousAdelicThetaLinearMap F 1).ker :=
    sLocalHomogeneousThetaToGlobal_preserves_kernel hω hf'
  obtain ⟨R, hR, -, -, -⟩ := globalConverse_normTwist_exact (F := F)
  have hp := hR G
  rw [show (LinearMap.ker (homogeneousAdelicThetaLinearMap F 1)).mkQ G = 0 from
    (Submodule.Quotient.mk_eq_zero (homogeneousAdelicThetaLinearMap F 1).ker).mpr hG, map_zero] at hp
  let : MeasurableSpace (IdeleClassGroup (𝓞 F) F) := borel _
  let μ := normOneIdeleClassTamagawaMeasure F
  let : CompactSpace C₁ := (ideleClassGroup_finiteness F).2.1
  let : μ.IsHaarMeasure := (multiplicativeTamagawaMeasures_existsUnique F).exists.choose_spec.2.2.2.1
  have hm : ((μ univ).toReal : ℂ) ≠ 0 := by
    exact_mod_cast (measureReal_univ_pos (μ := μ)).ne'
  have hG0 : G (Multiplicative.ofAdd 0) = 0 :=
    (mul_eq_zero.mp (congrArg Prod.fst hp.symm)).resolve_left (neg_ne_zero.mpr hm)
  have hGF : adeleSchwartzFourier G (Multiplicative.ofAdd 0) = 0 :=
    (mul_eq_zero.mp (congrArg Prod.snd hp.symm)).resolve_left hm
  obtain ⟨m, hm₀, hM⟩ := sAdeleSchwartzToGlobal_fourier_zero_scale (F := F) (S := T)
  apply (mem_sAdelePolarSubspace f).mpr
  constructor
  · change sAdeleSchwartzToGlobal F T f (Multiplicative.ofAdd 0) = 0 at hG0
    rwa [sAdeleSchwartzToGlobal_apply, ite_eq_left (fun v _ ↦ (v.adicCompletionIntegers F).zero_mem),
      map_zero] at hG0
  · change adeleSchwartzFourier (sAdeleSchwartzToGlobal F T f) (Multiplicative.ofAdd 0) = 0 at hGF
    rw [hM] at hGF
    exact (mul_eq_zero.mp hGF).resolve_left hm₀

/-- Each larger-stage quotient representative can be replaced by an inserted
test with the same pole constraint. -/
private theorem sLocalAbsolutePW_exists_insert_rep
    (hST : S ⊆ T) (hPic : PicTrivial) (ω : PontryaginDual C₁)
    (hω : NormOneCharacterUnramifiedOutside ω S) (χ : PontryaginDual J₁(T))
    (hχ : χ = descend(hST, ω, hω))
    (f : B(T)) :
    ∃ g : B(S), q(T, χ) (Π(hST) g) = q(T, χ) f ∧ (f ∈ Z₀(T) → g ∈ Z₀(S)) := by
  classical
  rcases eq_or_lt_of_le hST with h | h
  · subst T
    exact ⟨f, congrArg (q(S, χ)) (sLocalAbsolutePW_transition_self f), id⟩
  · have hU : ∀ (x : J₁(T)) (u : relativeIntegralIdeleUnits F S T),
        x.val = QuotientGroup.mk u.val → χ x = 1 := by
      rw [hχ]
      exact sLocalHomogeneousThetaToGlobal_equiv_of_unramified_units hST hω
    obtain ⟨η, e, hη, he⟩ := sLocalHomogeneousThetaTransition_equiv_of_unramified h hPic χ hU
    let x := e.symm (q(T, χ) f)
    have hx (g : B(S)) (hg : q(S, η) g = x) : q(T, χ) (Π(hST) g) = q(T, χ) f :=
      (he g).symm.trans ((congrArg e hg).trans (e.apply_symm_apply _))
    by_cases ht : η = 1
    · obtain ⟨g, hg⟩ := (sLocalHomogeneousAdelicTheta F S η).ker.mkQ_surjective x
      refine ⟨g, hx g hg, fun hf ↦ ?_⟩
      have ht' : χ = 1 := by
        apply PontryaginDual.ext
        intro y
        have h := hη y
        rw [ht] at h
        exact h.symm
      have hker : Π(hST) g - f ∈ (sLocalHomogeneousAdelicTheta F T (1 : PontryaginDual J₁(T))).ker := by
        rw [← ht']
        apply (Submodule.Quotient.mk_eq_zero (sLocalHomogeneousAdelicTheta F T χ).ker).mp
        change q(T, χ) (Π(hST) g - f) = 0
        rw [map_sub, hx g hg, sub_self]
      have hzero := sLocalAbsolutePW_trivial_kernel_polar (Π(hST) g - f) hker
      have hsum := (Z₀(T)).add_mem hzero hf
      rw [sub_add_cancel] at hsum
      exact (sLocalAbsolutePW_insert_polar hST g).mp hsum
    · have hy : x ∈ (Z₀(S)).map (q(S, η)) := by
        rw [sLocalZeroMomentTheta_eq_top η ht]
        exact Submodule.mem_top
      obtain ⟨g, hg, hq⟩ := Submodule.mem_map.mp hy
      exact ⟨g, hx g hq, fun _ ↦ hg⟩

private theorem sLocalAbsolutePW_push_seq (hST : S ⊆ T) (D : Submodule ℂ (B(T)))
    (χ : PontryaginDual J₁(T)) (g : B(S))
    (u : ℕ → B(S)) (hu : ∀ n, HasCompactSupport (sAdeleSchwartzFourier (u n)).val)
    (hD : ∀ n, Π(hST) (u n) ∈ D) (ht : Tendsto u atTop (𝓝 g)) :
    ∃ v : ℕ → Θ(T, χ), (∀ n, ∃ X > 0, v n ∈ sLocalAbsolutePW hST X D χ) ∧
      Tendsto v atTop (𝓝 (q(T, χ) (Π(hST) g))) := by
  refine ⟨fun n ↦ q(T, χ) (Π(hST) (u n)), fun n ↦ ?_, ?_⟩
  · obtain ⟨X, hX, hbox⟩ := sLocalAbsolutePW_compact_box (hu n)
    exact ⟨X, hX, sLocalAbsolutePW_mk_mem hST X D χ (u n) ⟨hu n, hbox⟩ (hD n)⟩
  · exact (((sLocalHomogeneousAdelicTheta F T χ).ker.mkQL.continuous).comp
      (sAdeleSchwartzTransition_isEmbedding F hST).continuous).continuousAt.tendsto.comp ht

/-- Paper: Proposition 8.4.1.2(1), p. 465.
The union of the absolute PW levels is sequentially dense in the full or zero-moment
homogeneous theta space, according to the chosen test constraint. -/
theorem sLocalAbsolutePW_seqDense {S₀ : Finset (HeightOneSpectrum (𝓞 F))}
    (hST : S ⊆ T) (_hT : T = S ∪ S₀)
    (_hdis : Disjoint S S₀) (_hsat : IsSaturatedPlaceSet (F := F) S₀)
    (_hPic : PicTrivial) (ω : PontryaginDual C₁) (hu : NormOneCharacterUnramifiedOutside ω S)
    (χ : PontryaginDual J₁(T)) (_hχ : χ = descend(hST, ω, hu))
    (D : Submodule ℂ (B(T))) (_hD : D = ⊤ ∨ D = Z₀(T)) :
    ∀ (x : Θ(T, χ)), x ∈ D.map (q(T, χ)) → ∃ u : ℕ → Θ(T, χ),
      (∀ n, ∃ X > 0, u n ∈ sLocalAbsolutePW hST X D χ) ∧
        Tendsto u atTop (𝓝 x) := by
  intro x hx
  obtain ⟨f, hf, rfl⟩ := Submodule.mem_map.mp hx
  obtain ⟨g, hg, hpol⟩ := sLocalAbsolutePW_exists_insert_rep hST _hPic ω hu χ _hχ f
  rcases _hD with rfl | rfl
  · obtain ⟨u, hu, ht⟩ := sLocalAbsolutePW_fourier_compact_seq g
    rw [← hg]
    exact sLocalAbsolutePW_push_seq hST ⊤ χ g u hu (fun _ ↦ Submodule.mem_top) ht
  · obtain ⟨u, hu, ht⟩ := sLocalAbsolutePW_fourier_compact_seq_polar ⟨g, hpol hf⟩
    rw [← hg]
    exact sLocalAbsolutePW_push_seq hST (Z₀(T)) χ g u (fun n ↦ (hu n).2)
      (fun n ↦ (sLocalAbsolutePW_insert_polar hST (u n)).mpr (hu n).1) ht

/-- Paper: Proposition 8.4.1.2(2)–(3), p. 467. Multiply the base product bound
by the Fourier radii of the exterior valuation rings. -/
def sLocalPWCutoff (S : Finset V) (Y : ℝ) : ℝ :=
  Y * ∏ᶠ v : V, if v ∈ S then 1 else
    (v.asIdeal.absNorm : ℝ) ^ multiplicity v.asIdeal (differentIdeal ℤ (𝓞 F))

/-- Paper: Proposition 8.4.2.2(2), p. 472. The support cutoff is positive
at each positive product level. -/
theorem sLocalPWCutoff_pos (S : Finset V) {Y : ℝ} (hY : 0 < Y) :
    0 < sLocalPWCutoff S Y := by
  classical
  let D (v : V) := if v ∈ S then (1 : ℝ) else
    (v.asIdeal.absNorm : ℝ) ^ multiplicity v.asIdeal (differentIdeal ℤ (𝓞 F))
  have hD (v : V) : 1 ≤ D v := by
    dsimp only [D]
    split
    · rfl
    · exact one_le_pow₀ (by exact_mod_cast (HeightOneSpectrum.one_lt_absNorm v).le)
  change 0 < Y * ∏ᶠ v, D v
  apply mul_pos hY
  by_cases h : (mulSupport D).Finite
  · rw [finprod_eq_finsetProd_of_mulSupport_subset D (s := h.toFinset)
      (fun v hv ↦ h.mem_toFinset.mpr hv)]
    exact zero_lt_one.trans_le (Finset.one_le_prod₀ fun v _ ↦ hD v)
  · rw [finprod_of_not_hasFiniteMulSupport h]
    exact zero_lt_one

/-- Paper: Theorem 2.2.3.2, p. 40, and the proof of Proposition 8.4.1.2(2)–(3), p. 467.
The global Fourier transform of the global insertion of an S-local test vanishes at every
adele where the S-local Fourier transform vanishes at the projection, and at every adele
having a coordinate outside S beyond a fixed bound. The bounds are at least one and equal
to one at all but finitely many places.
Integration over the integer tail gives the support bound: translation by the omitted integer rings
leaves the inserted test invariant, so the transform vanishes off the annihilator of those
rings, and on the annihilator the tail integrates to a positive constant
(compare `tamagawaFourier_sAdeleLift` in `AppA_AlgebraicNT/Sec3.lean`, where the bound is
the absolute norm of the place raised to the exponent of the different). -/
private theorem sLocalAbsolutePW_globalSupport_fourier {F : Type*} [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) :
    let D := fun v : HeightOneSpectrum (𝓞 F) ↦ if v ∈ S then (1 : ℝ) else
      (v.asIdeal.absNorm : ℝ) ^ multiplicity v.asIdeal (differentIdeal ℤ (𝓞 F))
    (∀ v, 1 ≤ D v) ∧ (mulSupport D).Finite ∧
      ∀ (h : SchwartzBruhat (Multiplicative (SAdeleRing F S))) (y : AdeleRing (𝓞 F) F),
        adeleSchwartzFourier (sAdeleSchwartzToGlobal F S h) (Multiplicative.ofAdd y) ≠ 0 →
          sAdeleSchwartzFourier h (Multiplicative.ofAdd (adeleProjection F S y)) ≠ 0 ∧
            ∀ v, v ∉ S → ‖y.2 v‖ ≤ D v := by
  classical
  intro D
  refine ⟨fun v ↦ ?_, ?_, ?_⟩
  · dsimp only [D]
    split
    · rfl
    · exact one_le_pow₀ (by exact_mod_cast (HeightOneSpectrum.one_lt_absNorm v).le)
  · apply (Ideal.finite_factors (differentIdeal_ne_bot (A := ℤ) (B := 𝓞 F))).subset
    intro v hv
    by_contra hn
    exact hv (by simp [D, multiplicity_eq_zero_of_not_dvd hn])
  · obtain ⟨c, _, hc⟩ := adeleSchwartzFourier_sAdeleSchwartzToGlobal (F := F) (S := S)
    intro h y hy
    rw [hc] at hy
    split at hy
    · rename_i htail
      exact ⟨fun hz ↦ hy (by rw [hz, smul_zero]), fun v hv ↦ by simpa [D, hv] using htail v hv⟩
    · exact (hy rfl).elim

/-- An idele whose S-coordinates lie in the S-product region of size `Y` and whose other
finite coordinates are bounded by `D` has idelic norm at most `Y` times the product of `D`. -/
private theorem sLocalAbsolutePW_globalSupport_norm {F : Type*} [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) (D : HeightOneSpectrum (𝓞 F) → ℝ)
    (hD : ∀ v, 1 ≤ D v) (hDf : (mulSupport D).Finite) (Y : ℝ) (z : IdeleGroup (𝓞 F) F)
    (hz : (∏ w : InfinitePlace F, ‖(adeleProjection F S z.val).1 w‖ ^ w.mult) *
      (∏ v : S, ‖(adeleProjection F S z.val).2 v‖) ≤ Y)
    (hout : ∀ v, v ∉ S → ‖z.val.2 v‖ ≤ D v) :
    ((ideleNorm F z : ℝ≥0) : ℝ) ≤ Y * ∏ᶠ v, D v := by
  classical
  obtain ⟨hfin, hnorm⟩ := (ideleNorm_spec F).1 z
  let a : HeightOneSpectrum (𝓞 F) → ℝ := fun v ↦ ‖z.val.2 v‖
  let U : Finset (HeightOneSpectrum (𝓞 F)) := S ∪ hDf.toFinset ∪ Set.Finite.toFinset hfin
  have ha : (∏ᶠ v, a v) = ∏ v ∈ U, a v :=
    finprod_eq_prod_of_mulSupport_subset _ fun v hv ↦ by simp [U, (Set.Finite.mem_toFinset hfin).mpr hv]
  have hDU : (∏ᶠ v, D v) = ∏ v ∈ U, D v :=
    finprod_eq_prod_of_mulSupport_subset _ fun v hv ↦ by
      have hv' : D v ≠ 1 := hv
      simp [U, hv']
  have hSU : S ⊆ U := fun v hv ↦ by simp [U, hv]
  have hD0 (v) : 0 ≤ D v := zero_le_one.trans (hD v)
  let P := ∏ w : InfinitePlace F, ‖z.val.1 w‖ ^ w.mult
  have hP : 0 ≤ P := Finset.prod_nonneg fun w _ ↦ pow_nonneg (norm_nonneg _) _
  have hS : (∏ v ∈ S, a v) = ∏ v : S, ‖(adeleProjection F S z.val).2 v‖ :=
    (Finset.prod_coe_sort S a).symm
  have hPS : P * ∏ v ∈ S, a v ≤ Y := by
    rw [hS]
    exact hz
  have hSnn : 0 ≤ ∏ v ∈ S, a v := Finset.prod_nonneg fun v _ ↦ norm_nonneg _
  have hY : 0 ≤ Y := (mul_nonneg hP hSnn).trans hPS
  have hrest : (∏ v ∈ U \ S, a v) ≤ ∏ v ∈ U \ S, D v :=
    Finset.prod_le_prod₀ (fun v _ ↦ norm_nonneg _)
      fun v hv ↦ hout v (Finset.mem_sdiff.mp hv).2
  have hrestD : (∏ v ∈ U \ S, D v) ≤ ∏ v ∈ U, D v := by
    rw [← Finset.prod_sdiff hSU]
    exact le_mul_of_one_le_right (Finset.prod_nonneg fun v _ ↦ hD0 v)
      (Finset.one_le_prod₀ fun v _ ↦ hD v)
  have hrestD0 : 0 ≤ ∏ v ∈ U \ S, D v := Finset.prod_nonneg fun v _ ↦ hD0 v
  rw [show ((ideleNorm F z : ℝ≥0) : ℝ) = P * ∏ᶠ v, a v from hnorm, ha, hDU,
    ← Finset.prod_sdiff hSU]
  calc P * ((∏ v ∈ U \ S, a v) * ∏ v ∈ S, a v)
      = (P * ∏ v ∈ S, a v) * ∏ v ∈ U \ S, a v := by ring
    _ ≤ Y * ∏ v ∈ U \ S, D v := mul_le_mul hPS hrest
        (Finset.prod_nonneg fun v _ ↦ norm_nonneg _) hY
    _ ≤ Y * ∏ v ∈ U, D v := mul_le_mul_of_nonneg_left hrestD hY

/-- Paper: Proposition 8.4.1.2(2), p. 465, and Proposition 8.4.2.2(2), p. 471.
For any Fourier region inside an S-product region, the global homogeneous theta functions
of the inserted zero-moment tests vanish below a uniform positive idelic norm.
By Riemann–Roch they are the theta functions of the Fourier transforms at the inverse
class, and those vanish above a uniform norm by the product formula. -/
private theorem sLocalAbsolutePW_globalSupport_region {F : Type*} [Field F] [NumberField F]
    {S T : Finset (HeightOneSpectrum (𝓞 F))} (hST : S ⊆ T)
    (ω : PontryaginDual (ideleClassNorm F).ker) (K : Set (SAdeleRing F S)) (Y : ℝ)
    (hY : 0 < Y)
    (hK : ∀ x ∈ K, (∏ w : InfinitePlace F, ‖x.1 w‖ ^ w.mult) * (∏ v : S, ‖x.2 v‖) ≤ Y) :
    ∀ (f : SchwartzBruhat (Multiplicative (SAdeleRing F T))),
      f ∈ sLocalPWTests hST K ⊓ sAdelePolarSubspace F T →
      tsupport (homogeneousAdelicTheta ω (sAdeleSchwartzToGlobal F T f)) ⊆
        {g | (sLocalPWCutoff S Y)⁻¹ ≤ ((ideleClassNorm F g).val : ℝ)} := by
  classical
  let D (v : HeightOneSpectrum (𝓞 F)) := if v ∈ S then (1 : ℝ) else
    (v.asIdeal.absNorm : ℝ) ^ multiplicity v.asIdeal (differentIdeal ℤ (𝓞 F))
  obtain ⟨hD, hDf, hA⟩ := sLocalAbsolutePW_globalSupport_fourier (F := F) S
  have hD1 : 1 ≤ ∏ᶠ v, D v := by
    rw [finprod_eq_prod_of_mulSupport_subset D (s := hDf.toFinset) fun v hv ↦
      hDf.mem_toFinset.mpr hv]
    exact Finset.one_le_prod₀ fun v _ ↦ hD v
  let bound := Y * ∏ᶠ v, D v
  have hb : 0 < bound := mul_pos hY (zero_lt_one.trans_le hD1)
  rintro f ⟨hf, hf0⟩
  obtain ⟨h, rfl, hhK⟩ := (mem_sLocalPWTests hST K f).mp hf
  let Φ := sAdeleSchwartzToGlobal F T (sAdeleSchwartzTransition F hST h)
  have hΦ : Φ = sAdeleSchwartzToGlobal F S h :=
    LinearMap.congr_fun (sAdeleSchwartzToGlobal_comp (F := F) hST) h
  obtain ⟨hΦ0, hΦ1⟩ := (mem_adelePolarSubspace Φ).mp
    (sAdeleSchwartzToGlobal_mem_polarSubspace (F := F) (S := T) ⟨_, hf0⟩)
  -- The theta function of the Fourier transform vanishes at classes of large norm.
  have hlarge (z : IdeleGroup (𝓞 F) F) (hz : bound < ((ideleNorm F z : ℝ≥0) : ℝ)) :
      adelicTheta (adeleSchwartzFourier Φ) (QuotientGroup.mk z) = 0 := by
    rw [adelicTheta_mk]
    refine (tsum_congr fun ξ ↦ ?_).trans tsum_zero
    by_contra hne
    rw [hΦ] at hne
    obtain ⟨hloc, htail⟩ := hA h _ hne
    let u : IdeleGroup (𝓞 F) F := IdeleGroup.unitEmbedding (𝓞 F) F ξ * z
    have hu : u.val = algebraMap F (AdeleRing (𝓞 F) F) (ξ : F) * z.val := rfl
    have huK : adeleProjection F S u.val ∈ K := by
      have hmem := hhK (subset_tsupport _ hloc)
      rw [hu]
      exact hmem
    have hn := sLocalAbsolutePW_globalSupport_norm S D hD hDf Y u (hK _ huK)
      (fun v hv ↦ by rw [hu]; exact htail v hv)
    have hprin : ideleNorm F u = ideleNorm F z := by
      rw [map_mul, MonoidHom.mem_ker.mp ((ideleNorm_spec F).2 ⟨ξ, rfl⟩), one_mul]
    rw [hprin] at hn
    exact absurd hz (not_lt.mpr hn)
  -- Hence theta of the test vanishes at classes of small norm.
  have hsmall (x : IdeleClassGroup (𝓞 F) F)
      (hx : ((ideleClassNorm F x).val : ℝ) < bound⁻¹) : adelicTheta Φ x = 0 := by
    have hpos : (0 : ℝ) < ((ideleClassNorm F x).val : ℝ) :=
      NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (ideleClassNorm F x).ne_zero)
    rw [adelicTheta_riemannRoch, hΦ0, hΦ1, smul_zero, add_zero, sub_zero]
    induction x using QuotientGroup.induction_on with
    | _ z =>
      rw [← QuotientGroup.mk_inv]
      have hz : ((ideleClassNorm F (QuotientGroup.mk z)).val : ℝ) =
          ((ideleNorm F z : ℝ≥0) : ℝ) := rfl
      have hinv : bound < ((ideleNorm F z⁻¹ : ℝ≥0) : ℝ) := by
        rw [map_inv, Units.val_inv_eq_inv_val, NNReal.coe_inv, ← hz]
        exact (lt_inv_comm₀ hpos hb).mp hx
      rw [hlarge z⁻¹ hinv, smul_zero]
  have hclosed : IsClosed {g : IdeleClassGroup (𝓞 F) F |
      bound⁻¹ ≤ ((ideleClassNorm F g).val : ℝ)} :=
    isClosed_le continuous_const (NNReal.continuous_coe.comp
      (Units.continuous_val.comp (isProperMap_ideleClassNorm F).continuous))
  refine closure_minimal (fun g hg ↦ ?_) hclosed
  by_contra hlt
  simp only [Set.mem_ofPred_eq, not_le] at hlt
  apply hg
  change (∫ k, adelicTheta Φ (k.val * g) * (ω k : ℂ) ∂_) = 0
  refine (MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun k ↦ ?_)).trans
    (MeasureTheory.integral_zero _ _)
  have hk : ((ideleClassNorm F (k.val * g)).val : ℝ) < bound⁻¹ := by
    rw [map_mul, MonoidHom.mem_ker.mp k.property, one_mul]
    exact hlt
  change adelicTheta Φ (k.val * g) * (ω k : ℂ) = 0
  rw [hsmall _ hk, zero_mul]

section

private theorem sLocalPW_picTrivial_integral_representative (S : Finset V)
    (hPic : Subsingleton (CommRing.Pic ((S : Set V).integer F)))
    (x : IdeleClassGroup (𝓞 F) F) :
    ∃ v : (integralAdelesOutside F S)ˣ, x = QuotientGroup.mk (integralIdeleInsertion F S v) := by
  obtain ⟨e⟩ := (sIdeleClassInsertion_cokernel F S).1
  have hmk : QuotientGroup.mk (s := (sIdeleClassInsertion F S).range) x = 1 :=
    e.injective ((hPic.elim _ _).trans e.map_one.symm)
  obtain ⟨y, hy⟩ := (QuotientGroup.eq_one_iff _).mp hmk
  obtain ⟨v, rfl⟩ := QuotientGroup.mk_surjective y
  exact ⟨v, hy.symm⟩

private theorem sLocalPW_insert_mem_isotype (hST : S ⊆ T) (hPic : PicTrivial)
    (ω : PontryaginDual C₁) (hu : NormOneCharacterUnramifiedOutside ω S)
    (u : B(T)) (hu₀ : (sLocalAdelicTheta F T).ker.mkQ u ∈ actionIsotype
      ((existsUnique_sLocalThetaAction (F := F) (S := T)).exists.choose.comp (m(T)).ker.subtype)
      (descend(hST, ω, hu))) :
    (adelicThetaLinearMap F).ker.mkQ (sAdeleSchwartzToGlobal F T u) ∈ actionIsotype
      ((existsUnique_globalThetaAction (F := F)).exists.choose.comp (ideleClassNorm F).ker.subtype)
      ω := by
  rw [mem_actionIsotype] at hu₀ ⊢
  intro x
  obtain ⟨v, hy⟩ := sLocalPW_picTrivial_integral_representative S hPic x.val
  obtain ⟨w, hw⟩ := insert_mem_larger hST v
  have hx : x.val = QuotientGroup.mk (integralIdeleInsertion F T w) := by
    rw [hw]
    exact hy
  let g := Units.map (adeleProjection F T).toMonoidHom (integralIdeleInsertion F T w)
  let z : J₁(T) := ⟨QuotientGroup.mk g, by
    have he := (sIdeleNorm_spec F T).1 w
    change ideleNorm F (integralIdeleInsertion F T w) = sIdeleNorm F T g at he
    exact he.symm.trans (congrArg (ideleClassNorm F) hx.symm |>.trans x.property)⟩
  have hχ := sLocalNormOneCharacter_apply ω (hu.mono hST) w x z hx rfl
  have hlocal := hu₀ z
  change (existsUnique_sLocalThetaAction (F := F) (S := T)).exists.choose
    (QuotientGroup.mk g) (Submodule.Quotient.mk u) =
      (descend(hST, ω, hu) z : ℂ) • Submodule.Quotient.mk u at hlocal
  rw [(existsUnique_sLocalThetaAction (F := F) (S := T)).exists.choose_spec.2 g u, hχ] at hlocal
  change (existsUnique_globalThetaAction (F := F)).exists.choose x.val
    (Submodule.Quotient.mk (sAdeleSchwartzToGlobal F T u)) =
      (ω x : ℂ) • Submodule.Quotient.mk (sAdeleSchwartzToGlobal F T u)
  rw [hx, (existsUnique_globalThetaAction (F := F)).exists.choose_spec.2]
  rw [← sLocalThetaToGlobal_equivariant w u, hlocal, map_smul]
  rfl

open MeasureTheory in
private theorem sLocalPW_global_normalized_of_isotype (ω : PontryaginDual C₁)
    (f : SchwartzBruhat (Multiplicative (AdeleRing (𝓞 F) F)))
    (hf : (adelicThetaLinearMap F).ker.mkQ f ∈ actionIsotype
      ((existsUnique_globalThetaAction (F := F)).exists.choose.comp (ideleClassNorm F).ker.subtype) ω) :
    ∀ g, adelicTheta f g =
      homogeneousAdelicTheta ω f g / ((normOneIdeleClassTamagawaMeasure F).real univ : ℂ) := by
  let μ := normOneIdeleClassTamagawaMeasure F
  let : MeasurableSpace (IdeleClassGroup (𝓞 F) F) := borel _
  let : CompactSpace C₁ := (ideleClassGroup_finiteness F).2.1
  let : μ.IsHaarMeasure :=
    (multiplicativeTamagawaMeasures_existsUnique F).exists.choose_spec.2.2.2.1
  have hm : (μ.real univ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (measureReal_univ_ne_zero (μ := μ))
  intro g
  apply (eq_div_iff hm).2
  have he (a : C₁) : adelicTheta f (a.val * g) * (ω a : ℂ) = adelicTheta f g := by
    let ρ := (existsUnique_globalThetaAction (F := F)).exists.choose
    let φ := thetaQuotientEval (adelicThetaLinearMap F) g (adelicTheta_eval_continuous g)
    have h := congrArg φ ((mem_actionIsotype _ _ _).mp hf a⁻¹)
    change φ (ρ (a.val⁻¹) ((adelicThetaLinearMap F).ker.mkQ f)) =
      φ ((ω a⁻¹ : ℂ) • (adelicThetaLinearMap F).ker.mkQ f) at h
    rw [map_smul] at h
    have hφ := globalThetaAction_eval ρ
      (existsUnique_globalThetaAction (F := F)).exists.choose_spec.2 f g (a.val⁻¹)
      (adelicTheta_eval_continuous g)
    change φ _ = _ at hφ
    rw [hφ, inv_inv] at h
    change adelicTheta f (a.val * g) = (ω a⁻¹ : ℂ) * adelicTheta f g at h
    rw [h, map_inv, mul_comm _ (adelicTheta f g), mul_assoc, ← Circle.coe_mul,
      inv_mul_cancel, Circle.coe_one, mul_one]
  change _ = ∫ a : C₁, adelicTheta f (a.val * g) * (ω a : ℂ) ∂μ
  simp_rw [he]
  rw [integral_const]
  exact mul_comm _ _

end

/-- Paper: Proposition 8.4.1.2(2), p. 465. A representative of the local
probability projection inserts to a representative of the global probability projection. -/
theorem sLocalAbsolutePW_normalizedInsertion {S₀ : Finset V} (hST : S ⊆ T)
    (_hT : T = S ∪ S₀) (_hdis : Disjoint S S₀) (_hsat : IsSaturatedPlaceSet (F := F) S₀)
    (_hPic : PicTrivial) (ω : PontryaginDual C₁) (hu : NormOneCharacterUnramifiedOutside ω S)
    (X : ℝ) (_hX : 0 < X) (f : B(T)) (_hf : f ∈ sLocalPWCompactTests hST (sLocalPWBox S X) ⊓ Z₀(T)) :
    ∃ u : B(T),
      (∀ g, sLocalAdelicThetaOnClasses F T u g =
        sLocalHomogeneousAdelicTheta F T (descend(hST, ω, hu)) f g /
          ((sLocalNormOneQuotientMeasure F T).real univ : ℂ)) ∧
      ∀ g, adelicTheta (sAdeleSchwartzToGlobal F T u) g =
        homogeneousAdelicTheta ω (sAdeleSchwartzToGlobal F T f) g /
          ((normOneIdeleClassTamagawaMeasure F).real univ : ℂ) := by
  let hω := hu.mono hST
  let χ := sLocalNormOneCharacter T ω hω
  let eS := (sLocalThetaIsotypicAverage_equiv χ).2.choose
  let θ := sLocalAdelicTheta F T
  let P := (existsUnique_sLocalThetaIsotypicAverage χ).exists.choose
  have he (v : B(T)) : (eS (q(T, χ) v)).val = P (θ.ker.mkQ v) :=
    (sLocalThetaIsotypicAverage_equiv χ).2.choose_spec v
  obtain ⟨u, hrep⟩ := θ.ker.mkQ_surjective (eS (q(T, χ) f)).val
  refine ⟨u, ?_, ?_⟩
  · intro g
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective g
    rw [sLocalAdelicThetaOnClasses_mk]
    have h := sLocalHomogeneousTheta_probabilityProjector_apply χ f a
    change thetaQuotientEval θ a (sLocalAdelicTheta_continuous_eval a) (P (θ.ker.mkQ f)) = _ at h
    rw [← he f, ← hrep] at h
    exact h
  · have hq : q(T, χ) u = q(T, χ) f := by
      apply eS.injective
      apply Subtype.ext
      have h := DFunLike.congr_fun (sLocalThetaIsotypicAverage_idempotent χ) (θ.ker.mkQ f)
      change P (P (θ.ker.mkQ f)) = P (θ.ker.mkQ f) at h
      exact (he u).trans ((congrArg P (hrep.trans (he f))).trans (h.trans (he f).symm))
    let i := sLocalHomogeneousThetaToGlobal hω
    let U := sAdeleSchwartzToGlobal F T u
    let G := sAdeleSchwartzToGlobal F T f
    have hG : (Submodule.Quotient.mk U : GlobalHomogeneousThetaSpace F ω) =
        Submodule.Quotient.mk G :=
      (sLocalHomogeneousThetaToGlobal_mk hω u).symm.trans
        ((congrArg i hq).trans (sLocalHomogeneousThetaToGlobal_mk hω f))
    have hEq := (globalHomogeneousThetaSpace_mk_eq_iff ω U G).mp hG
    rw [← hEq]
    exact sLocalPW_global_normalized_of_isotype ω (sAdeleSchwartzToGlobal F T u)
      (sLocalPW_insert_mem_isotype hST _hPic ω hu u
        (hrep.symm ▸ (eS (q(T, χ) f)).property))

/-- Paper: Proposition 8.4.1.2(2), p. 465.
At fixed finite stages, global theta of every inserted zero-moment test at this absolute
level vanishes below a uniform positive idelic norm. -/
theorem sLocalAbsolutePW_globalSupport {S₀ : Finset (HeightOneSpectrum (𝓞 F))}
    (hST : S ⊆ T) (_hT : T = S ∪ S₀)
    (_hdis : Disjoint S S₀) (_hsat : IsSaturatedPlaceSet (F := F) S₀)
    (_hPic : PicTrivial) (ω : PontryaginDual C₁) (_hu : NormOneCharacterUnramifiedOutside ω S)
    (X : ℝ) (_hX : 0 < X) :
    ∀ (f : B(T)), f ∈ sLocalPWTests hST (sLocalPWBox S X) ⊓ Z₀(T) →
      tsupport (homogeneousAdelicTheta ω (sAdeleSchwartzToGlobal F T f)) ⊆
        {g | (sLocalPWCutoff S (X ^ count(S)))⁻¹ ≤ ((ideleClassNorm F g).val : ℝ)} := by
  refine sLocalAbsolutePW_globalSupport_region hST ω _ (X ^ count(S)) (pow_pos _hX _) ?_
  rintro x ⟨hinf, hfin⟩
  rw [pow_add]
  have h1 : (∏ w : InfinitePlace F, ‖x.1 w‖ ^ w.mult) ≤ X ^ Fintype.card (InfinitePlace F) :=
    calc (∏ w : InfinitePlace F, ‖x.1 w‖ ^ w.mult) ≤ ∏ _w : InfinitePlace F, X :=
          Finset.prod_le_prod₀ (fun w _ ↦ pow_nonneg (norm_nonneg _) _) fun w _ ↦ hinf w
      _ = X ^ Fintype.card (InfinitePlace F) := by rw [Finset.prod_const, Finset.card_univ]
  have h2 : (∏ v : S, ‖x.2 v‖) ≤ X ^ S.card :=
    calc (∏ v : S, ‖x.2 v‖) ≤ ∏ _v : S, X :=
          Finset.prod_le_prod₀ (fun v _ ↦ norm_nonneg _) fun v _ ↦ hfin v
      _ = X ^ S.card := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe]
  exact mul_le_mul h1 h2 (Finset.prod_nonneg fun v _ ↦ norm_nonneg _) (pow_nonneg _hX.le _)

/-- Paper: Proposition 8.4.1.2(3), p. 465. The Fourier theta function of every
box test has the same upper cutoff as the global lower support estimate. -/
theorem sLocalAbsolutePW_localFourierSupport {S₀ : Finset (HeightOneSpectrum (𝓞 F))}
    (hST : S ⊆ T) (_hT : T = S ∪ S₀)
    (_hdis : Disjoint S S₀) (_hsat : IsSaturatedPlaceSet (F := F) S₀)
    (_hPic : PicTrivial) (ω : PontryaginDual C₁) (hu : NormOneCharacterUnramifiedOutside ω S)
    (χ : PontryaginDual J₁(T)) (_hχ : χ = descend(hST, ω, hu))
    (X : ℝ) (_hX : 0 < X) :
    ∀ (f : B(T)), f ∈ sLocalPWCompactTests hST (sLocalPWBox S X) →
      tsupport (sLocalHomogeneousAdelicTheta F T χ (sAdeleSchwartzFourier f)) ⊆
          {g | ((m(T) g).val : ℝ) ≤ sLocalPWCutoff S (X ^ count(S))} := by
  let U := {v : T // v.val ∉ S}
  let radius (v : V) : ℝ :=
    (v.asIdeal.absNorm : ℝ) ^ multiplicity v.asIdeal (differentIdeal ℤ (𝓞 F))
  let bound₀ : ℝ :=
    X ^ (Fintype.card (InfinitePlace F) + S.card) * ∏ v : U, radius v.val.val
  let bound := sLocalPWCutoff S (X ^ count(S))
  have hle : bound₀ ≤ bound := by
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg _hX.le _)
    obtain ⟨hD, hfin, -⟩ := sLocalAbsolutePW_globalSupport_fourier (F := F) S
    let D (v : V) : ℝ := if v ∈ S then 1 else radius v
    have hsub : (mulSupport D) ⊆ (hfin.toFinset ∪ (T \ S) : Finset V) :=
      fun v hv ↦ Finset.mem_union_left _ (hfin.mem_toFinset.mpr hv)
    change (∏ v : U, radius v.val.val) ≤ ∏ᶠ v, D v
    rw [finprod_eq_prod_of_mulSupport_subset D hsub]
    let e : U ≃ ↥(T \ S) := {
      toFun := fun v ↦ ⟨v.val.val, Finset.mem_sdiff.mpr ⟨v.val.property, v.property⟩⟩
      invFun := fun v ↦ ⟨⟨v.val, (Finset.mem_sdiff.mp v.property).1⟩, (Finset.mem_sdiff.mp v.property).2⟩ }
    calc
      _ = ∏ v : ↥(T \ S), D v := Fintype.prod_equiv e _ _ fun v ↦ by simp [D, e, v.property]
      _ ≤ _ := by
        simp only [Finset.prod_coe_sort]
        exact Finset.prod_le_prod_of_subset_of_one_le₀ Finset.subset_union_right
          (fun i _ ↦ zero_le_one.trans (hD i)) (fun i _ _ ↦ hD i)
  intro f hf
  obtain ⟨g, rfl, _, hsupp⟩ := (mem_sLocalPWCompactTests hST (sLocalPWBox S X) f).mp hf
  let φ : B(T) := sAdeleSchwartzFourier (Π(hST) g)
  have hbound_adele : ∀ y : SAdeleRing F T,
      φ (Multiplicative.ofAdd y) ≠ 0 →
        (∏ w : InfinitePlace F, ‖y.1 w‖ ^ w.mult) * ∏ v : T, ‖y.2 v‖ ≤ bound := by
    intro y hy
    obtain ⟨hyS_ne, hyU_bound⟩ := sLocalAbsolutePW_fourier_transition_support (F := F) hST g y hy
    have hyS_box : (y.1, fun w : S ↦ y.2 ⟨w.val, hST w.property⟩) ∈ sLocalPWBox S X :=
      hsupp (subset_tsupport _ hyS_ne)
    have harch : (∏ w : InfinitePlace F, ‖y.1 w‖ ^ w.mult) ≤
        X ^ Fintype.card (InfinitePlace F) := by
      calc
        _ ≤ ∏ _w : InfinitePlace F, X :=
          Finset.prod_le_prod₀ (fun w _ ↦ pow_nonneg (norm_nonneg _) _) fun w _ ↦ hyS_box.1 w
        _ = X ^ Fintype.card (InfinitePlace F) := by
          rw [Finset.prod_const, Finset.card_univ]
    have hfinS : (∏ v : {v : T // v.val ∈ S}, ‖y.2 v.val‖) ≤ X ^ S.card := by
      let eS : S ≃ {v : T // v.val ∈ S} :=
        { toFun := fun w ↦ ⟨⟨w.val, hST w.property⟩, w.property⟩
          invFun := fun v ↦ ⟨v.val.val, v.property⟩
          left_inv := fun ⟨_, _⟩ ↦ rfl
          right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
      calc
        (∏ v : {v : T // v.val ∈ S}, ‖y.2 v.val‖)
          = ∏ w : S, ‖y.2 ⟨w.val, hST w.property⟩‖ := Fintype.prod_equiv eS.symm _ _ fun _ ↦ rfl
        _ ≤ ∏ _w : S, X :=
          Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun w _ ↦ hyS_box.2 w
        _ = X ^ S.card := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe]
    have hfinU : (∏ v : U, ‖y.2 v.val‖) ≤ ∏ v : U, radius v.val.val :=
      Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun v _ ↦ hyU_bound v
    have hfin : (∏ v : T, ‖y.2 v‖) ≤ X ^ S.card * ∏ v : U, radius v.val.val := by
      rw [← Fintype.prod_subtype_mul_prod_subtype (fun v : T ↦ v.val ∈ S) (fun v : T ↦ ‖y.2 v‖)]
      exact mul_le_mul hfinS hfinU (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
        (pow_nonneg _hX.le _)
    have htot : (∏ w : InfinitePlace F, ‖y.1 w‖ ^ w.mult) * (∏ v : T, ‖y.2 v‖) ≤ bound₀ := by
      calc
        _ ≤ X ^ Fintype.card (InfinitePlace F) * (X ^ S.card * ∏ v : U, radius v.val.val) :=
          mul_le_mul harch hfin (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
            (pow_nonneg _hX.le _)
        _ = bound₀ := by
          dsimp only [bound₀]
          rw [pow_add, mul_assoc]
    exact htot.trans hle
  have hvanish : ∀ q : J(T), bound < ((m(T) q).val : ℝ) →
      sLocalHomogeneousAdelicTheta F T χ φ q = 0 := by
    intro q hq
    rw [sLocalHomogeneousAdelicTheta_apply]
    have hint : ∀ h : J₁(T), sLocalAdelicThetaOnClasses F T φ (q * h.val) * (χ h : ℂ) = 0 := by
      intro h
      have hm_eq : m(T) (q * h.val) = m(T) q := by
        rw [map_mul, MonoidHom.mem_ker.mp h.property, mul_one]
      have hq' : bound < ((m(T) (q * h.val)).val : ℝ) := hm_eq.symm ▸ hq
      obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective (q * h.val)
      have ha_theta : sLocalAdelicThetaOnClasses F T φ (QuotientGroup.mk a) = 0 := by
        rw [sLocalAdelicThetaOnClasses_mk, sLocalAdelicTheta_apply]
        have hzero : ∀ ξ : (Set.integer (T : Set V) F)ˣ,
            φ (Multiplicative.ofAdd (Units.val (sUnitEmbedding F T ξ * a))) = 0 := by
          intro ξ
          let unitAtT : (Set.integer (T : Set V) F)ˣ →* (SAdeleRing F T)ˣ :=
            sUnitEmbedding F T
          by_contra hnz
          have hle := hbound_adele (unitAtT ξ * a).val hnz
          have hnorm_unit : sIdeleNorm F T (unitAtT ξ) = 1 :=
            MonoidHom.mem_ker.mp ((sIdeleNorm_spec F T).2 ⟨ξ, rfl⟩)
          have hnorm_eq : ((sIdeleNorm F T (unitAtT ξ * a)).val : ℝ) =
              ((m(T) (q * h.val)).val : ℝ) := by
            rw [map_mul, hnorm_unit, one_mul, ← ha, sIdeleQuotientNorm_mk]
          have hmod_fn (z : (SAdeleRing F T)ˣ) : ((sIdeleNorm F T z).val : ℝ) =
              (∏ w : InfinitePlace F, ‖z.val.1 w‖ ^ w.mult) * ∏ v : T, ‖z.val.2 v‖ := by
            simp [sIdeleNorm]
          have hmod := hmod_fn (unitAtT ξ * a)
          linarith [hle, hmod, hnorm_eq, hq']
        exact (tsum_congr hzero).trans tsum_zero
      rw [← ha, ha_theta, zero_mul]
    simp only [hint]
    exact MeasureTheory.integral_zero (α := ↥J₁(T)) (G := ℂ)
  refine closure_minimal (fun q hq ↦ ?_) ?_
  · by_contra hle
    exact hq (hvanish q (lt_of_not_ge hle))
  · exact isClosed_le (NNReal.continuous_coe.comp
      (Units.continuous_val.comp (isProperMap_sIdeleQuotientNorm F T).continuous)) continuous_const

end AbsoluteLevels

/-- A dilate of a compactly supported function by a self-homeomorphism is compactly supported,
and its support stays in a set whose preimage under the homeomorphism it contains. -/
private theorem sLocalAbsolutePW_translate_support {G : Type*} [TopologicalSpace G]
    (e : G ≃ₜ G) (b : ℂ) (φ ψ : G → ℂ) (hψ : ∀ x, ψ x = b * φ (e x)) (s : Set G)
    (hs : e ⁻¹' s ⊆ s) (hc : HasCompactSupport φ) (hφ : tsupport φ ⊆ s) :
    HasCompactSupport ψ ∧ tsupport ψ ⊆ s := by
  have hsub : tsupport ψ ⊆ e ⁻¹' tsupport φ := by
    refine closure_minimal (fun x hx ↦ ?_) ((isClosed_tsupport φ).preimage e.continuous)
    refine subset_tsupport φ ?_
    intro h0
    exact hx ((hψ x).trans (by rw [h0, mul_zero]))
  have hcomp : IsCompact (e ⁻¹' tsupport φ) := e.isCompact_preimage.mpr hc
  exact ⟨hcomp.of_isClosed_subset (isClosed_tsupport ψ) hsub,
    hsub.trans ((Set.preimage_mono hφ).trans hs)⟩

/-- The S-adelic Fourier transform of a unit translate is a nonnegative multiple of the
dilate of the Fourier transform by the same unit. -/
private theorem sLocalAbsolutePW_translate_fourier {F : Type*} [Field F] [NumberField F]
    {T : Finset (HeightOneSpectrum (𝓞 F))} (u : (SAdeleRing F T)ˣ) :
    ∃ b : ℝ≥0, ∀ (f : SchwartzBruhat (Multiplicative (SAdeleRing F T))) (y : SAdeleRing F T),
      sAdeleSchwartzFourier (schwartzBruhatUnitTranslate u f) (Multiplicative.ofAdd y) =
        ((b : ℝ) : ℂ) * sAdeleSchwartzFourier f (Multiplicative.ofAdd ((u : SAdeleRing F T) * y)) := by
  let A := SAdeleRing F T
  let G := Multiplicative A
  let (w : InfinitePlace F) : MeasurableSpace w.Completion := borel _
  let (v : HeightOneSpectrum (𝓞 F)) : MeasurableSpace (v.adicCompletion F) := borel _
  let : MeasurableSpace (InfiniteAdeleRing F) :=
    inferInstanceAs (MeasurableSpace ((w : InfinitePlace F) → w.Completion))
  let : MeasurableSpace A :=
    inferInstanceAs (MeasurableSpace (InfiniteAdeleRing F × ((v : T) → v.val.adicCompletion F)))
  let μ : MeasureTheory.Measure G := sAdditiveTamagawaMeasure F T
  obtain ⟨hT₂, hLC, hBor, hHaar, hReg⟩ := sAdele_fourierMeasure (F := F) (S := T)
  let : T2Space G := hT₂
  let : LocallyCompactSpace G := hLC
  let : BorelSpace G := hBor
  let : μ.IsHaarMeasure := hHaar
  let : μ.Regular := hReg
  let d : G ≃ₜ* G :=
    { toFun := fun x ↦ Multiplicative.ofAdd ((↑u⁻¹ : A) * x.toAdd)
      invFun := fun x ↦ Multiplicative.ofAdd ((u : A) * x.toAdd)
      left_inv := fun x ↦ Multiplicative.ext (by simp [← mul_assoc])
      right_inv := fun x ↦ Multiplicative.ext (by simp [← mul_assoc])
      map_mul' := fun x y ↦ Multiplicative.ext (mul_add _ _ _)
      continuous_toFun := continuous_ofAdd.comp (continuous_const.mul continuous_toAdd)
      continuous_invFun := continuous_ofAdd.comp (continuous_const.mul continuous_toAdd) }
  let ν := μ.map d
  let : ν.IsHaarMeasure := d.isHaarMeasure_map μ
  let : ν.Regular := MeasureTheory.Measure.Regular.map d.toHomeomorph
  refine ⟨ν.haarScalarFactor μ, fun f y ↦ ?_⟩
  let k : G → ℂ := fun x ↦
    f x * star ((sAdeleStandardCharacter F T (x.toAdd * ((u : A) * y)) : Circle) : ℂ)
  have h1 : (∫ x : G, k (d.toHomeomorph.toMeasurableEquiv x) ∂μ) =
      ((ν.haarScalarFactor μ : ℝ) : ℂ) * ∫ x : G, k x ∂μ := by
    rw [← MeasureTheory.integral_map_equiv d.toHomeomorph.toMeasurableEquiv k]
    change (∫ x : G, k x ∂ν) = _
    calc
      _ = ∫ x : G, k x ∂(ν.haarScalarFactor μ • μ) :=
        congrArg (fun m : MeasureTheory.Measure G ↦ ∫ x : G, k x ∂m)
          (MeasureTheory.Measure.isMulLeftInvariant_eq_smul_of_regular ν μ)
      _ = _ := by
        rw [MeasureTheory.integral_smul_nnreal_measure]
        rfl
  refine Eq.trans ?_ h1
  change (∫ x : A, f (Multiplicative.ofAdd ((↑u⁻¹ : A) * x)) *
    star ((sAdeleStandardCharacter F T (x * y) : Circle) : ℂ) ∂(sAdditiveTamagawaMeasure F T)) =
    ∫ x : A, f (Multiplicative.ofAdd ((↑u⁻¹ : A) * x)) *
      star ((sAdeleStandardCharacter F T (((↑u⁻¹ : A) * x) * ((u : A) * y)) : Circle) : ℂ)
      ∂(sAdditiveTamagawaMeasure F T)
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  change _ * star ((sAdeleStandardCharacter F T (x * y) : Circle) : ℂ) =
    _ * star ((sAdeleStandardCharacter F T (((↑u⁻¹ : A) * x) * ((u : A) * y)) : Circle) : ℂ)
  rw [mul_mul_mul_comm, Units.inv_mul, one_mul]

/-- A level built from a Fourier region that is stable under shrinking by ideles of absolute
value at least one at the infinite places and one at the finite places is preserved by the
classes of norm at least one. The norm-one part of a class acts by a scalar, and the remaining
part is represented by a positive real at one infinite place. -/
private theorem sLocalAbsolutePW_translate_level (hST : S ⊆ T) (K : Set (SAdeleRing F S))
    (hK : ∀ a : (SAdeleRing F S)ˣ, (∀ w : InfinitePlace F, 1 ≤ ‖a.val.1 w‖) →
      (∀ v : S, ‖a.val.2 v‖ = 1) → ∀ y : SAdeleRing F S, a.val * y ∈ K → y ∈ K)
    (D : Submodule ℂ (B(T))) (hD : D = ⊤ ∨ D = Z₀(T))
    (ω : PontryaginDual J₁(T)) (g : J(T)) (hg : large(g))
    (x : Θ(T, ω)) (hx : x ∈ level(hST, K, D, ω)) :
    A(T, ω) g x ∈ level(hST, K, D, ω) := by
  classical
  let ρ := A(T, ω)
  have hρ : ∀ (a : (SAdeleRing F T)ˣ) (f : B(T)),
      ρ (QuotientGroup.mk a) (q(T, ω) f) = q(T, ω) (schwartzBruhatUnitTranslate a f) :=
    (existsUnique_sLocalHomogeneousThetaAction (F := F) (S := T) ω).exists.choose_spec.2
  refine map_mem_closure (ρ g).continuous hx ?_
  rintro _ ⟨f, ⟨hf, hfD⟩, rfl⟩
  have htest := (mem_sLocalPWCompactTests hST K f).mp hf
  obtain ⟨h, rfl, hband⟩ := htest
  let w := Classical.arbitrary (InfinitePlace F)
  let t : ℝ≥0ˣ := m(T) g
  let x₀ := (infinitePlaceRealPower F w (w.mult : ℝ)⁻¹ t).val
  have hx₀ : 1 ≤ ‖x₀‖ := by
    have hiso : ‖InfinitePlace.Completion.extensionEmbedding w x₀‖ = ‖x₀‖ :=
      (InfinitePlace.Completion.isometry_extensionEmbedding w).norm_map_of_map_zero
        (map_zero _) x₀
    rw [← hiso, infinitePlaceRealPower_apply, Complex.norm_real, Real.norm_eq_abs]
    exact (Real.one_le_rpow hg (inv_nonneg.mpr (Nat.cast_nonneg _))).trans (le_abs_self _)
  have hsS : ∃ uS : (integralAdelesOutside F S)ˣ,
      integralIdeleInsertion F S uS = singlePlaceIdeleNormSection F w t := by
    refine (mem_range_integralIdeleInsertion F S _).mpr fun v _ ↦ ⟨?_, ?_⟩
    · exact (v.adicCompletionIntegers F).one_mem
    · change ((singlePlaceIdeleNormSection F w t)⁻¹).val.2 v ∈ _
      rw [← map_inv]
      exact (v.adicCompletionIntegers F).one_mem
  obtain ⟨uS, huS⟩ := hsS
  let gS := Units.map (adeleProjection F S).toMonoidHom (integralIdeleInsertion F S uS)
  let gT := Units.map (adeleProjection F T).toMonoidHom (integralIdeleInsertion F S uS)
  have htr : Π(hST) (schwartzBruhatUnitTranslate gS h) =
      schwartzBruhatUnitTranslate gT (Π(hST) h) := testTransition_translate_eq hST uS h
  have hnorm : m(T) (QuotientGroup.mk gT) = t := by
    obtain ⟨uT, huT⟩ := insert_mem_larger hST uS
    have hspec := (sIdeleNorm_spec F T).1 uT
    have hgT : gT = Units.map ((adeleProjection F T).comp
        (integralAdelesOutside F T).subtype).toMonoidHom uT := by
      change Units.map (adeleProjection F T).toMonoidHom (integralIdeleInsertion F S uS) = _
      rw [← huT]
      rfl
    change sIdeleNorm F T gT = t
    rw [hgT, ← hspec]
    change ideleNorm F (integralIdeleInsertion F T uT) = t
    rw [huT, huS]
    exact singlePlaceIdeleNormSection_rightInverse F w t
  let g₀ : J(T) := g * (QuotientGroup.mk gT)⁻¹
  have hg₀ : g₀ ∈ (m(T)).ker := MonoidHom.mem_ker.mpr (by
    change m(T) (g * (QuotientGroup.mk gT)⁻¹) = 1
    rw [map_mul, map_inv, hnorm]
    exact mul_inv_cancel t)
  have hlift := QuotientGroup.mk_surjective g₀
  obtain ⟨v, hv⟩ := hlift
  have hgv : g = QuotientGroup.mk v * QuotientGroup.mk gT := by
    rw [hv]
    exact (inv_mul_cancel_right g _).symm
  let c : ℂ := (ω ⟨g₀, hg₀⟩ : ℂ)
  have hscal := sLocalHomogeneousTheta_unitTranslate ω ⟨g₀, hg₀⟩ v hv
    (schwartzBruhatUnitTranslate gT (Π(hST) h))
  have hq : q(T, ω) (schwartzBruhatUnitTranslate v (schwartzBruhatUnitTranslate gT (Π(hST) h))) =
      c • q(T, ω) (schwartzBruhatUnitTranslate gT (Π(hST) h)) := by
    rw [← map_smul]
    refine (Submodule.Quotient.eq _).mpr (LinearMap.mem_ker.mpr ?_)
    rw [map_sub, map_smul, hscal, sub_self]
  have key : ρ g (q(T, ω) (Π(hST) h)) =
      c • q(T, ω) (Π(hST) (schwartzBruhatUnitTranslate gS h)) := by
    rw [hgv, map_mul]
    change ρ (QuotientGroup.mk v) (ρ (QuotientGroup.mk gT) (q(T, ω) (Π(hST) h))) = _
    rw [hρ, hρ, hq, htr]
  change ρ g (q(T, ω) (Π(hST) h)) ∈ ((sLocalPWCompactTests hST K ⊓ D).map (q(T, ω)))
  rw [key]
  refine Submodule.smul_mem _ _ (Submodule.mem_map_of_mem
    ⟨(mem_sLocalPWCompactTests hST K _).mpr ⟨_, rfl, ?_⟩, ?_⟩)
  · obtain ⟨b, hb⟩ := sLocalAbsolutePW_translate_fourier gS
    let e : Multiplicative (SAdeleRing F S) ≃ₜ Multiplicative (SAdeleRing F S) :=
      { toFun := fun y ↦ Multiplicative.ofAdd ((gS : SAdeleRing F S) * y.toAdd)
        invFun := fun y ↦ Multiplicative.ofAdd ((↑gS⁻¹ : SAdeleRing F S) * y.toAdd)
        left_inv := fun y ↦ Multiplicative.ext (by simp [← mul_assoc])
        right_inv := fun y ↦ Multiplicative.ext (by simp [← mul_assoc])
        continuous_toFun := continuous_ofAdd.comp (continuous_const.mul continuous_toAdd)
        continuous_invFun := continuous_ofAdd.comp (continuous_const.mul continuous_toAdd) }
    refine sLocalAbsolutePW_translate_support e ((b : ℝ) : ℂ) (sAdeleSchwartzFourier h).val
      (sAdeleSchwartzFourier (schwartzBruhatUnitTranslate gS h)).val (fun y ↦ hb h y.toAdd)
      (Multiplicative.toAdd ⁻¹' K) ?_ hband.1 hband.2
    intro y hy
    refine hK gS (fun w' ↦ ?_) (fun v' ↦ ?_) y.toAdd hy
    · have h1 : (gS : SAdeleRing F S).1 w' = Pi.mulSingle w x₀ w' :=
        congrArg (fun z : IdeleGroup (𝓞 F) F ↦ z.val.1 w') huS
      rw [h1]
      by_cases hw : w' = w
      · subst hw
        rw [Pi.mulSingle_eq_same]
        exact hx₀
      · rw [Pi.mulSingle_eq_of_ne hw, norm_one]
    · have h2 : (gS : SAdeleRing F S).2 v' = 1 :=
        congrArg (fun z : IdeleGroup (𝓞 F) F ↦ z.val.2 v'.val) huS
      rw [h2, norm_one]
  · rcases hD with rfl | rfl
    · trivial
    · rw [htr]
      obtain ⟨h0, h1⟩ := (mem_sAdelePolarSubspace _).mp hfD
      obtain ⟨b, hb⟩ := sLocalAbsolutePW_translate_fourier gT
      refine (mem_sAdelePolarSubspace _).mpr ⟨?_, ?_⟩
      · refine (schwartzBruhatUnitTranslate_apply gT _ 0).trans ?_
        rw [mul_zero]
        exact h0
      · rw [hb, mul_zero, h1, mul_zero]

/-- Paper: Proposition 8.4.1.2(4), p. 465.
Left translation by an idele class of norm at least one preserves the absolute levels,
with or without the zero-moment constraint.
Deviation: Stated directly for the local norm-one character and the inclusion of stages.
The preservation uses no class-number assumption. -/
theorem sLocalAbsolutePW_translate (hST : S ⊆ T) {X : ℝ} (_hX : 0 < X)
    (D : Submodule ℂ (B(T))) (_hD : D = ⊤ ∨ D = Z₀(T))
    (ω : PontryaginDual J₁(T)) (g : J(T)) (_hg : large(g))
    (x : Θ(T, ω)) (_hx : x ∈ sLocalAbsolutePW hST X D ω) :
    A(T, ω) g x ∈ sLocalAbsolutePW hST X D ω := by
  refine sLocalAbsolutePW_translate_level hST (sLocalPWBox S X) ?_ D _hD ω g _hg x _hx
  intro a ha1 ha2 y hy
  refine ⟨fun w ↦ le_trans ?_ (hy.1 w), fun v ↦ le_trans ?_ (hy.2 v)⟩
  · refine pow_le_pow_left₀ (norm_nonneg _) ?_ _
    change ‖y.1 w‖ ≤ ‖a.val.1 w * y.1 w‖
    rw [norm_mul]
    exact le_mul_of_one_le_left (norm_nonneg _) (ha1 w)
  · change ‖y.2 v‖ ≤ ‖a.val.2 v * y.2 v‖
    rw [norm_mul, ha2 v, one_mul]

section

private theorem sLocalPWBox_mem_nhds_zero (S : Finset V) {X : ℝ} (hX : 0 < X) :
    sLocalPWBox S X ∈ 𝓝 0 := by
  have harch (w : InfinitePlace F) :
      ∀ᶠ x : SAdeleRing F S in 𝓝 0, ‖x.1 w‖ ^ w.mult < X := by
    have hc : Continuous (fun x : SAdeleRing F S ↦ ‖x.1 w‖ ^ w.mult) :=
      ((continuous_apply w).comp continuous_fst).norm.pow w.mult
    apply hc.continuousAt.eventually_lt continuousAt_const
    change ‖(0 : w.Completion)‖ ^ w.mult < X
    rwa [norm_zero, zero_pow w.mult_ne_zero]
  have hfin (v : S) : ∀ᶠ x : SAdeleRing F S in 𝓝 0, ‖x.2 v‖ < X := by
    have hc : Continuous (fun x : SAdeleRing F S ↦ ‖x.2 v‖) :=
      ((continuous_apply v).comp continuous_snd).norm
    apply hc.continuousAt.eventually_lt continuousAt_const
    change ‖(0 : v.val.adicCompletion F)‖ < X
    simpa only [norm_zero] using hX
  exact ((eventually_all.mpr harch).and (eventually_all.mpr hfin)).mono fun _ hx ↦
    ⟨fun w ↦ (hx.1 w).le, fun v ↦ (hx.2 v).le⟩

private theorem sLocalPW_moments_continuous (T : Finset V) :
    Continuous (((sAdelePolarValues_isLinear (F := F) (S := T)).mk' _) :
      B(T) →ₗ[ℂ] ℂ × ℂ) := by
  obtain ⟨L, hL⟩ := sLocal_fourier_continuousLinear (F := F) (S := T)
  have he := continuous_sAdeleSchwartz_eval (0 : SAdeleRing F T)
  exact he.prodMk ((he.comp L.continuous).congr fun f ↦ congrArg
    (fun g : B(T) ↦ g (Multiplicative.ofAdd 0)) (hL f))

private theorem sLocalPW_closure_moment_codim {E : Type*} [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℂ E]
    (A : Submodule ℂ E) (M : E →L[ℂ] ℂ × ℂ) (a b : E)
    (ha : a ∈ A) (hb : b ∈ A) (hMa : M a = (1, 0)) (hMb : M b = (0, 1)) :
    (A ⊓ M.ker).topologicalClosure ≤ A.topologicalClosure ∧
      Module.finrank ℂ (A.topologicalClosure ⧸
        (A ⊓ M.ker).topologicalClosure.comap A.topologicalClosure.subtype) = 2 := by
  let C := A.topologicalClosure
  let C₀ := (A ⊓ M.ker).topologicalClosure
  have hle : C₀ ≤ C := Submodule.topologicalClosure_mono inf_le_left
  let N := M.toLinearMap.comp C.subtype
  let r (x : E) := x - (M x).1 • a - (M x).2 • b
  have hr : Continuous r :=
    (continuous_id.sub ((continuous_fst.comp M.continuous).smul continuous_const)).sub
      ((continuous_snd.comp M.continuous).smul continuous_const)
  have hrA (x : E) (hx : x ∈ A) : r x ∈ A ⊓ M.ker := by
    refine ⟨A.sub_mem (A.sub_mem hx (A.smul_mem _ ha)) (A.smul_mem _ hb),
      LinearMap.mem_ker.mpr ?_⟩
    change M (x - (M x).1 • a - (M x).2 • b) = 0
    rw [map_sub, map_sub, map_smul, map_smul, hMa, hMb]
    ext <;> simp
  have hker : C₀.comap C.subtype = N.ker := by
    ext x
    change x.val ∈ C₀ ↔ M x.val = 0
    constructor
    · intro hx
      exact (Submodule.topologicalClosure_minimal (A ⊓ M.ker) inf_le_right M.isClosed_ker hx :
        x.val ∈ M.ker)
    · intro hx
      have he : r x.val = x.val := by simp [r, hx]
      rw [← he]
      exact map_mem_closure hr x.property (fun y hy ↦ hrA y hy)
  have hsurj : Surjective N := by
    intro z
    refine ⟨⟨z.1 • a + z.2 • b, Submodule.le_topologicalClosure A
      (A.add_mem (A.smul_mem _ ha) (A.smul_mem _ hb))⟩, ?_⟩
    change M (z.1 • a + z.2 • b) = z
    rw [map_add, map_smul, map_smul, hMa, hMb]
    ext <;> simp
  refine ⟨hle, ?_⟩
  change Module.finrank ℂ (C ⧸ C₀.comap C.subtype) = 2
  rw [hker, (N.quotKerEquivOfSurjective hsurj).finrank_eq]
  simp [Module.finrank_prod]

private theorem sLocalPW_quotient_closure_moment_codim {E : Type*} [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℂ E]
    (B K : Submodule ℂ E) (L : E →L[ℂ] ℂ × ℂ) (hK : K ≤ L.ker)
    (a b : E) (ha : a ∈ B) (hb : b ∈ B) (haL : L a = (1, 0)) (hbL : L b = (0, 1)) :
    let E := ((B ⊓ ⊤).map K.mkQ).topologicalClosure
    let E₀ := ((B ⊓ L.ker).map K.mkQ).topologicalClosure
    E₀ ≤ E ∧ Module.finrank ℂ (E ⧸ E₀.comap E.subtype) = 2 := by
  let M := K.liftQL L hK
  let A := (B ⊓ ⊤).map K.mkQ
  have he : (B ⊓ L.ker).map K.mkQ = A ⊓ M.ker := by
    ext y
    constructor
    · rintro ⟨f, ⟨hf, hf₀⟩, rfl⟩
      exact ⟨⟨f, ⟨hf, Submodule.mem_top⟩, rfl⟩, hf₀⟩
    · rintro ⟨⟨f, hf, rfl⟩, hf₀⟩
      exact ⟨f, ⟨hf.1, hf₀⟩, rfl⟩
  change let E₀ := ((B ⊓ L.ker).map K.mkQ).topologicalClosure
    E₀ ≤ A.topologicalClosure ∧
      Module.finrank ℂ (A.topologicalClosure ⧸ E₀.comap A.topologicalClosure.subtype) = 2
  exact he.symm ▸ sLocalPW_closure_moment_codim A M (K.mkQ a) (K.mkQ b)
    (Submodule.mem_map_of_mem ⟨ha, Submodule.mem_top⟩)
    (Submodule.mem_map_of_mem ⟨hb, Submodule.mem_top⟩) haL hbL

end

open Classical in
/-- Paper: Discussion following Proposition 8.4.1.2, p. 470. At trivial compact
type the closed zero-moment level has codimension two in the full absolute level. -/
theorem sLocalAbsolutePW_zeroMoment_codim {S₀ : Finset V} (hST : S ⊆ T)
    (_hT : T = S ∪ S₀) (_hdis : Disjoint S S₀) (_hsat : IsSaturatedPlaceSet (F := F) S₀)
    (_hPic : PicTrivial) (X : ℝ) (_hX : 0 < X) :
    let E := sLocalAbsolutePW hST X ⊤ 1
    let E₀ := sLocalAbsolutePW hST X (Z₀(T)) 1
    E₀ ≤ E ∧ Module.finrank ℂ (E ⧸ E₀.comap E.subtype) = 2 := by
  let B := sLocalPWCompactTests hST (sLocalPWBox S X)
  let θ := sLocalHomogeneousAdelicTheta F T 1
  let L : B(T) →L[ℂ] ℂ × ℂ :=
    ⟨(sAdelePolarValues_isLinear (F := F) (S := T)).mk' _, sLocalPW_moments_continuous T⟩
  have hB : sLocalPWBox S X ∈ 𝓝 0 := sLocalPWBox_mem_nhds_zero S _hX
  have hex₁ := sLocalPWCompactTests_moments_surjective (F := F) (S := S) (T := T)
    hST (sLocalPWBox S X) hB 1 0
  have hex₂ := sLocalPWCompactTests_moments_surjective (F := F) (S := S) (T := T)
    hST (sLocalPWBox S X) hB 0 1
  with_reducible refine hex₁.elim fun a ha ↦ hex₂.elim fun b hb ↦ ?_
  have haL : L a = (1, 0) := Prod.ext ha.2.1 ha.2.2
  have hbL : L b = (0, 1) := Prod.ext hb.2.1 hb.2.2
  have hL : θ.ker ≤ L.ker := sLocalAbsolutePW_trivial_kernel_polar
  exact sLocalPW_quotient_closure_moment_codim B θ.ker L hL a b ha.1 hb.1 haL hbL

open Classical in
/-- Paper: Discussion following Proposition 8.4.1.2, p. 470. At nontrivial compact
type the two closed absolute levels agree at each positive cutoff. -/
theorem sLocalAbsolutePW_zeroMoment_eq {S₀ : Finset V} (hST : S ⊆ T)
    (_hT : T = S ∪ S₀) (_hdis : Disjoint S S₀) (_hsat : IsSaturatedPlaceSet (F := F) S₀)
    (_hPic : PicTrivial) (ω : PontryaginDual C₁) (hu : NormOneCharacterUnramifiedOutside ω S)
    (χ : PontryaginDual J₁(T)) (_hχ : χ = descend(hST, ω, hu)) (_hne : χ ≠ 1)
    (X : ℝ) (_hX : 0 < X) :
    sLocalAbsolutePW hST X (Z₀(T)) χ = sLocalAbsolutePW hST X ⊤ χ := by
  let K := sLocalPWBox S X
  let C := sLocalPWCompactTests hST K
  let θ := sLocalHomogeneousAdelicTheta F T χ
  let θ₁ := sLocalHomogeneousAdelicTheta F T (1 : PontryaginDual J₁(T))
  let M : B(T) →ₗ[ℂ] ℂ × ℂ := (sAdelePolarValues_isLinear (F := F) (S := T)).mk' _
  have hω : ω ≠ 1 := by
    intro hw
    subst ω
    apply _hne
    rw [_hχ]
    exact ((normOneCharacterUnramifiedOutside_iff (F := F) (S := T) 1).mp (hu.mono hST)).unique
      (sLocalNormOneCharacter_apply 1 (hu.mono hST)) (fun _ _ _ _ _ ↦ rfl)
  obtain ⟨x, hx⟩ : ∃ x : C₁, (ω x : ℂ) ≠ 1 :=
    not_forall.mp fun h ↦ hω (PontryaginDual.ext fun x ↦ Subtype.ext (h x))
  obtain ⟨u, huS⟩ := sLocalPW_picTrivial_integral_representative S _hPic x.val
  obtain ⟨v, hv⟩ := insert_mem_larger hST u
  let gS := Units.map (adeleProjection F S).toMonoidHom (integralIdeleInsertion F S u)
  let gT := Units.map (adeleProjection F T).toMonoidHom (integralIdeleInsertion F T v)
  have hxT : x.val = QuotientGroup.mk (integralIdeleInsertion F T v) := by rwa [hv]
  let z : J₁(T) := ⟨QuotientGroup.mk gT, by
    have he := (sIdeleNorm_spec F T).1 v
    change ideleNorm F (integralIdeleInsertion F T v) = sIdeleNorm F T gT at he
    exact he.symm.trans (congrArg (ideleClassNorm F) hxT.symm |>.trans x.property)⟩
  let a : ℂ := ω x
  have ha : 1 - a ≠ 0 := sub_ne_zero.mpr hx.symm
  have hχ : (χ z : ℂ) = a := by
    rw [_hχ]
    exact congrArg Subtype.val (sLocalNormOneCharacter_apply ω (hu.mono hST) v x z hxT rfl)
  let U : Set (SAdeleRing F S) := K ∩ (fun y ↦ (↑gS⁻¹ : SAdeleRing F S) * y) ⁻¹' K
  have hK := sLocalPWBox_mem_nhds_zero S _hX
  have hc : Continuous (fun y : SAdeleRing F S ↦ (↑gS⁻¹ : SAdeleRing F S) * y) :=
    continuous_const.mul continuous_id
  have hnear := hc.tendsto' 0 0 (mul_zero (↑gS⁻¹ : SAdeleRing F S))
  have hU : U ∈ 𝓝 0 := inter_mem hK (hnear hK)
  have hUc : sLocalPWCompactTests hST U ≤ C := by
    intro f hf
    obtain ⟨b, rfl, hcomp, hband⟩ := (mem_sLocalPWCompactTests hST U f).mp hf
    exact (mem_sLocalPWCompactTests hST K _).mpr ⟨b, rfl, hcomp, fun x hx ↦ (hband hx).1⟩
  have htranslate (b : B(T)) (hb : b ∈ sLocalPWCompactTests hST U) :
      schwartzBruhatUnitTranslate gT b ∈ C := by
    obtain ⟨g, rfl, hcomp, hband⟩ := (mem_sLocalPWCompactTests hST U b).mp hb
    have htr : Π(hST) (schwartzBruhatUnitTranslate gS g) =
        schwartzBruhatUnitTranslate gT (Π(hST) g) := by
      change _ = schwartzBruhatUnitTranslate
        (Units.map (adeleProjection F T).toMonoidHom (integralIdeleInsertion F T v)) (Π(hST) g)
      rw [hv]
      exact testTransition_translate_eq hST u g
    rw [← htr]
    obtain ⟨d, hd⟩ := sLocalAbsolutePW_translate_fourier gS
    let e : Multiplicative (SAdeleRing F S) ≃ₜ Multiplicative (SAdeleRing F S) :=
      { toFun := fun y ↦ Multiplicative.ofAdd ((↑gS : SAdeleRing F S) * y.toAdd)
        invFun := fun y ↦ Multiplicative.ofAdd ((↑gS⁻¹ : SAdeleRing F S) * y.toAdd)
        left_inv := fun y ↦ Multiplicative.ext (by simp [← mul_assoc])
        right_inv := fun y ↦ Multiplicative.ext (by simp [← mul_assoc])
        continuous_toFun := continuous_ofAdd.comp (continuous_const.mul continuous_toAdd)
        continuous_invFun := continuous_ofAdd.comp (continuous_const.mul continuous_toAdd) }
    let φ := (sAdeleSchwartzFourier g).val
    let ψ := (sAdeleSchwartzFourier (schwartzBruhatUnitTranslate gS g)).val
    have hs : tsupport ψ ⊆ e ⁻¹' tsupport φ := by
      refine closure_minimal (fun y hy ↦ subset_tsupport φ ?_) ((isClosed_tsupport φ).preimage e.continuous)
      intro h
      exact hy ((hd g y.toAdd).trans (by change ((d : ℝ) : ℂ) * φ (e y) = 0; rw [h, mul_zero]))
    refine (mem_sLocalPWCompactTests hST K _).mpr ⟨_, rfl,
      (e.isCompact_preimage.mpr hcomp).of_isClosed_subset (isClosed_tsupport ψ) hs, ?_⟩
    intro y hy
    have hh := (hband (hs hy)).2
    change (↑gS⁻¹ : SAdeleRing F S) * ((↑gS : SAdeleRing F S) * y.toAdd) ∈ K at hh
    change y.toAdd ∈ K
    simpa only [← mul_assoc, Units.inv_mul, one_mul] using hh
  apply le_antisymm
    (Submodule.topologicalClosure_mono (Submodule.map_mono (inf_le_inf le_rfl le_top)))
  apply Submodule.topologicalClosure_mono
  rintro _ ⟨f, hf, rfl⟩
  obtain ⟨b, hb, hb₁, hb₂⟩ := sLocalPWCompactTests_moments_surjective hST U hU
    ((M f).1 / (1 - a)) ((M f).2 / (1 - a))
  let t := schwartzBruhatUnitTranslate gT b
  have ht : t ∈ C := htranslate b hb
  let k := t - a • b
  have hk : k ∈ C := C.sub_mem ht (C.smul_mem _ (hUc hb))
  have htθ : θ t = a • θ b :=
    (sLocalHomogeneousTheta_unitTranslate χ z gT rfl b).trans (congrArg (· • θ b) hχ)
  have hktheta : k ∈ θ.ker := LinearMap.mem_ker.mpr (by
    change θ (t - a • b) = 0
    rw [map_sub, map_smul, htθ, sub_self])
  have htriv : θ₁ t = θ₁ b := by
    simpa only [PontryaginDual.one_apply, Circle.coe_one, one_smul] using
      sLocalHomogeneousTheta_unitTranslate (1 : PontryaginDual J₁(T)) z gT rfl b
  have hm : M t = M b := by
    apply sub_eq_zero.mp
    rw [← map_sub]
    exact sLocalAbsolutePW_trivial_kernel_polar (t - b) (LinearMap.mem_ker.mpr (by
      rw [map_sub, htriv, sub_self]))
  have hMk : M k = M f := by
    change M (t - a • b) = M f
    have he : (1 - a) • M b = M b - a • M b := by rw [sub_smul, one_smul]
    rw [map_sub, map_smul, hm, ← he]
    apply Prod.ext
    · change (1 - a) * b (Multiplicative.ofAdd 0) = (M f).1
      rw [hb₁, mul_div_cancel₀ _ ha]
    · change (1 - a) * sAdeleSchwartzFourier b (Multiplicative.ofAdd 0) = (M f).2
      rw [hb₂, mul_div_cancel₀ _ ha]
  refine ⟨f - k, ⟨C.sub_mem hf.1 hk, ?_⟩, ?_⟩
  · change M (f - k) = 0
    rw [map_sub, hMk, sub_self]
  · change θ.ker.mkQ (f - k) = θ.ker.mkQ f
    rw [map_sub, show θ.ker.mkQ k = 0 from (Submodule.Quotient.mk_eq_zero θ.ker).mpr hktheta, sub_zero]

/-- Paper: Definition 8.4.2.1(1), p. 470.
The invariant Fourier region bounds the product of the normalized local absolute values,
including at tuples having a zero coordinate. -/
def sLocalPWProductRegion (S : Finset V) (Y : ℝ) : Set (SAdeleRing F S) :=
  {x | (∏ w : InfinitePlace F, ‖x.1 w‖ ^ w.mult) * (∏ v : S, ‖x.2 v‖) ≤ Y}

/-- Paper: Definition 8.4.2.1(1), p. 470.
On invertible adeles the product bound is the S-idelic norm bound. -/
theorem mem_sLocalPWProductRegion_units (Y : ℝ) (u : (SAdeleRing F S)ˣ) :
    u.val ∈ sLocalPWProductRegion S Y ↔ ((sIdeleNorm F S u).val : ℝ) ≤ Y := by
  simp [sLocalPWProductRegion, sIdeleNorm, Units.coe_prod]

/-- Paper: Definition 8.4.2.1(2), p. 470.
The invariant PW level is the closure of the theta image of tests with compact Fourier
support in the product region, optionally subject to the zero-moment constraint. -/
def sLocalInvariantPW (hST : S ⊆ T) (Y : ℝ) (D : Submodule ℂ (B(T)))
    (ω : PontryaginDual J₁(T)) : Submodule ℂ (Θ(T, ω)) :=
  level(hST, sLocalPWProductRegion S Y, D, ω)

/-- Paper: Definition 8.4.2.1(2), p. 470.
An inserted test with compact Fourier support in the product region and satisfying the
chosen test constraint represents an element of the invariant level. -/
theorem sLocalInvariantPW_mk_mem (hST : S ⊆ T) (Y : ℝ) (D : Submodule ℂ (B(T)))
    (ω : PontryaginDual J₁(T)) (f : B(S)) (_hf : inBand(sLocalPWProductRegion S Y, f))
    (_hD : Π(hST) f ∈ D) : q(T, ω) (Π(hST) f) ∈ sLocalInvariantPW hST Y D ω :=
  Submodule.le_topologicalClosure _
    (Submodule.mem_map_of_mem ⟨Submodule.mem_map_of_mem (Submodule.subset_span _hf), _hD⟩)

section

open scoped Classical TensorProduct in
private theorem sLocalPW_pure_compact_cutoffs
    (J : SchwartzMap (mixedEmbedding.mixedSpace F) ℂ ≃L[ℂ]
      SchwartzBruhat (Multiplicative (InfiniteAdeleRing F)))
    (hJ : ∀ f x, J f (Multiplicative.ofAdd x) = f (InfiniteAdeleRing.ringEquiv_mixedSpace F x))
    (e : InductiveTensor (SchwartzBruhat (Multiplicative (InfiniteAdeleRing F)))
      (FinestLocallyConvex (⨂[ℂ] w : S, SchwartzBruhat (Multiplicative (w.val.adicCompletion F))))
      ≃L[ℂ] B(S))
    (he : ∀ (a : SchwartzBruhat (Multiplicative (InfiniteAdeleRing F)))
      (g : ∀ w : S, SchwartzBruhat (Multiplicative (w.val.adicCompletion F)))
      (x : SAdeleRing F S),
      e (a ⊗ₜ[ℂ] (⨂ₜ[ℂ] w, g w)) (Multiplicative.ofAdd x) =
        a (Multiplicative.ofAdd x.1) * ∏ w : S, g w (Multiplicative.ofAdd (x.2 w)))
    (b : ContDiffBump (0 : mixedEmbedding.mixedSpace F))
    (c : SchwartzMap (mixedEmbedding.mixedSpace F) ℂ)
    (g : ∀ w : S, SchwartzBruhat (Multiplicative (w.val.adicCompletion F))) :
    let f := e (J c ⊗ₜ[ℂ] (⨂ₜ[ℂ] w, g w))
    ∃ u : ℝ → B(S), (∀ ε ≠ 0, HasCompactSupport (u ε).val) ∧
      (∀ ε (x : SAdeleRing F S), u ε (Multiplicative.ofAdd x) =
        b (ε • InfiniteAdeleRing.ringEquiv_mixedSpace F x.1) • f (Multiplicative.ofAdd x)) ∧
      Tendsto u (𝓝 0) (𝓝 f) := by
  let M := mixedEmbedding.mixedSpace F
  let A := SchwartzBruhat (Multiplicative (InfiniteAdeleRing F))
  let FinPart := FinestLocallyConvex (⨂[ℂ] w : S,
    SchwartzBruhat (Multiplicative (w.val.adicCompletion F)))
  let w (ε : ℝ) := SchwartzMap.smulLeftCLM ℂ (fun x : M ↦ b (ε • x)) c
  have htemperate (ε : ℝ) : (fun x : M ↦ b (ε • x)).HasTemperateGrowth := by
    by_cases hε : ε = 0
    · subst ε
      simpa only [zero_smul] using (Function.HasTemperateGrowth.const (b (0 : M)))
    · exact (b.hasCompactSupport.comp_smul hε).hasTemperateGrowth
        (b.contDiff.comp (contDiff_const_smul _))
  have hw (ε : ℝ) (x : M) : w ε x = b (ε • x) • c x :=
    SchwartzMap.smulLeftCLM_apply_apply (htemperate ε) c x
  let t : FinPart := ⨂ₜ[ℂ] j, g j
  let L := fun q : SchwartzMap M ℂ ↦ e (J q ⊗ₜ[ℂ] t)
  have hL : Continuous L :=
    e.continuous.comp ((sAdeleSchwartz_continuous_tmul_fixed (A := A) t).comp J.continuous)
  refine ⟨L ∘ w, ?_, ?_, hL.continuousAt.tendsto.comp
    (SchwartzMap.tendsto_smulLeftCLM_comp_smul b.contDiff b.hasCompactSupport b.eventuallyEq_one c)⟩
  · intro ε hε
    let a (x : InfiniteAdeleRing F) := w ε (InfiniteAdeleRing.ringEquiv_mixedSpace F x)
    have hac : HasCompactSupport (w ε : M → ℂ) := by
      have hfun : (w ε : M → ℂ) = (fun x : M ↦ b (ε • x)) • (c : M → ℂ) := funext (hw ε)
      rw [hfun]
      exact (b.hasCompactSupport.comp_smul hε).smul_right
    have ha : HasCompactSupport a := hac.comp_homeomorph (infiniteAdeleHomeomorphMixedSpace F)
    exact sAdeleSchwartz_compact_support_product (L (w ε)) a g ha fun x ↦
      (he (J (w ε)) g x).trans (congrArg (· * ∏ j, g j (Multiplicative.ofAdd (x.2 j))) (hJ _ _))
  · intro ε x
    let y := InfiniteAdeleRing.ringEquiv_mixedSpace F x.1
    let P := ∏ j, g j (Multiplicative.ofAdd (x.2 j))
    have heval (q : SchwartzMap M ℂ) : L q (Multiplicative.ofAdd x) = q y * P :=
      (he (J q) g x).trans (congrArg (fun z : ℂ ↦ z * P) (hJ q x.1))
    exact (heval (w ε)).trans ((congrArg (fun z : ℂ ↦ z * P) (hw ε y)).trans
      ((smul_mul_assoc (b (ε • y)) (c y) P).trans
        (congrArg (fun z : ℂ ↦ b (ε • y) • z) (heval c).symm)))

open scoped TensorProduct in
private theorem sLocalPW_compact_support_cutoffs (f : B(S)) :
    ∃ u : ℝ → B(S), (∀ ε ≠ 0, HasCompactSupport (u ε).val) ∧
      (∀ ε, tsupport (u ε).val ⊆ tsupport f.val) ∧ Tendsto u (𝓝 0) (𝓝 f) := by
  classical
  let M := mixedEmbedding.mixedSpace F
  let b : ContDiffBump (0 : M) := ⟨1, 2, one_pos, one_lt_two⟩
  let K (ε : ℝ) (x : SAdeleRing F S) : ℝ :=
    b (ε • InfiniteAdeleRing.ringEquiv_mixedSpace F x.1)
  let D : Submodule ℂ (B(S)) :=
    { carrier := {g | ∃ u : ℝ → B(S), (∀ ε ≠ 0, HasCompactSupport (u ε).val) ∧
        (∀ ε x, u ε (Multiplicative.ofAdd x) = K ε x • g (Multiplicative.ofAdd x)) ∧
        Tendsto u (𝓝 0) (𝓝 g)}
      zero_mem' := ⟨fun _ ↦ 0, fun _ _ ↦ HasCompactSupport.zero, fun _ _ ↦ (smul_zero _).symm,
        tendsto_const_nhds⟩
      add_mem' := by
        rintro g h ⟨u, huc, hu, hut⟩ ⟨v, hvc, hv, hvt⟩
        refine ⟨fun ε ↦ u ε + v ε, fun ε hε ↦ (huc ε hε).add (hvc ε hε), ?_, hut.add hvt⟩
        intro ε x
        change u ε (Multiplicative.ofAdd x) + v ε (Multiplicative.ofAdd x) =
          K ε x • (g (Multiplicative.ofAdd x) + h (Multiplicative.ofAdd x))
        rw [hu, hv, smul_add]
      smul_mem' := by
        rintro c g ⟨u, huc, hu, hut⟩
        refine ⟨fun ε ↦ c • u ε, fun ε hε ↦ (huc ε hε).smul_left (f := fun _ ↦ c),
          ?_, hut.const_smul c⟩
        intro ε x
        change c • u ε (Multiplicative.ofAdd x) = K ε x • (c • g (Multiplicative.ofAdd x))
        rw [hu, smul_comm] }
  let A := SchwartzBruhat (Multiplicative (InfiniteAdeleRing F))
  let B (w : S) := SchwartzBruhat (Multiplicative (w.val.adicCompletion F))
  let FinPart := FinestLocallyConvex (⨂[ℂ] w, B w)
  obtain ⟨J, hJ⟩ := archimedeanSchwartzBruhat_equiv (F := F)
  obtain ⟨e, he⟩ := sAdeleSchwartz_inductiveTensor_equiv F S
  have hpure (a : A) (g : ∀ w, B w) :
      e (a ⊗ₜ[ℂ] (show FinPart from (⨂ₜ[ℂ] w, g w))) ∈ D := by
    have hex : ∃ c : SchwartzMap M ℂ, J c = a := J.surjective a
    with_reducible refine hex.elim fun c hc ↦ ?_
    rw [← hc]
    exact sLocalPW_pure_compact_cutoffs J hJ e he b c g
  have hgen (a : A) (v : FinPart) : e (a ⊗ₜ[ℂ] v) ∈ D := by
    let L : FinPart →ₗ[ℂ] B(S) := e.toLinearMap.comp (TensorProduct.mk ℂ A FinPart a)
    change L v ∈ D
    refine PiTensorProduct.induction_on (motive := fun v : ⨂[ℂ] w, B w ↦ L v ∈ D) v ?_ ?_
    · intro r g
      change L (r • (show FinPart from (⨂ₜ[ℂ] w, g w))) ∈ D
      rw [map_smul]
      exact D.smul_mem r (hpure a g)
    · intro x y hx hy
      exact (D.comap L).add_mem hx hy
  have hf : f ∈ D := by
    have hex := e.surjective f
    with_reducible refine hex.elim fun z hz ↦ ?_
    rw [← hz]
    exact TensorProduct.inductionOn (motive := fun z ↦ e z ∈ D) z hgen
      (fun _ _ hx hy ↦ (D.comap e.toLinearMap).add_mem hx hy)
  have hex : ∃ u : ℝ → B(S), (∀ ε ≠ 0, HasCompactSupport (u ε).val) ∧
      (∀ ε x, u ε (Multiplicative.ofAdd x) = K ε x • f (Multiplicative.ofAdd x)) ∧
      Tendsto u (𝓝 0) (𝓝 f) := hf
  with_reducible refine hex.elim fun u hu ↦ ?_
  obtain ⟨huc, hu, ht⟩ := hu
  refine ⟨u, huc, fun ε ↦ closure_mono ?_, ht⟩
  intro x hx h
  have h0 : f (Multiplicative.ofAdd x.toAdd) = 0 := h
  exact hx ((hu ε x.toAdd).trans
    ((congrArg (fun z : ℂ ↦ K ε x.toAdd • z) h0).trans (smul_zero _)))

end

/-- Paper: Definition 8.4.2.1(2), p. 470. Closing the image of all product-band
tests gives the same level as closing the compact generators, for either moment constraint. -/
theorem sLocalInvariantPW_eq_closure (hST : S ⊆ T) (Y : ℝ) (_hY : 0 < Y)
    (D : Submodule ℂ (B(T))) (_hD : D = ⊤ ∨ D = Z₀(T)) (χ : PontryaginDual J₁(T)) :
    sLocalInvariantPW hST Y D χ =
      ((sLocalPWTests hST (sLocalPWProductRegion S Y) ⊓ D).map (q(T, χ))).topologicalClosure := by
  let K := sLocalPWProductRegion S Y
  let θ := sLocalHomogeneousAdelicTheta F T χ
  let C := sLocalPWCompactTests hST K
  let U := sLocalPWTests hST K
  have hCU : C ≤ U := by
    intro f hf
    obtain ⟨g, hgf, _, hh⟩ := (mem_sLocalPWCompactTests hST K f).mp hf
    exact (mem_sLocalPWTests hST K f).mpr ⟨g, hgf, hh⟩
  change ((C ⊓ D).map θ.ker.mkQ).topologicalClosure = ((U ⊓ D).map θ.ker.mkQ).topologicalClosure
  apply le_antisymm (Submodule.topologicalClosure_mono (Submodule.map_mono (inf_le_inf hCU le_rfl)))
  refine Submodule.topologicalClosure_minimal _ ?_ (Submodule.isClosed_topologicalClosure _)
  rintro _ ⟨f, ⟨hf, hfD⟩, rfl⟩
  obtain ⟨g, rfl, hg⟩ := (mem_sLocalPWTests hST K f).mp hf
  obtain ⟨L, hL⟩ := sLocal_fourier_continuousLinear (F := F) (S := S)
  let L' := L.comp (L.comp L)
  have hL' (x : B(S)) : L' x = sAdeleSchwartzFourier (sAdeleSchwartzFourier (sAdeleSchwartzFourier x)) := by
    change L (L (L x)) = _
    rw [hL, hL, hL]
  obtain ⟨u, huc, hus, hut⟩ := sLocalPW_compact_support_cutoffs (sAdeleSchwartzFourier g)
  let v (ε : ℝ) := Π(hST) (L' (u ε))
  have hva (ε : ℝ) (hε : ε ≠ 0) : v ε ∈ C := by
    apply (mem_sLocalPWCompactTests hST K _).mpr
    refine ⟨L' (u ε), rfl, ?_⟩
    rw [hL', sLocalAbsolutePW_fourier_inv]
    exact ⟨huc ε hε, (hus ε).trans hg⟩
  have hv : Tendsto v (𝓝[≠] (0 : ℝ)) (𝓝 (Π(hST) g)) := by
    have hP := (sAdeleSchwartzTransition_isEmbedding F hST).continuous
    have he : L' (sAdeleSchwartzFourier g) = g := by rw [hL', sLocalAbsolutePW_fourier_inv]
    change Tendsto (Π(hST) ∘ L' ∘ u) _ _
    simpa only [he] using
      (hP.continuousAt.tendsto.comp (L'.continuous.continuousAt.tendsto.comp hut)).mono_left
        (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
  rcases _hD with rfl | rfl
  · apply mem_closure_of_tendsto (θ.ker.mkQL.continuous.continuousAt.tendsto.comp hv)
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := ({0} : Set ℝ)ᶜ)] with ε hε
    exact Submodule.mem_map_of_mem ⟨hva ε hε, Submodule.mem_top⟩
  · let N : B(T) →ₗ[ℂ] ℂ × ℂ := (sAdelePolarValues_isLinear (F := F) (S := T)).mk' _
    have hK : K ∈ 𝓝 0 := by
      let P (x : SAdeleRing F S) : ℝ :=
        (∏ w : InfinitePlace F, ‖x.1 w‖ ^ w.mult) * (∏ v : S, ‖x.2 v‖)
      have hP : Continuous P :=
        (continuous_finsetProd Finset.univ (fun w _ ↦
          ((continuous_apply w).comp continuous_fst).norm.pow w.mult)).mul
          (continuous_finsetProd Finset.univ (fun v _ ↦ ((continuous_apply v).comp continuous_snd).norm))
      have hP0 : P 0 = 0 := by
        let w := Classical.arbitrary (InfinitePlace F)
        have hw : ‖(0 : SAdeleRing F S).1 w‖ ^ w.mult = 0 := by
          change ‖(0 : w.Completion)‖ ^ w.mult = 0
          rw [norm_zero, zero_pow w.mult_ne_zero]
        change (∏ w' : InfinitePlace F, ‖(0 : SAdeleRing F S).1 w'‖ ^ w'.mult) * _ = 0
        rw [Finset.prod_eq_zero (Finset.mem_univ w) hw, zero_mul]
      have hPX : P 0 < Y := by rwa [hP0]
      exact (hP.continuousAt.eventually_lt continuousAt_const hPX).mono
        (fun x hx ↦ show P x ≤ Y from hx.le)
    obtain ⟨a, ha, ha₁, ha₂⟩ := sLocalPWCompactTests_moments_surjective hST K hK 1 0
    obtain ⟨b, hb, hb₁, hb₂⟩ := sLocalPWCompactTests_moments_surjective hST K hK 0 1
    have hMa : N a = (1, 0) := Prod.ext ha₁ ha₂
    have hMb : N b = (0, 1) := Prod.ext hb₁ hb₂
    let r (x : B(T)) := x - (N x).1 • a - (N x).2 • b
    have hN : Continuous N := sLocalPW_moments_continuous T
    have hr : Continuous r :=
      (continuous_id.sub ((continuous_fst.comp hN).smul continuous_const)).sub
        ((continuous_snd.comp hN).smul continuous_const)
    have hrg : r (Π(hST) g) = Π(hST) g := by
      have h0 : N (Π(hST) g) = 0 := hfD
      simp [r, h0]
    have ht := hr.continuousAt.tendsto.comp hv
    change Tendsto (r ∘ v) _ (𝓝 (r (Π(hST) g))) at ht
    rw [hrg] at ht
    apply mem_closure_of_tendsto (θ.ker.mkQL.continuous.continuousAt.tendsto.comp ht)
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := ({0} : Set ℝ)ᶜ)] with ε hε
    refine Submodule.mem_map_of_mem
      ⟨C.sub_mem (C.sub_mem (hva ε hε) (C.smul_mem _ ha)) (C.smul_mem _ hb), ?_⟩
    change N (v ε - (N (v ε)).1 • a - (N (v ε)).2 • b) = 0
    rw [map_sub, map_sub, map_smul, map_smul, hMa, hMb]
    ext <;> simp

/-- Paper: Proposition 8.4.2.2(1), p. 471.
Increasing the product bound enlarges each of the two invariant PW levels. -/
theorem sLocalInvariantPW_mono (hST : S ⊆ T) {Y Y' : ℝ} (_hYY' : Y ≤ Y')
    (D : Submodule ℂ (B(T))) (ω : PontryaginDual J₁(T)) :
    sLocalInvariantPW hST Y D ω ≤ sLocalInvariantPW hST Y' D ω := by
  have hbox : sLocalPWProductRegion S Y ⊆ sLocalPWProductRegion S Y' :=
    fun _ hx ↦ le_trans hx _hYY'
  have hgen : {f : B(S) | inBand(sLocalPWProductRegion S Y, f)} ⊆
      {f : B(S) | inBand(sLocalPWProductRegion S Y', f)} :=
    fun _ hf ↦ ⟨hf.1, hf.2.trans (Set.preimage_mono hbox)⟩
  have htests : sLocalPWCompactTests hST (sLocalPWProductRegion S Y) ≤ sLocalPWCompactTests hST (sLocalPWProductRegion S Y') :=
    Submodule.map_mono (Submodule.span_mono hgen)
  exact Submodule.topologicalClosure_mono (Submodule.map_mono (inf_le_inf htests le_rfl))

section InvariantLevels

open Classical

/-- Paper: Proposition 8.4.2.2(1), p. 471.
The union of the invariant PW levels is sequentially dense in the corresponding
full or zero-moment homogeneous theta space. -/
theorem sLocalInvariantPW_seqDense {S₀ : Finset (HeightOneSpectrum (𝓞 F))}
    (hST : S ⊆ T) (_hT : T = S ∪ S₀)
    (_hdis : Disjoint S S₀) (_hsat : IsSaturatedPlaceSet (F := F) S₀)
    (_hPic : PicTrivial) (ω : PontryaginDual C₁) (hu : NormOneCharacterUnramifiedOutside ω S)
    (χ : PontryaginDual J₁(T)) (_hχ : χ = descend(hST, ω, hu))
    (D : Submodule ℂ (B(T))) (_hD : D = ⊤ ∨ D = Z₀(T)) :
    ∀ (x : Θ(T, χ)), x ∈ D.map (q(T, χ)) → ∃ u : ℕ → Θ(T, χ),
      (∀ n, ∃ Y > 0, u n ∈ sLocalInvariantPW hST Y D χ) ∧
        Tendsto u atTop (𝓝 x) := by
  intro x hx
  have seq := sLocalAbsolutePW_seqDense (F := F) hST _hT _hdis _hsat _hPic ω hu χ _hχ D _hD x hx
  refine ⟨seq.choose, fun n ↦ ?_, seq.choose_spec.2⟩
  let X := (seq.choose_spec.1 n).choose
  have hn := (seq.choose_spec.1 n).choose_spec.2
  let m : SAdeleRing F S → ℝ := fun y ↦
    (∏ w : InfinitePlace F, ‖y.1 w‖ ^ w.mult) * (∏ v : S, ‖y.2 v‖)
  have hm : Continuous m := by
    dsimp only [m]
    exact (continuous_finsetProd Finset.univ (fun w _ ↦
      ((continuous_apply w).comp continuous_fst).norm.pow w.mult)).mul
      (continuous_finsetProd Finset.univ (fun v _ ↦ ((continuous_apply v).comp continuous_snd).norm))
  have bounded := ((isCompact_sLocalPWBox (F := F) (S := S) X).image hm).bddAbove
  let Y : ℝ := bounded.choose
  have hY : Y ∈ upperBounds (m '' sLocalPWBox S X) := bounded.choose_spec
  have hbox : sLocalPWBox S X ⊆ sLocalPWProductRegion S (max 1 Y) :=
    fun y hy ↦ (hY (Set.mem_image_of_mem m hy)).trans (le_max_right _ _)
  have hgen : {f : B(S) | inBand(sLocalPWBox S X, f)} ⊆
      {f : B(S) | inBand(sLocalPWProductRegion S (max 1 Y), f)} :=
    fun _ hf ↦ ⟨hf.1, hf.2.trans (Set.preimage_mono hbox)⟩
  have htests : sLocalPWCompactTests hST (sLocalPWBox S X) ≤
      sLocalPWCompactTests hST (sLocalPWProductRegion S (max 1 Y)) :=
    Submodule.map_mono (Submodule.span_mono hgen)
  have hlevel : sLocalAbsolutePW hST X D χ ≤ sLocalInvariantPW hST (max 1 Y) D χ :=
    Submodule.topologicalClosure_mono (Submodule.map_mono (inf_le_inf htests (le_refl D)))
  exact ⟨max 1 Y, zero_lt_one.trans_le (le_max_left _ _), hlevel hn⟩

/-- Paper: Proposition 8.4.2.2(2), p. 471. A cutoff depending on the field,
base stage and product bound works for all zero-moment tests in the region. -/
theorem sLocalInvariantPW_globalSupport {S₀ : Finset V}
    (hST : S ⊆ T) (_hT : T = S ∪ S₀)
    (_hdis : Disjoint S S₀) (_hsat : IsSaturatedPlaceSet (F := F) S₀)
    (_hPic : PicTrivial) (ω : PontryaginDual C₁) (_hu : NormOneCharacterUnramifiedOutside ω S)
    (Y : ℝ) (_hY : 0 < Y) :
    ∀ (f : B(T)), f ∈ sLocalPWTests hST (sLocalPWProductRegion S Y) ⊓ Z₀(T) →
      tsupport (homogeneousAdelicTheta ω (sAdeleSchwartzToGlobal F T f)) ⊆
        {g | (sLocalPWCutoff S Y)⁻¹ ≤ ((ideleClassNorm F g).val : ℝ)} :=
  sLocalAbsolutePW_globalSupport_region hST ω _ Y _hY fun _ hx ↦ hx

section

/-- Global theta evaluation is continuous on the inserted local homogeneous quotient. -/
private theorem sLocalPW_globalEval {ω : PontryaginDual C₁}
    (hω : NormOneCharacterUnramifiedOutside (F := F) ω T)
    (g : IdeleClassGroup (𝓞 F) F) :
    ∃ L : Θ(T, sLocalNormOneCharacter T ω hω) →L[ℂ] ℂ, ∀ f : B(T),
      L (q(T, sLocalNormOneCharacter T ω hω) f) =
        homogeneousAdelicTheta ω (sAdeleSchwartzToGlobal F T f) g := by
  let e := (globalThetaIsotypicAverage_equiv ω).2.choose
  let θ := adelicThetaLinearMap F
  let P := (existsUnique_globalThetaIsotypicAverage ω).exists.choose
  let μ := normOneIdeleClassTamagawaMeasure F
  let φ := thetaQuotientEval θ g (adelicTheta_eval_continuous g)
  let i := sLocalHomogeneousThetaToGlobal hω
  have hi : Continuous i := (sLocalHomogeneousTheta_inductiveLimit hω).1 ⟨T, le_rfl⟩ |>.continuous
  let j : GlobalHomogeneousThetaSpace F ω →L[ℂ] GlobalAdelicThetaSpace F :=
    { toFun := fun y ↦ (e y).val
      map_add' := fun x y ↦ congrArg Subtype.val (e.map_add x y)
      map_smul' := fun c x ↦ congrArg Subtype.val (e.map_smul c x)
      cont := continuous_subtype_val.comp e.continuous }
  refine ⟨((μ.real univ : ℂ) • (φ.comp j)).comp ⟨i, hi⟩, fun f ↦ ?_⟩
  let Φ := sAdeleSchwartzToGlobal F T f
  have heval (x : GlobalAdelicThetaSpace F) : (θ.ker.liftQ θ le_rfl x) g = φ x := by
    induction x using Submodule.Quotient.induction_on with
    | _ f => rfl
  have he : j ((homogeneousAdelicThetaLinearMap F ω).ker.mkQ Φ) = P (θ.ker.mkQ Φ) :=
    (globalThetaIsotypicAverage_equiv ω).2.choose_spec Φ
  have h := congrArg (fun v : C(IdeleClassGroup (𝓞 F) F, ℂ) ↦ v g)
    (globalHomogeneousTheta_eq_mass_smul_projector ω Φ)
  change homogeneousAdelicTheta ω Φ g = (μ.real univ : ℂ) * (θ.ker.liftQ θ le_rfl (P (θ.ker.mkQ Φ))) g at h
  change (μ.real univ : ℂ) * φ (j (i (q(T, sLocalNormOneCharacter T ω hω) f))) = _
  have hj : i (q(T, sLocalNormOneCharacter T ω hω) f) =
      (homogeneousAdelicThetaLinearMap F ω).ker.mkQ Φ := sLocalHomogeneousThetaToGlobal_mk hω f
  exact (congrArg (fun x ↦ (μ.real univ : ℂ) * φ (j x)) hj).trans
    ((congrArg (fun x ↦ (μ.real univ : ℂ) * φ x) he).trans
      ((congrArg ((μ.real univ : ℂ) * ·) (heval _).symm).trans h.symm))

end

/-- Paper: Proposition 8.4.2.2(2), p. 472. The same global support estimate holds
for every representative of a class in the closed zero-moment level. -/
theorem sLocalInvariantPW_closed_globalSupport {S₀ : Finset V}
    (hST : S ⊆ T) (_hT : T = S ∪ S₀)
    (_hdis : Disjoint S S₀) (_hsat : IsSaturatedPlaceSet (F := F) S₀)
    (_hPic : PicTrivial) (ω : PontryaginDual C₁) (hu : NormOneCharacterUnramifiedOutside ω S)
    (Y : ℝ) (_hY : 0 < Y) (f : B(T))
    (_hf : q(T, descend(hST, ω, hu)) f ∈ sLocalInvariantPW hST Y (Z₀(T)) (descend(hST, ω, hu))) :
    tsupport (homogeneousAdelicTheta ω (sAdeleSchwartzToGlobal F T f)) ⊆
      {g | (sLocalPWCutoff S Y)⁻¹ ≤ ((ideleClassNorm F g).val : ℝ)} := by
  let hω := hu.mono hST
  let χ := sLocalNormOneCharacter T ω hω
  let θ := sLocalHomogeneousAdelicTheta F T χ
  let K := sLocalPWProductRegion S Y
  let A := (sLocalPWCompactTests hST K ⊓ Z₀(T)).map θ.ker.mkQ
  let H := {g : IdeleClassGroup (𝓞 F) F |
    (sLocalPWCutoff S Y)⁻¹ ≤ ((ideleClassNorm F g).val : ℝ)}
  have hH : IsClosed H := isClosed_le continuous_const
    (NNReal.continuous_coe.comp (Units.continuous_val.comp (isProperMap_ideleClassNorm F).continuous))
  refine closure_minimal (fun g hg ↦ ?_) hH
  by_contra hgH
  obtain ⟨L, hL⟩ := sLocalPW_globalEval hω g
  have hzero : A ≤ L.ker := by
    rintro _ ⟨u, ⟨huK, hu₀⟩, rfl⟩
    obtain ⟨v, hvu, _, hv⟩ := (mem_sLocalPWCompactTests hST K u).mp huK
    have hmem : u ∈ sLocalPWTests hST K ⊓ Z₀(T) :=
      ⟨(mem_sLocalPWTests hST K u).mpr ⟨v, hvu, hv⟩, hu₀⟩
    have ht := sLocalInvariantPW_globalSupport hST _hT _hdis _hsat _hPic ω hu Y _hY u hmem
    exact LinearMap.mem_ker.mpr ((hL u).trans
      (image_eq_zero_of_notMem_tsupport fun hs ↦ hgH (ht hs)))
  have h0 : θ.ker.mkQ f ∈ L.ker :=
    Submodule.topologicalClosure_minimal A hzero L.isClosed_ker _hf
  exact hg ((hL f).symm.trans h0)

end InvariantLevels

/-- A dilate of a compactly supported function by a self-homeomorphism is compactly supported,
and its support stays in a set whose preimage under the homeomorphism it contains. -/
private theorem sLocalInvariantPW_translate_support {G : Type*} [TopologicalSpace G]
    (e : G ≃ₜ G) (b : ℂ) (φ ψ : G → ℂ) (hψ : ∀ x, ψ x = b * φ (e x)) (s t : Set G)
    (hs : e ⁻¹' s ⊆ t) (hc : HasCompactSupport φ) (hφ : tsupport φ ⊆ s) :
    HasCompactSupport ψ ∧ tsupport ψ ⊆ t := by
  have hsub : tsupport ψ ⊆ e ⁻¹' tsupport φ := by
    refine closure_minimal (fun x hx ↦ ?_) ((isClosed_tsupport φ).preimage e.continuous)
    refine subset_tsupport φ ?_
    intro h0
    exact hx ((hψ x).trans (by rw [h0, mul_zero]))
  have hcomp : IsCompact (e ⁻¹' tsupport φ) := e.isCompact_preimage.mpr hc
  exact ⟨hcomp.of_isClosed_subset (isClosed_tsupport ψ) hsub,
    hsub.trans ((Set.preimage_mono hφ).trans hs)⟩

/-- The S-adelic Fourier transform of a unit translate is a nonnegative multiple of the
dilate of the Fourier transform by the same unit. -/
private theorem sLocalInvariantPW_translate_fourier {F : Type*} [Field F] [NumberField F]
    {T : Finset (HeightOneSpectrum (𝓞 F))} (u : (SAdeleRing F T)ˣ) :
    ∃ b : ℝ≥0, ∀ (f : SchwartzBruhat (Multiplicative (SAdeleRing F T))) (y : SAdeleRing F T),
      sAdeleSchwartzFourier (schwartzBruhatUnitTranslate u f) (Multiplicative.ofAdd y) =
        ((b : ℝ) : ℂ) * sAdeleSchwartzFourier f (Multiplicative.ofAdd ((u : SAdeleRing F T) * y)) := by
  let A := SAdeleRing F T
  let G := Multiplicative A
  let (w : InfinitePlace F) : MeasurableSpace w.Completion := borel _
  let (v : HeightOneSpectrum (𝓞 F)) : MeasurableSpace (v.adicCompletion F) := borel _
  let : MeasurableSpace (InfiniteAdeleRing F) :=
    inferInstanceAs (MeasurableSpace ((w : InfinitePlace F) → w.Completion))
  let : MeasurableSpace A :=
    inferInstanceAs (MeasurableSpace (InfiniteAdeleRing F × ((v : T) → v.val.adicCompletion F)))
  let μ : MeasureTheory.Measure G := sAdditiveTamagawaMeasure F T
  obtain ⟨hT₂, hLC, hBor, hHaar, hReg⟩ := sAdele_fourierMeasure (F := F) (S := T)
  let : T2Space G := hT₂
  let : LocallyCompactSpace G := hLC
  let : BorelSpace G := hBor
  let : μ.IsHaarMeasure := hHaar
  let : μ.Regular := hReg
  let d : G ≃ₜ* G :=
    { toFun := fun x ↦ Multiplicative.ofAdd ((↑u⁻¹ : A) * x.toAdd)
      invFun := fun x ↦ Multiplicative.ofAdd ((u : A) * x.toAdd)
      left_inv := fun x ↦ Multiplicative.ext (by simp [← mul_assoc])
      right_inv := fun x ↦ Multiplicative.ext (by simp [← mul_assoc])
      map_mul' := fun x y ↦ Multiplicative.ext (mul_add _ _ _)
      continuous_toFun := continuous_ofAdd.comp (continuous_const.mul continuous_toAdd)
      continuous_invFun := continuous_ofAdd.comp (continuous_const.mul continuous_toAdd) }
  let ν := μ.map d
  let : ν.IsHaarMeasure := d.isHaarMeasure_map μ
  let : ν.Regular := MeasureTheory.Measure.Regular.map d.toHomeomorph
  refine ⟨ν.haarScalarFactor μ, fun f y ↦ ?_⟩
  let k : G → ℂ := fun x ↦
    f x * star ((sAdeleStandardCharacter F T (x.toAdd * ((u : A) * y)) : Circle) : ℂ)
  have h1 : (∫ x : G, k (d.toHomeomorph.toMeasurableEquiv x) ∂μ) =
      ((ν.haarScalarFactor μ : ℝ) : ℂ) * ∫ x : G, k x ∂μ := by
    rw [← MeasureTheory.integral_map_equiv d.toHomeomorph.toMeasurableEquiv k]
    change (∫ x : G, k x ∂ν) = _
    calc
      _ = ∫ x : G, k x ∂(ν.haarScalarFactor μ • μ) :=
        congrArg (fun m : MeasureTheory.Measure G ↦ ∫ x : G, k x ∂m)
          (MeasureTheory.Measure.isMulLeftInvariant_eq_smul_of_regular ν μ)
      _ = _ := by
        rw [MeasureTheory.integral_smul_nnreal_measure]
        rfl
  refine Eq.trans ?_ h1
  change (∫ x : A, f (Multiplicative.ofAdd ((↑u⁻¹ : A) * x)) *
    star ((sAdeleStandardCharacter F T (x * y) : Circle) : ℂ) ∂(sAdditiveTamagawaMeasure F T)) =
    ∫ x : A, f (Multiplicative.ofAdd ((↑u⁻¹ : A) * x)) *
      star ((sAdeleStandardCharacter F T (((↑u⁻¹ : A) * x) * ((u : A) * y)) : Circle) : ℂ)
      ∂(sAdditiveTamagawaMeasure F T)
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  change _ * star ((sAdeleStandardCharacter F T (x * y) : Circle) : ℂ) =
    _ * star ((sAdeleStandardCharacter F T (((↑u⁻¹ : A) * x) * ((u : A) * y)) : Circle) : ℂ)
  rw [mul_mul_mul_comm, Units.inv_mul, one_mul]

/-- Transfer a Fourier-region bound along an idele class. The norm-one part acts
by a scalar, so only a representative of the norm in the smaller stage is needed. -/
private theorem sLocalInvariantPW_translate_level (hST : S ⊆ T)
    (K L : Set (SAdeleRing F S)) (D : Submodule ℂ (B(T))) (hD : D = ⊤ ∨ D = Z₀(T))
    (ω : PontryaginDual J₁(T)) (g : J(T))
    (hKL : ∀ a : (SAdeleRing F S)ˣ, sIdeleNorm F S a = m(T) g →
      ∀ y : SAdeleRing F S, a.val * y ∈ K → y ∈ L)
    (x : Θ(T, ω)) (hx : x ∈ level(hST, K, D, ω)) :
    A(T, ω) g x ∈ level(hST, L, D, ω) := by
  let ρ := A(T, ω)
  have hρ : ∀ (a : (SAdeleRing F T)ˣ) (f : B(T)),
      ρ (QuotientGroup.mk a) (q(T, ω) f) = q(T, ω) (schwartzBruhatUnitTranslate a f) :=
    (existsUnique_sLocalHomogeneousThetaAction (F := F) (S := T) ω).exists.choose_spec.2
  refine map_mem_closure (ρ g).continuous hx ?_
  rintro _ ⟨f, ⟨hf, hfD⟩, rfl⟩
  have htest := (mem_sLocalPWCompactTests hST K f).mp hf
  obtain ⟨h, rfl, hband⟩ := htest
  let w := Classical.arbitrary (InfinitePlace F)
  let t : ℝ≥0ˣ := m(T) g
  have hsS : ∃ uS : (integralAdelesOutside F S)ˣ,
      integralIdeleInsertion F S uS = singlePlaceIdeleNormSection F w t := by
    refine (mem_range_integralIdeleInsertion F S _).mpr fun v _ ↦ ⟨?_, ?_⟩
    · exact (v.adicCompletionIntegers F).one_mem
    · change ((singlePlaceIdeleNormSection F w t)⁻¹).val.2 v ∈ _
      rw [← map_inv]
      exact (v.adicCompletionIntegers F).one_mem
  obtain ⟨uS, huS⟩ := hsS
  let gS := Units.map (adeleProjection F S).toMonoidHom (integralIdeleInsertion F S uS)
  let gT := Units.map (adeleProjection F T).toMonoidHom (integralIdeleInsertion F S uS)
  have htr : Π(hST) (schwartzBruhatUnitTranslate gS h) =
      schwartzBruhatUnitTranslate gT (Π(hST) h) := testTransition_translate_eq hST uS h
  have hnorm : m(T) (QuotientGroup.mk gT) = t := by
    obtain ⟨uT, huT⟩ := insert_mem_larger hST uS
    have hspec := (sIdeleNorm_spec F T).1 uT
    have hgT : gT = Units.map ((adeleProjection F T).comp
        (integralAdelesOutside F T).subtype).toMonoidHom uT := by
      change Units.map (adeleProjection F T).toMonoidHom (integralIdeleInsertion F S uS) = _
      rw [← huT]
      rfl
    change sIdeleNorm F T gT = t
    rw [hgT, ← hspec]
    change ideleNorm F (integralIdeleInsertion F T uT) = t
    rw [huT, huS]
    exact singlePlaceIdeleNormSection_rightInverse F w t
  have hnormS : sIdeleNorm F S gS = t := by
    change sIdeleNorm F S
      (Units.map ((adeleProjection F S).comp (integralAdelesOutside F S).subtype).toMonoidHom uS) = t
    rw [← (sIdeleNorm_spec F S).1 uS]
    change ideleNorm F (integralIdeleInsertion F S uS) = t
    rw [huS]
    exact singlePlaceIdeleNormSection_rightInverse F w t
  let g₀ : J(T) := g * (QuotientGroup.mk gT)⁻¹
  have hg₀ : g₀ ∈ (m(T)).ker := MonoidHom.mem_ker.mpr (by
    change m(T) (g * (QuotientGroup.mk gT)⁻¹) = 1
    rw [map_mul, map_inv, hnorm]
    exact mul_inv_cancel t)
  have hlift := QuotientGroup.mk_surjective g₀
  obtain ⟨v, hv⟩ := hlift
  have hgv : g = QuotientGroup.mk v * QuotientGroup.mk gT := by
    rw [hv]
    exact (inv_mul_cancel_right g _).symm
  let c : ℂ := (ω ⟨g₀, hg₀⟩ : ℂ)
  have hscal := sLocalHomogeneousTheta_unitTranslate ω ⟨g₀, hg₀⟩ v hv
    (schwartzBruhatUnitTranslate gT (Π(hST) h))
  have hq : q(T, ω) (schwartzBruhatUnitTranslate v (schwartzBruhatUnitTranslate gT (Π(hST) h))) =
      c • q(T, ω) (schwartzBruhatUnitTranslate gT (Π(hST) h)) := by
    rw [← map_smul]
    refine (Submodule.Quotient.eq _).mpr (LinearMap.mem_ker.mpr ?_)
    rw [map_sub, map_smul, hscal, sub_self]
  have key : ρ g (q(T, ω) (Π(hST) h)) =
      c • q(T, ω) (Π(hST) (schwartzBruhatUnitTranslate gS h)) := by
    rw [hgv, map_mul]
    change ρ (QuotientGroup.mk v) (ρ (QuotientGroup.mk gT) (q(T, ω) (Π(hST) h))) = _
    rw [hρ, hρ, hq, htr]
  change ρ g (q(T, ω) (Π(hST) h)) ∈ ((sLocalPWCompactTests hST L ⊓ D).map (q(T, ω)))
  rw [key]
  refine Submodule.smul_mem _ _ (Submodule.mem_map_of_mem
    ⟨(mem_sLocalPWCompactTests hST L _).mpr ⟨_, rfl, ?_⟩, ?_⟩)
  · obtain ⟨b, hb⟩ := sLocalInvariantPW_translate_fourier gS
    let e : Multiplicative (SAdeleRing F S) ≃ₜ Multiplicative (SAdeleRing F S) :=
      { toFun := fun y ↦ Multiplicative.ofAdd ((gS : SAdeleRing F S) * y.toAdd)
        invFun := fun y ↦ Multiplicative.ofAdd ((↑gS⁻¹ : SAdeleRing F S) * y.toAdd)
        left_inv := fun y ↦ Multiplicative.ext (by simp [← mul_assoc])
        right_inv := fun y ↦ Multiplicative.ext (by simp [← mul_assoc])
        continuous_toFun := continuous_ofAdd.comp (continuous_const.mul continuous_toAdd)
        continuous_invFun := continuous_ofAdd.comp (continuous_const.mul continuous_toAdd) }
    refine sLocalInvariantPW_translate_support e ((b : ℝ) : ℂ) (sAdeleSchwartzFourier h).val
      (sAdeleSchwartzFourier (schwartzBruhatUnitTranslate gS h)).val (fun y ↦ hb h y.toAdd)
      (Multiplicative.toAdd ⁻¹' K) (Multiplicative.toAdd ⁻¹' L)
      (fun y hy ↦ hKL gS hnormS y.toAdd hy) hband.1 hband.2
  · rcases hD with rfl | rfl
    · trivial
    · rw [htr]
      obtain ⟨h0, h1⟩ := (mem_sAdelePolarSubspace _).mp hfD
      obtain ⟨b, hb⟩ := sLocalInvariantPW_translate_fourier gT
      refine (mem_sAdelePolarSubspace _).mpr ⟨?_, ?_⟩
      · refine (schwartzBruhatUnitTranslate_apply gT _ 0).trans ?_
        rw [mul_zero]
        exact h0
      · rw [hb, mul_zero, h1, mul_zero]

private def sLocalPWProduct (x : SAdeleRing F S) : ℝ :=
  (∏ w : InfinitePlace F, ‖x.1 w‖ ^ w.mult) * ∏ v : S, ‖x.2 v‖

private theorem sLocalPWProduct_unit (a : (SAdeleRing F S)ˣ) :
    sLocalPWProduct a.val = ((sIdeleNorm F S a).val : ℝ) := by
  let evaluate : ((SAdeleRing F S)ˣ →* ℝ≥0ˣ) →* ℝ :=
    NNReal.toRealHom.toMonoidHom.comp ((Units.coeHom ℝ≥0).comp (MonoidHom.eval a))
  change sLocalPWProduct a.val = evaluate (sIdeleNorm F S)
  simp only [sIdeleNorm, map_mul, map_prod, map_pow]
  rfl

private theorem sLocalPWProduct_mul (x y : SAdeleRing F S) :
    sLocalPWProduct (x * y) = sLocalPWProduct x * sLocalPWProduct y := by
  unfold sLocalPWProduct
  change (∏ w : InfinitePlace F, ‖x.1 w * y.1 w‖ ^ w.mult) *
    (∏ v : S, ‖x.2 v * y.2 v‖) = _
  simp only [norm_mul, mul_pow, Finset.prod_mul_distrib]
  exact mul_mul_mul_comm _ _ _ _

private theorem sLocalInvariantPW_translate_bound (hST : S ⊆ T) (Y Z : ℝ)
    (D : Submodule ℂ (B(T))) (hD : D = ⊤ ∨ D = Z₀(T))
    (χ : PontryaginDual J₁(T)) (g : J(T))
    (hYZ : Y ≤ ((m(T) g).val : ℝ) * Z)
    (x : Θ(T, χ)) (hx : x ∈ sLocalInvariantPW hST Y D χ) :
    A(T, χ) g x ∈ sLocalInvariantPW hST Z D χ := by
  refine sLocalInvariantPW_translate_level hST _ _ D hD χ g ?_ x hx
  intro a ha y hy
  change sLocalPWProduct (a.val * y) ≤ Y at hy
  change sLocalPWProduct y ≤ Z
  rw [sLocalPWProduct_mul, sLocalPWProduct_unit, ha] at hy
  exact le_of_mul_le_mul_left (hy.trans hYZ)
    (by exact_mod_cast (pos_iff_ne_zero.mpr (Units.ne_zero (m(T) g))))

/-- Paper: Proposition 8.4.2.2(3), p. 471.
Left translation by an idele class of norm at least one preserves the invariant levels,
with or without the zero-moment constraint.
Deviation: Stated directly for the local norm-one character and the inclusion of stages. -/
theorem sLocalInvariantPW_translate (hST : S ⊆ T) {Y : ℝ} (_hY : 0 < Y)
    (D : Submodule ℂ (B(T))) (_hD : D = ⊤ ∨ D = Z₀(T))
    (ω : PontryaginDual J₁(T)) (g : J(T)) (_hg : large(g))
    (x : Θ(T, ω)) (_hx : x ∈ sLocalInvariantPW hST Y D ω) :
    A(T, ω) g x ∈ sLocalInvariantPW hST Y D ω := by
  exact sLocalInvariantPW_translate_bound hST Y Y D _hD ω g
    (le_mul_of_one_le_left _hY.le _hg) x _hx

/-- Paper: Proposition 8.4.2.2(4), p. 471.
The coordinate box bound implies the product bound with exponent the total number of places.
Both the unrestricted and the zero-moment level use the same comparison. -/
theorem sLocalAbsolutePW_le_invariant (hST : S ⊆ T) (X : ℝ) (_hX : 0 < X)
    (D : Submodule ℂ (B(T))) (ω : PontryaginDual J₁(T)) :
    sLocalAbsolutePW hST X D ω ≤ sLocalInvariantPW hST (X ^ count(S)) D ω := by
  have hbox : sLocalPWBox S X ⊆ sLocalPWProductRegion S (X ^ count(S)) := by
    intro x hx
    have ha : (∏ w : InfinitePlace F, ‖x.1 w‖ ^ w.mult) ≤ X ^ Fintype.card (InfinitePlace F) := by
      simpa only [Finset.prod_const, Finset.card_univ] using
        (Finset.prod_le_prod₀ (s := Finset.univ) (g := fun _ : InfinitePlace F ↦ X)
          (fun w _ ↦ pow_nonneg (norm_nonneg (x.1 w)) w.mult) (fun w _ ↦ hx.1 w))
    have hf : (∏ v : S, ‖x.2 v‖) ≤ X ^ S.card := by
      simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_coe] using
        (Finset.prod_le_prod₀ (s := Finset.univ) (g := fun _ : S ↦ X)
          (fun v _ ↦ norm_nonneg (x.2 v)) (fun v _ ↦ hx.2 v))
    change _ * _ ≤ X ^ count(S)
    rw [pow_add]
    exact mul_le_mul ha hf (Finset.prod_nonneg fun v _ ↦ norm_nonneg (x.2 v))
      (pow_nonneg _hX.le _)
  have hgen : {f : B(S) | inBand(sLocalPWBox S X, f)} ⊆
      {f : B(S) | inBand(sLocalPWProductRegion S (X ^ count(S)), f)} :=
    fun _ hf ↦ ⟨hf.1, hf.2.trans (Set.preimage_mono hbox)⟩
  have htests : sLocalPWCompactTests hST (sLocalPWBox S X) ≤ sLocalPWCompactTests hST (sLocalPWProductRegion S (X ^ count(S))) :=
    Submodule.map_mono (Submodule.span_mono hgen)
  exact Submodule.topologicalClosure_mono (Submodule.map_mono (inf_le_inf htests le_rfl))

section PrincipalValues

open Classical

local notation "absPW(" h ", " b ", " ω ")" => sLocalAbsolutePW h b (Z₀(_)) ω
local notation "invPW(" h ", " b ", " ω ")" => sLocalInvariantPW h b (Z₀(_)) ω

section SLocalAbsolutePWPrincipalValue

private theorem sLocalAbsolutePW_picTrivial_uniformizer
    (hPic : PicTrivial) (v : V) (hv : v ∉ S) :
    ∃ ξ : Fˣ, v.valuation F ξ = WithZero.exp (-1 : ℤ) ∧
      ∀ w ∉ S, w ≠ v → w.valuation F ξ = 1 := by
  let O_S := (S : Set V).integer F
  have : Fact (IsMulTorsion (ClassGroup (𝓞 F))) := ⟨fun x ↦ isOfFinOrder_of_finite x⟩
  have : Subsingleton (ClassGroup O_S) := (ClassGroup.equivPic O_S).toEquiv.subsingleton
  let I : Ideal O_S :=
    { carrier := {x : O_S | v.valuation F (x : F) < 1}
      zero_mem' := by simp
      add_mem' := fun {x y} hx hy ↦
        lt_of_le_of_lt (ValuationClass.map_add_le_max (v.valuation F) (x : F) (y : F)) (max_lt hx hy)
      smul_mem' := fun c {x} hx ↦ by
        change v.valuation F ((c : F) * (x : F)) < 1
        rw [map_mul]
        calc
          v.valuation F (c : F) * v.valuation F (x : F)
              ≤ 1 * v.valuation F (x : F) :=
            mul_le_mul_of_nonneg_right (Set.integer_valuation_le_one (S : Set V) F c hv) zero_le
          _ = v.valuation F (x : F) := one_mul _
          _ < 1 := hx }
  have hI_prime : I.IsPrime := by
    refine ⟨?_, fun {x y} hxy ↦ ?_⟩
    · intro h1
      have h1' : (1 : O_S) ∈ I := h1.symm ▸ trivial
      have h1_lt : v.valuation F (1 : F) < 1 := h1'
      simp at h1_lt
    · change v.valuation F ((x : F) * (y : F)) < 1 at hxy
      rw [map_mul] at hxy
      by_contra hnot
      rw [not_or] at hnot
      have hx : (1 : WithZero (Multiplicative ℤ)) ≤ v.valuation F (x : F) :=
        not_lt.mp hnot.1
      have hy : (1 : WithZero (Multiplicative ℤ)) ≤ v.valuation F (y : F) :=
        not_lt.mp hnot.2
      exact (lt_self_iff_false (1 : WithZero (Multiplicative ℤ))).mp
        (lt_of_le_of_lt (by simpa using mul_le_mul' hx hy) hxy)
  obtain ⟨π₀, hπ₀⟩ := v.intValuation_exists_uniformizer
  have hπ₀_val : v.valuation F (π₀ : F) = WithZero.exp (-1 : ℤ) := by
    simpa [HeightOneSpectrum.valuation_of_algebraMap] using hπ₀
  have hπ₀_ne : (π₀ : F) ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hπ₀_val
    exact absurd hπ₀_val WithZero.zero_ne_coe
  have hπ₀_mem : (π₀ : F) ∈ O_S := fun w _ ↦ HeightOneSpectrum.valuation_le_one w π₀
  have hI_ne_bot : I ≠ ⊥ := by
    intro hbot
    have hmem : (⟨(π₀ : F), hπ₀_mem⟩ : O_S) ∈ I := by
      change v.valuation F (π₀ : F) < 1
      rw [hπ₀_val]
      decide
    rw [hbot, Ideal.mem_bot] at hmem
    exact hπ₀_ne (congrArg Subtype.val hmem)
  have hprinc : Submodule.IsPrincipal (I : Submodule O_S O_S) :=
    (ClassGroup.mk0_eq_one_iff (mem_nonZeroDivisors_iff_ne_zero.mpr hI_ne_bot)).mp
      (Subsingleton.elim _ _)
  obtain ⟨ξ, hξ⟩ := hprinc
  have hξ_eq : I = Ideal.span ({ξ} : Set O_S) := hξ
  have hξ_mem : ξ ∈ I := by
    rw [hξ_eq]
    exact Ideal.subset_span (Set.mem_singleton ξ)
  have hπ₀_in_I : (⟨(π₀ : F), hπ₀_mem⟩ : O_S) ∈ I := by
    change v.valuation F (π₀ : F) < 1
    rw [hπ₀_val]
    decide
  rw [hξ_eq] at hπ₀_in_I
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hπ₀_in_I
  have hval_v : v.valuation F (ξ : F) = WithZero.exp (-1 : ℤ) := by
    have hle : v.valuation F (ξ : F) ≤ WithZero.exp (-1 : ℤ) := by
      have hlt : v.valuation F (ξ : F) < 1 := hξ_mem
      rcases eq_or_ne (v.valuation F (ξ : F)) 0 with h0 | hne
      · simp [h0]
      · obtain ⟨m, hm⟩ := WithZero.ne_zero_iff_exists.mp hne
        rw [← hm] at hlt ⊢
        exact WithZero.coe_le_coe.mpr (Int.le_sub_one_of_lt (WithZero.coe_lt_coe.mp hlt))
    have hge : WithZero.exp (-1 : ℤ) ≤ v.valuation F (ξ : F) := by
      calc
        WithZero.exp (-1 : ℤ) = v.valuation F (π₀ : F) := hπ₀_val.symm
        _ = v.valuation F ((ξ : F) * (c : F)) := congrArg (v.valuation F) (congrArg Subtype.val hc)
        _ = v.valuation F (ξ : F) * v.valuation F (c : F) := map_mul _ _ _
        _ ≤ v.valuation F (ξ : F) * 1 :=
          mul_le_mul_of_nonneg_left (Set.integer_valuation_le_one (S : Set V) F c hv) zero_le
        _ = v.valuation F (ξ : F) := mul_one _
    exact le_antisymm hle hge
  have hξ_ne : (ξ : F) ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hval_v
    exact absurd hval_v WithZero.zero_ne_coe
  refine ⟨Units.mk0 (ξ : F) hξ_ne, hval_v, fun w hw hwv ↦ ?_⟩
  refine le_antisymm (Set.integer_valuation_le_one (S : Set V) F ξ hw) ?_
  by_contra hlt
  push Not at hlt
  have hcop : w.asIdeal ⊔ v.asIdeal = ⊤ :=
    w.isMaximal.coprime_of_ne v.isMaximal (fun hvw ↦ hwv (HeightOneSpectrum.ext hvw))
  obtain ⟨a, ha, b, hb, hab⟩ :=
    Submodule.mem_sup.mp (hcop.symm ▸ (Submodule.mem_top : (1 : 𝓞 F) ∈ (⊤ : Ideal (𝓞 F))))
  have ha_mem : ((a : 𝓞 F) : F) ∈ O_S := fun u _ ↦ HeightOneSpectrum.valuation_le_one u a
  have hb_mem : ((b : 𝓞 F) : F) ∈ O_S := fun u _ ↦ HeightOneSpectrum.valuation_le_one u b
  have hb_in_I : (⟨((b : 𝓞 F) : F), hb_mem⟩ : O_S) ∈ I := by
    change v.valuation F (b : F) < 1
    simpa [HeightOneSpectrum.valuation_of_algebraMap] using
      (v.intValuation_lt_one_iff_mem b).mpr hb
  rw [hξ_eq] at hb_in_I
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.mp hb_in_I
  have hsum : (1 : F) = (a : F) + (ξ : F) * (d : F) := by
    have h1 := congrArg (algebraMap (𝓞 F) F) hab
    have h2 := congrArg Subtype.val hd
    simpa using h1.symm.trans (congrArg ((a : F) + ·) h2)
  have ha_lt : w.valuation F (a : F) < 1 := by
    simpa [HeightOneSpectrum.valuation_of_algebraMap] using
      (w.intValuation_lt_one_iff_mem a).mpr ha
  have hxd_lt : w.valuation F ((ξ : F) * (d : F)) < 1 := by
    rw [map_mul]
    calc
      w.valuation F (ξ : F) * w.valuation F (d : F)
          ≤ w.valuation F (ξ : F) * 1 :=
        mul_le_mul_of_nonneg_left (Set.integer_valuation_le_one (S : Set V) F d hw) zero_le
      _ = w.valuation F (ξ : F) := mul_one _
      _ < 1 := hlt
  have h1_lt : w.valuation F (1 : F) < 1 := by
    rw [hsum]
    exact lt_of_le_of_lt (ValuationClass.map_add_le_max (w.valuation F) _ _) (max_lt ha_lt hxd_lt)
  simp at h1_lt

private theorem sLocalAbsolutePW_pv_gaussian (v : V) (π : (v.adicCompletion F)ˣ)
    (hπ : (Valued.v : Valuation (v.adicCompletion F) _).IsUniformizer π.val) :
    finitePlacePrincipalValue v (finiteStandardGaussian_prev v 1) =
      finiteStandardGaussian_prev v 1 - schwartzBruhatUnitTranslate π (finiteStandardGaussian_prev v 1) := by
  let : MeasurableSpace (v.adicCompletion F)ˣ := borel _
  have : BorelSpace (v.adicCompletion F)ˣ := ⟨rfl⟩
  ext x
  rw [finitePlacePrincipalValue_spec v π hπ]
  change finitePlacePrincipalValueFun v π (finiteStandardGaussian_prev v 1) x =
    finiteStandardGaussian_prev v 1 x - schwartzBruhatUnitTranslate π (finiteStandardGaussian_prev v 1) x
  unfold finitePlacePrincipalValueFun
  have hpos := (finitePlacePrincipalValue_integrable v π (finiteStandardGaussian_prev v 1) x).1
  have hcongr :
      ∫ u in (HeightOneSpectrum.adicCompletionIntegers F v).units,
          finiteStandardGaussian_prev v 1
            (Multiplicative.ofAdd ((↑u⁻¹ : v.adicCompletion F) * ((↑π⁻¹ : v.adicCompletion F) * x.toAdd)))
        ∂(finiteLocalMultiplicativeTamagawaMeasure F v) =
      ∫ _u in (HeightOneSpectrum.adicCompletionIntegers F v).units,
          finiteStandardGaussian_prev v 1 (Multiplicative.ofAdd ((↑π⁻¹ : v.adicCompletion F) * x.toAdd))
        ∂(finiteLocalMultiplicativeTamagawaMeasure F v) := by
    refine MeasureTheory.setIntegral_congr_fun
      (Submonoid.isOpen_units (Valued.isOpen_valuationSubring _)).measurableSet fun u hu ↦ ?_
    change finiteStandardGaussianValue_prev v 1 ((↑u⁻¹ : v.adicCompletion F) * ((↑π⁻¹ : v.adicCompletion F) * x.toAdd)) =
      finiteStandardGaussianValue_prev v 1 ((↑π⁻¹ : v.adicCompletion F) * x.toAdd)
    unfold finiteStandardGaussianValue_prev
    have hu_val : Valued.v ((↑u : v.adicCompletion F)⁻¹) = 1 := by
      have hu1 := HeightOneSpectrum.adicCompletionIntegers.mem_units_iff_valued_eq_one.mp hu
      rw [map_inv₀, hu1, inv_one]
    have hmem_iff :
        ((↑u : v.adicCompletion F)⁻¹ * ((↑π : v.adicCompletion F)⁻¹ * x.toAdd) ∈
          (HeightOneSpectrum.adicCompletionIntegers F v : Set (v.adicCompletion F))) ↔
        ((↑π : v.adicCompletion F)⁻¹ * x.toAdd ∈
          (HeightOneSpectrum.adicCompletionIntegers F v : Set (v.adicCompletion F))) := by
      simp only [SetLike.mem_coe, HeightOneSpectrum.mem_adicCompletionIntegers,
        map_mul, hu_val, one_mul]
    simp [Set.indicator_apply, hmem_iff]
  rw [hcongr, MeasureTheory.setIntegral_const, Complex.real_smul]
  have hne : (finiteLocalMultiplicativeTamagawaMeasure F v).real
      (HeightOneSpectrum.adicCompletionIntegers F v).units ≠ 0 := hpos.ne'
  have htrans : schwartzBruhatUnitTranslate π (finiteStandardGaussian_prev v 1) x =
      finiteStandardGaussian_prev v 1 (Multiplicative.ofAdd ((↑π⁻¹ : v.adicCompletion F) * x.toAdd)) := by
    rw [show x = Multiplicative.ofAdd x.toAdd from rfl, schwartzBruhatUnitTranslate_apply]
    rfl
  rw [htrans, ← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hne), one_mul]

private def singleFinitePlaceIdele (T : Finset V) {v : V} (_hv : v ∈ T)
    (π : (v.adicCompletion F)ˣ) : (SAdeleRing F T)ˣ where
  val := (1, fun w : T ↦ if h : w.1 = v then h ▸ (π : v.adicCompletion F) else 1)
  inv := (1, fun w : T ↦ if h : w.1 = v then h ▸ ((π⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F) else 1)
  val_inv := Prod.ext (one_mul _) (funext fun w ↦ by
    rw [Prod.snd_mul, Pi.mul_apply, Prod.snd_one, Pi.one_apply]
    dsimp only
    split_ifs with h
    · subst h; simp
    · exact mul_one 1)
  inv_val := Prod.ext (one_mul _) (funext fun w ↦ by
    rw [Prod.snd_mul, Pi.mul_apply, Prod.snd_one, Pi.one_apply]
    dsimp only
    split_ifs with h
    · subst h; simp
    · exact mul_one 1)

private theorem sLocalAbsolutePW_tensor_ext {ι : Type*} [Fintype ι] {E X Y : Type*} {W : ι → Type*}
    [AddCommGroup E] [Module ℂ E] [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
    [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    (e : TensorProduct ℂ E (PiTensorProduct ℂ W) →ₗ[ℂ] X) (he : Function.Surjective e)
    (L₁ L₂ : X →ₗ[ℂ] Y)
    (h : ∀ a g, L₁ (e (TensorProduct.tmul ℂ a (PiTensorProduct.tprod ℂ g))) =
      L₂ (e (TensorProduct.tmul ℂ a (PiTensorProduct.tprod ℂ g)))) :
    L₁ = L₂ := by
  apply LinearMap.ext
  intro x
  obtain ⟨t, rfl⟩ := he x
  have key : L₁ ∘ₗ e = L₂ ∘ₗ e :=
    TensorProduct.ext (LinearMap.ext fun a ↦ PiTensorProduct.ext (MultilinearMap.ext fun g ↦ h a g))
  exact LinearMap.congr_fun key t

private theorem sLocalAbsolutePW_pv_singleton_transition (hST : S ⊆ T) {v : V}
    (hvS : v ∉ S) (hvT : v ∈ T) (π : (v.adicCompletion F)ˣ)
    (hπ : (Valued.v : Valuation (v.adicCompletion F) _).IsUniformizer π.val) (f₀ : B(S)) :
    sAdelePrincipalValue F (Finset.singleton_subset_iff.mpr hvT) (Π(hST) f₀) =
      Π(hST) f₀ -
        schwartzBruhatUnitTranslate (singleFinitePlaceIdele T hvT π) (Π(hST) f₀) := by
  let eS := (sAdeleSchwartz_inductiveTensor_equiv F S).choose
  have heS := (sAdeleSchwartz_inductiveTensor_equiv F S).choose_spec
  let eT := (sAdeleSchwartz_inductiveTensor_equiv F T).choose
  have heT := (sAdeleSchwartz_inductiveTensor_equiv F T).choose_spec
  let translateLin : B(T) →ₗ[ℂ] B(T) :=
    { toFun := schwartzBruhatUnitTranslate (singleFinitePlaceIdele T hvT π)
      map_add' := fun _ _ ↦ by ext x; rfl
      map_smul' := fun _ _ ↦ by ext x; rfl }
  let L₁ : B(S) →ₗ[ℂ] B(T) :=
    (sAdelePrincipalValue F (Finset.singleton_subset_iff.mpr hvT)).comp (Π(hST))
  let L₂ : B(S) →ₗ[ℂ] B(T) := Π(hST) - translateLin.comp (Π(hST))
  suffices hL : L₁ = L₂ from DFunLike.congr_fun hL f₀
  refine sLocalAbsolutePW_tensor_ext eS.toLinearEquiv.toLinearMap eS.surjective L₁ L₂ fun a b ↦ ?_
  let extend : ∀ w : T, SchwartzBruhat (Multiplicative (w.1.adicCompletion F)) :=
    fun w ↦ if hw : w.1 ∈ S then b ⟨w.1, hw⟩ else finiteStandardGaussian_prev w.1 1
  have hExt : ∀ (w : T), w.1 ∉ S → ∀ y : w.1.adicCompletion F,
      extend w (Multiplicative.ofAdd y) =
        (HeightOneSpectrum.adicCompletionIntegers F w.1 : Set (w.1.adicCompletion F)).indicator
          (fun _ ↦ 1) y := by
    intro w hw y
    change (dite (w.1 ∈ S) (fun hw' ↦ b ⟨w.1, hw'⟩)
      (fun _ ↦ finiteStandardGaussian_prev w.1 1)) (Multiplicative.ofAdd y) = _
    split_ifs
    change finiteStandardGaussianValue_prev w.1 1 y = _
    unfold finiteStandardGaussianValue_prev
    simp
  have heS_ext : ∀ x : SAdeleRing F S,
      eS (TensorProduct.tmul ℂ a (PiTensorProduct.tprod ℂ b)) (Multiplicative.ofAdd x) =
        a (Multiplicative.ofAdd x.1) *
          ∏ w : S, extend ⟨w.1, hST w.2⟩ (Multiplicative.ofAdd (x.2 w)) := by
    intro x
    refine (heS a b x).trans (congrArg _ (Finset.prod_congr rfl fun w _ ↦ ?_))
    have hbw : extend ⟨w.1, hST w.2⟩ = b w := by
      change (dite (w.1 ∈ S) (fun hw' ↦ b ⟨w.1, hw'⟩) (fun _ ↦ finiteStandardGaussian_prev w.1 1)) = b w
      split_ifs with h
      · rfl
      · exact False.elim (h w.2)
    rw [hbw]
  have hPi : Π(hST) (eS (TensorProduct.tmul ℂ a (PiTensorProduct.tprod ℂ b))) =
      eT (TensorProduct.tmul ℂ a (PiTensorProduct.tprod ℂ extend)) := by
    ext x
    change (Π(hST) (eS (TensorProduct.tmul ℂ a (PiTensorProduct.tprod ℂ b)))) (Multiplicative.ofAdd x.toAdd) =
      (eT (TensorProduct.tmul ℂ a (PiTensorProduct.tprod ℂ extend))) (Multiplicative.ofAdd x.toAdd)
    exact (sAdeleSchwartzTransition_pure F hST a extend hExt _ heS_ext x.toAdd).trans
      (heT a extend x.toAdd).symm
  refine Eq.trans (congrArg (sAdelePrincipalValue F (Finset.singleton_subset_iff.mpr hvT)) hPi) ?_
  refine Eq.trans (sAdelePrincipalValue_tmul (Finset.singleton_subset_iff.mpr hvT) a extend) ?_
  refine Eq.trans ?_ (congrArg (fun z ↦ z - schwartzBruhatUnitTranslate (singleFinitePlaceIdele T hvT π) z) hPi).symm
  ext x
  have heL := heT a (fun w : T ↦
    if w.1 ∈ ({v} : Finset V) then finitePlacePrincipalValue w.1 (extend w) else extend w) x.toAdd
  have heR := heT a extend x.toAdd
  have heR_shift := heT a extend
    ((↑((singleFinitePlaceIdele T hvT π)⁻¹) : SAdeleRing F T) * x.toAdd)
  change eT (TensorProduct.tmul ℂ a (PiTensorProduct.tprod ℂ fun w ↦
      if w.1 ∈ ({v} : Finset V) then finitePlacePrincipalValue w.1 (extend w) else extend w))
      (Multiplicative.ofAdd x.toAdd) =
    eT (TensorProduct.tmul ℂ a (PiTensorProduct.tprod ℂ extend)) (Multiplicative.ofAdd x.toAdd) -
      (schwartzBruhatUnitTranslate (singleFinitePlaceIdele T hvT π)
        (eT (TensorProduct.tmul ℂ a (PiTensorProduct.tprod ℂ extend)))) (Multiplicative.ofAdd x.toAdd)
  have hshift_eval :
      (schwartzBruhatUnitTranslate (singleFinitePlaceIdele T hvT π)
        (eT (TensorProduct.tmul ℂ a (PiTensorProduct.tprod ℂ extend))))
        (Multiplicative.ofAdd x.toAdd) =
      a (Multiplicative.ofAdd x.toAdd.1) *
        ∏ w : T, extend w (Multiplicative.ofAdd
          (((↑((singleFinitePlaceIdele T hvT π)⁻¹) : SAdeleRing F T) * x.toAdd).2 w)) := by
    rw [schwartzBruhatUnitTranslate_apply]
    change eT (TensorProduct.tmul ℂ a (PiTensorProduct.tprod ℂ extend))
      (Multiplicative.ofAdd ((↑((singleFinitePlaceIdele T hvT π)⁻¹) : SAdeleRing F T) * x.toAdd)) = _
    refine heR_shift.trans ?_
    simp [singleFinitePlaceIdele]
  refine heL.trans (Eq.trans ?_ (congrArg₂ (· - ·) heR hshift_eval).symm)
  let vT : T := ⟨v, hvT⟩
  have hv_eq : extend vT = finiteStandardGaussian_prev v 1 := by
    change (dite (vT.1 ∈ S) (fun hw' ↦ b ⟨vT.1, hw'⟩)
      (fun _ ↦ finiteStandardGaussian_prev vT.1 1)) = finiteStandardGaussian_prev v 1
    split_ifs with h
    · exact False.elim (hvS h)
    · rfl
  have hprodL :
      (∏ w : T, (if w.1 ∈ ({v} : Finset V) then finitePlacePrincipalValue w.1 (extend w) else extend w)
          (Multiplicative.ofAdd (x.toAdd.2 w))) =
      (finitePlacePrincipalValue v (finiteStandardGaussian_prev v 1) (Multiplicative.ofAdd (x.toAdd.2 vT))) *
        ∏ w ∈ Finset.univ.erase vT, extend w (Multiplicative.ofAdd (x.toAdd.2 w)) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ vT)]
    refine congrArg₂ (· * ·) ?_ (Finset.prod_congr rfl fun w hw ↦ ?_)
    · simp [vT, hv_eq]
    · have hw_ne : w.1 ≠ v := fun h ↦ (Finset.mem_erase.mp hw).1 (Subtype.ext h)
      simp [hw_ne]
  have hprodR1 :
      (∏ w : T, extend w (Multiplicative.ofAdd (x.toAdd.2 w))) =
      finiteStandardGaussian_prev v 1 (Multiplicative.ofAdd (x.toAdd.2 vT)) *
        ∏ w ∈ Finset.univ.erase vT, extend w (Multiplicative.ofAdd (x.toAdd.2 w)) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ vT), hv_eq]
  have hprodR2 :
      (∏ w : T, extend w (Multiplicative.ofAdd
          (((↑((singleFinitePlaceIdele T hvT π)⁻¹) : SAdeleRing F T) * x.toAdd).2 w))) =
      finiteStandardGaussian_prev v 1 (Multiplicative.ofAdd ((↑π⁻¹ : v.adicCompletion F) * x.toAdd.2 vT)) *
        ∏ w ∈ Finset.univ.erase vT, extend w (Multiplicative.ofAdd (x.toAdd.2 w)) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ vT)]
    refine congrArg₂ (· * ·) ?_ (Finset.prod_congr rfl fun w hw ↦ ?_)
    · simp [vT, hv_eq, singleFinitePlaceIdele]
    · have hw_ne : w.1 ≠ v := fun h ↦ (Finset.mem_erase.mp hw).1 (Subtype.ext h)
      simp [singleFinitePlaceIdele, hw_ne]
  have hpv := congrArg
    (fun g : SchwartzBruhat (Multiplicative (v.adicCompletion F)) ↦
      g (Multiplicative.ofAdd (x.toAdd.2 vT)))
    (sLocalAbsolutePW_pv_gaussian v π hπ)
  have hpv_shift :
      (schwartzBruhatUnitTranslate π (finiteStandardGaussian_prev v 1)) (Multiplicative.ofAdd (x.toAdd.2 vT)) =
      finiteStandardGaussian_prev v 1 (Multiplicative.ofAdd ((↑π⁻¹ : v.adicCompletion F) * x.toAdd.2 vT)) := by
    rw [schwartzBruhatUnitTranslate_apply]
  change finitePlacePrincipalValue v (finiteStandardGaussian_prev v 1) (Multiplicative.ofAdd (x.toAdd.2 vT)) =
    finiteStandardGaussian_prev v 1 (Multiplicative.ofAdd (x.toAdd.2 vT)) -
      (schwartzBruhatUnitTranslate π (finiteStandardGaussian_prev v 1)) (Multiplicative.ofAdd (x.toAdd.2 vT)) at hpv
  rw [hpv_shift] at hpv
  rw [hprodL, hprodR1, hprodR2]
  change a (Multiplicative.ofAdd x.toAdd.1) *
      (finitePlacePrincipalValue v (finiteStandardGaussian_prev v 1) (Multiplicative.ofAdd (x.toAdd.2 vT)) * _) =
    a (Multiplicative.ofAdd x.toAdd.1) *
      (finiteStandardGaussian_prev v 1 (Multiplicative.ofAdd (x.toAdd.2 vT)) * _) -
    a (Multiplicative.ofAdd x.toAdd.1) *
      (finiteStandardGaussian_prev v 1 (Multiplicative.ofAdd ((↑π⁻¹ : v.adicCompletion F) * x.toAdd.2 vT)) * _)
  rw [hpv]
  ring

private theorem sLocalAbsolutePW_pv_empty (h : (∅ : Finset V) ⊆ T) (χ : PontryaginDual J₁(T)) :
    PV(h, χ) = LinearMap.id := by
  apply LinearMap.ext
  intro g
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ g
  change PV(h, χ) (Submodule.Quotient.mk f) = Submodule.Quotient.mk f
  rw [sLocalHomogeneousThetaPrincipalValue_mk]
  congr 1
  suffices hlin : sAdelePrincipalValue F h = LinearMap.id from DFunLike.congr_fun hlin f
  let eT := (sAdeleSchwartz_inductiveTensor_equiv F T).choose
  refine sLocalAbsolutePW_tensor_ext eT.toLinearEquiv.toLinearMap eT.surjective
    (sAdelePrincipalValue F h) LinearMap.id fun a b ↦ ?_
  refine (sAdelePrincipalValue_tmul h a b).trans ?_
  simp only [Finset.notMem_empty, ↓reduceIte]
  rfl

private theorem sLocalAbsolutePW_pv_insert (R' : Finset V) (v : V) (hv : v ∉ R')
    (hRT : insert v R' ⊆ T) (χ : PontryaginDual J₁(T)) :
    PV(hRT, χ) =
      (PV(Finset.singleton_subset_iff.mpr (hRT (Finset.mem_insert_self v R')), χ)).comp
        (PV((Finset.subset_insert v R').trans hRT, χ)) := by
  apply LinearMap.ext
  intro g
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ g
  change PV(hRT, χ) (Submodule.Quotient.mk f) =
    PV(Finset.singleton_subset_iff.mpr (hRT (Finset.mem_insert_self v R')), χ)
      (PV((Finset.subset_insert v R').trans hRT, χ) (Submodule.Quotient.mk f))
  rw [sLocalHomogeneousThetaPrincipalValue_mk, sLocalHomogeneousThetaPrincipalValue_mk,
    sLocalHomogeneousThetaPrincipalValue_mk]
  congr 1
  let hvSub : ({v} : Finset V) ⊆ T := Finset.singleton_subset_iff.mpr (hRT (Finset.mem_insert_self v R'))
  let hR₀T : R' ⊆ T := (Finset.subset_insert v R').trans hRT
  suffices hlin : sAdelePrincipalValue F hRT =
      (sAdelePrincipalValue F hvSub).comp (sAdelePrincipalValue F hR₀T) from
    DFunLike.congr_fun hlin f
  let eT := (sAdeleSchwartz_inductiveTensor_equiv F T).choose
  refine sLocalAbsolutePW_tensor_ext eT.toLinearEquiv.toLinearMap eT.surjective
    (sAdelePrincipalValue F hRT) ((sAdelePrincipalValue F hvSub).comp (sAdelePrincipalValue F hR₀T))
    fun a b ↦ ?_
  refine (sAdelePrincipalValue_tmul hRT a b).trans ?_
  refine Eq.trans ?_ (congrArg (sAdelePrincipalValue F hvSub) (sAdelePrincipalValue_tmul hR₀T a b)).symm
  refine Eq.trans ?_ (sAdelePrincipalValue_tmul hvSub a _).symm
  congr 2
  refine congrArg (PiTensorProduct.tprod ℂ) (funext fun w ↦ ?_)
  by_cases hwv : w.1 = v
  · simp [hwv, hv]
  · simp [hwv]

private theorem sLocalAbsolutePW_unitTranslate_polar (u : (SAdeleRing F T)ˣ) (g : B(T))
    (hg : g ∈ Z₀(T)) : schwartzBruhatUnitTranslate u g ∈ Z₀(T) := by
  obtain ⟨h0, h1⟩ := (mem_sAdelePolarSubspace _).mp hg
  obtain ⟨b, hb⟩ := sLocalAbsolutePW_translate_fourier (F := F) u
  refine (mem_sAdelePolarSubspace _).mpr ⟨?_, ?_⟩
  · change schwartzBruhatUnitTranslate u g (Multiplicative.ofAdd 0) = 0
    rw [schwartzBruhatUnitTranslate_apply, mul_zero]
    exact h0
  · rw [hb g 0, mul_zero]
    exact mul_eq_zero_of_right _ h1

private theorem sLocalAbsolutePW_quotient_unitTranslate (χ : PontryaginDual J₁(T))
    (u : (SAdeleRing F T)ˣ) (hu : (QuotientGroup.mk u : J(T)) ∈ J₁(T)) (f : B(T)) :
    q(T, χ) (schwartzBruhatUnitTranslate u f) =
      (χ ⟨QuotientGroup.mk u, hu⟩ : ℂ) • q(T, χ) f := by
  let g₀ : J₁(T) := ⟨QuotientGroup.mk u, hu⟩
  let c : ℂ := ((χ g₀ : Circle) : ℂ)
  change (LinearMap.ker (sLocalHomogeneousAdelicTheta F T χ)).mkQ
      (schwartzBruhatUnitTranslate u f) =
    c • (LinearMap.ker (sLocalHomogeneousAdelicTheta F T χ)).mkQ f
  refine Eq.trans ?_ (Submodule.Quotient.mk_smul (LinearMap.ker (sLocalHomogeneousAdelicTheta F T χ)) c f)
  change Submodule.Quotient.mk (schwartzBruhatUnitTranslate u f) = Submodule.Quotient.mk (c • f)
  rw [Submodule.Quotient.eq, LinearMap.mem_ker, map_sub, map_smul,
    sLocalHomogeneousTheta_unitTranslate χ g₀ u rfl f, sub_self]

private theorem sLocalAbsolutePW_principalValue_singleton
    (hST : S ⊆ T) (hPic : PicTrivial) (v : V) (hvS : v ∉ S) (hvT : v ∈ T)
    (χ : PontryaginDual J₁(T)) (Y : ℝ) (hY : 0 < Y) :
    (absPW(hST, Y, χ)).map (PV(Finset.singleton_subset_iff.mpr hvT, χ)) ≤
      absPW(hST, (v.asIdeal.absNorm : ℝ) * Y, χ) := by
  have hcl : IsClosed (absPW(hST, (v.asIdeal.absNorm : ℝ) * Y, χ) : Set Θ(T, χ)) := by
    unfold sLocalAbsolutePW
    exact Submodule.isClosed_topologicalClosure _
  refine Submodule.map_le_iff_le_comap.mpr (Submodule.topologicalClosure_minimal _ ?_
    (hcl.preimage (sLocalHomogeneousThetaPrincipalValue_isClosedEmbedding _ χ).continuous))
  rintro _ ⟨f, ⟨hf_test, hf_Z⟩, rfl⟩
  obtain ⟨f₀, rfl, hf₀⟩ := (mem_sLocalPWCompactTests hST (sLocalPWBox S Y) f).mp hf_test
  change PV(Finset.singleton_subset_iff.mpr hvT, χ) (Submodule.Quotient.mk (Π(hST) f₀)) ∈
    absPW(hST, (v.asIdeal.absNorm : ℝ) * Y, χ)
  rw [sLocalHomogeneousThetaPrincipalValue_mk]
  obtain ⟨ξ, hξ_v, hξ_other⟩ := sLocalAbsolutePW_picTrivial_uniformizer hPic v hvS
  let πv : (v.adicCompletion F)ˣ := Units.map (algebraMap F (v.adicCompletion F)).toMonoidHom ξ
  have hπv : (Valued.v : Valuation (v.adicCompletion F) _).IsUniformizer πv.val := by
    rw [Valuation.IsUniformizer.iff,
      congrArg Units.val (Valuation.IsRankOneDiscrete.generator_eq_exp_neg_one_of_surjective
        (v.valuedAdicCompletion_surjective F))]
    exact (HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v (ξ : F)).trans hξ_v
  let πT := singleFinitePlaceIdele T hvT πv
  rw [sLocalAbsolutePW_pv_singleton_transition hST hvS hvT πv hπv f₀]
  change q(T, χ) (Π(hST) f₀ - schwartzBruhatUnitTranslate πT (Π(hST) f₀)) ∈
    absPW(hST, (v.asIdeal.absNorm : ℝ) * Y, χ)
  rw [map_sub]
  refine Submodule.sub_mem _ ?_ ?_
  · have h1le : (1 : ℝ) ≤ (v.asIdeal.absNorm : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp v.ne_bot)
    have hY_le : Y ≤ (v.asIdeal.absNorm : ℝ) * Y := le_mul_of_one_le_left hY.le h1le
    exact sLocalAbsolutePW_mono hST hY_le _ _ (sLocalAbsolutePW_mk_mem hST Y _ χ f₀ hf₀ hf_Z)
  · have hξ_memT : (ξ : F) ∈ (T : Set V).integer F := by
      intro w hw
      have hwS : w ∉ S := fun h ↦ hw (hST h)
      have hwv : w ≠ v := fun h ↦ hw (h ▸ hvT)
      rw [hξ_other w hwS hwv]
    have hξinv_memT : (ξ⁻¹ : F) ∈ (T : Set V).integer F := by
      intro w hw
      have hwS : w ∉ S := fun h ↦ hw (hST h)
      have hwv : w ≠ v := fun h ↦ hw (h ▸ hvT)
      change w.valuation F (ξ : F)⁻¹ ≤ 1
      rw [map_inv₀, hξ_other w hwS hwv, inv_one]
    let u₀ : ((T : Set V).integer F)ˣ :=
      { val := ⟨ξ, hξ_memT⟩
        inv := ⟨ξ⁻¹, hξinv_memT⟩
        val_inv := Subtype.ext (mul_inv_cancel₀ ξ.ne_zero)
        inv_val := Subtype.ext (inv_mul_cancel₀ ξ.ne_zero) }
    let ξ₀_T : (SAdeleRing F T)ˣ :=
      Units.map ((adeleProjection F T).comp (integralAdelesOutside F T).subtype).toMonoidHom
        (Units.map (integralAdeleDiagonal F T).toMonoidHom u₀)
    have hξ₀_norm : sIdeleNorm F T ξ₀_T = 1 :=
      (sIdeleNorm_spec (F := F) (S := T)).2 ⟨u₀, rfl⟩
    have hξ₀_quot : (QuotientGroup.mk ξ₀_T : J(T)) = 1 :=
      (sIdeleQuotient_mk_eq_one (F := F) (S := T) ξ₀_T).mpr ⟨u₀, rfl⟩
    let w₀ : InfinitePlace F := Classical.arbitrary (InfinitePlace F)
    have hq_pos : 0 < v.asIdeal.absNorm :=
      Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp v.ne_bot)
    let qNN : ℝ≥0ˣ := Units.mk0 (v.asIdeal.absNorm : ℝ≥0) (Nat.cast_ne_zero.mpr hq_pos.ne')
    let x₀ : w₀.Completionˣ := infinitePlaceRealPower F w₀ (w₀.mult : ℝ)⁻¹ qNN
    have hx₀_norm : ‖(x₀ : w₀.Completion)‖ ^ w₀.mult = (v.asIdeal.absNorm : ℝ) := by
      have hx : ‖(x₀ : w₀.Completion)‖ = (v.asIdeal.absNorm : ℝ) ^ (w₀.mult : ℝ)⁻¹ := by
        rw [← (InfinitePlace.Completion.isometry_extensionEmbedding w₀).norm_map_of_map_zero
          (map_zero _) (x₀ : w₀.Completion)]
        change ‖InfinitePlace.Completion.extensionEmbedding w₀
          (infinitePlaceRealPower F w₀ (w₀.mult : ℝ)⁻¹ qNN).val‖ = _
        rw [infinitePlaceRealPower_apply, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg qNN.val.coe_nonneg _)]
        simp [qNN]
      rw [hx, ← Real.rpow_mul_natCast (Nat.cast_nonneg _), inv_mul_cancel₀ w₀.mult_coe_ne_zero,
        Real.rpow_one]
    let tInf : (InfiniteAdeleRing F)ˣ :=
      { val := fun w ↦ if h : w = w₀ then h ▸ (x₀ : w₀.Completion) else 1
        inv := fun w ↦ if h : w = w₀ then h ▸ ((x₀⁻¹ : w₀.Completionˣ) : w₀.Completion) else 1
        val_inv := funext fun w ↦ by
          rw [Pi.mul_apply, Pi.one_apply]
          split_ifs with h
          · subst h; simp
          · exact mul_one 1
        inv_val := funext fun w ↦ by
          rw [Pi.mul_apply, Pi.one_apply]
          split_ifs with h
          · subst h; simp
          · exact mul_one 1 }
    let tS : (SAdeleRing F S)ˣ :=
      { val := (tInf.val, 1)
        inv := (tInf.inv, 1)
        val_inv := Prod.ext tInf.val_inv (one_mul _)
        inv_val := Prod.ext tInf.inv_val (one_mul _) }
    let tT : (SAdeleRing F T)ˣ :=
      { val := (tInf.val, 1)
        inv := (tInf.inv, 1)
        val_inv := Prod.ext tInf.val_inv (one_mul _)
        inv_val := Prod.ext tInf.inv_val (one_mul _) }
    let f₂ : B(S) := schwartzBruhatUnitTranslate (tS⁻¹) f₀
    have hf₂_band : inBand(sLocalPWBox S ((v.asIdeal.absNorm : ℝ) * Y), f₂) := by
      obtain ⟨b, hb⟩ := sLocalAbsolutePW_translate_fourier (F := F) (tS⁻¹)
      let e : Multiplicative (SAdeleRing F S) ≃ₜ Multiplicative (SAdeleRing F S) :=
        { toFun := fun z ↦ Multiplicative.ofAdd ((↑(tS⁻¹) : SAdeleRing F S) * z.toAdd)
          invFun := fun z ↦ Multiplicative.ofAdd ((↑tS : SAdeleRing F S) * z.toAdd)
          left_inv := fun z ↦ by
            change Multiplicative.ofAdd ((↑tS : SAdeleRing F S) * ((↑(tS⁻¹) : SAdeleRing F S) * z.toAdd)) = z
            rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
            rfl
          right_inv := fun z ↦ by
            change Multiplicative.ofAdd ((↑(tS⁻¹) : SAdeleRing F S) * ((↑tS : SAdeleRing F S) * z.toAdd)) = z
            rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
            rfl
          continuous_toFun := continuous_const_mul (M := SAdeleRing F S) _
          continuous_invFun := continuous_const_mul (M := SAdeleRing F S) _ }
      let ψ : Multiplicative (SAdeleRing F S) → ℂ := sAdeleSchwartzFourier f₂
      let φ : Multiplicative (SAdeleRing F S) → ℂ := sAdeleSchwartzFourier f₀
      have hψ : ∀ x, ψ x = ((b : ℝ) : ℂ) * φ (e x) := fun x ↦ by
        change sAdeleSchwartzFourier (schwartzBruhatUnitTranslate (tS⁻¹) f₀)
          (Multiplicative.ofAdd x.toAdd) = _
        rw [hb f₀ x.toAdd]
        rfl
      have htsup : tsupport ψ ⊆ e ⁻¹' tsupport φ := by
        refine closure_minimal (fun x hx ↦ subset_tsupport φ ?_)
          ((isClosed_tsupport φ).preimage e.continuous)
        intro h0
        apply hx
        rw [hψ x, h0, mul_zero]
      have hcomp_pre : IsCompact (e ⁻¹' tsupport φ) := by
        have himg : e ⁻¹' tsupport φ = e.symm '' tsupport φ := by
          ext z
          simp [e.symm_apply_eq]
        rw [himg]
        exact hf₀.1.isCompact.image e.symm.continuous
      have hcomp_ψ : HasCompactSupport ψ :=
        hcomp_pre.of_isClosed_subset (isClosed_tsupport ψ) htsup
      refine ⟨hcomp_ψ, htsup.trans ?_⟩
      intro x hx
      have hy : (e x).toAdd ∈ sLocalPWBox S Y := hf₀.2 hx
      have hx_eq : x.toAdd = (↑tS : SAdeleRing F S) * (e x).toAdd := by
        change x.toAdd = (↑tS : SAdeleRing F S) * ((↑(tS⁻¹) : SAdeleRing F S) * x.toAdd)
        rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
      rw [Set.mem_preimage, hx_eq]
      refine ⟨fun w ↦ ?_, fun u ↦ ?_⟩
      · change ‖tS.val.1 w * (e x).toAdd.1 w‖ ^ w.mult ≤ (v.asIdeal.absNorm : ℝ) * Y
        rw [norm_mul, mul_pow]
        by_cases hw : w = w₀
        · subst hw
          have ht_w : ‖tS.val.1 w₀‖ ^ w₀.mult = (v.asIdeal.absNorm : ℝ) := by
            have heq : tInf.val w₀ = (x₀ : w₀.Completion) := by
              change (if h : w₀ = w₀ then _ else 1) = _
              simp
            change ‖tInf.val w₀‖ ^ w₀.mult = _
            rw [heq]
            exact hx₀_norm
          rw [ht_w]
          exact mul_le_mul_of_nonneg_left (hy.1 w₀) (Nat.cast_nonneg _)
        · have ht_w : ‖tS.val.1 w‖ ^ w.mult = 1 := by
            have heq : tInf.val w = 1 := by
              change (if h : w = w₀ then _ else 1) = 1
              simp [hw]
            change ‖tInf.val w‖ ^ w.mult = 1
            rw [heq, norm_one, one_pow]
          rw [ht_w, one_mul]
          have h1le : (1 : ℝ) ≤ (v.asIdeal.absNorm : ℝ) := by exact_mod_cast hq_pos
          exact (hy.1 w).trans (le_mul_of_one_le_left hY.le h1le)
      · change ‖(tS.val.2 u) * (e x).toAdd.2 u‖ ≤ (v.asIdeal.absNorm : ℝ) * Y
        have ht_u : tS.val.2 u = 1 := rfl
        rw [ht_u, one_mul]
        have h1le : (1 : ℝ) ≤ (v.asIdeal.absNorm : ℝ) := by exact_mod_cast hq_pos
        exact (hy.2 u).trans (le_mul_of_one_le_left hY.le h1le)
    have hPi_f₂ : Π(hST) f₂ = schwartzBruhatUnitTranslate (tT⁻¹) (Π(hST) f₀) := by
      ext x
      rw [show x = Multiplicative.ofAdd x.toAdd from rfl, sAdeleSchwartzTransition_apply,
        schwartzBruhatUnitTranslate_apply]
      change (if ∀ w : T, w.1 ∉ S → x.toAdd.2 w ∈ w.1.adicCompletionIntegers F then
          f₂ (Multiplicative.ofAdd (x.toAdd.1, fun w : S ↦ x.toAdd.2 ⟨w.1, hST w.2⟩)) else 0) =
        (Π(hST) f₀) (Multiplicative.ofAdd ((↑(tT⁻¹)⁻¹ : SAdeleRing F T) * x.toAdd))
      rw [inv_inv, sAdeleSchwartzTransition_apply]
      have hfin : ((↑tT : SAdeleRing F T) * x.toAdd).2 = x.toAdd.2 := by
        ext w
        simp [tT]
      have hmem_iff :
          (∀ w : T, w.1 ∉ S → x.toAdd.2 w ∈ w.1.adicCompletionIntegers F) ↔
          (∀ w : T, w.1 ∉ S → ((↑tT : SAdeleRing F T) * x.toAdd).2 w ∈ w.1.adicCompletionIntegers F) := by
        simp [hfin]
      by_cases hcond : ∀ w : T, w.1 ∉ S → x.toAdd.2 w ∈ w.1.adicCompletionIntegers F
      · rw [ite_eq_left hcond, ite_eq_left (hmem_iff.mp hcond), schwartzBruhatUnitTranslate_apply]
        change f₀ (Multiplicative.ofAdd ((↑(tS⁻¹)⁻¹ : SAdeleRing F S) * (x.toAdd.1, fun w : S ↦ x.toAdd.2 ⟨w.1, hST w.2⟩))) =
          f₀ (Multiplicative.ofAdd (((↑tT : SAdeleRing F T) * x.toAdd).1, fun w : S ↦ ((↑tT : SAdeleRing F T) * x.toAdd).2 ⟨w.1, hST w.2⟩))
        rw [inv_inv]
        congr 2
      · rw [ite_eq_right hcond, ite_eq_right (mt hmem_iff.mpr hcond)]
    have hf₂_Z : Π(hST) f₂ ∈ Z₀(T) := by
      rw [hPi_f₂]
      exact sLocalAbsolutePW_unitTranslate_polar (tT⁻¹) (Π(hST) f₀) hf_Z
    let aT : (SAdeleRing F T)ˣ :=
      { val := (tInf.inv * ξ₀_T.val.1,
          fun w : T ↦ if w.1 = v then 1 else ξ₀_T.val.2 w)
        inv := (tInf.val * ξ₀_T.inv.1,
          fun w : T ↦ if w.1 = v then 1 else ξ₀_T.inv.2 w)
        val_inv := Prod.ext (funext fun w ↦ by
          have hξ := congrFun (Prod.ext_iff.mp ξ₀_T.val_inv).1 w
          have ht := congrFun tInf.inv_val w
          rw [Prod.fst_mul, Pi.mul_apply, Prod.fst_one, Pi.one_apply] at hξ
          rw [Pi.mul_apply, Pi.one_apply] at ht
          change (tInf.inv w * ξ₀_T.val.1 w) * (tInf.val w * ξ₀_T.inv.1 w) = 1
          calc
            tInf.inv w * ξ₀_T.val.1 w * (tInf.val w * ξ₀_T.inv.1 w)
                = (tInf.inv w * tInf.val w) * (ξ₀_T.val.1 w * ξ₀_T.inv.1 w) := by ring
            _ = 1 * 1 := by rw [ht, hξ]
            _ = 1 := one_mul 1) (funext fun w ↦ by
          have hξ := congrFun (Prod.ext_iff.mp ξ₀_T.val_inv).2 w
          rw [Prod.snd_mul, Pi.mul_apply, Prod.snd_one, Pi.one_apply] at hξ ⊢
          change (if w.1 = v then 1 else ξ₀_T.val.2 w) *
              (if w.1 = v then 1 else ξ₀_T.inv.2 w) = 1
          split_ifs
          · exact one_mul 1
          · exact hξ)
        inv_val := Prod.ext (funext fun w ↦ by
          have hξ := congrFun (Prod.ext_iff.mp ξ₀_T.inv_val).1 w
          have ht := congrFun tInf.val_inv w
          rw [Prod.fst_mul, Pi.mul_apply, Prod.fst_one, Pi.one_apply] at hξ
          rw [Pi.mul_apply, Pi.one_apply] at ht
          change (tInf.val w * ξ₀_T.inv.1 w) * (tInf.inv w * ξ₀_T.val.1 w) = 1
          calc
            tInf.val w * ξ₀_T.inv.1 w * (tInf.inv w * ξ₀_T.val.1 w)
                = (tInf.val w * tInf.inv w) * (ξ₀_T.inv.1 w * ξ₀_T.val.1 w) := by ring
            _ = 1 * 1 := by rw [ht, hξ]
            _ = 1 := one_mul 1) (funext fun w ↦ by
          have hξ := congrFun (Prod.ext_iff.mp ξ₀_T.inv_val).2 w
          rw [Prod.snd_mul, Pi.mul_apply, Prod.snd_one, Pi.one_apply] at hξ ⊢
          change (if w.1 = v then 1 else ξ₀_T.inv.2 w) *
              (if w.1 = v then 1 else ξ₀_T.val.2 w) = 1
          split_ifs
          · exact one_mul 1
          · exact hξ) }
    have haT_mul : aT * πT = ξ₀_T * tT⁻¹ := by
      apply Units.ext
      apply Prod.ext
      · funext w
        change tInf.inv w * ξ₀_T.val.1 w * 1 = ξ₀_T.val.1 w * tInf.inv w
        ring
      · funext w
        change (if w.1 = v then 1 else ξ₀_T.val.2 w) *
            (if h : w.1 = v then h ▸ (πv : v.adicCompletion F) else 1) =
          ξ₀_T.val.2 w * 1
        by_cases hwv : w.1 = v
        · simp only [hwv, ↓reduceIte, one_mul, mul_one]
          rcases w with ⟨wval, hwT⟩
          dsimp at hwv
          subst hwv
          rfl
        · simp [hwv]
    have haT_norm : sIdeleNorm F T aT = 1 := by
      apply Units.ext
      apply NNReal.eq
      have hξ_eq : (sIdeleNorm F T ξ₀_T : ℝ) = 1 := by
        rw [hξ₀_norm]
        rfl
      have hnorm_formula (u : (SAdeleRing F T)ˣ) :
          ((sIdeleNorm F T u : ℝ≥0) : ℝ) =
            (∏ w : InfinitePlace F, ‖u.val.1 w‖ ^ w.mult) * ∏ w : T, ‖u.val.2 w‖ := by
        simp [sIdeleNorm]
      have hprod_inf :
          (∏ w : InfinitePlace F, ‖aT.val.1 w‖ ^ w.mult) =
            (v.asIdeal.absNorm : ℝ)⁻¹ * ∏ w : InfinitePlace F, ‖ξ₀_T.val.1 w‖ ^ w.mult := by
        have heq : (∏ w : InfinitePlace F, ‖aT.val.1 w‖ ^ w.mult) =
            ∏ w : InfinitePlace F, (‖tInf.inv w‖ ^ w.mult * ‖ξ₀_T.val.1 w‖ ^ w.mult) := by
          refine Finset.prod_congr rfl fun w _ ↦ ?_
          change ‖tInf.inv w * ξ₀_T.val.1 w‖ ^ w.mult = _
          rw [norm_mul, mul_pow]
        rw [heq, Finset.prod_mul_distrib]
        congr 1
        rw [Finset.prod_eq_single_of_mem w₀ (Finset.mem_univ _)]
        · have hxinv : ‖tInf.inv w₀‖ ^ w₀.mult = (v.asIdeal.absNorm : ℝ)⁻¹ := by
            have hmul : ‖tInf.val w₀‖ ^ w₀.mult * ‖tInf.inv w₀‖ ^ w₀.mult = 1 := by
              rw [← mul_pow, ← norm_mul]
              have hv := congrFun tInf.val_inv w₀
              rw [Pi.mul_apply, Pi.one_apply] at hv
              rw [hv, norm_one, one_pow]
            have hval : ‖tInf.val w₀‖ ^ w₀.mult = (v.asIdeal.absNorm : ℝ) := by
              have heq : tInf.val w₀ = (x₀ : w₀.Completion) := by
                change (if h : w₀ = w₀ then _ else 1) = _
                simp
              change ‖tInf.val w₀‖ ^ w₀.mult = _
              rw [heq]
              exact hx₀_norm
            rw [hval] at hmul
            exact eq_inv_of_mul_eq_one_right hmul
          exact hxinv
        · intro w _ hw
          have heq : tInf.inv w = 1 := by
            change (if h : w = w₀ then _ else 1) = 1
            split_ifs with h
            · exact absurd h hw
            · rfl
          change ‖tInf.inv w‖ ^ w.mult = 1
          rw [heq, norm_one, one_pow]
      have hprod_fin :
          (∏ w : T, ‖aT.val.2 w‖) * (v.asIdeal.absNorm : ℝ)⁻¹ = ∏ w : T, ‖ξ₀_T.val.2 w‖ := by
        let vT : T := ⟨v, hvT⟩
        rw [← Finset.mul_prod_erase Finset.univ (fun w : T ↦ ‖aT.val.2 w‖) (Finset.mem_univ vT),
          ← Finset.mul_prod_erase Finset.univ (fun w : T ↦ ‖ξ₀_T.val.2 w‖) (Finset.mem_univ vT)]
        have ha_v : ‖aT.val.2 vT‖ = 1 := by simp [aT, vT]
        have hξ_vnorm : ‖ξ₀_T.val.2 vT‖ = (v.asIdeal.absNorm : ℝ)⁻¹ := by
          change ‖(πv : v.adicCompletion F)‖ = _
          exact norm_uniformizer_adicCompletion v πv.val hπv
        have hrest : (∏ w ∈ Finset.univ.erase vT, ‖aT.val.2 w‖) =
            ∏ w ∈ Finset.univ.erase vT, ‖ξ₀_T.val.2 w‖ := by
          refine Finset.prod_congr rfl fun w hw ↦ ?_
          have hwv : w.1 ≠ v := fun h ↦ (Finset.mem_erase.mp hw).1 (Subtype.ext h)
          simp [aT, hwv]
        rw [ha_v, one_mul, hξ_vnorm, hrest, mul_comm]
      rw [hnorm_formula aT, hprod_inf]
      calc
        ((v.asIdeal.absNorm : ℝ)⁻¹ * ∏ w : InfinitePlace F, ‖ξ₀_T.val.1 w‖ ^ w.mult) *
            ∏ w : T, ‖aT.val.2 w‖
            = (∏ w : InfinitePlace F, ‖ξ₀_T.val.1 w‖ ^ w.mult) *
              ((∏ w : T, ‖aT.val.2 w‖) * (v.asIdeal.absNorm : ℝ)⁻¹) := by ring
        _ = (∏ w : InfinitePlace F, ‖ξ₀_T.val.1 w‖ ^ w.mult) * ∏ w : T, ‖ξ₀_T.val.2 w‖ := by
          rw [hprod_fin]
        _ = ((sIdeleNorm F T ξ₀_T : ℝ≥0) : ℝ) := (hnorm_formula ξ₀_T).symm
        _ = 1 := hξ_eq
    have hshift_eq :
        schwartzBruhatUnitTranslate πT (Π(hST) f₀) =
          schwartzBruhatUnitTranslate (aT⁻¹) (schwartzBruhatUnitTranslate ξ₀_T (Π(hST) f₂)) := by
      ext x
      rw [show x = Multiplicative.ofAdd x.toAdd from rfl, schwartzBruhatUnitTranslate_apply,
        schwartzBruhatUnitTranslate_apply, schwartzBruhatUnitTranslate_apply, hPi_f₂,
        schwartzBruhatUnitTranslate_apply]
      refine congrArg (fun z ↦ (Π(hST) f₀) (Multiplicative.ofAdd z)) ?_
      have hunit_eq : πT⁻¹ = tT * ξ₀_T⁻¹ * aT := by
        refine inv_eq_iff_mul_eq_one.mpr ?_
        calc
          πT * (tT * ξ₀_T⁻¹ * aT) = (aT * πT) * (tT * ξ₀_T⁻¹) := by ac_rfl
          _ = (ξ₀_T * tT⁻¹) * (tT * ξ₀_T⁻¹) := by rw [haT_mul]
          _ = (ξ₀_T * ξ₀_T⁻¹) * (tT⁻¹ * tT) := by ac_rfl
          _ = 1 := by simp
      calc
        (↑(πT⁻¹) : SAdeleRing F T) * x.toAdd
            = (↑(tT * ξ₀_T⁻¹ * aT) : SAdeleRing F T) * x.toAdd := by rw [hunit_eq]
        _ = (↑(tT⁻¹)⁻¹ : SAdeleRing F T) *
              ((↑(ξ₀_T⁻¹) : SAdeleRing F T) * ((↑(aT⁻¹)⁻¹ : SAdeleRing F T) * x.toAdd)) := by
          simp only [inv_inv, Units.val_mul, mul_assoc]
    rw [hshift_eq]
    have haTinv_mem : (QuotientGroup.mk (aT⁻¹) : J(T)) ∈ J₁(T) := by
      change sIdeleQuotientNorm F T (QuotientGroup.mk (aT⁻¹)) = 1
      rw [sIdeleQuotientNorm_mk, map_inv, haT_norm, inv_one]
    have hξ₀_mem : (QuotientGroup.mk ξ₀_T : J(T)) ∈ J₁(T) := by
      change sIdeleQuotientNorm F T (QuotientGroup.mk ξ₀_T) = 1
      rw [sIdeleQuotientNorm_mk, hξ₀_norm]
    rw [sLocalAbsolutePW_quotient_unitTranslate χ (aT⁻¹) haTinv_mem,
      sLocalAbsolutePW_quotient_unitTranslate χ ξ₀_T hξ₀_mem]
    have hξ₁ : (⟨QuotientGroup.mk ξ₀_T, hξ₀_mem⟩ : J₁(T)) = 1 := Subtype.ext hξ₀_quot
    rw [hξ₁, map_one]
    simp only [Circle.coe_one, one_smul]
    exact Submodule.smul_mem _ _
      (sLocalAbsolutePW_mk_mem hST ((v.asIdeal.absNorm : ℝ) * Y) _ χ f₂ hf₂_band hf₂_Z)

private theorem sLocalAbsolutePW_principalValue_aux
    (hST : S ⊆ T) (hPic : PicTrivial) (R' : Finset V) :
    ∀ (hRT : R' ⊆ T), Disjoint S R' → ∀ (χ : PontryaginDual J₁(T)) (Y : ℝ), 0 < Y →
      (absPW(hST, Y, χ)).map (PV(hRT, χ)) ≤ absPW(hST, size(R') * Y, χ) := by
  induction R' using Finset.induction_on with
  | empty =>
    intro hRT _ χ Y _
    rw [sLocalAbsolutePW_pv_empty hRT χ, Submodule.map_id, Finset.prod_empty, one_mul]
  | @insert v R₀ hv ih =>
    intro hRT hRdis χ Y hY
    have hR₀T : R₀ ⊆ T := (Finset.subset_insert v R₀).trans hRT
    have hvT : v ∈ T := hRT (Finset.mem_insert_self v R₀)
    have hvS : v ∉ S := Finset.disjoint_right.mp hRdis (Finset.mem_insert_self v R₀)
    have hR₀dis : Disjoint S R₀ := hRdis.mono_right (Finset.subset_insert v R₀)
    have hR₀pos : 0 < size(R₀) := Finset.prod_pos fun w _ ↦ Nat.cast_pos.mpr
      (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp w.ne_bot))
    rw [sLocalAbsolutePW_pv_insert R₀ v hv hRT χ, Submodule.map_comp]
    refine (Submodule.map_mono (ih hR₀T hR₀dis χ Y hY)).trans ?_
    rw [Finset.prod_insert hv, mul_assoc]
    exact sLocalAbsolutePW_principalValue_singleton hST hPic v hvS hvT χ
      (size(R₀) * Y) (mul_pos hR₀pos hY)

end SLocalAbsolutePWPrincipalValue

/-- Paper: Proposition 8.4.3.2, pp. 474–475.
The finite principal value maps the zero-moment absolute level at X into the
absolute level at the product of the residue sizes times X. -/
theorem sLocalAbsolutePW_principalValue {S₀ : Finset (HeightOneSpectrum (𝓞 F))}
    (hST : S ⊆ T) (_hT : T = S ∪ S₀)
    (hRT : R ⊆ T) (_hR : R ⊆ S₀) (_hsatR : IsSaturatedPlaceSet (F := F) R)
    (_hdis : Disjoint S S₀) (_hsat : IsSaturatedPlaceSet (F := F) S₀) (_hPic : PicTrivial)
    (ω : PontryaginDual C₁) (hu : NormOneCharacterUnramifiedOutside ω S)
    (χ : PontryaginDual J₁(T)) (_hχ : χ = descend(hST, ω, hu))
    (X : ℝ) (_hX : 0 < X) :
    (absPW(hST, X, χ)).map (PV(hRT, χ)) ≤ absPW(hST, size(R) * X, χ) :=
  sLocalAbsolutePW_principalValue_aux hST _hPic R hRT (_hdis.mono_right _hR) χ X _hX

local notation "B∞" => SchwartzBruhat (Multiplicative (InfiniteAdeleRing F))
local notation "Bᵥ[" v "]" => SchwartzBruhat (Multiplicative (HeightOneSpectrum.adicCompletion F v))

-- The normalized unit integral on the integer indicator is its value at the
-- dilated point.
private theorem sLocalPW_integer_gaussian (v : V) (x : v.adicCompletion F) :
    finiteStandardGaussian_prev v 1 (Multiplicative.ofAdd x) =
      if Valued.v x ≤ 1 then 1 else 0 := by
  change finiteStandardGaussianValue_prev v 1 x = _
  have h : ∀ u ∈ (v.adicCompletionIntegers F).units, (1 : QuasiCharacter (v.adicCompletion F)ˣ) u = 1 :=
    fun u _ ↦ rfl
  rw [finiteStandardGaussianValue_prev, ite_eq_left h]
  change (v.adicCompletionIntegers F : Set (v.adicCompletion F)).indicator (fun _ ↦ (1 : ℂ)) x = _
  by_cases hx : Valued.v x ≤ 1
  · rw [Set.indicator_of_mem (show x ∈ v.adicCompletionIntegers F from hx), ite_eq_left hx]
  · rw [Set.indicator_of_notMem (show x ∉ v.adicCompletionIntegers F from hx), ite_eq_right hx]

private theorem sLocalPW_principalValue_gaussian (v : V) (x : v.adicCompletion F)
    (p : v.adicCompletion F)
    (hp : (Valued.v : Valuation (v.adicCompletion F) (WithZero (Multiplicative ℤ))).IsUniformizer p) :
    let π := Units.mk0 p hp.ne_zero
    finitePlacePrincipalValue v (finiteStandardGaussian_prev v 1) (Multiplicative.ofAdd x) =
      finiteStandardGaussian_prev v 1 (Multiplicative.ofAdd x) -
        finiteStandardGaussian_prev v 1 (Multiplicative.ofAdd ((↑π⁻¹ : v.adicCompletion F) * x)) := by
  intro π
  let K := v.adicCompletion F
  let U := (v.adicCompletionIntegers F).units
  let : MeasurableSpace Kˣ := borel _
  let : BorelSpace Kˣ := ⟨rfl⟩
  let μ := finiteLocalMultiplicativeTamagawaMeasure F v
  let z := (↑π⁻¹ : K) * x
  let g := finiteStandardGaussian_prev v 1
  have havg : (∫ u in U, g (Multiplicative.ofAdd ((↑u⁻¹ : K) * z)) ∂μ) =
      (μ.real U : ℂ) * g (Multiplicative.ofAdd z) := by
    calc
      _ = ∫ _u in U, g (Multiplicative.ofAdd z) ∂μ := by
        have hU : IsOpen (U : Set Kˣ) := Submonoid.isOpen_units (Valued.isOpen_valuationSubring _)
        apply MeasureTheory.setIntegral_congr_fun hU.measurableSet
        intro u hu
        have hv := HeightOneSpectrum.adicCompletionIntegers.mem_units_iff_valued_eq_one.mp (show u ∈ U from hu)
        have hui : Valued.v (↑u⁻¹ : K) = 1 := by rw [Units.val_inv_eq_inv_val, map_inv₀, hv, inv_one]
        dsimp only [g]
        rw [sLocalPW_integer_gaussian, sLocalPW_integer_gaussian, map_mul, hui, one_mul]
      _ = _ := by rw [MeasureTheory.setIntegral_const, Complex.real_smul]
  have hm : (μ.real U : ℂ) ≠ 0 := by
    exact_mod_cast (finitePlacePrincipalValue_integrable v π g (Multiplicative.ofAdd x)).1.ne'
  rw [finitePlacePrincipalValue_spec v π hp]
  change g (Multiplicative.ofAdd x) - (μ.real U : ℂ)⁻¹ *
    (∫ u in U, g (Multiplicative.ofAdd ((↑u⁻¹ : K) * z)) ∂μ) = _
  rw [havg, inv_mul_cancel_left₀ hm]

private def sLocalPW_singlePlaceUnit (v : T) (π : (v.val.adicCompletion F)ˣ) :
    (SAdeleRing F T)ˣ where
  val := (1, Pi.mulSingle (M := fun w : T ↦ w.val.adicCompletion F) v (π : v.val.adicCompletion F))
  inv := (1, Pi.mulSingle (M := fun w : T ↦ w.val.adicCompletion F) v (↑π⁻¹ : v.val.adicCompletion F))
  val_inv := Prod.ext (one_mul _) (funext fun w ↦ by
    change Pi.mulSingle (M := fun w : T ↦ w.val.adicCompletion F) v (π : v.val.adicCompletion F) w *
      Pi.mulSingle (M := fun w : T ↦ w.val.adicCompletion F) v (↑π⁻¹ : v.val.adicCompletion F) w = 1
    by_cases hw : w = v
    · subst w
      simp
    · simp [Pi.mulSingle_eq_of_ne hw])
  inv_val := Prod.ext (one_mul _) (funext fun w ↦ by
    change Pi.mulSingle (M := fun w : T ↦ w.val.adicCompletion F) v (↑π⁻¹ : v.val.adicCompletion F) w *
      Pi.mulSingle (M := fun w : T ↦ w.val.adicCompletion F) v (π : v.val.adicCompletion F) w = 1
    by_cases hw : w = v
    · subst w
      simp
    · simp [Pi.mulSingle_eq_of_ne hw])

private theorem sLocalPW_singlePlaceUnit_norm (v : T) (p : v.val.adicCompletion F)
    (hp : (Valued.v : Valuation (v.val.adicCompletion F) (WithZero (Multiplicative ℤ))).IsUniformizer p) :
    ((sIdeleNorm F T (sLocalPW_singlePlaceUnit v (Units.mk0 p hp.ne_zero))).val : ℝ) =
      (v.val.asIdeal.absNorm : ℝ)⁻¹ := by
  rw [← sLocalPWProduct_unit]
  change (∏ w : InfinitePlace F, ‖(1 : w.Completion)‖ ^ w.mult) *
    (∏ w : T, ‖Pi.mulSingle (M := fun w : T ↦ w.val.adicCompletion F) v p w‖) = _
  simp only [norm_one, one_pow, Finset.prod_const_one, one_mul]
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ v)]
  rw [Pi.mulSingle_eq_same, norm_uniformizer_adicCompletion v.val _ hp]
  have h : (∏ w ∈ Finset.univ.erase v,
        ‖Pi.mulSingle (M := fun w : T ↦ w.val.adicCompletion F) v p w‖) = 1 :=
    Finset.prod_eq_one fun w hw ↦ by
      rw [Pi.mulSingle_eq_of_ne (Finset.ne_of_mem_erase hw), norm_one]
  rw [h, one_mul]

open scoped TensorProduct in
private theorem sLocalPW_transition_tmul (hST : S ⊆ T)
    (a : B∞) (g : ∀ w : S, Bᵥ[w.val]) :
    let f := (sAdeleSchwartz_inductiveTensor_equiv F S).choose (a ⊗ₜ[ℂ] (⨂ₜ[ℂ] w, g w))
    let G (w : T) : Bᵥ[w.val] :=
      if hw : w.val ∈ S then g ⟨w.val, hw⟩ else finiteStandardGaussian_prev w.val 1
    Π(hST) f = (sAdeleSchwartz_inductiveTensor_equiv F T).choose (a ⊗ₜ[ℂ] (⨂ₜ[ℂ] w, G w)) := by
  intro f G
  have hG (w : T) (hw : w.val ∉ S) (z : w.val.adicCompletion F) :
      G w (Multiplicative.ofAdd z) =
        (w.val.adicCompletionIntegers F : Set (w.val.adicCompletion F)).indicator (fun _ ↦ 1) z := by
    rw [show G w = finiteStandardGaussian_prev w.val 1 from dite_eq_right hw]
    change finiteStandardGaussianValue_prev w.val 1 z = _
    unfold finiteStandardGaussianValue_prev
    exact ite_eq_left fun _ _ ↦ rfl
  have hr (w : S) : G ⟨w.val, hST w.property⟩ = g w := dite_eq_left w.property
  apply Subtype.ext
  funext x
  with_reducible refine Eq.trans ?_ ((sAdeleSchwartz_inductiveTensor_equiv F T).choose_spec a G x.toAdd).symm
  change Π(hST) f (Multiplicative.ofAdd x.toAdd) = _
  with_reducible refine sAdeleSchwartzTransition_pure F hST a G hG f ?_ x.toAdd
  intro z
  simp only [hr]
  with_reducible exact (sAdeleSchwartz_inductiveTensor_equiv F S).choose_spec a g z

open scoped TensorProduct in
private theorem sLocalPW_principalValue_singleton_tmul (hST : S ⊆ T) (v : T)
    (hv : v.val ∉ S) (h : ({v.val} : Finset V) ⊆ T)
    (p : v.val.adicCompletion F)
    (hp : (Valued.v : Valuation (v.val.adicCompletion F) (WithZero (Multiplicative ℤ))).IsUniformizer p)
    (a : B∞) (g : ∀ w : S, Bᵥ[w.val]) (x : SAdeleRing F T) :
    let f := (sAdeleSchwartz_inductiveTensor_equiv F S).choose (a ⊗ₜ[ℂ] (⨂ₜ[ℂ] w, g w))
    let u := sLocalPW_singlePlaceUnit v (Units.mk0 p hp.ne_zero)
    sAdelePrincipalValue F h (Π(hST) f) (Multiplicative.ofAdd x) =
      Π(hST) f (Multiplicative.ofAdd x) -
        Π(hST) f (Multiplicative.ofAdd ((↑u⁻¹ : SAdeleRing F T) * x)) := by
  intro f u
  let G (w : T) : Bᵥ[w.val] :=
    if hw : w.val ∈ S then g ⟨w.val, hw⟩ else finiteStandardGaussian_prev w.val 1
  let P (w : T) := if w.val ∈ ({v.val} : Finset V) then finitePlacePrincipalValue w.val (G w) else G w
  let e := (sAdeleSchwartz_inductiveTensor_equiv F T).choose
  let fT : B(T) := e (a ⊗ₜ[ℂ] (⨂ₜ[ℂ] w, G w))
  let fP : B(T) := e (a ⊗ₜ[ℂ] (⨂ₜ[ℂ] w, P w))
  let y : SAdeleRing F T := (↑u⁻¹ : SAdeleRing F T) * x
  have hT : Π(hST) f = fT := sLocalPW_transition_tmul hST a g
  have hPV : sAdelePrincipalValue F h fT = fP := sAdelePrincipalValue_tmul h a G
  have hpure (z : SAdeleRing F T) :
      fT (Multiplicative.ofAdd z) = a (Multiplicative.ofAdd z.1) *
        ∏ w : T, G w (Multiplicative.ofAdd (z.2 w)) := by
    with_reducible exact (sAdeleSchwartz_inductiveTensor_equiv F T).choose_spec a G z
  have hiver :
      fP (Multiplicative.ofAdd x) = a (Multiplicative.ofAdd x.1) *
        ∏ w : T, P w (Multiplicative.ofAdd (x.2 w)) := by
    with_reducible exact (sAdeleSchwartz_inductiveTensor_equiv F T).choose_spec a P x
  with_reducible rw [hT, hPV, hiver, hpure x, hpure y]
  have hy : y.1 = x.1 := one_mul _
  rw [hy]
  let π := Units.mk0 p hp.ne_zero
  have hx (w : T) (hw : w ∈ Finset.univ.erase v) : y.2 w = x.2 w := by
    change Pi.mulSingle (M := fun w : T ↦ w.val.adicCompletion F) v
      (↑π⁻¹ : v.val.adicCompletion F) w * x.2 w = _
    rw [Pi.mulSingle_eq_of_ne (Finset.ne_of_mem_erase hw), one_mul]
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ v),
    ← Finset.prod_erase_mul _ _ (Finset.mem_univ v),
    ← Finset.prod_erase_mul _ _ (Finset.mem_univ v)]
  have hP : (∏ w ∈ Finset.univ.erase v, P w (Multiplicative.ofAdd (x.2 w))) =
      ∏ w ∈ Finset.univ.erase v, G w (Multiplicative.ofAdd (x.2 w)) := by
    refine Finset.prod_congr rfl fun w hw ↦ ?_
    have hne : w.val ≠ v.val := fun hEq ↦ Finset.ne_of_mem_erase hw (Subtype.ext hEq)
    rw [show P w = G w from ite_eq_right (by simpa using hne)]
  have hG : (∏ w ∈ Finset.univ.erase v, G w (Multiplicative.ofAdd (y.2 w))) =
      ∏ w ∈ Finset.univ.erase v, G w (Multiplicative.ofAdd (x.2 w)) :=
    Finset.prod_congr rfl fun w hw ↦ by rw [hx w hw]
  rw [hP, hG, show P v = finitePlacePrincipalValue v.val (G v) from ite_eq_left (Finset.mem_singleton_self _),
    show G v = finiteStandardGaussian_prev v.val 1 from dite_eq_right hv,
    sLocalPW_principalValue_gaussian v.val (x.2 v) p hp]
  have hyv : y.2 v = (↑π⁻¹ : v.val.adicCompletion F) * x.2 v := by
    change Pi.mulSingle (M := fun w : T ↦ w.val.adicCompletion F) v
      (↑π⁻¹ : v.val.adicCompletion F) v * _ = _
    rw [Pi.mulSingle_eq_same]
  rw [hyv, mul_sub, mul_sub]

-- Tensor extensionality on the same small-stage generators as the cutoff calculation.
open scoped TensorProduct in
private theorem sLocalPW_linear_eq_on_pure {A B : Type*} [AddCommGroup A] [Module ℂ A]
    [TopologicalSpace A] [AddCommGroup B] [Module ℂ B] [TopologicalSpace B]
    {ι : Type*} {D : ι → Type*} [∀ i, AddCommGroup (D i)] [∀ i, Module ℂ (D i)]
    (E : InductiveTensor A (FinestLocallyConvex (⨂[ℂ] i, D i)) ≃L[ℂ] B)
    (L R : B →ₗ[ℂ] ℂ)
    (h : ∀ (a : A) (g : ∀ i, D i), L (E (a ⊗ₜ[ℂ] (⨂ₜ[ℂ] i, g i))) =
      R (E (a ⊗ₜ[ℂ] (⨂ₜ[ℂ] i, g i)))) : L = R := by
  let W := FinestLocallyConvex (⨂[ℂ] i, D i)
  have H : L ∘ₗ E.toLinearMap = R ∘ₗ E.toLinearMap := by
    refine TensorProduct.ext' fun a z ↦ ?_
    let A₁ : W →ₗ[ℂ] ℂ := (L ∘ₗ E.toLinearMap) ∘ₗ TensorProduct.mk ℂ A W a
    let A₂ : W →ₗ[ℂ] ℂ := (R ∘ₗ E.toLinearMap) ∘ₗ TensorProduct.mk ℂ A W a
    change A₁ z = A₂ z
    refine PiTensorProduct.induction_on
      (motive := fun z : ⨂[ℂ] i, D i ↦ A₁ z = A₂ z) z ?_ ?_
    · intro r g
      have hg : A₁ (⨂ₜ[ℂ] i, g i) = A₂ (⨂ₜ[ℂ] i, g i) := h a g
      change A₁ (r • (show W from (⨂ₜ[ℂ] i, g i))) = A₂ (r • (show W from (⨂ₜ[ℂ] i, g i)))
      rw [map_smul, map_smul, hg]
    · intro z₁ z₂ h₁ h₂
      exact (map_add A₁ _ _).trans ((congrArg₂ (· + ·) h₁ h₂).trans (map_add A₂ _ _).symm)
  refine LinearMap.ext fun g ↦ ?_
  obtain ⟨z, rfl⟩ := E.surjective g
  exact LinearMap.congr_fun H z


private theorem sLocalPW_principalValue_singleton_test (hST : S ⊆ T) (v : T)
    (hv : v.val ∉ S) (h : ({v.val} : Finset V) ⊆ T)
    (p : v.val.adicCompletion F)
    (hp : (Valued.v : Valuation (v.val.adicCompletion F) (WithZero (Multiplicative ℤ))).IsUniformizer p)
    (f : B(S)) :
    let u := sLocalPW_singlePlaceUnit v (Units.mk0 p hp.ne_zero)
    sAdelePrincipalValue F h (Π(hST) f) =
      Π(hST) f - schwartzBruhatUnitTranslate u (Π(hST) f) := by
  intro u
  apply Subtype.ext
  funext x
  let eval (z : Multiplicative (SAdeleRing F T)) : B(T) →ₗ[ℂ] ℂ :=
    { toFun := fun g ↦ g z, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let L := (eval x).comp ((sAdelePrincipalValue F h).comp (Π(hST)))
  let y := Multiplicative.ofAdd ((↑u⁻¹ : SAdeleRing F T) * x.toAdd)
  let M := (eval x).comp (Π(hST)) - (eval y).comp (Π(hST))
  change L f = M f
  refine LinearMap.congr_fun (sLocalPW_linear_eq_on_pure
    (sAdeleSchwartz_inductiveTensor_equiv F S).choose L M ?_) f
  exact fun a g ↦ sLocalPW_principalValue_singleton_tmul hST v hv h p hp a g x.toAdd

/-- At a new place, the principal value is the difference of the identity and a
uniformizer translate on inserted tests. That translate costs exactly one residue size. -/
private theorem sLocalInvariantPW_principalValue_singleton (hST : S ⊆ T) (v : T)
    (hv : v.val ∉ S) (h : ({v.val} : Finset V) ⊆ T)
    (χ : PontryaginDual J₁(T)) (Y : ℝ) (hY : 0 ≤ Y)
    (x : Θ(T, χ)) (hx : x ∈ invPW(hST, Y, χ)) :
    PV(h, χ) x ∈ invPW(hST, (v.val.asIdeal.absNorm : ℝ) * Y, χ) := by
  obtain ⟨p, hp⟩ := (Valued.v : Valuation (v.val.adicCompletion F)
    (WithZero (Multiplicative ℤ))).exists_isUniformizer_of_isCyclic_of_nontrivial
  let u := sLocalPW_singlePlaceUnit v (Units.mk0 p.val hp.ne_zero)
  let c : J(T) := QuotientGroup.mk u
  let N : ℝ := v.val.asIdeal.absNorm
  have hN : 1 ≤ N := by
    change (1 : ℝ) ≤ (v.val.asIdeal.absNorm : ℝ)
    exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v.val).le
  have hc : ((m(T) c).val : ℝ) = N⁻¹ := sLocalPW_singlePlaceUnit_norm v p hp
  have hNY : Y ≤ N * Y := le_mul_of_one_le_left hY hN
  have hNY' : Y ≤ ((m(T) c).val : ℝ) * (N * Y) := by
    rw [hc, ← mul_assoc, inv_mul_cancel₀ (ne_of_gt (zero_lt_one.trans_le hN)), one_mul]
  refine Set.MapsTo.closure_left (t := (invPW(hST, N * Y, χ) : Set (Θ(T, χ)))) ?_
    (sLocalHomogeneousThetaPrincipalValue_isClosedEmbedding h χ).continuous
    (Submodule.isClosed_topologicalClosure _) hx
  rintro _ ⟨f, ⟨hf, hf₀⟩, rfl⟩
  obtain ⟨g, rfl, hg⟩ := (mem_sLocalPWCompactTests hST _ f).mp hf
  have hsmall : q(T, χ) (Π(hST) g) ∈ invPW(hST, Y, χ) :=
    Submodule.le_topologicalClosure _
      (Submodule.mem_map_of_mem ⟨(mem_sLocalPWCompactTests hST _ _).mpr ⟨g, rfl, hg⟩, hf₀⟩)
  have hlarge : q(T, χ) (Π(hST) g) ∈ invPW(hST, N * Y, χ) :=
    Submodule.le_topologicalClosure _
      (Submodule.mem_map_of_mem ⟨(mem_sLocalPWCompactTests hST _ _).mpr
        ⟨g, rfl, hg.1, fun z hz ↦ (hg.2 hz).trans hNY⟩, hf₀⟩)
  have htranslate := sLocalInvariantPW_translate_bound
    hST Y (N * Y) (Z₀(T)) (Or.inr rfl) χ c hNY' _ hsmall
  have haction : A(T, χ) c (q(T, χ) (Π(hST) g)) =
      q(T, χ) (schwartzBruhatUnitTranslate u (Π(hST) g)) :=
    (existsUnique_sLocalHomogeneousThetaAction (F := F) (S := T) χ).exists.choose_spec.2 u _
  rw [haction] at htranslate
  change PV(h, χ) (Submodule.Quotient.mk (Π(hST) g)) ∈ _
  rw [sLocalHomogeneousThetaPrincipalValue_mk h χ,
    sLocalPW_principalValue_singleton_test hST v hv h p hp]
  change q(T, χ) (Π(hST) g - schwartzBruhatUnitTranslate u (Π(hST) g)) ∈ _
  rw [map_sub]
  exact Submodule.sub_mem _ hlarge htranslate

-- Disjoint finite principal values compose coordinatewise, as in the
-- strong-coprimality calculation in Sec5.
private theorem sLocalPW_principalValue_conj_comp {E G N : Type*} [AddCommGroup E]
    [Module ℂ E] [TopologicalSpace E] [AddCommGroup G] [Module ℂ G] [TopologicalSpace G]
    [AddCommGroup N] [Module ℂ N] [TopologicalSpace N]
    (e : InductiveTensor E G ≃L[ℂ] N) (T₁ Q R : G →ₗ[ℂ] G) (h : T₁ = Q.comp R) :
    e.toLinearMap.comp ((TensorProduct.map (LinearMap.id : E →ₗ[ℂ] E) T₁).comp
      e.symm.toLinearMap) =
    (e.toLinearMap.comp ((TensorProduct.map (LinearMap.id : E →ₗ[ℂ] E) Q).comp
      e.symm.toLinearMap)).comp
    (e.toLinearMap.comp ((TensorProduct.map (LinearMap.id : E →ₗ[ℂ] E) R).comp
      e.symm.toLinearMap)) := by
  subst h
  refine LinearMap.ext fun x ↦ ?_
  have h := LinearMap.congr_fun (TensorProduct.map_comp (R := ℂ)
    (LinearMap.id : E →ₗ[ℂ] E) Q (LinearMap.id : E →ₗ[ℂ] E) R) (e.symm x)
  rw [LinearMap.id_comp] at h
  exact congrArg e (h.trans (congrArg (TensorProduct.map (LinearMap.id : E →ₗ[ℂ] E) Q)
    (e.symm_apply_apply _).symm))

open scoped TensorProduct in
private theorem sLocalPW_principalValue_piMap_comp {ι : Type*} [Fintype ι] {M : ι → Type*}
    [∀ i, AddCommGroup (M i)] [∀ i, Module ℂ (M i)] {p₁ p₂ p₃ : ι → Prop}
    {d₁ : ∀ i, Decidable (p₁ i)} {d₂ : ∀ i, Decidable (p₂ i)} {d₃ : ∀ i, Decidable (p₃ i)}
    {T : ∀ i, M i →ₗ[ℂ] M i} (h : ∀ i, (p₁ i ↔ p₂ i ∨ p₃ i) ∧ ¬ (p₂ i ∧ p₃ i)) :
    (PiTensorProduct.map (fun i ↦ if p₁ i then T i else LinearMap.id) :
        FinestLocallyConvex (⨂[ℂ] i, M i) →ₗ[ℂ] FinestLocallyConvex (⨂[ℂ] i, M i)) =
      (PiTensorProduct.map (fun i ↦ if p₂ i then T i else LinearMap.id) :
        FinestLocallyConvex (⨂[ℂ] i, M i) →ₗ[ℂ] FinestLocallyConvex (⨂[ℂ] i, M i)).comp
      (PiTensorProduct.map (fun i ↦ if p₃ i then T i else LinearMap.id) :
        FinestLocallyConvex (⨂[ℂ] i, M i) →ₗ[ℂ] FinestLocallyConvex (⨂[ℂ] i, M i)) := by
  have hf : (fun i ↦ if p₁ i then T i else LinearMap.id) = fun i ↦
      (if p₂ i then T i else LinearMap.id) ∘ₗ (if p₃ i then T i else LinearMap.id) := by
    funext i
    obtain ⟨h1, h23⟩ := h i
    by_cases a : p₂ i <;> by_cases b : p₃ i
    · exact absurd ⟨a, b⟩ h23
    · rw [ite_eq_left (h1.mpr (Or.inl a)), ite_eq_left a, ite_eq_right b, LinearMap.comp_id]
    · rw [ite_eq_left (h1.mpr (Or.inr b)), ite_eq_right a, ite_eq_left b, LinearMap.id_comp]
    · rw [ite_eq_right (fun c ↦ (h1.mp c).elim a b), ite_eq_right a, ite_eq_right b, LinearMap.id_comp]
  exact (congrArg PiTensorProduct.map hf).trans (PiTensorProduct.map_comp _ _)

open Classical in
private theorem sLocalPW_principalValue_comp {S' S₁ S₂ S₃ : Finset V}
    (h₁ : S₁ ⊆ S') (h₂ : S₂ ⊆ S') (h₃ : S₃ ⊆ S')
    (h : ∀ w ∈ S', (w ∈ S₁ ↔ w ∈ S₂ ∨ w ∈ S₃) ∧ ¬ (w ∈ S₂ ∧ w ∈ S₃)) :
    sAdelePrincipalValue F h₁ = (sAdelePrincipalValue F h₂).comp (sAdelePrincipalValue F h₃) := by
  unfold sAdelePrincipalValue
  exact sLocalPW_principalValue_conj_comp _ _ _ _ (sLocalPW_principalValue_piMap_comp fun w ↦ h w.val w.2)

private theorem sLocalPW_principalValue_diagram_empty (h : (∅ : Finset V) ⊆ T) :
    sAdelePrincipalValue F h = LinearMap.id := by
  have conj {E G Y : Type _} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
      [AddCommGroup G] [Module ℂ G] [TopologicalSpace G]
      [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
      (e : InductiveTensor E G ≃L[ℂ] Y) (P : G →ₗ[ℂ] G) (hp : ∀ x, P x = x) :
      e.toLinearMap.comp ((TensorProduct.map (LinearMap.id : E →ₗ[ℂ] E) P).comp e.symm.toLinearMap)
        = LinearMap.id := by
    have he : P = LinearMap.id := LinearMap.ext hp
    subst he
    exact LinearMap.ext fun x ↦ (congrArg e (LinearMap.congr_fun
      (TensorProduct.map_id (R := ℂ) (M := E) (N := G)) (e.symm x))).trans (e.apply_symm_apply x)
  unfold sAdelePrincipalValue
  refine conj _ _ fun x ↦ ?_
  simp only [Finset.notMem_empty, ite_false, PiTensorProduct.map_id]
  rfl


private theorem sLocalInvariantPW_principalValue_finset (hST : S ⊆ T) (R : Finset V)
    (hRT : R ⊆ T) (hRS : Disjoint R S) (χ : PontryaginDual J₁(T)) (Y : ℝ) (hY : 0 ≤ Y)
    (x : Θ(T, χ)) (hx : x ∈ invPW(hST, Y, χ)) :
    PV(hRT, χ) x ∈ invPW(hST, size(R) * Y, χ) := by
  induction R using Finset.induction_on with
  | empty =>
    obtain ⟨f, rfl⟩ := Submodule.mkQ_surjective _ x
    change PV(hRT, χ) (Submodule.Quotient.mk f) ∈ _
    rw [sLocalHomogeneousThetaPrincipalValue_mk hRT χ, sLocalPW_principalValue_diagram_empty hRT]
    rw [LinearMap.id_apply, Finset.prod_empty, one_mul]
    change q(T, χ) f ∈ _
    exact hx
  | @insert v R hv ih =>
    have hR : R ⊆ T := (Finset.subset_insert v R).trans hRT
    have hvT : v ∈ T := hRT (Finset.mem_insert_self v R)
    have hd := Finset.disjoint_insert_left.mp hRS
    have hs : ({v} : Finset V) ⊆ T := Finset.singleton_subset_iff.mpr hvT
    have hcomp := sLocalPW_principalValue_comp (F := F) hRT hs hR (by
      intro w _
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨trivial, fun ⟨hw, hwR⟩ ↦ hv (hw ▸ hwR)⟩)
    have heq : PV(hRT, χ) x = PV(hs, χ) (PV(hR, χ) x) := by
      obtain ⟨f, rfl⟩ := Submodule.mkQ_surjective _ x
      change PV(hRT, χ) (Submodule.Quotient.mk f) = PV(hs, χ) (PV(hR, χ) (Submodule.Quotient.mk f))
      rw [sLocalHomogeneousThetaPrincipalValue_mk, sLocalHomogeneousThetaPrincipalValue_mk hR,
        sLocalHomogeneousThetaPrincipalValue_mk, hcomp, LinearMap.comp_apply]
    have hRy : 0 ≤ size(R) * Y :=
      mul_nonneg (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _) hY
    have hmem := sLocalInvariantPW_principalValue_singleton
      hST ⟨v, hvT⟩ hd.1 hs χ (size(R) * Y) hRy _
      (ih hR hd.2)
    rw [heq, Finset.prod_insert hv, mul_assoc]
    exact hmem

/-- Paper: Proposition 8.4.3.2, pp. 474–475.
The finite principal value maps the zero-moment invariant level at Y into the
invariant level at the product of the residue sizes times Y. -/
theorem sLocalInvariantPW_principalValue {S₀ : Finset (HeightOneSpectrum (𝓞 F))}
    (hST : S ⊆ T) (_hT : T = S ∪ S₀)
    (hRT : R ⊆ T) (_hR : R ⊆ S₀) (_hsatR : IsSaturatedPlaceSet (F := F) R)
    (_hdis : Disjoint S S₀) (_hsat : IsSaturatedPlaceSet (F := F) S₀) (_hPic : PicTrivial)
    (ω : PontryaginDual C₁) (hu : NormOneCharacterUnramifiedOutside ω S)
    (χ : PontryaginDual J₁(T)) (_hχ : χ = descend(hST, ω, hu))
    (Y : ℝ) (_hY : 0 < Y) :
    (invPW(hST, Y, χ)).map (PV(hRT, χ)) ≤ invPW(hST, size(R) * Y, χ) := by
  have hRS : Disjoint R S := _hdis.symm.mono_left _hR
  rintro _ ⟨x, hx, rfl⟩
  exact sLocalInvariantPW_principalValue_finset hST R hRT hRS χ Y _hY.le x hx

/-- Modulo an arbitrary subspace, the kernel of the two moments is still closed:
its preimage is the inverse image of a subspace of the moment plane. -/
private theorem sLocalPW_principalValue_diagram_closed {E : Type*} [AddCommGroup E]
    [Module ℂ E] [TopologicalSpace E] (K : Submodule ℂ E) (m : E →ₗ[ℂ] ℂ × ℂ)
    (hm : Continuous m) : IsClosed (m.ker.map K.mkQ : Set (E ⧸ K)) := by
  apply K.isQuotientMap_mkQ.isCoinducing.isClosed_preimage.mp
  change IsClosed (((m.ker.map K.mkQ).comap K.mkQ : Submodule ℂ E) : Set E)
  rw [Submodule.comap_map_mkQ, ← Submodule.comap_map_eq m K]
  exact (K.map m).isClosed_of_finiteDimensional.preimage hm

/-- Paper: §8.4.2, p. 469. The image of the zero-moment tests is closed in the full
theta isotype. -/
theorem sLocalPW_zeroMoment_isClosed (χ : PontryaginDual J₁(T)) :
    IsClosed ((Z₀(T)).map (q(T, χ)) : Set (Θ(T, χ))) := by
  unfold sAdelePolarSubspace
  apply sLocalPW_principalValue_diagram_closed
  obtain ⟨L, hL⟩ := sLocal_fourier_continuousLinear (F := F) (S := T)
  have he := schwartzBruhat_eval_continuous (Multiplicative.ofAdd (0 : SAdeleRing F T))
  exact he.prodMk ((he.comp L.continuous).congr fun f ↦ congrArg (fun g : B(T) ↦
    g (Multiplicative.ofAdd 0)) (hL f))

section

/-- A finite-dimensional moment map splits by a section that preserves the
subspace being quotiented out. This identifies the quotient of the moment kernel
with its image carrying the subspace topology. -/
private theorem sLocalPW_quotient_of_moment_kernel {E Y : Type*}
    [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℂ E] [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
    [IsTopologicalAddGroup Y] [ContinuousSMul ℂ Y] [T2Space Y] [FiniteDimensional ℂ Y]
    (K : Submodule ℂ E) (m : E →L[ℂ] Y) :
    let D := m.ker
    let N := K.comap D.subtype
    ∃ e : (D ⧸ N) ≃L[ℂ] (D.map K.mkQ), ∀ x : D, (e (N.mkQ x)).val = K.mkQ x.val := by
  intro D N
  let M := m.rangeRestrict
  let P := M.comp K.subtypeL
  let j := P.rangeRestrict
  obtain ⟨r, hr⟩ := M.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr m.toLinearMap.surjective_rangeRestrict)
  obtain ⟨rK, hrK⟩ := j.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr P.toLinearMap.surjective_rangeRestrict)
  obtain ⟨p₀, hp₀⟩ := P.range.subtype.exists_leftInverse_of_injective P.range.ker_subtype
  let p := p₀.toContinuousLinearMap
  let s := (K.subtypeL.comp rK).comp p + r.comp (.id ℂ _ - P.range.subtypeL.comp p)
  have hs (y : m.range) : M (s y) = y := by
    have h1 : j (rK (p y)) = p y := DFunLike.congr_fun hrK (p y)
    have h2 : M (r (y - (p y).val)) = y - (p y).val := DFunLike.congr_fun hr _
    change M ((rK (p y)).val + r (y - (p y).val)) = y
    rw [map_add, h2]
    rw [show M (rK (p y)).val = (p y).val from congrArg Subtype.val h1]
    abel
  have hsK (x : K) : s (M x.val) ∈ K := by
    have h : p (M x.val) = j x := DFunLike.congr_fun hp₀ (j x)
    change (rK (p (M x.val))).val + r (M x.val - (p (M x.val)).val) ∈ K
    rw [h]
    change (rK (j x)).val + r (M x.val - M x.val) ∈ K
    rw [sub_self, map_zero, add_zero]
    exact (rK (j x)).property
  let A := ContinuousLinearMap.id ℂ E - s.comp M
  have hA (x : E) : A x ∈ D := by
    change m (x - s (M x)) = 0
    rw [map_sub, show m (s (M x)) = m x from congrArg Subtype.val (hs (M x)), sub_self]
  let B := A.codRestrict D hA
  have hB (x : D) : B x.val = x := by
    apply Subtype.ext
    change x.val - s (M x.val) = x.val
    have hx : M x.val = 0 := Subtype.ext x.property
    rw [hx, map_zero, sub_zero]
  let J := K.liftQL (N.mkQL.comp B) fun x hx ↦
    (Submodule.Quotient.mk_eq_zero N).mpr (K.sub_mem hx (hsK ⟨x, hx⟩))
  let C := (K.mkQL.comp D.subtypeL).codRestrict (D.map K.mkQ) fun x ↦
    Submodule.mem_map_of_mem x.property
  let I := N.liftQL C fun x hx ↦ Subtype.ext ((Submodule.Quotient.mk_eq_zero K).mpr hx)
  let J' := J.comp (D.map K.mkQ).subtypeL
  have hleft : LeftInverse J' I := by
    intro z
    obtain ⟨x, rfl⟩ := N.mkQ_surjective z
    change N.mkQ (B x.val) = N.mkQ x
    rw [hB]
  have hsurj : Surjective I := by
    rintro ⟨y, hy⟩
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hy
    exact ⟨N.mkQ ⟨x, hx⟩, rfl⟩
  exact ⟨ContinuousLinearEquiv.equivOfInverse I J' hleft (hleft.rightInverse_of_surjective hsurj),
    fun _ ↦ rfl⟩

end

/-- Paper: Definitions 8.4.1.1(2) and 8.4.2.1(2), pp. 464, 469–470.
The restricted theta quotient is continuously linearly equivalent to the closed image
of the zero-moment tests. The equivalence sends the class of a test to its theta class. -/
theorem sLocalPW_zeroMoment_equiv (χ : PontryaginDual J₁(T)) :
    let D := Z₀(T)
    let L := (sLocalHomogeneousAdelicTheta F T χ).domRestrict D
    ∃ e : (↥D ⧸ L.ker) ≃L[ℂ] ↥(D.map (q(T, χ))),
      ∀ f : D, (e (L.ker.mkQ f)).val = q(T, χ) f.val := by
  exact sLocalPW_quotient_of_moment_kernel
    (sLocalHomogeneousAdelicTheta F T χ).ker
    ⟨(sAdelePolarValues_isLinear (F := F) (S := T)).mk' _, sLocalPW_moments_continuous T⟩

/-- Paper: Definitions 8.4.1.1(2) and 8.4.2.1(2), pp. 464, 470.
The closed level generated by zero-moment tests lies in their theta isotype. -/
theorem sLocalPW_zeroMomentLevel_le (hST : S ⊆ T) (K : Set (SAdeleRing F S))
    (χ : PontryaginDual J₁(T)) : level(hST, K, Z₀(T), χ) ≤ (Z₀(T)).map (q(T, χ)) :=
  Submodule.topologicalClosure_minimal _ (Submodule.map_mono inf_le_right)
    (sLocalPW_zeroMoment_isClosed χ)

private theorem sLocalPW_principalValue_diagram_test (h : R ⊆ T) (χ : PontryaginDual J₁(T))
    (u : (SAdeleRing F T)ˣ) (f : B(T)) :
    q(T, χ) (sAdelePrincipalValue F h (schwartzBruhatUnitTranslate u f)) =
      q(T, χ) (schwartzBruhatUnitTranslate u (sAdelePrincipalValue F h f)) := by
  rcases R.eq_empty_or_nonempty with rfl | hn
  · rw [sLocalPW_principalValue_diagram_empty h]
    rfl
  · apply (sLocalHomogeneousThetaSpace_mk_eq_iff χ _ _).2
    have he := (sLocalAdelicThetaSpace_mk_eq_iff (F := F) (S := T) _ _).1
      (sLocalThetaPrincipalValue_equivariant (F := F) h u f)
    exact ContinuousMap.ext fun y ↦ by simp only [sLocalHomogeneousAdelicTheta_apply, he]

private theorem sLocalPW_principalValue_diagram_comm (h : R ⊆ T) (χ : PontryaginDual J₁(T))
    (g : J(T)) (x : Θ(T, χ)) : PV(h, χ) (A(T, χ) g x) = A(T, χ) g (PV(h, χ) x) := by
  let ρ := A(T, χ)
  let U := PV(h, χ)
  let Q := q(T, χ)
  change U (ρ g x) = ρ g (U x)
  have hx : Surjective (Q : B(T) → Θ(T, χ)) := Submodule.mkQ_surjective _
  obtain ⟨u, hu⟩ := QuotientGroup.mk_surjective g
  obtain ⟨f, hf⟩ := hx x
  rw [← hu, ← hf]
  have ha := (existsUnique_sLocalHomogeneousThetaAction (F := F) (S := T) χ).exists.choose_spec.2 u
  exact ((congrArg U (ha f)).trans (sLocalPW_principalValue_diagram_test h χ u f)).trans
    (ha (sAdelePrincipalValue F h f)).symm

/-- Paper: Proposition 8.4.3.2, p. 474. Both rows include into the invariant level
and the zero-moment isotype. Principal value preserves this isotype and restricts
to the two continuous level maps. All three arrows intertwine the action. -/
theorem sLocalPW_principalValue_diagram {S₀ : Finset (HeightOneSpectrum (𝓞 F))}
    (hST : S ⊆ T) (_hT : T = S ∪ S₀)
    (hRT : R ⊆ T) (_hR : R ⊆ S₀) (_hsatR : IsSaturatedPlaceSet (F := F) R)
    (_hdis : Disjoint S S₀) (_hsat : IsSaturatedPlaceSet (F := F) S₀) (_hPic : PicTrivial)
    (ω : PontryaginDual C₁) (hu : NormOneCharacterUnramifiedOutside ω S)
    (χ : PontryaginDual J₁(T)) (_hχ : χ = descend(hST, ω, hu))
    (X Y Y' : ℝ) (_hX : 0 < X) (_hY : 0 < Y) (_hXY : X ^ count(S) ≤ Y)
    (hYY' : size(R) * Y ≤ Y') (_hXY' : (size(R) * X) ^ count(S) ≤ Y') :
    let a := absPW(hST, X, χ)
    let a' := absPW(hST, size(R) * X, χ)
    let b := invPW(hST, Y, χ)
    let b' := invPW(hST, Y', χ)
    a ≤ b ∧ a' ≤ b' ∧ b ≤ (Z₀(T)).map (q(T, χ)) ∧ b' ≤ (Z₀(T)).map (q(T, χ)) ∧
      (∀ x : (Z₀(T)).map (q(T, χ)), PV(hRT, χ) x.val ∈ (Z₀(T)).map (q(T, χ))) ∧
      ∃ (P : a →L[ℂ] a') (P' : b →L[ℂ] b'),
        (∀ x : a, (P x).val = PV(hRT, χ) x.val) ∧
        (∀ x : b, (P' x).val = PV(hRT, χ) x.val) ∧
        ∀ (g : J(T)), 1 ≤ ((m(T) g).val : ℝ) →
          ∀ x : (Z₀(T)).map (q(T, χ)),
            PV(hRT, χ) (A(T, χ) g x.val) = A(T, χ) g (PV(hRT, χ) x.val) := by
  have hsize : 0 < size(R) := Finset.prod_pos fun v _ ↦
    Nat.cast_pos.mpr (zero_lt_one.trans (HeightOneSpectrum.one_lt_absNorm v))
  have row (l r : ℝ) (hl : 0 < l) (hlr : l ^ count(S) ≤ r) : absPW(hST, l, χ) ≤ invPW(hST, r, χ) :=
    (sLocalAbsolutePW_le_invariant hST l hl _ χ).trans (sLocalInvariantPW_mono hST hlr _ χ)
  have polar (r : ℝ) : invPW(hST, r, χ) ≤ (Z₀(T)).map (q(T, χ)) :=
    sLocalPW_zeroMomentLevel_le hST (sLocalPWProductRegion S r) χ
  let p : Θ(T, χ) →L[ℂ] Θ(T, χ) := ⟨PV(hRT, χ),
    (sLocalHomogeneousThetaPrincipalValue_isClosedEmbedding hRT χ).continuous⟩
  have hA := sLocalAbsolutePW_principalValue hST _hT hRT _hR _hsatR _hdis _hsat _hPic ω hu χ _hχ X _hX
  have hB := sLocalInvariantPW_principalValue hST _hT hRT _hR _hsatR _hdis _hsat _hPic ω hu χ _hχ Y _hY
  have hH (x : (Z₀(T)).map (q(T, χ))) : p x.val ∈ (Z₀(T)).map (q(T, χ)) := by
    obtain ⟨u, hu', ht⟩ := sLocalInvariantPW_seqDense hST _hT _hdis _hsat _hPic ω hu χ _hχ
      (Z₀(T)) (Or.inr rfl) x.val x.property
    apply (sLocalPW_zeroMoment_isClosed χ).mem_of_tendsto ((p.continuous.tendsto x.val).comp ht)
    apply Filter.Eventually.of_forall
    intro n
    obtain ⟨r, hr, hn⟩ := hu' n
    exact polar _ ((sLocalInvariantPW_principalValue hST _hT hRT _hR _hsatR _hdis _hsat _hPic
      ω hu χ _hχ r hr) ⟨u n, hn, rfl⟩)
  exact ⟨row _ _ _hX _hXY, row _ _ (mul_pos hsize _hX) _hXY', polar _, polar _, hH,
    (p.comp (absPW(hST, X, χ)).subtypeL).codRestrict _ (fun x ↦ hA ⟨x, x.property, rfl⟩),
    (p.comp (invPW(hST, Y, χ)).subtypeL).codRestrict _ (fun x ↦
      sLocalInvariantPW_mono hST hYY' _ χ (hB ⟨x, x.property, rfl⟩)),
    fun _ ↦ rfl, fun _ ↦ rfl, fun g _ x ↦ sLocalPW_principalValue_diagram_comm hRT χ g x.val⟩

end PrincipalValues

section PWOrbitalQuotients

open Classical

local notation "Vℚ" => HeightOneSpectrum (𝓞 ℚ)
local notation "Rₚ(" p ", " ω ")" => sLocalPrimaryOrbitalSubmodule (F := F) (S := T) p ω
local notation "Qₚ(" p ", " ω ")" => SLocalPrimaryOrbitalQuotient (F := F) (S := T) p ω
local notation "Iₚ(" p ", " ω ")" => SLocalOrbitalIndex (F := F) (S := T)
  (sLocalPrimaryPlaces (F := F) T p) ω

local notation "PVₚ(" p ", " ω ")" =>
  PV((sLocalPrimaryPlaces_subset (F := F) T p), ω)
local notation "Rₚ₀(" p ", " ω ")" =>
  (((Z₀(T)).map (q(T, ω))).map (PVₚ(p, ω)))

/-- Paper: Definition 8.4.3.3, p. 476. Each level is quotiented by its intersection
with the image of the primary principal value on the zero-moment space. -/
def SLocalPWOrbitalQuotient (ω : PontryaginDual J₁(T)) (p : Vℚ)
    (W : Submodule ℂ (Θ(T, ω))) :=
  W ⧸ (Rₚ₀(p, ω)).comap W.subtype

namespace SLocalPWOrbitalQuotient

instance instAddCommGroup (ω : PontryaginDual J₁(T)) (p : Vℚ)
    (W : Submodule ℂ (Θ(T, ω))) :
    AddCommGroup (SLocalPWOrbitalQuotient ω p W) :=
  inferInstanceAs (AddCommGroup (W ⧸ (Rₚ₀(p, ω)).comap W.subtype))

instance instModule (ω : PontryaginDual J₁(T)) (p : Vℚ)
    (W : Submodule ℂ (Θ(T, ω))) :
    Module ℂ (SLocalPWOrbitalQuotient ω p W) :=
  inferInstanceAs (Module ℂ (W ⧸ (Rₚ₀(p, ω)).comap W.subtype))

instance instTopologicalSpace (ω : PontryaginDual J₁(T)) (p : Vℚ)
    (W : Submodule ℂ (Θ(T, ω))) :
    TopologicalSpace (SLocalPWOrbitalQuotient ω p W) :=
  inferInstanceAs (TopologicalSpace (W ⧸ (Rₚ₀(p, ω)).comap W.subtype))

instance instIsTopologicalAddGroup (ω : PontryaginDual J₁(T)) (p : Vℚ)
    (W : Submodule ℂ (Θ(T, ω))) :
    IsTopologicalAddGroup (SLocalPWOrbitalQuotient ω p W) :=
  inferInstanceAs (IsTopologicalAddGroup (W ⧸ (Rₚ₀(p, ω)).comap W.subtype))

instance instContinuousSMul (ω : PontryaginDual J₁(T)) (p : Vℚ)
    (W : Submodule ℂ (Θ(T, ω))) :
    ContinuousSMul ℂ (SLocalPWOrbitalQuotient ω p W) :=
  inferInstanceAs (ContinuousSMul ℂ (W ⧸ (Rₚ₀(p, ω)).comap W.subtype))

end SLocalPWOrbitalQuotient

/-- Paper: Definition 8.4.3.3, p. 476.
A class vanishes precisely when its vector is the principal value of a zero-moment class. -/
theorem sLocalPWOrbitalQuotient_mk_eq_zero (ω : PontryaginDual J₁(T)) (p : Vℚ)
    (W : Submodule ℂ (Θ(T, ω))) (x : W) :
    ((Rₚ₀(p, ω)).comap W.subtype).mkQ x = (0 : SLocalPWOrbitalQuotient ω p W) ↔
      ∃ y ∈ (Z₀(T)).map (q(T, ω)), PVₚ(p, ω) y = x.val := by
  exact Submodule.Quotient.mk_eq_zero _

local notation "absPW(" h ", " b ", " ω ")" => sLocalAbsolutePW h b (Z₀(_)) ω
local notation "invPW(" h ", " b ", " ω ")" => sLocalInvariantPW h b (Z₀(_)) ω

local notation "H₀(" χ ")" => (Z₀(T)).map (q(T, χ))
local notation "classOf(" χ ", " p ", " W ")" => ((Rₚ₀(p, χ)).comap (W).subtype).mkQ
local notation "twistAt(" c ", " z ")" =>
  quasiCharacterNormTwist (m(T)) (isProperMap_sIdeleQuotientNorm F T).continuous c z

/-- Paper: Theorem 8.4.3.4, p. 477. The derivative and Laurent offsets on the
zero-moment space start at one at the trivial character and at zero elsewhere. -/
def sLocalPWOrbitalOrder {p : Vℚ} {χ : PontryaginDual J₁(T)} (i : Iₚ(p, χ)) : ℕ :=
  i.val.2 + if i.val.1 = 1 then 1 else 0

/-- Paper: Theorem 8.4.3.4, p. 477. At the exceptional center the last
zero-moment coordinate has order equal to the primary multiplicity. -/
theorem sLocalPWOrbitalOrder_at_one (p : Vℚ) (_hp : (sLocalPrimaryPlaces T p).Nonempty) :
    ∃ i : Iₚ(p, (1 : PontryaginDual J₁(T))), i.val.1 = 1 ∧
      sLocalPWOrbitalOrder i = (sLocalPrimaryPlaces T p).card := by
  classical
  let n := (sLocalPrimaryPlaces T p).card
  have hn : 0 < n := Finset.card_pos.mpr _hp
  obtain ⟨i, hi⟩ := (sLocalOrbitalIndex_one_iff (F := F) (S := T)
    (sLocalPrimaryPlaces_subset T p) (n - 1)).mpr (by omega)
  refine ⟨i, congrArg Prod.fst hi, ?_⟩
  change i.val.2 + (if i.val.1 = 1 then 1 else 0) = n
  rw [hi, ite_eq_left rfl]
  omega

local notation "jet(" i ", " f ")" =>
  iteratedDeriv (sLocalPWOrbitalOrder i) (fun z : ℂ ↦
    sLocalIdelicZFunction (sAdeleSchwartzFourier f)
      (dualQuasiCharacter (m(T)) (isProperMap_sIdeleQuotientNorm F T).continuous
        (twistAt((i).val.1, z)))) 0
local notation "polar(" i ", " f ")" =>
  sLocalZLaurentCoeff f (i).val.1
    (-(sLocalRhoPoleOrder (i).val.1 : ℤ) + (sLocalPWOrbitalOrder i : ℤ))

section

/-- At the trivial center the global Mellin transform of a principal value of a
zero-moment test vanishes to the primary order. Insertion transfers this bound
to the additional shifted Laurent coefficient. -/
private theorem sLocalPW_exceptional_polar_vanishes
    (R : Finset V) (hRT : R ⊆ T) (hne : R.Nonempty)
    (f : B(T)) (hf : f ∈ Z₀(T)) :
    sLocalPrincipalPartCoeff (1 : QuasiCharacter J(T))
      (sLocalRhoPoleOrder (1 : QuasiCharacter J(T)) - R.card) (sAdelePrincipalValue F hRT f) = 0 := by
  classical
  let D := IdeleClassGroup (𝓞 F) F
  let τ : PontryaginDual D := 1
  let ω : PontryaginDual C₁ := τ.comp ⟨(ideleClassNorm F).ker.subtype, continuous_subtype_val⟩
  let τ₀ : QuasiCharacter D := (⟨Circle.coeHom, continuous_subtype_val⟩ : Circle →ₜ* ℂ).comp τ
  have hτ₀ : τ₀ = 1 := by
    ext x
    rfl
  have hT : τ₀ ∈ unramifiedOutside F T := by
    rw [hτ₀]
    exact (mem_unramifiedOutside_iff F T 1).mpr (fun _ _ _ ↦ rfl)
  let b := sIdeleRestriction F T ⟨τ₀, hT⟩
  have hb : b = 1 := ContinuousMonoidHom.ext fun x ↦
    QuotientGroup.induction_on x fun a ↦ (sIdeleRestriction_mk F T ⟨τ₀, hT⟩ a).trans (DFunLike.congr_fun hτ₀ _)
  let c := twistAt(b, (0 : ℂ))
  have hc : c = 1 := ContinuousMonoidHom.ext fun a ↦ by
    change b a * (((m(T) a).val : ℝ) : ℂ) ^ (0 : ℂ) = 1
    rw [Complex.cpow_zero, mul_one, hb]
    rfl
  let r := R.card
  let m := sLocalRhoPoleOrder c
  have hr : sLocalFinitePoleMultiplicity R c = r := hc.symm ▸ sLocalFinitePoleMultiplicity_one R hRT
  have hrpos : 0 < r := Finset.card_pos.mpr hne
  have hm : r < m := by
    dsimp only [m]
    rw [hc, sLocalRhoPoleOrder_eq_card_polePlaces]
    simp only [(sLocalPolePlaces_one (F := F) (S := T)).1,
      (sLocalPolePlaces_one (F := F) (S := T)).2, Finset.card_univ, Fintype.card_coe]
    have ha : 0 < Fintype.card (InfinitePlace F) := Fintype.card_pos
    have hRT' := Finset.card_le_card hRT
    omega
  let g := sAdelePrincipalValue F hRT f
  let G := sAdeleSchwartzToGlobal F T f
  let G' := sAdeleSchwartzToGlobal F T g
  have hord := sLocalPolarPrincipalValue_image_order hRT τ hT G' G
    (sLocalPrincipalValue_homogeneous_comm hRT hne ω f).symm (0 : ℂ)
  change meromorphicOrderAt (fun z ↦ globalIdelicZFunction G' (ideleClassNormTwist τ z)) 0 =
    (sLocalFinitePoleMultiplicity R c : WithTop ℤ) +
      meromorphicOrderAt (fun z ↦ globalIdelicZFunction G (ideleClassNormTwist τ z)) 0 at hord
  have hgOrder : (r : WithTop ℤ) ≤ meromorphicOrderAt
      (fun z ↦ globalIdelicZFunction G' (ideleClassNormTwist τ z)) 0 := by
    rw [hord, hr]
    exact le_add_of_nonneg_right ((globalIdelicZFunction_entire_of_vanishing (f := G)
      (sAdeleSchwartzToGlobal_mem_polarSubspace ⟨f, hf⟩) τ).analyticAt 0).meromorphicOrderAt_nonneg
  have hi := sLocalPrincipalValue_insertion_order (T := R) τ hT g 0
    (show 0 < sLocalFinitePoleMultiplicity R c from hr.symm ▸ hrpos)
  have htriv : ideleClassNormTwist τ 0 = 1 := (sLocalPrincipalValue_global_chart_zero τ).trans hτ₀
  dsimp only at hi
  rw [sLocalPrincipalValue_global_euler_order τ 0 (by simp), ite_eq_left htriv] at hi
  have hz (z : ℂ) : twistAt(c, z) = twistAt(b, z) := by
    change twistAt(twistAt(b, (0 : ℂ)), z) = _
    rw [normTwist_normTwist, add_zero]
  have hgO : (r : WithTop ℤ) ≤
      meromorphicOrderAt (fun z ↦ sLocalIdelicZFunction g (twistAt(c, z))) 0 +
        (((-1 : ℤ) : WithTop ℤ) + (m : WithTop ℤ)) := by
    have h := hi.symm ▸ hgOrder
    simpa only [hz] using h
  have hshift := (sLocalPrincipalValue_bound_shift
    (meromorphicOrderAt (fun z ↦ sLocalIdelicZFunction g (twistAt(c, z))) 0)
    m (r + 1) (by omega) (by omega) True)
  have hbnd := hshift.mpr (by simpa only [ite_true, Nat.add_sub_cancel] using hgO)
  have hk := (sLocalPrincipalValue_coeff_order g c (r + 1)).mpr hbnd (m - r)
    (by omega) (Nat.sub_le _ _)
  simpa only [hc, m, r] using hk

local notation "pairJet(" c ", " n ", " f ")" =>
  iteratedDeriv n (fun z : ℂ ↦ sLocalIdelicZFunction (sAdeleSchwartzFourier f)
      (dualQuasiCharacter (m(T)) (isProperMap_sIdeleQuotientNorm F T).continuous (twistAt(c, z)))) 0

private theorem sLocalPW_zeroMomentPV_le_primary (χ : PontryaginDual J₁(T)) (p : Vℚ) :
    Rₚ₀(p, χ) ≤ Rₚ(p, χ) := by
  change (H₀(χ)).map (PVₚ(p, χ)) ≤ (PVₚ(p, χ)).range
  rw [← Submodule.map_top]
  exact Submodule.map_mono le_top

private theorem sLocalPW_trivial_shifted_polar_kernel (χ : PontryaginDual J₁(T)) (p : Vℚ)
    (c : QuasiCharacter J(T)) (hc : c = 1)
    (hcomp : normOneRestriction (m(T)) c = (⟨Circle.coeHom, continuous_subtype_val⟩ : Circle →ₜ* ℂ).comp χ)
    (hr : 0 < sLocalFinitePoleMultiplicity (sLocalPrimaryPlaces T p) c) :
    Rₚ₀(p, χ) ≤ (sLocalThetaPrincipalPartCoeff χ c hcomp
      (sLocalRhoPoleOrder c - sLocalFinitePoleMultiplicity (sLocalPrimaryPlaces T p) c)).ker := by
  let P := sLocalPrimaryPlaces T p
  let hP := sLocalPrimaryPlaces_subset T p
  have hN : sLocalFinitePoleMultiplicity P c = P.card := by
    rw [hc]
    exact sLocalFinitePoleMultiplicity_one P hP
  have hne : P.Nonempty := Finset.card_pos.mp (hN ▸ hr)
  intro y hy
  obtain ⟨x, hx, hy'⟩ := Submodule.mem_map.mp hy
  obtain ⟨f, hf, hx'⟩ := Submodule.mem_map.mp hx
  rw [← hy', ← hx']
  have hPV : PVₚ(p, χ) (q(T, χ) f) =
      q(T, χ) (sAdelePrincipalValue F hP f) :=
    sLocalHomogeneousThetaPrincipalValue_mk hP χ f
  rw [hPV]
  change sLocalPrincipalPartCoeff c (sLocalRhoPoleOrder c - sLocalFinitePoleMultiplicity P c)
    (sAdelePrincipalValue F hP f) = 0
  rw [hN, hc]
  exact sLocalPW_exceptional_polar_vanishes P hP hne f hf

/-- The leading correcting-factor coefficient allows the next reflected jet to
be recovered from the Laurent coefficient and the preceding reflected jets. -/
private theorem sLocalPW_next_jet_from_polar (χ : PontryaginDual J₁(T)) (p : Vℚ)
    (c : QuasiCharacter J(T))
    (hcomp : normOneRestriction (m(T)) c = (⟨Circle.coeHom, continuous_subtype_val⟩ : Circle →ₜ* ℂ).comp χ)
    (r : ℕ) (hr : r = sLocalFinitePoleMultiplicity (sLocalPrimaryPlaces T p) c)
    (hrpos : 0 < r)
    (hA : Rₚ₀(p, χ) ≤ (sLocalThetaPrincipalPartCoeff χ c hcomp (sLocalRhoPoleOrder c - r)).ker) :
    ∃ d : StrongDual ℂ (Θ(T, χ)), Rₚ₀(p, χ) ≤ d.ker ∧
      ∀ f : B(T), d (q(T, χ) f) = pairJet(c, r, f) := by
  let m := sLocalRhoPoleOrder c
  let a := sLocalThetaPrincipalPartCoeff χ c hcomp (m - r)
  have hrm : r ≤ m := hr.trans_le (sLocalPrincipalValue_multiplicity_le (sLocalPrimaryPlaces T p) c)
  let hRange := sLocalPW_zeroMomentPV_le_primary χ p
  let C (l : ℕ) := complexResidue (fun z : ℂ ↦ sLocalRhoFactor (twistAt(c, z)) *
    z ^ ((m : ℤ) - (l : ℤ) - 1)) 0
  have hm : 0 < m := hrpos.trans_le hrm
  have hC : C 0 ≠ 0 := by
    intro h₀
    apply sLocalPrincipalPartCoeff_leading_ne_zero c hm
    apply ContinuousLinearMap.ext
    intro f
    change sLocalPrincipalPartCoeff c m f = (0 : ℂ)
    have h := sLocalPrincipalPartCoeff_lower_formula c f m hm le_rfl
    change sLocalPrincipalPartCoeff c m f =
      ∑ l ∈ Finset.range (m - m + 1), C l *
        (pairJet(c, m - m - l, f) / ((m - m - l).factorial : ℂ)) at h
    simp only [Nat.sub_self, Nat.zero_add, Finset.sum_range_one] at h
    exact h.trans (by rw [h₀, zero_mul])
  let j (l : Fin r) : Iₚ(p, χ) := ⟨(c, r - (l.val + 1)), hcomp, by rw [← hr]; omega⟩
  let B : StrongDual ℂ (Θ(T, χ)) :=
    ∑ l : Fin r, (C (l.val + 1) / (((r - (l.val + 1)).factorial : ℕ) : ℂ)) • sLocalOrbitalFourierJet (j l)
  let d := ((r.factorial : ℂ) / C 0) • (a - B)
  have hB : Rₚ₀(p, χ) ≤ B.ker := by
    intro y hy
    apply LinearMap.mem_ker.mpr
    change B y = 0
    simp only [B, sum_apply, smul_apply]
    exact Finset.sum_eq_zero fun l _ ↦ by
      rw [show sLocalOrbitalFourierJet (j l) y = 0 from
        (sLocalOrbitalFourierJet_range_le_ker p χ (j l)) (hRange hy), smul_zero]
  refine ⟨d, ?_, fun f ↦ ?_⟩
  · intro y hy
    change ((r.factorial : ℂ) / C 0) • (a y - B y) = 0
    rw [show a y = 0 from hA hy, show B y = 0 from hB hy, sub_zero, smul_zero]
  · have hrow (f : B(T)) :
        a (q(T, χ) f) = C 0 * (pairJet(c, r, f) / (r.factorial : ℂ)) + B (q(T, χ) f) := by
      change sLocalPrincipalPartCoeff c (m - r) f = _
      have h := sLocalPrincipalPartCoeff_lower_formula c f (m - r) hm (Nat.sub_le _ _)
      dsimp only at h
      rw [show m - (m - r) = r by omega] at h
      change sLocalPrincipalPartCoeff c (m - r) f =
        ∑ l ∈ Finset.range (r + 1), C l * (pairJet(c, r - l, f) / ((r-l).factorial : ℂ)) at h
      rw [h, Finset.sum_range_succ', Nat.sub_zero, add_comm]
      congr 1
      rw [← Fin.sum_univ_eq_sum_range]
      simp only [B, sum_apply, smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [show sLocalOrbitalFourierJet (j l) (q(T, χ) f) =
        pairJet(c, r - (l.val + 1), f) from sLocalOrbitalFourierJet_mk (j l) f]
      ring
    change ((r.factorial : ℂ) / C 0) * (a (q(T, χ) f) - B (q(T, χ) f)) = pairJet(c, r, f)
    rw [hrow, add_sub_cancel_right]
    have hfact : (r.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr r.factorial_ne_zero
    field_simp

private theorem sLocalPW_ambient_coordinates (χ : PontryaginDual J₁(T)) (p : Vℚ)
    (i : Iₚ(p, χ)) :
    ∃ d a : StrongDual ℂ (Θ(T, χ)), Rₚ₀(p, χ) ≤ d.ker ∧ Rₚ₀(p, χ) ≤ a.ker ∧
      ∀ f : B(T), d (q(T, χ) f) = jet(i, f) ∧ a (q(T, χ) f) = polar(i, f) := by
  classical
  let P := sLocalPrimaryPlaces T p
  let c := i.val.1
  let r := sLocalFinitePoleMultiplicity P c
  let m := sLocalRhoPoleOrder c
  let n := sLocalPWOrbitalOrder i
  have hr : i.val.2 < r := i.property.2
  have hrpos : 0 < r := (Nat.zero_le _).trans_lt hr
  have hrm : r ≤ m := sLocalPrincipalValue_multiplicity_le P c
  have hn : n ≤ r := by
    change i.val.2 + (if c = 1 then 1 else 0) ≤ r
    split <;> omega
  let a := sLocalThetaPrincipalPartCoeff χ c i.property.1 (m - n)
  have hae (f : B(T)) : a (q(T, χ) f) = polar(i, f) := by
    refine (sLocalThetaPrincipalPartCoeff_mk χ c i.property.1 (m - n) f).trans ?_
    have hcast : (-(m - n : ℕ) : ℤ) = -(m : ℤ) + n := by
      rw [Nat.cast_sub (hn.trans hrm)]
      ring
    exact congrArg (sLocalZLaurentCoeff f c) hcast
  let hRange := sLocalPW_zeroMomentPV_le_primary χ p
  by_cases hn' : n < r
  · let j : Iₚ(p, χ) := ⟨(c, n), i.property.1, hn'⟩
    exact ⟨sLocalOrbitalFourierJet j, a,
      hRange.trans (sLocalOrbitalFourierJet_range_le_ker p χ j),
      hRange.trans (sLocalOrbitalPrincipalPart_range_le_ker p χ j),
      fun f ↦ ⟨sLocalOrbitalFourierJet_mk j f, hae f⟩⟩
  have hnr : n = r := le_antisymm hn (le_of_not_gt hn')
  have hc : c = 1 := by
    by_contra hc
    have he : n = i.val.2 := by
      change i.val.2 + (if c = 1 then 1 else 0) = i.val.2
      rw [ite_eq_right hc, add_zero]
    exact hn' (he ▸ hr)
  have hA : Rₚ₀(p, χ) ≤ a.ker := by
    change Rₚ₀(p, χ) ≤ (sLocalThetaPrincipalPartCoeff χ c i.property.1 (m - n)).ker
    rw [hnr]
    exact sLocalPW_trivial_shifted_polar_kernel χ p c hc i.property.1 hrpos
  obtain ⟨d, hD, hd⟩ := sLocalPW_next_jet_from_polar χ p c i.property.1 r rfl hrpos (hnr ▸ hA)
  refine ⟨d, a, hD, hA, fun f ↦ ⟨?_, hae f⟩⟩
  change d (q(T, χ) f) = pairJet(c, n, f)
  rw [hnr]
  exact hd f

end

/-- Paper: Theorem 8.4.3.4(1), p. 477. On a subspace of the zero-moment isotype, the
shifted reflected jet and signed Laurent coefficient descend to its orbital quotient. -/
theorem exists_sLocalPWOrbitalCoordinates (χ : PontryaginDual J₁(T)) (p : Vℚ)
    (W : Submodule ℂ (Θ(T, χ))) (_hW : W ≤ H₀(χ)) (i : Iₚ(p, χ)) :
    ∃ d a : StrongDual ℂ (SLocalPWOrbitalQuotient χ p W),
      ∀ (x : W) (f : B(T)), f ∈ Z₀(T) → q(T, χ) f = x.val →
        d (classOf(χ, p, W) x) = jet(i, f) ∧ a (classOf(χ, p, W) x) = polar(i, f) := by
  obtain ⟨d, a, hd, ha, he⟩ := sLocalPW_ambient_coordinates χ p i
  let N := (Rₚ₀(p, χ)).comap W.subtype
  let d' := N.liftQL (d.comp W.subtypeL) (fun _ hx ↦ hd hx)
  let a' := N.liftQL (a.comp W.subtypeL) (fun _ hx ↦ ha hx)
  refine ⟨d', a', fun x f _ hf ↦ ?_⟩
  change d x.val = jet(i, f) ∧ a x.val = polar(i, f)
  rw [← hf]
  exact he f

/-- Paper: Theorem 8.4.3.4(1), p. 477. The Fourier functional on the level
quotient evaluates the reflected derivative at its shifted order. -/
def sLocalPWOrbitalFourierJet {χ : PontryaginDual J₁(T)} {p : Vℚ}
    (W : Submodule ℂ (Θ(T, χ))) (hW : W ≤ H₀(χ)) (i : Iₚ(p, χ)) :
    StrongDual ℂ (SLocalPWOrbitalQuotient χ p W) :=
  (exists_sLocalPWOrbitalCoordinates χ p W hW i).choose

/-- Paper: Theorem 8.4.3.4(1), p. 477. The polar functional on the level quotient
takes the Laurent coefficient with exponent minus the pole order plus the shifted offset. -/
def sLocalPWOrbitalPrincipalPart {χ : PontryaginDual J₁(T)} {p : Vℚ}
    (W : Submodule ℂ (Θ(T, χ))) (hW : W ≤ H₀(χ)) (i : Iₚ(p, χ)) :
    StrongDual ℂ (SLocalPWOrbitalQuotient χ p W) :=
  (exists_sLocalPWOrbitalCoordinates χ p W hW i).choose_spec.choose

/-- Paper: Theorem 8.4.3.4, p. 477. On a representative the two quotient
functionals are the derivative in the original norm direction and the signed Laurent coefficient. -/
theorem sLocalPWOrbitalCoordinates_mk {χ : PontryaginDual J₁(T)} {p : Vℚ}
    (W : Submodule ℂ (Θ(T, χ))) (hW : W ≤ H₀(χ)) (i : Iₚ(p, χ)) (x : W)
    (f : B(T)) (hf₀ : f ∈ Z₀(T)) (hf : q(T, χ) f = x.val) :
    sLocalPWOrbitalFourierJet W hW i (classOf(χ, p, W) x) = jet(i, f) ∧
      sLocalPWOrbitalPrincipalPart W hW i (classOf(χ, p, W) x) = polar(i, f) :=
  (exists_sLocalPWOrbitalCoordinates χ p W hW i).choose_spec.choose_spec x f hf₀ hf

local notation "height(" c ")" =>
  (existsUnique_complexPower ((c).comp (sIdeleQuotientNorm_exists_section F T).choose)).exists.choose

/-- Paper: Theorem 8.4.3.4(1), p. 477. The individual polar systems use condition
(8.3.2.4) on the enlarged stage. -/
def sLocalPWOrbitalPolarBound (p : Vℚ) (χ : PontryaginDual J₁(T)) : Prop :=
  SLocalPolarLaurentBound (F := F) (S := T) p χ

local notation "circleToComplex" => (⟨Circle.coeHom, continuous_subtype_val⟩ : Circle →ₜ* ℂ)
local notation "component(" c ", " χ ")" =>
  (normOneRestriction (m(T)) c = (circleToComplex).comp χ)
local notation "unitaryChart(" η ")" => (fun z ↦ twistAt((circleToComplex).comp η, z))

section

/-- A single unitary chart parametrizes the full component of a fixed norm-one character. -/
private theorem sLocalPW_orbital_chart (χ : PontryaginDual J₁(T)) :
    ∃ η : PontryaginDual J(T),
      (∀ z : ℂ, component(unitaryChart(η) z, χ)) ∧
      (∀ c : QuasiCharacter J(T), component(c, χ) → ∃ z, c = unitaryChart(η) z) ∧
      Injective (unitaryChart(η)) := by
  obtain ⟨τ, hτ⟩ := sIdeleQuotientNorm_exists_section F T
  obtain ⟨η, ⟨hη, hητ⟩, _⟩ := existsUnique_sLocalNormSectionCharacter τ hτ χ
  obtain ⟨e, he⟩ := sIdeleQuotient_quasiCharacterParametrization F T τ hτ
  have hcomp (z : ℂ) : component(unitaryChart(η) z, χ) :=
    ContinuousMonoidHom.ext fun g ↦
      (normOneRestriction_unitaryChart _ (isProperMap_sIdeleQuotientNorm F T).continuous η z g).trans
        (congrArg Subtype.val (DFunLike.congr_fun hη g))
  have hchart (z : ℂ) : e (unitaryChart(η) z) = (z, χ) := by
    let c := unitaryChart(η) z
    apply Prod.ext
    · refine (existsUnique_complexPower (c.comp τ)).unique (he c).1 fun r ↦ ?_
      change (η (τ r) : ℂ) * (((m(T) (τ r)).val : ℝ) : ℂ) ^ z = ((r.val : ℝ) : ℂ) ^ z
      rw [hητ, hτ, Circle.coe_one, one_mul]
    · exact ContinuousMonoidHom.ext fun g ↦ Circle.ext <|
        ((he c).2 g).trans (DFunLike.congr_fun (hcomp z) g)
  refine ⟨η, hcomp, fun c hc ↦ ⟨(e c).1, e.injective ?_⟩, fun a b h ↦ ?_⟩
  · rw [hchart]
    exact Prod.ext rfl (ContinuousMonoidHom.ext fun g ↦ Circle.ext
      (((he c).2 g).trans (DFunLike.congr_fun hc g)))
  · exact congrArg Prod.fst ((hchart a).symm.trans ((congrArg e h).trans (hchart b)))

/-- At each added place the descended type is trivial on the inserted integral units. -/
private theorem sLocalPW_orbital_unramified (hST : S ⊆ T) (ω : PontryaginDual C₁)
    (hu : NormOneCharacterUnramifiedOutside ω S) (v : T) (hv : v.val ∉ S) :
    sLocalOrbitalUnramified (descend(hST, ω, hu)) v := by
  classical
  intro u
  let a := Units.map (v.val.adicCompletionIntegers F).subtype.toMonoidHom u
  let U (w : T) := (w.val.adicCompletion F)ˣ
  let s : ∀ w : T, U w := @Pi.mulSingle _ U _ (Classical.decEq _) v a
  let g : (SAdeleRing F T)ˣ := (ContinuousMulEquiv.prodUnits
    (InfiniteAdeleRing F) (∀ w : T, w.val.adicCompletion F)).symm
      (1, (ContinuousMulEquiv.piUnits (M := fun w : T ↦ w.val.adicCompletion F)).symm s)
  have hsSame : s v = a := @Pi.mulSingle_eq_same T U _ (Classical.decEq T) v a
  have hsOther (w : T) (hw : w ≠ v) : s w = 1 :=
    @Pi.mulSingle_eq_of_ne T U _ (Classical.decEq T) v w hw a
  have hg : g ∈ relativeIntegralIdeleUnits F S T := by
    apply (mem_relativeIntegralIdeleUnits_iff g).mpr
    refine ⟨rfl, fun w hw ↦ ?_, fun w _ ↦ ?_⟩
    · have hwv : w ≠ v := fun h ↦ hv (h ▸ hw)
      change (s w).val = 1
      rw [hsOther w hwv, Units.val_one]
    · change (s w).val ∈ w.val.adicCompletionIntegers F ∧
        (s w).inv ∈ w.val.adicCompletionIntegers F
      by_cases hw : w = v
      · subst w
        rw [hsSame]
        exact ⟨u.val.property, u.inv.property⟩
      · rw [hsOther w hw]
        exact ⟨one_mem _, one_mem _⟩
  exact sLocalHomogeneousThetaToGlobal_equiv_of_unramified_units hST hu
    (sLocalOrbitalUnitInsert v u) ⟨g, hg⟩ rfl

/-- An integer imaginary twist of a local period fixes the character on the uniformizer. -/
private theorem sLocalPW_orbital_period (v : T) (c : QuasiCharacter J(T)) (n : ℤ) :
    twistAt(c, (((n : ℝ) * (2 * Real.pi / Real.log (v.val.asIdeal.absNorm : ℝ)) : ℝ) : ℂ) * Complex.I)
        (sLocalOrbitalInsert v (sLocalOrbitalUniformizer v)) =
      c (sLocalOrbitalInsert v (sLocalOrbitalUniformizer v)) := by
  let u := sLocalOrbitalUniformizer v
  let g := sLocalOrbitalInsert v u
  have hn : (((m(T) g).val : ℝ) : ℂ) = (‖u.val‖ : ℂ) := by
    have h := sLocalFiniteRestriction_norm (F := F) (S := T) v u
    change ((1 : PontryaginDual J(T)) g : ℂ) * (((m(T) g).val : ℝ) : ℂ) ^ (1 : ℂ) =
      (‖u.val‖ : ℂ) at h
    simpa only [PontryaginDual.one_apply, Circle.coe_one, one_mul, Complex.cpow_one] using h
  let r := Real.log (v.val.asIdeal.absNorm : ℝ)
  have hr : r ≠ 0 := by
    apply (Real.log_pos _).ne'
    exact_mod_cast HeightOneSpectrum.one_lt_absNorm v.val
  have hpos : (0 : ℝ) < ‖u.val‖ := norm_pos_iff.mpr u.ne_zero
  change c g * (((m(T) g).val : ℝ) : ℂ) ^ (((n : ℝ) * (2 * Real.pi / r) : ℝ) * Complex.I) = c g
  rw [hn, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne'),
    ← Complex.ofReal_log hpos.le, show Real.log ‖u.val‖ = -r from by
      rw [sLocalOrbitalUniformizer_norm, Real.log_inv]]
  have hz : ((-r : ℝ) : ℂ) * (((n : ℝ) * (2 * Real.pi / r) : ℝ) * Complex.I) =
      ((-n : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hr]
  rw [hz, Complex.exp_int_mul_two_pi_mul_I, mul_one]

end

section

/-- Away from the unit ball, each derivative of an expanding dilate gains any
prescribed inverse power of the dilation in the weighted supremum norm. -/
private theorem sLocalPW_dilate_decay
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : SchwartzMap E ℂ)
    (k j N : ℕ) (s : ℝ) (hs : 1 ≤ s) (x : E) (hx : 1 ≤ ‖x‖) :
    ‖x‖ ^ k * ‖iteratedFDeriv ℝ j (fun y ↦ f (s • y)) x‖ ≤
      f.seminorm ℝ (k + j + N) j / s ^ N := by
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  rw [le_div_iff₀ (pow_pos hs0 _), iteratedFDeriv_comp_const_smul s (f.smooth _)]
  simp only [norm_smul, norm_pow, Real.norm_of_nonneg hs0.le]
  have h := f.le_seminorm ℝ (k + j + N) j (s • x)
  rw [norm_smul, Real.norm_of_nonneg hs0.le, mul_pow] at h
  refine le_trans ?_ h
  calc
    _ = (s ^ j * s ^ N) * ‖x‖ ^ k * ‖iteratedFDeriv ℝ j f (s • x)‖ := by ring
    _ ≤ _ := by
      gcongr
      · rw [← pow_add]
        exact pow_le_pow_right₀ hs (by omega)
      · omega

/-- A smooth cutoff vanishing on the unit ball makes the expanding dilation
series summable in every Schwartz seminorm. -/
private theorem sLocalPW_dilation_series
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : SchwartzMap E ℂ) (r : ℝ) (hr : 1 < r) (c : ℂ)
    (β : E → ℝ) (hβ : ContDiff ℝ (⊤ : ℕ∞) β) (hzero : ∀ x, ‖x‖ < 1 → β x = 0)
    (hb : ∀ i, ∃ A : ℝ, ∀ x, ‖iteratedFDeriv ℝ i β x‖ ≤ A)
    (u : ℕ → SchwartzMap E ℂ) (hu : ∀ n x, u n x = β x • f ((r ^ n) • x)) :
    Summable (fun n ↦ c ^ n • u n) := by
  let : CompleteSpace (SchwartzMap E ℂ) := completeSpace_schwartzMap
  let p := schwartzSeminormFamily ℂ E ℂ
  let hp := schwartz_withSeminorms ℂ E ℂ
  -- Finitely many seminorms specify a neighborhood. Take the union of their finite tails.
  suffices h : ∀ i, Summable (fun n : ℕ ↦ p i (c ^ n • u n)) by
    classical
    rw [summable_iff_cauchySeq_finset, cauchySeq_finset_iff_sum_vanishing]
    intro U hU
    obtain ⟨⟨I, t⟩, ht, hsub⟩ := hp.hasBasis_zero_ball.mem_iff.mp hU
    have hv (i) := (h i).vanishing (Metric.ball_mem_nhds (0 : ℝ) ht)
    choose s hs using hv
    refine ⟨I.biUnion s, fun a ha ↦ hsub ?_⟩
    rw [Seminorm.mem_ball_zero]
    refine Seminorm.finset_sup_apply_lt ht fun i hi ↦ ?_
    have hsmall := hs i a (Finset.disjoint_of_subset_right (Finset.subset_biUnion_of_mem s hi) ha)
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hsmall
    exact (Finset.le_sum_of_subadditive (p i) (map_zero _).le (map_add_le_add _) _ _).trans_lt
      ((le_abs_self _).trans_lt hsmall)
  rintro ⟨k, j⟩
  -- Choose enough decay to dominate the geometric weight in this seminorm.
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt ‖c‖ hr
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hrN := pow_pos hr0 N
  choose A hA using hb
  let C := ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * max (A i) 0 *
    f.seminorm ℝ (k + (j - i) + N) (j - i)
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hbound (n : ℕ) : (u n).seminorm ℂ k j ≤ C / (r ^ n) ^ N := by
    apply SchwartzMap.seminorm_le_bound _ _ _ _ (div_nonneg hC (by positivity))
    intro x
    rw [show ⇑(u n) = _ from funext (hu n)]
    by_cases hx : ‖x‖ < 1
    · have hz : (fun y ↦ β y • f ((r ^ n) • y)) =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx] with y hy
        simp [hzero y hy]
      rw [(hz.iteratedFDeriv ℝ j).eq_of_nhds]
      simpa using
        (div_nonneg hC (show 0 ≤ (r ^ n) ^ N by positivity))
    · calc
        _ ≤ ‖x‖ ^ k * ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
            ‖iteratedFDeriv ℝ i β x‖ *
            ‖iteratedFDeriv ℝ (j - i) (fun y ↦ f ((r ^ n) • y)) x‖ := by
              gcongr
              exact norm_iteratedFDeriv_smul_le hβ ((f.smooth ⊤).comp (contDiff_const_smul _))
                x (mod_cast le_top)
        _ ≤ _ := by
          dsimp only [C]
          rw [Finset.mul_sum, Finset.sum_div]
          apply Finset.sum_le_sum
          intro i hi
          calc
            _ = (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i β x‖ *
                (‖x‖ ^ k * ‖iteratedFDeriv ℝ (j - i) (fun y ↦ f ((r ^ n) • y)) x‖) := by ring
            _ ≤ _ := by
              rw [mul_div_assoc]
              gcongr
              · exact (hA i x).trans (le_max_left _ _)
              · exact sLocalPW_dilate_decay f k (j - i) N _
                  (one_le_pow₀ hr.le) x (le_of_not_gt hx)
  have hgeo := summable_geometric_of_lt_one (div_nonneg (norm_nonneg c) hrN.le)
    ((div_lt_one hrN).mpr hN)
  refine Summable.of_nonneg_of_le (fun n ↦ apply_nonneg (p (k, j)) _) (f := fun n ↦ (‖c‖ / r ^ N) ^ n * C)
    (fun n ↦ ?_) (hgeo.mul_right C)
  change (c ^ n • u n).seminorm ℂ k j ≤ _
  rw [map_smul_eq_mul, norm_pow, div_pow]
  calc
    _ ≤ ‖c‖ ^ n * (C / (r ^ n) ^ N) := by
      gcongr
      exact hbound n
    _ = _ := by rw [← pow_mul, Nat.mul_comm n N, pow_mul]; ring

/-- The expanding dilates agree outside a fixed ball with the terms of a
summable Schwartz series, even after geometric rescaling. -/
private theorem sLocalPW_exterior_dilates
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (f : SchwartzMap E ℂ) (r : ℝ) (hr : 1 < r) (c : ℂ) :
    ∃ e : ℕ → SchwartzMap E ℂ, Summable e ∧
      ∀ n x, 2 ≤ ‖x‖ → e n x = c ^ n * f ((r ^ n) • x) := by
  let b : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩
  let β (x : E) := 1 - b x
  have hs : ContDiff ℝ (⊤ : ℕ∞) β := contDiff_const.sub b.contDiff
  have ht : β.HasTemperateGrowth :=
    (Function.HasTemperateGrowth.const _).sub (b.hasCompactSupport.hasTemperateGrowth b.contDiff)
  have hz (x : E) (hx : ‖x‖ < 1) : β x = 0 := by
    simp [β, b.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr hx.le)]
  have hb (i : ℕ) : ∃ A : ℝ, ∀ x, ‖iteratedFDeriv ℝ i β x‖ ≤ A := by
    obtain ⟨A, -, hA⟩ := b.hasCompactSupport.exists_bound_iteratedFDeriv b.contDiff i
    refine ⟨A + 1, fun x ↦ ?_⟩
    cases i with
    | zero =>
      rw [norm_iteratedFDeriv_zero]
      have h := hA 0 le_rfl x
      rw [norm_iteratedFDeriv_zero] at h
      exact (norm_sub_le (1 : ℝ) (b x)).trans (by rw [norm_one]; linarith)
    | succ i =>
      dsimp only [β]
      rw [fun_iteratedFDeriv_sub_apply contDiffAt_const (b.contDiff.contDiffAt.of_le (mod_cast le_top)),
        iteratedFDeriv_succ_const, Pi.zero_apply, zero_sub, norm_neg]
      linarith [hA _ le_rfl x]
  have hr0 : 0 < r := zero_lt_one.trans hr
  let d (n : ℕ) := (LinearEquiv.smulOfNeZero ℝ E (r ^ n) (pow_ne_zero _ hr0.ne')).toContinuousLinearEquiv
  let u (n : ℕ) := SchwartzMap.smulLeftCLM ℂ β (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (d n) f)
  have hu (n : ℕ) (x : E) : u n x = β x • f ((r ^ n) • x) := by
    dsimp only [u]
    rw [SchwartzMap.smulLeftCLM_apply_apply ht]; rfl
  have H := sLocalPW_dilation_series f r hr c β hs hz hb u hu
  refine ⟨fun n ↦ c ^ n • u n, H, fun n x hx ↦ ?_⟩
  change c ^ n * u n x = _
  rw [hu, show β x = 1 by
    change 1 - b x = 1
    rw [b.zero_of_le_dist (by simpa only [dist_zero_right] using hx), sub_zero], one_smul]

/-- Summing the dilates outside a ball solves the dilation difference equation
there. The cutoff keeps its solution Schwartz at the origin. -/
private theorem sLocalPW_dilation_tail
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (f : SchwartzMap E ℂ) (r : ℝ) (hr : 1 < r) (c : ℂ) :
    ∃ h : SchwartzMap E ℂ, ∀ x, 2 ≤ ‖x‖ → f x = h x - c * h (r • x) := by
  obtain ⟨u, H, hu⟩ := sLocalPW_exterior_dilates f r hr c
  have hr0 : 0 < r := zero_lt_one.trans hr
  -- On the exterior the cutoff is one, so the shifted series cancels all but its first term.
  let h := ∑' n : ℕ, u n
  refine ⟨h, fun x hx ↦ ?_⟩
  have he (y : E) (hy : 2 ≤ ‖y‖) : HasSum (fun n : ℕ ↦ c ^ n * f ((r ^ n) • y)) (h y) := by
    let e := (BoundedContinuousFunction.evalCLM ℂ y).comp (SchwartzMap.toBoundedContinuousFunctionCLM ℂ E ℂ)
    convert H.hasSum.mapL e using 1
    · exact funext fun n ↦ (hu n y hy).symm
    · rfl
  have hrx : 2 ≤ ‖r • x‖ := by
    rw [norm_smul, Real.norm_of_nonneg hr0.le]
    exact hx.trans (le_mul_of_one_le_left (norm_nonneg _) hr.le)
  have htail : HasSum (fun n : ℕ ↦ c ^ (n + 1) * f ((r ^ (n + 1)) • x)) (c * h (r • x)) := by
    convert (he _ hrx).mul_left c using 1
    funext n
    rw [smul_smul, pow_succ r, pow_succ c]
    ring
  have h' := (hasSum_nat_add_iff (f := fun n : ℕ ↦ c ^ n * f ((r ^ n) • x)) 1).mp htail
  have heq := h'.unique (he x hx)
  simp only [Finset.sum_range_one, pow_zero, one_smul, one_mul] at heq
  linear_combination heq

open scoped Classical TensorProduct in
/-- Apply the exterior dilation equation in the mixed real and complex
coordinates of the infinite adeles. -/
private theorem sLocalPW_dilation_tail_arch
    (a : SchwartzBruhat (Multiplicative (InfiniteAdeleRing F))) (u : InfiniteAdeleRing F)
    (r : ℝ) (hr : 1 < r) (c : ℂ) (hm : InfiniteAdeleRing.ringEquiv_mixedSpace F u =
      algebraMap ℝ (mixedEmbedding.mixedSpace F) r) :
    ∃ g : SchwartzBruhat (Multiplicative (InfiniteAdeleRing F)), ∀ y : InfiniteAdeleRing F,
      2 ≤ ‖InfiniteAdeleRing.ringEquiv_mixedSpace F y‖ → a (Multiplicative.ofAdd y) =
        g (Multiplicative.ofAdd y) - c * g (Multiplicative.ofAdd (u * y)) := by
  let mix := InfiniteAdeleRing.ringEquiv_mixedSpace F
  have ha := (mem_archimedeanSchwartzBruhat_iff (F := F) (fun y ↦ a (Multiplicative.ofAdd y))).mp a.property
  let f := ha.choose
  have H := sLocalPW_dilation_tail (E := mixedEmbedding.mixedSpace F) f r hr c
  let J := (archimedeanSchwartzBruhat_equiv (F := F)).choose
  refine ⟨J H.choose, fun y hy ↦ ?_⟩
  rw [(archimedeanSchwartzBruhat_equiv (F := F)).choose_spec,
    (archimedeanSchwartzBruhat_equiv (F := F)).choose_spec, map_mul, hm, ← Algebra.smul_def]
  exact (ha.choose_spec y).symm.trans (H.choose_spec (mix y) hy)

open scoped Classical TensorProduct in
/-- On the small-stage Fourier side, an archimedean dilation leaves each
finite factor unchanged. The archimedean tail equation therefore reduces an
arbitrary test modulo a dilation difference to a compactly supported test. -/
private theorem sLocalPW_dilation_tail_adelic
    (u : (SAdeleRing F S)ˣ) (r : ℝ) (hr : 1 < r)
    (hm : InfiniteAdeleRing.ringEquiv_mixedSpace F u.val.1 =
      algebraMap ℝ (mixedEmbedding.mixedSpace F) r) (hf : u.val.2 = 1)
    (c : ℂ) (f : B(S)) :
    ∃ h : B(S), HasCompactSupport (fun y : Multiplicative (SAdeleRing F S) ↦
      f y - (h y - c * h (Multiplicative.ofAdd (u.val * y.toAdd)))) := by
  classical
  let C : Submodule ℂ (B(S)) :=
    { carrier := {g | HasCompactSupport g.val}
      zero_mem' := HasCompactSupport.zero
      add_mem' := fun ha hb ↦ ha.add hb
      smul_mem' := fun z _ ha ↦ ha.smul_left (f := fun _ ↦ z) }
  let D : Module.End ℂ (B(S)) := LinearMap.id - c • unitTranslateEnd (R := SAdeleRing F S) u⁻¹
  have hD (g : B(S)) (x : SAdeleRing F S) : D g (Multiplicative.ofAdd x) =
      g (Multiplicative.ofAdd x) - c * g (Multiplicative.ofAdd (u.val * x)) := by
    change _ - c * g (Multiplicative.ofAdd (↑((u⁻¹)⁻¹) * x)) = _
    rw [inv_inv]
    rfl
  let P := C ⊔ D.range
  let e := (sAdeleSchwartz_inductiveTensor_equiv F S).choose

  have hP : P.mkQ = 0 := by
    refine sLocalAbsolutePW_tensor_ext (E := SchwartzBruhat (Multiplicative (InfiniteAdeleRing F)))
      (W := fun w : S ↦ SchwartzBruhat (Multiplicative (w.val.adicCompletion F)))
      e.toLinearEquiv.toLinearMap e.surjective _ _ ?_
    intro a b
    let mix := InfiniteAdeleRing.ringEquiv_mixedSpace F
    have H := sLocalPW_dilation_tail_arch a u.val.1 r hr c hm
    let g := H.choose
    let mk (a' : SchwartzBruhat (Multiplicative (InfiniteAdeleRing F))) :=
      e (TensorProduct.tmul ℂ a' (PiTensorProduct.tprod ℂ b))
    have hmk (a') (x : SAdeleRing F S) : mk a' (Multiplicative.ofAdd x) =
        a' (Multiplicative.ofAdd x.1) * ∏ w : S, b w (Multiplicative.ofAdd (x.2 w)) := by
      with_reducible exact (sAdeleSchwartz_inductiveTensor_equiv F S).choose_spec a' b x
    change P.mkQ (mk a) = 0
    apply (Submodule.Quotient.mk_eq_zero P).mpr
    refine Submodule.mem_sup.mpr ⟨mk a - D (mk g), ?_, D (mk g), ⟨_, rfl⟩, sub_add_cancel _ _⟩
    let K := mix.symm '' Metric.closedBall 0 2
    let L (w : S) := tsupport (fun z : w.val.adicCompletion F ↦ b w (Multiplicative.ofAdd z))
    have hK : IsCompact K := (isCompact_closedBall _ _).image (continuous_infiniteAdeleRingEquivMixedSpace_symm F)
    have hL (w : S) : IsCompact (L w) := ((mem_finitePlaceSchwartz_iff F w.val _).mp
      ⟨b w, fun _ ↦ rfl⟩).2
    change HasCompactSupport (fun x : SAdeleRing F S ↦ mk a (Multiplicative.ofAdd x) -
      D (mk g) (Multiplicative.ofAdd x))
    apply HasCompactSupport.of_support_subset_isCompact (hK.prod (isCompact_univ_pi hL))
    intro x hx
    have hfin : (u.val * x).2 = x.2 := by change u.val.2 * x.2 = _; rw [hf, one_mul]
    rw [Function.mem_support, hD, hmk, hmk, hmk, hfin] at hx
    refine ⟨⟨mix x.1, mem_closedBall_zero_iff.mpr ?_, mix.symm_apply_apply _⟩, ?_⟩
    · by_contra! h
      apply hx
      have ha : a (Multiplicative.ofAdd x.1) = g (Multiplicative.ofAdd x.1) -
          c * g (Multiplicative.ofAdd ((u.val * x).1)) := H.choose_spec _ h.le
      rw [ha]
      ring
    · intro w _
      apply subset_tsupport
      intro hz
      have H : (∏ i : S, b i (Multiplicative.ofAdd (x.2 i))) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ w) hz
      exact hx (by rw [H]; ring)
  obtain ⟨k, hk, _, ⟨h, rfl⟩, hh⟩ := Submodule.mem_sup.mp
    ((Submodule.Quotient.mk_eq_zero P).mp (LinearMap.congr_fun hP f))
  refine ⟨h, ?_⟩
  convert (show HasCompactSupport k.val from hk) using 1
  funext y
  change f (Multiplicative.ofAdd y.toAdd) -
    (h (Multiplicative.ofAdd y.toAdd) - c * h (Multiplicative.ofAdd (u.val * y.toAdd))) = _
  rw [← hD h y.toAdd, ← hh]
  exact add_sub_cancel_right _ _

/-- A compact Fourier correction with the same two moments as the tail
solution makes the solution polar. Translating that correction still has
compact Fourier support, so the compact remainder is polar as well. -/
private theorem sLocalPW_dilation_compact_remainder
    (u : (SAdeleRing F S)ˣ) (r : ℝ) (hr : 1 < r)
    (hm : InfiniteAdeleRing.ringEquiv_mixedSpace F u.val.1 =
      algebraMap ℝ (mixedEmbedding.mixedSpace F) r) (hf : u.val.2 = 1)
    (c : ℂ) (f : B(S)) (hpol : f ∈ Z₀(S)) :
    ∃ k h : B(S), k ∈ Z₀(S) ∧ HasCompactSupport (sAdeleSchwartzFourier k).val ∧
      h ∈ Z₀(S) ∧ f = k + (h - c • schwartzBruhatUnitTranslate u h) := by
  obtain ⟨L, hL⟩ := sLocal_fourier_continuousLinear (F := F) (S := S)
  obtain ⟨m, hmul⟩ := sLocalAbsolutePW_translate_fourier u
  let d := c * ((m : ℝ) : ℂ)
  obtain ⟨g, hg⟩ := sLocalPW_dilation_tail_adelic u r hr hm hf d
    (sAdeleSchwartzFourier f)
  let h := sAdeleSchwartzFourier (sAdeleSchwartzFourier (sAdeleSchwartzFourier g))
  have hF : sAdeleSchwartzFourier h = g := sLocalAbsolutePW_fourier_inv g
  obtain ⟨a, ha, ha0, ha1⟩ := sLocalPWCompactTests_moments_surjective (le_rfl (a := S)) univ univ_mem
    (h (Multiplicative.ofAdd 0)) (g (Multiplicative.ofAdd 0))
  obtain ⟨a', haa, hac, -⟩ := (mem_sLocalPWCompactTests le_rfl univ a).mp ha
  rw [sLocalAbsolutePW_transition_self] at haa
  subst a'
  have hpolar : h - a ∈ Z₀(S) := by
    apply (mem_sAdelePolarSubspace _).mpr
    refine ⟨sub_eq_zero.mpr ha0.symm, ?_⟩
    rw [← hL, map_sub]
    change L h (Multiplicative.ofAdd 0) - L a (Multiplicative.ofAdd 0) = 0
    rw [hL, hL, hF, ha1, sub_self]
  let D := LinearMap.id - c • unitTranslateEnd (R := SAdeleRing F S) u
  have hp (b : B(S)) (y : Multiplicative (SAdeleRing F S)) :
      L (D b) y = L b y - d * L b (Multiplicative.ofAdd (u.val * y.toAdd)) := by
    change L (b - c • schwartzBruhatUnitTranslate u b) y = _
    rw [map_sub, map_smul]
    change L b y - c * L (schwartzBruhatUnitTranslate u b) (Multiplicative.ofAdd y.toAdd) = _
    rw [hL (schwartzBruhatUnitTranslate _ _), hmul, ← hL b, ← mul_assoc]
  have he : HasCompactSupport (L (f - D h)).val := by
    convert hg using 1
    funext y
    rw [map_sub]
    change L f y - L (D h) y = _
    rw [hp, hL f, hL h, hF]
  have haL : HasCompactSupport (L a).val := hL a ▸ hac
  have haD : HasCompactSupport (L (D a)).val := by
    let e : SAdeleRing F S ≃ₜ SAdeleRing F S := Homeomorph.smul u
    have hc : HasCompactSupport (fun x : SAdeleRing F S ↦
        L a (Multiplicative.ofAdd (u.val * x))) :=
      (show HasCompactSupport (fun x : SAdeleRing F S ↦ L a (Multiplicative.ofAdd x)) from haL).comp_homeomorph e
    have hh := haL.sub (hc.smul_left (f := fun _ ↦ d))
    convert hh using 1
    exact funext (hp a)
  let k := f - D (h - a)
  refine ⟨k, h - a, (Z₀(S)).sub_mem hpol ((Z₀(S)).sub_mem hpolar
    ((Z₀(S)).smul_mem _ (sLocalAbsolutePW_unitTranslate_polar u _ hpolar))), ?_, ?_⟩
  · have hk : k = (f - D h) + D a := by dsimp only [k]; rw [map_sub]; abel
    rw [← hL, hk, map_add]
    exact he.add haD
  · exact ⟨hpolar, (sub_add_cancel f (D (h - a))).symm⟩

/-- A singleton principal value acts on inserted tests by an archimedean
dilation difference, with the scalar given by the norm-one character. -/
private theorem sLocalPW_singleton_dilation
    (hST : S ⊆ T) (v : T) (hv : v.val ∉ S) (h : ({v.val} : Finset V) ⊆ T)
    (χ : PontryaginDual J₁(T)) :
    let L := (q(T, χ)).comp (Π(hST))
    ∃ (u : (SAdeleRing F S)ˣ) (r : ℝ) (c : ℂ), 1 < r ∧
      InfiniteAdeleRing.ringEquiv_mixedSpace F u.val.1 =
        algebraMap ℝ (mixedEmbedding.mixedSpace F) r ∧ u.val.2 = 1 ∧
      ∀ f : B(S), L (f - c • schwartzBruhatUnitTranslate u f) =
        -c • PV(h, χ) (L (schwartzBruhatUnitTranslate u f)) := by
  intro L
  classical
  obtain ⟨p, hp⟩ := (Valued.v : Valuation (v.val.adicCompletion F)
    (WithZero (Multiplicative ℤ))).exists_isUniformizer_of_isCyclic_of_nontrivial
  let π := sLocalPW_singlePlaceUnit v (Units.mk0 p.val hp.ne_zero)
  have hq : 1 < v.val.asIdeal.absNorm := NumberField.HeightOneSpectrum.one_lt_absNorm v.val
  let t : ℝ≥0ˣ := Units.mk0 (v.val.asIdeal.absNorm : ℝ≥0) (by exact_mod_cast (zero_lt_one.trans hq).ne')
  let g := canonicalIdeleNormSection F t
  let u := Units.map (adeleProjection F S).toMonoidHom g
  let w := Units.map (adeleProjection F T).toMonoidHom g
  have hfin : g.val.2 = 1 := canonicalIdeleNormSection_finite F t
  have hmem (R : Finset V) : g ∈ Set.range (integralIdeleInsertion F R) := by
    apply (mem_range_integralIdeleInsertion F R g).mpr
    intro z _
    have h1 : g.val.2 z = 1 := congrArg (fun a : FiniteAdeleRing (𝓞 F) F ↦ a z) hfin
    have h2 : g.val.2 z * g.inv.2 z = 1 := congrArg (fun a : AdeleRing (𝓞 F) F ↦ a.2 z) g.val_inv
    rw [h1, one_mul] at h2
    rw [h1, h2]
    exact ⟨(z.adicCompletionIntegers F).one_mem, (z.adicCompletionIntegers F).one_mem⟩
  obtain ⟨gS, hgS⟩ := hmem S
  obtain ⟨gT, hgT⟩ := hmem T
  have htr (f : B(S)) : Π(hST) (schwartzBruhatUnitTranslate u f) =
      schwartzBruhatUnitTranslate w (Π(hST) f) := by
    simpa only [u, w, ← hgS] using testTransition_translate_eq hST gS f
  have hn : sIdeleNorm F T w = t := by
    have H := (sIdeleNorm_spec F T).1 gT
    change ideleNorm F (integralIdeleInsertion F T gT) =
      sIdeleNorm F T (Units.map (adeleProjection F T).toMonoidHom (integralIdeleInsertion F T gT)) at H
    rw [hgT] at H
    exact H.symm.trans (canonicalIdeleNormSection_rightInverse F t)
  have hnorm : (QuotientGroup.mk (π * w) : J(T)) ∈ J₁(T) := by
    change sIdeleNorm F T (π * w) = 1
    rw [map_mul, hn]
    apply Units.ext
    apply NNReal.eq
    change ((sIdeleNorm F T π).val : ℝ) * (v.val.asIdeal.absNorm : ℝ) = 1
    rw [sLocalPW_singlePlaceUnit_norm v p hp, inv_mul_cancel₀ (by exact_mod_cast (zero_lt_one.trans hq).ne')]
  let α : Circle := χ ⟨QuotientGroup.mk (π * w), hnorm⟩
  let r : ℝ := (t.val : ℝ) ^ (Module.finrank ℚ F : ℝ)⁻¹
  refine ⟨u, r, (α : ℂ)⁻¹, Real.one_lt_rpow (by change (1 : ℝ) < (v.val.asIdeal.absNorm : ℝ); exact_mod_cast hq) (inv_pos.mpr (by
    exact_mod_cast Module.finrank_pos (R := ℚ) (M := F))), ?_, ?_, fun f ↦ ?_⟩
  · let mix := InfiniteAdeleRing.ringEquiv_mixedSpace F
    apply mix.symm.injective
    rw [mix.symm_apply_apply]
    funext z
    apply (InfinitePlace.Completion.extensionEmbedding z).injective
    exact (canonicalIdeleNormSection_infinite F t z).trans
      (infinitePlaceRealPower_apply F z (Module.finrank ℚ F : ℝ)⁻¹ t).symm
  · funext z
    exact congrArg (fun a : FiniteAdeleRing (𝓞 F) F ↦ a z.val) hfin
  · let z := Π(hST) (schwartzBruhatUnitTranslate u f)
    have HP : PV(h, χ) (q(T, χ) z) =
        q(T, χ) z - q(T, χ) (schwartzBruhatUnitTranslate π z) := by
      change PV(h, χ) (Submodule.Quotient.mk z) = _
      rw [sLocalHomogeneousThetaPrincipalValue_mk]
      change q(T, χ) (sAdelePrincipalValue F h (Π(hST) (schwartzBruhatUnitTranslate u f))) = _
      rw [sLocalPW_principalValue_singleton_test hST v hv h p hp, map_sub]
    have H : schwartzBruhatUnitTranslate π z = schwartzBruhatUnitTranslate (π * w) (Π(hST) f) := by
      dsimp only [z]
      rw [htr]
      exact (LinearMap.congr_fun (map_mul (unitTranslateEnd (R := SAdeleRing F T)) π w) _).symm
    rw [H, sLocalAbsolutePW_quotient_unitTranslate χ (π * w) hnorm] at HP
    rw [map_sub, map_smul]
    change L f - (α : ℂ)⁻¹ • q(T, χ) z =
      -((α : ℂ)⁻¹) • PV(h, χ) (q(T, χ) z)
    rw [HP, neg_smul, smul_sub, neg_sub, inv_smul_smul₀ (Circle.coe_ne_zero α)]
    rfl

/-- Principal value maps the image of the two-moment kernel into that image. -/
private theorem sLocalPW_polar_map_le (hRT : R ⊆ T) (χ : PontryaginDual J₁(T)) :
    (H₀(χ)).map (PV(hRT, χ)) ≤ H₀(χ) := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hx
  obtain ⟨f, hf, rfl⟩ := Submodule.mem_map.mp hy
  exact ⟨sAdelePrincipalValue F hRT f, sLocalPrincipalValue_mem_polarSubspace hRT f hf,
    (sLocalHomogeneousThetaPrincipalValue_mk hRT χ f).symm⟩

private theorem sLocalPW_singleton_compact_reduction
    (hST : S ⊆ T) (hPic : PicTrivial) (ω : PontryaginDual C₁)
    (hu : NormOneCharacterUnramifiedOutside ω S) (χ : PontryaginDual J₁(T))
    (hχ : χ = descend(hST, ω, hu)) (v : T) (hv : v.val ∉ S)
    (hvT : ({v.val} : Finset V) ⊆ T) (x : Θ(T, χ)) (hx : x ∈ H₀(χ)) :
    ∃ X : ℝ, x ∈ absPW(hST, X, χ) ⊔ (H₀(χ)).map (PV(hvT, χ)) := by
  classical
  obtain ⟨f, hf, rfl⟩ := Submodule.mem_map.mp hx
  obtain ⟨g, hg, hg₀⟩ := sLocalAbsolutePW_exists_insert_rep hST hPic ω hu χ hχ f
  obtain ⟨u, r, c, hr, harch, hfin, hPV⟩ := sLocalPW_singleton_dilation hST v hv hvT χ
  obtain ⟨k, a, hk, hcomp, he⟩ := sLocalPW_dilation_compact_remainder u r hr harch hfin c g (hg₀ hf)
  obtain ⟨X, _, hX⟩ := sLocalAbsolutePW_compact_box hcomp
  -- The corrected tail test can be chosen polar as well.
  obtain ⟨ha, hrepr⟩ := he
  let Q := (q(T, χ)).comp (Π(hST))
  have he' : q(T, χ) f = Q k + (-c) • PV(hvT, χ) (Q (schwartzBruhatUnitTranslate u a)) := by
    calc q(T, χ) f = Q g := hg.symm
      _ = _ := by rw [hrepr, map_add, hPV]
  refine ⟨X, ?_⟩
  rw [he']
  apply Submodule.add_mem_sup
  · exact sLocalAbsolutePW_mk_mem hST X _ χ k ⟨hcomp, hX⟩
      ((sLocalAbsolutePW_insert_polar hST k).mpr hk)
  · apply Submodule.smul_mem
    exact ⟨Q (schwartzBruhatUnitTranslate u a), Submodule.mem_map_of_mem
      ((sLocalAbsolutePW_insert_polar hST _).mpr (sLocalAbsolutePW_unitTranslate_polar u _ ha)), rfl⟩

private theorem sLocalPW_finset_compact_reduction
    (hST : S ⊆ T) (hPic : PicTrivial) (ω : PontryaginDual C₁)
    (hu : NormOneCharacterUnramifiedOutside ω S) (χ : PontryaginDual J₁(T))
    (hχ : χ = descend(hST, ω, hu)) (R : Finset V) (hRT : R ⊆ T) (hR : Disjoint S R) :
    H₀(χ) ≤ (⨆ X : ℝ, absPW(hST, X, χ)) ⊔ (H₀(χ)).map (PV(hRT, χ)) := by
  classical
  let U := ⨆ X : ℝ, absPW(hST, X, χ)
  change H₀(χ) ≤ U ⊔ (H₀(χ)).map (PV(hRT, χ))
  induction R using Finset.induction_on with
  | empty =>
    rw [sLocalAbsolutePW_pv_empty hRT χ, Submodule.map_id]
    exact le_sup_right
  | @insert v R hv ih =>
    let hR' := (Finset.subset_insert v R).trans hRT
    let hvT := hRT (Finset.mem_insert_self v R)
    let h₁ := Finset.singleton_subset_iff.mpr hvT
    let P := PV(h₁, χ)
    have hvS : v ∉ S := Finset.disjoint_right.mp hR (Finset.mem_insert_self _ _)
    have hmap : U.map P ≤ U := by
      rw [Submodule.map_le_iff_le_comap]
      refine iSup_le fun X ↦ ?_
      let Y := max X 1
      exact (sLocalAbsolutePW_mono hST (le_max_left X 1) (Z₀(T)) χ).trans
        (Submodule.map_le_iff_le_comap.mp ((sLocalAbsolutePW_principalValue_singleton
          hST hPic v hvS hvT χ Y (zero_lt_one.trans_le (le_max_right _ _))).trans
          (le_iSup (fun X : ℝ ↦ absPW(hST, X, χ)) _)))
    have hs : H₀(χ) ≤ U ⊔ (H₀(χ)).map P := by
      intro x hx
      obtain ⟨X, hX⟩ := sLocalPW_singleton_compact_reduction hST hPic ω hu χ hχ
        ⟨v, hvT⟩ hvS h₁ x hx
      exact (sup_le_sup_right (le_iSup (fun X : ℝ ↦ absPW(hST, X, χ)) X) _) hX
    have hrest := Submodule.map_mono (f := P) (ih hR' (hR.mono_right (Finset.subset_insert _ _)))
    rw [Submodule.map_sup] at hrest
    rw [sLocalAbsolutePW_pv_insert R v hv hRT χ, Submodule.map_comp]
    exact hs.trans (sup_le le_sup_left (hrest.trans (sup_le_sup_right hmap _)))

/-- Some sum in a countable subspace cover of a closed Fréchet subspace
already fills that subspace. -/
private theorem sLocalPW_uniform_closed_sum {E : Type*} [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℂ E]
    (H R : Submodule ℂ E) (W : ℕ → Submodule ℂ E) (hE : IsFrechetTVS E)
    (hH : IsClosed (H : Set E)) (hR : IsClosed (R : Set E))
    (hW : ∀ n, IsClosed (W n : Set E)) (hRH : R ≤ H) (hWH : ∀ n, W n ≤ H)
    (hcover : ∀ x ∈ H, ∃ n, x ∈ W n ⊔ R) : ∃ n, H ≤ W n ⊔ R := by
  have hFH := isFrechetTVS_of_closedEmbedding H.subtypeL (H.isClosedEmbedding_subtypeL hH) hE
  let A (n : ℕ) : W n × R →L[ℂ] E :=
    (W n).subtypeL.comp (ContinuousLinearMap.fst ℂ _ _) +
      R.subtypeL.comp (ContinuousLinearMap.snd ℂ _ _)
  let L (n : ℕ) : W n × R →L[ℂ] H := (A n).codRestrict H fun x ↦
    H.add_mem (hWH n x.1.property) (hRH x.2.property)
  have hL (n : ℕ) (x : H) : x ∈ Set.range (L n) ↔ x.val ∈ W n ⊔ R := by
    constructor
    · rintro ⟨⟨w, r⟩, rfl⟩
      exact Submodule.add_mem_sup w.property r.property
    · intro hx
      obtain ⟨w, hw, r, hr, hwr⟩ := Submodule.mem_sup.mp hx
      exact ⟨(⟨w, hw⟩, ⟨r, hr⟩), Subtype.ext hwr⟩
  have hCov : ⋃ n, Set.range (L n) = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨n, hn⟩ := hcover x.val x.property
    exact mem_iUnion.mpr ⟨n, (hL n x).mpr hn⟩
  obtain ⟨_, _, hmetE, hcompE⟩ := hE
  obtain ⟨_, _, hmetH, hcompH⟩ := hFH
  let : UniformSpace H := IsTopologicalAddGroup.rightUniformSpace H
  let : IsUniformAddGroup H := isUniformAddGroup_of_addCommGroup
  let : CompleteSpace H := hcompH
  have : (uniformity H).IsCountablyGenerated := by
    rw [uniformity_eq_comap_nhds_zero H]
    infer_instance
  have : BaireSpace H := by
    let := UniformSpace.metricSpace H
    infer_instance
  obtain ⟨n, hn⟩ : ∃ n, ¬ IsMeagre (Set.range (L n)) := by
    by_contra! hall
    exact not_isMeagre_of_isOpen isOpen_univ univ_nonempty (hCov ▸ isMeagre_iUnion hall)
  let : UniformSpace E := IsTopologicalAddGroup.rightUniformSpace E
  let : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
  let : CompleteSpace E := hcompE
  have : CompleteSpace (W n) := (hW n).completeSpace_coe
  have : CompleteSpace R := hR.completeSpace_coe
  have : IsUniformAddGroup (W n) := (W n).toAddSubgroup.isUniformAddGroup
  have : IsUniformAddGroup R := R.toAddSubgroup.isUniformAddGroup
  have : FirstCountableTopology (W n) := inferInstanceAs (FirstCountableTopology (W n : Set E))
  have : FirstCountableTopology R := inferInstanceAs (FirstCountableTopology (R : Set E))
  have hopen : IsOpen (Set.range (L n)) := (isOpenMap_of_not_isMeagre_range (L n) hn).isOpen_range
  have htop : (L n).range = ⊤ := Submodule.eq_top_of_nonempty_interior' _ (hopen.interior_eq ▸ range_nonempty _)
  exact ⟨n, fun x hx ↦ (hL n ⟨x, hx⟩).mp ((LinearMap.range_eq_top.mp htop) ⟨x, hx⟩)⟩

/-- The absolute levels are cofinal in the countable positive integral levels for
purposes of a cover by their sums with one fixed submodule. -/
private theorem sLocalPW_nat_sup_cover {E : Type*} [AddCommGroup E] [Module ℂ E]
    (U : ℝ → Submodule ℂ E) (hm : Monotone U) (R : Submodule ℂ E) {x : E}
    (hx : x ∈ (⨆ b, U b) ⊔ R) : ∃ n : ℕ, x ∈ U ((n : ℝ) + 1) ⊔ R := by
  obtain ⟨w, hw, r, hr, rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨X, hX⟩ := (Submodule.mem_iSup_of_directed _ hm.directed_le).mp hw
  obtain ⟨n, hn⟩ := exists_nat_gt X
  exact ⟨n, Submodule.add_mem_sup (hm (hn.le.trans (le_add_of_nonneg_right zero_le_one)) hX) hr⟩

private theorem sLocalPW_compact_reduction_uniform
    (hST : S ⊆ T) (p : Vℚ) (χ : PontryaginDual J₁(T))
    (hcover : H₀(χ) ≤ (⨆ X : ℝ, absPW(hST, X, χ)) ⊔ Rₚ₀(p, χ)) :
    ∃ B > (0 : ℝ), H₀(χ) ≤ absPW(hST, B, χ) ⊔ Rₚ₀(p, χ) := by
  let U := fun X : ℝ ↦ absPW(hST, X, χ)
  let H := H₀(χ)
  let R := Rₚ₀(p, χ)
  let W := fun n : ℕ ↦ U (n + 1)
  have hClosed := sLocalHomogeneousThetaPrincipalValue_isClosedEmbedding (sLocalPrimaryPlaces_subset T p) χ
  have hR : IsClosed (R : Set (Θ(T, χ))) := hClosed.isClosedMap _ (sLocalPW_zeroMoment_isClosed χ)
  have hRH : R ≤ H := sLocalPW_polar_map_le (sLocalPrimaryPlaces_subset T p) χ
  have hWH (n : ℕ) : W n ≤ H := sLocalPW_zeroMomentLevel_le hST _ χ
  have hW (n : ℕ) : IsClosed (W n : Set (Θ(T, χ))) := Submodule.isClosed_topologicalClosure _
  have hm : Monotone U := fun _ _ h ↦ sLocalAbsolutePW_mono hST h _ χ
  have hex := sLocalPW_uniform_closed_sum H R W (sLocalHomogeneousThetaSpace_frechet χ)
    (sLocalPW_zeroMoment_isClosed χ) hR hW hRH hWH
    (fun x hx ↦ sLocalPW_nat_sup_cover U hm R (hcover hx))
  with_reducible refine hex.elim fun n hn ↦ ?_
  exact ⟨(n : ℝ) + 1, by positivity, hn⟩

/-- Multiplication by a sufficiently large local unit expands each coordinate, so
its inverse carries one prescribed Fourier box into any positive box. -/
private theorem sLocalPW_box_compression (B b : ℝ) (hb : 0 < b) :
    ∃ u : (SAdeleRing F S)ˣ, ∀ x, u.val * x ∈ sLocalPWBox S B → x ∈ sLocalPWBox S b := by
  classical
  have harch (w : InfinitePlace F) : ∃ u : w.Completionˣ, B / b ≤ ‖u.val‖ ^ w.mult := by
    have ht : ‖(2 : w.Completion)‖ = (2 : ℝ) := by
      rw [← (InfinitePlace.Completion.isometry_extensionEmbedding w).norm_map_of_map_zero
        (map_zero _) (2 : w.Completion), map_ofNat]
      norm_num
    let t : w.Completionˣ := Units.mk0 2 (norm_pos_iff.mp (ht ▸ by norm_num))
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (B / b) (show (1 : ℝ) < 2 by norm_num)
    refine ⟨t ^ n, hn.le.trans ?_⟩
    change (2 : ℝ) ^ n ≤ ‖(2 : w.Completion) ^ n‖ ^ w.mult
    rw [norm_pow, ht]
    exact le_self_pow₀ (one_le_pow₀ (by norm_num)) w.mult_ne_zero
  have hfin (v : S) : ∃ u : (v.val.adicCompletion F)ˣ, B / b ≤ ‖u.val‖ := by
    let t := (sLocalOrbitalUniformizer v)⁻¹
    have ht : ‖t.val‖ = (v.val.asIdeal.absNorm : ℝ) := by
      change ‖(↑(sLocalOrbitalUniformizer v) : v.val.adicCompletion F)⁻¹‖ = _
      rw [norm_inv, sLocalOrbitalUniformizer_norm, inv_inv]
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (B / b)
      (show (1 : ℝ) < (v.val.asIdeal.absNorm : ℝ) by exact_mod_cast HeightOneSpectrum.one_lt_absNorm v.val)
    refine ⟨t ^ n, ?_⟩
    change B / b ≤ ‖t.val ^ n‖
    rw [norm_pow, ht]
    exact hn.le
  choose a ha using harch
  choose f hf using hfin
  let u := (ContinuousMulEquiv.prodUnits (InfiniteAdeleRing F)
    ((v : S) → v.val.adicCompletion F)).symm
    ((ContinuousMulEquiv.piUnits (M := fun w : InfinitePlace F ↦ w.Completion)).symm a,
      (ContinuousMulEquiv.piUnits (M := fun v : S ↦ v.val.adicCompletion F)).symm f)
  refine ⟨u, fun x hx ↦ ⟨fun w ↦ ?_, fun v ↦ ?_⟩⟩
  · have h := hx.1 w
    change ‖(a w).val * x.1 w‖ ^ w.mult ≤ B at h
    rw [norm_mul, mul_pow] at h
    exact le_of_mul_le_mul_left
      (h.trans (by simpa only [mul_comm] using (div_le_iff₀ hb).mp (ha w)))
      (pow_pos (norm_pos_iff.mpr (a w).ne_zero) _)
  · have h := hx.2 v
    change ‖(f v).val * x.2 v‖ ≤ B at h
    rw [norm_mul] at h
    exact le_of_mul_le_mul_left
      (h.trans (by simpa only [mul_comm] using (div_le_iff₀ hb).mp (hf v)))
      (norm_pos_iff.mpr (f v).ne_zero)

local notation "raw(" h ", " K ", " χ ")" =>
  (sLocalPWCompactTests h K ⊓ Z₀(T)).map (q(T, χ))

/-- Translating a test rescales its Fourier support by the inverse base unit. -/
private theorem sLocalPW_translate_supported (u : (SAdeleRing F S)ˣ) (f : B(S))
    {K L : Set (SAdeleRing F S)} (hf : inBand(K, f))
    (hu : ∀ x, u.val * x ∈ K → x ∈ L) : inBand(L, (schwartzBruhatUnitTranslate u f)) := by
  obtain ⟨c, hc⟩ := sLocalAbsolutePW_translate_fourier u
  let e : Multiplicative (SAdeleRing F S) ≃ₜ Multiplicative (SAdeleRing F S) :=
    { toFun := fun x ↦ Multiplicative.ofAdd (u.val * x.toAdd)
      invFun := fun x ↦ Multiplicative.ofAdd ((↑u⁻¹ : SAdeleRing F S) * x.toAdd)
      left_inv := fun x ↦ Multiplicative.ext (by simp [← mul_assoc])
      right_inv := fun x ↦ Multiplicative.ext (by simp [← mul_assoc])
      continuous_toFun := continuous_ofAdd.comp (continuous_const.mul continuous_toAdd)
      continuous_invFun := continuous_ofAdd.comp (continuous_const.mul continuous_toAdd) }
  let φ := (sAdeleSchwartzFourier f).val
  let ψ := (sAdeleSchwartzFourier (schwartzBruhatUnitTranslate u f)).val
  have hsub : tsupport ψ ⊆ e ⁻¹' tsupport φ := by
    refine closure_minimal (fun x hx ↦ ?_) ((isClosed_tsupport φ).preimage e.continuous)
    refine subset_tsupport φ ?_
    intro h0
    exact hx ((hc f x.toAdd).trans (by change _ * φ (e x) = 0; rw [h0, mul_zero]))
  exact ⟨(e.isCompact_preimage.mpr hf.1).of_isClosed_subset (isClosed_tsupport ψ) hsub,
    fun x hx ↦ hu x.toAdd (hf.2 (hsub hx))⟩

/-- Insert a specified base unit into the larger stage. Its module is preserved
and its inverse rescales the Fourier support. -/
private theorem sLocalPW_raw_box_action_of_unit (hST : S ⊆ T)
    (χ : PontryaginDual J₁(T)) (u : (SAdeleRing F S)ˣ) :
    ∃ g : J(T), m(T) g = sIdeleNorm F S u ∧ ∀ B b : ℝ,
      (∀ x, u.val * x ∈ sLocalPWBox S B → x ∈ sLocalPWBox S b) →
      ∀ x ∈ raw(hST, sLocalPWBox S B, χ), A(T, χ) g x ∈ raw(hST, sLocalPWBox S b, χ) := by
  classical
  let k := sIdeleInsertion F S u
  have hk : k ∈ Set.range (integralIdeleInsertion F S) := by
    refine (mem_range_integralIdeleInsertion F S k).mpr fun v hv ↦ ⟨?_, ?_⟩
    · change (sIdeleInsertion F S u).val.2 v ∈ _
      rw [(sIdeleInsertion_apply F S u).2.2 v hv]
      exact one_mem _
    · change ((sIdeleInsertion F S u)⁻¹).val.2 v ∈ _
      rw [← map_inv, (sIdeleInsertion_apply F S u⁻¹).2.2 v hv]
      exact one_mem _
  obtain ⟨a, ha⟩ := hk
  let gT := Units.map (adeleProjection F T).toMonoidHom k
  have hS : Units.map (adeleProjection F S).toMonoidHom k = u := by
    apply Units.ext
    exact Prod.ext (sIdeleInsertion_apply F S u).1 (funext (sIdeleInsertion_apply F S u).2.1)
  have hgT : sIdeleNorm F T gT = sIdeleNorm F S u := by
    obtain ⟨aT, haT⟩ := insert_mem_larger hST a
    have h (R : Finset V) (b : (integralAdelesOutside F R)ˣ)
        (hb : integralIdeleInsertion F R b = k) :
        sIdeleNorm F R (Units.map (adeleProjection F R).toMonoidHom k) = ideleNorm F k := by
      rw [← hb]
      exact ((sIdeleNorm_spec F R).1 b).symm
    exact (h T aT (haT.trans ha)).trans ((hS ▸ h S a ha).symm)
  refine ⟨QuotientGroup.mk gT, hgT, fun B b hu ↦ ?_⟩
  rintro _ ⟨f, ⟨hf, hfD⟩, rfl⟩
  obtain ⟨w, rfl, hc, hs⟩ := (mem_sLocalPWCompactTests hST (sLocalPWBox S B) f).mp hf
  have htr : Π(hST) (schwartzBruhatUnitTranslate u w) =
      schwartzBruhatUnitTranslate gT (Π(hST) w) := by
    simpa only [ha, hS, gT] using testTransition_translate_eq hST a w
  rw [(existsUnique_sLocalHomogeneousThetaAction (F := F) (S := T) χ).exists.choose_spec.2,
    ← htr]
  apply Submodule.mem_map_of_mem
  refine ⟨(mem_sLocalPWCompactTests hST (sLocalPWBox S b) _).mpr ⟨_, rfl, ?_⟩, ?_⟩
  · exact sLocalPW_translate_supported u w ⟨hc, hs⟩ hu
  · rw [htr]
    exact sLocalAbsolutePW_unitTranslate_polar gT _ hfD

/-- Insert a specified base unit into the larger stage. Its module is preserved
and its inverse rescales the Fourier support. -/
private theorem sLocalPW_box_action_of_unit (hST : S ⊆ T)
    (χ : PontryaginDual J₁(T)) (u : (SAdeleRing F S)ˣ) :
    ∃ g : J(T), m(T) g = sIdeleNorm F S u ∧ ∀ B b : ℝ,
      (∀ x, u.val * x ∈ sLocalPWBox S B → x ∈ sLocalPWBox S b) →
      ∀ x ∈ absPW(hST, B, χ), A(T, χ) g x ∈ absPW(hST, b, χ) := by
  obtain ⟨g, hn, hg⟩ := sLocalPW_raw_box_action_of_unit hST χ u
  exact ⟨g, hn, fun B b hu x hx ↦ map_mem_closure (A(T, χ) g).continuous hx (hg B b hu)⟩

private theorem sLocalPW_box_compression_action (hST : S ⊆ T)
    (χ : PontryaginDual J₁(T)) (B b : ℝ) (hb : 0 < b) :
    ∃ g : J(T), ∀ x ∈ absPW(hST, B, χ), A(T, χ) g x ∈ absPW(hST, b, χ) := by
  obtain ⟨u, hu⟩ := sLocalPW_box_compression (F := F) (S := S) B b hb
  obtain ⟨g, _, hg⟩ := sLocalPW_box_action_of_unit hST χ u
  exact ⟨g, hg B b hu⟩

private theorem sLocalPW_polar_action (χ : PontryaginDual J₁(T)) (g : J(T)) (x : Θ(T, χ))
    (hx : x ∈ H₀(χ)) : A(T, χ) g x ∈ H₀(χ) := by
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective g
  obtain ⟨f, hf, rfl⟩ := Submodule.mem_map.mp hx
  rw [(existsUnique_sLocalHomogeneousThetaAction (F := F) (S := T) χ).exists.choose_spec.2]
  exact Submodule.mem_map_of_mem (sLocalAbsolutePW_unitTranslate_polar u f hf)

private theorem sLocalPW_absolute_reduction_at_level (hST : S ⊆ T)
    (p : Vℚ) (χ : PontryaginDual J₁(T)) (B b : ℝ) (hb : 0 < b)
    (hB : H₀(χ) ≤ absPW(hST, B, χ) ⊔ Rₚ₀(p, χ)) :
    H₀(χ) ≤ absPW(hST, b, χ) ⊔ Rₚ₀(p, χ) := by
  obtain ⟨g, hg⟩ := sLocalPW_box_compression_action hST χ B b hb
  let A := A(T, χ)
  intro x hx
  obtain ⟨w, hw, r, hr, he⟩ := Submodule.mem_sup.mp (hB (sLocalPW_polar_action χ g⁻¹ x hx))
  have hr' : A g r ∈ Rₚ₀(p, χ) := by
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hr
    rw [← sLocalPW_principalValue_diagram_comm (sLocalPrimaryPlaces_subset T p) χ g y]
    exact Submodule.mem_map_of_mem (sLocalPW_polar_action χ g y hy)
  have hundo : A g (A g⁻¹ x) = x := by
    change (A g * A g⁻¹) x = x
    rw [← map_mul, mul_inv_cancel, map_one]
    rfl
  refine Submodule.mem_sup.mpr ⟨A g w, hg w hw, A g r, hr', ?_⟩
  rw [← map_add, he, hundo]

private theorem sLocalPW_reduction_at_level (hST : S ⊆ T)
    (p : Vℚ) (χ : PontryaginDual J₁(T)) (B b : ℝ) (hb : 0 < b)
    (hB : H₀(χ) ≤ absPW(hST, B, χ) ⊔ Rₚ₀(p, χ)) (K : Set (SAdeleRing F S))
    (hK : K = sLocalPWBox S b ∨ K = sLocalPWProductRegion S b) :
    H₀(χ) ≤ level(hST, K, Z₀(T), χ) ⊔ Rₚ₀(p, χ) := by
  rcases hK with rfl | rfl
  · exact sLocalPW_absolute_reduction_at_level hST p χ B b hb hB
  · let b' := min 1 b
    have hb' : 0 < b' := lt_min one_pos hb
    have hcount : 1 ≤ count(S) := by
      have := Fintype.card_pos (α := InfinitePlace F)
      omega
    have hp' : (b' ^ count(S)) ≤ b := by
      calc
        _ ≤ b' ^ 1 := pow_le_pow_of_le_one hb'.le (min_le_left _ _) hcount
        _ = b' := pow_one _
        _ ≤ b := min_le_right _ _
    exact (sLocalPW_absolute_reduction_at_level hST p χ B b' hb' hB).trans
      (sup_le_sup_right ((sLocalAbsolutePW_le_invariant hST b' hb' _ χ).trans
        (sLocalInvariantPW_mono hST hp' _ χ)) _)

/-- A closed subspace that covers the larger quotient induces a linear
homeomorphism when both quotients use preimages of the same denominator. -/
private theorem sLocalPW_level_quotient_equiv {E : Type*} [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℂ E] [T2Space E]
    (W H R : Submodule ℂ E) (hE : IsFrechetTVS E) (hW : IsClosed (W : Set E))
    (hH : IsClosed (H : Set E)) (hR : IsClosed (R : Set E)) (h : W ≤ H) (hs : H ≤ W ⊔ R) :
    let N := R.comap W.subtype
    let N₀ := R.comap H.subtype
    ∃ e : (W ⧸ N) ≃L[ℂ] (H ⧸ N₀), ∀ x : W, e (N.mkQ x) = N₀.mkQ ⟨x.val, h x.property⟩ := by
  intro N N₀
  let A := W.subtypeL.codRestrict H fun x ↦ h x.property
  let L := N₀.mkQL.comp A
  have hker : L.ker = N := by
    ext x
    change N₀.mkQ (A x) = 0 ↔ (A x) ∈ N₀
    exact Submodule.Quotient.mk_eq_zero N₀
  have hL : Surjective L := by
    intro z
    obtain ⟨x, rfl⟩ := N₀.mkQ_surjective z
    obtain ⟨w, hw, r, hr, he⟩ := Submodule.mem_sup.mp (hs x.property)
    refine ⟨⟨w, hw⟩, (Submodule.Quotient.eq N₀).mpr ?_⟩
    change w - x.val ∈ R
    rw [← he, sub_add_eq_sub_sub, sub_self, zero_sub]
    exact R.neg_mem hr
  have hFW := isFrechetTVS_of_closedEmbedding W.subtypeL (W.isClosedEmbedding_subtypeL hW) hE
  have hFH := isFrechetTVS_of_closedEmbedding H.subtypeL (H.isClosedEmbedding_subtypeL hH) hE
  have hFQ : IsFrechetTVS (H ⧸ N₀) :=
    isFrechetTVS_quotient hFH N₀ (hR.preimage continuous_subtype_val)
  have hOpen := isOpenMap_of_surjective_toLF (isLFSpace_of_isFrechetTVS hFQ)
    (X := fun _ ↦ W) (fun _ ↦ hFW) (fun _ ↦ ContinuousLinearMap.id ℂ W)
    (fun _ ↦ Subset.rfl) (fun z ↦ ⟨0, z, rfl⟩) L hL
  obtain ⟨e, he⟩ := exists_quotient_equiv_of_kernel L
    (hOpen.isQuotientMap L.continuous hL) N hker
  exact ⟨e, fun x ↦ he x⟩

private theorem sLocalPW_level_coordinates_equiv
    (p : Vℚ) (χ : PontryaginDual J₁(T)) (W : Submodule ℂ (Θ(T, χ))) (h : W ≤ H₀(χ))
    (e : SLocalPWOrbitalQuotient χ p W ≃L[ℂ] SLocalPWOrbitalQuotient χ p (H₀(χ)))
    (he : ∀ x : W, e (classOf(χ, p, W) x) = classOf(χ, p, H₀(χ)) ⟨x.val, h x.property⟩)
    (i : Iₚ(p, χ)) (v : SLocalPWOrbitalQuotient χ p W) :
    sLocalPWOrbitalFourierJet W h i v = sLocalPWOrbitalFourierJet (H₀(χ)) le_rfl i (e v) ∧
    sLocalPWOrbitalPrincipalPart W h i v = sLocalPWOrbitalPrincipalPart (H₀(χ)) le_rfl i (e v) := by
  let N := (Rₚ₀(p, χ)).comap W.subtype
  have hv : ∃ x : W, classOf(χ, p, W) x = v := N.mkQ_surjective v
  obtain ⟨x, hx⟩ := hv
  have hex : ∃ f : B(T), f ∈ Z₀(T) ∧ q(T, χ) f = x.val := Submodule.mem_map.mp (h x.property)
  with_reducible refine hex.elim fun f hf ↦ ?_
  have h₁ := sLocalPWOrbitalCoordinates_mk W h i x f hf.1 hf.2
  have h₂ := sLocalPWOrbitalCoordinates_mk (H₀(χ)) le_rfl i ⟨x.val, h x.property⟩ f hf.1 hf.2
  rw [← hx, he]
  exact ⟨h₁.1.trans h₂.1.symm, h₁.2.trans h₂.2.symm⟩

end

section LevelBases

variable {S₀ : Finset (HeightOneSpectrum (𝓞 F))} (hST : S ⊆ T) (hT : T = S ∪ S₀) (hdis : Disjoint S S₀)
    (hsat : IsSaturatedPlaceSet (F := F) S₀) (hPic : Subsingleton (CommRing.Pic ((S : Set (HeightOneSpectrum (𝓞 F))).integer F)))
    (p : Vℚ) (hp : (sLocalPrimaryPlaces (F := F) T p).Nonempty)
    (hp₀ : sLocalPrimaryPlaces (F := F) T p ⊆ S₀)
    (ω : PontryaginDual (ideleClassNorm F).ker) (hu : NormOneCharacterUnramifiedOutside ω S)
    (χ : PontryaginDual (sIdeleQuotientNorm F T).ker) (hχ : χ = sLocalNormOneCharacter T ω (hu.mono hST))
include hT hdis hsat hPic hp hp₀ hχ

/-- Paper: Theorem 8.4.3.4(1), p. 477. The nonempty unramified primary fibre
gives a countable enumeration of all center–order pairs. -/
theorem sLocalPWOrbitalIndex_enumerable : Nonempty (ℕ ≃ Iₚ(p, χ)) := by
  classical
  obtain ⟨η, hcomp, hcover, hinj⟩ := sLocalPW_orbital_chart χ
  let u (v : T) := sLocalOrbitalUniformizer v
  choose t ht using fun v : T ↦
    (existsUnique_sLocalOrbitalPhase η v (u v) (sLocalOrbitalUniformizer_norm v)).exists
  let period (v : T) := 2 * Real.pi / Real.log (v.val.asIdeal.absNorm : ℝ)
  let z (v : T) (n : ℤ) : ℂ := (((n : ℝ) * period v - t v : ℝ) : ℂ) * Complex.I
  let lattice (w : T × ℤ) := unitaryChart(η) (z w.1 w.2)
  let C := {c : QuasiCharacter J(T) | component(c, χ) ∧
    0 < sLocalFinitePoleMultiplicity (sLocalPrimaryPlaces T p) c}
  have hcount : C.Countable := (Set.countable_range lattice).mono (by
    intro c hc
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hc.2
    obtain ⟨s, hs⟩ := hcover c hc.1
    obtain ⟨n, hn⟩ := (existsUnique_sLocalOrbitalLatticeIndex η v (u v)
      (sLocalOrbitalUniformizer_norm v) (t v) (ht v) c ⟨s, hs⟩ (Finset.mem_filter.mp hv).1).exists
    exact ⟨(v, n), hn.symm⟩)
  let : Countable C := hcount.to_subtype
  let into (i : Iₚ(p, χ)) : C × ℕ :=
    (⟨i.val.1, i.property.1, (Nat.zero_le _).trans_lt i.property.2⟩, i.val.2)
  have : Countable (Iₚ(p, χ)) := (show Injective into from by
    intro i j hij
    exact Subtype.ext (Prod.ext (congrArg (fun x : C × ℕ ↦ x.1.val) hij)
      (congrArg (fun x : C × ℕ ↦ x.2) hij))).countable
  obtain ⟨w, hw⟩ := hp
  let v : T := ⟨w, sLocalPrimaryPlaces_subset T p hw⟩
  have hvS : v.val ∉ S := fun hv ↦ Finset.disjoint_left.mp hdis hv (hp₀ hw)
  have hvu : sLocalOrbitalUnramified χ v := hχ.symm ▸ sLocalPW_orbital_unramified hST ω hu v hvS
  have hpole (n : ℤ) : v ∈ sLocalFinitePolePlaces (lattice (v, n)) := by
    apply (sLocalOrbitalFinitePole_iff χ v _ (hcomp _)).mpr
    refine ⟨hvu, ?_⟩
    let c := unitaryChart(η) (-(t v : ℂ) * Complex.I)
    have hchart : lattice (v, n) = twistAt(c, (((n : ℝ) * period v : ℝ) : ℂ) * Complex.I) := by
      change unitaryChart(η) (z v n) = _
      dsimp only [c]
      rw [normTwist_normTwist]
      congr 1
      simp only [z, Complex.ofReal_sub]
      ring
    change lattice (v, n) (sLocalOrbitalInsert v (sLocalOrbitalUniformizer v)) = 1
    rw [hchart, sLocalPW_orbital_period]
    exact (ht v).2
  let f (n : ℤ) : Iₚ(p, χ) :=
    ⟨(lattice (v, n), 0), hcomp _, Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hpole n, hw⟩⟩⟩
  have hpv : 0 < period v := div_pos (by positivity)
    (Real.log_pos (by exact_mod_cast HeightOneSpectrum.one_lt_absNorm v.val))
  have : Infinite (Iₚ(p, χ)) := Infinite.of_injective f (by
    intro n m h
    have he := congrArg Complex.im (hinj (congrArg (fun i : Iₚ(p, χ) ↦ i.val.1) h))
    change (z v n).im = (z v m).im at he
    simp only [z, Complex.mul_I_im, Complex.ofReal_re] at he
    exact Int.cast_injective (mul_right_cancel₀ hpv.ne' (sub_left_inj.mp he)))
  exact nonempty_equiv_of_countable

omit hT hdis hsat hPic hp hp₀ hχ

open scoped Classical TensorProduct in
/-- Tensor the exterior dilation estimate with fixed finite factors. The
exceptional compact is the product of the archimedean ball and their supports. -/
private theorem sLocalPW_exterior_pure
    (u : (SAdeleRing F S)ˣ) (r : ℝ) (hr : 1 < r)
    (ha : InfiniteAdeleRing.ringEquiv_mixedSpace F u.val.1 =
      algebraMap ℝ (mixedEmbedding.mixedSpace F) r) (hf : u.val.2 = 1)
    (c : ℂ) (a : SchwartzBruhat (Multiplicative (InfiniteAdeleRing F)))
    (b : ∀ w : S, SchwartzBruhat (Multiplicative (w.val.adicCompletion F))) :
    let e := (sAdeleSchwartz_inductiveTensor_equiv F S).choose
    let f := e (a ⊗ₜ[ℂ] (⨂ₜ[ℂ] w, b w))
    ∃ (K : Set (SAdeleRing F S)) (v : ℕ → B(S)), IsCompact K ∧ Tendsto v atTop (𝓝 0) ∧
      ∀ n x, x ∉ K → v n (Multiplicative.ofAdd x) =
        c ^ n * f (Multiplicative.ofAdd (u.val ^ n * x)) := by
  intro e f
  let M := mixedEmbedding.mixedSpace F
  let mix := InfiniteAdeleRing.ringEquiv_mixedSpace F
  let A := SchwartzBruhat (Multiplicative (InfiniteAdeleRing F))
  let FinPart := FinestLocallyConvex (⨂[ℂ] w : S, SchwartzBruhat (Multiplicative (w.val.adicCompletion F)))
  let t : FinPart := ⨂ₜ[ℂ] w, b w
  obtain ⟨J, hJ⟩ := archimedeanSchwartzBruhat_equiv (F := F)
  let L : SchwartzMap M ℂ →ₗ[ℂ] B(S) :=
    e.toLinearMap.comp (((TensorProduct.mk ℂ A FinPart).flip t).comp J.toLinearMap)
  have hL : Continuous L :=
    e.continuous.comp ((sAdeleSchwartz_continuous_tmul_fixed (A := A) t).comp J.continuous)
  let g := J.symm a
  let P (x : SAdeleRing F S) := ∏ w : S, b w (Multiplicative.ofAdd (x.2 w))
  have hval (z : SchwartzMap M ℂ) (x : SAdeleRing F S) :
      L z (Multiplicative.ofAdd x) = z (mix x.1) * P x := by
    exact ((sAdeleSchwartz_inductiveTensor_equiv F S).choose_spec (J z) b x).trans
      (congrArg (· * P x) (hJ z x.1))
  have hval' (x : SAdeleRing F S) : f (Multiplicative.ofAdd x) = g (mix x.1) * P x := by
    have h := congrArg (fun a' : A ↦ a' (Multiplicative.ofAdd x.1)) (J.apply_symm_apply a).symm
    exact ((sAdeleSchwartz_inductiveTensor_equiv F S).choose_spec a b x).trans
      (congrArg (· * P x) (h.trans (hJ g x.1)))
  obtain ⟨w, hw, hwe⟩ := sLocalPW_exterior_dilates g r hr c
  let K := mix.symm '' Metric.closedBall 0 2
  let Bf (v : S) := tsupport (fun z : v.val.adicCompletion F ↦ b v (Multiplicative.ofAdd z))
  have hK : IsCompact K := (isCompact_closedBall _ _).image (continuous_infiniteAdeleRingEquivMixedSpace_symm F)
  have hB (v : S) : IsCompact (Bf v) := ((mem_finitePlaceSchwartz_iff F v.val _).mp
    ⟨b v, fun _ ↦ rfl⟩).2
  refine ⟨K ×ˢ Set.univ.pi Bf, L ∘ w, hK.prod (isCompact_univ_pi hB), ?_, ?_⟩
  · simpa only [map_zero] using hL.continuousAt.tendsto.comp hw.tendsto_atTop_zero
  · intro n x hx
    have hfin : (u.val ^ n * x).2 = x.2 := by
      change u.val.2 ^ n * x.2 = _
      rw [hf, one_pow, one_mul]
    have harch : mix (u.val ^ n * x).1 = (r ^ n) • mix x.1 := by
      change mix (u.val.1 ^ n * x.1) = _
      rw [map_mul, map_pow, ha, ← map_pow, Algebra.smul_def]
    change L (w n) (Multiplicative.ofAdd x) = _
    rw [hval, hval', harch, show P (u.val ^ n * x) = P x from congrArg
      (fun y ↦ ∏ v : S, b v (Multiplicative.ofAdd (y v))) hfin]
    by_cases hp : P x = 0
    · simp only [hp, mul_zero]
    · have hout : 2 ≤ ‖mix x.1‖ := by
        by_contra! h
        apply hx
        refine ⟨⟨mix x.1, mem_closedBall_zero_iff.mpr h.le, mix.symm_apply_apply _⟩, fun v _ ↦ ?_⟩
        exact subset_tsupport _ (fun hz ↦ hp (Finset.prod_eq_zero (Finset.mem_univ v) hz))
      rw [hwe n _ hout, mul_assoc]

/-- A finite sum of elementary Fourier tests has a single exceptional compact
for all iterates. Outside it the dilates agree with a null sequence of tests. -/
private theorem sLocalPW_exterior_adelic
    (u : (SAdeleRing F S)ˣ) (r : ℝ) (hr : 1 < r)
    (ha : InfiniteAdeleRing.ringEquiv_mixedSpace F u.val.1 =
      algebraMap ℝ (mixedEmbedding.mixedSpace F) r) (hf : u.val.2 = 1)
    (c : ℂ) (f : B(S)) :
    ∃ (K : Set (SAdeleRing F S)) (v : ℕ → B(S)), IsCompact K ∧ Tendsto v atTop (𝓝 0) ∧
      ∀ n x, x ∉ K → v n (Multiplicative.ofAdd x) =
        c ^ n * f (Multiplicative.ofAdd (u.val ^ n * x)) := by
  let D : Submodule ℂ (B(S)) :=
    { carrier := {g | ∃ (K : Set (SAdeleRing F S)) (v : ℕ → B(S)),
        IsCompact K ∧ Tendsto v atTop (𝓝 0) ∧ ∀ n x, x ∉ K → v n (Multiplicative.ofAdd x) =
          c ^ n * g (Multiplicative.ofAdd (u.val ^ n * x))}
      zero_mem' := ⟨∅, fun _ ↦ 0, isCompact_empty, tendsto_const_nhds, fun _ _ _ ↦ (mul_zero _).symm⟩
      add_mem' := by
        rintro g h ⟨K, v, hK, hv, hv'⟩ ⟨L, w, hL, hw, hw'⟩
        refine ⟨K ∪ L, fun n ↦ v n + w n, hK.union hL, by simpa only [add_zero] using hv.add hw, ?_⟩
        intro n x hx
        change v n _ + w n _ = _ * (g _ + h _)
        rw [hv' n x (fun h ↦ hx (Or.inl h)), hw' n x (fun h ↦ hx (Or.inr h)), mul_add]
      smul_mem' := by
        rintro z g ⟨K, v, hK, hv, hv'⟩
        refine ⟨K, fun n ↦ z • v n, hK, by simpa only [smul_zero] using hv.const_smul z, ?_⟩
        intro n x hx
        change z * v n _ = _ * (z * g _)
        rw [hv' n x hx, mul_left_comm] }
  let e := (sAdeleSchwartz_inductiveTensor_equiv F S).choose
  have hD : D.mkQ = 0 := by
    refine sLocalAbsolutePW_tensor_ext (E := SchwartzBruhat (Multiplicative (InfiniteAdeleRing F)))
      (W := fun w : S ↦ SchwartzBruhat (Multiplicative (w.val.adicCompletion F)))
      e.toLinearMap e.surjective _ _ fun a b ↦ ?_
    exact (Submodule.Quotient.mk_eq_zero D).mpr (sLocalPW_exterior_pure u r hr ha hf c a b)
  exact (Submodule.Quotient.mk_eq_zero D).mp (LinearMap.congr_fun hD f)

/-- Correct a null error by two fixed tests in the same Fourier box. The
corrected error is still null and the remaining test has both moments zero. -/
private theorem sLocalPW_correct_box_errors (hST : S ⊆ T) (χ : PontryaginDual J₁(T))
    (X : ℝ) (hX : 0 < X) (z v : ℕ → B(T)) (hz : ∀ n, z n ∈ Z₀(T))
    (hv : Tendsto v atTop (𝓝 0))
    (hbox : ∀ n, z n - v n ∈ sLocalPWCompactTests hST (sLocalPWBox S X)) :
    ∃ e : ℕ → Θ(T, χ), Tendsto e atTop (𝓝 0) ∧
      ∀ n, q(T, χ) (z n) - e n ∈ absPW(hST, X, χ) := by
  let C := sLocalPWCompactTests hST (sLocalPWBox S X)
  let M : B(T) →ₗ[ℂ] ℂ × ℂ := (sAdelePolarValues_isLinear (F := F) (S := T)).mk' _
  have hK := sLocalPWBox_mem_nhds_zero S hX
  obtain ⟨a, ha, ha₁, ha₂⟩ := sLocalPWCompactTests_moments_surjective hST _ hK 1 0
  obtain ⟨b, hb, hb₁, hb₂⟩ := sLocalPWCompactTests_moments_surjective hST _ hK 0 1
  have hMa : M a = (1, 0) := Prod.ext ha₁ ha₂
  have hMb : M b = (0, 1) := Prod.ext hb₁ hb₂
  let p (x : B(T)) := x - (M x).1 • a - (M x).2 • b
  have hc : Continuous M := sLocalPW_moments_continuous T
  have hp : Continuous p := (continuous_id.sub ((continuous_fst.comp hc).smul continuous_const)).sub
    ((continuous_snd.comp hc).smul continuous_const)
  have hp₀ : p 0 = 0 := by simp [p]
  refine ⟨fun n ↦ q(T, χ) (p (v n)), ?_, fun n ↦ ?_⟩
  · have h := ((sLocalHomogeneousAdelicTheta F T χ).ker.mkQL.continuous.comp hp).continuousAt.tendsto.comp hv
    change Tendsto (fun n ↦ q(T, χ) (p (v n))) atTop (𝓝 (q(T, χ) (p 0))) at h
    rwa [hp₀, map_zero] at h
  · rw [← map_sub]
    apply Submodule.le_topologicalClosure _
    apply Submodule.mem_map_of_mem
    constructor
    · have he : z n - p (v n) = (z n - v n) + (M (v n)).1 • a + (M (v n)).2 • b := by
        dsimp only [p]; abel
      rw [he]
      exact C.add_mem (C.add_mem (hbox n) (C.smul_mem _ ha)) (C.smul_mem _ hb)
    · apply (Z₀(T)).sub_mem (hz n)
      change M (v n - (M (v n)).1 • a - (M (v n)).2 • b) = 0
      rw [map_sub, map_sub, map_smul, map_smul, hMa, hMb]
      ext <;> simp

/-- Invert the Fourier transform of the exterior error. The remaining support
fits in a fixed box, so correcting the moments gives a bounded invariant level. -/
private theorem sLocalPW_orbit_mod_level (hST : S ⊆ T) (χ : PontryaginDual J₁(T))
    (u : (SAdeleRing F S)ˣ) (r : ℝ) (hr : 1 < r)
    (ha : InfiniteAdeleRing.ringEquiv_mixedSpace F u.val.1 =
      algebraMap ℝ (mixedEmbedding.mixedSpace F) r) (hf : u.val.2 = 1)
    (c : ℂ) (f : B(S)) (z : ℕ → B(S)) (hz : ∀ n, z n ∈ Z₀(S))
    (hF : ∀ n (x : SAdeleRing F S), sAdeleSchwartzFourier (z n) (Multiplicative.ofAdd x) =
      c ^ n * f (Multiplicative.ofAdd (u.val ^ n * x))) :
    ∃ (B : ℝ) (e : ℕ → Θ(T, χ)), Tendsto e atTop (𝓝 0) ∧
      ∀ n, q(T, χ) (Π(hST) (z n)) - e n ∈ invPW(hST, B, χ) := by
  obtain ⟨K, v, hK, hv, he⟩ := sLocalPW_exterior_adelic u r hr ha hf c f
  let : T2Space (Multiplicative (SAdeleRing F S)) := inferInstanceAs (T2Space
    (((w : InfinitePlace F) → w.Completion) × ((v : S) → v.val.adicCompletion F)))
  have hcompact : IsCompact (Multiplicative.toAdd ⁻¹' K) := hK
  obtain ⟨X, hX, hbound⟩ := sLocalAbsolutePW_compact_box hcompact
  obtain ⟨L, hL⟩ := sLocal_fourier_continuousLinear (F := F) (S := S)
  let I := L.comp (L.comp L)
  have hI (b : B(S)) : L (I b) = b := by
    change L (L (L (L b))) = b
    simp only [hL, sLocalAbsolutePW_fourier_inv]
  let w (n : ℕ) := Π(hST) (I (v n))
  have hw : Tendsto w atTop (𝓝 0) := by
    have h := ((sAdeleSchwartzTransition_isEmbedding F hST).continuous.comp I.continuous).continuousAt.tendsto.comp hv
    change Tendsto w atTop (𝓝 (Π(hST) (I 0))) at h
    rwa [map_zero, map_zero] at h
  have hbox (n : ℕ) : Π(hST) (z n) - w n ∈ sLocalPWCompactTests hST (sLocalPWBox S X) := by
    refine (mem_sLocalPWCompactTests hST _ _).mpr ⟨z n - I (v n), map_sub _ _ _, ?_⟩
    have hs : tsupport (sAdeleSchwartzFourier (z n - I (v n))).val ⊆ Multiplicative.toAdd ⁻¹' K := by
      apply closure_minimal _ hcompact.isClosed
      intro y hy
      by_contra h
      have eqn := (hF n y.toAdd).trans (he n y.toAdd h).symm
      apply hy
      rw [← hL, map_sub, hI]
      exact sub_eq_zero.mpr ((congrArg (fun t : B(S) ↦ t y) (hL (z n))).trans eqn)
    exact ⟨hcompact.of_isClosed_subset (isClosed_tsupport _) hs, hs.trans hbound⟩
  obtain ⟨e, ht, h⟩ := sLocalPW_correct_box_errors hST χ X hX _ w
    (fun n ↦ (sLocalAbsolutePW_insert_polar hST _).mpr (hz n)) hw hbox
  exact ⟨X ^ count(S), e, ht, fun n ↦ sLocalAbsolutePW_le_invariant hST X hX _ χ (h n)⟩

/-- If one step fixes a class modulo a closed level, all positive iterates
do. A fixed further translation shrinks the bounded remainders into that level. -/
private theorem sLocalPW_limit_of_orbit (hST : S ⊆ T) (χ : PontryaginDual J₁(T))
    (g : J(T)) (Z : ℝ) (hZ : 0 < Z) (x : Θ(T, χ)) (hg : 1 < ((m(T) g).val : ℝ))
    (hd : x - A(T, χ) g x ∈ invPW(hST, Z, χ))
    (B : ℝ) (e : ℕ → Θ(T, χ)) (he : Tendsto e atTop (𝓝 0))
    (hB : ∀ n : ℕ, A(T, χ) (g ^ n) x - e n ∈ invPW(hST, B, χ)) :
    x ∈ invPW(hST, Z, χ) := by
  let W := invPW(hST, Z, χ)
  let ρ := A(T, χ)
  change x - ρ g x ∈ W at hd
  have hd' (n : ℕ) : x - ρ (g ^ n) x ∈ W := by
    induction n with
    | zero =>
      rw [pow_zero, map_one]
      change x - x ∈ W
      rw [sub_self]
      exact W.zero_mem
    | succ n ih =>
      have h := sLocalInvariantPW_translate hST hZ _ (Or.inr rfl) χ g hg.le _ ih
      change ρ g (x - ρ (g ^ n) x) ∈ W at h
      rw [map_sub] at h
      rw [pow_succ', map_mul]
      change x - ρ g (ρ (g ^ n) x) ∈ W
      exact (sub_add_sub_cancel x (ρ g x) (ρ g (ρ (g ^ n) x))) ▸ W.add_mem hd h
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (B / Z) hg
  have hscale : B ≤ ((m(T) (g ^ m)).val : ℝ) * Z := by
    rw [map_pow, Units.val_pow_eq_pow_val, NNReal.coe_pow]
    exact ((div_lt_iff₀ hZ).mp hm).le
  have hmem (n : ℕ) : x - ρ (g ^ m) (e n) ∈ W := by
    have h := sLocalInvariantPW_translate_bound hST B Z _ (Or.inr rfl) χ (g ^ m) hscale _ (hB n)
    change ρ (g ^ m) (ρ (g ^ n) x - e n) ∈ W at h
    rw [map_sub] at h
    have h' := hd' (m + n)
    rw [pow_add, map_mul] at h'
    change x - ρ (g ^ m) (ρ (g ^ n) x) ∈ W at h'
    have hsum := W.add_mem h' h
    rwa [sub_add_sub_cancel] at hsum
  have ht : Tendsto (fun n ↦ x - ρ (g ^ m) (e n)) atTop (𝓝 x) := by
    have h := (tendsto_const_nhds (x := x) (f := atTop (α := ℕ))).sub
      ((ρ (g ^ m)).continuous.continuousAt.tendsto.comp he)
    change Tendsto (fun n ↦ x - ρ (g ^ m) (e n)) atTop (𝓝 (x - ρ (g ^ m) 0)) at h
    rwa [map_zero, sub_zero] at h
  exact (Submodule.isClosed_topologicalClosure _).mem_of_tendsto ht (Eventually.of_forall hmem)

/-- Translating the singleton difference by the inverse uniformizer gives a
difference with the identity, with translation module equal to the residue size. -/
private theorem sLocalPW_uniformizer_difference (hST : S ⊆ T) (v : T) (hv : v.val ∉ S)
    (h : ({v.val} : Finset V) ⊆ T) (χ : PontryaginDual J₁(T)) :
    let Q := (q(T, χ)).comp (Π(hST))
    ∃ g : J(T), ((m(T) g).val : ℝ) = v.val.asIdeal.absNorm ∧
      ∀ f, A(T, χ) g (PV(h, χ) (Q f)) = A(T, χ) g (Q f) - Q f := by
  intro Q
  obtain ⟨p, hp⟩ := (Valued.v : Valuation (v.val.adicCompletion F)
    (WithZero (Multiplicative ℤ))).exists_isUniformizer_of_isCyclic_of_nontrivial
  let π := sLocalPW_singlePlaceUnit v (Units.mk0 p.val hp.ne_zero)
  let k : J(T) := QuotientGroup.mk π
  let ρ := A(T, χ)
  have hP (f : B(S)) : PV(h, χ) (Q f) = Q f - ρ k (Q f) := by
    change PV(h, χ) (Submodule.Quotient.mk (Π(hST) f)) = _
    rw [sLocalHomogeneousThetaPrincipalValue_mk, sLocalPW_principalValue_singleton_test hST v hv h p hp]
    exact (map_sub (q(T, χ)) _ _).trans (congrArg (Q f - ·)
      ((existsUnique_sLocalHomogeneousThetaAction χ).exists.choose_spec.2 π _).symm)
  have undo (y : Θ(T, χ)) : ρ k⁻¹ (ρ k y) = y := by
    change (ρ k⁻¹ * ρ k) y = y
    rw [← map_mul, inv_mul_cancel, map_one]
    rfl
  have hd (f : B(S)) : ρ k⁻¹ (PV(h, χ) (Q f)) = ρ k⁻¹ (Q f) - Q f :=
    (congrArg (ρ k⁻¹) (hP f)).trans ((map_sub (ρ k⁻¹) _ _).trans
      (congrArg (ρ k⁻¹ (Q f) - ·) (undo (Q f))))
  refine ⟨k⁻¹, ?_, hd⟩
  rw [map_inv, Units.val_inv_eq_inv_val, NNReal.coe_inv,
      show ((m(T) k).val : ℝ) = (v.val.asIdeal.absNorm : ℝ)⁻¹ from sLocalPW_singlePlaceUnit_norm v p hp,
      inv_inv]

/-- The translated singleton difference identifies the action on an inserted
test with the scaled translation of its base representative. -/
private theorem sLocalPW_dilation_action {E H : Type*} [AddCommGroup E] [Module ℂ E]
    [AddCommGroup H] [Module ℂ H] (Q : E →ₗ[ℂ] H) (U P : H →ₗ[ℂ] H)
    (f w : E) (c : ℂ) (he : Q (f - c • w) = -c • P (Q w))
    (hd : U (P (Q w)) = U (Q w) - Q w) : U (Q f) = Q (c • w) := by
  have h := congrArg U he
  simp only [map_sub, map_smul, hd, map_neg, neg_smul, smul_sub, neg_sub] at h
  exact (sub_left_inj.mp h).trans (map_smul Q c w).symm

/-- Iterate the Fourier change of variables for a scaled base translation. -/
private theorem sLocalPW_fourier_dilation_orbit (u : (SAdeleRing F S)ˣ) (c : ℂ) (f : B(S)) :
    let D := c • unitTranslateEnd (R := SAdeleRing F S) u
    ∃ d : ℂ, ∀ (n : ℕ) (x : SAdeleRing F S),
      sAdeleSchwartzFourier ((D ^ n) f) (Multiplicative.ofAdd x) =
        d ^ n * sAdeleSchwartzFourier f (Multiplicative.ofAdd (u.val ^ n * x)) := by
  intro D
  obtain ⟨L, hL⟩ := sLocal_fourier_continuousLinear (F := F) (S := S)
  obtain ⟨b, hb⟩ := sLocalAbsolutePW_translate_fourier u
  let d := c * ((b : ℝ) : ℂ)
  have hstep (t : B(S)) (x : SAdeleRing F S) :
      L (D t) (Multiplicative.ofAdd x) = d * L t (Multiplicative.ofAdd (u.val * x)) := by
    change L (c • schwartzBruhatUnitTranslate u t) _ = _
    rw [map_smul]
    change c * L (schwartzBruhatUnitTranslate u t) _ = _
    rw [hL, hb, hL, ← mul_assoc]
  refine ⟨d, fun n ↦ ?_⟩
  induction n with
  | zero => intro x; simp only [pow_zero, one_mul]; rfl
  | succ n ih =>
    intro x
    rw [pow_succ' D]
    change sAdeleSchwartzFourier (D ((D ^ n) f)) _ = _
    rw [← hL, hstep, hL, ih, pow_succ' d, pow_succ u.val, mul_assoc (u.val ^ n), mul_assoc d]

/-- Dividing a singleton principal value divides the invariant cutoff by
the residue size. The inverse uniformizer orbit is null modulo a fixed level. -/
private theorem sLocalInvariantPW_divide_singleton (hST : S ⊆ T) (hPic : PicTrivial)
    (ω : PontryaginDual C₁) (hu : NormOneCharacterUnramifiedOutside ω S)
    (χ : PontryaginDual J₁(T)) (hχ : χ = descend(hST, ω, hu))
    (v : T) (hv : v.val ∉ S) (h : ({v.val} : Finset V) ⊆ T)
    (Y : ℝ) (hY : 0 < Y) (x : Θ(T, χ)) (hx : x ∈ H₀(χ))
    (hPx : PV(h, χ) x ∈ invPW(hST, Y, χ)) :
    x ∈ invPW(hST, Y / v.val.asIdeal.absNorm, χ) := by
  obtain ⟨t, ht, rfl⟩ := Submodule.mem_map.mp hx
  obtain ⟨f, hq, hf⟩ := sLocalAbsolutePW_exists_insert_rep hST hPic ω hu χ hχ t
  let Q := (q(T, χ)).comp (Π(hST))
  change Q f = q(T, χ) t at hq
  rw [← hq] at hPx ⊢
  obtain ⟨g, hg, hdiff⟩ := sLocalPW_uniformizer_difference hST v hv h χ
  obtain ⟨u, r, c, hr, ha, hu₁, hdil⟩ := sLocalPW_singleton_dilation hST v hv h χ
  let D := c • unitTranslateEnd (R := SAdeleRing F S) u
  have hpol (n : ℕ) : (D ^ n) f ∈ Z₀(S) := by
    induction n with
    | zero => exact hf ht
    | succ n ih =>
      rw [pow_succ']
      exact (Z₀(S)).smul_mem c (sLocalAbsolutePW_unitTranslate_polar u _ ih)
  let ρ := A(T, χ)
  have hact (w : B(S)) : ρ g (Q w) = Q (D w) :=
    sLocalPW_dilation_action Q (ρ g).toLinearMap (PV(h, χ)) w
      (schwartzBruhatUnitTranslate u w) c (hdil w) (hdiff _)
  have horbit (n : ℕ) : ρ (g ^ n) (Q f) = Q ((D ^ n) f) := by
    induction n with
    | zero => rw [pow_zero, map_one, pow_zero]; rfl
    | succ n ih =>
      rw [pow_succ' g, map_mul ρ, pow_succ' D]
      exact (congrArg (ρ g) ih).trans (hact _)
  obtain ⟨d, hF⟩ := sLocalPW_fourier_dilation_orbit u c f
  obtain ⟨B, e, he, hB⟩ := sLocalPW_orbit_mod_level hST χ u r hr ha hu₁ d
    (sAdeleSchwartzFourier f) _ hpol hF
  have hN : (1 : ℝ) < v.val.asIdeal.absNorm := by exact_mod_cast HeightOneSpectrum.one_lt_absNorm v.val
  have hpos := zero_lt_one.trans hN
  refine sLocalPW_limit_of_orbit hST χ g _ (div_pos hY hpos) _ (hg.symm ▸ hN) ?_ B e he
    (fun n ↦ (horbit n).symm ▸ hB n)
  have hs := sLocalInvariantPW_translate_bound hST Y (Y / v.val.asIdeal.absNorm)
    _ (Or.inr rfl) χ g (by rw [hg, mul_div_cancel₀ _ hpos.ne']) _ hPx
  have hd := hdiff f
  change A(T, χ) g (PV(h, χ) (Q f)) = A(T, χ) g (Q f) - Q f at hd
  rw [hd] at hs
  have hneg := (invPW(hST, Y / v.val.asIdeal.absNorm, χ)).neg_mem hs
  rwa [neg_sub] at hneg

/-- Peel off the added places one at a time, retaining zero moments for each
intermediate principal value. -/
private theorem sLocalInvariantPW_divide_finset (hST : S ⊆ T) (hPic : PicTrivial)
    (ω : PontryaginDual C₁) (hu : NormOneCharacterUnramifiedOutside ω S)
    (χ : PontryaginDual J₁(T)) (hχ : χ = descend(hST, ω, hu))
    (R : Finset V) (hRT : R ⊆ T) (hd : Disjoint R S)
    (x : Θ(T, χ)) (hx : x ∈ H₀(χ)) (Y : ℝ) (hY : 0 < Y)
    (hP : PV(hRT, χ) x ∈ invPW(hST, Y, χ)) : x ∈ invPW(hST, Y / size(R), χ) := by
  induction R using Finset.induction_on generalizing Y with
  | empty =>
    rw [sLocalAbsolutePW_pv_empty hRT χ, LinearMap.id_apply] at hP
    rw [Finset.prod_empty, div_one]
    exact hP
  | @insert v R hv ih =>
    have hR := (Finset.subset_insert v R).trans hRT
    have hvT := hRT (Finset.mem_insert_self v R)
    have h₁ := Finset.singleton_subset_iff.mpr hvT
    have hd' := Finset.disjoint_insert_left.mp hd
    have hRp : PV(hR, χ) x ∈ H₀(χ) := sLocalPW_polar_map_le hR χ (Submodule.mem_map_of_mem hx)
    rw [sLocalAbsolutePW_pv_insert R v hv hRT χ, LinearMap.comp_apply] at hP
    have h := sLocalInvariantPW_divide_singleton hST hPic ω hu χ hχ ⟨v, hvT⟩ hd'.1 h₁ Y hY _ hRp hP
    have hN : (0 : ℝ) < v.asIdeal.absNorm := by
      exact_mod_cast (zero_lt_one.trans (HeightOneSpectrum.one_lt_absNorm v))
    rw [Finset.prod_insert hv, ← div_div]
    exact ih hR hd'.2 _ (div_pos hY hN) h

include hT hdis hsat hPic hp hp₀ hχ

/-- Paper: Theorem 8.4.3.4(2), p. 477. The invariant level intersects the
zero-moment principal-value range in the image of the level with divided cutoff. -/
theorem sLocalInvariantPW_principalValue_range (Y : ℝ) (_hY : 0 < Y) :
    invPW(hST, Y, χ) ⊓ Rₚ₀(p, χ) =
      (invPW(hST, Y / size(sLocalPrimaryPlaces T p), χ)).map (PVₚ(p, χ)) := by
  let R := sLocalPrimaryPlaces (F := F) T p
  have hR := sLocalPrimaryPlaces_subset (F := F) T p
  have hd : Disjoint R S := hdis.symm.mono_left hp₀
  have hN : 0 < size(R) := Finset.prod_pos fun v _ ↦ by
    exact_mod_cast (zero_lt_one.trans (HeightOneSpectrum.one_lt_absNorm v))
  apply le_antisymm
  · rintro _ ⟨hY, x, hx, rfl⟩
    exact Submodule.mem_map_of_mem (sLocalInvariantPW_divide_finset hST hPic ω hu χ hχ R hR hd x hx Y _hY hY)
  · rintro _ ⟨x, hx, rfl⟩
    have h := sLocalInvariantPW_principalValue_finset hST R hR hd χ _ (div_pos _hY hN).le x hx
    rw [mul_div_cancel₀ _ hN.ne'] at h
    exact ⟨h, Submodule.mem_map_of_mem (sLocalPW_zeroMomentLevel_le hST _ χ hx)⟩

section

omit hT hdis hsat hPic hp hp₀ hχ

local notation "pairJet(" c ", " n ", " f ")" =>
  iteratedDeriv n (fun z : ℂ ↦ sLocalIdelicZFunction (sAdeleSchwartzFourier f)
      (dualQuasiCharacter (m(T)) (isProperMap_sIdeleQuotientNorm F T).continuous (twistAt(c, z)))) 0

/-- Principal value on a nonempty set of finite places removes the first
trivial-component moment and scales the second by a nonzero constant. -/
private theorem sLocalPW_principalValue_trivial_moments (R : Finset V)
    (hRT : R ⊆ T) (hR : R.Nonempty) :
    let mom (f : B(T)) := (f (Multiplicative.ofAdd 0), sAdeleSchwartzFourier f (Multiplicative.ofAdd 0))
    ∃ a : ℂ, a ≠ 0 ∧ ∀ f : B(T), mom (sAdelePrincipalValue F hRT f) =
      (0, a * (mom f).2) := by
  intro mom
  classical
  let G := IdeleClassGroup (𝓞 F) F
  let τ : PontryaginDual G := 1
  let E := reciprocalPartialHeckeEulerProduct τ R
  let τ₀ : QuasiCharacter G := (⟨Circle.coeHom, continuous_subtype_val⟩ : Circle →ₜ* ℂ).comp τ
  have hτ₀ : τ₀ = 1 := by
    ext z
    rfl
  have hT : τ₀ ∈ unramifiedOutside F T := by
    rw [hτ₀]
    exact (mem_unramifiedOutside_iff F T 1).mpr fun _ _ _ ↦ rfl
  let b := sIdeleRestriction F T ⟨τ₀, hT⟩
  have hb : b = 1 := ContinuousMonoidHom.ext fun x ↦
    QuotientGroup.induction_on x fun a ↦
      (sIdeleRestriction_mk F T ⟨τ₀, hT⟩ a).trans (DFunLike.congr_fun hτ₀ _)
  have hc : twistAt(b, (0 : ℂ)) = 1 := by
    apply ContinuousMonoidHom.ext
    intro x
    change b x * _ ^ (0 : ℂ) = 1
    rw [Complex.cpow_zero, mul_one, hb]
    rfl
  have hE (s : ℂ) : AnalyticAt ℂ E s :=
    (sLocalPrincipalValue_multiplier_order hRT τ hT s).1
  have ha : E 1 ≠ 0 := Finset.prod_ne_zero_iff.mpr fun v _ hv ↦ by
    have h : (1 : ℂ).re = 0 := (sLocalPrincipalValue_factor_order τ v 1).2.2 hv
    norm_num at h
  have hE₀ : E 0 = 0 := by
    by_contra he
    have ho := (sLocalPrincipalValue_multiplier_order hRT τ hT (0 : ℂ)).2.1
    change meromorphicOrderAt E 0 = (sLocalFinitePoleMultiplicity R (twistAt(b, (0 : ℂ))) : WithTop ℤ) at ho
    rw [hc, sLocalFinitePoleMultiplicity_one R hRT,
      ((hE 0).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff).mpr he] at ho
    exact (show (0 : WithTop ℤ) < (R.card : WithTop ℤ) by exact_mod_cast Finset.card_pos.mpr hR).ne ho
  refine ⟨E 1, ha, fun f ↦ ?_⟩
  let g := sAdelePrincipalValue F hRT f
  let fG := sAdeleSchwartzToGlobal F T f
  let gG := sAdeleSchwartzToGlobal F T g
  let X (u : SchwartzBruhat (Multiplicative (AdeleRing (𝓞 F) F))) (s : ℂ) :=
    globalIdelicZFunction u (ideleClassNormTwist τ s)
  have hchart := sLocalPrincipalValue_chart_eq_of_class τ gG (adelePrincipalValue F R fG)
    (sLocalPrincipalValue_homogeneous_comm hRT hR (1 : PontryaginDual C₁) f)
  have hEq : X gG =ᶠ[codiscrete ℂ] (fun s ↦ E s * X fG s) :=
    (Filter.EventuallyEq.of_eq hchart).trans (globalPrincipalValueConverse_mellin R τ fG)
  let m : ℂ := (normOneIdeleClassTamagawaMeasure F univ).toReal
  have hm : m ≠ 0 := sLocalPolarPrincipalValue_mass_ne_zero
  have h0 : -m * gG (Multiplicative.ofAdd 0) = E 0 * (-m * fG (Multiplicative.ofAdd 0)) := by
    apply tendsto_nhds_unique (globalIdelicZFunction_residue_zero gG)
    have h := ((hE 0).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds :
      𝓝[≠] (0 : ℂ) ≤ 𝓝 0)).mul (globalIdelicZFunction_residue_zero fG)
    have hnear : X gG =ᶠ[𝓝[≠] (0 : ℂ)] (fun s ↦ E s * X fG s) := nhdsNE_le_codiscrete 0 hEq
    refine h.congr' (hnear.mono fun s hs ↦ ?_)
    change E s * (s * X fG s) = s * X gG s
    rw [hs]
    ring
  have h1 : m * adeleSchwartzFourier gG (Multiplicative.ofAdd 0) =
      E 1 * (m * adeleSchwartzFourier fG (Multiplicative.ofAdd 0)) := by
    apply tendsto_nhds_unique (globalIdelicZFunction_residue_one gG)
    have h := ((hE 1).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds :
      𝓝[≠] (1 : ℂ) ≤ 𝓝 1)).mul (globalIdelicZFunction_residue_one fG)
    have hnear : X gG =ᶠ[𝓝[≠] (1 : ℂ)] (fun s ↦ E s * X fG s) := nhdsNE_le_codiscrete 1 hEq
    refine h.congr' (hnear.mono fun s hs ↦ ?_)
    change E s * ((s - 1) * X fG s) = (s - 1) * X gG s
    rw [hs]
    ring
  obtain ⟨a, ha₀, hM⟩ := sAdeleSchwartzToGlobal_fourier_zero_scale (F := F) (S := T)
  apply Prod.ext
  · change g (Multiplicative.ofAdd 0) = 0
    have hg : gG (Multiplicative.ofAdd 0) = 0 := by
      rw [hE₀, zero_mul] at h0
      exact (mul_eq_zero.mp h0).resolve_left (neg_ne_zero.mpr hm)
    change sAdeleSchwartzToGlobal F T g (Multiplicative.ofAdd 0) = 0 at hg
    rwa [sAdeleSchwartzToGlobal_apply, ite_eq_left (fun v _ ↦ (v.adicCompletionIntegers F).zero_mem),
      map_zero] at hg
  · change sAdeleSchwartzFourier g (Multiplicative.ofAdd 0) = E 1 *
      sAdeleSchwartzFourier f (Multiplicative.ofAdd 0)
    change m * adeleSchwartzFourier (sAdeleSchwartzToGlobal F T g) _ =
      E 1 * (m * adeleSchwartzFourier (sAdeleSchwartzToGlobal F T f) _) at h1
    rw [hM, hM, mul_left_comm (E 1) m, mul_left_comm (E 1) a] at h1
    exact mul_left_cancel₀ ha₀ (mul_left_cancel₀ hm h1)

private theorem sLocalPW_trivial_jet_zero_iff (p : Vℚ)
    (i : Iₚ(p, (1 : PontryaginDual J₁(T)))) (hi : i.val = (1, 0)) (f : B(T)) :
    sLocalOrbitalFourierJet i (q(T, (1 : PontryaginDual J₁(T))) f) = 0 ↔
      f (Multiplicative.ofAdd 0) = 0 := by
  classical
  let R := sLocalPrimaryPlaces T p
  let r := sLocalFinitePoleMultiplicity R (1 : QuasiCharacter J(T))
  let m := sLocalRhoPoleOrder (1 : QuasiCharacter J(T))
  have hr : 0 < r := by simpa only [hi] using i.property.2
  have hm : 0 < m := hr.trans_le (sLocalPrincipalValue_multiplicity_le R _)
  let G := IdeleClassGroup (𝓞 F) F
  let τ : PontryaginDual G := 1
  let τ₀ : QuasiCharacter G := (⟨Circle.coeHom, continuous_subtype_val⟩ : Circle →ₜ* ℂ).comp τ
  have hτ₀ : τ₀ = 1 := by
    ext z
    rfl
  have hT : τ₀ ∈ unramifiedOutside F T := by
    rw [hτ₀]
    exact (mem_unramifiedOutside_iff F T 1).mpr fun _ _ _ ↦ rfl
  let b := sIdeleRestriction F T ⟨τ₀, hT⟩
  have hb : b = 1 := ContinuousMonoidHom.ext fun x ↦
    QuotientGroup.induction_on x fun a ↦ (sIdeleRestriction_mk F T ⟨τ₀, hT⟩ a).trans (DFunLike.congr_fun hτ₀ _)
  have hc : twistAt(b, (0 : ℂ)) = 1 := by
    apply ContinuousMonoidHom.ext
    intro x
    change b x * _ ^ (0 : ℂ) = 1
    rw [Complex.cpow_zero, mul_one, hb]
    rfl
  have hz (z : ℂ) : twistAt((1 : QuasiCharacter J(T)), z) = twistAt(b, z) := by
    rw [← hc, normTwist_normTwist, add_zero]
  let E (z : ℂ) := sLocalIdelicZFunction f (twistAt((1 : QuasiCharacter J(T)), z))
  let F' := sAdeleSchwartzToGlobal F T f
  let L (z : ℂ) := globalIdelicZFunction F' (ideleClassNormTwist τ z)
  have hglobal : meromorphicOrderAt L 0 =
      meromorphicOrderAt E 0 + (((-1 : ℤ) : WithTop ℤ) + (m : WithTop ℤ)) := by
    have h := sLocalPrincipalValue_insertion_order (T := R) τ hT f 0
      (show 0 < sLocalFinitePoleMultiplicity R (twistAt(b, (0 : ℂ))) by rw [hc]; exact hr)
    have hτ : ideleClassNormTwist τ 0 = 1 := (sLocalPrincipalValue_global_chart_zero τ).trans hτ₀
    dsimp only at h
    rw [sLocalPrincipalValue_global_euler_order τ 0 (by simp), ite_eq_left hτ] at h
    change meromorphicOrderAt L 0 =
      meromorphicOrderAt (fun z ↦ sLocalIdelicZFunction f (twistAt(b, z))) 0 +
        (((-1 : ℤ) : WithTop ℤ) + (sLocalRhoPoleOrder (twistAt(b, (0 : ℂ))) : WithTop ℤ)) at h
    rw [hc] at h
    have he : E = fun z ↦ sLocalIdelicZFunction f (twistAt(b, z)) :=
      funext fun z ↦ congrArg (sLocalIdelicZFunction f) (hz z)
    rw [he]
    exact h
  have hLaurent : sLocalPrincipalPartCoeff (1 : QuasiCharacter J(T)) m f = 0 ↔
      ((-(m - 1 : ℕ) : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt E 0 := by
    refine Iff.trans ?_ (sLocalPrincipalValue_coeff_order f 1 1)
    change _ ↔ ∀ k : ℕ, m - 1 < k → k ≤ m → _
    exact ⟨fun h k hk hk' ↦ by rwa [show k = m by omega], fun h ↦ h m (by omega) le_rfl⟩
  have horder : sLocalPrincipalPartCoeff (1 : QuasiCharacter J(T)) m f = 0 ↔
      0 ≤ meromorphicOrderAt L 0 := by
    rw [hLaurent, hglobal]
    simpa only [ite_true, Nat.sub_self, Nat.cast_zero] using
      sLocalPrincipalValue_bound_shift (meromorphicOrderAt E 0) m 1 one_pos hm True
  have hmass := sLocalPolarPrincipalValue_mass_ne_zero (F := F)
  have hres := globalIdelicZFunction_residue_zero F'
  have hzero : 0 ≤ meromorphicOrderAt L 0 ↔ F' (Multiplicative.ofAdd 0) = 0 := by
    have hZ : MeromorphicAt L 0 :=
      ((globalIdelicZFunction_meromorphic F' τ) (mem_univ 0)).meromorphicAt
    have hmul : MeromorphicAt (fun z ↦ z * L z) 0 := analyticAt_id.meromorphicAt.mul hZ
    have hO : meromorphicOrderAt (fun z ↦ z * L z) 0 = 1 + meromorphicOrderAt L 0 := by
      change meromorphicOrderAt (id * L) 0 = _
      rw [meromorphicOrderAt_mul analyticAt_id.meromorphicAt hZ, meromorphicOrderAt_id]
    have hcalc : (0 : WithTop ℤ) < 1 + meromorphicOrderAt L 0 ↔ 0 ≤ meromorphicOrderAt L 0 := by
      cases meromorphicOrderAt L 0 using WithTop.recTopCoe with
      | top => simp
      | coe k =>
        change ((0 : ℤ) : WithTop ℤ) < (1 : ℤ) + (k : WithTop ℤ) ↔
          ((0 : ℤ) : WithTop ℤ) ≤ (k : WithTop ℤ)
        rw [← WithTop.coe_add, WithTop.coe_lt_coe, WithTop.coe_le_coe]
        omega
    rw [← hcalc, ← hO, ← tendsto_zero_iff_meromorphicOrderAt_pos hmul]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · exact (mul_eq_zero.mp (tendsto_nhds_unique hres h)).resolve_left (neg_ne_zero.mpr hmass)
    · simpa only [h, mul_zero] using hres
  have hi₀ : sLocalOrbitalFourierJet i (q(T, (1 : PontryaginDual J₁(T))) f) = pairJet(1, 0, f) :=
    (sLocalOrbitalFourierJet_mk i f).trans (congrArg
      (fun j : QuasiCharacter J(T) × ℕ ↦ pairJet(j.1, j.2, f)) hi)
  -- Compare the reflected value with the leading coefficient.
  rw [hi₀]
  refine (?_ : _ ↔ sLocalPrincipalPartCoeff (1 : QuasiCharacter J(T)) m f = 0).trans
    (horder.trans (hzero.trans ?_))
  · -- The leading correcting-factor residue is nonzero.
    let C := complexResidue (fun z : ℂ ↦ sLocalRhoFactor (twistAt((1 : QuasiCharacter J(T)), z)) *
      z ^ ((m : ℤ) - 1)) 0
    have hformula (g : B(T)) :
        sLocalPrincipalPartCoeff (1 : QuasiCharacter J(T)) m g = C * pairJet(1, 0, g) := by
      have h := sLocalPrincipalPartCoeff_lower_formula (1 : QuasiCharacter J(T)) g m hm le_rfl
      change sLocalPrincipalPartCoeff (1 : QuasiCharacter J(T)) m g =
        ∑ l ∈ Finset.range (m - m + 1),
          complexResidue (fun z : ℂ ↦ sLocalRhoFactor (twistAt((1 : QuasiCharacter J(T)), z)) *
            z ^ ((m : ℤ) - (l : ℤ) - 1)) 0 *
            (pairJet(1, m - m - l, g) / ((m - m - l).factorial : ℂ)) at h
      simpa only [C, Nat.sub_self, Nat.zero_add, Finset.sum_range_one, Nat.cast_zero, sub_zero,
        Nat.factorial_zero, Nat.cast_one, div_one] using h
    have hC : C ≠ 0 := by
      intro h
      apply sLocalPrincipalPartCoeff_leading_ne_zero _ hm
      apply ContinuousLinearMap.ext
      intro g
      change sLocalPrincipalPartCoeff (1 : QuasiCharacter J(T)) m g = (0 : ℂ)
      simp only [hformula, h, zero_mul]
    rw [hformula, mul_eq_zero, or_iff_right hC]
  · change sAdeleSchwartzToGlobal F T f (Multiplicative.ofAdd 0) = 0 ↔ _
    rw [sAdeleSchwartzToGlobal_apply, ite_eq_left (fun v _ ↦ (v.adicCompletionIntegers F).zero_mem),
      map_zero]

private theorem sLocalPW_trivial_moment_comparison {E : Type*}
    [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    (M : E →L[ℂ] ℂ × ℂ) (hM : Surjective M) (P : E →ₗ[ℂ] E) (hP : Injective P)
    (a : ℂ) (ha : a ≠ 0) (h : ∀ x, M (P x) = (0, a * (M x).2))
    (D : Submodule ℂ E) (hD : D = M.ker)
    (L : (D ⧸ (D.map P).comap D.subtype) →L[ℂ] (E ⧸ P.range))
    (hL : ∀ x : D, L (((D.map P).comap D.subtype).mkQ x) = P.range.mkQ x.val) :
    Module.finrank ℂ L.ker = 1 ∧
      Module.finrank ℂ ((E ⧸ P.range) ⧸ L.range) = 1 ∧
      ∀ x : E, P.range.mkQ x ∈ L.range ↔ (M x).1 = 0 := by
  subst D
  let D := M.ker
  let N := (D.map P).comap D.subtype
  let R := P.range
  let D₀ := (ContinuousLinearMap.snd ℂ ℂ ℂ |>.comp M).ker
  let m₁ := (ContinuousLinearMap.fst ℂ ℂ ℂ).comp M
  have h₁R : R ≤ m₁.ker := by
    rintro _ ⟨x, rfl⟩
    exact congrArg Prod.fst (h x)
  let mQ := R.liftQL m₁ h₁R
  have hmQ : Surjective mQ := by
    intro y
    obtain ⟨z, hz⟩ := hM (y, 0)
    exact ⟨R.mkQ z, congrArg Prod.fst hz⟩
  have hmem (x : E) : R.mkQ x ∈ L.range ↔ (M x).1 = 0 := by
    constructor
    · rintro ⟨v, hv⟩
      obtain ⟨y, rfl⟩ := N.mkQ_surjective v
      have h := congrArg mQ hv
      change mQ (L (N.mkQ y)) = (M x).1 at h
      rw [hL] at h
      exact h.symm.trans (congrArg Prod.fst (show M y.val = 0 from y.property))
    · intro hx
      obtain ⟨y, hy⟩ := hM (0, (M x).2 / a)
      have hP' : M (P y) = M x := by
        rw [h y, hy, mul_div_cancel₀ _ ha]
        exact Prod.ext hx.symm rfl
      have hk : x - P y ∈ D := by
        change M (x - P y) = 0
        rw [map_sub, hP', sub_self]
      refine ⟨N.mkQ ⟨x - P y, hk⟩, ?_⟩
      change L (N.mkQ ⟨x - P y, hk⟩) = R.mkQ x
      rw [hL]
      change R.mkQ (x - P y) = R.mkQ x
      rw [map_sub, show R.mkQ (P y) = 0 from (Submodule.Quotient.mk_eq_zero R).mpr ⟨y, rfl⟩,
        sub_zero]
  have hCok : L.range = mQ.ker := by
    ext z
    obtain ⟨x, rfl⟩ := R.mkQ_surjective z
    exact hmem x
  have hD (x : D₀) : P x.val ∈ D := by
    change M (P x.val) = 0
    rw [h]
    exact Prod.ext rfl (by
      change a * (M x.val).2 = 0
      rw [show (M x.val).2 = 0 from x.property, mul_zero])
  let J := (P.comp D₀.subtype).codRestrict D hD
  let A : D₀ →ₗ[ℂ] L.ker := (N.mkQ.comp J).codRestrict L.ker (by
    intro x
    change L (N.mkQ (J x)) = 0
    rw [hL]
    exact (Submodule.Quotient.mk_eq_zero R).mpr ⟨x.val, rfl⟩)
  have hA : Surjective A := by
    rintro ⟨v, hv⟩
    obtain ⟨y, rfl⟩ := N.mkQ_surjective v
    have hy : R.mkQ y.val = 0 := (hL y).symm.trans hv
    obtain ⟨x, hx⟩ := (Submodule.Quotient.mk_eq_zero R).mp hy
    have hxD : x ∈ D₀ := by
      have e := (h x).symm.trans ((congrArg M hx).trans y.property)
      exact (mul_eq_zero.mp (congrArg Prod.snd e)).resolve_left ha
    refine ⟨⟨x, hxD⟩, Subtype.ext ?_⟩
    exact congrArg N.mkQ (Subtype.ext hx)
  let B := m₁.toLinearMap.comp D₀.subtype
  have hB : Surjective B := by
    intro z
    obtain ⟨y, hy⟩ := hM (z, 0)
    exact ⟨⟨y, congrArg Prod.snd hy⟩, congrArg Prod.fst hy⟩
  have hKer : A.ker = B.ker := by
    ext x
    change A x = 0 ↔ (M x.val).1 = 0
    rw [Subtype.ext_iff]
    change Submodule.Quotient.mk (J x) = (0 : D ⧸ N) ↔ (M x.val).1 = 0
    rw [Submodule.Quotient.mk_eq_zero]
    constructor
    · rintro ⟨y, hy, hyx⟩
      have he : y = x.val := hP hyx
      exact congrArg Prod.fst (he ▸ hy : M x.val = 0)
    · intro hx
      exact ⟨x.val, Prod.ext hx x.property, rfl⟩
  refine ⟨?_, ?_, hmem⟩
  · rw [← (A.quotKerEquivOfSurjective hA).finrank_eq, hKer,
      (B.quotKerEquivOfSurjective hB).finrank_eq, Module.finrank_self]
  · rw [hCok, (mQ.toLinearMap.quotKerEquivOfSurjective hmQ).finrank_eq, Module.finrank_self]

private theorem sLocalPW_ordinary_jets_trivial_range (p : Vℚ)
    (hp : (sLocalPrimaryPlaces T p).Nonempty)
    (hPic : Subsingleton (CommRing.Pic ((T : Set V).integer F))) (f : B(T)) :
    let χ : PontryaginDual J₁(T) := 1
    (∀ j : Iₚ(p, χ), sLocalOrbitalFourierJet j (q(T, χ) f) = 0) →
      q(T, χ) f ∈ Rₚ(p, χ) := by
  classical
  intro χ hj
  let G := IdeleClassGroup (𝓞 F) F
  let τ : PontryaginDual G := 1
  let ω : PontryaginDual C₁ := τ.comp ⟨(ideleClassNorm F).ker.subtype, continuous_subtype_val⟩
  let τ₀ : QuasiCharacter G := (⟨Circle.coeHom, continuous_subtype_val⟩ : Circle →ₜ* ℂ).comp τ
  have hτ₀ : τ₀ = 1 := by ext z; rfl
  have hT : τ₀ ∈ unramifiedOutside F T := by
    rw [hτ₀]
    exact (mem_unramifiedOutside_iff F T 1).mpr fun _ _ _ ↦ rfl
  let hu : NormOneCharacterUnramifiedOutside ω T := ⟨⟨τ₀, hT⟩, fun _ ↦ rfl⟩
  have hω : ω = 1 := by ext z; rfl
  have hχ : sLocalNormOneCharacter T ω hu = χ := by
    subst ω
    exact ((normOneCharacterUnramifiedOutside_iff (F := F) (S := T) 1).mp hu).unique
      (sLocalNormOneCharacter_apply 1 hu) (fun _ _ _ _ _ ↦ rfl)
  have hRange := sLocalPrincipalValue_mem_range_of_coeff_eq_zero (sLocalPrimaryPlaces_subset T p) hp hPic τ hT f
  change (∀ c : QuasiCharacter J(T), normOneRestriction (m(T)) c =
      (⟨Circle.coeHom, continuous_subtype_val⟩ : Circle →ₜ* ℂ).comp
        (sLocalNormOneCharacter T ω hu) →
      0 < sLocalFinitePoleMultiplicity (sLocalPrimaryPlaces T p) c →
      ∀ k : ℕ, sLocalRhoPoleOrder c - sLocalFinitePoleMultiplicity (sLocalPrimaryPlaces T p) c < k →
        k ≤ sLocalRhoPoleOrder c → sLocalPrincipalPartCoeff c k f = 0) →
      q(T, sLocalNormOneCharacter T ω hu) f ∈ (PVₚ(p, sLocalNormOneCharacter T ω hu)).range at hRange
  rw [hχ] at hRange
  apply hRange
  intro c hc hn k hk hkm
  let m := sLocalRhoPoleOrder c
  let n := sLocalFinitePoleMultiplicity (sLocalPrimaryPlaces T p) c
  have hnm : n ≤ m := sLocalPrincipalValue_multiplicity_le _ _
  rw [sLocalPrincipalPartCoeff_lower_formula c f k (hn.trans_le hnm) hkm]
  apply Finset.sum_eq_zero
  intro l _
  let i : Iₚ(p, χ) := ⟨(c, m - k - l), hc, by change m - k - l < n; omega⟩
  have he : pairJet(c, m - k - l, f) = 0 :=
    (sLocalOrbitalFourierJet_mk i f).symm.trans (hj i)
  change _ * (pairJet(c, m - k - l, f) / _) = 0
  rw [he, zero_div, mul_zero]

private theorem sLocalPW_trivial_shifted_jets (p : Vℚ)
    (hp : (sLocalPrimaryPlaces T p).Nonempty)
    (hPic : Subsingleton (CommRing.Pic ((T : Set V).integer F)))
    (x : H₀((1 : PontryaginDual J₁(T)))) :
    let χ : PontryaginDual J₁(T) := 1
    let H := H₀(χ)
    (x.val ∈ Rₚ(p, χ)) ↔
      ∀ i : Iₚ(p, χ), (i.val.1 ≠ 1 ∨ sLocalPWOrbitalOrder i ≠ (sLocalPrimaryPlaces T p).card) →
        sLocalPWOrbitalFourierJet H le_rfl i (classOf(χ, p, H) x) = 0 := by
  classical
  intro χ H
  let P := sLocalPrimaryPlaces T p
  let n := P.card
  obtain ⟨f, hf, hfx⟩ := Submodule.mem_map.mp x.property
  have he (i j : Iₚ(p, χ)) (hc : j.val.1 = i.val.1) (hj : j.val.2 = sLocalPWOrbitalOrder i) :
      sLocalPWOrbitalFourierJet H le_rfl i (classOf(χ, p, H) x) = sLocalOrbitalFourierJet j x.val := by
    have h₁ := (sLocalPWOrbitalCoordinates_mk H le_rfl i x f hf hfx).1
    have hpair : j.val = (i.val.1, sLocalPWOrbitalOrder i) := Prod.ext hc hj
    have h₂ := (sLocalOrbitalFourierJet_mk j f).trans (congrArg
      (fun k : QuasiCharacter J(T) × ℕ ↦ pairJet(k.1, k.2, f)) hpair)
    exact h₁.trans (h₂.symm.trans (congrArg (sLocalOrbitalFourierJet j) hfx))
  constructor
  · intro hx i hn
    let r := sLocalFinitePoleMultiplicity P i.val.1
    have hi : i.val.2 < r := i.property.2
    have h' : sLocalPWOrbitalOrder i < r := by
      change i.val.2 + (if i.val.1 = 1 then 1 else 0) < r
      by_cases hc : i.val.1 = 1
      · rw [ite_eq_left hc]
        have hr : r = n := by dsimp only [r, n]; rw [hc, sLocalFinitePoleMultiplicity_one P (sLocalPrimaryPlaces_subset T p)]
        have hne := hn.resolve_left (not_not.mpr hc)
        change i.val.2 + (if i.val.1 = 1 then 1 else 0) ≠ n at hne
        rw [ite_eq_left hc] at hne
        omega
      · rw [ite_eq_right hc, add_zero]
        exact hi
    let j : Iₚ(p, χ) := ⟨(i.val.1, sLocalPWOrbitalOrder i), i.property.1, h'⟩
    rw [he i j rfl rfl]
    exact (sLocalOrbitalFourierJet_range_le_ker p χ j) hx
  · intro hx
    have hJets (j : Iₚ(p, χ)) : sLocalOrbitalFourierJet j x.val = 0 := by
      by_cases hc : j.val.1 = 1
      · have hn : j.val.2 < n := by
          have hj := j.property.2
          change j.val.2 < sLocalFinitePoleMultiplicity P j.val.1 at hj
          rwa [hc, sLocalFinitePoleMultiplicity_one P (sLocalPrimaryPlaces_subset T p)] at hj
        by_cases hj₀ : j.val.2 = 0
        · have hj : j.val = (1, 0) := Prod.ext hc hj₀
          exact (congrArg (sLocalOrbitalFourierJet j) hfx).symm.trans
            ((sLocalPW_trivial_jet_zero_iff p j hj f).mpr ((mem_sAdelePolarSubspace f).mp hf).1)
        · let i : Iₚ(p, χ) := ⟨(j.val.1, j.val.2 - 1), j.property.1,
            (Nat.sub_le _ _).trans_lt j.property.2⟩
          have horder : j.val.2 = sLocalPWOrbitalOrder i := by
            change j.val.2 = j.val.2 - 1 + (if j.val.1 = 1 then 1 else 0)
            rw [ite_eq_left hc]
            omega
          rw [← he i j rfl horder]
          exact hx i (Or.inr (horder ▸ hn.ne))
      · have horder : j.val.2 = sLocalPWOrbitalOrder j := by
          change j.val.2 = j.val.2 + (if j.val.1 = 1 then 1 else 0)
          rw [ite_eq_right hc, add_zero]
        rw [← he j j rfl horder]
        exact hx j (Or.inl hc)
    have hrange := sLocalPW_ordinary_jets_trivial_range p hp hPic f (fun j ↦
      (congrArg (sLocalOrbitalFourierJet j) hfx).trans (hJets j))
    exact hfx ▸ hrange

private theorem sLocalPW_trivial_moments_descend :
    let χ : PontryaginDual J₁(T) := 1
    ∃ M : Θ(T, χ) →L[ℂ] ℂ × ℂ, Surjective M ∧ H₀(χ) = M.ker ∧
      ∀ f : B(T), M (q(T, χ) f) = (f (Multiplicative.ofAdd 0), sAdeleSchwartzFourier f (Multiplicative.ofAdd 0)) := by
  intro χ
  let θ := sLocalHomogeneousAdelicTheta F T χ
  let M₀ : B(T) →L[ℂ] ℂ × ℂ :=
    ⟨(sAdelePolarValues_isLinear (F := F) (S := T)).mk' _, sLocalPW_moments_continuous T⟩
  let M := θ.ker.liftQL M₀ (fun f hf ↦ sLocalAbsolutePW_trivial_kernel_polar f hf)
  have hM : Surjective M := by
    rintro ⟨x, y⟩
    obtain ⟨f, _, h₁, h₂⟩ := sLocalPWCompactTests_moments_surjective (F := F)
      (le_rfl (a := T)) univ univ_mem x y
    exact ⟨θ.ker.mkQ f, Prod.ext h₁ h₂⟩
  have hD : H₀(χ) = M.ker := by
    ext x
    obtain ⟨f, rfl⟩ := θ.ker.mkQ_surjective x
    constructor
    · rintro ⟨g, hg, hgf⟩
      rw [← hgf]
      exact hg
    · exact fun hf ↦ Submodule.mem_map_of_mem hf
  exact ⟨M, hM, hD, fun _ ↦ rfl⟩

private theorem sLocalPW_trivial_momentPV_on_theta (p : Vℚ)
    (hp : (sLocalPrimaryPlaces T p).Nonempty) :
    let χ : PontryaginDual J₁(T) := 1
    ∀ M : Θ(T, χ) →L[ℂ] ℂ × ℂ,
      (∀ f : B(T), M (q(T, χ) f) = (f (Multiplicative.ofAdd 0), sAdeleSchwartzFourier f (Multiplicative.ofAdd 0))) →
      ∃ a : ℂ, a ≠ 0 ∧ ∀ x : Θ(T, χ), M (PVₚ(p, χ) x) = (0, a * (M x).2) := by
  intro χ M hMk
  let P := sLocalPrimaryPlaces T p
  let hP := sLocalPrimaryPlaces_subset T p
  obtain ⟨a, ha, hmul⟩ := sLocalPW_principalValue_trivial_moments P hP hp
  refine ⟨a, ha, fun x ↦ ?_⟩
  have hq : Surjective (fun f : B(T) ↦ (q(T, χ) f : Θ(T, χ))) := Submodule.mkQ_surjective _
  have hex := hq x
  with_reducible refine hex.elim fun f hf ↦ ?_
  have he : PVₚ(p, χ) (q(T, χ) f) = q(T, χ) (sAdelePrincipalValue F hP f) :=
    sLocalHomogeneousThetaPrincipalValue_mk hP χ f
  have h₁ := congrArg M ((congrArg (PVₚ(p, χ)) hf.symm).trans he)
  have h₂ := hMk (sAdelePrincipalValue F hP f)
  have h₃ := (hMk f).symm.trans (congrArg M hf)
  exact h₁.trans (h₂.trans ((hmul f).trans (congrArg (fun z : ℂ × ℂ ↦ (0, a * z.2)) h₃)))

private theorem sLocalPW_trivial_comparison_moments (p : Vℚ)
    (hp : (sLocalPrimaryPlaces T p).Nonempty) :
    let χ : PontryaginDual J₁(T) := 1
    let H := H₀(χ)
    let P := PVₚ(p, χ)
    let N := (H.map P).comap H.subtype
    ∃ L : (H ⧸ N) →L[ℂ] (Θ(T, χ) ⧸ P.range),
      (∀ x : H, L (N.mkQ x) = P.range.mkQ x.val) ∧
      Module.finrank ℂ L.ker = 1 ∧
      Module.finrank ℂ ((Θ(T, χ) ⧸ P.range) ⧸ L.range) = 1 ∧
      ∀ f : B(T), P.range.mkQ (q(T, χ) f) ∈ L.range ↔ f (Multiplicative.ofAdd 0) = 0 := by
  intro χ H P N
  classical
  let hP := sLocalPrimaryPlaces_subset T p
  have hex := sLocalPW_trivial_moments_descend (F := F) (T := T)
  with_reducible refine hex.elim fun M hM ↦ ?_
  obtain ⟨hM, hD, hMk⟩ := hM
  have hexPV := sLocalPW_trivial_momentPV_on_theta p hp M hMk
  with_reducible refine hexPV.elim fun a ha ↦ ?_
  obtain ⟨ha, hpv⟩ := ha
  have hPV := sLocalHomogeneousThetaPrincipalValue_isClosedEmbedding hP χ
  have hN : (H.map P) ≤ P.range :=
    (Submodule.map_mono (f := P) (le_top : H ≤ ⊤)).trans (Submodule.map_top P).le
  let L := N.liftQL (P.range.mkQL.comp H.subtypeL)
    (fun x hx ↦ (Submodule.Quotient.mk_eq_zero _).mpr (hN hx))
  have hL (x : H) : L (N.mkQ x) = P.range.mkQ x.val := rfl
  have hdim := sLocalPW_trivial_moment_comparison (E := Θ(T, χ)) M hM P
    hPV.injective a ha hpv H hD L hL
  obtain ⟨hker, hcod, himg⟩ := hdim
  refine ⟨L, hL, hker, hcod, fun f ↦ ?_⟩
  refine (himg (q(T, χ) f)).trans ?_
  rw [hMk]

private theorem sLocalPW_trivial_comparison_at_stage (p : Vℚ)
    (hp : (sLocalPrimaryPlaces T p).Nonempty) (hPic : Subsingleton (CommRing.Pic ((T : Set V).integer F))) :
    let χ : PontryaginDual J₁(T) := 1
    let H := H₀(χ)
    ∃ L : SLocalPWOrbitalQuotient χ p H →L[ℂ] Qₚ(p, χ),
      (∀ x : H, L (classOf(χ, p, H) x) = (Rₚ(p, χ)).mkQ x.val) ∧
      Module.finrank ℂ L.ker = 1 ∧
      (∀ x : SLocalPWOrbitalQuotient χ p H, L x = 0 ↔
        ∀ i : Iₚ(p, χ), (i.val.1 ≠ 1 ∨ sLocalPWOrbitalOrder i ≠ (sLocalPrimaryPlaces T p).card) →
          sLocalPWOrbitalFourierJet H le_rfl i x = 0) ∧
      Module.finrank ℂ (Qₚ(p, χ) ⧸ L.range) = 1 ∧
      ∀ (i : Iₚ(p, χ)), i.val = (1, 0) → ∀ x : Θ(T, χ),
        (Rₚ(p, χ)).mkQ x ∈ L.range ↔ sLocalOrbitalFourierJet i x = 0 := by
  intro χ H
  have hexL := sLocalPW_trivial_comparison_moments p hp
  with_reducible refine hexL.elim fun L hL ↦ ?_
  obtain ⟨hL, hker, hcod, himg⟩ := hL
  refine ⟨L, hL, hker, fun z ↦ ?_, hcod, fun i hi x ↦ ?_⟩
  · obtain ⟨y, rfl⟩ := ((Rₚ₀(p, χ)).comap H.subtype).mkQ_surjective z
    change L (classOf(χ, p, H) y) = 0 ↔ _
    have hy := hL y
    change L (classOf(χ, p, H) y) = (Rₚ(p, χ)).mkQ y.val at hy
    exact (congrArg (fun z : Qₚ(p, χ) ↦ z = 0) hy).to_iff.trans
      ((Submodule.Quotient.mk_eq_zero (Rₚ(p, χ))).trans
        (sLocalPW_trivial_shifted_jets p hp hPic y))
  · have hq : Surjective (fun f : B(T) ↦ (q(T, χ) f : Θ(T, χ))) := Submodule.mkQ_surjective _
    have hex := hq x
    with_reducible refine hex.elim fun f hf ↦ ?_
    have h₁ := (congrArg (fun y : Θ(T, χ) ↦ (Rₚ(p, χ)).mkQ y ∈ L.range) hf).to_iff
    have h₂ := (congrArg (fun y : Θ(T, χ) ↦ sLocalOrbitalFourierJet i y = 0) hf).to_iff
    exact h₁.symm.trans ((himg f).trans ((sLocalPW_trivial_jet_zero_iff p i hi f).symm.trans h₂))

end

/-- Paper: Theorem 8.4.3.4(2), p. 483. On trivial compact type the kernel of the map
to the full quotient is the coordinate line of the highest shifted derivative at one.
Its image is the hyperplane cut out by the ordinary zeroth jet there. -/
theorem sLocalPWOrbital_trivial_comparison (_htriv : χ = 1) :
    ∃ L : SLocalPWOrbitalQuotient χ p (H₀(χ)) →L[ℂ] Qₚ(p, χ),
      (∀ x : H₀(χ), L (classOf(χ, p, H₀(χ)) x) = (Rₚ(p, χ)).mkQ x.val) ∧
      Module.finrank ℂ (LinearMap.ker L.toLinearMap) = 1 ∧
      (∀ x : SLocalPWOrbitalQuotient χ p (H₀(χ)), L x = 0 ↔
        ∀ i : Iₚ(p, χ), (i.val.1 ≠ 1 ∨ sLocalPWOrbitalOrder i ≠ (sLocalPrimaryPlaces T p).card) →
          sLocalPWOrbitalFourierJet (H₀(χ)) le_rfl i x = 0) ∧
      Module.finrank ℂ (Qₚ(p, χ) ⧸ LinearMap.range L.toLinearMap) = 1 ∧
      ∀ (i : Iₚ(p, χ)), i.val = (1, 0) → ∀ x : Θ(T, χ),
        (Rₚ(p, χ)).mkQ x ∈ LinearMap.range L.toLinearMap ↔ sLocalOrbitalFourierJet i x = 0 := by
  have hPicT : Subsingleton (CommRing.Pic ((T : Set V).integer F)) := by
    obtain ⟨_, _, _, h, _⟩ := picard_localization_exact F S T hST
    constructor
    intro x y
    obtain ⟨u, rfl⟩ := h x
    obtain ⟨v, rfl⟩ := h y
    exact congrArg _ (hPic.elim u v)
  rw [_htriv]
  exact sLocalPW_trivial_comparison_at_stage p hp hPicT

section

omit hT hdis hsat hPic hp hp₀ hχ

/-- The quotient of the top submodule identifies with the ambient quotient. -/
private theorem sLocalPW_compare_top_quotient {E : Type*} [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] (W R N : Submodule ℂ E)
    (hW : W = ⊤) (hN : N = R) :
    ∃ e : (W ⧸ N.comap W.subtype) ≃L[ℂ] (E ⧸ R), ∀ x : W,
      e ((N.comap W.subtype).mkQ x) = R.mkQ x.val := by
  subst W N
  let W : Submodule ℂ E := ⊤
  let k : W ≃L[ℂ] E :=
    { Submodule.topEquiv with
      continuous_toFun := continuous_subtype_val
      continuous_invFun := continuous_id.subtype_mk _ }
  let L := R.mkQL.comp k.toContinuousLinearMap
  have hL : IsQuotientMap L := R.isQuotientMap_mkQ.comp k.toHomeomorph.isQuotientMap
  have hker : L.ker = R.comap W.subtype := by
    ext x
    change R.mkQ x.val = 0 ↔ x.val ∈ R
    exact Submodule.Quotient.mk_eq_zero R
  obtain ⟨e, he⟩ := exists_quotient_equiv_of_kernel L hL _ hker
  exact ⟨e, fun x ↦ he x⟩

end

/-- Paper: Theorem 8.4.3.4(2), p. 483. On a nontrivial compact type the
comparison with the full primary quotient is an isomorphism induced by inclusion. -/
theorem sLocalPWOrbital_nontrivial_comparison (_hne : χ ≠ 1) :
    ∃ e : SLocalPWOrbitalQuotient χ p (H₀(χ)) ≃L[ℂ] Qₚ(p, χ),
      ∀ x : H₀(χ), e (classOf(χ, p, H₀(χ)) x) = (Rₚ(p, χ)).mkQ x.val := by
  have h := sLocalZeroMomentTheta_eq_top χ _hne
  have hR : Rₚ₀(p, χ) = Rₚ(p, χ) := by
    change (H₀(χ)).map (PVₚ(p, χ)) = (PVₚ(p, χ)).range
    rw [h, Submodule.map_top]
  exact sLocalPW_compare_top_quotient (H₀(χ)) (Rₚ(p, χ)) (Rₚ₀(p, χ)) h hR

section

omit hT hdis hsat hPic hp hp₀ hχ

local notation "pairJet(" c ", " n ", " f ")" =>
  iteratedDeriv n (fun z : ℂ ↦ sLocalIdelicZFunction (sAdeleSchwartzFourier f)
      (dualQuasiCharacter (m(T)) (isProperMap_sIdeleQuotientNorm F T).continuous (twistAt(c, z)))) 0

/-- Absolute convergence controlled by a continuous seminorm gives uniform
absolute tails on compact sets. -/
private theorem sLocalPW_absolute_tails_on_compact {E I : Type*} [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E]
    (P : I → E →ₗ[ℂ] E) (q q' : Seminorm ℂ E) (hq' : Continuous q')
    (h : ∀ x, Summable (fun i ↦ q (P i x)) ∧ (∑' i, q (P i x)) ≤ q' x)
    (B : Set E) (hB : IsCompact B) (ε : ℝ) (hε : 0 < ε) :
    ∃ A : Finset I, ∀ D : Finset I, Disjoint D A →
      ∀ x ∈ B, (∑ i ∈ D, q (P i x)) < ε := by
  classical
  choose A hA using fun y ↦ (h y).1.vanishing (Metric.ball_mem_nhds (0 : ℝ) (half_pos hε))
  let U (y : E) := {x : E | q' (x - y) < ε / 2}
  have hU (y : E) : IsOpen (U y) := isOpen_lt (hq'.comp (continuous_id.sub continuous_const)) continuous_const
  have hcov : B ⊆ ⋃ y, U y := fun x _ ↦ mem_iUnion.mpr ⟨x, by
    change q' (x - x) < ε / 2
    rw [sub_self, map_zero]
    exact half_pos hε⟩
  obtain ⟨C, hC⟩ := hB.elim_finite_subcover U hU hcov
  refine ⟨C.biUnion A, fun D hD x hx ↦ ?_⟩
  obtain ⟨y, hyC, hyx⟩ := mem_iUnion₂.mp (hC hx)
  have hd := hA y D (Finset.disjoint_of_subset_right (Finset.subset_biUnion_of_mem A hyC) hD)
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hd
  have hs : (∑ i ∈ D, q (P i (x - y))) ≤ q' (x - y) :=
    ((h (x - y)).1.sum_le_tsum D (fun i _ ↦ apply_nonneg _ _)).trans (h _).2
  have hle : (∑ i ∈ D, q (P i x)) ≤
      (∑ i ∈ D, q (P i (x - y))) + ∑ i ∈ D, q (P i y) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦ by
      have hn := map_add_le_add q (P i (x - y)) (P i y)
      rwa [← map_add, sub_add_cancel] at hn
  have hdy : (∑ i ∈ D, q (P i y)) < ε / 2 := (le_abs_self _).trans_lt hd
  have hxy : q' (x - y) < ε / 2 := hyx
  linarith

/-- The strong-dual basis of a nuclear Fréchet space is absolute once it is
known to be a Schauder basis. -/
private theorem sLocalPW_dual_basis_absolute {E : Type*} [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℂ E]
    (hF : IsFrechetTVS E) (hN : IsNuclearTVS E)
    (a : ℕ → StrongDual ℂ E) (v : ℕ → StrongDual ℂ (StrongDual ℂ E))
    (hb : IsSchauderBasis a v) : SchauderBasis.IsAbsolute a v := by
  let : T2Space E := hN.1
  let : PolynormableSpace ℂ E := hF.choose_spec.1
  let : TopologicalSpace.MetrizableSpace E := hF.choose_spec.2.1
  let : MontelSpace ℂ E := montelSpace_of_schwartz_frechet hF (isSchwartzTVS_of_isNuclearTVS hN)
  let : BarrelledSpace ℂ (StrongDual ℂ E) := barrelled_strongDual_of_montel
  have hND := (isNuclearTVS_strongDual_iff hF).mpr hN
  let X := StrongDual ℂ E
  have := hND.1
  have := hND.2.1
  let : ContinuousSMul ℂ X := PolynormableSpace.continuousSMul ℂ X
  let : UniformSpace X := IsTopologicalAddGroup.rightUniformSpace X
  have : IsUniformAddGroup X := isUniformAddGroup_of_addCommGroup
  have hconv (z : X) : Tendsto (fun k ↦ SchauderBasis.partialProjection a v k z) atTop (𝓝 z) := by
    have hsum := hb.2 z
    rw [HasSum, SummationFilter.conditional_filter_eq_map_range, tendsto_map'_iff] at hsum
    simpa only [Function.comp_def, ContinuousLinearMap.coe_coe, SchauderBasis.partialProjection,
      ← Nat.range_succ_eq_Iic, sum_apply, ContinuousLinearMap.smulRight_apply]
      using hsum.comp (tendsto_add_atTop_nat 1)
  exact SchauderBasis.isAbsolute_of_isNuclearTVS hND hb
    ((PolynormableSpace.banach_steinhaus (𝓕 := SchauderBasis.partialProjection a v)
      (fun z ↦ (hconv z).isVonNBounded_range ℂ)).equicontinuous 0)

/-- Grouping an absolutely convergent series along finite fibres keeps its sum.
The seminorm of each grouped term is bounded by the sum of the seminorms in
that fibre. -/
private theorem sLocalPW_group_series {E I J : Type*} [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [RegularSpace E]
    (c : I → J) [∀ j : J, Fintype {i // c i = j}]
    (v : I → E) (x : E) (hv : HasSum v x) :
    let block (j : J) := ∑ i : {i // c i = j}, v i.val
    HasSum block x ∧ ∀ q : Seminorm ℂ E, Summable (fun i ↦ q (v i)) →
      Summable (fun j ↦ q (block j)) := by
  intro block
  let e := Equiv.sigmaFiberEquiv c
  have h : HasSum (v ∘ e) x := e.hasSum_iff.mpr hv
  refine ⟨h.sigma (fun j ↦ hasSum_fintype _), fun q hq ↦ ?_⟩
  have hq' : HasSum ((fun i ↦ q (v i)) ∘ e) (∑' i, q (v i)) :=
    e.hasSum_iff.mpr hq.hasSum
  have hg : Summable (fun j : J ↦ ∑ i : {i // c i = j}, q (v i.val)) :=
    (hq'.sigma (fun j ↦ hasSum_fintype _)).summable
  refine Summable.of_nonneg_of_le (fun j ↦ apply_nonneg q (block j)) (fun j ↦ ?_) hg
  exact Finset.le_sum_of_subadditive q (map_zero q).le (map_add_le_add q) _ _

/-- Uniform absolute tails descend to finite-fibre grouping. -/
private theorem sLocalPW_group_tail {E I J : Type*} [AddCommGroup E] [Module ℂ E]
    (c : I → J) [∀ j : J, Fintype {i // c i = j}]
    (v : I → E → E) (B : Set E) (q : Seminorm ℂ E) (ε : ℝ)
    (h : ∃ A : Finset I, ∀ D : Finset I, Disjoint D A →
      ∀ x ∈ B, (∑ i ∈ D, q (v i x)) < ε) :
    ∃ A : Finset J, ∀ D : Finset J, Disjoint D A →
      ∀ x ∈ B, (∑ j ∈ D, q (∑ i : {i // c i = j}, v i.val x)) < ε := by
  classical
  obtain ⟨A, hA⟩ := h
  let e := Equiv.sigmaFiberEquiv c
  refine ⟨A.image c, fun D hD x hx ↦ ?_⟩
  let U := (D.sigma (fun j ↦ (Finset.univ : Finset {i // c i = j}))).map e.toEmbedding
  have hU : Disjoint U A := by
    refine Finset.disjoint_left.mpr fun i hi hiA ↦ ?_
    obtain ⟨⟨j, k⟩, hj, rfl⟩ := Finset.mem_map.mp hi
    have hjD := (Finset.mem_sigma.mp hj).1
    have hjA : j ∈ A.image c := k.property ▸ Finset.mem_image_of_mem c hiA
    exact Finset.disjoint_left.mp hD hjD hjA
  have hre : (∑ i ∈ U, q (v i x)) = ∑ j ∈ D, ∑ i : {i // c i = j}, q (v i.val x) := by
    simp only [U, Finset.sum_map, Finset.sum_sigma, Equiv.toEmbedding_apply]
    rfl
  refine lt_of_le_of_lt ?_ (hA U hU x hx)
  rw [hre]
  exact Finset.sum_le_sum fun j _ ↦ Finset.le_sum_of_subadditive q (map_zero q).le (map_add_le_add q) _ _

private theorem sLocalPW_group_absolute_basis {E I J : Type*} [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [RegularSpace E] [T2Space E] [ContinuousConstSMul ℂ E] [MontelSpace ℂ E]
    (c : I → J) [∀ j : J, Fintype {i // c i = j}]
    (P : I → E →ₗ[ℂ] E) (σ : ℕ ≃ I)
    (hs : ∀ x, HasSum (fun n ↦ P (σ n) x) x)
    (ha : ∀ q : Seminorm ℂ E, Continuous q → ∃ p : Seminorm ℂ E, Continuous p ∧
      ∀ x, Summable (fun n ↦ q (P (σ n) x)) ∧ (∑' n, q (P (σ n) x)) ≤ p x) :
    let block (j : J) (x : E) := ∑ i : {i // c i = j}, P i.val x
    (∀ x, HasSum (fun j ↦ block j x) x ∧
      ∀ q : Seminorm ℂ E, Continuous q → Summable (fun j ↦ q (block j x))) ∧
    (∀ (B : Set E), Bornology.IsVonNBounded ℂ B → ∀ q : Seminorm ℂ E, Continuous q →
      ∀ ε > (0 : ℝ), ∃ A : Finset J, ∀ D : Finset J, Disjoint D A →
        ∀ x ∈ B, (∑ j ∈ D, q (block j x)) < ε) := by
  intro block
  have hAbs (q : Seminorm ℂ E) (hq : Continuous q) :
      ∃ p : Seminorm ℂ E, Continuous p ∧
        ∀ x, Summable (fun i ↦ q (P i x)) ∧ (∑' i, q (P i x)) ≤ p x := by
    obtain ⟨p, hp, h⟩ := ha q hq
    refine ⟨p, hp, fun x ↦ ?_⟩
    have h' : HasSum (fun i ↦ q (P i x)) (∑' n, q (P (σ n) x)) :=
      σ.hasSum_iff.mp (h x).1.hasSum
    exact ⟨h'.summable, h'.tsum_eq.le.trans (h x).2⟩
  constructor
  · intro x
    have hsum : HasSum (fun i ↦ P i x) x := σ.hasSum_iff.mp (hs x)
    have H := sLocalPW_group_series c (fun i ↦ P i x) x hsum
    exact ⟨H.1, fun q hq ↦ H.2 q ((hAbs q hq).choose_spec.2 x).1⟩
  · intro B hB q hq ε hε
    obtain ⟨p, hp, h⟩ := hAbs q hq
    have hc : IsCompact (closure B) := MontelSpace.isCompact_of_isClosed_of_isVonNBounded ℂ isClosed_closure hB.closure
    obtain ⟨A, hA⟩ := sLocalPW_absolute_tails_on_compact P q p hp h (closure B) hc ε hε
    exact sLocalPW_group_tail c (fun i ↦ ⇑(P i)) B q ε
      ⟨A, fun D hD x hx ↦ hA D hD x (subset_closure hx)⟩

/-- Whole-fibre projections are invariant under a triangular change of coordinates
within each fibre with nonzero diagonal. -/
private theorem sLocalPW_block_projection_eq {E I J : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    (c : I → J) [∀ j : J, Fintype {i // c i = j}]
    (r : I → ℕ) (d a : I → StrongDual ℂ E) (u v : I → E)
    (hu : ∀ i j, d i (u j) = if i = j then 1 else 0)
    (hv : ∀ i j, a i (v j) = if i = j then 1 else 0)
    (hsep : ∀ x, (∀ i, d i x = 0) → x = 0)
    (hl : ∀ i x, (∀ k, c k = c i → r k < r i → d k x = 0) → (a i x = 0 ↔ d i x = 0)) :
    ∀ (j : J) (x : E),
      (∑ i : {i // c i = j}, a i.val x • v i.val) =
        ∑ i : {i // c i = j}, d i.val x • u i.val := by
  classical
  have hpolar_sep (x : E) (h : ∀ i, a i x = 0) : x = 0 := by
    apply hsep x
    have hz (n : ℕ) : ∀ i, r i = n → d i x = 0 := by
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro i hi
        apply (hl i x (fun k _ hk ↦ ih (r k) (hi ▸ hk) k rfl)).mp
        exact h i
    exact fun i ↦ hz (r i) i rfl
  have hproject (e : I → StrongDual ℂ E) (w : I → E)
      (he : ∀ i j, e i (w j) = if i = j then 1 else 0) (j : J) (x : E) (k : I) :
      e k (∑ i : {i // c i = j}, e i.val x • w i.val) =
        if c k = j then e k x else 0 := by
    rw [map_sum]
    simp only [map_smul, he, smul_eq_mul, mul_ite, mul_one, mul_zero]
    by_cases hk : c k = j
    · rw [ite_eq_left hk]
      let z : {i // c i = j} := ⟨k, hk⟩
      rw [Finset.sum_eq_single z, if_pos rfl]
      · intro i _ hiz
        rw [ite_eq_right (fun h ↦ hiz (Subtype.ext h.symm))]
      · exact fun hz ↦ (hz (Finset.mem_univ _)).elim
    · rw [ite_eq_right hk]
      apply Finset.sum_eq_zero
      intro i _
      have hki : k ≠ i.val := fun h ↦ hk ((congrArg c h).trans i.property)
      rw [ite_eq_right hki]
  intro j x
  let P := ∑ i : {i // c i = j}, d i.val x • u i.val
  let S := ∑ i : {i // c i = j}, a i.val x • v i.val
  have hP (k : I) : d k P = if c k = j then d k x else 0 := hproject d u hu j x k
  have hS (k : I) : a k S = if c k = j then a k x else 0 := hproject a v hv j x k
  apply sub_eq_zero.mp
  apply hpolar_sep
  intro i
  rw [map_sub, hS]
  by_cases hi : c i = j
  · rw [ite_eq_left hi]
    have hdi (k : I) (hk : c k = c i) : d k (x - P) = 0 := by
      rw [map_sub, hP, ite_eq_left (hk.trans hi), sub_self]
    have hz := (hl i (x - P) (fun k hk _ ↦ hdi k hk)).mpr (hdi i rfl)
    exact (map_sub (a i) x P).symm.trans hz
  · rw [ite_eq_right hi, zero_sub, neg_eq_zero]
    have hdi (k : I) (hk : c k = c i) : d k P = 0 := by
      rw [hP, ite_eq_right (fun hj ↦ hi (hk.symm.trans hj))]
    exact (hl i P (fun k hk _ ↦ hdi k hk)).mpr (hdi i rfl)

/-- The triangular coordinate change fixes each whole-pole projection and its
transpose. Absoluteness and uniform tails therefore pass to those projections. -/
private theorem sLocalPW_polar_group_basis {E I C : Type*} [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℂ E]
    (c₀ : I → C) (r : I → ℕ) (d a : I → StrongDual ℂ E) (u v : I → E) (σ : ℕ ≃ I)
    [∀ j : Set.range c₀, Finite {i : I // c₀ i = j.val}]
    (hF : IsFrechetTVS E) (hN : IsNuclearTVS.{0} E)
    (hb : IsSchauderBasis (u ∘ σ) (d ∘ σ)) (ha : SchauderBasis.IsAbsolute (u ∘ σ) (d ∘ σ))
    (hs : SchauderBasis.IsUnconditional (u ∘ σ) (d ∘ σ))
    (hb' : IsSchauderBasis (d ∘ σ) (fun n ↦ ContinuousLinearMap.applyₗ ℂ (RingHom.id ℂ) (u (σ n))))
    (hs' : SchauderBasis.IsUnconditional (d ∘ σ) (fun n ↦ ContinuousLinearMap.applyₗ ℂ (RingHom.id ℂ) (u (σ n))))
    (hv : ∀ i j, a i (v j) = if i = j then 1 else 0)
    (hl : ∀ i x, (∀ k, c₀ k = c₀ i → r k < r i → d k x = 0) → (a i x = 0 ↔ d i x = 0)) :
    let J := Set.range c₀
    let block (c : J) (x : E) := ∑ᶠ i : {i : I // c₀ i = c.val}, a i.val x • v i.val
    let dualBlock (c : J) (ℓ : StrongDual ℂ E) := ∑ᶠ i : {i : I // c₀ i = c.val}, ℓ (v i.val) • a i.val
    (∀ x : E, HasSum (fun c ↦ block c x) x ∧
      ∀ q : Seminorm ℂ E, Continuous q → Summable (fun c ↦ q (block c x))) ∧
    (∀ ℓ : StrongDual ℂ E, HasSum (fun c ↦ dualBlock c ℓ) ℓ ∧
      ∀ q : Seminorm ℂ (StrongDual ℂ E), Continuous q → Summable (fun c ↦ q (dualBlock c ℓ))) ∧
    (∀ (B : Set E), Bornology.IsVonNBounded ℂ B → ∀ q : Seminorm ℂ E, Continuous q →
      ∀ ε > (0 : ℝ), ∃ A : Finset J, ∀ D : Finset J, Disjoint D A →
        ∀ x ∈ B, (∑ c ∈ D, q (block c x)) < ε) ∧
    ∀ (B : Set (StrongDual ℂ E)), Bornology.IsVonNBounded ℂ B →
      ∀ q : Seminorm ℂ (StrongDual ℂ E), Continuous q →
        ∀ ε > (0 : ℝ), ∃ A : Finset J, ∀ D : Finset J, Disjoint D A →
          ∀ ℓ ∈ B, (∑ c ∈ D, q (dualBlock c ℓ)) < ε := by
  intro J block dualBlock
  classical
  let : T2Space E := hN.1
  let : PolynormableSpace ℂ E := hF.choose_spec.1
  let : TopologicalSpace.MetrizableSpace E := hF.choose_spec.2.1
  let : UniformSpace E := IsTopologicalAddGroup.rightUniformSpace E
  let : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
  let : CompleteSpace E := hF.choose_spec.2.2
  let : MontelSpace ℂ E := montelSpace_of_schwartz_frechet hF (isSchwartzTVS_of_isNuclearTVS hN)
  let : BarrelledSpace ℂ E := isFrechetTVS_barrelled hF
  let : MontelSpace ℂ (StrongDual ℂ E) := montelSpace_strongDual_of_precompact fun B hB ↦
    (MontelSpace.isCompact_of_isClosed_of_isVonNBounded ℂ isClosed_closure hB.closure).totallyBounded.subset subset_closure
  let ev (x : E) := ContinuousLinearMap.applyₗ ℂ (RingHom.id ℂ) x
  have ha' := sLocalPW_dual_basis_absolute hF hN (d ∘ σ) (fun n ↦ ev (u (σ n))) hb'
  have hu (i j : I) : d i (u j) = if i = j then 1 else 0 := by
    have h := hb.1 (σ.symm i) (σ.symm j)
    simpa only [Function.comp_apply, ContinuousLinearMap.coe_coe, σ.apply_symm_apply,
      EmbeddingLike.apply_eq_iff_eq] using h
  let c (i : I) : J := ⟨c₀ i, mem_range_self i⟩
  have hfiber (j : J) (i : I) : c i = j ↔ c₀ i = j.val := by
    change c i = j ↔ (c i).val = j.val
    exact ⟨congrArg Subtype.val, fun h ↦ Subtype.ext h⟩
  letI (j : J) : Fintype {i : I // c₀ i = j.val} := Fintype.ofFinite _
  let e (j : J) : {i : I // c₀ i = j.val} ≃ {i : I // c i = j} :=
    Equiv.subtypeEquivRight (fun i ↦ (hfiber j i).symm)
  letI (j : J) : Fintype {i : I // c i = j} := Fintype.ofEquiv _ (e j)
  have hSep (x : E) (hx : ∀ i, d i x = 0) : x = 0 := by
    have h := hb.2 x
    simp only [Function.comp_apply, ContinuousLinearMap.coe_coe, hx, zero_smul] at h
    exact h.unique (by simp)
  have hProj := sLocalPW_block_projection_eq c r d a u v hu hv hSep
    (fun i x hx ↦ hl i x (fun k he hk ↦ hx k (Subtype.ext he) hk))
  let R (i : I) : E →ₗ[ℂ] E := (d i).toLinearMap.smulRight (u i)
  let S (i : I) : StrongDual ℂ E →ₗ[ℂ] StrongDual ℂ E := (ev (u i)).toLinearMap.smulRight (d i)
  have hpr := sLocalPW_group_absolute_basis c R σ hs ha
  have hdu := sLocalPW_group_absolute_basis c S σ hs' ha'
  have hpBlock (j : J) (x : E) : block j x = ∑ i : {i : I // c i = j}, R i.val x := by
    change (∑ᶠ i : {i : I // c₀ i = j.val}, a i.val x • v i.val) = _
    rw [finsum_eq_sum_of_fintype]
    exact ((e j).sum_comp (fun i : {i : I // c i = j} ↦ a i.val x • v i.val)).trans (hProj j x)
  have hdBlock (j : J) (ℓ : StrongDual ℂ E) : dualBlock j ℓ =
      ∑ i : {i : I // c i = j}, S i.val ℓ := by
    apply ContinuousLinearMap.ext
    intro x
    change (∑ᶠ i : {i : I // c₀ i = j.val}, ℓ (v i.val) • a i.val) x = _
    rw [finsum_eq_sum_of_fintype, sum_apply, sum_apply]
    simp only [smul_apply, smul_eq_mul]
    have hRight : (∑ i : {i : I // c i = j}, (S i.val ℓ) x) =
        ∑ i : {i : I // c i = j}, ℓ (R i.val x) := by
      apply Finset.sum_congr rfl
      intro i _
      change ℓ (u i.val) * d i.val x = ℓ (d i.val x • u i.val)
      rw [map_smul, smul_eq_mul, mul_comm]
    rw [hRight]
    have h := congrArg ℓ (hpBlock j x)
    change ℓ (∑ᶠ i : {i : I // c₀ i = j.val}, a i.val x • v i.val) = _ at h
    rw [finsum_eq_sum_of_fintype, map_sum, map_sum] at h
    simpa only [map_smul, smul_eq_mul, mul_comm] using h
  simp_rw [hpBlock, hdBlock]
  exact ⟨hpr.1, hdu.1, hpr.2, hdu.2⟩

/-- The zeroth reflected jet on the trivial character is the value-at-zero moment,
up to a nonzero factor. -/
private theorem sLocalPW_trivial_test_zero_iff (p : Vℚ)
    (hp : (sLocalPrimaryPlaces (F := F) T p).Nonempty) (f : B(T)) :
    pairJet((1 : QuasiCharacter J(T)), 0, f) = 0 ↔ f (Multiplicative.ofAdd 0) = 0 := by
  obtain ⟨i, hi⟩ := (sLocalOrbitalIndex_one_iff (sLocalPrimaryPlaces_subset T p) 0).mpr
    (Finset.card_pos.mpr hp)
  have hj := (sLocalOrbitalFourierJet_mk i f).trans
    (congrArg (fun j : QuasiCharacter J(T) × ℕ ↦ pairJet(j.1, j.2, f)) hi)
  exact (congrArg (fun z : ℂ ↦ z = 0) hj.symm).to_iff.trans
    (sLocalPW_trivial_jet_zero_iff p i hi f)

/-- With all preceding reflected jets at the center zero, the polar coordinate
vanishes exactly when the reflected jet of the same order vanishes. -/
private theorem sLocalPW_polar_zero_iff_jet_of_lower_zero
    (χ : PontryaginDual J₁(T)) (p : Vℚ) (W : Submodule ℂ (Θ(T, χ))) (hW : W ≤ H₀(χ))
    (i : Iₚ(p, χ)) (x : SLocalPWOrbitalQuotient χ p W)
    (hx : ∀ j : Iₚ(p, χ), j.val.1 = i.val.1 → j.val.2 < i.val.2 →
      sLocalPWOrbitalFourierJet W hW j x = 0) :
    sLocalPWOrbitalPrincipalPart W hW i x = 0 ↔ sLocalPWOrbitalFourierJet W hW i x = 0 := by
  classical
  let N := (Rₚ₀(p, χ)).comap W.subtype
  obtain ⟨y, rfl⟩ := N.mkQ_surjective x
  obtain ⟨f, hf, hfy⟩ := Submodule.mem_map.mp (hW y.property)
  let c := i.val.1
  let n := sLocalPWOrbitalOrder i
  let m := sLocalRhoPoleOrder c
  let P := sLocalPrimaryPlaces T p
  let r := sLocalFinitePoleMultiplicity P c
  have hi : i.val.2 < r := i.property.2
  have hr : 0 < r := (Nat.zero_le _).trans_lt hi
  have hrm : r ≤ m := sLocalPrincipalValue_multiplicity_le P c
  have hn : n ≤ m := by
    refine (show n ≤ r from ?_).trans hrm
    change i.val.2 + (if c = 1 then 1 else 0) ≤ r
    split <;> omega
  have hm : 0 < m := hr.trans_le hrm
  have hpos (k : ℕ) (hk : k < n) : pairJet(c, k, f) = 0 := by
    by_cases hc : c = 1
    · have hn' : n = i.val.2 + 1 := by
        change i.val.2 + (if c = 1 then 1 else 0) = _
        rw [ite_eq_left hc]
      by_cases h₀ : k = 0
      · have hrc : r = P.card := by
          change sLocalFinitePoleMultiplicity P c = P.card
          rw [hc]
          exact sLocalFinitePoleMultiplicity_one P (sLocalPrimaryPlaces_subset T p)
        rw [hc, h₀]
        exact (sLocalPW_trivial_test_zero_iff p (Finset.card_pos.mp (hrc ▸ hr)) f).mpr
          ((mem_sAdelePolarSubspace f).mp hf).1
      · have hk' : k - 1 < i.val.2 := by omega
        let j : Iₚ(p, χ) := ⟨(c, k - 1), i.property.1, hk'.trans hi⟩
        have horder : sLocalPWOrbitalOrder j = k := by
          change k - 1 + (if c = 1 then 1 else 0) = k
          rw [ite_eq_left hc]
          omega
        have h := (sLocalPWOrbitalCoordinates_mk W hW j y f hf hfy).1
        rw [hx j rfl hk'] at h
        exact (congrArg (fun k ↦ pairJet(c, k, f)) horder).symm.trans h.symm
    · have hk' : k < i.val.2 := by
        change k < i.val.2 + (if c = 1 then 1 else 0) at hk
        rwa [ite_eq_right hc, add_zero] at hk
      let j : Iₚ(p, χ) := ⟨(c, k), i.property.1, hk'.trans hi⟩
      have horder : sLocalPWOrbitalOrder j = k := by
        change k + (if c = 1 then 1 else 0) = k
        rw [ite_eq_right hc, add_zero]
      have h := (sLocalPWOrbitalCoordinates_mk W hW j y f hf hfy).1
      rw [hx j rfl hk'] at h
      exact (congrArg (fun k ↦ pairJet(c, k, f)) horder).symm.trans h.symm
  let C (l : ℕ) := complexResidue (fun z : ℂ ↦ sLocalRhoFactor (twistAt(c, z)) *
    z ^ ((m : ℤ) - (l : ℤ) - 1)) 0
  have hC : C 0 ≠ 0 := by
    intro hz
    apply sLocalPrincipalPartCoeff_leading_ne_zero c hm
    apply ContinuousLinearMap.ext
    intro g
    change sLocalPrincipalPartCoeff c m g = (0 : ℂ)
    have h := sLocalPrincipalPartCoeff_lower_formula c g m hm le_rfl
    change sLocalPrincipalPartCoeff c m g =
      ∑ l ∈ Finset.range (m - m + 1), C l *
        (pairJet(c, m - m - l, g) / ((m - m - l).factorial : ℂ)) at h
    simpa only [Nat.sub_self, Nat.zero_add, Finset.sum_range_one, hz, zero_mul] using h
  have hCoeff : sLocalPrincipalPartCoeff c (m - n) f =
      C 0 * (pairJet(c, n, f) / (n.factorial : ℂ)) := by
    have h := sLocalPrincipalPartCoeff_lower_formula c f (m - n) hm (Nat.sub_le _ _)
    dsimp only at h
    rw [show sLocalRhoPoleOrder c - (m - n) = n by change m - (m - n) = n; omega] at h
    change sLocalPrincipalPartCoeff c (m - n) f = ∑ l ∈ Finset.range (n + 1),
      C l * (pairJet(c, n - l, f) / ((n - l).factorial : ℂ)) at h
    rw [h, Finset.sum_range_succ', Nat.sub_zero, Finset.sum_eq_zero, zero_add]
    intro l hl
    rw [hpos _ (by have := Finset.mem_range.mp hl; omega), zero_div, mul_zero]
  have he := sLocalPWOrbitalCoordinates_mk W hW i y f hf hfy
  rw [he.1, he.2]
  have hcast : (-(m - n : ℕ) : ℤ) = -(m : ℤ) + n := by rw [Nat.cast_sub hn]; ring
  rw [← hcast]
  change sLocalPrincipalPartCoeff c (m - n) f = 0 ↔ pairJet(c, n, f) = 0
  rw [hCoeff, mul_eq_zero, or_iff_right hC, div_eq_zero_iff, or_iff_left]
  exact Nat.cast_ne_zero.mpr n.factorial_ne_zero

private theorem sLocalPW_level_nuclearFrechet (hST : S ⊆ T) (K : Set (SAdeleRing F S))
    (p : Vℚ) (χ : PontryaginDual J₁(T)) :
    let U := level(hST, K, Z₀(T), χ)
    let E := SLocalPWOrbitalQuotient χ p U
    IsFrechetTVS E ∧ IsNuclearTVS.{0} E := by
  intro U E
  let N := (Rₚ₀(p, χ)).comap U.subtype
  have hU : IsClosed (U : Set (Θ(T, χ))) := Submodule.isClosed_topologicalClosure _
  have hClosed := sLocalHomogeneousThetaPrincipalValue_isClosedEmbedding (sLocalPrimaryPlaces_subset T p) χ
  have hR : IsClosed (Rₚ₀(p, χ) : Set (Θ(T, χ))) := hClosed.isClosedMap _ (sLocalPW_zeroMoment_isClosed χ)
  have hFU := isFrechetTVS_of_closedEmbedding U.subtypeL (U.isClosedEmbedding_subtypeL hU)
    (sLocalHomogeneousThetaSpace_frechet χ)
  have hF : IsFrechetTVS E := isFrechetTVS_quotient hFU N (hR.preimage continuous_subtype_val)
  let : TopologicalSpace.MetrizableSpace (U ⧸ N) := hF.choose_spec.2.1
  exact ⟨hF, isNuclearTVS_quotient (isNuclearTVS_submodule (sLocalHomogeneousThetaSpace_nuclear χ) U) N⟩

private theorem sLocalPW_orbital_finite_center (p : Vℚ) (χ : PontryaginDual J₁(T))
    (c : QuasiCharacter J(T)) : Finite {i : Iₚ(p, χ) // i.val.1 = c} := by
  let r := sLocalFinitePoleMultiplicity (sLocalPrimaryPlaces T p) c
  let toFin (i : {i : Iₚ(p, χ) // i.val.1 = c}) : Fin r :=
    ⟨i.val.val.2, lt_of_lt_of_eq i.val.property.2
      (congrArg (sLocalFinitePoleMultiplicity (sLocalPrimaryPlaces T p)) i.property)⟩
  refine Finite.of_injective toFin fun x y h ↦ ?_
  exact Subtype.ext (Subtype.ext (Prod.ext (x.property.trans y.property.symm) (congrArg Fin.val h)))

end

section

omit hT hdis hsat hPic hp hp₀ hχ

/-- In the chart trivial on the chosen norm section, the exponent of a finite
pole is its section height, and is purely imaginary. -/
private theorem sLocalPW_orbital_height_chart (χ : PontryaginDual J₁(T)) (p : Vℚ) :
    ∃ η : PontryaginDual J(T), ∀ i : Iₚ(p, χ), ∃ y : ℝ,
      i.val.1 = unitaryChart(η) ((y : ℂ) * Complex.I) ∧
      height(i.val.1) = (y : ℂ) * Complex.I := by
  let τ := (sIdeleQuotientNorm_exists_section F T).choose
  have hτ := (sIdeleQuotientNorm_exists_section F T).choose_spec
  obtain ⟨η, ⟨hη, hητ⟩, _⟩ := existsUnique_sLocalNormSectionCharacter τ hτ χ
  refine ⟨η, fun i ↦ ?_⟩
  let c := i.val.1
  let a := height(c)
  have ha := (existsUnique_complexPower (c.comp τ)).exists.choose_spec
  have he : c = unitaryChart(η) a := by
    ext1 g
    let r := m(T) g
    let k : J₁(T) := ⟨g / τ r, by change m(T) (g / τ r) = 1; rw [map_div, hτ]; exact div_self' _⟩
    have hk := DFunLike.congr_fun i.property.1 k
    have hηk := DFunLike.congr_fun hη k
    have hsplit : k.val * τ r = g := div_mul_cancel _ _
    have hcg := (congrArg c hsplit.symm).trans (map_mul c _ _)
    have heg := (congrArg η hsplit.symm).trans (map_mul η _ _)
    change c g = (η g : ℂ) * ((r.val : ℝ) : ℂ) ^ a
    change c k.val = (χ k : ℂ) at hk
    change η k.val = χ k at hηk
    rw [hcg, heg, hητ, mul_one, hηk, hk]
    exact congrArg ((χ k : ℂ) * ·) (ha r)
  obtain ⟨v, hv⟩ := Finset.card_pos.mp ((Nat.zero_le _).trans_lt i.property.2)
  let u := sLocalOrbitalUniformizer v
  have hu := sLocalOrbitalUniformizer_norm v
  obtain ⟨t, ht⟩ := (existsUnique_sLocalOrbitalPhase η v u hu).exists
  obtain ⟨n, hn⟩ := (existsUnique_sLocalOrbitalLatticeIndex η v u hu t ht c ⟨a, he⟩
    (Finset.mem_filter.mp hv).1).exists
  let y : ℝ := n * (2 * Real.pi / Real.log (v.val.asIdeal.absNorm : ℝ)) - t
  refine ⟨y, hn, (existsUnique_complexPower (c.comp τ)).unique ha ?_⟩
  intro r
  change c (τ r) = _
  rw [hn]
  change (η (τ r) : ℂ) * (((m(T) (τ r)).val : ℝ) : ℂ) ^ ((y : ℂ) * Complex.I) = _
  rw [hητ, hτ, Circle.coe_one, one_mul]

/-- Rapid strip estimates at real part one, uniformly up to a fixed derivative order. -/
private theorem sLocalPW_reflected_jet_bound (f : B(T)) (η : PontryaginDual J(T)) (M N : ℕ) :
    ∃ C > (0 : ℝ), ∀ k ≤ M, ∀ y : ℝ,
      (1 + |y|) ^ N * ‖iteratedDeriv k (fun z : ℂ ↦ sLocalIdelicZFunction (sAdeleSchwartzFourier f)
        (dualQuasiCharacter (m(T)) (isProperMap_sIdeleQuotientNorm F T).continuous
          (twistAt(unitaryChart(η) ((y : ℂ) * Complex.I), z)))) 0‖ ≤ C := by
  let Z (s : ℂ) := sLocalIdelicZFunction (sAdeleSchwartzFourier f) (unitaryChart(η⁻¹) s)
  have hb (k : Fin (M+1)) := (sLocalIdelicZFunction_schwartzOnStrip
    (sAdeleSchwartzFourier f) η⁻¹ (1/2) (3/2) (by norm_num) (by norm_num) k.val).verticalTrace_deriv_bound
      (c := 1) (d := 1) (by norm_num) le_rfl (by norm_num) N 0
  choose C hC using hb
  refine ⟨1 + ∑ k, |C k|, by positivity, fun k hk y ↦ ?_⟩
  let j : Fin (M+1) := ⟨k, by omega⟩
  have hh := hC j 1 ⟨le_rfl, le_rfl⟩ (-y)
  simp only [iteratedDeriv_zero, Complex.ofReal_one, Complex.ofReal_neg, neg_mul, abs_neg,
    ← sub_eq_add_neg] at hh
  have hfun (z : ℂ) : sLocalIdelicZFunction (sAdeleSchwartzFourier f)
      (dualQuasiCharacter (m(T)) (isProperMap_sIdeleQuotientNorm F T).continuous
        (twistAt(unitaryChart(η) ((y : ℂ) * Complex.I), z))) =
      Z ((1 - (y : ℂ) * Complex.I) - z) := by
    dsimp only [Z]
    simp only [normTwist_normTwist, sLocal_dual_normTwist]
    congr 2
    ring
  simp only [funext hfun, iteratedDeriv_comp_const_sub, sub_zero, norm_smul, norm_pow,
    norm_neg, norm_one, one_pow, one_mul]
  exact hh.trans ((le_abs_self (C j)).trans ((Finset.single_le_sum (f := fun i ↦ |C i|)
    (fun i _ ↦ abs_nonneg _) (Finset.mem_univ j)).trans (by linarith)))

private theorem sLocalPW_fourier_decay_of_mem_zeroMoment
    (χ : PontryaginDual J₁(T)) (p : Vℚ) (U : Submodule ℂ (Θ(T, χ))) (hU : U ≤ H₀(χ))
    (x : SLocalPWOrbitalQuotient χ p U) (N : ℕ) :
    ∃ C > (0 : ℝ), ∀ i : Iₚ(p, χ),
      ‖sLocalPWOrbitalFourierJet U hU i x‖ ≤ C / (1 + ‖height(i.val.1)‖) ^ N := by
  classical
  let D := (Rₚ₀(p, χ)).comap U.subtype
  have hx := D.mkQ_surjective x
  let w := hx.choose
  have hw : classOf(χ, p, U) w = x := hx.choose_spec
  obtain ⟨f, hf, hfw⟩ := Submodule.mem_map.mp (hU w.property)
  obtain ⟨η, hη⟩ := sLocalPW_orbital_height_chart χ p
  obtain ⟨C, hC, hbnd⟩ := sLocalPW_reflected_jet_bound f η (Fintype.card T) N
  refine ⟨C, hC, fun i ↦ ?_⟩
  obtain ⟨y, hy, ha⟩ := hη i
  have hd := (sLocalPWOrbitalCoordinates_mk U hU i w f hf hfw).1
  have hr : sLocalFinitePoleMultiplicity (sLocalPrimaryPlaces T p) i.val.1 ≤ Fintype.card T :=
    Finset.card_le_univ _
  have hi : i.val.2 < sLocalFinitePoleMultiplicity (sLocalPrimaryPlaces T p) i.val.1 := i.property.2
  have hk : sLocalPWOrbitalOrder i ≤ Fintype.card T := by
    unfold sLocalPWOrbitalOrder
    split <;> omega
  let Z (c : QuasiCharacter J(T)) := iteratedDeriv (sLocalPWOrbitalOrder i) (fun z : ℂ ↦
    sLocalIdelicZFunction (sAdeleSchwartzFourier f) (dualQuasiCharacter (m(T))
      (isProperMap_sIdeleQuotientNorm F T).continuous (twistAt(c, z)))) 0
  have he : sLocalPWOrbitalFourierJet U hU i x = Z (unitaryChart(η) ((y : ℂ) * Complex.I)) :=
    (congrArg (sLocalPWOrbitalFourierJet U hU i) hw.symm).trans (hd.trans (congrArg Z hy))
  have hh : ‖height(i.val.1)‖ = |y| := by
    rw [ha, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  rw [he, hh, le_div_iff₀ (by positivity), mul_comm]
  exact hbnd _ hk y

/-- A divided exponential vanishes at every nonzero point of the central lattice.
The additional factors put zeros on the other cosets while keeping the value at zero
nonzero. All these factors are bounded on closed vertical strips. -/
private theorem sLocalPW_interpolation_zeros
    (U : Finset ℝ) (h : ℝ) (hh : 0 < h) :
    ∃ B : ℂ → ℂ, Differentiable ℂ B ∧ B 0 ≠ 0 ∧
      (∀ A C : ℝ, ∃ M, ∀ z : ℂ, z.re ∈ Icc A C → ‖B z‖ ≤ M) ∧
      ∀ u ∈ U, ∀ n : ℤ, u + n * h ≠ 0 → B (((u + n * h : ℝ) : ℂ) * Complex.I) = 0 := by
  classical
  let rate := 2 * Real.pi / h
  let E (z : ℂ) := Complex.exp ((rate : ℂ) * z)
  let X := (U.image (fun u : ℝ ↦ E ((u : ℂ) * Complex.I))).erase 1
  let P (z : ℂ) := ∏ x ∈ X, (E z - x)
  let A := dslope E 0
  have hrate : 0 < rate := div_pos (by positivity) hh
  have hE : Differentiable ℂ E := by dsimp [E]; fun_prop
  have he0 : E 0 = 1 := by simp [E]
  have ha : Differentiable ℂ A := fun z ↦ ((hE.analyticAt z).dslope 0).differentiableAt
  have hP : Differentiable ℂ P := Differentiable.fun_finsetProd fun x _ ↦ hE.sub_const x
  have hd : deriv E 0 = rate := by
    simpa [E] using (((hasDerivAt_id (0 : ℂ)).const_mul (rate : ℂ)).cexp).deriv
  refine ⟨fun z ↦ A z * P z, ha.mul hP, mul_ne_zero ?_ ?_, ?_, ?_⟩
  · simpa only [A, dslope_same, hd, ne_eq, Complex.ofReal_eq_zero] using hrate.ne'
  · exact Finset.prod_ne_zero_iff.mpr fun x hx ↦ sub_ne_zero.mpr (he0 ▸ (Finset.ne_of_mem_erase hx).symm)
  · intro l r
    let c := Real.exp (rate * r)
    have hB (z : ℂ) (hz : z.re ∈ Icc l r) : ‖E z‖ ≤ c := by
      simpa [E, c, Complex.norm_exp, Complex.mul_re] using
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hz.2 hrate.le)
    obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : ℂ) 1).bddAbove_image ha.continuous.norm.continuousOn
    refine ⟨(max K (c + 1)) * ∏ x ∈ X, (c + ‖x‖), fun z hz ↦ ?_⟩
    rw [norm_mul]
    apply mul_le_mul _ _ (norm_nonneg _) (by positivity : 0 ≤ max K (c + 1))
    · by_cases hball : z ∈ Metric.closedBall (0 : ℂ) 1
      · exact (hK ⟨z, hball, rfl⟩).trans (le_max_left ..)
      · have hnorm : 1 < ‖z‖ := by simpa [Metric.mem_closedBall] using hball
        have hn : z ≠ 0 := by rintro rfl; norm_num at hnorm
        rw [show A z = (E z - 1) / z by simp [A, dslope_of_ne _ hn, slope_def_field, he0], norm_div]
        exact ((div_le_self (norm_nonneg _) hnorm.le).trans
          ((norm_sub_le ..).trans (by simpa using add_le_add_right (hB z hz) 1))).trans (le_max_right ..)
    · change ‖∏ x ∈ X, (E z - x)‖ ≤ _
      rw [norm_prod]
      exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun x _ ↦
        (norm_sub_le ..).trans (add_le_add_left (hB z hz) _)
  · intro u hu n hn
    let z : ℂ := ((u + n * h : ℝ) : ℂ) * Complex.I
    have hz : z ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hn) Complex.I_ne_zero
    have phase : E z = E ((u : ℂ) * Complex.I) := by
      have e : (rate : ℂ) * z = (rate : ℂ) * (u * Complex.I) + (n : ℂ) * (2 * Real.pi * Complex.I) := by
        dsimp [rate, z]
        push_cast
        field_simp [hh.ne']
      simp [E, e, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I]
    by_cases hone : E z = 1
    · have hzero : A z = 0 := by simp [A, dslope_of_ne _ hz, slope_def_field, hone, he0]
      exact mul_eq_zero_of_left hzero _
    · have hx : E z ∈ X := Finset.mem_erase.mpr ⟨hone, phase ▸ Finset.mem_image_of_mem _ hu⟩
      exact mul_eq_zero_of_right _ (Finset.prod_eq_zero hx (sub_self _))

/-- Multiply a vanishing factor by a Gaussian and correct its jet at zero with the
Taylor polynomial of its local reciprocal. The resulting cardinal function is Schwartz
on every vertical strip and keeps all prescribed zeros with multiplicity D. -/
private theorem sLocalPW_interpolation_cardinal
    (B : ℂ → ℂ) (hB : Differentiable ℂ B) (h0 : B 0 ≠ 0)
    (hb : ∀ A C : ℝ, ∃ M, ∀ z : ℂ, z.re ∈ Icc A C → ‖B z‖ ≤ M)
    (D : ℕ) (k : Fin D) :
    ∃ K : SchwartzBergman univ,
      (∀ l < D, iteratedDeriv l K.val 0 = if l = k.val then 1 else 0) ∧
      ∀ w : ℂ, B w = 0 → ∀ l < D, iteratedDeriv l K.val w = 0 := by
  classical
  let g (z : ℂ) := Complex.exp (z ^ 2)
  let W (z : ℂ) := g z * (B z) ^ D
  let p (z : ℂ) := z ^ k.val / (k.val.factorial : ℂ)
  let f := p / W
  have hg : Differentiable ℂ g := by dsimp [g]; fun_prop
  have hW : Differentiable ℂ W := hg.mul (hB.pow D)
  have hp : Differentiable ℂ p := (differentiable_id.pow _).div_const _
  have hW0 : W 0 ≠ 0 := mul_ne_zero (Complex.exp_ne_zero _) (pow_ne_zero _ h0)
  have hf : AnalyticAt ℂ f 0 := (hp.analyticAt 0).div (hW.analyticAt 0) hW0
  -- The first D Taylor coefficients give P * W the same jet as the normalized monomial.
  let P (z : ℂ) := ∑ i ∈ Finset.range D, (z ^ i / i.factorial) • iteratedDeriv i f 0
  have hP : Differentiable ℂ P := Differentiable.fun_sum fun i _ ↦
    ((differentiable_id.pow i).div_const _).smul_const _
  let K (z : ℂ) := P z * W z
  have hK : Differentiable ℂ K := hP.mul hW
  have hG : g ∈ schwartzBergmanSubmodule univ := by
    simpa [g] using gaussian_mem_schwartzBergmanSubmodule univ isOpen_univ
  have hpow (i : ℕ) : (fun z : ℂ ↦ z ^ i * W z) ∈ schwartzBergmanSubmodule univ := by
    refine ⟨by simp, ((differentiable_id.pow i).mul hW).differentiableOn, fun A C hAC hI n ↦ ?_⟩
    obtain ⟨M, hM⟩ := hG.2.2 A C hAC hI (n + i)
    obtain ⟨L, hL⟩ := hb A C
    refine ⟨max M 0 * (max L 0) ^ D, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    change ‖z ^ n * (z ^ i * (g z * (B z) ^ D))‖ ≤ _
    rw [show z ^ n * (z ^ i * (g z * (B z) ^ D)) = (z ^ (n + i) * g z) * (B z) ^ D by rw [pow_add]; ring,
      norm_mul, norm_pow]
    exact mul_le_mul ((hM ⟨z, hz, rfl⟩).trans (le_max_left ..))
      (pow_le_pow_left₀ (norm_nonneg _) ((hL z hz).trans (le_max_left ..)) _) (by positivity) (le_max_right ..)
  have hmem : K ∈ schwartzBergmanSubmodule univ := by
    let c (i : ℕ) := iteratedDeriv i f 0 / (i.factorial : ℂ)
    have he : K = ∑ i ∈ Finset.range D, c i • (fun z : ℂ ↦ z ^ i * W z) := by
      funext z
      simp only [K, P, Finset.sum_mul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by dsimp [c]; ring
    exact he ▸ Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (hpow i)
  refine ⟨⟨K, hmem⟩, ?_, ?_⟩
  · obtain ⟨R, hR, ht⟩ := hf.exists_eventuallyEq_sum_add_pow_mul D
    have hsub : AnalyticAt ℂ (p - K) 0 := (hp.analyticAt 0).sub (hK.analyticAt 0)
    have hord := (natCast_le_analyticOrderAt hsub (n := D)).mpr (by
      refine ⟨fun z ↦ R z * W z, hR.mul (hW.analyticAt 0), ?_⟩
      filter_upwards [ht, (hW.continuous.continuousAt.eventually_ne hW0)] with z hz hne
      change p z / W z = P z + z ^ D • R z at hz
      have he := (div_eq_iff hne).mp hz
      change p z - P z * W z = (z - 0) ^ D • (R z * W z)
      rw [he]
      simp only [sub_zero, smul_eq_mul]
      ring)
    intro l hl
    have he := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hsub).mp hord l hl
    rw [iteratedDeriv_sub (hp.analyticAt _).contDiffAt (hK.analyticAt _).contDiffAt, sub_eq_zero] at he
    change iteratedDeriv l K 0 = _
    rw [← he]
    simp only [p, iteratedDeriv_div_const, iteratedDeriv_fun_pow_zero]
    split <;> simp [Nat.factorial_ne_zero]
  · intro w hw l hl
    have ha := hK.analyticAt w
    apply (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero ha).mp _ l hl
    apply (natCast_le_analyticOrderAt ha).mpr
    refine ⟨fun z ↦ P z * g z * (dslope B w z) ^ D,
      ((hP.analyticAt w).mul (hg.analyticAt w)).mul (((hB.analyticAt w).dslope w).pow D), ?_⟩
    filter_upwards with z
    have hz : B z = (z - w) * dslope B w z := by simpa [hw] using (sub_smul_dslope B w z).symm
    simp only [K, W, hz, mul_pow, smul_eq_mul]
    ring

/-- A Schwartz function on a vertical strip absorbs arbitrary powers of one plus
the norm, including at points near the origin. -/
private theorem sLocalPW_interpolation_strip (K : SchwartzBergman univ)
    (A C : ℝ) (hAC : A ≤ C) (N : ℕ) :
    ∃ M ≥ (0 : ℝ), ∀ w : ℂ, w.re ∈ Icc A C → (1 + ‖w‖) ^ N * ‖K.val w‖ ≤ M := by
  obtain ⟨M₀, h₀⟩ := K.property.2.2 A C hAC (subset_univ _) 0
  obtain ⟨M, hM⟩ := K.property.2.2 A C hAC (subset_univ _) N
  refine ⟨2 ^ N * max 0 (max M₀ M), by positivity, fun w hw ↦ ?_⟩
  by_cases hs : ‖w‖ ≤ 1
  · have h := h₀ ⟨w, hw, rfl⟩
    simp only [pow_zero, one_mul] at h
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) _)
      ((h.trans (le_max_left ..)).trans (le_max_right ..)) (norm_nonneg _) (by positivity)
  · have h := hM ⟨w, hw, rfl⟩
    change ‖w ^ N * K.val w‖ ≤ M at h
    rw [norm_mul, norm_pow] at h
    calc
      _ ≤ (2 * ‖w‖) ^ N * ‖K.val w‖ := by gcongr; linarith
      _ = 2 ^ N * (‖w‖ ^ N * ‖K.val w‖) := by rw [mul_pow, mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left ((h.trans (le_max_right ..)).trans (le_max_right ..)) (by positivity)

/-- Rapidly weighted imaginary translates of a Schwartz–Bergman function converge
on every vertical strip, with all derivatives. Reflection gives the dual Mellin chart. -/
private theorem sLocalPW_interpolation_series (K : SchwartzBergman univ)
    (a : RapidDecaySequence 1) (b v : ℝ) :
    let center (n : ℤ) : ℂ := ((b + n * v : ℝ) : ℂ) * Complex.I
    ∃ H : SchwartzBergman univ, ∀ (l : ℕ) (z : ℂ),
      HasSum (fun n : ℤ ↦ a (fun _ ↦ n) * iteratedDeriv l K.val (z - center n))
        (iteratedDeriv l (fun s : ℂ ↦ H.val (1 - s)) z) := by
  classical
  intro center
  let u (n : ℤ) := a (fun _ ↦ n)
  have hsum (N : ℕ) : Summable (fun n : ℤ ↦ (1 + |(n : ℝ)|) ^ N * ‖u n‖) := by
    apply Equiv.intEquivNat.symm.summable_iff.mp
    convert (rapidSequence_mem_iff a.val).mp a.property N using 2 with n
    rfl
  let term (n : ℤ) (z : ℂ) := u n * K.val (z - center n)
  let F (z : ℂ) := ∑' n, term n z
  have hK : Differentiable ℂ K.val := differentiableOn_univ.mp (by simpa using K.property.2.1)
  have hd (n : ℤ) : Differentiable ℂ (term n) :=
    ((hK.comp (differentiable_id.sub_const _)).const_mul _)
  have hRe (z : ℂ) (n : ℤ) : (z - center n).re = z.re := by simp [center]
  have hloc : TendstoLocallyUniformlyOn (fun s : Finset ℤ ↦ fun z ↦ ∑ n ∈ s, term n z)
      F atTop univ := by
    apply tendstoLocallyUniformlyOn_of_forall_exists_nhds
    intro z _
    let strip := Complex.re ⁻¹' Ioo (z.re - 1) (z.re + 1)
    refine ⟨strip, ?_, ?_⟩
    · rw [nhdsWithin_univ]
      exact (isOpen_Ioo.preimage Complex.continuous_re).mem_nhds ⟨by linarith, by linarith⟩
    obtain ⟨M, _, hM⟩ := sLocalPW_interpolation_strip K
      (z.re - 1) (z.re + 1) (by linarith) 0
    have hu : Summable (fun n ↦ ‖u n‖ * M) :=
      (by simpa using hsum 0 : Summable fun n ↦ ‖u n‖).mul_right _
    apply tendstoUniformlyOn_tsum hu
    intro n w hw
    rw [show ‖term n w‖ = _ from norm_mul _ _]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    simpa using hM (w - center n) (hRe w n ▸ Ioo_subset_Icc_self hw)
  let finiteSum (s : Finset ℤ) (z : ℂ) := ∑ n ∈ s, term n z
  have hfiniteSum (s : Finset ℤ) : Differentiable ℂ (finiteSum s) := Differentiable.fun_sum fun n _ ↦ hd n
  have hF : Differentiable ℂ F := differentiableOn_univ.mp
    (hloc.differentiableOn (.of_forall fun s ↦ (hfiniteSum s).differentiableOn) isOpen_univ)
  have hmem : (fun z : ℂ ↦ F (1 - z)) ∈ schwartzBergmanSubmodule univ := by
    refine ⟨by simp, (hF.comp (differentiable_id.const_sub 1)).differentiableOn, fun A C hAC _ N ↦ ?_⟩
    obtain ⟨M, hM, hbound⟩ := sLocalPW_interpolation_strip K
      (1 - C) (1 - A) (by linarith) N
    let c := 2 + |b| + |v|
    let major (n : ℤ) := ((1 + |(n : ℝ)|) ^ N * ‖u n‖) * (c ^ N * M)
    have hs : Summable major := (hsum N).mul_right _
    refine ⟨∑' n, major n, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    change ‖z ^ N * ∑' n, term n (1 - z)‖ ≤ _
    have hbnd (n : ℤ) : ‖z ^ N * term n (1 - z)‖ ≤ major n := by
      let w := (1 - z) - center n
      have hw : w.re ∈ Icc (1 - C) (1 - A) := by
        simpa [w, hRe] using (show 1 - z.re ∈ Icc (1 - C) (1 - A) from ⟨by linarith [hz.2], by linarith [hz.1]⟩)
      have hc : ‖center n‖ ≤ |b| + |(n : ℝ)| * |v| := by
        simpa only [center, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
          Real.norm_eq_abs, abs_mul] using abs_add_le b ((n : ℝ) * v)
      have hcost : ‖z‖ ≤ (1 + ‖w‖) * (c * (1 + |(n : ℝ)|)) := by
        have h₁ := norm_sub_le (1 : ℂ) (w + center n)
        have h₂ := norm_add_le w (center n)
        rw [show 1 - (w + center n) = z by dsimp [w]; ring, norm_one] at h₁
        have h₃ : 1 + |b| + |(n : ℝ)| * |v| ≤ c * (1 + |(n : ℝ)|) := by
          dsimp [c]; nlinarith only [abs_nonneg b, abs_nonneg v, abs_nonneg (n : ℝ),
            mul_nonneg (abs_nonneg b) (abs_nonneg (n : ℝ))]
        have h₄ : 1 ≤ c * (1 + |(n : ℝ)|) := one_le_mul_of_one_le_of_one_le
          (by dsimp [c]; linarith [abs_nonneg b, abs_nonneg v]) (by linarith [abs_nonneg (n : ℝ)])
        nlinarith only [h₁, h₂, hc, h₃, mul_le_mul_of_nonneg_left h₄ (norm_nonneg w)]
      have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg z) hcost N)
        (mul_nonneg (norm_nonneg (u n)) (norm_nonneg (K.val w)))
      simp only [mul_pow] at h
      change ‖z ^ N * (u n * K.val w)‖ ≤ _
      rw [norm_mul, norm_pow, norm_mul]
      apply h.trans
      calc
        _ = ((1 + |(n : ℝ)|) ^ N * ‖u n‖) * (c ^ N * ((1 + ‖w‖) ^ N * ‖K.val w‖)) := by ring
        _ ≤ _ := by dsimp [major]; gcongr; exact hbound w hw
    have hnorm := hs.of_nonneg_of_le (fun n ↦ norm_nonneg _) hbnd
    have hpt : HasSum (fun n ↦ term n (1 - z)) (F (1 - z)) := hloc.tendsto_at (mem_univ _)
    rw [← hpt.summable.tsum_mul_left]
    exact (norm_tsum_le_tsum_norm hnorm).trans (hnorm.tsum_le_tsum hbnd hs)
  refine ⟨⟨_, hmem⟩, fun l z ↦ ?_⟩
  -- Locally uniform convergence of holomorphic functions passes to every derivative.
  have hder (r : ℕ) : TendstoLocallyUniformlyOn (fun s ↦ iteratedDeriv r (finiteSum s))
      (iteratedDeriv r F) atTop univ := by
    induction r with
    | zero => simpa only [iteratedDeriv_zero] using hloc
    | succ r ih =>
      simp only [iteratedDeriv_succ]
      exact ih.deriv (.of_forall fun s ↦ ((hfiniteSum s).contDiff.differentiable_iteratedDeriv
        (m := r) (n := ⊤) (by simp)).differentiableOn) isOpen_univ
  have eqF : (fun s : ℂ ↦ (fun w : ℂ ↦ F (1 - w)) (1 - s)) = F := by ext s; simp
  change HasSum _ (iteratedDeriv l (fun s : ℂ ↦ F (1 - (1 - s))) z)
  rw [eqF]
  have he (s : Finset ℤ) : iteratedDeriv l (finiteSum s) z =
      ∑ n ∈ s, u n * iteratedDeriv l K.val (z - center n) := by
    change iteratedDeriv l (fun w ↦ ∑ n ∈ s, term n w) z = _
    rw [iteratedDeriv_fun_sum (fun n _ ↦ ((hd n).analyticAt z).contDiffAt)]
    apply Finset.sum_congr rfl
    intro n _
    simp only [term, iteratedDeriv_const_mul_field, iteratedDeriv_comp_sub_const]
  exact ((hder l).tendsto_at (mem_univ z)).congr he

/-- Hermite interpolation on finitely many cosets of a real lattice, in the reflected
Mellin variable. A single sublattice carries the prescribed Schwartz sequence.
All derivatives of order less than D away from the selected coordinates vanish. -/
private theorem sLocalPW_interpolation_scalar
    (U : Finset ℝ) (h : ℝ) (hh : 0 < h) (b : ℝ) (d : ℕ) (hd : 0 < d)
    (D : ℕ) (k : Fin D) (a : RapidDecaySequence 1) :
    ∃ H : SchwartzBergman univ, ∀ t : ℝ, (∃ u ∈ U, ∃ m : ℤ, t = u + m * h) →
      ∀ l < D, let J := iteratedDeriv l (fun z : ℂ ↦ H.val (1 - z)) ((t : ℂ) * Complex.I)
        (∀ n : ℤ, t = b + n * (d * h) → l = k.val → J = a (fun _ ↦ n)) ∧
        ((¬ ∃ n : ℤ, t = b + n * (d * h) ∧ l = k.val) → J = 0) := by
  classical
  let shifts := U.image (fun u ↦ u - b)
  obtain ⟨B, hB, h₀, hb, hz⟩ := sLocalPW_interpolation_zeros shifts h hh
  obtain ⟨K, hK₀, hK⟩ := sLocalPW_interpolation_cardinal B hB h₀ hb D k
  let v := (d : ℝ) * h
  have hv : 0 < v := mul_pos (by exact_mod_cast hd) hh
  let y (n : ℤ) := b + n * v
  have hinj : Injective y := by
    intro n m he
    exact Int.cast_injective (mul_right_cancel₀ hv.ne' (add_left_cancel he) : (n : ℝ) = m)
  obtain ⟨H, hH⟩ := sLocalPW_interpolation_series K a b v
  refine ⟨H, fun t ⟨u, hu, m, ht⟩ l hl ↦ ?_⟩
  let δ (n : ℤ) := (t : ℂ) * Complex.I - (y n : ℂ) * Complex.I
  have off (n : ℤ) (hne : t ≠ y n) : iteratedDeriv l K.val (δ n) = 0 := by
    have he : t - y n = (u - b) + (m - n * (d : ℤ) : ℤ) * h := by
      dsimp [y, v]
      rw [ht]
      push_cast
      ring
    have hδ : δ n = (((u - b) + (m - n * (d : ℤ) : ℤ) * h : ℝ) : ℂ) * Complex.I := by
      rw [← he]
      dsimp only [δ]
      push_cast
      ring
    rw [hδ]
    exact hK _ (hz (u - b) (Finset.mem_image_of_mem _ hu) (m - n * (d : ℤ)) (he ▸ sub_ne_zero.mpr hne)) l hl
  have diag (n : ℤ) (he : t = y n) :
      iteratedDeriv l K.val (δ n) = if l = k.val then 1 else 0 := by
    rw [show δ n = 0 by simp [δ, he]]
    exact hK₀ l hl
  have hs := hH l ((t : ℂ) * Complex.I)
  constructor
  · intro n hn hk
    refine hs.tsum_eq.symm.trans ((tsum_eq_single n (fun j hj ↦ ?_)).trans ?_)
    · exact mul_eq_zero_of_right _ (off j fun he ↦ hj (hinj (he.symm.trans hn)))
    · change a (fun _ ↦ n) * iteratedDeriv l K.val (δ n) = _
      rw [diag n hn, ite_eq_left hk, mul_one]
  · intro hn
    apply hs.unique
    convert (hasSum_zero (β := ℤ) (α := ℂ)) using 1
    funext n
    by_cases he : t = y n
    · have hk : l ≠ k.val := fun h ↦ hn ⟨n, he, h⟩
      exact mul_eq_zero_of_right _ ((diag n he).trans (ite_eq_right hk))
    · exact mul_eq_zero_of_right _ (off n he)

/-- All residue-field periods above one prime are integral multiples of a common step.
Use a common multiple of the (finitely many) residue degrees as the denominator. -/
private theorem sLocalPW_interpolation_periods (p : Vℚ) :
    ∃ h : ℝ, 0 < h ∧ ∀ w : T, w.val ∈ sLocalPrimaryPlaces T p →
      ∃ d : ℕ, 2 * Real.pi / Real.log (w.val.asIdeal.absNorm : ℝ) = d * h := by
  classical
  let f (w : T) := w.val.asIdeal.inertiaDeg (𝓞 ℚ)
  let M := (Finset.univ.sup f).factorial
  let L := Real.log (p.asIdeal.absNorm : ℝ)
  have hL : 0 < L := Real.log_pos (by exact_mod_cast HeightOneSpectrum.one_lt_absNorm p)
  have hM : (0 : ℝ) < M := by exact_mod_cast Nat.factorial_pos _
  refine ⟨2 * Real.pi / ((M : ℝ) * L), by positivity, fun w hw ↦ ?_⟩
  let : w.val.asIdeal.IsPrime := w.val.isPrime
  have he := ((mem_sLocalPrimaryPlaces p w.val).mp hw).2
  let : w.val.asIdeal.LiesOver p.asIdeal := ⟨(congrArg HeightOneSpectrum.asIdeal he).symm⟩
  have hlog : Real.log (w.val.asIdeal.absNorm : ℝ) = f w * L := by
    rw [← Ideal.absNorm_pow_inertiaDeg p.asIdeal w.val.asIdeal, Nat.cast_pow, Real.log_pow]
  have hf : 0 < f w := by
    by_contra! h
    have hz := Real.log_pos (by exact_mod_cast HeightOneSpectrum.one_lt_absNorm w.val :
      1 < (w.val.asIdeal.absNorm : ℝ))
    simp [hlog, Nat.eq_zero_of_le_zero h] at hz
  obtain ⟨d, hd⟩ := Nat.dvd_factorial hf (Finset.le_sup (f := f) (Finset.mem_univ w))
  have hMd : (M : ℝ) = (f w : ℝ) * d := by exact_mod_cast hd
  refine ⟨d, ?_⟩
  rw [hlog]
  have hf' : (0 : ℝ) < f w := by exact_mod_cast hf
  field_simp
  exact hMd

/-- Restricting the height weight to a translate of a lattice gives the usual rapid
sequence space. Two extra powers of the weight give absolute summability. -/
private theorem sLocalPW_interpolation_sequence
    (b h : ℝ) (hh : 0 < h) (v : ℤ → ℂ)
    (hv : ∀ N : ℕ, ∃ B : ℝ, ∀ n : ℤ, ‖v n‖ * (1 + |b + n * h|) ^ N ≤ B) :
    ∃ s : RapidDecaySequence 1, ∀ n : ℤ, s (fun _ ↦ n) = v n := by
  let C := (h + |b| + 1) / h
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have weight (n : ℤ) : 1 + |(n : ℝ)| ≤ C * (1 + |b + n * h|) := by
    have hn := abs_sub (b + (n : ℝ) * h) b
    rw [add_sub_cancel_left, abs_mul, abs_of_pos hh] at hn
    dsimp [C]
    rw [div_mul_eq_mul_div, le_div_iff₀ hh]
    nlinarith [mul_nonneg (add_nonneg hh.le (abs_nonneg b)) (abs_nonneg (b + n * h))]
  refine ⟨⟨fun m ↦ v (m 0), (rapidSequence_mem_iff _).mpr fun k ↦ ?_⟩, fun _ ↦ rfl⟩
  change Summable ((fun n : ℤ ↦ (1 + |(n : ℝ)|) ^ k * ‖v n‖) ∘ Equiv.intEquivNat.symm)
  apply Equiv.intEquivNat.symm.summable_iff.mpr
  obtain ⟨B, hB⟩ := hv (k + 2)
  let M := C ^ (k + 2) * B
  have hM (n : ℤ) : (1 + |(n : ℝ)|) ^ (k + 2) * ‖v n‖ ≤ M := calc
    _ ≤ (C * (1 + |b + n * h|)) ^ (k + 2) * ‖v n‖ := by gcongr; exact weight n
    _ = C ^ (k + 2) * (‖v n‖ * (1 + |b + n * h|) ^ (k + 2)) := by rw [mul_pow]; ring
    _ ≤ M := mul_le_mul_of_nonneg_left (hB n) (pow_nonneg hC _)
  refine ((Real.summable_one_div_int_pow.mpr (by decide : 1 < 2)).mul_left M).of_norm_bounded_eventually ?_
  filter_upwards [Filter.eventually_cofinite_ne (0 : ℤ)] with n hn
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), ← mul_div_assoc, mul_one,
    le_div_iff₀ (sq_pos_of_ne_zero (Int.cast_ne_zero.mpr hn))]
  calc
    _ ≤ (1 + |(n : ℝ)|) ^ k * ‖v n‖ * (1 + |(n : ℝ)|) ^ 2 := by
      rw [← sq_abs (n : ℝ)]
      gcongr
      linarith
    _ = (1 + |(n : ℝ)|) ^ (k + 2) * ‖v n‖ := by rw [pow_add]; ring
    _ ≤ M := hM n

/-- Assign each indexed jet to one of the cosets that contains it. Extending the
assigned data by zero on each coset allows single-order interpolants to be added
even when two of the listed cosets coincide. -/
private theorem sLocalPW_interpolation_sum
    {I E : Type*} [AddCommGroup E] [Module ℂ E] {D : ℕ}
    (U : Finset ℝ) (h : ℝ) (hh : 0 < h) (t : I → ℝ) (k : I → Fin D)
    (hinj : ∀ i j, t i = t j → k i = k j → i = j)
    (hcover : ∀ i, ∃ b : U, ∃ n : ℤ, t i = b.val + n * h)
    (L : I → E →ₗ[ℂ] ℂ) (a : I → ℂ)
    (ha : ∀ N : ℕ, ∃ B : ℝ, ∀ i, ‖a i‖ * (1 + |t i|) ^ N ≤ B)
    (hs : ∀ (b : U) (l : Fin D) (v : RapidDecaySequence 1), ∃ x : E, ∀ i,
      (∀ n : ℤ, t i = b.val + n * h → k i = l → L i x = v (fun _ ↦ n)) ∧
      ((¬ ∃ n : ℤ, t i = b.val + n * h ∧ k i = l) → L i x = 0)) :
    ∃ x : E, ∀ i, L i x = a i := by
  classical
  choose b hb using hcover
  let group (i : I) : U × Fin D := (b i, k i)
  let entries (r : U × Fin D) (n : ℤ) (i : I) := group i = r ∧ t i = r.1.val + n * h
  let row (r : U × Fin D) (n : ℤ) := if e : ∃ i, entries r n i then a e.choose else 0
  have rapid (r : U × Fin D) := sLocalPW_interpolation_sequence
    r.1.val h hh (row r) (by
      intro N
      obtain ⟨B, hB⟩ := ha N
      refine ⟨max B 0, fun n ↦ ?_⟩
      dsimp only [row]
      split
      · rename_i e
        rw [← e.choose_spec.2]
        exact (hB _).trans (le_max_left ..)
      · simp)
  choose v hv using rapid
  choose x hx using fun r : U × Fin D ↦ hs r.1 r.2 (v r)
  refine ⟨∑ r, x r, fun i ↦ ?_⟩
  rw [map_sum, Finset.sum_eq_single (group i)]
  · obtain ⟨n, hn⟩ := hb i
    rw [(hx (group i) i).1 n hn rfl, hv]
    have e : ∃ j, entries (group i) n j := ⟨i, rfl, hn⟩
    rw [show row (group i) n = a e.choose from dite_eq_left e]
    exact congrArg a (hinj _ _ (e.choose_spec.2.trans hn.symm) (congrArg Prod.snd e.choose_spec.1))
  · intro r _ hr
    by_cases hit : ∃ n : ℤ, t i = r.1.val + n * h ∧ k i = r.2
    · obtain ⟨n, hn, hk⟩ := hit
      rw [(hx r i).1 n hn hk, hv]
      apply dite_eq_right
      rintro ⟨j, hj, ht⟩
      have hji := hinj j i (ht.trans hn.symm) ((congrArg Prod.snd hj).trans hk.symm)
      exact hr (hji ▸ hj.symm)
    · exact (hx r i).2 hit
  · simp

/-- The entire Schwartz–Bergman Mellin model is realized by Fourier transforms of
local tests. Only the positive half-plane is needed for the reflected jets. -/
private theorem sLocalPW_interpolation_realize (v : T) (χ : PontryaginDual J(T))
    (H : SchwartzBergman univ) :
    ∃ f : B(T), sAdeleSchwartzFourier f (Multiplicative.ofAdd 0) = 0 ∧ ∀ z : ℂ, 0 < z.re →
      sLocalIdelicZFunction (sAdeleSchwartzFourier f)
        (quasiCharacterNormTwist (m(T)) (isProperMap_sIdeleQuotientNorm F T).continuous
          ((⟨Circle.coeHom, continuous_subtype_val⟩ : Circle →ₜ* ℂ).comp χ) z) = H.val z := by
  let π := Units.map (adeleProjection F T).toMonoidHom
  have hπ : Continuous π := (continuous_fst.prodMk (continuous_pi fun v : T ↦
    (RestrictedProduct.continuous_eval v.val).comp continuous_snd)).units_map _
  let τ : ℝ≥0ˣ →ₜ* (SAdeleRing F T)ˣ := ⟨π.comp (canonicalIdeleNormSection F),
    hπ.comp (canonicalIdeleNormSection_continuous F)⟩
  have hτ : RightInverse τ (sIdeleNorm F T) := sIdeleNorm_project_canonicalSection F T
  let σ := (⟨QuotientGroup.mk' _, QuotientGroup.continuous_mk⟩ : (SAdeleRing F T)ˣ →ₜ* J(T)).comp τ
  have hσ : RightInverse σ (m(T)) := hτ
  let η := χ.comp (⟨(m(T)).ker.subtype, continuous_subtype_val⟩ : J₁(T) →ₜ* J(T))
  obtain ⟨u, ⟨hu, huval⟩, _⟩ := existsUnique_unitaryComplexPower
    ((⟨Circle.coeHom, continuous_subtype_val⟩ : Circle →ₜ* ℂ).comp (χ.comp σ))
    (fun t ↦ Circle.norm_coe _)
  have hu' : u = (u.im : ℂ) * Complex.I := by apply Complex.ext <;> simp [hu]
  obtain ⟨M, hM, _⟩ := existsUnique_sLocalDecayMellin_prev σ hσ univ isOpen_univ ordConnected_univ
    univ_nonempty η u.im
  obtain ⟨e, he⟩ := sLocalThetaPoleBound_zero_equiv_decay η
  let x := e.symm (M.symm H)
  let r (w : {w : InfinitePlace F // w.IsReal}) :=
    (⟨InfinitePlace.Completion.ringEquivRealOfIsReal w.property,
      (InfinitePlace.Completion.isometryEquivRealOfIsReal w.property).toHomeomorph.isHomeomorph⟩ :
      {e : w.val.Completion ≃+* ℝ // IsHomeomorph (e : w.val.Completion → ℝ)})
  let c (w : {w : InfinitePlace F // w.IsComplex}) :=
    (⟨InfinitePlace.Completion.ringEquivComplexOfIsComplex w.property,
      (InfinitePlace.Completion.isometryEquivComplexOfIsComplex w.property).toHomeomorph.isHomeomorph⟩ :
      {e : w.val.Completion ≃+* ℂ // IsHomeomorph (e : w.val.Completion → ℂ)})
  have hx := (congrArg (fun W : Submodule ℂ (Θ(T, η)) ↦ x.val ∈ W)
    (sLocalThetaPoleBound_zero η r c)).mp x.property
  obtain ⟨g, hpol, hg⟩ := Submodule.mem_map.mp hx
  have hzero : g (Multiplicative.ofAdd 0) = 0 :=
    (Submodule.mem_iInf _).mp hpol.1 ⟨0, v, v.property, rfl⟩
  have hθ (t : ℝ≥0ˣ) : sLocalHomogeneousAdelicTheta F T η g (σ t) =
      (M.symm H).val.val (σ t) :=
    (he x g hg.symm (σ t)).symm.trans (congrArg (fun y ↦ y.val.val (σ t)) (e.apply_symm_apply _))
  refine ⟨sAdeleSchwartzFourier (sAdeleSchwartzFourier (sAdeleSchwartzFourier g)), by rw [sLocalAbsolutePW_fourier_inv]; exact hzero, fun z hz ↦ ?_⟩
  rw [sLocalAbsolutePW_fourier_inv]
  refine (sLocalIdelicZFunction_eq_integral g ⟨χ, z, hz, rfl⟩).trans
    ((sLocalThetaMellinIntegral_eq_zeta g ⟨χ, z, hz, rfl⟩).symm.trans
      ((sLocalRadialMellinIntegral_eq_theta τ hτ g χ z hz).symm.trans ?_))
  have h := (hM (M.symm H) z (mem_univ _)).2
  rw [M.apply_symm_apply] at h
  have hi (t : ℝ≥0ˣ) :
      sLocalHomogeneousAdelicTheta F T η g (σ t) *
        ((χ (σ t) : ℂ) * ((((m(T) (σ t)).val : ℝ) : ℂ) ^ z)) =
      (M.symm H).val.val (σ t) * ((t.val : ℝ) : ℂ) ^ (z + (u.im : ℂ) * Complex.I) := by
    have ht : (χ (σ t) : ℂ) = ((t.val : ℝ) : ℂ) ^ ((u.im : ℂ) * Complex.I) :=
      (huval t).trans (congrArg (fun v : ℂ ↦ ((t.val : ℝ) : ℂ) ^ v) hu')
    apply congrArg₂ (· * ·) (hθ t)
    have ht' := congrArg (fun r : ℝ≥0ˣ ↦ ((r.val : ℝ) : ℂ) ^ z) (hσ t)
    exact (congrArg₂ (· * ·) ht ht').trans ((mul_comm _ _).trans
      (Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr (NNReal.coe_ne_zero.mpr t.ne_zero))).symm)
  exact (MeasureTheory.integral_congr_ae (μ := positiveRealHaar) (.of_forall hi)).trans h.symm

/-- Realize jets on a union of arithmetic progressions in one entire strip model.
Orders outside the prescribed set of pairs can be set to zero. -/
private theorem sLocalPW_interpolate_entire {D : ℕ} (U : Finset ℝ) (h : ℝ) (hh : 0 < h)
    (Y : Set ℝ) (hc : ∀ y ∈ Y, ∃ b : U, ∃ n : ℤ, y = b.val + n * h)
    (a : Y × Fin D → ℂ)
    (ha : ∀ N : ℕ, ∃ C : ℝ, ∀ i, ‖a i‖ * (1 + |i.1.val|)^N ≤ C) :
    ∃ H : SchwartzBergman univ, ∀ i : Y × Fin D,
      iteratedDeriv i.2.val (fun z : ℂ ↦ H.val (1 - z)) ((i.1.val : ℂ) * Complex.I) = a i := by
  let L (i : Y × Fin D) : SchwartzBergman univ →ₗ[ℂ] ℂ :=
    { toFun := fun H ↦ iteratedDeriv i.2.val (fun z : ℂ ↦ H.val (1 - z)) ((i.1.val : ℂ) * Complex.I)
      map_add' f g := by
        have hd (H : SchwartzBergman univ) : Differentiable ℂ (fun z : ℂ ↦ H.val (1-z)) :=
          (differentiableOn_univ.mp (by simpa using H.property.2.1) : Differentiable ℂ H.val).comp
            (by fun_prop : Differentiable ℂ (fun z : ℂ ↦ 1-z))
        exact iteratedDeriv_add (hd f).contDiff.contDiffAt (hd g).contDiff.contDiffAt
      map_smul' c f := iteratedDeriv_const_smul_field c (fun z : ℂ ↦ f.val (1 - z)) }
  apply sLocalPW_interpolation_sum U h hh (fun i : Y × Fin D ↦ i.1.val) Prod.snd
    (fun _ _ ht hk ↦ Prod.ext (Subtype.ext ht) hk) (fun i ↦ hc _ i.1.property) L a ha
  intro b k v
  obtain ⟨H, hH⟩ := sLocalPW_interpolation_scalar U h hh b.val 1 Nat.zero_lt_one D k v
  refine ⟨H, fun i ↦ ?_⟩
  obtain ⟨u, n, hn⟩ := hc _ i.1.property
  have hj := hH i.1.val ⟨u.val, u.property, n, hn⟩ i.2.val i.2.isLt
  simp only [Nat.cast_one, one_mul] at hj
  exact ⟨fun n hn hk ↦ hj.1 n hn (congrArg Fin.val hk),
    fun hn ↦ hj.2 fun ⟨n, ht, hk⟩ ↦ hn ⟨n, ht, Fin.ext hk⟩⟩

/-- The orbital heights lie on a finite union of translates of one lattice.
The chart trivial on the norm section parametrizes the centers by these heights. -/
private theorem sLocalPW_primary_height_lattices (p : Vℚ) (χ : PontryaginDual J₁(T)) :
    ∃ (η : PontryaginDual J(T)) (U : Finset ℝ) (h : ℝ), 0 < h ∧
      ∀ i : Iₚ(p, χ), let t := (height(i.val.1)).im
        i.val.1 = unitaryChart(η) ((t : ℂ) * Complex.I) ∧
        height(i.val.1) = (t : ℂ) * Complex.I ∧
        ∃ b : U, ∃ n : ℤ, t = b.val + n * h := by
  classical
  obtain ⟨η, hc⟩ := sLocalPW_orbital_height_chart χ p
  let u (w : T) := sLocalOrbitalUniformizer w
  choose phase hphase using fun w : T ↦
    (existsUnique_sLocalOrbitalPhase η w (u w) (sLocalOrbitalUniformizer_norm w)).exists
  obtain ⟨h, hh, hperiod⟩ := sLocalPW_interpolation_periods (F := F) (T := T) p
  let U := Finset.univ.image (fun w : T ↦ -phase w)
  refine ⟨η, U, h, hh, fun i ↦ ?_⟩
  obtain ⟨y, hy, he⟩ := hc i
  have him : (height(i.val.1)).im = y := by rw [he]; simp
  dsimp only
  rw [him]
  refine ⟨hy, he, ?_⟩
  obtain ⟨w, hw⟩ := Finset.card_pos.mp ((Nat.zero_le _).trans_lt i.property.2)
  obtain ⟨h₁, h₂⟩ := Finset.mem_filter.mp hw
  obtain ⟨m, hm⟩ := (existsUnique_sLocalOrbitalLatticeIndex η w (u w)
    (sLocalOrbitalUniformizer_norm w) (phase w) (hphase w) i.val.1 ⟨_, hy⟩ h₁).exists
  let z := (m : ℝ) * (2 * Real.pi / Real.log (w.val.asIdeal.absNorm : ℝ)) - phase w
  change i.val.1 = unitaryChart(η) ((z : ℂ) * Complex.I) at hm
  let τ := (sIdeleQuotientNorm_exists_section F T).choose
  have hτ := (sIdeleQuotientNorm_exists_section F T).choose_spec
  let c := (quasiCharacterNormTwist (m(T)) (isProperMap_sIdeleQuotientNorm F T).continuous
    (1 : QuasiCharacter J(T)) ((y : ℂ) * Complex.I)).comp τ
  have ha (r : ℝ≥0ˣ) : c r = ((r.val : ℝ) : ℂ) ^ ((y : ℂ) * Complex.I) := by
    change (1 : ℂ) * (((m(T) (τ r)).val : ℝ) : ℂ) ^ ((y : ℂ) * Complex.I) = _
    rw [hτ, one_mul]
  have he' : (y : ℂ) * Complex.I = (z : ℂ) * Complex.I := (existsUnique_complexPower c).unique ha (fun r ↦ by
    have hc := DFunLike.congr_fun (hy.symm.trans hm) (τ r)
    change (η (τ r) : ℂ) * (((m(T) (τ r)).val : ℝ) : ℂ) ^ ((y : ℂ) * Complex.I) =
      (η (τ r) : ℂ) * (((m(T) (τ r)).val : ℝ) : ℂ) ^ ((z : ℂ) * Complex.I) at hc
    rw [hτ] at hc
    exact (ha r).trans (mul_left_cancel₀ (Circle.coe_ne_zero _) hc))
  have hyz : y = z := by simpa using congrArg Complex.im he'
  obtain ⟨d, hd⟩ := hperiod w h₂
  refine ⟨⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ w)⟩, m * (d : ℤ), ?_⟩
  rw [hyz]
  dsimp only [z]
  rw [hd]
  push_cast
  ring

local notation "pairJet(" c ", " n ", " f ")" =>
  iteratedDeriv n (fun z : ℂ ↦ sLocalIdelicZFunction (sAdeleSchwartzFourier f)
      (dualQuasiCharacter (m(T)) (isProperMap_sIdeleQuotientNorm F T).continuous (twistAt(c, z)))) 0

/-- Every rapidly decreasing shifted array has a representative in the
zero-moment quotient. The order-zero coordinate omitted at one is filled by zero. -/
private theorem sLocalPW_rapid_jet_synthesis (p : Vℚ) (χ : PontryaginDual J₁(T))
    (hp : (sLocalPrimaryPlaces (F := F) T p).Nonempty) (a : Iₚ(p, χ) → ℂ)
    (ha : ∀ N : ℕ, ∃ C : ℝ, ∀ i, ‖a i‖ * (1 + ‖height(i.val.1)‖)^N ≤ C) :
    ∃ x : SLocalPWOrbitalQuotient χ p (H₀(χ)), ∀ i, sLocalPWOrbitalFourierJet (H₀(χ)) le_rfl i x = a i := by
  classical
  obtain ⟨η, U, h, hh, hc⟩ := sLocalPW_primary_height_lattices p χ
  let t (i : Iₚ(p, χ)) := (height(i.val.1)).im
  let Y := Set.range t
  let D := Fintype.card T + 1
  let k (i : Iₚ(p, χ)) : Fin D := ⟨sLocalPWOrbitalOrder i, by
    have hm : i.val.2 < Fintype.card T := i.property.2.trans_le (Finset.card_le_univ _)
    change i.val.2 + (if i.val.1 = 1 then 1 else 0) < Fintype.card T + 1
    split <;> omega⟩
  let j (i : Iₚ(p, χ)) : Y × Fin D := (⟨t i, ⟨i, rfl⟩⟩, k i)
  have hj : Injective j := by
    intro i l e
    have ht : t i = t l := congrArg (fun z : Y × Fin D ↦ z.1.val) e
    have he : i.val.1 = l.val.1 := ((hc i).1.trans
      (congrArg (fun y : ℝ ↦ unitaryChart(η) ((y : ℂ) * Complex.I)) ht)).trans (hc l).1.symm
    have hk := congrArg (fun z : Y × Fin D ↦ z.2.val) e
    change i.val.2 + (if i.val.1 = 1 then 1 else 0) = l.val.2 + (if l.val.1 = 1 then 1 else 0) at hk
    rw [he] at hk
    exact Subtype.ext (Prod.ext he (Nat.add_right_cancel hk))
  let b (z : Y × Fin D) := if e : ∃ i, j i = z then a e.choose else 0
  have hb (i) : b (j i) = a i := by
    have e : ∃ l, j l = j i := ⟨i, rfl⟩
    exact (dite_eq_left e).trans (congrArg a (hj e.choose_spec))
  have hrapid (N : ℕ) : ∃ C : ℝ, ∀ z, ‖b z‖ * (1 + |z.1.val|)^N ≤ C := by
    obtain ⟨C, hC⟩ := ha N
    refine ⟨max C 0, fun z ↦ ?_⟩
    by_cases hz : ∃ i, j i = z
    · obtain ⟨i, rfl⟩ := hz
      rw [hb]
      have he := hC i
      rw [(hc i).2.1, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs] at he
      exact he.trans (le_max_left ..)
    · simp [b, hz]
  obtain ⟨H, hH⟩ := sLocalPW_interpolate_entire U h hh Y (by rintro _ ⟨i, rfl⟩; exact (hc i).2.2) b hrapid
  let v := hp.choose
  have hv := hp.choose_spec
  obtain ⟨f, hf₀, hf⟩ := sLocalPW_interpolation_realize ⟨v, sLocalPrimaryPlaces_subset T p hv⟩ η⁻¹ H
  have heval (c : QuasiCharacter J(T)) (y : ℝ) (hy : c = unitaryChart(η) ((y : ℂ) * Complex.I)) (n : ℕ) :
      pairJet(c, n, f) = iteratedDeriv n (fun z : ℂ ↦ H.val (1-z)) ((y : ℂ) * Complex.I) := by
    let z₀ := (y : ℂ) * Complex.I
    have hpos : ∀ᶠ z : ℂ in 𝓝 0, 0 < (1 - (z + z₀)).re :=
      (isOpen_lt continuous_const (by fun_prop : Continuous (fun z : ℂ ↦ (1 - (z + z₀)).re))).mem_nhds
        (by simp [z₀])
    have heq : (fun z ↦ sLocalIdelicZFunction (sAdeleSchwartzFourier f)
        (dualQuasiCharacter (m(T)) (isProperMap_sIdeleQuotientNorm F T).continuous (twistAt(c, z)))) =ᶠ[𝓝 0]
        fun z ↦ (fun s : ℂ ↦ H.val (1-s)) (z + z₀) := by
      filter_upwards [hpos] with z hz
      rw [hy, normTwist_normTwist, sLocal_dual_normTwist]
      exact hf _ hz
    refine (heq.iteratedDeriv_eq n).trans ?_
    simpa only [zero_add] using congrFun (iteratedDeriv_comp_add_const (n := n)
      (f := fun s : ℂ ↦ H.val (1-s)) (s := z₀)) 0
  have hmem : q(T, χ) f ∈ H₀(χ) := by
    by_cases hχ : χ = 1
    · have hex : ∃ i : Iₚ(p, χ), i.val = (1, 0) := by
        rw [hχ]
        exact (sLocalOrbitalIndex_one_iff (sLocalPrimaryPlaces_subset T p) 0).mpr (Finset.card_pos.mpr hp)
      obtain ⟨i, hi⟩ := hex
      have hc₀ : i.val.1 = 1 := congrArg Prod.fst hi
      let z : Y × Fin D := ((j i).1, ⟨0, Nat.zero_lt_succ _⟩)
      have hz : ¬ ∃ l, j l = z := by
        rintro ⟨l, hl⟩
        have ht : t l = t i := congrArg (fun z : Y × Fin D ↦ z.1.val) hl
        have hl₀ : l.val.1 = 1 := ((hc l).1.trans
          (congrArg (fun y : ℝ ↦ unitaryChart(η) ((y : ℂ) * Complex.I)) ht)).trans ((hc i).1.symm.trans hc₀)
        have hk := congrArg (fun z : Y × Fin D ↦ z.2.val) hl
        change l.val.2 + (if l.val.1 = 1 then 1 else 0) = 0 at hk
        rw [ite_eq_left hl₀] at hk
        omega
      apply Submodule.mem_map_of_mem
      refine (mem_sAdelePolarSubspace f).mpr ⟨(sLocalPW_trivial_test_zero_iff p hp f).mp ?_, hf₀⟩
      exact (heval 1 (t i) (hc₀ ▸ (hc i).1) 0).trans ((hH z).trans (dite_eq_right hz))
    · rw [sLocalZeroMomentTheta_eq_top χ hχ]
      exact Submodule.mem_top
  let x : H₀(χ) := ⟨q(T, χ) f, hmem⟩
  refine ⟨classOf(χ, p, H₀(χ)) x, fun i ↦ ?_⟩
  obtain ⟨g, hg, hgf⟩ := Submodule.mem_map.mp hmem
  have d := sLocalPW_ambient_coordinates χ p i
  have ed (f : B(T)) := (d.choose_spec.choose_spec.2.2 f).1
  exact (sLocalPWOrbitalCoordinates_mk (H₀(χ)) le_rfl i x g hg hgf).1.trans
    ((ed g).symm.trans ((congrArg d.choose hgf).trans ((ed f).trans
      ((heval _ (t i) (hc i).1 _).trans ((hH (j i)).trans (hb i))))))

end

section

omit hT hdis hsat hPic hp hp₀ hχ

local notation "pairJet(" c ", " n ", " f ")" =>
  iteratedDeriv n (fun z : ℂ ↦ sLocalIdelicZFunction (sAdeleSchwartzFourier f)
      (dualQuasiCharacter (m(T)) (isProperMap_sIdeleQuotientNorm F T).continuous (twistAt(c, z)))) 0

private theorem sLocalPW_ordinary_kernel (hST : S ⊆ T) (hPic : PicTrivial)
    (p : Vℚ) (hp : (sLocalPrimaryPlaces T p).Nonempty) (ω : PontryaginDual J₁(T)) (x : Θ(T, ω))
    (hx : ∀ j : Iₚ(p, ω), sLocalOrbitalFourierJet j x = 0) : x ∈ Rₚ(p, ω) := by
  obtain ⟨f, rfl⟩ := (LinearMap.ker (sLocalHomogeneousAdelicTheta F T ω)).mkQ_surjective x
  have hPicT : Subsingleton (CommRing.Pic ((T : Set V).integer F)) :=
    (picard_localization_exact F S T hST).choose_spec.2.2.1.subsingleton
  -- Extend the isotype as in the proof of sLocalThetaPoleBound_le_orbitalPrincipalValue.
  obtain ⟨σ, hσ⟩ := sIdeleQuotientNorm_exists_section F T
  obtain ⟨η, hη, _⟩ := exists_character_on_split (m(T))
    (isProperMap_sIdeleQuotientNorm F T).continuous σ hσ ω 1
  obtain ⟨χ, hχ, hrest, _⟩ := sLocal_character_extension η
  let incl : Circle →ₜ* ℂ := ⟨Circle.coeHom, continuous_subtype_val⟩
  let χ₀ := incl.comp χ
  let ω₀ : PontryaginDual C₁ := χ.comp (⟨(ideleClassNorm F).ker.subtype, continuous_subtype_val⟩ : C₁ →ₜ* _)
  have hzero : ideleClassNormTwist χ 0 = χ₀ := by
    ext1 g
    change (χ g : ℂ) * _ ^ (0 : ℂ) = (χ g : ℂ)
    simp
  have hu : χ₀ ∈ unramifiedOutside F T := hzero ▸ hχ
  have hbase : sIdeleRestriction F T ⟨χ₀, hu⟩ = incl.comp η := by
    rw [show (⟨χ₀, hu⟩ : unramifiedOutside F T) = ⟨ideleClassNormTwist χ 0, hχ⟩ from Subtype.ext hzero.symm, hrest]
    ext1 g
    change (η g : ℂ) * _ ^ (0 : ℂ) = (η g : ℂ)
    simp
  let hu₀ : NormOneCharacterUnramifiedOutside ω₀ T := ⟨⟨χ₀, hu⟩, fun _ ↦ rfl⟩
  have heq : sLocalNormOneCharacter T ω₀ hu₀ = ω := by
    apply ContinuousMonoidHom.ext
    intro y
    apply Subtype.ext
    exact (sLocalNormOneCharacter_eq_sIdeleRestriction ω₀ ⟨χ₀, hu⟩ (fun _ ↦ rfl) y).trans
      ((DFunLike.congr_fun hbase y.val).trans (congrArg Subtype.val (hη y)))
  have hrange := sLocalPrincipalValue_mem_range_of_coeff_eq_zero (sLocalPrimaryPlaces_subset T p) hp hPicT χ hu f
  change (∀ c : QuasiCharacter J(T), normOneRestriction (m(T)) c = incl.comp (sLocalNormOneCharacter T ω₀ hu₀) →
      0 < sLocalFinitePoleMultiplicity (sLocalPrimaryPlaces T p) c →
      ∀ k : ℕ, sLocalRhoPoleOrder c - sLocalFinitePoleMultiplicity (sLocalPrimaryPlaces T p) c < k →
        k ≤ sLocalRhoPoleOrder c → sLocalPrincipalPartCoeff c k f = 0) →
      q(T, sLocalNormOneCharacter T ω₀ hu₀) f ∈ (PVₚ(p, sLocalNormOneCharacter T ω₀ hu₀)).range at hrange
  rw [heq] at hrange
  apply hrange
  intro c hc hn k hk hkm
  let m := sLocalRhoPoleOrder c
  let n := sLocalFinitePoleMultiplicity (sLocalPrimaryPlaces T p) c
  have hnm : n ≤ m := sLocalPrincipalValue_multiplicity_le _ _
  rw [sLocalPrincipalPartCoeff_lower_formula c f k (hn.trans_le hnm) hkm]
  apply Finset.sum_eq_zero
  intro l _
  let i : Iₚ(p, ω) := ⟨(c, m - k - l), hc, by change m - k - l < n; omega⟩
  have he : pairJet(c, m - k - l, f) = 0 :=
    (sLocalOrbitalFourierJet_mk i f).symm.trans (hx i)
  change _ * (pairJet(c, m - k - l, f) / _) = 0
  rw [he, zero_div, mul_zero]

private theorem sLocalPW_zero_of_kernel_line {E B : Type*} [AddCommGroup E] [Module ℂ E]
    [AddCommGroup B] [Module ℂ B] (L : E →ₗ[ℂ] B) (d : E →ₗ[ℂ] ℂ)
    (hL : Module.finrank ℂ L.ker = 1) (y : E) (hy : L y = 0) (hd : d y = 1)
    (x : E) (hx : L x = 0) (h₀ : d x = 0) : x = 0 := by
  let v : L.ker := ⟨y, hy⟩
  have hv : v ≠ 0 := by
    intro h
    have he : y = 0 := congrArg Subtype.val h
    simpa [he] using hd
  obtain ⟨k, hk⟩ := exists_smul_eq_of_finrank_eq_one hL hv (⟨x, hx⟩ : L.ker)
  have he : k • y = x := congrArg Subtype.val hk
  have hm := congrArg d he
  rw [map_smul, hd, h₀, smul_eq_mul, mul_one] at hm
  exact he.symm.trans (hm ▸ zero_smul ℂ y)

private theorem sLocalPW_shifted_separate {S₀ : Finset V} (hST : S ⊆ T) (hT : T = S ∪ S₀)
    (hd : Disjoint S S₀) (hs : IsSaturatedPlaceSet S₀) (hPic : PicTrivial)
    (p : Vℚ) (hp : (sLocalPrimaryPlaces T p).Nonempty) (hp₀ : sLocalPrimaryPlaces T p ⊆ S₀)
    (ω : PontryaginDual C₁) (hu : NormOneCharacterUnramifiedOutside ω S)
    (χ : PontryaginDual J₁(T)) (hχ : χ = descend(hST, ω, hu))
    (spike : ∀ j : Iₚ(p, χ), ∃ y : SLocalPWOrbitalQuotient χ p (H₀(χ)), ∀ i,
      sLocalPWOrbitalFourierJet (H₀(χ)) le_rfl i y = if i = j then 1 else 0)
    (x : SLocalPWOrbitalQuotient χ p (H₀(χ)))
    (hx : ∀ i, sLocalPWOrbitalFourierJet (H₀(χ)) le_rfl i x = 0) : x = 0 := by
  classical
  by_cases ht : χ = 1
  · have hj₀ : ∃ i : Iₚ(p, χ), i.val.1 = 1 ∧ sLocalPWOrbitalOrder i = (sLocalPrimaryPlaces T p).card := by
      rw [ht]
      exact sLocalPWOrbitalOrder_at_one (F := F) (T := T) p hp
    obtain ⟨j, hj, ho⟩ := hj₀
    have hy := spike j
    have h := sLocalPWOrbital_trivial_comparison hST hT hd hs hPic p hp hp₀ ω hu χ hχ ht
    with_reducible refine h.elim fun L hL ↦ hy.elim fun y ey ↦ ?_
    apply sLocalPW_zero_of_kernel_line L.toLinearMap
      (sLocalPWOrbitalFourierJet (H₀(χ)) le_rfl j).toLinearMap hL.2.1 y
      ((hL.2.2.1 y).mpr ?_) ((ey j).trans (ite_eq_left rfl)) x
      ((hL.2.2.1 x).mpr (fun i _ ↦ hx i)) (hx j)
    intro i hi
    exact (ey i).trans (ite_eq_right fun e ↦ (e ▸ hi).elim (fun h ↦ h hj) (fun h ↦ h ho))
  · let N := (Rₚ₀(p, χ)).comap (H₀(χ)).subtype
    have hw := N.mkQ_surjective x
    let w := hw.choose
    have he : classOf(χ, p, H₀(χ)) w = x := hw.choose_spec
    obtain ⟨f, hf₀, hfw⟩ := Submodule.mem_map.mp w.property
    have hj (i : Iₚ(p, χ)) : sLocalOrbitalFourierJet i w.val = 0 := by
      have hne : i.val.1 ≠ 1 := by
        intro ec
        apply ht
        ext1 g
        apply Subtype.ext
        have h := DFunLike.congr_fun i.property.1 g
        change i.val.1 g.val = (χ g : ℂ) at h
        rw [ec] at h
        exact h.symm
      have horder : sLocalPWOrbitalOrder i = i.val.2 := by simp [sLocalPWOrbitalOrder, hne]
      have hu := (sLocalPWOrbitalCoordinates_mk (H₀(χ)) le_rfl i w f hf₀ hfw).1
      rw [horder, he, hx] at hu
      exact (congrArg (sLocalOrbitalFourierJet i) hfw).symm.trans ((sLocalOrbitalFourierJet_mk i f).trans hu.symm)
    have hr := sLocalPW_ordinary_kernel hST hPic p hp χ w.val hj
    rw [← he]
    apply (Submodule.Quotient.mk_eq_zero N).mpr
    change w.val ∈ (H₀(χ)).map (PVₚ(p, χ))
    have hmap : (H₀(χ)).map (PVₚ(p, χ)) = Rₚ(p, χ) := by
      rw [sLocalZeroMomentTheta_eq_top χ ht, Submodule.map_top]
      rfl
    exact hmap.symm ▸ hr

/-- In a nuclear Fréchet space, bounded scalar masks of each coefficient array
give relatively compact partial sums. Their coordinates identify their only
cluster point. -/
private theorem sLocalPW_basis_of_masks {E : Type*} [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℂ E]
    (hF : IsFrechetTVS E) (hN : IsNuclearTVS.{0} E) (u : ℕ → E) (d : ℕ → StrongDual ℂ E)
    (hu : ∀ m n, d m (u n) = if m = n then 1 else 0)
    (sep : Injective (fun x : E ↦ fun n ↦ d n x))
    (h : ∀ (x : E) (a : BoundedContinuousFunction ℕ ℂ), ∃ y : E, ∀ i, d i y = d i x * a i) :
    IsSchauderBasis u d := by
  classical
  let : TopologicalSpace.MetrizableSpace E := hF.choose_spec.2.1
  let : PolynormableSpace ℂ E := hF.choose_spec.1
  let : UniformSpace E := IsTopologicalAddGroup.rightUniformSpace E
  let : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
  let : CompleteSpace E := hF.choose_spec.2.2
  refine ⟨hu, fun x ↦ ?_⟩
  choose f hf using h x
  let A : BoundedContinuousFunction ℕ ℂ →ₗ[ℂ] E :=
    { toFun := f
      map_add' := fun a b ↦ sep (funext fun i ↦ by simp [hf, mul_add])
      map_smul' := fun z a ↦ sep (funext fun i ↦ by simp [hf, mul_left_comm]) }
  have hg := sLocalThetaPoleBound_zero_equiv_decay_closedGraph A (fun i y ↦ d i y) (fun x y he ↦ sep (funext he))
    (fun i ↦ (d i).continuous) (fun i ↦ by
      have hsc : Continuous (fun a : BoundedContinuousFunction ℕ ℂ ↦ d i x * a i) :=
        continuous_const.mul (continuous_eval_const i)
      exact hsc.congr (fun a ↦ (hf a i).symm))
  let P := (⊤ : Submodule ℂ (BoundedContinuousFunction ℕ ℂ))
  let B := A.comp P.subtype
  have hgraph : IsClosed (B.graph : Set (P × E)) := hg.preimage (continuous_subtype_val.prodMap continuous_id)
  have hcont := weilTest_continuous_of_isClosed_graph (isFrechetTVS_of_banach (BoundedContinuousFunction ℕ ℂ))
    hF P isClosed_univ B hgraph
  let M : BoundedContinuousFunction ℕ ℂ →L[ℂ] E := ⟨A, hcont.comp (continuous_id.subtype_mk fun _ ↦ Submodule.mem_top)⟩
  let K := M '' Metric.closedBall (0 : BoundedContinuousFunction ℕ ℂ) 1
  have hc : IsCompact (closure K) := isCompact_closure_of_isNuclearTVS E hN
    ((NormedSpace.isVonNBounded_closedBall ℂ (BoundedContinuousFunction ℕ ℂ) 1).image M)
  let s (k : ℕ) := ∑ j ∈ Finset.range k, d j x • u j
  have hs (k i : ℕ) : d i (s k) = if i < k then d i x else 0 := by
    simp only [s, map_sum, map_smul, hu, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_range]
  have hmem (k : ℕ) : s k ∈ closure K := by
    let a (i : ℕ) : ℂ := if i < k then 1 else 0
    have ha (n : ℕ) : ‖a n‖ ≤ 1 := by dsimp [a]; split <;> simp
    let b := BoundedContinuousFunction.ofNormedAddCommGroupDiscrete a 1 ha
    refine subset_closure ⟨b, mem_closedBall_zero_iff.mpr ((BoundedContinuousFunction.norm_le zero_le_one).mpr ha), ?_⟩
    apply sep
    funext i
    exact (hf b i).trans (by simp [b, a, hs, mul_ite])
  change HasSum (fun j ↦ d j x • u j) x (SummationFilter.conditional ℕ)
  rw [HasSum, SummationFilter.conditional_filter_eq_map_range, tendsto_map'_iff]
  change Tendsto s atTop (𝓝 x)
  apply hc.tendsto_nhds_of_unique_mapClusterPt (Eventually.of_forall hmem)
  intro z _ hcl
  apply sep
  funext i
  have ht : Tendsto (d i ∘ s) atTop (𝓝 (d i x)) := tendsto_const_nhds.congr'
    ((eventually_gt_atTop i).mono fun k hk ↦ ((hs k i).trans (ite_eq_left hk)).symm)
  exact eq_of_nhds_neBot ((hcl.continuousAt_comp (d i).continuous.continuousAt).clusterPt.mono ht).neBot

private theorem sLocalPW_injective_level_coordinates {E H I : Type*}
    [AddCommGroup E] [Module ℂ E] [AddCommGroup H] [Module ℂ H] [DecidableEq I]
    (u : I → E) (d : I → E →ₗ[ℂ] ℂ) (c : I → H →ₗ[ℂ] ℂ)
    (e : E →ₗ[ℂ] H) (hinj : Injective e) (he : ∀ i y, d i y = c i (e y))
    (hu : ∀ i j, d i (u j) = if i = j then 1 else 0)
    (sep : (∀ j, ∃ y : H, ∀ i, c i y = if i = j then 1 else 0) →
      ∀ z : H, (∀ i, c i z = 0) → z = 0) (σ : ℕ ≃ I) :
    Injective (fun y : E ↦ fun n ↦ d (σ n) y) := by
  intro x y h
  apply sub_eq_zero.mp
  apply hinj
  rw [map_zero]
  apply sep (fun j ↦ ⟨e (u j), fun i ↦ (he i _).symm.trans (hu i j)⟩)
  intro i
  obtain ⟨n, rfl⟩ := σ.surjective i
  exact (he _ _).symm.trans ((map_sub _ x y).trans (sub_eq_zero.mpr (congrFun h n)))

private theorem sLocalPW_absolute_basis_of_rapid_arrays {E I : Type*} [AddCommGroup E]
    [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℂ E] [DecidableEq I]
    (hQ : IsFrechetTVS E ∧ IsNuclearTVS.{0} E) (u : I → E) (d : I → StrongDual ℂ E)
    (σ : ℕ ≃ I) (hu₀ : ∀ i j, d i (u j) = if i = j then 1 else 0)
    (hsep : Injective (fun x : E ↦ fun n ↦ d (σ n) x))
    (weight : I → ℝ) (hw : ∀ i, 0 < weight i)
    (decay : ∀ x N, ∃ C > (0 : ℝ), ∀ i, ‖d i x‖ ≤ C / weight i ^ (N : ℕ))
    (synth : ∀ a : I → ℂ, (∀ k : ℕ, ∃ B : ℝ, ∀ i, ‖a i‖ * weight i ^ k ≤ B) →
      ∃ x : E, ∀ i, d i x = a i) :
    IsSchauderBasis (u ∘ σ) (d ∘ σ) ∧ SchauderBasis.IsAbsolute (u ∘ σ) (d ∘ σ) ∧
    IsSchauderBasis (d ∘ σ) (fun n ↦ ContinuousLinearMap.applyₗ ℂ (RingHom.id ℂ) (u (σ n))) ∧
    SchauderBasis.IsUnconditional (d ∘ σ) (fun n ↦ ContinuousLinearMap.applyₗ ℂ (RingHom.id ℂ) (u (σ n))) := by
  have hb' : IsSchauderBasis (u ∘ σ) (d ∘ σ) := by
    apply sLocalPW_basis_of_masks hQ.1 hQ.2 _ _ (fun m n ↦ by simpa only [Function.comp_apply, σ.injective.eq_iff] using hu₀ (σ m) (σ n)) hsep
    intro x a
    let v (i : I) := d i x * a (σ.symm i)
    have hr (N : ℕ) : ∃ B : ℝ, ∀ i, ‖v i‖ * (weight i)^N ≤ B := by
      obtain ⟨C, hC, hx⟩ := decay x N
      refine ⟨C * ‖a‖, fun i ↦ ?_⟩
      have hi := (le_div_iff₀ (pow_pos (hw i) N)).mp (hx i)
      exact (show ‖v i‖ * _ = (‖d i x‖ * (weight i)^N) * ‖a (σ.symm i)‖ by
        dsimp only [v]; rw [norm_mul]; ring).le.trans
          (mul_le_mul hi (a.norm_coe_le_norm _) (norm_nonneg _) hC.le)
    have hy := synth v hr
    with_reducible refine hy.elim fun y hy ↦ ⟨y, fun i ↦ ?_⟩
    simpa only [v, σ.symm_apply_apply, Function.comp_apply] using hy (σ i)
  let : TopologicalSpace.MetrizableSpace E := hQ.1.choose_spec.2.1
  let : PolynormableSpace ℂ E := hQ.1.choose_spec.1
  have ha := SchauderBasis.isAbsolute_of_nuclear_frechet hQ.2 hQ.1 hb'
  let : BarrelledSpace ℂ E := isFrechetTVS_barrelled hQ.1
  let : MontelSpace ℂ E := montelSpace_of_schwartz_frechet hQ.1 (isSchwartzTVS_of_isNuclearTVS hQ.2)
  let : UniformSpace E := IsTopologicalAddGroup.rightUniformSpace E
  let : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
  have href : IsHomeomorph (ContinuousLinearMap.applyₗ (E := E) ℂ (RingHom.id ℂ)) :=
    isHomeomorph_iff_isEmbedding_surjective.mpr ⟨isEmbedding_strongBidual_eval, surjective_strongBidual_eval⟩
  exact ⟨hb', ha, SchauderBasis.isShrinking_of_isAbsolute hQ.1.choose_spec.2.2 href hb' ha,
    SchauderBasis.strongDual_isUnconditional_of_isAbsolute hQ.1.choose_spec.2.2 href hb' ha⟩

end

section

omit hT hdis hsat hPic hp hp₀ hχ

/-- A nonnegative multiplier which takes every rapidly decreasing sequence
to a bounded sequence has polynomial growth. -/
private theorem sLocalPW_polynomial_of_rapid (w v : ℕ → ℝ) (hw : ∀ i, 1 ≤ w i)
    (hv : ∀ i, 0 ≤ v i)
    (hb : ∀ a : ℕ → ℝ, (∀ i, 0 ≤ a i) →
      (∀ k : ℕ, ∃ B : ℝ, ∀ i, a i * w i ^ k ≤ B) → ∃ B : ℝ, ∀ i, a i * v i ≤ B) :
    ∃ (C : ℝ) (N : ℕ), 0 < C ∧ ∀ i, v i ≤ C * w i ^ N := by
  classical
  by_contra! h
  have next (n m : ℕ) : ∃ i > m, (n + 1 : ℝ) * w i ^ n < v i := by
    let C := (n + 1 : ℝ) + ∑ j ∈ Finset.range (m + 1), v j
    have hC : 0 < C := add_pos_of_pos_of_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ hv j)
    obtain ⟨i, hi⟩ := h C n hC
    have hpow : 1 ≤ w i ^ n := one_le_pow₀ (hw i)
    refine ⟨i, ?_, (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
      (Finset.sum_nonneg fun j _ ↦ hv j)) (zero_le_one.trans hpow)).trans_lt hi⟩
    by_contra! hm
    have hv' := Finset.single_le_sum (f := v) (fun j _ ↦ hv j)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))
    have hh : C ≤ C * w i ^ n := le_mul_of_one_le_right hC.le hpow
    dsimp only [C] at hh hi
    linarith
  let s : ℕ → ℕ := Nat.rec (next 0 0).choose (fun n i ↦ (next (n+1) i).choose)
  have hs : StrictMono s := strictMono_nat_of_lt_succ fun n ↦ (next (n+1) (s n)).choose_spec.1
  have hlarge (n : ℕ) : (n + 1 : ℝ) * w (s n)^n < v (s n) := by
    cases n with
    | zero => exact (next 0 0).choose_spec.2
    | succ n => exact (next (n+1) (s n)).choose_spec.2
  let a (i : ℕ) : ℝ := @dite ℝ (∃ n : ℕ, s n = i) (Classical.propDecidable _)
    (fun e ↦ (w i ^ e.choose)⁻¹) (fun _ ↦ 0)
  have ha (n : ℕ) : a (s n) = (w (s n)^n)⁻¹ := by
    let e : ∃ k, s k = s n := ⟨n, rfl⟩
    dsimp only [a]
    rw [dite_eq_left e, hs.injective e.choose_spec]
  obtain ⟨B, hB⟩ := hb a (fun i ↦ by dsimp only [a]; have hw₀ := (hw i).trans_lt' zero_lt_one; split <;> positivity) (fun k ↦ by
    let M := ∑ n ∈ Finset.range k, w (s n)^k
    have hm : 0 ≤ M := Finset.sum_nonneg fun n _ ↦ pow_nonneg (zero_le_one.trans (hw _)) _
    refine ⟨max 1 M, fun i ↦ ?_⟩
    by_cases hi : ∃ n, s n = i
    · obtain ⟨n, rfl⟩ := hi
      rw [ha, ← div_eq_inv_mul]
      have hn : 1 ≤ w (s n) ^ n := one_le_pow₀ (hw (s n))
      by_cases hk : k ≤ n
      · exact ((div_le_one (zero_lt_one.trans_le hn)).mpr (pow_le_pow_right₀ (hw _) hk)).trans (le_max_left ..)
      · exact ((div_le_self (pow_nonneg (zero_le_one.trans (hw _)) _) hn).trans
          (Finset.single_le_sum (f := fun j ↦ w (s j)^k) (fun j _ ↦ pow_nonneg (zero_le_one.trans (hw _)) _)
            (Finset.mem_range.mpr (lt_of_not_ge hk)))).trans (le_max_right ..)
    · simp only [a, dite_eq_right hi, zero_mul]
      exact hm.trans (le_max_right ..))
  obtain ⟨n, hn⟩ := exists_nat_gt B
  have h' := hB (s n)
  rw [ha, ← div_eq_inv_mul] at h'
  have h'' := (lt_div_iff₀ (pow_pos (zero_lt_one.trans_le (hw _)) _)).mpr (hlarge n)
  linarith

private theorem sLocalPW_growth_of_rapid_synthesis {E I : Type*}
    [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [T2Space E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℂ E] [DecidableEq I]
    (σ : ℕ ≃ I) (v u : I → E) (d : I → StrongDual ℂ E)
    (hb : IsSchauderBasis (v ∘ σ) (d ∘ σ)) (habs : SchauderBasis.IsAbsolute (v ∘ σ) (d ∘ σ))
    (_hu : ∀ i j, d i (u j) = if i = j then 1 else 0)
    (weight : I → ℝ) (hwt : ∀ i, 1 ≤ weight i)
    (synth : ∀ a : I → ℂ, (∀ k : ℕ, ∃ B : ℝ, ∀ i, ‖a i‖ * weight i ^ k ≤ B) →
      ∃ x : E, ∀ i, d i x = a i) (q : Seminorm ℂ E) (_hq : Continuous q) :
    ∃ (C : ℝ) (N : ℕ), 0 < C ∧ ∀ i, q (u i) ≤ C * weight i ^ N := by
  have huv (n : ℕ) : u (σ n) = v (σ n) := by
    have he := hb.2 (u (σ n))
    have he' := hb.2 (v (σ n))
    apply he.unique
    apply he'.congr_fun
    intro k
    change d (σ k) (u (σ n)) • v (σ k) = d (σ k) (v (σ n)) • v (σ k)
    rw [_hu]
    have hd : d (σ k) (v (σ n)) = if k = n then 1 else 0 := hb.1 k n
    rw [hd]
    simp only [σ.apply_eq_iff_eq]
  let w (n : ℕ) := weight (σ n)
  let value (n : ℕ) := q (u (σ n))
  have hp := sLocalPW_polynomial_of_rapid w value (fun n ↦ hwt (σ n))
    (fun n ↦ apply_nonneg _ _) (fun a ha hr ↦ by
      let z (i : I) : ℂ := (a (σ.symm i) : ℂ)
      have hrap (k : ℕ) : ∃ C : ℝ, ∀ i, ‖z i‖ * (weight i)^k ≤ C := by
        obtain ⟨C,hC⟩ := hr k
        refine ⟨C, fun i ↦ ?_⟩
        simpa only [z, w, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ha _),
          σ.apply_symm_apply] using hC (σ.symm i)
      have H := synth z hrap
      with_reducible refine H.elim fun x hx ↦ ?_
      obtain ⟨q', _, hq'⟩ := habs q _hq
      obtain ⟨hs, hsum⟩ := hq' x
      refine ⟨q' x, fun n ↦ ?_⟩
      have hl := (hs.le_tsum n (fun _ _ ↦ apply_nonneg _ _)).trans hsum
      change q (d (σ n) x • v (σ n)) ≤ q' x at hl
      rw [← huv, hx, map_smul_eq_mul] at hl
      simpa only [z, value, σ.symm_apply_apply, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ha _)] using hl)
  obtain ⟨C,N,hC,h⟩ := hp
  exact ⟨C,N,hC,fun i ↦ by simpa only [value, w, σ.apply_symm_apply] using h (σ.symm i)⟩

end

section

omit hT hdis hsat hPic hp hp₀ hχ

local notation "raw(" h ", " K ", " χ ")" =>
  (sLocalPWCompactTests h K ⊓ Z₀(T)).map (q(T, χ))

/-- Inserted, compactly supported zero-moment Fourier tests span the whole
zero-moment space modulo the selected principal value. -/
private theorem sLocalPW_compact_tests_mod_pv (h : S ⊆ T) (hPic : PicTrivial)
    (ω : PontryaginDual C₁) (hu : NormOneCharacterUnramifiedOutside ω S)
    (χ : PontryaginDual J₁(T)) (hχ : χ = descend(h, ω, hu))
    (R : Finset V) (hRT : R ⊆ T) (hR : Disjoint S R) :
    H₀(χ) ≤ raw(h, Set.univ, χ) ⊔ (H₀(χ)).map (PV(hRT, χ)) := by
  classical
  let U := raw(h, Set.univ, χ)
  let Q := (q(T, χ)).comp (Π(h))
  have memU (f : B(S)) (hc : HasCompactSupport (sAdeleSchwartzFourier f).val)
      (hz : f ∈ Z₀(S)) : Q f ∈ U := Submodule.mem_map_of_mem
    ⟨(mem_sLocalPWCompactTests h univ _).mpr ⟨f, rfl, hc, fun _ _ ↦ Set.mem_univ _⟩,
      (sLocalAbsolutePW_insert_polar h f).mpr hz⟩
  change H₀(χ) ≤ U ⊔ (H₀(χ)).map (PV(hRT, χ))
  induction R using Finset.induction_on with
  | empty =>
    rw [sLocalAbsolutePW_pv_empty hRT χ, Submodule.map_id]
    exact le_sup_right
  | @insert v R hv ih =>
    let hR' := (Finset.subset_insert v R).trans hRT
    let hvT := hRT (Finset.mem_insert_self v R)
    let h₁ := Finset.singleton_subset_iff.mpr hvT
    let P := PV(h₁, χ)
    have hvS : v ∉ S := Finset.disjoint_right.mp hR (Finset.mem_insert_self _ _)
    obtain ⟨u, r, c, hr, ha, hf, hP⟩ := sLocalPW_singleton_dilation h ⟨v, hvT⟩ hvS h₁ χ
    have hmap : U.map P ≤ U := by
      apply Submodule.map_le_iff_le_comap.mpr
      rintro _ ⟨z, ⟨hz, hz₀⟩, rfl⟩
      obtain ⟨f, rfl, hc, _⟩ := (mem_sLocalPWCompactTests h univ z).mp hz
      have Hf := (sLocalAbsolutePW_insert_polar h f).mp hz₀
      let t := schwartzBruhatUnitTranslate u⁻¹ f
      have ht : schwartzBruhatUnitTranslate u t = f := by
        apply Subtype.ext
        funext x
        rw [show x = Multiplicative.ofAdd x.toAdd from rfl, schwartzBruhatUnitTranslate_apply,
          schwartzBruhatUnitTranslate_apply, ← mul_assoc]
        simp
      have he := hP t
      change Q (t - c • schwartzBruhatUnitTranslate u t) = -c • P (Q (schwartzBruhatUnitTranslate u t)) at he
      rw [ht, map_sub, map_smul] at he
      change P (Q f) ∈ U
      by_cases h₀ : c = 0
      · have H := hP f
        simp only [h₀, zero_smul, sub_zero, neg_zero] at H
        rw [show Q f = 0 from H, map_zero]
        exact U.zero_mem
      · apply (U.smul_mem_iff (neg_ne_zero.mpr h₀)).mp
        rw [← he]
        have suppt := sLocalPW_translate_supported u⁻¹ f (K := univ) (L := univ)
          ⟨hc, fun _ _ ↦ Set.mem_univ _⟩ (fun _ _ ↦ Set.mem_univ _)
        exact U.sub_mem (memU t suppt.1 (sLocalAbsolutePW_unitTranslate_polar u⁻¹ f Hf))
          (U.smul_mem c (memU f hc Hf))
    have hs : H₀(χ) ≤ U ⊔ (H₀(χ)).map P := by
      rintro _ ⟨f, hf₀, rfl⟩
      obtain ⟨g, hg, hg₀⟩ := sLocalAbsolutePW_exists_insert_rep h hPic ω hu χ hχ f
      obtain ⟨k, a, hk, hcomp, hpol, he⟩ := sLocalPW_dilation_compact_remainder u r hr ha hf c g (hg₀ hf₀)
      have he' : q(T, χ) f = Q k + (-c) • P (Q (schwartzBruhatUnitTranslate u a)) := by
        calc q(T, χ) f = Q g := hg.symm
             _ = _ := by rw [he, map_add, hP]
      rw [he']
      refine Submodule.add_mem_sup (memU k hcomp hk) (Submodule.smul_mem _ _ ?_)
      exact ⟨Q (schwartzBruhatUnitTranslate u a), Submodule.mem_map_of_mem
        ((sLocalAbsolutePW_insert_polar h _).mpr (sLocalAbsolutePW_unitTranslate_polar u _ hpol)), rfl⟩
    have hrest := Submodule.map_mono (f := P) (ih hR' (hR.mono_right (Finset.subset_insert _ _)))
    rw [Submodule.map_sup] at hrest
    rw [sLocalAbsolutePW_pv_insert R v hv hRT χ, Submodule.map_comp]
    exact hs.trans (sup_le le_sup_left (hrest.trans (sup_le_sup_right hmap _)))

private theorem sLocalPW_raw_reduction_at_level (hST : S ⊆ T)
    (p : Vℚ) (χ : PontryaginDual J₁(T)) (B b : ℝ) (hb : 0 < b)
    (hB : H₀(χ) ≤ raw(hST, sLocalPWBox S B, χ) ⊔ Rₚ₀(p, χ)) :
    H₀(χ) ≤ raw(hST, sLocalPWBox S b, χ) ⊔ Rₚ₀(p, χ) := by
  obtain ⟨u, hu⟩ := sLocalPW_box_compression (F := F) (S := S) B b hb
  obtain ⟨g, _, hg⟩ := sLocalPW_raw_box_action_of_unit hST χ u
  let A := A(T, χ)
  intro x hx
  obtain ⟨w, hw, r, hr, he⟩ := Submodule.mem_sup.mp (hB (sLocalPW_polar_action χ g⁻¹ x hx))
  have hr' : A g r ∈ Rₚ₀(p, χ) := by
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hr
    rw [← sLocalPW_principalValue_diagram_comm (sLocalPrimaryPlaces_subset T p) χ g y]
    exact Submodule.mem_map_of_mem (sLocalPW_polar_action χ g y hy)
  have hundo : A g (A g⁻¹ x) = x := by
    change (A g * A g⁻¹) x = x
    rw [← map_mul, mul_inv_cancel, map_one]
    rfl
  refine Submodule.mem_sup.mpr ⟨A g w, hg B b hu w hw, A g r, hr', ?_⟩
  rw [← map_add, he, hundo]

/-- One of a countable family of continuous linear maps from Fréchet spaces
whose images cover a Fréchet space is surjective. -/
private theorem sLocalPW_surjective_stage {ι E : Type*} [Countable ι]
    [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℂ E] {X : ι → Type*} [∀ i, AddCommGroup (X i)] [∀ i, Module ℂ (X i)]
    [∀ i, TopologicalSpace (X i)] [∀ i, IsTopologicalAddGroup (X i)] [∀ i, ContinuousSMul ℂ (X i)]
    (hE : IsFrechetTVS E) (hX : ∀ i, IsFrechetTVS (X i)) (L : ∀ i, X i →L[ℂ] E)
    (hc : ∀ x, ∃ i, x ∈ Set.range (L i)) : ∃ i, Surjective (L i) := by
  let : TopologicalSpace.MetrizableSpace E := hE.choose_spec.2.1
  let : UniformSpace E := IsTopologicalAddGroup.rightUniformSpace E
  let : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
  let : CompleteSpace E := hE.choose_spec.2.2
  have : (uniformity E).IsCountablyGenerated := by
    rw [uniformity_eq_comap_nhds_zero E]; infer_instance
  have : BaireSpace E := by let := UniformSpace.metricSpace E; infer_instance
  obtain ⟨i, hi⟩ : ∃ i, ¬ IsMeagre (Set.range (L i)) := by
    by_contra! hm
    have he : ⋃ i, Set.range (L i) = univ := eq_univ_of_forall fun x ↦ mem_iUnion.mpr (hc x)
    exact not_isMeagre_of_isOpen isOpen_univ univ_nonempty (he ▸ isMeagre_iUnion hm)
  let : TopologicalSpace.MetrizableSpace (X i) := (hX i).choose_spec.2.1
  let : UniformSpace (X i) := IsTopologicalAddGroup.rightUniformSpace (X i)
  let : IsUniformAddGroup (X i) := isUniformAddGroup_of_addCommGroup
  let : CompleteSpace (X i) := (hX i).choose_spec.2.2
  have ho := (isOpenMap_of_not_isMeagre_range (L i) hi).isOpen_range
  exact ⟨i, LinearMap.range_eq_top.mp (Submodule.eq_top_of_nonempty_interior' _
    (ho.interior_eq ▸ range_nonempty _))⟩

private theorem sLocalPW_common_stage_of_cover {A E : Type*} [AddCommGroup A] [Module ℂ A] [TopologicalSpace A]
    [IsTopologicalAddGroup A] [ContinuousSMul ℂ A]
    {X : ℕ → Type*} [∀ i, AddCommGroup (X i)] [∀ i, Module ℂ (X i)] [∀ i, TopologicalSpace (X i)]
    [∀ i, IsTopologicalAddGroup (X i)] [∀ i, ContinuousSMul ℂ (X i)]
    [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℂ E]
    (J : ∀ n, X n →L[ℂ] A) (hX : ∀ n, IsFrechetTVS (X n))
    (exhaustive : ∀ f : A, ∃ n, ∃ z : X n, J n z = f)
    (H R : Submodule ℂ E) (B : A →L[ℂ] E) (U : ℕ → Submodule ℂ (A))
    (hQ : IsFrechetTVS (H ⧸ R.comap H.subtype)) (hU : ∀ n, IsClosed (U n : Set (A)))
    (hM : ∀ n, ∀ f ∈ U n, B f ∈ H)
    (cover : ∀ x ∈ H, ∃ n, ∃ f ∈ U n, x - B f ∈ R) :
    ∃ n, ∀ x ∈ H, ∃ f ∈ U n, x - B f ∈ R := by
  let N := R.comap H.subtype
  let D (i : ℕ × ℕ) := (U i.2).comap (J i.1).toLinearMap
  have hD (i : ℕ × ℕ) : IsFrechetTVS (D i) := isFrechetTVS_of_closedEmbedding (D i).subtypeL
    ((D i).isClosedEmbedding_subtypeL ((hU i.2).preimage (J i.1).continuous)) (hX i.1)
  let test (i : ℕ × ℕ) := (J i.1).comp (D i).subtypeL
  let L (i : ℕ × ℕ) := N.mkQL.comp ((B.comp (test i)).codRestrict H fun z ↦ hM i.2 _ z.property)
  have hc (z : H ⧸ N) : ∃ i, z ∈ Set.range (L i) := by
    let w := (N.mkQ_surjective z).choose
    have hw : N.mkQ w = z := (N.mkQ_surjective z).choose_spec
    have hc₀ := cover w.val w.property
    let m := hc₀.choose
    let f := hc₀.choose_spec.choose
    have hf : f ∈ U m := hc₀.choose_spec.choose_spec.1
    have hr : w.val - B f ∈ R := hc₀.choose_spec.choose_spec.2
    have hu₀ := exhaustive f
    let n := hu₀.choose
    let u : X n := hu₀.choose_spec.choose
    have hu : J n u = f := hu₀.choose_spec.choose_spec
    have hm : u ∈ D (n,m) := by
      change J n u ∈ U m
      exact (congrArg (fun g : A ↦ g ∈ U m) hu).mpr hf
    let v : D (n,m) := ⟨u,hm⟩
    refine ⟨(n,m), v, Eq.trans ?_ hw⟩
    apply (Submodule.Quotient.eq N).mpr
    change B (J n u) - w.val ∈ R
    rw [show J n u = f from hu]
    simpa only [neg_sub] using R.neg_mem hr
  have hBaire := sLocalPW_surjective_stage hQ hD L hc
  let i := hBaire.choose
  refine ⟨i.2, fun x hx ↦ ?_⟩
  have hz₀ := hBaire.choose_spec (N.mkQ ⟨x, hx⟩)
  let z := hz₀.choose
  have hz : L i z = N.mkQ ⟨x,hx⟩ := hz₀.choose_spec
  exact ⟨test i z, z.property, (Submodule.Quotient.eq N).mp hz.symm⟩

/-- If every coset has a Schwartz–Bruhat representative in one of a countable
family of closed test subspaces, a single subspace represents every coset. -/
private theorem sLocalPW_common_test_stage {G E : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℂ E]
    (H R : Submodule ℂ E) (B : SchwartzBruhat G →L[ℂ] E) (U : ℕ → Submodule ℂ (SchwartzBruhat G))
    (hQ : IsFrechetTVS (H ⧸ R.comap H.subtype)) (hU : ∀ n, IsClosed (U n : Set (SchwartzBruhat G)))
    (hM : ∀ n, ∀ f ∈ U n, B f ∈ H)
    (cover : ∀ x ∈ H, ∃ n, ∃ f ∈ U n, x - B f ∈ R) :
    ∃ n, ∀ x ∈ H, ∃ f ∈ U n, x - B f ∈ R := by
  obtain ⟨a, e, j, hj⟩ := schwartzBruhat_exists_cofinal_system (G := G)
  let J (n : ℕ) : SchwartzBruhatStage (e n) →L[ℂ] SchwartzBruhat G := schwartzBruhatStageCLM (a n) (e n)
  have hX (n : ℕ) : IsFrechetTVS (SchwartzBruhatStage (e n)) := elementarySchwartz_isFrechet
  have hex : ∀ f : SchwartzBruhat G, ∃ n, ∃ z : SchwartzBruhatStage (e n), J n z = f :=
    hj.2.2.2.2.exhaustive
  exact sLocalPW_common_stage_of_cover (E := E) (A := SchwartzBruhat G)
    (X := fun n ↦ SchwartzBruhatStage (e n)) J hX hex H R B U hQ hU hM cover

/-- The actual base tests supported in a fixed closed box, with both moments
zero, form a closed subspace of the test space. -/
private theorem sLocalPW_closed_test_box (b : ℝ) :
    ∃ U : Submodule ℂ (B(S)), IsClosed (U : Set (B(S))) ∧
      ∀ f : B(S), f ∈ U ↔ inBand(sLocalPWBox S b, f) ∧ f ∈ Z₀(S) := by
  let : T2Space (Multiplicative (SAdeleRing F S)) := inferInstanceAs
    (T2Space (((w : InfinitePlace F) → w.Completion) × ((v : S) → v.val.adicCompletion F)))
  obtain ⟨L, hL⟩ := sLocal_fourier_continuousLinear (F := F) (S := S)
  let K := sLocalPWBox S b
  let C := Multiplicative.toAdd ⁻¹' K
  have hC : IsCompact C := isCompact_sLocalPWBox (F := F) (S := S) b
  let eval (x : Multiplicative (SAdeleRing F S)) : B(S) →L[ℂ] ℂ :=
    ⟨(LinearMap.proj x).comp (schwartzBruhatSubmodule _).subtype, continuous_schwartzBruhat_eval x⟩
  let D := ⨅ x : {x // x ∉ C}, ((eval x.val).comp L).ker
  let M : B(S) →L[ℂ] ℂ × ℂ := ⟨(sAdelePolarValues_isLinear (F := F) (S := S)).mk' _, sLocalPW_moments_continuous S⟩
  have hD : IsClosed (D : Set (B(S))) := by
    dsimp only [D]
    rw [Submodule.coe_iInf]
    exact isClosed_iInter fun x ↦ ((eval x.val).comp L).isClosed_ker
  refine ⟨D ⊓ M.ker, hD.inter M.isClosed_ker, fun f ↦ ?_⟩
  change (f ∈ D ∧ f ∈ Z₀(S)) ↔ _
  apply and_congr_left
  intro _
  rw [show f ∈ D ↔ ∀ x : {x // x ∉ C}, L f x.val = 0 from Submodule.mem_iInf _]
  constructor
  · intro hz
    have hsub : tsupport (sAdeleSchwartzFourier f).val ⊆ C := by
      refine closure_minimal (fun x hx ↦ ?_) hC.isClosed
      by_contra h
      exact hx ((hL f) ▸ hz ⟨x, h⟩)
    exact ⟨hC.of_isClosed_subset (isClosed_tsupport _) hsub, hsub⟩
  · intro hf x
    rw [hL]
    exact image_eq_zero_of_notMem_tsupport fun h ↦ x.property (hf.2 h)

private theorem sLocalPW_mem_raw_sup (h : S ⊆ T) (p : Vℚ) (χ : PontryaginDual J₁(T))
    (K : Set (SAdeleRing F S)) (x : Θ(T, χ)) :
    x ∈ raw(h, K, χ) ⊔ Rₚ₀(p, χ) ↔ ∃ f : B(S), inBand(K, f) ∧ f ∈ Z₀(S) ∧
      x - q(T, χ) (Π(h) f) ∈ Rₚ₀(p, χ) := by
  constructor
  · intro hx
    obtain ⟨y, hy, r, hr, hyr⟩ := Submodule.mem_sup.mp hx
    obtain ⟨g, ⟨hg, hg₀⟩, rfl⟩ := Submodule.mem_map.mp hy
    obtain ⟨f, rfl, hf⟩ := (mem_sLocalPWCompactTests h K g).mp hg
    refine ⟨f, hf, (sLocalAbsolutePW_insert_polar h _).mp hg₀, ?_⟩
    have he : x - q(T, χ) (Π(h) f) = r := by rw [← hyr]; abel
    exact he.symm ▸ hr
  · rintro ⟨f, hf, hf₀, hr⟩
    have hm : q(T, χ) (Π(h) f) ∈ raw(h, K, χ) := Submodule.mem_map_of_mem
      ⟨(mem_sLocalPWCompactTests h K _).mpr ⟨f, rfl, hf⟩, (sLocalAbsolutePW_insert_polar h _).mpr hf₀⟩
    exact Submodule.mem_sup.mpr ⟨_, hm, _, hr, by abel⟩

/-- At one common radius the actual compact Fourier tests represent every
class of the zero-moment quotient. Apply Baire to the support-constrained
subspaces of the countable Schwartz–Bruhat stages. -/
private theorem sLocalPW_fixed_supported_radius (h : S ⊆ T) (p : Vℚ) (χ : PontryaginDual J₁(T))
    (hgen : H₀(χ) ≤ raw(h, Set.univ, χ) ⊔ Rₚ₀(p, χ)) :
    ∃ b : ℝ, H₀(χ) ≤ raw(h, sLocalPWBox S b, χ) ⊔ Rₚ₀(p, χ) := by
  let H := H₀(χ)
  let R := Rₚ₀(p, χ)
  let N := R.comap H.subtype
  have hFH := isFrechetTVS_of_closedEmbedding H.subtypeL
    (H.isClosedEmbedding_subtypeL (sLocalPW_zeroMoment_isClosed χ)) (sLocalHomogeneousThetaSpace_frechet χ)
  have hR := (sLocalHomogeneousThetaPrincipalValue_isClosedEmbedding (sLocalPrimaryPlaces_subset T p) χ).isClosedMap
    (H : Set (Θ(T, χ))) (sLocalPW_zeroMoment_isClosed χ)
  have hQ : IsFrechetTVS (H ⧸ N) := isFrechetTVS_quotient hFH N (hR.preimage continuous_subtype_val)
  let (v : S) : ProperSpace (v.val.adicCompletion F) := properSpace_adicCompletion v.val
  let (w : InfinitePlace F) : SecondCountableTopology w.Completion :=
    (InfinitePlace.Completion.isometry_extensionEmbedding w).isEmbedding.secondCountableTopology
  let : LocallyCompactSpace (Multiplicative (SAdeleRing F S)) :=
    inferInstanceAs (LocallyCompactSpace (((w : InfinitePlace F) → w.Completion) × ((v : S) → v.val.adicCompletion F)))
  let : T2Space (Multiplicative (SAdeleRing F S)) :=
    inferInstanceAs (T2Space (((w : InfinitePlace F) → w.Completion) × ((v : S) → v.val.adicCompletion F)))
  let : SecondCountableTopology (Multiplicative (SAdeleRing F S)) :=
    inferInstanceAs (SecondCountableTopology (((w : InfinitePlace F) → w.Completion) × ((v : S) → v.val.adicCompletion F)))
  let b (n : ℕ) : ℝ := n+1
  have ht (n : ℕ) := sLocalPW_closed_test_box (F := F) (S := S) (b n)
  let U (n : ℕ) := (ht n).choose
  have hU (n : ℕ) : IsClosed (U n : Set (B(S))) := (ht n).choose_spec.1
  have hm (n : ℕ) := (ht n).choose_spec.2
  let I : B(S) →L[ℂ] B(T) := ⟨Π(h), (sAdeleSchwartzTransition_isEmbedding F h).continuous⟩
  let Q := (sLocalHomogeneousAdelicTheta F T χ).ker.mkQL.comp I
  have hM (n : ℕ) (f : B(S)) (hf : f ∈ U n) : Q f ∈ H := by
    change q(T, χ) (Π(h) f) ∈ (Z₀(T)).map (q(T, χ))
    exact ⟨Π(h) f, (sLocalAbsolutePW_insert_polar h _).mpr ((hm n f).mp hf).2, rfl⟩
  have cover (x : Θ(T, χ)) (hx : x ∈ H) : ∃ n, ∃ f ∈ U n, x - Q f ∈ R := by
    have hrep := (sLocalPW_mem_raw_sup h p χ univ x).mp (hgen hx)
    let g := hrep.choose
    have hcomp := hrep.choose_spec.1.1
    have hzero := hrep.choose_spec.2.1
    have hrem := hrep.choose_spec.2.2
    obtain ⟨B, _, hB⟩ := sLocalAbsolutePW_compact_box hcomp
    obtain ⟨m, hmB⟩ := exists_nat_gt B
    have hBm : B ≤ b m := hmB.le.trans (le_add_of_nonneg_right zero_le_one)
    have hgB : inBand(sLocalPWBox S (b m), g) := ⟨hcomp, fun z hz ↦
      ⟨fun w ↦ ((hB hz).1 w).trans hBm, fun w ↦ ((hB hz).2 w).trans hBm⟩⟩
    exact ⟨m, g, (hm m _).mpr ⟨hgB, hzero⟩, hrem⟩
  have hcommon := sLocalPW_common_test_stage H R Q U hQ hU hM cover
  let n := hcommon.choose
  refine ⟨b n, fun x hx ↦ ?_⟩
  have hf := hcommon.choose_spec x hx
  apply (sLocalPW_mem_raw_sup h p χ _ x).mpr
  exact ⟨hf.choose, ((hm n _).mp hf.choose_spec.1).1, ((hm n _).mp hf.choose_spec.1).2, hf.choose_spec.2⟩

private theorem sLocalPW_small_box (b : ℝ) (hb : 0 < b) (K : Set (SAdeleRing F S))
    (hK : K = sLocalPWBox S b ∨ K = sLocalPWProductRegion S b) :
    ∃ B > (0 : ℝ), sLocalPWBox S B ⊆ K := by
  rcases hK with rfl | rfl
  · exact ⟨b, hb, Subset.rfl⟩
  let X := min 1 b
  have hX : 0 < X := lt_min one_pos hb
  refine ⟨X, hX, fun x hx ↦ ?_⟩
  have hcount : 1 ≤ count(S) := by have := Fintype.card_pos (α := InfinitePlace F); omega
  have hXb : X ^ count(S) ≤ b :=
    (pow_le_pow_of_le_one hX.le (min_le_left _ _) hcount).trans (by simpa only [pow_one] using (show X ≤ b from min_le_right _ _))
  have ha : (∏ w : InfinitePlace F, ‖x.1 w‖ ^ w.mult) ≤ X ^ Fintype.card (InfinitePlace F) := by
    simpa only [Finset.prod_const, Finset.card_univ] using
      (Finset.prod_le_prod₀ (s := Finset.univ) (g := fun _ : InfinitePlace F ↦ X)
        (fun w _ ↦ pow_nonneg (norm_nonneg (x.1 w)) w.mult) (fun w _ ↦ hx.1 w))
  have hf : (∏ v : S, ‖x.2 v‖) ≤ X ^ S.card := by
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_coe] using
      (Finset.prod_le_prod₀ (s := Finset.univ) (g := fun _ : S ↦ X)
        (fun v _ ↦ norm_nonneg (x.2 v)) (fun v _ ↦ hx.2 v))
  apply le_trans _ hXb
  change _ * _ ≤ X ^ count(S)
  rw [pow_add]
  exact mul_le_mul ha hf (Finset.prod_nonneg fun v _ ↦ norm_nonneg (x.2 v))
    (pow_nonneg hX.le _)

/-- On each finite block replacing the rows by a triangular family with
nonzero diagonal preserves the existence of coordinate vectors. -/
private theorem sLocalPW_triangular_vectors {I E C : Type*} [AddCommGroup E] [Module ℂ E]
    [DecidableEq I] (center : I → C) (order : I → ℕ)
    (d a : I → E →ₗ[ℂ] ℂ) (u : I → E)
    (hu : ∀ i j, d i (u j) = if i = j then 1 else 0)
    (hfin : ∀ j, Finite {i : I // center i = center j})
    (hl : ∀ i x, (∀ l, center l = center i → order l < order i → d l x = 0) →
      (a i x = 0 ↔ d i x = 0)) (j : I) :
    ∃ x : E, ∀ i, a i x = if i = j then 1 else 0 := by
  classical
  let B := {i : I // center i = center j}
  have : Finite B := hfin j
  letI := Fintype.ofFinite B
  let lift : (B → ℂ) →ₗ[ℂ] E := ∑ i : B, (LinearMap.proj i).smulRight (u i.val)
  have hV (i : I) (b : B → ℂ) :
      d i (lift b) = if h : center i = center j then b ⟨i,h⟩ else 0 := by
    change d i ((∑ l : B, (LinearMap.proj l).smulRight (u l.val)) b) = _
    simp only [LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply, map_sum,
      map_smul, RingHom.id_apply, hu, smul_eq_mul, mul_ite, mul_one, mul_zero]
    split
    · rename_i h
      rw [Finset.sum_eq_single (⟨i,h⟩ : B)]
      · simp
      · intro k _ hk
        exact ite_eq_right fun he ↦ hk (Subtype.ext he.symm)
      · simp
    · rename_i h
      exact Finset.sum_eq_zero fun k _ ↦ ite_eq_right (fun he : i = k.val ↦ h ((congrArg center he).trans k.property))
  let M : (B → ℂ) →ₗ[ℂ] (B → ℂ) := LinearMap.pi fun i : B ↦ (a i.val).comp lift
  have hinj : Injective M := by
    apply (injective_iff_map_eq_zero M).mpr
    intro b hb
    have hz (n : ℕ) : ∀ i : B, order i.val = n → b i = 0 := by
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro i hi
        have hlower (l : I) (hc : center l = center i.val) (ho : order l < order i.val) :
            d l (lift b) = 0 := by
          rw [hV, dite_eq_left (hc.trans i.property)]
          exact ih _ (hi ▸ ho) _ rfl
        have hd := (hl _ _ hlower).mp (congrFun hb i)
        simpa only [hV, dite_eq_left i.property] using hd
    exact funext fun i ↦ hz _ i rfl
  let z : B := ⟨j,rfl⟩
  obtain ⟨b,hb⟩ := (LinearMap.injective_iff_surjective.mp hinj) (Pi.single z 1)
  refine ⟨lift b, fun i ↦ ?_⟩
  by_cases hi : center i = center j
  · have h := congrFun hb (⟨i,hi⟩ : B)
    change a i (lift b) = (Pi.single z (1 : ℂ) : B → ℂ) ⟨i,hi⟩ at h
    by_cases he : i = j
    · subst i; simpa [z] using h
    · have hne : (⟨i,hi⟩ : B) ≠ z := fun h ↦ he (congrArg Subtype.val h)
      simpa [Pi.single_apply, hne, he] using h
  · rw [ite_eq_right (fun he ↦ hi (congrArg center he))]
    apply (hl i _ (fun l h _ ↦ (hV l b).trans (dite_eq_right (fun he ↦ hi (h.symm.trans he))))).mpr
    exact (hV i b).trans (dite_eq_right hi)

end

section

omit hT hdis hsat hPic hp hp₀ hχ

local notation "pairJet(" c ", " n ", " f ")" =>
  iteratedDeriv n (fun z : ℂ ↦ sLocalIdelicZFunction (sAdeleSchwartzFourier f)
      (dualQuasiCharacter (m(T)) (isProperMap_sIdeleQuotientNorm F T).continuous (twistAt(c, z)))) 0

/-- On a level quotient the Laurent row is the convolution with the
factorial-normalized Fourier coordinates. At the trivial center, the first
Fourier moment vanishes and the factorials start at one. -/
private theorem sLocalPW_full_polar_row (p : Vℚ) (χ : PontryaginDual J₁(T))
    (W : Submodule ℂ (Θ(T, χ))) (hW : W ≤ H₀(χ)) (i : Iₚ(p, χ))
    (zero : ∀ (f : B(T)), f ∈ Z₀(T) → (sLocalPrimaryPlaces T p).Nonempty →
      pairJet((1 : QuasiCharacter J(T)), 0, f) = 0)
    (x : SLocalPWOrbitalQuotient χ p W) :
    let c := i.val.1
    let m := sLocalRhoPoleOrder c
    let r := sLocalFinitePoleMultiplicity (sLocalPrimaryPlaces T p) c
    let t : ℕ := if c = 1 then 1 else 0
    let C := fun l : ℕ ↦ complexResidue (fun z : ℂ ↦ sLocalRhoFactor (twistAt(c, z)) *
      z ^ ((m : ℤ) - (l : ℤ) - 1)) 0
    let d := fun k : ℕ ↦ if h : k < r then
      sLocalPWOrbitalFourierJet W hW ⟨(c,k), i.property.1, h⟩ x else 0
    sLocalPWOrbitalPrincipalPart W hW i x =
      ∑ l ∈ Finset.range (i.val.2+1), C l * (d (i.val.2-l) / ((i.val.2-l+t).factorial : ℂ)) := by
  classical
  let N := (Rₚ₀(p, χ)).comap W.subtype
  obtain ⟨y, rfl⟩ := N.mkQ_surjective x
  intro c m r t C d
  obtain ⟨f, hf, hfy⟩ := Submodule.mem_map.mp (hW y.property)
  let j := i.val.2
  let n := j+t
  have hj : j < r := i.property.2
  have hn : n ≤ r := by dsimp only [n,t]; split <;> omega
  have hnm := hn.trans (sLocalPrincipalValue_multiplicity_le (sLocalPrimaryPlaces T p) c)
  have hm : 0 < m := ((Nat.zero_le _).trans_lt hj).trans_le (sLocalPrincipalValue_multiplicity_le _ c)
  have hjet (k : ℕ) (hk : k ≤ j) : d k = pairJet(c, k+t, f) := by
    let i₀ : Iₚ(p,χ) := ⟨(c,k), i.property.1, hk.trans_lt hj⟩
    have hd := (sLocalPWOrbitalCoordinates_mk W hW i₀ y f hf hfy).1
    dsimp only [d]
    rw [dite_eq_left (hk.trans_lt hj)]
    exact hd
  have hrow := sLocalPrincipalPartCoeff_lower_formula c f (m - n) hm (Nat.sub_le _ _)
  change sLocalPrincipalPartCoeff c (m-n) f = ∑ l ∈ Finset.range (m-(m-n)+1), C l *
    (pairJet(c, m-(m-n)-l, f) / ((m-(m-n)-l).factorial : ℂ)) at hrow
  rw [show m-(m-n) = n by omega] at hrow
  have he := (sLocalPWOrbitalCoordinates_mk W hW i y f hf hfy).2
  rw [he]
  have hc : (-(m-n : ℕ) : ℤ) = -(m : ℤ) + n := by rw [Nat.cast_sub hnm]; ring
  change sLocalZLaurentCoeff f c (-(m : ℤ) + n) = _
  rw [← hc]
  apply hrow.trans
  by_cases hi : c = 1
  · have ht : t = 1 := ite_eq_left hi
    have hn' : n = j+1 := congrArg (j+·) ht
    have hp : (sLocalPrimaryPlaces T p).Nonempty := by
      have hrc : r = (sLocalPrimaryPlaces T p).card := by
        change sLocalFinitePoleMultiplicity (sLocalPrimaryPlaces T p) c = _
        rw [hi]
        exact sLocalFinitePoleMultiplicity_one _ (sLocalPrimaryPlaces_subset T p)
      exact Finset.card_pos.mp (hrc ▸ (Nat.zero_le j).trans_lt hj)
    have hz : pairJet(c, 0, f) = 0 := hi.symm ▸ zero f hf hp
    rw [hn', Finset.sum_range_succ, Nat.sub_self, hz, zero_div, mul_zero, add_zero]
    apply Finset.sum_congr rfl
    intro l hl
    have hlj := Finset.mem_range.mp hl
    have hsub : j+1-l = j-l+t := by omega
    rw [hsub, ← hjet (j-l) (Nat.sub_le ..)]
  · have ht : t = 0 := ite_eq_right hi
    have hn' : n = j := by simp only [n, ht, add_zero]
    rw [hn']
    apply Finset.sum_congr rfl
    intro l _
    rw [hjet (j-l) (Nat.sub_le ..), ht, add_zero]

private theorem sLocalPW_laurent_bound_height_iff (p : Vℚ) (χ : PontryaginDual J₁(T)) :
    let coeff := fun (c : QuasiCharacter J(T)) (l : ℕ) ↦
      complexResidue (fun z : ℂ ↦ sLocalRhoFactor (twistAt(c,z)) *
        z ^ ((sLocalRhoPoleOrder c : ℤ) - (l : ℤ) - 1)) 0
    sLocalPWOrbitalPolarBound p χ ↔ ∃ (d : ℕ) (C : ℝ), 0 < C ∧ ∀ i : Iₚ(p,χ), i.val.2 ≠ 0 →
      ‖coeff i.val.1 i.val.2‖ ≤ C * (1 + ‖height(i.val.1)‖)^d * ‖coeff i.val.1 0‖ := by
  intro coeff
  constructor
  · intro h
    obtain ⟨η,hη⟩ := sLocalPW_orbital_height_chart χ p
    obtain ⟨d,C,hC,hb⟩ := h η
    refine ⟨d,C,hC,fun i hi ↦ ?_⟩
    obtain ⟨y,hy,ht⟩ := hη i
    rw [ht]
    exact hb i _ hi hy
  · rintro ⟨d,C,hC,hb⟩ η
    let τ := (sIdeleQuotientNorm_exists_section F T).choose
    let η' : QuasiCharacter J(T) := (circleToComplex).comp η
    let a := height(η')
    have ha := (existsUnique_complexPower (η'.comp τ)).exists.choose_spec
    refine ⟨d,C * (1 + ‖a‖)^d, mul_pos hC (pow_pos (by positivity) d), fun i s hi he ↦ ?_⟩
    have ht : height(i.val.1) = a + s := by
      apply (existsUnique_complexPower (i.val.1.comp τ)).unique (existsUnique_complexPower _).exists.choose_spec
      intro u
      change i.val.1 (τ u) = _
      rw [he]
      change (η (τ u) : ℂ) * (((m(T) (τ u)).val : ℝ) : ℂ) ^ s = ((u.val : ℝ) : ℂ) ^ (a + s)
      have hτ := (sIdeleQuotientNorm_exists_section F T).choose_spec u
      have hη : (η (τ u) : ℂ) = ((u.val : ℝ) : ℂ) ^ a := ha u
      have hu : ((u.val : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (NNReal.coe_ne_zero.mpr u.ne_zero)
      rw [hτ, hη, Complex.cpow_add _ _ hu]
    have hnorm : 1 + ‖height(i.val.1)‖ ≤ (1 + ‖a‖) * (1 + ‖s‖) := by
      rw [ht]
      nlinarith [norm_add_le a s, mul_nonneg (norm_nonneg a) (norm_nonneg s)]
    have hpow := pow_le_pow_left₀ (by positivity) hnorm d
    rw [mul_pow] at hpow
    calc
      _ ≤ C * (1 + ‖height(i.val.1)‖)^d * ‖coeff i.val.1 0‖ := hb i hi
      _ ≤ C * ((1 + ‖a‖)^d * (1 + ‖s‖)^d) * ‖coeff i.val.1 0‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hC.le) (norm_nonneg _)
      _ = _ := by ring

/-- Testing the j-th polar projection on the first Fourier coordinate reads
off the ratio of the j-th Laurent coefficient to the leading coefficient. -/
private theorem sLocalPW_projection_ratio {E : Type*} [AddCommGroup E] [Module ℂ E]
    (r j t : ℕ) (ht : t.factorial = 1) (hj : j < r) (d b : ℕ → E →ₗ[ℂ] ℂ) (C : ℕ → ℂ) (hC : C 0 ≠ 0)
    (hrow : ∀ k < r, ∀ y, b k y = ∑ l ∈ Finset.range (k+1), C l *
      (d (k-l) y / ((k-l+t).factorial : ℂ)))
    (v x : E) (hv : ∀ k < r, b k v = if k = j then 1 else 0)
    (hx : ∀ k < r, d k x = if k = 0 then d 0 x else 0) :
    d j (b j x • v) = ((j+t).factorial : ℂ) * (C j / C 0) * d 0 x := by
  have leading (k : ℕ) (hk : k < r) (hl : ∀ m < k, d m v = 0) :
      b k v = C 0 * (d k v / ((k+t).factorial : ℂ)) := by
    rw [hrow k hk, Finset.sum_range_succ', Finset.sum_eq_zero, zero_add, Nat.sub_zero]
    intro l hl'
    have hlk := Finset.mem_range.mp hl'
    rw [hl _ (by omega), zero_div, mul_zero]
  have hzero (n : ℕ) : n < j → d n v = 0 := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro h
      have he := leading n (h.trans hj) (fun k hk ↦ ih _ hk (hk.trans h))
      rw [hv n (h.trans hj), ite_eq_right h.ne] at he
      exact (div_eq_zero_iff.mp ((mul_eq_zero.mp he.symm).resolve_left hC)).resolve_right
        (Nat.cast_ne_zero.mpr (n+t).factorial_ne_zero)
  have hd := leading j hj hzero
  rw [hv j hj, ite_eq_left rfl] at hd
  have hb : b j x = C j * d 0 x := by
    rw [hrow j hj, Finset.sum_eq_single j, Nat.sub_self, Nat.zero_add, ht, Nat.cast_one, div_one]
    · intro l hl hne
      have hl' := Finset.mem_range.mp hl
      have hn : j - l ≠ 0 := by omega
      rw [hx _ (by omega), ite_eq_right hn, zero_div, mul_zero]
    · simp
  rw [map_smul, smul_eq_mul, hb]
  have hj' : ((j+t).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (j+t).factorial_ne_zero
  field_simp [hj'] at hd
  field_simp [hC]
  linear_combination - C j * d 0 x * hd

/-- The order-j diagonal projection of a Fourier order-zero vector bounds
the normalized Laurent coefficient at this center. -/
private theorem sLocalPW_block_ratio_bound {I E : Type*} [AddCommGroup E] [Module ℂ E]
    [DecidableEq I] (d b : I → E →ₗ[ℂ] ℂ) (u v : I → E)
    (hu : ∀ i j, b i (u j) = if i = j then 1 else 0)
    (hv : ∀ i j, d i (v j) = if i = j then 1 else 0)
    (r j t : ℕ) (hj : j < r) (ht : t.factorial = 1)
    (idx : ℕ → I) (hinj : ∀ a < r, ∀ b < r, idx a = idx b ↔ a = b)
    (C : ℕ → ℂ) (hC : C 0 ≠ 0)
    (hrow : ∀ k < r, ∀ x, b (idx k) x = ∑ l ∈ Finset.range (k+1), C l *
      (d (idx (k-l)) x / ((k-l+t).factorial : ℂ))) :
    ‖C j‖ ≤ ‖d (idx j) (b (idx j) (v (idx 0)) • u (idx j))‖ * ‖C 0‖ := by
  have h₀ : 0 < r := (Nat.zero_le j).trans_lt hj
  have he := sLocalPW_projection_ratio r j t ht hj (d ∘ idx) (b ∘ idx) C hC hrow
    (u (idx j)) (v (idx 0)) (fun k hk ↦ by simpa only [Function.comp_apply,hu,hinj k hk j hj])
    (fun k hk ↦ by simp only [Function.comp_apply,hv,hinj k hk 0 h₀,ite_true])
  simp only [Function.comp_apply,hv,ite_true,mul_one] at he
  rw [he, norm_mul, Complex.norm_natCast, norm_div, mul_assoc, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hC)]
  exact le_mul_of_one_le_left (norm_nonneg _) (by exact_mod_cast (j+t).factorial_pos)

private theorem sLocalPW_ordered_terms_tendsto_zero {E : Type*} [AddCommGroup E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] (u : ℕ → E) (x : E)
    (h : HasSum u x (SummationFilter.conditional ℕ)) : Tendsto u atTop (𝓝 0) := by
  let s (k : ℕ) := ∑ j ∈ Finset.range k, u j
  have ht : Tendsto s atTop (𝓝 x) := by
    rwa [HasSum, SummationFilter.conditional_filter_eq_map_range, tendsto_map'_iff] at h
  have hs := (ht.comp (tendsto_add_atTop_nat 1)).sub ht
  simpa only [s, Function.comp_def, Finset.sum_range_succ, add_sub_cancel_left, sub_self] using hs

private theorem sLocalPW_polar_projections_bounded {E : Type*} [AddCommGroup E]
    [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℂ E]
    [PolynormableSpace ℂ E] [T2Space E] (u : ℕ → E) (d : ℕ → StrongDual ℂ E)
    (h : IsSchauderBasis u d ∨
      IsSchauderBasis d (fun n ↦ ContinuousLinearMap.applyₗ ℂ (RingHom.id ℂ) (u n))) (x : E) :
    Bornology.IsVonNBounded ℂ (Set.range (fun n ↦ d n x • u n)) := by
  rcases h with h | h
  · exact (sLocalPW_ordered_terms_tendsto_zero _ x (h.2 x)).isVonNBounded_range ℂ
  apply (isVonNBounded_iff_dual_image _).mpr
  intro l
  have hterm := sLocalPW_ordered_terms_tendsto_zero (fun n ↦ l (u n) • d n) l (h.2 l)
  let e := ContinuousLinearMap.applyₗ ℂ (RingHom.id ℂ) x
  have hscalar := (e.continuous.tendsto _).comp hterm
  have he : (e : StrongDual ℂ E → ℂ) ∘ (fun n ↦ l (u n) • d n) = l ∘ (fun n ↦ d n x • u n) :=
    funext fun n ↦ by simp [e, Function.comp_def, map_smul, mul_comm]
  rw [he, map_zero] at hscalar
  rw [← Set.range_comp]
  exact (NormedSpace.isVonNBounded_iff ℂ).mp (hscalar.isVonNBounded_range ℂ)

/-- Pointwise boundedness of the Fourier coordinates gives one continuous
seminorm measuring all their absolute values. -/
private theorem sLocalPW_pointwise_bounded_coordinates {I E : Type*} [AddCommGroup E]
    [Module ℂ E] [TopologicalSpace E] [BarrelledSpace ℂ E] (d : I → StrongDual ℂ E)
    (h : ∀ x, ∃ C : ℝ, ∀ i, ‖d i x‖ ≤ C) :
    ∃ q : Seminorm ℂ E, Continuous q ∧ ∀ i x, ‖d i x‖ ≤ q x := by
  let p (i : I) := (normSeminorm ℂ ℂ).comp (d i).toLinearMap
  have hb : BddAbove (range p) := Seminorm.bddAbove_range_iff.mpr fun x ↦ by
    obtain ⟨C, hC⟩ := h x
    exact ⟨C, fun _ ⟨i,hi⟩ ↦ hi ▸ hC i⟩
  have hp : Continuous (⇑(⨆ i, p i)) := by
    rw [Seminorm.coe_iSup_eq hb]
    exact Seminorm.continuous_iSup _ (fun i ↦ continuous_norm.comp (d i).continuous) hb
  refine ⟨⨆ i, p i, hp, fun i x ↦ ?_⟩
  exact (le_ciSup hb i : p i ≤ ⨆ j, p j) x

private theorem sLocalPW_bounded_diagonal {I E : Type*} [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] [PolynormableSpace ℂ E] [BarrelledSpace ℂ E]
    (d : I → StrongDual ℂ E) (hd : ∀ x, ∃ C : ℝ, ∀ i, ‖d i x‖ ≤ C)
    (z : I → E) (hz : Bornology.IsVonNBounded ℂ (range z)) :
    ∃ C : ℝ, ∀ i, ‖d i (z i)‖ ≤ C := by
  obtain ⟨q, hq, H⟩ := sLocalPW_pointwise_bounded_coordinates d hd
  have hqz := (PolynormableSpace.withSeminorms ℂ E).isVonNBounded_iff_seminorm_bddAbove.mp hz ⟨q,hq⟩
  obtain ⟨C, hC⟩ := hqz
  exact ⟨C, fun i ↦ (H i _).trans (hC (mem_image_of_mem _ (mem_range_self i)))⟩

private theorem sLocalPW_projection_seminorm {I E : Type*} [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℂ E]
    [PolynormableSpace ℂ E] [BarrelledSpace ℂ E] [T2Space E]
    (σ : ℕ ≃ I) (u : I → E) (b d : I → StrongDual ℂ E)
    (h : IsSchauderBasis (u ∘ σ) (b ∘ σ) ∨
      IsSchauderBasis (b ∘ σ) (fun n ↦ ContinuousLinearMap.applyₗ ℂ (RingHom.id ℂ) (u (σ n))))
    (hd : ∀ x, ∃ C : ℝ, ∀ i, ‖d i x‖ ≤ C) :
    ∃ q : Seminorm ℂ E, Continuous q ∧ ∀ i x, ‖d i (b i x • u i)‖ ≤ q x := by
  let L (i : I) : StrongDual ℂ E := (d i (u i)) • b i
  have he (i : I) (x : E) : L i x = d i (b i x • u i) := by
    simp only [L, ContinuousLinearMap.smul_apply, map_smul, smul_eq_mul, mul_comm]
  have hb (x : E) : Bornology.IsVonNBounded ℂ (range (fun i : I ↦ b i x • u i)) := by
    have H := sLocalPW_polar_projections_bounded (u ∘ σ) (b ∘ σ) h x
    apply H.subset
    rintro _ ⟨i,rfl⟩
    exact ⟨σ.symm i, by simp⟩
  have hL := sLocalPW_pointwise_bounded_coordinates L (fun x ↦ by
    simpa only [he] using sLocalPW_bounded_diagonal d hd (fun i ↦ b i x • u i) (hb x))
  simpa only [he] using hL

private theorem sLocalPW_convolution_masks {C : Type*} (w : C → ℝ) (hw : ∀ c, 1 ≤ w c)
    (b f a : C → ℕ → ℂ) (hb₀ : ∀ c, b c 0 = 1)
    (hb : ∀ l, ∃ (B : ℝ) (p : ℕ), 0 ≤ B ∧ ∀ c, ‖b c l‖ ≤ B * w c ^ p)
    (hf : ∀ k (N : ℕ), ∃ K : ℝ, ∀ c, ‖f c k‖ * w c ^ N ≤ K)
    (ha : ∃ A : ℝ, 0 ≤ A ∧ ∀ c k, ‖a c k‖ ≤ A) :
    ∃ g : C → ℕ → ℂ, (∀ k (N : ℕ), ∃ K : ℝ, ∀ c, ‖g c k‖ * w c ^ N ≤ K) ∧
      ∀ c k, (∑ j ∈ Finset.range (k+1), b c j * g c (k-j)) =
        a c k * ∑ j ∈ Finset.range (k+1), b c j * f c (k-j) := by
  let rapid (y : C → ℂ) := ∀ N : ℕ, ∃ K : ℝ, ∀ c, ‖y c‖ * w c ^ N ≤ K
  have neg (y : C → ℂ) (hy : rapid y) : rapid (-y) := by
    intro N
    simpa only [Pi.neg_apply, norm_neg] using hy N
  have add (y z : C → ℂ) (hy : rapid y) (hz : rapid z) : rapid (y+z) := by
    intro N
    obtain ⟨Y,hY⟩ := hy N
    obtain ⟨Z,hZ⟩ := hz N
    refine ⟨Y+Z, fun c ↦ ?_⟩
    calc
      ‖y c + z c‖ * w c^N ≤ (‖y c‖ + ‖z c‖) * w c^N :=
        mul_le_mul_of_nonneg_right (norm_add_le _ _) (pow_nonneg (zero_le_one.trans (hw c)) N)
      _ ≤ _ := by rw [add_mul]; exact add_le_add (hY c) (hZ c)
  have sum {ι : Type} (s : Finset ι) (y : ι → C → ℂ) (hy : ∀ i ∈ s, rapid (y i)) :
      rapid (∑ i ∈ s, y i) := by
    classical
    induction s using Finset.induction_on with
    | empty => intro N; exact ⟨0, fun c ↦ by simp⟩
    | @insert i s his ih =>
      rw [Finset.sum_insert his]
      exact add _ _ (hy i (Finset.mem_insert_self ..)) (ih (fun j hj ↦ hy j (Finset.mem_insert_of_mem hj)))
  have mul (v y : C → ℂ) (B : ℝ) (p : ℕ) (hB : 0 ≤ B) (hv : ∀ c, ‖v c‖ ≤ B * w c ^ p)
      (hy : rapid y) : rapid (fun c ↦ v c * y c) := by
    intro N
    obtain ⟨K, hK⟩ := hy (p+N)
    refine ⟨B*K, fun c ↦ ?_⟩
    rw [norm_mul]
    calc
      _ ≤ B * w c ^ p * ‖y c‖ * w c ^ N :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hv c) (norm_nonneg _))
          (pow_nonneg (zero_le_one.trans (hw c)) _)
      _ = B * (‖y c‖ * w c ^ (p+N)) := by rw [pow_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hK c) hB
  have mult (j : ℕ) (y : C → ℂ) (hy : rapid y) : rapid (fun c ↦ b c j * y c) := by
    obtain ⟨B,p,hB,h⟩ := hb j
    exact mul _ _ B p hB h hy
  let z (c : C) (k : ℕ) := a c k * ∑ j ∈ Finset.range (k+1), b c j * f c (k-j)
  have hz (k : ℕ) : rapid (fun c ↦ z c k) := by
    obtain ⟨A,hA,H⟩ := ha
    apply mul _ _ A 0 hA (fun c ↦ by simpa using H c k)
    have hs := sum (Finset.range (k+1)) (fun j c ↦ b c j * f c (k-j))
      (fun j _ ↦ mult j _ (hf _))
    intro N
    simpa only [Finset.sum_apply] using hs N
  let g (c : C) (k : ℕ) : ℂ := Nat.strongRecOn k fun n ih ↦
    z c n - ∑ j : Fin n, b c (j.val+1) * ih (n-(j.val+1)) (by have := j.isLt; omega)
  have hg (c : C) (k : ℕ) : g c k = z c k - ∑ j : Fin k, b c (j.val+1) * g c (k-(j.val+1)) := by
    unfold g
    rw [Nat.strongRecOn_eq]
  refine ⟨g, ?_, fun c k ↦ ?_⟩
  · intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      have hs := sum Finset.univ (fun j : Fin k ↦ fun c ↦ b c (j.val+1) * g c (k-(j.val+1)))
        (fun j _ ↦ mult _ _ (ih _ (by have := j.isLt; omega)))
      have he : (fun c ↦ g c k) =
          (fun c ↦ z c k) + - ∑ j : Fin k, (fun c ↦ b c (j.val+1) * g c (k-(j.val+1))) := by
        funext c
        simpa only [Pi.add_apply, Pi.neg_apply, Finset.sum_apply, sub_eq_add_neg] using hg c k
      change rapid (fun c ↦ g c k)
      rw [he]
      exact add _ _ (hz k) (neg _ hs)
  · rw [Finset.sum_range_succ', hb₀, one_mul, Nat.sub_zero, hg, ← Fin.sum_univ_eq_sum_range]
    change _ = z c k
    abel

/-- Bounded masks on factorial-normalized polar rows are realized by Fourier
synthesis when the normalized row coefficients grow at most polynomially. -/
private theorem sLocalPW_realize_polar_masks {E I C : Type*} (center : I → C) (ord : I → ℕ)
    (idx : C → ℕ → I) (hi : ∀ i, idx (center i) (ord i) = i)
    (hc : ∀ c k, center (idx c k) = c)
    (hk : ∀ i k, k ≤ ord i → ord (idx (center i) k) = k)
    (w : C → ℝ) (hw : ∀ c, 1 ≤ w c) (t : C → ℕ) (ht : ∀ c, t c ≤ 1)
    (M : ℕ) (hM : ∀ i, ord i < M)
    (coeff : C → ℕ → ℂ) (hc₀ : ∀ c, coeff c 0 = 1)
    (hb : ∀ l, ∃ (B : ℝ) (p : ℕ), 0 ≤ B ∧ ∀ c, ‖coeff c l‖ ≤ B * w c ^ p)
    (diag : C → ℂ) (d p : I → E → ℂ)
    (hr : ∀ i x, p i x = diag (center i) * ∑ j ∈ Finset.range (ord i+1),
      coeff (center i) j * (d (idx (center i) (ord i-j)) x / ((ord i-j+t (center i)).factorial : ℂ)))
    (hdecay : ∀ x (N : ℕ), ∃ K : ℝ, ∀ i, ‖d i x‖ * w (center i)^N ≤ K)
    (synth : ∀ a : I → ℂ, (∀ N : ℕ, ∃ K : ℝ, ∀ i, ‖a i‖ * w (center i)^N ≤ K) →
      ∃ y, ∀ i, d i y = a i)
    (x : E) (a : I → ℂ) (ha : ∃ A : ℝ, 0 ≤ A ∧ ∀ i, ‖a i‖ ≤ A) :
    ∃ y : E, ∀ i, p i y = p i x * a i := by
  let f (c : C) (k : ℕ) := d (idx c k) x / ((k+t c).factorial : ℂ)
  have hf (k N : ℕ) : ∃ K : ℝ, ∀ c, ‖f c k‖ * w c^N ≤ K := by
    obtain ⟨K,H⟩ := hdecay x N
    refine ⟨K, fun c ↦ ?_⟩
    have hn : 1 ≤ ((k+t c).factorial : ℝ) := by exact_mod_cast (k+t c).factorial_pos
    have H' := H (idx c k)
    rw [hc] at H'
    exact (mul_le_mul_of_nonneg_right (show ‖f c k‖ ≤ ‖d (idx c k) x‖ from by
      simp only [f, norm_div, Complex.norm_natCast]
      exact div_le_self (norm_nonneg _) hn) (pow_nonneg (zero_le_one.trans (hw c)) _)).trans H'
  obtain ⟨A,hA,hA'⟩ := ha
  obtain ⟨g,hg,he⟩ := sLocalPW_convolution_masks w hw coeff f (fun c k ↦ a (idx c k)) hc₀ hb hf
    ⟨A,hA,fun c k ↦ hA' (idx c k)⟩
  let v (i : I) := g (center i) (ord i) * ((ord i+t (center i)).factorial : ℂ)
  have hv (N : ℕ) : ∃ K : ℝ, ∀ i, ‖v i‖ * w (center i)^N ≤ K := by
    choose K hK using fun k ↦ hg k N
    let H := ∑ k ∈ Finset.range M, |K k|
    refine ⟨H * (M.factorial : ℝ), fun i ↦ ?_⟩
    have h₁ := hK (ord i) (center i)
    have h₂ : K (ord i) ≤ H := (le_abs_self _).trans
      (Finset.single_le_sum (fun k _ ↦ abs_nonneg (K k)) (Finset.mem_range.mpr (hM i)))
    have h₃ : ((ord i+t (center i)).factorial : ℝ) ≤ M.factorial := by
      exact_mod_cast Nat.factorial_le (by have := ht (center i); have := hM i; omega)
    simp only [v,norm_mul,Complex.norm_natCast]
    rw [mul_right_comm]
    exact mul_le_mul (h₁.trans h₂) h₃ (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  obtain ⟨y,hy⟩ := synth v hv
  refine ⟨y,fun i ↦ ?_⟩
  let c := center i
  let k := ord i
  have heq (l : ℕ) : d (idx c (k-l)) y / ((k-l+t c).factorial : ℂ) = g c (k-l) := by
    rw [hy]
    dsimp only [v]
    rw [hc,hk i _ (Nat.sub_le ..), mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]
  rw [hr i y,hr i x]
  change diag c * (∑ j ∈ Finset.range (k+1), coeff c j * (d (idx c (k-j)) y / _)) = _
  have Hsum := Finset.sum_congr (s₁ := Finset.range (k+1)) rfl
    (fun l _ ↦ congrArg (coeff c l * ·) (heq l))
  rw [Hsum,he c k,show idx c k = i from hi i]
  change diag c * (a i * _) = diag c * _ * a i
  ring

private theorem sLocalPW_separate_of_blocks {I J E : Type*} [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] [T2Space E] (c : I → J) (d : I → StrongDual ℂ E) (u : I → E)
    (h : ∀ x : E, HasSum (fun j : Set.range c ↦ ∑ᶠ i : {i : I // c i = j.val}, d i.val x • u i.val) x)
    (σ : ℕ ≃ I) : Injective (fun x : E ↦ fun n ↦ d (σ n) x) := by
  intro x y hxy
  have he (i : I) : d i x = d i y := by
    obtain ⟨n,rfl⟩ := σ.surjective i
    exact congrFun hxy n
  apply (h x).unique
  apply (h y).congr_fun
  intro j
  exact congrArg finsum (funext fun i ↦ congrArg (· • u i.val) (he i.val))

/-- Write the polar rows in blocks indexed by their central character, with
the order at the trivial character shifted by one. -/
private theorem sLocalPW_polar_criterion (p : Vℚ) (χ : PontryaginDual J₁(T))
    (W : Submodule ℂ (Θ(T,χ))) (hW : W ≤ H₀(χ))
    (zero : ∀ (f : B(T)), f ∈ Z₀(T) → (sLocalPrimaryPlaces T p).Nonempty →
      pairJet((1 : QuasiCharacter J(T)), 0, f) = 0)
    (σ : ℕ ≃ Iₚ(p,χ)) (u v : Iₚ(p,χ) → SLocalPWOrbitalQuotient χ p W) :
    let E := SLocalPWOrbitalQuotient χ p W
    let d := sLocalPWOrbitalFourierJet W hW (p := p)
    let b := sLocalPWOrbitalPrincipalPart W hW (p := p)
    let w := fun i : Iₚ(p,χ) ↦ 1 + ‖height(i.val.1)‖
    (∀ i j, b i (u j) = if i = j then 1 else 0) →
    (∀ i j, d i (v j) = if i = j then 1 else 0) →
    (∀ x (N : ℕ), ∃ K : ℝ, ∀ i, ‖d i x‖ * w i ^ N ≤ K) →
    (∀ a : Iₚ(p,χ) → ℂ, (∀ N : ℕ, ∃ K : ℝ, ∀ i, ‖a i‖ * w i ^ N ≤ K) →
      ∃ y : E, ∀ i, d i y = a i) →
    (∀ q : Seminorm ℂ E, Continuous q → ∃ (A : ℝ) (N : ℕ), 0 < A ∧ ∀ i, q (v i) ≤ A * w i^N) →
    (IsFrechetTVS E ∧ IsNuclearTVS.{0} E) →
    Injective (fun x : E ↦ fun n ↦ b (σ n) x) →
    (IsSchauderBasis (u ∘ σ) (b ∘ σ) ↔ sLocalPWOrbitalPolarBound p χ) ∧
    (IsSchauderBasis (b ∘ σ) (fun n ↦ ContinuousLinearMap.applyₗ ℂ (RingHom.id ℂ) (u (σ n))) ↔
      sLocalPWOrbitalPolarBound p χ) ∧
    (sLocalPWOrbitalPolarBound p χ → SchauderBasis.IsAbsolute (u ∘ σ) (b ∘ σ) ∧
      SchauderBasis.IsUnconditional (b ∘ σ) (fun n ↦ ContinuousLinearMap.applyₗ ℂ (RingHom.id ℂ) (u (σ n)))) := by
  classical
  intro E d b w hu hv hD hS hG hQ hsep
  let I := Iₚ(p,χ)
  let C := Set.range (fun i : I ↦ i.val.1)
  let c (i : I) : C := ⟨i.val.1,mem_range_self i⟩
  let r (z : C) := sLocalFinitePoleMultiplicity (sLocalPrimaryPlaces T p) z.val
  let t (z : C) : ℕ := if z.val = 1 then 1 else 0
  let wt (z : C) := 1 + ‖height(z.val)‖
  let A (z : C) (l : ℕ) := complexResidue (fun s : ℂ ↦ sLocalRhoFactor (twistAt(z.val,s)) *
    s ^ ((sLocalRhoPoleOrder z.val : ℤ) - (l : ℤ) - 1)) 0
  have hz (z : C) : component(z.val,χ) ∧ 0 < r z := by
    obtain ⟨i,hi⟩ := z.property
    change component(z.val,χ) ∧ 0 < sLocalFinitePoleMultiplicity (sLocalPrimaryPlaces T p) z.val
    rw [← hi]
    exact ⟨i.property.1,(Nat.zero_le _).trans_lt i.property.2⟩
  let o (i : I) := i.val.2
  let idx (z : C) (k : ℕ) : I :=
    ⟨(z.val,if k < r z then k else 0),(hz z).1,by split <;> first | assumption | exact (hz z).2⟩
  have hco (z : C) (k : ℕ) : c (idx z k) = z := Subtype.ext rfl
  have hidx (z : C) (k : ℕ) (hk : k < r z) : o (idx z k) = k := ite_eq_left hk
  have hid (i : I) : idx (c i) (o i) = i := Subtype.ext (Prod.ext rfl (hidx (c i) (o i) i.property.2))
  have hr (i : I) (x : E) : b i x = ∑ l ∈ Finset.range (o i+1), A (c i) l *
      (d (idx (c i) (o i-l)) x / ((o i-l+t (c i)).factorial : ℂ)) := by
    have hh := sLocalPW_full_polar_row p χ W hW i zero x
    apply hh.trans
    apply Finset.sum_congr rfl
    intro l hl
    have hl' : o i-l < r (c i) := (Nat.sub_le ..).trans_lt i.property.2
    let j : I := ⟨(i.val.1,o i-l), i.property.1, hl'⟩
    have he : j = idx (c i) (o i-l) := Subtype.ext (Prod.ext rfl (hidx (c i) (o i-l) hl').symm)
    change A (c i) l * ((if h : o i-l < r (c i) then d ⟨(i.val.1,o i-l),i.property.1,h⟩ x else 0) /
      ((o i-l+t (c i)).factorial : ℂ)) = _
    rw [dite_eq_left hl']
    exact congrArg (fun j' : I ↦ A (c i) l * (d j' x / ((o i-l+t (c i)).factorial : ℂ))) he
  have hA (z : C) : A z 0 ≠ 0 := by
    intro h
    let m := sLocalRhoPoleOrder z.val
    have hm : 0 < m := (hz z).2.trans_le (sLocalPrincipalValue_multiplicity_le _ _)
    apply sLocalPrincipalPartCoeff_leading_ne_zero z.val hm
    apply ContinuousLinearMap.ext
    intro f
    have H := sLocalPrincipalPartCoeff_lower_formula z.val f m hm le_rfl
    change sLocalPrincipalPartCoeff z.val m f = ∑ l ∈ Finset.range (m-m+1), A z l *
      (pairJet(z.val,m-m-l,f) / ((m-m-l).factorial : ℂ)) at H
    change sLocalPrincipalPartCoeff z.val m f = (0 : ℂ)
    simpa only [Nat.sub_self,Nat.zero_add,Finset.sum_range_one,h,zero_mul] using H
  let Ratios := ∃ (N : ℕ) (B : ℝ), 0 < B ∧ ∀ i : I, o i ≠ 0 →
    ‖A (c i) (o i)‖ ≤ B * wt (c i)^N * ‖A (c i) 0‖
  have hRat : sLocalPWOrbitalPolarBound p χ ↔ Ratios := sLocalPW_laurent_bound_height_iff p χ
  let : TopologicalSpace.MetrizableSpace E := hQ.1.choose_spec.2.1
  let : PolynormableSpace ℂ E := hQ.1.choose_spec.1
  let : BarrelledSpace ℂ E := isFrechetTVS_barrelled hQ.1
  have hcon (H : IsSchauderBasis (u ∘ σ) (b ∘ σ) ∨
      IsSchauderBasis (b ∘ σ) (fun n ↦ ContinuousLinearMap.applyₗ ℂ (RingHom.id ℂ) (u (σ n)))) :
      sLocalPWOrbitalPolarBound p χ := by
    obtain ⟨q,hq,hP⟩ := sLocalPW_projection_seminorm σ u b d H (fun x ↦ by simpa using hD x 0)
    obtain ⟨B,N,hB,H'⟩ := hG q hq
    apply hRat.mpr
    refine ⟨N,B,hB,fun i _ ↦ ?_⟩
    let z := c i
    let j := o i
    have hj : j < r z := i.property.2
    have ht : (t z).factorial = 1 := by dsimp only [t]; split <;> decide
    have hin (k : ℕ) (hk : k < r z) (l : ℕ) (hl : l < r z) :
        idx z k = idx z l ↔ k = l :=
      ⟨fun h ↦ (hidx z k hk).symm.trans ((congrArg o h).trans (hidx z l hl)), congrArg _⟩
    have Hrow (k : ℕ) (hk : k < r z) (x : E) : b (idx z k) x = ∑ l ∈ Finset.range (k+1),
        A z l * (d (idx z (k-l)) x / ((k-l+t z).factorial : ℂ)) := by
      rw [hr,hco,hidx z k hk]
    have hbound := sLocalPW_block_ratio_bound (fun i ↦ (d i).toLinearMap) (fun i ↦ (b i).toLinearMap)
      u v hu hv (r z) j (t z) hj ht (idx z) hin (A z) (hA z) Hrow
    have Hwt : w (idx z 0) = wt z := rfl
    have hqv := (hP (idx z j) (v (idx z 0))).trans (H' (idx z 0))
    rw [Hwt] at hqv
    exact hbound.trans (mul_le_mul_of_nonneg_right hqv (norm_nonneg _))
  have hforw (h : sLocalPWOrbitalPolarBound p χ) : IsSchauderBasis (u ∘ σ) (b ∘ σ) := by
    obtain ⟨N,B,hB,H⟩ := hRat.mp h
    let coeff (z : C) (k : ℕ) := if k < r z then A z k / A z 0 else 0
    have hw (z : C) : 1 ≤ wt z := le_add_of_nonneg_right (norm_nonneg _)
    have hb0 (z : C) : coeff z 0 = 1 := by simp only [coeff,ite_eq_left (hz z).2,div_self (hA z)]
    have hb (k : ℕ) : ∃ (K : ℝ) (n : ℕ), 0 ≤ K ∧ ∀ z, ‖coeff z k‖ ≤ K * wt z ^ n := by
      by_cases hk : k = 0
      · subst k
        exact ⟨1,0,zero_le_one, fun z ↦ by simp [hb0]⟩
      refine ⟨B,N,hB.le,fun z ↦ ?_⟩
      by_cases hv' : k < r z
      · have h' := H (idx z k) (by rw [hidx z k hv']; exact hk)
        rw [hco,hidx z k hv'] at h'
        simp only [coeff,ite_eq_left hv',norm_div]
        exact (div_le_iff₀ (norm_pos_iff.mpr (hA z))).mpr h'
      · simp only [coeff,ite_eq_right hv',norm_zero]
        exact mul_nonneg hB.le (pow_nonneg (zero_le_one.trans (hw z)) _)
    have Hrow (i : I) (x : E) : b i x = A (c i) 0 * ∑ l ∈ Finset.range (o i+1),
        coeff (c i) l * (d (idx (c i) (o i-l)) x / ((o i-l+t (c i)).factorial : ℂ)) := by
      rw [hr,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l hl
      have hl' : l < r (c i) := (Nat.le_of_lt_succ (Finset.mem_range.mp hl)).trans_lt i.property.2
      simp only [coeff,ite_eq_left hl',← mul_assoc,← mul_div_assoc, mul_div_cancel_left₀ _ (hA _)]
    apply sLocalPW_basis_of_masks hQ.1 hQ.2 _ _ (fun m n ↦ by
      simpa only [Function.comp_apply,σ.injective.eq_iff] using hu (σ m) (σ n)) hsep
    intro x a
    have hm (i : I) : o i < Fintype.card T :=
      i.property.2.trans_le (show sLocalFinitePoleMultiplicity (sLocalPrimaryPlaces T p) i.val.1 ≤ Fintype.card T from Finset.card_le_univ _)
    have Hmask := sLocalPW_realize_polar_masks c o idx hid hco
      (fun i k hk ↦ hidx (c i) k (hk.trans_lt i.property.2)) wt hw t
      (fun z ↦ by dsimp only [t]; split <;> decide) _ hm coeff hb0 hb (fun z ↦ A z 0)
      (fun i ↦ d i) (fun i ↦ b i) Hrow hD hS x (fun i ↦ a (σ.symm i))
      ⟨‖a‖,norm_nonneg _, fun _ ↦ a.norm_coe_le_norm _⟩
    with_reducible refine Hmask.elim fun y hy ↦ ⟨y, fun n ↦ ?_⟩
    simpa only [Function.comp_apply,σ.symm_apply_apply] using hy (σ n)
  have hboth (h : sLocalPWOrbitalPolarBound p χ) := SchauderBasis.isAbsolute_of_nuclear_frechet hQ.2 hQ.1 (hforw h)
  let : MontelSpace ℂ E := montelSpace_of_schwartz_frechet hQ.1 (isSchwartzTVS_of_isNuclearTVS hQ.2)
  let : UniformSpace E := IsTopologicalAddGroup.rightUniformSpace E
  let : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
  have href : IsHomeomorph (ContinuousLinearMap.applyₗ (E := E) ℂ (RingHom.id ℂ)) :=
    isHomeomorph_iff_isEmbedding_surjective.mpr ⟨isEmbedding_strongBidual_eval,surjective_strongBidual_eval⟩
  exact ⟨⟨fun h ↦ hcon (Or.inl h),hforw⟩,⟨fun h ↦ hcon (Or.inr h),fun h ↦
    SchauderBasis.isShrinking_of_isAbsolute hQ.1.choose_spec.2.2 href (hforw h) (hboth h)⟩,
    fun h ↦ ⟨hboth h, SchauderBasis.strongDual_isUnconditional_of_isAbsolute hQ.1.choose_spec.2.2
      href (hforw h) (hboth h)⟩⟩

end

variable (b : ℝ) (hb : 0 < b) (K : Set (SAdeleRing F S))
    (hK : K = sLocalPWBox S b ∨ K = sLocalPWProductRegion S b)
include hb hK
local notation "W" => level(hST, K, Z₀(T), χ)
local notation "Q" => SLocalPWOrbitalQuotient χ p W
local notation "I" => Iₚ(p, χ)
local notation "jetQ" => sLocalPWOrbitalFourierJet (p := p) W (sLocalPW_zeroMomentLevel_le hST K χ)
local notation "polarQ" => sLocalPWOrbitalPrincipalPart (p := p) W (sLocalPW_zeroMomentLevel_le hST K χ)
local notation "ev(" u ")" => ContinuousLinearMap.applyₗ ℂ (RingHom.id ℂ) u

section

omit hT hdis hsat hPic hp hp₀ hχ hb hK

/-- Passing to a larger denominator gives an open quotient map with the expected kernel. -/
private theorem sLocalPW_compare_quotients {E : Type*} [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] (D R : Submodule ℂ E) (hDR : D ≤ R) :
    ∃ L : (E ⧸ D) →L[ℂ] (E ⧸ R), IsOpenMap L ∧ Surjective L ∧
      (∀ x : E, L (D.mkQ x) = R.mkQ x) ∧ L.ker = R.map D.mkQ := by
  let L := D.liftQL R.mkQL (fun _ hx ↦ (Submodule.Quotient.mk_eq_zero R).mpr (hDR hx))
  have hL (x : E) : L (D.mkQ x) = R.mkQ x := rfl
  refine ⟨L, D.isOpenQuotientMap_mkQ.isOpenMap_iff.mpr ?_, ?_, hL, ?_⟩
  · have he : (L : (E ⧸ D) → E ⧸ R) ∘ D.mkQ = R.mkQ := funext hL
    rw [he]
    exact R.isOpenMap_mkQ
  · intro y
    obtain ⟨x, rfl⟩ := R.mkQ_surjective y
    exact ⟨D.mkQ x, hL x⟩
  · ext z
    constructor
    · intro hz
      obtain ⟨x, rfl⟩ := D.mkQ_surjective z
      exact Submodule.mem_map_of_mem ((Submodule.Quotient.mk_eq_zero R).mp
        ((hL x).symm.trans (LinearMap.mem_ker.mp hz)))
    · rintro ⟨x, hx, rfl⟩
      exact LinearMap.mem_ker.mpr ((hL x).trans ((Submodule.Quotient.mk_eq_zero R).mpr hx))

end

/-- Paper: Definition 8.4.3.3, p. 476. The smaller-level image and the intersection
are closed in the level. The comparison is the open quotient map with kernel given by
the intersection modulo the smaller-level image. -/
theorem sLocalPWOrbital_comparison (Ksmall : Set (SAdeleRing F S))
    (_hlevels : (K = sLocalPWBox S b ∧ Ksmall = sLocalPWBox S (b / size(sLocalPrimaryPlaces T p))) ∨
      (K = sLocalPWProductRegion S b ∧ Ksmall = sLocalPWProductRegion S (b / size(sLocalPrimaryPlaces T p)))) :
    let small := (level(hST, Ksmall, Z₀(T), χ)).map (PVₚ(p, χ))
    let D := small.comap (W).subtype
    let R := (Rₚ₀(p, χ)).comap (W).subtype
    small ≤ W ⊓ Rₚ₀(p, χ) ∧ IsClosed (D : Set W) ∧ IsClosed (R : Set W) ∧
      ∃ L : (W ⧸ D) →L[ℂ] Q, IsOpenMap L ∧ Surjective L ∧
        (∀ x : W, L (D.mkQ x) = classOf(χ, p, W) x) ∧ L.ker = R.map D.mkQ := by
  let P := PVₚ(p, χ)
  let R := sLocalPrimaryPlaces T p
  let W' := level(hST, Ksmall, Z₀(T), χ)
  let D := (W'.map P).comap (W).subtype
  let M := (Rₚ₀(p, χ)).comap (W).subtype
  have hsize : 0 < size(R) := Finset.prod_pos fun v _ ↦ by
    exact Nat.cast_pos.mpr (zero_lt_one.trans (HeightOneSpectrum.one_lt_absNorm v))
  have hsatP : IsSaturatedPlaceSet (F := F) R := by
    intro v w hv hw
    have hw₀ : w ∈ S₀ := hsat (hp₀ hv) hw
    exact (mem_sLocalPrimaryPlaces p w).mpr ⟨hT ▸ Finset.mem_union_right S hw₀,
      hw.trans ((mem_sLocalPrimaryPlaces p v).mp hv).2⟩
  have hpW : W'.map P ≤ W := by
    have he : size(R) * (b / size(R)) = b := mul_div_cancel₀ _ hsize.ne'
    rcases _hlevels with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact he ▸ sLocalAbsolutePW_principalValue hST hT (sLocalPrimaryPlaces_subset T p) hp₀
        hsatP hdis hsat hPic ω hu χ hχ (b / size(R)) (div_pos hb hsize)
    · exact he ▸ sLocalInvariantPW_principalValue hST hT (sLocalPrimaryPlaces_subset T p) hp₀
        hsatP hdis hsat hPic ω hu χ hχ (b / size(R)) (div_pos hb hsize)
  have hpM : W'.map P ≤ Rₚ₀(p, χ) :=
    Submodule.map_mono (sLocalPW_zeroMomentLevel_le hST Ksmall χ)
  have hP : IsClosedEmbedding P :=
    sLocalHomogeneousThetaPrincipalValue_isClosedEmbedding (sLocalPrimaryPlaces_subset T p) χ
  have hclosedD : IsClosed (D : Set W) := by
    apply IsClosed.preimage continuous_subtype_val
    exact hP.isClosedMap (W' : Set (Θ(T, χ))) (Submodule.isClosed_topologicalClosure _)
  have hclosedM : IsClosed (M : Set W) := by
    apply IsClosed.preimage continuous_subtype_val
    exact hP.isClosedMap (H₀(χ) : Set (Θ(T, χ))) (sLocalPW_zeroMoment_isClosed χ)
  exact ⟨le_inf hpW hpM, hclosedD, hclosedM, sLocalPW_compare_quotients D M (Submodule.comap_mono hpM)⟩

/-- Paper: Theorem 8.4.3.4(2), p. 477. At every positive level on every type
inclusion induces the isomorphism with the zero-moment orbital quotient. -/
theorem sLocalPWOrbital_eventually_equiv :
    ∃ (h : W ≤ H₀(χ)) (e : Q ≃L[ℂ] SLocalPWOrbitalQuotient χ p (H₀(χ))),
      (∀ x : W, e (classOf(χ, p, W) x) = classOf(χ, p, H₀(χ)) ⟨x.val, h x.property⟩) ∧
      ∀ (i : I) (x : Q),
        jetQ i x = sLocalPWOrbitalFourierJet (H₀(χ)) le_rfl i (e x) ∧
        polarQ i x = sLocalPWOrbitalPrincipalPart (H₀(χ)) le_rfl i (e x) := by
  let P := sLocalPrimaryPlaces T p
  let hP := sLocalPrimaryPlaces_subset T p
  let H := H₀(χ)
  let R := Rₚ₀(p, χ)
  have hdisP : Disjoint S P := hdis.mono_right hp₀
  have hcover := sLocalPW_finset_compact_reduction hST hPic ω hu χ hχ P hP hdisP
  have hBox := sLocalPW_compact_reduction_uniform hST p χ hcover
  have hs : H ≤ W ⊔ R := by
    with_reducible refine hBox.elim fun B hB ↦ ?_
    exact sLocalPW_reduction_at_level hST p χ B b hb hB.2 K hK
  let h := sLocalPW_zeroMomentLevel_le hST K χ
  have hClosed := sLocalHomogeneousThetaPrincipalValue_isClosedEmbedding hP χ
  have hR : IsClosed (R : Set (Θ(T, χ))) := hClosed.isClosedMap _ (sLocalPW_zeroMoment_isClosed χ)
  have hF := sLocalHomogeneousThetaSpace_frechet χ
  let : TopologicalSpace.MetrizableSpace (Θ(T, χ)) := hF.choose_spec.2.1
  have he := sLocalPW_level_quotient_equiv W H R hF
    (Submodule.isClosed_topologicalClosure _) (sLocalPW_zeroMoment_isClosed χ) hR h hs
  with_reducible refine he.elim fun e he ↦ ?_
  exact ⟨h, e, he, sLocalPW_level_coordinates_equiv p χ W h e he⟩

/-- Transfer the synthesis of rapid shifted arrays through the canonical level
comparison. -/
private theorem sLocalPW_level_rapid_synthesis (a : I → ℂ)
    (ha : ∀ N : ℕ, ∃ C : ℝ, ∀ i, ‖a i‖ * (1 + ‖height(i.val.1)‖)^N ≤ C) :
    ∃ x : Q, ∀ i : I, jetQ i x = a i := by
  have h := sLocalPWOrbital_eventually_equiv hST hT hdis hsat hPic p hp hp₀ ω hu χ hχ b hb K hK
  have hy := sLocalPW_rapid_jet_synthesis p χ hp a ha
  with_reducible refine h.elim fun _ he ↦ he.elim fun e he ↦ hy.elim fun y ey ↦ ?_
  refine ⟨e.symm y, fun i ↦ ((he.2 i (e.symm y)).1.trans ?_)⟩
  rw [e.apply_symm_apply]
  exact ey i

private theorem sLocalPW_level_spikes :
    ∃ u : I → Q, ∀ i j, jetQ i (u j) = if i = j then 1 else 0 := by
  classical
  have h (j : I) : ∃ x : Q, ∀ i : I, jetQ i x = if i = j then 1 else 0 := by
    apply sLocalPW_level_rapid_synthesis hST hT hdis hsat hPic p hp hp₀ ω hu χ hχ b hb K hK
    intro N
    refine ⟨(1 + ‖height(j.val.1)‖)^N, fun i ↦ ?_⟩
    by_cases he : i = j
    · simp [he]
    · simp only [ite_eq_right he, norm_zero, zero_mul]; positivity
  exact ⟨fun j ↦ (h j).choose, fun i j ↦ (h j).choose_spec i⟩

private theorem sLocalPW_level_supported_lift :
    ∃ L : Set (SAdeleRing F S), IsCompact L ∧ L ⊆ K ∧
      ∀ z : Q, ∃ (f : B(S)) (y : W), inBand(L, f) ∧ Π(hST) f ∈ Z₀(T) ∧
        q(T, χ) (Π(hST) f) = y.val ∧ classOf(χ, p, W) y = z := by
  have hb₀ := sLocalPW_small_box (F := F) (S := S) b hb K hK
  let a := hb₀.choose
  have ha := hb₀.choose_spec.1
  have hK' := hb₀.choose_spec.2
  let L := sLocalPWBox S a
  let R := Rₚ₀(p, χ)
  have hgen := sLocalPW_compact_tests_mod_pv hST hPic ω hu χ hχ
    (sLocalPrimaryPlaces T p) (sLocalPrimaryPlaces_subset T p) (hdis.mono_right hp₀)
  have hB := sLocalPW_fixed_supported_radius hST p χ hgen
  have h := sLocalPW_raw_reduction_at_level hST p χ hB.choose a ha hB.choose_spec
  refine ⟨L, isCompact_sLocalPWBox a, hK', fun z ↦ ?_⟩
  let N := R.comap (W).subtype
  have hrep := N.mkQ_surjective z
  let w := hrep.choose
  have hm := (sLocalPW_mem_raw_sup hST p χ L w.val).mp
    (h (sLocalPW_zeroMomentLevel_le hST K χ w.property))
  let f := hm.choose
  have hf := hm.choose_spec.1
  have hf₀ := (sLocalAbsolutePW_insert_polar hST f).mpr hm.choose_spec.2.1
  let y := q(T, χ) (Π(hST) f)
  have hy : y ∈ W := Submodule.le_topologicalClosure _ (Submodule.mem_map_of_mem
    ⟨(mem_sLocalPWCompactTests hST K _).mpr ⟨f, rfl, hf.1, hf.2.trans (preimage_mono hK')⟩, hf₀⟩)
  have he : N.mkQ ⟨y, hy⟩ = N.mkQ w := (Submodule.Quotient.eq N).mpr
    (show y - w.val ∈ R from by simpa only [neg_sub] using R.neg_mem hm.choose_spec.2.2)
  exact ⟨f, ⟨y,hy⟩, hf, hf₀, rfl, he.trans hrep.choose_spec⟩

/-- Paper: Theorem 8.4.3.4(1)–(2), p. 477. At each level both biorthogonal systems
admit zero-moment representatives whose base Fourier supports lie in a common compact
subset of the prescribed region. -/
theorem sLocalPWOrbital_compact_representatives :
    ∃ L : Set (SAdeleRing F S), IsCompact L ∧ L ⊆ K ∧
      ∀ d : I → StrongDual ℂ Q, (d = jetQ ∨ d = polarQ) → ∀ j : I,
        ∃ (f : B(S)) (x : W), inBand(L, f) ∧ Π(hST) f ∈ Z₀(T) ∧
          q(T, χ) (Π(hST) f) = x.val ∧
          ∀ i : I, d i (classOf(χ, p, W) x) = if i = j then 1 else 0 := by
  classical
  have ht := sLocalPW_level_supported_lift hST hT hdis hsat hPic p hp hp₀ ω hu χ hχ b hb K hK
  have hj := sLocalPW_level_spikes hST hT hdis hsat hPic p hp hp₀ ω hu χ hχ b hb K hK
  with_reducible refine ht.elim fun L h ↦ hj.elim fun u hu₀ ↦ ⟨L, h.1, h.2.1, fun d hd j ↦ ?_⟩
  have he : ∃ z : Q, ∀ i, d i z = if i = j then 1 else 0 := by
    rcases hd with rfl | rfl
    · exact ⟨u j, fun i ↦ hu₀ i j⟩
    · exact sLocalPW_triangular_vectors (fun i : I ↦ i.val.1) (fun i : I ↦ i.val.2)
        (fun i ↦ (jetQ i).toLinearMap) (fun i ↦ (polarQ i).toLinearMap) u hu₀
        (fun i ↦ sLocalPW_orbital_finite_center p χ i.val.1)
        (sLocalPW_polar_zero_iff_jet_of_lower_zero χ p W (sLocalPW_zeroMomentLevel_le hST K χ)) j
  with_reducible refine he.elim fun z hz ↦ (h.2.2 z).elim fun f hf ↦ hf.elim fun y hy ↦
    ⟨f, y, hy.1, hy.2.1, hy.2.2.1, fun i ↦ (congrArg (d i) hy.2.2.2).trans (hz i)⟩

/-- Paper: Theorem 8.4.3.4(1)–(2), p. 477. In every enumeration the shifted Fourier
functionals give an unconditional strong-dual basis and the biorthogonal vectors give an
absolute basis of the level quotient. -/
theorem sLocalPWOrbital_bases :
    ∃ u : I → Q, ∀ σ : ℕ ≃ I,
      IsSchauderBasis (u ∘ σ) (jetQ ∘ σ) ∧ SchauderBasis.IsAbsolute (u ∘ σ) (jetQ ∘ σ) ∧
      IsSchauderBasis (jetQ ∘ σ) (fun n ↦ ev(u (σ n))) ∧
      SchauderBasis.IsUnconditional (jetQ ∘ σ) (fun n ↦ ev(u (σ n))) := by
  classical
  have hQ := sLocalPW_level_nuclearFrechet hST K p χ
  have hV := sLocalPW_level_spikes hST hT hdis hsat hPic p hp hp₀ ω hu χ hχ b hb K hK
  with_reducible refine hV.elim fun u hu₀ ↦ ⟨u, fun σ ↦ ?_⟩
  have hE := sLocalPWOrbital_eventually_equiv hST hT hdis hsat hPic p hp hp₀ ω hu χ hχ b hb K hK
  with_reducible refine hE.elim fun _ h ↦ h.elim fun e he ↦ ?_
  have hsep : Injective (fun x : Q ↦ fun n ↦ jetQ (σ n) x) :=
    sLocalPW_injective_level_coordinates u (fun i ↦ (jetQ i).toLinearMap)
      (fun i : I ↦ (sLocalPWOrbitalFourierJet (H₀(χ)) le_rfl i).toLinearMap) e.toLinearMap e.injective
      (fun i x ↦ (he.2 i x).1) hu₀
      (sLocalPW_shifted_separate hST hT hdis hsat hPic p hp hp₀ ω hu χ hχ) σ
  exact sLocalPW_absolute_basis_of_rapid_arrays hQ u jetQ σ hu₀ hsep
    (fun i ↦ 1 + ‖height(i.val.1)‖) (fun _ ↦ by positivity)
    (sLocalPW_fourier_decay_of_mem_zeroMoment χ p W (sLocalPW_zeroMomentLevel_le hST K χ))
    (sLocalPW_level_rapid_synthesis hST hT hdis hsat hPic p hp hp₀ ω hu χ hχ b hb K hK)

/-- Paper: Theorem 8.4.3.4(1), p. 477. The polar expansions converge unconditionally
when grouped by whole poles, and absolutely for every continuous seminorm on either
the quotient or its strong dual, with tails uniform on bounded sets. -/
theorem sLocalPWOrbital_polar_blocks :
    ∃ u : I → Q, (∀ i j, polarQ i (u j) = if i = j then 1 else 0) ∧
      let centers := Set.range (fun i : I ↦ i.val.1)
      let block (c : centers) (x : Q) := ∑ᶠ i : {i : I // i.val.1 = c.val}, polarQ i.val x • u i.val
      let dualBlock (c : centers) (ℓ : StrongDual ℂ Q) :=
        ∑ᶠ i : {i : I // i.val.1 = c.val}, ℓ (u i.val) • polarQ i.val
      (∀ x : Q, HasSum (fun c ↦ block c x) x ∧
        ∀ q : Seminorm ℂ Q, Continuous q → Summable (fun c ↦ q (block c x))) ∧
      (∀ ℓ : StrongDual ℂ Q, HasSum (fun c ↦ dualBlock c ℓ) ℓ ∧
        ∀ q : Seminorm ℂ (StrongDual ℂ Q), Continuous q → Summable (fun c ↦ q (dualBlock c ℓ))) ∧
      (∀ (B : Set Q), Bornology.IsVonNBounded ℂ B → ∀ q : Seminorm ℂ Q, Continuous q →
        ∀ ε > (0 : ℝ), ∃ A : Finset centers, ∀ D : Finset centers, Disjoint D A →
          ∀ x ∈ B, (∑ c ∈ D, q (block c x)) < ε) ∧
      ∀ (B : Set (StrongDual ℂ Q)), Bornology.IsVonNBounded ℂ B →
        ∀ q : Seminorm ℂ (StrongDual ℂ Q), Continuous q →
          ∀ ε > (0 : ℝ), ∃ A : Finset centers, ∀ D : Finset centers, Disjoint D A →
            ∀ ℓ ∈ B, (∑ c ∈ D, q (dualBlock c ℓ)) < ε := by
  classical
  let σ : ℕ ≃ I := Classical.choice
    (sLocalPWOrbitalIndex_enumerable hST hT hdis hsat hPic p hp hp₀ ω hu χ hχ)
  have hBases := sLocalPWOrbital_bases hST hT hdis hsat hPic p hp hp₀ ω hu χ hχ b hb K hK
  with_reducible refine hBases.elim fun u hu₀ ↦ ?_
  have hB := hu₀ σ
  have hS : SchauderBasis.IsUnconditional (u ∘ σ) (jetQ ∘ σ) := by
    have hQ := sLocalPW_level_nuclearFrechet hST K p χ
    let : TopologicalSpace.MetrizableSpace Q := hQ.1.choose_spec.2.1
    exact (SchauderBasis.isUnconditional_iff_forall_permutation (u ∘ σ) (jetQ ∘ σ) hB.1).mpr
      (fun x τ ↦ ((hu₀ (τ.trans σ)).1.2 x).summable)
  have hReps := sLocalPWOrbital_compact_representatives hST hT hdis hsat hPic p hp hp₀ ω hu χ hχ b hb K hK
  with_reducible refine hReps.elim fun L hL ↦ ?_
  have hv₀ (j : I) : ∃ v : Q, ∀ i : I, polarQ i v = if i = j then 1 else 0 := by
    have hj := hL.2.2 polarQ (Or.inr rfl) j
    with_reducible refine hj.elim fun _ hf ↦ hf.elim fun x hx ↦ ?_
    exact ⟨classOf(χ, p, W) x, hx.2.2.2⟩
  choose v hv using hv₀
  have hQ := sLocalPW_level_nuclearFrechet hST K p χ
  let centers := Set.range (fun i : I ↦ i.val.1)
  letI (c : centers) : Finite {i : I // i.val.1 = c.val} := sLocalPW_orbital_finite_center p χ c.val
  refine ⟨v, fun i j ↦ hv j i, ?_⟩
  let cen (i : I) := i.val.1
  let order (i : I) := i.val.2
  have hl (i : I) (x : Q) (hx : ∀ k : I, cen k = cen i → order k < order i → jetQ k x = 0) :
      polarQ i x = 0 ↔ jetQ i x = 0 :=
    sLocalPW_polar_zero_iff_jet_of_lower_zero χ p W (sLocalPW_zeroMomentLevel_le hST K χ) i x hx
  have hb := sLocalPW_polar_group_basis cen order jetQ polarQ u v σ hQ.1 hQ.2
    hB.1 hB.2.1 hS hB.2.2.1 hB.2.2.2 (fun i j ↦ hv j i) hl
  exact hb

/-- Paper: Theorem 8.4.3.4(1)–(2), p. 477. In any one ordering either individual
polar basis exists exactly when the Laurent ratios have polynomial growth. Under this
condition the primal basis is absolute and its strong-dual basis is unconditional. -/
theorem sLocalPWOrbital_polar_bases_iff (u : I → Q)
    (_hu : ∀ i j, polarQ i (u j) = if i = j then 1 else 0) (σ : ℕ ≃ I) :
    let d := polarQ ∘ σ
    let e := u ∘ σ
    let ε := fun n ↦ ev(e n)
    (IsSchauderBasis e d ↔ sLocalPWOrbitalPolarBound p χ) ∧
      (IsSchauderBasis d ε ↔ sLocalPWOrbitalPolarBound p χ) ∧
      (sLocalPWOrbitalPolarBound p χ → SchauderBasis.IsAbsolute e d ∧ SchauderBasis.IsUnconditional d ε) := by
  classical
  let hW := sLocalPW_zeroMomentLevel_le hST K χ
  have hQ := sLocalPW_level_nuclearFrechet hST K p χ
  let : TopologicalSpace.MetrizableSpace Q := hQ.1.choose_spec.2.1
  have hf := sLocalPWOrbital_bases hST hT hdis hsat hPic p hp hp₀ ω hu χ hχ b hb K hK
  have hblocks := sLocalPWOrbital_polar_blocks hST hT hdis hsat hPic p hp hp₀ ω hu χ hχ b hb K hK
  have hsp := sLocalPW_level_spikes hST hT hdis hsat hPic p hp hp₀ ω hu χ hχ b hb K hK
  with_reducible refine hf.elim fun v' hv ↦ hsp.elim fun v hj ↦ hblocks.elim fun vectors H ↦ ?_
  have hs := sLocalPW_level_rapid_synthesis hST hT hdis hsat hPic p hp hp₀ ω hu χ hχ b hb K hK
  have h := sLocalPW_polar_criterion p χ W hW
    (fun f hf hp ↦ (sLocalPW_trivial_test_zero_iff p hp f).mpr ((mem_sAdelePolarSubspace f).mp hf).1)
    σ u v _hu hj
  apply h
  · intro x N
    obtain ⟨C,hC,H⟩ := sLocalPW_fourier_decay_of_mem_zeroMoment χ p W hW x N
    exact ⟨C,fun i ↦ (le_div_iff₀ (pow_pos (by positivity) _)).mp (H i)⟩
  · exact hs
  · exact sLocalPW_growth_of_rapid_synthesis σ v' v jetQ (hv σ).1 (hv σ).2.1 hj
      (fun i ↦ 1 + ‖height(i.val.1)‖) (fun i ↦ le_add_of_nonneg_right (norm_nonneg _)) hs
  · exact hQ
  · exact sLocalPW_separate_of_blocks (fun i : I ↦ i.val.1) polarQ vectors (fun x ↦ (H.2.1 x).1) σ

/-- Paper: Theorem 8.4.3.4(3), p. 477. Each continuous quotient seminorm is
polynomially bounded on Fourier biorthogonal vectors in the height of the center,
uniformly over its shifted derivative orders. -/
theorem sLocalPWOrbital_biorthogonal_growth (u : I → Q)
    (_hu : ∀ i j, jetQ i (u j) = if i = j then 1 else 0)
    (q : Seminorm ℂ Q) (_hq : Continuous q) :
    ∃ (C : ℝ) (d : ℕ), 0 < C ∧ ∀ i : I, q (u i) ≤ C * (1 + ‖height(i.val.1)‖) ^ d := by
  classical
  let σ : ℕ ≃ I := Classical.choice (sLocalPWOrbitalIndex_enumerable hST hT hdis hsat hPic p hp hp₀ ω hu χ hχ)
  have hf := sLocalPW_level_nuclearFrechet hST K p χ
  let : TopologicalSpace.MetrizableSpace Q := hf.1.choose_spec.2.1
  have hB := sLocalPWOrbital_bases hST hT hdis hsat hPic p hp hp₀ ω hu χ hχ b hb K hK
  with_reducible refine hB.elim fun v hv ↦ ?_
  exact sLocalPW_growth_of_rapid_synthesis σ v u jetQ (hv σ).1 (hv σ).2.1 _hu
    (fun i ↦ 1 + ‖height(i.val.1)‖) (fun i ↦ le_add_of_nonneg_right (norm_nonneg _))
    (sLocalPW_level_rapid_synthesis hST hT hdis hsat hPic p hp hp₀ ω hu χ hχ b hb K hK) q _hq


/-- Paper: Theorem 8.4.3.4(3), p. 477. Every quotient class has rapidly decreasing
Fourier coefficients on the entire shifted system. -/
theorem sLocalPWOrbital_fourier_decay (x : Q) (N : ℕ) :
    ∃ C > (0 : ℝ), ∀ i : I, ‖jetQ i x‖ ≤ C / (1 + ‖height(i.val.1)‖) ^ N := by
  exact sLocalPW_fourier_decay_of_mem_zeroMoment χ p W (sLocalPW_zeroMomentLevel_le hST K χ) x N

end LevelBases

private theorem sLocalPW_rat_absNorm (v : Vℚ) :
    v.asIdeal.absNorm = (Rat.HeightOneSpectrum.primesEquiv v).val := by
  have h : Ideal.span {((Rat.HeightOneSpectrum.primesEquiv v).val : 𝓞 ℚ)} = v.asIdeal := by
    let e := Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)
    apply (Ideal.relIsoOfBijective e.toRingHom e.bijective).symm.injective
    change Ideal.map e.toRingHom _ = Ideal.map e.toRingHom _
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
    exact Rat.HeightOneSpectrum.span_natGenerator v
  rw [← h, RatRingOfIntegers.absNorm_span_natCast]

private theorem sLocalPW_rat_picard (S : Finset Vℚ) :
    Subsingleton (CommRing.Pic ((S : Set Vℚ).integer ℚ)) := by
  let A := (S : Set Vℚ).integer ℚ
  let M := Localization.submonoid (S : Set Vℚ)
  have : IsPrincipalIdealRing A := ⟨fun I ↦ by
    rw [← IsLocalization.map_under M A I]
    exact (IsPrincipalIdealRing.principal (I.under (𝓞 ℚ))).map_ringHom (algebraMap (𝓞 ℚ) A)⟩
  infer_instance

private theorem sLocalPW_rat_under (v : Vℚ) : v.under (𝓞 ℚ) = v :=
  HeightOneSpectrum.ext rfl

private theorem sLocalPW_rat_saturated (S : Finset Vℚ) : IsSaturatedPlaceSet S := by
  intro v w hv hw
  have he := (sLocalPW_rat_under w).symm.trans (hw.trans (sLocalPW_rat_under v))
  exact he.symm ▸ hv


private theorem sLocalPW_trivial_unramified (h : S ⊆ T) :
    ∃ hu : NormOneCharacterUnramifiedOutside (F := F) 1 S,
      (1 : PontryaginDual J₁(T)) = descend(h, 1, hu) := by
  let hu : NormOneCharacterUnramifiedOutside (F := F) 1 S :=
    ⟨⟨1, (mem_unramifiedOutside_iff F S 1).mpr fun _ _ _ ↦ rfl⟩, fun _ ↦ rfl⟩
  exact ⟨hu, ((normOneCharacterUnramifiedOutside_iff (F := F) (S := T) 1).mp (hu.mono h)).unique
    (fun _ _ _ _ _ ↦ rfl) (sLocalNormOneCharacter_apply 1 (hu.mono h))⟩

private theorem sLocalPW_rat_primary (T : Finset Vℚ) (w : Vℚ) (hw : w ∈ T) :
    sLocalPrimaryPlaces T w = {w} := by
  ext z
  rw [mem_sLocalPrimaryPlaces, Finset.mem_singleton]
  have hz : z.under (𝓞 ℚ) = z := HeightOneSpectrum.ext rfl
  exact ⟨fun h ↦ hz.symm.trans h.2, fun he ↦ ⟨he ▸ hw, hz.trans he⟩⟩

/-- The global support cutoffs separate classes. For each idele class choose a
cutoff whose lower support endpoint is twice its module. -/
private theorem sLocalPW_zero_of_all_invariant {S₀ : Finset V} (hST : S ⊆ T)
    (hT : T = S ∪ S₀) (hdis : Disjoint S S₀) (hsat : IsSaturatedPlaceSet S₀)
    (hPic : PicTrivial) (ω : PontryaginDual C₁) (hu : NormOneCharacterUnramifiedOutside ω S)
    (χ : PontryaginDual J₁(T)) (hχ : χ = descend(hST, ω, hu)) (x : Θ(T, χ))
    (hx : ∀ Y > (0 : ℝ), x ∈ invPW(hST, Y, χ)) : x = 0 := by
  subst χ
  let hω := hu.mono hST
  obtain ⟨f, hf⟩ := (sLocalHomogeneousAdelicTheta F T (descend(hST, ω, hu))).ker.mkQ_surjective x
  have hzero : homogeneousAdelicThetaLinearMap F ω (sAdeleSchwartzToGlobal F T f) = 0 := by
    ext g
    let r : ℝ := (ideleClassNorm F g).val
    let b := sLocalPWCutoff S 1
    have hr : 0 < r := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (Units.ne_zero _))
    have hb : 0 < b := sLocalPWCutoff_pos S one_pos
    let Y := (2 * r * b)⁻¹
    have hY : 0 < Y := inv_pos.mpr (mul_pos (mul_pos two_pos hr) hb)
    have hb' : sLocalPWCutoff S Y = Y * b := by simp [b, sLocalPWCutoff]
    have he : (sLocalPWCutoff S Y)⁻¹ = 2 * r := by rw [hb']; dsimp only [Y]; field_simp
    have hs := sLocalInvariantPW_closed_globalSupport hST hT hdis hsat hPic ω hu Y hY f
      (hf.symm ▸ hx Y hY)
    apply image_eq_zero_of_notMem_tsupport
    intro hg
    have h := hs hg
    change (sLocalPWCutoff S Y)⁻¹ ≤ r at h
    linarith [he]
  have hi := (sLocalHomogeneousTheta_inductiveLimit hω).1 ⟨T, le_rfl⟩
  apply hi.injective
  rw [← hf, sLocalHomogeneousThetaToGlobal_mk, map_zero]
  exact (Submodule.Quotient.mk_eq_zero _).mpr (LinearMap.mem_ker.mpr hzero)

/-- Iterating a translation of module less than one, and translating the
invariant support estimate back, forces a whole invariant box to vanish. -/
private theorem sLocalPW_zero_of_contraction (hST : S ⊆ T) (χ : PontryaginDual J₁(T))
    (E : Submodule ℂ (Θ(T, χ))) (B : ℝ) (hB : 0 < B) (hE : E ≤ invPW(hST, B, χ))
    (hsep : ∀ x : Θ(T, χ), (∀ Y > (0 : ℝ), x ∈ invPW(hST, Y, χ)) → x = 0)
    (g : J(T)) (hg : ((m(T) g).val : ℝ) < 1)
    (hstable : ∀ x ∈ E, A(T, χ) g x ∈ E) : E = ⊥ := by
  let t : ℝ := (m(T) g).val
  have ht : 0 < t := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (Units.ne_zero _))
  refine eq_bot_iff.mpr fun x hx ↦ hsep x fun Y hY ↦ ?_
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hY hB) hg
  have hp (k : ℕ) : A(T, χ) (g^k) x ∈ E := by
    induction k with
    | zero => rw [pow_zero, map_one]; exact hx
    | succ k ih =>
      rw [pow_succ', map_mul]
      exact hstable _ ih
  have he : ((m(T) (g^n)⁻¹).val : ℝ) = (t^n)⁻¹ := by
    simp only [map_inv, map_pow, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val,
      NNReal.coe_inv, NNReal.coe_pow, t]
  have hBY : B ≤ ((m(T) (g^n)⁻¹).val : ℝ) * Y := by
    rw [he, ← div_eq_inv_mul]
    apply (le_div_iff₀ (pow_pos ht n)).mpr
    simpa only [mul_comm] using ((lt_div_iff₀ hB).mp hn).le
  have h := sLocalInvariantPW_translate_bound hST B Y _ (Or.inr rfl) χ (g^n)⁻¹ hBY _ (hE (hp n))
  change (A(T, χ) (g^n)⁻¹ * A(T, χ) (g^n)) x ∈ _ at h
  rw [← map_mul, inv_mul_cancel, map_one] at h
  exact h

/-- The kernel line in the trivial-type comparison survives at every positive level. -/
private theorem sLocalPW_absolute_ne_bot_of_trivial {S₀ : Finset V}
    (hST : S ⊆ T) (hT : T = S ∪ S₀) (hd : Disjoint S S₀) (hsat : IsSaturatedPlaceSet S₀)
    (hPic : PicTrivial) (p : Vℚ) (hp : (sLocalPrimaryPlaces T p).Nonempty)
    (hp₀ : sLocalPrimaryPlaces T p ⊆ S₀)
    (hu : NormOneCharacterUnramifiedOutside (F := F) 1 S)
    (hχ : (1 : PontryaginDual J₁(T)) = descend(hST, 1, hu))
    (X : ℝ) (hX : 0 < X) : absPW(hST, X, (1 : PontryaginDual J₁(T))) ≠ ⊥ := by
  let χ : PontryaginDual J₁(T) := 1
  let E := absPW(hST, X, χ)
  have h₁ := sLocalPWOrbital_eventually_equiv hST hT hd hsat hPic p hp hp₀ 1 hu χ hχ
    X hX (sLocalPWBox S X) (Or.inl rfl)
  have h₂ := sLocalPWOrbital_trivial_comparison hST hT hd hsat hPic p hp hp₀ 1 hu χ hχ rfl
  with_reducible refine h₁.elim fun _ h ↦ h.elim fun e _ ↦ h₂.elim fun L hL ↦ ?_
  intro hbot
  have hz (z : E) : z.val = 0 := hbot.le z.property
  have he : Subsingleton E := ⟨fun x y ↦ Subtype.ext ((hz x).trans (hz y).symm)⟩
  have hq : Subsingleton (SLocalPWOrbitalQuotient χ p E) :=
    ((Rₚ₀(p, χ)).comap E.subtype).mkQ_surjective.subsingleton
  let e' : SLocalPWOrbitalQuotient χ p E ≃L[ℂ] SLocalPWOrbitalQuotient χ p (H₀(χ)) := e
  have hD : Subsingleton (SLocalPWOrbitalQuotient χ p (H₀(χ))) := e'.surjective.subsingleton
  have hk : Subsingleton L.ker := inferInstance
  have hdim : Module.finrank ℂ L.ker = 0 := Module.finrank_zero_of_subsingleton
  exact Nat.zero_ne_one (hdim.symm.trans hL.2.1)

/-- On each closed absolute level the inserted singleton principal value is the
difference of the identity and the uniformizer action. -/
private theorem sLocalPW_box_singleton_difference (hST : S ⊆ T) (v : T) (hv : v.val ∉ S)
    (h : ({v.val} : Finset V) ⊆ T) (χ : PontryaginDual J₁(T)) :
    ∃ c : J(T), ((m(T) c).val : ℝ) = (v.val.asIdeal.absNorm : ℝ)⁻¹ ∧
      ∀ (X : ℝ) (x : Θ(T, χ)), x ∈ absPW(hST, X, χ) → PV(h, χ) x = x - A(T, χ) c x := by
  obtain ⟨p, hp⟩ := (Valued.v : Valuation (v.val.adicCompletion F)
    (WithZero (Multiplicative ℤ))).exists_isUniformizer_of_isCyclic_of_nontrivial
  let u := sLocalPW_singlePlaceUnit v (Units.mk0 p.val hp.ne_zero)
  let c : J(T) := QuotientGroup.mk u
  refine ⟨c, sLocalPW_singlePlaceUnit_norm v p hp, fun X x hx ↦ ?_⟩
  let D := (sLocalPWCompactTests hST (sLocalPWBox S X) ⊓ Z₀(T)).map (q(T, χ))
  have hz : (D : Set (Θ(T, χ))) ⊆ {z | PV(h, χ) z = z - A(T, χ) c z} := by
    rintro _ ⟨f, ⟨hf, _⟩, rfl⟩
    obtain ⟨g, rfl, _⟩ := (mem_sLocalPWCompactTests hST _ f).mp hf
    change PV(h, χ) (q(T, χ) (Π(hST) g)) = q(T, χ) (Π(hST) g) - A(T, χ) (QuotientGroup.mk u) (q(T, χ) (Π(hST) g))
    rw [(existsUnique_sLocalHomogeneousThetaAction (F := F) (S := T) χ).exists.choose_spec.2]
    change PV(h, χ) (Submodule.Quotient.mk (Π(hST) g)) = _
    rw [sLocalHomogeneousThetaPrincipalValue_mk]
    change q(T, χ) (sAdelePrincipalValue F h (Π(hST) g)) = _
    rw [sLocalPW_principalValue_singleton_test hST v hv h p hp, map_sub]
  let : TopologicalSpace.MetrizableSpace (Θ(T, χ)) := (sLocalHomogeneousThetaSpace_frechet χ).choose_spec.2.1
  exact closure_minimal hz (isClosed_eq (sLocalHomogeneousThetaPrincipalValue_isClosedEmbedding h χ).continuous
    (continuous_id.sub (A(T, χ) c).continuous)) hx

/-- Shrinking the real and dyadic components of the base unit to norm one
half gives module one quarter and doubles the two Fourier radii. -/
private theorem sLocalPW_rat_box_dilation (v : Vℚ) (hv : v.asIdeal.absNorm = 2)
    {T : Finset Vℚ} (h : {v} ⊆ T) (χ : PontryaginDual (sIdeleQuotientNorm ℚ T).ker) :
    ∃ g : SIdeleQuotient ℚ T, (((sIdeleQuotientNorm ℚ T) g).val : ℝ) = 1 / 4 ∧
      ∀ X > (0 : ℝ), ∀ x ∈ sLocalAbsolutePW h (X / 3) (sAdelePolarSubspace ℚ T) χ,
        (existsUnique_sLocalHomogeneousThetaAction χ).exists.choose g x ∈
          sLocalAbsolutePW h X (sAdelePolarSubspace ℚ T) χ := by
  classical
  let S : Finset Vℚ := {v}
  have ht (w : InfinitePlace ℚ) : (2 : w.Completion) ≠ 0 := by
    intro hz
    have hh := congrArg (InfinitePlace.Completion.extensionEmbedding w) hz
    rw [map_ofNat, map_zero] at hh
    norm_num at hh
  let a (w : InfinitePlace ℚ) : w.Completionˣ := (Units.mk0 2 (ht w))⁻¹
  let u := (ContinuousMulEquiv.prodUnits (InfiniteAdeleRing ℚ)
    ((w : S) → w.val.adicCompletion ℚ)).symm
    ((ContinuousMulEquiv.piUnits (M := fun w : InfinitePlace ℚ ↦ w.Completion)).symm a,
      (ContinuousMulEquiv.piUnits (M := fun w : S ↦ w.val.adicCompletion ℚ)).symm
        (fun w ↦ sLocalOrbitalUniformizer w))
  have ha (w : InfinitePlace ℚ) : ‖u.val.1 w‖ ^ w.mult = (2 : ℝ)⁻¹ := by
    have hre : w.IsReal := Subsingleton.elim Rat.infinitePlace w ▸ Rat.isReal_infinitePlace
    change ‖(2 : w.Completion)⁻¹‖ ^ w.mult = _
    rw [hre.mult_eq_one, pow_one, norm_inv,
      ← (InfinitePlace.Completion.isometry_extensionEmbedding w).norm_map_of_map_zero
        (map_zero _) (2 : w.Completion), map_ofNat]
    norm_num
  have hf (w : S) : ‖u.val.2 w‖ = (2 : ℝ)⁻¹ := by
    have hw : w.val = v := Finset.mem_singleton.mp w.property
    change ‖(sLocalOrbitalUniformizer w).val‖ = _
    rw [sLocalOrbitalUniformizer_norm, hw, hv, Nat.cast_ofNat]
  have hu : ((sIdeleNorm ℚ S u).val : ℝ) = 1 / 4 := by
    rw [← sLocalPWProduct_unit]
    change (∏ w : InfinitePlace ℚ, ‖u.val.1 w‖ ^ w.mult) * (∏ w : S, ‖u.val.2 w‖) = _
    simp_rw [ha, hf]
    norm_num [S]
  obtain ⟨g, hg, hgX⟩ := sLocalPW_box_action_of_unit h χ u
  refine ⟨g, hg ▸ hu, fun X hX ↦ hgX _ _ fun x hx ↦ ⟨fun w ↦ ?_, fun w ↦ ?_⟩⟩
  · have hh := hx.1 w
    change ‖u.val.1 w * x.1 w‖ ^ w.mult ≤ X / 3 at hh
    rw [norm_mul, mul_pow, ha] at hh
    linarith
  · have hh := hx.2 w
    change ‖u.val.2 w * x.2 w‖ ≤ X / 3 at hh
    rw [norm_mul, hf] at hh
    linarith

/-- If a third-sized box can be doubled in each base coordinate by a unit
of module one quarter, inverse uniformizer translation cannot always land
in that smaller box. Otherwise the original box would admit a contraction. -/
private theorem sLocalPW_box_obstruction {S₀ : Finset V}
    (h : S ⊆ T) (hT : T = S ∪ S₀) (hd : Disjoint S S₀) (hs : IsSaturatedPlaceSet S₀)
    (hc : PicTrivial) (w : Vℚ) (v : T) (hv : v.val ∉ S) (hw : v.val.asIdeal.absNorm = 3)
    (hR : sLocalPrimaryPlaces T w = {v.val}) (hp₀ : sLocalPrimaryPlaces T w ⊆ S₀)
    (hsR : IsSaturatedPlaceSet (sLocalPrimaryPlaces T w))
    (hu : NormOneCharacterUnramifiedOutside (F := F) 1 S)
    (hχ : (1 : PontryaginDual J₁(T)) = descend(h, 1, hu))
    (X : ℝ) (hX : 0 < X) (g : J(T)) (hg : ((m(T) g).val : ℝ) = 1 / 4)
    (hlarge : ∀ x ∈ absPW(h, X / 3, (1 : PontryaginDual J₁(T))),
        A(T, (1 : PontryaginDual J₁(T))) g x ∈ absPW(h, X, (1 : PontryaginDual J₁(T)))) :
    let χ : PontryaginDual J₁(T) := 1
    let E := fun b : ℝ ↦ absPW(h, b, χ)
    let P := PVₚ(w, χ)
    (E (X / 3)).map P ≤ E X ∧ ∃ x ∈ E X, P x ∈ E X ∧ x ∉ E (X / 3) := by
  classical
  intro χ E P
  have hp : (sLocalPrimaryPlaces T w).Nonempty := hR ▸ Finset.singleton_nonempty _
  have h₁ := sLocalAbsolutePW_principalValue h hT (sLocalPrimaryPlaces_subset T w)
    hp₀ hsR hd hs hc 1 hu χ hχ (X / 3) (div_pos hX (by norm_num))
  have hsize : size(sLocalPrimaryPlaces T w) * (X / 3) = X := by
    rw [hR, Finset.prod_singleton, hw]
    push_cast
    ring
  rw [hsize] at h₁
  refine ⟨h₁, ?_⟩
  let A := A(T, χ)
  have diff (R : Finset V) (hRT : R ⊆ T) (he : R = {v.val}) :
      ∃ c : J(T), ((m(T) c).val : ℝ) = (v.val.asIdeal.absNorm : ℝ)⁻¹ ∧
        ∀ x ∈ E X, PV(hRT, χ) x = x - A c x := by
    subst R
    obtain ⟨c, hn, hc⟩ := sLocalPW_box_singleton_difference h v hv hRT χ
    exact ⟨c, hn, hc X⟩
  obtain ⟨c, hc₀, hc₁⟩ := diff _ (sLocalPrimaryPlaces_subset T w) hR
  have hcinv : ((m(T) c⁻¹).val : ℝ) = 3 := by
    rw [map_inv, Units.val_inv_eq_inv_val, NNReal.coe_inv, hc₀, hw, inv_inv, Nat.cast_ofNat]
  have hstable (y) (hy : y ∈ E X) : A c⁻¹ y ∈ E X := sLocalAbsolutePW_translate h hX
    _ (Or.inr rfl) χ c⁻¹ (by rw [hcinv]; norm_num) y hy
  have hdiff (y) (hy : y ∈ E X) : P (A c⁻¹ y) ∈ E X := by
    have he := hc₁ _ (hstable _ hy)
    change P (A c⁻¹ y) = A c⁻¹ y - (A c * A c⁻¹) y at he
    rw [← map_mul, mul_inv_cancel, map_one] at he
    rw [he]
    exact (E X).sub_mem (hstable _ hy) hy
  by_contra! hone
  have hsmall (y) (hy : y ∈ E X) : A c⁻¹ y ∈ E (X / 3) := hone _ (hstable _ hy) (hdiff _ hy)
  have hnorm : ((m(T) (g * c⁻¹)).val : ℝ) < 1 := by
    rw [map_mul, Units.val_mul, NNReal.coe_mul, hg, hcinv]
    norm_num
  apply sLocalPW_absolute_ne_bot_of_trivial h hT hd hs hc w hp hp₀ hu hχ X hX
  exact sLocalPW_zero_of_contraction h χ (E X) _ (pow_pos hX _)
    (sLocalAbsolutePW_le_invariant h X hX _ χ)
    (sLocalPW_zero_of_all_invariant h hT hd hs hc 1 hu χ hχ) (g * c⁻¹) hnorm
      (fun y hy ↦ by rw [map_mul]; exact hlarge _ (hsmall y hy))

private theorem sLocalPW_rat_box_at_stage (v w : Vℚ) {T : Finset Vℚ} (h : {v} ⊆ T)
    (hv : v.asIdeal.absNorm = 2) (hw : w.asIdeal.absNorm = 3) (hne : w ∉ ({v} : Finset Vℚ))
    (hwT : w ∈ T) (hT : T = {v} ∪ {w}) (X : ℝ) (hX : 0 < X) :
    let χ : PontryaginDual (sIdeleQuotientNorm ℚ T).ker := 1
    let P := sLocalHomogeneousThetaPrincipalValue (F := ℚ) (sLocalPrimaryPlaces_subset T w) χ
    let E := fun Z : ℝ ↦ sLocalAbsolutePW h Z (sAdelePolarSubspace ℚ T) χ
    (E (X / 3)).map P ≤ E X ∧ ∃ x ∈ E X, P x ∈ E X ∧ x ∉ E (X / 3) := by
  intro χ P E
  have hd : Disjoint ({v} : Finset Vℚ) {w} := Finset.disjoint_singleton_right.mpr hne
  have hR := sLocalPW_rat_primary T w hwT
  have HH := sLocalPW_trivial_unramified (F := ℚ) (T := T) h
  have H := sLocalPW_rat_box_dilation v hv h χ
  have H₁ := sLocalPW_box_obstruction (F := ℚ) (T := T) (S₀ := {w})
    h hT hd (sLocalPW_rat_saturated _) (sLocalPW_rat_picard _) w ⟨w, hwT⟩ hne hw hR hR.le
  have H₂ := H₁ (sLocalPW_rat_saturated (sLocalPrimaryPlaces T w)) HH.choose HH.choose_spec X hX H.choose
  exact H₂ H.choose_spec.1 (H.choose_spec.2 X hX)

private theorem sLocalPW_at_two_and_three
    (G : ∀ (v w : Vℚ) (S T : Finset Vℚ), S ⊆ T → Prop)
    (H : ∀ (v w : Vℚ) (T : Finset Vℚ) (h : {v} ⊆ T),
      v.asIdeal.absNorm = 2 → w.asIdeal.absNorm = 3 → w ∉ ({v} : Finset Vℚ) →
      w ∈ T → T = {v} ∪ {w} → G v w {v} T h) :
    let v : Vℚ := Rat.HeightOneSpectrum.primesEquiv.symm ⟨2, Nat.prime_two⟩
    let w : Vℚ := Rat.HeightOneSpectrum.primesEquiv.symm ⟨3, Nat.prime_three⟩
    let S : Finset Vℚ := {v}
    let T : Finset Vℚ := insert w S
    let h : S ⊆ T := Finset.subset_insert _ _
    G v w S T h := by
  intro v w S T h
  have hv : v.asIdeal.absNorm = 2 := (sLocalPW_rat_absNorm v).trans
    (congrArg Subtype.val (Rat.HeightOneSpectrum.primesEquiv.apply_symm_apply _))
  have hw : w.asIdeal.absNorm = 3 := (sLocalPW_rat_absNorm w).trans
    (congrArg Subtype.val (Rat.HeightOneSpectrum.primesEquiv.apply_symm_apply _))
  have hne : w ∉ S := by
    intro hm
    have he := congrArg (fun z : Vℚ ↦ z.asIdeal.absNorm) (Finset.mem_singleton.mp hm)
    omega
  exact H v w T h hv hw hne (Finset.mem_insert_self _ _) (Finset.union_singleton _ _).symm

private theorem sLocalPW_strict_image {E : Type*} [AddCommGroup E] [Module ℂ E]
    (P : E →ₗ[ℂ] E) (hinj : Injective P) (D W H : Submodule ℂ E) (hD : D ≤ H) (hW : W ≤ H)
    (hm : D.map P ≤ W) (hw : ∃ x ∈ W, P x ∈ W ∧ x ∉ D) : D.map P < W ⊓ H.map P := by
  refine lt_of_le_of_ne (le_inf hm (Submodule.map_mono hD)) fun he ↦ ?_
  obtain ⟨x, hx, hPx, hsmall⟩ := hw
  have hmem : P x ∈ D.map P := he.symm ▸ ⟨hPx, Submodule.mem_map_of_mem (hW hx)⟩
  obtain ⟨y, hy, hxy⟩ := Submodule.mem_map.mp hmem
  exact hsmall (hinj hxy ▸ hy)

private theorem sLocalPW_rat_box_strict_at_stage (v w : Vℚ) {T : Finset Vℚ} (h : {v} ⊆ T)
    (hv : v.asIdeal.absNorm = 2) (hw : w.asIdeal.absNorm = 3) (hne : w ∉ ({v} : Finset Vℚ))
    (hwT : w ∈ T) (hT : T = {v} ∪ {w}) (X : ℝ) (hX : 0 < X) :
    let χ : PontryaginDual (sIdeleQuotientNorm ℚ T).ker := 1
    let P := sLocalHomogeneousThetaPrincipalValue (F := ℚ) (sLocalPrimaryPlaces_subset T w) χ
    let E := fun Z : ℝ ↦ sLocalAbsolutePW h Z (sAdelePolarSubspace ℚ T) χ
    let H := (sAdelePolarSubspace ℚ T).map (sLocalHomogeneousAdelicTheta ℚ T χ).ker.mkQ
    (E (X / 3)).map P < E X ⊓ H.map P := by
  intro χ P E H
  have h₀ := sLocalPW_rat_box_at_stage v w h hv hw hne hwT hT X hX
  have hle (b : ℝ) : E b ≤ H := sLocalPW_zeroMomentLevel_le h _ χ
  have hP := sLocalHomogeneousThetaPrincipalValue_isClosedEmbedding (F := ℚ) (sLocalPrimaryPlaces_subset T w) χ
  exact sLocalPW_strict_image P hP.injective _ _ H (hle _) (hle _) h₀.1 h₀.2

/-- Paper: Remark 8.4.3.5, p. 486. Over the rationals, with base finite place two
and added place three, the smaller absolute level has strictly smaller principal-value
image than the intersection at every cutoff equal to a nonnegative power of two. -/
theorem sLocalAbsolutePW_principalValue_range_strict (n : ℕ) :
    let v : Vℚ := Rat.HeightOneSpectrum.primesEquiv.symm ⟨2, Nat.prime_two⟩
    let w : Vℚ := Rat.HeightOneSpectrum.primesEquiv.symm ⟨3, Nat.prime_three⟩
    let S : Finset Vℚ := {v}
    let T : Finset Vℚ := insert w S
    let h : S ⊆ T := Finset.subset_insert _ _
    let χ : PontryaginDual (sIdeleQuotientNorm ℚ T).ker := 1
    let P := sLocalHomogeneousThetaPrincipalValue (F := ℚ) (sLocalPrimaryPlaces_subset T w) χ
    let E := fun X : ℝ ↦ sLocalAbsolutePW h X (sAdelePolarSubspace ℚ T) χ
    let H := (sAdelePolarSubspace ℚ T).map (sLocalHomogeneousAdelicTheta ℚ T χ).ker.mkQ
    (E ((2 : ℝ)^n / 3)).map P < E ((2 : ℝ)^n) ⊓ H.map P := by
  exact sLocalPW_at_two_and_three (fun _ w _ T h ↦
    let χ : PontryaginDual (sIdeleQuotientNorm ℚ T).ker := 1
    let P := sLocalHomogeneousThetaPrincipalValue (F := ℚ) (sLocalPrimaryPlaces_subset T w) χ
    let E := fun X : ℝ ↦ sLocalAbsolutePW h X (sAdelePolarSubspace ℚ T) χ
    let H := (sAdelePolarSubspace ℚ T).map (sLocalHomogeneousAdelicTheta ℚ T χ).ker.mkQ
    (E ((2 : ℝ)^n / 3)).map P < E ((2 : ℝ)^n) ⊓ H.map P)
    (fun v w T h hv hw hn hwT hT ↦ sLocalPW_rat_box_strict_at_stage v w h hv hw hn hwT hT _ (pow_pos (by norm_num) _))

private theorem sLocalPW_insert_bound {E : Type*} (D W U : Set E) (transform : E → E)
    (hW : W ⊆ U) (h : ∃ x ∈ W, transform x ∈ W ∧ x ∉ D) :
    ∃ x ∈ W, x ∈ U ∧ transform x ∈ W ∧ x ∉ D := by
  obtain ⟨x, hx, hPx, hsmall⟩ := h
  exact ⟨x, hx, hW hx, hPx, hsmall⟩

private theorem sLocalPW_rat_square_at_stage (v w : Vℚ) {T : Finset Vℚ} (h : {v} ⊆ T)
    (hv : v.asIdeal.absNorm = 2) (hw : w.asIdeal.absNorm = 3) (hne : w ∉ ({v} : Finset Vℚ))
    (hwT : w ∈ T) (hT : T = {v} ∪ {w}) :
    let χ : PontryaginDual (sIdeleQuotientNorm ℚ T).ker := 1
    let P := sLocalHomogeneousThetaPrincipalValue (F := ℚ) (sLocalPrimaryPlaces_subset T w) χ
    let E := fun Z : ℝ ↦ sLocalAbsolutePW h Z (sAdelePolarSubspace ℚ T) χ
    ∃ x ∈ E 1, x ∈ sLocalInvariantPW h 1 (sAdelePolarSubspace ℚ T) χ ∧
      P x ∈ E 1 ∧ x ∉ E (1 / 3) := by
  intro χ P E
  have h₀ := sLocalPW_rat_box_at_stage v w h hv hw hne hwT hT 1 one_pos
  have hi := sLocalAbsolutePW_le_invariant h 1 one_pos (sAdelePolarSubspace ℚ T) χ
  rw [one_pow] at hi
  exact sLocalPW_insert_bound _ _ _ P hi h₀.2

/-- Paper: Definition 8.4.3.3, p. 476. In the rational example of Remark 8.4.3.5
the upper invariant level and the lower box admit a compatible pair with no lift to
the upper box at one third. -/
theorem sLocalPW_principalValue_left_square :
    let v : Vℚ := Rat.HeightOneSpectrum.primesEquiv.symm ⟨2, Nat.prime_two⟩
    let w : Vℚ := Rat.HeightOneSpectrum.primesEquiv.symm ⟨3, Nat.prime_three⟩
    let S : Finset Vℚ := {v}
    let T : Finset Vℚ := insert w S
    let h : S ⊆ T := Finset.subset_insert _ _
    let χ : PontryaginDual (sIdeleQuotientNorm ℚ T).ker := 1
    let P := sLocalHomogeneousThetaPrincipalValue (F := ℚ) (sLocalPrimaryPlaces_subset T w) χ
    let E := fun X : ℝ ↦ sLocalAbsolutePW h X (sAdelePolarSubspace ℚ T) χ
    ∃ x ∈ E 1, x ∈ sLocalInvariantPW h 1 (sAdelePolarSubspace ℚ T) χ ∧
      P x ∈ E 1 ∧ x ∉ E (1 / 3) := by
  exact sLocalPW_at_two_and_three (fun _ w _ T h ↦
    let χ : PontryaginDual (sIdeleQuotientNorm ℚ T).ker := 1
    let P := sLocalHomogeneousThetaPrincipalValue (F := ℚ) (sLocalPrimaryPlaces_subset T w) χ
    let E := fun X : ℝ ↦ sLocalAbsolutePW h X (sAdelePolarSubspace ℚ T) χ
    ∃ x ∈ E 1, x ∈ sLocalInvariantPW h 1 (sAdelePolarSubspace ℚ T) χ ∧
      P x ∈ E 1 ∧ x ∉ E (1 / 3))
    (fun v w T h hv hw hn hwT hT ↦ sLocalPW_rat_square_at_stage v w h hv hw hn hwT hT)

end PWOrbitalQuotients

section ArchimedeanPoles

local notation "Xₛ" => QuasiCharacter J(S)
local notation "fullPV(" ω ")" => (PV((Finset.Subset.refl S), ω)).range
local notation "noPoles(" ω ")" => sLocalThetaPoleBound (F := F) (S := S) ω (fun _ ↦ 0)
local notation "chart(" c ")" => quasiCharacterNormTwist (m(S))
  (isProperMap_sIdeleQuotientNorm F S).continuous c
local notation "shift(" c ", " z ")" => chart(c) z
local notation "arch(" c ")" => sLocalArchPolePlaces (F := F) (S := S) c
local notation "depths" => (InfinitePlace F → ℕ)

/-- Paper: Notation 8.3.3.1, p. 458.
The selected centers on a component are among the first specified number of poles
at one or more archimedean places, starting at the rightmost pole. -/
def sLocalGammaPoleCutoff (ω : PontryaginDual J₁(S)) (N : depths) : Set Xₛ :=
  {c | onComponent(c, ω) ∧
    ∃ w ∈ arch(c), ({t : ℝ | 0 < t ∧ w ∈ arch(shift(c, (t : ℂ)))} : Set ℝ).encard ≤ N w}

variable (S) in
/-- Paper: Notation 8.3.3.1, p. 458.
The zero cutoff selects the trivial quasi-character on the trivial component
and excludes its shift down by two. -/
theorem sLocalGammaPoleCutoff_zero :
    (1 : Xₛ) ∈ sLocalGammaPoleCutoff (F := F) (S := S) 1 (fun _ ↦ 0) ∧
      shift((1 : Xₛ), (-2 : ℂ)) ∉ sLocalGammaPoleCutoff (F := F) (S := S) 1 (fun _ ↦ 0) := by
  classical
  -- Twisting twice adds the exponents.
  have htw (a z : ℂ) : shift(shift((1 : Xₛ), a), z) = shift((1 : Xₛ), z + a) := by
    ext1 g
    change (1 : Xₛ) g * _ ^ a * _ ^ z = (1 : Xₛ) g * _ ^ (z + a)
    rw [add_comm, Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr
      (NNReal.coe_ne_zero.mpr (m(S) g).ne_zero)), mul_assoc]
  have h10 : shift((1 : Xₛ), 0) = 1 := by
    ext1 g
    change (1 : Xₛ) g * _ ^ (0 : ℂ) = (1 : Xₛ) g
    rw [Complex.cpow_zero, mul_one]
  -- The archimedean Euler factor along the chart through the trivial character.
  let G : InfinitePlace F → ℂ → ℂ := fun w s ↦
    if w.IsReal then Complex.Gammaℝ s else Complex.Gammaℂ s / 2
  have hres (w : InfinitePlace F) (s : ℂ) (g : w.Completionˣ) :
      sLocalInfiniteRestriction w (shift((1 : Xₛ), s)) g =
        ((((Units.map nnNormHom.toMonoidHom ^ w.mult : w.Completionˣ →* ℝ≥0ˣ) g : ℝ≥0) : ℝ) :
          ℂ) ^ s := by
    have h1 : shift((1 : Xₛ), s) = quasiCharacterNormTwist (m(S))
        (isProperMap_sIdeleQuotientNorm F S).continuous
        ((⟨Circle.coeHom, continuous_subtype_val⟩ : Circle →ₜ* ℂ).comp
          (1 : PontryaginDual J(S))) s := by
      ext1 x
      change (1 : ℂ) * _ = ((1 : Circle) : ℂ) * _
      rw [Circle.coe_one]
      rfl
    rw [h1]
    exact sLocalInfiniteRestriction_normTwist w s g
  have hE (w : InfinitePlace F) (s : ℂ) :
      infiniteLocalEulerFactor w (sLocalInfiniteRestriction w (shift((1 : Xₛ), s))) = G w s := by
    by_cases hw : w.IsReal
    · let e := (InfinitePlace.Completion.ringEquivRealOfIsReal hw).symm
      have hshape : ∀ x : ℝˣ, sLocalInfiniteRestriction w (shift((1 : Xₛ), s))
          (Units.map e.toMonoidHom x) =
            (‖(x : ℝ)‖ : ℂ) ^ s * (if 0 < (x : ℝ) then 1 else (-1 : ℂ)) ^ (0 : Fin 2).val := by
        intro x
        have hn : ‖(e (x : ℝ) : w.Completion)‖ = ‖(x : ℝ)‖ :=
          (InfinitePlace.Completion.isometryEquivRealOfIsReal hw).symm.isometry.norm_map_of_map_zero
            (map_zero e) (x : ℝ)
        have hm : (((Units.map nnNormHom.toMonoidHom ^ w.mult : w.Completionˣ →* ℝ≥0ˣ)
            (Units.map e.toMonoidHom x) : ℝ≥0) : ℝ) = ‖(x : ℝ)‖ := by
          simp [InfinitePlace.mult, hw, hn]
        rw [hres, hm, Fin.val_zero, pow_zero, mul_one]
      have hq := (realLocalEulerParameters w hw (sLocalInfiniteRestriction w
        (shift((1 : Xₛ), s)))).unique (realLocalEulerParameters w hw
          (sLocalInfiniteRestriction w (shift((1 : Xₛ), s)))).exists.choose_spec
        (y₂ := (s, 0)) hshape
      simp only [infiniteLocalEulerFactor, hw, ↓reduceDIte, hq, G, ite_true, Fin.val_zero,
        Nat.cast_zero, add_zero]
    · have hwc := InfinitePlace.not_isReal_iff_isComplex.mp hw
      let e := (InfinitePlace.Completion.ringEquivComplexOfIsComplex hwc).symm
      have hshape : ∀ x : ℂˣ, sLocalInfiniteRestriction w (shift((1 : Xₛ), s))
          (Units.map e.toMonoidHom x) =
            ((‖(x : ℂ)‖ ^ 2 : ℝ) : ℂ) ^ s * ((x : ℂ) / (‖(x : ℂ)‖ : ℂ)) ^ (0 : ℤ) := by
        intro x
        have hn : ‖(e (x : ℂ) : w.Completion)‖ = ‖(x : ℂ)‖ :=
          (InfinitePlace.Completion.isometryEquivComplexOfIsComplex
            hwc).symm.isometry.norm_map_of_map_zero (map_zero e) (x : ℂ)
        have hm : (((Units.map nnNormHom.toMonoidHom ^ w.mult : w.Completionˣ →* ℝ≥0ˣ)
            (Units.map e.toMonoidHom x) : ℝ≥0) : ℝ) = ‖(x : ℂ)‖ ^ 2 := by
          simp [InfinitePlace.mult, hw, hn]
        rw [hres, hm, zpow_zero, mul_one]
      have hq := (complexLocalEulerParameters w hwc (sLocalInfiniteRestriction w
        (shift((1 : Xₛ), s)))).unique (complexLocalEulerParameters w hwc
          (sLocalInfiniteRestriction w (shift((1 : Xₛ), s)))).exists.choose_spec
        (y₂ := (s, 0)) hshape
      simp only [infiniteLocalEulerFactor, hw, ↓reduceDIte, hq, G, ite_false, Int.natAbs_zero,
        Nat.cast_zero, zero_div, add_zero]
  -- `G w` has a pole at zero and is regular at every positive real point.
  have hinv (w : InfinitePlace F) : Differentiable ℂ (fun s ↦ (G w s)⁻¹) := by
    by_cases hw : w.IsReal
    · simpa only [G, hw, ite_true] using Complex.differentiable_Gammaℝ_inv
    · simp only [G, hw, ite_false, inv_div]
      exact Complex.differentiable_Gammaℂ_inv.const_mul 2
  have hmer (w : InfinitePlace F) (x : ℂ) : MeromorphicAt (G w) x := by
    convert ((hinv w).analyticAt x).meromorphicAt.inv using 1
    funext s
    simp
  have hpole (w : InfinitePlace F) : meromorphicOrderAt (G w) 0 < 0 := by
    have hlim : ∃ c ≠ (0 : ℂ), Tendsto (fun s ↦ s * G w s) (𝓝[≠] 0) (𝓝 c) := by
      by_cases hw : w.IsReal
      · exact ⟨2, two_ne_zero, by simpa only [G, hw, ite_true] using Complex.Gammaℝ_residue_zero⟩
      · refine ⟨1, one_ne_zero, ?_⟩
        have := Complex.Gammaℂ_residue_zero.div_const 2
        simp only [div_self (two_ne_zero' ℂ)] at this
        simpa only [G, hw, ite_false, mul_div_assoc] using this
    have h0 := (tendsto_ne_zero_iff_meromorphicOrderAt_eq_zero
      (analyticAt_id.meromorphicAt.mul (hmer w 0))).mp hlim
    have hm := meromorphicOrderAt_mul (f := id) analyticAt_id.meromorphicAt (hmer w 0)
    change meromorphicOrderAt (id * G w) 0 = 0 at h0
    rw [hm, meromorphicOrderAt_id] at h0
    cases hn : meromorphicOrderAt (G w) 0 with
    | top => rw [hn] at h0; simp at h0
    | coe n =>
      rw [hn] at h0
      have : 1 + n = 0 := by exact_mod_cast h0
      exact_mod_cast (by omega : n < 0)
  have hreg (w : InfinitePlace F) (t : ℝ) (ht : 0 < t) :
      ¬ meromorphicOrderAt (fun z ↦ G w (z + t)) 0 < 0 := by
    have hne : (G w t)⁻¹ ≠ 0 := by
      refine inv_ne_zero ?_
      by_cases hw : w.IsReal
      · simpa only [G, hw, ite_true] using Complex.Gammaℝ_ne_zero_of_re_pos (by simpa using ht)
      · simp only [G, hw, ite_false, Complex.Gammaℂ_def]
        refine div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ?_) ?_) two_ne_zero
        · exact (Complex.cpow_ne_zero_iff_of_exponent_ne_zero (by simpa using ht.ne')).mpr
            (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        · exact Complex.Gamma_ne_zero_of_re_pos (by simpa using ht)
    have han : AnalyticAt ℂ (fun z ↦ ((G w (z + t))⁻¹)⁻¹) 0 :=
      (((hinv w).analyticAt _).comp (f := fun z : ℂ ↦ z + t) (by fun_prop)).inv
        (by simpa using hne)
    simp only [inv_inv] at han
    exact not_lt.mpr han.meromorphicOrderAt_nonneg
  have harch (a : ℂ) (w : InfinitePlace F) :
      w ∈ arch(shift((1 : Xₛ), a)) ↔ meromorphicOrderAt (fun z ↦ G w (z + a)) 0 < 0 := by
    simp only [sLocalArchPolePlaces, Finset.mem_filter, Finset.mem_univ, true_and]
    refine iff_of_eq (congrArg (· < 0) (congrArg (meromorphicOrderAt · 0) ?_))
    funext z
    rw [htw, hE]
  have h1 (w : InfinitePlace F) : w ∈ arch((1 : Xₛ)) := by
    rw [← h10, harch]
    simpa only [add_zero] using hpole w
  refine ⟨⟨?_, Classical.arbitrary _, h1 _, ?_⟩, ?_⟩
  · ext g
    change (1 : ℂ) = ((1 : Circle) : ℂ)
    rw [Circle.coe_one]
  · have hempty : {t : ℝ | 0 < t ∧ Classical.arbitrary (InfinitePlace F) ∈
        arch(shift((1 : Xₛ), (t : ℂ)))} = ∅ :=
      Set.eq_empty_of_forall_notMem fun t ⟨ht, hw⟩ ↦ hreg _ t ht ((harch _ _).mp hw)
    rw [hempty, Set.encard_empty]
    exact zero_le
  · rintro ⟨-, w, -, hcard⟩
    have h2 : (2 : ℝ) ∈ {t : ℝ | 0 < t ∧ w ∈ arch(shift(shift((1 : Xₛ), (-2 : ℂ)), (t : ℂ)))} := by
      refine ⟨two_pos, ?_⟩
      rw [htw, show ((2 : ℝ) : ℂ) + -2 = 0 by push_cast; ring, h10]
      exact h1 w
    have hc : _ ≤ (0 : ℕ∞) := hcard
    exact (Set.encard_pos.mpr ⟨2, h2⟩).ne' (nonpos_iff_eq_zero.mp hc)

local notation "ΓIndex(" ω ", " U ")" =>
  {j : Xₛ × ℕ // onComponent(j.1, ω) ∧ j.1 ∈ U ∧ 0 < j.2 ∧ j.2 ≤ (arch(j.1)).card}
local notation "ΓCoeff(" ω ", " j ")" =>
  ((sLocalThetaPrincipalPartCoeff (F := F) (S := S) ω (j).val.1 (j).property.1 (j).val.2).comp
    (fullPV(ω)).subtypeL)

/-- Paper: Notation 8.3.3.1, p. 458.
The filtered subspace of the full finite principal-value image has no poles at
the selected archimedean centers. It carries the induced topology. -/
def sLocalGammaFiltration (ω : PontryaginDual J₁(S)) (N : depths) :
    Submodule ℂ (fullPV(ω)) :=
  ⨅ j : ΓIndex(ω, sLocalGammaPoleCutoff (F := F) (S := S) ω N), (ΓCoeff(ω, j)).ker

/-- On a full finite principal value only archimedean poles remain. Express the
pole bound of §4.3.4 in the norm coordinate centered at the given character. -/
private theorem gammaFiltration_principalValue_bound (g : B(S)) (c : Xₛ) :
    sLocalPolarMultiplicity (sAdelePrincipalValue F (Finset.Subset.refl S) g) c ≤
      (arch(c)).card := by
  classical
  obtain ⟨χ, a, rfl⟩ := exists_sLocalNormTwist (F := F) (S := S) c
  let d : Xₛ := (⟨Circle.coeHom, continuous_subtype_val⟩ : Circle →ₜ* ℂ).comp χ
  have translate (H : Xₛ → ℂ) :
      meromorphicOrderAt (fun z : ℂ ↦ H (shift(shift(d, a), z))) 0 =
        meromorphicOrderAt (fun z : ℂ ↦ H (shift(d, z))) a := by
    have e : (fun z : ℂ ↦ H (shift(shift(d, a), z))) =
        (fun z : ℂ ↦ H (shift(d, z))) ∘ (· + a) := by
      funext z
      rw [normTwist_normTwist]
      rfl
    rw [e, meromorphicOrderAt_comp_add_const_eq_meromorphicOrderAt, zero_add]
  have places : (arch(shift(d, a))).card = sLocalArchimedeanPoleMultiplicity χ a := by
    unfold sLocalArchPolePlaces sLocalArchimedeanPoleMultiplicity
    apply congrArg Finset.card
    apply Finset.filter_congr
    intro w _
    rw [translate (fun b ↦ infiniteLocalEulerFactor w (sLocalInfiniteRestriction w b))]
  let p := sAdelePrincipalValue F (Finset.Subset.refl S) g
  change (-(meromorphicOrderAt (fun z : ℂ ↦ sLocalIdelicZFunction p (shift(shift(d, a), z))) 0).untop₀).toNat ≤ _
  rw [translate (sLocalIdelicZFunction p), places]
  have hb := sLocalIdelicZFunction_principalValue_pole_bound g χ a
  change ((-(sLocalArchimedeanPoleMultiplicity χ a : ℤ) : ℤ) : WithTop ℤ) ≤
    meromorphicOrderAt (fun z : ℂ ↦ sLocalIdelicZFunction p (shift(d, z))) a at hb
  generalize meromorphicOrderAt (fun z : ℂ ↦ sLocalIdelicZFunction p (shift(d, z))) a = o at hb ⊢
  induction o using WithTop.recTopCoe with
  | top => simp
  | coe n =>
    have hn := WithTop.coe_le_coe.mp hb
    simp only [WithTop.untop₀_coe]
    omega

/-- Paper: Notation 8.3.3.1, p. 458.
A class in the full finite principal-value image is in a filtered stage exactly
when its representative's Mellin transform has no poles at the selected centers. -/
theorem mem_sLocalGammaFiltration (ω : PontryaginDual J₁(S)) (N : depths)
    (x : fullPV(ω)) (f : B(S)) (_hf : q(S, ω) f = x.val) :
    x ∈ sLocalGammaFiltration ω N ↔
      ∀ c ∈ sLocalGammaPoleCutoff (F := F) (S := S) ω N,
        0 ≤ meromorphicOrderAt (fun z : ℂ ↦ sLocalIdelicZFunction f (shift(c, z))) 0 := by
  classical
  change (x ∈ ⨅ j : ΓIndex(ω, sLocalGammaPoleCutoff (F := F) (S := S) ω N),
    (ΓCoeff(ω, j)).ker) ↔ _
  rw [Submodule.mem_iInf]
  constructor
  · intro h c hc
    rw [← sLocalPolarMultiplicity_eq_zero_iff]
    by_contra hne
    let k := sLocalPolarMultiplicity f c
    have hk : 0 < k := Nat.pos_of_ne_zero hne
    let L := sLocalThetaPrincipalPartCoeff ω c hc.1 k
    have hL : L x.val ≠ 0 := by
      rw [← _hf]
      exact mem_sLocalThetaPoleBound_iff_leading (sLocalZ_centered f c).1 hk rfl
    obtain ⟨y, hy⟩ := x.property
    obtain ⟨g, rfl⟩ := (Submodule.mkQ_surjective _) y
    have hg : sLocalPrincipalPartCoeff c k (sAdelePrincipalValue F (Finset.Subset.refl S) g) ≠ 0 := by
      rw [← hy] at hL
      exact hL
    have hle := (sLocalPrincipalPartCoeff_ne_zero_imp_pole c k hk _ hg).2.1
    let j : ΓIndex(ω, sLocalGammaPoleCutoff (F := F) (S := S) ω N) :=
      ⟨(c, k), hc.1, hc, hk, hle.trans (gammaFiltration_principalValue_bound g c)⟩
    exact hL (h j)
  · intro h j
    change sLocalThetaPrincipalPartCoeff ω j.val.1 j.property.1 j.val.2 x.val = 0
    rw [← _hf]
    change sLocalPrincipalPartCoeff j.val.1 j.val.2 f = 0
    by_contra hne
    have hle := (sLocalPrincipalPartCoeff_ne_zero_imp_pole _ _ j.property.2.2.1 f hne).2.1
    rw [(sLocalPolarMultiplicity_eq_zero_iff f _).2 (h _ j.property.2.1)] at hle
    exact (not_lt_of_ge hle) j.property.2.2.1

/-- Paper: Notation 8.3.3.1, p. 458.
The denominator of the archimedean polar quotient is the subspace with entire Mellin transform.
Deviation: Uses the equivalent zero-pole-bound model for the theta image of S₀₀ from §8.2. -/
def sLocalGammaEntireSubmodule (ω : PontryaginDual J₁(S)) : Submodule ℂ (fullPV(ω)) :=
  (noPoles(ω)).comap (fullPV(ω)).subtype

local notation "Γker(" ω ")" => sLocalGammaEntireSubmodule (F := F) (S := S) ω

/-- Paper: Notation 8.3.3.1, p. 458.
The archimedean polar quotient divides the full finite principal-value image
by the subspace with entire Mellin transform, and carries the quotient topology.

This is a `def` with its own instances, not an `abbrev`, so that instance terms over it do
not spell out its definition (#5398). -/
def SLocalGammaOrbitalQuotient (ω : PontryaginDual J₁(S)) := fullPV(ω) ⧸ Γker(ω)

namespace SLocalGammaOrbitalQuotient

instance instAddCommGroup (ω : PontryaginDual J₁(S)) :
    AddCommGroup (SLocalGammaOrbitalQuotient ω) :=
  inferInstanceAs (AddCommGroup (fullPV(ω) ⧸ Γker(ω)))

instance instModule (ω : PontryaginDual J₁(S)) : Module ℂ (SLocalGammaOrbitalQuotient ω) :=
  inferInstanceAs (Module ℂ (fullPV(ω) ⧸ Γker(ω)))

instance instTopologicalSpace (ω : PontryaginDual J₁(S)) :
    TopologicalSpace (SLocalGammaOrbitalQuotient ω) :=
  inferInstanceAs (TopologicalSpace (fullPV(ω) ⧸ Γker(ω)))

instance instIsTopologicalAddGroup (ω : PontryaginDual J₁(S)) :
    IsTopologicalAddGroup (SLocalGammaOrbitalQuotient ω) :=
  inferInstanceAs (IsTopologicalAddGroup (fullPV(ω) ⧸ Γker(ω)))

instance instContinuousSMul (ω : PontryaginDual J₁(S)) :
    ContinuousSMul ℂ (SLocalGammaOrbitalQuotient ω) :=
  inferInstanceAs (ContinuousSMul ℂ (fullPV(ω) ⧸ Γker(ω)))

end SLocalGammaOrbitalQuotient

/-- Paper: Notation 8.3.3.1, p. 458.
A representative of the zero coset has a Mellin transform with no poles on the
component, and the entire-Mellin subspace consists of these representatives. -/
theorem mem_sLocalGammaEntireSubmodule (ω : PontryaginDual J₁(S))
    (x : fullPV(ω)) (f : B(S)) (_hf : q(S, ω) f = x.val) :
    x ∈ Γker(ω) ↔
      ∀ c : Xₛ, onComponent(c, ω) →
        0 ≤ meromorphicOrderAt (fun z : ℂ ↦ sLocalIdelicZFunction (F := F) (S := S) f (shift(c, z))) 0 :=
  by
  -- A germ with no pole has vanishing polar Laurent coefficients.
  have hres (Z : ℂ → ℂ) (hZ : MeromorphicAt Z 0) (h0 : 0 ≤ meromorphicOrderAt Z 0) (N : ℕ)
      (hN : 0 < N) : complexResidue (fun z ↦ Z z / z ^ (-(N : ℤ) + 1)) 0 = 0 := by
    have ha := hZ.meromorphicOrderAt_nonneg_iff_analyticAt_toMeromorphicNFAt.1 h0
    have he : (fun z ↦ Z z / z ^ (-(N : ℤ) + 1)) =ᶠ[𝓝[≠] (0 : ℂ)]
        (fun z ↦ z ^ N * toMeromorphicNFAt Z 0 z / (z - 0)) := by
      filter_upwards [hZ.eq_nhdsNE_toMeromorphicNFAt, self_mem_nhdsWithin] with z hz hz0
      have hz0' : z ≠ 0 := hz0
      rw [hz, sub_zero, zpow_add₀ hz0', zpow_one, zpow_neg, zpow_natCast]
      field_simp
    have hg : AnalyticAt ℂ (fun z ↦ z ^ N * toMeromorphicNFAt Z 0 z) 0 :=
      (analyticAt_id.pow N).mul ha
    rw [mem_sLocalThetaPoleBound_iff_residue_congr he, complexResidue_div_sub hg]
    simp [zero_pow hN.ne']
  change x.val ∈ noPoles(ω) ↔ _
  rw [← _hf]
  constructor
  · intro hx c hc
    rw [← sLocalPolarMultiplicity_eq_zero_iff]
    by_contra hne
    have hN : 0 < sLocalPolarMultiplicity f c := Nat.pos_of_ne_zero hne
    let T := sLocalThetaPrincipalPartCoeff ω c hc (sLocalPolarMultiplicity f c)
    have hle : noPoles(ω) ≤ LinearMap.ker (T : Θ(S, ω) →ₗ[ℂ] ℂ) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨g, rfl, hg⟩
      change complexResidue (fun z ↦ sLocalIdelicZFunction g (shift(c, z)) /
        z ^ (-((sLocalPolarMultiplicity f c : ℕ) : ℤ) + 1)) 0 = 0
      exact hres _ (sLocalZ_centered g c).1
        ((sLocalPolarMultiplicity_eq_zero_iff g c).1 (Nat.le_zero.1 (hg c hc))) _ hN
    have h0 : complexResidue (fun z ↦ sLocalIdelicZFunction f (shift(c, z)) /
        z ^ (-((sLocalPolarMultiplicity f c : ℕ) : ℤ) + 1)) 0 = 0 := hle hx
    exact mem_sLocalThetaPoleBound_iff_leading (sLocalZ_centered f c).1 hN rfl h0
  · intro h
    exact Submodule.subset_span
      ⟨f, rfl, fun c hc ↦ ((sLocalPolarMultiplicity_eq_zero_iff f c).2 (h c hc)).le⟩

/-- Paper: Notation 8.3.3.1, p. 458.
The archimedean polar quotient is Fréchet. -/
theorem sLocalGammaOrbitalQuotient_frechet (ω : PontryaginDual J₁(S)) :
    let P := Γker(ω)
    @IsFrechetTVS _ (Submodule.Quotient.addCommGroup P) (Submodule.Quotient.module P)
      (QuotientModule.Quotient.topologicalSpace P) := by
  intro P
  have hP : IsClosed (P : Set (fullPV(ω))) :=
    (sLocalThetaPoleBound_isClosed (F := F) (S := S) ω (fun _ ↦ 0)).preimage continuous_subtype_val
  have hR := (sLocalHomogeneousThetaPrincipalValue_isClosedEmbedding (Finset.Subset.refl S) ω).isClosed_range
  exact isFrechetTVS_quotient
    (isFrechetTVS_of_closedEmbedding (fullPV(ω)).subtypeL ((fullPV(ω)).isClosedEmbedding_subtypeL hR)
      (sLocalHomogeneousThetaSpace_frechet (F := F) (S := S) ω)) P hP

/-- Paper: Notation 8.3.3.1, p. 458.
The archimedean polar quotient is nuclear. -/
theorem sLocalGammaOrbitalQuotient_nuclear (ω : PontryaginDual J₁(S)) :
    let P := Γker(ω)
    @IsNuclearTVS _ (Submodule.Quotient.addCommGroup P) (Submodule.Quotient.module P)
      (QuotientModule.Quotient.topologicalSpace P) := by
  intro P
  have hR := isNuclearTVS_submodule
    (sLocalHomogeneousThetaSpace_nuclear (F := F) (S := S) ω) (fullPV(ω))
  let := hR.2.1
  let : IsTopologicalAddGroup (fullPV(ω)) := PolynormableSpace.isTopologicalAddGroup ℂ _
  have hP : IsClosed (P : Set (fullPV(ω))) :=
    (sLocalThetaPoleBound_isClosed (F := F) (S := S) ω (fun _ ↦ 0)).preimage continuous_subtype_val
  let : T3Space (fullPV(ω) ⧸ P) := Submodule.t3_quotient_of_isClosed P
  let : T2Space (fullPV(ω) ⧸ P) := @T25Space.t2Space _ _ T3Space.t25Space
  exact isNuclearTVS_quotient hR P

/-- Paper: Notation 8.3.3.1, p. 458.
Increasing all local cutoffs decreases the corresponding subspace. -/
theorem sLocalGammaFiltration_antitone (ω : PontryaginDual J₁(S)) :
    Antitone (sLocalGammaFiltration ω) := by
  intro N N' hN
  unfold sLocalGammaFiltration
  refine le_iInf fun j ↦ iInf_le_of_le ⟨j.val, j.property.1, ?_, j.property.2.2⟩ le_rfl
  obtain ⟨hc, w, hw, hcard⟩ := j.property.2.1
  exact ⟨hc, w, hw, hcard.trans (by exact_mod_cast hN w)⟩

private theorem isClosed_iInf_ker {E ι : Type*} [AddCommMonoid E] [Module ℂ E]
    [TopologicalSpace E] (f : ι → E →L[ℂ] ℂ) :
    IsClosed (↑(⨅ i, (f i).ker) : Set E) := by
  rw [Submodule.coe_iInf]
  exact isClosed_iInter fun i ↦ (f i).isClosed_ker

/-- Paper: Theorem 8.3.3.1(1), p. 459.
Each stage of the archimedean pole filtration is closed. -/
theorem sLocalGammaFiltration_isClosed (ω : PontryaginDual J₁(S)) (N : depths) :
    IsClosed (sLocalGammaFiltration ω N : Set (fullPV(ω))) := by
  exact isClosed_iInf_ker
    (fun j : ΓIndex(ω, sLocalGammaPoleCutoff (F := F) (S := S) ω N) ↦ ΓCoeff(ω, j))

private theorem meromorphicOrderAt_gamma_lt_zero_iff (u : ℂ) :
    meromorphicOrderAt (fun z : ℂ ↦ Complex.Gamma (z + u)) 0 < 0 ↔ ∃ m : ℕ, u = -(m : ℂ) := by
  have hg : ∀ y, AnalyticAt ℂ (fun x : ℂ ↦ (Complex.Gamma x)⁻¹) y := fun y ↦
    Complex.differentiable_one_div_Gamma.analyticAt y
  have hinv (y : ℂ) : meromorphicOrderAt Complex.Gamma y =
      -meromorphicOrderAt (fun x : ℂ ↦ (Complex.Gamma x)⁻¹) y := by
    have heq : (fun x : ℂ ↦ (Complex.Gamma x)⁻¹)⁻¹ = Complex.Gamma := by
      funext x; simp
    conv_lhs => rw [← heq, meromorphicOrderAt_inv]
  have hcomp : meromorphicOrderAt (fun z : ℂ ↦ Complex.Gamma (z + u)) 0 =
      meromorphicOrderAt Complex.Gamma u := by
    change meromorphicOrderAt (Complex.Gamma ∘ (· + u)) 0 = meromorphicOrderAt Complex.Gamma u
    simpa [zero_add] using meromorphicOrderAt_comp_add_const_eq_meromorphicOrderAt
      (f := Complex.Gamma) (x := (0 : ℂ)) (c := u)
  rw [hcomp]
  clear hcomp
  constructor
  · intro hlt
    by_contra hnot
    have hne : (Complex.Gamma u)⁻¹ ≠ 0 := inv_ne_zero (Complex.Gamma_ne_zero fun m ↦ by
      intro hm; exact hnot ⟨m, hm⟩)
    have han : AnalyticAt ℂ Complex.Gamma u :=
      ((hg u).inv hne).congr (Filter.Eventually.of_forall fun x ↦ by simp)
    exact not_lt_of_ge han.meromorphicOrderAt_nonneg hlt
  · rintro ⟨m, rfl⟩
    rw [hinv]
    have hstep (y : ℂ) : meromorphicOrderAt (fun x : ℂ ↦ (Complex.Gamma x)⁻¹) y =
        meromorphicOrderAt (id : ℂ → ℂ) y +
          meromorphicOrderAt (fun x : ℂ ↦ (Complex.Gamma x)⁻¹) (y + 1) := by
      have heq : (fun x : ℂ ↦ (Complex.Gamma x)⁻¹) =
          (id : ℂ → ℂ) * ((fun x : ℂ ↦ (Complex.Gamma x)⁻¹) ∘ (· + 1)) := by
        funext x
        exact Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one x
      have hc : MeromorphicAt ((fun x : ℂ ↦ (Complex.Gamma x)⁻¹) ∘ (· + 1)) y :=
        ((hg (y + 1)).comp (f := fun x : ℂ ↦ x + 1) (by fun_prop)).meromorphicAt
      calc meromorphicOrderAt (fun x : ℂ ↦ (Complex.Gamma x)⁻¹) y
          = meromorphicOrderAt ((id : ℂ → ℂ) *
              ((fun x : ℂ ↦ (Complex.Gamma x)⁻¹) ∘ (· + 1))) y := by rw [← heq]
        _ = _ := by
          rw [meromorphicOrderAt_mul analyticAt_id.meromorphicAt hc,
            meromorphicOrderAt_comp_add_const_eq_meromorphicOrderAt]
    have hzero {f : ℂ → ℂ} {y : ℂ} (hf : AnalyticAt ℂ f y) (hy : f y ≠ 0) :
        meromorphicOrderAt f y = 0 := by
      rw [hf.meromorphicOrderAt_eq, analyticOrderAt_eq_zero.mpr (Or.inr hy), ENat.map_zero,
        CharP.cast_eq_zero, WithTop.coe_zero]
    have h1 : meromorphicOrderAt (fun x : ℂ ↦ (Complex.Gamma x)⁻¹) (-(m : ℂ)) = 1 := by
      induction m with
      | zero =>
        rw [hstep, Nat.cast_zero, neg_zero, zero_add, meromorphicOrderAt_id,
          hzero (hg 1) (by simp [Complex.Gamma_one]), add_zero]
      | succ k ih =>
        rw [hstep]
        have hne : -((k + 1 : ℕ) : ℂ) ≠ 0 := by norm_cast
        have h0 : meromorphicOrderAt (id : ℂ → ℂ) (-((k + 1 : ℕ) : ℂ)) = 0 :=
          hzero analyticAt_id hne
        have hadd : -((k + 1 : ℕ) : ℂ) + 1 = -(k : ℂ) := by push_cast; ring
        rw [h0, zero_add, hadd, ih]
    rw [h1]
    decide

private theorem meromorphicOrderAt_gammaR_lt_zero_iff (u : ℂ) :
    meromorphicOrderAt (fun z : ℂ ↦ Complex.Gammaℝ (z + u)) 0 < 0 ↔
      ∃ m : ℕ, u = -(2 * (m : ℂ)) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have heq : (fun z : ℂ ↦ Complex.Gammaℝ (z + u)) =
      (fun z : ℂ ↦ (Real.pi : ℂ) ^ (-(z + u) / 2)) * (fun z : ℂ ↦ Complex.Gamma ((z + u) / 2)) := by
    funext z
    rfl
  have he_an : AnalyticAt ℂ (fun z : ℂ ↦ (Real.pi : ℂ) ^ (-(z + u) / 2)) 0 := by
    have hdiff : Differentiable ℂ (fun z : ℂ ↦ (Real.pi : ℂ) ^ (-(z + u) / 2)) :=
      fun z ↦ (((differentiableAt_id.add (differentiableAt_const u)).neg.div_const 2).const_cpow
        (Or.inl hpi))
    exact hdiff.analyticAt 0
  have he_ne : (Real.pi : ℂ) ^ (-(0 + u) / 2) ≠ 0 := by
    by_cases h0 : -(0 + u) / 2 = 0
    · rw [h0, Complex.cpow_zero]; exact one_ne_zero
    · exact (Complex.cpow_ne_zero_iff_of_exponent_ne_zero h0).mpr hpi
  have he_ord : meromorphicOrderAt (fun z : ℂ ↦ (Real.pi : ℂ) ^ (-(z + u) / 2)) 0 = 0 := by
    have hord : analyticOrderAt (fun z : ℂ ↦ (Real.pi : ℂ) ^ (-(z + u) / 2)) 0 = 0 :=
      analyticOrderAt_eq_zero.mpr (Or.inr he_ne)
    rw [he_an.meromorphicOrderAt_eq, hord, ENat.map_zero, CharP.cast_eq_zero, WithTop.coe_zero]
  have hG_mer : MeromorphicAt (fun z : ℂ ↦ Complex.Gamma ((z + u) / 2)) 0 := by
    have h1 : AnalyticAt ℂ (fun z : ℂ ↦ (Complex.Gamma ((z + u) / 2))⁻¹) 0 :=
      (Complex.differentiable_one_div_Gamma.analyticAt _).comp (by fun_prop)
    convert h1.meromorphicAt.inv using 1
    funext z; simp
  have hmul : meromorphicOrderAt (fun z : ℂ ↦ Complex.Gammaℝ (z + u)) 0 =
      meromorphicOrderAt (fun z : ℂ ↦ Complex.Gamma ((z + u) / 2)) 0 := by
    rw [heq, meromorphicOrderAt_mul he_an.meromorphicAt hG_mer, he_ord, zero_add]
  have hcomp : meromorphicOrderAt (fun z : ℂ ↦ Complex.Gamma ((z + u) / 2)) 0 =
      meromorphicOrderAt (fun z : ℂ ↦ Complex.Gamma (z + u / 2)) 0 := by
    have h1 : (fun z : ℂ ↦ Complex.Gamma ((z + u) / 2)) =
        (fun w : ℂ ↦ Complex.Gamma (w + u / 2)) ∘ (fun z : ℂ ↦ z / 2) := by
      funext z; simp [add_div]
    rw [h1]
    have hd : deriv (fun z : ℂ ↦ z / 2) 0 ≠ 0 := by
      have : HasDerivAt (fun z : ℂ ↦ z / 2) (1 / 2 : ℂ) 0 := (hasDerivAt_id 0).div_const 2
      rw [this.deriv]
      norm_num
    simpa using meromorphicOrderAt_comp_of_deriv_ne_zero (f := fun w : ℂ ↦ Complex.Gamma (w + u / 2))
      (g := fun z : ℂ ↦ z / 2) (by fun_prop) hd
  rw [hmul, hcomp, meromorphicOrderAt_gamma_lt_zero_iff]
  constructor
  · rintro ⟨m, hm⟩
    exact ⟨m, by linear_combination 2 * hm⟩
  · rintro ⟨m, rfl⟩
    exact ⟨m, by ring⟩

private theorem meromorphicOrderAt_gammaC_div_two_lt_zero_iff (u : ℂ) :
    meromorphicOrderAt (fun z : ℂ ↦ Complex.Gammaℂ (z + u) / 2) 0 < 0 ↔
      ∃ m : ℕ, u = -(m : ℂ) := by
  have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have heq : (fun z : ℂ ↦ Complex.Gammaℂ (z + u) / 2) =
      (fun z : ℂ ↦ (2 * (Real.pi : ℂ)) ^ (-(z + u))) * (fun z : ℂ ↦ Complex.Gamma (z + u)) := by
    funext z
    change (2 * (2 * (Real.pi : ℂ)) ^ (-(z + u)) * Complex.Gamma (z + u)) / 2 =
      (2 * (Real.pi : ℂ)) ^ (-(z + u)) * Complex.Gamma (z + u)
    ring
  have he_an : AnalyticAt ℂ (fun z : ℂ ↦ (2 * (Real.pi : ℂ)) ^ (-(z + u))) 0 := by
    have hdiff : Differentiable ℂ (fun z : ℂ ↦ (2 * (Real.pi : ℂ)) ^ (-(z + u))) :=
      fun z ↦ ((differentiableAt_id.add (differentiableAt_const u)).neg.const_cpow (Or.inl h2pi))
    exact hdiff.analyticAt 0
  have he_ne : (2 * (Real.pi : ℂ)) ^ (-(0 + u)) ≠ 0 := by
    by_cases h0 : -(0 + u) = 0
    · rw [h0, Complex.cpow_zero]; exact one_ne_zero
    · exact (Complex.cpow_ne_zero_iff_of_exponent_ne_zero h0).mpr h2pi
  have he_ord : meromorphicOrderAt (fun z : ℂ ↦ (2 * (Real.pi : ℂ)) ^ (-(z + u))) 0 = 0 := by
    have hord : analyticOrderAt (fun z : ℂ ↦ (2 * (Real.pi : ℂ)) ^ (-(z + u))) 0 = 0 :=
      analyticOrderAt_eq_zero.mpr (Or.inr he_ne)
    rw [he_an.meromorphicOrderAt_eq, hord, ENat.map_zero, CharP.cast_eq_zero, WithTop.coe_zero]
  have hG_mer : MeromorphicAt (fun z : ℂ ↦ Complex.Gamma (z + u)) 0 := by
    have h1 : AnalyticAt ℂ (fun z : ℂ ↦ (Complex.Gamma (z + u))⁻¹) 0 :=
      (Complex.differentiable_one_div_Gamma.analyticAt _).comp (by fun_prop)
    convert h1.meromorphicAt.inv using 1
    funext z; simp
  rw [heq, meromorphicOrderAt_mul he_an.meromorphicAt hG_mer, he_ord, zero_add,
    meromorphicOrderAt_gamma_lt_zero_iff]

/-- The selected centers and orders form a finite index set. Along the norm-twist line of a
component each archimedean place has its poles in an arithmetic progression running to the
left, and a cutoff keeps finitely many of them. -/
private theorem sLocalGammaFiltration_coeff_independent_finite (ω : PontryaginDual J₁(S))
    (N : depths) :
    Finite (ΓIndex(ω, sLocalGammaPoleCutoff (F := F) (S := S) ω N)) := by
  let U := sLocalGammaPoleCutoff (F := F) (S := S) ω N
  have hU_fin : U.Finite := by
    by_cases hUne : U.Nonempty
    · obtain ⟨c₀, hc₀⟩ := hUne
      have hc₀_comp : onComponent(c₀, ω) := hc₀.1
      have htw (c : Xₛ) (a z : ℂ) : shift(shift(c, a), z) = shift(c, z + a) := by
        ext1 g
        change c g * _ ^ a * _ ^ z = c g * _ ^ (z + a)
        rw [add_comm, Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr
          (NNReal.coe_ne_zero.mpr (m(S) g).ne_zero)), mul_assoc]
      have hcomp_shift (c : Xₛ) (hc : onComponent(c, ω)) : ∃ s : ℂ, c = shift(c₀, s) := by
        obtain ⟨σ, hσ⟩ := sIdeleQuotientNorm_exists_section F S
        let c₀inv := c₀.comp (ContinuousMonoidHom.inv J(S))
        let P : QuasiCharacter ℝ≥0ˣ := (c * c₀inv).comp σ
        obtain ⟨s, hs⟩ := (existsUnique_complexPower P).exists
        refine ⟨s, ?_⟩
        ext1 g
        let u : J(S) := g * (σ (m(S) g))⁻¹
        have hu_mem : u ∈ J₁(S) := by
          change m(S) (g * (σ (m(S) g))⁻¹) = 1
          rw [map_mul, map_inv, hσ, mul_inv_cancel]
        have hu_eq : c u = c₀ u := DFunLike.congr_fun (hc.trans hc₀_comp.symm) ⟨u, hu_mem⟩
        have hdecomp : g = u * σ (m(S) g) := by simp [u]
        have hcg : c g = c u * c (σ (m(S) g)) := by
          conv_lhs => rw [hdecomp]
          exact map_mul c _ _
        have hc₀g : c₀ g = c₀ u * c₀ (σ (m(S) g)) := by
          conv_lhs => rw [hdecomp]
          exact map_mul c₀ _ _
        have hP : c (σ (m(S) g)) * (c₀ (σ (m(S) g)))⁻¹ =
            (((m(S) g : ℝ≥0) : ℝ) : ℂ) ^ s := by
          have h1 := hs (m(S) g)
          change c (σ (m(S) g)) * c₀ (σ (m(S) g))⁻¹ = _ at h1
          rwa [map_inv] at h1
        have hc₀σ_ne : c₀ (σ (m(S) g)) ≠ 0 :=
          ((Group.isUnit _).map c₀).ne_zero
        change c g = c₀ g * (((m(S) g : ℝ≥0) : ℝ) : ℂ) ^ s
        rw [hcg, hc₀g, hu_eq, ← hP]
        field_simp [hc₀σ_ne]
      have hres_shift (w : InfinitePlace F) (z : ℂ) (g : w.Completionˣ) :
          sLocalInfiniteRestriction w (shift(c₀, z)) g =
            sLocalInfiniteRestriction w c₀ g *
              ((((Units.map nnNormHom.toMonoidHom ^ w.mult : w.Completionˣ →* ℝ≥0ˣ) g : ℝ≥0) : ℝ) : ℂ) ^ z := by
        have h1 := sLocalInfiniteRestriction_normTwist (F := F) (S := S) w z g
        rw [← h1]
        change c₀ _ * _ = c₀ _ * (((1 : Circle) : ℂ) * _)
        rw [Circle.coe_one, one_mul]
        rfl
      have hplace_poles (w : InfinitePlace F) :
          ∃ (a : ℂ) (step : ℝ), 0 < step ∧
            ∀ s : ℂ, w ∈ arch(shift(c₀, s)) ↔
              ∃ m : ℕ, s = -(step * (m : ℝ) : ℂ) - a := by
        by_cases hw : w.IsReal
        · let p := (realLocalEulerParameters w hw (sLocalInfiniteRestriction w c₀)).exists.choose
          have hp := (realLocalEulerParameters w hw (sLocalInfiniteRestriction w c₀)).exists.choose_spec
          have hE (u : ℂ) :
              infiniteLocalEulerFactor w (sLocalInfiniteRestriction w (shift(c₀, u))) =
                Complex.Gammaℝ (u + (p.1 + (p.2.val : ℂ))) := by
            let e := (InfinitePlace.Completion.ringEquivRealOfIsReal hw).symm
            have hshape : ∀ x : ℝˣ, sLocalInfiniteRestriction w (shift(c₀, u))
                (Units.map e.toMonoidHom x) =
                  (‖(x : ℝ)‖ : ℂ) ^ (p.1 + u) * (if 0 < (x : ℝ) then 1 else (-1 : ℂ)) ^ p.2.val := by
              intro x
              have hn : ‖(e (x : ℝ) : w.Completion)‖ = ‖(x : ℝ)‖ :=
                (InfinitePlace.Completion.isometryEquivRealOfIsReal hw).symm.isometry.norm_map_of_map_zero
                  (map_zero e) (x : ℝ)
              have hm : (((Units.map nnNormHom.toMonoidHom ^ w.mult : w.Completionˣ →* ℝ≥0ˣ)
                  (Units.map e.toMonoidHom x) : ℝ≥0) : ℝ) = ‖(x : ℝ)‖ := by
                simp [InfinitePlace.mult, hw, hn]
              rw [hres_shift, hp x, hm]
              have hne : (‖(x : ℝ)‖ : ℂ) ≠ 0 :=
                Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr x.ne_zero)
              rw [Complex.cpow_add _ _ hne]
              ring
            have hq := (realLocalEulerParameters w hw (sLocalInfiniteRestriction w (shift(c₀, u)))).unique
              (realLocalEulerParameters w hw (sLocalInfiniteRestriction w (shift(c₀, u)))).exists.choose_spec
              (y₂ := (p.1 + u, p.2)) hshape
            simp only [infiniteLocalEulerFactor, hw, ↓reduceDIte, hq]
            congr 1; ring
          refine ⟨p.1 + (p.2.val : ℂ), 2, two_pos, fun s ↦ ?_⟩
          simp only [sLocalArchPolePlaces, Finset.mem_filter, Finset.mem_univ, true_and]
          have hfun : (fun z : ℂ ↦ infiniteLocalEulerFactor w
              (sLocalInfiniteRestriction w (shift(shift(c₀, s), z)))) =
              fun z : ℂ ↦ Complex.Gammaℝ (z + (s + (p.1 + (p.2.val : ℂ)))) := by
            funext z
            rw [htw, hE]
            congr 1; ring
          rw [hfun, meromorphicOrderAt_gammaR_lt_zero_iff]
          constructor <;> rintro ⟨m, hm⟩ <;> refine ⟨m, ?_⟩
          · push_cast at hm ⊢; linear_combination hm
          · push_cast at hm ⊢; linear_combination hm
        · have hwc : w.IsComplex := InfinitePlace.not_isReal_iff_isComplex.mp hw
          let p := (complexLocalEulerParameters w hwc (sLocalInfiniteRestriction w c₀)).exists.choose
          have hp := (complexLocalEulerParameters w hwc (sLocalInfiniteRestriction w c₀)).exists.choose_spec
          have hE (u : ℂ) :
              infiniteLocalEulerFactor w (sLocalInfiniteRestriction w (shift(c₀, u))) =
                Complex.Gammaℂ (u + (p.1 + (p.2.natAbs : ℂ) / 2)) / 2 := by
            let e := (InfinitePlace.Completion.ringEquivComplexOfIsComplex hwc).symm
            have hshape : ∀ x : ℂˣ, sLocalInfiniteRestriction w (shift(c₀, u))
                (Units.map e.toMonoidHom x) =
                  ((‖(x : ℂ)‖ ^ 2 : ℝ) : ℂ) ^ (p.1 + u) * ((x : ℂ) / (‖(x : ℂ)‖ : ℂ)) ^ p.2 := by
              intro x
              have hn : ‖(e (x : ℂ) : w.Completion)‖ = ‖(x : ℂ)‖ :=
                (InfinitePlace.Completion.isometryEquivComplexOfIsComplex hwc).symm.isometry.norm_map_of_map_zero
                  (map_zero e) (x : ℂ)
              have hm : (((Units.map nnNormHom.toMonoidHom ^ w.mult : w.Completionˣ →* ℝ≥0ˣ)
                  (Units.map e.toMonoidHom x) : ℝ≥0) : ℝ) = ‖(x : ℂ)‖ ^ 2 := by
                simp [InfinitePlace.mult, hw, hn]
              rw [hres_shift, hp x, hm]
              have hne : ((‖(x : ℂ)‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
                Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr x.ne_zero))
              rw [Complex.cpow_add _ _ hne]
              ring
            have hq := (complexLocalEulerParameters w hwc (sLocalInfiniteRestriction w (shift(c₀, u)))).unique
              (complexLocalEulerParameters w hwc (sLocalInfiniteRestriction w (shift(c₀, u)))).exists.choose_spec
              (y₂ := (p.1 + u, p.2)) hshape
            simp only [infiniteLocalEulerFactor, hw, ↓reduceDIte, hq]
            congr 2; ring
          refine ⟨p.1 + (p.2.natAbs : ℂ) / 2, 1, one_pos, fun s ↦ ?_⟩
          simp only [sLocalArchPolePlaces, Finset.mem_filter, Finset.mem_univ, true_and]
          have hfun : (fun z : ℂ ↦ infiniteLocalEulerFactor w
              (sLocalInfiniteRestriction w (shift(shift(c₀, s), z)))) =
              fun z : ℂ ↦ Complex.Gammaℂ (z + (s + (p.1 + (p.2.natAbs : ℂ) / 2))) / 2 := by
            funext z
            rw [htw, hE]
            congr 2; ring
          rw [hfun, meromorphicOrderAt_gammaC_div_two_lt_zero_iff]
          constructor <;> rintro ⟨m, hm⟩ <;> refine ⟨m, ?_⟩
          · push_cast at hm ⊢; linear_combination hm
          · push_cast at hm ⊢; linear_combination hm
      have hsub : U ⊆ ⋃ w : InfinitePlace F,
          let h := hplace_poles w
          (fun m : Fin (N w + 1) ↦ shift(c₀, -(h.choose_spec.choose * (m.val : ℝ) : ℂ) - h.choose)) ''
            Set.univ := by
        intro c hc
        obtain ⟨s, rfl⟩ := hcomp_shift c hc.1
        obtain ⟨w, hw, hcard⟩ := hc.2
        refine Set.mem_iUnion.mpr ⟨w, ?_⟩
        have hstep' : 0 < (hplace_poles w).choose_spec.choose :=
          (hplace_poles w).choose_spec.choose_spec.1
        have hiff' := (hplace_poles w).choose_spec.choose_spec.2
        obtain ⟨m, rfl⟩ := (hiff' s).mp hw
        have hm_le : m ≤ N w := by
          let f : Fin m → ℝ := fun k ↦ (hplace_poles w).choose_spec.choose * ((k.val + 1 : ℕ) : ℝ)
          have hfinj : Function.Injective f := by
            intro k₁ k₂ hk
            have h1 : ((k₁.val + 1 : ℕ) : ℝ) = ((k₂.val + 1 : ℕ) : ℝ) :=
              mul_left_cancel₀ hstep'.ne' hk
            have h2 : k₁.val + 1 = k₂.val + 1 := by exact_mod_cast h1
            exact Fin.ext (by omega)
          have hfrange : Set.range f ⊆
              {t : ℝ | 0 < t ∧ w ∈ arch(shift(shift(c₀,
                -((hplace_poles w).choose_spec.choose * (m : ℝ) : ℂ) - (hplace_poles w).choose),
                (t : ℂ)))} := by
            rintro _ ⟨k, rfl⟩
            refine ⟨by positivity, ?_⟩
            rw [htw, hiff']
            refine ⟨m - (k.val + 1), ?_⟩
            have hle : k.val + 1 ≤ m := k.isLt
            dsimp only [f]
            push_cast [Nat.cast_sub hle]
            ring
          have hle_enc : (m : ℕ∞) ≤
              ({t : ℝ | 0 < t ∧ w ∈ arch(shift(shift(c₀,
                -((hplace_poles w).choose_spec.choose * (m : ℝ) : ℂ) - (hplace_poles w).choose),
                (t : ℂ)))} : Set ℝ).encard := by
            calc (m : ℕ∞) = (Set.range f).encard := by
                  rw [← Set.image_univ, hfinj.injOn.encard_image, Set.encard_univ,
                    ENat.card_eq_coe_fintype_card, Fintype.card_fin]
              _ ≤ _ := Set.encard_le_encard hfrange
          exact_mod_cast hle_enc.trans hcard
        exact ⟨⟨m, Nat.lt_succ_of_le hm_le⟩, Set.mem_univ _, rfl⟩
      exact (Set.finite_iUnion fun w ↦ (Set.finite_univ).image _).subset hsub
    · rw [Set.not_nonempty_iff_eq_empty.mp hUne]
      exact Set.finite_empty
  have hι_fin : Finite (ΓIndex(ω, U)) := by
    have : Finite U := hU_fin.to_subtype
    let f : ΓIndex(ω, U) → U × Fin (Fintype.card (InfinitePlace F) + 1) := fun j ↦
      ⟨⟨j.val.1, j.property.2.1⟩,
        ⟨j.val.2, Nat.lt_succ_of_le (j.property.2.2.2.trans (Finset.card_le_univ _))⟩⟩
    have hf : Function.Injective f := by
      intro j₁ j₂ h
      have h1 : j₁.val.1 = j₂.val.1 := congrArg (fun p ↦ p.1.val) h
      have h2 : j₁.val.2 = j₂.val.2 := congrArg (fun p ↦ p.2.val) h
      exact Subtype.ext (Prod.ext h1 h2)
    exact Finite.of_injective f hf
  exact hι_fin

/-- Paper: Theorem 8.3.3.1(2), pp. 459–461.
On each component some principal value attains the full archimedean pole order at every
center: its Laurent coefficient of the top admissible order does not vanish there.
This follows from `exists_sLocalIdelicZFunction_principalValue_attaining_poles` for one unitary
character on the component. Every center of the component is a norm twist of it, the pole
multiplicity at a twist is the number of archimedean pole places (the computation in
`gammaFiltration_principalValue_bound`), and `mem_sLocalThetaPoleBound_iff_leading` gives the
leading coefficient. -/
private theorem sLocalGammaFiltration_coeff_independent_attaining (ω : PontryaginDual J₁(S)) :
    ∃ g : B(S), ∀ c : Xₛ, onComponent(c, ω) → 0 < (arch(c)).card →
      sLocalPrincipalPartCoeff c (arch(c)).card
        (sAdelePrincipalValue F (Finset.Subset.refl S) g) ≠ 0 := by
  classical
  by_cases hne : ∃ c₀ : Xₛ, onComponent(c₀, ω)
  swap
  · exact ⟨0, fun c hc ↦ (hne ⟨c, hc⟩).elim⟩
  obtain ⟨c₀, hc₀⟩ := hne
  obtain ⟨χ, a, ha⟩ := exists_sLocalNormTwist (F := F) (S := S) c₀
  let d : Xₛ := (⟨Circle.coeHom, continuous_subtype_val⟩ : Circle →ₜ* ℂ).comp χ
  obtain ⟨f, hf⟩ := exists_sLocalIdelicZFunction_principalValue_attaining_poles (F := F) (S := S) χ
  refine ⟨f, fun c hc hpos ↦ ?_⟩
  have htw (b : Xₛ) (a z : ℂ) : shift(shift(b, a), z) = shift(b, z + a) := by
    ext1 g
    change b g * _ ^ a * _ ^ z = b g * _ ^ (z + a)
    rw [add_comm, Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr
      (NNReal.coe_ne_zero.mpr (m(S) g).ne_zero)), mul_assoc]
  -- Every quasi-character of the component is a norm twist of `c₀`.
  obtain ⟨s, hs⟩ : ∃ s : ℂ, c = shift(c₀, s) := by
    obtain ⟨σ, hσ⟩ := sIdeleQuotientNorm_exists_section (F := F) (S := S)
    let c₀inv := c₀.comp (ContinuousMonoidHom.inv J(S))
    let P : QuasiCharacter ℝ≥0ˣ := (c * c₀inv).comp σ
    obtain ⟨s, hs⟩ := (existsUnique_complexPower P).exists
    refine ⟨s, ?_⟩
    ext1 g
    let u : J(S) := g * (σ (m(S) g))⁻¹
    have hu_mem : u ∈ J₁(S) := by
      change m(S) (g * (σ (m(S) g))⁻¹) = 1
      rw [map_mul, map_inv, hσ, mul_inv_cancel]
    have hu_eq : c u = c₀ u := DFunLike.congr_fun (hc.trans hc₀.symm) ⟨u, hu_mem⟩
    have hdecomp : g = u * σ (m(S) g) := by simp [u]
    have hcg : c g = c u * c (σ (m(S) g)) := by
      conv_lhs => rw [hdecomp]
      exact map_mul c _ _
    have hc₀g : c₀ g = c₀ u * c₀ (σ (m(S) g)) := by
      conv_lhs => rw [hdecomp]
      exact map_mul c₀ _ _
    have hP : c (σ (m(S) g)) * (c₀ (σ (m(S) g)))⁻¹ = (((m(S) g : ℝ≥0) : ℝ) : ℂ) ^ s := by
      have h1 := hs (m(S) g)
      change c (σ (m(S) g)) * c₀ (σ (m(S) g))⁻¹ = _ at h1
      rwa [map_inv] at h1
    have hc₀σ_ne : c₀ (σ (m(S) g)) ≠ 0 := ((Group.isUnit _).map c₀).ne_zero
    change c g = c₀ g * (((m(S) g : ℝ≥0) : ℝ) : ℂ) ^ s
    rw [hcg, hc₀g, hu_eq, ← hP]
    field_simp [hc₀σ_ne]
  have hct : c = shift(d, s + a) := by rw [hs, ← ha, htw]
  subst hct
  have translate (H : Xₛ → ℂ) :
      meromorphicOrderAt (fun z : ℂ ↦ H (shift(shift(d, s + a), z))) 0 =
        meromorphicOrderAt (fun z : ℂ ↦ H (shift(d, z))) (s + a) := by
    have e : (fun z : ℂ ↦ H (shift(shift(d, s + a), z))) =
        (fun z : ℂ ↦ H (shift(d, z))) ∘ (· + (s + a)) := by
      funext z
      rw [htw]
      rfl
    rw [e, meromorphicOrderAt_comp_add_const_eq_meromorphicOrderAt, zero_add]
  have places : (arch(shift(d, s + a))).card = sLocalArchimedeanPoleMultiplicity χ (s + a) := by
    unfold sLocalArchPolePlaces sLocalArchimedeanPoleMultiplicity
    apply congrArg Finset.card
    apply Finset.filter_congr
    intro w _
    rw [translate (fun b ↦ infiniteLocalEulerFactor w (sLocalInfiniteRestriction w b))]
  let p := sAdelePrincipalValue F (Finset.Subset.refl S) f
  have hord : meromorphicOrderAt (fun z ↦ sLocalIdelicZFunction p (shift(shift(d, s + a), z))) 0 =
      ((-((arch(shift(d, s + a))).card : ℤ) : ℤ) : WithTop ℤ) := by
    rw [translate (sLocalIdelicZFunction p), places]
    exact hf (s + a)
  have hZ := sLocalZ_centered p (shift(d, s + a))
  rw [sLocalPrincipalPartCoeff_apply]
  refine mem_sLocalThetaPoleBound_iff_leading hZ.1 hpos ?_
  change (-(meromorphicOrderAt (fun z ↦ sLocalIdelicZFunction p
    (shift(shift(d, s + a), z))) 0).untop₀).toNat = _
  rw [hord]
  simp

/-- Paper: Theorem 8.3.3.1(2), pp. 459–461, and Theorem 8.2.1.1(2), p. 426.
The Laurent coefficients of the principal value of a translated test are an upper triangular
combination of those of the principal value of the test, with powers of the logarithm of the
norm of the translating idele.
This follows as `sLocalPrincipalPartCoeff_translate` does. By
`sLocalIdelicZFunction_principalValue`, applied to the test and to its translate, and
`sLocalPrincipalPartCoeff_translate_zeta`, the zeta function of the principal value of the
translate is the character value times that of the principal value, off a discrete set of each
norm-twist line. Residues only see such germs (`sLocalPrincipalPartCoeff_translate_congr`), and
`sLocalPrincipalPartCoeff_translate_laurent` applies with the pole bound of
`gammaFiltration_principalValue_bound`. -/
private theorem sLocalGammaFiltration_coeff_independent_translate (g : B(S))
    (u : (SAdeleRing F S)ˣ) (c : Xₛ) (k : ℕ) (hk : 0 < k) (hkc : k ≤ (arch(c)).card) :
    sLocalPrincipalPartCoeff c k (sAdelePrincipalValue F (Finset.Subset.refl S)
        (schwartzBruhatUnitTranslate u g)) =
      c (QuotientGroup.mk u : J(S)) * ∑ i ∈ Finset.range ((arch(c)).card - k + 1),
        sLocalPrincipalPartCoeff c (k + i) (sAdelePrincipalValue F (Finset.Subset.refl S) g) *
          ((Real.log (((m(S) (QuotientGroup.mk u : J(S)) : ℝ≥0) : ℝ)) : ℝ) : ℂ) ^ i /
            (i.factorial : ℂ) := by
  classical
  let P := sAdelePrincipalValue F (Finset.Subset.refl S)
  let gu : J(S) := QuotientGroup.mk u
  let L : ℂ := ((Real.log (((m(S) gu : ℝ≥0) : ℝ)) : ℝ) : ℂ)
  have hZ := sLocalZ_centered (P g) c
  have hbound := gammaFiltration_principalValue_bound g c
  have hord : ((-((arch(c)).card : ℤ) : ℤ) : WithTop ℤ) ≤
      meromorphicOrderAt (fun z ↦ sLocalIdelicZFunction (P g) (shift(c, z))) 0 := by
    change (-(meromorphicOrderAt (fun z ↦ sLocalIdelicZFunction (P g) (shift(c, z))) 0).untop₀).toNat
      ≤ _ at hbound
    generalize meromorphicOrderAt (fun z ↦ sLocalIdelicZFunction (P g) (shift(c, z))) 0 = o
      at hbound ⊢
    induction o using WithTop.recTopCoe with
    | top => exact le_top
    | coe n =>
      simp only [WithTop.untop₀_coe] at hbound
      exact WithTop.coe_le_coe.mpr (by omega)
  have hM : (((m(S) gu : ℝ≥0) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (NNReal.coe_ne_zero.mpr (Units.ne_zero _))
  have hval (b : Xₛ) (z : ℂ) : (shift(b, z)) gu = b gu * Complex.exp (L * z) := by
    change b gu * (((m(S) gu : ℝ≥0) : ℝ) : ℂ) ^ z = _
    rw [Complex.cpow_def_of_ne_zero hM, ← Complex.ofReal_log (NNReal.coe_nonneg _)]
  -- The zeta functions of the two principal values differ by the character value at `u`.
  have hgerm : (fun z ↦ sLocalIdelicZFunction (P (schwartzBruhatUnitTranslate u g)) (shift(c, z)))
      =ᶠ[𝓝[≠] (0 : ℂ)]
      fun z ↦ (shift(c, z)) gu * sLocalIdelicZFunction (P g) (shift(c, z)) := by
    obtain ⟨χ, a, hc⟩ := exists_sLocalNormTwist (F := F) (S := S) c
    let d : Xₛ := (⟨Circle.coeHom, continuous_subtype_val⟩ : Circle →ₜ* ℂ).comp χ
    have e (H : Xₛ → ℂ) (z : ℂ) : H (shift(c, z)) = H (shift(d, z + a)) := by
      rw [← hc, normTwist_normTwist]
    have hPV (h : B(S)) := sLocalIdelicZFunction_principalValue (F := F) (S := S) S
      (Finset.Subset.refl S) h χ
    have hcod : (fun s ↦ sLocalIdelicZFunction (P (schwartzBruhatUnitTranslate u g)) (shift(d, s)))
        =ᶠ[codiscrete ℂ] fun s ↦ (shift(d, s)) gu * sLocalIdelicZFunction (P g) (shift(d, s)) := by
      filter_upwards [hPV (schwartzBruhatUnitTranslate u g), hPV g] with s h1 h2
      dsimp only at h1 h2
      change sLocalIdelicZFunction (P (schwartzBruhatUnitTranslate u g)) (shift(d, s)) = _
      erw [h1, h2, sLocalPrincipalPartCoeff_translate_zeta, mul_div_assoc]
    have hT : Tendsto (fun z : ℂ ↦ z + a) (𝓝[≠] 0) (𝓝[≠] a) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_nhdsWithin_of_tendsto_nhds ?_, ?_⟩
      · simpa using (Continuous.tendsto (f := fun z : ℂ ↦ z + a) (by fun_prop) 0)
      · filter_upwards [self_mem_nhdsWithin] with z hz
        simpa using hz
    filter_upwards [(eventuallyEq_codiscrete_iff_forall_eventuallyEq_nhdsNE.mp hcod a).comp_tendsto hT]
      with z hz
    simp only [Function.comp_apply] at hz
    rw [e (sLocalIdelicZFunction (P (schwartzBruhatUnitTranslate u g))) z,
      e (sLocalIdelicZFunction (P g)) z, e (fun b ↦ b gu) z, hz]
  rw [sLocalPrincipalPartCoeff_apply]
  change complexResidue (fun z ↦ sLocalIdelicZFunction (P (schwartzBruhatUnitTranslate u g))
    (shift(c, z)) / z ^ (-(k : ℤ) + 1)) 0 = _
  rw [sLocalPrincipalPartCoeff_translate_congr (h := fun z ↦ c gu * (Complex.exp (L * z) *
    sLocalIdelicZFunction (P g) (shift(c, z)) / z ^ (-(k : ℤ) + 1))) ?_]
  · rw [sLocalPrincipalPartCoeff_translate_laurent hZ.1 hkc hord]
    rfl
  · filter_upwards [hgerm] with z hz
    rw [hz, hval]
    ring

/-- Paper: Theorem 8.3.3.1(2), pp. 459–461.
There is a family of S-ideles indexed by the logarithm of their norm on which every
quasi-character is an exponential, and the exponents separate the quasi-characters of one
component.
This follows from a continuous section of the norm (`sIdeleQuotientNorm_exists_section`),
lifted to S-ideles at the points `exp t`: a quasi-character composed with the section is a
complex power (`existsUnique_complexPower`), and two quasi-characters of one component which
agree on the section agree everywhere, since every class is a norm-one class times a value of
the section. -/
private theorem sLocalGammaFiltration_coeff_independent_section :
    ∃ (u : ℝ → (SAdeleRing F S)ˣ) (s : Xₛ → ℂ),
      (∀ t : ℝ, Real.log (((m(S) (QuotientGroup.mk (u t) : J(S)) : ℝ≥0) : ℝ)) = t) ∧
      (∀ (c : Xₛ) (t : ℝ), c (QuotientGroup.mk (u t) : J(S)) = Complex.exp (s c * t)) ∧
      ∀ (ω : PontryaginDual J₁(S)) (c c' : Xₛ), onComponent(c, ω) → onComponent(c', ω) →
        s c = s c' → c = c' := by
  classical
  obtain ⟨σ, hσ⟩ := sIdeleQuotientNorm_exists_section (F := F) (S := S)
  let E (t : ℝ) : ℝ≥0ˣ := Units.mk0 (Real.exp t).toNNReal (Real.toNNReal_pos.mpr (Real.exp_pos t)).ne'
  have hE (t : ℝ) : (((E t : ℝ≥0ˣ) : ℝ≥0) : ℝ) = Real.exp t := Real.coe_toNNReal _ (Real.exp_pos t).le
  choose u hu using fun t ↦ QuotientGroup.mk_surjective (σ (E t))
  let s (c : Xₛ) : ℂ := (existsUnique_complexPower (c.comp σ)).exists.choose
  have hs (c : Xₛ) (x : ℝ≥0ˣ) : c (σ x) = (((x : ℝ≥0) : ℝ) : ℂ) ^ s c :=
    (existsUnique_complexPower (c.comp σ)).exists.choose_spec x
  refine ⟨u, s, fun t ↦ ?_, fun c t ↦ ?_, fun ω c c' hc hc' hcc ↦ ?_⟩
  · rw [hu, hσ (E t), hE, Real.log_exp]
  · rw [hu, hs, hE, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos t).ne'),
      ← Complex.ofReal_log (Real.exp_pos t).le, Real.log_exp, mul_comm]
  · have hk (k : J(S)) (hk : k ∈ J₁(S)) : c k = c' k :=
      DFunLike.congr_fun (hc.trans hc'.symm) ⟨k, hk⟩
    have hsec (x : ℝ≥0ˣ) : c (σ x) = c' (σ x) := by rw [hs, hs, hcc]
    ext g
    have hg : g * (σ (m(S) g))⁻¹ ∈ J₁(S) := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hσ, mul_inv_cancel]
    have hsplit : g = g * (σ (m(S) g))⁻¹ * σ (m(S) g) := by group
    calc c g = c (g * (σ (m(S) g))⁻¹) * c (σ (m(S) g)) := by rw [← map_mul, ← hsplit]
      _ = c' (g * (σ (m(S) g))⁻¹) * c' (σ (m(S) g)) := by rw [hk _ hg, hsec]
      _ = c' g := by rw [← map_mul, ← hsplit]

/-- Paper: Theorem 8.3.3.1(2), pp. 459–461.
The Laurent coefficients at the selected centers form a finite linearly independent family. -/
theorem sLocalGammaFiltration_coeff_independent (ω : PontryaginDual J₁(S)) (N : depths) :
    let U := sLocalGammaPoleCutoff (F := F) (S := S) ω N
    Finite (ΓIndex(ω, U)) ∧ LinearIndependent ℂ (fun j : ΓIndex(ω, U) ↦ ΓCoeff(ω, j)) := by
  intro U
  have hfin : Finite (ΓIndex(ω, U)) := sLocalGammaFiltration_coeff_independent_finite ω N
  refine ⟨hfin, ?_⟩
  classical
  let := Fintype.ofFinite (ΓIndex(ω, U))
  obtain ⟨g₀, hg₀⟩ := sLocalGammaFiltration_coeff_independent_attaining (F := F) (S := S) ω
  obtain ⟨u, s, hnorm, hchar, hsinj⟩ :=
    sLocalGammaFiltration_coeff_independent_section (F := F) (S := S)
  rw [Fintype.linearIndependent_iff]
  intro a ha j₀
  let x (t : ℝ) : fullPV(ω) :=
    ⟨PV((Finset.Subset.refl S), ω) (q(S, ω) (schwartzBruhatUnitTranslate (u t) g₀)),
      LinearMap.mem_range_self _ _⟩
  refine expPolynomial_translate_coeff_eq_zero (Finset.univ : Finset (ΓIndex(ω, U)))
    (fun j ↦ j.val.1) (fun j ↦ j.val.2) s (fun c ↦ (arch(c)).card)
    (fun c m ↦ sLocalPrincipalPartCoeff c m (sAdelePrincipalValue F (Finset.Subset.refl S) g₀))
    a ?_ ?_ ?_ ?_ ?_ ?_ j₀ (Finset.mem_univ _)
  · intro j _ j' _ h1 h2
    exact Subtype.ext (Prod.ext h1 h2)
  · intro j _ j' _ h
    exact hsinj ω _ _ j.property.1 j'.property.1 h
  · intro j _
    exact j.property.2.2.2
  · intro j _
    exact hg₀ j.val.1 j.property.1 (lt_of_lt_of_le j.property.2.2.1 j.property.2.2.2)
  · intro c m hm
    by_contra hne
    have hle := (sLocalPrincipalPartCoeff_ne_zero_imp_pole c m (Nat.zero_lt_of_lt hm) _ hne).2.1
    exact absurd (hle.trans (gammaFiltration_principalValue_bound g₀ c)) (not_le.mpr hm)
  · intro t
    have hat := congrArg (fun φ : StrongDual ℂ (fullPV(ω)) ↦ φ (x t)) ha
    simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
      ContinuousLinearMap.zero_apply] at hat
    refine Eq.trans (Finset.sum_congr rfl fun j _ ↦ congrArg (a j * ·) ?_) hat
    have h2 := sLocalGammaFiltration_coeff_independent_translate (F := F) (S := S) g₀ (u t)
      j.val.1 j.val.2 j.property.2.2.1 j.property.2.2.2
    rw [hchar, hnorm] at h2
    exact h2.symm

private theorem dual_range_mkQL_eq_span_of_finite {E ι : Type*}
    [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℂ E] [Finite ι] (φ : ι → StrongDual ℂ E) :
    let stage : Submodule ℂ E := ⨅ j : ι, (φ j).ker
    Set.range (fun ℓ : StrongDual ℂ (E ⧸ stage) ↦ ℓ.comp stage.mkQL) =
      (Submodule.span ℂ (Set.range φ) : Set (StrongDual ℂ E)) := by
  intro stage
  classical
  let : Fintype ι := Fintype.ofFinite ι
  ext ψ
  constructor
  · rintro ⟨ℓ, rfl⟩
    let T : E →ₗ[ℂ] (ι → ℂ) := LinearMap.pi (fun j ↦ (φ j).toLinearMap)
    have hker : T.ker ≤ (ℓ.comp stage.mkQL).toLinearMap.ker := by
      intro x hx
      have hx' : x ∈ stage := by
        rw [Submodule.mem_iInf]
        intro j
        exact congrFun hx j
      change ℓ (stage.mkQ x) = 0
      rw [stage.mkQ_apply, (Submodule.Quotient.mk_eq_zero stage).mpr hx', map_zero]
    let f₀ : T.range →ₗ[ℂ] ℂ :=
      (Submodule.liftQ T.ker (ℓ.comp stage.mkQL).toLinearMap hker).comp
        T.quotKerEquivRange.symm.toLinearMap
    obtain ⟨g, hg⟩ := LinearMap.exists_extend f₀
    have hsum : ℓ.comp stage.mkQL = ∑ j : ι, g (Pi.single j 1) • φ j := by
      ext x
      have hTx : T x = ∑ j : ι, (φ j x) • Pi.single j (1 : ℂ) := by
        ext k
        simp [T, Finset.sum_apply, Pi.single_apply]
      have h1 : (ℓ.comp stage.mkQL) x = g (T x) := by
        have := congrArg (fun h : T.range →ₗ[ℂ] ℂ ↦ h ⟨T x, LinearMap.mem_range_self T x⟩) hg
        simpa [f₀, LinearEquiv.symm_apply_apply] using this.symm
      rw [h1, hTx, map_sum]
      simp [smul_eq_mul, mul_comm]
    change ℓ.comp stage.mkQL ∈ Submodule.span ℂ (Set.range φ)
    rw [hsum]
    exact Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · intro hψ
    have hker : stage ≤ ψ.toLinearMap.ker := by
      refine Submodule.span_induction
        (p := fun (ψ' : StrongDual ℂ E) _ ↦ stage ≤ ψ'.toLinearMap.ker)
        ?_ ?_ ?_ ?_ hψ
      · rintro _ ⟨j, rfl⟩ x hx
        rw [Submodule.mem_iInf] at hx
        exact hx j
      · intro x _; simp
      · intro a b _ _ ha hb x hx
        have ha' : a x = 0 := ha hx
        have hb' : b x = 0 := hb hx
        change a x + b x = 0
        rw [ha', hb', add_zero]
      · intro c a _ ha x hx
        have ha' : a x = 0 := ha hx
        change c * a x = 0
        rw [ha', mul_zero]
    let ℓ_lin : (E ⧸ stage) →ₗ[ℂ] ℂ := stage.liftQ ψ.toLinearMap hker
    have hcont : Continuous ℓ_lin := by
      have hq : Topology.IsQuotientMap (stage.mkQ : E → E ⧸ stage) :=
        QuotientAddGroup.isQuotientMap_mk _
      rw [hq.continuous_iff]
      exact ψ.continuous
    refine ⟨⟨ℓ_lin, hcont⟩, ?_⟩
    ext x
    rfl

/-- Paper: Theorem 8.3.3.1(2), p. 459.
The transposes of the linear functionals on the filtered quotient are precisely the
span of the selected Laurent coefficients on the principal-value space. -/
theorem sLocalGammaFiltration_dual_span (ω : PontryaginDual J₁(S)) (N : depths) :
    let stage := sLocalGammaFiltration (F := F) (S := S) ω N
    Set.range (fun ℓ : StrongDual ℂ ((fullPV(ω)) ⧸ stage) ↦ ℓ.comp stage.mkQL) =
      (Submodule.span ℂ (Set.range (fun j : ΓIndex(ω, sLocalGammaPoleCutoff (F := F) (S := S) ω N) ↦
        ΓCoeff(ω, j))) : Set (StrongDual ℂ (fullPV(ω)))) := by
  let U := sLocalGammaPoleCutoff (F := F) (S := S) ω N
  have hι_fin : Finite (ΓIndex(ω, U)) := sLocalGammaFiltration_coeff_independent_finite ω N
  exact @dual_range_mkQL_eq_span_of_finite _ _ _ _ _ _ _ hι_fin
    (fun j : ΓIndex(ω, U) ↦ ΓCoeff(ω, j))

/-- Pullback along a quotient preserves the dimension of its dual. When the
image has the given finite independent spanning family, this counts its indices. -/
private theorem finrank_quotient_dual_of_span {E ι : Type*} [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] [Fintype ι] (P : Submodule ℂ E) (a : ι → StrongDual ℂ E)
    (ha : LinearIndependent ℂ a)
    (hspan : Set.range (fun ℓ : StrongDual ℂ (E ⧸ P) ↦ ℓ.comp P.mkQL) =
      (Submodule.span ℂ (Set.range a) : Set (StrongDual ℂ E))) :
    Module.finrank ℂ (StrongDual ℂ (E ⧸ P)) = Fintype.card ι := by
  let L := (ContinuousLinearMap.precomp (τ := RingHom.id ℂ) ℂ P.mkQL).toLinearMap
  have hinj : Injective L := by
    intro f g h
    ext x
    obtain ⟨y, rfl⟩ := P.mkQ_surjective x
    exact DFunLike.congr_fun h y
  have hr : L.range = Submodule.span ℂ (Set.range a) := SetLike.coe_injective hspan
  rw [← LinearMap.finrank_range_of_inj hinj, hr, finrank_span_eq_card ha]

/-- Paper: Theorem 8.3.3.1(2), p. 459. The dimension of the finite annihilator
is the sum of the full archimedean multiplicities at its distinct selected centers. -/
theorem sLocalGammaFiltration_dual_finrank (ω : PontryaginDual J₁(S)) (N : depths) :
    let U := sLocalGammaPoleCutoff (F := F) (S := S) ω N
    Module.finrank ℂ (StrongDual ℂ (fullPV(ω) ⧸ sLocalGammaFiltration ω N)) =
      ∑ᶠ c : U, (arch(c.val)).card := by
  classical
  intro U
  let m (c : U) := (arch(c.val)).card
  let I := ΓIndex(ω, U)
  obtain ⟨hf, hi⟩ := sLocalGammaFiltration_coeff_independent ω N
  let : Fintype I := @Fintype.ofFinite I hf
  have hm (c : U) : 0 < m c := by
    obtain ⟨w, hw, _⟩ := c.property.2
    exact Finset.card_pos.mpr ⟨w, hw⟩
  let first (c : U) : I := ⟨(c.val, 1), c.property.1, c.property, zero_lt_one, hm c⟩
  have : Finite U := Finite.of_injective first fun a b h ↦
    Subtype.ext (congrArg (fun i : I ↦ i.val.1) h)
  let := Fintype.ofFinite U
  let e : I ≃ (Σ c : U, Fin (m c)) :=
    { toFun := fun i ↦ ⟨⟨i.val.1, i.property.2.1⟩, i.val.2 - 1, by
        have h := i.property.2.2
        change i.val.2 - 1 < (arch(i.val.1)).card
        omega⟩
      invFun := fun ⟨c, k⟩ ↦ ⟨(c.val, k.val + 1), c.property.1, c.property,
        Nat.zero_lt_succ _, k.isLt⟩
      left_inv := fun i ↦ Subtype.ext (Prod.ext rfl (Nat.sub_add_cancel i.property.2.2.1))
      right_inv := fun ⟨c, k⟩ ↦ rfl }
  calc
    _ = Fintype.card I := finrank_quotient_dual_of_span (sLocalGammaFiltration ω N)
      (fun j : I ↦ ΓCoeff(ω, j)) hi (sLocalGammaFiltration_dual_span ω N)
    _ = Fintype.card (Σ c : U, Fin (m c)) := Fintype.card_congr e
    _ = _ := by simp [m, Fintype.card_sigma, finsum_eq_sum_of_fintype]

/-- Along the norm-twist line through a quasi-character, an archimedean place has its
poles at an arithmetic progression running to the left. -/
private theorem sLocalGammaFiltration_iInf_placePoles (c₀ : Xₛ) (w : InfinitePlace F) :
    ∃ (a : ℂ) (step : ℝ), 0 < step ∧
      ∀ s : ℂ, w ∈ arch(shift(c₀, s)) ↔ ∃ m : ℕ, s = -(step * (m : ℝ) : ℂ) - a := by
  have htw (c : Xₛ) (a z : ℂ) : shift(shift(c, a), z) = shift(c, z + a) := by
    ext1 g
    change c g * _ ^ a * _ ^ z = c g * _ ^ (z + a)
    rw [add_comm, Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr
      (NNReal.coe_ne_zero.mpr (m(S) g).ne_zero)), mul_assoc]
  have hres_shift (z : ℂ) (g : w.Completionˣ) :
      sLocalInfiniteRestriction w (shift(c₀, z)) g =
        sLocalInfiniteRestriction w c₀ g *
          ((((Units.map nnNormHom.toMonoidHom ^ w.mult : w.Completionˣ →* ℝ≥0ˣ) g : ℝ≥0) : ℝ) : ℂ) ^ z := by
    have h1 := sLocalInfiniteRestriction_normTwist (F := F) (S := S) w z g
    rw [← h1]
    change c₀ _ * _ = c₀ _ * (((1 : Circle) : ℂ) * _)
    rw [Circle.coe_one, one_mul]
    rfl
  by_cases hw : w.IsReal
  · let p := (realLocalEulerParameters w hw (sLocalInfiniteRestriction w c₀)).exists.choose
    have hp := (realLocalEulerParameters w hw (sLocalInfiniteRestriction w c₀)).exists.choose_spec
    have hE (u : ℂ) :
        infiniteLocalEulerFactor w (sLocalInfiniteRestriction w (shift(c₀, u))) =
          Complex.Gammaℝ (u + (p.1 + (p.2.val : ℂ))) := by
      let e := (InfinitePlace.Completion.ringEquivRealOfIsReal hw).symm
      have hshape : ∀ x : ℝˣ, sLocalInfiniteRestriction w (shift(c₀, u))
          (Units.map e.toMonoidHom x) =
            (‖(x : ℝ)‖ : ℂ) ^ (p.1 + u) * (if 0 < (x : ℝ) then 1 else (-1 : ℂ)) ^ p.2.val := by
        intro x
        have hn : ‖(e (x : ℝ) : w.Completion)‖ = ‖(x : ℝ)‖ :=
          (InfinitePlace.Completion.isometryEquivRealOfIsReal hw).symm.isometry.norm_map_of_map_zero
            (map_zero e) (x : ℝ)
        have hm : (((Units.map nnNormHom.toMonoidHom ^ w.mult : w.Completionˣ →* ℝ≥0ˣ)
            (Units.map e.toMonoidHom x) : ℝ≥0) : ℝ) = ‖(x : ℝ)‖ := by
          simp [InfinitePlace.mult, hw, hn]
        rw [hres_shift, hp x, hm]
        have hne : (‖(x : ℝ)‖ : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr x.ne_zero)
        rw [Complex.cpow_add _ _ hne]
        ring
      have hq := (realLocalEulerParameters w hw (sLocalInfiniteRestriction w (shift(c₀, u)))).unique
        (realLocalEulerParameters w hw (sLocalInfiniteRestriction w (shift(c₀, u)))).exists.choose_spec
        (y₂ := (p.1 + u, p.2)) hshape
      simp only [infiniteLocalEulerFactor, hw, ↓reduceDIte, hq]
      congr 1; ring
    refine ⟨p.1 + (p.2.val : ℂ), 2, two_pos, fun s ↦ ?_⟩
    simp only [sLocalArchPolePlaces, Finset.mem_filter, Finset.mem_univ, true_and]
    have hfun : (fun z : ℂ ↦ infiniteLocalEulerFactor w
        (sLocalInfiniteRestriction w (shift(shift(c₀, s), z)))) =
        fun z : ℂ ↦ Complex.Gammaℝ (z + (s + (p.1 + (p.2.val : ℂ)))) := by
      funext z
      rw [htw, hE]
      congr 1; ring
    rw [hfun, meromorphicOrderAt_gammaR_lt_zero_iff]
    constructor <;> rintro ⟨m, hm⟩ <;> refine ⟨m, ?_⟩
    · push_cast at hm ⊢; linear_combination hm
    · push_cast at hm ⊢; linear_combination hm
  · have hwc : w.IsComplex := InfinitePlace.not_isReal_iff_isComplex.mp hw
    let p := (complexLocalEulerParameters w hwc (sLocalInfiniteRestriction w c₀)).exists.choose
    have hp := (complexLocalEulerParameters w hwc (sLocalInfiniteRestriction w c₀)).exists.choose_spec
    have hE (u : ℂ) :
        infiniteLocalEulerFactor w (sLocalInfiniteRestriction w (shift(c₀, u))) =
          Complex.Gammaℂ (u + (p.1 + (p.2.natAbs : ℂ) / 2)) / 2 := by
      let e := (InfinitePlace.Completion.ringEquivComplexOfIsComplex hwc).symm
      have hshape : ∀ x : ℂˣ, sLocalInfiniteRestriction w (shift(c₀, u))
          (Units.map e.toMonoidHom x) =
            ((‖(x : ℂ)‖ ^ 2 : ℝ) : ℂ) ^ (p.1 + u) * ((x : ℂ) / (‖(x : ℂ)‖ : ℂ)) ^ p.2 := by
        intro x
        have hn : ‖(e (x : ℂ) : w.Completion)‖ = ‖(x : ℂ)‖ :=
          (InfinitePlace.Completion.isometryEquivComplexOfIsComplex hwc).symm.isometry.norm_map_of_map_zero
            (map_zero e) (x : ℂ)
        have hm : (((Units.map nnNormHom.toMonoidHom ^ w.mult : w.Completionˣ →* ℝ≥0ˣ)
            (Units.map e.toMonoidHom x) : ℝ≥0) : ℝ) = ‖(x : ℂ)‖ ^ 2 := by
          simp [InfinitePlace.mult, hw, hn]
        rw [hres_shift, hp x, hm]
        have hne : ((‖(x : ℂ)‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr x.ne_zero))
        rw [Complex.cpow_add _ _ hne]
        ring
      have hq := (complexLocalEulerParameters w hwc (sLocalInfiniteRestriction w (shift(c₀, u)))).unique
        (complexLocalEulerParameters w hwc (sLocalInfiniteRestriction w (shift(c₀, u)))).exists.choose_spec
        (y₂ := (p.1 + u, p.2)) hshape
      simp only [infiniteLocalEulerFactor, hw, ↓reduceDIte, hq]
      congr 2; ring
    refine ⟨p.1 + (p.2.natAbs : ℂ) / 2, 1, one_pos, fun s ↦ ?_⟩
    simp only [sLocalArchPolePlaces, Finset.mem_filter, Finset.mem_univ, true_and]
    have hfun : (fun z : ℂ ↦ infiniteLocalEulerFactor w
        (sLocalInfiniteRestriction w (shift(shift(c₀, s), z)))) =
        fun z : ℂ ↦ Complex.Gammaℂ (z + (s + (p.1 + (p.2.natAbs : ℂ) / 2))) / 2 := by
      funext z
      rw [htw, hE]
      congr 2; ring
    rw [hfun, meromorphicOrderAt_gammaC_div_two_lt_zero_iff]
    constructor <;> rintro ⟨m, hm⟩ <;> refine ⟨m, ?_⟩
    · push_cast at hm ⊢; linear_combination hm
    · push_cast at hm ⊢; linear_combination hm

/-- An archimedean place has only finitely many poles to the right of a quasi-character
along its norm-twist line. -/
private theorem sLocalGammaFiltration_iInf_finite (c : Xₛ) (w : InfinitePlace F) :
    ({t : ℝ | 0 < t ∧ w ∈ arch(shift(c, (t : ℂ)))} : Set ℝ).Finite := by
  obtain ⟨a, step, hstep, hiff⟩ := sLocalGammaFiltration_iInf_placePoles c w
  obtain ⟨M, hM⟩ := exists_nat_gt (-a.re / step)
  refine ((Set.finite_lt_nat M).image fun m : ℕ ↦ -(step * (m : ℝ)) - a.re).subset ?_
  rintro t ⟨ht, hw⟩
  obtain ⟨m, hm⟩ := (hiff _).mp hw
  have hre : t = -(step * (m : ℝ)) - a.re := by
    have := congrArg Complex.re hm
    simpa using this
  refine ⟨m, ?_, hre.symm⟩
  have h1 : step * (m : ℝ) < -a.re := by linarith
  have h2 : (m : ℝ) < -a.re / step := by rwa [lt_div_iff₀ hstep, mul_comm]
  exact_mod_cast h2.trans hM

/-- Every quasi-character with an archimedean pole on the component lies in some cutoff. -/
private theorem sLocalGammaFiltration_iInf_mem_cutoff (ω : PontryaginDual J₁(S)) (c : Xₛ)
    (hc : onComponent(c, ω)) (hne : (arch(c)).Nonempty) :
    ∃ N : depths, c ∈ sLocalGammaPoleCutoff (F := F) (S := S) ω N := by
  obtain ⟨w, hw⟩ := hne
  refine ⟨fun w' ↦ (sLocalGammaFiltration_iInf_finite c w').toFinset.card, hc, w, hw, ?_⟩
  rw [Set.Finite.encard_eq_coe_toFinset_card (sLocalGammaFiltration_iInf_finite c w)]

/-- After the finite principal values, the pole order on a component is bounded by the
number of archimedean places with a pole there. -/
private theorem sLocalGammaFiltration_iInf_bound (g : B(S)) (c : Xₛ) :
    sLocalPolarMultiplicity (sAdelePrincipalValue F (Finset.Subset.refl S) g) c ≤
      (arch(c)).card := by
  obtain ⟨χ, s, rfl⟩ := exists_sLocalNormTwist (F := F) (S := S) c
  have hb := sLocalIdelicZFunction_principalValue_pole_bound (F := F) (S := S) g χ s
  let ch := quasiCharacterNormTwist (m(S)) (isProperMap_sIdeleQuotientNorm F S).continuous
    ((⟨Circle.coeHom, continuous_subtype_val⟩ : Circle →ₜ* ℂ).comp χ)
  have hcomp (G : Xₛ → ℂ) : meromorphicOrderAt (fun z ↦ G (shift(ch s, z))) 0 =
      meromorphicOrderAt (fun z ↦ G (ch z)) s := by
    have htw (z : ℂ) : shift(ch s, z) = ch (z + s) := normTwist_normTwist _ _ _ s z
    simp only [htw]
    rw [meromorphicOrderAt_fun_comp_add_const_eq_meromorphicOrderAt (f := fun z ↦ G (ch z)),
      zero_add]
  have hcard : (arch(ch s)).card = sLocalArchimedeanPoleMultiplicity χ s := by
    unfold sLocalArchPolePlaces sLocalArchimedeanPoleMultiplicity
    congr 1
    refine Finset.filter_congr fun w _ ↦ ?_
    rw [hcomp (fun c ↦ infiniteLocalEulerFactor w (sLocalInfiniteRestriction w c))]
  rw [hcard]
  unfold sLocalPolarMultiplicity
  rw [hcomp (sLocalIdelicZFunction (sAdelePrincipalValue F (Finset.Subset.refl S) g))]
  generalize meromorphicOrderAt (fun z ↦ sLocalIdelicZFunction
    (sAdelePrincipalValue F (Finset.Subset.refl S) g) (ch z)) s = o at hb ⊢
  induction o using WithTop.recTopCoe with
  | top => simp
  | coe n =>
    have hn : -(sLocalArchimedeanPoleMultiplicity χ s : ℤ) ≤ n := WithTop.coe_le_coe.mp hb
    simp only [WithTop.untop₀_coe]
    omega

/-- Paper: Theorem 8.3.3.1(3), p. 459.
The intersection of all stages is the entire-Mellin subspace. -/
theorem sLocalGammaFiltration_iInf (ω : PontryaginDual J₁(S)) :
    (⨅ N : depths, sLocalGammaFiltration ω N) = Γker(ω) := by
  apply le_antisymm
  · intro x hx
    obtain ⟨y, hy⟩ := x.property
    obtain ⟨g, rfl⟩ := Submodule.mkQ_surjective _ y
    let f := sAdelePrincipalValue F (Finset.Subset.refl S) g
    have hf : q(S, ω) f = x.val := hy
    rw [mem_sLocalGammaEntireSubmodule ω x f hf]
    intro c hc
    rw [← sLocalPolarMultiplicity_eq_zero_iff]
    by_contra hne
    have hN : 0 < sLocalPolarMultiplicity f c := Nat.pos_of_ne_zero hne
    have hbound : sLocalPolarMultiplicity f c ≤ (arch(c)).card :=
      sLocalGammaFiltration_iInf_bound g c
    obtain ⟨N, hcN⟩ := sLocalGammaFiltration_iInf_mem_cutoff ω c hc
      (Finset.card_pos.mp (hN.trans_le hbound))
    have hx' := (Submodule.mem_iInf _).mp hx N
    have h0 := (Submodule.mem_iInf _).mp hx'
      ⟨(c, sLocalPolarMultiplicity f c), hc, hcN, hN, hbound⟩
    change sLocalThetaPrincipalPartCoeff ω c hc (sLocalPolarMultiplicity f c) x.val = 0 at h0
    rw [← hf] at h0
    exact mem_sLocalThetaPoleBound_iff_leading (sLocalZ_centered f c).1 hN rfl h0
  · intro x hx
    obtain ⟨y, hy⟩ := x.property
    obtain ⟨g, rfl⟩ := Submodule.mkQ_surjective _ y
    let f := sAdelePrincipalValue F (Finset.Subset.refl S) g
    have hf : q(S, ω) f = x.val := hy
    have hent := (mem_sLocalGammaEntireSubmodule ω x f hf).mp hx
    refine (Submodule.mem_iInf _).mpr fun N ↦ (Submodule.mem_iInf _).mpr fun j ↦ ?_
    change sLocalThetaPrincipalPartCoeff ω j.val.1 j.property.1 j.val.2 x.val = 0
    rw [← hf]
    change sLocalZLaurentCoeff f j.val.1 (-(j.val.2 : ℤ)) = 0
    have hZ := (sLocalZ_centered f j.val.1).1
    have ha := hZ.meromorphicOrderAt_nonneg_iff_analyticAt_toMeromorphicNFAt.1
      (hent j.val.1 j.property.1)
    have he : (fun z ↦ sLocalIdelicZFunction f (shift(j.val.1, z)) /
        z ^ (-(j.val.2 : ℤ) + 1)) =ᶠ[𝓝[≠] (0 : ℂ)]
        (fun z ↦ z ^ j.val.2 * toMeromorphicNFAt
          (fun z ↦ sLocalIdelicZFunction f (shift(j.val.1, z))) 0 z / (z - 0)) := by
      filter_upwards [hZ.eq_nhdsNE_toMeromorphicNFAt, self_mem_nhdsWithin] with z hz hz0
      have hz0' : z ≠ 0 := hz0
      rw [hz, sub_zero, zpow_add₀ hz0', zpow_one, zpow_neg, zpow_natCast]
      field_simp
    change complexResidue (fun z ↦ sLocalIdelicZFunction f (shift(j.val.1, z)) /
        z ^ (-(j.val.2 : ℤ) + 1)) 0 = 0
    have hg : AnalyticAt ℂ (fun z ↦ z ^ j.val.2 * toMeromorphicNFAt
        (fun z ↦ sLocalIdelicZFunction f (shift(j.val.1, z))) 0 z) 0 :=
      (analyticAt_id.pow _).mul ha
    rw [mem_sLocalThetaPoleBound_iff_residue_congr he, complexResidue_div_sub hg]
    simp [zero_pow j.property.2.2.1.ne']

/-- Every unitary character of the norm-one group is the restriction of a quasi-character. -/
private theorem sLocalGammaOrbitalQuotient_coeff_exists (ω : PontryaginDual J₁(S)) :
    ∃ c₀ : Xₛ, onComponent(c₀, ω) := by
  let : LocallyCompactSpace (SAdeleRing F S)ˣ := (sIdeleGroup_description F S).2.2.1
  have := isClosed_sProjectedDiagonal (F := F) (S := S)
  obtain ⟨σ, hσ⟩ := sIdeleQuotientNorm_exists_section F S
  obtain ⟨t, ht⟩ := exists_ne (1 : ℝ≥0ˣ)
  have hr := range_normOneRestriction (m(S)) (isProperMap_sIdeleQuotientNorm F S)
    ⟨σ t, (hσ t).trans_ne ht⟩
  obtain ⟨c₀, hc₀⟩ : (⟨Circle.coeHom, continuous_subtype_val⟩ : Circle →ₜ* ℂ).comp ω ∈
      Set.range (normOneRestriction (m(S))) := hr ▸ ⟨ω, rfl⟩
  exact ⟨c₀, hc₀⟩

/-- A norm twist stays on the component of the quasi-character it twists. -/
private theorem sLocalGammaOrbitalQuotient_coeff_onComponent (ω : PontryaginDual J₁(S)) (c₀ : Xₛ)
    (h₀ : onComponent(c₀, ω)) (s : ℂ) : onComponent(shift(c₀, s), ω) := by
  refine Eq.trans ?_ h₀
  ext u
  change c₀ u.val * (((m(S) u.val : ℝ≥0) : ℝ) : ℂ) ^ s = c₀ u.val
  rw [u.prop]
  simp

/-- Two quasi-characters on one component differ by a norm twist. -/
private theorem sLocalGammaOrbitalQuotient_coeff_shift (ω : PontryaginDual J₁(S)) (c₀ c : Xₛ)
    (h₀ : onComponent(c₀, ω)) (hc : onComponent(c, ω)) : ∃ s : ℂ, c = shift(c₀, s) := by
  obtain ⟨σ, hσ⟩ := sIdeleQuotientNorm_exists_section F S
  let c₀inv := c₀.comp (ContinuousMonoidHom.inv J(S))
  let P : QuasiCharacter ℝ≥0ˣ := (c * c₀inv).comp σ
  obtain ⟨s, hs⟩ := (existsUnique_complexPower P).exists
  refine ⟨s, ?_⟩
  ext1 g
  let u : J(S) := g * (σ (m(S) g))⁻¹
  have hu_mem : u ∈ J₁(S) := by
    change m(S) (g * (σ (m(S) g))⁻¹) = 1
    rw [map_mul, map_inv, hσ, mul_inv_cancel]
  have hu_eq : c u = c₀ u := DFunLike.congr_fun (hc.trans h₀.symm) ⟨u, hu_mem⟩
  have hdecomp : g = u * σ (m(S) g) := by simp [u]
  have hcg : c g = c u * c (σ (m(S) g)) := by
    conv_lhs => rw [hdecomp]
    exact map_mul c _ _
  have hc₀g : c₀ g = c₀ u * c₀ (σ (m(S) g)) := by
    conv_lhs => rw [hdecomp]
    exact map_mul c₀ _ _
  have hP : c (σ (m(S) g)) * (c₀ (σ (m(S) g)))⁻¹ =
      (((m(S) g : ℝ≥0) : ℝ) : ℂ) ^ s := by
    have h1 := hs (m(S) g)
    change c (σ (m(S) g)) * c₀ (σ (m(S) g))⁻¹ = _ at h1
    rwa [map_inv] at h1
  have hc₀σ_ne : c₀ (σ (m(S) g)) ≠ 0 :=
    ((Group.isUnit _).map c₀).ne_zero
  change c g = c₀ g * (((m(S) g : ℝ≥0) : ℝ) : ℂ) ^ s
  rw [hcg, hc₀g, hu_eq, ← hP]
  field_simp [hc₀σ_ne]

/-- The pairs of an archimedean center on the component and an admissible Laurent order
form a countable set. -/
private theorem sLocalGammaOrbitalQuotient_coeff_countable (ω : PontryaginDual J₁(S)) :
    Countable (ΓIndex(ω, (Set.univ : Set Xₛ))) := by
  obtain ⟨c₀, h₀⟩ := sLocalGammaOrbitalQuotient_coeff_exists ω
  let P (w : InfinitePlace F) := sLocalGammaFiltration_iInf_placePoles c₀ w
  let pole (w : InfinitePlace F) (m : ℕ) : Xₛ :=
    shift(c₀, -((P w).choose_spec.choose * (m : ℝ) : ℂ) - (P w).choose)
  let U := ⋃ w : InfinitePlace F, Set.range (pole w)
  have hU : U.Countable := Set.countable_iUnion fun w ↦ Set.countable_range _
  have hmem (j : ΓIndex(ω, (Set.univ : Set Xₛ))) : j.val.1 ∈ U := by
    obtain ⟨s, hs⟩ := sLocalGammaOrbitalQuotient_coeff_shift ω c₀ j.val.1 h₀ j.property.1
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (j.property.2.2.1.trans_le j.property.2.2.2)
    rw [hs] at hw
    obtain ⟨m, hm⟩ := ((P w).choose_spec.choose_spec.2 s).mp hw
    exact Set.mem_iUnion.mpr ⟨w, m, by rw [hs, hm]⟩
  have : Countable U := hU.to_subtype
  refine Function.Injective.countable
    (f := fun j : ΓIndex(ω, (Set.univ : Set Xₛ)) ↦ ((⟨j.val.1, hmem j⟩ : U), j.val.2)) ?_
  intro j₁ j₂ h
  have h1 : j₁.val.1 = j₂.val.1 := congrArg (fun p ↦ p.1.val) h
  have h2 : j₁.val.2 = j₂.val.2 := congrArg (fun p ↦ p.2) h
  exact Subtype.ext (Prod.ext h1 h2)

/-- There are infinitely many pairs of an archimedean center on the component and an
admissible Laurent order. -/
private theorem sLocalGammaOrbitalQuotient_coeff_infinite (ω : PontryaginDual J₁(S)) :
    Infinite (ΓIndex(ω, (Set.univ : Set Xₛ))) := by
  obtain ⟨c₀, h₀⟩ := sLocalGammaOrbitalQuotient_coeff_exists ω
  let P (w : InfinitePlace F) := sLocalGammaFiltration_iInf_placePoles c₀ w
  let pole (w : InfinitePlace F) (m : ℕ) : Xₛ :=
    shift(c₀, -((P w).choose_spec.choose * (m : ℝ) : ℂ) - (P w).choose)
  have hpole (w : InfinitePlace F) (m : ℕ) : w ∈ arch(pole w m) :=
    ((P w).choose_spec.choose_spec.2 _).mpr ⟨m, rfl⟩
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
  obtain ⟨σ, hσ⟩ := sIdeleQuotientNorm_exists_section F S
  let t : ℝ≥0ˣ := Units.mk0 2 two_ne_zero
  let f : ℕ → ΓIndex(ω, (Set.univ : Set Xₛ)) := fun m ↦
    ⟨(pole w m, 1), sLocalGammaOrbitalQuotient_coeff_onComponent ω c₀ h₀ _, Set.mem_univ _,
      one_pos, Finset.card_pos.mpr ⟨w, hpole w m⟩⟩
  refine Infinite.of_injective f fun m₁ m₂ h ↦ ?_
  have hc : pole w m₁ = pole w m₂ := congrArg (fun j ↦ j.val.1) h
  have hg := DFunLike.congr_fun hc (σ t)
  change c₀ (σ t) * (((m(S) (σ t) : ℝ≥0) : ℝ) : ℂ) ^ (_ : ℂ) =
    c₀ (σ t) * (((m(S) (σ t) : ℝ≥0) : ℝ) : ℂ) ^ (_ : ℂ) at hg
  have hne : c₀ (σ t) ≠ 0 := ((Group.isUnit _).map c₀).ne_zero
  have hpow := congrArg norm (mul_left_cancel₀ hne hg)
  rw [hσ t] at hpow
  have h2 : (0 : ℝ) < ((t : ℝ≥0) : ℝ) := by norm_num [t]
  rw [Complex.norm_cpow_eq_rpow_re_of_pos h2, Complex.norm_cpow_eq_rpow_re_of_pos h2] at hpow
  have hre := (Real.rpow_right_inj h2 (by norm_num [t])).mp hpow
  have hstep := (P w).choose_spec.choose_spec.1
  have hm : (P w).choose_spec.choose * (m₁ : ℝ) = (P w).choose_spec.choose * (m₂ : ℝ) := by
    simpa [Complex.mul_re] using hre
  exact_mod_cast mul_left_cancel₀ hstep.ne' hm

/-- A class lies in the entire-Mellin subspace exactly when all of its archimedean
Laurent coefficients on the component vanish. -/
private theorem sLocalGammaOrbitalQuotient_coeff_ker (ω : PontryaginDual J₁(S))
    (x : fullPV(ω)) :
    x ∈ Γker(ω) ↔ ∀ j : ΓIndex(ω, (Set.univ : Set Xₛ)), ΓCoeff(ω, j) x = 0 := by
  rw [← sLocalGammaFiltration_iInf, Submodule.mem_iInf]
  constructor
  · intro h j
    obtain ⟨N, hN⟩ := sLocalGammaFiltration_iInf_mem_cutoff ω j.val.1 j.property.1
      (Finset.card_pos.mp (j.property.2.2.1.trans_le j.property.2.2.2))
    exact (Submodule.mem_iInf _).mp (h N) ⟨j.val, j.property.1, hN, j.property.2.2⟩
  · intro h N
    exact (Submodule.mem_iInf _).mpr fun j ↦
      h ⟨j.val, j.property.1, Set.mem_univ _, j.property.2.2⟩

-- Interpolate all principal parts by a Borel–Mittag-Leffler lift.
-- Norm translations give exponentially small finite interpolants at far-left poles;
-- the closed full principal-value range is Fréchet, so the corrections converge.
section GammaInterpolationHelpers

private theorem finite_interpolant_small
    (E ι : Type*) [AddCommGroup E] [Module ℂ E] [Fintype ι]
    (q : Seminorm ℂ E) (v : ι → ℝ → E) (a : ι → ℝ → ℂ) (b : ι → ℝ → ℝ)
    (hv : ∀ i, ∀ᶠ t in atTop, q (v i t) ≤ b i t)
    (ha : ∀ i, Tendsto (fun t ↦ ‖a i t‖ * b i t) atTop (𝓝 0)) :
    Tendsto (fun t ↦ q (∑ i, a i t • v i t)) atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall fun _ ↦ apply_nonneg _ _)
    (g := fun t ↦ ∑ i, ‖a i t‖ * b i t)
  · have hall : ∀ᶠ t in atTop, ∀ i, q (v i t) ≤ b i t :=
      Filter.eventually_all.mpr hv
    filter_upwards [hall] with t ht
    refine (Finset.le_sum_of_subadditive q (map_zero q).le (map_add_le_add q) _ _).trans ?_
    apply Finset.sum_le_sum
    intro i hi
    rw [map_smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (ht i) (norm_nonneg _)
  · simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun i _ ↦ ha i)
open Classical in
private theorem finite_level_small
    (E ι : Type*) [AddCommGroup E] [Module ℂ E] [Fintype ι]
    (P : Submodule ℂ E) (L : ι → E →ₗ[ℂ] ℂ)
    (ρ : ℝ → E →ₗ[ℂ] E)
    (hinv : ∀ t x, ρ t (ρ (-t) x) = x)
    (hP : ∀ t x, x ∈ P → ρ t x ∈ P)
    (hK : ∀ t x, x ∈ P → (∀ i, L i x = 0) → ∀ i, L i (ρ t x) = 0)
    (v : ι → E) (hvP : ∀ i, v i ∈ P)
    (hvL : ∀ i j, L i (v j) = if i = j then 1 else 0)
    (q q' : Seminorm ℂ E) (a : ℝ)
    (hbound : ∀ x, ∀ᶠ t in atTop, q (ρ t x) ≤ Real.exp (-a*t) * q' x)
    (hdecay : ∀ y ∈ P, ∀ i,
      Tendsto (fun t ↦ Real.exp (-a*t) * ‖L i (ρ (-t) y)‖) atTop (𝓝 0))
    (c : ι → ℂ) (ε : ℝ) (hε : 0 < ε) :
    ∃ x ∈ P, (∀ i, L i x = c i) ∧ q x < ε := by
  classical
  let y := ∑ i, c i • v i
  have hyP : y ∈ P := P.sum_mem fun i _ ↦ P.smul_mem _ (hvP i)
  have hyL (i) : L i y = c i := by simp [y, map_sum, map_smul, hvL]
  let z (t : ℝ) := ∑ i, L i (ρ (-t) y) • v i
  have hzP (t) : z t ∈ P := P.sum_mem fun i _ ↦ P.smul_mem _ (hvP i)
  have hzL (t) (i) : L i (z t) = L i (ρ (-t) y) := by simp [z, map_sum, map_smul, hvL]
  have hcoef (t) (i) : L i (ρ t (z t)) = c i := by
    have hzero (j) : L j (z t - ρ (-t) y) = 0 := by rw [map_sub, hzL]; exact sub_self _
    have hh := hK t (z t - ρ (-t) y) (P.sub_mem (hzP t) (hP _ _ hyP)) hzero i
    rw [map_sub, hinv, map_sub, sub_eq_zero, hyL] at hh
    exact hh
  have hsmall : Tendsto (fun t ↦ q (ρ t (z t))) atTop (𝓝 0) := by
    have h := finite_interpolant_small E ι q (fun i t ↦ ρ t (v i))
      (fun i t ↦ L i (ρ (-t) y)) (fun i t ↦ Real.exp (-a*t) * q' (v i))
      (fun i ↦ hbound (v i)) (fun i ↦ ?_)
    · simpa only [z, map_sum, map_smul] using h
    · have hh := (hdecay y hyP i).mul_const (q' (v i))
      convert hh using 1 <;> try { simp }
      funext t
      ring
  obtain ⟨t,ht⟩ := (hsmall.eventually (gt_mem_nhds hε)).exists
  exact ⟨ρ t (z t), hP _ _ (hzP t), hcoef t, ht⟩
private theorem image_action_bound
    (E κ U : Type*) [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    (p : SeminormFamily ℂ E κ) (hp : WithSeminorms p) (r : κ → ℝ)
    (ρ : ℝ → U → U) (J : U → E)
    (he : ∀ i t x, p i (J (ρ t x)) = Real.exp (-r i*t) * p i (J x))
    (q : Seminorm ℂ E) (hq : Continuous q) :
    ∃ a : ℝ, ∃ q' : Seminorm ℂ E,
      ∀ x, ∀ᶠ t in atTop, q (J (ρ t x)) ≤ Real.exp (-a*t) * q' (J x) := by
  classical
  obtain ⟨s,C,hC,hb⟩ := Seminorm.bound_sum_of_continuous hp q hq
  let a := -∑ i ∈ s, |r i|
  let q' : Seminorm ℂ E := C • ∑ i ∈ s, p i
  refine ⟨a,q',fun x ↦ ?_⟩
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  have hr (i) (hi : i ∈ s) : a ≤ r i := by
    have h := Finset.single_le_sum (fun i _ ↦ abs_nonneg (r i)) hi
    have h' := neg_abs_le (r i)
    dsimp [a]
    linarith
  have hsum : (∑ i ∈ s, p i (J (ρ t x))) ≤ Real.exp (-a*t) * ∑ i ∈ s, p i (J x) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    rw [he]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith [hr i hi])) (apply_nonneg _ _)
  have hh := hb (J (ρ t x))
  simp only [smul_apply, sum_apply, NNReal.smul_def, smul_eq_mul] at hh
  change q (J (ρ t x)) ≤ _ at hh
  calc
    q (J (ρ t x)) ≤ (C : ℝ) * ∑ i ∈ s, p i (J (ρ t x)) := hh
    _ ≤ (C : ℝ) * (Real.exp (-a*t) * ∑ i ∈ s, p i (J x)) := mul_le_mul_of_nonneg_left hsum C.coe_nonneg
    _ = Real.exp (-a*t) * q' (J x) := by
      simp only [q', smul_apply, sum_apply, NNReal.smul_def, smul_eq_mul]
      ring
private theorem exponential_polynomial_decay (s : ℂ) (a : ℝ) (hsa : s.re < a)
    (n : ℕ) (b : ℕ → ℂ) :
    Tendsto (fun t : ℝ ↦ Real.exp (-a*t) *
      ‖Complex.exp (s*(t : ℂ)) * ∑ k ∈ Finset.range n, b k * (t : ℂ)^k‖) atTop (𝓝 0) := by
  have hlim (k : ℕ) : Tendsto (fun t : ℝ ↦ t^k * Real.exp (-(a-s.re)*t)) atTop (𝓝 0) := by
    simpa only [Real.rpow_natCast] using
      tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k : ℝ) (a-s.re) (sub_pos.mpr hsa)
  apply squeeze_zero' (Eventually.of_forall fun _ ↦ mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
    (g := fun t : ℝ ↦ ∑ k ∈ Finset.range n, ‖b k‖ * (t^k * Real.exp (-(a-s.re)*t)))
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have hS : ‖∑ k ∈ Finset.range n, b k * (t : ℂ)^k‖ ≤ ∑ k ∈ Finset.range n, ‖b k‖ * t^k := by
      simpa only [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht] using
        norm_sum_le (Finset.range n) (fun k ↦ b k * (t : ℂ)^k)
    have he : Real.exp (-a*t) * ‖Complex.exp (s*(t : ℂ))‖ = Real.exp (-(a-s.re)*t) := by
      rw [Complex.norm_exp, ← Real.exp_add]
      congr 1
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      ring
    rw [norm_mul, ← mul_assoc, he]
    calc
      _ ≤ Real.exp (-(a-s.re)*t) * ∑ k ∈ Finset.range n, ‖b k‖ * t^k :=
        mul_le_mul_of_nonneg_left hS (Real.exp_pos _).le
      _ = _ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k hk
        ring
  · have h := tendsto_finsetSum (Finset.range n) (fun k _ ↦ (hlim k).const_mul ‖b k‖)
    simpa only [mul_zero, Finset.sum_const_zero] using h
open MeasureTheory in
private theorem bergman_trace_multiplier_norm
    (I : Set ℝ) (a : I) (N : ℕ) (f g : schwartzBergmanSubmodule I) (t : ℝ)
    (he : ∀ z ∈ Complex.re ⁻¹' I, g.val z = Complex.exp (-(t : ℂ)*z) * f.val z) :
    lpNorm (weightedVerticalTrace a N g.val) 2 volume =
      Real.exp (-t*(a : ℝ)) * lpNorm (weightedVerticalTrace a N f.val) 2 volume := by
  have hg := schwartzBergman_trace_memLp I a 2 (by norm_num) (by norm_num) N g
  have hf := schwartzBergman_trace_memLp I a 2 (by norm_num) (by norm_num) N f
  have hn (y : ℝ) : ‖weightedVerticalTrace a N g.val y‖ =
      ‖((Real.exp (-t*(a : ℝ))) • weightedVerticalTrace a N f.val) y‖ := by
    have hz : (a : ℂ) + (y : ℂ)*Complex.I ∈ Complex.re ⁻¹' I := by
      change ((a : ℂ) + (y : ℂ)*Complex.I).re ∈ I
      simpa using a.property
    simp only [weightedVerticalTrace]
    rw [he _ hz]
    simp only [weightedVerticalTrace, norm_mul, Complex.norm_exp, Pi.smul_apply, norm_smul,
      Real.norm_of_nonneg (Real.exp_pos _).le, Complex.mul_re, Complex.neg_re,
      Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
      Complex.add_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, neg_zero,
      add_zero, zero_add, sub_zero, mul_one]
    ring
  unfold lpNorm
  rw [eLpNorm_congr_norm_ae hg.aestronglyMeasurable
    (hf.const_smul (Real.exp (-t*(a : ℝ)))).aestronglyMeasurable (Eventually.of_forall hn)]
  change lpNorm ((Real.exp (-t*(a : ℝ))) • weightedVerticalTrace a N f.val) 2 volume = _
  rw [lpNorm_const_smul]
  change |Real.exp (-t*(a : ℝ))| * lpNorm (weightedVerticalTrace a N f.val) 2 volume = _
  rw [abs_of_pos (Real.exp_pos _)]
  rfl
private theorem finite_interpolation
    (E ι : Type*) [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [Fintype ι]
    (L : ι → E →L[ℂ] ℂ) (hL : LinearIndependent ℂ L) :
    Surjective (fun x : E ↦ fun i ↦ L i x) := by
  classical
  let T : E →ₗ[ℂ] (ι → ℂ) := LinearMap.pi (fun i ↦ (L i).toLinearMap)
  change Surjective T
  apply LinearMap.dualMap_injective_iff.mp
  apply (injective_iff_map_eq_zero _).mpr
  intro f hf
  have hsum : ∑ i, f (Pi.single i 1) • L i = 0 := by
    ext x
    have hTx : T x = ∑ i, L i x • Pi.single i (1 : ℂ) := by
      ext j
      simp [T, Pi.single_apply]
    have hh := congrArg (fun ℓ : Module.Dual ℂ E ↦ ℓ x) hf
    change f (T x) = 0 at hh
    rw [hTx, map_sum] at hh
    simpa only [sum_apply, smul_apply, map_smul, smul_eq_mul, mul_comm, zero_apply] using hh
  have hc := (Fintype.linearIndependent_iff.mp hL) (fun i ↦ f (Pi.single i 1)) hsum
  apply LinearMap.ext
  intro u
  have hu : u = ∑ i, u i • Pi.single i (1 : ℂ) := by
    ext j
    simp [Pi.single_apply]
  change f u = 0
  rw [hu,map_sum]
  simp only [map_smul, hc, smul_zero, Finset.sum_const_zero]
private theorem gamma_frechet_embed
    {X Y : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
    (i : X →L[ℂ] Y) (hi : IsClosedEmbedding i) (hY : IsFrechetTVS Y) : IsFrechetTVS X := by
  obtain ⟨hadd,hpoly,hmet,hcomplete⟩ := hY
  let : UniformSpace Y := IsTopologicalAddGroup.rightUniformSpace Y
  let : IsUniformAddGroup Y := isUniformAddGroup_of_addCommGroup
  let : CompleteSpace Y := hcomplete
  let : UniformSpace X := IsTopologicalAddGroup.rightUniformSpace X
  let : IsUniformAddGroup X := isUniformAddGroup_of_addCommGroup
  have hu := AddMonoidHom.isUniformInducing_of_isInducing (f := i.toLinearMap.toAddMonoidHom) hi.isInducing
  exact ⟨inferInstance, hi.eq_induced ▸ PolynormableSpace.induced i.toLinearMap,
    hi.isEmbedding.metrizableSpace, hu.completeSpace hi.isClosed_range.isComplete⟩
private theorem gamma_range_frechet (F : Type*) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (ω : PontryaginDual (sIdeleQuotientNorm F S).ker) :
    IsFrechetTVS ↥((sLocalHomogeneousThetaPrincipalValue (F := F) (Finset.Subset.refl S) ω).range) := by
  let D := (sLocalHomogeneousThetaPrincipalValue (F := F) (Finset.Subset.refl S) ω).range
  have hD : IsClosed (D : Set (SLocalHomogeneousThetaSpace F S ω)) :=
    (sLocalHomogeneousThetaPrincipalValue_isClosedEmbedding (F := F) (Finset.Subset.refl S) ω).isClosed_range
  exact gamma_frechet_embed D.subtypeL (D.isClosedEmbedding_subtypeL hD)
    (sLocalHomogeneousThetaSpace_frechet (F := F) (S := S) ω)
private theorem action_on_range
    (G E : Type*) [Monoid G] [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    (A : G →* (E →L[ℂ] E)) (P : E →ₗ[ℂ] E)
    (hcomm : ∀ g x, A g (P x) = P (A g x)) :
    ∃ ρ : G →* (P.range →L[ℂ] P.range), ∀ g x, (ρ g x).val = A g x.val := by
  have hpres (g) : ∀ x ∈ P.range, A g x ∈ P.range := by
    rintro x ⟨y,rfl⟩
    exact ⟨A g y,(hcomm g y).symm⟩
  let ρ (g : G) : P.range →L[ℂ] P.range := (A g).restrict (hpres g)
  refine ⟨{ toFun := ρ, map_one' := ?_, map_mul' := ?_ },fun g x ↦ rfl⟩
  · ext x
    change A 1 x.val = x.val
    rw [A.map_one]
    rfl
  · intro g h
    ext x
    change A (g*h) x.val = A g (A h x.val)
    rw [A.map_mul]
    rfl
private theorem product_action_bound
    (E X Y κ ιY : Type*) [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
    (p : SeminormFamily ℂ X κ) (hp : WithSeminorms p)
    (q : SeminormFamily ℂ Y ιY) (hq : WithSeminorms q)
    (r : κ → ℝ) (s : ιY → ℝ)
    (ρ : ℝ → E →ₗ[ℂ] E) (J : E →ₗ[ℂ] X × Y) (hJ : IsInducing J)
    (hx : ∀ i t x, p i (J (ρ t x)).1 = Real.exp (-r i*t) * p i (J x).1)
    (hy : ∀ i t x, q i (J (ρ t x)).2 = Real.exp (-s i*t) * q i (J x).2)
    (Q : Seminorm ℂ E) (hQ : Continuous Q) :
    ∃ a : ℝ, ∃ Q' : Seminorm ℂ E,
      ∀ x, ∀ᶠ t in atTop, Q (ρ t x) ≤ Real.exp (-a*t) * Q' x := by
  let : PolynormableSpace ℂ X := hp.toPolynormableSpace
  let : PolynormableSpace ℂ Y := hq.toPolynormableSpace
  obtain ⟨B,hB,hQB⟩ := Seminorm.exists_le_comp_of_isInducing hQ hJ
  let Bx := B.comp (LinearMap.inl ℂ X Y)
  let By := B.comp (LinearMap.inr ℂ X Y)
  have hBx : Continuous Bx := hB.comp (continuous_id.prodMk continuous_const)
  have hBy : Continuous By := hB.comp (continuous_const.prodMk continuous_id)
  obtain ⟨ax,Bx',hx'⟩ := image_action_bound X κ E p hp r (fun t ↦ ρ t) (fun x ↦ (J x).1) hx Bx hBx
  obtain ⟨ay,By',hy'⟩ := image_action_bound Y ιY E q hq s (fun t ↦ ρ t) (fun x ↦ (J x).2) hy By hBy
  let a := min ax ay
  let Q' := (Bx'.comp ((LinearMap.fst ℂ X Y).comp J)) + (By'.comp ((LinearMap.snd ℂ X Y).comp J))
  refine ⟨a,Q',fun x ↦ ?_⟩
  filter_upwards [hx' x,hy' x,eventually_ge_atTop (0 : ℝ)] with t htX htY ht
  have heX : Real.exp (-ax*t) ≤ Real.exp (-a*t) := Real.exp_le_exp.mpr (by have := min_le_left ax ay; dsimp [a]; nlinarith)
  have heY : Real.exp (-ay*t) ≤ Real.exp (-a*t) := Real.exp_le_exp.mpr (by have := min_le_right ax ay; dsimp [a]; nlinarith)
  calc
    Q (ρ t x) ≤ B (J (ρ t x)) := hQB _
    _ ≤ Bx (J (ρ t x)).1 + By (J (ρ t x)).2 := by
      have hb := map_add_le_add B ((J (ρ t x)).1,0) (0,(J (ρ t x)).2)
      change B ((J (ρ t x)).1,(J (ρ t x)).2) ≤
        B ((J (ρ t x)).1,0) + B (0,(J (ρ t x)).2)
      simpa only [Prod.mk_add_mk,add_zero,zero_add] using hb
    _ ≤ Real.exp (-ax*t) * Bx' (J x).1 + Real.exp (-ay*t) * By' (J x).2 := add_le_add htX htY
    _ ≤ Real.exp (-a*t) * (Bx' (J x).1 + By' (J x).2) := by
      rw [mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right heX (apply_nonneg _ _))
        (mul_le_mul_of_nonneg_right heY (apply_nonneg _ _))
    _ = Real.exp (-a*t) * Q' x := rfl
private theorem finite_code_prefix (ι : Type*) (code : ι → ℕ)
    (hf : ∀ n, Finite {i : ι // code i = n}) (k : ℕ) :
    Finite {i : ι // code i ≤ k} := by
  letI (n : Fin (k+1)) : Finite {i : ι // code i = n.val} := hf n.val
  let f : {i : ι // code i ≤ k} → (n : Fin (k+1)) × {i : ι // code i = n.val} :=
    fun i ↦ ⟨⟨code i.val,Nat.lt_succ_of_le i.property⟩,⟨i.val,rfl⟩⟩
  apply Finite.of_injective f
  intro i j h
  apply Subtype.ext
  exact congrArg (fun x : (n : Fin (k+1)) × {i : ι // code i = n.val} ↦ x.2.val) h
open Classical in
private theorem surjective_of_translated_coefficients
    (E ι : Type*) [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    (hE : IsFrechetTVS E) (L : ι → E →L[ℂ] ℂ) (code : ι → ℕ)
    (hf : ∀ k, Finite {i : ι // code i = k})
    (hv : ∀ k, ∃ v : {i : ι // code i = k} → E,
      (∀ i j, code j < k → L j (v i) = 0) ∧
      ∀ i j, (i = j → L j.val (v i) = 1) ∧ (i ≠ j → L j.val (v i) = 0))
    (ρ : ℝ → E →ₗ[ℂ] E) (hinv : ∀ t x, ρ t (ρ (-t) x) = x)
    (hker : ∀ (p : ℕ → Prop) t x, (∀ i, p (code i) → L i x = 0) →
      ∀ i, p (code i) → L i (ρ t x) = 0)
    (hbound : ∀ q : Seminorm ℂ E, Continuous q → ∃ a : ℝ, ∃ q' : Seminorm ℂ E,
      ∀ x, ∀ᶠ t in atTop, q (ρ t x) ≤ Real.exp (-a*t) * q' x)
    (htail : ∀ a : ℝ, ∃ K : ℕ, ∀ i, K ≤ code i → ∀ y,
      Tendsto (fun t ↦ Real.exp (-a*t) * ‖L i (ρ (-t) y)‖) atTop (𝓝 0)) :
    Surjective (fun x : E ↦ fun i ↦ L i x) := by
  obtain ⟨hadd,hpoly,hmet,hcomplete⟩ := hE
  let : UniformSpace E := IsTopologicalAddGroup.rightUniformSpace E
  let : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
  let : CompleteSpace E := hcomplete
  letI (k : ℕ) : Fintype {i : ι // code i = k} := Fintype.ofFinite _
  have hs : Surjective (fun x : E ↦ fun k (i : {i : ι // code i = k}) ↦ L i.val x) := by
    apply surjective_coeff_of_eventually_small
    · intro k c
      obtain ⟨v,hv0,hvraw⟩ := hv k
      have hv1 (i j) : L j.val (v i) = if i = j then 1 else 0 := by
        by_cases h : i = j
        · rw [if_pos h]; exact (hvraw i j).1 h
        · rw [if_neg h]; exact (hvraw i j).2 h
      let y := ∑ i, c i • v i
      refine ⟨y,?_,?_⟩
      · intro j hj i
        simp [y,map_sum,map_smul,hv0 _ _ (by rw [i.property]; exact hj)]
      · intro i
        simp [y,map_sum,map_smul,hv1,eq_comm]
    · intro q hq
      obtain ⟨a,q',hb⟩ := hbound q hq
      obtain ⟨K,hK⟩ := htail a
      refine ⟨K,fun k hk c ε hε ↦ ?_⟩
      let P : Submodule ℂ E := ⨅ i : {i : ι // code i < k}, (L i.val).ker
      have hP (x : E) : x ∈ P ↔ ∀ i, code i < k → L i x = 0 := by simp [P]
      obtain ⟨v,hv0,hv1⟩ := hv k
      obtain ⟨x,hx,hL,hsmall⟩ := finite_level_small E {i : ι // code i = k} P
        (fun i ↦ (L i.val).toLinearMap) ρ hinv
        (fun t x hx ↦ (hP _).mpr (hker (fun n ↦ n < k) t x ((hP _).mp hx)))
        (fun t x hx hz i ↦ hker (fun n ↦ n ≤ k) t x (fun j hj ↦ by
          rcases lt_or_eq_of_le hj with hj | hj
          · exact (hP _).mp hx j hj
          · exact hz ⟨j,hj⟩) i.val (by rw [i.property]))
        v (fun i ↦ (hP _).mpr (hv0 i)) (fun i j ↦ by
          by_cases h : i = j
          · subst j
            rw [if_pos rfl]
            exact (hv1 i i).1 rfl
          · rw [if_neg h]
            exact (hv1 j i).2 (Ne.symm h)) q q' a hb
        (fun y hy i ↦ hK i.val (by rw [i.property]; exact hk) y) c ε hε
      · refine ⟨x,fun j hj i ↦ (hP x).mp hx i.val ?_,hL,hsmall⟩
        rw [i.property]
        exact hj
  intro c
  obtain ⟨x,hx⟩ := hs (fun k i ↦ c i.val)
  refine ⟨x,funext fun i ↦ ?_⟩
  exact congrFun (congrFun hx (code i)) ⟨i,rfl⟩
private theorem real_action_inverse (E : Type*) [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    (B : Multiplicative ℝ →* (E →L[ℂ] E)) (t : ℝ) (x : E) :
    B (Multiplicative.ofAdd (-t)) (B (Multiplicative.ofAdd (-(-t))) x) = x := by
  have hh : (Multiplicative.ofAdd (-t) : Multiplicative ℝ) * Multiplicative.ofAdd (-(-t)) = 1 := by
    change -t + -(-t) = 0
    ring
  have hB : B (Multiplicative.ofAdd (-t)) * B (Multiplicative.ofAdd (-(-t))) = 1 := by
    rw [← B.map_mul,hh,B.map_one]
  exact congrArg (fun f : E →L[ℂ] E ↦ f x) hB

private theorem gamma_full_action (ω : PontryaginDual J₁(S)) :
    ∃ ρ : J(S) →* (fullPV(ω) →L[ℂ] fullPV(ω)),
      ∀ g x, (ρ g x).val = A(S, ω) g x.val := by
  exact action_on_range J(S) Θ(S, ω) A(S, ω) PV((Finset.Subset.refl S), ω)
    (fun g x ↦ (sLocalPW_principalValue_diagram_comm (F := F) (Finset.Subset.refl S) ω g x).symm)

private theorem gamma_action_laurent (ω : PontryaginDual J₁(S)) (x : Θ(S, ω))
    (c : Xₛ) (hc : onComponent(c, ω)) (k : ℕ) (hk : k ≤ sLocalRhoPoleOrder c)
    (u : (SAdeleRing F S)ˣ) :
    sLocalThetaPrincipalPartCoeff ω c hc k (A(S, ω) (QuotientGroup.mk u) x) =
      c (QuotientGroup.mk u) * ∑ j ∈ Finset.range (sLocalRhoPoleOrder c-k+1),
        sLocalThetaPrincipalPartCoeff ω c hc (k+j) x *
          (Real.log (((m(S) (QuotientGroup.mk u)).val : ℝ)) : ℂ)^j / (j.factorial : ℂ) := by
  obtain ⟨f,rfl⟩ := Submodule.mkQ_surjective (LinearMap.ker (sLocalHomogeneousAdelicTheta F S ω)) x
  rw [(existsUnique_sLocalHomogeneousThetaAction (F := F) (S := S) ω).exists.choose_spec.2 u f]
  change sLocalPrincipalPartCoeff c k (schwartzBruhatUnitTranslate u f) =
    c (QuotientGroup.mk u) * ∑ j ∈ Finset.range (sLocalRhoPoleOrder c-k+1),
      sLocalPrincipalPartCoeff c (k+j) f *
        (Real.log (((m(S) (QuotientGroup.mk u)).val : ℝ)) : ℂ)^j / (j.factorial : ℂ)
  exact sLocalPrincipalPartCoeff_translate c k hk u f

private theorem gamma_high_coeff_zero (ω : PontryaginDual J₁(S)) (x : fullPV(ω))
    (c : Xₛ) (hc : onComponent(c, ω)) (k : ℕ) (hk : (arch(c)).card < k) :
    sLocalThetaPrincipalPartCoeff ω c hc k x.val = 0 := by
  obtain ⟨y,hy⟩ := x.property
  obtain ⟨f,rfl⟩ := Submodule.mkQ_surjective (LinearMap.ker (sLocalHomogeneousAdelicTheta F S ω)) y
  let g := sAdelePrincipalValue F (Finset.Subset.refl S) f
  have hg : q(S, ω) g = x.val := hy
  rw [← hg]
  change sLocalPrincipalPartCoeff c k g = 0
  by_contra hne
  have hpos : 0 < k := lt_of_le_of_lt (Nat.zero_le _) hk
  have hpole := (sLocalPrincipalPartCoeff_ne_zero_imp_pole c k hpos g hne).2.1
  have hb := gammaFiltration_principalValue_bound f c
  dsimp [g] at hpole
  omega

private theorem gamma_zeta_translate (χ : PontryaginDual J(S)) (g : J(S)) :
    let ω := χ.comp (⟨(m(S)).ker.subtype, continuous_subtype_val⟩ : J₁(S) →ₜ* J(S))
    let Z := sLocalZetaPair (F := F) (S := S) χ
    ∀ x : Θ(S, ω),
      EqOn (Z (A(S, ω) g x)).1.val
        (fun z ↦ shift((⟨Circle.coeHom, continuous_subtype_val⟩ : Circle →ₜ* ℂ).comp χ, z) g * (Z x).1.val z)
        (Complex.re ⁻¹' Ioi (0 : ℝ)) ∧
      EqOn (Z (A(S, ω) g x)).2.val
        (fun z ↦ shift((⟨Circle.coeHom, continuous_subtype_val⟩ : Circle →ₜ* ℂ).comp χ, z) g * (Z x).2.val z)
        (Complex.re ⁻¹' Iio (1 : ℝ)) := by
  intro ω Z x
  obtain ⟨u,rfl⟩ := QuotientGroup.mk_surjective g
  refine Quotient.inductionOn' x ?_
  intro f
  have ha := (existsUnique_sLocalHomogeneousThetaAction (F := F) (S := S) ω).exists.choose_spec.2 u f
  have ht := sLocalZetaPair_translate (F := F) (S := S) χ u f
  constructor
  · intro z hz
    have he := congrArg (fun y : Θ(S, ω) ↦ (Z y).1.val z) ha
    exact he.trans (ht.1 hz)
  · intro z hz
    have he := congrArg (fun y : Θ(S, ω) ↦ (Z y).2.val z) ha
    exact he.trans (ht.2 hz)

open MeasureTheory in
private theorem gamma_action_bound (χ : PontryaginDual J(S)) (g : ℝ → J(S))
    (hnorm : ∀ t, (((m(S) (g t)).val : ℝ)) = Real.exp (-t))
    (hχ : ∀ t, χ (g t) = 1) :
    let ω := χ.comp (⟨(m(S)).ker.subtype, continuous_subtype_val⟩ : J₁(S) →ₜ* J(S))
    ∀ (ρ : J(S) →* (fullPV(ω) →L[ℂ] fullPV(ω))),
      (∀ h x, (ρ h x).val = A(S, ω) h x.val) →
    ∀ Q : Seminorm ℂ (fullPV(ω)), Continuous Q →
      ∃ a : ℝ, ∃ Q' : Seminorm ℂ (fullPV(ω)),
        ∀ x, ∀ᶠ t in atTop, Q (ρ (g t) x) ≤ Real.exp (-a*t) * Q' x := by
  intro ω ρ hρ Q hQ
  let X := SchwartzBergman (Ioi (0 : ℝ))
  let Y := SchwartzBergman (Iio (1 : ℝ))
  let Z := sLocalZetaPair (F := F) (S := S) χ
  let J : fullPV(ω) →ₗ[ℂ] X × Y := Z.comp (fullPV(ω)).subtype
  have hJ : IsInducing J := (sLocalZetaPair_isClosedEmbedding (F := F) (S := S) χ).isInducing.comp
    Topology.IsInducing.subtypeVal
  let p (I : Set ℝ) : I × ℕ → Seminorm ℂ (SchwartzBergman I) := fun i ↦ Seminorm.of
    (fun f : schwartzBergmanSubmodule I ↦ (eLpNorm (weightedVerticalTrace i.1 i.2 f.val) 2 volume).toReal)
    (schwartzBergman_l2_seminorm I i).1 (schwartzBergman_l2_seminorm I i).2
  have hp (I : Set ℝ) : WithSeminorms (p I) := withGeneratingSeminorms_spec _ _
  have hfactor (t : ℝ) (z : ℂ) :
      shift((⟨Circle.coeHom, continuous_subtype_val⟩ : Circle →ₜ* ℂ).comp χ, z) (g t) =
        Complex.exp (-(t : ℂ)*z) := by
    change (χ (g t) : ℂ) * ((((m(S) (g t)).val : ℝ) : ℂ)^z) = _
    rw [hχ t, Circle.coe_one, one_mul, hnorm t]
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'),
      ← Complex.ofReal_log (Real.exp_pos _).le, Real.log_exp, Complex.ofReal_neg]
  apply product_action_bound (fullPV(ω)) X Y ((Ioi (0 : ℝ)) × ℕ) ((Iio (1 : ℝ)) × ℕ)
    (p _) (hp _) (p _) (hp _) (fun i ↦ (i.1 : ℝ)) (fun i ↦ (i.1 : ℝ))
    (fun t ↦ (ρ (g t)).toLinearMap) J hJ ?_ ?_ Q hQ
  · intro i t x
    have he : ∀ z ∈ Complex.re ⁻¹' Ioi (0 : ℝ),
        (J (ρ (g t) x)).1.val z = Complex.exp (-(t : ℂ)*z) * (J x).1.val z := by
      intro z hz
      have hmap := congrArg (fun y : Θ(S, ω) ↦ (Z y).1.val z) (hρ (g t) x)
      have ht := (gamma_zeta_translate χ (g t) x.val).1 hz
      exact hmap.trans (ht.trans (congrArg (fun w : ℂ ↦ w * (J x).1.val z) (hfactor t z)))
    have h := bergman_trace_multiplier_norm (Ioi (0 : ℝ)) i.1 i.2 (J x).1 (J (ρ (g t) x)).1 t he
    change lpNorm (weightedVerticalTrace i.1 i.2 (J (ρ (g t) x)).1.val) 2 volume =
      Real.exp (-(i.1 : ℝ)*t) * lpNorm (weightedVerticalTrace i.1 i.2 (J x).1.val) 2 volume
    rw [show -(i.1 : ℝ)*t = -t*(i.1 : ℝ) by ring]
    exact h
  · intro i t x
    have he : ∀ z ∈ Complex.re ⁻¹' Iio (1 : ℝ),
        (J (ρ (g t) x)).2.val z = Complex.exp (-(t : ℂ)*z) * (J x).2.val z := by
      intro z hz
      have hmap := congrArg (fun y : Θ(S, ω) ↦ (Z y).2.val z) (hρ (g t) x)
      have ht := (gamma_zeta_translate χ (g t) x.val).2 hz
      exact hmap.trans (ht.trans (congrArg (fun w : ℂ ↦ w * (J x).2.val z) (hfactor t z)))
    have h := bergman_trace_multiplier_norm (Iio (1 : ℝ)) i.1 i.2 (J x).2 (J (ρ (g t) x)).2 t he
    change lpNorm (weightedVerticalTrace i.1 i.2 (J (ρ (g t) x)).2.val) 2 volume =
      Real.exp (-(i.1 : ℝ)*t) * lpNorm (weightedVerticalTrace i.1 i.2 (J x).2.val) 2 volume
    rw [show -(i.1 : ℝ)*t = -t*(i.1 : ℝ) by ring]
    exact h

private theorem gamma_weight_shift (τ : ℝ≥0ˣ →ₜ* J(S)) (hτ : RightInverse τ (m(S)))
    (c : Xₛ) (z : ℂ) :
    let u : ℝ≥0ˣ := Units.mk0 2 two_ne_zero
    Real.log ‖shift(c,z) (τ u)‖ / Real.log 2 = Real.log ‖c (τ u)‖ / Real.log 2 + z.re := by
  intro u
  have hu : (((u : ℝ≥0ˣ).val : ℝ)) = 2 := by norm_num [u]
  have hn : ‖shift(c,z) (τ u)‖ = ‖c (τ u)‖ * (2 : ℝ)^z.re := by
    change ‖c (τ u) * ((((m(S) (τ u)).val : ℝ) : ℂ)^z)‖ = _
    rw [norm_mul,hτ u,hu,Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num)]
  have hc : ‖c (τ u)‖ ≠ 0 := norm_ne_zero_iff.mpr (((Group.isUnit (τ u)).map c).ne_zero)
  rw [hn,Real.log_mul hc (Real.rpow_pos_of_pos (by norm_num) _).ne',Real.log_rpow (by norm_num)]
  have hlog : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  field_simp

private theorem gamma_finite_centers_above (ω : PontryaginDual J₁(S))
    (τ : ℝ≥0ˣ →ₜ* J(S)) (hτ : RightInverse τ (m(S))) (A : ℝ) :
    let u : ℝ≥0ˣ := Units.mk0 2 two_ne_zero
    Set.Finite {c : Xₛ | onComponent(c,ω) ∧ (arch(c)).Nonempty ∧
      A ≤ Real.log ‖c (τ u)‖ / Real.log 2} := by
  intro u
  classical
  obtain ⟨c₀,h₀⟩ := sLocalGammaOrbitalQuotient_coeff_exists ω
  let P (w : InfinitePlace F) := sLocalGammaFiltration_iInf_placePoles c₀ w
  let b := Real.log ‖c₀ (τ u)‖ / Real.log 2
  let pole (w : InfinitePlace F) (n : ℕ) : Xₛ :=
    shift(c₀, -((P w).choose_spec.choose * (n : ℝ) : ℂ) - (P w).choose)
  choose N hN using fun w : InfinitePlace F ↦
    exists_nat_gt ((b - (P w).choose.re - A) / (P w).choose_spec.choose)
  let U := ⋃ w : InfinitePlace F, Set.range (fun n : Fin (N w) ↦ pole w n.val)
  have hU : U.Finite := Set.finite_iUnion fun w ↦ Set.finite_range _
  apply hU.subset
  rintro c ⟨hc,hw,hA⟩
  obtain ⟨s,hs⟩ := sLocalGammaOrbitalQuotient_coeff_shift ω c₀ c h₀ hc
  obtain ⟨w,hw⟩ := hw
  rw [hs] at hw
  obtain ⟨n,hn⟩ := ((P w).choose_spec.choose_spec.2 s).mp hw
  have he : c = pole w n := by rw [hs,hn]
  have hwgt : Real.log ‖c (τ u)‖ / Real.log 2 =
      b - (P w).choose_spec.choose * (n : ℝ) - (P w).choose.re := by
    rw [he]
    have h := gamma_weight_shift τ hτ c₀
      (-((P w).choose_spec.choose * (n : ℝ) : ℂ) - (P w).choose)
    change Real.log ‖(pole w n) (τ u)‖ / Real.log 2 = b + _ at h
    rw [h]
    simp only [Complex.sub_re,Complex.neg_re,Complex.ofReal_re,Complex.mul_re,
      Complex.ofReal_im,mul_zero,sub_zero]
    ring
  have hstep := (P w).choose_spec.choose_spec.1
  have hnr : (n : ℝ) < N w := lt_of_le_of_lt
    ((le_div_iff₀ hstep).mpr (by rw [hwgt] at hA; linarith)) (hN w)
  have hnn : n < N w := by exact_mod_cast hnr
  exact Set.mem_iUnion.mpr ⟨w,⟨⟨n,hnn⟩,he.symm⟩⟩

private theorem gamma_finite_indices_above (ω : PontryaginDual J₁(S))
    (τ : ℝ≥0ˣ →ₜ* J(S)) (hτ : RightInverse τ (m(S))) (A : ℝ) :
    let u : ℝ≥0ˣ := Units.mk0 2 two_ne_zero
    Set.Finite {j : ΓIndex(ω,(Set.univ : Set Xₛ)) |
      A ≤ Real.log ‖j.val.1 (τ u)‖ / Real.log 2} := by
  intro u
  have hC := gamma_finite_centers_above ω τ hτ A
  apply Set.Finite.of_injOn (f := fun j : ΓIndex(ω,(Set.univ : Set Xₛ)) ↦ j.val) ?_
    Subtype.val_injective.injOn (hC.prod (Set.finite_Iic (Fintype.card (InfinitePlace F))))
  intro j hj
  exact ⟨⟨j.property.1,Finset.card_pos.mp (j.property.2.2.1.trans_le j.property.2.2.2),hj⟩,
    j.property.2.2.2.trans (Finset.card_le_univ _)⟩

private theorem gamma_block_code (ω : PontryaginDual J₁(S)) :
    ∃ code : ΓIndex(ω,(Set.univ : Set Xₛ)) → ℕ,
      (∀ i j, code i = code j ↔ i.val.1 = j.val.1) ∧
      ∀ k, Finite {j : ΓIndex(ω,(Set.univ : Set Xₛ)) // code j = k} := by
  classical
  let C := {c : Xₛ // onComponent(c,ω) ∧ (arch(c)).Nonempty}
  let center (j : ΓIndex(ω,(Set.univ : Set Xₛ))) : C :=
    ⟨j.val.1,j.property.1,Finset.card_pos.mp (j.property.2.2.1.trans_le j.property.2.2.2)⟩
  have : Countable (ΓIndex(ω,(Set.univ : Set Xₛ))) := sLocalGammaOrbitalQuotient_coeff_countable ω
  have : Countable C := Function.Injective.countable
    (f := fun c : C ↦ (⟨(c.val,1),c.property.1,Set.mem_univ _,one_pos,Finset.card_pos.mpr c.property.2⟩ : ΓIndex(ω,(Set.univ : Set Xₛ))))
    (fun i j h ↦ Subtype.ext (congrArg (fun j : ΓIndex(ω,(Set.univ : Set Xₛ)) ↦ j.val.1) h))
  let : Encodable C := Encodable.ofCountable C
  let code (j : ΓIndex(ω,(Set.univ : Set Xₛ))) := Encodable.encode (center j)
  have he (i j) : code i = code j ↔ i.val.1 = j.val.1 := by
    constructor
    · intro h
      exact congrArg Subtype.val (Encodable.encode_injective h)
    · intro h
      exact congrArg Encodable.encode (Subtype.ext h)
  refine ⟨code,he,fun k ↦ ?_⟩
  let f : {j : ΓIndex(ω,(Set.univ : Set Xₛ)) // code j = k} → Fin (Fintype.card (InfinitePlace F)+1) :=
    fun j ↦ ⟨j.val.val.2,Nat.lt_succ_of_le (j.val.property.2.2.2.trans (Finset.card_le_univ _))⟩
  apply Finite.of_injective f
  intro i j h
  apply Subtype.ext
  apply Subtype.ext
  apply Prod.ext
  · exact (he i.val j.val).mp (i.property.trans j.property.symm)
  · exact congrArg Fin.val h

private theorem gamma_positive_flow :
    ∃ ν : Multiplicative ℝ →* ℝ≥0ˣ,
      ∀ t : ℝ, ((ν (Multiplicative.ofAdd t)).val : ℝ) = Real.exp t := by
  let ν : Multiplicative ℝ →* ℝ≥0ˣ :=
    { toFun := fun t ↦ Units.mk0 (Real.exp t.toAdd).toNNReal (by positivity)
      map_one' := by apply Units.ext; apply NNReal.coe_injective; simp
      map_mul' := by
        intro t u
        apply Units.ext
        apply NNReal.coe_injective
        simp [Real.exp_add,max_eq_left (Real.exp_pos t.toAdd).le,
          max_eq_left (Real.exp_pos u.toAdd).le,
          max_eq_left (mul_nonneg (Real.exp_pos t.toAdd).le (Real.exp_pos u.toAdd).le)] }
  exact ⟨ν,fun t ↦ Real.coe_toNNReal _ (Real.exp_pos t).le⟩

private theorem gamma_character_exponent (τ : ℝ≥0ˣ →ₜ* J(S))
    (ν : Multiplicative ℝ →* ℝ≥0ˣ)
    (hν : ∀ t : ℝ, ((ν (Multiplicative.ofAdd t)).val : ℝ) = Real.exp t) (c : Xₛ) :
    ∃ s : ℂ,
      (∀ t : ℝ, c (τ (ν (Multiplicative.ofAdd t))) = Complex.exp (s*(t : ℂ))) ∧
      (let u : ℝ≥0ˣ := Units.mk0 2 two_ne_zero
       Real.log ‖c (τ u)‖ / Real.log 2 = s.re) := by
  obtain ⟨s,hs,_⟩ := existsUnique_complexPower (c.comp τ)
  refine ⟨s,fun t ↦ ?_,?_⟩
  · have h := hs (ν (Multiplicative.ofAdd t))
    change c (τ (ν (Multiplicative.ofAdd t))) =
      ((((ν (Multiplicative.ofAdd t)).val : ℝ) : ℂ)^s) at h
    rw [hν t] at h
    rw [h,Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'),
      ← Complex.ofReal_log (Real.exp_pos _).le,Real.log_exp]
    congr 1
    ring
  · intro u
    have h := congrArg norm (hs u)
    change ‖c (τ u)‖ = ‖(((u.val : ℝ) : ℂ)^s)‖ at h
    have hu : ((u.val : ℝ)) = 2 := by norm_num [u]
    rw [hu,Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num)] at h
    rw [h,Real.log_rpow (by norm_num)]
    exact mul_div_cancel_right₀ _ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'

private theorem gamma_action_laurent_class (ω : PontryaginDual J₁(S)) (x : Θ(S, ω))
    (c : Xₛ) (hc : onComponent(c, ω)) (k : ℕ) (hk : k ≤ sLocalRhoPoleOrder c)
    (g : J(S)) :
    sLocalThetaPrincipalPartCoeff ω c hc k (A(S, ω) g x) =
      c g * ∑ j ∈ Finset.range (sLocalRhoPoleOrder c-k+1),
        sLocalThetaPrincipalPartCoeff ω c hc (k+j) x *
          (Real.log (((m(S) g).val : ℝ)) : ℂ)^j / (j.factorial : ℂ) := by
  refine Quotient.inductionOn' g ?_
  intro u
  exact gamma_action_laurent ω x c hc k hk u

private theorem gamma_coefficient_decay (ω : PontryaginDual J₁(S))
    (τ : ℝ≥0ˣ →ₜ* J(S)) (hτ : RightInverse τ (m(S)))
    (ν : Multiplicative ℝ →* ℝ≥0ˣ)
    (hν : ∀ t : ℝ, ((ν (Multiplicative.ofAdd t)).val : ℝ) = Real.exp t)
    (ρ : J(S) →* (fullPV(ω) →L[ℂ] fullPV(ω)))
    (hρ : ∀ g x, (ρ g x).val = A(S, ω) g x.val)
    (c : Xₛ) (hc : onComponent(c, ω)) (k : ℕ) (hk : k ≤ sLocalRhoPoleOrder c)
    (a : ℝ) (ha : Real.log ‖c (τ (Units.mk0 2 two_ne_zero))‖ / Real.log 2 < a)
    (y : fullPV(ω)) :
    Tendsto (fun t : ℝ ↦ Real.exp (-a*t) *
      ‖sLocalThetaPrincipalPartCoeff ω c hc k (ρ (τ (ν (Multiplicative.ofAdd t))) y).val‖)
      atTop (𝓝 0) := by
  obtain ⟨s,hs,hw⟩ := gamma_character_exponent τ ν hν c
  let N := sLocalRhoPoleOrder c-k+1
  let b (j : ℕ) := sLocalThetaPrincipalPartCoeff ω c hc (k+j) y.val / (j.factorial : ℂ)
  have he (t : ℝ) :
      sLocalThetaPrincipalPartCoeff ω c hc k (ρ (τ (ν (Multiplicative.ofAdd t))) y).val =
        Complex.exp (s*(t : ℂ)) * ∑ j ∈ Finset.range N, b j * (t : ℂ)^j := by
    let g := τ (ν (Multiplicative.ofAdd t))
    have hlog : Real.log (((m(S) g).val : ℝ)) = t := by
      change Real.log (((m(S) (τ (ν (Multiplicative.ofAdd t)))).val : ℝ)) = t
      rw [hτ,hν,Real.log_exp]
    calc
      _ = sLocalThetaPrincipalPartCoeff ω c hc k (A(S, ω) g y.val) :=
        congrArg (sLocalThetaPrincipalPartCoeff ω c hc k) (hρ g y)
      _ = c g * ∑ j ∈ Finset.range N,
          sLocalThetaPrincipalPartCoeff ω c hc (k+j) y.val *
            (Real.log (((m(S) g).val : ℝ)) : ℂ)^j / (j.factorial : ℂ) :=
        gamma_action_laurent_class ω y.val c hc k hk g
      _ = _ := by
        apply congrArg₂ (fun u v : ℂ ↦ u*v) (hs t)
        apply Finset.sum_congr rfl
        intro j hj
        calc
          _ = sLocalThetaPrincipalPartCoeff ω c hc (k+j) y.val * (t : ℂ)^j / (j.factorial : ℂ) :=
            congrArg (fun w : ℂ ↦ sLocalThetaPrincipalPartCoeff ω c hc (k+j) y.val * w^j / (j.factorial : ℂ))
              (congrArg Complex.ofReal hlog)
          _ = b j * (t : ℂ)^j := by dsimp [b]; ring
  have hsa : s.re < a := by rw [← hw]; exact ha
  exact (exponential_polynomial_decay s a hsa N b).congr'
    (Eventually.of_forall fun t ↦ (congrArg (fun w : ℂ ↦ Real.exp (-a*t)*‖w‖) (he t)).symm)

private theorem gamma_finite_coeff_independent (ω : PontryaginDual J₁(S))
    (ι : Type*) [Finite ι] (j : ι → ΓIndex(ω,(Set.univ : Set Xₛ))) (hj : Injective j) :
    LinearIndependent ℂ (fun i ↦ ΓCoeff(ω,j i)) := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  choose N hN using fun i ↦ sLocalGammaFiltration_iInf_mem_cutoff ω (j i).val.1
    (j i).property.1 (Finset.card_pos.mp ((j i).property.2.2.1.trans_le (j i).property.2.2.2))
  let M : depths := Finset.univ.sup N
  have hM (i : ι) : (j i).val.1 ∈ sLocalGammaPoleCutoff (F := F) (S := S) ω M := by
    obtain ⟨hc,w,hw,hcard⟩ := hN i
    refine ⟨hc,w,hw,hcard.trans ?_⟩
    have hle : N i ≤ M := Finset.le_sup (Finset.mem_univ i)
    exact_mod_cast hle w
  let e (i : ι) : ΓIndex(ω,sLocalGammaPoleCutoff (F := F) (S := S) ω M) :=
    ⟨(j i).val,(j i).property.1,hM i,(j i).property.2.2⟩
  have he : Injective e := by
    intro i k h
    apply hj
    exact Subtype.ext (congrArg (fun a : ΓIndex(ω,sLocalGammaPoleCutoff (F := F) (S := S) ω M) ↦ a.val) h)
  exact (sLocalGammaFiltration_coeff_independent ω M).2.comp e he

open Classical in
private theorem gamma_prefix_biorthogonal (ω : PontryaginDual J₁(S))
    (code : ΓIndex(ω,(Set.univ : Set Xₛ)) → ℕ)
    (hf : ∀ n, Finite {j : ΓIndex(ω,(Set.univ : Set Xₛ)) // code j = n}) (k : ℕ) :
    ∃ v : {j : ΓIndex(ω,(Set.univ : Set Xₛ)) // code j = k} → fullPV(ω),
      (∀ i j, code j < k → ΓCoeff(ω,j) (v i) = 0) ∧
      ∀ i j, (i = j → ΓCoeff(ω,j.val) (v i) = 1) ∧ (i ≠ j → ΓCoeff(ω,j.val) (v i) = 0) := by
  classical
  let I := {j : ΓIndex(ω,(Set.univ : Set Xₛ)) // code j ≤ k}
  let B := {j : ΓIndex(ω,(Set.univ : Set Xₛ)) // code j = k}
  letI : Finite I := finite_code_prefix _ code hf k
  letI : Fintype I := Fintype.ofFinite I
  have hli := gamma_finite_coeff_independent ω I Subtype.val Subtype.val_injective
  have hs := finite_interpolation (fullPV(ω)) I (fun j ↦ ΓCoeff(ω,j.val)) hli
  choose v hv using fun i : B ↦ hs (fun j : I ↦ if j.val = i.val then 1 else 0)
  refine ⟨v,?_,?_⟩
  · intro i j hj
    have hne : j ≠ i.val := by
      intro h
      have hi := i.property
      rw [← h] at hi
      omega
    exact (congrFun (hv i) ⟨j,le_of_lt hj⟩).trans (if_neg hne)
  · intro i j
    have h := congrFun (hv i) (⟨j.val,le_of_eq j.property⟩ : I)
    constructor
    · intro hij
      exact h.trans (if_pos (congrArg Subtype.val hij).symm)
    · intro hij
      exact h.trans (if_neg (fun he ↦ hij (Subtype.ext he.symm)))

private theorem gamma_coeff_kernel_invariant (ω : PontryaginDual J₁(S))
    (ρ : J(S) →* (fullPV(ω) →L[ℂ] fullPV(ω)))
    (hρ : ∀ g x, (ρ g x).val = A(S, ω) g x.val)
    (U : Xₛ → Prop) (x : fullPV(ω))
    (hx : ∀ j : ΓIndex(ω,(Set.univ : Set Xₛ)), U j.val.1 → ΓCoeff(ω,j) x = 0)
    (g : J(S)) (j : ΓIndex(ω,(Set.univ : Set Xₛ))) (hj : U j.val.1) :
    ΓCoeff(ω,j) (ρ g x) = 0 := by
  have hk : j.val.2 ≤ sLocalRhoPoleOrder j.val.1 := by
    rw [sLocalRhoPoleOrder_eq_card_polePlaces]
    exact j.property.2.2.2.trans (Nat.le_add_right _ _)
  change sLocalThetaPrincipalPartCoeff ω j.val.1 j.property.1 j.val.2 (ρ g x).val = 0
  calc
    _ = sLocalThetaPrincipalPartCoeff ω j.val.1 j.property.1 j.val.2 (A(S, ω) g x.val) :=
      congrArg (sLocalThetaPrincipalPartCoeff ω j.val.1 j.property.1 j.val.2) (hρ g x)
    _ = j.val.1 g * ∑ r ∈ Finset.range (sLocalRhoPoleOrder j.val.1-j.val.2+1),
        sLocalThetaPrincipalPartCoeff ω j.val.1 j.property.1 (j.val.2+r) x.val *
          (Real.log (((m(S) g).val : ℝ)) : ℂ)^r / (r.factorial : ℂ) :=
      gamma_action_laurent_class ω x.val j.val.1 j.property.1 j.val.2 hk g
    _ = 0 := by
      have hz (r : ℕ) : sLocalThetaPrincipalPartCoeff ω j.val.1 j.property.1 (j.val.2+r) x.val = 0 := by
        by_cases hr : j.val.2+r ≤ (arch(j.val.1)).card
        · let j' : ΓIndex(ω,(Set.univ : Set Xₛ)) :=
            ⟨(j.val.1,j.val.2+r),j.property.1,Set.mem_univ _,by have := j.property.2.2.1; omega,hr⟩
          exact hx j' hj
        · exact gamma_high_coeff_zero ω x j.val.1 j.property.1 _ (Nat.lt_of_not_ge hr)
      rw [Finset.sum_eq_zero (fun r hr ↦ by rw [hz,zero_mul,zero_div]),mul_zero]

private theorem gamma_coded_kernel (ω : PontryaginDual J₁(S))
    (ρ : J(S) →* (fullPV(ω) →L[ℂ] fullPV(ω)))
    (hρ : ∀ g x, (ρ g x).val = A(S, ω) g x.val)
    (code : ΓIndex(ω,(Set.univ : Set Xₛ)) → ℕ)
    (he : ∀ i j, code i = code j ↔ i.val.1 = j.val.1)
    (p : ℕ → Prop) (g : J(S)) (x : fullPV(ω))
    (hx : ∀ j, p (code j) → ΓCoeff(ω,j) x = 0)
    (j : ΓIndex(ω,(Set.univ : Set Xₛ))) (hj : p (code j)) : ΓCoeff(ω,j) (ρ g x) = 0 := by
  apply gamma_coeff_kernel_invariant ω ρ hρ
    (fun c ↦ ∃ i, i.val.1 = c ∧ p (code i)) x ?_ g j ⟨j,rfl,hj⟩
  intro i ⟨l,hli,hl⟩
  have hcode := (he l i).mpr hli
  exact hx i (hcode ▸ hl)

private theorem gamma_unitary_interpolation (τ : ℝ≥0ˣ →ₜ* J(S)) (hτ : RightInverse τ (m(S)))
    (χ : PontryaginDual J(S)) (hχ : ∀ u, χ (τ u) = 1) :
    let ω := χ.comp (⟨(m(S)).ker.subtype, continuous_subtype_val⟩ : J₁(S) →ₜ* J(S))
    Surjective (fun (x : fullPV(ω)) (j : ΓIndex(ω,(Set.univ : Set Xₛ))) ↦ ΓCoeff(ω,j) x) := by
  classical
  intro ω
  obtain ⟨ν,hν⟩ := gamma_positive_flow
  obtain ⟨ρ,hρ⟩ := gamma_full_action ω
  obtain ⟨code,he,hf⟩ := gamma_block_code ω
  let g : Multiplicative ℝ →* J(S) := τ.toMonoidHom.comp ν
  let R (t : ℝ) := (ρ (g (Multiplicative.ofAdd (-t)))).toLinearMap
  have hV := gamma_prefix_biorthogonal ω code hf
  have hinv : ∀ t x, R t (R (-t) x) = x := by
    intro t x
    exact real_action_inverse _ (ρ.comp g) t x
  have hF := gamma_range_frechet F S ω
  apply surjective_of_translated_coefficients (fullPV(ω)) (ΓIndex(ω,(Set.univ : Set Xₛ))) hF
    (fun j ↦ ΓCoeff(ω,j)) code hf hV R hinv ?_ ?_ ?_
  · intro p t x hx j hj
    exact gamma_coded_kernel ω ρ hρ code he p (g (Multiplicative.ofAdd (-t))) x hx j hj
  · intro q hq
    apply gamma_action_bound χ (fun t ↦ g (Multiplicative.ofAdd (-t))) ?_ ?_ ρ hρ q hq
    · intro t
      change (((m(S) (τ (ν (Multiplicative.ofAdd (-t))))).val : ℝ)) = _
      rw [hτ,hν]
    · intro t
      exact hχ _
  · intro a
    let weight (j : ΓIndex(ω,(Set.univ : Set Xₛ))) :=
      Real.log ‖j.val.1 (τ (Units.mk0 2 two_ne_zero))‖ / Real.log 2
    have hbad : Set.Finite {j : ΓIndex(ω,(Set.univ : Set Xₛ)) | a ≤ weight j} :=
      gamma_finite_indices_above ω τ hτ a
    let K := hbad.toFinset.sup code + 1
    refine ⟨K,fun j hj y ↦ ?_⟩
    have hweight : weight j < a := by
      by_contra h
      have hmem : j ∈ hbad.toFinset := hbad.mem_toFinset.mpr (le_of_not_gt h)
      have hb : code j ≤ hbad.toFinset.sup code := Finset.le_sup hmem
      dsimp [K] at hj
      omega
    have hk : j.val.2 ≤ sLocalRhoPoleOrder j.val.1 := by
      rw [sLocalRhoPoleOrder_eq_card_polePlaces]
      exact j.property.2.2.2.trans (Nat.le_add_right _ _)
    have h := gamma_coefficient_decay ω τ hτ ν hν ρ hρ j.val.1 j.property.1 j.val.2 hk a hweight y
    change Tendsto (fun t : ℝ ↦ Real.exp (-a*t) *
      ‖sLocalThetaPrincipalPartCoeff ω j.val.1 j.property.1 j.val.2
        (ρ (τ (ν (Multiplicative.ofAdd (-(-t))))) y).val‖) atTop (𝓝 0)
    simpa only [neg_neg] using h

end GammaInterpolationHelpers

/-- Paper: Theorem 8.3.3.1(4), p. 459.
Every array of archimedean principal parts on the component is realized by one
class in the full finite principal-value range. -/
theorem sLocalGamma_all_coeff_surjective (ω : PontryaginDual J₁(S)) :
    Function.Surjective (fun (x : fullPV(ω)) (j : ΓIndex(ω, (Set.univ : Set Xₛ))) ↦
      ΓCoeff(ω, j) x) := by
  obtain ⟨τ,hτ⟩ := sIdeleQuotientNorm_exists_section F S
  obtain ⟨χ,⟨hω,hχ⟩,_⟩ := existsUnique_sLocalNormSectionCharacter τ hτ ω
  subst ω
  exact gamma_unitary_interpolation τ hτ χ hχ



/-- A surjective continuous linear map from a Fréchet space onto a countable product of
complex lines is open. -/
private theorem sLocalGammaOrbitalQuotient_coeff_isOpenMap {Q ι : Type*} [AddCommGroup Q]
    [Module ℂ Q] [TopologicalSpace Q] [IsTopologicalAddGroup Q] [ContinuousSMul ℂ Q]
    [Countable ι] (hQ : IsFrechetTVS Q) (L : Q →L[ℂ] (ι → ℂ))
    (hL : Function.Surjective L) : IsOpenMap L := by
  obtain ⟨_, _, hmet, hcomplete⟩ := hQ
  let : UniformSpace Q := IsTopologicalAddGroup.rightUniformSpace Q
  have : IsUniformAddGroup Q := isUniformAddGroup_of_addCommGroup
  have : CompleteSpace Q := hcomplete
  have := hmet
  refine isOpenMap_of_not_isMeagre_range L ?_
  rw [hL.range_eq]
  exact not_isMeagre_of_isOpen isOpen_univ Set.univ_nonempty

/-- The archimedean Laurent coefficients identify the archimedean polar quotient with the
product of complex lines indexed by centers and orders. -/
private theorem sLocalGammaOrbitalQuotient_coeff_equiv (ω : PontryaginDual J₁(S)) :
    ∃ Ψ : (fullPV(ω) ⧸ Γker(ω)) ≃L[ℂ] (ΓIndex(ω, (Set.univ : Set Xₛ)) → ℂ),
      ∀ (x : fullPV(ω)) (j : ΓIndex(ω, (Set.univ : Set Xₛ))),
        Ψ ((Γker(ω)).mkQ x) j = ΓCoeff(ω, j) x := by
  have := sLocalGammaOrbitalQuotient_coeff_countable ω
  let Φ : fullPV(ω) →L[ℂ] (ΓIndex(ω, (Set.univ : Set Xₛ)) → ℂ) :=
    ContinuousLinearMap.pi fun j ↦ ΓCoeff(ω, j)
  have hker : Γker(ω) ≤ LinearMap.ker Φ.toLinearMap := fun x hx ↦
    funext fun j ↦ (sLocalGammaOrbitalQuotient_coeff_ker ω x).mp hx j
  let L := (Γker(ω)).liftQ Φ.toLinearMap hker
  have hcont : Continuous L :=
    (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.mpr Φ.continuous
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot]
    refine Submodule.ker_liftQ_eq_bot _ _ _ fun x hx ↦ ?_
    exact (sLocalGammaOrbitalQuotient_coeff_ker ω x).mpr fun j ↦ congrFun hx j
  have hsurj : Function.Surjective L := fun v ↦ by
    obtain ⟨x, hx⟩ := sLocalGamma_all_coeff_surjective ω v
    exact ⟨(Γker(ω)).mkQ x, hx⟩
  let e := LinearEquiv.ofBijective L ⟨hinj, hsurj⟩
  have hopen : IsOpenMap L :=
    sLocalGammaOrbitalQuotient_coeff_isOpenMap (sLocalGammaOrbitalQuotient_frechet ω)
      ⟨L, hcont⟩ hsurj
  let h := e.toEquiv.toHomeomorphOfContinuousOpen hcont hopen
  exact ⟨{ e with continuous_toFun := hcont, continuous_invFun := h.symm.continuous },
    fun x j ↦ rfl⟩

/-- If a product of lines is identified with a quotient by coefficient functionals, each of
which already vanishes on one of a family of larger subspaces, then the maps to the quotients by
that family induce the topology of the quotient. -/
private theorem sLocalGammaOrbitalQuotient_projectiveTopology_inducing {E ι κ : Type*}
    {_ : AddCommGroup E} {_ : Module ℂ E} {_ : TopologicalSpace E}
    (P : Submodule ℂ E) (stage : κ → Submodule ℂ E) (hle : ∀ N, P ≤ stage N)
    (φ : ι → StrongDual ℂ E) (Ψ : E ⧸ P → ι → ℂ) (hΨi : IsInducing Ψ)
    (hΨ : ∀ (x : E) (j : ι), Ψ (P.mkQ x) j = φ j x)
    (hN : ∀ j, ∃ N, ∀ x ∈ stage N, φ j x = 0) :
    IsInducing (fun (x : E ⧸ P) (N : κ) ↦ P.mapQ (stage N) LinearMap.id (hle N) x) := by
  let ℓ (j : ι) : (E ⧸ stage (hN j).choose) →ₗ[ℂ] ℂ :=
    (stage (hN j).choose).liftQ (φ j).toLinearMap fun x hx ↦ (hN j).choose_spec x hx
  have hℓ (j : ι) : Continuous (ℓ j) :=
    (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.mpr (φ j).continuous
  let H : ((N : κ) → E ⧸ stage N) → (ι → ℂ) := fun y j ↦ ℓ j (y (hN j).choose)
  have hH : Continuous H := continuous_pi fun j ↦ (hℓ j).comp (continuous_apply _)
  have hF : Continuous (fun (x : E ⧸ P) (N : κ) ↦ P.mapQ (stage N) LinearMap.id (hle N) x) :=
    continuous_pi fun N ↦ (QuotientAddGroup.isQuotientMap_mk P.toAddSubgroup).continuous_iff.mpr
      (QuotientAddGroup.isQuotientMap_mk (stage N).toAddSubgroup).continuous
  have hcomp : H ∘ (fun (x : E ⧸ P) (N : κ) ↦ P.mapQ (stage N) LinearMap.id (hle N) x) =
      fun x ↦ Ψ x := by
    funext x j
    obtain ⟨x, rfl⟩ := P.mkQ_surjective x
    exact (hΨ x j).symm
  refine IsInducing.of_comp hF hH ?_
  rw [hcomp]
  exact hΨi

/-- Each archimedean Laurent coefficient vanishes on some stage of the filtration. -/
private theorem sLocalGammaOrbitalQuotient_projectiveTopology_cutoff (ω : PontryaginDual J₁(S))
    (j : ΓIndex(ω, (Set.univ : Set Xₛ))) : ∃ N : depths,
      ∀ x ∈ sLocalGammaFiltration (F := F) (S := S) ω N, ΓCoeff(ω, j) x = 0 := by
  obtain ⟨N, hN⟩ := sLocalGammaFiltration_iInf_mem_cutoff ω j.val.1 j.property.1
    (Finset.card_pos.mp (j.property.2.2.1.trans_le j.property.2.2.2))
  exact ⟨N, fun x hx ↦
    (Submodule.mem_iInf _).mp hx ⟨j.val, j.property.1, hN, j.property.2.2⟩⟩

/-- The statement of `sLocalGammaOrbitalQuotient_projectiveTopology` with its abbreviations
expanded. -/
private theorem sLocalGammaOrbitalQuotient_projectiveTopology_aux (ω : PontryaginDual J₁(S)) :
    ∃ qN : (N : depths) → (fullPV(ω) ⧸ Γker(ω)) →ₗ[ℂ]
        (fullPV(ω) ⧸ sLocalGammaFiltration (F := F) (S := S) ω N),
      (∀ N (x : fullPV(ω)), qN N ((Γker(ω)).mkQ x) = (sLocalGammaFiltration ω N).mkQ x) ∧
      IsInducing (fun (x : fullPV(ω) ⧸ Γker(ω)) (N : depths) ↦ qN N x) := by
  have hle (N : depths) : Γker(ω) ≤ sLocalGammaFiltration (F := F) (S := S) ω N := by
    rw [← sLocalGammaFiltration_iInf]
    exact iInf_le _ N
  have h := sLocalGammaOrbitalQuotient_coeff_equiv ω
  have k := sLocalGammaOrbitalQuotient_projectiveTopology_inducing (Γker(ω))
      (sLocalGammaFiltration (F := F) (S := S) ω) hle (fun j ↦ ΓCoeff(ω, j)) h.choose
      h.choose.toHomeomorph.isInducing (fun x j ↦ by
        have := h.choose_spec x j
        rw [this])
      (fun j ↦ by
        obtain ⟨N, hN⟩ := sLocalGammaOrbitalQuotient_projectiveTopology_cutoff ω j
        refine ⟨N, fun x hx ↦ ?_⟩
        have := hN x hx
        rw [this])
  exact ⟨fun N ↦ (Γker(ω)).mapQ (sLocalGammaFiltration (F := F) (S := S) ω N) LinearMap.id (hle N),
    fun N x ↦ rfl, k⟩

/-- Paper: Theorem 8.3.3.1(4), p. 459.
The quotient topology is induced by the family of canonical finite-cutoff quotient maps. -/
theorem sLocalGammaOrbitalQuotient_projectiveTopology (ω : PontryaginDual J₁(S)) :
    let E := ↥(fullPV(ω))
    let P := Γker(ω)
    let stage := sLocalGammaFiltration (F := F) (S := S) ω
    ∃ qN : (N : depths) → (E ⧸ P) →ₗ[ℂ] (E ⧸ stage N),
      (∀ N (x : E), qN N (P.mkQ x) = (stage N).mkQ x) ∧
      IsInducing (fun (x : E ⧸ P) (N : depths) ↦ qN N x) := by
  exact sLocalGammaOrbitalQuotient_projectiveTopology_aux ω

/-- Paper: Theorem 8.3.3.1(4), p. 459. The negative Laurent coefficients identify the
archimedean quotient with the product of complex lines indexed by centers and orders. -/
theorem sLocalGammaOrbitalQuotient_product (ω : PontryaginDual J₁(S)) :
    ∃ Ψ : SLocalGammaOrbitalQuotient ω ≃L[ℂ] (ΓIndex(ω, (Set.univ : Set Xₛ)) → ℂ),
      ∀ (x : fullPV(ω)) (j : ΓIndex(ω, (Set.univ : Set Xₛ))),
        Ψ ((Γker(ω)).mkQ x) j = ΓCoeff(ω, j) x :=
  sLocalGammaOrbitalQuotient_coeff_equiv ω

open scoped PowerSeries.WithPiTopology in
/-- The factorial-normalized Dirac derivative differs from Taylor coefficient
evaluation by a sign. Compensate that sign in the product coordinates so that
each polynomial monomial represents the corresponding coordinate projection. -/
private theorem sLocalGamma_product_dual_coordinates {E ι : Type*} [AddCommGroup E]
    [Module ℂ E] [TopologicalSpace E] (Ψ : E ≃L[ℂ] (ι → ℂ)) (σ : ℕ ≃ ι) :
    ∃ e : FinestLocallyConvex (ι →₀ ℂ) ≃L[ℂ] StrongDual ℂ E,
      ∀ (j : ι) (x : E), e (Finsupp.single j 1) x = Ψ x j := by
  classical
  have hsquare (n : ℕ) (a : ℂ) : (-1 : ℂ)^n * ((-1)^n * a) = a := by
    rw [← mul_assoc, ← mul_pow]
    simp
  let sign : (ℕ → ℂ) ≃L[ℂ] (ℕ → ℂ) :=
    { toFun x n := (-1 : ℂ)^n * x n
      invFun x n := (-1 : ℂ)^n * x n
      left_inv x := funext fun n ↦ hsquare n (x n)
      right_inv x := funext fun n ↦ hsquare n (x n)
      map_add' x y := funext fun n ↦ mul_add _ _ _
      map_smul' a x := funext fun n ↦ mul_left_comm _ _ _
      continuous_toFun := continuous_pi fun n ↦ continuous_const.mul (continuous_apply n)
      continuous_invFun := continuous_pi fun n ↦ continuous_const.mul (continuous_apply n) }
  obtain ⟨t, ht⟩ := realSchwartzTaylor_equiv
  obtain ⟨d, hd, _⟩ := realDiracDerivatives_polynomialEquiv
  let idx := (Finsupp.uniqueLinearEquiv ℕ ℕ ()).symm.toEquiv
  let ser := (ContinuousLinearEquiv.piCongrLeft ℂ (fun _ : ℕ ↦ ℂ) idx.symm).symm
  let q : E ≃L[ℂ] (ℕ → ℂ) := Ψ.trans (ContinuousLinearEquiv.piCongrLeft ℂ (fun _ : ι ↦ ℂ) σ).symm
  let z : E ≃L[ℂ] _ := (((q.trans sign).trans ser).trans t.symm)
  let v := d.trans (z.symm.arrowCongr (ContinuousLinearEquiv.refl ℂ ℂ))
  let l : FinestLocallyConvex (ι →₀ ℂ) ≃ₗ[ℂ] FinestLocallyConvex (Polynomial ℂ) :=
    (Finsupp.domLCongr σ.symm).trans (AddMonoidAlgebra.coeffLinearEquiv ℂ).symm
  let := finestLocallyConvex_t2 (Polynomial ℂ)
  let := finestLocallyConvex_t2 (ι →₀ ℂ)
  let L : FinestLocallyConvex (ι →₀ ℂ) ≃L[ℂ] FinestLocallyConvex (Polynomial ℂ) :=
    ⟨l, continuous_of_finestLocallyConvex _ l.toLinearMap,
      continuous_of_finestLocallyConvex _ l.symm.toLinearMap⟩
  refine ⟨L.trans v, fun j x ↦ ?_⟩
  let n := σ.symm j
  have hs : L (Finsupp.single j 1) = Polynomial.monomial n 1 := by
    change (AddMonoidAlgebra.coeffLinearEquiv ℂ).symm ((Finsupp.domLCongr σ.symm)
      (Finsupp.single j (1 : ℂ))) = _
    rw [Finsupp.domLCongr_single]
    rfl
  change d (L (Finsupp.single j 1)) (z x) = Ψ x j
  obtain ⟨f, hf⟩ := realSchwartzFlatAtOrigin.mkQ_surjective (z x)
  have hder : ⇑((SchwartzMap.derivCLM ℂ ℂ ^ n) f) = iteratedDeriv n f := by
    generalize n = k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', iteratedDeriv_succ]
      change deriv (⇑((SchwartzMap.derivCLM ℂ ℂ ^ k) f)) = _
      rw [ih]
  have hdirac : realDiracDerivative n f = (-1 : ℂ)^n * iteratedDeriv n f 0 :=
    congrArg ((-1 : ℂ)^n * ·) (congrFun hder 0)
  rw [hs, ← hf, hd, hdirac, mul_div_assoc, ← ht, hf]
  have htZ : t (z x) = ser (sign (q x)) := t.apply_symm_apply _
  rw [htZ]
  have hcoeff : PowerSeries.coeff n (ser (sign (q x))) = (-1 : ℂ)^n * Ψ x (σ n) := by
    change sign (q x) (idx.symm (Finsupp.single () n)) = _
    have hi : idx.symm (Finsupp.single () n) = n := Finsupp.single_eq_same
    rw [hi]
    change (-1 : ℂ)^n * Ψ x (σ.symm.symm n) = _
    rfl
  rw [hcoeff, ← mul_assoc, ← mul_pow]
  simp [n]

/-- Paper: Theorem 8.3.3.1(4), p. 459. The strong dual is the finest locally convex
direct sum on center–order pairs. Its unit vectors act by the indicated Laurent coefficients. -/
theorem sLocalGammaOrbitalQuotient_dual_directSum (ω : PontryaginDual J₁(S)) :
    let I := ΓIndex(ω, (Set.univ : Set Xₛ))
    ∃ e : FinestLocallyConvex (I →₀ ℂ) ≃L[ℂ] StrongDual ℂ (fullPV(ω) ⧸ Γker(ω)),
      ∀ (j : I) (x : fullPV(ω)),
        e (Finsupp.single j 1) ((Γker(ω)).mkQ x) = ΓCoeff(ω, j) x := by
  intro I
  have hcount : Countable I := sLocalGammaOrbitalQuotient_coeff_countable ω
  have hinf : Infinite I := sLocalGammaOrbitalQuotient_coeff_infinite ω
  let σ : ℕ ≃ I := Classical.choice nonempty_equiv_of_countable
  let h := sLocalGammaOrbitalQuotient_product ω
  let Ψ := h.choose
  let d := sLocalGamma_product_dual_coordinates Ψ σ
  refine ⟨d.choose, fun j x ↦ ?_⟩
  exact (d.choose_spec j ((Γker(ω)).mkQ x)).trans (h.choose_spec x j)

/-- Paper: Theorem 8.3.3.1(4), p. 459. Pullback identifies the quotient strong dual
with the annihilator in the subspace topology from the ambient strong dual. -/
theorem sLocalGammaOrbitalQuotient_dual_annihilator (ω : PontryaginDual J₁(S)) :
    let P := Γker(ω)
    let pull := fun ℓ : StrongDual ℂ (fullPV(ω) ⧸ P) ↦ ℓ.comp P.mkQL
    IsEmbedding pull ∧ Set.range pull = {ℓ : StrongDual ℂ (fullPV(ω)) | ∀ x ∈ P, ℓ x = 0} := by
  intro P pull
  have hF := gamma_range_frechet F S ω
  let : TopologicalSpace.MetrizableSpace (fullPV(ω)) := hF.choose_spec.2.1
  let : PolynormableSpace ℂ (fullPV(ω)) := hF.choose_spec.1
  have hP : IsClosed (P : Set (fullPV(ω))) :=
    (sLocalThetaPoleBound_isClosed (F := F) (S := S) ω (fun _ ↦ 0)).preimage continuous_subtype_val
  exact ⟨quotientDual_strongEmbedding_of_nuclear.{_, 0} P hP
    (isNuclearTVS_submodule (sLocalHomogeneousThetaSpace_nuclear ω) (fullPV(ω))) hF,
    quotientDual_strongRange P hP⟩

/-- Paper: Theorem 8.3.3.1(5), pp. 459–461.
The set of archimedean centers with their admissible Laurent orders admits an enumeration. -/
theorem sLocalGammaIndex_enumerable (ω : PontryaginDual J₁(S)) :
    Nonempty (ℕ ≃ ΓIndex(ω, (Set.univ : Set Xₛ))) := by
  have := sLocalGammaOrbitalQuotient_coeff_countable ω
  have := sLocalGammaOrbitalQuotient_coeff_infinite ω
  let := Encodable.ofCountable (ΓIndex(ω, (Set.univ : Set Xₛ)))
  let := Denumerable.ofEncodableOfInfinite (ΓIndex(ω, (Set.univ : Set Xₛ)))
  exact ⟨(Denumerable.eqv _).symm⟩

/-- A continuous linear functional on a product of complex lines vanishes on every vector
whose coordinates vanish on some finite set of indices. -/
private theorem sLocalGammaOrbitalQuotient_dual_basis_finite {ι : Type*}
    (L : (ι → ℂ) →L[ℂ] ℂ) : ∃ T : Finset ι, ∀ y : ι → ℂ, (∀ i ∈ T, y i = 0) → L y = 0 := by
  have hU : L ⁻¹' Metric.ball 0 1 ∈ 𝓝 (0 : ι → ℂ) :=
    L.continuous.continuousAt.preimage_mem_nhds (by
      rw [map_zero]
      exact Metric.ball_mem_nhds 0 one_pos)
  rw [nhds_pi, Filter.mem_pi'] at hU
  obtain ⟨T, t, ht, hsub⟩ := hU
  refine ⟨T, fun y hy ↦ ?_⟩
  by_contra hne
  have h2 : L ((2 / L y) • y) = 2 := by
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hne]
  have hmem : (2 / L y) • y ∈ Set.pi (↑T) t := fun i hi ↦ by
    rw [Pi.smul_apply, hy i hi, smul_zero]
    exact mem_of_mem_nhds (ht i)
  have h1 := hsub hmem
  rw [Set.mem_preimage, h2, Metric.mem_ball, dist_zero_right] at h1
  norm_num at h1

/-- On a space identified with a product of complex lines indexed by an enumerated set, the
coordinate functionals form a Schauder basis of the strong dual, with evaluation at the
dual vectors as coefficient functionals. -/
private theorem sLocalGammaOrbitalQuotient_dual_basis_pi {Q ι : Type*} [AddCommGroup Q]
    [Module ℂ Q] [TopologicalSpace Q] [IsTopologicalAddGroup Q] [ContinuousSMul ℂ Q]
    [DecidableEq ι] (Ψ : Q ≃L[ℂ] (ι → ℂ)) (σ : ℕ ≃ ι) :
    IsSchauderBasis
      (fun n ↦ (ContinuousLinearMap.proj (σ n) : (ι → ℂ) →L[ℂ] ℂ).comp (Ψ : Q →L[ℂ] (ι → ℂ)))
      (fun n ↦ ContinuousLinearMap.applyₗ ℂ (RingHom.id ℂ) (Ψ.symm (Pi.single (σ n) 1))) := by
  refine ⟨fun m n ↦ ?_, fun ℓ ↦ ?_⟩
  · change Ψ (Ψ.symm (Pi.single (σ m) 1)) (σ n) = if m = n then 1 else 0
    rw [Ψ.apply_symm_apply, Pi.single_apply]
    by_cases hmn : m = n
    · subst hmn
      simp
    · have hne : σ n ≠ σ m := fun e ↦ hmn (σ.injective e).symm
      simp [hmn, hne]
  · obtain ⟨T, hT⟩ := sLocalGammaOrbitalQuotient_dual_basis_finite
      (ℓ.comp (Ψ.symm : (ι → ℂ) →L[ℂ] Q))
    have hzero (m : ℕ) (hm : σ m ∉ T) : ℓ (Ψ.symm (Pi.single (σ m) 1)) = 0 :=
      hT _ fun i hi ↦ by
        simp [show i ≠ σ m from fun e ↦ hm (e ▸ hi)]
    have hrep : ℓ = ∑ i ∈ T, ℓ (Ψ.symm (Pi.single i 1)) •
        (ContinuousLinearMap.proj i : (ι → ℂ) →L[ℂ] ℂ).comp (Ψ : Q →L[ℂ] (ι → ℂ)) := by
      ext q
      have hy := hT (Ψ q - ∑ i ∈ T, Ψ q i • Pi.single i (1 : ℂ)) fun i hi ↦ by
        simp [Finset.sum_apply, Pi.single_apply, hi]
      simp only [ContinuousLinearMap.comp_apply, map_sub, map_sum, map_smul,
        ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply,
        sub_eq_zero] at hy
      rw [hy]
      simp [mul_comm]
    let K := (T.image σ.symm).sup id + 1
    unfold HasSum
    rw [SummationFilter.conditional_filter_eq_map_range, Filter.tendsto_map'_iff]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop K] with k hk
    have hsub : T.map σ.symm.toEmbedding ⊆ Finset.range k := by
      intro m hm
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hm
      have hle : σ.symm i ≤ (T.image σ.symm).sup id :=
        Finset.le_sup (f := id) (Finset.mem_image_of_mem _ hi)
      change σ.symm i ∈ Finset.range k
      exact Finset.mem_range.mpr (by omega)
    symm
    change ∑ m ∈ Finset.range k, ℓ (Ψ.symm (Pi.single (σ m) 1)) •
        (ContinuousLinearMap.proj (σ m) : (ι → ℂ) →L[ℂ] ℂ).comp (Ψ : Q →L[ℂ] (ι → ℂ)) = ℓ
    rw [← Finset.sum_subset hsub fun m _ hm ↦ ?_, Finset.sum_map]
    · conv_rhs => rw [hrep]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp
    · have hσ : σ m ∉ T := fun h ↦ hm (Finset.mem_map.mpr ⟨σ m, h, by simp⟩)
      rw [hzero m hσ, zero_smul]

/-- On a quotient identified with a product of complex lines through coefficient
functionals, the descended coefficients in any enumeration form a Schauder basis of the
strong dual. -/
private theorem sLocalGammaOrbitalQuotient_dual_basis_quot {E ι : Type*} {_ : AddCommGroup E}
    {_ : Module ℂ E} {_ : TopologicalSpace E} (P : Submodule ℂ E)
    [IsTopologicalAddGroup (E ⧸ P)] [ContinuousSMul ℂ (E ⧸ P)] [DecidableEq ι]
    (φ : ι → StrongDual ℂ E) (Ψ : (E ⧸ P) ≃L[ℂ] (ι → ℂ))
    (hΨ : ∀ (x : E) (j : ι), Ψ (P.mkQ x) j = φ j x) (σ : ℕ ≃ ι) :
    ∃ (a : ℕ → StrongDual ℂ (E ⧸ P)) (d : ℕ → StrongDual ℂ (StrongDual ℂ (E ⧸ P))),
      (∀ n (x : E), a n (P.mkQ x) = φ (σ n) x) ∧ IsSchauderBasis a d :=
  ⟨_, _, fun n x ↦ hΨ x (σ n), sLocalGammaOrbitalQuotient_dual_basis_pi Ψ σ⟩

/-- The statement of `sLocalGammaOrbitalQuotient_dual_basis` with its abbreviations
expanded. -/
private theorem sLocalGammaOrbitalQuotient_dual_basis_aux (ω : PontryaginDual J₁(S))
    (σ : ℕ ≃ ΓIndex(ω, (Set.univ : Set Xₛ))) :
    ∃ (a : ℕ → StrongDual ℂ (fullPV(ω) ⧸ Γker(ω)))
      (d : ℕ → StrongDual ℂ (StrongDual ℂ (fullPV(ω) ⧸ Γker(ω)))),
      (∀ n (x : fullPV(ω)), a n ((Γker(ω)).mkQ x) = ΓCoeff(ω, (σ n)) x) ∧
      IsSchauderBasis a d := by
  classical
  have h := sLocalGammaOrbitalQuotient_coeff_equiv ω
  exact sLocalGammaOrbitalQuotient_dual_basis_quot (ι := ΓIndex(ω, (Set.univ : Set Xₛ)))
    (Γker(ω)) (fun j ↦ ΓCoeff(ω, j)) h.choose (fun x j ↦ by
      have := h.choose_spec x j
      rw [this]) σ

/-- Paper: Theorem 8.3.3.1(5), p. 459.
In every enumeration, the archimedean Laurent coefficients descend to a
Schauder basis of the strong dual of the archimedean polar quotient. -/
theorem sLocalGammaOrbitalQuotient_dual_basis (ω : PontryaginDual J₁(S))
    (σ : ℕ ≃ ΓIndex(ω, (Set.univ : Set Xₛ))) :
    let E := ↥(fullPV(ω))
    let P := Γker(ω)
    ∃ (a : ℕ → StrongDual ℂ (E ⧸ P)) (d : ℕ → StrongDual ℂ (StrongDual ℂ (E ⧸ P))),
      (∀ n (x : E), a n (P.mkQ x) = ΓCoeff(ω, (σ n)) x) ∧
      IsSchauderBasis a d := by
  exact sLocalGammaOrbitalQuotient_dual_basis_aux ω σ

/-- Under a product parametrization, the ordered coordinate expansion converges
because each coordinate has just one nonzero summand. -/
private theorem sLocalGamma_product_basis {E ι : Type*} [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] [DecidableEq ι] (e : E ≃L[ℂ] (ι → ℂ)) (σ : ℕ ≃ ι) :
    IsSchauderBasis (fun n ↦ e.symm (Pi.single (σ n) 1))
      (fun n ↦ (ContinuousLinearMap.proj (σ n)).comp e.toContinuousLinearMap) := by
  constructor
  · intro m n
    change e (e.symm (Pi.single (σ n) 1)) (σ m) = _
    simp [Pi.single_apply]
  · intro x
    have hs : HasSum (fun n ↦ e x (σ n) • Pi.single (σ n) (1 : ℂ))
        (e x) (SummationFilter.conditional ℕ) := by
      apply Pi.hasSum.mpr
      intro i
      obtain ⟨m, rfl⟩ := σ.surjective i
      have h := hasSum_single (L := SummationFilter.conditional ℕ) m
        (f := fun n ↦ (e x (σ n) • Pi.single (σ n) (1 : ℂ)) (σ m))
        (fun n hn ↦ by simp [Pi.single_apply, Ne.symm hn])
      simpa using h
    change HasSum (fun n ↦ e x (σ n) • e.symm (Pi.single (σ n) 1)) x (SummationFilter.conditional ℕ)
    simpa only [map_smul, ContinuousLinearEquiv.coe_coe, e.symm_apply_apply] using
      hs.mapL e.symm.toContinuousLinearMap

/-- Paper: Theorem 8.3.3.1(5), p. 459. In every enumeration the vectors biorthogonal
to the Laurent coefficients form an absolute Schauder basis of the quotient. -/
theorem sLocalGammaOrbitalQuotient_absolute_basis (ω : PontryaginDual J₁(S))
    (σ : ℕ ≃ ΓIndex(ω, (Set.univ : Set Xₛ))) :
    let Q := fullPV(ω) ⧸ Γker(ω)
    ∃ (u : ℕ → Q) (a : ℕ → StrongDual ℂ Q),
      (∀ n (x : fullPV(ω)), a n ((Γker(ω)).mkQ x) = ΓCoeff(ω, (σ n)) x) ∧
      IsSchauderBasis u a ∧ SchauderBasis.IsAbsolute u a := by
  classical
  intro Q
  obtain ⟨e, he⟩ := sLocalGammaOrbitalQuotient_product ω
  let u (n : ℕ) : Q := e.symm (Pi.single (σ n) 1)
  let a (n : ℕ) : StrongDual ℂ Q := (ContinuousLinearMap.proj (σ n)).comp e.toContinuousLinearMap
  have hb : IsSchauderBasis u a := sLocalGamma_product_basis e σ
  exact ⟨u, a, fun n x ↦ he x (σ n), hb, SchauderBasis.isAbsolute_of_nuclear_frechet.{_, 0}
    (sLocalGammaOrbitalQuotient_nuclear ω) (sLocalGammaOrbitalQuotient_frechet ω) hb⟩

end ArchimedeanPoles

end RiemannMasullo
