module

public import RiemannMasullo.Ch12_TraceGeometric.Sec4
public import RiemannMasullo.Ch06_LocalGlobal.Sec1_OutsideUnitPeriods
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-!
# Finite angular decomposition in degree one

The homogeneity reduction at the start of p. 515 can be made with finitely many
characters over a number field of degree one, even when the norm-one group is infinite.
A Bruhat period subgroup meets the norm-one group in an open subgroup. Finite Fourier
inversion on the resulting quotient splits the original test together with its lift.
-/

open Function Set Filter Topology
open scoped BigOperators

public noncomputable section

namespace RiemannMasullo

section FiniteFourier

variable {Q : Type*} [CommGroup Q] [Fintype Q]
  {E : Type*} [AddCommGroup E] [Module ℂ E]

/-- The finite Fourier projection, with the normalization for inverse angular type. -/
private def angularComponent (T : Q → E) (χ : AddChar (Additive Q) ℂ) : E :=
  (Fintype.card Q : ℂ)⁻¹ • ∑ q, χ (Additive.ofMul q) • T q

/-- Finite Fourier inversion recovers the untranslated vector. -/
private theorem sum_angularComponent (T : Q → E) :
    ∑ χ, angularComponent T χ = T 1 := by
  classical
  simp only [angularComponent, ← Finset.smul_sum]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, AddChar.sum_apply_eq_ite]
  simp [ofMul_eq_zero, Fintype.card_ne_zero]

/-- Inflating a character of the finite angular quotient gives a continuous
angular character, with the same complex values. -/
private def inflateAngular {K : Type*} [CommGroup K] [TopologicalSpace K]
    [TopologicalSpace Q] [DiscreteTopology Q] (q : K →ₜ* Q)
    (χ : AddChar (Additive Q) ℂ) : PontryaginDual K :=
  (⟨(AddChar.circleEquivComplex.symm χ).toMonoidHom, continuous_of_discreteTopology⟩ :
    Q →ₜ* Circle).comp q

/-- The finite quotient characters stay distinct when pulled back along a surjection. -/
private theorem inflateAngular_injective {K : Type*} [CommGroup K] [TopologicalSpace K]
    [TopologicalSpace Q] [DiscreteTopology Q] (q : K →ₜ* Q) (hq : Surjective q) :
    Injective (inflateAngular q) := by
  intro χ ψ he
  ext a
  obtain ⟨k, hk⟩ := hq a.toMul
  change χ (Additive.ofMul a.toMul) = ψ (Additive.ofMul a.toMul)
  rw [← hk]
  exact congrArg (fun e : PontryaginDual K ↦ (e k : ℂ)) he

/-- Finite Fourier projection commutes with every linear map. -/
private theorem map_angularComponent {V : Type*} [AddCommGroup V] [Module ℂ V]
    (L : E →ₗ[ℂ] V) (T : Q → E) (χ : AddChar (Additive Q) ℂ) :
    L (angularComponent T χ) = angularComponent (fun q ↦ L (T q)) χ := by
  simp [angularComponent]

/-- Translating the index of a Fourier average multiplies it by the inverse character. -/
private theorem angularComponent_mul (f : Q → ℂ) (b : Q) (χ : AddChar (Additive Q) ℂ) :
    angularComponent (fun a ↦ f (a * b)) χ =
      (χ (Additive.ofMul b))⁻¹ * angularComponent f χ := by
  let c : Q →* ℂ := χ.toMonoidHom
  have hc : c b ≠ 0 := isUnit_iff_ne_zero.mp ((Group.isUnit b).map c)
  change (Fintype.card Q : ℂ)⁻¹ * ∑ a, c a * f (a * b) =
    (c b)⁻¹ * ((Fintype.card Q : ℂ)⁻¹ * ∑ a, c a * f a)
  have he := Equiv.sum_comp (Equiv.mulRight b) (fun a ↦ c a * f a)
  change (∑ a, c (a * b) * f (a * b)) = ∑ a, c a * f a at he
  rw [← he, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [map_mul]
  field_simp

/-- The finite Fourier sums can be taken termwise in a convergent orbital sum. -/
private theorem hasSum_angularComponent {ι : Type*} (F : ι → Q → ℂ) (v : Q → ℂ)
    (hv : ∀ q, HasSum (fun i ↦ F i q) (v q)) (χ : AddChar (Additive Q) ℂ) :
    HasSum (fun i ↦ angularComponent (F i) χ) (angularComponent v χ) :=
  (hasSum_sum (s := Finset.univ) fun q _ ↦ (hv q).mul_left (χ (Additive.ofMul q))).mul_left _

/-- Coset representatives chosen with the identity as the representative of its coset. -/
private theorem exists_normalized_section {A B : Type*} [Group A] [Group B]
    (q : A →* B) (hq : Surjective q) : ∃ s : B → A, RightInverse s q ∧ s 1 = 1 := by
  classical
  let s (b : B) : A := if b = 1 then 1 else (hq b).choose
  refine ⟨s, fun b ↦ ?_, by simp [s]⟩
  by_cases hb : b = 1
  · simp [s, hb]
  · simp [s, hb, (hq b).choose_spec]

end FiniteFourier


section TestComponents

variable {Q : Type*} [CommGroup Q] [Fintype Q]
  {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G]

/-- Pulling a compact Bruhat test back by left multiplication preserves the test space. -/
private theorem bruhatCompactSupport_translate_mem (g : G) (f : BruhatCompactSupport G) :
    (fun x ↦ f.val (g * x)) ∈ bruhatCompactSupportSubmodule G := by
  let ψ : SchwartzBruhat G := ⟨f.val, f.mem_schwartz⟩
  have hs := schwartzBruhat_isBruhatSmooth (schwartzBruhatTranslate g⁻¹ ψ)
  refine ⟨(mem_bruhatSmoothSubmodule_iff _).mpr ?_,
    (show HasCompactSupport f.val from f.property.2).comp_homeomorph (Homeomorph.mulLeft g)⟩
  simpa only [schwartzBruhatTranslate, inv_inv] using hs

private def testComponent (g : Q → G) (f : BruhatCompactSupport G)
    (χ : AddChar (Additive Q) ℂ) : BruhatCompactSupport G :=
  angularComponent (fun q ↦ (⟨fun x ↦ f.val (g q * x),
    bruhatCompactSupport_translate_mem (g q) f⟩ : BruhatCompactSupport G)) χ

private theorem testComponent_apply (g : Q → G) (f : BruhatCompactSupport G)
    (χ : AddChar (Additive Q) ℂ) (x : G) :
    (testComponent g f χ).val x = angularComponent (fun q ↦ f.val (g q * x)) χ :=
  let ev : BruhatCompactSupport G →ₗ[ℂ] ℂ :=
    { toFun := fun v ↦ v.val x, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  map_angularComponent ev _ χ

private theorem sum_testComponent {g : Q → G} (hg : g 1 = 1) (f : BruhatCompactSupport G) :
    ∑ χ, testComponent g f χ = f := by
  let T (q : Q) : BruhatCompactSupport G := ⟨_, bruhatCompactSupport_translate_mem (g q) f⟩
  apply (sum_angularComponent T).trans
  apply Subtype.ext
  funext x
  change f.val (g 1 * x) = f.val x
  rw [hg, one_mul]

variable (K : Subgroup G) (D : Subgroup K)
  [Fintype (K ⧸ D)] [DiscreteTopology (K ⧸ D)]

/-- A period subgroup lets us replace the translate of a coset representative
by the representative of the translated coset in the Fourier average. -/
private theorem testComponent_angular (s : (K ⧸ D) → K)
    (hs : RightInverse s (QuotientGroup.mk' D))
    (f : BruhatCompactSupport G) (hD : ∀ d ∈ D, ∀ x, f.val (d.val * x) = f.val x)
    (χ : AddChar (Additive (K ⧸ D)) ℂ) (x : G) (k : K) :
    (testComponent (fun z ↦ (s z).val) f χ).val (x * k.val) =
      (χ (Additive.ofMul (QuotientGroup.mk' D k)))⁻¹ *
        (testComponent (fun z ↦ (s z).val) f χ).val x := by
  let q := QuotientGroup.mk' D
  let t (a : K ⧸ D) := f.val ((s a).val * x)
  have he (a : K ⧸ D) : f.val ((s a).val * (x * k.val)) = t (a * q k) := by
    let d := s a * k / s (a * q k)
    have hd : d ∈ D := (QuotientGroup.eq_iff_div_mem).mp (show q (s a * k) = q (s (a * q k))
      by rw [map_mul, hs, hs])
    change _ = f.val ((s (a * q k)).val * x)
    rw [← hD d hd ((s (a * q k)).val * x)]
    apply congrArg f.val
    change (s a).val * (x * k.val) =
      (((s a).val * k.val) / (s (a * q k)).val) * ((s (a * q k)).val * x)
    rw [← mul_assoc (_ / _), div_mul_cancel]
    ac_rfl
  rw [testComponent_apply, testComponent_apply]
  simpa only [he, t] using angularComponent_mul t (q k) χ

end TestComponents

section SLocal

set_option quotPrecheck false
set_option maxSynthPendingDepth 8

open IsDedekindDomain NumberField MeasureTheory
open scoped NNReal NumberField.AdeleRing

universe u

variable {F : Type u} [Field F] [NumberField F]
  {S : Finset (HeightOneSpectrum (𝓞 F))}

local notation "I" => (SAdeleRing F S)ˣ
local notation "J" => SIdeleQuotient F S
local notation "K" => (sIdeleQuotientNorm F S).ker
local notation "H" => sProjectedDiagonal F S
local notation "C𝔽" => IdeleClassGroup (𝓞 F) F
local notation "atS" => ((QuotientGroup.mk' _).comp (sIdeleInsertion F S) : I →* C𝔽)

attribute [local instance] instIdeleClassT2Sec1 instIdeleClassLocallyCompactSec1
  instSIdeleLocallyCompactSec1 instSIdeleQuotientT2Sec1 instSIdeleQuotientLocallyCompactSec1

local instance instSIdeleT2FiniteAngular : T2Space I := (sIdeleGroup_description F S).2.1

local notation "V" => HeightOneSpectrum (𝓞 F)

/-- Paper: Theorem 12.4.1.1, p. 515. In degree one a global test, its S-local
restriction and any chosen lift split simultaneously into finitely many terms.
Each local term transforms under a distinct norm-one character. Each lift still
periodizes to its matching term in (12.4.1.4), and the lift terms sum to the original lift. -/
theorem exists_sLocalTrace_finiteAngularDecomposition_of_lift
    (hF : Module.finrank ℚ F = 1) (φ : BruhatCompactSupport C𝔽)
    (Φ : BruhatCompactSupport J) (f : BruhatCompactSupport I)
    (hOutside : ∀ (a : outsideIntegralIdeleUnits F S) (x : C𝔽),
      φ.val (QuotientGroup.mk a.val * x) = φ.val x)
    (hShared : ∀ x : I, Φ.val (QuotientGroup.mk x) = φ.val (atS x))
    (hLift : ∀ x : I, HasSum (fun ξ : H ↦ f.val (ξ.val * x)) (Φ.val (QuotientGroup.mk x))) :
    ∃ (ι : Type u) (_ : Fintype ι) (χ : ι → PontryaginDual K)
      (φj : ι → BruhatCompactSupport C𝔽) (Φj : ι → BruhatCompactSupport J)
      (fj : ι → BruhatCompactSupport I),
      Injective χ ∧ (∑ j, φj j) = φ ∧ (∑ j, Φj j) = Φ ∧ (∑ j, fj j) = f ∧
      (∀ j (a : outsideIntegralIdeleUnits F S) (x : C𝔽),
        (φj j).val (QuotientGroup.mk a.val * x) = (φj j).val x) ∧
      (∀ j (x : I), (Φj j).val (QuotientGroup.mk x) = (φj j).val (atS x)) ∧
      (∀ j (x : I), HasSum (fun ξ : H ↦ (fj j).val (ξ.val * x))
        ((Φj j).val (QuotientGroup.mk x))) ∧
      ∀ j (x : J) (k : K), (Φj j).val (x * k.val) = (χ j k : ℂ)⁻¹ * (Φj j).val x := by
  classical
  let : CompactSpace K := isCompact_iff_compactSpace.mp
    ((isProperMap_sIdeleQuotientNorm F S).isCompact_preimage (isCompact_singleton (x := 1)))
  have hsmooth := (mem_bruhatSmoothSubmodule_iff _).mp Φ.property.1 0
  obtain ⟨D, ho, hd⟩ := hsmooth.exists_open_angular_periods K
    (isOpen_ker_restrict_sIdeleQuotientNormOne_of_finrank_one S hF)
  let : IsMulCommutative K := .of_comm fun a b ↦ Subtype.ext (mul_comm a.val b.val)
  let Q := K ⧸ D
  let : Finite Q := Subgroup.quotient_finite_of_isOpen D ho
  let : Fintype Q := Fintype.ofFinite _
  let : DiscreteTopology Q := QuotientGroup.discreteTopology ho
  let q : K →ₜ* Q := ⟨QuotientGroup.mk' D, QuotientGroup.continuous_mk⟩
  let π := QuotientGroup.mk' H
  obtain ⟨s, hs, hs1⟩ := exists_normalized_section (QuotientGroup.mk' D) QuotientGroup.mk_surjective
  obtain ⟨r, hr, hr1⟩ := exists_normalized_section π QuotientGroup.mk_surjective
  let g (a : Q) : I := r (s a).val
  let z (a : Q) : J := (s a).val
  let c (a : Q) : C𝔽 := atS (g a)
  have hg1 : g 1 = 1 := (congrArg (fun k : K ↦ r k.val) hs1).trans hr1
  have hz1 : z 1 = 1 := by simp [z, hs1]
  have hc1 : c 1 = 1 := by simp [c, hg1]
  have hg (a : Q) : π (g a) = z a := hr _
  refine ⟨AddChar (Additive Q) ℂ, inferInstance, inflateAngular q, testComponent c φ,
    testComponent z Φ, testComponent g f, inflateAngular_injective q QuotientGroup.mk_surjective,
    sum_testComponent hc1 φ, sum_testComponent hz1 Φ, sum_testComponent hg1 f, ?_, ?_, ?_, ?_⟩
  · intro j a x
    rw [testComponent_apply, testComponent_apply]
    apply congrArg (fun v : Q → ℂ ↦ angularComponent v j)
    funext b
    simpa only [mul_left_comm] using hOutside a (c b * x)
  · intro j x
    rw [testComponent_apply, testComponent_apply]
    apply congrArg (fun v : Q → ℂ ↦ angularComponent v j)
    funext b
    change Φ.val (z b * π x) = φ.val (atS (g b) * atS x)
    rw [← hg, ← map_mul, ← map_mul]
    exact hShared _
  · intro j x
    simp_rw [testComponent_apply]
    apply hasSum_angularComponent
    intro b
    change HasSum (fun ξ : H ↦ f.val (g b * (ξ.val * x))) (Φ.val (z b * π x))
    rw [← hg, ← map_mul]
    simpa only [π, QuotientGroup.mk'_apply, mul_left_comm] using hLift (g b * x)
  · exact testComponent_angular K D s hs Φ hd

/-- Counting periodization of a compact Bruhat lift has compact support in the
image of the support of the lift. The Schwartz–Bruhat coset integral supplies
the smooth quotient test. -/
private theorem exists_angular_quotientTest_of_lift (f : BruhatCompactSupport I) :
    ∃ Φ : BruhatCompactSupport J, ∀ x : I,
      HasSum (fun ξ : H ↦ f.val (ξ.val * x)) (Φ.val (QuotientGroup.mk x)) := by
  let : MeasurableSpace I := borel I
  let : BorelSpace I := ⟨rfl⟩
  let : DiscreteTopology H := discreteTopology_sProjectedDiagonal
  let : SecondCountableTopology I := instSIdeleSecondCountableSec1
  let : Countable H := countable_of_Lindelof_of_discrete
  let : (Measure.count : Measure H).IsHaarMeasure := count_isHaarMeasure_of_discreteTopology
  let : (Measure.count : Measure H).Regular := count_regular_of_discreteTopology
  have hc : IsClosed (H : Set I) := isClosed_sProjectedDiagonal
  let t : SchwartzBruhat I := ⟨f.val, f.mem_schwartz⟩
  let ψ := schwartzBruhatCosetIntegral H Measure.count hc t
  have hsum (x : I) : HasSum (fun ξ : H ↦ f.val (ξ.val * x)) (ψ (QuotientGroup.mk x)) := by
    have hi := (lcaCosetIntegral_mem_schwartzBruhat H Measure.count hc t).1 x
    rw [schwartzBruhatCosetIntegral_mk, integral_countable hi]
    simpa only [mul_comm x, count_real_singleton, one_smul] using
      (summable_norm_iff.mp (integrable_count_iff.mp hi)).hasSum
  have hs : HasCompactSupport ψ.val := by
    let π : I →* J := QuotientGroup.mk' H
    apply HasCompactSupport.intro (f.property.2.image (show Continuous π from QuotientGroup.continuous_mk))
    intro z hz
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective z
    rw [← (hsum x).tsum_eq]
    apply (tsum_congr (g := fun _ ↦ (0 : ℂ)) ?_).trans tsum_zero
    intro ξ
    apply image_eq_zero_of_notMem_tsupport
    intro hξ
    apply hz
    refine ⟨ξ.val * x, hξ, ?_⟩
    rw [map_mul, show π ξ.val = 1 from (QuotientGroup.eq_one_iff _).mpr ξ.property, one_mul]
    rfl
  exact ⟨⟨ψ.val, (mem_bruhatSmoothSubmodule_iff _).mpr (schwartzBruhat_isBruhatSmooth ψ), hs⟩, hsum⟩

/-- The S-Picard group in degree one is a quotient of the trivial ideal class
group of the rational integers. -/
private theorem sLocal_finiteAngular_pic_of_finrank_one (hF : Module.finrank ℚ F = 1) :
    Subsingleton (CommRing.Pic ((S : Set (HeightOneSpectrum (𝓞 F))).integer F)) := by
  obtain ⟨e⟩ := Module.nonempty_algEquiv_iff_finrank_eq_one.mpr hF
  let i := Rat.ringOfIntegersEquiv.symm.trans (RingOfIntegers.mapRingEquiv e.toRingEquiv)
  let : IsPrincipalIdealRing (𝓞 F) := IsPrincipalIdealRing.of_surjective i.toRingHom i.surjective
  let : Subsingleton (CommRing.Pic (((∅ : Finset V) : Set V).integer F)) := by
    rw [Finset.coe_empty, integer_empty]
    let e₀ := Algebra.botEquivOfInjective (IsFractionRing.injective (𝓞 F) F)
    let := IsPrincipalIdealRing.of_surjective e₀.symm e₀.symm.surjective
    infer_instance
  obtain ⟨_, _, _, hsurj, _⟩ := picard_localization_exact F ∅ S (Finset.empty_subset S)
  exact hsurj.subsingleton

variable (S) in
/-- Finite homogeneous decomposition of a global test at S, including each
global summand, its quotient restriction and its compact lift in (12.4.1.4). -/
@[expose] def HasFiniteSLocalAngularDecomposition (φ : BruhatCompactSupport C𝔽) : Prop :=
  ∃ (ι : Type u) (_ : Fintype ι) (χ : ι → PontryaginDual K)
      (φj : ι → BruhatCompactSupport C𝔽) (Φj : ι → BruhatCompactSupport J)
      (fj : ι → BruhatCompactSupport I),
      Injective χ ∧ (∑ j, φj j) = φ ∧
      (∀ j (a : outsideIntegralIdeleUnits F S) (x : C𝔽),
        (φj j).val (QuotientGroup.mk a.val * x) = (φj j).val x) ∧
      (∀ j (x : I), (Φj j).val (QuotientGroup.mk x) = (φj j).val (atS x)) ∧
      (∀ j (x : I), HasSum (fun ξ : H ↦ (fj j).val (ξ.val * x))
        ((Φj j).val (QuotientGroup.mk x))) ∧
      (∀ j (x : J) (k : K), (Φj j).val (x * k.val) = (χ j k : ℂ)⁻¹ * (Φj j).val x) ∧
      ∃ π : (ideleClassNorm F).ker →ₜ* K, Surjective π ∧
        ∀ j (x : C𝔽) (k : (ideleClassNorm F).ker),
          (φj j).val (x * k.val) = (χ j (π k) : ℂ)⁻¹ * (φj j).val x

/-- Paper: Theorem 12.4.1.1 and (12.4.1.4), p. 515. For a degree-one number field
and finite S, every outside-unit-invariant compact Bruhat test is a finite sum of
tests whose S-local restrictions are homogeneous of pairwise distinct angular
types. Each component has a compact Bruhat lift giving its S-unit periodization. -/
theorem exists_sLocalTrace_finiteAngularDecomposition
    (hF : Module.finrank ℚ F = 1) (φ : BruhatCompactSupport C𝔽)
    (hOutside : ∀ (a : outsideIntegralIdeleUnits F S) (x : C𝔽),
      φ.val (QuotientGroup.mk a.val * x) = φ.val x) :
    HasFiniteSLocalAngularDecomposition S φ := by
  obtain ⟨f, hf⟩ := exists_sLocalTraceLift (sLocal_finiteAngular_pic_of_finrank_one hF) φ hOutside
  obtain ⟨Φ, hΦ⟩ := exists_angular_quotientTest_of_lift f
  obtain ⟨ι, _, χ, φj, Φj, fj, hi, hsum, _, _, ho, hsh, hl, ht⟩ :=
    exists_sLocalTrace_finiteAngularDecomposition_of_lift hF φ Φ f hOutside
      (fun x ↦ (hΦ x).unique (hf x)) hΦ
  obtain ⟨π, hπ, hglob⟩ := exists_sLocalTrace_globalAngularQuotient (sLocal_finiteAngular_pic_of_finrank_one
    (S := S) hF)
  exact ⟨ι, inferInstance, χ, φj, Φj, fj, hi, hsum, ho, hsh, hl, ht, π, hπ,
    fun j ↦ hglob (φj j).val (Φj j).val (χ j) (ho j) (hsh j) (ht j)⟩

/-- Paper: Theorem 12.4.1.1, p. 515. For every compact Bruhat test on the global
classes in degree one, and at every sufficiently large S, the homogeneity
reduction uses a finite sum of distinct angular types with compatible lifts. -/
theorem eventually_sLocalTrace_finiteAngularDecomposition (hF : Module.finrank ℚ F = 1)
    (φ : BruhatCompactSupport C𝔽) :
    ∀ᶠ S : Finset V in atTop, HasFiniteSLocalAngularDecomposition S φ := by
  obtain ⟨T, hT⟩ := bruhatCompactSupport_exists_outsideIntegralIdeleUnits_periods φ
  exact eventually_atTop.mpr ⟨T, fun S hS ↦ exists_sLocalTrace_finiteAngularDecomposition
    hF φ (hT S hS)⟩

end SLocal

end RiemannMasullo
