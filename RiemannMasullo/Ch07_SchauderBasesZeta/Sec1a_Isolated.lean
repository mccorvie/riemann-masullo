module

public import RiemannMasullo.Ch07_SchauderBasesZeta.Sec1a
public import RiemannMasullo.Ch07_SchauderBasesZeta.Sec1a_ClearedDecay
public import RiemannMasullo.Ch07_SchauderBasesZeta.Sec1a_Separation

import Mathlib.Analysis.PSeries
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import RiemannMasullo.Ch05_ThetaZSpaces.Sec3b
import RiemannMasullo.Ch07_SchauderBasesZeta.Sec1a_Contour
import RiemannMasullo.Ch07_SchauderBasesZeta.Sec1a_Converse
import RiemannMasullo.ForMathlib.Analysis.Complex.GrowthBounds
import RiemannMasullo.ForMathlib.Analysis.Normed.GlidingHump

/-!
# Isolated statements for the separate place sums in §7.1.2

Statements and partial results for open problem #7279 (Theorem 7.1.2.3, pp. 317–323, ERRATA I210).
Nothing in the library imports this file (`AGENTS.md`, "False statements and gaps").

The printed expansion counts a pole shared by two places under each of them, which is refuted
(`Sec1a_Printed.lean`, F88). Counting each pole once requires an assignment of poles to
contributing places. We state the repaired separately summed expansion as a proposition
parameterized by that assignment (asserting nothing), prove that convergent assignments always
share the same total and agree with the contour shift, classify when convergence is independent
of the assignment (including unconditionally over `ℚ`), prove uniform convergence for every
assignment under a summable majorant, establish uniform pole discreteness over any single
rational prime, and prove the exact lattice arithmetic equivalence behind the Gaussian-field
obstruction in #7279.

At a left edge `Re z = -A` that carries a pole of the correcting factor, the parameterized
expansion fails for every assignment (ERRATA F90). We prove this, state the repaired expansion
with the nonpolar-edge hypothesis `SLocalNonpolarEdge`, and prove that its total does not depend
on the assignment.

At a nonpolar edge the repaired expansion holds for one valid assignment if and only if it holds
for all of them, if and only if the pole lattices are cross-prime separated
(`sLocalHomogeneousAdelicTheta_nonpolarSeparatePlaceExpansionFor_iff_separation`). Separation is
equivalent to a two-exponential lower bound for the local phases
(`sLocalCrossPrimeSeparation_iff_twoExponential`). It is proved when the norm-one part of the
character has finite order, when every finite place of `S` lies over one rational prime, and over
`ℚ`. It follows from the open input `SLocalCrossPrimeOpenInput` for characters with algebraic
phases. The helpers that use no declaration of this file are in `Sec1a_Separation.lean`,
`Sec1a_ClearedDecay.lean`, `Sec1a_Contour.lean`, `Sec1a_Converse.lean` and in `ForMathlib`.
-/

@[expose] public noncomputable section

open Filter Function IsDedekindDomain MeasureTheory NumberField Set Topology
open scoped BigOperators NNReal Asymptotics

namespace RiemannMasullo.Isolated

set_option quotPrecheck false

variable {F : Type*} [Field F] [NumberField F] {S : Finset (HeightOneSpectrum (𝓞 F))}

local notation "Primes" => HeightOneSpectrum (𝓞 F)
local notation "Jₛ" => SIdeleQuotient F S
local notation "Tests" => SchwartzBruhat (Multiplicative (SAdeleRing F S))
local notation "normₛ" => sIdeleQuotientNorm F S
local notation "chart(" χ ")" => quasiCharacterNormTwist (G := Jₛ) normₛ
  (isProperMap_sIdeleQuotientNorm F S).continuous
  ((⟨Circle.coeHom, continuous_subtype_val⟩ : Circle →ₜ* ℂ).comp χ)
local notation "Places" => InfinitePlace F ⊕ S

local instance isolatedCh07Sec1aNormOneMeasurableSpace : MeasurableSpace (normₛ).ker := borel _
local instance isolatedCh07Sec1aNormOneHaar : (sLocalNormOneQuotientMeasure F S).IsHaarMeasure :=
  (sLocalNormOneQuotientMeasure_normProduct (F := F) (S := S)).1

/-! ## Contributing places and valid pole assignments -/

/-- Paper: Lemma 7.1.2.2, pp. 316–317. Explicit local-pole condition indicating that a place
in `InfinitePlace F ⊕ S` contributes the pole `a` of `sLocalRhoFactor (chart(χ) ·)`.
Deviation: Uses the repaired complex-place sign and shifted finite-place lattice of
`sLocalRhoFactor_poles_iff`. -/
def sLocalPoleContributes (χ : PontryaginDual Jₛ) : Places → ℂ → Prop :=
  Sum.elim
    (fun w a ↦
      (∃ (hw : w.IsReal) (n : ℕ),
        let p := (realLocalEulerParameters w hw
          (sLocalInfiniteRestriction w (chart(χ) 0))).exists.choose
        a = -p.1 - ((2 * n + p.2.val : ℕ) : ℂ)) ∨
      (∃ (hw : w.IsComplex) (n : ℕ),
        let p := (complexLocalEulerParameters w hw
          (sLocalInfiniteRestriction w (chart(χ) 0))).exists.choose
        a = -p.1 - (p.2.natAbs : ℂ) / 2 - (n : ℂ)))
    (fun v a ↦
      ∃ (m : ℤ) (t : ℝ),
        let period := 2 * Real.pi / Real.log (v.val.asIdeal.absNorm : ℝ)
        t ∈ Ico 0 period ∧
          (∀ x : (v.val.adicCompletion F)ˣ,
            sLocalFiniteRestriction v (chart(χ) 0) x =
              ((‖(x : v.val.adicCompletion F)‖ : ℝ) : ℂ) ^ ((t : ℂ) * Complex.I)) ∧
          a = (((m : ℝ) * period - t : ℝ) : ℂ) * Complex.I)

/-- Paper: Lemma 7.1.2.2, pp. 316–317. A complex point is a pole of the S-local correcting
factor if and only if at least one place in `InfinitePlace F ⊕ S` contributes it. -/
theorem sLocalPoleContributes_exists_iff (χ : PontryaginDual Jₛ) (a : ℂ) :
    meromorphicOrderAt (fun z ↦ sLocalRhoFactor (chart(χ) z)) a < 0 ↔
      ∃ v : Places, sLocalPoleContributes χ v a := by
  refine (sLocalRhoFactor_poles_iff χ a).trans ?_
  constructor
  · rintro (⟨w, hw, n, h⟩ | ⟨w, hw, n, h⟩ | ⟨v, m, t, h⟩)
    · exact ⟨Sum.inl w, Or.inl ⟨hw, n, h⟩⟩
    · exact ⟨Sum.inl w, Or.inr ⟨hw, n, h⟩⟩
    · exact ⟨Sum.inr v, m, t, h⟩
  · rintro ⟨w | v, h⟩
    · rcases h with ⟨hw, n, h⟩ | ⟨hw, n, h⟩
      · exact Or.inl ⟨w, hw, n, h⟩
      · exact Or.inr (Or.inl ⟨w, hw, n, h⟩)
    · exact Or.inr (Or.inr ⟨v, h⟩)

/-- Paper: Lemma 7.1.2.2(2), p. 317. At a finite place, the explicit lattice condition agrees
with having a pole of the restricted finite local Tate factor. -/
theorem sLocalPoleContributes_finite_iff_tateFactor (χ : PontryaginDual Jₛ) (v : S) (a : ℂ) :
    sLocalPoleContributes χ (Sum.inr v) a ↔
      meromorphicOrderAt
        (fun z ↦ finiteLocalTateFactor v.val (sLocalFiniteRestriction v (chart(χ) z))) a < 0 := by
  obtain ⟨π, hπ, h⟩ := sLocalRhoFactor_poles_iff_finite χ v
  have hψ : ∀ x : (v.val.adicCompletion F)ˣ, ‖sLocalFiniteRestriction v (chart(χ) 0) x‖ = 1 := by
    intro x
    change ‖((χ _ : Circle) : ℂ) * _ ^ (0 : ℂ)‖ = 1
    rw [Complex.cpow_zero, mul_one, Circle.norm_coe]
  rw [(h a).2.1]
  exact (sLocalRhoFactor_poles_iff_finite_explicit v.val _ hψ π hπ a).symm

/-- Paper: Lemma 7.1.2.2(1), p. 317. At a real archimedean place, the explicit condition agrees
with having a pole of the restricted infinite local Tate factor. -/
theorem sLocalPoleContributes_real_iff_tateFactor (χ : PontryaginDual Jₛ)
    (w : InfinitePlace F) (hw : w.IsReal) (a : ℂ) :
    sLocalPoleContributes χ (Sum.inl w) a ↔
      meromorphicOrderAt
        (fun z ↦ infiniteLocalTateFactor w (sLocalInfiniteRestriction w (chart(χ) z))) a < 0 := by
  rw [(sLocalRhoFactor_poles_iff_real χ w hw a).2.1]
  constructor
  · rintro (⟨_, n, h⟩ | ⟨hc, _⟩)
    · exact ⟨n, h⟩
    · exact absurd hw (InfinitePlace.not_isReal_iff_isComplex.mpr hc)
  · rintro ⟨n, h⟩
    exact Or.inl ⟨hw, n, h⟩

/-- Reconstruction: To count each shared pole once (F88), an assignment chooses one contributing
place in `InfinitePlace F ⊕ S` for every pole of `sLocalRhoFactor (chart(χ) ·)`. -/
def IsValidPoleAssignment (χ : PontryaginDual Jₛ) (assign : ℂ → Places) : Prop :=
  ∀ a : ℂ, meromorphicOrderAt (fun z ↦ sLocalRhoFactor (chart(χ) z)) a < 0 →
    sLocalPoleContributes χ (assign a) a

/-- Every unitary S-local character admits a valid pole assignment. -/
theorem exists_isValidPoleAssignment (χ : PontryaginDual Jₛ) :
    ∃ assign : ℂ → Places, IsValidPoleAssignment χ assign := by
  classical
  refine ⟨fun a ↦ if h : ∃ v : Places, sLocalPoleContributes χ v a then h.choose
    else Sum.inl (Classical.arbitrary (InfinitePlace F)), fun a ha ↦ ?_⟩
  have hex : ∃ v : Places, sLocalPoleContributes χ v a :=
    (sLocalPoleContributes_exists_iff χ a).mp ha
  dsimp only
  rw [dite_eq_left hex]
  exact hex.choose_spec

/-! ## Parameterized statement of Theorem 7.1.2.3 -/

open Classical in
/-- Paper: Theorem 7.1.2.3, pp. 318, 322–323. The repaired separately summed expansion
parameterized by an explicit pole assignment `assign : ℂ → InfinitePlace F ⊕ S`.
This is a proposition asserting nothing; #7279 asks for which valid assignments, if any, it holds.
Deviation: The open strip `Re z ∈ (-A, 1)` includes zero and the actual archimedean abscissae
(F87); the residue of `(r g)⁻ᶻ Z f z` fixes the Laurent sign and index (F89, I211); the character
contributes its conjugate; shared poles are assigned once according to `assign` (F88).
Reconstruction: The finite outer sum runs over `InfinitePlace F ⊕ S` with the two height ends
escaping independently along `atBot ×ˢ atTop`, matching the bilateral series at each place. -/
def sLocalHomogeneousAdelicTheta_separatePlaceExpansionFor (χ : PontryaginDual Jₛ)
    (A : ℝ) (_hA : 0 < A) (assign : ℂ → Places) : Prop :=
  let Z (f : Tests) (z : ℂ) := sLocalIdelicZFunction f (chart(χ) z)
  let r (g : Jₛ) : ℝ := (normₛ g).val
  let ω := χ.comp (⟨(normₛ).ker.subtype, continuous_subtype_val⟩ : (normₛ).ker →ₜ* Jₛ)
  let θ := sLocalHomogeneousAdelicTheta F S (sLocalNormOneQuotientMeasure F S) ω
  let poles (h : ℝ × ℝ) := (finite_rectanglePoles
    (f := fun z ↦ sLocalRhoFactor (chart(χ) z)) (a := -A - 1) (b := 2)
    (σ₁ := -A) (σ₂ := 1) (t₁ := h.1) (t₂ := h.2)
    (sLocalRhoFactor_meromorphic χ).meromorphicOn (by linarith) (by norm_num)).toFinset
  let partialSum (v : Places) (h : ℝ × ℝ) (f : Tests) (g : Jₛ) :=
    ∑ a ∈ (poles h).filter (assign · = v),
      star (χ g : ℂ) * complexResidue (fun z ↦ (r g : ℂ) ^ (-z) * Z f z) a
  ∃ L : Places → Tests → Jₛ → ℂ,
    (∀ v f (K : Set Jₛ), IsCompact K →
      TendstoUniformlyOn (fun h g ↦ partialSum v h f g) (L v f) (atBot ×ˢ atTop) K) ∧
    (∀ v (g : Jₛ), r g < 1 → ∀ B : Set Tests, Bornology.IsVonNBounded ℂ B →
      TendstoUniformlyOn (fun h f ↦ partialSum v h f g) (fun f ↦ L v f g) (atBot ×ˢ atTop) B) ∧
    (∀ f, Complex.VerticalIntegrable (Z f) (-A) ∧ ∀ g, r g < 1 →
      ‖θ f g - ∑ v, L v f g‖ ≤
        ((∫ y : ℝ, ‖Z f ((-A : ℝ) + (y : ℂ) * Complex.I)‖) / (2 * Real.pi)) * r g ^ A) ∧
    (∀ B : Set Tests, Bornology.IsVonNBounded ℂ B → ∃ C : ℝ, 0 ≤ C ∧
      ∀ f ∈ B, ∀ g, r g < 1 → ‖θ f g - ∑ v, L v f g‖ ≤ C * r g ^ A)

/-- Paper: Theorem 7.1.2.3, p. 318, and its proof, p. 322. The left edge `Re z = -A` of the strip
carries no pole of the correcting factor `sLocalRhoFactor (chart(χ) ·)`.
Deviation: The paper takes every `A > 0`. At a polar edge the parameterized expansion fails for
every assignment (`sLocalHomogeneousAdelicTheta_separatePlaceExpansionFor_false_of_polarEdge`,
ERRATA F90), so the repaired expansion assumes this. -/
def SLocalNonpolarEdge (χ : PontryaginDual Jₛ) (A : ℝ) : Prop :=
  ∀ z : ℂ, z.re = -A → 0 ≤ meromorphicOrderAt (fun z ↦ sLocalRhoFactor (chart(χ) z)) z

open Classical in
/-- Paper: Theorem 7.1.2.3, pp. 318, 322–323. `L` is a family of separate place limits of the
expansion with pole assignment `assign` at a nonpolar left edge. The partial sums of each place
converge to `L` uniformly on compact sets of points and, where `r g < 1`, on bounded sets of
tests, and the theta function minus the sum of the limits obeys the two remainder bounds. The
clauses are those of `sLocalHomogeneousAdelicTheta_separatePlaceExpansionFor`, with `L` named.
This is a proposition asserting nothing.
Deviation: As in `sLocalHomogeneousAdelicTheta_separatePlaceExpansionFor` (F87, F88, F89, I211);
in addition the left edge is nonpolar (`SLocalNonpolarEdge`, F90).
Reconstruction: As in `sLocalHomogeneousAdelicTheta_separatePlaceExpansionFor`. -/
def sLocalHomogeneousAdelicTheta_nonpolarSeparatePlaceLimits (χ : PontryaginDual Jₛ)
    (A : ℝ) (_hA : 0 < A) (_hedge : SLocalNonpolarEdge χ A) (assign : ℂ → Places)
    (L : Places → Tests → Jₛ → ℂ) : Prop :=
  let Z (f : Tests) (z : ℂ) := sLocalIdelicZFunction f (chart(χ) z)
  let r (g : Jₛ) : ℝ := (normₛ g).val
  let ω := χ.comp (⟨(normₛ).ker.subtype, continuous_subtype_val⟩ : (normₛ).ker →ₜ* Jₛ)
  let θ := sLocalHomogeneousAdelicTheta F S (sLocalNormOneQuotientMeasure F S) ω
  let poles (h : ℝ × ℝ) := (finite_rectanglePoles
    (f := fun z ↦ sLocalRhoFactor (chart(χ) z)) (a := -A - 1) (b := 2)
    (σ₁ := -A) (σ₂ := 1) (t₁ := h.1) (t₂ := h.2)
    (sLocalRhoFactor_meromorphic χ).meromorphicOn (by linarith) (by norm_num)).toFinset
  let partialSum (v : Places) (h : ℝ × ℝ) (f : Tests) (g : Jₛ) :=
    ∑ a ∈ (poles h).filter (assign · = v),
      star (χ g : ℂ) * complexResidue (fun z ↦ (r g : ℂ) ^ (-z) * Z f z) a
  (∀ v f (K : Set Jₛ), IsCompact K →
    TendstoUniformlyOn (fun h g ↦ partialSum v h f g) (L v f) (atBot ×ˢ atTop) K) ∧
  (∀ v (g : Jₛ), r g < 1 → ∀ B : Set Tests, Bornology.IsVonNBounded ℂ B →
    TendstoUniformlyOn (fun h f ↦ partialSum v h f g) (fun f ↦ L v f g) (atBot ×ˢ atTop) B) ∧
  (∀ f, Complex.VerticalIntegrable (Z f) (-A) ∧ ∀ g, r g < 1 →
    ‖θ f g - ∑ v, L v f g‖ ≤
      ((∫ y : ℝ, ‖Z f ((-A : ℝ) + (y : ℂ) * Complex.I)‖) / (2 * Real.pi)) * r g ^ A) ∧
  (∀ B : Set Tests, Bornology.IsVonNBounded ℂ B → ∃ C : ℝ, 0 ≤ C ∧
    ∀ f ∈ B, ∀ g, r g < 1 → ‖θ f g - ∑ v, L v f g‖ ≤ C * r g ^ A)

/-- Paper: Theorem 7.1.2.3, pp. 318, 322–323. The repaired separately summed expansion with pole
assignment `assign`, at a left edge `Re z = -A` that carries no pole of the correcting factor
(`hedge`): a family of separate place limits exists
(`sLocalHomogeneousAdelicTheta_nonpolarSeparatePlaceLimits`). This is a proposition asserting
nothing; #7279 asks for which valid assignments, if any, it holds. At a nonpolar edge it says the
same as `sLocalHomogeneousAdelicTheta_separatePlaceExpansionFor`
(`sLocalHomogeneousAdelicTheta_nonpolarSeparatePlaceExpansionFor_iff`).
Deviation: The hypothesis `hedge` is added: without it the expansion fails at every polar edge,
for every assignment (ERRATA F90). Otherwise as in
`sLocalHomogeneousAdelicTheta_separatePlaceExpansionFor`. -/
def sLocalHomogeneousAdelicTheta_nonpolarSeparatePlaceExpansionFor (χ : PontryaginDual Jₛ)
    (A : ℝ) (hA : 0 < A) (hedge : SLocalNonpolarEdge χ A) (assign : ℂ → Places) : Prop :=
  ∃ L : Places → Tests → Jₛ → ℂ,
    sLocalHomogeneousAdelicTheta_nonpolarSeparatePlaceLimits χ A hA hedge assign L

/-! ## The left edge of the strip (F90) -/

/-- Along a norm-twist chart, the restriction to an archimedean place is the restriction at
exponent zero times the complex power of the local module. -/
private theorem sLocalInfiniteRestriction_chart_apply (χ : PontryaginDual Jₛ)
    (w : InfinitePlace F) (z : ℂ) (g : w.Completionˣ) :
    sLocalInfiniteRestriction w (chart(χ) z) g =
      sLocalInfiniteRestriction w (chart(χ) 0) g *
        ((((Units.map nnNormHom.toMonoidHom ^ w.mult : w.Completionˣ →* ℝ≥0ˣ) g : ℝ≥0) : ℝ) :
          ℂ) ^ z := by
  obtain ⟨x, hx⟩ : ∃ x : Jₛ, ∀ c : QuasiCharacter Jₛ, sLocalInfiniteRestriction w c g = c x :=
    ⟨_, fun _ ↦ rfl⟩
  have hN : ((((normₛ) x : ℝ≥0) : ℝ) : ℂ) =
      ((((Units.map nnNormHom.toMonoidHom ^ w.mult : w.Completionˣ →* ℝ≥0ˣ) g : ℝ≥0) : ℝ) :
        ℂ) := by
    have he := sLocalInfiniteRestriction_norm (S := S) w g
    rw [hx] at he
    change ((1 : PontryaginDual Jₛ) x : ℂ) * ((((normₛ) x : ℝ≥0) : ℝ) : ℂ) ^ (1 : ℂ) = _ at he
    simpa only [PontryaginDual.one_apply, Circle.coe_one, one_mul, Complex.cpow_one] using he
  rw [hx, hx, ← hN]
  change (χ x : ℂ) * ((((normₛ) x : ℝ≥0) : ℝ) : ℂ) ^ z =
    ((χ x : ℂ) * ((((normₛ) x : ℝ≥0) : ℝ) : ℂ) ^ (0 : ℂ)) * ((((normₛ) x : ℝ≥0) : ℝ) : ℂ) ^ z
  rw [Complex.cpow_zero, mul_one]

/-- Along a norm-twist chart, the Euler factor at a real place is the real Gamma factor
translated by the parameters of the restriction at exponent zero. -/
private theorem infiniteLocalEulerFactor_chart_real (χ : PontryaginDual Jₛ)
    (w : InfinitePlace F) (hw : w.IsReal) (z : ℂ) :
    let p := (realLocalEulerParameters w hw
      (sLocalInfiniteRestriction w (chart(χ) 0))).exists.choose
    infiniteLocalEulerFactor w (sLocalInfiniteRestriction w (chart(χ) z)) =
      Complex.Gammaℝ (z + (p.1 + (p.2.val : ℂ))) := by
  intro p
  let e := (InfinitePlace.Completion.ringEquivRealOfIsReal hw).symm
  have hp : ∀ x : ℝˣ, sLocalInfiniteRestriction w (chart(χ) 0) (Units.map e.toMonoidHom x) =
      (‖(x : ℝ)‖ : ℂ) ^ p.1 * (if 0 < (x : ℝ) then 1 else (-1 : ℂ)) ^ p.2.val :=
    (realLocalEulerParameters w hw (sLocalInfiniteRestriction w (chart(χ) 0))).exists.choose_spec
  have hshape : ∀ x : ℝˣ, sLocalInfiniteRestriction w (chart(χ) z)
      (Units.map e.toMonoidHom x) =
        (‖(x : ℝ)‖ : ℂ) ^ (z + p.1) * (if 0 < (x : ℝ) then 1 else (-1 : ℂ)) ^ p.2.val := by
    intro x
    have hn : ‖(e (x : ℝ) : w.Completion)‖ = ‖(x : ℝ)‖ :=
      (InfinitePlace.Completion.isometryEquivRealOfIsReal hw).symm.isometry.norm_map_of_map_zero
        (map_zero e) (x : ℝ)
    have hm : (((Units.map nnNormHom.toMonoidHom ^ w.mult : w.Completionˣ →* ℝ≥0ˣ)
        (Units.map e.toMonoidHom x) : ℝ≥0) : ℝ) = ‖(x : ℝ)‖ := by
      simp [InfinitePlace.mult, hw, hn]
    rw [sLocalInfiniteRestriction_chart_apply, hp x, hm,
      Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr x.ne_zero))]
    ring
  have hq := (realLocalEulerParameters w hw (sLocalInfiniteRestriction w (chart(χ) z))).unique
    (realLocalEulerParameters w hw (sLocalInfiniteRestriction w (chart(χ) z))).exists.choose_spec
    (y₂ := (z + p.1, p.2)) hshape
  simp only [infiniteLocalEulerFactor, hw, ↓reduceDIte, hq, add_assoc]

/-- Along a norm-twist chart, the Euler factor at a complex place is half the complex Gamma
factor translated by the parameters of the restriction at exponent zero. -/
private theorem infiniteLocalEulerFactor_chart_complex (χ : PontryaginDual Jₛ)
    (w : InfinitePlace F) (hw : w.IsComplex) (z : ℂ) :
    let p := (complexLocalEulerParameters w hw
      (sLocalInfiniteRestriction w (chart(χ) 0))).exists.choose
    infiniteLocalEulerFactor w (sLocalInfiniteRestriction w (chart(χ) z)) =
      Complex.Gammaℂ (z + (p.1 + (p.2.natAbs : ℂ) / 2)) / 2 := by
  intro p
  let e := (InfinitePlace.Completion.ringEquivComplexOfIsComplex hw).symm
  have hp : ∀ x : ℂˣ, sLocalInfiniteRestriction w (chart(χ) 0) (Units.map e.toMonoidHom x) =
      ((‖(x : ℂ)‖ ^ 2 : ℝ) : ℂ) ^ p.1 * ((x : ℂ) / (‖(x : ℂ)‖ : ℂ)) ^ p.2 :=
    (complexLocalEulerParameters w hw
      (sLocalInfiniteRestriction w (chart(χ) 0))).exists.choose_spec
  have hshape : ∀ x : ℂˣ, sLocalInfiniteRestriction w (chart(χ) z)
      (Units.map e.toMonoidHom x) =
        ((‖(x : ℂ)‖ ^ 2 : ℝ) : ℂ) ^ (z + p.1) * ((x : ℂ) / (‖(x : ℂ)‖ : ℂ)) ^ p.2 := by
    intro x
    have hn : ‖(e (x : ℂ) : w.Completion)‖ = ‖(x : ℂ)‖ :=
      (InfinitePlace.Completion.isometryEquivComplexOfIsComplex
        hw).symm.isometry.norm_map_of_map_zero (map_zero e) (x : ℂ)
    have hm : (((Units.map nnNormHom.toMonoidHom ^ w.mult : w.Completionˣ →* ℝ≥0ˣ)
        (Units.map e.toMonoidHom x) : ℝ≥0) : ℝ) = ‖(x : ℂ)‖ ^ 2 := by
      simp [InfinitePlace.mult, InfinitePlace.not_isReal_iff_isComplex.mpr hw, hn]
    rw [sLocalInfiniteRestriction_chart_apply, hp x, hm,
      Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr
        (pow_ne_zero _ (norm_ne_zero_iff.mpr x.ne_zero)))]
    ring
  have hq := (complexLocalEulerParameters w hw
      (sLocalInfiniteRestriction w (chart(χ) z))).unique
    (complexLocalEulerParameters w hw
      (sLocalInfiniteRestriction w (chart(χ) z))).exists.choose_spec
    (y₂ := (z + p.1, p.2)) hshape
  simp only [infiniteLocalEulerFactor, InfinitePlace.not_isReal_iff_isComplex.mpr hw,
    ↓reduceDIte, hq, add_assoc]

/-- A function with a pole on the vertical line `Re z = z₀.re` is not integrable along it. -/
private theorem not_verticalIntegrable_of_meromorphicOrderAt_neg {Z : ℂ → ℂ} {z₀ : ℂ}
    (hZ : MeromorphicAt Z z₀) (hneg : meromorphicOrderAt Z z₀ < 0) :
    ¬ Complex.VerticalIntegrable Z z₀.re := by
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hneg.ne_top
  have hn1 : n ≤ -1 := by
    have h : (n : WithTop ℤ) < 0 := hn ▸ hneg
    have h' : n < 0 := by exact_mod_cast h
    omega
  obtain ⟨g, hg, hg₀, he⟩ := (meromorphicOrderAt_eq_int_iff hZ).mp hn.symm
  set y₀ := z₀.im
  let l (t : ℝ) : ℂ := (z₀.re : ℂ) + t * Complex.I
  have hl₀ : l y₀ = z₀ := Complex.re_add_im z₀
  have hsub (t : ℝ) : l t - z₀ = ((t - y₀ : ℝ) : ℂ) * Complex.I := by
    rw [← hl₀]
    simp only [l]
    push_cast
    ring
  have hl : Tendsto l (𝓝 y₀) (𝓝 z₀) := by
    have hc : Continuous l := by fun_prop
    simpa [hl₀] using hc.tendsto y₀
  have hle : Tendsto l (𝓝[≠] y₀) (𝓝[≠] z₀) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨hl.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin (α := ℝ) (a := y₀) (s := {y₀}ᶜ)] with t ht
    intro h
    apply ht
    have h' := congrArg Complex.im ((hsub t).symm.trans (sub_eq_zero.mpr h))
    simp at h'
    simpa [sub_eq_zero] using h'
  have hpos : 0 < ‖g z₀‖ := norm_pos_iff.mpr hg₀
  have hbound : ∀ᶠ t in 𝓝[≠] y₀, ‖g z₀‖ / 2 < ‖g (l t)‖ :=
    ((hg.continuousAt.norm.tendsto.comp hl).eventually
      (lt_mem_nhds (half_lt_self hpos))).filter_mono nhdsWithin_le_nhds
  have hnear : ∀ᶠ t in 𝓝[≠] y₀, |t - y₀| ≤ 1 := by
    have : ∀ᶠ t in 𝓝 y₀, |t - y₀| < 1 := by
      have hc : Continuous fun t : ℝ ↦ |t - y₀| := by fun_prop
      simpa using (hc.tendsto y₀).eventually (gt_mem_nhds (show |y₀ - y₀| < 1 by simp))
    exact (this.filter_mono nhdsWithin_le_nhds).mono fun t ht ↦ ht.le
  have hO : (fun t : ℝ ↦ (t - y₀)⁻¹) =O[𝓝[≠] y₀] (fun t ↦ Z (l t)) := by
    refine Asymptotics.isBigO_iff''.mpr ⟨_, half_pos hpos, ?_⟩
    filter_upwards [hbound, hle.eventually he, hnear, self_mem_nhdsWithin] with t ht heq hs hne
    have hd : 0 < |t - y₀| := abs_pos.mpr (sub_ne_zero.mpr hne)
    have hpow : |t - y₀| ^ (-1 : ℤ) ≤ |t - y₀| ^ n :=
      zpow_le_zpow_right_of_le_one₀ hd hs hn1
    rw [heq, norm_smul, norm_zpow, hsub, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, ← zpow_neg_one]
    calc ‖g z₀‖ / 2 * |t - y₀| ^ (-1 : ℤ) ≤ ‖g (l t)‖ * |t - y₀| ^ n := by
          gcongr
      _ = |t - y₀| ^ n * ‖g (l t)‖ := mul_comm _ _
  intro hi
  exact not_intervalIntegrable_of_sub_inv_isBigO_punctured hO (b := y₀ + 1)
    (by linarith : y₀ ≠ y₀ + 1) left_mem_uIcc (hi.intervalIntegrable (a := y₀) (b := y₀ + 1))

/-- A function whose reciprocal is entire has a pole wherever the reciprocal vanishes, as soon
as the reciprocal is not identically zero. -/
private theorem meromorphicOrderAt_neg_of_differentiable_inv {f : ℂ → ℂ}
    (hf : Differentiable ℂ fun z ↦ (f z)⁻¹) {x y : ℂ} (hx : f x = 0) (hy : f y ≠ 0) :
    meromorphicOrderAt f x < 0 := by
  let g : ℂ → ℂ := fun z ↦ (f z)⁻¹
  have hg : AnalyticOnNhd ℂ g univ := fun z _ ↦ hf.analyticAt z
  have htop : analyticOrderAt g x ≠ ⊤ := by
    refine hg.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ (mem_univ y)
      (mem_univ x) ?_
    have hy0 : analyticOrderAt g y = 0 :=
      analyticOrderAt_eq_zero.mpr (Or.inr (inv_ne_zero hy))
    rw [hy0]
    exact ENat.zero_ne_top
  have h0 : analyticOrderAt g x ≠ 0 := by
    rw [Ne, analyticOrderAt_eq_zero]
    push Not
    exact ⟨hg x (mem_univ x), by simp [g, hx]⟩
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp htop
  have hk0 : k ≠ 0 := by
    rintro rfl
    exact h0 hk.symm
  have hfg : f = g⁻¹ := funext fun z ↦ (inv_inv (f z)).symm
  rw [hfg, meromorphicOrderAt_inv, (hg x (mem_univ x)).meromorphicOrderAt_eq, ← hk]
  change -(((k : ℤ) : WithTop ℤ)) < 0
  exact_mod_cast (by omega : -(k : ℤ) < 0)

/-- An archimedean place that contributes a pole of the correcting factor gives a pole of its
restricted Euler factor there. -/
private theorem sLocalPoleContributes_archimedean_eulerFactor_neg (χ : PontryaginDual Jₛ)
    (w : InfinitePlace F) {a : ℂ} (h : sLocalPoleContributes χ (Sum.inl w) a) :
    meromorphicOrderAt (fun z ↦ infiniteLocalEulerFactor w
      (sLocalInfiniteRestriction w (chart(χ) z))) a < 0 := by
  rcases h with ⟨hw, n, hn⟩ | ⟨hw, n, hn⟩
  · have he := infiniteLocalEulerFactor_chart_real χ w hw
    dsimp only at hn he
    generalize (realLocalEulerParameters w hw
      (sLocalInfiniteRestriction w (chart(χ) 0))).exists.choose = p at hn he
    simp_rw [he]
    refine meromorphicOrderAt_neg_of_differentiable_inv
      (Complex.differentiable_Gammaℝ_inv.comp (differentiable_id.add_const _))
      (y := 1 - (p.1 + (p.2.val : ℂ))) ?_ ?_
    · refine Complex.Gammaℝ_eq_zero_iff.mpr ⟨n, ?_⟩
      rw [hn, id]
      push_cast
      ring
    · simp [Complex.Gammaℝ_one]
  · have he := infiniteLocalEulerFactor_chart_complex χ w hw
    dsimp only at hn he
    generalize (complexLocalEulerParameters w hw
      (sLocalInfiniteRestriction w (chart(χ) 0))).exists.choose = p at hn he
    simp_rw [he]
    refine meromorphicOrderAt_neg_of_differentiable_inv ?_
      (y := 1 - (p.1 + (p.2.natAbs : ℂ) / 2)) ?_ ?_
    · have hfun : (fun z ↦ (Complex.Gammaℂ (z + (p.1 + (p.2.natAbs : ℂ) / 2)) / 2)⁻¹) =
          fun z ↦ 2 * (Complex.Gammaℂ (z + (p.1 + (p.2.natAbs : ℂ) / 2)))⁻¹ := by
        funext z
        rw [inv_div, div_eq_mul_inv]
      rw [hfun]
      exact (Complex.differentiable_Gammaℂ_inv.comp (differentiable_id.add_const _)).const_mul 2
    · have hz : a + (p.1 + (p.2.natAbs : ℂ) / 2) = -(n : ℂ) := by
        rw [hn]
        ring
      rw [hz, Complex.Gammaℂ_def, Complex.Gamma_neg_nat_eq_zero, mul_zero, zero_div]
    · simp [Complex.Gammaℂ_one, Real.pi_ne_zero]

/-- At a polar edge some test has a Z-function that is not integrable on the edge: a full
principal value of finite tests realizes the archimedean pole there. -/
private theorem exists_sLocalIdelicZFunction_not_verticalIntegrable_of_polarEdge
    (χ : PontryaginDual Jₛ) (A : ℝ) (hA : 0 < A) (hpol : ¬ SLocalNonpolarEdge χ A) :
    ∃ f : Tests, ¬ Complex.VerticalIntegrable
      (fun z ↦ sLocalIdelicZFunction f (chart(χ) z)) (-A) := by
  classical
  simp only [SLocalNonpolarEdge, not_forall, not_le] at hpol
  obtain ⟨z₀, hre, hord⟩ := hpol
  obtain ⟨v, hv⟩ := (sLocalPoleContributes_exists_iff χ z₀).mp hord
  cases v with
  | inr v =>
    obtain ⟨m, t, -, -, ha⟩ := hv
    have h0 : z₀.re = 0 := by rw [ha, Complex.mul_I_re, Complex.ofReal_im, neg_zero]
    linarith
  | inl w =>
    have hmult : 0 < sLocalArchimedeanPoleMultiplicity χ z₀ :=
      (sLocalArchimedeanPoleMultiplicity_pos_iff χ z₀).mpr
        ⟨w, sLocalPoleContributes_archimedean_eulerFactor_neg χ w hv⟩
    obtain ⟨g, hg⟩ := exists_sLocalIdelicZFunction_principalValue_attaining_poles χ
    refine ⟨sAdelePrincipalValue F (Finset.Subset.refl S) g, ?_⟩
    have hneg : meromorphicOrderAt (fun z ↦ sLocalIdelicZFunction
        (sAdelePrincipalValue F (Finset.Subset.refl S) g) (chart(χ) z)) z₀ < 0 := by
      rw [hg z₀]
      exact_mod_cast (by omega : -(sLocalArchimedeanPoleMultiplicity χ z₀ : ℤ) < 0)
    rw [← hre]
    exact not_verticalIntegrable_of_meromorphicOrderAt_neg
      ((sLocalIdelicZFunction_meromorphic _ χ).meromorphicOn z₀ (mem_univ z₀)) hneg

/-- Paper: Theorem 7.1.2.3, p. 318, and its proof, p. 322. At a polar edge `Re z = -A` the
parameterized expansion `sLocalHomogeneousAdelicTheta_separatePlaceExpansionFor` fails for every
assignment, valid or not. Its third clause asks the Z-function of every test to be integrable on
that line. Let `z₀` be a pole of the correcting factor on it. Finite places contribute poles on
`Re z = 0` only, so `z₀` is a pole of the restricted Euler factor of an archimedean place. The
full principal value of a suitable test realizes every archimedean Euler pole
(`exists_sLocalIdelicZFunction_principalValue_attaining_poles`, Proposition 5.3.4.5(2), p. 264),
so its Z-function has a pole at `z₀`. Near `z₀` its norm on the line is at least a constant times
`|Im z - Im z₀|⁻¹`, which is not integrable.
Deviation: The refuted proposition is the parameterized expansion of #7458 (F87–F89), not the
printed statement, whose integrability claim is refuted by
`Printed.sLocalIdelicZFunction_verticalIntegrable_neg_false`. See ERRATA F90. -/
theorem sLocalHomogeneousAdelicTheta_separatePlaceExpansionFor_false_of_polarEdge
    (χ : PontryaginDual Jₛ) (A : ℝ) (hA : 0 < A) (hpol : ¬ SLocalNonpolarEdge χ A)
    (assign : ℂ → Places) :
    ¬ sLocalHomogeneousAdelicTheta_separatePlaceExpansionFor χ A hA assign := by
  intro h
  obtain ⟨f, hf⟩ := exists_sLocalIdelicZFunction_not_verticalIntegrable_of_polarEdge χ A hA hpol
  dsimp only [sLocalHomogeneousAdelicTheta_separatePlaceExpansionFor] at h
  obtain ⟨L, -, -, hrem, -⟩ := h
  exact hf (hrem f).1

/-- Paper: Theorem 7.1.2.3, pp. 318, 322–323. At a nonpolar edge the repaired expansion says
exactly what `sLocalHomogeneousAdelicTheta_separatePlaceExpansionFor` says. -/
theorem sLocalHomogeneousAdelicTheta_nonpolarSeparatePlaceExpansionFor_iff
    (χ : PontryaginDual Jₛ) (A : ℝ) (hA : 0 < A) (hedge : SLocalNonpolarEdge χ A)
    (assign : ℂ → Places) :
    sLocalHomogeneousAdelicTheta_nonpolarSeparatePlaceExpansionFor χ A hA hedge assign ↔
      sLocalHomogeneousAdelicTheta_separatePlaceExpansionFor χ A hA assign :=
  Iff.rfl

/-- Paper: Theorem 7.1.2.3, pp. 318, 322–323. The parameterized expansion of #7458 holds exactly
when the left edge is nonpolar and the repaired expansion holds there: its third clause carries
the hypothesis `SLocalNonpolarEdge` (ERRATA F90). -/
theorem sLocalHomogeneousAdelicTheta_separatePlaceExpansionFor_iff_exists_nonpolar
    (χ : PontryaginDual Jₛ) (A : ℝ) (hA : 0 < A) (assign : ℂ → Places) :
    sLocalHomogeneousAdelicTheta_separatePlaceExpansionFor χ A hA assign ↔
      ∃ hedge : SLocalNonpolarEdge χ A,
        sLocalHomogeneousAdelicTheta_nonpolarSeparatePlaceExpansionFor χ A hA hedge assign := by
  refine ⟨fun h ↦ ?_, fun ⟨hedge, h⟩ ↦
    (sLocalHomogeneousAdelicTheta_nonpolarSeparatePlaceExpansionFor_iff χ A hA hedge assign).mp h⟩
  by_cases hedge : SLocalNonpolarEdge χ A
  · exact ⟨hedge,
      (sLocalHomogeneousAdelicTheta_nonpolarSeparatePlaceExpansionFor_iff χ A hA hedge assign).mpr h⟩
  · exact absurd h
      (sLocalHomogeneousAdelicTheta_separatePlaceExpansionFor_false_of_polarEdge χ A hA hedge assign)

/-! ## Joint limits, contour totals, and assignment invariance -/

open Classical in
/-- Paper: Theorem 7.1.2.3, p. 322. When the separate place sums converge for any assignment,
summing their limits gives the limit of the joint pole sums along any pair of escaping heights. -/
theorem tendsto_jointPoleSum_of_separatePlaceLimits {ι : Type*} [Fintype ι]
    (poles : ℝ × ℝ → Finset ℂ) (assign : ℂ → ι) (term : ℂ → ℂ) (L : ι → ℂ)
    (hL : ∀ v, Tendsto (fun h ↦ ∑ a ∈ (poles h).filter (assign · = v), term a)
      (atBot ×ˢ atTop) (𝓝 (L v))) {lo hi : ℕ → ℝ}
    (hlo : Tendsto lo atTop atBot) (hhi : Tendsto hi atTop atTop) :
    Tendsto (fun n ↦ ∑ a ∈ poles (lo n, hi n), term a) atTop (𝓝 (∑ v, L v)) := by
  have h := tendsto_finsetSum Finset.univ
    (fun v _ ↦ (hL v).comp (hlo.prodMk hhi))
  exact h.congr fun n ↦ Finset.sum_fiberwise (poles (lo n, hi n)) assign term

open Classical in
/-- Any two assignments for which the separate place sums converge yield the same total sum. -/
theorem sum_separatePlaceLimits_eq_of_assignments {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (poles : ℝ × ℝ → Finset ℂ) (term : ℂ → ℂ)
    (assign₁ : ℂ → ι₁) (L₁ : ι₁ → ℂ)
    (hL₁ : ∀ v, Tendsto (fun h ↦ ∑ a ∈ (poles h).filter (assign₁ · = v), term a)
      (atBot ×ˢ atTop) (𝓝 (L₁ v)))
    (assign₂ : ℂ → ι₂) (L₂ : ι₂ → ℂ)
    (hL₂ : ∀ v, Tendsto (fun h ↦ ∑ a ∈ (poles h).filter (assign₂ · = v), term a)
      (atBot ×ˢ atTop) (𝓝 (L₂ v))) :
    ∑ v, L₁ v = ∑ v, L₂ v := by
  have hhi : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlo : Tendsto (fun n : ℕ ↦ -(n : ℝ)) atTop atBot := tendsto_neg_atTop_atBot.comp hhi
  exact tendsto_nhds_unique
    (tendsto_jointPoleSum_of_separatePlaceLimits poles assign₁ term L₁ hL₁ hlo hhi)
    (tendsto_jointPoleSum_of_separatePlaceLimits poles assign₂ term L₂ hL₂ hlo hhi)

open Classical in
/-- Paper: Theorem 7.1.2.3, p. 322. For the repaired expansion the total of the separate place
limits does not depend on the assignment: two assignments, valid or not, with families of
separate place limits give the same sum at every test and every point. -/
theorem sum_nonpolarSeparatePlaceLimits_eq_of_assignments (χ : PontryaginDual Jₛ)
    (A : ℝ) (hA : 0 < A) (hedge : SLocalNonpolarEdge χ A)
    (assign₁ assign₂ : ℂ → Places) (L₁ L₂ : Places → Tests → Jₛ → ℂ)
    (h₁ : sLocalHomogeneousAdelicTheta_nonpolarSeparatePlaceLimits χ A hA hedge assign₁ L₁)
    (h₂ : sLocalHomogeneousAdelicTheta_nonpolarSeparatePlaceLimits χ A hA hedge assign₂ L₂)
    (f : Tests) (g : Jₛ) :
    ∑ v, L₁ v f g = ∑ v, L₂ v f g := by
  let poles (h : ℝ × ℝ) := (finite_rectanglePoles
    (f := fun z ↦ sLocalRhoFactor (chart(χ) z)) (a := -A - 1) (b := 2)
    (σ₁ := -A) (σ₂ := 1) (t₁ := h.1) (t₂ := h.2)
    (sLocalRhoFactor_meromorphic χ).meromorphicOn (by linarith) (by norm_num)).toFinset
  let term (a : ℂ) : ℂ := star (χ g : ℂ) * complexResidue
    (fun z ↦ (((normₛ g).val : ℝ) : ℂ) ^ (-z) * sLocalIdelicZFunction f (chart(χ) z)) a
  exact sum_separatePlaceLimits_eq_of_assignments poles term
    assign₁ (fun v ↦ L₁ v f g)
    (fun v ↦ by convert (h₁.1 v f {g} isCompact_singleton).tendsto_at (mem_singleton g))
    assign₂ (fun v ↦ L₂ v f g)
    (fun v ↦ by convert (h₂.1 v f {g} isCompact_singleton).tendsto_at (mem_singleton g))

open Classical in
/-- Paper: Theorem B.3.2.1, p. 606. For the contour shift used on p. 322, if the separate
residue sums converge for any assignment, then their sum equals the normalized difference of
vertical line integrals. -/
theorem sum_separatePlaceLimits_eq_verticalLineIntegral_sub {ι : Type*} [Fintype ι]
    {f Φ : ℂ → ℂ} {a b a' b' σ₁ σ₂ : ℝ} {T : ℤ → ℝ}
    (hT : WitnessesSlowGrowthNearPoles f a b T) (ha : a' < a) (hb : b < b')
    (hΦ : UniformlySchwartzOnStrip Φ a' b') (hσ₁ : a < σ₁) (hσ : σ₁ < σ₂) (hσ₂ : σ₂ < b)
    (hSides : ∀ σ ∈ ({σ₁, σ₂} : Set ℝ),
      let trace := fun y : ℝ ↦ f ((σ : ℂ) + y * Complex.I)
      Continuous trace ∧ ∃ γ > (0 : ℝ), trace =O[comap abs atTop] (fun y : ℝ ↦ |y| ^ γ))
    (hHeights : ∀ k : ℕ, 0 < k → T (-(k : ℤ)) < 0 ∧ 0 < T (k : ℤ))
    (assign : ℂ → ι) (L : ι → ℂ)
    (hL : ∀ v, Tendsto (fun h : ℝ × ℝ ↦ ∑ z ∈
      (finite_rectanglePoles (t₁ := h.1) (t₂ := h.2) hT.2.1 hσ₁ hσ₂).toFinset.filter
        (assign · = v), complexResidue (fun s ↦ Φ s * f s) z) (atBot ×ˢ atTop) (𝓝 (L v))) :
    ∑ v, L v = (verticalLineIntegral (fun s ↦ Φ s * f s) σ₂ -
      verticalLineIntegral (fun s ↦ Φ s * f s) σ₁) / (2 * (Real.pi : ℂ) * Complex.I) := by
  have hk : ∀ᶠ k : ℕ in atTop, 0 < k := eventually_gt_atTop 0
  have hIndex : Tendsto (fun k : ℕ ↦ (k : ℤ)) atTop (comap abs atTop) := by
    apply tendsto_comap_iff.mpr
    simpa [Function.comp_def, abs_of_nonneg (Int.natCast_nonneg _)] using
      (tendsto_natCast_atTop_atTop (R := ℤ))
  have hLo : Tendsto (fun k : ℕ ↦ T (-(k : ℤ))) atTop atBot := by
    have hNeg : Tendsto (fun k : ℕ ↦ -(k : ℤ)) atTop (comap abs atTop) :=
      tendsto_comap_iff.mpr (by simpa [Function.comp_def] using tendsto_comap_iff.mp hIndex)
    exact (tendsto_neg_atTop_atBot.comp (hT.2.2.2.2.1.comp hNeg)).congr'
      (hk.mono fun k h ↦ neg_eq_iff_eq_neg.mpr (abs_of_neg (hHeights k h).1))
  have hHi : Tendsto (fun k : ℕ ↦ T (k : ℤ)) atTop atTop :=
    (hT.2.2.2.2.1.comp hIndex).congr' (hk.mono fun k h ↦ abs_of_pos (hHeights k h).2)
  exact tendsto_nhds_unique (tendsto_jointPoleSum_of_separatePlaceLimits _ assign _ L hL hLo hHi)
    (tendsto_rectangleResidueSum hT ha hb hΦ hσ₁ hσ hσ₂ hSides hHeights)

/-- Reassigning a finite subset `E ⊆ s` shifts each fiber sum by a constant independent of `s`. -/
private theorem filter_sum_sub_of_subset {ι : Type*} [DecidableEq ι]
    (s E : Finset ℂ) (hEs : E ⊆ s) (assign₁ assign₂ : ℂ → ι)
    (hagree : ∀ a ∈ s, a ∉ E → assign₁ a = assign₂ a) (term : ℂ → ℂ) (v : ι) :
    ∑ a ∈ s.filter (assign₂ · = v), term a =
      (∑ a ∈ s.filter (assign₁ · = v), term a) +
        ((∑ a ∈ E.filter (assign₂ · = v), term a) -
          (∑ a ∈ E.filter (assign₁ · = v), term a)) := by
  classical
  have hsplit (assign : ℂ → ι) :
      ∑ a ∈ s.filter (assign · = v), term a =
        (∑ a ∈ E.filter (assign · = v), term a) +
          (∑ a ∈ (s \ E).filter (assign · = v), term a) := by
    rw [← Finset.sum_union]
    · congr 1
      ext a
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
      constructor
      · intro ⟨has, hav⟩
        by_cases haE : a ∈ E
        · exact Or.inl ⟨haE, hav⟩
        · exact Or.inr ⟨⟨has, haE⟩, hav⟩
      · rintro (⟨haE, hav⟩ | ⟨⟨has, _⟩, hav⟩)
        · exact ⟨hEs haE, hav⟩
        · exact ⟨has, hav⟩
    · rw [Finset.disjoint_left]
      intro a ha₁ ha₂
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp ha₂).1).2 (Finset.mem_filter.mp ha₁).1
  have hsdiff : (s \ E).filter (assign₂ · = v) = (s \ E).filter (assign₁ · = v) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_sdiff]
    constructor <;> rintro ⟨⟨has, haE⟩, hav⟩
    · exact ⟨⟨has, haE⟩, (hagree a has haE).trans hav⟩
    · exact ⟨⟨has, haE⟩, (hagree a has haE).symm.trans hav⟩
  rw [hsplit assign₂, hsplit assign₁, hsdiff]
  ring

/-- A finite set of complex numbers lies inside every sufficiently tall horizontal window. -/
private theorem eventually_im_mem_Ioo_of_finset (E : Finset ℂ) :
    ∀ᶠ h : ℝ × ℝ in atBot ×ˢ atTop, ∀ a ∈ E, a.im ∈ Ioo h.1 h.2 := by
  by_cases hE : E.Nonempty
  · let lo : ℝ := (E.image Complex.im).min' (hE.image Complex.im) - 1
    let hi : ℝ := (E.image Complex.im).max' (hE.image Complex.im) + 1
    have hlo : ∀ᶠ x : ℝ in atBot, x ≤ lo := eventually_le_atBot lo
    have hhi : ∀ᶠ y : ℝ in atTop, hi ≤ y := eventually_ge_atTop hi
    filter_upwards [hlo.prod_mk hhi] with h hh a ha
    have him : a.im ∈ E.image Complex.im := Finset.mem_image_of_mem Complex.im ha
    have hmin : (E.image Complex.im).min' (hE.image Complex.im) ≤ a.im :=
      Finset.min'_le _ _ him
    have hmax : a.im ≤ (E.image Complex.im).max' (hE.image Complex.im) :=
      Finset.le_max' _ _ him
    exact ⟨by dsimp [lo] at hh; linarith [hh.1], by dsimp [hi] at hh; linarith [hh.2]⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hE
    subst hE
    exact Eventually.of_forall fun _ _ ha ↦ (Finset.notMem_empty _ ha).elim

/-- Adding a constant function independent of the filter index preserves uniform convergence. -/
private theorem tendstoUniformlyOn_add_const {ι X : Type*} {l : Filter ι} {K : Set X}
    {F G : ι → X → ℂ} {L C : X → ℂ}
    (hF : TendstoUniformlyOn F L l K)
    (heq : ∀ᶠ i in l, ∀ x ∈ K, G i x = F i x + C x) :
    TendstoUniformlyOn G (fun x ↦ L x + C x) l K := by
  rw [Metric.tendstoUniformlyOn_iff] at hF ⊢
  intro ε hε
  filter_upwards [hF ε hε, heq] with i hi he x hx
  rw [he x hx, dist_add_right]
  exact hi x hx

/-- One direction of invariance of `sLocalHomogeneousAdelicTheta_separatePlaceExpansionFor` under
changing `assign` on finitely many strip poles. -/
private theorem separatePlaceExpansionFor_mp_of_finite_diff (χ : PontryaginDual Jₛ)
    (A : ℝ) (hA : 0 < A) (assign₁ assign₂ : ℂ → Places)
    (hfin : {a : ℂ | a.re ∈ Ioo (-A) 1 ∧
      meromorphicOrderAt (fun z ↦ sLocalRhoFactor (chart(χ) z)) a < 0 ∧
      assign₁ a ≠ assign₂ a}.Finite)
    (h₁ : sLocalHomogeneousAdelicTheta_separatePlaceExpansionFor χ A hA assign₁) :
    sLocalHomogeneousAdelicTheta_separatePlaceExpansionFor χ A hA assign₂ := by
  classical
  dsimp only [sLocalHomogeneousAdelicTheta_separatePlaceExpansionFor] at h₁ ⊢
  obtain ⟨L₁, hK₁, hB₁, hrem₁, hBrem₁⟩ := h₁
  let E : Finset ℂ := hfin.toFinset
  let Z (f : Tests) (z : ℂ) := sLocalIdelicZFunction f (chart(χ) z)
  let r (g : Jₛ) : ℝ := (normₛ g).val
  let term (f : Tests) (g : Jₛ) (a : ℂ) : ℂ :=
    star (χ g : ℂ) * complexResidue (fun z ↦ (r g : ℂ) ^ (-z) * Z f z) a
  let poles (h : ℝ × ℝ) := (finite_rectanglePoles
    (f := fun z ↦ sLocalRhoFactor (chart(χ) z)) (a := -A - 1) (b := 2)
    (σ₁ := -A) (σ₂ := 1) (t₁ := h.1) (t₂ := h.2)
    (sLocalRhoFactor_meromorphic χ).meromorphicOn (by linarith) (by norm_num)).toFinset
  let shift (v : Places) (f : Tests) (g : Jₛ) : ℂ :=
    (∑ a ∈ E.filter (assign₂ · = v), term f g a) -
      (∑ a ∈ E.filter (assign₁ · = v), term f g a)
  have hshift_sum (f : Tests) (g : Jₛ) : ∑ v : Places, shift v f g = 0 := by
    simp only [shift, Finset.sum_sub_distrib, Finset.sum_fiberwise, sub_self]
  have hsub : ∀ᶠ h : ℝ × ℝ in atBot ×ˢ atTop, E ⊆ poles h := by
    filter_upwards [eventually_im_mem_Ioo_of_finset E] with h hh a ha
    have haE := hfin.mem_toFinset.mp ha
    exact (finite_rectanglePoles (f := fun z ↦ sLocalRhoFactor (chart(χ) z)) (a := -A - 1)
      (b := 2) (σ₁ := -A) (σ₂ := 1) (t₁ := h.1) (t₂ := h.2)
      (sLocalRhoFactor_meromorphic χ).meromorphicOn (by linarith) (by norm_num)).mem_toFinset.mpr
      ⟨haE.1, hh a ha, haE.2.1⟩
  have hagree (h : ℝ × ℝ) (a : ℂ) (ha : a ∈ poles h) (haE : a ∉ E) :
      assign₁ a = assign₂ a := by
    by_contra hne
    have hap := (finite_rectanglePoles (f := fun z ↦ sLocalRhoFactor (chart(χ) z)) (a := -A - 1)
      (b := 2) (σ₁ := -A) (σ₂ := 1) (t₁ := h.1) (t₂ := h.2)
      (sLocalRhoFactor_meromorphic χ).meromorphicOn (by linarith) (by norm_num)).mem_toFinset.mp ha
    exact haE (hfin.mem_toFinset.mpr ⟨hap.1, hap.2.2, hne⟩)
  have hdiff : ∀ᶠ h : ℝ × ℝ in atBot ×ˢ atTop, ∀ (v : Places) (f : Tests) (g : Jₛ),
      (∑ a ∈ (poles h).filter (assign₂ · = v), term f g a) =
        (∑ a ∈ (poles h).filter (assign₁ · = v), term f g a) + shift v f g := by
    filter_upwards [hsub] with h hEs v f g
    exact filter_sum_sub_of_subset (poles h) E hEs assign₁ assign₂ (hagree h) (term f g) v
  refine ⟨fun v f g ↦ L₁ v f g + shift v f g, ?_, ?_, ?_, ?_⟩
  · intro v f K hK
    exact tendstoUniformlyOn_add_const (hK₁ v f K hK)
      (hdiff.mono fun h hh g _ ↦ hh v f g)
  · intro v g hg B hB
    exact tendstoUniformlyOn_add_const (hB₁ v g hg B hB)
      (hdiff.mono fun h hh f _ ↦ hh v f g)
  · intro f
    refine ⟨(hrem₁ f).1, fun g hg ↦ ?_⟩
    have hsum : (∑ v : Places, (L₁ v f g + shift v f g)) = ∑ v : Places, L₁ v f g := by
      rw [Finset.sum_add_distrib, hshift_sum, add_zero]
    simpa only [hsum] using (hrem₁ f).2 g hg
  · intro B hB
    obtain ⟨C, hC, hbound⟩ := hBrem₁ B hB
    refine ⟨C, hC, fun f hf g hg ↦ ?_⟩
    have hsum : (∑ v : Places, (L₁ v f g + shift v f g)) = ∑ v : Places, L₁ v f g := by
      rw [Finset.sum_add_distrib, hshift_sum, add_zero]
    simpa only [hsum] using hbound f hf g hg

/-- Changing a pole assignment on finitely many strip poles does not affect whether the
separately summed expansion of Theorem 7.1.2.3 holds. -/
theorem sLocalHomogeneousAdelicTheta_separatePlaceExpansionFor_iff_of_finite_diff
    (χ : PontryaginDual Jₛ) (A : ℝ) (hA : 0 < A) (assign₁ assign₂ : ℂ → Places)
    (hfin : {a : ℂ | a.re ∈ Ioo (-A) 1 ∧
      meromorphicOrderAt (fun z ↦ sLocalRhoFactor (chart(χ) z)) a < 0 ∧
      assign₁ a ≠ assign₂ a}.Finite) :
    sLocalHomogeneousAdelicTheta_separatePlaceExpansionFor χ A hA assign₁ ↔
      sLocalHomogeneousAdelicTheta_separatePlaceExpansionFor χ A hA assign₂ := by
  refine ⟨separatePlaceExpansionFor_mp_of_finite_diff χ A hA assign₁ assign₂ hfin, ?_⟩
  have hfin' : {a : ℂ | a.re ∈ Ioo (-A) 1 ∧
      meromorphicOrderAt (fun z ↦ sLocalRhoFactor (chart(χ) z)) a < 0 ∧
      assign₂ a ≠ assign₁ a}.Finite :=
    hfin.subset fun a ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3.symm⟩
  exact separatePlaceExpansionFor_mp_of_finite_diff χ A hA assign₂ assign₁ hfin'

/-! ## Classification of shared poles and assignment independence across distinct primes -/

/-- Only finitely many archimedean poles of `sLocalRhoFactor (chart(χ) ·)` have real part in
`[-A, 1]`. -/
theorem sLocalPoleContributes_archimedean_finite_in_strip (χ : PontryaginDual Jₛ) (A : ℝ) :
    {a : ℂ | a.re ∈ Icc (-A) 1 ∧ ∃ w : InfinitePlace F,
      sLocalPoleContributes χ (Sum.inl w) a}.Finite := by
  have hreal (w : InfinitePlace F) (hw : w.IsReal) :
      {a : ℂ | a.re ∈ Icc (-A) 1 ∧
        let p := (realLocalEulerParameters w hw
          (sLocalInfiniteRestriction w (chart(χ) 0))).exists.choose
        ∃ n : ℕ, a = -p.1 - ((2 * n + p.2.val : ℕ) : ℂ)}.Finite := by
    let p := (realLocalEulerParameters w hw
      (sLocalInfiniteRestriction w (chart(χ) 0))).exists.choose
    let N : ℕ := ⌈A + (-p.1).re⌉₊ + 1
    refine ((Finset.range N).finite_toSet.image
      (fun n : ℕ ↦ -p.1 - ((2 * n + p.2.val : ℕ) : ℂ))).subset ?_
    rintro a ⟨ha, n, rfl⟩
    refine ⟨n, Finset.mem_range.mpr ?_, rfl⟩
    have hre : (-p.1 - ((2 * n + p.2.val : ℕ) : ℂ)).re = (-p.1).re - (2 * n + p.2.val : ℝ) := by
      simp
    have hle : (n : ℝ) ≤ A + (-p.1).re := by
      have hp2 : (0 : ℝ) ≤ (p.2.val : ℝ) := Nat.cast_nonneg _
      have h1 : -A ≤ (-p.1).re - (2 * (n : ℝ) + (p.2.val : ℝ)) := by
        have ha1 : -A ≤ (-p.1 - ((2 * n + p.2.val : ℕ) : ℂ)).re := ha.1
        simpa [hre] using ha1
      linarith
    have hceil : (n : ℝ) ≤ (⌈A + (-p.1).re⌉₊ : ℝ) := hle.trans (Nat.le_ceil _)
    have hnat : n ≤ ⌈A + (-p.1).re⌉₊ := by exact_mod_cast hceil
    omega
  have hcomplex (w : InfinitePlace F) (hw : w.IsComplex) :
      {a : ℂ | a.re ∈ Icc (-A) 1 ∧
        let p := (complexLocalEulerParameters w hw
          (sLocalInfiniteRestriction w (chart(χ) 0))).exists.choose
        ∃ n : ℕ, a = -p.1 - (p.2.natAbs : ℂ) / 2 - (n : ℂ)}.Finite := by
    let p := (complexLocalEulerParameters w hw
      (sLocalInfiniteRestriction w (chart(χ) 0))).exists.choose
    let N : ℕ := ⌈A + (-p.1).re⌉₊ + 1
    refine ((Finset.range N).finite_toSet.image
      (fun n : ℕ ↦ -p.1 - (p.2.natAbs : ℂ) / 2 - (n : ℂ))).subset ?_
    rintro a ⟨ha, n, rfl⟩
    refine ⟨n, Finset.mem_range.mpr ?_, rfl⟩
    have hre : (-p.1 - (p.2.natAbs : ℂ) / 2 - (n : ℂ)).re =
        (-p.1).re - (p.2.natAbs : ℝ) / 2 - (n : ℝ) := by
      simp
    have hle : (n : ℝ) ≤ A + (-p.1).re := by
      have hp2 : (0 : ℝ) ≤ (p.2.natAbs : ℝ) / 2 := by positivity
      have h1 : -A ≤ (-p.1).re - (p.2.natAbs : ℝ) / 2 - (n : ℝ) := by
        have ha1 : -A ≤ (-p.1 - (p.2.natAbs : ℂ) / 2 - (n : ℂ)).re := ha.1
        simpa [hre] using ha1
      linarith
    have hceil : (n : ℝ) ≤ (⌈A + (-p.1).re⌉₊ : ℝ) := hle.trans (Nat.le_ceil _)
    have hnat : n ≤ ⌈A + (-p.1).re⌉₊ := by exact_mod_cast hceil
    omega
  have hunion :
      {a : ℂ | a.re ∈ Icc (-A) 1 ∧ ∃ w : InfinitePlace F,
        sLocalPoleContributes χ (Sum.inl w) a} =
      ⋃ w : InfinitePlace F,
        {a : ℂ | a.re ∈ Icc (-A) 1 ∧ sLocalPoleContributes χ (Sum.inl w) a} := by
    ext a
    simp
  rw [hunion]
  refine Set.finite_iUnion fun w ↦ ?_
  by_cases hw : w.IsReal
  · refine (hreal w hw).subset ?_
    rintro a ⟨ha, h⟩
    rcases h with ⟨_, n, hn⟩ | ⟨hc, _⟩
    · exact ⟨ha, n, hn⟩
    · exact absurd hw (InfinitePlace.not_isReal_iff_isComplex.mpr hc)
  · have hc := InfinitePlace.not_isReal_iff_isComplex.mp hw
    refine (hcomplex w hc).subset ?_
    rintro a ⟨ha, h⟩
    rcases h with ⟨hr, _⟩ | ⟨_, n, hn⟩
    · exact absurd hr hw
    · exact ⟨ha, n, hn⟩

/-- The absolute norm of a finite place is a positive power of the rational prime below it. -/
private theorem finitePlace_absNorm_eq_prime_pow (v : Primes) :
    ∃ ℓ : ℕ, ℓ.Prime ∧ v.asIdeal.under ℤ = Ideal.span {(ℓ : ℤ)} ∧
      ∃ f : ℕ, 0 < f ∧ v.asIdeal.absNorm = ℓ ^ f := by
  set P := v.asIdeal.under ℤ
  have hP : P.IsPrime := Ideal.IsPrime.under ℤ v.asIdeal
  have hP0 : P ≠ ⊥ := mt Ideal.eq_bot_of_under_eq_bot v.ne_bot
  obtain ⟨g, hg⟩ := (IsPrincipalIdealRing.principal P).principal
  have hg' : P = Ideal.span {g} := hg
  have hg0 : g ≠ 0 := by rintro rfl; exact hP0 (by rw [hg']; simp)
  have hgp : Prime g := (Ideal.span_singleton_prime hg0).mp (hg' ▸ hP)
  refine ⟨g.natAbs, Int.prime_iff_natAbs_prime.mp hgp, by rw [hg', Int.span_natAbs], ?_⟩
  have : v.asIdeal.LiesOver P := ⟨rfl⟩
  refine ⟨v.asIdeal.inertiaDeg ℤ, Ideal.inertiaDeg_pos v.asIdeal ℤ, ?_⟩
  rw [← Ideal.absNorm_pow_inertiaDeg P v.asIdeal, hg', Ideal.absNorm_span_singleton]
  simp

/-- The rationals have a single height-one prime above each nonzero prime ideal of `ℤ`. -/
private theorem rat_prime_unique_above (P : Ideal ℤ) [P.IsMaximal]
    (a b : HeightOneSpectrum (𝓞 ℚ))
    (ha : a.asIdeal.under ℤ = P) (hb : b.asIdeal.under ℤ = P) : a = b := by
  have hsum := Ideal.sum_ramification_inertia_eq_finrank P (𝓞 ℚ)
  rw [RingOfIntegers.rank, Module.finrank_self] at hsum
  have hcard : Fintype.card (P.primesOver (𝓞 ℚ)) ≤ 1 := by
    rw [← hsum, Fintype.card_eq_sum_ones]
    refine Finset.sum_le_sum fun q _ ↦ ?_
    have := q.2.1
    have := q.2.2
    exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero
      (Ideal.ramificationIdx_pos ℤ q.1).ne' (Ideal.inertiaDeg_pos q.1 ℤ).ne')
  let ea : P.primesOver (𝓞 ℚ) := ⟨a.asIdeal, a.isPrime, ⟨ha.symm⟩⟩
  let eb : P.primesOver (𝓞 ℚ) := ⟨b.asIdeal, b.isPrime, ⟨hb.symm⟩⟩
  exact HeightOneSpectrum.ext (congrArg Subtype.val (Fintype.card_le_one_iff.mp hcard ea eb))

/-- Finite places with multiplicatively dependent absolute norms lie over the same rational
prime. -/
private theorem finitePlace_under_eq_of_absNorm_pow_eq (v w : Primes) {m n : ℕ}
    (hm : 0 < m) (_hn : 0 < n) (h : v.asIdeal.absNorm ^ m = w.asIdeal.absNorm ^ n) :
    v.under (𝓞 ℚ) = w.under (𝓞 ℚ) := by
  obtain ⟨ℓ, hℓ, hvP, f, hf, hvN⟩ := finitePlace_absNorm_eq_prime_pow v
  obtain ⟨ℓ', hℓ', hwP, g, hg, hwN⟩ := finitePlace_absNorm_eq_prime_pow w
  rw [hvN, hwN, ← pow_mul, ← pow_mul] at h
  have hdvd : ℓ ∣ ℓ' := hℓ.dvd_of_dvd_pow (h ▸ dvd_pow_self ℓ (by positivity))
  have hll : ℓ = ℓ' := (Nat.prime_dvd_prime_iff_eq hℓ hℓ').mp hdvd
  subst hll
  have hpr : (Ideal.span {(ℓ : ℤ)}).IsPrime := hvP ▸ Ideal.IsPrime.under ℤ v.asIdeal
  have : (Ideal.span {(ℓ : ℤ)}).IsMaximal := hpr.isMaximal (by
    rw [Ne, Ideal.span_singleton_eq_bot]; exact_mod_cast hℓ.ne_zero)
  apply rat_prime_unique_above (Ideal.span {(ℓ : ℤ)})
  · change (v.asIdeal.under (𝓞 ℚ)).under ℤ = _
    rw [Ideal.under_under, hvP]
  · change (w.asIdeal.under (𝓞 ℚ)).under ℤ = _
    rw [Ideal.under_under, hwP]

/-- Two poles contributed by the same finite place differ by an integer multiple of its period
times `i`. -/
private theorem sLocalPoleContributes_finite_sub (χ : PontryaginDual Jₛ) (v : S)
    {a₁ a₂ : ℂ} (h₁ : sLocalPoleContributes χ (Sum.inr v) a₁)
    (h₂ : sLocalPoleContributes χ (Sum.inr v) a₂) :
    ∃ k : ℤ, a₂ - a₁ =
      (((k : ℝ) * (2 * Real.pi / Real.log (v.val.asIdeal.absNorm : ℝ)) : ℝ) : ℂ) * Complex.I := by
  obtain ⟨m₁, t₁, ht₁, hchar₁, ha₁⟩ := h₁
  obtain ⟨m₂, t₂, ht₂, hchar₂, ha₂⟩ := h₂
  obtain ⟨π, hπ, -⟩ := sLocalRhoFactor_poles_iff_finite χ v
  have hq : 1 < (v.val.asIdeal.absNorm : ℝ) := by
    exact_mod_cast HeightOneSpectrum.one_lt_absNorm v.val
  set L : ℝ := Real.log (v.val.asIdeal.absNorm : ℝ)
  have hL : 0 < L := Real.log_pos hq
  have hπ0 : 0 < ‖π.val‖ := norm_pos_iff.mpr π.ne_zero
  have hcp (t : ℝ) :
      ((‖π.val‖ : ℝ) : ℂ) ^ ((t : ℂ) * Complex.I) =
        Complex.exp (-((t * L : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hπ0.ne'),
      ← Complex.ofReal_log hπ0.le, hπ, Real.log_inv]
    congr 1
    dsimp only [L]
    push_cast
    ring
  have heq : ((‖π.val‖ : ℝ) : ℂ) ^ ((t₁ : ℂ) * Complex.I) =
      ((‖π.val‖ : ℝ) : ℂ) ^ ((t₂ : ℂ) * Complex.I) :=
    (hchar₁ π).symm.trans (hchar₂ π)
  rw [hcp t₁, hcp t₂, Complex.exp_eq_exp_iff_exists_int] at heq
  obtain ⟨n, hn⟩ := heq
  have hreal : -(t₁ * L) = -(t₂ * L) + (n : ℝ) * (2 * Real.pi) := by
    have := congrArg Complex.im hn
    simpa using this
  have hdiff : t₂ - t₁ = (n : ℝ) * (2 * Real.pi / L) := by
    have hLne : L ≠ 0 := hL.ne'
    field_simp [hLne]
    linarith
  refine ⟨m₂ - m₁ - n, ?_⟩
  rw [ha₁, ha₂]
  have hcoeff : ((m₂ : ℝ) * (2 * Real.pi / L) - t₂) -
      ((m₁ : ℝ) * (2 * Real.pi / L) - t₁) =
      (((m₂ - m₁ - n : ℤ) : ℝ) * (2 * Real.pi / L)) := by
    push_cast
    linarith [hdiff]
  calc
    (((m₂ : ℝ) * (2 * Real.pi / L) - t₂ : ℝ) : ℂ) * Complex.I -
        (((m₁ : ℝ) * (2 * Real.pi / L) - t₁ : ℝ) : ℂ) * Complex.I
      = (((((m₂ : ℝ) * (2 * Real.pi / L) - t₂) -
          ((m₁ : ℝ) * (2 * Real.pi / L) - t₁)) : ℝ) : ℂ) * Complex.I := by
          push_cast
          ring
    _ = _ := by rw [hcoeff]

/-- Paper: Theorem 7.1.3.2(1), p. 324. Two finite places in `S` over distinct rational primes
contribute at most one pole in common, for every unitary S-local character `χ`. -/
theorem sLocalPoleContributes_finite_common_subsingleton (χ : PontryaginDual Jₛ)
    (v w : S) (hp : v.val.under (𝓞 ℚ) ≠ w.val.under (𝓞 ℚ)) :
    {a : ℂ | sLocalPoleContributes χ (Sum.inr v) a ∧
      sLocalPoleContributes χ (Sum.inr w) a}.Subsingleton := by
  intro a₁ ha₁ a₂ ha₂
  by_contra hne
  obtain ⟨m, hm⟩ := sLocalPoleContributes_finite_sub χ v ha₁.1 ha₂.1
  obtain ⟨n, hn⟩ := sLocalPoleContributes_finite_sub χ w ha₁.2 ha₂.2
  set lv : ℝ := Real.log (v.val.asIdeal.absNorm : ℝ)
  set lw : ℝ := Real.log (w.val.asIdeal.absNorm : ℝ)
  have hqv : 1 < (v.val.asIdeal.absNorm : ℝ) := by
    exact_mod_cast HeightOneSpectrum.one_lt_absNorm v.val
  have hqw : 1 < (w.val.asIdeal.absNorm : ℝ) := by
    exact_mod_cast HeightOneSpectrum.one_lt_absNorm w.val
  have hlv : 0 < lv := Real.log_pos hqv
  have hlw : 0 < lw := Real.log_pos hqw
  have him : (m : ℝ) * (2 * Real.pi / lv) = (n : ℝ) * (2 * Real.pi / lw) := by
    have := congrArg Complex.im (hm.symm.trans hn)
    simpa only [lv, lw, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_one, mul_zero, add_zero] using this
  have hreal : (m : ℝ) * lw = (n : ℝ) * lv := by
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have : ((m : ℝ) / lv) * (2 * Real.pi) = ((n : ℝ) / lw) * (2 * Real.pi) := by
      linarith [show (m : ℝ) * (2 * Real.pi / lv) = ((m : ℝ) / lv) * (2 * Real.pi) by ring,
        show (n : ℝ) * (2 * Real.pi / lw) = ((n : ℝ) / lw) * (2 * Real.pi) by ring]
    have hdiv : (m : ℝ) / lv = (n : ℝ) / lw := mul_right_cancel₀ h2pi this
    rwa [div_eq_div_iff hlv.ne' hlw.ne'] at hdiv
  have hm0 : m ≠ 0 := by
    rintro rfl
    apply hne
    have : a₂ - a₁ = 0 := by simpa using hm
    exact (sub_eq_zero.mp this).symm
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp only [Int.cast_zero, zero_mul, mul_eq_zero, hlw.ne', or_false] at hreal
    exact hm0 (by exact_mod_cast hreal)
  have habs : (m.natAbs : ℝ) * lw = (n.natAbs : ℝ) * lv := by
    have := congrArg abs hreal
    rw [abs_mul, abs_mul, abs_of_pos hlw, abs_of_pos hlv] at this
    simpa [Int.cast_abs] using this
  have hpow : ((v.val.asIdeal.absNorm ^ n.natAbs : ℕ) : ℝ) =
      ((w.val.asIdeal.absNorm ^ m.natAbs : ℕ) : ℝ) := by
    push_cast
    apply Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity))
    rw [Real.log_pow, Real.log_pow]
    linarith
  exact hp (finitePlace_under_eq_of_absNorm_pow_eq v.val w.val
    (Int.natAbs_pos.mpr hn0) (Int.natAbs_pos.mpr hm0) (by exact_mod_cast hpow))

/-- When `S` contains at most one finite place above each rational prime, only finitely many
strip poles in `Re a ∈ (-A, 1)` are contributed by more than one place. -/
theorem finite_sharedStripPoles_of_injective_under (χ : PontryaginDual Jₛ) (A : ℝ)
    (hinj : Injective (fun v : S ↦ v.val.under (𝓞 ℚ))) :
    {a : ℂ | a.re ∈ Ioo (-A) 1 ∧
      ∃ v₁ v₂ : Places, v₁ ≠ v₂ ∧
        sLocalPoleContributes χ v₁ a ∧ sLocalPoleContributes χ v₂ a}.Finite := by
  classical
  have harch := sLocalPoleContributes_archimedean_finite_in_strip χ A
  have hfinPair :
      (⋃ p : S × S, if p.1 ≠ p.2 then
        {a : ℂ | sLocalPoleContributes χ (Sum.inr p.1) a ∧
          sLocalPoleContributes χ (Sum.inr p.2) a}
      else ∅).Finite := by
    refine Set.finite_iUnion fun p ↦ ?_
    split_ifs with hne
    · exact (sLocalPoleContributes_finite_common_subsingleton χ p.1 p.2
        (fun h ↦ hne (hinj h))).finite
    · exact Set.finite_empty
  refine (harch.union hfinPair).subset ?_
  rintro a ⟨hre, v₁, v₂, hne, h₁, h₂⟩
  cases v₁ with
  | inl w =>
    exact Or.inl ⟨⟨hre.1.le, hre.2.le⟩, w, h₁⟩
  | inr v₁ =>
    cases v₂ with
    | inl w =>
      exact Or.inl ⟨⟨hre.1.le, hre.2.le⟩, w, h₂⟩
    | inr v₂ =>
      refine Or.inr (Set.mem_iUnion.mpr ⟨(v₁, v₂), ?_⟩)
      have hvne : v₁ ≠ v₂ := fun h ↦ hne (congrArg Sum.inr h)
      rw [ite_eq_left hvne]
      exact ⟨h₁, h₂⟩

/-- Paper: Theorem 7.1.2.3, pp. 317–323. When `S` contains at most one finite place above each
rational prime, any two valid pole assignments agree outside finitely many strip poles, so the
truth of the separately summed expansion does not depend on the choice of valid assignment. -/
theorem sLocalHomogeneousAdelicTheta_separatePlaceExpansionFor_iff_of_injective_under
    (χ : PontryaginDual Jₛ) (A : ℝ) (hA : 0 < A)
    (hinj : Injective (fun v : S ↦ v.val.under (𝓞 ℚ)))
    (assign₁ assign₂ : ℂ → Places)
    (h₁ : IsValidPoleAssignment χ assign₁) (h₂ : IsValidPoleAssignment χ assign₂) :
    sLocalHomogeneousAdelicTheta_separatePlaceExpansionFor χ A hA assign₁ ↔
      sLocalHomogeneousAdelicTheta_separatePlaceExpansionFor χ A hA assign₂ := by
  apply sLocalHomogeneousAdelicTheta_separatePlaceExpansionFor_iff_of_finite_diff χ A hA
  refine (finite_sharedStripPoles_of_injective_under χ A hinj).subset ?_
  rintro a ⟨hre, hord, hne⟩
  exact ⟨hre, assign₁ a, assign₂ a, hne, h₁ a hord, h₂ a hord⟩

/-- Over `ℚ`, every finite set `S` has at most one finite place per rational prime, so the
repaired separately summed expansion of Theorem 7.1.2.3 has the same truth value for every valid
pole assignment. -/
theorem sLocalHomogeneousAdelicTheta_separatePlaceExpansionFor_rat_iff
    {S : Finset (HeightOneSpectrum (𝓞 ℚ))}
    (χ : PontryaginDual (SIdeleQuotient ℚ S)) (A : ℝ) (hA : 0 < A)
    (assign₁ assign₂ : ℂ → InfinitePlace ℚ ⊕ S)
    (h₁ : IsValidPoleAssignment χ assign₁) (h₂ : IsValidPoleAssignment χ assign₂) :
    sLocalHomogeneousAdelicTheta_separatePlaceExpansionFor χ A hA assign₁ ↔
      sLocalHomogeneousAdelicTheta_separatePlaceExpansionFor χ A hA assign₂ := by
  refine sLocalHomogeneousAdelicTheta_separatePlaceExpansionFor_iff_of_injective_under
    χ A hA ?_ assign₁ assign₂ h₁ h₂
  intro v w hvw
  apply Subtype.ext
  apply HeightOneSpectrum.ext
  have h := congrArg HeightOneSpectrum.asIdeal hvw
  change v.val.asIdeal.comap (RingHom.id (𝓞 ℚ)) = w.val.asIdeal.comap (RingHom.id (𝓞 ℚ)) at h
  simpa using h

/-! ## Uniform convergence for every assignment under a summable majorant -/

open Classical in
/-- If the residue terms at the strip poles are bounded uniformly on `K` by a summable
nonnegative majorant `M`, then for every assignment `assign`, the separate place partial sums
converge uniformly on `K` along `atBot ×ˢ atTop` to the unconditional sum over each fiber. -/
theorem tendstoUniformlyOn_separatePlacePartialSum_of_summable_bound {ι X : Type*}
    {f : ℂ → ℂ} {a b σ₁ σ₂ : ℝ} (hf : MeromorphicOn f (Complex.re ⁻¹' Ioo a b))
    (hσ₁ : a < σ₁) (hσ₂ : σ₂ < b)
    (assign : ℂ → ι) (term : ℂ → X → ℂ) (K : Set X)
    (M : {z : ℂ // z.re ∈ Ioo σ₁ σ₂ ∧ meromorphicOrderAt f z < 0} → ℝ)
    (hM0 : ∀ z, 0 ≤ M z) (hM : Summable M)
    (hbound : ∀ z, ∀ x ∈ K, ‖term z.val x‖ ≤ M z) (v : ι) :
    let stripPoles := {z : ℂ // z.re ∈ Ioo σ₁ σ₂ ∧ meromorphicOrderAt f z < 0}
    let rectPoles (h : ℝ × ℝ) := (finite_rectanglePoles (t₁ := h.1) (t₂ := h.2)
      hf hσ₁ hσ₂).toFinset
    let partialSum (h : ℝ × ℝ) (x : X) := ∑ z ∈ (rectPoles h).filter (assign · = v), term z x
    let limit (x : X) := ∑' z : stripPoles, if assign z.val = v then term z.val x else 0
    TendstoUniformlyOn partialSum limit (atBot ×ˢ atTop) K := by
  intro stripPoles rectPoles partialSum limit
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hhas : Tendsto (fun s : Finset stripPoles ↦ ∑ b ∈ s, M b) atTop (𝓝 (∑' b, M b)) :=
    hM.hasSum
  rw [Metric.tendsto_atTop] at hhas
  obtain ⟨s₀, hs₀⟩ := hhas (ε / 2) (half_pos hε)
  have htsum_tail : ∀ s : Finset stripPoles, s₀ ⊆ s →
      (∑' z : stripPoles, if z ∉ s then M z else 0) < ε := by
    intro s hs
    have hfin : Summable (fun z : stripPoles ↦ if z ∈ s then M z else 0) :=
      summable_of_ne_finset_zero (s := s) fun z hz ↦ ite_eq_right hz
    have hcompl : Summable (fun z : stripPoles ↦ if z ∉ s then M z else 0) :=
      hM.of_nonneg_of_le (fun z ↦ by by_cases hz : z ∈ s <;> simp [hz, hM0 z])
        (fun z ↦ by by_cases hz : z ∈ s <;> simp [hz, hM0 z])
    have hsplit : (∑' z : stripPoles, if z ∈ s then M z else 0) +
        (∑' z : stripPoles, if z ∉ s then M z else 0) = ∑' z : stripPoles, M z := by
      rw [← hfin.tsum_add hcompl]
      congr 1
      ext z
      by_cases hz : z ∈ s <;> simp [hz]
    have hsum_eq : (∑' z : stripPoles, if z ∈ s then M z else 0) = ∑ z ∈ s, M z := by
      rw [tsum_eq_sum (s := s) (fun z hz ↦ ite_eq_right hz)]
      exact Finset.sum_congr rfl fun z hz ↦ ite_eq_left hz
    have hdist := hs₀ s hs
    rw [Real.dist_eq] at hdist
    have hle : (∑ z ∈ s, M z) ≤ ∑' z : stripPoles, M z :=
      hM.sum_le_tsum s fun z _ ↦ hM0 z
    have hdiff : (∑' z : stripPoles, M z) - (∑ z ∈ s, M z) < ε / 2 := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)] at hdist
      exact hdist
    linarith
  let E : Finset ℂ := s₀.image Subtype.val
  filter_upwards [eventually_im_mem_Ioo_of_finset E] with h hh x hx
  let emb : ↥(rectPoles h) ↪ stripPoles :=
    ⟨fun z ↦ ⟨z.val, by
      have hz := (finite_rectanglePoles (t₁ := h.1) (t₂ := h.2) hf hσ₁ hσ₂).mem_toFinset.mp z.property
      exact ⟨hz.1, hz.2.2⟩⟩,
      fun a b hab ↦ Subtype.ext (Subtype.mk.inj hab)⟩
  let s : Finset stripPoles := (rectPoles h).attach.map emb
  have hs_sub : s₀ ⊆ s := by
    intro z hz
    have hzE : z.val ∈ E := Finset.mem_image_of_mem Subtype.val hz
    have hzrect : z.val ∈ rectPoles h :=
      (finite_rectanglePoles (t₁ := h.1) (t₂ := h.2) hf hσ₁ hσ₂).mem_toFinset.mpr
        ⟨z.property.1, hh z.val hzE, z.property.2⟩
    refine Finset.mem_map.mpr ⟨⟨z.val, hzrect⟩, Finset.mem_attach _ _, ?_⟩
    exact Subtype.ext rfl
  let g (z : stripPoles) : ℂ := if assign z.val = v then term z.val x else 0
  have hg_norm (z : stripPoles) : ‖g z‖ ≤ M z := by
    dsimp only [g]
    split_ifs
    · exact hbound z x hx
    · rw [norm_zero]; exact hM0 z
  have hg_summable : Summable g := Summable.of_norm_bounded hM hg_norm
  have hpart : partialSum h x = ∑ z ∈ s, g z := by
    dsimp only [partialSum, s, g]
    rw [Finset.sum_map]
    have hcongr : ∀ z : ↥(rectPoles h),
        (if assign (emb z).val = v then term (emb z).val x else 0) =
          (if assign z.val = v then term z.val x else 0) := fun _ ↦ rfl
    simp_rw [hcongr]
    rw [Finset.sum_attach (rectPoles h) (fun z ↦ if assign z = v then term z x else 0),
      ← Finset.sum_filter]
  have hfin_g : Summable (fun z : stripPoles ↦ if z ∈ s then g z else 0) :=
    summable_of_ne_finset_zero (s := s) fun z hz ↦ ite_eq_right hz
  have hcompl_g : Summable (fun z : stripPoles ↦ if z ∉ s then g z else 0) :=
    Summable.of_norm_bounded hM fun z ↦ by
      by_cases hz : z ∈ s <;> simp [hz, hg_norm z, hM0 z]
  have hsplit_g : limit x = (∑ z ∈ s, g z) + ∑' z : stripPoles, if z ∉ s then g z else 0 := by
    change (∑' z : stripPoles, g z) = _
    have hsum_eq : (∑' z : stripPoles, if z ∈ s then g z else 0) = ∑ z ∈ s, g z := by
      rw [tsum_eq_sum (s := s) (fun z hz ↦ ite_eq_right hz)]
      exact Finset.sum_congr rfl fun z hz ↦ ite_eq_left hz
    rw [← hsum_eq, ← hfin_g.tsum_add hcompl_g]
    congr 1
    ext z
    by_cases hz : z ∈ s <;> simp [hz]
  have hcompl_M : Summable (fun z : stripPoles ↦ if z ∉ s then M z else 0) :=
    hM.of_nonneg_of_le (fun z ↦ by by_cases hz : z ∈ s <;> simp [hz, hM0 z])
      (fun z ↦ by by_cases hz : z ∈ s <;> simp [hz, hM0 z])
  rw [dist_eq_norm, hpart, hsplit_g, add_sub_cancel_left]
  calc
    ‖∑' z : stripPoles, if z ∉ s then g z else 0‖
      ≤ ∑' z : stripPoles, ‖if z ∉ s then g z else 0‖ := norm_tsum_le_tsum_norm hcompl_g.norm
    _ ≤ ∑' z : stripPoles, if z ∉ s then M z else 0 := by
        refine hcompl_g.norm.tsum_le_tsum (fun z ↦ ?_) hcompl_M
        by_cases hz : z ∈ s <;> simp [hz, hg_norm z]
    _ < ε := htsum_tail s hs_sub

/-! ## Uniform pole discreteness over a single rational prime -/

/-- A finite union of translates of a single periodic lattice `ω · ℤ` in `ℝ` is uniformly
discrete. -/
private theorem uniformly_discrete_finite_union_periodic {ι : Type*} [Fintype ι]
    {ω : ℝ} (hω : 0 < ω) (shift : ι → ℝ) :
    ∃ δ > (0 : ℝ), ∀ (i j : ι) (m n : ℤ),
      ((m : ℝ) * ω + shift i) ≠ ((n : ℝ) * ω + shift j) →
      δ ≤ |((m : ℝ) * ω + shift i) - ((n : ℝ) * ω + shift j)| := by
  classical
  let rem (p : ι × ι) : ℝ :=
    (shift p.1 - shift p.2) - (⌊(shift p.1 - shift p.2) / ω⌋ : ℝ) * ω
  have hrem_mem (p : ι × ι) : rem p ∈ Ico 0 ω := by
    have hfl := Int.floor_le ((shift p.1 - shift p.2) / ω)
    have hlt := Int.lt_floor_add_one ((shift p.1 - shift p.2) / ω)
    constructor
    · dsimp [rem]
      have := (le_div_iff₀ hω).mp hfl
      linarith
    · dsimp [rem]
      have := (div_lt_iff₀ hω).mp hlt
      linarith
  let gap (p : ι × ι) : ℝ := if rem p = 0 then ω else min (rem p) (ω - rem p)
  have hgap_pos (p : ι × ι) : 0 < gap p := by
    dsimp [gap]
    split_ifs with h0
    · exact hω
    · have hm := hrem_mem p
      exact lt_min (lt_of_le_of_ne hm.1 (Ne.symm h0)) (sub_pos.mpr hm.2)
  let G : Finset ℝ := insert ω (Finset.univ.image gap)
  have hGne : G.Nonempty := ⟨ω, Finset.mem_insert_self _ _⟩
  let δ : ℝ := G.min' hGne
  have hδ_pos : 0 < δ := by
    rw [Finset.lt_min'_iff]
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact hω
    · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hx'
      exact hgap_pos p
  refine ⟨δ, hδ_pos, fun i j m n hne ↦ ?_⟩
  let k : ℤ := m - n + ⌊(shift i - shift j) / ω⌋
  have hdiff : ((m : ℝ) * ω + shift i) - ((n : ℝ) * ω + shift j) = (k : ℝ) * ω + rem (i, j) := by
    dsimp [k, rem]
    push_cast
    ring
  rw [hdiff]
  by_cases h0 : rem (i, j) = 0
  · rw [h0, add_zero]
    have hk0 : k ≠ 0 := by
      intro hk0
      apply hne
      have hsub0 : ((m : ℝ) * ω + shift i) - ((n : ℝ) * ω + shift j) = 0 := by
        rw [hdiff, hk0, h0]
        simp
      exact sub_eq_zero.mp hsub0
    have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by
      have : (1 : ℤ) ≤ |k| := Int.one_le_abs hk0
      exact_mod_cast this
    have hδw : δ ≤ ω := Finset.min'_le G ω (Finset.mem_insert_self _ _)
    rw [abs_mul, abs_of_pos hω]
    nlinarith
  · have hδg : δ ≤ min (rem (i, j)) (ω - rem (i, j)) := by
      have hmem : gap (i, j) ∈ G :=
        Finset.mem_insert_of_mem (Finset.mem_image_of_mem gap (Finset.mem_univ _))
      have hle := Finset.min'_le G (gap (i, j)) hmem
      simpa [gap, h0] using hle
    have hm := hrem_mem (i, j)
    have hrem_pos : 0 < rem (i, j) := lt_of_le_of_ne hm.1 (Ne.symm h0)
    have hgap_le : min (rem (i, j)) (ω - rem (i, j)) ≤ |(k : ℝ) * ω + rem (i, j)| := by
      by_cases hk : 0 ≤ k
      · have hk' : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        have hpos : 0 ≤ (k : ℝ) * ω + rem (i, j) := by nlinarith
        rw [abs_of_nonneg hpos]
        exact (min_le_left _ _).trans (by nlinarith)
      · have hk' : (k : ℝ) ≤ -1 := by
          have : k ≤ -1 := by omega
          exact_mod_cast this
        have hneg : (k : ℝ) * ω + rem (i, j) ≤ 0 := by nlinarith [hm.2]
        rw [abs_of_nonpos hneg]
        exact (min_le_right _ _).trans (by nlinarith)
    exact hδg.trans hgap_le

/-- Adding a finite set to a uniformly discrete set in `ℂ` preserves uniform discreteness. -/
private theorem uniformly_discrete_union_finite {A B : Set ℂ}
    (hA : A.Finite) (hB : ∃ δ > (0 : ℝ), ∀ x ∈ B, ∀ y ∈ B, x ≠ y → δ ≤ ‖x - y‖) :
    ∃ δ > (0 : ℝ), ∀ x ∈ A ∪ B, ∀ y ∈ A ∪ B, x ≠ y → δ ≤ ‖x - y‖ := by
  classical
  obtain ⟨δB, hδB, hBsep⟩ := hB
  let AF : Finset ℂ := hA.toFinset
  have hcross (a : ℂ) : ∃ d > (0 : ℝ), ∀ b ∈ B, a ≠ b → d ≤ ‖a - b‖ := by
    by_cases hnear : ∃ b ∈ B, ‖a - b‖ < δB / 2
    · obtain ⟨b₀, hb₀, hlt⟩ := hnear
      by_cases hab : a = b₀
      · subst hab
        refine ⟨δB, hδB, fun b hb hne ↦ hBsep a hb₀ b hb hne⟩
      · refine ⟨min ‖a - b₀‖ (δB / 2), lt_min (norm_pos_iff.mpr (sub_ne_zero.mpr hab))
            (half_pos hδB), fun b hb hne ↦ ?_⟩
        by_cases hbb : b = b₀
        · subst hbb; exact min_le_left _ _
        · have htri := hBsep b₀ hb₀ b hb (Ne.symm hbb)
          have hsub : ‖b₀ - b‖ ≤ ‖a - b₀‖ + ‖a - b‖ := by
            calc ‖b₀ - b‖ = ‖(b₀ - a) + (a - b)‖ := by ring_nf
              _ ≤ ‖b₀ - a‖ + ‖a - b‖ := norm_add_le _ _
              _ = ‖a - b₀‖ + ‖a - b‖ := by rw [norm_sub_rev]
          exact (min_le_right _ _).trans (by linarith)
    · push Not at hnear
      exact ⟨δB / 2, half_pos hδB, fun b hb _ ↦ hnear b hb⟩
  choose dA hdA hdA_le using hcross
  let pairDists : Finset ℝ :=
    ((AF ×ˢ AF).filter (fun p ↦ p.1 ≠ p.2)).image (fun p ↦ ‖p.1 - p.2‖)
  let crossDists : Finset ℝ := AF.image dA
  let allDists : Finset ℝ := insert δB (pairDists ∪ crossDists)
  have hallNe : allDists.Nonempty := ⟨δB, Finset.mem_insert_self _ _⟩
  let δ : ℝ := allDists.min' hallNe
  have hδ_pos : 0 < δ := by
    rw [Finset.lt_min'_iff]
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr'
    · exact hδB
    · rcases Finset.mem_union.mp hr' with hp | hc
      · obtain ⟨p, hp', rfl⟩ := Finset.mem_image.mp hp
        exact norm_pos_iff.mpr (sub_ne_zero.mpr (Finset.mem_filter.mp hp').2)
      · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hc
        exact hdA a
  refine ⟨δ, hδ_pos, fun x hx y hy hne ↦ ?_⟩
  rcases hx with hxA | hxB <;> rcases hy with hyA | hyB
  · have hmem : ‖x - y‖ ∈ allDists :=
      Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨hA.mem_toFinset.mpr hxA, hA.mem_toFinset.mpr hyA⟩, hne⟩, rfl⟩))
    exact Finset.min'_le _ _ hmem
  · have hmem : dA x ∈ allDists :=
      Finset.mem_insert_of_mem (Finset.mem_union_right _
        (Finset.mem_image_of_mem dA (hA.mem_toFinset.mpr hxA)))
    exact (Finset.min'_le _ _ hmem).trans (hdA_le x y hyB hne)
  · have hmem : dA y ∈ allDists :=
      Finset.mem_insert_of_mem (Finset.mem_union_right _
        (Finset.mem_image_of_mem dA (hA.mem_toFinset.mpr hyA)))
    rw [norm_sub_rev]
    exact (Finset.min'_le _ _ hmem).trans (hdA_le y x hxB hne.symm)
  · exact (Finset.min'_le _ _ (Finset.mem_insert_self _ _)).trans (hBsep x hxB y hyB hne)

/-- Paper: Theorem 7.1.2.3, pp. 317–323. If every finite place in `S` lies over the same rational
prime (including `S = ∅`, a single finite place, or any single-prime fiber `S_p`), then all poles
of `sLocalRhoFactor (chart(χ) ·)` in `Re a ∈ [-A, 1]` are uniformly discrete, for every unitary
S-local character `χ` (including characters of infinite order). -/
theorem sLocalStripPoles_uniformly_discrete_of_same_prime (χ : PontryaginDual Jₛ) (A : ℝ)
    (hsame : ∀ v w : S, v.val.under (𝓞 ℚ) = w.val.under (𝓞 ℚ)) :
    let P := {a : ℂ | a.re ∈ Icc (-A) 1 ∧
      meromorphicOrderAt (fun z ↦ sLocalRhoFactor (chart(χ) z)) a < 0}
    ∃ δ > (0 : ℝ), ∀ a ∈ P, ∀ b ∈ P, a ≠ b → δ ≤ ‖a - b‖ := by
  classical
  intro P
  let P_arch : Set ℂ := {a : ℂ | a.re ∈ Icc (-A) 1 ∧
    ∃ w : InfinitePlace F, sLocalPoleContributes χ (Sum.inl w) a}
  let P_fin : Set ℂ := {a : ℂ | ∃ v : S, sLocalPoleContributes χ (Sum.inr v) a}
  have hPsub : P ⊆ P_arch ∪ P_fin := by
    intro a ⟨hre, hord⟩
    obtain ⟨w | v, hv⟩ := (sLocalPoleContributes_exists_iff χ a).mp hord
    · exact Or.inl ⟨hre, w, hv⟩
    · exact Or.inr ⟨v, hv⟩
  have hfin_disc : ∃ δ > (0 : ℝ), ∀ a ∈ P_fin, ∀ b ∈ P_fin, a ≠ b → δ ≤ ‖a - b‖ := by
    by_cases hSne : S.Nonempty
    · let v₀ : S := ⟨hSne.choose, hSne.choose_spec⟩
      obtain ⟨ℓ, hℓ, hv₀P, _, _, _⟩ := finitePlace_absNorm_eq_prime_pow v₀.val
      have hℓ_gt : (1 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ.one_lt
      have hlogℓ : 0 < Real.log (ℓ : ℝ) := Real.log_pos hℓ_gt
      have hf_exists (v : S) : ∃ f : ℕ, 0 < f ∧ v.val.asIdeal.absNorm = ℓ ^ f := by
        obtain ⟨ℓ', hℓ', hvP, f, hf, hvN⟩ := finitePlace_absNorm_eq_prime_pow v.val
        have hunder : v.val.asIdeal.under ℤ = v₀.val.asIdeal.under ℤ := by
          have h := congrArg (fun p : HeightOneSpectrum (𝓞 ℚ) ↦ p.asIdeal.under ℤ) (hsame v v₀)
          simpa [HeightOneSpectrum.under, Ideal.under_under] using h
        have hspan : Ideal.span {(ℓ' : ℤ)} = Ideal.span {(ℓ : ℤ)} := by
          rw [← hvP, hunder, hv₀P]
        have hdvd₁ : (ℓ : ℤ) ∣ (ℓ' : ℤ) :=
          Ideal.mem_span_singleton.mp (hspan ▸ Ideal.subset_span (Set.mem_singleton _))
        have hll : ℓ' = ℓ := (Nat.prime_dvd_prime_iff_eq hℓ hℓ').mp (Int.natCast_dvd_natCast.mp hdvd₁) |>.symm
        subst hll
        exact ⟨f, hf, hvN⟩
      choose deg hdeg_pos hdeg_eq using hf_exists
      let L : ℕ := ∏ v : S, deg v
      have hL_pos : 0 < L := Finset.prod_pos fun v _ ↦ hdeg_pos v
      let ω : ℝ := 2 * Real.pi / ((L : ℝ) * Real.log (ℓ : ℝ))
      have hω_pos : 0 < ω := by positivity
      let shift (v : S) : ℝ :=
        if h : ∃ a : ℂ, sLocalPoleContributes χ (Sum.inr v) a then -h.choose_spec.choose_spec.choose
        else 0
      obtain ⟨δ, hδ, hsep⟩ := uniformly_discrete_finite_union_periodic hω_pos shift
      refine ⟨δ, hδ, fun a ha b hb hne ↦ ?_⟩
      have hcoord (z : ℂ) (hz : z ∈ P_fin) :
          ∃ (v : S) (k : ℤ), z = (((k : ℝ) * ω + shift v : ℝ) : ℂ) * Complex.I := by
        obtain ⟨v, hv⟩ := hz
        have hex : ∃ a : ℂ, sLocalPoleContributes χ (Sum.inr v) a := ⟨z, hv⟩
        let a₀ : ℂ := hex.choose
        have ha₀ : sLocalPoleContributes χ (Sum.inr v) a₀ := hex.choose_spec
        let m₀ : ℤ := ha₀.choose
        let t₀ : ℝ := ha₀.choose_spec.choose
        have ht₀_spec := ha₀.choose_spec.choose_spec
        have hshift_eq : shift v = -t₀ := dite_eq_left hex
        obtain ⟨d, hd⟩ := sLocalPoleContributes_finite_sub χ v ha₀ hv
        have hdvd : deg v ∣ L := Finset.dvd_prod_of_mem deg (Finset.mem_univ v)
        obtain ⟨q, hq⟩ := hdvd
        have hperiod : 2 * Real.pi / Real.log (v.val.asIdeal.absNorm : ℝ) = (q : ℝ) * ω := by
          dsimp [ω]
          rw [hdeg_eq v, Nat.cast_pow, Real.log_pow, hq]
          have hdeg0 : (deg v : ℝ) ≠ 0 := by exact_mod_cast (hdeg_pos v).ne'
          have hq0 : (q : ℝ) ≠ 0 := by
            have : q ≠ 0 := by rintro rfl; simp at hq; omega
            exact_mod_cast this
          have hlog0 : Real.log (ℓ : ℝ) ≠ 0 := hlogℓ.ne'
          push_cast
          field_simp [hdeg0, hq0, hlog0]
        refine ⟨v, (m₀ + d) * (q : ℤ), ?_⟩
        have ha₀_eq :
            a₀ = (((m₀ : ℝ) * (2 * Real.pi / Real.log (v.val.asIdeal.absNorm : ℝ)) - t₀ : ℝ) : ℂ) *
              Complex.I := ht₀_spec.2.2
        have hz_eq : z = a₀ + (z - a₀) := by ring
        rw [hz_eq, hd, ha₀_eq, hperiod, hshift_eq]
        push_cast
        ring
      obtain ⟨v, k₁, rfl⟩ := hcoord a ha
      obtain ⟨w, k₂, rfl⟩ := hcoord b hb
      have hne' : (k₁ : ℝ) * ω + shift v ≠ (k₂ : ℝ) * ω + shift w := by
        intro heq
        apply hne
        rw [heq]
      have hnorm : ‖(((k₁ : ℝ) * ω + shift v : ℝ) : ℂ) * Complex.I -
          (((k₂ : ℝ) * ω + shift w : ℝ) : ℂ) * Complex.I‖ =
          |((k₁ : ℝ) * ω + shift v) - ((k₂ : ℝ) * ω + shift w)| := by
        rw [← sub_mul, norm_mul, Complex.norm_I, mul_one, ← Complex.ofReal_sub,
          Complex.norm_real, Real.norm_eq_abs]
      rw [hnorm]
      exact hsep v w k₁ k₂ hne'
    · refine ⟨1, zero_lt_one, fun a ha _ _ _ ↦ ?_⟩
      obtain ⟨v, _⟩ := ha
      exact (hSne ⟨v.val, v.property⟩).elim
  obtain ⟨δ, hδ, hsep⟩ :=
    uniformly_discrete_union_finite (sLocalPoleContributes_archimedean_finite_in_strip χ A) hfin_disc
  exact ⟨δ, hδ, fun a ha b hb hne ↦ hsep a (hPsub ha) b (hPsub hb) hne⟩

/-! ## Exact arithmetic criterion on a pole lattice (#7279) -/

/-- The shifted inverse-square sequence `(1 + |m|)⁻²` is summable over `ℤ`. -/
private theorem summable_inv_one_add_abs_sq_int :
    Summable (fun m : ℤ ↦ ((1 + |(m : ℝ)|) ^ 2)⁻¹) := by
  have hnat : Summable (fun n : ℕ ↦ ((1 + (n : ℝ)) ^ 2)⁻¹) := by
    have h := (Real.summable_one_div_nat_pow.mpr (show 1 < 2 by norm_num)).comp_injective
      Nat.succ_injective
    refine h.congr fun n ↦ ?_
    simp [add_comm]
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨?_, ?_⟩
  · exact hnat.congr fun n ↦ by simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
  · exact hnat.congr fun n ↦ by simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]

open Classical in
/-- Paper: Theorem 7.1.2.3, pp. 318, 322–323, and the Gaussian-field obstruction in #7279.
For any sequence of complex denominators `D : ℤ → ℂ`, the quotients `b m / D m` (with division
by zero totalized to zero) are summable for every rapidly decreasing sequence `b : ℤ → ℂ` if and
only if `D` satisfies an inverse-polynomial lower bound on its nonzero entries. -/
theorem rapidDecay_div_summable_iff_polyLowerBound (D : ℤ → ℂ) :
    (∀ b : ℤ → ℂ, (∀ k : ℕ, ∃ C : ℝ, ∀ m : ℤ, (1 + |(m : ℝ)|) ^ k * ‖b m‖ ≤ C) →
      Summable (fun m : ℤ ↦ b m / D m)) ↔
    ∃ (c : ℝ) (d : ℕ), 0 < c ∧ ∀ m : ℤ, D m ≠ 0 → c / (1 + |(m : ℝ)|) ^ d ≤ ‖D m‖ := by
  constructor
  · intro hsum
    by_contra hno
    have hstep : ∀ (n M : ℕ), ∃ m : ℤ, M < m.natAbs ∧ D m ≠ 0 ∧
        ‖D m‖ < 1 / (1 + |(m : ℝ)|) ^ n := by
      intro n M
      by_contra hnone
      push Not at hnone
      let box : Finset ℤ := (Finset.Icc (-(M : ℤ)) (M : ℤ)).filter (fun m ↦ D m ≠ 0)
      let norms : Finset ℝ := insert (1 : ℝ) (box.image (fun m ↦ ‖D m‖))
      have hnormsNe : norms.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
      let c : ℝ := norms.min' hnormsNe
      have hc_pos : 0 < c := by
        dsimp only [c]
        rw [Finset.lt_min'_iff]
        intro r hr
        rcases Finset.mem_insert.mp hr with rfl | hr'
        · exact zero_lt_one
        · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hr'
          exact norm_pos_iff.mpr (Finset.mem_filter.mp hm).2
      have hc_le1 : c ≤ 1 := Finset.min'_le norms 1 (Finset.mem_insert_self _ _)
      apply hno
      refine ⟨c, n, hc_pos, fun m hm ↦ ?_⟩
      by_cases hM : M < m.natAbs
      · exact (div_le_div_of_nonneg_right hc_le1 (by positivity)).trans (hnone m hM hm)
      · have hm_box : m ∈ box := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ?_, hm⟩
          have : m.natAbs ≤ M := not_lt.mp hM
          omega
        have hc_leD : c ≤ ‖D m‖ :=
          Finset.min'_le norms ‖D m‖
            (Finset.mem_insert_of_mem (Finset.mem_image_of_mem (fun m ↦ ‖D m‖) hm_box))
        have hpow_ge : (1 : ℝ) ≤ (1 + |(m : ℝ)|) ^ n :=
          one_le_pow₀ (by linarith [abs_nonneg (m : ℝ)])
        exact (div_le_self hc_pos.le hpow_ge).trans hc_leD
    choose pick hpick_gt hpick_ne hpick_lt using hstep
    let seq : ℕ → ℤ := Nat.rec (pick 0 0) (fun j prev ↦ pick (j + 1) prev.natAbs)
    have hseq_ne (j : ℕ) : D (seq j) ≠ 0 := by
      cases j with
      | zero => exact hpick_ne 0 0
      | succ j => exact hpick_ne (j + 1) (seq j).natAbs
    have hseq_lt (j : ℕ) : ‖D (seq j)‖ < 1 / (1 + |(Int.cast (seq j) : ℝ)|) ^ j := by
      cases j with
      | zero => exact hpick_lt 0 0
      | succ j => exact hpick_lt (j + 1) (seq j).natAbs
    have hseq_mono : StrictMono (fun j : ℕ ↦ (seq j).natAbs) := by
      refine strictMono_nat_of_lt_succ fun j ↦ ?_
      exact hpick_gt (j + 1) (seq j).natAbs
    have hseq_inj : Injective seq := fun i j hij ↦
      hseq_mono.injective (congrArg Int.natAbs hij)
    let b : ℤ → ℂ := Set.indicator (Set.range seq) D
    have hb_at (j : ℕ) : b (seq j) = D (seq j) :=
      Set.indicator_of_mem (Set.mem_range_self j) D
    have hb_rapid : ∀ k : ℕ, ∃ C : ℝ, ∀ m : ℤ, (1 + |(m : ℝ)|) ^ k * ‖b m‖ ≤ C := by
      intro k
      let C₀ : ℝ := ∑ j ∈ Finset.range k, (1 + |(Int.cast (seq j) : ℝ)|) ^ k * ‖D (seq j)‖
      refine ⟨1 + C₀, fun m ↦ ?_⟩
      have hC₀_nn : 0 ≤ C₀ := Finset.sum_nonneg fun j _ ↦ by positivity
      rcases Classical.em (m ∈ Set.range seq) with ⟨j, rfl⟩ | hex
      · rw [hb_at j]
        by_cases hjk : j < k
        · have hterm : (1 + |(Int.cast (seq j) : ℝ)|) ^ k * ‖D (seq j)‖ ≤ C₀ :=
            Finset.single_le_sum (f := fun i ↦ (1 + |(Int.cast (seq i) : ℝ)|) ^ k * ‖D (seq i)‖)
              (fun i _ ↦ by positivity) (Finset.mem_range.mpr hjk)
          linarith
        · have hkj : k ≤ j := not_lt.mp hjk
          have hbase : (1 : ℝ) ≤ 1 + |(Int.cast (seq j) : ℝ)| := by
            linarith [abs_nonneg (Int.cast (seq j) : ℝ)]
          have hpow : (1 + |(Int.cast (seq j) : ℝ)|) ^ k ≤ (1 + |(Int.cast (seq j) : ℝ)|) ^ j :=
            pow_le_pow_right₀ hbase hkj
          have hle1 : (1 + |(Int.cast (seq j) : ℝ)|) ^ k * ‖D (seq j)‖ ≤ 1 := by
            calc
              (1 + |(Int.cast (seq j) : ℝ)|) ^ k * ‖D (seq j)‖
                ≤ (1 + |(Int.cast (seq j) : ℝ)|) ^ j * (1 / (1 + |(Int.cast (seq j) : ℝ)|) ^ j) :=
                  mul_le_mul hpow (hseq_lt j).le (norm_nonneg _) (by positivity)
              _ = 1 := by
                  have hpos : (0 : ℝ) < (1 + |(Int.cast (seq j) : ℝ)|) ^ j := by positivity
                  field_simp [hpos.ne']
          linarith
      · have hb0 : b m = 0 := Set.indicator_of_notMem hex D
        rw [hb0, norm_zero, mul_zero]
        linarith
    have hs : Summable (fun m : ℤ ↦ b m / D m) := hsum b hb_rapid
    have hcomp : Tendsto (fun j : ℕ ↦ b (seq j) / D (seq j)) atTop (𝓝 0) :=
      hs.tendsto_cofinite_zero.comp (Nat.cofinite_eq_atTop ▸ hseq_inj.tendsto_cofinite)
    have hone : Tendsto (fun j : ℕ ↦ b (seq j) / D (seq j)) atTop (𝓝 1) :=
      tendsto_const_nhds.congr fun j ↦ (by rw [hb_at j, div_self (hseq_ne j)] : (1 : ℂ) = _)
    exact one_ne_zero (tendsto_nhds_unique hone hcomp)
  · rintro ⟨c, d, hc, hD⟩ b hb
    obtain ⟨C, hC⟩ := hb (d + 2)
    have hC0 : 0 ≤ C := (mul_nonneg (by positivity) (norm_nonneg (b 0))).trans (hC 0)
    refine Summable.of_norm_bounded (summable_inv_one_add_abs_sq_int.mul_left (C / c)) fun m ↦ ?_
    by_cases hm : D m = 0
    · rw [hm, div_zero, norm_zero]
      positivity
    · have hbase : (0 : ℝ) < 1 + |(m : ℝ)| := by linarith [abs_nonneg (m : ℝ)]
      have hDm : c / (1 + |(m : ℝ)|) ^ d ≤ ‖D m‖ := hD m hm
      have hDm_pos : 0 < ‖D m‖ := norm_pos_iff.mpr hm
      have hbm : ‖b m‖ ≤ C / (1 + |(m : ℝ)|) ^ (d + 2) :=
        (le_div_iff₀ (by positivity)).mpr (by rw [mul_comm]; exact hC m)
      rw [norm_div]
      calc
        ‖b m‖ / ‖D m‖
          ≤ (C / (1 + |(m : ℝ)|) ^ (d + 2)) / (c / (1 + |(m : ℝ)|) ^ d) :=
            div_le_div₀ (by positivity) hbm (by positivity) hDm
        _ = (C / c) * ((1 + |(m : ℝ)|) ^ 2)⁻¹ := by
            rw [pow_add]
            field_simp [hc.ne', hbase.ne']

/-! # Theorem 7.1.2.3 under cross-prime separation (#7279)

The rest of this file proves the separately summed expansion at a nonpolar edge under cross-prime
separation, its converse, and the cases in which separation holds (see the module docstring).
The helpers that use no declaration of this file are in `Sec1a_Separation.lean`,
`Sec1a_ClearedDecay.lean`, `Sec1a_Contour.lean`, `Sec1a_Converse.lean` and five `ForMathlib`
files. Only this file and those helper files import them. -/

section SeparatePlace

local notation "ρ(" χ ")" => fun z : ℂ ↦ sLocalRhoFactor (chart(χ) z)
local notation "Z(" χ ", " f ")" => fun z : ℂ ↦ sLocalIdelicZFunction f (chart(χ) z)
local notation "θ(" χ ")" => sLocalHomogeneousAdelicTheta F S (sLocalNormOneQuotientMeasure F S)
  (ContinuousMonoidHom.comp χ (⟨(normₛ).ker.subtype, continuous_subtype_val⟩ : (normₛ).ker →ₜ* Jₛ))

/-! ## Cross-prime separation and its Diophantine form -/

/-- Reconstruction: Cross-prime separation of the pole lattices. At every pole contributed by a
finite place `v ∈ S`, the reciprocal local factor of a place `w ∈ S` over a different rational
prime is either zero or bounded below by an inverse polynomial in the height of the pole.
It is reconstructed from the obstruction of ERRATA I210; by
`sLocalHomogeneousAdelicTheta_nonpolarSeparatePlaceExpansionFor_iff_separation` it is equivalent
to the separately summed expansion at a nonpolar edge. -/
def SLocalCrossPrimeSeparation (χ : PontryaginDual Jₛ) : Prop :=
  ∀ v w : S, v.val.under (𝓞 ℚ) ≠ w.val.under (𝓞 ℚ) →
    ∃ (c : ℝ) (d : ℕ), 0 < c ∧ ∀ a : ℂ, sLocalPoleContributes χ (Sum.inr v) a →
      (finiteLocalTateFactor w.val (sLocalFiniteRestriction w (chart(χ) a)))⁻¹ ≠ 0 →
      c / (1 + ‖a‖) ^ d ≤
        ‖(finiteLocalTateFactor w.val (sLocalFiniteRestriction w (chart(χ) a)))⁻¹‖

/-- Paper: Lemma 7.1.2.2(2), p. 317. A finite place contributes the pole `a` exactly when
it is unramified and `χ_v(π_v) q_v^{-a} = 1`. -/
theorem sLocalPoleContributes_finite_iff_phase (χ : PontryaginDual Jₛ) (v : S) (a : ℂ) :
    sLocalPoleContributes χ (Sum.inr v) a ↔ SLocalUnramifiedAt χ v ∧
      sLocalUniformizerPhase χ v * ((v.val.asIdeal.absNorm : ℕ) : ℂ) ^ (-a) = 1 := by
  rw [sLocalPoleContributes_finite_iff_tateFactor]
  obtain ⟨π, hπ, h⟩ := sLocalRhoFactor_poles_iff_finite χ v
  rw [(h a).2.1]
  refine and_congr_right fun hU ↦ ?_
  rw [sLocalFiniteRestriction_eq_phase χ v hU π hπ, hπ, ofReal_inv_natCast_cpow]

/-- Paper: Theorem 7.1.2.3, pp. 317–323. Separation is vacuous when all finite places of `S` lie
over one rational prime.
Reconstruction: The single-prime case of `SLocalCrossPrimeSeparation` (#7279). -/
theorem sLocalCrossPrimeSeparation_of_same_prime (χ : PontryaginDual Jₛ)
    (hsame : ∀ v w : S, v.val.under (𝓞 ℚ) = w.val.under (𝓞 ℚ)) :
    SLocalCrossPrimeSeparation χ :=
  fun v w hne ↦ absurd (hsame v w) hne

/-! ### The local Tate factor along the chart -/

/-- The local Tate factor of `w` along the norm-twist chart of `χ`. -/
private def tateAt (χ : PontryaginDual Jₛ) (w : S) (z : ℂ) : ℂ :=
  finiteLocalTateFactor w.val (sLocalFiniteRestriction w (chart(χ) z))

open Classical in
/-- The reciprocal local Euler factor of `w` along the chart (one when ramified). -/
private def eulerAt (χ : PontryaginDual Jₛ) (w : S) (z : ℂ) : ℂ :=
  if SLocalUnramifiedAt χ w then
    1 - sLocalUniformizerPhase χ w * ((w.val.asIdeal.absNorm : ℕ) : ℂ) ^ (-z) else 1

/-- The restricted character at a finite place is a unitary chart of the local field. -/
private theorem exists_unitary_finite_chart (χ : PontryaginDual Jₛ) (v : S) :
    ∃ η : PontryaginDual (v.val.adicCompletion F)ˣ, ∀ z : ℂ,
      sLocalFiniteRestriction v (chart(χ) z) =
        quasiCharacterNormTwist
          (Units.map nnNormHom.toMonoidHom : (v.val.adicCompletion F)ˣ →* ℝ≥0ˣ)
          (continuous_finiteLocalModule v.val)
          ((⟨Circle.coeHom, continuous_subtype_val⟩ : Circle →ₜ* ℂ).comp η) z := by
  let ψ := sLocalFiniteRestriction v (chart(χ) 0)
  have hψ (g : (v.val.adicCompletion F)ˣ) : ‖ψ g‖ = 1 := by
    change ‖((χ _ : Circle) : ℂ) * _ ^ (0 : ℂ)‖ = 1
    rw [Complex.cpow_zero, mul_one, Circle.norm_coe]
  let η : (v.val.adicCompletion F)ˣ →ₜ* Circle :=
    { toFun := fun g ↦ ⟨ψ g, mem_sphere_zero_iff_norm.mpr (hψ g)⟩
      map_one' := Circle.ext (map_one ψ)
      map_mul' := fun x y ↦ Circle.ext (map_mul ψ x y)
      continuous_toFun := Continuous.subtype_mk (map_continuous ψ) _ }
  refine ⟨η, fun z ↦ ?_⟩
  ext g
  rw [sLocalFiniteRestriction_chart_apply]
  rfl

/-- The local Tate factor along the chart is meromorphic in normal form. -/
private theorem meromorphicNFOn_tateAt (χ : PontryaginDual Jₛ) (w : S) :
    MeromorphicNFOn (tateAt χ w) univ := by
  obtain ⟨η, hη⟩ := exists_unitary_finite_chart χ w
  have h := (finiteLocalTateFactor_spec w.val).1 η
  have he : tateAt χ w = fun s ↦ finiteLocalTateFactor w.val (quasiCharacterNormTwist
      (Units.map nnNormHom.toMonoidHom : (w.val.adicCompletion F)ˣ →* ℝ≥0ˣ)
      (continuous_finiteLocalModule w.val)
      ((⟨Circle.coeHom, continuous_subtype_val⟩ : Circle →ₜ* ℂ).comp η) s) :=
    funext fun z ↦ congrArg _ (hη z)
  rw [he]
  exact h

/-- Poles of the local Tate factor along the chart. -/
private theorem meromorphicOrderAt_tateAt_neg_iff (χ : PontryaginDual Jₛ) (w : S) (a : ℂ) :
    meromorphicOrderAt (tateAt χ w) a < 0 ↔ SLocalUnramifiedAt χ w ∧
      sLocalUniformizerPhase χ w * ((w.val.asIdeal.absNorm : ℕ) : ℂ) ^ (-a) = 1 :=
  (sLocalPoleContributes_finite_iff_tateFactor χ w a).symm.trans
    (sLocalPoleContributes_finite_iff_phase χ w a)

/-- In the closed left half-plane the local Tate factor has order zero or minus one. -/
private theorem meromorphicOrderAt_tateAt_of_re_nonpos (χ : PontryaginDual Jₛ) (w : S) {a : ℂ}
    (ha : a.re ≤ 0) :
    meromorphicOrderAt (tateAt χ w) a = 0 ∨ meromorphicOrderAt (tateAt χ w) a = -1 := by
  obtain ⟨π, hπ, h⟩ := sLocalRhoFactor_poles_iff_finite χ w
  exact (h a).2.2.2 ha

open Classical in
/-- The reciprocal Euler factor vanishes exactly at the poles of the local Tate factor. -/
private theorem eulerAt_eq_zero_iff (χ : PontryaginDual Jₛ) (w : S) (a : ℂ) :
    eulerAt χ w a = 0 ↔ SLocalUnramifiedAt χ w ∧
      sLocalUniformizerPhase χ w * ((w.val.asIdeal.absNorm : ℕ) : ℂ) ^ (-a) = 1 := by
  unfold eulerAt
  split_ifs with hU
  · rw [sub_eq_zero, eq_comm]
    exact ⟨fun h ↦ ⟨hU, h⟩, fun h ↦ h.2⟩
  · exact ⟨fun h ↦ absurd h one_ne_zero, fun h ↦ absurd h.1 hU⟩

open Classical in
/-- The reciprocal Euler factor as an exponential polynomial. -/
private theorem eulerAt_eq_exp (χ : PontryaginDual Jₛ) (w : S) :
    eulerAt χ w = fun z ↦ if SLocalUnramifiedAt χ w then
      1 - sLocalUniformizerPhase χ w *
        Complex.exp (-(Real.log (w.val.asIdeal.absNorm : ℕ) : ℂ) * z) else 1 := by
  funext z
  unfold eulerAt
  rw [natCast_cpow_neg_eq_exp (by have := HeightOneSpectrum.one_lt_absNorm w.val; omega)]

/-- The reciprocal Euler factor is entire. -/
private theorem analyticAt_eulerAt (χ : PontryaginDual Jₛ) (w : S) (a : ℂ) :
    AnalyticAt ℂ (eulerAt χ w) a := by
  rw [eulerAt_eq_exp]
  split_ifs
  · fun_prop
  · fun_prop

/-- `q ^ (n · 2π i / log q) = 1` for every integral power `q ^ k`. -/
private theorem cpow_period {q : ℕ} (hq : 1 < q) (k n : ℤ) :
    ((((q : ℝ) ^ k : ℝ)) : ℂ) ^ ((((n : ℝ) * (2 * Real.pi / Real.log q) : ℝ) : ℂ) * Complex.I)
      = 1 := by
  have hq0 : (0 : ℝ) < q := by positivity
  have hL : Real.log q ≠ 0 := (Real.log_pos (by exact_mod_cast hq)).ne'
  have hpos : (0 : ℝ) < (q : ℝ) ^ k := zpow_pos hq0 k
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hpos.ne'), ← Complex.ofReal_log hpos.le,
    Real.log_zpow]
  have : ((((k : ℝ) * Real.log q : ℝ)) : ℂ) *
      ((((n : ℝ) * (2 * Real.pi / Real.log q) : ℝ) : ℂ) * Complex.I) =
      ((k * n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    generalize Real.log q = L at hL ⊢
    have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL
    push_cast
    field_simp
  rw [this, Complex.exp_int_mul_two_pi_mul_I]

/-- The restricted character is periodic in the chart exponent, with period `2π i / log q_v`. -/
private theorem sLocalFiniteRestriction_add_period (χ : PontryaginDual Jₛ) (v : S) (z : ℂ)
    (n : ℤ) :
    sLocalFiniteRestriction v (chart(χ) (z + ((((n : ℝ) *
      (2 * Real.pi / Real.log ((v.val.asIdeal.absNorm : ℕ) : ℝ))) : ℝ) : ℂ) * Complex.I)) =
      sLocalFiniteRestriction v (chart(χ) z) := by
  ext g
  rw [sLocalFiniteRestriction_chart_apply, sLocalFiniteRestriction_chart_apply (z := z)]
  have hq := HeightOneSpectrum.one_lt_absNorm v.val
  have hg : ‖(g : v.val.adicCompletion F)‖ = ((v.val.asIdeal.absNorm : ℕ) : ℝ) ^
      (WithZero.log (Valued.v (g : v.val.adicCompletion F))) :=
    norm_adicCompletion_eq_zpow (F := F) v.val g.ne_zero
  have hg0 : ((‖(g : v.val.adicCompletion F)‖ : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast norm_ne_zero_iff.mpr g.ne_zero
  rw [Complex.cpow_add _ _ hg0, hg, cpow_period hq, mul_one]

/-- The local Tate factor is periodic along the chart. -/
private theorem tateAt_add_period (χ : PontryaginDual Jₛ) (w : S) (z : ℂ) (n : ℤ) :
    tateAt χ w (z + ((((n : ℝ) *
      (2 * Real.pi / Real.log ((w.val.asIdeal.absNorm : ℕ) : ℝ))) : ℝ) : ℂ) * Complex.I) =
      tateAt χ w z := by
  unfold tateAt
  rw [sLocalFiniteRestriction_add_period]

/-- The reciprocal Euler factor is periodic along the chart. -/
private theorem eulerAt_add_period (χ : PontryaginDual Jₛ) (w : S) (z : ℂ) (n : ℤ) :
    eulerAt χ w (z + ((((n : ℝ) *
      (2 * Real.pi / Real.log ((w.val.asIdeal.absNorm : ℕ) : ℝ))) : ℝ) : ℂ) * Complex.I) =
      eulerAt χ w z := by
  unfold eulerAt
  split_ifs
  · congr 2
    have hq := HeightOneSpectrum.one_lt_absNorm w.val
    have hq0 : ((w.val.asIdeal.absNorm : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : _ ≠ 0)
    rw [neg_add, Complex.cpow_add _ _ hq0]
    have hc : -(((((n : ℝ) * (2 * Real.pi / Real.log ((w.val.asIdeal.absNorm : ℕ) : ℝ))) : ℝ) :
        ℂ) * Complex.I) = (((((-n : ℤ) : ℝ) *
          (2 * Real.pi / Real.log ((w.val.asIdeal.absNorm : ℕ) : ℝ))) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    have h1 := cpow_period hq 1 (-n)
    rw [zpow_one, Complex.ofReal_natCast] at h1
    rw [hc, h1, mul_one]
  · rfl

/-- The product of the local Tate factor and the reciprocal Euler factor has order zero on the
imaginary axis. -/
private theorem meromorphicOrderAt_tateAt_mul_eulerAt (χ : PontryaginDual Jₛ) (w : S) {a : ℂ}
    (ha : a.re = 0) :
    meromorphicOrderAt (tateAt χ w * eulerAt χ w) a = 0 := by
  have hT := (meromorphicNFOn_tateAt χ w) (mem_univ a)
  have hE := analyticAt_eulerAt χ w a
  rw [meromorphicOrderAt_mul hT.meromorphicAt hE.meromorphicAt]
  rcases meromorphicOrderAt_tateAt_of_re_nonpos χ w ha.le with h0 | h1
  · rw [h0, zero_add, hE.meromorphicOrderAt_eq]
    have hne : eulerAt χ w a ≠ 0 := fun hz ↦ by
      have := (meromorphicOrderAt_tateAt_neg_iff χ w a).mpr ((eulerAt_eq_zero_iff χ w a).mp hz)
      rw [h0] at this
      exact lt_irrefl _ this
    rw [hE.analyticOrderAt_eq_zero.mpr hne]
    rfl
  · rw [h1, hE.meromorphicOrderAt_eq]
    have hneg : meromorphicOrderAt (tateAt χ w) a < 0 := by rw [h1]; decide
    obtain ⟨hU, hβ⟩ := (meromorphicOrderAt_tateAt_neg_iff χ w a).mp hneg
    have hz : eulerAt χ w a = 0 := (eulerAt_eq_zero_iff χ w a).mpr ⟨hU, hβ⟩
    have hLr : Real.log ((w.val.asIdeal.absNorm : ℕ) : ℝ) ≠ 0 := by
      have := HeightOneSpectrum.one_lt_absNorm w.val
      exact (Real.log_pos (by exact_mod_cast this)).ne'
    set L : ℂ := (Real.log (w.val.asIdeal.absNorm : ℕ) : ℂ)
    have hL : L ≠ 0 := Complex.ofReal_ne_zero.mpr hLr
    set β := sLocalUniformizerPhase χ w
    have hβ' : β * Complex.exp (-L * a) = 1 := by
      rwa [natCast_cpow_neg_eq_exp (by have := HeightOneSpectrum.one_lt_absNorm w.val; omega)]
        at hβ
    have hfun : eulerAt χ w = fun z ↦ 1 - β * Complex.exp (-L * z) := by
      rw [eulerAt_eq_exp]; funext z; simp only [hU, ↓reduceIte]; rfl
    have h1d : HasDerivAt (fun z : ℂ ↦ -L * z) (-L) a := by
      simpa using (hasDerivAt_id a).const_mul (-L)
    have hd : HasDerivAt (eulerAt χ w) (-(β * (Complex.exp (-L * a) * (-L)))) a := by
      rw [hfun]; exact (h1d.cexp.const_mul β).const_sub 1
    have hder : deriv (eulerAt χ w) a ≠ 0 := by
      rw [hd.deriv]
      have : -(β * (Complex.exp (-L * a) * (-L))) = L * (β * Complex.exp (-L * a)) := by ring
      rw [this, hβ', mul_one]
      exact hL
    rw [hE.analyticOrderAt_eq_one_of_zero_deriv_ne_zero hz hder]
    rfl

/-- On the imaginary axis away from its poles, the local Tate factor is nonzero. -/
private theorem tateAt_ne_zero (χ : PontryaginDual Jₛ) (w : S) {a : ℂ} (ha : a.re = 0)
    (hE : eulerAt χ w a ≠ 0) : tateAt χ w a ≠ 0 := by
  have hT := (meromorphicNFOn_tateAt χ w) (mem_univ a)
  apply hT.meromorphicOrderAt_eq_zero_iff.mp
  rcases meromorphicOrderAt_tateAt_of_re_nonpos χ w ha.le with h0 | h1
  · exact h0
  · have hneg : meromorphicOrderAt (tateAt χ w) a < 0 := by rw [h1]; decide
    exact absurd ((eulerAt_eq_zero_iff χ w a).mpr
      ((meromorphicOrderAt_tateAt_neg_iff χ w a).mp hneg)) hE

/-- At a pole on the imaginary axis the local Tate factor (in normal form) vanishes. -/
private theorem eulerAt_ne_zero_of_tateAt_inv_ne_zero (χ : PontryaginDual Jₛ) (w : S) {a : ℂ}
    (h : (tateAt χ w a)⁻¹ ≠ 0) : eulerAt χ w a ≠ 0 := by
  intro hz
  have hT := (meromorphicNFOn_tateAt χ w) (mem_univ a)
  have hneg := (meromorphicOrderAt_tateAt_neg_iff χ w a).mpr ((eulerAt_eq_zero_iff χ w a).mp hz)
  have h0 : tateAt χ w a = 0 := by
    by_contra hne
    have hne' := hT.meromorphicOrderAt_eq_zero_iff.mpr hne
    rw [hne'] at hneg
    exact lt_irrefl _ hneg
  exact h (by rw [h0, inv_zero])

/-- Bounds above and below for `tateAt * eulerAt` on the imaginary axis, by periodicity and
compactness of one period. -/
private theorem exists_bounds_tateAt_mul_eulerAt (χ : PontryaginDual Jₛ) (w : S) :
    ∃ m M : ℝ, 0 < m ∧ ∀ a : ℂ, a.re = 0 → eulerAt χ w a ≠ 0 →
      m ≤ ‖tateAt χ w a * eulerAt χ w a‖ ∧ ‖tateAt χ w a * eulerAt χ w a‖ ≤ M := by
  have hq := HeightOneSpectrum.one_lt_absNorm w.val
  set P : ℝ := 2 * Real.pi / Real.log ((w.val.asIdeal.absNorm : ℕ) : ℝ) with hPdef
  have hP : 0 < P := div_pos (by positivity) (Real.log_pos (by exact_mod_cast hq))
  let H := tateAt χ w * eulerAt χ w
  have hHmer : MeromorphicOn H univ := fun z _ ↦
    ((meromorphicNFOn_tateAt χ w) (mem_univ z)).meromorphicAt.mul
      (analyticAt_eulerAt χ w z).meromorphicAt
  let G := toMeromorphicNFOn H univ
  have hGan (y : ℝ) : AnalyticAt ℂ G ((y : ℂ) * Complex.I) ∧ G ((y : ℂ) * Complex.I) ≠ 0 := by
    have hre : ((y : ℂ) * Complex.I).re = 0 := by simp
    have hord := meromorphicOrderAt_tateAt_mul_eulerAt χ w hre
    have hm := hHmer _ (mem_univ ((y : ℂ) * Complex.I))
    have heq := toMeromorphicNFOn_eq_toMeromorphicNFAt_on_nhds hHmer
      (mem_univ ((y : ℂ) * Complex.I))
    refine ⟨?_, ?_⟩
    · exact (hm.meromorphicOrderAt_nonneg_iff_analyticAt_toMeromorphicNFAt.mp
        hord.symm.le).congr heq.symm
    · show toMeromorphicNFOn H univ _ ≠ 0
      rw [toMeromorphicNFOn_eq_toMeromorphicNFAt hHmer (mem_univ _)]
      exact hm.meromorphicOrderAt_eq_zero_iff_toMeromorphicNFAt_ne_zero.mp hord
  have hGH (a : ℂ) (ha : AnalyticAt ℂ H a) : G a = H a := by
    show toMeromorphicNFOn H univ a = H a
    rw [toMeromorphicNFOn_eq_toMeromorphicNFAt hHmer (mem_univ a),
      toMeromorphicNFAt_eq_self.mpr ha.meromorphicNFAt]
  have hHan (a : ℂ) (ha : a.re = 0) (hE : eulerAt χ w a ≠ 0) : AnalyticAt ℂ H a := by
    have hT := (meromorphicNFOn_tateAt χ w) (mem_univ a)
    have hord : 0 ≤ meromorphicOrderAt (tateAt χ w) a := by
      rw [hT.meromorphicOrderAt_eq_zero_iff.mpr (tateAt_ne_zero χ w ha hE)]
    exact (hT.meromorphicOrderAt_nonneg_iff_analyticAt.mp hord).mul (analyticAt_eulerAt χ w a)
  let φ : ℝ → ℂ := fun y ↦ G ((y : ℂ) * Complex.I)
  have hφ : ContinuousOn φ (Icc 0 P) := fun y _ ↦ by
    have hc : ContinuousAt (fun t : ℝ ↦ (t : ℂ) * Complex.I) y := by fun_prop
    exact (ContinuousAt.comp (g := G) (f := fun t : ℝ ↦ (t : ℂ) * Complex.I)
      (hGan y).1.continuousAt hc).continuousWithinAt
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ
  obtain ⟨y₀, hy₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hP.le) hφ.norm
  refine ⟨‖φ y₀‖, M, norm_pos_iff.mpr (hGan y₀).2, fun a ha hE ↦ ?_⟩
  set k : ℤ := ⌊a.im / P⌋
  set y : ℝ := a.im - k * P
  have hy : y ∈ Icc 0 P := by
    have h1 := Int.floor_le (a.im / P)
    have h2 := Int.lt_floor_add_one (a.im / P)
    constructor
    · have := (le_div_iff₀ hP).mp h1
      simp only [y]; linarith
    · have := (div_lt_iff₀ hP).mp h2
      simp only [y]; nlinarith
  have ha' : a = (y : ℂ) * Complex.I + ((((k : ℝ) * P) : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [y, ha]
  have hHa : H a = H ((y : ℂ) * Complex.I) := by
    change tateAt χ w a * eulerAt χ w a = _
    rw [ha', tateAt_add_period, eulerAt_add_period]
    rfl
  have hE' : eulerAt χ w ((y : ℂ) * Complex.I) ≠ 0 := by
    rwa [ha', eulerAt_add_period] at hE
  change ‖φ y₀‖ ≤ ‖H a‖ ∧ ‖H a‖ ≤ M
  rw [hHa, ← hGH _ (hHan _ (by simp) hE')]
  exact ⟨isMinOn_iff.mp hmin y hy, hM y hy⟩

/-- A pole contributed by a unimodular phase lies on the imaginary axis. -/
private theorem re_eq_zero_of_phase_mul_cpow_eq_one {β : ℂ} (hβ : ‖β‖ = 1) {q : ℕ} (hq : 1 < q)
    {s : ℂ} (h : β * (q : ℂ) ^ (-s) = 1) : s.re = 0 := by
  have hn := congrArg norm h
  rw [norm_mul, hβ, one_mul, norm_one, Complex.norm_natCast_cpow_of_pos (by omega),
    Complex.neg_re] at hn
  have hq1 : (1 : ℝ) < q := by exact_mod_cast hq
  have hlog := congrArg Real.log hn
  rw [Real.log_rpow (by linarith), Real.log_one] at hlog
  have := Real.log_pos hq1
  have : -s.re = 0 := by
    rcases mul_eq_zero.mp hlog with h | h
    · exact h
    · linarith
  linarith

/-- Paper: Theorem 7.1.2.3, pp. 317–323, and ERRATA I210. Cross-prime separation is the
two-exponential separation of the local phases `χ_v(π_v)`, for every pair of unramified places
over distinct rational primes.
Reconstruction: The Diophantine form of `SLocalCrossPrimeSeparation` (#7279). On `Re z = 0` the
reciprocal local factor at `w` is comparable to `1 - χ_w(π_w) q_w^{-z}`: their quotient is
periodic, continuous and zero-free. -/
theorem sLocalCrossPrimeSeparation_iff_twoExponential (χ : PontryaginDual Jₛ) :
    SLocalCrossPrimeSeparation χ ↔ ∀ v w : S, v.val.under (𝓞 ℚ) ≠ w.val.under (𝓞 ℚ) →
      SLocalUnramifiedAt χ v → SLocalUnramifiedAt χ w →
      TwoExponentialSeparation v.val.asIdeal.absNorm w.val.asIdeal.absNorm
        (sLocalUniformizerPhase χ v) (sLocalUniformizerPhase χ w) := by
  classical
  constructor
  · intro hsep v w hvw hUv hUw
    obtain ⟨c, d, hc, hb⟩ := hsep v w hvw
    obtain ⟨m, M, hm, hbd⟩ := exists_bounds_tateAt_mul_eulerAt χ w
    refine ⟨c * m, d, mul_pos hc hm, fun s hs hne ↦ ?_⟩
    have hre : s.re = 0 := re_eq_zero_of_phase_mul_cpow_eq_one (norm_sLocalUniformizerPhase χ v)
      (HeightOneSpectrum.one_lt_absNorm v.val) hs
    have hEw : eulerAt χ w s = 1 - sLocalUniformizerPhase χ w *
        ((w.val.asIdeal.absNorm : ℕ) : ℂ) ^ (-s) := by
      unfold eulerAt; simp only [hUw, ↓reduceIte]
    have hE : eulerAt χ w s ≠ 0 := hEw ▸ hne
    have hT := tateAt_ne_zero χ w hre hE
    have hcontrib : sLocalPoleContributes χ (Sum.inr v) s :=
      (sLocalPoleContributes_finite_iff_phase χ v s).mpr ⟨hUv, hs⟩
    have hb' := hb s hcontrib (inv_ne_zero hT)
    change c / (1 + ‖s‖) ^ d ≤ ‖(tateAt χ w s)⁻¹‖ at hb'
    obtain ⟨hlow, -⟩ := hbd s hre hE
    have hTE : 0 < ‖tateAt χ w s * eulerAt χ w s‖ := hm.trans_le hlow
    have hinv : ‖(tateAt χ w s)⁻¹‖ = ‖eulerAt χ w s‖ / ‖tateAt χ w s * eulerAt χ w s‖ := by
      rw [norm_inv, norm_mul]
      field_simp [norm_ne_zero_iff.mpr hE]
    rw [hinv, le_div_iff₀ hTE] at hb'
    rw [← hEw, mul_div_right_comm]
    calc c / (1 + ‖s‖) ^ d * m ≤ c / (1 + ‖s‖) ^ d * ‖tateAt χ w s * eulerAt χ w s‖ :=
          mul_le_mul_of_nonneg_left hlow (by positivity)
      _ ≤ ‖eulerAt χ w s‖ := hb'
  · intro h v w hvw
    by_cases hUv : SLocalUnramifiedAt χ v
    swap
    · exact ⟨1, 0, one_pos, fun a ha _ ↦
        absurd ((sLocalPoleContributes_finite_iff_phase χ v a).mp ha).1 hUv⟩
    obtain ⟨m, M, hm, hbd⟩ := exists_bounds_tateAt_mul_eulerAt χ w
    set M' := max M 1
    have hM' : 0 < M' := lt_of_lt_of_le one_pos (le_max_right _ _)
    have hkey (a : ℂ) (ha : sLocalPoleContributes χ (Sum.inr v) a)
        (hT : (tateAt χ w a)⁻¹ ≠ 0) :
        eulerAt χ w a ≠ 0 ∧ ‖eulerAt χ w a‖ / M' ≤ ‖(tateAt χ w a)⁻¹‖ := by
      have hre : a.re = 0 := re_eq_zero_of_phase_mul_cpow_eq_one
        (norm_sLocalUniformizerPhase χ v) (HeightOneSpectrum.one_lt_absNorm v.val)
        ((sLocalPoleContributes_finite_iff_phase χ v a).mp ha).2
      have hE := eulerAt_ne_zero_of_tateAt_inv_ne_zero χ w hT
      obtain ⟨hlow, hup⟩ := hbd a hre hE
      have hTE : 0 < ‖tateAt χ w a * eulerAt χ w a‖ := hm.trans_le hlow
      refine ⟨hE, ?_⟩
      have hinv : ‖(tateAt χ w a)⁻¹‖ =
          ‖eulerAt χ w a‖ / ‖tateAt χ w a * eulerAt χ w a‖ := by
        rw [norm_inv, norm_mul]
        field_simp [norm_ne_zero_iff.mpr hE]
      rw [hinv]
      exact div_le_div_of_nonneg_left (norm_nonneg _) hTE (hup.trans (le_max_left _ _))
    by_cases hUw : SLocalUnramifiedAt χ w
    · obtain ⟨c, d, hc, hb⟩ := h v w hvw hUv hUw
      refine ⟨c / M', d, div_pos hc hM', fun a ha hT ↦ ?_⟩
      obtain ⟨hE, hle⟩ := hkey a ha hT
      have hEw : eulerAt χ w a = 1 - sLocalUniformizerPhase χ w *
          ((w.val.asIdeal.absNorm : ℕ) : ℂ) ^ (-a) := by
        unfold eulerAt; simp only [hUw, ↓reduceIte]
      have hb' := hb a ((sLocalPoleContributes_finite_iff_phase χ v a).mp ha).2 (hEw ▸ hE)
      rw [← hEw] at hb'
      change c / M' / (1 + ‖a‖) ^ d ≤ ‖(tateAt χ w a)⁻¹‖
      refine le_trans ?_ hle
      rw [div_div, mul_comm, ← div_div]
      exact div_le_div_of_nonneg_right hb' hM'.le
    · refine ⟨1 / M', 0, div_pos one_pos hM', fun a ha hT ↦ ?_⟩
      obtain ⟨-, hle⟩ := hkey a ha hT
      have hEw : eulerAt χ w a = 1 := by unfold eulerAt; simp only [hUw, ↓reduceIte]
      rw [hEw, norm_one] at hle
      change 1 / M' / (1 + ‖a‖) ^ 0 ≤ ‖(tateAt χ w a)⁻¹‖
      rw [pow_zero, div_one]
      exact hle

/-! ### Finite order, the open input and `ℚ` -/

/-- Paper: Theorem 7.1.2.3, pp. 317–323. Separation holds when the norm-one part of `χ` has
finite order.
Reconstruction: Baker's theorem (`twoExponentialSeparation_of_pow_eq_one`) after the shift of
`exists_sLocalUniformizerPhase_pow_eq_one_of_isOfFinOrder` (#7279). -/
theorem sLocalCrossPrimeSeparation_of_isOfFinOrder (χ : PontryaginDual Jₛ)
    (hχ : IsOfFinOrder (χ.comp (⟨(normₛ).ker.subtype, continuous_subtype_val⟩ :
      (normₛ).ker →ₜ* Jₛ))) :
    SLocalCrossPrimeSeparation χ := by
  obtain ⟨τ, N, hN, hpow⟩ := exists_sLocalUniformizerPhase_pow_eq_one_of_isOfFinOrder χ hχ
  refine (sLocalCrossPrimeSeparation_iff_twoExponential χ).mpr fun v w _ _ _ ↦ ?_
  have hp := HeightOneSpectrum.one_lt_absNorm v.val
  have hq := HeightOneSpectrum.one_lt_absNorm w.val
  exact twoExponentialSeparation_of_shifted hp hq τ
    (twoExponentialSeparation_of_pow_eq_one _ _ hp hq hN (hpow v) (hpow w))

/-- Paper: Theorem 7.1.2.3, pp. 317–323. Separation from the open input, for characters with
algebraic phases.
Reconstruction: The conditional case of #7279 (ERRATA I210). -/
theorem sLocalCrossPrimeSeparation_of_openInput (h : SLocalCrossPrimeOpenInput)
    (χ : PontryaginDual Jₛ) (hχ : SLocalAlgebraicPhases χ) :
    SLocalCrossPrimeSeparation χ := by
  obtain ⟨τ, halg⟩ := hχ
  refine (sLocalCrossPrimeSeparation_iff_twoExponential χ).mpr fun v w _ hUv hUw ↦ ?_
  have hp := HeightOneSpectrum.one_lt_absNorm v.val
  have hq := HeightOneSpectrum.one_lt_absNorm w.val
  refine twoExponentialSeparation_of_shifted hp hq τ
    (h _ _ hp hq _ _ ?_ ?_ (halg v hUv) (halg w hUw))
  · rw [norm_mul, norm_sLocalUniformizerPhase, norm_natCast_cpow_mul_I (by omega), one_mul]
  · rw [norm_mul, norm_sLocalUniformizerPhase, norm_natCast_cpow_mul_I (by omega), one_mul]

/-- Paper: Theorem 7.1.2.3, pp. 317–323 (scope (e), ERRATA I210). Over `ℚ`, cross-prime
separation holds for every unitary S-local character.
Reconstruction: The S-unit relation at the residue cardinalities makes every phase a root of
unity after one common imaginary shift (`exists_rat_phase_shift_pow_eq_one`); Baker
(`twoExponentialSeparation_of_pow_eq_one`) and `sLocalCrossPrimeSeparation_iff_twoExponential`
conclude. The finite order of the norm-one part of `χ` is not needed. -/
theorem sLocalCrossPrimeSeparation_rat {S : Finset (HeightOneSpectrum (𝓞 ℚ))}
    (χ : PontryaginDual (SIdeleQuotient ℚ S)) :
    SLocalCrossPrimeSeparation χ := by
  obtain ⟨τ, hτ⟩ := exists_rat_phase_shift_pow_eq_one χ
  refine (sLocalCrossPrimeSeparation_iff_twoExponential χ).mpr fun v w _ hUv hUw ↦ ?_
  obtain ⟨M, hM, hv⟩ := hτ v hUv
  obtain ⟨N, hN, hw⟩ := hτ w hUw
  have hp := HeightOneSpectrum.one_lt_absNorm v.val
  have hq := HeightOneSpectrum.one_lt_absNorm w.val
  exact twoExponentialSeparation_of_shifted hp hq τ
    (twoExponentialSeparation_of_pow_eq_one _ _ hp hq (Nat.mul_pos hM hN)
      (by rw [pow_mul, hv, one_pow]) (by rw [mul_comm M N, pow_mul, hw, one_pow]))

/-! ## The expansion written with the strip poles and residue terms -/

open Classical in
/-- The main proposition, written with `sLocalStripPoles` and `sLocalResidueTerm`. -/
theorem sLocalHomogeneousAdelicTheta_separatePlaceExpansionFor_iff_defs
    (χ : PontryaginDual Jₛ) (A : ℝ) (hA : 0 < A) (assign : ℂ → Places) :
    sLocalHomogeneousAdelicTheta_separatePlaceExpansionFor χ A hA assign ↔
      ∃ L : Places → Tests → Jₛ → ℂ,
        (∀ v f (K : Set Jₛ), IsCompact K →
          TendstoUniformlyOn (fun h g ↦ ∑ a ∈ (sLocalStripPoles χ A hA h).filter (assign · = v),
            sLocalResidueTerm χ f g a) (L v f) (atBot ×ˢ atTop) K) ∧
        (∀ v (g : Jₛ), ((normₛ g).val : ℝ) < 1 → ∀ B : Set Tests, Bornology.IsVonNBounded ℂ B →
          TendstoUniformlyOn (fun h f ↦ ∑ a ∈ (sLocalStripPoles χ A hA h).filter (assign · = v),
            sLocalResidueTerm χ f g a) (fun f ↦ L v f g) (atBot ×ˢ atTop) B) ∧
        (∀ f, Complex.VerticalIntegrable (Z(χ, f)) (-A) ∧ ∀ g, ((normₛ g).val : ℝ) < 1 →
          ‖θ(χ) f g - ∑ v, L v f g‖ ≤
            ((∫ y : ℝ, ‖sLocalIdelicZFunction f (chart(χ) ((-A : ℝ) + (y : ℂ) * Complex.I))‖) /
              (2 * Real.pi)) * ((normₛ g).val : ℝ) ^ A) ∧
        (∀ B : Set Tests, Bornology.IsVonNBounded ℂ B → ∃ C : ℝ, 0 ≤ C ∧
          ∀ f ∈ B, ∀ g, ((normₛ g).val : ℝ) < 1 →
            ‖θ(χ) f g - ∑ v, L v f g‖ ≤ C * ((normₛ g).val : ℝ) ^ A) :=
  Iff.rfl

/-! ## A summable residue majorant under separation -/

section Majorant

local notation "Zc(" f ", " χ ", " z ")" => sLocalIdelicZFunction f (chart(χ) z)
local notation "qv(" v ")" => (((HeightOneSpectrum.asIdeal (Subtype.val v)).absNorm : ℕ) : ℂ)

open Classical in
/-- The local factor `1 - χ_v(π_v) q_v^{-w}` of the finite clearing factor (one if ramified). -/
private def majorant_factor (χ : PontryaginDual Jₛ) (v : S) (w : ℂ) : ℂ :=
  if SLocalUnramifiedAt χ v then 1 - sLocalUniformizerPhase χ v * qv(v) ^ (-w) else 1

private theorem majorant_contributes_of_factor_eq_zero (χ : PontryaginDual Jₛ) (v : S) {w : ℂ}
    (h : majorant_factor χ v w = 0) : sLocalPoleContributes χ (Sum.inr v) w := by
  unfold majorant_factor at h
  split_ifs at h with hu
  · exact (sLocalPoleContributes_finite_iff_phase χ v w).mpr ⟨hu, (sub_eq_zero.mp h).symm⟩
  · exact absurd h one_ne_zero

/-- Every zero of the finite clearing factor is a pole of the correcting factor. -/
theorem sLocalRhoFactor_pole_of_finiteEulerClearing_eq_zero (χ : PontryaginDual Jₛ) {w : ℂ}
    (h : sLocalFiniteEulerClearing χ w = 0) :
    meromorphicOrderAt (fun z ↦ sLocalRhoFactor (chart(χ) z)) w < 0 := by
  rw [sLocalFiniteEulerClearing_eq] at h
  obtain ⟨v, -, hv⟩ := Finset.prod_eq_zero_iff.mp h
  exact (sLocalPoleContributes_exists_iff χ w).mpr
    ⟨Sum.inr v, majorant_contributes_of_factor_eq_zero χ v hv⟩

/-- Poles contributed by a finite place lie on the imaginary axis. -/
theorem sLocalPoleContributes_finite_re (χ : PontryaginDual Jₛ) (v : S) {a : ℂ}
    (h : sLocalPoleContributes χ (Sum.inr v) a) : a.re = 0 := by
  obtain ⟨m, t, -, -, ha⟩ := h
  rw [ha, Complex.mul_I_re, Complex.ofReal_im, neg_zero]

/-- Bound for the residue at `z` from data on a circle: the circle bounds a disc with no other
pole of the correcting factor, `|P E|` is bounded below on it, and the cleared decay bound. -/
private theorem majorant_residue_bound (χ : PontryaginDual Jₛ) (P : Polynomial ℂ) (f : Tests)
    {r : ℝ} (hr : 0 < r) {z : ℂ} {δ m ℓ C K : ℝ} {N : ℕ} (hδ : 0 < δ) (hm : 0 < m)
    (hℓ : 0 < ℓ)
    (hpoles : ∀ w ∈ Metric.closedBall z δ, w ≠ z →
      0 ≤ meromorphicOrderAt (fun z ↦ sLocalRhoFactor (chart(χ) z)) w)
    (hPE : ∀ w ∈ Metric.sphere z δ, m ≤ ‖P.eval w * sLocalFiniteEulerClearing χ w‖)
    (hnorm : ∀ w ∈ Metric.sphere z δ, ℓ ^ N ≤ ‖w‖ ^ N)
    (hdecay : ∀ w ∈ Metric.sphere z δ, 0 ≤ meromorphicOrderAt (fun z ↦ Zc(f,χ,z)) w →
      ‖w‖ ^ N * ‖P.eval w * sLocalFiniteEulerClearing χ w * Zc(f,χ,w)‖ ≤ C)
    (hrpow : ∀ w ∈ Metric.sphere z δ, ‖(r : ℂ) ^ (-w)‖ ≤ K) :
    ‖complexResidue (fun s ↦ (r : ℂ) ^ (-s) * Zc(f,χ,s)) z‖ ≤ δ * (K * (C / (ℓ ^ N * m))) := by
  have hreg (w : ℂ) (hw : w ∈ Metric.closedBall z δ) (hwz : w ≠ z) :
      AnalyticAt ℂ (fun z ↦ Zc(f,χ,z)) w :=
    sLocalIdelicZFunction_analyticAt_of_order_nonneg χ f
      (sLocalIdelicZFunction_order_nonneg_of_rho χ f (hpoles w hw hwz))
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  apply norm_complexResidue_le_of_sphere hδ
  · intro w hw hwz
    exact ((differentiable_neg.const_cpow (Or.inl hr')) w).mul (hreg w hw hwz).differentiableAt
  · intro w hw
    have hwz : w ≠ z := by
      rintro rfl
      simp only [Metric.mem_sphere, dist_self] at hw
      exact hδ.ne hw
    have hwb : w ∈ Metric.closedBall z δ := Metric.sphere_subset_closedBall hw
    have hd := hdecay w hw (hreg w hwb hwz).meromorphicOrderAt_nonneg
    have hm' := hPE w hw
    have hn := hnorm w hw
    rw [norm_mul]
    apply mul_le_mul (hrpow w hw) _ (norm_nonneg _) ((norm_nonneg _).trans (hrpow w hw))
    rw [le_div_iff₀ (mul_pos (pow_pos hℓ N) hm)]
    rw [norm_mul] at hd
    calc ‖Zc(f,χ,w)‖ * (ℓ ^ N * m)
        ≤ ‖Zc(f,χ,w)‖ * (‖w‖ ^ N * ‖P.eval w * sLocalFiniteEulerClearing χ w‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hn hm' hm.le (by positivity)) (norm_nonneg _)
      _ = ‖w‖ ^ N * (‖P.eval w * sLocalFiniteEulerClearing χ w‖ * ‖Zc(f,χ,w)‖) := by ring
      _ ≤ C := hd

/-- Around every point there is a small circle bounding a disc free of other poles of the
correcting factor, on which `P · E` is bounded below. -/
private theorem majorant_circle_exists (χ : PontryaginDual Jₛ) (P : Polynomial ℂ)
    (hProot : ∀ z : ℂ, P.IsRoot z →
      meromorphicOrderAt (fun z ↦ sLocalRhoFactor (chart(χ) z)) z < 0) (z : ℂ) :
    ∃ δ m : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧ 0 < m ∧
      (∀ w ∈ Metric.closedBall z δ, w ≠ z →
        0 ≤ meromorphicOrderAt (fun z ↦ sLocalRhoFactor (chart(χ) z)) w) ∧
      ∀ w ∈ Metric.sphere z δ, m ≤ ‖P.eval w * sLocalFiniteEulerClearing χ w‖ := by
  have hev := (sLocalRhoFactor_meromorphic χ z).eventually_analyticAt
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff_ball] at hev
  obtain ⟨ε, hε, hball⟩ := hev
  set δ := min (ε / 2) (1/2) with hδdef
  have hδ : 0 < δ := lt_min (half_pos hε) (by norm_num)
  have hδε : δ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hreg : ∀ w ∈ Metric.closedBall z δ, w ≠ z →
      AnalyticAt ℂ (fun z ↦ sLocalRhoFactor (chart(χ) z)) w := fun w hw hwz ↦
    hball w (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hw).trans_lt hδε)) hwz
  have hsph : ∀ w ∈ Metric.sphere z δ, w ≠ z := by
    intro w hw hwz
    rw [hwz, Metric.mem_sphere, dist_self] at hw
    exact hδ.ne hw
  have hne : ∀ w ∈ Metric.sphere z δ, P.eval w * sLocalFiniteEulerClearing χ w ≠ 0 := by
    intro w hw h0
    have ha := hreg w (Metric.sphere_subset_closedBall hw) (hsph w hw)
    rcases mul_eq_zero.mp h0 with h | h
    · exact (not_lt.mpr ha.meromorphicOrderAt_nonneg) (hProot w h)
    · exact (not_lt.mpr ha.meromorphicOrderAt_nonneg)
        (sLocalRhoFactor_pole_of_finiteEulerClearing_eq_zero χ h)
  have hcont : Continuous (fun w ↦ ‖P.eval w * sLocalFiniteEulerClearing χ w‖) :=
    (P.differentiable.continuous.mul (sLocalFiniteEulerClearing_differentiable χ).continuous).norm
  have hK : IsCompact (Metric.sphere z δ) := isCompact_sphere z δ
  have hnonempty : (Metric.sphere z δ).Nonempty := NormedSpace.sphere_nonempty.mpr hδ.le
  obtain ⟨w₀, hw₀, hmin⟩ := hK.exists_isMinOn hnonempty hcont.continuousOn
  exact ⟨δ, _, hδ, min_le_right _ _, norm_pos_iff.mpr (hne w₀ hw₀),
    fun w hw hwz ↦ (hreg w hw hwz).meromorphicOrderAt_nonneg, fun w hw ↦ hmin hw⟩

/-- `q^{-w} = q^{-z} e^{-(w - z) log q}` for a positive integer `q`. -/
private theorem majorant_cpow_neg_eq (q : ℕ) (hq : 0 < q) (z w : ℂ) :
    (q : ℂ) ^ (-w) = (q : ℂ) ^ (-z) * Complex.exp (-(w - z) * (Real.log q : ℂ)) := by
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  rw [Complex.cpow_def_of_ne_zero hq0, Complex.cpow_def_of_ne_zero hq0, ← Complex.exp_add,
    ← Complex.natCast_log]
  congr 1
  ring

/-- Near a zero of `1 - β q^{-s}` the factor grows at least linearly. -/
private theorem majorant_factor_lower_near_zero {q : ℕ} (hq : 1 < q) {β z w : ℂ}
    (hz : β * (q : ℂ) ^ (-z) = 1) (hw : ‖w - z‖ * Real.log q ≤ 1/2) :
    ‖w - z‖ * Real.log q / 2 ≤ ‖1 - β * (q : ℂ) ^ (-w)‖ := by
  have hL : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq)
  set x : ℂ := -(w - z) * (Real.log q : ℂ) with hxdef
  have hx : ‖x‖ = ‖w - z‖ * Real.log q := by
    rw [hxdef, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hL.le]
  have heq : 1 - β * (q : ℂ) ^ (-w) = -(Complex.exp x - 1) := by
    rw [majorant_cpow_neg_eq q (by omega) z w, ← mul_assoc, hz, one_mul]
    ring
  rw [heq, norm_neg, ← hx]
  have h1 : ‖x‖ ≤ 1 := by rw [hx]; linarith
  have h2 := Complex.norm_exp_sub_one_sub_id_le h1
  have h3 : ‖x‖ ≤ ‖Complex.exp x - 1‖ + ‖x‖ ^ 2 := by
    calc ‖x‖ = ‖(Complex.exp x - 1) - (Complex.exp x - 1 - x)‖ := by
          rw [show (Complex.exp x - 1) - (Complex.exp x - 1 - x) = x by ring]
      _ ≤ ‖Complex.exp x - 1‖ + ‖Complex.exp x - 1 - x‖ := norm_sub_le _ _
      _ ≤ _ := by gcongr
  have h4 : ‖x‖ ^ 2 ≤ ‖x‖ / 2 := by
    have : ‖x‖ ≤ 1/2 := by rw [hx]; exact hw
    nlinarith [norm_nonneg x]
  linarith

/-- On the imaginary axis the factor `1 - β q^{-s}` is Lipschitz with constant `2 log q`. -/
private theorem majorant_factor_perturb {q : ℕ} (hq : 1 < q) {β z w : ℂ} (hβ : ‖β‖ = 1)
    (hz : z.re = 0) (hw : ‖w - z‖ * Real.log q ≤ 1) :
    ‖(1 - β * (q : ℂ) ^ (-w)) - (1 - β * (q : ℂ) ^ (-z))‖ ≤ 2 * (‖w - z‖ * Real.log q) := by
  have hL : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq)
  set x : ℂ := -(w - z) * (Real.log q : ℂ) with hxdef
  have hx : ‖x‖ = ‖w - z‖ * Real.log q := by
    rw [hxdef, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hL.le]
  have heq : (1 - β * (q : ℂ) ^ (-w)) - (1 - β * (q : ℂ) ^ (-z)) =
      -(β * (q : ℂ) ^ (-z)) * (Complex.exp x - 1) := by
    rw [majorant_cpow_neg_eq q (by omega) z w]
    ring
  rw [heq, norm_mul, norm_neg, norm_mul, hβ, Complex.norm_natCast_cpow_of_pos (by omega),
    Complex.neg_re, hz, neg_zero, Real.rpow_zero, one_mul, one_mul, ← hx]
  exact Complex.norm_exp_sub_one_le (hx ▸ hw)

/-- Two finite places over the same rational prime have multiplicatively dependent norms. -/
private theorem majorant_absNorm_pow_eq_of_under_eq (v u : HeightOneSpectrum (𝓞 F))
    (h : v.under (𝓞 ℚ) = u.under (𝓞 ℚ)) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ u.asIdeal.absNorm ^ a = v.asIdeal.absNorm ^ b := by
  obtain ⟨ℓ, -, hvP, f, hf, hvN⟩ := finitePlace_absNorm_eq_prime_pow v
  obtain ⟨ℓ', -, huP, g, hg, huN⟩ := finitePlace_absNorm_eq_prime_pow u
  have hunder : v.asIdeal.under ℤ = u.asIdeal.under ℤ := by
    have h1 : (v.asIdeal.under (𝓞 ℚ)).under ℤ = (u.asIdeal.under (𝓞 ℚ)).under ℤ :=
      congrArg (fun P : HeightOneSpectrum (𝓞 ℚ) ↦ P.asIdeal.under ℤ) h
    rwa [Ideal.under_under, Ideal.under_under] at h1
  rw [hvP, huP, Ideal.span_singleton_eq_span_singleton, Int.associated_iff_natAbs,
    Int.natAbs_natCast, Int.natAbs_natCast] at hunder
  subst hunder
  exact ⟨f, g, hf, hg, by rw [hvN, huN, ← pow_mul, ← pow_mul, mul_comm]⟩

/-- A finite set of complex numbers has its nonzero elements bounded away from zero. -/
private theorem majorant_exists_pos_le_norm (s : Finset ℂ) :
    ∃ m > (0 : ℝ), ∀ x ∈ s, x ≠ 0 → m ≤ ‖x‖ := by
  classical
  refine ⟨∏ x ∈ s.filter (· ≠ 0), min ‖x‖ 1, Finset.prod_pos fun x hx ↦
    lt_min (norm_pos_iff.mpr (Finset.mem_filter.mp hx).2) one_pos, fun x hx hx0 ↦ ?_⟩
  have hmem : x ∈ s.filter (· ≠ 0) := Finset.mem_filter.mpr ⟨hx, hx0⟩
  rw [← Finset.mul_prod_erase _ _ hmem]
  calc min ‖x‖ 1 * ∏ y ∈ (s.filter (· ≠ 0)).erase x, min ‖y‖ 1 ≤ min ‖x‖ 1 * 1 := by
        apply mul_le_mul_of_nonneg_left _ (le_min (norm_nonneg _) zero_le_one)
        exact Finset.prod_le_one₀ (fun y _ ↦ le_min (norm_nonneg _) zero_le_one)
          (fun y _ ↦ min_le_right _ _)
    _ ≤ ‖x‖ := by rw [mul_one]; exact min_le_left _ _

/-- Places over one rational prime: at the poles of one, the factor of the other takes finitely
many values, so it is zero or bounded away from zero. -/
private theorem majorant_same_prime_bound (χ : PontryaginDual Jₛ) (v₀ u : S)
    (hp : v₀.val.under (𝓞 ℚ) = u.val.under (𝓞 ℚ)) :
    ∃ m > (0 : ℝ), ∀ z : ℂ, sLocalUniformizerPhase χ v₀ * qv(v₀) ^ (-z) = 1 →
      1 - sLocalUniformizerPhase χ u * qv(u) ^ (-z) ≠ 0 →
      m ≤ ‖1 - sLocalUniformizerPhase χ u * qv(u) ^ (-z)‖ := by
  classical
  obtain ⟨a, b, ha, hb, hab⟩ := majorant_absNorm_pow_eq_of_under_eq v₀.val u.val hp
  set β₀ := sLocalUniformizerPhase χ v₀
  set βu := sLocalUniformizerPhase χ u
  set c := β₀⁻¹ ^ b
  obtain ⟨m, hm, hmb⟩ := majorant_exists_pos_le_norm
    ((Polynomial.nthRoots a c).toFinset.image (fun ζ ↦ 1 - βu * ζ))
  refine ⟨m, hm, fun z hz hne ↦ hmb _ ?_ hne⟩
  apply Finset.mem_image.mpr
  refine ⟨qv(u) ^ (-z), ?_, rfl⟩
  rw [Multiset.mem_toFinset, Polynomial.mem_nthRoots ha]
  have hqv : qv(v₀) ^ (-z) = β₀⁻¹ := eq_inv_of_mul_eq_one_right hz
  have hu0 : qv(u) ≠ 0 := Nat.cast_ne_zero.mpr
    ((Ideal.absNorm_eq_zero_iff).not.mpr u.val.ne_bot)
  have hv0 : qv(v₀) ≠ 0 := Nat.cast_ne_zero.mpr
    ((Ideal.absNorm_eq_zero_iff).not.mpr v₀.val.ne_bot)
  have key : (qv(u) ^ (-z)) ^ a = (qv(v₀) ^ (-z)) ^ b := by
    rw [Complex.cpow_def_of_ne_zero hu0, Complex.cpow_def_of_ne_zero hv0, ← Complex.exp_nat_mul,
      ← Complex.exp_nat_mul]
    congr 1
    have hr : (a : ℝ) * Real.log ((u.val.asIdeal.absNorm : ℕ) : ℝ) =
        (b : ℝ) * Real.log ((v₀.val.asIdeal.absNorm : ℕ) : ℝ) := by
      rw [← Real.log_pow, ← Real.log_pow]
      congr 1
      exact_mod_cast hab
    have hc := congrArg (fun t : ℝ ↦ (t : ℂ)) hr
    push_cast at hc
    linear_combination (-z) * hc
  rw [key, hqv]

/-- For each ordered pair of finite places, the factor of the second is zero or polynomially
bounded below at the poles of the first: by separation over distinct primes, and by finiteness
over one prime. -/
private theorem majorant_pair_bound (χ : PontryaginDual Jₛ) (hsep : SLocalCrossPrimeSeparation χ)
    (v₀ u : S) :
    ∃ c > (0 : ℝ), ∃ d : ℕ, ∀ z : ℂ, sLocalPoleContributes χ (Sum.inr v₀) z →
      majorant_factor χ u z ≠ 0 → c / (1 + ‖z‖) ^ d ≤ ‖majorant_factor χ u z‖ := by
  classical
  by_cases hu : SLocalUnramifiedAt χ u
  swap
  · refine ⟨1, one_pos, 0, fun z _ _ ↦ ?_⟩
    simp [majorant_factor, hu]
  by_cases hv : SLocalUnramifiedAt χ v₀
  swap
  · exact ⟨1, one_pos, 0, fun z hz _ ↦
      absurd ((sLocalPoleContributes_finite_iff_phase χ v₀ z).mp hz).1 hv⟩
  have hfac (z : ℂ) :
      majorant_factor χ u z = 1 - sLocalUniformizerPhase χ u * qv(u) ^ (-z) := by
    simp [majorant_factor, hu]
  by_cases hp : v₀.val.under (𝓞 ℚ) = u.val.under (𝓞 ℚ)
  · obtain ⟨m, hm, hmb⟩ := majorant_same_prime_bound χ v₀ u hp
    refine ⟨m, hm, 0, fun z hz hne ↦ ?_⟩
    rw [pow_zero, div_one, hfac]
    rw [hfac] at hne
    exact hmb z ((sLocalPoleContributes_finite_iff_phase χ v₀ z).mp hz).2 hne
  · obtain ⟨c, d, hc, h⟩ := (sLocalCrossPrimeSeparation_iff_twoExponential χ).mp hsep v₀ u hp hv hu
    refine ⟨c, hc, d, fun z hz hne ↦ ?_⟩
    rw [hfac] at hne ⊢
    exact h z ((sLocalPoleContributes_finite_iff_phase χ v₀ z).mp hz).2 hne

/-- Lower bounds for every local factor near a pole `z` contributed by a finite place: a factor
vanishing at `z` grows linearly, and the others stay at least `(3/4) c / D` once `δ` is small. -/
private theorem majorant_factor_bounds (χ : PontryaginDual Jₛ) {z : ℂ} (hre : z.re = 0)
    {L c D δ : ℝ} (hL : ∀ u : S, Real.log ((u.val.asIdeal.absNorm : ℕ) : ℝ) ≤ L)
    (hc1 : c ≤ 1) (hD : 1 ≤ D) (hδL : δ * L ≤ 1/4) (hδc : 2 * (δ * L) ≤ c / (4 * D))
    (hbound : ∀ u : S, majorant_factor χ u z ≠ 0 → c / D ≤ ‖majorant_factor χ u z‖)
    (w : ℂ) (hw : ‖w - z‖ ≤ δ) (u : S) :
    (majorant_factor χ u z = 0 → ‖w - z‖ * Real.log 2 / 2 ≤ ‖majorant_factor χ u w‖) ∧
      (majorant_factor χ u z ≠ 0 → 3/4 * (c / D) ≤ ‖majorant_factor χ u w‖) := by
  classical
  have hq : 1 < u.val.asIdeal.absNorm := HeightOneSpectrum.one_lt_absNorm u.val
  have hlog2 : Real.log 2 ≤ Real.log ((u.val.asIdeal.absNorm : ℕ) : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hq)
  have hlogpos : 0 < Real.log ((u.val.asIdeal.absNorm : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast hq)
  have hwL : ‖w - z‖ * Real.log ((u.val.asIdeal.absNorm : ℕ) : ℝ) ≤ δ * L :=
    mul_le_mul hw (hL u) hlogpos.le ((norm_nonneg _).trans hw)
  by_cases hu : SLocalUnramifiedAt χ u
  · have hfac (s : ℂ) :
        majorant_factor χ u s = 1 - sLocalUniformizerPhase χ u * qv(u) ^ (-s) := by
      simp [majorant_factor, hu]
    refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩
    · rw [hfac] at h0 ⊢
      have hz1 : sLocalUniformizerPhase χ u * qv(u) ^ (-z) = 1 := (sub_eq_zero.mp h0).symm
      refine le_trans ?_ (majorant_factor_lower_near_zero hq hz1 (by linarith))
      have := mul_le_mul_of_nonneg_left hlog2 (norm_nonneg (w - z))
      linarith
    · have hb := hbound u h0
      rw [hfac] at hb ⊢
      have hp := majorant_factor_perturb hq (norm_sLocalUniformizerPhase χ u) hre (by linarith)
      set ez := 1 - sLocalUniformizerPhase χ u * qv(u) ^ (-z)
      set ew := 1 - sLocalUniformizerPhase χ u * qv(u) ^ (-w)
      have htri : ‖ez‖ ≤ ‖ew‖ + ‖ew - ez‖ := by
        calc ‖ez‖ = ‖ew - (ew - ez)‖ := by rw [sub_sub_cancel]
          _ ≤ ‖ew‖ + ‖ew - ez‖ := norm_sub_le _ _
      have h4 : c / (4 * D) = (c / D) / 4 := by ring
      linarith
  · have hfac (s : ℂ) : majorant_factor χ u s = 1 := by simp [majorant_factor, hu]
    refine ⟨fun h0 ↦ absurd ((hfac z).symm.trans h0) one_ne_zero, fun _ ↦ ?_⟩
    rw [hfac, norm_one]
    have : c / D ≤ 1 := (div_le_one (by linarith)).mpr (hc1.trans hD)
    linarith

/-- Quantitative circles at the generic poles: away from a bounded set, every pole of the strip
is contributed by finite places only, and a circle of radius `≥ c/(1+‖z‖)^K` around it bounds
a disc free of other poles on which `|P E| ≥ c/(1+‖z‖)^K`. -/
private theorem majorant_generic (χ : PontryaginDual Jₛ) (A : ℝ) (hA : 0 < A)
    (hsep : SLocalCrossPrimeSeparation χ) (P : Polynomial ℂ) (hP0 : P ≠ 0) :
    ∃ (R c : ℝ) (K : ℕ), 2 ≤ R ∧ 0 < c ∧ ∀ z : ℂ, z.re ∈ Ioo (-A) 1 →
      meromorphicOrderAt (fun z ↦ sLocalRhoFactor (chart(χ) z)) z < 0 → R < ‖z‖ →
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧
        (∀ w ∈ Metric.closedBall z δ, w ≠ z →
          0 ≤ meromorphicOrderAt (fun z ↦ sLocalRhoFactor (chart(χ) z)) w) ∧
        ∀ w ∈ Metric.sphere z δ,
          c / (1 + ‖z‖) ^ K ≤ ‖P.eval w * sLocalFiniteEulerClearing χ w‖ := by
  classical
  have hXa := sLocalPoleContributes_archimedean_finite_in_strip χ (A + 1)
  obtain ⟨Ra, hRa⟩ := hXa.isBounded.subset_closedBall 0
  obtain ⟨RP, cP, hcP, hPlow⟩ := polynomial_exists_norm_ge P hP0
  choose cpair hcpair dpair hpair using fun p : S × S ↦ majorant_pair_bound χ hsep p.1 p.2
  set cstar : ℝ := ∏ p : S × S, min (cpair p) 1 with hcstar_def
  set dstar : ℕ := ∑ p : S × S, dpair p with hdstar_def
  have hcstar : 0 < cstar := Finset.prod_pos fun p _ ↦ lt_min (hcpair p) one_pos
  have hmin_nonneg (p : S × S) : 0 ≤ min (cpair p) 1 := le_min (hcpair p).le zero_le_one
  have hcstar1 : cstar ≤ 1 :=
    Finset.prod_le_one₀ (fun p _ ↦ hmin_nonneg p) (fun p _ ↦ min_le_right _ _)
  have hcstar_le (p : S × S) : cstar ≤ cpair p := by
    rw [hcstar_def, ← Finset.mul_prod_erase _ _ (Finset.mem_univ p)]
    calc min (cpair p) 1 * ∏ x ∈ Finset.univ.erase p, min (cpair x) 1 ≤ min (cpair p) 1 * 1 :=
          mul_le_mul_of_nonneg_left (Finset.prod_le_one₀ (fun x _ ↦ hmin_nonneg x)
            (fun x _ ↦ min_le_right _ _)) (hmin_nonneg p)
      _ ≤ cpair p := by rw [mul_one]; exact min_le_left _ _
  have hdstar_le (p : S × S) : dpair p ≤ dstar :=
    Finset.single_le_sum (fun x _ ↦ Nat.zero_le (dpair x)) (Finset.mem_univ p)
  set L : ℝ := 1 + ∑ v : S, Real.log ((v.val.asIdeal.absNorm : ℕ) : ℝ) with hL_def
  have hlog_nonneg (v : S) : 0 ≤ Real.log ((v.val.asIdeal.absNorm : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (HeightOneSpectrum.one_lt_absNorm v.val).le)
  have hLv (v : S) : Real.log ((v.val.asIdeal.absNorm : ℕ) : ℝ) ≤ L := by
    have := Finset.single_le_sum (fun x _ ↦ hlog_nonneg x) (Finset.mem_univ v)
    linarith
  have hL1 : 1 ≤ L := by
    have := Finset.sum_nonneg (fun x (_ : x ∈ Finset.univ) ↦ hlog_nonneg x)
    linarith
  have hL0 : 0 < L := by linarith
  set c₀ : ℝ := min (1 / (4 * L)) (cstar / (8 * L)) with hc₀_def
  have hc₀ : 0 < c₀ := lt_min (by positivity) (by positivity)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set c₁ : ℝ := min (c₀ * Real.log 2 / 2) (min (3 / 4 * cstar) 1) with hc₁_def
  have hc₁ : 0 < c₁ := lt_min (by positivity) (lt_min (by positivity) one_pos)
  have hc₁1 : c₁ ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  set K : ℕ := dstar * Fintype.card S
  refine ⟨max (max Ra RP) 0 + 2, cP * c₁ ^ Fintype.card S, K,
    by linarith [le_max_right (max Ra RP) 0], by positivity, fun z hz hpole hzR ↦ ?_⟩
  have hRa' : Ra + 2 < ‖z‖ := by
    linarith [le_max_left Ra RP, le_max_left (max Ra RP) 0]
  have hRP' : RP + 2 < ‖z‖ := by
    linarith [le_max_right Ra RP, le_max_left (max Ra RP) 0]
  -- the pole is contributed by a finite place
  have hnotarch : ∀ y : ℂ, Ra < ‖y‖ → y.re ∈ Icc (-(A + 1)) 1 →
      ∀ w : InfinitePlace F, ¬ sLocalPoleContributes χ (Sum.inl w) y := by
    intro y hy hyre w hw
    have hmem := hRa ⟨hyre, w, hw⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    linarith
  obtain ⟨v₀, hv₀⟩ : ∃ v₀ : S, sLocalPoleContributes χ (Sum.inr v₀) z := by
    obtain ⟨p, hp⟩ := (sLocalPoleContributes_exists_iff χ z).mp hpole
    cases p with
    | inl w =>
      exact absurd hp (hnotarch z (by linarith) ⟨by linarith [hz.1], hz.2.le⟩ w)
    | inr v => exact ⟨v, hp⟩
  have hre : z.re = 0 := sLocalPoleContributes_finite_re χ v₀ hv₀
  set D : ℝ := (1 + ‖z‖) ^ dstar with hD_def
  have hz1 : 1 ≤ 1 + ‖z‖ := by linarith [norm_nonneg z]
  have hD : 1 ≤ D := one_le_pow₀ hz1
  have hD0 : 0 < D := by linarith
  set δ : ℝ := min (1 / (4 * L)) (cstar / (8 * L * D)) with hδ_def
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ1 : δ ≤ 1 / (4 * L) := min_le_left _ _
  have hδ2' : δ ≤ cstar / (8 * L * D) := min_le_right _ _
  have hδL : δ * L ≤ 1 / 4 := by
    have h := mul_le_mul_of_nonneg_right hδ1 hL0.le
    have he : 1 / (4 * L) * L = 1 / 4 := by field_simp
    linarith
  have hδ2 : δ ≤ 1 / 2 := by
    have : 1 / (4 * L) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have hδc : 2 * (δ * L) ≤ cstar / (4 * D) := by
    have h := mul_le_mul_of_nonneg_right hδ2' hL0.le
    have he : cstar / (8 * L * D) * L = cstar / (8 * D) := by field_simp
    have he2 : 2 * (cstar / (8 * D)) = cstar / (4 * D) := by field_simp; ring
    linarith
  have hδlow : c₀ / D ≤ δ := by
    apply le_min
    · calc c₀ / D ≤ c₀ := div_le_self hc₀.le hD
        _ ≤ 1 / (4 * L) := min_le_left _ _
    · calc c₀ / D ≤ (cstar / (8 * L)) / D :=
            div_le_div_of_nonneg_right (min_le_right _ _) hD0.le
        _ = cstar / (8 * L * D) := by rw [div_div]
  -- the separation bound at `z`
  have hbound : ∀ u : S, majorant_factor χ u z ≠ 0 → cstar / D ≤ ‖majorant_factor χ u z‖ := by
    intro u hu
    refine le_trans ?_ (hpair (v₀, u) z hv₀ hu)
    apply div_le_div₀ (hcpair (v₀, u)).le (hcstar_le (v₀, u)) (by positivity)
    exact pow_le_pow_right₀ hz1 (hdstar_le (v₀, u))
  have hfb := majorant_factor_bounds χ hre hLv hcstar1 hD hδL hδc hbound
  refine ⟨δ, hδ, hδ2, fun w hw hwz ↦ ?_, fun w hw ↦ ?_⟩
  · -- no other pole in the punctured disc
    by_contra hneg
    push Not at hneg
    have hwz' : ‖w - z‖ ≤ δ := by rw [← dist_eq_norm]; exact Metric.mem_closedBall.mp hw
    have hw0 : 0 < ‖w - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hwz)
    obtain ⟨p, hp⟩ := (sLocalPoleContributes_exists_iff χ w).mp hneg
    cases p with
    | inl a =>
      have hwn : Ra < ‖w‖ := by
        have := norm_sub_norm_le z w
        rw [norm_sub_rev] at this
        linarith
      have hwre : w.re ∈ Icc (-(A + 1)) 1 := by
        have := (Complex.abs_re_le_norm (w - z)).trans hwz'
        rw [Complex.sub_re, hre, sub_zero] at this
        constructor <;> linarith [abs_le.mp this]
      exact hnotarch w hwn hwre a hp
    | inr u =>
      have hzero : majorant_factor χ u w = 0 := by
        obtain ⟨hu, h1⟩ := (sLocalPoleContributes_finite_iff_phase χ u w).mp hp
        simp [majorant_factor, hu, h1]
      by_cases hz0 : majorant_factor χ u z = 0
      · have := (hfb w hwz' u).1 hz0
        rw [hzero, norm_zero] at this
        have : 0 < ‖w - z‖ * Real.log 2 / 2 := by positivity
        linarith
      · have := (hfb w hwz' u).2 hz0
        rw [hzero, norm_zero] at this
        have : 0 < 3 / 4 * (cstar / D) := by positivity
        linarith
  · -- the lower bound on the circle
    have hwz' : ‖w - z‖ = δ := by rw [← dist_eq_norm]; exact Metric.mem_sphere.mp hw
    have hwn : RP ≤ ‖w‖ := by
      have := norm_sub_norm_le z w
      rw [norm_sub_rev] at this
      linarith
    set μ : ℝ := c₁ / D
    have hμ : 0 ≤ μ := by positivity
    have hμ1 : μ ≤ 1 := (div_le_one hD0).mpr (hc₁1.trans hD)
    have hfac (u : S) : μ ≤ ‖majorant_factor χ u w‖ := by
      by_cases hz0 : majorant_factor χ u z = 0
      · refine le_trans ?_ ((hfb w hwz'.le u).1 hz0)
        rw [hwz']
        calc μ ≤ (c₀ * Real.log 2 / 2) / D := div_le_div_of_nonneg_right (min_le_left _ _) hD0.le
          _ = (c₀ / D) * Real.log 2 / 2 := by ring
          _ ≤ δ * Real.log 2 / 2 := by gcongr
      · refine le_trans ?_ ((hfb w hwz'.le u).2 hz0)
        calc μ ≤ (3 / 4 * cstar) / D :=
              div_le_div_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) hD0.le
          _ = 3 / 4 * (cstar / D) := by ring
    have hE : μ ^ Fintype.card S ≤ ‖sLocalFiniteEulerClearing χ w‖ := by
      rw [sLocalFiniteEulerClearing_eq, norm_prod, ← Finset.card_univ, ← Finset.prod_const]
      exact Finset.prod_le_prod₀ (fun _ _ ↦ hμ) (fun u _ ↦ hfac u)
    have hμpow : μ ^ Fintype.card S = c₁ ^ Fintype.card S / (1 + ‖z‖) ^ K := by
      rw [div_pow, ← pow_mul]
    rw [norm_mul]
    calc cP * c₁ ^ Fintype.card S / (1 + ‖z‖) ^ K = cP * μ ^ Fintype.card S := by
          rw [hμpow]; ring
      _ ≤ ‖P.eval w‖ * ‖sLocalFiniteEulerClearing χ w‖ :=
          mul_le_mul (hPlow w hwn) hE (by positivity) (norm_nonneg _)

/-- The poles contributed by one finite place are summable against `(1 + ‖a‖)⁻²`. -/
private theorem majorant_summable_place (χ : PontryaginDual Jₛ) (v : S) :
    Summable (fun a : {a : ℂ // sLocalPoleContributes χ (Sum.inr v) a} ↦
      ((1 + ‖a.1‖) ^ 2)⁻¹) := by
  by_cases hne : ∃ a₀, sLocalPoleContributes χ (Sum.inr v) a₀
  swap
  · push Not at hne
    have : IsEmpty {a : ℂ // sLocalPoleContributes χ (Sum.inr v) a} := ⟨fun a ↦ hne a.1 a.2⟩
    exact summable_empty
  obtain ⟨a₀, h₀⟩ := hne
  set p : ℝ := 2 * Real.pi / Real.log (v.val.asIdeal.absNorm : ℝ) with hp_def
  have hp : 0 < p := div_pos (by positivity)
    (Real.log_pos (by exact_mod_cast HeightOneSpectrum.one_lt_absNorm v.val))
  choose k hk using fun a : {a : ℂ // sLocalPoleContributes χ (Sum.inr v) a} ↦
    sLocalPoleContributes_finite_sub χ v h₀ a.2
  have hinj : Function.Injective k := by
    intro a b hab
    apply Subtype.ext
    have ha := hk a
    have hb := hk b
    rw [hab] at ha
    linear_combination ha - hb
  set g : ℤ → ℝ := fun m ↦ ((1 + ‖a₀ + (((m : ℝ) * p : ℝ) : ℂ) * Complex.I‖) ^ 2)⁻¹ with hg_def
  have hg : Summable g := by
    set κ : ℝ := ((1 + ‖a₀‖) / min p 1) ^ 2
    refine Summable.of_nonneg_of_le (fun m ↦ by positivity) (fun m ↦ ?_)
      (summable_inv_one_add_abs_sq_int.mul_left κ)
    have hmin : 0 < min p 1 := lt_min hp one_pos
    set y := ‖a₀ + (((m : ℝ) * p : ℝ) : ℂ) * Complex.I‖
    have h1 : ‖(((m : ℝ) * p : ℝ) : ℂ) * Complex.I‖ = |(m : ℝ)| * p := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_pos hp]
    have h2 : ‖(((m : ℝ) * p : ℝ) : ℂ) * Complex.I‖ ≤ ‖a₀‖ + y := by
      calc ‖(((m : ℝ) * p : ℝ) : ℂ) * Complex.I‖
          = ‖-a₀ + (a₀ + (((m : ℝ) * p : ℝ) : ℂ) * Complex.I)‖ := by ring_nf
        _ ≤ ‖-a₀‖ + y := norm_add_le _ _
        _ = ‖a₀‖ + y := by rw [norm_neg]
    have h3 : min p 1 * (1 + |(m : ℝ)|) ≤ 1 + |(m : ℝ)| * p := by
      have := min_le_left p 1
      have := min_le_right p 1
      nlinarith [abs_nonneg (m : ℝ)]
    have hkey : min p 1 * (1 + |(m : ℝ)|) ≤ (1 + ‖a₀‖) * (1 + y) := by
      nlinarith [norm_nonneg a₀, norm_nonneg (a₀ + (((m : ℝ) * p : ℝ) : ℂ) * Complex.I)]
    have hy : 0 < 1 + y := by positivity
    have hm : 0 < 1 + |(m : ℝ)| := by positivity
    have ha : 0 < 1 + ‖a₀‖ := by positivity
    have hsq : (min p 1 * (1 + |(m : ℝ)|)) ^ 2 ≤ ((1 + ‖a₀‖) * (1 + y)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hkey 2
    calc g m = ((1 + y) ^ 2)⁻¹ := rfl
      _ = (1 + ‖a₀‖) ^ 2 / ((1 + ‖a₀‖) * (1 + y)) ^ 2 := by field_simp
      _ ≤ (1 + ‖a₀‖) ^ 2 / (min p 1 * (1 + |(m : ℝ)|)) ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hsq
      _ = κ * ((1 + |(m : ℝ)|) ^ 2)⁻¹ := by
          simp only [κ]
          field_simp
  refine (hg.comp_injective hinj).congr fun a ↦ ?_
  have ha : a.1 = a₀ + (((k a : ℝ) * p : ℝ) : ℂ) * Complex.I := by
    linear_combination hk a
  simp only [Function.comp_apply, g, ha]

/-- The poles of the correcting factor in the strip are summable against `(1 + ‖z‖)⁻²`. -/
theorem sLocalRhoFactor_strip_poles_summable (χ : PontryaginDual Jₛ) (A : ℝ) :
    Summable (fun z : {z : ℂ // z.re ∈ Ioo (-A) 1 ∧
        meromorphicOrderAt (fun z ↦ sLocalRhoFactor (chart(χ) z)) z < 0} ↦
      ((1 + ‖z.1‖) ^ 2)⁻¹) := by
  classical
  set G : ℂ → ℝ := fun a ↦ ((1 + ‖a‖) ^ 2)⁻¹
  set T := {z : ℂ | z.re ∈ Ioo (-A) 1 ∧
    meromorphicOrderAt (fun z ↦ sLocalRhoFactor (chart(χ) z)) z < 0}
  set Xa := {a : ℂ | a.re ∈ Icc (-A) 1 ∧ ∃ w, sLocalPoleContributes χ (Sum.inl w) a}
  have hXa : Xa.Finite := sLocalPoleContributes_archimedean_finite_in_strip χ A
  set Λ : S → Set ℂ := fun v ↦ {a | sLocalPoleContributes χ (Sum.inr v) a}
  have hG0 (a : ℂ) : 0 ≤ G a := by positivity
  have hind (s : Set ℂ) (a : ℂ) : 0 ≤ s.indicator G a := Set.indicator_nonneg (fun a _ ↦ hG0 a) a
  have hsXa : Summable (Xa.indicator G) := by
    have : Finite Xa := hXa.to_subtype
    exact summable_subtype_iff_indicator.mp (Summable.of_finite)
  have hsΛ (v : S) : Summable ((Λ v).indicator G) :=
    summable_subtype_iff_indicator.mp (majorant_summable_place χ v)
  have hsum : Summable (fun a ↦ Xa.indicator G a + ∑ v, (Λ v).indicator G a) :=
    hsXa.add (summable_sum fun v _ ↦ hsΛ v)
  have hT : Summable (T.indicator G) := by
    refine Summable.of_nonneg_of_le (fun a ↦ hind T a) (fun a ↦ ?_) hsum
    have hsum0 : 0 ≤ ∑ v, (Λ v).indicator G a := Finset.sum_nonneg fun v _ ↦ hind (Λ v) a
    by_cases ha : a ∈ T
    · rw [Set.indicator_of_mem ha]
      obtain ⟨p, hp⟩ := (sLocalPoleContributes_exists_iff χ a).mp ha.2
      cases p with
      | inl w =>
        have hmem : a ∈ Xa := ⟨⟨ha.1.1.le, ha.1.2.le⟩, w, hp⟩
        rw [Set.indicator_of_mem hmem]
        linarith
      | inr v =>
        have hmem : a ∈ Λ v := hp
        have h1 : (Λ v).indicator G a ≤ ∑ u, (Λ u).indicator G a :=
          Finset.single_le_sum (fun u _ ↦ hind (Λ u) a) (Finset.mem_univ v)
        rw [Set.indicator_of_mem hmem] at h1
        linarith [hind Xa a]
    · rw [Set.indicator_of_notMem ha]
      linarith [hind Xa a]
  exact summable_subtype_iff_indicator.mpr hT

/-- Under cross-prime separation and uniform cleared decay of a set `B` of
tests on `-A - 1 ≤ Re ≤ 2`, the residues of `r^{-z} Z(f, z)` at the strip poles have a summable
majorant, uniform in `f ∈ B` and in `r` on a compact interval of positive reals.
Paper: Theorem 7.1.2.3, proof, pp. 322–323.
Reconstruction: Cauchy estimates on circles of radius `≍ (1 + ‖z‖)^{-d}` around the poles; the
radius is controlled by `SLocalCrossPrimeSeparation` across rational primes and by finiteness
over one prime, and the cleared decay beats the resulting polynomial loss. -/
theorem sLocalResidue_summableMajorant (χ : PontryaginDual Jₛ) (A : ℝ) (hA : 0 < A)
    (hsep : SLocalCrossPrimeSeparation χ) (B : Set Tests) (hB : SLocalClearedDecay χ (-A - 1) 2 B)
    (r₁ r₂ : ℝ) (hr₁ : 0 < r₁) :
    ∃ M : {z : ℂ // z.re ∈ Ioo (-A) 1 ∧
        meromorphicOrderAt (fun z ↦ sLocalRhoFactor (chart(χ) z)) z < 0} → ℝ,
      (∀ z, 0 ≤ M z) ∧ Summable M ∧ ∀ z, ∀ f ∈ B, ∀ r ∈ Icc r₁ r₂,
        ‖complexResidue (fun s ↦ (r : ℂ) ^ (-s) * sLocalIdelicZFunction f (chart(χ) s)) z.val‖ ≤
          M z := by
  classical
  obtain ⟨P, hP0, hProot, hdecay⟩ := hB
  obtain ⟨R, c, K, hR2, hc, hgen⟩ := majorant_generic χ A hA hsep P hP0
  set Kr : ℝ := Real.exp ((A + 2) * max |Real.log r₁| |Real.log r₂|) with hKr_def
  have hKr : 0 < Kr := Real.exp_pos _
  obtain ⟨CN, hCN⟩ := hdecay (K + 2)
  obtain ⟨C0, hC0⟩ := hdecay 0
  choose δe me hδe hδe2 hme hpe hsphe using fun z : {z : ℂ // z.re ∈ Ioo (-A) 1 ∧
      meromorphicOrderAt (fun z ↦ sLocalRhoFactor (chart(χ) z)) z < 0} ↦
    majorant_circle_exists χ P hProot z.1
  set Kgen : ℝ := Kr * (|CN| * 3 ^ (K + 2) / c) with hKgen_def
  have hKgen : 0 ≤ Kgen := by positivity
  set M : {z : ℂ // z.re ∈ Ioo (-A) 1 ∧
      meromorphicOrderAt (fun z ↦ sLocalRhoFactor (chart(χ) z)) z < 0} → ℝ := fun z ↦
    if R < ‖z.1‖ then Kgen * ((1 + ‖z.1‖) ^ 2)⁻¹ else δe z * (Kr * (|C0| / (1 ^ 0 * me z)))
    with hM_def
  -- points of a circle of radius at most `1/2` around a strip point lie in the decay strip
  have hre_w (z : ℂ) (hz : z.re ∈ Ioo (-A) 1) (δ : ℝ) (hδ2 : δ ≤ 1/2) (w : ℂ)
      (hw : w ∈ Metric.sphere z δ) : w.re ∈ Icc (-A - 1) 2 ∧ |w.re| ≤ A + 2 := by
    have hd : |w.re - z.re| ≤ 1/2 := by
      have := Complex.abs_re_le_norm (w - z)
      rw [Complex.sub_re, ← dist_eq_norm, Metric.mem_sphere.mp hw] at this
      linarith
    have h := abs_le.mp hd
    refine ⟨⟨by linarith [hz.1], by linarith [hz.2]⟩, abs_le.mpr ⟨by linarith [hz.1],
      by linarith [hz.2]⟩⟩
  refine ⟨M, fun z ↦ ?_, ?_, fun z f hf r hr ↦ ?_⟩
  · simp only [hM_def]
    split_ifs
    · positivity
    · have := hδe z
      have := hme z
      positivity
  · refine Summable.of_norm_bounded_eventually
      ((sLocalRhoFactor_strip_poles_summable χ A).mul_left Kgen) ?_
    have hfin : {w : ℂ | w ∈ Metric.closedBall (0 : ℂ) R ∧
        meromorphicOrderAt (fun z ↦ sLocalRhoFactor (chart(χ) z)) w < 0}.Finite :=
      sLocalRhoFactor_poles_finite_of_isCompact χ (isCompact_closedBall 0 R)
    refine Filter.eventually_cofinite.mpr ((hfin.preimage Subtype.val_injective.injOn).subset ?_)
    intro z hz
    simp only [Set.mem_ofPred_eq] at hz
    refine ⟨?_, z.2.2⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hzR
    push Not at hzR
    apply hz
    simp only [hM_def, hzR, ↓reduceIte]
    rw [Real.norm_of_nonneg (by positivity)]
  · have hr0 : 0 < r := hr₁.trans_le hr.1
    by_cases hzR : R < ‖z.1‖
    · obtain ⟨δ, hδ, hδ2, hpoles, hsph⟩ := hgen z.1 z.2.1 z.2.2 hzR
      have hz1 : 0 < 1 + ‖z.1‖ := by positivity
      obtain ⟨ℓ, hℓ_def⟩ : ∃ ℓ : ℝ, ℓ = (1 + ‖z.1‖) / 3 := ⟨_, rfl⟩
      have hℓ : 0 < ℓ := by rw [hℓ_def]; positivity
      have hbd := majorant_residue_bound χ P f hr0 (z := z.1) (δ := δ) (m := c / (1 + ‖z.1‖) ^ K)
        (ℓ := ℓ) (C := |CN|) (K := Kr) (N := K + 2) hδ (by positivity) hℓ hpoles hsph
        (fun w hw ↦ by
          apply pow_le_pow_left₀ hℓ.le
          have := norm_sub_norm_le z.1 w
          rw [← dist_eq_norm, dist_comm, Metric.mem_sphere.mp hw] at this
          rw [hℓ_def]
          linarith)
        (fun w hw hreg ↦ (hCN f hf w (hre_w z.1 z.2.1 δ hδ2 w hw).1 hreg).trans (le_abs_self _))
        (fun w hw ↦ norm_ofReal_cpow_neg_le hr₁ hr (hre_w z.1 z.2.1 δ hδ2 w hw).2)
      refine hbd.trans ?_
      simp only [hM_def, hzR, ↓reduceIte]
      have hX : 0 ≤ Kr * (|CN| / (ℓ ^ (K + 2) * (c / (1 + ‖z.1‖) ^ K))) := by positivity
      calc δ * (Kr * (|CN| / (ℓ ^ (K + 2) * (c / (1 + ‖z.1‖) ^ K))))
          ≤ 1 * (Kr * (|CN| / (ℓ ^ (K + 2) * (c / (1 + ‖z.1‖) ^ K)))) :=
            mul_le_mul_of_nonneg_right (by linarith) hX
        _ = Kgen * ((1 + ‖z.1‖) ^ 2)⁻¹ := by
            have h1 : (1 + ‖z.1‖) ≠ 0 := hz1.ne'
            have h2 : c ≠ 0 := hc.ne'
            rw [hℓ_def, hKgen_def, div_pow]
            simp only [pow_add]
            field_simp
    · have hbd := majorant_residue_bound χ P f hr0 (z := z.1) (δ := δe z) (m := me z) (ℓ := 1)
        (C := |C0|) (K := Kr) (N := 0) (hδe z) (hme z) one_pos (hpe z) (hsphe z)
        (fun w _ ↦ by simp)
        (fun w hw hreg ↦ (hC0 f hf w (hre_w z.1 z.2.1 (δe z) (hδe2 z) w hw).1 hreg).trans
          (le_abs_self _))
        (fun w hw ↦ norm_ofReal_cpow_neg_le hr₁ hr (hre_w z.1 z.2.1 (δe z) (hδe2 z) w hw).2)
      refine hbd.trans (le_of_eq ?_)
      simp only [hM_def, hzR, ↓reduceIte]

end Majorant

/-! ## The contour shift -/

/-- The cleared contour data for one test at a nonpolar edge: an entire clearing function
`Q = P E` (the clearing polynomial times the finite clearing factor), an abscissa
`σ₂ ∈ (0, 1)` free of roots of `P`, and heights `T` (Lemma 7.1.1.1), with the hypotheses of
`tendsto_residueSum_of_clearedDecay`. -/
private theorem contour_setup (χ : PontryaginDual Jₛ) (A : ℝ) (hA : 0 < A)
    (hedge : SLocalNonpolarEdge χ A) (f : Tests) :
    ∃ (Q : ℂ → ℂ) (σ₂ K : ℝ) (T : ℤ → ℝ), σ₂ ∈ Ioo (0 : ℝ) 1 ∧ Differentiable ℂ Q ∧
      (∀ N : ℕ, ∃ C : ℝ, ∀ z : ℂ, z.re ∈ Icc (-A - 1) 2 →
        0 ≤ meromorphicOrderAt (fun z ↦ sLocalIdelicZFunction f (chart(χ) z)) z →
        ‖z‖ ^ N * ‖Q z * sLocalIdelicZFunction f (chart(χ) z)‖ ≤ C) ∧
      (∀ σ ∈ ({-A, σ₂} : Set ℝ), ∀ y : ℝ, Q ((σ : ℂ) + (y : ℂ) * Complex.I) ≠ 0) ∧
      (∃ c > (0 : ℝ), ∀ᶠ y : ℝ in comap abs atTop, ∀ σ ∈ ({-A, σ₂} : Set ℝ),
        c ≤ ‖Q ((σ : ℂ) + (y : ℂ) * Complex.I)‖) ∧
      0 ≤ K ∧
      (∀ k : ℤ, (0 ≤ k → T k ∈ Ioo ((k : ℝ) + K) (k + K + 1)) ∧
        (k < 0 → T k ∈ Ioo ((k : ℝ) - K - 1) (k - K))) ∧
      (∃ c > (0 : ℝ), ∀ k : ℤ, ∀ σ ∈ Icc (-A - 1) 2,
        c ≤ ‖Q ((σ : ℂ) + (T k : ℂ) * Complex.I)‖) := by
  classical
  obtain ⟨P, hP0, hProot, hPdecay⟩ := sLocalClearedDecay_singleton χ (-A - 1) 2 f
  obtain ⟨σ₂, hσ₂, hσ₂P⟩ := (Set.Ioo_infinite (zero_lt_one' ℝ)).exists_notMem_finset
    (P.roots.toFinset.image Complex.re)
  have hPσ₂ (y : ℝ) : P.eval ((σ₂ : ℂ) + (y : ℂ) * Complex.I) ≠ 0 := by
    intro h0
    exact hσ₂P (Finset.mem_image.mpr ⟨_, Multiset.mem_toFinset.mpr
      ((Polynomial.mem_roots hP0).mpr h0), by simp⟩)
  have hPA (y : ℝ) : P.eval (((-A : ℝ) : ℂ) + (y : ℂ) * Complex.I) ≠ 0 := by
    intro h0
    exact (not_lt.mpr (hedge _ (by simp))) (hProot _ h0)
  let N : S → ℕ := fun v ↦ v.val.asIdeal.absNorm
  have hN (v : S) : 1 < N v := HeightOneSpectrum.one_lt_absNorm v.val
  let a : S → ℂ := fun v ↦ if SLocalUnramifiedAt χ v then sLocalUniformizerPhase χ v else 0
  have ha (v : S) : a v = 0 ∨ ‖a v‖ = 1 := by
    by_cases hv : SLocalUnramifiedAt χ v
    · exact Or.inr (by simp only [a, ite_eq_left hv]; exact norm_sLocalUniformizerPhase χ v)
    · exact Or.inl (ite_eq_right hv)
  have hE (z : ℂ) : sLocalFiniteEulerClearing χ z = ∏ v, (1 - a v * ((N v : ℕ) : ℂ) ^ (-z)) :=
    sLocalFiniteEulerClearing_eq_prod χ z
  obtain ⟨R₀, cP, hcP, hPlow⟩ := polynomial_exists_norm_ge _ hP0
  obtain ⟨cE, hcE, hEh⟩ := exists_eulerProduct_heights a N hN (-A - 1) 2
  obtain ⟨c₁, hc₁, hE₁⟩ := exists_eulerProduct_lowerBound a N hN ha (σ := -A) (by linarith)
  obtain ⟨c₂, hc₂, hE₂⟩ := exists_eulerProduct_lowerBound a N hN ha (σ := σ₂) hσ₂.1.ne'
  simp_rw [← hE] at hEh hE₁ hE₂
  obtain ⟨T, K, hK, hT, hQT⟩ := exists_heights_lowerBound_mul
    (Q := fun z ↦ P.eval z * sLocalFiniteEulerClearing χ z) (P := fun z ↦ P.eval z)
    (E := sLocalFiniteEulerClearing χ) (fun z ↦ rfl) hcP hPlow hcE hEh
  have hside := exists_lowerBound_mul_verticalLines (P := fun z ↦ P.eval z)
    (E := sLocalFiniteEulerClearing χ) (σ₁ := -A) (σ₂ := σ₂) hcP hPlow hc₁ hE₁ hc₂ hE₂
  refine ⟨fun z ↦ P.eval z * sLocalFiniteEulerClearing χ z, σ₂, K, T, hσ₂, ?_, ?_, ?_,
    hside, hK, hT, hQT⟩
  · have hEd : Differentiable ℂ (sLocalFiniteEulerClearing χ) := by
      rw [show sLocalFiniteEulerClearing χ = _ from funext hE]
      exact differentiable_eulerProduct a N hN
    exact P.differentiable.mul hEd
  · intro n
    obtain ⟨C, hC⟩ := hPdecay n
    exact ⟨C, fun z hz hz' ↦ hC f (Set.mem_singleton f) z hz hz'⟩
  · intro σ hσ y
    refine mul_ne_zero ?_ ?_
    · rcases hσ with rfl | rfl
      · exact hPA y
      · exact hPσ₂ y
    · rcases hσ with rfl | rfl
      · exact norm_ne_zero_iff.mp (hc₁.trans_le (hE₁ y)).ne'
      · exact norm_ne_zero_iff.mp (hc₂.trans_le (hE₂ y)).ne'

/-- Paper: Theorem 7.1.2.3, proof, pp. 321–322, and Theorem B.3.2.1, p. 606.
At a nonpolar edge, along suitable escaping heights, the joint residue sums over the strip
`-A < Re < 1` converge to θ minus the conjugate character times the normalized integral on
`Re = -A`. The heights come from the finite Euler product (Lemma 7.1.1.1). -/
theorem sLocalHomogeneousAdelicTheta_tendsto_jointResidueSum (χ : PontryaginDual Jₛ) (A : ℝ)
    (hA : 0 < A) (hedge : SLocalNonpolarEdge χ A) (f : Tests) :
    ∃ lo hi : ℕ → ℝ, Tendsto lo atTop atBot ∧ Tendsto hi atTop atTop ∧ ∀ g : Jₛ,
      Tendsto (fun n ↦ ∑ a ∈ sLocalStripPoles χ A hA (lo n, hi n), sLocalResidueTerm χ f g a)
        atTop (𝓝 (θ(χ) f g - star (χ g : ℂ) *
          (verticalLineIntegral (fun z ↦ (((normₛ g).val : ℝ) : ℂ) ^ (-z) *
            sLocalIdelicZFunction f (chart(χ) z)) (-A) / (2 * (Real.pi : ℂ) * Complex.I)))) := by
  obtain ⟨Q, σ₂, K, T, hσ₂, hQ, hdecay, hsideQ, hsideQ', hK, hT, hQT⟩ :=
    contour_setup χ A hA hedge f
  have hZ (z : ℂ) : MeromorphicNFAt (fun z ↦ sLocalIdelicZFunction f (chart(χ) z)) z :=
    sLocalIdelicZFunction_meromorphic f χ (mem_univ z)
  have hZR (z : ℂ) (hz : 0 ≤ meromorphicOrderAt (fun z ↦ sLocalRhoFactor (chart(χ) z)) z) :
      0 ≤ meromorphicOrderAt (fun z ↦ sLocalIdelicZFunction f (chart(χ) z)) z := by
    have h := sLocalIdelicZFunction_poles f χ z
    rwa [min_eq_left hz] at h
  have hsideZ (y : ℝ) : 0 ≤ meromorphicOrderAt (fun z ↦ sLocalIdelicZFunction f (chart(χ) z))
      (((-A : ℝ) : ℂ) + (y : ℂ) * Complex.I) := hZR _ (hedge _ (by simp))
  have hright (z : ℂ) (hz : σ₂ ≤ z.re) :
      0 ≤ meromorphicOrderAt (fun z ↦ sLocalIdelicZFunction f (chart(χ) z)) z :=
    (sLocalIdelicZFunction_analyticAt_of_re_pos χ f (hσ₂.1.trans_le hz)).meromorphicOrderAt_nonneg
  have hpoles (h : ℝ × ℝ) (ρ : ℂ) : ρ ∈ sLocalStripPoles χ A hA h ↔ ρ.re ∈ Ioo (-A) 1 ∧
      ρ.im ∈ Ioo h.1 h.2 ∧ meromorphicOrderAt (fun z ↦ sLocalRhoFactor (chart(χ) z)) ρ < 0 :=
    Set.Finite.mem_toFinset _
  have hshift (r : ℝ) (hr : 0 < r) := tendsto_residueSum_of_clearedDecay
    (R := fun z ↦ sLocalRhoFactor (chart(χ) z)) (σ₃ := 1) (r := r) hZ hZR hQ hdecay
    (by linarith) (by linarith [hσ₂.1]) (by linarith [hσ₂.2]) hσ₂.2.le hr hsideQ hsideQ'
    hsideZ hright hK hT hQT (sLocalStripPoles χ A hA) hpoles
  refine ⟨fun n ↦ T (-(n : ℤ)), fun n ↦ T n, ?_, ?_, fun g ↦ ?_⟩
  · have hbound (n : ℕ) : T (-(n : ℤ)) ≤ -(n : ℝ) + (K + 1) := by
      rcases Nat.eq_zero_or_pos n with h0 | hn
      · subst h0
        have := ((hT 0).1 le_rfl).2
        simp only [Int.cast_zero, zero_add] at this
        simp only [Nat.cast_zero, neg_zero, zero_add]
        linarith
      · have := ((hT (-(n : ℤ))).2 (by omega)).2
        push_cast at this
        linarith
    exact tendsto_atBot_mono hbound (tendsto_atBot_add_const_right _ _
      (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop))
  · refine tendsto_atTop_mono (fun n ↦ ?_) tendsto_natCast_atTop_atTop
    have := ((hT (n : ℤ)).1 (by positivity)).1
    push_cast at this
    linarith
  · have hr : (0 : ℝ) < ((normₛ g).val : ℝ) := NNReal.coe_pos.mpr (Units.zero_lt _)
    obtain ⟨-, hlim⟩ := hshift _ hr
    obtain ⟨hVI1, -⟩ := hshift 1 one_pos
    have hZint : Complex.VerticalIntegrable
        (fun z ↦ sLocalIdelicZFunction f (chart(χ) z)) σ₂ := by
      have := hVI1 σ₂ (by simp)
      simpa using this
    have hθ := sLocalTheta_eq_mellinInv χ f hσ₂.1 hZint g
    rw [mellinInv_eq_verticalLineIntegral] at hθ
    convert hlim.const_mul (star (χ g : ℂ)) using 1
    · funext n
      rw [Finset.mul_sum]
      rfl
    · rw [hθ]
      ring_nf

/-! ## The converse

The proof of `sLocalCrossPrimeSeparation_of_tendsto_separatePlaceSums`. If separation fails for
two places `v, w` over distinct primes, there are poles `s_j` of `v` at which
`D(s_j) = 1 - χ_w(π_w) q_w^{-s_j}` is smaller than every inverse polynomial. A gliding hump
chooses a sparse subsequence and coefficients `c_j` with `|c_j| ≥ |D(s_j)|`, and the product test
`f = (Σ_j c_j φ |x|_∞^{-i Im s_j}) ⊗ 1_{O_v} ⊗ 1_{O_w} ⊗ 1_{H_u}` has residues at the `s_j`
bounded below. The terms of a convergent separate place sum tend to zero; contradiction. -/

section Converse

/-! ### Terms of a convergent separate place sum tend to zero -/

/-- A pole contributed by a finite place lies on the imaginary axis. -/
private theorem re_eq_zero_of_finitePole (χ : PontryaginDual Jₛ) {u : S} {a : ℂ}
    (ha : sLocalPoleContributes χ (Sum.inr u) a) : a.re = 0 := by
  have h := ((sLocalPoleContributes_finite_iff_phase χ u a).mp ha).2
  have hq : (1 : ℝ) < (u.val.asIdeal.absNorm : ℝ) := by
    exact_mod_cast HeightOneSpectrum.one_lt_absNorm u.val
  have hn := congrArg norm h
  rw [norm_mul, norm_sLocalUniformizerPhase, one_mul, norm_one,
    Complex.norm_natCast_cpow_of_pos (by exact_mod_cast (zero_lt_one.trans hq))] at hn
  have hlog := congrArg Real.log hn
  rw [Real.log_rpow (zero_lt_one.trans hq), Real.log_one] at hlog
  have := (mul_eq_zero.mp hlog).resolve_right (Real.log_pos hq).ne'
  simpa using this

/-- Two poles contributed by one finite place `u` whose ordinates differ by less than the period
`2π / log q_u` coincide. -/
private theorem eq_of_finitePoles_of_abs_im_sub_lt (χ : PontryaginDual Jₛ) {u : S} {a b : ℂ}
    (ha : sLocalPoleContributes χ (Sum.inr u) a) (hb : sLocalPoleContributes χ (Sum.inr u) b)
    (hab : |b.im - a.im| < 2 * Real.pi / Real.log (u.val.asIdeal.absNorm : ℝ)) : b = a := by
  have hq : (1 : ℝ) < (u.val.asIdeal.absNorm : ℝ) := by
    exact_mod_cast HeightOneSpectrum.one_lt_absNorm u.val
  have hlog : 0 < Real.log (u.val.asIdeal.absNorm : ℝ) := Real.log_pos hq
  have hα : sLocalUniformizerPhase χ u ≠ 0 := by
    intro h0; have := norm_sLocalUniformizerPhase χ u; rw [h0, norm_zero] at this; norm_num at this
  have h1 := ((sLocalPoleContributes_finite_iff_phase χ u a).mp ha).2
  have h2 := ((sLocalPoleContributes_finite_iff_phase χ u b).mp hb).2
  have heq : ((u.val.asIdeal.absNorm : ℕ) : ℂ) ^ (-a) = ((u.val.asIdeal.absNorm : ℕ) : ℂ) ^ (-b) :=
    mul_left_cancel₀ hα (h1.trans h2.symm)
  have hq0 : ((u.val.asIdeal.absNorm : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast (zero_lt_one.trans hq).ne'
  rw [Complex.cpow_def_of_ne_zero hq0, Complex.cpow_def_of_ne_zero hq0,
    Complex.exp_eq_exp_iff_exists_int] at heq
  obtain ⟨n, hn⟩ := heq
  have hlogc : Complex.log ((u.val.asIdeal.absNorm : ℕ) : ℂ) =
      ((Real.log (u.val.asIdeal.absNorm : ℝ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, Complex.ofReal_log (Nat.cast_nonneg _)]
  rw [hlogc] at hn
  have him := congrArg Complex.im hn
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re,
    Complex.neg_im, zero_mul, add_zero, Complex.add_im, Complex.intCast_re, Complex.intCast_im,
    Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero, sub_zero, mul_one, zero_add] at him
  norm_num at him
  have hn0 : n = 0 := by
    have h2pi : 0 < 2 * Real.pi := by positivity
    have hkey : (n : ℝ) * (2 * Real.pi) =
        Real.log (u.val.asIdeal.absNorm : ℝ) * (b.im - a.im) := by
      linarith
    have habs : |(n : ℝ)| * (2 * Real.pi) < 2 * Real.pi := by
      have := congrArg abs hkey
      rw [abs_mul (n : ℝ) (2 * Real.pi), abs_mul (Real.log _) (b.im - a.im),
        abs_of_pos h2pi, abs_of_pos hlog] at this
      rw [this]
      calc Real.log (u.val.asIdeal.absNorm : ℝ) * |b.im - a.im|
          < Real.log (u.val.asIdeal.absNorm : ℝ) *
              (2 * Real.pi / Real.log (u.val.asIdeal.absNorm : ℝ)) := by gcongr
        _ = 2 * Real.pi := by field_simp
    have h1' : |(n : ℝ)| < 1 := by nlinarith
    have : |n| < 1 := by exact_mod_cast h1'
    exact abs_lt.mp this |>.elim (fun h h' ↦ by omega)
  rw [hn0] at hn
  simp only [Int.cast_zero, zero_mul, add_zero] at hn
  have hlog0 : ((Real.log (u.val.asIdeal.absNorm : ℝ) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hlog.ne'
  have := mul_left_cancel₀ hlog0 hn
  exact (neg_inj.mp this).symm

/-- Membership in the strip pole finset. -/
private theorem mem_sLocalStripPoles {χ : PontryaginDual Jₛ} {A : ℝ} {hA : 0 < A} {h : ℝ × ℝ}
    {a : ℂ} : a ∈ sLocalStripPoles χ A hA h ↔ a.re ∈ Ioo (-A) 1 ∧ a.im ∈ Ioo h.1 h.2 ∧
      meromorphicOrderAt (fun z ↦ sLocalRhoFactor (chart(χ) z)) a < 0 := by
  unfold sLocalStripPoles
  exact Set.Finite.mem_toFinset _

open Classical in
/-- In the fiber of a finite place `u`, if two windows differ by exactly one pole `a`, up to
poles within one period of `a`, then the partial sums differ by the term at `a`. -/
private theorem fiber_sum_sub_eq (χ : PontryaginDual Jₛ) (A : ℝ) (hA : 0 < A)
    (assign : ℂ → Places) (hassign : IsValidPoleAssignment χ assign) (u : S) (term : ℂ → ℂ)
    (h₁ h₂ : ℝ × ℝ) (a : ℂ)
    (ha : a ∈ (sLocalStripPoles χ A hA h₁).filter (assign · = Sum.inr u))
    (ha' : a ∉ (sLocalStripPoles χ A hA h₂).filter (assign · = Sum.inr u))
    (hsub : (sLocalStripPoles χ A hA h₂).filter (assign · = Sum.inr u) ⊆
      (sLocalStripPoles χ A hA h₁).filter (assign · = Sum.inr u))
    (hclose : ∀ b ∈ (sLocalStripPoles χ A hA h₁).filter (assign · = Sum.inr u),
      b ∉ (sLocalStripPoles χ A hA h₂).filter (assign · = Sum.inr u) →
      |b.im - a.im| < 2 * Real.pi / Real.log (u.val.asIdeal.absNorm : ℝ)) :
    (∑ b ∈ (sLocalStripPoles χ A hA h₁).filter (assign · = Sum.inr u), term b) -
      ∑ b ∈ (sLocalStripPoles χ A hA h₂).filter (assign · = Sum.inr u), term b = term a := by
  have hpole (b : ℂ) (hb : b ∈ (sLocalStripPoles χ A hA h₁).filter (assign · = Sum.inr u)) :
      sLocalPoleContributes χ (Sum.inr u) b := by
    obtain ⟨hb1, hb2⟩ := Finset.mem_filter.mp hb
    have := hassign b (mem_sLocalStripPoles.mp hb1).2.2
    rwa [hb2] at this
  have hdiff : (sLocalStripPoles χ A hA h₁).filter (assign · = Sum.inr u) \
      (sLocalStripPoles χ A hA h₂).filter (assign · = Sum.inr u) = {a} := by
    ext b
    simp only [Finset.mem_sdiff, Finset.mem_singleton]
    constructor
    · rintro ⟨hb, hb'⟩
      exact eq_of_finitePoles_of_abs_im_sub_lt χ (hpole a ha) (hpole b hb) (hclose b hb hb')
    · rintro rfl
      exact ⟨ha, ha'⟩
  rw [← Finset.sum_sdiff hsub, hdiff, Finset.sum_singleton, add_sub_cancel_right]

open Classical in
/-- Enlarging the window of ordinates enlarges the fiber of the strip pole finset. -/
private theorem fiber_subset_of_Ioo_subset {χ : PontryaginDual Jₛ} {A : ℝ} {hA : 0 < A}
    {assign : ℂ → Places} {u : Places} {h₁ h₂ : ℝ × ℝ}
    (hsub : Ioo h₂.1 h₂.2 ⊆ Ioo h₁.1 h₁.2) :
    (sLocalStripPoles χ A hA h₂).filter (assign · = u) ⊆
      (sLocalStripPoles χ A hA h₁).filter (assign · = u) := by
  intro b hb
  obtain ⟨hb1, hb2⟩ := Finset.mem_filter.mp hb
  obtain ⟨r1, r2, r3⟩ := mem_sLocalStripPoles.mp hb1
  exact Finset.mem_filter.mpr ⟨mem_sLocalStripPoles.mpr ⟨r1, hsub r2, r3⟩, hb2⟩

/-- Two values within `ε/2` of `L` differ by less than `ε`. -/
private theorem norm_sub_lt_of_dist_lt_half {x y L : ℂ} {ε : ℝ} (hx : dist x L < ε / 2)
    (hy : dist y L < ε / 2) : ‖x - y‖ < ε := by
  rw [dist_eq_norm] at hx hy
  calc ‖x - y‖ = ‖(x - L) - (y - L)‖ := by ring_nf
    _ ≤ ‖x - L‖ + ‖y - L‖ := norm_sub_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hx hy
    _ = ε := by ring

open Classical in
/-- Paper: Theorem 7.1.2.3, pp. 318, 322 (the converse, #7279). The terms of a convergent
separate place sum at a finite place tend to zero: beyond some height, every pole of the fiber
has a small term. -/
private theorem exists_height_term_small (χ : PontryaginDual Jₛ) (A : ℝ) (hA : 0 < A)
    (assign : ℂ → Places) (hassign : IsValidPoleAssignment χ assign) (u : S) (term : ℂ → ℂ)
    {L : ℂ}
    (hL : Tendsto (fun h : ℝ × ℝ ↦ ∑ a ∈ (sLocalStripPoles χ A hA h).filter
      (assign · = Sum.inr u), term a) (atBot ×ˢ atTop) (𝓝 L))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℝ, ∀ a : ℂ, a.re ∈ Ioo (-A) 1 →
      meromorphicOrderAt (fun z ↦ sLocalRhoFactor (chart(χ) z)) a < 0 →
      assign a = Sum.inr u → T < |a.im| → ‖term a‖ < ε := by
  set P : ℝ := 2 * Real.pi / Real.log (u.val.asIdeal.absNorm : ℝ) with hP
  have hq : (1 : ℝ) < (u.val.asIdeal.absNorm : ℝ) := by
    exact_mod_cast HeightOneSpectrum.one_lt_absNorm u.val
  have hPpos : 0 < P := div_pos (by positivity) (Real.log_pos hq)
  have hev := (Metric.tendsto_nhds.mp hL) (ε / 2) (half_pos hε)
  obtain ⟨p, -, hp⟩ := (atBot_basis.prod atTop_basis).eventually_iff.mp hev
  refine ⟨max |p.1| |p.2| + P, fun a hre hord hfib hT ↦ ?_⟩
  set S' : ℝ × ℝ → ℂ := fun h ↦ ∑ a ∈ (sLocalStripPoles χ A hA h).filter
    (assign · = Sum.inr u), term a
  have hmem (h : ℝ × ℝ) (hh : a.im ∈ Ioo h.1 h.2) :
      a ∈ (sLocalStripPoles χ A hA h).filter (assign · = Sum.inr u) :=
    Finset.mem_filter.mpr ⟨mem_sLocalStripPoles.mpr ⟨hre, hh, hord⟩, hfib⟩
  have hnotmem (h : ℝ × ℝ) (hh : a.im ∉ Ioo h.1 h.2) :
      a ∉ (sLocalStripPoles χ A hA h).filter (assign · = Sum.inr u) := fun h' ↦
    hh (mem_sLocalStripPoles.mp (Finset.mem_filter.mp h').1).2.1
  have hwin (h₁ h₂ : ℝ × ℝ) (hsub : Ioo h₂.1 h₂.2 ⊆ Ioo h₁.1 h₁.2) :=
    fiber_subset_of_Ioo_subset (χ := χ) (hA := hA) (assign := assign) (u := Sum.inr u) hsub
  have hlt (h₁ h₂ : ℝ × ℝ) (hh₁ : h₁ ∈ Iic p.1 ×ˢ Ici p.2) (hh₂ : h₂ ∈ Iic p.1 ×ˢ Ici p.2)
      (heq : S' h₁ - S' h₂ = term a) : ‖term a‖ < ε := by
    rw [← heq]
    exact norm_sub_lt_of_dist_lt_half (hp hh₁) (hp hh₂)
  have hp1 := le_abs_self p.1
  have hp1' := neg_abs_le p.1
  have hp2 := le_abs_self p.2
  have hp2' := neg_abs_le p.2
  have hm1 := le_max_left |p.1| |p.2|
  have hm2 := le_max_right |p.1| |p.2|
  rcases le_or_gt 0 a.im with him | him
  · rw [abs_of_nonneg him] at hT
    refine hlt (p.1, a.im + P / 2) (p.1, a.im - P / 2) ⟨Set.mem_Iic.mpr le_rfl, by simp; linarith⟩
      ⟨Set.mem_Iic.mpr le_rfl, by simp; linarith⟩ ?_
    refine fiber_sum_sub_eq χ A hA assign hassign u term _ _ a
      (hmem _ ⟨by simp; linarith, by simp; linarith⟩)
      (hnotmem _ fun h ↦ by have := h.2; simp only at this; linarith)
      (hwin _ _ (Ioo_subset_Ioo le_rfl (by linarith))) fun b hb hb' ↦ ?_
    have hbim := (mem_sLocalStripPoles.mp (Finset.mem_filter.mp hb).1).2.1
    have hbim' : b.im ∉ Ioo p.1 (a.im - P / 2) := fun h' ↦ hb' (Finset.mem_filter.mpr
      ⟨mem_sLocalStripPoles.mpr ⟨(mem_sLocalStripPoles.mp (Finset.mem_filter.mp hb).1).1, h',
        (mem_sLocalStripPoles.mp (Finset.mem_filter.mp hb).1).2.2⟩,
        (Finset.mem_filter.mp hb).2⟩)
    simp only [mem_Ioo, not_and, not_lt] at hbim hbim'
    have := hbim' hbim.1
    rw [abs_lt]; constructor <;> linarith [hbim.2]
  · rw [abs_of_neg him] at hT
    refine hlt (a.im - P / 2, p.2) (a.im + P / 2, p.2) ⟨by simp; linarith, Set.mem_Ici.mpr le_rfl⟩
      ⟨by simp; linarith, Set.mem_Ici.mpr le_rfl⟩ ?_
    refine fiber_sum_sub_eq χ A hA assign hassign u term _ _ a
      (hmem _ ⟨by simp; linarith, by simp; linarith⟩)
      (hnotmem _ fun h ↦ by have := h.1; simp only at this; linarith)
      (hwin _ _ (Ioo_subset_Ioo (by linarith) le_rfl)) fun b hb hb' ↦ ?_
    have hbim := (mem_sLocalStripPoles.mp (Finset.mem_filter.mp hb).1).2.1
    have hbim' : b.im ∉ Ioo (a.im + P / 2) p.2 := fun h' ↦ hb' (Finset.mem_filter.mpr
      ⟨mem_sLocalStripPoles.mpr ⟨(mem_sLocalStripPoles.mp (Finset.mem_filter.mp hb).1).1, h',
        (mem_sLocalStripPoles.mp (Finset.mem_filter.mp hb).1).2.2⟩,
        (Finset.mem_filter.mp hb).2⟩)
    simp only [mem_Ioo, not_and, not_lt] at hbim hbim'
    have : b.im ≤ a.im + P / 2 := by
      by_contra hc; push Not at hc; linarith [hbim' hc, hbim.2]
    rw [abs_lt]; constructor <;> linarith [hbim.1]

/-- At the identity class the residue term is the residue of the Z-function itself. -/
private theorem sLocalResidueTerm_one (χ : PontryaginDual Jₛ) (f : Tests) (a : ℂ) :
    sLocalResidueTerm χ f 1 a =
      complexResidue (fun z ↦ sLocalIdelicZFunction f (chart(χ) z)) a := by
  simp [sLocalResidueTerm]

/-- A point of the imaginary axis has norm `|Im|`. -/
private theorem norm_eq_abs_im_of_re_eq_zero {z : ℂ} (hz : z.re = 0) : ‖z‖ = |z.im| := by
  have : z = (z.im : ℂ) * Complex.I := Complex.ext (by simp [hz]) (by simp)
  rw [this, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  simp

open Classical in
/-- Paper: Theorem 7.1.2.3, pp. 318, 322–323 (the converse, #7279). If the separate place sums
at the identity class converge for one test `f`, then `f` cannot have residues bounded below at
an injective sequence of poles of a finite place whose norms grow at least linearly. -/
private theorem false_of_large_residues (χ : PontryaginDual Jₛ) (A : ℝ) (hA : 0 < A)
    (assign : ℂ → Places) (hassign : IsValidPoleAssignment χ assign) (f : Tests)
    (h : ∀ v : Places, ∃ L : ℂ,
      Tendsto (fun h : ℝ × ℝ ↦ ∑ a ∈ (sLocalStripPoles χ A hA h).filter (assign · = v),
        sLocalResidueTerm χ f 1 a) (atBot ×ˢ atTop) (𝓝 L))
    (v : S) (s : ℕ → ℂ) (hs : ∀ j, sLocalPoleContributes χ (Sum.inr v) (s j))
    (hinj : Injective s) (hlin : ∀ j : ℕ, (j : ℝ) ≤ ‖s j‖) {δ : ℝ} (hδ : 0 < δ)
    (hres : ∀ j, δ ≤ ‖complexResidue (fun z ↦ sLocalIdelicZFunction f (chart(χ) z)) (s j)‖) :
    False := by
  have hre (j : ℕ) : (s j).re = 0 := re_eq_zero_of_finitePole χ (hs j)
  have hord (j : ℕ) : meromorphicOrderAt (fun z ↦ sLocalRhoFactor (chart(χ) z)) (s j) < 0 :=
    (sLocalPoleContributes_exists_iff χ (s j)).mpr ⟨Sum.inr v, hs j⟩
  have hstrip (j : ℕ) : (s j).re ∈ Ioo (-A) 1 := by rw [hre j]; exact ⟨by linarith, one_pos⟩
  obtain ⟨y, hy⟩ := Finite.exists_infinite_fiber (fun j ↦ assign (s j))
  have hI : (((fun j ↦ assign (s j)) ⁻¹' {y}) : Set ℕ).Infinite := Set.infinite_coe_iff.mp hy
  rcases y with w | u
  · apply ((hI.image hinj.injOn)).not_finite
    refine (sLocalPoleContributes_archimedean_finite_in_strip χ A).subset ?_
    rintro _ ⟨j, hj, rfl⟩
    have hj' : assign (s j) = Sum.inl w := hj
    have hc := hassign (s j) (hord j)
    rw [hj'] at hc
    exact ⟨⟨(hstrip j).1.le, (hstrip j).2.le⟩, w, hc⟩
  · obtain ⟨L, hL⟩ := h (Sum.inr u)
    obtain ⟨T, hT⟩ := exists_height_term_small χ A hA assign hassign u
      (sLocalResidueTerm χ f 1) hL hδ
    obtain ⟨j, hj, hjT⟩ := hI.exists_gt ⌈T⌉₊
    have hj' : assign (s j) = Sum.inr u := hj
    have hTj : T < |(s j).im| := by
      rw [← norm_eq_abs_im_of_re_eq_zero (hre j)]
      calc T ≤ ⌈T⌉₊ := Nat.le_ceil T
        _ < j := by exact_mod_cast hjT
        _ ≤ ‖s j‖ := hlin j
    have := hT (s j) (hstrip j) (hord j) hj' hTj
    rw [sLocalResidueTerm_one] at this
    exact absurd (hres j) (not_le.mpr this)

/-! ### Failure of separation gives poles of arbitrarily large height -/

/-- The poles of a finite place `v` of norm at most `R` form a finite set. -/
private theorem finite_finitePoles_norm_le (χ : PontryaginDual Jₛ) (v : S) (R : ℝ) :
    {s : ℂ | sLocalPoleContributes χ (Sum.inr v) s ∧ ‖s‖ ≤ R}.Finite := by
  set P : ℝ := 2 * Real.pi / Real.log (v.val.asIdeal.absNorm : ℝ) with hP
  have hq : (1 : ℝ) < (v.val.asIdeal.absNorm : ℝ) := by
    exact_mod_cast HeightOneSpectrum.one_lt_absNorm v.val
  have hPpos : 0 < P := div_pos (by positivity) (Real.log_pos hq)
  refine Set.Finite.of_finite_image (f := fun s : ℂ ↦ ⌊s.im / P⌋)
    ((Set.finite_Icc (⌊-R / P⌋ - 1) (⌊R / P⌋ + 1)).subset ?_) ?_
  · rintro _ ⟨s, ⟨-, hs⟩, rfl⟩
    have h1 : |s.im| ≤ R := (Complex.abs_im_le_norm s).trans hs
    have h2 : -R ≤ s.im := by linarith [neg_abs_le s.im]
    have h3 : s.im ≤ R := (le_abs_self _).trans h1
    refine ⟨?_, ?_⟩
    · have : ⌊-R / P⌋ ≤ ⌊s.im / P⌋ := Int.floor_le_floor (div_le_div_of_nonneg_right h2 hPpos.le)
      simp only; omega
    · have : ⌊s.im / P⌋ ≤ ⌊R / P⌋ := Int.floor_le_floor (div_le_div_of_nonneg_right h3 hPpos.le)
      simp only; omega
  · intro a ha b hb hab
    simp only at hab
    refine eq_of_finitePoles_of_abs_im_sub_lt χ hb.1 ha.1 ?_
    have h1 := Int.floor_le (a.im / P)
    have h2 := Int.lt_floor_add_one (a.im / P)
    have h3 := Int.floor_le (b.im / P)
    have h4 := Int.lt_floor_add_one (b.im / P)
    rw [hab] at h1 h2
    have h5 : |a.im / P - b.im / P| < 1 := by rw [abs_lt]; constructor <;> linarith
    rw [← sub_div, abs_div, abs_of_pos hPpos, div_lt_one hPpos] at h5
    exact h5

/-- Paper: Theorem 7.1.2.3 (the converse, #7279). If two-exponential separation fails for `v`
and `w`, then for every `c > 0`, `d` and `R` there is a pole `s` of `v` with `Re s = 0`,
`‖s‖ > R`, and `0 < |1 - χ_w(π_w) q_w^{-s}| < c (1 + ‖s‖)^{-d}`. -/
private theorem exists_large_bad_pole (χ : PontryaginDual Jₛ) (v w : S)
    (hv : SLocalUnramifiedAt χ v)
    (hfail : ¬ TwoExponentialSeparation v.val.asIdeal.absNorm w.val.asIdeal.absNorm
      (sLocalUniformizerPhase χ v) (sLocalUniformizerPhase χ w)) :
    ∀ c : ℝ, 0 < c → ∀ (d : ℕ) (R : ℝ), ∃ s, sLocalPoleContributes χ (Sum.inr v) s ∧
      s.re = 0 ∧ R < ‖s‖ ∧
      1 - sLocalUniformizerPhase χ w * ((w.val.asIdeal.absNorm : ℕ) : ℂ) ^ (-s) ≠ 0 ∧
      ‖1 - sLocalUniformizerPhase χ w * ((w.val.asIdeal.absNorm : ℕ) : ℂ) ^ (-s)‖ <
        c / (1 + ‖s‖) ^ d := by
  intro c hc d R
  set D : ℂ → ℂ := fun s ↦ 1 - sLocalUniformizerPhase χ w * ((w.val.asIdeal.absNorm : ℕ) : ℂ) ^ (-s)
  have hfin := (finite_finitePoles_norm_le χ v R).subset
    (show {s : ℂ | (sLocalPoleContributes χ (Sum.inr v) s ∧ ‖s‖ ≤ R) ∧ D s ≠ 0} ⊆ _ from
      fun s hs ↦ hs.1)
  set E := hfin.toFinset
  let m : ℝ := (insert 1 (E.image fun s ↦ ‖D s‖)).min' (Finset.insert_nonempty _ _)
  have hm : 0 < m := by
    rw [Finset.lt_min'_iff]
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr
    · exact one_pos
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hr
      exact norm_pos_iff.mpr (hfin.mem_toFinset.mp hs).2
  have hmD (s : ℂ) (hs : sLocalPoleContributes χ (Sum.inr v) s) (hR : ‖s‖ ≤ R) (hD : D s ≠ 0) :
      m ≤ ‖D s‖ :=
    Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
      (hfin.mem_toFinset.mpr ⟨⟨hs, hR⟩, hD⟩)))
  unfold TwoExponentialSeparation at hfail
  push Not at hfail
  obtain ⟨s, hP, hD, hlt⟩ := hfail (min c m) d (lt_min hc hm)
  have hpole : sLocalPoleContributes χ (Sum.inr v) s :=
    (sLocalPoleContributes_finite_iff_phase χ v s).mpr ⟨hv, hP⟩
  have hpow : 1 ≤ (1 + ‖s‖) ^ d := one_le_pow₀ (by linarith [norm_nonneg s])
  refine ⟨s, hpole, re_eq_zero_of_finitePole χ hpole, ?_, hD, ?_⟩
  · by_contra hR
    push Not at hR
    have h1 := hmD s hpole hR hD
    have h2 : min c m / (1 + ‖s‖) ^ d ≤ m :=
      (div_le_self (lt_min hc hm).le hpow).trans (min_le_right _ _)
    linarith
  · exact hlt.trans_le (div_le_div_of_nonneg_right (min_le_left _ _) (by positivity))

/-! ### Residues of the witnessing test -/

section Residues

open scoped Classical

attribute [local instance] converseInfiniteMeasurableSpace

local notation "mixed" => InfiniteAdeleRing.ringEquiv_mixedSpace F

/-- Paper: Theorem 7.1.2.3, pp. 318, 322–323 (the converse, #7279). If two-exponential separation
fails for places `v ≠ w` with unramified `χ`, there is a test `f` and an injective sequence of
poles `s_j` of `v`, with `‖s_j‖ ≥ j`, at which the residues of `Z(f, ·)` are bounded below. -/
private theorem exists_test_large_residues (χ : PontryaginDual Jₛ) (v w : S) (hvw : v ≠ w)
    (hv : SLocalUnramifiedAt χ v) (hw : SLocalUnramifiedAt χ w)
    (hfail : ¬ TwoExponentialSeparation v.val.asIdeal.absNorm w.val.asIdeal.absNorm
      (sLocalUniformizerPhase χ v) (sLocalUniformizerPhase χ w)) :
    ∃ (f : Tests) (s : ℕ → ℂ) (δ : ℝ), 0 < δ ∧
      (∀ j, sLocalPoleContributes χ (Sum.inr v) (s j)) ∧ Injective s ∧
      (∀ j : ℕ, (j : ℝ) ≤ ‖s j‖) ∧
      ∀ j, δ ≤ ‖complexResidue (fun z ↦ sLocalIdelicZFunction f (chart(χ) z)) (s j)‖ := by
  obtain ⟨b, hbr, hbre⟩ := exists_archimedean_bump χ
  have hK : ∀ u : ℝ, ‖(fun u : ℝ ↦ archBumpZeta χ b (u * Complex.I)) u‖ ≤ 4 ^ Fintype.card (InfinitePlace F) *
      ∫ a, b (mixed (archUnitsVal a)) ∂(Measure.pi (infiniteLocalMultiplicativeTamagawaMeasure F)) :=
    fun u ↦ norm_archBumpZeta_le χ b hbr (by simp)
  have hK0 : (fun u : ℝ ↦ archBumpZeta χ b (u * Complex.I)) 0 ≠ 0 := by
    simpa using archBumpZeta_zero_ne_zero χ b hbr hbre
  obtain ⟨s, c, hsP, hsmono, hslin, hcsum, hhump⟩ := exists_glidingHump _ hK hK0
    (fun s ↦ 1 - sLocalUniformizerPhase χ w * ((w.val.asIdeal.absNorm : ℕ) : ℂ) ^ (-s))
    (sLocalPoleContributes χ (Sum.inr v)) (exists_large_bad_pole χ v w hv hfail)
  have hcT : ∀ k : ℕ, Summable fun j ↦ ‖c j‖ * (1 + |(s j).im|) ^ k := fun k ↦
    Summable.of_nonneg_of_le (fun j ↦ by positivity)
      (fun j ↦ by gcongr; exact Complex.abs_im_le_norm _) (hcsum k)
  obtain ⟨f, κ, hκ, hZ⟩ := exists_productTest_zeta_eq χ v w hvw hv hw b hbr c (fun j ↦ (s j).im) hcT
  have hA := continuousOn_tsum_archBumpZeta χ b hbr c (fun j ↦ (s j).im)
    ((hcsum 0).congr fun j ↦ by simp)
  have hq : (1 : ℝ) < (v.val.asIdeal.absNorm : ℝ) := by
    exact_mod_cast HeightOneSpectrum.one_lt_absNorm v.val
  have hlog : 0 < Real.log (v.val.asIdeal.absNorm : ℝ) := Real.log_pos hq
  refine ⟨f, s, ‖κ‖ * ‖archBumpZeta χ b 0‖ / (2 * Real.log (v.val.asIdeal.absNorm : ℝ)),
    by have := norm_pos_iff.mpr hκ; have := norm_pos_iff.mpr (archBumpZeta_zero_ne_zero χ b hbr hbre)
       positivity,
    fun j ↦ (hsP j).1, fun i j h ↦ hsmono.injective (congrArg norm h), hslin, fun j ↦ ?_⟩
  obtain ⟨hpole, hre, hD⟩ := hsP j
  have hs := ((sLocalPoleContributes_finite_iff_phase χ v (s j)).mp hpole).2
  rw [complexResidue_zFunction_eq_of_cleared χ v w f κ _ hA hZ hs hre hD]
  have hAeq : (∑' k, c k * archBumpZeta χ b (s j - ((s k).im : ℂ) * Complex.I)) =
      ∑' k, c k * archBumpZeta χ b ((((s j).im - (s k).im : ℝ) : ℂ) * Complex.I) :=
    tsum_congr fun k ↦ by
      rw [show s j - ((s k).im : ℂ) * Complex.I = (((s j).im - (s k).im : ℝ) : ℂ) * Complex.I from
        Complex.ext (by simp [hre]) (by simp)]
  rw [hAeq, norm_div, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hlog]
  have hDpos := norm_pos_iff.mpr hD
  have hh := hhump j
  simp only [Complex.ofReal_zero, zero_mul] at hh
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hκ0 := norm_nonneg κ
  have hmul := mul_le_mul_of_nonneg_left hh
    (by positivity : 0 ≤ ‖κ‖ * (2 * Real.log (v.val.asIdeal.absNorm : ℝ)))
  nlinarith [hmul]

end Residues

/-! ### The converse -/

open Classical in
/-- Paper: Theorem 7.1.2.3, pp. 318, 322–323. If, for one valid assignment,
every separate place sum at the identity class converges for every test, then the pole lattices
are cross-prime separated. A failure of separation is witnessed by a product test whose
archimedean factor is large on a sparse sequence of nearly shared poles. -/
theorem sLocalCrossPrimeSeparation_of_tendsto_separatePlaceSums (χ : PontryaginDual Jₛ) (A : ℝ)
    (hA : 0 < A) (assign : ℂ → Places) (hassign : IsValidPoleAssignment χ assign)
    (h : ∀ (f : Tests) (v : Places), ∃ L : ℂ,
      Tendsto (fun h : ℝ × ℝ ↦ ∑ a ∈ (sLocalStripPoles χ A hA h).filter (assign · = v),
        sLocalResidueTerm χ f 1 a) (atBot ×ˢ atTop) (𝓝 L)) :
    SLocalCrossPrimeSeparation χ := by
  rw [sLocalCrossPrimeSeparation_iff_twoExponential]
  intro v w hvw hv hw
  by_contra hfail
  have hne : v ≠ w := fun h ↦ hvw (h ▸ rfl)
  obtain ⟨f, s, δ, hδ, hs, hinj, hlin, hres⟩ :=
    exists_test_large_residues χ v w hne hv hw hfail
  exact false_of_large_residues χ A hA assign hassign f (h f) v s hs hinj hlin hδ hres

end Converse

/-! ## Assembly and the final theorems -/

/-- The radii `|g|` of a compact set of S-idele classes lie in a compact interval of positive
reals. -/
private theorem exists_radius_bounds_of_isCompact {K : Set Jₛ} (hK : IsCompact K) :
    ∃ r₁ r₂ : ℝ, 0 < r₁ ∧ ∀ g ∈ K, ((normₛ g).val : ℝ) ∈ Icc r₁ r₂ := by
  have hc : Continuous fun g : Jₛ ↦ ((normₛ g).val : ℝ) :=
    NNReal.continuous_coe.comp
      (Units.continuous_val.comp (isProperMap_sIdeleQuotientNorm F S).continuous)
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, 1, one_pos, fun g hg ↦ hg.elim⟩
  obtain ⟨g₁, -, hmin⟩ := hK.exists_isMinOn hne hc.continuousOn
  obtain ⟨g₂, -, hmax⟩ := hK.exists_isMaxOn hne hc.continuousOn
  exact ⟨((normₛ g₁).val : ℝ), ((normₛ g₂).val : ℝ), NNReal.coe_pos.mpr (Units.zero_lt _),
    fun g hg ↦ ⟨hmin hg, hmax hg⟩⟩

/-- The residue term has the norm of the residue: the character is unitary. -/
private theorem norm_sLocalResidueTerm (χ : PontryaginDual Jₛ) (f : Tests) (g : Jₛ) (a : ℂ) :
    ‖sLocalResidueTerm χ f g a‖ = ‖complexResidue (fun z ↦ (((normₛ g).val : ℝ) : ℂ) ^ (-z) *
      sLocalIdelicZFunction f (chart(χ) z)) a‖ := by
  rw [sLocalResidueTerm, norm_mul, norm_star, Circle.norm_coe, one_mul]

open Classical in
/-- Paper: Theorem 7.1.2.3, pp. 318, 322. A summable majorant of the residue terms on a set `K`
gives uniform convergence on `K` of every separate place sum, to the sum over the fiber.
This is `tendstoUniformlyOn_separatePlacePartialSum_of_summable_bound` for the strip of the
expansion. -/
private theorem tendstoUniformlyOn_stripPlaceSum_of_majorant {X : Type*}
    (χ : PontryaginDual Jₛ) (A : ℝ) (hA : 0 < A) (assign : ℂ → Places)
    (term : ℂ → X → ℂ) (K : Set X)
    (M : {z : ℂ // z.re ∈ Ioo (-A) 1 ∧
      meromorphicOrderAt (fun z ↦ sLocalRhoFactor (chart(χ) z)) z < 0} → ℝ)
    (hM0 : ∀ z, 0 ≤ M z) (hM : Summable M) (hb : ∀ z, ∀ x ∈ K, ‖term z.val x‖ ≤ M z)
    (v : Places) :
    TendstoUniformlyOn
      (fun h x ↦ ∑ a ∈ (sLocalStripPoles χ A hA h).filter (assign · = v), term a x)
      (fun x ↦ ∑' z : {z : ℂ // z.re ∈ Ioo (-A) 1 ∧
          meromorphicOrderAt (fun z ↦ sLocalRhoFactor (chart(χ) z)) z < 0},
        if assign z.val = v then term z.val x else 0) (atBot ×ˢ atTop) K := by
  have h := tendstoUniformlyOn_separatePlacePartialSum_of_summable_bound (a := -A - 1) (b := 2)
    (sLocalRhoFactor_meromorphic χ).meromorphicOn (by linarith) (by norm_num) assign term K M
    hM0 hM hb v
  simp only at h
  convert h
  rfl

/-- A nonzero polynomial with no root on a vertical line is bounded below there by a positive
constant. -/
private theorem exists_lower_bound_polynomial_vertical (P : Polynomial ℂ) (σ : ℝ)
    (hP : ∀ y : ℝ, P.eval ((σ : ℂ) + (y : ℂ) * Complex.I) ≠ 0) :
    ∃ p : ℝ, 0 < p ∧ ∀ y : ℝ, p ≤ ‖P.eval ((σ : ℂ) + (y : ℂ) * Complex.I)‖ := by
  let g : ℝ → ℝ := fun y ↦ ‖P.eval ((σ : ℂ) + (y : ℂ) * Complex.I)‖
  have hg : Continuous g := by
    have : Continuous fun y : ℝ ↦ (σ : ℂ) + (y : ℂ) * Complex.I := by fun_prop
    exact (P.continuous.comp this).norm
  by_cases hdeg : 0 < P.degree
  · have hz : Tendsto (fun y : ℝ ↦ ‖(σ : ℂ) + (y : ℂ) * Complex.I‖) (cocompact ℝ) atTop := by
      refine tendsto_atTop_mono (fun y ↦ ?_) tendsto_norm_cocompact_atTop
      have h := Complex.abs_im_le_norm ((σ : ℂ) + (y : ℂ) * Complex.I)
      simpa using h
    obtain ⟨y₀, hy₀⟩ := hg.exists_forall_le (P.tendsto_norm_atTop hdeg hz)
    exact ⟨g y₀, norm_pos_iff.mpr (hP y₀), hy₀⟩
  · have hC := Polynomial.eq_C_of_degree_le_zero (not_lt.mp hdeg)
    refine ⟨g 0, norm_pos_iff.mpr (hP 0), fun y ↦ ?_⟩
    simp only [g]
    rw [hC, Polynomial.eval_C, Polynomial.eval_C]

/-- On a vertical line `Re z = -A` with `A > 0`, the finite clearing factor is bounded below by
a positive constant: each factor `1 - χ_v(π_v) q_v^{-z}` has modulus at least `q_v^A - 1`. -/
private theorem exists_lower_bound_finiteEulerClearing_edge (χ : PontryaginDual Jₛ) {A : ℝ}
    (hA : 0 < A) :
    ∃ e : ℝ, 0 < e ∧ ∀ y : ℝ,
      e ≤ ‖sLocalFiniteEulerClearing χ ((-A : ℝ) + (y : ℂ) * Complex.I)‖ := by
  classical
  have hq (v : S) : (1 : ℝ) < (v.val.asIdeal.absNorm : ℝ) := by
    exact_mod_cast HeightOneSpectrum.one_lt_absNorm v.val
  refine ⟨∏ v : S, (if SLocalUnramifiedAt χ v then
      (v.val.asIdeal.absNorm : ℝ) ^ A - 1 else 1), ?_, fun y ↦ ?_⟩
  · refine Finset.prod_pos fun v _ ↦ ?_
    split_ifs
    · exact sub_pos.mpr (Real.one_lt_rpow (hq v) hA)
    · exact one_pos
  · rw [sLocalFiniteEulerClearing_eq, norm_prod]
    refine Finset.prod_le_prod₀ (fun v _ ↦ ?_) (fun v _ ↦ ?_)
    · split_ifs
      · exact (sub_pos.mpr (Real.one_lt_rpow (hq v) hA)).le
      · exact zero_le_one
    · split_ifs with hv
      · have hn : ‖sLocalUniformizerPhase χ v *
            ((v.val.asIdeal.absNorm : ℕ) : ℂ) ^ (-((-A : ℝ) + (y : ℂ) * Complex.I))‖ =
            (v.val.asIdeal.absNorm : ℝ) ^ A := by
          rw [norm_mul, norm_sLocalUniformizerPhase, one_mul,
            Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero (by
              have := hq v; intro h; rw [h] at this; norm_num at this))]
          simp
        have h := norm_sub_norm_le (sLocalUniformizerPhase χ v *
          ((v.val.asIdeal.absNorm : ℕ) : ℂ) ^ (-((-A : ℝ) + (y : ℂ) * Complex.I))) 1
        rw [hn, norm_one, norm_sub_rev] at h
        exact h
      · simp

/-- Paper: Theorem 7.1.2.3, proof, p. 322. At a nonpolar edge, uniform cleared decay of a set of
tests bounds their Z-functions on the line `Re z = -A` by `K (1 + y²)⁻¹`, uniformly. -/
private theorem exists_edge_bound (χ : PontryaginDual Jₛ) (A : ℝ) (hA : 0 < A)
    (hedge : SLocalNonpolarEdge χ A) (B : Set Tests) (hB : SLocalClearedDecay χ (-A - 1) 2 B) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ f ∈ B, ∀ y : ℝ,
      ‖sLocalIdelicZFunction f (chart(χ) ((-A : ℝ) + (y : ℂ) * Complex.I))‖ ≤
        K * (1 + y ^ 2)⁻¹ := by
  obtain ⟨P, -, hProot, hdec⟩ := hB
  obtain ⟨C, hC⟩ := hdec 2
  have hPne : ∀ y : ℝ, P.eval (((-A : ℝ) : ℂ) + (y : ℂ) * Complex.I) ≠ 0 := by
    intro y h0
    have h1 := hProot _ h0
    have h2 := hedge (((-A : ℝ) : ℂ) + (y : ℂ) * Complex.I) (by simp)
    exact absurd h1 (not_lt.mpr h2)
  obtain ⟨p, hp, hpP⟩ := exists_lower_bound_polynomial_vertical P (-A) hPne
  obtain ⟨e, he, heE⟩ := exists_lower_bound_finiteEulerClearing_edge χ hA
  set m : ℝ := min (A ^ 2) 1 with hm
  have hm0 : 0 < m := lt_min (by positivity) one_pos
  refine ⟨max C 0 / (m * p * e), by positivity, fun f hf y ↦ ?_⟩
  set z : ℂ := ((-A : ℝ) : ℂ) + (y : ℂ) * Complex.I with hz
  have hre : z.re ∈ Icc (-A - 1) 2 := by
    simp only [hz, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero]
    constructor <;> linarith
  have hord : 0 ≤ meromorphicOrderAt (fun z ↦ sLocalIdelicZFunction f (chart(χ) z)) z := by
    have h := sLocalIdelicZFunction_poles f χ z
    have h2 := hedge z (by simp [hz])
    rw [min_eq_left h2] at h
    exact h
  have hbd := hC f hf z hre hord
  have hz2 : m * (1 + y ^ 2) ≤ ‖z‖ ^ 2 := by
    have hn : ‖z‖ ^ 2 = A ^ 2 + y ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [hz]
      ring
    rw [hn]
    have h1 : m ≤ A ^ 2 := min_le_left _ _
    have h2 : m ≤ 1 := min_le_right _ _
    nlinarith [sq_nonneg y]
  set Zv := ‖sLocalIdelicZFunction f (chart(χ) z)‖
  have hprod : ‖z‖ ^ 2 * ‖P.eval z * sLocalFiniteEulerClearing χ z *
      sLocalIdelicZFunction f (chart(χ) z)‖ =
      ‖z‖ ^ 2 * ‖P.eval z‖ * ‖sLocalFiniteEulerClearing χ z‖ * Zv := by
    rw [norm_mul, norm_mul]; ring
  have hlow : m * (1 + y ^ 2) * p * e * Zv ≤ max C 0 := by
    calc m * (1 + y ^ 2) * p * e * Zv
        ≤ ‖z‖ ^ 2 * ‖P.eval z‖ * ‖sLocalFiniteEulerClearing χ z‖ * Zv := by
          gcongr
          · exact hpP y
          · exact heE y
      _ ≤ max C 0 := by rw [← hprod]; exact hbd.trans (le_max_left _ _)
  have hpos : 0 < m * (1 + y ^ 2) * p * e := by positivity
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  have : Zv * (m * p * e * (1 + y ^ 2)) = m * (1 + y ^ 2) * p * e * Zv := by ring
  calc Zv * (m * p * e) = Zv * (m * p * e * (1 + y ^ 2)) * (1 + y ^ 2)⁻¹ := by
        field_simp
    _ ≤ max C 0 * (1 + y ^ 2)⁻¹ := by
        rw [this]; gcongr

/-- At a nonpolar edge, the Z-function of one test is continuous on the line `Re z = -A`. -/
private theorem continuous_zFunction_edge (χ : PontryaginDual Jₛ) (A : ℝ)
    (hedge : SLocalNonpolarEdge χ A) (f : Tests) :
    Continuous fun y : ℝ ↦
      sLocalIdelicZFunction f (chart(χ) ((-A : ℝ) + (y : ℂ) * Complex.I)) := by
  have hl : Continuous fun y : ℝ ↦ ((-A : ℝ) : ℂ) + (y : ℂ) * Complex.I := by fun_prop
  have hZ : ∀ z : ℂ, z.re = -A →
      ContinuousAt (fun z ↦ sLocalIdelicZFunction f (chart(χ) z)) z := by
    intro z hz
    have hord : 0 ≤ meromorphicOrderAt (fun z ↦ sLocalIdelicZFunction f (chart(χ) z)) z := by
      have h := sLocalIdelicZFunction_poles f χ z
      rw [min_eq_left (hedge z hz)] at h
      exact h
    exact (((sLocalIdelicZFunction_meromorphic f χ) (mem_univ z)).meromorphicOrderAt_nonneg_iff_analyticAt.mp
      hord).continuousAt
  refine continuous_iff_continuousAt.mpr fun y ↦ ?_
  exact ContinuousAt.comp (g := fun z ↦ sLocalIdelicZFunction f (chart(χ) z))
    (hZ _ (by simp)) hl.continuousAt

/-- At a nonpolar edge, an edge bound `K (1 + y²)⁻¹` makes `Z(f, ·)` integrable on `Re z = -A`,
with integral of the norm at most `K π`. -/
private theorem verticalIntegrable_of_edge_bound (χ : PontryaginDual Jₛ) (A : ℝ)
    (hedge : SLocalNonpolarEdge χ A) (f : Tests) {K : ℝ}
    (hK : ∀ y : ℝ, ‖sLocalIdelicZFunction f (chart(χ) ((-A : ℝ) + (y : ℂ) * Complex.I))‖ ≤
      K * (1 + y ^ 2)⁻¹) :
    Complex.VerticalIntegrable (Z(χ, f)) (-A) ∧
      (∫ y : ℝ, ‖sLocalIdelicZFunction f (chart(χ) ((-A : ℝ) + (y : ℂ) * Complex.I))‖) ≤
        K * Real.pi := by
  have hint : Integrable fun y : ℝ ↦
      sLocalIdelicZFunction f (chart(χ) ((-A : ℝ) + (y : ℂ) * Complex.I)) :=
    (integrable_inv_one_add_sq.const_mul K).mono'
      (continuous_zFunction_edge χ A hedge f).aestronglyMeasurable (Eventually.of_forall hK)
  refine ⟨hint, ?_⟩
  calc (∫ y : ℝ, ‖sLocalIdelicZFunction f (chart(χ) ((-A : ℝ) + (y : ℂ) * Complex.I))‖)
      ≤ ∫ y : ℝ, K * (1 + y ^ 2)⁻¹ :=
        integral_mono hint.norm (integrable_inv_one_add_sq.const_mul K) hK
    _ = K * Real.pi := by rw [integral_const_mul, integral_univ_inv_one_add_sq]

/-- Paper: Theorem 7.1.2.3, proof, p. 322. On `Re z = -A` one has `|r^{-z}| = r^A`, so the
normalized line integral of `r^{-z} Z(f, z)` has norm at most `r^A / (2π)` times the integral of
`‖Z(f, ·)‖`. -/
private theorem norm_verticalLineIntegral_edge_le (χ : PontryaginDual Jₛ) (A : ℝ) (f : Tests)
    (g : Jₛ) :
    ‖star (χ g : ℂ) * (verticalLineIntegral (fun z ↦ (((normₛ g).val : ℝ) : ℂ) ^ (-z) *
        sLocalIdelicZFunction f (chart(χ) z)) (-A) / (2 * (Real.pi : ℂ) * Complex.I))‖ ≤
      ((∫ y : ℝ, ‖sLocalIdelicZFunction f (chart(χ) ((-A : ℝ) + (y : ℂ) * Complex.I))‖) /
        (2 * Real.pi)) * ((normₛ g).val : ℝ) ^ A := by
  set r : ℝ := ((normₛ g).val : ℝ)
  have hr : 0 < r := NNReal.coe_pos.mpr (Units.zero_lt _)
  have hpt (y : ℝ) : ‖(r : ℂ) ^ (-(((-A : ℝ) : ℂ) + (y : ℂ) * Complex.I)) *
      sLocalIdelicZFunction f (chart(χ) (((-A : ℝ) : ℂ) + (y : ℂ) * Complex.I))‖ =
      r ^ A * ‖sLocalIdelicZFunction f (chart(χ) (((-A : ℝ) : ℂ) + (y : ℂ) * Complex.I))‖ := by
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hr]
    simp
  have h2pi : ‖(2 * (Real.pi : ℂ) * Complex.I)‖ = 2 * Real.pi := by
    rw [norm_mul, Complex.norm_I, mul_one, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
    norm_num
  rw [norm_mul, norm_star, Circle.norm_coe, one_mul, norm_div, h2pi, verticalLineIntegral,
    norm_mul, Complex.norm_I, one_mul]
  calc ‖∫ y : ℝ, (r : ℂ) ^ (-(((-A : ℝ) : ℂ) + (y : ℂ) * Complex.I)) *
        sLocalIdelicZFunction f (chart(χ) (((-A : ℝ) : ℂ) + (y : ℂ) * Complex.I))‖ /
        (2 * Real.pi)
      ≤ (∫ y : ℝ, r ^ A *
          ‖sLocalIdelicZFunction f (chart(χ) (((-A : ℝ) : ℂ) + (y : ℂ) * Complex.I))‖) /
          (2 * Real.pi) := by
        gcongr
        refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
        exact integral_congr_ae (Eventually.of_forall hpt)
    _ = _ := by rw [integral_const_mul]; ring

open Classical in
/-- Paper: Theorem 7.1.2.3, proof, pp. 321–322. Separate limits that converge pointwise for every
place add up, by the contour shift, to θ minus the normalized line integral on `Re = -A`. -/
private theorem sum_separateLimits_eq_theta_sub (χ : PontryaginDual Jₛ) (A : ℝ) (hA : 0 < A)
    (hedge : SLocalNonpolarEdge χ A) (assign : ℂ → Places) (L : Places → Tests → Jₛ → ℂ)
    (f : Tests) (g : Jₛ)
    (hL : ∀ v, Tendsto (fun h ↦ ∑ a ∈ (sLocalStripPoles χ A hA h).filter (assign · = v),
      sLocalResidueTerm χ f g a) (atBot ×ˢ atTop) (𝓝 (L v f g))) :
    ∑ v, L v f g = θ(χ) f g - star (χ g : ℂ) *
      (verticalLineIntegral (fun z ↦ (((normₛ g).val : ℝ) : ℂ) ^ (-z) *
        sLocalIdelicZFunction f (chart(χ) z)) (-A) / (2 * (Real.pi : ℂ) * Complex.I)) := by
  obtain ⟨lo, hi, hlo, hhi, hjoint⟩ :=
    sLocalHomogeneousAdelicTheta_tendsto_jointResidueSum χ A hA hedge f
  exact tendsto_nhds_unique
    (tendsto_jointPoleSum_of_separatePlaceLimits (sLocalStripPoles χ A hA) assign
      (sLocalResidueTerm χ f g) (fun v ↦ L v f g) (fun v ↦ by convert hL v) hlo hhi) (hjoint g)

-- The validity of `assign` is part of the frozen statement, but (a) holds for every assignment.
set_option linter.unusedVariables false in
open Classical in
/-- Paper: Theorem 7.1.2.3, pp. 317–323. Under cross-prime separation, the
separately summed expansion holds at a nonpolar edge for every valid assignment. -/
theorem sLocalHomogeneousAdelicTheta_nonpolarSeparatePlaceExpansionFor_of_separation
    (χ : PontryaginDual Jₛ) (A : ℝ) (hA : 0 < A) (hedge : SLocalNonpolarEdge χ A)
    (hsep : SLocalCrossPrimeSeparation χ)
    (assign : ℂ → Places) (hassign : IsValidPoleAssignment χ assign) :
    sLocalHomogeneousAdelicTheta_nonpolarSeparatePlaceExpansionFor χ A hA hedge assign := by
  rw [sLocalHomogeneousAdelicTheta_nonpolarSeparatePlaceExpansionFor_iff,
    sLocalHomogeneousAdelicTheta_separatePlaceExpansionFor_iff_defs]
  let L : Places → Tests → Jₛ → ℂ := fun v f g ↦
    ∑' z : {z : ℂ // z.re ∈ Ioo (-A) 1 ∧
        meromorphicOrderAt (fun z ↦ sLocalRhoFactor (chart(χ) z)) z < 0},
      if assign z.val = v then sLocalResidueTerm χ f g z.val else 0
  have hK : ∀ v f (K : Set Jₛ), IsCompact K →
      TendstoUniformlyOn (fun h g ↦ ∑ a ∈ (sLocalStripPoles χ A hA h).filter (assign · = v),
        sLocalResidueTerm χ f g a) (L v f) (atBot ×ˢ atTop) K := by
    intro v f K hK
    obtain ⟨r₁, r₂, hr₁, hr⟩ := exists_radius_bounds_of_isCompact hK
    obtain ⟨M, hM0, hM, hMb⟩ := sLocalResidue_summableMajorant χ A hA hsep {f}
      (sLocalClearedDecay_singleton χ (-A - 1) 2 f) r₁ r₂ hr₁
    refine tendstoUniformlyOn_stripPlaceSum_of_majorant χ A hA assign
      (fun a g ↦ sLocalResidueTerm χ f g a) K M hM0 hM (fun z g hg ↦ ?_) v
    rw [norm_sLocalResidueTerm]
    exact hMb z f rfl _ (hr g hg)
  have hB : ∀ v (g : Jₛ) (B : Set Tests), Bornology.IsVonNBounded ℂ B →
      TendstoUniformlyOn (fun h f ↦ ∑ a ∈ (sLocalStripPoles χ A hA h).filter (assign · = v),
        sLocalResidueTerm χ f g a) (fun f ↦ L v f g) (atBot ×ˢ atTop) B := by
    intro v g B hBd
    have hr : 0 < ((normₛ g).val : ℝ) := NNReal.coe_pos.mpr (Units.zero_lt _)
    obtain ⟨M, hM0, hM, hMb⟩ := sLocalResidue_summableMajorant χ A hA hsep B
      (sLocalClearedDecay_of_isVonNBounded χ (-A - 1) 2 B hBd) _ _ hr
    refine tendstoUniformlyOn_stripPlaceSum_of_majorant χ A hA assign
      (fun a f ↦ sLocalResidueTerm χ f g a) B M hM0 hM (fun z f hf ↦ ?_) v
    rw [norm_sLocalResidueTerm]
    exact hMb z f hf _ ⟨le_rfl, le_rfl⟩
  have hsum (f : Tests) (g : Jₛ) := sum_separateLimits_eq_theta_sub χ A hA hedge assign L f g
    (fun v ↦ (hK v f {g} isCompact_singleton).tendsto_at (mem_singleton g))
  have hrem (f : Tests) (g : Jₛ) : ‖θ(χ) f g - ∑ v, L v f g‖ ≤
      ((∫ y : ℝ, ‖sLocalIdelicZFunction f (chart(χ) ((-A : ℝ) + (y : ℂ) * Complex.I))‖) /
        (2 * Real.pi)) * ((normₛ g).val : ℝ) ^ A := by
    rw [hsum f g, sub_sub_cancel]
    exact norm_verticalLineIntegral_edge_le χ A f g
  refine ⟨L, hK, fun v g _ B hBd ↦ hB v g B hBd, fun f ↦ ?_, fun B hBd ↦ ?_⟩
  · obtain ⟨K, -, hKb⟩ := exists_edge_bound χ A hA hedge {f}
      (sLocalClearedDecay_singleton χ (-A - 1) 2 f)
    exact ⟨(verticalIntegrable_of_edge_bound χ A hedge f (hKb f rfl)).1,
      fun g _ ↦ hrem f g⟩
  · obtain ⟨K, hK0, hKb⟩ := exists_edge_bound χ A hA hedge B
      (sLocalClearedDecay_of_isVonNBounded χ (-A - 1) 2 B hBd)
    refine ⟨K * Real.pi / (2 * Real.pi), by positivity, fun f hf g _ ↦ (hrem f g).trans ?_⟩
    gcongr
    exact (verticalIntegrable_of_edge_bound χ A hedge f (hKb f hf)).2

open Classical in
/-- Paper: Theorem 7.1.2.3, pp. 318, 322–323. The converse: if the repaired expansion holds for
one valid assignment, separation holds. The proof needs neither `hedge` nor the remainder
clauses. -/
theorem sLocalCrossPrimeSeparation_of_nonpolarSeparatePlaceExpansionFor
    (χ : PontryaginDual Jₛ) (A : ℝ) (hA : 0 < A) (hedge : SLocalNonpolarEdge χ A)
    (assign : ℂ → Places) (hassign : IsValidPoleAssignment χ assign)
    (h : sLocalHomogeneousAdelicTheta_nonpolarSeparatePlaceExpansionFor χ A hA hedge assign) :
    SLocalCrossPrimeSeparation χ := by
  rw [sLocalHomogeneousAdelicTheta_nonpolarSeparatePlaceExpansionFor_iff,
    sLocalHomogeneousAdelicTheta_separatePlaceExpansionFor_iff_defs] at h
  obtain ⟨L, hK, -⟩ := h
  exact sLocalCrossPrimeSeparation_of_tendsto_separatePlaceSums χ A hA assign hassign
    fun f v ↦ ⟨L v f 1, (hK v f {1} isCompact_singleton).tendsto_at (mem_singleton 1)⟩

/-- Paper: Theorem 7.1.2.3, pp. 317–323. At a nonpolar edge, the separately summed
expansion holds for a valid assignment if and only if the pole lattices are cross-prime
separated. The right side does not involve the assignment. -/
theorem sLocalHomogeneousAdelicTheta_nonpolarSeparatePlaceExpansionFor_iff_separation
    (χ : PontryaginDual Jₛ) (A : ℝ) (hA : 0 < A) (hedge : SLocalNonpolarEdge χ A)
    (assign : ℂ → Places) (hassign : IsValidPoleAssignment χ assign) :
    sLocalHomogeneousAdelicTheta_nonpolarSeparatePlaceExpansionFor χ A hA hedge assign ↔
      SLocalCrossPrimeSeparation χ :=
  ⟨sLocalCrossPrimeSeparation_of_nonpolarSeparatePlaceExpansionFor χ A hA hedge assign hassign,
    fun hsep ↦ sLocalHomogeneousAdelicTheta_nonpolarSeparatePlaceExpansionFor_of_separation
      χ A hA hedge hsep assign hassign⟩

/-- Paper: Theorem 7.1.2.3, pp. 317–323. All valid assignments or none: for every
`A > 0`, either the expansion holds for every valid assignment or it fails for every one. At a
polar edge it fails for all (F90); at a nonpolar edge separation decides. -/
theorem sLocalHomogeneousAdelicTheta_separatePlaceExpansionFor_allOrNone
    (χ : PontryaginDual Jₛ) (A : ℝ) (hA : 0 < A) :
    (∀ assign : ℂ → Places, IsValidPoleAssignment χ assign →
      sLocalHomogeneousAdelicTheta_separatePlaceExpansionFor χ A hA assign) ∨
    (∀ assign : ℂ → Places, IsValidPoleAssignment χ assign →
      ¬ sLocalHomogeneousAdelicTheta_separatePlaceExpansionFor χ A hA assign) := by
  by_cases hedge : SLocalNonpolarEdge χ A
  · by_cases hsep : SLocalCrossPrimeSeparation χ
    · exact Or.inl fun assign hassign ↦
        (sLocalHomogeneousAdelicTheta_nonpolarSeparatePlaceExpansionFor_iff χ A hA hedge
          assign).mp (sLocalHomogeneousAdelicTheta_nonpolarSeparatePlaceExpansionFor_of_separation
            χ A hA hedge hsep assign hassign)
    · exact Or.inr fun assign hassign hexp ↦ hsep
        (sLocalCrossPrimeSeparation_of_nonpolarSeparatePlaceExpansionFor χ A hA hedge assign
          hassign ((sLocalHomogeneousAdelicTheta_nonpolarSeparatePlaceExpansionFor_iff χ A hA
            hedge assign).mpr hexp))
  · exact Or.inr fun assign _ ↦
      sLocalHomogeneousAdelicTheta_separatePlaceExpansionFor_false_of_polarEdge χ A hA hedge
        assign

/-- Paper: Theorem 7.1.2.3, pp. 317–323. The expansion holds at a nonpolar edge, for every valid
assignment, when the norm-one part of `χ` has finite order (Baker). -/
theorem sLocalHomogeneousAdelicTheta_nonpolarSeparatePlaceExpansionFor_of_isOfFinOrder
    (χ : PontryaginDual Jₛ) (A : ℝ) (hA : 0 < A) (hedge : SLocalNonpolarEdge χ A)
    (hχ : IsOfFinOrder (χ.comp (⟨(normₛ).ker.subtype, continuous_subtype_val⟩ :
      (normₛ).ker →ₜ* Jₛ)))
    (assign : ℂ → Places) (hassign : IsValidPoleAssignment χ assign) :
    sLocalHomogeneousAdelicTheta_nonpolarSeparatePlaceExpansionFor χ A hA hedge assign :=
  sLocalHomogeneousAdelicTheta_nonpolarSeparatePlaceExpansionFor_of_separation χ A hA hedge
    (sLocalCrossPrimeSeparation_of_isOfFinOrder χ hχ) assign hassign

/-- Paper: Theorem 7.1.2.3, pp. 317–323. The expansion holds at a nonpolar edge, for every valid
assignment, when every finite place of `S` lies over one rational prime. -/
theorem sLocalHomogeneousAdelicTheta_nonpolarSeparatePlaceExpansionFor_of_same_prime
    (χ : PontryaginDual Jₛ) (A : ℝ) (hA : 0 < A) (hedge : SLocalNonpolarEdge χ A)
    (hsame : ∀ v w : S, v.val.under (𝓞 ℚ) = w.val.under (𝓞 ℚ))
    (assign : ℂ → Places) (hassign : IsValidPoleAssignment χ assign) :
    sLocalHomogeneousAdelicTheta_nonpolarSeparatePlaceExpansionFor χ A hA hedge assign :=
  sLocalHomogeneousAdelicTheta_nonpolarSeparatePlaceExpansionFor_of_separation χ A hA hedge
    (sLocalCrossPrimeSeparation_of_same_prime χ hsame) assign hassign

/-- Paper: Theorem 7.1.2.3, pp. 317–323. The expansion holds at a nonpolar edge, for every valid
assignment, for a character with algebraic phases, under the open input
`SLocalCrossPrimeOpenInput`. -/
theorem sLocalHomogeneousAdelicTheta_nonpolarSeparatePlaceExpansionFor_of_openInput
    (hin : SLocalCrossPrimeOpenInput)
    (χ : PontryaginDual Jₛ) (A : ℝ) (hA : 0 < A) (hedge : SLocalNonpolarEdge χ A)
    (hχ : SLocalAlgebraicPhases χ)
    (assign : ℂ → Places) (hassign : IsValidPoleAssignment χ assign) :
    sLocalHomogeneousAdelicTheta_nonpolarSeparatePlaceExpansionFor χ A hA hedge assign :=
  sLocalHomogeneousAdelicTheta_nonpolarSeparatePlaceExpansionFor_of_separation χ A hA hedge
    (sLocalCrossPrimeSeparation_of_openInput hin χ hχ) assign hassign

/-- Paper: Theorem 7.1.2.3, pp. 317–323. Over `ℚ` the separately summed
expansion holds unconditionally at a nonpolar edge, for every valid assignment. -/
theorem sLocalHomogeneousAdelicTheta_nonpolarSeparatePlaceExpansionFor_rat
    {S : Finset (HeightOneSpectrum (𝓞 ℚ))} (χ : PontryaginDual (SIdeleQuotient ℚ S))
    (A : ℝ) (hA : 0 < A) (hedge : SLocalNonpolarEdge χ A)
    (assign : ℂ → InfinitePlace ℚ ⊕ S) (hassign : IsValidPoleAssignment χ assign) :
    sLocalHomogeneousAdelicTheta_nonpolarSeparatePlaceExpansionFor χ A hA hedge assign :=
  sLocalHomogeneousAdelicTheta_nonpolarSeparatePlaceExpansionFor_of_separation χ A hA hedge
    (sLocalCrossPrimeSeparation_rat χ) assign hassign

end SeparatePlace

end RiemannMasullo.Isolated
