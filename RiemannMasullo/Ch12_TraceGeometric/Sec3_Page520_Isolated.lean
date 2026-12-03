module

public import RiemannMasullo.Ch12_TraceGeometric.Sec5_SharpOrbitalDiagonal
public import RiemannMasullo.Ch11_ShellStructure.Sec3
public import RiemannMasullo.Ch12_TraceGeometric.Sec4_ConcreteCofinalAnnularFamily
public import RiemannMasullo.Ch13_ZerosHecke.RationalExteriorZerosTrivial
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import RiemannMasullo.Ch12_TraceGeometric.Sec3_GlobalStripShells
import RiemannMasullo.Ch12_TraceGeometric.Sec4_SharpMassSmallRadius
import RiemannMasullo.Ch12_TraceGeometric.Sec4_SmoothRadiusLawCofinal
import RiemannMasullo.Ch10_TraceSpectral.Sec4b_ProjectedKernels
import RiemannMasullo.AppA_AlgebraicNT.Sec5a

/-! # The proof of Theorem 12.5.1.1 on p. 520 as three steps

Masullo, §12.5, pp. 519–520, with §12.3, p. 514, Theorem 12.4.1.1, pp. 514–519, and
Theorem 11.3.2.1, p. 495.

The proof on p. 520 fixes a test `φ` vanishing on the norm-one classes and a half-width, chooses a
finite set `S` of places, and computes the Haar integral of the smoothened global strip geometric
kernel `k` along the diagonal in three steps:

* (A)–(B), the *shell step*: by (11.3.1.4) and Theorem 11.3.2.1 the `S`-local part `k_S` of `k`
  integrates to the whole diagonal integral, `∫ k_S(x,x) = ∫ k(x,x)`. This is #7352.
* (C), the *local step*: Theorem 12.4.1.1 computes the normalized `S`-local traces. In Lean the
  limit of the summed sharp orbital masses is proved (`sLocalTraceSharpMass_asymptotic`); what
  Theorem 12.4.1.1 adds for actual operators is that their traces differ from the summed sharp
  masses by `o(1)` along a joint limit of the two radii. This is #7354.
* (C), the *comparison step*: §12.3 (p. 514, "Include section.") identifies `∫ k_S(x,x)` with the
  limit of the normalized `S`-local traces minus the two polar Mellin terms. This is #7353.

Combined with (12.5.1.4) this gives (12.5.1.1). This file states the three steps as propositions
about one set of choices (`Page520Datum`), all phrased through the objects of the library: the
global strip geometric kernel `globalStripGeometricKernel`, its smoothening
`dSequenceKernelSmoothening`, the lift of a quotient kernel by a diagonal indentation
`diagonalIndentationLift` and the `S`-local stratum `sLocalDivisorialStratum` (for `k_S`, as in
#7898), and the sharp orbital masses `sLocalTraceSharpMass`. It then proves how they combine:

* `traceFormula_exteriorZeros_of_page520`: if for every test and every small half-width some
  choices satisfy the three steps, the conclusion of `traceFormula_exteriorZeros` holds.
* `page520ComparisonStep_iff_stripTrace`: given the shell step and the local step, the comparison
  step at a half-width is exactly the trace identity on the strip quotient for that test, the
  hypothesis `htrace` of `traceFormula_exteriorZeros_of_stripTrace`.
* `page520ComparisonStep_iff`: at a half-width whose edges carry no zeros, given the other two
  steps, the comparison step holds exactly when the exterior zero terms of the test sum to zero,
  which is the conclusion of `traceFormula_exteriorZeros` for that test and half-width.
* `traceFormula_exteriorZeros_iff_page520` and `traceFormula_exteriorZeros_iff_forall_page520`:
  wherever the shell step and the local step can be realized, `traceFormula_exteriorZeros` holds
  exactly when the comparison step does, for some, or equivalently for every, realization.

So the argument of p. 520, made precise, proves `traceFormula_exteriorZeros` exactly when its §12.3
step holds, and that step is the conclusion of `traceFormula_exteriorZeros` test by test. The
`S`-local side does not depend on the half-width, while the global side counts only the zeros in
the strip, so the comparison step at a half-width says that the zeros outside the strip contribute
nothing.

It also records the version of `sLocalTrace_asymptotic_of_sharp_comparison` along any filter on
pairs of radii whose product tends to infinity
(`sLocalTrace_asymptotic_of_sharp_comparison_of_filter`), which the √L path of #7884 and the
cofinal profile filters of #7854 need, and the conclusion (12.4.1.1) for the traces of a local
step (`sLocalTrace_asymptotic_of_page520LocalStep`).

The comparison step subtracts both local polar moments and is meant for the traces on the full
band: the reading on the polar-free level misses one polar term (#7858, #7863). The shell step is
meant for a lift whose weight is invariant under norm dilation, as in #7898; for averaged lifts it
fails (mrshu, on #5571). Neither restriction is needed for the theorems here, which hold for any
choices that satisfy the steps.

The last sections realize the shell step and the local step with actual choices
(`Page520Datum.IsActual`, `exists_page520Datum_shellStep_localStep`): the canonical invariant lift
of #7898 with a base chosen after it (`exists_page520Hypotheses_superset`), and, as traces, the
diagonal integrals of the smooth annular kernels of Theorem 12.4.1.1 along `L ↦ (L, √L)` (#7854,
#7924), not the traces of their compressions to the full band. So the hypothesis of the last two
equivalences is discharged: `traceFormula_exteriorZeros_iff_page520_actual` and
`traceFormula_exteriorZeros_iff_forall_page520_actual` hold with no further hypothesis.

Possible link, not used here: mrshu's open #7862 reduces the exterior cancellation further, to
tests that are even under inversion, to the right wing, and to signed traces of nested asymmetric
strips. Through those equivalences the comparison step could be asked only for such tests.
Nothing imports this file. -/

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
  instSIdeleT2Sec4 instIdeleMeasurableSpaceSec1a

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
local notation "order(" χ ", " z ")" => meromorphicOrderAt (continuedCompletedHeckeL (F := F) χ) z
local notation "interiorZeros(" τ ", " α ")" =>
  {z : {χ : PontryaginDual C𝔽 // ∀ t : ℝ≥0ˣ, χ (τ t) = 1} × ℂ //
    0 < ord(z.1.val, z.2) ∧ |z.2.re - 1 / 2| < α}
local notation "exteriorZeros(" τ ", " α ")" =>
  {z : {χ : PontryaginDual C𝔽 // ∀ t : ℝ≥0ˣ, χ (τ t) = 1} × ℂ //
    0 < ord(z.1.val, z.2) ∧ α ≤ |z.2.re - 1 / 2|}
local notation "zeroTerm(" φ ", " z ")" =>
  ((ord((z).val.1.val, (z).val.2) : ℤ) : ℂ) * M(φ, twist((z).val.1.val, (z).val.2 - 1 / 2))
local notation "volF" => (((normOneIdeleClassTamagawaMeasure F) univ).toReal : ℂ)
local notation "archTest" => ((w : InfinitePlace F) → BruhatCompactSupport w.Completionˣ)
local notation "finiteTest" => ((v : V) → BruhatCompactSupport (v.adicCompletion F)ˣ)
local notation "archClass(" w ")" => IdeleClassGroup.ofCompletion (𝓞 F) F w
local notation "finiteClass(" v ")" => IdeleClassGroup.ofAdicCompletion (𝓞 F) F v
local notation "finiteVolume(" v ")" =>
  (finiteLocalMultiplicativeTamagawaMeasure F v
    ((HeightOneSpectrum.adicCompletionIntegers F v).units : Set _)).toReal
local notation "finiteTerm(" v ", " b ")" =>
  ((Real.log ((v : V).asIdeal.absNorm : ℝ) / finiteVolume(v) : ℝ) : ℂ) *
    finiteConnesWeilPrincipalValue v 1 b
local notation "localTerms(" φ ", " a ", " b ")" =>
  (M(φ, twist(1, 1 / 2)) + M(φ, twist(1, -1 / 2)) -
    volF * ((∑ w : InfinitePlace F, infiniteConnesWeilPrincipalValue w (a w)) +
      ∑' v : V, finiteTerm(v, b v)))
local notation "archRestricts(" φ ", " a ")" =>
  (∀ (w : InfinitePlace F) (u : w.Completionˣ), (a w).val u = (φ).val (archClass(w) u))
local notation "finiteRestricts(" φ ", " b ")" =>
  (∀ (v : V) (u : (v.adicCompletion F)ˣ), (b v).val u = (φ).val (finiteClass(v) u))
local notation "restriction" =>
  (⟨(ideleClassNorm F).ker.subtype, continuous_subtype_val⟩ : C₁ →ₜ* C𝔽)
local notation "normR(" g ")" => (((ideleClassNorm F g).val : ℝ))
local notation "hs₁(" hs ")" => (lt_of_lt_of_le (by norm_num : (1 : ℝ) < 3) hs)
local notation "hs₀(" hs ")" => (le_of_lt (zero_lt_one.trans hs₁(hs)))
local notation "hStrip(" hα ")" => (neg_nonpos.mpr hα |>.trans hα)
local notation "stripK(" hα ", " hs ", " φ ")" =>
  (∃ K, sobolevProjectiveKernelOperator (F := F) hα hs₀(hs) K =
    (hardySobolevTestAction μ𝔽 m𝔽 _ _ _ (hStrip(hα)) hs₀(hs) φ).comp
      (spectralProjection (F := F) (1 / 2) hα hs₀(hs)))
local notation "stripQuot(" hα ", " hs ")" =>
  spectralSobolevQuotient F (1 / 2) (hStrip(hα)) (le_of_lt (zero_lt_one.trans hs))
local notation "stripConv(" hα ", " hs ", " φ ")" =>
  spectralConvolution (F := F) (1 / 2) (hStrip(hα)) (le_of_lt (zero_lt_one.trans hs)) φ
local notation "kgeom(" hα ", " hs ", " φ ", " hK ")" =>
  (globalStripGeometricKernel (F := F) (1 / 2) hα hs₁(hs) φ hK)

/-- The ideles are Hausdorff (Lemma A.1.3.3, `ideleGroup_topology`). -/
local instance instIdeleT2Page520 : T2Space I𝔽 := (ideleGroup_topology F).1

/-- The ideles are locally compact (Lemma A.1.3.3, `ideleGroup_topology`). -/
local instance instIdeleLocallyCompactPage520 : LocallyCompactSpace I𝔽 :=
  (ideleGroup_topology F).2.1

/-- The ideles are second countable (`idele_secondCountable`). -/
local instance instIdeleSecondCountablePage520 : SecondCountableTopology I𝔽 :=
  idele_secondCountable F

/-- The measurable structure of the ideles is the Borel one. -/
local instance instIdeleBorelPage520 : BorelSpace I𝔽 := ⟨rfl⟩

section FilterComparison

variable {S : Finset (HeightOneSpectrum (𝓞 F))}

local notation "Aₛ" => SAdeleRing F S
local notation "Iₛ" => (SAdeleRing F S)ˣ
local notation "Jₛ" => SIdeleQuotient F S
local notation "Hₛ" => sProjectedDiagonal F S
local notation "classAtS(" g ")" => (QuotientGroup.mk (sIdeleInsertion F S g) : C𝔽)
local notation "μJ" => sLocalQuotientTamagawaMeasure F S
local notation "volume₁" => ((sLocalNormOneQuotientMeasure F S) univ).toReal
local notation "archTestS" => ((w : InfinitePlace F) → BruhatCompactSupport w.Completionˣ)
local notation "finiteTestS" => ((v : S) → BruhatCompactSupport (v.val.adicCompletion F)ˣ)
local notation "principalValues(" a "," b ")" =>
  ((∑ w : InfinitePlace F, infiniteConnesWeilPrincipalValue w (a w)) +
    ∑ v : S, ((Real.log (v.val.asIdeal.absNorm : ℝ) / finiteVolume(v.val) : ℝ) : ℂ) *
      finiteConnesWeilPrincipalValue v.val 1 (b v))

/-- The `S`-local norm-one volume is a nonzero complex number (as in the proof of
`sLocalTrace_asymptotic_of_sharp_comparison`). -/
private theorem page520_volume₁_ne_zero : (volume₁ : ℂ) ≠ 0 := by
  let G := (sIdeleQuotientNorm F S).ker
  let : CompactSpace G := isCompact_iff_compactSpace.mp
    ((isProperMap_sIdeleQuotientNorm F S).isCompact_preimage (isCompact_singleton (x := 1)))
  let μ := sLocalNormOneQuotientMeasure F S
  have : μ.IsHaarMeasure := (sLocalNormOneQuotientMeasure_normProduct (F := F) (S := S)).1
  refine Complex.ofReal_ne_zero.mpr (ENNReal.toReal_ne_zero.mpr ⟨?_, ?_⟩)
  · exact isOpen_univ.measure_ne_zero μ univ_nonempty
  · exact measure_ne_top μ univ

/-- The bookkeeping of `sLocalTrace_asymptotic_of_sharp_comparison` for any family of numbers
compared with the summed sharp masses along any filter on pairs of radii whose product tends to
infinity. -/
private theorem page520_asymptotic_of_tendsto_sub_sharp
    (φ : BruhatCompactSupport C𝔽)
    (hPic : Subsingleton (CommRing.Pic ((S : Set V).integer F)))
    (hRamified : ∀ v : V, differentIdeal ℤ (𝓞 F) ≤ v.asIdeal → v ∈ S)
    (hOutside : ∀ (a : outsideIntegralIdeleUnits F S) (c : C𝔽),
      φ.val (QuotientGroup.mk a.val * c) = φ.val c)
    (f : BruhatCompactSupport Iₛ)
    (hLift : ∀ g : Iₛ, HasSum (fun ξ : Hₛ ↦ f.val (ξ.val * g)) (φ.val (classAtS(g))))
    (t : ℝ × ℝ → ℂ) (M : ℝ → ℂ)
    (hSum : ∀ᶠ R in atTop, HasSum (fun ξ : Hₛ ↦ sLocalTraceSharpMass f ξ R) (M R))
    {l : Filter (ℝ × ℝ)} (hl : Tendsto (fun p : ℝ × ℝ ↦ p.1 * p.2) l atTop)
    (hComparison : Tendsto (fun p : ℝ × ℝ ↦ t p - M (p.1 * p.2)) l (𝓝 0)) :
    ∃ (a : archTestS) (b : finiteTestS),
      (∀ (w : InfinitePlace F) (u : w.Completionˣ),
        (a w).val u = φ.val (archClass(w) u)) ∧
      (∀ (v : S) (u : (v.val.adicCompletion F)ˣ),
        (b v).val u = φ.val (finiteClass(v.val) u)) ∧
      Tendsto (fun p : ℝ × ℝ ↦ t p / (volume₁ : ℂ) -
        φ.val 1 * (Real.log (p.1 * p.2) : ℂ)) l (𝓝 principalValues(a, b)) := by
  obtain ⟨a, b, N, ha, hb, hsum, hN⟩ :=
    sLocalTraceSharpMass_asymptotic (F := F) (S := S) φ hPic hRamified hOutside f hLift
  refine ⟨a, b, ha, hb, ?_⟩
  have heq : N =ᶠ[atTop] M := by
    filter_upwards [hsum, hSum] with R h₁ h₂ using h₁.unique h₂
  have hM : Tendsto (fun R ↦ M R - (volume₁ : ℂ) * φ.val 1 * (Real.log R : ℂ))
      atTop (𝓝 ((volume₁ : ℂ) * principalValues(a, b))) :=
    hN.congr' (heq.mono fun R h ↦ by simp only [h])
  have hv : (volume₁ : ℂ) ≠ 0 := page520_volume₁_ne_zero
  have h := (hComparison.add (hM.comp hl)).div_const (volume₁ : ℂ)
  have hc : (0 + (volume₁ : ℂ) * principalValues(a, b)) / (volume₁ : ℂ) =
      principalValues(a, b) := by
    rw [zero_add, mul_comm, mul_div_cancel_right₀ _ hv]
  rw [hc] at h
  refine h.congr' (Eventually.of_forall fun p ↦ ?_)
  change (t p - M (p.1 * p.2) +
    (M (p.1 * p.2) - (volume₁ : ℂ) * φ.val 1 * (Real.log (p.1 * p.2) : ℂ))) / _ = _
  field_simp
  ring

/-- Paper: Theorem 12.4.1.1, p. 514. The normalized quotient diagonal integral, with its
logarithmic term removed, tends to the sum of local principal values, along any filter on pairs
of radii whose product tends to infinity.
Deviation: `sLocalTrace_asymptotic_of_sharp_comparison` asks for the comparison with the summed
sharp masses along `atTop ×ˢ atTop`; its proof uses only that the product of the two radii tends
to infinity. Here the joint limit is any filter with that property, for instance any filter
below `atTop ×ˢ atTop`: the path `L ↦ (L, √L)` of #7884, or the cofinal profile filters of
#7854. The paper's limit is λ, λ' → ∞ with ελ = o(1). As in the original, the chosen quotient
kernel must have integrable diagonals and agree asymptotically with the summed sharp masses. -/
theorem sLocalTrace_asymptotic_of_sharp_comparison_of_filter
    (φ : BruhatCompactSupport C𝔽)
    (_hPic : Subsingleton (CommRing.Pic ((S : Set V).integer F)))
    (_hRamified : ∀ v : V, differentIdeal ℤ (𝓞 F) ≤ v.asIdeal → v ∈ S)
    (_hOutside : ∀ (a : outsideIntegralIdeleUnits F S) (c : C𝔽),
      φ.val (QuotientGroup.mk a.val * c) = φ.val c)
    (f : BruhatCompactSupport Iₛ)
    (_hLift : ∀ g : Iₛ, HasSum (fun ξ : Hₛ ↦ f.val (ξ.val * g)) (φ.val (classAtS(g))))
    (k : ℝ × ℝ → Jₛ → Jₛ → ℂ) (M : ℝ → ℂ)
    (_hSum : ∀ᶠ R in atTop, HasSum (fun ξ : Hₛ ↦ sLocalTraceSharpMass f ξ R) (M R))
    (l : Filter (ℝ × ℝ)) (_hl : Tendsto (fun p : ℝ × ℝ ↦ p.1 * p.2) l atTop)
    (_hDiag : ∀ᶠ p in l, Integrable (fun x ↦ k p x x) μJ)
    (_hComparison : Tendsto
      (fun p : ℝ × ℝ ↦ (∫ x, k p x x ∂μJ) - M (p.1 * p.2)) l (𝓝 0)) :
    ∃ (a : archTestS) (b : finiteTestS),
      (∀ (w : InfinitePlace F) (u : w.Completionˣ),
        (a w).val u = φ.val (archClass(w) u)) ∧
      (∀ (v : S) (u : (v.val.adicCompletion F)ˣ),
        (b v).val u = φ.val (finiteClass(v.val) u)) ∧
      Tendsto (fun p : ℝ × ℝ ↦ (∫ x, k p x x ∂μJ) / (volume₁ : ℂ) -
        φ.val 1 * (Real.log (p.1 * p.2) : ℂ)) l (𝓝 principalValues(a, b)) :=
  page520_asymptotic_of_tendsto_sub_sharp φ _hPic _hRamified _hOutside f _hLift
    (fun p ↦ ∫ x, k p x x ∂μJ) M _hSum _hl _hComparison

/-- Along any filter below `atTop ×ˢ atTop` the product of the two radii tends to infinity, so
`sLocalTrace_asymptotic_of_sharp_comparison_of_filter` applies to it. -/
theorem tendsto_mul_atTop_of_le_atTop_prod {l : Filter (ℝ × ℝ)} (hl : l ≤ atTop ×ˢ atTop) :
    Tendsto (fun p : ℝ × ℝ ↦ p.1 * p.2) l atTop :=
  (tendsto_fst.atTop_mul_atTop₀ tendsto_snd).mono_left hl

end FilterComparison

section Copies

/-- Two sums with the same value over a set and a subset leave a sum of zero over the rest.
Copy of the private `exteriorZeros_hasSum_diff` of `Ch12_TraceGeometric/Sec5`. It is kept as a
copy, and that lemma is left private, because the open #7862 rewrites it (as a corollary of a new
`exteriorZeros_hasSum_sub`); making it public in place would conflict with that rewrite. -/
private theorem page520_hasSum_diff {X : Type*} (G : X → ℂ) (A I E : Set X)
    (hE : ∀ p, p ∈ E ↔ p ∈ A ∧ p ∉ I) (hIA : I ⊆ A) {T : ℂ}
    (hA : HasSum (fun z : A ↦ G z) T) (hI : HasSum (fun z : I ↦ G z) T) :
    HasSum (fun z : E ↦ G z) 0 := by
  classical
  replace hA := (hasSum_subtype_iff_indicator (f := G) (s := A)).mp hA
  replace hI := (hasSum_subtype_iff_indicator (f := G) (s := I)).mp hI
  refine (hasSum_subtype_iff_indicator (f := G) (s := E)).mpr ?_
  have h : E.indicator G = A.indicator G - I.indicator G := by
    funext p
    by_cases hp : p ∈ I
    · simp [Set.indicator_of_mem hp, Set.indicator_of_mem (hIA hp),
        Set.indicator_of_notMem (fun h ↦ ((hE p).mp h).2 hp)]
    · by_cases ha : p ∈ A
      · simp [Set.indicator_of_mem ((hE p).mpr ⟨ha, hp⟩), Set.indicator_of_mem ha,
          Set.indicator_of_notMem hp]
      · simp [Set.indicator_of_notMem ha, Set.indicator_of_notMem hp,
          Set.indicator_of_notMem (fun h ↦ ha ((hE p).mp h).1)]
  rw [h, ← sub_self T]
  exact hA.sub hI

end Copies

section Steps

local notation "volS(" S ")" => (((sLocalNormOneQuotientMeasure F S) univ).toReal : ℂ)
local notation "rootS(" S ", " g ")" => (Real.sqrt (((sIdeleNorm F S g).val : ℝ)) : ℂ)
local notation "polar(" S ", " f ")" =>
  ((∫ g : (SAdeleRing F S)ˣ, (f : BruhatCompactSupport (SAdeleRing F S)ˣ).val g * rootS(S, g)
      ∂(sMultiplicativeTamagawaMeasure F S)) +
    ∫ g : (SAdeleRing F S)ˣ, (f : BruhatCompactSupport (SAdeleRing F S)ˣ).val g / rootS(S, g)
      ∂(sMultiplicativeTamagawaMeasure F S))

/-- Paper: Theorem 12.5.1.1, p. 520, first paragraph. The hypotheses that p. 520 places on the
finite set `S` of finite places, for the test `φ`: the `S`-integers have trivial Picard group,
`S` contains the finite places ramified over `ℚ`, `φ` is invariant under the integral unit ideles
outside `S`, and the support of `φ` has norm and inverse norm below a bound `B` that is at most
the residue cardinality of every finite place outside `S`. The infinite places are always
included. These are the hypotheses of `sLocalTraceSharpMass_tendsto_globalDiagonal_of_half_le`.
Deviation: p. 520 also asks `S` to contain the places where the character χ is ramified; the
invariance under the outside units is the form in which Lean uses that condition. -/
def Page520Hypotheses (φ : BruhatCompactSupport C𝔽) (S : Finset V) : Prop :=
  Subsingleton (CommRing.Pic ((S : Set V).integer F)) ∧
    (∀ v : V, differentIdeal ℤ (𝓞 F) ≤ v.asIdeal → v ∈ S) ∧
    (∀ (a : outsideIntegralIdeleUnits F S) (c : C𝔽),
      φ.val (QuotientGroup.mk a.val * c) = φ.val c) ∧
    ∃ B : ℝ, (∀ g ∈ tsupport φ.val, normR(g) < B ∧ (normR(g))⁻¹ < B) ∧
      ∀ v : V, v ∉ S → B ≤ (v.asIdeal.absNorm : ℝ)

/-- Paper: Theorem 12.5.1.1, pp. 519–520, proof. The choices that the proof on p. 520 makes for a
test `φ` and a half-width `β > 0`:
* a finite set `S` of finite places with the hypotheses of the first paragraph of p. 520, and a
  compact `S`-idelic lift `f` of `φ` (12.4.1.4);
* for the global side, a Sobolev order `s ≥ 3`, a projective tensor `hK` for convolution after
  spectral projection, which defines the global strip geometric kernel `k` (Definition 10.4.3.7),
  and a Borel D′-sequence `U` of the idele class group, which smoothens it (§12.1.1);
* for the `S`-local part `k_S` of (11.3.1.4), a measure `μ` on the ideles, a domain `D` and an
  indentation `b`, which lift the smoothened kernel to the ideles as in (12.2.2.2);
* for the `S`-local side, a filter `l` on pairs of radii (λ, λ′) and a family `trace` of complex
  numbers, the traces of the `S`-local operators of Theorem 12.4.1.1.
Reconstruction: p. 520 names only `S`, the test and the kernel; the rest is what Theorems
11.3.2.1 and 12.4.1.1 need. The domain, the measure and the indentation are meant to form a
diagonal indentation situation inside the `S`-local stratum, with `U` the image of its D′-sequence
(`exists_sLocal_diagonalIndentationSituation`, #7898). The traces are meant to be those of the
compressions of the order-`s` operators of #7884 to the full Paley–Wiener band of radius `λ′`,
along the path `L ↦ (L, √L)`. The theorems below use none of this, so the steps they combine are
statements about any such choices. -/
structure Page520Datum (φ : BruhatCompactSupport C𝔽) {β : ℝ} (hβ : 0 < β) where
  /-- The finite set of finite places. -/
  S : Finset V
  /-- The hypotheses of the first paragraph of p. 520 on `S`. -/
  hS : Page520Hypotheses φ S
  /-- A compact `S`-idelic lift of the test. -/
  f : BruhatCompactSupport (SAdeleRing F S)ˣ
  /-- The lift sums over the projected `S`-units to the test (12.4.1.4). -/
  hf : ∀ g : (SAdeleRing F S)ˣ, HasSum (fun ξ : sProjectedDiagonal F S ↦ f.val (ξ.val * g))
    (φ.val (QuotientGroup.mk (sIdeleInsertion F S g) : C𝔽))
  /-- The Sobolev order of the global strip kernel. -/
  s : ℝ
  /-- The order is at least three, as in (12.5.1.4). -/
  hs : 3 ≤ s
  /-- The projective tensor of convolution after spectral projection (Definition 10.4.3.7). -/
  hK : stripK(hβ.le, hs, φ)
  /-- The D′-sequence that smoothens the global kernel. -/
  U : ℕ → Set C𝔽
  /-- `U` is a D′-sequence for the Tamagawa measure. -/
  hU : IsDPrimeSequence μ𝔽 U
  /-- Every member of `U` is Borel. -/
  hBorel : ∀ n, MeasurableSet (U n)
  /-- The measure on the ideles for the lift of the kernel. -/
  μ : Measure I𝔽
  /-- The domain of the lift. -/
  D : Set I𝔽
  /-- The indentation of the lift. -/
  b : I𝔽 → ℝ
  /-- The filter on pairs of radii (λ, λ′). -/
  l : Filter (ℝ × ℝ)
  /-- The traces of the `S`-local operators. -/
  trace : ℝ × ℝ → ℂ

/-- Paper: (11.3.1.4), p. 491, Theorem 11.3.2.1, p. 495, and Proposition 12.2.2.2(2), p. 508, as
used on p. 520. The integral `∫_{C_F} k_S(x,x) dμ̄` of the `S`-local part of the smoothened global
strip geometric kernel `k`: the smoothened kernel is lifted to the ideles by the indentation of
the datum (12.2.2.2), and the second skew diagonal of the lift, cut to the `S`-local stratum in
the translated variable, is integrated over the domain of the datum.
Reconstruction: the paper does not define `k_S` on the quotient; this is the `S`-local cut of
#7898 (`skewDiagonal_offBase_shells_eq_zero_of_invariant`), applied to `k`. -/
def page520SLocalCut {φ : BruhatCompactSupport C𝔽} {β : ℝ} {hβ : 0 < β}
    (d : Page520Datum φ hβ) : ℂ :=
  ∫ x in d.D, ∑' h : H𝔽,
    (sLocalDivisorialStratum F d.S).indicator (fun _ ↦ (1 : ℂ)) ((h : I𝔽)⁻¹ * x) *
      diagonalIndentationLift H𝔽 (Measure.count : Measure H𝔽) d.b
        (dSequenceKernelSmoothening μ𝔽 d.U kgeom(hβ.le, d.hs, φ, d.hK)) (x, (h : I𝔽)⁻¹ * x) ∂d.μ

/-- Paper: Theorem 12.5.1.1, p. 520, invoking (11.3.1.4), p. 491, and Theorem 11.3.2.1, p. 495
(#7352). The shell step: the `S`-local part of the smoothened global strip geometric kernel
integrates to the whole Haar integral of its diagonal, `∫ k_S(x,x) dμ̄ = ∫ k(x,x) dμ̄`, so the
shells `∫ k_p(x,x) dμ̄` of the places outside `S` carry no mass.
Reconstruction: for a dilation-invariant lift this is the last conjunct of
`skewDiagonal_offBase_shells_eq_zero_of_invariant` (#7898) for this kernel; for averaged lifts it
fails (mrshu, on #5571). -/
def Page520ShellStep {φ : BruhatCompactSupport C𝔽} {β : ℝ} {hβ : 0 < β}
    (d : Page520Datum φ hβ) : Prop :=
  page520SLocalCut d = ∫ x, dSequenceKernelSmoothening μ𝔽 d.U kgeom(hβ.le, d.hs, φ, d.hK) (x, x) ∂μ𝔽

/-- Paper: Theorem 12.4.1.1, p. 514, with (12.4.1.23)–(12.4.1.28), pp. 518–519 (#7354). The local
step: along the filter of the datum, which is proper and lies below the joint limit of the two
radii, the traces of the `S`-local operators differ by `o(1)` from the sharp orbital masses at the
product of the radii, summed over the projected `S`-units.
Reconstruction: Theorem 12.4.1.1 states the limit of the normalized traces; in Lean the limit of
the summed sharp masses is proved (`sLocalTraceSharpMass_asymptotic`), so what the theorem adds
is this comparison (the hypothesis `_hComparison` of `sLocalTrace_asymptotic_of_sharp_comparison`).
It does not depend on the half-width. -/
def Page520LocalStep {φ : BruhatCompactSupport C𝔽} {β : ℝ} {hβ : 0 < β}
    (d : Page520Datum φ hβ) : Prop :=
  d.l.NeBot ∧ d.l ≤ atTop ×ˢ atTop ∧
    Tendsto (fun p : ℝ × ℝ ↦ d.trace p -
      ∑' ξ : sProjectedDiagonal F d.S, sLocalTraceSharpMass d.f ξ (p.1 * p.2)) d.l (𝓝 0)

/-- Paper: Theorem 12.5.1.1, p. 520, invoking §12.3, p. 514, and Theorem 12.4.1.1, p. 514
(#7353). The comparison step: along the filter of the datum, the `S`-local traces, minus the two
local polar moments of the lift (the integrals of `f` against `√‖·‖_S` and `1/√‖·‖_S`) and
normalized by the ratio of the global and `S`-local norm-one volumes, tend to the integral of the
`S`-local part of the global kernel.
Reconstruction: §12.3 consists of its heading and the footnote "Include section."; p. 520 uses it
to identify `∫ k_S(x,x)` with the limit of Theorem 12.4.1.1 minus the two polar Mellin terms. By
`sLocalTraceLift_global_polar_sum` the two local polar moments, normalized, are the two global
polar terms `M(φ)(|·|^{1/2}) + M(φ)(|·|^{-1/2})`. Subtracting only one of them, as the polar-free
level does, is refuted (#7858, #7863). -/
def Page520ComparisonStep {φ : BruhatCompactSupport C𝔽} {β : ℝ} {hβ : 0 < β}
    (d : Page520Datum φ hβ) : Prop :=
  Tendsto (fun p : ℝ × ℝ ↦ volF / volS(d.S) * (d.trace p - polar(d.S, d.f))) d.l
    (𝓝 (page520SLocalCut d))

/-- Paper: Theorem 12.5.1.1, p. 520. Given the shell step, the comparison step says that the
normalized `S`-local traces tend to the Haar integral of the diagonal of the whole smoothened
global strip geometric kernel. -/
theorem page520ComparisonStep_iff_tendsto_globalDiagonal {φ : BruhatCompactSupport C𝔽} {β : ℝ}
    {hβ : 0 < β} (d : Page520Datum φ hβ) (h₂ : Page520ShellStep d) :
    Page520ComparisonStep d ↔
      Tendsto (fun p : ℝ × ℝ ↦ volF / volS(d.S) * (d.trace p - polar(d.S, d.f))) d.l
        (𝓝 (∫ x, dSequenceKernelSmoothening μ𝔽 d.U kgeom(hβ.le, d.hs, φ, d.hK) (x, x) ∂μ𝔽)) := by
  unfold Page520ComparisonStep
  rw [h₂]

/-- Paper: Theorem 12.4.1.1, p. 514. The local step gives the conclusion (12.4.1.1) for the
traces of the datum: divided by the `S`-local norm-one volume and with the logarithmic term
removed, they tend along its filter to the sum of the local principal values of the test. -/
theorem sLocalTrace_asymptotic_of_page520LocalStep {φ : BruhatCompactSupport C𝔽} {β : ℝ}
    {hβ : 0 < β} (d : Page520Datum φ hβ) (h₄ : Page520LocalStep d) :
    ∃ (a : archTest) (b : (v : d.S) → BruhatCompactSupport (v.val.adicCompletion F)ˣ),
      archRestricts(φ, a) ∧
      (∀ (v : d.S) (u : (v.val.adicCompletion F)ˣ), (b v).val u = φ.val (finiteClass(v.val) u)) ∧
      Tendsto (fun p : ℝ × ℝ ↦ d.trace p / volS(d.S) - φ.val 1 * (Real.log (p.1 * p.2) : ℂ)) d.l
        (𝓝 ((∑ w : InfinitePlace F, infiniteConnesWeilPrincipalValue w (a w)) +
          ∑ v : d.S, finiteTerm(v.val, b v))) := by
  obtain ⟨hPic, hRam, hOutside, -⟩ := d.hS
  obtain ⟨-, hl, ht⟩ := h₄
  obtain ⟨-, -, M, -, -, hM, -⟩ :=
    sLocalTraceSharpMass_asymptotic (F := F) (S := d.S) φ hPic hRam hOutside d.f d.hf
  have hp := tendsto_mul_atTop_of_le_atTop_prod hl
  have hc : Tendsto (fun p : ℝ × ℝ ↦ d.trace p - M (p.1 * p.2)) d.l (𝓝 0) := by
    refine ht.congr' ?_
    filter_upwards [hp.eventually hM] with p hp'
    rw [hp'.tsum_eq]
  exact page520_asymptotic_of_tendsto_sub_sharp φ hPic hRam hOutside d.f d.hf d.trace M hM hp hc

end Steps

section Assembly

local notation "volS(" S ")" => (((sLocalNormOneQuotientMeasure F S) univ).toReal : ℂ)
local notation "rootS(" S ", " g ")" => (Real.sqrt (((sIdeleNorm F S g).val : ℝ)) : ℂ)
local notation "polar(" S ", " f ")" =>
  ((∫ g : (SAdeleRing F S)ˣ, (f : BruhatCompactSupport (SAdeleRing F S)ˣ).val g * rootS(S, g)
      ∂(sMultiplicativeTamagawaMeasure F S)) +
    ∫ g : (SAdeleRing F S)ˣ, (f : BruhatCompactSupport (SAdeleRing F S)ˣ).val g / rootS(S, g)
      ∂(sMultiplicativeTamagawaMeasure F S))

/-- The normalized summed sharp masses, minus the two local polar moments, tend to minus the
local terms of Theorem B.4.4.7. This is the part of the proof of
`sLocalTraceSharpMass_tendsto_globalDiagonal_of_half_le` (`Sec5_SharpOrbitalDiagonal`) that does
not use the global kernel. -/
private theorem page520_sharp_tendsto {S : Finset V} (φ : BruhatCompactSupport C𝔽)
    (hφ : ∀ g : C₁, φ.val g = 0) (hS : Page520Hypotheses φ S)
    (f : BruhatCompactSupport (SAdeleRing F S)ˣ)
    (hLift : ∀ g : (SAdeleRing F S)ˣ, HasSum (fun ξ : sProjectedDiagonal F S ↦ f.val (ξ.val * g))
      (φ.val (QuotientGroup.mk (sIdeleInsertion F S g) : C𝔽))) :
    ∃ (a : archTest) (b : finiteTest), archRestricts(φ, a) ∧ finiteRestricts(φ, b) ∧
      Tendsto (fun R : ℝ ↦ volF / volS(S) *
        ((∑' ξ : sProjectedDiagonal F S, sLocalTraceSharpMass f ξ R) - polar(S, f)))
        atTop (𝓝 (-localTerms(φ, a, b))) := by
  classical
  obtain ⟨hPic, hRam, hOutside, B, hB, hBS⟩ := hS
  obtain ⟨a, b, M, ha, hb, hM, hlim⟩ :=
    sLocalTraceSharpMass_asymptotic (F := F) (S := S) φ hPic hRam hOutside f hLift
  let b' : finiteTest := fun v ↦ if h : v ∈ S then b ⟨v, h⟩ else 0
  have hb' : finiteRestricts(φ, b') := by
    intro v u
    by_cases h : v ∈ S
    · simpa only [b', dite_eq_left h] using hb ⟨v, h⟩ u
    · rw [traceComparison_finiteRestriction_eq_zero φ hφ v hB (hBS v h) u]
      simp only [b', dite_eq_right h]
      rfl
  have hsum : (∑' v : V, finiteTerm(v, b' v)) = ∑ v : S, finiteTerm(v.val, b v) := by
    rw [tsum_eq_sum (s := S) (fun v hv ↦ by simp [b', hv]), ← Finset.sum_coe_sort]
    exact Finset.sum_congr rfl fun v _ ↦ by simp [b', v.property]
  have hφ1 : φ.val 1 = 0 := hφ 1
  have hsharp : Tendsto (fun R : ℝ ↦ ∑' ξ : sProjectedDiagonal F S, sLocalTraceSharpMass f ξ R)
      atTop (𝓝 (volS(S) * ((∑ w : InfinitePlace F, infiniteConnesWeilPrincipalValue w (a w)) +
        ∑ v : S, finiteTerm(v.val, b v)))) := by
    simp only [hφ1, mul_zero, zero_mul, sub_zero] at hlim
    exact hlim.congr' (hM.mono fun R h ↦ h.tsum_eq.symm)
  have hpole : volF * polar(S, f) = volS(S) * (M(φ, twist(1, 1 / 2)) + M(φ, twist(1, -1 / 2))) :=
    sLocalTraceLift_global_polar_sum hPic φ hOutside f hLift
  have hvol : volS(S) ≠ 0 := page520_volume₁_ne_zero
  refine ⟨a, b', ha, hb', ?_⟩
  have hconst : volF / volS(S) * (volS(S) * ((∑ w : InfinitePlace F,
      infiniteConnesWeilPrincipalValue w (a w)) + ∑ v : S, finiteTerm(v.val, b v)) -
        polar(S, f)) = -localTerms(φ, a, b') := by
    rw [hsum, div_mul_eq_mul_div, div_eq_iff hvol]
    linear_combination -hpole
  exact hconst ▸ (hsharp.sub_const _).const_mul (volF / volS(S))

/-- Given the local step, the normalized traces of the datum, minus the two local polar moments,
tend to minus the local terms of the test. -/
private theorem page520_trace_tendsto {φ : BruhatCompactSupport C𝔽}
    (hφ : ∀ g : C₁, φ.val g = 0) {β : ℝ} {hβ : 0 < β}
    (d : Page520Datum φ hβ) (h₄ : Page520LocalStep d) :
    ∃ (a : archTest) (b : finiteTest), archRestricts(φ, a) ∧ finiteRestricts(φ, b) ∧
      Tendsto (fun p : ℝ × ℝ ↦ volF / volS(d.S) * (d.trace p - polar(d.S, d.f))) d.l
        (𝓝 (-localTerms(φ, a, b))) := by
  obtain ⟨-, hl, ht⟩ := h₄
  obtain ⟨a, b, ha, hb, hsharp⟩ := page520_sharp_tendsto φ hφ d.hS d.f d.hf
  refine ⟨a, b, ha, hb, ?_⟩
  have h := (hsharp.comp (tendsto_mul_atTop_of_le_atTop_prod hl)).add
    (ht.const_mul (volF / volS(d.S)))
  rw [mul_zero, add_zero] at h
  refine h.congr fun p ↦ ?_
  simp only [Function.comp_apply]
  ring

/-- The Haar integral of the smoothened global strip geometric diagonal is minus the trace of
convolution on the strip quotient, for its nuclear representative given by the projective
tensor. This is the step `hdiag` of `sLocalTraceSharpMass_tendsto_globalDiagonal_of_half_le`. -/
private theorem page520_integral_eq_neg_trace (φ : BruhatCompactSupport C𝔽)
    (hφ : ∀ g : C₁, φ.val g = 0) {β s : ℝ} (hβ : 0 < β) (hs : 3 ≤ s)
    (hK : stripK(hβ.le, hs, φ)) (U : ℕ → Set C𝔽) (hU : IsDPrimeSequence μ𝔽 U)
    (hBorel : ∀ n, MeasurableSet (U n)) (T : nuclearEndomorphisms stripQuot(hβ.le, hs₁(hs)))
    (hT : T.val = stripConv(hβ.le, hs₁(hs), φ)) :
    (∫ x, dSequenceKernelSmoothening μ𝔽 U kgeom(hβ.le, hs, φ, hK) (x, x) ∂μ𝔽) =
      -hilbertTrace T := by
  obtain ⟨χ, hχ⟩ := exists_spectralBasepointChoice F
  obtain ⟨-, -, hGeom⟩ := hasSum_stripZeros_neg_integral_smoothenedDiagonal φ hφ χ hχ hβ hs
    hK U hU hBorel
  have hSpec := (spectralStripConvolution_trace (F := F) (1 / 2) χ hχ hβ.le hs₁(hs) φ T hT).2
  exact neg_eq_iff_eq_neg.mp (hGeom.unique hSpec)

/-- Paper: Theorem 12.5.1.1, p. 520, with (12.5.1.4), p. 520, and Theorem B.4.4.7, p. 623. Given
the shell step and the local step, the comparison step at a half-width holds exactly when the trace
identity on the strip quotient holds at that half-width for the test: the trace of convolution by
the test on the order-`s` strip quotient, for any nuclear representative, is its local terms. That
is the hypothesis `htrace` of `traceFormula_exteriorZeros_of_stripTrace` for this test.
Deviation: no condition on the edges of the strip is needed; the trace counts the closed strip,
with the multiplicities of `spectralStripMultiplicity` on its edges. -/
theorem page520ComparisonStep_iff_stripTrace {φ : BruhatCompactSupport C𝔽}
    (hφ : ∀ g : C₁, φ.val g = 0) {β : ℝ} {hβ : 0 < β}
    (d : Page520Datum φ hβ) (h₂ : Page520ShellStep d) (h₄ : Page520LocalStep d) :
    Page520ComparisonStep d ↔
      ∀ (a : archTest) (b : finiteTest), archRestricts(φ, a) → finiteRestricts(φ, b) →
        ∀ T : nuclearEndomorphisms stripQuot(hβ.le, hs₁(d.hs)),
          T.val = stripConv(hβ.le, hs₁(d.hs), φ) → hilbertTrace T = localTerms(φ, a, b) := by
  have hne : d.l.NeBot := h₄.1
  obtain ⟨a, b, ha, hb, hlim⟩ := page520_trace_tendsto hφ d h₄
  constructor
  · intro hC a' b' ha' hb' T hT
    have hcut : page520SLocalCut d = -localTerms(φ, a, b) := tendsto_nhds_unique hC hlim
    have hS : page520SLocalCut d = -hilbertTrace T :=
      h₂.trans (page520_integral_eq_neg_trace φ hφ hβ d.hs d.hK d.U d.hU d.hBorel T hT)
    exact (neg_injective (hS.symm.trans hcut)).trans
      (exteriorZeros_localTerms_congr φ ha hb ha' hb')
  · intro htr
    let T₀ : nuclearEndomorphisms stripQuot(hβ.le, hs₁(d.hs)) :=
      ⟨_, spectralStripConvolution_nuclear_of_projectiveKernel hβ.le hs₁(d.hs) φ d.hK⟩
    have hS : page520SLocalCut d = -localTerms(φ, a, b) :=
      (h₂.trans (page520_integral_eq_neg_trace φ hφ hβ d.hs d.hK d.U d.hU d.hBorel T₀ rfl)).trans
        (congrArg Neg.neg (htr a b ha hb T₀ rfl))
    unfold Page520ComparisonStep
    rw [hS]
    exact hlim

/-- Paper: Theorem 12.5.1.1, p. 520, with (12.5.1.4), p. 520, and Theorem B.4.4.7, p. 623.
At a half-width `β` such that no completed Hecke L-function of a character trivial on the norm
section `τ` vanishes on the edges `|Re s − 1/2| = β`, and given the shell step and the local step,
the comparison step holds exactly when the zero terms of the test outside the open strip of
half-width `β` sum to zero: the conclusion of `traceFormula_exteriorZeros` for this test and
this half-width. So, test by test, the comparison step is the gap itself.
Deviation: the edge condition is that of `spectralStripTrace_eq_localTerms_iff`; some half-width
in every interval `(0, α]` satisfies it. -/
theorem page520ComparisonStep_iff (τ : ℝ≥0ˣ →ₜ* C𝔽) (hτ : RightInverse τ (ideleClassNorm F))
    {φ : BruhatCompactSupport C𝔽} (hφ : ∀ g : C₁, φ.val g = 0) {β : ℝ} {hβ : 0 < β}
    (d : Page520Datum φ hβ) (h₂ : Page520ShellStep d) (h₄ : Page520LocalStep d)
    (hedge : ∀ χ : PontryaginDual C𝔽, (∀ t, χ (τ t) = 1) →
      ∀ z : ℂ, 0 < ord(χ, z) → |z.re - 1 / 2| ≠ β) :
    Page520ComparisonStep d ↔ HasSum (fun z : exteriorZeros(τ, β) ↦ zeroTerm(φ, z)) 0 := by
  rw [page520ComparisonStep_iff_stripTrace hφ d h₂ h₄]
  constructor
  · intro htr
    let T₀ : nuclearEndomorphisms stripQuot(hβ.le, hs₁(d.hs)) :=
      ⟨_, spectralStripConvolution_nuclear_of_projectiveKernel hβ.le hs₁(d.hs) φ d.hK⟩
    obtain ⟨a, b, ha, hb, -, hall⟩ := traceFormula_of_half_le τ hτ φ (le_refl (1 / 2 : ℝ))
    have hint : HasSum (fun z : interiorZeros(τ, β) ↦ zeroTerm(φ, z)) (localTerms(φ, a, b)) :=
      (htr a b ha hb T₀ rfl) ▸ exteriorZeros_hasSum_stripTrace τ hτ hβ hs₁(d.hs) hedge φ T₀ rfl
    have hempty : IsEmpty exteriorZeros(τ, 1 / 2) :=
      (hasSum_exteriorZeros_iff_isEmpty τ hτ (1 / 2)).mp fun φ' _ ↦
        traceFormula_exteriorZeros_of_half_le τ φ' le_rfl
    have hhalf (p : {χ : PontryaginDual C𝔽 // ∀ t : ℝ≥0ˣ, χ (τ t) = 1} × ℂ)
        (hp : 0 < ord(p.1.val, p.2)) : |p.2.re - 1 / 2| < 1 / 2 :=
      lt_of_not_ge fun h ↦ hempty.false ⟨p, hp, h⟩
    exact page520_hasSum_diff (fun p : {χ : PontryaginDual C𝔽 // ∀ t : ℝ≥0ˣ, χ (τ t) = 1} × ℂ ↦
        ((ord(p.1.val, p.2) : ℤ) : ℂ) * M(φ, twist(p.1.val, p.2 - 1 / 2)))
      {p | 0 < ord(p.1.val, p.2) ∧ |p.2.re - 1 / 2| < 1 / 2}
      {p | 0 < ord(p.1.val, p.2) ∧ |p.2.re - 1 / 2| < β}
      {p | 0 < ord(p.1.val, p.2) ∧ β ≤ |p.2.re - 1 / 2|}
      (fun p ↦ ⟨fun h ↦ ⟨⟨h.1, hhalf p h.1⟩, fun h' ↦ (not_lt.mpr h.2) h'.2⟩,
        fun h ↦ ⟨h.1.1, not_lt.mp fun h' ↦ h.2 ⟨h.1.1, h'⟩⟩⟩)
      (fun p hp ↦ ⟨hp.1, hhalf p hp.1⟩) hall hint
  · intro hext a b ha hb T hT
    obtain ⟨a', b', ha', hb', -, hI⟩ := traceFormula_of_exteriorZeros τ hτ φ β hext
    exact ((exteriorZeros_hasSum_stripTrace τ hτ hβ hs₁(d.hs) hedge φ T hT).unique hI).trans
      (exteriorZeros_localTerms_congr φ ha' hb' ha hb)

/-- Paper: Theorem 12.5.1.1, pp. 519–520. Fix a norm section `τ` and a half-width `α > 0`. If for
every test vanishing on the norm-one classes and every half-width `β ∈ (0, α]` some choices
satisfy the shell step (#7352), the local step (#7354) and the comparison step (#7353), then the
zero terms of every test omitted by the open strip of half-width `α` sum to zero, the conclusion
of `traceFormula_exteriorZeros`. At a half-width `β ≤ α` whose edges carry no zeros the three
steps give the cancellation for every test (`page520ComparisonStep_iff`), so by
`isEmpty_exteriorZeros_of_hasSum` there are no zeros outside that strip.
Reconstruction: this is the argument of p. 520 with each step made precise as above.
Deviation: the steps are asked at every half-width up to `α`, since the edges of the strip must
carry no zeros; the test of the conclusion need not vanish on the norm-one classes. -/
theorem traceFormula_exteriorZeros_of_page520 (τ : ℝ≥0ˣ →ₜ* C𝔽)
    (hτ : RightInverse τ (ideleClassNorm F)) {α : ℝ} (hα : 0 < α)
    (h : ∀ φ : BruhatCompactSupport C𝔽, (∀ g : C₁, φ.val g = 0) → ∀ {β : ℝ} (hβ : 0 < β), β ≤ α →
      ∃ d : Page520Datum φ hβ,
        Page520ShellStep d ∧ Page520LocalStep d ∧ Page520ComparisonStep d)
    (φ : BruhatCompactSupport C𝔽) :
    HasSum (fun z : exteriorZeros(τ, α) ↦ zeroTerm(φ, z)) 0 := by
  obtain ⟨χ, -, -, hlift⟩ := exteriorZeros_basepoint τ hτ
  obtain ⟨β, hβ, hβα, hedge⟩ := exteriorZeros_exists_width χ hα
  have hedge' : ∀ ψ : PontryaginDual C𝔽, (∀ t, ψ (τ t) = 1) →
      ∀ z : ℂ, 0 < ord(ψ, z) → |z.re - 1 / 2| ≠ β := fun ψ hψ z hz ↦
    hedge (ψ.comp restriction) z (by rw [hlift ψ hψ]; exact (exteriorZeros_ord_pos_iff _ _).mp hz)
  have hE := isEmpty_exteriorZeros_of_hasSum τ hτ β fun φ' hφ' ↦ by
    obtain ⟨d, h₂, h₄, h₃⟩ := h φ' hφ' hβ hβα
    exact (page520ComparisonStep_iff τ hτ hφ' d h₂ h₄ hedge').mp h₃
  have : IsEmpty exteriorZeros(τ, α) :=
    ⟨fun z ↦ hE.false ⟨z.val, z.property.1, hβα.trans z.property.2⟩⟩
  exact hasSum_empty

/-- Under the conclusion of `traceFormula_exteriorZeros` at every half-width, no half-width has a
zero on its edges. -/
private theorem page520_edge_of_forall (τ : ℝ≥0ˣ →ₜ* C𝔽) (hτ : RightInverse τ (ideleClassNorm F))
    (hX : ∀ φ : BruhatCompactSupport C𝔽, (∀ g : C₁, φ.val g = 0) → ∀ {α : ℝ}, 0 < α →
      HasSum (fun z : exteriorZeros(τ, α) ↦ zeroTerm(φ, z)) 0) {β : ℝ} (hβ : 0 < β) :
    ∀ χ : PontryaginDual C𝔽, (∀ t, χ (τ t) = 1) →
      ∀ z : ℂ, 0 < ord(χ, z) → |z.re - 1 / 2| ≠ β := by
  have hE := isEmpty_exteriorZeros_of_hasSum τ hτ β fun φ hφ ↦ hX φ hφ hβ
  exact fun χ hχ z hz heq ↦ hE.false ⟨(⟨χ, hχ⟩, z), hz, heq.ge⟩

/-- Paper: Theorem 12.5.1.1, pp. 519–520, with §12.3, p. 514, Theorem 12.4.1.1, p. 514, and
Theorem 11.3.2.1, p. 495. Fix a norm section `τ`, and suppose that for every test vanishing on the
norm-one classes and every half-width some choices satisfy the shell step and the local step.
Then the conclusion of `traceFormula_exteriorZeros` holds for every test and every half-width
exactly when, for every test and every half-width, some choices satisfy all three steps. So the
argument of p. 520, made precise, closes the gap exactly when its §12.3 step holds, and by
`page520ComparisonStep_iff` that step is the gap test by test.
Reconstruction: this is how #7352, #7353 and #7354 combine into the gap; the hypothesis is what
remains of #7352 and #7354 once they are proved for actual choices. -/
theorem traceFormula_exteriorZeros_iff_page520 (τ : ℝ≥0ˣ →ₜ* C𝔽)
    (hτ : RightInverse τ (ideleClassNorm F))
    (hex : ∀ φ : BruhatCompactSupport C𝔽, (∀ g : C₁, φ.val g = 0) → ∀ {β : ℝ} (hβ : 0 < β),
      ∃ d : Page520Datum φ hβ, Page520ShellStep d ∧ Page520LocalStep d) :
    (∀ φ : BruhatCompactSupport C𝔽, (∀ g : C₁, φ.val g = 0) → ∀ {α : ℝ}, 0 < α →
      HasSum (fun z : exteriorZeros(τ, α) ↦ zeroTerm(φ, z)) 0) ↔
    ∀ φ : BruhatCompactSupport C𝔽, (∀ g : C₁, φ.val g = 0) → ∀ {β : ℝ} (hβ : 0 < β),
      ∃ d : Page520Datum φ hβ,
        Page520ShellStep d ∧ Page520LocalStep d ∧ Page520ComparisonStep d := by
  constructor
  · intro hX φ hφ β hβ
    obtain ⟨d, h₂, h₄⟩ := hex φ hφ hβ
    exact ⟨d, h₂, h₄, (page520ComparisonStep_iff τ hτ hφ d h₂ h₄
      (page520_edge_of_forall τ hτ hX hβ)).mpr (hX φ hφ hβ)⟩
  · intro h φ _ α hα
    exact traceFormula_exteriorZeros_of_page520 τ hτ hα (fun φ' hφ' {_} hβ _ ↦ h φ' hφ' hβ) φ

/-- Paper: Theorem 12.5.1.1, pp. 519–520. Fix a norm section `τ`, and suppose that for every test
vanishing on the norm-one classes and every half-width some choices satisfy the shell step and the
local step. Then the conclusion of `traceFormula_exteriorZeros` holds for every test and every
half-width exactly when every choice that satisfies the shell step and the local step also
satisfies the comparison step. Which operators, lifts and filters are chosen makes no
difference. -/
theorem traceFormula_exteriorZeros_iff_forall_page520 (τ : ℝ≥0ˣ →ₜ* C𝔽)
    (hτ : RightInverse τ (ideleClassNorm F))
    (hex : ∀ φ : BruhatCompactSupport C𝔽, (∀ g : C₁, φ.val g = 0) → ∀ {β : ℝ} (hβ : 0 < β),
      ∃ d : Page520Datum φ hβ, Page520ShellStep d ∧ Page520LocalStep d) :
    (∀ φ : BruhatCompactSupport C𝔽, (∀ g : C₁, φ.val g = 0) → ∀ {α : ℝ}, 0 < α →
      HasSum (fun z : exteriorZeros(τ, α) ↦ zeroTerm(φ, z)) 0) ↔
    ∀ φ : BruhatCompactSupport C𝔽, (∀ g : C₁, φ.val g = 0) → ∀ {β : ℝ} (hβ : 0 < β)
      (d : Page520Datum φ hβ),
        Page520ShellStep d → Page520LocalStep d → Page520ComparisonStep d := by
  constructor
  · intro hX φ hφ β hβ d h₂ h₄
    exact (page520ComparisonStep_iff τ hτ hφ d h₂ h₄
      (page520_edge_of_forall τ hτ hX hβ)).mpr (hX φ hφ hβ)
  · intro h φ _ α hα
    refine traceFormula_exteriorZeros_of_page520 τ hτ hα (fun φ' hφ' {_} hβ _ ↦ ?_) φ
    obtain ⟨d, h₂, h₄⟩ := hex φ' hφ' hβ
    exact ⟨d, h₂, h₄, h φ' hφ' hβ d h₂ h₄⟩

end Assembly

attribute [local instance] instSAdeleMeasurableSpaceSec1 instSIdeleQuotientBorelSpaceSec1
  instSIdeleQuotientT2Sec1 instSIdeleQuotientLocallyCompactSec1
  instSIdeleQuotientSecondCountableSec1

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

section RationalNormTests

/-! ### Over ℚ, for tests that are functions of the norm

For a test that is a smooth compactly supported function of the logarithm of the norm only the
trivial character contributes to the exterior zero terms
(`hasSum_exteriorZeros_normTest_iff_isEmpty`), and over ℚ the cancellation for these tests at every
positive half-width is the Riemann hypothesis
(`traceFormula_exteriorZeros_rat_normTest_iff_riemannHypothesis`). So for these tests the
comparison step of the actual data, at the half-widths where `page520ComparisonStep_iff` applies,
is equivalent to `RiemannHypothesis`. -/

open scoped ContDiff

local notation "Cℚ" => IdeleClassGroup (𝓞 ℚ) ℚ
local notation "ordℚ(" χ ", " s ")" =>
  MeromorphicOn.divisor (continuedCompletedHeckeL (F := ℚ) χ) univ s

/-- Paper: Theorem 12.5.1.1, pp. 519–520, with §12.3, p. 514. Over ℚ, fix a norm section `τ`.
For every test that vanishes on the norm-one classes and is a smooth compactly supported function
of the logarithm of the norm, and every half-width `β > 0` such that no completed Hecke
L-function of a character trivial on `τ` vanishes on the edges `|Re s − 1/2| = β`, every actual
datum (`Page520Datum.IsActual`) that satisfies the shell step and the local step also satisfies
the comparison step, exactly when the Riemann hypothesis holds (Mathlib's `RiemannHypothesis`).
At such a width the comparison step is the exterior cancellation for the test
(`page520ComparisonStep_iff`), which for these tests sees only the trivial character
(`hasSum_exteriorZeros_normTest_iff_isEmpty`); every interval `(0, α]` contains such a width
(`exteriorZeros_exists_width`), and actual data satisfying the other two steps exist
(`exists_page520Datum_shellStep_localStep`).
Reconstruction: the three steps are those of `Sec3_Page520_Isolated`, the actual choices those of
`exists_page520Datum_shellStep_localStep`.
Deviation: Only F = ℚ, tests that are functions of the norm, and half-widths whose edges carry no
zeros: under the Riemann hypothesis alone the L-function of a character other than the trivial one
may vanish on an edge, where `page520ComparisonStep_iff` does not apply. The traces are as in
`Page520Datum.IsActual`. -/
theorem page520_actual_normTest_iff_riemannHypothesis (τ : ℝ≥0ˣ →ₜ* Cℚ)
    (hτ : RightInverse τ (ideleClassNorm ℚ)) :
    (∀ φ : BruhatCompactSupport Cℚ, (∀ g : (ideleClassNorm ℚ).ker, φ.val g = 0) →
      (∃ g : ℝ → ℂ, ContDiff ℝ (∞) g ∧ HasCompactSupport g ∧
        ∀ x, φ.val x = g (Real.log ((ideleClassNorm ℚ x : ℝ≥0) : ℝ))) →
      ∀ {β : ℝ} (hβ : 0 < β), (∀ χ : PontryaginDual Cℚ, (∀ t, χ (τ t) = 1) →
        ∀ z : ℂ, 0 < ordℚ(χ, z) → |z.re - 1 / 2| ≠ β) →
      ∀ d : Page520Datum φ hβ, d.IsActual →
        Page520ShellStep d → Page520LocalStep d → Page520ComparisonStep d) ↔
      RiemannHypothesis := by
  constructor
  · intro H
    refine (traceFormula_exteriorZeros_rat_normTest_reciprocalWidths_iff_riemannHypothesis τ
      hτ).mp fun n ↦ (hasSum_exteriorZeros_normTest_iff_isEmpty τ hτ _).mpr ?_
    have hα : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
    obtain ⟨χ, -, -, hlift⟩ := exteriorZeros_basepoint τ hτ
    obtain ⟨β, hβ, hβα, hedge⟩ := exteriorZeros_exists_width χ hα
    have hedge' : ∀ ψ : PontryaginDual Cℚ, (∀ t, ψ (τ t) = 1) →
        ∀ z : ℂ, 0 < ordℚ(ψ, z) → |z.re - 1 / 2| ≠ β := fun ψ hψ z hz ↦
      hedge (ψ.comp ⟨(ideleClassNorm ℚ).ker.subtype, continuous_subtype_val⟩) z
        (by rw [hlift ψ hψ]; exact (exteriorZeros_ord_pos_iff _ _).mp hz)
    have hE := (hasSum_exteriorZeros_normTest_iff_isEmpty τ hτ β).mp fun φ hφ hn ↦ by
      obtain ⟨d, hA, h₂, h₄⟩ := exists_page520Datum_shellStep_localStep φ hφ hβ
      exact (page520ComparisonStep_iff τ hτ hφ d h₂ h₄ hedge').mp
        (H φ hφ hn hβ hedge' d hA h₂ h₄)
    exact ⟨fun s ↦ hE.false ⟨s.val, s.property.1, hβα.trans s.property.2⟩⟩
  · intro hRH φ hφ hn β hβ hedge d _ h₂ h₄
    exact (page520ComparisonStep_iff τ hτ hφ d h₂ h₄ hedge).mpr
      (traceFormula_exteriorZeros_rat_normTest_iff_riemannHypothesis.mpr hRH τ hτ φ hφ hn β hβ)

end RationalNormTests

end RiemannMasullo.Isolated
