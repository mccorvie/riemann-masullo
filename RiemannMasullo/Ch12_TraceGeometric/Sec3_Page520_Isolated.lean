module

public import RiemannMasullo.Ch12_TraceGeometric.Sec5_SharpOrbitalDiagonal
public import RiemannMasullo.Ch11_ShellStructure.Sec3
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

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

/-- A norm section gives a basepoint choice whose lifts are trivial on the section, and every
character trivial on the section is the lift of its restriction.
Copy of the private `exteriorZeros_basepoint` of `Ch12_TraceGeometric/Sec5`. -/
private theorem page520_basepoint (τ : ℝ≥0ˣ →ₜ* C𝔽) (hτ : RightInverse τ (ideleClassNorm F)) :
    ∃ χ : PontryaginDual C₁ → PontryaginDual C𝔽, IsSpectralBasepointChoice χ ∧
      (∀ ω t, χ ω (τ t) = 1) ∧
      ∀ ψ : PontryaginDual C𝔽, (∀ t, ψ (τ t) = 1) → χ (ψ.comp restriction) = ψ := by
  let n : C𝔽 →ₜ* ℝ≥0ˣ := ⟨ideleClassNorm F, (isProperMap_ideleClassNorm F).continuous⟩
  let P : C𝔽 →ₜ* C𝔽 := ContinuousMonoidHom.id C𝔽 / τ.comp n
  have hP (x : C𝔽) : P x ∈ (ideleClassNorm F).ker := by
    change ideleClassNorm F (x / τ (ideleClassNorm F x)) = 1
    rw [map_div, hτ, div_self']
  let r : C𝔽 →ₜ* C₁ := ⟨P.toMonoidHom.codRestrict _ hP, P.continuous.subtype_mk _⟩
  have hr (x : C𝔽) : (r x : C𝔽) = x / τ (ideleClassNorm F x) := rfl
  refine ⟨fun ω ↦ ω.comp r, fun ω ↦ ?_, fun ω t ↦ ?_, fun ψ hψ ↦ ?_⟩
  · ext x : 1
    change ω (r (x : C𝔽)) = ω x
    apply congrArg ω
    apply Subtype.ext
    rw [hr, show ideleClassNorm F (x : C𝔽) = 1 from x.property, map_one, div_one]
  · change ω (r (τ t)) = 1
    have : r (τ t) = 1 := Subtype.ext (by rw [hr, hτ, div_self']; rfl)
    rw [this, map_one]
  · ext x : 1
    change ψ (r x : C𝔽) = ψ x
    rw [hr, map_div, hψ, div_one]

/-- The order of a continued completed Hecke L-function is finite everywhere.
Copy of the private `exteriorZeros_order_ne_top` of `Ch12_TraceGeometric/Sec5`. -/
private theorem page520_order_ne_top (χ : PontryaginDual C𝔽) (z : ℂ) : order(χ, z) ≠ ⊤ := by
  obtain ⟨hL, heq⟩ := continuedCompletedHeckeL_spec χ
  have hfinite : order(χ, (2 : ℂ)) ≠ ⊤ := by
    intro h
    have hp : 0 < order(χ, (2 : ℂ)) := by rw [h]; exact WithTop.coe_lt_top (0 : ℤ)
    have := completedHeckeL_continuation_zeros χ _ hL heq (by norm_num : 0 < (2 : ℂ).re) hp
    norm_num at this
  exact hL.meromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected
    isPreconnected_univ (mem_univ _) (mem_univ z) hfinite

/-- The divisor of a continued completed Hecke L-function is its order.
Copy of the private `exteriorZeros_ord_eq` of `Ch12_TraceGeometric/Sec5`. -/
private theorem page520_ord_eq (χ : PontryaginDual C𝔽) (z : ℂ) :
    ord(χ, z) = (order(χ, z)).untop₀ :=
  MeromorphicOn.divisor_apply (continuedCompletedHeckeL_spec χ).1.meromorphicOn (mem_univ z)

/-- A zero in the sense of the divisor is a zero in the sense of the order.
Copy of the private `exteriorZeros_ord_pos_iff` of `Ch12_TraceGeometric/Sec5`. -/
private theorem page520_ord_pos_iff (χ : PontryaginDual C𝔽) (z : ℂ) :
    0 < ord(χ, z) ↔ 0 < order(χ, z) := by
  rw [page520_ord_eq]
  obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp (page520_order_ne_top χ z)
  rw [← hk, WithTop.untop₀_coe]
  exact_mod_cast Iff.rfl

/-- The lifted characters and their zeros are countable, so some width in (0, α] has no zero on
either edge of its strip.
Copy of the private `exteriorZeros_exists_width` of `Ch12_TraceGeometric/Sec5`. -/
private theorem page520_exists_width (χ : PontryaginDual C₁ → PontryaginDual C𝔽) {α : ℝ}
    (hα : 0 < α) :
    ∃ β, 0 < β ∧ β ≤ α ∧ ∀ ω (z : ℂ), 0 < order(χ ω, z) → |z.re - 1 / 2| ≠ β := by
  have hK := IsModulation.isCompact_ker (m := m𝔽) hm𝔽
  let : CompactSpace C₁ := isCompact_iff_compactSpace.mp hK
  let : LocallyCompactSpace C₁ := hK.isClosed.locallyCompactSpace
  let : SecondCountableTopology C₁ := Topology.IsInducing.subtypeVal.secondCountableTopology
  let : SecondCountableTopology Circle :=
    inferInstanceAs (SecondCountableTopology (Metric.sphere (0 : ℂ) 1))
  let : SecondCountableTopology (PontryaginDual C₁) :=
    (ContinuousMonoidHom.isEmbedding_toContinuousMap C₁ Circle).secondCountableTopology
  let : Countable (PontryaginDual C₁) := countable_of_Lindelof_of_discrete
  let zeros (ω : PontryaginDual C₁) := {z : ℂ | 0 < order(χ ω, z)}
  have hc (ω) : (zeros ω).Countable := by
    obtain ⟨hL, _⟩ := continuedCompletedHeckeL_spec (χ ω)
    have hd : (zeros ω)ᶜ ∈ codiscrete ℂ := by
      filter_upwards
        [hL.meromorphicOn.codiscreteWithin_setOfPred_meromorphicOrderAt_eq_zero_or_top] with z hz'
      rcases hz'.2 with h | h
      · simp [zeros, h]
      · exact (page520_order_ne_top (χ ω) z h).elim
    let : DiscreteTopology (zeros ω) := isDiscrete_iff_discreteTopology.mp
      (compl_mem_codiscrete_iff.mp hd).2
    exact Set.countable_coe_iff.mp countable_of_Lindelof_of_discrete
  let S := ⋃ ω, (fun z : ℂ ↦ |z.re - 1 / 2|) '' zeros ω
  have hS : S.Countable := countable_iUnion fun ω ↦ (hc ω).image _
  obtain ⟨β, hβI, hβS⟩ : (Ioo 0 α \ S).Nonempty := by
    apply MeasureTheory.nonempty_of_measure_ne_zero (μ := MeasureTheory.volume)
    rw [MeasureTheory.measure_sdiff_null (hS.measure_zero _)]
    simp [Real.volume_Ioo, hα]
  exact ⟨β, hβI.1, hβI.2.le, fun ω z hz h ↦ hβS (mem_iUnion.mpr ⟨ω, z, hz, h⟩)⟩

/-- With both edges free of zeros, the closed-strip sum of (12.5.1.4) for the lifts of a norm
section is the sum over the zeros in the open strip, indexed as in `exteriorZeros`.
Copy of the private `exteriorZeros_hasSum_interior` of `Ch12_TraceGeometric/Sec5`. -/
private theorem page520_hasSum_interior (τ : ℝ≥0ˣ →ₜ* C𝔽)
    (χ : PontryaginDual C₁ → PontryaginDual C𝔽) (hχ : IsSpectralBasepointChoice χ)
    (hχτ : ∀ ω t, χ ω (τ t) = 1)
    (hlift : ∀ ψ : PontryaginDual C𝔽, (∀ t, ψ (τ t) = 1) → χ (ψ.comp restriction) = ψ)
    {β : ℝ} (s : ℝ) (hedge : ∀ ω (z : ℂ), 0 < order(χ ω, z) → |z.re - 1 / 2| ≠ β)
    (φ : BruhatCompactSupport C𝔽) {T : ℂ}
    (h : HasSum (fun z : {z : PontryaginDual C₁ × ℝ × ℝ // z.2.1 ∈ Icc (-β) β ∧
        0 < order(χ z.1, ((1 / 2 + z.2.1 : ℝ) : ℂ) + (z.2.2 : ℂ) * Complex.I)} ↦
      ((spectralStripMultiplicity β s z.val.2.1
        (order(χ z.val.1, ((1 / 2 + z.val.2.1 : ℝ) : ℂ) + (z.val.2.2 : ℂ) * Complex.I)).untop₀.toNat
          : ℕ) : ℂ) *
        M(φ, twist(χ z.val.1, (z.val.2.1 : ℂ) + (z.val.2.2 : ℂ) * Complex.I))) T) :
    HasSum (fun z : interiorZeros(τ, β) ↦ zeroTerm(φ, z)) T := by
  let Z := {z : PontryaginDual C₁ × ℝ × ℝ // z.2.1 ∈ Icc (-β) β ∧
    0 < order(χ z.1, ((1 / 2 + z.2.1 : ℝ) : ℂ) + (z.2.2 : ℂ) * Complex.I)}
  have hre (σ t : ℝ) : ((((1 / 2 + σ : ℝ) : ℂ) + (t : ℂ) * Complex.I).re - 1 / 2) = σ := by
    simp
  have hin (z : Z) : |z.val.2.1| < β := by
    have h1 := hedge _ _ z.property.2
    rw [hre] at h1
    exact lt_of_le_of_ne (abs_le.mpr z.property.1) h1
  let e : Z → interiorZeros(τ, β) := fun z ↦
    ⟨(⟨χ z.val.1, hχτ z.val.1⟩, ((1 / 2 + z.val.2.1 : ℝ) : ℂ) + (z.val.2.2 : ℂ) * Complex.I),
      (page520_ord_pos_iff _ _).mpr z.property.2, by rw [hre]; exact hin z⟩
  have he : Bijective e := by
    constructor
    · intro z z' hzz
      have h1 := congrArg (fun y : interiorZeros(τ, β) ↦ y.val.1.val) hzz
      have h2 : ((1 / 2 + z.val.2.1 : ℝ) : ℂ) + (z.val.2.2 : ℂ) * Complex.I =
          ((1 / 2 + z'.val.2.1 : ℝ) : ℂ) + (z'.val.2.2 : ℂ) * Complex.I :=
        congrArg (fun y : interiorZeros(τ, β) ↦ y.val.2) hzz
      have hω : z.val.1 = z'.val.1 := by
        rw [← hχ z.val.1, ← hχ z'.val.1]
        exact congrArg (fun ψ : PontryaginDual C𝔽 ↦ ψ.comp restriction) h1
      have hr : z.val.2.1 = z'.val.2.1 := by simpa using congrArg Complex.re h2
      have hi : z.val.2.2 = z'.val.2.2 := by simpa using congrArg Complex.im h2
      exact Subtype.ext (Prod.ext hω (Prod.ext hr hi))
    · rintro ⟨⟨ψ, ρ⟩, hpos, hlt⟩
      have hψ := hlift ψ.val ψ.property
      have hρ : (((1 / 2 + (ρ.re - 1 / 2) : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I) = ρ := by
        apply Complex.ext <;> simp
      refine ⟨⟨(ψ.val.comp restriction, ρ.re - 1 / 2, ρ.im),
        ⟨⟨by linarith [(abs_lt.mp hlt).1], by linarith [(abs_lt.mp hlt).2]⟩, ?_⟩⟩, ?_⟩
      · change 0 < order(χ (ψ.val.comp restriction), _)
        rw [hψ, hρ]
        exact (page520_ord_pos_iff _ _).mp hpos
      · apply Subtype.ext
        change ((⟨χ (ψ.val.comp restriction), _⟩ :
          {χ : PontryaginDual C𝔽 // ∀ t : ℝ≥0ˣ, χ (τ t) = 1}), _) = (ψ, ρ)
        exact Prod.ext (Subtype.ext hψ) hρ
  have hterm (z : Z) : zeroTerm(φ, e z) =
      ((spectralStripMultiplicity β s z.val.2.1
        (order(χ z.val.1, ((1 / 2 + z.val.2.1 : ℝ) : ℂ) + (z.val.2.2 : ℂ) * Complex.I)).untop₀.toNat
          : ℕ) : ℂ) *
        M(φ, twist(χ z.val.1, (z.val.2.1 : ℂ) + (z.val.2.2 : ℂ) * Complex.I)) := by
    have hpt : ((1 / 2 + z.val.2.1 : ℝ) : ℂ) + (z.val.2.2 : ℂ) * Complex.I - 1 / 2 =
        (z.val.2.1 : ℂ) + (z.val.2.2 : ℂ) * Complex.I := by
      push_cast; ring
    have hord : ((ord(χ z.val.1, ((1 / 2 + z.val.2.1 : ℝ) : ℂ) + (z.val.2.2 : ℂ) * Complex.I)
        : ℤ) : ℂ) = ((spectralStripMultiplicity β s z.val.2.1
          (order(χ z.val.1,
            ((1 / 2 + z.val.2.1 : ℝ) : ℂ) + (z.val.2.2 : ℂ) * Complex.I)).untop₀.toNat
            : ℕ) : ℂ) := by
      rw [spectralStripMultiplicity_interior (abs_lt.mp (hin z)) s, page520_ord_eq]
      have hpos := z.property.2
      obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp (page520_order_ne_top (χ z.val.1)
        (((1 / 2 + z.val.2.1 : ℝ) : ℂ) + (z.val.2.2 : ℂ) * Complex.I))
      rw [← hk] at hpos ⊢
      rw [WithTop.untop₀_coe]
      have hk0 : 0 ≤ k := WithTop.coe_le_coe.mp hpos.le
      rw [show ((k.toNat : ℕ) : ℂ) = ((k.toNat : ℤ) : ℂ) from rfl, Int.toNat_of_nonneg hk0]
    exact congrArg₂ (· * ·) hord (congrArg (fun c ↦ M(φ, twist(χ z.val.1, c))) hpt)
  have h' : HasSum (fun z : Z ↦ zeroTerm(φ, e z)) T := by
    rw [funext hterm]
    exact h
  exact ((Equiv.ofBijective e he).hasSum_iff).mp h'

/-- Two sums with the same value over a set and a subset leave a sum of zero over the rest.
Copy of the private `exteriorZeros_hasSum_diff` of `Ch12_TraceGeometric/Sec5`. -/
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

/-- At a width whose edges carry no zeros of the characters trivial on a norm section, the strip
trace is the sum over the zeros in the open strip (`spectralStripConvolution_trace`).
Copy of the private `exteriorZeros_hasSum_stripTrace` of `Ch12_TraceGeometric/Sec5`. -/
private theorem page520_hasSum_stripTrace (τ : ℝ≥0ˣ →ₜ* C𝔽)
    (hτ : RightInverse τ (ideleClassNorm F)) {β s : ℝ} (hβ : 0 < β) (hs : 1 < s)
    (hedge : ∀ χ : PontryaginDual C𝔽, (∀ t, χ (τ t) = 1) →
      ∀ z : ℂ, 0 < ord(χ, z) → |z.re - 1 / 2| ≠ β)
    (φ : BruhatCompactSupport C𝔽) (T : nuclearEndomorphisms stripQuot(hβ.le, hs))
    (hT : T.val = stripConv(hβ.le, hs, φ)) :
    HasSum (fun z : interiorZeros(τ, β) ↦ zeroTerm(φ, z)) (hilbertTrace T) := by
  obtain ⟨χ, hχ, hχτ, hlift⟩ := page520_basepoint τ hτ
  have ht := (spectralStripConvolution_trace (F := F) (1 / 2) χ hχ hβ.le hs φ T hT).2
  exact page520_hasSum_interior τ χ hχ hχτ hlift s
    (fun ω z hz ↦ hedge (χ ω) (hχτ ω) z ((page520_ord_pos_iff _ _).mpr hz)) φ ht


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

/-- The local tests of a test are unique, so the local terms do not depend on their choice.
Copy of the private `exteriorZeros_localTerms_congr` of `Ch12_TraceGeometric/Sec5`. -/
private theorem page520_localTerms_congr (φ : BruhatCompactSupport C𝔽)
    {a a' : archTest} {b b' : finiteTest} (ha : archRestricts(φ, a)) (hb : finiteRestricts(φ, b))
    (ha' : archRestricts(φ, a')) (hb' : finiteRestricts(φ, b')) :
    localTerms(φ, a, b) = localTerms(φ, a', b') := by
  have h1 : a = a' := funext fun w ↦ Subtype.ext (funext fun u ↦ (ha w u).trans (ha' w u).symm)
  have h2 : b = b' := funext fun v ↦ Subtype.ext (funext fun u ↦ (hb v u).trans (hb' v u).symm)
  rw [h1, h2]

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
    exact (neg_injective (hS.symm.trans hcut)).trans (page520_localTerms_congr φ ha hb ha' hb')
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
      (htr a b ha hb T₀ rfl) ▸ page520_hasSum_stripTrace τ hτ hβ hs₁(d.hs) hedge φ T₀ rfl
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
    exact ((page520_hasSum_stripTrace τ hτ hβ hs₁(d.hs) hedge φ T hT).unique hI).trans
      (page520_localTerms_congr φ ha' hb' ha hb)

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
  obtain ⟨χ, -, -, hlift⟩ := page520_basepoint τ hτ
  obtain ⟨β, hβ, hβα, hedge⟩ := page520_exists_width χ hα
  have hedge' : ∀ ψ : PontryaginDual C𝔽, (∀ t, ψ (τ t) = 1) →
      ∀ z : ℂ, 0 < ord(ψ, z) → |z.re - 1 / 2| ≠ β := fun ψ hψ z hz ↦
    hedge (ψ.comp restriction) z (by rw [hlift ψ hψ]; exact (page520_ord_pos_iff _ _).mp hz)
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

end RiemannMasullo.Isolated
