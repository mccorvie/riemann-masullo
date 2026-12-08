module

public import RiemannMasullo.Ch12_TraceGeometric.Sec4_MultiTypeTraceLimitOrder
public import RiemannMasullo.Ch12_TraceGeometric.Sec1a
import RiemannMasullo.AppC_LCTVS.Sec3a_SchattenInclusion
import RiemannMasullo.Ch12_TraceGeometric.Sec4_SmoothRadiusLawCofinal
import RiemannMasullo.Ch12_TraceGeometric.Sec4_PolarProjectionDefectLimit
import Mathlib.Tactic.Choose

/-!
# The smoothened diagonal of the cofinal quotient kernels (I398)

Theorem 12.4.1.1 (#7354, ERRATA I398) asks for a quotient kernel of the operator that meets the
hypotheses of Proposition 12.2.2.2(2), p. 508 — regular almost everywhere on the diagonal for a
D′-sequence, with absolutely integrable smoothened diagonal — and whose smoothened diagonal
integral is the computed orbital sum up to `o(1)`.

`exists_sLocalTrace_sqrtPath_kernelSmoothenedDiagonal_sub_sharpMass_tendsto_zero` gives both
kernels of the order-`s` annular family of L13, along the square-root path:
- the explicit kernel `K(x, y) = √(N x N y) κ(x, y) / (c_S w_s(ℓ y))` of the uncompressed operator
  `C L`;
- an `L²` kernel `k^PW_L` of its compression to the full band of radius `√L`, which exists since
  that compression is nuclear, hence Hilbert–Schmidt.

For every Borel D′-sequence `U` of the quotient Haar measure and every representative, the
diagonal is regular almost everywhere, the smoothened diagonal is integrable for the Sobolev
measure and integrates to the trace (Theorem 12.1.1.2(1), `integral_dSequenceKernelSmoothening_diagonal`),
and that integral minus the sharp orbital sum at `L √L` tends to zero. Written against Haar
measure, `k_L(x, x) = w_s(ℓ x) · D′k^PW_L(x, x)` is the kernel diagonal that the hypotheses
`_hDiag` and `_hComparison` of `sLocalTrace_asymptotic_of_sharp_comparison` ask for, along the
path; and the conclusion (12.4.1.1) of Theorem 12.4.1.1 follows for it.

`exists_sLocalTrace_sqrtPath_multiType_kernelSmoothenedDiagonal_sub_sharpMass_tendsto_zero` is the
same statement for the compression of `Σⱼ Cⱼ` of a finite sum of angular types
(`exists_sLocalTrace_sqrtPath_multiType_compressedTrace_sub_sharpMass_tendsto_zero_and_polar`).
Its asymptotic step, `sLocalTrace_asymptotic_of_sharp_comparison_multiType_of_tendsto`, holds
along any filter on which the radius tends to infinity.
-/

public noncomputable section

open Filter Function IsDedekindDomain MeasureTheory NumberField Set
open scoped BigOperators ContDiff ENNReal NNReal NumberField.AdeleRing SchwartzMap Topology

namespace RiemannMasullo

set_option maxSynthPendingDepth 8
set_option quotPrecheck false

variable {F : Type*} [Field F] [NumberField F]
  {S : Finset (HeightOneSpectrum (𝓞 F))}

local notation "A" => SAdeleRing F S
local notation "I" => (SAdeleRing F S)ˣ
local notation "H" => sProjectedDiagonal F S
local notation "J" => SIdeleQuotient F S
local notation "J₁" => (sIdeleQuotientNorm F S).ker
local notation "V" => HeightOneSpectrum (𝓞 F)
local notation "C𝔽" => IdeleClassGroup (𝓞 F) F
local notation "Q" => continuousSIdeleQuotientNorm F S
local notation "ℓ" => logSIdeleQuotientNorm F S
local notation "μJ" => sLocalQuotientTamagawaMeasure F S
local notation "μI" => sMultiplicativeTamagawaMeasure F S
local notation "ν(" s ")" => intervalSobolevMeasure μJ ℓ 0 0 s
local notation "W(" s ")" => CompactIntervalSobolev μJ ℓ 0 0 s
local notation "halfPos" => (show (0 : ℝ) < 1 / 2 by norm_num)
local notation "modS(" z ")" => ((∏ w : InfinitePlace F, ‖(z : A).1 w‖ ^ InfinitePlace.mult w) *
  ∏ v : S, ‖(z : A).2 v‖)
local notation "volume₁" => ((sLocalNormOneQuotientMeasure F S) univ).toReal
local notation "archTest" => ((w : InfinitePlace F) → BruhatCompactSupport w.Completionˣ)
local notation "finiteTest" => ((v : S) → BruhatCompactSupport (v.val.adicCompletion F)ˣ)
local notation "archClass(" w ")" => IdeleClassGroup.ofCompletion (𝓞 F) F w
local notation "finiteClass(" v ")" => IdeleClassGroup.ofAdicCompletion (𝓞 F) F v
local notation "finiteVolume(" v ")" =>
  (finiteLocalMultiplicativeTamagawaMeasure F v
    ((HeightOneSpectrum.adicCompletionIntegers F v).units : Set _)).toReal
local notation "principalValues(" a "," b ")" =>
  ((∑ w : InfinitePlace F, infiniteConnesWeilPrincipalValue w (a w)) +
    ∑ v : S, ((Real.log (v.val.asIdeal.absNorm : ℝ) / finiteVolume(v.val) : ℝ) : ℂ) *
      finiteConnesWeilPrincipalValue v.val 1 (b v))

attribute [local instance] instIdeleClassMeasurableSpaceSec1 instIdeleClassT2Sec1
  instIdeleClassLocallyCompactSec1 instSIdeleQuotientMeasurableSpaceSec1
  instNormOneSIdeleQuotientMeasurableSpaceSec1 instSAdeleMeasurableSpaceSec1
  instSIdeleLocallyCompactSec1 instFiniteCompletionUnitsLocallyCompactSec4b
  instSIdeleQuotientBorelSpaceSec1 instSIdeleQuotientT2Sec1
  instSIdeleQuotientLocallyCompactSec1 instSIdeleQuotientSecondCountableSec1
  instSIdeleQuotientHaarMeasureSec1

local instance instSIdeleT2KernelDiagonalSmoothening : T2Space I :=
  (sIdeleGroup_description F S).2.1

local instance instSmootheningOrderFinite (s : ℝ) :
    IsFiniteMeasureOnCompacts (ν(s) : Measure J) := by
  let : IsLocallyFiniteMeasure (ν(s) : Measure J) :=
    IsLocallyFiniteMeasure.withDensity_ofReal
      (continuous_intervalSobolevDensity_comp_logSIdeleQuotientNorm (F := F) (S := S) s)
  infer_instance

local instance instSmootheningOrderInnerRegular (s : ℝ) :
    Measure.InnerRegular (ν(s) : Measure J) := by
  let : IsLocallyFiniteMeasure (ν(s) : Measure J) :=
    IsLocallyFiniteMeasure.withDensity_ofReal
      (continuous_intervalSobolevDensity_comp_logSIdeleQuotientNorm (F := F) (S := S) s)
  infer_instance

/-- Paper: Theorem 12.1.1.2(1), p. 499, for the quotient Sobolev spaces of the S-local trace.
For a nuclear integral operator of `W(s)` with an `L²` kernel, any representative `κ` of the
kernel and any Borel D′-sequence of the quotient Haar measure, the diagonal is regular almost
everywhere, the smoothened diagonal is integrable for the Sobolev measure, and its integral is
the trace. -/
theorem integral_dSequenceKernelSmoothening_diagonal_intervalSobolev {s : ℝ}
    (T : nuclearEndomorphisms W(s)) (k : Lp ℂ 2 ((ν(s) : Measure J).prod ν(s)))
    (hk : (integralKernelOperator ν(s) k).val = T.val) (κ : J × J → ℂ)
    (hκ : κ =ᵐ[(ν(s) : Measure J).prod ν(s)] k) {U : ℕ → Set J} (hU : IsDPrimeSequence μJ U)
    (hBorel : ∀ n, MeasurableSet (U n)) :
    (∀ᵐ x ∂μJ, (x, x) ∈ dSequenceRegularSet ((μJ).prod μJ) (fun n ↦ U n ×ˢ U n) κ) ∧
      Integrable (fun x ↦ dSequenceKernelSmoothening μJ U κ (x, x)) ν(s) ∧
      ∫ x, dSequenceKernelSmoothening μJ U κ (x, x) ∂ν(s) = hilbertTrace T := by
  let w : J → ℝ≥0 := fun q ↦ (intervalSobolevDensity 0 0 s (ℓ q)).toNNReal
  have hw : Continuous w :=
    continuous_real_toNNReal.comp
      (continuous_intervalSobolevDensity_comp_logSIdeleQuotientNorm (F := F) (S := S) s)
  have hwpos (x : J) : 0 < w x := Real.toNNReal_pos.mpr (intervalSobolevDensity_zero_zero_pos s _)
  have hν : (ν(s) : Measure J) = (μJ).withDensity (fun q ↦ (w q : ℝ≥0∞)) := rfl
  have hT : IsNuclearOperator (integralKernelOperator ν(s) k).val := by
    rw [hk]
    exact T.property
  have hreg := ae_diagonal_mem_dSequenceRegularSet hκ hU hBorel hw hwpos hν hT
  obtain ⟨hint, heq⟩ := integral_dSequenceKernelSmoothening_diagonal hκ hU hBorel hw hwpos hν hT
  refine ⟨hreg, hint, heq.trans ?_⟩
  congr 1
  exact Subtype.ext hk

/-- The integral against the quotient Sobolev measure of order `s` is the integral against the
quotient Haar measure of the function times the Sobolev density `w_s(ℓ x)`. -/
theorem integral_intervalSobolevMeasure_eq_haar {s : ℝ} (G : J → ℂ) :
    ∫ x, G x ∂ν(s) = ∫ x, (intervalSobolevDensity 0 0 s (ℓ x) : ℂ) * G x ∂μJ := by
  let w : J → ℝ≥0 := fun q ↦ (intervalSobolevDensity 0 0 s (ℓ q)).toNNReal
  have hw : Measurable w :=
    (continuous_real_toNNReal.comp
      (continuous_intervalSobolevDensity_comp_logSIdeleQuotientNorm (F := F) (S := S) s)).measurable
  have hν : (ν(s) : Measure J) = (μJ).withDensity (fun q ↦ (w q : ℝ≥0∞)) := rfl
  rw [hν, integral_withDensity_eq_integral_smul hw]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  have hwx : (w x : ℝ) = intervalSobolevDensity 0 0 s (ℓ x) :=
    Real.coe_toNNReal _ (intervalSobolevDensity_zero_zero_pos s _).le
  show w x • G x = (intervalSobolevDensity 0 0 s (ℓ x) : ℂ) * G x
  rw [NNReal.smul_def, hwx, Complex.real_smul]

/-- Integrability against the quotient Sobolev measure of order `s` is integrability against the
quotient Haar measure of the function times the Sobolev density `w_s(ℓ x)`. -/
theorem integrable_intervalSobolevMeasure_iff_haar {s : ℝ} (G : J → ℂ) :
    Integrable G ν(s) ↔
      Integrable (fun x ↦ (intervalSobolevDensity 0 0 s (ℓ x) : ℂ) * G x) μJ := by
  let w : J → ℝ≥0 := fun q ↦ (intervalSobolevDensity 0 0 s (ℓ q)).toNNReal
  have hw : Measurable w :=
    (continuous_real_toNNReal.comp
      (continuous_intervalSobolevDensity_comp_logSIdeleQuotientNorm (F := F) (S := S) s)).measurable
  have hν : (ν(s) : Measure J) = (μJ).withDensity (fun q ↦ (w q : ℝ≥0∞)) := rfl
  rw [hν, integrable_withDensity_iff_integrable_smul hw]
  refine integrable_congr (ae_of_all _ fun x ↦ ?_)
  have hwx : (w x : ℝ) = intervalSobolevDensity 0 0 s (ℓ x) :=
    Real.coe_toNNReal _ (intervalSobolevDensity_zero_zero_pos s _).le
  change (w x) • G x = _
  rw [NNReal.smul_def, hwx, Complex.real_smul]

/-- The path form of the conclusion of `sLocalTrace_asymptotic_of_sharp_comparison`: a family of
diagonal integrals that agrees with the sharp orbital sum at `L √L` up to `o(1)` has the
asymptotic (12.4.1.1) along the square-root path. The proof is that of the theorem on main, with
the filter `atTop ×ˢ atTop` replaced by the path `L ↦ (L, √L)`, along which `L √L → ∞`. -/
private theorem sLocalTrace_asymptotic_sqrtPath_of_sharp_comparison
    (φ : BruhatCompactSupport C𝔽)
    (hPic : Subsingleton (CommRing.Pic ((S : Set V).integer F)))
    (hRam : ∀ v : V, differentIdeal ℤ (𝓞 F) ≤ v.asIdeal → v ∈ S)
    (hOutside : ∀ (a : outsideIntegralIdeleUnits F S) (c : C𝔽),
      φ.val (QuotientGroup.mk a.val * c) = φ.val c)
    (f : BruhatCompactSupport I)
    (hLift : ∀ g : I, HasSum (fun ξ : H ↦ f.val (ξ.val * g))
      (φ.val (QuotientGroup.mk (sIdeleInsertion F S g))))
    (d : ℝ → ℂ)
    (hComparison : Tendsto (fun L : ℝ ↦ d L -
      ∑' ξ : H, sLocalTraceSharpMass f ξ (L * Real.sqrt L)) atTop (𝓝 0)) :
    ∃ (a : archTest) (b : finiteTest),
      (∀ (w : InfinitePlace F) (u : w.Completionˣ),
        (a w).val u = φ.val (archClass(w) u)) ∧
      (∀ (v : S) (u : (v.val.adicCompletion F)ˣ),
        (b v).val u = φ.val (finiteClass(v.val) u)) ∧
      Tendsto (fun L : ℝ ↦ d L / (volume₁ : ℂ) -
        φ.val 1 * (Real.log (L * Real.sqrt L) : ℂ)) atTop (𝓝 principalValues(a, b)) := by
  obtain ⟨a, b, M, ha, hb, hsum, hN⟩ :=
    sLocalTraceSharpMass_asymptotic (F := F) (S := S) φ hPic hRam hOutside f hLift
  refine ⟨a, b, ha, hb, ?_⟩
  have hp : Tendsto (fun L : ℝ ↦ L * Real.sqrt L) atTop atTop :=
    tendsto_id.atTop_mul_atTop₀ (Real.tendsto_sqrt_atTop)
  have hM : ∀ᶠ L : ℝ in atTop,
      ∑' ξ : H, sLocalTraceSharpMass f ξ (L * Real.sqrt L) = M (L * Real.sqrt L) :=
    (hp.eventually hsum).mono fun L h ↦ h.tsum_eq
  have hComp : Tendsto (fun L : ℝ ↦ d L - M (L * Real.sqrt L)) atTop (𝓝 0) :=
    hComparison.congr' (hM.mono fun L h ↦ by rw [h])
  let G := (sIdeleQuotientNorm F S).ker
  let : CompactSpace G := isCompact_iff_compactSpace.mp
    ((isProperMap_sIdeleQuotientNorm F S).isCompact_preimage (isCompact_singleton (x := 1)))
  let μ := sLocalNormOneQuotientMeasure F S
  have : μ.IsHaarMeasure := (sLocalNormOneQuotientMeasure_normProduct (F := F) (S := S)).1
  have hv : (volume₁ : ℂ) ≠ 0 := by
    refine Complex.ofReal_ne_zero.mpr (ENNReal.toReal_ne_zero.mpr ⟨?_, ?_⟩)
    · exact isOpen_univ.measure_ne_zero μ univ_nonempty
    · exact measure_ne_top μ univ
  have h := (hComp.add (hN.comp hp)).div_const (volume₁ : ℂ)
  have hc : (0 + (volume₁ : ℂ) * principalValues(a, b)) / (volume₁ : ℂ) =
      principalValues(a, b) := by
    rw [zero_add, mul_comm, mul_div_cancel_right₀ _ hv]
  rw [hc] at h
  refine h.congr' (Eventually.of_forall fun L ↦ ?_)
  change (d L - M (L * Real.sqrt L) +
    (M (L * Real.sqrt L) - (volume₁ : ℂ) * φ.val 1 * (Real.log (L * Real.sqrt L) : ℂ))) / _ = _
  field_simp
  ring

set_option maxHeartbeats 1600000 in
/-- Paper: Theorem 12.4.1.1, (12.4.1.1) and Steps II–III, pp. 514–519, with Proposition
12.2.2.2(2), p. 508, and Theorem 12.1.1.2(1), p. 499 (ERRATA I398). The order-`s` operators
`C L` of the smooth annular orbit kernel along the square-root path (L13,
`exists_sLocalTrace_sqrtPath_compressedTrace_sub_sharpMass_tendsto_zero`) have descended
quotient kernels that meet the hypotheses of Proposition 12.2.2.2(2), and their smoothened
diagonal integrals are the computed sharp orbital sums up to `o(1)`:
- the explicit kernel `K(x, y) = √(N x N y) κ(x, y) / (c_S w_s(ℓ y))` of `C L`: for every Borel
  D′-sequence `U` of the quotient Haar measure, eventually along the path its diagonal is
  regular almost everywhere, its smoothened diagonal is integrable for the Sobolev measure and
  integrates to the trace of `C L`, and that integral minus `Σ_ξ sharp(f, ξ, L √L)` tends to
  zero;
- the `L²` kernel `k^PW_L` of the compression of `C L` to the full band of radius `√L`: for every
  Borel D′-sequence and every representative `κ^PW_L` of `k^PW_L`, at every `L` the diagonal
  is regular almost everywhere and the smoothened diagonal is integrable and integrates to the
  compressed trace, and that integral minus the sharp sum tends to zero;
- written against Haar measure, `w_s(ℓ x) · D′κ^PW_L(x, x)` satisfies (12.4.1.1):
  `(∫ w_s(ℓ x) D′κ^PW_L(x, x) dμ) / vol(J¹) - φ(1) log(L √L)` tends to the sum of the local
  principal values of `φ`.
The first two items are Theorem 12.1.1.2(1) (`integral_dSequenceKernelSmoothening_diagonal`),
applied to the nuclear operator `C L` and to its nuclear, hence Hilbert–Schmidt, compression;
the limits are the uncompressed and compressed limits of
`exists_sLocalTrace_sqrtPath_compressedTrace_sub_sharpMass_tendsto_zero_and_polar_of_laws`; the
last item is the path form of `sLocalTrace_asymptotic_of_sharp_comparison`.
Deviation: The test is a single angular type, the small-radius sharp bound `hSharp` is an
explicit hypothesis, the limit is taken along the square-root cofinal path with the smooth
frequency multiplier retained in the kernel, and the PW kernel is any `L²` kernel of the
full-band compression (it is unique as an `L²` class), not a formula. -/
theorem exists_sLocalTrace_sqrtPath_kernelSmoothenedDiagonal_sub_sharpMass_tendsto_zero
    (φ : BruhatCompactSupport C𝔽)
    (hPic : Subsingleton (CommRing.Pic ((S : Set V).integer F)))
    (hRam : ∀ v : V, differentIdeal ℤ (𝓞 F) ≤ v.asIdeal → v ∈ S)
    (hOutside : ∀ (a : outsideIntegralIdeleUnits F S) (g : C𝔽),
      φ.val (QuotientGroup.mk a.val * g) = φ.val g)
    (Φ : BruhatCompactSupport J) (f : BruhatCompactSupport I)
    (hLift : ∀ x : I, HasSum (fun ξ : H ↦ f.val (ξ.val * x)) (Φ.val (QuotientGroup.mk x)))
    (hShared : ∀ x : I, Φ.val (QuotientGroup.mk x) =
      φ.val (QuotientGroup.mk (sIdeleInsertion F S x)))
    (angular : PontryaginDual J₁)
    (hΦ : ∀ (q : J) (h : J₁), Φ.val (q * h.val) = (angular h : ℂ)⁻¹ * Φ.val q)
    (τ : ℝ≥0ˣ →ₜ* I) (hτ : RightInverse τ (sIdeleNorm F S))
    (D : Set I) (hD : IsFundamentalDomain H D μI)
    (hSharp : ∃ C ≥ 0, ∀ {R : ℝ}, 0 < R → R ≤ 1 →
      Summable (fun ξ : H ↦ ‖sLocalTraceSharpMass f ξ R‖) ∧
      (∑' ξ : H, ‖sLocalTraceSharpMass f ξ R‖) ≤ C * R ^ (1 / 2 : ℝ))
    {s : ℝ} (hs : 0 ≤ s) :
    let ε (p : ℝ × ℝ) := (1 + |p.1|)⁻¹
    let path (L : ℝ) := (L, Real.sqrt L)
    let N (q : J) : ℝ := (Q q).val
    let compress (L : ℝ) (C : nuclearEndomorphisms W(s)) : nuclearEndomorphisms W(s) :=
      let B : Submodule ℂ W(s) := Isolated.sLocalFullPWSobolev (F := F) (S := S) (s := s) hs
        halfPos angular (Real.sqrt L)
      letI : CompleteSpace B :=
        (show IsClosed (B : Set W(s)) from Submodule.isClosed_topologicalClosure _).completeSpace_coe
      Isolated.nuclearCompress B.starProjection C
    let smoothDiag (U : ℕ → Set J) (k : J × J → ℂ) (x : J) : ℂ :=
      dSequenceKernelSmoothening μJ U k (x, x)
    let regular (U : ℕ → Set J) (k : J × J → ℂ) : Prop :=
      ∀ᵐ x ∂μJ, (x, x) ∈ dSequenceRegularSet ((μJ).prod μJ) (fun n ↦ U n ×ˢ U n) k
    let sharp (L : ℝ) : ℂ := ∑' ξ : H, sLocalTraceSharpMass f ξ (L * Real.sqrt L)
    ∃ (σ γ : ℝ × ℝ → Measure ℝ) (κ : ℝ × ℝ → J → J → ℂ)
      (C : ℝ → nuclearEndomorphisms W(s)) (kPW : ℝ → Lp ℂ 2 ((ν(s) : Measure J).prod ν(s))),
      (∀ p, IsProbabilityMeasure (σ p) ∧ IsProbabilityMeasure (γ p) ∧
        σ p (Icc (p.1 - ε p) p.1)ᶜ = 0 ∧ γ p (Icc (p.2 - ε p) p.2)ᶜ = 0) ∧
      let ρ (p : ℝ × ℝ) (q : J) := Isolated.avgCutoff (σ p) (N q) -
        Isolated.avgCutoff ((σ p).map (Inv.inv : ℝ → ℝ)) (N q)
      let b (p : ℝ × ℝ) (r : ℝ) : ℂ := Isolated.avgCutoff (γ p) r
      let K (p : ℝ × ℝ) (x : J × J) : ℂ := (Real.sqrt (N x.1 * N x.2) : ℂ) * κ p x.1 x.2 /
        ((sLocalTraceMeasureFactor S : ℂ) * (intervalSobolevDensity 0 0 s (ℓ x.2) : ℂ))
      (∀ p (x y : I), κ p (QuotientGroup.mk x) (QuotientGroup.mk y) =
        ∑' ξ : H, sLocalTraceCutoffKernel f (fun z ↦ (ρ p (QuotientGroup.mk z) : ℂ))
          (fun z ↦ b p (modS(z))) x (ξ.val * y).val) ∧
      (∀ᶠ L : ℝ in atTop, ∃ hK : MemLp (K (path L)) 2 ((ν(s) : Measure J).prod ν(s)),
        (C L).val = (integralKernelOperator ν(s) (hK.toLp (K (path L)))).val) ∧
      (∀ L : ℝ, (integralKernelOperator ν(s) (kPW L)).val = (compress L (C L)).val) ∧
      (∀ U : ℕ → Set J, IsDPrimeSequence μJ U → (∀ n, MeasurableSet (U n)) →
        (∀ᶠ L : ℝ in atTop, regular U (K (path L)) ∧
          Integrable (smoothDiag U (K (path L))) ν(s) ∧
          ∫ x, smoothDiag U (K (path L)) x ∂ν(s) = hilbertTrace (C L)) ∧
        Tendsto (fun L : ℝ ↦ (∫ x, smoothDiag U (K (path L)) x ∂ν(s)) - sharp L) atTop
          (𝓝 0)) ∧
      (∀ U : ℕ → Set J, IsDPrimeSequence μJ U → (∀ n, MeasurableSet (U n)) →
        ∀ κPW : ℝ → J × J → ℂ,
          (∀ L, κPW L =ᵐ[(ν(s) : Measure J).prod ν(s)] kPW L) →
        (∀ L : ℝ, regular U (κPW L) ∧ Integrable (smoothDiag U (κPW L)) ν(s) ∧
          ∫ x, smoothDiag U (κPW L) x ∂ν(s) = hilbertTrace (compress L (C L))) ∧
        (∀ L : ℝ, Integrable (fun x ↦ (intervalSobolevDensity 0 0 s (ℓ x) : ℂ) *
            smoothDiag U (κPW L) x) μJ ∧
          ∫ x, (intervalSobolevDensity 0 0 s (ℓ x) : ℂ) * smoothDiag U (κPW L) x ∂μJ =
            ∫ x, smoothDiag U (κPW L) x ∂ν(s)) ∧
        Tendsto (fun L : ℝ ↦ (∫ x, smoothDiag U (κPW L) x ∂ν(s)) - sharp L) atTop (𝓝 0)) ∧
      ∃ (a : archTest) (b : finiteTest),
        (∀ (w : InfinitePlace F) (u : w.Completionˣ),
          (a w).val u = φ.val (archClass(w) u)) ∧
        (∀ (v : S) (u : (v.val.adicCompletion F)ˣ),
          (b v).val u = φ.val (finiteClass(v.val) u)) ∧
        ∀ U : ℕ → Set J, IsDPrimeSequence μJ U → (∀ n, MeasurableSet (U n)) →
          ∀ κPW : ℝ → J × J → ℂ,
            (∀ L, κPW L =ᵐ[(ν(s) : Measure J).prod ν(s)] kPW L) →
          Tendsto (fun L : ℝ ↦ (∫ x, (intervalSobolevDensity 0 0 s (ℓ x) : ℂ) *
              smoothDiag U (κPW L) x ∂μJ) / (volume₁ : ℂ) -
            φ.val 1 * (Real.log (L * Real.sqrt L) : ℂ)) atTop (𝓝 principalValues(a, b)) := by
  classical
  intro ε path N compress smoothDiag regular sharp
  have hεPos (p : ℝ × ℝ) : 0 < ε p := inv_pos.mpr (by positivity)
  choose σ hσprob hσatom hσ hσsmooth using fun p : ℝ × ℝ ↦
    exists_smoothRadiusLaw (sub_lt_self p.1 (hεPos p))
  choose γ hγprob _ hγ hγsmooth using fun p : ℝ × ℝ ↦
    exists_smoothRadiusLaw (sub_lt_self p.2 (hεPos p))
  obtain ⟨κ, C, hRep, hOp, -, -, hUncLim, hL13, -⟩ :=
    exists_sLocalTrace_sqrtPath_compressedTrace_sub_sharpMass_tendsto_zero_and_polar_of_laws
      φ hPic hRam hOutside Φ f hLift hShared angular hΦ τ hτ D hD hSharp hs σ γ hσprob hσatom hσ
      hσsmooth hγprob hγ hγsmooth
  have hPW (L : ℝ) : ∃ k : Lp ℂ 2 ((ν(s) : Measure J).prod ν(s)),
      (integralKernelOperator ν(s) k).val = (compress L (C L)).val := by
    obtain ⟨k, hk⟩ := (bijective_integralKernelOperator ν(s)).surjective
      ⟨(compress L (C L)).val,
        mem_hilbertSchmidtOperators_of_isNuclearOperator (compress L (C L)).property⟩
    exact ⟨k, congrArg Subtype.val hk⟩
  choose kPW hkPW using hPW
  have hLiftGlobal (x : I) : HasSum (fun ξ : H ↦ f.val (ξ.val * x))
      (φ.val (QuotientGroup.mk (sIdeleInsertion F S x))) := by
    rw [← hShared x]
    exact hLift x
  -- The PW kernel: Theorem 12.1.1.2(1) at every level.
  have hPWData (U : ℕ → Set J) (hU : IsDPrimeSequence μJ U) (hBorel : ∀ n, MeasurableSet (U n))
      (κPW : ℝ → J × J → ℂ) (hκPW : ∀ L, κPW L =ᵐ[(ν(s) : Measure J).prod ν(s)] kPW L) :
      (∀ L : ℝ, regular U (κPW L) ∧ Integrable (smoothDiag U (κPW L)) ν(s) ∧
        ∫ x, smoothDiag U (κPW L) x ∂ν(s) = hilbertTrace (compress L (C L))) ∧
      (∀ L : ℝ, Integrable (fun x ↦ (intervalSobolevDensity 0 0 s (ℓ x) : ℂ) *
          smoothDiag U (κPW L) x) μJ ∧
        ∫ x, (intervalSobolevDensity 0 0 s (ℓ x) : ℂ) * smoothDiag U (κPW L) x ∂μJ =
          ∫ x, smoothDiag U (κPW L) x ∂ν(s)) ∧
      Tendsto (fun L : ℝ ↦ (∫ x, smoothDiag U (κPW L) x ∂ν(s)) - sharp L) atTop (𝓝 0) := by
    have hD' (L : ℝ) := integral_dSequenceKernelSmoothening_diagonal_intervalSobolev
      (compress L (C L)) (kPW L) (hkPW L) (κPW L) (hκPW L) hU hBorel
    refine ⟨hD', fun L ↦ ⟨(integrable_intervalSobolevMeasure_iff_haar _).mp (hD' L).2.1,
      (integral_intervalSobolevMeasure_eq_haar _).symm⟩, ?_⟩
    refine hL13.congr' (Eventually.of_forall fun L ↦ ?_)
    exact congrArg (· - sharp L) (hD' L).2.2.symm
  refine ⟨σ, γ, κ, C, kPW, fun p ↦ ⟨hσprob p, hγprob p, hσ p, hγ p⟩, hRep, hOp, hkPW, ?_,
    hPWData, ?_⟩
  · intro U hU hBorel
    have hEv : ∀ᶠ L : ℝ in atTop, regular U (fun x ↦ (Real.sqrt (N x.1 * N x.2) : ℂ) *
          κ (path L) x.1 x.2 / ((sLocalTraceMeasureFactor S : ℂ) *
            (intervalSobolevDensity 0 0 s (ℓ x.2) : ℂ))) ∧
        Integrable (smoothDiag U (fun x ↦ (Real.sqrt (N x.1 * N x.2) : ℂ) *
          κ (path L) x.1 x.2 / ((sLocalTraceMeasureFactor S : ℂ) *
            (intervalSobolevDensity 0 0 s (ℓ x.2) : ℂ)))) ν(s) ∧
        ∫ x, smoothDiag U (fun x ↦ (Real.sqrt (N x.1 * N x.2) : ℂ) *
          κ (path L) x.1 x.2 / ((sLocalTraceMeasureFactor S : ℂ) *
            (intervalSobolevDensity 0 0 s (ℓ x.2) : ℂ))) x ∂ν(s) = hilbertTrace (C L) := by
      filter_upwards [hOp] with L hL
      obtain ⟨hK, hCL⟩ := hL
      exact integral_dSequenceKernelSmoothening_diagonal_intervalSobolev (C L) (hK.toLp _)
        hCL.symm _ hK.coeFn_toLp.symm hU hBorel
    refine ⟨hEv, hUncLim.congr' ?_⟩
    filter_upwards [hEv] with L hL
    exact congrArg (· - sharp L) hL.2.2.symm
  · obtain ⟨a, b, ha, hb, -⟩ := sLocalTrace_asymptotic_sqrtPath_of_sharp_comparison φ hPic hRam
      hOutside f hLiftGlobal (fun L ↦ hilbertTrace (compress L (C L))) hL13
    refine ⟨a, b, ha, hb, fun U hU hBorel κPW hκPW ↦ ?_⟩
    obtain ⟨-, hHaar, hLim⟩ := hPWData U hU hBorel κPW hκPW
    obtain ⟨a', b', ha', hb', hasym⟩ := sLocalTrace_asymptotic_sqrtPath_of_sharp_comparison φ hPic
      hRam hOutside f hLiftGlobal
      (fun L ↦ ∫ x, (intervalSobolevDensity 0 0 s (ℓ x) : ℂ) * smoothDiag U (κPW L) x ∂μJ)
      (hLim.congr fun L ↦ by rw [(hHaar L).2])
    have hab : a' = a ∧ b' = b := by
      constructor
      · funext w
        apply Subtype.ext
        funext u
        exact (ha' w u).trans (ha w u).symm
      · funext v
        apply Subtype.ext
        funext u
        exact (hb' v u).trans (hb v u).symm
    rw [hab.1, hab.2] at hasym
    exact hasym

/-- Paper: Theorem 12.4.1.1, (12.4.1.1), p. 514, for a finite sum of tests, along any filter.
The filter form of the conclusion of `sLocalTrace_asymptotic_of_sharp_comparison` for a finite sum
of tests: along any filter `l` on which the radius `R` tends to infinity, diagonal integrals `d`
that agree with the sum of the sharp orbital sums of the lifts `f j` at radius `R` up to `o(1)`
have the asymptotic (12.4.1.1) in `R`, with the log coefficient `Σⱼ φⱼ(1)` and the sum of the
local principal values of the `φⱼ`. The proof is that of
`sLocalTrace_asymptotic_of_sharp_comparison`: `sLocalTraceSharpMass_asymptotic` for each `φⱼ`,
summed over `j`. -/
theorem sLocalTrace_asymptotic_of_sharp_comparison_multiType_of_tendsto
    {ι : Type*} [Fintype ι] (φ : ι → BruhatCompactSupport C𝔽)
    (hPic : Subsingleton (CommRing.Pic ((S : Set V).integer F)))
    (hRam : ∀ v : V, differentIdeal ℤ (𝓞 F) ≤ v.asIdeal → v ∈ S)
    (hOutside : ∀ (j : ι) (a : outsideIntegralIdeleUnits F S) (c : C𝔽),
      (φ j).val (QuotientGroup.mk a.val * c) = (φ j).val c)
    (f : ι → BruhatCompactSupport I)
    (hLift : ∀ (j : ι) (g : I), HasSum (fun ξ : H ↦ (f j).val (ξ.val * g))
      ((φ j).val (QuotientGroup.mk (sIdeleInsertion F S g))))
    {α : Type*} (l : Filter α) (R : α → ℝ) (hR : Tendsto R l atTop) (d : α → ℂ)
    (hComparison : Tendsto (fun x : α ↦ d x -
      ∑ j, ∑' ξ : H, sLocalTraceSharpMass (f j) ξ (R x)) l (𝓝 0)) :
    ∃ (a : ι → archTest) (b : ι → finiteTest),
      (∀ (j : ι) (w : InfinitePlace F) (u : w.Completionˣ),
        (a j w).val u = (φ j).val (archClass(w) u)) ∧
      (∀ (j : ι) (v : S) (u : (v.val.adicCompletion F)ˣ),
        (b j v).val u = (φ j).val (finiteClass(v.val) u)) ∧
      Tendsto (fun x : α ↦ d x / (volume₁ : ℂ) -
        (∑ j, (φ j).val 1) * (Real.log (R x) : ℂ)) l
        (𝓝 (∑ j, principalValues(a j, b j))) := by
  have hasym := fun j : ι ↦ sLocalTraceSharpMass_asymptotic (F := F) (S := S) (φ j) hPic hRam
    (hOutside j) (f j) (hLift j)
  choose a b M ha hb hsum hN using hasym
  refine ⟨a, b, ha, hb, ?_⟩
  have hM : ∀ᶠ x in l, ∑ j, ∑' ξ : H, sLocalTraceSharpMass (f j) ξ (R x) =
      ∑ j, M j (R x) := by
    filter_upwards [eventually_all.mpr fun j ↦ hR.eventually (hsum j)] with x hx
    exact Finset.sum_congr rfl fun j _ ↦ (hx j).tsum_eq
  have hComp : Tendsto (fun x : α ↦ d x - ∑ j, M j (R x)) l (𝓝 0) :=
    hComparison.congr' (hM.mono fun x h ↦ by rw [h])
  have hNsum : Tendsto (fun x : α ↦ ∑ j, (M j (R x) -
      (volume₁ : ℂ) * (φ j).val 1 * (Real.log (R x) : ℂ))) l
      (𝓝 (∑ j, (volume₁ : ℂ) * principalValues(a j, b j))) :=
    tendsto_finsetSum _ fun j _ ↦ (hN j).comp hR
  let G := (sIdeleQuotientNorm F S).ker
  let : CompactSpace G := isCompact_iff_compactSpace.mp
    ((isProperMap_sIdeleQuotientNorm F S).isCompact_preimage (isCompact_singleton (x := 1)))
  let μ := sLocalNormOneQuotientMeasure F S
  have : μ.IsHaarMeasure := (sLocalNormOneQuotientMeasure_normProduct (F := F) (S := S)).1
  have hv : (volume₁ : ℂ) ≠ 0 := by
    refine Complex.ofReal_ne_zero.mpr (ENNReal.toReal_ne_zero.mpr ⟨?_, ?_⟩)
    · exact isOpen_univ.measure_ne_zero μ univ_nonempty
    · exact measure_ne_top μ univ
  have h := (hComp.add hNsum).div_const (volume₁ : ℂ)
  have hc : (0 + ∑ j, (volume₁ : ℂ) * principalValues(a j, b j)) / (volume₁ : ℂ) =
      ∑ j, principalValues(a j, b j) := by
    rw [zero_add, ← Finset.mul_sum, mul_comm, mul_div_cancel_right₀ _ hv]
  rw [hc] at h
  refine h.congr' (Eventually.of_forall fun x ↦ ?_)
  have e1 : ∑ j, (M j (R x) -
      (volume₁ : ℂ) * (φ j).val 1 * (Real.log (R x) : ℂ)) =
      ∑ j, M j (R x) -
        (volume₁ : ℂ) * (∑ j, (φ j).val 1) * (Real.log (R x) : ℂ) := by
    rw [Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
  change (d x - ∑ j, M j (R x) + ∑ j, (M j (R x) -
    (volume₁ : ℂ) * (φ j).val 1 * (Real.log (R x) : ℂ))) / _ = _
  rw [e1]
  field_simp
  ring

/-- The path form of the conclusion of `sLocalTrace_asymptotic_of_sharp_comparison` for a
finite sum of tests: diagonal integrals that agree with the sum of the sharp orbital sums of the
lifts `f j` at `L √L` up to `o(1)` have the asymptotic (12.4.1.1) with the log coefficient
`Σⱼ φⱼ(1)` and the sum of the local principal values of the `φⱼ`. This is
`sLocalTrace_asymptotic_of_sharp_comparison_multiType_of_tendsto` along the square-root path, on
which `L √L → ∞`. -/
private theorem sLocalTrace_asymptotic_sqrtPath_of_sharp_comparison_multiType
    {ι : Type*} [Fintype ι] (φ : ι → BruhatCompactSupport C𝔽)
    (hPic : Subsingleton (CommRing.Pic ((S : Set V).integer F)))
    (hRam : ∀ v : V, differentIdeal ℤ (𝓞 F) ≤ v.asIdeal → v ∈ S)
    (hOutside : ∀ (j : ι) (a : outsideIntegralIdeleUnits F S) (c : C𝔽),
      (φ j).val (QuotientGroup.mk a.val * c) = (φ j).val c)
    (f : ι → BruhatCompactSupport I)
    (hLift : ∀ (j : ι) (g : I), HasSum (fun ξ : H ↦ (f j).val (ξ.val * g))
      ((φ j).val (QuotientGroup.mk (sIdeleInsertion F S g))))
    (d : ℝ → ℂ)
    (hComparison : Tendsto (fun L : ℝ ↦ d L -
      ∑ j, ∑' ξ : H, sLocalTraceSharpMass (f j) ξ (L * Real.sqrt L)) atTop (𝓝 0)) :
    ∃ (a : ι → archTest) (b : ι → finiteTest),
      (∀ (j : ι) (w : InfinitePlace F) (u : w.Completionˣ),
        (a j w).val u = (φ j).val (archClass(w) u)) ∧
      (∀ (j : ι) (v : S) (u : (v.val.adicCompletion F)ˣ),
        (b j v).val u = (φ j).val (finiteClass(v.val) u)) ∧
      Tendsto (fun L : ℝ ↦ d L / (volume₁ : ℂ) -
        (∑ j, (φ j).val 1) * (Real.log (L * Real.sqrt L) : ℂ)) atTop
        (𝓝 (∑ j, principalValues(a j, b j))) :=
  sLocalTrace_asymptotic_of_sharp_comparison_multiType_of_tendsto φ hPic hRam hOutside f hLift
    atTop (fun L : ℝ ↦ L * Real.sqrt L) (tendsto_id.atTop_mul_atTop₀ Real.tendsto_sqrt_atTop) d
    hComparison

set_option maxHeartbeats 1600000 in
/-- Paper: Theorem 12.4.1.1, (12.4.1.1) and Steps II–III, pp. 514–519, with Proposition
12.2.2.2(2), p. 508, and Theorem 12.1.1.2(1), p. 499 (ERRATA I398), for a test that is a finite
sum of angular types. The operator `Σⱼ C j L` of
`exists_sLocalTrace_sqrtPath_multiType_compressedTrace_sub_sharpMass_tendsto_zero_and_polar`,
compressed to the closed sum of the full bands of the types of radius `√L`, has an `L²` kernel
`k^PW_L`. For every Borel D′-sequence `U` of the quotient Haar measure and every representative
`κ^PW_L`, at every `L` the diagonal is regular almost everywhere and the smoothened diagonal is
integrable for the Sobolev measure and integrates to the compressed trace; that integral minus
`Σⱼ Σ_ξ sharp(f j, ξ, L √L)` tends to zero; and written against Haar measure it satisfies
(12.4.1.1) with the log coefficient `Σⱼ φⱼ(1)` and the sum of the local principal values of the
`φⱼ`.
Deviation: The test is a finite sum of angular types with pairwise distinct types; each lift
has its own small-radius sharp bound; the band is the closed sum of the full bands of the types
that occur; the limit is taken along the square-root cofinal path with the smooth frequency
multiplier retained in the kernels; the PW kernel is any `L²` kernel of the compression. -/
theorem exists_sLocalTrace_sqrtPath_multiType_kernelSmoothenedDiagonal_sub_sharpMass_tendsto_zero
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (φ : ι → BruhatCompactSupport C𝔽)
    (hPic : Subsingleton (CommRing.Pic ((S : Set V).integer F)))
    (hRam : ∀ v : V, differentIdeal ℤ (𝓞 F) ≤ v.asIdeal → v ∈ S)
    (hOutside : ∀ (j : ι) (a : outsideIntegralIdeleUnits F S) (g : C𝔽),
      (φ j).val (QuotientGroup.mk a.val * g) = (φ j).val g)
    (Φ : ι → BruhatCompactSupport J) (f : ι → BruhatCompactSupport I)
    (hLift : ∀ (j : ι) (x : I),
      HasSum (fun ξ : H ↦ (f j).val (ξ.val * x)) ((Φ j).val (QuotientGroup.mk x)))
    (hShared : ∀ (j : ι) (x : I), (Φ j).val (QuotientGroup.mk x) =
      (φ j).val (QuotientGroup.mk (sIdeleInsertion F S x)))
    (χ : ι → PontryaginDual J₁) (hχ : Injective χ)
    (hΦ : ∀ (j : ι) (q : J) (h : J₁), (Φ j).val (q * h.val) = (χ j h : ℂ)⁻¹ * (Φ j).val q)
    (τ : ℝ≥0ˣ →ₜ* I) (hτ : RightInverse τ (sIdeleNorm F S))
    (D : Set I) (hD : IsFundamentalDomain H D μI)
    (hSharp : ∀ j : ι, ∃ C ≥ 0, ∀ {R : ℝ}, 0 < R → R ≤ 1 →
      Summable (fun ξ : H ↦ ‖sLocalTraceSharpMass (f j) ξ R‖) ∧
      (∑' ξ : H, ‖sLocalTraceSharpMass (f j) ξ R‖) ≤ C * R ^ (1 / 2 : ℝ))
    {s : ℝ} (hs : 0 ≤ s) :
    let ε (p : ℝ × ℝ) := (1 + |p.1|)⁻¹
    let path (L : ℝ) := (L, Real.sqrt L)
    let N (q : J) : ℝ := (Q q).val
    let compress (L : ℝ) (C : nuclearEndomorphisms W(s)) : nuclearEndomorphisms W(s) :=
      let B : Submodule ℂ W(s) := (⨆ j, Isolated.sLocalFullPWSobolev (F := F) (S := S) (s := s) hs
        halfPos (χ j) (Real.sqrt L)).topologicalClosure
      letI : CompleteSpace B :=
        (show IsClosed (B : Set W(s)) from Submodule.isClosed_topologicalClosure _).completeSpace_coe
      Isolated.nuclearCompress B.starProjection C
    let smoothDiag (U : ℕ → Set J) (k : J × J → ℂ) (x : J) : ℂ :=
      dSequenceKernelSmoothening μJ U k (x, x)
    let regular (U : ℕ → Set J) (k : J × J → ℂ) : Prop :=
      ∀ᵐ x ∂μJ, (x, x) ∈ dSequenceRegularSet ((μJ).prod μJ) (fun n ↦ U n ×ˢ U n) k
    let sharp (L : ℝ) : ℂ := ∑ j, ∑' ξ : H, sLocalTraceSharpMass (f j) ξ (L * Real.sqrt L)
    ∃ (σ γ : ℝ × ℝ → Measure ℝ) (κ : ι → ℝ × ℝ → J → J → ℂ)
      (C : ι → ℝ → nuclearEndomorphisms W(s))
      (kPW : ℝ → Lp ℂ 2 ((ν(s) : Measure J).prod ν(s))),
      (∀ p, IsProbabilityMeasure (σ p) ∧ IsProbabilityMeasure (γ p) ∧
        σ p (Icc (p.1 - ε p) p.1)ᶜ = 0 ∧ γ p (Icc (p.2 - ε p) p.2)ᶜ = 0) ∧
      let ρ (p : ℝ × ℝ) (q : J) := Isolated.avgCutoff (σ p) (N q) -
        Isolated.avgCutoff ((σ p).map (Inv.inv : ℝ → ℝ)) (N q)
      let b (p : ℝ × ℝ) (r : ℝ) : ℂ := Isolated.avgCutoff (γ p) r
      let K (j : ι) (p : ℝ × ℝ) (x : J × J) : ℂ :=
        (Real.sqrt (N x.1 * N x.2) : ℂ) * κ j p x.1 x.2 /
          ((sLocalTraceMeasureFactor S : ℂ) * (intervalSobolevDensity 0 0 s (ℓ x.2) : ℂ))
      (∀ (j : ι) p (x y : I), κ j p (QuotientGroup.mk x) (QuotientGroup.mk y) =
        ∑' ξ : H, sLocalTraceCutoffKernel (f j) (fun z ↦ (ρ p (QuotientGroup.mk z) : ℂ))
          (fun z ↦ b p (modS(z))) x (ξ.val * y).val) ∧
      (∀ᶠ L : ℝ in atTop, ∀ j : ι, ∃ hK : MemLp (K j (path L)) 2 ((ν(s) : Measure J).prod ν(s)),
        (C j L).val = (integralKernelOperator ν(s) (hK.toLp (K j (path L)))).val) ∧
      (∀ L : ℝ, (integralKernelOperator ν(s) (kPW L)).val = (compress L (∑ j, C j L)).val) ∧
      (∀ U : ℕ → Set J, IsDPrimeSequence μJ U → (∀ n, MeasurableSet (U n)) →
        ∀ κPW : ℝ → J × J → ℂ,
          (∀ L, κPW L =ᵐ[(ν(s) : Measure J).prod ν(s)] kPW L) →
        (∀ L : ℝ, regular U (κPW L) ∧ Integrable (smoothDiag U (κPW L)) ν(s) ∧
          ∫ x, smoothDiag U (κPW L) x ∂ν(s) = hilbertTrace (compress L (∑ j, C j L))) ∧
        (∀ L : ℝ, Integrable (fun x ↦ (intervalSobolevDensity 0 0 s (ℓ x) : ℂ) *
            smoothDiag U (κPW L) x) μJ ∧
          ∫ x, (intervalSobolevDensity 0 0 s (ℓ x) : ℂ) * smoothDiag U (κPW L) x ∂μJ =
            ∫ x, smoothDiag U (κPW L) x ∂ν(s)) ∧
        Tendsto (fun L : ℝ ↦ (∫ x, smoothDiag U (κPW L) x ∂ν(s)) - sharp L) atTop (𝓝 0)) ∧
      ∃ (a : ι → archTest) (b : ι → finiteTest),
        (∀ (j : ι) (w : InfinitePlace F) (u : w.Completionˣ),
          (a j w).val u = (φ j).val (archClass(w) u)) ∧
        (∀ (j : ι) (v : S) (u : (v.val.adicCompletion F)ˣ),
          (b j v).val u = (φ j).val (finiteClass(v.val) u)) ∧
        ∀ U : ℕ → Set J, IsDPrimeSequence μJ U → (∀ n, MeasurableSet (U n)) →
          ∀ κPW : ℝ → J × J → ℂ,
            (∀ L, κPW L =ᵐ[(ν(s) : Measure J).prod ν(s)] kPW L) →
          Tendsto (fun L : ℝ ↦ (∫ x, (intervalSobolevDensity 0 0 s (ℓ x) : ℂ) *
              smoothDiag U (κPW L) x ∂μJ) / (volume₁ : ℂ) -
            (∑ j, (φ j).val 1) * (Real.log (L * Real.sqrt L) : ℂ)) atTop
            (𝓝 (∑ j, principalValues(a j, b j))) := by
  classical
  intro ε path N compress smoothDiag regular sharp
  obtain ⟨σ, γ, κ, C, hLaw, hRep, hOp, -, hLim, -, -⟩ :=
    exists_sLocalTrace_sqrtPath_multiType_compressedTrace_sub_sharpMass_tendsto_zero_and_polar
      φ hPic hRam hOutside Φ f hLift hShared χ hχ hΦ τ hτ D hD hSharp hs
  have hPW (L : ℝ) : ∃ k : Lp ℂ 2 ((ν(s) : Measure J).prod ν(s)),
      (integralKernelOperator ν(s) k).val = (compress L (∑ j, C j L)).val := by
    obtain ⟨k, hk⟩ := (bijective_integralKernelOperator ν(s)).surjective
      ⟨(compress L (∑ j, C j L)).val,
        mem_hilbertSchmidtOperators_of_isNuclearOperator (compress L (∑ j, C j L)).property⟩
    exact ⟨k, congrArg Subtype.val hk⟩
  choose kPW hkPW using hPW
  have hLiftGlobal (j : ι) (x : I) : HasSum (fun ξ : H ↦ (f j).val (ξ.val * x))
      ((φ j).val (QuotientGroup.mk (sIdeleInsertion F S x))) := by
    rw [← hShared j x]
    exact hLift j x
  have hPWData (U : ℕ → Set J) (hU : IsDPrimeSequence μJ U) (hBorel : ∀ n, MeasurableSet (U n))
      (κPW : ℝ → J × J → ℂ) (hκPW : ∀ L, κPW L =ᵐ[(ν(s) : Measure J).prod ν(s)] kPW L) :
      (∀ L : ℝ, regular U (κPW L) ∧ Integrable (smoothDiag U (κPW L)) ν(s) ∧
        ∫ x, smoothDiag U (κPW L) x ∂ν(s) = hilbertTrace (compress L (∑ j, C j L))) ∧
      (∀ L : ℝ, Integrable (fun x ↦ (intervalSobolevDensity 0 0 s (ℓ x) : ℂ) *
          smoothDiag U (κPW L) x) μJ ∧
        ∫ x, (intervalSobolevDensity 0 0 s (ℓ x) : ℂ) * smoothDiag U (κPW L) x ∂μJ =
          ∫ x, smoothDiag U (κPW L) x ∂ν(s)) ∧
      Tendsto (fun L : ℝ ↦ (∫ x, smoothDiag U (κPW L) x ∂ν(s)) - sharp L) atTop (𝓝 0) := by
    have hD' (L : ℝ) := integral_dSequenceKernelSmoothening_diagonal_intervalSobolev
      (compress L (∑ j, C j L)) (kPW L) (hkPW L) (κPW L) (hκPW L) hU hBorel
    refine ⟨hD', fun L ↦ ⟨(integrable_intervalSobolevMeasure_iff_haar _).mp (hD' L).2.1,
      (integral_intervalSobolevMeasure_eq_haar _).symm⟩, ?_⟩
    refine hLim.congr' (Eventually.of_forall fun L ↦ ?_)
    exact congrArg (· - sharp L) (hD' L).2.2.symm
  refine ⟨σ, γ, κ, C, kPW, hLaw, hRep, hOp, hkPW, hPWData, ?_⟩
  obtain ⟨a, b, ha, hb, -⟩ := sLocalTrace_asymptotic_sqrtPath_of_sharp_comparison_multiType φ hPic
    hRam hOutside f hLiftGlobal (fun L ↦ hilbertTrace (compress L (∑ j, C j L))) hLim
  refine ⟨a, b, ha, hb, fun U hU hBorel κPW hκPW ↦ ?_⟩
  obtain ⟨-, hHaar, hLim'⟩ := hPWData U hU hBorel κPW hκPW
  obtain ⟨a', b', ha', hb', hasym⟩ := sLocalTrace_asymptotic_sqrtPath_of_sharp_comparison_multiType
    φ hPic hRam hOutside f hLiftGlobal
    (fun L ↦ ∫ x, (intervalSobolevDensity 0 0 s (ℓ x) : ℂ) * smoothDiag U (κPW L) x ∂μJ)
    (hLim'.congr fun L ↦ by rw [(hHaar L).2])
  have hab : a' = a ∧ b' = b := by
    constructor
    · funext j w
      apply Subtype.ext
      funext u
      exact (ha' j w u).trans (ha j w u).symm
    · funext j v
      apply Subtype.ext
      funext u
      exact (hb' j v u).trans (hb j v u).symm
  rw [hab.1, hab.2] at hasym
  exact hasym

end RiemannMasullo
