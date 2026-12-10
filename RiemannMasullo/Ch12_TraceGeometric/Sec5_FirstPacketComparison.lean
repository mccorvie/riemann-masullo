module

public import RiemannMasullo.Ch12_TraceGeometric.Sec5_AngularBandTrace
public import RiemannMasullo.Ch12_TraceGeometric.Sec5_FirstPacketAngular
public import RiemannMasullo.Ch12_TraceGeometric.Sec5_SkewDiagonalTraceLoss
import RiemannMasullo.Ch10_TraceSpectral.Sec4b_ProjectedKernels

/-! # The angular sample and the arithmetic side at a fixed admissible base -/

public noncomputable section

open Filter Function IsDedekindDomain MeasureTheory NumberField Set
open scoped ENNReal NNReal NumberField.AdeleRing Topology

namespace RiemannMasullo

set_option quotPrecheck false

attribute [local instance] instIdeleMeasurableSpaceSec1a instIdeleClassMeasurableSpaceSec1
  instIdeleClassBorelSpaceSec1 instIdeleClassT2Sec1 instIdeleClassLocallyCompactSec1
  instIdeleClassSecondCountableSec1 instIdeleClassHaarMeasureSec1 instSpectralQuotientPolynormableSec3

variable {F : Type*} [Field F] [NumberField F]
local notation "V" => HeightOneSpectrum (𝓞 F)
local notation "I𝔽" => IdeleGroup (𝓞 F) F
local notation "H𝔽" => IdeleGroup.principalSubgroup (𝓞 F) F
local notation "C𝔽" => IdeleClassGroup (𝓞 F) F
local notation "C₁" => (ideleClassNorm F).ker
local notation "N𝔽" => (ideleNorm F).ker
local notation "π𝔽" => QuotientGroup.mk' H𝔽
local notation "prin" => IdeleGroup.unitEmbedding (𝓞 F) F
local notation "τ" => canonicalIdeleNormSection F
local notation "ν" => normOneIdeleTamagawaMeasure F
local notation "μ𝔽" => ideleClassTamagawaMeasure F
local notation "hStrip(" hα ")" => (neg_nonpos.mpr hα |>.trans hα)
local notation "hs₁(" hs ")" => (lt_of_lt_of_le (by norm_num : (1 : ℝ) < 3) hs)
local notation "hs₀(" hs ")" => (zero_le_one.trans (hs₁(hs)).le)
local notation "normR(" g ")" => ((↑(ideleClassNorm F g).val : ℝ))

/-- Paper: (11.3.2.1), p. 495. Sample the first prime difference at the
canonical norm section and all its angular translates, using a normalized
lift of the smoothened quotient kernel at twist one half.
Deviation: this uses (12.2.2.2), p. 508, in place of (11.3.2.2). -/
def smoothenedFirstPacketSample {α s : ℝ} (hα : 0 ≤ α) (hs : 1 < s)
    (φ : BruhatCompactSupport C𝔽) (U : ℕ → Set C𝔽) (S : Finset V) (b : I𝔽 → ℝ)
    (E : Set N𝔽) : ℂ :=
  ∑' ξ : Fˣ, ∫ t, ∫ g in E, divisorialKernelDifference S 0
    (diagonalIndentationLift H𝔽 Measure.count b (smoothenedHalfTwistGeometricKernel hα hs φ U))
    (τ t, prin ξ * g.val * τ t) ∂ν ∂positiveRealHaar

/-- Expand the sample into the angular orbit and principal sum. -/
theorem smoothenedFirstPacketSample_def {α s : ℝ} (hα : 0 ≤ α) (hs : 1 < s)
    (φ : BruhatCompactSupport C𝔽) (U : ℕ → Set C𝔽) (S : Finset V) (b : I𝔽 → ℝ)
    (E : Set N𝔽) : smoothenedFirstPacketSample hα hs φ U S b E =
      ∑' ξ : Fˣ, ∫ t, ∫ g in E, divisorialKernelDifference S 0
        (diagonalIndentationLift H𝔽 Measure.count b (smoothenedHalfTwistGeometricKernel hα hs φ U))
        (τ t, prin ξ * g.val * τ t) ∂ν ∂positiveRealHaar := by
  unfold smoothenedFirstPacketSample
  rfl

/-- Paper: (11.3.2.1), p. 495. For a test homogeneous under the compact
norm-one group, the sample factors into the Fourier coefficient of the lift
and the nuclear quotient trace, with the sign and Tamagawa normalization of p. 520. -/
theorem smoothenedFirstPacketSample_eq_coefficient_trace (S : Finset V) (b : I𝔽 → ℝ)
    (hi : ∀ t y, b (y * τ t) = b y) (E : Set N𝔽) (ω : PontryaginDual C₁)
    {α s : ℝ} (hα : 0 < α) (hs : 3 ≤ s) (φ : BruhatCompactSupport C𝔽)
    (hhom : ∀ (u : C₁) y, φ.val (u.val * y) = (ω u : ℂ) * φ.val y)
    (hvan : ∀ u : C₁, φ.val u.val = 0)
    (U : ℕ → Set C𝔽) (hU : IsDPrimeSequence μ𝔽 U) (hUm : ∀ n, MeasurableSet (U n)) :
    smoothenedFirstPacketSample hα.le hs₁(hs) φ U S b E = orbitalShellAngularCoefficient S 0 b E ω *
      (-spectralStripTestTrace (1 / 2) hα.le hs₀(hs) φ / ((normOneIdeleClassTamagawaMeasure F).real univ : ℂ)) := by
  let σ : ℝ≥0ˣ →ₜ* I𝔽 := ⟨τ, canonicalIdeleNormSection_continuous F⟩
  have hw (t : ℝ≥0ˣ) (x y : I𝔽) : diagonalIndentationWeight H𝔽 Measure.count b
      (x * σ t, y * σ t) = diagonalIndentationWeight H𝔽 Measure.count b (x, y) := by
    apply integral_congr_ae
    exact .of_forall fun h ↦ by
      change b ((h : I𝔽)⁻¹ * (x * τ t)) * b ((h : I𝔽)⁻¹ * (y * τ t)) = _
      rw [← mul_assoc, ← mul_assoc, hi, hi]
  have hK := stripTestAction_spectralProjection_has_projectiveKernel (F := F) (1 / 2) hα.le hs₀(hs) φ
  have he := orbitalShell_smoothenedStrip_eq_coefficient_mul_trace σ
    (canonicalIdeleNormSection_rightInverse F) S 0 b hw E ω hα hs φ hhom hvan hK U hU hUm
  let Q := (⟨_, spectralStripConvolution_nuclear_of_projectiveKernel hα.le hs₁(hs) φ hK⟩ :
    nuclearEndomorphisms (spectralSobolevQuotient F (1 / 2) (hStrip(hα.le)) hs₀(hs)))
  unfold smoothenedFirstPacketSample
  rw [smoothenedHalfTwistGeometricKernel_eq _ _ _ _ hK,
    spectralStripTestTrace_eq_hilbertTrace (1 / 2) hα.le hs₀(hs) φ Q rfl]
  exact he

set_option maxHeartbeats 600000 in
/-- Paper: (11.3.2.1), p. 495, in the range of p. 520. For a homogeneous test
vanishing at norm one with nonzero quotient trace, every sufficiently large
saturated base admits a normalized lift with nonzero first angular sample on
each prescribed positive finite domain, uniformly in the smoothening sequence.
Reconstruction: the lift is chosen after the base and the angular domain. -/
theorem exists_nonzero_smoothenedFirstPacket_of_trace (ω : PontryaginDual C₁) :
    ∃ B : Finset V, ∀ S : Finset V, B ⊆ S →
      (∀ v ∈ S, ∀ w : V, w.under (𝓞 ℚ) = v.under (𝓞 ℚ) → w ∈ S) →
      ∀ E : Set N𝔽, ν E ≠ 0 → ν E ≠ ∞ →
        ∃ b : I𝔽 → ℝ, IsIndentation H𝔽 Measure.count b ∧
          (∀ t y, b (y * τ t) = b y) ∧
          ∀ {α s : ℝ} (hα : 0 < α) (hs : 3 ≤ s) (φ : BruhatCompactSupport C𝔽),
            (∀ (g : C𝔽) (u : C₁), φ.val (g * u.val) = (ω u : ℂ)⁻¹ * φ.val g) →
            (∀ u : C₁, φ.val u.val = 0) →
            ∀ T : nuclearEndomorphisms (spectralSobolevQuotient F (1 / 2) (hStrip(hα.le)) hs₀(hs)),
              T.val = spectralConvolution (F := F) (1 / 2) (hStrip(hα.le)) hs₀(hs) φ →
              hilbertTrace T ≠ 0 →
              ∀ U : ℕ → Set C𝔽, IsDPrimeSequence μ𝔽 U → (∀ n, MeasurableSet (U n)) →
                smoothenedFirstPacketSample hα.le hs₁(hs) φ U S b E ≠ 0 := by
  classical
  obtain ⟨b₀, hb₀, hi₀⟩ := exists_normSection_invariant_indentation F
  obtain ⟨B, hB⟩ := normSection_invariant_indentation_support_stage hb₀ hi₀
  refine ⟨B, fun S hBS hS E hE₀ hE₁ ↦ ?_⟩
  have hsup : Function.support b₀ ⊆ sLocalDivisorialStratum F S :=
    fun x hx v hv ↦ hB hx v (fun hvB ↦ hv (hBS hvB))
  obtain ⟨b, hb, hi, hcoeff⟩ := exists_indentation_firstPacket_angularCoefficient_ne_zero
    S hS hb₀ hsup hi₀ E hE₀ hE₁ ω⁻¹
  refine ⟨b, hb, hi, fun hα hs φ hφ hvan T hT hne U hU hUm ↦ ?_⟩
  have hhom (u : C₁) (y : C𝔽) : φ.val (u.val * y) = ((ω⁻¹) u : ℂ) * φ.val y := by
    rw [show (ω⁻¹ u : ℂ) = (ω u : ℂ)⁻¹ from Circle.coe_inv _, mul_comm u.val y, hφ]
  let : CompactSpace C₁ := (ideleClassGroup_finiteness F).2.1
  let : (normOneIdeleClassTamagawaMeasure F).IsHaarMeasure :=
    (multiplicativeTamagawaMeasures_existsUnique F).exists.choose_spec.2.2.2.1
  rw [smoothenedFirstPacketSample_eq_coefficient_trace S b hi E ω⁻¹ hα hs φ hhom hvan U hU hUm,
    spectralStripTestTrace_eq_hilbertTrace (1 / 2) hα.le hs₀(hs) φ T hT]
  exact mul_ne_zero hcoeff (div_ne_zero (neg_ne_zero.mpr hne)
    (Complex.ofReal_ne_zero.mpr measureReal_univ_pos.ne'))

local notation "packet(" S ")" => (finite_nuclearityPlacesAbove (F := F) (primaryDivisorialPrime S 0)).toFinset
local notation "eulerTerm(" χ "," φ "," P "," z ")" =>
  ((orbitalEulerMultiplicity χ P (z).val : ℂ) * nuclearityTestMellin χ φ ((z).val - 1 / 2))

/-- The arithmetic series for the first packet of any saturated admissible
base sums to zero for a test supported at norms in (1,2). -/
theorem firstPacket_euler_hasSum_zero (φ : BruhatCompactSupport C𝔽)
    (hband : ∀ g ∈ tsupport φ.val, normR(g) ∈ Ioo (1 : ℝ) 2)
    (χ : PontryaginDual C𝔽) (S : Finset V) (hb : IsGeometricTraceBase φ (ideleClassNormTwist χ 0) S)
    (hS : ∀ v ∈ S, ∀ w : V, w.under (𝓞 ℚ) = v.under (𝓞 ℚ) → w ∈ S) :
    HasSum (fun z : {z : ℂ // reciprocalPartialHeckeEulerProduct χ packet(S) z = 0} ↦
      eulerTerm(χ, φ, packet(S), z)) 0 := by
  classical
  have hex (v : V) : ∃ π : (v.adicCompletion F)ˣ, Valued.v.IsUniformizer (π : v.adicCompletion F) := by
    let val : Valuation (v.adicCompletion F) (WithZero (Multiplicative ℤ)) := Valued.v
    obtain ⟨π, hπ⟩ : ∃ π : v.adicCompletionIntegers F, val.IsUniformizer (π : v.adicCompletion F) :=
      val.exists_isUniformizer_of_isCyclic_of_nontrivial
    exact ⟨Units.mk0 π.val hπ.ne_zero, hπ⟩
  choose π hπ using hex
  have hout (v : V) (hv : v ∈ packet(S)) : v ∉ S := by
    have hu : v ∈ ⋃ k, (primaryDivisorialPlaces F S k : Set V) := by
      apply mem_iUnion.mpr
      refine ⟨0 + 1, ?_⟩
      rw [primaryDivisorialPlaces_succ]
      exact Finset.mem_union_right _ hv
    rwa [iUnion_primaryDivisorialPlaces S hS] at hu
  convert orbitalEulerSum_eq_poisson χ φ (primaryDivisorialPrime S 0)
    (fun v hv ↦ hb.character v (hout v hv)) π (fun v _ ↦ hπ v) using 1
  symm
  apply Finset.sum_eq_zero
  intro v _
  have hz (n : ℤ) := orbitalPlacePoissonTerm_eq_zero χ φ v (π v) (hπ v)
    (fun g hg ↦ ⟨(hband g hg).1, (hband g hg).2.trans_le
      (by exact_mod_cast Nat.succ_le_of_lt (HeightOneSpectrum.one_lt_absNorm v))⟩) n
  simp [hz]

/-- Every precompact angular domain with nonempty interior has positive finite
norm-one Tamagawa measure. In particular this applies to the fundamental domain
of Proposition A.2.3.10(1), p. 552. -/
theorem normOneAngularDomain_measure {E : Set N𝔽} (hE : IsCompact (closure E))
    (hi : (interior E).Nonempty) : ν E ≠ 0 ∧ ν E ≠ ∞ := by
  let : BorelSpace N𝔽 := ⟨by rw [borel_comap]; rfl⟩
  let : (normOneIdeleTamagawaMeasure F).IsHaarMeasure :=
    (normOneIdeleTamagawaMeasure_existsUnique F).exists.choose_spec.1
  exact ⟨(Measure.measure_pos_of_nonempty_interior ν hi).ne',
    ((measure_mono subset_closure).trans_lt hE.measure_lt_top).ne⟩

set_option maxHeartbeats 800000 in
/-- Paper: (11.3.2.1), p. 495, tested in the support regime of p. 520.
For every open norm band in (1,2), a single homogeneous test
and its character have the following property above every prescribed base.
The first off-base Euler series sums to zero, while a normalized dilation-invariant
lift has nonzero geometric sample on the prescribed angular domain, including the
domain of Proposition A.2.3.10(1). The test, base and lift work for every wide strip and every measurable D′-sequence.
Deviation: the sampled kernel is the normalized lift (12.2.2.2) of the smoothened
quotient kernel. The normalized lift may depend on the fixed base and the domain. -/
theorem exists_bandTest_firstPacket_geometric_ne_arithmetic {a b : ℝ} (ha : 1 ≤ a)
    (hab : a < b) (hb : b ≤ 2) :
    ∃ (φ : BruhatCompactSupport C𝔽) (χ : PontryaginDual C𝔽),
      (∀ g ∈ tsupport φ.val, normR(g) ∈ Ioo a b) ∧
      (∀ (g : C𝔽) (u : C₁), φ.val (g * u.val) = (χ u.val : ℂ)⁻¹ * φ.val g) ∧
      (∀ (v : V) (x : (v.adicCompletion F)ˣ), φ.val (IdeleClassGroup.ofAdicCompletion (𝓞 F) F v x) = 0) ∧
      ∀ S₀ : Finset V, ∃ S : Finset V, S₀ ⊆ S ∧ IsGeometricTraceBase φ (ideleClassNormTwist χ 0) S ∧
        (∀ v ∈ S, ∀ w : V, w.under (𝓞 ℚ) = v.under (𝓞 ℚ) → w ∈ S) ∧
        HasSum (fun z : {z : ℂ // reciprocalPartialHeckeEulerProduct χ packet(S) z = 0} ↦
          eulerTerm(χ, φ, packet(S), z)) 0 ∧
        ∀ E : Set N𝔽, ν E ≠ 0 → ν E ≠ ∞ →
          ∃ l : I𝔽 → ℝ, IsIndentation H𝔽 Measure.count l ∧
            (∀ t y, l (y * τ t) = l y) ∧
            ∀ {α s : ℝ} (hα : 1 / 2 ≤ α) (hs : 3 ≤ s) (U : ℕ → Set C𝔽), IsDPrimeSequence μ𝔽 U → (∀ n, MeasurableSet (U n)) →
              smoothenedFirstPacketSample (one_half_pos.trans_le hα).le hs₁(hs) φ U S l E ≠ 0 := by
  classical
  obtain ⟨φ, ω, d, hband, hfin, hhom, hpos, htrace⟩ :=
    exists_homogeneousTest_positive_allWideStripTraces (F := F) ha hab hb
  obtain ⟨κ, hκ⟩ := exists_spectralBasepointChoice F
  let χ := κ ω
  have hχω (u : C₁) : χ u.val = ω u := DFunLike.congr_fun (hκ ω) u
  have hone (u : C₁) : φ.val u.val = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hu
    have hh := (hband u.val hu).1
    rw [u.property] at hh
    exact (not_lt_of_ge ha) hh
  obtain ⟨B, hB⟩ := exists_nonzero_smoothenedFirstPacket_of_trace (F := F) ω
  obtain ⟨A, hA⟩ := eventually_isGeometricTraceBase φ (ideleClassNormTwist χ 0)
  refine ⟨φ, χ, hband, (fun g u ↦ by rw [hχω, hhom]), hfin, fun S₀ ↦ ?_⟩
  obtain ⟨S, hS, hsat⟩ := exists_saturated_finitePlace_superset (S₀ ∪ A ∪ B)
  have hbase := hA S ((Finset.subset_union_right.trans Finset.subset_union_left).trans hS)
  refine ⟨S, (Finset.subset_union_left.trans Finset.subset_union_left).trans hS, hbase, hsat, ?_, ?_⟩
  · exact firstPacket_euler_hasSum_zero φ (fun g hg ↦ ⟨ha.trans_lt (hband g hg).1,
      (hband g hg).2.trans_le hb⟩) χ S hbase hsat
  · intro E hE₀ hE₁
    obtain ⟨l, hl, hi, hsample⟩ := hB S (Finset.subset_union_right.trans hS) hsat E hE₀ hE₁
    refine ⟨l, hl, hi, ?_⟩
    intro α s hα hs U hU hUm
    let hp := (one_half_pos.trans_le hα).le
    let T := (⟨_, spectralStripConvolution_nuclear_of_summable_clusterTraceNorms (F := F) (1 / 2) hp
      hs₀(hs) φ⟩ : nuclearEndomorphisms (spectralSobolevQuotient F (1 / 2) (hStrip(hp)) hs₀(hs)))
    apply hsample (one_half_pos.trans_le hα) hs φ hhom hone T rfl _ U hU hUm
    rw [← spectralStripTestTrace_eq_hilbertTrace (1 / 2) hp hs₀(hs) φ T rfl, htrace hα hs₁(hs)]
    intro h
    simp [h] at hpos

end RiemannMasullo
