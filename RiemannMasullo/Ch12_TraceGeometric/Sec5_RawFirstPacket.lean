module

public import RiemannMasullo.Ch12_TraceGeometric.Sec5_FirstPacketComparison
public import RiemannMasullo.Ch12_TraceGeometric.Sec5_WeightedOrbitalShells
import RiemannMasullo.Ch12_TraceGeometric.Sec2_QuotientWindows
import RiemannMasullo.Ch12_TraceGeometric.Sec1a_ArithmeticDPrime
import RiemannMasullo.Ch10_TraceSpectral.Sec4b_ProjectedKernels

/-! # The angular first packet of the raw kernel, cut before smoothening -/

public noncomputable section

open Filter Function IsDedekindDomain MeasureTheory NumberField Set Topology
open scoped ENNReal NNReal NumberField.AdeleRing Pointwise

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
local notation "μ" => multiplicativeTamagawaMeasure F
local notation "μ𝔽" => ideleClassTamagawaMeasure F
local notation "hs₁(" hs ")" => (lt_of_lt_of_le (by norm_num : (1 : ℝ) < 3) hs)
local notation "normR(" g ")" => ((↑(ideleClassNorm F g).val : ℝ))
local notation "packet(" S ")" => (finite_nuclearityPlacesAbove (F := F) (primaryDivisorialPrime S 0)).toFinset
local notation "eulerTerm(" χ "," φ "," P "," z ")" =>
  ((orbitalEulerMultiplicity χ P (z).val : ℂ) * nuclearityTestMellin χ φ ((z).val - 1 / 2))

local instance instRawFirstPacketIdeleBorel : BorelSpace I𝔽 := ⟨rfl⟩
local instance instRawFirstPacketIdeleT2 : T2Space I𝔽 := (ideleGroup_topology F).1
local instance instRawFirstPacketIdeleLocallyCompact : LocallyCompactSpace I𝔽 := (ideleGroup_topology F).2.1
local instance instRawFirstPacketIdeleSecondCountable : SecondCountableTopology I𝔽 := idele_secondCountable F
local instance instRawFirstPacketIdeleHaar : (multiplicativeTamagawaMeasure F).IsHaarMeasure :=
  (multiplicativeTamagawaMeasures_existsUnique F).exists.choose_spec.1

/-- Paper: (11.3.1.4)–(11.3.2.1), pp. 494–495. Form the normalized lift of the raw
geometric kernel, cut the first shell, smoothen upstairs and then take the orbital sample.
Deviation: the lift is (12.2.2.2), p. 508, in place of (11.3.2.2). -/
def rawFirstPacketSample {α s : ℝ} (hα : 0 ≤ α) (hs : 1 < s)
    (φ : BruhatCompactSupport C𝔽) (U : ℕ → Set I𝔽) (S : Finset V) (b : I𝔽 → ℝ)
    (E : Set N𝔽) : ℂ :=
  let k := globalStripGeometricKernel (F := F) (1 / 2) hα hs φ
    (stripTestAction_spectralProjection_has_projectiveKernel (1 / 2) hα (zero_le_one.trans hs.le) φ)
  let Δ := divisorialKernelDifference S 0 (diagonalIndentationLift H𝔽 Measure.count b k)
  ∑' ξ : Fˣ, ∫ t, ∫ g in E, dSequenceKernelSmoothening μ U Δ
    (τ t, prin ξ * g.val * τ t) ∂ν ∂positiveRealHaar

/-- The arithmetic class-number-one chart supplies actual precompact open
differentiation windows upstairs with open D′-images in the global idele class group. -/
theorem exists_idelic_open_injective_windows (S : Finset V)
    (hPic : Subsingleton (CommRing.Pic ((S : Set V).integer F))) :
    ∃ U : ℕ → Set I𝔽, IsDPrimeSequence μ U ∧ IsDPrimeSequence μ𝔽 (fun n ↦ π𝔽 '' U n) ∧
      ∀ n, IsOpen (U n) ∧ IsCompact (closure (U n)) ∧ InjOn π𝔽 (U n) := by
  obtain ⟨_, V', _, _, _, _, hV, _, hO, _, _⟩ :=
    exists_synchronized_arithmetic_DPrimeSequence (F := F) (S := S) hPic
  have hH := (ideleGroup_quotient.{_, 0} F).2.1
  let : DiscreteTopology H𝔽 :=
    isDiscrete_iff_discreteTopology.mp (ideleGroup_quotient.{_, 0} F).2.2.1
  obtain ⟨_, U, hU, hQ, hW⟩ := hV.exists_precompact_open_lift H𝔽 hH
    (ideleClassTamagawaMeasure_isWeil F) (fun n ↦ (hO n).1)
  exact ⟨U, hU, hQ, fun n ↦ ⟨(hW n).1, (hW n).2.1,
    (hW n).2.2.1.mono (subset_mul_left _ (by simpa using (hU.1.1 n).1))⟩⟩

set_option maxHeartbeats 800000 in
/-- Paper: (11.3.1.4)–(11.3.2.1), pp. 494–495. For a homogeneous test vanishing
near the identity, the angular sample of the first raw partial kernel equals
the sample of the normalized lift of its smoothened quotient kernel. -/
theorem rawFirstPacketSample_eq_smoothened {U : ℕ → Set I𝔽} (hU : IsDPrimeSequence μ U)
    (hQ : IsDPrimeSequence μ𝔽 (fun n ↦ π𝔽 '' U n))
    (hW : ∀ n, IsOpen (U n) ∧ IsCompact (closure (U n)) ∧ InjOn π𝔽 (U n))
    {α s : ℝ} (hα : 0 ≤ α) (hs : 1 < s) (φ : BruhatCompactSupport C𝔽)
    (hφ : (1 : C𝔽) ∉ tsupport φ.val) (ω : PontryaginDual C₁)
    (hφω : ∀ (u : C₁) y, φ.val (u.val * y) = (ω u : ℂ) * φ.val y)
    (S : Finset V) (b : I𝔽 → ℝ) (hb : IsIndentation H𝔽 Measure.count b) (E : Set N𝔽) :
    rawFirstPacketSample hα hs φ U S b E =
      smoothenedFirstPacketSample hα hs φ (fun n ↦ π𝔽 '' U n) S b E := by
  let σ : ℝ≥0ˣ →ₜ* I𝔽 := ⟨τ, canonicalIdeleNormSection_continuous F⟩
  have hK := stripTestAction_spectralProjection_has_projectiveKernel (F := F) (1 / 2)
    hα (zero_le_one.trans hs.le) φ
  unfold rawFirstPacketSample
  rw [smoothenedFirstPacketSample_def, smoothenedHalfTwistGeometricKernel_eq _ _ _ _ hK]
  exact orbitalSample_smoothened_partialStripKernel_of_homogeneous (ideleClassTamagawaMeasure_isWeil F)
    hU hQ hW (1 / 2) one_half_pos hα hs φ hφ ω hφω hK σ
    (canonicalIdeleNormSection_rightInverse F) S 0 b hb E

set_option maxHeartbeats 800000 in
/-- Paper: (11.3.2.1), p. 495, in the support regime of p. 520. One homogeneous
test in the prescribed band has zero arithmetic first-packet sum, while some
normalized lift gives a nonzero first-packet sample after cutting the raw kernel
and smoothening it upstairs. Open D′-windows and an admissible base are supplied.
The same lift works throughout the wide-strip range and for every such window.
Deviation: this tests the replacement of the printed lift by an arbitrary
normalized lift as in (12.2.2.2), with the base fixed before the lift. -/
theorem exists_bandTest_rawFirstPacket_geometric_ne_arithmetic {a b : ℝ} (ha : 1 ≤ a)
    (hab : a < b) (hb : b ≤ 2) :
    ∃ (φ : BruhatCompactSupport C𝔽) (χ : PontryaginDual C𝔽),
      (∀ g ∈ tsupport φ.val, normR(g) ∈ Ioo a b) ∧
      (∀ (g : C𝔽) (u : C₁), φ.val (g * u.val) = (χ u.val : ℂ)⁻¹ * φ.val g) ∧
      (∀ (v : V) (x : (v.adicCompletion F)ˣ), φ.val (IdeleClassGroup.ofAdicCompletion (𝓞 F) F v x) = 0) ∧
      ∀ S₀ : Finset V, ∃ S : Finset V, S₀ ⊆ S ∧ IsGeometricTraceBase φ (ideleClassNormTwist χ 0) S ∧
        (∀ v ∈ S, ∀ w : V, w.under (𝓞 ℚ) = v.under (𝓞 ℚ) → w ∈ S) ∧
        HasSum (fun z : {z : ℂ // reciprocalPartialHeckeEulerProduct χ packet(S) z = 0} ↦
          eulerTerm(χ, φ, packet(S), z)) 0 ∧
        (∃ U : ℕ → Set I𝔽, IsDPrimeSequence μ U ∧ IsDPrimeSequence μ𝔽 (fun n ↦ π𝔽 '' U n) ∧
          ∀ n, IsOpen (U n) ∧ IsCompact (closure (U n)) ∧ InjOn π𝔽 (U n)) ∧
        ∀ E : Set N𝔽, ν E ≠ 0 → ν E ≠ ∞ →
          ∃ l : I𝔽 → ℝ, IsIndentation H𝔽 Measure.count l ∧
            (∀ t y, l (y * τ t) = l y) ∧
            ∀ {α s : ℝ} (hα : 1 / 2 ≤ α) (hs : 3 ≤ s) (U : ℕ → Set I𝔽),
              IsDPrimeSequence μ U → IsDPrimeSequence μ𝔽 (fun n ↦ π𝔽 '' U n) →
              (∀ n, IsOpen (U n) ∧ IsCompact (closure (U n)) ∧ InjOn π𝔽 (U n)) →
              rawFirstPacketSample (one_half_pos.trans_le hα).le hs₁(hs) φ U S l E ≠ 0 := by
  obtain ⟨φ, χ, hband, hhom, hfin, h⟩ :=
    exists_bandTest_firstPacket_geometric_ne_arithmetic (F := F) ha hab hb
  have hone : (1 : C𝔽) ∉ tsupport φ.val := by
    intro h₁
    have hh := (hband 1 h₁).1
    rw [map_one] at hh
    exact (not_lt_of_ge ha) hh
  let ω : PontryaginDual C₁ := χ.comp ⟨(ideleClassNorm F).ker.subtype, continuous_subtype_val⟩
  have hang (u : C₁) (y : C𝔽) : φ.val (u.val * y) = (ω⁻¹ u : ℂ) * φ.val y := by
    rw [mul_comm u.val y, hhom]
    rfl
  refine ⟨φ, χ, hband, hhom, hfin, fun S₀ ↦ ?_⟩
  obtain ⟨S, hS, hbase, hsat, heuler, hsample⟩ := h S₀
  refine ⟨S, hS, hbase, hsat, heuler, exists_idelic_open_injective_windows S hbase.pic, ?_⟩
  intro E hE₀ hE₁
  obtain ⟨l, hl, hi, hne⟩ := hsample E hE₀ hE₁
  refine ⟨l, hl, hi, fun {α s} hα hs U hU hQ hW ↦ ?_⟩
  rw [rawFirstPacketSample_eq_smoothened hU hQ hW _ _ φ hone ω⁻¹ hang S l hl E]
  exact hne hα hs _ hQ fun n ↦ (QuotientGroup.isOpenMap_coe (N := H𝔽) _ (hW n).1).measurableSet

end RiemannMasullo
