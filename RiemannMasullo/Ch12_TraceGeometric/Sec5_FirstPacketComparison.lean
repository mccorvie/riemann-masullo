module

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

set_option maxHeartbeats 600000 in
/-- Paper: (11.3.2.1), p. 495, in the range of p. 520. For a homogeneous test
vanishing at norm one with nonzero quotient trace, every sufficiently large
saturated base admits a normalized lift with nonzero first angular sample on
each prescribed positive finite domain, uniformly in the smoothening sequence.
Reconstruction: the lift is chosen after the base and the angular domain. -/
theorem exists_nonzero_smoothenedFirstPacket_of_trace {α s : ℝ} (hα : 0 < α) (hs : 3 ≤ s)
    (φ : BruhatCompactSupport C𝔽) (ω : PontryaginDual C₁)
    (hφ : ∀ (g : C𝔽) (u : C₁), φ.val (g * u.val) = (ω u : ℂ)⁻¹ * φ.val g)
    (hvan : ∀ u : C₁, φ.val u.val = 0)
    (T : nuclearEndomorphisms (spectralSobolevQuotient F (1 / 2) (hStrip(hα.le)) hs₀(hs)))
    (hT : T.val = spectralConvolution (F := F) (1 / 2) (hStrip(hα.le)) hs₀(hs) φ)
    (hne : hilbertTrace T ≠ 0) :
    ∃ B : Finset V, ∀ S : Finset V, B ⊆ S →
      (∀ v ∈ S, ∀ w : V, w.under (𝓞 ℚ) = v.under (𝓞 ℚ) → w ∈ S) →
      ∀ E : Set N𝔽, ν E ≠ 0 → ν E ≠ ∞ →
        ∃ b : I𝔽 → ℝ, IsIndentation H𝔽 Measure.count b ∧
          (∀ t y, b (y * τ t) = b y) ∧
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
  refine ⟨b, hb, hi, fun U hU hUm ↦ ?_⟩
  let σ : ℝ≥0ˣ →ₜ* I𝔽 := ⟨τ, canonicalIdeleNormSection_continuous F⟩
  have hw (t : ℝ≥0ˣ) (x y : I𝔽) : diagonalIndentationWeight H𝔽 Measure.count b
      (x * σ t, y * σ t) = diagonalIndentationWeight H𝔽 Measure.count b (x, y) := by
    apply integral_congr_ae
    exact .of_forall fun h ↦ by
      change b ((h : I𝔽)⁻¹ * (x * τ t)) * b ((h : I𝔽)⁻¹ * (y * τ t)) = _
      rw [← mul_assoc, ← mul_assoc, hi, hi]
  have hhom (u : C₁) (y : C𝔽) : φ.val (u.val * y) = ((ω⁻¹) u : ℂ) * φ.val y := by
    rw [show (ω⁻¹ u : ℂ) = (ω u : ℂ)⁻¹ from Circle.coe_inv _, mul_comm u.val y, hφ]
  have hK := stripTestAction_spectralProjection_has_projectiveKernel (F := F) (1 / 2) hα.le hs₀(hs) φ
  have he := orbitalShell_smoothenedStrip_eq_coefficient_mul_trace σ
    (canonicalIdeleNormSection_rightInverse F) S 0 b hw E ω⁻¹ hα hs φ hhom hvan hK U hU hUm
  let Q := (⟨_, spectralStripConvolution_nuclear_of_projectiveKernel hα.le hs₁(hs) φ hK⟩ :
    nuclearEndomorphisms (spectralSobolevQuotient F (1 / 2) (hStrip(hα.le)) hs₀(hs)))
  have heq : Q = T := Subtype.ext hT.symm
  let : CompactSpace C₁ := (ideleClassGroup_finiteness F).2.1
  let : (normOneIdeleClassTamagawaMeasure F).IsHaarMeasure :=
    (multiplicativeTamagawaMeasures_existsUnique F).exists.choose_spec.2.2.2.1
  unfold smoothenedFirstPacketSample
  rw [smoothenedHalfTwistGeometricKernel_eq _ _ _ _ hK]
  apply he.trans_ne
  exact mul_ne_zero hcoeff (div_ne_zero (neg_ne_zero.mpr (show hilbertTrace Q ≠ 0 from heq.symm ▸ hne))
    (Complex.ofReal_ne_zero.mpr measureReal_univ_pos.ne'))

end RiemannMasullo
