module

public import RiemannMasullo.Ch12_TraceGeometric.Sec4_IntrinsicPhaseUnregularized
public import RiemannMasullo.Ch12_TraceGeometric.Sec4_CenteredSharpOrbitalRow
import RiemannMasullo.Ch12_TraceGeometric.Sec4_FourEdgeHolderEnvelope
import RiemannMasullo.Ch12_TraceGeometric.Sec4_CenteredLogRampFourier
import RiemannMasullo.Ch12_TraceGeometric.Sec4_OrbitUnfolding
import RiemannMasullo.Ch12_TraceGeometric.Sec4_PrimalPeriodizationPhase
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Tactic.LinearCombination

/-! # The sharp four-edge comparison at a fixed S-local stage -/

public noncomputable section

open Filter Function IsDedekindDomain MeasureTheory NumberField Set
open scoped ENNReal NNReal NumberField.AdeleRing Topology FourierTransform SchwartzMap

namespace RiemannMasullo

set_option quotPrecheck false

variable {F : Type*} [Field F] [NumberField F]
  {S : Finset (HeightOneSpectrum (𝓞 F))}

attribute [local instance] instSAdeleMeasurableSpaceSec1 instSIdeleQuotientMeasurableSpaceSec1
  instSIdeleQuotientT2Sec1 instSIdeleLocallyCompactSec1 instProjectedDiagonalCountableOrbitUnfolding

local notation "Iₛ" => (SAdeleRing F S)ˣ
local notation "Jₛ" => SIdeleQuotient F S
local notation "J₁" => (sIdeleQuotientNorm F S).ker
local notation "Hₛ" => sProjectedDiagonal F S
local notation "η" => sLocalNormOneQuotientMeasure F S
local notation "volS" => (((η) univ).toReal : ℂ)
local notation "expUnit" => fun x : ℝ ↦ Units.mk0 (Real.toNNReal (Real.exp x)) (by positivity)

local instance instFourEdgeComparisonIdeleT2 : T2Space Iₛ := (sIdeleGroup_description F S).2.1
local instance instFourEdgeComparisonNormOneMeasurable : MeasurableSpace J₁ := borel _

local notation "FlatL2" => Lp ℂ 2 (volume : Measure ℝ)
local notation "FlatOp" => FlatL2 →L[ℂ] FlatL2
local notation "F₂" => Lp.fourierTransformₗᵢ ℝ ℂ
local notation "cπ" => (2 * Real.pi : ℝ)
local notation "chart(" χ ")" =>
  quasiCharacterNormTwist (G := Jₛ) (sIdeleQuotientNorm F S)
    (isProperMap_sIdeleQuotientNorm F S).continuous
    ((⟨Circle.coeHom, continuous_subtype_val⟩ : Circle →ₜ* ℂ).comp χ)
local notation "Rho(" χ "," z ")" => sLocalRhoFactor (chart(χ) z)
local notation "Phase(" χ ")" => fun x : ℝ ↦
  Rho(χ,sLocalRadialThetaCriticalParameter x)
local notation "corr(" χ "," h "," t ")" =>
  (∫ x : ℝ, (𝓕 h : 𝓢(ℝ, ℂ)) x * (Phase(χ) x * star (Phase(χ) (x + t / cπ))))
local notation "edge(" a "," b "," t ")" =>
  ((Complex.exp (-((t : ℂ) * Complex.I) * a) - Complex.exp (-((t : ℂ) * Complex.I) * b)) /
    (t : ℂ)^2)
local notation "centered(" a "," b "," R "," t ")" =>
  (edge(a,b,t) * ((R : ℝ → ℂ) t - R 0))
local notation "edgeIntegral(" a "," b "," R ")" =>
  ((↑(2 * Real.pi) : ℂ)⁻¹ * ∫ t : ℝ, centered(a,b,R,t))
local notation "overlap(" a "," b "," c "," d ")" =>
  ((volume : Measure ℝ).real (Icc c d ∩ Ico a b) : ℂ)
local notation "fourMass(" f "," ξ "," a "," b "," c "," d ")" =>
  ((sLocalTraceSharpMass f ξ (Real.exp (d-a)) - sLocalTraceSharpMass f ξ (Real.exp (c-a))) -
    (sLocalTraceSharpMass f ξ (Real.exp (d-b)) - sLocalTraceSharpMass f ξ (Real.exp (c-b))))

private theorem fourEdgeComparison_volume_ne_zero : volS ≠ 0 := by
  let : IsClosed (sProjectedDiagonal F S : Set Iₛ) := isClosed_sProjectedDiagonal
  let : CompactSpace J₁ := isCompact_iff_compactSpace.mp
    ((isProperMap_sIdeleQuotientNorm F S).isCompact_preimage isCompact_singleton)
  let : (η).IsHaarMeasure := (sLocalNormOneQuotientMeasure_normProduct (F := F) (S := S)).1
  let : IsFiniteMeasure η := CompactSpace.isFiniteMeasure
  have h : 0 < (η).real univ := measureReal_univ_pos
  exact Complex.ofReal_ne_zero.mpr h.ne'

private theorem sLocal_phaseCorrelation_eq_twoTate_radian (χ : PontryaginDual Jₛ)
    (h : 𝓢(ℝ, ℂ)) (t : ℝ) :
    corr(χ,h,t) = ∫ x : ℝ, (𝓕 h : 𝓢(ℝ, ℂ)) x *
      (Rho(χ,(1 / 2 : ℂ) + ((-(cπ * x) : ℝ) : ℂ) * Complex.I) *
        Rho(χ⁻¹,(1 / 2 : ℂ) + ((cπ * x + t : ℝ) : ℂ) * Complex.I)) := by
  let k : ℝ := cπ
  have hk : 0 < k := by dsimp [k]; positivity
  let D (ν : ℝ) : ℂ := (∫ y : ℝ, h y * Complex.exp (-(ν : ℂ) * Complex.I * y)) *
    (Rho(χ,(1 / 2 : ℂ) - (ν : ℂ) * Complex.I) *
      Rho(χ⁻¹,(1 / 2 : ℂ) + ((ν + t : ℝ) : ℂ) * Complex.I))
  calc
    corr(χ,h,t) = ((k : ℝ) : ℂ)⁻¹ * ∫ ν : ℝ, D ν :=
      sLocal_phaseCorrelation_eq_angularMellin χ h t
    _ = ∫ x : ℝ, D (k * x) := by
      rw [Measure.integral_comp_mul_left, abs_of_nonneg (inv_nonneg.mpr hk.le),
        Complex.real_smul, Complex.ofReal_inv]
    _ = _ := by
      apply integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      have hF : (𝓕 h : 𝓢(ℝ, ℂ)) x =
          ∫ y : ℝ, h y * Complex.exp (-((k * x : ℝ) : ℂ) * Complex.I * y) := by
        rw [SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul]
        apply integral_congr_ae (ae_of_all _ fun y ↦ ?_)
        rw [smul_eq_mul, mul_comm (h y)]
        congr 2
        dsimp [k]
        push_cast
        ring
      have hL : (1 / 2 : ℂ) - ((k * x : ℝ) : ℂ) * Complex.I =
          (1 / 2 : ℂ) + ((-(cπ * x) : ℝ) : ℂ) * Complex.I := by
        rw [Complex.ofReal_neg, neg_mul, sub_eq_add_neg]
      dsimp only [D]
      rw [← hF, hL]

private theorem sLocal_phaseCorrelation_zero (χ : PontryaginDual Jₛ) (h : 𝓢(ℝ, ℂ)) :
    corr(χ,h,0) = h 0 := by
  simp only [zero_div, add_zero]
  have hNorm (x : ℝ) : ‖Phase(χ) x‖ = 1 :=
    sLocalRhoFactor_norm_criticalLine χ _
      (by norm_num [sLocalRadialThetaCriticalParameter, Complex.sub_re, Complex.mul_re])
  have hUnit (x : ℝ) : Phase(χ) x * star (Phase(χ) x) = 1 := by
    calc
      _ = (‖Phase(χ) x‖ : ℂ) ^ 2 := Complex.mul_conj' (Phase(χ) x)
      _ = _ := by rw [hNorm x, Complex.ofReal_one, one_pow]
  simp only [hUnit, mul_one]
  have hFi : Integrable (𝓕 (h : ℝ → ℂ)) := by
    rw [← SchwartzMap.fourier_coe]
    exact (𝓕 h : 𝓢(ℝ, ℂ)).integrable
  have hi := h.integrable.fourierInv_fourier_eq hFi (v := 0) h.continuous.continuousAt
  simpa [Real.fourierInv_eq, SchwartzMap.fourier_coe] using hi

private theorem sLocal_fourEdgeSharpMass_eq_centeredOrbit (f : BruhatCompactSupport Iₛ) (γ : Hₛ)
    (a b c d : ℝ) (hab : a ≤ b) (hcd : c ≤ d) :
    let R := sLocalTraceImaginaryOrbitRow f γ
    (Integrable (fun t : ℝ ↦ centered(c-a,d-a,R,t)) ∧
      Integrable (fun t : ℝ ↦ centered(c-b,d-b,R,t))) ∧
    fourMass(f,γ,a,b,c,d) / volS = R 0 * overlap(a,b,c,d) +
      (edgeIntegral(c-a,d-a,R) - edgeIntegral(c-b,d-b,R)) := by
  intro R
  have hA := sLocalTraceSharpMass_centeredDifference_eq_imaginaryOrbitRow f γ
    (Real.exp_pos (c-a)) (Real.exp_pos (d-a))
  have hB := sLocalTraceSharpMass_centeredDifference_eq_imaginaryOrbitRow f γ
    (Real.exp_pos (c-b)) (Real.exp_pos (d-b))
  dsimp only at hA hB
  simp only [Real.log_exp, Complex.ofReal_sub] at hA hB
  refine ⟨⟨by simpa only [R] using hA.1, by simpa only [R] using hB.1⟩, ?_⟩
  have hContact := congrArg Complex.ofReal (sharpBand_contact_eq_overlap a b c d hab hcd)
  simp only [Complex.ofReal_sub] at hContact
  rw [sub_div]
  dsimp only [R]
  linear_combination hA.2 - hB.2 + (R 0) * hContact

/-- For a homogeneous source, the observed sharp band has the sum of the four
raw sharp orbital masses as its trace, scaled by the norm-one Tamagawa mass.
The remaining analytic hypothesis is the summable absolute time envelope for
the two centered, translated edge kernels. -/
theorem exists_sLocal_sharpBandPhaseTrace_eq_fourEdgeSharpMass_of_timeEnvelope
    (τ : ℝ≥0ˣ →ₜ* Iₛ) (hτ : RightInverse τ (sIdeleNorm F S))
    (χ : PontryaginDual Jₛ) (hχ : ∀ r : ℝ≥0ˣ, χ (QuotientGroup.mk (τ r)) = 1)
    (f : BruhatCompactSupport Iₛ) (Φ : Jₛ → ℂ)
    (hLift : ∀ g : Iₛ, HasSum (fun γ : Hₛ ↦ f.val (γ.val * g)) (Φ (QuotientGroup.mk g)))
    (hType : ∀ (k : J₁) (q : Jₛ), Φ (k.val * q) = star (χ k.val : ℂ) * Φ q)
    (h : 𝓢(ℝ, ℂ))
    (hRadial : ∀ x : ℝ,
      (∫ k : J₁, (χ k.val : ℂ) * Φ (k.val * QuotientGroup.mk (τ (expUnit x))) ∂η) =
        volS * h x) :
    ∃ (C U V : FlatOp),
      (∀ v : FlatL2, (C v : ℝ → ℂ) =ᵐ[volume] fun x ↦ ∫ y, h (x - y) * v y) ∧
      U.adjoint = V ∧ U * V = 1 ∧ V * U = 1 ∧
      (∀ v : FlatL2, (F₂ (U v) : ℝ → ℂ) =ᵐ[volume]
        fun x ↦ star (Phase(χ) x) * F₂ v x) ∧
      ∀ a b : ℝ, a ≤ b → ∀ c d : ℝ, c ≤ d →
        let B := l2IndicatorMultiplier volume (Ico a b) measurableSet_Ico
        let P := l2IndicatorMultiplier volume (Icc c d) measurableSet_Icc
        let R (γ : Hₛ) := sLocalTraceImaginaryOrbitRow f γ
        Summable (fun γ : Hₛ ↦
          (∫ t : ℝ, ‖centered(c-a,d-a,R γ,t)‖) + (∫ t : ℝ, ‖centered(c-b,d-b,R γ,t)‖)) →
        ∃ Z : nuclearEndomorphisms FlatL2,
          Z.val = P * C * V * B * U ∧
          HasSum (fun γ : Hₛ ↦ fourMass(f,γ,a,b,c,d)) (volS * hilbertTrace Z) := by
  obtain ⟨_, _, hSeries⟩ := exists_sLocalTraceShiftedEta_rawFourierOrbit_hasSum_twoTatePhase
    τ hτ χ hχ f Φ hLift hType h hRadial
  have hSum (t : ℝ) : HasSum (fun γ : Hₛ ↦ sLocalTraceImaginaryOrbitRow f γ t) (corr(χ,h,t)) := by
    rw [sLocal_phaseCorrelation_eq_twoTate_radian χ h t]
    simpa only [sLocalTraceImaginaryOrbitRow_apply, Isolated.levelPolarProduct] using hSeries t
  obtain ⟨C, U, V, hC, hAdj, hUV, hVU, hU, hBand⟩ :=
    exists_sLocal_sharpBandPhaseTrace_full_radian_displacement χ h
  refine ⟨C, U, V, hC, hAdj, hUV, hVU, hU, ?_⟩
  intro a b hab c d hcd B P R hEnvelope
  obtain ⟨Z, hZ, hTrace⟩ := hBand a b hab c d hcd
  refine ⟨Z, hZ, ?_⟩
  let G (t : ℝ) := corr(χ,h,t)
  have hRows (γ : Hₛ) := sLocal_fourEdgeSharpMass_eq_centeredOrbit f γ a b c d hab hcd
  have hInt (γ : Hₛ) : Integrable (fun t : ℝ ↦ centered(c-a,d-a,R γ,t)) ∧
      Integrable (fun t : ℝ ↦ centered(c-b,d-b,R γ,t)) := (hRows γ).1
  have hAssembled := hasSum_sharpBand_centeredLogRamp_with_contact R G a b c d hSum hInt hEnvelope
  have hSummands : (fun γ : Hₛ ↦ fourMass(f,γ,a,b,c,d) / volS) =
      fun γ : Hₛ ↦ R γ 0 * overlap(a,b,c,d) +
        (edgeIntegral(c-a,d-a,R γ) - edgeIntegral(c-b,d-b,R γ)) :=
    funext fun γ ↦ (hRows γ).2
  have hScalar : G 0 * overlap(a,b,c,d) +
      (edgeIntegral(c-a,d-a,G) - edgeIntegral(c-b,d-b,G)) = hilbertTrace Z := by
    rw [show G 0 = h 0 from sLocal_phaseCorrelation_zero χ h, hTrace]
    simp only [measureReal_def, G, neg_mul]
  have hNormalized : HasSum (fun γ : Hₛ ↦ fourMass(f,γ,a,b,c,d) / volS) (hilbertTrace Z) := by
    rw [hSummands, ← hScalar]
    exact hAssembled
  simpa only [mul_div_cancel₀ _ (fourEdgeComparison_volume_ne_zero (F := F) (S := S))] using
    hNormalized.mul_left volS

/-- For a homogeneous source, the trace of the observed sharp band is the
convergent four-edge orbital sum divided by the norm-one Tamagawa mass. -/
theorem exists_sLocal_sharpBandPhaseTrace_eq_fourEdgeSharpMass
    (τ : ℝ≥0ˣ →ₜ* Iₛ) (hτ : RightInverse τ (sIdeleNorm F S))
    (χ : PontryaginDual Jₛ) (hχ : ∀ r : ℝ≥0ˣ, χ (QuotientGroup.mk (τ r)) = 1)
    (f : BruhatCompactSupport Iₛ) (Φ : Jₛ → ℂ)
    (hLift : ∀ g : Iₛ, HasSum (fun γ : Hₛ ↦ f.val (γ.val * g)) (Φ (QuotientGroup.mk g)))
    (hType : ∀ (k : J₁) (q : Jₛ), Φ (k.val * q) = star (χ k.val : ℂ) * Φ q)
    (h : 𝓢(ℝ, ℂ))
    (hRadial : ∀ x : ℝ,
      (∫ k : J₁, (χ k.val : ℂ) * Φ (k.val * QuotientGroup.mk (τ (expUnit x))) ∂η) =
        volS * h x) :
    ∃ (C U V : FlatOp),
      (∀ v : FlatL2, (C v : ℝ → ℂ) =ᵐ[volume] fun x ↦ ∫ y, h (x - y) * v y) ∧
      U.adjoint = V ∧ U * V = 1 ∧ V * U = 1 ∧
      (∀ v : FlatL2, (F₂ (U v) : ℝ → ℂ) =ᵐ[volume]
        fun x ↦ star (Phase(χ) x) * F₂ v x) ∧
      ∀ a b : ℝ, a ≤ b → ∀ c d : ℝ, c ≤ d →
        let B := l2IndicatorMultiplier volume (Ico a b) measurableSet_Ico
        let P := l2IndicatorMultiplier volume (Icc c d) measurableSet_Icc
        ∃ Z : nuclearEndomorphisms FlatL2,
          Z.val = P * C * V * B * U ∧
          HasSum (fun γ : Hₛ ↦ fourMass(f,γ,a,b,c,d)) (volS * hilbertTrace Z) := by
  obtain ⟨C, U, V, hC, hAdj, hUV, hVU, hU, hBand⟩ :=
    exists_sLocal_sharpBandPhaseTrace_eq_fourEdgeSharpMass_of_timeEnvelope τ hτ χ hχ f Φ
      hLift hType h hRadial
  refine ⟨C, U, V, hC, hAdj, hUV, hVU, hU, ?_⟩
  intro a b hab c d hcd
  exact hBand a b hab c d hcd (sLocal_sharpBand_timeEnvelope f a b c d)

end RiemannMasullo
