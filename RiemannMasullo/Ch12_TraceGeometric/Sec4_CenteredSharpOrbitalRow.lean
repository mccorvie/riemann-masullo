module

public import RiemannMasullo.Ch12_TraceGeometric.Sec4
public import RiemannMasullo.Ch12_TraceGeometric.Sec4_LevelPolarComplement
import RiemannMasullo.Ch12_TraceGeometric.Sec4_CenteredLogRampFourier
import Mathlib.MeasureTheory.Integral.Prod

/-! # The real-axis comparison for individual sharp orbital rows -/

public noncomputable section

open Filter IsDedekindDomain MeasureTheory NumberField Set
open scoped ENNReal NNReal NumberField.AdeleRing Topology

namespace RiemannMasullo

set_option quotPrecheck false

variable {F : Type*} [Field F] [NumberField F]
  {S : Finset (HeightOneSpectrum (𝓞 F))}

attribute [local instance] instSAdeleMeasurableSpaceSec1 instSIdeleQuotientMeasurableSpaceSec1
  instNormOneSIdeleQuotientMeasurableSpaceSec1 instSIdeleQuotientT2Sec1
  instFiniteCompletionUnitsLocallyCompactSec4b instSIdeleLocallyCompactSec1

local notation "Aₛ" => SAdeleRing F S
local notation "Iₛ" => (SAdeleRing F S)ˣ
local notation "Hₛ" => sProjectedDiagonal F S

local instance instSIdeleT2CenteredOrbitalRow : T2Space Iₛ := (sIdeleGroup_description F S).2.1
local notation "νₛ" => sAdditiveTamagawaMeasure F S
local notation "volS" => (((sLocalNormOneQuotientMeasure F S) univ).toReal : ℂ)
local notation "weight(" w ")" => Isolated.levelPolarProduct (w : Aₛ)
local notation "row(" f "," ξ ")" =>
  tamagawaFourier νₛ (sAdeleStandardCharacter F S) (sLocalTraceEta f ξ)
local notation "edge(" a "," b "," t ")" =>
  ((Complex.exp (-((t : ℂ) * Complex.I) * a) - Complex.exp (-((t : ℂ) * Complex.I) * b)) /
    (t : ℂ)^2)
local notation "phase(" t "," r ")" => Complex.exp (((t : ℂ) * Complex.I) * r)

/-- The raw additive Fourier orbital row at imaginary product-norm exponent. -/
def sLocalTraceImaginaryOrbitRow (f : BruhatCompactSupport Iₛ) (ξ : Hₛ) (t : ℝ) : ℂ :=
  ∫ w : Aₛ, (weight(w) : ℂ) ^ ((t : ℂ) * Complex.I) * row(f,ξ) w ∂νₛ

/-- Evaluate the imaginary-exponent row as its additive Fourier integral. -/
theorem sLocalTraceImaginaryOrbitRow_apply
    (f : BruhatCompactSupport Iₛ) (ξ : Hₛ) (t : ℝ) :
    sLocalTraceImaginaryOrbitRow f ξ t =
      ∫ w : Aₛ, (weight(w) : ℂ) ^ ((t : ℂ) * Complex.I) * row(f,ξ) w ∂νₛ := by
  simp only [sLocalTraceImaginaryOrbitRow]

@[simp] theorem sLocalTraceImaginaryOrbitRow_zero (f : BruhatCompactSupport Iₛ) (ξ : Hₛ) :
    sLocalTraceImaginaryOrbitRow f ξ 0 = ∫ w : Aₛ, row(f,ξ) w ∂νₛ := by
  simp [sLocalTraceImaginaryOrbitRow]

private theorem sharpOrbitalRow_volume_ne_zero : volS ≠ 0 := by
  let : IsClosed (sProjectedDiagonal F S : Set Iₛ) := isClosed_sProjectedDiagonal
  let G := (sIdeleQuotientNorm F S).ker
  let : CompactSpace G := isCompact_iff_compactSpace.mp
    ((isProperMap_sIdeleQuotientNorm F S).isCompact_preimage (isCompact_singleton (x := 1)))
  let μ := sLocalNormOneQuotientMeasure F S
  let : μ.IsHaarMeasure := (sLocalNormOneQuotientMeasure_normProduct (F := F) (S := S)).1
  refine Complex.ofReal_ne_zero.mpr (ENNReal.toReal_ne_zero.mpr ⟨?_, ?_⟩)
  · exact isOpen_univ.measure_ne_zero μ univ_nonempty
  · exact measure_ne_top μ univ

set_option maxHeartbeats 650000 in
/-- At two positive sharp product radii, the centered normalized orbital
mass is the real-axis displacement pairing of the raw imaginary-exponent row. -/
theorem sLocalTraceSharpMass_centeredDifference_eq_imaginaryOrbitRow
    (f : BruhatCompactSupport Iₛ) (ξ : Hₛ) {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) :
    let a := Real.log R₁
    let b := Real.log R₂
    let A := sLocalTraceImaginaryOrbitRow f ξ
    Integrable (fun t : ℝ ↦ edge(a,b,t) * (A t - A 0)) ∧
      (sLocalTraceSharpMass f ξ R₂ - sLocalTraceSharpMass f ξ R₁) / volS -
        ((max 0 b : ℝ) - (max 0 a : ℝ) : ℂ) * A 0 =
        (↑(2 * Real.pi) : ℂ)⁻¹ * ∫ t : ℝ, edge(a,b,t) * (A t - A 0) := by
  intro a b A
  let : BorelSpace Aₛ := sAdeleRing_borelSpace
  let : (νₛ).IsAddHaarMeasure := sLocalTrace_additiveHaar
  let (v : S) : ProperSpace (v.val.adicCompletion F) := properSpace_adicCompletion v.val
  let (w : InfinitePlace F) : SecondCountableTopology w.Completion :=
    (InfinitePlace.Completion.isometry_extensionEmbedding w).isEmbedding.secondCountableTopology
  let : SecondCountableTopology Aₛ := inferInstanceAs (SecondCountableTopology
    (((w : InfinitePlace F) → w.Completion) × ((v : S) → v.val.adicCompletion F)))
  let : LocallyCompactSpace Aₛ := inferInstanceAs (LocallyCompactSpace
    (((w : InfinitePlace F) → w.Completion) × ((v : S) → v.val.adicCompletion F)))
  let : SFinite (νₛ) := inferInstance
  let N (w : Aₛ) : ℝ := weight(w)
  let r (w : Aₛ) : ℝ := Real.log (N w)
  let B := row(f,ξ)
  have hN : Continuous N :=
    (continuous_finsetProd _ fun w _ ↦ (((continuous_apply w).comp continuous_fst).norm.pow _)).mul
      (continuous_finsetProd _ fun v _ ↦ ((continuous_apply v).comp continuous_snd).norm)
  have hr : Measurable r := Real.measurable_log.comp hN.measurable
  have hB : Integrable B νₛ := sLocalTraceEta_fourier_integrable f ξ
  have hM : Integrable (fun w : Aₛ ↦ |r w| * ‖B w‖) νₛ := by
    have h := (sLocalTrace_fourier_log_integrable f ξ).norm
    refine h.congr (ae_of_all _ fun w ↦ ?_)
    change ‖B w * (r w : ℂ)‖ = _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
  have hUnits : ∀ᵐ w ∂νₛ, w ∈ range (Units.val : Iₛ → Aₛ) :=
    (measure_eq_zero_iff_ae_notMem.mp sLocalTrace_nonunits_null).mono fun _ h ↦ not_not.mp h
  have hPos : ∀ᵐ w ∂νₛ, 0 < N w := by
    filter_upwards [hUnits] with w hw
    obtain ⟨u, rfl⟩ := hw
    change 0 < weight(u.val)
    rw [Isolated.levelPolarProduct_unit]
    exact NNReal.coe_pos.mpr (Units.zero_lt _)
  have hF := centeredLowerRampDifference_integral_eq_realIntegral νₛ a b hr hB hM
  have hAExp (t : ℝ) : A t = ∫ w : Aₛ, B w * phase(t,r w) ∂νₛ := by
    apply integral_congr_ae
    filter_upwards [hPos] with w hw
    change (N w : ℂ) ^ ((t : ℂ) * Complex.I) * B w = B w * phase(t,r w)
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hw.ne'),
      ← Complex.ofReal_log hw.le, mul_comm ((r w : ℝ) : ℂ), mul_comm]
  have hA0 : A 0 = ∫ w : Aₛ, B w ∂νₛ := sLocalTraceImaginaryOrbitRow_zero f ξ
  have hIExp (t : ℝ) : Integrable (fun w : Aₛ ↦ B w * phase(t,r w)) νₛ := by
    refine hB.norm.mono' (hB.aestronglyMeasurable.mul (by fun_prop)) (ae_of_all _ fun w ↦ ?_)
    rw [norm_mul, show (t : ℂ) * Complex.I * ((r w : ℝ) : ℂ) =
      Complex.I * ((t * r w : ℝ) : ℂ) by push_cast; ring, Complex.norm_exp_I_mul_ofReal, mul_one]
  have hInner (t : ℝ) : (∫ w : Aₛ, B w * (phase(t,r w) - 1) ∂νₛ) = A t - A 0 := by
    rw [hAExp, hA0, ← integral_sub (hIExp t) hB]
    exact integral_congr_ae (ae_of_all _ fun w ↦ by simp only [mul_sub, mul_one])
  have hZI (t : ℝ) :
      (∫ w : Aₛ, B w * (edge(a,b,t) * (phase(t,r w) - 1)) ∂νₛ) =
        edge(a,b,t) * (A t - A 0) := by
    rw [← hInner, ← integral_const_mul]
    apply integral_congr_ae (ae_of_all _ fun w ↦ ?_)
    ring
  refine ⟨hF.1.integral_prod_right.congr (ae_of_all _ hZI), ?_⟩
  let k (R : ℝ) (w : Aₛ) : ℂ := B w * (max 0 (Real.log R - r w) : ℝ)
  have hk (R : ℝ) : Integrable (k R) νₛ := by
    refine ((hB.norm.mul_const |Real.log R|).add hM).mono' ?_ (ae_of_all _ fun w ↦ ?_)
    · exact hB.aestronglyMeasurable.mul
        (Complex.continuous_ofReal.measurable.comp (measurable_const.max (measurable_const.sub hr))).aestronglyMeasurable
    · have hmax : max 0 (Real.log R - r w) ≤ |Real.log R| + |r w| :=
        max_le (by positivity) (by linarith [le_abs_self (Real.log R), neg_le_abs (r w)])
      change ‖B w * (↑(max 0 (Real.log R - r w)) : ℂ)‖ ≤ _
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_max_left _ _)]
      exact (mul_le_mul_of_nonneg_left hmax (norm_nonneg _)).trans (le_of_eq (by
        simp only [Pi.add_apply]
        ring))
  have hMass (R : ℝ) (hR : 0 < R) : sLocalTraceSharpMass f ξ R / volS = ∫ w, k R w ∂νₛ := by
    have hBand : MeasurableSet (sLocalPWProductRegion S R) := (isClosed_le hN continuous_const).measurableSet
    have hRestrict : (νₛ).restrict (range (Units.val : Iₛ → Aₛ)) = νₛ :=
      Measure.restrict_eq_self_of_ae_mem hUnits
    rw [sLocalTraceSharpMass, mul_comm volS, mul_div_cancel_right₀ _ (sharpOrbitalRow_volume_ne_zero (F := F) (S := S)),
      ← Measure.restrict_restrict hBand, hRestrict, ← integral_indicator hBand]
    apply integral_congr_ae
    filter_upwards [hPos] with w hw
    by_cases h : N w ≤ R
    · have hl := (Real.log_le_log_iff hw hR).mpr h
      rw [indicator_of_mem (show w ∈ sLocalPWProductRegion S R from h)]
      change B w * ((Real.log R - r w : ℝ) : ℂ) = B w * (max 0 (Real.log R - r w) : ℝ)
      rw [max_eq_right (sub_nonneg.mpr hl)]
    · have hl := (Real.log_le_log_iff hR hw).mpr (le_of_not_ge h)
      rw [indicator_of_notMem (show w ∉ sLocalPWProductRegion S R from h)]
      change (0 : ℂ) = B w * (max 0 (Real.log R - r w) : ℝ)
      rw [max_eq_left (sub_nonpos.mpr hl), Complex.ofReal_zero, mul_zero]
  let c : ℂ := (max 0 b : ℝ) - (max 0 a : ℝ)
  have hCenter : (∫ w : Aₛ, B w * (((max 0 (b-r w) : ℝ) : ℂ) - (max 0 (a-r w) : ℝ) -
      (max 0 b : ℝ) + (max 0 a : ℝ)) ∂νₛ) =
        (∫ w : Aₛ, k R₂ w ∂νₛ) - (∫ w : Aₛ, k R₁ w ∂νₛ) - c * A 0 := by
    have hC (w : Aₛ) : B w * (((max 0 (b-r w) : ℝ) : ℂ) - (max 0 (a-r w) : ℝ) -
        (max 0 b : ℝ) + (max 0 a : ℝ)) = k R₂ w - k R₁ w - c * B w := by
      dsimp [a, b, c, k]
      ring
    simp_rw [hC]
    calc
      _ = (∫ w : Aₛ, (k R₂ - k R₁) w ∂νₛ) - (∫ w : Aₛ, c * B w ∂νₛ) :=
        integral_sub ((hk R₂).sub (hk R₁)) (hB.const_mul c)
      _ = _ := by
        have hv : (∫ w : Aₛ, (k R₂ - k R₁) w ∂νₛ) =
            (∫ w : Aₛ, k R₂ w ∂νₛ) - ∫ w : Aₛ, k R₁ w ∂νₛ := integral_sub (hk R₂) (hk R₁)
        rw [hv, integral_const_mul, ← hA0]
  change (sLocalTraceSharpMass f ξ R₂ - sLocalTraceSharpMass f ξ R₁) / volS - c * A 0 = _
  rw [sub_div, hMass R₂ hR₂, hMass R₁ hR₁, ← hCenter, hF.2]
  congr 1
  exact integral_congr_ae (ae_of_all _ fun t ↦ congrArg (edge(a,b,t) * ·) (hInner t))

end RiemannMasullo
