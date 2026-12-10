module

public import RiemannMasullo.Ch12_TraceGeometric.Sec4_CenteredSharpOrbitalRow
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # A time envelope for centered sharp orbital sums -/

public noncomputable section

open Filter IsDedekindDomain MeasureTheory NumberField Set
open scoped NumberField.AdeleRing

namespace RiemannMasullo

set_option quotPrecheck false

local notation "edge(" a "," b "," t ")" =>
  ((Complex.exp (-((t : ℂ) * Complex.I) * (a : ℂ)) -
    Complex.exp (-((t : ℂ) * Complex.I) * (b : ℂ))) / (t : ℂ)^2)
local notation "rowEdge(" a "," b "," R "," t ")" =>
  (edge(a,b,t) * ((R : ℝ → ℂ) t - R 0))

private def positiveHolderTimeEnvelope (θ u : ℝ) : ℝ :=
  (Ioc 0 1).indicator (fun x : ℝ ↦ x ^ (θ - 1)) u +
    (Ioi 1).indicator (fun x : ℝ ↦ x ^ (θ - 2)) u

private theorem integrable_holderTimeEnvelope {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) :
    Integrable (fun t : ℝ ↦ positiveHolderTimeEnvelope θ |t|) := by
  have hNear : IntegrableOn (fun x : ℝ ↦ x ^ (θ - 1)) (Ioc 0 1) := by
    rw [← uIoc_of_le zero_le_one, ← intervalIntegrable_iff]
    exact intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hFar : IntegrableOn (fun x : ℝ ↦ x ^ (θ - 2)) (Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
  let M := positiveHolderTimeEnvelope θ
  have hM : Integrable M := (hNear.integrable_indicator measurableSet_Ioc).add
    (hFar.integrable_indicator measurableSet_Ioi)
  have hNeg : Integrable (fun t : ℝ ↦ M (-t)) :=
    (Measure.measurePreserving_neg (volume : Measure ℝ)).integrable_comp_of_integrable hM
  have hz {t : ℝ} (ht : t ≤ 0) : M t = 0 := by
    dsimp only [M, positiveHolderTimeEnvelope]
    rw [indicator_of_notMem (fun ht' : t ∈ Ioc (0 : ℝ) 1 ↦ (not_lt_of_ge ht) ht'.1),
      indicator_of_notMem (fun ht' : t ∈ Ioi (1 : ℝ) ↦ (not_lt_of_ge (ht.trans zero_le_one)) ht'),
      add_zero]
  refine (hM.add hNeg).congr (ae_of_all _ fun t ↦ ?_)
  change M t + M (-t) = M |t|
  by_cases ht : 0 ≤ t
  · rw [abs_of_nonneg ht, hz (neg_nonpos.mpr ht), add_zero]
  · rw [abs_of_nonpos (le_of_not_ge ht), hz (le_of_not_ge ht), zero_add]

private theorem norm_radianEdge_numerator_le (a b t : ℝ) :
    ‖Complex.exp (-((t : ℂ) * Complex.I) * (a : ℂ)) -
      Complex.exp (-((t : ℂ) * Complex.I) * (b : ℂ))‖ ≤ min 2 (|t| * |a - b|) := by
  let E (x : ℝ) := Complex.exp (-((t : ℂ) * Complex.I) * (x : ℂ))
  have hArg (x : ℝ) : -((t : ℂ) * Complex.I) * (x : ℂ) =
      Complex.I * ((-t * x : ℝ) : ℂ) := by
    push_cast
    ring
  have hUnit (x : ℝ) : ‖E x‖ = 1 := by
    dsimp only [E]
    rw [hArg]
    exact Complex.norm_exp_I_mul_ofReal _
  change ‖E a - E b‖ ≤ _
  refine le_min ((norm_sub_le _ _).trans (by rw [hUnit, hUnit]; norm_num)) ?_
  have hDiff : E a - E b = E b * (E (a - b) - 1) := by
    dsimp only [E]
    rw [mul_sub, ← Complex.exp_add, mul_one]
    congr 2
    push_cast
    ring
  rw [hDiff, norm_mul, hUnit, one_mul]
  dsimp only [E]
  rw [hArg]
  simpa only [Real.norm_eq_abs, abs_mul, abs_neg] using
    (Real.norm_exp_I_mul_ofReal_sub_one_le (x := -t * (a - b)))

private theorem norm_centeredEdge_le_holderTimeEnvelope
    (a b t θ : ℝ) (z : ℂ) {W : ℝ} (hW : 0 ≤ W) (hz : ‖z‖ ≤ W * |t| ^ θ) :
    ‖edge(a,b,t) * z‖ ≤ (W * (|a - b| + 2)) * positiveHolderTimeEnvelope θ |t| := by
  by_cases ht : t = 0
  · subst t
    simp [positiveHolderTimeEnvelope]
  let u := |t|
  have hu : 0 < u := abs_pos.mpr ht
  have htB : ‖edge(a,b,t) * z‖ ≤
      (min 2 (u * |a - b|) / u ^ 2) * (W * u ^ θ) := by
    rw [norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (div_le_div_of_nonneg_right (norm_radianEdge_numerator_le a b t) (by positivity))
      hz (norm_nonneg _) (div_nonneg (le_min (by norm_num) (mul_nonneg hu.le (abs_nonneg _)))
        (sq_nonneg _))
  by_cases hSmall : u ≤ 1
  · have hEnv : positiveHolderTimeEnvelope θ u = u ^ (θ - 1) := by
      rw [positiveHolderTimeEnvelope, indicator_of_mem (show u ∈ Ioc (0 : ℝ) 1 from ⟨hu, hSmall⟩),
        indicator_of_notMem (show u ∉ Ioi (1 : ℝ) from not_lt.mpr hSmall), add_zero]
    calc
      _ ≤ ((u * |a - b|) / u ^ 2) * (W * u ^ θ) := htB.trans (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (min_le_right _ _) (sq_nonneg _)) (by positivity))
      _ = W * |a - b| * u ^ (θ - 1) := by
        rw [Real.rpow_sub_one hu.ne' θ]
        field_simp [hu.ne']
      _ ≤ _ := by
        rw [hEnv]
        gcongr
        exact le_add_of_nonneg_right (by norm_num)
  · have hLarge : 1 < u := lt_of_not_ge hSmall
    have hEnv : positiveHolderTimeEnvelope θ u = u ^ (θ - 2) := by
      rw [positiveHolderTimeEnvelope,
        indicator_of_notMem (fun hu' : u ∈ Ioc (0 : ℝ) 1 ↦ hSmall hu'.2),
        indicator_of_mem (show u ∈ Ioi (1 : ℝ) from hLarge), zero_add]
    calc
      _ ≤ (2 / u ^ 2) * (W * u ^ θ) := htB.trans (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (min_le_left _ _) (sq_nonneg _)) (by positivity))
      _ = W * 2 * u ^ (θ - 2) := by
        rw [Real.rpow_sub hu, Real.rpow_ofNat]
        ring
      _ ≤ _ := by
        rw [hEnv]
        gcongr
        exact le_add_of_nonneg_left (abs_nonneg _)

private theorem summable_centeredEdge_integral_norm_of_holder
    {ι : Type*} (R : ι → ℝ → ℂ) {A : ι → ℝ} (hA : Summable A) (a b : ℝ)
    {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1)
    (hHold : ∀ γ t, ‖R γ t - R γ 0‖ ≤ A γ * |t| ^ θ)
    (hInt : ∀ γ, Integrable (fun t : ℝ ↦ rowEdge(a,b,R γ,t))) :
    Summable (fun γ ↦ ∫ t : ℝ, ‖rowEdge(a,b,R γ,t)‖) := by
  have hA₀ (γ : ι) : 0 ≤ A γ := (norm_nonneg _).trans (by simpa using hHold γ 1)
  let G (t : ℝ) := positiveHolderTimeEnvelope θ |t|
  have hG : Integrable G := integrable_holderTimeEnvelope hθ₀ hθ₁
  apply Summable.of_nonneg_of_le (fun γ ↦ integral_nonneg (fun _ ↦ norm_nonneg _))
    (f := fun γ ↦ (A γ * (|a - b| + 2)) * ∫ t : ℝ, G t)
  · intro γ
    rw [← integral_const_mul]
    exact integral_mono_ae (hInt γ).norm (hG.const_mul _)
      (ae_of_all _ fun t ↦ norm_centeredEdge_le_holderTimeEnvelope a b t θ _ (hA₀ γ) (hHold γ t))
  · exact (hA.mul_right (|a - b| + 2)).mul_right _

variable {F : Type*} [Field F] [NumberField F]
  {S : Finset (HeightOneSpectrum (𝓞 F))}

attribute [local instance] instSAdeleMeasurableSpaceSec1 instSIdeleQuotientMeasurableSpaceSec1
  instNormOneSIdeleQuotientMeasurableSpaceSec1 instSIdeleQuotientT2Sec1
  instFiniteCompletionUnitsLocallyCompactSec4b instSIdeleLocallyCompactSec1

local notation "Iₛ" => (SAdeleRing F S)ˣ
local notation "Hₛ" => sProjectedDiagonal F S

local instance instFourEdgeEnvelopeIdeleT2 : T2Space Iₛ := (sIdeleGroup_description F S).2.1

/-- A summable orbit weight in a centered Hölder bound supplies the absolute
time envelope for both translated edges of the sharp band. -/
private theorem sLocal_sharpBand_timeEnvelope_of_centered_summable_bound
    (f : BruhatCompactSupport Iₛ) (a b c d : ℝ) {θ : ℝ}
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) {A : Hₛ → ℝ} (hA : Summable A)
    (hBound : ∀ (γ : Hₛ) (t : ℝ),
      ‖sLocalTraceImaginaryOrbitRow f γ t - sLocalTraceImaginaryOrbitRow f γ 0‖ ≤ A γ * |t| ^ θ) :
    let R (γ : Hₛ) := sLocalTraceImaginaryOrbitRow f γ
    Summable (fun γ : Hₛ ↦
      (∫ t : ℝ, ‖rowEdge(c-a,d-a,R γ,t)‖) + (∫ t : ℝ, ‖rowEdge(c-b,d-b,R γ,t)‖)) := by
  intro R
  have hInt (x y : ℝ) (γ : Hₛ) : Integrable (fun t : ℝ ↦ rowEdge(x,y,R γ,t)) := by
    simpa only [Real.log_exp] using
      (sLocalTraceSharpMass_centeredDifference_eq_imaginaryOrbitRow f γ
        (Real.exp_pos x) (Real.exp_pos y)).1
  have hEdge (x y : ℝ) := summable_centeredEdge_integral_norm_of_holder R hA x y
    hθ₀ hθ₁ hBound (hInt x y)
  simpa only [Complex.ofReal_sub] using (hEdge (c-a) (d-a)).add (hEdge (c-b) (d-b))

local notation "Eₛ" => ((w : InfinitePlace F) → w.Completion) ×
  ((v : S) → HeightOneSpectrum.adicCompletion F (Subtype.val v))
local notation "orbitHeight(" γ ")" => max 1 ‖(show Eₛ from (γ⁻¹).val.val)‖

/-- The same time envelope follows using inverse powers of the height of the
inverse S-unit in the product sup norm. -/
private theorem sLocal_sharpBand_timeEnvelope_of_centered_height_bound
    (f : BruhatCompactSupport Iₛ) (a b c d : ℝ) {θ q C : ℝ}
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hq : 0 < q)
    (hBound : ∀ (γ : Hₛ) (t : ℝ),
      ‖sLocalTraceImaginaryOrbitRow f γ t - sLocalTraceImaginaryOrbitRow f γ 0‖ ≤
        C * orbitHeight(γ) ^ (-q) * |t| ^ θ) :
    let R (γ : Hₛ) := sLocalTraceImaginaryOrbitRow f γ
    Summable (fun γ : Hₛ ↦
      (∫ t : ℝ, ‖rowEdge(c-a,d-a,R γ,t)‖) + (∫ t : ℝ, ‖rowEdge(c-b,d-b,R γ,t)‖)) := by
  have hDecay : Summable (fun γ : Hₛ ↦ orbitHeight(γ) ^ (-q)) := by
    refine ((sLocalTrace_height_rpow_summable (F := F) (S := S) hq).comp_injective
      (Equiv.inv Hₛ).injective).congr ?_
    intro γ
    change (orbitHeight(γ) ^ q)⁻¹ = orbitHeight(γ) ^ (-q)
    exact (Real.rpow_neg (by positivity) q).symm
  exact sLocal_sharpBand_timeEnvelope_of_centered_summable_bound f a b c d hθ₀ hθ₁
    (hDecay.mul_left C) hBound

local notation "Aₛ" => SAdeleRing F S
local notation "νₛ" => sAdditiveTamagawaMeasure F S
local notation "modS(" w ")" => ((∏ v : InfinitePlace F, ‖(w : Aₛ).1 v‖ ^ v.mult) *
  ∏ v : S, ‖(w : Aₛ).2 v‖)
local notation "ψₛ" => sAdeleStandardCharacter F S
local notation "fourierₛ" => tamagawaFourier νₛ ψₛ
local notation "phase(" t "," x ")" => Complex.exp (Complex.I * ((t * Real.log x : ℝ) : ℂ))

/-- The nonunit locus is null, so the modulus is almost everywhere positive. -/
private theorem sLocalTrace_modulus_ae_pos : ∀ᵐ w : Aₛ ∂νₛ, 0 < modS(w) := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp (sLocalTrace_nonunits_null (F := F) (S := S))]
    with w hw
  obtain ⟨y, rfl⟩ := not_not.mp hw
  change 0 < Isolated.levelPolarProduct y.val
  rw [Isolated.levelPolarProduct_unit]
  exact NNReal.coe_pos.mpr (Units.zero_lt _)

/-- The centered imaginary orbit row is an additive Fourier coefficient at the
inverse projected diagonal unit minus one. -/
private theorem sLocalTraceImaginaryOrbitRow_sub_zero_eq_affine
    (f : BruhatCompactSupport Iₛ) (ξ : Hₛ) (t : ℝ) :
    sLocalTraceImaginaryOrbitRow f ξ t - sLocalTraceImaginaryOrbitRow f ξ 0 =
      ∫ w : Aₛ, (fourierₛ (sLocalTraceEta f 1) w * (phase(t,modS(w)) - 1)) *
        (ψₛ (w * ((ξ⁻¹).val.val - 1)) : ℂ) ∂νₛ := by
  let : BorelSpace Aₛ := sAdeleRing_borelSpace
  let B (w : Aₛ) := fourierₛ (sLocalTraceEta f ξ) w
  let p (w : Aₛ) := phase(t,modS(w))
  have hB : Integrable B νₛ := sLocalTraceEta_fourier_integrable f ξ
  have hpmeas : Measurable p := by
    have hm : Continuous fun w : Aₛ ↦ modS(w) :=
      (continuous_finsetProd _ fun v _ ↦ (((continuous_apply v).comp continuous_fst).norm.pow _)).mul
        (continuous_finsetProd _ fun v _ ↦ ((continuous_apply v).comp continuous_snd).norm)
    exact Complex.continuous_exp.measurable.comp (measurable_const.mul (Complex.measurable_ofReal.comp
      (measurable_const.mul (Real.measurable_log.comp hm.measurable))))
  have hpi : Integrable (fun w : Aₛ ↦ B w * p w) νₛ := by
    refine hB.norm.mono' (hB.aestronglyMeasurable.mul hpmeas.aestronglyMeasurable) ?_
    exact ae_of_all _ fun w ↦ by
      rw [norm_mul, show ‖p w‖ = 1 from Complex.norm_exp_I_mul_ofReal _, mul_one]
  have hrow : sLocalTraceImaginaryOrbitRow f ξ t = ∫ w : Aₛ, B w * p w ∂νₛ := by
    rw [sLocalTraceImaginaryOrbitRow_apply]
    refine integral_congr_ae ?_
    filter_upwards [sLocalTrace_modulus_ae_pos (F := F) (S := S)] with w hw
    change (Isolated.levelPolarProduct w : ℂ) ^ ((t : ℂ) * Complex.I) * B w = B w * p w
    have hw' : 0 < Isolated.levelPolarProduct w := hw
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hw'.ne'), ← Complex.ofReal_log hw'.le]
    dsimp only [p]
    push_cast
    rw [mul_comm _ (B w)]
    congr 2
    unfold Isolated.levelPolarProduct
    ring
  let ρ (w : Aₛ) := p w - 1
  have hInvariant (γ : Hₛ) (w : Aₛ) : ρ (γ.val.val * w) = ρ w := by
    have hγ : (QuotientGroup.mk γ.val : SIdeleQuotient F S) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr γ.property
    have hN : sIdeleNorm F S γ.val = 1 := by
      rw [← sIdeleQuotientNorm_mk, hγ, map_one]
    have hw : modS(γ.val.val * w) = modS(w) := by
      change Isolated.levelPolarProduct (γ.val.val * w) = Isolated.levelPolarProduct w
      rw [Isolated.levelPolarProduct_mul, Isolated.levelPolarProduct_unit, hN,
        Units.val_one, NNReal.coe_one, one_mul]
    dsimp only [ρ, p]
    rw [hw]
  rw [hrow, sLocalTraceImaginaryOrbitRow_zero, ← integral_sub hpi hB]
  calc
    _ = ∫ w : Aₛ, ρ w * B w ∂νₛ := by
      refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
      change B w * p w - B w = (p w - 1) * B w
      ring
    _ = ∫ w : Aₛ, ρ w * fourierₛ (sLocalTraceEta f 1) w *
          (ψₛ (w * ((ξ⁻¹).val.val - 1)) : ℂ) ∂νₛ :=
      sLocalTrace_rawFourierOrbit_eq_coefficient f ρ hInvariant ξ
    _ = _ := integral_congr_ae (ae_of_all _ fun w ↦ by
      dsimp only [ρ, p]
      ring)

set_option maxHeartbeats 600000 in
/-- The two centered edge integrals of the raw orbital rows have a summable
absolute time envelope at arbitrary fixed endpoints. -/
theorem sLocal_sharpBand_timeEnvelope (f : BruhatCompactSupport Iₛ) (a b c d : ℝ) :
    let R (γ : Hₛ) := sLocalTraceImaginaryOrbitRow f γ
    Summable (fun γ : Hₛ ↦
      (∫ t : ℝ, ‖rowEdge(c-a,d-a,R γ,t)‖) + (∫ t : ℝ, ‖rowEdge(c-b,d-b,R γ,t)‖)) := by
  obtain ⟨C, _, hC⟩ := sLocalTrace_centeredOrbit_coefficient_bound f
  refine sLocal_sharpBand_timeEnvelope_of_centered_height_bound f a b c d
    (θ := 1 / 2) (q := 1 / 4) (C := C) (by norm_num) (by norm_num) (by norm_num) ?_
  intro γ t
  rw [sLocalTraceImaginaryOrbitRow_sub_zero_eq_affine]
  have h := hC t ((show Eₛ from (γ⁻¹).val.val) - 1)
  rw [sub_add_cancel, Real.sqrt_eq_rpow] at h
  exact h.trans_eq (mul_right_comm _ _ _)

end RiemannMasullo
