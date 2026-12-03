module

public import Mathlib.Analysis.Fourier.LpSpace
public import RiemannMasullo.AppC_LCTVS.Sec3b_HilbertSchmidtProduct
public import RiemannMasullo.ForMathlib.MeasureTheory.Function.L2Space.SupportProjection
import RiemannMasullo.ForMathlib.Analysis.Fourier.Integrable
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Ring

/-! # Finite-frequency observation of an integral operator -/

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform SchwartzMap

public noncomputable section

namespace RiemannMasullo

local notation "FlatL2" => Lp ℂ 2 (volume : Measure ℝ)
local notation "FlatOp" => FlatL2 →L[ℂ] FlatL2
local notation "PlaneMeasure" => (Measure.prod (volume : Measure ℝ) volume)
local notation "PlaneL2" => Lp ℂ 2 PlaneMeasure

private def observationFourierExp (x w : ℝ) : ℂ :=
  Complex.exp ((↑(-2 * Real.pi * x * w) : ℂ) * Complex.I)

private theorem norm_observationFourierExp (x w : ℝ) : ‖observationFourierExp x w‖ = 1 := by
  simp [observationFourierExp, Complex.norm_exp, Complex.mul_re]

private theorem fourier_mul_inverseSchwartz
    {ρ : ℝ → ℂ} (hρ : Integrable ρ) (f : 𝓢(ℝ, ℂ)) (ξ : ℝ) :
    𝓕 (fun x : ℝ ↦ ρ x * (𝓕⁻ f : 𝓢(ℝ, ℂ)) x) ξ =
      ∫ η : ℝ, 𝓕 ρ (ξ - η) * f η := by
  let G (p : ℝ × ℝ) : ℂ :=
    observationFourierExp p.1 ξ * ρ p.1 * (observationFourierExp p.2 (-p.1) * f p.2)
  have hExp₁ : Continuous (fun p : ℝ × ℝ ↦ observationFourierExp p.1 ξ) := by
    unfold observationFourierExp
    fun_prop
  have hExp₂ : Continuous (fun p : ℝ × ℝ ↦ observationFourierExp p.2 (-p.1)) := by
    unfold observationFourierExp
    fun_prop
  have hGmeas : AEStronglyMeasurable G PlaneMeasure :=
    (hExp₁.aestronglyMeasurable.mul hρ.aestronglyMeasurable.comp_fst).mul
      (hExp₂.aestronglyMeasurable.mul (f.continuous.comp continuous_snd).aestronglyMeasurable)
  have hG : Integrable G PlaneMeasure := by
    refine (hρ.norm.mul_prod (f.integrable (μ := volume)).norm).mono' hGmeas
      (ae_of_all _ fun p ↦ ?_)
    simp [G, norm_observationFourierExp]
  rw [Real.fourier_real_eq_integral_exp_smul]
  calc
    _ = ∫ x : ℝ, ∫ η : ℝ, G (x, η) := by
      apply integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg,
        Real.fourier_real_eq_integral_exp_smul, smul_eq_mul, ← mul_assoc, ← integral_const_mul]
      simp only [G, observationFourierExp, smul_eq_mul]
    _ = ∫ p, G p ∂PlaneMeasure := (integral_prod G hG).symm
    _ = _ := by
      rw [integral_prod_symm G hG]
      apply integral_congr_ae (ae_of_all _ fun η ↦ ?_)
      rw [Real.fourier_real_eq_integral_exp_smul, ← integral_mul_const]
      apply integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      change observationFourierExp x ξ * ρ x * (observationFourierExp η (-x) * f η) =
        (observationFourierExp x (ξ - η) * ρ x) * f η
      have hExp : observationFourierExp x ξ * observationFourierExp η (-x) =
          observationFourierExp x (ξ - η) := by
        simp only [observationFourierExp]
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      calc
        _ = (observationFourierExp x ξ * observationFourierExp η (-x)) * ρ x * f η := by ring
        _ = _ := by rw [hExp]

set_option maxHeartbeats 600000 in
/-- Cutting the output frequencies of a physical multiplication operator to a
finite-measure set gives the Hilbert–Schmidt truncated Fourier convolution. -/
theorem exists_integralKernelOperator_frequencyCutoff_observation
    {J : Set ℝ} (hJ : MeasurableSet J) (hJf : (volume : Measure ℝ) J ≠ ⊤)
    {ρ : ℝ → ℂ} (hρi : Integrable ρ) (hρ₂ : MemLp ρ 2)
    (M : FlatOp) (hM : ∀ v : FlatL2, (M v : ℝ → ℂ) =ᵐ[volume] fun x ↦ ρ x * v x) :
    let F := (Lp.fourierTransformₗᵢ ℝ ℂ).toLinearIsometry.toContinuousLinearMap
    let Fi := (Lp.fourierTransformₗᵢ ℝ ℂ).symm.toLinearIsometry.toContinuousLinearMap
    ∃ a : PlaneL2, (a : ℝ × ℝ → ℂ) =ᵐ[PlaneMeasure] cutConvKernel J (𝓕 ρ) ∧
      (integralKernelOperator volume a).val = (l2IndicatorMultiplier volume J hJ) * F * M * Fi := by
  intro F Fi
  let Fourier := Lp.fourierTransformₗᵢ ℝ ℂ
  let R : FlatL2 := hρ₂.toLp ρ
  have hR : (Fourier R : FlatL2) =ᵐ[volume] 𝓕 ρ :=
    (fourier_L2_coeFn_of_integrable R (hρi.congr hρ₂.coeFn_toLp.symm)).trans
      (ae_of_all _ (Real.fourier_congr_ae hρ₂.coeFn_toLp))
  have hFρ : MemLp (𝓕 ρ) 2 := (memLp_congr_ae hR).mp (Lp.memLp (Fourier R))
  have hK := memLp_cutConvKernel hJ hJf hFρ
  let a := hK.toLp (cutConvKernel J (𝓕 ρ))
  let A := (integralKernelOperator volume a).val
  let P := l2IndicatorMultiplier volume J hJ
  refine ⟨a, hK.coeFn_toLp, ?_⟩
  let core (f : 𝓢(ℝ, ℂ)) : FlatL2 := f.toLp 2
  have hd : DenseRange core := SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top
  suffices hCore : ∀ f : 𝓢(ℝ, ℂ), A (core f) = (P * F * M * Fi) (core f) by
    exact ContinuousLinearMap.ext
      (congrFun (hd.equalizer A.continuous (P * F * M * Fi).continuous (funext hCore)))
  intro f
  let u : 𝓢(ℝ, ℂ) := 𝓕⁻ f
  have hu : Fi (core f) = core u := SchwartzMap.toLp_fourierInv_eq f
  have hMul : (M (core u) : ℝ → ℂ) =ᵐ[volume] fun x ↦ ρ x * u x :=
    (hM (core u)).trans ((SchwartzMap.coeFn_toLp u 2 volume).mono
      fun x hx ↦ congrArg (ρ x * ·) hx)
  have hInt : Integrable (M (core u) : ℝ → ℂ) :=
    (hρi.mul_bdd u.continuous.aestronglyMeasurable
      (ae_of_all _ (SchwartzMap.norm_le_seminorm ℝ u))).congr hMul.symm
  have hRep : (F (M (core u)) : ℝ → ℂ) =ᵐ[volume]
      fun ξ ↦ ∫ η : ℝ, 𝓕 ρ (ξ - η) * f η := by
    refine (fourier_L2_coeFn_of_integrable _ hInt).trans (ae_of_all _ fun ξ ↦ ?_)
    rw [Real.fourier_congr_ae hMul, fourier_mul_inverseSchwartz hρi f ξ]
  change A (core f) = P (F (M (Fi (core f))))
  rw [hu]
  apply Lp.ext
  filter_upwards [integralKernelOperator_apply volume a (core f),
    Measure.ae_ae_of_ae_prod hK.coeFn_toLp, l2IndicatorMultiplier_ae volume J hJ (F (M (core u))),
    hRep] with ξ hrow hax hP hξ
  rw [hrow.2, hP]
  have hRow :
      (∫ η : ℝ, a (ξ, η) * core f η) =
        J.indicator (fun _ ↦ (1 : ℂ)) ξ * ∫ η : ℝ, 𝓕 ρ (ξ - η) * f η := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hax, SchwartzMap.coeFn_toLp f 2] with η ha hf
    rw [show a (ξ, η) = _ from ha, hf]
    simp only [cutConvKernel, mul_assoc]
  rw [hRow]
  by_cases hx : ξ ∈ J
  · rw [indicator_of_mem hx, indicator_of_mem hx, one_mul, hξ]
  · rw [indicator_of_notMem hx, indicator_of_notMem hx, zero_mul]

/-- At each finite output-frequency cutoff, the observed trace is the integral
of the Fourier observation kernel times the crossed kernel of the input operator. -/
theorem exists_hilbertTrace_frequencyCutoff_observation
    {J : Set ℝ} (hJ : MeasurableSet J) (hJf : (volume : Measure ℝ) J ≠ ⊤)
    {ρ : ℝ → ℂ} (hρi : Integrable ρ) (hρ₂ : MemLp ρ 2)
    (M : FlatOp) (hM : ∀ v : FlatL2, (M v : ℝ → ℂ) =ᵐ[volume] fun x ↦ ρ x * v x)
    (k : PlaneL2) :
    let F := (Lp.fourierTransformₗᵢ ℝ ℂ).toLinearIsometry.toContinuousLinearMap
    let Fi := (Lp.fourierTransformₗᵢ ℝ ℂ).symm.toLinearIsometry.toContinuousLinearMap
    ∃ N : nuclearEndomorphisms FlatL2,
      N.val = (l2IndicatorMultiplier volume J hJ) * F * M * Fi *
        (integralKernelOperator volume k).val ∧
      hilbertTrace N =
        ∫ p, cutConvKernel J (𝓕 ρ) p * k p.swap ∂PlaneMeasure := by
  intro F Fi
  obtain ⟨a, ha, hOperator⟩ :=
    exists_integralKernelOperator_frequencyCutoff_observation hJ hJf hρi hρ₂ M hM
  refine ⟨⟨(integralKernelOperator volume a).val.comp (integralKernelOperator volume k).val,
    nuclear_hilbertSchmidt_comp _ _⟩, ?_, ?_⟩
  · change (integralKernelOperator volume a).val * (integralKernelOperator volume k).val = _
    rw [hOperator]
  · rw [hilbertTrace_integralKernelOperator_comp_of_hilbertSchmidt]
    apply integral_congr_ae
    filter_upwards [ha] with p hp
    rw [hp]

/-- The trace pairing for a finite physical observation set and a finite
frequency cutoff, with the physical Fourier transform written as a set integral. -/
theorem exists_hilbertTrace_frequencyCutoff_indicator
    {I J : Set ℝ} (hI : MeasurableSet I) (hIf : (volume : Measure ℝ) I ≠ ⊤)
    (hJ : MeasurableSet J) (hJf : (volume : Measure ℝ) J ≠ ⊤) (k : PlaneL2) :
    let F := (Lp.fourierTransformₗᵢ ℝ ℂ).toLinearIsometry.toContinuousLinearMap
    let Fi := (Lp.fourierTransformₗᵢ ℝ ℂ).symm.toLinearIsometry.toContinuousLinearMap
    let q (w : ℝ) := ∫ x in I, Complex.exp ((↑(-2 * Real.pi * x * w) : ℂ) * Complex.I)
    ∃ N : nuclearEndomorphisms FlatL2,
      N.val = (l2IndicatorMultiplier volume J hJ) * F * (l2IndicatorMultiplier volume I hI) * Fi *
        (integralKernelOperator volume k).val ∧
      hilbertTrace N = ∫ p, cutConvKernel J q p * k p.swap ∂PlaneMeasure := by
  intro F Fi q
  let ρ : ℝ → ℂ := I.indicator (fun _ ↦ (1 : ℂ))
  have hρ (p : ℝ≥0∞) : MemLp ρ p :=
    memLp_indicator_const p hI.nullMeasurableSet (1 : ℂ) (.inr hIf)
  have hM (v : FlatL2) : (l2IndicatorMultiplier volume I hI v : ℝ → ℂ) =ᵐ[volume]
      (fun x ↦ ρ x * v x) := by
    refine (l2IndicatorMultiplier_ae volume I hI v).trans (ae_of_all _ fun x ↦ ?_)
    by_cases hx : x ∈ I <;> simp [ρ, hx]
  have hFourier : 𝓕 ρ = q := by
    funext w
    rw [Real.fourier_real_eq_integral_exp_smul]
    change _ = ∫ x in I, observationFourierExp x w
    rw [← integral_indicator hI]
    apply integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    by_cases hx : x ∈ I <;> simp [ρ, hx, observationFourierExp]
  simpa only [hFourier] using exists_hilbertTrace_frequencyCutoff_observation hJ hJf
    (memLp_one_iff_integrable.mp (hρ 1)) (hρ 2) (l2IndicatorMultiplier volume I hI) hM k

end RiemannMasullo
