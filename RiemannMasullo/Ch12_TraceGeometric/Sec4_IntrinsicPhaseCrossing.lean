module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Fourier.LpSpace
public import RiemannMasullo.AppC_LCTVS.Sec3b_HilbertSchmidtProduct
public import RiemannMasullo.Ch12_TraceGeometric.Sec4_CriticalLineFourierPhase
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import RiemannMasullo.Ch05_ThetaZSpaces.Sec4
import RiemannMasullo.ForMathlib.Analysis.Fourier.Integrable

/-! # Regularized intrinsic phase crossings in the centered log coordinate -/

open MeasureTheory Set

public noncomputable section

namespace RiemannMasullo

/-- The signed length of the difference of two upper half-lines. -/
private theorem integral_upperHalfline_stepDifference (t : ℝ) :
    let d (x : ℝ) : ℝ := (if t ≤ x then 1 else 0) - (if 0 ≤ x then 1 else 0)
    Integrable d ∧ (∫ x, d x) = -t := by
  intro d
  rcases le_total (0 : ℝ) t with ht | ht
  · have heq : d = (Ico 0 t).indicator (fun _ ↦ (-1 : ℝ)) := by
      funext x
      by_cases hx : 0 ≤ x
      · by_cases htx : t ≤ x
        · simp [d, hx, htx]
        · simp [d, hx, htx, indicator_of_mem (show x ∈ Ico 0 t from ⟨hx, lt_of_not_ge htx⟩)]
      · have htx : ¬ t ≤ x := fun h ↦ hx (ht.trans h)
        simp [d, hx, htx]
    rw [heq]
    refine ⟨(integrable_indicator_iff measurableSet_Ico).2 (integrableOn_const ?_), ?_⟩
    · rw [Real.volume_Ico]
      exact ENNReal.ofReal_ne_top
    · rw [integral_indicator_const _ measurableSet_Ico, measureReal_def, Real.volume_Ico,
        ENNReal.toReal_ofReal (sub_nonneg.mpr ht), smul_eq_mul]
      simp
  · have heq : d = (Ico t 0).indicator (fun _ ↦ (1 : ℝ)) := by
      funext x
      by_cases hx : 0 ≤ x
      · simp [d, hx, ht.trans hx]
      · by_cases htx : t ≤ x
        · simp [d, hx, htx, indicator_of_mem (show x ∈ Ico t 0 from ⟨htx, lt_of_not_ge hx⟩)]
        · simp [d, hx, htx]
    rw [heq]
    refine ⟨(integrable_indicator_iff measurableSet_Ico).2 (integrableOn_const ?_), ?_⟩
    · rw [Real.volume_Ico]
      exact ENNReal.ofReal_ne_top
    · rw [integral_indicator_const _ measurableSet_Ico, measureReal_def, Real.volume_Ico,
        ENNReal.toReal_ofReal (sub_nonneg.mpr ht), smul_eq_mul]
      simp

/-- The signed input-output crossing collapses to the displacement moment. -/
private theorem integral_prod_upperHalfline_crossing (w : ℝ → ℂ) :
    let E (x : ℝ) : ℝ := if 0 ≤ x then 1 else 0
    let F (p : ℝ × ℝ) : ℂ := w (p.1 - p.2) * ((E p.2 - E p.1 : ℝ) : ℂ)
    Integrable F (volume.prod volume) →
      (∫ p, F p ∂(volume.prod volume)) = -∫ t : ℝ, (t : ℂ) * w t := by
  intro E F hF
  let G (p : ℝ × ℝ) : ℂ := F (p.1 + p.2, p.2)
  have hG : Integrable G (volume.prod volume) :=
    (measurePreserving_add_prod (volume : Measure ℝ) volume).integrable_comp_of_integrable hF
  have hInner (t : ℝ) : (∫ y : ℝ, ((E y - E (t + y) : ℝ) : ℂ)) = -(t : ℂ) := by
    let d (x : ℝ) : ℝ := (if t ≤ x then 1 else 0) - (if 0 ≤ x then 1 else 0)
    have hd : (∫ x : ℝ, d x) = -t := (integral_upperHalfline_stepDifference t).2
    calc
      _ = ∫ y : ℝ, (d (y + t) : ℂ) := by
        apply integral_congr_ae (ae_of_all _ fun y ↦ ?_)
        simp only [E, d, le_add_iff_nonneg_left, add_comm t y]
      _ = ∫ x : ℝ, (d x : ℂ) :=
        integral_add_right_eq_self (μ := (volume : Measure ℝ)) (fun x : ℝ ↦ (d x : ℂ)) t
      _ = _ := by rw [integral_complex_ofReal, hd, Complex.ofReal_neg]
  calc
    (∫ p, F p ∂(volume.prod volume)) = ∫ y : ℝ, ∫ x : ℝ, F (x, y) := integral_prod_symm F hF
    _ = ∫ y : ℝ, ∫ t : ℝ, G (t, y) := by
      exact integral_congr_ae (ae_of_all _ fun y ↦
        (integral_add_right_eq_self (fun x : ℝ ↦ F (x, y)) y).symm)
    _ = ∫ t : ℝ, ∫ y : ℝ, G (t, y) := integral_integral_swap hG.swap
    _ = ∫ t : ℝ, w t * (-(t : ℂ)) := by
      apply integral_congr_ae (ae_of_all _ fun t ↦ ?_)
      simp only [G, F, add_sub_cancel_right]
      rw [integral_const_mul, hInner]
    _ = _ := by simp_rw [mul_neg, integral_neg, mul_comm]

open scoped SchwartzMap

private def upperStep (x : ℝ) : ℝ := if 0 ≤ x then 1 else 0

private def signedCrossing (p : ℝ × ℝ) : ℝ := upperStep p.2 - upperStep p.1

private theorem measurable_upperStep : Measurable upperStep :=
  Measurable.ite measurableSet_Ici measurable_const measurable_const

private theorem measurable_signedCrossing : Measurable signedCrossing :=
  (measurable_upperStep.comp measurable_snd).sub (measurable_upperStep.comp measurable_fst)

private theorem integrable_sq_signedCrossing_translate (t : ℝ) :
    Integrable (fun y : ℝ ↦ signedCrossing (t + y, y) ^ 2) (volume : Measure ℝ) ∧
      (∫ y : ℝ, signedCrossing (t + y, y) ^ 2) = |t| := by
  rcases le_total (0 : ℝ) t with ht | ht
  · have hEq : (fun y : ℝ ↦ signedCrossing (t + y, y) ^ 2) =
        (Ico (-t) 0).indicator (fun _ ↦ (1 : ℝ)) := by
      funext y
      by_cases hy : 0 ≤ y
      · have hshift : 0 ≤ t + y := add_nonneg ht hy
        simp [signedCrossing, upperStep, hy, hshift, not_lt_of_ge hy]
      · by_cases hshift : 0 ≤ t + y
        · have hm : y ∈ Ico (-t) 0 := ⟨by linarith, lt_of_not_ge hy⟩
          simp [signedCrossing, upperStep, hy, hshift, indicator_of_mem hm]
        · have hm : y ∉ Ico (-t) 0 := fun h ↦ hshift (by linarith [h.1])
          simp [signedCrossing, upperStep, hy, hshift, indicator_of_notMem hm]
    rw [hEq]
    refine ⟨(integrable_indicator_iff measurableSet_Ico).2 (integrableOn_const ?_), ?_⟩
    · rw [Real.volume_Ico]
      exact ENNReal.ofReal_ne_top
    · rw [integral_indicator_const _ measurableSet_Ico, measureReal_def, Real.volume_Ico,
        zero_sub, neg_neg, ENNReal.toReal_ofReal ht, smul_eq_mul, mul_one, abs_of_nonneg ht]
  · have hEq : (fun y : ℝ ↦ signedCrossing (t + y, y) ^ 2) =
        (Ico 0 (-t)).indicator (fun _ ↦ (1 : ℝ)) := by
      funext y
      by_cases hy : 0 ≤ y
      · by_cases hshift : 0 ≤ t + y
        · have hm : y ∉ Ico 0 (-t) := fun h ↦ by linarith [h.2]
          simp [signedCrossing, upperStep, hy, hshift, indicator_of_notMem hm]
        · have hm : y ∈ Ico 0 (-t) := ⟨hy, by linarith [lt_of_not_ge hshift]⟩
          simp [signedCrossing, upperStep, hy, hshift, indicator_of_mem hm]
      · have hshift : ¬ 0 ≤ t + y := fun h ↦ hy (by linarith)
        simp [signedCrossing, upperStep, hy, hshift]
    rw [hEq]
    refine ⟨(integrable_indicator_iff measurableSet_Ico).2 (integrableOn_const ?_), ?_⟩
    · rw [Real.volume_Ico]
      exact ENNReal.ofReal_ne_top
    · rw [integral_indicator_const _ measurableSet_Ico, measureReal_def, Real.volume_Ico,
        sub_zero, ENNReal.toReal_ofReal (neg_nonneg.mpr ht), smul_eq_mul, mul_one, abs_of_nonpos ht]

private theorem integrable_weighted_sq_schwartz (g : 𝓢(ℝ, ℂ)) :
    Integrable (fun t : ℝ ↦ |t| * ‖g t‖ ^ 2) := by
  have hInt : Integrable (fun t : ℝ ↦ |t| * ‖g t‖) := by
    simpa only [Real.norm_eq_abs, pow_one] using g.integrable_pow_mul volume 1
  refine (hInt.const_mul (SchwartzMap.seminorm ℝ 0 0 g)).mono_nonneg
    (continuous_abs.mul (g.continuous.norm.pow 2)).aestronglyMeasurable
    (ae_of_all _ fun t ↦ by positivity) (ae_of_all _ fun t ↦ ?_)
  have hBound : ‖g t‖ ≤ SchwartzMap.seminorm ℝ 0 0 g := SchwartzMap.norm_le_seminorm ℝ g t
  calc
    |t| * ‖g t‖ ^ 2 = ‖g t‖ * (|t| * ‖g t‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hBound (mul_nonneg (abs_nonneg t) (norm_nonneg (g t)))

set_option maxHeartbeats 1200000 in
/-- The squared Hilbert–Schmidt kernel norm of a Schwartz convolution
crossing the two sides of the source floor is its first displacement moment. -/
private theorem memLp_signedHalflineCrossing_schwartz (g : 𝓢(ℝ, ℂ)) :
    let A (p : ℝ × ℝ) : ℂ := g (p.1 - p.2) * (signedCrossing p : ℂ)
    MemLp A 2 (volume.prod volume) ∧
      (∫ p : ℝ × ℝ, ‖A p‖ ^ 2 ∂(volume.prod volume)) = ∫ t : ℝ, |t| * ‖g t‖ ^ 2 := by
  intro A
  let G (p : ℝ × ℝ) : ℝ := ‖g p.1‖ ^ 2 * signedCrossing (p.1 + p.2, p.2) ^ 2
  have hA : Measurable A :=
    (g.continuous.measurable.comp (measurable_fst.sub measurable_snd)).mul
      (Complex.measurable_ofReal.comp measurable_signedCrossing)
  have hGm : Measurable G :=
    (((g.continuous.measurable.comp measurable_fst).norm).pow_const 2).mul
      ((measurable_signedCrossing.comp ((measurable_fst.add measurable_snd).prodMk
        measurable_snd)).pow_const 2)
  have hInner (t : ℝ) : (∫ y : ℝ, G (t, y)) = |t| * ‖g t‖ ^ 2 := by
    change (∫ y : ℝ, ‖g t‖ ^ 2 * signedCrossing (t + y, y) ^ 2) = _
    rw [integral_const_mul, (integrable_sq_signedCrossing_translate t).2, mul_comm]
  have hNonneg (p : ℝ × ℝ) : 0 ≤ G p := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hG : Integrable G (volume.prod volume) := by
    refine (integrable_prod_iff hGm.aestronglyMeasurable).2 ⟨ae_of_all _ fun t ↦ ?_, ?_⟩
    · change Integrable (fun y : ℝ ↦ ‖g t‖ ^ 2 * signedCrossing (t + y, y) ^ 2)
        (volume : Measure ℝ)
      exact (integrable_sq_signedCrossing_translate t).1.const_mul (‖g t‖ ^ 2)
    · have hEq : (fun t : ℝ ↦ ∫ y : ℝ, ‖G (t, y)‖) = fun t ↦ |t| * ‖g t‖ ^ 2 := by
        funext t
        simp_rw [show ∀ y : ℝ, ‖G (t, y)‖ = G (t, y) from
          fun y ↦ Real.norm_of_nonneg (hNonneg (t, y))]
        exact hInner t
      rw [hEq]
      exact integrable_weighted_sq_schwartz g
  have hShift : (fun p : ℝ × ℝ ↦ ‖A p‖ ^ 2) = G ∘ fun p : ℝ × ℝ ↦ (p.1 - p.2, p.2) := by
    funext p
    rcases p with ⟨x, y⟩
    simp only [Function.comp_apply, G, A, sub_add_cancel, norm_mul, mul_pow,
      Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hSub := measurePreserving_sub_prod (volume : Measure ℝ) volume
  refine ⟨(memLp_two_iff_integrable_sq_norm hA.aestronglyMeasurable).2 ?_, ?_⟩
  · rw [hShift]
    exact hSub.integrable_comp_of_integrable hG
  · rw [hShift]
    change (∫ p : ℝ × ℝ, G (p.1 - p.2, p.2) ∂(volume.prod volume)) = _
    have h := integral_map (μ := (volume : Measure ℝ).prod volume)
      hSub.measurable.aemeasurable (f := G) hGm.aestronglyMeasurable
    rw [hSub.map_eq] at h
    rw [← h, integral_prod G hG]
    exact integral_congr_ae (ae_of_all _ hInner)

private theorem memLp_unsignedHalflineCrossing_schwartz (k : 𝓢(ℝ, ℂ)) :
    MemLp (fun p : ℝ × ℝ ↦ if (0 ≤ p.1 ∧ p.2 < 0) ∨ (p.1 < 0 ∧ 0 ≤ p.2)
      then k (p.1 - p.2) else 0) 2 (volume.prod volume) := by
  apply (memLp_signedHalflineCrossing_schwartz k).1.of_le
  · have hCross : MeasurableSet {p : ℝ × ℝ |
        (0 ≤ p.1 ∧ p.2 < 0) ∨ (p.1 < 0 ∧ 0 ≤ p.2)} :=
      ((measurableSet_le measurable_const measurable_fst).inter
        (measurableSet_lt measurable_snd measurable_const)).union
        ((measurableSet_lt measurable_fst measurable_const).inter
          (measurableSet_le measurable_const measurable_snd))
    exact (Measurable.ite hCross
      (k.continuous.measurable.comp (measurable_fst.sub measurable_snd))
      measurable_const).aestronglyMeasurable
  · refine ae_of_all _ fun p ↦ ?_
    by_cases hx : 0 ≤ p.1 <;> by_cases hy : 0 ≤ p.2 <;>
      simp [signedCrossing, upperStep, hx, hy, not_lt_of_ge, lt_of_not_ge]

/-- Paper: Theorem 12.4.1.1, Steps II–III, pp. 515–519.
The spatially observed two-crossing regularization of the relative phase
trace is nuclear for Schwartz displacement kernels. The two crossings
retain the sign of the relative source gate. -/
private theorem exists_schwartz_maskedCrossedConvolution_nuclearTrace
    (g k : 𝓢(ℝ, ℂ)) (m : ℝ → ℂ) (hm : Measurable m) (hmb : ∀ x, ‖m x‖ ≤ 1) :
    let E (x : ℝ) : ℝ := if 0 ≤ x then 1 else 0
    let A (p : ℝ × ℝ) : ℂ := m p.1 * (g (p.1 - p.2) * ((E p.2 - E p.1 : ℝ) : ℂ))
    let B (p : ℝ × ℝ) : ℂ := if (0 ≤ p.1 ∧ p.2 < 0) ∨ (p.1 < 0 ∧ 0 ≤ p.2)
      then k (p.1 - p.2) else 0
    let F (p : ℝ × ℝ) : ℂ := (g (p.1 - p.2) * k (p.2 - p.1)) *
      ((E p.2 - E p.1 : ℝ) : ℂ)
    ∃ a b : Lp ℂ 2 ((volume : Measure ℝ).prod volume),
      (a : ℝ × ℝ → ℂ) =ᵐ[volume.prod volume] A ∧
      (b : ℝ × ℝ → ℂ) =ᵐ[volume.prod volume] B ∧
      Integrable F (volume.prod volume) ∧
      hilbertTrace ⟨(integralKernelOperator volume a).val.comp (integralKernelOperator volume b).val,
        nuclear_hilbertSchmidt_comp _ _⟩ =
        ∫ p, m p.1 * F p ∂(volume.prod volume) := by
  intro E A B F
  let A₀ (p : ℝ × ℝ) : ℂ := g (p.1 - p.2) * (signedCrossing p : ℂ)
  have hA₀ : MemLp A₀ 2 (volume.prod volume) := (memLp_signedHalflineCrossing_schwartz g).1
  have hA : MemLp A 2 (volume.prod volume) := by
    have hm' : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ m p.1) (volume.prod volume) :=
      (hm.comp measurable_fst).aestronglyMeasurable
    refine hA₀.of_le (hm'.mul hA₀.aestronglyMeasurable) (ae_of_all _ fun p ↦ ?_)
    change ‖m p.1 * A₀ p‖ ≤ ‖A₀ p‖
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hmb _)
  have hB : MemLp B 2 (volume.prod volume) := memLp_unsignedHalflineCrossing_schwartz k
  let a := hA.toLp A
  let b := hB.toLp B
  have hSwap := Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
  have hBEq : (fun p : ℝ × ℝ ↦ A₀ p * B p.swap) = F := by
    funext p
    by_cases hx : 0 ≤ p.1 <;> by_cases hy : 0 ≤ p.2 <;>
      simp [A₀, B, F, E, signedCrossing, upperStep, Prod.swap, hx, hy, not_lt_of_ge, lt_of_not_ge,
        mul_assoc, mul_comm (k _)]
  have hInt : Integrable F (volume.prod volume) := by
    rw [← hBEq]
    exact hA₀.integrable_mul (hB.comp_measurePreserving hSwap)
  have hEq : (fun p : ℝ × ℝ ↦ a p * b p.swap) =ᵐ[volume.prod volume]
      (fun p ↦ m p.1 * F p) := by
    filter_upwards [hA.coeFn_toLp, hSwap.quasiMeasurePreserving.ae_eq_comp hB.coeFn_toLp]
      with p hp hbp
    rw [hp, show b p.swap = B p.swap from hbp]
    change (m p.1 * A₀ p) * B p.swap = m p.1 * F p
    rw [mul_assoc, congrFun hBEq p]
  exact ⟨a, b, hA.coeFn_toLp, hB.coeFn_toLp, hInt,
    (hilbertTrace_integralKernelOperator_comp_of_hilbertSchmidt volume a b).trans (integral_congr_ae hEq)⟩

open Filter in
open scoped Topology in
/-- Paper: Theorem 12.4.1.1, Steps II–III, pp. 515–519.
Reconstruction: Exhausting bounded spatial masks in the centered physical
coordinate recover the signed displacement moment of the fixed Schwartz
crossings. The witnesses retain the masked kernels at each stage. -/
private theorem exists_schwartz_maskedCrossedConvolution_nuclearTrace_tendsto
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (g k : 𝓢(ℝ, ℂ)) (m : ι → ℝ → ℂ) (hm : ∀ i, Measurable (m i))
    (hmb : ∀ i x, ‖m i x‖ ≤ 1)
    (hOne : ∀ x, Tendsto (fun i ↦ m i x) l (𝓝 1)) :
    let E (x : ℝ) : ℝ := if 0 ≤ x then 1 else 0
    ∃ a b : ι → Lp ℂ 2 ((volume : Measure ℝ).prod volume),
      (∀ i, (a i : ℝ × ℝ → ℂ) =ᵐ[volume.prod volume]
        fun p ↦ m i p.1 * (g (p.1 - p.2) * ((E p.2 - E p.1 : ℝ) : ℂ))) ∧
      (∀ i, (b i : ℝ × ℝ → ℂ) =ᵐ[volume.prod volume]
        fun p ↦ if (0 ≤ p.1 ∧ p.2 < 0) ∨ (p.1 < 0 ∧ 0 ≤ p.2)
          then k (p.1 - p.2) else 0) ∧
      Tendsto (fun i ↦ hilbertTrace
        ⟨(integralKernelOperator volume (a i)).val.comp (integralKernelOperator volume (b i)).val,
          nuclear_hilbertSchmidt_comp _ _⟩) l (𝓝 (-∫ t : ℝ, (t : ℂ) * (g t * k (-t)))) := by
  intro E
  let F (p : ℝ × ℝ) : ℂ := (g (p.1 - p.2) * k (p.2 - p.1)) *
    ((E p.2 - E p.1 : ℝ) : ℂ)
  choose a b ha hb _ htrace using fun i ↦
    exists_schwartz_maskedCrossedConvolution_nuclearTrace g k (m i) (hm i) (hmb i)
  obtain ⟨_, _, _, _, hI, _⟩ := exists_schwartz_maskedCrossedConvolution_nuclearTrace
    g k (fun _ ↦ 1) measurable_const (fun _ ↦ by simp)
  have hF : Integrable F (volume.prod volume) := hI
  have hConv : Tendsto (fun i ↦ ∫ p, m i p.1 * F p ∂(volume.prod volume))
      l (𝓝 (∫ p, F p ∂(volume.prod volume))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun p ↦ ‖F p‖)
      (Eventually.of_forall fun i ↦ ((hm i).comp measurable_fst).aestronglyMeasurable.mul
        hF.aestronglyMeasurable)
      (Eventually.of_forall fun i ↦ ae_of_all _ fun p ↦ ?_) hF.norm
      (ae_of_all _ fun p ↦ ?_)
    · rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hmb _ _)
    · simpa only [one_mul] using (hOne p.1).mul (tendsto_const_nhds (x := F p))
  have hIntegral : (∫ p, F p ∂(volume.prod volume)) =
      -∫ t : ℝ, (t : ℂ) * (g t * k (-t)) := by
    have hPair := integral_prod_upperHalfline_crossing (fun t ↦ g t * k (-t))
    simpa only [F, E, neg_sub] using hPair (by simpa only [F, E, neg_sub] using hF)
  rw [hIntegral] at hConv
  exact ⟨a, b, ha, hb, hConv.congr fun i ↦ (htrace i).symm⟩


open scoped FourierTransform LineDeriv

/-- In the Fourier convention with phase `exp (−2π i x ξ)`, the signed
physical displacement moment equals the differentiated multiplier pairing. -/
private theorem signedSchwartzDisplacement_eq_fourierDerivative (g k : 𝓢(ℝ, ℂ)) :
    (-∫ t : ℝ, (t : ℂ) * (g t * k (-t))) =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        ∫ ξ : ℝ, deriv ((𝓕 g : 𝓢(ℝ, ℂ)) : ℝ → ℂ) ξ * 𝓕 k ξ := by
  let w := SchwartzMap.smulLeftCLM ℂ (fun t : ℝ ↦ t) g
  have hId : Function.HasTemperateGrowth (fun t : ℝ ↦ t) :=
    (ContinuousLinearMap.id ℝ ℝ).hasTemperateGrowth
  have hw (t : ℝ) : w t = (t : ℂ) * g t := by
    exact (SchwartzMap.smulLeftCLM_apply_apply hId g t).trans (RCLike.real_smul_eq_coe_mul t (g t))
  have hFourier2 (t : ℝ) : 𝓕 (𝓕 k) t = k (-t) := by
    have h := congrArg (fun h : 𝓢(ℝ, ℂ) ↦ h (-t)) (FourierTransform.fourierInv_fourier_eq (F := 𝓢(ℝ, ℂ)) k)
    change (𝓕⁻ (𝓕 k)) (-t) = k (-t) at h
    rw [SchwartzMap.fourierInv_apply_eq] at h
    change 𝓕 (𝓕 k) (-(-t)) = k (-t) at h
    simpa only [neg_neg] using h
  have hInner : (fun t : ℝ ↦ inner ℝ t (1 : ℝ)) = fun t ↦ t := by
    funext t
    simp
  let c : ℂ := 2 * (Real.pi : ℂ) * Complex.I
  have hc : c ≠ 0 := by
    dsimp [c]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hDeriv (ξ : ℝ) : deriv ((𝓕 g : 𝓢(ℝ, ℂ)) : ℝ → ℂ) ξ = -c * 𝓕 w ξ := by
    have h := SchwartzMap.lineDerivOp_fourier_eq g (1 : ℝ)
    rw [hInner] at h
    have hξ := congrArg (fun f : 𝓢(ℝ, ℂ) ↦ f ξ) h
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, fderiv_apply_one_eq_deriv] at hξ
    simpa [w, c, FourierTransform.fourier_smul, smul_eq_mul] using hξ
  calc
    _ = -(∫ t : ℝ, w t * 𝓕 (𝓕 k) t) := by
      congr 1
      apply integral_congr_ae (ae_of_all _ fun t ↦ ?_)
      rw [hw, hFourier2, mul_assoc]
    _ = -(∫ ξ : ℝ, 𝓕 w ξ * 𝓕 k ξ) := by
      rw [SchwartzMap.integral_fourier_mul_eq]
    _ = _ := by
      change -(∫ ξ : ℝ, 𝓕 w ξ * 𝓕 k ξ) =
        c⁻¹ * ∫ ξ : ℝ, deriv ((𝓕 g : 𝓢(ℝ, ℂ)) : ℝ → ℂ) ξ * 𝓕 k ξ
      rw [← integral_const_mul, ← integral_neg]
      apply integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
      rw [hDeriv]
      field_simp [hc]


open Filter IsDedekindDomain NumberField Set
open scoped NNReal Topology FourierTransform

/-- Bounded frequency regularizers tending pointwise to one can be removed
from the Fourier derivative pairing of the reflected phase. -/
private theorem tendsto_integral_schwartzDeriv_mul_regularizers
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (f : 𝓢(ℝ, ℂ)) (q : ℝ → ℂ) (hq : Measurable q) (hq₁ : ∀ x, ‖q x‖ ≤ 1)
    (η : ι → 𝓢(ℝ, ℂ)) (hη₁ : ∀ i x, ‖η i x‖ ≤ 1)
    (hη : ∀ x, Tendsto (fun i ↦ η i x) l (𝓝 1)) :
    Tendsto (fun i ↦ ∫ x : ℝ, deriv f x * (star (q x) * η i x)) l
      (𝓝 (∫ x : ℝ, deriv f x * star (q x))) := by
  let d : 𝓢(ℝ, ℂ) := SchwartzMap.derivCLM ℂ ℂ f
  have hd (x : ℝ) : d x = deriv f x := SchwartzMap.derivCLM_apply ℂ f x
  have hstar : Measurable (fun x ↦ star (q x)) :=
    (continuous_star : Continuous (star : ℂ → ℂ)).measurable.comp hq
  simp_rw [← hd]
  refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ ‖d x‖)
    (.of_forall fun i ↦ (d.continuous.measurable.mul (hstar.mul (η i).continuous.measurable)).aestronglyMeasurable)
    (.of_forall fun i ↦ ae_of_all _ fun x ↦ ?_) d.integrable.norm
    (ae_of_all _ fun x ↦ ?_)
  · rw [norm_mul, norm_mul, norm_star]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (by calc
        ‖q x‖ * ‖η i x‖ ≤ 1 * ‖η i x‖ :=
          mul_le_mul_of_nonneg_right (hq₁ x) (norm_nonneg _)
        _ ≤ 1 := by simpa only [one_mul] using hη₁ i x)
  · simpa only [mul_one] using (hη x).const_mul (star (q x)) |>.const_mul (d x)

private theorem integral_deriv_schwartz_eq_zero (f : 𝓢(ℝ, ℂ)) :
    (∫ x : ℝ, deriv f x) = 0 := by
  have hd : Integrable (deriv (f : ℝ → ℂ)) :=
    (SchwartzMap.derivCLM ℂ ℂ f).integrable
  have h := congrFun (Real.fourier_deriv f.integrable f.differentiable hd) (0 : ℝ)
  rw [Real.fourier_eq] at h
  simpa using h

/-- For a unit phase, the derivative of the Schwartz product yields just the
logarithmic phase derivative after integration. -/
private theorem integral_deriv_phaseProduct_mul_star
    (q : ℝ → ℂ) (hq : Differentiable ℝ q) (hq₁ : ∀ x, ‖q x‖ = 1)
    (f g : 𝓢(ℝ, ℂ)) (hg : (g : ℝ → ℂ) = fun x ↦ q x * f x) :
    (∫ x : ℝ, deriv g x * star (q x)) =
      ∫ x : ℝ, f x * (deriv q x * star (q x)) := by
  have hsplit (x : ℝ) : deriv g x * star (q x) =
      f x * (deriv q x * star (q x)) + deriv f x := by
    have hOne : q x * star (q x) = 1 := by
      change q x * (starRingEnd ℂ) (q x) = 1
      rw [Complex.mul_conj', hq₁ x]
      norm_num
    rw [hg]
    change deriv (q * (f : ℝ → ℂ)) x * star (q x) = _
    rw [deriv_mul (hq x) f.differentiableAt, add_mul]
    calc
      _ = f x * (deriv q x * star (q x)) + deriv f x * (q x * star (q x)) := by ring
      _ = _ := by rw [hOne, mul_one]
  have hd : Integrable (deriv (f : ℝ → ℂ)) := (SchwartzMap.derivCLM ℂ ℂ f).integrable
  have hLeft : Integrable (fun x ↦ deriv g x * star (q x)) :=
    (SchwartzMap.derivCLM ℂ ℂ g).integrable.mul_bdd
      hq.continuous.star.aestronglyMeasurable (ae_of_all _ fun x ↦ by rw [norm_star, hq₁])
  have hRight : Integrable (fun x ↦ f x * (deriv q x * star (q x))) := by
    refine (hLeft.sub hd).congr (ae_of_all _ fun x ↦ ?_)
    change deriv g x * star (q x) - deriv f x = _
    rw [hsplit, add_sub_cancel_right]
  simp_rw [hsplit]
  rw [integral_add hRight hd, integral_deriv_schwartz_eq_zero, add_zero]

variable {F : Type*} [Field F] [NumberField F]
  {S : Finset (HeightOneSpectrum (𝓞 F))}

local notation "Jₛ" => SIdeleQuotient F S

set_option quotPrecheck false

local notation "chart(" χ ")" =>
  quasiCharacterNormTwist (G := Jₛ) (sIdeleQuotientNorm F S)
    (IsProperMap.continuous (isProperMap_sIdeleQuotientNorm F S))
    (ContinuousMonoidHom.comp
      (⟨Circle.coeHom, continuous_subtype_val⟩ : Circle →ₜ* ℂ) χ)
local notation "Phase(" χ ")" => fun ξ : ℝ ↦
  sLocalRhoFactor (chart(χ) (sLocalRadialThetaCriticalParameter ξ))

set_option maxHeartbeats 1200000 in
private theorem sLocal_intrinsicPhase_hasTemperateGrowth (χ : PontryaginDual Jₛ) :
    (Phase(χ)).HasTemperateGrowth := by
  have hz (ξ : ℝ) : sLocalRadialThetaCriticalParameter ξ =
      (1 / 2 : ℂ) + (ξ : ℂ) * (((-2 * Real.pi : ℝ) : ℂ) * Complex.I) := by
    unfold sLocalRadialThetaCriticalParameter
    push_cast
    ring
  have ht := sLocalRhoFactor_hasTemperateGrowth_criticalLine χ (-2 * Real.pi)
  change Function.HasTemperateGrowth
    (fun ξ : ℝ ↦ sLocalRhoFactor
      (chart(χ) ((1 / 2 : ℂ) + (ξ : ℂ) * (((-2 * Real.pi : ℝ) : ℂ) * Complex.I)))) at ht
  simpa only [hz] using ht

set_option maxHeartbeats 1200000 in
/-- Paper: Theorem 12.4.1.1, Steps II–III, pp. 515–519.
Reconstruction: The two physical crossings for the regularized S-local
Tate phase yield the differentiated phase pairing as the centered aperture
exhausts the real line. The frequency regularizer is held fixed. -/
theorem exists_sLocal_regularizedPhaseCrossing_nuclearTrace_tendsto
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (χ : PontryaginDual Jₛ) (h η : 𝓢(ℝ, ℂ))
    (m : ι → ℝ → ℂ) (hm : ∀ i, Measurable (m i))
    (hmb : ∀ i x, ‖m i x‖ ≤ 1)
    (hOne : ∀ x, Tendsto (fun i ↦ m i x) l (𝓝 1)) :
    let phase := Phase(χ)
    let g : 𝓢(ℝ, ℂ) := 𝓕⁻ (SchwartzMap.smulLeftCLM ℂ phase (𝓕 h))
    let k : 𝓢(ℝ, ℂ) := 𝓕⁻ (SchwartzMap.smulLeftCLM ℂ (fun ξ ↦ star (phase ξ)) η)
    let E (x : ℝ) : ℝ := if 0 ≤ x then 1 else 0
    ∃ a b : ι → Lp ℂ 2 ((volume : Measure ℝ).prod volume),
      (∀ i, (a i : ℝ × ℝ → ℂ) =ᵐ[volume.prod volume]
        fun p ↦ m i p.1 * (g (p.1 - p.2) * ((E p.2 - E p.1 : ℝ) : ℂ))) ∧
      (∀ i, (b i : ℝ × ℝ → ℂ) =ᵐ[volume.prod volume]
        fun p ↦ if (0 ≤ p.1 ∧ p.2 < 0) ∨ (p.1 < 0 ∧ 0 ≤ p.2)
          then k (p.1 - p.2) else 0) ∧
      Tendsto (fun i ↦ hilbertTrace
        ⟨(integralKernelOperator volume (a i)).val.comp (integralKernelOperator volume (b i)).val,
          nuclear_hilbertSchmidt_comp _ _⟩) l
        (𝓝 ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          ∫ ξ : ℝ, deriv (fun t : ℝ ↦ phase t * 𝓕 h t) ξ * (star (phase ξ) * η ξ))) := by
  intro phase g k E
  have hphase : phase.HasTemperateGrowth := sLocal_intrinsicPhase_hasTemperateGrowth χ
  have hStar : (fun ξ ↦ star (phase ξ)).HasTemperateGrowth :=
    Complex.conjCLE.hasTemperateGrowth.comp hphase
  have hFourierG : ((𝓕 g : 𝓢(ℝ, ℂ)) : ℝ → ℂ) = fun ξ : ℝ ↦ phase ξ * 𝓕 h ξ := by
    funext ξ
    change 𝓕 (𝓕⁻ (SchwartzMap.smulLeftCLM ℂ phase (𝓕 h))) ξ = _
    rw [FourierTransform.fourier_fourierInv_eq (F := 𝓢(ℝ, ℂ)),
      SchwartzMap.smulLeftCLM_apply_apply hphase,
      smul_eq_mul]
  have hFourierK (ξ : ℝ) : 𝓕 k ξ = star (phase ξ) * η ξ := by
    change 𝓕 (𝓕⁻ (SchwartzMap.smulLeftCLM ℂ (fun ξ ↦ star (phase ξ)) η)) ξ = _
    rw [FourierTransform.fourier_fourierInv_eq (F := 𝓢(ℝ, ℂ)),
      SchwartzMap.smulLeftCLM_apply_apply hStar,
      smul_eq_mul]
  obtain ⟨a, b, ha, hb, hLim⟩ :=
    exists_schwartz_maskedCrossedConvolution_nuclearTrace_tendsto g k m hm hmb hOne
  have hMoment := signedSchwartzDisplacement_eq_fourierDerivative g k
  simp_rw [hFourierG, hFourierK] at hMoment
  rw [hMoment] at hLim
  exact ⟨a, b, ha, hb, hLim⟩

/-- Paper: Theorem 12.4.1.1, Steps II–III, pp. 515–519.
Reconstruction: Removing bounded frequency regularizers from the intrinsic
phase pairing gives the logarithmic derivative of the S-local Tate factor. -/
theorem tendsto_sLocal_regularizedPhaseDerivative
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (χ : PontryaginDual Jₛ) (h : 𝓢(ℝ, ℂ)) (η : ι → 𝓢(ℝ, ℂ))
    (hη₁ : ∀ i x, ‖η i x‖ ≤ 1)
    (hη : ∀ x, Tendsto (fun i ↦ η i x) l (𝓝 1)) :
    let phase := Phase(χ)
    let hFourier : 𝓢(ℝ, ℂ) := 𝓕 h
    Tendsto (fun i ↦ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      ∫ ξ : ℝ, deriv (fun t : ℝ ↦ phase t * hFourier t) ξ * (star (phase ξ) * η i ξ)) l
      (𝓝 ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        ∫ ξ : ℝ, hFourier ξ * (deriv phase ξ * star (phase ξ)))) := by
  intro phase hFourier
  have hphase : phase.HasTemperateGrowth := sLocal_intrinsicPhase_hasTemperateGrowth χ
  have hm (ξ : ℝ) : ‖phase ξ‖ = 1 := by
    have hz : (sLocalRadialThetaCriticalParameter ξ).re = 1 / 2 := by
      norm_num [sLocalRadialThetaCriticalParameter, Complex.sub_re, Complex.mul_re]
    exact sLocalRhoFactor_norm_criticalLine χ _ hz
  let f : 𝓢(ℝ, ℂ) := SchwartzMap.smulLeftCLM ℂ phase hFourier
  have hf : (f : ℝ → ℂ) = fun x ↦ phase x * hFourier x := by
    funext x
    exact (SchwartzMap.smulLeftCLM_apply_apply hphase _ _).trans (smul_eq_mul _ _)
  have hPair := integral_deriv_phaseProduct_mul_star phase
    (hphase.1.differentiable (by simp)) hm hFourier f hf
  have hLim := (tendsto_integral_schwartzDeriv_mul_regularizers f phase
    hphase.1.continuous.measurable (fun x ↦ (hm x).le) η hη₁ hη).const_mul
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹
  rw [hPair, hf] at hLim
  exact hLim

open scoped FourierTransform

private theorem integral_signedCrossing_translate_cexp (r : ℝ) (c : ℂ) (hc : c ≠ 0) :
    (∫ y : ℝ, (signedCrossing (r + y, y) : ℂ) * Complex.exp (c * y)) =
      (Complex.exp (c * (-r : ℝ)) - 1) / c := by
  have hShift (y : ℝ) : 0 ≤ r + y ↔ -r ≤ y := by constructor <;> intro hy <;> linarith
  rcases le_total 0 r with hr | hr
  · have hEq : (fun y : ℝ ↦ (signedCrossing (r + y, y) : ℂ) * Complex.exp (c * y)) =
        (Ico (-r) 0).indicator (fun y ↦ -Complex.exp (c * y)) := by
      funext y
      by_cases hy : 0 ≤ y
      · have hy' : -r ≤ y := by linarith
        simp [signedCrossing, upperStep, hShift, hy, hy', not_lt_of_ge hy]
      · by_cases hy' : -r ≤ y <;>
          simp [signedCrossing, upperStep, hShift, hy, hy', lt_of_not_ge hy]
    rw [hEq, integral_indicator measurableSet_Ico, integral_neg, integral_Ico_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (neg_nonpos.mpr hr), integral_exp_mul_complex hc]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    ring
  · have hEq : (fun y : ℝ ↦ (signedCrossing (r + y, y) : ℂ) * Complex.exp (c * y)) =
        (Ico 0 (-r)).indicator (fun y ↦ Complex.exp (c * y)) := by
      funext y
      by_cases hy : -r ≤ y
      · have hy' : 0 ≤ y := by linarith
        simp [signedCrossing, upperStep, hShift, hy, hy', not_lt_of_ge hy]
      · by_cases hy' : 0 ≤ y <;>
          simp [signedCrossing, upperStep, hShift, hy, hy', lt_of_not_ge hy]
    rw [hEq, integral_indicator measurableSet_Ico, integral_Ico_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (neg_nonneg.mpr hr), integral_exp_mul_complex hc]
    simp

set_option maxHeartbeats 600000 in
private theorem integrable_signedHalflineCrossing_schwartz (g : 𝓢(ℝ, ℂ)) :
    Integrable (fun p : ℝ × ℝ ↦ g (p.1 - p.2) * (signedCrossing p : ℂ))
      ((volume : Measure ℝ).prod volume) := by
  let K (p : ℝ × ℝ) : ℂ := g (p.1 - p.2) * (signedCrossing p : ℂ)
  have hK : AEStronglyMeasurable K ((volume : Measure ℝ).prod volume) :=
    ((g.continuous.measurable.comp (measurable_fst.sub measurable_snd)).mul
      (Complex.measurable_ofReal.comp measurable_signedCrossing)).aestronglyMeasurable
  let hAdd := measurePreserving_add_prod (volume : Measure ℝ) volume
  apply (hAdd.integrable_comp hK).mp
  apply (integrable_norm_iff (hK.comp_measurePreserving hAdd)).mp
  let J (p : ℝ × ℝ) : ℝ := ‖g p.1‖ * signedCrossing (p.1 + p.2, p.2) ^ 2
  have hJmeas : AEStronglyMeasurable J ((volume : Measure ℝ).prod volume) :=
    (g.continuous.norm.measurable.comp measurable_fst).aestronglyMeasurable.mul
      ((measurable_signedCrossing.comp ((measurable_fst.add measurable_snd).prodMk
        measurable_snd)).aestronglyMeasurable.pow 2)
  have hJ : Integrable J ((volume : Measure ℝ).prod volume) := by
    refine (integrable_prod_iff hJmeas).2 ⟨?_, ?_⟩
    · exact ae_of_all _ fun r ↦ (integrable_sq_signedCrossing_translate r).1.const_mul ‖g r‖
    · have hNorm (r : ℝ) : (∫ y : ℝ, ‖J (r, y)‖) = ‖g r‖ * |r| := by
        simp_rw [show ∀ y : ℝ, ‖J (r, y)‖ = J (r, y) from
          fun y ↦ Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (sq_nonneg _))]
        change (∫ y : ℝ, ‖g r‖ * signedCrossing (r + y, y) ^ 2) = _
        rw [integral_const_mul, (integrable_sq_signedCrossing_translate r).2]
      simp_rw [hNorm]
      simpa only [Real.norm_eq_abs, pow_one, mul_comm] using g.integrable_pow_mul volume 1
  refine hJ.congr (ae_of_all _ fun ⟨r, y⟩ ↦ ?_)
  have hCross : |signedCrossing (r + y, y)| = signedCrossing (r + y, y) ^ 2 := by
    by_cases h₁ : 0 ≤ y <;> by_cases h₂ : 0 ≤ r + y <;> simp [signedCrossing, upperStep, h₁, h₂]
  simp [J, K, Function.comp_apply, Complex.norm_real, Real.norm_eq_abs, hCross]

/-- The mixed Fourier integral of the centered signed half-line crossing of a
Schwartz convolution is its Fourier divided difference away from the diagonal.
The output variable has negative sign and the input variable positive sign. -/
theorem integral_flatSchwartz_halfline_commutator_mixedFourier_of_ne
    (g : 𝓢(ℝ, ℂ)) (ξ η : ℝ) (hξ : ξ ≠ η) :
    let e (x : ℝ) : ℝ := if 0 ≤ x then 1 else 0
    let α : ℂ := 2 * (Real.pi : ℂ) * Complex.I
    (∫ p : ℝ × ℝ, g (p.1 - p.2) * ((e p.2 - e p.1 : ℝ) : ℂ) *
      Complex.exp (-α * (ξ * p.1 - η * p.2)) ∂((volume : Measure ℝ).prod volume)) =
      ((𝓕 g : 𝓢(ℝ, ℂ)) ξ - (𝓕 g : 𝓢(ℝ, ℂ)) η) / (α * (ξ - η : ℝ)) := by
  intro e α
  let ν : Measure (ℝ × ℝ) := (volume : Measure ℝ).prod volume
  let c : ℂ := -α * (ξ - η : ℝ)
  have hα : α ≠ 0 := by
    change 2 * (Real.pi : ℂ) * Complex.I ≠ 0
    exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hc : c ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hα)
    (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hξ))
  let F (p : ℝ × ℝ) : ℂ := g (p.1 - p.2) * (signedCrossing p : ℂ) *
    Complex.exp (-α * (ξ * p.1 - η * p.2))
  let G (p : ℝ × ℝ) : ℂ := F (p.1 + p.2, p.2)
  let hAdd := measurePreserving_add_prod (volume : Measure ℝ) volume
  let osc (p : ℝ × ℝ) := Complex.exp (-α * (ξ * p.1 - η * p.2))
  have hOsc : Continuous osc := by
    unfold osc
    fun_prop
  have heUnit (t : ℝ) : ‖Complex.exp (-α * (t : ℂ))‖ = 1 := by
    rw [Complex.norm_exp, show (-α * (t : ℂ)).re = 0 by
      simp [α, Complex.mul_re, Complex.mul_im], Real.exp_zero]
  have hF : Integrable F ν := by
    apply (integrable_signedHalflineCrossing_schwartz g).mul_bdd hOsc.aestronglyMeasurable
    exact ae_of_all _ fun p ↦ by
      change ‖Complex.exp (-α * (ξ * p.1 - η * p.2))‖ ≤ 1
      have h := heUnit (ξ * p.1 - η * p.2)
      push_cast at h
      rw [h]
  have hG : Integrable G ν := hAdd.integrable_comp_of_integrable hF
  have hMap : (∫ p, F p ∂ν) = ∫ p, G p ∂ν := by
    have hm : AEStronglyMeasurable F (ν.map (fun p ↦ (p.1 + p.2, p.2))) := by
      rw [hAdd.map_eq]
      exact hF.aestronglyMeasurable
    have h := integral_map (μ := ν) hAdd.measurable.aemeasurable (f := F) hm
    rw [hAdd.map_eq] at h
    exact h
  have hSplit (r y : ℝ) : G (r, y) =
      (g r * Complex.exp (-α * (ξ : ℂ) * r)) *
        ((signedCrossing (r + y, y) : ℂ) * Complex.exp (c * y)) := by
    have hExp : Complex.exp (-α * (ξ * (r + y) - η * y)) =
        Complex.exp (-α * (ξ : ℂ) * r) * Complex.exp (c * y) := by
      rw [← Complex.exp_add]
      congr 1
      dsimp [c]
      push_cast
      ring
    simp only [G, F, add_sub_cancel_right]
    push_cast
    rw [hExp]
    ring
  have hFreq (w : ℝ) : Integrable (fun r : ℝ ↦ Complex.exp (-α * (w : ℂ) * r) * g r) := by
    apply (g.integrable (μ := volume)).norm.mono' (by fun_prop)
    exact ae_of_all _ fun r ↦ by
      rw [norm_mul, Complex.norm_exp, show (-α * (w : ℂ) * r).re = 0 by
        simp [α, Complex.mul_re, Complex.mul_im], Real.exp_zero, one_mul]
  have hFourier (w : ℝ) : (∫ r : ℝ, Complex.exp (-α * (w : ℂ) * r) * g r) =
      (𝓕 g : 𝓢(ℝ, ℂ)) w := by
    change (∫ r : ℝ, Complex.exp (-α * (w : ℂ) * r) * g r) = 𝓕 (g : ℝ → ℂ) w
    rw [Real.fourier_real_eq_integral_exp_smul]
    apply integral_congr_ae (ae_of_all _ fun r ↦ ?_)
    rw [smul_eq_mul]
    congr 2
    dsimp [α]
    push_cast
    ring
  change (∫ p, F p ∂ν) = _
  rw [hMap, integral_prod G hG]
  simp_rw [hSplit, integral_const_mul, integral_signedCrossing_translate_cexp _ _ hc]
  calc
    _ = ∫ r : ℝ,
        (Complex.exp (-α * (ξ : ℂ) * r) * g r -
          Complex.exp (-α * (η : ℂ) * r) * g r) / (α * (ξ - η : ℝ)) := by
      apply integral_congr_ae (ae_of_all _ fun r ↦ ?_)
      let u := Complex.exp (c * (-r : ℝ))
      have he : Complex.exp (-α * (ξ : ℂ) * r) * u =
          Complex.exp (-α * (η : ℂ) * r) := by
        dsimp [u]
        rw [← Complex.exp_add]
        congr 1
        dsimp [c]
        push_cast
        ring
      have hc' : c = -(α * (ξ - η : ℝ)) := by simp [c, neg_mul]
      change g r * Complex.exp (-α * (ξ : ℂ) * r) * ((u - 1) / c) = _
      rw [hc', div_neg, ← neg_div, ← mul_div_assoc]
      congr 1
      calc
        _ = g r * Complex.exp (-α * (ξ : ℂ) * r) -
            g r * (Complex.exp (-α * (ξ : ℂ) * r) * u) := by ring
        _ = _ := by rw [he]; ring
    _ = _ := by rw [integral_div, integral_sub (hFreq ξ) (hFreq η), hFourier, hFourier]

open Filter
open scoped FourierTransform

local notation "MixedFlatH" => Lp ℂ 2 (volume : Measure ℝ)
local notation "MixedMeasure" => ((volume : Measure ℝ).prod volume)

private def kernelFourierOsc (ξ x : ℝ) : ℂ :=
  Complex.exp ((↑(-2 * Real.pi * x * ξ) : ℂ) * Complex.I)

private theorem norm_kernelFourierOsc (ξ x : ℝ) : ‖kernelFourierOsc ξ x‖ = 1 := by
  simp [kernelFourierOsc, Complex.norm_exp, Complex.mul_re]

private theorem inverseSchwartz_eq_integral_kernelFourierOsc (f : 𝓢(ℝ, ℂ)) (y : ℝ) :
    (𝓕⁻ f : 𝓢(ℝ, ℂ)) y = ∫ η : ℝ, kernelFourierOsc (-y) η * f η := by
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul]
  simp only [kernelFourierOsc, smul_eq_mul]

private def mixedFourierKernel (K : ℝ × ℝ → ℂ) (q : ℝ × ℝ) : ℂ :=
  ∫ p, K p * kernelFourierOsc q.1 p.1 * kernelFourierOsc (-p.2) q.2 ∂MixedMeasure

private theorem integralKernelOperator_toLp_apply {K : ℝ × ℝ → ℂ}
    (hK : MemLp K 2 MixedMeasure) (f : 𝓢(ℝ, ℂ)) :
    ∀ᵐ x ∂(volume : Measure ℝ),
      (integralKernelOperator volume (hK.toLp K)).val (f.toLp 2) x =
        ∫ y, K (x, y) * f y := by
  filter_upwards [integralKernelOperator_apply volume (hK.toLp K) (f.toLp 2),
    Measure.ae_ae_of_ae_prod hK.coeFn_toLp] with x hx hKx
  rw [hx.2]
  apply integral_congr_ae
  filter_upwards [hKx, SchwartzMap.coeFn_toLp f 2] with y hy hf
  rw [hy, hf]

private theorem fourier_integralKernel_row {K : ℝ × ℝ → ℂ}
    (hK : Integrable K MixedMeasure) (f : 𝓢(ℝ, ℂ)) (ξ : ℝ) :
    𝓕 (fun x : ℝ ↦ ∫ y : ℝ, K (x, y) * (𝓕⁻ f : 𝓢(ℝ, ℂ)) y) ξ =
      ∫ η : ℝ, mixedFourierKernel K (ξ, η) * f η := by
  let G (q : (ℝ × ℝ) × ℝ) : ℂ := K q.1 * kernelFourierOsc ξ q.1.1 *
    kernelFourierOsc (-q.1.2) q.2 * f q.2
  have hOsc₁ : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ kernelFourierOsc ξ q.1.1) := by
    unfold kernelFourierOsc
    fun_prop
  have hOsc₂ : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ kernelFourierOsc (-q.1.2) q.2) := by
    unfold kernelFourierOsc
    fun_prop
  have hGmeas : AEStronglyMeasurable G ((MixedMeasure).prod volume) :=
    ((hK.aestronglyMeasurable.comp_fst.mul hOsc₁.aestronglyMeasurable).mul
      hOsc₂.aestronglyMeasurable).mul
      ((f.continuous.comp continuous_snd).aestronglyMeasurable)
  have hG : Integrable G ((MixedMeasure).prod volume) := by
    refine (hK.norm.mul_prod (f.integrable (μ := volume)).norm).mono' hGmeas
      (ae_of_all _ fun q ↦ ?_)
    simp [G, norm_kernelFourierOsc]
  let J (p : ℝ × ℝ) : ℂ := K p * kernelFourierOsc ξ p.1 * (𝓕⁻ f : 𝓢(ℝ, ℂ)) p.2
  have hJ_eq (p : ℝ × ℝ) : J p = ∫ η : ℝ, G (p, η) := by
    simp only [J, G, inverseSchwartz_eq_integral_kernelFourierOsc, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun η ↦ (mul_assoc _ _ _).symm)
  have hJ : Integrable J MixedMeasure :=
    hG.integral_prod_left.congr (ae_of_all _ fun p ↦ (hJ_eq p).symm)
  rw [Real.fourier_real_eq_integral_exp_smul]
  calc
    _ = ∫ x : ℝ, ∫ y : ℝ, J (x, y) := by
      apply integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      rw [smul_eq_mul, ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun y ↦ by
        dsimp only [J, kernelFourierOsc]
        ring)
    _ = ∫ p, J p ∂MixedMeasure := (integral_prod J hJ).symm
    _ = ∫ η : ℝ, ∫ p, G (p, η) ∂MixedMeasure := by
      simp_rw [hJ_eq]
      rw [← integral_prod G hG, integral_prod_symm G hG]
    _ = _ := by
      apply integral_congr_ae (ae_of_all _ fun η ↦ ?_)
      exact integral_mul_const (f η)
        (fun p : ℝ × ℝ ↦ K p * kernelFourierOsc ξ p.1 * kernelFourierOsc (-p.2) η)

private theorem fourier_conj_integralKernelOperator {K : ℝ × ℝ → ℂ}
    (hK : MemLp K 2 MixedMeasure) (hKi : Integrable K MixedMeasure)
    (hKm : MemLp (mixedFourierKernel K) 2 MixedMeasure) :
    let F := (Lp.fourierTransformₗᵢ ℝ ℂ).toLinearIsometry.toContinuousLinearMap
    let Fi := (Lp.fourierTransformₗᵢ ℝ ℂ).symm.toLinearIsometry.toContinuousLinearMap
    F.comp ((integralKernelOperator volume (hK.toLp K)).val.comp Fi) =
      (integralKernelOperator volume (hKm.toLp (mixedFourierKernel K))).val := by
  intro F Fi
  let A := (integralKernelOperator volume (hK.toLp K)).val
  let B := (integralKernelOperator volume (hKm.toLp (mixedFourierKernel K))).val
  have hCore (f : 𝓢(ℝ, ℂ)) : (F.comp (A.comp Fi)) (f.toLp 2) = B (f.toLp 2) := by
    let u : 𝓢(ℝ, ℂ) := 𝓕⁻ f
    have hu : Fi (f.toLp 2) = u.toLp 2 := SchwartzMap.toLp_fourierInv_eq f
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hu]
    have hRow := integralKernelOperator_toLp_apply hK u
    have hInt : Integrable (fun p : ℝ × ℝ ↦ K p * u p.2) MixedMeasure :=
      hKi.mul_bdd (u.continuous.measurable.comp measurable_snd).aestronglyMeasurable
        (ae_of_all _ fun p ↦ SchwartzMap.norm_le_seminorm ℝ u p.2)
    have hAint : Integrable ((A (u.toLp 2)) : ℝ → ℂ) :=
      hInt.integral_prod_left.congr (Filter.EventuallyEq.symm hRow)
    apply Lp.ext
    filter_upwards [fourier_L2_coeFn_of_integrable _ hAint,
      integralKernelOperator_toLp_apply hKm f] with ξ hF hB
    change (𝓕 (A (u.toLp 2)) : MixedFlatH) ξ = _
    rw [hF, Real.fourier_congr_ae hRow, fourier_integralKernel_row hKi f ξ]
    exact hB.symm
  have hd : DenseRange (SchwartzMap.toLpCLM ℝ ℂ (E := ℝ) 2 (volume : Measure ℝ)) :=
    SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top
  exact ContinuousLinearMap.ext
    (congrFun (hd.equalizer (F.comp (A.comp Fi)).continuous B.continuous (funext hCore)))

private theorem memLp_mixedFourierKernel {K : ℝ × ℝ → ℂ}
    (hK : MemLp K 2 MixedMeasure) (hKi : Integrable K MixedMeasure) :
    MemLp (mixedFourierKernel K) 2 MixedMeasure := by
  let V := WithLp 2 (ℝ × ℝ)
  let e : ℝ × ℝ ≃ᵐ V := MeasurableEquiv.toLp 2 (ℝ × ℝ)
  have he : MeasurePreserving e MixedMeasure (volume : Measure V) :=
    WithLp.volume_preserving_toLp ℝ ℝ
  let K' : V → ℂ := K ∘ e.symm
  have hK' : MemLp K' 2 (volume : Measure V) := hK.comp_measurePreserving he.symm
  have hKi' : Integrable K' (volume : Measure V) := he.symm.integrable_comp_of_integrable hKi
  let L : Lp ℂ 2 (volume : Measure V) := hK'.toLp K'
  have hFourier : (𝓕 L : Lp ℂ 2 (volume : Measure V)) =ᵐ[(volume : Measure V)] 𝓕 K' :=
    (fourier_L2_coeFn_of_integrable L (hKi'.congr hK'.coeFn_toLp.symm)).trans
      (ae_of_all _ (Real.fourier_congr_ae hK'.coeFn_toLp))
  let r (q : ℝ × ℝ) : V := e (q.1, -q.2)
  have hr : MeasurePreserving r MixedMeasure (volume : Measure V) :=
    he.comp ((MeasurePreserving.id (volume : Measure ℝ)).prod
      (Measure.measurePreserving_neg (volume : Measure ℝ)))
  have hMem : MemLp ((𝓕 L : Lp ℂ 2 (volume : Measure V)) ∘ r) 2 MixedMeasure :=
    (Lp.memLp (𝓕 L)).comp_measurePreserving hr
  refine (memLp_congr_ae ?_).mp hMem
  filter_upwards [hr.quasiMeasurePreserving.ae hFourier] with q hq
  change (𝓕 L : Lp ℂ 2 (volume : Measure V)) (r q) = _
  rw [hq, Real.fourier_eq']
  rw [← he.integral_comp']
  unfold mixedFourierKernel
  apply integral_congr_ae (ae_of_all _ fun p ↦ ?_)
  rw [smul_eq_mul]
  have hi : inner ℝ (e p) (r q) = p.1 * q.1 - p.2 * q.2 := by
    change inner ℝ (WithLp.toLp 2 p)
      (WithLp.toLp 2 (q.1, -q.2)) = p.1 * q.1 - p.2 * q.2
    rw [WithLp.prod_inner_apply]
    simp [sub_eq_add_neg, mul_comm]
  simp only [kernelFourierOsc]
  rw [hi]
  simp only [K', Function.comp_apply, MeasurableEquiv.symm_apply_apply]
  rw [mul_assoc (K p), ← Complex.exp_add, mul_comm (K p)]
  congr 2
  push_cast
  ring

set_option maxHeartbeats 600000 in
/-- Plancherel conjugation sends the kernel of the signed Schwartz crossing to its
Fourier divided difference. The diagonal has product measure zero. -/
theorem exists_flatSchwartz_halfline_commutator_fourierKernel (g : 𝓢(ℝ, ℂ)) :
    let e (x : ℝ) : ℝ := if 0 ≤ x then 1 else 0
    let K (p : ℝ × ℝ) : ℂ := g (p.1 - p.2) * ((e p.2 - e p.1 : ℝ) : ℂ)
    let Q (q : ℝ × ℝ) : ℂ :=
      ((𝓕 g : 𝓢(ℝ, ℂ)) q.1 - (𝓕 g : 𝓢(ℝ, ℂ)) q.2) /
        (2 * (Real.pi : ℂ) * Complex.I * (q.1 - q.2 : ℝ))
    let F := (Lp.fourierTransformₗᵢ ℝ ℂ).toLinearIsometry.toContinuousLinearMap
    let Fi := (Lp.fourierTransformₗᵢ ℝ ℂ).symm.toLinearIsometry.toContinuousLinearMap
    ∃ (hK : MemLp K 2 MixedMeasure) (hQ : MemLp Q 2 MixedMeasure),
      F.comp ((integralKernelOperator volume (hK.toLp K)).val.comp Fi) =
        (integralKernelOperator volume (hQ.toLp Q)).val := by
  intro e K Q F Fi
  have hK : MemLp K 2 MixedMeasure := (memLp_signedHalflineCrossing_schwartz g).1
  have hKi : Integrable K MixedMeasure := integrable_signedHalflineCrossing_schwartz g
  have hKm : MemLp (mixedFourierKernel K) 2 MixedMeasure := memLp_mixedFourierKernel hK hKi
  have hNe : ∀ᵐ q : ℝ × ℝ ∂MixedMeasure, q.1 ≠ q.2 := by
    refine (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun measurable_fst measurable_snd).compl).2 ?_
    exact ae_of_all _ fun ξ ↦ ((volume : Measure ℝ).ae_ne ξ).mono fun _ h ↦ Ne.symm h
  have hEq : mixedFourierKernel K =ᵐ[MixedMeasure] Q := by
    filter_upwards [hNe] with q hq
    unfold mixedFourierKernel
    change _ = ((𝓕 g : 𝓢(ℝ, ℂ)) q.1 - (𝓕 g : 𝓢(ℝ, ℂ)) q.2) /
      (2 * (Real.pi : ℂ) * Complex.I * (q.1 - q.2 : ℝ))
    rw [← integral_flatSchwartz_halfline_commutator_mixedFourier_of_ne g q.1 q.2 hq]
    apply integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    simp only [K, kernelFourierOsc]
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have hQ : MemLp Q 2 MixedMeasure := (memLp_congr_ae hEq).mp hKm
  refine ⟨hK, hQ, ?_⟩
  have hL := fourier_conj_integralKernelOperator hK hKi hKm
  rwa [hKm.toLp_congr hQ hEq] at hL

end RiemannMasullo
