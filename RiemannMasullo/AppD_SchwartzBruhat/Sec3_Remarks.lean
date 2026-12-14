module

public import RiemannMasullo.AppD_SchwartzBruhat.Sec3b
public import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import RiemannMasullo.AppC_LCTVS.Sec1
import RiemannMasullo.Ch07_PeriodicSchauderBases.Sec2
import RiemannMasullo.ForMathlib.Analysis.Distribution.SchwartzSpace.Complete
import RiemannMasullo.ForMathlib.Analysis.Fourier.PoissonSummation

/-! # Flat periodic functions and continuity of invariant differentiation -/

public section

namespace RiemannMasullo

open scoped ContDiff NNReal ENNReal

private noncomputable def fourierFrequency (n : ℤ) : ℂ := 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)

private theorem norm_lattice_one (a : Fin 1 → ℤ) :
    ‖(WithLp.toLp 2 (fun i ↦ (a i : ℝ)) : EuclideanSpace ℝ (Fin 1))‖ = ‖(a 0 : ℝ)‖ := by
  rw [EuclideanSpace.norm_eq]
  simp [Real.sqrt_sq_eq_abs]

private theorem rapid_norm_hasSum (c : RapidDecaySequence 1) (j : ℕ) :
    HasSum (fun n : ℤ ↦ (1 + ‖(n : ℝ)‖) ^ j * ‖c (fun _ ↦ n)‖)
      (rapidDecaySequenceSeminorm j c) := by
  let e : ℤ ≃ (Fin 1 → ℤ) := (Equiv.funUnique (Fin 1) ℤ).symm
  let w (n : ℤ) := (1 + ‖(n : ℝ)‖) ^ j * ‖c (fun _ ↦ n)‖
  have hw (n : ℤ) : 0 ≤ w n := by dsimp [w]; positivity
  have he : (∑' n, ENNReal.ofReal (w n)) = rapidDecaySequenceBound j c.val := by
    rw [rapidDecaySequenceBound, ← e.tsum_eq]
    refine tsum_congr fun n ↦ ?_
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (1 + ‖(n : ℝ)‖) ^ j),
      ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_add zero_le_one (norm_nonneg _),
      ENNReal.ofReal_one, ofReal_norm, ofReal_norm]
    have h := norm_lattice_one (e n)
    change ‖(WithLp.toLp 2 (fun i ↦ ((e n) i : ℝ)) : EuclideanSpace ℝ (Fin 1))‖ =
      ‖(n : ℝ)‖ at h
    simpa only [ofReal_norm] using!
      congrArg (fun v : ℝ ↦ (1 + ENNReal.ofReal v) ^ j * ‖c (e n)‖ₑ) h.symm
  have hs := ENNReal.summable_toReal ((he.trans_lt (c.property j)).ne)
  simp only [ENNReal.toReal_ofReal (hw _)] at hs
  change HasSum w (rapidDecaySequenceBound j c.val).toReal
  rw [← he, ENNReal.tsum_toReal_eq (fun _ ↦ ENNReal.ofReal_ne_top)]
  simpa only [ENNReal.toReal_ofReal (hw _)] using hs.hasSum

private theorem weighted_coeff_norm_le (c : RapidDecaySequence 1) (j : ℕ) (n : ℤ) :
    ‖fourierFrequency n ^ j * c (fun _ ↦ n)‖ ≤ ‖2 * (Real.pi : ℂ) * Complex.I‖ ^ j *
      ((1 + ‖(n : ℝ)‖) ^ j * ‖c (fun _ ↦ n)‖) := by
  rw [norm_mul, norm_pow, fourierFrequency, norm_mul, mul_pow, Complex.norm_intCast, ← mul_assoc]
  gcongr
  exact le_add_of_nonneg_left zero_le_one

private theorem summable_weighted_coeff (c : RapidDecaySequence 1) (j : ℕ) :
    Summable (fun n : ℤ ↦ ‖fourierFrequency n ^ j * c (fun _ ↦ n)‖) :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (weighted_coeff_norm_le c j)
    ((rapid_norm_hasSum c j).mul_left (‖2 * (Real.pi : ℂ) * Complex.I‖ ^ j)).summable

private theorem fourierCoeffOn_eq_of_lift (F : AddCircle (1 : ℝ) → ℂ) (n : ℤ) :
    fourierCoeffOn zero_lt_one (fun x : ℝ ↦ F x) n = fourierCoeff F n := by
  let : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  rw [fourierCoeffOn_eq_integral, fourierCoeff_eq_intervalIntegral F n 0]
  simp

private theorem fourierSeries_realizes (c : RapidDecaySequence 1) :
    ∃ f : ℝ → ℂ, ContDiff ℝ ∞ f ∧ Function.Periodic f 1 ∧
      (∀ j : ℕ, HasSum (fun n : ℤ ↦ fourierFrequency n ^ j * c (fun _ ↦ n))
        (iteratedDeriv j f 0)) ∧
      ∀ n : ℤ, fourierCoeffOn zero_lt_one f n = c (fun _ ↦ n) := by
  let : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let a (j : ℕ) (n : ℤ) := fourierFrequency n ^ j * c (fun _ ↦ n)
  let F (j : ℕ) (x : AddCircle (1 : ℝ)) := ∑' n : ℤ, a j n * fourier n x
  let f (j : ℕ) (x : ℝ) := F j x
  have hnorm (j : ℕ) (n : ℤ) (x : AddCircle (1 : ℝ)) :
      ‖a j n * fourier n x‖ = ‖a j n‖ := by
    rw [norm_mul, fourier_apply, Circle.norm_coe, mul_one]
  have hsum (j : ℕ) (x : AddCircle (1 : ℝ)) :
      Summable (fun n : ℤ ↦ a j n * fourier n x) :=
    .of_norm (by simpa only [hnorm] using summable_weighted_coeff c j)
  have hd (j : ℕ) (x : ℝ) : HasDerivAt (f j) (f (j + 1) x) x := by
    refine hasDerivAt_tsum (g := fun n (y : ℝ) ↦ a j n * fourier n (y : AddCircle (1 : ℝ)))
      (g' := fun n (y : ℝ) ↦ a (j + 1) n * fourier n (y : AddCircle (1 : ℝ)))
      (summable_weighted_coeff c (j + 1)) (y₀ := 0) ?_
      (fun n y ↦ (hnorm (j + 1) n y).le) (hsum j ((0 : ℝ) : AddCircle (1 : ℝ))) x
    intro n y
    have h := (hasDerivAt_fourier (1 : ℝ) n y).const_mul (a j n)
    convert h using 1
    simp only [a, fourierFrequency, Complex.ofReal_one, div_one, pow_succ]
    ring
  have hi (j : ℕ) : iteratedDeriv j (f 0) = f j := by
    induction j with
    | zero => rw [iteratedDeriv_zero]
    | succ j ih =>
      rw [iteratedDeriv_succ, ih]
      exact funext fun x ↦ (hd j x).deriv
  refine ⟨f 0, contDiff_of_differentiable_iteratedDeriv (fun j _ ↦ ?_), ?_, ?_, ?_⟩
  · rw [hi]
    exact fun x ↦ (hd j x).differentiableAt
  · intro x
    exact congrArg (F 0) (AddCircle.coe_add_period 1 x)
  · intro j
    rw [hi]
    simpa only [a, f, F, QuotientAddGroup.mk_zero, fourier_eval_zero, mul_one] using
      (by simpa only [a] using (summable_weighted_coeff c j).of_norm.hasSum :
        HasSum (a j) (∑' n, a j n))
  · intro n
    rw [show f 0 = (fun x : ℝ ↦ F 0 x) from rfl, fourierCoeffOn_eq_of_lift]
    have h := fourierCoeff_tsum_fourier_smul (T := 1) (c := a 0)
      (summable_weighted_coeff c 0)
    change fourierCoeff (F 0) n = _
    simpa only [F, smul_eq_mul, mul_comm (fourier _ _), a, pow_zero, one_mul] using
      congrFun h n

private theorem periodic_eq_of_rapid_fourierCoeff {f g : ℝ → ℂ}
    (hf : Continuous f) (hg : Continuous g) (hfp : Function.Periodic f 1)
    (hgp : Function.Periodic g 1) (c : RapidDecaySequence 1)
    (hfc : ∀ n, fourierCoeffOn zero_lt_one f n = c (fun _ ↦ n))
    (hgc : ∀ n, fourierCoeffOn zero_lt_one g n = c (fun _ ↦ n)) : f = g := by
  let : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let F : C(AddCircle (1 : ℝ), ℂ) := ⟨hfp.lift,
    isQuotientMap_quotient_mk'.continuous_iff.mpr hf⟩
  let G : C(AddCircle (1 : ℝ), ℂ) := ⟨hgp.lift,
    isQuotientMap_quotient_mk'.continuous_iff.mpr hg⟩
  have hF (n) : fourierCoeff F n = c (fun _ ↦ n) := by
    rw [← fourierCoeffOn_eq_of_lift, ← hfc n]
    rfl
  have hG (n) : fourierCoeff G n = c (fun _ ↦ n) := by
    rw [← fourierCoeffOn_eq_of_lift, ← hgc n]
    rfl
  have hs : Summable (fun n : ℤ ↦ c (fun _ ↦ n)) :=
    .of_norm (by simpa only [pow_zero, one_mul] using summable_weighted_coeff c 0)
  have hFs : Summable (fourierCoeff F) := (funext hF).symm ▸ hs
  have hGs : Summable (fourierCoeff G) := (funext hG).symm ▸ hs
  funext x
  let y : AddCircle (1 : ℝ) := x
  have h₁ := has_pointwise_sum_fourier_series_of_summable hFs y
  have h₂ := has_pointwise_sum_fourier_series_of_summable hGs y
  simp only [hF] at h₁
  simp only [hG] at h₂
  exact h₁.unique h₂

/-- Paper: Remark D.3.2.4, p. 1079. A rapidly decreasing sequence consists of the
Fourier coefficients of a smooth period-one function flat at zero exactly when every
Fourier moment sums to zero. At order zero the multiplier is one at every frequency. -/
theorem exists_flat_periodic_fourierCoeffOn_iff (c : RapidDecaySequence 1) :
    (∃ f : ℝ → ℂ, ContDiff ℝ ∞ f ∧ Function.Periodic f 1 ∧
      (∀ j : ℕ, iteratedDeriv j f 0 = 0) ∧
      ∀ n : ℤ, fourierCoeffOn zero_lt_one f n = c (fun _ ↦ n)) ↔
    ∀ j : ℕ, HasSum (fun n : ℤ ↦
      (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)) ^ j * c (fun _ ↦ n)) 0 := by
  obtain ⟨f, hf, hfp, hsum, hfc⟩ := fourierSeries_realizes c
  change _ ↔ ∀ j : ℕ, HasSum (fun n : ℤ ↦ fourierFrequency n ^ j * c (fun _ ↦ n)) 0
  constructor
  · rintro ⟨g, hg, hgp, hg0, hgc⟩ j
    rw [periodic_eq_of_rapid_fourierCoeff hg.continuous hf.continuous hgp hfp c hgc hfc] at hg0
    simpa only [hg0 j] using hsum j
  · intro h
    exact ⟨f, hf, hfp, fun j ↦ (hsum j).unique (h j), hfc⟩

/-- Paper: Remark D.3.2.4, p. 1079. The zeroth Fourier moment of the constant
function one sums to one, witnessing that the flat coefficient subspace is proper. -/
theorem hasSum_fourierCoeffOn_one :
    HasSum (fourierCoeffOn zero_lt_one (fun _ : ℝ ↦ (1 : ℂ))) 1 := by
  let : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have h : fourierCoeffOn zero_lt_one (fun _ : ℝ ↦ (1 : ℂ)) = Pi.single 0 1 := by
    funext n
    rw [fourierCoeffOn_eq_of_lift (fun _ : AddCircle (1 : ℝ) ↦ (1 : ℂ)) n]
    exact congrFun (fourierCoeff_const (T := 1) (1 : ℂ)) n
  rw [h]
  simpa only [Pi.single_eq_same] using
    (hasSum_single (f := Pi.single (0 : ℤ) (1 : ℂ)) 0 fun n hn ↦ Pi.single_eq_of_ne hn _)

section FlatFourier

open Filter Function Set Topology TopologicalSpace
open scoped SchwartzMap

private noncomputable def unitCoordinate (x : ℝ) : ℝ := Real.arctan x / Real.pi + 1 / 2

private noncomputable def lineCoordinate (t : ℝ) : ℝ := Real.tan (Real.pi * (t - 1 / 2))

private theorem unitCoordinate_mem (x : ℝ) : unitCoordinate x ∈ Ioo 0 1 := by
  constructor
  · dsimp [unitCoordinate]
    have h : -(1 / 2) < Real.arctan x / Real.pi :=
      (lt_div_iff₀ Real.pi_pos).2 (by linarith [Real.neg_pi_div_two_lt_arctan x])
    linarith
  · dsimp [unitCoordinate]
    have h : Real.arctan x / Real.pi < 1 / 2 :=
      (div_lt_iff₀ Real.pi_pos).2 (by linarith [Real.arctan_lt_pi_div_two x])
    linarith

private theorem lineCoordinate_angle {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    Real.pi * (t - 1 / 2) ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  constructor
  · linarith [mul_pos Real.pi_pos ht.1]
  · linarith [mul_pos Real.pi_pos (sub_pos.mpr ht.2)]

private theorem unitCoordinate_angle (x : ℝ) :
    Real.pi * (unitCoordinate x - 1 / 2) = Real.arctan x := by
  unfold unitCoordinate
  rw [add_sub_cancel_right, mul_div_cancel₀ _ Real.pi_ne_zero]

private theorem lineCoordinate_unitCoordinate (x : ℝ) :
    lineCoordinate (unitCoordinate x) = x := by
  rw [lineCoordinate, unitCoordinate_angle, Real.tan_arctan]

private theorem unitCoordinate_lineCoordinate {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    unitCoordinate (lineCoordinate t) = t := by
  unfold unitCoordinate lineCoordinate
  rw [Real.arctan_tan (lineCoordinate_angle ht).1 (lineCoordinate_angle ht).2]
  rw [mul_div_cancel_left₀ _ Real.pi_ne_zero, sub_add_cancel]

private theorem lineCoordinate_hasDerivAt {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt lineCoordinate (Real.pi * (1 + lineCoordinate t ^ 2)) t := by
  have ha := lineCoordinate_angle ht
  have hθ : HasDerivAt (fun y : ℝ ↦ Real.pi * (y - 1 / 2)) Real.pi t := by
    simpa only [id_eq, mul_one] using (((hasDerivAt_id t).sub_const (1 / 2)).const_mul Real.pi)
  have h := (Real.hasDerivAt_tan_of_mem_Ioo ha).scomp t hθ
  have hc := (Real.cos_pos_of_mem_Ioo ha).ne'
  have he : 1 / Real.cos (Real.pi * (t - 1 / 2)) ^ 2 = 1 + lineCoordinate t ^ 2 := by
    rw [one_div, lineCoordinate, ← Real.inv_one_add_tan_sq hc, inv_inv]
  simpa only [smul_eq_mul, he, lineCoordinate, Function.comp_def] using! h

private theorem lineCoordinate_tendsto_zero :
    Tendsto lineCoordinate (𝓝[>] (0 : ℝ)) atBot := by
  apply Real.tendsto_tan_neg_pi_div_two.comp
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have hc : Continuous (fun t : ℝ ↦ Real.pi * (t - 1 / 2)) := by fun_prop
    apply (hc.tendsto' _ _ (by ring)).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with t ht
    change -(Real.pi / 2) < Real.pi * (t - 1 / 2)
    have h : 0 < t := ht
    linarith [mul_pos Real.pi_pos h]

private theorem lineCoordinate_tendsto_one :
    Tendsto lineCoordinate (𝓝[<] (1 : ℝ)) atTop := by
  apply Real.tendsto_tan_pi_div_two.comp
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have hc : Continuous (fun t : ℝ ↦ Real.pi * (t - 1 / 2)) := by fun_prop
    apply (hc.tendsto' _ _ (by ring)).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with t ht
    change Real.pi * (t - 1 / 2) < Real.pi / 2
    have h : t < 1 := ht
    linarith [mul_pos Real.pi_pos (sub_pos.mpr h)]

private noncomputable def intervalFunction (f : 𝓢(ℝ, ℂ)) : ℝ → ℂ :=
  (Ioo (0 : ℝ) 1).indicator (fun t ↦ f (lineCoordinate t))

private theorem intervalFunction_apply (f : 𝓢(ℝ, ℂ)) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    intervalFunction f t = f (lineCoordinate t) :=
  indicator_of_mem ht _

private theorem intervalFunction_eq_zero (f : 𝓢(ℝ, ℂ)) {t : ℝ} (ht : t ∉ Ioo (0 : ℝ) 1) :
    intervalFunction f t = 0 :=
  indicator_of_notMem ht _

private noncomputable def lineCoordinateDiff : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  (SchwartzMap.smulLeftCLM ℂ
    (fun x : ℝ ↦ ((Real.pi * (1 + x ^ 2) : ℝ) : ℂ))).comp (SchwartzMap.derivCLM ℂ ℂ)

private theorem lineCoordinateDiff_apply (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    lineCoordinateDiff f x = ((Real.pi * (1 + x ^ 2) : ℝ) : ℂ) * deriv f x := by
  rw [lineCoordinateDiff, ContinuousLinearMap.comp_apply, SchwartzMap.smulLeftCLM_apply_apply,
    SchwartzMap.derivCLM_apply, smul_eq_mul]
  fun_prop

private theorem intervalFunction_hasDerivAt (f : 𝓢(ℝ, ℂ)) (t : ℝ) :
    HasDerivAt (intervalFunction f) (intervalFunction (lineCoordinateDiff f) t) t := by
  have hInterior (y : ℝ) (hy : y ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt (intervalFunction f) (intervalFunction (lineCoordinateDiff f) y) y := by
    rw [intervalFunction_apply _ hy, lineCoordinateDiff_apply]
    have h := (f.differentiableAt (x := lineCoordinate y)).hasDerivAt.scomp y (lineCoordinate_hasDerivAt hy)
    apply (show HasDerivAt (fun z ↦ f (lineCoordinate z))
      (((Real.pi * (1 + lineCoordinate y ^ 2) : ℝ) : ℂ) * deriv f (lineCoordinate y)) y from by
        simpa only [Complex.real_smul, Function.comp_def] using! h).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz
    exact intervalFunction_apply f hz
  have hZero (g : 𝓢(ℝ, ℂ)) :
      Tendsto (intervalFunction g) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    apply ((g.tendsto_cocompact.mono_left atBot_le_cocompact).comp lineCoordinate_tendsto_zero).congr'
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with y hy
    exact (intervalFunction_apply g hy).symm
  have hOne (g : 𝓢(ℝ, ℂ)) :
      Tendsto (intervalFunction g) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    apply ((g.tendsto_cocompact.mono_left atTop_le_cocompact).comp lineCoordinate_tendsto_one).congr'
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with y hy
    exact (intervalFunction_apply g hy).symm
  have hOn : DifferentiableOn ℝ (intervalFunction f) (Ioo 0 1) :=
    fun y hy ↦ (hInterior y hy).differentiableAt.differentiableWithinAt
  have hleft (y : ℝ) (hy : y ≤ 0) : intervalFunction f y = 0 :=
    intervalFunction_eq_zero f (fun h ↦ not_lt_of_ge hy h.1)
  have hright (y : ℝ) (hy : 1 ≤ y) : intervalFunction f y = 0 :=
    intervalFunction_eq_zero f (fun h ↦ not_lt_of_ge hy h.2)
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [intervalFunction_eq_zero _ (fun h ↦ ht.not_gt h.1)]
    apply (hasDerivAt_const t (0 : ℂ)).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds ht] with y hy using hleft y hy.le
  · have hz : intervalFunction (lineCoordinateDiff f) 0 = 0 := intervalFunction_eq_zero _ (by simp)
    have hi : HasDerivWithinAt (intervalFunction f) 0 (Iic 0) 0 :=
      (hasDerivAt_const 0 (0 : ℂ)).hasDerivWithinAt.congr (fun y hy ↦ hleft y hy) (hleft 0 le_rfl)
    have hs : ContinuousWithinAt (intervalFunction f) (Ioo 0 1) 0 := by
      rw [ContinuousWithinAt, hleft 0 le_rfl]
      exact (hZero f).mono_left (nhdsWithin_mono _ Ioo_subset_Ioi_self)
    have hd : Tendsto (deriv (intervalFunction f)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      apply (hZero (lineCoordinateDiff f)).congr'
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with y hy
      exact (hInterior y hy).deriv.symm
    have h := hi.union (hasDerivWithinAt_Ici_of_tendsto_deriv hOn hs
      (Ioo_mem_nhdsGT (by norm_num)) hd)
    rwa [Iic_union_Ici, hasDerivWithinAt_univ, ← hz] at h
  rcases lt_trichotomy t 1 with ht' | rfl | ht'
  · exact hInterior t ⟨ht, ht'⟩
  · have hz : intervalFunction (lineCoordinateDiff f) 1 = 0 := intervalFunction_eq_zero _ (by simp)
    have hi : HasDerivWithinAt (intervalFunction f) 0 (Ici 1) 1 :=
      (hasDerivAt_const 1 (0 : ℂ)).hasDerivWithinAt.congr (fun y hy ↦ hright y hy) (hright 1 le_rfl)
    have hs : ContinuousWithinAt (intervalFunction f) (Ioo 0 1) 1 := by
      rw [ContinuousWithinAt, hright 1 le_rfl]
      exact (hOne f).mono_left (nhdsWithin_mono _ Ioo_subset_Iio_self)
    have hd : Tendsto (deriv (intervalFunction f)) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
      apply (hOne (lineCoordinateDiff f)).congr'
      filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with y hy
      exact (hInterior y hy).deriv.symm
    have h := (hasDerivWithinAt_Iic_of_tendsto_deriv hOn hs
      (Ioo_mem_nhdsLT (by norm_num)) hd).union hi
    rwa [Iic_union_Ici, hasDerivWithinAt_univ, ← hz] at h
  · rw [intervalFunction_eq_zero _ (fun h ↦ ht'.not_gt h.2)]
    apply (hasDerivAt_const t (0 : ℂ)).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds ht'] with y hy using hright y hy.le

private theorem iteratedDeriv_intervalFunction (f : 𝓢(ℝ, ℂ)) (j : ℕ) :
    iteratedDeriv j (intervalFunction f) = intervalFunction ((lineCoordinateDiff^[j]) f) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [iteratedDeriv_succ, ih, iterate_succ_apply']
    exact funext fun t ↦ (intervalFunction_hasDerivAt _ t).deriv

private theorem intervalFunction_bound (f : 𝓢(ℝ, ℂ)) (k j : ℕ) (t : ℝ) :
    ‖t‖ ^ k * ‖iteratedFDeriv ℝ j (intervalFunction f) t‖ ≤
      SchwartzMap.seminorm ℂ 0 0 (lineCoordinateDiff^[j] f) := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_intervalFunction]
  by_cases ht : t ∈ Ioo (0 : ℝ) 1
  · rw [intervalFunction, indicator_of_mem ht]
    refine (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) ?_)).trans
      (SchwartzMap.norm_le_seminorm ℂ _ _)
    rw [Real.norm_eq_abs, abs_of_pos ht.1]
    exact ht.2.le
  · rw [intervalFunction, indicator_of_notMem ht, norm_zero, mul_zero]
    exact apply_nonneg _ _

/-- Compactify the real line by the tangent chart and extend the Schwartz function by zero. -/
private noncomputable def intervalSchwartz : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) := by
  let L : 𝓢(ℝ, ℂ) →ₗ[ℂ] 𝓢(ℝ, ℂ) :=
    { toFun := fun f ↦
        { toFun := intervalFunction f
          smooth' := contDiff_of_differentiable_iteratedDeriv fun j _ ↦ by
            rw [iteratedDeriv_intervalFunction]
            exact fun t ↦ (intervalFunction_hasDerivAt _ t).differentiableAt
          decay' := fun k j ↦ ⟨_, intervalFunction_bound f k j⟩ }
      map_add' := fun f g ↦ SchwartzMap.ext fun t ↦ by
        change intervalFunction (f + g) t = intervalFunction f t + intervalFunction g t
        by_cases ht : t ∈ Ioo (0 : ℝ) 1
        · simp only [intervalFunction_apply _ ht, add_apply]
        · simp only [intervalFunction_eq_zero _ ht, add_zero]
      map_smul' := fun a f ↦ SchwartzMap.ext fun t ↦ by
        change intervalFunction (a • f) t = a * intervalFunction f t
        by_cases ht : t ∈ Ioo (0 : ℝ) 1
        · simp only [intervalFunction_apply _ ht, smul_apply, smul_eq_mul]
        · simp only [intervalFunction_eq_zero _ ht, mul_zero] }
  refine ⟨L, (schwartz_withSeminorms ℂ ℝ ℂ).continuous_of_continuous_comp L ?_⟩
  rintro ⟨k, j⟩
  let Q := (SchwartzMap.seminorm ℂ 0 0).comp ((lineCoordinateDiff ^ j).toLinearMap)
  have hQ : Continuous Q :=
    ((schwartz_withSeminorms ℂ ℝ ℂ).continuous_seminorm (0, 0)).comp
      (lineCoordinateDiff ^ j).continuous
  refine Seminorm.continuous_of_le hQ fun f ↦ ?_
  have hpow : (lineCoordinateDiff ^ j) f = lineCoordinateDiff^[j] f :=
    congrFun (FunLike.coe_pow_eq_iterate lineCoordinateDiff j) f
  change SchwartzMap.seminorm ℂ k j (L f) ≤
    SchwartzMap.seminorm ℂ 0 0 ((lineCoordinateDiff ^ j) f)
  rw [hpow]
  exact SchwartzMap.seminorm_le_bound ℂ k j _ (apply_nonneg _ _) (intervalFunction_bound f k j)

private theorem intervalSchwartz_apply (f : 𝓢(ℝ, ℂ)) (t : ℝ) :
    intervalSchwartz f t = intervalFunction f t := rfl

private theorem unitCoordinate_distance_bound (x : ℝ) :
    ‖x‖ * min (unitCoordinate x) (1 - unitCoordinate x) ≤ 1 := by
  let t := unitCoordinate x
  have ht := unitCoordinate_mem x
  have hc : 2 * min t (1 - t) ≤ Real.cos (Real.arctan x) := by
    rw [← unitCoordinate_angle x]
    change _ ≤ Real.cos (Real.pi * (t - 1 / 2))
    rcases le_total t (1 - t) with h | h
    · rw [min_eq_left h, show Real.pi * (t - 1 / 2) = Real.pi * t - Real.pi / 2 by ring,
        Real.cos_sub_pi_div_two]
      convert Real.le_sin_mul (x := 2 * t) (mul_nonneg (by norm_num) ht.1.le) (by linarith) using 2
      ring
    · rw [min_eq_right h, show Real.pi * (t - 1 / 2) =
          Real.pi / 2 - Real.pi * (1 - t) by ring, Real.cos_pi_div_two_sub]
      convert Real.le_sin_mul (x := 2 * (1 - t)) (by linarith [ht.2]) (by linarith) using 2
      ring
  have hxc : ‖x‖ * Real.cos (Real.arctan x) ≤ 1 := by
    nth_rw 1 [← Real.tan_arctan x]
    rw [Real.tan_eq_sin_div_cos, norm_div,
      Real.norm_of_nonneg (Real.cos_arctan_pos x).le,
      div_mul_cancel₀ _ (Real.cos_arctan_pos x).ne', Real.norm_eq_abs]
    exact abs_le.2 ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩
  have ht' : 0 ≤ min t (1 - t) :=
    le_min ht.1.le (sub_nonneg.mpr ht.2.le)
  exact (mul_le_mul_of_nonneg_left (by linarith : min t (1 - t) ≤ Real.cos (Real.arctan x))
    (norm_nonneg x)).trans hxc

private theorem flat_at_zero_bound {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (h0 : ∀ j : ℕ, iteratedDeriv j f 0 = 0) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (0 : ℝ) 1, ‖f t‖ ≤ C * t ^ k := by
  cases k with
  | zero =>
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Icc (0 : ℝ) 1) hf.continuous.continuousOn
    exact ⟨max C 0, le_max_right _ _, fun t ht ↦ by
      simpa only [pow_zero, mul_one] using (hC t ht).trans (le_max_left C 0)⟩
  | succ k =>
    have hd : ContDiffOn ℝ (k + 1 : WithTop ℕ∞) f (Icc 0 1) :=
      (hf.of_le (by simp)).contDiffOn
    obtain ⟨C, hC⟩ := exists_taylor_mean_remainder_bound (n := k) hd
    refine ⟨max C 0, le_max_right _ _, fun t ht ↦ ?_⟩
    have hp : taylorWithinEval f k (Icc 0 1) 0 t = 0 := by
      rw [taylor_within_apply]
      apply Finset.sum_eq_zero
      intro j _
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by norm_num))
        (hf.of_le (by simp)).contDiffAt (left_mem_Icc.mpr (by norm_num)),
        h0, smul_zero]
    have h := hC t ht
    rw [hp, sub_zero, sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg ht.1 _))

private theorem flat_period_bound {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (h0 : ∀ j : ℕ, iteratedDeriv j f 0 = 0) (h1 : ∀ j : ℕ, iteratedDeriv j f 1 = 0) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (0 : ℝ) 1, ‖f t‖ ≤ C * (min t (1 - t)) ^ k := by
  obtain ⟨C, hC, hleft⟩ := flat_at_zero_bound hf h0 k
  have hr : ContDiff ℝ ∞ (fun t : ℝ ↦ f (1 - t)) :=
    hf.comp (contDiff_const.sub contDiff_id)
  have hr0 (j : ℕ) : iteratedDeriv j (fun t : ℝ ↦ f (1 - t)) 0 = 0 := by
    rw [iteratedDeriv_comp_const_sub]
    simp [h1]
  obtain ⟨D, hD, hright⟩ := flat_at_zero_bound hr hr0 k
  refine ⟨max C D, hC.trans (le_max_left _ _), fun t ht ↦ ?_⟩
  rcases le_total t (1 - t) with h | h
  · rw [min_eq_left h]
    exact (hleft t ht).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg ht.1 _))
  · rw [min_eq_right h]
    have ht' : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩
    exact (by simpa only [sub_sub_cancel] using hright (1 - t) ht' :
      ‖f t‖ ≤ D * (1 - t) ^ k).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg ht'.1 _))

private noncomputable def unitCoordinateDiff (g : ℝ → ℂ) (t : ℝ) : ℂ :=
  ((Real.cos (Real.pi * (t - 1 / 2)) ^ 2 / Real.pi : ℝ) : ℂ) * deriv g t

private theorem unitCoordinateDiff_contDiff {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (unitCoordinateDiff g) := by
  have hd := (contDiff_infty_iff_deriv.mp hg).2
  have hw : ContDiff ℝ ∞ (fun t : ℝ ↦ Real.cos (Real.pi * (t - 1 / 2)) ^ 2 / Real.pi) := by
    fun_prop
  exact (Complex.ofRealCLM.contDiff.comp hw).mul hd

private theorem unitCoordinateDiff_flat {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g)
    {t : ℝ} (ht : ∀ j : ℕ, iteratedDeriv j g t = 0) (j : ℕ) :
    iteratedDeriv j (unitCoordinateDiff g) t = 0 := by
  have hd := (contDiff_infty_iff_deriv.mp hg).2
  have hc : ContDiff ℝ ∞ (fun y : ℝ ↦ Real.cos (Real.pi * (y - 1 / 2)) ^ 2) := by fun_prop
  have hw : ContDiff ℝ ∞
      (fun y : ℝ ↦ ((Real.cos (Real.pi * (y - 1 / 2)) ^ 2 / Real.pi : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (hc.div_const Real.pi)
  unfold unitCoordinateDiff
  rw [iteratedDeriv_fun_mul (hw.of_le (by simp)).contDiffAt (hd.of_le (by simp)).contDiffAt]
  simp only [← iteratedDeriv_succ', ht, mul_zero, Finset.sum_const_zero]

/-- Pulling a flat periodic function back along the arctangent chart is Schwartz.
Taylor bounds at both endpoints supply the polynomial decay of every derivative. -/
private theorem lineSchwartz_of_flat_periodic {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hp : Periodic f 1) (h0 : ∀ j : ℕ, iteratedDeriv j f 0 = 0) :
    ∃ g : 𝓢(ℝ, ℂ), ∀ x, g x = f (unitCoordinate x) := by
  let F (j : ℕ) : ℝ → ℂ := unitCoordinateDiff^[j] f
  have h1 (j : ℕ) : iteratedDeriv j f 1 = 0 := by
    have he := congrFun (iteratedDeriv_comp_add_const (f := f) (n := j) (s := 1)) (0 : ℝ)
    rw [show (fun t : ℝ ↦ f (t + 1)) = f from funext hp, zero_add, h0] at he
    exact he.symm
  have hF (j : ℕ) : ContDiff ℝ ∞ (F j) ∧
      (∀ r : ℕ, iteratedDeriv r (F j) 0 = 0) ∧ (∀ r : ℕ, iteratedDeriv r (F j) 1 = 0) := by
    induction j with
    | zero => exact ⟨hf, h0, h1⟩
    | succ j ih =>
      have he : F (j + 1) = unitCoordinateDiff (F j) := iterate_succ_apply' _ _ _
      rw [he]
      exact ⟨unitCoordinateDiff_contDiff ih.1,
        unitCoordinateDiff_flat ih.1 ih.2.1, unitCoordinateDiff_flat ih.1 ih.2.2⟩
  have hq (x : ℝ) : HasDerivAt unitCoordinate
      (Real.cos (Real.pi * (unitCoordinate x - 1 / 2)) ^ 2 / Real.pi) x := by
    rw [unitCoordinate_angle, Real.cos_sq_arctan]
    exact ((Real.hasDerivAt_arctan x).div_const Real.pi).add_const (1 / 2)
  have hd (j : ℕ) (x : ℝ) : HasDerivAt (fun x ↦ F j (unitCoordinate x))
      (F (j+1) (unitCoordinate x)) x := by
    have h := (((hF j).1.differentiable (by simp) (unitCoordinate x)).hasDerivAt).scomp x (hq x)
    simpa only [F, iterate_succ_apply', unitCoordinateDiff, Complex.real_smul] using! h
  have hi (j : ℕ) : iteratedDeriv j (fun x ↦ f (unitCoordinate x)) =
      fun x ↦ F j (unitCoordinate x) := by
    induction j with
    | zero => rw [iteratedDeriv_zero]; rfl
    | succ j ih =>
      rw [iteratedDeriv_succ, ih]
      exact funext fun x ↦ (hd j x).deriv
  have hqSmooth : ContDiff ℝ ∞ unitCoordinate :=
    (Real.contDiff_arctan.div_const Real.pi).add contDiff_const
  refine ⟨⟨(fun x ↦ f (unitCoordinate x)), hf.comp hqSmooth, fun k j ↦ ?_⟩, fun _ ↦ rfl⟩
  obtain ⟨C, hC, hbound⟩ := flat_period_bound (hF j).1 (hF j).2.1 (hF j).2.2 k
  refine ⟨C, fun x ↦ ?_⟩
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, hi]
  let t := unitCoordinate x
  change ‖x‖ ^ k * ‖F j t‖ ≤ C
  calc
    _ ≤ ‖x‖ ^ k * (C * min t (1 - t) ^ k) :=
      mul_le_mul_of_nonneg_left (hbound t (mem_Icc_of_Ioo (unitCoordinate_mem x))) (by positivity)
    _ = C * (‖x‖ * min t (1 - t)) ^ k := by rw [mul_pow]; ring
    _ ≤ C := mul_le_of_le_one_right hC
      (pow_le_one₀ (mul_nonneg (norm_nonneg _) (le_min (unitCoordinate_mem x).1.le
        (sub_nonneg.mpr (unitCoordinate_mem x).2.le))) (unitCoordinate_distance_bound x))

/-- The absolute-sum seminorm of order j bounds the j-th Fourier moment. -/
private noncomputable def fourierMoment (j : ℕ) : RapidDecaySequence 1 →L[ℂ] ℂ := by
  let L : RapidDecaySequence 1 →ₗ[ℂ] ℂ :=
    { toFun := fun c ↦ ∑' n : ℤ, fourierFrequency n ^ j * c (fun _ ↦ n)
      map_add' := fun c d ↦ by
        change (∑' n : ℤ, fourierFrequency n ^ j * (c (fun _ ↦ n) + d (fun _ ↦ n))) = _
        simp only [mul_add]
        exact ((summable_weighted_coeff c j).of_norm.hasSum.add
          (summable_weighted_coeff d j).of_norm.hasSum).tsum_eq
      map_smul' := fun z c ↦ by
        change (∑' n : ℤ, fourierFrequency n ^ j * (z * c (fun _ ↦ n))) = z * _
        simp only [mul_left_comm _ z]
        exact tsum_mul_left }
  refine ⟨L, rapidDecaySequence_withSeminorms.continuous_normedSpace_rng ℂ L ?_⟩
  let C : ℝ≥0 := ‖2 * (Real.pi : ℂ) * Complex.I‖₊ ^ j
  refine ⟨{j}, C, fun c ↦ ?_⟩
  have hs := summable_weighted_coeff c j
  have hsum := (rapid_norm_hasSum c j).mul_left (C : ℝ)
  have hc := norm_tsum_le_tsum_norm hs
  have hcomp := hs.tsum_le_tsum (weighted_coeff_norm_le c j) hsum.summable
  have hj : rapidDecaySequenceSeminorm j c ≤
      ({j} : Finset ℕ).sup rapidDecaySequenceSeminorm c :=
    Finset.le_sup (f := rapidDecaySequenceSeminorm) (Finset.mem_singleton_self j) c
  calc
    _ ≤ (C : ℝ) * rapidDecaySequenceSeminorm j c := hc.trans (hcomp.trans_eq hsum.tsum_eq)
    _ ≤ _ := mul_le_mul_of_nonneg_left hj C.coe_nonneg

private theorem rapid_embedding_of_closed_range (F : 𝓢(ℝ, ℂ) →L[ℂ] RapidDecaySequence 1)
    (hT2 : T2Space (RapidDecaySequence 1)) (hF : IsClosed (Set.range F)) (hinj : Injective F) :
    IsEmbedding F := by
  let R := RapidDecaySequence 1
  let : T2Space R := hT2
  let q := F.rangeRestrict
  have hR : IsFrechetTVS R := rapidDecaySequence_isFrechet
  let : MetrizableSpace R := hR.2.2.1
  let : CompleteSpace R := by
    have h := hR.2.2.2
    rwa [IsUniformAddGroup.rightUniformSpace_eq] at h
  let : PolynormableSpace ℂ R := rapidDecaySequence_withSeminorms.toPolynormableSpace
  let : CompleteSpace F.range := hF.completeSpace_coe
  let : IsUniformAddGroup F.range := F.range.toAddSubgroup.isUniformAddGroup
  have hTarget : IsFrechetTVS F.range := ⟨inferInstance, inferInstance, MetrizableSpace.subtype _,
    by rw [IsUniformAddGroup.rightUniformSpace_eq]; infer_instance⟩
  let : CompleteSpace 𝓢(ℝ, ℂ) := completeSpace_schwartzMap
  let : PolynormableSpace ℂ 𝓢(ℝ, ℂ) := (schwartz_withSeminorms ℂ ℝ ℂ).toPolynormableSpace
  let : (uniformity 𝓢(ℝ, ℂ)).IsCountablyGenerated := by
    rw [uniformity_eq_comap_nhds_zero]
    infer_instance
  let : MetrizableSpace 𝓢(ℝ, ℂ) := UniformSpace.metrizableSpace
  have hSource : IsFrechetTVS 𝓢(ℝ, ℂ) := ⟨inferInstance, inferInstance, inferInstance,
    by rw [IsUniformAddGroup.rightUniformSpace_eq]; infer_instance⟩
  have hsurj : Surjective q := fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩
  have hOpen : IsOpenMap q := isOpenMap_of_surjective_toLF (isLFSpace_of_isFrechetTVS hTarget)
    (X := fun _ ↦ 𝓢(ℝ, ℂ)) (fun _ ↦ hSource) (fun _ ↦ ContinuousLinearMap.id ℂ _)
    (fun _ ↦ Subset.rfl) (fun f ↦ ⟨0, f, rfl⟩) q hsurj
  have hHomeo : IsHomeomorph q := ⟨q.continuous, hOpen,
    fun _ _ h ↦ hinj (congrArg Subtype.val h), hsurj⟩
  exact IsEmbedding.subtypeVal.comp hHomeo.isEmbedding

local notation "PeriodicSchwartz" => ElementarySchwartz 0 1 0 (PUnit : Type)

private noncomputable def onUnitCircle (f : PeriodicSchwartz) (z : AddCircle (1 : ℝ)) : ℂ :=
  f (0, fun _ ↦ z, 0, PUnit.unit)

private noncomputable def intervalPeriodization : 𝓢(ℝ, ℂ) →L[ℂ] PeriodicSchwartz :=
  (cyclicSchwartzPeriodization (Real.exp 1) (Real.one_lt_exp_iff.mpr zero_lt_one)).comp intervalSchwartz

private theorem intervalPeriodization_hasSum (f : 𝓢(ℝ, ℂ)) (t : ℝ) :
    HasSum (fun n : ℤ ↦ intervalFunction f (t + n))
      (onUnitCircle (intervalPeriodization f) t) := by
  have h := cyclicSchwartzPeriodization_hasSum _ (Real.one_lt_exp_iff.mpr zero_lt_one)
    (intervalSchwartz f) t
  simpa only [Real.log_exp, mul_one, div_one, intervalPeriodization, ContinuousLinearMap.comp_apply,
    onUnitCircle, intervalSchwartz_apply] using h

private theorem intervalPeriodization_apply (f : 𝓢(ℝ, ℂ)) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    onUnitCircle (intervalPeriodization f) t = intervalFunction f t := by
  have h := hasSum_single (f := fun n : ℤ ↦ intervalFunction f (t + n)) 0 (by
    intro n hn
    apply intervalFunction_eq_zero
    intro h
    have h₀ : 0 < t + (n : ℝ) := h.1
    have h₁ : t + (n : ℝ) < 1 := h.2
    have hn₀ : -1 < n := by exact_mod_cast (show (-1 : ℝ) < (n : ℝ) by linarith [ht.2])
    have hn₁ : n < 1 := by exact_mod_cast (show (n : ℝ) < 1 by linarith [ht.1])
    omega)
  simpa only [Int.cast_zero, add_zero] using (intervalPeriodization_hasSum f t).unique h

private theorem intervalPeriodization_flat (f : 𝓢(ℝ, ℂ)) :
    let g := fun t : ℝ ↦ onUnitCircle (intervalPeriodization f) t
    ContDiff ℝ ∞ g ∧ Periodic g 1 ∧ ∀ j : ℕ, iteratedDeriv j g 0 = 0 := by
  let g := fun t : ℝ ↦ onUnitCircle (intervalPeriodization f) t
  have hg : ContDiff ℝ ∞ g := by
    rw [show g = _ from funext fun t ↦ (intervalPeriodization_hasSum f t).tsum_eq.symm]
    exact schwartz_contDiff_periodization (intervalSchwartz f)
  refine ⟨hg, fun t ↦ congrArg (onUnitCircle (intervalPeriodization f))
    (AddCircle.coe_add_period 1 t), fun j ↦ ?_⟩
  have hi : iteratedDeriv j g =ᶠ[𝓝[>] (0 : ℝ)] iteratedDeriv j (intervalFunction f) := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with t ht
    apply Filter.EventuallyEq.iteratedDeriv_eq
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs using
      intervalPeriodization_apply f (Ioo_subset_Ico_self hs)
  have ht : iteratedDeriv j (intervalFunction f) 0 = 0 := by
    rw [iteratedDeriv_intervalFunction, intervalFunction_eq_zero _ (by simp)]
  have h₁ := ((hg.continuous_iteratedDeriv j (by simp)).continuousAt
    (x := (0 : ℝ))).continuousWithinAt (s := Ioi 0)
  have h₂ : Continuous (iteratedDeriv j (intervalFunction f)) :=
    (intervalSchwartz f).smooth'.continuous_iteratedDeriv j (by simp)
  have h₂' := (h₂.continuousAt (x := (0 : ℝ))).continuousWithinAt (s := Ioi 0)
  exact (tendsto_nhds_unique h₁ (h₂'.congr' hi.symm)).trans ht

private theorem intervalPeriodization_injective : Injective intervalPeriodization := by
  intro f g h
  apply SchwartzMap.ext
  intro x
  have ht := unitCoordinate_mem x
  have h' := congrArg (fun u : PeriodicSchwartz ↦ onUnitCircle u (unitCoordinate x : ℝ)) h
  rw [intervalPeriodization_apply f (Ioo_subset_Ico_self ht),
    intervalPeriodization_apply g (Ioo_subset_Ico_self ht), intervalFunction_apply _ ht,
    intervalFunction_apply _ ht, lineCoordinate_unitCoordinate] at h'
  exact h'

private theorem intervalPeriodization_surj_flat {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g)
    (hp : Periodic g 1) (h0 : ∀ j : ℕ, iteratedDeriv j g 0 = 0) :
    ∃ f : 𝓢(ℝ, ℂ), ∀ t : ℝ, onUnitCircle (intervalPeriodization f) t = g t := by
  obtain ⟨f, hf⟩ := lineSchwartz_of_flat_periodic hg hp h0
  let F (t : ℝ) := onUnitCircle (intervalPeriodization f) t
  have hF : Periodic F 1 := (intervalPeriodization_flat f).2.1
  have hpair : Periodic (fun t ↦ (F t, g t)) 1 := fun t ↦ Prod.ext (hF t) (hp t)
  refine ⟨f, fun t ↦ ?_⟩
  obtain ⟨s, hs, h⟩ := hpair.exists_mem_Ico₀ zero_lt_one t
  change F t = g t
  have hleft : F t = F s := congrArg Prod.fst h
  have hright : g t = g s := congrArg Prod.snd h
  rw [hleft, hright]
  change onUnitCircle (intervalPeriodization f) s = g s
  rw [intervalPeriodization_apply f hs]
  rcases eq_or_lt_of_le hs.1 with h | h
  · subst s
    rw [intervalFunction_eq_zero _ (by simp)]
    simpa only [iteratedDeriv_zero] using (h0 0).symm
  · have hs' : s ∈ Ioo (0 : ℝ) 1 := ⟨h, hs.2⟩
    rw [intervalFunction_apply f hs', hf, unitCoordinate_lineCoordinate hs']

/-- Compactification and then periodization identify the real Schwartz space with
the closed subspace of rapid sequences whose Fourier moments vanish. -/
private theorem periodized_fourier_embedding :
    ∃ F : 𝓢(ℝ, ℂ) →L[ℂ] RapidDecaySequence 1, IsEmbedding F ∧
      ∀ c : RapidDecaySequence 1, c ∈ Set.range F ↔ ∀ j : ℕ, HasSum (fun n : ℤ ↦
        fourierFrequency n ^ j * c (fun _ ↦ n)) 0 := by
  obtain ⟨E, hE⟩ := cyclicSchwartz_fourier_equiv_rapidDecay
  let F := E.toContinuousLinearMap.comp intervalPeriodization
  have hF (f : 𝓢(ℝ, ℂ)) (n : ℤ) :
      F f (fun _ ↦ n) = fourierCoeffOn zero_lt_one
        (fun x : ℝ ↦ onUnitCircle (intervalPeriodization f) x) n := by
    let i := Equiv.intEquivNat n
    have hi : latticeIndex i = fun _ ↦ n := by
      change (fun _ ↦ Equiv.intEquivNat.symm (Equiv.intEquivNat n)) = _
      rw [Equiv.symm_apply_apply]
    have h := hE (intervalPeriodization f) i
    rw [hi] at h
    refine h.trans ?_
    change fourierCoeff (onUnitCircle (intervalPeriodization f)) (Equiv.intEquivNat.symm i) = _
    rw [show i = Equiv.intEquivNat n from rfl, Equiv.symm_apply_apply]
    exact (fourierCoeffOn_eq_of_lift _ _).symm
  have hRange (c : RapidDecaySequence 1) : c ∈ Set.range F ↔
      ∀ j : ℕ, HasSum (fun n : ℤ ↦ fourierFrequency n ^ j * c (fun _ ↦ n)) 0 := by
    constructor
    · rintro ⟨f, rfl⟩
      obtain ⟨hs, hp, hflat⟩ := intervalPeriodization_flat f
      exact (exists_flat_periodic_fourierCoeffOn_iff (F f)).mp
        ⟨_, hs, hp, hflat, fun n ↦ (hF f n).symm⟩
    · intro h
      obtain ⟨g, hg, hp, h0, hc⟩ := (exists_flat_periodic_fourierCoeffOn_iff c).mpr h
      obtain ⟨f, hf⟩ := intervalPeriodization_surj_flat hg hp h0
      refine ⟨f, Subtype.ext (funext fun a ↦ ?_)⟩
      have ha : a = fun _ ↦ a 0 := funext fun i ↦ congrArg a (Subsingleton.elim i 0)
      change F f a = c a
      rw [ha, hF, funext hf, hc]
  refine ⟨F, ?_, hRange⟩
  let : T2Space PeriodicSchwartz := elementarySchwartz_t2
  have hT2 : T2Space (RapidDecaySequence 1) := E.symm.toHomeomorph.isEmbedding.t2Space
  apply rapid_embedding_of_closed_range F hT2 _ (E.injective.comp intervalPeriodization_injective)
  have heq : Set.range F = ⋂ j : ℕ, {c | fourierMoment j c = 0} := by
    ext c
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, hRange]
    exact forall_congr' fun j ↦
      ⟨fun h ↦ h.tsum_eq, fun h ↦ h ▸ (summable_weighted_coeff c j).of_norm.hasSum⟩
  rw [heq]
  exact isClosed_iInter fun j ↦ isClosed_eq (fourierMoment j).continuous continuous_const

/-- Cofinal lower and upper weights determine all twists continuously. -/
private theorem endpointTwists_embedding (I : Set ℝ) (hI : OrdConnected I) (hne : I.Nonempty) :
    ∃ d : ℕ → I, (∀ a : I, ∃ l u : ℕ, d l ≤ a ∧ a ≤ d u) ∧
      IsEmbedding (fun (f : PositiveRealExponentialDecay I) n ↦ logExponentialDecayTwist I (d n) f) := by
  let : Nonempty I := hne.to_subtype
  let : OrderTopology I := orderTopology_of_ordConnected (ht := hI)
  obtain ⟨lo, _, hlo⟩ := exists_seq_antitone_tendsto_atTop_atBot I
  obtain ⟨hi, _, hhi⟩ := exists_seq_monotone_tendsto_atTop_atTop I
  let r := Equiv.natSumNatEquivNat
  let d : ℕ → I := Sum.elim lo hi ∘ r.symm
  have hEnds (a : I) : ∃ l u : ℕ, d l ≤ a ∧ a ≤ d u := by
    obtain ⟨l, hl⟩ := (hlo.eventually (eventually_le_atBot a)).exists
    obtain ⟨u, hu⟩ := (hhi.eventually (eventually_ge_atTop a)).exists
    refine ⟨r (.inl l), r (.inr u), ?_, ?_⟩
    · simpa only [d, comp_apply, Equiv.symm_apply_apply, Sum.elim_inl] using hl
    · simpa only [d, comp_apply, Equiv.symm_apply_apply, Sum.elim_inr] using hu
  choose l u hlu using hEnds
  let m := ContinuousMonoidHom.id ℝ≥0ˣ
  obtain ⟨e, he⟩ := schwartzBruhat_realCoordinate_equiv positiveRealLogEquiv
  choose A hA using fun a : I ↦ modulationWeight_between_continuous m
    (d (l a)) a (d (u a)) (hlu a).1 (hlu a).2
  let T (f : PositiveRealExponentialDecay I) (n : ℕ) := logExponentialDecayTwist I (d n) f
  let R (g : ℕ → 𝓢(ℝ, ℂ)) (a : I) := e.symm (A a (e (g (l a)), e (g (u a))))
  have hFull := positiveRealExponentialDecay_isEmbedding I hne
  have hT : Continuous T :=
    continuous_pi fun n ↦ (continuous_apply (d n)).comp hFull.continuous
  have hR : Continuous R := continuous_pi fun a ↦
    e.symm.continuous.comp ((A a).continuous.comp
      ((e.continuous.comp (continuous_apply (l a))).prodMk
        (e.continuous.comp (continuous_apply (u a)))))
  have hEq : R ∘ T = fun (f : PositiveRealExponentialDecay I) a ↦ logExponentialDecayTwist I a f := by
    funext f a
    let g (x : ℝ≥0ˣ) := f.val (Real.log (x.val : ℝ))
    have hTwist (b : I) :
        (e (logExponentialDecayTwist I b f)).val = modulationWeight m b g := by
      funext x
      change e (logExponentialDecayTwist I b f) x = (((x.val : ℝ) ^ (b : ℝ) : ℝ) : ℂ) * g x
      rw [he, positiveRealLogEquiv_apply]
      exact (logExponentialDecayTwist_apply I b (show logExponentialDecaySubmodule I from f) _).trans
        (by rw [Real.rpow_def_of_pos (NNReal.coe_pos.mpr (Units.zero_lt x)), mul_comm (b : ℝ)])
    apply e.injective
    change e (e.symm (A a (e (T f (l a)), e (T f (u a))))) = _
    rw [e.apply_symm_apply]
    exact Subtype.ext ((hA a g _ (hTwist _) (hTwist _)).trans (hTwist a).symm)
  have hRT : IsEmbedding (R ∘ T) := hEq.symm ▸ hFull
  exact ⟨d, fun a ↦ ⟨l a, u a, hlu a⟩, IsEmbedding.of_comp hT hR hRT⟩

open scoped SchwartzMap in
/-- Paper: Remark D.3.2.4, p. 1079. The flat periodic realization embeds the real
Schwartz space onto the sequences with vanishing Fourier moments. Using this same
embedding on a countable family of endpoint twists embeds the radial decay space. -/
theorem positiveRealExponentialDecay_flatFourier_endpoints :
    ∃ F : 𝓢(ℝ, ℂ) →L[ℂ] RapidDecaySequence 1, Topology.IsEmbedding F ∧
      (∀ c : RapidDecaySequence 1, c ∈ Set.range F ↔ ∀ j : ℕ, HasSum (fun n : ℤ ↦
        (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)) ^ j * c (fun _ ↦ n)) 0) ∧
      ∀ (I : Set ℝ), Set.OrdConnected I → I.Nonempty →
        ∃ d : ℕ → I, (∀ a : I, ∃ l u : ℕ, d l ≤ a ∧ a ≤ d u) ∧
          Topology.IsEmbedding (fun (f : PositiveRealExponentialDecay I) (n : ℕ) ↦
            F (logExponentialDecayTwist I (d n) f)) := by
  obtain ⟨F, hF, hRange⟩ := periodized_fourier_embedding
  refine ⟨F, hF, hRange, fun I hI hne ↦ ?_⟩
  obtain ⟨d, hd, hTwists⟩ := endpointTwists_embedding I hI hne
  exact ⟨d, hd, (Topology.IsEmbedding.piMap fun _ : ℕ ↦ hF).comp hTwists⟩

end FlatFourier

section InvariantDiff

open Multiplicative Topology

/-- Twisting a first derivative gives the derivative of the twist minus a scalar multiple
of the twist itself. The scalar is independent of the function. -/
private theorem weight_directionalDeriv
    {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] (m : G →ₜ* ℝ≥0ˣ) (b : LCATopologicalLie G) (a : ℝ) :
    ∃ z : ℂ, ∀ f : bruhatSmoothSubmodule (G := G),
      modulationWeight m a (bruhatFirstOrder b f).val =
        bruhatDirectionalDeriv b (modulationWeight m a f.val) - z • modulationWeight m a f.val := by
  let w (x : G) : ℝ := ((m x).val : ℝ) ^ a
  have hPos (x : G) : 0 < ((m x).val : ℝ) := NNReal.coe_pos.mpr (Units.zero_lt _)
  let logOrbit : ℝ →+ ℝ := AddMonoidHom.mk'
    (fun t ↦ Real.log ((m (b (Multiplicative.ofAdd t))).val : ℝ)) (by
      intro s t
      simp only [ofAdd_add, map_mul, Units.val_mul, NNReal.coe_mul]
      exact Real.log_mul (hPos _).ne' (hPos _).ne')
  have hLogContinuous : Continuous logOrbit :=
    (NNReal.continuous_coe.comp (Units.continuous_val.comp
      (m.continuous.comp (b.continuous.comp continuous_ofAdd)))).log
      fun _ ↦ (hPos _).ne'
  have hLog (t : ℝ) : logOrbit t = t * logOrbit 1 := by
    simpa only [smul_eq_mul, mul_one] using map_real_smul logOrbit hLogContinuous t (1 : ℝ)
  let c := logOrbit 1 * a
  have hOrbit (x : G) (t : ℝ) :
      w (x * b (Multiplicative.ofAdd t)) = w x * Real.exp (t * c) := by
    unfold w
    rw [map_mul, Units.val_mul, NNReal.coe_mul,
      Real.mul_rpow (hPos x).le (hPos _).le, Real.rpow_def_of_pos (hPos (b _))]
    change _ * Real.exp (logOrbit t * a) = _
    rw [hLog, mul_assoc]
  have hw (x : G) : HasDerivAt (fun t : ℝ ↦ (w (x * b (Multiplicative.ofAdd t)) : ℂ))
      ((w x * c : ℝ) : ℂ) 0 := by
    have h := (((hasDerivAt_id (0 : ℝ)).mul_const c).exp.const_mul (w x)).ofReal_comp
    simpa only [id, zero_mul, Real.exp_zero, one_mul, hOrbit] using h
  refine ⟨(c : ℂ), fun f ↦ ?_⟩
  let F := modulationWeight m a f.val
  funext x
  have h := ((hw x).fun_mul (hasDerivAt_bruhatDirectionalDeriv b
    ((mem_bruhatSmoothSubmodule_iff f.val).1 f.property 1) x)).deriv
  change bruhatDirectionalDeriv b F x =
    ((w x * c : ℝ) : ℂ) * f.val (x * b (Multiplicative.ofAdd 0)) +
      (w (x * b (Multiplicative.ofAdd 0)) : ℂ) * bruhatDirectionalDeriv b f.val x at h
  simp only [ofAdd_zero, map_one, mul_one, Complex.ofReal_mul] at h
  change (w x : ℂ) * bruhatDirectionalDeriv b f.val x =
    bruhatDirectionalDeriv b F x - (c : ℂ) * ((w x : ℂ) * f.val x)
  rw [h]
  ring

/-- The weighted coordinates of the restricted derivative are continuous linear
combinations of the corresponding twisted function and its derivative. -/
private theorem decay_directionalDeriv_lift
    {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] (m : G →ₜ* ℝ≥0ˣ)
    (I : Set ℝ) (hne : I.Nonempty) (b : LCATopologicalLie G) :
    ∃ L : modulatedExponentialDecaySubmodule m I →ₗ[ℂ] modulatedExponentialDecaySubmodule m I,
      (∀ f, (L f).val = bruhatDirectionalDeriv b f.val) ∧
      ∀ a : I, ∃ A : SchwartzBruhat G →L[ℂ] SchwartzBruhat G,
        ∀ f, modulatedExponentialDecayTwist m I a (L f) =
          A (modulatedExponentialDecayTwist m I a f) := by
  let M := modulatedExponentialDecaySubmodule m I
  let J : M →ₗ[ℂ] bruhatSmoothSubmodule :=
    M.subtype.codRestrict _ (modulatedExponentialDecay_mem_bruhatSmooth m I hne)
  obtain ⟨B, hB⟩ := bruhatFirstOrder_schwartz b
  choose z hz using fun a : I ↦ weight_directionalDeriv m b (a : ℝ)
  let A (a : I) : SchwartzBruhat G →L[ℂ] SchwartzBruhat G :=
    B - z a • ContinuousLinearMap.id ℂ _
  have hA (a : I) (f : M) :
      (A a (modulatedExponentialDecayTwist m I a f)).val =
        modulationWeight m a (bruhatFirstOrder b (J f)).val := by
    rw [hz a (J f)]
    funext x
    change B (modulatedExponentialDecayTwist m I a f) x -
      z a * modulatedExponentialDecayTwist m I a f x = _
    rw [hB]
    rfl
  let L : M →ₗ[ℂ] M :=
    (bruhatSmoothSubmodule.subtype.comp ((bruhatFirstOrder b).comp J)).codRestrict M (by
      intro f
      refine (Submodule.mem_iInf _).2 fun a ↦ Submodule.mem_comap.2 ?_
      change modulationWeight m a (bruhatFirstOrder b (J f)).val ∈ schwartzBruhatSubmodule G
      rw [← hA]
      exact (A a (modulatedExponentialDecayTwist m I a f)).property)
  exact ⟨L, fun _ ↦ rfl, fun a ↦ ⟨A a, fun f ↦ Subtype.ext (hA a f).symm⟩⟩

/-- Directional differentiation descends to each compact quotient and is continuous
for the final seminorm topology. -/
private theorem decay_directionalDeriv_continuous
    {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] (m : G →ₜ* ℝ≥0ˣ)
    (I : Set ℝ) (hne : I.Nonempty) (b : LCATopologicalLie G) :
    ∃ T : ModulatedExponentialDecay m I →L[ℂ] ModulatedExponentialDecay m I,
      ∀ f, (T f).val = bruhatDirectionalDeriv b f.val := by
  let E := ModulatedExponentialDecay m I
  let K := {k : Subgroup G // IsCompact (k : Set G) ∧ IsCompactlyGeneratedGroup (lcaAnnihilator k)}
  let J (k : K) : ModulatedExponentialDecayStage m I k →ₗ[ℂ] E :=
    modulatedExponentialDecayStageInclusion m I k
  obtain ⟨L, hL, _⟩ := decay_directionalDeriv_lift m I hne b
  let T : E →ₗ[ℂ] E := L
  refine ⟨⟨T, ?_⟩, hL⟩
  let P := {p : Seminorm ℂ (modulatedExponentialDecaySubmodule m I) //
    ∀ k : K, Continuous (p ∘ J k)}
  have hE := withGeneratingSeminorms_spec _ (Subtype.val : P → _)
  refine hE.continuous_of_continuous_comp T fun p ↦ ?_
  let q : Seminorm ℂ E := p.val.comp T
  change Continuous q
  refine hE.continuous_seminorm (⟨q, fun k ↦ ?_⟩ : P)
  let : IsClosed (k.val : Set G) := k.property.1.isClosed
  let n := quotientModulation m k.val k.property.1
  let π : G →ₜ* (G ⧸ k.val) := ⟨QuotientGroup.mk' k.val, QuotientGroup.continuous_mk⟩
  let b' := π.comp b
  obtain ⟨U, hU, hweight⟩ := decay_directionalDeriv_lift n I hne b'
  let stage := ModulatedExponentialDecayStage m I k
  let S : stage →ₗ[ℂ] stage := U
  have hstage := ModulatedExponentialDecayStage.withSeminorms m I k
  have htwist (a : I) : Continuous (fun f : stage ↦ modulatedExponentialDecayTwist n I a f) := by
    let W : stage →ₗ[ℂ] SchwartzBruhat (G ⧸ k.val) := modulatedExponentialDecayTwist n I a
    exact (PolynormableSpace.withSeminorms ℂ _).continuous_of_continuous_comp W
      fun p ↦ hstage.continuous_seminorm (a, p)
  have hS : Continuous S := by
    refine hstage.continuous_of_continuous_comp S ?_
    rintro ⟨a, r⟩
    obtain ⟨A, hA⟩ := hweight a
    exact (r.property.comp (A.continuous.comp (htwist a))).congr fun f ↦
      congrArg r.val (hA f).symm
  refine ((p.property k).comp hS).congr fun f ↦ congrArg p.val (Subtype.ext ?_)
  funext x
  calc
    (U f).val (x : G ⧸ k.val) = bruhatDirectionalDeriv b' f.val (x : G ⧸ k.val) :=
      congrFun (hU f) _
    _ = bruhatDirectionalDeriv b (J k f).val x := by
      unfold bruhatDirectionalDeriv
      congr 1
    _ = (L (J k f)).val x := (congrFun (hL (J k f)) x).symm

-- The signature records the hypotheses of the remark. Continuity needs only nonemptiness of I.
set_option linter.unusedVariables false in
/-- Paper: Remark D.3.4.1, p. 1102. On a positive-real-modulated group, every
invariant differential operator restricts to a continuous linear endomorphism for
the locally convex inductive topology of the exponential decay space. -/
theorem modulatedExponentialDecay_continuous_invariantDiff
    {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [SecondCountableTopology G] (m : G →ₜ* ℝ≥0ˣ)
    (hm : IsModulation m) (hms : Function.Surjective m)
    (I : Set ℝ) (hInt : Set.OrdConnected I) (hne : I.Nonempty) (D : bruhatDiffAlgebra G) :
    ∃ T : ModulatedExponentialDecay m I →L[ℂ] ModulatedExponentialDecay m I,
      ∀ f : ModulatedExponentialDecay m I,
        (T f).val = (D.val ⟨f.val, modulatedExponentialDecay_mem_bruhatSmooth m I hne f⟩).val := by
  refine Algebra.adjoin_induction
    (p := fun (A : Module.End ℂ (bruhatSmoothSubmodule (G := G))) _ ↦
      ∃ T : ModulatedExponentialDecay m I →L[ℂ] ModulatedExponentialDecay m I,
        ∀ f : ModulatedExponentialDecay m I,
          (T f).val = (A ⟨f.val, modulatedExponentialDecay_mem_bruhatSmooth m I hne f⟩).val)
    ?_ ?_ ?_ ?_ D.property
  · rintro _ ⟨b, rfl⟩
    exact decay_directionalDeriv_continuous m I hne b
  · intro z
    exact ⟨z • ContinuousLinearMap.id ℂ _, fun _ ↦ rfl⟩
  · rintro A B _ _ ⟨S, hS⟩ ⟨T, hT⟩
    refine ⟨S + T, fun f ↦ ?_⟩
    exact congrArg₂ (· + ·) (hS f) (hT f)
  · rintro A B _ _ ⟨S, hS⟩ ⟨T, hT⟩
    refine ⟨S.comp T, fun f ↦ ?_⟩
    exact (hS (T f)).trans (congrArg (fun g ↦ (A g).val) (Subtype.ext (hT f)))

end InvariantDiff

end RiemannMasullo
