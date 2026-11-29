module

public import RiemannMasullo.ForMathlib.MeasureTheory.Function.L2Space
public import RiemannMasullo.Ch12_TraceGeometric.Sec4_OnePrimeShellPair
import RiemannMasullo.ForMathlib.Analysis.Fourier.Integrable
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! # Spatial dilations for the one-prime shell synthesis -/

public noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform

namespace RiemannMasullo.OnePrimePW

local notation "H" => Lp ℂ 2 (volume : Measure ℝ)

private theorem spatialDilation_measurePreserving (a : ℝ) (ha : 0 < a) :
    MeasurePreserving (fun x : ℝ ↦ a * x) volume
      (ENNReal.ofReal a⁻¹ • (volume : Measure ℝ)) := by
  refine ⟨measurable_const.mul measurable_id, ?_⟩
  simpa only [smul_eq_mul, Module.finrank_self, pow_one, abs_of_pos (inv_pos.mpr ha)] using
    Measure.map_addHaar_smul (volume : Measure ℝ) ha.ne'

private theorem spatialDilation_memLp (a : ℝ) (ha : 0 < a) (f : H) :
    MemLp (fun x : ℝ ↦ f (a * x)) 2 volume :=
  ((Lp.memLp f).smul_measure (c := ENNReal.ofReal a⁻¹) ENNReal.ofReal_ne_top).comp_measurePreserving
    (spatialDilation_measurePreserving a ha)

private def spatialDilationVector (a : ℝ) (ha : 0 < a) (f : H) : H :=
  (spatialDilation_memLp a ha f).toLp (fun x : ℝ ↦ f (a * x))

private theorem spatialDilationVector_apply_ae (a : ℝ) (ha : 0 < a) (f : H) :
    (spatialDilationVector a ha f : ℝ → ℂ) =ᵐ[volume] fun x ↦ f (a * x) :=
  (spatialDilation_memLp a ha f).coeFn_toLp

private theorem spatialDilation_quasiMeasurePreserving (a : ℝ) (ha : 0 < a) :
    QuasiMeasurePreserving (fun x : ℝ ↦ a * x) volume volume :=
  Measure.quasiMeasurePreserving_smul volume ha.ne'

private def spatialDilationLinear (a : ℝ) (ha : 0 < a) : H →ₗ[ℂ] H where
  toFun := spatialDilationVector a ha
  map_add' f g := by
    apply Lp.ext
    have hsum := (spatialDilation_quasiMeasurePreserving a ha).ae_eq_comp (Lp.coeFn_add f g)
    filter_upwards [spatialDilationVector_apply_ae a ha (f + g),
      Lp.coeFn_add (spatialDilationVector a ha f) (spatialDilationVector a ha g),
      spatialDilationVector_apply_ae a ha f, spatialDilationVector_apply_ae a ha g, hsum]
      with x hfg hadd hf hg hs
    exact hfg.trans (hs.trans (by simpa only [Function.comp_apply, Pi.add_apply, hf, hg]
      using hadd.symm))
  map_smul' c f := by
    apply Lp.ext
    have hsmul := (spatialDilation_quasiMeasurePreserving a ha).ae_eq_comp (Lp.coeFn_smul c f)
    filter_upwards [spatialDilationVector_apply_ae a ha (c • f),
      Lp.coeFn_smul c (spatialDilationVector a ha f),
      spatialDilationVector_apply_ae a ha f, hsmul] with x hcf hmul hf hs
    exact hcf.trans (hs.trans (by simpa only [Function.comp_apply, RingHom.id_apply,
      Pi.smul_apply, hf] using hmul.symm))

private theorem norm_spatialDilationVector_sq (a : ℝ) (ha : 0 < a) (f : H) :
    ‖spatialDilationVector a ha f‖ ^ 2 = a⁻¹ * ‖f‖ ^ 2 := by
  let e : ℝ ≃ᵐ ℝ := MeasurableEquiv.smul (isUnit_iff_ne_zero.mpr ha.ne').unit
  have hmap : MeasurePreserving (e : ℝ → ℝ) volume
      (ENNReal.ofReal a⁻¹ • (volume : Measure ℝ)) := spatialDilation_measurePreserving a ha
  calc
    _ = ∫ x, ‖spatialDilationVector a ha f x‖ ^ 2 ∂volume :=
      (L2.integral_sq_norm (𝕜 := ℂ) _).symm
    _ = ∫ x, ‖f (a * x)‖ ^ 2 ∂volume := by
      apply integral_congr_ae
      filter_upwards [spatialDilationVector_apply_ae a ha f] with x hx
      rw [hx]
    _ = ∫ y, ‖f y‖ ^ 2 ∂(ENNReal.ofReal a⁻¹ • (volume : Measure ℝ)) :=
      hmap.integral_comp' (fun y ↦ ‖f y‖ ^ 2)
    _ = _ := by
      rw [integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr ha.le),
        L2.integral_sq_norm (𝕜 := ℂ)]
      exact smul_eq_mul _ _

private theorem spatialDilationLinear_bound (a : ℝ) (ha : 0 < a) (f : H) :
    ‖spatialDilationLinear a ha f‖ ≤ Real.sqrt a⁻¹ * ‖f‖ := by
  have hs : ‖spatialDilationVector a ha f‖ ^ 2 = (Real.sqrt a⁻¹ * ‖f‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (inv_nonneg.mpr ha.le)]
    exact norm_spatialDilationVector_sq a ha f
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp hs.le

/-- Additive spatial dilation on the whole real L² space, in the unweighted
normalization before restriction to the lower window. -/
def spatialDilation (a : ℝ) (ha : 0 < a) : H →L[ℂ] H :=
  (spatialDilationLinear a ha).mkContinuous (Real.sqrt a⁻¹) (spatialDilationLinear_bound a ha)

/-- The bounded additive spatial dilation acts by precomposition almost everywhere. -/
theorem spatialDilation_apply_ae (a : ℝ) (ha : 0 < a) (f : H) :
    (spatialDilation a ha f : ℝ → ℂ) =ᵐ[volume] fun x ↦ f (a * x) :=
  spatialDilationVector_apply_ae a ha f

/-- The summable one-prime shell bound is the square-root change of variables
for Lebesgue measure. -/
theorem norm_spatialDilation_le (a : ℝ) (ha : 0 < a) :
    ‖spatialDilation a ha‖ ≤ Real.sqrt a⁻¹ :=
  (spatialDilationLinear a ha).mkContinuous_norm_le (Real.sqrt_nonneg _)
    (spatialDilationLinear_bound a ha)

private theorem boundaryCell_volume_ne_top (a : ℝ) :
    (volume : Measure ℝ) (Ioc a 1) ≠ ∞ := by simp [Real.volume_Ioc]

private def boundaryCellOne (a : ℝ) : H :=
  indicatorConstLp 2 measurableSet_Ioc (boundaryCell_volume_ne_top a) 1

private def boundaryCellMask (a : ℝ) : H →L[ℂ] H :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL volume ∞ 2 2
    (indicatorConstLp ∞ measurableSet_Ioc (boundaryCell_volume_ne_top a) 1)

private theorem boundaryCellMask_apply_ae (a : ℝ) (f : H) :
    (boundaryCellMask a f : ℝ → ℂ) =ᵐ[volume]
      fun t ↦ (Ioc a 1).indicator (fun _ ↦ (1 : ℂ)) t * f t := by
  let q : Lp ℂ ∞ (volume : Measure ℝ) :=
    indicatorConstLp ∞ measurableSet_Ioc (boundaryCell_volume_ne_top a) 1
  have hq : (q : ℝ → ℂ) =ᵐ[volume] (Ioc a 1).indicator (fun _ ↦ 1) := indicatorConstLp_coeFn
  exact ((ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 2) q f).trans
    (hq.mono fun t ht ↦ congrArg (· * f t) ht)

/-- Restrict a frequency input to the boundary cell and subtract its mean there. -/
def boundaryCenter (a : ℝ) : H →L[ℂ] H :=
  boundaryCellMask a - (↑((1 - a)⁻¹) : ℂ) •
    (innerSL ℂ (boundaryCellOne a)).smulRight (boundaryCellOne a)

/-- The boundary-cell projection vanishes outside the cell and subtracts its mean inside. -/
theorem boundaryCenter_apply_ae (a : ℝ) (f : H) :
    (boundaryCenter a f : ℝ → ℂ) =ᵐ[volume] (Ioc a 1).indicator
      (fun t ↦ f t - (↑((1 - a)⁻¹) : ℂ) * ∫ s in Ioc a 1, f s) := by
  let c : ℂ := ∫ s in Ioc a 1, f s
  have hc : (innerSL ℂ (boundaryCellOne a)) f = c := by
    rw [innerSL_apply_apply]
    exact L2.inner_indicatorConstLp_one measurableSet_Ioc (boundaryCell_volume_ne_top a) f
  have hmask : (boundaryCellMask a f : ℝ → ℂ) =ᵐ[volume]
      fun t ↦ (Ioc a 1).indicator (fun _ ↦ (1 : ℂ)) t * f t := boundaryCellMask_apply_ae a f
  have hone : (boundaryCellOne a : ℝ → ℂ) =ᵐ[volume] (Ioc a 1).indicator (fun _ ↦ 1) :=
    indicatorConstLp_coeFn
  have heq : boundaryCenter a f = boundaryCellMask a f -
      (↑((1 - a)⁻¹) : ℂ) • (c • boundaryCellOne a) := by
    simp only [boundaryCenter, sub_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, hc]
  rw [heq]
  filter_upwards [Lp.coeFn_sub (boundaryCellMask a f)
    ((↑((1 - a)⁻¹) : ℂ) • (c • boundaryCellOne a)),
    Lp.coeFn_smul (↑((1 - a)⁻¹) : ℂ) (c • boundaryCellOne a),
    Lp.coeFn_smul c (boundaryCellOne a), hmask, hone] with t ht hs hg hm h1
  have hinner : (c • boundaryCellOne a) t = c * boundaryCellOne a t := hg
  rw [ht, Pi.sub_apply, hs, Pi.smul_apply, smul_eq_mul, hinner, hm, h1]
  by_cases ht' : t ∈ Ioc a 1 <;> simp [ht', c]

private theorem integrable_boundaryCenter (a : ℝ) (f : H) :
    Integrable (boundaryCenter a f : ℝ → ℂ) := by
  have hf : IntegrableOn (f : ℝ → ℂ) (Ioc a 1) volume :=
    integrableOn_Lp_of_measure_ne_top f one_le_two (boundaryCell_volume_ne_top a)
  have hc : IntegrableOn (fun _ : ℝ ↦ (↑((1 - a)⁻¹) : ℂ) * ∫ s in Ioc a 1, f s)
      (Ioc a 1) volume := integrable_const _
  exact ((integrable_indicator_iff measurableSet_Ioc).mpr (hf.sub hc)).congr
    (boundaryCenter_apply_ae a f).symm

private def realFourier : H →L[ℂ] H :=
  (Lp.fourierTransformₗᵢ ℝ ℂ).toContinuousLinearEquiv.toContinuousLinearMap

private def spatialReflection : H →L[ℂ] H :=
  (Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ _
    (Measure.measurePreserving_neg (volume : Measure ℝ))).toContinuousLinearMap

private def evenFourier : H →L[ℂ] H :=
  (2 : ℂ)⁻¹ • (realFourier + spatialReflection.comp realFourier)

private theorem evenFourier_apply_ae (f : H) (hf : Integrable (f : ℝ → ℂ)) :
    (evenFourier f : ℝ → ℂ) =ᵐ[volume] fun x ↦
      ∫ t, (Real.cos (2 * Real.pi * x * t) : ℂ) * f t := by
  let F := realFourier f
  let hn := Measure.measurePreserving_neg (volume : Measure ℝ)
  have hF : (F : ℝ → ℂ) =ᵐ[volume] (𝓕 (f : ℝ → ℂ)) := fourier_L2_coeFn_of_integrable f hf
  have hneg : (spatialReflection F : ℝ → ℂ) =ᵐ[volume] fun x ↦ F (-x) :=
    Lp.coeFn_compMeasurePreserving F hn
  have hnegF := hn.quasiMeasurePreserving.ae_eq_comp hF
  change ((2 : ℂ)⁻¹ • (F + spatialReflection F) : H) =ᵐ[volume] _
  filter_upwards [Lp.coeFn_smul ((2 : ℂ)⁻¹) (F + spatialReflection F),
    Lp.coeFn_add F (spatialReflection F), hF, hneg, hnegF] with x hx hs hfx hnx hfnx
  have hphase (z : ℝ) : Integrable (fun t ↦
      Complex.exp (↑(-2 * Real.pi * t * z) * Complex.I) * f t) :=
    hf.bdd_mul (c := 1) (by fun_prop)
      (.of_forall fun t ↦ (Complex.norm_exp_ofReal_mul_I (-2 * Real.pi * t * z)).le)
  change F (-x) = 𝓕 (f : ℝ → ℂ) (-x) at hfnx
  rw [hx, Pi.smul_apply, smul_eq_mul, hs, Pi.add_apply, hfx, hnx, hfnx,
    Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul]
  simp only [smul_eq_mul]
  rw [← integral_add (hphase x) (hphase (-x)), ← integral_const_mul]
  apply integral_congr_ae (.of_forall fun t ↦ ?_)
  have hpos : -2 * Real.pi * t * (-x) = 2 * Real.pi * x * t := by ring
  have hminus : -2 * Real.pi * t * x = -(2 * Real.pi * x * t) := by ring
  rw [hpos, hminus, Complex.ofReal_neg, ← add_mul, add_comm, ← Complex.two_cos, Complex.ofReal_cos]
  ring

/-- The unsmoothed one-shell synthesis is an even Fourier transform of the centered
frequency cell. The shell normalization is inserted separately. -/
def centeredCosineBase (a : ℝ) : H →L[ℂ] H :=
  evenFourier.comp (boundaryCenter a)

/-- The one-shell operator has the centered cosine row as its integral kernel. -/
theorem centeredCosineBase_apply_ae {a : ℝ} (ha : a ≤ 1) (f : H) :
    (centeredCosineBase a f : ℝ → ℂ) =ᵐ[volume] fun x ↦
      ∫ t in a..1, (onePrimeCenteredCosine a x t : ℂ) * f t := by
  refine (evenFourier_apply_ae (boundaryCenter a f) (integrable_boundaryCenter a f)).trans
    (.of_forall fun x ↦ ?_)
  let s := Ioc a 1
  let b : ℂ := ↑((1 - a)⁻¹)
  let c : ℂ := ∫ t in s, f t
  let k (t : ℝ) : ℂ := Real.cos (2 * Real.pi * x * t)
  have hk : Continuous k := by unfold k; fun_prop
  have hfi : IntegrableOn (f : ℝ → ℂ) s volume :=
    integrableOn_Lp_of_measure_ne_top f one_le_two (boundaryCell_volume_ne_top a)
  have hki : IntegrableOn k s volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ha).mp (hk.intervalIntegrable a 1)
  have hprod : IntegrableOn (fun t ↦ k t * f t) s volume :=
    hfi.bdd_mul hk.aestronglyMeasurable (.of_forall fun t ↦ by
      simpa only [k, Complex.norm_real, Real.norm_eq_abs] using Real.abs_cos_le_one (2 * Real.pi * x * t))
  have hrow : (fun t ↦ k t * boundaryCenter a f t) =ᵐ[volume]
      s.indicator (fun t ↦ k t * (f t - b * c)) := by
    filter_upwards [boundaryCenter_apply_ae a f] with t ht
    by_cases hm : t ∈ s <;> simp [ht, s, b, c, hm]
  change (∫ t, k t * boundaryCenter a f t) =
    ∫ t in a..1, (onePrimeCenteredCosine a x t : ℂ) * f t
  rw [integral_congr_ae hrow, integral_indicator measurableSet_Ioc,
    intervalIntegral.integral_of_le ha]
  have hcos : (↑(∫ t in Ioc a 1, Real.cos (2 * Real.pi * x * t)) : ℂ) = ∫ t in s, k t :=
    integral_ofReal.symm
  simp only [onePrimeCenteredCosine, intervalIntegral.integral_of_le ha, Complex.ofReal_sub,
    Complex.ofReal_mul]
  rw [hcos]
  change (∫ t in s, k t * (f t - b * c)) =
    ∫ t in s, (k t - b * (∫ y in s, k y)) * f t
  simp_rw [mul_sub, sub_mul]
  rw [integral_sub hprod (hki.mul_const (b * c)), integral_sub hprod (hfi.const_mul _),
    integral_mul_const, integral_const_mul]
  change (∫ t in s, k t * f t) - (∫ t in s, k t) * (b * c) =
    (∫ t in s, k t * f t) - b * (∫ t in s, k t) * c
  ring

end RiemannMasullo.OnePrimePW
