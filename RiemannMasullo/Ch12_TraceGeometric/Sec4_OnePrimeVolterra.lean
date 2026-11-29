module

public import RiemannMasullo.AppC_LCTVS.Sec3b_HilbertSchmidtProduct
public import RiemannMasullo.Ch12_TraceGeometric.Sec4_OnePrimeDilationRow
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-! # A Volterra factor for the smoothed one-prime boundary rows

A kernel on a bounded frequency interval is the sum of its value at the left
endpoint and the integral of its frequency derivative. The corresponding operator
is the sum of a rank-one operator and a product of Hilbert–Schmidt operators.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace SchwartzMap

namespace RiemannMasullo.OnePrimePW

local notation "m" => (volume : Measure ℝ)
local notation "H" => Lp ℂ 2 m
local notation "μ₂" => Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)

/-- A synthesis kernel restricted to the source frequency interval. -/
def onePrimeRestrictedKernel (a b : ℝ) (K : ℝ → ℝ → ℂ) (z : ℝ × ℝ) : ℂ :=
  (Ioc a b).indicator (K z.1) z.2

/-- The bounded triangular integration kernel on the frequency interval. -/
def onePrimeVolterraKernel (a b : ℝ) (z : ℝ × ℝ) : ℂ :=
  {z : ℝ × ℝ | z.1 ∈ Ioc a b ∧ z.2 ∈ Ioc a b ∧ z.1 ≤ z.2}.indicator (fun _ ↦ 1) z

/-- The triangle kernel is square integrable because its rectangle has finite measure. -/
theorem onePrimeVolterraKernel_memLp (a b : ℝ) : MemLp (onePrimeVolterraKernel a b) 2 μ₂ := by
  let S : Set (ℝ × ℝ) := {z | z.1 ∈ Ioc a b ∧ z.2 ∈ Ioc a b ∧ z.1 ≤ z.2}
  have hS : MeasurableSet S :=
    (measurable_fst measurableSet_Ioc).inter
      ((measurable_snd measurableSet_Ioc).inter (measurableSet_le measurable_fst measurable_snd))
  have hrect : μ₂ (Ioc a b ×ˢ Ioc a b) < ⊤ := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_lt_top measure_Ioc_lt_top measure_Ioc_lt_top
  have hsub : S ⊆ Ioc a b ×ˢ Ioc a b := fun _ hz ↦ ⟨hz.1, hz.2.1⟩
  have hSfin : μ₂ S < ⊤ := (measure_mono hsub).trans_lt hrect
  let : IsFiniteMeasure (Measure.restrict μ₂ S) :=
    isFiniteMeasure_restrict.mpr hSfin.ne
  exact (memLp_indicator_iff_restrict hS.nullMeasurableSet).2 (memLp_const (1 : ℂ))

/-- The left-endpoint contribution is the constant-frequency functional times
the left-endpoint output vector. -/
def onePrimeVolterraBoundary (a b : ℝ) (k₀ : H) : H →L[ℂ] H :=
  (innerSL ℂ (indicatorConstLp (s := Ioc a b) 2 measurableSet_Ioc
    measure_Ioc_lt_top.ne (1 : ℂ))).smulRight k₀

private theorem onePrimeVolterraBoundary_apply_ae (a b : ℝ) (f : H) (k : ℝ → ℂ)
    (hk : MemLp k 2 m) :
    ∀ᵐ x ∂m, onePrimeVolterraBoundary a b (hk.toLp k) f x =
      k x * ∫ t in Ioc a b, f t := by
  rw [onePrimeVolterraBoundary, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    L2.inner_indicatorConstLp_one]
  filter_upwards [Lp.coeFn_smul (∫ t in Ioc a b, f t) (hk.toLp k), hk.coeFn_toLp] with x hx hy
  rw [hx]
  change (∫ t in Ioc a b, f t) * (hk.toLp k) x = _
  rw [hy, mul_comm]

private theorem volterra_row_memLp (d : Lp ℂ 2 μ₂) :
    ∀ᵐ x ∂m, MemLp (fun s ↦ d (x, s)) 2 m := by
  have h := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable d)).mp (Lp.memLp d)
  filter_upwards [h.prod_right_ae] with x hx
  exact (memLp_two_iff_integrable_sq_norm
    ((Lp.stronglyMeasurable d).comp_measurable
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable).mpr hx

private theorem integral_volterraKernel (a b : ℝ) (K D : ℝ → ℝ → ℂ) (x t : ℝ)
    (hderiv : ∀ s ∈ Icc a b, HasDerivAt (K x) (D x s) s)
    (hcont : ContinuousOn (D x) (Icc a b)) :
    (∫ s, onePrimeRestrictedKernel a b D (x, s) * onePrimeVolterraKernel a b (s, t)) =
      (Ioc a b).indicator (fun t ↦ K x t - K x a) t := by
  by_cases ht : t ∈ Ioc a b
  · have hI : uIcc a t ⊆ Icc a b := by
      rw [uIcc_of_le ht.1.le]
      exact Icc_subset_Icc le_rfl ht.2
    have heq (s : ℝ) :
        onePrimeRestrictedKernel a b D (x, s) * onePrimeVolterraKernel a b (s, t) =
          (Ioc a t).indicator (D x) s := by
      by_cases hs : s ∈ Ioc a t
      · have hs' : s ∈ Ioc a b := ⟨hs.1, hs.2.trans ht.2⟩
        have htri : (s, t) ∈ {z : ℝ × ℝ | z.1 ∈ Ioc a b ∧ z.2 ∈ Ioc a b ∧ z.1 ≤ z.2} :=
          ⟨hs', ht, hs.2⟩
        rw [onePrimeRestrictedKernel, onePrimeVolterraKernel, indicator_of_mem hs',
          indicator_of_mem htri, indicator_of_mem hs, mul_one]
      · have hs' : (s, t) ∉ {z : ℝ × ℝ | z.1 ∈ Ioc a b ∧ z.2 ∈ Ioc a b ∧ z.1 ≤ z.2} := by
          rintro ⟨hs', _, hst⟩
          exact hs ⟨hs'.1, hst⟩
        rw [onePrimeVolterraKernel, indicator_of_notMem hs', indicator_of_notMem hs, mul_zero]
    simp_rw [heq]
    rw [integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le ht.1.le,
      indicator_of_mem ht]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs ↦ hderiv s (hI hs)) (hcont.mono hI).intervalIntegrable
  · have hzero (s : ℝ) : onePrimeVolterraKernel a b (s, t) = 0 := by
      have htri : (s, t) ∉ {z : ℝ × ℝ | z.1 ∈ Ioc a b ∧ z.2 ∈ Ioc a b ∧ z.1 ≤ z.2} :=
        fun h ↦ ht h.2.1
      rw [onePrimeVolterraKernel, indicator_of_notMem htri]
    simp_rw [hzero, mul_zero, integral_zero, indicator_of_notMem ht]

/-- The frequency-restricted synthesis operator is a rank-one boundary term plus
the product of the derivative kernel with the fixed Volterra kernel. -/
theorem onePrimeVolterra_factor (a b : ℝ) (K D : ℝ → ℝ → ℂ)
    (hK : MemLp (onePrimeRestrictedKernel a b K) 2 μ₂)
    (hD : MemLp (onePrimeRestrictedKernel a b D) 2 μ₂)
    (h₀ : MemLp (fun x ↦ K x a) 2 m)
    (hdiff : ∀ᵐ x ∂m, ∀ t ∈ Icc a b, HasDerivAt (K x) (D x t) t)
    (hcont : ∀ᵐ x ∂m, ContinuousOn (D x) (Icc a b)) :
    let k := hK.toLp _
    let d := hD.toLp _
    let v := (onePrimeVolterraKernel_memLp a b).toLp _
    (integralKernelOperator m k).val =
      onePrimeVolterraBoundary a b (h₀.toLp (fun x ↦ K x a)) +
        (integralKernelOperator m d).val.comp (integralKernelOperator m v).val := by
  intro k d v
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  let G := (integralKernelOperator m v).val f
  let B := onePrimeVolterraBoundary a b (h₀.toLp (fun x ↦ K x a))
  let A := (integralKernelOperator m d).val
  have hf0 : IntegrableOn f (Ioc a b) m :=
    integrableOn_Lp_of_measure_ne_top f (by norm_num) measure_Ioc_lt_top.ne
  have hB : ∀ᵐ x ∂m, B f x = K x a * ∫ t in Ioc a b, f t :=
    onePrimeVolterraBoundary_apply_ae a b f _ h₀
  have hVcol : ∀ᵐ t ∂m, ∀ᵐ s ∂m, v (s, t) = onePrimeVolterraKernel a b (s, t) :=
    Measure.ae_ae_of_ae_prod ((Measure.measurePreserving_swap (μ := m) (ν := m)
      ).quasiMeasurePreserving.ae (onePrimeVolterraKernel_memLp a b).coeFn_toLp)
  change ∀ᵐ x ∂m, (integralKernelOperator m k).val f x = (B f + A G) x
  filter_upwards [integralKernelOperator_apply m k f,
    integralKernelOperator_apply m d G, volterra_row_memLp d, Lp.coeFn_add (B f) (A G), hB,
    Measure.ae_ae_of_ae_prod hK.coeFn_toLp, Measure.ae_ae_of_ae_prod hD.coeFn_toLp,
    hdiff, hcont] with x hxk hxd hrow hadd hxB hKrow hDrow hxderiv hxcont
  let integrand (q : ℝ × ℝ) := d (x, q.1) * v q * f q.2
  have hrowSq := (memLp_two_iff_integrable_sq_norm hrow.aestronglyMeasurable).mp hrow
  have hfSq := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)
  have hvSq := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable v)).mp (Lp.memLp v)
  have hm : StronglyMeasurable integrand :=
    (((Lp.stronglyMeasurable d).comp_measurable (measurable_const.prodMk measurable_fst)).mul
      (Lp.stronglyMeasurable v)).mul ((Lp.stronglyMeasurable f).comp_measurable measurable_snd)
  have hint : Integrable integrand μ₂ := by
    refine (((hrowSq.mul_prod hfSq).add hvSq).const_mul (1 / 2 : ℝ)).mono' hm.aestronglyMeasurable ?_
    filter_upwards with q
    dsimp [integrand]
    simp only [norm_mul]
    nlinarith [sq_nonneg (‖d (x, q.1)‖ * ‖f q.2‖ - ‖v q‖)]
  have hinner : ∀ᵐ t ∂m,
      (∫ s, integrand (s, t)) =
        (Ioc a b).indicator (fun t ↦ K x t - K x a) t * f t := by
    filter_upwards [hVcol] with t ht
    dsimp only [integrand]
    rw [integral_mul_const]
    congr 1
    refine (integral_congr_ae ?_).trans (integral_volterraKernel a b K D x t hxderiv hxcont)
    filter_upwards [hDrow, ht] with s hs hst
    rw [hs, hst]
  have hsum : ∀ᵐ t ∂m,
      k (x, t) * f t = K x a * (Ioc a b).indicator f t + ∫ s, integrand (s, t) := by
    filter_upwards [hKrow, hinner] with t ht hpart
    rw [ht, hpart]
    by_cases h : t ∈ Ioc a b
    · simp only [onePrimeRestrictedKernel, indicator_of_mem h]
      ring
    · simp [onePrimeRestrictedKernel, indicator_of_notMem h]
  rw [hxk.2, hadd, Pi.add_apply, hxB, hxd.2, integral_congr_ae hsum,
    integral_add (((integrable_indicator_iff measurableSet_Ioc).mpr hf0).const_mul (K x a))
      hint.integral_prod_right]
  rw [integral_const_mul, integral_indicator measurableSet_Ioc]
  congr 1
  calc
    _ = ∫ s, ∫ t, integrand (s, t) :=
      (integral_prod_symm integrand hint).symm.trans (integral_prod integrand hint)
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [integralKernelOperator_apply m v f] with s hs
      rw [show G s = _ from hs.2, ← integral_const_mul]
      simp [integrand, mul_assoc]

/-- A synthesis operator whose source derivative is a square-integrable kernel
is nuclear when the left-endpoint vector is square integrable. -/
theorem onePrimeVolterra_isNuclear (a b : ℝ) (K D : ℝ → ℝ → ℂ)
    (hK : MemLp (onePrimeRestrictedKernel a b K) 2 μ₂)
    (hD : MemLp (onePrimeRestrictedKernel a b D) 2 μ₂)
    (h₀ : MemLp (fun x ↦ K x a) 2 m)
    (hdiff : ∀ᵐ x ∂m, ∀ t ∈ Icc a b, HasDerivAt (K x) (D x t) t)
    (hcont : ∀ᵐ x ∂m, ContinuousOn (D x) (Icc a b)) :
    IsNuclearOperator (integralKernelOperator m (hK.toLp _)).val := by
  rw [onePrimeVolterra_factor a b K D hK hD h₀ hdiff hcont]
  exact (nuclearEndomorphisms H).add_mem (smulRight_mem_nuclearEndomorphisms _ _)
    (nuclear_hilbertSchmidt_comp _ _)

private theorem square_shellEnvelope_abs_le (x : ℝ) :
    (min (|x| ^ 2) |x|⁻¹) ^ 2 ≤ 2 * (1 + x ^ 2)⁻¹ := by
  have h₀ : 0 ≤ min (|x| ^ 2) |x|⁻¹ :=
    le_min (sq_nonneg _) (inv_nonneg.mpr (abs_nonneg _))
  by_cases hx : |x| ≤ 1
  · have hx₂ : x ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) hx
    have h₁ : min (|x| ^ 2) |x|⁻¹ ≤ 1 := (min_le_left _ _).trans (by rwa [sq_abs])
    have h₂ : (min (|x| ^ 2) |x|⁻¹) ^ 2 ≤ 1 := pow_le_one₀ h₀ h₁
    refine h₂.trans ?_
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    linarith
  · have hx' : 1 < |x| := lt_of_not_ge hx
    have hx₂ : 1 ≤ x ^ 2 := by rw [← sq_abs]; exact one_le_pow₀ hx'.le
    calc
      _ ≤ (|x|⁻¹) ^ 2 := pow_le_pow_left₀ h₀ (min_le_right _ _) 2
      _ = (x ^ 2)⁻¹ := by rw [inv_pow, sq_abs]
      _ ≤ 2 * (1 + x ^ 2)⁻¹ := by
        rw [← one_div, ← div_eq_mul_inv, div_le_div_iff₀
          (zero_lt_one.trans_le hx₂) (by positivity)]
        linarith

private theorem square_norm_le_of_shellEnvelope {M x : ℝ} {z : ℂ}
    (hz : ‖z‖ ≤ M * min (|x| ^ 2) |x|⁻¹) :
    ‖z‖ ^ 2 ≤ (2 * M ^ 2) * (1 + x ^ 2)⁻¹ := by
  calc
    _ ≤ (M * min (|x| ^ 2) |x|⁻¹) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hz 2
    _ = M ^ 2 * (min (|x| ^ 2) |x|⁻¹) ^ 2 := by rw [mul_pow]
    _ ≤ M ^ 2 * (2 * (1 + x ^ 2)⁻¹) :=
      mul_le_mul_of_nonneg_left (square_shellEnvelope_abs_le x) (sq_nonneg _)
    _ = _ := by ring

private theorem memLp_restricted_of_shellEnvelope {a b M : ℝ} (F : ℝ → ℝ → ℂ)
    (hF : Measurable (Function.uncurry F))
    (hbound : ∀ x t, t ∈ Icc a b → ‖F x t‖ ≤ M * min (|x| ^ 2) |x|⁻¹) :
    MemLp (onePrimeRestrictedKernel a b F) 2 μ₂ := by
  have hm : Measurable (onePrimeRestrictedKernel a b F) := by
    convert hF.indicator (measurable_snd (measurableSet_Ioc (a := a) (b := b))) using 1
    ext z
    by_cases hz : z.2 ∈ Ioc a b <;> simp [onePrimeRestrictedKernel, Function.uncurry_def, hz]
  apply (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).2
  have ht : Integrable ((Ioc a b).indicator fun _ ↦ (1 : ℝ)) m :=
    (integrable_indicator_iff measurableSet_Ioc).mpr (integrableOn_const measure_Ioc_lt_top.ne)
  apply ((integrable_inv_one_add_sq.const_mul (2 * M ^ 2)).mul_prod ht).mono'
    (hm.norm.pow_const _).aestronglyMeasurable
  filter_upwards with z
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  by_cases hz : z.2 ∈ Ioc a b
  · simp only [onePrimeRestrictedKernel, indicator_of_mem hz, mul_one]
    exact square_norm_le_of_shellEnvelope (hbound z.1 z.2 (Ioc_subset_Icc_self hz))
  · simp [onePrimeRestrictedKernel, indicator_of_notMem hz]

private theorem onePrimeDilationRow_contDiff_all (p : ℝ) (g : 𝓢(ℝ, ℂ)) (x : ℝ) :
    ContDiff ℝ 1 (onePrimeDilationRow p g x) := by
  unfold onePrimeDilationRow
  exact ((g.smooth 1).comp (contDiff_const.mul contDiff_id)).sub contDiff_const

private theorem onePrimeDilationRow_even_spatial (p : ℝ) (g : 𝓢(ℝ, ℂ))
    (hg : Function.Even g) (x : ℝ) :
    onePrimeDilationRow p g (-x) = onePrimeDilationRow p g x := by
  funext t
  simp only [onePrimeDilationRow, neg_mul, show ∀ u : ℝ, g (-u) = g u from hg]

private theorem onePrimeDilationRow_bounds_abs {p : ℝ} (hp : 1 < p) (g : 𝓢(ℝ, ℂ))
    (hg : Function.Even g) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x t, t ∈ Icc p⁻¹ 1 →
      ‖onePrimeDilationRow p g x t‖ ≤ M * min (|x| ^ 2) |x|⁻¹ ∧
      ‖deriv (onePrimeDilationRow p g x) t‖ ≤ M * min (|x| ^ 2) |x|⁻¹ := by
  obtain ⟨M, hM, hrow⟩ := onePrimeDilationRow_bounds hp g hg
  refine ⟨M, hM, fun x t ht ↦ ?_⟩
  by_cases hx : x = 0
  · subst x
    have hz : onePrimeDilationRow p g 0 = 0 := by
      funext s
      have hlen : 0 < 1 - p⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hp)
      simp only [onePrimeDilationRow, zero_mul, intervalIntegral.integral_const, Pi.zero_apply]
      rw [smul_smul, inv_mul_cancel₀ hlen.ne', one_smul, sub_self]
    simp [hz]
  have h₁ : onePrimeDilationRow p g |x| = onePrimeDilationRow p g x := by
    rcases le_total 0 x with hx' | hx'
    · rw [abs_of_nonneg hx']
    · rw [abs_of_nonpos hx', onePrimeDilationRow_even_spatial _ _ hg]
  obtain ⟨_, _, hb⟩ := hrow |x| (abs_pos.mpr hx)
  simpa only [h₁] using hb t ht

private theorem onePrimeDilationRow_continuous_uncurry (p : ℝ) (g : 𝓢(ℝ, ℂ)) :
    Continuous (Function.uncurry (onePrimeDilationRow p g)) := by
  have hm : Continuous (fun x : ℝ ↦ ∫ t in p⁻¹..1, g (x * t)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := m)
      (f := fun x t ↦ g (x * t))
      (g.continuous.comp (continuous_fst.mul continuous_snd)) p⁻¹ 1
  unfold Function.uncurry onePrimeDilationRow
  exact (g.continuous.comp (continuous_fst.mul continuous_snd)).sub
    ((show Continuous (fun _ : ℝ × ℝ ↦ ((1 - p⁻¹)⁻¹ : ℝ)) from continuous_const).smul
      (hm.comp continuous_fst))

private theorem onePrimeDilationRow_deriv_continuous_uncurry (p : ℝ) (g : 𝓢(ℝ, ℂ)) :
    Continuous (Function.uncurry (fun x t ↦ deriv (onePrimeDilationRow p g x) t)) := by
  have hderiv (x t : ℝ) : deriv (onePrimeDilationRow p g x) t = x • deriv g (x * t) := by
    unfold onePrimeDilationRow
    rw [deriv_sub_const, deriv_comp_mul_left]
  simp only [Function.uncurry_def, hderiv]
  exact continuous_fst.smul (((g.smooth 2).continuous_deriv (by norm_num)).comp
    (continuous_fst.mul continuous_snd))

/-- The untruncated smoothed boundary synthesis is nuclear on full Lebesgue
L², with the centered row as its explicit action kernel. -/
theorem exists_nuclear_onePrimeDilationSynthesis {p : ℝ} (hp : 1 < p) (g : 𝓢(ℝ, ℂ))
    (hg : Function.Even g) :
    ∃ S : nuclearEndomorphisms H, ∀ f : H, ∀ᵐ x ∂m,
      S.val f x = ∫ t in Ioc p⁻¹ 1, onePrimeDilationRow p g x t * f t := by
  let K := onePrimeDilationRow p g
  let D := fun x t ↦ deriv (K x) t
  obtain ⟨M, _, hbound⟩ := onePrimeDilationRow_bounds_abs hp g hg
  have hKc : Continuous (Function.uncurry K) := onePrimeDilationRow_continuous_uncurry p g
  have hDc : Continuous (Function.uncurry D) := onePrimeDilationRow_deriv_continuous_uncurry p g
  have hK := memLp_restricted_of_shellEnvelope K hKc.measurable (fun x t ht ↦ (hbound x t ht).1)
  have hD := memLp_restricted_of_shellEnvelope D hDc.measurable (fun x t ht ↦ (hbound x t ht).2)
  have ht : p⁻¹ ∈ Icc p⁻¹ 1 := ⟨le_rfl, (inv_lt_one_of_one_lt₀ hp).le⟩
  have hm : Continuous (fun x : ℝ ↦ K x p⁻¹) :=
    hKc.comp (continuous_id.prodMk continuous_const)
  have h₀ : MemLp (fun x ↦ K x p⁻¹) 2 m :=
    (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).2 <|
      (integrable_inv_one_add_sq.const_mul (2 * M ^ 2)).mono' (hm.norm.pow 2).aestronglyMeasurable
        (.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact square_norm_le_of_shellEnvelope (hbound x _ ht).1)
  have hdiff : ∀ᵐ x ∂m, ∀ t ∈ Icc p⁻¹ 1, HasDerivAt (K x) (D x t) t :=
    .of_forall fun x t _ ↦ ((onePrimeDilationRow_contDiff_all p g x).differentiable_one t).hasDerivAt
  have hcont : ∀ᵐ x ∂m, ContinuousOn (D x) (Icc p⁻¹ 1) :=
    .of_forall fun x ↦ (hDc.comp ((continuous_const (y := x)).prodMk continuous_id)).continuousOn
  refine ⟨⟨(integralKernelOperator m (hK.toLp _)).val,
    onePrimeVolterra_isNuclear p⁻¹ 1 K D hK hD h₀ hdiff hcont⟩, fun f ↦ ?_⟩
  filter_upwards [integralKernelOperator_apply m (hK.toLp _) f,
    Measure.ae_ae_of_ae_prod hK.coeFn_toLp] with x hxk hx
  rw [hxk.2, ← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  filter_upwards [hx] with t ht'
  rw [ht']
  by_cases hs : t ∈ Ioc p⁻¹ 1 <;> simp [onePrimeRestrictedKernel, K, hs]

end RiemannMasullo.OnePrimePW
