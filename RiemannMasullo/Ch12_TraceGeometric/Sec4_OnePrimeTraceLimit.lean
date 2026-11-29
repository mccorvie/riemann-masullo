module

public import RiemannMasullo.Ch12_TraceGeometric.Sec4_OnePrimeMixedTrace
public import RiemannMasullo.Ch12_TraceGeometric.Sec4_OnePrimeSynthesisDilation
public import RiemannMasullo.Ch12_TraceGeometric.Sec4_OnePrimeVolterra
public import RiemannMasullo.AppC_LCTVS.Sec3b_TraceNormLimit
import RiemannMasullo.Ch12_TraceGeometric.Sec4_OnePrimeLowNuclear
import Mathlib.MeasureTheory.Function.Holder

/-! # Trace-norm convergence of the one-prime shell model -/

public noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal SchwartzMap Topology

namespace RiemannMasullo.OnePrimePW

local notation "ℋ" => Lp ℂ 2 (volume : Measure ℝ)

private def spatialFloorIndicator (X : ℝ) : Lp ℂ ∞ (volume : Measure ℝ) :=
  indicatorConstLp ∞ (μ := (volume : Measure ℝ)) (s := Ioc 0 X)
    measurableSet_Ioc (by simp [Real.volume_Ioc]) 1

private def spatialFloorMask (X : ℝ) : ℋ →L[ℂ] ℋ :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL volume ∞ 2 2 (spatialFloorIndicator X)

private theorem spatialFloorMask_apply (X : ℝ) (f : ℋ) :
    ∀ᵐ x ∂(volume : Measure ℝ), spatialFloorMask X f x =
      (Ioc (0 : ℝ) X).indicator (fun _ ↦ (1 : ℂ)) x * f x := by
  have he : (spatialFloorIndicator X : ℝ → ℂ) =ᵐ[volume]
      (Ioc (0 : ℝ) X).indicator (fun _ ↦ 1) := indicatorConstLp_coeFn
  exact ((ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 2) (spatialFloorIndicator X) f).trans
    (he.mono fun x hx ↦ congrArg (· * f x) hx)

/-- Dilate one shell, restrict to the spatial window, and apply its fixed
cosine normalization. -/
def normalizedShellDilation (p : ℝ) (hp : 1 < p) (X : ℝ) (j : ℕ) : ℋ →L[ℂ] ℋ :=
  ((2 * Real.sqrt (1 - p⁻¹) : ℝ) : ℂ) •
    (spatialFloorMask X).comp (spatialDilation (p ^ j) (pow_pos (zero_lt_one.trans hp) j))

private theorem normalizedShellDilation_norm_le {p : ℝ} (hp : 1 < p) (X : ℝ) (j : ℕ) :
    ‖normalizedShellDilation p hp X j‖ ≤
      (‖((2 * Real.sqrt (1 - p⁻¹) : ℝ) : ℂ)‖ * ‖spatialFloorMask X‖) *
        (Real.sqrt p⁻¹) ^ j := by
  have hp₀ : 0 < p := zero_lt_one.trans hp
  have hpow : ∀ n : ℕ, Real.sqrt (p⁻¹ ^ n) = Real.sqrt p⁻¹ ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', Real.sqrt_mul (inv_nonneg.mpr hp₀.le), ih, pow_succ']
  rw [normalizedShellDilation, norm_smul]
  calc
    _ ≤ ‖((2 * Real.sqrt (1 - p⁻¹) : ℝ) : ℂ)‖ *
        (‖spatialFloorMask X‖ * Real.sqrt ((p ^ j)⁻¹)) :=
      mul_le_mul_of_nonneg_left
        (ContinuousLinearMap.opNorm_comp_le _ _ |>.trans
          (mul_le_mul_of_nonneg_left (norm_spatialDilation_le _ (pow_pos hp₀ _)) (norm_nonneg _)))
        (norm_nonneg _)
    _ = (‖((2 * Real.sqrt (1 - p⁻¹) : ℝ) : ℂ)‖ * ‖spatialFloorMask X‖) *
        (Real.sqrt p⁻¹) ^ j := by rw [← inv_pow, hpow, mul_assoc]

/-- In coordinates a normalized shell is the spatially restricted dilated input. -/
theorem normalizedShellDilation_apply {p : ℝ} (hp : 1 < p) (X : ℝ) (j : ℕ) (f : ℋ) :
    ∀ᵐ x ∂(volume : Measure ℝ), normalizedShellDilation p hp X j f x =
      (Ioc 0 X).indicator (fun x ↦ ((2 * Real.sqrt (1 - p⁻¹) : ℝ) : ℂ) * f (p ^ j * x)) x := by
  let D := spatialDilation (p ^ j) (pow_pos (zero_lt_one.trans hp) j)
  let M := spatialFloorMask X
  let c : ℂ := ↑(2 * Real.sqrt (1 - p⁻¹))
  filter_upwards [Lp.coeFn_smul c (M (D f)), spatialFloorMask_apply X (D f),
    spatialDilation_apply_ae _ _ f]
    with x hx hxM hxD
  change (c • M (D f)) x = _
  have hxM' : (M (D f)) x = (Ioc (0 : ℝ) X).indicator (fun _ ↦ (1 : ℂ)) x * D f x := hxM
  change D f x = f (p ^ j * x) at hxD
  rw [hx, Pi.smul_apply, smul_eq_mul, hxM', hxD]
  by_cases h : x ∈ Ioc (0 : ℝ) X <;> simp [h, c]

private theorem intervalIntegrable_row_mul {a b : ℝ} (hab : a ≤ b)
    {r : ℝ → ℂ} (hr : Continuous r) (f : ℋ) :
    IntervalIntegrable (fun t ↦ r t * f t) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  have : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioc a b)) :=
    isFiniteMeasure_restrict.mpr (by simp [Real.volume_Ioc])
  have hf := ((Lp.memLp f).mono_measure (Measure.restrict_le_self (s := Ioc a b))).integrable
    (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hr.continuousOn
  exact (hf.norm.const_mul C).mono' (hr.aestronglyMeasurable.mul hf.aestronglyMeasurable)
    ((ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc).mono fun t ht ↦ by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hC t (Ioc_subset_Icc_self ht)) (norm_nonneg _))

/-- A sum of normalized dilations agrees with the finite window kernel of a
base synthesis, for either the raw or the smoothed row. -/
theorem sum_normalizedShellDilation_comp_eq_windowSynthesis {p a b : ℝ}
    (hp : 1 < p) (hab : a ≤ b) (X : ℝ) (n : ℕ) (r : ℝ × ℝ → ℂ)
    (hr : Continuous r) (T : ℋ →L[ℂ] ℋ)
    (hT : ∀ f : ℋ, ∀ᵐ x ∂(volume : Measure ℝ), T f x = ∫ t in a..b, r (x, t) * f t)
    (s : ℝ × ℝ → ℂ) (hs : Continuous s)
    (hrow : ∀ x t, s (x, t) = ((2 * Real.sqrt (1 - p⁻¹) : ℝ) : ℂ) *
      ∑ j ∈ Finset.range n, r (p ^ j * x, t)) :
    (∑ j ∈ Finset.range n, (normalizedShellDilation p hp X j).comp T) =
      (windowSynthesis X a b s hs).val := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  let c : ℂ := ↑(2 * Real.sqrt (1 - p⁻¹))
  let L := fun j : ℕ ↦ normalizedShellDilation p hp X j (T f)
  have hj (j : ℕ) : ∀ᵐ x ∂(volume : Measure ℝ), L j x =
      (Ioc 0 X).indicator (fun x ↦ c * ∫ t in a..b, r (p ^ j * x, t) * f t) x := by
    have hpj : (p ^ j : ℝ) ≠ 0 := (pow_pos (zero_lt_one.trans hp) j).ne'
    have ht := (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) hpj).ae (hT f)
    filter_upwards [normalizedShellDilation_apply hp X j (T f), ht] with x hx hxt
    change T f (p ^ j * x) = _ at hxt
    change L j x = _ at hx
    rw [hx]
    by_cases h : x ∈ Ioc (0 : ℝ) X <;> simp [h, hxt, c]
  have hn := ae_all_iff.2 hj
  have hsum : (∑ j ∈ Finset.range n, (normalizedShellDilation p hp X j).comp T) f =
      ∑ j ∈ Finset.range n, L j := by
    simp [L]
  rw [hsum]
  filter_upwards [windowSynthesis_apply hab s hs f, Lp.coeFn_fun_finsetSum (Finset.range n) L, hn]
    with x hx hL hrowAE
  rw [hx, hL]
  simp_rw [hrowAE]
  by_cases hx' : x ∈ Ioc (0 : ℝ) X
  · simp only [indicator_of_mem hx']
    have hri (j : ℕ) : IntervalIntegrable (fun t ↦ r (p ^ j * x, t) * f t) volume a b :=
      intervalIntegrable_row_mul hab (hr.comp (continuous_const.prodMk continuous_id)) f
    simp_rw [hrow, mul_assoc, Finset.sum_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_finsetSum (fun j _ ↦ hri j), Finset.mul_sum]
    rfl
  · simp [hx']

/-- Paper: Theorem 12.4.1.1, Step III, p. 517. The full paired one-prime
synthesis is nuclear, with trace equal to the integral of the low-band and
one-sided shell densities. Finite shell products converge to it in trace norm.
Reconstruction: The assertion is about the ordinary coordinate model.
The remaining arithmetic chart comparison must identify its trace with
that of the actual quotient compression. -/
theorem exists_finiteFullOnePrime_traceNorm_limit {p X : ℝ} (hp : 1 < p) (hX : 0 ≤ X)
    (g : 𝓢(ℝ, ℂ)) (hg : Function.Even g) :
    ∃ A₀ T : nuclearEndomorphisms ℋ,
      (∀ f : ℋ, ∀ᵐ x ∂(volume : Measure ℝ),
        A₀.val f x = ∫ t in p⁻¹..1, onePrimeDilationRow p g x t * f t) ∧
      T.val = ((lowRawSynthesis p X).val +
        ∑' j, (normalizedShellDilation p hp X j).comp (centeredCosineBase p⁻¹)).adjoint *
        ((lowSmoothedSynthesis p X g).val + ∑' j, (normalizedShellDilation p hp X j).comp A₀.val) ∧
      Tendsto (fun n ↦ traceNorm (finiteFullOnePrimeProduct p X g n - T)) atTop (𝓝 0) ∧
      hilbertTrace T = Isolated.onePrimeLowerCutoffScalar p g X := by
  let D := normalizedShellDilation p hp X
  let R₀ := centeredCosineBase p⁻¹
  let R := fun j ↦ (D j).comp R₀
  have h₁ : p⁻¹ ≤ 1 := (inv_lt_one_of_one_lt₀ hp).le
  obtain ⟨A₀, hA₀⟩ := exists_nuclear_onePrimeDilationSynthesis hp g hg
  have hA₀' (f : ℋ) : ∀ᵐ x ∂(volume : Measure ℝ),
      A₀.val f x = ∫ t in p⁻¹..1, onePrimeDilationRow p g x t * f t := by
    simpa only [intervalIntegral.integral_of_le h₁] using hA₀ f
  let A := fun j ↦ leftMulNuclearEndomorphism (D j) A₀
  let C : ℝ := ‖((2 * Real.sqrt (1 - p⁻¹) : ℝ) : ℂ)‖ * ‖spatialFloorMask X‖
  let q : ℝ := Real.sqrt p⁻¹
  have hq₀ : Real.sqrt p⁻¹ < 1 := (Real.sqrt_lt' zero_lt_one).mpr
    (by simpa only [one_pow] using inv_lt_one_of_one_lt₀ hp)
  have hq := summable_geometric_of_lt_one (Real.sqrt_nonneg p⁻¹) hq₀
  have hD (j : ℕ) : ‖D j‖ ≤ C * q ^ j := normalizedShellDilation_norm_le hp X j
  have hRsum : Summable (fun j ↦ ‖R j‖) :=
    ((hq.mul_left C).mul_right ‖R₀‖).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun j ↦
      (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right (hD j) (norm_nonneg _))
  let : Norm (nuclearEndomorphisms ℋ) := ⟨traceNorm⟩
  have hApos (B : nuclearEndomorphisms ℋ) : 0 ≤ traceNorm B :=
    (traceNorm_normedSpaceCore (H := ℋ)).norm_nonneg B
  have hAsum : Summable (fun j ↦ traceNorm (A j)) :=
    ((hq.mul_left C).mul_right (traceNorm A₀)).of_nonneg_of_le (fun j ↦ hApos (A j)) fun j ↦
      (traceNorm_mul_left_le (D j) A₀).trans (mul_le_mul_of_nonneg_right (hD j) (hApos A₀))
  have hr (n : ℕ) :
      (∑ j ∈ Finset.range n, R j) =
        (windowSynthesis X p⁻¹ 1 (finiteShellCosineRow p n) (continuous_finiteShellCosineRow p n)).val :=
    sum_normalizedShellDilation_comp_eq_windowSynthesis hp h₁ X n
      (fun z ↦ (onePrimeCenteredCosine p⁻¹ z.1 z.2 : ℂ))
      (Complex.continuous_ofReal.comp (centeredCosine_continuous p⁻¹)) R₀
      (centeredCosineBase_apply_ae h₁)
      (finiteShellCosineRow p n) (continuous_finiteShellCosineRow p n) (fun _ _ ↦ rfl)
  have ha (n : ℕ) :
      (∑ j ∈ Finset.range n, A j).val =
        (windowSynthesis X p⁻¹ 1 (finiteShellDilationRow p g n)
          (continuous_finiteShellDilationRow p g n)).val := by
    rw [Submodule.coe_sum]
    change (∑ j ∈ Finset.range n, (D j).comp A₀.val) = _
    exact sum_normalizedShellDilation_comp_eq_windowSynthesis hp h₁ X n
      (fun z ↦ onePrimeDilationRow p g z.1 z.2) (dilationRow_continuous p g)
      A₀.val hA₀' (finiteShellDilationRow p g n) (continuous_finiteShellDilationRow p g n)
      (fun _ _ ↦ by simp only [finiteShellDilationRow, Complex.real_smul])
  let L : nuclearEndomorphisms ℋ := ⟨(lowSmoothedSynthesis p X g).val,
    isNuclear_onePrimeLowSmoothedSynthesis p X g⟩
  let RL := (lowRawSynthesis p X).val
  obtain ⟨S, hSval, hSlim⟩ := exists_nuclear_sum_traceNorm_limit A hAsum
  let Rlim := ∑' j, R j
  let T := leftMulNuclearEndomorphism (RL + Rlim).adjoint (L + S)
  have hTval : T.val = (RL + Rlim).adjoint * (L.val + ∑' j, (D j).comp A₀.val) := by
    change (RL + Rlim).adjoint * (L.val + S.val) = _
    rw [hSval]
    rfl
  have hRaw : Tendsto (fun n ↦ RL + ∑ j ∈ Finset.range n, R j) atTop (𝓝 (RL + Rlim)) :=
    tendsto_const_nhds.add hRsum.of_norm.hasSum.tendsto_sum_nat
  have hRawAdj : Tendsto (fun n ↦ (RL + ∑ j ∈ Finset.range n, R j).adjoint) atTop
      (𝓝 (RL + Rlim).adjoint) :=
    (ContinuousLinearMap.adjoint.continuous.tendsto _).comp hRaw
  have hSmooth : Tendsto (fun n ↦ traceNorm ((L + ∑ j ∈ Finset.range n, A j) - (L + S)))
      atTop (𝓝 0) := by simpa only [add_sub_add_left_eq_sub] using hSlim
  have heq (n : ℕ) : leftMulNuclearEndomorphism
      (RL + ∑ j ∈ Finset.range n, R j).adjoint (L + ∑ j ∈ Finset.range n, A j) =
        finiteFullOnePrimeProduct p X g n := by
    apply Subtype.ext
    change (RL + ∑ j ∈ Finset.range n, R j).adjoint * (L.val + (∑ j ∈ Finset.range n, A j).val) = _
    rw [hr n, ha n, finiteFullOnePrimeProduct_val]
  have hTlim : Tendsto (fun n ↦ traceNorm (finiteFullOnePrimeProduct p X g n - T)) atTop (𝓝 0) := by
    simpa only [heq] using tendsto_traceNorm_leftMulNuclearEndomorphism _ _ _ _ hRawAdj hSmooth
  have hscalar := tendsto_hilbertTrace_finiteOnePrimeProduct hp hX g hg
  refine ⟨A₀, T, hA₀', hTval, hTlim,
    tendsto_nhds_unique (tendsto_hilbertTrace_of_traceNorm_sub _ _ hTlim) ?_⟩
  exact hscalar.congr fun n ↦ (hilbertTrace_finiteFullOnePrimeProduct p X g n).symm

end RiemannMasullo.OnePrimePW
