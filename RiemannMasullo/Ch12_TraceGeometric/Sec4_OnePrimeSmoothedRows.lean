module

public import RiemannMasullo.Ch12_TraceGeometric.Sec4_OnePrimeMixedTrace
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.MeasureTheory.Integral.Prod

/-! # Matching real synthesis rows with the dilation test -/

public noncomputable section

open MeasureTheory Set
open scoped ComplexConjugate FourierTransform InnerProductSpace SchwartzMap

namespace RiemannMasullo.OnePrimePW

local notation "volℝ" => (volume : Measure ℝ)

/-- The even Fourier profile is the integral of the test against the ordinary
cosine, with no extra normalization. -/
theorem onePrimeLowerCutoffProfile_apply_eq_integral (ψ : 𝓢(ℝ, ℂ)) (y : ℝ) :
    Isolated.onePrimeLowerCutoffProfile ψ y =
      ∫ d, ψ d * (Real.cos (2 * Real.pi * y * d) : ℂ) := by
  have hphase (z : ℝ) : Integrable (fun d ↦
      Complex.exp (↑(-2 * Real.pi * d * z) * Complex.I) * ψ d) :=
    ψ.integrable.bdd_mul (c := 1) (by fun_prop)
      (.of_forall fun d ↦ (Complex.norm_exp_ofReal_mul_I (-2 * Real.pi * d * z)).le)
  simp only [Isolated.onePrimeLowerCutoffProfile, smul_apply, add_apply,
    SchwartzMap.fourier_coe, SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg,
    Real.fourier_real_eq_integral_exp_smul, smul_eq_mul, Complex.real_smul, ← integral_add (hphase y) (hphase (-y)),
    ← integral_const_mul]
  apply integral_congr_ae (.of_forall fun d ↦ ?_)
  have hpos : -2 * Real.pi * d * (-y) = 2 * Real.pi * y * d := by ring
  have hneg : -2 * Real.pi * d * y = -(2 * Real.pi * y * d) := by ring
  rw [hpos, hneg, Complex.ofReal_neg, ← add_mul, add_comm, ← Complex.two_cos, Complex.ofReal_cos]
  norm_num [Complex.ofReal_div]; ring

/-- A test supported in `(0,1)` gives the same cosine integral over `(0,1]`.
This is the reciprocal norm variable in the one-prime cutoff. -/
theorem onePrimeLowerCutoffProfile_apply_eq_window_integral (ψ : 𝓢(ℝ, ℂ))
    (hψ : tsupport (ψ : ℝ → ℂ) ⊆ Ioo (0 : ℝ) 1) (y : ℝ) :
    Isolated.onePrimeLowerCutoffProfile ψ y =
      ∫ d in Ioc (0 : ℝ) 1, ψ d * (Real.cos (2 * Real.pi * y * d) : ℂ) := by
  rw [onePrimeLowerCutoffProfile_apply_eq_integral, ← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae (.of_forall fun d ↦ ?_)
  by_cases hd : d ∈ Ioc (0 : ℝ) 1
  · rw [indicator_of_mem hd]
  · have hz : ψ d = 0 := by
      by_contra hn
      have hmem : d ∈ Function.support (ψ : ℝ → ℂ) := hn
      exact hd (Ioo_subset_Ioc_self (hψ (subset_closure hmem)))
    simp [hd, hz]

private theorem integral_dilate_mul_comm (ψ : 𝓢(ℝ, ℂ)) (a b : ℝ)
    (K : ℝ × ℝ → ℂ) (hK : Continuous K) (f : ℝ → ℂ) (hf : IntegrableOn f (Ioc a b) volℝ) :
    (∫ d in Ioc (0 : ℝ) 1, ψ d * ∫ t in Ioc a b, K (d, t) * f t) =
      ∫ t in Ioc a b, (∫ d in Ioc (0 : ℝ) 1, ψ d * K (d, t)) * f t := by
  let I := Ioc (0 : ℝ) 1
  let J := Ioc a b
  let μd := (volℝ).restrict I
  let μt := (volℝ).restrict J
  let M := μd.prod μt
  let : IsFiniteMeasure μd := isFiniteMeasure_restrict.mpr (by simp [I, Real.volume_Ioc])
  let L (z : ℝ × ℝ) := ψ z.1 * K z
  have hL : Continuous L := (ψ.continuous.comp continuous_fst).mul hK
  let C := Icc (0 : ℝ) 1 ×ˢ Icc a b
  have hC : IsCompact C := isCompact_Icc.prod isCompact_Icc
  obtain ⟨B, hB⟩ := hC.exists_bound_of_continuousOn hL.continuousOn
  have hmem : ∀ᵐ z ∂M, z ∈ I ×ˢ J := by
    change ∀ᵐ z ∂((volℝ).restrict I).prod ((volℝ).restrict J), z ∈ I ×ˢ J
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
  have hfp : Integrable (fun z : ℝ × ℝ ↦ f z.2) M := hf.comp_snd μd
  have hin : Integrable (fun z : ℝ × ℝ ↦ L z * f z.2) M :=
    (hfp.norm.const_mul B).mono' (hL.aestronglyMeasurable.mul hfp.aestronglyMeasurable)
      (hmem.mono fun z hz ↦ by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hB z ⟨Ioc_subset_Icc_self hz.1, Ioc_subset_Icc_self hz.2⟩)
          (norm_nonneg _))
  calc
    _ = ∫ d in I, ∫ t in J, L (d, t) * f t := by
      apply integral_congr_ae (.of_forall fun d ↦ ?_)
      rw [← integral_const_mul]
      apply integral_congr_ae (.of_forall fun t ↦ ?_)
      exact (mul_assoc _ _ _).symm
    _ = ∫ t in J, ∫ d in I, L (d, t) * f t := integral_integral_swap hin
    _ = _ := by
      apply integral_congr_ae (.of_forall fun t ↦ ?_)
      rw [integral_mul_const]

/-- Applying the dilation test to the centered boundary cosine gives exactly
the centered dilation row used in the finite-shell trace. -/
theorem integral_centeredCosine_eq_dilationRow {p : ℝ} (hp : 1 < p)
    (ψ : 𝓢(ℝ, ℂ)) (hψ : tsupport (ψ : ℝ → ℂ) ⊆ Ioo (0 : ℝ) 1) (x t : ℝ) :
    (∫ d in Ioc (0 : ℝ) 1, ψ d * (onePrimeCenteredCosine p⁻¹ (x * d) t : ℂ)) =
      onePrimeDilationRow p (Isolated.onePrimeLowerCutoffProfile ψ) x t := by
  let g := Isolated.onePrimeLowerCutoffProfile ψ
  let K (z : ℝ × ℝ) : ℂ := Real.cos (2 * Real.pi * (x * z.1) * z.2)
  let a := p⁻¹
  let c : ℂ := ((1 - a)⁻¹ : ℝ)
  have ha : a ≤ 1 := (inv_lt_one_of_one_lt₀ hp).le
  have hK : Continuous K := by unfold K; fun_prop
  have hprof (s : ℝ) : (∫ d in Ioc (0 : ℝ) 1, ψ d * K (d, s)) = g (x * s) := by
    rw [onePrimeLowerCutoffProfile_apply_eq_window_integral ψ hψ]
    apply integral_congr_ae (.of_forall fun d ↦ ?_)
    unfold K
    congr 3
    ring
  have havg : (∫ d in Ioc (0 : ℝ) 1, ψ d * ∫ s in Ioc a 1, K (d, s)) =
      ∫ s in Ioc a 1, g (x * s) := by
    have hf : IntegrableOn (fun _ : ℝ ↦ (1 : ℂ)) (Ioc a 1) volℝ :=
      integrableOn_const (μ := volℝ) (by simp [Real.volume_Ioc])
    simpa only [mul_one, hprof] using integral_dilate_mul_comm ψ a 1 K hK _ hf
  have hcont (s : ℝ) : Continuous (fun d ↦ ψ d * K (d, s)) :=
    ψ.continuous.mul (hK.comp (continuous_id.prodMk continuous_const))
  have hm : Continuous (fun d ↦ ∫ s in Ioc a 1, K (d, s)) := by
    simp only [← intervalIntegral.integral_of_le ha]
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hK _ _
  have hInt {u : ℝ → ℂ} (hu : Continuous u) : IntegrableOn u (Ioc (0 : ℝ) 1) volℝ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp (hu.intervalIntegrable _ _)
  have hrewrite (d : ℝ) : (onePrimeCenteredCosine a (x * d) t : ℂ) =
      K (d, t) - c * (∫ s in Ioc a 1, K (d, s)) := by
    have hcst : (↑(∫ s in Ioc a 1, Real.cos (2 * Real.pi * (x * d) * s)) : ℂ) =
        ∫ s in Ioc a 1, K (d, s) := integral_ofReal.symm
    simp only [onePrimeCenteredCosine, K, c, Complex.ofReal_sub, Complex.ofReal_mul,
      intervalIntegral.integral_of_le ha]
    rw [hcst]
  have hcomm (d : ℝ) : ψ d * (c * ∫ s in Ioc a 1, K (d, s)) =
      c * (ψ d * ∫ s in Ioc a 1, K (d, s)) := mul_left_comm _ _ _
  change (∫ d in Ioc (0 : ℝ) 1, ψ d * (onePrimeCenteredCosine a (x * d) t : ℂ)) = _
  simp_rw [hrewrite, mul_sub, hcomm]
  have h₂ : IntegrableOn (fun d ↦ c * (ψ d * ∫ s in Ioc a 1, K (d, s))) (Ioc (0 : ℝ) 1) volℝ :=
    hInt ((ψ.continuous.mul hm).const_mul c)
  rw [integral_sub (hInt (hcont t)) h₂,
    integral_const_mul, hprof, havg]
  simp only [onePrimeDilationRow, intervalIntegral.integral_of_le ha, Complex.real_smul, c, a, g]

private theorem integral_lowRawRow_eq_lowSmoothedRow (ψ : 𝓢(ℝ, ℂ))
    (hψ : tsupport (ψ : ℝ → ℂ) ⊆ Ioo (0 : ℝ) 1) (x t : ℝ) :
    (∫ d in Ioc (0 : ℝ) 1, ψ d * lowRawRow (x * d, t)) =
      lowSmoothedRow (Isolated.onePrimeLowerCutoffProfile ψ) (x, t) := by
  unfold lowSmoothedRow
  rw [onePrimeLowerCutoffProfile_apply_eq_window_integral ψ hψ, Complex.real_smul, ← integral_const_mul]
  apply integral_congr_ae (.of_forall fun d ↦ ?_)
  have h : 2 * Real.pi * (x * d) * t = 2 * Real.pi * (x * t) * d := by ring
  simp only [lowRawRow, h, Complex.ofReal_mul, Complex.ofReal_ofNat]
  ring

private theorem integral_finiteShellCosineRow_eq_finiteShellDilationRow {p : ℝ} (hp : 1 < p)
    (ψ : 𝓢(ℝ, ℂ)) (hψ : tsupport (ψ : ℝ → ℂ) ⊆ Ioo (0 : ℝ) 1) (n : ℕ) (x t : ℝ) :
    (∫ d in Ioc (0 : ℝ) 1, ψ d * finiteShellCosineRow p n (x * d, t)) =
      finiteShellDilationRow p (Isolated.onePrimeLowerCutoffProfile ψ) n (x, t) := by
  let c : ℂ := ((2 * Real.sqrt (1 - p⁻¹) : ℝ) : ℂ)
  let K (j : ℕ) (d : ℝ) : ℂ := ψ d * (onePrimeCenteredCosine p⁻¹ ((p ^ j * x) * d) t : ℂ)
  have hK (j : ℕ) : Continuous (K j) := ψ.continuous.mul (Complex.continuous_ofReal.comp
    ((centeredCosine_continuous p⁻¹).comp ((continuous_const.mul continuous_id).prodMk continuous_const)))
  have hKI (j : ℕ) : IntegrableOn (K j) (Ioc (0 : ℝ) 1) volℝ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp ((hK j).intervalIntegrable _ _)
  calc
    _ = c * (∫ d in Ioc (0 : ℝ) 1, ∑ j ∈ Finset.range n, K j d) := by
      rw [← integral_const_mul]
      apply integral_congr_ae (.of_forall fun d ↦ ?_)
      simp only [finiteShellCosineRow, K, c, mul_assoc, Finset.mul_sum, mul_left_comm (ψ d)]
    _ = _ := by
      rw [integral_finsetSum _ (fun j _ ↦ hKI j)]
      simp only [finiteShellDilationRow, c, Complex.real_smul, K, integral_centeredCosine_eq_dilationRow hp ψ hψ]

local notation "ℋ" => Lp ℂ 2 (volume : Measure ℝ)

/-- The real synthesis before imposing the spatial cutoff, at finite exterior
shell count. Its input uses the low band and the centered boundary cell. -/
def finiteRealSynthesis (p : ℝ) (n : ℕ) (f : ℋ) (x : ℝ) : ℂ :=
  (∫ t in Ioc 0 p⁻¹, lowRawRow (x, t) * f t) +
    ∫ t in Ioc p⁻¹ 1, finiteShellCosineRow p n (x, t) * f t

/-- The unwindowed smoothed synthesis from the low band and the finite
exterior shells. -/
def finiteSmoothedSynthesis (p : ℝ) (g : 𝓢(ℝ, ℂ)) (n : ℕ) (f : ℋ) (x : ℝ) : ℂ :=
  (∫ t in Ioc 0 p⁻¹, lowSmoothedRow g (x, t) * f t) +
    ∫ t in Ioc p⁻¹ 1, finiteShellDilationRow p g n (x, t) * f t

private theorem measurable_windowIntegral {a b : ℝ} {r : ℝ × ℝ → ℂ} (hr : Continuous r) (f : ℋ) :
    Measurable (fun x ↦ ∫ t in Ioc a b, r (x, t) * f t) :=
  (hr.stronglyMeasurable.mul ((Lp.stronglyMeasurable f).comp_measurable measurable_snd)).integral_prod_right'.measurable

/-- The raw finite synthesis is measurable as a function of the spatial variable. -/
theorem measurable_finiteRealSynthesis (p : ℝ) (n : ℕ) (f : ℋ) :
    Measurable (finiteRealSynthesis p n f) :=
  (measurable_windowIntegral lowRawRow_continuous f).add
    (measurable_windowIntegral (continuous_finiteShellCosineRow p n) f)

/-- The smoothed finite synthesis is measurable in the spatial variable. -/
theorem measurable_finiteSmoothedSynthesis (p : ℝ) (g : 𝓢(ℝ, ℂ)) (n : ℕ) (f : ℋ) :
    Measurable (finiteSmoothedSynthesis p g n f) :=
  (measurable_windowIntegral (lowSmoothedRow_continuous g) f).add
    (measurable_windowIntegral (continuous_finiteShellDilationRow p g n) f)

/-- The definition of the even Fourier profile and Fubini identify the
reciprocal-norm test action on a finite real synthesis with the smoothed rows. -/
theorem integral_finiteRealSynthesis_eq_smoothed {p : ℝ} (hp : 1 < p)
    (ψ : 𝓢(ℝ, ℂ)) (hψ : tsupport (ψ : ℝ → ℂ) ⊆ Ioo (0 : ℝ) 1)
    (n : ℕ) (f : ℋ) (x : ℝ) :
    (∫ d in Ioc (0 : ℝ) 1, ψ d * finiteRealSynthesis p n f (x * d)) =
      finiteSmoothedSynthesis p (Isolated.onePrimeLowerCutoffProfile ψ) n f x := by
  let I := Ioc (0 : ℝ) 1
  let L (z : ℝ × ℝ) := lowRawRow (x * z.1, z.2)
  let K (z : ℝ × ℝ) := finiteShellCosineRow p n (x * z.1, z.2)
  have hL : Continuous L := lowRawRow_continuous.comp ((continuous_const.mul continuous_fst).prodMk continuous_snd)
  have hK : Continuous K := (continuous_finiteShellCosineRow p n).comp
    ((continuous_const.mul continuous_fst).prodMk continuous_snd)
  have hf (a b : ℝ) : IntegrableOn (f : ℝ → ℂ) (Ioc a b) volℝ :=
    integrableOn_Lp_of_measure_ne_top f one_le_two (by simp [Real.volume_Ioc])
  have hprod (a b : ℝ) (q : ℝ × ℝ → ℂ) (hq : Continuous q) :
      IntegrableOn (fun d ↦ ψ d * ∫ t in Ioc a b, q (d, t) * f t) I volℝ := by
    let M := ((volℝ).restrict I).prod ((volℝ).restrict (Ioc a b))
    let : IsFiniteMeasure ((volℝ).restrict I) := isFiniteMeasure_restrict.mpr (by simp [I, Real.volume_Ioc])
    have hqψ : Continuous (fun z : ℝ × ℝ ↦ ψ z.1 * q z) := (ψ.continuous.comp continuous_fst).mul hq
    obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc :
      IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc a b)).exists_bound_of_continuousOn hqψ.continuousOn
    have hmem : ∀ᵐ z ∂M, z ∈ I ×ˢ Ioc a b := by
      change ∀ᵐ z ∂((volℝ).restrict I).prod ((volℝ).restrict (Ioc a b)), z ∈ I ×ˢ Ioc a b
      rw [Measure.prod_restrict]
      exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
    have hf' : Integrable (fun z : ℝ × ℝ ↦ f z.2) M := (hf a b).comp_snd _
    have hi : Integrable (fun z : ℝ × ℝ ↦ (ψ z.1 * q z) * f z.2) M :=
      (hf'.norm.const_mul C).mono' (hqψ.aestronglyMeasurable.mul hf'.aestronglyMeasurable)
        (hmem.mono fun z hz ↦ by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (hC z ⟨Ioc_subset_Icc_self hz.1, Ioc_subset_Icc_self hz.2⟩)
            (norm_nonneg _))
    exact hi.integral_prod_left.congr (.of_forall fun d ↦ by
      change (∫ t in Ioc a b, (ψ d * q (d, t)) * f t) = ψ d * ∫ t in Ioc a b, q (d, t) * f t
      rw [← integral_const_mul]
      exact integral_congr_ae (.of_forall fun t ↦ mul_assoc _ _ _))
  simp only [finiteRealSynthesis, mul_add]
  rw [integral_add (hprod 0 p⁻¹ L hL) (hprod p⁻¹ 1 K hK),
    integral_dilate_mul_comm ψ 0 p⁻¹ L hL f (hf _ _),
    integral_dilate_mul_comm ψ p⁻¹ 1 K hK f (hf _ _)]
  simp only [L, K, finiteSmoothedSynthesis, integral_lowRawRow_eq_lowSmoothedRow ψ hψ,
    integral_finiteShellCosineRow_eq_finiteShellDilationRow hp ψ hψ]

/-- Replacing the positive half-line by `(0,1]` in a matched reciprocal-norm
test leaves its dilation integral unchanged. -/
theorem integral_reciprocalTest_eq_window (ψ : 𝓢(ℝ, ℂ))
    (hψ : tsupport (ψ : ℝ → ℂ) ⊆ Ioo (0 : ℝ) 1) (q : ℝ → ℂ) (x : ℝ) :
    (∫ d in Ioi (0 : ℝ), ψ d * q (x * d)) = ∫ d in Ioc (0 : ℝ) 1, ψ d * q (x * d) := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae (.of_forall fun d ↦ ?_)
  by_cases hd : d ∈ Ioc (0 : ℝ) 1
  · simp [hd, show d ∈ Ioi (0 : ℝ) from hd.1]
  · have hz : ψ d = 0 := by
      by_contra hn
      have hmem : d ∈ Function.support (ψ : ℝ → ℂ) := hn
      exact hd (Ioo_subset_Ioc_self (hψ (subset_closure hmem)))
    simp [hd, hz]

private theorem ae_windowSynthesis_add {a X : ℝ} (ha : 0 ≤ a) (hb : a ≤ 1)
    {r s : ℝ × ℝ → ℂ} (hr : Continuous r) (hs : Continuous s) (f : ℋ) :
    (((windowSynthesis X 0 a r hr).val + (windowSynthesis X a 1 s hs).val) f : ℝ → ℂ) =ᵐ[volℝ]
      (Ioc (0 : ℝ) X).indicator (fun x ↦
        (∫ t in Ioc 0 a, r (x, t) * f t) + ∫ t in Ioc a 1, s (x, t) * f t) := by
  let r' := (windowSynthesis X 0 a r hr).val
  let s' := (windowSynthesis X a 1 s hs).val
  filter_upwards [Lp.coeFn_add (r' f) (s' f), windowSynthesis_apply ha r hr f,
    windowSynthesis_apply hb s hs f] with x hadd hraw hsm
  change (r' f + s' f) x = _
  rw [hadd, Pi.add_apply, hraw, hsm]
  by_cases hx : x ∈ Ioc (0 : ℝ) X <;> simp [hx, intervalIntegral.integral_of_le ha, intervalIntegral.integral_of_le hb]

/-- The matrix coefficient of the full finite-shell product integrates the
raw and smoothed radial rows on the same spatial window. -/
theorem inner_finiteFullOnePrimeProduct {p X : ℝ} (hp : 1 < p)
    (g : 𝓢(ℝ, ℂ)) (n : ℕ) (f k : ℋ) :
    ⟪f, (finiteFullOnePrimeProduct p X g n).val k⟫_ℂ =
      ∫ x in Ioc (0 : ℝ) X, conj (finiteRealSynthesis p n f x) * finiteSmoothedSynthesis p g n k x := by
  have ha : 0 ≤ p⁻¹ := inv_nonneg.mpr (zero_lt_one.trans hp).le
  have hb : p⁻¹ ≤ 1 := (inv_lt_one_of_one_lt₀ hp).le
  rw [finiteFullOnePrimeProduct_val, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right, L2.inner_def, ← integral_indicator measurableSet_Ioc]
  unfold lowRawSynthesis lowSmoothedSynthesis
  apply integral_congr_ae
  filter_upwards [ae_windowSynthesis_add ha hb lowRawRow_continuous
      (continuous_finiteShellCosineRow p n) f,
    ae_windowSynthesis_add ha hb (lowSmoothedRow_continuous g)
      (continuous_finiteShellDilationRow p g n) k] with x hraw hsm
  rw [hraw, hsm]
  by_cases hx : x ∈ Ioc (0 : ℝ) X <;> simp [hx, finiteRealSynthesis, finiteSmoothedSynthesis, mul_comm]

end RiemannMasullo.OnePrimePW
