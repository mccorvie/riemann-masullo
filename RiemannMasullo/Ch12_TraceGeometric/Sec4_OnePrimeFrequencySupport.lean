module

public import RiemannMasullo.Ch12_TraceGeometric.Sec4_OnePrimeTraceLimit
import Mathlib.MeasureTheory.Function.Holder

/-! # The active frequency subspace of the one-prime synthesis -/

public noncomputable section

open Filter MeasureTheory Set
open scoped ComplexConjugate ENNReal InnerProductSpace SchwartzMap Topology

namespace RiemannMasullo.OnePrimePW

local notation "ℋ" => Lp ℂ 2 (volume : Measure ℝ)
local notation "volℝ" => (volume : Measure ℝ)

private theorem volume_Ioc_ne_top (a b : ℝ) : volℝ (Ioc a b) ≠ ∞ := by simp [Real.volume_Ioc]

private def bandOne (a b : ℝ) : ℋ :=
  indicatorConstLp 2 measurableSet_Ioc (volume_Ioc_ne_top a b) 1

private def bandMask (a b : ℝ) : ℋ →L[ℂ] ℋ :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL volℝ ∞ 2 2
    (indicatorConstLp ∞ measurableSet_Ioc (volume_Ioc_ne_top a b) 1)

private theorem bandMask_apply_ae (a b : ℝ) (f : ℋ) :
    (bandMask a b f : ℝ → ℂ) =ᵐ[volℝ] (Ioc a b).indicator f := by
  let q : Lp ℂ ∞ volℝ := indicatorConstLp ∞ measurableSet_Ioc (volume_Ioc_ne_top a b) 1
  have hq : (q : ℝ → ℂ) =ᵐ[volℝ] (Ioc a b).indicator (fun _ ↦ 1) := indicatorConstLp_coeFn
  filter_upwards [(ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 2) q f, hq] with t ht hq
  change bandMask a b f t = q t * f t at ht
  change q t = _ at hq
  rw [ht, hq]
  by_cases hm : t ∈ Ioc a b <;> simp [hm]

/-- Frequencies in `(0, 1]` whose mean on `(a, 1]` vanishes. The one-prime
synthesis uses `a = p⁻¹`. -/
def activeFrequencySpace (a : ℝ) : Submodule ℂ ℋ :=
  (ContinuousLinearMap.id ℂ ℋ - bandMask 0 1).ker ⊓ (innerSL ℂ (bandOne a 1)).ker

/-- The support and mean constraints define a closed subspace. -/
theorem isClosed_activeFrequencySpace (a : ℝ) : IsClosed (activeFrequencySpace a : Set ℋ) :=
  (ContinuousLinearMap.isClosed_ker _).inter (ContinuousLinearMap.isClosed_ker _)

/-- The active source consists of the low band and the mean-zero boundary cell. -/
theorem mem_activeFrequencySpace {a : ℝ} {f : ℋ} : f ∈ activeFrequencySpace a ↔
    (∀ᵐ t ∂volℝ, t ∉ Ioc (0 : ℝ) 1 → f t = 0) ∧ (∫ t in Ioc a 1, f t) = 0 := by
  have hinner : (innerSL ℂ (bandOne a 1)) f = ∫ t in Ioc a 1, f t :=
    L2.inner_indicatorConstLp_one measurableSet_Ioc (volume_Ioc_ne_top a 1) f
  change ((ContinuousLinearMap.id ℂ ℋ - bandMask 0 1) f = 0 ∧
    (innerSL ℂ (bandOne a 1)) f = 0) ↔ _
  rw [sub_apply, ContinuousLinearMap.id_apply, sub_eq_zero, hinner]
  constructor
  · rintro ⟨hf, hmean⟩
    exact ⟨(bandMask_apply_ae 0 1 f).mono fun t ht hnot ↦ by rwa [← hf, indicator_of_notMem hnot] at ht,
      hmean⟩
  · rintro ⟨hf, hmean⟩
    refine ⟨Lp.ext ?_, hmean⟩
    filter_upwards [bandMask_apply_ae 0 1 f, hf] with t ht hft
    rw [ht]
    by_cases hm : t ∈ Ioc (0 : ℝ) 1 <;> simp [hm, hft]

private theorem freqProjectCandidate_apply_ae (a : ℝ) (f : ℋ) :
    ((bandMask 0 1 f - (((1 - a)⁻¹ : ℝ) : ℂ) •
      (∫ t in Ioc a 1, f t) • bandOne a 1 : ℋ) : ℝ → ℂ) =ᵐ[volℝ]
      fun t ↦ (Ioc (0 : ℝ) 1).indicator f t - (Ioc a 1).indicator
        (fun _ ↦ (((1 - a)⁻¹ : ℝ) : ℂ) * (∫ s in Ioc a 1, f s)) t := by
  let c : ℂ := (((1 - a)⁻¹ : ℝ) : ℂ) * (∫ s in Ioc a 1, f s)
  have hone : (bandOne a 1 : ℝ → ℂ) =ᵐ[volℝ] (Ioc a 1).indicator (fun _ ↦ 1) :=
    indicatorConstLp_coeFn
  rw [← mul_smul]
  change ((bandMask 0 1 f - c • bandOne a 1 : ℋ) : ℝ → ℂ) =ᵐ[volℝ] _
  filter_upwards [Lp.coeFn_sub (bandMask 0 1 f) (c • bandOne a 1),
    Lp.coeFn_smul c (bandOne a 1), bandMask_apply_ae 0 1 f, hone] with t hsub hsmul hm ho
  rw [hsub, Pi.sub_apply, hsmul, Pi.smul_apply, smul_eq_mul, hm, ho]
  by_cases ht : t ∈ Ioc a 1 <;> simp [ht, c]

/-- Orthogonal projection restricts to the band and subtracts the boundary
mean on the boundary cell only. -/
theorem activeFrequencyProjection_apply_ae {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a < 1) (f : ℋ)
    [CompleteSpace (activeFrequencySpace a)] :
    ((activeFrequencySpace a).starProjection f : ℝ → ℂ) =ᵐ[volℝ]
      fun t ↦ (Ioc (0 : ℝ) 1).indicator f t - (Ioc a 1).indicator
        (fun _ ↦ (((1 - a)⁻¹ : ℝ) : ℂ) * (∫ s in Ioc a 1, f s)) t := by
  let c : ℂ := (((1 - a)⁻¹ : ℝ) : ℂ) * (∫ s in Ioc a 1, f s)
  let v : ℋ := bandMask 0 1 f - c • bandOne a 1
  have hv : (v : ℝ → ℂ) =ᵐ[volℝ] fun t ↦ (Ioc (0 : ℝ) 1).indicator f t -
      (Ioc a 1).indicator (fun _ ↦ c) t := by
    simpa only [v, c, mul_smul] using freqProjectCandidate_apply_ae a f
  have hsub : Ioc a 1 ⊆ Ioc (0 : ℝ) 1 := Ioc_subset_Ioc_left ha₀
  have hvMem : v ∈ activeFrequencySpace a := by
    apply mem_activeFrequencySpace.mpr
    refine ⟨hv.mono fun t ht hnot ↦ by simp [ht, hnot, show t ∉ Ioc a 1 from fun ht ↦ hnot (hsub ht)], ?_⟩
    have hcell : (v : ℝ → ℂ) =ᵐ[(volℝ).restrict (Ioc a 1)] fun t ↦ f t - c := by
      filter_upwards [ae_restrict_of_ae hv, ae_restrict_mem (μ := volℝ) measurableSet_Ioc] with t ht hm
      simp [ht, hm, hsub hm]
    have hf : IntegrableOn (f : ℝ → ℂ) (Ioc a 1) volℝ :=
      integrableOn_Lp_of_measure_ne_top f one_le_two (volume_Ioc_ne_top a 1)
    have hconst : IntegrableOn (fun _ : ℝ ↦ c) (Ioc a 1) volℝ := integrable_const c
    rw [integral_congr_ae hcell, integral_sub hf hconst, integral_const,
      Measure.real, Measure.restrict_apply_univ, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr ha₁.le)]
    simp only [c, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
      mul_inv_cancel₀ (sub_ne_zero.mpr ha₁.ne'), Complex.ofReal_one, one_mul, sub_self]
  have horth (w : ℋ) (hw : w ∈ activeFrequencySpace a) : ⟪f - v, w⟫_ℂ = 0 := by
    obtain ⟨hwSupp, hwMean⟩ := mem_activeFrequencySpace.mp hw
    have hm : ⟪f - bandMask 0 1 f, w⟫_ℂ = 0 := by
      rw [L2.inner_def]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [Lp.coeFn_sub f (bandMask 0 1 f), bandMask_apply_ae 0 1 f, hwSupp]
        with t hdiff hmask hsupp
      rw [hdiff, Pi.sub_apply, hmask]
      by_cases ht : t ∈ Ioc (0 : ℝ) 1 <;> simp [ht, hsupp]
    have hmean : ⟪bandOne a 1, w⟫_ℂ = 0 :=
      (L2.inner_indicatorConstLp_one measurableSet_Ioc (volume_Ioc_ne_top a 1) w).trans hwMean
    change ⟪f - (bandMask 0 1 f - c • bandOne a 1), w⟫_ℂ = 0
    rw [sub_sub_eq_add_sub, add_sub_right_comm, inner_add_left, hm, inner_smul_left, hmean, mul_zero, add_zero]
  rw [(activeFrequencySpace a).eq_starProjection_of_mem_of_inner_eq_zero hvMem horth]
  exact hv

private theorem integral_lowBand_projection {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a < 1)
    [CompleteSpace (activeFrequencySpace a)] (r : ℝ → ℂ) (f : ℋ) :
    (∫ t in (0 : ℝ)..a, r t * (activeFrequencySpace a).starProjection f t) =
      ∫ t in (0 : ℝ)..a, r t * f t := by
  simp only [intervalIntegral.integral_of_le ha₀]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (activeFrequencyProjection_apply_ae ha₀ ha₁ f),
    ae_restrict_mem (μ := volℝ) measurableSet_Ioc] with t ht hm
  have hband : t ∈ Ioc (0 : ℝ) 1 := Ioc_subset_Ioc_right ha₁.le hm
  have hnot : t ∉ Ioc a 1 := fun h ↦ (not_lt_of_ge hm.2) h.1
  rw [ht, indicator_of_mem hband, indicator_of_notMem hnot, sub_zero]

private theorem integral_boundary_projection {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a < 1)
    [CompleteSpace (activeFrequencySpace a)] (r : ℝ → ℂ) (hr : Continuous r)
    (hmean : (∫ t in a..1, r t) = 0) (f : ℋ) :
    (∫ t in a..1, r t * (activeFrequencySpace a).starProjection f t) =
      ∫ t in a..1, r t * f t := by
  let c : ℂ := (((1 - a)⁻¹ : ℝ) : ℂ) * (∫ s in Ioc a 1, f s)
  simp only [intervalIntegral.integral_of_le ha₁.le] at hmean ⊢
  have heq : (fun t ↦ r t * (activeFrequencySpace a).starProjection f t) =ᵐ[(volℝ).restrict (Ioc a 1)]
      fun t ↦ r t * f t - r t * c := by
    filter_upwards [ae_restrict_of_ae (activeFrequencyProjection_apply_ae ha₀ ha₁ f),
      ae_restrict_mem (μ := volℝ) measurableSet_Ioc] with t ht hm
    rw [ht, indicator_of_mem (Ioc_subset_Ioc_left ha₀ hm), indicator_of_mem hm, mul_sub]
  have hf : IntegrableOn (f : ℝ → ℂ) (Ioc a 1) volℝ :=
    integrableOn_Lp_of_measure_ne_top f one_le_two (volume_Ioc_ne_top a 1)
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := a) (b := 1)).exists_bound_of_continuousOn hr.continuousOn
  have hprod : IntegrableOn (fun t ↦ r t * f t) (Ioc a 1) volℝ :=
    hf.bdd_mul hr.aestronglyMeasurable
      ((ae_restrict_mem (μ := volℝ) measurableSet_Ioc).mono fun t ht ↦ hB t (Ioc_subset_Icc_self ht))
  have hri : IntegrableOn r (Ioc a 1) volℝ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ha₁.le).mp (hr.intervalIntegrable _ _)
  rw [integral_congr_ae heq, integral_sub hprod (hri.mul_const c), integral_mul_const, hmean, zero_mul, sub_zero]

private theorem intervalIntegral_centered_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {a : ℝ} (ha : a < 1) (r : ℝ → E) (hr : Continuous r) :
    (∫ t in a..1, r t - (1 - a)⁻¹ • ∫ s in a..1, r s) = 0 := by
  rw [intervalIntegral.integral_sub (hr.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const, smul_smul, mul_inv_cancel₀ (sub_ne_zero.mpr ha.ne'), one_smul, sub_self]

private theorem lowSynthesis_comp_projection {a X : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a < 1)
    [CompleteSpace (activeFrequencySpace a)] (r : ℝ × ℝ → ℂ) (hr : Continuous r) :
    (windowSynthesis X 0 a r hr).val.comp (activeFrequencySpace a).starProjection =
      (windowSynthesis X 0 a r hr).val := by
  ext f : 1
  apply Lp.ext
  filter_upwards [windowSynthesis_apply ha₀ r hr ((activeFrequencySpace a).starProjection f),
    windowSynthesis_apply ha₀ r hr f] with x hx hy
  change (windowSynthesis X 0 a r hr).val ((activeFrequencySpace a).starProjection f) x = _
  rw [hx, hy]
  by_cases h : x ∈ Ioc (0 : ℝ) X
  · simp only [indicator_of_mem h]
    exact integral_lowBand_projection ha₀ ha₁ (fun t ↦ r (x, t)) f
  · rw [indicator_of_notMem h, indicator_of_notMem h]

private theorem boundarySynthesis_comp_projection {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a < 1)
    [CompleteSpace (activeFrequencySpace a)] (r : ℝ × ℝ → ℂ) (hr : Continuous r)
    (hmean : ∀ x, (∫ t in a..1, r (x, t)) = 0) (A : ℋ →L[ℂ] ℋ)
    (hA : ∀ f : ℋ, ∀ᵐ x ∂volℝ, A f x = ∫ t in a..1, r (x, t) * f t) :
    A.comp (activeFrequencySpace a).starProjection = A := by
  ext f : 1
  apply Lp.ext
  filter_upwards [hA ((activeFrequencySpace a).starProjection f), hA f] with x hx hy
  change A ((activeFrequencySpace a).starProjection f) x = A f x
  rw [hx, hy]
  exact integral_boundary_projection ha₀ ha₁ _ (hr.comp (continuous_const.prodMk continuous_id)) (hmean x) f

private theorem tsum_comp_eq_self (P : ℋ →L[ℂ] ℋ) (A : ℕ → ℋ →L[ℂ] ℋ)
    (hA : ∀ n, (A n).comp P = A n) : (∑' n, A n).comp P = ∑' n, A n := by
  by_cases h : Summable A
  · let F := (ContinuousLinearMap.compL ℂ ℋ ℋ ℋ).flip P
    change F (∑' n, A n) = _
    rw [F.map_tsum h]
    exact tsum_congr hA
  · rw [tsum_eq_zero_of_not_summable h, ContinuousLinearMap.zero_comp]

/-- The real-coordinate synthesis pair is supported on the active frequency
subspace on both sides, independently of the arithmetic quotient chart. -/
theorem onePrimeRealProduct_eq_frequencyCompression {p : ℝ} (hp : 1 < p) (X : ℝ)
    (g : 𝓢(ℝ, ℂ)) (A₀ : ℋ →L[ℂ] ℋ)
    (hA₀ : ∀ f : ℋ, ∀ᵐ x ∂volℝ, A₀ f x = ∫ t in p⁻¹..1, onePrimeDilationRow p g x t * f t)
    [CompleteSpace (activeFrequencySpace p⁻¹)] :
    let T := ((lowRawSynthesis p X).val +
      ∑' j, (normalizedShellDilation p hp X j).comp (centeredCosineBase p⁻¹)).adjoint *
      ((lowSmoothedSynthesis p X g).val + ∑' j, (normalizedShellDilation p hp X j).comp A₀)
    let i := (activeFrequencySpace p⁻¹).subtypeL
    T = i.comp ((i.adjoint.comp (T.comp i)).comp i.adjoint) := by
  intro T i
  let a := p⁻¹
  let P := (activeFrequencySpace a).starProjection
  let R₀ := centeredCosineBase a
  let D := normalizedShellDilation p hp X
  let R := (lowRawSynthesis p X).val + ∑' j, (D j).comp R₀
  let S := (lowSmoothedSynthesis p X g).val + ∑' j, (D j).comp A₀
  have ha₀ : 0 ≤ a := inv_nonneg.mpr (zero_lt_one.trans hp).le
  have ha₁ : a < 1 := inv_lt_one_of_one_lt₀ hp
  have hcos (x : ℝ) : (∫ t in a..1, (onePrimeCenteredCosine a x t : ℂ)) = 0 := by
    simp only [intervalIntegral.integral_of_le ha₁.le]
    exact_mod_cast (show (∫ t in Ioc a 1, onePrimeCenteredCosine a x t) = 0 from by
      rw [← intervalIntegral.integral_of_le ha₁.le]
      exact intervalIntegral_centered_eq_zero ha₁ _ (by fun_prop))
  have hA₀P : A₀.comp P = A₀ :=
    boundarySynthesis_comp_projection ha₀ ha₁ _ (dilationRow_continuous p g)
      (fun x ↦ intervalIntegral_centered_eq_zero ha₁ _ (by fun_prop)) A₀ hA₀
  have hR₀P : R₀.comp P = R₀ :=
    boundarySynthesis_comp_projection ha₀ ha₁ _ (Complex.continuous_ofReal.comp (centeredCosine_continuous a))
      hcos R₀ (centeredCosineBase_apply_ae ha₁.le)
  have hRP : R.comp P = R := by
    dsimp only [R, lowRawSynthesis]
    rw [ContinuousLinearMap.add_comp, lowSynthesis_comp_projection ha₀ ha₁,
      tsum_comp_eq_self P _ (fun j ↦ by rw [ContinuousLinearMap.comp_assoc, hR₀P])]
  have hSP : S.comp P = S := by
    dsimp only [S, lowSmoothedSynthesis]
    rw [ContinuousLinearMap.add_comp, lowSynthesis_comp_projection ha₀ ha₁,
      tsum_comp_eq_self P _ (fun j ↦ by rw [ContinuousLinearMap.comp_assoc, hA₀P])]
  have hsa : P.adjoint = P := isSelfAdjoint_starProjection _
  have hPR : P.comp R.adjoint = R.adjoint := by
    simpa only [ContinuousLinearMap.adjoint_comp, hsa] using congrArg ContinuousLinearMap.adjoint hRP
  have hP : i.comp i.adjoint = P := by
    dsimp only [i]
    rw [Submodule.adjoint_subtypeL]
    rfl
  change R.adjoint.comp S = i.comp (((i.adjoint.comp ((R.adjoint.comp S).comp i))).comp i.adjoint)
  calc
    _ = (P.comp R.adjoint).comp (S.comp P) := by rw [hPR, hSP]
    _ = _ := by simp only [← hP, ContinuousLinearMap.comp_assoc]

end RiemannMasullo.OnePrimePW
