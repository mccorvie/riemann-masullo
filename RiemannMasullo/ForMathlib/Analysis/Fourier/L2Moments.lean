module

public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import RiemannMasullo.ForMathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-!
# Weighted `L²` moments from derivatives of the Fourier transform

If the `L²` Fourier transform of `v` is a function `G` that is `j` times continuously
differentiable, then `‖(2π t) ^ j v(t)‖₂ ≤ C_j ∑_{i ≤ j} ‖G^(i)‖₂`, with a constant depending only
on `j` (`exists_eLpNorm_pow_mul_le_of_fourier`). No integrability of `G` is assumed: the proof cuts
`G` off at frequency `n`, uses the classical identity `𝓕(H^(j)) = (2π i t) ^ j 𝓕 H` for the compactly
supported cutoffs, and passes to the limit with Fatou's lemma.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Complex
open scoped FourierTransform ENNReal NNReal Topology SchwartzMap ContDiff

namespace RiemannMasullo

/-- A continuous function whose pairings with all Schwartz functions agree with those of an `L²`
class represents that class. -/
theorem ae_eq_lp_of_schwartz_pairing {f : ℝ → ℂ} (hf : Continuous f)
    {u : Lp ℂ 2 (volume : Measure ℝ)}
    (h : ∀ φ : 𝓢(ℝ, ℂ), (∫ t, φ t * f t) = ∫ t, φ t * u t) :
    f =ᵐ[volume] (u : ℝ → ℂ) := by
  apply ae_eq_of_integral_contDiff_smul_eq hf.locallyIntegrable
    ((Lp.memLp u).locallyIntegrable one_le_two)
  intro g hg hc
  let gC : ℝ → ℂ := ofRealCLM ∘ g
  have hcC : HasCompactSupport gC := hc.comp_left rfl
  let φ := hcC.toSchwartzMap (ofRealCLM.contDiff.comp hg)
  exact h φ

/-- For an integrable square-integrable function, the inverse Fourier integral represents the `L²`
inverse Fourier transform. -/
theorem fourierInv_ae_eq_fourierInv_toLp {g : ℝ → ℂ} (h₁ : Integrable g) (h₂ : MemLp g 2) :
    𝓕⁻ g =ᵐ[volume] (𝓕⁻ (h₂.toLp g) : Lp ℂ 2 (volume : Measure ℝ)) := by
  have hflip : (-innerₗ ℝ).flip = -innerₗ ℝ := by ext; simp
  apply ae_eq_lp_of_schwartz_pairing (VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar continuous_inner.neg h₁)
  intro φ
  have hd := congrArg (fun D : 𝓢'(ℝ, ℂ) ↦ D φ)
    (Lp.fourierInv_toTemperedDistribution_eq (h₂.toLp g))
  simp only [TemperedDistribution.fourierInv_apply, Lp.toTemperedDistribution_apply,
    smul_eq_mul] at hd
  rw [← hd]
  have h := VectorFourier.integral_fourierIntegral_smul_eq_flip (μ := volume) (ν := volume)
    (L := -innerₗ ℝ) Real.continuous_fourierChar continuous_inner.neg h₁ φ.integrable
  rw [hflip] at h
  simp only [smul_eq_mul] at h
  calc
    _ = ∫ t, (𝓕⁻ g) t * φ t := by simp_rw [mul_comm (φ _)]; rfl
    _ = ∫ t, g t * 𝓕⁻ (φ : ℝ → ℂ) t := h
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [h₂.coeFn_toLp] with t ht
      rw [ht, mul_comm, SchwartzMap.fourierInv_coe]

section Moments

/-- The fixed cutoff: a smooth bump on `ℝ`, equal to one on `[-1, 1]` and zero outside `(-2, 2)`. -/
private def momentCutoff : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩

/-- The cutoff dilated to scale `n + 1`. -/
private def momentCutoffAt (n : ℕ) (x : ℝ) : ℝ := momentCutoff (((n : ℝ) + 1)⁻¹ * x)

private theorem contDiff_momentCutoffAt (n : ℕ) {k : ℕ∞} : ContDiff ℝ k (momentCutoffAt n) :=
  (momentCutoff.contDiff (n := k)).comp (contDiff_const.mul contDiff_id)

private theorem hasCompactSupport_momentCutoffAt (n : ℕ) :
    HasCompactSupport (momentCutoffAt n) := by
  have h : ((n : ℝ) + 1)⁻¹ ≠ 0 := by positivity
  change HasCompactSupport (fun x ↦ momentCutoff (((n : ℝ) + 1)⁻¹ * x))
  simpa [smul_eq_mul] using momentCutoff.hasCompactSupport.comp_smul h

private theorem momentCutoffAt_mem_Icc (n : ℕ) (x : ℝ) : momentCutoffAt n x ∈ Set.Icc 0 1 :=
  ⟨momentCutoff.nonneg, momentCutoff.le_one⟩

private theorem tendsto_momentCutoffAt (x : ℝ) :
    Tendsto (fun n : ℕ ↦ momentCutoffAt n x) atTop (𝓝 1) := by
  have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ * x) atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat).mul_const x
    simpa [one_div] using this
  have hc := (momentCutoff.continuous.tendsto 0).comp h0
  rwa [Function.comp_def, momentCutoff.one_of_mem_closedBall
    (Metric.mem_closedBall_self momentCutoff.rIn_pos.le)] at hc

/-- The derivatives of the dilated cutoffs are bounded uniformly in the scale. -/
private theorem exists_norm_iteratedFDeriv_momentCutoffAt_le (k : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n x, ‖iteratedFDeriv ℝ k (momentCutoffAt n) x‖ ≤ K := by
  obtain ⟨K, hK⟩ := ((momentCutoff.contDiff (n := ⊤)).continuous_iteratedFDeriv
    (by exact_mod_cast le_top)).bounded_above_of_compact_support
    (momentCutoff.hasCompactSupport.iteratedFDeriv k)
  refine ⟨max K 0, le_max_right _ _, fun n x ↦ ?_⟩
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  have hcomp := iteratedDeriv_comp_const_mul (n := k) (momentCutoff.contDiff (n := k))
    (((n : ℝ) + 1)⁻¹)
  have hfun : momentCutoffAt n = fun x ↦ momentCutoff (((n : ℝ) + 1)⁻¹ * x) := rfl
  rw [hfun, hcomp, norm_mul, norm_pow]
  have hr : ‖((n : ℝ) + 1)⁻¹‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact inv_le_one_of_one_le₀ (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  calc ‖((n : ℝ) + 1)⁻¹‖ ^ k * ‖iteratedDeriv k momentCutoff (((n : ℝ) + 1)⁻¹ * x)‖
      ≤ 1 * ‖iteratedDeriv k momentCutoff (((n : ℝ) + 1)⁻¹ * x)‖ := by
        gcongr
        exact pow_le_one₀ (norm_nonneg _) hr
    _ = ‖iteratedFDeriv ℝ k momentCutoff (((n : ℝ) + 1)⁻¹ * x)‖ := by
        rw [one_mul, norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    _ ≤ max K 0 := (hK _).trans (le_max_left _ _)

/-- `G` cut off at scale `n + 1`. -/
private def cutoffMul (n : ℕ) (G : ℝ → ℂ) (x : ℝ) : ℂ := (momentCutoffAt n x : ℂ) * G x

private theorem contDiff_cutoffMul (n : ℕ) {G : ℝ → ℂ} {j : ℕ} (hG : ContDiff ℝ j G) :
    ContDiff ℝ j (cutoffMul n G) :=
  (ofRealCLM.contDiff.comp (contDiff_momentCutoffAt n)).mul hG

private theorem hasCompactSupport_cutoffMul (n : ℕ) (G : ℝ → ℂ) :
    HasCompactSupport (cutoffMul n G) := by
  have h : HasCompactSupport (fun x ↦ (momentCutoffAt n x : ℂ)) :=
    (hasCompactSupport_momentCutoffAt n).comp_left (g := ofRealCLM) (by simp)
  exact h.mul_right

/-- In `L²`, the `j`th derivative of the cutoff product is bounded by the first `j` derivatives of
`G`, uniformly in the scale. -/
private theorem exists_eLpNorm_iteratedDeriv_cutoffMul_le (j : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (n : ℕ) (G : ℝ → ℂ), ContDiff ℝ j G →
      eLpNorm (iteratedDeriv j (cutoffMul n G)) 2 volume ≤
        ENNReal.ofReal A * ∑ i ∈ Finset.range (j + 1), eLpNorm (iteratedDeriv i G) 2 volume := by
  choose K hK0 hK using fun k ↦ exists_norm_iteratedFDeriv_momentCutoffAt_le k
  set A : ℝ := ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * K i with hAdef
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (hK0 i)
  refine ⟨A, hA0, fun n G hG ↦ ?_⟩
  have hc : ContDiff ℝ j (fun y ↦ (momentCutoffAt n y : ℂ)) :=
    ofRealCLM.contDiff.comp (contDiff_momentCutoffAt n)
  have hpt : ∀ x, ‖iteratedDeriv j (cutoffMul n G) x‖ ≤
      A * ∑ i ∈ Finset.range (j + 1), ‖iteratedDeriv (j - i) G x‖ := by
    intro x
    rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    refine (norm_iteratedFDeriv_mul_le hc hG x le_rfl).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hiK : ‖iteratedFDeriv ℝ i (fun y ↦ (momentCutoffAt n y : ℂ)) x‖ ≤ K i := by
      have h := LinearIsometry.norm_iteratedFDeriv_comp_left (𝕜 := ℝ) ofRealLI
        (f := momentCutoffAt n) (x := x)
        ((contDiff_momentCutoffAt n (k := ⊤)).contDiffAt) (i := i) (by exact_mod_cast le_top)
      calc ‖iteratedFDeriv ℝ i (fun y ↦ (momentCutoffAt n y : ℂ)) x‖
          = ‖iteratedFDeriv ℝ i (⇑ofRealLI ∘ momentCutoffAt n) x‖ := rfl
        _ = ‖iteratedFDeriv ℝ i (momentCutoffAt n) x‖ := h
        _ ≤ K i := hK i n x
    have hterm : (j.choose i : ℝ) * K i ≤ A :=
      Finset.single_le_sum (f := fun i ↦ (j.choose i : ℝ) * K i)
        (fun k _ ↦ mul_nonneg (Nat.cast_nonneg _) (hK0 k)) hi
    rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    calc (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun y ↦ (momentCutoffAt n y : ℂ)) x‖ *
          ‖iteratedFDeriv ℝ (j - i) G x‖
        ≤ (j.choose i : ℝ) * K i * ‖iteratedFDeriv ℝ (j - i) G x‖ := by gcongr
      _ ≤ A * ‖iteratedFDeriv ℝ (j - i) G x‖ := by gcongr
  have hmeas (i : ℕ) (hi : i ≤ j) : AEStronglyMeasurable (iteratedDeriv i G) volume :=
    (hG.continuous_iteratedDeriv i (by exact_mod_cast hi)).aestronglyMeasurable
  calc eLpNorm (iteratedDeriv j (cutoffMul n G)) 2 volume
      ≤ eLpNorm (fun x ↦ A * ∑ i ∈ Finset.range (j + 1), ‖iteratedDeriv (j - i) G x‖) 2 volume :=
        eLpNorm_mono_real (((contDiff_cutoffMul n hG).continuous_iteratedDeriv j
          le_rfl).aestronglyMeasurable) hpt
    _ = ENNReal.ofReal A *
          eLpNorm (∑ i ∈ Finset.range (j + 1), fun x ↦ ‖iteratedDeriv (j - i) G x‖) 2 volume := by
        rw [← Real.eNorm_eq_ofReal hA0, ← eLpNorm_const_smul]
        congr 1
        funext x
        simp [Finset.sum_apply]
    _ ≤ ENNReal.ofReal A *
          ∑ i ∈ Finset.range (j + 1), eLpNorm (fun x ↦ ‖iteratedDeriv (j - i) G x‖) 2 volume := by
        gcongr
        exact eLpNorm_sum_le one_le_two
    _ = ENNReal.ofReal A *
          ∑ i ∈ Finset.range (j + 1), eLpNorm (iteratedDeriv (j - i) G) 2 volume := by
        congr 1
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        exact eLpNorm_norm _ (hmeas _ (Nat.sub_le _ _))
    _ = ENNReal.ofReal A * ∑ i ∈ Finset.range (j + 1), eLpNorm (iteratedDeriv i G) 2 volume := by
        have h := Finset.sum_range_reflect (fun i ↦ eLpNorm (iteratedDeriv i G) 2 volume) (j + 1)
        simp only [Nat.add_sub_cancel] at h
        rw [h]

/-- For a compactly supported `C^j` function `F`, `‖(2π t) ^ j 𝓕⁻ F(t)‖₂ = ‖F^(j)‖₂`. -/
private theorem eLpNorm_pow_mul_fourierInv_eq {F : ℝ → ℂ} {j : ℕ} (hF : ContDiff ℝ j F)
    (hc : HasCompactSupport F) :
    eLpNorm (fun t : ℝ ↦ ((2 * Real.pi * t : ℝ) : ℂ) ^ j * 𝓕⁻ F t) 2 volume =
      eLpNorm (iteratedDeriv j F) 2 volume := by
  set H : ℝ → ℂ := fun x ↦ F (-x) with hHdef
  have hH : ContDiff ℝ j H := hF.comp contDiff_neg
  have hHc : HasCompactSupport H := hc.comp_homeomorph (Homeomorph.neg ℝ)
  have hcs (k : ℕ) (hk : k ≤ j) :
      Continuous (iteratedDeriv k H) ∧ HasCompactSupport (iteratedDeriv k H) := by
    refine ⟨hH.continuous_iteratedDeriv k (by exact_mod_cast hk), ?_⟩
    have h := (hHc.iteratedFDeriv k).comp_left
      (g := fun A : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ ℝ) ℂ ↦ A (fun _ ↦ 1)) (by simp)
    convert h using 1
    funext x
    simp [Function.comp, iteratedDeriv_eq_iteratedFDeriv]
  have hint (k : ℕ) (hk : (k : ℕ∞) ≤ (j : ℕ∞)) : Integrable (iteratedDeriv k H) := by
    obtain ⟨h1, h2⟩ := hcs k (by exact_mod_cast hk)
    exact h1.integrable_of_hasCompactSupport h2
  have hfi := Real.fourier_iteratedDeriv (N := (j : ℕ∞)) (n := j) (by exact_mod_cast hH) hint le_rfl
  have hinv : 𝓕⁻ F = 𝓕 H := Real.fourierInv_eq_fourier_comp_neg F
  obtain ⟨hcj, hsj⟩ := hcs j le_rfl
  have hPl := (memLp_two_fourier_and_eLpNorm_eq (hcj.integrable_of_hasCompactSupport hsj)
    (hcj.memLp_of_hasCompactSupport hsj)).2
  have hDmeas : AEStronglyMeasurable (iteratedDeriv j F) volume :=
    (hF.continuous_iteratedDeriv j le_rfl).aestronglyMeasurable
  have hHint : Integrable H := hH.continuous.integrable_of_hasCompactSupport hHc
  have hFinvc : Continuous (𝓕⁻ F) := by
    rw [hinv]
    exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hHint
  have hDjHc : Continuous (𝓕 (iteratedDeriv j H)) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ (hcj.integrable_of_hasCompactSupport hsj)
  calc eLpNorm (fun t : ℝ ↦ ((2 * Real.pi * t : ℝ) : ℂ) ^ j * 𝓕⁻ F t) 2 volume
      = eLpNorm (𝓕 (iteratedDeriv j H)) 2 volume := by
        refine eLpNorm_congr_norm_ae (((by fun_prop : Continuous fun t : ℝ ↦
          ((2 * Real.pi * t : ℝ) : ℂ) ^ j).mul hFinvc).aestronglyMeasurable)
          hDjHc.aestronglyMeasurable (ae_of_all _ fun t ↦ ?_)
        rw [hfi, hinv]
        dsimp only
        have h2 : (2 * Real.pi * I * t : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * I := by
          push_cast; ring
        rw [h2, smul_eq_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_mul, Complex.norm_I,
          mul_one]
    _ = eLpNorm (iteratedDeriv j H) 2 volume := hPl
    _ = eLpNorm (iteratedDeriv j F ∘ Neg.neg) 2 volume := by
        refine eLpNorm_congr_norm_ae hcj.aestronglyMeasurable
          ((hF.continuous_iteratedDeriv j le_rfl).comp continuous_neg).aestronglyMeasurable
          (ae_of_all _ fun x ↦ ?_)
        rw [hHdef, iteratedDeriv_comp_neg, norm_smul, norm_pow, norm_neg, norm_one, one_pow,
          one_mul, Function.comp_apply]
    _ = eLpNorm (iteratedDeriv j F) 2 volume :=
        eLpNorm_comp_measurePreserving hDmeas (Measure.measurePreserving_neg volume)

/-- **Weighted `L²` moments from derivatives of the Fourier transform.** For each `j` there is a
constant `C` such that, whenever the `L²` Fourier transform of `v` is a `C^j` function `G`,
`‖(2π t) ^ j v(t)‖₂ ≤ C ∑_{i ≤ j} ‖G^(i)‖₂`. -/
theorem exists_eLpNorm_pow_mul_le_of_fourier (j : ℕ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (v : Lp ℂ 2 (volume : Measure ℝ)) (G : ℝ → ℂ), ContDiff ℝ j G →
      ((𝓕 v : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume] G →
      eLpNorm (fun t : ℝ ↦ ((2 * Real.pi * t : ℝ) : ℂ) ^ j * v t) 2 volume ≤
        C * ∑ i ∈ Finset.range (j + 1), eLpNorm (iteratedDeriv i G) 2 volume := by
  obtain ⟨A, -, hA⟩ := exists_eLpNorm_iteratedDeriv_cutoffMul_le j
  refine ⟨ENNReal.ofReal A, ENNReal.ofReal_ne_top, fun v G hG hv ↦ ?_⟩
  have hGmem : MemLp G 2 volume := (Lp.memLp (𝓕 v)).ae_eq hv
  have hGc : Continuous G := hG.continuous
  have hGnc (n : ℕ) : Continuous (cutoffMul n G) := (contDiff_cutoffMul n hG).continuous
  have hGns (n : ℕ) : HasCompactSupport (cutoffMul n G) := hasCompactSupport_cutoffMul n G
  have hGnI (n : ℕ) : Integrable (cutoffMul n G) :=
    (hGnc n).integrable_of_hasCompactSupport (hGns n)
  have hGnL (n : ℕ) : MemLp (cutoffMul n G) 2 volume :=
    (hGnc n).memLp_of_hasCompactSupport (hGns n)
  -- The cutoffs converge to `G` in `L²`, by dominated convergence.
  have hbound (n : ℕ) (x : ℝ) : ‖(cutoffMul n G - G) x‖ₑ ^ (2 : ℝ≥0∞).toReal ≤
      ‖G x‖ₑ ^ (2 : ℝ≥0∞).toReal := by
    apply ENNReal.rpow_le_rpow _ (by norm_num)
    have h01 := momentCutoffAt_mem_Icc n x
    have hle : ‖((momentCutoffAt n x : ℂ) - 1)‖ ≤ 1 := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        abs_le]
      constructor <;> linarith [h01.1, h01.2]
    have hn : ‖(cutoffMul n G - G) x‖ ≤ ‖G x‖ := by
      calc ‖(cutoffMul n G - G) x‖ = ‖((momentCutoffAt n x : ℂ) - 1) * G x‖ := by
            simp only [Pi.sub_apply, cutoffMul]
            congr 1
            ring
        _ = ‖((momentCutoffAt n x : ℂ) - 1)‖ * ‖G x‖ := norm_mul _ _
        _ ≤ 1 * ‖G x‖ := by gcongr
        _ = ‖G x‖ := one_mul _
    rw [← ofReal_norm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal hn
  have hlim (x : ℝ) : Tendsto (fun n : ℕ ↦ ‖(cutoffMul n G - G) x‖ₑ ^ (2 : ℝ≥0∞).toReal)
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ (cutoffMul n G - G) x) atTop (𝓝 0) := by
      have h := (((continuous_ofReal.tendsto 1).comp (tendsto_momentCutoffAt x)).mul_const
        (G x)).sub_const (G x)
      simpa [cutoffMul, Function.comp_def] using h
    have h2 := ((ENNReal.continuous_rpow_const (y := (2 : ℝ≥0∞).toReal)).tendsto _).comp
      ((continuous_eNorm.tendsto 0).comp h1)
    simpa [Function.comp_def, ENNReal.zero_rpow_of_pos] using h2
  have hconv : Tendsto (fun n ↦ eLpNorm (cutoffMul n G - G) 2 volume) atTop (𝓝 0) := by
    have hform (n : ℕ) : eLpNorm (cutoffMul n G - G) 2 volume =
        (∫⁻ x, ‖(cutoffMul n G - G) x‖ₑ ^ (2 : ℝ≥0∞).toReal) ^ (1 / (2 : ℝ≥0∞).toReal) :=
      eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        ((hGnc n).sub hGc).aestronglyMeasurable
    simp_rw [hform]
    have hfin : ∫⁻ x, ‖G x‖ₑ ^ (2 : ℝ≥0∞).toReal ≠ ⊤ :=
      (lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top
        hGmem.eLpNorm_lt_top).ne
    have hl := tendsto_lintegral_of_dominated_convergence (fun x ↦ ‖G x‖ₑ ^ (2 : ℝ≥0∞).toReal)
      (fun n ↦ ((hGnc n).sub hGc).measurable.eNorm.pow_const _)
      (fun n ↦ ae_of_all _ (hbound n)) hfin (ae_of_all _ hlim)
    have h := ((ENNReal.continuous_rpow_const (y := 1 / (2 : ℝ≥0∞).toReal)).tendsto _).comp hl
    simpa [Function.comp_def, ENNReal.zero_rpow_of_pos] using h
  -- The `L²` classes of the inverse transforms of the cutoffs converge to `v`.
  let W : ℕ → Lp ℂ 2 (volume : Measure ℝ) := fun n ↦ 𝓕⁻ ((hGnL n).toLp (cutoffMul n G))
  have hW : Tendsto W atTop (𝓝 v) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have heq (n : ℕ) : ‖W n - v‖ = (eLpNorm (cutoffMul n G - G) 2 volume).toReal := by
      set Φ := Lp.fourierTransformₗᵢ ℝ ℂ
      have hv' : v = Φ.symm (Φ v) := (Φ.symm_apply_apply v).symm
      have h1 : ‖W n - v‖ = ‖(hGnL n).toLp (cutoffMul n G) - 𝓕 v‖ := by
        change ‖Φ.symm ((hGnL n).toLp (cutoffMul n G)) - v‖ =
          ‖(hGnL n).toLp (cutoffMul n G) - Φ v‖
        conv_lhs => rw [hv', ← map_sub]
        exact Φ.symm.norm_map _
      rw [h1, Lp.norm_def]
      congr 1
      apply eLpNorm_congr_ae
      filter_upwards [Lp.coeFn_sub ((hGnL n).toLp (cutoffMul n G)) (𝓕 v), (hGnL n).coeFn_toLp,
        hv] with x h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3, Pi.sub_apply]
    simp_rw [heq]
    have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hconv
    simpa [Function.comp_def] using h
  obtain ⟨ns, -, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hW).exists_seq_tendsto_ae
  have hrep : ∀ᵐ x ∂volume, ∀ n, (W n : ℝ → ℂ) x = 𝓕⁻ (cutoffMul n G) x := by
    rw [ae_all_iff]
    intro n
    filter_upwards [fourierInv_ae_eq_fourierInv_toLp (hGnI n) (hGnL n)] with x hx
    exact hx.symm
  have hpoly : Continuous fun t : ℝ ↦ ((2 * Real.pi * t : ℝ) : ℂ) ^ j := by fun_prop
  have hlimv : ∀ᵐ x ∂volume, Tendsto
      (fun k ↦ ((2 * Real.pi * x : ℝ) : ℂ) ^ j * 𝓕⁻ (cutoffMul (ns k) G) x) atTop
      (𝓝 (((2 * Real.pi * x : ℝ) : ℂ) ^ j * v x)) := by
    filter_upwards [hae, hrep] with x hx hr
    have hx' : Tendsto (fun k ↦ 𝓕⁻ (cutoffMul (ns k) G) x) atTop (𝓝 (v x)) := by
      simpa only [hr] using hx
    exact hx'.const_mul _
  have hcontF (n : ℕ) : Continuous (𝓕⁻ (cutoffMul n G)) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner.neg
      (hGnI n)
  calc eLpNorm (fun t : ℝ ↦ ((2 * Real.pi * t : ℝ) : ℂ) ^ j * v t) 2 volume
      ≤ atTop.liminf (fun k ↦ eLpNorm
          (fun t : ℝ ↦ ((2 * Real.pi * t : ℝ) : ℂ) ^ j * 𝓕⁻ (cutoffMul (ns k) G) t) 2 volume) :=
        Lp.eLpNorm_lim_le_liminf_eLpNorm (fun k ↦ (hpoly.mul (hcontF (ns k))).aestronglyMeasurable)
          _ (hpoly.aestronglyMeasurable.mul (Lp.aestronglyMeasurable v)) hlimv
    _ ≤ ENNReal.ofReal A * ∑ i ∈ Finset.range (j + 1), eLpNorm (iteratedDeriv i G) 2 volume := by
        refine liminf_le_of_frequently_le' (Frequently.of_forall fun k ↦ ?_)
        rw [eLpNorm_pow_mul_fourierInv_eq (contDiff_cutoffMul (ns k) hG) (hGns (ns k))]
        exact hA (ns k) G hG

end Moments

end RiemannMasullo
