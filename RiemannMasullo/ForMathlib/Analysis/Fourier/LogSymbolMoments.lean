module

public import RiemannMasullo.ForMathlib.Analysis.Fourier.L2Moments
public import RiemannMasullo.ForMathlib.Analysis.Fourier.LogSymbolDecay
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Weighted `L²` moments under a logarithmic Fourier multiplier

Let `m` be smooth with `|m^(k)(ξ)| ≤ C_k (1 + log (2 + |ξ|)) ^ k`, the bound the Tate phase satisfies.
If `φ` has integrable moments `y ^ i φ(y)` with integrable derivatives for `i ≤ j`, and the `L²`
Fourier transform of `v` is `m · 𝓕 φ`, then `‖(2π t) ^ j v‖₂` is bounded by a constant, depending
only on `m` and `j`, times `∑_{i ≤ j} (‖y ^ i φ‖₁ + ‖(y ^ i φ)'‖₁)`
(`exists_eLpNorm_pow_mul_le_of_logSymbol`). Only one derivative of `φ` enters, so the bound stays
uniform for inputs with steep cutoffs whose derivatives have bounded `L¹` norm.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Complex
open scoped FourierTransform ENNReal NNReal Topology ContDiff

namespace RiemannMasullo

section LogSymbolMoments

/-- A function with an integrable derivative has Fourier transform `O(1 / (1 + |ξ|))`. -/
theorem one_add_abs_mul_norm_fourier_le {f : ℝ → ℂ} (hf : Integrable f)
    (hd : Differentiable ℝ f) (hf' : Integrable (deriv f)) (ξ : ℝ) :
    (1 + |ξ|) * ‖𝓕 f ξ‖ ≤ (∫ y, ‖f y‖) + ∫ y, ‖deriv f y‖ := by
  have h1 : ‖𝓕 f ξ‖ ≤ ∫ y, ‖f y‖ := Real.norm_fourier_le_integral_norm f ξ
  have h2 : ‖𝓕 (deriv f) ξ‖ ≤ ∫ y, ‖deriv f y‖ := Real.norm_fourier_le_integral_norm _ ξ
  rw [Real.fourier_deriv hf hd hf'] at h2
  dsimp only at h2
  have hn : ‖(2 * Real.pi * I * ξ : ℂ) • 𝓕 f ξ‖ = 2 * Real.pi * |ξ| * ‖𝓕 f ξ‖ := by
    rw [show (2 * Real.pi * I * ξ : ℂ) = ((2 * Real.pi * ξ : ℝ) : ℂ) * I by push_cast; ring,
      smul_eq_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
  rw [hn] at h2
  have hpi : 1 ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
  have h0 : 0 ≤ |ξ| * ‖𝓕 f ξ‖ := mul_nonneg (abs_nonneg ξ) (norm_nonneg _)
  have h3 : |ξ| * ‖𝓕 f ξ‖ ≤ ∫ y, ‖deriv f y‖ := by nlinarith
  nlinarith

/-- The derivatives of `𝓕 φ` are Fourier transforms of the moments of `φ`. -/
private theorem iteratedDeriv_fourier_eq_smul {φ : ℝ → ℂ} {j : ℕ}
    (hφ : ∀ i ≤ j, Integrable (fun y : ℝ ↦ y ^ i • φ y)) {k : ℕ} (hk : k ≤ j) (ξ : ℝ) :
    iteratedDeriv k (𝓕 φ) ξ = (-2 * Real.pi * I) ^ k * 𝓕 (fun y : ℝ ↦ y ^ k • φ y) ξ := by
  have h := Real.iteratedDeriv_fourier (N := (j : ℕ∞)) (f := φ) (n := k)
    (fun n hn ↦ hφ n (by exact_mod_cast hn)) (by exact_mod_cast hk)
  rw [h, Real.fourier_eq, Real.fourier_eq, ← integral_const_mul]
  congr 1
  funext v
  simp only [Circle.smul_def, smul_eq_mul, Complex.real_smul, mul_pow]
  push_cast
  ring

private theorem contDiff_fourier_of_moments {φ : ℝ → ℂ} {j : ℕ}
    (hφ : ∀ i ≤ j, Integrable (fun y : ℝ ↦ y ^ i • φ y)) : ContDiff ℝ j (𝓕 φ) := by
  apply Real.contDiff_fourier
  intro n hn
  refine ((hφ n (by exact_mod_cast hn)).norm).congr (ae_of_all _ fun v ↦ ?_)
  simp [norm_pow]

/-- The weight `(1 + log (2 + |ξ|)) ^ j / (1 + |ξ|)` is square integrable. -/
private theorem memLp_two_logWeight (j : ℕ) :
    MemLp (fun ξ : ℝ ↦ (1 + Real.log (2 + |ξ|)) ^ j / (1 + |ξ|)) 2 volume := by
  obtain ⟨D, hD0, hD⟩ := exists_one_add_log_pow_le_rpow (2 * j)
  have hcont : Continuous (fun ξ : ℝ ↦ (1 + Real.log (2 + |ξ|)) ^ j / (1 + |ξ|)) := by
    refine Continuous.div ?_ (by fun_prop) (fun ξ ↦ by positivity)
    exact (continuous_const.add ((by fun_prop : Continuous fun ξ : ℝ ↦ 2 + |ξ|).log
      (fun ξ ↦ by positivity))).pow j
  rw [memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable]
  have hint : Integrable (fun ξ : ℝ ↦ D * (1 + ‖ξ‖) ^ (-(3 / 2 : ℝ))) :=
    (integrable_one_add_norm (by norm_num)).const_mul D
  refine hint.mono' (hcont.norm.pow 2).aestronglyMeasurable (ae_of_all _ fun ξ ↦ ?_)
  have hx : 1 ≤ 1 + |ξ| := by linarith [abs_nonneg ξ]
  have hpos : 0 < 1 + |ξ| := by linarith
  have hlog : 0 ≤ 1 + Real.log (2 + |ξ|) := by
    have : 0 ≤ Real.log (2 + |ξ|) := Real.log_nonneg (by linarith [abs_nonneg ξ])
    linarith
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.norm_eq_abs, abs_of_nonneg
    (by positivity), div_pow, ← pow_mul, mul_comm j 2]
  have h1 := hD |ξ| (abs_nonneg ξ)
  calc (1 + Real.log (2 + |ξ|)) ^ (2 * j) / (1 + |ξ|) ^ 2
      ≤ D * (1 + |ξ|) ^ (1 / 2 : ℝ) / (1 + |ξ|) ^ 2 := by gcongr
    _ = D * (1 + ‖ξ‖) ^ (-(3 / 2 : ℝ)) := by
      rw [Real.norm_eq_abs, mul_div_assoc, ← Real.rpow_natCast, ← Real.rpow_sub hpos]
      norm_num

/-- **Weighted `L²` moments under a logarithmic multiplier.** For `m` smooth with
`|m^(k)(ξ)| ≤ C_k (1 + log (2 + |ξ|)) ^ k` and each `j`, there is a constant `B` such that,
whenever `y ^ i φ(y)` is integrable and differentiable with integrable derivative for `i ≤ j` and
the `L²` Fourier transform of `v` is `m · 𝓕 φ`,
`‖(2π t) ^ j v‖₂ ≤ B ∑_{i ≤ j} (‖y ^ i φ‖₁ + ‖(y ^ i φ)'‖₁)`. -/
theorem exists_eLpNorm_pow_mul_le_of_logSymbol {m : ℝ → ℂ} (hm : ContDiff ℝ ∞ m)
    (hmb : ∀ k : ℕ, ∃ C : ℝ, ∀ ξ, ‖iteratedDeriv k m ξ‖ ≤ C * (1 + Real.log (2 + |ξ|)) ^ k)
    (j : ℕ) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ (v : Lp ℂ 2 (volume : Measure ℝ)) (φ : ℝ → ℂ),
      (∀ i ≤ j, Integrable (fun y : ℝ ↦ y ^ i • φ y)) →
      (∀ i ≤ j, Differentiable ℝ (fun y : ℝ ↦ y ^ i • φ y)) →
      (∀ i ≤ j, Integrable (deriv (fun y : ℝ ↦ y ^ i • φ y))) →
      ((𝓕 v : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume] (fun ξ ↦ m ξ * 𝓕 φ ξ) →
      eLpNorm (fun t : ℝ ↦ ((2 * Real.pi * t : ℝ) : ℂ) ^ j * v t) 2 volume ≤
        B * ∑ i ∈ Finset.range (j + 1), ENNReal.ofReal
          ((∫ y, ‖y ^ i • φ y‖) + ∫ y, ‖deriv (fun y : ℝ ↦ y ^ i • φ y) y‖) := by
  obtain ⟨C, hC, hmom⟩ := exists_eLpNorm_pow_mul_le_of_fourier j
  choose Cm hCm using hmb
  set w : ℝ → ℝ := fun ξ ↦ (1 + Real.log (2 + |ξ|)) ^ j / (1 + |ξ|) with hwdef
  have hw := memLp_two_logWeight j
  set M : ℕ → ℝ := fun k ↦ ∑ i ∈ Finset.range (k + 1),
    (k.choose i : ℝ) * |Cm i| * (2 * Real.pi) ^ (k - i) with hMdef
  have hM0 (k : ℕ) : 0 ≤ M k := Finset.sum_nonneg fun i _ ↦ by positivity
  refine ⟨C * eLpNorm w 2 volume * ∑ k ∈ Finset.range (j + 1), ENNReal.ofReal (M k),
    ENNReal.mul_ne_top (ENNReal.mul_ne_top hC hw.eLpNorm_ne_top)
      (ENNReal.sum_ne_top.2 fun _ _ ↦ ENNReal.ofReal_ne_top), ?_⟩
  intro v φ hφ hφd hφd' hv
  set Nf : ℕ → ℝ := fun l ↦ (∫ y, ‖y ^ l • φ y‖) + ∫ y, ‖deriv (fun y : ℝ ↦ y ^ l • φ y) y‖
    with hNfdef
  have hN0 (l : ℕ) : 0 ≤ Nf l := add_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)
    (integral_nonneg fun _ ↦ norm_nonneg _)
  set S : ℝ := ∑ l ∈ Finset.range (j + 1), Nf l with hSdef
  have hψ : ContDiff ℝ j (𝓕 φ) := contDiff_fourier_of_moments hφ
  set G : ℝ → ℂ := fun ξ ↦ m ξ * 𝓕 φ ξ with hGdef
  have hG : ContDiff ℝ j G := (hm.of_le (by exact_mod_cast le_top)).mul hψ
  -- Pointwise bounds on the derivatives of `𝓕 φ` and of `G`.
  have hψb (l : ℕ) (hl : l ≤ j) (ξ : ℝ) :
      ‖iteratedDeriv l (𝓕 φ) ξ‖ ≤ (2 * Real.pi) ^ l * Nf l / (1 + |ξ|) := by
    rw [iteratedDeriv_fourier_eq_smul hφ hl, norm_mul, norm_pow, le_div_iff₀ (by positivity)]
    have hnorm : ‖(-2 * Real.pi * I : ℂ)‖ = 2 * Real.pi := by
      rw [show (-2 * Real.pi * I : ℂ) = ((-2 * Real.pi : ℝ) : ℂ) * I by push_cast; ring,
        norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_neg, abs_two, abs_of_pos Real.pi_pos]
    rw [hnorm, mul_assoc]
    gcongr
    rw [mul_comm]
    exact one_add_abs_mul_norm_fourier_le (hφ l hl) (hφd l hl) (hφd' l hl) ξ
  have hL1 (ξ : ℝ) : 1 ≤ 1 + Real.log (2 + |ξ|) := by
    have : 0 ≤ Real.log (2 + |ξ|) := Real.log_nonneg (by linarith [abs_nonneg ξ])
    linarith
  have hGb (k : ℕ) (hk : k ≤ j) (ξ : ℝ) : ‖iteratedDeriv k G ξ‖ ≤ M k * S * w ξ := by
    rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    refine (norm_iteratedFDeriv_mul_le (hm.of_le (by exact_mod_cast le_top)) hψ ξ
      (by exact_mod_cast hk)).trans ?_
    simp only [hMdef, Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    have hmi : ‖iteratedDeriv i m ξ‖ ≤ |Cm i| * (1 + Real.log (2 + |ξ|)) ^ j :=
      (hCm i ξ).trans (mul_le_mul (le_abs_self _) (pow_le_pow_right₀ (hL1 ξ) (hik.trans hk))
        (pow_nonneg (by linarith [hL1 ξ]) _) (abs_nonneg _))
    have hLj : 0 ≤ (1 + Real.log (2 + |ξ|)) ^ j := pow_nonneg (by linarith [hL1 ξ]) _
    have hA0 : 0 ≤ (k.choose i : ℝ) * (|Cm i| * (1 + Real.log (2 + |ξ|)) ^ j) :=
      mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (abs_nonneg _) hLj)
    have hden : 0 < 1 + |ξ| := by linarith [abs_nonneg ξ]
    have hψi := hψb (k - i) ((Nat.sub_le k i).trans hk) ξ
    have hNS : Nf (k - i) ≤ S := Finset.single_le_sum (f := Nf) (fun l _ ↦ hN0 l)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le ((Nat.sub_le k i).trans hk)))
    calc (k.choose i : ℝ) * ‖iteratedDeriv i m ξ‖ * ‖iteratedDeriv (k - i) (𝓕 φ) ξ‖
        ≤ (k.choose i : ℝ) * (|Cm i| * (1 + Real.log (2 + |ξ|)) ^ j) *
            ((2 * Real.pi) ^ (k - i) * Nf (k - i) / (1 + |ξ|)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hmi (Nat.cast_nonneg _)) hψi (norm_nonneg _) hA0
      _ ≤ (k.choose i : ℝ) * (|Cm i| * (1 + Real.log (2 + |ξ|)) ^ j) *
            ((2 * Real.pi) ^ (k - i) * S / (1 + |ξ|)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hNS (by positivity)) hden.le) hA0
      _ = (k.choose i : ℝ) * |Cm i| * (2 * Real.pi) ^ (k - i) * S * w ξ := by
          simp only [hwdef]
          ring
  have hGL (k : ℕ) (hk : k ≤ j) : eLpNorm (iteratedDeriv k G) 2 volume ≤
      ENNReal.ofReal (M k * S) * eLpNorm w 2 volume := by
    calc eLpNorm (iteratedDeriv k G) 2 volume ≤ eLpNorm (fun ξ ↦ (M k * S) * w ξ) 2 volume :=
          eLpNorm_mono_real ((hG.continuous_iteratedDeriv k (by exact_mod_cast hk)).aestronglyMeasurable)
            (fun ξ ↦ (hGb k hk ξ).trans_eq (by ring))
      _ = ENNReal.ofReal (M k * S) * eLpNorm w 2 volume := by
          rw [← Real.eNorm_eq_ofReal (mul_nonneg (hM0 k) (Finset.sum_nonneg fun l _ ↦ hN0 l)),
            ← eLpNorm_const_smul]
          rfl
  have hSsum : ENNReal.ofReal S = ∑ l ∈ Finset.range (j + 1), ENNReal.ofReal (Nf l) :=
    ENNReal.ofReal_sum_of_nonneg fun l _ ↦ hN0 l
  calc eLpNorm (fun t : ℝ ↦ ((2 * Real.pi * t : ℝ) : ℂ) ^ j * v t) 2 volume
      ≤ C * ∑ k ∈ Finset.range (j + 1), eLpNorm (iteratedDeriv k G) 2 volume := hmom v G hG hv
    _ ≤ C * ∑ k ∈ Finset.range (j + 1), ENNReal.ofReal (M k * S) * eLpNorm w 2 volume := by
        gcongr with k hk
        exact hGL k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    _ = C * eLpNorm w 2 volume * (∑ k ∈ Finset.range (j + 1), ENNReal.ofReal (M k)) *
          ENNReal.ofReal S := by
        have h : ∀ k ∈ Finset.range (j + 1), ENNReal.ofReal (M k * S) * eLpNorm w 2 volume =
            ENNReal.ofReal (M k) * (ENNReal.ofReal S * eLpNorm w 2 volume) := fun k _ ↦ by
          rw [ENNReal.ofReal_mul (hM0 k)]
          ring
        rw [Finset.sum_congr rfl h, ← Finset.sum_mul]
        ring
    _ = _ := by rw [hSsum]

end LogSymbolMoments

end RiemannMasullo
