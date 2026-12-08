module

public import RiemannMasullo.ForMathlib.Analysis.Fourier.L2Moments
import RiemannMasullo.ForMathlib.Analysis.Fourier.LogSymbolMoments
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Weighted `L²` moments under a Fourier multiplier of slow polynomial growth

Let `m` be smooth with `|m^(k)(ξ)| ≤ A (1 + |ξ|) ^ (1/4)` for `k ≤ j`. If `φ` has integrable
moments `y ^ i φ(y)` with integrable derivatives for `i ≤ j`, and the `L²` Fourier transform of `v`
is `m · 𝓕 φ`, then `‖(2π t) ^ j v‖₂ ≤ B₀ A ∑_{i ≤ j} (‖y ^ i φ‖₁ + ‖(y ^ i φ)'‖₁)` with `B₀`
depending only on `j` (`eLpNorm_pow_mul_le_of_rpowSymbol`). This is the bound of
`exists_eLpNorm_pow_mul_le_of_logSymbol` with the constant linear in the size `A` of the symbol, so
that it holds uniformly over a family of symbols. Only one derivative of `φ` enters, which is why
the growth exponent must be below `1/2`.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Complex
open scoped FourierTransform ENNReal NNReal Topology ContDiff

namespace RiemannMasullo

section RpowSymbolMoments

/-- The derivatives of `𝓕 φ` are Fourier transforms of the moments of `φ` (as in
`LogSymbolMoments`). -/
private theorem iteratedDeriv_fourier_eq_smul' {φ : ℝ → ℂ} {j : ℕ}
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

/-- **Weighted `L²` moments under a symbol of slow polynomial growth, with explicit
dependence on the symbol.** For each `j` there is `B₀ < ∞` such that, for every smooth `m` with
`|m^(k)(ξ)| ≤ A (1 + |ξ|) ^ (1/4)` for `k ≤ j`, every `φ` whose moments `y ^ i φ(y)`, `i ≤ j`, are
integrable and differentiable with integrable derivatives, and every `v` whose `L²` Fourier
transform is `m · 𝓕 φ`, `‖(2π t) ^ j v‖₂ ≤ B₀ A ∑_{i ≤ j} (‖y ^ i φ‖₁ + ‖(y ^ i φ)'‖₁)`. -/
theorem eLpNorm_pow_mul_le_of_rpowSymbol (j : ℕ) :
    ∃ B₀ : ℝ≥0∞, B₀ ≠ ⊤ ∧ ∀ (m : ℝ → ℂ), ContDiff ℝ ∞ m → ∀ A : ℝ,
      (∀ k ≤ j, ∀ ξ, ‖iteratedDeriv k m ξ‖ ≤ A * (1 + |ξ|) ^ (1 / 4 : ℝ)) →
      ∀ (v : Lp ℂ 2 (volume : Measure ℝ)) (φ : ℝ → ℂ),
      (∀ i ≤ j, Integrable (fun y : ℝ ↦ y ^ i • φ y)) →
      (∀ i ≤ j, Differentiable ℝ (fun y : ℝ ↦ y ^ i • φ y)) →
      (∀ i ≤ j, Integrable (deriv (fun y : ℝ ↦ y ^ i • φ y))) →
      ((𝓕 v : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume] (fun ξ ↦ m ξ * 𝓕 φ ξ) →
      eLpNorm (fun t : ℝ ↦ ((2 * Real.pi * t : ℝ) : ℂ) ^ j * v t) 2 volume ≤
        B₀ * ENNReal.ofReal A * ∑ i ∈ Finset.range (j + 1), ENNReal.ofReal
          ((∫ y, ‖y ^ i • φ y‖) + ∫ y, ‖deriv (fun y : ℝ ↦ y ^ i • φ y) y‖) := by
  obtain ⟨C, hC, hmom⟩ := exists_eLpNorm_pow_mul_le_of_fourier j
  set w : ℝ → ℝ := fun ξ ↦ (1 + |ξ|) ^ (-(3 / 4 : ℝ)) with hwdef
  have hwc : Continuous w :=
    (continuous_const.add continuous_abs).rpow_const fun ξ ↦
      Or.inl (add_pos_of_pos_of_nonneg one_pos (abs_nonneg ξ)).ne'
  have hw : MemLp w 2 volume := by
    rw [memLp_two_iff_integrable_sq_norm hwc.aestronglyMeasurable]
    refine (integrable_one_add_norm (E := ℝ) (μ := volume) (r := 3 / 2) (by norm_num)).congr
      (ae_of_all _ fun ξ ↦ ?_)
    have h0 : 0 < 1 + |ξ| := by positivity
    simp only [hwdef, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos h0 _)]
    rw [← Real.rpow_natCast, ← Real.rpow_mul h0.le]
    norm_num
  set M : ℝ := 2 ^ j * (2 * Real.pi) ^ j with hMdef
  have hM0 : 0 ≤ M := by positivity
  refine ⟨C * eLpNorm w 2 volume * ENNReal.ofReal ((j + 1 : ℕ) * M),
    ENNReal.mul_ne_top (ENNReal.mul_ne_top hC hw.eLpNorm_ne_top) ENNReal.ofReal_ne_top, ?_⟩
  intro m hm A hmb v φ hφ hφd hφd' hv
  have hA : 0 ≤ A := by
    have h := hmb 0 (Nat.zero_le j) 0
    simp only [abs_zero, add_zero, Real.one_rpow, mul_one] at h
    exact (norm_nonneg _).trans h
  set Nf : ℕ → ℝ := fun l ↦ (∫ y, ‖y ^ l • φ y‖) + ∫ y, ‖deriv (fun y : ℝ ↦ y ^ l • φ y) y‖
    with hNfdef
  have hN0 (l : ℕ) : 0 ≤ Nf l := add_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)
    (integral_nonneg fun _ ↦ norm_nonneg _)
  set S : ℝ := ∑ l ∈ Finset.range (j + 1), Nf l with hSdef
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun l _ ↦ hN0 l
  have hψ : ContDiff ℝ j (𝓕 φ) := by
    apply Real.contDiff_fourier
    intro n hn
    refine ((hφ n (by exact_mod_cast hn)).norm).congr (ae_of_all _ fun v ↦ ?_)
    simp [norm_pow]
  set G : ℝ → ℂ := fun ξ ↦ m ξ * 𝓕 φ ξ with hGdef
  have hG : ContDiff ℝ j G := (hm.of_le (by exact_mod_cast le_top)).mul hψ
  have hpi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
  have hψb (l : ℕ) (hl : l ≤ j) (ξ : ℝ) :
      ‖iteratedDeriv l (𝓕 φ) ξ‖ ≤ (2 * Real.pi) ^ j * S / (1 + |ξ|) := by
    rw [iteratedDeriv_fourier_eq_smul' hφ hl, norm_mul, norm_pow, le_div_iff₀ (by positivity)]
    have hnorm : ‖(-2 * Real.pi * I : ℂ)‖ = 2 * Real.pi := by
      rw [show (-2 * Real.pi * I : ℂ) = ((-2 * Real.pi : ℝ) : ℂ) * I by push_cast; ring,
        norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_neg, abs_two, abs_of_pos Real.pi_pos]
    rw [hnorm, mul_assoc]
    have hNS : Nf l ≤ S := Finset.single_le_sum (f := Nf) (fun l _ ↦ hN0 l)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hl))
    calc (2 * Real.pi) ^ l * (‖𝓕 (fun y : ℝ ↦ y ^ l • φ y) ξ‖ * (1 + |ξ|))
        ≤ (2 * Real.pi) ^ j * Nf l := by
          rw [mul_comm ‖_‖]
          exact mul_le_mul (pow_le_pow_right₀ hpi hl)
            (one_add_abs_mul_norm_fourier_le (hφ l hl) (hφd l hl) (hφd' l hl) ξ)
            (by positivity) (by positivity)
      _ ≤ (2 * Real.pi) ^ j * S := mul_le_mul_of_nonneg_left hNS (by positivity)
  have hGb (k : ℕ) (hk : k ≤ j) (ξ : ℝ) : ‖iteratedDeriv k G ξ‖ ≤ M * A * S * w ξ := by
    have h0 : 0 < 1 + |ξ| := by positivity
    have hpow : (1 + |ξ|) ^ (1 / 4 : ℝ) / (1 + |ξ|) = w ξ := by
      simp only [hwdef]
      rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add h0]
      norm_num
    rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    refine (norm_iteratedFDeriv_mul_le (hm.of_le (by exact_mod_cast le_top)) hψ ξ
      (by exact_mod_cast hk)).trans ?_
    calc ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i m ξ‖ *
          ‖iteratedFDeriv ℝ (k - i) (𝓕 φ) ξ‖
        ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
          (A * (2 * Real.pi) ^ j * S * w ξ) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,
            norm_iteratedFDeriv_eq_norm_iteratedDeriv, mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          calc ‖iteratedDeriv i m ξ‖ * ‖iteratedDeriv (k - i) (𝓕 φ) ξ‖
              ≤ (A * (1 + |ξ|) ^ (1 / 4 : ℝ)) * ((2 * Real.pi) ^ j * S / (1 + |ξ|)) :=
                mul_le_mul (hmb i (hik.trans hk) ξ) (hψb (k - i) ((Nat.sub_le k i).trans hk) ξ)
                  (norm_nonneg _) (by positivity)
            _ = A * (2 * Real.pi) ^ j * S * ((1 + |ξ|) ^ (1 / 4 : ℝ) / (1 + |ξ|)) := by ring
            _ = A * (2 * Real.pi) ^ j * S * w ξ := by rw [hpow]
      _ = 2 ^ k * (A * (2 * Real.pi) ^ j * S * w ξ) := by
          rw [← Finset.sum_mul]
          congr 1
          exact_mod_cast Nat.sum_range_choose k
      _ ≤ 2 ^ j * (A * (2 * Real.pi) ^ j * S * w ξ) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hk) (by positivity)
      _ = M * A * S * w ξ := by rw [hMdef]; ring
  have hGL (k : ℕ) (hk : k ≤ j) : eLpNorm (iteratedDeriv k G) 2 volume ≤
      ENNReal.ofReal (M * A * S) * eLpNorm w 2 volume := by
    calc eLpNorm (iteratedDeriv k G) 2 volume ≤ eLpNorm (fun ξ ↦ (M * A * S) * w ξ) 2 volume :=
          eLpNorm_mono_real
            ((hG.continuous_iteratedDeriv k (by exact_mod_cast hk)).aestronglyMeasurable)
            (fun ξ ↦ (hGb k hk ξ).trans_eq (by ring))
      _ = ENNReal.ofReal (M * A * S) * eLpNorm w 2 volume := by
          rw [← Real.eNorm_eq_ofReal (by positivity), ← eLpNorm_const_smul]
          rfl
  have hSsum : ENNReal.ofReal S = ∑ l ∈ Finset.range (j + 1), ENNReal.ofReal (Nf l) :=
    ENNReal.ofReal_sum_of_nonneg fun l _ ↦ hN0 l
  calc eLpNorm (fun t : ℝ ↦ ((2 * Real.pi * t : ℝ) : ℂ) ^ j * v t) 2 volume
      ≤ C * ∑ k ∈ Finset.range (j + 1), eLpNorm (iteratedDeriv k G) 2 volume := hmom v G hG hv
    _ ≤ C * ∑ k ∈ Finset.range (j + 1), ENNReal.ofReal (M * A * S) * eLpNorm w 2 volume := by
        gcongr with k hk
        exact hGL k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    _ = C * (((j + 1 : ℕ) : ℝ≥0∞) * (ENNReal.ofReal (M * A * S) * eLpNorm w 2 volume)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = C * eLpNorm w 2 volume * ENNReal.ofReal ((j + 1 : ℕ) * M) * ENNReal.ofReal A *
          ENNReal.ofReal S := by
        have e1 : ENNReal.ofReal ((j + 1 : ℕ) * M) = ((j + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal M := by
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
        have e2 : ENNReal.ofReal (M * A * S) =
            ENNReal.ofReal M * ENNReal.ofReal A * ENNReal.ofReal S := by
          rw [ENNReal.ofReal_mul (mul_nonneg hM0 hA), ENNReal.ofReal_mul hM0]
        rw [e1, e2]
        ring
    _ = _ := by rw [hSsum]

end RpowSymbolMoments

end RiemannMasullo
