module

public import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Fourier multipliers whose derivatives grow logarithmically

If a smooth symbol `m` on the real line has `k`th derivative of size at most a constant times
`(1 + log (2 + |ξ|)) ^ k`, and `ψ` is smooth with every derivative `O((1 + |ξ|) ^ (-2))`, then
every derivative of `m ψ` is integrable, and the inverse Fourier transform of `m ψ` decays faster
than every power. This is the decay of the reflected profiles `U* h` in the cofinal projection
comparison for Theorem 12.4.1.1, where `m` is the Tate phase on the critical line.
-/

@[expose] public noncomputable section

open MeasureTheory Real
open scoped FourierTransform ContDiff

namespace RiemannMasullo

/-- A power of `1 + log (2 + x)` is at most a constant times `(1 + x) ^ (1/2)` for `x ≥ 0`. -/
theorem exists_one_add_log_pow_le_rpow (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 ≤ x →
      (1 + Real.log (2 + x)) ^ k ≤ C * (1 + x) ^ (1 / 2 : ℝ) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨1, one_pos, fun x hx ↦ ?_⟩
    rw [pow_zero, one_mul]
    exact Real.one_le_rpow (by linarith) (by norm_num)
  · set ε : ℝ := 1 / (2 * k) with hε
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    have hεpos : 0 < ε := by positivity
    refine ⟨(1 + 2 * k) ^ k * Real.sqrt 2, by positivity, fun x hx ↦ ?_⟩
    have h2x : (1 : ℝ) ≤ 2 + x := by linarith
    have hlog : Real.log (2 + x) ≤ (2 + x) ^ ε / ε := Real.log_le_rpow_div (by linarith) hεpos
    have hpow1 : 1 ≤ (2 + x) ^ ε := Real.one_le_rpow h2x hεpos.le
    have hdiv : (2 + x) ^ ε / ε = 2 * k * (2 + x) ^ ε := by
      rw [hε]; field_simp
    have hbase : 1 + Real.log (2 + x) ≤ (1 + 2 * k) * (2 + x) ^ ε := by
      rw [hdiv] at hlog; nlinarith
    have hlog0 : 0 ≤ 1 + Real.log (2 + x) := by linarith [Real.log_nonneg h2x]
    calc (1 + Real.log (2 + x)) ^ k ≤ ((1 + 2 * k) * (2 + x) ^ ε) ^ k :=
          pow_le_pow_left₀ hlog0 hbase k
      _ = (1 + 2 * k) ^ k * (2 + x) ^ (1 / 2 : ℝ) := by
          rw [mul_pow, ← Real.rpow_natCast ((2 + x) ^ ε), ← Real.rpow_mul (by linarith)]
          congr 2
          rw [hε]; field_simp
      _ ≤ (1 + 2 * k) ^ k * (Real.sqrt 2 * (1 + x) ^ (1 / 2 : ℝ)) := by
          gcongr
          rw [Real.sqrt_eq_rpow, ← Real.mul_rpow (by norm_num) (by linarith)]
          exact Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
      _ = _ := by ring

/-- Every derivative of a log-growth symbol times a function whose derivatives are
`O((1 + |ξ|) ^ (-2))` is bounded by a constant times `(1 + |ξ|) ^ (-3/2)`. -/
theorem exists_norm_iteratedDeriv_mul_le_of_logSymbol {m ψ : ℝ → ℂ}
    (hm : ContDiff ℝ ∞ m) (hψ : ContDiff ℝ ∞ ψ)
    (hmb : ∀ j : ℕ, ∃ C : ℝ, ∀ ξ, ‖iteratedDeriv j m ξ‖ ≤ C * (1 + Real.log (2 + |ξ|)) ^ j)
    (hψb : ∀ j : ℕ, ∃ D : ℝ, ∀ ξ, ‖iteratedDeriv j ψ ξ‖ ≤ D * (1 + |ξ|) ^ (-2 : ℝ)) (k : ℕ) :
    ∃ B : ℝ, ∀ ξ : ℝ, ‖iteratedDeriv k (fun ξ ↦ m ξ * ψ ξ) ξ‖ ≤ B * (1 + ‖ξ‖) ^ (-(3 / 2 : ℝ)) := by
  choose Cm hCm using hmb
  choose Dψ hDψ using hψb
  obtain ⟨E, hE, hEb⟩ := exists_one_add_log_pow_le_rpow k
  let B : ℝ := ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * |Cm i| * |Dψ (k - i)|
  refine ⟨B * E, fun ξ ↦ ?_⟩
  have hξ0 : 0 ≤ |ξ| := abs_nonneg ξ
  have hlog1 : 1 ≤ 1 + Real.log (2 + |ξ|) := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 2 + |ξ| by linarith); linarith
  have hpos : 0 < 1 + |ξ| := by linarith
  have hw0 : 0 ≤ (1 + |ξ|) ^ (-2 : ℝ) := Real.rpow_nonneg hpos.le _
  rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  refine (norm_iteratedFDeriv_mul_le hm hψ ξ (by exact_mod_cast le_top)).trans ?_
  simp_rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  have hterm (i : ℕ) (hi : i ∈ Finset.range (k + 1)) :
      (k.choose i : ℝ) * ‖iteratedDeriv i m ξ‖ * ‖iteratedDeriv (k - i) ψ ξ‖ ≤
        (k.choose i : ℝ) * |Cm i| * |Dψ (k - i)| *
          ((1 + Real.log (2 + |ξ|)) ^ k * (1 + |ξ|) ^ (-2 : ℝ)) := by
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have h1 : ‖iteratedDeriv i m ξ‖ ≤ |Cm i| * (1 + Real.log (2 + |ξ|)) ^ k :=
      (hCm i ξ).trans (mul_le_mul (le_abs_self _) (pow_le_pow_right₀ hlog1 hik)
        (by positivity) (abs_nonneg _))
    have h2 : ‖iteratedDeriv (k - i) ψ ξ‖ ≤ |Dψ (k - i)| * (1 + |ξ|) ^ (-2 : ℝ) :=
      (hDψ (k - i) ξ).trans (mul_le_mul_of_nonneg_right (le_abs_self _) hw0)
    calc (k.choose i : ℝ) * ‖iteratedDeriv i m ξ‖ * ‖iteratedDeriv (k - i) ψ ξ‖
        ≤ (k.choose i : ℝ) * (|Cm i| * (1 + Real.log (2 + |ξ|)) ^ k) *
            (|Dψ (k - i)| * (1 + |ξ|) ^ (-2 : ℝ)) := by gcongr
      _ = _ := by ring
  calc _ ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * |Cm i| * |Dψ (k - i)| *
          ((1 + Real.log (2 + |ξ|)) ^ k * (1 + |ξ|) ^ (-2 : ℝ)) := Finset.sum_le_sum hterm
    _ = B * ((1 + Real.log (2 + |ξ|)) ^ k * (1 + |ξ|) ^ (-2 : ℝ)) := by
        rw [← Finset.sum_mul]
    _ ≤ B * (E * (1 + |ξ|) ^ (1 / 2 : ℝ) * (1 + |ξ|) ^ (-2 : ℝ)) := by
        have hB : 0 ≤ B := Finset.sum_nonneg fun i _ ↦ by positivity
        gcongr
        exact hEb _ hξ0
    _ = B * E * (1 + ‖ξ‖) ^ (-(3 / 2 : ℝ)) := by
        rw [Real.norm_eq_abs, mul_assoc E, ← Real.rpow_add hpos]
        norm_num
        ring

/-- The inverse Fourier transform of a log-growth symbol times a function whose derivatives are
`O((1 + |ξ|) ^ (-2))` decays faster than every power. -/
theorem exists_one_add_pow_mul_norm_fourierInv_mul_le {m ψ : ℝ → ℂ}
    (hm : ContDiff ℝ ∞ m) (hψ : ContDiff ℝ ∞ ψ)
    (hmb : ∀ j : ℕ, ∃ C : ℝ, ∀ ξ, ‖iteratedDeriv j m ξ‖ ≤ C * (1 + Real.log (2 + |ξ|)) ^ j)
    (hψb : ∀ j : ℕ, ∃ D : ℝ, ∀ ξ, ‖iteratedDeriv j ψ ξ‖ ≤ D * (1 + |ξ|) ^ (-2 : ℝ)) (n : ℕ) :
    ∃ C : ℝ, ∀ t : ℝ, (1 + |t| ^ n) * ‖𝓕⁻ (fun ξ ↦ m ξ * ψ ξ) t‖ ≤ C := by
  let f : ℝ → ℂ := fun ξ ↦ m ξ * ψ ξ
  have hf : ContDiff ℝ ∞ f := hm.mul hψ
  have hint (k : ℕ) : Integrable (iteratedDeriv k f) := by
    obtain ⟨B, hB⟩ := exists_norm_iteratedDeriv_mul_le_of_logSymbol hm hψ hmb hψb k
    refine Integrable.mono' ((integrable_one_add_norm (μ := (volume : Measure ℝ))
      (r := 3 / 2) (by norm_num)).const_mul B) ?_ (ae_of_all _ hB)
    exact (hf.continuous_iteratedDeriv k (by exact_mod_cast le_top)).aestronglyMeasurable
  refine ⟨(∫ v, ‖f v‖) + ((2 * π) ^ n)⁻¹ * ∫ v, ‖iteratedDeriv n f v‖, fun t ↦ ?_⟩
  rw [fourierInv_eq_fourier_neg]
  have hn : ContDiff ℝ n f := hf.of_le (by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤))
  have h := Real.one_add_pow_mul_norm_fourier_le (n := n) hn (fun k _ ↦ hint k) (-t)
  rwa [abs_neg] at h

end RiemannMasullo
