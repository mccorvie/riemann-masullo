module

public import Mathlib.Analysis.Distribution.FourierMultiplier
public import Mathlib.Analysis.Fourier.FourierTransformDeriv
import RiemannMasullo.ForMathlib.Analysis.Distribution.FourierMultiplierConvolution
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# Decay of Fourier multipliers with explicit constants

Let `g` be a symbol on the line of temperate growth whose derivatives of order at most `K` are
bounded by `A (1 + |ξ|) ^ e`. Then the Fourier multiplier `M = SchwartzMap.fourierMultiplierCLM ℂ g`
satisfies `|M u (t)| ≤ C A q(u) (1 + |t|) ^ (-K)` for every Schwartz function `u`, where `C` and the
Schwartz seminorm `q(u)` of `𝓕 u` depend only on `K` and `e`
(`norm_fourierMultiplierCLM_apply_le`). The constant is linear in `A`, which is what a bound
uniform over a family of symbols needs.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped FourierTransform ContDiff SchwartzMap

namespace RiemannMasullo

/-- `(1 + |t|) ^ K ≤ 2 ^ K (1 + |t| ^ K)`. -/
private theorem one_add_abs_pow_le (K : ℕ) (t : ℝ) :
    (1 + |t|) ^ K ≤ 2 ^ K * (1 + |t| ^ K) := by
  calc (1 + |t|) ^ K ≤ 2 ^ (K - 1) * (1 ^ K + |t| ^ K) :=
        add_pow_le zero_le_one (abs_nonneg t) K
    _ ≤ 2 ^ K * (1 + |t| ^ K) := by
        rw [one_pow]
        gcongr
        · norm_num
        · exact Nat.sub_le K 1

/-- Decay of a Fourier multiplier with an explicit constant. For `K : ℕ` and `e : ℝ` there are
`C ≥ 0` and `k : ℕ` such that for every symbol `g` of temperate growth with
`‖g^(j)(ξ)‖ ≤ A (1 + |ξ|) ^ e` for `j ≤ K`, and every Schwartz function `u`,
`‖M_g u (t)‖ ≤ C A q(u) (1 + |t|) ^ (-K)`, where `q(u)` is the supremum of the Schwartz seminorms
of order at most `(k, K)` of `𝓕 u`. -/
theorem norm_fourierMultiplierCLM_apply_le (K : ℕ) (e : ℝ) :
    ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧ ∀ (g : ℝ → ℂ), g.HasTemperateGrowth → ∀ A : ℝ,
      (∀ j ≤ K, ∀ ξ, ‖iteratedDeriv j g ξ‖ ≤ A * (1 + |ξ|) ^ e) →
      ∀ (u : 𝓢(ℝ, ℂ)) (t : ℝ),
        ‖SchwartzMap.fourierMultiplierCLM ℂ g u t‖ ≤
          C * A * (Finset.Iic (k, K)).sup (fun m ↦ SchwartzMap.seminorm ℂ m.1 m.2) (𝓕 u) *
            (1 + |t|) ^ (-(K : ℝ)) := by
  set k : ℕ := ⌈e⌉₊ + 2 with hk
  set I : ℝ := ∫ ξ : ℝ, (1 + ‖ξ‖) ^ (-(2 : ℝ)) with hI
  have hwint : Integrable (fun ξ : ℝ ↦ (1 + ‖ξ‖) ^ (-(2 : ℝ))) :=
    integrable_one_add_norm (by norm_num)
  have hI0 : 0 ≤ I := integral_nonneg fun ξ ↦ by positivity
  refine ⟨2 ^ (K + 1) * 2 ^ K * 2 ^ k * I, k, by positivity, fun g hg A hgb u t ↦ ?_⟩
  have hA : 0 ≤ A := by
    have h := hgb 0 (Nat.zero_le K) 0
    simp only [abs_zero, add_zero, Real.one_rpow, mul_one] at h
    exact (norm_nonneg _).trans h
  set q : ℝ := (Finset.Iic (k, K)).sup (fun m ↦ SchwartzMap.seminorm ℂ m.1 m.2) (𝓕 u) with hq
  have hq0 : 0 ≤ q := apply_nonneg _ _
  set G : ℝ → ℂ := fun ξ ↦ g ξ * (𝓕 u : 𝓢(ℝ, ℂ)) ξ with hG
  have hgs : ContDiff ℝ ∞ g := hg.1
  have hfs : ContDiff ℝ ∞ (𝓕 u : 𝓢(ℝ, ℂ)) := (𝓕 u).smooth ⊤
  have hGs : ContDiff ℝ ∞ G := hgs.mul hfs
  -- Pointwise bounds on the derivatives of `𝓕 u` and of `G`.
  have hfb (l : ℕ) (hl : l ≤ K) (ξ : ℝ) :
      ‖iteratedDeriv l (𝓕 u : 𝓢(ℝ, ℂ)) ξ‖ ≤ 2 ^ k * q * ((1 + |ξ|) ^ k)⁻¹ := by
    have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (k, K)) le_rfl hl
      (𝓕 u) ξ
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs] at h
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
    exact h
  have hpow (ξ : ℝ) : (1 + |ξ|) ^ e * ((1 + |ξ|) ^ k)⁻¹ ≤ (1 + ‖ξ‖) ^ (-(2 : ℝ)) := by
    have h1 : 1 ≤ 1 + |ξ| := le_add_of_nonneg_right (abs_nonneg ξ)
    have h0 : 0 < 1 + |ξ| := by linarith
    rw [Real.norm_eq_abs, ← Real.rpow_natCast, ← Real.rpow_neg h0.le, ← Real.rpow_add h0]
    refine Real.rpow_le_rpow_of_exponent_le h1 ?_
    have := Nat.le_ceil e
    rw [hk]
    push_cast
    linarith
  have hGb (l : ℕ) (hl : l ≤ K) (ξ : ℝ) :
      ‖iteratedDeriv l G ξ‖ ≤ 2 ^ K * A * 2 ^ k * q * (1 + ‖ξ‖) ^ (-(2 : ℝ)) := by
    rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    refine (norm_iteratedFDeriv_mul_le hgs hfs ξ (by exact_mod_cast le_top)).trans ?_
    calc ∑ i ∈ Finset.range (l + 1), (l.choose i : ℝ) * ‖iteratedFDeriv ℝ i g ξ‖ *
          ‖iteratedFDeriv ℝ (l - i) (𝓕 u : 𝓢(ℝ, ℂ)) ξ‖
        ≤ ∑ i ∈ Finset.range (l + 1), (l.choose i : ℝ) *
          (A * 2 ^ k * q * (1 + ‖ξ‖) ^ (-(2 : ℝ))) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hil : i ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,
            norm_iteratedFDeriv_eq_norm_iteratedDeriv, mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          calc ‖iteratedDeriv i g ξ‖ * ‖iteratedDeriv (l - i) (𝓕 u : 𝓢(ℝ, ℂ)) ξ‖
              ≤ (A * (1 + |ξ|) ^ e) * (2 ^ k * q * ((1 + |ξ|) ^ k)⁻¹) :=
                mul_le_mul (hgb i (hil.trans hl) ξ) (hfb (l - i) ((Nat.sub_le l i).trans hl) ξ)
                  (norm_nonneg _) (by positivity)
            _ = A * 2 ^ k * q * ((1 + |ξ|) ^ e * ((1 + |ξ|) ^ k)⁻¹) := by ring
            _ ≤ A * 2 ^ k * q * (1 + ‖ξ‖) ^ (-(2 : ℝ)) :=
                mul_le_mul_of_nonneg_left (hpow ξ) (by positivity)
      _ = 2 ^ l * (A * 2 ^ k * q * (1 + ‖ξ‖) ^ (-(2 : ℝ))) := by
          rw [← Finset.sum_mul]
          congr 1
          exact_mod_cast Nat.sum_range_choose l
      _ ≤ 2 ^ K * A * 2 ^ k * q * (1 + ‖ξ‖) ^ (-(2 : ℝ)) := by
          rw [← mul_assoc, ← mul_assoc, ← mul_assoc]
          gcongr
          · norm_num
  set B : ℝ := 2 ^ K * A * 2 ^ k * q with hB
  have hB0 : 0 ≤ B := by positivity
  have hint (l : ℕ) (hl : l ≤ K) : Integrable (iteratedDeriv l G) :=
    (hwint.const_mul B).mono'
      ((hGs.continuous_iteratedDeriv l (by exact_mod_cast le_top)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ξ ↦ hGb l hl ξ)
  have hIl (l : ℕ) (hl : l ≤ K) : ∫ ξ, ‖iteratedDeriv l G ξ‖ ≤ B * I := by
    rw [hI, ← integral_const_mul]
    exact integral_mono (hint l hl).norm (hwint.const_mul B) fun ξ ↦ hGb l hl ξ
  have hfour := Real.one_add_pow_mul_norm_fourier_le (n := K)
    (hGs.of_le (by exact_mod_cast le_top)) hint (-t)
  have hMu : SchwartzMap.fourierMultiplierCLM ℂ g u t = 𝓕 G (-t) := by
    have h1 : (SchwartzMap.fourierMultiplierCLM ℂ g u : ℝ → ℂ) =
        𝓕⁻ ((𝓕 (SchwartzMap.fourierMultiplierCLM ℂ g u) : 𝓢(ℝ, ℂ)) : ℝ → ℂ) := by
      rw [← SchwartzMap.fourierInv_coe, FourierTransform.fourierInv_fourier_eq]
    have h2 : ((𝓕 (SchwartzMap.fourierMultiplierCLM ℂ g u) : 𝓢(ℝ, ℂ)) : ℝ → ℂ) = G :=
      funext fun ξ ↦ fourier_fourierMultiplierCLM_apply hg u ξ
    rw [h1, h2, Real.fourierInv_eq_fourier_neg]
  have h0 := iteratedDeriv_zero (𝕜 := ℝ) (f := G)
  have hI₀ : ∫ ξ, ‖G ξ‖ ≤ B * I := by
    have := hIl 0 (Nat.zero_le K)
    rwa [h0] at this
  have hpi : ((2 * Real.pi) ^ K)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith [Real.two_le_pi]))
  have hmain : (1 + |t| ^ K) * ‖SchwartzMap.fourierMultiplierCLM ℂ g u t‖ ≤ 2 * (B * I) := by
    rw [hMu]
    rw [abs_neg] at hfour
    refine hfour.trans ?_
    have hBI : 0 ≤ B * I := mul_nonneg hB0 hI0
    calc (∫ v, ‖G v‖) + ((2 * Real.pi) ^ K)⁻¹ * ∫ v, ‖iteratedDeriv K G v‖
        ≤ B * I + 1 * (B * I) :=
          add_le_add hI₀ (mul_le_mul hpi (hIl K le_rfl) (integral_nonneg fun _ ↦ norm_nonneg _)
            zero_le_one)
      _ = 2 * (B * I) := by ring
  have ht0 : 0 < 1 + |t| := by linarith [abs_nonneg t]
  have hneg : (1 + |t|) ^ (-(K : ℝ)) = ((1 + |t|) ^ K)⁻¹ := by
    rw [Real.rpow_neg ht0.le, Real.rpow_natCast]
  rw [hneg]
  have hK := one_add_abs_pow_le K t
  have hpos : 0 < (1 + |t|) ^ K := by positivity
  rw [← div_eq_mul_inv, le_div_iff₀ hpos]
  calc ‖SchwartzMap.fourierMultiplierCLM ℂ g u t‖ * (1 + |t|) ^ K
      ≤ ‖SchwartzMap.fourierMultiplierCLM ℂ g u t‖ * (2 ^ K * (1 + |t| ^ K)) :=
        mul_le_mul_of_nonneg_left hK (norm_nonneg _)
    _ = 2 ^ K * ((1 + |t| ^ K) * ‖SchwartzMap.fourierMultiplierCLM ℂ g u t‖) := by ring
    _ ≤ 2 ^ K * (2 * (B * I)) := mul_le_mul_of_nonneg_left hmain (by positivity)
    _ = 2 ^ (K + 1) * 2 ^ K * 2 ^ k * I * A * q := by
        rw [hB, pow_succ]
        ring

end RiemannMasullo
