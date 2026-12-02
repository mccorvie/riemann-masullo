module

public import Mathlib.Analysis.Distribution.FourierMultiplier
public import Mathlib.Analysis.Fourier.Convolution
import RiemannMasullo.ForMathlib.Analysis.Distribution.DixmierMalliavin

/-!
# Fourier multipliers and Schwartz convolution

For a symbol `g` of temperate growth, Mathlib's Fourier multiplier
`SchwartzMap.fourierMultiplierCLM ℂ g` acts on Schwartz functions by `f ↦ 𝓕⁻ (g · 𝓕 f)`.

* `fourier_fourierMultiplierCLM_apply`. `𝓕 (M f) ξ = g ξ · 𝓕 f ξ`.
* `eq_fourierMultiplierCLM_of_fourier`. A Schwartz function whose Fourier transform is `g · 𝓕 k`
  is `M k`.
* `fourierMultiplierCLM_convolution_mul`. `M (u ⋆ v) = (M u) ⋆ v` for Schwartz `u, v`, with
  Mathlib's Schwartz convolution `SchwartzMap.convolution`.
* `exists_fourierMultiplier_dixmierMalliavin_split`. The Dixmier–Malliavin factorization
  `k = u₁ ⋆ v₁ + u₂ ⋆ k` of a compactly supported Schwartz function
  (`dixmierMalliavin_real_two_terms`), with compactly supported Schwartz factors, carries over to
  `M k = (M u₁) ⋆ v₁ + (M u₂) ⋆ k`.
-/

public noncomputable section

open MeasureTheory FourierTransform
open scoped Convolution SchwartzMap ContDiff

namespace RiemannMasullo

local notation "cmul" => ContinuousLinearMap.mul ℂ ℂ

section General

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The Fourier transform of a Fourier multiplier is the symbol times the Fourier transform. -/
theorem fourier_fourierMultiplierCLM_apply {g : E → ℂ} (hg : g.HasTemperateGrowth)
    (f : 𝓢(E, ℂ)) (ξ : E) :
    𝓕 (SchwartzMap.fourierMultiplierCLM ℂ g f) ξ = g ξ * 𝓕 f ξ := by
  rw [SchwartzMap.fourierMultiplierCLM_apply, fourier_fourierInv_eq,
    SchwartzMap.smulLeftCLM_apply_apply hg, smul_eq_mul]

/-- A Schwartz function whose Fourier transform is `g · 𝓕 k` is the Fourier multiplier of `k`. -/
theorem eq_fourierMultiplierCLM_of_fourier {g : E → ℂ} (hg : g.HasTemperateGrowth)
    {q k : 𝓢(E, ℂ)} (hq : ∀ ξ, 𝓕 (q : E → ℂ) ξ = g ξ * 𝓕 (k : E → ℂ) ξ) :
    q = SchwartzMap.fourierMultiplierCLM ℂ g k := by
  have h : 𝓕 q = 𝓕 (SchwartzMap.fourierMultiplierCLM ℂ g k) := by
    ext ξ
    rw [fourier_fourierMultiplierCLM_apply hg, SchwartzMap.fourier_coe, hq,
      SchwartzMap.fourier_coe]
  calc q = 𝓕⁻ (𝓕 q : 𝓢(E, ℂ)) := (fourierInv_fourier_eq q).symm
    _ = 𝓕⁻ (𝓕 (SchwartzMap.fourierMultiplierCLM ℂ g k) : 𝓢(E, ℂ)) := by rw [h]
    _ = SchwartzMap.fourierMultiplierCLM ℂ g k := fourierInv_fourier_eq _

/-- A Fourier multiplier commutes with Schwartz convolution: `M (u ⋆ v) = (M u) ⋆ v`. -/
theorem fourierMultiplierCLM_convolution_mul {g : E → ℂ} (hg : g.HasTemperateGrowth)
    (u v : 𝓢(E, ℂ)) :
    SchwartzMap.fourierMultiplierCLM ℂ g (SchwartzMap.convolution cmul u v) =
      SchwartzMap.convolution cmul (SchwartzMap.fourierMultiplierCLM ℂ g u) v := by
  refine (eq_fourierMultiplierCLM_of_fourier hg fun ξ ↦ ?_).symm
  rw [← SchwartzMap.fourier_coe, ← SchwartzMap.fourier_coe, SchwartzMap.fourier_convolution,
    SchwartzMap.fourier_convolution, SchwartzMap.pairing_apply_apply,
    SchwartzMap.pairing_apply_apply, fourier_fourierMultiplierCLM_apply hg,
    ContinuousLinearMap.mul_apply', ContinuousLinearMap.mul_apply', mul_assoc]

end General

private theorem convolution_mul_real_eq (f g : ℝ → ℂ) :
    f ⋆[ContinuousLinearMap.mul ℝ ℂ] g = f ⋆[cmul] g := by
  funext x
  simp only [convolution_def, ContinuousLinearMap.mul_apply']

/-- The Dixmier–Malliavin factorization of a compactly supported Schwartz function `k`, with
compactly supported Schwartz factors, `k = u₁ ⋆ v₁ + u₂ ⋆ k`, is carried by a Fourier multiplier
`M` of temperate growth to `M k = (M u₁) ⋆ v₁ + (M u₂) ⋆ k`. -/
theorem exists_fourierMultiplier_dixmierMalliavin_split {g : ℝ → ℂ}
    (hg : g.HasTemperateGrowth) (k : 𝓢(ℝ, ℂ)) (hk : HasCompactSupport k) :
    ∃ u₁ v₁ u₂ : 𝓢(ℝ, ℂ), HasCompactSupport u₁ ∧ HasCompactSupport v₁ ∧ HasCompactSupport u₂ ∧
      (k : ℝ → ℂ) = (u₁ : ℝ → ℂ) ⋆[cmul] (v₁ : ℝ → ℂ) + (u₂ : ℝ → ℂ) ⋆[cmul] (k : ℝ → ℂ) ∧
      (SchwartzMap.fourierMultiplierCLM ℂ g k : ℝ → ℂ) =
        (SchwartzMap.fourierMultiplierCLM ℂ g u₁ : ℝ → ℂ) ⋆[cmul] (v₁ : ℝ → ℂ) +
          (SchwartzMap.fourierMultiplierCLM ℂ g u₂ : ℝ → ℂ) ⋆[cmul] (k : ℝ → ℂ) := by
  obtain ⟨u₁, v₁, u₂, hu₁, hcu₁, hv₁, hcv₁, hu₂, hcu₂, hsplit⟩ :=
    dixmierMalliavin_real_two_terms k (k.smooth ⊤) hk
  rw [convolution_mul_real_eq, convolution_mul_real_eq] at hsplit
  let U₁ : 𝓢(ℝ, ℂ) := hcu₁.toSchwartzMap hu₁
  let V₁ : 𝓢(ℝ, ℂ) := hcv₁.toSchwartzMap hv₁
  let U₂ : 𝓢(ℝ, ℂ) := hcu₂.toSchwartzMap hu₂
  have hk' : k = SchwartzMap.convolution cmul U₁ V₁ + SchwartzMap.convolution cmul U₂ k := by
    ext x
    rw [add_apply, SchwartzMap.convolution_apply, SchwartzMap.convolution_apply]
    exact congrFun hsplit x
  refine ⟨U₁, V₁, U₂, hcu₁, hcv₁, hcu₂, hsplit, ?_⟩
  have hM := congrArg (SchwartzMap.fourierMultiplierCLM ℂ g) hk'
  rw [map_add, fourierMultiplierCLM_convolution_mul hg, fourierMultiplierCLM_convolution_mul hg]
    at hM
  funext x
  rw [hM, add_apply, SchwartzMap.convolution_apply, SchwartzMap.convolution_apply,
    Pi.add_apply]

end RiemannMasullo
