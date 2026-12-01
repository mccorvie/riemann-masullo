module

public import RiemannMasullo.Ch12_TraceGeometric.Sec4_ReflectedPhaseDecay
public import RiemannMasullo.Ch12_TraceGeometric.Sec4_CriticalLineFourierPhase
public import Mathlib.Analysis.Fourier.Convolution
import RiemannMasullo.ForMathlib.Analysis.Distribution.FourierMultiplierConvolution

/-!
# The Dixmier–Malliavin split of a reflected convolution kernel

Input L4 to the cofinal projection comparison of Theorem 12.4.1.1 at positive Sobolev order
(#7354).

The quotient test action followed by the radial cutoff acts on the reflected coordinates by
convolution with a Schwartz kernel `q` whose Fourier transform is the Tate phase times that of a
compactly supported Schwartz kernel `k` (`exists_sLocalFullPW_upperCutoff_factor_orderZero`). By
Dixmier–Malliavin, `k = u₁ ⋆ v₁ + u₂ ⋆ k` with compactly supported smooth factors, and the phase
multiplier `M` commutes with convolution, so `q = M k = H₁ ⋆ v₁ + H₂ ⋆ k` with `H_i = M u_i`.

* `eq_fourierMultiplier_criticalPhase_of_fourier`. A Schwartz `q` with
  `𝓕 q = ρ_S(χ |·|^(1/2 - 2π i ξ)) 𝓕 k` is the phase multiplier of `k`.
* `exists_criticalPhase_dixmierMalliavin_split` (L4). The split of `M k`.
* `exists_criticalPhase_dixmierMalliavin_split_of_fourier`. The same for a kernel `q` given by its
  Fourier transform, in the form produced by `exists_sLocalFullPW_upperCutoff_factor_orderZero`.
-/

public noncomputable section

open MeasureTheory FourierTransform
open scoped Convolution SchwartzMap

namespace RiemannMasullo

variable {F : Type*} [Field F] [NumberField F]
variable {S : Finset (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F))}

set_option quotPrecheck false

local notation "Jₛ" => SIdeleQuotient F S
local notation "cmul" => ContinuousLinearMap.mul ℂ ℂ
local notation "circleToComplex" => (⟨Circle.coeHom, continuous_subtype_val⟩ : Circle →ₜ* ℂ)
local notation "chartₛ(" χ ")" =>
  quasiCharacterNormTwist (G := Jₛ) (sIdeleQuotientNorm F S)
    (isProperMap_sIdeleQuotientNorm F S).continuous ((circleToComplex).comp χ)
local notation "phase(" χ ")" => fun ξ : ℝ ↦
  sLocalRhoFactor (chartₛ(χ) ((1 / 2 : ℂ) - ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I))
local notation "M(" χ ")" => SchwartzMap.fourierMultiplierCLM ℂ (phase(χ))

/-- Paper: Theorem 12.4.1.1, pp. 515–519. The reflected coordinates of the local trace.
A Schwartz kernel `q` whose Fourier transform is the critical Tate phase
`ρ_S(χ |·|^(1/2 - 2π i ξ))` times the Fourier transform of a Schwartz kernel `k` is the Fourier
multiplier of the phase applied to `k`. -/
theorem eq_fourierMultiplier_criticalPhase_of_fourier (χ : PontryaginDual Jₛ)
    {q k : 𝓢(ℝ, ℂ)}
    (hq : ∀ ξ, 𝓕 (q : ℝ → ℂ) ξ =
      sLocalRhoFactor (chartₛ(χ) (sLocalRadialThetaCriticalParameter ξ)) * 𝓕 (k : ℝ → ℂ) ξ) :
    q = M(χ) k :=
  eq_fourierMultiplierCLM_of_fourier (hasTemperateGrowth_criticalPhase χ) hq

/-- Paper: Theorem 12.4.1.1, pp. 515–519. The reflected coordinates of the local trace.
Lemma L4 of the cofinal projection comparison (#7354). For a compactly supported Schwartz kernel
`k` there are compactly supported Schwartz functions `u₁, v₁, u₂` with
`k = u₁ ⋆ v₁ + u₂ ⋆ k` (Dixmier–Malliavin), and with `H_i` the Fourier multiplier of the critical
Tate phase applied to `u_i`, the multiplier of `k` is `H₁ ⋆ v₁ + H₂ ⋆ k`. Convolution is
Mathlib's, `(f ⋆ g) x = ∫ f t g (x - t) dt`. -/
theorem exists_criticalPhase_dixmierMalliavin_split (χ : PontryaginDual Jₛ) (k : 𝓢(ℝ, ℂ))
    (hk : HasCompactSupport k) :
    ∃ u₁ v₁ u₂ H₁ H₂ : 𝓢(ℝ, ℂ),
      HasCompactSupport u₁ ∧ HasCompactSupport v₁ ∧ HasCompactSupport u₂ ∧
      H₁ = M(χ) u₁ ∧ H₂ = M(χ) u₂ ∧
      (k : ℝ → ℂ) = (u₁ : ℝ → ℂ) ⋆[cmul] (v₁ : ℝ → ℂ) + (u₂ : ℝ → ℂ) ⋆[cmul] (k : ℝ → ℂ) ∧
      (M(χ) k : ℝ → ℂ) =
        (H₁ : ℝ → ℂ) ⋆[cmul] (v₁ : ℝ → ℂ) + (H₂ : ℝ → ℂ) ⋆[cmul] (k : ℝ → ℂ) := by
  obtain ⟨u₁, v₁, u₂, hu₁, hv₁, hu₂, hsplit, hM⟩ :=
    exists_fourierMultiplier_dixmierMalliavin_split (hasTemperateGrowth_criticalPhase χ) k hk
  exact ⟨u₁, v₁, u₂, _, _, hu₁, hv₁, hu₂, rfl, rfl, hsplit, hM⟩

/-- Paper: Theorem 12.4.1.1, pp. 515–519. The reflected coordinates of the local trace.
Lemma L4 for a kernel given by its Fourier transform: if `k` is a compactly supported Schwartz
kernel and `𝓕 q = ρ_S(χ |·|^(1/2 - 2π i ξ)) 𝓕 k` (the form of
`exists_sLocalFullPW_upperCutoff_factor_orderZero`), then `q = H₁ ⋆ v₁ + H₂ ⋆ k` with
compactly supported Schwartz `u₁, v₁, u₂`, `k = u₁ ⋆ v₁ + u₂ ⋆ k` and `H_i` the phase multiplier
of `u_i`. -/
theorem exists_criticalPhase_dixmierMalliavin_split_of_fourier (χ : PontryaginDual Jₛ)
    (k q : 𝓢(ℝ, ℂ)) (hk : HasCompactSupport k)
    (hq : ∀ ξ, 𝓕 (q : ℝ → ℂ) ξ =
      sLocalRhoFactor (chartₛ(χ) (sLocalRadialThetaCriticalParameter ξ)) * 𝓕 (k : ℝ → ℂ) ξ) :
    ∃ u₁ v₁ u₂ H₁ H₂ : 𝓢(ℝ, ℂ),
      HasCompactSupport u₁ ∧ HasCompactSupport v₁ ∧ HasCompactSupport u₂ ∧
      H₁ = M(χ) u₁ ∧ H₂ = M(χ) u₂ ∧
      (k : ℝ → ℂ) = (u₁ : ℝ → ℂ) ⋆[cmul] (v₁ : ℝ → ℂ) + (u₂ : ℝ → ℂ) ⋆[cmul] (k : ℝ → ℂ) ∧
      (q : ℝ → ℂ) =
        (H₁ : ℝ → ℂ) ⋆[cmul] (v₁ : ℝ → ℂ) + (H₂ : ℝ → ℂ) ⋆[cmul] (k : ℝ → ℂ) := by
  rw [eq_fourierMultiplier_criticalPhase_of_fourier χ hq]
  exact exists_criticalPhase_dixmierMalliavin_split χ k hk

end RiemannMasullo
