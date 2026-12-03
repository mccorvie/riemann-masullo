module

public import RiemannMasullo.ForMathlib.Analysis.Fourier.L2Convolution
public import RiemannMasullo.ForMathlib.Analysis.Distribution.FourierMultiplierConvolution

/-!
# Finite sums of convolution factorizations on the line

* `schwartz_eq_sum_convolution`. An identity `k = Σᵢ uᵢ ⋆ vᵢ` of Schwartz functions on `ℝ`, with
  convolution of functions, is an identity in `𝓢(ℝ, ℂ)` with Mathlib's Schwartz convolution.
* `fourierMultiplierCLM_eq_sum_convolution`. A Fourier multiplier `M` of temperate growth carries
  `k = Σᵢ uᵢ ⋆ vᵢ` to `M k = Σᵢ (M uᵢ) ⋆ vᵢ`.
* `l2ConvolutionCLM_eq_sum_comp`. If a Schwartz kernel is `q = Σᵢ aᵢ ⋆ bᵢ`, the `L²(ℝ)`
  convolution operators satisfy `C_q = Σᵢ C_{aᵢ} C_{bᵢ}`. This is
  `l2ConvolutionCLM_eq_comp_add_comp` with any finite number of terms.
-/

public noncomputable section

open MeasureTheory Filter
open scoped Convolution SchwartzMap

namespace RiemannMasullo

local notation "cmul" => ContinuousLinearMap.mul ℂ ℂ
local notation "FlatL2" => Lp ℂ 2 (volume : Measure ℝ)

/-- A finite convolution identity `k = Σᵢ uᵢ ⋆ vᵢ` between Schwartz functions on the line, stated
for their functions, holds in `𝓢(ℝ, ℂ)` with Mathlib's Schwartz convolution. -/
theorem schwartz_eq_sum_convolution {ι : Type*} (s : Finset ι) {k : 𝓢(ℝ, ℂ)}
    {u v : ι → 𝓢(ℝ, ℂ)}
    (hk : (k : ℝ → ℂ) = ∑ i ∈ s, (u i : ℝ → ℂ) ⋆[cmul] (v i : ℝ → ℂ)) :
    k = ∑ i ∈ s, SchwartzMap.convolution cmul (u i) (v i) := by
  apply DFunLike.coe_injective
  rw [hk, FunLike.coe_sum]
  exact Finset.sum_congr rfl fun i _ ↦ funext fun x ↦
    (SchwartzMap.convolution_apply _ _ _ x).symm

/-- A Fourier multiplier `M` of temperate growth carries a finite convolution identity
`k = Σᵢ uᵢ ⋆ vᵢ` of Schwartz functions to `M k = Σᵢ (M uᵢ) ⋆ vᵢ`. -/
theorem fourierMultiplierCLM_eq_sum_convolution {g : ℝ → ℂ} (hg : g.HasTemperateGrowth)
    {ι : Type*} (s : Finset ι) {k : 𝓢(ℝ, ℂ)} {u v : ι → 𝓢(ℝ, ℂ)}
    (hk : (k : ℝ → ℂ) = ∑ i ∈ s, (u i : ℝ → ℂ) ⋆[cmul] (v i : ℝ → ℂ)) :
    (SchwartzMap.fourierMultiplierCLM ℂ g k : ℝ → ℂ) =
      ∑ i ∈ s, (SchwartzMap.fourierMultiplierCLM ℂ g (u i) : ℝ → ℂ) ⋆[cmul] (v i : ℝ → ℂ) := by
  rw [schwartz_eq_sum_convolution s hk, map_sum, FunLike.coe_sum]
  refine Finset.sum_congr rfl fun i _ ↦ funext fun x ↦ ?_
  rw [fourierMultiplierCLM_convolution_mul hg, SchwartzMap.convolution_apply]

/-- If a Schwartz kernel is a finite sum `q = Σᵢ aᵢ ⋆ bᵢ` with Schwartz `aᵢ, bᵢ`, the `L²`
convolution operators satisfy `C_q = Σᵢ C_{aᵢ} C_{bᵢ}`; this is
`l2ConvolutionCLM_eq_comp_add_comp` with any finite number of terms. Both sides are continuous
and agree on the dense subspace of Schwartz functions, where convolution is associative. -/
theorem l2ConvolutionCLM_eq_sum_comp {ι : Type*} (s : Finset ι) {q : 𝓢(ℝ, ℂ)}
    {a b : ι → 𝓢(ℝ, ℂ)}
    (hq : (q : ℝ → ℂ) = ∑ i ∈ s, (a i : ℝ → ℂ) ⋆[cmul] (b i : ℝ → ℂ))
    {Cq : FlatL2 →L[ℂ] FlatL2} {Ca Cb : ι → FlatL2 →L[ℂ] FlatL2}
    (hCq : ∀ v, (Cq v : ℝ → ℂ) =ᵐ[volume] fun x ↦ ∫ y, q (x - y) * v y)
    (hCa : ∀ i v, (Ca i v : ℝ → ℂ) =ᵐ[volume] fun x ↦ ∫ y, a i (x - y) * v y)
    (hCb : ∀ i v, (Cb i v : ℝ → ℂ) =ᵐ[volume] fun x ↦ ∫ y, b i (x - y) * v y) :
    Cq = ∑ i ∈ s, (Ca i).comp (Cb i) := by
  have hq' := schwartz_eq_sum_convolution s hq
  have hdense := SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℂ) (μ := volume)
    (p := 2) ENNReal.ofNat_ne_top
  apply DFunLike.coe_injective
  refine hdense.equalizer Cq.continuous (∑ i ∈ s, (Ca i).comp (Cb i)).continuous ?_
  funext f
  simp only [Function.comp_apply, SchwartzMap.toLpCLM_apply, FunLike.coe_sum,
    Finset.sum_apply, ContinuousLinearMap.comp_apply]
  rw [l2Convolution_toLp_schwartz hCq, hq', map_sum, FunLike.coe_sum,
    Finset.sum_apply]
  refine (map_sum (SchwartzMap.toLpCLM ℂ ℂ 2 volume) _ s).trans
    (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [SchwartzMap.toLpCLM_apply, l2Convolution_toLp_schwartz (hCb i),
    l2Convolution_toLp_schwartz (hCa i), schwartz_convolution_assoc]

end RiemannMasullo
