module

public import RiemannMasullo.Ch11_TraceSpectral.Sec2

/-! # Norm products under reciprocal rescaling of the strip basis -/

@[expose] public noncomputable section

open Filter Function MeasureTheory NumberField Set
open scoped NNReal NumberField.AdeleRing Topology

namespace RiemannMasullo.Isolated

set_option quotPrecheck false

attribute [local instance] instIdeleClassMeasurableSpaceSec1 instIdeleClassBorelSpaceSec1
  instIdeleClassT2Sec1 instIdeleClassLocallyCompactSec1 instIdeleClassSecondCountableSec1
  instIdeleClassHaarMeasureSec1

variable {F : Type*} [Field F] [NumberField F]

local notation "C𝔽" => IdeleClassGroup (𝓞 F) F
local notation "C₁" => (ideleClassNorm F).ker
local notation "hStrip(" hα ")" => (neg_nonpos.mpr hα |>.trans hα)
local notation "stripJet(" χ ", " j ")" =>
  spectralZeroJet (χ (j).val.1) (j).val.2.1 (j).val.2.2.1 (j).val.2.2.2
local notation "jetLp(" χ ", " hα ", " hs ", " j ")" =>
  (spectralStripJet_memLp χ hα hs j).toLp (stripJet(χ, j))
local notation "Q(" a ", " hα ", " hs ")" => spectralSobolevQuotient F a hStrip(hα) hs
local notation "D(" a ", " hα ", " hs ")" =>
  spectralSobolevDualEmbedding F a hStrip(hα) hs

/-- Paper: Corollary 11.2.2.3, p. 595. Take a spectral Markushevich basis whose functionals
are the strip jets. Dividing each functional by the norm of its jet, and multiplying its vector
by that norm, gives a spectral Markushevich basis again. Its functionals are the jets divided
by their norms, they have norm one, and for every index the product of the norms of the vector
and of the functional is the same as before.
Deviation: The norm-product identity is an additional consequence. -/
theorem spectralStripMarkushevichBasis_unitNormalized_of_basis
    (χ : PontryaginDual C₁ → PontryaginDual C𝔽)
    {a α s : ℝ} (hα : 0 ≤ α) (hs : 0 ≤ s)
    (x : SpectralStripJetIndex χ a α s → Q(a, hα, hs))
    (Λ : SpectralStripJetIndex χ a α s → StrongDual ℂ Q(a, hα, hs))
    (_hB : IsSpectralMarkushevichBasis x Λ)
    (_hD : ∀ j, D(a, hα, hs) (Λ j) = jetLp(χ, hα, hs, j)) :
    IsSpectralMarkushevichBasis (fun j ↦ ((‖jetLp(χ, hα, hs, j)‖ : ℝ) : ℂ) • x j)
        (fun j ↦ ((‖jetLp(χ, hα, hs, j)‖ : ℝ) : ℂ)⁻¹ • Λ j) ∧
      (∀ j, D(a, hα, hs) (((‖jetLp(χ, hα, hs, j)‖ : ℝ) : ℂ)⁻¹ • Λ j) =
        ((‖jetLp(χ, hα, hs, j)‖ : ℝ) : ℂ)⁻¹ • jetLp(χ, hα, hs, j)) ∧
      (∀ j, ‖D(a, hα, hs) (((‖jetLp(χ, hα, hs, j)‖ : ℝ) : ℂ)⁻¹ • Λ j)‖ = 1) ∧
      (∀ j, ‖((‖jetLp(χ, hα, hs, j)‖ : ℝ) : ℂ) • x j‖ *
          ‖D(a, hα, hs) (((‖jetLp(χ, hα, hs, j)‖ : ℝ) : ℂ)⁻¹ • Λ j)‖ =
        ‖x j‖ * ‖D(a, hα, hs) (Λ j)‖) := by
  have hj (j : SpectralStripJetIndex χ a α s) : ‖jetLp(χ, hα, hs, j)‖ = ‖Λ j‖ := by
    rw [← _hD j]
    exact (spectralSobolevDualEmbedding_isometry_range (F := F) a hStrip(hα) hs).1.norm_map_of_map_zero
      (map_zero _) _
  have hDj (j : SpectralStripJetIndex χ a α s) :
      D(a, hα, hs) (((‖jetLp(χ, hα, hs, j)‖ : ℝ) : ℂ)⁻¹ • Λ j) =
        ((‖jetLp(χ, hα, hs, j)‖ : ℝ) : ℂ)⁻¹ • jetLp(χ, hα, hs, j) := by
    rw [map_smul, _hD j]
  have hnorm (j : SpectralStripJetIndex χ a α s) :
      ‖D(a, hα, hs) (((‖jetLp(χ, hα, hs, j)‖ : ℝ) : ℂ)⁻¹ • Λ j)‖ = 1 := by
    rw [(spectralSobolevDualEmbedding_isometry_range (F := F) a hStrip(hα) hs).1.norm_map_of_map_zero
      (map_zero _) _, hj j]
    exact _hB.unit_dual_norm.2 j
  refine ⟨?_, hDj, hnorm, fun j ↦ ?_⟩
  · simpa only [hj] using _hB.unit_dual_norm.1
  · rw [hnorm j, mul_one, norm_smul, Complex.norm_real, norm_norm, _hD j, mul_comm]

/-- Paper: Corollary 11.2.2.3, p. 595. The strip jets, each divided by its norm, are the
functionals of a spectral Markushevich basis of the strip quotient, and all of them have norm
one in the reciprocal strip space. No bound on the multiplicities of the zeros is used. -/
theorem spectralStripMarkushevichBasis_unitNormalized
    (χ : PontryaginDual C₁ → PontryaginDual C𝔽) {τ : ℝ≥0ˣ →ₜ* C𝔽}
    (hχ : IsSpectralBasepointChoice τ χ)
    {a α s : ℝ} (hα : 0 < α) (hs : 0 ≤ s) :
    ∃ (x : SpectralStripJetIndex χ a α s → Q(a, hα.le, hs))
      (Λ : SpectralStripJetIndex χ a α s → StrongDual ℂ Q(a, hα.le, hs)),
      IsSpectralMarkushevichBasis x Λ ∧
      (∀ j, D(a, hα.le, hs) (Λ j) =
        ((‖jetLp(χ, hα.le, hs, j)‖ : ℝ) : ℂ)⁻¹ • jetLp(χ, hα.le, hs, j)) ∧
      (∀ j, ‖D(a, hα.le, hs) (Λ j)‖ = 1) := by
  obtain ⟨x, Λ, hB, hD⟩ := (spectralStripMarkushevichBasis_prev (a := a) χ hχ hα.le hs).2
  obtain ⟨hB', hDj, hnorm, -⟩ :=
    spectralStripMarkushevichBasis_unitNormalized_of_basis χ hα.le hs x Λ hB hD
  exact ⟨_, _, hB', hDj, hnorm⟩

end RiemannMasullo.Isolated
