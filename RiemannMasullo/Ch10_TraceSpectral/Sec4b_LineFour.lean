module

public import RiemannMasullo.Ch10_TraceSpectral.Sec4b_LineTwo
import RiemannMasullo.Ch10_TraceSpectral.Sec1
import RiemannMasullo.Ch11_ShellStructure.Sec2a
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! # A spacing bound at width zero and Sobolev order four

At width zero and order four the Sobolev space is `L²(μ𝔽 · (1 + L²)²)`, with `L` the logarithm
of the idele class norm, and a simple zero keeps one jet. This file proves
`lineFour_spacing_core`: let `z` and `z'` be simple zeros of one angular type `ω`, with ordinates
`γ < γ' = γ + h`, and let every other zero of that type be at distance at least `D` from `γ`. If
the row of `z` in the geometric kernel of `Isolated.spectralStripGeometricKernel_blocks_bddAbove`
is bounded by `B`, then the derivative at `γ` of the Mellin transform `M` of the test on the line
is at most `C h^{1/3}`, where `C` depends on `B`, `D` and the test only. `Sec4b_Isolated` derives
from it that the open statement at `α = 0`, `s = 4` implies this bound. This file does not import
`Sec4b_Isolated`.

The proof has four parts.
- Let `u = S_a x_z` be the lift and `F(ξ) = ∫ u χ_ω e^{iξL}` its Mellin transform on the line.
  Then `F(γ) = 1` and `F(γ') = 0`, by biorthogonality and the jet pairing. The transform of
  `A(φ) u - M(γ) u` is `(M(ξ) - M(γ)) F(ξ)`, by Fubini (`lineFour_conv`). A pairing with a
  character is an inner product with a Riesz vector (`lineFour_riesz`), so the row bound gives
  `|(M(ξ) - M(γ)) F(ξ)| ≤ B` for every `ξ` (`lineFour_output_le`, `lineFour_jet_norm_ge`).
- The lift has minimum norm among all lifts. The lift `conj χ_ω · (U ∘ L)`, where the angular
  transform of `U` is `(1 - (ξ - γ) / h) β(ξ - γ) / c` for a fixed smooth bump `β`, has norm at
  most `K / h` (`lineFour_lift_le`). Its coordinates are those of `x_z`: the transform vanishes,
  with its derivative, at every other zero of the type, and the other types are orthogonal.
- Pairing `u` with the three-point profile `e^{i(γ-δ)τ} - (1 + δ/h) e^{iγτ} + (δ/h) e^{i(γ+h)τ}`,
  whose weighted energy is `O(δ³)` (`lineFour_threePoint_energy`), gives
  `|F(γ - δ) - (1 + δ/h)| ≤ K' δ^{3/2} / h` for `h ≤ δ ≤ 1` (`lineFour_three_point`).
- With `δ = h^{1/3}` and `h` small, `|F(γ - δ)| ≥ δ / (2h)`, so `|M(γ - δ) - M(γ)| ≤ 2 B h / δ`,
  and the Taylor bound from the Lipschitz constant of `M'` gives `|M'(γ)| ≤ C h^{1/3}`
  (`lineFour_scalar`). For larger `h` the bound holds because `M'` is bounded
  (`lineFour_mellin_bounds`).
-/

@[expose] public noncomputable section

open Filter MeasureTheory NumberField Set
open scoped NNReal Topology InnerProductSpace

namespace RiemannMasullo

set_option quotPrecheck false

section Fourier

open scoped FourierTransform ContDiff

/-- The profile whose angular Fourier transform is `g`: `(2π)⁻¹ ∫ g(ξ) e^{-iξτ} dξ`, written
with Mathlib's transform `𝓕`. -/
noncomputable def lineFourProfile (g : ℝ → ℂ) (τ : ℝ) : ℂ :=
  (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * 𝓕 g ((2 * Real.pi)⁻¹ * τ)

variable {g : ℝ → ℂ}

/-- The iterated derivatives of a smooth compactly supported function are integrable. -/
theorem lineFour_integrable_iteratedDeriv (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
    (k : ℕ) : Integrable (iteratedDeriv k g) := by
  have hc : Continuous (iteratedDeriv k g) := hg.continuous_iteratedDeriv k (by exact_mod_cast le_top)
  refine hc.integrable_of_hasCompactSupport ?_
  have h := (hgc.iteratedFDeriv (𝕜 := ℝ) k).comp_left
    (g := fun T : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ ℝ) ℂ ↦ T (fun _ ↦ 1)) rfl
  convert h using 1
  funext x
  simp [iteratedDeriv_eq_iteratedFDeriv]

/-- A smooth compactly supported function is integrable. -/
theorem lineFour_integrable (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) : Integrable g := by
  simpa using lineFour_integrable_iteratedDeriv hg hgc 0

/-- The derivative of a smooth compactly supported function is smooth and compactly supported. -/
theorem lineFour_deriv (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) :
    ContDiff ℝ ∞ (deriv g) ∧ HasCompactSupport (deriv g) :=
  ⟨(contDiff_infty_iff_deriv.mp hg).2, hgc.deriv⟩

/-- Fourth-order decay of the Fourier transform. -/
theorem lineFour_fourier_decay (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) :
    ∃ A : ℝ, ∀ u : ℝ, (1 + u ^ 4) * ‖𝓕 g u‖ ≤ A := by
  refine ⟨(∫ v, ‖g v‖) + ((2 * Real.pi) ^ 4)⁻¹ * ∫ v, ‖iteratedDeriv 4 g v‖, fun u ↦ ?_⟩
  have h := Real.one_add_pow_mul_norm_fourier_le (n := 4) (hg.of_le (by simp))
    (fun k _ ↦ lineFour_integrable_iteratedDeriv hg hgc k) u
  rwa [show |u| ^ 4 = u ^ 4 by rw [pow_abs, abs_of_nonneg (by positivity)]] at h

/-- The Fourier transform of a smooth compactly supported function is integrable. -/
theorem lineFour_fourier_integrable (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) :
    Integrable (𝓕 g) := by
  obtain ⟨A, hA⟩ := lineFour_fourier_decay hg hgc
  have hc : Continuous (𝓕 g) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (by exact continuous_inner) (lineFour_integrable hg hgc)
  refine ((integrable_inv_one_add_sq).const_mul (2 * A)).mono' hc.aestronglyMeasurable
    (ae_of_all _ fun u ↦ ?_)
  have h1 : (1 + u ^ 2) ≤ 2 * (1 + u ^ 4) := by nlinarith [sq_nonneg (u ^ 2 - 1)]
  have hpos : 0 < 1 + u ^ 2 := by positivity
  rw [← div_eq_mul_inv, le_div_iff₀ hpos]
  calc ‖𝓕 g u‖ * (1 + u ^ 2) ≤ ‖𝓕 g u‖ * (2 * (1 + u ^ 4)) :=
        mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
    _ = 2 * ((1 + u ^ 4) * ‖𝓕 g u‖) := by ring
    _ ≤ 2 * A := by linarith [hA u]

/-- The profile is continuous. -/
theorem lineFourProfile_continuous (hgi : Integrable g) : Continuous (lineFourProfile g) := by
  have hc : Continuous (𝓕 g) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (by exact continuous_inner) hgi
  unfold lineFourProfile
  exact continuous_const.mul (hc.comp (continuous_const.mul continuous_id))

/-- The profile decays like `(1 + τ²)⁻²`. -/
theorem lineFourProfile_decay (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) :
    ∃ K : ℝ, ∀ τ : ℝ, ‖lineFourProfile g τ‖ * (1 + τ ^ 2) ^ 2 ≤ K := by
  obtain ⟨A, hA⟩ := lineFour_fourier_decay hg hgc
  refine ⟨2 * (2 * Real.pi) ^ 3 * A, fun τ ↦ ?_⟩
  set u := (2 * Real.pi)⁻¹ * τ with hu
  have hπ : 0 < 2 * Real.pi := by positivity
  have hπ1 : 1 ≤ (2 * Real.pi) ^ 2 := by nlinarith [Real.two_le_pi]
  have hτ : τ = 2 * Real.pi * u := by rw [hu]; field_simp
  have h1 : 1 + τ ^ 2 ≤ (2 * Real.pi) ^ 2 * (1 + u ^ 2) := by
    rw [hτ]; nlinarith [sq_nonneg u]
  have h2 : (1 + u ^ 2) ^ 2 ≤ 2 * (1 + u ^ 4) := by nlinarith [sq_nonneg (u ^ 2 - 1)]
  have hn : ‖lineFourProfile g τ‖ = (2 * Real.pi)⁻¹ * ‖𝓕 g u‖ := by
    unfold lineFourProfile
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [hn]
  have h3 : (1 + τ ^ 2) ^ 2 ≤ ((2 * Real.pi) ^ 2 * (1 + u ^ 2)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h1 2
  calc (2 * Real.pi)⁻¹ * ‖𝓕 g u‖ * (1 + τ ^ 2) ^ 2
      ≤ (2 * Real.pi)⁻¹ * ‖𝓕 g u‖ * ((2 * Real.pi) ^ 2 * (1 + u ^ 2)) ^ 2 :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = (2 * Real.pi) ^ 3 * (‖𝓕 g u‖ * (1 + u ^ 2) ^ 2) := by field_simp
    _ ≤ (2 * Real.pi) ^ 3 * (‖𝓕 g u‖ * (2 * (1 + u ^ 4))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (norm_nonneg _)) (by positivity)
    _ = 2 * (2 * Real.pi) ^ 3 * ((1 + u ^ 4) * ‖𝓕 g u‖) := by ring
    _ ≤ 2 * (2 * Real.pi) ^ 3 * A := mul_le_mul_of_nonneg_left (hA u) (by positivity)

/-- Fourier inversion: the angular transform of the profile is `g`. -/
theorem lineFourProfile_inversion (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) (ξ : ℝ) :
    ∫ τ, lineFourProfile g τ * Complex.exp (↑(ξ * τ) * Complex.I) = g ξ := by
  have hgi := lineFour_integrable hg hgc
  have hFi := lineFour_fourier_integrable hg hgc
  have hπ : (2 * Real.pi) ≠ 0 := by positivity
  let G : ℝ → ℂ := fun w ↦ (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * 𝓕 g w *
    Complex.exp (↑(ξ * (2 * Real.pi * w)) * Complex.I)
  have hG : (fun τ ↦ lineFourProfile g τ * Complex.exp (↑(ξ * τ) * Complex.I)) =
      fun τ ↦ G ((2 * Real.pi)⁻¹ * τ) := by
    funext τ
    simp only [G, lineFourProfile]
    rw [show 2 * Real.pi * ((2 * Real.pi)⁻¹ * τ) = τ by field_simp]
  rw [hG, Measure.integral_comp_mul_left G, inv_inv, abs_of_pos (by positivity : (0:ℝ) < 2 * Real.pi)]
  have hinv := hgi.fourierInv_fourier_eq hFi (hg.continuous.continuousAt (x := ξ))
  rw [Real.fourierInv_eq'] at hinv
  rw [← hinv, ← integral_smul]
  refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
  simp only [G, smul_eq_mul, Complex.real_smul]
  rw [show (⟪w, ξ⟫_ℝ : ℝ) = ξ * w by simp]
  push_cast
  field_simp

/-- The profile of the derivative is `iτ` times the profile. -/
theorem lineFourProfile_deriv (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) (τ : ℝ) :
    lineFourProfile (deriv g) τ = ((τ : ℂ) * Complex.I) * lineFourProfile g τ := by
  have hd := Real.fourier_deriv (lineFour_integrable hg hgc) (hg.differentiable (by simp))
    (lineFour_integrable (lineFour_deriv hg hgc).1 (lineFour_deriv hg hgc).2)
  unfold lineFourProfile
  rw [hd]
  simp only [smul_eq_mul]
  have hπ : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * Real.pi) ≠ 0)
  push_cast
  field_simp

/-- The first moment of the profile against a character is `-i g'`. -/
theorem lineFourProfile_moment (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) (ξ : ℝ) :
    ∫ τ, lineFourProfile g τ * Complex.exp (↑(ξ * τ) * Complex.I) * (τ : ℂ) =
      -Complex.I * deriv g ξ := by
  obtain ⟨hg', hgc'⟩ := lineFour_deriv hg hgc
  rw [← lineFourProfile_inversion hg' hgc' ξ, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun τ ↦ ?_)
  dsimp only
  rw [lineFourProfile_deriv hg hgc τ]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- The profile is linear in `g`. -/
theorem lineFourProfile_sub_mul {g₁ g₂ : ℝ → ℂ} (h₁ : Integrable g₁) (h₂ : Integrable g₂)
    (r : ℂ) (τ : ℝ) :
    lineFourProfile (fun t ↦ g₁ t - r * g₂ t) τ = lineFourProfile g₁ τ - r * lineFourProfile g₂ τ := by
  have hi (f : ℝ → ℂ) (hf : Integrable f) (w : ℝ) :
      Integrable (fun v : ℝ ↦ Complex.exp (↑(-2 * Real.pi * v * w) * Complex.I) * f v) := by
    refine hf.norm.mono' (by fun_prop) (ae_of_all _ fun v ↦ ?_)
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  unfold lineFourProfile
  simp only [Real.fourier_real_eq_integral_exp_smul, smul_eq_mul]
  rw [show (fun v : ℝ ↦ Complex.exp (↑(-2 * Real.pi * v * ((2 * Real.pi)⁻¹ * τ)) * Complex.I) *
      (g₁ v - r * g₂ v)) = fun v ↦ Complex.exp (↑(-2 * Real.pi * v * ((2 * Real.pi)⁻¹ * τ)) *
        Complex.I) * g₁ v - r * (Complex.exp (↑(-2 * Real.pi * v * ((2 * Real.pi)⁻¹ * τ)) *
          Complex.I) * g₂ v) by funext v; ring]
  rw [integral_sub (hi g₁ h₁ _) ((hi g₂ h₂ _).const_mul r), integral_const_mul]
  ring

end Fourier

section Real

/-- `|e^{ix} - 1 - ix|² (1 + x²) ≤ 8 x⁴`. -/
theorem lineFour_exp_sub_one_sub_le (x : ℝ) :
    ‖Complex.exp (↑x * Complex.I) - 1 - ↑x * Complex.I‖ ^ 2 * (1 + x ^ 2) ≤ 8 * x ^ 4 := by
  set E := ‖Complex.exp (↑x * Complex.I) - 1 - ↑x * Complex.I‖ with hE
  have hz : ‖(x : ℂ) * Complex.I‖ = |x| := by simp
  have hE0 : 0 ≤ E := norm_nonneg _
  rcases le_or_gt |x| 1 with hx | hx
  · have h1 : E ≤ |x| ^ 2 := by
      have := Complex.norm_exp_sub_one_sub_id_le (x := (x : ℂ) * Complex.I) (by rw [hz]; exact hx)
      rwa [hz] at this
    have h2 : |x| ^ 2 = x ^ 2 := sq_abs x
    rw [h2] at h1
    have hx2 : x ^ 2 ≤ 1 := by nlinarith [abs_nonneg x, sq_abs x]
    have h3 : E ^ 2 ≤ x ^ 4 := by
      calc E ^ 2 ≤ (x ^ 2) ^ 2 := pow_le_pow_left₀ hE0 h1 2
        _ = x ^ 4 := by ring
    nlinarith [sq_nonneg x, pow_nonneg (sq_nonneg x) 2]
  · have h1 : E ≤ 2 * |x| := by
      have ha : ‖Complex.exp (↑x * Complex.I) - 1‖ ≤ |x| := by
        have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := x)
        rwa [mul_comm, Real.norm_eq_abs] at this
      calc E ≤ ‖Complex.exp (↑x * Complex.I) - 1‖ + ‖(x : ℂ) * Complex.I‖ := norm_sub_le _ _
        _ ≤ |x| + |x| := by rw [hz]; linarith
        _ = 2 * |x| := by ring
    have h3 : E ^ 2 ≤ 4 * x ^ 2 := by
      calc E ^ 2 ≤ (2 * |x|) ^ 2 := pow_le_pow_left₀ hE0 h1 2
        _ = 4 * x ^ 2 := by rw [mul_pow, sq_abs]; ring
    have hx2 : 1 ≤ x ^ 2 := by nlinarith [abs_nonneg x, sq_abs x]
    nlinarith [sq_nonneg x]

/-- `∫ (1 + r² τ²)⁻¹ dτ = π / r` for `r > 0`. -/
theorem lineFour_integral_inv_one_add_mul_sq {r : ℝ} (hr : 0 < r) :
    Integrable (fun τ : ℝ ↦ (1 + (r * τ) ^ 2)⁻¹) ∧
      ∫ τ : ℝ, (1 + (r * τ) ^ 2)⁻¹ = Real.pi / r := by
  refine ⟨(integrable_comp_mul_left_iff (fun x : ℝ ↦ (1 + x ^ 2)⁻¹) hr.ne').mpr
    integrable_inv_one_add_sq, ?_⟩
  rw [Measure.integral_comp_mul_left (fun x : ℝ ↦ (1 + x ^ 2)⁻¹) r, integral_univ_inv_one_add_sq,
    abs_of_pos (inv_pos.mpr hr), smul_eq_mul]
  ring

/-- The three-point profile `e^{i(γ-δ)τ} - (1 + δ/h) e^{iγτ} + (δ/h) e^{i(γ+h)τ}` has weighted
energy `∫ |R|² (1 + τ²)⁻² ≤ 16 π (δ³ + δ² h)`. -/
theorem lineFour_threePoint_energy {δ h : ℝ} (hδ : 0 < δ) (hh : 0 < h) (γ : ℝ) :
    let R : ℝ → ℂ := fun τ ↦ Complex.exp (↑((γ - δ) * τ) * Complex.I) -
      (1 + ((δ / h : ℝ) : ℂ)) * Complex.exp (↑(γ * τ) * Complex.I) +
      ((δ / h : ℝ) : ℂ) * Complex.exp (↑((γ + h) * τ) * Complex.I)
    Continuous R ∧ Integrable (fun τ ↦ ‖R τ‖ ^ 2 * ((1 + τ ^ 2) ^ 2)⁻¹) ∧
      ∫ τ, ‖R τ‖ ^ 2 * ((1 + τ ^ 2) ^ 2)⁻¹ ≤ 16 * Real.pi * (δ ^ 3 + δ ^ 2 * h) := by
  intro R
  have hRc : Continuous R := by fun_prop
  let E : ℝ → ℂ := fun x ↦ Complex.exp (↑x * Complex.I) - 1 - ↑x * Complex.I
  have hRE (τ : ℝ) : R τ = Complex.exp (↑(γ * τ) * Complex.I) *
      (E (-δ * τ) + ((δ / h : ℝ) : ℂ) * E (h * τ)) := by
    simp only [R, E]
    have e1 : Complex.exp (↑((γ - δ) * τ) * Complex.I) =
        Complex.exp (↑(γ * τ) * Complex.I) * Complex.exp (↑(-δ * τ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have e2 : Complex.exp (↑((γ + h) * τ) * Complex.I) =
        Complex.exp (↑(γ * τ) * Complex.I) * Complex.exp (↑(h * τ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [e1, e2]
    have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
    push_cast
    field_simp
    ring
  -- the pointwise bound
  let G : ℝ → ℝ := fun τ ↦ 16 * δ ^ 4 * (1 + (δ * τ) ^ 2)⁻¹ + 16 * (δ ^ 2 * h ^ 2) *
    (1 + (h * τ) ^ 2)⁻¹
  have hpt (τ : ℝ) : ‖R τ‖ ^ 2 * ((1 + τ ^ 2) ^ 2)⁻¹ ≤ G τ := by
    set a := ‖E (-δ * τ)‖
    set b := ‖E (h * τ)‖
    have ha0 : 0 ≤ a := norm_nonneg _
    have hb0 : 0 ≤ b := norm_nonneg _
    have hRn : ‖R τ‖ ≤ a + δ / h * b := by
      rw [hRE, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hR2 : ‖R τ‖ ^ 2 ≤ 2 * a ^ 2 + 2 * (δ / h) ^ 2 * b ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) hRn 2
      nlinarith [sq_nonneg (a - δ / h * b)]
    have ha := lineFour_exp_sub_one_sub_le (-δ * τ)
    have hb := lineFour_exp_sub_one_sub_le (h * τ)
    change a ^ 2 * (1 + (-δ * τ) ^ 2) ≤ 8 * (-δ * τ) ^ 4 at ha
    change b ^ 2 * (1 + (h * τ) ^ 2) ≤ 8 * (h * τ) ^ 4 at hb
    have hq : τ ^ 4 ≤ (1 + τ ^ 2) ^ 2 := by nlinarith [sq_nonneg τ]
    have hP : 0 < (1 + τ ^ 2) ^ 2 := by positivity
    have hA : 0 < 1 + (δ * τ) ^ 2 := by positivity
    have hB : 0 < 1 + (h * τ) ^ 2 := by positivity
    have ha' : a ^ 2 ≤ 8 * δ ^ 4 * τ ^ 4 / (1 + (δ * τ) ^ 2) := by
      rw [le_div_iff₀ hA]; nlinarith
    have hb' : b ^ 2 ≤ 8 * h ^ 4 * τ ^ 4 / (1 + (h * τ) ^ 2) := by
      rw [le_div_iff₀ hB]; nlinarith
    have hτ1 : τ ^ 4 * ((1 + τ ^ 2) ^ 2)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one hP]; exact hq
    have hτ0 : 0 ≤ τ ^ 4 * ((1 + τ ^ 2) ^ 2)⁻¹ := by positivity
    calc ‖R τ‖ ^ 2 * ((1 + τ ^ 2) ^ 2)⁻¹
        ≤ (2 * a ^ 2 + 2 * (δ / h) ^ 2 * b ^ 2) * ((1 + τ ^ 2) ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_right hR2 (by positivity)
      _ ≤ (2 * (8 * δ ^ 4 * τ ^ 4 / (1 + (δ * τ) ^ 2)) +
            2 * (δ / h) ^ 2 * (8 * h ^ 4 * τ ^ 4 / (1 + (h * τ) ^ 2))) * ((1 + τ ^ 2) ^ 2)⁻¹ := by
          gcongr
      _ = (16 * δ ^ 4 * (1 + (δ * τ) ^ 2)⁻¹ + 16 * (δ ^ 2 * h ^ 2) * (1 + (h * τ) ^ 2)⁻¹) *
            (τ ^ 4 * ((1 + τ ^ 2) ^ 2)⁻¹) := by
          field_simp
          ring
      _ ≤ G τ := by
          refine mul_le_of_le_one_right ?_ hτ1
          positivity
  obtain ⟨hi1, hI1⟩ := lineFour_integral_inv_one_add_mul_sq hδ
  obtain ⟨hi2, hI2⟩ := lineFour_integral_inv_one_add_mul_sq hh
  have hGi : Integrable G := (hi1.const_mul _).add (hi2.const_mul _)
  have hint : Integrable (fun τ ↦ ‖R τ‖ ^ 2 * ((1 + τ ^ 2) ^ 2)⁻¹) :=
    hGi.mono' (by fun_prop) (ae_of_all _ fun τ ↦ by
      rw [Real.norm_of_nonneg (by positivity)]; exact hpt τ)
  refine ⟨hRc, hint, (integral_mono hint hGi hpt).trans (le_of_eq ?_)⟩
  rw [integral_add (hi1.const_mul _) (hi2.const_mul _), integral_const_mul, integral_const_mul,
    hI1, hI2]
  field_simp

/-- A second-order Taylor bound from a Lipschitz derivative. -/
theorem lineFour_taylor {M : ℝ → ℂ} {B₂ : ℝ} (hMd : Differentiable ℝ M)
    (hM2 : ∀ a b, ‖deriv M a - deriv M b‖ ≤ B₂ * |a - b|) (γ : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    ‖M (γ - δ) - M γ + (δ : ℂ) * deriv M γ‖ ≤ B₂ * δ ^ 2 := by
  let g : ℝ → ℂ := fun t ↦ M (γ - t) + (t : ℂ) * deriv M γ
  have hg (t : ℝ) : HasDerivAt g (-deriv M (γ - t) + deriv M γ) t := by
    have h1 := (hMd (γ - t)).hasDerivAt.comp_const_sub γ t
    have h2 := ((hasDerivAt_id t).ofReal_comp).mul_const (deriv M γ)
    have h3 := h1.add h2
    convert h3 using 1
    · rfl
    · simp
  have hbound : ∀ t ∈ Ico 0 δ, ‖-deriv M (γ - t) + deriv M γ‖ ≤ B₂ * δ := by
    intro t ht
    rw [neg_add_eq_sub, norm_sub_rev]
    refine (hM2 _ _).trans ?_
    have hB : 0 ≤ B₂ := by
      have := hM2 0 1
      have h0 : (0 : ℝ) ≤ ‖deriv M 0 - deriv M 1‖ := norm_nonneg _
      norm_num at this
      linarith
    rw [show γ - t - γ = -t by ring, abs_neg, abs_of_nonneg ht.1]
    exact mul_le_mul_of_nonneg_left ht.2.le hB
  have h := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun t _ ↦ (hg t).hasDerivWithinAt) hbound δ (right_mem_Icc.mpr hδ)
  simp only [g, sub_zero, Complex.ofReal_zero, zero_mul, add_zero] at h
  calc ‖M (γ - δ) - M γ + (δ : ℂ) * deriv M γ‖ = ‖M (γ - δ) + (δ : ℂ) * deriv M γ - M γ‖ := by
        ring_nf
    _ ≤ B₂ * δ * δ := h
    _ = B₂ * δ ^ 2 := by ring

/-- The scalar argument. If `(M ξ - M γ) F(ξ)` is bounded by `B`, if `F` falls from `1` to `0`
over `[γ, γ + h]` so that `F(γ - δ)` is within `κ δ^{3/2} / h` of `1 + δ / h` for `h ≤ δ ≤ 1`,
and if `M'` is bounded by `B₁` and Lipschitz with constant `B₂`, then `|M'(γ)| ≤ C h^{1/3}`. -/
theorem lineFour_scalar {M Fz : ℝ → ℂ} {B B₁ B₂ κ γ h : ℝ} (hB : 0 ≤ B) (hB₁ : 0 ≤ B₁)
    (hB₂ : 0 ≤ B₂) (hκ : 0 ≤ κ) (hh : 0 < h) (hMd : Differentiable ℝ M)
    (hM1 : ∀ ξ, ‖deriv M ξ‖ ≤ B₁) (hM2 : ∀ a b, ‖deriv M a - deriv M b‖ ≤ B₂ * |a - b|)
    (hY : ∀ ξ, ‖(M ξ - M γ) * Fz ξ‖ ≤ B)
    (h3 : ∀ δ, h ≤ δ → δ ≤ 1 → ‖Fz (γ - δ) - (1 + ((δ / h : ℝ) : ℂ))‖ ≤ κ * (δ * Real.sqrt δ) / h) :
    ‖deriv M γ‖ ≤ (2 * B + B₂ + B₁ * (1 + 4 * κ ^ 2)) * h ^ ((1 : ℝ) / 3) := by
  set δ := h ^ ((1 : ℝ) / 3) with hδdef
  have hδ0 : 0 < δ := Real.rpow_pos_of_pos hh _
  have hδ3 : δ ^ 3 = h := by
    rw [hδdef, ← Real.rpow_mul_natCast hh.le]
    norm_num
  have hK : 0 < 1 + 4 * κ ^ 2 := by positivity
  by_cases hc : δ * (1 + 4 * κ ^ 2) ≤ 1
  · have hδ1 : δ ≤ 1 := by nlinarith [sq_nonneg κ]
    have hhδ : h ≤ δ := by
      rw [← hδ3]; nlinarith [sq_nonneg δ, mul_pos hδ0 hδ0]
    have hk2 : (κ * Real.sqrt δ) ^ 2 ≤ 1 / 4 := by
      rw [mul_pow, Real.sq_sqrt hδ0.le]
      nlinarith [sq_nonneg κ]
    have hk : κ * Real.sqrt δ ≤ 1 / 2 := by
      have h0 : 0 ≤ κ * Real.sqrt δ := mul_nonneg hκ (Real.sqrt_nonneg _)
      nlinarith
    have hdh : 0 < δ / h := by positivity
    have hF : δ / (2 * h) ≤ ‖Fz (γ - δ)‖ := by
      have h1 := h3 δ hhδ hδ1
      have h2 : ‖(1 + ((δ / h : ℝ) : ℂ))‖ = 1 + δ / h := by
        rw [show (1 + ((δ / h : ℝ) : ℂ)) = ((1 + δ / h : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have h4 : ‖(1 + ((δ / h : ℝ) : ℂ))‖ - ‖Fz (γ - δ)‖ ≤ ‖Fz (γ - δ) - (1 + ((δ / h : ℝ) : ℂ))‖ := by
        rw [norm_sub_rev]; exact norm_sub_norm_le _ _
      have h5 : κ * (δ * Real.sqrt δ) / h ≤ δ / (2 * h) := by
        rw [div_le_div_iff₀ hh (by positivity)]
        have e : κ * (δ * Real.sqrt δ) * (2 * h) = (δ * h) * (2 * (κ * Real.sqrt δ)) := by ring
        rw [e]
        nlinarith [mul_pos hδ0 hh]
      have h6 : δ / (2 * h) = δ / h - δ / (2 * h) := by field_simp; ring
      linarith
    have hFpos : 0 < ‖Fz (γ - δ)‖ := lt_of_lt_of_le (by positivity) hF
    have hMdiff : ‖M (γ - δ) - M γ‖ ≤ 2 * B * δ ^ 2 := by
      have h1 := hY (γ - δ)
      rw [norm_mul] at h1
      have h2 : ‖M (γ - δ) - M γ‖ * (δ / (2 * h)) ≤ B :=
        (mul_le_mul_of_nonneg_left hF (norm_nonneg _)).trans h1
      have h3' : ‖M (γ - δ) - M γ‖ ≤ B * (2 * h / δ) := by
        have e : ‖M (γ - δ) - M γ‖ * (δ / (2 * h)) * (2 * h / δ) = ‖M (γ - δ) - M γ‖ := by
          field_simp
        rw [← e]
        exact mul_le_mul_of_nonneg_right h2 (by positivity)
      calc _ ≤ B * (2 * h / δ) := h3'
        _ = 2 * B * δ ^ 2 := by rw [← hδ3]; field_simp
    have htay := lineFour_taylor hMd hM2 γ hδ0.le
    have hsum : δ * ‖deriv M γ‖ ≤ B₂ * δ ^ 2 + 2 * B * δ ^ 2 := by
      have : (δ : ℂ) * deriv M γ = (M (γ - δ) - M γ + (δ : ℂ) * deriv M γ) - (M (γ - δ) - M γ) := by
        ring
      calc δ * ‖deriv M γ‖ = ‖(δ : ℂ) * deriv M γ‖ := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ0.le]
        _ ≤ ‖M (γ - δ) - M γ + (δ : ℂ) * deriv M γ‖ + ‖M (γ - δ) - M γ‖ := by
            exact (congrArg norm this).le.trans (norm_sub_le _ _)
        _ ≤ _ := add_le_add htay hMdiff
    have : ‖deriv M γ‖ ≤ (2 * B + B₂) * δ := by
      have h1 : δ * ‖deriv M γ‖ ≤ δ * ((2 * B + B₂) * δ) := by nlinarith
      exact le_of_mul_le_mul_left h1 hδ0
    calc ‖deriv M γ‖ ≤ (2 * B + B₂) * δ := this
      _ ≤ (2 * B + B₂ + B₁ * (1 + 4 * κ ^ 2)) * δ := by
          have : 0 ≤ B₁ * (1 + 4 * κ ^ 2) := by positivity
          nlinarith
  · push Not at hc
    calc ‖deriv M γ‖ ≤ B₁ := hM1 γ
      _ ≤ B₁ * (δ * (1 + 4 * κ ^ 2)) := le_mul_of_one_le_right hB₁ hc.le
      _ ≤ (2 * B + B₂ + B₁ * (1 + 4 * κ ^ 2)) * δ := by nlinarith

/-- The squared Riesz profile `e^{-iγτ} (1 + τ²)⁻²` against the weight `(1 + τ²)²`. -/
theorem lineFour_riesz_profile_sq (γ τ : ℝ) :
    ‖Complex.exp (↑(-(γ * τ)) * Complex.I) * ((((1 + τ ^ 2) ^ 2)⁻¹ : ℝ) : ℂ)‖ ^ 2 *
      (1 + τ ^ 2) ^ 2 = ((1 + τ ^ 2) ^ 2)⁻¹ := by
  simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ ((1 + τ ^ 2) ^ 2)⁻¹)]
  have : (0 : ℝ) < (1 + τ ^ 2) ^ 2 := by positivity
  field_simp

/-- The Riesz profile against the character at `γ`. -/
theorem lineFour_riesz_profile_mul (γ τ : ℝ) :
    Complex.exp (↑(-(γ * τ)) * Complex.I) * ((((1 + τ ^ 2) ^ 2)⁻¹ : ℝ) : ℂ) *
      Complex.exp (↑(γ * τ) * Complex.I) * (τ : ℂ) ^ 0 = ((((1 + τ ^ 2) ^ 2)⁻¹ : ℝ) : ℂ) := by
  rw [pow_zero, mul_one, mul_comm, ← mul_assoc, ← Complex.exp_add]
  have h2 : (↑(γ * τ) * Complex.I + ↑(-(γ * τ)) * Complex.I) = 0 := by push_cast; ring
  rw [h2, Complex.exp_zero, one_mul]

/-- From `c I ≤ N √(c I)`, `√(c I) ≤ N`. -/
theorem lineFour_sqrt_le_of_le {A N : ℝ} (hA : 0 ≤ A) (hN : 0 ≤ N) (h : A ≤ N * Real.sqrt A) :
    Real.sqrt A ≤ N := by
  rcases eq_or_lt_of_le (Real.sqrt_nonneg A) with h0 | h0
  · rw [← h0]; exact hN
  · have h2 : Real.sqrt A * Real.sqrt A ≤ N * Real.sqrt A := by
      rwa [Real.mul_self_sqrt hA]
    exact le_of_mul_le_mul_right h2 h0

/-- The norm of the competitor profile. -/
theorem lineFour_competitor_norm_le {c h : ℝ} (hc : 0 < c) (hh : 0 < h) (hh1 : h ≤ 1) (θ : ℝ)
    (P0 P1 : ℂ) :
    ‖((c⁻¹ : ℝ) : ℂ) * (Complex.exp (↑θ * Complex.I) * (P0 - ((h⁻¹ : ℝ) : ℂ) * P1))‖ ≤
      c⁻¹ * h⁻¹ * (‖P0‖ + ‖P1‖) := by
  rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr hc.le)]
  have h1 : ‖P0 - ((h⁻¹ : ℝ) : ℂ) * P1‖ ≤ ‖P0‖ + h⁻¹ * ‖P1‖ := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hh.le)]
  have h2 : 1 ≤ h⁻¹ := (one_le_inv₀ hh).mpr hh1
  have h3 : ‖P0‖ + h⁻¹ * ‖P1‖ ≤ h⁻¹ * (‖P0‖ + ‖P1‖) := by
    nlinarith [norm_nonneg P0, norm_nonneg P1]
  calc c⁻¹ * ‖P0 - ((h⁻¹ : ℝ) : ℂ) * P1‖ ≤ c⁻¹ * (h⁻¹ * (‖P0‖ + ‖P1‖)) :=
        mul_le_mul_of_nonneg_left (h1.trans h3) (inv_nonneg.mpr hc.le)
    _ = _ := by ring

/-- Squaring the bound of `lineFour_competitor_norm_le` against the weight. -/
theorem lineFour_sq_weight_le {a k q w : ℝ} (ha : 0 ≤ a) (hab : a ≤ k * q) (hw : 0 ≤ w) :
    a ^ 2 * w ≤ k ^ 2 * (q ^ 2 * w) :=
  calc a ^ 2 * w ≤ (k * q) ^ 2 * w := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha hab 2) hw
    _ = k ^ 2 * (q ^ 2 * w) := by ring

/-- Removing the normalisation and the modulation from a profile pairing. -/
theorem lineFour_shift_pairing {c : ℝ} (hc : c ≠ 0) (P : ℝ → ℂ) (γ t : ℝ) (m : ℕ) :
    (c : ℂ) * ∫ τ, (((c⁻¹ : ℝ) : ℂ) * (Complex.exp (↑(-(γ * τ)) * Complex.I) * P τ)) *
        Complex.exp (↑(t * τ) * Complex.I) * (τ : ℂ) ^ m =
      ∫ τ, P τ * Complex.exp (↑((t - γ) * τ) * Complex.I) * (τ : ℂ) ^ m := by
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun τ ↦ ?_)
  dsimp only
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc
  have he : Complex.exp (↑((t - γ) * τ) * Complex.I) =
      Complex.exp (↑(-(γ * τ)) * Complex.I) * Complex.exp (↑(t * τ) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [he]
  push_cast
  field_simp

/-- Linearity of the integral for a combination of three integrable functions. -/
theorem lineFour_integral_comb {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {F₁ F₂ F₃ : X → ℂ} (h₁ : Integrable F₁ μ) (h₂ : Integrable F₂ μ) (h₃ : Integrable F₃ μ)
    (k₁ k₂ : ℂ) :
    ∫ x, (F₁ x - k₁ * F₂ x + k₂ * F₃ x) ∂μ = (∫ x, F₁ x ∂μ) - k₁ * (∫ x, F₂ x ∂μ) +
      k₂ * ∫ x, F₃ x ∂μ := by
  have e1 : ∫ x, (F₁ x - k₁ * F₂ x + k₂ * F₃ x) ∂μ =
      (∫ x, (F₁ x - k₁ * F₂ x) ∂μ) + ∫ x, k₂ * F₃ x ∂μ :=
    integral_add (h₁.sub (h₂.const_mul k₁)) (h₃.const_mul k₂)
  have e2 : ∫ x, (F₁ x - k₁ * F₂ x) ∂μ = (∫ x, F₁ x ∂μ) - ∫ x, k₁ * F₂ x ∂μ :=
    integral_sub h₁ (h₂.const_mul k₁)
  rw [e1, e2, integral_const_mul, integral_const_mul]

/-- The arithmetic of the competitor norm: `c ((c h)⁻¹)² E = (√(E / c) / h)²`. -/
theorem lineFour_competitor_arith {c h E : ℝ} (hc : 0 < c) (hh : 0 < h) (hE : 0 ≤ E) :
    c * ((c⁻¹ * h⁻¹) ^ 2 * E) = (Real.sqrt (E / c) / h) ^ 2 := by
  rw [div_pow, Real.sq_sqrt (div_nonneg hE hc.le)]
  field_simp

/-- `‖v‖ ≤ ‖w‖` from the squares. -/
theorem lineFour_le_of_sq_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b :=
  (pow_le_pow_iff_left₀ ha hb two_ne_zero).mp h

/-- The arithmetic of the three-point estimate. -/
theorem lineFour_threePoint_arith {c h δ K u I : ℝ} (hc : 0 < c) (hh : 0 < h) (hhδ : h ≤ δ)
    (hu : 0 ≤ u) (huK : u ≤ K / h) (hI : I ≤ 16 * Real.pi * (δ ^ 3 + δ ^ 2 * h)) :
    u * Real.sqrt (c * I) ≤ K * Real.sqrt (32 * Real.pi * c) * (δ * Real.sqrt δ) / h := by
  have hδ : 0 < δ := hh.trans_le hhδ
  have hK : 0 ≤ K := by
    have := hu.trans huK
    exact (div_nonneg_iff.mp this).elim (fun h' ↦ h'.1) (fun h' ↦ absurd h'.2 (not_le.mpr hh))
  have h1 : c * I ≤ 32 * Real.pi * c * (δ ^ 2 * δ) := by
    have h0 : δ ^ 2 * h ≤ δ ^ 3 := by
      rw [show δ ^ 3 = δ ^ 2 * δ by ring]
      exact mul_le_mul_of_nonneg_left hhδ (sq_nonneg δ)
    have h16 : 16 * Real.pi * (δ ^ 3 + δ ^ 2 * h) ≤ 32 * Real.pi * (δ ^ 2 * δ) := by
      calc 16 * Real.pi * (δ ^ 3 + δ ^ 2 * h) ≤ 16 * Real.pi * (δ ^ 3 + δ ^ 3) := by gcongr
        _ = 32 * Real.pi * (δ ^ 2 * δ) := by ring
    calc c * I ≤ c * (32 * Real.pi * (δ ^ 2 * δ)) := mul_le_mul_of_nonneg_left (hI.trans h16) hc.le
      _ = _ := by ring
  have h2 : Real.sqrt (c * I) ≤ Real.sqrt (32 * Real.pi * c) * (δ * Real.sqrt δ) := by
    refine (Real.sqrt_le_sqrt h1).trans (le_of_eq ?_)
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (sq_nonneg δ), Real.sqrt_sq hδ.le]
  calc u * Real.sqrt (c * I) ≤ K / h * (Real.sqrt (32 * Real.pi * c) * (δ * Real.sqrt δ)) :=
        mul_le_mul huK h2 (Real.sqrt_nonneg _) (div_nonneg hK hh.le)
    _ = _ := by ring

/-- The values of the competitor transform at `0` and at `h`. -/
theorem lineFour_competitor_values {h : ℝ} (hh : 0 < h) (z₀ z : ℂ) :
    z₀ - ((h⁻¹ : ℝ) : ℂ) * (((0 : ℝ) : ℂ) * z₀) = z₀ ∧
      z - ((h⁻¹ : ℝ) : ℂ) * ((h : ℂ) * z) = 0 := by
  refine ⟨by simp, ?_⟩
  have : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  push_cast
  field_simp
  ring

/-- The Riesz profile is continuous. -/
theorem lineFour_riesz_profile_continuous (γ : ℝ) :
    Continuous (fun τ : ℝ ↦ Complex.exp (↑(-(γ * τ)) * Complex.I) *
      ((((1 + τ ^ 2) ^ 2)⁻¹ : ℝ) : ℂ)) := by
  refine (by fun_prop : Continuous fun τ : ℝ ↦ Complex.exp (↑(-(γ * τ)) * Complex.I)).mul
    (Complex.continuous_ofReal.comp ?_)
  exact ((continuous_const.add (continuous_pow 2)).pow 2).inv₀ fun τ ↦ by
    have : (0 : ℝ) < (1 + τ ^ 2) ^ 2 := by positivity
    exact this.ne'

/-- A normalised modulated profile is continuous. -/
theorem lineFour_modulated_continuous (c γ : ℝ) {P : ℝ → ℂ} (hP : Continuous P) :
    Continuous (fun τ : ℝ ↦ ((c : ℝ) : ℂ) * (Complex.exp (↑(-(γ * τ)) * Complex.I) * P τ)) := by
  fun_prop

/-- The weighted squared norm of a continuous profile is continuous. -/
theorem lineFour_weighted_continuous {U : ℝ → ℂ} (hU : Continuous U) :
    Continuous (fun τ : ℝ ↦ ‖U τ‖ ^ 2 * (1 + τ ^ 2) ^ 2) := by
  fun_prop

/-- A character on the line is continuous. -/
theorem lineFour_exp_continuous (ξ : ℝ) :
    Continuous (fun τ : ℝ ↦ Complex.exp (↑(ξ * τ) * Complex.I)) := by
  fun_prop

end Real

section Adelic

attribute [local instance] instIdeleClassMeasurableSpaceSec1 instIdeleClassBorelSpaceSec1
  instIdeleClassT2Sec1 instIdeleClassLocallyCompactSec1 instIdeleClassSecondCountableSec1
  instIdeleClassHaarMeasureSec1

variable {F : Type*} [Field F] [NumberField F]

local notation "C𝔽" => IdeleClassGroup (𝓞 F) F
local notation "μ𝔽" => ideleClassTamagawaMeasure F
local notation "ν𝔽" => canonicalModulatedHaar (G := IdeleClassGroup (𝓞 F) F)
  (continuousIdeleClassNorm F) ⟨isProperMap_ideleClassNorm F, ideleClassNorm_ne_one (F := F)⟩
local notation "L" => logIdeleClassNorm F
local notation "W₄" => CompactIntervalSobolev μ𝔽 (logIdeleClassNorm F) (-0) 0 4

local instance lineFourCanonicalHaar : (ν𝔽).IsHaarMeasure :=
  (existsUnique_canonicalModulatedHaar (G := IdeleClassGroup (𝓞 F) F) (continuousIdeleClassNorm F)
    ⟨isProperMap_ideleClassNorm F, ideleClassNorm_ne_one (F := F)⟩).exists.choose_spec.1

/-- `logNorm` sends `μ𝔽` to `c • volume` (a copy of the private `lineTwo_log_preserving` of
`Sec4b_LineTwo`). -/
private theorem lineFour_log_preserving :
    MeasurePreserving (logIdeleClassNorm F) μ𝔽 (lineTwoScalar F • volume) := by
  conv_lhs => rw [Measure.isMulLeftInvariant_eq_smul μ𝔽 ν𝔽]
  exact (orbitalJet_logNorm_measurePreserving (F := F)).smul_measure _

/-- At width zero and order four the Sobolev density is `(1 + x²)²`. -/
theorem lineFour_density (x : ℝ) : intervalSobolevDensity (-0) 0 4 x = (1 + x ^ 2) ^ 2 := by
  rw [intervalSobolevDensity]
  norm_num

/-- A function of the log norm is integrable when its profile is. -/
theorem lineFour_integrable_comp_log {G : ℝ → ℝ} (hG : Integrable G) :
    Integrable (fun y : C𝔽 ↦ G (L y)) μ𝔽 :=
  (lineFour_log_preserving (F := F)).integrable_comp_of_integrable
    (hG.smul_measure_nnreal (c := lineTwoScalar F))

/-- The squared norm in `W` of a vector that is a unimodular function times a profile
of the log norm is `c ∫ |W|² (1 + τ²)²`. -/
theorem lineFour_norm_sq (w : W₄) (u : C𝔽 → ℂ) (hu : ∀ y, ‖u y‖ = 1) (W : ℝ → ℂ)
    (hW : Measurable W) (hw : (w : C𝔽 → ℂ) =ᵐ[μ𝔽] fun y ↦ u y * W (L y)) :
    ‖w‖ ^ 2 = (lineTwoScalar F : ℝ) * ∫ τ, ‖W τ‖ ^ 2 * (1 + τ ^ 2) ^ 2 := by
  let ρ : C𝔽 → ℝ := fun y ↦ if (false : Bool) = true
    then (intervalSobolevDensity (-0) 0 4 (L y))⁻¹ else intervalSobolevDensity (-0) 0 4 (L y)
  have hρ : Measurable ρ := by
    simp only [ρ, Bool.false_eq_true, ite_false, lineFour_density]
    have := lineTwo_measurable_logNorm (F := F)
    fun_prop
  have hρpos (y : C𝔽) : 0 < ρ y := by
    simp only [ρ, Bool.false_eq_true, ite_false, lineFour_density]
    positivity
  have h1 := weightedL2_norm_sq_eq μ𝔽 hρ hρpos w
  rw [h1]
  calc
    _ = ∫ y, ‖W (L y)‖ ^ 2 * (1 + L y ^ 2) ^ 2 ∂μ𝔽 := by
      refine integral_congr_ae (hw.mono fun y hy ↦ ?_)
      simp only [ρ, Bool.false_eq_true, ite_false, lineFour_density, hy, norm_mul, hu, one_mul]
    _ = _ := by
      rw [lineTwo_integral_comp_log (fun τ ↦ ‖W τ‖ ^ 2 * (1 + τ ^ 2) ^ 2) (by fun_prop), smul_eq_mul]

/-- A unimodular character times a profile of the log norm with finite energy lies in `W`. -/
theorem lineFourVec_memLp (η : PontryaginDual C𝔽) (U : ℝ → ℂ) (hU : Measurable U)
    (hUi : Integrable (fun τ ↦ ‖U τ‖ ^ 2 * (1 + τ ^ 2) ^ 2)) :
    MemLp (fun y : C𝔽 ↦ star (η y : ℂ) * U (L y)) 2
      (intervalSobolevMeasure μ𝔽 (logIdeleClassNorm F) (-0) 0 4 false) := by
  have hm : Measurable (fun y : C𝔽 ↦ star (η y : ℂ) * U (L y)) :=
    ((continuous_star.comp (continuous_subtype_val.comp η.continuous)).measurable).mul
      (hU.comp (lineTwo_measurable_logNorm (F := F)))
  refine (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).2 ?_
  simp only [intervalSobolevMeasure, Bool.false_eq_true, ite_false, lineFour_density]
  rw [integrable_withDensity_iff ((((lineTwo_measurable_logNorm (F := F)).pow_const 2).const_add
    1).pow_const 2).ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine (lineFour_integrable_comp_log hUi).congr (ae_of_all _ fun y ↦ ?_)
  simp only [norm_mul, norm_star, Circle.norm_coe, one_mul,
    ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ (1 + L y ^ 2) ^ 2)]

/-- The vector `conj η · (U ∘ L)` of `W`. -/
noncomputable def lineFourVec (η : PontryaginDual C𝔽) (U : ℝ → ℂ) (hU : Measurable U)
    (hUi : Integrable (fun τ ↦ ‖U τ‖ ^ 2 * (1 + τ ^ 2) ^ 2)) : W₄ :=
  (lineFourVec_memLp η U hU hUi).toLp _

/-- The vector is represented by its profile. -/
theorem lineFourVec_ae (η : PontryaginDual C𝔽) (U : ℝ → ℂ) (hU : Measurable U)
    (hUi : Integrable (fun τ ↦ ‖U τ‖ ^ 2 * (1 + τ ^ 2) ^ 2)) :
    (lineFourVec η U hU hUi : C𝔽 → ℂ) =ᵐ[μ𝔽] fun y ↦ star (η y : ℂ) * U (L y) :=
  (lineTwo_ac 0 4).ae_le (lineFourVec_memLp η U hU hUi).coeFn_toLp

/-- The squared norm of the vector. -/
theorem lineFourVec_norm_sq (η : PontryaginDual C𝔽) (U : ℝ → ℂ) (hU : Measurable U)
    (hUi : Integrable (fun τ ↦ ‖U τ‖ ^ 2 * (1 + τ ^ 2) ^ 2)) :
    ‖lineFourVec η U hU hUi‖ ^ 2 = (lineTwoScalar F : ℝ) * ∫ τ, ‖U τ‖ ^ 2 * (1 + τ ^ 2) ^ 2 :=
  lineFour_norm_sq _ (fun y ↦ star (η y : ℂ)) (fun y ↦ by simp) U hU (lineFourVec_ae η U hU hUi)

/-- The inner product with the vector is an unweighted integral, which converges. -/
theorem lineFourVec_inner (η : PontryaginDual C𝔽) (U : ℝ → ℂ) (hU : Measurable U)
    (hUi : Integrable (fun τ ↦ ‖U τ‖ ^ 2 * (1 + τ ^ 2) ^ 2)) (v : W₄) :
    Integrable (fun g ↦ v g * ((η g : ℂ) * (star (U (L g)) * (((1 + L g ^ 2) ^ 2 : ℝ) : ℂ)))) μ𝔽 ∧
    ⟪lineFourVec η U hU hUi, v⟫_ℂ =
      ∫ g, v g * ((η g : ℂ) * (star (U (L g)) * (((1 + L g ^ 2) ^ 2 : ℝ) : ℂ))) ∂μ𝔽 := by
  have hd := lineTwo_measurable_density (F := F) 0 4
  have hρ : Measurable fun g : C𝔽 ↦ ENNReal.ofReal (if (false : Bool) = true then
      (intervalSobolevDensity (-0) 0 4 (L g))⁻¹ else intervalSobolevDensity (-0) 0 4 (L g)) := by
    simp only [Bool.false_eq_true, ite_false]; exact hd.ennreal_ofReal
  have hpt : ∀ᵐ g ∂μ𝔽, (ENNReal.ofReal (if (false : Bool) = true then
      (intervalSobolevDensity (-0) 0 4 (L g))⁻¹ else intervalSobolevDensity (-0) 0 4 (L g))).toReal •
        ⟪(lineFourVec η U hU hUi : C𝔽 → ℂ) g, (v : C𝔽 → ℂ) g⟫_ℂ =
      v g * ((η g : ℂ) * (star (U (L g)) * (((1 + L g ^ 2) ^ 2 : ℝ) : ℂ))) := by
    filter_upwards [lineFourVec_ae η U hU hUi] with g hg
    simp only [Bool.false_eq_true, ite_false, lineFour_density, hg, RCLike.inner_apply,
      Complex.star_def, map_mul, Complex.conj_conj,
      ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ (1 + L g ^ 2) ^ 2), Complex.real_smul]
    ring
  have hint := L2.integrable_inner (𝕜 := ℂ) (lineFourVec η U hU hUi) v
  change Integrable (fun g ↦ ⟪(lineFourVec η U hU hUi : C𝔽 → ℂ) g, (v : C𝔽 → ℂ) g⟫_ℂ)
    ((μ𝔽).withDensity fun g ↦ ENNReal.ofReal (if (false : Bool) = true then
      (intervalSobolevDensity (-0) 0 4 (L g))⁻¹ else intervalSobolevDensity (-0) 0 4 (L g))) at hint
  rw [integrable_withDensity_iff_integrable_smul' hρ (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    at hint
  refine ⟨hint.congr hpt, ?_⟩
  rw [L2.inner_def]
  change ∫ g, ⟪(lineFourVec η U hU hUi : C𝔽 → ℂ) g, (v : C𝔽 → ℂ) g⟫_ℂ ∂((μ𝔽).withDensity fun g ↦
    ENNReal.ofReal (if (false : Bool) = true then (intervalSobolevDensity (-0) 0 4 (L g))⁻¹
      else intervalSobolevDensity (-0) 0 4 (L g))) = _
  rw [integral_withDensity_eq_integral_toReal_smul hρ (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integral_congr_ae hpt

/-- The Riesz vector of the pairing with a character times a profile of the log norm: its
inner product with any vector of `W` is the (convergent) unweighted pairing, and its squared norm
is `c ∫ |R|² (1 + τ²)⁻²`. -/
theorem lineFour_riesz (η : PontryaginDual C𝔽) (R : ℝ → ℂ) (hR : Measurable R)
    (hRi : Integrable (fun τ ↦ ‖R τ‖ ^ 2 * ((1 + τ ^ 2) ^ 2)⁻¹)) :
    ∃ r : W₄, ‖r‖ = Real.sqrt ((lineTwoScalar F : ℝ) * ∫ τ, ‖R τ‖ ^ 2 * ((1 + τ ^ 2) ^ 2)⁻¹) ∧
      ∀ v : W₄, Integrable (fun g ↦ v g * ((η g : ℂ) * R (L g))) μ𝔽 ∧
        ⟪r, v⟫_ℂ = ∫ g, v g * ((η g : ℂ) * R (L g)) ∂μ𝔽 := by
  let U : ℝ → ℂ := fun τ ↦ star (R τ) * ((((1 + τ ^ 2) ^ 2)⁻¹ : ℝ) : ℂ)
  have hU : Measurable U := (continuous_star.measurable.comp hR).mul (by fun_prop)
  have hpt (τ : ℝ) : ‖U τ‖ ^ 2 * (1 + τ ^ 2) ^ 2 = ‖R τ‖ ^ 2 * ((1 + τ ^ 2) ^ 2)⁻¹ := by
    simp only [U, norm_mul, norm_star, Complex.norm_real,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ ((1 + τ ^ 2) ^ 2)⁻¹)]
    have : (0 : ℝ) < (1 + τ ^ 2) ^ 2 := by positivity
    field_simp
  have hUi : Integrable (fun τ ↦ ‖U τ‖ ^ 2 * (1 + τ ^ 2) ^ 2) := by
    simp_rw [hpt]; exact hRi
  refine ⟨lineFourVec η U hU hUi, ?_, fun v ↦ ?_⟩
  · rw [← Real.sqrt_sq (norm_nonneg (lineFourVec η U hU hUi)), lineFourVec_norm_sq]
    simp_rw [hpt]
  · obtain ⟨hint, hinner⟩ := lineFourVec_inner η U hU hUi v
    have hfun : (fun g ↦ v g * ((η g : ℂ) * (star (U (L g)) * (((1 + L g ^ 2) ^ 2 : ℝ) : ℂ)))) =
        fun g ↦ v g * ((η g : ℂ) * R (L g)) := by
      funext g
      simp only [U, star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_conj]
      have : (1 + L g ^ 2 : ℝ) ≠ 0 := by positivity
      have h' : (1 + (L g : ℂ) ^ 2) ≠ 0 := by exact_mod_cast this
      push_cast
      field_simp
    rw [hfun] at hint hinner
    exact ⟨hint, hinner⟩

/-- Cauchy–Schwarz for the pairing of a vector of `W` with a character times a profile of the
log norm: the pairing converges and is at most `‖v‖ (c ∫ |R|² (1 + τ²)⁻²)^{1/2}`. -/
theorem lineFour_pairing_le (η : PontryaginDual C𝔽) (R : ℝ → ℂ) (hR : Measurable R)
    (hRi : Integrable (fun τ ↦ ‖R τ‖ ^ 2 * ((1 + τ ^ 2) ^ 2)⁻¹)) (v : W₄) :
    Integrable (fun g ↦ v g * ((η g : ℂ) * R (L g))) μ𝔽 ∧
    ‖∫ g, v g * ((η g : ℂ) * R (L g)) ∂μ𝔽‖ ≤
      ‖v‖ * Real.sqrt ((lineTwoScalar F : ℝ) * ∫ τ, ‖R τ‖ ^ 2 * ((1 + τ ^ 2) ^ 2)⁻¹) := by
  obtain ⟨r, hrn, hr⟩ := lineFour_riesz η R hR hRi
  refine ⟨(hr v).1, ?_⟩
  rw [← (hr v).2, ← hrn, mul_comm]
  exact norm_inner_le_norm _ _

/-- `(1 + τ²)⁻²` is integrable. -/
theorem lineFour_integrable_inv_sq : Integrable (fun τ : ℝ ↦ ((1 + τ ^ 2) ^ 2)⁻¹) := by
  refine integrable_inv_one_add_sq.mono' (by fun_prop) (ae_of_all _ fun τ ↦ ?_)
  have h1 : (1 : ℝ) ≤ 1 + τ ^ 2 := by nlinarith [sq_nonneg τ]
  rw [Real.norm_of_nonneg (by positivity)]
  exact inv_anti₀ (by positivity) (by nlinarith)

/-- Every vector of `W` is integrable for the class measure. -/
theorem lineFour_integrable_vec (v : W₄) : Integrable (v : C𝔽 → ℂ) μ𝔽 := by
  have h := (lineFour_pairing_le (1 : PontryaginDual C𝔽) (fun _ ↦ 1) measurable_const
    (by simpa using lineFour_integrable_inv_sq) v).1
  simpa using h


/-- The jet of order `m` at real frequency `t` on the line, as a phase times a power of the
log norm. -/
theorem lineFour_jet_eq (η : PontryaginDual C𝔽) (t : ℝ) (m : ℕ) (g : C𝔽) :
    spectralZeroJet η 0 t m g =
      (η g : ℂ) * Complex.exp (↑(t * L g) * Complex.I) * (L g : ℂ) ^ m := by
  have hp : (0 : ℝ) < ((ideleClassNorm F g).val : ℝ) := NNReal.coe_pos.mpr (Units.zero_lt _)
  change ((η g : ℂ) * (((ideleClassNorm F g).val : ℝ) : ℂ) ^
    ((0 : ℂ) + (t : ℂ) * Complex.I)) * (L g : ℂ) ^ m = _
  rw [zero_add, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hp.ne'),
    ← Complex.ofReal_log hp.le]
  congr 3
  change (logIdeleClassNorm F g : ℂ) * (t * Complex.I) = _
  push_cast
  ring

/-- Pairing a profile vector `conj η · (U ∘ L)` with the jet of `η` of order `m` at `t` gives
`c` times the `m`-th moment of `U` against `e^{itτ}`. -/
theorem lineFour_profile_pairing (η : PontryaginDual C𝔽) (t : ℝ) (m : ℕ) (v : C𝔽 → ℂ)
    (U : ℝ → ℂ) (hU : Measurable U) (hv : v =ᵐ[μ𝔽] fun y ↦ star (η y : ℂ) * U (L y)) :
    ∫ y, v y * spectralZeroJet η 0 t m y ∂μ𝔽 =
      (lineTwoScalar F : ℂ) * ∫ τ, U τ * Complex.exp (↑(t * τ) * Complex.I) * (τ : ℂ) ^ m := by
  have hone (y : C𝔽) : star (η y : ℂ) * (η y : ℂ) = 1 := by
    rw [Complex.star_def, ← Circle.coe_inv_eq_conj, ← Circle.coe_mul, inv_mul_cancel,
      Circle.coe_one]
  calc
    _ = ∫ y, U (L y) * Complex.exp (↑(t * L y) * Complex.I) * (L y : ℂ) ^ m ∂μ𝔽 := by
      refine integral_congr_ae (hv.mono fun y hy ↦ ?_)
      dsimp only at hy ⊢
      rw [hy, lineFour_jet_eq]
      linear_combination (U (L y) * Complex.exp (↑(t * L y) * Complex.I) * (L y : ℂ) ^ m) *
        hone y
    _ = _ := by
      rw [lineTwo_integral_comp_log
        (fun τ ↦ U τ * Complex.exp (↑(t * τ) * Complex.I) * (τ : ℂ) ^ m) (by fun_prop),
        Complex.real_smul]

/-- Orthogonality of the angular components (a copy of the private
`lineTwo_integral_orthogonal` of `Sec4b_LineTwo`). -/
private theorem lineFour_integral_orthogonal {η θ : PontryaginDual C𝔽} (k : (ideleClassNorm F).ker)
    (hk : (η k.val : ℂ) ≠ (θ k.val : ℂ)) (H : ℝ → ℂ) :
    ∫ y, star (η y : ℂ) * H (L y) * (θ y : ℂ) ∂μ𝔽 = 0 := by
  let Fn (y : C𝔽) : ℂ := star (η y : ℂ) * H (L y) * (θ y : ℂ)
  let w : ℂ := star (η k.val : ℂ) * (θ k.val : ℂ)
  have hw : w ≠ 1 := by
    intro h
    apply hk
    have h1 : star (η k.val : ℂ) * (η k.val : ℂ) = 1 := by
      rw [Complex.star_def, ← Circle.coe_inv_eq_conj, ← Circle.coe_mul, inv_mul_cancel,
        Circle.coe_one]
    have hne : star (η k.val : ℂ) ≠ 0 := by
      rw [star_ne_zero]; exact Circle.coe_ne_zero _
    exact (mul_left_cancel₀ hne (h1.trans h.symm))
  have he (y : C𝔽) : Fn (k.val * y) = w * Fn y := by
    simp only [Fn, w, lineTwo_logNorm_mul_ker, map_mul, Circle.coe_mul, star_mul']
    ring
  have hI := integral_mul_left_eq_self (μ := μ𝔽) Fn k.val
  rw [funext he, integral_const_mul] at hI
  change ∫ y, Fn y ∂μ𝔽 = 0
  have h0 : (1 - w) * ∫ y, Fn y ∂μ𝔽 = 0 := by rw [sub_mul, one_mul, hI, sub_self]
  exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hw.symm)

/-- The pairing of a profile vector `conj (χ ω) · (U ∘ L)` with a jet of another component
vanishes, for a basepoint choice. -/
theorem lineFour_pairing_other (χ : PontryaginDual (ideleClassNorm F).ker → PontryaginDual C𝔽)
    (hχ : IsSpectralBasepointChoice χ) {ω ω' : PontryaginDual (ideleClassNorm F).ker}
    (hω : ω' ≠ ω) (t : ℝ) (m : ℕ) (v : C𝔽 → ℂ) (U : ℝ → ℂ)
    (hv : v =ᵐ[μ𝔽] fun y ↦ star ((χ ω) y : ℂ) * U (L y)) :
    ∫ y, v y * spectralZeroJet (χ ω') 0 t m y ∂μ𝔽 = 0 := by
  obtain ⟨k, hk⟩ : ∃ k : (ideleClassNorm F).ker, ω k ≠ ω' k := by
    by_contra! h
    exact hω (ContinuousMonoidHom.ext fun k ↦ (h k).symm)
  have hk' : ((χ ω) k.val : ℂ) ≠ ((χ ω') k.val : ℂ) := by
    rw [show (χ ω) k.val = ω k from DFunLike.congr_fun (hχ ω) k,
      show (χ ω') k.val = ω' k from DFunLike.congr_fun (hχ ω') k]
    exact fun h ↦ hk (Circle.ext h)
  calc ∫ y, v y * spectralZeroJet (χ ω') 0 t m y ∂μ𝔽 =
        ∫ y, star ((χ ω) y : ℂ) * (fun τ ↦ U τ * Complex.exp (↑(t * τ) * Complex.I) *
          (τ : ℂ) ^ m) (L y) * ((χ ω') y : ℂ) ∂μ𝔽 := by
        refine integral_congr_ae (hv.mono fun y hy ↦ ?_)
        dsimp only at hy ⊢
        rw [hy, lineFour_jet_eq]
        ring
    _ = 0 := lineFour_integral_orthogonal k hk' (fun τ ↦ U τ * Complex.exp (↑(t * τ) * Complex.I) *
          (τ : ℂ) ^ m)

/-- A retained jet at width zero and order four has offset zero, order below the Hecke
multiplicity, and order at most one. -/
theorem lineFour_jet_data (χ : PontryaginDual (ideleClassNorm F).ker → PontryaginDual C𝔽) {a : ℝ}
    (l : SpectralStripJetIndex χ a 0 4) :
    l.val.2.1 = 0 ∧ l.val.2.2.2 < (meromorphicOrderAt (continuedCompletedHeckeL (χ l.val.1))
      (((a : ℝ) : ℂ) + ((l.val.2.2.1 : ℝ) : ℂ) * Complex.I)).untop₀.toNat ∧ l.val.2.2.2 ≤ 1 := by
  have hb : l.val.2.1 = 0 := by simpa using (l.mem_strip_order_pos (le_refl (0 : ℝ))).1
  have hi := l.property
  rw [spectralStripMultiplicity_boundary le_rfl (Or.inr hb)] at hi
  obtain ⟨hm, hk⟩ := (lt_spectralBoundaryMultiplicity _ _ _).mp hi
  refine ⟨hb, ?_, ?_⟩
  · simpa only [hb, add_zero] using hm
  · by_contra hn
    push Not at hn
    have h2 : (2 : ℝ) ≤ l.val.2.2.2 := by exact_mod_cast hn
    linarith

/-- The pairing of a vector of `W` with a retained jet is its coordinate, at width zero and
order four. -/
theorem lineFour_functional_apply (a : ℝ) (hα : (0 : ℝ) ≤ 0) (hI : (-0 : ℝ) ≤ 0) (hs : (0 : ℝ) ≤ 4)
    (χ : PontryaginDual (ideleClassNorm F).ker → PontryaginDual C𝔽)
    (l : SpectralStripJetIndex χ a 0 4) (Λ : StrongDual ℂ (spectralSobolevQuotient F a hI hs))
    (hΛ : spectralSobolevDualEmbedding F a hI hs Λ =
      (spectralStripJet_memLp χ hα hs l).toLp
        (spectralZeroJet (χ l.val.1) l.val.2.1 l.val.2.2.1 l.val.2.2.2)) (y : W₄) :
    Λ ((globalThetaSobolev F a hI hs).mkQ y) =
      ∫ g, y g * spectralZeroJet (χ l.val.1) 0 l.val.2.2.1 l.val.2.2.2 g ∂μ𝔽 := by
  have h1 : Λ ((globalThetaSobolev F a hI hs).mkQ y) =
      spectralSobolevPairing y (spectralSobolevDualEmbedding F a hI hs Λ) :=
    (spectralSobolevPairing_dual hI hs (Λ.comp (globalThetaSobolev F a hI hs).mkQL) y).2
  have hl0 := (lineFour_jet_data χ l).1
  rw [h1, hΛ, spectralSobolevPairing]
  have hrep : ((spectralStripJet_memLp χ hα hs l).toLp _ : C𝔽 → ℂ) =ᵐ[μ𝔽]
      spectralZeroJet (χ l.val.1) l.val.2.1 l.val.2.2.1 l.val.2.2.2 :=
    (lineTwo_dual_ac (F := F) 0 4).ae_le (spectralStripJet_memLp χ hα hs l).coeFn_toLp
  refine integral_congr_ae (hrep.mono fun g hg ↦ ?_)
  dsimp only
  rw [hg, hl0]

/-- `logNorm` turns products into sums. -/
theorem lineFour_logNorm_mul (x y : C𝔽) : L (x * y) = L x + L y := by
  have hx : (0 : ℝ) < ((ideleClassNorm F x).val : ℝ) := NNReal.coe_pos.mpr (Units.zero_lt _)
  have hy : (0 : ℝ) < ((ideleClassNorm F y).val : ℝ) := NNReal.coe_pos.mpr (Units.zero_lt _)
  change Real.log ((ideleClassNorm F (x * y)).val : ℝ) =
    Real.log ((ideleClassNorm F x).val : ℝ) + Real.log ((ideleClassNorm F y).val : ℝ)
  rw [map_mul, Units.val_mul, NNReal.coe_mul, Real.log_mul hx.ne' hy.ne']

/-- Convolution by the test multiplies the Mellin transform on the line of any vector of `W` by
the Mellin transform of the test (Fubini). -/
theorem lineFour_conv (hI : (-0 : ℝ) ≤ 0) (hs : (0 : ℝ) ≤ 4) (φ : BruhatCompactSupport C𝔽)
    (ψ : PontryaginDual C𝔽) (ξ : ℝ) (v : W₄) :
    ∫ y, (hardySobolevTestAction μ𝔽 (continuousIdeleClassNorm F) (-0) 0 4 hI hs φ v) y *
        ((ψ y : ℂ) * Complex.exp (↑(ξ * L y) * Complex.I)) ∂μ𝔽 =
      lineMellin ψ φ ξ * ∫ y, v y * ((ψ y : ℂ) * Complex.exp (↑(ξ * L y) * Complex.I)) ∂μ𝔽 := by
  have : (μ𝔽).Regular := (ideleClassTamagawaMeasure_isWeil F).2.1
  let e : C𝔽 → ℂ := fun y ↦ (ψ y : ℂ) * Complex.exp (↑(ξ * L y) * Complex.I)
  have he (y z : C𝔽) : e (y * z) = e y * e z := by
    simp only [e, map_mul, Circle.coe_mul, lineFour_logNorm_mul]
    rw [mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]
    ring
  have he1 (y : C𝔽) : ‖e y‖ = 1 := by
    simp only [e, norm_mul, Circle.norm_coe, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hec : Continuous e :=
    (continuous_subtype_val.comp ψ.continuous).mul (by
      have := lineTwo_continuous_logNorm (F := F)
      fun_prop)
  have hφc : Continuous φ.val :=
    continuous_of_bruhatSmooth ((mem_bruhatSmoothSubmodule_iff _).mp φ.property.1)
  have hφi : Integrable φ.val μ𝔽 := hφc.integrable_of_hasCompactSupport φ.property.2
  have hvi := lineFour_integrable_vec v
  have hφe : Integrable (fun y ↦ φ.val y * e y) μ𝔽 :=
    hφi.norm.mono' (hφc.mul hec).aestronglyMeasurable
      (ae_of_all _ fun y ↦ by rw [norm_mul, he1, mul_one])
  have hve : Integrable (fun y ↦ (v : C𝔽 → ℂ) y * e y) μ𝔽 :=
    hvi.norm.mono' (hvi.1.mul hec.aestronglyMeasurable)
      (ae_of_all _ fun y ↦ by rw [norm_mul, he1, mul_one])
  have hA := hardySobolevTestAction_apply (ideleClassTamagawaMeasure F) (continuousIdeleClassNorm F)
    (-0) 0 4 hI hs φ v
  have hconv (x : C𝔽) : lcaConvolution μ𝔽 (fun y ↦ φ.val y * e y) (fun y ↦ (v : C𝔽 → ℂ) y * e y) x =
      lcaConvolution μ𝔽 φ.val v x * e x := by
    unfold lcaConvolution
    rw [← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    have h2 : e x = e y * e (y⁻¹ * x) := by rw [← he, mul_inv_cancel_left]
    rw [h2]
    ring
  calc ∫ y, (hardySobolevTestAction μ𝔽 (continuousIdeleClassNorm F) (-0) 0 4 hI hs φ v) y * e y ∂μ𝔽
      = ∫ y, lcaConvolution μ𝔽 (fun y ↦ φ.val y * e y) (fun y ↦ (v : C𝔽 → ℂ) y * e y) y ∂μ𝔽 := by
        refine integral_congr_ae (hA.mono fun y hy ↦ ?_)
        exact (congrArg (· * e y) hy).trans (hconv y).symm
    _ = (∫ y, φ.val y * e y ∂μ𝔽) * ∫ y, (v : C𝔽 → ℂ) y * e y ∂μ𝔽 :=
        integral_lcaConvolution μ𝔽 hφe hve
    _ = _ := by
        congr 1
        unfold lineMellin
        refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
        simp only [e, lineTwo_twist_line]

end Adelic

section Core

attribute [local instance] instIdeleClassMeasurableSpaceSec1 instIdeleClassBorelSpaceSec1
  instIdeleClassT2Sec1 instIdeleClassLocallyCompactSec1 instIdeleClassSecondCountableSec1
  instIdeleClassHaarMeasureSec1

variable {F : Type*} [Field F] [NumberField F]

local notation "C𝔽" => IdeleClassGroup (𝓞 F) F
local notation "μ𝔽" => ideleClassTamagawaMeasure F
local notation "L" => logIdeleClassNorm F

/-- The derivative of the Mellin transform of the test on the line is bounded and Lipschitz,
with constants that do not depend on the character. -/
theorem lineFour_mellin_bounds (φ : BruhatCompactSupport C𝔽) :
    ∃ B₁ B₂ : ℝ, 0 ≤ B₁ ∧ 0 ≤ B₂ ∧ ∀ ψ : PontryaginDual C𝔽,
      Differentiable ℝ (lineMellin ψ φ) ∧ (∀ ξ, ‖deriv (lineMellin ψ φ) ξ‖ ≤ B₁) ∧
      ∀ a b, ‖deriv (lineMellin ψ φ) a - deriv (lineMellin ψ φ) b‖ ≤ B₂ * |a - b| := by
  refine ⟨∫ g, ‖φ.val g‖ * |L g| ∂μ𝔽, ∫ g, ‖φ.val g‖ * L g ^ 2 ∂μ𝔽,
    integral_nonneg fun _ ↦ by positivity, integral_nonneg fun _ ↦ by positivity, fun ψ ↦ ?_⟩
  obtain ⟨hd, hq⟩ := spectralStripTest_mellin_iteratedDeriv ψ φ
  let 𝓜 : ℂ → ℂ := fun w ↦ ∫ g : C𝔽, φ.val g * ideleClassNormTwist ψ w g ∂μ𝔽
  have hD (u : ℝ) : HasDerivAt (lineMellin ψ φ) (deriv 𝓜 ((u : ℂ) * Complex.I) * Complex.I) u := by
    have h1 : HasDerivAt (fun w : ℂ ↦ 𝓜 (w * Complex.I))
        (deriv 𝓜 ((u : ℂ) * Complex.I) * Complex.I) (u : ℂ) := by
      have h2 : HasDerivAt (fun w : ℂ ↦ w * Complex.I) Complex.I (u : ℂ) := by
        simpa using (hasDerivAt_id (u : ℂ)).mul_const Complex.I
      exact (hd ((u : ℂ) * Complex.I)).hasDerivAt.comp (u : ℂ) h2
    exact h1.comp_ofReal
  have hderiv : deriv (lineMellin ψ φ) = fun u : ℝ ↦ deriv 𝓜 ((u : ℂ) * Complex.I) * Complex.I :=
    funext fun u ↦ (hD u).deriv
  have hd2 : Differentiable ℂ (deriv 𝓜) := (hd.contDiff (n := 2)).differentiable_deriv_two
  have hD2 (u : ℝ) : HasDerivAt (deriv (lineMellin ψ φ))
      (deriv (deriv 𝓜) ((u : ℂ) * Complex.I) * Complex.I * Complex.I) u := by
    rw [hderiv]
    have h1 : HasDerivAt (fun w : ℂ ↦ deriv 𝓜 (w * Complex.I))
        (deriv (deriv 𝓜) ((u : ℂ) * Complex.I) * Complex.I) (u : ℂ) := by
      have h2 : HasDerivAt (fun w : ℂ ↦ w * Complex.I) Complex.I (u : ℂ) := by
        simpa using (hasDerivAt_id (u : ℂ)).mul_const Complex.I
      exact (hd2 ((u : ℂ) * Complex.I)).hasDerivAt.comp (u : ℂ) h2
    exact h1.comp_ofReal.mul_const Complex.I
  have hnorm (q : ℕ) (u : ℝ) :
      ‖iteratedDeriv q 𝓜 ((u : ℂ) * Complex.I)‖ ≤ ∫ g, ‖φ.val g‖ * |L g| ^ q ∂μ𝔽 := by
    rw [hq q]
    refine (norm_integral_le_integral_norm _).trans (le_of_eq (integral_congr_ae
      (ae_of_all _ fun g ↦ ?_)))
    simp only [norm_mul, lineTwo_twist_line, Circle.norm_coe, Complex.norm_exp_ofReal_mul_I,
      norm_pow, Complex.norm_real, Real.norm_eq_abs, mul_one]
  refine ⟨fun u ↦ (hD u).differentiableAt, fun ξ ↦ ?_, fun a b ↦ ?_⟩
  · rw [hderiv]
    dsimp only
    rw [norm_mul, Complex.norm_I, mul_one, ← iteratedDeriv_one]
    simpa using hnorm 1 ξ
  · have hb (u : ℝ) : ‖deriv (deriv (lineMellin ψ φ)) u‖ ≤ ∫ g, ‖φ.val g‖ * L g ^ 2 ∂μ𝔽 := by
      rw [(hD2 u).deriv, norm_mul, norm_mul, Complex.norm_I, mul_one, mul_one]
      have h2 : deriv (deriv 𝓜) = iteratedDeriv 2 𝓜 := by
        rw [iteratedDeriv_succ, iteratedDeriv_one]
      rw [h2]
      simpa [sq_abs] using hnorm 2 u
    have := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
      (fun u _ ↦ (hD2 u).differentiableAt) (fun u _ ↦ hb u) (mem_univ b) (mem_univ a)
    rwa [Real.norm_eq_abs] at this

/-- A Markushevich basis separates the points of the quotient (a copy of the private
`lineTwo_eq_of_coords` of `Sec4b_LineTwo`). -/
private theorem lineFour_eq_of_coords {J Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℂ Q]
    (basis : J → Q) (coords : J → StrongDual ℂ Q) (h : IsSpectralMarkushevichBasis basis coords)
    {v w : Q} (heq : ∀ j, coords j v = coords j w) : v = w := by
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
  have hall : ContinuousLinearMap.apply ℂ ℂ v = ContinuousLinearMap.apply ℂ ℂ w := by
    apply ContinuousLinearMap.ext_on h.2.2.2
    rintro _ ⟨j, rfl⟩
    exact heq j
  exact fun ℓ ↦ DFunLike.congr_fun hall ℓ


/-- A jet functional composed with the quotient map, applied to a vector. -/
theorem lineFour_comp_mkQL_apply (a : ℝ) {α s : ℝ} (hI : -α ≤ α) (hs : 0 ≤ s)
    (Λ : StrongDual ℂ (spectralSobolevQuotient F a hI hs))
    (v : CompactIntervalSobolev μ𝔽 (logIdeleClassNorm F) (-α) α s) :
    (Λ.comp (globalThetaSobolev F a hI hs).mkQL) v = Λ ((globalThetaSobolev F a hI hs).mkQ v) :=
  rfl

/-- A lower bound for the norm of a jet functional composed with the quotient map, from one
vector. -/
theorem lineFour_comp_norm_ge (a : ℝ) {α s : ℝ} (hI : -α ≤ α) (hs : 0 ≤ s)
    (Λ : StrongDual ℂ (spectralSobolevQuotient F a hI hs))
    (v : CompactIntervalSobolev μ𝔽 (logIdeleClassNorm F) (-α) α s) {A : ℝ} (hA : 0 ≤ A)
    (hv : ‖v‖ = Real.sqrt A) (hΛ : Λ ((globalThetaSobolev F a hI hs).mkQ v) = (A : ℂ)) :
    Real.sqrt A ≤ ‖Λ.comp (globalThetaSobolev F a hI hs).mkQL‖ := by
  have h := (Λ.comp (globalThetaSobolev F a hI hs).mkQL).le_opNorm v
  rw [lineFour_comp_mkQL_apply a hI hs Λ v, hΛ, Complex.norm_real, Real.norm_of_nonneg hA, hv] at h
  exact lineFour_sqrt_le_of_le hA (norm_nonneg _) h

/-- `lineFour_jet_data` for an arbitrary strip, at `α = 0`, `s = 4`. -/
theorem lineFour_jet_data' (χ : PontryaginDual (ideleClassNorm F).ker → PontryaginDual C𝔽)
    {a α s : ℝ} (l : SpectralStripJetIndex χ a α s) (hα0 : α = 0) (hs4 : s = 4) :
    l.val.2.1 = 0 ∧ l.val.2.2.2 < (meromorphicOrderAt (continuedCompletedHeckeL (χ l.val.1))
      (((a : ℝ) : ℂ) + ((l.val.2.2.1 : ℝ) : ℂ) * Complex.I)).untop₀.toNat ∧ l.val.2.2.2 ≤ 1 := by
  subst hα0
  subst hs4
  exact lineFour_jet_data χ l

/-- At width zero and order four, the functional of an order-zero jet, pulled back to `W`, has
norm at least `(c ∫ (1 + τ²)⁻²)^{1/2}`, the norm of its Riesz vector. -/
theorem lineFour_jet_norm_ge (a : ℝ) {α s : ℝ} (hα : 0 ≤ α) (hI : -α ≤ α) (hs : 0 ≤ s)
    (χ : PontryaginDual (ideleClassNorm F).ker → PontryaginDual C𝔽)
    (l : SpectralStripJetIndex χ a α s) (Λ : StrongDual ℂ (spectralSobolevQuotient F a hI hs))
    (hΛ : spectralSobolevDualEmbedding F a hI hs Λ =
      (spectralStripJet_memLp χ hα hs l).toLp
        (spectralZeroJet (χ l.val.1) l.val.2.1 l.val.2.2.1 l.val.2.2.2))
    (hα0 : α = 0) (hs4 : s = 4) (hl0 : l.val.2.2.2 = 0) :
    Real.sqrt ((lineTwoScalar F : ℝ) * ∫ τ : ℝ, ((1 + τ ^ 2) ^ 2)⁻¹) ≤
      ‖Λ.comp (globalThetaSobolev F a hI hs).mkQL‖ := by
  subst hα0
  subst hs4
  have hc : (0 : ℝ) < lineTwoScalar F := lineTwoScalar_pos
  have hI₀0 : 0 ≤ ∫ τ : ℝ, ((1 + τ ^ 2) ^ 2)⁻¹ :=
    integral_nonneg fun τ ↦ inv_nonneg.mpr (by positivity)
  have hU₀m := (lineFour_riesz_profile_continuous l.val.2.2.1).measurable
  have hU₀i : Integrable (fun τ ↦ ‖Complex.exp (↑(-(l.val.2.2.1 * τ)) * Complex.I) *
      ((((1 + τ ^ 2) ^ 2)⁻¹ : ℝ) : ℂ)‖ ^ 2 * (1 + τ ^ 2) ^ 2) := by
    simp_rw [lineFour_riesz_profile_sq]; exact lineFour_integrable_inv_sq
  refine lineFour_comp_norm_ge a hI hs Λ (lineFourVec (χ l.val.1) _ hU₀m hU₀i)
    (mul_nonneg hc.le hI₀0) ?_ ?_
  · rw [← Real.sqrt_sq (norm_nonneg _), lineFourVec_norm_sq]
    simp_rw [lineFour_riesz_profile_sq]
  · rw [lineFour_functional_apply a hα hI hs χ l Λ hΛ, hl0, lineFour_profile_pairing
      (χ l.val.1) l.val.2.2.1 0 _ _ hU₀m (lineFourVec_ae (χ l.val.1) _ hU₀m hU₀i),
      integral_congr_ae (ae_of_all _ fun τ ↦ lineFour_riesz_profile_mul l.val.2.2.1 τ),
      integral_complex_ofReal]
    push_cast
    ring

/-- The Mellin transform on the line of the output `A(φ) u - M(γ) u` is `(M(ξ) - M(γ))` times
that of `u`, and it is bounded by the norm of the output times the norm of a Riesz vector. -/
theorem lineFour_output_le {α s : ℝ} (hI : -α ≤ α) (hs : 0 ≤ s)
    (φ : BruhatCompactSupport C𝔽) (ψ : PontryaginDual C𝔽) (γ ξ : ℝ)
    (u : CompactIntervalSobolev μ𝔽 (logIdeleClassNorm F) (-α) α s) (hα0 : α = 0) (hs4 : s = 4) :
    ‖(lineMellin ψ φ ξ - lineMellin ψ φ γ) *
        ∫ g, u g * ((ψ g : ℂ) * Complex.exp (↑(ξ * L g) * Complex.I)) ∂μ𝔽‖ ≤
      ‖hardySobolevTestAction μ𝔽 (continuousIdeleClassNorm F) (-α) α s hI hs φ u -
          lineMellin ψ φ γ • u‖ *
        Real.sqrt ((lineTwoScalar F : ℝ) * ∫ τ : ℝ, ((1 + τ ^ 2) ^ 2)⁻¹) := by
  subst hα0
  subst hs4
  have hexp_norm (τ : ℝ) : ‖Complex.exp (↑(ξ * τ) * Complex.I)‖ ^ 2 * ((1 + τ ^ 2) ^ 2)⁻¹ =
      ((1 + τ ^ 2) ^ 2)⁻¹ := by
    rw [Complex.norm_exp_ofReal_mul_I, one_pow, one_mul]
  obtain ⟨r, hrn, hr⟩ := lineFour_riesz ψ (fun τ ↦ Complex.exp (↑(ξ * τ) * Complex.I))
    (lineFour_exp_continuous ξ).measurable (by simp_rw [hexp_norm]; exact lineFour_integrable_inv_sq)
  simp_rw [hexp_norm] at hrn
  beta_reduce at hr
  have hAuex : ∃ Au : CompactIntervalSobolev μ𝔽 (logIdeleClassNorm F) (-0) 0 4,
      Au = hardySobolevTestAction μ𝔽 (continuousIdeleClassNorm F) (-0) 0 4 hI hs φ u := ⟨_, rfl⟩
  obtain ⟨Au, hAudef⟩ := hAuex
  have hconv : ∫ g, Au g * ((ψ g : ℂ) * Complex.exp (↑(ξ * L g) * Complex.I)) ∂μ𝔽 =
      lineMellin ψ φ ξ * ∫ g, u g * ((ψ g : ℂ) * Complex.exp (↑(ξ * L g) * Complex.I)) ∂μ𝔽 := by
    rw [hAudef]; exact lineFour_conv hI hs φ ψ ξ u
  have hY : ⟪r, Au - lineMellin ψ φ γ • u⟫_ℂ = (lineMellin ψ φ ξ - lineMellin ψ φ γ) *
      ∫ g, u g * ((ψ g : ℂ) * Complex.exp (↑(ξ * L g) * Complex.I)) ∂μ𝔽 := by
    rw [inner_sub_right, inner_smul_right, (hr Au).2, (hr u).2, hconv]
    ring
  have hn : ‖Au - lineMellin ψ φ γ • u‖ =
      ‖hardySobolevTestAction μ𝔽 (continuousIdeleClassNorm F) (-0) 0 4 hI hs φ u -
        lineMellin ψ φ γ • u‖ := by rw [hAudef]
  rw [← hY, ← hn, ← hrn, mul_comm]
  exact norm_inner_le_norm _ _

/-- The competitor. For simple zeros `γ < γ'` of one angular type, isolated from the other zeros
of that type by `D`, with `γ' - γ ≤ 1`, the isometric lift of the basis vector at `γ` has norm at
most `K / (γ' - γ)`. The lift has minimum norm among all lifts, and
`conj (χ ω) · (U ∘ L)`, where the angular transform of `U` is
`(1 - (ξ - γ) / h) β(ξ - γ)` divided by `c` for a fixed bump `β`, is one. -/
theorem lineFour_lift_le (a : ℝ) {α s : ℝ} (hα : 0 ≤ α) (hI : -α ≤ α) (hs : 0 ≤ s)
    (χ : PontryaginDual (ideleClassNorm F).ker → PontryaginDual C𝔽)
    (hχ : IsSpectralBasepointChoice χ)
    (x : SpectralStripJetIndex χ a α s → spectralSobolevQuotient F a hI hs)
    (f : SpectralStripJetIndex χ a α s → StrongDual ℂ (spectralSobolevQuotient F a hI hs))
    (hb : IsSpectralMarkushevichBasis x f ∧ ∀ j, spectralSobolevDualEmbedding F a hI hs (f j) =
      (spectralStripJet_memLp χ hα hs j).toLp
        (spectralZeroJet (χ j.val.1) j.val.2.1 j.val.2.2.1 j.val.2.2.2))
    (hα0 : α = 0) (hs4 : s = 4) {D : ℝ} (hD : 0 < D) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ j j' : SpectralStripJetIndex χ a α s, j'.val.1 = j.val.1 →
      j.val.2.2.1 < j'.val.2.2.1 →
      (meromorphicOrderAt (continuedCompletedHeckeL (χ j.val.1))
        (((a : ℝ) : ℂ) + ((j.val.2.2.1 : ℝ) : ℂ) * Complex.I)).untop₀.toNat = 1 →
      (meromorphicOrderAt (continuedCompletedHeckeL (χ j.val.1))
        (((a : ℝ) : ℂ) + ((j'.val.2.2.1 : ℝ) : ℂ) * Complex.I)).untop₀.toNat = 1 →
      (∀ t : ℝ, 0 < (meromorphicOrderAt (continuedCompletedHeckeL (χ j.val.1))
          (((a : ℝ) : ℂ) + ((t : ℝ) : ℂ) * Complex.I)).untop₀.toNat →
        t ≠ j.val.2.2.1 → t ≠ j'.val.2.2.1 → D ≤ |t - j.val.2.2.1|) →
      j'.val.2.2.1 - j.val.2.2.1 ≤ 1 →
      ‖((globalThetaSobolev F a hI hs).quotientEquivOrthogonal (x j)).val‖ ≤
        K / (j'.val.2.2.1 - j.val.2.2.1) := by
  subst hα0
  subst hs4
  classical
  have hc : (0 : ℝ) < lineTwoScalar F := lineTwoScalar_pos
  -- A fixed bump, equal to one near zero and supported in `|t| ≤ D / 2`.
  let β : ContDiffBump (0 : ℝ) := ⟨D / 4, D / 2, by positivity, by linarith⟩
  let b0 : ℝ → ℂ := fun t ↦ ((β t : ℝ) : ℂ)
  let b1 : ℝ → ℂ := fun t ↦ (t : ℂ) * b0 t
  have hb0s : ContDiff ℝ (⊤ : ℕ∞) b0 := Complex.ofRealCLM.contDiff.comp β.contDiff
  have hb0c : HasCompactSupport b0 := β.hasCompactSupport.comp_left Complex.ofReal_zero
  have hb1s : ContDiff ℝ (⊤ : ℕ∞) b1 := Complex.ofRealCLM.contDiff.mul hb0s
  have hb1c : HasCompactSupport b1 := hb0c.mul_left
  have hb0i := lineFour_integrable hb0s hb0c
  have hb1i := lineFour_integrable hb1s hb1c
  obtain ⟨K0, hK0⟩ := lineFourProfile_decay hb0s hb0c
  obtain ⟨K1, hK1⟩ := lineFourProfile_decay hb1s hb1c
  let Q : ℝ → ℝ := fun τ ↦ ‖lineFourProfile b0 τ‖ + ‖lineFourProfile b1 τ‖
  have hQc : Continuous Q :=
    (lineFourProfile_continuous hb0i).norm.add (lineFourProfile_continuous hb1i).norm
  have hQi : Integrable (fun τ ↦ Q τ ^ 2 * (1 + τ ^ 2) ^ 2) := by
    refine (integrable_inv_one_add_sq.const_mul ((K0 + K1) ^ 2)).mono' (by fun_prop)
      (ae_of_all _ fun τ ↦ ?_)
    have hP : 0 < (1 + τ ^ 2) := by positivity
    have h1 : Q τ * (1 + τ ^ 2) ^ 2 ≤ K0 + K1 := by
      have := hK0 τ
      have := hK1 τ
      simp only [Q, add_mul]
      linarith
    have h2 : (Q τ * (1 + τ ^ 2) ^ 2) ^ 2 ≤ (K0 + K1) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    have h3 : (1 : ℝ) ≤ 1 + τ ^ 2 := by nlinarith [sq_nonneg τ]
    rw [Real.norm_of_nonneg (by positivity), ← div_eq_mul_inv, le_div_iff₀ hP]
    calc Q τ ^ 2 * (1 + τ ^ 2) ^ 2 * (1 + τ ^ 2) ≤
          Q τ ^ 2 * (1 + τ ^ 2) ^ 2 * (1 + τ ^ 2) ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          nlinarith
      _ = (Q τ * (1 + τ ^ 2) ^ 2) ^ 2 := by ring
      _ ≤ _ := h2
  have hEex : ∃ E : ℝ, E = ∫ τ, Q τ ^ 2 * (1 + τ ^ 2) ^ 2 := ⟨_, rfl⟩
  obtain ⟨E, hEdef⟩ := hEex
  have hE : 0 ≤ E := by
    rw [hEdef]
    exact integral_nonneg fun τ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hb00 : b0 0 = 1 := by
    simp only [b0]
    rw [β.one_of_mem_closedBall (Metric.mem_closedBall_self β.rIn_pos.le)]
    simp
  have hfar (r : ℂ) (y : ℝ) (hy : D ≤ |y|) :
      (fun t ↦ b0 t - r * b1 t) y = 0 ∧ deriv (fun t ↦ b0 t - r * b1 t) y = 0 := by
    have hsupp : Function.support (fun t ↦ b0 t - r * b1 t) ⊆ Metric.ball 0 (D / 2) := by
      intro t ht
      by_contra hn
      apply ht
      have h1 : t ∉ Function.support β := by rw [β.support_eq]; exact hn
      have h2 : β t = 0 := Function.notMem_support.mp h1
      simp [b0, b1, h2]
    have hts : tsupport (fun t ↦ b0 t - r * b1 t) ⊆ Metric.closedBall 0 (D / 2) :=
      (closure_mono hsupp).trans Metric.closure_ball_subset_closedBall
    have hny : y ∉ tsupport (fun t ↦ b0 t - r * b1 t) := by
      intro hy'
      have h1 := hts hy'
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at h1
      linarith
    refine ⟨image_eq_zero_of_notMem_tsupport (f := fun t ↦ b0 t - r * b1 t) hny, ?_⟩
    by_contra hd
    exact hny (support_deriv_subset hd)
  have hcoord (l : SpectralStripJetIndex χ a 0 4)
      (y : CompactIntervalSobolev μ𝔽 (logIdeleClassNorm F) (-0) 0 4) :
      f l ((globalThetaSobolev F a hI hs).mkQ y) =
        ∫ g, y g * spectralZeroJet (χ l.val.1) 0 l.val.2.2.1 l.val.2.2.2 g ∂μ𝔽 :=
    lineFour_functional_apply a hα hI hs χ l (f l) (hb.2 l) y
  refine ⟨Real.sqrt (E / (lineTwoScalar F : ℝ)), Real.sqrt_nonneg _, ?_⟩
  intro j j' hsame hlt hj1 hj'1 hiso hh1
  have hh : 0 < j'.val.2.2.1 - j.val.2.2.1 := sub_pos.mpr hlt
  obtain ⟨hj0, hjm, -⟩ := lineFour_jet_data χ j
  obtain ⟨hj'0, hj'm, -⟩ := lineFour_jet_data χ j'
  have hjm0 : j.val.2.2.2 = 0 := by rw [hj1] at hjm; omega
  have hj'm0 : j'.val.2.2.2 = 0 := by rw [hsame, hj'1] at hj'm; omega
  have hjj' : j ≠ j' := fun h ↦ hlt.ne (by rw [h])
  let gh : ℝ → ℂ := fun t ↦ b0 t - (((j'.val.2.2.1 - j.val.2.2.1)⁻¹ : ℝ) : ℂ) * b1 t
  have hghs : ContDiff ℝ (⊤ : ℕ∞) gh := hb0s.sub (contDiff_const.mul hb1s)
  have hghc : HasCompactSupport gh := hb0c.sub hb1c.mul_left
  have hghi := lineFour_integrable hghs hghc
  let U : ℝ → ℂ := fun τ ↦ (((lineTwoScalar F : ℝ)⁻¹ : ℝ) : ℂ) *
    (Complex.exp (↑(-(j.val.2.2.1 * τ)) * Complex.I) * lineFourProfile gh τ)
  have hUc : Continuous U :=
    lineFour_modulated_continuous _ j.val.2.2.1 (lineFourProfile_continuous hghi)
  have hUm : Measurable U := hUc.measurable
  have hUle (τ : ℝ) : ‖U τ‖ ≤ (lineTwoScalar F : ℝ)⁻¹ * (j'.val.2.2.1 - j.val.2.2.1)⁻¹ * Q τ := by
    have h1 := lineFour_competitor_norm_le hc hh hh1 (-(j.val.2.2.1 * τ)) (lineFourProfile b0 τ)
      (lineFourProfile b1 τ)
    have h2 : U τ = (((lineTwoScalar F : ℝ)⁻¹ : ℝ) : ℂ) * (Complex.exp (↑(-(j.val.2.2.1 * τ)) * Complex.I) *
        (lineFourProfile b0 τ - (((j'.val.2.2.1 - j.val.2.2.1)⁻¹ : ℝ) : ℂ) * lineFourProfile b1 τ)) := by
      simp only [U]
      rw [lineFourProfile_sub_mul hb0i hb1i]
    rw [h2]
    exact h1
  have hUpt (τ : ℝ) : ‖U τ‖ ^ 2 * (1 + τ ^ 2) ^ 2 ≤
      ((lineTwoScalar F : ℝ)⁻¹ * (j'.val.2.2.1 - j.val.2.2.1)⁻¹) ^ 2 * (Q τ ^ 2 * (1 + τ ^ 2) ^ 2) :=
    lineFour_sq_weight_le (norm_nonneg _) (hUle τ) (by positivity)
  have hUi : Integrable (fun τ ↦ ‖U τ‖ ^ 2 * (1 + τ ^ 2) ^ 2) :=
    (hQi.const_mul _).mono' (lineFour_weighted_continuous hUc).aestronglyMeasurable
      (ae_of_all _ fun τ ↦ by
        rw [Real.norm_of_nonneg (by positivity)]; exact hUpt τ)
  have hwn : ‖lineFourVec (χ j.val.1) U hUm hUi‖ ≤
      Real.sqrt (E / (lineTwoScalar F : ℝ)) / (j'.val.2.2.1 - j.val.2.2.1) := by
    refine lineFour_le_of_sq_le (norm_nonneg _) (div_nonneg (Real.sqrt_nonneg _) hh.le) ?_
    rw [lineFourVec_norm_sq, ← lineFour_competitor_arith hc hh hE, hEdef,
      ← integral_const_mul (((lineTwoScalar F : ℝ)⁻¹ * (j'.val.2.2.1 - j.val.2.2.1)⁻¹) ^ 2)]
    exact mul_le_mul_of_nonneg_left (integral_mono hUi (hQi.const_mul _) hUpt) hc.le
  have hp0 (y : ℝ) : ∫ τ, lineFourProfile gh τ * Complex.exp (↑(y * τ) * Complex.I) *
      (τ : ℂ) ^ 0 = gh y := by
    simp only [pow_zero, mul_one]
    exact lineFourProfile_inversion hghs hghc y
  have hp1 (y : ℝ) : ∫ τ, lineFourProfile gh τ * Complex.exp (↑(y * τ) * Complex.I) *
      (τ : ℂ) ^ 1 = -Complex.I * deriv gh y := by
    simp only [pow_one]
    exact lineFourProfile_moment hghs hghc y
  have hq : (globalThetaSobolev F a hI hs).mkQ (lineFourVec (χ j.val.1) U hUm hUi) = x j := by
    refine lineFour_eq_of_coords x f hb.1 fun l ↦ ?_
    obtain ⟨hl0, hlm, hl1⟩ := lineFour_jet_data χ l
    rw [hcoord l]
    by_cases hlsame : l.val.1 = j.val.1
    · have hlm' := hlm
      rw [hlsame] at hlm'
      rw [hlsame, lineFour_profile_pairing (χ j.val.1) _ _ _ U hUm (lineFourVec_ae (χ j.val.1) U hUm hUi),
        lineFour_shift_pairing hc.ne']
      by_cases ht : l.val.2.2.1 = j.val.2.2.1
      · have hlm0 : l.val.2.2.2 = 0 := by rw [ht, hj1] at hlm'; omega
        have hlj : l = j := Subtype.ext (Prod.ext hlsame (Prod.ext (hl0.trans hj0.symm)
          (Prod.ext ht (hlm0.trans hjm0.symm))))
        rw [hlm0, hp0, ht, sub_self, hlj, hb.1.1 j]
        change b0 0 - (((j'.val.2.2.1 - j.val.2.2.1)⁻¹ : ℝ) : ℂ) * (((0 : ℝ) : ℂ) * b0 0) = 1
        rw [(lineFour_competitor_values hh _ (b0 0)).1, hb00]
      · by_cases ht' : l.val.2.2.1 = j'.val.2.2.1
        · have hlm0 : l.val.2.2.2 = 0 := by rw [ht', hj'1] at hlm'; omega
          have hlj : l = j' := Subtype.ext (Prod.ext (hlsame.trans hsame.symm)
            (Prod.ext (hl0.trans hj'0.symm) (Prod.ext ht' (hlm0.trans hj'm0.symm))))
          rw [hlm0, hp0, ht', hlj, hb.1.2.1 j j' hjj']
          change b0 (j'.val.2.2.1 - j.val.2.2.1) - (((j'.val.2.2.1 - j.val.2.2.1)⁻¹ : ℝ) : ℂ) *
            (((j'.val.2.2.1 - j.val.2.2.1 : ℝ) : ℂ) * b0 (j'.val.2.2.1 - j.val.2.2.1)) = 0
          exact (lineFour_competitor_values hh 0 _).2
        · have hpos : 0 < (meromorphicOrderAt (continuedCompletedHeckeL (χ j.val.1))
              (((a : ℝ) : ℂ) + ((l.val.2.2.1 : ℝ) : ℂ) * Complex.I)).untop₀.toNat := by omega
          have hD' := hiso l.val.2.2.1 hpos ht ht'
          obtain ⟨hz0, hz1⟩ := hfar (((j'.val.2.2.1 - j.val.2.2.1)⁻¹ : ℝ) : ℂ) (l.val.2.2.1 - j.val.2.2.1) hD'
          have hne : j ≠ l := fun h ↦ ht (by rw [← h])
          rw [hb.1.2.1 j l hne]
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hl1 with h0 | h0
          · rw [h0, hp0]; exact hz0
          · rw [h0, hp1, hz1, mul_zero]
    · have hne : j ≠ l := fun h ↦ hlsame (by rw [← h])
      rw [lineFour_pairing_other χ hχ hlsame _ _ _ U (lineFourVec_ae (χ j.val.1) U hUm hUi),
        hb.1.2.1 j l hne]
  calc ‖((globalThetaSobolev F a hI hs).quotientEquivOrthogonal (x j)).val‖ = ‖x j‖ :=
        (globalThetaSobolev F a hI hs).quotientEquivOrthogonal.norm_map (x j)
    _ = ‖(globalThetaSobolev F a hI hs).mkQ (lineFourVec (χ j.val.1) U hUm hUi)‖ := by rw [hq]
    _ ≤ ‖lineFourVec (χ j.val.1) U hUm hUi‖ := Submodule.Quotient.norm_mk_le _ _
    _ ≤ _ := hwn

/-- The three-point estimate. For simple zeros `γ < γ' = γ + h` of one angular type, the Mellin
transform `F` of the lift `u` of the basis vector at `γ` has `F(γ) = 1` and `F(γ') = 0`, and for
`h ≤ δ ≤ 1`, `|F(γ - δ) - (1 + δ / h)| ≤ ‖u‖ (c ∫ |R|² (1 + τ²)⁻²)^{1/2}` for the three-point
profile `R`; with `‖u‖ ≤ K / h` this is at most `K (32 π c)^{1/2} δ^{3/2} / h`. -/
theorem lineFour_three_point (a : ℝ) {α s : ℝ} (hα : 0 ≤ α) (hI : -α ≤ α) (hs : 0 ≤ s)
    (χ : PontryaginDual (ideleClassNorm F).ker → PontryaginDual C𝔽)
    (x : SpectralStripJetIndex χ a α s → spectralSobolevQuotient F a hI hs)
    (f : SpectralStripJetIndex χ a α s → StrongDual ℂ (spectralSobolevQuotient F a hI hs))
    (hb : IsSpectralMarkushevichBasis x f ∧ ∀ j, spectralSobolevDualEmbedding F a hI hs (f j) =
      (spectralStripJet_memLp χ hα hs j).toLp
        (spectralZeroJet (χ j.val.1) j.val.2.1 j.val.2.2.1 j.val.2.2.2))
    (hα0 : α = 0) (hs4 : s = 4) (j j' : SpectralStripJetIndex χ a α s)
    (hsame : j'.val.1 = j.val.1) (hlt : j.val.2.2.1 < j'.val.2.2.1)
    (hj1 : (meromorphicOrderAt (continuedCompletedHeckeL (χ j.val.1))
        (((a : ℝ) : ℂ) + ((j.val.2.2.1 : ℝ) : ℂ) * Complex.I)).untop₀.toNat = 1)
    (hj'1 : (meromorphicOrderAt (continuedCompletedHeckeL (χ j.val.1))
        (((a : ℝ) : ℂ) + ((j'.val.2.2.1 : ℝ) : ℂ) * Complex.I)).untop₀.toNat = 1) {K : ℝ}
    (hK : j'.val.2.2.1 - j.val.2.2.1 ≤ 1 →
      ‖((globalThetaSobolev F a hI hs).quotientEquivOrthogonal (x j)).val‖ ≤ K / (j'.val.2.2.1 - j.val.2.2.1))
    (δ : ℝ) (hhδ : j'.val.2.2.1 - j.val.2.2.1 ≤ δ) (hδ1 : δ ≤ 1) :
    ‖(∫ g, ((globalThetaSobolev F a hI hs).quotientEquivOrthogonal (x j)).val g *
        (((χ j.val.1) g : ℂ) * Complex.exp (↑((j.val.2.2.1 - δ) * L g) * Complex.I)) ∂μ𝔽) -
      (1 + ((δ / (j'.val.2.2.1 - j.val.2.2.1) : ℝ) : ℂ))‖ ≤
      K * Real.sqrt (32 * Real.pi * (lineTwoScalar F : ℝ)) * (δ * Real.sqrt δ) / (j'.val.2.2.1 - j.val.2.2.1) := by
  subst hα0
  subst hs4
  have hc : (0 : ℝ) < lineTwoScalar F := lineTwoScalar_pos
  have hh : 0 < j'.val.2.2.1 - j.val.2.2.1 := sub_pos.mpr hlt
  have hδ : 0 < δ := hh.trans_le hhδ
  obtain ⟨hj0, hjm, -⟩ := lineFour_jet_data χ j
  obtain ⟨hj'0, hj'm, -⟩ := lineFour_jet_data χ j'
  have hjm0 : j.val.2.2.2 = 0 := by rw [hj1] at hjm; omega
  have hj'm0 : j'.val.2.2.2 = 0 := by rw [hsame, hj'1] at hj'm; omega
  have hjj' : j ≠ j' := fun h ↦ hlt.ne (by rw [h])
  have hcoord0 (l : SpectralStripJetIndex χ a 0 4) (hl0 : l.val.2.2.2 = 0)
      (y : CompactIntervalSobolev μ𝔽 (logIdeleClassNorm F) (-0) 0 4) :
      f l ((globalThetaSobolev F a hI hs).mkQ y) =
        ∫ g, y g * spectralZeroJet (χ l.val.1) 0 l.val.2.2.1 0 g ∂μ𝔽 := by
    rw [lineFour_functional_apply a hα hI hs χ l (f l) (hb.2 l) y, hl0]
  have huex : ∃ u : CompactIntervalSobolev μ𝔽 (logIdeleClassNorm F) (-0) 0 4,
      u = ((globalThetaSobolev F a hI hs).quotientEquivOrthogonal (x j)).val := ⟨_, rfl⟩
  obtain ⟨u, hudef⟩ := huex
  rw [← hudef] at hK ⊢
  have hsec : (globalThetaSobolev F a hI hs).mkQ u = x j := by
    rw [hudef]
    exact ((globalThetaSobolev F a hI hs).quotientEquivOrthogonal_symm_eq_mk _
      ((globalThetaSobolev F a hI hs).quotientEquivOrthogonal (x j)).property).symm.trans
      ((globalThetaSobolev F a hI hs).quotientEquivOrthogonal.symm_apply_apply (x j))
  have hFjet (l : SpectralStripJetIndex χ a 0 4) (hl : l.val.1 = j.val.1) (hl0 : l.val.2.2.2 = 0) :
      ∫ g, u g * (((χ j.val.1) g : ℂ) * Complex.exp (↑(l.val.2.2.1 * L g) * Complex.I)) ∂μ𝔽 =
        f l (x j) := by
    rw [← hsec, hcoord0 l hl0 u, hl]
    refine integral_congr_ae (ae_of_all _ fun g ↦ ?_)
    simp only [lineFour_jet_eq, pow_zero, mul_one]
  have hF0 := (hFjet j rfl hjm0).trans (hb.1.1 j)
  have hF1 := (hFjet j' hsame hj'm0).trans (hb.1.2.1 j j' hjj')
  have hexp_norm (ξ τ : ℝ) : ‖Complex.exp (↑(ξ * τ) * Complex.I)‖ ^ 2 * ((1 + τ ^ 2) ^ 2)⁻¹ =
      ((1 + τ ^ 2) ^ 2)⁻¹ := by
    rw [Complex.norm_exp_ofReal_mul_I, one_pow, one_mul]
  have hint (ξ : ℝ) : Integrable (fun g ↦ u g * (((χ j.val.1) g : ℂ) *
      Complex.exp (↑(ξ * L g) * Complex.I))) μ𝔽 := by
    have h := (lineFour_pairing_le (χ j.val.1) (fun τ ↦ Complex.exp (↑(ξ * τ) * Complex.I))
      (lineFour_exp_continuous ξ).measurable
      (by simp_rw [hexp_norm]; exact lineFour_integrable_inv_sq) u).1
    beta_reduce at h
    exact h
  obtain ⟨hRc, hRi, hRE⟩ := lineFour_threePoint_energy hδ hh j.val.2.2.1
  have hle := (lineFour_pairing_le (χ j.val.1) _ hRc.measurable hRi u).2
  beta_reduce at hle hRE
  have hcomb : (∫ g, u g * (((χ j.val.1) g : ℂ) *
      (Complex.exp (↑((j.val.2.2.1 - δ) * L g) * Complex.I) -
        (1 + ((δ / (j'.val.2.2.1 - j.val.2.2.1) : ℝ) : ℂ)) * Complex.exp (↑(j.val.2.2.1 * L g) * Complex.I) +
        ((δ / (j'.val.2.2.1 - j.val.2.2.1) : ℝ) : ℂ) *
          Complex.exp (↑((j.val.2.2.1 + (j'.val.2.2.1 - j.val.2.2.1)) * L g) * Complex.I))) ∂μ𝔽) =
      (∫ g, u g * (((χ j.val.1) g : ℂ) * Complex.exp (↑((j.val.2.2.1 - δ) * L g) * Complex.I)) ∂μ𝔽) -
        (1 + ((δ / (j'.val.2.2.1 - j.val.2.2.1) : ℝ) : ℂ)) *
          (∫ g, u g * (((χ j.val.1) g : ℂ) * Complex.exp (↑(j.val.2.2.1 * L g) * Complex.I)) ∂μ𝔽) +
        ((δ / (j'.val.2.2.1 - j.val.2.2.1) : ℝ) : ℂ) *
          ∫ g, u g * (((χ j.val.1) g : ℂ) *
            Complex.exp (↑((j.val.2.2.1 + (j'.val.2.2.1 - j.val.2.2.1)) * L g) * Complex.I)) ∂μ𝔽 := by
    rw [← lineFour_integral_comb (hint _) (hint _) (hint _)]
    refine integral_congr_ae (ae_of_all _ fun g ↦ ?_)
    ring
  have hγ' : j.val.2.2.1 + (j'.val.2.2.1 - j.val.2.2.1) = j'.val.2.2.1 := by ring
  rw [hγ'] at hcomb hle hRE
  rw [hF0, hF1, mul_one, mul_zero, add_zero] at hcomb
  rw [← hcomb]
  refine hle.trans ?_
  exact lineFour_threePoint_arith hc hh hhδ (norm_nonneg u) (hK (hhδ.trans hδ1)) hRE

/-- The core of the spacing bound at width zero and order four: if the rows of two simple zeros
`γ < γ'` of one angular type, isolated from the other zeros of that type by `D`, are bounded by
`B`, then the derivative of the Mellin transform of the test at `γ` is at most
`C (γ' - γ)^{1/3}`, with `C` depending only on `B`, `D` and the test. -/
theorem lineFour_spacing_core (a : ℝ) {α s : ℝ} (hα : 0 ≤ α) (hI : -α ≤ α) (hs : 0 ≤ s)
    (φ : BruhatCompactSupport C𝔽)
    (χ : PontryaginDual (ideleClassNorm F).ker → PontryaginDual C𝔽)
    (hχ : IsSpectralBasepointChoice χ)
    (x : SpectralStripJetIndex χ a α s → spectralSobolevQuotient F a hI hs)
    (f : SpectralStripJetIndex χ a α s → StrongDual ℂ (spectralSobolevQuotient F a hI hs))
    (hb : IsSpectralMarkushevichBasis x f ∧ ∀ j, spectralSobolevDualEmbedding F a hI hs (f j) =
      (spectralStripJet_memLp χ hα hs j).toLp
        (spectralZeroJet (χ j.val.1) j.val.2.1 j.val.2.2.1 j.val.2.2.2))
    (hα0 : α = 0) (hs4 : s = 4) (B : ℝ) {D : ℝ} (hD : 0 < D) :
    ∃ C : ℝ, ∀ j j' : SpectralStripJetIndex χ a α s, j'.val.1 = j.val.1 →
      j.val.2.2.1 < j'.val.2.2.1 →
      (meromorphicOrderAt (continuedCompletedHeckeL (χ j.val.1))
        (((a : ℝ) : ℂ) + ((j.val.2.2.1 : ℝ) : ℂ) * Complex.I)).untop₀.toNat = 1 →
      (meromorphicOrderAt (continuedCompletedHeckeL (χ j.val.1))
        (((a : ℝ) : ℂ) + ((j'.val.2.2.1 : ℝ) : ℂ) * Complex.I)).untop₀.toNat = 1 →
      (∀ t : ℝ, 0 < (meromorphicOrderAt (continuedCompletedHeckeL (χ j.val.1))
          (((a : ℝ) : ℂ) + ((t : ℝ) : ℂ) * Complex.I)).untop₀.toNat →
        t ≠ j.val.2.2.1 → t ≠ j'.val.2.2.1 → D ≤ |t - j.val.2.2.1|) →
      ‖(f j).comp (globalThetaSobolev F a hI hs).mkQL‖ *
        ‖hardySobolevTestAction μ𝔽 (continuousIdeleClassNorm F) (-α) α s hI hs φ
            ((globalThetaSobolev F a hI hs).quotientEquivOrthogonal (x j)).val -
          lineMellin (χ j.val.1) φ j.val.2.2.1 •
            ((globalThetaSobolev F a hI hs).quotientEquivOrthogonal (x j)).val‖ ≤ B →
      ‖deriv (lineMellin (χ j.val.1) φ) j.val.2.2.1‖ ≤
        C * (j'.val.2.2.1 - j.val.2.2.1) ^ ((1 : ℝ) / 3) := by
  obtain ⟨K₁, hK₁, hlift⟩ := lineFour_lift_le a hα hI hs χ hχ x f hb hα0 hs4 hD
  obtain ⟨B₁, B₂, hB₁, hB₂, hM⟩ := lineFour_mellin_bounds (F := F) φ
  have hκ : 0 ≤ K₁ * Real.sqrt (32 * Real.pi * (lineTwoScalar F : ℝ)) :=
    mul_nonneg hK₁ (Real.sqrt_nonneg _)
  refine ⟨2 * B + B₂ + B₁ * (1 + 4 * (K₁ * Real.sqrt (32 * Real.pi * (lineTwoScalar F : ℝ))) ^ 2),
    fun j j' hsame hlt hj1 hj'1 hiso hrow ↦ ?_⟩
  have hB : 0 ≤ B := le_trans (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hrow
  have hh : 0 < j'.val.2.2.1 - j.val.2.2.1 := sub_pos.mpr hlt
  obtain ⟨-, hjm, -⟩ := lineFour_jet_data' χ j hα0 hs4
  have hjm0 : j.val.2.2.2 = 0 := by rw [hj1] at hjm; omega
  have hfq := lineFour_jet_norm_ge a hα hI hs χ j (f j) (hb.2 j) hα0 hs4 hjm0
  have hY (ξ : ℝ) := (lineFour_output_le hI hs φ (χ j.val.1) j.val.2.2.1 ξ
    ((globalThetaSobolev F a hI hs).quotientEquivOrthogonal (x j)).val hα0 hs4).trans
    ((mul_le_mul_of_nonneg_left hfq (norm_nonneg _)).trans ((mul_comm _ _).le.trans hrow))
  exact lineFour_scalar hB hB₁ hB₂ hκ hh (hM (χ j.val.1)).1 (hM (χ j.val.1)).2.1 (hM (χ j.val.1)).2.2 hY
    (lineFour_three_point a hα hI hs χ x f hb hα0 hs4 j j' hsame hlt hj1 hj'1
      (hlift j j' hsame hlt hj1 hj'1 hiso))

end Core

end RiemannMasullo
