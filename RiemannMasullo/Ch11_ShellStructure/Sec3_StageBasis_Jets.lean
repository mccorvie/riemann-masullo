module

public import RiemannMasullo.Ch11_ShellStructure.Sec3_OrbitalLifts_Box
import Mathlib.Analysis.Complex.Liouville

/-! # The orbital jets of a polar test decay rapidly

Masullo, Situation 7.1.4.1, p. 326, (11.2.0.6), p. 485, and (11.3.1.3)–(11.3.1.4), p. 494.

`polarTest_orbitalJet_rapidDecay`: every orbital jet `∫ θ_ω(f) · spectralZeroJet χ 0 t k` of a
polar test `f` decays faster than every power of the ordinate `t`.

The jet is a fixed nonzero multiple of the `k`th derivative of the global Z-function of `f` at
`t i` (`homogeneousTheta_orbitalJet_eq_iteratedDeriv`). That Z-function lies in the
Schwartz–Bergman space of the whole plane (`exists_globalPolarThetaMellin`), so `z ^ N` times it
is bounded on the closed strip `-1 ≤ Re z ≤ 1` for every `N`. Cauchy's estimate on the unit
circle around `t i`, which lies in that strip, then bounds the derivative by `k!` times the
maximum on the circle, which decays faster than every power of `t`.
-/

@[expose] public noncomputable section

open Filter Function IsDedekindDomain MeasureTheory NumberField Set Topology
open scoped BigOperators NNReal

set_option quotPrecheck false

namespace RiemannMasullo

attribute [local instance] instIdeleClassMeasurableSpaceSec1 instIdeleClassBorelSpaceSec1
  instIdeleClassT2Sec1 instIdeleClassLocallyCompactSec1 instIdeleClassSecondCountableSec1
  instIdeleClassHaarMeasureSec1

section StageBasisJets

variable {F : Type*} [Field F] [NumberField F]

local notation "C𝔽" => IdeleClassGroup (𝓞 F) F
local notation "C₁" => (ideleClassNorm F).ker
local notation "μ𝔽" => ideleClassTamagawaMeasure F
local notation "P₀" => adelePolarSubspace F
local notation "res" => (⟨(ideleClassNorm F).ker.subtype, continuous_subtype_val⟩ : C₁ →ₜ* C𝔽)
/-- The orbital jet of a polar test (its undepleted coordinate). -/
local notation "jet(" χ ", " t ", " k ", " f ")" =>
  ∫ g, homogeneousAdelicTheta (ContinuousMonoidHom.comp χ res) (f : P₀).val g * spectralZeroJet χ 0 t k g ∂μ𝔽

/-- The weight `(2 + x) ^ M` is at most `4 ^ M (1 + x ^ M)` for `x ≥ 0`. -/
private theorem stageBasisJets_two_add_pow_le {x : ℝ} (hx : 0 ≤ x) (M : ℕ) :
    (2 + x) ^ M ≤ 4 ^ M * (1 + x ^ M) := by
  have h : 2 + x ≤ 4 * max 1 x := by
    rcases le_total x 1 with h | h
    · rw [max_eq_left h]; linarith
    · rw [max_eq_right h]; linarith
  calc (2 + x) ^ M ≤ (4 * max 1 x) ^ M := pow_le_pow_left₀ (by positivity) h M
    _ = 4 ^ M * (max 1 x) ^ M := mul_pow _ _ _
    _ ≤ 4 ^ M * (1 + x ^ M) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rcases le_total x 1 with h | h
      · rw [max_eq_left h, one_pow]; linarith [pow_nonneg hx M]
      · rw [max_eq_right h]; linarith

/-- A function of the Schwartz–Bergman space of the whole plane, weighted by `(1 + |t|) ^ M`,
is uniformly bounded on the unit circles centred at the points `t i` of the imaginary axis. -/
private theorem stageBasisJets_sphere_bound (G : ℂ → ℂ) (hG : G ∈ schwartzBergmanSubmodule univ)
    (M : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (t : ℝ) (w : ℂ), w ∈ Metric.sphere ((t : ℂ) * Complex.I) 1 →
      (1 + |t|) ^ M * ‖G w‖ ≤ K := by
  obtain ⟨B₀, hB₀⟩ := hG.2.2 (-1) 1 (by norm_num) (subset_univ _) 0
  obtain ⟨B, hB⟩ := hG.2.2 (-1) 1 (by norm_num) (subset_univ _) M
  refine ⟨4 ^ M * (max B₀ 0 + max B 0), by positivity, fun t w hw ↦ ?_⟩
  have hd : ‖w - (t : ℂ) * Complex.I‖ = 1 := by
    rw [← dist_eq_norm]
    exact Metric.mem_sphere.mp hw
  have hre : w ∈ Complex.re ⁻¹' Icc (-1 : ℝ) 1 := by
    have h1 := Complex.abs_re_le_norm (w - (t : ℂ) * Complex.I)
    rw [hd] at h1
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, sub_zero] at h1
    exact abs_le.mp h1
  have ht : 1 + |t| ≤ 2 + ‖w‖ := by
    have h1 := Complex.abs_im_le_norm (w - (t : ℂ) * Complex.I)
    have h2 := Complex.abs_im_le_norm w
    rw [hd] at h1
    simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
      Complex.ofReal_im, Complex.I_re, mul_zero, add_zero] at h1
    have h3 : |t| ≤ |w.im| + |w.im - t| := by
      calc |t| = |w.im - (w.im - t)| := by ring_nf
        _ ≤ |w.im| + |w.im - t| := abs_sub _ _
    linarith
  have h0 : ‖G w‖ ≤ max B₀ 0 := by
    have := hB₀ ⟨w, hre, rfl⟩
    simp only [pow_zero, one_mul] at this
    exact this.trans (le_max_left _ _)
  have hM : ‖w‖ ^ M * ‖G w‖ ≤ max B 0 := by
    have := hB ⟨w, hre, rfl⟩
    simp only [norm_mul, norm_pow] at this
    exact this.trans (le_max_left _ _)
  calc (1 + |t|) ^ M * ‖G w‖ ≤ (2 + ‖w‖) ^ M * ‖G w‖ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ht M) (norm_nonneg _)
    _ ≤ 4 ^ M * (1 + ‖w‖ ^ M) * ‖G w‖ :=
        mul_le_mul_of_nonneg_right (stageBasisJets_two_add_pow_le (norm_nonneg w) M)
          (norm_nonneg _)
    _ = 4 ^ M * (‖G w‖ + ‖w‖ ^ M * ‖G w‖) := by ring
    _ ≤ 4 ^ M * (max B₀ 0 + max B 0) :=
        mul_le_mul_of_nonneg_left (add_le_add h0 hM) (by positivity)

/-- Paper: Situation 7.1.4.1, p. 326, and (11.2.0.6), p. 485. Every orbital jet of the
homogeneous theta function of a polar test decays faster than every power of the ordinate.
Reconstruction: the jets are derivatives of the global Z-function on the zero line
(`homogeneousTheta_orbitalJet_eq_iteratedDeriv`), which lies in the Schwartz–Bergman space
(`exists_globalPolarThetaMellin`); Cauchy estimates on the strip. -/
theorem polarTest_orbitalJet_rapidDecay (χ : PontryaginDual C𝔽) (f : P₀) (k M : ℕ) :
    ∃ C : ℝ, ∀ t : ℝ, (1 + |t|) ^ M * ‖jet(χ, t, k, f)‖ ≤ C := by
  obtain ⟨c, -, hc⟩ := homogeneousTheta_orbitalJet_eq_iteratedDeriv (F := F) χ
  let τ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 F) F :=
    ⟨canonicalIdeleNormSection F, canonicalIdeleNormSection_continuous F⟩
  obtain ⟨Z, hZ⟩ :=
    exists_globalPolarThetaMellin (F := F) χ τ (canonicalIdeleNormSection_rightInverse F)
  let G : ℂ → ℂ := fun w ↦ globalIdelicZFunction f.val (ideleClassNormTwist χ w)
  have hGeq : ((Z (Submodule.Quotient.mk f)).val : ℂ → ℂ) = G := funext fun w ↦ (hZ f w).2
  have hGmem : G ∈ schwartzBergmanSubmodule univ := hGeq ▸ (Z (Submodule.Quotient.mk f)).property
  obtain ⟨K, -, hK⟩ := stageBasisJets_sphere_bound G hGmem M
  have hGd : Differentiable ℂ G := globalIdelicZFunction_entire_of_vanishing f.val f.property χ
  refine ⟨‖c‖ * (k.factorial * K), fun t ↦ ?_⟩
  have hpos : 0 < (1 + |t|) ^ M := by positivity
  have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k one_pos
    hGd.diffContOnCl (c := (t : ℂ) * Complex.I) (C := K / (1 + |t|) ^ M)
    (fun w hw ↦ (le_div_iff₀' hpos).mpr (hK t w hw))
  rw [one_pow, div_one] at hcauchy
  rw [hc f t k, norm_mul]
  have hD : (1 + |t|) ^ M * ‖iteratedDeriv k G ((t : ℂ) * Complex.I)‖ ≤ k.factorial * K := by
    calc (1 + |t|) ^ M * ‖iteratedDeriv k G ((t : ℂ) * Complex.I)‖
        ≤ (1 + |t|) ^ M * (k.factorial * (K / (1 + |t|) ^ M)) :=
          mul_le_mul_of_nonneg_left (by simpa only [mul_div_assoc] using hcauchy) hpos.le
      _ = k.factorial * K := by field_simp
  calc (1 + |t|) ^ M * (‖c‖ * ‖iteratedDeriv k G ((t : ℂ) * Complex.I)‖)
      = ‖c‖ * ((1 + |t|) ^ M * ‖iteratedDeriv k G ((t : ℂ) * Complex.I)‖) := by ring
    _ ≤ ‖c‖ * (k.factorial * K) := mul_le_mul_of_nonneg_left hD (norm_nonneg c)

end StageBasisJets

end RiemannMasullo
