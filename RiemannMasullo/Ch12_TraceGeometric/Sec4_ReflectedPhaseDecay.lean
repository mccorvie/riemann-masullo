module

public import RiemannMasullo.Ch03_IdelicZeta.Sec3_RhoGrowth
public import RiemannMasullo.ForMathlib.Analysis.Fourier.LogSymbolDecay
import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# Decay of reflected profiles under the Tate phase

The reflected coordinates of Theorem 12.4.1.1 act on the Fourier side by the Tate phase
`m(ξ) = ρ_S(χ |·|^(1/2 - 2π i ξ))` and its conjugate. By `exists_norm_iteratedDeriv_criticalPhase_le`
the `k`th derivative of the phase is `O((1 + log (2 + |ξ|)) ^ k)`. With
`exists_one_add_pow_mul_norm_fourierInv_mul_le` this file shows that the phase, or its conjugate,
times a smooth function whose derivatives are `O((1 + |ξ|) ^ (-2))` has an inverse Fourier transform
decaying faster than every power. The main case is `ψ_p(ξ) = (1 + 2π i ξ) ^ (-p)` with `p ≥ 2`,
the Fourier transform of the one-sided profile `1_{t ≥ 0} t^(p-1) e^(-t) / (p-1)!`, so that
`U* h_p` and, through `ψ_(p-1) - ψ_p`, its derivative are rapidly decreasing. These are the decay
inputs of the cofinal projection comparison on #7354.
-/

@[expose] public noncomputable section

open Complex Filter Function MeasureTheory Set
open scoped FourierTransform ContDiff NNReal Topology

namespace RiemannMasullo

section RealComplexDerivatives

/-- The real iterated derivatives of the restriction to the real line of a function that is
complex analytic on an open set containing the real line are the restrictions of its complex
iterated derivatives. -/
theorem iteratedDeriv_comp_ofReal_of_analyticOnNhd {G : ℂ → ℂ} {V : Set ℂ}
    (hG : AnalyticOnNhd ℂ G V) (hV : ∀ ξ : ℝ, (ξ : ℂ) ∈ V) (k : ℕ) :
    iteratedDeriv k (fun ξ : ℝ ↦ G ξ) = fun ξ : ℝ ↦ iteratedDeriv k G ξ := by
  induction k with
  | zero => rfl
  | succ j ih =>
    rw [iteratedDeriv_succ, ih]
    funext ξ
    have hA : AnalyticAt ℂ (iteratedDeriv j G) (ξ : ℂ) := by
      rw [iteratedDeriv_eq_iterate]; exact hG.iterated_deriv j _ (hV ξ)
    have hd : HasDerivAt (iteratedDeriv j G) (iteratedDeriv (j + 1) G ξ) (ξ : ℂ) := by
      rw [iteratedDeriv_succ]
      exact hA.differentiableAt.hasDerivAt
    exact hd.comp_ofReal.deriv

/-- The iterated derivatives of the conjugate of a smooth complex function on the real line are
the conjugates of its iterated derivatives. -/
theorem iteratedDeriv_star_of_contDiff {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) (k : ℕ) :
    iteratedDeriv k (fun ξ ↦ star (g ξ)) = fun ξ ↦ star (iteratedDeriv k g ξ) := by
  induction k with
  | zero => rfl
  | succ j ih =>
    rw [iteratedDeriv_succ, ih]
    funext ξ
    have hd : HasDerivAt (iteratedDeriv j g) (iteratedDeriv (j + 1) g ξ) ξ := by
      rw [iteratedDeriv_succ]
      exact ((hg.differentiable_iteratedDeriv j
        (by exact_mod_cast ENat.natCast_lt_top j)) ξ).hasDerivAt
    exact hd.star.deriv

end RealComplexDerivatives

section OneSidedProfiles

/-- Every derivative of `ξ ↦ (1 + 2π i ξ) ^ (-p)` is `O((1 + |ξ|) ^ (-p))`. -/
theorem exists_norm_iteratedDeriv_one_add_two_pi_I_zpow_le (p j : ℕ) :
    ∃ D : ℝ, ∀ ξ : ℝ, ‖iteratedDeriv j (fun ξ : ℝ ↦ (1 + 2 * Real.pi * I * ξ) ^ (-(p : ℤ))) ξ‖ ≤
      D * (1 + |ξ|) ^ (-(p : ℝ)) := by
  let G : ℂ → ℂ := fun w ↦ (1 + 2 * Real.pi * I * w) ^ (-(p : ℤ))
  let V : Set ℂ := {w | (1 + 2 * Real.pi * I * w) ≠ 0}
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hVo : IsOpen V := isOpen_ne_fun (by fun_prop) continuous_const
  have hGA : AnalyticOnNhd ℂ G V := fun w hw ↦
    (by fun_prop : AnalyticAt ℂ (fun w : ℂ ↦ 1 + 2 * Real.pi * I * w) w).zpow hw
  -- a lower bound for the linear factor near the real line
  have hlow (ξ : ℝ) (w : ℂ) (hw : ‖w - ξ‖ ≤ 1 / (4 * Real.pi)) :
      (1 + |ξ|) / 4 ≤ ‖1 + 2 * Real.pi * I * w‖ := by
    have ha1 : 1 ≤ ‖1 + 2 * Real.pi * I * (ξ : ℂ)‖ := by
      have := Complex.abs_re_le_norm (1 + 2 * Real.pi * I * (ξ : ℂ))
      simp at this; linarith
    have ha2 : 2 * Real.pi * |ξ| ≤ ‖1 + 2 * Real.pi * I * (ξ : ℂ)‖ := by
      have := Complex.abs_im_le_norm (1 + 2 * Real.pi * I * (ξ : ℂ))
      simpa [abs_mul, abs_of_pos hpi] using this
    have hdiff : ‖(1 + 2 * Real.pi * I * w) - (1 + 2 * Real.pi * I * (ξ : ℂ))‖ ≤ 1 / 2 := by
      have : (1 + 2 * Real.pi * I * w) - (1 + 2 * Real.pi * I * (ξ : ℂ)) =
          (2 * Real.pi * I) * (w - ξ) := by ring
      rw [this, norm_mul]
      have h2 : ‖(2 * Real.pi * I : ℂ)‖ = 2 * Real.pi := by
        rw [norm_mul, Complex.norm_I, mul_one]; simp [abs_of_pos hpi]
      rw [h2]
      calc 2 * Real.pi * ‖w - ξ‖ ≤ 2 * Real.pi * (1 / (4 * Real.pi)) := by gcongr
        _ = 1 / 2 := by field_simp; ring
    have htri := norm_sub_norm_le (1 + 2 * Real.pi * I * (ξ : ℂ))
      ((1 + 2 * Real.pi * I * (ξ : ℂ)) - (1 + 2 * Real.pi * I * w))
    rw [sub_sub_cancel, norm_sub_rev] at htri
    have hξ6 : (1 + |ξ|) / 2 ≤ ‖1 + 2 * Real.pi * I * (ξ : ℂ)‖ := by
      rcases le_total |ξ| 1 with h | h
      · linarith
      · nlinarith [Real.pi_gt_three]
    linarith
  have hR : ∀ ξ : ℝ, (ξ : ℂ) ∈ V := fun ξ hξ ↦ by
    have := hlow ξ ξ (by simp; positivity)
    rw [hξ, norm_zero] at this
    linarith [abs_nonneg ξ]
  refine ⟨j.factorial * 4 ^ p * (4 * Real.pi) ^ j, fun ξ ↦ ?_⟩
  rw [iteratedDeriv_comp_ofReal_of_analyticOnNhd hGA hR j]
  set r : ℝ := 1 / (4 * Real.pi)
  have hr : 0 < r := by positivity
  have hsub : Metric.closedBall (ξ : ℂ) r ⊆ V := by
    intro w hw
    rw [Metric.mem_closedBall, dist_eq_norm] at hw
    have := hlow ξ w hw
    intro h0
    rw [h0, norm_zero] at this
    linarith [abs_nonneg ξ]
  have hD : DiffContOnCl ℂ G (Metric.ball (ξ : ℂ) r) :=
    (hGA.differentiableOn).diffContOnCl_ball hsub
  have hpos : 0 < 1 + |ξ| := by linarith [abs_nonneg ξ]
  have hsphere : ∀ w ∈ Metric.sphere (ξ : ℂ) r, ‖G w‖ ≤ 4 ^ p * (1 + |ξ|) ^ (-(p : ℝ)) := by
    intro w hw
    rw [mem_sphere_iff_norm] at hw
    have hl := hlow ξ w hw.le
    have hl0 : 0 < (1 + |ξ|) / 4 := by positivity
    have hGw : ‖G w‖ = (‖1 + 2 * Real.pi * I * w‖ ^ p)⁻¹ := by
      simp only [G, zpow_neg, zpow_natCast, norm_inv, norm_pow]
    rw [hGw, Real.rpow_neg hpos.le, Real.rpow_natCast]
    calc (‖1 + 2 * Real.pi * I * w‖ ^ p)⁻¹ ≤ (((1 + |ξ|) / 4) ^ p)⁻¹ :=
          inv_anti₀ (by positivity) (pow_le_pow_left₀ hl0.le hl p)
      _ = 4 ^ p * ((1 + |ξ|) ^ p)⁻¹ := by rw [div_pow]; field_simp
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j hr hD hsphere
  calc ‖iteratedDeriv j G ξ‖ ≤ j.factorial * (4 ^ p * (1 + |ξ|) ^ (-(p : ℝ))) / r ^ j := h
    _ = j.factorial * 4 ^ p * (4 * Real.pi) ^ j * (1 + |ξ|) ^ (-(p : ℝ)) := by
        simp only [r, one_div, inv_pow]
        field_simp

/-- The profiles `ψ_p` with `p ≥ 2` are smooth with derivatives `O((1 + |ξ|) ^ (-2))`. -/
theorem contDiff_and_iteratedDeriv_le_one_add_two_pi_I_zpow {p : ℕ} (hp : 2 ≤ p) :
    ContDiff ℝ ∞ (fun ξ : ℝ ↦ (1 + 2 * Real.pi * I * ξ) ^ (-(p : ℤ))) ∧
      ∀ j : ℕ, ∃ D : ℝ, ∀ ξ : ℝ,
        ‖iteratedDeriv j (fun ξ : ℝ ↦ (1 + 2 * Real.pi * I * ξ) ^ (-(p : ℤ))) ξ‖ ≤
          D * (1 + |ξ|) ^ (-2 : ℝ) := by
  constructor
  · have hne (ξ : ℝ) : (1 + 2 * Real.pi * I * ξ) ≠ 0 := by
      intro h
      have := congrArg Complex.re h
      simp at this
    exact contDiff_iff_contDiffAt.mpr fun ξ ↦
      ((((by fun_prop : AnalyticAt ℂ (fun w : ℂ ↦ 1 + 2 * Real.pi * I * w) (ξ : ℂ)).zpow
        (n := -(p : ℤ)) (hne ξ)).contDiffAt).restrict_scalars ℝ).comp ξ
          Complex.ofRealCLM.contDiff.contDiffAt
  · intro j
    obtain ⟨D, hD⟩ := exists_norm_iteratedDeriv_one_add_two_pi_I_zpow_le p j
    refine ⟨|D|, fun ξ ↦ (hD ξ).trans ?_⟩
    have hpos : 1 ≤ 1 + |ξ| := by linarith [abs_nonneg ξ]
    apply mul_le_mul (le_abs_self D) (Real.rpow_le_rpow_of_exponent_le hpos (by
      have : (2 : ℝ) ≤ p := by exact_mod_cast hp
      linarith)) (by positivity) (abs_nonneg D)

end OneSidedProfiles

section TatePhase

set_option quotPrecheck false

variable {F : Type*} [Field F] [NumberField F]
variable {S : Finset (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F))}

local notation "Jₛ" => SIdeleQuotient F S
local notation "circleToComplex" => (⟨Circle.coeHom, continuous_subtype_val⟩ : Circle →ₜ* ℂ)
local notation "mₛ" => sIdeleQuotientNorm F S
local notation "hmₛ" => (isProperMap_sIdeleQuotientNorm F S).continuous
local notation "chartₛ(" χ ")" => quasiCharacterNormTwist (G := Jₛ) mₛ hmₛ ((circleToComplex).comp χ)
local notation "phase(" χ ")" => fun ξ : ℝ ↦
  sLocalRhoFactor (chartₛ(χ) ((1 / 2 : ℂ) - ((2 * Real.pi * ξ : ℝ) : ℂ) * I))

/-- The Tate phase on the critical line is smooth in the real variable `ξ`. -/
theorem contDiff_criticalPhase (χ : PontryaginDual Jₛ) : ContDiff ℝ ∞ (phase(χ)) := by
  have hA : AnalyticOnNhd ℂ (fun z ↦ sLocalRhoFactor (chartₛ(χ) z)) (Complex.re ⁻¹' Ioi (0 : ℝ)) := by
    simpa only [iteratedDeriv_zero] using sLocalRhoFactor_iteratedDeriv_analyticOn χ 0
  have hL : ContDiff ℝ ∞ (fun ξ : ℝ ↦ (1 / 2 : ℂ) - ((2 * Real.pi * ξ : ℝ) : ℂ) * I) :=
    contDiff_const.sub ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul
      contDiff_const)
  refine contDiff_iff_contDiffAt.mpr fun ξ ↦ ?_
  have hre : 0 < ((1 / 2 : ℂ) - ((2 * Real.pi * ξ : ℝ) : ℂ) * I).re := by simp
  exact ((hA _ hre).contDiffAt.restrict_scalars ℝ).comp ξ hL.contDiffAt

/-- The derivatives of the conjugate Tate phase obey the same logarithmic bounds as the phase. -/
theorem exists_norm_iteratedDeriv_star_criticalPhase_le (χ : PontryaginDual Jₛ) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ : ℝ,
      ‖iteratedDeriv k (fun ξ ↦ star (phase(χ) ξ)) ξ‖ ≤ C * (1 + Real.log (2 + |ξ|)) ^ k := by
  obtain ⟨C, hC, hb⟩ := exists_norm_iteratedDeriv_criticalPhase_le (S := S) χ k
  refine ⟨C, hC, fun ξ ↦ ?_⟩
  rw [iteratedDeriv_star_of_contDiff (contDiff_criticalPhase χ) k, norm_star]
  exact hb ξ

/-- Paper: Theorem 12.4.1.1, pp. 515–519, the reflected coordinates of the local trace.
For a smooth `ψ` whose derivatives are `O((1 + |ξ|) ^ (-2))`, the inverse Fourier transforms of
the Tate phase times `ψ` and of its conjugate times `ψ` decay faster than every power. -/
theorem exists_one_add_pow_mul_norm_fourierInv_criticalPhase_mul_le (χ : PontryaginDual Jₛ)
    {ψ : ℝ → ℂ} (hψ : ContDiff ℝ ∞ ψ)
    (hψb : ∀ j : ℕ, ∃ D : ℝ, ∀ ξ, ‖iteratedDeriv j ψ ξ‖ ≤ D * (1 + |ξ|) ^ (-2 : ℝ)) (n : ℕ) :
    (∃ C : ℝ, ∀ t : ℝ, (1 + |t| ^ n) * ‖𝓕⁻ (fun ξ ↦ phase(χ) ξ * ψ ξ) t‖ ≤ C) ∧
      ∃ C : ℝ, ∀ t : ℝ, (1 + |t| ^ n) * ‖𝓕⁻ (fun ξ ↦ star (phase(χ) ξ) * ψ ξ) t‖ ≤ C := by
  have hstar : ContDiff ℝ ∞ (fun ξ ↦ star (phase(χ) ξ)) :=
    Complex.conjCLE.contDiff.comp (contDiff_criticalPhase χ)
  constructor
  · refine exists_one_add_pow_mul_norm_fourierInv_mul_le (contDiff_criticalPhase χ) hψ
      (fun j ↦ ?_) hψb n
    obtain ⟨C, -, hb⟩ := exists_norm_iteratedDeriv_criticalPhase_le (S := S) χ j
    exact ⟨C, hb⟩
  · refine exists_one_add_pow_mul_norm_fourierInv_mul_le hstar hψ
      (fun j ↦ ?_) hψb n
    obtain ⟨C, -, hb⟩ := exists_norm_iteratedDeriv_star_criticalPhase_le (S := S) χ j
    exact ⟨C, hb⟩

/-- Paper: Theorem 12.4.1.1, pp. 515–519, the reflected coordinates of the local trace.
For `p ≥ 2`, the inverse Fourier transforms of the Tate phase, or its conjugate, times
`(1 + 2π i ξ) ^ (-p)` decay faster than every power. The factor `(1 + 2π i ξ) ^ (-p)` is the
Fourier transform of the one-sided profile `1_{t ≥ 0} t^(p-1) e^(-t) / (p-1)!` used to factor the
convolution kernel in the cofinal projection comparison. -/
theorem exists_one_add_pow_mul_norm_fourierInv_criticalPhase_mul_zpow_le (χ : PontryaginDual Jₛ)
    {p : ℕ} (hp : 2 ≤ p) (n : ℕ) :
    (∃ C : ℝ, ∀ t : ℝ, (1 + |t| ^ n) *
        ‖𝓕⁻ (fun ξ ↦ phase(χ) ξ * (1 + 2 * Real.pi * I * ξ) ^ (-(p : ℤ))) t‖ ≤ C) ∧
      ∃ C : ℝ, ∀ t : ℝ, (1 + |t| ^ n) *
        ‖𝓕⁻ (fun ξ ↦ star (phase(χ) ξ) * (1 + 2 * Real.pi * I * ξ) ^ (-(p : ℤ))) t‖ ≤ C := by
  obtain ⟨hψ, hψb⟩ := contDiff_and_iteratedDeriv_le_one_add_two_pi_I_zpow hp
  exact exists_one_add_pow_mul_norm_fourierInv_criticalPhase_mul_le χ hψ hψb n

end TatePhase

end RiemannMasullo
