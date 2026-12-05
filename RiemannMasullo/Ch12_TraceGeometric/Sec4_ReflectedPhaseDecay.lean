module

public import RiemannMasullo.Ch03_IdelicZeta.Sec3_RhoGrowth
public import RiemannMasullo.ForMathlib.Analysis.Fourier.LogSymbolDecay
public import RiemannMasullo.ForMathlib.Analysis.Fourier.LogSymbolMoments
import Mathlib.Analysis.Calculus.Deriv.Star
import RiemannMasullo.ForMathlib.Analysis.Fourier.PaleyWiener
public import RiemannMasullo.ForMathlib.Analysis.SpecialFunctions.Gamma.ComplexRateIntegral
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.Distribution.FourierMultiplier

/-!
# Decay of reflected profiles under the Tate phase

The reflected coordinates of Theorem 12.4.1.1 act on the Fourier side by the Tate phase
`m(ξ) = ρ_S(χ |·|^(1/2 - 2π i ξ))` and its conjugate. By `exists_norm_iteratedDeriv_criticalPhase_le`
the `k`th derivative of the phase is `O((1 + log (2 + |ξ|)) ^ k)`. With
`exists_one_add_pow_mul_norm_fourierInv_mul_le` this file shows that the phase, or its conjugate,
times a smooth function whose derivatives are `O((1 + |ξ|) ^ (-2))` has an inverse Fourier transform
decaying faster than every power. The main case is `ψ_p(ξ) = (1 + 2π i ξ) ^ (-p)` with `p ≥ 2`,
the Fourier transform of the one-sided profile `h_p(t) = 1_{t > 0} t^(p-1) e^(-t) / (p-1)!`
(`fourier_toLp_oneSidedGammaProfile`), so that `U* h_p` and `U h_p` are rapidly decreasing
(`reflected_rapidDecay_oneSidedGammaProfile`). The phase has temperate growth, so on Schwartz
functions `U*` and `U` are Mathlib's Fourier multipliers by the phase and its conjugate, and map
Schwartz functions to Schwartz functions (`reflected_symm_toLp_schwartz`). These are the decay
inputs of the cofinal projection comparison on #7354.
-/

@[expose] public noncomputable section

open Complex Filter Function MeasureTheory Set
open scoped FourierTransform ContDiff NNReal ENNReal Topology SchwartzMap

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

section L2Bridge

open scoped ComplexInnerProductSpace SchwartzMap

/-! Copies of the private `ae_eq_of_schwartz_pairing` and `fourier_L2_ae` of
`ForMathlib/Analysis/Fourier/PaleyWiener.lean`, under new names. -/

private theorem reflected_ae_eq_of_schwartz_pairing {f : ℝ → ℂ} (hf : Continuous f)
    {u : Lp ℂ 2 (volume : Measure ℝ)}
    (h : ∀ φ : 𝓢(ℝ, ℂ), (∫ t, φ t * f t) = ∫ t, φ t * u t) :
    f =ᵐ[volume] (u : ℝ → ℂ) := by
  apply ae_eq_of_integral_contDiff_smul_eq hf.locallyIntegrable ((Lp.memLp u).locallyIntegrable one_le_two)
  intro g hg hc
  let gC : ℝ → ℂ := ofRealCLM ∘ g
  have hcC : HasCompactSupport gC := hc.comp_left rfl
  let φ := hcC.toSchwartzMap (ofRealCLM.contDiff.comp hg)
  exact h φ

private theorem reflected_fourier_L2_ae {g : ℝ → ℂ} (h₁ : Integrable g) (h₂ : MemLp g 2) :
    𝓕 g =ᵐ[volume] (𝓕 (h₂.toLp g) : Lp ℂ 2 (volume : Measure ℝ)) ∧
    𝓕⁻ g =ᵐ[volume] (𝓕⁻ (h₂.toLp g) : Lp ℂ 2 (volume : Measure ℝ)) := by
  have hflip : (-innerₗ ℝ).flip = -innerₗ ℝ := by ext; simp
  have hcont (L : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ) (hL : Continuous fun p : ℝ × ℝ ↦ L p.1 p.2) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar hL h₁
  constructor
  · apply reflected_ae_eq_of_schwartz_pairing (hcont _ continuous_inner)
    intro φ
    have hd := congrArg (fun D : 𝓢'(ℝ, ℂ) ↦ D φ) (Lp.fourier_toTemperedDistribution_eq (h₂.toLp g))
    simp only [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply, smul_eq_mul] at hd
    rw [← hd]
    have h := VectorFourier.integral_fourierIntegral_smul_eq_flip (μ := volume) (ν := volume) (L := innerₗ ℝ)
      Real.continuous_fourierChar continuous_inner h₁ φ.integrable
    rw [flip_innerₗ] at h
    simp only [smul_eq_mul] at h
    calc
      _ = ∫ t, (𝓕 g) t * φ t := by simp_rw [mul_comm (φ _)]; rfl
      _ = ∫ t, g t * 𝓕 (φ : ℝ → ℂ) t := h
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [h₂.coeFn_toLp] with t ht
        rw [ht, mul_comm, SchwartzMap.fourier_coe]
  · apply reflected_ae_eq_of_schwartz_pairing (hcont (-innerₗ ℝ) continuous_inner.neg)
    intro φ
    have hd := congrArg (fun D : 𝓢'(ℝ, ℂ) ↦ D φ) (Lp.fourierInv_toTemperedDistribution_eq (h₂.toLp g))
    simp only [TemperedDistribution.fourierInv_apply, Lp.toTemperedDistribution_apply, smul_eq_mul] at hd
    rw [← hd]
    have h := VectorFourier.integral_fourierIntegral_smul_eq_flip (μ := volume) (ν := volume) (L := -innerₗ ℝ)
      Real.continuous_fourierChar continuous_inner.neg h₁ φ.integrable
    rw [hflip] at h
    simp only [smul_eq_mul] at h
    calc
      _ = ∫ t, (𝓕⁻ g) t * φ t := by simp_rw [mul_comm (φ _)]; rfl
      _ = ∫ t, g t * 𝓕⁻ (φ : ℝ → ℂ) t := h
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [h₂.coeFn_toLp] with t ht
        rw [ht, mul_comm, SchwartzMap.fourierInv_coe]

private def dampingRate (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

/-- For an `L²` class whose representative is integrable, the inverse Fourier integral of the
representative represents the `L²` inverse Fourier transform. -/
private theorem reflected_fourierInv_ae_L2 (F : Lp ℂ 2 (volume : Measure ℝ))
    (hF : Integrable (F : ℝ → ℂ)) :
    𝓕⁻ (F : ℝ → ℂ) =ᵐ[volume] ((𝓕⁻ F : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) := by
  have h := (reflected_fourier_L2_ae hF (Lp.memLp F)).2
  rwa [show (Lp.memLp F).toLp (F : ℝ → ℂ) = F from Lp.ext (Lp.memLp F).coeFn_toLp] at h

/-- The `L²` Fourier transform of the one-sided profile `h_p(t) = 1_{t > 0} t^(p-1) e^(-t) / (p-1)!`
is `(1 + 2π i ξ) ^ (-p)` almost everywhere, for `p ≥ 1`. -/
theorem fourier_toLp_oneSidedGammaProfile (p : ℕ) (hp : 1 ≤ p) :
    ((𝓕 ((memLp_two_oneSidedGammaProfile p).toLp _) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ)
      =ᵐ[volume] fun ξ ↦ (1 + 2 * Real.pi * I * ξ) ^ (-(p : ℤ)) :=
  (reflected_fourier_L2_ae (integrable_oneSidedGammaProfile p)
    (memLp_two_oneSidedGammaProfile p)).1.symm.trans
      (ae_of_all _ fun ξ ↦ fourier_oneSidedGammaProfile p hp ξ)

end L2Bridge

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

/-- On the critical line the Tate phase has modulus one, so its product with its conjugate is one. -/
theorem criticalPhase_mul_star (χ : PontryaginDual Jₛ) (ξ : ℝ) :
    phase(χ) ξ * star (phase(χ) ξ) = 1 := by
  have h := sLocalRhoFactor_norm_criticalLine χ ((1 / 2 : ℂ) - ((2 * Real.pi * ξ : ℝ) : ℂ) * I)
    (by simp)
  change phase(χ) ξ * (starRingEnd ℂ) (phase(χ) ξ) = 1
  rw [Complex.mul_conj', h]
  norm_num

/-- The inverse Fourier integral depends only on the almost-everywhere class of the function. -/
private theorem fourierInv_congr_ae {f g : ℝ → ℂ} (h : f =ᵐ[volume] g) : 𝓕⁻ f = 𝓕⁻ g := by
  funext t
  rw [Real.fourierInv_eq, Real.fourierInv_eq]
  exact integral_congr_ae (h.mono fun ξ hξ ↦ by simp only [hξ])

/-- Paper: Theorem 12.4.1.1, pp. 515–519, the reflected coordinates of the local trace.
Let `U` be a unitary operator on `L²(ℝ)` that multiplies Fourier transforms by the conjugate Tate
phase, as the reflected coordinate of #7854 does. If the Fourier transform of `w` is `ψ` and the
phase times `ψ` is integrable, then `U* w` is represented by the inverse Fourier integral of the
phase times `ψ`. -/
theorem reflected_symm_ae_eq_fourierInv (χ : PontryaginDual Jₛ)
    (U : Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ))
    (hU : ∀ v, ((𝓕 (U v) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume]
      fun ξ ↦ star (phase(χ) ξ) * ((𝓕 v : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ)
    (w : Lp ℂ 2 (volume : Measure ℝ)) {ψ : ℝ → ℂ}
    (hw : ((𝓕 w : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume] ψ)
    (hint : Integrable fun ξ ↦ phase(χ) ξ * ψ ξ) :
    ((U.symm w : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume]
      𝓕⁻ (fun ξ ↦ phase(χ) ξ * ψ ξ) := by
  set v := U.symm w
  have h1 := hU v
  rw [show U v = w from U.apply_symm_apply w] at h1
  have h2 : ((𝓕 v : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume]
      fun ξ ↦ phase(χ) ξ * ψ ξ := by
    filter_upwards [h1, hw] with ξ h1ξ hwξ
    rw [← hwξ, h1ξ, ← mul_assoc, criticalPhase_mul_star, one_mul]
  have hint' : Integrable ((𝓕 v : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) := hint.congr h2.symm
  have h3 := reflected_fourierInv_ae_L2 (𝓕 v) hint'
  rw [FourierPair.fourierInv_fourier_eq, fourierInv_congr_ae h2] at h3
  exact h3.symm

/-- Paper: Theorem 12.4.1.1, pp. 515–519, the reflected coordinates of the local trace.
For `U` as in `reflected_symm_ae_eq_fourierInv`, if the Fourier transform of `v` is `ψ` and the
conjugate phase times `ψ` is integrable, then `U v` is represented by the inverse Fourier integral
of the conjugate phase times `ψ`. -/
theorem reflected_apply_ae_eq_fourierInv (χ : PontryaginDual Jₛ)
    (U : Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ))
    (hU : ∀ v, ((𝓕 (U v) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume]
      fun ξ ↦ star (phase(χ) ξ) * ((𝓕 v : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ)
    (v : Lp ℂ 2 (volume : Measure ℝ)) {ψ : ℝ → ℂ}
    (hv : ((𝓕 v : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume] ψ)
    (hint : Integrable fun ξ ↦ star (phase(χ) ξ) * ψ ξ) :
    ((U v : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume]
      𝓕⁻ (fun ξ ↦ star (phase(χ) ξ) * ψ ξ) := by
  have h2 : ((𝓕 (U v) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume]
      fun ξ ↦ star (phase(χ) ξ) * ψ ξ := by
    filter_upwards [hU v, hv] with ξ h1ξ hvξ
    rw [h1ξ, hvξ]
  have hint' : Integrable ((𝓕 (U v) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) :=
    hint.congr h2.symm
  have h3 := reflected_fourierInv_ae_L2 (𝓕 (U v)) hint'
  rw [FourierPair.fourierInv_fourier_eq, fourierInv_congr_ae h2] at h3
  exact h3.symm

/-- The Tate phase, or its conjugate, times `(1 + 2π i ξ) ^ (-p)` with `p ≥ 2` is integrable. -/
private theorem integrable_criticalPhase_mul_zpow (χ : PontryaginDual Jₛ) {p : ℕ} (hp : 2 ≤ p) :
    Integrable (fun ξ ↦ phase(χ) ξ * (1 + 2 * Real.pi * I * ξ) ^ (-(p : ℤ))) ∧
      Integrable (fun ξ ↦ star (phase(χ) ξ) * (1 + 2 * Real.pi * I * ξ) ^ (-(p : ℤ))) := by
  obtain ⟨hψ, hψb⟩ := contDiff_and_iteratedDeriv_le_one_add_two_pi_I_zpow hp
  have hstar : ContDiff ℝ ∞ (fun ξ ↦ star (phase(χ) ξ)) :=
    Complex.conjCLE.contDiff.comp (contDiff_criticalPhase χ)
  have hm (j : ℕ) : ∃ C : ℝ, ∀ ξ, ‖iteratedDeriv j (phase(χ)) ξ‖ ≤
      C * (1 + Real.log (2 + |ξ|)) ^ j := by
    obtain ⟨C, -, hb⟩ := exists_norm_iteratedDeriv_criticalPhase_le (S := S) χ j
    exact ⟨C, hb⟩
  have hms (j : ℕ) : ∃ C : ℝ, ∀ ξ, ‖iteratedDeriv j (fun ξ ↦ star (phase(χ) ξ)) ξ‖ ≤
      C * (1 + Real.log (2 + |ξ|)) ^ j := by
    obtain ⟨C, -, hb⟩ := exists_norm_iteratedDeriv_star_criticalPhase_le (S := S) χ j
    exact ⟨C, hb⟩
  have hdom := integrable_one_add_norm (μ := (volume : Measure ℝ)) (r := 3 / 2) (by norm_num)
  constructor
  · obtain ⟨B, hB⟩ := exists_norm_iteratedDeriv_mul_le_of_logSymbol (contDiff_criticalPhase χ) hψ
      hm hψb 0
    refine Integrable.mono' (hdom.const_mul B)
      ((contDiff_criticalPhase χ).continuous.mul hψ.continuous).aestronglyMeasurable
      (ae_of_all _ fun ξ ↦ ?_)
    simpa only [iteratedDeriv_zero] using hB ξ
  · obtain ⟨B, hB⟩ := exists_norm_iteratedDeriv_mul_le_of_logSymbol hstar hψ hms hψb 0
    refine Integrable.mono' (hdom.const_mul B)
      (hstar.continuous.mul hψ.continuous).aestronglyMeasurable (ae_of_all _ fun ξ ↦ ?_)
    simpa only [iteratedDeriv_zero] using hB ξ

/-- Paper: Theorem 12.4.1.1, pp. 515–519, the reflected coordinates of the local trace.
For `U` as in `reflected_symm_ae_eq_fourierInv` and an `L²` vector `w` whose Fourier transform is
`(1 + 2π i ξ) ^ (-p)` with `p ≥ 2`, both `U* w` and `U w` decay faster than every power: for every
`n`, `(1 + |t| ^ n)` times their values is bounded almost everywhere. -/
theorem reflected_rapidDecay_of_fourier_eq_zpow (χ : PontryaginDual Jₛ)
    (U : Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ))
    (hU : ∀ v, ((𝓕 (U v) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume]
      fun ξ ↦ star (phase(χ) ξ) * ((𝓕 v : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ)
    (w : Lp ℂ 2 (volume : Measure ℝ)) {p : ℕ} (hp : 2 ≤ p)
    (hw : ((𝓕 w : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume]
      fun ξ ↦ (1 + 2 * Real.pi * I * ξ) ^ (-(p : ℤ)))
    (n : ℕ) :
    (∃ C : ℝ, ∀ᵐ t ∂volume, (1 + |t| ^ n) *
        ‖((U.symm w : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) t‖ ≤ C) ∧
      ∃ C : ℝ, ∀ᵐ t ∂volume, (1 + |t| ^ n) * ‖((U w : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) t‖ ≤ C := by
  obtain ⟨hi₁, hi₂⟩ := integrable_criticalPhase_mul_zpow (S := S) χ hp
  obtain ⟨⟨C₁, hC₁⟩, ⟨C₂, hC₂⟩⟩ := exists_one_add_pow_mul_norm_fourierInv_criticalPhase_mul_zpow_le
    (S := S) χ hp n
  refine ⟨⟨C₁, ?_⟩, ⟨C₂, ?_⟩⟩
  · filter_upwards [reflected_symm_ae_eq_fourierInv χ U hU w hw hi₁] with t ht
    rw [ht]; exact hC₁ t
  · filter_upwards [reflected_apply_ae_eq_fourierInv χ U hU w hw hi₂] with t ht
    rw [ht]; exact hC₂ t

/-- Paper: Theorem 12.4.1.1, pp. 515–519, the reflected coordinates of the local trace.
For `U` as in `reflected_symm_ae_eq_fourierInv` and `p ≥ 2`, the images under `U*` and `U` of the
one-sided profile `h_p(t) = 1_{t > 0} t^(p-1) e^(-t) / (p-1)!` decay faster than every power: for
every `n`, `(1 + |t| ^ n)` times their values is bounded almost everywhere. -/
theorem reflected_rapidDecay_oneSidedGammaProfile (χ : PontryaginDual Jₛ)
    (U : Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ))
    (hU : ∀ v, ((𝓕 (U v) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume]
      fun ξ ↦ star (phase(χ) ξ) * ((𝓕 v : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ)
    {p : ℕ} (hp : 2 ≤ p) (n : ℕ) :
    (∃ C : ℝ, ∀ᵐ t ∂volume, (1 + |t| ^ n) * ‖((U.symm ((memLp_two_oneSidedGammaProfile p).toLp _) :
        Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) t‖ ≤ C) ∧
      ∃ C : ℝ, ∀ᵐ t ∂volume, (1 + |t| ^ n) * ‖((U ((memLp_two_oneSidedGammaProfile p).toLp _) :
        Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) t‖ ≤ C :=
  reflected_rapidDecay_of_fourier_eq_zpow χ U hU _ hp
    (fourier_toLp_oneSidedGammaProfile p (by omega)) n

/-- The critical phase `m(ξ) = ρ_S(χ |·|^(1/2 - 2π i ξ))` has temperate growth: it is smooth and its
`n`th derivative is `O(1 + |ξ|)`. -/
theorem hasTemperateGrowth_criticalPhase (χ : PontryaginDual Jₛ) :
    (phase(χ)).HasTemperateGrowth := by
  refine ⟨contDiff_criticalPhase χ, fun n ↦ ?_⟩
  obtain ⟨C, hC0, hC⟩ := exists_norm_iteratedDeriv_criticalPhase_le (S := S) χ n
  obtain ⟨D, hD0, hD⟩ := exists_one_add_log_pow_le_rpow n
  refine ⟨1, C * D, fun ξ ↦ ?_⟩
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs, pow_one]
  have h1 : (1 + |ξ|) ^ (1 / 2 : ℝ) ≤ 1 + |ξ| := by
    calc (1 + |ξ|) ^ (1 / 2 : ℝ) ≤ (1 + |ξ|) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg ξ]) (by norm_num)
      _ = 1 + |ξ| := Real.rpow_one _
  calc ‖iteratedDeriv n (phase(χ)) ξ‖ ≤ C * (1 + Real.log (2 + |ξ|)) ^ n := hC ξ
    _ ≤ C * (D * (1 + |ξ|) ^ (1 / 2 : ℝ)) := by gcongr; exact hD _ (abs_nonneg ξ)
    _ ≤ C * (D * (1 + |ξ|)) := by gcongr
    _ = C * D * (1 + |ξ|) := by ring

/-- The conjugate of the critical phase has temperate growth. -/
theorem hasTemperateGrowth_star_criticalPhase (χ : PontryaginDual Jₛ) :
    (fun ξ ↦ star (phase(χ) ξ)).HasTemperateGrowth := by
  refine ⟨Complex.conjCLE.contDiff.comp (contDiff_criticalPhase χ), fun n ↦ ?_⟩
  obtain ⟨k, C, hC⟩ := (hasTemperateGrowth_criticalPhase χ).2 n
  refine ⟨k, C, fun ξ ↦ ?_⟩
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,
    iteratedDeriv_star_of_contDiff (contDiff_criticalPhase χ) n, norm_star,
    ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  exact hC ξ

/-- Paper: Theorem 12.4.1.1, pp. 515–519, the reflected coordinates of the local trace.
For `U` as in `reflected_symm_ae_eq_fourierInv`, `U*` agrees on Schwartz functions with Mathlib's
Fourier multiplier by the critical phase. In particular `U*` maps Schwartz functions to Schwartz
functions. -/
theorem reflected_symm_toLp_schwartz (χ : PontryaginDual Jₛ)
    (U : Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ))
    (hU : ∀ v, ((𝓕 (U v) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume]
      fun ξ ↦ star (phase(χ) ξ) * ((𝓕 v : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ)
    (f : 𝓢(ℝ, ℂ)) :
    U.symm (f.toLp 2) = (SchwartzMap.fourierMultiplierCLM ℂ (phase(χ)) f).toLp 2 := by
  have hw : ((𝓕 (f.toLp 2) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume]
      ((𝓕 f : 𝓢(ℝ, ℂ)) : ℝ → ℂ) := by
    rw [SchwartzMap.toLp_fourier_eq]
    exact SchwartzMap.coeFn_toLp (𝓕 f) 2 volume
  obtain ⟨C, -, hC⟩ := exists_norm_iteratedDeriv_criticalPhase_le (S := S) χ 0
  have hint : Integrable fun ξ ↦ phase(χ) ξ * ((𝓕 f : 𝓢(ℝ, ℂ)) : ℝ → ℂ) ξ := by
    refine Integrable.mono' ((𝓕 f).integrable.norm.const_mul C)
      ((contDiff_criticalPhase χ).continuous.mul (𝓕 f).continuous).aestronglyMeasurable
      (ae_of_all _ fun ξ ↦ ?_)
    rw [norm_mul]
    gcongr
    simpa only [iteratedDeriv_zero, pow_zero, mul_one] using hC ξ
  apply Lp.ext
  refine (reflected_symm_ae_eq_fourierInv χ U hU _ hw hint).trans ?_
  refine EventuallyEq.trans (Eventually.of_forall fun t ↦ ?_)
    (SchwartzMap.coeFn_toLp (SchwartzMap.fourierMultiplierCLM ℂ (phase(χ)) f) 2 volume).symm
  rw [SchwartzMap.fourierMultiplierCLM_apply, SchwartzMap.fourierInv_coe,
    SchwartzMap.smulLeftCLM_apply (hasTemperateGrowth_criticalPhase χ)]
  rfl

/-- Paper: Theorem 12.4.1.1, pp. 515–519, the reflected coordinates of the local trace.
For `U` as in `reflected_symm_ae_eq_fourierInv`, `U` agrees on Schwartz functions with Mathlib's
Fourier multiplier by the conjugate critical phase. In particular `U` maps Schwartz functions to
Schwartz functions. -/
theorem reflected_apply_toLp_schwartz (χ : PontryaginDual Jₛ)
    (U : Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ))
    (hU : ∀ v, ((𝓕 (U v) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume]
      fun ξ ↦ star (phase(χ) ξ) * ((𝓕 v : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ)
    (f : 𝓢(ℝ, ℂ)) :
    U (f.toLp 2) =
      (SchwartzMap.fourierMultiplierCLM ℂ (fun ξ ↦ star (phase(χ) ξ)) f).toLp 2 := by
  have hw : ((𝓕 (f.toLp 2) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume]
      ((𝓕 f : 𝓢(ℝ, ℂ)) : ℝ → ℂ) := by
    rw [SchwartzMap.toLp_fourier_eq]
    exact SchwartzMap.coeFn_toLp (𝓕 f) 2 volume
  obtain ⟨C, -, hC⟩ := exists_norm_iteratedDeriv_star_criticalPhase_le (S := S) χ 0
  have hint : Integrable fun ξ ↦ star (phase(χ) ξ) * ((𝓕 f : 𝓢(ℝ, ℂ)) : ℝ → ℂ) ξ := by
    refine Integrable.mono' ((𝓕 f).integrable.norm.const_mul C)
      ((Complex.conjCLE.continuous.comp (contDiff_criticalPhase χ).continuous).mul
        (𝓕 f).continuous).aestronglyMeasurable (ae_of_all _ fun ξ ↦ ?_)
    rw [norm_mul]
    gcongr
    simpa only [iteratedDeriv_zero, pow_zero, mul_one] using hC ξ
  apply Lp.ext
  refine (reflected_apply_ae_eq_fourierInv χ U hU _ hw hint).trans ?_
  refine EventuallyEq.trans (Eventually.of_forall fun t ↦ ?_)
    (SchwartzMap.coeFn_toLp (SchwartzMap.fourierMultiplierCLM ℂ (fun ξ ↦ star (phase(χ) ξ)) f) 2
      volume).symm
  rw [SchwartzMap.fourierMultiplierCLM_apply, SchwartzMap.fourierInv_coe,
    SchwartzMap.smulLeftCLM_apply (hasTemperateGrowth_star_criticalPhase χ)]
  rfl

/-- `2π i ξ (1 + 2π i ξ) ^ (-p) = (1 + 2π i ξ) ^ (1 - p) - (1 + 2π i ξ) ^ (-p)` for `p ≥ 1`. -/
private theorem two_pi_I_mul_one_add_zpow {p : ℕ} (hp : 1 ≤ p) (ξ : ℝ) :
    (2 * Real.pi * I * ξ) * (1 + 2 * Real.pi * I * ξ) ^ (-(p : ℤ)) =
      (1 + 2 * Real.pi * I * ξ) ^ (-((p - 1 : ℕ) : ℤ)) -
        (1 + 2 * Real.pi * I * ξ) ^ (-(p : ℤ)) := by
  have hw : (1 + 2 * Real.pi * I * ξ) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
  have hexp : (-((p - 1 : ℕ) : ℤ)) = 1 + (-(p : ℤ)) := by
    push_cast [Nat.cast_sub hp]
    ring
  rw [hexp, zpow_add₀ hw, zpow_one]
  ring

/-- Paper: Theorem 12.4.1.1, pp. 515–519, the reflected coordinates of the local trace.
For `p ≥ 3` the inverse Fourier transform `H_p` of the phase times `(1 + 2π i ξ) ^ (-p)` is
differentiable, and `H_p' = H_(p-1) - H_p`. With
`exists_one_add_pow_mul_norm_fourierInv_criticalPhase_mul_zpow_le` at `p - 1` and at `p`, the
derivative decays faster than every power. -/
theorem hasDerivAt_fourierInv_criticalPhase_mul_zpow (χ : PontryaginDual Jₛ) {p : ℕ} (hp : 3 ≤ p)
    (t : ℝ) :
    HasDerivAt (𝓕⁻ (fun ξ ↦ phase(χ) ξ * (1 + 2 * Real.pi * I * ξ) ^ (-(p : ℤ))))
      (𝓕⁻ (fun ξ ↦ phase(χ) ξ * (1 + 2 * Real.pi * I * ξ) ^ (-((p - 1 : ℕ) : ℤ))) t -
        𝓕⁻ (fun ξ ↦ phase(χ) ξ * (1 + 2 * Real.pi * I * ξ) ^ (-(p : ℤ))) t) t := by
  set G : ℝ → ℂ := fun ξ ↦ phase(χ) ξ * (1 + 2 * Real.pi * I * ξ) ^ (-(p : ℤ)) with hGdef
  set G₁ : ℝ → ℂ := fun ξ ↦ phase(χ) ξ * (1 + 2 * Real.pi * I * ξ) ^ (-((p - 1 : ℕ) : ℤ))
    with hG₁def
  have hG : Integrable G := (integrable_criticalPhase_mul_zpow (S := S) χ (by omega : 2 ≤ p)).1
  have hG₁ : Integrable G₁ :=
    (integrable_criticalPhase_mul_zpow (S := S) χ (by omega : 2 ≤ p - 1)).1
  have hrel (x : ℝ) : G₁ x - G x = (2 * Real.pi * I * x) * G x := by
    simp only [G, G₁]
    rw [← mul_sub, ← two_pi_I_mul_one_add_zpow (by omega : 1 ≤ p) x]
    ring
  have h2pi : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have hint : Integrable (fun x : ℝ ↦ x • G x) := by
    refine ((hG₁.sub hG).const_mul (2 * Real.pi * I)⁻¹).congr (ae_of_all _ fun x ↦ ?_)
    simp only [Pi.sub_apply]
    rw [hrel x, Complex.real_smul]
    field_simp
  have hd := (Real.hasDerivAt_fourier hG hint (-t)).scomp t (hasDerivAt_neg t)
  refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
  · exact Real.fourierInv_eq_fourier_neg G s
  · rw [Real.fourierInv_eq_fourier_neg G₁, Real.fourierInv_eq_fourier_neg G, Real.fourier_eq,
      Real.fourier_eq, Real.fourier_eq,
      ← integral_sub ((Real.fourierIntegral_convergent_iff (-t)).2 hG₁)
        ((Real.fourierIntegral_convergent_iff (-t)).2 hG), ← integral_smul]
    congr 1
    funext v
    rw [← smul_sub, hrel v]
    simp only [Circle.smul_def, smul_eq_mul, Complex.real_smul]
    push_cast
    ring

/-- Paper: Theorem 12.4.1.1, pp. 515–519, the reflected coordinates of the local trace.
For `U` as in `reflected_symm_ae_eq_fourierInv` and `p ≥ 3`, the vector `H = U* h_p`, for the
one-sided profile `h_p(t) = 1_{t > 0} t^(p-1) e^(-t) / (p-1)!`, has a differentiable representative
which, together with its derivative, decays faster than every power. -/
theorem reflected_symm_oneSidedGammaProfile_differentiable_rapidDecay (χ : PontryaginDual Jₛ)
    (U : Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ))
    (hU : ∀ v, ((𝓕 (U v) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume]
      fun ξ ↦ star (phase(χ) ξ) * ((𝓕 v : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ)
    {p : ℕ} (hp : 3 ≤ p) (n : ℕ) :
    ∃ H : ℝ → ℂ, ((U.symm ((memLp_two_oneSidedGammaProfile p).toLp _) :
        Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume] H ∧ Differentiable ℝ H ∧
      (∃ C : ℝ, ∀ t : ℝ, (1 + |t| ^ n) * ‖H t‖ ≤ C) ∧
      ∃ C : ℝ, ∀ t : ℝ, (1 + |t| ^ n) * ‖deriv H t‖ ≤ C := by
  refine ⟨𝓕⁻ (fun ξ ↦ phase(χ) ξ * (1 + 2 * Real.pi * I * ξ) ^ (-(p : ℤ))), ?_, ?_, ?_, ?_⟩
  · exact reflected_symm_ae_eq_fourierInv χ U hU _
      (fourier_toLp_oneSidedGammaProfile p (by omega))
      (integrable_criticalPhase_mul_zpow (S := S) χ (by omega : 2 ≤ p)).1
  · exact fun t ↦ (hasDerivAt_fourierInv_criticalPhase_mul_zpow χ hp t).differentiableAt
  · exact (exists_one_add_pow_mul_norm_fourierInv_criticalPhase_mul_zpow_le (S := S) χ
      (by omega : 2 ≤ p) n).1
  · obtain ⟨C, hC⟩ := (exists_one_add_pow_mul_norm_fourierInv_criticalPhase_mul_zpow_le (S := S) χ
      (by omega : 2 ≤ p) n).1
    obtain ⟨C₁, hC₁⟩ := (exists_one_add_pow_mul_norm_fourierInv_criticalPhase_mul_zpow_le
      (S := S) χ (by omega : 2 ≤ p - 1) n).1
    refine ⟨C₁ + C, fun t ↦ ?_⟩
    rw [(hasDerivAt_fourierInv_criticalPhase_mul_zpow χ hp t).deriv]
    calc (1 + |t| ^ n) * ‖_ - _‖
        ≤ (1 + |t| ^ n) * (‖𝓕⁻ (fun ξ ↦ phase(χ) ξ *
              (1 + 2 * Real.pi * I * ξ) ^ (-((p - 1 : ℕ) : ℤ))) t‖ +
            ‖𝓕⁻ (fun ξ ↦ phase(χ) ξ * (1 + 2 * Real.pi * I * ξ) ^ (-(p : ℤ))) t‖) := by
          gcongr
          exact norm_sub_le _ _
      _ ≤ C₁ + C := by
          rw [mul_add]
          exact add_le_add (hC₁ t) (hC t)

/-- Paper: Theorem 12.4.1.1, pp. 515–519, the reflected coordinates of the local trace.
Weighted `L²` moments of `U* φ`. For `U` as in `reflected_symm_ae_eq_fourierInv` and each `j`
there is a constant `B` such that, for every square-integrable `φ` whose moments `y ^ i φ(y)`,
`i ≤ j`, are integrable and differentiable with integrable derivatives,
`‖(2π t) ^ j (U* φ)(t)‖₂ ≤ B ∑_{i ≤ j} (‖y ^ i φ‖₁ + ‖(y ^ i φ)'‖₁)`.
Only one derivative of `φ` enters, so the bound is uniform over inputs with steep monotone
cutoffs, as for the rows `U*[b_N(y) h₂(u - y)]` of the cofinal projection comparison on #7354. -/
theorem reflected_symm_exists_eLpNorm_pow_mul_le (χ : PontryaginDual Jₛ)
    (U : Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ))
    (hU : ∀ v, ((𝓕 (U v) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume]
      fun ξ ↦ star (phase(χ) ξ) * ((𝓕 v : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ)
    (j : ℕ) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ (φ : ℝ → ℂ) (hφ : MemLp φ 2 volume),
      (∀ i ≤ j, Integrable (fun y : ℝ ↦ y ^ i • φ y)) →
      (∀ i ≤ j, Differentiable ℝ (fun y : ℝ ↦ y ^ i • φ y)) →
      (∀ i ≤ j, Integrable (deriv (fun y : ℝ ↦ y ^ i • φ y))) →
      eLpNorm (fun t : ℝ ↦ ((2 * Real.pi * t : ℝ) : ℂ) ^ j *
          ((U.symm (hφ.toLp φ) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) t) 2 volume ≤
        B * ∑ i ∈ Finset.range (j + 1), ENNReal.ofReal
          ((∫ y, ‖y ^ i • φ y‖) + ∫ y, ‖deriv (fun y : ℝ ↦ y ^ i • φ y) y‖) := by
  have hmb (k : ℕ) : ∃ C : ℝ, ∀ ξ, ‖iteratedDeriv k (phase(χ)) ξ‖ ≤
      C * (1 + Real.log (2 + |ξ|)) ^ k := by
    obtain ⟨C, -, hC⟩ := exists_norm_iteratedDeriv_criticalPhase_le (S := S) χ k
    exact ⟨C, hC⟩
  obtain ⟨B, hB, hmom⟩ := exists_eLpNorm_pow_mul_le_of_logSymbol (contDiff_criticalPhase χ) hmb j
  refine ⟨B, hB, fun φ hφ hφi hφd hφd' ↦ hmom _ φ hφi hφd hφd' ?_⟩
  have hφ1 : Integrable φ := by simpa using hφi 0 (Nat.zero_le _)
  have h1 := hU (U.symm (hφ.toLp φ))
  rw [U.apply_symm_apply] at h1
  have h2 := (reflected_fourier_L2_ae hφ1 hφ).1
  filter_upwards [h1, h2] with ξ h1 h2
  rw [h2, h1, ← mul_assoc, criticalPhase_mul_star, one_mul]

end TatePhase

end RiemannMasullo
