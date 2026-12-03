module

public import RiemannMasullo.Ch12_TraceGeometric.Sec4_ReflectedPhaseDecay
public import RiemannMasullo.Ch12_TraceGeometric.Sec4_SmoothMass
public import RiemannMasullo.ForMathlib.Analysis.Calculus.MonotoneDerivIntegral
public import RiemannMasullo.ForMathlib.Analysis.Fourier.L2Translation
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Row bounds for the reflected coordinates

Inputs to the cofinal projection comparison of Theorem 12.4.1.1 at positive Sobolev order
(#7354).

* **The reflected mask has total variation at most one.** In the reflected coordinate of #7854 the
  frequency cutoff `b p r = C_{γ p}(r)`, with `C_γ(r) = γ([r, ∞))` (`Isolated.avgCutoff`), acts on
  the log variable as the multiplier `b_N(x) = C_γ(e^{-x})`. It is monotone with values in `[0, 1]`,
  so its derivative is integrable with `∫ |b_N'| ≤ 1`, whatever the probability measure `γ`, so
  uniformly along the cofinal family (`integrable_and_integral_norm_deriv_reflectedMask_le_one`).
* **The reflected coordinate commutes with translations.** `U` multiplies Fourier transforms by the
  conjugate Tate phase, so `U` and `U*` commute with every translation of `L²(ℝ)`
  (`reflected_comp_add_right`, `reflected_symm_comp_add_right`).
* **Centred moments.** Hence the weighted bound of `reflected_symm_exists_eLpNorm_pow_mul_le` holds
  about every centre `u` with the same constant
  (`reflected_symm_exists_eLpNorm_centred_pow_mul_le`). For the rows
  `φ_u(y) = b(y) conj(h₂(u - y))` of the comparison, with `h₂` continuously differentiable and
  compactly supported and `b` a differentiable cutoff with `|b| ≤ 1` and `∫ |b'| ≤ 1`, the centred
  moment `‖(2π (t - u)) ^ j (U* φ_u)(t)‖₂` is bounded uniformly in `u` and `b`
  (`reflected_symm_row_exists_eLpNorm_centred_pow_mul_le` and its monotone and reflected-mask
  forms).
-/

@[expose] public noncomputable section

open Complex Filter Function MeasureTheory Set
open scoped FourierTransform ContDiff NNReal ENNReal Topology

namespace RiemannMasullo

section ReflectedMask

/-- Paper: Theorem 12.4.1.1, pp. 515–519. The frequency cutoff in the reflected coordinates.
For a finite measure `γ`, the reflected mask `x ↦ C_γ(e^{-x})` with `C_γ(r) = γ([r, ∞))` is
monotone in the log variable `x`. -/
theorem monotone_avgCutoff_exp_neg (γ : Measure ℝ) [IsFiniteMeasure γ] :
    Monotone fun x : ℝ ↦ Isolated.avgCutoff γ (Real.exp (-x)) := fun _ _ hxy ↦
  Isolated.avgCutoff_antitone γ (Real.exp_le_exp.mpr (neg_le_neg hxy))

/-- Paper: Theorem 12.4.1.1, pp. 515–519. The frequency cutoff in the reflected coordinates.
For a probability measure `γ`, the reflected mask `b_N(x) = C_γ(e^{-x})`, in the complex form in
which #7854 multiplies the reflected coordinate (`x ↦ b (Real.exp (-x))` with
`b r = (Isolated.avgCutoff γ r : ℂ)`), has an integrable derivative with `∫ |b_N'| ≤ 1`. The bound
does not depend on `γ`, so it is uniform along the cofinal family. No smoothness of `γ` is used. -/
theorem integrable_and_integral_norm_deriv_reflectedMask_le_one (γ : Measure ℝ)
    [IsProbabilityMeasure γ] :
    Integrable (deriv fun x : ℝ ↦ (Isolated.avgCutoff γ (Real.exp (-x)) : ℂ)) ∧
      (∫ x, ‖deriv (fun x : ℝ ↦ (Isolated.avgCutoff γ (Real.exp (-x)) : ℂ)) x‖) ≤ 1 :=
  integrable_and_integral_norm_deriv_ofReal_le_one_of_monotone (monotone_avgCutoff_exp_neg γ)
    (fun _ ↦ Isolated.avgCutoff_nonneg γ _) (fun _ ↦ Isolated.avgCutoff_le_one γ _)

/-- Paper: Theorem 12.4.1.1, pp. 515–519. The frequency cutoff in the reflected coordinates.
The variation bound along a family: for any family `γ p` of probability measures and
`b p r = (Isolated.avgCutoff (γ p) r : ℂ)`, as in `exists_sLocalTrace_sqrtPath_annularOrbitKernelFamily`,
every reflected mask `x ↦ b p (Real.exp (-x))` has an integrable derivative of `L¹` norm at most
one. -/
theorem integrable_and_integral_norm_deriv_reflectedMask_family_le_one {ι : Type*}
    (γ : ι → Measure ℝ) (hγ : ∀ p, IsProbabilityMeasure (γ p)) :
    let b (p : ι) (r : ℝ) : ℂ := Isolated.avgCutoff (γ p) r
    ∀ p, Integrable (deriv fun x : ℝ ↦ b p (Real.exp (-x))) ∧
      (∫ x, ‖deriv (fun x : ℝ ↦ b p (Real.exp (-x))) x‖) ≤ 1 := fun p ↦
  haveI := hγ p
  integrable_and_integral_norm_deriv_reflectedMask_le_one (γ p)

end ReflectedMask

section RowAux

/-- For `k` continuously differentiable with compact support, the products `b (· + u) k` with `b`
differentiable, `|b| ≤ 1` and `∫ |b'| ≤ 1` are integrable, differentiable with integrable derivative,
and their `L¹` norm plus that of their derivative is bounded uniformly in `u` and `b`. -/
private theorem exists_rowProduct_bound {k : ℝ → ℂ} (hk : ContDiff ℝ 1 k)
    (hkc : HasCompactSupport k) :
    ∃ A : ℝ, ∀ (u : ℝ) (b : ℝ → ℂ), Differentiable ℝ b → (∀ y, ‖b y‖ ≤ 1) →
      Integrable (deriv b) → (∫ y, ‖deriv b y‖) ≤ 1 →
      Integrable (fun y ↦ b (y + u) * k y) ∧ Differentiable ℝ (fun y ↦ b (y + u) * k y) ∧
        Integrable (deriv fun y ↦ b (y + u) * k y) ∧
        (∫ y, ‖b (y + u) * k y‖) + (∫ y, ‖deriv (fun y ↦ b (y + u) * k y) y‖) ≤ A := by
  obtain ⟨K, hK⟩ := hk.continuous.bounded_above_of_compact_support hkc
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  refine ⟨(∫ y, ‖k y‖) + (K + ∫ y, ‖deriv k y‖), fun u b hb hb1 hbi hbV ↦ ?_⟩
  have hkint : Integrable k := hk.continuous.integrable_of_hasCompactSupport hkc
  have hdkc : Continuous (deriv k) := hk.continuous_deriv le_rfl
  have hdkint : Integrable (deriv k) := hdkc.integrable_of_hasCompactSupport hkc.deriv
  have hkd : Differentiable ℝ k := hk.differentiable one_ne_zero
  have hbu : Continuous fun y ↦ b (y + u) := hb.continuous.comp (continuous_id.add continuous_const)
  have hderiv (y : ℝ) : HasDerivAt (fun y ↦ b (y + u) * k y)
      (deriv b (y + u) * k y + b (y + u) * deriv k y) y :=
    ((hb (y + u)).hasDerivAt.comp_add_const y u).mul (hkd y).hasDerivAt
  have hderiv_eq : (deriv fun y ↦ b (y + u) * k y) =
      fun y ↦ deriv b (y + u) * k y + b (y + u) * deriv k y :=
    funext fun y ↦ (hderiv y).deriv
  have hgint : Integrable (fun y ↦ b (y + u) * k y) :=
    hkint.norm.mono' (hbu.mul hk.continuous).aestronglyMeasurable (ae_of_all _ fun y ↦ by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hb1 _))
  have hbiu : Integrable (fun y ↦ deriv b (y + u)) := hbi.comp_add_right u
  have h₁ : Integrable (fun y ↦ deriv b (y + u) * k y) :=
    (hbiu.norm.const_mul K).mono' (hbiu.aestronglyMeasurable.mul hk.continuous.aestronglyMeasurable)
      (ae_of_all _ fun y ↦ by
        rw [norm_mul, mul_comm K]
        exact mul_le_mul_of_nonneg_left (hK y) (norm_nonneg _))
  have h₂ : Integrable (fun y ↦ b (y + u) * deriv k y) :=
    hdkint.norm.mono' (hbu.mul hdkc).aestronglyMeasurable (ae_of_all _ fun y ↦ by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hb1 _))
  have hdgint : Integrable (deriv fun y ↦ b (y + u) * k y) := by
    rw [hderiv_eq]
    exact h₁.add h₂
  refine ⟨hgint, fun y ↦ (hderiv y).differentiableAt, hdgint, ?_⟩
  have hI₁ : (∫ y, ‖b (y + u) * k y‖) ≤ ∫ y, ‖k y‖ :=
    integral_mono hgint.norm hkint.norm fun y ↦ by
      simp only
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hb1 _)
  have hI₂ : (∫ y, ‖deriv (fun y ↦ b (y + u) * k y) y‖) ≤
      ∫ y, (K * ‖deriv b (y + u)‖ + ‖deriv k y‖) := by
    refine integral_mono hdgint.norm ((hbiu.norm.const_mul K).add hdkint.norm) fun y ↦ ?_
    simp only
    rw [hderiv_eq]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, mul_comm K]
      exact mul_le_mul_of_nonneg_left (hK y) (norm_nonneg _)
    · rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hb1 _)
  have hI₃ : (∫ y, (K * ‖deriv b (y + u)‖ + ‖deriv k y‖)) =
      K * (∫ y, ‖deriv b y‖) + ∫ y, ‖deriv k y‖ := by
    rw [integral_add (hbiu.norm.const_mul K) hdkint.norm, integral_const_mul,
      integral_add_right_eq_self (μ := volume) (fun y ↦ ‖deriv b y‖) u]
  have hI₄ : K * (∫ y, ‖deriv b y‖) ≤ K := mul_le_of_le_one_right hK0 hbV
  linarith

end RowAux

section RowMemLp

/-- Paper: Theorem 12.4.1.1, pp. 515–519. The rows of the cofinal projection comparison.
For a continuous `b` and a continuous compactly supported `h₂`, the row
`φ_u(y) = b(y) conj(h₂(u - y))` is continuous with compact support, so it lies in every `Lᵖ`. This
supplies the `MemLp` hypothesis of the row bounds below. -/
theorem memLp_row {b : ℝ → ℂ} (hb : Continuous b) {h₂ : ℝ → ℂ} (hh₂ : Continuous h₂)
    (hc : HasCompactSupport h₂) (u : ℝ) (p : ℝ≥0∞) :
    MemLp (fun y ↦ b y * star (h₂ (u - y))) p volume := by
  have hcont : Continuous fun y ↦ b y * star (h₂ (u - y)) :=
    hb.mul (continuous_star.comp (hh₂.comp (continuous_const.sub continuous_id)))
  have hshift : (fun y : ℝ ↦ h₂ (u - y)) =
      h₂ ∘ ((Homeomorph.neg ℝ).trans (Homeomorph.addLeft u)) := by
    funext y
    simp [sub_eq_add_neg]
  have h₁ : HasCompactSupport (fun y : ℝ ↦ h₂ (u - y)) := by
    rw [hshift]
    exact hc.comp_homeomorph _
  have h₂' : HasCompactSupport (fun y : ℝ ↦ star (h₂ (u - y))) := h₁.comp_left (star_zero _)
  exact hcont.memLp_of_hasCompactSupport (HasCompactSupport.mul_left (f := b) h₂')

end RowMemLp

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

/-- Paper: Theorem 12.4.1.1, pp. 515–519. The reflected coordinates of the local trace.
For `U` as in `reflected_symm_ae_eq_fourierInv`, multiplying Fourier transforms by the conjugate
Tate phase, `U` commutes with every translation `v ↦ v (· + a)` of `L²(ℝ)`. -/
theorem reflected_comp_add_right (χ : PontryaginDual Jₛ)
    (U : Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ))
    (hU : ∀ v, ((𝓕 (U v) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume]
      fun ξ ↦ star (phase(χ) ξ) * ((𝓕 v : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ)
    (a : ℝ) (v : Lp ℂ 2 (volume : Measure ℝ)) :
    U (Lp.compMeasurePreserving (fun x : ℝ ↦ x + a) (measurePreserving_add_right volume a) v) =
      Lp.compMeasurePreserving (fun x : ℝ ↦ x + a) (measurePreserving_add_right volume a)
        (U v) :=
  fourierMultiplier_comp_add_right (U := U) (m := fun ξ ↦ star (phase(χ) ξ)) hU a v

/-- Paper: Theorem 12.4.1.1, pp. 515–519. The reflected coordinates of the local trace.
For `U` as in `reflected_symm_ae_eq_fourierInv`, the adjoint `U*` commutes with every translation
`w ↦ w (· + a)` of `L²(ℝ)`. -/
theorem reflected_symm_comp_add_right (χ : PontryaginDual Jₛ)
    (U : Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ))
    (hU : ∀ v, ((𝓕 (U v) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume]
      fun ξ ↦ star (phase(χ) ξ) * ((𝓕 v : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ)
    (a : ℝ) (w : Lp ℂ 2 (volume : Measure ℝ)) :
    U.symm (Lp.compMeasurePreserving (fun x : ℝ ↦ x + a) (measurePreserving_add_right volume a)
        w) =
      Lp.compMeasurePreserving (fun x : ℝ ↦ x + a) (measurePreserving_add_right volume a)
        (U.symm w) :=
  fourierMultiplier_symm_comp_add_right U (m := fun ξ ↦ star (phase(χ) ξ)) hU a w

/-- Paper: Theorem 12.4.1.1, pp. 515–519. The reflected coordinates of the local trace.
Weighted `L²` moments of `U* φ` about an arbitrary centre `u`. For `U` as in
`reflected_symm_ae_eq_fourierInv` and each `j` there is one constant `B`, the same for every
centre `u`, such that for every square-integrable `φ` whose recentred moments
`y ^ i φ(y + u)`, `i ≤ j`, are integrable and differentiable with integrable derivatives,
`‖(2π (t - u)) ^ j (U* φ)(t)‖₂ ≤ B ∑_{i ≤ j} (‖y ^ i φ(· + u)‖₁ + ‖(y ^ i φ(· + u))'‖₁)`.
The proof moves the centre to `0` with `reflected_symm_comp_add_right` and applies
`reflected_symm_exists_eLpNorm_pow_mul_le`. -/
theorem reflected_symm_exists_eLpNorm_centred_pow_mul_le (χ : PontryaginDual Jₛ)
    (U : Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ))
    (hU : ∀ v, ((𝓕 (U v) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume]
      fun ξ ↦ star (phase(χ) ξ) * ((𝓕 v : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ)
    (j : ℕ) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ (u : ℝ) (φ : ℝ → ℂ) (hφ : MemLp φ 2 volume),
      (∀ i ≤ j, Integrable (fun y : ℝ ↦ y ^ i • φ (y + u))) →
      (∀ i ≤ j, Differentiable ℝ (fun y : ℝ ↦ y ^ i • φ (y + u))) →
      (∀ i ≤ j, Integrable (deriv (fun y : ℝ ↦ y ^ i • φ (y + u)))) →
      eLpNorm (fun t : ℝ ↦ ((2 * Real.pi * (t - u) : ℝ) : ℂ) ^ j *
          ((U.symm (hφ.toLp φ) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) t) 2 volume ≤
        B * ∑ i ∈ Finset.range (j + 1), ENNReal.ofReal
          ((∫ y, ‖y ^ i • φ (y + u)‖) + ∫ y, ‖deriv (fun y : ℝ ↦ y ^ i • φ (y + u)) y‖) := by
  obtain ⟨B, hB, hmom⟩ := reflected_symm_exists_eLpNorm_pow_mul_le χ U hU j
  refine ⟨B, hB, fun u φ hφ hi hd hd' ↦ ?_⟩
  have hmp := measurePreserving_add_right (volume : Measure ℝ) u
  have hmp' := measurePreserving_add_right (volume : Measure ℝ) (-u)
  have hψ : MemLp (fun y ↦ φ (y + u)) 2 volume := hφ.comp_measurePreserving hmp
  have key := hmom (fun y ↦ φ (y + u)) hψ hi hd hd'
  refine le_trans (le_of_eq ?_) key
  -- `φ` is the translate of `ψ = φ (· + u)` by `-u`.
  have hrel : hφ.toLp φ =
      Lp.compMeasurePreserving (fun x : ℝ ↦ x + -u) hmp' (hψ.toLp fun y ↦ φ (y + u)) := by
    apply Lp.ext
    refine hφ.coeFn_toLp.trans ?_
    refine EventuallyEq.trans ?_ (Lp.coeFn_compMeasurePreserving _ _).symm
    have h := hmp'.quasiMeasurePreserving.ae_eq_comp hψ.coeFn_toLp
    filter_upwards [h] with x hx
    simp only [Function.comp_apply] at hx ⊢
    rw [hx, neg_add_cancel_right]
  rw [hrel, reflected_symm_comp_add_right χ U hU]
  set G := U.symm (hψ.toLp fun y ↦ φ (y + u))
  have hG : AEStronglyMeasurable (fun s : ℝ ↦ ((2 * Real.pi * s : ℝ) : ℂ) ^ j *
      ((G : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) s) volume :=
    ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).pow j
      ).aestronglyMeasurable.mul (Lp.aestronglyMeasurable G)
  rw [← eLpNorm_comp_measurePreserving hG hmp']
  apply eLpNorm_congr_ae
  filter_upwards [Lp.coeFn_compMeasurePreserving G hmp'] with t ht
  simp only [Function.comp_apply] at ht ⊢
  rw [ht, sub_eq_add_neg]

/-- Paper: Theorem 12.4.1.1, pp. 515–519. The reflected coordinates of the local trace.
Uniform centred moments of the rows of the cofinal projection comparison. Fix `U` as in
`reflected_symm_ae_eq_fourierInv`, a continuously differentiable compactly supported `h₂` and
`j`. There is one constant `C` such that for every centre `u` and every differentiable cutoff `b`
with `|b| ≤ 1`, integrable derivative and `∫ |b'| ≤ 1`, the row `φ_u(y) = b(y) conj(h₂(u - y))`
satisfies `‖(2π (t - u)) ^ j (U* φ_u)(t)‖₂ ≤ C`. -/
theorem reflected_symm_row_exists_eLpNorm_centred_pow_mul_le (χ : PontryaginDual Jₛ)
    (U : Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ))
    (hU : ∀ v, ((𝓕 (U v) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume]
      fun ξ ↦ star (phase(χ) ξ) * ((𝓕 v : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ)
    {h₂ : ℝ → ℂ} (hh₂ : ContDiff ℝ 1 h₂) (hc : HasCompactSupport h₂) (j : ℕ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (u : ℝ) (b : ℝ → ℂ), Differentiable ℝ b → (∀ y, ‖b y‖ ≤ 1) →
      Integrable (deriv b) → (∫ y, ‖deriv b y‖) ≤ 1 →
      ∀ hφ : MemLp (fun y ↦ b y * star (h₂ (u - y))) 2 volume,
      eLpNorm (fun t : ℝ ↦ ((2 * Real.pi * (t - u) : ℝ) : ℂ) ^ j *
          ((U.symm (hφ.toLp _) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) t) 2 volume ≤ C := by
  obtain ⟨B, hB, hmom⟩ := reflected_symm_exists_eLpNorm_centred_pow_mul_le χ U hU j
  -- The recentred moments are `b (· + u)` times the fixed functions `k i y = y ^ i conj(h₂(-y))`.
  let k (i : ℕ) (y : ℝ) : ℂ := y ^ i • star (h₂ (-y))
  have hstar : ContDiff ℝ 1 (fun y : ℝ ↦ star (h₂ (-y))) :=
    Complex.conjCLE.contDiff.comp (hh₂.comp contDiff_neg)
  have hkd (i : ℕ) : ContDiff ℝ 1 (k i) := (contDiff_id.pow i).smul hstar
  have hkc (i : ℕ) : HasCompactSupport (k i) := by
    have h₁ : HasCompactSupport (fun y : ℝ ↦ h₂ (-y)) :=
      hc.comp_homeomorph (Homeomorph.neg ℝ)
    have h₂' : HasCompactSupport (fun y : ℝ ↦ star (h₂ (-y))) :=
      h₁.comp_left (star_zero _)
    exact HasCompactSupport.smul_left (f := fun y : ℝ ↦ y ^ i) h₂'
  choose A hA using fun i ↦ exists_rowProduct_bound (hkd i) (hkc i)
  refine ⟨B * ∑ i ∈ Finset.range (j + 1), ENNReal.ofReal (A i),
    ENNReal.mul_ne_top hB (ENNReal.sum_ne_top.mpr fun _ _ ↦ ENNReal.ofReal_ne_top),
    fun u b hb hb1 hbi hbV hφ ↦ ?_⟩
  have hformpt (i : ℕ) (y : ℝ) : y ^ i • (b (y + u) * star (h₂ (u - (y + u)))) =
      b (y + u) * k i y := by
    have hy : u - (y + u) = -y := by ring
    simp only [k, hy]
    rw [mul_smul_comm]
  have hform (i : ℕ) : (fun y : ℝ ↦ y ^ i • (b (y + u) * star (h₂ (u - (y + u))))) =
      fun y ↦ b (y + u) * k i y :=
    funext (hformpt i)
  have hrow (i : ℕ) := hA i u b hb hb1 hbi hbV
  refine (hmom u _ hφ (fun i _ ↦ ?_) (fun i _ ↦ ?_) (fun i _ ↦ ?_)).trans ?_
  · rw [hform i]
    exact (hrow i).1
  · rw [hform i]
    exact (hrow i).2.1
  · rw [hform i]
    exact (hrow i).2.2.1
  · gcongr with i hi
    simp only [hformpt i]
    exact (hrow i).2.2.2

/-- Paper: Theorem 12.4.1.1, pp. 515–519. The reflected coordinates of the local trace.
The row bound for monotone cutoffs. Fix `U`, a continuously differentiable compactly supported `h₂`
and `j`. There is one constant `C` such that for every centre `u` and every monotone
differentiable `b : ℝ → ℝ` with values in `[0, 1]`, the row `φ_u(y) = b(y) conj(h₂(u - y))`
satisfies `‖(2π (t - u)) ^ j (U* φ_u)(t)‖₂ ≤ C`. -/
theorem reflected_symm_monotoneRow_exists_eLpNorm_centred_pow_mul_le (χ : PontryaginDual Jₛ)
    (U : Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ))
    (hU : ∀ v, ((𝓕 (U v) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume]
      fun ξ ↦ star (phase(χ) ξ) * ((𝓕 v : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ)
    {h₂ : ℝ → ℂ} (hh₂ : ContDiff ℝ 1 h₂) (hc : HasCompactSupport h₂) (j : ℕ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (u : ℝ) (b : ℝ → ℝ), Monotone b → Differentiable ℝ b →
      (∀ y, b y ∈ Icc (0 : ℝ) 1) →
      ∀ hφ : MemLp (fun y ↦ (b y : ℂ) * star (h₂ (u - y))) 2 volume,
      eLpNorm (fun t : ℝ ↦ ((2 * Real.pi * (t - u) : ℝ) : ℂ) ^ j *
          ((U.symm (hφ.toLp _) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) t) 2 volume ≤ C := by
  obtain ⟨C, hC, hrow⟩ := reflected_symm_row_exists_eLpNorm_centred_pow_mul_le χ U hU hh₂ hc j
  refine ⟨C, hC, fun u b hmono hb hb01 hφ ↦ ?_⟩
  obtain ⟨hbi, hbV⟩ := integrable_and_integral_norm_deriv_ofReal_le_one_of_monotone hmono
    (fun y ↦ (hb01 y).1) (fun y ↦ (hb01 y).2)
  refine hrow u (fun y ↦ (b y : ℂ)) (Complex.ofRealCLM.differentiable.comp hb) (fun y ↦ ?_)
    hbi hbV hφ
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hb01 y).1]
  exact (hb01 y).2

/-- Paper: Theorem 12.4.1.1, pp. 515–519. The reflected coordinates of the local trace.
The row bound for the reflected masks of #7854. Fix `U`, a continuously differentiable compactly
supported `h₂` and `j`. There is one constant `C` such that for every centre `u` and every
probability measure `γ` whose cutoff `r ↦ (Isolated.avgCutoff γ r : ℂ)` is differentiable, the row
`φ_u(y) = C_γ(e^{-y}) conj(h₂(u - y))` satisfies `‖(2π (t - u)) ^ j (U* φ_u)(t)‖₂ ≤ C`. -/
theorem reflected_symm_maskRow_exists_eLpNorm_centred_pow_mul_le (χ : PontryaginDual Jₛ)
    (U : Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ))
    (hU : ∀ v, ((𝓕 (U v) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume]
      fun ξ ↦ star (phase(χ) ξ) * ((𝓕 v : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ)
    {h₂ : ℝ → ℂ} (hh₂ : ContDiff ℝ 1 h₂) (hc : HasCompactSupport h₂) (j : ℕ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (u : ℝ) (γ : Measure ℝ) [IsProbabilityMeasure γ],
      Differentiable ℝ (fun r : ℝ ↦ (Isolated.avgCutoff γ r : ℂ)) →
      ∀ hφ : MemLp (fun y ↦ (Isolated.avgCutoff γ (Real.exp (-y)) : ℂ) * star (h₂ (u - y)))
        2 volume,
      eLpNorm (fun t : ℝ ↦ ((2 * Real.pi * (t - u) : ℝ) : ℂ) ^ j *
          ((U.symm (hφ.toLp _) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) t) 2 volume ≤ C := by
  obtain ⟨C, hC, hrow⟩ := reflected_symm_row_exists_eLpNorm_centred_pow_mul_le χ U hU hh₂ hc j
  refine ⟨C, hC, fun u γ _ hγd hφ ↦ ?_⟩
  obtain ⟨hbi, hbV⟩ := integrable_and_integral_norm_deriv_reflectedMask_le_one γ
  refine hrow u (fun y ↦ (Isolated.avgCutoff γ (Real.exp (-y)) : ℂ))
    (hγd.comp (Real.differentiable_exp.comp differentiable_neg)) (fun y ↦ ?_) hbi hbV hφ
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Isolated.avgCutoff_nonneg γ _)]
  exact Isolated.avgCutoff_le_one γ _

end TatePhase

end RiemannMasullo
