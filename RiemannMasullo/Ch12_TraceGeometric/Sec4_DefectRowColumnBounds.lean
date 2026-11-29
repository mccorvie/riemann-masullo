module

public import RiemannMasullo.Ch12_TraceGeometric.Sec4_WeightedLogTransport
public import RiemannMasullo.Ch12_TraceGeometric.Sec4_AnnularWeightTransport
public import RiemannMasullo.Ch12_TraceGeometric.Sec4_SobolevWeightPeetre
public import RiemannMasullo.Ch12_TraceGeometric.Sec4_ReflectedRowBounds

/-!
# Row and column bounds for the projection defect of Theorem 12.4.1.1

Inputs to the cofinal projection comparison of Theorem 12.4.1.1 at positive Sobolev order
(#7354). The defect trace `tr (E A₀)`, `E = (J P - J) L`, is bounded by
`norm_hilbertTrace_projectionDefect_le_sum_factors` through a factorization `A₀ = ∑ᵢ Xᵢ Yᵢ`
whose columns are the lifts of the masked translates `m · H(· - u)` and whose rows are
`J* T* φ_u`, `φ_u(y) = b(y) conj(ψ(u - y))`; `hilbertSchmidt_analysisOperator` turns each
Hilbert–Schmidt sum into `∫ ‖e_u‖² du`, and the region limits of `MaskedTranslateEnergy` need the
bounds proved here. Write `w_s(t) = intervalSobolevDensity 0 0 s t = (1 + t²)^{s/2}`, `ℓ` for the
logarithmic norm, `W(s) = L²(ν(s))` and `R = 1 - P` for the orthogonal projection `P` onto a
closed subspace (the band).

* **Column norms** (Lemma 1). A vector of `W(s)` that is the lift `d⁻¹ χ⁻¹ v ∘ ℓ` of a function
  `v` of the logarithmic norm has `‖f‖² = ∫ (1 + t²)^{s/2} ‖v t‖² dt`
  (`integrable_and_sq_norm_eq_integral_of_ae_eq_logLift`). The annular lift of an order-zero lift
  is the weighted lift of the vector cut off to `[-log Λ, log Λ]`
  (`annularLift_orderZeroLift_ae_eq`), so its norm is the weighted `L²` norm, not the flat one
  (`sq_norm_annularLift_orderZeroLift_eq`, `sq_norm_annularLift_orderZeroLift_sub_weightedLift_eq`).
  For masked translates `v = m · H(· - u)` these are exactly the energies `E_in`, `E_out` of the
  region limits for the effective mask `1_{[-log Λ, log Λ]} m`
  (`sq_norm_annularLift_orderZeroLift_maskedTranslate_eq_indicator`, `…_sub_eq_indicator`), which
  is `m` itself when `m` vanishes for `|t| > log Λ`
  (`sq_norm_annularLift_orderZeroLift_maskedTranslate_eq`, `…_sub_eq`). The columns `R L Lf v` are
  bounded by them (`sq_norm_complement_annularLift_orderZeroLift_maskedTranslate_le`, and
  `…_le_of_mem` when the unmasked translate lifts into the band, each with an `_indicator` form).
* **Rows normalized at the centre** (Lemma 2). `J*` divides by `w_s`
  (`inclusion_adjoint_ae_eq_div_intervalSobolevDensity`). Subtracting the band vector
  `w_s(u)⁻¹ Ls (U* φ_u)` leaves the weighted lift of `U* φ_u · (w_s⁻¹ - w_s(u)⁻¹)`, whose norm is
  bounded by Peetre's inequality (`exists_integral_weight_mul_sq_norm_mul_sq_inv_sub_le`) and the
  uniform centred moments of the rows (`reflected_symm_row_exists_integral_peetre_mul_sq_norm_le`):
  `‖J* Lf (U* φ_u) - w_s(u)⁻¹ Ls G‖² ≤ C (1 + u²)^{-(s+2)/2}` with `C` uniform in `u` and the
  mask (`exists_sq_norm_inclusion_adjoint_reflectedRow_sub_le`), hence the same bound for
  `‖R J* Lf (U* φ_u)‖²` (`exists_sq_norm_complement_inclusion_adjoint_reflectedRow_le` and its
  forms for monotone masks and for the reflected masks `C_γ(e^{-y})`).
* **Row support** (Lemma 3). If `b = 0` on `(-∞, a)` and `ψ = 0` on `(-∞, -M)`, the rows vanish
  for `u < a - M` (`reflectedRow_eq_zero_of_lt`,
  `complement_inclusion_adjoint_reflectedRow_eq_zero_of_lt`).
-/

@[expose] public noncomputable section

open Filter Function IsDedekindDomain MeasureTheory NumberField Set
open scoped ENNReal FourierTransform NNReal NumberField.AdeleRing InnerProductSpace

namespace RiemannMasullo

section General

/-- The squared norm of an element of `L²(μ)` is the integral of its squared pointwise norm. -/
private theorem sq_norm_Lp_two_eq_integral'' {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (f : Lp ℂ 2 μ) : ‖f‖ ^ 2 = ∫ u, ‖f u‖ ^ 2 ∂μ := by
  rw [@norm_sq_eq_re_inner ℂ, MeasureTheory.L2.inner_def, ← integral_re (L2.integrable_inner f f)]
  exact integral_congr_ae (Eventually.of_forall fun u ↦ inner_self_eq_norm_sq (𝕜 := ℂ) (f u))

/-- A function with finite `L²` norm bound has square integrable norm, and the integral of the
square is bounded by the square of the bound. -/
private theorem integrable_sq_norm_and_integral_le_of_eLpNorm_le {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : X → ℂ} (hf : AEStronglyMeasurable f μ) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hle : eLpNorm f 2 μ ≤ C) :
    Integrable (fun x ↦ ‖f x‖ ^ 2) μ ∧ ∫ x, ‖f x‖ ^ 2 ∂μ ≤ C.toReal ^ 2 := by
  have hmem : MemLp f 2 μ := hle.trans_lt hC.lt_top
  refine ⟨(memLp_two_iff_integrable_sq_norm hf).mp hmem, ?_⟩
  have h1 : ‖hmem.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
    rw [sq_norm_Lp_two_eq_integral'']
    refine integral_congr_ae ?_
    filter_upwards [hmem.coeFn_toLp] with x hx
    rw [hx]
  rw [← h1, Lp.norm_toLp]
  have h2 : (eLpNorm f 2 μ).toReal ≤ C.toReal := ENNReal.toReal_mono hC hle
  exact pow_le_pow_left₀ ENNReal.toReal_nonneg h2 2

/-- Paper: Theorem 12.4.1.1, pp. 515–519. The complement `R = 1 - P` of the orthogonal projection
`P` onto a closed subspace `K` satisfies `‖R x‖ ≤ ‖x - v‖` for every `v ∈ K`: a vector of the band
can be subtracted before `R` is applied. -/
theorem norm_one_sub_starProjection_apply_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (K : Submodule ℂ E) [K.HasOrthogonalProjection] (x v : E)
    (hv : v ∈ K) : ‖((1 : E →L[ℂ] E) - K.starProjection) x‖ ≤ ‖x - v‖ := by
  have h : ((1 : E →L[ℂ] E) - K.starProjection) x = x - K.starProjection x := rfl
  rw [h, Submodule.starProjection_minimal]
  have hbounded : BddBelow (Set.range fun w : K ↦ ‖x - (w : E)‖) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨w, rfl⟩
    exact norm_nonneg _
  exact ciInf_le hbounded ⟨v, hv⟩

/-- Paper: Theorem 12.4.1.1, pp. 515–519. The rows of the projection defect vanish to the left
of the frequency cutoff. If `b = 0` on `(-∞, a)` and `ψ = 0` on `(-∞, -M)` (for instance `ψ`
supported in `[-M, M]`), then the reflected row `y ↦ b(y) conj(ψ(u - y))` vanishes identically for
every `u < a - M`: for `y < a` the factor `b(y)` vanishes, and for `y ≥ a` one has
`u - y < -M`. -/
theorem reflectedRow_eq_zero_of_lt {b ψ : ℝ → ℂ} {a M : ℝ} (hb : ∀ y, y < a → b y = 0)
    (hψ : ∀ x, x < -M → ψ x = 0) {u : ℝ} (hu : u < a - M) :
    (fun y ↦ b y * star (ψ (u - y))) = 0 := by
  funext y
  by_cases hy : y < a
  · simp [hb y hy]
  · have hx : u - y < -M := by linarith [not_lt.mp hy]
    simp [hψ _ hx]

/-- Paper: Theorem 12.4.1.1, pp. 515–519. Under the hypotheses of `reflectedRow_eq_zero_of_lt`,
the `L²` class of the reflected row is zero for `u < a - M`. -/
theorem toLp_reflectedRow_eq_zero_of_lt {b ψ : ℝ → ℂ} {a M : ℝ} (hb : ∀ y, y < a → b y = 0)
    (hψ : ∀ x, x < -M → ψ x = 0) {u : ℝ} (hu : u < a - M)
    (hφ : MemLp (fun y ↦ b y * star (ψ (u - y))) 2 volume) :
    hφ.toLp _ = 0 := by
  apply Lp.ext
  refine hφ.coeFn_toLp.trans ?_
  rw [reflectedRow_eq_zero_of_lt hb hψ hu]
  exact (Lp.coeFn_zero ℂ 2 volume).symm

/-- Paper: Theorem 12.4.1.1, pp. 515–519. The Peetre comparison of the row energy, integrated.
Let `s ≥ 0` and `w_s(t) = intervalSobolevDensity 0 0 s t = (1 + t²)^{s/2}`. There is
`C ≥ 0` such that for every centre `u` and every `g` with
`t ↦ (1 + (t - u)²)^{(s+2)/2} ‖g t‖²` integrable,
`∫ w_s(t) ‖g t‖² (w_s(t)⁻¹ - w_s(u)⁻¹)² dt ≤
C (1 + u²)^{-(s+2)/2} ∫ (1 + (t - u)²)^{(s+2)/2} ‖g t‖² dt`,
the left integrand being integrable. This is the weighted norm of `g / w_s - g / w_s(u)`, the row
of the projection defect after the band vector `g / w_s(u)` is subtracted. -/
theorem exists_integral_weight_mul_sq_norm_mul_sq_inv_sub_le {s : ℝ} (hs : 0 ≤ s) :
    ∃ C, 0 ≤ C ∧ ∀ (u : ℝ) (g : ℝ → ℂ), AEStronglyMeasurable g volume →
      Integrable (fun t ↦ (1 + (t - u) ^ 2) ^ ((s + 2) / 2) * ‖g t‖ ^ 2) →
      Integrable (fun t ↦ (1 + t ^ 2) ^ (s / 2) * ‖g t‖ ^ 2 *
          ((intervalSobolevDensity 0 0 s t)⁻¹ - (intervalSobolevDensity 0 0 s u)⁻¹) ^ 2) ∧
        ∫ t, (1 + t ^ 2) ^ (s / 2) * ‖g t‖ ^ 2 *
            ((intervalSobolevDensity 0 0 s t)⁻¹ - (intervalSobolevDensity 0 0 s u)⁻¹) ^ 2 ≤
          C * (1 + u ^ 2) ^ (-(s + 2) / 2) *
            ∫ t, (1 + (t - u) ^ 2) ^ ((s + 2) / 2) * ‖g t‖ ^ 2 := by
  obtain ⟨C, hC, hP⟩ := exists_sq_inv_intervalSobolevDensity_sub_inv_mul_le hs
  refine ⟨C, hC, fun u g hg hgi ↦ ?_⟩
  have hpt (t : ℝ) : (1 + t ^ 2) ^ (s / 2) * ‖g t‖ ^ 2 *
      ((intervalSobolevDensity 0 0 s t)⁻¹ - (intervalSobolevDensity 0 0 s u)⁻¹) ^ 2 ≤
      C * (1 + u ^ 2) ^ (-(s + 2) / 2) * ((1 + (t - u) ^ 2) ^ ((s + 2) / 2) * ‖g t‖ ^ 2) := by
    have h := hP t u
    rw [intervalSobolevDensity_zero_zero s t] at h
    calc (1 + t ^ 2) ^ (s / 2) * ‖g t‖ ^ 2 *
          ((intervalSobolevDensity 0 0 s t)⁻¹ - (intervalSobolevDensity 0 0 s u)⁻¹) ^ 2
        = ‖g t‖ ^ 2 * (((intervalSobolevDensity 0 0 s t)⁻¹ -
            (intervalSobolevDensity 0 0 s u)⁻¹) ^ 2 * (1 + t ^ 2) ^ (s / 2)) := by ring
      _ ≤ ‖g t‖ ^ 2 * (C * (1 + u ^ 2) ^ (-(s + 2) / 2) * (1 + (t - u) ^ 2) ^ ((s + 2) / 2)) := by
          rw [intervalSobolevDensity_zero_zero s t]
          exact mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by ring
  have hmeas : AEStronglyMeasurable (fun t ↦ (1 + t ^ 2) ^ (s / 2) * ‖g t‖ ^ 2 *
      ((intervalSobolevDensity 0 0 s t)⁻¹ - (intervalSobolevDensity 0 0 s u)⁻¹) ^ 2) volume := by
    have hw : Continuous fun t : ℝ ↦ (intervalSobolevDensity 0 0 s t)⁻¹ := by
      simp only [intervalSobolevDensity_zero_zero]
      exact Continuous.inv₀ (by fun_prop) fun t ↦ (Real.rpow_pos_of_pos (by positivity) _).ne'
    refine ((Continuous.aestronglyMeasurable (by fun_prop)).mul (hg.norm.pow 2)).mul
      ((hw.sub continuous_const).pow 2).aestronglyMeasurable
  have hdom : Integrable fun t ↦
      C * (1 + u ^ 2) ^ (-(s + 2) / 2) * ((1 + (t - u) ^ 2) ^ ((s + 2) / 2) * ‖g t‖ ^ 2) :=
    hgi.const_mul _
  have hint : Integrable (fun t ↦ (1 + t ^ 2) ^ (s / 2) * ‖g t‖ ^ 2 *
      ((intervalSobolevDensity 0 0 s t)⁻¹ - (intervalSobolevDensity 0 0 s u)⁻¹) ^ 2) :=
    hdom.mono' hmeas (Eventually.of_forall fun t ↦ by
      rw [Real.norm_of_nonneg (by positivity)]
      exact hpt t)
  refine ⟨hint, ?_⟩
  rw [← integral_const_mul]
  exact integral_mono hint hdom hpt

end General

section TatePhase

set_option quotPrecheck false

variable {F : Type*} [Field F] [NumberField F]
variable {S : Finset (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F))}

local notation "Jₛ" => SIdeleQuotient F S
local notation "circleToComplex" => (⟨Circle.coeHom, continuous_subtype_val⟩ : Circle →ₜ* ℂ)
local notation "mₛ" => sIdeleQuotientNorm F S
local notation "hmₛ" => (isProperMap_sIdeleQuotientNorm F S).continuous
local notation "chartₛ(" χ ")" =>
  quasiCharacterNormTwist (G := Jₛ) mₛ hmₛ ((circleToComplex).comp χ)
local notation "phase(" χ ")" => fun ξ : ℝ ↦
  sLocalRhoFactor (chartₛ(χ) ((1 / 2 : ℂ) - ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I))

/-- Paper: Theorem 12.4.1.1, pp. 515–519. The reflected coordinates of the local trace.
Uniform Peetre moments of the rows of the cofinal projection comparison. Fix `U` as in
`reflected_symm_ae_eq_fourierInv`, a continuously differentiable compactly supported `ψ`, and
`s : ℝ`. There is one constant `C` such that for every centre `u` and every differentiable cutoff
`b` with `|b| ≤ 1`, integrable derivative and `∫ |b'| ≤ 1`, the function `g_u = U* φ_u` of the
row `φ_u(y) = b(y) conj(ψ(u - y))` satisfies
`∫ (1 + (t - u)²)^{(s+2)/2} ‖g_u(t)‖² dt ≤ C`, the integrand being integrable. The proof bounds
`(1 + (t - u)²)^{(s+2)/2}` by `2^{K-1} (1 + (2π (t - u))^{2K})`, `K = ⌈(s+2)/2⌉`, and applies the
centred moments `j = 0` and `j = K` of `reflected_symm_row_exists_eLpNorm_centred_pow_mul_le`. -/
theorem reflected_symm_row_exists_integral_peetre_mul_sq_norm_le (χ : PontryaginDual Jₛ)
    (U : Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ))
    (hU : ∀ v, ((𝓕 (U v) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume]
      fun ξ ↦ star (phase(χ) ξ) * ((𝓕 v : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ)
    {ψ : ℝ → ℂ} (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) (s : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ (u : ℝ) (b : ℝ → ℂ), Differentiable ℝ b → (∀ y, ‖b y‖ ≤ 1) →
      Integrable (deriv b) → (∫ y, ‖deriv b y‖) ≤ 1 →
      ∀ hφ : MemLp (fun y ↦ b y * star (ψ (u - y))) 2 volume,
      Integrable (fun t ↦ (1 + (t - u) ^ 2) ^ ((s + 2) / 2) *
          ‖((U.symm (hφ.toLp _) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) t‖ ^ 2) ∧
        ∫ t, (1 + (t - u) ^ 2) ^ ((s + 2) / 2) *
          ‖((U.symm (hφ.toLp _) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) t‖ ^ 2 ≤ C := by
  set K : ℕ := ⌈(s + 2) / 2⌉₊
  obtain ⟨C₀, hC₀, h₀⟩ := reflected_symm_row_exists_eLpNorm_centred_pow_mul_le χ U hU hψ hψc 0
  obtain ⟨C₁, hC₁, h₁⟩ := reflected_symm_row_exists_eLpNorm_centred_pow_mul_le χ U hU hψ hψc K
  refine ⟨2 ^ (K - 1) * (C₀.toReal ^ 2 + C₁.toReal ^ 2), by positivity,
    fun u b hb hb1 hbi hbV hφ ↦ ?_⟩
  set g : ℝ → ℂ := ((U.symm (hφ.toLp _) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) with hg_def
  have hg : AEStronglyMeasurable g volume := Lp.aestronglyMeasurable _
  let x (t : ℝ) : ℝ := 2 * Real.pi * (t - u)
  have hm (j : ℕ) : AEStronglyMeasurable (fun t : ℝ ↦ ((x t : ℝ) : ℂ) ^ j * g t) volume :=
    (Continuous.aestronglyMeasurable (by fun_prop)).mul hg
  obtain ⟨hi₀, hI₀⟩ := integrable_sq_norm_and_integral_le_of_eLpNorm_le (hm 0) hC₀
    (h₀ u b hb hb1 hbi hbV hφ)
  obtain ⟨hi₁, hI₁⟩ := integrable_sq_norm_and_integral_le_of_eLpNorm_le (hm K) hC₁
    (h₁ u b hb hb1 hbi hbV hφ)
  have hpt (t : ℝ) : (1 + (t - u) ^ 2) ^ ((s + 2) / 2) * ‖g t‖ ^ 2 ≤
      2 ^ (K - 1) * (‖((x t : ℝ) : ℂ) ^ 0 * g t‖ ^ 2 + ‖((x t : ℝ) : ℂ) ^ K * g t‖ ^ 2) := by
    have hpi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    have hx2 : (t - u) ^ 2 ≤ x t ^ 2 := by
      have : x t ^ 2 = (2 * Real.pi) ^ 2 * (t - u) ^ 2 := by simp only [x]; ring
      rw [this]
      exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ hpi)
    have hbase : (1 : ℝ) ≤ 1 + (t - u) ^ 2 := by nlinarith [sq_nonneg (t - u)]
    have h1 : (1 + (t - u) ^ 2) ^ ((s + 2) / 2) ≤ (1 + x t ^ 2) ^ K := by
      calc (1 + (t - u) ^ 2) ^ ((s + 2) / 2) ≤ (1 + (t - u) ^ 2) ^ (K : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hbase (Nat.le_ceil _)
        _ = (1 + (t - u) ^ 2) ^ K := Real.rpow_natCast _ _
        _ ≤ (1 + x t ^ 2) ^ K := pow_le_pow_left₀ (by positivity) (by linarith) K
    have h2 : (1 + x t ^ 2) ^ K ≤ 2 ^ (K - 1) * (1 ^ K + (x t ^ 2) ^ K) :=
      add_pow_le zero_le_one (sq_nonneg _) K
    have h3 : ‖((x t : ℝ) : ℂ) ^ K * g t‖ ^ 2 = (x t ^ 2) ^ K * ‖g t‖ ^ 2 := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, mul_pow, ← pow_mul,
        ← pow_mul, mul_comm K 2, pow_mul, sq_abs, ← pow_mul]
    rw [h3, pow_zero, one_mul]
    calc (1 + (t - u) ^ 2) ^ ((s + 2) / 2) * ‖g t‖ ^ 2
        ≤ (2 ^ (K - 1) * (1 ^ K + (x t ^ 2) ^ K)) * ‖g t‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (h1.trans h2) (by positivity)
      _ = _ := by rw [one_pow]; ring
  have hdom : Integrable fun t ↦
      2 ^ (K - 1) * (‖((x t : ℝ) : ℂ) ^ 0 * g t‖ ^ 2 + ‖((x t : ℝ) : ℂ) ^ K * g t‖ ^ 2) :=
    (hi₀.add hi₁).const_mul _
  have hmeas : AEStronglyMeasurable (fun t ↦ (1 + (t - u) ^ 2) ^ ((s + 2) / 2) * ‖g t‖ ^ 2)
      volume :=
    (Measurable.aestronglyMeasurable (by fun_prop)).mul (hg.norm.pow 2)
  have hint : Integrable (fun t ↦ (1 + (t - u) ^ 2) ^ ((s + 2) / 2) * ‖g t‖ ^ 2) :=
    hdom.mono' hmeas (Eventually.of_forall fun t ↦ by
      rw [Real.norm_of_nonneg (by positivity)]
      exact hpt t)
  refine ⟨hint, (integral_mono hint hdom hpt).trans ?_⟩
  rw [integral_const_mul, integral_add hi₀ hi₁]
  exact mul_le_mul_of_nonneg_left (add_le_add hI₀ hI₁) (by positivity)

end TatePhase

section Quotient

attribute [local instance] instSIdeleQuotientMeasurableSpaceSec1
  instSIdeleQuotientBorelSpaceSec1 instSIdeleQuotientT2Sec1
  instSIdeleQuotientLocallyCompactSec1 instSIdeleQuotientSecondCountableSec1
  instSIdeleQuotientHaarMeasureSec1

variable {F : Type*} [Field F] [NumberField F]
  {S : Finset (HeightOneSpectrum (𝓞 F))}

set_option quotPrecheck false

local notation "Iₛ" => (SAdeleRing F S)ˣ
local notation "Jₛ" => SIdeleQuotient F S
local notation "J₁" => MonoidHom.ker (sIdeleQuotientNorm F S)
local notation "μJ" => sLocalQuotientTamagawaMeasure F S
local notation "η" => sLocalNormOneQuotientMeasure F S
local notation "ℓ" => logSIdeleQuotientNorm F S
local notation "d" => (Real.sqrt (Measure.real η univ) : ℂ)
local notation "ν(" s ")" => intervalSobolevMeasure μJ ℓ 0 0 s
local notation "W(" s ")" => CompactIntervalSobolev μJ ℓ 0 0 s
local notation "νR(" s ")" => intervalSobolevMeasure (volume : Measure ℝ) id 0 0 s
local notation "FlatW(" s ")" => Lp ℂ 2 (intervalSobolevMeasure (volume : Measure ℝ) id 0 0 s)
local notation "FlatL2" => Lp ℂ 2 (volume : Measure ℝ)
local notation "circleToComplex" => (⟨Circle.coeHom, continuous_subtype_val⟩ : Circle →ₜ* ℂ)
local notation "chartₛ(" χ ")" =>
  quasiCharacterNormTwist (G := Jₛ) (sIdeleQuotientNorm F S)
    (isProperMap_sIdeleQuotientNorm F S).continuous ((circleToComplex).comp χ)
local notation "phase(" χ ")" => fun ξ : ℝ ↦
  sLocalRhoFactor (chartₛ(χ) ((1 / 2 : ℂ) - ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I))
local notation "annulus(" Λ ")" =>
  {q : Jₛ | (((continuousSIdeleQuotientNorm F S) q).val : ℝ) ∈ Icc Λ⁻¹ Λ}

/-- The logarithmic norm on the S-idèle quotient is measurable. -/
private theorem measurable_logNorm_defect : Measurable (ℓ : Jₛ → ℝ) := by
  have : OpensMeasurableSpace Jₛ := ⟨le_of_eq rfl⟩
  exact Real.measurable_log.comp (NNReal.continuous_coe.comp (Units.continuous_val.comp
    (continuousSIdeleQuotientNorm F S).continuous)).measurable

/-- The order-zero Sobolev measure on the S-idèle quotient is the quotient Tamagawa measure. -/
private theorem intervalSobolevMeasure_zero_order_eq : ν(0) = μJ := by
  simp [intervalSobolevMeasure, intervalSobolevDensity_zero_zero]

/-- The quotient Sobolev measure of order `s` is the order-zero one with the density
`(1 + ℓ²)^{s/2}`, as an `ℝ≥0`-valued function. -/
private theorem intervalSobolevMeasure_eq_withDensity_zero_order (s : ℝ) :
    ν(s) = (ν(0)).withDensity
      (fun q ↦ ((((1 + ℓ q ^ 2) ^ (s / 2) : ℝ)).toNNReal : ℝ≥0∞)) := by
  rw [intervalSobolevMeasure_zero_order_eq]
  simp only [intervalSobolevMeasure, intervalSobolevDensity_zero_zero, Bool.false_eq_true,
    ↓reduceIte]
  rfl

/-- An almost-everywhere statement for the order-zero quotient Sobolev measure holds for the
quotient Sobolev measure of every order. -/
private theorem ae_of_ae_zero_order {s : ℝ} {P : Jₛ → Prop} (h : ∀ᵐ q ∂ν(0), P q) :
    ∀ᵐ q ∂ν(s), P q := by
  rw [intervalSobolevMeasure_zero_order_eq] at h
  exact (withDensity_absolutelyContinuous _ _).ae_le h

/-- The logarithmic norm is quasi-measure-preserving from the quotient Sobolev measure of any
order to Lebesgue measure. -/
private theorem quasiMeasurePreserving_logNorm_defect
    (τ : ℝ≥0ˣ →ₜ* Iₛ) (hτ : RightInverse τ (sIdeleNorm F S)) (s : ℝ) :
    QuasiMeasurePreserving ℓ ν(s) (volume : Measure ℝ) := by
  have hμ : QuasiMeasurePreserving ℓ μJ (volume : Measure ℝ) := by
    refine ⟨measurable_logNorm_defect.aemeasurable, ?_⟩
    rw [sLocalLogNorm_map_tamagawa τ hτ]
    exact Measure.smul_absolutelyContinuous
  exact hμ.mono_left (withDensity_absolutelyContinuous _ _)

section NormOneMass

local instance instDefectRowColumnNormOneMeasurable : MeasurableSpace J₁ := borel _

/-- The norm-one quotient has positive finite mass. -/
private theorem measureReal_normOne_pos_defect : 0 < Measure.real η univ := by
  let : CompactSpace J₁ := isCompact_iff_compactSpace.mp
    ((isProperMap_sIdeleQuotientNorm F S).isCompact_preimage isCompact_singleton)
  let : Measure.IsHaarMeasure η := (sLocalNormOneQuotientMeasure_normProduct (F := F) (S := S)).1
  let : IsFiniteMeasure η := CompactSpace.isFiniteMeasure
  exact measureReal_univ_pos

end NormOneMass

/-- Paper: Theorem 12.4.1.1, pp. 515–519. Norms of logarithmic-character lifts. Let `f` be a
vector of `W(s) = L²(ν(s))` that is, almost everywhere, the lift
`q ↦ d⁻¹ χ(q)⁻¹ v(ℓ q)` of a function `v` of the logarithmic norm, `d` being the square root of
the norm-one mass. Then `t ↦ (1 + t²)^{s/2} ‖v t‖²` is integrable and
`‖f‖² = ∫ (1 + t²)^{s/2} ‖v t‖² dt`. This is the isometry of
`exists_sLocalWeightedLogCharacterLift` read on an arbitrary representative: `ℓ` pushes `ν(s)` to
the norm-one mass times `(1 + t²)^{s/2} dt` (`sLocalLogNorm_map_intervalSobolevMeasure`). No
`L²` hypothesis on `v` is needed; it follows. -/
theorem integrable_and_sq_norm_eq_integral_of_ae_eq_logLift {s : ℝ}
    (τ : ℝ≥0ˣ →ₜ* Iₛ) (hτ : RightInverse τ (sIdeleNorm F S)) (χ : PontryaginDual Jₛ)
    (f : W(s)) {v : ℝ → ℂ} (hv : AEStronglyMeasurable v volume)
    (hf : (f : Jₛ → ℂ) =ᵐ[ν(s)] fun q ↦ d⁻¹ * (χ q : ℂ)⁻¹ * v (ℓ q)) :
    Integrable (fun t ↦ (1 + t ^ 2) ^ (s / 2) * ‖v t‖ ^ 2) ∧
      ‖f‖ ^ 2 = ∫ t, (1 + t ^ 2) ^ (s / 2) * ‖v t‖ ^ 2 := by
  set c : ℝ := Measure.real η univ with hc_def
  have hc : 0 < c := measureReal_normOne_pos_defect
  have hη0 : η univ ≠ 0 := by
    intro h
    rw [hc_def, Measure.real, h, ENNReal.toReal_zero] at hc
    exact lt_irrefl _ hc
  have hηT : η univ ≠ ⊤ := by
    intro h
    rw [hc_def, Measure.real, h, ENNReal.toReal_top] at hc
    exact lt_irrefl _ hc
  let w : ℝ → ℝ≥0 := fun t ↦ ((1 + t ^ 2) ^ (s / 2) : ℝ).toNNReal
  have hw : Measurable w :=
    (by fun_prop : Measurable fun t : ℝ ↦ (1 + t ^ 2) ^ (s / 2)).real_toNNReal
  have hwR (t : ℝ) : (w t : ℝ) = (1 + t ^ 2) ^ (s / 2) := Real.coe_toNNReal _ (by positivity)
  have hνR : νR(s) = (volume : Measure ℝ).withDensity (fun t ↦ (w t : ℝ≥0∞)) := by
    simp only [intervalSobolevMeasure, intervalSobolevDensity_zero_zero, Bool.false_eq_true,
      ↓reduceIte, id]
    rfl
  have hmap : Measure.map ℓ ν(s) = (η univ) • νR(s) :=
    sLocalLogNorm_map_intervalSobolevMeasure τ hτ 0 0 s
  have hℓ : Measurable (ℓ : Jₛ → ℝ) := measurable_logNorm_defect
  have hv2 : AEStronglyMeasurable (fun t ↦ ‖v t‖ ^ 2) (Measure.map ℓ ν(s)) := by
    rw [hmap]
    exact ((hv.norm.pow 2).mono_ac (withDensity_absolutelyContinuous _ _)).smul_measure _
  have hpt : (fun q ↦ ‖f q‖ ^ 2) =ᵐ[ν(s)] fun q ↦ c⁻¹ * ‖v (ℓ q)‖ ^ 2 := by
    filter_upwards [hf] with q hq
    rw [hq, norm_mul, norm_mul, norm_inv, norm_inv, Circle.norm_coe, inv_one, mul_one,
      Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow,
      Real.sq_sqrt hc.le]
  have hfi : Integrable (fun q ↦ ‖f q‖ ^ 2) ν(s) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)
  have hvi_comp : Integrable (fun q ↦ ‖v (ℓ q)‖ ^ 2) ν(s) := by
    have h := (hfi.congr hpt).const_mul c
    refine h.congr (Eventually.of_forall fun q ↦ ?_)
    simp only
    rw [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
  have hvi_map : Integrable (fun t ↦ ‖v t‖ ^ 2) (Measure.map ℓ ν(s)) :=
    (integrable_map_measure hv2 hℓ.aemeasurable).mpr hvi_comp
  rw [hmap, integrable_smul_measure hη0 hηT, hνR,
    integrable_withDensity_iff_integrable_smul hw] at hvi_map
  have hint_eq : ∫ q, ‖v (ℓ q)‖ ^ 2 ∂ν(s) = c * ∫ t, (1 + t ^ 2) ^ (s / 2) * ‖v t‖ ^ 2 := by
    rw [← integral_map hℓ.aemeasurable hv2, hmap, integral_smul_measure, hνR,
      integral_withDensity_eq_integral_smul hw]
    simp only [NNReal.smul_def, smul_eq_mul, hwR]
    rfl
  refine ⟨hvi_map.congr (Eventually.of_forall fun t ↦ by
    simp only [NNReal.smul_def, smul_eq_mul, hwR]), ?_⟩
  rw [sq_norm_Lp_two_eq_integral'', integral_congr_ae hpt, integral_const_mul, hint_eq,
    ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]

/-- Paper: Theorem 12.4.1.1, pp. 515–519. The adjoint of the inclusion `J : W(s) → W(0)`,
`s ≥ 0`, divides by the Sobolev weight: `J* g = g / w_s(ℓ)` almost everywhere, with
`w_s = intervalSobolevDensity 0 0 s`. This is `l2Inclusion_adjoint_withDensity_ae_eq` for
`ν(s) = w_s(ℓ) ν(0)`. -/
theorem inclusion_adjoint_ae_eq_div_intervalSobolevDensity {s : ℝ} (hs : 0 ≤ s)
    (Jinc : W(s) →L[ℂ] W(0)) (hJ : ∀ f, (Jinc f : Jₛ → ℂ) =ᵐ[ν(0)] (f : Jₛ → ℂ)) (g : W(0)) :
    (Jinc.adjoint g : Jₛ → ℂ) =ᵐ[ν(s)] fun q ↦
      g q / (intervalSobolevDensity 0 0 s (ℓ q) : ℂ) := by
  let w : Jₛ → ℝ≥0 := fun q ↦ ((1 + ℓ q ^ 2) ^ (s / 2) : ℝ).toNNReal
  have hw : Measurable w :=
    ((by fun_prop : Measurable fun t : ℝ ↦ (1 + t ^ 2) ^ (s / 2)).comp
      measurable_logNorm_defect).real_toNNReal
  have hwR (q : Jₛ) : (w q : ℝ) = (1 + ℓ q ^ 2) ^ (s / 2) := Real.coe_toNNReal _ (by positivity)
  have hw₁ (q : Jₛ) : 1 ≤ w q := by
    rw [← NNReal.coe_le_coe, hwR, NNReal.coe_one]
    exact Real.one_le_rpow (by nlinarith [sq_nonneg (ℓ q)]) (by positivity)
  have h := l2Inclusion_adjoint_withDensity_ae_eq ν(0) w hw hw₁ ν(s)
    (intervalSobolevMeasure_eq_withDensity_zero_order s) Jinc hJ g
  filter_upwards [h] with q hq
  rw [hq, intervalSobolevDensity_zero_zero, ← hwR]

/-- Membership in the annulus `Λ⁻¹ ≤ |q| ≤ Λ` is membership of the logarithmic norm in
`[-log Λ, log Λ]`. -/
private theorem mem_annulus_iff_logNorm_mem {Λ : ℝ} (hΛ : 0 < Λ) (q : Jₛ) :
    q ∈ annulus(Λ) ↔ ℓ q ∈ Icc (-Real.log Λ) (Real.log Λ) := by
  have hN : 0 < (((continuousSIdeleQuotientNorm F S) q).val : ℝ) :=
    NNReal.coe_pos.mpr (Units.zero_lt _)
  change _ ∈ Icc Λ⁻¹ Λ ↔ Real.log (((continuousSIdeleQuotientNorm F S) q).val : ℝ) ∈ _
  simp only [mem_Icc]
  rw [← Real.log_inv, Real.log_le_log_iff (inv_pos.mpr hΛ) hN, Real.log_le_log_iff hN hΛ]

/-- The weighted measure of the flat Sobolev space and Lebesgue measure have the same null
sets. -/
private theorem volume_absolutelyContinuous_flatSobolev (s : ℝ) :
    (volume : Measure ℝ) ≪ νR(s) := by
  refine withDensity_absolutelyContinuous' ?_ (Eventually.of_forall fun t ↦ ?_)
  · simp only [Bool.false_eq_true, ↓reduceIte, id, intervalSobolevDensity_zero_zero]
    exact (by fun_prop : Measurable fun t : ℝ ↦ (1 + t ^ 2) ^ (s / 2)).ennreal_ofReal.aemeasurable
  · simp only [Bool.false_eq_true, ↓reduceIte, id, intervalSobolevDensity_zero_zero, ne_eq,
      ENNReal.ofReal_eq_zero, not_le]
    exact Real.rpow_pos_of_pos (by positivity) _

/-- Paper: Theorem 12.4.1.1, pp. 515–519. The squared norm of a weighted lift: for the weighted
lift `Ls` of order `s` of `exists_sLocalWeightedLogCharacterLift`,
`‖Ls G‖² = ∫ (1 + t²)^{s/2} ‖G t‖² dt`. -/
theorem sq_norm_weightedLift_eq {s : ℝ}
    (τ : ℝ≥0ˣ →ₜ* Iₛ) (hτ : RightInverse τ (sIdeleNorm F S)) (χ : PontryaginDual Jₛ)
    (Ls : FlatW(s) →ₗᵢ[ℂ] W(s))
    (hLs : ∀ v, (Ls v : Jₛ → ℂ) =ᵐ[ν(s)] fun q ↦ d⁻¹ * (χ q : ℂ)⁻¹ * v (ℓ q)) (G : FlatW(s)) :
    ‖Ls G‖ ^ 2 = ∫ t, (1 + t ^ 2) ^ (s / 2) * ‖G t‖ ^ 2 :=
  (integrable_and_sq_norm_eq_integral_of_ae_eq_logLift τ hτ χ _
    ((Lp.aestronglyMeasurable G).mono_ac (volume_absolutelyContinuous_flatSobolev s)) (hLs G)).2

/-- Paper: Theorem 12.4.1.1, pp. 515–519. The columns of the projection defect on the quotient.
Let `Lf` be the order-zero lift `v ↦ d⁻¹ χ⁻¹ v ∘ ℓ` and `Llift : W(0) → W(s)` the annular lift of
`exists_sLocalTrace_fixedAnnulus_weightedCompression_eq_add_projectionDefect`, multiplication by
the indicator of the annulus `Λ⁻¹ ≤ |q| ≤ Λ`. Then `Llift (Lf v)` is, `ν(s)`-almost everywhere, the
lift of `v` cut off to `[-log Λ, log Λ]`. -/
theorem annularLift_orderZeroLift_ae_eq {s : ℝ} (χ : PontryaginDual Jₛ)
    (Lf : FlatL2 →ₗᵢ[ℂ] W(0))
    (hLf : ∀ v, (Lf v : Jₛ → ℂ) =ᵐ[ν(0)] fun q ↦ d⁻¹ * (χ q : ℂ)⁻¹ * v (ℓ q))
    {Λ : ℝ} (hΛ : 0 < Λ) (Llift : W(0) →L[ℂ] W(s))
    (hL : ∀ f, (Llift f : Jₛ → ℂ) =ᵐ[ν(s)] (annulus(Λ)).indicator (f : Jₛ → ℂ))
    (v : FlatL2) :
    (Llift (Lf v) : Jₛ → ℂ) =ᵐ[ν(s)] fun q ↦
      d⁻¹ * (χ q : ℂ)⁻¹ * (Icc (-Real.log Λ) (Real.log Λ)).indicator (v : ℝ → ℂ) (ℓ q) := by
  filter_upwards [hL (Lf v), ae_of_ae_zero_order (hLf v)] with q h1 h2
  rw [h1]
  by_cases hq : q ∈ annulus(Λ)
  · rw [indicator_of_mem hq, h2, indicator_of_mem ((mem_annulus_iff_logNorm_mem hΛ q).mp hq)]
  · rw [indicator_of_notMem hq,
      indicator_of_notMem (fun h ↦ hq ((mem_annulus_iff_logNorm_mem hΛ q).mpr h)), mul_zero]

/-- Paper: Theorem 12.4.1.1, pp. 515–519. Lemma 1 of the row and column bounds: the squared
`W(s)` norm of a column. With `Lf`, `Llift` as in `annularLift_orderZeroLift_ae_eq`,
`‖Llift (Lf v)‖² = ∫ (1 + t²)^{s/2} ‖1_{[-log Λ, log Λ]}(t) v(t)‖² dt`. So `Llift ∘ Lf` is the
weighted lift `Ls` of order `s` (`exists_sLocalWeightedLogCharacterLift`) applied to the cut-off
flat vector; the norm is that of `L²((1 + t²)^{s/2} dt)`, not of flat `L²`. -/
theorem sq_norm_annularLift_orderZeroLift_eq {s : ℝ}
    (τ : ℝ≥0ˣ →ₜ* Iₛ) (hτ : RightInverse τ (sIdeleNorm F S)) (χ : PontryaginDual Jₛ)
    (Lf : FlatL2 →ₗᵢ[ℂ] W(0))
    (hLf : ∀ v, (Lf v : Jₛ → ℂ) =ᵐ[ν(0)] fun q ↦ d⁻¹ * (χ q : ℂ)⁻¹ * v (ℓ q))
    {Λ : ℝ} (hΛ : 0 < Λ) (Llift : W(0) →L[ℂ] W(s))
    (hL : ∀ f, (Llift f : Jₛ → ℂ) =ᵐ[ν(s)] (annulus(Λ)).indicator (f : Jₛ → ℂ))
    (v : FlatL2) :
    ‖Llift (Lf v)‖ ^ 2 = ∫ t, (1 + t ^ 2) ^ (s / 2) *
      ‖(Icc (-Real.log Λ) (Real.log Λ)).indicator (v : ℝ → ℂ) t‖ ^ 2 :=
  (integrable_and_sq_norm_eq_integral_of_ae_eq_logLift τ hτ χ _
    ((Lp.aestronglyMeasurable v).indicator measurableSet_Icc)
    (annularLift_orderZeroLift_ae_eq χ Lf hLf hΛ Llift hL v)).2

/-- Paper: Theorem 12.4.1.1, pp. 515–519. Lemma 1 of the row and column bounds: the distance of
a column to a weighted lift. With `Lf`, `Llift` as in `annularLift_orderZeroLift_ae_eq` and the
weighted lift `Ls` of order `s`,
`‖Llift (Lf v) - Ls G‖² = ∫ (1 + t²)^{s/2} ‖1_{[-log Λ, log Λ]}(t) v(t) - G(t)‖² dt`. -/
theorem sq_norm_annularLift_orderZeroLift_sub_weightedLift_eq {s : ℝ}
    (τ : ℝ≥0ˣ →ₜ* Iₛ) (hτ : RightInverse τ (sIdeleNorm F S)) (χ : PontryaginDual Jₛ)
    (Lf : FlatL2 →ₗᵢ[ℂ] W(0))
    (hLf : ∀ v, (Lf v : Jₛ → ℂ) =ᵐ[ν(0)] fun q ↦ d⁻¹ * (χ q : ℂ)⁻¹ * v (ℓ q))
    {Λ : ℝ} (hΛ : 0 < Λ) (Llift : W(0) →L[ℂ] W(s))
    (hL : ∀ f, (Llift f : Jₛ → ℂ) =ᵐ[ν(s)] (annulus(Λ)).indicator (f : Jₛ → ℂ))
    (Ls : FlatW(s) →ₗᵢ[ℂ] W(s))
    (hLs : ∀ v, (Ls v : Jₛ → ℂ) =ᵐ[ν(s)] fun q ↦ d⁻¹ * (χ q : ℂ)⁻¹ * v (ℓ q))
    (v : FlatL2) (G : FlatW(s)) :
    ‖Llift (Lf v) - Ls G‖ ^ 2 = ∫ t, (1 + t ^ 2) ^ (s / 2) *
      ‖(Icc (-Real.log Λ) (Real.log Λ)).indicator (v : ℝ → ℂ) t - G t‖ ^ 2 := by
  have hGm : AEStronglyMeasurable (G : ℝ → ℂ) volume :=
    (Lp.aestronglyMeasurable G).mono_ac (volume_absolutelyContinuous_flatSobolev s)
  refine (integrable_and_sq_norm_eq_integral_of_ae_eq_logLift τ hτ χ _
    (((Lp.aestronglyMeasurable v).indicator measurableSet_Icc).sub hGm) ?_).2
  filter_upwards [Lp.coeFn_sub (Llift (Lf v)) (Ls G),
    annularLift_orderZeroLift_ae_eq χ Lf hLf hΛ Llift hL v, hLs G] with q h1 h2 h3
  rw [h1, Pi.sub_apply, h2, h3, Pi.sub_apply, mul_sub]

/-- A function vanishing for `|t| > c` is unchanged by the indicator of `[-c, c]`. -/
theorem indicator_Icc_neg_eq_self_of_forall_lt_abs {m : ℝ → ℂ} {c : ℝ}
    (hm0 : ∀ t, c < |t| → m t = 0) : (Icc (-c) c).indicator m = m := by
  funext t
  by_cases hI : t ∈ Icc (-c) c
  · rw [indicator_of_mem hI]
  · rw [indicator_of_notMem hI, hm0 t (lt_of_not_ge fun h ↦ hI (abs_le.mp h))]

/-- Paper: Theorem 12.4.1.1, pp. 515–519. Lemma 1 of the row and column bounds for the masked
translates of the factorization, with the mask cut off to the annulus. If `v = m · H(· - u)`
almost everywhere, then
`‖Llift (Lf v)‖² = ∫ (1 + t²)^{s/2} ‖m̃ t‖² ‖H(t - u)‖² dt` with the effective mask
`m̃ = 1_{[-log Λ, log Λ]} m`, which vanishes for `|t| > log Λ` whatever `m` does: the energy
`E_in` of the region limits for the masks `m̃`. -/
theorem sq_norm_annularLift_orderZeroLift_maskedTranslate_eq_indicator {s : ℝ}
    (τ : ℝ≥0ˣ →ₜ* Iₛ) (hτ : RightInverse τ (sIdeleNorm F S)) (χ : PontryaginDual Jₛ)
    (Lf : FlatL2 →ₗᵢ[ℂ] W(0))
    (hLf : ∀ v, (Lf v : Jₛ → ℂ) =ᵐ[ν(0)] fun q ↦ d⁻¹ * (χ q : ℂ)⁻¹ * v (ℓ q))
    {Λ : ℝ} (hΛ : 0 < Λ) (Llift : W(0) →L[ℂ] W(s))
    (hL : ∀ f, (Llift f : Jₛ → ℂ) =ᵐ[ν(s)] (annulus(Λ)).indicator (f : Jₛ → ℂ))
    {m H : ℝ → ℂ} {u : ℝ} (v : FlatL2)
    (hv : (v : ℝ → ℂ) =ᵐ[volume] fun t ↦ m t * H (t - u)) :
    ‖Llift (Lf v)‖ ^ 2 = ∫ t, (1 + t ^ 2) ^ (s / 2) *
      ‖(Icc (-Real.log Λ) (Real.log Λ)).indicator m t‖ ^ 2 * ‖H (t - u)‖ ^ 2 := by
  rw [sq_norm_annularLift_orderZeroLift_eq τ hτ χ Lf hLf hΛ Llift hL v]
  refine integral_congr_ae ?_
  filter_upwards [hv] with t ht
  by_cases hI : t ∈ Icc (-Real.log Λ) (Real.log Λ)
  · rw [indicator_of_mem hI, indicator_of_mem hI, ht, norm_mul, mul_pow, mul_assoc]
  · rw [indicator_of_notMem hI, indicator_of_notMem hI]
    simp

/-- Paper: Theorem 12.4.1.1, pp. 515–519. Lemma 1 of the row and column bounds for the masked
translates, compared with the unmasked translate, with the mask cut off to the annulus. If
`v = m · H(· - u)` and `G = H(· - u)` almost everywhere, then
`‖Llift (Lf v) - Ls G‖² = ∫ (1 + t²)^{s/2} ‖1 - m̃ t‖² ‖H(t - u)‖² dt`,
`m̃ = 1_{[-log Λ, log Λ]} m`: the energy `E_out` of the plateau region for the masks `m̃`. -/
theorem sq_norm_annularLift_orderZeroLift_maskedTranslate_sub_eq_indicator {s : ℝ}
    (τ : ℝ≥0ˣ →ₜ* Iₛ) (hτ : RightInverse τ (sIdeleNorm F S)) (χ : PontryaginDual Jₛ)
    (Lf : FlatL2 →ₗᵢ[ℂ] W(0))
    (hLf : ∀ v, (Lf v : Jₛ → ℂ) =ᵐ[ν(0)] fun q ↦ d⁻¹ * (χ q : ℂ)⁻¹ * v (ℓ q))
    {Λ : ℝ} (hΛ : 0 < Λ) (Llift : W(0) →L[ℂ] W(s))
    (hL : ∀ f, (Llift f : Jₛ → ℂ) =ᵐ[ν(s)] (annulus(Λ)).indicator (f : Jₛ → ℂ))
    (Ls : FlatW(s) →ₗᵢ[ℂ] W(s))
    (hLs : ∀ v, (Ls v : Jₛ → ℂ) =ᵐ[ν(s)] fun q ↦ d⁻¹ * (χ q : ℂ)⁻¹ * v (ℓ q))
    {m H : ℝ → ℂ} {u : ℝ} (v : FlatL2)
    (hv : (v : ℝ → ℂ) =ᵐ[volume] fun t ↦ m t * H (t - u)) (G : FlatW(s))
    (hG : (G : ℝ → ℂ) =ᵐ[volume] fun t ↦ H (t - u)) :
    ‖Llift (Lf v) - Ls G‖ ^ 2 = ∫ t, (1 + t ^ 2) ^ (s / 2) *
      ‖1 - (Icc (-Real.log Λ) (Real.log Λ)).indicator m t‖ ^ 2 * ‖H (t - u)‖ ^ 2 := by
  rw [sq_norm_annularLift_orderZeroLift_sub_weightedLift_eq τ hτ χ Lf hLf hΛ Llift hL Ls hLs v G]
  refine integral_congr_ae ?_
  filter_upwards [hv, hG] with t ht hGt
  have hval : (Icc (-Real.log Λ) (Real.log Λ)).indicator (v : ℝ → ℂ) t - G t =
      -((1 - (Icc (-Real.log Λ) (Real.log Λ)).indicator m t) * H (t - u)) := by
    by_cases hI : t ∈ Icc (-Real.log Λ) (Real.log Λ)
    · rw [indicator_of_mem hI, indicator_of_mem hI, ht, hGt]
      ring
    · rw [indicator_of_notMem hI, indicator_of_notMem hI, hGt]
      ring
  rw [hval, norm_neg, norm_mul, mul_pow, mul_assoc]

/-- Paper: Theorem 12.4.1.1, pp. 515–519. Lemma 1 of the row and column bounds for the masked
translates of the factorization. If `v = m · H(· - u)` almost everywhere and the mask `m`
vanishes for `|t| > log Λ`, then
`‖Llift (Lf v)‖² = ∫ (1 + t²)^{s/2} ‖m t‖² ‖H(t - u)‖² dt`, the energy `E_in` of
`exists_integral_weight_mul_sq_norm_mul_sq_norm_translate_le` and of the region limits. -/
theorem sq_norm_annularLift_orderZeroLift_maskedTranslate_eq {s : ℝ}
    (τ : ℝ≥0ˣ →ₜ* Iₛ) (hτ : RightInverse τ (sIdeleNorm F S)) (χ : PontryaginDual Jₛ)
    (Lf : FlatL2 →ₗᵢ[ℂ] W(0))
    (hLf : ∀ v, (Lf v : Jₛ → ℂ) =ᵐ[ν(0)] fun q ↦ d⁻¹ * (χ q : ℂ)⁻¹ * v (ℓ q))
    {Λ : ℝ} (hΛ : 0 < Λ) (Llift : W(0) →L[ℂ] W(s))
    (hL : ∀ f, (Llift f : Jₛ → ℂ) =ᵐ[ν(s)] (annulus(Λ)).indicator (f : Jₛ → ℂ))
    {m H : ℝ → ℂ} (hm0 : ∀ t, Real.log Λ < |t| → m t = 0) {u : ℝ} (v : FlatL2)
    (hv : (v : ℝ → ℂ) =ᵐ[volume] fun t ↦ m t * H (t - u)) :
    ‖Llift (Lf v)‖ ^ 2 = ∫ t, (1 + t ^ 2) ^ (s / 2) * ‖m t‖ ^ 2 * ‖H (t - u)‖ ^ 2 := by
  rw [sq_norm_annularLift_orderZeroLift_maskedTranslate_eq_indicator τ hτ χ Lf hLf hΛ Llift hL v
    hv, indicator_Icc_neg_eq_self_of_forall_lt_abs hm0]

/-- Paper: Theorem 12.4.1.1, pp. 515–519. Lemma 1 of the row and column bounds for the masked
translates, compared with the unmasked translate. If `v = m · H(· - u)` and `G = H(· - u)` almost
everywhere and the mask `m` vanishes for `|t| > log Λ`, then
`‖Llift (Lf v) - Ls G‖² = ∫ (1 + t²)^{s/2} ‖1 - m t‖² ‖H(t - u)‖² dt`, the energy `E_out` of the
plateau region. -/
theorem sq_norm_annularLift_orderZeroLift_maskedTranslate_sub_eq {s : ℝ}
    (τ : ℝ≥0ˣ →ₜ* Iₛ) (hτ : RightInverse τ (sIdeleNorm F S)) (χ : PontryaginDual Jₛ)
    (Lf : FlatL2 →ₗᵢ[ℂ] W(0))
    (hLf : ∀ v, (Lf v : Jₛ → ℂ) =ᵐ[ν(0)] fun q ↦ d⁻¹ * (χ q : ℂ)⁻¹ * v (ℓ q))
    {Λ : ℝ} (hΛ : 0 < Λ) (Llift : W(0) →L[ℂ] W(s))
    (hL : ∀ f, (Llift f : Jₛ → ℂ) =ᵐ[ν(s)] (annulus(Λ)).indicator (f : Jₛ → ℂ))
    (Ls : FlatW(s) →ₗᵢ[ℂ] W(s))
    (hLs : ∀ v, (Ls v : Jₛ → ℂ) =ᵐ[ν(s)] fun q ↦ d⁻¹ * (χ q : ℂ)⁻¹ * v (ℓ q))
    {m H : ℝ → ℂ} (hm0 : ∀ t, Real.log Λ < |t| → m t = 0) {u : ℝ} (v : FlatL2)
    (hv : (v : ℝ → ℂ) =ᵐ[volume] fun t ↦ m t * H (t - u)) (G : FlatW(s))
    (hG : (G : ℝ → ℂ) =ᵐ[volume] fun t ↦ H (t - u)) :
    ‖Llift (Lf v) - Ls G‖ ^ 2 =
      ∫ t, (1 + t ^ 2) ^ (s / 2) * ‖1 - m t‖ ^ 2 * ‖H (t - u)‖ ^ 2 := by
  rw [sq_norm_annularLift_orderZeroLift_maskedTranslate_sub_eq_indicator τ hτ χ Lf hLf hΛ Llift hL
    Ls hLs v hv G hG, indicator_Icc_neg_eq_self_of_forall_lt_abs hm0]

/-- Paper: Theorem 12.4.1.1, pp. 515–519. The column bound of the projection defect inside the
band, with the mask cut off to the annulus. With `R = 1 - P` for the orthogonal projection `P`
onto a closed subspace `K` of `W(s)`, the column `R Llift (Lf v)` of a masked translate
`v = m · H(· - u)` satisfies `‖R Llift (Lf v)‖² ≤ ∫ (1 + t²)^{s/2} ‖m̃ t‖² ‖H(t - u)‖² dt`,
`m̃ = 1_{[-log Λ, log Λ]} m` (`E_in`). -/
theorem sq_norm_complement_annularLift_orderZeroLift_maskedTranslate_le_indicator {s : ℝ}
    (τ : ℝ≥0ˣ →ₜ* Iₛ) (hτ : RightInverse τ (sIdeleNorm F S)) (χ : PontryaginDual Jₛ)
    (Lf : FlatL2 →ₗᵢ[ℂ] W(0))
    (hLf : ∀ v, (Lf v : Jₛ → ℂ) =ᵐ[ν(0)] fun q ↦ d⁻¹ * (χ q : ℂ)⁻¹ * v (ℓ q))
    {Λ : ℝ} (hΛ : 0 < Λ) (Llift : W(0) →L[ℂ] W(s))
    (hL : ∀ f, (Llift f : Jₛ → ℂ) =ᵐ[ν(s)] (annulus(Λ)).indicator (f : Jₛ → ℂ))
    (K : Submodule ℂ W(s)) [K.HasOrthogonalProjection]
    {m H : ℝ → ℂ} {u : ℝ} (v : FlatL2)
    (hv : (v : ℝ → ℂ) =ᵐ[volume] fun t ↦ m t * H (t - u)) :
    ‖((1 : W(s) →L[ℂ] W(s)) - K.starProjection) (Llift (Lf v))‖ ^ 2 ≤
      ∫ t, (1 + t ^ 2) ^ (s / 2) *
        ‖(Icc (-Real.log Λ) (Real.log Λ)).indicator m t‖ ^ 2 * ‖H (t - u)‖ ^ 2 := by
  rw [← sq_norm_annularLift_orderZeroLift_maskedTranslate_eq_indicator τ hτ χ Lf hLf hΛ Llift hL
    v hv]
  have h := norm_one_sub_starProjection_apply_le K (Llift (Lf v)) 0 K.zero_mem
  rw [sub_zero] at h
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

/-- Paper: Theorem 12.4.1.1, pp. 515–519. The column bound of the projection defect on the
plateau, with the mask cut off to the annulus. With `R = 1 - P` for the orthogonal projection `P`
onto a closed subspace `K` of `W(s)`, if the weighted lift `Ls G` of the unmasked translate
`G = H(· - u)` lies in `K` (for the full band, `weightedLift_reflected_mem_sLocalFullPWSobolev`),
then the column of the masked translate `v = m · H(· - u)` satisfies
`‖R Llift (Lf v)‖² ≤ ∫ (1 + t²)^{s/2} ‖1 - m̃ t‖² ‖H(t - u)‖² dt`, `m̃ = 1_{[-log Λ, log Λ]} m`
(`E_out`). -/
theorem sq_norm_complement_annularLift_orderZeroLift_maskedTranslate_le_of_mem_indicator {s : ℝ}
    (τ : ℝ≥0ˣ →ₜ* Iₛ) (hτ : RightInverse τ (sIdeleNorm F S)) (χ : PontryaginDual Jₛ)
    (Lf : FlatL2 →ₗᵢ[ℂ] W(0))
    (hLf : ∀ v, (Lf v : Jₛ → ℂ) =ᵐ[ν(0)] fun q ↦ d⁻¹ * (χ q : ℂ)⁻¹ * v (ℓ q))
    {Λ : ℝ} (hΛ : 0 < Λ) (Llift : W(0) →L[ℂ] W(s))
    (hL : ∀ f, (Llift f : Jₛ → ℂ) =ᵐ[ν(s)] (annulus(Λ)).indicator (f : Jₛ → ℂ))
    (Ls : FlatW(s) →ₗᵢ[ℂ] W(s))
    (hLs : ∀ v, (Ls v : Jₛ → ℂ) =ᵐ[ν(s)] fun q ↦ d⁻¹ * (χ q : ℂ)⁻¹ * v (ℓ q))
    (K : Submodule ℂ W(s)) [K.HasOrthogonalProjection]
    {m H : ℝ → ℂ} {u : ℝ} (v : FlatL2)
    (hv : (v : ℝ → ℂ) =ᵐ[volume] fun t ↦ m t * H (t - u)) (G : FlatW(s))
    (hG : (G : ℝ → ℂ) =ᵐ[volume] fun t ↦ H (t - u)) (hGK : Ls G ∈ K) :
    ‖((1 : W(s) →L[ℂ] W(s)) - K.starProjection) (Llift (Lf v))‖ ^ 2 ≤
      ∫ t, (1 + t ^ 2) ^ (s / 2) *
        ‖1 - (Icc (-Real.log Λ) (Real.log Λ)).indicator m t‖ ^ 2 * ‖H (t - u)‖ ^ 2 := by
  rw [← sq_norm_annularLift_orderZeroLift_maskedTranslate_sub_eq_indicator τ hτ χ Lf hLf hΛ Llift
    hL Ls hLs v hv G hG]
  exact pow_le_pow_left₀ (norm_nonneg _)
    (norm_one_sub_starProjection_apply_le K (Llift (Lf v)) (Ls G) hGK) 2

/-- Paper: Theorem 12.4.1.1, pp. 515–519. The column bound of the projection defect inside the
band. With `R = 1 - P` for the orthogonal projection `P` onto a closed subspace `K` of `W(s)`, the
column `R Llift (Lf v)` of a masked translate `v = m · H(· - u)`, the mask vanishing for
`|t| > log Λ`, satisfies `‖R Llift (Lf v)‖² ≤ ∫ (1 + t²)^{s/2} ‖m t‖² ‖H(t - u)‖² dt` (`E_in`). -/
theorem sq_norm_complement_annularLift_orderZeroLift_maskedTranslate_le {s : ℝ}
    (τ : ℝ≥0ˣ →ₜ* Iₛ) (hτ : RightInverse τ (sIdeleNorm F S)) (χ : PontryaginDual Jₛ)
    (Lf : FlatL2 →ₗᵢ[ℂ] W(0))
    (hLf : ∀ v, (Lf v : Jₛ → ℂ) =ᵐ[ν(0)] fun q ↦ d⁻¹ * (χ q : ℂ)⁻¹ * v (ℓ q))
    {Λ : ℝ} (hΛ : 0 < Λ) (Llift : W(0) →L[ℂ] W(s))
    (hL : ∀ f, (Llift f : Jₛ → ℂ) =ᵐ[ν(s)] (annulus(Λ)).indicator (f : Jₛ → ℂ))
    (K : Submodule ℂ W(s)) [K.HasOrthogonalProjection]
    {m H : ℝ → ℂ} (hm0 : ∀ t, Real.log Λ < |t| → m t = 0) {u : ℝ} (v : FlatL2)
    (hv : (v : ℝ → ℂ) =ᵐ[volume] fun t ↦ m t * H (t - u)) :
    ‖((1 : W(s) →L[ℂ] W(s)) - K.starProjection) (Llift (Lf v))‖ ^ 2 ≤
      ∫ t, (1 + t ^ 2) ^ (s / 2) * ‖m t‖ ^ 2 * ‖H (t - u)‖ ^ 2 := by
  have h := sq_norm_complement_annularLift_orderZeroLift_maskedTranslate_le_indicator τ hτ χ Lf
    hLf hΛ Llift hL K v hv
  rwa [indicator_Icc_neg_eq_self_of_forall_lt_abs hm0] at h

/-- Paper: Theorem 12.4.1.1, pp. 515–519. The column bound of the projection defect on the
plateau. With `R = 1 - P` for the orthogonal projection `P` onto a closed subspace `K` of `W(s)`,
if the weighted lift `Ls G` of the unmasked translate `G = H(· - u)` lies in `K` (for the full band,
`weightedLift_reflected_mem_sLocalFullPWSobolev`), then the column of the masked translate
`v = m · H(· - u)`, the mask vanishing for `|t| > log Λ`, satisfies
`‖R Llift (Lf v)‖² ≤ ∫ (1 + t²)^{s/2} ‖1 - m t‖² ‖H(t - u)‖² dt` (`E_out`). -/
theorem sq_norm_complement_annularLift_orderZeroLift_maskedTranslate_le_of_mem {s : ℝ}
    (τ : ℝ≥0ˣ →ₜ* Iₛ) (hτ : RightInverse τ (sIdeleNorm F S)) (χ : PontryaginDual Jₛ)
    (Lf : FlatL2 →ₗᵢ[ℂ] W(0))
    (hLf : ∀ v, (Lf v : Jₛ → ℂ) =ᵐ[ν(0)] fun q ↦ d⁻¹ * (χ q : ℂ)⁻¹ * v (ℓ q))
    {Λ : ℝ} (hΛ : 0 < Λ) (Llift : W(0) →L[ℂ] W(s))
    (hL : ∀ f, (Llift f : Jₛ → ℂ) =ᵐ[ν(s)] (annulus(Λ)).indicator (f : Jₛ → ℂ))
    (Ls : FlatW(s) →ₗᵢ[ℂ] W(s))
    (hLs : ∀ v, (Ls v : Jₛ → ℂ) =ᵐ[ν(s)] fun q ↦ d⁻¹ * (χ q : ℂ)⁻¹ * v (ℓ q))
    (K : Submodule ℂ W(s)) [K.HasOrthogonalProjection]
    {m H : ℝ → ℂ} (hm0 : ∀ t, Real.log Λ < |t| → m t = 0) {u : ℝ} (v : FlatL2)
    (hv : (v : ℝ → ℂ) =ᵐ[volume] fun t ↦ m t * H (t - u)) (G : FlatW(s))
    (hG : (G : ℝ → ℂ) =ᵐ[volume] fun t ↦ H (t - u)) (hGK : Ls G ∈ K) :
    ‖((1 : W(s) →L[ℂ] W(s)) - K.starProjection) (Llift (Lf v))‖ ^ 2 ≤
      ∫ t, (1 + t ^ 2) ^ (s / 2) * ‖1 - m t‖ ^ 2 * ‖H (t - u)‖ ^ 2 := by
  have h := sq_norm_complement_annularLift_orderZeroLift_maskedTranslate_le_of_mem_indicator τ hτ χ
    Lf hLf hΛ Llift hL Ls hLs K v hv G hG hGK
  rwa [indicator_Icc_neg_eq_self_of_forall_lt_abs hm0] at h

/-- Paper: Theorem 12.4.1.1, pp. 515–519. Lemma 2 of the row and column bounds: the row of the
projection defect normalized at its centre.

The row. The flat factor `Y = C_ψ ∘ M_b ∘ T` of the factorization pairs `g ∈ W(0)` with the row
`r_u = T* φ_u = Lf (U* φ_u)` (the last equality is the adjoint of the reflected coordinate on the
band), `φ_u(y) = b(y) conj(ψ(u - y))`. In the defect bound
`norm_hilbertTrace_projectionDefect_le_sum_factors` the right factor is `Y J R`, whose
Hilbert–Schmidt norm is `∫ ‖R J* r_u‖² du` (`hilbertSchmidt_analysisOperator`), the norm being that
of `W(s)`: `J* r_u` lies in `W(s)` and `R = 1 - P` acts there. Since `R` kills the band, any band
vector `p_u` may be subtracted (`norm_one_sub_starProjection_apply_le`), and
`‖R J* r_u‖ ≤ ‖J* r_u - p_u‖_{W(s)}`. Normalizing the weight at the centre `u` of the row,
`p_u = w_s(u)⁻¹ Ls G_u` with `G_u = U* φ_u` in `L²((1 + t²)^{s/2} dt)` (a band vector by
`weightedLift_reflected_mem_sLocalFullPWSobolev`), the difference is the weighted lift of
`g_u (w_s⁻¹ - w_s(u)⁻¹)`, `g_u = U* φ_u`, since `J*` divides by `w_s`
(here `w_s(t) = (1 + t²)^{s/2}`).
Its `W(s)` norm squared is `∫ w_s ‖g_u‖² (w_s⁻¹ - w_s(u)⁻¹)²`, which the Peetre bound of
`exists_sq_inv_intervalSobolevDensity_sub_inv_mul_le` and the uniform centred moments of
`reflected_symm_row_exists_integral_peetre_mul_sq_norm_le` bound by `C (1 + u²)^{-(s+2)/2}`.
Normalizing at a fixed point instead of at `u` would only give `O(1)` far from it.

The statement. For `s ≥ 0`, the lifts `Lf` (order zero) and `Ls` (order `s`), the inclusion
`J : W(s) → W(0)`, `U` as in `reflected_symm_ae_eq_fourierInv` and `ψ` continuously
differentiable with compact support, there is `C ≥ 0` such that for every centre `u`, every
differentiable cutoff `b` with `|b| ≤ 1` and `∫ |b'| ≤ 1`, and every `G` equal to `U* φ_u` almost
everywhere, `‖J* Lf (U* φ_u) - w_s(u)⁻¹ Ls G‖²_{W(s)} ≤ C (1 + u²)^{-(s+2)/2}`. -/
theorem exists_sq_norm_inclusion_adjoint_reflectedRow_sub_le {s : ℝ} (hs : 0 ≤ s)
    (τ : ℝ≥0ˣ →ₜ* Iₛ) (hτ : RightInverse τ (sIdeleNorm F S)) (χ : PontryaginDual Jₛ)
    (U : FlatL2 ≃ₗᵢ[ℂ] FlatL2)
    (hU : ∀ v, ((𝓕 (U v) : FlatL2) : ℝ → ℂ) =ᵐ[volume]
      fun ξ ↦ star (phase(χ) ξ) * ((𝓕 v : FlatL2) : ℝ → ℂ) ξ)
    (Lf : FlatL2 →ₗᵢ[ℂ] W(0))
    (hLf : ∀ v, (Lf v : Jₛ → ℂ) =ᵐ[ν(0)] fun q ↦ d⁻¹ * (χ q : ℂ)⁻¹ * v (ℓ q))
    (Jinc : W(s) →L[ℂ] W(0)) (hJ : ∀ f, (Jinc f : Jₛ → ℂ) =ᵐ[ν(0)] (f : Jₛ → ℂ))
    (Ls : FlatW(s) →ₗᵢ[ℂ] W(s))
    (hLs : ∀ v, (Ls v : Jₛ → ℂ) =ᵐ[ν(s)] fun q ↦ d⁻¹ * (χ q : ℂ)⁻¹ * v (ℓ q))
    {ψ : ℝ → ℂ} (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) :
    ∃ C, 0 ≤ C ∧ ∀ (u : ℝ) (b : ℝ → ℂ), Differentiable ℝ b → (∀ y, ‖b y‖ ≤ 1) →
      Integrable (deriv b) → (∫ y, ‖deriv b y‖) ≤ 1 →
      ∀ (hφ : MemLp (fun y ↦ b y * star (ψ (u - y))) 2 volume) (G : FlatW(s)),
        (G : ℝ → ℂ) =ᵐ[volume] (U.symm (hφ.toLp _) : ℝ → ℂ) →
        ‖Jinc.adjoint (Lf (U.symm (hφ.toLp _))) -
            ((((intervalSobolevDensity 0 0 s u)⁻¹ : ℝ)) : ℂ) • Ls G‖ ^ 2 ≤
          C * (1 + u ^ 2) ^ (-(s + 2) / 2) := by
  obtain ⟨C₁, hC₁, hpeetre⟩ := exists_integral_weight_mul_sq_norm_mul_sq_inv_sub_le hs
  obtain ⟨C₂, hC₂, hmom⟩ :=
    reflected_symm_row_exists_integral_peetre_mul_sq_norm_le χ U hU hψ hψc s
  refine ⟨C₁ * C₂, mul_nonneg hC₁ hC₂, fun u b hb hb1 hbi hbV hφ G hG ↦ ?_⟩
  obtain ⟨hmi, hmle⟩ := hmom u b hb hb1 hbi hbV hφ
  set g : FlatL2 := U.symm (hφ.toLp _) with hg_def
  set c : ℝ := (intervalSobolevDensity 0 0 s u)⁻¹ with hc_def
  have hwpos (t : ℝ) : 0 < intervalSobolevDensity 0 0 s t := by
    rw [intervalSobolevDensity_zero_zero]
    exact Real.rpow_pos_of_pos (by positivity) _
  have hwc : Continuous fun t : ℝ ↦ (intervalSobolevDensity 0 0 s t)⁻¹ := by
    simp only [intervalSobolevDensity_zero_zero]
    exact Continuous.inv₀ (by fun_prop) fun t ↦ (Real.rpow_pos_of_pos (by positivity) _).ne'
  let v : ℝ → ℂ := fun t ↦ (g : ℝ → ℂ) t * ((((intervalSobolevDensity 0 0 s t)⁻¹ - c : ℝ)) : ℂ)
  have hvm : AEStronglyMeasurable v volume :=
    (Lp.aestronglyMeasurable g).mul
      (Complex.continuous_ofReal.comp (hwc.sub continuous_const)).aestronglyMeasurable
  have hGℓ : (fun q ↦ (G : ℝ → ℂ) (ℓ q)) =ᵐ[ν(s)] fun q ↦ (g : ℝ → ℂ) (ℓ q) :=
    (quasiMeasurePreserving_logNorm_defect τ hτ s).ae_eq_comp hG
  have hrep : ((Jinc.adjoint (Lf g) - (c : ℂ) • Ls G : W(s)) : Jₛ → ℂ) =ᵐ[ν(s)]
      fun q ↦ d⁻¹ * (χ q : ℂ)⁻¹ * v (ℓ q) := by
    filter_upwards [Lp.coeFn_sub (Jinc.adjoint (Lf g)) ((c : ℂ) • Ls G),
      Lp.coeFn_smul (c : ℂ) (Ls G),
      inclusion_adjoint_ae_eq_div_intervalSobolevDensity hs Jinc hJ (Lf g),
      ae_of_ae_zero_order (hLf g), hLs G, hGℓ] with q h1 h2 h3 h4 h5 h6
    rw [h1, Pi.sub_apply, h3, h4, h2, Pi.smul_apply, h5, h6, smul_eq_mul]
    have hw0 : (intervalSobolevDensity 0 0 s (ℓ q) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (hwpos _).ne'
    simp only [v, Complex.ofReal_sub, Complex.ofReal_inv]
    field_simp
  obtain ⟨-, hnorm⟩ := integrable_and_sq_norm_eq_integral_of_ae_eq_logLift τ hτ χ _ hvm hrep
  rw [hnorm]
  have hcongr : (fun t ↦ (1 + t ^ 2) ^ (s / 2) * ‖v t‖ ^ 2) = fun t ↦
      (1 + t ^ 2) ^ (s / 2) * ‖(g : ℝ → ℂ) t‖ ^ 2 *
        ((intervalSobolevDensity 0 0 s t)⁻¹ - (intervalSobolevDensity 0 0 s u)⁻¹) ^ 2 := by
    funext t
    simp only [v, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, hc_def]
    ring
  rw [hcongr]
  obtain ⟨-, hle⟩ := hpeetre u g (Lp.aestronglyMeasurable _) hmi
  refine hle.trans ?_
  calc C₁ * (1 + u ^ 2) ^ (-(s + 2) / 2) *
        ∫ t, (1 + (t - u) ^ 2) ^ ((s + 2) / 2) * ‖(g : ℝ → ℂ) t‖ ^ 2
      ≤ C₁ * (1 + u ^ 2) ^ (-(s + 2) / 2) * C₂ :=
        mul_le_mul_of_nonneg_left hmle (by positivity)
    _ = C₁ * C₂ * (1 + u ^ 2) ^ (-(s + 2) / 2) := by ring

/-- Paper: Theorem 12.4.1.1, pp. 515–519. Lemma 2 of the row and column bounds, the row bound
after the complement of the band projection. With the data of
`exists_sq_norm_inclusion_adjoint_reflectedRow_sub_le` and the orthogonal projection `P` onto a
closed subspace `K` of `W(s)`, `R = 1 - P`, there is `C ≥ 0` such that for every centre `u` and
cutoff `b` as there, and every `G = U* φ_u` whose weighted lift lies in `K`,
`‖R J* Lf (U* φ_u)‖²_{W(s)} ≤ C (1 + u²)^{-(s+2)/2}`. This is the row hypothesis of the region
limits (`tendsto_sqrt_setIntegral_mul_sqrt_setIntegral_lowerRegion` and the others), with
`row u = ‖R J* r_u‖²`. -/
theorem exists_sq_norm_complement_inclusion_adjoint_reflectedRow_le {s : ℝ} (hs : 0 ≤ s)
    (τ : ℝ≥0ˣ →ₜ* Iₛ) (hτ : RightInverse τ (sIdeleNorm F S)) (χ : PontryaginDual Jₛ)
    (U : FlatL2 ≃ₗᵢ[ℂ] FlatL2)
    (hU : ∀ v, ((𝓕 (U v) : FlatL2) : ℝ → ℂ) =ᵐ[volume]
      fun ξ ↦ star (phase(χ) ξ) * ((𝓕 v : FlatL2) : ℝ → ℂ) ξ)
    (Lf : FlatL2 →ₗᵢ[ℂ] W(0))
    (hLf : ∀ v, (Lf v : Jₛ → ℂ) =ᵐ[ν(0)] fun q ↦ d⁻¹ * (χ q : ℂ)⁻¹ * v (ℓ q))
    (Jinc : W(s) →L[ℂ] W(0)) (hJ : ∀ f, (Jinc f : Jₛ → ℂ) =ᵐ[ν(0)] (f : Jₛ → ℂ))
    (Ls : FlatW(s) →ₗᵢ[ℂ] W(s))
    (hLs : ∀ v, (Ls v : Jₛ → ℂ) =ᵐ[ν(s)] fun q ↦ d⁻¹ * (χ q : ℂ)⁻¹ * v (ℓ q))
    (K : Submodule ℂ W(s)) [K.HasOrthogonalProjection]
    {ψ : ℝ → ℂ} (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) :
    ∃ C, 0 ≤ C ∧ ∀ (u : ℝ) (b : ℝ → ℂ), Differentiable ℝ b → (∀ y, ‖b y‖ ≤ 1) →
      Integrable (deriv b) → (∫ y, ‖deriv b y‖) ≤ 1 →
      ∀ (hφ : MemLp (fun y ↦ b y * star (ψ (u - y))) 2 volume) (G : FlatW(s)),
        (G : ℝ → ℂ) =ᵐ[volume] (U.symm (hφ.toLp _) : ℝ → ℂ) → Ls G ∈ K →
        ‖((1 : W(s) →L[ℂ] W(s)) - K.starProjection)
            (Jinc.adjoint (Lf (U.symm (hφ.toLp _))))‖ ^ 2 ≤
          C * (1 + u ^ 2) ^ (-(s + 2) / 2) := by
  obtain ⟨C, hC, hrow⟩ := exists_sq_norm_inclusion_adjoint_reflectedRow_sub_le hs τ hτ χ U hU
    Lf hLf Jinc hJ Ls hLs hψ hψc
  refine ⟨C, hC, fun u b hb hb1 hbi hbV hφ G hG hGK ↦ ?_⟩
  have hmem : ((((intervalSobolevDensity 0 0 s u)⁻¹ : ℝ)) : ℂ) • Ls G ∈ K := K.smul_mem _ hGK
  exact (pow_le_pow_left₀ (norm_nonneg _)
    (norm_one_sub_starProjection_apply_le K _ _ hmem) 2).trans
    (hrow u b hb hb1 hbi hbV hφ G hG)

/-- Paper: Theorem 12.4.1.1, pp. 515–519. Lemma 2 of the row and column bounds for monotone
cutoffs: `exists_sq_norm_complement_inclusion_adjoint_reflectedRow_le` with `C` uniform over all
monotone differentiable `b : ℝ → ℝ` with values in `[0, 1]`, which have `∫ |b'| ≤ 1`. -/
theorem exists_sq_norm_complement_inclusion_adjoint_monotoneRow_le {s : ℝ} (hs : 0 ≤ s)
    (τ : ℝ≥0ˣ →ₜ* Iₛ) (hτ : RightInverse τ (sIdeleNorm F S)) (χ : PontryaginDual Jₛ)
    (U : FlatL2 ≃ₗᵢ[ℂ] FlatL2)
    (hU : ∀ v, ((𝓕 (U v) : FlatL2) : ℝ → ℂ) =ᵐ[volume]
      fun ξ ↦ star (phase(χ) ξ) * ((𝓕 v : FlatL2) : ℝ → ℂ) ξ)
    (Lf : FlatL2 →ₗᵢ[ℂ] W(0))
    (hLf : ∀ v, (Lf v : Jₛ → ℂ) =ᵐ[ν(0)] fun q ↦ d⁻¹ * (χ q : ℂ)⁻¹ * v (ℓ q))
    (Jinc : W(s) →L[ℂ] W(0)) (hJ : ∀ f, (Jinc f : Jₛ → ℂ) =ᵐ[ν(0)] (f : Jₛ → ℂ))
    (Ls : FlatW(s) →ₗᵢ[ℂ] W(s))
    (hLs : ∀ v, (Ls v : Jₛ → ℂ) =ᵐ[ν(s)] fun q ↦ d⁻¹ * (χ q : ℂ)⁻¹ * v (ℓ q))
    (K : Submodule ℂ W(s)) [K.HasOrthogonalProjection]
    {ψ : ℝ → ℂ} (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) :
    ∃ C, 0 ≤ C ∧ ∀ (u : ℝ) (b : ℝ → ℝ), Monotone b → Differentiable ℝ b →
      (∀ y, b y ∈ Icc (0 : ℝ) 1) →
      ∀ (hφ : MemLp (fun y ↦ (b y : ℂ) * star (ψ (u - y))) 2 volume) (G : FlatW(s)),
        (G : ℝ → ℂ) =ᵐ[volume] (U.symm (hφ.toLp _) : ℝ → ℂ) → Ls G ∈ K →
        ‖((1 : W(s) →L[ℂ] W(s)) - K.starProjection)
            (Jinc.adjoint (Lf (U.symm (hφ.toLp _))))‖ ^ 2 ≤
          C * (1 + u ^ 2) ^ (-(s + 2) / 2) := by
  obtain ⟨C, hC, hrow⟩ := exists_sq_norm_complement_inclusion_adjoint_reflectedRow_le hs τ hτ χ
    U hU Lf hLf Jinc hJ Ls hLs K hψ hψc
  refine ⟨C, hC, fun u b hmono hb hb01 hφ G hG hGK ↦ ?_⟩
  obtain ⟨hbi, hbV⟩ := integrable_and_integral_norm_deriv_ofReal_le_one_of_monotone hmono
    (fun y ↦ (hb01 y).1) (fun y ↦ (hb01 y).2)
  refine hrow u (fun y ↦ (b y : ℂ)) (Complex.ofRealCLM.differentiable.comp hb) (fun y ↦ ?_)
    hbi hbV hφ G hG hGK
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hb01 y).1]
  exact (hb01 y).2

/-- Paper: Theorem 12.4.1.1, pp. 515–519. Lemma 2 of the row and column bounds for the reflected
masks of the cofinal family: `exists_sq_norm_complement_inclusion_adjoint_reflectedRow_le` with
`C` uniform over all probability measures `γ` whose cutoff `r ↦ C_γ(r)` is differentiable, for the
rows `φ_u(y) = C_γ(e^{-y}) conj(ψ(u - y))`. -/
theorem exists_sq_norm_complement_inclusion_adjoint_maskRow_le {s : ℝ} (hs : 0 ≤ s)
    (τ : ℝ≥0ˣ →ₜ* Iₛ) (hτ : RightInverse τ (sIdeleNorm F S)) (χ : PontryaginDual Jₛ)
    (U : FlatL2 ≃ₗᵢ[ℂ] FlatL2)
    (hU : ∀ v, ((𝓕 (U v) : FlatL2) : ℝ → ℂ) =ᵐ[volume]
      fun ξ ↦ star (phase(χ) ξ) * ((𝓕 v : FlatL2) : ℝ → ℂ) ξ)
    (Lf : FlatL2 →ₗᵢ[ℂ] W(0))
    (hLf : ∀ v, (Lf v : Jₛ → ℂ) =ᵐ[ν(0)] fun q ↦ d⁻¹ * (χ q : ℂ)⁻¹ * v (ℓ q))
    (Jinc : W(s) →L[ℂ] W(0)) (hJ : ∀ f, (Jinc f : Jₛ → ℂ) =ᵐ[ν(0)] (f : Jₛ → ℂ))
    (Ls : FlatW(s) →ₗᵢ[ℂ] W(s))
    (hLs : ∀ v, (Ls v : Jₛ → ℂ) =ᵐ[ν(s)] fun q ↦ d⁻¹ * (χ q : ℂ)⁻¹ * v (ℓ q))
    (K : Submodule ℂ W(s)) [K.HasOrthogonalProjection]
    {ψ : ℝ → ℂ} (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) :
    ∃ C, 0 ≤ C ∧ ∀ (u : ℝ) (γ : Measure ℝ) [IsProbabilityMeasure γ],
      Differentiable ℝ (fun r : ℝ ↦ (Isolated.avgCutoff γ r : ℂ)) →
      ∀ (hφ : MemLp (fun y ↦ (Isolated.avgCutoff γ (Real.exp (-y)) : ℂ) * star (ψ (u - y)))
          2 volume) (G : FlatW(s)),
        (G : ℝ → ℂ) =ᵐ[volume] (U.symm (hφ.toLp _) : ℝ → ℂ) → Ls G ∈ K →
        ‖((1 : W(s) →L[ℂ] W(s)) - K.starProjection)
            (Jinc.adjoint (Lf (U.symm (hφ.toLp _))))‖ ^ 2 ≤
          C * (1 + u ^ 2) ^ (-(s + 2) / 2) := by
  obtain ⟨C, hC, hrow⟩ := exists_sq_norm_complement_inclusion_adjoint_reflectedRow_le hs τ hτ χ
    U hU Lf hLf Jinc hJ Ls hLs K hψ hψc
  refine ⟨C, hC, fun u γ _ hγd hφ G hG hGK ↦ ?_⟩
  obtain ⟨hbi, hbV⟩ := integrable_and_integral_norm_deriv_reflectedMask_le_one γ
  refine hrow u (fun y ↦ (Isolated.avgCutoff γ (Real.exp (-y)) : ℂ))
    (hγd.comp (Real.differentiable_exp.comp differentiable_neg)) (fun y ↦ ?_) hbi hbV hφ G hG hGK
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Isolated.avgCutoff_nonneg γ _)]
  exact Isolated.avgCutoff_le_one γ _

/-- Paper: Theorem 12.4.1.1, pp. 515–519. Lemma 3 of the row and column bounds: the rows of the
projection defect vanish to the left of the frequency cutoff. If `b = 0` on `(-∞, a)` and
`ψ = 0` on `(-∞, -M)`, then for every `u < a - M` the row `R J* Lf (U* φ_u)` of `W(s)`,
`φ_u(y) = b(y) conj(ψ(u - y))`, is zero, for any operator `P` and `R = 1 - P`. This is the
vanishing hypothesis of `tendsto_sqrt_setIntegral_mul_sqrt_setIntegral_lowerRegion`
(`a = -N/2`). -/
theorem complement_inclusion_adjoint_reflectedRow_eq_zero_of_lt {s : ℝ}
    (U : FlatL2 ≃ₗᵢ[ℂ] FlatL2) (Lf : FlatL2 →ₗᵢ[ℂ] W(0)) (Jinc : W(s) →L[ℂ] W(0))
    (P : W(s) →L[ℂ] W(s)) {b ψ : ℝ → ℂ} {a M : ℝ} (hb : ∀ y, y < a → b y = 0)
    (hψ : ∀ x, x < -M → ψ x = 0) {u : ℝ} (hu : u < a - M)
    (hφ : MemLp (fun y ↦ b y * star (ψ (u - y))) 2 volume) :
    ((1 : W(s) →L[ℂ] W(s)) - P) (Jinc.adjoint (Lf (U.symm (hφ.toLp _)))) = 0 := by
  rw [toLp_reflectedRow_eq_zero_of_lt hb hψ hu hφ, map_zero, map_zero, map_zero, map_zero]

end Quotient

end RiemannMasullo
