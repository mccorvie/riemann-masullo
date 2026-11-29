module

public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.Fourier.Convolution
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Convolution by an integrable kernel on `L²(ℝ)`

Young's inequality for the exponents `(1, 2, 2)`: convolution with an integrable kernel `h` is a
bounded operator on `L²(ℝ)` of norm at most `∫ |h|`.

* `lintegral_mul_sq_le`. Cauchy–Schwarz for lower integrals with a weight:
  `(∫ f g)² ≤ (∫ f) (∫ f g²)`.
* `lintegral_convolution_sq_le`. `∫ (∫ |h t| |v (x - t)| dt)² dx ≤ (∫ |h|)² ∫ |v|²`, by
  Cauchy–Schwarz in `t` for each `x`, then Tonelli and translation invariance.
* `eLpNorm_convolution_two_le`, `memLp_convolution_two`. `‖h ⋆ v‖₂ ≤ ‖h‖₁ ‖v‖₂`.
* `ae_convolutionExistsAt_of_integrable_of_memLp`. The convolution integral converges absolutely at
  almost every point.
* `exists_l2ConvolutionCLM` (L3 of #7354). A continuous linear `C` on `L²(ℝ)` with
  `C v = ∫ h (· - y) v y dy` almost everywhere and `‖C‖ ≤ ∫ |h|`;
  `exists_l2ConvolutionCLM_schwartz` for a Schwartz kernel.
* `l2Convolution_toLp_schwartz`, `schwartz_convolution_assoc`,
  `l2ConvolutionCLM_eq_comp_add_comp`. On Schwartz inputs such an operator is Mathlib's Schwartz
  convolution; Schwartz convolution is associative; so a kernel `q = a₁ ⋆ b₁ + a₂ ⋆ b₂` of
  Schwartz functions gives `C_q = C_{a₁} C_{b₁} + C_{a₂} C_{b₂}` on `L²(ℝ)`, by density of
  Schwartz functions.
-/

public noncomputable section

open MeasureTheory Filter
open scoped ENNReal Convolution SchwartzMap FourierTransform

namespace RiemannMasullo

/-- Cauchy–Schwarz for lower Lebesgue integrals with the weight `f`:
`(∫ f g)² ≤ (∫ f) (∫ f g²)`. -/
theorem lintegral_mul_sq_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ≥0∞} (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) :
    (∫⁻ a, f a * g a ∂μ) ^ 2 ≤ (∫⁻ a, f a ∂μ) * ∫⁻ a, f a * g a ^ 2 ∂μ := by
  have heq (a : α) : f a ^ (1 / 2 : ℝ) * (f a * g a ^ 2) ^ (1 / 2 : ℝ) = f a * g a := by
    rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← mul_assoc, ← sq, ← mul_pow,
      ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have hH : ∫⁻ a, f a * g a ∂μ ≤
      (∫⁻ a, f a ∂μ) ^ (1 / 2 : ℝ) * (∫⁻ a, f a * g a ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
    calc ∫⁻ a, f a * g a ∂μ
        = ∫⁻ a, f a ^ (1 / 2 : ℝ) * (f a * g a ^ 2) ^ (1 / 2 : ℝ) ∂μ :=
          lintegral_congr fun a ↦ (heq a).symm
      _ ≤ _ := ENNReal.lintegral_mul_norm_pow_le hf (hf.mul (hg.pow_const 2))
          (by norm_num) (by norm_num) (by norm_num)
  calc (∫⁻ a, f a * g a ∂μ) ^ 2
      ≤ ((∫⁻ a, f a ∂μ) ^ (1 / 2 : ℝ) * (∫⁻ a, f a * g a ^ 2 ∂μ) ^ (1 / 2 : ℝ)) ^ 2 := by
        gcongr
    _ = (∫⁻ a, f a ∂μ) * ∫⁻ a, f a * g a ^ 2 ∂μ := by
        rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
          ← ENNReal.rpow_mul]
        norm_num

/-- Young's inequality for the exponents `(1, 2, 2)` on the line, for lower integrals:
`∫ (∫ |h t| |v (x - t)| dt)² dx ≤ (∫ |h|)² ∫ |v|²`. -/
theorem lintegral_convolution_sq_le {E E' : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup E'] {h : ℝ → E} {v : ℝ → E'}
    (hh : AEStronglyMeasurable h) (hv : AEStronglyMeasurable v) :
    ∫⁻ x, (∫⁻ t, ‖h t‖ₑ * ‖v (x - t)‖ₑ) ^ 2 ≤
      (∫⁻ t, ‖h t‖ₑ) ^ 2 * ∫⁻ x, ‖v x‖ₑ ^ 2 := by
  have hvx (x : ℝ) : AEMeasurable (fun t ↦ ‖v (x - t)‖ₑ) :=
    (hv.mono_ac (quasiMeasurePreserving_sub_left_of_right_invariant volume x).absolutelyContinuous
      |>.comp_measurable (measurable_id.const_sub x)).eNorm
  have hprod : AEMeasurable (Function.uncurry fun x t : ℝ ↦ ‖h t‖ₑ * ‖v (x - t)‖ₑ ^ 2)
      ((volume : Measure ℝ).prod volume) := by
    have h1 : AEMeasurable (fun p : ℝ × ℝ ↦ ‖h p.2‖ₑ) ((volume : Measure ℝ).prod volume) :=
      hh.eNorm.comp_snd
    have h2 : AEMeasurable (fun p : ℝ × ℝ ↦ ‖v (p.1 - p.2)‖ₑ)
        ((volume : Measure ℝ).prod volume) :=
      hv.eNorm.comp_quasiMeasurePreserving
        (quasiMeasurePreserving_sub_of_right_invariant volume volume)
    exact h1.mul (h2.pow_const 2)
  calc ∫⁻ x, (∫⁻ t, ‖h t‖ₑ * ‖v (x - t)‖ₑ) ^ 2
      ≤ ∫⁻ x, (∫⁻ t, ‖h t‖ₑ) * ∫⁻ t, ‖h t‖ₑ * ‖v (x - t)‖ₑ ^ 2 :=
        lintegral_mono fun x ↦ lintegral_mul_sq_le hh.eNorm (hvx x)
    _ = (∫⁻ t, ‖h t‖ₑ) * ∫⁻ x, ∫⁻ t, ‖h t‖ₑ * ‖v (x - t)‖ₑ ^ 2 :=
        lintegral_const_mul'' _ hprod.lintegral_prod_right'
    _ = (∫⁻ t, ‖h t‖ₑ) * ∫⁻ t, ∫⁻ x, ‖h t‖ₑ * ‖v (x - t)‖ₑ ^ 2 := by
        rw [lintegral_lintegral_swap hprod]
    _ = (∫⁻ t, ‖h t‖ₑ) * ∫⁻ t, ‖h t‖ₑ * ∫⁻ x, ‖v x‖ₑ ^ 2 := by
        congr 1
        refine lintegral_congr fun t ↦ ?_
        rw [lintegral_const_mul' _ _ eNorm_ne_top]
        congr 1
        exact lintegral_sub_right_eq_self (fun x ↦ ‖v x‖ₑ ^ 2) t
    _ = (∫⁻ t, ‖h t‖ₑ) ^ 2 * ∫⁻ x, ‖v x‖ₑ ^ 2 := by
        rw [lintegral_mul_const'' _ hh.eNorm]
        ring

local notation "cmul" => ContinuousLinearMap.mul ℂ ℂ

private theorem eLpNorm_two_sq {f : ℝ → ℂ} (hf : AEStronglyMeasurable f) :
    eLpNorm f 2 volume ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 := by
  have h := eLpNorm_nnreal_pow_eq_lintegral (μ := volume) (p := 2) (by norm_num) hf
  simpa only [ENNReal.coe_ofNat, NNReal.coe_ofNat, ENNReal.rpow_two] using h

private theorem eNorm_convolution_le_lintegral (h v : ℝ → ℂ) (x : ℝ) :
    ‖(h ⋆[cmul] v) x‖ₑ ≤ ∫⁻ t, ‖h t‖ₑ * ‖v (x - t)‖ₑ := by
  rw [convolution_def]
  refine (eNorm_integral_le_lintegral_eNorm _).trans_eq ?_
  refine lintegral_congr fun t ↦ ?_
  rw [ContinuousLinearMap.mul_apply', eNorm_mul]

/-- Young's inequality for the exponents `(1, 2, 2)` on the line: `‖h ⋆ v‖₂ ≤ ‖h‖₁ ‖v‖₂`. -/
theorem eLpNorm_convolution_two_le {h v : ℝ → ℂ}
    (hh : AEStronglyMeasurable h) (hv : AEStronglyMeasurable v) :
    eLpNorm (h ⋆[cmul] v) 2 volume ≤ eLpNorm h 1 volume * eLpNorm v 2 volume := by
  have hc : AEStronglyMeasurable (h ⋆[cmul] v) := hh.convolution cmul hv
  rw [← ENNReal.pow_le_pow_left_iff two_ne_zero, eLpNorm_two_sq hc, mul_pow, eLpNorm_two_sq hv,
    eLpNorm_one_eq_lintegral_eNorm hh]
  calc ∫⁻ x, ‖(h ⋆[cmul] v) x‖ₑ ^ 2 ≤ ∫⁻ x, (∫⁻ t, ‖h t‖ₑ * ‖v (x - t)‖ₑ) ^ 2 :=
        lintegral_mono fun x ↦ by gcongr; exact eNorm_convolution_le_lintegral h v x
    _ ≤ _ := lintegral_convolution_sq_le hh hv

/-- Convolution with an integrable kernel maps `L²(ℝ)` to `L²(ℝ)`. -/
theorem memLp_convolution_two {h v : ℝ → ℂ} (hh : Integrable h) (hv : MemLp v 2) :
    MemLp (h ⋆[cmul] v) 2 :=
  memLp_iff.mpr <|
    (eLpNorm_convolution_two_le hh.aestronglyMeasurable hv.aestronglyMeasurable).trans_lt
      (ENNReal.mul_lt_top (memLp_one_iff_integrable.mpr hh).eLpNorm_lt_top hv.eLpNorm_lt_top)

/-- For an integrable kernel and a square-integrable function the convolution integral converges
absolutely at almost every point. -/
theorem ae_convolutionExistsAt_of_integrable_of_memLp {h v : ℝ → ℂ} (hh : Integrable h)
    (hv : MemLp v 2) : ∀ᵐ x, ConvolutionExistsAt h v x cmul volume := by
  have hprod : AEMeasurable (Function.uncurry fun x t : ℝ ↦ ‖h t‖ₑ * ‖v (x - t)‖ₑ)
      ((volume : Measure ℝ).prod volume) := by
    have h1 : AEMeasurable (fun p : ℝ × ℝ ↦ ‖h p.2‖ₑ) ((volume : Measure ℝ).prod volume) :=
      hh.aestronglyMeasurable.eNorm.comp_snd
    have h2 : AEMeasurable (fun p : ℝ × ℝ ↦ ‖v (p.1 - p.2)‖ₑ)
        ((volume : Measure ℝ).prod volume) :=
      hv.aestronglyMeasurable.eNorm.comp_quasiMeasurePreserving
        (quasiMeasurePreserving_sub_of_right_invariant volume volume)
    exact h1.mul h2
  have hF : AEMeasurable (fun x ↦ ∫⁻ t, ‖h t‖ₑ * ‖v (x - t)‖ₑ) :=
    hprod.lintegral_prod_right'
  have hfin : ∫⁻ x, (∫⁻ t, ‖h t‖ₑ * ‖v (x - t)‖ₑ) ^ 2 ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_
      (lintegral_convolution_sq_le hh.aestronglyMeasurable hv.aestronglyMeasurable)
    refine ENNReal.mul_ne_top (ENNReal.pow_ne_top hh.hasFiniteIntegral.ne) ?_
    rw [← eLpNorm_two_sq hv.aestronglyMeasurable]
    exact ENNReal.pow_ne_top hv.eLpNorm_lt_top.ne
  filter_upwards [ae_lt_top' (hF.pow_const 2) hfin] with x hx
  refine ⟨hh.aestronglyMeasurable.convolution_integrand_snd cmul hv.aestronglyMeasurable x, ?_⟩
  have hx' : ∫⁻ t, ‖h t‖ₑ * ‖v (x - t)‖ₑ < ∞ :=
    (ENNReal.pow_lt_top_iff.mp hx).resolve_right two_ne_zero
  refine (lintegral_congr fun t ↦ ?_).trans_lt hx'
  simp only [ContinuousLinearMap.mul_apply', eNorm_mul]

local notation "FlatL2" => Lp ℂ 2 (volume : Measure ℝ)

/-- L3 of #7354. Convolution with an integrable kernel `h` is a continuous linear operator `C` on
`L²(ℝ)`: `C v = ∫ h (· - y) v y dy` almost everywhere, and `‖C‖ ≤ ∫ |h|` (Young's inequality). -/
theorem exists_l2ConvolutionCLM {h : ℝ → ℂ} (hh : Integrable h) :
    ∃ C : FlatL2 →L[ℂ] FlatL2,
      (∀ v, (C v : ℝ → ℂ) =ᵐ[volume] fun x ↦ ∫ y, h (x - y) * v y) ∧ ‖C‖ ≤ ∫ x, ‖h x‖ := by
  let conv (v : FlatL2) : ℝ → ℂ := h ⋆[cmul] (v : ℝ → ℂ)
  have hmem (v : FlatL2) : MemLp (conv v) 2 := memLp_convolution_two hh (Lp.memLp v)
  have hadd (v w : FlatL2) : conv (v + w) =ᵐ[volume] conv v + conv w := by
    have hc : conv (v + w) = h ⋆[cmul] ((v : ℝ → ℂ) + (w : ℝ → ℂ)) :=
      convolution_congr cmul (EventuallyEq.refl _ h) (Lp.coeFn_add v w)
    filter_upwards [ae_convolutionExistsAt_of_integrable_of_memLp hh (Lp.memLp v),
      ae_convolutionExistsAt_of_integrable_of_memLp hh (Lp.memLp w)] with x hv hw
    rw [hc, Pi.add_apply]
    exact hv.distrib_add hw
  have hsmul (c : ℂ) (v : FlatL2) : conv (c • v) = c • conv v := by
    have hc : conv (c • v) = h ⋆[cmul] (c • (v : ℝ → ℂ)) :=
      convolution_congr cmul (EventuallyEq.refl _ h) (Lp.coeFn_smul c v)
    rw [hc, convolution_smul]
  let C₀ : FlatL2 →ₗ[ℂ] FlatL2 :=
    { toFun := fun v ↦ (hmem v).toLp (conv v)
      map_add' := fun v w ↦ by
        rw [← MemLp.toLp_add]
        exact MemLp.toLp_congr _ _ (hadd v w)
      map_smul' := fun c v ↦ by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ (EventuallyEq.of_eq (hsmul c v)) }
  have hbound (v : FlatL2) : ‖C₀ v‖ ≤ (∫ x, ‖h x‖) * ‖v‖ := by
    change ‖(hmem v).toLp (conv v)‖ ≤ _
    rw [Lp.norm_toLp, Lp.norm_def, integral_norm_eq_lintegral_eNorm hh.aestronglyMeasurable,
      ← eLpNorm_one_eq_lintegral_eNorm hh.aestronglyMeasurable, ← ENNReal.toReal_mul]
    refine ENNReal.toReal_mono (ENNReal.mul_ne_top
      (memLp_one_iff_integrable.mpr hh).eLpNorm_lt_top.ne (Lp.memLp v).eLpNorm_lt_top.ne) ?_
    exact eLpNorm_convolution_two_le hh.aestronglyMeasurable (Lp.memLp v).aestronglyMeasurable
  refine ⟨C₀.mkContinuous (∫ x, ‖h x‖) hbound, fun v ↦ ?_,
    LinearMap.mkContinuous_norm_le _ (integral_nonneg fun x ↦ norm_nonneg _) _⟩
  refine ((hmem v).coeFn_toLp).trans (ae_of_all _ fun x ↦ ?_)
  change (h ⋆[cmul] (v : ℝ → ℂ)) x = _
  rw [convolution_eq_swap]
  rfl

/-- L3 of #7354 for a Schwartz kernel: convolution with `h : 𝓢(ℝ, ℂ)` is a continuous linear
operator `C` on `L²(ℝ)` with `C v = ∫ h (· - y) v y dy` almost everywhere. -/
theorem exists_l2ConvolutionCLM_schwartz (h : 𝓢(ℝ, ℂ)) :
    ∃ C : FlatL2 →L[ℂ] FlatL2,
      (∀ v, (C v : ℝ → ℂ) =ᵐ[volume] fun x ↦ ∫ y, h (x - y) * v y) ∧ ‖C‖ ≤ ∫ x, ‖h x‖ :=
  exists_l2ConvolutionCLM h.integrable

/-- On Schwartz inputs an `L²` convolution operator with a Schwartz kernel `h` is Mathlib's
Schwartz convolution with `h`. -/
theorem l2Convolution_toLp_schwartz {h : 𝓢(ℝ, ℂ)} {C : FlatL2 →L[ℂ] FlatL2}
    (hC : ∀ v, (C v : ℝ → ℂ) =ᵐ[volume] fun x ↦ ∫ y, h (x - y) * v y) (f : 𝓢(ℝ, ℂ)) :
    C (f.toLp 2) = (SchwartzMap.convolution cmul h f).toLp 2 := by
  apply Lp.ext
  refine (hC _).trans (EventuallyEq.trans (ae_of_all _ fun x ↦ ?_)
    (SchwartzMap.coeFn_toLp _ 2 volume).symm)
  rw [SchwartzMap.convolution_apply, convolution_eq_swap]
  refine integral_congr_ae ((SchwartzMap.coeFn_toLp f 2 volume).mono fun y hy ↦ ?_)
  simp only [hy, ContinuousLinearMap.mul_apply']

/-- Schwartz convolution on the line is associative. -/
theorem schwartz_convolution_assoc (a b c : 𝓢(ℝ, ℂ)) :
    SchwartzMap.convolution cmul (SchwartzMap.convolution cmul a b) c =
      SchwartzMap.convolution cmul a (SchwartzMap.convolution cmul b c) := by
  have h : 𝓕 (SchwartzMap.convolution cmul (SchwartzMap.convolution cmul a b) c) =
      𝓕 (SchwartzMap.convolution cmul a (SchwartzMap.convolution cmul b c)) := by
    ext ξ
    simp only [SchwartzMap.fourier_convolution, SchwartzMap.pairing_apply_apply,
      ContinuousLinearMap.mul_apply', mul_assoc]
  calc _ = 𝓕⁻ (𝓕 (SchwartzMap.convolution cmul (SchwartzMap.convolution cmul a b) c) :
          𝓢(ℝ, ℂ)) := (FourierTransform.fourierInv_fourier_eq _).symm
    _ = 𝓕⁻ (𝓕 (SchwartzMap.convolution cmul a (SchwartzMap.convolution cmul b c)) :
          𝓢(ℝ, ℂ)) := by rw [h]
    _ = _ := FourierTransform.fourierInv_fourier_eq _

/-- If a Schwartz kernel is `q = a₁ ⋆ b₁ + a₂ ⋆ b₂` with Schwartz `aᵢ, bᵢ`, the `L²` convolution
operators satisfy `C_q = C_{a₁} C_{b₁} + C_{a₂} C_{b₂}`. Both sides are continuous and agree on
the dense subspace of Schwartz functions, where convolution is associative. -/
theorem l2ConvolutionCLM_eq_comp_add_comp {q a₁ b₁ a₂ b₂ : 𝓢(ℝ, ℂ)}
    (hq : (q : ℝ → ℂ) =
      (a₁ : ℝ → ℂ) ⋆[cmul] (b₁ : ℝ → ℂ) + (a₂ : ℝ → ℂ) ⋆[cmul] (b₂ : ℝ → ℂ))
    {Cq Ca₁ Cb₁ Ca₂ Cb₂ : FlatL2 →L[ℂ] FlatL2}
    (hCq : ∀ v, (Cq v : ℝ → ℂ) =ᵐ[volume] fun x ↦ ∫ y, q (x - y) * v y)
    (hCa₁ : ∀ v, (Ca₁ v : ℝ → ℂ) =ᵐ[volume] fun x ↦ ∫ y, a₁ (x - y) * v y)
    (hCb₁ : ∀ v, (Cb₁ v : ℝ → ℂ) =ᵐ[volume] fun x ↦ ∫ y, b₁ (x - y) * v y)
    (hCa₂ : ∀ v, (Ca₂ v : ℝ → ℂ) =ᵐ[volume] fun x ↦ ∫ y, a₂ (x - y) * v y)
    (hCb₂ : ∀ v, (Cb₂ v : ℝ → ℂ) =ᵐ[volume] fun x ↦ ∫ y, b₂ (x - y) * v y) :
    Cq = Ca₁.comp Cb₁ + Ca₂.comp Cb₂ := by
  have hq' : q = SchwartzMap.convolution cmul a₁ b₁ + SchwartzMap.convolution cmul a₂ b₂ := by
    ext x
    rw [add_apply, SchwartzMap.convolution_apply, SchwartzMap.convolution_apply]
    exact congrFun hq x
  have hdense := SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℂ) (μ := volume)
    (p := 2) ENNReal.ofNat_ne_top
  apply DFunLike.coe_injective
  refine hdense.equalizer Cq.continuous (Ca₁.comp Cb₁ + Ca₂.comp Cb₂).continuous ?_
  funext f
  simp only [Function.comp_apply, SchwartzMap.toLpCLM_apply, add_apply,
    ContinuousLinearMap.comp_apply]
  rw [l2Convolution_toLp_schwartz hCq, l2Convolution_toLp_schwartz hCb₁,
    l2Convolution_toLp_schwartz hCa₁, l2Convolution_toLp_schwartz hCb₂,
    l2Convolution_toLp_schwartz hCa₂, ← schwartz_convolution_assoc,
    ← schwartz_convolution_assoc, hq', map_add, add_apply]
  exact map_add (SchwartzMap.toLpCLM ℂ ℂ 2 volume) _ _

end RiemannMasullo
