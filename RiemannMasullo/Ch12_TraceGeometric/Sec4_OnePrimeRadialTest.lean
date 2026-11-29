module

public import RiemannMasullo.Ch10_TraceSpectral.Sec1
public import RiemannMasullo.AppA_AlgebraicNT.Sec3
import RiemannMasullo.AppD_SchwartzBruhat.Sec1a
import RiemannMasullo.ForMathlib.MeasureTheory.Group.Arithmetic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # The radial test action at half density

The norm pushforward of the quotient Tamagawa measure, followed by reciprocal
change of variables, identifies the test action with the additive dilation
integral used by the rational one-prime trace calculation.
-/

public noncomputable section

open Function IsDedekindDomain MeasureTheory NumberField Set
open scoped ComplexConjugate NNReal NumberField.AdeleRing

namespace RiemannMasullo.OnePrimePW

set_option quotPrecheck false

private def radialExp : ℝ ≃ₜ ℝ≥0ˣ :=
  Real.expOrderIso.toHomeomorph.trans (Nonneg.unitsHomeomorphPos ℝ).symm

private theorem radialExp_val (x : ℝ) : ((radialExp x).val : ℝ) = Real.exp x := by
  rfl

private theorem positiveRealHaar_eq_map_radialExp : positiveRealHaar = volume.map radialExp := by
  apply congrArg (fun f : ℝ → ℝ≥0ˣ ↦ volume.map f)
  funext x
  apply Units.ext
  apply NNReal.eq
  rw [radialExp_val]
  exact Real.coe_toNNReal _ (Real.exp_pos x).le

/-- The reciprocal positive norm coordinate carries one extra inverse norm
factor when one rewrites the logarithmic Haar integral as an additive integral. -/
theorem integral_positiveRealHaar_reciprocal (f : ℝ → ℂ) :
    (∫ t : ℝ≥0ˣ, (((t⁻¹).val : ℝ) : ℂ) * f ((t⁻¹).val : ℝ) ∂positiveRealHaar) =
      ∫ d in Ioi (0 : ℝ), f d := by
  let : BorelSpace ℝ≥0ˣ := borelSpace_units_of_continuousInv₀ ℝ≥0
  have hInv (x : ℝ) : (((radialExp x)⁻¹).val : ℝ) = Real.exp (-x) := by
    rw [Units.val_inv_eq_inv_val, NNReal.coe_inv, radialExp_val, Real.exp_neg]
  rw [positiveRealHaar_eq_map_radialExp, radialExp.measurableEmbedding.integral_map]
  simp_rw [hInv]
  rw [integral_neg_eq_self (fun t : ℝ ↦ (Real.exp t : ℂ) * f (Real.exp t)) (volume : Measure ℝ)]
  simpa only [Complex.real_smul] using integral_comp_exp f

section Quotient

attribute [local instance] instSIdeleQuotientMeasurableSpaceSec1
  instSIdeleQuotientBorelSpaceSec1 instSIdeleQuotientT2Sec1
  instSIdeleQuotientLocallyCompactSec1 instSIdeleQuotientSecondCountableSec1
  instSIdeleQuotientHaarMeasureSec1

variable {F : Type*} [Field F] [NumberField F] {S : Finset (HeightOneSpectrum (𝓞 F))}

local notation "Jₛ" => SIdeleQuotient F S
local notation "J₁" => (sIdeleQuotientNorm F S).ker
local notation "mₛ" => continuousSIdeleQuotientNorm F S
local notation "μₛ" => sLocalQuotientTamagawaMeasure F S
local notation "μ₁" => sLocalNormOneQuotientMeasure F S
local notation "Nₛ" => (fun x : Jₛ ↦ ((mₛ x).val : ℝ))
local notation "νₛ" => intervalSobolevMeasure μₛ (fun x ↦ Real.log (Nₛ x)) 0 0 0
local notation "Hₛ" => Lp ℂ 2 νₛ

private theorem quotientNorm_pos (x : Jₛ) : 0 < Nₛ x :=
  NNReal.coe_pos.mpr (Units.zero_lt _)

private theorem quotientNorm_inv_mul (y x : Jₛ) :
    Nₛ (y⁻¹ * x) = (Nₛ y)⁻¹ * Nₛ x := by
  simp only [map_mul, map_inv, Units.val_mul, NNReal.coe_mul, Units.val_inv_eq_inv_val, NNReal.coe_inv]

/-- The compact norm-one quotient has positive Tamagawa mass. -/
theorem sLocal_normOneMass_pos : 0 < (μ₁).real univ := by
  let : MeasurableSpace J₁ := borel _
  let : BorelSpace J₁ := ⟨rfl⟩
  let : CompactSpace J₁ := isCompact_iff_compactSpace.mp
    ((isProperMap_sIdeleQuotientNorm F S).isCompact_preimage (isCompact_singleton (x := 1)))
  let : (μ₁).IsHaarMeasure := (sLocalNormOneQuotientMeasure_normProduct (F := F) (S := S)).1
  exact measureReal_univ_pos

/-- Paper: Theorem 3.3.1.1(3), p. 129. Pushing the quotient Haar measure along
the norm gives the logarithmic Haar measure scaled by the norm-one mass. -/
theorem map_sLocalQuotientTamagawaMeasure_norm :
    (μₛ).map mₛ = ((μ₁) univ) • positiveRealHaar := by
  let : MeasurableSpace J₁ := borel _
  let : BorelSpace J₁ := ⟨rfl⟩
  let : BorelSpace ℝ≥0ˣ := borelSpace_units_of_continuousInv₀ ℝ≥0
  let : SigmaFinite positiveRealHaar := by
    rw [positiveRealHaar_eq_map_radialExp]
    exact radialExp.toMeasurableEquiv.sigmaFinite_map
  let π := Units.map (adeleProjection F S).toMonoidHom
  have hπ : Continuous π := (continuous_fst.prodMk (continuous_pi fun v : S ↦
    (RestrictedProduct.continuous_eval v.val).comp continuous_snd)).units_map _
  let τ : ℝ≥0ˣ →ₜ* (SAdeleRing F S)ˣ := ⟨π.comp (canonicalIdeleNormSection F),
    hπ.comp (canonicalIdeleNormSection_continuous F)⟩
  have hτ : RightInverse τ (sIdeleNorm F S) := sIdeleNorm_project_canonicalSection F S
  let P (z : J₁ × ℝ≥0ˣ) : Jₛ := (z.1 : Jₛ) * QuotientGroup.mk (τ z.2)
  have hP : Measurable P := (continuous_subtype_val.measurable.comp measurable_fst).mul
    ((QuotientGroup.continuous_mk.comp τ.continuous).measurable.comp measurable_snd)
  have hsplit : ((μ₁).prod positiveRealHaar).map P = μₛ :=
    (sLocalNormOneQuotientMeasure_normProduct (F := F) (S := S)).2 τ hτ
  have hproj : mₛ ∘ P = Prod.snd := by
    ext z : 1
    change mₛ ((z.1 : Jₛ) * QuotientGroup.mk (τ z.2)) = z.2
    rw [map_mul, show mₛ (z.1 : Jₛ) = 1 from z.1.property, one_mul]
    exact (sIdeleQuotientNorm_mk F S (τ z.2)).trans (hτ z.2)
  have hm : Measurable (mₛ : Jₛ → ℝ≥0ˣ) := (continuousSIdeleQuotientNorm F S).continuous.measurable
  rw [← hsplit, Measure.map_map hm hP, hproj, Measure.map_snd_prod]

/-- Paper: (9.3.1.2), p. 419 and Theorem 12.4.1.1, pp. 515–517. On a radial
half-density representative the actual quotient test action is an additive
dilation average in the reciprocal norm coordinate.
Reconstruction: The kernel normalization includes both the norm-one Haar
mass and the factor converting logarithmic Haar measure to additive measure. -/
theorem sLocal_halfDensity_testAction_apply
    (φ : BruhatCompactSupport Jₛ) (ψ q : ℝ → ℂ) (hψ : Measurable ψ) (hq : Measurable q)
    (u : Hₛ) (hu : (u : Jₛ → ℂ) =ᵐ[μₛ] fun x ↦ (Real.sqrt (Nₛ x) : ℂ) * q (Nₛ x))
    (hmatch : ∀ y : Jₛ, ψ ((Nₛ y)⁻¹) = ((μ₁).real univ : ℂ) * (Real.sqrt (Nₛ y) : ℂ) * φ.val y) :
    (hardySobolevTestAction μₛ mₛ 0 0 0 le_rfl le_rfl φ u : Jₛ → ℂ) =ᵐ[μₛ]
      fun x ↦ (Real.sqrt (Nₛ x) : ℂ) * ∫ d in Ioi (0 : ℝ), ψ d * q (Nₛ x * d) := by
  let : BorelSpace ℝ≥0ˣ := borelSpace_units_of_continuousInv₀ ℝ≥0
  let c : ℂ := ((μ₁).real univ : ℂ)
  have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr (sLocal_normOneMass_pos (F := F) (S := S)).ne'
  filter_upwards [hardySobolevTestAction_apply μₛ mₛ 0 0 0 le_rfl le_rfl φ u] with x hx
  let X : ℝ := Nₛ x
  let K (t : ℝ≥0ˣ) : ℂ := (((t⁻¹).val : ℝ) : ℂ) * (ψ ((t⁻¹).val : ℝ) * q (X * ((t⁻¹).val : ℝ)))
  have hval : Measurable (fun t : ℝ≥0ˣ ↦ ((t⁻¹).val : ℝ)) :=
    (NNReal.continuous_coe.comp (Units.continuous_val.comp continuous_inv)).measurable
  have hK : Measurable K := (Complex.measurable_ofReal.comp hval).mul
    ((hψ.comp hval).mul (hq.comp (measurable_const.mul hval)))
  have hprev : MeasurePreserving (fun y : Jₛ ↦ y⁻¹ * x) μₛ μₛ :=
    (measurePreserving_mul_right μₛ x).comp (Measure.measurePreserving_inv μₛ)
  rw [hx]
  change (∫ y, φ.val y * u (y⁻¹ * x) ∂μₛ) =
    (Real.sqrt X : ℂ) * ∫ d in Ioi (0 : ℝ), ψ d * q (X * d)
  calc
    _ = ∫ y, (c⁻¹ * (Real.sqrt X : ℂ)) * K (mₛ y) ∂μₛ := by
      apply integral_congr_ae
      filter_upwards [hprev.quasiMeasurePreserving.ae_eq_comp hu] with y hyu
      change u (y⁻¹ * x) = (Real.sqrt (Nₛ (y⁻¹ * x)) : ℂ) * q (Nₛ (y⁻¹ * x)) at hyu
      have hy := quotientNorm_pos y
      have hNy : (Nₛ y)⁻¹ * Real.sqrt (Nₛ y) = (Real.sqrt (Nₛ y))⁻¹ := by
        have hroot : Real.sqrt (Nₛ y) ≠ 0 := (Real.sqrt_pos.2 hy).ne'
        field_simp [hy.ne', hroot]
        nlinarith only [Real.sq_sqrt hy.le]
      rw [hyu, quotientNorm_inv_mul, Real.sqrt_mul (inv_nonneg.mpr hy.le), Real.sqrt_inv]
      change φ.val y * ((↑((Real.sqrt (Nₛ y))⁻¹ * Real.sqrt X) : ℂ) * q ((Nₛ y)⁻¹ * X)) =
        c⁻¹ * (Real.sqrt X : ℂ) * K (mₛ y)
      have hKval : K (mₛ y) = (↑((Nₛ y)⁻¹) : ℂ) *
          ((c * (Real.sqrt (Nₛ y) : ℂ) * φ.val y) * q (X * (Nₛ y)⁻¹)) := by
        simp only [K, Units.val_inv_eq_inv_val, NNReal.coe_inv, hmatch, c]
      rw [hKval, mul_comm ((Nₛ y)⁻¹) X, Complex.ofReal_mul, Complex.ofReal_inv]
      have hNyC : (↑((Nₛ y)⁻¹) : ℂ) * (Real.sqrt (Nₛ y) : ℂ) =
          ((Real.sqrt (Nₛ y) : ℂ))⁻¹ := by exact_mod_cast hNy
      calc
        _ = (c⁻¹ * c) * ((↑((Nₛ y)⁻¹) : ℂ) * (Real.sqrt (Nₛ y) : ℂ)) *
            (Real.sqrt X : ℂ) * φ.val y * q (X * (Nₛ y)⁻¹) := by
          rw [inv_mul_cancel₀ hc, one_mul, hNyC]
          ring
        _ = _ := by ring
    _ = (c⁻¹ * (Real.sqrt X : ℂ)) *
        ∫ t, K t ∂((μ₁) univ) • positiveRealHaar := by
      have hm : Measurable (mₛ : Jₛ → ℝ≥0ˣ) := (continuousSIdeleQuotientNorm F S).continuous.measurable
      have hmap : (∫ y, K (mₛ y) ∂μₛ) = ∫ t, K t ∂((μ₁) univ) • positiveRealHaar := by
        calc
          _ = ∫ t, K t ∂(μₛ).map mₛ := (integral_map hm.aemeasurable hK.aestronglyMeasurable).symm
          _ = _ := by rw [map_sLocalQuotientTamagawaMeasure_norm]
      rw [integral_const_mul, hmap]
    _ = _ := by
      rw [integral_smul_measure, Complex.real_smul]
      change (c⁻¹ * (Real.sqrt X : ℂ)) * (c * ∫ t, K t ∂positiveRealHaar) = _
      rw [← mul_assoc, mul_right_comm c⁻¹, inv_mul_cancel₀ hc, one_mul]
      exact congrArg ((Real.sqrt X : ℂ) * ·)
        (integral_positiveRealHaar_reciprocal (fun d ↦ ψ d * q (X * d)))

private theorem sLocalRadialWeightedIntegral (f : ℝ → ℂ) (hf : Measurable f) :
    (∫ x : Jₛ, (Nₛ x : ℂ) * f (Nₛ x) ∂μₛ) =
      ((μ₁).real univ : ℂ) * ∫ t in Ioi (0 : ℝ), f t := by
  let : BorelSpace ℝ≥0ˣ := borelSpace_units_of_continuousInv₀ ℝ≥0
  let V (t : ℝ≥0ˣ) : ℝ := (t.val : ℝ)
  let K (t : ℝ≥0ˣ) : ℂ := (V t : ℂ) * f (V t)
  have hm : Measurable (mₛ : Jₛ → ℝ≥0ˣ) := (continuousSIdeleQuotientNorm F S).continuous.measurable
  have hV : Measurable V := (NNReal.continuous_coe.comp Units.continuous_val).measurable
  have hK : Measurable K := (Complex.measurable_ofReal.comp hV).mul (hf.comp hV)
  change (∫ x, K (mₛ x) ∂μₛ) = _
  calc
    _ = ∫ t, K t ∂(μₛ).map mₛ := (integral_map hm.aemeasurable hK.aestronglyMeasurable).symm
    _ = ((μ₁).real univ : ℂ) * ∫ t, K t ∂positiveRealHaar := by
      rw [map_sLocalQuotientTamagawaMeasure_norm, integral_smul_measure, Complex.real_smul, Measure.real]
    _ = _ := by
      rw [positiveRealHaar_eq_map_radialExp, radialExp.measurableEmbedding.integral_map]
      exact congrArg (((μ₁).real univ : ℂ) * ·)
        (by simpa only [K, V, radialExp_val, Complex.real_smul] using integral_comp_exp f)

private theorem sLocal_orderZeroMeasure : νₛ = μₛ := by
  have hd : (fun x : Jₛ ↦ ENNReal.ofReal (intervalSobolevDensity 0 0 0 (Real.log (Nₛ x)))) = 1 := by
    funext x
    simp [intervalSobolevDensity]
  change (μₛ).withDensity
    (fun x : Jₛ ↦ ENNReal.ofReal (intervalSobolevDensity 0 0 0 (Real.log (Nₛ x)))) = μₛ
  rw [hd, withDensity_one]

/-- Paper: (10.1.1.5), p. 435. The Hilbert pairing of radial half-density
representatives is their additive pairing times the norm-one Haar mass. -/
theorem sLocal_halfDensity_inner_eq (q r : ℝ → ℂ) (hq : Measurable q) (hr : Measurable r)
    (u v : Hₛ) (hu : (u : Jₛ → ℂ) =ᵐ[μₛ] fun x ↦ (Real.sqrt (Nₛ x) : ℂ) * q (Nₛ x))
    (hv : (v : Jₛ → ℂ) =ᵐ[μₛ] fun x ↦ (Real.sqrt (Nₛ x) : ℂ) * r (Nₛ x)) :
    inner ℂ u v = ((μ₁).real univ : ℂ) * ∫ t in Ioi (0 : ℝ), conj (q t) * r t := by
  rw [L2.inner_def]
  calc
    (∫ x : Jₛ, inner ℂ (u x) (v x) ∂νₛ) = ∫ x : Jₛ, inner ℂ (u x) (v x) ∂μₛ :=
      congrArg (fun σ : Measure Jₛ ↦ ∫ x, inner ℂ (u x) (v x) ∂σ) sLocal_orderZeroMeasure
    _ = ∫ x : Jₛ, (Nₛ x : ℂ) * (conj (q (Nₛ x)) * r (Nₛ x)) ∂μₛ := by
      apply integral_congr_ae
      filter_upwards [hu, hv] with x hx hy
      rw [hx, hy]
      have hsq : (Real.sqrt (Nₛ x) : ℂ) * (Real.sqrt (Nₛ x) : ℂ) = (Nₛ x : ℂ) := by
        exact_mod_cast Real.mul_self_sqrt (quotientNorm_pos x).le
      simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal]
      rw [← hsq]
      ring
    _ = _ := sLocalRadialWeightedIntegral _ ((Complex.continuous_conj.measurable.comp hq).mul hr)

/-- Paper: Theorem 12.4.1.1, pp. 515–517. The sharp lower cutoff of the quotient
test action pairs radial half-density inputs by the additive dilation integral
over the spatial window. -/
theorem sLocal_halfDensity_cutoffTest_inner_eq
    (φ : BruhatCompactSupport Jₛ) (ψ q r : ℝ → ℂ)
    (hψ : Measurable ψ) (hq : Measurable q) (hr : Measurable r)
    (u v : Hₛ) (hu : (u : Jₛ → ℂ) =ᵐ[μₛ] fun x ↦ (Real.sqrt (Nₛ x) : ℂ) * q (Nₛ x))
    (hv : (v : Jₛ → ℂ) =ᵐ[μₛ] fun x ↦ (Real.sqrt (Nₛ x) : ℂ) * r (Nₛ x))
    (hmatch : ∀ y : Jₛ, ψ ((Nₛ y)⁻¹) = ((μ₁).real univ : ℂ) * (Real.sqrt (Nₛ y) : ℂ) * φ.val y)
    (h : ℝ) (hm : Measurable ({x : Jₛ | Nₛ x ≤ h}.indicator (fun _ ↦ (1 : ℝ))))
    (hb : ∀ x : Jₛ, |{y : Jₛ | Nₛ y ≤ h}.indicator (fun _ ↦ (1 : ℝ)) x| ≤ 1) :
    inner ℂ u (lpCutoffMultiplier νₛ _ hm hb (hardySobolevTestAction μₛ mₛ 0 0 0 le_rfl le_rfl φ v)) =
      ((μ₁).real univ : ℂ) *
        ∫ t in Ioc (0 : ℝ) h, conj (q t) * (∫ d in Ioi (0 : ℝ), ψ d * r (t * d)) := by
  let ρ : Jₛ → ℝ := {x : Jₛ | Nₛ x ≤ h}.indicator (fun _ ↦ 1)
  let w : Hₛ := hardySobolevTestAction μₛ mₛ 0 0 0 le_rfl le_rfl φ v
  let A := lpCutoffMultiplier νₛ ρ hm hb w
  let R (t : ℝ) := ∫ d in Ioi (0 : ℝ), ψ d * r (t * d)
  let Rc := (Iic h).indicator R
  have hR : Measurable R := by
    have hprod : Measurable (fun p : ℝ × ℝ ↦ ψ p.2 * r (p.1 * p.2)) :=
      (hψ.comp measurable_snd).mul (hr.comp (measurable_fst.mul measurable_snd))
    exact (hprod.stronglyMeasurable.integral_prod_right'
      (ν := (volume : Measure ℝ).restrict (Ioi (0 : ℝ)))).measurable
  have hRc : Measurable Rc := hR.indicator measurableSet_Iic
  have hw : (w : Jₛ → ℂ) =ᵐ[μₛ] fun x ↦ (Real.sqrt (Nₛ x) : ℂ) * R (Nₛ x) :=
    sLocal_halfDensity_testAction_apply φ ψ r hψ hr v hv hmatch
  have ha₀ : (A : Jₛ → ℂ) =ᵐ[μₛ] fun x ↦ (ρ x : ℂ) * w x :=
    (Measure.absolutelyContinuous_of_le (sLocal_orderZeroMeasure (F := F) (S := S)).symm.le).ae_eq
      (lpCutoffMultiplier_apply νₛ ρ hm hb w)
  have ha : (A : Jₛ → ℂ) =ᵐ[μₛ] fun x ↦ (Real.sqrt (Nₛ x) : ℂ) * Rc (Nₛ x) := by
    filter_upwards [ha₀, hw] with x hx hy
    rw [hx, hy]
    by_cases ht : Nₛ x ≤ h <;> simp [ρ, Rc, ht]
  change inner ℂ u A = _
  rw [sLocal_halfDensity_inner_eq q Rc hq hRc u A hu ha]
  have hχ : (fun t ↦ conj (q t) * Rc t) = (Iic h).indicator (fun t ↦ conj (q t) * R t) := by
    funext t
    by_cases ht : t ∈ Iic h <;> simp [Rc, ht]
  rw [hχ, integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
    inter_comm (Iic h), Ioi_inter_Iic]

end Quotient

end RiemannMasullo.OnePrimePW
