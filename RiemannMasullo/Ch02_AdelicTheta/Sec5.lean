module

public import RiemannMasullo.Ch02_AdelicTheta.Sec2b

/-! # The rational fibre average in the summary of Chapter 2 -/

@[expose] public noncomputable section

open MeasureTheory NumberField
open scoped NNReal NumberField.AdeleRing

namespace RiemannMasullo

local notation "RatTest" => SchwartzBruhat (Multiplicative 𝔸[ℚ])
local notation "RatClass" => IdeleClassGroup (𝓞 ℚ) ℚ
local notation "RatNormOne" => MonoidHom.ker (ideleClassNorm ℚ)

/-- Paper: §2.5, p. 81. The probability average on the norm-`r` fibre is the
trivial-character theta integral at the rational section divided by the norm-one Haar mass. -/
def ratThetaFibreAverage (f : RatTest) (r : ℝ≥0ˣ) : ℂ :=
  homogeneousAdelicTheta 1 f (QuotientGroup.mk (ratIdeleNormSection r)) /
    ((normOneIdeleClassTamagawaMeasure ℚ).real Set.univ : ℂ)

/-- Paper: §2.5, p. 81. Riemann–Roch relates the probability averages of a rational
adelic test and its self-dual Fourier transform on reciprocal norm fibres. -/
theorem ratThetaFibreAverage_riemannRoch (f : RatTest) (r : ℝ≥0ˣ) :
    ratThetaFibreAverage f r =
      ((r.val : ℝ) : ℂ)⁻¹ * ratThetaFibreAverage (adeleSchwartzFourier f) r⁻¹ +
      ((r.val : ℝ) : ℂ)⁻¹ * adeleSchwartzFourier f (Multiplicative.ofAdd (0 : 𝔸[ℚ])) -
      f (Multiplicative.ofAdd (0 : 𝔸[ℚ])) := by
  let σ : ℝ≥0ˣ →* RatClass :=
    (QuotientGroup.mk' (IdeleGroup.principalSubgroup (𝓞 ℚ) ℚ)).comp ratIdeleNormSection
  let μ := normOneIdeleClassTamagawaMeasure ℚ
  let : MeasurableSpace RatClass := borel _
  let : BorelSpace RatClass := ⟨rfl⟩
  let : CompactSpace RatNormOne := (ideleClassGroup_finiteness ℚ).2.1
  let : μ.IsHaarMeasure :=
    (multiplicativeTamagawaMeasures_existsUnique ℚ).exists.choose_spec.2.2.2.1
  let : μ.Regular :=
    (multiplicativeTamagawaMeasures_existsUnique ℚ).exists.choose_spec.2.2.2.2.1
  let m : ℂ := μ.real Set.univ
  have hm : m ≠ 0 := Complex.ofReal_ne_zero.mpr (measureReal_univ_pos (μ := μ)).ne'
  let θ (φ : RatTest) (g : RatClass) (h : RatNormOne) : ℂ := adelicTheta φ (h.val * g)
  have havg (φ : RatTest) (s : ℝ≥0ˣ) :
      ratThetaFibreAverage φ s = (∫ h, θ φ (σ s) h ∂μ) / m := by
    change homogeneousAdelicTheta 1 φ (σ s) / m = _
    simp only [θ, μ, homogeneousAdelicTheta, ContinuousMap.coe_mk, PontryaginDual.one_apply,
      Circle.coe_one, mul_one]
  -- The norm and the polar term are constant on the fibre.
  let a : ℂ := ((r.val : ℝ) : ℂ)⁻¹
  let z := Multiplicative.ofAdd (0 : 𝔸[ℚ])
  let P := a * adeleSchwartzFourier f z - f z
  have hnorm (h : RatNormOne) : ideleClassNorm ℚ (h.val * σ r) = r := by
    rw [map_mul, MonoidHom.mem_ker.mp h.property, one_mul]
    exact ratIdeleNormSection_class_rightInverse r
  have hpoint (h : RatNormOne) :
      θ f (σ r) h = a * θ (adeleSchwartzFourier f) (σ r⁻¹) h⁻¹ + P := by
    simpa only [θ, a, z, P, hnorm h, Subgroup.coe_inv, mul_inv, map_inv, Complex.real_smul,
      Complex.ofReal_inv, add_sub_assoc] using adelicTheta_riemannRoch f (h.val * σ r)
  have hint : Integrable (θ (adeleSchwartzFourier f) (σ r⁻¹)) μ := by
    simpa only [θ, PontryaginDual.one_apply, Circle.coe_one, mul_one]
      using homogeneousAdelicTheta_integrable 1 (adeleSchwartzFourier f) (σ r⁻¹)
  rw [havg, havg, add_sub_assoc]
  change (∫ h, θ f (σ r) h ∂μ) / m =
    a * ((∫ h, θ (adeleSchwartzFourier f) (σ r⁻¹) h ∂μ) / m) + P
  simp_rw [hpoint]
  -- Haar inversion moves the reflected integrand to the reciprocal fibre.
  rw [integral_add (hint.comp_inv.const_mul a) (integrable_const P), integral_const_mul,
    integral_inv_eq_self, integral_const, Complex.real_smul]
  rw [add_div, mul_div_assoc, show (μ.real Set.univ : ℂ) = m from rfl,
    mul_comm m P, mul_div_cancel_right₀ P hm]

end RiemannMasullo
