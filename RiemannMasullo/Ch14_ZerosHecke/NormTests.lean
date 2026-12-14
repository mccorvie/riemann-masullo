module

public import RiemannMasullo.AppB_AnalyticNT.Sec4b
import RiemannMasullo.Ch07_PeriodicSchauderBases.Sec5
import RiemannMasullo.Ch10_HardySobolev.Sec3
import RiemannMasullo.ForMathlib.Analysis.Fourier.CompactGroup

/-!
# Test functions of the idelic norm

This file cites the edition of 7 December 2026, §14.1, pp. 611–612. The proof of
Theorem 14.1.0.1 uses translates of a smooth, compactly supported function of the
logarithmic norm. Multiplication by a unitary character selects one component
in the Mellin transform, and translation gives an exponential factor.
-/

public noncomputable section

open Function MeasureTheory NumberField Set
open scoped NNReal ContDiff

namespace RiemannMasullo

set_option quotPrecheck false

attribute [local instance] instIdeleClassT2Sec4b instIdeleClassLocallyCompactSec4b
  instIdeleClassMeasurableSec4b

variable {F : Type*} [Field F] [NumberField F]

local notation "C𝔽" => IdeleClassGroup (𝓞 F) F
local notation "C₁" => (ideleClassNorm F).ker
local notation "μ𝔽" => ideleClassTamagawaMeasure F
local notation "m𝔽" =>
  (continuousIdeleClassNorm F : C𝔽 →ₜ* ℝ≥0ˣ)
local notation "hm𝔽" => (⟨isProperMap_ideleClassNorm F, ideleClassNorm_ne_one (F := F)⟩ :
  IsModulation m𝔽)
local notation "classVolume" => (((normOneIdeleClassTamagawaMeasure F) univ).toReal : ℂ)

/-- A smooth compactly supported function of the logarithm of the norm is a test function. -/
theorem exists_normTest (g : ℝ → ℂ) (hg : ContDiff ℝ (∞) g) (hgc : HasCompactSupport g) :
    ∃ φ : BruhatCompactSupport C𝔽,
      ∀ x, φ.val x = g (Real.log ((ideleClassNorm F x : ℝ≥0) : ℝ)) := by
  let L (x : C𝔽) := Real.log ((ideleClassNorm F x).val : ℝ)
  have hs : IsBruhatSmooth (fun x ↦ g (L x)) := isBruhatSmooth_logProfile m𝔽 hg
  have hp : IsProperMap L := by
    let e := (Nonneg.unitsHomeomorphPos ℝ).trans Real.expOrderIso.symm.toHomeomorph
    have he : e ∘ ideleClassNorm F = L := funext fun x ↦
      (Real.log_of_pos (NNReal.coe_pos.mpr (Units.zero_lt (ideleClassNorm F x)))).symm
    exact he ▸ e.isProperMap.comp (isProperMap_ideleClassNorm F)
  have hcs : HasCompactSupport (g ∘ L) :=
    HasCompactSupport.intro (hp.isCompact_preimage hgc) fun x hx ↦
      image_eq_zero_of_notMem_tsupport (f := g) (x := L x) hx
  exact ⟨(⟨_, (mem_bruhatSmoothSubmodule_iff _).mpr hs, hcs⟩ :
    bruhatCompactSupportSubmodule C𝔽), fun _ ↦ rfl⟩

/-- A unitary character times a smooth compactly supported function of the logarithm of
the norm is a test function. -/
theorem exists_characterNormTest (ψ : PontryaginDual C𝔽) (g : ℝ → ℂ) (hg : ContDiff ℝ (∞) g)
    (hgc : HasCompactSupport g) :
    ∃ φ : BruhatCompactSupport C𝔽,
      ∀ x, φ.val x = (ψ x : ℂ) * g (Real.log ((ideleClassNorm F x : ℝ≥0) : ℝ)) := by
  obtain ⟨φ₀, hφ₀⟩ := exists_normTest (F := F) g hg hgc
  let f (x : C𝔽) := (ψ x : ℂ) * φ₀.val x
  have hs : IsBruhatSmooth f := fun p ↦ isBruhatContDiff_mul
    ((mem_bruhatSmoothSubmodule_iff _).mp (pontryaginDual_mem_bruhatSmooth ψ) p)
    ((mem_bruhatSmoothSubmodule_iff _).mp φ₀.property.1 p)
  exact ⟨(⟨f, (mem_bruhatSmoothSubmodule_iff _).mpr hs, φ₀.property.2.mul_left⟩ :
    bruhatCompactSupportSubmodule C𝔽), fun x ↦ congrArg ((ψ x : ℂ) * ·) (hφ₀ x)⟩

local notation "σ𝔽" => fun t : ℝ≥0ˣ ↦
  (QuotientGroup.mk (canonicalIdeleNormSection F t) : C𝔽)

open Classical in
/-- Fourier–Mellin transform of a test function of the norm: it vanishes unless the
unitary character is trivial on the norm-one classes, and is then the volume of those
classes times a one-variable Mellin transform for `dt/t`. -/
theorem normTest_mellin (g : ℝ → ℂ) (hg : Continuous g) (φ : BruhatCompactSupport C𝔽)
    (hφ : ∀ x, φ.val x = g (Real.log ((ideleClassNorm F x : ℝ≥0) : ℝ)))
    (χ : PontryaginDual C𝔽) (s : ℂ) :
    modulatedFourierMellin_prev m𝔽 univ hm𝔽 μ𝔽 φ.val (ideleClassNormTwist χ s) =
      (if ∀ u : C₁, χ u.val = 1 then classVolume else 0) *
        ∫ t, g (Real.log ((t : ℝ≥0) : ℝ)) * (χ (σ𝔽 t) : ℂ) * (((t : ℝ≥0) : ℝ) : ℂ) ^ s
          ∂positiveRealHaar := by
  let : BorelSpace ℝ≥0ˣ := borelSpace_units_of_continuousInv₀ _
  let : SecondCountableTopology ℝ≥0ˣ := Units.isEmbedding_val₀.secondCountableTopology
  let : BorelSpace C𝔽 := ⟨rfl⟩
  let : SFinite positiveRealHaar := by unfold positiveRealHaar; infer_instance
  let : CompactSpace C₁ := (ideleClassGroup_finiteness F).2.1
  let : (normOneIdeleClassTamagawaMeasure F).IsHaarMeasure :=
    (multiplicativeTamagawaMeasures_existsUnique F).exists.choose_spec.2.2.2.1
  have hσ : Continuous σ𝔽 := continuous_quotient_mk'.comp (canonicalIdeleNormSection_continuous F)
  have hr : RightInverse σ𝔽 (ideleClassNorm F) := canonicalIdeleNormSection_rightInverse F
  have hM : modulatedFourierMellin_prev m𝔽 univ hm𝔽 μ𝔽 φ.val (ideleClassNormTwist χ s) =
      ∫ x, φ.val x * ideleClassNormTwist χ s x ∂μ𝔽 := by
    simp only [modulatedFourierMellin_prev, relativeVerticalStrip, preimage_univ, indicator_univ]
  have hφc : Continuous φ.val := by
    rw [show φ.val = _ from funext hφ]
    exact hg.comp ((NNReal.continuous_coe.comp (Units.continuous_val.comp
      (isProperMap_ideleClassNorm F).continuous)).log fun x ↦
        (NNReal.coe_pos.mpr (Units.zero_lt (ideleClassNorm F x))).ne')
  have hj : Continuous (fun p : ℝ≥0ˣ × C₁ ↦ σ𝔽 p.1 * p.2.val) :=
    (hσ.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)
  have hcont : Continuous (fun x ↦ φ.val x * ideleClassNormTwist χ s x) :=
    hφc.mul (map_continuous (ideleClassNormTwist χ s))
  rw [hM, ← classTamagawa_normProduct σ𝔽 hσ hr, integral_map hj.measurable.aemeasurable
    hcont.aestronglyMeasurable]
  let ψ₁ : PontryaginDual C₁ := χ.comp ⟨(ideleClassNorm F).ker.subtype, continuous_subtype_val⟩
  have hpt (p : ℝ≥0ˣ × C₁) : φ.val (σ𝔽 p.1 * p.2.val) * ideleClassNormTwist χ s (σ𝔽 p.1 * p.2.val) =
      g (Real.log ((p.1 : ℝ≥0) : ℝ)) * (χ (σ𝔽 p.1) : ℂ) * (((p.1 : ℝ≥0) : ℝ) : ℂ) ^ s *
        (ψ₁ p.2 : ℂ) := by
    have hn : ideleClassNorm F (σ𝔽 p.1 * p.2.val) = p.1 := by
      rw [map_mul, hr p.1, MonoidHom.mem_ker.mp p.2.property, mul_one]
    change φ.val _ * ((χ (σ𝔽 p.1 * p.2.val) : ℂ) *
      (((ideleClassNorm F (σ𝔽 p.1 * p.2.val) : ℝ≥0) : ℝ) : ℂ) ^ s) = _
    rw [hφ, hn, map_mul, Circle.coe_mul]
    rw [show (ψ₁ p.2 : ℂ) = (χ p.2.val : ℂ) from rfl]
    ac_rfl
  simp_rw [hpt]
  refine (integral_prod_mul (μ := positiveRealHaar) (ν := normOneIdeleClassTamagawaMeasure F)
    (fun t : ℝ≥0ˣ ↦ g (Real.log ((t : ℝ≥0) : ℝ)) * (χ (σ𝔽 t) : ℂ) * (((t : ℝ≥0) : ℝ) : ℂ) ^ s)
    (fun u ↦ (ψ₁ u : ℂ))).trans ?_
  have horth := integral_character_pair (normOneIdeleClassTamagawaMeasure F) 1 ψ₁
  have hiff : ψ₁ = 1 ↔ ∀ u : C₁, χ u.val = 1 :=
    ⟨fun h u ↦ (DFunLike.congr_fun h u).trans (PontryaginDual.one_apply u),
      fun h ↦ ContinuousMonoidHom.ext fun u ↦ (h u).trans (PontryaginDual.one_apply u).symm⟩
  rw [mul_comm]
  congr 1
  simpa only [PontryaginDual.one_apply, Circle.coe_one, star_one, one_mul,
    eq_comm (a := 1) (b := ψ₁), hiff, measureReal_def] using horth

/-- The exponential map from the reals to the positive real units. -/
private noncomputable def grhExp (x : ℝ) : ℝ≥0ˣ :=
  Units.mk0 (Real.exp x).toNNReal (Real.toNNReal_pos.mpr (Real.exp_pos x)).ne'

private theorem grhExp_val (x : ℝ) : (((grhExp x : ℝ≥0ˣ) : ℝ≥0) : ℝ) = Real.exp x :=
  Real.coe_toNNReal _ (Real.exp_pos x).le

private theorem integral_positiveRealHaar_eq {f : ℝ≥0ˣ → ℂ} (hf : Continuous f) :
    ∫ t, f t ∂positiveRealHaar = ∫ x : ℝ, f (grhExp x) := by
  let : BorelSpace ℝ≥0ˣ := borelSpace_units_of_continuousInv₀ _
  have he : Measurable grhExp :=
    measurable_comap_iff.mpr (continuous_real_toNNReal.comp Real.continuous_exp).measurable
  exact integral_map he.aemeasurable hf.aestronglyMeasurable

private theorem grh_cpow_exp (x : ℝ) (w : ℂ) :
    ((Real.exp x : ℝ) : ℂ) ^ w = Complex.exp (w * x) := by
  rw [Complex.ofReal_exp, Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _),
    Complex.log_exp (by simp [Real.pi_pos]) (by simp [Real.pi_pos.le]), mul_comm]

/-- The shifted radial integral against `t ^ w`, in logarithmic coordinates. -/
theorem grh_shift_integral (H : ℝ → ℂ) (hH : Continuous H) (c : ℝ≥0ˣ → ℂ)
    (hc : ∀ t, c t = 1) (y : ℝ) (w : ℂ) :
    ∫ t, H (Real.log ((t : ℝ≥0) : ℝ) - y) * c t * (((t : ℝ≥0) : ℝ) : ℂ) ^ w
        ∂positiveRealHaar =
      Complex.exp (w * y) * ∫ x : ℝ, H x * Complex.exp (w * x) := by
  have h1 : (fun t : ℝ≥0ˣ ↦ H (Real.log ((t : ℝ≥0) : ℝ) - y) * c t *
      (((t : ℝ≥0) : ℝ) : ℂ) ^ w) =
      fun t : ℝ≥0ˣ ↦ H (Real.log ((t : ℝ≥0) : ℝ) - y) * (((t : ℝ≥0) : ℝ) : ℂ) ^ w := by
    funext t; rw [hc t, mul_one]
  have hpos : Continuous (fun t : ℝ≥0ˣ ↦ ((t : ℝ≥0) : ℝ)) :=
    NNReal.continuous_coe.comp Units.continuous_val
  have hcont : Continuous (fun t : ℝ≥0ˣ ↦ H (Real.log ((t : ℝ≥0) : ℝ) - y) *
      (((t : ℝ≥0) : ℝ) : ℂ) ^ w) := by
    refine (hH.comp ((hpos.log fun t ↦ (NNReal.coe_pos.mpr (Units.zero_lt t)).ne').sub continuous_const)).mul
      ((Complex.continuous_ofReal.comp hpos).cpow continuous_const fun t ↦
        Complex.ofReal_mem_slitPlane.mpr (NNReal.coe_pos.mpr (Units.zero_lt t)))
  rw [h1, integral_positiveRealHaar_eq hcont]
  simp only [grhExp_val, Real.log_exp, grh_cpow_exp]
  calc ∫ x : ℝ, H (x - y) * Complex.exp (w * x)
      = ∫ x : ℝ, H (x - y) * Complex.exp (w * (((x - y : ℝ) : ℂ) + y)) := by
        congr 1; funext x; push_cast; ring_nf
    _ = ∫ x : ℝ, H x * Complex.exp (w * (x + y)) :=
        integral_sub_right_eq_self (μ := volume) (fun x : ℝ ↦ H x * Complex.exp (w * (x + y))) y
    _ = _ := by
        rw [← integral_const_mul]; congr 1; funext x; rw [mul_add, Complex.exp_add]; ring

end RiemannMasullo
