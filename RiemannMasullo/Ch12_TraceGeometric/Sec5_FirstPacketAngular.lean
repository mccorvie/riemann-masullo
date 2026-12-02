module

public import RiemannMasullo.Ch12_TraceGeometric.Sec5_OrbitalShellProfiles
public import RiemannMasullo.Ch11_ShellStructure.Sec3_IndentationShells
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # The angular response of the first prime packet -/

public noncomputable section

open Filter Function IsDedekindDomain MeasureTheory NumberField Set
open scoped ENNReal NNReal NumberField.AdeleRing Topology

namespace RiemannMasullo

set_option quotPrecheck false

attribute [local instance] instIdeleMeasurableSpaceSec1a instIdeleClassMeasurableSpaceSec1
  instIdeleClassBorelSpaceSec1 instIdeleClassT2Sec1 instIdeleClassLocallyCompactSec1
  instIdeleClassSecondCountableSec1

variable {F : Type*} [Field F] [NumberField F]
local notation "V" => HeightOneSpectrum (𝓞 F)
local notation "I𝔽" => IdeleGroup (𝓞 F) F
local notation "H𝔽" => IdeleGroup.principalSubgroup (𝓞 F) F
local notation "C𝔽" => IdeleClassGroup (𝓞 F) F
local notation "C₁" => (ideleClassNorm F).ker
local notation "N𝔽" => (ideleNorm F).ker
local notation "π𝔽" => QuotientGroup.mk' H𝔽
local notation "prin" => IdeleGroup.unitEmbedding (𝓞 F) F
local notation "ν" => normOneIdeleTamagawaMeasure F
local notation "angle(" g ")" => (⟨π𝔽 (g : I𝔽), (g : N𝔽).property⟩ : C₁)
local notation "W(" b ")" => diagonalIndentationWeight H𝔽 Measure.count b

local instance : BorelSpace I𝔽 := ⟨rfl⟩
local instance : BorelSpace N𝔽 := ⟨by rw [borel_comap]; rfl⟩
local instance : SecondCountableTopology I𝔽 := idele_secondCountable F
local instance : T2Space I𝔽 := (ideleGroup_topology F).1
local instance : Countable F := Countable.of_moduleFinite (R := ℚ)
local instance : Countable Fˣ := Units.val_injective.countable
local instance : Countable H𝔽 := (IdeleGroup.unitEmbedding (𝓞 F) F).rangeRestrict_surjective.countable

private theorem angularCharacter_continuous (ω : PontryaginDual C₁) :
    Continuous (fun g : N𝔽 ↦ (ω angle(g) : ℂ)) :=
  continuous_induced_dom.comp (ω.continuous.comp
    ((continuous_quotient_mk'.comp continuous_subtype_val).subtype_mk _))

/-- Paper: (11.3.2.1), p. 495. If the total mass removed at each sampled angle
is known, the first packet coefficient is its negative Fourier moment on the
angular domain. The discarded mass is an integrable majorant for the principal sum. -/
theorem orbitalShellAngularCoefficient_first_eq_integral (S : Finset V)
    {b : I𝔽 → ℝ} (hb : IsIndentation H𝔽 Measure.count b)
    (E : Set N𝔽) (ω : PontryaginDual C₁)
    (d : N𝔽 → ℝ) (hd : IntegrableOn d E ν)
    (hm : ∀ g : N𝔽, HasSum (fun ξ : Fˣ ↦
      (divisorialStratum F (primaryDivisorialPlaces F S 1))ᶜ.indicator
        (fun z ↦ W(b) (1, z)) (prin ξ * g.val)) (d g)) :
    orbitalShellAngularCoefficient S 0 b E ω =
      ∫ g in E, -(d g : ℂ) * (ω angle(g) : ℂ)⁻¹ ∂ν := by
  classical
  let T := primaryDivisorialPlaces F S 1
  let z (ξ : Fˣ) (g : N𝔽) : I𝔽 := prin ξ * g.val
  let m (ξ : Fˣ) (g : N𝔽) : ℝ := (divisorialStratum F T)ᶜ.indicator
    (fun y ↦ W(b) (1, y)) (z ξ g)
  let χ (g : N𝔽) : ℂ := (ω angle(g) : ℂ)⁻¹
  have hc : Continuous χ := (angularCharacter_continuous ω).inv₀ (fun _ ↦ Circle.coe_ne_zero _)
  have hpos (ξ g) : 0 ≤ m ξ g := indicator_nonneg (fun _ _ ↦
    integral_nonneg fun h ↦ mul_nonneg (hb.2.1 _) (hb.2.1 _)) _
  have hmeas (ξ) : Measurable (m ξ) := by
    have hz : Continuous (z ξ) := continuous_const.mul continuous_subtype_val
    have hw : Measurable (fun y : I𝔽 ↦ W(b) (1, y)) := by
      let k (y : I𝔽) (h : H𝔽) := b ((h : I𝔽)⁻¹ * 1) * b ((h : I𝔽)⁻¹ * y)
      have hk : Continuous (Function.uncurry k) :=
        (hb.1.comp ((continuous_subtype_val.comp continuous_snd).inv.mul continuous_const)).mul
          (hb.1.comp ((continuous_subtype_val.comp continuous_snd).inv.mul continuous_fst))
      exact hk.stronglyMeasurable.integral_prod_right.measurable
    exact (hw.indicator (isClopen_divisorialStratum T).isClosed.measurableSet.compl).comp hz.measurable
  have hterm (ξ g) : divisorialKernelDifference S 0 (fun p ↦ (W(b) p : ℂ))
      (1, prin ξ * (g : N𝔽).val) = -(m ξ g : ℂ) := by
    change (divisorialIndicator T (z ξ g) - divisorialIndicator _ (z ξ g)) * _ = _
    have he : primaryDivisorialPlaces F S 0 = ∅ := by simp [primaryDivisorialPlaces]
    rw [he, divisorialIndicator_eq_indicator]
    by_cases h : z ξ g ∈ divisorialStratum F T
    · simp [divisorialIndicator, m, h]
    · simp [divisorialIndicator, m, h, z]
  rw [orbitalShellAngularCoefficient_def]
  simp_rw [hterm]
  apply HasSum.tsum_eq
  apply hasSum_integral_of_dominated_convergence (μ := (normOneIdeleTamagawaMeasure F).restrict E) m
  · intro ξ
    exact ((hmeas ξ).complex_ofReal.neg.mul hc.measurable).aestronglyMeasurable
  · intro ξ
    exact ae_of_all _ fun g ↦ by simp [Real.norm_eq_abs, abs_of_nonneg (hpos ξ g)]
  · exact ae_of_all _ fun g ↦ (hm g).summable
  · rw [show (fun g ↦ ∑' ξ, m ξ g) = d from funext fun g ↦ (hm g).tsum_eq]
    exact hd
  · exact ae_of_all _ fun g ↦ ((Complex.hasSum_ofReal.mpr (hm g)).neg.mul_right (χ g))

local instance : MeasurableSpace Circle := borel _
local instance : BorelSpace Circle := ⟨rfl⟩

private def discardedProbability (a u : ℝ) := 1 - (a * u + (1 - a) * (1 - u))

private theorem discardedProbability_mem {a u : ℝ} (ha : a ∈ Icc 0 1) (hu : u ∈ Icc 0 1) :
    discardedProbability a u ∈ Icc 0 1 := by
  obtain ⟨ha₀, ha₁⟩ := ha
  obtain ⟨hu₀, hu₁⟩ := hu
  constructor
  · dsimp [discardedProbability]
    nlinarith [mul_nonneg ha₀ (sub_nonneg.mpr hu₁), mul_nonneg (sub_nonneg.mpr ha₁) hu₀]
  · dsimp [discardedProbability]
    nlinarith [mul_nonneg ha₀ hu₀, mul_nonneg (sub_nonneg.mpr ha₁) (sub_nonneg.mpr hu₁)]

private def profileMoment (f : Circle → ℝ) (z : Circle) : ℂ :=
  -(discardedProbability (f 1) (f z) : ℂ) * (z : ℂ)⁻¹

/-- At least one of the constant, real-part or imaginary-part profiles detects
any unit-circle-valued character on a positive finite measure space. -/
private theorem exists_detecting_profile {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] (hμ : μ univ ≠ 0) (χ : X → Circle) (hχ : Measurable χ) :
    ∃ f : Circle → ℝ, Continuous f ∧ (∀ z, f z ∈ Icc 0 1) ∧
      (∫ x, profileMoment f (χ x) ∂μ) ≠ 0 := by
  let c : Circle → ℝ := fun _ ↦ 1 / 2
  let r : Circle → ℝ := fun z ↦ (3 + (z : ℂ).re) / 4
  let i : Circle → ℝ := fun z ↦ (3 + (z : ℂ).im) / 4
  have hc : Continuous c := continuous_const
  have hr : Continuous r := by unfold r; fun_prop
  have hi : Continuous i := by unfold i; fun_prop
  have hc' (z) : c z ∈ Icc 0 1 := by constructor <;> norm_num [c]
  have hr' (z : Circle) : r z ∈ Icc 0 1 := by
    have hh := abs_le.mp ((Complex.abs_re_le_norm (z : ℂ)).trans_eq (Circle.norm_coe z))
    constructor <;> dsimp only [r] <;> linarith
  have hi' (z : Circle) : i z ∈ Icc 0 1 := by
    have hh := abs_le.mp ((Complex.abs_im_le_norm (z : ℂ)).trans_eq (Circle.norm_coe z))
    constructor <;> dsimp only [i] <;> linarith
  have hint {f : Circle → ℝ} (hf : Continuous f) (hI : ∀ z, f z ∈ Icc 0 1) :
      Integrable (fun x ↦ profileMoment f (χ x)) μ := by
    apply (integrable_const (1 : ℝ)).mono'
    · have hcont : Continuous (profileMoment f) := by
        unfold profileMoment discardedProbability
        exact (by fun_prop : Continuous (fun z : Circle ↦
          -((1 - (f 1 * f z + (1 - f 1) * (1 - f z)) : ℝ) : ℂ))).mul
          (continuous_induced_dom.inv₀ (fun z : Circle ↦ Circle.coe_ne_zero z))
      exact (hcont.measurable.comp hχ).aestronglyMeasurable
    · exact ae_of_all _ fun x ↦ by
        have h := discardedProbability_mem (hI 1) (hI (χ x))
        simpa [profileMoment, norm_mul, Real.norm_eq_abs, abs_of_nonneg h.1] using h.2
  by_contra! h
  have hc₀ := h c hc hc'
  have hr₀ := h r hr hr'
  have hi₀ := h i hi hi'
  let A : ℂ := -2 - 6 * Complex.I
  let B : ℂ := 4
  let D : ℂ := 8 * Complex.I
  have hid (z : Circle) :
      A * profileMoment c z + B * profileMoment r z + D * profileMoment i z = 1 := by
    have he := Complex.re_add_im (z : ℂ)
    unfold profileMoment discardedProbability
    dsimp [c, r, i, A, B, D]
    push_cast
    field_simp [Circle.coe_ne_zero z]
    linear_combination 64 * he
  have hmass : (∫ _ : X, (1 : ℂ) ∂μ) = 0 := by
    calc
      _ = ∫ x, A * profileMoment c (χ x) + B * profileMoment r (χ x) +
          D * profileMoment i (χ x) ∂μ := integral_congr_ae (.of_forall fun x ↦ (hid (χ x)).symm)
      _ = 0 := by
        rw [integral_add (f := fun x ↦ A * profileMoment c (χ x) + B * profileMoment r (χ x)) (((hint hc hc').const_mul A).add ((hint hr hr').const_mul B))
          ((hint hi hi').const_mul D), integral_add ((hint hc hc').const_mul A)
          ((hint hr hr').const_mul B)]
        simp [integral_const_mul, hc₀, hr₀, hi₀]
  simp [measureReal_def, ENNReal.toReal_ne_zero.mpr ⟨hμ, measure_ne_top _ _⟩] at hmass

/-- The first packet of a two-sheet lift realizes any continuous probability profile
of the angular character. The same lift realizes the moment on every finite-measure domain. -/
theorem exists_indentation_firstPacket_profile (S : Finset V)
    (hS : ∀ v ∈ S, ∀ w : V, w.under (𝓞 ℚ) = v.under (𝓞 ℚ) → w ∈ S)
    {b : I𝔽 → ℝ} (hb : IsIndentation H𝔽 Measure.count b)
    (hsupp : Function.support b ⊆ sLocalDivisorialStratum F S)
    (hinv : ∀ t y, b (y * canonicalIdeleNormSection F t) = b y)
    (ω : PontryaginDual C₁) (u : Circle → ℝ) (hu : Continuous u) (hI : ∀ z, u z ∈ Icc 0 1) :
    ∃ b' : I𝔽 → ℝ, IsIndentation H𝔽 Measure.count b' ∧
      (∀ t y, b' (y * canonicalIdeleNormSection F t) = b' y) ∧
      ∀ E : Set N𝔽, ν E ≠ ∞ → orbitalShellAngularCoefficient S 0 b' E ω =
        ∫ g in E, (-((1 - (u 1 * u (ω angle(g)) + (1 - u 1) * (1 - u (ω angle(g))))) : ℝ) : ℂ)
          * (ω angle(g) : ℂ)⁻¹ ∂ν := by
  let σ : ℝ≥0ˣ →* C𝔽 := (QuotientGroup.mk' H𝔽).comp (canonicalIdeleNormSection F)
  let n := ideleClassNorm F
  have hs : RightInverse σ n := canonicalIdeleNormSection_rightInverse F
  have hσ : Continuous σ := continuous_quotient_mk'.comp (canonicalIdeleNormSection_continuous F)
  let ρ (c : C𝔽) : C₁ := ⟨c / σ (n c), by
    change n (c / σ (n c)) = 1
    rw [map_div, hs, div_self']⟩
  have hρ : Continuous ρ := (continuous_id.div' (hσ.comp (continuousIdeleClassNorm F).continuous)).subtype_mk _
  have hρt (c t) : ρ (c * σ t) = ρ c := by
    apply Subtype.ext
    change c * σ t / σ (n (c * σ t)) = c / σ (n c)
    rw [map_mul n, hs, map_mul, mul_div_mul_right_eq_div]
  have hρk (c : C₁) : ρ c.val = c := by
    apply Subtype.ext
    change c.val / σ (n c.val) = c.val
    rw [show n c.val = 1 from c.property, map_one, div_one]
  let χ (g : N𝔽) := ω angle(g)
  have hc : Continuous χ := ω.continuous.comp
    ((continuous_quotient_mk'.comp continuous_subtype_val).subtype_mk _)
  let f (c : C𝔽) := u (ω (ρ c))
  have hf : Continuous f := hu.comp (ω.continuous.comp hρ)
  have hf₁ : f 1 = u 1 := by
    change u (ω (ρ ((1 : C₁) : C𝔽))) = u 1
    rw [hρk, map_one]
  have hfg (g : N𝔽) : f (π𝔽 g.val) = u (χ g) := congrArg (fun z ↦ u (ω z)) (hρk angle(g))
  obtain ⟨b', hb', ht, hm⟩ := exists_indentation_firstPacket_discardedMass S hS hb hsupp f hf
    (fun c ↦ (hI _).1) (fun c ↦ (hI _).2)
  refine ⟨b', hb', fun t ↦ ht t (hinv t) (fun c ↦ congrArg (fun z ↦ u (ω z)) (hρt c t)), ?_⟩
  intro E hE₁
  let : IsFiniteMeasure ((normOneIdeleTamagawaMeasure F).restrict E) := isFiniteMeasure_restrict.mpr hE₁
  let d (g : N𝔽) := discardedProbability (u 1) (u (χ g))
  have hd : IntegrableOn d E ν := by
    apply (integrable_const (1 : ℝ)).mono'
    · have hcont : Continuous d := by unfold d discardedProbability; fun_prop
      exact hcont.aestronglyMeasurable
    · exact ae_of_all _ fun g ↦ by
        have h := discardedProbability_mem (hI 1) (hI (χ g))
        simpa [d, Real.norm_eq_abs, abs_of_nonneg h.1] using h.2
  exact orbitalShellAngularCoefficient_first_eq_integral S hb' E ω d hd (fun g ↦ by
    simpa only [d, discardedProbability, hf₁, hfg] using hm g.val)

/-- Paper: (11.3.2.1), p. 495, with (12.2.2.2), p. 508. On every positive
finite angular domain, at each prescribed angular character, a normalized
norm-dilation invariant two-sheet lift has nonzero first shell coefficient.
Reconstruction: the base is fixed before choosing the two-sheet lift. -/
theorem exists_indentation_firstPacket_angularCoefficient_ne_zero (S : Finset V)
    (hS : ∀ v ∈ S, ∀ w : V, w.under (𝓞 ℚ) = v.under (𝓞 ℚ) → w ∈ S)
    {b : I𝔽 → ℝ} (hb : IsIndentation H𝔽 Measure.count b)
    (hsupp : Function.support b ⊆ sLocalDivisorialStratum F S)
    (hinv : ∀ t y, b (y * canonicalIdeleNormSection F t) = b y)
    (E : Set N𝔽) (hE₀ : ν E ≠ 0) (hE₁ : ν E ≠ ∞) (ω : PontryaginDual C₁) :
    ∃ b' : I𝔽 → ℝ, IsIndentation H𝔽 Measure.count b' ∧
      (∀ t y, b' (y * canonicalIdeleNormSection F t) = b' y) ∧
      orbitalShellAngularCoefficient S 0 b' E ω ≠ 0 := by
  let : IsFiniteMeasure ((normOneIdeleTamagawaMeasure F).restrict E) := isFiniteMeasure_restrict.mpr hE₁
  let χ (g : N𝔽) := ω angle(g)
  have hc : Continuous χ := ω.continuous.comp
    ((continuous_quotient_mk'.comp continuous_subtype_val).subtype_mk _)
  obtain ⟨u, hu, hI, hne⟩ := exists_detecting_profile ((normOneIdeleTamagawaMeasure F).restrict E) (by simpa using hE₀) χ hc.measurable
  obtain ⟨b', hb', ht, h⟩ := exists_indentation_firstPacket_profile S hS hb hsupp hinv ω u hu hI
  refine ⟨b', hb', ht, ?_⟩
  rw [h E hE₁]
  exact hne

end RiemannMasullo
