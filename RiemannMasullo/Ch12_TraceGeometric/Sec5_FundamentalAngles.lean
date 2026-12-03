module

public import RiemannMasullo.AppA_AlgebraicNT.Sec3
public import Mathlib.Topology.Algebra.PontryaginDual
import RiemannMasullo.ForMathlib.MeasureTheory.Group.Arithmetic
import RiemannMasullo.ForMathlib.MeasureTheory.Group.FundamentalDomainCharacter
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
import Mathlib.Topology.Compactness.SigmaCompact

/-! # Angular character integrals for the idelic fundamental domain -/

public noncomputable section

open MeasureTheory Set Function
open scoped Classical Pointwise

namespace RiemannMasullo

section NumberField
open IsDedekindDomain NumberField
open scoped ENNReal NNReal NumberField.AdeleRing

set_option quotPrecheck false
variable {F : Type*} [Field F] [NumberField F]
local notation "I𝔽" => IdeleGroup (𝓞 F) F
local notation "H𝔽" => IdeleGroup.principalSubgroup (𝓞 F) F
local notation "C𝔽" => IdeleClassGroup (𝓞 F) F
local notation "C₁" => (ideleClassNorm F).ker
local notation "N𝔽" => (ideleNorm F).ker
local notation "π𝔽" => QuotientGroup.mk' H𝔽
local notation "ν" => normOneIdeleTamagawaMeasure F
local notation "volume₁" => normOneIdeleClassTamagawaMeasure F
local instance instFundamentalAnglesIdeleMeasurable : MeasurableSpace I𝔽 := borel _
local instance instFundamentalAnglesIdeleBorel : BorelSpace I𝔽 := ⟨rfl⟩
local instance instFundamentalAnglesNormOneBorel : BorelSpace N𝔽 := ⟨by rw [borel_comap]; rfl⟩

private def angleProjection : N𝔽 →* C₁ :=
  ((QuotientGroup.mk' H𝔽).comp (ideleNorm F).ker.subtype).codRestrict C₁ (fun x ↦ x.property)

private theorem angleProjection_surjective : Surjective (angleProjection (F := F)) := by
  rintro ⟨c, hc⟩
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective H𝔽 c
  exact ⟨⟨x, hc⟩, rfl⟩

variable (b : Module.Basis (Fin (Units.rank F)) ℤ (Additive ((𝓞 F)ˣ ⧸ Units.torsion F)))
  (v₀ : InfinitePlace F) (σ : ℂ ≃ₐ[ℝ] ℂ) (r : CommRing.Pic (𝓞 F) → (ideleNorm F).ker)
  (hr₁ : r 1 = 1) (hr : ∀ c, ideleIdealClass F (r c).val = c)
local notation "D₁" => ideleFundamentalDomain F b v₀ σ r

include hr₁ hr in
private theorem normOneFundamentalDomain_classProjection :
    IsFundamentalDomain (angleProjection (F := F)).ker D₁ ν := by
  let q := angleProjection (F := F)
  let d := IdeleGroup.unitEmbedding (𝓞 F) F
  let d₁ := d.codRestrict (ideleNorm F).ker (fun x ↦ (ideleNorm_spec F).2 (mem_range_self x))
  have hk (x : Fˣ) : d₁ x ∈ q.ker := by
    apply Subtype.ext
    apply (QuotientGroup.eq_one_iff _).mpr
    exact ⟨x, rfl⟩
  apply IsFundamentalDomain.mk' (measurableSet_ideleFundamentalDomain F v₀ σ b r).nullMeasurableSet
  intro x
  have hx : x ∈ ⋃ z : Fˣ, d₁ z • D₁ :=
    (ideleFundamentalDomain_cover F b v₀ σ r hr₁ hr).symm ▸ mem_univ _
  obtain ⟨z, y, hy, he⟩ := mem_iUnion.mp hx
  change d₁ z * y = x at he
  subst x
  refine ⟨⟨d₁ z⁻¹, hk _⟩, ?_, ?_⟩
  · change d₁ z⁻¹ * (d₁ z * y) ∈ D₁
    simpa [map_inv] using hy
  · intro h hh
    have hu : π𝔽 h.val.val = 1 := congrArg Subtype.val (show q h.val = 1 from h.property)
    obtain ⟨w, hw⟩ := (QuotientGroup.eq_one_iff _).mp hu
    have he : d₁ w = h.val := Subtype.ext hw
    have hm : d₁ (w*z) * y ∈ D₁ := by
      change h.val * (d₁ z * y) ∈ D₁ at hh
      rwa [map_mul, he, mul_assoc]
    have hwz : w*z = 1 := by
      by_contra hn
      exact Set.disjoint_left.mp (ideleFundamentalDomain_disjoint F b v₀ σ r hr₁ hr _ hn)
        (Set.smul_mem_smul_set (a := d₁ (w*z)) hy) hm
    exact Subtype.ext (he.symm.trans (congrArg d₁ (eq_inv_of_mul_eq_one_left hwz)))

include hr₁ hr in
/-- Paper: Proposition A.2.3.10(1), p. 552. A nontrivial norm-one class character
integrates to zero on the idelic angular fundamental domain. -/
theorem integral_ideleFundamentalDomain_character (ω : PontryaginDual C₁) :
    (∫ g in D₁, (ω ⟨π𝔽 g.val, g.property⟩ : ℂ) ∂ν) =
      if ω = 1 then ((normOneIdeleTamagawaMeasure F).real D₁ : ℂ) else 0 := by
  let : Countable F := Countable.of_moduleFinite (R := ℚ)
  let : Countable Fˣ := Units.val_injective.countable
  let q := angleProjection (F := F)
  have hc : Countable H𝔽 := (IdeleGroup.unitEmbedding (𝓞 F) F).rangeRestrict_surjective.countable
  let i (x : q.ker) : H𝔽 := ⟨x.val.val, (QuotientGroup.eq_one_iff _).mp
    (congrArg Subtype.val (show q x.val = 1 from x.property))⟩
  let : Countable q.ker := (show Injective i from fun x y h ↦ Subtype.ext (Subtype.ext (congrArg (fun z : H𝔽 ↦ z.val) h))).countable
  let : (normOneIdeleTamagawaMeasure F).IsHaarMeasure :=
    (normOneIdeleTamagawaMeasure_existsUnique F).exists.choose_spec.1
  exact integral_character_fundamentalDomain q angleProjection_surjective ν
    (normOneFundamentalDomain_classProjection b v₀ σ r hr₁ hr) ω

include hr₁ hr in
/-- Paper: §A.3.3.1, p. 561. The norm-one idelic measure of the angular
fundamental domain equals the total norm-one idele class measure. -/
theorem normOneIdeleTamagawaMeasure_fundamentalDomain :
    ν D₁ = volume₁ univ := by
  let s := diagonalIdeleNormSection F
  have hs := diagonalIdeleNormSection_continuous F
  have hn := diagonalIdeleNormSection_rightInverse F
  let T := Units.mk0 (2 : ℝ≥0) (by norm_num)
  have hT : 1 ≤ (T.val : ℝ) := by norm_num [T]
  obtain ⟨h₂, hlc, _, _, _, hclosed⟩ := ideleGroup_topology F
  let : LocallyCompactSpace N𝔽 := hclosed.locallyCompactSpace
  let := idele_secondCountable F
  let : (normOneIdeleTamagawaMeasure F).IsHaarMeasure :=
    (normOneIdeleTamagawaMeasure_existsUnique F).exists.choose_spec.1
  let : SecondCountableTopology N𝔽 := TopologicalSpace.Subtype.secondCountableTopology _
  let : SigmaFinite (normOneIdeleTamagawaMeasure F) := by infer_instance
  let : BorelSpace ℝ≥0ˣ := borelSpace_units_of_continuousInv₀ _
  let : SecondCountableTopology ℝ≥0ˣ := Units.isEmbedding_val₀.secondCountableTopology
  let I := {t : ℝ≥0ˣ | (t.val : ℝ) ∈ Icc 1 (T.val : ℝ)}
  have hI : MeasurableSet I := measurableSet_Icc.preimage
    (NNReal.continuous_coe.comp Units.continuous_val).measurable
  obtain ⟨e, he⟩ := ideleNormSection_product F s hs hn
  have hU : MeasurableSet (e '' (I ×ˢ D₁)) := e.toHomeomorph.measurableEmbedding.measurableSet_image.mpr
    (hI.prod (measurableSet_ideleFundamentalDomain F v₀ σ b r))
  have htarget : {g : I𝔽 | ∃ t ∈ I, ∃ x ∈ D₁, g = s t * (x : N𝔽).val} = e '' (I ×ˢ D₁) := by
    ext g
    constructor
    · rintro ⟨t, ht, x, hx, rfl⟩
      exact ⟨(t, x), ⟨ht, hx⟩, he t x⟩
    · rintro ⟨⟨t, x⟩, ⟨ht, hx⟩, rfl⟩
      exact ⟨t, ht, x, hx, he t x⟩
  have hmap : (positiveRealHaar.prod ν).map e = multiplicativeTamagawaMeasure F := by
    simpa only [show (⇑e) = (fun tg : ℝ≥0ˣ × N𝔽 ↦ s tg.1 * tg.2.val) from
      funext (fun ⟨t, g⟩ ↦ he t g)] using multiplicativeTamagawaMeasure_normProduct F s hs hn
  have hstrip := multiplicativeTamagawaMeasure_sectionStrip F s hs hn v₀ σ b r hr₁ hr T hT
  change multiplicativeTamagawaMeasure F {g : I𝔽 | ∃ t ∈ I, ∃ x ∈ D₁, g = s t * (x : N𝔽).val} = _ at hstrip
  rw [htarget, ← hmap, Measure.map_apply (f := (⇑e)) (show Measurable (⇑e) from e.continuous.measurable) hU,
    Set.preimage_image_eq _ e.injective, Measure.prod_prod, positiveRealHaar_interval T hT] at hstrip
  exact (ENNReal.mul_right_inj (ENNReal.ofReal_ne_zero_iff.mpr (Real.log_pos (by norm_num [T])))
    ENNReal.ofReal_ne_top).mp hstrip

attribute [-instance] QuotientGroup.measurableSpace Quotient.instMeasurableSpace
local instance instFundamentalAnglesClassMeasurable : MeasurableSpace C𝔽 := borel _
local instance instFundamentalAnglesClassBorel : BorelSpace C𝔽 := ⟨rfl⟩
local notation "angle(" g ")" => (⟨π𝔽 (g : N𝔽).val, (g : N𝔽).property⟩ : C₁)

private theorem affineCosine_profile_identity (l : ℝ) (z : Circle) :
    (-((1 / 2 - 2 * l ^ 2 * (z : ℂ).re) : ℝ) : ℂ) * (z : ℂ)⁻¹ =
      (l : ℂ) ^ 2 * (1 + (z : ℂ)⁻¹ * (z : ℂ)⁻¹) - (1 / 2 : ℂ) * (z : ℂ)⁻¹ := by
  push_cast
  rw [Complex.re_eq_add_conj, ← Circle.coe_inv_eq_conj, Circle.coe_inv]
  field_simp [Circle.coe_ne_zero z]
  ring

include hr₁ hr in
/-- The angular Fourier moment of the affine cosine profile is determined by
the first two powers of the character and the volume of the norm-one group. -/
theorem integral_fundamentalDomain_affineCosine (ω : PontryaginDual C₁) (l : ℝ) :
    (∫ g in D₁, (-((1 / 2 - 2 * l ^ 2 * (ω angle(g) : ℂ).re) : ℝ) : ℂ) *
      (ω angle(g) : ℂ)⁻¹ ∂ν) =
    ((normOneIdeleClassTamagawaMeasure F).real univ : ℂ) *
      (if ω = 1 then 2 * (l : ℂ) ^ 2 - 1 / 2 else if ω ^ 2 = 1 then 2 * (l : ℂ) ^ 2 else (l : ℂ) ^ 2) := by
  classical
  let : CompactSpace C₁ := (ideleClassGroup_finiteness F).2.1
  let : (normOneIdeleClassTamagawaMeasure F).IsHaarMeasure :=
    (multiplicativeTamagawaMeasures_existsUnique F).exists.choose_spec.2.2.2.1
  let : BorelSpace C₁ := ⟨by rw [borel_comap]; rfl⟩
  have hm := normOneIdeleTamagawaMeasure_fundamentalDomain b v₀ σ r hr₁ hr
  let : IsFiniteMeasure ((normOneIdeleTamagawaMeasure F).restrict D₁) :=
    isFiniteMeasure_restrict.mpr (hm ▸ measure_ne_top _ _)
  let Z (ψ : PontryaginDual C₁) (g : N𝔽) : ℂ := ψ angle(g)
  have hZ (ψ : PontryaginDual C₁) : IntegrableOn (Z ψ) D₁ ν := by
    refine (integrable_const (1 : ℝ)).mono' ?_ (ae_of_all _ fun g ↦ (Circle.norm_coe _).le)
    exact (continuous_induced_dom.comp (ψ.continuous.comp
      ((continuous_quotient_mk'.comp continuous_subtype_val).subtype_mk _))).aestronglyMeasurable
  have h1 (g : N𝔽) : (ω angle(g) : ℂ)⁻¹ = Z (ω⁻¹) g := (Circle.coe_inv _).symm
  have h2 (g : N𝔽) : (ω angle(g) : ℂ)⁻¹ * (ω angle(g) : ℂ)⁻¹ = Z ((ω ^ 2)⁻¹) g := by
    change _ = (↑((ω angle(g) ^ 2)⁻¹ : Circle) : ℂ)
    rw [Circle.coe_inv, Circle.coe_pow, ← inv_pow, pow_two]
  have hid (ψ : PontryaginDual C₁) : (∫ g in D₁, Z ψ g ∂ν) =
      if ψ = 1 then ((normOneIdeleClassTamagawaMeasure F).real univ : ℂ) else 0 := by
    rw [show (normOneIdeleClassTamagawaMeasure F).real univ =
        (normOneIdeleTamagawaMeasure F).real D₁ from congrArg ENNReal.toReal hm.symm]
    exact integral_ideleFundamentalDomain_character b v₀ σ r hr₁ hr ψ
  simp_rw [affineCosine_profile_identity, h2, h1]
  rw [integral_sub (f := fun g ↦ (l : ℂ)^2 * (1 + Z ((ω^2)⁻¹) g))
      (g := fun g ↦ (1 / 2 : ℂ) * Z ω⁻¹ g) ((integrable_const (1 : ℂ) |>.add (hZ ((ω ^ 2)⁻¹))).const_mul _)
      ((hZ ω⁻¹).const_mul _), integral_const_mul, integral_const_mul,
    integral_add (f := fun _ ↦ (1 : ℂ)) (g := Z ((ω^2)⁻¹)) (integrable_const (1 : ℂ)) (hZ ((ω ^ 2)⁻¹)), hid, hid]
  simp only [integral_const, Complex.real_smul, mul_one, measureReal_def, inv_eq_one]
  by_cases h : ω = 1
  · simp [h, hm]
    ring
  · by_cases h' : ω ^ 2 = 1 <;> simp [h, h', hm] <;> ring

end NumberField

end RiemannMasullo
