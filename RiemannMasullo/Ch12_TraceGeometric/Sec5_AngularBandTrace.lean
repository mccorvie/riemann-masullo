module

public import RiemannMasullo.Ch10_TraceSpectral.Sec3_AngularTrace
public import RiemannMasullo.Ch12_TraceGeometric.Sec5_OffPlaceTrace

/-! # A single angular test with constant positive-real-part trace on all wide strips -/

public noncomputable section

open Filter Function IsDedekindDomain MeasureTheory NumberField Set
open scoped ENNReal NNReal NumberField.AdeleRing Topology

namespace RiemannMasullo

set_option quotPrecheck false
attribute [local instance] instIdeleClassMeasurableSpaceSec1 instIdeleClassBorelSpaceSec1
  instIdeleClassT2Sec1 instIdeleClassLocallyCompactSec1 instIdeleClassSecondCountableSec1
  instIdeleClassHaarMeasureSec1 instSpectralQuotientPolynormableSec3 instFiniteCompletionUnitsLocallyCompactSec4b

variable {F : Type*} [Field F] [NumberField F]
local notation "V" => HeightOneSpectrum (𝓞 F)
local notation "C𝔽" => IdeleClassGroup (𝓞 F) F
local notation "μ𝔽" => ideleClassTamagawaMeasure F
local notation "normR(" g ")" => ((↑(ideleClassNorm F g).val : ℝ))
local notation "atFin(" v ")" => IdeleClassGroup.ofAdicCompletion (𝓞 F) F v
local notation "hStrip(" hα ")" => (neg_nonpos.mpr hα |>.trans hα)
local notation "moment(" φ "," r ")" =>
  modulatedFourierMellin (continuousIdeleClassNorm F) univ
    ⟨isProperMap_ideleClassNorm F, ideleClassNorm_ne_one (F := F)⟩ μ𝔽
    (φ : BruhatCompactSupport C𝔽).val (ideleClassNormTwist 1 (r : ℂ))

set_option maxHeartbeats 1000000 in
/-- For every fixed wide strip over any number field there is a homogeneous test with
positive real quotient trace supported in the given open norm band. Every
finite-place restriction vanishes. -/
theorem exists_homogeneousTest_positive_wideStripTrace
    {a b : ℝ} (ha : 1 ≤ a) (hab : a < b) (hb : b ≤ 2)
    {α s : ℝ} (hα : 1 / 2 ≤ α) (hs : 1 < s) :
    let hp := (one_half_pos.trans_le hα).le
    let hs' := zero_le_one.trans hs.le
    ∃ (ψ : BruhatCompactSupport C𝔽) (ω : PontryaginDual (ideleClassNorm F).ker),
      (∀ g ∈ tsupport ψ.val, normR(g) ∈ Ioo a b) ∧
      (∀ (v : V) (t : (v.adicCompletion F)ˣ), ψ.val (atFin(v) t) = 0) ∧
      (∀ (g : C𝔽) (k : (ideleClassNorm F).ker), ψ.val (g * k.val) = (ω k : ℂ)⁻¹ * ψ.val g) ∧
      ∃ T : nuclearEndomorphisms (spectralSobolevQuotient F (1 / 2) (hStrip(hp)) hs'),
        T.val = spectralConvolution (F := F) (1 / 2) (hStrip(hp)) hs' ψ ∧ 0 < (hilbertTrace T).re := by
  intro hp hs'
  obtain ⟨φ, hband, _, hi, hf, hm⟩ := exists_offPlaceTest_positive_mellin (F := F) ha hab hb
  let T := (⟨_, spectralStripConvolution_nuclear_of_summable_clusterTraceNorms (F := F) (1 / 2)
    hp hs' φ⟩ : nuclearEndomorphisms (spectralSobolevQuotient F (1 / 2) (hStrip(hp)) hs'))
  have hfull := spectralStripTrace_eq_localTerms_of_half_le φ hα hs
    (fun _ ↦ 0) (fun _ ↦ 0) (fun w u ↦ (hi w u).symm) (fun v u ↦ (hf v u).symm) T rfl
  have he : hilbertTrace T = moment(φ, (1 / 2 : ℝ)) + moment(φ, (-1 / 2 : ℝ)) := by
    simpa only [map_zero, mul_zero, Finset.sum_const_zero, tsum_zero, add_zero, sub_zero,
      Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_ofNat] using hfull
  have hpT : 0 < (hilbertTrace T).re := by
    rw [he, Complex.add_re]
    exact add_pos (hm _) (hm _)
  have hpφ : 0 < (spectralStripTestTrace (1 / 2) hp hs' φ).re := by
    rwa [spectralStripTestTrace_eq_hilbertTrace (1 / 2) hp hs' φ T rfl]
  obtain ⟨ω, ψ, hglob, hsupport, hpψ⟩ :=
    exists_homogeneousTest_positive_stripTrace (1 / 2) hp hs φ hpφ
  have hψ (g : C𝔽) (hg : g ∈ tsupport ψ.val) : normR(g) ∈ Ioo a b := by
    obtain ⟨y, hy, heq⟩ := hsupport g hg
    change ideleClassNorm F y = ideleClassNorm F g at heq
    simpa only [← heq] using hband y hy
  let Tψ := (⟨_, spectralStripConvolution_nuclear_of_summable_clusterTraceNorms (F := F) (1 / 2)
    hp hs' ψ⟩ : nuclearEndomorphisms (spectralSobolevQuotient F (1 / 2) (hStrip(hp)) hs'))
  refine ⟨ψ, ω, hψ, ?_, ?_, Tψ, rfl, ?_⟩
  · intro v t
    apply traceComparison_finiteRestriction_eq_zero ψ _ v (B := 2) _ _ t
    · intro k
      apply image_eq_zero_of_notMem_tsupport
      intro hk
      have h := (hψ k.val hk).1
      rw [k.property] at h
      exact (not_lt_of_ge ha) h
    · intro g hg
      exact ⟨(hψ g hg).2.trans_le hb,
        (inv_lt_one_of_one_lt₀ (ha.trans_lt (hψ g hg).1)).trans (by norm_num)⟩
    · exact_mod_cast HeightOneSpectrum.one_lt_absNorm v
  · intro g k
    simpa [mul_comm] using hglob k⁻¹ g
  · rwa [← spectralStripTestTrace_eq_hilbertTrace (1 / 2) hp hs' ψ Tψ rfl]


/-- The same homogeneous test has the same positive-real-part trace at every
wide strip and every Sobolev order greater than one. -/
theorem exists_homogeneousTest_positive_allWideStripTraces
    {a b : ℝ} (ha : 1 ≤ a) (hab : a < b) (hb : b ≤ 2) :
    ∃ (ψ : BruhatCompactSupport C𝔽) (ω : PontryaginDual (ideleClassNorm F).ker) (d : ℂ),
      (∀ g ∈ tsupport ψ.val, normR(g) ∈ Ioo a b) ∧
      (∀ (v : V) (t : (v.adicCompletion F)ˣ), ψ.val (atFin(v) t) = 0) ∧
      (∀ (g : C𝔽) (k : (ideleClassNorm F).ker), ψ.val (g * k.val) = (ω k : ℂ)⁻¹ * ψ.val g) ∧
      0 < d.re ∧
      ∀ {α s : ℝ} (hα : 1 / 2 ≤ α) (hs : 1 < s),
        spectralStripTestTrace (1 / 2) (one_half_pos.trans_le hα).le (zero_le_one.trans hs.le) ψ = d := by
  obtain ⟨ψ, ω, hband, hfin, hhom, T, hT, hpos⟩ :=
    exists_homogeneousTest_positive_wideStripTrace (F := F) ha hab hb
      (le_refl (1 / 2 : ℝ)) (by norm_num : (1 : ℝ) < 2)
  let q : IdeleGroup (𝓞 F) F →ₜ* C𝔽 := ⟨QuotientGroup.mk' _, continuous_quotient_mk'⟩
  let τ : ℝ≥0ˣ →ₜ* C𝔽 := q.comp ⟨canonicalIdeleNormSection F, canonicalIdeleNormSection_continuous F⟩
  have hτ : RightInverse τ (ideleClassNorm F) := canonicalIdeleNormSection_rightInverse F
  obtain ⟨A, B, hA, hB, _⟩ := traceFormula_of_half_le τ hτ ψ (le_refl (1 / 2 : ℝ))
  have hfixed := spectralStripTrace_eq_localTerms_of_half_le ψ (le_refl (1 / 2 : ℝ))
    (by norm_num : (1 : ℝ) < 2) A B hA hB T hT
  refine ⟨ψ, ω, hilbertTrace T, hband, hfin, hhom, hpos, ?_⟩
  intro α s hα hs
  let hp := (one_half_pos.trans_le hα).le
  let hs' := zero_le_one.trans hs.le
  let T' := (⟨_, spectralStripConvolution_nuclear_of_summable_clusterTraceNorms (F := F) (1 / 2)
    hp hs' ψ⟩ : nuclearEndomorphisms (spectralSobolevQuotient F (1 / 2) (hStrip(hp)) hs'))
  exact (spectralStripTestTrace_eq_hilbertTrace (1 / 2) hp hs' ψ T' rfl).trans
    ((spectralStripTrace_eq_localTerms_of_half_le ψ hα hs A B hA hB T' rfl).trans hfixed.symm)


end RiemannMasullo
