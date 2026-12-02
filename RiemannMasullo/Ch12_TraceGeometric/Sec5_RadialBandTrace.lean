module

public import RiemannMasullo.Ch12_TraceGeometric.Sec5_RadialArchimedean
public import RiemannMasullo.Ch10_TraceSpectral.Sec3_AngularTrace
public import RiemannMasullo.Ch12_TraceGeometric.Sec5_OffPlaceTrace

/-! # The radial wide-strip trace on the first norm band -/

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

local notation "classVolume" => (((normOneIdeleClassTamagawaMeasure F) univ).toReal : ℂ)
local notation "atInf(" w ")" => IdeleClassGroup.ofCompletion (𝓞 F) F w

/-- The polar moment of a radial test in logarithmic norm coordinates. -/
private theorem radial_polar_moment (f : ℝ → ℂ) (hf : Continuous f) (φ : BruhatCompactSupport C𝔽)
    (hφ : ∀ g, φ.val g = f (Real.log normR(g))) (r : ℝ) :
    moment(φ,r) = classVolume * ∫ x, f x * (Real.exp (r*x) : ℂ) := by
  classical
  rw [normTest_mellin f hf φ hφ]
  simp only [PontryaginDual.one_apply, implies_true, ite_true, Circle.coe_one, mul_one]
  congr 1
  let : BorelSpace ℝ≥0ˣ := borelSpace_units_of_continuousInv₀ _
  let E : ℝ ≃ₜ ℝ≥0ˣ := Real.expOrderIso.toHomeomorph.trans (Nonneg.unitsHomeomorphPos ℝ).symm
  have hE : positiveRealHaar = volume.map E := by
    apply congrArg (fun h : ℝ → ℝ≥0ˣ ↦ volume.map h)
    funext y
    exact Units.ext (NNReal.eq (Real.coe_toNNReal _ (Real.exp_pos y).le))
  rw [hE, E.isClosedEmbedding.measurableEmbedding.integral_map]
  apply integral_congr_ae
  filter_upwards with x
  change f (Real.log (Real.exp x)) * (Real.exp x : ℂ) ^ (r : ℂ) = _
  rw [Real.log_exp, Complex.cpow_def_of_ne_zero (by exact_mod_cast (Real.exp_pos x).ne'),
    ← Complex.ofReal_log (Real.exp_pos x).le, Real.log_exp, Complex.ofReal_exp, Complex.ofReal_mul, mul_comm (x : ℂ) (r : ℂ)]

/-- The real-place (m = 2) or complex-place (m = 1) density in log coordinates. -/
private def radialArchWeight (m : ℕ) (x : ℝ) : ℝ :=
  Real.exp (-(x/2)) / (1 - Real.exp (-((m:ℝ)*x)))

/-- The density of the wide-strip quotient trace divided by the norm-one
class volume, for a radial test on the open norm interval (1,2). -/
def radialBandTraceDensity (r₁ r₂ : ℕ) (x : ℝ) : ℝ :=
  Real.exp (x/2) + Real.exp (-(x/2)) -
    (r₁ * radialArchWeight 2 x + r₂ * radialArchWeight 1 x)

private theorem radial_arch_integrable (f : ℝ → ℂ) (hf : Continuous f) (hc : HasCompactSupport f)
    (h0 : 0 ∉ tsupport f) {m : ℕ} (hm : 0 < m) :
    Integrable (fun x ↦ f x * (radialArchWeight m x : ℂ)) := by
  apply Continuous.integrable_of_hasCompactSupport _ hc.mul_right
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x = 0
  · subst x
    have he : ∀ᶠ y in 𝓝 (0 : ℝ), y ∈ (tsupport f)ᶜ := (isClosed_tsupport f).isOpen_compl.mem_nhds h0
    apply (continuousAt_const (y := (0 : ℂ))).congr_of_eventuallyEq
    exact (he.mono fun y hy ↦ by
      change f y * _ = 0
      rw [image_eq_zero_of_notMem_tsupport hy, zero_mul])
  · have hn : 1 - Real.exp (-((m:ℝ)*x)) ≠ 0 := sub_ne_zero.mpr fun h ↦
      (mul_ne_zero (Nat.cast_ne_zero.mpr hm.ne') hx) (neg_eq_zero.mp (Real.exp_injective (h.symm.trans Real.exp_zero.symm)))
    exact hf.continuousAt.mul (Complex.continuous_ofReal.continuousAt.comp
      ((Real.continuous_exp.comp (continuous_id.div_const 2).neg).continuousAt.div
        (continuous_const.sub (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg)).continuousAt hn))

open Classical in
private theorem radial_arch_integral (w : InfinitePlace F) (u : BruhatCompactSupport w.Completionˣ)
    (f : ℝ → ℂ) (hoff : ∀ x ≤ 0, f x = 0)
    (hu : ∀ y : w.Completionˣ, u.val y = f (Real.log normR(atInf(w) y))) :
    infiniteConnesWeilPrincipalValue w u =
      if w.IsReal then ∫ x, f x * (radialArchWeight 2 x : ℂ)
      else ∫ x, f x * (radialArchWeight 1 x : ℂ) := by
  classical
  have hn (y : w.Completionˣ) : normR(atInf(w) y) = ‖y.val‖ ^ w.mult := by
    rw [ideleClassNorm_ofCompletion]; rfl
  by_cases hw : w.IsReal
  · rw [ite_eq_left hw, realWeil_radial_above_one w hw u f hoff (fun y ↦ by
      rw [hu, hn, hw.mult_eq_one, pow_one])]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi (0 : ℝ))
      (f := fun x ↦ f x * (radialArchWeight 2 x : ℂ)) (fun x hx ↦ by simp [hoff x (not_lt.mp hx)])]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x _
    simp [radialArchWeight, div_eq_mul_inv, mul_comm, mul_left_comm]
  · have hw' := InfinitePlace.not_isReal_iff_isComplex.mp hw
    rw [ite_eq_right hw, complexWeil_radial_above_one w hw' u f hoff (fun y ↦ by
      rw [hu, hn, hw'.mult_eq_two, Real.log_pow]; norm_num)]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi (0 : ℝ))
      (f := fun x ↦ f x * (radialArchWeight 1 x : ℂ)) (fun x hx ↦ by simp [hoff x (not_lt.mp hx)])]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x _
    simp [radialArchWeight, div_eq_mul_inv, mul_comm, mul_left_comm]


/-- Paper: Theorem 12.5.1.1, p. 520 and Theorem B.4.4.7, pp. 623–626.
For a radial test supported strictly between norms one and two, the actual
quotient trace on every wide strip is the integral against an explicit
logarithmic density depending only on the signature and the norm-one volume. -/
theorem spectralStripTrace_radial_band (f : ℝ → ℂ) (hf : Continuous f) (hc : HasCompactSupport f)
    (hband : tsupport f ⊆ Ioo 0 (Real.log 2)) (φ : BruhatCompactSupport C𝔽)
    (hφ : ∀ g, φ.val g = f (Real.log normR(g))) {α s : ℝ} (hα : 1 / 2 ≤ α) (hs : 1 < s) :
    spectralStripTestTrace (1 / 2) (one_half_pos.trans_le hα).le (zero_le_one.trans hs.le) φ =
      classVolume * ∫ x, f x * (radialBandTraceDensity
        (InfinitePlace.nrRealPlaces F) (InfinitePlace.nrComplexPlaces F) x : ℂ) := by
  classical
  have hoff (x : ℝ) (hx : x ≤ 0) : f x = 0 := image_eq_zero_of_notMem_tsupport
    fun h ↦ (not_lt_of_ge hx) (hband h).1
  have hlog : Continuous (fun g : C𝔽 ↦ Real.log normR(g)) :=
    (NNReal.continuous_coe.comp (Units.continuous_val.comp
      (isProperMap_ideleClassNorm F).continuous)).log fun g ↦ (NNReal.coe_pos.mpr (Units.zero_lt _)).ne'
  have hlogs (g : C𝔽) (hg : g ∈ tsupport φ.val) : Real.log normR(g) ∈ Ioo 0 (Real.log 2) := by
    rw [show φ.val = f ∘ (fun g : C𝔽 ↦ Real.log normR(g)) from funext hφ] at hg
    exact hband (tsupport_comp_subset_preimage f hlog hg)
  have hfin (v : V) (x : (v.adicCompletion F)ˣ) : φ.val (atFin(v) x) = 0 := by
    apply traceComparison_finiteRestriction_eq_zero φ _ v (B := 2) _ _ x
    · intro k
      rw [hφ, show ideleClassNorm F k.val = 1 from k.property]
      simpa using hoff 0 le_rfl
    · intro g hg
      obtain ⟨hl, hu⟩ := hlogs g hg
      have hp : 0 < normR(g) := NNReal.coe_pos.mpr (Units.zero_lt _)
      exact ⟨(Real.log_lt_log_iff hp (by norm_num)).mp hu,
        (inv_lt_one_of_one_lt₀ ((Real.log_pos_iff hp.le).mp hl)).trans (by norm_num)⟩
    · exact_mod_cast HeightOneSpectrum.one_lt_absNorm v
  choose A hA using fun w : InfinitePlace F ↦ idelicExplicitFormula_infiniteTestMap (F := F) w
  let T := (⟨_, spectralStripConvolution_nuclear_of_summable_clusterTraceNorms (F := F) (1 / 2)
    (one_half_pos.trans_le hα).le (zero_le_one.trans hs.le) φ⟩ : nuclearEndomorphisms
      (spectralSobolevQuotient F (1 / 2) (hStrip((one_half_pos.trans_le hα).le)) (zero_le_one.trans hs.le)))
  rw [spectralStripTestTrace_eq_hilbertTrace (1 / 2) _ _ φ T rfl,
    spectralStripTrace_eq_localTerms_of_half_le φ hα hs (fun w ↦ A w φ) (fun _ ↦ 0)
      (fun w ↦ hA w φ) (fun v u ↦ (hfin v u).symm) T rfl]
  simp only [map_zero, mul_zero, tsum_zero, add_zero]
  let P (r : ℝ) (x : ℝ) : ℂ := f x * (Real.exp (r*x) : ℂ)
  let W (m : ℕ) (x : ℝ) : ℂ := f x * (radialArchWeight m x : ℂ)
  let r₁ := InfinitePlace.nrRealPlaces F
  let r₂ := InfinitePlace.nrComplexPlaces F
  have hA' (w : InfinitePlace F) : infiniteConnesWeilPrincipalValue w (A w φ) =
      if w.IsReal then ∫ x, W 2 x else ∫ x, W 1 x :=
    radial_arch_integral w (A w φ) f hoff fun y ↦ (hA w φ y).trans (hφ _)
  have hsum : (∑ w, infiniteConnesWeilPrincipalValue w (A w φ)) =
      (r₁ : ℂ) * (∫ x, W 2 x) + (r₂ : ℂ) * (∫ x, W 1 x) := by
    simp_rw [hA']
    rw [Finset.sum_ite]
    simp only [Finset.sum_const, ← Fintype.card_subtype, InfinitePlace.not_isReal_iff_isComplex, nsmul_eq_mul]
    rfl
  have hP (r : ℝ) : Integrable (P r) := (hf.mul (Complex.continuous_ofReal.comp
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)))).integrable_of_hasCompactSupport hc.mul_right
  have hW {m : ℕ} (hm : 0 < m) : Integrable (W m) :=
    radial_arch_integrable f hf hc (fun h ↦ (lt_irrefl _) (hband h).1) hm
  have hM (r : ℝ) := radial_polar_moment f hf φ hφ r
  have hplus := hM (1/2)
  have hminus := hM (-1/2)
  simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_neg, Complex.ofReal_ofNat] at hplus hminus
  rw [hplus, hminus, hsum, ← mul_add, ← mul_sub]
  congr 1
  change ((∫ x, P (1/2) x) + (∫ x, P (-1/2) x)) -
    ((r₁:ℂ) * (∫ x, W 2 x) + (r₂:ℂ) * (∫ x, W 1 x)) = _
  rw [← integral_add (hP _) (hP _), ← integral_const_mul, ← integral_const_mul,
    ← integral_add ((hW (by norm_num : 0 < 2)).const_mul _) ((hW (by norm_num : 0 < 1)).const_mul _)]
  have iP : Integrable (fun x ↦ P (1/2) x + P (-1/2) x) := (hP _).add (hP _)
  have iW : Integrable (fun x ↦ (r₁:ℂ) * W 2 x + (r₂:ℂ) * W 1 x) :=
    ((hW (by norm_num : 0 < 2)).const_mul _).add ((hW (by norm_num : 0 < 1)).const_mul _)
  rw [← integral_sub iP iW]
  apply integral_congr_ae
  filter_upwards with x
  simp only [P, W, radialBandTraceDensity, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul,
    Complex.ofReal_natCast, show 1/2*x=x/2 by ring, show -1/2*x=-(x/2) by ring, r₁, r₂]
  ring


/-- Multiplication by a strictly positive factor on x > 0 turns the radial
density into a monic cubic in the idele norm exp(x). -/
theorem radialBandTraceDensity_mul (r₁ r₂ : ℕ) {x : ℝ} (hx : 0 < x) :
    radialBandTraceDensity r₁ r₂ x * Real.exp (x/2) * ((Real.exp x)^2 - 1) =
      (Real.exp x)^3 + (1 - (r₁:ℝ) - r₂) * (Real.exp x)^2 -
        (1 + r₂) * Real.exp x - 1 := by
  let t := Real.exp x
  let u := Real.exp (x/2)
  have ht : 1 < t := Real.one_lt_exp_iff.mpr hx
  have hu : 0 < u := Real.exp_pos _
  have hu2 : u ^ 2 = t := by
    rw [show u^2 = Real.exp (2*(x/2)) by exact (Real.exp_nat_mul _ _).symm]
    congr 1; ring
  have ht2 : 1 < t^2 := by nlinarith
  have h2 : Real.exp (-(2*x)) = (t^2)⁻¹ := by
    rw [Real.exp_neg, ← Real.exp_nat_mul]; rfl
  change _ = t^3 + (1 - (r₁:ℝ) - r₂) * t^2 - (1 + r₂)*t - 1
  simp only [radialBandTraceDensity, radialArchWeight, Nat.cast_ofNat, Nat.cast_one, one_mul, h2,
    Real.exp_neg]
  change (u + u⁻¹ - ((r₁:ℝ)*(u⁻¹/(1-(t^2)⁻¹)) + (r₂:ℝ)*(u⁻¹/(1-t⁻¹)))) * u * (t^2-1) = _
  have hd₁ : 1-t⁻¹ = (t-1)/t := by field_simp [(zero_lt_one.trans ht).ne']
  have hd₂ : 1-(t^2)⁻¹ = (t^2-1)/t^2 := by field_simp [(by positivity : 0 < t^2).ne']
  rw [hd₁, hd₂]
  field_simp [hu.ne', (sub_pos.mpr ht).ne', (sub_pos.mpr ht2).ne',
    (by linarith : 0 < t).ne']
  rw [← hu2]
  ring

/-- On 1 < exp(x) ≤ 5/4 the radial density is strictly negative for every
nonempty signature, uniformly over all number fields. -/
theorem radialBandTraceDensity_neg_of_exp_le {r₁ r₂ : ℕ} (hr : 0 < r₁+r₂)
    {x : ℝ} (hx : 0 < x) (hmax : Real.exp x ≤ 5/4) : radialBandTraceDensity r₁ r₂ x < 0 := by
  let t := Real.exp x
  have ht : 1 < t := Real.one_lt_exp_iff.mpr hx
  have ht' : t ≤ 5/4 := hmax
  have hs : (1:ℝ) ≤ (r₁:ℝ) + (r₂:ℝ) := by exact_mod_cast hr
  have hside : t^3 ≤ (5/4:ℝ)^3 := pow_le_pow_left₀ (by linarith) ht' 3
  have hr' : 0 ≤ (r₂:ℝ) * t := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have hn : (1-(r₁:ℝ)-r₂)*t^2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
  have hc : t^3 + (1-(r₁:ℝ)-r₂)*t^2 - (1+r₂)*t - 1 < 0 := by linarith
  have hp := radialBandTraceDensity_mul r₁ r₂ hx
  change _ = t^3 + (1-(r₁:ℝ)-r₂)*t^2 - (1+r₂)*t - 1 at hp
  have hneg := hp.trans_lt hc
  change radialBandTraceDensity r₁ r₂ x * _ * (t^2-1) < 0 at hneg
  by_contra! h
  exact hneg.not_ge (mul_nonneg (mul_nonneg h (Real.exp_pos _).le) (by nlinarith))


/-- The trace density varies continuously away from norm one. -/
theorem continuousOn_radialBandTraceDensity (r₁ r₂ : ℕ) :
    ContinuousOn (radialBandTraceDensity r₁ r₂) (Ioi 0) := by
  intro x hx
  have hc (m : ℕ) (hm : 0 < m) : ContinuousAt (radialArchWeight m) x := by
    have hn : 1 - Real.exp (-((m:ℝ)*x)) ≠ 0 := sub_ne_zero.mpr fun h ↦
      (mul_ne_zero (Nat.cast_ne_zero.mpr hm.ne') (ne_of_gt hx))
        (neg_eq_zero.mp (Real.exp_injective (h.symm.trans Real.exp_zero.symm)))
    exact (Real.continuous_exp.comp (continuous_id.div_const 2).neg).continuousAt.div
      (continuous_const.sub (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg)).continuousAt hn
  exact (((Real.continuous_exp.comp (continuous_id.div_const 2)).continuousAt.add
    (Real.continuous_exp.comp (continuous_id.div_const 2).neg).continuousAt).sub
      ((continuousAt_const.mul (hc 2 (by decide))).add (continuousAt_const.mul (hc 1 (by decide))))).continuousWithinAt

end RiemannMasullo
