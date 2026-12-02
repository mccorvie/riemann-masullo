module

public import RiemannMasullo.Ch12_TraceGeometric.Sec5_RadialBandTrace

/-! # Radial test profiles with nonzero quotient trace -/

public noncomputable section

open Filter Function IsDedekindDomain MeasureTheory NumberField Set
open scoped ENNReal NNReal NumberField.AdeleRing Topology

namespace RiemannMasullo

set_option quotPrecheck false
attribute [local instance] instIdeleClassMeasurableSpaceSec1 instIdeleClassBorelSpaceSec1
  instIdeleClassT2Sec1 instIdeleClassLocallyCompactSec1 instIdeleClassSecondCountableSec1
  instIdeleClassHaarMeasureSec1 instSpectralQuotientPolynormableSec3 instFiniteCompletionUnitsLocallyCompactSec4b

variable {F : Type*} [Field F] [NumberField F]
local notation "C𝔽" => IdeleClassGroup (𝓞 F) F
local notation "normR(" g ")" => ((↑(ideleClassNorm F g).val : ℝ))
local notation "classVol" => ((normOneIdeleClassTamagawaMeasure F) univ).toReal
local notation "Dsig(" x ")" => radialBandTraceDensity (InfinitePlace.nrRealPlaces F) (InfinitePlace.nrComplexPlaces F) x

private theorem continuous_mul_radialDensity (r₁ r₂ : ℕ) {f : ℝ → ℝ} (hf : Continuous f)
    (hs : tsupport f ⊆ Ioi 0) : Continuous (fun x ↦ f x * radialBandTraceDensity r₁ r₂ x) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x ∈ tsupport f
  · exact hf.continuousAt.mul (((continuousOn_radialBandTraceDensity r₁ r₂).continuousAt
      (isOpen_Ioi.mem_nhds (hs hx))))
  · apply (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq
    exact (notMem_tsupport_iff_eventuallyEq.mp hx).mono fun y hy ↦ by
      change f y * _ = 0
      rw [show f y = 0 from hy, zero_mul]

private theorem classVol_pos : 0 < classVol := by
  let : CompactSpace (ideleClassNorm F).ker := (ideleClassGroup_finiteness F).2.1
  let : (normOneIdeleClassTamagawaMeasure F).IsHaarMeasure :=
    (multiplicativeTamagawaMeasures_existsUnique F).exists.choose_spec.2.2.2.1
  exact measureReal_univ_pos

/-- If a real radial profile is nonnegative, has a positive value, and is
supported on the norm interval (1,5/4), its actual quotient trace is strictly
negative on every wide strip, over every number field. -/
theorem spectralStripTrace_radial_neg_of_smallBand (f : ℝ → ℝ) (hf : Continuous f)
    (hc : HasCompactSupport f) (hband : tsupport f ⊆ Ioo 0 (Real.log (5/4)))
    (hn : ∀ x, 0 ≤ f x) {c : ℝ} (hpos : 0 < f c) (φ : BruhatCompactSupport C𝔽)
    (hφ : ∀ g, φ.val g = (f (Real.log normR(g)) : ℂ)) {α s : ℝ} (hα : 1 / 2 ≤ α) (hs : 1 < s) :
    (spectralStripTestTrace (1 / 2) (one_half_pos.trans_le hα).le (zero_le_one.trans hs.le) φ).re < 0 := by
  have hsub : tsupport (fun x ↦ (f x : ℂ)) ⊆ tsupport f :=
    tsupport_comp_subset Complex.ofReal_zero f
  have h2 : Real.log (5/4) < Real.log 2 := Real.log_lt_log (by norm_num) (by norm_num)
  rw [spectralStripTrace_radial_band (fun x ↦ (f x : ℂ)) (Complex.continuous_ofReal.comp hf)
    (hc.comp_left Complex.ofReal_zero) (hsub.trans fun x hx ↦ ⟨(hband hx).1, (hband hx).2.trans h2⟩) φ hφ hα hs]
  simp_rw [← Complex.ofReal_mul, integral_complex_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]
  apply mul_neg_of_pos_of_neg (classVol_pos (F := F))
  have hr : 0 < InfinitePlace.nrRealPlaces F + InfinitePlace.nrComplexPlaces F := by
    rw [← InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces]
    exact Fintype.card_pos
  have hd (x) (hx : x ∈ tsupport f) : Dsig(x) < 0 := by
    apply radialBandTraceDensity_neg_of_exp_le hr (hband hx).1
    exact (Real.exp_lt_exp.mpr (hband hx).2).le.trans_eq (Real.exp_log (by norm_num))
  let G (x : ℝ) := f x * Dsig(x)
  have hcG : Continuous G := continuous_mul_radialDensity _ _ hf fun x hx ↦ (hband hx).1
  have hG (x) : 0 ≤ -G x := by
    by_cases hx : x ∈ tsupport f
    · exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (hn x) (hd x hx).le)
    · simp [G, image_eq_zero_of_notMem_tsupport hx]
  have hcn : c ∈ tsupport f := subset_tsupport f (show c ∈ Function.support f from hpos.ne')
  have hp := hcG.neg.integral_pos_of_hasCompactSupport_nonneg_ne_zero (μ := volume)
    (show HasCompactSupport (fun x ↦ -G x) from hc.mul_right.neg) hG
    (neg_ne_zero.mpr (mul_ne_zero hpos.ne' (hd c hcn).ne))
  change 0 < ∫ x, -(G x) at hp
  rwa [integral_neg, neg_pos] at hp

/-- One explicit bump on the logarithmic norm axis works over every number
field. Its center is log(5/4)/2 and its outer radius is log(5/4)/4. -/
def firstBandRadialBump : ContDiffBump (Real.log (5/4) / 2 : ℝ) :=
  ⟨Real.log (5/4)/8, Real.log (5/4)/4, by positivity, by
    have := Real.log_pos (show (1:ℝ) < 5/4 by norm_num); linarith⟩

/-- Pulling the same explicit bump back along each idele class norm gives a
radial test with strictly negative trace at every wide strip and Sobolev order > 1. -/
theorem exists_explicit_radialTest_negative_wideStripTrace :
    ∃ φ : BruhatCompactSupport C𝔽,
      (∀ g, φ.val g = (firstBandRadialBump (Real.log normR(g)) : ℂ)) ∧
      (∀ g ∈ tsupport φ.val, normR(g) ∈ Ioo 1 (5/4)) ∧
      ∀ {α s : ℝ} (hα : 1 / 2 ≤ α) (hs : 1 < s),
        (spectralStripTestTrace (1 / 2) (one_half_pos.trans_le hα).le (zero_le_one.trans hs.le) φ).re < 0 := by
  let B := firstBandRadialBump
  let L : ℝ := Real.log (5/4)
  have hL : 0 < L := Real.log_pos (by norm_num)
  have hsup : tsupport B ⊆ Ioo 0 L := by
    intro x hx
    rw [B.tsupport_eq, Metric.mem_closedBall, Real.dist_eq, abs_le] at hx
    change -(L/4) ≤ x - L/2 ∧ x - L/2 ≤ L/4 at hx
    constructor <;> linarith
  obtain ⟨φ, hφ⟩ := exists_normTest (F := F) (fun x ↦ (B x : ℂ))
    (Complex.ofRealCLM.contDiff.comp B.contDiff) (B.hasCompactSupport.comp_left Complex.ofReal_zero)
  refine ⟨φ, hφ, ?_, fun hα hs ↦ spectralStripTrace_radial_neg_of_smallBand _ B.continuous
    B.hasCompactSupport hsup (fun _ ↦ B.nonneg) (c := L/2)
      (by rw [B.one_of_mem_closedBall (Metric.mem_closedBall_self B.rIn_pos.le)]; norm_num) φ hφ hα hs⟩
  have hlog : Continuous (fun g : C𝔽 ↦ Real.log normR(g)) :=
    (NNReal.continuous_coe.comp (Units.continuous_val.comp
      (isProperMap_ideleClassNorm F).continuous)).log fun g ↦ (NNReal.coe_pos.mpr (Units.zero_lt _)).ne'
  intro g hg
  rw [show φ.val = (fun x ↦ (B x : ℂ)) ∘ (fun g : C𝔽 ↦ Real.log normR(g)) from funext hφ] at hg
  have h := hsup (tsupport_comp_subset Complex.ofReal_zero B (tsupport_comp_subset_preimage _ hlog hg))
  have hn : 0 < normR(g) := NNReal.coe_pos.mpr (Units.zero_lt _)
  exact ⟨(Real.log_pos_iff hn.le).mp h.1, (Real.log_lt_log_iff hn (by norm_num)).mp h.2⟩

end RiemannMasullo
