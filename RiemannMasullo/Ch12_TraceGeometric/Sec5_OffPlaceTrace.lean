module

public import RiemannMasullo.Ch12_TraceGeometric.Sec5_SharpOrbitalDiagonal
import RiemannMasullo.Ch10_TraceSpectral.Sec4b_ProjectedKernels
import RiemannMasullo.ForMathlib.Analysis.Normed.Field.ProperSpace
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace

/-! # Wide-strip traces of tests invisible at every individual place

A sign at one finite place and the unit at another prevent an idele from agreeing
with an archimedean idele up to a principal factor. In the norm band between one
and two no finite place contributes either. A positive test in the resulting open
set has both polar Mellin moments strictly positive.
-/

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
local notation "normR(" g ")" => (((ideleClassNorm F g).val : ℝ))
local notation "atInf(" w ")" => IdeleClassGroup.ofCompletion (𝓞 F) F w
local notation "atFin(" v ")" => IdeleClassGroup.ofAdicCompletion (𝓞 F) F v

private theorem archRange_closed (w : InfinitePlace F) : IsClosed (range (atInf(w))) := by
  have hi := InfinitePlace.Completion.isometry_extensionEmbedding w
  let : ProperSpace w.Completion :=
    LipschitzWith.properSpace hi.isClosedEmbedding.isProperMap hi.lipschitzWith
  apply IsProperMap.isClosed_range
  apply isProperMap_of_comp_of_t2 (continuous_ideleClass_ofCompletion F w)
    (isProperMap_ideleClassNorm F).continuous
  have he : ideleClassNorm F ∘ atInf(w) =
      ⇑((Units.map nnNormHom.toMonoidHom) ^ w.mult : w.Completionˣ →* ℝ≥0ˣ) := by
    funext x
    simpa only [Function.comp_apply, MonoidHom.pow_apply] using ideleClassNorm_ofCompletion F w x
  rw [he]
  exact isProperMap_units_nnNorm_pow w.mult w.mult_ne_zero
/-- A sign at just one finite place is visible modulo principal ideles, even after
multiplication by any archimedean idele. -/
private theorem sign_ne_arch (v w : V) (hne : w ≠ v) (z : InfinitePlace F) (x : z.Completionˣ)
    (y : InfinitePlace F) (u : y.Completionˣ) :
    atInf(z) x * atFin(v) (-1) ≠ atInf(y) u := by
  classical
  let a := IdeleGroup.ofCompletion (𝓞 F) F z x
  let b := IdeleGroup.ofAdicCompletion (𝓞 F) F v (-1)
  let c := IdeleGroup.ofCompletion (𝓞 F) F y u
  intro h
  change QuotientGroup.mk (a * b) = (QuotientGroup.mk c : C𝔽) at h
  obtain ⟨q, hq⟩ := QuotientGroup.eq_iff_div_mem.mp h
  have hmul : IdeleGroup.unitEmbedding (𝓞 F) F q * c = a * b := eq_div_iff_mul_eq'.mp hq
  have hc (p : V) := congrArg (fun g : IdeleGroup (𝓞 F) F ↦ g.val.2 p) hmul
  have hw := hc w
  have hv := hc v
  change algebraMap F (w.adicCompletion F) q.val * 1 = 1 * _ at hw
  change algebraMap F (v.adicCompletion F) q.val * 1 = 1 * _ at hv
  simp only [one_mul, mul_one] at hw hv
  change _ = RestrictedProduct.mulSingle (fun t : V ↦ t.adicCompletionIntegers F) v (-1) w at hw
  change _ = RestrictedProduct.mulSingle (fun t : V ↦ t.adicCompletionIntegers F) v (-1) v at hv
  rw [RestrictedProduct.mulSingle_eq_of_ne _ _ hne] at hw
  rw [RestrictedProduct.mulSingle_eq_same] at hv
  have hq1 : q.val = 1 := (algebraMap F (w.adicCompletion F)).injective
    (hw.trans (map_one _).symm)
  rw [hq1, map_one] at hv
  let : CharZero (v.adicCompletion F) :=
    charZero_of_injective_algebraMap (algebraMap F (v.adicCompletion F)).injective
  norm_num at hv

private theorem offPlace_open_band {a b : ℝ} (ha : 1 ≤ a) (hab : a < b) :
    ∃ (U : Set C𝔽) (c : C𝔽), IsOpen U ∧ c ∈ U ∧
      (∀ g ∈ U, normR(g) ∈ Ioo a b) ∧
      ∀ (z : InfinitePlace F) (u : z.Completionˣ), atInf(z) u ∉ U := by
  classical
  let : Nontrivial (HeightOneSpectrum ℤ) := (Rat.HeightOneSpectrum.primesEquiv (R := ℤ)).surjective.nontrivial
  have : Nontrivial V := Algebra.IsIntegral.nontrivial_heightOneSpectrum ℤ (𝓞 F)
  obtain ⟨v, w, hvw⟩ := exists_pair_ne V
  let z : InfinitePlace F := Classical.arbitrary _
  let m := (a + b) / 2
  have hm : 0 < m := by dsimp [m]; linarith
  let t : ℝ≥0ˣ := Units.mk0 ⟨m, hm.le⟩ (by intro he; exact hm.ne' (congrArg NNReal.toReal he))
  let x := infinitePlaceRealPower F z (z.mult : ℝ)⁻¹ t
  let c := atInf(z) x * atFin(v) (-1)
  have hc : normR(c) = m := by
    have hz : ideleClassNorm F (atInf(z) x) = t := singlePlaceIdeleNormSection_rightInverse F z t
    have hv : ideleClassNorm F (atFin(v) (-1)) = 1 := by
      rw [ideleClassNorm_ofAdicCompletion]
      apply Units.ext
      change ‖(-1 : v.adicCompletion F)‖₊ = 1
      simp
    rw [show ideleClassNorm F c = t by simp only [c, map_mul, hz, hv, mul_one]]
    rfl
  let A := ⋃ y : InfinitePlace F, range (atInf(y))
  have hA : IsClosed A := isClosed_iUnion_of_finite archRange_closed
  have hN : Continuous (fun g : C𝔽 ↦ normR(g)) :=
    NNReal.continuous_coe.comp (Units.continuous_val.comp (isProperMap_ideleClassNorm F).continuous)
  refine ⟨(fun g : C𝔽 ↦ normR(g)) ⁻¹' Ioo a b ∩ Aᶜ, c,
    (isOpen_Ioo.preimage hN).inter hA.isOpen_compl, ⟨?_, ?_⟩, fun _ h ↦ h.1, ?_⟩
  · change a < normR(c) ∧ normR(c) < b
    rw [hc]
    dsimp [m]
    constructor <;> linarith
  · change c ∉ ⋃ y : InfinitePlace F, range (atInf(y))
    intro hc'
    obtain ⟨y, u, hu⟩ := mem_iUnion.mp hc'
    exact sign_ne_arch v w (Ne.symm hvw) z x y u hu.symm
  · intro y u h
    exact h.2 (mem_iUnion.mpr ⟨y, u, rfl⟩)

local notation "moment(" φ "," r ")" =>
  modulatedFourierMellin (continuousIdeleClassNorm F) univ
    ⟨isProperMap_ideleClassNorm F, ideleClassNorm_ne_one (F := F)⟩ μ𝔽
    (φ : BruhatCompactSupport C𝔽).val (ideleClassNormTwist 1 (r : ℂ))

/-- Paper: Theorem 12.5.1.1, p. 520 and Theorem B.4.4.7, p. 623.
In every open norm interval between one and two there is a nonnegative test
whose restrictions at all places vanish, but all its real Mellin moments
are strictly positive. In particular both polar terms survive.
Deviation: This tests what can be recovered from single-place restrictions. -/
theorem exists_offPlaceTest_positive_mellin {a b : ℝ} (ha : 1 ≤ a) (hab : a < b) (hb : b ≤ 2) :
    ∃ φ : BruhatCompactSupport C𝔽, (∀ g ∈ tsupport φ.val, normR(g) ∈ Ioo a b) ∧
      (∀ g, φ.val g = ((φ.val g).re : ℂ) ∧ 0 ≤ (φ.val g).re) ∧
      (∀ (w : InfinitePlace F) (u : w.Completionˣ), φ.val (atInf(w) u) = 0) ∧
      (∀ (v : V) (u : (v.adicCompletion F)ˣ), φ.val (atFin(v) u) = 0) ∧
      ∀ r : ℝ, 0 < (moment(φ,r)).re := by
  obtain ⟨U, c, ho, hc, hband, harch⟩ := offPlace_open_band (F := F) ha hab
  obtain ⟨f, hf, hU, h1⟩ := schwartzBruhat_exists_local_unit ho hc
  let k (z : ℂ) : ℝ := z.re ^ 2
  have hk : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z : ℂ ↦ (k z : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (Complex.reCLM.contDiff.pow 2)
  have hk0 : (k 0 : ℂ) = 0 := by simp [k]
  obtain ⟨u, hu⟩ := compact_schwartzBruhat_comp hf hk hk0
  have hsub : tsupport u.val ⊆ tsupport f.val := by
    rw [hu]
    apply tsupport_comp_subset
    exact hk0
  let φ : BruhatCompactSupport C𝔽 := ⟨u.val,
    (mem_bruhatSmoothSubmodule_iff _).mpr (schwartzBruhat_isBruhatSmooth u),
    hf.of_isClosed_subset (isClosed_tsupport _) hsub⟩
  have hφ (g : C𝔽) : φ.val g = (k (f g) : ℂ) := congrFun hu g
  have hs (g : C𝔽) (hg : g ∈ tsupport φ.val) := hband g (hU (hsub hg))
  have hone (g : (ideleClassNorm F).ker) : φ.val g = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hg
    have h := (hs g.val hg).1
    rw [g.property] at h
    exact (not_lt_of_ge ha) h
  have hn (g : C𝔽) : 0 < normR(g) := NNReal.coe_pos.mpr (Units.zero_lt _)
  refine ⟨φ, hs, fun g ↦ ?_, fun w t ↦ image_eq_zero_of_notMem_tsupport
    (fun h ↦ harch w t (hU (hsub h))), ?_, ?_⟩
  · rw [hφ]
    simp only [Complex.ofReal_re, true_and]
    exact sq_nonneg _
  · intro v t
    apply traceComparison_finiteRestriction_eq_zero φ hone v (B := 2) _ _ t
    · intro g hg
      exact ⟨(hs g hg).2.trans_le hb,
        (inv_lt_one_of_one_lt₀ (ha.trans_lt (hs g hg).1)).trans (by norm_num)⟩
    · exact_mod_cast HeightOneSpectrum.one_lt_absNorm v
  · intro r
    let G (g : C𝔽) := k (f g) * normR(g) ^ r
    have hN : Continuous (fun g : C𝔽 ↦ normR(g)) :=
      NNReal.continuous_coe.comp (Units.continuous_val.comp (isProperMap_ideleClassNorm F).continuous)
    have hG : Continuous G := ((Complex.continuous_re.comp (schwartzBruhat_continuous f)).pow 2).mul
      (hN.rpow_const (fun g ↦ .inl (hn g).ne'))
    have hcG : HasCompactSupport G := (hf.comp_left (show k 0 = 0 by simp [k])).mul_right
    have hGc : G c ≠ 0 := by
      have hf1 : f c = 1 := h1.eq_of_nhds
      simpa [G, k, hf1] using (Real.rpow_pos_of_pos (hn c) r).ne'
    have hpos := hG.integral_pos_of_hasCompactSupport_nonneg_ne_zero (μ := μ𝔽) hcG
      (fun g ↦ mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (hn g).le _)) hGc
    have he (g : C𝔽) : φ.val g * ideleClassNormTwist 1 (r : ℂ) g = (G g : ℂ) := by
      rw [hφ]
      change _ * ((1 : ℂ) * (normR(g) : ℂ) ^ (r : ℂ)) = _
      rw [one_mul, ← Complex.ofReal_cpow (hn g).le, ← Complex.ofReal_mul]
    simpa only [modulatedFourierMellin, relativeVerticalStrip, preimage_univ, indicator_univ,
      he, integral_complex_ofReal, Complex.ofReal_re] using hpos

local notation "ord(" χ ", " s ")" =>
  MeromorphicOn.divisor (continuedCompletedHeckeL (F := F) χ) univ s
local notation "zeroIndex(" τ ", " α ")" =>
  {z : {χ : PontryaginDual C𝔽 // ∀ t : ℝ≥0ˣ, χ (τ t) = 1} × ℂ //
    0 < ord(z.1.val, z.2) ∧ |z.2.re - 1 / 2| < α}
local notation "zeroTerm(" φ ", " z ")" =>
  ((ord((z).val.1.val, (z).val.2) : ℤ) : ℂ) * modulatedFourierMellin
    (continuousIdeleClassNorm F) univ ⟨isProperMap_ideleClassNorm F, ideleClassNorm_ne_one⟩
      μ𝔽 (φ : BruhatCompactSupport C𝔽).val (ideleClassNormTwist (z).val.1.val ((z).val.2 - 1 / 2))

/-- Paper: Theorem 12.5.1.1, pp. 519–520. On every strip containing the
critical strip the sum over Hecke zeros for a test vanishing on all local
insertions equals the sum of its two polar Mellin moments. The test in
`exists_offPlaceTest_positive_mellin` makes its real part strictly positive.
Deviation: This wide-strip conclusion uses the full explicit formula. -/
theorem offPlaceTest_hasSum_stripZeros (φ : BruhatCompactSupport C𝔽)
    (hi : ∀ (w : InfinitePlace F) (u : w.Completionˣ), φ.val (atInf(w) u) = 0)
    (hf : ∀ (v : V) (u : (v.adicCompletion F)ˣ), φ.val (atFin(v) u) = 0)
    (τ : ℝ≥0ˣ →ₜ* C𝔽) (hτ : RightInverse τ (ideleClassNorm F)) {α : ℝ} (hα : 1 / 2 ≤ α) :
    HasSum (fun z : zeroIndex(τ, α) ↦ zeroTerm(φ, z))
      (moment(φ, (1 / 2 : ℝ)) + moment(φ, (-1 / 2 : ℝ))) := by
  obtain ⟨a, b, ha, hb, _, hsum⟩ := traceFormula_of_half_le τ hτ φ hα
  have haz w : a w = 0 := Subtype.ext (funext fun u ↦ (ha w u).trans (hi w u))
  have hbz v : b v = 0 := Subtype.ext (funext fun u ↦ (hb v u).trans (hf v u))
  simpa only [haz, hbz, map_zero, mul_zero, Finset.sum_const_zero, tsum_zero, add_zero, sub_zero,
    Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_ofNat] using hsum

local notation "hs₁(" hs ")" => (lt_of_lt_of_le (by norm_num : (1 : ℝ) < 3) hs)
local notation "hs₀(" hs ")" => (le_of_lt (zero_lt_one.trans hs₁(hs)))
local notation "hStrip(" hα ")" => (neg_nonpos.mpr hα |>.trans hα)
local notation "tensor(" hα ", " hs ", " φ ")" =>
  (∃ K, sobolevProjectiveKernelOperator (F := F) hα hs₀(hs) K =
    (hardySobolevTestAction μ𝔽 (continuousIdeleClassNorm F) _ _ _ (hStrip(hα)) hs₀(hs) φ).comp
      (spectralProjection (F := F) (1 / 2) hα hs₀(hs)))
local notation "D(" hα ", " hs ", " φ ", " hK ", " U ")" =>
  (fun x : C𝔽 ↦ dSequenceKernelSmoothening μ𝔽 U
    (globalStripGeometricKernel (F := F) (1 / 2) hα hs₁(hs) φ hK) (x, x))

set_option maxHeartbeats 600000 in
/-- Paper: Equation (12.5.1.4), p. 520. In any open norm band between one and
two there is one test invisible at every place whose actual smoothened geometric
diagonal has strictly negative Haar integral (real part) on every wide strip.
The projective kernel is supplied by the finite-cluster nuclearity theorem. -/
theorem exists_offPlaceTest_negative_stripDiagonal {a b : ℝ} (ha : 1 ≤ a) (hab : a < b)
    (hb : b ≤ 2) :
    ∃ φ : BruhatCompactSupport C𝔽, (∀ g ∈ tsupport φ.val, normR(g) ∈ Ioo a b) ∧
      (∀ (w : InfinitePlace F) (u : w.Completionˣ), φ.val (atInf(w) u) = 0) ∧
      (∀ (v : V) (u : (v.adicCompletion F)ˣ), φ.val (atFin(v) u) = 0) ∧
      ∀ {α s : ℝ} (hα : 1 / 2 ≤ α) (hs : 3 ≤ s),
        ∃ hK : tensor((one_half_pos.trans_le hα).le, hs, φ),
        ∀ U : ℕ → Set C𝔽, IsDPrimeSequence μ𝔽 U → (∀ n, MeasurableSet (U n)) →
        let D := D((one_half_pos.trans_le hα).le, hs, φ, hK, U)
        Integrable D μ𝔽 ∧ (∫ x, D x ∂μ𝔽).re < 0 := by
  obtain ⟨φ, hband, _, hi, hf, hm⟩ := exists_offPlaceTest_positive_mellin (F := F) ha hab hb
  refine ⟨φ, hband, hi, hf, ?_⟩
  intro α s hα hs
  have hK : tensor((one_half_pos.trans_le hα).le, hs, φ) :=
    stripTestAction_spectralProjection_has_projectiveKernel (1 / 2) (one_half_pos.trans_le hα).le hs₀(hs) φ
  refine ⟨hK, ?_⟩
  intro U hU hBorel D
  have hone (g : (ideleClassNorm F).ker) : φ.val g = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hg
    have h := (hband g.val hg).1
    rw [g.property] at h
    exact (not_lt_of_ge ha) h
  obtain ⟨χ, hχ⟩ := exists_spectralBasepointChoice F
  have hp := one_half_pos.trans_le hα
  let T := (⟨_, spectralStripConvolution_nuclear_of_projectiveKernel hp.le hs₁(hs) φ hK⟩ :
    nuclearEndomorphisms (spectralSobolevQuotient F (1 / 2) (hStrip(hp.le)) hs₀(hs)))
  obtain ⟨hD, _, hGeom⟩ := hasSum_stripZeros_neg_integral_smoothenedDiagonal φ hone χ hχ hp hs
    hK U hU hBorel
  have hSpec := (spectralStripConvolution_trace (F := F) (1 / 2) χ hχ hp.le hs₁(hs) φ T rfl).2
  have hdiag : -(∫ x, D x ∂μ𝔽) = hilbertTrace T := hGeom.unique hSpec
  have hfull := spectralStripTrace_eq_localTerms_of_half_le φ hα hs₁(hs)
    (fun _ ↦ 0) (fun _ ↦ 0) (fun w u ↦ (hi w u).symm) (fun v u ↦ (hf v u).symm) T rfl
  have hsum : -(∫ x, D x ∂μ𝔽) = moment(φ, (1 / 2 : ℝ)) + moment(φ, (-1 / 2 : ℝ)) := by
    simpa only [map_zero, mul_zero, Finset.sum_const_zero, tsum_zero, add_zero, sub_zero,
      Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_ofNat]
      using hdiag.trans hfull
  have hr := congrArg Complex.re hsum
  rw [Complex.neg_re, Complex.add_re] at hr
  exact ⟨hD, by linarith [hm (1 / 2), hm (-1 / 2)]⟩

end RiemannMasullo
