module

public import RiemannMasullo.Ch12_TraceGeometric.Sec5_MellinInterpolation
public import RiemannMasullo.Ch12_TraceGeometric.Sec5_OffPlaceTrace
import RiemannMasullo.Ch09_HardySobolev.Sec3

/-! # Mellin values of nonnegative tests in a norm band

For two increasing real Mellin parameters, the quotient of their moments is a
weighted average of a power of the norm. This gives strict bounds for every
nonzero nonnegative test. Reflected smooth bumps attain every intermediate ratio.
-/

public noncomputable section

open Function IsDedekindDomain MeasureTheory NumberField Set
open scoped ENNReal NNReal NumberField.AdeleRing Topology ContDiff

namespace RiemannMasullo

set_option quotPrecheck false

private theorem exists_symmetric_interval_bump {l r c : ℝ} (hc : c ∈ Ioo l r) :
    ∃ B : ℝ → ℝ, ContDiff ℝ (∞) B ∧ tsupport B ⊆ Ioo l r ∧ B c = 1 ∧
      (∀ x, 0 ≤ B x) ∧ ∀ x, B (2 * c - x) = B x := by
  let d := min (c - l) (r - c)
  have hd : 0 < d := lt_min (sub_pos.mpr hc.1) (sub_pos.mpr hc.2)
  let B : ContDiffBump c := ⟨d / 4, d / 2, by linarith, by linarith⟩
  have hb : tsupport B ⊆ Ioo l r := by
    rw [B.tsupport_eq]
    intro x hx
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hx
    change -(d / 2) ≤ x - c ∧ x - c ≤ d / 2 at hx
    constructor
    · linarith [min_le_left (c - l) (r - c), hx.1]
    · linarith [min_le_right (c - l) (r - c), hx.2]
  refine ⟨B, B.contDiff, hb, B.one_of_mem_closedBall (Metric.mem_closedBall_self B.rIn_pos.le),
    fun _ ↦ B.nonneg, fun x ↦ ?_⟩
  convert B.sub (x - c) using 1 <;> congr 1 <;> ring

private theorem exists_positive_mellin_profile {l r c : ℝ} (hc : c ∈ Ioo l r) (s t : ℝ) :
    ∃ g : ℝ → ℝ, ContDiff ℝ (∞) g ∧ HasCompactSupport g ∧ tsupport g ⊆ Ioo l r ∧
      (∀ x, 0 ≤ g x) ∧ 0 < ∫ x, g x * Real.exp (s * x) ∧
      (∫ x, g x * Real.exp (t * x)) = Real.exp ((t - s) * c) * ∫ x, g x * Real.exp (s * x) := by
  obtain ⟨B, hB, hband, hBc, hpos, href⟩ := exists_symmetric_interval_bump hc
  let g (x : ℝ) := B x * Real.exp (-(s + t) / 2 * x)
  have hg : ContDiff ℝ (∞) g := hB.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  have hsupp : tsupport g ⊆ Ioo l r := (tsupport_mul_subset_left (f := B) (g := fun x ↦
    Real.exp (-(s + t) / 2 * x))).trans hband
  have hcomp : HasCompactSupport g :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (hsupp.trans Ioo_subset_Icc_self)
  have hcont (u : ℝ) : Continuous fun x ↦ g x * Real.exp (u * x) :=
    hg.continuous.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hnon (x : ℝ) : 0 ≤ g x := mul_nonneg (hpos x) (Real.exp_pos _).le
  refine ⟨g, hg, hcomp, hsupp, hnon, ?_, ?_⟩
  · apply integral_pos_of_integrable_nonneg_ne_zero (hcont s)
      ((hcont s).integrable_of_hasCompactSupport hcomp.mul_right)
      (fun x ↦ mul_nonneg (hnon x) (Real.exp_pos _).le) (x := c)
    simp [g, hBc, Real.exp_ne_zero]
  · have h (x : ℝ) : g x * Real.exp (t * x) =
        Real.exp ((t - s) * c) * (g (2 * c - x) * Real.exp (s * (2 * c - x))) := by
      simp only [g, href, mul_assoc]
      rw [mul_left_comm (Real.exp _) (B x)]
      simp only [← Real.exp_add]
      congr 2
      ring
    simp_rw [h]
    rw [integral_const_mul, integral_sub_left_eq_self (fun x ↦ g x * Real.exp (s * x)) volume (2 * c)]

attribute [local instance] instIdeleClassMeasurableSpaceSec1
  instIdeleClassBorelSpaceSec1 instIdeleClassT2Sec1 instIdeleClassLocallyCompactSec1
  instIdeleClassSecondCountableSec1 instIdeleClassHaarMeasureSec1

variable {F : Type*} [Field F] [NumberField F]

local notation "C𝔽" => IdeleClassGroup (𝓞 F) F
local notation "𝒟" => BruhatCompactSupport C𝔽
local notation "μ" => ideleClassTamagawaMeasure F
local notation "μ₁" => normOneIdeleClassTamagawaMeasure F
local notation "nrm(" x ")" => (((ideleClassNorm F x).val : ℝ≥0) : ℝ)
local notation "band(" φ ", " l ", " r ")" => (tsupport (φ : 𝒟).val ⊆ {x | Real.log (nrm(x)) ∈ Ioo l r})
local notation "radial(" φ ")" => (∀ x y : C𝔽, ideleClassNorm F x = ideleClassNorm F y →
  (φ : 𝒟).val x = (φ : 𝒟).val y)
local notation "nonneg(" φ ")" => (∀ x : C𝔽, 0 ≤ ((φ : 𝒟).val x).re ∧ ((φ : 𝒟).val x).im = 0)

private def realMellinDensity (φ : 𝒟) (s : ℝ) (x : C𝔽) : ℝ :=
  (φ.val x).re * Real.exp (s * Real.log (nrm(x)))

private theorem testMellin_eq_real_integral (φ : 𝒟) (hφ : nonneg(φ)) (s : ℝ) :
    nuclearityTestMellin 1 φ (s : ℂ) = ((∫ x, realMellinDensity φ s x ∂μ : ℝ) : ℂ) := by
  rw [nuclearityTestMellin, ← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards with x
  have hre : ((φ.val x).re : ℂ) = φ.val x := Complex.ext (by simp) (by simp [(hφ x).2])
  change φ.val x * ((1 : ℂ) * (nrm(x) : ℂ) ^ (s : ℂ)) = _
  rw [one_mul, ← Complex.ofReal_cpow (NNReal.coe_nonneg _), realMellinDensity, Complex.ofReal_mul, hre,
    Real.rpow_def_of_pos (NNReal.coe_pos.mpr (Units.zero_lt _)), mul_comm s]

private theorem weighted_test_integral_strict_mono {l r : ℝ} (φ : 𝒟) (hφ : nonneg(φ))
    (hb : band(φ, l, r)) (hn : ∃ x, 0 < (φ.val x).re) {f g : ℝ → ℝ} (hf : Continuous f)
    (hg : Continuous g) (hfg : ∀ y ∈ Ioo l r, f y < g y) :
    (∫ x, (φ.val x).re * f (Real.log (nrm(x))) ∂μ) <
      ∫ x, (φ.val x).re * g (Real.log (nrm(x))) ∂μ := by
  let : (μ).IsHaarMeasure := (ideleClassTamagawaMeasure_isWeil F).1
  let normLog (x : C𝔽) := Real.log (nrm(x))
  have hl : Continuous normLog :=
    (NNReal.continuous_coe.comp (Units.continuous_val.comp (isProperMap_ideleClassNorm F).continuous)).log
      (fun x ↦ (NNReal.coe_pos.mpr (Units.zero_lt (ideleClassNorm F x))).ne')
  have hre : Continuous fun x ↦ (φ.val x).re := Complex.continuous_re.comp
    (continuous_of_bruhatSmooth ((mem_bruhatSmoothSubmodule_iff _).1 φ.property.1))
  have hc : HasCompactSupport fun x ↦ (φ.val x).re :=
    (show HasCompactSupport φ.val from φ.property.2).comp_left Complex.zero_re
  let W (k : ℝ → ℝ) (x : C𝔽) := (φ.val x).re * k (normLog x)
  have hw (k : ℝ → ℝ) (hk : Continuous k) : Continuous (W k) := hre.mul (hk.comp hl)
  have hi (k : ℝ → ℝ) (hk : Continuous k) : Integrable (W k) μ :=
    (hw k hk).integrable_of_hasCompactSupport hc.mul_right
  have hlt (x : C𝔽) (hx : 0 < (φ.val x).re) : W f x < W g x := by
    apply mul_lt_mul_of_pos_left _ hx
    apply hfg _ (hb (subset_tsupport _ ?_))
    intro he
    simp [he] at hx
  have hle (x : C𝔽) : W f x ≤ W g x := by
    rcases (hφ x).1.eq_or_lt with h | h
    · simp [W, ← h]
    · exact (hlt x h).le
  obtain ⟨x, hx⟩ := hn
  have hp := integral_pos_of_integrable_nonneg_ne_zero ((hw g hg).sub (hw f hf))
    ((hi g hg).sub (hi f hf)) (fun y ↦ sub_nonneg.mpr (hle y)) (x := x) (sub_ne_zero.mpr (hlt x hx).ne')
  change 0 < ∫ x, W g x - W f x ∂μ at hp
  rwa [integral_sub (hi g hg) (hi f hf), sub_pos] at hp

/-- Paper: Theorem 12.5.1.1, p. 520. For any nonnegative compact test in a prescribed
log-norm interval, its two real Mellin moments either both vanish or their ratio lies
strictly between the endpoint weights. This bound also applies to nonradial tests.
Reconstruction: integrate the strict pointwise inequalities on the nonzero set of the test. -/
theorem nonneg_test_mellin_pair_bounds_in_norm_band {l r s t a b : ℝ} (hst : s < t) (φ : 𝒟)
    (hφ : nonneg(φ)) (hb : band(φ, l, r))
    (hs : nuclearityTestMellin 1 φ (s : ℂ) = a) (ht : nuclearityTestMellin 1 φ (t : ℂ) = b) :
    (a = 0 ∧ b = 0) ∨ (0 < a ∧ Real.exp ((t - s) * l) * a < b ∧ b < Real.exp ((t - s) * r) * a) := by
  let I (k : ℝ → ℝ) := ∫ x, (φ.val x).re * k (Real.log (nrm(x))) ∂μ
  let E (u x : ℝ) := Real.exp (u * x)
  have hI (d : ℝ) (k : ℝ → ℝ) : I (fun x ↦ d * k x) = d * I k := by
    dsimp [I]
    simp_rw [mul_left_comm _ d]
    rw [integral_const_mul]
  have hs' : I (E s) = a := Complex.ofReal_injective ((testMellin_eq_real_integral φ hφ s).symm.trans hs)
  have ht' : I (E t) = b := Complex.ofReal_injective ((testMellin_eq_real_integral φ hφ t).symm.trans ht)
  by_cases hn : ∃ x, 0 < (φ.val x).re
  · right
    have H {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (hfg : ∀ x ∈ Ioo l r, f x < g x) :
        I f < I g := weighted_test_integral_strict_mono φ hφ hb hn hf hg hfg
    have hE (u : ℝ) : Continuous (E u) := Real.continuous_exp.comp (continuous_const.mul continuous_id)
    have hdiff (x : ℝ) : E t x = E (t - s) x * E s x := by
      dsimp [E]
      rw [← Real.exp_add]
      congr 1
      ring
    have hpos := H continuous_const (hE s) (fun x _ ↦ Real.exp_pos (s * x))
    have hlo := H (f := fun x ↦ E (t - s) l * E s x) (continuous_const.mul (hE s)) (hE t) (fun x hx ↦ by
      rw [hdiff]
      apply mul_lt_mul_of_pos_right _ (Real.exp_pos _)
      exact Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hx.1 (sub_pos.mpr hst)))
    have hup := H (g := fun x ↦ E (t - s) r * E s x) (hE t) (continuous_const.mul (hE s)) (fun x hx ↦ by
      rw [hdiff]
      apply mul_lt_mul_of_pos_right _ (Real.exp_pos _)
      exact Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hx.2 (sub_pos.mpr hst)))
    exact ⟨by simpa [I, ← hs'] using hpos, by simpa only [hI, hs', ht'] using hlo,
      by simpa only [hI, hs', ht'] using hup⟩
  · have hz (x : C𝔽) : (φ.val x).re = 0 := le_antisymm (not_lt.mp (fun h ↦ hn ⟨x, h⟩)) (hφ x).1
    left
    simpa [I, hz] using And.intro hs'.symm ht'.symm

private theorem exists_nonneg_test_of_interior_pair {l r s t a b : ℝ} (hst : s < t)
    (ha : 0 < a) (hlo : Real.exp ((t - s) * l) * a < b) (hup : b < Real.exp ((t - s) * r) * a) :
    ∃ φ : 𝒟, band(φ, l, r) ∧ radial(φ) ∧ nonneg(φ) ∧
      nuclearityTestMellin 1 φ (s : ℂ) = a ∧ nuclearityTestMellin 1 φ (t : ℂ) = b := by
  let c := Real.log (b / a) / (t - s)
  have hd := sub_pos.mpr hst
  have hq := (lt_div_iff₀ ha).mpr hlo
  have hp := (Real.exp_pos _).trans hq
  have hc : c ∈ Ioo l r := by
    constructor
    · apply (lt_div_iff₀ hd).mpr
      rw [mul_comm]
      exact (Real.lt_log_iff_exp_lt hp).mpr hq
    · apply (div_lt_iff₀ hd).mpr
      rw [mul_comm]
      exact (Real.log_lt_iff_lt_exp hp).mpr ((div_lt_iff₀ ha).mpr hup)
  have hratio : Real.exp ((t - s) * c) = b / a := by
    rw [show (t - s) * c = Real.log (b / a) by dsimp [c]; field_simp, Real.exp_log hp]
  obtain ⟨g, hg, _, hb, hnon, hint, hquot⟩ := exists_positive_mellin_profile hc s t
  let V := (μ₁).real univ
  let : CompactSpace (ideleClassNorm F).ker := (ideleClassGroup_finiteness F).2.1
  let : (μ₁).IsHaarMeasure := (multiplicativeTamagawaMeasures_existsUnique F).exists.choose_spec.2.2.2.1
  have hv : 0 < V := measureReal_univ_pos
  let d := a / (V * ∫ x, g x * Real.exp (s * x))
  have hd' : 0 < d := div_pos ha (mul_pos hv hint)
  let f (x : ℝ) : ℂ := (d * g x : ℝ)
  have hf : ContDiff ℝ (∞) f := Complex.ofRealCLM.contDiff.comp (contDiff_const.mul hg)
  have hband : tsupport f ⊆ Ioo l r :=
    (tsupport_comp_subset Complex.ofReal_zero (fun x ↦ d * g x)).trans
      ((tsupport_mul_subset_right (f := fun _ ↦ d) (g := g)).trans hb)
  have hfcomp := isCompact_Icc.of_isClosed_subset (isClosed_tsupport f) (hband.trans Ioo_subset_Icc_self)
  obtain ⟨φ, hφ, hφb, hr, hm⟩ := exists_radial_norm_test_with_mellin (F := F) f hf hfcomp hband
  have hM (u : ℝ) : nuclearityTestMellin 1 φ (u : ℂ) =
      ((V * d * ∫ x, g x * Real.exp (u * x) : ℝ) : ℂ) := by
    rw [hm]
    have he (x : ℝ) : f x * Complex.exp ((u : ℂ) * (x : ℂ)) = ((d * (g x * Real.exp (u * x)) : ℝ) : ℂ) := by
      simp only [f, Complex.ofReal_mul, Complex.ofReal_exp]
      ring
    simp_rw [he]
    rw [integral_complex_ofReal, integral_const_mul]
    push_cast
    ring
  refine ⟨φ, hφb, hr, fun x ↦ ?_, ?_, ?_⟩
  · rw [hφ]
    exact ⟨mul_nonneg hd'.le (hnon _), rfl⟩
  · rw [hM]
    congr 1
    dsimp [d]
    field_simp
  · rw [hM, hquot, hratio]
    congr 1
    dsimp [d]
    field_simp

/-- Paper: Theorem 12.5.1.1, p. 520. For two increasing real Mellin parameters,
the nonzero pairs attainable by nonnegative compact radial tests in an open log-norm
interval form exactly the open cone between the two endpoint ratios.
Reconstruction: positivity bounds the ratio by a weighted average. A bump symmetric
about a suitable log norm realizes each interior point after tilting and scaling. -/
theorem exists_nonneg_radial_test_with_mellin_pair_iff (l r s t a b : ℝ) (hst : s < t) :
    (∃ φ : 𝒟, band(φ, l, r) ∧ radial(φ) ∧ nonneg(φ) ∧
      nuclearityTestMellin 1 φ (s : ℂ) = a ∧ nuclearityTestMellin 1 φ (t : ℂ) = b) ↔
    (a = 0 ∧ b = 0) ∨ (0 < a ∧ Real.exp ((t - s) * l) * a < b ∧ b < Real.exp ((t - s) * r) * a) := by
  constructor
  · rintro ⟨φ, hb, _, hφ, hs, ht⟩
    exact nonneg_test_mellin_pair_bounds_in_norm_band hst φ hφ hb hs ht
  · rintro (⟨rfl, rfl⟩ | ⟨ha, hlo, hup⟩)
    · refine ⟨0, ?_, fun _ _ _ ↦ rfl, fun _ ↦ ⟨le_rfl, rfl⟩, ?_, ?_⟩
      · change tsupport (fun _ : C𝔽 ↦ (0 : ℂ)) ⊆ _
        simp [tsupport]
      · exact (nuclearityTestMellinLinear (s : ℂ)).map_zero
      · exact (nuclearityTestMellinLinear (t : ℂ)).map_zero
    · exact exists_nonneg_test_of_interior_pair hst ha hlo hup

local notation "V" => HeightOneSpectrum (𝓞 F)
local notation "packet(" p ")" => (finite_nuclearityPlacesAbove (F := F) p).toFinset
local notation "pt(" v ", " u ", " n ")" => (IdeleClassGroup.ofAdicCompletion (𝓞 F) F v u ^ (n : ℤ))

/-- Paper: Theorem 12.5.1.1, p. 520. The polar Mellin values at minus and plus one half
of nonnegative compact radial tests in the norm interval (1,2) attain exactly the zero
pair and the pairs with `0 < a < b < 2 * a`. Every finite uniformizer sample and every
unramified Euler packet sum for the same test vanishes.
Reconstruction: the factor relating the two Mellin integrands is the idèle class norm. -/
theorem exists_nonneg_polar_pair_with_zero_eulerPackets_iff (a b : ℝ) :
    (∃ φ : 𝒟, (∀ x ∈ tsupport φ.val, nrm(x) ∈ Ioo 1 2) ∧ radial(φ) ∧ nonneg(φ) ∧
      nuclearityTestMellin 1 φ (-1 / 2) = a ∧ nuclearityTestMellin 1 φ (1 / 2) = b ∧
      (∀ (v : V) (u : (v.adicCompletion F)ˣ), Valued.v.IsUniformizer (u : v.adicCompletion F) →
        ∀ n : ℤ, φ.val (pt(v, u, n)) = 0) ∧
      ∀ (χ : PontryaginDual C𝔽) (p : HeightOneSpectrum (𝓞 ℚ)),
        (∀ v ∈ packet(p), (ideleClassNormTwist χ 0).IsUnramifiedAt v) →
        let zeros := {z : ℂ // reciprocalPartialHeckeEulerProduct χ packet(p) z = 0}
        HasSum (fun z : zeros ↦ (orbitalEulerMultiplicity χ packet(p) z.val : ℂ) *
          nuclearityTestMellin χ φ (z.val - 1 / 2)) 0) ↔
    (a = 0 ∧ b = 0) ∨ (0 < a ∧ a < b ∧ b < 2 * a) := by
  have H := exists_nonneg_radial_test_with_mellin_pair_iff (F := F) 0 (Real.log 2) (-1 / 2) (1 / 2)
    a b (by norm_num)
  norm_num [Real.exp_log (by norm_num : (0 : ℝ) < 2)] at H
  constructor
  · rintro ⟨φ, hb, hr, hφ, hs, ht, _⟩
    refine H.mp ⟨φ, fun x hx ↦ ?_, hr, hφ, by simpa only [neg_div] using hs, ht⟩
    obtain ⟨h₁, h₂⟩ := hb x hx
    exact ⟨Real.log_pos h₁, Real.log_lt_log (zero_lt_one.trans h₁) h₂⟩
  · intro h
    obtain ⟨φ, hb, hr, hφ, hs, ht⟩ := H.mpr h
    obtain ⟨hn, hu, hp⟩ := finite_euler_packets_vanish_on_first_norm_band φ hb
    exact ⟨φ, hn, hr, hφ, by simpa only [neg_div] using hs, ht, hu, hp⟩

local notation "atInf(" w ")" => IdeleClassGroup.ofCompletion (𝓞 F) F w
local notation "atFin(" v ")" => IdeleClassGroup.ofAdicCompletion (𝓞 F) F v
local notation "offBand(" φ ", " u ", " v ")" =>
  ((∀ x ∈ tsupport (φ : 𝒟).val, nrm(x) ∈ Ioo u v) ∧ nonneg(φ) ∧
    (∀ (w : InfinitePlace F) (z : w.Completionˣ), (φ : 𝒟).val (atInf(w) z) = 0) ∧
    ∀ (w : V) (z : (w.adicCompletion F)ˣ), (φ : 𝒟).val (atFin(w) z) = 0)
local notation "M(" φ ", " r ")" => nuclearityTestMellinLinear ((r : ℝ) : ℂ) (φ : 𝒟)
local notation "raw(" φ ", " r ")" =>
  modulatedFourierMellin (continuousIdeleClassNorm F) univ
    ⟨isProperMap_ideleClassNorm F, ideleClassNorm_ne_one (F := F)⟩ μ
    (φ : 𝒟).val (ideleClassNormTwist 1 ((r : ℝ) : ℂ))

private theorem polar_mellin_eq (φ : 𝒟) (s : ℝ) : raw(φ, s) = M(φ, s) := by
  simp only [nuclearityTestMellinLinear_apply, nuclearityTestMellin, modulatedFourierMellin,
    relativeVerticalStrip, preimage_univ, indicator_univ]

private theorem offBand_mono {l r u v : ℝ} {φ : 𝒟} (h : offBand(φ, u, v)) (hu : l ≤ u) (hv : v ≤ r) :
    offBand(φ, l, r) :=
  ⟨fun x hx ↦ ⟨hu.trans_lt (h.1 x hx).1, (h.1 x hx).2.trans_le hv⟩, h.2⟩

private theorem offBand_combination {u v c d : ℝ} {φ ψ : 𝒟} (hφ : offBand(φ, u, v)) (hψ : offBand(ψ, u, v))
    (hc : 0 ≤ c) (hd : 0 ≤ d) : offBand(((c : ℂ) • φ + (d : ℂ) • ψ), u, v) := by
  have he (x : C𝔽) : ((c : ℂ) • φ + (d : ℂ) • ψ).val x = (c : ℂ) * φ.val x + (d : ℂ) * ψ.val x := rfl
  refine ⟨?_, fun x ↦ ?_, fun w z ↦ ?_, fun w z ↦ ?_⟩
  · have hs : tsupport ((c : ℂ) • φ + (d : ℂ) • ψ).val ⊆ tsupport φ.val ∪ tsupport ψ.val :=
      (tsupport_binop_subset (· + ·) (zero_add (0 : ℂ)) _ _).trans (union_subset_union
        (tsupport_smul_subset_right (fun _ : C𝔽 ↦ (c : ℂ)) _) (tsupport_smul_subset_right (fun _ : C𝔽 ↦ (d : ℂ)) _))
    exact fun x hx ↦ (hs hx).elim (hφ.1 x) (hψ.1 x)
  · simp only [he, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, Complex.add_im, Complex.mul_im, (hφ.2.1 x).2, (hψ.2.1 x).2, mul_zero, add_zero, and_true]
    exact add_nonneg (mul_nonneg hc (hφ.2.1 x).1) (mul_nonneg hd (hψ.2.1 x).1)
  · rw [he, hφ.2.2.1 w z, hψ.2.2.1 w z]
    simp
  · rw [he, hφ.2.2.2 w z, hψ.2.2.2 w z]
    simp

private theorem polar_bounds_of_offBand {u v a b : ℝ} (hu : 0 < u) (hv : 0 < v) {φ : 𝒟}
    (hφ : offBand(φ, u, v)) (ha : M(φ, -1 / 2) = a) (hb : M(φ, 1 / 2) = b) :
    (a = 0 ∧ b = 0) ∨ (0 < a ∧ u * a < b ∧ b < v * a) := by
  have hband : band(φ, Real.log u, Real.log v) := by
    intro x hx
    obtain ⟨hl, hr⟩ := hφ.1 x hx
    exact ⟨Real.log_lt_log hu hl, Real.log_lt_log (hu.trans hl) hr⟩
  have h := nonneg_test_mellin_pair_bounds_in_norm_band (s := -1 / 2) (t := 1 / 2) (by norm_num)
    φ hφ.2.1 hband ha hb
  norm_num [Real.exp_log hu, Real.exp_log hv] at h
  exact h

private theorem exists_offBand_pair {u v : ℝ} (hu : 1 ≤ u) (huv : u < v) (hv : v ≤ 2) :
    ∃ (φ : 𝒟) (a b : ℝ), offBand(φ, u, v) ∧ M(φ, -1 / 2) = a ∧ M(φ, 1 / 2) = b ∧
      0 < a ∧ u * a < b ∧ b < v * a := by
  obtain ⟨φ, hband, hφ, hI, hF, hpos⟩ := exists_offPlaceTest_positive_mellin (F := F) hu huv hv
  have hnon : nonneg(φ) := fun x ↦ ⟨(hφ x).2, by simpa using congrArg Complex.im (hφ x).1⟩
  have hreal (s : ℝ) : M(φ, s) = ((M(φ, s)).re : ℂ) := by
    rw [nuclearityTestMellinLinear_apply, testMellin_eq_real_integral φ hnon s, Complex.ofReal_re]
  have ha : 0 < (M(φ, -1 / 2)).re := by simpa only [polar_mellin_eq] using hpos (-1 / 2)
  have he : offBand(φ, u, v) := ⟨hband, hnon, hI, hF⟩
  have hbound := polar_bounds_of_offBand (zero_lt_one.trans_le hu) ((zero_lt_one.trans_le hu).trans huv)
    he (hreal (-1 / 2)) (hreal (1 / 2))
  exact ⟨φ, _, _, he, hreal _, hreal _, hbound.resolve_left (fun h ↦ ha.ne' h.1)⟩

/-- A point with slope strictly between those of two positive vectors is their
linear combination with two strictly positive coefficients. -/
private theorem mix_polar_pairs {a b x y x' y' : ℝ} (ha : 0 < a) (hx : 0 < x) (hx' : 0 < x')
    (hl : y < b / a * x) (hr : b / a * x' < y') :
    ∃ c d : ℝ, 0 < c ∧ 0 < d ∧ c * x + d * x' = a ∧ c * y + d * y' = b := by
  have he : b / a * a = b := div_mul_cancel₀ _ ha.ne'
  have hdet : 0 < x * y' - y * x' := by
    nlinarith [mul_lt_mul_of_pos_right hl hx', mul_lt_mul_of_pos_left hr hx]
  have hc : 0 < a * y' - b * x' := by
    nlinarith [mul_lt_mul_of_pos_left hr ha, congrArg (· * x') he]
  have hd : 0 < b * x - a * y := by
    nlinarith [mul_lt_mul_of_pos_left hl ha, congrArg (· * x) he]
  refine ⟨(a * y' - b * x') / (x * y' - y * x'), (b * x - a * y) / (x * y' - y * x'),
    div_pos hc hdet, div_pos hd hdet, ?_, ?_⟩ <;>
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hdet.ne'] <;> ring

private theorem realize_offBand_polar_pair {u v a b : ℝ} (hu : 1 ≤ u) (hv : v ≤ 2)
    (h : (a = 0 ∧ b = 0) ∨ (0 < a ∧ u * a < b ∧ b < v * a)) :
    ∃ φ : 𝒟, offBand(φ, u, v) ∧ M(φ, -1 / 2) = a ∧ M(φ, 1 / 2) = b := by
  rcases h with ⟨rfl, rfl⟩ | ⟨ha, hlo, hup⟩
  · have hb : ∀ x ∈ tsupport (0 : 𝒟).val, nrm(x) ∈ Ioo u v := by
      change ∀ x ∈ tsupport (fun _ : C𝔽 ↦ (0 : ℂ)), _
      simp [tsupport]
    exact ⟨0, ⟨hb, fun _ ↦ ⟨le_rfl, rfl⟩, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩, map_zero _, map_zero _⟩
  · let q := b / a
    have huq : u < q := (lt_div_iff₀ ha).mpr hlo
    have hqv : q < v := (div_lt_iff₀ ha).mpr hup
    obtain ⟨φ, x, y, hφ, hφm, hφp, hx, _, hy⟩ := exists_offBand_pair (F := F) hu huq (hqv.le.trans hv)
    obtain ⟨ψ, x', y', hψ, hψm, hψp, hx', hy', _⟩ := exists_offBand_pair (F := F) (hu.trans huq.le) hqv hv
    obtain ⟨c, d, hc, hd, he, he'⟩ := mix_polar_pairs ha hx hx' hy hy'
    refine ⟨(c : ℂ) • φ + (d : ℂ) • ψ, offBand_combination
      (offBand_mono hφ le_rfl hqv.le) (offBand_mono hψ huq.le le_rfl) hc.le hd.le, ?_, ?_⟩
    · simpa only [map_add, map_smul, smul_eq_mul, hφm, hψm, Complex.ofReal_add, Complex.ofReal_mul]
        using congrArg Complex.ofReal he
    · simpa only [map_add, map_smul, smul_eq_mul, hφp, hψp, Complex.ofReal_add, Complex.ofReal_mul]
        using congrArg Complex.ofReal he'

local notation "ord(" χ ", " s ")" => MeromorphicOn.divisor (continuedCompletedHeckeL (F := F) χ) univ s
local notation "zeroIndex(" τ ", " α ")" =>
  {z : {χ : PontryaginDual C𝔽 // ∀ t : ℝ≥0ˣ, χ (τ t) = 1} × ℂ //
    0 < ord(z.1.val, z.2) ∧ |z.2.re - 1 / 2| < α}
local notation "zeroTerm(" φ ", " z ")" =>
  ((ord((z).val.1.val, (z).val.2) : ℤ) : ℂ) * modulatedFourierMellin
    (continuousIdeleClassNorm F) univ ⟨isProperMap_ideleClassNorm F, ideleClassNorm_ne_one⟩
      μ (φ : 𝒟).val (ideleClassNormTwist (z).val.1.val ((z).val.2 - 1 / 2))

/-- Paper: Theorem 12.5.1.1, pp. 519–520. Nonnegative tests whose restriction at
every infinite and finite place is zero realize exactly the same polar pairs as
unrestricted nonnegative tests in the given norm band inside (1,2). For each such
test the sum over the zeros in every strip of half-width at least one half is the
prescribed sum of the two moments.
Reconstruction: choose placewise vanishing positive tests in two subintervals on
opposite sides of the desired ratio and combine them with positive coefficients. -/
theorem exists_offPlaceTest_with_polar_pair_iff (u v a b : ℝ) (hu : 1 ≤ u) (huv : u < v) (hv : v ≤ 2) :
    (∃ φ : 𝒟, offBand(φ, u, v) ∧ M(φ, -1 / 2) = a ∧ M(φ, 1 / 2) = b ∧
      ∀ (τ : ℝ≥0ˣ →ₜ* C𝔽) (_ : RightInverse τ (ideleClassNorm F)) {α : ℝ}, 1 / 2 ≤ α →
        HasSum (fun z : zeroIndex(τ, α) ↦ zeroTerm(φ, z)) ((a + b : ℝ) : ℂ)) ↔
    (a = 0 ∧ b = 0) ∨ (0 < a ∧ u * a < b ∧ b < v * a) := by
  constructor
  · rintro ⟨φ, hφ, ha, hb, _⟩
    exact polar_bounds_of_offBand (zero_lt_one.trans_le hu) ((zero_lt_one.trans_le hu).trans huv) hφ ha hb
  · intro h
    obtain ⟨φ, hφ, ha, hb⟩ := realize_offBand_polar_pair (F := F) hu hv h
    refine ⟨φ, hφ, ha, hb, fun τ hτ _ hα ↦ ?_⟩
    have hs := offPlaceTest_hasSum_stripZeros φ hφ.2.2.1 hφ.2.2.2 τ hτ hα
    simpa only [polar_mellin_eq, ha, hb, Complex.ofReal_add, add_comm (b : ℂ)] using hs

end RiemannMasullo
