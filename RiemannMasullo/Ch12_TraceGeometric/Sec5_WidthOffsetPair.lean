module

public import RiemannMasullo.Ch12_TraceGeometric.Sec5_WidthPlacement
import Mathlib.Analysis.Normed.Group.Tannery

/-! # A common two-point window across all width cuts

The two addresses on each arm are the identity and log displacement `d`,
each with weight one half. A norm-section character at centered exponent
`p` multiplies the resulting Haar center term by a finite exponential sum.
-/

public noncomputable section
open Filter Function MeasureTheory NumberField Set
open scoped Topology NNReal NumberField.AdeleRing
namespace RiemannMasullo.Chapter12

/-- Four offset pairs, with two identity displacements. -/
def binaryOffsetMean (d : ℝ) (p : ℂ) : ℂ :=
  ((1 + Complex.exp ((d:ℂ)*p)) * (1 + Complex.exp (-((d:ℂ)*p)))) / 4

private theorem one_add_exp_ne_zero_of_re (w : ℂ) (hw : w.re ≠ 0) : 1 + Complex.exp w ≠ 0 := by
  intro he
  have he' : Complex.exp w = -1 := by linear_combination he
  have hn := congrArg norm he'
  rw [Complex.norm_exp, norm_neg, norm_one, Real.exp_eq_one_iff] at hn
  exact hw hn

/-- At any fixed nonzero displacement this window preserves every off-line
Mellin label, including ordinates where its unitary phase is minus one. -/
theorem binaryOffsetMean_ne_zero {d : ℝ} (hd : d ≠ 0) {p : ℂ} (hp : p.re ≠ 0) :
    binaryOffsetMean d p ≠ 0 := by
  have hr : ((d:ℂ)*p).re ≠ 0 := by simpa [Complex.mul_re] using mul_ne_zero hd hp
  exact div_ne_zero (mul_ne_zero (one_add_exp_ne_zero_of_re _ hr)
    (one_add_exp_ne_zero_of_re _ (by simpa using hr))) (by norm_num)

private theorem binaryOffsetMean_error_bound {d : ℝ} (hd : |d| ≤ 1) {p : ℂ} (hp : |p.re| ≤ 1) :
    ‖binaryOffsetMean d p - 1‖ ≤ (1 + Real.exp 1)^2 + 1 := by
  have hdp : |d*p.re| ≤ 1 := by
    simpa only [abs_mul, one_mul] using mul_le_mul hd hp (abs_nonneg _) zero_le_one
  have hn : ‖Complex.exp ((d:ℂ)*p)‖ ≤ Real.exp 1 := by
    simpa [Complex.norm_exp, Complex.mul_re] using Real.exp_le_exp.mpr (abs_le.mp hdp).2
  have hi : ‖Complex.exp (-((d:ℂ)*p))‖ ≤ Real.exp 1 := by
    simpa [Complex.norm_exp, Complex.mul_re] using Real.exp_le_exp.mpr (neg_le.mp (abs_le.mp hdp).1)
  have h (w : ℂ) (hw : ‖w‖ ≤ Real.exp 1) : ‖1 + w‖ ≤ 1 + Real.exp 1 := by
    calc
      _ ≤ ‖(1:ℂ)‖ + ‖w‖ := norm_add_le _ _
      _ ≤ _ := by rw [norm_one]; linarith
  apply (norm_sub_le _ _).trans
  have hfour : ‖(4:ℂ)‖ = 4 := by norm_num
  simp only [binaryOffsetMean, norm_div, norm_mul, norm_one, hfour, sq]
  have he := mul_le_mul (h _ hn) (h _ hi) (norm_nonneg _) (by positivity)
  exact add_le_add ((div_le_self (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (by norm_num : (1:ℝ) ≤ 4)).trans he) le_rfl

/-- Summable full-strip data control every bounded decoration simultaneously.
The width cutoff and the input/output placement may vary with the offset. -/
theorem binaryOffsetMean_uniform_masks {ι : Type*} (a p : ι → ℂ)
    (ha : Summable fun i ↦ ‖a i‖) (hp : ∀ i, |(p i).re| ≤ 1) :
    ∀ ε > (0:ℝ), ∀ᶠ d : ℝ in 𝓝 0, ∀ m : ι → ℂ, (∀ i, ‖m i‖ ≤ 1) →
      ‖∑' i, m i * a i * (binaryOffsetMean d (p i) - 1)‖ < ε := by
  let B (d : ℝ) (i : ι) := ‖a i‖ * ‖binaryOffsetMean d (p i) - 1‖
  let C := (1 + Real.exp 1)^2 + 1
  have hnear : ∀ᶠ d : ℝ in 𝓝 0, |d| ≤ 1 := by
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) zero_lt_one] with d hd
    simpa only [Real.dist_eq, sub_zero] using (show dist d 0 < 1 from hd).le
  have hbound (d : ℝ) (hd : |d| ≤ 1) (i : ι) : B d i ≤ ‖a i‖ * C :=
    mul_le_mul_of_nonneg_left (binaryOffsetMean_error_bound hd (hp i)) (norm_nonneg _)
  have hlim : Tendsto (fun d ↦ ∑' i, B d i) (𝓝 0) (𝓝 0) := by
    have hb (i : ι) : Tendsto (fun d ↦ B d i) (𝓝 0) (𝓝 0) := by
      have hc : Continuous (fun d ↦ B d i) := by dsimp only [B, binaryOffsetMean]; fun_prop
      have h0 : B 0 i = 0 := by norm_num [B, binaryOffsetMean]
      simpa only [h0] using hc.tendsto (0:ℝ)
    simpa only [tsum_zero] using tendsto_tsum_of_dominated_convergence
      (ha.mul_right C) hb (hnear.mono fun d hd i ↦ by
        have hb0 : 0 ≤ B d i := mul_nonneg (norm_nonneg _) (norm_nonneg _)
        simpa only [Real.norm_of_nonneg hb0] using hbound d hd i)
  intro ε hε
  filter_upwards [hnear, hlim.eventually_lt_const hε] with d hd hsmall m hm
  have hs : Summable (B d) := (ha.mul_right C).of_nonneg_of_le (fun i ↦
    mul_nonneg (norm_nonneg _) (norm_nonneg _)) (hbound d hd)
  have he (i : ι) : ‖m i * a i * (binaryOffsetMean d (p i) - 1)‖ ≤ B d i := by
    rw [norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _) (hm i)) (norm_nonneg _)
  have hnorm := hs.of_nonneg_of_le (fun i ↦ norm_nonneg _) he
  exact (norm_tsum_le_tsum_norm hnorm).trans_lt ((hnorm.tsum_le_tsum he hs).trans_lt hsmall)

set_option quotPrecheck false
attribute [local instance] instIdeleClassMeasurableSpaceSec1 instIdeleClassBorelSpaceSec1
  instIdeleClassT2Sec1 instIdeleClassLocallyCompactSec1 instIdeleClassSecondCountableSec1
  instIdeleClassHaarMeasureSec1
variable {F : Type*} [Field F] [NumberField F]
local notation "C𝔽" => IdeleClassGroup (𝓞 F) F
local notation "C₁" => (ideleClassNorm F).ker
local notation "μ𝔽" => ideleClassTamagawaMeasure F
local notation "m𝔽" => continuousIdeleClassNorm F
local notation "ord(" χ ", " u ")" => MeromorphicOn.divisor (continuedCompletedHeckeL (F := F) χ) univ u
local notation "ext(" τ ", " α ")" => {z : {χ : PontryaginDual C𝔽 // ∀ t, χ (τ t) = 1} × ℂ //
  0 < ord(z.1.val,z.2) ∧ α ≤ |z.2.re-1/2|}
local notation "term(" φ ", " z ")" => (ord((z).val.1.val, (z).val.2) : ℂ) *
  modulatedFourierMellin m𝔽 univ ⟨isProperMap_ideleClassNorm F, ideleClassNorm_ne_one (F := F)⟩
    μ𝔽 (φ : BruhatCompactSupport C𝔽).val
    (ideleClassNormTwist (z).val.1.val ((z).val.2-1/2))

/-- Evaluation on the two actual norm-section offsets. The four equally
weighted input/output pairs give two identity terms and both inverse shifts. -/
theorem binaryOffsetMean_on_normSection (τ : ℝ≥0ˣ →ₜ* C𝔽) (hτ : RightInverse τ (ideleClassNorm F))
    (χ : PontryaginDual C𝔽) (hχ : ∀ t, χ (τ t) = 1) (q : ℝ≥0ˣ) (p : ℂ) :
    binaryOffsetMean (Real.log (q.val : ℝ)) p =
      (2 + ideleClassNormTwist χ p (τ q) + ideleClassNormTwist χ p ((τ q)⁻¹)) / 4 := by
  have hv (y : ℝ≥0ˣ) : ideleClassNormTwist χ p (τ y) =
      Complex.exp ((Real.log (y.val : ℝ) : ℂ) * p) := by
    have hy : 0 < (y.val : ℝ) := NNReal.coe_pos.mpr (Units.zero_lt _)
    change ((χ (τ y) : Circle) : ℂ) * (((ideleClassNorm F (τ y)).val : ℝ) : ℂ)^p = _
    rw [hχ, Circle.coe_one, one_mul, hτ, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne'),
      ← Complex.ofReal_log hy.le]
  rw [← map_inv τ q, hv, hv, Units.val_inv_eq_inv_val, NNReal.coe_inv, Real.log_inv,
    Complex.ofReal_neg, neg_mul]
  unfold binaryOffsetMean
  rw [Complex.exp_neg]
  field_simp [Complex.exp_ne_zero]; ring

/-- The signed error in the center-integrated two-offset Mellin sum goes
to zero uniformly over all exterior cuts, for one fixed compact test. -/
theorem exteriorOffsetPair_uniform (τ : ℝ≥0ˣ →ₜ* C𝔽) (hτ : RightInverse τ (ideleClassNorm F))
    (φ : BruhatCompactSupport C𝔽) :
    ∀ ε > (0:ℝ), ∀ᶠ d : ℝ in 𝓝 0, ∀ t : ℝ,
      ‖∑' z : ext(τ, 0), (if t ≤ |z.val.2.re-1/2| then (1:ℂ) else 0) *
        term(φ,z) * (binaryOffsetMean d (z.val.2-1/2) - 1)‖ < ε := by
  let a (z : ext(τ, 0)) := term(φ,z)
  let p (z : ext(τ, 0)) := z.val.2-1/2
  have hp (z : ext(τ, 0)) : |(p z).re| ≤ 1 := by
    have hb := explicitFormulaCompletedHeckeL_zero_re_mem (F := F) z.val.1.val (s := z.val.2) z.property.1
    simp only [p, Complex.sub_re]
    norm_num
    exact abs_le.mpr ⟨by linarith [hb.1], by linarith [hb.2]⟩
  intro ε hε
  filter_upwards [binaryOffsetMean_uniform_masks a p (widthExteriorZeroTerms_summable τ hτ φ 0).norm hp ε hε]
    with d hd
  intro t
  exact hd _ (fun z ↦ by split_ifs <;> simp)

/-- The cap sum can be tested at a fixed nonzero log displacement. The
four-pair filter is nonzero on every off-line label, so the weighted
translate-test uniqueness theorem still recovers each such label. -/
theorem exteriorZeroSum_of_binaryOffsetArea (τ : ℝ≥0ˣ →ₜ* C𝔽) (hτ : RightInverse τ (ideleClassNorm F))
    {R d : ℝ} (hR : 0 < R) (hd : d ≠ 0)
    (hA : ∀ φ : BruhatCompactSupport C𝔽, (∀ g : C₁, φ.val g = 0) →
      HasSum (fun z : ext(τ, 0) ↦ (((min R |z.val.2.re-1/2| : ℝ) : ℂ) *
        binaryOffsetMean d (z.val.2-1/2)) * term(φ,z)) 0)
    (φ : BruhatCompactSupport C𝔽) {α : ℝ} (hα : 0 < α) :
    HasSum (fun z : ext(τ, α) ↦ term(φ,z)) 0 := by
  have hw := exteriorZeroWeight_eq_zero_of_hasSum τ hτ 0 _ hA
  let _ : IsEmpty (ext(τ, α)) := ⟨fun z ↦ by
    let i : ext(τ, 0) := ⟨z.val, z.property.1, abs_nonneg _⟩
    have hr := hα.trans_le z.property.2
    have hw' : ((min R |z.val.2.re-1/2| : ℝ) : ℂ) * binaryOffsetMean d (z.val.2-1/2) = 0 := hw i
    have ha : (z.val.2-1/2).re ≠ 0 := by
      have h := abs_pos.mp hr
      simpa using h
    exact (mul_ne_zero (Complex.ofReal_ne_zero.mpr (lt_min hR hr).ne')
      (binaryOffsetMean_ne_zero hd ha)) hw'⟩
  exact hasSum_empty

end RiemannMasullo.Chapter12
