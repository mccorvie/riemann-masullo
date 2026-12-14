module

public import RiemannMasullo.AppA_AlgebraicNT.Sec2b
public import RiemannMasullo.AppA_AlgebraicNT.Sec3
public import RiemannMasullo.Ch03_IdelicZeta.Sec1
public import Mathlib.Topology.Algebra.RestrictedProduct.Units
public import RiemannMasullo.AppD_SchwartzBruhat.Sec1a
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Topology.Algebra.ProperAction.Basic
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.MeasureTheory.Covering.OneDim
import Mathlib.MeasureTheory.Measure.Haar.Extension
import Mathlib.Topology.Algebra.Group.OpenMapping
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.IsUniformGroup.Basic
import Mathlib.Topology.Algebra.ProperAction.CompactlyGenerated
import Mathlib.Topology.Covering.Quotient
import RiemannMasullo.ForMathlib.Analysis.SpecialFunctions.Pow.Integral
import RiemannMasullo.ForMathlib.NumberTheory.NumberField.Completion.FinitePlace
import RiemannMasullo.ForMathlib.Topology.Algebra.OpenSubgroup

/-!
# Maximal averages on the real line and D-sequences

Masullo, §§A.5.1–A.5.2, pp. 681–698.
-/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped BigOperators ENNReal NNReal Pointwise

namespace RiemannMasullo

/-- Paper: (A.5.1.1), p. 681. Centered averages of a continuous real-valued function
converge to its value as the radius decreases to zero. -/
theorem tendsto_centeredAverage_of_continuous {f : ℝ → ℝ} (hf : Continuous f) (x : ℝ) :
    Tendsto (fun r : ℝ ↦ (2 * r)⁻¹ * ∫ y in x - r..x + r, f y)
      (𝓝[>] 0) (𝓝 (f x)) := by
  have hradius : Tendsto (fun r : ℝ ↦ r) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id'.2 nhdsWithin_le_nhds
  have hleft : Tendsto (fun r : ℝ ↦ x - r) (𝓝[>] 0) (𝓝 x) := by
    simpa using (tendsto_const_nhds (x := x)).sub hradius
  have hright : Tendsto (fun r : ℝ ↦ x + r) (𝓝[>] 0) (𝓝 x) := by
    simpa using (tendsto_const_nhds (x := x)).add hradius
  have herror := intervalIntegral.integral_sub_linear_isLittleO_of_tendsto_ae
    (l' := 𝓝 x) hf.aestronglyMeasurable.stronglyMeasurableAtFilter
    (hf.continuousAt.tendsto.mono_left inf_le_left) hleft hright
  have hlength (r : ℝ) : x + r - (x - r) = 2 * r := by ring
  have hquot :
      Tendsto (fun r : ℝ ↦ ((∫ y in x - r..x + r, f y) - (2 * r) * f x) / (2 * r))
        (𝓝[>] 0) (𝓝 0) := by
    simpa only [Pi.sub_apply, hlength, smul_eq_mul] using herror.tendsto_div_nhds_zero
  have hlim := hquot.add (tendsto_const_nhds (x := f x))
  rw [zero_add] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with r hr
  have hne : 2 * r ≠ 0 := mul_ne_zero two_ne_zero (ne_of_gt (mem_Ioi.mp hr))
  rw [sub_div, mul_comm (2 * r) (f x), mul_div_cancel_right₀ _ hne, sub_add_cancel,
    div_eq_mul_inv, mul_comm]

/-- Paper: (A.5.1.2), p. 681. The centered maximal function takes the supremum of
the averages of the absolute value over intervals of all positive radii, allowing infinity. -/
def realCenteredMaximal (f : ℝ → ℂ) (x : ℝ) : ℝ≥0∞ :=
  ⨆ r : Ioi (0 : ℝ), (ENNReal.ofReal (2 * (r : ℝ)))⁻¹ *
    ∫⁻ y in Ioc (x - (r : ℝ)) (x + (r : ℝ)), ‖f y‖ₑ

/-- Paper: (A.5.1.2), p. 681. The centered maximal function of a constant
is its absolute value at every point. -/
theorem realCenteredMaximal_const (c : ℂ) (x : ℝ) :
    realCenteredMaximal (fun _ ↦ c) x = ‖c‖ₑ := by
  -- Each average of the constant `‖c‖ₑ` over an interval of length `2r` is `‖c‖ₑ`.
  have h : ∀ r : Ioi (0 : ℝ), (ENNReal.ofReal (2 * (r : ℝ)))⁻¹ *
      ∫⁻ _ in Ioc (x - (r : ℝ)) (x + (r : ℝ)), ‖c‖ₑ = ‖c‖ₑ := by
    rintro ⟨r, hr⟩
    have hr' : (0 : ℝ) < r := hr
    rw [setLIntegral_const, Real.volume_Ioc, show x + r - (x - r) = 2 * r by ring,
      mul_comm, mul_assoc, ENNReal.mul_inv_cancel (by simp [hr']) ENNReal.ofReal_ne_top, mul_one]
  simp only [realCenteredMaximal, h, ciSup_const]

/-- Paper: Theorem A.5.1.1(1), p. 681. The unrestricted maximal function of a
locally integrable function is measurable. -/
theorem realCenteredMaximal_measurable {f : ℝ → ℂ}
    (hlocal : LocallyIntegrable f volume) :
    Measurable (realCenteredMaximal f) := by
  have hint (a b : ℝ) : IntervalIntegrable (fun y ↦ ‖f y‖) volume a b :=
    (IntegrableOn.intervalIntegrable
      (hlocal.integrableOn_isCompact (k := uIcc a b) isCompact_uIcc)).norm
  have hprimitive := intervalIntegral.continuous_primitive hint 0
  apply LowerSemicontinuous.measurable
  unfold realCenteredMaximal
  apply lowerSemicontinuous_iSup
  intro r
  apply Continuous.lowerSemicontinuous
  have hr : 0 < (r : ℝ) := r.property
  have havg : Continuous (fun x : ℝ ↦ ∫ y in x - (r : ℝ)..x + (r : ℝ), ‖f y‖) := by
    have hright : Continuous (fun x : ℝ ↦ x + (r : ℝ)) := continuous_id.add continuous_const
    have hleft : Continuous (fun x : ℝ ↦ x - (r : ℝ)) := continuous_id.sub continuous_const
    convert (hprimitive.comp hright).sub (hprimitive.comp hleft) using 1
    ext x
    exact (intervalIntegral.integral_interval_sub_left (hint 0 _) (hint 0 _)).symm
  have hlintegral (x : ℝ) :
      (∫⁻ y in Ioc (x - (r : ℝ)) (x + (r : ℝ)), ‖f y‖ₑ) =
        ENNReal.ofReal (∫ y in x - (r : ℝ)..x + (r : ℝ), ‖f y‖) := by
    have hab : x - (r : ℝ) ≤ x + (r : ℝ) := by linarith
    rw [intervalIntegral.integral_of_le hab,
      ofReal_integral_eq_lintegral_ofReal (hint _ _).1 (Eventually.of_forall fun y ↦ norm_nonneg _)]
    simp only [ofReal_norm]
  simp only [hlintegral]
  exact (ENNReal.continuous_const_mul (by simp [hr])).comp (ENNReal.continuous_ofReal.comp havg)

/-- Paper: Theorem A.5.1.1(1), p. 681. The bounded-radius maximal function
takes the supremum over positive radii at most R. -/
def realCenteredMaximalWithin (R : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℝ≥0∞ :=
  ⨆ r : Ioc (0 : ℝ) R, (ENNReal.ofReal (2 * (r : ℝ)))⁻¹ *
    ∫⁻ y in Ioc (x - (r : ℝ)) (x + (r : ℝ)), ‖f y‖ₑ

/-- Paper: Theorem A.5.1.1(1), p. 681. For a positive radius bound the maximal
function of a constant has the same value as its absolute value. -/
theorem realCenteredMaximalWithin_const {R : ℝ} (hR : 0 < R) (c : ℂ) (x : ℝ) :
    realCenteredMaximalWithin R (fun _ ↦ c) x = ‖c‖ₑ := by
  have : Nonempty (Ioc (0 : ℝ) R) := ⟨⟨R, hR, le_rfl⟩⟩
  have h : ∀ r : Ioc (0 : ℝ) R, (ENNReal.ofReal (2 * (r : ℝ)))⁻¹ *
      ∫⁻ _ in Ioc (x - (r : ℝ)) (x + (r : ℝ)), ‖c‖ₑ = ‖c‖ₑ := by
    rintro ⟨r, hr, _⟩
    rw [setLIntegral_const, Real.volume_Ioc, show x + r - (x - r) = 2 * r by ring,
      mul_comm, mul_assoc, ENNReal.mul_inv_cancel (by simp [hr]) ENNReal.ofReal_ne_top, mul_one]
  exact (iSup_congr h).trans ciSup_const

/-- The bounded-radius centered maximal function of a locally integrable function is measurable. -/
private theorem realCenteredMaximalWithin_locallyIntegrable_measurable {f : ℝ → ℂ}
    (hf : LocallyIntegrable f volume) (R : ℝ) :
    Measurable (realCenteredMaximalWithin R f) := by
  have hint (a b : ℝ) : IntervalIntegrable (fun y ↦ ‖f y‖) volume a b :=
    (IntegrableOn.intervalIntegrable
      (hf.integrableOn_isCompact (k := uIcc a b) isCompact_uIcc)).norm
  have hprimitive := intervalIntegral.continuous_primitive hint 0
  apply LowerSemicontinuous.measurable
  change LowerSemicontinuous (fun x ↦ ⨆ r : Ioc (0 : ℝ) R,
    (ENNReal.ofReal (2 * (r : ℝ)))⁻¹ * ∫⁻ y in Ioc (x - (r : ℝ)) (x + (r : ℝ)), ‖f y‖ₑ)
  apply lowerSemicontinuous_iSup
  intro r
  apply Continuous.lowerSemicontinuous
  have hr : 0 < (r : ℝ) := r.property.1
  have havg : Continuous (fun x : ℝ ↦ ∫ y in x - (r : ℝ)..x + (r : ℝ), ‖f y‖) := by
    have hright : Continuous (fun x : ℝ ↦ x + (r : ℝ)) := continuous_id.add continuous_const
    have hleft : Continuous (fun x : ℝ ↦ x - (r : ℝ)) := continuous_id.sub continuous_const
    convert (hprimitive.comp hright).sub (hprimitive.comp hleft) using 1
    ext x
    exact (intervalIntegral.integral_interval_sub_left (hint 0 _) (hint 0 _)).symm
  have hlintegral (x : ℝ) :
      (∫⁻ y in Ioc (x - (r : ℝ)) (x + (r : ℝ)), ‖f y‖ₑ) =
        ENNReal.ofReal (∫ y in x - (r : ℝ)..x + (r : ℝ), ‖f y‖) := by
    have hab : x - (r : ℝ) ≤ x + (r : ℝ) := by linarith
    rw [intervalIntegral.integral_of_le hab,
      ofReal_integral_eq_lintegral_ofReal (hint _ _).1 (Eventually.of_forall fun y ↦ norm_nonneg _)]
    simp only [ofReal_norm]
  simp only [hlintegral]
  exact (ENNReal.continuous_const_mul (by simp [hr])).comp (ENNReal.continuous_ofReal.comp havg)

/-- Weak (1, 1) estimate with constant 3 for the centered maximal function on `ℝ`, stated directly
in terms of the Lebesgue integral of `‖g ·‖ₑ`. -/
private theorem realCenteredMaximalWithin_locallyIntegrable_weak_one {g : ℝ → ℂ}
    (hfin : (∫⁻ x, ‖g x‖ₑ) ≠ ∞) {a : ℝ} (ha : 0 < a) :
    volume {x | ENNReal.ofReal a < realCenteredMaximal g x} ≤
      ENNReal.ofReal (3 / a) * ∫⁻ x, ‖g x‖ₑ := by
  classical
  let ν := (volume : Measure ℝ).withDensity (fun x ↦ ‖g x‖ₑ)
  have hnorm : ν univ = ∫⁻ x, ‖g x‖ₑ := by
    dsimp only [ν]
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have htotal : ν univ ≠ ∞ := hnorm ▸ hfin
  let interval (p : ℝ × ℝ) := Ioc (p.1 - p.2) (p.1 + p.2)
  let enlarged (p : ℝ × ℝ) := Icc (p.1 - 3 * p.2) (p.1 + 3 * p.2)
  let good : Set (ℝ × ℝ) := {p | 0 < p.2 ∧ ENNReal.ofReal (a * (2 * p.2)) < ν (interval p)}
  have hbounded (p : ℝ × ℝ) (hp : p ∈ good) : p.2 ≤ (ν univ).toReal / a := by
    have hpos := hp.1
    have hle := ENNReal.toReal_mono htotal (hp.2.le.trans (measure_mono (subset_univ _)))
    rw [ENNReal.toReal_ofReal (by positivity : 0 ≤ a * (2 * p.2))] at hle
    rw [le_div_iff₀ ha]
    nlinarith [mul_nonneg ha.le hpos.le]
  obtain ⟨u, hug, hdisjoint, hintersects⟩ :=
    Vitali.exists_disjoint_subfamily_covering_enlargement interval good Prod.snd 2
      one_lt_two (fun p hp ↦ hp.1.le) ((ν univ).toReal / a) hbounded
      (fun p hp ↦ ⟨p.1, by
        change p.1 - p.2 < p.1 ∧ p.1 ≤ p.1 + p.2
        have := hp.1
        constructor <;> linarith⟩)
  have : Countable u := hdisjoint.countable_of_nonempty_interior (fun p hp ↦ by
    dsimp only [interval]
    rw [interior_Ioc]
    exact nonempty_Ioo.mpr (by linarith [(hug hp).1]))
  have hcover : {x | ENNReal.ofReal a < realCenteredMaximal g x} ⊆
      ⋃ p : u, enlarged p.val := by
    intro x hx
    obtain ⟨r, hr⟩ := lt_iSup_iff.mp (show ENNReal.ofReal a < realCenteredMaximal g x from hx)
    have hgood : (x, (r : ℝ)) ∈ good := by
      refine ⟨r.property, ?_⟩
      dsimp only [ν, interval, Prod.fst, Prod.snd]
      rw [withDensity_apply _ measurableSet_Ioc, ENNReal.ofReal_mul ha.le]
      exact ENNReal.mul_lt_of_lt_div (by rwa [ENNReal.div_eq_inv_mul])
    obtain ⟨p, hp, ⟨y, hy₁, hy₂⟩, hrad⟩ := hintersects (x, (r : ℝ)) hgood
    apply mem_iUnion.mpr
    refine ⟨⟨p, hp⟩, ?_⟩
    change x - (r : ℝ) < y ∧ y ≤ x + (r : ℝ) at hy₁
    change p.1 - p.2 < y ∧ y ≤ p.1 + p.2 at hy₂
    change (r : ℝ) ≤ 2 * p.2 at hrad
    change p.1 - 3 * p.2 ≤ x ∧ x ≤ p.1 + 3 * p.2
    constructor <;> linarith [hy₁.1, hy₁.2, hy₂.1, hy₂.2]
  have henlarged (p : u) :
      volume (enlarged p.val) ≤ ENNReal.ofReal (3 / a) * ν (interval p.val) := by
    have hlength : p.val.1 + 3 * p.val.2 - (p.val.1 - 3 * p.val.2) =
        (3 / a) * (a * (2 * p.val.2)) := by
      rw [← mul_assoc, div_mul_cancel₀ _ ha.ne']
      ring
    dsimp only [enlarged]
    rw [Real.volume_Icc, hlength, ENNReal.ofReal_mul (by positivity)]
    gcongr
    exact (hug p.property).2.le
  have hsum : (∑' p : u, ν (interval p.val)) ≤ ν univ := by
    rw [← measure_iUnion (hdisjoint.on_injective Subtype.val_injective Subtype.property)
      (fun _ ↦ measurableSet_Ioc)]
    exact measure_mono (subset_univ _)
  calc
    _ ≤ volume (⋃ p : u, enlarged p.val) := measure_mono hcover
    _ ≤ ∑' p : u, volume (enlarged p.val) := measure_iUnion_le _
    _ ≤ ∑' p : u, ENNReal.ofReal (3 / a) * ν (interval p.val) := tsum_le_tsum henlarged
    _ ≤ _ := by
      rw [ENNReal.tsum_mul_left, ← hnorm]
      gcongr

/-- Splitting a finite-mass measurable input at height `y / 2` bounds the superlevel set `{M g > y}`
by `(6 / y)` times the tail `L¹` integral above `y / 2`. -/
private theorem realCenteredMaximalWithin_locallyIntegrable_tail {g : ℝ → ℂ}
    (hg : Measurable g) (hfin : (∫⁻ x, ‖g x‖ₑ) ≠ ∞) {y : ℝ} (hy : 0 < y) :
    volume {x | ENNReal.ofReal y < realCenteredMaximal g x} ≤
      ENNReal.ofReal (6 / y) * ∫⁻ x in {x | y / 2 < ‖g x‖}, ‖g x‖ₑ := by
  let s : Set ℝ := {x | y / 2 < ‖g x‖}
  let g₁ := s.indicator g
  have hs : MeasurableSet s := measurableSet_lt measurable_const hg.norm
  have hnorm_le (x : ℝ) : ‖g₁ x‖ₑ ≤ ‖g x‖ₑ := by
    by_cases hx : x ∈ s <;> simp [g₁, hx]
  have hg₁_fin : (∫⁻ x, ‖g₁ x‖ₑ) ≠ ∞ :=
    ((lintegral_mono hnorm_le).trans_lt hfin.lt_top).ne
  have hsplit (x : ℝ) : ‖g x‖ₑ ≤ ‖g₁ x‖ₑ + ENNReal.ofReal (y / 2) := by
    by_cases hx : x ∈ s
    · simp [g₁, hx]
    · simp only [g₁, indicator_of_notMem hx, eNorm_zero, zero_add]
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (le_of_not_gt hx)
  have hmax (x : ℝ) :
      realCenteredMaximal g x ≤ realCenteredMaximal g₁ x + ENNReal.ofReal (y / 2) := by
    refine iSup_le fun r ↦ ?_
    let I := Ioc (x - (r : ℝ)) (x + (r : ℝ))
    let len := ENNReal.ofReal (2 * (r : ℝ))
    have hr : 0 < (r : ℝ) := r.property
    have hlen : volume I = len := by
      dsimp only [I, len]
      rw [Real.volume_Ioc, show x + (r : ℝ) - (x - (r : ℝ)) = 2 * r by ring]
    change len⁻¹ * (∫⁻ z in I, ‖g z‖ₑ) ≤ _
    calc
      _ ≤ len⁻¹ * (∫⁻ z in I, ‖g₁ z‖ₑ + ENNReal.ofReal (y / 2)) := by
        gcongr
        exact hsplit _
      _ = len⁻¹ * (∫⁻ z in I, ‖g₁ z‖ₑ) + ENNReal.ofReal (y / 2) := by
        rw [lintegral_add_right _ measurable_const, setLIntegral_const, hlen, mul_add,
          mul_left_comm len⁻¹, ENNReal.inv_mul_cancel (by simp [hr]) ENNReal.ofReal_ne_top,
          mul_one]
      _ ≤ _ := by
        gcongr
        exact le_iSup (fun r : Ioi (0 : ℝ) ↦ (ENNReal.ofReal (2 * (r : ℝ)))⁻¹ *
          ∫⁻ z in Ioc (x - (r : ℝ)) (x + (r : ℝ)), ‖g₁ z‖ₑ) r
  have hsub : {x | ENNReal.ofReal y < realCenteredMaximal g x} ⊆
      {x | ENNReal.ofReal (y / 2) < realCenteredMaximal g₁ x} := by
    intro x hx
    change ENNReal.ofReal y < realCenteredMaximal g x at hx
    have hy' : ENNReal.ofReal y = ENNReal.ofReal (y / 2) + ENNReal.ofReal (y / 2) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
    rw [hy'] at hx
    exact lt_of_not_ge fun h ↦
      (hx.trans_le ((hmax x).trans (add_le_add_left h (ENNReal.ofReal (y / 2))))).false
  refine (measure_mono hsub).trans ?_
  have hweak := realCenteredMaximalWithin_locallyIntegrable_weak_one hg₁_fin (half_pos hy)
  have hconst : (3 : ℝ) / (y / 2) = 6 / y := by ring
  have hind : (fun x ↦ ‖g₁ x‖ₑ) = s.indicator (fun x ↦ ‖g x‖ₑ) :=
    funext fun x ↦ eNorm_indicator_eq_indicator_eNorm g x
  rwa [hconst, hind, lintegral_indicator hs] at hweak

/-- Tonelli's theorem evaluates the integrated tail bound above height `2` as `6` times the
`L log⁺ L` integral. -/
private theorem realCenteredMaximalWithin_locallyIntegrable_tonelli {g : ℝ → ℂ}
    (hg : Measurable g) :
    (∫⁻ y in Ioi (2 : ℝ), ENNReal.ofReal (6 / y) * ∫⁻ x in {x | y / 2 < ‖g x‖}, ‖g x‖ₑ) =
      ENNReal.ofReal 6 * ∫⁻ x, ENNReal.ofReal (‖g x‖ * max 0 (Real.log ‖g x‖)) := by
  let F : ℝ × ℝ → ℝ≥0∞ := fun p ↦
    if p.1 / 2 < ‖g p.2‖ then ‖g p.2‖ₑ * ENNReal.ofReal p.1⁻¹ else 0
  have hF : Measurable F :=
    Measurable.ite (measurableSet_lt (measurable_fst.div_const 2) (hg.comp measurable_snd).norm)
      ((hg.comp measurable_snd).eNorm.mul (ENNReal.measurable_ofReal.comp measurable_fst.inv))
      measurable_const
  have hlhs :
      (∫⁻ y in Ioi (2 : ℝ), ENNReal.ofReal (6 / y) * ∫⁻ x in {x | y / 2 < ‖g x‖}, ‖g x‖ₑ) =
        ENNReal.ofReal 6 * ∫⁻ y in Ioi (2 : ℝ), ∫⁻ x, F (y, x) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
    have hs : MeasurableSet {x | y / 2 < ‖g x‖} := measurableSet_lt measurable_const hg.norm
    rw [div_eq_mul_inv, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 6), mul_assoc]
    congr 1
    rw [← lintegral_indicator hs, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun x ↦ ?_
    dsimp only [F]
    by_cases hx : y / 2 < ‖g x‖
    · simp [hx, mul_comm]
    · simp [hx]
  rw [hlhs, lintegral_lintegral_swap hF.aemeasurable]
  congr 1
  refine lintegral_congr fun x ↦ ?_
  have hinner : (∫⁻ y in Ioi (2 : ℝ), F (y, x)) =
      ‖g x‖ₑ * ∫⁻ y in Ioo (2 : ℝ) (2 * ‖g x‖), ENNReal.ofReal y⁻¹ := by
    have hrewrite : (fun y ↦ F (y, x)) = fun y ↦
        ‖g x‖ₑ * (Iio (2 * ‖g x‖)).indicator (fun y ↦ ENNReal.ofReal y⁻¹) y := by
      funext y
      dsimp only [F]
      have hiff : y / 2 < ‖g x‖ ↔ y ∈ Iio (2 * ‖g x‖) := by
        change y / 2 < ‖g x‖ ↔ y < 2 * ‖g x‖
        rw [div_lt_iff₀ two_pos, mul_comm]
      by_cases hy : y / 2 < ‖g x‖
      · simp [hy, hiff.mp hy]
      · simp [hy, mt hiff.mpr hy]
    rw [hrewrite, lintegral_const_mul' _ _ eNorm_ne_top, lintegral_indicator measurableSet_Iio,
      Measure.restrict_restrict measurableSet_Iio, inter_comm, Ioi_inter_Iio]
  rw [hinner]
  rcases le_or_gt ‖g x‖ 1 with hx | hx
  · rw [Ioo_eq_empty_of_le (by linarith), Measure.restrict_empty, lintegral_zero_measure, mul_zero,
      max_eq_left (Real.log_nonpos (norm_nonneg _) hx), mul_zero, ENNReal.ofReal_zero]
  · have h2 : (2 : ℝ) < 2 * ‖g x‖ := by linarith
    have hint : IntervalIntegrable (fun y : ℝ ↦ y⁻¹) volume 2 (2 * ‖g x‖) := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le h2.le]
      exact continuousOn_id.inv₀ fun y hy ↦ (by linarith [hy.1] : (0 : ℝ) < y).ne'
    have hnonneg : ∀ᵐ y ∂volume.restrict (Ioc (2 : ℝ) (2 * ‖g x‖)), (0 : ℝ) ≤ y⁻¹ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      exact inv_nonneg.mpr (by linarith [hy.1])
    have hlog_eq : (∫⁻ y in Ioo (2 : ℝ) (2 * ‖g x‖), ENNReal.ofReal y⁻¹) =
        ENNReal.ofReal (Real.log ‖g x‖) := by
      rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,
        ← ofReal_integral_eq_lintegral_ofReal hint.1 hnonneg,
        ← intervalIntegral.integral_of_le h2.le,
        integral_inv_of_pos two_pos (by linarith),
        mul_div_cancel_left₀ _ two_ne_zero]
    rw [hlog_eq, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _),
      max_eq_right (Real.log_nonneg hx.le)]

/-- Paper: Theorem A.5.1.1(1), p. 681. Local logarithmic integrability gives
local integrability of the extended-valued bounded-radius maximal function. -/
theorem realCenteredMaximalWithin_locallyIntegrable {f : ℝ → ℂ}
    (hf : LocallyIntegrable f volume)
    (hlog : LocallyIntegrable (fun x ↦ ‖f x‖ * max 0 (Real.log ‖f x‖)) volume)
    {R : ℝ} (hR : 0 < R) : LocallyIntegrable (realCenteredMaximalWithin R f) volume := by
  have _ := hR
  have hM : Measurable (realCenteredMaximalWithin R f) :=
    realCenteredMaximalWithin_locallyIntegrable_measurable hf R
  rw [locallyIntegrable_iff]
  intro K hK
  refine ⟨hM.aestronglyMeasurable, ?_⟩
  change (∫⁻ x in K, realCenteredMaximalWithin R f x) < ∞
  obtain ⟨r₀, hr₀⟩ := hK.isBounded.subset_closedBall (0 : ℝ)
  let r : ℝ := max r₀ 1
  let I : Set ℝ := Icc (-r) r
  let J : Set ℝ := Icc (-r - R) (r + R)
  have hKI : K ⊆ I := by
    refine hr₀.trans ?_
    rw [Real.closedBall_eq_Icc, zero_sub, zero_add]
    exact Icc_subset_Icc (neg_le_neg (le_max_left r₀ 1)) (le_max_left r₀ 1)
  refine (lintegral_mono_set hKI).trans_lt ?_
  let h : ℝ → ℂ := J.indicator f
  have hh : Integrable h volume :=
    (hf.integrableOn_isCompact (k := J) isCompact_Icc).integrable_indicator measurableSet_Icc
  obtain ⟨g, hgm, hhg⟩ := hh.aestronglyMeasurable.aemeasurable
  have hg_fin : (∫⁻ x, ‖g x‖ₑ) ≠ ∞ := (hh.congr hhg).hasFiniteIntegral.ne
  have hle : ∀ x ∈ I, realCenteredMaximalWithin R f x ≤ realCenteredMaximal g x := by
    intro x hx
    refine iSup_le fun t ↦ ?_
    have ht₀ : 0 < (t : ℝ) := t.property.1
    have htR : (t : ℝ) ≤ R := t.property.2
    have hsub : Ioc (x - (t : ℝ)) (x + (t : ℝ)) ⊆ J := fun y hy ↦
      ⟨by linarith [hx.1, hy.1], by linarith [hx.2, hy.2]⟩
    have heq : (∫⁻ y in Ioc (x - (t : ℝ)) (x + (t : ℝ)), ‖f y‖ₑ) =
        ∫⁻ y in Ioc (x - (t : ℝ)) (x + (t : ℝ)), ‖g y‖ₑ := by
      have hfh : (∫⁻ y in Ioc (x - (t : ℝ)) (x + (t : ℝ)), ‖f y‖ₑ) =
          ∫⁻ y in Ioc (x - (t : ℝ)) (x + (t : ℝ)), ‖h y‖ₑ := by
        refine setLIntegral_congr_fun measurableSet_Ioc fun y hy ↦ ?_
        simp [h, indicator_of_mem (hsub hy)]
      rw [hfh]
      have hhg' : h =ᵐ[volume.restrict (Ioc (x - (t : ℝ)) (x + (t : ℝ)))] g :=
        ae_mono Measure.restrict_le_self hhg
      exact lintegral_congr_ae (hhg'.fun_comp (fun z : ℂ ↦ ‖z‖ₑ))
    rw [heq]
    exact le_iSup (fun r : Ioi (0 : ℝ) ↦ (ENNReal.ofReal (2 * (r : ℝ)))⁻¹ *
      ∫⁻ y in Ioc (x - (r : ℝ)) (x + (r : ℝ)), ‖g y‖ₑ) ⟨(t : ℝ), ht₀⟩
  have hlayer : (∫⁻ x in I, realCenteredMaximalWithin R f x) =
      ∫⁻ y in Ioi (0 : ℝ),
        (volume.restrict I) {x | ENNReal.ofReal y < realCenteredMaximalWithin R f x} := by
    have h1 := lintegral_ennreal_rpow_eq_lintegral_meas_lt_mul (volume.restrict I)
      hM.aemeasurable zero_lt_one
    simpa [ENNReal.rpow_one] using h1
  rw [hlayer, ← Ioc_union_Ioi_eq_Ioi zero_le_two,
    lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same]
  refine ENNReal.add_lt_top.mpr ⟨?_, ?_⟩
  · calc
      _ ≤ ∫⁻ _ in Ioc (0 : ℝ) 2, volume I := by
        refine setLIntegral_mono' measurableSet_Ioc fun y _ ↦ ?_
        exact (measure_mono (subset_univ _)).trans_eq (Measure.restrict_apply_univ I)
      _ < ∞ := by
        rw [setLIntegral_const]
        exact ENNReal.mul_lt_top isCompact_Icc.measure_lt_top (by simp [Real.volume_Ioc])
  · have hlog_g : (∫⁻ x, ENNReal.ofReal (‖g x‖ * max 0 (Real.log ‖g x‖))) < ∞ := by
      have hcongr : (fun x ↦ ENNReal.ofReal (‖g x‖ * max 0 (Real.log ‖g x‖))) =ᵐ[volume]
          (fun x ↦ ENNReal.ofReal (‖h x‖ * max 0 (Real.log ‖h x‖))) :=
        hhg.symm.fun_comp fun z : ℂ ↦ ENNReal.ofReal (‖z‖ * max 0 (Real.log ‖z‖))
      rw [lintegral_congr_ae hcongr]
      have hind : (fun x ↦ ENNReal.ofReal (‖h x‖ * max 0 (Real.log ‖h x‖))) =
          J.indicator (fun x ↦ ENNReal.ofReal (‖f x‖ * max 0 (Real.log ‖f x‖))) := by
        funext x
        by_cases hx : x ∈ J <;> simp [h, hx]
      rw [hind, lintegral_indicator measurableSet_Icc]
      have hfin := (hlog.integrableOn_isCompact (k := J) isCompact_Icc).hasFiniteIntegral
      refine lt_of_eq_of_lt ?_ hfin
      refine lintegral_congr fun x ↦ ?_
      exact (Real.eNorm_eq_ofReal (mul_nonneg (norm_nonneg _) (le_max_left _ _))).symm
    calc
      _ ≤ ∫⁻ y in Ioi (2 : ℝ), ENNReal.ofReal (6 / y) * ∫⁻ x in {x | y / 2 < ‖g x‖}, ‖g x‖ₑ := by
        refine setLIntegral_mono' measurableSet_Ioi fun y hy ↦ ?_
        have hy₀ : 0 < y := lt_trans two_pos hy
        rw [Measure.restrict_apply (measurableSet_lt measurable_const hM)]
        refine (measure_mono fun x hx ↦ ?_).trans
          (realCenteredMaximalWithin_locallyIntegrable_tail hgm hg_fin hy₀)
        exact (show ENNReal.ofReal y < realCenteredMaximalWithin R f x from hx.1).trans_le
          (hle x hx.2)
      _ = ENNReal.ofReal 6 * ∫⁻ x, ENNReal.ofReal (‖g x‖ * max 0 (Real.log ‖g x‖)) :=
        realCenteredMaximalWithin_locallyIntegrable_tonelli hgm
      _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hlog_g

/-- Paper: Theorem A.5.1.1(1), p. 681. Under the local logarithmic integrability
hypothesis the maximal function with any positive finite radius bound is finite almost everywhere. -/
theorem ae_realCenteredMaximalWithin_lt_top {f : ℝ → ℂ} (hf : LocallyIntegrable f volume)
    (hlog : LocallyIntegrable (fun x ↦ ‖f x‖ * max 0 (Real.log ‖f x‖)) volume)
    {R : ℝ} (hR : 0 < R) : ∀ᵐ x ∂volume, realCenteredMaximalWithin R f x < ∞ := by
  obtain ⟨u, hu_open, hu_univ, hu_int⟩ :=
    (realCenteredMaximalWithin_locallyIntegrable hf hlog hR).exists_nat_integrableOn
  have h : ∀ᵐ x ∂volume, ∀ n, x ∈ u n → realCenteredMaximalWithin R f x < ∞ :=
    ae_all_iff.mpr fun n ↦ (ae_restrict_iff' (hu_open n).measurableSet).mp
      (ae_lt_top' (hu_int n).aestronglyMeasurable.eNorm (hu_int n).hasFiniteIntegral.ne)
  filter_upwards [h] with x hx
  obtain ⟨n, hn⟩ := mem_iUnion.mp (hu_univ.symm ▸ mem_univ x)
  exact hx n hn

/-- Paper: Theorem A.5.1.1(1), p. 681. The unrestricted maximal function is finite
almost everywhere for a globally integrable input. -/
theorem ae_realCenteredMaximal_lt_top {f : ℝ → ℂ} (hf : Integrable f volume) :
    ∀ᵐ x ∂volume, realCenteredMaximal f x < ∞ := by
  have hnorm_loc : LocallyIntegrable (fun y ↦ ‖f y‖) volume := hf.norm.locallyIntegrable
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average volume hnorm_loc 1] with x hx
  have h := hx (fun _ : ℝ ↦ x) id tendsto_id (by
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with r hr
    have hr' : 0 < r := hr
    simp [Metric.mem_closedBall, hr'.le])
  have havg : Tendsto (fun r : ℝ ↦ (2 * r)⁻¹ * ∫ y in Ioc (x - r) (x + r), ‖f y‖)
      (𝓝[>] 0) (𝓝 ‖f x‖) := by
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with r hr
    have hr' : 0 < r := hr
    simp only [id_eq]
    rw [average_eq, measureReal_def, Measure.restrict_apply_univ, Real.volume_closedBall,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * r), Real.closedBall_eq_Icc, smul_eq_mul,
      integral_Icc_eq_integral_Ioc]
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      (2 * r)⁻¹ * ∫ y in Ioc (x - r) (x + r), ‖f y‖ < ‖f x‖ + 1 :=
    havg.eventually (Iio_mem_nhds (by linarith))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hδ_lt⟩ := hev
  let B : ℝ≥0∞ := max (ENNReal.ofReal (‖f x‖ + 1)) ((ENNReal.ofReal (2 * δ))⁻¹ * ∫⁻ y, ‖f y‖ₑ)
  have hB : B < ∞ := by
    refine max_lt ENNReal.ofReal_lt_top (ENNReal.mul_lt_top ?_ hf.hasFiniteIntegral)
    exact ENNReal.inv_lt_top.mpr (by simp [hδ])
  refine lt_of_le_of_lt ?_ hB
  unfold realCenteredMaximal
  refine iSup_le fun ⟨r, hr⟩ ↦ ?_
  have hr' : 0 < r := hr
  by_cases hlt : r < δ
  · refine le_trans ?_ (le_max_left _ _)
    have hball : dist r 0 < δ := by rwa [Real.dist_eq, sub_zero, abs_of_pos hr']
    have hbound := (hδ_lt hball hr').le
    have hint : IntegrableOn (fun y ↦ ‖f y‖) (Ioc (x - r) (x + r)) volume :=
      hf.norm.integrableOn
    simp_rw [← ofReal_norm]
    rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ norm_nonneg _),
      ← ENNReal.ofReal_inv_of_pos (by positivity : 0 < 2 * r),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ (2 * r)⁻¹)]
    exact ENNReal.ofReal_le_ofReal hbound
  · refine le_trans ?_ (le_max_right _ _)
    have hle : δ ≤ r := le_of_not_gt hlt
    have hinv : (ENNReal.ofReal (2 * r))⁻¹ ≤ (ENNReal.ofReal (2 * δ))⁻¹ := by
      gcongr
    exact mul_le_mul' hinv (setLIntegral_le_lintegral _ _)

/-- Paper: Theorem A.5.1.1(2), p. 681. The level set of the centered maximal function
has measure at most three times the L¹ norm divided by the positive level. -/
theorem realCenteredMaximal_weak_one {f : ℝ → ℂ} (hf : AEMeasurable f volume)
    (h₁ : Integrable f volume) {a : ℝ} (ha : 0 < a) :
    volume {x | ENNReal.ofReal a < realCenteredMaximal f x} ≤
      ENNReal.ofReal (3 / a) * eLpNorm f 1 volume := by
  classical
  let ν := (volume : Measure ℝ).withDensity (fun x ↦ ‖f x‖ₑ)
  have hnorm : ν univ = eLpNorm f 1 volume := by
    dsimp only [ν]
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable]
  have htotal : ν univ ≠ ∞ :=
    hnorm ▸ (memLp_one_iff_integrable.mpr h₁).eLpNorm_lt_top.ne
  let interval (p : ℝ × ℝ) := Ioc (p.1 - p.2) (p.1 + p.2)
  let enlarged (p : ℝ × ℝ) := Icc (p.1 - 3 * p.2) (p.1 + 3 * p.2)
  let good : Set (ℝ × ℝ) := {p | 0 < p.2 ∧ ENNReal.ofReal (a * (2 * p.2)) < ν (interval p)}
  have hbounded (p : ℝ × ℝ) (hp : p ∈ good) : p.2 ≤ (ν univ).toReal / a := by
    have hpos := hp.1
    have hle := ENNReal.toReal_mono htotal (hp.2.le.trans (measure_mono (subset_univ _)))
    rw [ENNReal.toReal_ofReal (by positivity : 0 ≤ a * (2 * p.2))] at hle
    rw [le_div_iff₀ ha]
    nlinarith [mul_nonneg ha.le hpos.le]
  obtain ⟨u, hug, hdisjoint, hintersects⟩ :=
    Vitali.exists_disjoint_subfamily_covering_enlargement interval good Prod.snd 2
      one_lt_two (fun p hp ↦ hp.1.le) ((ν univ).toReal / a) hbounded
      (fun p hp ↦ ⟨p.1, by
        change p.1 - p.2 < p.1 ∧ p.1 ≤ p.1 + p.2
        have := hp.1
        constructor <;> linarith⟩)
  have : Countable u := hdisjoint.countable_of_nonempty_interior (fun p hp ↦ by
    dsimp only [interval]
    rw [interior_Ioc]
    exact nonempty_Ioo.mpr (by linarith [(hug hp).1]))
  -- Only the centers need to be covered by the triple dilations.
  have hcover : {x | ENNReal.ofReal a < realCenteredMaximal f x} ⊆
      ⋃ p : u, enlarged p.val := by
    intro x hx
    obtain ⟨r, hr⟩ := lt_iSup_iff.mp (show ENNReal.ofReal a < realCenteredMaximal f x from hx)
    have hgood : (x, (r : ℝ)) ∈ good := by
      refine ⟨r.property, ?_⟩
      dsimp only [ν, interval, Prod.fst, Prod.snd]
      rw [withDensity_apply _ measurableSet_Ioc, ENNReal.ofReal_mul ha.le]
      exact ENNReal.mul_lt_of_lt_div (by rwa [ENNReal.div_eq_inv_mul])
    obtain ⟨p, hp, ⟨y, hy₁, hy₂⟩, hrad⟩ := hintersects (x, (r : ℝ)) hgood
    apply mem_iUnion.mpr
    refine ⟨⟨p, hp⟩, ?_⟩
    change x - (r : ℝ) < y ∧ y ≤ x + (r : ℝ) at hy₁
    change p.1 - p.2 < y ∧ y ≤ p.1 + p.2 at hy₂
    change (r : ℝ) ≤ 2 * p.2 at hrad
    change p.1 - 3 * p.2 ≤ x ∧ x ≤ p.1 + 3 * p.2
    constructor <;> linarith [hy₁.1, hy₁.2, hy₂.1, hy₂.2]
  have henlarged (p : u) : volume (enlarged p.val) ≤ ENNReal.ofReal (3 / a) * ν (interval p.val) := by
    have hlength : p.val.1 + 3 * p.val.2 - (p.val.1 - 3 * p.val.2) =
        (3 / a) * (a * (2 * p.val.2)) := by
      rw [← mul_assoc, div_mul_cancel₀ _ ha.ne']
      ring
    dsimp only [enlarged]
    rw [Real.volume_Icc, hlength, ENNReal.ofReal_mul (by positivity)]
    gcongr
    exact (hug p.property).2.le
  have hsum : (∑' p : u, ν (interval p.val)) ≤ ν univ := by
    rw [← measure_iUnion (hdisjoint.on_injective Subtype.val_injective Subtype.property)
      (fun _ ↦ measurableSet_Ioc)]
    exact measure_mono (subset_univ _)
  calc
    _ ≤ volume (⋃ p : u, enlarged p.val) := measure_mono hcover
    _ ≤ ∑' p : u, volume (enlarged p.val) := measure_iUnion_le _
    _ ≤ ∑' p : u, ENNReal.ofReal (3 / a) * ν (interval p.val) := tsum_le_tsum henlarged
    _ ≤ _ := by
      rw [ENNReal.tsum_mul_left, ← hnorm]
      gcongr

/-- Paper: (A.5.1.8), p. 682. Truncating the input below a positive level bounds the
measure of the maximal function's level set at twice that level by a weighted tail integral. -/
private theorem realCenteredMaximal_tail {f : ℝ → ℂ} (hf : AEMeasurable f volume)
    {p : ℝ} (hp : 1 < p) (hLp : MemLp f (ENNReal.ofReal p) volume) {t : ℝ} (ht : 0 < t) :
    volume {x | ENNReal.ofReal (2 * t) < realCenteredMaximal f x} ≤
      ENNReal.ofReal (3 / t) * ∫⁻ x in {x | ENNReal.ofReal t < ‖f x‖ₑ}, ‖f x‖ₑ := by
  classical
  let s : Set ℝ := {x | ENNReal.ofReal t < ‖f x‖ₑ}
  let g := s.indicator f
  have hs : NullMeasurableSet s volume :=
    nullMeasurableSet_lt aemeasurable_const hf.eNorm
  have ht₀ : ENNReal.ofReal t ≠ 0 := by simp [ht]
  have hsFin : volume s ≠ ∞ := by
    apply (measure_mono (fun x (hx : x ∈ s) ↦ (show ENNReal.ofReal t < ‖f x‖ₑ from hx).le)).trans_lt
      (hLp.meas_ge_lt_top'_eNorm (by positivity) ENNReal.ofReal_ne_top ht₀ (by simp)) |>.ne
  have hp₁ : 1 ≤ ENNReal.ofReal p := by
    simpa using ENNReal.ofReal_le_ofReal hp.le
  have hgLp : MemLp g (ENNReal.ofReal p) volume :=
    (memLp_indicator_iff_restrict hs).2 (hLp.restrict s)
  have hg : Integrable g volume := memLp_one_iff_integrable.mp
    (hgLp.mono_exponent_of_measure_support_ne_top (fun x hx ↦ indicator_of_notMem hx f) hsFin hp₁)
  have hnorm (y : ℝ) : ‖f y‖ₑ ≤ ‖g y‖ₑ + ENNReal.ofReal t := by
    by_cases hy : y ∈ s
    · simp [g, hy]
    · simpa [g, hy] using le_of_not_gt (show ¬ ENNReal.ofReal t < ‖f y‖ₑ from hy)
  have hmax (x : ℝ) : realCenteredMaximal f x ≤ realCenteredMaximal g x + ENNReal.ofReal t := by
    unfold realCenteredMaximal
    refine iSup_le fun r ↦ ?_
    let I := Ioc (x - (r : ℝ)) (x + (r : ℝ))
    let len := ENNReal.ofReal (2 * (r : ℝ))
    have hr : 0 < (r : ℝ) := r.property
    have hlen : volume I = len := by
      dsimp only [I, len]
      rw [Real.volume_Ioc, show x + (r : ℝ) - (x - (r : ℝ)) = 2 * r by ring]
    change len⁻¹ * (∫⁻ y in I, ‖f y‖ₑ) ≤ _
    calc
      _ ≤ len⁻¹ * (∫⁻ y in I, ‖g y‖ₑ + ENNReal.ofReal t) := by
        gcongr
        exact hnorm _
      _ = len⁻¹ * (∫⁻ y in I, ‖g y‖ₑ) + ENNReal.ofReal t := by
        rw [lintegral_add_left' hg.aestronglyMeasurable.eNorm.restrict,
          setLIntegral_const, hlen, mul_add, mul_left_comm len⁻¹,
          ENNReal.inv_mul_cancel (by simp [hr]) ENNReal.ofReal_ne_top, mul_one]
      _ ≤ _ := by
        gcongr
        exact le_iSup (fun r : Ioi (0 : ℝ) ↦ (ENNReal.ofReal (2 * (r : ℝ)))⁻¹ *
          ∫⁻ y in Ioc (x - (r : ℝ)) (x + (r : ℝ)), ‖g y‖ₑ) r
  have hsubset : {x | ENNReal.ofReal (2 * t) < realCenteredMaximal f x} ⊆
      {x | ENNReal.ofReal t < realCenteredMaximal g x} := by
    intro x hx
    change ENNReal.ofReal (2 * t) < realCenteredMaximal f x at hx
    rw [two_mul, ENNReal.ofReal_add ht.le ht.le] at hx
    exact lt_of_not_ge fun h ↦
      (hx.trans_le ((hmax x).trans (add_le_add_left h (ENNReal.ofReal t)))).false
  refine (measure_mono hsubset).trans ?_
  have hweak := realCenteredMaximal_weak_one hg.aestronglyMeasurable.aemeasurable hg ht
  rwa [eLpNorm_one_eq_lintegral_eNorm hg.aestronglyMeasurable, show g = s.indicator f from rfl,
    (show (fun x ↦ ‖s.indicator f x‖ₑ) = s.indicator (fun x ↦ ‖f x‖ₑ) by
      funext x
      exact eNorm_indicator_eq_indicator_eNorm f x), lintegral_indicator₀ hs] at hweak

/-- Paper: Theorem A.5.1.1(3), p. 681. For a finite exponent p greater than one,
the p-th moment of the centered maximal function has the displayed strong-type bound. -/
theorem realCenteredMaximal_strong {f : ℝ → ℂ} (hf : AEMeasurable f volume) {p : ℝ}
    (hp : 1 < p) (hLp : MemLp f (ENNReal.ofReal p) volume) :
    (∫⁻ x, realCenteredMaximal f x ^ p) ≤
      ENNReal.ofReal ((2 : ℝ) ^ p * 3 * p / (p - 1)) * ∫⁻ x, ‖f x‖ₑ ^ p := by
  have hp₀ : 0 < p := by positivity
  have hp₁ : 0 < p - 1 := sub_pos.mpr hp
  have hloc := hLp.locallyIntegrable (by simpa using ENNReal.ofReal_le_ofReal hp.le)
  let M (x : ℝ) := realCenteredMaximal f x / 2
  have hM : Measurable M :=
    (realCenteredMaximal_measurable hloc).div_const 2
  -- Layer cake for this weighted measure accounts for the factor ‖f x‖ₑ in the tail.
  let ν := (volume : Measure ℝ).withDensity (fun x ↦ ‖f x‖ₑ)
  have htail (t : ℝ) (ht : 0 < t) :
      volume {x | ENNReal.ofReal t < M x} ≤
        ENNReal.ofReal (3 / t) * ν {x | ENNReal.ofReal t < ‖f x‖ₑ} := by
    have hlevel : {x | ENNReal.ofReal t < M x} =
        {x | ENNReal.ofReal (2 * t) < realCenteredMaximal f x} := by
      ext x
      simp only [mem_ofPred_eq, M, ENNReal.lt_div_iff_mul_lt (Or.inl two_ne_zero)
        (Or.inl ENNReal.ofNat_ne_top), two_mul, ENNReal.ofReal_add ht.le ht.le, mul_two]
    rw [hlevel, withDensity_apply']
    exact realCenteredMaximal_tail hf hp hLp ht
  have hweighted :
      ENNReal.ofReal (p - 1) * (∫⁻ t in Ioi (0 : ℝ), ν {x | ENNReal.ofReal t < ‖f x‖ₑ} *
        ENNReal.ofReal (t ^ (p - 2))) = ∫⁻ x, ‖f x‖ₑ ^ p := by
    have hfNorm := hf.eNorm
    have h := lintegral_ennreal_rpow_eq_lintegral_meas_lt_mul ν
      (hfNorm.mono_ac (withDensity_absolutelyContinuous _ _)) hp₁
    rw [show p - 1 - 1 = p - 2 by ring] at h
    rw [← h, lintegral_withDensity_eq_lintegral_mul₀ hfNorm (hfNorm.pow_const _)]
    refine lintegral_congr fun x ↦ ?_
    calc
      _ = ‖f x‖ₑ ^ (1 : ℝ) * ‖f x‖ₑ ^ (p - 1) := by
        rw [Pi.mul_apply, ENNReal.rpow_one]
      _ = _ := by
        rw [← ENNReal.rpow_add_of_nonneg 1 (p - 1) zero_le_one hp₁.le,
          show 1 + (p - 1) = p by ring]
  have hrescale (x : ℝ) : realCenteredMaximal f x ^ p =
      ENNReal.ofReal ((2 : ℝ) ^ p) * M x ^ p := by
    have h : 2 * M x = realCenteredMaximal f x := by
      rw [mul_comm]
      exact ENNReal.div_mul_cancel two_ne_zero ENNReal.ofNat_ne_top
    calc
      _ = (2 * M x) ^ p := by rw [h]
      _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp₀.le,
          ← ENNReal.ofReal_rpow_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)) hp₀.le,
          ENNReal.ofReal_ofNat]
  simp_rw [hrescale]
  rw [lintegral_const_mul _ (hM.pow_const p),
    lintegral_ennreal_rpow_eq_lintegral_meas_lt_mul volume hM.aemeasurable hp₀, ← mul_assoc]
  calc
    _ ≤ (ENNReal.ofReal ((2 : ℝ) ^ p) * ENNReal.ofReal p) *
        (3 * ∫⁻ t in Ioi (0 : ℝ), ν {x | ENNReal.ofReal t < ‖f x‖ₑ} *
          ENNReal.ofReal (t ^ (p - 2))) := by
      gcongr
      rw [← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
      apply lintegral_mono_ae
      filter_upwards [self_mem_ae_restrict (measurableSet_Ioi (a := (0 : ℝ)))] with t ht
      have ht' : 0 < t := ht
      have hweight : ENNReal.ofReal (3 / t) * ENNReal.ofReal (t ^ (p - 1)) =
          (3 : ℝ≥0∞) * ENNReal.ofReal (t ^ (p - 2)) := by
        rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 3 / t), ← ENNReal.ofReal_ofNat,
          ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (3 : ℝ))]
        congr 1
        rw [show t ^ (p - 2) = t ^ (p - 1) / t by
          rw [show p - 2 = p - 1 - 1 by ring, Real.rpow_sub ht', Real.rpow_one]]
        ring
      calc
        _ ≤ (ENNReal.ofReal (3 / t) * ν {x | ENNReal.ofReal t < ‖f x‖ₑ}) *
            ENNReal.ofReal (t ^ (p - 1)) := by gcongr; exact htail t ht'
        _ = _ := by rw [mul_right_comm, hweight, mul_right_comm, mul_assoc]
    _ = _ := by
      have h := congrArg (fun a ↦ (ENNReal.ofReal (p - 1))⁻¹ * a) hweighted
      rw [ENNReal.inv_mul_cancel_left (ENNReal.ofReal_ne_zero_iff.mpr hp₁)
        ENNReal.ofReal_ne_top] at h
      rw [h, show (2 : ℝ) ^ p * 3 * p / (p - 1) =
        ((2 : ℝ) ^ p * p) * (3 * (p - 1)⁻¹) by ring,
        ENNReal.ofReal_mul (by positivity : 0 ≤ (2 : ℝ) ^ p * p),
        ENNReal.ofReal_mul (by positivity : 0 ≤ (2 : ℝ) ^ p),
        ENNReal.ofReal_mul (by norm_num : 0 ≤ (3 : ℝ)), ENNReal.ofReal_ofNat,
        ENNReal.ofReal_inv_of_pos hp₁]
      simp only [mul_assoc]

/-- Paper: Remark A.5.1.2, p. 683. The maximal function is subadditive. -/
theorem realCenteredMaximal_add_le {f g : ℝ → ℂ}
    (hf : LocallyIntegrable f volume) (hg : LocallyIntegrable g volume) (x : ℝ) :
    realCenteredMaximal (f + g) x ≤ realCenteredMaximal f x + realCenteredMaximal g x := by
  have _ := hg
  unfold realCenteredMaximal
  refine iSup_le fun r ↦ ?_
  calc
    (ENNReal.ofReal (2 * (r : ℝ)))⁻¹ * ∫⁻ y in Ioc (x - (r : ℝ)) (x + (r : ℝ)), ‖(f + g) y‖ₑ
      ≤ (ENNReal.ofReal (2 * (r : ℝ)))⁻¹ *
          ∫⁻ y in Ioc (x - (r : ℝ)) (x + (r : ℝ)), (‖f y‖ₑ + ‖g y‖ₑ) := by
        gcongr with y
        exact eNorm_add_le (f y) (g y)
    _ = ((ENNReal.ofReal (2 * (r : ℝ)))⁻¹ * ∫⁻ y in Ioc (x - (r : ℝ)) (x + (r : ℝ)), ‖f y‖ₑ) +
          ((ENNReal.ofReal (2 * (r : ℝ)))⁻¹ * ∫⁻ y in Ioc (x - (r : ℝ)) (x + (r : ℝ)), ‖g y‖ₑ) := by
        rw [lintegral_add_left' hf.aestronglyMeasurable.eNorm.restrict, mul_add]
    _ ≤ _ := add_le_add
        (le_iSup (fun r : Ioi (0 : ℝ) ↦ (ENNReal.ofReal (2 * (r : ℝ)))⁻¹ *
          ∫⁻ y in Ioc (x - (r : ℝ)) (x + (r : ℝ)), ‖f y‖ₑ) r)
        (le_iSup (fun r : Ioi (0 : ℝ) ↦ (ENNReal.ofReal (2 * (r : ℝ)))⁻¹ *
          ∫⁻ y in Ioc (x - (r : ℝ)) (x + (r : ℝ)), ‖g y‖ₑ) r)

/-- Paper: Remark A.5.1.2, p. 683. Multiplying the input by a complex constant
scales the maximal function by its absolute value. -/
theorem realCenteredMaximal_smul {f : ℝ → ℂ} (hf : LocallyIntegrable f volume) (c : ℂ) (x : ℝ) :
    realCenteredMaximal (c • f) x = ‖c‖ₑ * realCenteredMaximal f x := by
  have _ := hf
  unfold realCenteredMaximal
  rw [ENNReal.mul_iSup]
  congr 1
  ext r
  simp_rw [Pi.smul_apply, smul_eq_mul, eNorm_mul]
  rw [lintegral_const_mul' _ _ eNorm_ne_top, mul_left_comm]

/-- Paper: Remark A.5.1.2, p. 683. The maximal operator has strong type
at infinity with norm at most one. -/
theorem realCenteredMaximal_eLpNorm_top_le {f : ℝ → ℂ} (hf : MemLp f ∞ volume) :
    eLpNorm (realCenteredMaximal f) ∞ volume ≤ eLpNorm f ∞ volume := by
  have hM : AEStronglyMeasurable (realCenteredMaximal f) volume :=
    (realCenteredMaximal_measurable (hf.locallyIntegrable le_top)).aestronglyMeasurable
  rw [eLpNorm_exponent_top hM, eLpNorm_exponent_top hf.aestronglyMeasurable]
  refine eLpNormEssSup_le_of_ae_eNorm_bound (Eventually.of_forall fun x ↦ ?_)
  rw [eNorm_eq_self]
  unfold realCenteredMaximal
  refine iSup_le fun ⟨r, hr⟩ ↦ ?_
  have hr' : 0 < r := hr
  have hle : ∀ᵐ y ∂(volume.restrict (Ioc (x - r) (x + r))), ‖f y‖ₑ ≤ eLpNormEssSup f volume :=
    ae_restrict_of_ae ae_le_eLpNormEssSup
  calc
    (ENNReal.ofReal (2 * r))⁻¹ * ∫⁻ y in Ioc (x - r) (x + r), ‖f y‖ₑ
      ≤ (ENNReal.ofReal (2 * r))⁻¹ * ∫⁻ _ in Ioc (x - r) (x + r), eLpNormEssSup f volume :=
        mul_le_mul' le_rfl (lintegral_mono_ae hle)
    _ = (ENNReal.ofReal (2 * r))⁻¹ * (eLpNormEssSup f volume * ENNReal.ofReal (2 * r)) := by
        rw [setLIntegral_const, Real.volume_Ioc, show x + r - (x - r) = 2 * r by ring]
    _ = eLpNormEssSup f volume := by
        rw [mul_left_comm, ENNReal.inv_mul_cancel (by simp [hr']) ENNReal.ofReal_ne_top, mul_one]

/-- Paper: Theorem A.5.1.3, p. 684. Centered averages of a locally integrable
function converge to its value at almost every point of the real line. -/
theorem ae_tendsto_centeredAverage {f : ℝ → ℂ} (hf : LocallyIntegrable f volume) :
    ∀ᵐ x ∂(volume : Measure ℝ),
      Tendsto (fun r : ℝ ↦ ((2 * r)⁻¹ : ℝ) • ∫ y in x - r..x + r, f y)
        (𝓝[>] 0) (𝓝 (f x)) := by
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average volume hf 1] with x hx
  have h := hx (fun _ : ℝ ↦ x) id tendsto_id (by
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with r hr
    have hr' : 0 < r := hr
    simp [Metric.mem_closedBall, hr'.le])
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with r hr
  have hr' : 0 < r := hr
  have hab : x - r ≤ x + r := by linarith
  rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
  simp only [id_eq]
  rw [average_eq, measureReal_def, Measure.restrict_apply_univ, Real.volume_closedBall,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * r), Real.closedBall_eq_Icc]

section DSequences

variable {G : Type*} [CommGroup G] [MeasurableSpace G]

/-- Paper: Definition A.5.2.1, p. 685. A D-sequence consists of decreasing Haar-measurable
sets containing the identity, of positive finite measure, with a uniform strict bound
for the measure of each Haar-measurable difference set. -/
def IsDSequence (μ : Measure G) (U : ℕ → Set G) : Prop :=
  (∀ k, 1 ∈ U k ∧ NullMeasurableSet (U k) μ ∧ 0 < μ (U k) ∧ μ (U k) < ∞) ∧
    Antitone U ∧
    ∃ C : ℝ, 0 < C ∧ ∀ k, NullMeasurableSet (U k * (U k)⁻¹) μ ∧
      0 < μ (U k * (U k)⁻¹) ∧
      μ (U k * (U k)⁻¹) < ENNReal.ofReal C * μ (U k)

variable [TopologicalSpace G]

/-- Paper: Definition A.5.2.1, p. 685. A D′-sequence is a D-sequence whose
members are cofinal in the neighborhoods of the identity. -/
def IsDPrimeSequence (μ : Measure G) (U : ℕ → Set G) : Prop :=
  IsDSequence μ U ∧ ∀ W ∈ 𝓝 (1 : G), ∃ k, U k ⊆ W

/-- Paper: Remark A.5.2.2, p. 686. A D″-sequence is a D′-sequence with a specified
family of Haar-measurable sets whose difference sets fit inside the corresponding members.
Their measures control those of the original sets by one positive constant. -/
def IsDDoublePrimeSequence (μ : Measure G) (U V : ℕ → Set G) : Prop :=
  IsDPrimeSequence μ U ∧
    ∃ C : ℝ, 0 < C ∧ ∀ k, NullMeasurableSet (V k) μ ∧ V k * (V k)⁻¹ ⊆ U k ∧
      μ (U k) ≤ ENNReal.ofReal C * μ (V k)

end DSequences

section TopologicalGroups

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G)

/-- Paper: Proposition A.5.2.3(1), p. 686. A first-countable locally profinite
group has a D″-sequence of compact open subgroups. Each auxiliary set is the
pointwise square of the corresponding subgroup, and the mass comparison has constant one. -/
theorem exists_isDDoublePrimeSequence_of_totallyDisconnected [FirstCountableTopology G]
    [TotallyDisconnectedSpace G] [μ.IsHaarMeasure] :
    ∃ K : ℕ → OpenSubgroup G,
      let U : ℕ → Set G := fun k ↦ (K k : Set G)
      let V : ℕ → Set G := fun k ↦ U k * U k
      IsDDoublePrimeSequence μ U V ∧ ∀ k, IsCompact (U k) ∧ μ (U k) ≤ μ (V k) := by
  have hbasis : (𝓝 (1 : G)).HasBasis (fun H : OpenSubgroup G ↦ IsCompact (H : Set G))
      (fun H ↦ (H : Set G)) := by
    refine ⟨fun W ↦ ⟨exists_compact_openSubgroup_sub_mem_nhds, ?_⟩⟩
    rintro ⟨H, _, hHW⟩
    exact mem_of_superset H.mem_nhds_one hHW
  obtain ⟨K, hcompact, hK⟩ := hbasis.exists_antitone_subbasis
  let U : ℕ → Set G := fun k ↦ (K k : Set G)
  have hmul (k : ℕ) : U k * U k = U k := (K k).toSubgroup.toSubmonoid.coe_mul_self_eq
  have hdiff (k : ℕ) : U k * (U k)⁻¹ = U k := by
    rw [show (U k)⁻¹ = U k from inv_coe_set, hmul]
  have hmeas (k : ℕ) : NullMeasurableSet (U k) μ :=
    (K k).isOpen.measurableSet.nullMeasurableSet
  have hpos (k : ℕ) : 0 < μ (U k) := (K k).isOpen.measure_pos μ ⟨1, (K k).one_mem⟩
  have hfin (k : ℕ) : μ (U k) < ∞ := (hcompact k).measure_lt_top
  have hD : IsDSequence μ U := by
    refine ⟨fun k ↦ ⟨(K k).one_mem, hmeas k, hpos k, hfin k⟩,
      hK.antitone, 2, two_pos, fun k ↦ ?_⟩
    rw [hdiff, ENNReal.ofReal_ofNat, two_mul]
    exact ⟨hmeas k, hpos k, ENNReal.lt_add_right (hfin k).ne (hpos k).ne'⟩
  refine ⟨K, ⟨⟨hD, fun _ hW ↦ hK.mem_iff.mp hW⟩, 1, one_pos, fun k ↦ ?_⟩, fun k ↦ ?_⟩
  · change NullMeasurableSet (U k * U k) μ ∧
      (U k * U k) * (U k * U k)⁻¹ ⊆ U k ∧
      μ (U k) ≤ ENNReal.ofReal 1 * μ (U k * U k)
    simp only [hmul, hdiff, ENNReal.ofReal_one, one_mul]
    exact ⟨hmeas k, Subset.rfl, le_rfl⟩
  · change IsCompact (U k) ∧ μ (U k) ≤ μ (U k * U k)
    rw [hmul]
    exact ⟨hcompact k, le_rfl⟩

variable (H : OpenSubgroup G) (U : ℕ → Set H)

local notation "inclusion" => (fun x : H ↦ (x : G))

/-- Paper: Proposition A.5.2.3(2), p. 686. A sequence in an open subgroup is a
D-sequence for the restricted Haar measure exactly when its images form one in the group. -/
theorem isDSequence_openSubgroup_iff [μ.IsHaarMeasure] :
    IsDSequence (μ.comap inclusion) U ↔ IsDSequence μ (fun k ↦ inclusion '' U k) := by
  have hH : MeasurableSet (H : Set G) := H.isOpen.measurableSet
  have hemb : MeasurableEmbedding inclusion := MeasurableEmbedding.subtype_coe hH
  have hmeas (s : Set H) : μ.comap inclusion s = μ (inclusion '' s) := hemb.comap_apply μ s
  have hnull (s : Set H) :
      NullMeasurableSet s (μ.comap inclusion) ↔ NullMeasurableSet (inclusion '' s) μ := by
    refine ⟨fun hs ↦ Measure.NullMeasurableSet.subtype_coe (s := (H : Set G)) hH.nullMeasurableSet hs,
      fun hs ↦ ?_⟩
    have hqmp : QuasiMeasurePreserving inclusion (μ.comap inclusion) μ :=
      ⟨measurable_subtype_coe.aemeasurable, by
        rw [hemb.map_comap]
        exact Measure.absolutelyContinuous_of_le Measure.restrict_le_self⟩
    simpa only [Set.preimage_image_eq _ Subtype.val_injective] using hs.preimage hqmp
  have hone (s : Set H) : (1 : H) ∈ s ↔ (1 : G) ∈ inclusion '' s :=
    (Subtype.val_injective.mem_set_image (a := (1 : H))).symm
  have hdiff (s : Set H) :
      inclusion '' (s * s⁻¹) = inclusion '' s * (inclusion '' s)⁻¹ := by
    have h := Set.image_mul (m := (H : Subgroup G).subtype) (s := s) (t := s⁻¹)
    rw [Set.image_inv] at h
    exact h
  have hanti : Antitone U ↔ Antitone (fun k ↦ inclusion '' U k) := by
    simp only [Antitone, Set.image_subset_image_iff Subtype.val_injective]
  unfold IsDSequence
  simp only [hmeas, hnull, hone, hdiff, hanti]

/-- Paper: Proposition A.5.2.3(2), p. 686. The D′ condition transfers in both
directions under the inclusion of an open subgroup, with the restricted Haar measure. -/
theorem isDPrimeSequence_openSubgroup_iff [μ.IsHaarMeasure] :
    IsDPrimeSequence (μ.comap inclusion) U ↔
      IsDPrimeSequence μ (fun k ↦ inclusion '' U k) := by
  have hemb : IsOpenEmbedding inclusion := H.isOpen.isOpenEmbedding_subtypeVal
  refine and_congr (isDSequence_openSubgroup_iff μ H U) ⟨fun h W hW ↦ ?_, fun h W hW ↦ ?_⟩
  · obtain ⟨k, hk⟩ := h _ (continuous_subtype_val.continuousAt.preimage_mem_nhds hW)
    exact ⟨k, Set.image_subset_iff.mpr hk⟩
  · obtain ⟨k, hk⟩ := h _ (hemb.image_mem_nhds.mpr hW)
    exact ⟨k, (Set.image_subset_image_iff Subtype.val_injective).mp hk⟩

/-- Paper: Proposition A.5.2.3(2), p. 686. Openness agrees in the open subgroup
and in the ambient group. -/
theorem isOpen_sequence_openSubgroup_iff :
    (∀ k, IsOpen (U k)) ↔ ∀ k, IsOpen (inclusion '' U k) :=
  forall_congr' fun _ ↦ H.isOpen.isOpenEmbedding_subtypeVal.isOpen_iff_image_isOpen

/-- Paper: Proposition A.5.2.3(2), p. 686. Inversion symmetry agrees in the open
subgroup and in the ambient group. -/
theorem inv_eq_sequence_openSubgroup_iff :
    (∀ k, (U k)⁻¹ = U k) ↔ ∀ k, (inclusion '' U k)⁻¹ = inclusion '' U k := by
  have key (s : Set H) : (inclusion '' s)⁻¹ = inclusion '' s⁻¹ := by
    ext x
    simp only [Set.mem_inv, Set.mem_image]
    constructor
    · rintro ⟨y, hy, hyx⟩
      exact ⟨y⁻¹, by simpa using hy, by simp [hyx]⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y⁻¹, hy, by simp⟩
  exact forall_congr' fun k ↦ by rw [key, Subtype.val_injective.image_injective.eq_iff]

/-- Paper: Remark A.5.2.4, p. 687. The constant singleton of the identity
is an open, symmetric D-sequence on a countable discrete abelian group. -/
theorem isDSequence_singleton_one [Countable G] [DiscreteTopology G] [μ.IsHaarMeasure] :
    IsDSequence μ (fun _ ↦ ({1} : Set G)) := by
  have hpos : 0 < μ ({1} : Set G) := (isOpen_discrete _).measure_pos μ (singleton_nonempty 1)
  have hfin : μ ({1} : Set G) < ∞ := isCompact_singleton.measure_lt_top
  refine ⟨fun _ ↦ ⟨rfl, (measurableSet_singleton 1).nullMeasurableSet, hpos, hfin⟩,
    antitone_const, 2, two_pos, fun _ ↦ ?_⟩
  simp only [inv_singleton, inv_one, singleton_mul_singleton, mul_one]
  refine ⟨(measurableSet_singleton 1).nullMeasurableSet, hpos, ?_⟩
  rw [ENNReal.ofReal_ofNat, two_mul]
  exact ENNReal.lt_add_right hfin.ne hpos.ne'

/-- Paper: Remark A.5.2.4, p. 687. The constant singleton of the identity
forms a D′-sequence on a countable discrete abelian group. -/
theorem isDPrimeSequence_singleton_one [Countable G] [DiscreteTopology G] [μ.IsHaarMeasure] :
    IsDPrimeSequence μ (fun _ ↦ ({1} : Set G)) :=
  ⟨isDSequence_singleton_one μ, fun _ hW ↦ ⟨0, singleton_subset_iff.mpr (mem_of_mem_nhds hW)⟩⟩

/-- Paper: Remark A.5.2.4, p. 687. The constant singleton of the identity, paired
with itself, is a D″-sequence on a countable discrete abelian group. -/
theorem isDDoublePrimeSequence_singleton_one [Countable G] [DiscreteTopology G]
    [μ.IsHaarMeasure] :
    IsDDoublePrimeSequence μ (fun _ ↦ ({1} : Set G)) (fun _ ↦ ({1} : Set G)) := by
  refine ⟨isDPrimeSequence_singleton_one μ, 1, one_pos, fun _ ↦
    ⟨(measurableSet_singleton 1).nullMeasurableSet, ?_, ?_⟩⟩
  · simp
  · simp

end TopologicalGroups

section Products

variable {G₁ G₂ : Type*}
  [CommGroup G₁] [TopologicalSpace G₁] [IsTopologicalGroup G₁] [T2Space G₁]
  [LocallyCompactSpace G₁] [MeasurableSpace G₁] [BorelSpace G₁]
  [CommGroup G₂] [TopologicalSpace G₂] [IsTopologicalGroup G₂] [T2Space G₂]
  [LocallyCompactSpace G₂] [MeasurableSpace G₂] [BorelSpace G₂]

variable [MeasurableSpace (G₁ × G₂)] [BorelSpace (G₁ × G₂)]

variable {μ₁ : Measure G₁} {μ₂ : Measure G₂} {μ : Measure (G₁ × G₂)}
  [μ₁.IsHaarMeasure] [μ₂.IsHaarMeasure] [μ.IsHaarMeasure]
  {U : ℕ → Set G₁} {V : ℕ → Set G₂}

variable (hμ : ∀ (s : Set G₁) (t : Set G₂), MeasurableSet s → MeasurableSet t →
  μ₁ s < ∞ → μ₂ t < ∞ → μ (s ×ˢ t) = μ₁ s * μ₂ t)

include hμ in
/-- The product Haar normalization on finite Borel rectangles bounds the outer measure of a
rectangle whose sides have finite outer measure. -/
theorem measure_prod_le_of_rectangles (s : Set G₁) (t : Set G₂)
    (hsfin : μ₁ s < ∞) (htfin : μ₂ t < ∞) :
    μ (s ×ˢ t) ≤ μ₁ s * μ₂ t := by
  calc μ (s ×ˢ t) ≤ μ (toMeasurable μ₁ s ×ˢ toMeasurable μ₂ t) :=
        measure_mono (Set.prod_mono (subset_toMeasurable _ _) (subset_toMeasurable _ _))
    _ = μ₁ s * μ₂ t := by
        rw [hμ _ _ (measurableSet_toMeasurable _ _) (measurableSet_toMeasurable _ _)
          (by rwa [measure_toMeasurable]) (by rwa [measure_toMeasurable]),
          measure_toMeasurable, measure_toMeasurable]

include hμ in
/-- A rectangle with completed-measurable sides of finite measure is completed-measurable
and has measure equal to the product of the two side measures. -/
theorem measure_prod_of_rectangles {s : Set G₁} {t : Set G₂} (hs : NullMeasurableSet s μ₁)
    (ht : NullMeasurableSet t μ₂) (hsfin : μ₁ s < ∞) (htfin : μ₂ t < ∞) :
    μ (s ×ˢ t) = μ₁ s * μ₂ t ∧ NullMeasurableSet (s ×ˢ t) μ := by
  obtain ⟨s', hs's, hs'm, hs'e⟩ := hs.exists_measurable_subset_ae_eq
  obtain ⟨t', ht't, ht'm, ht'e⟩ := ht.exists_measurable_subset_ae_eq
  have hrect : μ (s' ×ˢ t') = μ₁ s * μ₂ t := by
    rw [hμ _ _ hs'm ht'm ((measure_mono hs's).trans_lt hsfin)
      ((measure_mono ht't).trans_lt htfin), measure_congr hs'e, measure_congr ht'e]
  have hsub : s' ×ˢ t' ⊆ s ×ˢ t := Set.prod_mono hs's ht't
  refine ⟨le_antisymm (measure_prod_le_of_rectangles hμ s t hsfin htfin) (hrect ▸ measure_mono hsub), ?_⟩
  have hs0 : μ₁ (s \ s') = 0 := (ae_eq_set.mp hs'e).2
  have ht0 : μ₂ (t \ t') = 0 := (ae_eq_set.mp ht'e).2
  have hdiff : s ×ˢ t \ s' ×ˢ t' ⊆ (s \ s') ×ˢ t ∪ s ×ˢ (t \ t') := by
    rintro ⟨x, y⟩ ⟨⟨hx, hy⟩, hxy⟩
    by_cases hx' : x ∈ s'
    · exact Or.inr ⟨hx, hy, fun hy' ↦ hxy ⟨hx', hy'⟩⟩
    · exact Or.inl ⟨⟨hx, hx'⟩, hy⟩
  have hnull : μ (s ×ˢ t \ s' ×ˢ t') = 0 := by
    refine measure_mono_null hdiff (measure_union_null ?_ ?_)
    · exact le_zero_iff.mp ((measure_prod_le_of_rectangles hμ _ t
        ((measure_mono sdiff_subset).trans_lt hsfin) htfin).trans_eq (by rw [hs0, zero_mul]))
    · exact le_zero_iff.mp ((measure_prod_le_of_rectangles hμ s _ hsfin
        ((measure_mono sdiff_subset).trans_lt htfin)).trans_eq (by rw [ht0, mul_zero]))
  have hmeas : MeasurableSet (s' ×ˢ t') := by
    exact (continuous_fst.measurable hs'm).inter (continuous_snd.measurable ht'm)
  exact hmeas.nullMeasurableSet.congr
    (ae_eq_set.mpr ⟨by rw [Set.sdiff_eq_empty.mpr hsub, measure_empty], hnull⟩)

include hμ in
/-- Paper: Lemma A.5.2.5, p. 687. The termwise Cartesian product of D-sequences is a
D-sequence for product Haar measure.
Deviation: The Haar measure on the product is specified by its values on Borel rectangles
whose two sides have finite measure. -/
theorem IsDSequence.prod (hU : IsDSequence μ₁ U) (hV : IsDSequence μ₂ V) :
    IsDSequence μ (fun k ↦ U k ×ˢ V k) := by
  obtain ⟨hU₁, hUa, C₁, hC₁, hU₂⟩ := hU
  obtain ⟨hV₁, hVa, C₂, hC₂, hV₂⟩ := hV
  have hval (k : ℕ) := measure_prod_of_rectangles hμ (hU₁ k).2.1 (hV₁ k).2.1
    (hU₁ k).2.2.2 (hV₁ k).2.2.2
  have hpos (k : ℕ) : 0 < μ (U k ×ˢ V k) := by
    rw [(hval k).1]
    exact ENNReal.mul_pos (hU₁ k).2.2.1.ne' (hV₁ k).2.2.1.ne'
  refine ⟨fun k ↦ ⟨⟨(hU₁ k).1, (hV₁ k).1⟩, (hval k).2, hpos k, ?_⟩,
    fun i j hij ↦ Set.prod_mono (hUa hij) (hVa hij), C₁ * C₂, mul_pos hC₁ hC₂, fun k ↦ ?_⟩
  · rw [(hval k).1]
    exact ENNReal.mul_lt_top (hU₁ k).2.2.2 (hV₁ k).2.2.2
  rw [Set.inv_prod, Set.prod_mul_prod_comm]
  have hdiff := measure_prod_of_rectangles hμ (hU₂ k).1 (hV₂ k).1
    ((hU₂ k).2.2.trans_le le_top) ((hV₂ k).2.2.trans_le le_top)
  refine ⟨hdiff.2, hdiff.1.symm ▸ ENNReal.mul_pos (hU₂ k).2.1.ne' (hV₂ k).2.1.ne', ?_⟩
  calc μ ((U k * (U k)⁻¹) ×ˢ (V k * (V k)⁻¹))
      = μ₁ (U k * (U k)⁻¹) * μ₂ (V k * (V k)⁻¹) := hdiff.1
    _ < (ENNReal.ofReal C₁ * μ₁ (U k)) * (ENNReal.ofReal C₂ * μ₂ (V k)) :=
        ENNReal.mul_lt_mul (hU₂ k).2.2 (hV₂ k).2.2
    _ = ENNReal.ofReal (C₁ * C₂) * μ (U k ×ˢ V k) := by
        rw [(hval k).1, ENNReal.ofReal_mul hC₁.le, mul_mul_mul_comm]

include hμ in
/-- Paper: Lemma A.5.2.5, p. 687. The termwise Cartesian product of D′-sequences is a
D′-sequence for product Haar measure, specified on Borel rectangles with finite-measure sides. -/
theorem IsDPrimeSequence.prod (hU : IsDPrimeSequence μ₁ U) (hV : IsDPrimeSequence μ₂ V) :
    IsDPrimeSequence μ (fun k ↦ U k ×ˢ V k) := by
  refine ⟨hU.1.prod hμ hV.1, fun W hW ↦ ?_⟩
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.mp hW
  obtain ⟨k₁, hk₁⟩ := hU.2 A hA
  obtain ⟨k₂, hk₂⟩ := hV.2 B hB
  refine ⟨max k₁ k₂, (Set.prod_mono ?_ ?_).trans hAB⟩
  · exact (hU.1.2.1 (le_max_left k₁ k₂)).trans hk₁
  · exact (hV.1.2.1 (le_max_right k₁ k₂)).trans hk₂

omit [MeasurableSpace (G₁ × G₂)] [BorelSpace (G₁ × G₂)] in
/-- Paper: Lemma A.5.2.5, p. 687. The product of two open members is open. -/
theorem isOpen_prod_sequence (k : ℕ) (hU : IsOpen (U k)) (hV : IsOpen (V k)) :
    IsOpen (U k ×ˢ V k) := hU.prod hV

omit [MeasurableSpace (G₁ × G₂)] [BorelSpace (G₁ × G₂)] in
/-- Paper: Lemma A.5.2.5, p. 687. The product of two symmetric members is symmetric. -/
theorem inv_eq_prod_sequence (k : ℕ) (hU : (U k)⁻¹ = U k) (hV : (V k)⁻¹ = V k) :
    (U k ×ˢ V k)⁻¹ = U k ×ˢ V k := by
  rw [Set.inv_prod, hU, hV]

end Products

section AnalyticNullMeasurable

/-- In a first-countable Hausdorff Borel space, every analytic set is null-measurable
for any finite Borel measure. -/
private theorem analyticSet_nullMeasurableSet_of_isFiniteMeasure {X : Type*}
    [TopologicalSpace X] [FirstCountableTopology X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {s : Set X} (hs : AnalyticSet s) : NullMeasurableSet s μ := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hs_ne
  · exact nullMeasurableSet_empty
  obtain ⟨β, hβ, hP, g, hg_cont, hgs⟩ := analyticSet_iff_exists_polishSpace_range.mp hs
  let : TopologicalSpace β := hβ
  let : PolishSpace β := hP
  have hβ_ne : Nonempty β := by
    obtain ⟨x, hx⟩ := hs_ne
    rw [← hgs] at hx
    obtain ⟨b, _⟩ := hx
    exact ⟨b⟩
  obtain ⟨e, he_cont, he_surj⟩ := PolishSpace.exists_nat_nat_continuous_surjective β
  let f : (ℕ → ℕ) → X := g ∘ e
  have hf : Continuous f := hg_cont.comp he_cont
  have hfs : range f = s := by
    rw [range_comp, he_surj.range_eq, image_univ, hgs]
  -- Every strict lower bound on `μ s` is achieved by a compact subset of `s`.
  have hcompact : ∀ r : ℝ≥0∞, r < μ s → ∃ K : Set X, IsCompact K ∧ K ⊆ s ∧ r ≤ μ K := by
    intro r hr
    let box (w : List ℕ) : Set (ℕ → ℕ) := {α | ∀ (i : ℕ) (hi : i < w.length), α i ≤ w[i]}
    have hbox_union (w : List ℕ) : box w = ⋃ m : ℕ, box (w ++ [m]) := by
      ext α
      simp only [box, mem_ofPred_eq, mem_iUnion]
      constructor
      · intro hα
        refine ⟨α w.length, fun i hi ↦ ?_⟩
        by_cases hil : i < w.length
        · rw [List.getElem_append_left hil]
          exact hα i hil
        · have hi' : i = w.length := by
            simp only [List.length_append, List.length_singleton] at hi
            omega
          subst hi'
          simp
      · rintro ⟨m, hm⟩ i hi
        have hi' : i < (w ++ [m]).length := by
          simp only [List.length_append, List.length_singleton]
          omega
        have := hm i hi'
        rwa [List.getElem_append_left hi] at this
    have hbox_mono (w : List ℕ) : Monotone (fun m : ℕ ↦ f '' box (w ++ [m])) := by
      intro m₁ m₂ hm
      refine image_mono fun α hα i hi ↦ ?_
      by_cases hil : i < w.length
      · rw [List.getElem_append_left hil]
        have hi₁ : i < (w ++ [m₁]).length := by simp; omega
        have := hα i hi₁
        rwa [List.getElem_append_left hil] at this
      · have hi' : i = w.length := by
          simp only [List.length_append, List.length_singleton] at hi
          omega
        subst hi'
        have hi₁ : w.length < (w ++ [m₁]).length := by simp
        have h1 := hα w.length hi₁
        simp only [List.getElem_append_right (le_refl w.length), Nat.sub_self,
          List.getElem_cons_zero] at h1 ⊢
        exact h1.trans hm
    have hstep (w : List ℕ) (hw : r < μ (f '' box w)) :
        ∃ m : ℕ, r < μ (f '' box (w ++ [m])) := by
      rw [hbox_union w, image_iUnion, (hbox_mono w).measure_iUnion] at hw
      exact lt_iSup_iff.mp hw
    let next (w : List ℕ) : ℕ :=
      if h : ∃ m : ℕ, r < μ (f '' box (w ++ [m])) then h.choose else 0
    let seq : ℕ → List ℕ := fun k ↦ Nat.rec [] (fun _ w ↦ w ++ [next w]) k
    have hseq_len (k : ℕ) : (seq k).length = k := by
      induction k with
      | zero => rfl
      | succ k ih =>
        change (seq k ++ [next (seq k)]).length = k + 1
        simp [ih]
    have hseq_gt (k : ℕ) : r < μ (f '' box (seq k)) := by
      induction k with
      | zero =>
        have h0 : box [] = univ := by ext α; simp [box]
        simpa [seq, h0, image_univ, hfs] using hr
      | succ k ih =>
        have hex := hstep (seq k) ih
        change r < μ (f '' box (seq k ++ [next (seq k)]))
        have hnext : next (seq k) = hex.choose := by
          dsimp only [next]
          split_ifs
          rfl
        rw [hnext]
        exact hex.choose_spec
    let n : ℕ → ℕ := fun i ↦ next (seq i)
    have hseq_get (k i : ℕ) (hi : i < (seq k).length) : (seq k)[i]'hi = n i := by
      induction k with
      | zero => simp [seq] at hi
      | succ k ih =>
        have hi' : i < (seq k ++ [next (seq k)]).length := hi
        change (seq k ++ [next (seq k)])[i]'hi' = n i
        by_cases hik : i < (seq k).length
        · rw [List.getElem_append_left hik]
          exact ih hik
        · have heq : i = (seq k).length := by
            simp only [List.length_append, List.length_singleton] at hi'
            omega
          rw [List.getElem_append_right (le_of_eq heq.symm)]
          simp only [heq, Nat.sub_self, List.getElem_cons_zero]
          rw [hseq_len k]
    let B (k : ℕ) : Set (ℕ → ℕ) := {α | ∀ i < k, α i ≤ n i}
    have hB_eq (k : ℕ) : box (seq k) = B k := by
      ext α
      simp only [box, B, mem_ofPred_eq]
      constructor
      · intro hα i hi
        have hi' : i < (seq k).length := (hseq_len k).symm ▸ hi
        simpa only [hseq_get k i hi'] using hα i hi'
      · intro hα i hi
        rw [hseq_get k i hi]
        exact hα i ((hseq_len k) ▸ hi)
    let C : Set (ℕ → ℕ) := univ.pi (fun i ↦ Iic (n i))
    have hC : IsCompact C := isCompact_univ_pi fun i ↦ (finite_Iic (n i)).isCompact
    let K : Set X := f '' C
    have hKc : IsCompact K := hC.image hf
    have hKs : K ⊆ s := by
      rw [← hfs]
      exact image_subset_range f C
    let F (k : ℕ) : Set X := closure (f '' B k)
    have hF_anti : Antitone F := by
      intro i j hij
      exact closure_mono (image_mono fun α hα m hm ↦ hα m (lt_of_lt_of_le hm hij))
    have hInter : (⋂ k, F k) = K := by
      refine subset_antisymm ?_ ?_
      · intro y hy
        obtain ⟨V, hV⟩ := (𝓝 y).exists_antitone_basis
        have hmem (k : ℕ) : (V k ∩ f '' B k).Nonempty :=
          mem_closure_iff_nhds.mp (mem_iInter.mp hy k) (V k) (hV.mem k)
        choose z hzV hzB using hmem
        choose α hαB hαf using hzB
        let β : ℕ → ℕ → ℕ := fun k i ↦ min (α k i) (n i)
        have hβC (k : ℕ) : β k ∈ C := fun i _ ↦ show min (α k i) (n i) ≤ n i from min_le_right _ _
        obtain ⟨γ, hγC, hγcl⟩ := hC.exists_mapClusterPt_of_frequently (f := β) (l := atTop)
          (Eventually.of_forall hβC).frequently
        have hαcl : MapClusterPt γ atTop α := by
          rw [mapClusterPt_iff_frequently]
          intro U hU
          rw [Filter.frequently_atTop]
          intro N
          rw [nhds_pi, Filter.mem_pi'] at hU
          obtain ⟨I, t, ht, hItU⟩ := hU
          let M : ℕ := max N (I.sup id + 1)
          have hIt_nhds : Set.pi (I : Set ℕ) t ∈ 𝓝 γ :=
            set_pi_mem_nhds I.finite_toSet fun i _ ↦ ht i
          have hfreq := (mapClusterPt_iff_frequently.mp hγcl _ hIt_nhds).forall_exists_of_atTop M
          obtain ⟨k, hkM, hkβ⟩ := hfreq
          refine ⟨k, (le_max_left N _).trans hkM, hItU fun i hi ↦ ?_⟩
          have hik : i < k := by
            have h1 : i ≤ I.sup id := Finset.le_sup (f := id) hi
            have h2 : I.sup id + 1 ≤ M := le_max_right N _
            omega
          have hle : α k i ≤ n i := hαB k i hik
          have heq : α k i = β k i := (min_eq_left hle).symm
          rw [heq]
          exact hkβ i hi
        have hfcl : MapClusterPt (f γ) atTop (f ∘ α) :=
          hαcl.map hf.continuousAt tendsto_map
        have hftend : Tendsto (f ∘ α) atTop (𝓝 y) := by
          refine hV.tendsto_right_iff.mpr fun N _ ↦ ?_
          rw [eventually_atTop]
          exact ⟨N, fun k hk ↦ hV.antitone hk (by simpa [hαf k] using hzV k)⟩
        have hfy : f γ = y := by
          have hne : (𝓝 (f γ) ⊓ map (f ∘ α) atTop).NeBot := hfcl
          exact eq_of_nhds_neBot (hne.mono (inf_le_inf_left _ hftend))
        exact ⟨γ, hγC, hfy⟩
      · rintro _ ⟨γ, hγC, rfl⟩
        refine mem_iInter.mpr fun k ↦ subset_closure ⟨γ, fun i _ ↦ hγC i trivial, rfl⟩
    have hμK : r ≤ μ K := by
      rw [← hInter, hF_anti.directed_ge.measure_iInter (fun k ↦ isClosed_closure.nullMeasurableSet)
        ⟨0, measure_ne_top μ _⟩]
      refine le_iInf fun k ↦ ?_
      have hgt := hseq_gt k
      rw [hB_eq k] at hgt
      exact hgt.le.trans (measure_mono subset_closure)
    exact ⟨K, hKc, hKs, hμK⟩
  -- Build a σ-compact Borel subset of `s` with the same finite measure.
  by_cases h0 : μ s = 0
  · exact NullMeasurableSet.of_null h0
  have hfin : μ s ≠ ⊤ := measure_ne_top μ s
  have hpos : 0 < (μ s).toReal := ENNReal.toReal_pos h0 hfin
  let r (k : ℕ) : ℝ≥0∞ := ENNReal.ofReal ((μ s).toReal * ((k : ℝ) / ((k : ℝ) + 1)))
  have hr_lt (k : ℕ) : r k < μ s := by
    rw [← ENNReal.ofReal_toReal hfin]
    refine ENNReal.ofReal_lt_ofReal_iff hpos |>.mpr ?_
    have hk : (k : ℝ) / ((k : ℝ) + 1) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith
    nlinarith
  choose K hKc hKs hKr using fun k ↦ hcompact (r k) (hr_lt k)
  let B : Set X := ⋃ k, K k
  have hBm : MeasurableSet B := MeasurableSet.iUnion fun k ↦ (hKc k).isClosed.measurableSet
  have hBs : B ⊆ s := iUnion_subset hKs
  have hμB : μ B = μ s := by
    refine le_antisymm (measure_mono hBs) ?_
    have hlim : Tendsto r atTop (𝓝 (μ s)) := by
      rw [← ENNReal.ofReal_toReal hfin]
      refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
      have hdiv : Tendsto (fun k : ℕ ↦ (k : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 1) := by
        have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) - 1 / ((k : ℝ) + 1)) atTop (𝓝 (1 - 0)) :=
          tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat)
        rw [sub_zero] at h1
        refine h1.congr fun k ↦ ?_
        have hne : (k : ℝ) + 1 ≠ 0 := by positivity
        field_simp
        ring
      simpa only [mul_one] using tendsto_const_nhds.mul hdiv
    exact le_of_tendsto' hlim fun k ↦ (hKr k).trans (measure_mono (subset_iUnion K k))
  have hdiff0 : μ (s \ B) = 0 := by
    have hadd := measure_inter_add_sdiff (μ := μ) s hBm
    rw [inter_eq_right.mpr hBs, hμB] at hadd
    exact (ENNReal.add_right_inj hfin).mp (hadd.trans (add_zero _).symm)
  exact hBm.nullMeasurableSet.congr
    (ae_eq_set.mpr ⟨by rw [Set.sdiff_eq_empty.mpr hBs, measure_empty], hdiff0⟩)

/-- In a first-countable Hausdorff Borel space, every analytic set is null-measurable
for any σ-finite Borel measure. -/
private theorem analyticSet_nullMeasurableSet {X : Type*}
    [TopologicalSpace X] [FirstCountableTopology X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [SigmaFinite μ]
    {s : Set X} (hs : AnalyticSet s) : NullMeasurableSet s μ := by
  let S := spanningSets μ
  have hcover : s = ⋃ n, s ∩ S n := by
    rw [← inter_iUnion, iUnion_spanningSets, inter_univ]
  rw [hcover]
  refine NullMeasurableSet.iUnion fun n ↦ ?_
  have : IsFiniteMeasure (μ.restrict (S n)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_spanningSets_lt_top μ n⟩
  have h1 : NullMeasurableSet s (μ.restrict (S n)) :=
    analyticSet_nullMeasurableSet_of_isFiniteMeasure hs
  obtain ⟨t, hts, htm, hte⟩ := h1.exists_measurable_subset_ae_eq
  have hdiff : μ ((s ∩ S n) \ (t ∩ S n)) = 0 := by
    have hsub : (s ∩ S n) \ (t ∩ S n) ⊆ (s \ t) ∩ S n := fun x ⟨⟨hxs, hxS⟩, hxt⟩ ↦
      ⟨⟨hxs, fun ht ↦ hxt ⟨ht, hxS⟩⟩, hxS⟩
    refine measure_mono_null hsub ?_
    rw [← Measure.restrict_apply' (measurableSet_spanningSets μ n)]
    exact (ae_eq_set.mp hte).2
  exact (htm.inter (measurableSet_spanningSets μ n)).nullMeasurableSet.congr
    (ae_eq_set.mpr ⟨by rw [Set.sdiff_eq_empty.mpr (inter_subset_inter_left _ hts), measure_empty],
      hdiff⟩)

end AnalyticNullMeasurable

section QuotientGroups

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (H : Subgroup G)

local instance : MeasurableSpace (G ⧸ H) := borel _
local notation "q" => (QuotientGroup.mk' H)

variable [DiscreteTopology H] (hH : IsClosed (H : Set G))
  {μ : Measure G} [μ.IsHaarMeasure]
  {μH : Measure H} [μH.IsHaarMeasure] {ν : Measure (G ⧸ H)}
  (hν : IsWeilQuotientMeasure H μ μH ν) (hcount : μH {1} = 1)
  {E : Set G} (hE : MeasurableSet E) (hEc : IsCompact (closure E))
  (hE₁ : 1 ∈ interior E)
  (hinj : InjOn (QuotientGroup.mk' H) E)
  {U : ℕ → Set (G ⧸ H)} (hU : ∀ k, MeasurableSet (U k)) (hmono : Antitone U)
  (himage : ∀ k, U k ⊆ (QuotientGroup.mk' H) '' E)

local notation "lifted" => (fun k ↦ Set.inter (q ⁻¹' U k) E)

include hcount in
/-- A Haar measure on a discrete countable subgroup normalized at the identity is counting measure. -/
private theorem haar_eq_count_of_discrete [Countable H] : μH = Measure.count := by
  have hsingle (h : H) : μH {h} = 1 := by
    calc
      μH {h} = μH ((fun x : H ↦ h * x) ⁻¹' {h}) := (measure_preimage_mul μH h _).symm
      _ = μH {1} := by congr 1; ext x; simp
      _ = 1 := hcount
  rw [← Measure.sum_smul_dirac μH, Measure.count]
  congr 1
  funext h
  rw [hsingle h, one_smul]

include hH hν hcount in
/-- Weil's quotient formula on Borel sets with counting measure on a closed discrete subgroup. -/
private theorem weilMeasure_apply_eq_lintegral_count {S : Set G} (hS : MeasurableSet S) :
    μ S = ∫⁻ z : G ⧸ H, Measure.count {h : H | z.out * (h : G) ∈ S} ∂ν := by
  let : IsClosed (H : Set G) := hH
  let : BorelSpace (G ⧸ H) := ⟨rfl⟩
  let : LocallyCompactSpace H := hH.locallyCompactSpace
  let : Countable H := TopologicalSpace.separableSpace_iff_countable.mp inferInstance
  obtain ⟨hκ, hbind⟩ := weilMeasure_eq_bind H hH μ μH ν hν
  have hμH : μH = Measure.count := haar_eq_count_of_discrete H hcount
  rw [← hbind, Measure.bind_apply hS hκ.aemeasurable]
  refine lintegral_congr fun z ↦ ?_
  have htr : Measurable (fun h : H ↦ z.out * (h : G)) :=
    (continuous_const_mul z.out).comp continuous_subtype_val |>.measurable
  rw [Measure.map_apply htr hS, hμH]
  rfl

include hH hν hcount hE hinj in
/-- On a Borel subset of the image of a Borel partial transversal, lifting preserves measure. -/
private theorem weilQuotientMeasure_apply_of_partial_transversal_borel {B : Set (G ⧸ H)}
    (hB : MeasurableSet B) (hsub : B ⊆ q '' E) :
    μ (q ⁻¹' B ∩ E) = ν B := by
  let : BorelSpace (G ⧸ H) := ⟨rfl⟩
  have hq : Continuous q := QuotientGroup.continuous_mk
  have hq_mul (x : G) (h : H) : q (x * (h : G)) = q x := QuotientGroup.mk_mul_of_mem x h.property
  have hq_out (z : G ⧸ H) : q z.out = z := Quotient.out_eq' z
  have hS : MeasurableSet (q ⁻¹' B ∩ E) := (hq.measurable hB).inter hE
  rw [weilMeasure_apply_eq_lintegral_count H hH hν hcount hS, ← lintegral_indicator_one hB]
  refine lintegral_congr fun z ↦ ?_
  by_cases hz : z ∈ B
  · rw [indicator_of_mem hz, Pi.one_apply]
    obtain ⟨x, hxE, hxq⟩ := hsub hz
    have hk : z.out⁻¹ * x ∈ H := QuotientGroup.eq.mp ((hq_out z).trans hxq.symm)
    let h₀ : H := ⟨z.out⁻¹ * x, hk⟩
    have hset : {h : H | z.out * (h : G) ∈ q ⁻¹' B ∩ E} = {h₀} := by
      ext h
      simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_singleton_iff]
      constructor
      · rintro ⟨_, hE'⟩
        have hqeq : q (z.out * (h : G)) = q x := by
          rw [hq_mul, hq_out, hxq]
        have hxeq : z.out * (h : G) = x := hinj hE' hxE hqeq
        exact Subtype.ext (by simp [h₀, ← hxeq])
      · rintro rfl
        have hval : z.out * (h₀ : G) = x := mul_inv_cancel_left z.out x
        rw [hval]
        exact ⟨hxq.symm ▸ hz, hxE⟩
    rw [hset, Measure.count_singleton]
  · rw [indicator_of_notMem hz]
    have hset : {h : H | z.out * (h : G) ∈ q ⁻¹' B ∩ E} = ∅ := by
      ext h
      simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_empty_iff_false, iff_false]
      rintro ⟨hB', _⟩
      rw [hq_mul, hq_out] at hB'
      exact hz hB'
    rw [hset, measure_empty]

include hH hν hcount hE hinj in
/-- Paper: (A.5.2.6), p. 690. A finite completed-measurable subset of the image
of a partial Borel transversal has a completed-measurable lift of the same measure on that transversal. -/
theorem weilQuotientMeasure_apply_of_partial_transversal {A : Set (G ⧸ H)}
    (hA : NullMeasurableSet A ν) (hfin : ν A < ∞) (hsub : A ⊆ q '' E) :
    NullMeasurableSet (q ⁻¹' A ∩ E) μ ∧ μ (q ⁻¹' A ∩ E) = ν A := by
  let : BorelSpace (G ⧸ H) := ⟨rfl⟩
  have hq : Continuous q := QuotientGroup.continuous_mk
  have hq_mul (x : G) (h : H) : q (x * (h : G)) = q x := QuotientGroup.mk_mul_of_mem x h.property
  have hq_out (z : G ⧸ H) : q z.out = z := Quotient.out_eq' z
  obtain ⟨A₀, hA₀A, hA₀m, hA₀e⟩ := hA.exists_measurable_subset_ae_eq
  let A₁ := toMeasurable ν A
  have hAA₁ : A ⊆ A₁ := subset_toMeasurable ν A
  have hA₁m : MeasurableSet A₁ := measurableSet_toMeasurable ν A
  have hνA₀ : ν A₀ = ν A := measure_congr hA₀e
  have hdiff_ν : ν (A₁ \ A₀) = 0 := by
    have hadd := measure_inter_add_sdiff (μ := ν) A₁ hA₀m
    rw [inter_eq_right.mpr (hA₀A.trans hAA₁), measure_toMeasurable, hνA₀] at hadd
    exact (ENNReal.add_right_inj hfin.ne).mp (hadd.trans (add_zero _).symm)
  have hdiff_μ : μ (q ⁻¹' (A₁ \ A₀) ∩ E) = 0 := by
    have hSm : MeasurableSet (q ⁻¹' (A₁ \ A₀) ∩ E) := (hq.measurable (hA₁m.diff hA₀m)).inter hE
    rw [weilMeasure_apply_eq_lintegral_count H hH hν hcount hSm]
    have hle : (fun z : G ⧸ H ↦ Measure.count {h : H | z.out * (h : G) ∈ q ⁻¹' (A₁ \ A₀) ∩ E}) ≤
        (A₁ \ A₀).indicator 1 := by
      intro z
      dsimp only
      by_cases hz : z ∈ A₁ \ A₀
      · rw [indicator_of_mem hz, Pi.one_apply]
        have hsubsingleton : {h : H | z.out * (h : G) ∈ q ⁻¹' (A₁ \ A₀) ∩ E}.Subsingleton := by
          intro h₁ hh₁ h₂ hh₂
          have hqeq : q (z.out * (h₁ : G)) = q (z.out * (h₂ : G)) := by
            rw [hq_mul, hq_mul]
          exact Subtype.ext (mul_left_cancel (hinj hh₁.2 hh₂.2 hqeq))
        rcases hsubsingleton.eq_empty_or_singleton with hempty | ⟨h₀, hsing⟩
        · rw [hempty, measure_empty]
          exact bot_le
        · rw [hsing, Measure.count_singleton]
      · rw [indicator_of_notMem hz]
        have hempty : {h : H | z.out * (h : G) ∈ q ⁻¹' (A₁ \ A₀) ∩ E} = ∅ := by
          ext h
          simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_empty_iff_false, iff_false]
          rintro ⟨hmem, _⟩
          rw [hq_mul, hq_out] at hmem
          exact hz hmem
        rw [hempty, measure_empty]
    refine le_zero_iff.mp ((lintegral_mono hle).trans ?_)
    rw [lintegral_indicator_one (hA₁m.diff hA₀m), hdiff_ν]
  have hsub₀ : q ⁻¹' A₀ ∩ E ⊆ q ⁻¹' A ∩ E := inter_subset_inter_left E (preimage_mono hA₀A)
  have hnull : μ ((q ⁻¹' A ∩ E) \ (q ⁻¹' A₀ ∩ E)) = 0 := by
    refine measure_mono_null (fun x hx ↦ ?_) hdiff_μ
    exact ⟨⟨hAA₁ hx.1.1, fun h0 ↦ hx.2 ⟨h0, hx.1.2⟩⟩, hx.1.2⟩
  have hae : (q ⁻¹' A₀ ∩ E : Set G) =ᵐ[μ] q ⁻¹' A ∩ E :=
    ae_eq_set.mpr ⟨by rw [Set.sdiff_eq_empty.mpr hsub₀, measure_empty], hnull⟩
  refine ⟨((hq.measurable hA₀m).inter hE).nullMeasurableSet.congr hae, ?_⟩
  rw [← measure_congr hae,
    weilQuotientMeasure_apply_of_partial_transversal_borel H hH hν hcount hE hinj hA₀m
      (hA₀A.trans hsub), hνA₀]

include hH hν hcount hE hEc hE₁ hinj hU hmono himage in
/-- Paper: Proposition A.5.2.6, p. 687. A decreasing Borel family in the image
of a partial transversal is a D-sequence exactly when its lifts form one. -/
theorem isDSequence_quotient_iff :
    IsDSequence ν U ↔ IsDSequence μ lifted := by
  classical
  let : IsClosed (H : Set G) := hH
  let : BorelSpace (G ⧸ H) := ⟨rfl⟩
  let : ν.IsHaarMeasure := hν.1
  let : UniformSpace G := IsTopologicalGroup.rightUniformSpace G
  let : IsUniformGroup G := isUniformGroup_of_commGroup
  let : CompleteSpace G := IsRightUniformGroup.completeSpace_of_weaklyLocallyCompactSpace G
  let : (uniformity G).IsCountablyGenerated := IsUniformGroup.uniformity_countably_generated
  let : PolishSpace G := ⟨⟩
  have hq : Continuous q := QuotientGroup.continuous_mk
  have hq_mul (x : G) (h : H) : q (x * (h : G)) = q x := QuotientGroup.mk_mul_of_mem x h.property
  have hq_out (z : G ⧸ H) : q z.out = z := Quotient.out_eq' z
  have hone : (1 : G) ∈ E := interior_subset hE₁
  have hlifted_m (k : ℕ) : MeasurableSet (lifted k) := (hq.measurable (hU k)).inter hE
  have hmassU (k : ℕ) : μ (lifted k) = ν (U k) :=
    weilQuotientMeasure_apply_of_partial_transversal_borel H hH hν hcount hE hinj (hU k) (himage k)
  have himageU (k : ℕ) : q '' (lifted k) = U k := by
    change q '' (q ⁻¹' U k ∩ E) = U k
    rw [Set.image_preimage_inter, inter_eq_left.mpr (himage k)]
  have hqdiff (k : ℕ) : q '' (lifted k * (lifted k)⁻¹) = U k * (U k)⁻¹ := by
    rw [Set.image_mul, Set.image_inv, himageU]
  -- Both difference sets are analytic, hence null-measurable for completed Haar measure.
  have hDk_analytic (k : ℕ) : AnalyticSet (lifted k * (lifted k)⁻¹) := by
    have hprod : MeasurableSet (lifted k ×ˢ lifted k) := (hlifted_m k).prod (hlifted_m k)
    have hcont : Continuous (fun p : G × G ↦ p.1 * p.2⁻¹) :=
      continuous_fst.mul continuous_snd.inv
    have himg : (fun p : G × G ↦ p.1 * p.2⁻¹) '' (lifted k ×ˢ lifted k) =
        lifted k * (lifted k)⁻¹ := by
      ext x
      simp only [mem_image, mem_prod, Prod.exists, Set.mem_mul, Set.mem_inv]
      constructor
      · rintro ⟨a, b, ⟨ha, hb⟩, rfl⟩
        exact ⟨a, ha, b⁻¹, by simpa using hb, rfl⟩
      · rintro ⟨a, ha, b, hb, rfl⟩
        exact ⟨a, b⁻¹, ⟨ha, hb⟩, by simp⟩
    rw [← himg]
    exact hprod.analyticSet.image_of_continuous hcont
  have hDk_null (k : ℕ) : NullMeasurableSet (lifted k * (lifted k)⁻¹) μ :=
    analyticSet_nullMeasurableSet (hDk_analytic k)
  have hSk_null (k : ℕ) : NullMeasurableSet (U k * (U k)⁻¹) ν := by
    rw [← hqdiff k]
    exact analyticSet_nullMeasurableSet ((hDk_analytic k).image_of_continuous hq)
  -- Compare measures of difference sets via Weil integration and fiber multiplicity bounds.
  let K : Set G := closure E * (closure E)⁻¹
  have hK : IsCompact K := hEc.mul hEc.inv
  have hfin : (Subtype.val ⁻¹' (K⁻¹ * K) : Set H).Finite :=
    (hH.isClosedEmbedding_subtypeVal.isCompact_preimage (hK.inv.mul hK)).finite_of_discrete
  let J := hfin.toFinset
  let N : ℝ := J.card + 1
  have hN : 0 < N := by dsimp [N]; positivity
  have hJ : (J.card : ℝ≥0∞) ≤ ENNReal.ofReal N := by
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (by dsimp [N]; linarith)
  have hdiff_bounds (k : ℕ) :
      ν (U k * (U k)⁻¹) ≤ μ (lifted k * (lifted k)⁻¹) ∧
      μ (lifted k * (lifted k)⁻¹) ≤ ENNReal.ofReal N * ν (U k * (U k)⁻¹) := by
    let D := lifted k * (lifted k)⁻¹
    let S := U k * (U k)⁻¹
    have hqD : q '' D = S := hqdiff k
    have hDK : D ⊆ K := Set.mul_subset_mul (inter_subset_right.trans subset_closure)
      (Set.inv_subset_inv.mpr (inter_subset_right.trans subset_closure))
    constructor
    · let B' := toMeasurable μ D
      have hB'm : MeasurableSet B' := measurableSet_toMeasurable μ D
      have hDB' : D ⊆ B' := subset_toMeasurable μ D
      have hμB' : μ B' = μ D := measure_toMeasurable D
      change ν S ≤ μ D
      rw [← hμB', weilMeasure_apply_eq_lintegral_count H hH hν hcount hB'm,
        ← lintegral_indicator_one₀ (hSk_null k)]
      refine lintegral_mono fun z ↦ ?_
      by_cases hz : z ∈ S
      · rw [indicator_of_mem hz, Pi.one_apply]
        rw [← hqD] at hz
        obtain ⟨x, hxD, hxq⟩ := hz
        have hk : z.out⁻¹ * x ∈ H := QuotientGroup.eq.mp ((hq_out z).trans hxq.symm)
        let h₀ : H := ⟨z.out⁻¹ * x, hk⟩
        have hh₀ : h₀ ∈ {h : H | z.out * (h : G) ∈ B'} := by
          change z.out * (z.out⁻¹ * x) ∈ B'
          rw [mul_inv_cancel_left]
          exact hDB' hxD
        calc (1 : ℝ≥0∞) = Measure.count ({h₀} : Set H) := (Measure.count_singleton h₀).symm
          _ ≤ Measure.count {h : H | z.out * (h : G) ∈ B'} :=
              measure_mono (singleton_subset_iff.mpr hh₀)
      · rw [indicator_of_notMem hz]
        exact bot_le
    · obtain ⟨B, hBD, hBm, hBe⟩ := (hDk_null k).exists_measurable_subset_ae_eq
      change μ D ≤ ENNReal.ofReal N * ν S
      rw [← measure_congr hBe, weilMeasure_apply_eq_lintegral_count H hH hν hcount hBm]
      have hle : (fun z : G ⧸ H ↦ Measure.count {h : H | z.out * (h : G) ∈ B}) ≤
          S.indicator (fun _ ↦ ENNReal.ofReal N) := by
        intro z
        by_cases hz : z ∈ S
        · rw [indicator_of_mem hz]
          let Fz : Set H := {h : H | z.out * (h : G) ∈ B}
          rcases Fz.eq_empty_or_nonempty with hempty | ⟨h₀, hh₀⟩
          · simp [Fz, hempty]
          · have hsubJ : Fz ⊆ (fun j : H ↦ h₀ * j) '' (J : Set H) := by
              intro h hh
              let j : H := h₀⁻¹ * h
              refine ⟨j, ?_, mul_inv_cancel_left h₀ h⟩
              rw [Finset.mem_coe, hfin.mem_toFinset]
              change (j : G) ∈ K⁻¹ * K
              have heq : (j : G) = (z.out * (h₀ : G))⁻¹ * (z.out * (h : G)) := by
                simp only [j, Subgroup.coe_mul, Subgroup.coe_inv]
                group
              rw [heq]
              exact Set.mul_mem_mul (Set.inv_mem_inv.mpr (hDK (hBD hh₀))) (hDK (hBD hh))
            calc Measure.count Fz
                ≤ Measure.count ((fun j : H ↦ h₀ * j) '' (J : Set H)) := measure_mono hsubJ
              _ = Measure.count ((J.image (fun j : H ↦ h₀ * j) : Finset H) : Set H) := by
                  rw [Finset.coe_image]
              _ = ((J.image (fun j : H ↦ h₀ * j)).card : ℝ≥0∞) := Measure.count_apply_finset _
              _ = (J.card : ℝ≥0∞) := by
                  rw [Finset.card_image_of_injective _ (mul_right_injective h₀)]
              _ ≤ ENNReal.ofReal N := hJ
        · rw [indicator_of_notMem hz]
          have hempty : {h : H | z.out * (h : G) ∈ B} = ∅ := by
            ext h
            simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
            intro hh
            have hmem : z ∈ q '' D := ⟨z.out * (h : G), hBD hh, by rw [hq_mul, hq_out]⟩
            exact hz (hqD ▸ hmem)
          simp [hempty]
      refine (lintegral_mono hle).trans ?_
      rw [lintegral_indicator_const₀ (hSk_null k), mul_comm]
  constructor
  · rintro ⟨hbase, -, C, hC, hdouble⟩
    have hbase' (k : ℕ) : 1 ∈ lifted k ∧ 0 < μ (lifted k) ∧ μ (lifted k) < ∞ := by
      refine ⟨⟨by simpa using (hbase k).1, hone⟩, ?_⟩
      rw [hmassU k]
      exact (hbase k).2.2
    refine ⟨fun k ↦ ⟨(hbase' k).1, (hlifted_m k).nullMeasurableSet, (hbase' k).2⟩,
      fun _ _ hij ↦ inter_subset_inter_left _ (preimage_mono (hmono hij)),
      N * C, mul_pos hN hC, fun k ↦ ⟨hDk_null k, ?_, ?_⟩⟩
    · exact (hbase' k).2.1.trans_le
        (measure_mono (Set.subset_mul_left _ (by simpa using (hbase' k).1)))
    · rw [hmassU k, ENNReal.ofReal_mul hN.le, mul_assoc]
      exact (hdiff_bounds k).2.trans_lt
        (ENNReal.mul_lt_mul_right (by simp [hN]) ENNReal.ofReal_ne_top (hdouble k).2.2)
  · rintro ⟨hbase, -, C, hC, hdouble⟩
    have hbase' (k : ℕ) : 1 ∈ U k ∧ 0 < ν (U k) ∧ ν (U k) < ∞ := by
      refine ⟨by simpa using (hbase k).1.1, ?_⟩
      rw [← hmassU k]
      exact (hbase k).2.2
    refine ⟨fun k ↦ ⟨(hbase' k).1, (hU k).nullMeasurableSet, (hbase' k).2⟩, hmono,
      C, hC, fun k ↦ ⟨hSk_null k, ?_, ?_⟩⟩
    · exact (hbase' k).2.1.trans_le
        (measure_mono (Set.subset_mul_left _ (by simpa using (hbase' k).1)))
    · rw [← hmassU k]
      exact (hdiff_bounds k).1.trans_lt (hdouble k).2.2

include hH hν hcount hE hEc hE₁ hinj hU hmono himage in
/-- Paper: Proposition A.5.2.6, p. 687. The D′ condition is equivalent for the
quotient sequence and its lifts through the partial transversal. -/
theorem isDPrimeSequence_quotient_iff :
    IsDPrimeSequence ν U ↔ IsDPrimeSequence μ lifted := by
  unfold IsDPrimeSequence
  rw [isDSequence_quotient_iff H hH hν hcount hE hEc hE₁ hinj hU hmono himage]
  have hopen : IsOpenMap q := QuotientGroup.isOpenMap_coe
  have hq : Continuous q := QuotientGroup.continuous_mk
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · intro h W hW
    have hnhds : q '' (W ∩ E) ∈ 𝓝 (1 : G ⧸ H) := by
      simpa only [map_one] using
        hopen.image_mem_nhds (inter_mem hW (mem_interior_iff_mem_nhds.mp hE₁))
    obtain ⟨k, hk⟩ := h _ hnhds
    refine ⟨k, fun x hx ↦ ?_⟩
    obtain ⟨y, hy, heq⟩ := hk hx.1
    have hxy : y = x := hinj hy.2 hx.2 heq
    exact hxy ▸ hy.1
  · intro h W hW
    have hpreimage : q ⁻¹' W ∈ 𝓝 (1 : G) :=
      hq.continuousAt.preimage_mem_nhds (by simpa only [map_one] using hW)
    obtain ⟨k, hk⟩ := h _ hpreimage
    refine ⟨k, fun y hy ↦ ?_⟩
    obtain ⟨x, hx, rfl⟩ := himage k hy
    exact hk ⟨hy, hx⟩

include hinj himage in
/-- Paper: Proposition A.5.2.6, p. 687. For a symmetric partial transversal,
a family in its image is symmetric exactly when its lifted family is symmetric. -/
theorem inv_eq_sequence_quotient_iff (hEsymm : E⁻¹ = E) :
    (∀ k, (U k)⁻¹ = U k) ↔ ∀ k, (lifted k)⁻¹ = lifted k := by
  constructor
  · intro h k
    have hpre : (q ⁻¹' U k)⁻¹ = q ⁻¹' (U k)⁻¹ := by
      ext x
      simp only [Set.mem_inv, Set.mem_preimage, map_inv]
    change (q ⁻¹' U k ∩ E)⁻¹ = q ⁻¹' U k ∩ E
    rw [Set.inter_inv, hpre, h k, hEsymm]
  · intro h k
    have heq : q '' lifted k = U k := by
      change q '' (q ⁻¹' U k ∩ E) = U k
      rw [Set.image_preimage_inter, inter_eq_left.mpr (himage k)]
    simpa only [Set.image_inv, heq] using congrArg (fun s : Set G ↦ q '' s) (h k)

include hH hν hcount hE hEc hE₁ hinj hU hmono himage in
/-- Paper: Proof of Proposition A.5.2.6, p. 690. Given Borel companions in the
section image, the D″ conditions agree when the differences of their lifts stay in E. -/
theorem isDDoublePrimeSequence_quotient_iff {V : ℕ → Set (G ⧸ H)}
    (hV : ∀ k, MeasurableSet (V k)) (hVE : ∀ k, V k ⊆ q '' E)
    (hdiff : ∀ k, (q ⁻¹' V k ∩ E) * (q ⁻¹' V k ∩ E)⁻¹ ⊆ E) :
    IsDDoublePrimeSequence ν U V ↔
      IsDDoublePrimeSequence μ lifted (fun k ↦ q ⁻¹' V k ∩ E) := by
  let : BorelSpace (G ⧸ H) := ⟨rfl⟩
  have hq : Continuous q := QuotientGroup.continuous_mk
  have hmassU (k : ℕ) : μ (lifted k) = ν (U k) :=
    weilQuotientMeasure_apply_of_partial_transversal_borel H hH hν hcount hE hinj (hU k) (himage k)
  have hmassV (k : ℕ) : μ (q ⁻¹' V k ∩ E) = ν (V k) :=
    weilQuotientMeasure_apply_of_partial_transversal_borel H hH hν hcount hE hinj (hV k) (hVE k)
  have himageU (k : ℕ) : q '' (lifted k) = U k := by
    change q '' (q ⁻¹' U k ∩ E) = U k
    rw [Set.image_preimage_inter, inter_eq_left.mpr (himage k)]
  have himageV (k : ℕ) : q '' (q ⁻¹' V k ∩ E) = V k := by
    rw [Set.image_preimage_inter, inter_eq_left.mpr (hVE k)]
  have hsub_iff (k : ℕ) :
      V k * (V k)⁻¹ ⊆ U k ↔ (q ⁻¹' V k ∩ E) * (q ⁻¹' V k ∩ E)⁻¹ ⊆ lifted k := by
    constructor
    · intro h x hx
      refine ⟨?_, hdiff k hx⟩
      have hqx : q x ∈ q '' ((q ⁻¹' V k ∩ E) * (q ⁻¹' V k ∩ E)⁻¹) := mem_image_of_mem q hx
      rw [Set.image_mul, Set.image_inv, himageV k] at hqx
      exact h hqx
    · intro h
      have h' := image_mono (f := q) h
      rwa [Set.image_mul, Set.image_inv, himageV k, himageU k] at h'
  unfold IsDDoublePrimeSequence
  refine and_congr (isDPrimeSequence_quotient_iff H hH hν hcount hE hEc hE₁ hinj hU hmono himage) ?_
  refine exists_congr fun C ↦ and_congr_right fun _ ↦ forall_congr' fun k ↦ ?_
  rw [hmassU k, hmassV k, hsub_iff k]
  exact ⟨fun ⟨_, h1, h2⟩ ↦ ⟨((hq.measurable (hV k)).inter hE).nullMeasurableSet, h1, h2⟩,
    fun ⟨_, h1, h2⟩ ↦ ⟨(hV k).nullMeasurableSet, h1, h2⟩⟩

/-- Paper: Remark A.5.2.7, p. 688. The counting-measure fiber sum of the indicator
of a full transversal is one on every fiber. -/
theorem tsum_indicator_transversal {D : Set G} (hD : MeasurableSet D)
    (hbij : Bijective (fun x : D ↦ q (x : G))) (x : G) :
    (∑' h : H, D.indicator (fun _ ↦ (1 : ℝ≥0∞)) ((h : G)⁻¹ * x)) = 1 := by
  have _ := hD
  obtain ⟨y, hy⟩ := hbij.2 (q x)
  have hmem : (y : G)⁻¹ * x ∈ H := QuotientGroup.eq.mp hy
  let h₀ : H := ⟨(y : G)⁻¹ * x, hmem⟩
  have hh₀ : (h₀ : G)⁻¹ * x = y := by
    change ((y : G)⁻¹ * x)⁻¹ * x = y
    rw [mul_inv_rev, inv_inv, mul_comm x⁻¹, mul_assoc, inv_mul_cancel, mul_one]
  rw [tsum_eq_single h₀]
  · rw [hh₀, indicator_of_mem y.property]
  · intro h hne
    refine indicator_of_notMem (fun hmemD ↦ hne ?_) _
    have hqeq : q ((h : G)⁻¹ * x) = q (y : G) := by
      have h1 : q (h : G) = 1 := (QuotientGroup.eq_one_iff (h : G)).mpr h.property
      rw [map_mul, map_inv, h1, inv_one, one_mul, ← hy]
    have hyeq : (h : G)⁻¹ * x = (y : G) :=
      congrArg Subtype.val (hbij.1 (a₁ := ⟨_, hmemD⟩) (a₂ := y) hqeq)
    apply Subtype.ext
    rw [← hh₀] at hyeq
    exact inv_injective (mul_right_cancel hyeq)

include hH hν hcount in
/-- Paper: Discussion after Theorem A.5.2.8, p. 688. A closed discrete subgroup
admits a Borel transversal with Haar-null boundary, chosen independently of E. Its interior maps homeomorphically
onto an open subset of full quotient measure. -/
theorem exists_borel_transversal_null_frontier :
    ∃ D : Set G, MeasurableSet D ∧ Bijective (fun x : D ↦ q (x : G)) ∧ μ (frontier D) = 0 ∧
      Topology.IsOpenEmbedding (fun x : interior D ↦ q (x : G)) ∧ ν (q '' interior D)ᶜ = 0 := by
  classical
  let : IsClosed (H : Set G) := hH
  let : BorelSpace (G ⧸ H) := ⟨rfl⟩
  let : ν.IsHaarMeasure := hν.1
  have hq : Continuous q := QuotientGroup.continuous_mk
  have hq_open : IsOpenMap q := QuotientGroup.isOpenMap_coe
  have hq_mul (x : G) (h : H) : q (x * (h : G)) = q x := QuotientGroup.mk_mul_of_mem x h.property
  have hq_out (z : G ⧸ H) : q z.out = z := Quotient.out_eq' z
  have : TopologicalSpace.MetrizableSpace (G ⧸ H) :=
    TopologicalSpace.metrizableSpace_of_t3_secondCountable _
  let : MetricSpace (G ⧸ H) := TopologicalSpace.metrizableSpaceMetric (G ⧸ H)
  -- Choose an open neighborhood `W` of `1` in `G` with `W * W⁻¹ ∩ H = {1}`.
  have h1_open : IsOpen ({(1 : H)} : Set H) := isOpen_discrete _
  obtain ⟨W₀, hW₀_open, hW₀_eq⟩ := isOpen_induced_iff.mp h1_open
  have h1W₀ : (1 : G) ∈ W₀ := by
    have : (1 : H) ∈ Subtype.val ⁻¹' W₀ := hW₀_eq.symm ▸ rfl
    exact this
  have hmul_cont : Continuous (fun p : G × G ↦ p.1 * p.2⁻¹) :=
    continuous_fst.mul continuous_snd.inv
  have hpre : (fun p : G × G ↦ p.1 * p.2⁻¹) ⁻¹' W₀ ∈ 𝓝 ((1 : G), (1 : G)) :=
    hmul_cont.continuousAt.preimage_mem_nhds (by simpa using hW₀_open.mem_nhds h1W₀)
  rw [nhds_prod_eq] at hpre
  obtain ⟨W₁, hW₁, W₂, hW₂, hW₁₂⟩ := Filter.mem_prod_iff.mp hpre
  obtain ⟨W, hWsub, hWopen, h1W⟩ := mem_nhds_iff.mp (inter_mem hW₁ hW₂)
  have hWinj (x : G) : InjOn q ((fun g ↦ x * g) '' W) := by
    rintro _ ⟨w₁, hw₁, rfl⟩ _ ⟨w₂, hw₂, rfl⟩ heq
    have hmemH : (x * w₁)⁻¹ * (x * w₂) ∈ H := QuotientGroup.eq.mp heq
    have hmemH' : w₁⁻¹ * w₂ ∈ H := by simpa [mul_assoc] using hmemH
    have hmemH'' : w₁ * w₂⁻¹ ∈ H := by
      have := H.inv_mem hmemH'
      simpa [mul_comm] using this
    have hmemW₀ : w₁ * w₂⁻¹ ∈ W₀ :=
      hW₁₂ (show (w₁, w₂) ∈ W₁ ×ˢ W₂ from ⟨(hWsub hw₁).1, (hWsub hw₂).2⟩)
    have h1 : (⟨w₁ * w₂⁻¹, hmemH''⟩ : H) = 1 := by
      have : (⟨w₁ * w₂⁻¹, hmemH''⟩ : H) ∈ Subtype.val ⁻¹' W₀ := hmemW₀
      rwa [hW₀_eq, mem_singleton_iff] at this
    have hw : w₁ * w₂⁻¹ = 1 := congrArg Subtype.val h1
    rw [mul_inv_eq_one.mp hw]
  -- Around every quotient point choose a metric ball inside a chart with null boundary.
  have hball_exists (z : G ⧸ H) :
      ∃ U : Set G, ∃ O : Set (G ⧸ H),
        IsOpen U ∧ InjOn q U ∧ IsOpen O ∧ z ∈ O ∧ O ⊆ q '' U ∧ ν (frontier O) = 0 := by
    let U : Set G := (fun g ↦ z.out * g) '' W
    have hUopen : IsOpen U := (Homeomorph.mulLeft z.out).isOpenMap _ hWopen
    have hUinj : InjOn q U := hWinj z.out
    have hqUopen : IsOpen (q '' U) := hq_open U hUopen
    have hzU : z ∈ q '' U := ⟨z.out * 1, ⟨1, h1W, rfl⟩, by rw [mul_one, hq_out z]⟩
    obtain ⟨K, hKc, hKnhds, hKU⟩ := exists_compact_subset hqUopen hzU
    obtain ⟨ρ, hρ, hballK⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hKnhds)
    have hρfin : ν (Metric.ball z ρ) < ∞ :=
      (measure_mono hballK).trans_lt hKc.measure_lt_top
    -- Only countably many radii in `(0, ρ)` can have spheres of positive measure.
    have hpos_countable : {r : ℝ | r ∈ Ioo 0 ρ ∧ 0 < ν (Metric.sphere z r)}.Countable := by
      have hsub : {r : ℝ | r ∈ Ioo 0 ρ ∧ 0 < ν (Metric.sphere z r)} ⊆
          ⋃ n : ℕ, {r : ℝ | r ∈ Ioo 0 ρ ∧ ((n : ℝ≥0∞) + 1)⁻¹ ≤ ν (Metric.sphere z r)} := by
        intro r ⟨hr, hpos⟩
        obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt hpos.ne'
        refine mem_iUnion.mpr ⟨n, hr, le_of_lt ?_⟩
        exact (ENNReal.inv_le_inv.mpr (by norm_cast; omega)).trans_lt hn
      refine (Set.countable_iUnion fun n ↦ ?_).mono hsub
      refine Set.Finite.countable ?_
      by_contra hinf
      have hfin_bound : ∀ F : Finset ℝ,
          (↑F : Set ℝ) ⊆ {r : ℝ | r ∈ Ioo 0 ρ ∧ ((n : ℝ≥0∞) + 1)⁻¹ ≤ ν (Metric.sphere z r)} →
          (F.card : ℝ≥0∞) * ((n : ℝ≥0∞) + 1)⁻¹ ≤ ν (Metric.ball z ρ) := by
        intro F hF
        have hdisj : PairwiseDisjoint (F : Set ℝ) (fun r ↦ Metric.sphere z r) := by
          intro r₁ _ r₂ _ hne
          dsimp only [Function.onFun]
          rw [Set.disjoint_left]
          intro y hy₁ hy₂
          rw [Metric.mem_sphere] at hy₁ hy₂
          exact hne (hy₁.symm.trans hy₂)
        have hsum_eq : ν (⋃ r ∈ F, Metric.sphere z r) = ∑ r ∈ F, ν (Metric.sphere z r) :=
          measure_biUnion_finset hdisj fun r _ ↦ Metric.isClosed_sphere.measurableSet
        have hsub_ball : (⋃ r ∈ F, Metric.sphere z r) ⊆ Metric.ball z ρ := by
          refine iUnion₂_subset fun r hr y hy ↦ ?_
          rw [Metric.mem_sphere] at hy
          rw [Metric.mem_ball, hy]
          exact (hF hr).1.2
        calc (F.card : ℝ≥0∞) * ((n : ℝ≥0∞) + 1)⁻¹
            = ∑ _r ∈ F, ((n : ℝ≥0∞) + 1)⁻¹ := by simp
          _ ≤ ∑ r ∈ F, ν (Metric.sphere z r) := Finset.sum_le_sum fun r hr ↦ (hF hr).2
          _ = ν (⋃ r ∈ F, Metric.sphere z r) := hsum_eq.symm
          _ ≤ ν (Metric.ball z ρ) := measure_mono hsub_ball
      obtain ⟨M, hM⟩ := exists_nat_gt ((ν (Metric.ball z ρ)).toReal * ((n : ℝ) + 1))
      obtain ⟨F, hFsub, hFcard⟩ := Set.Infinite.exists_subset_card_eq hinf M
      have hle := hfin_bound F hFsub
      rw [hFcard] at hle
      have hle' := ENNReal.toReal_mono hρfin.ne hle
      rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv,
        ENNReal.toReal_add (ENNReal.natCast_ne_top n) ENNReal.one_ne_top,
        ENNReal.toReal_natCast, ENNReal.toReal_one] at hle'
      have hpos_n : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hM' : (M : ℝ) ≤ (ν (Metric.ball z ρ)).toReal * ((n : ℝ) + 1) := by
        rwa [mul_inv_le_iff₀ hpos_n] at hle'
      linarith
    have hnot_sub : ¬ Ioo 0 ρ ⊆ {r : ℝ | r ∈ Ioo 0 ρ ∧ 0 < ν (Metric.sphere z r)} := by
      intro hsub
      have hcard : Cardinal.mk (Ioo (0 : ℝ) ρ) ≤ Cardinal.aleph0 :=
        Cardinal.mk_le_aleph0_iff.mpr (hpos_countable.mono hsub)
      rw [Cardinal.mk_Ioo_real hρ] at hcard
      exact not_lt.mpr hcard Cardinal.aleph0_lt_continuum
    obtain ⟨r, hr, hr0⟩ := Set.not_subset.mp hnot_sub
    have hν0 : ν (Metric.sphere z r) = 0 := by
      by_contra hne
      exact hr0 ⟨hr, pos_iff_ne_zero.mpr hne⟩
    refine ⟨U, Metric.ball z r, hUopen, hUinj, Metric.isOpen_ball, Metric.mem_ball_self hr.1, ?_, ?_⟩
    · exact (Metric.ball_subset_ball hr.2.le).trans (hballK.trans hKU)
    · exact measure_mono_null Metric.frontier_ball_subset_sphere hν0
  -- Extract a countable subcover of `G ⧸ H` by chart balls with null boundary.
  let Chart := {p : Set G × Set (G ⧸ H) //
    IsOpen p.1 ∧ InjOn q p.1 ∧ IsOpen p.2 ∧ p.2 ⊆ q '' p.1 ∧ ν (frontier p.2) = 0}
  have : Nonempty Chart := by
    obtain ⟨U, O, h1, h2, h3, _, h5, h6⟩ := hball_exists 1
    exact ⟨⟨(U, O), h1, h2, h3, h5, h6⟩⟩
  obtain ⟨c, hc⟩ := isLindelof_univ.indexed_countable_subcover
    (fun p : Chart ↦ p.val.2) (fun p ↦ p.property.2.2.1) (by
      intro z _
      obtain ⟨U, O, h1, h2, h3, h4, h5, h6⟩ := hball_exists z
      exact mem_iUnion.mpr ⟨⟨(U, O), h1, h2, h3, h5, h6⟩, h4⟩)
  let U (j : ℕ) : Set G := (c j).val.1
  let O (j : ℕ) : Set (G ⧸ H) := (c j).val.2
  have hUopen (j : ℕ) : IsOpen (U j) := (c j).property.1
  have hUinj (j : ℕ) : InjOn q (U j) := (c j).property.2.1
  have hOopen (j : ℕ) : IsOpen (O j) := (c j).property.2.2.1
  have hOsub (j : ℕ) : O j ⊆ q '' U j := (c j).property.2.2.2.1
  have hOfr (j : ℕ) : ν (frontier (O j)) = 0 := (c j).property.2.2.2.2
  let A (j : ℕ) : Set (G ⧸ H) := disjointed O j
  let D : Set G := ⋃ j, q ⁻¹' A j ∩ U j
  have hD_meas : MeasurableSet D := MeasurableSet.iUnion fun j ↦
    (hq.measurable (MeasurableSet.disjointed (fun i ↦ (hOopen i).measurableSet) j)).inter
      (hUopen j).measurableSet
  have hD_bij : Bijective (fun x : D ↦ q (x : G)) := by
    constructor
    · rintro ⟨x, hx⟩ ⟨y, hy⟩ (hxy : q x = q y)
      obtain ⟨m, hxmA, hxmU⟩ := mem_iUnion.mp hx
      obtain ⟨n, hynA, hynU⟩ := mem_iUnion.mp hy
      have hmn : m = n := by
        by_contra hne
        exact Set.disjoint_left.mp (disjoint_disjointed O hne) hxmA (hxy.symm ▸ hynA)
      subst n
      exact Subtype.ext (hUinj m hxmU hynU hxy)
    · intro z
      have hz : z ∈ ⋃ j, A j := by
        rw [iUnion_disjointed]
        exact hc (mem_univ z)
      obtain ⟨j, hj⟩ := mem_iUnion.mp hz
      obtain ⟨x, hxU, hxq⟩ := hOsub j (disjointed_subset O j hj)
      refine ⟨⟨x, mem_iUnion.mpr ⟨j, ?_, hxU⟩⟩, hxq⟩
      change q x ∈ A j
      rwa [hxq]
  -- Open sets `W j` cover the complement of the countable union of boundaries.
  let Wj (j : ℕ) : Set (G ⧸ H) := O j \ ⋃ i < j, closure (O i)
  let W : Set (G ⧸ H) := ⋃ j, Wj j
  have hWj_open (j : ℕ) : IsOpen (Wj j) := by
    refine (hOopen j).sdiff ?_
    have hfinI : ({i : ℕ | i < j}).Finite := Set.finite_lt_nat j
    simpa only [mem_ofPred_eq] using hfinI.isClosed_biUnion fun i _ ↦ isClosed_closure
  have hW_open : IsOpen W := isOpen_iUnion hWj_open
  have hWj_sub_A (j : ℕ) : Wj j ⊆ A j := by
    intro z hz
    dsimp only [A]
    rw [disjointed_eq_inter_compl]
    refine ⟨hz.1, ?_⟩
    simp only [mem_iInter, mem_compl_iff]
    intro i hi hzi
    exact hz.2 (mem_iUnion₂.mpr ⟨i, hi, subset_closure hzi⟩)
  have hWc_null : ν Wᶜ = 0 := by
    have hsub : Wᶜ ⊆ ⋃ k, frontier (O k) := by
      intro z hz
      by_contra hnot
      have hA : z ∈ ⋃ j, A j := by
        rw [iUnion_disjointed]
        exact hc (mem_univ z)
      obtain ⟨j, hj⟩ := mem_iUnion.mp hA
      have hzW : z ∈ Wj j := by
        dsimp only [A] at hj
        rw [disjointed_eq_inter_compl] at hj
        refine ⟨hj.1, fun hcl ↦ ?_⟩
        obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.mp hcl
        have hnotOi : z ∉ O i := by
          have := mem_iInter.mp (mem_iInter.mp hj.2 i) hi
          exact this
        have hfr : z ∈ frontier (O i) := ⟨hzi, by rwa [(hOopen i).interior_eq]⟩
        exact hnot (mem_iUnion.mpr ⟨i, hfr⟩)
      exact hz (mem_iUnion.mpr ⟨j, hzW⟩)
    exact measure_mono_null hsub (measure_iUnion_null hOfr)
  let Vj (j : ℕ) : Set G := q ⁻¹' Wj j ∩ U j
  have hVj_open (j : ℕ) : IsOpen (Vj j) := (hq.isOpen_preimage _ (hWj_open j)).inter (hUopen j)
  have hVj_sub (j : ℕ) : Vj j ⊆ interior D :=
    interior_maximal (fun x hx ↦ mem_iUnion.mpr ⟨j, hWj_sub_A j hx.1, hx.2⟩) (hVj_open j)
  have hqVj (j : ℕ) : q '' Vj j = Wj j := by
    rw [Set.image_preimage_inter, inter_eq_left.mpr (sdiff_subset.trans (hOsub j))]
  have hW_sub_qint : W ⊆ q '' interior D := by
    intro z hz
    obtain ⟨j, hj⟩ := mem_iUnion.mp hz
    rw [← hqVj j] at hj
    obtain ⟨x, hxV, rfl⟩ := hj
    exact ⟨x, hVj_sub j hxV, rfl⟩
  have hqint_null : ν (q '' interior D)ᶜ = 0 :=
    measure_mono_null (compl_subset_compl.mpr hW_sub_qint) hWc_null
  -- The frontier of `D` lies above `Wᶜ`, which is null.
  have hfr_sub : frontier D ⊆ q ⁻¹' Wᶜ := by
    intro x hx
    change q x ∉ W
    intro hqxW
    obtain ⟨j, hqxWj⟩ := mem_iUnion.mp hqxW
    by_cases hxU : x ∈ U j
    · exact hx.2 (hVj_sub j ⟨hqxWj, hxU⟩)
    · rw [← hqVj j] at hqxWj
      obtain ⟨y, hyV, hqyx⟩ := hqxWj
      have hk : x * y⁻¹ ∈ H := by
        have := QuotientGroup.eq.mp hqyx
        simpa [mul_comm] using this
      let h : H := ⟨x * y⁻¹, hk⟩
      have hh1 : (h : G) ≠ 1 := by
        intro h1
        have hxy : x = y := mul_inv_eq_one.mp h1
        exact hxU (hxy ▸ hyV.2)
      let N : Set G := (fun g ↦ (h : G) * g) '' Vj j
      have hNopen : IsOpen N := (Homeomorph.mulLeft (h : G)).isOpenMap _ (hVj_open j)
      have hxN : x ∈ N := ⟨y, hyV, by change x * y⁻¹ * y = x; group⟩
      have hNdisj : Disjoint N D := by
        rw [Set.disjoint_left]
        rintro _ ⟨v, hvV, rfl⟩ hvD
        have hvD' : v ∈ D := interior_subset (hVj_sub j hvV)
        have hqeq : q ((h : G) * v) = q v := by
          rw [mul_comm, hq_mul]
        have heq : (h : G) * v = v :=
          congrArg Subtype.val (hD_bij.1 (a₁ := ⟨_, hvD⟩) (a₂ := ⟨_, hvD'⟩) hqeq)
        exact hh1 (mul_right_cancel (heq.trans (one_mul v).symm))
      exact (Set.disjoint_left.mp hNdisj hxN) (by
        have hnotcl : x ∉ closure D := by
          rw [mem_closure_iff]
          push Not
          exact ⟨N, hNopen, hxN, hNdisj.inter_eq⟩
        exact (hnotcl hx.1).elim)
  have hfr_null : μ (frontier D) = 0 := by
    have hpre_m : MeasurableSet (q ⁻¹' Wᶜ) := (hq.isOpen_preimage _ hW_open).isClosed_compl.measurableSet
    refine measure_mono_null hfr_sub ?_
    rw [weilMeasure_apply_eq_lintegral_count H hH hν hcount hpre_m]
    have hae : (fun z : G ⧸ H ↦ Measure.count {h : H | z.out * (h : G) ∈ q ⁻¹' Wᶜ}) =ᵐ[ν]
        fun _ ↦ 0 := by
      filter_upwards [compl_mem_ae_iff.mpr hWc_null] with z hz
      rw [mem_compl_iff, mem_compl_iff, not_not] at hz
      have hempty : {h : H | z.out * (h : G) ∈ q ⁻¹' Wᶜ} = ∅ := by
        ext h
        simp only [mem_ofPred_eq, mem_preimage, mem_compl_iff, mem_empty_iff_false, iff_false, not_not]
        rwa [hq_mul, hq_out]
      rw [hempty, measure_empty]
    rw [lintegral_congr_ae hae, lintegral_zero]
  have hemb : Topology.IsOpenEmbedding (fun x : interior D ↦ q (x : G)) := by
    refine Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
      (hq.comp continuous_subtype_val) ?_
      (hq_open.comp isOpen_interior.isOpenMap_subtype_val)
    rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
    have heq : (⟨x, interior_subset hx⟩ : D) = ⟨y, interior_subset hy⟩ := hD_bij.1 hxy
    have hval : x = y := congrArg Subtype.val heq
    exact Subtype.ext hval
  exact ⟨D, hD_meas, hD_bij, hfr_null, hemb, hqint_null⟩

end QuotientGroups

/-- Paper: Theorem A.5.2.8, p. 688. A continuous map between Polish spaces sends a
Borel subset on which it is injective to a Borel set. -/
theorem measurableSet_image_of_continuous_injOn_polish {X Y : Type*}
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {f : X → Y} (hf : Continuous f) {E : Set X} (hE : MeasurableSet E)
    (hinj : InjOn f E) :
    MeasurableSet (f '' E) := by
  exact hE.image_of_continuousOn_injOn hf.continuousOn hinj

section Countability

variable {G : Type*} [Group G] [t : TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]

/-- Paper: Remark A.5.2.9, p. 688. In a locally compact Hausdorff space a continuous
real function can separate a point from a closed set, including the empty set. -/
theorem exists_continuous_separating_closed {X : Type*} [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] {A : Set X} (hA : IsClosed A) {x : X} (hx : x ∉ A) :
    ∃ f : C(X, ℝ), f x = 1 ∧ ∀ y ∈ A, f y = 0 := by
  obtain ⟨f, h1, h0, -, -⟩ :=
    exists_continuous_one_zero_of_isCompact isCompact_singleton hA (disjoint_singleton_left.mpr hx)
  exact ⟨f, h1 rfl, fun y hy ↦ h0 hy⟩

section

open scoped Uniformity

/-- Refine a countable identity basis downwards and a covering upwards at dyadic scales. -/
private theorem exists_dyadic_group_basis [FirstCountableTopology G]
    (K : ℕ → Set G) (hK₀ : K 0 ∈ 𝓝 (1 : G)) (hcover : ∀ x : G, ∃ n, x ∈ K n) :
    ∃ U : ℤ → Set G, (𝓝 (1 : G)).HasBasis (fun _ ↦ True) U ∧
      (∀ n, (U n)⁻¹ = U n) ∧ (∀ n, U n * (U n * U n) ⊆ U (n + 1)) ∧
      (∀ x : G, ∃ n, x ∈ U n) ∧
      ((∀ n, IsCompact (K n)) → ∀ n, IsCompact (U n)) := by
  obtain ⟨B, hB⟩ := (𝓝 (1 : G)).exists_antitone_basis
  have step (A : Set G) (hA : A ∈ 𝓝 (1 : G)) (n : ℕ) :
      ∃ V : Set G, V ∈ 𝓝 (1 : G) ∧ IsClosed V ∧ V⁻¹ = V ∧
        V * (V * V) ⊆ A ∧ V ⊆ B n := by
    obtain ⟨D, hD, -, hDi, hDD⟩ := exists_closed_nhds_one_inv_eq_mul_subset (inter_mem hA (hB.mem n))
    obtain ⟨V, hV, hVc, hVi, hVV⟩ := exists_closed_nhds_one_inv_eq_mul_subset hD
    have hVD : V ⊆ D := fun x hx ↦ hVV ⟨x, hx, 1, mem_of_mem_nhds hV, mul_one x⟩
    have hDA : D ⊆ A ∩ B n :=
      fun x hx ↦ hDD ⟨x, hx, 1, mem_of_mem_nhds hD, mul_one x⟩
    exact ⟨V, hV, hVc, hVi, (mul_subset_mul hVD hVV).trans (hDD.trans inter_subset_left),
      hVD.trans (hDA.trans inter_subset_right)⟩
  let V : ℕ → {A : Set G // A ∈ 𝓝 (1 : G)} := Nat.rec
    ⟨K 0 ∪ (K 0)⁻¹, Filter.mem_of_superset hK₀ subset_union_left⟩
    (fun n A ↦ ⟨(step A.val A.property n).choose, (step A.val A.property n).choose_spec.1⟩)
  let W : ℕ → Set G := Nat.rec (V 0).val
    (fun n A ↦ A * (A * A) ∪ (K n ∪ (K n)⁻¹))
  have hstep (n : ℕ) := (step (V n).val (V n).property n).choose_spec
  have hVmul (n : ℕ) : (V (n + 1)).val * ((V (n + 1)).val * (V (n + 1)).val) ⊆ (V n).val :=
    (hstep n).2.2.2.1
  have hVsub (n : ℕ) : (V (n + 1)).val ⊆ (V n).val := fun x hx ↦
    hVmul n ⟨x, hx, 1, ⟨1, mem_of_mem_nhds (V (n+1)).property, 1,
      mem_of_mem_nhds (V (n+1)).property, one_mul 1⟩, mul_one x⟩
  have hsymm (A : Set G) : (A ∪ A⁻¹)⁻¹ = A ∪ A⁻¹ := by
    change Inv.inv ⁻¹' (A ∪ A⁻¹) = _
    rw [preimage_union]
    change A⁻¹ ∪ (A⁻¹)⁻¹ = _
    rw [inv_inv, union_comm]
  have hVinv (n : ℕ) : ((V n).val)⁻¹ = (V n).val := by
    cases n with
    | zero => exact hsymm _
    | succ n => exact (hstep n).2.2.1
  have hWnhds (n : ℕ) : W n ∈ 𝓝 (1 : G) := by
    induction n with
    | zero => exact (V 0).property
    | succ n ih =>
      refine Filter.mem_of_superset ih (fun x hx ↦ subset_union_left ?_)
      have h1 := mem_of_mem_nhds ih
      exact ⟨x, hx, 1, ⟨1, h1, 1, h1, one_mul 1⟩, mul_one x⟩
  have hWinv (n : ℕ) : (W n)⁻¹ = W n := by
    induction n with
    | zero => exact hVinv 0
    | succ n ih =>
      change (W n * (W n * W n) ∪ (K n ∪ (K n)⁻¹))⁻¹ = _
      change Inv.inv ⁻¹' (_ ∪ _) = _
      rw [preimage_union]
      change (W n * (W n * W n))⁻¹ ∪ (K n ∪ (K n)⁻¹)⁻¹ = _
      rw [hsymm, mul_inv_rev, mul_inv_rev, ih, mul_assoc]
  let U : ℤ → Set G
    | .ofNat n => W n
    | .negSucc n => (V (n + 1)).val
  refine ⟨U, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun A ↦ ⟨fun hA ↦ ?_, ?_⟩⟩
    · obtain ⟨n, hn⟩ := hB.mem_iff.mp hA
      exact ⟨Int.negSucc n, trivial, (hstep n).2.2.2.2.trans hn⟩
    · rintro ⟨(n | n), -, hn⟩
      · exact Filter.mem_of_superset (hWnhds _) hn
      · exact Filter.mem_of_superset (V (n+1)).property hn
  · intro n
    cases n with
    | ofNat n => exact hWinv n
    | negSucc n => exact hVinv (n+1)
  · intro n
    cases n with
    | ofNat n => exact subset_union_left
    | negSucc n =>
      cases n with
      | zero => exact hVmul 0
      | succ n => exact hVmul (n+1)
  · intro x
    obtain ⟨n, hn⟩ := hcover x
    exact ⟨Int.ofNat (n + 1), subset_union_right (subset_union_left hn)⟩
  · intro hK
    have h₀ : IsCompact (V 0).val := (hK 0).union (hK 0).inv
    have hWc (n : ℕ) : IsCompact (W n) := by
      induction n with
      | zero => exact h₀
      | succ n ih => exact (ih.mul (ih.mul ih)).union ((hK n).union (hK n).inv)
    have hVc (n : ℕ) : IsCompact (V n).val := by
      induction n with
      | zero => exact h₀
      | succ n ih => exact ih.of_isClosed_subset (hstep n).2.1 (hVsub n)
    intro n
    cases n with
    | ofNat n => exact hWc n
    | negSucc n => exact hVc (n+1)

/-- The path metric of a dyadic group basis is left invariant and its balls refine the basis. -/
private theorem invariant_metric_of_dyadic_basis
    (U : ℤ → Set G) (hB : (𝓝 (1 : G)).HasBasis (fun _ ↦ True) U)
    (hInv : ∀ n, (U n)⁻¹ = U n) (hMul : ∀ n, U n * (U n * U n) ⊆ U (n + 1))
    (hCover : ∀ x : G, ∃ n, x ∈ U n) :
    ∃ d : MetricSpace G, d.toUniformSpace.toTopologicalSpace = t ∧
      (∀ g x y : G, d.dist (g * x) (g * y) = d.dist x y) ∧
      ∀ (x y : G) (n : ℤ), d.dist x y < (2 : ℝ) ^ n / 2 → x⁻¹ * y ∈ U n := by
  have hTwo : (1 : ℝ≥0) < 2 := one_lt_two
  have hOne (n : ℤ) : (1 : G) ∈ U n := mem_of_mem_nhds (hB.mem_of_mem trivial)
  have hMono : Monotone U := monotone_int_of_le_succ fun n x hx ↦
    hMul n ⟨x, hx, 1, ⟨1, hOne n, 1, hOne n, one_mul 1⟩, mul_one x⟩
  let D (g : G) : ℝ≥0 := ⨅ n : {n : ℤ // g ∈ U n}, (2 : ℝ≥0) ^ n.val
  have hDle {g : G} {n : ℤ} (h : g ∈ U n) : D g ≤ (2 : ℝ≥0) ^ n :=
    ciInf_le (f := fun m : {m : ℤ // g ∈ U m} ↦ (2 : ℝ≥0) ^ m.val)
      (OrderBot.bddBelow _) ⟨n, h⟩
  have hDlt {g : G} {n : ℤ} (h : D g < (2 : ℝ≥0) ^ n) : g ∈ U (n - 1) := by
    let : Nonempty {n : ℤ // g ∈ U n} := nonempty_subtype.mpr (hCover g)
    obtain ⟨m, hm⟩ := exists_lt_of_ciInf_lt h
    have hmn := (zpow_right_strictMono₀ hTwo).lt_iff_lt.mp hm
    exact hMono (show m.val ≤ n - 1 by omega) m.property
  have hsmall (ε : ℝ≥0) (hε : 0 < ε) : ∃ n : ℤ, (2 : ℝ≥0) ^ n < ε := by
    obtain ⟨n, hn, _⟩ := exists_mem_Ico_zpow hε hTwo
    exact ⟨n - 1, ((zpow_right_strictMono₀ hTwo) (by omega : n - 1 < n)).trans_le hn⟩
  have hDzero : D 1 = 0 := by
    by_contra! h
    obtain ⟨n, hn⟩ := hsmall _ (pos_iff_ne_zero.mpr h)
    exact (not_lt_of_ge (hDle (hOne n))) hn
  have hDinv (x : G) : D x⁻¹ = D x := by
    have h (n : ℤ) : x⁻¹ ∈ U n ↔ x ∈ U n := by
      change x ∈ (U n)⁻¹ ↔ x ∈ U n
      rw [hInv]
    let e := Equiv.subtypeEquivRight h
    change (⨅ n : {n : ℤ // x⁻¹ ∈ U n}, (2 : ℝ≥0) ^ n.val) = D x
    have he (n : {n : ℤ // x⁻¹ ∈ U n}) : (e n).val = n.val := by
      change (Equiv.subtypeEquivRight h n).val = n.val
      rw [Equiv.subtypeEquivRight_apply]
    simpa only [D, he] using (e.iInf_comp (g := fun n ↦ (2 : ℝ≥0) ^ n.val))
  let p (x y : G) := D (x⁻¹ * y)
  have hp₀ (x : G) : p x x = 0 := by simpa only [p, inv_mul_cancel] using hDzero
  have hpSymm (x y : G) : p x y = p y x := by
    simpa only [p, mul_inv_rev, inv_inv] using (hDinv (x⁻¹ * y)).symm
  have hpInv (a x y : G) : p (a * x) (a * y) = p x y := by
    simp only [p, mul_inv_rev, mul_assoc, inv_mul_cancel_left]
  have hpTriple (x y z w : G) : p x w ≤ 2 * max (p x y) (max (p y z) (p z w)) := by
    let m := max (p x y) (max (p y z) (p z w))
    have hstep {n : ℤ} (hn : m < (2 : ℝ≥0) ^ n) : p x w ≤ (2 : ℝ≥0) ^ n := by
      have hxy := hDlt ((le_max_left _ _ : p x y ≤ m).trans_lt hn)
      have hyz := hDlt (((le_max_left _ _).trans (le_max_right _ _) : p y z ≤ m).trans_lt hn)
      have hzw := hDlt (((le_max_right _ _).trans (le_max_right _ _) : p z w ≤ m).trans_lt hn)
      have h := hMul (n - 1) (Set.mul_mem_mul hxy (Set.mul_mem_mul hyz hzw))
      have hn' : n - 1 + 1 = n := by omega
      simp only [hn', mul_assoc, mul_inv_cancel_left] at h
      exact hDle h
    change p x w ≤ 2 * m
    rcases eq_or_ne m 0 with hm | hm
    · rw [hm, mul_zero]
      by_contra! hh
      obtain ⟨n, hn⟩ := hsmall _ hh
      exact (hstep (hm ▸ zpow_pos (by positivity) n)).not_gt hn
    · obtain ⟨n, hn, hn'⟩ := exists_mem_Ico_zpow (pos_iff_ne_zero.mpr hm) hTwo
      exact (hstep hn').trans (by
        rw [zpow_add_one₀ (by norm_num : (2 : ℝ≥0) ≠ 0), mul_comm]
        exact mul_le_mul_of_nonneg_left hn (by positivity))
  let P := PseudoMetricSpace.ofPreNNDist p hp₀ hpSymm
  let : PseudoMetricSpace G := P
  have hUpper (x y : G) : dist x y ≤ p x y := PseudoMetricSpace.dist_ofPreNNDist_le p hp₀ hpSymm x y
  have hLower (x y : G) : (p x y : ℝ) ≤ 2 * dist x y :=
    PseudoMetricSpace.le_two_mul_dist_ofPreNNDist p hp₀ hpSymm hpTriple x y
  have hclose {x y : G} {n : ℤ} (hn : dist x y < (2 : ℝ) ^ n / 2) : x⁻¹ * y ∈ U n := by
    have h : (p x y : ℝ) < (2 : ℝ) ^ n :=
      (hLower x y).trans_lt ((lt_div_iff₀' zero_lt_two).mp hn)
    exact hMono (show n - 1 ≤ n by omega) (hDlt (by exact_mod_cast h))
  have hUniform : P.toUniformSpace = IsTopologicalGroup.leftUniformSpace G := by
    apply UniformSpace.ext
    change 𝓤 G = comap (fun p : G × G ↦ p.1⁻¹ * p.2) (@nhds G t 1)
    refine Metric.uniformity_basis_dist.ext (hB.comap _) ?_ ?_
    · intro ε hε
      obtain ⟨n, hn⟩ := hsmall ⟨ε, hε.le⟩ hε
      refine ⟨n, trivial, fun xy hxy ↦ (hUpper _ _).trans_lt ?_⟩
      exact_mod_cast (hDle hxy).trans_lt hn
    · intro n _
      exact ⟨(2 : ℝ) ^ n / 2, by positivity, fun xy hxy ↦ hclose hxy⟩
  let u : UniformSpace G := IsTopologicalGroup.leftUniformSpace G
  let P' := @PseudoMetricSpace.replaceUniformity G u P (congrArg (fun s : UniformSpace G ↦ @uniformity G s) hUniform.symm)
  let : PseudoMetricSpace G := P'
  let d := MetricSpace.ofT0PseudoMetricSpace G
  refine ⟨d, rfl, ?_, fun _ _ _ ↦ hclose⟩
  intro a x y
  change (P.dist (a*x) (a*y)) = P.dist x y
  simp only [P, PseudoMetricSpace.dist_ofPreNNDist, NNReal.coe_inj]
  symm
  refine (List.map_surjective_iff.mpr (Equiv.mulLeft a).surjective).iInf_congr _ (fun l ↦ ?_)
  change (List.zipWith p (a*x :: l.map (a*·)) (l.map (a*·) ++ [a*y])).sum =
    (List.zipWith p (x :: l) (l ++ [y])).sum
  rw [← List.map_cons, ← List.map_singleton (f := (a*·)), ← List.map_append, List.zipWith_map]
  simp only [hpInv]

end

/-- Paper: Remark A.5.2.9, p. 688. First countability of a Hausdorff topological
group is equivalent to the existence of a compatible left-invariant metric. -/
theorem firstCountable_iff_exists_invariant_metric :
    FirstCountableTopology G ↔ ∃ d : MetricSpace G, d.toUniformSpace.toTopologicalSpace = t ∧
      ∀ g x y : G, d.dist (g * x) (g * y) = d.dist x y := by
  constructor
  · intro h
    obtain ⟨U, hB, hInv, hMul, hCover, -⟩ :=
      exists_dyadic_group_basis (G := G) (fun _ ↦ univ) univ_mem
        (fun _ ↦ ⟨0, mem_univ _⟩)
    obtain ⟨d, hd, hInvD, -⟩ := invariant_metric_of_dyadic_basis U hB hInv hMul hCover
    exact ⟨d, hd, hInvD⟩
  · rintro ⟨d, hd, -⟩
    let : MetricSpace G := d.replaceTopology hd.symm
    infer_instance

/-- Paper: Remark A.5.2.9, p. 688. For a locally compact group, second countability
is equivalent to admitting a compatible left-invariant metric with relatively compact balls. -/
theorem secondCountable_iff_exists_proper_invariant_metric [LocallyCompactSpace G] :
    SecondCountableTopology G ↔ ∃ d : MetricSpace G, d.toUniformSpace.toTopologicalSpace = t ∧
      (∀ g x y : G, d.dist (g * x) (g * y) = d.dist x y) ∧
      ∀ (x : G) (r : ℝ), IsCompact (closure {y : G | d.dist y x < r}) := by
  constructor
  · intro h
    obtain ⟨L, hL, hL₁⟩ := exists_compact_mem_nhds (1 : G)
    let K (n : ℕ) := L ∪ compactCovering G n
    obtain ⟨U, hB, hInv, hMul, hCover, hCompact⟩ :=
      exists_dyadic_group_basis K (mem_of_superset hL₁ subset_union_left)
        (fun x ↦ (exists_mem_compactCovering x).imp fun _ hx ↦ subset_union_right hx)
    obtain ⟨d, hd, hInvD, hBounds⟩ := invariant_metric_of_dyadic_basis U hB hInv hMul hCover
    refine ⟨d, hd, hInvD, fun x r ↦ ?_⟩
    obtain ⟨n, -, hn⟩ := exists_mem_Ico_zpow (x := max (1 : ℝ) (2 * r))
      (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) one_lt_two
    have hr : r < (2 : ℝ) ^ (n + 1) / 2 :=
      (lt_div_iff₀ zero_lt_two).mpr (by simpa only [mul_comm r] using (le_max_right _ _).trans_lt hn)
    have hc := (hCompact (fun m ↦ hL.union (isCompact_compactCovering G m)) (n + 1)).smul x
    refine hc.closure_of_subset ?_
    intro y hy
    have hy' : d.dist x y < (2 : ℝ) ^ (n + 1) / 2 := by
      rw [d.dist_comm x y]
      exact (show d.dist y x < r from hy).trans hr
    exact Set.mem_smul_set.mpr ⟨x⁻¹ * y, hBounds x y _ hy', mul_inv_cancel_left x y⟩
  · rintro ⟨d, hd, -, hCompact⟩
    let : MetricSpace G := d.replaceTopology hd.symm
    let : ProperSpace G := ⟨fun x r ↦ (hCompact x (r + 1)).of_isClosed_subset
      Metric.isClosed_closedBall
      (fun y hy ↦ subset_closure (lt_of_le_of_lt (Metric.mem_closedBall.mp hy)
        (lt_add_one r)))⟩
    infer_instance

/-- Paper: Remark A.5.2.9, p. 688. Relative compactness means that finitely many
left translates of each identity neighborhood suffice to cover the set. -/
theorem isCompact_closure_iff_finite_translates [LocallyCompactSpace G] (A : Set G) :
    IsCompact (closure A) ↔ ∀ U ∈ 𝓝 (1 : G), ∃ K : Finset G, A ⊆ (K : Set G) * U := by
  constructor
  · intro hA U hU
    have hOne : (1 : G) ∈ interior U := mem_interior_iff_mem_nhds.mpr hU
    obtain ⟨K, hK⟩ := hA.elim_finite_subcover (fun x : G ↦ x • interior U)
      (fun x ↦ isOpen_interior.smul x) (fun x _ ↦
        mem_iUnion.mpr ⟨x, Set.mem_smul_set.mpr ⟨1, hOne, mul_one x⟩⟩)
    refine ⟨K, fun x hx ↦ ?_⟩
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hK (subset_closure hx))
    obtain ⟨z, hz, rfl⟩ := Set.mem_smul_set.mp hxy
    exact Set.mul_mem_mul hy (interior_subset hz)
  · intro h
    obtain ⟨U, hU, hUn⟩ := exists_compact_mem_nhds (1 : G)
    obtain ⟨K, hK⟩ := h U hUn
    exact (K.finite_toSet.isCompact.mul hU).closure_of_subset hK

/-- Paper: Remark A.5.2.9, p. 688. A second-countable locally compact group has an
exhausting base of relatively compact symmetric open neighborhoods indexed by positive radii.
Products of two members lie in the member indexed by the sum of their radii. -/
theorem exists_symmetric_neighborhood_exhaustion [LocallyCompactSpace G] [SecondCountableTopology G] :
    ∃ U : Ioi (0 : ℝ) → Set G, (𝓝 (1 : G)).HasBasis (fun _ ↦ True) U ∧
      (∀ r, IsOpen (U r) ∧ IsCompact (closure (U r)) ∧ (U r)⁻¹ = U r) ∧
      (∀ r s, U r * U s ⊆ U ⟨r.val + s.val, add_pos r.property s.property⟩) ∧ (⋃ r, U r) = univ := by
  obtain ⟨d, hd, hInv, hCompact⟩ :=
    (secondCountable_iff_exists_proper_invariant_metric (G := G)).mp inferInstance
  let : MetricSpace G := d.replaceTopology hd.symm
  have hleft (a x y : G) : dist (a * x) (a * y) = dist x y := hInv a x y
  let U (r : Ioi (0 : ℝ)) := Metric.ball (1 : G) r.val
  refine ⟨U, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun A ↦ Metric.nhds_basis_ball.mem_iff.trans ?_⟩
    exact ⟨fun ⟨r, hr, hsub⟩ ↦ ⟨⟨r, hr⟩, trivial, hsub⟩,
      fun ⟨r, _, hsub⟩ ↦ ⟨r.val, r.property, hsub⟩⟩
  · intro r
    refine ⟨Metric.isOpen_ball, hCompact 1 r.val, ?_⟩
    ext x
    change dist x⁻¹ (1 : G) < r.val ↔ dist x (1 : G) < r.val
    rw [← hleft x, mul_inv_cancel, mul_one, dist_comm]
  · rintro r s _ ⟨x, hx, y, hy, rfl⟩
    change dist (x * y) 1 < r.val + s.val
    have hxy : dist (x * y) x = dist y (1 : G) := by simpa only [mul_one] using hleft x y 1
    exact (dist_triangle _ x _).trans_lt (by rw [hxy, add_comm]; exact add_lt_add hx hy)
  · apply eq_univ_of_forall
    intro x
    exact mem_iUnion.mpr ⟨⟨dist x (1 : G) + 1, by exact add_pos_of_nonneg_of_pos dist_nonneg zero_lt_one⟩, Metric.mem_ball.mpr (lt_add_one _)⟩

end Countability

/-- Paper: Lemma A.5.2.10, p. 689. A Borel partial transversal to a free proper action
of a countable discrete abelian group extends to a Borel transversal. -/
theorem exists_borel_orbit_transversal {X H : Type*}
    [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] [CommGroup H] [TopologicalSpace H] [DiscreteTopology H]
    [Countable H] [MulAction H X] [ProperSMul H X] [IsCancelSMul H X]
    {E : Set X} (hE : MeasurableSet E)
    (hinj : InjOn (Quotient.mk (MulAction.orbitRel H X)) E) :
    ∃ F : Set X, MeasurableSet F ∧ E ⊆ F ∧
      Bijective (fun x : F ↦ Quotient.mk (MulAction.orbitRel H X) (x : X)) := by
  classical
  let q := Quotient.mk (MulAction.orbitRel H X)
  let : ProperlyDiscontinuousSMul H X :=
    properlyDiscontinuousSMul_iff_properSMul.mpr inferInstance
  have hlocal : IsLocallyInjective q :=
    isLocalHomeomorph_quotientMk_of_properlyDiscontinuousSMul.isLocallyInjective
  let OpenInj := {s : Set X // IsOpen s ∧ InjOn q s}
  let : Nonempty OpenInj := ⟨⟨∅, isOpen_empty, injOn_empty q⟩⟩
  obtain ⟨V, hV⟩ := isLindelof_univ.indexed_countable_subcover
    (Subtype.val : OpenInj → Set X) (fun s ↦ s.property.1) (by
      intro x _
      obtain ⟨s, ho, hx, hi⟩ := hlocal x
      exact mem_iUnion.mpr ⟨⟨s, ho, hi⟩, hx⟩)
  let U : ℕ → Set X := fun
    | 0 => E
    | n + 1 => (V n).val
  have hU (n : ℕ) : MeasurableSet (U n) ∧ InjOn q (U n) := by
    cases n with
    | zero => exact ⟨hE, hinj⟩
    | succ n => exact ⟨(V n).property.1.measurableSet, (V n).property.2⟩
  let Q (n : ℕ) := q '' U n
  have hsat (n : ℕ) : MeasurableSet (q ⁻¹' Q n) := by
    rw [show q ⁻¹' Q n = ⋃ g : H, (g • ·) '' U n from
      MulAction.quotient_preimage_image_eq_union_mul (U n)]
    exact MeasurableSet.iUnion fun g ↦
      (Homeomorph.smul g).measurableEmbedding.measurableSet_image.mpr (hU n).1
  -- Use the first set meeting each orbit, with `E` in position zero.
  let F := ⋃ n, U n ∩ q ⁻¹' disjointed Q n
  have hF : MeasurableSet F := MeasurableSet.iUnion fun n ↦ (hU n).1.inter (by
    simp only [disjointed_eq_inter_compl, preimage_inter, preimage_iInter, preimage_compl]
    exact (hsat n).inter (MeasurableSet.iInter fun j ↦
      MeasurableSet.iInter fun _ ↦ (hsat j).compl))
  refine ⟨F, hF, fun x hx ↦ mem_iUnion.mpr ⟨0, hx, ?_⟩, ⟨?_, ?_⟩⟩
  · change q x ∈ disjointed Q 0
    rw [show disjointed Q 0 = Q 0 from disjointed_bot Q]
    exact mem_image_of_mem q hx
  · rintro ⟨x, hx⟩ ⟨y, hy⟩ (hxy : q x = q y)
    obtain ⟨m, hxm, hqx⟩ := mem_iUnion.mp hx
    obtain ⟨n, hyn, hqy⟩ := mem_iUnion.mp hy
    have hmn : m = n := by
      by_contra hne
      exact (Set.disjoint_left.mp (disjoint_disjointed Q hne)) hqx (hxy.symm ▸ hqy)
    subst n
    exact Subtype.ext ((hU m).2 hxm hyn hxy)
  · intro z
    obtain ⟨x, rfl⟩ := Quotient.mk_surjective z
    obtain ⟨n, hn⟩ := mem_iUnion.mp (hV (mem_univ x))
    have hx : q x ∈ ⋃ n, disjointed Q n := by
      rw [iUnion_disjointed]
      exact mem_iUnion.mpr ⟨n + 1, mem_image_of_mem q hn⟩
    obtain ⟨m, hm⟩ := mem_iUnion.mp hx
    obtain ⟨y, hy, hyx⟩ := disjointed_subset Q m hm
    have hqy : q y ∈ disjointed Q m := hyx.symm ▸ hm
    exact ⟨⟨y, mem_iUnion.mpr ⟨m, hy, hqy⟩⟩, hyx⟩

-- Paper: Remark A.5.2.11, p. 691. Klee's “countable complete system of neighborhoods”
-- means a countable neighborhood base. See Filter.isCountablyGenerated_iff_exists_antitone_basis.

-- Use the same ambient measurable spaces as the Tamagawa measures in §A.3.
attribute [local instance] instMeasurableSpaceCompletion_riemannMasullo
  instMeasurableSpaceAdicCompletionRingOfIntegers_riemannMasullo
  instMeasurableSpaceInfiniteAdeleRing_riemannMasullo instMeasurableSpaceSAdeleRing
  instMeasurableSpaceIdeleGroupRingOfIntegers_riemannMasullo
  instMeasurableSpaceIdeleClassGroupRingOfIntegers_riemannMasullo

section Ideles

open NumberField InfinitePlace.Completion
open NumberField.Units.dirichletUnitTheorem
open IsDedekindDomain

variable (F : Type*) [Field F] [NumberField F]

local notation "𝕀∞" => (InfiniteAdeleRing F)ˣ
local notation "N∞" => MonoidHom.ker (infiniteIdeleNorm F)
local notation "N₁" => MonoidHom.ker (ideleNorm F)
local notation "atInfinity" => Units.map (RingHom.toMonoidHom (RingHom.fst _ _))

variable (b : Module.Basis (Fin (Units.rank F)) ℤ (Additive ((𝓞 F)ˣ ⧸ Units.torsion F)))

-- Equations (A.5.2.7)–(A.5.2.10) recall the domains already defined in §A.2.3.

/-- Paper: (A.5.2.11)–(A.5.2.12), p. 692. Translate the regulator
parallelotope by minus one half of the sum of its basis vectors.
Deviation: As in §A.2.3, logarithmic coordinates omit one infinite place. -/
def centeredRegulatorParallelotope : Set (logSpace F) :=
  (-∑ i, (1 / 2 : ℝ) • Units.logEmbeddingQuot F (b i)) +ᵥ regulatorParallelotope F b

/-- Paper: (A.5.2.11)–(A.5.2.12), p. 692. On one basis direction the centered
parallelotope includes coefficients from minus one half up to one half, excluding the latter. -/
theorem centeredRegulatorParallelotope_basis_line (i : Fin (Units.rank F)) (t : ℝ) :
    t • Units.logEmbeddingQuot F (b i) ∈ centeredRegulatorParallelotope F b ↔
      t ∈ Ico (-1 / 2 : ℝ) (1 / 2) := by
  classical
  obtain ⟨B, hP, hB⟩ : ∃ B : Module.Basis (Fin (Units.rank F)) ℝ (logSpace F),
      regulatorParallelotope F b = ZSpan.fundamentalDomain B ∧
        ∀ j, Units.logEmbeddingQuot F (b j) = B j := by
    refine ⟨_, rfl, fun j ↦ ?_⟩
    rw [Module.Basis.ofZLatticeBasis_apply]
    rfl
  simp only [centeredRegulatorParallelotope, hP, hB]
  rw [Set.mem_vadd_set_iff_neg_vadd_mem, neg_neg, vadd_eq_add, ZSpan.mem_fundamentalDomain]
  simp only [map_add, map_sum, map_smul, Module.Basis.repr_self, Finsupp.coe_add,
    Finsupp.finsetSum_apply, Finsupp.smul_apply, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
    Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Set.mem_Ico]
  constructor
  · intro h
    have := h i
    simp only [ite_true] at this
    constructor <;> linarith [this.1, this.2]
  · intro ht j
    split_ifs <;> constructor <;> linarith [ht.1, ht.2]

variable (v₀ : InfinitePlace F) (σ : ℂ ≃ₐ[ℝ] ℂ)

local notation "atPlace" => Units.map (RingHom.toMonoidHom (Pi.evalRingHom InfinitePlace.Completion v₀))

/-- Paper: (A.5.2.14), p. 692. The centered angular sector has width two pi
divided by the number of roots of unity.
Deviation: We use the principal argument, so the two intervals in the paper are one
half-open interval centered at zero. -/
def inCenteredTorsionSector (x : v₀.Completionˣ) : Prop :=
  (σ (extensionEmbedding v₀ x.val)).arg ∈
    Ico (-Real.pi / (Units.torsionOrder F : ℝ)) (Real.pi / (Units.torsionOrder F : ℝ))

/-- Paper: (A.5.2.14), p. 692. At a real place the centered angular sector
picks out the positive component. -/
theorem inCenteredTorsionSector_real (hv : v₀.IsReal) (x : v₀.Completionˣ) :
    inCenteredTorsionSector F v₀ σ x ↔ 0 < extensionEmbeddingOfIsReal hv x.val := by
  have hn : (0 : ℝ) < Units.torsionOrder F := by exact_mod_cast Units.torsionOrder_pos F
  have hr : extensionEmbeddingOfIsReal hv x.val ≠ 0 := (x.isUnit.map _).ne_zero
  have hσ : σ (extensionEmbedding v₀ x.val) = (extensionEmbeddingOfIsReal hv x.val : ℂ) := by
    rw [← extensionEmbeddingOfIsReal_apply hv]
    exact σ.commutes _
  unfold inCenteredTorsionSector
  rw [hσ]
  rcases hr.lt_or_gt with h | h
  · rw [Complex.arg_ofReal_of_neg h]
    have hle : Real.pi / Units.torsionOrder F ≤ Real.pi := by
      rw [div_le_iff₀ hn]
      have : (1 : ℝ) ≤ Units.torsionOrder F := by exact_mod_cast Units.torsionOrder_pos F
      nlinarith [Real.pi_pos]
    exact iff_of_false (fun h' ↦ absurd h'.2 (not_lt.mpr hle)) (not_lt.mpr h.le)
  · rw [Complex.arg_ofReal_of_nonneg h.le]
    refine iff_of_true ⟨?_, by positivity⟩ h
    rw [neg_div]
    exact neg_nonpos.mpr (by positivity)

/-- Paper: (A.5.2.14), p. 692. The centered archimedean domain is cut out by
the centered regulator parallelotope and the centered angular sector. -/
def centeredInfiniteIdeleDomain : Set N∞ :=
  {g | (fun w : {w : InfinitePlace F // w ≠ w₀} ↦ infiniteIdeleLog F g.val w.val) ∈
    centeredRegulatorParallelotope F b ∧ inCenteredTorsionSector F v₀ σ (atPlace g.val)}

/-- Paper: (A.5.2.13), p. 692. The norm-one integral ideles whose
archimedean component lies in the centered domain form the set B_F¹. -/
def centeredIntegralIdeleDomain : Set N₁ :=
  {g | g.val ∈ (Units.map (integralAdelesOutside F ∅).subtype.toMonoidHom).range ∧
    atInfinity g.val ∈ (N∞).subtype '' centeredInfiniteIdeleDomain F b v₀ σ}

/-- Paper: (A.5.2.13), p. 692. The identity idele belongs to the centered integral domain. -/
theorem one_mem_centeredIntegralIdeleDomain :
    1 ∈ centeredIntegralIdeleDomain F b v₀ σ := by
  classical
  obtain ⟨B, hP, hB⟩ : ∃ B : Module.Basis (Fin (Units.rank F)) ℝ (logSpace F),
      regulatorParallelotope F b = ZSpan.fundamentalDomain B ∧
        ∀ j, Units.logEmbeddingQuot F (b j) = B j := by
    refine ⟨_, rfl, fun j ↦ ?_⟩
    rw [Module.Basis.ofZLatticeBasis_apply]
    rfl
  have hn : (0 : ℝ) < Units.torsionOrder F := by exact_mod_cast Units.torsionOrder_pos F
  have hlog : (fun w : {w : InfinitePlace F // w ≠ w₀} ↦
      infiniteIdeleLog F (1 : N∞).val w.val) = 0 := by
    funext w
    show (w.val.mult : ℝ) * Real.log ‖(1 : w.val.Completion)‖ = 0
    simp
  have hdom : (1 : N∞) ∈ centeredInfiniteIdeleDomain F b v₀ σ := by
    refine ⟨?_, ?_⟩
    · rw [hlog]
      simp only [centeredRegulatorParallelotope, hP, hB]
      rw [Set.mem_vadd_set_iff_neg_vadd_mem, neg_neg, vadd_eq_add, add_zero,
        ZSpan.mem_fundamentalDomain]
      intro j
      simp only [map_sum, map_smul, Module.Basis.repr_self, Finsupp.finsetSum_apply,
        Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true, Set.mem_Ico]
      norm_num
    · show (σ (extensionEmbedding v₀ (1 : v₀.Completion))).arg ∈ _
      rw [map_one, map_one, Complex.arg_one, Set.mem_Ico, neg_div]
      exact ⟨neg_nonpos.mpr (by positivity), by positivity⟩
  exact ⟨⟨1, map_one _⟩, 1, hdom, by simp⟩

variable (S : Finset (HeightOneSpectrum (𝓞 F)))

local notation "Oₛ(" F ", " S ")" => Set.integer (S : Set (HeightOneSpectrum (𝓞 F))) F
local notation "Nₛ" => MonoidHom.ker (sIdeleNorm F S)
local notation "sRank(" F ", " S ")" => (Fintype.card (InfinitePlace F) + Finset.card S - 1)
local notation "unitAtS" => MonoidHom.comp (Units.map (RingHom.toMonoidHom (adeleProjection F S)))
  (MonoidHom.comp (Units.map (RingHom.toMonoidHom (Subring.subtype (integralAdelesOutside F S))))
    (Units.map (RingHom.toMonoidHom (integralAdeleDiagonal F S))))

variable (bₛ : Module.Basis (Fin sRank(F, S)) ℤ (Additive (Oₛ(F, S)ˣ ⧸ CommGroup.torsion Oₛ(F, S)ˣ)))

/-- Paper: (A.5.2.18), p. 693. The S-regulator parallelotope consists of sums
of logarithms of S-unit basis lifts modulo torsion, with coefficients in the centered
half-open unit interval. -/
def centeredSRegulatorParallelotope : Set (InfinitePlace F ⊕ S → ℝ) :=
  {y | ∃ t : Fin sRank(F, S) → ℝ, (∀ i, t i ∈ Ico (-1 / 2 : ℝ) (1 / 2)) ∧
    y = ∑ i, t i • sIdeleLog F S (unitAtS (bₛ i).toMul.out)}

/-- The logarithm on diagonal S-units, viewed as a homomorphism to an additive space. -/
private def sUnitLogHom : Oₛ(F, S)ˣ →* Multiplicative (InfinitePlace F ⊕ S → ℝ) where
  toFun u := Multiplicative.ofAdd (sIdeleLog F S (unitAtS u))
  map_one' := by
    change sIdeleLog F S (unitAtS 1) = 0
    rw [map_one]
    funext v
    rcases v with v | v
    · change (v.mult : ℝ) * Real.log ‖(1 : v.Completion)‖ = 0
      simp
    · change Real.log ‖(1 : v.val.adicCompletion F)‖ = 0
      simp
  map_mul' u w := by
    change sIdeleLog F S (unitAtS (u * w)) =
      sIdeleLog F S (unitAtS u) + sIdeleLog F S (unitAtS w)
    rw [map_mul]
    let g := unitAtS u
    let h := unitAtS w
    change sIdeleLog F S (g * h) = sIdeleLog F S g + sIdeleLog F S h
    funext v
    rcases v with v | v
    · have hne (a : (SAdeleRing F S)ˣ) : a.val.1 v ≠ 0 :=
        ((a.isUnit.map (RingHom.fst _ _)).map (Pi.evalRingHom _ v)).ne_zero
      change (v.mult : ℝ) * Real.log ‖g.val.1 v * h.val.1 v‖ =
        v.mult * Real.log ‖g.val.1 v‖ + v.mult * Real.log ‖h.val.1 v‖
      rw [norm_mul, Real.log_mul (norm_ne_zero_iff.mpr (hne g)) (norm_ne_zero_iff.mpr (hne h)),
        mul_add]
    · have hne (a : (SAdeleRing F S)ˣ) : a.val.2 v ≠ 0 :=
        ((a.isUnit.map (RingHom.snd _ _)).map (Pi.evalRingHom _ v)).ne_zero
      change Real.log ‖g.val.2 v * h.val.2 v‖ =
        Real.log ‖g.val.2 v‖ + Real.log ‖h.val.2 v‖
      rw [norm_mul, Real.log_mul (norm_ne_zero_iff.mpr (hne g)) (norm_ne_zero_iff.mpr (hne h))]

/-- Diagonal S-units with logarithms in a sufficiently small ball are finite in number. -/
private theorem sUnitLog_finite_near_zero :
    {u : Oₛ(F, S)ˣ | ‖sIdeleLog F S (unitAtS u)‖ ≤ Real.log 2 / 2}.Finite := by
  let value (u : Oₛ(F, S)ˣ) : F := u.val.val
  have hinj : Injective value := fun _ _ h ↦ Units.ext (Subtype.ext h)
  let r : ℝ := Real.log 2 / 2
  refine Set.Finite.of_finite_image ?_ hinj.injOn
  refine (Embeddings.finite_of_norm_le F ℂ (Real.exp r)).subset ?_
  rintro _ ⟨u, hu, rfl⟩
  have hne : value u ≠ 0 := (u.isUnit.map (Oₛ(F, S)).val).ne_zero
  have hcoord (v : InfinitePlace F ⊕ S) : sIdeleLog F S (unitAtS u) v ≤ r :=
    (le_abs_self _).trans ((norm_le_pi_norm (sIdeleLog F S (unitAtS u)) v).trans hu)
  refine ⟨?_, (InfinitePlace.le_iff_le (value u) (Real.exp r)).mp ?_⟩
  · -- At the selected finite places a norm less than two is at most one.
    have hval (v : HeightOneSpectrum (𝓞 F)) : v.valuation F (value u) ≤ 1 := by
      by_cases hv : v ∈ S
      · let x : v.adicCompletion F := algebraMap F _ (value u)
        have hxne : x ≠ 0 := (map_ne_zero_iff _ (RingHom.injective _)).mpr hne
        have hxlog : Real.log ‖x‖ ≤ r := hcoord (Sum.inr ⟨v, hv⟩)
        have hxlt : ‖x‖ < 2 := (Real.log_lt_log_iff (norm_pos_iff.mpr hxne) (by norm_num)).mp
          (hxlog.trans_lt (by dsimp [r]; linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]))
        have hx : ‖x‖ ≤ 1 := le_of_not_gt fun h ↦
          (not_le_of_gt hxlt) (FinitePlace.two_le_norm_of_one_lt_norm (K := F) (v := v) x h)
        rw [← HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
        exact Valued.toNormedField.norm_le_one_iff.mp hx
      · exact u.val.property v hv
    obtain ⟨a, ha⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one F (value u) hval
    exact ha ▸ a.isIntegral_coe
  · intro v
    have hlog : (v.mult : ℝ) * Real.log (v (value u)) ≤ r := by
      have hv := hcoord (Sum.inl v)
      change (v.mult : ℝ) * Real.log ‖algebraMap F v.Completion (value u)‖ ≤ r at hv
      rw [InfinitePlace.coe_apply]
      simpa only [AbsoluteValue.Completion.algebraMap_def, AbsoluteValue.Completion.norm_coe,
        WithAbs.algebraMap_right_apply, Algebra.algebraMap_self_apply, WithAbs.ofAbs_toAbs] using hv
    have hr : 0 ≤ r := div_nonneg (Real.log_nonneg (by norm_num)) (by norm_num)
    have hm : (1 : ℝ) ≤ v.mult := by exact_mod_cast v.mult_pos
    apply (Real.log_le_iff_le_exp (v.pos_iff.mpr hne)).mp
    rw [mul_comm, ← le_div_iff₀ (lt_of_lt_of_le (by norm_num) hm)] at hlog
    exact hlog.trans (div_le_self hr hm)

/-- The logarithm vectors of a ℤ-basis of the S-units modulo torsion are linearly independent
over ℝ. A private lemma with the same statement stands in `AppA_AlgebraicNT/Sec2b.lean`. -/
theorem sUnitLog_basis_linearIndependent :
    LinearIndependent ℝ (fun i ↦ sIdeleLog F S (unitAtS (bₛ i).toMul.out)) := by
  let L := sUnitLogHom F S
  have hr : 0 < Real.log 2 / 2 := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  have hfinite := sUnitLog_finite_near_zero F S
  -- The kernel is finite, and the target has no nontrivial torsion.
  have hker : L.ker = CommGroup.torsion Oₛ(F, S)ˣ := by
    have : Finite L.ker := Set.finite_coe_iff.mpr (hfinite.subset (fun u hu ↦ by
      change sIdeleLog F S (unitAtS u) = 0 at hu
      change ‖sIdeleLog F S (unitAtS u)‖ ≤ _
      rw [hu, norm_zero]
      exact hr.le))
    ext u
    constructor
    · intro hu
      exact (CommGroup.mem_torsion _).mpr
        (L.ker.subtype.isOfFinOrder (isOfFinOrder_of_finite (⟨u, hu⟩ : L.ker)))
    · intro hu
      exact (isOfFinOrder_iff_eq_one (L u)).mp (L.isOfFinOrder hu)
  let q := (QuotientGroup.kerLift L).comp (QuotientGroup.quotientMulEquivOfEq hker.symm).toMonoidHom
  let f := q.toAdditiveLeft.toIntLinearMap
  have hf : Injective f :=
    (QuotientGroup.kerLift_injective L).comp (QuotientGroup.quotientMulEquivOfEq hker.symm).injective
  have hmk (u : Oₛ(F, S)ˣ) :
      f (Additive.ofMul (QuotientGroup.mk u)) = sIdeleLog F S (unitAtS u) := rfl
  let v (i : Fin sRank(F, S)) := sIdeleLog F S (unitAtS (bₛ i).toMul.out)
  change LinearIndependent ℝ v
  have hv : f ∘ bₛ = v := by
    funext i
    have hi := hmk (bₛ i).toMul.out
    rw [show QuotientGroup.mk (bₛ i).toMul.out = (bₛ i).toMul from Quotient.out_eq' _] at hi
    exact hi
  have hli : LinearIndependent ℤ v := by
    rw [← hv]
    exact bₛ.linearIndependent.map' f (LinearMap.ker_eq_bot.mpr hf)
  have hspan : Submodule.span ℤ (Set.range v) = f.range := by
    rw [← hv, Set.range_comp, ← Submodule.map_span, bₛ.span_eq, Submodule.map_top]
  -- The finite intersection with a neighborhood of zero makes the range discrete.
  have hdisc : DiscreteTopology (Submodule.span ℤ (Set.range v)) := by
    rw [hspan]
    refine discreteTopology_of_isOpen_singleton_zero
      (isOpen_singleton_of_finite_mem_nhds 0 (s := Metric.closedBall 0 (Real.log 2 / 2))
        (Metric.closedBall_mem_nhds _ hr) ?_)
    refine Set.Finite.of_finite_image ?_ Subtype.val_injective.injOn
    refine (hfinite.image (fun u ↦ sIdeleLog F S (unitAtS u))).subset ?_
    rintro _ ⟨⟨_, ⟨a, rfl⟩⟩, ha, rfl⟩
    obtain ⟨u, hu⟩ := QuotientGroup.mk_surjective a.toMul
    have heq : f a = sIdeleLog F S (unitAtS u) := by rw [← hmk, hu]; rfl
    refine ⟨u, ?_, heq.symm⟩
    rw [Metric.mem_closedBall, dist_zero_right] at ha
    change ‖f a‖ ≤ Real.log 2 / 2 at ha
    change ‖sIdeleLog F S (unitAtS u)‖ ≤ Real.log 2 / 2
    rwa [heq] at ha
  apply linearIndependent_iff_card_eq_finrank_span.mpr
  rw [Real.finrank_eq_int_finrank_of_discrete hdisc]
  exact linearIndependent_iff_card_eq_finrank_span.mp hli

/-- Paper: (A.5.2.18), p. 693. Each basis logarithm contributes a half-open
interval on its own line in the centered parallelotope. -/
theorem centeredSRegulatorParallelotope_basis_line (i : Fin sRank(F, S)) (t : ℝ) :
    t • sIdeleLog F S (unitAtS (bₛ i).toMul.out) ∈ centeredSRegulatorParallelotope F S bₛ ↔
      t ∈ Ico (-1 / 2 : ℝ) (1 / 2) := by
  let v (j : Fin sRank(F, S)) := sIdeleLog F S (unitAtS (bₛ j).toMul.out)
  change (∃ c : Fin sRank(F, S) → ℝ, (∀ j, c j ∈ Ico (-1 / 2 : ℝ) (1 / 2)) ∧
      t • v i = ∑ j, c j • v j) ↔ _
  have hsingle : Fintype.linearCombination ℝ v (Pi.single i t) = t • v i :=
    Fintype.linearCombination_apply_single (R := ℝ) (v := v) i t
  constructor
  · rintro ⟨c, hc, heq⟩
    have hc_eq : Pi.single i t = c :=
      (sUnitLog_basis_linearIndependent F S bₛ).fintypeLinearCombination_injective
        (hsingle.trans heq)
    simpa only [← hc_eq, Pi.single_eq_same] using hc i
  · intro ht
    refine ⟨Pi.single i t, ?_, hsingle.symm⟩
    intro j
    by_cases h : j = i
    · simpa [h] using ht
    · rw [Pi.single_eq_of_ne h]
      norm_num


/-- Paper: (A.5.2.15)–(A.5.2.18), pp. 692–693. The centered S-local domain is cut
out by the centered S-parallelotope and the centered angular sector at the chosen place. -/
def centeredSLocalIdeleDomain : Set Nₛ :=
  {g | sIdeleLog F S g.val ∈ centeredSRegulatorParallelotope F S bₛ ∧
    inCenteredTorsionSector F v₀ σ (atPlace (atInfinity g.val))}

/-- Paper: (A.5.2.15), p. 692. The identity S-idele belongs to the centered S-local domain. -/
theorem one_mem_centeredSLocalIdeleDomain :
    1 ∈ centeredSLocalIdeleDomain F v₀ σ S bₛ := by
  have hn : (0 : ℝ) < Units.torsionOrder F := by exact_mod_cast Units.torsionOrder_pos F
  have hlog : sIdeleLog F S 1 = 0 := by
    funext v
    rcases v with v | v
    · show (v.mult : ℝ) * Real.log ‖(1 : v.Completion)‖ = 0
      simp
    · show Real.log ‖(1 : v.val.adicCompletion F)‖ = 0
      simp
  refine ⟨⟨0, fun _ ↦ by norm_num, by simp [hlog]⟩, ?_⟩
  show (σ (extensionEmbedding v₀ (1 : v₀.Completion))).arg ∈ _
  rw [map_one, map_one, Complex.arg_one, Set.mem_Ico, neg_div]
  exact ⟨neg_nonpos.mpr (by positivity), by positivity⟩

section CenteredIntegralDomain

local notation "infiniteProjection" => Units.map (RingHom.toMonoidHom
  (RingHom.fst (InfiniteAdeleRing F) (FiniteAdeleRing (𝓞 F) F)))
local notation "fieldUnit" => Units.map (RingHom.toMonoidHom (algebraMap (𝓞 F) F))
local notation "diagonal" => IdeleGroup.unitEmbedding (𝓞 F) F
local notation "integralUnits" =>
  MonoidHom.range (Units.map (RingHom.toMonoidHom (Subring.subtype (integralAdelesOutside F ∅))))

/-- Multiplication by a unique root of unity puts the argument in the centered sector. -/
private theorem existsUnique_torsion_translate_centered_arg (φ : F →+* ℂ) (z : ℂˣ) :
    ∃! t : Units.torsion F,
      ((Units.complexEmbedding φ t.val).val * z.val).arg ∈
        Ico (-Real.pi / (Units.torsionOrder F : ℝ)) (Real.pi / (Units.torsionOrder F : ℝ)) := by
  let n := Units.torsionOrder F
  let p : ℝ := 2 * Real.pi / n
  let a : ℝ := -Real.pi / n
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Units.torsionOrder_pos F)
  have hn₂ : (2 : ℝ) ≤ n := by
    obtain ⟨m, hm⟩ := Units.even_torsionOrder F
    have := Units.torsionOrder_pos F
    exact_mod_cast (show 2 ≤ Units.torsionOrder F by omega)
  have hp : 0 < p := div_pos Real.two_pi_pos hn
  have hap : a + p = Real.pi / n := by
    dsimp [a, p]
    ring
  let θ := toIcoMod hp a z.val.arg
  have hθ : θ ∈ Ico a (Real.pi / n) := hap ▸ toIcoMod_mem_Ico hp a z.val.arg
  have hθ' : θ ∈ Ioc (-Real.pi) Real.pi := by
    have hbound : Real.pi / n < Real.pi := by
      rw [div_lt_iff₀ hn]
      nlinarith [Real.pi_pos]
    rw [show a = -(Real.pi / n) by simp [a, neg_div]] at hθ
    exact ⟨by linarith [hθ.1], hθ.2.le.trans hbound.le⟩
  let ξ := Complex.exp (((θ - z.val.arg : ℝ) : ℂ) * Complex.I)
  have hξpow : ξ ^ n = 1 := by
    dsimp only [ξ]
    rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
    refine ⟨-toIcoDiv hp a z.val.arg, ?_⟩
    have hscale : (n : ℝ) * (θ - z.val.arg) =
        (-toIcoDiv hp a z.val.arg : ℤ) * (2 * Real.pi) := by
      dsimp only [θ]
      rw [toIcoMod_sub_self, zsmul_eq_mul]
      dsimp only [p]
      field_simp
    rw [← mul_assoc, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, hscale]
    push_cast
    ring
  let ζ : ℂˣ := Units.mk0 ξ (Complex.exp_ne_zero _)
  obtain ⟨t, ht, htζ⟩ : ζ ∈ (Units.torsion F).map (Units.complexEmbedding φ) := by
    rw [Units.map_complexEmbedding_torsion, mem_rootsOfUnity]
    exact Units.ext hξpow
  have htsector : ((Units.complexEmbedding φ t).val * z.val).arg ∈ Ico a (Real.pi / n) := by
    rw [htζ]
    change (ξ * z.val).arg ∈ _
    have hrot : ξ * z.val = (‖z.val‖ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
      conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I z.val]
      rw [mul_left_comm, ← Complex.exp_add]
      congr 2
      simp only [Complex.ofReal_sub]
      ring
    rw [hrot, Complex.arg_real_mul _ (norm_pos_iff.mpr z.ne_zero), Complex.arg_exp_mul_I,
      (toIocMod_eq_self Real.two_pi_pos).mpr (by
        simpa only [show -Real.pi + 2 * Real.pi = Real.pi by ring] using hθ')]
    exact hθ
  refine ⟨⟨t, ht⟩, htsector, ?_⟩
  intro s hs
  let x := (Units.complexEmbedding φ s.val).val
  let y := (Units.complexEmbedding φ t).val
  have hpow (u : Units.torsion F) : (Units.complexEmbedding φ u.val).val ^ n = 1 := by
    simpa only [map_pow, map_one, Units.val_pow_eq_pow_val, Units.val_one] using
      congrArg (fun v ↦ (Units.complexEmbedding φ v).val) (Units.pow_torsionOrder_eq_one F u.prop)
  have hx : x ^ n = 1 := hpow s
  have hy : y ^ n = 1 := hpow ⟨t, ht⟩
  have hxy : (x * z.val) ^ n = (y * z.val) ^ n := by simp only [mul_pow, hx, hy, one_mul]
  have hang : (((n : ℝ) * (x * z.val).arg : ℝ) : Real.Angle) =
      (((n : ℝ) * (y * z.val).arg : ℝ) : Real.Angle) := by
    rw [Real.Angle.natCast_mul_eq_nsmul, Real.Angle.natCast_mul_eq_nsmul,
      ← Complex.arg_pow_coe_angle, ← Complex.arg_pow_coe_angle, hxy]
  have hmem (r : ℝ) (hr : r ∈ Ico a (Real.pi / n)) :
      (n : ℝ) * r ∈ Ico (-Real.pi) (-Real.pi + 2 * Real.pi) := by
    have h₁ := (div_le_iff₀ hn).mp hr.1
    have h₂ := (lt_div_iff₀ hn).mp hr.2
    exact ⟨by linarith, by linarith⟩
  have harg := mul_left_cancel₀ hn.ne' (AddCircle.injOn_coe_Ico _ _
    (hmem _ hs) (hmem _ htsector) hang)
  have hnorm {w : ℂ} (hw : w ^ n = 1) : ‖w‖ = 1 :=
    Complex.norm_eq_one_of_pow_eq_one hw (Units.torsionOrder_ne_zero F)
  have hnorm' : ‖x * z.val‖ = ‖y * z.val‖ := by
    rw [norm_mul, norm_mul, hnorm hx, hnorm hy]
  exact Subtype.ext (Units.complexEmbedding_injective φ (Units.ext
    (mul_right_cancel₀ z.ne_zero (Complex.ext_norm_arg hnorm' harg))))

/-- A unique diagonal global unit puts the infinite logarithm and argument in the centered
parallelotope and sector, respectively. -/
private theorem centeredInfiniteIdeleDomain_unit_translate (g : (InfiniteAdeleRing F)ˣ) :
    ∃! u : (𝓞 F)ˣ,
      (fun w : {w : InfinitePlace F // w ≠ w₀} ↦
        infiniteIdeleLog F (infiniteProjection (diagonal (fieldUnit u)) * g) w.val) ∈
        centeredRegulatorParallelotope F b ∧
      inCenteredTorsionSector F v₀ σ (atPlace (infiniteProjection (diagonal (fieldUnit u)) * g)) := by
  classical
  let α := MonoidHom.comp infiniteProjection (MonoidHom.comp diagonal fieldUnit)
  let L (x : (InfiniteAdeleRing F)ˣ) : logSpace F := fun w ↦ infiniteIdeleLog F x w.val
  let ℓ (u : (𝓞 F)ˣ) := Units.logEmbedding F (Additive.ofMul u)
  have hℓ_mul (u v : (𝓞 F)ˣ) : ℓ (u * v) = ℓ u + ℓ v :=
    (Units.logEmbedding F).map_add (Additive.ofMul u) (Additive.ofMul v)
  have hℓ_inv (u : (𝓞 F)ˣ) : ℓ u⁻¹ = -ℓ u :=
    (Units.logEmbedding F).map_neg (Additive.ofMul u)
  have hshift (u : (𝓞 F)ˣ) (x : (InfiniteAdeleRing F)ˣ) : L (α u * x) = ℓ u + L x := by
    funext w
    change infiniteIdeleLog F (α u * x) w.val = ℓ u w + infiniteIdeleLog F x w.val
    dsimp only [ℓ]
    rw [infiniteIdeleLog_mul, Pi.add_apply, regulator_eq_infiniteIdeleLog F u w]
    rfl
  let s := ∑ i, (1 / 2 : ℝ) • Units.logEmbeddingQuot F (b i)
  have hbox (x : logSpace F) :
      x ∈ centeredRegulatorParallelotope F b ↔ s + x ∈ regulatorParallelotope F b := by
    simp only [centeredRegulatorParallelotope, Set.mem_vadd_set_iff_neg_vadd_mem, neg_neg,
      vadd_eq_add, s]
  -- First reduce the logarithm modulo the regulator lattice.
  obtain ⟨k, hk⟩ : ∃ k : (Units.logEmbedding F).range,
      s + L g ∈ k.val +ᵥ regulatorParallelotope F b := by
    apply Set.mem_iUnion.mp
    rw [regulatorParallelotope_cover]
    exact Set.mem_univ _
  obtain ⟨y, hy, heq⟩ := Set.mem_vadd_set.mp hk
  obtain ⟨a, ha⟩ := k.prop
  let u₀ := a.toMul⁻¹
  have hu₀ : s + L (α u₀ * g) ∈ regulatorParallelotope F b := by
    have heq' : ℓ a.toMul + y = s + L g := by
      change k.val + y = s + L g at heq
      rw [← ha] at heq
      exact heq
    rw [hshift, hℓ_inv, show s + (-ℓ a.toMul + L g) = y by
      rw [show s + (-ℓ a.toMul + L g) = -ℓ a.toMul + (s + L g) by abel, ← heq']
      abel]
    exact hy
  have htors (u : (𝓞 F)ˣ) (hu : L (α u * g) ∈ centeredRegulatorParallelotope F b) :
      u * u₀⁻¹ ∈ Units.torsion F := by
    let d : (Units.logEmbedding F).range := ⟨ℓ (u * u₀⁻¹), ⟨_, rfl⟩⟩
    have hdiff : d.val + (s + L (α u₀ * g)) = s + L (α u * g) := by
      change ℓ (u * u₀⁻¹) + (s + L (α u₀ * g)) = _
      rw [hℓ_mul, hℓ_inv, hshift, hshift]
      abel
    have hd : d = 0 := by
      by_contra hne
      exact (Set.disjoint_left.mp (regulatorParallelotope_disjoint F b d hne))
        (Set.mem_vadd_set.mpr ⟨_, hu₀, hdiff⟩) ((hbox _).mp hu)
    exact logEmbedding_eq_zero_iff.mp (congrArg Subtype.val hd)
  -- The remaining freedom is a torsion unit, which is fixed by the angular condition.
  let e := σ.toRingHom.comp (extensionEmbedding v₀)
  let φ := e.comp ((Pi.evalRingHom InfinitePlace.Completion v₀).comp
    (algebraMap F (InfiniteAdeleRing F)))
  let coord := (Units.map e.toMonoidHom).comp atPlace
  have hsector (t : (𝓞 F)ˣ) (x : (InfiniteAdeleRing F)ˣ) :
      inCenteredTorsionSector F v₀ σ (atPlace (α t * x)) ↔
        ((Units.complexEmbedding φ t).val * (coord x).val).arg ∈
          Ico (-Real.pi / (Units.torsionOrder F : ℝ)) (Real.pi / (Units.torsionOrder F : ℝ)) := by
    change (coord (α t * x)).val.arg ∈ _ ↔ _
    rw [map_mul, Units.val_mul]
    rfl
  obtain ⟨t, ht, ht_unique⟩ :=
    existsUnique_torsion_translate_centered_arg F φ (coord (α u₀ * g))
  refine ⟨t.val * u₀, ⟨?_, ?_⟩, ?_⟩
  · change L (α (t.val * u₀) * g) ∈ _
    apply (hbox _).mpr
    rw [hshift, hℓ_mul, show ℓ t.val = 0 from logEmbedding_eq_zero_iff.mpr t.prop,
      zero_add, ← hshift]
    exact hu₀
  · change inCenteredTorsionSector F v₀ σ (atPlace (α (t.val * u₀) * g))
    rw [map_mul α, mul_assoc]
    exact (hsector _ _).mpr ht
  · intro u hu
    have hu' : L (α u * g) ∈ centeredRegulatorParallelotope F b ∧
        inCenteredTorsionSector F v₀ σ (atPlace (α u * g)) := hu
    let t' : Units.torsion F := ⟨u * u₀⁻¹, htors u hu'.1⟩
    have hmul : t'.val * u₀ = u := inv_mul_cancel_right _ _
    have hangle : inCenteredTorsionSector F v₀ σ (atPlace (α t'.val * (α u₀ * g))) := by
      rw [← mul_assoc, ← map_mul, hmul]
      exact hu'.2
    have ht' : t' = t := ht_unique t' ((hsector _ _).mp hangle)
    rw [← hmul, ht']

/-- A principal idele is integral and invertible at all finite places exactly when
its defining field unit comes from a global unit. -/
private theorem principal_mem_integralUnits_iff (x : Fˣ) :
    diagonal x ∈ integralUnits ↔ x ∈ (MonoidHom.range fieldUnit) := by
  have hInt (y : F) :
      algebraMap F (AdeleRing (𝓞 F) F) y ∈ integralAdelesOutside F ∅ ↔
        y ∈ (algebraMap (𝓞 F) F).range := by
    rw [diagonal_mem_integralAdelesOutside, Finset.coe_empty, integer_empty, Algebra.mem_bot]
    rfl
  constructor
  · rintro ⟨a, ha⟩
    have hval : a.val.val = algebraMap F (AdeleRing (𝓞 F) F) x.val := congrArg Units.val ha
    have hinv : a.inv.val = algebraMap F (AdeleRing (𝓞 F) F) x.inv := congrArg Units.inv ha
    obtain ⟨y, hy⟩ := (hInt x.val).mp (hval ▸ a.val.property)
    obtain ⟨z, hz⟩ := (hInt x.inv).mp (hinv ▸ a.inv.property)
    let u : (𝓞 F)ˣ := ⟨y, z,
      (IsFractionRing.injective (𝓞 F) F) (by rw [map_mul, hy, hz, x.val_inv, map_one]),
      (IsFractionRing.injective (𝓞 F) F) (by rw [map_mul, hz, hy, x.inv_val, map_one])⟩
    exact ⟨u, Units.ext hy⟩
  · rintro ⟨u, rfl⟩
    let f := ((algebraMap F (AdeleRing (𝓞 F) F)).comp (algebraMap (𝓞 F) F)).codRestrict
      (integralAdelesOutside F ∅) (fun y ↦ (hInt _).mpr ⟨y, rfl⟩)
    exact ⟨Units.map f.toMonoidHom u, Units.ext rfl⟩

/-- The archimedean projection of a norm-one integral idele has norm one. -/
private theorem atInfinity_mem_ker_of_integral (g : N₁) (hg : g.val ∈ integralUnits) :
    infiniteProjection g.val ∈ N∞ := by
  classical
  have hfin (v : HeightOneSpectrum (𝓞 F)) : ‖g.val.val.2 v‖ = 1 := by
    obtain ⟨u, hu⟩ := hg
    let eval := (RestrictedProduct.evalRingHom
      (fun w : HeightOneSpectrum (𝓞 F) ↦ w.adicCompletion F) v).comp
        (RingHom.snd (InfiniteAdeleRing F) (FiniteAdeleRing (𝓞 F) F))
    have hmem (a : integralAdelesOutside F ∅) : eval a.val ∈ v.adicCompletionIntegers F := by
      have ha := a.property
      simp only [integralAdelesOutside, Subring.mem_iInf, Finset.notMem_empty, not_false_eq_true,
        true_implies] at ha
      exact ha v
    apply Valued.toNormedField.norm_eq_one_iff.mpr
    apply (HeightOneSpectrum.adicCompletionIntegers.mem_units_iff_valued_eq_one
      (a := Units.map eval.toMonoidHom g.val)).mp
    rw [← hu]
    exact ⟨hmem u.val, hmem u.inv⟩
  let x := Units.map (MonoidHom.inl (InfiniteAdeleRing F) (FiniteAdeleRing (𝓞 F) F))
    (infiniteProjection g.val)
  have hxfin (v : HeightOneSpectrum (𝓞 F)) : x.val.2 v = 1 := rfl
  change infiniteIdeleNorm F (infiniteProjection g.val) = 1
  rw [infiniteIdeleNorm_eq_global]
  change ideleNorm F x = 1
  apply Units.ext
  apply NNReal.coe_injective
  have hxinf : x.val.1 = g.val.val.1 := rfl
  rw [((ideleNorm_spec F).1 x).2, hxinf]
  simp only [hxfin, norm_one, finprod_one, mul_one, Units.val_one, NNReal.coe_one]
  have h := ((ideleNorm_spec F).1 g.val).2
  rw [show ideleNorm F g.val = 1 from g.prop] at h
  simpa only [hfin, finprod_one, mul_one, Units.val_one, NNReal.coe_one] using h.symm

/-- Paper: Lemma A.5.2.12(1), p. 693. The class-representative translates of
the centered integral domain meet every principal orbit in exactly one point. -/
theorem centeredIntegralIdeleDomain_fundamental
    (r : CommRing.Pic (𝓞 F) → N₁) (hr₁ : r 1 = 1)
    (hr : ∀ c, ideleIdealClass F (r c).val = c) (g : N₁) :
    ∃! a : Fˣ, (IdeleGroup.unitEmbedding (𝓞 F) F a)⁻¹ * g.val ∈
      (N₁).subtype '' (⋃ c, r c • centeredIntegralIdeleDomain F b v₀ σ) := by
  classical
  clear hr₁
  let d := MonoidHom.codRestrict diagonal N₁
    (fun a ↦ (ideleNorm_spec F).2 (Set.mem_range_self a))
  obtain ⟨e, he⟩ := (picard_uniformization F ∅).2.2.2
  let H := (IdeleGroup.principalSubgroup (𝓞 F) F ⊔ integralUnits).comap (N₁).subtype
  let q := QuotientGroup.mk' H
  let c := e (q g)
  have hq (a : Fˣ) : q (d a) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_sup_left (Set.mem_range_self a))
  have hq_int (x : N₁) (hx : x.val ∈ integralUnits) : q x = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_sup_right hx)
  have hq_r : q (r c) = q g := e.injective ((he (r c)).trans (hr c))
  have hker : (g / r c).val ∈ IdeleGroup.principalSubgroup (𝓞 F) F ⊔ integralUnits := by
    change g / r c ∈ H
    apply (QuotientGroup.eq_one_iff (N := H) (g / r c)).mp
    change q (g / r c) = 1
    rw [map_div, hq_r, div_self']
  obtain ⟨_, ⟨a₀, rfl⟩, k, hk, hk_eq⟩ := Subgroup.mem_sup.mp hker
  have hk_norm : k ∈ N₁ := by
    rw [← div_eq_of_eq_mul' hk_eq.symm]
    exact Subgroup.div_mem N₁ (g / r c).prop (d a₀).prop
  let k₁ : N₁ := ⟨k, hk_norm⟩
  have hg : g = r c * (d a₀ * k₁) := by
    exact (eq_mul_of_div_eq (Subtype.ext hk_eq.symm)).trans (mul_comm _ _)
  obtain ⟨u, hu, hu_unique⟩ :=
    centeredInfiniteIdeleDomain_unit_translate F b v₀ σ (infiniteProjection k)
  let a := a₀ / fieldUnit u
  let x := d (fieldUnit u) * k₁
  have hx_int : x.val ∈ integralUnits :=
    Subgroup.mul_mem integralUnits ((principal_mem_integralUnits_iff F _).mpr (Set.mem_range_self u)) hk
  have hx : x ∈ centeredIntegralIdeleDomain F b v₀ σ := by
    refine ⟨hx_int, ⟨⟨infiniteProjection x.val, atInfinity_mem_ker_of_integral F x hx_int⟩, ?_, rfl⟩⟩
    have heq : infiniteProjection x.val =
        infiniteProjection (diagonal (fieldUnit u)) * infiniteProjection k :=
      map_mul infiniteProjection _ _
    change (fun w : {w : InfinitePlace F // w ≠ w₀} ↦
      infiniteIdeleLog F (infiniteProjection x.val) w.val) ∈ centeredRegulatorParallelotope F b ∧
        inCenteredTorsionSector F v₀ σ (atPlace (infiniteProjection x.val))
    rw [heq]
    exact hu
  have htrans : (d a)⁻¹ * g = r c * x := by
    have hd : (d a)⁻¹ * d a₀ = d (fieldUnit u) := by
      dsimp only [a]
      rw [map_div, div_eq_mul_inv, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]
    rw [hg, mul_left_comm (d a)⁻¹ (r c), ← mul_assoc (d a)⁻¹, hd]
  refine ⟨a, ⟨r c * x, Set.mem_iUnion.mpr ⟨c, Set.mem_smul_set.mpr ⟨x, hx, rfl⟩⟩,
    congrArg Subtype.val htrans.symm⟩, ?_⟩
  rintro a' ⟨y, hy, hy_eq⟩
  obtain ⟨c', hc'⟩ := Set.mem_iUnion.mp hy
  obtain ⟨x', hx', rfl⟩ := Set.mem_smul_set.mp hc'
  have hy' : r c' * x' = (d a')⁻¹ * g := Subtype.ext hy_eq
  have hc_eq : c' = c := by
    have hqy := congrArg q hy'
    rw [map_mul, hq_int x' hx'.1, mul_one, map_mul, map_inv, hq, inv_one, one_mul] at hqy
    exact (hr c').symm.trans ((he (r c')).symm.trans (congrArg e hqy))
  subst c'
  have hx_eq : x' = d (a₀ / a') * k₁ := by
    apply mul_left_cancel (a := r c)
    rw [hy', hg, mul_left_comm (d a')⁻¹ (r c), ← mul_assoc (d a')⁻¹, map_div, div_eq_mul_inv,
      mul_comm (d a₀) (d a')⁻¹]
  have ha'_int : diagonal (a₀ / a') ∈ integralUnits := by
    have h : diagonal (a₀ / a') = x'.val / k := by
      rw [hx_eq]
      change _ = diagonal (a₀ / a') * k / k
      exact (mul_div_cancel_right _ _).symm
    rw [h]
    exact Subgroup.div_mem integralUnits hx'.1 hk
  obtain ⟨u', hu'⟩ := (principal_mem_integralUnits_iff F _).mp ha'_int
  have hu'_dom : d (fieldUnit u') * k₁ ∈ centeredIntegralIdeleDomain F b v₀ σ := by
    rw [hu', ← hx_eq]
    exact hx'
  obtain ⟨z, hz, hz_eq⟩ := hu'_dom.2
  have hu'_eq : u' = u := by
    apply hu_unique
    have hz_eq' : z.val = infiniteProjection (diagonal (fieldUnit u')) * infiniteProjection k :=
      hz_eq.trans (map_mul infiniteProjection _ _)
    simpa only [centeredInfiniteIdeleDomain, Set.mem_ofPred_eq, hz_eq'] using hz
  rw [hu'_eq] at hu'
  dsimp only [a]
  rw [hu']
  simp

end CenteredIntegralDomain

/-- The S-idele logarithm sends multiplication to addition. -/
private theorem sIdeleLog_mul (x y : (SAdeleRing F S)ˣ) :
    sIdeleLog F S (x * y) = sIdeleLog F S x + sIdeleLog F S y := by
  funext v
  rcases v with v | v
  · change infiniteIdeleLog F (atInfinity (x * y)) v =
      infiniteIdeleLog F (atInfinity x) v + infiniteIdeleLog F (atInfinity y) v
    rw [map_mul, infiniteIdeleLog_mul]
    rfl
  · have hne (a : (SAdeleRing F S)ˣ) : a.val.2 v ≠ 0 :=
      ((a.isUnit.map (RingHom.snd _ _)).map (Pi.evalRingHom _ v)).ne_zero
    change Real.log ‖x.val.2 v * y.val.2 v‖ =
      Real.log ‖x.val.2 v‖ + Real.log ‖y.val.2 v‖
    rw [norm_mul, Real.log_mul (norm_ne_zero_iff.mpr (hne x)) (norm_ne_zero_iff.mpr (hne y))]

/-- Translating a norm-one S-idele into the centered log box determines the
translating S-unit up to torsion. -/
private theorem exists_centeredSLog_translate (g : Nₛ) :
    ∃ a : Oₛ(F, S)ˣ,
      sIdeleLog F S ((unitAtS a)⁻¹ * g.val) ∈ centeredSRegulatorParallelotope F S bₛ ∧
      ∀ u : Oₛ(F, S)ˣ,
        sIdeleLog F S ((unitAtS u)⁻¹ * g.val) ∈ centeredSRegulatorParallelotope F S bₛ →
        a⁻¹ * u ∈ CommGroup.torsion Oₛ(F, S)ˣ := by
  classical
  let L := sUnitLogHom F S
  let T := CommGroup.torsion Oₛ(F, S)ˣ
  let q := QuotientGroup.lift T L (fun _ hu ↦ (L.isOfFinOrder hu).eq_one')
  let f := q.toAdditiveLeft.toIntLinearMap
  let v (i : Fin sRank(F, S)) := sIdeleLog F S (unitAtS (bₛ i).toMul.out)
  let coord (u : Oₛ(F, S)ˣ) := bₛ.equivFun (Additive.ofMul (QuotientGroup.mk u))
  let B := Fintype.linearCombination ℝ v
  have hv (i : Fin sRank(F, S)) : f (bₛ i) = v i := by
    have h : f (Additive.ofMul (QuotientGroup.mk (bₛ i).toMul.out)) = v i := rfl
    rw [show QuotientGroup.mk (bₛ i).toMul.out = (bₛ i).toMul from Quotient.out_eq' _] at h
    exact h
  have hunit (u : Oₛ(F, S)ˣ) :
      sIdeleLog F S (unitAtS u) = B (fun i ↦ (coord u i : ℝ)) := by
    have h := congrArg f (bₛ.sum_equivFun (Additive.ofMul (QuotientGroup.mk u)))
    change f (Additive.ofMul (QuotientGroup.mk u)) =
      Fintype.linearCombination ℝ v (fun i ↦ (bₛ.equivFun (Additive.ofMul (QuotientGroup.mk u)) i : ℝ))
    simpa only [map_sum, map_zsmul, hv, Fintype.linearCombination_apply, Int.cast_smul_eq_zsmul]
      using h.symm
  have hshift (u : Oₛ(F, S)ˣ) :
      sIdeleLog F S ((unitAtS u)⁻¹ * g.val) = sIdeleLog F S g.val - sIdeleLog F S (unitAtS u) := by
    rw [← map_inv, sIdeleLog_mul]
    have h : sIdeleLog F S (unitAtS u⁻¹) = -sIdeleLog F S (unitAtS u) := map_inv L u
    rw [h, sub_eq_add_neg, add_comm]
  -- The independent basis logarithms span the hyperplane because their count is its dimension.
  let sum : (InfinitePlace F ⊕ S → ℝ) →ₗ[ℝ] ℝ := ∑ j, LinearMap.proj j
  have hsum (x : InfinitePlace F ⊕ S → ℝ) : sum x = ∑ j, x j := by
    simp [sum, LinearMap.sum_apply]
  have hzero (x : Nₛ) : sum (sIdeleLog F S x.val) = 0 := by
    rw [hsum, sIdeleLog_sum, MonoidHom.mem_ker.mp x.property]
    simp
  have hspan : B.range = sum.ker := by
    have hsurj : Surjective sum := by
      intro x
      obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
      refine ⟨Pi.single (Sum.inl w : InfinitePlace F ⊕ S) x, ?_⟩
      simp [hsum]
    have hdim := sum.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self, Module.finrank_pi,
      Fintype.card_sum, Fintype.card_coe] at hdim
    rw [Fintype.range_linearCombination]
    apply Submodule.eq_of_le_of_finrank_le
    · apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact LinearMap.mem_ker.mpr (hzero ⟨_, (sIdeleNorm_spec F S).2 ⟨_, rfl⟩⟩)
    · have hdim' : Fintype.card (Fin sRank(F, S)) =
          Module.finrank ℝ (Submodule.span ℝ (range v)) :=
        linearIndependent_iff_card_eq_finrank_span.mp (sUnitLog_basis_linearIndependent F S bₛ)
      rw [← hdim', Fintype.card_fin]
      omega
  obtain ⟨x, hx⟩ := hspan.symm ▸ (LinearMap.mem_ker.mpr (hzero g) :
    sIdeleLog F S g.val ∈ sum.ker)
  have hB : Injective B := (sUnitLog_basis_linearIndependent F S bₛ).fintypeLinearCombination_injective
  have hbox (u : Oₛ(F, S)ˣ) :
      sIdeleLog F S ((unitAtS u)⁻¹ * g.val) ∈ centeredSRegulatorParallelotope F S bₛ ↔
      ∀ i, x i - (coord u i : ℝ) ∈ Ico (-1 / 2 : ℝ) (1 / 2) := by
    rw [hshift, hunit, ← hx, ← map_sub]
    change (∃ t, (∀ i, t i ∈ Ico (-1 / 2 : ℝ) (1 / 2)) ∧
      B (x - fun i ↦ (coord u i : ℝ)) = B t) ↔ _
    constructor
    · rintro ⟨t, ht, heq⟩
      rw [← hB heq] at ht
      exact ht
    · exact fun h ↦ ⟨_, h, rfl⟩
  -- Round each coordinate into the half-open interval of length one.
  let k (i : Fin sRank(F, S)) := toIcoDiv (p := (1 : ℝ)) zero_lt_one (-1 / 2) (x i)
  have hround (u : Oₛ(F, S)ˣ) :
      sIdeleLog F S ((unitAtS u)⁻¹ * g.val) ∈ centeredSRegulatorParallelotope F S bₛ ↔
      coord u = k := by
    rw [hbox, funext_iff]
    apply forall_congr' fun i ↦ ?_
    rw [eq_comm (a := coord u i)]
    simpa only [k, zsmul_eq_mul, mul_one, show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] using
        (toIcoDiv_eq_iff (p := (1 : ℝ)) (n := coord u i) (a := -1 / 2)
          (b := x i) zero_lt_one).symm
  obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective (bₛ.equivFun.symm k).toMul
  have hka : coord a = k := by
    change bₛ.equivFun (Additive.ofMul (QuotientGroup.mk a)) = _
    rw [ha]
    exact bₛ.equivFun.apply_symm_apply k
  refine ⟨a, (hround a).mpr hka, fun u hu ↦ QuotientGroup.eq.mp ?_⟩
  exact congrArg Additive.toMul (bₛ.equivFun.injective (hka.trans ((hround u).mp hu).symm))

/-- The centered angular sector chooses a unique torsion translation of each S-idele. -/
private theorem existsUnique_centeredSTorsion_translate (g : (SAdeleRing F S)ˣ) :
    ∃! u : CommGroup.torsion Oₛ(F, S)ˣ,
      inCenteredTorsionSector F v₀ σ (atPlace (atInfinity ((unitAtS u.val)⁻¹ * g))) := by
  let coord : (SAdeleRing F S)ˣ →* ℂˣ :=
    (Units.map (σ.toRingHom.comp (extensionEmbedding v₀)).toMonoidHom).comp
      ((atPlace).comp atInfinity)
  let φ : F →+* ℂ :=
    σ.toRingHom.comp ((extensionEmbedding v₀).comp (algebraMap F v₀.Completion))
  let e := coord.comp unitAtS
  let T := CommGroup.torsion Oₛ(F, S)ˣ
  let n := Units.torsionOrder F
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (Units.torsionOrder_pos F)
  have he : Injective e := by
    intro a b hab
    exact Units.ext (Subtype.ext (φ.injective (congrArg Units.val hab)))
  have himage : T.map e = rootsOfUnity n ℂ := by
    change (CommGroup.torsion Oₛ(F, S)ˣ).map e = _
    rw [← sUnit_torsion_eq_image F S, Subgroup.map_map,
      show e.comp (Units.map (algebraMap (𝓞 F) Oₛ(F, S)).toMonoidHom) =
        Units.complexEmbedding φ from MonoidHom.ext fun _ ↦ Units.ext rfl,
      Units.map_complexEmbedding_torsion]
  let p : ℝ := 2 * Real.pi / n
  let lower : ℝ := -Real.pi / n
  have hp : 0 < p := div_pos Real.two_pi_pos hn
  have hright : lower + p = Real.pi / n := by dsimp [lower, p]; ring
  have hbound : Real.pi / n < Real.pi := by
    have hn₂ : (2 : ℝ) ≤ n := by
      obtain ⟨m, hm⟩ := Units.even_torsionOrder F
      have := Units.torsionOrder_pos F
      exact_mod_cast (by omega : 2 ≤ Units.torsionOrder F)
    exact (div_lt_iff₀ hn).mpr (by nlinarith [Real.pi_pos])
  let z : ℂ := (coord g).val
  obtain ⟨k, hk, -⟩ := existsUnique_add_zsmul_mem_Ico hp z.arg lower
  let w := Complex.exp ((p : ℂ) * Complex.I)
  have hw : w ^ n = 1 := by
    simpa [w, p, div_mul_eq_mul_div] using
      (Complex.isPrimitiveRoot_exp n (Units.torsionOrder_ne_zero F)).pow_eq_one
  let ζ : ℂˣ := Units.mk0 w (Complex.exp_ne_zero _)
  have hζ : ζ ∈ rootsOfUnity n ℂ := (mem_rootsOfUnity' n ζ).mpr hw
  obtain ⟨u, hu, hmap⟩ := himage ▸ hζ
  let a : T := (⟨u, hu⟩ : T) ^ (-k)
  have hrotate : w ^ k * z =
      (‖z‖ : ℂ) * Complex.exp (((z.arg + k • p : ℝ) : ℂ) * Complex.I) := by
    calc
      _ = w ^ k * ((‖z‖ : ℂ) * Complex.exp ((z.arg : ℂ) * Complex.I)) :=
        congrArg (w ^ k * ·) (Complex.norm_mul_exp_arg_mul_I z).symm
      _ = _ := by
        dsimp only [w]
        rw [← Complex.exp_int_mul, zsmul_eq_mul]
        push_cast
        rw [add_mul, Complex.exp_add, mul_assoc (k : ℂ) (p : ℂ) Complex.I]
        ring
  have ha : inCenteredTorsionSector F v₀ σ (atPlace (atInfinity ((unitAtS a.val)⁻¹ * g))) := by
    change (coord ((unitAtS a.val)⁻¹ * g)).val.arg ∈ Ico lower (Real.pi / n)
    rw [← hright, map_mul, map_inv]
    change ((e (u ^ (-k)))⁻¹ * coord g).val.arg ∈ _
    rw [map_zpow, hmap, zpow_neg, inv_inv, Units.val_mul,
      Units.val_zpow_eq_zpow_val]
    change (w ^ k * z).arg ∈ _
    rw [hrotate, Complex.arg_real_mul _ (norm_pos_iff.mpr (coord g).ne_zero),
      Complex.arg_exp_mul_I, (toIocMod_eq_self Real.two_pi_pos).mpr]
    · exact hk
    · rw [show -Real.pi + 2 * Real.pi = Real.pi by ring]
      exact ⟨(neg_lt_neg hbound).trans_le (by simpa only [lower, neg_div] using hk.1),
        hk.2.le.trans (hright.trans_le hbound.le)⟩
  refine ⟨a, ha, fun b hb ↦ ?_⟩
  let x : ℂˣ := (e a.val)⁻¹ * coord g
  let y : ℂˣ := (e b.val)⁻¹ * coord g
  have hsector (t : T) :
      inCenteredTorsionSector F v₀ σ (atPlace (atInfinity ((unitAtS t.val)⁻¹ * g))) ↔
        ((e t.val)⁻¹ * coord g).val.arg ∈ Ico lower (Real.pi / n) := by
    change (coord ((unitAtS t.val)⁻¹ * g)).val.arg ∈ Ico lower (Real.pi / n) ↔ _
    rw [map_mul, map_inv]
    rfl
  -- The n-th power is constant on each torsion orbit and injective on the sector.
  have hpow (t : T) : (e t.val).val ^ n = 1 :=
    (mem_rootsOfUnity' n _).mp (himage ▸ ⟨t.val, t.property, rfl⟩)
  have hpow' (t : T) : (((e t.val)⁻¹ * coord g).val : ℂ) ^ n = z ^ n := by
    rw [Units.val_mul, Units.val_inv_eq_inv_val, mul_pow, inv_pow, hpow, inv_one, one_mul]
  have hxy : x.val ^ n = y.val ^ n := (hpow' a).trans (hpow' b).symm
  have hnorm : ‖x.val‖ = ‖y.val‖ :=
    (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (Units.torsionOrder_ne_zero F)).mp
      (by simpa only [norm_pow] using congrArg norm hxy)
  have hangle : (((n : ℝ) * x.val.arg : ℝ) : Real.Angle) =
      (((n : ℝ) * y.val.arg : ℝ) : Real.Angle) := by
    rw [Real.Angle.natCast_mul_eq_nsmul, Real.Angle.natCast_mul_eq_nsmul,
      ← Complex.arg_pow_coe_angle, ← Complex.arg_pow_coe_angle, hxy]
  have hmem (t : ℝ) (ht : t ∈ Ico lower (Real.pi / n)) :
      (n : ℝ) * t ∈ Ico (-Real.pi) (-Real.pi + 2 * Real.pi) := by
    rw [show -Real.pi + 2 * Real.pi = Real.pi by ring]
    exact ⟨by simpa only [mul_comm (n : ℝ) t] using (div_le_iff₀ hn).mp ht.1,
      by simpa only [mul_comm (n : ℝ) t] using (lt_div_iff₀ hn).mp ht.2⟩
  have harg : x.val.arg = y.val.arg :=
    mul_left_cancel₀ hn.ne' (AddCircle.injOn_coe_Ico (2 * Real.pi) (-Real.pi)
      (hmem x.val.arg ((hsector a).mp ha)) (hmem y.val.arg ((hsector b).mp hb)) hangle)
  have hxy' : x = y := Units.ext (Complex.ext_norm_arg hnorm harg)
  exact Subtype.ext (he (inv_injective (mul_right_cancel hxy'.symm)))

/-- Paper: Lemma A.5.2.12(2), p. 693. The centered S-local domain meets each
orbit of the diagonal S-units in the norm-one S-ideles in exactly one point. -/
theorem centeredSLocalIdeleDomain_fundamental
    (g : Nₛ) :
    ∃! a : Oₛ(F, S)ˣ, (unitAtS a)⁻¹ * g.val ∈
      (Nₛ).subtype '' centeredSLocalIdeleDomain F v₀ σ S bₛ := by
  let T := CommGroup.torsion Oₛ(F, S)ˣ
  let L := sUnitLogHom F S
  let move (a : Oₛ(F, S)ˣ) : (SAdeleRing F S)ˣ := (unitAtS a)⁻¹ * g.val
  let inLogBox (x : (SAdeleRing F S)ˣ) : Prop :=
    sIdeleLog F S x ∈ centeredSRegulatorParallelotope F S bₛ
  let inSector (x : (SAdeleRing F S)ˣ) : Prop :=
    inCenteredTorsionSector F v₀ σ (atPlace (atInfinity x))
  have hmem (a : Oₛ(F, S)ˣ) :
      move a ∈ (Nₛ).subtype '' centeredSLocalIdeleDomain F v₀ σ S bₛ ↔
        inLogBox (move a) ∧ inSector (move a) := by
    constructor
    · rintro ⟨x, hx, heq⟩
      change x.val = move a at heq
      change inLogBox x.val ∧ inSector x.val at hx
      exact heq ▸ hx
    · intro h
      have hn : move a ∈ Nₛ :=
        (Nₛ).mul_mem ((Nₛ).inv_mem ((sIdeleNorm_spec F S).2 ⟨a, rfl⟩)) g.property
      exact ⟨⟨move a, hn⟩, h, rfl⟩
  change ∃! a : Oₛ(F, S)ˣ, move a ∈ _
  apply (existsUnique_congr hmem).mpr
  obtain ⟨a, ha, han⟩ := exists_centeredSLog_translate F S bₛ g
  obtain ⟨t, ht, huniq⟩ := existsUnique_centeredSTorsion_translate F v₀ σ S (move a)
  have hshift (u : T) : move (a * u.val) = (unitAtS u.val)⁻¹ * move a := by
    change (unitAtS (a * u.val))⁻¹ * g.val = (unitAtS u.val)⁻¹ * ((unitAtS a)⁻¹ * g.val)
    simp only [map_mul, mul_inv_rev, mul_assoc]
  have hlog : inLogBox (move (a * t.val)) := by
    have hzero : sIdeleLog F S ((unitAtS t.val)⁻¹) = 0 := by
      rw [← map_inv]
      exact (L.isOfFinOrder (T.inv_mem t.property)).eq_one'
    change sIdeleLog F S (move (a * t.val)) ∈ _
    rw [hshift, sIdeleLog_mul, hzero, zero_add]
    exact ha
  have hsector : inSector (move (a * t.val)) := (congrArg inSector (hshift t)).mpr ht
  refine ⟨a * t.val, ⟨hlog, hsector⟩, fun b hb ↦ ?_⟩
  let u : T := ⟨a⁻¹ * b, han b hb.1⟩
  have hu : a * u.val = b := mul_inv_cancel_left a b
  have hsector' : inSector ((unitAtS u.val)⁻¹ * move a) :=
    (congrArg inSector ((hshift u).symm.trans (congrArg move hu))).mpr hb.2
  calc
    b = a * u.val := hu.symm
    _ = a * t.val := congrArg (fun x : T ↦ a * x.val) (huniq u hsector')

/-- Paper: Lemma A.5.2.12(3), p. 693. In the group integral and invertible outside S,
each diagonal S-unit orbit has a unique representative with S-projection in the centered domain.
Every outside unit coordinate is allowed. -/
theorem centeredOutsideIdeleDomain_fundamental
    (g : (integralAdelesOutside F S)ˣ)
    (hg : ideleNorm F (Units.map (integralAdelesOutside F S).subtype.toMonoidHom g) = 1) :
    ∃! a : Oₛ(F, S)ˣ,
      let x := (Units.map (integralAdeleDiagonal F S).toMonoidHom a)⁻¹ * g
      (Units.map (adeleProjection F S).toMonoidHom)
          (Units.map (integralAdelesOutside F S).subtype.toMonoidHom x) ∈
        (Nₛ).subtype '' centeredSLocalIdeleDomain F v₀ σ S bₛ := by
  let p := (Units.map (adeleProjection F S).toMonoidHom).comp
    (Units.map (integralAdelesOutside F S).subtype.toMonoidHom)
  let gS : Nₛ := ⟨p g, ((sIdeleNorm_spec F S).1 g).symm.trans hg⟩
  simpa only [p, gS, MonoidHom.comp_apply, map_mul, map_inv] using
    centeredSLocalIdeleDomain_fundamental F v₀ σ S bₛ gS

section

local notation "outsideInclusion" => Units.map (RingHom.toMonoidHom (Subring.subtype (integralAdelesOutside F S)))

/-- Paper: Lemma A.5.2.12(3), p. 693. The centered outside domain is the pullback
of the centered S-local domain to norm-one ideles that are units outside S. -/
def centeredOutsideIdeleDomain : Set ((ideleNorm F).comp outsideInclusion).ker :=
  {g | Units.map (adeleProjection F S).toMonoidHom (outsideInclusion g.val) ∈
    (Nₛ).subtype '' centeredSLocalIdeleDomain F v₀ σ S bₛ}

/-- Paper: Lemma A.5.2.12(1), p. 693. The union of the ideal-class translates is Borel. -/
theorem centeredIntegralIdeleDomain_translates_measurableSet
    (r : CommRing.Pic (𝓞 F) → N₁) (hr₁ : r 1 = 1)
    (hr : ∀ c, ideleIdealClass F (r c).val = c) :
    MeasurableSet (⋃ c, r c • centeredIntegralIdeleDomain F b v₀ σ) := by
  classical
  let : BorelSpace (IdeleGroup (𝓞 F) F) := ⟨rfl⟩
  let : MeasurableSpace 𝕀∞ := borel _
  let : BorelSpace 𝕀∞ := ⟨rfl⟩
  let p (g : N∞) : logSpace F := fun w ↦ infiniteIdeleLog F g.val w.val
  let z (g : N∞) := σ (extensionEmbedding v₀ (g.val.val v₀))
  have hp : Continuous p := continuous_pi fun w ↦
    (continuous_apply w.val).comp ((infiniteIdeleLog_continuous F).comp continuous_subtype_val)
  have hz : Continuous z := σ.toLinearMap.continuous_of_finiteDimensional.comp
    ((isometry_extensionEmbedding v₀).continuous.comp ((continuous_apply v₀).comp
      (Units.continuous_val.comp continuous_subtype_val)))
  let B := (b.map (Units.logEmbeddingEquiv F)).ofZLatticeBasis ℝ (Units.unitLattice F)
  have hP : MeasurableSet (centeredRegulatorParallelotope F b) :=
    (ZSpan.fundamentalDomain_measurableSet B).const_vadd _
  have hD : MeasurableSet (centeredInfiniteIdeleDomain F b v₀ σ) :=
    (hP.preimage hp.measurable).inter
      (measurableSet_Ico.preimage (Complex.measurable_arg.comp hz.measurable))
  have hK := (infiniteIdeleNorm_ker_closed F).isClosedEmbedding_subtypeVal.measurableEmbedding
  have hD' := hK.measurableSet_image.mpr hD
  have ha : Continuous (fun g : N₁ ↦ atInfinity g.val) :=
    (continuous_fst.units_map _).comp continuous_subtype_val
  let : Finite (CommRing.Pic (𝓞 F)) := Finite.of_equiv (ClassGroup (𝓞 F))
    (ClassGroup.equivPic (𝓞 F)).toEquiv
  exact MeasurableSet.iUnion fun c ↦
    (((isOpenEmbedding_integralAdeleUnits F ∅).isOpen_range.preimage
      (continuous_subtype_val : Continuous fun g : N₁ ↦ g.val)).measurableSet.inter
      (hD'.preimage ha.measurable)).const_smul (r c)

/-- Compactness of the finite unit factors makes the outside-to-S projection proper. -/
private theorem outsideUnitProjection_proper :
    IsProperMap ((Units.map (adeleProjection F S).toMonoidHom).comp outsideInclusion) := by
  let B := (v : {v : HeightOneSpectrum (𝓞 F) // v ∉ S}) → v.val.adicCompletionIntegers F
  have (v : {v : HeightOneSpectrum (𝓞 F) // v ∉ S}) :
      CompactSpace (v.val.adicCompletionIntegers F) := compactSpace_adicCompletionIntegers v.val
  have : CompactSpace B := inferInstanceAs (CompactSpace (∀ _, _))
  obtain ⟨e, he, he', hcoord⟩ := integralAdelesOutside_factors F S
  let f : (integralAdelesOutside F S)ˣ ≃ₜ (SAdeleRing F S)ˣ × Bˣ :=
    ({ Units.mapEquiv e.toMulEquiv with
       continuous_toFun := he.units_map e.toMonoidHom
       continuous_invFun := he'.units_map e.symm.toMonoidHom } : _ ≃ₜ (SAdeleRing F S × B)ˣ).trans
        Homeomorph.prodUnits
  have hp : ⇑((Units.map (adeleProjection F S).toMonoidHom).comp outsideInclusion) =
      Prod.fst ∘ f := by
    funext x
    exact Units.ext (hcoord x.val).1.symm
  rw [hp]
  exact isProperMap_fst_of_compactSpace.comp f.isProperMap

/-- At the empty finite set, the finite factor of the S-idele group is trivial. -/
private theorem archProjection_integral_proper :
    IsProperMap ((Units.map (RingHom.fst (InfiniteAdeleRing F) (FiniteAdeleRing (𝓞 F) F)).toMonoidHom).comp
      (Units.map (integralAdelesOutside F ∅).subtype.toMonoidHom)) := by
  let E := (v : (∅ : Finset (HeightOneSpectrum (𝓞 F)))) → v.val.adicCompletion F
  let : IsEmpty (↑(∅ : Finset (HeightOneSpectrum (𝓞 F)))) :=
    ⟨fun v ↦ Finset.notMem_empty v.val v.property⟩
  let : CompactSpace Eˣ := Finite.compactSpace
  let e := ContinuousMulEquiv.prodUnits (InfiniteAdeleRing F) E
  exact (isProperMap_fst_of_compactSpace.comp e.toHomeomorph.isProperMap).comp
    (outsideUnitProjection_proper F ∅)

/-- Restore the omitted logarithm by imposing the sum-zero equation. -/
private def restoreInfiniteLog (x : logSpace F) (v : InfinitePlace F) : ℝ := by
  classical
  exact if h : v = w₀ then -∑ w, x w else x ⟨v, h⟩

private theorem restoreInfiniteLog_continuous : Continuous (restoreInfiniteLog F) := by
  classical
  apply continuous_pi
  intro v
  by_cases hv : v = w₀
  · have he : (fun x ↦ restoreInfiniteLog F x v) = (fun x : logSpace F ↦ -∑ w, x w) := by
      funext x
      simp [restoreInfiniteLog, hv]
    rw [he]
    exact (continuous_finsetSum Finset.univ fun w _ ↦ continuous_apply w).neg
  · simpa only [restoreInfiniteLog, dite_eq_right hv] using
      (continuous_apply (⟨v,hv⟩ : {w : InfinitePlace F // w ≠ w₀}))

private theorem restoreInfiniteLog_sum (x : logSpace F) : ∑ v, restoreInfiniteLog F x v = 0 := by
  classical
  rw [Fintype.sum_eq_add_sum_subtype_ne _ w₀]
  have h (i : {w : InfinitePlace F // w ≠ w₀}) : restoreInfiniteLog F x i.val = x i := by
    simp [restoreInfiniteLog, i.property]
  rw [show restoreInfiniteLog F x w₀ = -∑ i, x i by simp [restoreInfiniteLog]]
  simp only [h, neg_add_cancel]

private theorem restoreInfiniteLog_of_idele (g : N∞) :
    restoreInfiniteLog F (fun w ↦ infiniteIdeleLog F g.val w.val) =
      infiniteIdeleLog F g.val := by
  classical
  funext v
  by_cases hv : v = w₀
  · subst v
    have h := infiniteIdeleLog_sum_zero F g
    rw [Fintype.sum_eq_add_sum_subtype_ne _ w₀, add_eq_zero_iff_eq_neg] at h
    simpa [restoreInfiniteLog] using h.symm
  · simp only [restoreInfiniteLog, dite_eq_right hv]

/-- The bounded regulator coordinates give a compact set in the full archimedean group. -/
private theorem centeredInfiniteIdeleDomain_subset_compact :
    ∃ A : Set 𝕀∞, IsCompact A ∧ (N∞).subtype '' centeredInfiniteIdeleDomain F b v₀ σ ⊆ A := by
  have hP : IsCompact (closure (centeredRegulatorParallelotope F b)) := by
    rw [centeredRegulatorParallelotope, closure_vadd]
    exact (regulatorParallelotope_precompact F b).vadd _
  refine ⟨_, (infiniteIdeleLog_proper F).isCompact_preimage
    (hP.image (restoreInfiniteLog_continuous F)), ?_⟩
  rintro _ ⟨g, hg, rfl⟩
  exact ⟨_, subset_closure hg.1, restoreInfiniteLog_of_idele F g⟩

/-- Paper: Lemma A.5.2.12(1), p. 693. The union of the ideal-class translates has compact closure. -/
theorem centeredIntegralIdeleDomain_translates_isCompact_closure
    (r : CommRing.Pic (𝓞 F) → N₁) (hr₁ : r 1 = 1)
    (hr : ∀ c, ideleIdealClass F (r c).val = c) :
    IsCompact (closure (⋃ c, r c • centeredIntegralIdeleDomain F b v₀ σ)) := by
  obtain ⟨hT2, _, _, _, _, hClosed⟩ := ideleGroup_topology F
  let : Finite (CommRing.Pic (𝓞 F)) := Finite.of_equiv (ClassGroup (𝓞 F))
    (ClassGroup.equivPic (𝓞 F)).toEquiv
  obtain ⟨A, hA, hD⟩ := centeredInfiniteIdeleDomain_subset_compact F b v₀ σ
  let j := Units.map (integralAdelesOutside F ∅).subtype.toMonoidHom
  let p := (Units.map (RingHom.fst (InfiniteAdeleRing F) (FiniteAdeleRing (𝓞 F) F)).toMonoidHom).comp j
  let C : Set N₁ := Subtype.val ⁻¹' (j '' (p ⁻¹' A))
  have hC : IsCompact C := hClosed.isClosedEmbedding_subtypeVal.isCompact_preimage
    (((archProjection_integral_proper F).isCompact_preimage hA).image
      (isOpenEmbedding_integralAdeleUnits F ∅).continuous)
  refine (isCompact_iUnion fun c ↦ hC.smul (r c)).closure_of_subset
    (Set.iUnion_mono fun c ↦ Set.smul_set_mono ?_)
  rintro g ⟨⟨u, hu⟩, hgu⟩
  refine ⟨u, ?_, hu⟩
  change atInfinity (j u) ∈ A
  exact hu ▸ hD hgu

/-- The strict centered phase bounds contain a neighborhood of the identity. -/
private theorem centeredPhase_mem_nhds {X : Type*} [TopologicalSpace X] {x : X}
    {z : X → ℂ} (hz : ContinuousAt z x) (h₁ : z x = 1) :
    {g | (z g).arg ∈ Ico (-Real.pi / (Units.torsionOrder F : ℝ))
      (Real.pi / (Units.torsionOrder F : ℝ))} ∈ 𝓝 x := by
  let a := Real.pi / (Units.torsionOrder F : ℝ)
  have ha : 0 < a := div_pos Real.pi_pos (by exact_mod_cast Units.torsionOrder_pos F)
  have harg : ContinuousAt (fun g ↦ (z g).arg) x :=
    (Complex.continuousAt_arg (by rw [h₁]; exact Complex.one_mem_slitPlane)).comp hz
  have hA : Ioo (-a) a ∈ 𝓝 ((z x).arg) := by
    rw [h₁, Complex.arg_one]
    exact isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr ha, ha⟩
  refine Filter.mem_of_superset (harg.preimage_mem_nhds hA) fun y hy ↦ ?_
  change (z y).arg ∈ Ico (-Real.pi / _) _
  rw [neg_div]
  exact Ioo_subset_Ico_self hy

/-- Strict inequalities in the regulator and phase coordinates hold near the identity. -/
private theorem centeredInfiniteIdeleDomain_mem_nhds :
    centeredInfiniteIdeleDomain F b v₀ σ ∈ 𝓝 (1 : N∞) := by
  classical
  let B := (b.map (Units.logEmbeddingEquiv F)).ofZLatticeBasis ℝ (Units.unitLattice F)
  have hB (i : Fin (Units.rank F)) : Units.logEmbeddingQuot F (b i) = B i := by
    rw [Module.Basis.ofZLatticeBasis_apply]
    rfl
  let p (g : N∞) : logSpace F := fun w ↦ infiniteIdeleLog F g.val w.val
  have hp : Continuous p := continuous_pi fun w ↦
    (continuous_apply w.val).comp ((infiniteIdeleLog_continuous F).comp continuous_subtype_val)
  have hp₁ : p 1 = 0 := by
    funext w
    change (w.val.mult : ℝ) * Real.log ‖(1 : w.val.Completion)‖ = 0
    simp
  let s : logSpace F := ∑ i, (1 / 2 : ℝ) • B i
  let c (g : N∞) := B.equivFun (s + p g)
  have hc : Continuous c :=
    B.equivFun.toLinearMap.continuous_of_finiteDimensional.comp (continuous_const.add hp)
  have hc₁ (i : Fin (Units.rank F)) : c 1 i = 1 / 2 := by
    simp only [c, hp₁, add_zero, Module.Basis.equivFun_apply, s, B.repr_sum_self]
  let U : Set (Fin (Units.rank F) → ℝ) := Set.pi univ fun _ ↦ Ioo 0 1
  have hU₁ : c 1 ∈ U := by
    intro i _
    rw [hc₁]
    norm_num
  have hu := hc.continuousAt.preimage_mem_nhds
    ((isOpen_set_pi finite_univ fun _ _ ↦ isOpen_Ioo).mem_nhds hU₁)
  let z (g : N∞) := σ (extensionEmbedding v₀ (g.val.val v₀))
  have hz : Continuous z := σ.toLinearMap.continuous_of_finiteDimensional.comp
    ((isometry_extensionEmbedding v₀).continuous.comp
      ((continuous_apply v₀).comp (Units.continuous_val.comp continuous_subtype_val)))
  have hz₁ : z 1 = 1 := by
    change σ (extensionEmbedding v₀ 1) = 1
    simp
  filter_upwards [hu, centeredPhase_mem_nhds F hz.continuousAt hz₁] with g hg harg
  refine ⟨?_, harg⟩
  simp only [centeredRegulatorParallelotope, hB]
  rw [Set.mem_vadd_set_iff_neg_vadd_mem, neg_neg, vadd_eq_add]
  change s + p g ∈ ZSpan.fundamentalDomain B
  rw [ZSpan.mem_fundamentalDomain, ← Module.Basis.equivFun_apply]
  exact fun i ↦ Ioo_subset_Ico_self (hg i (mem_univ i))

/-- Paper: Lemma A.5.2.12(1), p. 693. The identity is interior to the union of the ideal-class translates. -/
theorem one_mem_interior_centeredIntegralIdeleDomain_translates
    (r : CommRing.Pic (𝓞 F) → N₁) (hr₁ : r 1 = 1)
    (hr : ∀ c, ideleIdealClass F (r c).val = c) :
    (1 : N₁) ∈ interior (⋃ c, r c • centeredIntegralIdeleDomain F b v₀ σ) := by
  let p : N₁ → 𝕀∞ := fun g ↦ atInfinity g.val
  have hp : Continuous p := (continuous_fst.units_map _).comp continuous_subtype_val
  obtain ⟨W, hW, hW_eq⟩ := IsInducing.subtypeVal.isOpen_iff.mp
    (isOpen_interior (s := centeredInfiniteIdeleDomain F b v₀ σ))
  have h₁ : (1 : N∞) ∈ interior (centeredInfiniteIdeleDomain F b v₀ σ) :=
    mem_interior_iff_mem_nhds.mpr (centeredInfiniteIdeleDomain_mem_nhds F b v₀ σ)
  let U : Set N₁ := {g | g.val ∈ (Units.map (integralAdelesOutside F ∅).subtype.toMonoidHom).range}
    ∩ p ⁻¹' W
  have hU : IsOpen U := ((isOpenEmbedding_integralAdeleUnits F ∅).isOpen_range.preimage
    continuous_subtype_val).inter (hW.preimage hp)
  refine interior_maximal (t := U) ?_ hU ⟨⟨1, map_one _⟩, ?_⟩
  · intro g hg
    let x : N∞ := ⟨p g, atInfinity_mem_ker_of_integral F g hg.1⟩
    have hx : x ∈ interior (centeredInfiniteIdeleDomain F b v₀ σ) := hW_eq ▸ hg.2
    refine Set.mem_iUnion.mpr ⟨1, ?_⟩
    rw [hr₁, one_smul]
    exact ⟨hg.1, ⟨x, interior_subset hx, rfl⟩⟩
  · have h : (1 : N∞) ∈ Subtype.val ⁻¹' W := hW_eq.symm ▸ h₁
    change (1 : 𝕀∞) ∈ W at h
    change atInfinity (1 : IdeleGroup (𝓞 F) F) ∈ W
    rwa [map_one]

/-- In the finite-place factors both a unit and its inverse are bounded on bounded log
intervals. Together with archimedean properness this makes the full S-logarithm proper. -/
private theorem centered_sIdeleLog_proper : IsProperMap (sIdeleLog F S) := by
  let L (v : S) (u : (v.val.adicCompletion F)ˣ) := Real.log ‖u.val‖
  have hL (v : S) : IsProperMap (L v) := by
    let := properSpace_adicCompletion (K := F) v.val
    have hn : IsProperMap (fun x : v.val.adicCompletion F ↦ ‖x‖) := by
      refine isProperMap_iff_isCompact_preimage.mpr ⟨continuous_norm, fun {K} hK ↦ ?_⟩
      obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall (0 : ℝ)
      refine (isCompact_closedBall (0 : v.val.adicCompletion F) r).of_isClosed_subset
        (hK.isClosed.preimage continuous_norm) (fun x hx ↦ ?_)
      have hx' := Metric.mem_closedBall.mp (hr hx)
      exact Metric.mem_closedBall.mpr (by
        simpa only [dist_zero_right, Real.norm_of_nonneg (norm_nonneg x)] using hx')
    let radii (x : ℝ) := (Real.exp x, Real.exp (-x))
    refine isProperMap_of_comp_of_t2
      (Units.continuous_val.norm.log (fun u ↦ norm_ne_zero_iff.mpr u.ne_zero))
      (g := radii) (Real.continuous_exp.prodMk (Real.continuous_exp.comp continuous_neg)) ?_
    convert (hn.prodMap (hn.comp MulOpposite.opHomeomorph.symm.isProperMap)).comp
      (Units.isClosedEmbedding_embedProduct (α := v.val.adicCompletion F)).isProperMap using 1
    funext u
    change radii (L v u) = (‖u.val‖, ‖u.inv‖)
    simp [radii, L, Real.exp_neg, Real.exp_log (norm_pos_iff.mpr u.ne_zero), Units.inv_eq_val_inv]
  let e := ContinuousMulEquiv.prodUnits (InfiniteAdeleRing F) ((v : S) → v.val.adicCompletion F)
  let ef := ContinuousMulEquiv.piUnits (M := fun v : S ↦ v.val.adicCompletion F)
  exact Homeomorph.sumArrowHomeomorphProdArrow.symm.isProperMap.comp
    (((infiniteIdeleLog_proper F).prodMap ((IsProperMap.pi_map hL).comp
      ef.toHomeomorph.isProperMap)).comp e.toHomeomorph.isProperMap)

/-- The norm-one condition is the closed equation that the logarithms sum to zero. -/
private theorem centered_sIdeleNorm_ker_closed : IsClosed (Nₛ : Set (SAdeleRing F S)ˣ) := by
  have heq : (Nₛ : Set (SAdeleRing F S)ˣ) = {g | ∑ i, sIdeleLog F S g i = 0} := by
    ext g
    change g ∈ Nₛ ↔ ∑ i, sIdeleLog F S g i = 0
    rw [sIdeleLog_sum]
    constructor
    · intro hg
      rw [MonoidHom.mem_ker.mp hg]
      simp
    · intro hg
      apply Units.ext
      apply NNReal.coe_injective
      exact Real.eq_one_of_pos_of_log_eq_zero (NNReal.coe_pos.mpr (Units.zero_lt _)) hg
  rw [heq]
  exact isClosed_eq (continuous_finsetSum _ fun i _ ↦
    (continuous_apply i).comp (centered_sIdeleLog_proper F S).continuous) continuous_const

/-- The linear combination of the logarithms of the S-unit basis lifts. -/
private def centeredSBasisMap :
    (Fin sRank(F, S) → ℝ) →ₗ[ℝ] (InfinitePlace F ⊕ S → ℝ) :=
  Fintype.linearCombination ℝ (fun i ↦ sIdeleLog F S (unitAtS (bₛ i).toMul.out))

/-- The centered S-regulator box is the image of the coordinate box. -/
private theorem centeredSRegulatorParallelotope_eq_image :
    centeredSRegulatorParallelotope F S bₛ =
      centeredSBasisMap F S bₛ '' Set.pi univ (fun _ ↦ Ico (-1 / 2 : ℝ) (1 / 2)) := by
  ext x
  simp only [centeredSRegulatorParallelotope, Set.mem_ofPred_eq, Set.mem_image, Set.mem_pi,
    Set.mem_univ, true_implies, centeredSBasisMap, Fintype.linearCombination_apply]
  exact exists_congr (fun t ↦ and_congr_right (fun _ ↦ eq_comm))

/-- The archimedean and adic factors of the S-ideles are second countable. -/
private theorem centeredSIdele_borelSpace : BorelSpace (SAdeleRing F S)ˣ := by
  let (v : S) : ProperSpace (v.val.adicCompletion F) := properSpace_adicCompletion v.val
  let (w : InfinitePlace F) : SecondCountableTopology w.Completion :=
    (isometry_extensionEmbedding w).isEmbedding.secondCountableTopology
  exact sIdele_borelSpace F S

/-- Paper: Lemma A.5.2.12(2), p. 693. The centered S-local domain is Borel. -/
theorem centeredSLocalIdeleDomain_measurableSet :
    MeasurableSet (centeredSLocalIdeleDomain F v₀ σ S bₛ) := by
  let : BorelSpace (SAdeleRing F S)ˣ := centeredSIdele_borelSpace F S
  have hinj := (sUnitLog_basis_linearIndependent F S bₛ).fintypeLinearCombination_injective
  have hP : MeasurableSet (centeredSRegulatorParallelotope F S bₛ) := by
    rw [centeredSRegulatorParallelotope_eq_image]
    have he := LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.mpr hinj)
    exact he.measurableEmbedding.measurableSet_image.mpr
      (MeasurableSet.pi countable_univ fun _ _ ↦ measurableSet_Ico)
  let z (g : Nₛ) := σ (extensionEmbedding v₀ (g.val.val.1 v₀))
  have hz : Continuous z := σ.toLinearMap.continuous_of_finiteDimensional.comp
    ((isometry_extensionEmbedding v₀).continuous.comp ((continuous_apply v₀).comp
      (continuous_fst.comp (Units.continuous_val.comp continuous_subtype_val))))
  exact (hP.preimage (((centered_sIdeleLog_proper F S).continuous.comp
    (continuous_subtype_val : Continuous fun g : Nₛ ↦ g.val)).measurable)).inter
    (measurableSet_Ico.preimage (Complex.measurable_arg.comp hz.measurable))

/-- Paper: Lemma A.5.2.12(2), p. 693. The centered S-local domain has compact closure. -/
theorem centeredSLocalIdeleDomain_isCompact_closure :
    IsCompact (closure (centeredSLocalIdeleDomain F v₀ σ S bₛ)) := by
  have : T2Space (SAdeleRing F S)ˣ := (sIdeleGroup_description F S).2.1
  have hBox := isCompact_Icc (a := (-1 / 2 : Fin sRank(F, S) → ℝ)) (b := 1 / 2)
  have hc := (centered_sIdeleLog_proper F S).isCompact_preimage
    (hBox.image ((centeredSBasisMap F S bₛ).continuous_of_finiteDimensional))
  refine ((centered_sIdeleNorm_ker_closed F S).isClosedEmbedding_subtypeVal.isCompact_preimage
    hc).closure_of_subset ?_
  rintro g ⟨⟨t, ht, heq⟩, -⟩
  exact ⟨t, ⟨fun i ↦ (ht i).1, fun i ↦ (ht i).2.le⟩, heq.symm⟩

/-- Paper: Lemma A.5.2.12(2), p. 693. The identity lies in the interior of the centered S-local domain. -/
theorem one_mem_interior_centeredSLocalIdeleDomain :
    1 ∈ interior (centeredSLocalIdeleDomain F v₀ σ S bₛ) := by
  classical
  let L := centeredSBasisMap F S bₛ
  have hL : Injective L :=
    (sUnitLog_basis_linearIndependent F S bₛ).fintypeLinearCombination_injective
  have hLrange : L.range = Submodule.span ℝ
      (Set.range (fun i : Fin sRank(F, S) ↦ sIdeleLog F S (unitAtS (bₛ i).toMul.out))) := by
    change (Fintype.linearCombination ℝ _).range = _
    rw [Fintype.range_linearCombination]
  let e := LinearEquiv.ofInjective L hL
  let sum : (InfinitePlace F ⊕ S → ℝ) →ₗ[ℝ] ℝ := ∑ j, LinearMap.proj j
  have hsum (x) : sum x = ∑ j, x j := by simp [sum, LinearMap.sum_apply]
  have hn : sum ≠ 0 := by
    intro h
    let i : InfinitePlace F ⊕ S := Sum.inl (Classical.arbitrary _)
    have he := congrArg (fun f : (_ → ℝ) →ₗ[ℝ] ℝ ↦ f (Pi.single i 1)) h
    simp [hsum] at he
  have hrange : L.range = sum.ker := by
    apply Submodule.eq_of_le_of_finrank_le
    · rw [hLrange]
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      change sum (sIdeleLog F S (unitAtS (bₛ i).toMul.out)) = 0
      rw [hsum, sIdeleLog_sum]
      have hunit := (sIdeleNorm_spec F S).2 ⟨(bₛ i).toMul.out, rfl⟩
      rw [show sIdeleNorm F S (unitAtS (bₛ i).toMul.out) = 1 from hunit]
      simp
    · have hdim := Module.Dual.finrank_ker_add_one_of_ne_zero hn
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_coe] at hdim
      have hr := e.finrank_eq
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hr
      omega
  have hmem (g : Nₛ) : sIdeleLog F S g.val ∈ L.range := by
    rw [hrange, LinearMap.mem_ker, hsum, sIdeleLog_sum, MonoidHom.mem_ker.mp g.property]
    simp
  let c (g : Nₛ) := e.symm ⟨sIdeleLog F S g.val, hmem g⟩
  have hc : Continuous c := e.symm.toLinearMap.continuous_of_finiteDimensional.comp
    (((centered_sIdeleLog_proper F S).continuous.comp continuous_subtype_val).subtype_mk hmem)
  have hc₁ : c 1 = 0 := by
    have hlog : sIdeleLog F S 1 = 0 := (sUnitLogHom F S).map_one
    change e.symm (⟨sIdeleLog F S 1, hmem 1⟩ : L.range) = 0
    rw [show (⟨sIdeleLog F S 1, hmem 1⟩ : L.range) = 0 from Subtype.ext hlog, map_zero]
  let U : Set (Fin sRank(F, S) → ℝ) := Set.pi univ (fun _ ↦ Ioo (-1 / 2 : ℝ) (1 / 2))
  have hUc : c 1 ∈ U := by
    rw [hc₁]
    intro i _
    norm_num
  have hU := hc.continuousAt.preimage_mem_nhds
    ((isOpen_set_pi finite_univ fun _ _ ↦ isOpen_Ioo).mem_nhds hUc)
  let z (g : Nₛ) := σ (extensionEmbedding v₀ (g.val.val.1 v₀))
  have hz : Continuous z := σ.toLinearMap.continuous_of_finiteDimensional.comp
    ((isometry_extensionEmbedding v₀).continuous.comp ((continuous_apply v₀).comp
      (continuous_fst.comp (Units.continuous_val.comp continuous_subtype_val))))
  have hz₁ : z 1 = 1 := by
    change σ (extensionEmbedding v₀ 1) = 1
    simp
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [hU, centeredPhase_mem_nhds F hz.continuousAt hz₁] with g hg harg
  refine ⟨⟨c g, fun i ↦ Ioo_subset_Ico_self (hg i (mem_univ i)), ?_⟩, harg⟩
  exact (congrArg Subtype.val (e.apply_symm_apply ⟨sIdeleLog F S g.val, hmem g⟩)).symm

/-- Projection to the S-components preserves the norm on outside units. -/
private def centeredOutsideNormOneProjection :
    ((ideleNorm F).comp outsideInclusion).ker →* Nₛ :=
  (((Units.map (adeleProjection F S).toMonoidHom).comp outsideInclusion).comp
    (Subgroup.subtype ((ideleNorm F).comp outsideInclusion).ker)).codRestrict _
      (fun g ↦ ((sIdeleNorm_spec F S).1 g.val).symm.trans g.property)

/-- The norm-one projection is proper because the outside factors are compact. -/
private theorem centeredOutsideNormOneProjection_proper :
    IsProperMap (centeredOutsideNormOneProjection F S) := by
  let p := (Units.map (adeleProjection F S).toMonoidHom).comp outsideInclusion
  have : T2Space (SAdeleRing F S)ˣ := (sIdeleGroup_description F S).2.1
  have hp := outsideUnitProjection_proper F S
  have hclosed : IsClosed (((ideleNorm F).comp outsideInclusion).ker : Set ((integralAdelesOutside F S)ˣ)) := by
    have heq : (((ideleNorm F).comp outsideInclusion).ker : Set ((integralAdelesOutside F S)ˣ)) = p ⁻¹' (Nₛ : Set (SAdeleRing F S)ˣ) := by
      ext g
      change ideleNorm F (outsideInclusion g) = 1 ↔ sIdeleNorm F S (p g) = 1
      rw [(sIdeleNorm_spec F S).1 g]
      rfl
    exact heq ▸ (centered_sIdeleNorm_ker_closed F S).preimage hp.continuous
  exact isProperMap_of_comp_of_t2
    ((hp.continuous.comp continuous_subtype_val).subtype_mk _) continuous_subtype_val
    (hp.comp hclosed.isClosedEmbedding_subtypeVal.isProperMap)

private theorem centeredOutsideIdeleDomain_eq_preimage :
    centeredOutsideIdeleDomain F v₀ σ S bₛ =
      centeredOutsideNormOneProjection F S ⁻¹' centeredSLocalIdeleDomain F v₀ σ S bₛ := by
  ext g
  exact Subtype.val_injective.mem_set_image (a := centeredOutsideNormOneProjection F S g)

/-- Paper: Lemma A.5.2.12(3), p. 693. The pullback with all outside units is Borel. -/
theorem centeredOutsideIdeleDomain_measurableSet
    [MeasurableSpace ((ideleNorm F).comp outsideInclusion).ker]
    [BorelSpace ((ideleNorm F).comp outsideInclusion).ker] :
    MeasurableSet (centeredOutsideIdeleDomain F v₀ σ S bₛ) := by
  let : BorelSpace (SAdeleRing F S)ˣ := centeredSIdele_borelSpace F S
  rw [centeredOutsideIdeleDomain_eq_preimage]
  exact (centeredSLocalIdeleDomain_measurableSet F v₀ σ S bₛ).preimage
    (centeredOutsideNormOneProjection_proper F S).continuous.measurable

/-- Paper: Lemma A.5.2.12(3), p. 693. The pullback with all outside units has compact closure. -/
theorem centeredOutsideIdeleDomain_isCompact_closure :
    IsCompact (closure (centeredOutsideIdeleDomain F v₀ σ S bₛ)) := by
  have : T2Space (AdeleRing (𝓞 F) F) := (adeleHausdorff_ideleLocallyCompact F).1
  rw [centeredOutsideIdeleDomain_eq_preimage]
  exact ((centeredOutsideNormOneProjection_proper F S).isCompact_preimage
    (centeredSLocalIdeleDomain_isCompact_closure F v₀ σ S bₛ)).closure_of_subset
      (Set.preimage_mono subset_closure)

/-- Paper: Lemma A.5.2.12(3), p. 693. The identity lies in the interior of the pullback with all outside units. -/
theorem one_mem_interior_centeredOutsideIdeleDomain :
    1 ∈ interior (centeredOutsideIdeleDomain F v₀ σ S bₛ) := by
  rw [centeredOutsideIdeleDomain_eq_preimage]
  have h := (centeredOutsideNormOneProjection_proper F S).continuous
  apply mem_interior_iff_mem_nhds.mpr
  apply h.continuousAt.preimage_mem_nhds
  rw [map_one]
  exact mem_interior_iff_mem_nhds.mp (one_mem_interior_centeredSLocalIdeleDomain F v₀ σ S bₛ)

end

/-- Paper: Lemma A.5.2.13(1), p. 694. The interior of the centered archimedean
domain contains the identity and is therefore a neighborhood of it. -/
theorem interior_centeredInfiniteIdeleDomain_mem_nhds :
    interior (centeredInfiniteIdeleDomain F b v₀ σ) ∈ 𝓝 (1 : N∞) := by
  exact interior_mem_nhds.mpr (centeredInfiniteIdeleDomain_mem_nhds F b v₀ σ)

/-- The norm of an infinite idele is the exponential of the sum of its logarithms. -/
private theorem infiniteIdeleNorm_eq_exp_sum_log (g : 𝕀∞) :
    ((infiniteIdeleNorm F g).val : ℝ) = Real.exp (∑ v, infiniteIdeleLog F g v) := by
  simp only [infiniteIdeleNorm, MonoidHom.finsetProd_apply, Units.coe_prod, MonoidHom.pow_apply,
    NNReal.coe_prod]
  change (∏ v : InfinitePlace F, ‖g.val v‖ ^ v.mult) = _
  rw [Real.exp_sum]
  apply Finset.prod_congr rfl
  intro v _
  have hne : g.val v ≠ 0 := (Units.map (Pi.evalRingHom InfinitePlace.Completion v).toMonoidHom
    g).ne_zero
  rw [infiniteIdeleLog, Real.exp_nat_mul, Real.exp_log (norm_pos_iff.mpr hne)]

/-- On norm-one infinite ideles the logarithms with one place omitted form an open map. -/
private theorem isOpenMap_infiniteIdeleLog_omit :
    IsOpenMap (fun g : N∞ ↦ (fun w : {w : InfinitePlace F // w ≠ w₀} ↦
      infiniteIdeleLog F g.val w.val) : N∞ → logSpace F) := by
  classical
  let L : N∞ →* Multiplicative (logSpace F) :=
    MonoidHom.mk' (fun g ↦ Multiplicative.ofAdd (fun w ↦ infiniteIdeleLog F g.val w.val))
      (fun g h ↦ congrArg (fun l : InfinitePlace F → ℝ ↦
        Multiplicative.ofAdd (fun w : {w : InfinitePlace F // w ≠ w₀} ↦ l w.val))
        (infiniteIdeleLog_mul F g.val h.val))
  have hcont : Continuous L := continuous_pi fun w ↦
    (continuous_apply w.val).comp ((infiniteIdeleLog_continuous F).comp continuous_subtype_val)
  have hsurj : Surjective L := by
    intro x
    -- Restore the omitted coordinate so the full logarithm sums to zero.
    let y (v : InfinitePlace F) := if hv : v = w₀ then -∑ w, x.toAdd w else x.toAdd ⟨v, hv⟩
    have hy (v : {w : InfinitePlace F // w ≠ w₀}) : y v.val = x.toAdd v := dite_eq_right v.property
    obtain ⟨g, hg⟩ := infiniteIdeleLog_surjective F y
    have hs : ∑ v, y v = 0 := by
      rw [Fintype.sum_eq_add_sum_subtype_ne _ w₀]
      simp only [hy]
      simp [y]
    have hn : infiniteIdeleNorm F g = 1 := by
      apply Units.ext
      apply NNReal.coe_injective
      rw [infiniteIdeleNorm_eq_exp_sum_log, hg, hs, Real.exp_zero]
      rfl
    refine ⟨⟨g, hn⟩, congrArg Multiplicative.ofAdd (funext fun v ↦ ?_)⟩
    exact (congrFun hg v.val).trans (hy v)
  have : SigmaCompactSpace 𝕀∞ :=
    ⟨⟨fun n ↦ infiniteIdeleLog F ⁻¹' compactCovering (InfinitePlace F → ℝ) n,
      fun n ↦ (infiniteIdeleLog_proper F).isCompact_preimage (isCompact_compactCovering _ n),
      by rw [← preimage_iUnion, iUnion_compactCovering, preimage_univ]⟩⟩
  have : SigmaCompactSpace N∞ := (infiniteIdeleNorm_ker_closed F).sigmaCompactSpace
  exact L.isOpenMap_of_sigmaCompact hsurj hcont

/-- Interior points of the centered domain have arguments strictly inside the angular sector. -/
private theorem arg_mem_Ioo_of_mem_interior_centeredInfiniteIdeleDomain
    (g : N∞) (hg : g ∈ interior (centeredInfiniteIdeleDomain F b v₀ σ)) :
    (σ (extensionEmbedding v₀ (g.val.val v₀))).arg ∈
      Ioo (-(Real.pi / (Units.torsionOrder F : ℝ))) (Real.pi / (Units.torsionOrder F : ℝ)) := by
  classical
  let a := Real.pi / (Units.torsionOrder F : ℝ)
  have hn : (0 : ℝ) < Units.torsionOrder F := Nat.cast_pos.mpr (Units.torsionOrder_pos F)
  have ha : 0 < a := div_pos Real.pi_pos hn
  have hπ : a < Real.pi := by
    have hn₂ : (2 : ℝ) ≤ Units.torsionOrder F := by
      obtain ⟨m, hm⟩ := Units.even_torsionOrder F
      have := Units.torsionOrder_pos F
      exact_mod_cast (show 2 ≤ Units.torsionOrder F by omega)
    exact (div_lt_iff₀ hn).mpr (by nlinarith [Real.pi_pos])
  let z (x : N∞) := σ (extensionEmbedding v₀ (x.val.val v₀))
  have hsector (x : N∞) (hx : x ∈ centeredInfiniteIdeleDomain F b v₀ σ) :
      (z x).arg ∈ Ico (-a) a := by
    have hang : (z x).arg ∈ Ico (-Real.pi / (Units.torsionOrder F : ℝ)) a := hx.2
    simpa only [neg_div] using hang
  have hangle := hsector g (interior_subset hg)
  change (z g).arg ∈ Ioo (-a) a
  by_cases hv : v₀.IsReal
  · have hpos := (inCenteredTorsionSector_real F v₀ σ hv _).mp (interior_subset hg).2
    change 0 < extensionEmbeddingOfIsReal hv (g.val.val v₀) at hpos
    have hz : (z g).arg = 0 := by
      dsimp only [z]
      rw [← extensionEmbeddingOfIsReal_apply hv]
      have hσ (y : ℝ) : σ (y : ℂ) = (y : ℂ) := σ.commutes y
      rw [hσ, Complex.arg_ofReal_of_nonneg hpos.le]
    rw [hz]
    exact ⟨neg_lt_zero.mpr ha, ha⟩
  · -- Vary the argument at the chosen place while keeping every local norm fixed.
    let e := isometryEquivComplexOfIsComplex (InfinitePlace.not_isReal_iff_isComplex.mp hv)
    let p (t : ℝ) := (‖z g‖ : ℂ) * Complex.exp ((t : ℂ) * Complex.I)
    let q (t : ℝ) := e.symm (σ.symm (p t))
    have hp : Continuous p := by dsimp only [p]; fun_prop
    have hq : Continuous q :=
      e.symm.isometry.continuous.comp
        (σ.symm.toLinearMap.continuous_of_finiteDimensional.comp hp)
    have hσ : Isometry σ := by
      change Isometry (σ.toAlgHom : ℂ → ℂ)
      rcases Complex.real_algHom_eq_id_or_conj σ.toAlgHom with h | h
      · rw [h]; exact isometry_id
      · rw [h]; exact Complex.isometry_conj
    have hz (t : ℝ) : σ (extensionEmbedding v₀ (q t)) = p t := by
      change σ (e (e.symm (σ.symm (p t)))) = p t
      rw [e.apply_symm_apply, AlgEquiv.apply_symm_apply]
    have hnorm (t : ℝ) : ‖q t‖ = ‖g.val.val v₀‖ := by
      have hf := hσ.comp (isometry_extensionEmbedding v₀)
      have hzero : σ (extensionEmbedding v₀ 0) = 0 := by simp
      rw [← hf.norm_map_of_map_zero hzero (q t),
        ← hf.norm_map_of_map_zero hzero (g.val.val v₀)]
      change ‖σ (extensionEmbedding v₀ (q t))‖ = ‖z g‖
      rw [hz]
      simp [p, Complex.norm_real, Complex.norm_exp_ofReal_mul_I]
    have hne (t : ℝ) : q t ≠ 0 := norm_ne_zero_iff.mp
      ((hnorm t).trans_ne (norm_ne_zero_iff.mpr (atPlace g.val).ne_zero))
    let u (t : ℝ) := Units.mk0 (q t) (hne t)
    have hu : Continuous u := Units.continuous_iff.mpr
      ⟨hq, continuousOn_inv₀.comp_continuous hq hne⟩
    let E := ContinuousMulEquiv.piUnits (M := InfinitePlace.Completion (K := F))
    let r (t : ℝ) : 𝕀∞ := E.symm (Function.update (E g.val) v₀ (u t))
    have hr : Continuous r :=
      E.symm.continuous.comp ((continuous_update v₀).comp (continuous_const.prodMk hu))
    have hrnorm (t : ℝ) (v : InfinitePlace F) : ‖(r t).val v‖ = ‖g.val.val v‖ := by
      change ‖(Function.update (E g.val) v₀ (u t) v).val‖ = _
      by_cases h : v = v₀
      · subst v
        rw [Function.update_self]
        exact hnorm t
      · rw [Function.update_of_ne h]
        rfl
    have hrone (t : ℝ) : infiniteIdeleNorm F (r t) = 1 := by
      apply Units.ext
      apply NNReal.coe_injective
      rw [infiniteIdeleNorm_eq_exp_sum_log, show infiniteIdeleLog F (r t) =
        infiniteIdeleLog F g.val from funext fun v ↦ by rw [infiniteIdeleLog, infiniteIdeleLog, hrnorm],
        infiniteIdeleLog_sum_zero, Real.exp_zero]
      rfl
    let s (t : ℝ) : N∞ := ⟨r t, hrone t⟩
    have hs : Continuous s := hr.subtype_mk _
    have hsarg (t : ℝ) (ht : t ∈ Ioo (-Real.pi) Real.pi) : (z (s t)).arg = t := by
      have hcoord : (s t).val.val v₀ = q t := by
        change (Function.update (E g.val) v₀ (u t) v₀).val = _
        rw [Function.update_self]
        rfl
      have hzp : z (s t) = p t := by
        change σ (extensionEmbedding v₀ ((s t).val.val v₀)) = p t
        rw [hcoord, hz]
      have hzg : z g ≠ 0 := (map_ne_zero σ).mpr
        ((map_ne_zero (extensionEmbedding v₀)).mpr (atPlace g.val).ne_zero)
      rw [hzp]
      change ((‖z g‖ : ℂ) * Complex.exp ((t : ℂ) * Complex.I)).arg = t
      rw [Complex.arg_real_mul _ (norm_pos_iff.mpr hzg), ← Circle.coe_exp]
      exact Circle.arg_exp ht.1 ht.2.le
    have hsg : s ((z g).arg) = g := by
      apply Subtype.ext
      apply E.injective
      change Function.update (E g.val) v₀ (u ((z g).arg)) = _
      apply Function.update_eq_self_iff.mpr
      apply Units.ext
      apply (σ.injective.comp (isometry_extensionEmbedding v₀).injective)
      change σ (extensionEmbedding v₀ (q ((z g).arg))) = z g
      rw [hz]
      exact Complex.norm_mul_exp_arg_mul_I _
    have hev : ∀ᶠ t in 𝓝 ((z g).arg), s t ∈ centeredInfiniteIdeleDomain F b v₀ σ := by
      apply hs.continuousAt.preimage_mem_nhds
      rw [hsg]
      exact mem_interior_iff_mem_nhds.mp hg
    have hnear : Ioo (-Real.pi) Real.pi ∈ 𝓝 ((z g).arg) :=
      isOpen_Ioo.mem_nhds ⟨(neg_lt_neg hπ).trans_le hangle.1, hangle.2.trans hπ⟩
    have hIco : Ico (-a) a ∈ 𝓝 ((z g).arg) := by
      filter_upwards [hev, hnear] with t ht htπ
      simpa only [hsarg t htπ] using hsector (s t) ht
    rwa [← interior_Ico, mem_interior_iff_mem_nhds]

/-- Paper: Lemma A.5.2.13(1), p. 694. The interior of the centered archimedean
domain is invariant under inversion. -/
theorem inv_interior_centeredInfiniteIdeleDomain :
    (interior (centeredInfiniteIdeleDomain F b v₀ σ))⁻¹ =
      interior (centeredInfiniteIdeleDomain F b v₀ σ) := by
  classical
  let B := (b.map (Units.logEmbeddingEquiv F)).ofZLatticeBasis ℝ (Units.unitLattice F)
  have hB (i : Fin (Units.rank F)) : Units.logEmbeddingQuot F (b i) = B i := by
    rw [Module.Basis.ofZLatticeBasis_apply]
    rfl
  let p (g : N∞) : logSpace F := fun w ↦ infiniteIdeleLog F g.val w.val
  let c (g : N∞) := B.equivFun (p g)
  have hc : Continuous c :=
    B.equivFun.toLinearMap.continuous_of_finiteDimensional.comp (continuous_pi fun w ↦
      (continuous_apply w.val).comp ((infiniteIdeleLog_continuous F).comp continuous_subtype_val))
  have hcOpen : IsOpenMap c :=
    (B.equivFun.toLinearMap.isOpenMap_of_finiteDimensional B.equivFun.surjective).comp
      (isOpenMap_infiniteIdeleLog_omit F)
  let V : Set (Fin (Units.rank F) → ℝ) := Set.pi univ fun _ ↦ Ico (-(1 / 2)) (1 / 2)
  let U : Set (Fin (Units.rank F) → ℝ) := Set.pi univ fun _ ↦ Ioo (-(1 / 2)) (1 / 2)
  have hV : interior V = U := by
    simp only [V, interior_pi_set finite_univ, interior_Ico, U]
  have hlog (g : N∞) : p g ∈ centeredRegulatorParallelotope F b ↔ c g ∈ V := by
    simp only [centeredRegulatorParallelotope, hB]
    rw [Set.mem_vadd_set_iff_neg_vadd_mem, neg_neg, vadd_eq_add]
    change (∑ i, (1 / 2 : ℝ) • B i) + p g ∈ ZSpan.fundamentalDomain B ↔ _
    simp only [ZSpan.mem_fundamentalDomain, map_add, Finsupp.add_apply, B.repr_sum_self, V,
      Set.mem_pi, mem_univ, forall_const, mem_Ico, c, Module.Basis.equivFun_apply]
    exact forall_congr' fun i ↦ by constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  have hcinv (g : N∞) : c g⁻¹ = -c g := by
    let L : 𝕀∞ →* Multiplicative (InfinitePlace F → ℝ) :=
      MonoidHom.mk' (fun x ↦ Multiplicative.ofAdd (infiniteIdeleLog F x))
        (infiniteIdeleLog_mul F)
    have hinv : infiniteIdeleLog F (g.val⁻¹) = -infiniteIdeleLog F g.val := map_inv L g.val
    change B.equivFun (p g⁻¹) = _
    rw [show p g⁻¹ = -p g from funext fun w ↦ congrFun hinv w.val, map_neg]
  let z (g : N∞) := σ (extensionEmbedding v₀ (g.val.val v₀))
  have hz : Continuous z :=
    σ.toLinearMap.continuous_of_finiteDimensional.comp
      ((isometry_extensionEmbedding v₀).continuous.comp
        ((continuous_apply v₀).comp (Units.continuous_val.comp continuous_subtype_val)))
  have hzne (g : N∞) : z g ≠ 0 := (map_ne_zero σ).mpr
    ((map_ne_zero (extensionEmbedding v₀)).mpr (atPlace g.val).ne_zero)
  have hzinv (g : N∞) : z g⁻¹ = (z g)⁻¹ := by
    let f : N∞ →* ℂˣ := (Units.map (σ.toRingHom.comp
      (extensionEmbedding v₀)).toMonoidHom).comp ((atPlace).comp (N∞).subtype)
    have hf (x : N∞) : (f x).val = z x := rfl
    simpa only [Units.val_inv_eq_inv_val, hf] using congrArg Units.val (map_inv f g)
  let a := Real.pi / (Units.torsionOrder F : ℝ)
  have hle : a ≤ Real.pi := div_le_self Real.pi_pos.le (by exact_mod_cast Units.torsionOrder_pos F)
  have hkey (g : N∞) (hg : g ∈ interior (centeredInfiniteIdeleDomain F b v₀ σ)) :
      g⁻¹ ∈ interior (centeredInfiniteIdeleDomain F b v₀ σ) := by
    have hlogmem : c g ∈ U := by
      rw [← hV]
      have hsubset : centeredInfiniteIdeleDomain F b v₀ σ ⊆ c ⁻¹' V :=
        fun x hx ↦ (hlog x).mp hx.1
      exact hcOpen.interior_preimage_subset_preimage_interior (interior_mono hsubset hg)
    have hang : (z g).arg ∈ Ioo (-a) a :=
      arg_mem_Ioo_of_mem_interior_centeredInfiniteIdeleDomain F b v₀ σ g hg
    have hanginv : (z g⁻¹).arg ∈ Ioo (-a) a := by
      rw [hzinv, Complex.arg_inv, ite_eq_right (hang.2.trans_le hle).ne]
      exact ⟨neg_lt_neg hang.2, neg_lt_of_neg_lt hang.1⟩
    let W : Set N∞ := (c ⁻¹' U) ∩ (z ⁻¹' (Complex.slitPlane ∩ Complex.arg ⁻¹' Ioo (-a) a))
    have hW : IsOpen W := ((isOpen_set_pi finite_univ fun _ _ ↦ isOpen_Ioo).preimage hc).inter
      ((Complex.continuousOn_arg.isOpen_inter_preimage Complex.isOpen_slitPlane isOpen_Ioo).preimage hz)
    refine interior_maximal (t := W) ?_ hW ?_
    · intro x hx
      refine ⟨(hlog x).mpr (fun i hi ↦ Ioo_subset_Ico_self (hx.1 i hi)), ?_⟩
      change (z x).arg ∈ Ico (-Real.pi / _) _
      rw [neg_div]
      exact Ioo_subset_Ico_self hx.2.2
    · refine ⟨?_, Complex.mem_slitPlane_iff_arg.mpr
        ⟨(hanginv.2.trans_le hle).ne, hzne _⟩, hanginv⟩
      change c g⁻¹ ∈ U
      rw [hcinv]
      intro i hi
      exact ⟨neg_lt_neg (hlogmem i hi).2, neg_lt_of_neg_lt (hlogmem i hi).1⟩
  ext g
  exact ⟨fun hg ↦ by simpa only [inv_inv] using hkey g⁻¹ hg, hkey g⟩

/-- Paper: (A.5.2.19)–(A.5.2.20), p. 694. In the norm-one group the regulator
coefficients and all signed complex arguments lie in the same shrinking open interval.
All real components are positive. -/
def infiniteIdeleLogNeighborhood (k : ℕ) : Set N∞ :=
  let a := 1 / (4 * (Units.torsionOrder F : ℝ) * (k + 1))
  {g | (∃ t : Fin (Units.rank F) → ℝ, (∀ i, |t i| < a) ∧
      ∀ w : {w : InfinitePlace F // w ≠ w₀},
        infiniteIdeleLog F g.val w.val = ∑ i, t i * Units.logEmbeddingQuot F (b i) w) ∧
    (∀ (v : InfinitePlace F) (hv : v.IsReal), 0 < extensionEmbeddingOfIsReal hv (g.val.val v)) ∧
    ∀ v : InfinitePlace F, v.IsComplex → |(extensionEmbedding v (g.val.val v)).arg| < a}

section ArchimedeanBoxes

open scoped Classical

/-- The regulator basis coordinates of the logarithm with the distinguished place omitted. -/
private def infiniteRegulatorCoords (g : N∞) : Fin (Units.rank F) → ℝ := by
  classical
  exact ((b.map (Units.logEmbeddingEquiv F)).ofZLatticeBasis ℝ (Units.unitLattice F)).equivFun
    (fun w ↦ infiniteIdeleLog F g.val w.val)

private theorem infiniteRegulatorCoords_eq_iff (g : N∞) (t : Fin (Units.rank F) → ℝ) :
    infiniteRegulatorCoords F b g = t ↔
      ∀ w : {w : InfinitePlace F // w ≠ w₀},
        infiniteIdeleLog F g.val w.val = ∑ i, t i * Units.logEmbeddingQuot F (b i) w := by
  classical
  let B := (b.map (Units.logEmbeddingEquiv F)).ofZLatticeBasis ℝ (Units.unitLattice F)
  have hB (i : Fin (Units.rank F)) : B i = Units.logEmbeddingQuot F (b i) := by
    rw [Module.Basis.ofZLatticeBasis_apply]
    rfl
  change B.equivFun _ = t ↔ _
  rw [← LinearEquiv.eq_symm_apply, B.equivFun_symm_apply]
  simp only [funext_iff, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hB]

private theorem infiniteRegulatorCoords_continuous : Continuous (infiniteRegulatorCoords F b) := by
  classical
  let B := (b.map (Units.logEmbeddingEquiv F)).ofZLatticeBasis ℝ (Units.unitLattice F)
  exact B.equivFun.toLinearMap.continuous_of_finiteDimensional.comp
    (continuous_pi fun w ↦ (continuous_apply w.val).comp
      ((infiniteIdeleLog_continuous F).comp continuous_subtype_val))

private theorem infiniteRegulatorCoords_mul (g h : N∞) :
    infiniteRegulatorCoords F b (g * h) = infiniteRegulatorCoords F b g + infiniteRegulatorCoords F b h := by
  rw [infiniteRegulatorCoords, infiniteRegulatorCoords, infiniteRegulatorCoords,
    Subgroup.coe_mul, infiniteIdeleLog_mul]
  exact map_add _ _ _

private theorem infiniteRegulatorCoords_one : infiniteRegulatorCoords F b (1 : N∞) = 0 := by
  apply (infiniteRegulatorCoords_eq_iff F b _ _).mpr
  intro w
  change (w.val.mult : ℝ) * Real.log ‖(1 : w.val.Completion)‖ = _
  simp

private def infiniteBoxRadius (k : ℕ) : ℝ :=
  1 / (4 * (Units.torsionOrder F : ℝ) * (k + 1))

private theorem infiniteBoxRadius_pos (k : ℕ) : 0 < infiniteBoxRadius F k := by
  have h : (0 : ℝ) < Units.torsionOrder F := by exact_mod_cast Units.torsionOrder_pos F
  unfold infiniteBoxRadius
  positivity

private theorem infiniteBoxRadius_le (k : ℕ) : infiniteBoxRadius F k ≤ 1 / ((k : ℝ) + 1) := by
  have h : (1 : ℝ) ≤ Units.torsionOrder F := by exact_mod_cast Units.torsionOrder_pos F
  apply one_div_le_one_div_of_le (by positivity)
  exact le_mul_of_one_le_left (by positivity) (by linarith)

private theorem infiniteBoxRadius_two_lt_pi (k : ℕ) : 2 * infiniteBoxRadius F k < Real.pi := by
  have ht : (1 : ℝ) ≤ Units.torsionOrder F := by exact_mod_cast Units.torsionOrder_pos F
  have hk : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hden : 4 ≤ 4 * (Units.torsionOrder F : ℝ) * (k + 1) :=
    have hleft : (4 : ℝ) ≤ 4 * (Units.torsionOrder F : ℝ) := by linarith
    hleft.trans (le_mul_of_one_le_right (by positivity) hk)
  have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4) hden
  change infiniteBoxRadius F k ≤ 1 / 4 at h
  linarith [Real.pi_gt_three]

/-- The box is given by strict bounds on the unique regulator coefficients and all phases. -/
private theorem mem_infiniteIdeleLogNeighborhood (g : N∞) (k : ℕ) :
    g ∈ infiniteIdeleLogNeighborhood F b k ↔
      (∀ i, |infiniteRegulatorCoords F b g i| < infiniteBoxRadius F k) ∧
      (∀ (v : InfinitePlace F) (hv : v.IsReal), 0 < extensionEmbeddingOfIsReal hv (g.val.val v)) ∧
      ∀ v : InfinitePlace F, v.IsComplex → |(extensionEmbedding v (g.val.val v)).arg| < infiniteBoxRadius F k := by
  change ((_ : Prop) ∧ _ ∧ _) ↔ _
  refine and_congr_left (fun _ ↦ ?_)
  constructor
  · rintro ⟨t, ht, h⟩
    rw [(infiniteRegulatorCoords_eq_iff F b g t).mpr h]
    exact ht
  · intro h
    exact ⟨_, h, (infiniteRegulatorCoords_eq_iff F b g _).mp rfl⟩

/-- The full log is determined by its regulator coordinates on the norm-one group. -/
private theorem infiniteIdeleLog_eq_of_coords_eq {x y : N∞}
    (h : infiniteRegulatorCoords F b x = infiniteRegulatorCoords F b y) :
    infiniteIdeleLog F x.val = infiniteIdeleLog F y.val := by
  classical
  have hxy (w : {w : InfinitePlace F // w ≠ w₀}) :
      infiniteIdeleLog F x.val w.val = infiniteIdeleLog F y.val w.val :=
    ((infiniteRegulatorCoords_eq_iff F b x _).mp h w).trans
      (((infiniteRegulatorCoords_eq_iff F b y _).mp rfl w).symm)
  funext v
  by_cases hv : v = w₀
  · subst v
    have hx := infiniteIdeleLog_sum_zero F x
    have hy := infiniteIdeleLog_sum_zero F y
    rw [Fintype.sum_eq_add_sum_subtype_ne _ w₀, add_eq_zero_iff_eq_neg] at hx hy
    rw [hx, hy]
    congr 1
    exact Finset.sum_congr rfl fun w _ ↦ hxy w
  · exact hxy ⟨v, hv⟩

private theorem norm_eq_of_infiniteIdeleLog_eq {x y : N∞}
    (h : infiniteIdeleLog F x.val = infiniteIdeleLog F y.val) (v : InfinitePlace F) :
    ‖x.val.val v‖ = ‖y.val.val v‖ := by
  have hne (g : N∞) : g.val.val v ≠ 0 :=
    (g.val.isUnit.map (Pi.evalRingHom InfinitePlace.Completion v)).ne_zero
  have hv := congrFun h v
  change (v.mult : ℝ) * Real.log ‖x.val.val v‖ = (v.mult : ℝ) * Real.log ‖y.val.val v‖ at hv
  have he := mul_left_cancel₀ v.mult_coe_ne_zero hv
  simpa only [Real.exp_log (norm_pos_iff.mpr (hne x)), Real.exp_log (norm_pos_iff.mpr (hne y))]
    using congrArg Real.exp he

/-- The open subgroup with positive components at every real place. -/
private def positiveRealInfiniteIdeles : OpenSubgroup N∞ where
  carrier := {g | ∀ (v : InfinitePlace F) (hv : v.IsReal),
    0 < extensionEmbeddingOfIsReal hv (g.val.val v)}
  one_mem' := fun v hv ↦ by
    change 0 < extensionEmbeddingOfIsReal hv 1
    simp
  mul_mem' := by
    intro g h hg hh v hv
    change 0 < extensionEmbeddingOfIsReal hv (g.val.val v * h.val.val v)
    rw [map_mul]
    exact mul_pos (hg v hv) (hh v hv)
  inv_mem' := by
    intro g hg v hv
    let ev := Units.map (Pi.evalRingHom InfinitePlace.Completion v).toMonoidHom
    change 0 < extensionEmbeddingOfIsReal hv (ev g.val⁻¹).val
    rw [map_inv, Units.val_inv_eq_inv_val, map_inv₀]
    exact inv_pos.mpr (hg v hv)
  isOpen' := by
    let R := {v : InfinitePlace F // v.IsReal}
    have hEq : {g : N∞ | ∀ v (hv : InfinitePlace.IsReal v),
        0 < extensionEmbeddingOfIsReal hv (g.val.val v)} =
        ⋂ v : R, (fun g : N∞ ↦ extensionEmbeddingOfIsReal v.property (g.val.val v.val)) ⁻¹' Ioi 0 := by
      ext g
      simp only [mem_ofPred_eq, mem_iInter, mem_preimage, mem_Ioi]
      exact ⟨fun h v ↦ h v.val v.property, fun h v hv ↦ h ⟨v, hv⟩⟩
    rw [hEq]
    exact isOpen_iInter_of_finite fun v ↦ isOpen_Ioi.preimage
      ((isometry_extensionEmbeddingOfIsReal v.property).continuous.comp
        ((continuous_apply v.val).comp (Units.continuous_val.comp continuous_subtype_val)))

local notation "H∞" => positiveRealInfiniteIdeles F
local notation "C∞" => {v : InfinitePlace F // InfinitePlace.IsComplex v}
local notation "Polar" => ((Fin (Units.rank F) → ℝ) × (C∞ → AddCircle (2 * Real.pi)))

/-- Arguments modulo a full turn are continuous and additive under multiplication. -/
private def infiniteIdeleAngle (v : C∞) (g : N∞) : Real.Angle :=
  ↑((extensionEmbedding v.val (g.val.val v.val)).arg)

private theorem infiniteIdeleAngle_continuous (v : C∞) : Continuous (infiniteIdeleAngle F v) := by
  let z (g : N∞) := extensionEmbedding v.val (g.val.val v.val)
  have hz : Continuous z := (isometry_extensionEmbedding v.val).continuous.comp
    ((continuous_apply v.val).comp (Units.continuous_val.comp continuous_subtype_val))
  refine continuous_iff_continuousAt.mpr fun g ↦ ?_
  have hne : z g ≠ 0 := ((g.val.isUnit.map (Pi.evalRingHom _ v.val)).map
    (extensionEmbedding v.val)).ne_zero
  exact (Complex.continuousAt_arg_coe_angle hne).comp hz.continuousAt

private theorem infiniteIdeleAngle_mul (v : C∞) (g h : N∞) :
    infiniteIdeleAngle F v (g * h) = infiniteIdeleAngle F v g + infiniteIdeleAngle F v h := by
  have hne (g : N∞) : extensionEmbedding v.val (g.val.val v.val) ≠ 0 :=
    ((g.val.isUnit.map (Pi.evalRingHom _ v.val)).map (extensionEmbedding v.val)).ne_zero
  change ((extensionEmbedding v.val (g.val.val v.val * h.val.val v.val)).arg : Real.Angle) = _
  rw [map_mul, Complex.arg_mul_coe_angle (hne g) (hne h)]
  rfl

private theorem norm_angle_coe_of_abs_le_pi {a : ℝ} (ha : |a| ≤ Real.pi) :
    ‖(a : Real.Angle)‖ = |a| := by
  apply (AddCircle.norm_coe_eq_abs_iff _ Real.two_pi_pos.ne').mpr
  rw [abs_of_pos Real.two_pi_pos, mul_div_cancel_left₀ _ two_ne_zero]
  exact ha

private theorem norm_infiniteIdeleAngle (v : C∞) (g : N∞) :
    ‖infiniteIdeleAngle F v g‖ = |(extensionEmbedding v.val (g.val.val v.val)).arg| :=
  norm_angle_coe_of_abs_le_pi (abs_le.mpr ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩)

/-- The positive real components are determined by the log. The other components also need a phase. -/
private theorem positiveRealInfiniteIdeles_polar_injective :
    Injective (fun g : H∞ ↦ (infiniteRegulatorCoords F b g.val, fun v : C∞ ↦ infiniteIdeleAngle F v g.val)) := by
  intro x y h
  have hlog := infiniteIdeleLog_eq_of_coords_eq F b (congrArg Prod.fst h)
  have hphase := congrArg Prod.snd h
  apply Subtype.ext
  apply Subtype.ext
  apply Units.ext
  funext v
  have hn := norm_eq_of_infiniteIdeleLog_eq F hlog v
  by_cases hv : v.IsReal
  · apply (isometry_extensionEmbeddingOfIsReal hv).injective
    have hx : 0 < extensionEmbeddingOfIsReal hv (x.val.val.val v) := x.property v hv
    have hy : 0 < extensionEmbeddingOfIsReal hv (y.val.val.val v) := y.property v hv
    rw [← Real.norm_of_nonneg hx.le, ← Real.norm_of_nonneg hy.le,
      (isometry_extensionEmbeddingOfIsReal hv).norm_map_of_map_zero (map_zero _),
      (isometry_extensionEmbeddingOfIsReal hv).norm_map_of_map_zero (map_zero _), hn]
  · apply (isometry_extensionEmbedding v).injective
    refine Complex.ext_norm_arg (by simpa only [
      (isometry_extensionEmbedding v).norm_map_of_map_zero (map_zero _)] using hn) ?_
    have he := congrArg Real.Angle.toReal
      (congrFun hphase ⟨v, InfinitePlace.not_isReal_iff_isComplex.mp hv⟩)
    simpa only [infiniteIdeleAngle, Complex.arg_coe_angle_toReal_eq_arg] using he

/-- Positive radii and complex phases assemble into a positive-sign norm-one idele. -/
private theorem positiveRealInfiniteIdeles_polar_surjective :
    Surjective (fun g : H∞ ↦ (infiniteRegulatorCoords F b g.val, fun v : C∞ ↦ infiniteIdeleAngle F v g.val)) := by
  classical
  rintro ⟨t, θ⟩
  let B := (b.map (Units.logEmbeddingEquiv F)).ofZLatticeBasis ℝ (Units.unitLattice F)
  let u := restoreInfiniteLog F (B.equivFun.symm t)
  let r (v : InfinitePlace F) := Real.exp (u v / v.mult)
  have hr (v : InfinitePlace F) : 0 < r v := Real.exp_pos _
  have h (v : InfinitePlace F) : ∃ z : v.Completion, ‖z‖ = r v ∧
      (∀ hv : v.IsReal, 0 < extensionEmbeddingOfIsReal hv z) ∧
      ∀ hv : v.IsComplex, ((extensionEmbedding v z).arg : Real.Angle) = θ ⟨v, hv⟩ := by
    by_cases hv : v.IsReal
    · obtain ⟨z, hz⟩ := surjective_extensionEmbeddingOfIsReal hv (r v)
      refine ⟨z, ?_, fun _ ↦ hz ▸ hr v, fun hc ↦ ?_⟩
      · rw [← (isometry_extensionEmbeddingOfIsReal hv).norm_map_of_map_zero (map_zero _) z,
          hz, Real.norm_of_nonneg (hr v).le]
      · exact ((InfinitePlace.not_isComplex_iff_isReal.mpr hv) hc).elim
    · let hc := InfinitePlace.not_isReal_iff_isComplex.mp hv
      let c := (show Real.Angle from θ ⟨v, hc⟩).toCircle
      obtain ⟨z, hz⟩ := surjective_extensionEmbedding_of_isComplex hc ((r v : ℂ) * c.val)
      refine ⟨z, ?_, fun hreal ↦ (hv hreal).elim, fun hcomplex ↦ ?_⟩
      · rw [← (isometry_extensionEmbedding v).norm_map_of_map_zero (map_zero _) z,
          hz, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg (hr v).le]
      · rw [hz, Complex.arg_real_mul _ (hr v)]
        exact Real.Angle.arg_toCircle _
  choose z hz using h
  let g : 𝕀∞ := MulEquiv.piUnits.symm fun v ↦
    Units.mk0 (z v) (norm_ne_zero_iff.mp ((hz v).1.trans_ne (hr v).ne'))
  have hlog : infiniteIdeleLog F g = u := by
    funext v
    change (v.mult : ℝ) * Real.log ‖z v‖ = u v
    rw [(hz v).1, show r v = Real.exp (u v / v.mult) from rfl, Real.log_exp,
      mul_div_cancel₀ _ v.mult_coe_ne_zero]
  have hnorm : infiniteIdeleNorm F g = 1 := by
    apply Units.ext
    apply NNReal.coe_injective
    rw [infiniteIdeleNorm_eq_exp_sum_log F, hlog, restoreInfiniteLog_sum, Real.exp_zero]
    rfl
  let x : N∞ := ⟨g, hnorm⟩
  refine ⟨⟨x, fun v hv ↦ (hz v).2.1 hv⟩, Prod.ext ?_ ?_⟩
  · change B.equivFun (fun w ↦ infiniteIdeleLog F g w.val) = t
    rw [hlog, ← B.equivFun.apply_symm_apply t]
    congr 1
    funext w
    simp only [u, restoreInfiniteLog, dite_eq_right w.property]
  · exact funext fun v ↦ (hz v.val).2.2 v.property

/-- Logarithmic coordinates and circular phase coordinates give an isomorphism of topological groups. -/
private def infiniteIdelePolarEquiv : H∞ ≃ₜ* Multiplicative Polar := by
  classical
  let f : H∞ →* Multiplicative Polar :=
    { toFun := fun x ↦ Multiplicative.ofAdd
        (infiniteRegulatorCoords F b x.val, fun v ↦ infiniteIdeleAngle F v x.val)
      map_one' := by
        change _ = Multiplicative.ofAdd (0, 0)
        congr 1
        refine Prod.ext (infiniteRegulatorCoords_one F b) (funext fun v ↦ ?_)
        change ((extensionEmbedding v.val 1).arg : Real.Angle) = 0
        simp
      map_mul' := fun x y ↦ congrArg Multiplicative.ofAdd
        (Prod.ext (infiniteRegulatorCoords_mul F b x.val y.val)
          (funext fun v ↦ infiniteIdeleAngle_mul F v x.val y.val)) }
  have hf : Continuous f := (continuous_ofAdd.comp
    ((infiniteRegulatorCoords_continuous F b).prodMk
      (continuous_pi (infiniteIdeleAngle_continuous F)))).comp continuous_subtype_val
  have hbij : Bijective f := ⟨positiveRealInfiniteIdeles_polar_injective F b,
    positiveRealInfiniteIdeles_polar_surjective F b⟩
  let B := (b.map (Units.logEmbeddingEquiv F)).ofZLatticeBasis ℝ (Units.unitLattice F)
  let p : Multiplicative Polar → (InfinitePlace F → ℝ) := fun q ↦
    restoreInfiniteLog F (B.equivFun.symm q.toAdd.1)
  have hp : Continuous p := (restoreInfiniteLog_continuous F).comp
    (B.equivFun.symm.toLinearMap.continuous_of_finiteDimensional.comp
      (continuous_fst.comp continuous_toAdd))
  have hpf : IsProperMap (p ∘ f) := by
    have heq : p ∘ f = (infiniteIdeleLog F) ∘ (fun g : N∞ ↦ g.val) ∘ (fun g : H∞ ↦ g.val) := by
      funext x
      change restoreInfiniteLog F (B.equivFun.symm (B.equivFun _)) = _
      rw [B.equivFun.symm_apply_apply, restoreInfiniteLog_of_idele]
      rfl
    rw [heq]
    exact (infiniteIdeleLog_proper F).comp
      (((infiniteIdeleNorm_ker_closed F).isClosedEmbedding_subtypeVal.isProperMap).comp
        H∞.isClosed.isClosedEmbedding_subtypeVal.isProperMap)
  have hhomeo := isHomeomorph_iff_continuous_isClosedMap_bijective.mpr
    ⟨hf, (isProperMap_of_comp_of_t2 hf hp hpf).isClosedMap, hbij⟩
  exact { MulEquiv.ofBijective f hbij, hhomeo.homeomorph f with }

/-- The coordinate parametrization is an open embedding into the full norm-one group. -/
private def infiniteIdelePolarParam : Multiplicative Polar →* N∞ :=
  (H∞ : Subgroup N∞).subtype.comp (infiniteIdelePolarEquiv F b).symm.toMonoidHom

private theorem infiniteIdelePolarParam_openEmbedding :
    IsOpenEmbedding (infiniteIdelePolarParam F b) :=
  (H∞.isOpen.isOpenEmbedding_subtypeVal).comp
    (infiniteIdelePolarEquiv F b).symm.toHomeomorph.isOpenEmbedding

private def infinitePolarBall (r : ℝ) : Set (Multiplicative Polar) := Metric.ball (0 : Polar) r

private theorem infinitePolarBall_mem {p : Multiplicative Polar} {r : ℝ} (hr : 0 < r) :
    p ∈ infinitePolarBall F r ↔
      (∀ i, |p.toAdd.1 i| < r) ∧ (∀ v, ‖p.toAdd.2 v‖ < r) := by
  change p.toAdd ∈ Metric.ball (0 : Polar) r ↔ _
  rw [← ball_prod_same, ball_pi _ hr, ball_pi _ hr]
  simp only [Set.mem_prod, Set.mem_pi, Set.mem_univ, true_implies, Metric.mem_ball,
    Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, dist_zero_right, Real.norm_eq_abs]

/-- The open balls in the polar coordinates map to the shrinking idele boxes. -/
private theorem infiniteIdeleLogNeighborhood_eq_image (k : ℕ) :
    infiniteIdeleLogNeighborhood F b k =
      infiniteIdelePolarParam F b '' infinitePolarBall F (infiniteBoxRadius F k) := by
  let e := infiniteIdelePolarEquiv F b
  have hcoord (x : H∞) : (e x).toAdd =
      (infiniteRegulatorCoords F b x.val, fun v ↦ infiniteIdeleAngle F v x.val) := by
    rfl
  ext g
  rw [mem_infiniteIdeleLogNeighborhood F b]
  constructor
  · rintro ⟨ht, hr, hθ⟩
    let x : H∞ := ⟨g, hr⟩
    refine ⟨e x, ?_, congrArg Subtype.val (e.symm_apply_apply x)⟩
    rw [infinitePolarBall_mem F (infiniteBoxRadius_pos F k), hcoord]
    exact ⟨ht, fun v ↦ (norm_infiniteIdeleAngle F v g).trans_lt (hθ v.val v.property)⟩
  · rintro ⟨y, hy, rfl⟩
    let x := e.symm y
    have he : (e x).toAdd = y.toAdd := congrArg Multiplicative.toAdd (e.apply_symm_apply y)
    have h := (infinitePolarBall_mem F (infiniteBoxRadius_pos F k)).mp hy
    rw [← he, hcoord] at h
    obtain ⟨ht, hθ⟩ := h
    exact ⟨ht, x.property, fun v hv ↦
      (norm_infiniteIdeleAngle F ⟨v, hv⟩ x.val).symm.trans_lt (hθ ⟨v, hv⟩)⟩

/-- Paper: Lemma A.5.2.13(2), p. 694. The identity is the only archimedean
norm-one idele in every box. -/
theorem mem_all_infiniteIdeleLogNeighborhood_iff (g : N∞) :
    (∀ k, g ∈ infiniteIdeleLogNeighborhood F b k) ↔ g = 1 := by
  let P := infiniteIdelePolarParam F b
  have hP := (infiniteIdelePolarParam_openEmbedding F b).injective
  constructor
  · intro hg
    have hbox (k : ℕ) : g ∈ P '' infinitePolarBall F (infiniteBoxRadius F k) :=
      (infiniteIdeleLogNeighborhood_eq_image F b k) ▸ hg k
    obtain ⟨p, -, rfl⟩ := hbox 0
    have hp (k : ℕ) : p ∈ infinitePolarBall F (infiniteBoxRadius F k) :=
      (hP.mem_set_image).mp (hbox k)
    have hp0 : p.toAdd = 0 := by
      by_contra hn
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (dist_pos.mpr hn)
      have hh : dist p.toAdd (0 : Polar) < infiniteBoxRadius F k := hp k
      exact hh.not_ge ((infiniteBoxRadius_le F k).trans hk.le)
    have he : p = 1 := hp0
    rw [he, map_one]
  · rintro rfl k
    rw [infiniteIdeleLogNeighborhood_eq_image]
    exact ⟨1, Metric.mem_ball_self (infiniteBoxRadius_pos F k), map_one _⟩

private theorem infinitePolarBall_inv (r : ℝ) :
    (infinitePolarBall F r)⁻¹ = infinitePolarBall F r := by
  ext p
  change dist (-p.toAdd) 0 < r ↔ dist p.toAdd 0 < r
  simp only [dist_zero_right, norm_neg]

/-- Paper: Lemma A.5.2.13(2), p. 694. Inversion preserves each archimedean box. -/
theorem inv_infiniteIdeleLogNeighborhood (k : ℕ) :
    (infiniteIdeleLogNeighborhood F b k)⁻¹ = infiniteIdeleLogNeighborhood F b k := by
  rw [infiniteIdeleLogNeighborhood_eq_image, ← Set.image_inv (f := infiniteIdelePolarParam F b),
    infinitePolarBall_inv]

section

/-- Paper: Proof of Lemma A.5.2.13(2), p. 694. Each archimedean box is open. -/
theorem infiniteIdeleLogNeighborhood_isOpen (k : ℕ) :
    IsOpen (infiniteIdeleLogNeighborhood F b k) := by
  rw [infiniteIdeleLogNeighborhood_eq_image]
  exact (infiniteIdelePolarParam_openEmbedding F b).isOpenMap _ Metric.isOpen_ball

/-- A polar ball of doubled radius is the product of two balls of the original radius. -/
private theorem infinitePolarBall_mul_self {r : ℝ} (hr : 0 < r) :
    infinitePolarBall F r * infinitePolarBall F r = infinitePolarBall F (2 * r) := by
  ext p
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    obtain ⟨hx₁, hx₂⟩ := (infinitePolarBall_mem F hr).mp hx
    obtain ⟨hy₁, hy₂⟩ := (infinitePolarBall_mem F hr).mp hy
    refine (infinitePolarBall_mem F (mul_pos two_pos hr)).mpr ⟨fun i ↦ ?_, fun v ↦ ?_⟩
    · change |x.toAdd.1 i + y.toAdd.1 i| < 2 * r
      rw [two_mul r]
      exact (abs_add_le _ _).trans_lt (add_lt_add (hx₁ i) (hy₁ i))
    · change ‖x.toAdd.2 v + y.toAdd.2 v‖ < 2 * r
      rw [two_mul r]
      exact (norm_add_le _ _).trans_lt (add_lt_add (hx₂ v) (hy₂ v))
  · intro hp
    obtain ⟨ht, hθ⟩ := (infinitePolarBall_mem F (mul_pos two_pos hr)).mp hp
    let half (θ : Real.Angle) : Real.Angle := ↑(θ.toReal / 2)
    have half_add (θ : Real.Angle) : half θ + half θ = θ := by
      rw [show half θ = ((θ.toReal / 2 : ℝ) : Real.Angle) from rfl, ← Real.Angle.coe_add,
        add_halves, Real.Angle.coe_toReal]
    have half_norm (θ : Real.Angle) : ‖half θ‖ = ‖θ‖ / 2 := by
      have hθ := Real.Angle.abs_toReal_le_pi θ
      have h : |θ.toReal / 2| ≤ Real.pi := by
        rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
        linarith [abs_nonneg θ.toReal]
      change ‖((θ.toReal / 2 : ℝ) : Real.Angle)‖ = _
      have hnorm : ‖θ‖ = |θ.toReal| := by
        simpa only [Real.Angle.coe_toReal] using norm_angle_coe_of_abs_le_pi hθ
      rw [norm_angle_coe_of_abs_le_pi h, hnorm, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    let q : Multiplicative Polar := Multiplicative.ofAdd
      (fun i ↦ p.toAdd.1 i / 2, fun v ↦ half (p.toAdd.2 v))
    have hq : q ∈ infinitePolarBall F r := by
      refine (infinitePolarBall_mem F hr).mpr ⟨fun i ↦ ?_, fun v ↦ ?_⟩
      · change |p.toAdd.1 i / 2| < r
        rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2), div_lt_iff₀ two_pos, mul_comm r]
        exact ht i
      · change ‖half (p.toAdd.2 v)‖ < r
        exact (half_norm (show Real.Angle from p.toAdd.2 v)).trans_lt
          ((div_lt_iff₀ (two_pos : 0 < (2 : ℝ))).mpr (by
            rw [mul_comm r]
            exact hθ v))
    refine ⟨q, hq, q, hq, ?_⟩
    change q.toAdd + q.toAdd = p.toAdd
    exact Prod.ext (funext fun i ↦ add_halves (p.toAdd.1 i)) (funext fun v ↦ half_add (p.toAdd.2 v))

private theorem infiniteBoxRadius_companion (k : ℕ) :
    2 * infiniteBoxRadius F (2 * k + 1) = infiniteBoxRadius F k := by
  have h : (0 : ℝ) < Units.torsionOrder F := by exact_mod_cast Units.torsionOrder_pos F
  simp only [infiniteBoxRadius, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
  field_simp
  ring

private theorem infiniteIdelePolarParam_difference {r : ℝ} (hr : 0 < r) :
    let P := infiniteIdelePolarParam F b
    (P '' infinitePolarBall F r) * (P '' infinitePolarBall F r)⁻¹ =
      P '' infinitePolarBall F (2 * r) := by
  dsimp only
  rw [← Set.image_inv (f := infiniteIdelePolarParam F b), ← Set.image_mul (m := infiniteIdelePolarParam F b),
    infinitePolarBall_inv, infinitePolarBall_mul_self F hr]

/-- Paper: Proof of Lemma A.5.2.13(2), p. 694. The companion has half the width
in each of the log and angle coordinates. Its difference set is exactly the original box. -/
theorem infiniteIdeleLogNeighborhood_companion_difference (k : ℕ) :
    let U := infiniteIdeleLogNeighborhood F b
    U (2 * k + 1) * (U (2 * k + 1))⁻¹ = U k := by
  dsimp only
  rw [infiniteIdeleLogNeighborhood_eq_image F b (2 * k + 1), infiniteIdelePolarParam_difference F b
    (infiniteBoxRadius_pos F _), infiniteBoxRadius_companion, ← infiniteIdeleLogNeighborhood_eq_image]

section

open MeasureTheory.Measure
open scoped Classical

private local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-- The chosen Haar normalization on the angle group is arc length. -/
private theorem volume_angle_ball (r : ℝ) (hrπ : r ≤ Real.pi)
    :
    (volume : Measure (AddCircle (2 * Real.pi))) (Metric.ball 0 r) = ENNReal.ofReal (2 * r) := by
  rw [AddCircle.add_projection_respects_measure (2 * Real.pi) (-Real.pi)
    Metric.isOpen_ball.measurableSet]
  have heq : (fun t : ℝ ↦ (t : AddCircle (2 * Real.pi))) ⁻¹' Metric.ball 0 r ∩
      Ioc (-Real.pi) (-Real.pi + 2 * Real.pi) = Ioo (-r) r := by
    rw [show -Real.pi + 2 * Real.pi = Real.pi by ring]
    ext t
    have hn (ht : t ∈ Ioc (-Real.pi) Real.pi) : ‖(t : Real.Angle)‖ = |t| :=
      norm_angle_coe_of_abs_le_pi (abs_le.mpr ⟨ht.1.le, ht.2⟩)
    constructor
    · rintro ⟨ht, h⟩
      change dist (t : Real.Angle) 0 < r at ht
      rwa [dist_zero_right, hn h, abs_lt] at ht
    · intro ht
      have h : t ∈ Ioc (-Real.pi) Real.pi :=
        ⟨(neg_le_neg hrπ).trans_lt ht.1, ht.2.le.trans hrπ⟩
      refine ⟨?_, h⟩
      change dist (t : Real.Angle) 0 < r
      rwa [dist_zero_right, hn h, abs_lt]
  rw [heq, Real.volume_Ioo, sub_neg_eq_add, two_mul]

/-- The product of Lebesgue measure and angular measure has the usual box volume. -/
private theorem volume_infinitePolarBall (r : ℝ) (hr : 0 < r) (hrπ : r ≤ Real.pi)
    :
    (volume : Measure Polar) (infinitePolarBall F r) =
      ENNReal.ofReal (2 * r) ^ (Units.rank F + InfinitePlace.nrComplexPlaces F) := by
  change (volume : Measure Polar) (Metric.ball (0 : Polar) r) = _
  rw [← ball_prod_same, Measure.volume_eq_prod, Measure.prod_prod,
    ball_pi _ hr, ball_pi _ hr, volume_pi_pi, volume_pi_pi]
  simp only [Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, Real.ball_eq_Ioo, zero_sub, zero_add, Real.volume_Ioo,
    sub_neg_eq_add, volume_angle_ball r hrπ, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    pow_add, two_mul]

/-- All sufficiently narrow polar boxes use the same Haar normalization constant. -/
private theorem measure_infinitePolarBall_image
    [MeasurableSpace N∞] [BorelSpace N∞] (μ : Measure N∞) [μ.IsHaarMeasure] :
    ∃ c : ℝ≥0, 0 < c ∧ ∀ r : ℝ, 0 < r → r ≤ Real.pi →
      μ (infiniteIdelePolarParam F b '' infinitePolarBall F r) =
        (c : ℝ≥0∞) * ENNReal.ofReal (2 * r) ^ (Units.rank F + InfinitePlace.nrComplexPlaces F) := by
  let P := infiniteIdelePolarParam F b
  let μ' := μ.comap P
  have hp := infiniteIdelePolarParam_openEmbedding F b
  let : μ'.IsHaarMeasure := Measure.IsHaarMeasure.comap (mH := ContinuousMul.measurableMul) μ hp
  let ν : Measure (Multiplicative Polar) := volume (α := Polar)
  have hν : (volume : Measure Polar).IsAddHaarMeasure := by
    let : IsAddHaarMeasure (volume : Measure (Fin (Units.rank F) → ℝ)) := inferInstance
    let : IsAddHaarMeasure (volume : Measure (C∞ → AddCircle (2 * Real.pi))) := inferInstance
    let : SFinite (volume : Measure (C∞ → AddCircle (2 * Real.pi))) := inferInstance
    let : MeasurableAdd (C∞ → AddCircle (2 * Real.pi)) := inferInstance
    rw [Measure.volume_eq_prod]
    infer_instance
  let : ν.IsHaarMeasure :=
    { map_mul_left_eq_self := fun a ↦ hν.map_add_left_eq_self a.toAdd
      lt_top_of_isCompact := hν.lt_top_of_isCompact
      open_pos := hν.open_pos }
  refine ⟨haarScalarFactor μ' ν, haarScalarFactor_pos_of_isHaarMeasure μ' ν, fun r hr hπ ↦ ?_⟩
  rw [← hp.measurableEmbedding.comap_apply μ, measure_isHaarMeasure_eq_smul_of_isOpen μ' ν
    (show IsOpen (infinitePolarBall F r) from Metric.isOpen_ball)]
  change (haarScalarFactor μ' ν : ℝ≥0∞) * (volume : Measure Polar) (infinitePolarBall F r) = _
  rw [volume_infinitePolarBall F r hr hπ]

/-- Doubling the polar radius doubles each factor of its volume. -/
private theorem measure_infinitePolarBall_image_double
    [MeasurableSpace N∞] [BorelSpace N∞] (μ : Measure N∞) [μ.IsHaarMeasure]
    {r : ℝ} (hr : 0 < r) (hπ : 2 * r ≤ Real.pi) :
    let P := infiniteIdelePolarParam F b
    μ (P '' infinitePolarBall F (2 * r)) =
      (2 : ℝ≥0∞) ^ (Units.rank F + InfinitePlace.nrComplexPlaces F) * μ (P '' infinitePolarBall F r) := by
  dsimp only
  obtain ⟨c, -, h⟩ := measure_infinitePolarBall_image F b μ
  let d := Units.rank F + InfinitePlace.nrComplexPlaces F
  have hrπ : r ≤ Real.pi := by linarith
  rw [h _ (mul_pos two_pos hr) hπ, h _ hr hrπ]
  have hvol : (ENNReal.ofReal (2 * (2 * r))) ^ d = (2 : ℝ≥0∞) ^ d * (ENNReal.ofReal (2 * r)) ^ d := by
    calc
      _ = (ENNReal.ofReal 2 * ENNReal.ofReal (2 * r)) ^ d :=
        congrArg (· ^ d) (ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2))
      _ = _ := by rw [ENNReal.ofReal_ofNat, mul_pow]
  rw [hvol, mul_left_comm]

end

/-- Paper: Proof of Lemma A.5.2.13(2), p. 694. The ratio of the Haar masses of
the archimedean box and its specified companion is two per continuous coordinate. -/
theorem infiniteIdeleLogNeighborhood_companion_measure
    [MeasurableSpace N∞] [BorelSpace N∞] (μ : Measure N∞) [μ.IsHaarMeasure] (k : ℕ) :
    let U := infiniteIdeleLogNeighborhood F b
    μ (U k) = (2 : ℝ≥0∞) ^ (Units.rank F + InfinitePlace.nrComplexPlaces F) * μ (U (2 * k + 1)) := by
  dsimp only
  have ha := infiniteBoxRadius_pos F (2 * k + 1)
  have hπ : 2 * infiniteBoxRadius F (2 * k + 1) ≤ Real.pi := by
    rw [infiniteBoxRadius_companion]
    linarith [infiniteBoxRadius_two_lt_pi F k, infiniteBoxRadius_pos F k]
  rw [infiniteIdeleLogNeighborhood_eq_image F b k,
    infiniteIdeleLogNeighborhood_eq_image F b (2 * k + 1), ← infiniteBoxRadius_companion F k]
  exact measure_infinitePolarBall_image_double F b μ ha hπ

/-- Paper: Lemma A.5.2.13(2), p. 694. The archimedean boxes form a D′-sequence
for Haar measure on the norm-one group. -/
theorem isDPrimeSequence_infiniteIdeleLogNeighborhood
    [MeasurableSpace N∞] [BorelSpace N∞] (μ : Measure N∞) [μ.IsHaarMeasure] :
    IsDPrimeSequence μ (infiniteIdeleLogNeighborhood F b) := by
  let P := infiniteIdelePolarParam F b
  let U := infiniteIdeleLogNeighborhood F b
  let a := infiniteBoxRadius F
  let d := Units.rank F + InfinitePlace.nrComplexPlaces F
  have hB (k : ℕ) : U k = P '' infinitePolarBall F (a k) :=
    infiniteIdeleLogNeighborhood_eq_image F b k
  have hD (k : ℕ) : U k * (U k)⁻¹ = P '' infinitePolarBall F (2 * a k) := by
    rw [hB, infiniteIdelePolarParam_difference F b (infiniteBoxRadius_pos F k)]
  have hp := infiniteIdelePolarParam_openEmbedding F b
  obtain ⟨c, -, hμ⟩ := measure_infinitePolarBall_image F b μ
  have hπ (k : ℕ) : a k ≤ Real.pi := by
    linarith [infiniteBoxRadius_two_lt_pi F k, infiniteBoxRadius_pos F k]
  have hOne (k : ℕ) : (1 : N∞) ∈ U k :=
    (mem_all_infiniteIdeleLogNeighborhood_iff F b 1).mpr rfl k
  have hpos (k : ℕ) : 0 < μ (U k) :=
    (infiniteIdeleLogNeighborhood_isOpen F b k).measure_pos μ ⟨1, hOne k⟩
  have hfin (k : ℕ) : μ (U k) < ∞ := by
    rw [hB, hμ _ (infiniteBoxRadius_pos F k) (hπ k)]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)
  refine ⟨⟨fun k ↦ ⟨hOne k, (infiniteIdeleLogNeighborhood_isOpen F b k).measurableSet.nullMeasurableSet,
    hpos k, hfin k⟩, ?_, (2 : ℝ) ^ d + 1, by positivity, fun k ↦ ?_⟩, ?_⟩
  · intro i j hij
    change U j ⊆ U i
    rw [hB j, hB i]
    apply Set.image_mono
    apply Metric.ball_subset_ball
    have ht : (0 : ℝ) < Units.torsionOrder F := by exact_mod_cast Units.torsionOrder_pos F
    apply one_div_le_one_div_of_le
    · positivity
    · change 4 * (Units.torsionOrder F : ℝ) * ((i : ℝ) + 1) ≤
        4 * (Units.torsionOrder F : ℝ) * ((j : ℝ) + 1)
      gcongr
  · have hopen : IsOpen (U k * (U k)⁻¹) := (infiniteIdeleLogNeighborhood_isOpen F b k).mul_right
    have hdiff : μ (U k * (U k)⁻¹) = (2 : ℝ≥0∞) ^ d * μ (U k) := by
      rw [hD, hB]
      exact measure_infinitePolarBall_image_double F b μ (infiniteBoxRadius_pos F k)
        (infiniteBoxRadius_two_lt_pi F k).le
    have hmem : (1 : N∞) ∈ U k * (U k)⁻¹ :=
      ⟨1, hOne k, 1, by simpa only [Set.mem_inv, inv_one] using hOne k, mul_one 1⟩
    refine ⟨hopen.measurableSet.nullMeasurableSet, hopen.measure_pos μ ⟨1, hmem⟩, ?_⟩
    · rw [hdiff, ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat,
        ENNReal.ofReal_one]
      exact ENNReal.mul_lt_mul_left (hpos k).ne' (hfin k).ne
        (ENNReal.lt_add_right (ENNReal.pow_lt_top (by simp)).ne one_ne_zero)
  · intro W hW
    have hpre : P ⁻¹' W ∈ 𝓝 (1 : Multiplicative Polar) := by
      apply hp.continuous.continuousAt.preimage_mem_nhds
      simpa only [map_one] using hW
    change P ⁻¹' W ∈ 𝓝 (0 : Polar) at hpre
    obtain ⟨ε, hε, hWε⟩ := Metric.mem_nhds_iff.mp hpre
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    refine ⟨k, ?_⟩
    change U k ⊆ W
    rw [hB]
    exact Set.image_subset_iff.mpr ((Metric.ball_subset_ball
      ((infiniteBoxRadius_le F k).trans hk.le)).trans hWε)

/-- Paper: Lemma A.5.2.13(2), p. 694. The box at index 2k+1 is the D″ companion
of the box at k. The equality for the constant in (A.5.2.2) is
`infiniteIdeleLogNeighborhood_companion_measure`. -/
theorem isDDoublePrimeSequence_infiniteIdeleLogNeighborhood
    [MeasurableSpace N∞] [BorelSpace N∞] (μ : Measure N∞) [μ.IsHaarMeasure] :
    let U := infiniteIdeleLogNeighborhood F b
    IsDDoublePrimeSequence μ U (fun k ↦ U (2 * k + 1)) := by
  refine ⟨isDPrimeSequence_infiniteIdeleLogNeighborhood F b μ,
    (2 : ℝ) ^ (Units.rank F + InfinitePlace.nrComplexPlaces F), by positivity, fun k ↦ ?_⟩
  refine ⟨(infiniteIdeleLogNeighborhood_isOpen F b (2 * k + 1)).measurableSet.nullMeasurableSet,
    (infiniteIdeleLogNeighborhood_companion_difference F b k).subset, ?_⟩
  rw [ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
  exact (infiniteIdeleLogNeighborhood_companion_measure F b μ k).le

end

end ArchimedeanBoxes

local notation "finiteAtS" => Units.map (RingHom.toMonoidHom (RingHom.snd _ _))
local notation "finiteGlobal" => Units.map (RingHom.toMonoidHom (RingHom.snd (InfiniteAdeleRing F)
  (FiniteAdeleRing (𝓞 F) F)))

/-- Paper: (A.5.2.21), p. 695. Pair the archimedean box with a finite-place set
in the norm-one S-ideles.
Deviation: The finite factor may be any set of S-local field units.
`standardSLocalNormOne` uses the image of the prescribed subgroup of integral units. -/
def sLocalIdeleLogNeighborhood
    (B : ℕ → Set (((v : {v : HeightOneSpectrum (𝓞 F) // v ∈ S}) → v.val.adicCompletion F)ˣ))
    (k : ℕ) : Set Nₛ :=
  {g | atInfinity g.val ∈ (N∞).subtype '' infiniteIdeleLogNeighborhood F b k ∧
    finiteAtS g.val ∈ B k}

/-- Paper: (A.5.2.21), p. 695. The identity belongs to the product neighborhood
exactly when the selected finite set contains its identity. -/
theorem one_mem_sLocalIdeleLogNeighborhood_iff
    (B : ℕ → Set (((v : {v : HeightOneSpectrum (𝓞 F) // v ∈ S}) → v.val.adicCompletion F)ˣ)) (k : ℕ) :
    1 ∈ sLocalIdeleLogNeighborhood F b S B k ↔ 1 ∈ B k := by
  have h : (1 : N∞) ∈ infiniteIdeleLogNeighborhood F b k := by
    exact (mem_all_infiniteIdeleLogNeighborhood_iff F b 1).2 rfl k
  exact and_iff_right ⟨1, h, by simp⟩

/-- Paper: Lemma A.5.2.14(1), p. 695. With a symmetric finite factor,
the product neighborhood in the norm-one S-ideles is symmetric. -/
theorem inv_sLocalIdeleLogNeighborhood
    (B : ℕ → Set (((v : {v : HeightOneSpectrum (𝓞 F) // v ∈ S}) → v.val.adicCompletion F)ˣ))
    (k : ℕ) (hB : (B k)⁻¹ = B k) :
    (sLocalIdeleLogNeighborhood F b S B k)⁻¹ =
      sLocalIdeleLogNeighborhood F b S B k := by
  have key (g : Nₛ) (hg : g ∈ sLocalIdeleLogNeighborhood F b S B k) :
      g⁻¹ ∈ sLocalIdeleLogNeighborhood F b S B k := by
    obtain ⟨⟨h, hh, hgh⟩, hfin⟩ := hg
    refine ⟨⟨h⁻¹, ?_, ?_⟩, ?_⟩
    · exact (Set.ext_iff.mp (inv_infiniteIdeleLogNeighborhood F b k) h⁻¹).mp
        (Set.inv_mem_inv.mpr hh)
    · rw [map_inv, hgh, InvMemClass.coe_inv, map_inv]
    · rw [InvMemClass.coe_inv, map_inv, ← hB]
      exact Set.inv_mem_inv.mpr hfin
  ext g
  exact ⟨fun h ↦ by simpa using key _ h, fun h ↦ key _ h⟩

/-- Paper: (A.5.2.23), p. 696. Pair the archimedean box with a finite-place set
in the global norm-one ideles.
Deviation: The finite factor may be any set of finite ideles.
`standardIdeleNormOne` uses the image of the prescribed subgroup of integral units. -/
def ideleLogNeighborhood (B : ℕ → Set (FiniteAdeleRing (𝓞 F) F)ˣ) (k : ℕ) : Set N₁ :=
  {g | atInfinity g.val ∈ (N∞).subtype '' infiniteIdeleLogNeighborhood F b k ∧
    finiteGlobal g.val ∈ B k}

/-- Paper: (A.5.2.23), p. 696. The identity belongs to the global product neighborhood
exactly when the chosen finite unit set contains its identity. -/
theorem one_mem_ideleLogNeighborhood_iff
    (B : ℕ → Set (FiniteAdeleRing (𝓞 F) F)ˣ) (k : ℕ) :
    1 ∈ ideleLogNeighborhood F b B k ↔ 1 ∈ B k := by
  have h : (1 : N∞) ∈ infiniteIdeleLogNeighborhood F b k := by
    exact (mem_all_infiniteIdeleLogNeighborhood_iff F b 1).2 rfl k
  exact and_iff_right ⟨1, h, by simp⟩

/-- Paper: Lemma A.5.2.16(1), p. 696. With a symmetric finite factor,
the product neighborhood in the global norm-one ideles is symmetric. -/
theorem inv_ideleLogNeighborhood (B : ℕ → Set (FiniteAdeleRing (𝓞 F) F)ˣ)
    (k : ℕ) (hB : (B k)⁻¹ = B k) :
    (ideleLogNeighborhood F b B k)⁻¹ = ideleLogNeighborhood F b B k := by
  have key (g : N₁) (hg : g ∈ ideleLogNeighborhood F b B k) :
      g⁻¹ ∈ ideleLogNeighborhood F b B k := by
    obtain ⟨⟨h, hh, hgh⟩, hfin⟩ := hg
    refine ⟨⟨h⁻¹, ?_, ?_⟩, ?_⟩
    · exact (Set.ext_iff.mp (inv_infiniteIdeleLogNeighborhood F b k) h⁻¹).mp
        (Set.inv_mem_inv.mpr hh)
    · rw [map_inv, hgh, InvMemClass.coe_inv, map_inv]
    · rw [InvMemClass.coe_inv, map_inv, ← hB]
      exact Set.inv_mem_inv.mpr hfin
  ext g
  exact ⟨fun h ↦ by simpa using key _ h, fun h ↦ key _ h⟩

end Ideles

/-- Paper: (A.5.2.22), p. 696, and (A.5.2.24), p. 697. Multiply the section image of
the reciprocal exponential interval by the corresponding norm-one set. -/
def normSectionNeighborhood {G : Type*} [Group G] (τ : ℝ≥0ˣ →* G)
    (U : ℕ → Set G) (k : ℕ) : Set G :=
  (τ '' {t : ℝ≥0ˣ | (t.val : ℝ) ∈ Ioo (Real.exp (-(1 / ((k : ℝ) + 1)))) (Real.exp (1 / ((k : ℝ) + 1)))}) * U k

/-- Paper: (A.5.2.22), p. 696, and (A.5.2.24), p. 697. If the selected kernel set
contains the identity, applying the norm recovers exactly the printed interval
in the positive reals. -/
theorem norm_image_normSectionNeighborhood {G : Type*} [Group G] (n : G →* ℝ≥0ˣ)
    (τ : ℝ≥0ˣ →* G) (hτ : RightInverse τ n) (U : ℕ → Set G) (k : ℕ)
    (hU₁ : 1 ∈ U k) (hU : U k ⊆ n.ker) :
    n '' normSectionNeighborhood τ U k =
      {t : ℝ≥0ˣ | (t.val : ℝ) ∈ Ioo (Real.exp (-(1 / ((k : ℝ) + 1)))) (Real.exp (1 / ((k : ℝ) + 1)))} := by
  ext t
  simp only [normSectionNeighborhood, Set.mem_image, Set.mem_mul]
  constructor
  · rintro ⟨_, ⟨_, ⟨s, hs, rfl⟩, u, hu, rfl⟩, rfl⟩
    rwa [map_mul, hτ s, MonoidHom.mem_ker.mp (hU hu), mul_one]
  · intro ht
    exact ⟨τ t * 1, ⟨τ t, ⟨t, ht, rfl⟩, 1, hU₁, rfl⟩, by rw [mul_one, hτ t]⟩

section DiscreteSESHelpers

variable {A B C : Type*}
  [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A] [DiscreteTopology A]
  [MeasurableSpace A] [BorelSpace A]
  [CommGroup B] [TopologicalSpace B] [IsTopologicalGroup B] [T2Space B]
  [LocallyCompactSpace B] [SecondCountableTopology B] [MeasurableSpace B] [BorelSpace B]
  [CommGroup C] [TopologicalSpace C] [IsTopologicalGroup C] [T2Space C]
  [LocallyCompactSpace C] [SecondCountableTopology C] [MeasurableSpace C] [BorelSpace C]

/-- Counting measure on a discrete topological group is a Haar measure. -/
private lemma isHaarMeasure_count_discrete : (Measure.count : Measure A).IsHaarMeasure :=
  { lt_top_of_isCompact := fun _ h ↦ Measure.count_apply_lt_top.mpr h.finite_of_discrete
    open_pos := fun _ _ h ↦ Measure.count_ne_zero h }

/-- A continuous compactly supported function valued in `[0, 1]` and vanishing outside an open
set has integral at most the measure of that open set. -/
private lemma ofReal_integral_le_measure_of_support_subset
    {X : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsFiniteMeasureOnCompacts μ]
    {f : CompactlySupportedContinuousMap X ℝ} {U : Set X} (hU : IsOpen U)
    (hf01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hsupp : ∀ x, x ∉ U → f x = 0) :
    ENNReal.ofReal (∫ x, f x ∂μ) ≤ μ U := by
  have hint : Integrable f μ := f.integrable
  rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun x ↦ (hf01 x).1)]
  calc ∫⁻ x, ENNReal.ofReal (f x) ∂μ
      ≤ ∫⁻ x, U.indicator (fun _ ↦ (1 : ℝ≥0∞)) x ∂μ := by
        refine lintegral_mono fun x ↦ ?_
        by_cases hx : x ∈ U
        · simp only [indicator_of_mem hx, ENNReal.ofReal_le_one]
          exact (hf01 x).2
        · simp [indicator_of_notMem hx, hsupp x hx]
    _ = μ U := by rw [lintegral_indicator hU.measurableSet, setLIntegral_one]

/-- A nonnegative continuous compactly supported function equal to one on a compact set has
integral at least the measure of that compact set. -/
private lemma measure_le_ofReal_integral_of_eq_one
    {X : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsFiniteMeasureOnCompacts μ]
    {f : CompactlySupportedContinuousMap X ℝ} {K : Set X} (hK : IsCompact K)
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x ∈ K, f x = 1) :
    μ K ≤ ENNReal.ofReal (∫ x, f x ∂μ) := by
  have hint : Integrable f μ := f.integrable
  rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hf0)]
  calc μ K = ∫⁻ x, K.indicator (fun _ ↦ (1 : ℝ≥0∞)) x ∂μ := by
        rw [lintegral_indicator hK.isClosed.measurableSet, setLIntegral_one]
    _ ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
        refine lintegral_mono fun x ↦ ?_
        by_cases hx : x ∈ K
        · simp [indicator_of_mem hx, hf1 x hx]
        · simp [indicator_of_notMem hx]

/-- On a set where the quotient homomorphism is injective, summing a supported function over
discrete fibers simply recovers the function on the image and vanishes outside. -/
private lemma pushforward_count_of_injOn
    {φ : A →* B} {ψ : B →* C} (H : TopologicalGroup.IsSES φ ψ)
    {U : Set B} (hU : U.InjOn ψ) (f : CompactlySupportedContinuousMap B ℝ)
    (hsupp : ∀ b, b ∉ U → f b = 0) :
    let : (Measure.count : Measure A).IsHaarMeasure := isHaarMeasure_count_discrete
    (∀ b ∈ U, H.pushforward (Measure.count : Measure A) f (ψ b) = f b) ∧
    (∀ c, c ∉ ψ '' U → H.pushforward (Measure.count : Measure A) f c = 0) := by
  let : (Measure.count : Measure A).IsHaarMeasure := isHaarMeasure_count_discrete
  constructor
  · intro b hb
    rw [H.pushforward_apply_apply]
    have hzero : ∀ a : A, a ≠ 1 → H.pullback f b a = 0 := by
      intro a ha
      rw [H.pullback_def]
      apply hsupp
      intro hmem
      have heq : ψ (b * φ a) = ψ b := by
        rw [map_mul, H.mulExact.apply_apply_eq_one, mul_one]
      have hba : b * φ a = b := hU hmem hb heq
      have hφ : φ a = 1 := mul_left_cancel (a := b) (by simpa using hba)
      exact ha (H.isClosedEmbedding.injective (hφ.trans (map_one φ).symm))
    rw [← integral_add_compl (s := ({1} : Set A)) (measurableSet_singleton 1)
      (H.pullback f b).integrable]
    have hcompl : ∫ a in ({1} : Set A)ᶜ, H.pullback f b a ∂(Measure.count : Measure A) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun a ha ↦ hzero a (mem_compl_singleton_iff.mp ha)
    rw [hcompl, add_zero, integral_singleton, Measure.real_def, Measure.count_singleton]
    simp [H.pullback_def]
  · intro c hc
    obtain ⟨b, rfl⟩ := H.isOpenQuotientMap.surjective c
    rw [H.pushforward_apply_apply]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun a ↦ ?_)
    rw [H.pullback_def]
    apply hsupp
    intro hmem
    apply hc
    refine ⟨b * φ a, hmem, ?_⟩
    rw [map_mul, H.mulExact.apply_apply_eq_one, mul_one]

/-- For a short exact sequence with discrete kernel, the counting-measure induced Haar measure
assigns the same mass to any open set on which the quotient map is injective as the quotient
Haar measure assigns to its image. -/
private theorem isSES_inducedMeasure_apply_of_isOpen_injOn
    {φ : A →* B} {ψ : B →* C} (H : TopologicalGroup.IsSES φ ψ)
    (μC : Measure C) [μC.IsHaarMeasure]
    {U : Set B} (hU : IsOpen U) (hinj : U.InjOn ψ) :
    let : (Measure.count : Measure A).IsHaarMeasure := isHaarMeasure_count_discrete
    μC (ψ '' U) = H.inducedMeasure (Measure.count : Measure A) μC U := by
  classical
  let : (Measure.count : Measure A).IsHaarMeasure := isHaarMeasure_count_discrete
  let μB := H.inducedMeasure (Measure.count : Measure A) μC
  have : μB.IsHaarMeasure := H.isHaarMeasure_inducedMeasure _ _
  have : μB.Regular := H.inducedMeasure_regular _ _
  have : μC.Regular := inferInstance
  have hψU : IsOpen (ψ '' U) := H.isOpenQuotientMap.isOpenMap U hU
  apply le_antisymm
  · rw [hψU.measure_eq_iSup_isCompact]
    refine iSup₂_le fun K hKU ↦ iSup_le fun hK ↦ ?_
    obtain ⟨g, hg1, hgc, hgsupp, hg01⟩ :=
      exists_continuousMap_one_of_isCompact_subset_isOpen hK hψU hKU
    let gc : CompactlySupportedContinuousMap C ℝ := ⟨g, hgc⟩
    let eqv : U ≃ (ψ '' U) :=
      Equiv.ofBijective (fun x : U ↦ (⟨ψ x.val, mem_image_of_mem ψ x.property⟩ : ψ '' U))
        ⟨fun x y hxy ↦ Subtype.ext (hinj x.property y.property (congrArg Subtype.val hxy)),
          fun ⟨c, b, hb, hbc⟩ ↦ ⟨⟨b, hb⟩, Subtype.ext hbc⟩⟩
    have heqv_open : IsOpenMap eqv := by
      intro V hV
      have hVB : IsOpen ((Subtype.val : U → B) '' V) :=
        hU.isOpenEmbedding_subtypeVal.isOpenMap V hV
      have hVC : IsOpen (ψ '' ((Subtype.val : U → B) '' V)) :=
        H.isOpenQuotientMap.isOpenMap _ hVB
      have hpre : eqv '' V =
          (Subtype.val : (ψ '' U) → C) ⁻¹' (ψ '' ((Subtype.val : U → B) '' V)) := by
        ext ⟨c, hc⟩
        simp only [mem_image, mem_preimage, Subtype.exists]
        constructor
        · rintro ⟨a, ha, haV, heq⟩
          refine ⟨a, ⟨a, ha, haV, rfl⟩, congrArg Subtype.val heq⟩
        · rintro ⟨a, ⟨a', ha', ha'V, rfl⟩, hca⟩
          exact ⟨a', ha', ha'V, Subtype.ext hca⟩
      rw [hpre]
      exact hVC.preimage continuous_subtype_val
    let e : U ≃ₜ (ψ '' U) :=
      { eqv with
        continuous_toFun :=
          (H.isOpenQuotientMap.continuous.comp continuous_subtype_val).subtype_mk _
        continuous_invFun := by
          rw [continuous_def]
          intro V hV
          change IsOpen (eqv.symm ⁻¹' V)
          rw [← Equiv.image_eq_preimage_symm]
          exact heqv_open V hV }
    let L : Set (ψ '' U) := (Subtype.val : (ψ '' U) → C) ⁻¹' tsupport g
    have hL : IsCompact L := by
      have himg : (Subtype.val : (ψ '' U) → C) '' L = tsupport g := by
        ext c
        simp only [L, mem_image, mem_preimage, Subtype.exists, exists_and_right, exists_eq_right]
        exact ⟨fun ⟨_, hc⟩ ↦ hc, fun hc ↦ ⟨hgsupp hc, hc⟩⟩
      exact (Topology.IsEmbedding.subtypeVal.isCompact_iff).mpr (himg.symm ▸ hgc)
    let K' : Set B := (Subtype.val : U → B) '' (e.symm '' L)
    have hK' : IsCompact K' := (hL.image e.symm.continuous).image continuous_subtype_val
    have hK'U : K' ⊆ U := by
      rintro _ ⟨x, _, rfl⟩
      exact x.property
    have hmem_K' {b : B} (hb : b ∈ U) : b ∈ K' ↔ ψ b ∈ tsupport g := by
      constructor
      · rintro ⟨⟨x, hx⟩, ⟨y, hy, hyx⟩, rfl⟩
        have hy' : e ⟨x, hx⟩ = y := by
          rw [← hyx, e.apply_symm_apply]
        have hyval : y.val = ψ x := by
          rw [← hy']
          rfl
        simpa only [L, mem_preimage, hyval] using hy
      · intro hgb
        refine ⟨⟨b, hb⟩, ⟨e ⟨b, hb⟩, hgb, e.symm_apply_apply _⟩, rfl⟩
    let fFun : B → ℝ := fun b ↦ if b ∈ U then g (ψ b) else 0
    have hfcont : Continuous fFun := by
      rw [continuous_iff_continuousAt]
      intro b
      by_cases hb : b ∈ U
      · have heq : fFun =ᶠ[𝓝 b] fun x ↦ g (ψ x) := by
          filter_upwards [hU.mem_nhds hb] with x hx
          simp [fFun, hx]
        exact ((g.continuous.comp H.isOpenQuotientMap.continuous).continuousAt).congr heq.symm
      · have hb' : b ∈ K'ᶜ := fun h ↦ hb (hK'U h)
        have heq : fFun =ᶠ[𝓝 b] fun _ ↦ (0 : ℝ) := by
          filter_upwards [hK'.isClosed.isOpen_compl.mem_nhds hb'] with x hx
          by_cases hxU : x ∈ U
          · have hxts : ψ x ∉ tsupport g := fun h ↦ hx ((hmem_K' hxU).mpr h)
            simp [fFun, hxU, image_eq_zero_of_notMem_tsupport hxts]
          · simp [fFun, hxU]
        exact continuousAt_const.congr heq.symm
    have hfsupp_K' : tsupport fFun ⊆ K' := by
      refine closure_minimal (fun b hb ↦ ?_) hK'.isClosed
      by_cases hbU : b ∈ U
      · exact (hmem_K' hbU).mpr (subset_tsupport _ (by simpa [fFun, hbU] using hb))
      · exact absurd (by simp [fFun, hbU]) hb
    have hfc : HasCompactSupport fFun :=
      HasCompactSupport.of_support_subset_isCompact hK' ((subset_tsupport _).trans hfsupp_K')
    let fc : CompactlySupportedContinuousMap B ℝ := ⟨⟨fFun, hfcont⟩, hfc⟩
    have hf01 : ∀ b, 0 ≤ fc b ∧ fc b ≤ 1 := by
      intro b
      change 0 ≤ fFun b ∧ fFun b ≤ 1
      dsimp only [fFun]
      split_ifs
      · exact hg01 (ψ b)
      · exact ⟨le_rfl, zero_le_one⟩
    have hfsuppU : ∀ b, b ∉ U → fc b = 0 := fun b hb ↦ by
      change fFun b = 0
      simp [fFun, hb]
    have hpf := pushforward_count_of_injOn H hinj fc hfsuppU
    have hpf_eq : ∀ c, H.pushforward Measure.count fc c = gc c := by
      intro c
      by_cases hc : c ∈ ψ '' U
      · obtain ⟨b, hb, rfl⟩ := hc
        rw [hpf.1 b hb]
        change fFun b = g (ψ b)
        simp [fFun, hb]
      · rw [hpf.2 c hc]
        exact (image_eq_zero_of_notMem_tsupport fun h ↦ hc (hgsupp h)).symm
    calc μC K ≤ ENNReal.ofReal (∫ c, gc c ∂μC) :=
          measure_le_ofReal_integral_of_eq_one hK (fun c ↦ (hg01 c).1) hg1
      _ = ENNReal.ofReal (∫ c, H.pushforward Measure.count fc c ∂μC) := by
          simp_rw [hpf_eq]
      _ = ENNReal.ofReal (∫ b, fc b ∂μB) := by
          rw [H.integral_inducedMeasure, H.integrate_apply]
      _ ≤ μB U :=
          ofReal_integral_le_measure_of_support_subset hU hf01 hfsuppU
  · rw [hU.measure_eq_iSup_isCompact]
    refine iSup₂_le fun K hKU ↦ iSup_le fun hK ↦ ?_
    obtain ⟨f, hf1, hfc, hfsupp, hf01⟩ :=
      exists_continuousMap_one_of_isCompact_subset_isOpen hK hU hKU
    let fc : CompactlySupportedContinuousMap B ℝ := ⟨f, hfc⟩
    have hfsuppU : ∀ b, b ∉ U → fc b = 0 := fun b hb ↦
      image_eq_zero_of_notMem_tsupport fun h ↦ hb (hfsupp h)
    have hpf := pushforward_count_of_injOn H hinj fc hfsuppU
    have hpf01 : ∀ c, 0 ≤ H.pushforward Measure.count fc c ∧
        H.pushforward Measure.count fc c ≤ 1 := by
      intro c
      by_cases hc : c ∈ ψ '' U
      · obtain ⟨b, hb, rfl⟩ := hc
        rw [hpf.1 b hb]
        exact hf01 b
      · rw [hpf.2 c hc]
        exact ⟨le_rfl, zero_le_one⟩
    calc μB K ≤ ENNReal.ofReal (∫ b, fc b ∂μB) :=
          measure_le_ofReal_integral_of_eq_one hK (fun x ↦ (hf01 x).1) hf1
      _ = ENNReal.ofReal (∫ c, H.pushforward Measure.count fc c ∂μC) := by
          rw [H.integral_inducedMeasure, H.integrate_apply]
      _ ≤ μC (ψ '' U) :=
          ofReal_integral_le_measure_of_support_subset hψU hpf01 hpf.2

/-- By outer regularity, the equality of measures on an open set where the quotient map is
injective extends to all subsets of that open set. -/
private theorem isSES_inducedMeasure_apply_subset_of_isOpen_injOn
    {φ : A →* B} {ψ : B →* C} (H : TopologicalGroup.IsSES φ ψ)
    (μC : Measure C) [μC.IsHaarMeasure]
    {U : Set B} (hU : IsOpen U) (hinj : U.InjOn ψ) {E : Set B} (hEU : E ⊆ U) :
    let : (Measure.count : Measure A).IsHaarMeasure := isHaarMeasure_count_discrete
    μC (ψ '' E) = H.inducedMeasure (Measure.count : Measure A) μC E := by
  let : (Measure.count : Measure A).IsHaarMeasure := isHaarMeasure_count_discrete
  let μB := H.inducedMeasure (Measure.count : Measure A) μC
  have : μB.Regular := H.inducedMeasure_regular _ _
  have : μC.Regular := inferInstance
  apply le_antisymm
  · rw [E.measure_eq_iInf_isOpen μB]
    refine le_iInf₂ fun V hEV ↦ le_iInf fun hV ↦ ?_
    have hVU : IsOpen (V ∩ U) := hV.inter hU
    calc μC (ψ '' E) ≤ μC (ψ '' (V ∩ U)) :=
          measure_mono (image_mono (subset_inter hEV hEU))
      _ = μB (V ∩ U) :=
          isSES_inducedMeasure_apply_of_isOpen_injOn H μC hVU (hinj.mono inter_subset_right)
      _ ≤ μB V := measure_mono inter_subset_left
  · rw [(ψ '' E).measure_eq_iInf_isOpen μC]
    refine le_iInf₂ fun V hEV ↦ le_iInf fun hV ↦ ?_
    have hVU : IsOpen (U ∩ ψ ⁻¹' V) := hU.inter (hV.preimage H.isOpenQuotientMap.continuous)
    calc μB E ≤ μB (U ∩ ψ ⁻¹' V) :=
          measure_mono (subset_inter hEU (image_subset_iff.mp hEV))
      _ = μC (ψ '' (U ∩ ψ ⁻¹' V)) :=
          (isSES_inducedMeasure_apply_of_isOpen_injOn H μC hVU (hinj.mono inter_subset_left)).symm
      _ ≤ μC V := measure_mono (by rintro _ ⟨b, ⟨_, hb⟩, rfl⟩; exact hb)

/-- Passing to the quotient by a discrete subgroup can only decrease the Haar measure of an
open set. -/
private theorem isSES_measure_image_le_inducedMeasure_of_isOpen
    {φ : A →* B} {ψ : B →* C} (H : TopologicalGroup.IsSES φ ψ)
    (μC : Measure C) [μC.IsHaarMeasure]
    {W : Set B} (hW : IsOpen W) :
    let : (Measure.count : Measure A).IsHaarMeasure := isHaarMeasure_count_discrete
    μC (ψ '' W) ≤ H.inducedMeasure (Measure.count : Measure A) μC W := by
  let : (Measure.count : Measure A).IsHaarMeasure := isHaarMeasure_count_discrete
  let μB := H.inducedMeasure (Measure.count : Measure A) μC
  have hopen1 : IsOpen ({(1 : A)} : Set A) := isOpen_discrete _
  obtain ⟨O, hO, hO1⟩ := H.isClosedEmbedding.isInducing.isOpen_iff.mp hopen1
  have h1O : (1 : B) ∈ O := by
    have : (1 : A) ∈ φ ⁻¹' O := by rw [hO1]; rfl
    simpa only [mem_preimage, map_one] using this
  have hmul : Continuous (fun p : B × B ↦ p.1⁻¹ * p.2) :=
    (continuous_inv.comp continuous_fst).mul continuous_snd
  obtain ⟨V₁, hV₁, V₂, hV₂, hV₁₂⟩ := mem_nhds_prod_iff.mp
    ((hmul.continuousAt (x := (1, 1))).preimage_mem_nhds (by simpa using hO.mem_nhds h1O))
  let V := interior (V₁ ∩ V₂)
  have hV_open : IsOpen V := isOpen_interior
  have h1V : (1 : B) ∈ V := mem_interior_iff_mem_nhds.mpr (inter_mem hV₁ hV₂)
  have hinj_trans (b : B) : ((b * ·) '' V).InjOn ψ := by
    rintro _ ⟨v₁, hv₁, rfl⟩ _ ⟨v₂, hv₂, rfl⟩ heq
    have hker : v₁⁻¹ * v₂ ∈ ψ.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv]
      have hψ : ψ v₁ = ψ v₂ := mul_left_cancel (a := ψ b) (by simpa [map_mul] using heq)
      simp [hψ]
    rw [H.mulExact.monoidHom_ker_eq] at hker
    obtain ⟨a, ha⟩ := hker
    have haO : φ a ∈ O := by
      rw [ha]
      exact hV₁₂ (mk_mem_prod (interior_subset hv₁).1 (interior_subset hv₂).2)
    have ha1 : a = 1 := by
      have : a ∈ φ ⁻¹' O := haO
      rwa [hO1, mem_singleton_iff] at this
    have hv : v₁ = v₂ := by
      have h1 : v₁⁻¹ * v₂ = 1 := by rw [← ha, ha1, map_one]
      exact inv_mul_eq_one.mp h1
    rw [hv]
  let OpenInj := {s : Set B // IsOpen s ∧ s.InjOn ψ}
  have : Nonempty OpenInj := ⟨⟨∅, isOpen_empty, injOn_empty ψ⟩⟩
  obtain ⟨U, hU⟩ := isLindelof_univ.indexed_countable_subcover
    (Subtype.val : OpenInj → Set B) (fun s ↦ s.property.1) (by
      intro b _
      exact mem_iUnion.mpr ⟨⟨(b * ·) '' V, isOpenMap_mul_left b V hV_open, hinj_trans b⟩,
        ⟨1, h1V, mul_one b⟩⟩)
  let Q (n : ℕ) : Set C := ψ '' (W ∩ (U n).val)
  have hQ_open (n : ℕ) : IsOpen (Q n) :=
    H.isOpenQuotientMap.isOpenMap _ (hW.inter (U n).property.1)
  have hQ_cover : ψ '' W = ⋃ n, Q n := by
    ext c
    simp only [Q, mem_iUnion, mem_image, mem_inter_iff]
    constructor
    · rintro ⟨b, hbW, rfl⟩
      obtain ⟨n, hn⟩ := mem_iUnion.mp (hU (mem_univ b))
      exact ⟨n, b, ⟨hbW, hn⟩, rfl⟩
    · rintro ⟨n, b, ⟨hbW, _⟩, rfl⟩
      exact ⟨b, hbW, rfl⟩
  let D (n : ℕ) : Set C := disjointed Q n
  have hD_meas (n : ℕ) : MeasurableSet (D n) :=
    MeasurableSet.disjointed (fun k ↦ (hQ_open k).measurableSet) n
  let E (n : ℕ) : Set B := W ∩ (U n).val ∩ ψ ⁻¹' (D n)
  have hE_meas (n : ℕ) : MeasurableSet (E n) :=
    (hW.inter (U n).property.1).measurableSet.inter
      ((hD_meas n).preimage H.isOpenQuotientMap.continuous.measurable)
  have hE_img (n : ℕ) : ψ '' E n = D n := by
    ext c
    constructor
    · rintro ⟨b, ⟨_, hbc⟩, rfl⟩
      exact hbc
    · intro hc
      obtain ⟨b, hb, rfl⟩ := disjointed_subset Q n hc
      exact ⟨b, ⟨hb, hc⟩, rfl⟩
  have hE_disj : Pairwise (Disjoint on E) := by
    intro m n hmn
    refine Set.disjoint_left.mpr fun b hbm hbn ↦ ?_
    exact (Set.disjoint_left.mp (disjoint_disjointed Q hmn)) hbm.2 hbn.2
  calc μC (ψ '' W) = μC (⋃ n, D n) := by rw [hQ_cover, iUnion_disjointed]
    _ = ∑' n, μC (D n) := measure_iUnion (disjoint_disjointed Q) hD_meas
    _ = ∑' n, μB (E n) := by
        congr 1; funext n
        rw [← hE_img n]
        exact isSES_inducedMeasure_apply_subset_of_isOpen_injOn H μC
          (U n).property.1 (U n).property.2 (inter_subset_left.trans inter_subset_right)
    _ = μB (⋃ n, E n) := (measure_iUnion hE_disj hE_meas).symm
    _ ≤ μB W := measure_mono (iUnion_subset fun n ↦ inter_subset_left.trans inter_subset_left)

end DiscreteSESHelpers

section NormSectionHelpers

/-- The positive reals carry their Borel measurable space. -/
private lemma borelSpace_nnreal_units : BorelSpace ℝ≥0ˣ := by
  constructor
  change MeasurableSpace.comap Units.val (inferInstance : MeasurableSpace ℝ≥0) = _
  rw [Units.isEmbedding_val₀.eq_induced, borel_comap, BorelSpace.measurable_eq (α := ℝ≥0)]

/-- The reciprocal exponential interval around one in the positive reals. -/
private def normSectionInterval (k : ℕ) : Set ℝ≥0ˣ :=
  {t : ℝ≥0ˣ | (t.val : ℝ) ∈ Ioo (Real.exp (-(1 / ((k : ℝ) + 1)))) (Real.exp (1 / ((k : ℝ) + 1)))}

/-- Each reciprocal exponential interval in the positive reals is open. -/
private lemma normSectionInterval_isOpen (k : ℕ) : IsOpen (normSectionInterval k) :=
  isOpen_Ioo.preimage (NNReal.continuous_coe.comp Units.continuous_val)

/-- Each reciprocal exponential interval in the positive reals is invariant under inversion. -/
private lemma normSectionInterval_inv (k : ℕ) :
    (normSectionInterval k)⁻¹ = normSectionInterval k := by
  ext t
  simp only [normSectionInterval, Set.mem_inv, mem_ofPred_eq, mem_Ioo,
    Units.val_inv_eq_inv_val, NNReal.coe_inv]
  have ht : (0 : ℝ) < (t.val : ℝ) := NNReal.coe_pos.mpr (Units.zero_lt t)
  have h1 (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : a < b⁻¹ ↔ b < a⁻¹ := by
    rw [← one_div, lt_div_iff₀ hb, mul_comm, ← lt_div_iff₀ ha, one_div]
  have h2 (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : b⁻¹ < a ↔ a⁻¹ < b := by
    rw [← one_div, div_lt_iff₀ hb, mul_comm, ← div_lt_iff₀ ha, one_div]
  rw [Real.exp_neg, h1 _ _ (inv_pos.mpr (Real.exp_pos _)) ht, inv_inv,
    h2 _ _ (Real.exp_pos _) ht, and_comm]

/-- The difference set of the reciprocal exponential interval doubles the logarithmic radius. -/
private lemma normSectionInterval_mul_inv (k : ℕ) :
    normSectionInterval k * (normSectionInterval k)⁻¹ =
      {t : ℝ≥0ˣ | (t.val : ℝ) ∈ Ioo (Real.exp (-(2 / ((k : ℝ) + 1)))) (Real.exp (2 / ((k : ℝ) + 1)))} := by
  rw [normSectionInterval_inv]
  let r : ℝ := 1 / ((k : ℝ) + 1)
  have h2r : 2 / ((k : ℝ) + 1) = r + r := by dsimp [r]; ring
  ext t
  simp only [normSectionInterval, Set.mem_mul, mem_ofPred_eq, mem_Ioo, h2r]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    simp only [Units.val_mul, NNReal.coe_mul]
    rw [neg_add, Real.exp_add, Real.exp_add]
    exact ⟨mul_lt_mul'' ha.1 hb.1 (Real.exp_pos _).le (Real.exp_pos _).le,
      mul_lt_mul'' ha.2 hb.2 (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)⟩
  · intro ht
    let s : ℝ := Real.log (t.val : ℝ) / 2
    let u : ℝ≥0ˣ := Units.mk0 (Real.exp s).toNNReal
      (Real.toNNReal_eq_zero.not.mpr (not_le_of_gt (Real.exp_pos s)))
    have ht_pos : (0 : ℝ) < (t.val : ℝ) := NNReal.coe_pos.mpr (Units.zero_lt t)
    have hu_val : (u.val : ℝ) = Real.exp s := Real.coe_toNNReal _ (Real.exp_pos s).le
    have hlog : Real.log (t.val : ℝ) ∈ Ioo (-(r + r)) (r + r) :=
      ⟨(Real.lt_log_iff_exp_lt ht_pos).mpr ht.1, (Real.log_lt_iff_lt_exp ht_pos).mpr ht.2⟩
    have hs : s ∈ Ioo (-r) r := by
      dsimp only [s]
      exact ⟨by linarith [hlog.1], by linarith [hlog.2]⟩
    have hu_mem : (u.val : ℝ) ∈ Ioo (Real.exp (-r)) (Real.exp r) := by
      rw [hu_val]
      exact ⟨Real.exp_lt_exp.mpr hs.1, Real.exp_lt_exp.mpr hs.2⟩
    refine ⟨u, hu_mem, u, hu_mem, ?_⟩
    apply Units.ext
    apply NNReal.eq
    simp only [Units.val_mul, NNReal.coe_mul, hu_val]
    rw [← Real.exp_add, show s + s = Real.log (t.val : ℝ) by dsimp [s]; ring,
      Real.exp_log ht_pos]

/-- Under `dt/t`, an open exponential interval has measure equal to the difference of exponents. -/
private lemma positiveRealHaar_Ioo_exp (a b : ℝ) :
    positiveRealHaar {t : ℝ≥0ˣ | (t.val : ℝ) ∈ Ioo (Real.exp a) (Real.exp b)} =
      ENNReal.ofReal (b - a) := by
  let e (x : ℝ) := Units.mk0 (Real.exp x).toNNReal
    (Real.toNNReal_eq_zero.not.mpr (not_le_of_gt (Real.exp_pos x)))
  have he : Measurable e :=
    measurable_comap_iff.mpr (continuous_real_toNNReal.comp Real.continuous_exp).measurable
  have hset : MeasurableSet {t : ℝ≥0ˣ | (t.val : ℝ) ∈ Ioo (Real.exp a) (Real.exp b)} :=
    measurableSet_Ioo.preimage (NNReal.continuous_coe.measurable.comp MeasurableSpace.le_map_comap)
  change (volume.map e) _ = _
  rw [Measure.map_apply he hset]
  have hpre : e ⁻¹' {t : ℝ≥0ˣ | (t.val : ℝ) ∈ Ioo (Real.exp a) (Real.exp b)} = Ioo a b := by
    ext x
    simp only [mem_preimage, mem_ofPred_eq, mem_Ioo, e, Units.val_mk0,
      Real.coe_toNNReal _ (Real.exp_pos x).le, Real.exp_lt_exp]
  rw [hpre, Real.volume_Ioo]

/-- Doubling the reciprocal exponential interval multiplies its `dt/t` measure by two. -/
private lemma normSectionInterval_measure_mul_inv (k : ℕ) :
    positiveRealHaar (normSectionInterval k * (normSectionInterval k)⁻¹) =
      2 * positiveRealHaar (normSectionInterval k) := by
  rw [normSectionInterval_mul_inv, normSectionInterval, positiveRealHaar_Ioo_exp,
    positiveRealHaar_Ioo_exp]
  rw [show 2 / ((k : ℝ) + 1) - -(2 / ((k : ℝ) + 1)) = 2 * (1 / ((k : ℝ) + 1) - -(1 / ((k : ℝ) + 1)))
    by ring, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]

/-- The reciprocal exponential intervals form a D′-sequence in the positive reals for `dt/t`. -/
private lemma normSectionInterval_isDPrimeSequence :
    IsDPrimeSequence positiveRealHaar normSectionInterval := by
  let : BorelSpace ℝ≥0ˣ := borelSpace_nnreal_units
  have hmeas (k : ℕ) : positiveRealHaar (normSectionInterval k) =
      ENNReal.ofReal (2 / ((k : ℝ) + 1)) := by
    rw [normSectionInterval, positiveRealHaar_Ioo_exp]
    congr 1
    ring
  have hpos (k : ℕ) : 0 < positiveRealHaar (normSectionInterval k) := by
    rw [hmeas k, ENNReal.ofReal_pos]
    positivity
  have hfin (k : ℕ) : positiveRealHaar (normSectionInterval k) < ∞ := by
    rw [hmeas k]
    exact ENNReal.ofReal_lt_top
  refine ⟨⟨fun k ↦ ?_, ?_, 3, by norm_num, fun k ↦ ?_⟩, fun W hW ↦ ?_⟩
  · refine ⟨?_, (normSectionInterval_isOpen k).measurableSet.nullMeasurableSet, hpos k, hfin k⟩
    change (1 : ℝ) ∈ Ioo (Real.exp (-(1 / ((k : ℝ) + 1)))) (Real.exp (1 / ((k : ℝ) + 1)))
    have hr : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    exact ⟨by simpa using Real.exp_lt_exp.mpr (neg_lt_zero.mpr hr),
      by simpa using Real.exp_lt_exp.mpr hr⟩
  · intro i j hij t ht
    have hle : 1 / ((j : ℝ) + 1) ≤ 1 / ((i : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)
    exact ⟨(Real.exp_le_exp.mpr (neg_le_neg hle)).trans_lt ht.1,
      ht.2.trans_le (Real.exp_le_exp.mpr hle)⟩
  · refine ⟨(normSectionInterval_isOpen k).mul_right.measurableSet.nullMeasurableSet, ?_, ?_⟩
    · rw [normSectionInterval_measure_mul_inv]
      exact ENNReal.mul_pos two_ne_zero (hpos k).ne'
    · rw [normSectionInterval_measure_mul_inv, ENNReal.ofReal_ofNat]
      exact ENNReal.mul_lt_mul_left (hpos k).ne' (hfin k).ne (by norm_num)
  · have hcont : ContinuousAt (fun x : ℝ ↦ Units.mk0 (Real.exp x).toNNReal
        (Real.toNNReal_eq_zero.not.mpr (not_le_of_gt (Real.exp_pos x)))) 0 := by
      have : Continuous (fun x : ℝ ↦ Units.mk0 (Real.exp x).toNNReal
          (Real.toNNReal_eq_zero.not.mpr (not_le_of_gt (Real.exp_pos x)))) :=
        Units.isEmbedding_val₀.continuous_iff.mpr (continuous_real_toNNReal.comp Real.continuous_exp)
      exact this.continuousAt
    have hW0 : (fun x : ℝ ↦ Units.mk0 (Real.exp x).toNNReal
        (Real.toNNReal_eq_zero.not.mpr (not_le_of_gt (Real.exp_pos x)))) ⁻¹' W ∈ 𝓝 (0 : ℝ) := by
      apply hcont.preimage_mem_nhds
      convert hW using 2
      apply Units.ext
      simp
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hW0
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    refine ⟨k, fun t ht ↦ ?_⟩
    have ht_pos : (0 : ℝ) < (t.val : ℝ) := NNReal.coe_pos.mpr (Units.zero_lt t)
    have hlog_mem : Real.log (t.val : ℝ) ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt]
      have h1 := (Real.lt_log_iff_exp_lt ht_pos).mpr ht.1
      have h2 := (Real.log_lt_iff_lt_exp ht_pos).mpr ht.2
      exact ⟨by linarith, by linarith⟩
    have hmemW := hball hlog_mem
    have heq : Units.mk0 (Real.exp (Real.log (t.val : ℝ))).toNNReal
        (Real.toNNReal_eq_zero.not.mpr (not_le_of_gt (Real.exp_pos _))) = t := by
      apply Units.ext
      apply NNReal.eq
      rw [Units.val_mk0, Real.coe_toNNReal _ (Real.exp_pos _).le, Real.exp_log ht_pos]
    simpa [heq] using hmemW

/-- A continuous homomorphic norm section splits a commutative topological group into the
product of the positive reals and the norm kernel. -/
private def normSectionEquiv {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    {n : G →* ℝ≥0ˣ} (hn : Continuous n) {τ : ℝ≥0ˣ →* G} (hτ : Continuous τ)
    (hsec : RightInverse τ n) : ℝ≥0ˣ × n.ker ≃ₜ* G where
  toFun p := τ p.1 * p.2.val
  invFun g := (n g, ⟨(τ (n g))⁻¹ * g, by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hsec, inv_mul_cancel]⟩)
  left_inv p := by
    have hn : n (τ p.1 * p.2.val) = p.1 := by
      rw [map_mul, hsec, MonoidHom.mem_ker.mp p.2.property, mul_one]
    exact Prod.ext hn (Subtype.ext (by dsimp only; rw [hn, inv_mul_cancel_left]))
  right_inv g := mul_inv_cancel_left (τ (n g)) g
  map_mul' p q := by
    simp only [Prod.fst_mul, Prod.snd_mul, map_mul, Subgroup.coe_mul]
    ac_rfl
  continuous_toFun := (hτ.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)
  continuous_invFun := hn.prodMk ((((hτ.comp hn).inv).mul continuous_id).subtype_mk _)

/-- Under the norm-splitting equivalence, each `normSectionNeighborhood` is the image of the
corresponding Cartesian rectangle. -/
private lemma normSectionNeighborhood_eq_image {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] {n : G →* ℝ≥0ˣ} (hn : Continuous n) {τ : ℝ≥0ˣ →* G}
    (hτ : Continuous τ) (hsec : RightInverse τ n) (V : ℕ → Set n.ker) (k : ℕ) :
    normSectionNeighborhood τ (fun j ↦ n.ker.subtype '' V j) k =
      normSectionEquiv hn hτ hsec '' (normSectionInterval k ×ˢ V k) := by
  ext g
  simp only [normSectionNeighborhood, normSectionInterval, normSectionEquiv, Set.mem_mul,
    Set.mem_image, Set.mem_prod, Prod.exists, ContinuousMulEquiv.coe_mk]
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, _, ⟨h, hh, rfl⟩, rfl⟩
    exact ⟨t, h, ⟨ht, hh⟩, rfl⟩
  · rintro ⟨t, h, ⟨ht, hh⟩, rfl⟩
    exact ⟨τ t, ⟨t, ht, rfl⟩, h.val, ⟨h, hh, rfl⟩, rfl⟩

/-- A continuous multiplicative isomorphism pushes forward D′-sequences along the mapped measure. -/
private lemma isDPrimeSequence_map_mulEquiv {G₁ G₂ : Type*}
    [CommGroup G₁] [TopologicalSpace G₁] [IsTopologicalGroup G₁]
    [MeasurableSpace G₁] [BorelSpace G₁]
    [CommGroup G₂] [TopologicalSpace G₂] [IsTopologicalGroup G₂]
    [MeasurableSpace G₂] [BorelSpace G₂]
    (e : G₁ ≃ₜ* G₂) {μ : Measure G₁} {U : ℕ → Set G₁} (hU : IsDPrimeSequence μ U) :
    IsDPrimeSequence (μ.map e) (fun k ↦ e '' U k) := by
  have hemb : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  have hmeas (s : Set G₁) : (μ.map e) (e '' s) = μ s := by
    rw [hemb.map_apply, Set.preimage_image_eq s e.injective]
  have hnull (s : Set G₁) (hs : NullMeasurableSet s μ) :
      NullMeasurableSet (e '' s) (μ.map e) := by
    have hpre : e '' s = e.symm ⁻¹' s := e.toEquiv.image_eq_preimage_symm s
    rw [hpre]
    have hqmp : QuasiMeasurePreserving e.symm (μ.map e) μ := by
      refine ⟨e.symm.continuous.measurable.aemeasurable, ?_⟩
      rw [Measure.map_map (by fun_prop) (by fun_prop)]
      have hcomp : (e.symm ∘ e : G₁ → G₁) = id := funext e.symm_apply_apply
      rw [hcomp, Measure.map_id]
    exact hs.preimage hqmp
  have hdiff (k : ℕ) : (e '' U k) * (e '' U k)⁻¹ = e '' (U k * (U k)⁻¹) := by
    rw [← Set.image_inv, Set.image_mul]
  obtain ⟨⟨h1, hanti, C, hC, h2⟩, hcof⟩ := hU
  refine ⟨⟨fun k ↦ ⟨⟨1, (h1 k).1, map_one e⟩, hnull _ (h1 k).2.1,
    (hmeas _).symm ▸ (h1 k).2.2.1, (hmeas _).symm ▸ (h1 k).2.2.2⟩,
    fun i j hij ↦ image_mono (hanti hij), C, hC, fun k ↦ ?_⟩, fun W hW ↦ ?_⟩
  · rw [hdiff k]
    exact ⟨hnull _ (h2 k).1, (hmeas _).symm ▸ (h2 k).2.1,
      by rw [hmeas, hmeas]; exact (h2 k).2.2⟩
  · have hpreW : e ⁻¹' W ∈ 𝓝 (1 : G₁) :=
      (by fun_prop : Continuous e).continuousAt.preimage_mem_nhds
        (by simpa only [map_one] using hW)
    obtain ⟨k, hk⟩ := hcof _ hpreW
    exact ⟨k, image_subset_iff.mpr hk⟩

/-- Scaling a measure by a positive finite constant preserves D′-sequences. -/
private lemma isDPrimeSequence_smul_nnreal {G : Type*}
    [CommGroup G] [TopologicalSpace G] [MeasurableSpace G]
    {μ : Measure G} {U : ℕ → Set G} (hU : IsDPrimeSequence μ U)
    {c : ℝ≥0} (hc : c ≠ 0) :
    IsDPrimeSequence (c • μ) U := by
  have hc0 : (c : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hc
  have hctop : (c : ℝ≥0∞) ≠ ∞ := ENNReal.coe_ne_top
  have hac : (c • μ) ≪ μ := Measure.AbsolutelyContinuous.rfl.smul_left (c : ℝ≥0∞)
  obtain ⟨⟨h1, hanti, C, hC, h2⟩, hcof⟩ := hU
  refine ⟨⟨fun k ↦ ⟨(h1 k).1, (h1 k).2.1.mono_ac hac, ?_, ?_⟩,
    hanti, C, hC, fun k ↦ ⟨(h2 k).1.mono_ac hac, ?_, ?_⟩⟩, hcof⟩
  · simpa [Measure.coe_nnreal_smul_apply] using ENNReal.mul_pos hc0 (h1 k).2.2.1.ne'
  · simpa [Measure.coe_nnreal_smul_apply] using ENNReal.mul_lt_top hctop.lt_top (h1 k).2.2.2
  · simpa [Measure.coe_nnreal_smul_apply] using ENNReal.mul_pos hc0 (h2 k).2.1.ne'
  · simp only [Measure.coe_nnreal_smul_apply]
    rw [mul_left_comm]
    exact ENNReal.mul_lt_mul_right hc0 hctop (h2 k).2.2

/-- Multiplying a D′-sequence in the norm kernel by the section images of the reciprocal
exponential intervals yields a D′-sequence in the ambient group. -/
private theorem normSectionNeighborhood_isDPrimeSequence {G : Type*}
    [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {n : G →* ℝ≥0ˣ} (hn : Continuous n) {τ : ℝ≥0ˣ →* G} (hτ : Continuous τ)
    (hsec : RightInverse τ n) (V : ℕ → Set n.ker)
    (μ₁ : Measure n.ker) [μ₁.IsHaarMeasure] (hV : IsDPrimeSequence μ₁ V)
    (μ : Measure G) [μ.IsHaarMeasure] :
    IsDPrimeSequence μ (normSectionNeighborhood τ (fun j ↦ n.ker.subtype '' V j)) := by
  let : BorelSpace ℝ≥0ˣ := borelSpace_nnreal_units
  let : SecondCountableTopology ℝ≥0ˣ := Units.isEmbedding_val₀.secondCountableTopology
  let : positiveRealHaar.IsHaarMeasure := positiveRealHaar_isHaarMeasure_of_lebesgue
  have hn_closed : IsClosed (n.ker : Set G) := isClosed_singleton.preimage hn
  let : LocallyCompactSpace n.ker := hn_closed.locallyCompactSpace
  let : SecondCountableTopology n.ker := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let e := normSectionEquiv hn hτ hsec
  let μ_prod : Measure (ℝ≥0ˣ × n.ker) := positiveRealHaar.prod μ₁
  let : μ_prod.IsHaarMeasure := Measure.prod.instIsHaarMeasure positiveRealHaar μ₁
  have hprod : IsDPrimeSequence μ_prod (fun k ↦ normSectionInterval k ×ˢ V k) :=
    IsDPrimeSequence.prod (fun s t _ _ _ _ ↦ Measure.prod_prod s t)
      normSectionInterval_isDPrimeSequence hV
  let μ₀ : Measure G := μ_prod.map e
  let : μ₀.IsHaarMeasure := e.isHaarMeasure_map μ_prod
  have hmap : IsDPrimeSequence μ₀ (fun k ↦ e '' (normSectionInterval k ×ˢ V k)) :=
    isDPrimeSequence_map_mulEquiv e hprod
  have heq_set : (fun k ↦ e '' (normSectionInterval k ×ˢ V k)) =
      normSectionNeighborhood τ (fun j ↦ n.ker.subtype '' V j) :=
    funext fun k ↦ (normSectionNeighborhood_eq_image hn hτ hsec V k).symm
  rw [heq_set] at hmap
  have hμeq : μ = Measure.haarScalarFactor μ μ₀ • μ₀ := Measure.isMulLeftInvariant_eq_smul μ μ₀
  rw [hμeq]
  exact isDPrimeSequence_smul_nnreal hmap
    (Measure.haarScalarFactor_pos_of_isHaarMeasure μ μ₀).ne'

/-- Multiplying an open norm-one set by the section image of the open interval is open. -/
private theorem normSectionNeighborhood_isOpen {G : Type*}
    [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    {n : G →* ℝ≥0ˣ} (hn : Continuous n) {τ : ℝ≥0ˣ →* G} (hτ : Continuous τ)
    (hsec : RightInverse τ n) (V : ℕ → Set n.ker) (k : ℕ) (hV : IsOpen (V k)) :
    IsOpen (normSectionNeighborhood τ (fun j ↦ n.ker.subtype '' V j) k) := by
  rw [normSectionNeighborhood_eq_image hn hτ hsec V k]
  exact (normSectionEquiv hn hτ hsec).toHomeomorph.isOpenMap _
    ((normSectionInterval_isOpen k).prod hV)

/-- Multiplying a symmetric norm-one set by the section image of the symmetric interval is
symmetric. -/
private theorem normSectionNeighborhood_inv {G : Type*}
    [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    {n : G →* ℝ≥0ˣ} (hn : Continuous n) {τ : ℝ≥0ˣ →* G} (hτ : Continuous τ)
    (hsec : RightInverse τ n) (V : ℕ → Set n.ker) (k : ℕ) (hV : (V k)⁻¹ = V k) :
    (normSectionNeighborhood τ (fun j ↦ n.ker.subtype '' V j) k)⁻¹ =
      normSectionNeighborhood τ (fun j ↦ n.ker.subtype '' V j) k := by
  rw [normSectionNeighborhood_eq_image hn hτ hsec V k, ← Set.image_inv, Set.inv_prod,
    normSectionInterval_inv, hV]

/-- Doubling a norm-section product box multiplies the norm-one doubling factor by two. -/
private theorem normSectionNeighborhood_measure_mul_inv {G : Type*}
    [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {n : G →* ℝ≥0ˣ} (hn : Continuous n) {τ : ℝ≥0ˣ →* G} (hτ : Continuous τ)
    (hsec : RightInverse τ n) (V : ℕ → Set n.ker) (k : ℕ) (m : ℕ)
    (μ₁ : Measure n.ker) [μ₁.IsHaarMeasure]
    (hV_mul : μ₁ (V k * (V k)⁻¹) = (2 : ℝ≥0∞) ^ m * μ₁ (V k))
    (μ : Measure G) [μ.IsHaarMeasure] :
    let U := normSectionNeighborhood τ (fun j ↦ n.ker.subtype '' V j)
    μ (U k * (U k)⁻¹) = (2 : ℝ≥0∞) ^ (m + 1) * μ (U k) := by
  let : BorelSpace ℝ≥0ˣ := borelSpace_nnreal_units
  let : SecondCountableTopology ℝ≥0ˣ := Units.isEmbedding_val₀.secondCountableTopology
  let : positiveRealHaar.IsHaarMeasure := positiveRealHaar_isHaarMeasure_of_lebesgue
  have hn_closed : IsClosed (n.ker : Set G) := isClosed_singleton.preimage hn
  let : LocallyCompactSpace n.ker := hn_closed.locallyCompactSpace
  let : SecondCountableTopology n.ker := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let e := normSectionEquiv hn hτ hsec
  let μ_prod : Measure (ℝ≥0ˣ × n.ker) := positiveRealHaar.prod μ₁
  let : μ_prod.IsHaarMeasure := Measure.prod.instIsHaarMeasure positiveRealHaar μ₁
  let μ₀ : Measure G := μ_prod.map e
  let : μ₀.IsHaarMeasure := e.isHaarMeasure_map μ_prod
  have hemb : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  have hmap_apply (s : Set (ℝ≥0ˣ × n.ker)) : μ₀ (e '' s) = μ_prod s := by
    rw [hemb.map_apply, Set.preimage_image_eq s e.injective]
  have hμeq : μ = Measure.haarScalarFactor μ μ₀ • μ₀ := Measure.isMulLeftInvariant_eq_smul μ μ₀
  dsimp only
  rw [normSectionNeighborhood_eq_image hn hτ hsec V k, ← Set.image_inv, ← Set.image_mul,
    Set.inv_prod, Set.prod_mul_prod_comm, hμeq]
  simp only [Measure.coe_nnreal_smul_apply]
  rw [hmap_apply, hmap_apply, Measure.prod_prod, Measure.prod_prod,
    normSectionInterval_measure_mul_inv k, hV_mul, pow_succ]
  ring

end NormSectionHelpers

section StandardSequenceHelpers

open NumberField InfinitePlace.Completion
open NumberField.Units.dirichletUnitTheorem IsDedekindDomain
open scoped Classical

/-- The difference set of a symmetric logarithmic interval in `ℝ≥0ˣ` doubles its radius. -/
private lemma nnreal_units_exp_box_mul_inv {a : ℝ} :
    let S (r : ℝ) : Set ℝ≥0ˣ := {t : ℝ≥0ˣ | |Real.log (t.val : ℝ)| < r}
    S a * (S a)⁻¹ = S (2 * a) := by
  intro S
  ext t
  simp only [Set.mem_mul, Set.mem_inv, mem_ofPred_eq, S]
  constructor
  · rintro ⟨u, hu, v, hv, rfl⟩
    have hu_pos : (0 : ℝ) < (u.val : ℝ) := NNReal.coe_pos.mpr (Units.zero_lt u)
    have hv_pos : (0 : ℝ) < (v.val : ℝ) := NNReal.coe_pos.mpr (Units.zero_lt v)
    simp only [Units.val_mul, NNReal.coe_mul, Units.val_inv_eq_inv_val, NNReal.coe_inv] at hv ⊢
    rw [Real.log_mul hu_pos.ne' hv_pos.ne']
    rw [Real.log_inv, abs_neg] at hv
    calc |Real.log (u.val : ℝ) + Real.log (v.val : ℝ)|
        ≤ |Real.log (u.val : ℝ)| + |Real.log (v.val : ℝ)| := abs_add_le _ _
      _ < a + a := add_lt_add hu hv
      _ = 2 * a := by ring
  · intro ht
    let s : ℝ := Real.log (t.val : ℝ) / 2
    let u : ℝ≥0ˣ := Units.mk0 (Real.exp s).toNNReal
      (Real.toNNReal_eq_zero.not.mpr (not_le_of_gt (Real.exp_pos s)))
    have ht_pos : (0 : ℝ) < (t.val : ℝ) := NNReal.coe_pos.mpr (Units.zero_lt t)
    have hu_val : (u.val : ℝ) = Real.exp s := Real.coe_toNNReal _ (Real.exp_pos s).le
    have hs : |s| < a := by
      dsimp only [s]
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), div_lt_iff₀ (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hu_mem : |Real.log (u.val : ℝ)| < a := by
      rw [hu_val, Real.log_exp]
      exact hs
    refine ⟨u, hu_mem, u, ?_, ?_⟩
    · simp only [Units.val_inv_eq_inv_val, NNReal.coe_inv, Real.log_inv, abs_neg]
      exact hu_mem
    · apply Units.ext
      apply NNReal.eq
      simp only [Units.val_mul, NNReal.coe_mul, hu_val]
      rw [← Real.exp_add, show s + s = Real.log (t.val : ℝ) by dsimp [s]; ring,
        Real.exp_log ht_pos]

/-- Doubling the logarithmic radius in `ℝ≥0ˣ` doubles its `dt/t` Haar measure. -/
private lemma positiveRealHaar_log_box_doubling {a : ℝ} :
    positiveRealHaar {t : ℝ≥0ˣ | |Real.log (t.val : ℝ)| < 2 * a} =
      2 * positiveRealHaar {t : ℝ≥0ˣ | |Real.log (t.val : ℝ)| < a} := by
  have heq (r : ℝ) : {t : ℝ≥0ˣ | |Real.log (t.val : ℝ)| < r} =
      {t : ℝ≥0ˣ | (t.val : ℝ) ∈ Ioo (Real.exp (-r)) (Real.exp r)} := by
    ext t
    have ht : (0 : ℝ) < (t.val : ℝ) := NNReal.coe_pos.mpr (Units.zero_lt t)
    simp only [mem_ofPred_eq, abs_lt, mem_Ioo, Real.lt_log_iff_exp_lt ht, Real.log_lt_iff_lt_exp ht]
  rw [heq (2 * a), heq a, positiveRealHaar_Ioo_exp, positiveRealHaar_Ioo_exp]
  rw [show 2 * a - -(2 * a) = 2 * (a - -a) by ring,
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]

/-- The difference set of an open arc on the circle of half-width `a < π/2` has half-width `2a`. -/
private lemma circle_arc_mul_inv {a : ℝ} (ha : 0 < a) (h2a : 2 * a < Real.pi) :
    let S (r : ℝ) : Set Circle := {u : Circle | |(u : ℂ).arg| < r}
    S a * (S a)⁻¹ = S (2 * a) := by
  intro S
  have haπ : a < Real.pi := by linarith
  ext u
  simp only [Set.mem_mul, Set.mem_inv, mem_ofPred_eq, S]
  constructor
  · rintro ⟨u₁, hu₁, u₂, hu₂, rfl⟩
    have hu₂' : |(u₂ : ℂ).arg| < a := by
      have harg : ((u₂⁻¹ : Circle) : ℂ).arg = -(u₂ : ℂ).arg := by
        have hlt : (u₂ : ℂ).arg ≠ Real.pi := by
          intro hpi
          have h2 : ((u₂⁻¹ : Circle) : ℂ).arg = Real.pi := by
            rw [Circle.coe_inv_eq_conj, Complex.arg_conj, ite_eq_left hpi]
          rw [h2, abs_of_pos Real.pi_pos] at hu₂
          linarith
        rw [Circle.coe_inv_eq_conj, Complex.arg_conj]
        exact ite_eq_right hlt
      rwa [harg, abs_neg] at hu₂
    have hmul : u₁ * u₂ = Circle.exp ((u₁ : ℂ).arg + (u₂ : ℂ).arg) := by
      rw [Circle.exp_add, Circle.exp_arg, Circle.exp_arg]
    rw [hmul]
    have hsum : |(u₁ : ℂ).arg + (u₂ : ℂ).arg| < 2 * a := by
      calc |(u₁ : ℂ).arg + (u₂ : ℂ).arg| ≤ |(u₁ : ℂ).arg| + |(u₂ : ℂ).arg| := abs_add_le _ _
        _ < a + a := add_lt_add hu₁ hu₂'
        _ = 2 * a := by ring
    have hsumπ : |(u₁ : ℂ).arg + (u₂ : ℂ).arg| < Real.pi := hsum.trans h2a
    rw [Circle.arg_exp (neg_lt_of_abs_lt hsumπ) (lt_of_abs_lt hsumπ).le]
    exact hsum
  · intro hu
    let θ : ℝ := (u : ℂ).arg / 2
    have hθ : |θ| < a := by
      dsimp only [θ]
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), div_lt_iff₀ (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hθπ : |θ| < Real.pi := hθ.trans haπ
    refine ⟨Circle.exp θ, ?_, Circle.exp θ, ?_, ?_⟩
    · rw [Circle.arg_exp (neg_lt_of_abs_lt hθπ) (lt_of_abs_lt hθπ).le]
      exact hθ
    · rw [← Circle.exp_neg, Circle.arg_exp (by linarith [(abs_lt.mp hθπ).2])
        (by linarith [(abs_lt.mp hθπ).1]), abs_neg]
      exact hθ
    · rw [← Circle.exp_add, show θ + θ = (u : ℂ).arg by dsimp [θ]; ring, Circle.exp_arg]

/-- Haar measure on the circle assigns zero mass to the identity singleton. -/
private lemma circle_haar_singleton_one :
    letI : MeasurableSpace Circle := borel Circle
    letI : BorelSpace Circle := ⟨rfl⟩
    ∀ (μC : Measure Circle) [μC.IsHaarMeasure], μC ({1} : Set Circle) = 0 := by
  let : MeasurableSpace Circle := borel Circle
  let : BorelSpace Circle := ⟨rfl⟩
  intro μC _
  by_contra hne
  let f : ℕ → Circle := fun n ↦ Circle.exp (1 / ((n : ℝ) + 1))
  have hf_arg (n : ℕ) : ((f n : Circle) : ℂ).arg = 1 / ((n : ℝ) + 1) := by
    have h1 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have h2 : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    exact Circle.arg_exp (by linarith [Real.pi_pos]) (by linarith [Real.pi_gt_three])
  have hf_inj : Injective f := by
    intro m n hmn
    have h1 : (1 : ℝ) / ((m : ℝ) + 1) = 1 / ((n : ℝ) + 1) := by
      rw [← hf_arg m, ← hf_arg n, hmn]
    have h2 : (m : ℝ) + 1 = (n : ℝ) + 1 := by
      simpa using congrArg Inv.inv h1
    exact_mod_cast add_right_cancel h2
  have hdisj : Pairwise (Disjoint on fun n : ℕ ↦ ({f n} : Set Circle)) := by
    intro m n hmn
    exact Set.disjoint_singleton.mpr (hf_inj.ne hmn)
  have hsingle (n : ℕ) : μC ({f n} : Set Circle) = μC ({1} : Set Circle) := by
    have heq : ({f n} : Set Circle) = (fun x : Circle ↦ (f n)⁻¹ * x) ⁻¹' ({1} : Set Circle) := by
      ext x; simp
    rw [heq, measure_preimage_mul]
  have htop : (∑' _ : ℕ, μC ({1} : Set Circle)) = ∞ :=
    ENNReal.tsum_const_eq_top_of_ne_zero hne
  have hle : (∑' n : ℕ, μC ({f n} : Set Circle)) ≤ μC univ := by
    rw [← measure_iUnion hdisj fun n ↦ measurableSet_singleton _]
    exact measure_mono (subset_univ _)
  simp_rw [hsingle] at hle
  rw [htop] at hle
  exact (isCompact_univ.measure_lt_top (μ := μC)).not_ge hle

/-- Doubling an open circle arc of half-width `a < π/2` doubles its Haar measure. -/
private lemma circle_haar_arc_doubling :
    letI : MeasurableSpace Circle := borel Circle
    letI : BorelSpace Circle := ⟨rfl⟩
    ∀ (μC : Measure Circle) [μC.IsHaarMeasure] {a : ℝ}, 0 < a → 2 * a < Real.pi →
      μC {u : Circle | |(u : ℂ).arg| < 2 * a} =
        2 * μC {u : Circle | |(u : ℂ).arg| < a} := by
  let : MeasurableSpace Circle := borel Circle
  let : BorelSpace Circle := ⟨rfl⟩
  intro μC _ a ha h2a
  let S : Set Circle := {u : Circle | |(u : ℂ).arg| < a}
  let L : Set Circle := (fun x : Circle ↦ Circle.exp a * x) ⁻¹' S
  let R : Set Circle := (fun x : Circle ↦ Circle.exp (-a) * x) ⁻¹' S
  have hL : L = {u : Circle | (u : ℂ).arg ∈ Ioo (-2 * a) 0} := by
    ext u
    simp only [L, S, mem_preimage, mem_ofPred_eq, mem_Ioo]
    constructor
    · intro hu
      have heq : u = Circle.exp (-a) * (Circle.exp a * u) := by
        rw [← mul_assoc, ← Circle.exp_add, neg_add_cancel, Circle.exp_zero, one_mul]
      have hsum : |-a + ((Circle.exp a * u : Circle) : ℂ).arg| < Real.pi := by
        rw [abs_lt]
        have := abs_lt.mp hu
        constructor <;> linarith
      have huarg : (u : ℂ).arg = -a + ((Circle.exp a * u : Circle) : ℂ).arg := by
        conv_lhs => rw [heq, ← Circle.exp_arg (Circle.exp a * u), ← Circle.exp_add]
        exact Circle.arg_exp (neg_lt_of_abs_lt hsum) (lt_of_abs_lt hsum).le
      rw [huarg]
      have := abs_lt.mp hu
      constructor <;> linarith
    · intro hu
      have hmul : Circle.exp a * u = Circle.exp (a + (u : ℂ).arg) := by
        rw [Circle.exp_add, Circle.exp_arg]
      rw [hmul, Circle.arg_exp (by linarith [hu.1]) (by linarith [hu.2]), abs_lt]
      constructor <;> linarith [hu.1, hu.2]
  have hR : R = {u : Circle | (u : ℂ).arg ∈ Ioo 0 (2 * a)} := by
    ext u
    simp only [R, S, mem_preimage, mem_ofPred_eq, mem_Ioo]
    constructor
    · intro hu
      have heq : u = Circle.exp a * (Circle.exp (-a) * u) := by
        rw [← mul_assoc, ← Circle.exp_add, add_neg_cancel, Circle.exp_zero, one_mul]
      have hsum : |a + ((Circle.exp (-a) * u : Circle) : ℂ).arg| < Real.pi := by
        rw [abs_lt]
        have := abs_lt.mp hu
        constructor <;> linarith
      have huarg : (u : ℂ).arg = a + ((Circle.exp (-a) * u : Circle) : ℂ).arg := by
        conv_lhs => rw [heq, ← Circle.exp_arg (Circle.exp (-a) * u), ← Circle.exp_add]
        exact Circle.arg_exp (neg_lt_of_abs_lt hsum) (lt_of_abs_lt hsum).le
      rw [huarg]
      have := abs_lt.mp hu
      constructor <;> linarith
    · intro hu
      have hmul : Circle.exp (-a) * u = Circle.exp (-a + (u : ℂ).arg) := by
        rw [Circle.exp_add, Circle.exp_arg]
      rw [hmul, Circle.arg_exp (by linarith [hu.1]) (by linarith [hu.2]), abs_lt]
      constructor <;> linarith [hu.1, hu.2]
  have hunion : {u : Circle | |(u : ℂ).arg| < 2 * a} = L ∪ R ∪ {1} := by
    rw [hL, hR]
    ext u
    simp only [mem_union, mem_ofPred_eq, mem_Ioo, mem_singleton_iff, abs_lt]
    constructor
    · intro hu
      rcases lt_trichotomy (u : ℂ).arg 0 with h | h | h
      · exact Or.inl (Or.inl ⟨by linarith [hu.1], h⟩)
      · exact Or.inr (by rw [← Circle.exp_arg u, h, Circle.exp_zero])
      · exact Or.inl (Or.inr ⟨h, hu.2⟩)
    · rintro ((⟨h1, h2⟩ | ⟨h1, h2⟩) | rfl)
      · constructor <;> linarith
      · constructor <;> linarith
      · simp [ha]
  have hdisjLR : Disjoint L R := by
    rw [hL, hR, Set.disjoint_left]
    intro u h1 h2
    linarith [h1.2, h2.1]
  have hdisj1 : Disjoint (L ∪ R) {1} := by
    rw [hL, hR, Set.disjoint_singleton_right]
    rintro (h | h) <;> simp at h
  have hR_meas : MeasurableSet R := by
    rw [hR]
    have hopen : IsOpen {u : Circle | (u : ℂ).arg ∈ Ioo 0 (2 * a)} := by
      have : {u : Circle | (u : ℂ).arg ∈ Ioo 0 (2 * a)} =
          (fun u : Circle ↦ (u : ℂ)) ⁻¹' (Complex.slitPlane ∩ Complex.arg ⁻¹' Ioo 0 (2 * a)) := by
        ext u
        simp only [mem_ofPred_eq, mem_preimage, mem_inter_iff, Complex.mem_slitPlane_iff_arg,
          mem_Ioo]
        exact ⟨fun hu ↦ ⟨⟨(hu.2.trans h2a).ne, Circle.coe_ne_zero u⟩, hu⟩, fun hu ↦ hu.2⟩
      rw [this]
      exact (Complex.continuousOn_arg.isOpen_inter_preimage Complex.isOpen_slitPlane
        isOpen_Ioo).preimage continuous_subtype_val
    exact hopen.measurableSet
  rw [hunion, measure_union hdisj1 (measurableSet_singleton 1),
    measure_union hdisjLR hR_meas, circle_haar_singleton_one μC, add_zero]
  have hμL : μC L = μC S := measure_preimage_mul μC _ S
  have hμR : μC R = μC S := measure_preimage_mul μC _ S
  rw [hμL, hμR, two_mul]

/-- The mixed-space ring isomorphism on infinite adeles is continuous. -/
private lemma ringEquiv_mixedSpace_continuous (F : Type*) [Field F] [NumberField F] :
    Continuous (InfiniteAdeleRing.ringEquiv_mixedSpace F) :=
  (continuous_pi fun v ↦ (isometry_extensionEmbeddingOfIsReal v.2).continuous.comp
    (continuous_apply v.1)).prodMk
    (continuous_pi fun v ↦ (isometry_extensionEmbedding v.1).continuous.comp (continuous_apply v.1))

/-- The inverse of the mixed-space ring isomorphism on infinite adeles is continuous. -/
private lemma ringEquiv_mixedSpace_symm_continuous (F : Type*) [Field F] [NumberField F] :
    Continuous (InfiniteAdeleRing.ringEquiv_mixedSpace F).symm := by
  let m := InfiniteAdeleRing.ringEquiv_mixedSpace F
  refine continuous_pi fun v ↦ ?_
  by_cases hv : v.IsReal
  · refine (isometry_extensionEmbeddingOfIsReal hv).isEmbedding.continuous_iff.mpr ?_
    change Continuous (fun z : mixedEmbedding.mixedSpace F ↦
      extensionEmbeddingOfIsReal hv (m.symm z v))
    have heq : (fun z : mixedEmbedding.mixedSpace F ↦
        extensionEmbeddingOfIsReal hv (m.symm z v)) =
        fun z ↦ z.1 (⟨v, hv⟩ : {w : InfinitePlace F // w.IsReal}) := by
      funext z
      exact congrFun (congrArg Prod.fst (m.apply_symm_apply z)) ⟨v, hv⟩
    rw [heq]
    exact (continuous_apply (⟨v, hv⟩ : {w : InfinitePlace F // w.IsReal})).comp continuous_fst
  · have hvc : v.IsComplex := InfinitePlace.not_isReal_iff_isComplex.mp hv
    refine (isometry_extensionEmbedding v).isEmbedding.continuous_iff.mpr ?_
    change Continuous (fun z : mixedEmbedding.mixedSpace F ↦
      extensionEmbedding v (m.symm z v))
    have heq : (fun z : mixedEmbedding.mixedSpace F ↦
        extensionEmbedding v (m.symm z v)) =
        fun z ↦ z.2 (⟨v, hvc⟩ : {w : InfinitePlace F // w.IsComplex}) := by
      funext z
      exact congrFun (congrArg Prod.snd (m.apply_symm_apply z)) ⟨v, hvc⟩
    rw [heq]
    exact (continuous_apply (⟨v, hvc⟩ : {w : InfinitePlace F // w.IsComplex})).comp continuous_snd

private lemma rootsOfUnity_two_real_abs (s : rootsOfUnity 2 ℝ) : |(s.val.val : ℝ)| = 1 := by
  have hsq : (s.val.val : ℝ) ^ 2 = 1 := by
    have h1 : s.val ^ 2 = 1 := (mem_rootsOfUnity 2 s.val).mp s.property
    simpa [Units.val_pow_eq_pow_val] using congrArg Units.val h1
  rcases sq_eq_one_iff.mp hsq with h | h <;> simp [h]

private lemma finite_rootsOfUnity_two_real : Finite (rootsOfUnity 2 ℝ) := by
  refine Finite.of_injective (fun s : rootsOfUnity 2 ℝ ↦ (⟨s.val.val, by
    have h1 : s.val ^ 2 = 1 := (mem_rootsOfUnity 2 s.val).mp s.property
    have hsq : s.val.val ^ 2 = 1 := by simpa [Units.val_pow_eq_pow_val] using congrArg Units.val h1
    rcases sq_eq_one_iff.mp hsq with h | h <;> simp [h]⟩ : ({(1 : ℝ), -1} : Set ℝ))) ?_
  intro x y hxy
  exact Subtype.ext (Units.ext (congrArg Subtype.val hxy))

/-- Extend regulator basis coordinates to the trace-zero hyperplane over all infinite places. -/
private def infiniteIdeleLogExtend (F : Type*) [Field F] [NumberField F]
    (b : @Module.Basis (Fin (Units.rank F)) ℤ (Additive ((𝓞 F)ˣ ⧸ Units.torsion F))
      _ _ (AddCommGroup.toIntModule _))
    (t : Fin (Units.rank F) → ℝ) (v : InfinitePlace F) : ℝ :=
  let B := (b.map (Units.logEmbeddingEquiv F)).ofZLatticeBasis ℝ (Units.unitLattice F)
  let yOmit : logSpace F := ∑ i, t i • B i
  if hv : v = w₀ then -∑ w, yOmit w else yOmit ⟨v, hv⟩

private lemma infiniteIdeleLogExtend_sum (F : Type*) [Field F] [NumberField F]
    (b : @Module.Basis (Fin (Units.rank F)) ℤ (Additive ((𝓞 F)ˣ ⧸ Units.torsion F))
      _ _ (AddCommGroup.toIntModule _)) (t : Fin (Units.rank F) → ℝ) :
    ∑ v, infiniteIdeleLogExtend F b t v = 0 := by
  rw [Fintype.sum_eq_add_sum_subtype_ne _ w₀]
  have h1 : infiniteIdeleLogExtend F b t w₀ =
      -∑ w : {w : InfinitePlace F // w ≠ w₀},
        (∑ i, t i • ((b.map (Units.logEmbeddingEquiv F)).ofZLatticeBasis ℝ (Units.unitLattice F) i)) w :=
    dite_eq_left rfl
  have h2 (w : {w : InfinitePlace F // w ≠ w₀}) :
      infiniteIdeleLogExtend F b t w.val =
        (∑ i, t i • ((b.map (Units.logEmbeddingEquiv F)).ofZLatticeBasis ℝ (Units.unitLattice F) i)) w :=
    dite_eq_right w.property
  simp [h1, h2]

private lemma infiniteIdeleLogExtend_add (F : Type*) [Field F] [NumberField F]
    (b : @Module.Basis (Fin (Units.rank F)) ℤ (Additive ((𝓞 F)ˣ ⧸ Units.torsion F))
      _ _ (AddCommGroup.toIntModule _)) (t₁ t₂ : Fin (Units.rank F) → ℝ) (v : InfinitePlace F) :
    infiniteIdeleLogExtend F b (t₁ + t₂) v =
      infiniteIdeleLogExtend F b t₁ v + infiniteIdeleLogExtend F b t₂ v := by
  dsimp only [infiniteIdeleLogExtend]
  have ho : (∑ i, (t₁ + t₂) i •
      (b.map (Units.logEmbeddingEquiv F)).ofZLatticeBasis ℝ (Units.unitLattice F) i) =
      (∑ i, t₁ i • (b.map (Units.logEmbeddingEquiv F)).ofZLatticeBasis ℝ (Units.unitLattice F) i) +
      (∑ i, t₂ i • (b.map (Units.logEmbeddingEquiv F)).ofZLatticeBasis ℝ (Units.unitLattice F) i) := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  split_ifs
  · rw [ho]; simp only [Pi.add_apply, Finset.sum_add_distrib]; ring
  · rw [ho]; rfl

private lemma infiniteIdeleLogExtend_zero (F : Type*) [Field F] [NumberField F]
    (b : @Module.Basis (Fin (Units.rank F)) ℤ (Additive ((𝓞 F)ˣ ⧸ Units.torsion F))
      _ _ (AddCommGroup.toIntModule _)) (v : InfinitePlace F) :
    infiniteIdeleLogExtend F b 0 v = 0 := by
  dsimp only [infiniteIdeleLogExtend]
  split_ifs <;> simp

private lemma infiniteIdeleLogExtend_continuous (F : Type*) [Field F] [NumberField F]
    (b : @Module.Basis (Fin (Units.rank F)) ℤ (Additive ((𝓞 F)ˣ ⧸ Units.torsion F))
      _ _ (AddCommGroup.toIntModule _)) (v : InfinitePlace F) :
    Continuous (fun t : Fin (Units.rank F) → ℝ ↦ infiniteIdeleLogExtend F b t v) := by
  dsimp only [infiniteIdeleLogExtend]
  by_cases hv : v = w₀
  · simp only [dite_eq_left hv]
    fun_prop
  · simp only [dite_eq_right hv]
    fun_prop

/-- Polar coordinates map from regulator radii, real signs, and complex phases to mixed space. -/
private def infiniteIdeleToMixed (F : Type*) [Field F] [NumberField F]
    (b : @Module.Basis (Fin (Units.rank F)) ℤ (Additive ((𝓞 F)ˣ ⧸ Units.torsion F))
      _ _ (AddCommGroup.toIntModule _))
    (p : (Fin (Units.rank F) → ℝ≥0ˣ) ×
      ({v : InfinitePlace F // v.IsReal} → rootsOfUnity 2 ℝ) ×
      ({v : InfinitePlace F // v.IsComplex} → Circle)) :
    mixedEmbedding.mixedSpace F :=
  let tLog : Fin (Units.rank F) → ℝ := fun i ↦ Real.log ((p.1 i).val : ℝ)
  (fun v ↦ (p.2.1 v).val.val * Real.exp (infiniteIdeleLogExtend F b tLog v.1 / (v.1.mult : ℝ)),
   fun v ↦ ((p.2.2 v : Circle) : ℂ) *
     (Real.exp (infiniteIdeleLogExtend F b tLog v.1 / (v.1.mult : ℝ)) : ℂ))

private lemma infiniteIdeleToMixed_mul (F : Type*) [Field F] [NumberField F]
    (b : @Module.Basis (Fin (Units.rank F)) ℤ (Additive ((𝓞 F)ˣ ⧸ Units.torsion F))
      _ _ (AddCommGroup.toIntModule _))
    (p q : (Fin (Units.rank F) → ℝ≥0ˣ) ×
      ({v : InfinitePlace F // v.IsReal} → rootsOfUnity 2 ℝ) ×
      ({v : InfinitePlace F // v.IsComplex} → Circle)) :
    infiniteIdeleToMixed F b (p * q) =
      infiniteIdeleToMixed F b p * infiniteIdeleToMixed F b q := by
  rcases p with ⟨t₁, s₁, u₁⟩
  rcases q with ⟨t₂, s₂, u₂⟩
  have htLog : (fun i ↦ Real.log (((t₁ * t₂) i).val : ℝ)) =
      (fun i ↦ Real.log ((t₁ i).val : ℝ)) + (fun i ↦ Real.log ((t₂ i).val : ℝ)) := by
    funext i
    simp only [Pi.mul_apply, Pi.add_apply, Units.val_mul, NNReal.coe_mul]
    exact Real.log_mul (NNReal.coe_pos.mpr (Units.zero_lt (t₁ i))).ne'
      (NNReal.coe_pos.mpr (Units.zero_lt (t₂ i))).ne'
  apply Prod.ext <;> funext v
  · change ((s₁ v * s₂ v : rootsOfUnity 2 ℝ) : ℝˣ).val *
      Real.exp (infiniteIdeleLogExtend F b (fun i ↦ Real.log (((t₁ * t₂) i).val : ℝ)) v.1 /
        (v.1.mult : ℝ)) = _
    rw [htLog, infiniteIdeleLogExtend_add, add_div, Real.exp_add]
    have hs : ((s₁ v * s₂ v : rootsOfUnity 2 ℝ) : ℝˣ).val = (s₁ v).val.val * (s₂ v).val.val := rfl
    rw [hs]
    change _ = (s₁ v).val.val * Real.exp _ * ((s₂ v).val.val * Real.exp _)
    ring
  · change (((u₁ v * u₂ v : Circle) : ℂ)) *
      (Real.exp (infiniteIdeleLogExtend F b (fun i ↦ Real.log (((t₁ * t₂) i).val : ℝ)) v.1 /
        (v.1.mult : ℝ)) : ℂ) = _
    rw [htLog, infiniteIdeleLogExtend_add, add_div, Real.exp_add, Complex.ofReal_mul]
    have hu : (((u₁ v * u₂ v : Circle) : ℂ)) = ((u₁ v : Circle) : ℂ) * ((u₂ v : Circle) : ℂ) := rfl
    rw [hu]
    change _ = ((u₁ v : Circle) : ℂ) * (Real.exp _ : ℂ) * (((u₂ v : Circle) : ℂ) * (Real.exp _ : ℂ))
    ring

private lemma infiniteIdeleToMixed_one (F : Type*) [Field F] [NumberField F]
    (b : @Module.Basis (Fin (Units.rank F)) ℤ (Additive ((𝓞 F)ˣ ⧸ Units.torsion F))
      _ _ (AddCommGroup.toIntModule _)) :
    infiniteIdeleToMixed F b 1 = 1 := by
  have ht0 : (fun i : Fin (Units.rank F) ↦
      Real.log ((((1 : (Fin (Units.rank F) → ℝ≥0ˣ) ×
        ({v : InfinitePlace F // v.IsReal} → rootsOfUnity 2 ℝ) ×
        ({v : InfinitePlace F // v.IsComplex} → Circle)).1 i).val) : ℝ)) = 0 := by
    funext i; simp
  apply Prod.ext <;> funext v
  · change (1 : ℝ) * Real.exp (infiniteIdeleLogExtend F b _ v.1 / (v.1.mult : ℝ)) = 1
    rw [ht0, infiniteIdeleLogExtend_zero, zero_div, Real.exp_zero, mul_one]
  · change (1 : ℂ) * (Real.exp (infiniteIdeleLogExtend F b _ v.1 / (v.1.mult : ℝ)) : ℂ) = 1
    rw [ht0, infiniteIdeleLogExtend_zero, zero_div, Real.exp_zero, Complex.ofReal_one, mul_one]

private lemma infiniteIdeleToMixed_continuous (F : Type*) [Field F] [NumberField F]
    (b : @Module.Basis (Fin (Units.rank F)) ℤ (Additive ((𝓞 F)ˣ ⧸ Units.torsion F))
      _ _ (AddCommGroup.toIntModule _)) :
    Continuous (infiniteIdeleToMixed F b) := by
  let R := {v : InfinitePlace F // v.IsReal}
  let C := {v : InfinitePlace F // v.IsComplex}
  let M := (Fin (Units.rank F) → ℝ≥0ˣ) × (R → rootsOfUnity 2 ℝ) × (C → Circle)
  have htLog_cont : Continuous (fun t : Fin (Units.rank F) → ℝ≥0ˣ ↦
      fun i ↦ Real.log ((t i).val : ℝ)) :=
    continuous_pi fun i ↦ Real.continuousOn_log.comp_continuous
      (NNReal.continuous_coe.comp (Units.continuous_val.comp (continuous_apply i)))
      (fun t ↦ (NNReal.coe_pos.mpr (Units.zero_lt (t i))).ne')
  have hr_cont (v : InfinitePlace F) : Continuous (fun p : M ↦
      Real.exp (infiniteIdeleLogExtend F b (fun i ↦ Real.log ((p.1 i).val : ℝ)) v / (v.mult : ℝ))) :=
    (Real.continuous_exp.comp
      (((infiniteIdeleLogExtend_continuous F b v).comp htLog_cont).div_const _)).comp continuous_fst
  have hfst : Continuous (fun p : M ↦ (infiniteIdeleToMixed F b p).1) := by
    refine continuous_pi fun v ↦ ?_
    have hs : Continuous (fun p : M ↦ ((p.2.1 v : rootsOfUnity 2 ℝ).val.val : ℝ)) :=
      Units.continuous_val.comp (continuous_subtype_val.comp
        ((continuous_apply v).comp (continuous_fst.comp continuous_snd)))
    exact hs.mul (hr_cont v.1)
  have hsnd : Continuous (fun p : M ↦ (infiniteIdeleToMixed F b p).2) := by
    refine continuous_pi fun v ↦ ?_
    have hu : Continuous (fun p : M ↦ ((p.2.2 v : Circle) : ℂ)) :=
      continuous_subtype_val.comp ((continuous_apply v).comp
        (continuous_snd.comp continuous_snd))
    exact hu.mul (Complex.continuous_ofReal.comp (hr_cont v.1))
  exact hfst.prodMk hsnd

/-- Global polar-coordinate splitting of the norm-one archimedean ideles. -/
private lemma infiniteIdeleNormOneEquiv_exists (F : Type*) [Field F] [NumberField F]
    (b : @Module.Basis (Fin (Units.rank F)) ℤ (Additive ((𝓞 F)ˣ ⧸ Units.torsion F))
      _ _ (AddCommGroup.toIntModule _)) :
    let R := {v : InfinitePlace F // v.IsReal}
    let C := {v : InfinitePlace F // v.IsComplex}
    let M := (Fin (Units.rank F) → ℝ≥0ˣ) × (R → rootsOfUnity 2 ℝ) × (C → Circle)
    ∃ Ψ : M ≃ₜ* MonoidHom.ker (infiniteIdeleNorm F),
      ∀ (p : M),
        (∀ v : InfinitePlace F, infiniteIdeleLog F (Ψ p).val v =
          infiniteIdeleLogExtend F b (fun i ↦ Real.log ((p.1 i).val : ℝ)) v) ∧
        (∀ v : R, extensionEmbeddingOfIsReal v.2 ((Ψ p).val.val v.1) =
          (p.2.1 v).val.val * Real.exp (infiniteIdeleLogExtend F b
            (fun i ↦ Real.log ((p.1 i).val : ℝ)) v.1 / (v.1.mult : ℝ))) ∧
        (∀ v : C, extensionEmbedding v.1 ((Ψ p).val.val v.1) =
          ((p.2.2 v : Circle) : ℂ) * (Real.exp (infiniteIdeleLogExtend F b
            (fun i ↦ Real.log ((p.1 i).val : ℝ)) v.1 / (v.1.mult : ℝ)) : ℂ)) := by
  let Ninf := MonoidHom.ker (infiniteIdeleNorm F)
  let R := {v : InfinitePlace F // v.IsReal}
  let C := {v : InfinitePlace F // v.IsComplex}
  let M := (Fin (Units.rank F) → ℝ≥0ˣ) × (R → rootsOfUnity 2 ℝ) × (C → Circle)
  let m := InfiniteAdeleRing.ringEquiv_mixedSpace F
  let mUnits : (InfiniteAdeleRing F)ˣ ≃ₜ* (mixedEmbedding.mixedSpace F)ˣ :=
    { Units.mapEquiv m.toMulEquiv with
      continuous_toFun := (ringEquiv_mixedSpace_continuous F).units_map m.toMonoidHom
      continuous_invFun := (ringEquiv_mixedSpace_symm_continuous F).units_map m.symm.toMonoidHom }
  let B := (b.map (Units.logEmbeddingEquiv F)).ofZLatticeBasis ℝ (Units.unitLattice F)
  let toMixedUnit (p : M) : (mixedEmbedding.mixedSpace F)ˣ :=
    ⟨infiniteIdeleToMixed F b p, infiniteIdeleToMixed F b p⁻¹,
      by rw [← infiniteIdeleToMixed_mul, mul_inv_cancel, infiniteIdeleToMixed_one],
      by rw [← infiniteIdeleToMixed_mul, inv_mul_cancel, infiniteIdeleToMixed_one]⟩
  have hlog_toInf (p : M) (v : InfinitePlace F) :
      infiniteIdeleLog F (mUnits.symm (toMixedUnit p)) v =
        infiniteIdeleLogExtend F b (fun i ↦ Real.log ((p.1 i).val : ℝ)) v := by
    have ha : m (mUnits.symm (toMixedUnit p)).val = infiniteIdeleToMixed F b p :=
      congrArg Units.val (mUnits.apply_symm_apply (toMixedUnit p))
    unfold infiniteIdeleLog
    by_cases hv : v.IsReal
    · have hnorm : ‖(mUnits.symm (toMixedUnit p)).val v‖ =
          Real.exp (infiniteIdeleLogExtend F b (fun i ↦ Real.log ((p.1 i).val : ℝ)) v / (v.mult : ℝ)) := by
        have h1 := ((isometry_extensionEmbeddingOfIsReal hv).norm_map_of_map_zero (map_zero _)
          ((mUnits.symm (toMixedUnit p)).val v)).symm
        have h2 : extensionEmbeddingOfIsReal hv ((mUnits.symm (toMixedUnit p)).val v) =
            (p.2.1 ⟨v, hv⟩).val.val *
              Real.exp (infiniteIdeleLogExtend F b (fun i ↦ Real.log ((p.1 i).val : ℝ)) v / (v.mult : ℝ)) :=
          congrFun (congrArg Prod.fst ha) ⟨v, hv⟩
        rw [h1, h2, Real.norm_eq_abs, abs_mul, rootsOfUnity_two_real_abs, one_mul,
          abs_of_pos (Real.exp_pos _)]
      rw [hnorm, Real.log_exp, mul_div_cancel₀ _ v.mult_coe_ne_zero]
    · have hvc : v.IsComplex := InfinitePlace.not_isReal_iff_isComplex.mp hv
      have hnorm : ‖(mUnits.symm (toMixedUnit p)).val v‖ =
          Real.exp (infiniteIdeleLogExtend F b (fun i ↦ Real.log ((p.1 i).val : ℝ)) v / (v.mult : ℝ)) := by
        have h1 := ((isometry_extensionEmbedding v).norm_map_of_map_zero (map_zero _)
          ((mUnits.symm (toMixedUnit p)).val v)).symm
        have h2 : extensionEmbedding v ((mUnits.symm (toMixedUnit p)).val v) =
            ((p.2.2 ⟨v, hvc⟩ : Circle) : ℂ) *
              (Real.exp (infiniteIdeleLogExtend F b (fun i ↦ Real.log ((p.1 i).val : ℝ)) v / (v.mult : ℝ)) : ℂ) :=
          congrFun (congrArg Prod.snd ha) ⟨v, hvc⟩
        rw [h1, h2, norm_mul, Circle.norm_coe, one_mul, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      rw [hnorm, Real.log_exp, mul_div_cancel₀ _ v.mult_coe_ne_zero]
  have hnorm_toInf (p : M) : infiniteIdeleNorm F (mUnits.symm (toMixedUnit p)) = 1 := by
    apply Units.ext
    apply NNReal.coe_injective
    have hexp : ((infiniteIdeleNorm F (mUnits.symm (toMixedUnit p))).val : ℝ) =
        Real.exp (∑ v, infiniteIdeleLog F (mUnits.symm (toMixedUnit p)) v) := by
      simp only [infiniteIdeleNorm, MonoidHom.finsetProd_apply, Units.coe_prod, MonoidHom.pow_apply,
        NNReal.coe_prod]
      change (∏ v : InfinitePlace F, ‖(mUnits.symm (toMixedUnit p)).val v‖ ^ v.mult) = _
      rw [Real.exp_sum]
      refine Finset.prod_congr rfl fun v _ ↦ ?_
      have hne : (mUnits.symm (toMixedUnit p)).val v ≠ 0 :=
        (Units.map (Pi.evalRingHom InfinitePlace.Completion v).toMonoidHom
          (mUnits.symm (toMixedUnit p))).ne_zero
      rw [infiniteIdeleLog, Real.exp_nat_mul, Real.exp_log (norm_pos_iff.mpr hne)]
    rw [hexp]
    simp_rw [hlog_toInf p]
    rw [infiniteIdeleLogExtend_sum, Real.exp_zero]
    rfl
  let toN (p : M) : Ninf := ⟨mUnits.symm (toMixedUnit p), hnorm_toInf p⟩
  have htoMixedUnit_cont : Continuous toMixedUnit := by
    rw [Units.continuous_iff]
    exact ⟨infiniteIdeleToMixed_continuous F b,
      (infiniteIdeleToMixed_continuous F b).comp continuous_inv⟩
  have htoN_cont : Continuous toN := (mUnits.symm.continuous.comp htoMixedUnit_cont).subtype_mk _
  let fromN (g : Ninf) : M :=
    let t := B.equivFun (fun w : {w : InfinitePlace F // w ≠ w₀} ↦ infiniteIdeleLog F g.val w.val)
    let z := m g.val.val
    (fun i ↦ Units.mk0 (Real.exp (t i)).toNNReal
        (Real.toNNReal_eq_zero.not.mpr (not_le_of_gt (Real.exp_pos _))),
     fun v : R ↦ ⟨Units.mk0 (z.1 v / |z.1 v|) (div_ne_zero
        (((isometry_extensionEmbeddingOfIsReal v.2).injective.ne_iff' (map_zero _)).mpr
          (Units.map (Pi.evalRingHom InfinitePlace.Completion v.1).toMonoidHom g.val).ne_zero)
        (abs_ne_zero.mpr (((isometry_extensionEmbeddingOfIsReal v.2).injective.ne_iff' (map_zero _)).mpr
          (Units.map (Pi.evalRingHom InfinitePlace.Completion v.1).toMonoidHom g.val).ne_zero))), by
        rw [mem_rootsOfUnity]
        apply Units.ext
        simp only [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one, div_pow, sq_abs]
        have hne : z.1 v ≠ 0 :=
          ((isometry_extensionEmbeddingOfIsReal v.2).injective.ne_iff' (map_zero _)).mpr
            (Units.map (Pi.evalRingHom InfinitePlace.Completion v.1).toMonoidHom g.val).ne_zero
        exact div_self (pow_ne_zero 2 hne)⟩,
     fun v : C ↦ ⟨z.2 v / (‖z.2 v‖ : ℂ), by
        change z.2 v / (‖z.2 v‖ : ℂ) ∈ Metric.sphere (0 : ℂ) 1
        rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (norm_nonneg _)]
        have hne : z.2 v ≠ 0 :=
          ((isometry_extensionEmbedding v.1).injective.ne_iff' (map_zero _)).mpr
            (Units.map (Pi.evalRingHom InfinitePlace.Completion v.1).toMonoidHom g.val).ne_zero
        exact div_self (norm_ne_zero_iff.mpr hne)⟩)
  have hfromN_cont : Continuous fromN := by
    have ht_cont : Continuous (fun g : Ninf ↦
        B.equivFun (fun w : {w : InfinitePlace F // w ≠ w₀} ↦ infiniteIdeleLog F g.val w.val)) :=
      B.equivFun.toLinearMap.continuous_of_finiteDimensional.comp (continuous_pi fun w ↦
        (continuous_apply w.val).comp ((infiniteIdeleLog_continuous F).comp continuous_subtype_val))
    have hz_cont : Continuous (fun g : Ninf ↦ m g.val.val) :=
      (ringEquiv_mixedSpace_continuous F).comp (Units.continuous_val.comp continuous_subtype_val)
    have h1 : Continuous (fun g : Ninf ↦ (fromN g).1) :=
      continuous_pi fun i ↦ Units.isEmbedding_val₀.continuous_iff.mpr
        (show Continuous (fun g : Ninf ↦ (Real.exp (B.equivFun
            (fun w : {w : InfinitePlace F // w ≠ w₀} ↦ infiniteIdeleLog F g.val w.val) i)).toNNReal)
          from continuous_real_toNNReal.comp (Real.continuous_exp.comp
            ((continuous_apply i).comp ht_cont)))
    have h2 : Continuous (fun g : Ninf ↦ (fromN g).2.1) :=
      continuous_pi fun v ↦ Continuous.subtype_mk (Units.isEmbedding_val₀.continuous_iff.mpr (by
        have hz1 : Continuous (fun g : Ninf ↦ (m g.val.val).1 v) :=
          (continuous_apply v).comp (continuous_fst.comp hz_cont)
        exact hz1.div hz1.abs fun g ↦ abs_ne_zero.mpr
          (((isometry_extensionEmbeddingOfIsReal v.2).injective.ne_iff' (map_zero _)).mpr
            (Units.map (Pi.evalRingHom InfinitePlace.Completion v.1).toMonoidHom g.val).ne_zero))) _
    have h3 : Continuous (fun g : Ninf ↦ (fromN g).2.2) :=
      continuous_pi fun v ↦ Continuous.subtype_mk (by
        have hz2 : Continuous (fun g : Ninf ↦ (m g.val.val).2 v) :=
          (continuous_apply v).comp (continuous_snd.comp hz_cont)
        exact hz2.div (Complex.continuous_ofReal.comp hz2.norm) fun g ↦
          Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr
            (((isometry_extensionEmbedding v.1).injective.ne_iff' (map_zero _)).mpr
              (Units.map (Pi.evalRingHom InfinitePlace.Completion v.1).toMonoidHom g.val).ne_zero))) _
    exact h1.prodMk (h2.prodMk h3)
  refine ⟨{
    toFun := toN
    invFun := fromN
    left_inv := by
      rintro ⟨t, s, u⟩
      have h1 : (fromN (toN (t, s, u))).1 = t := by
        funext i
        apply Units.ext
        apply NNReal.coe_injective
        have heq : (fun w : {w : InfinitePlace F // w ≠ w₀} ↦
            infiniteIdeleLog F (toN (t, s, u)).val w.val) =
            ∑ j, Real.log ((t j).val : ℝ) • B j := by
          funext w
          exact (hlog_toInf (t, s, u) w.val).trans (dite_eq_right w.property)
        have hB_t : B.equivFun (∑ j, Real.log ((t j).val : ℝ) • B j) i =
            Real.log ((t i).val : ℝ) := by
          simp [map_sum, map_smul, Finsupp.single_apply]
        change ((Real.exp (B.equivFun _ i)).toNNReal : ℝ) = ((t i).val : ℝ)
        rw [heq, hB_t, Real.coe_toNNReal _ (Real.exp_pos _).le,
          Real.exp_log (NNReal.coe_pos.mpr (Units.zero_lt (t i)))]
      have ha : m (toN (t, s, u)).val.val = infiniteIdeleToMixed F b (t, s, u) :=
        congrArg Units.val (mUnits.apply_symm_apply (toMixedUnit (t, s, u)))
      have h2 : (fromN (toN (t, s, u))).2.1 = s := by
        funext v
        apply Subtype.ext; apply Units.ext
        change (m (toN (t, s, u)).val.val).1 v / |(m (toN (t, s, u)).val.val).1 v| = (s v).val.val
        rw [ha]
        change (s v).val.val * Real.exp _ / |(s v).val.val * Real.exp _| = (s v).val.val
        rw [abs_mul, rootsOfUnity_two_real_abs, one_mul, abs_of_pos (Real.exp_pos _),
          mul_div_cancel_right₀ _ (Real.exp_pos _).ne']
      have h3 : (fromN (toN (t, s, u))).2.2 = u := by
        funext v
        apply Subtype.ext
        change (m (toN (t, s, u)).val.val).2 v / (‖(m (toN (t, s, u)).val.val).2 v‖ : ℂ) =
          ((u v : Circle) : ℂ)
        rw [ha]
        change ((u v : Circle) : ℂ) * (Real.exp _ : ℂ) /
          (‖((u v : Circle) : ℂ) * (Real.exp _ : ℂ)‖ : ℂ) = ((u v : Circle) : ℂ)
        rw [norm_mul, Circle.norm_coe, one_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (Real.exp_pos _),
          mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')]
      exact Prod.ext h1 (Prod.ext h2 h3)
    right_inv := by
      intro g
      apply Subtype.ext; apply Units.ext; apply m.injective
      have ha : m (toN (fromN g)).val.val = infiniteIdeleToMixed F b (fromN g) :=
        congrArg Units.val (mUnits.apply_symm_apply (toMixedUnit (fromN g)))
      rw [ha]
      have htLog (i : Fin (Units.rank F)) : Real.log (((fromN g).1 i).val : ℝ) =
          B.equivFun (fun w : {w : InfinitePlace F // w ≠ w₀} ↦ infiniteIdeleLog F g.val w.val) i := by
        change Real.log ((Real.exp _).toNNReal : ℝ) = _
        rw [Real.coe_toNNReal _ (Real.exp_pos _).le, Real.log_exp]
      have hyOmit : (∑ i, Real.log (((fromN g).1 i).val : ℝ) • B i) =
          fun w : {w : InfinitePlace F // w ≠ w₀} ↦ infiniteIdeleLog F g.val w.val := by
        simp_rw [htLog]
        exact B.sum_equivFun _
      have hyFull (v : InfinitePlace F) :
          infiniteIdeleLogExtend F b (fun i ↦ Real.log (((fromN g).1 i).val : ℝ)) v =
            infiniteIdeleLog F g.val v := by
        dsimp only [infiniteIdeleLogExtend]
        split_ifs with hv
        · subst hv
          rw [hyOmit]
          have hsum := infiniteIdeleLog_sum_zero F g
          rw [Fintype.sum_eq_add_sum_subtype_ne _ w₀] at hsum
          linarith
        · exact congrFun hyOmit ⟨v, hv⟩
      have hrVal (v : InfinitePlace F) :
          Real.exp (infiniteIdeleLogExtend F b (fun i ↦ Real.log (((fromN g).1 i).val : ℝ)) v /
            (v.mult : ℝ)) = ‖g.val.val v‖ := by
        rw [hyFull v, infiniteIdeleLog, mul_div_cancel_left₀ _ v.mult_coe_ne_zero]
        have hne : g.val.val v ≠ 0 :=
          (Units.map (Pi.evalRingHom InfinitePlace.Completion v).toMonoidHom g.val).ne_zero
        exact Real.exp_log (norm_pos_iff.mpr hne)
      apply Prod.ext <;> funext v
      · change (m g.val.val).1 v / |(m g.val.val).1 v| * Real.exp _ = (m g.val.val).1 v
        rw [hrVal v.1]
        have hnorm : ‖g.val.val v.1‖ = |(m g.val.val).1 v| := by
          have := ((isometry_extensionEmbeddingOfIsReal v.2).norm_map_of_map_zero (map_zero _)
            (g.val.val v.1)).symm
          simpa [m, Real.norm_eq_abs] using this
        rw [hnorm, div_mul_cancel₀]
        exact abs_ne_zero.mpr
          (((isometry_extensionEmbeddingOfIsReal v.2).injective.ne_iff' (map_zero _)).mpr
            (Units.map (Pi.evalRingHom InfinitePlace.Completion v.1).toMonoidHom g.val).ne_zero)
      · change (m g.val.val).2 v / (‖(m g.val.val).2 v‖ : ℂ) * (Real.exp _ : ℂ) = (m g.val.val).2 v
        rw [hrVal v.1]
        have hnorm : ‖g.val.val v.1‖ = ‖(m g.val.val).2 v‖ :=
          ((isometry_extensionEmbedding v.1).norm_map_of_map_zero (map_zero _) (g.val.val v.1)).symm
        rw [hnorm, div_mul_cancel₀]
        exact Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr
          (((isometry_extensionEmbedding v.1).injective.ne_iff' (map_zero _)).mpr
            (Units.map (Pi.evalRingHom InfinitePlace.Completion v.1).toMonoidHom g.val).ne_zero))
    map_mul' := by
      intro p q
      apply Subtype.ext; apply Units.ext; apply m.injective
      change m (mUnits.symm (toMixedUnit (p * q))).val =
        m ((mUnits.symm (toMixedUnit p)).val * (mUnits.symm (toMixedUnit q)).val)
      rw [map_mul]
      have h1 (r : M) : m (mUnits.symm (toMixedUnit r)).val = infiniteIdeleToMixed F b r :=
        congrArg Units.val (mUnits.apply_symm_apply (toMixedUnit r))
      rw [h1, h1, h1, infiniteIdeleToMixed_mul]
    continuous_toFun := htoN_cont
    continuous_invFun := hfromN_cont }, fun p ↦ ?_⟩
  have ha : m (mUnits.symm (toMixedUnit p)).val = infiniteIdeleToMixed F b p :=
    congrArg Units.val (mUnits.apply_symm_apply (toMixedUnit p))
  exact ⟨hlog_toInf p, fun v ↦ congrFun (congrArg Prod.fst ha) v,
    fun v ↦ congrFun (congrArg Prod.snd ha) v⟩

/-- Doubling an archimedean box multiplies its Haar measure by two per continuous coordinate. -/
private theorem infiniteIdeleLogNeighborhood_measure_mul_inv (F : Type*) [Field F] [NumberField F]
    (b : @Module.Basis (Fin (Units.rank F)) ℤ (Additive ((𝓞 F)ˣ ⧸ Units.torsion F))
      _ _ (AddCommGroup.toIntModule _))
    [MeasurableSpace (MonoidHom.ker (infiniteIdeleNorm F))]
    [BorelSpace (MonoidHom.ker (infiniteIdeleNorm F))]
    (μ : Measure (MonoidHom.ker (infiniteIdeleNorm F))) [μ.IsHaarMeasure] (k : ℕ) :
    let U := infiniteIdeleLogNeighborhood F b
    μ (U k * (U k)⁻¹) =
      (2 : ℝ≥0∞) ^ (Units.rank F + InfinitePlace.nrComplexPlaces F) * μ (U k) := by
  let Ninf := MonoidHom.ker (infiniteIdeleNorm F)
  let R := {v : InfinitePlace F // v.IsReal}
  let C := {v : InfinitePlace F // v.IsComplex}
  let M := (Fin (Units.rank F) → ℝ≥0ˣ) × (R → rootsOfUnity 2 ℝ) × (C → Circle)
  obtain ⟨Ψ, hΨ⟩ := infiniteIdeleNormOneEquiv_exists F b
  let B := (b.map (Units.logEmbeddingEquiv F)).ofZLatticeBasis ℝ (Units.unitLattice F)
  have hB (i : Fin (Units.rank F)) : Units.logEmbeddingQuot F (b i) = B i := by
    rw [Module.Basis.ofZLatticeBasis_apply]; rfl
  let a : ℝ := 1 / (4 * (Units.torsionOrder F : ℝ) * ((k : ℝ) + 1))
  have ha : 0 < a := by
    have : (0 : ℝ) < Units.torsionOrder F := Nat.cast_pos.mpr (Units.torsionOrder_pos F)
    positivity
  have h2a : 2 * a < Real.pi := by
    have hwn : (1 : ℝ) ≤ Units.torsionOrder F := by exact_mod_cast Units.torsionOrder_pos F
    have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hden : (4 : ℝ) ≤ 4 * (Units.torsionOrder F : ℝ) * ((k : ℝ) + 1) := by nlinarith
    have hle : 2 * a ≤ 1 / 2 := by
      dsimp only [a]
      rw [mul_one_div, div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    linarith [Real.pi_gt_three]
  let BoxLog (r : ℝ) : Set (Fin (Units.rank F) → ℝ≥0ˣ) :=
    Set.pi univ fun _ ↦ {t : ℝ≥0ˣ | |Real.log (t.val : ℝ)| < r}
  let BoxAng (r : ℝ) : Set (C → Circle) :=
    Set.pi univ fun _ ↦ {u : Circle | |(u : ℂ).arg| < r}
  have hU_eq : infiniteIdeleLogNeighborhood F b k =
      Ψ '' (BoxLog a ×ˢ ({(1 : R → rootsOfUnity 2 ℝ)} ×ˢ BoxAng a)) := by
    have hpre : Ψ ⁻¹' infiniteIdeleLogNeighborhood F b k =
        BoxLog a ×ˢ ({(1 : R → rootsOfUnity 2 ℝ)} ×ˢ BoxAng a) := by
      ext ⟨t, s, u⟩
      obtain ⟨hlog, hreal_eq, hcx_eq⟩ := hΨ (t, s, u)
      simp only [mem_preimage, infiniteIdeleLogNeighborhood, mem_ofPred_eq, mem_prod,
        BoxLog, BoxAng, Set.mem_pi, mem_univ, forall_const, mem_singleton_iff]
      refine and_congr ?_ (and_congr ?_ ?_)
      · constructor
        · rintro ⟨t', ht', heq⟩ i
          have hfun : (fun w : {w : InfinitePlace F // w ≠ w₀} ↦
              infiniteIdeleLog F (Ψ (t, s, u)).val w.val) = ∑ j, t' j • B j := by
            funext w
            rw [heq w]; simp [hB]
          have hfun2 : (fun w : {w : InfinitePlace F // w ≠ w₀} ↦
              infiniteIdeleLog F (Ψ (t, s, u)).val w.val) =
              ∑ j, Real.log ((t j).val : ℝ) • B j := by
            funext w
            exact (hlog w.val).trans (dite_eq_right w.property)
          have ht_eq : Real.log ((t i).val : ℝ) = t' i := by
            have := congrFun (congrArg B.equivFun (hfun2.symm.trans hfun)) i
            simpa [map_sum, map_smul, Finsupp.single_apply] using this
          rw [ht_eq]
          exact ht' i
        · intro ht
          refine ⟨fun i ↦ Real.log ((t i).val : ℝ), ht, fun w ↦ ?_⟩
          have h1 := (hlog w.val).trans (dite_eq_right w.property)
          rw [h1]
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hB i]
      · constructor
        · intro hreal
          funext v
          have hpos := hreal v.1 v.2
          rw [hreal_eq v] at hpos
          have hs_pos : 0 < (s v).val.val := pos_of_mul_pos_left hpos (Real.exp_pos _).le
          have hsq : (s v).val.val ^ 2 = 1 := by
            have h1 : (s v).val ^ 2 = 1 := (mem_rootsOfUnity 2 (s v).val).mp (s v).property
            simpa [Units.val_pow_eq_pow_val] using congrArg Units.val h1
          apply Subtype.ext; apply Units.ext
          rcases sq_eq_one_iff.mp hsq with h | h
          · exact h
          · linarith
        · rintro rfl v hv
          rw [hreal_eq ⟨v, hv⟩]
          change 0 < (1 : ℝ) * Real.exp _
          rw [one_mul]
          exact Real.exp_pos _
      · constructor
        · intro hcx v
          have h1 := hcx v.1 v.2
          rw [hcx_eq v, mul_comm, Complex.arg_real_mul _ (Real.exp_pos _)] at h1
          exact h1
        · intro hcx v hvc
          rw [hcx_eq ⟨v, hvc⟩, mul_comm, Complex.arg_real_mul _ (Real.exp_pos _)]
          exact hcx ⟨v, hvc⟩
    rw [← hpre, Set.image_preimage_eq _ Ψ.surjective]
  let : BorelSpace ℝ≥0ˣ := borelSpace_nnreal_units
  let : SecondCountableTopology ℝ≥0ˣ := Units.isEmbedding_val₀.secondCountableTopology
  let : positiveRealHaar.IsHaarMeasure := positiveRealHaar_isHaarMeasure_of_lebesgue
  let : MeasurableSpace Circle := borel Circle
  let : BorelSpace Circle := ⟨rfl⟩
  let : Finite (rootsOfUnity 2 ℝ) := finite_rootsOfUnity_two_real
  let : Finite (R → rootsOfUnity 2 ℝ) := inferInstance
  let : DiscreteTopology (R → rootsOfUnity 2 ℝ) := Finite.instDiscreteTopology
  let : MeasurableSpace (R → rootsOfUnity 2 ℝ) := borel _
  let : BorelSpace (R → rootsOfUnity 2 ℝ) := ⟨rfl⟩
  let : LocallyCompactSpace Ninf := Ψ.symm.toHomeomorph.isOpenEmbedding.locallyCompactSpace
  let : SecondCountableTopology Ninf := Ψ.symm.toHomeomorph.isEmbedding.secondCountableTopology
  let μSign : Measure (R → rootsOfUnity 2 ℝ) := Measure.count
  let : μSign.IsHaarMeasure :=
    { lt_top_of_isCompact := fun _ h ↦ Measure.count_apply_lt_top.mpr h.finite_of_discrete
      open_pos := fun _ _ h ↦ Measure.count_ne_zero h }
  let μLog : Measure (Fin (Units.rank F) → ℝ≥0ˣ) := Measure.pi (fun _ ↦ positiveRealHaar)
  let : μLog.IsHaarMeasure := inferInstance
  let μAng : Measure (C → Circle) := Measure.pi (fun _ ↦ (Measure.haar : Measure Circle))
  let : μAng.IsHaarMeasure := inferInstance
  let μSA : Measure ((R → rootsOfUnity 2 ℝ) × (C → Circle)) := μSign.prod μAng
  let : μSA.IsHaarMeasure := Measure.prod.instIsHaarMeasure μSign μAng
  let μM : Measure M := μLog.prod μSA
  let : μM.IsHaarMeasure := Measure.prod.instIsHaarMeasure μLog μSA
  let μ₀ : Measure Ninf := μM.map Ψ
  let : μ₀.IsHaarMeasure := Ψ.isHaarMeasure_map μM
  have hemb : MeasurableEmbedding Ψ := Ψ.toHomeomorph.measurableEmbedding
  have hmap_apply (s : Set M) : μ₀ (Ψ '' s) = μM s := by
    rw [hemb.map_apply, Set.preimage_image_eq s Ψ.injective]
  have hμeq : μ = Measure.haarScalarFactor μ μ₀ • μ₀ := Measure.isMulLeftInvariant_eq_smul μ μ₀
  have hBoxLog_mul : BoxLog a * (BoxLog a)⁻¹ = BoxLog (2 * a) := by
    ext t
    simp only [BoxLog, Set.mem_mul, Set.mem_inv, Set.mem_pi, mem_univ, forall_const]
    constructor
    · rintro ⟨x, hx, y, hy, rfl⟩ i
      have hi : (x * y) i ∈ {z : ℝ≥0ˣ | |Real.log (z.val : ℝ)| < a} *
          {z : ℝ≥0ˣ | |Real.log (z.val : ℝ)| < a}⁻¹ :=
        ⟨x i, hx i, y i, hy i, rfl⟩
      rwa [nnreal_units_exp_box_mul_inv] at hi
    · intro ht
      have hex (i : Fin (Units.rank F)) :
          ∃ u v : ℝ≥0ˣ, |Real.log (u.val : ℝ)| < a ∧ |Real.log ((v⁻¹).val : ℝ)| < a ∧ u * v = t i := by
        have hi : t i ∈ {z : ℝ≥0ˣ | |Real.log (z.val : ℝ)| < a} *
            {z : ℝ≥0ˣ | |Real.log (z.val : ℝ)| < a}⁻¹ := by
          rw [nnreal_units_exp_box_mul_inv]; exact ht i
        simpa [Set.mem_mul, Set.mem_inv] using hi
      choose u v hu hv huv using hex
      exact ⟨u, hu, v, hv, funext huv⟩
  have hBoxAng_mul : BoxAng a * (BoxAng a)⁻¹ = BoxAng (2 * a) := by
    ext u
    simp only [BoxAng, Set.mem_mul, Set.mem_inv, Set.mem_pi, mem_univ, forall_const]
    constructor
    · rintro ⟨x, hx, y, hy, rfl⟩ v
      have hv : (x * y) v ∈ {z : Circle | |(z : ℂ).arg| < a} *
          {z : Circle | |(z : ℂ).arg| < a}⁻¹ :=
        ⟨x v, hx v, y v, hy v, rfl⟩
      rwa [circle_arc_mul_inv ha h2a] at hv
    · intro hu
      have hex (v : C) :
          ∃ x y : Circle, |(x : ℂ).arg| < a ∧ |((y⁻¹ : Circle) : ℂ).arg| < a ∧ x * y = u v := by
        have hv : u v ∈ {z : Circle | |(z : ℂ).arg| < a} *
            {z : Circle | |(z : ℂ).arg| < a}⁻¹ := by
          rw [circle_arc_mul_inv ha h2a]; exact hu v
        simpa [Set.mem_mul, Set.mem_inv] using hv
      choose x y hx hy hxy using hex
      exact ⟨x, hx, y, hy, funext hxy⟩
  have hLog_meas : μLog (BoxLog (2 * a)) = (2 : ℝ≥0∞) ^ (Units.rank F) * μLog (BoxLog a) := by
    simp only [μLog, BoxLog, Measure.pi_pi]
    simp_rw [positiveRealHaar_log_box_doubling]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hAng_meas : μAng (BoxAng (2 * a)) =
      (2 : ℝ≥0∞) ^ (InfinitePlace.nrComplexPlaces F) * μAng (BoxAng a) := by
    simp only [μAng, BoxAng, Measure.pi_pi]
    simp_rw [circle_haar_arc_doubling Measure.haar ha h2a]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  dsimp only
  rw [hU_eq, ← Set.image_inv, ← Set.image_mul,
    Set.inv_prod, Set.inv_prod, Set.prod_mul_prod_comm, Set.prod_mul_prod_comm,
    hBoxLog_mul, hBoxAng_mul, inv_singleton, inv_one, singleton_mul_singleton, mul_one,
    hμeq]
  simp only [Measure.coe_nnreal_smul_apply]
  rw [hmap_apply, hmap_apply, Measure.prod_prod, Measure.prod_prod,
    Measure.prod_prod, Measure.prod_prod, hLog_meas, hAng_meas, pow_add]
  ring

/-- The archimedean norm-one group is Hausdorff, locally compact, and second countable. -/
private lemma infiniteIdeleNormOne_topology (F : Type*) [Field F] [NumberField F]
    (b : @Module.Basis (Fin (Units.rank F)) ℤ (Additive ((𝓞 F)ˣ ⧸ Units.torsion F))
      _ _ (AddCommGroup.toIntModule _)) :
    T2Space (MonoidHom.ker (infiniteIdeleNorm F)) ∧
      LocallyCompactSpace (MonoidHom.ker (infiniteIdeleNorm F)) ∧
      SecondCountableTopology (MonoidHom.ker (infiniteIdeleNorm F)) := by
  obtain ⟨Ψ, -⟩ := infiniteIdeleNormOneEquiv_exists F b
  let : SecondCountableTopology ℝ≥0ˣ := Units.isEmbedding_val₀.secondCountableTopology
  let : Finite (rootsOfUnity 2 ℝ) := finite_rootsOfUnity_two_real
  let : DiscreteTopology ({v : InfinitePlace F // v.IsReal} → rootsOfUnity 2 ℝ) :=
    Finite.instDiscreteTopology
  exact ⟨Ψ.symm.toHomeomorph.isEmbedding.t2Space,
    Ψ.symm.toHomeomorph.isOpenEmbedding.locallyCompactSpace,
    Ψ.symm.toHomeomorph.isEmbedding.secondCountableTopology⟩

/-- Restricting a Haar measure to an open subgroup yields a Haar measure on the subgroup. -/
private lemma isHaarMeasure_comap_openSubgroup {G : Type*}
    [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (H : OpenSubgroup G) (μ : Measure G) [μ.IsHaarMeasure] :
    (μ.comap (fun x : H ↦ (x : G))).IsHaarMeasure := by
  let : IsTopologicalGroup H := inferInstanceAs (IsTopologicalGroup H.toSubgroup)
  have hemb : MeasurableEmbedding (fun x : H ↦ (x : G)) :=
    MeasurableEmbedding.subtype_coe H.isOpen.measurableSet
  have happly (s : Set H) : μ.comap (fun x : H ↦ (x : G)) s = μ ((fun x : H ↦ (x : G)) '' s) :=
    hemb.comap_apply μ s
  have hmul : (μ.comap (fun x : H ↦ (x : G))).IsMulLeftInvariant := by
    refine ⟨fun h ↦ ?_⟩
    ext s hs
    rw [Measure.map_apply (continuous_const_mul h).measurable hs, happly, happly]
    have himg : (fun x : H ↦ (x : G)) '' ((fun x : H ↦ h * x) ⁻¹' s) =
        (fun x : G ↦ (h : G) * x) ⁻¹' ((fun x : H ↦ (x : G)) '' s) := by
      ext g
      simp only [mem_image, mem_preimage]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨h * x, hx, rfl⟩
      · rintro ⟨y, hy, hgy⟩
        have hgH : g ∈ H := by
          have : g = (h : G)⁻¹ * (y : G) := eq_inv_mul_of_mul_eq hgy.symm
          rw [this]
          exact H.mul_mem (H.inv_mem h.property) y.property
        refine ⟨⟨g, hgH⟩, ?_, rfl⟩
        have : h * ⟨g, hgH⟩ = y := Subtype.ext hgy.symm
        rwa [this]
    rw [himg, measure_preimage_mul]
  exact
    { lt_top_of_isCompact := fun K hK ↦ by
        rw [happly]
        exact (hK.image continuous_subtype_val).measure_lt_top
      open_pos := fun U hU hne ↦ by
        rw [happly]
        exact (H.isOpen.isOpenEmbedding_subtypeVal.isOpenMap U hU).measure_pos μ (hne.image _) |>.ne' }

/-- A Hausdorff topological group with a compact open subgroup is locally compact. -/
private lemma locallyCompactSpace_of_compact_openSubgroup {K : Type*}
    [CommGroup K] [TopologicalSpace K] [IsTopologicalGroup K] [T2Space K]
    (H : OpenSubgroup K) (hH : IsCompact (H : Set K)) : LocallyCompactSpace K := by
  have : WeaklyLocallyCompactSpace K :=
    ⟨fun x ↦ ⟨(fun y : K ↦ x * y) '' (H : Set K),
      hH.image (continuous_const_mul x),
      ((isOpenMap_mul_left x (H : Set K) H.isOpen).mem_nhds ⟨1, H.one_mem, mul_one x⟩)⟩⟩
  exact inferInstance

/-- An antitone neighborhood basis of compact open subgroups forms a D′-sequence. -/
private theorem isDPrimeSequence_of_compact_openSubgroup_basis {K : Type*}
    [CommGroup K] [TopologicalSpace K] [IsTopologicalGroup K] [T2Space K]
    [LocallyCompactSpace K] [MeasurableSpace K] [BorelSpace K]
    (B : ℕ → OpenSubgroup K) (hB : ∀ k, IsCompact (B k : Set K))
    (hbasis : (𝓝 (1 : K)).HasAntitoneBasis (fun k ↦ (B k : Set K)))
    (μ : Measure K) [μ.IsHaarMeasure] :
    IsDPrimeSequence μ (fun k ↦ (B k : Set K)) := by
  have hdiff (k : ℕ) : (B k : Set K) * (B k : Set K)⁻¹ = (B k : Set K) := by
    rw [show (B k : Set K)⁻¹ = (B k : Set K) from inv_coe_set]
    exact (B k).toSubgroup.toSubmonoid.coe_mul_self_eq
  have hmeas (k : ℕ) : NullMeasurableSet (B k : Set K) μ :=
    (B k).isOpen.measurableSet.nullMeasurableSet
  have hpos (k : ℕ) : 0 < μ (B k : Set K) := (B k).isOpen.measure_pos μ ⟨1, (B k).one_mem⟩
  have hfin (k : ℕ) : μ (B k : Set K) < ∞ := (hB k).measure_lt_top
  refine ⟨⟨fun k ↦ ⟨(B k).one_mem, hmeas k, hpos k, hfin k⟩,
    hbasis.antitone, 2, two_pos, fun k ↦ ?_⟩, fun _ hW ↦ hbasis.mem_iff.mp hW⟩
  rw [hdiff, ENNReal.ofReal_ofNat, two_mul]
  exact ⟨hmeas k, hpos k, ENNReal.lt_add_right (hfin k).ne (hpos k).ne'⟩

/-- Transfer a product D′-sequence along an isomorphism with an open subgroup. -/
private theorem openSubgroup_prod_isDPrimeSequence {G G₁ G₂ : Type*}
    [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [CommGroup G₁] [TopologicalSpace G₁] [IsTopologicalGroup G₁] [T2Space G₁]
    [LocallyCompactSpace G₁] [SecondCountableTopology G₁] [MeasurableSpace G₁] [BorelSpace G₁]
    [CommGroup G₂] [TopologicalSpace G₂] [IsTopologicalGroup G₂] [T2Space G₂]
    [LocallyCompactSpace G₂] [SecondCountableTopology G₂] [MeasurableSpace G₂] [BorelSpace G₂]
    (H : OpenSubgroup G) (e : G₁ × G₂ ≃ₜ* H)
    {U₁ : ℕ → Set G₁} {U₂ : ℕ → Set G₂}
    (μ₁ : Measure G₁) [μ₁.IsHaarMeasure] (hU₁ : IsDPrimeSequence μ₁ U₁)
    (μ₂ : Measure G₂) [μ₂.IsHaarMeasure] (hU₂ : IsDPrimeSequence μ₂ U₂)
    (μ : Measure G) [μ.IsHaarMeasure] :
    IsDPrimeSequence μ (fun k ↦ (H.toSubgroup.subtype : H → G) '' (e '' (U₁ k ×ˢ U₂ k))) := by
  let : IsTopologicalGroup H := inferInstanceAs (IsTopologicalGroup H.toSubgroup)
  let : LocallyCompactSpace H := H.isOpen.locallyCompactSpace
  let : SecondCountableTopology H := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let μ_prod : Measure (G₁ × G₂) := μ₁.prod μ₂
  let : μ_prod.IsHaarMeasure := Measure.prod.instIsHaarMeasure μ₁ μ₂
  have hprod : IsDPrimeSequence μ_prod (fun k ↦ U₁ k ×ˢ U₂ k) :=
    IsDPrimeSequence.prod (fun s t _ _ _ _ ↦ Measure.prod_prod s t) hU₁ hU₂
  let μ₀ : Measure H := μ_prod.map e
  let : μ₀.IsHaarMeasure := e.isHaarMeasure_map μ_prod
  have hmap : IsDPrimeSequence μ₀ (fun k ↦ e '' (U₁ k ×ˢ U₂ k)) :=
    isDPrimeSequence_map_mulEquiv e hprod
  let μH : Measure H := μ.comap (fun x : H ↦ (x : G))
  have hμH_haar : μH.IsHaarMeasure := isHaarMeasure_comap_openSubgroup H μ
  have hμeq : μH = Measure.haarScalarFactor μH μ₀ • μ₀ := Measure.isMulLeftInvariant_eq_smul μH μ₀
  have hH_D : IsDPrimeSequence μH (fun k ↦ e '' (U₁ k ×ˢ U₂ k)) := by
    rw [hμeq]
    exact isDPrimeSequence_smul_nnreal hmap
      (Measure.haarScalarFactor_pos_of_isHaarMeasure μH μ₀).ne'
  exact (isDPrimeSequence_openSubgroup_iff μ H (fun k ↦ e '' (U₁ k ×ˢ U₂ k))).mp hH_D

/-- Compute the doubling factor of a product set embedded via an open subgroup. -/
private theorem openSubgroup_prod_measure_mul_inv {G G₁ G₂ : Type*}
    [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [CommGroup G₁] [TopologicalSpace G₁] [IsTopologicalGroup G₁] [T2Space G₁]
    [LocallyCompactSpace G₁] [SecondCountableTopology G₁] [MeasurableSpace G₁] [BorelSpace G₁]
    [CommGroup G₂] [TopologicalSpace G₂] [IsTopologicalGroup G₂] [T2Space G₂]
    [LocallyCompactSpace G₂] [SecondCountableTopology G₂] [MeasurableSpace G₂] [BorelSpace G₂]
    (H : OpenSubgroup G) (e : G₁ × G₂ ≃ₜ* H)
    {s₁ : Set G₁} {s₂ : Set G₂} {c : ℝ≥0∞}
    (μ₁ : Measure G₁) [μ₁.IsHaarMeasure] (hs₁ : μ₁ (s₁ * s₁⁻¹) = c * μ₁ s₁)
    (μ₂ : Measure G₂) [μ₂.IsHaarMeasure] (hs₂ : s₂ * s₂⁻¹ = s₂)
    (μ : Measure G) [μ.IsHaarMeasure] :
    let U : Set G := (H.toSubgroup.subtype : H → G) '' (e '' (s₁ ×ˢ s₂))
    μ (U * U⁻¹) = c * μ U := by
  let : IsTopologicalGroup H := inferInstanceAs (IsTopologicalGroup H.toSubgroup)
  let : LocallyCompactSpace H := H.isOpen.locallyCompactSpace
  let : SecondCountableTopology H := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let μ_prod : Measure (G₁ × G₂) := μ₁.prod μ₂
  let : μ_prod.IsHaarMeasure := Measure.prod.instIsHaarMeasure μ₁ μ₂
  let μ₀ : Measure H := μ_prod.map e
  let : μ₀.IsHaarMeasure := e.isHaarMeasure_map μ_prod
  let μH : Measure H := μ.comap (fun x : H ↦ (x : G))
  have hμH_haar : μH.IsHaarMeasure := isHaarMeasure_comap_openSubgroup H μ
  have hμeq : μH = Measure.haarScalarFactor μH μ₀ • μ₀ := Measure.isMulLeftInvariant_eq_smul μH μ₀
  have hcomap (t : Set H) : μ ((H.toSubgroup.subtype : H → G) '' t) = μH t :=
    ((MeasurableEmbedding.subtype_coe H.isOpen.measurableSet).comap_apply μ t).symm
  have hemb : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  have hmap (t : Set (G₁ × G₂)) : μ₀ (e '' t) = μ_prod t := by
    rw [hemb.map_apply, Set.preimage_image_eq t e.injective]
  dsimp only
  have hdiff : ((H.toSubgroup.subtype : H → G) '' (e '' (s₁ ×ˢ s₂))) *
      ((H.toSubgroup.subtype : H → G) '' (e '' (s₁ ×ˢ s₂)))⁻¹ =
      (H.toSubgroup.subtype : H → G) '' (e '' ((s₁ * s₁⁻¹) ×ˢ (s₂ * s₂⁻¹))) := by
    rw [← Set.image_inv (f := H.toSubgroup.subtype), ← Set.image_mul (m := H.toSubgroup.subtype),
      ← Set.image_inv (f := e), ← Set.image_mul (m := e), Set.inv_prod, Set.prod_mul_prod_comm]
  rw [hdiff, hcomap, hcomap, hμeq]
  simp only [Measure.coe_nnreal_smul_apply]
  rw [hmap, hmap, Measure.prod_prod, Measure.prod_prod, hs₁, hs₂]
  ring

/-- Derive the strict doubling inequality for any constant above `2^m` from an exact `2^m` ratio. -/
private theorem doubling_of_measure_mul_inv {G : Type*} [CommGroup G] [TopologicalSpace G]
    [MeasurableSpace G] {μ : Measure G} {U : ℕ → Set G} (hD : IsDPrimeSequence μ U)
    {m : ℕ} (k : ℕ) (hmeas : μ (U k * (U k)⁻¹) = (2 : ℝ≥0∞) ^ m * μ (U k))
    {C : ℝ} (hC : (2 : ℝ) ^ m < C) :
    μ (U k * (U k)⁻¹) < ENNReal.ofReal C * μ (U k) := by
  have hk := hD.1.1 k
  rw [hmeas]
  refine ENNReal.mul_lt_mul_left hk.2.2.1.ne' hk.2.2.2.ne ?_
  have hpow : (2 : ℝ≥0∞) ^ m = ENNReal.ofReal ((2 : ℝ) ^ m) := by
    rw [ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
  rw [hpow]
  exact (ENNReal.ofReal_lt_ofReal_iff (lt_trans (by positivity) hC)).mpr hC

end StandardSequenceHelpers

section StandardSequences

open IsDedekindDomain NumberField

variable (F : Type*) [Field F] [NumberField F]
variable (b : @Module.Basis (Fin (Units.rank F)) ℤ (Additive ((𝓞 F)ˣ ⧸ Units.torsion F))
  _ _ (AddCommGroup.toIntModule _))
variable (S : Finset (HeightOneSpectrum (𝓞 F)))

local notation "I₁" => MonoidHom.ker (ideleNorm F)
local notation "Iₛ" => (SAdeleRing F S)ˣ
local notation "Iₛ₁" => MonoidHom.ker (sIdeleNorm F S)
local notation "Iout" => (integralAdelesOutside F S)ˣ
local notation "incl" => Units.map (RingHom.toMonoidHom (Subring.subtype (integralAdelesOutside F S)))
local notation "Iout₁" => MonoidHom.ker (MonoidHom.comp (ideleNorm F) incl)
local notation "𝕀" => IdeleGroup (𝓞 F) F
local notation "𝒞" => IdeleClassGroup (𝓞 F) F

set_option quotPrecheck false in
local notation "FiniteUnitsAt(" F ", " S ")" =>
  (∀ v : {v : HeightOneSpectrum (𝓞 F) // v ∈ S}, (v.val.adicCompletionIntegers F)ˣ)
set_option quotPrecheck false in
local notation "IntegralUnitsAt(" F ")" =>
  (∀ v : HeightOneSpectrum (𝓞 F), ↥((v.adicCompletionIntegers F).units))

section SLocal

variable (B : ℕ → OpenSubgroup FiniteUnitsAt(F, S))

/-- Paper: Definition A.5.2.18(7), p. 698. The standard norm-one S-idelic sequence
uses the archimedean boxes and the images of the chosen finite unit subgroups in (A.5.2.21). -/
def standardSLocalNormOne (k : ℕ) : Set Iₛ₁ :=
  let insert := fun g : FiniteUnitsAt(F, S) ↦ (ContinuousMulEquiv.piUnits
    (M := fun v : {v : HeightOneSpectrum (𝓞 F) // v ∈ S} ↦ v.val.adicCompletion F)).symm
    (fun v ↦ Units.map (v.val.adicCompletionIntegers F).subtype.toMonoidHom (g v))
  sLocalIdeleLogNeighborhood F b S (fun j ↦ insert '' (B j : Set _)) k

/-- Paper: Definition A.5.2.18(8), p. 698. The standard sequence in the norm-one
S-local class group is the image of the standard norm-one S-idelic sequence. -/
def standardSLocalQuotientNormOne (k : ℕ) : Set (sIdeleQuotientNorm F S).ker :=
  (fun g : Iₛ₁ ↦ (⟨QuotientGroup.mk g.val, (sIdeleQuotientNorm_mk F S g.val).trans g.property⟩ :
    (sIdeleQuotientNorm F S).ker)) '' standardSLocalNormOne F b S B k

variable (τ : ℝ≥0ˣ →* (SAdeleRing F S)ˣ)

/-- Paper: Definition A.5.2.18(5), p. 698. The standard full S-idelic sequence uses the
S-norm section and the norm-one boxes in (A.5.2.22). -/
def standardSLocal (k : ℕ) : Set Iₛ :=
  normSectionNeighborhood τ
    (fun j ↦ (sIdeleNorm F S).ker.subtype '' standardSLocalNormOne F b S B j) k

/-- Paper: Definition A.5.2.18(6), p. 698. The standard sequence in the full S-local
class group is the quotient image of the full S-idelic sequence. -/
def standardSLocalQuotient (k : ℕ) : Set (SIdeleQuotient F S) :=
  (QuotientGroup.mk : Iₛ → SIdeleQuotient F S) '' standardSLocal F b S B τ k

variable (hB : ∀ k : ℕ, IsCompact (B k : Set FiniteUnitsAt(F, S)))
variable (hbasis : (𝓝 (1 : FiniteUnitsAt(F, S))).HasAntitoneBasis (fun k ↦ (B k : Set _)))
variable (hτ : Continuous τ)
variable (hsec : RightInverse τ (sIdeleNorm F S))

/-- The S-idelic norm is continuous on the S-idele group. -/
private theorem sIdeleNorm_continuous : Continuous (sIdeleNorm F S) := by
  apply Units.isEmbedding_val₀.continuous_iff.mpr
  change Continuous (fun g : Iₛ ↦ ((sIdeleNorm F S g).val))
  simp only [sIdeleNorm, MonoidHom.mul_apply, MonoidHom.finsetProd_apply, MonoidHom.pow_apply,
    Units.val_mul, Units.coe_prod, Units.val_pow_eq_pow_val]
  change Continuous (fun g : Iₛ ↦ (∏ w : InfinitePlace F, ‖g.val.1 w‖₊ ^ w.mult) *
    ∏ v : S, ‖g.val.2 v‖₊)
  fun_prop

/-- The norm-one S-ideles form a closed subgroup of the S-ideles. -/
private theorem isClosed_sIdeleNorm_ker : IsClosed (Iₛ₁ : Set Iₛ) :=
  isClosed_singleton.preimage (sIdeleNorm_continuous F S)

/-- Each finite adic completion of a number field is second countable. -/
private theorem secondCountable_adicCompletion (v : HeightOneSpectrum (𝓞 F)) :
    SecondCountableTopology (v.adicCompletion F) := by
  let : Countable F :=
    Function.Injective.countable (Module.finBasis ℚ F).equivFun.injective
  let : TopologicalSpace.SeparableSpace (v.adicCompletion F) :=
    ⟨⟨Set.range (algebraMap F (v.adicCompletion F)), Set.countable_range _,
      HeightOneSpectrum.denseRange_algebraMap F v⟩⟩
  exact UniformSpace.secondCountable_of_separable (v.adicCompletion F)

/-- The S-idele group is second countable. -/
private theorem sIdele_secondCountable : SecondCountableTopology Iₛ := by
  let (v : S) : SecondCountableTopology (v.val.adicCompletion F) :=
    secondCountable_adicCompletion F v.val
  let (w : InfinitePlace F) : SecondCountableTopology w.Completion :=
    (InfinitePlace.Completion.isometry_extensionEmbedding w).isEmbedding.secondCountableTopology
  let : SecondCountableTopology (SAdeleRing F S) := inferInstanceAs (SecondCountableTopology
    (((w : InfinitePlace F) → w.Completion) × ((v : S) → v.val.adicCompletion F)))
  exact (sIdeleGroup_description F S).1.secondCountableTopology

/-- The S-idele group carries its Borel measurable space. -/
private theorem sIdele_borelSpace_aux : BorelSpace Iₛ := by
  let (v : S) : SecondCountableTopology (v.val.adicCompletion F) :=
    secondCountable_adicCompletion F v.val
  let (w : InfinitePlace F) : SecondCountableTopology w.Completion :=
    (InfinitePlace.Completion.isometry_extensionEmbedding w).isEmbedding.secondCountableTopology
  exact sIdele_borelSpace F S

/-- The norm-one S-ideles contain an open subgroup splitting into the archimedean norm-one group
and the finite S-local units, matching the standard S-local boxes. -/
private lemma sLocalNormOne_openSubgroup_equiv :
    ∃ (H : OpenSubgroup Iₛ₁) (e : MonoidHom.ker (infiniteIdeleNorm F) × FiniteUnitsAt(F, S) ≃ₜ* H),
      ∀ (B : ℕ → OpenSubgroup FiniteUnitsAt(F, S)) (k : ℕ),
        standardSLocalNormOne F b S B k =
          (H.toSubgroup.subtype : H → Iₛ₁) ''
            (e '' (infiniteIdeleLogNeighborhood F b k ×ˢ (B k : Set _))) := by
  let Ninf := MonoidHom.ker (infiniteIdeleNorm F)
  let fstInf : SAdeleRing F S →+* InfiniteAdeleRing F :=
    RingHom.fst (InfiniteAdeleRing F) ((v : S) → v.val.adicCompletion F)
  let insert : FiniteUnitsAt(F, S) →*
      ((v : {v : HeightOneSpectrum (𝓞 F) // v ∈ S}) → v.val.adicCompletion F)ˣ :=
    (ContinuousMulEquiv.piUnits
      (M := fun v : {v : HeightOneSpectrum (𝓞 F) // v ∈ S} ↦ v.val.adicCompletion F)).symm.toMonoidHom.comp
      (MonoidHom.pi fun v ↦ (Units.map (v.val.adicCompletionIntegers F).subtype.toMonoidHom).comp
        (Pi.evalMonoidHom (fun w : S ↦ (w.val.adicCompletionIntegers F)ˣ) v))
  have hinsert_cont : Continuous insert := by
    refine (ContinuousMulEquiv.piUnits
      (M := fun v : {v : HeightOneSpectrum (𝓞 F) // v ∈ S} ↦ v.val.adicCompletion F)).symm.continuous.comp
      (continuous_pi fun v ↦ ?_)
    exact (continuous_subtype_val.units_map (v.val.adicCompletionIntegers F).subtype.toMonoidHom).comp
      (continuous_apply v)
  let Hsub : Subgroup Iₛ₁ :=
    { carrier := {g | ∀ v : S, g.val.val.2 v ∈ v.val.adicCompletionIntegers F ∧
        g.val.inv.2 v ∈ v.val.adicCompletionIntegers F}
      mul_mem' := fun ha hb v ↦
        ⟨mul_mem (ha v).1 (hb v).1, mul_mem (hb v).2 (ha v).2⟩
      one_mem' := fun v ↦ ⟨one_mem _, one_mem _⟩
      inv_mem' := fun ha v ↦ ⟨(ha v).2, (ha v).1⟩ }
  have hH_open : IsOpen (Hsub : Set Iₛ₁) := by
    have heq : (Hsub : Set Iₛ₁) =
        ⋂ v : S, ((fun g : Iₛ₁ ↦ g.val.val.2 v) ⁻¹' (v.val.adicCompletionIntegers F : Set _)) ∩
          ((fun g : Iₛ₁ ↦ g.val.inv.2 v) ⁻¹' (v.val.adicCompletionIntegers F : Set _)) := by
      ext g
      simp [Hsub, Set.mem_iInter]
    rw [heq]
    refine isOpen_iInter_of_finite fun v ↦ ?_
    have hv_open : IsOpen (v.val.adicCompletionIntegers F : Set (v.val.adicCompletion F)) :=
      Valued.isOpen_valuationSubring _
    exact (hv_open.preimage ((continuous_apply v).comp (continuous_snd.comp
      (Units.continuous_val.comp continuous_subtype_val)))).inter
      (hv_open.preimage ((continuous_apply v).comp (continuous_snd.comp
        (Units.continuous_coe_inv.comp continuous_subtype_val))))
  let H : OpenSubgroup Iₛ₁ := ⟨Hsub, hH_open⟩
  have hnorm_unit (v : S) (u : (v.val.adicCompletionIntegers F)ˣ) :
      ‖(u.val.val : v.val.adicCompletion F)‖₊ = 1 := by
    apply NNReal.coe_injective
    change ‖(u.val.val : v.val.adicCompletion F)‖ = 1
    apply Valued.toNormedField.norm_eq_one_iff.mpr
    exact (HeightOneSpectrum.adicCompletionIntegers.mem_units_iff_valued_eq_one
      (a := Units.map (v.val.adicCompletionIntegers F).subtype.toMonoidHom u)).mp
      ⟨u.val.property, u.inv.property⟩
  have hsIdeleNorm_eq (g : Iₛ) :
      (sIdeleNorm F S g).val = (infiniteIdeleNorm F (Units.map fstInf.toMonoidHom g)).val *
        ∏ v : S, ‖g.val.2 v‖₊ := by
    simp only [sIdeleNorm, infiniteIdeleNorm, MonoidHom.mul_apply, MonoidHom.finsetProd_apply,
      MonoidHom.pow_apply, Units.val_mul, Units.coe_prod, Units.val_pow_eq_pow_val]
    rfl
  let prodEq := ContinuousMulEquiv.prodUnits (InfiniteAdeleRing F) ((v : S) → v.val.adicCompletion F)
  let toI (p : Ninf × FiniteUnitsAt(F, S)) : Iₛ := prodEq.symm (p.1.val, insert p.2)
  have htoI_norm (p : Ninf × FiniteUnitsAt(F, S)) : sIdeleNorm F S (toI p) = 1 := by
    apply Units.ext
    rw [hsIdeleNorm_eq]
    have hinf : Units.map fstInf.toMonoidHom (toI p) = p.1.val := Units.ext rfl
    have hfin (v : S) : (toI p).val.2 v = (p.2 v).val.val := rfl
    rw [hinf, p.1.property, Units.val_one, one_mul]
    exact Finset.prod_eq_one fun v _ ↦ by rw [hfin v]; exact hnorm_unit v (p.2 v)
  have htoI_mem (p : Ninf × FiniteUnitsAt(F, S)) : (⟨toI p, htoI_norm p⟩ : Iₛ₁) ∈ H :=
    fun v ↦ ⟨(p.2 v).val.property, (p.2 v).inv.property⟩
  let toH (p : Ninf × FiniteUnitsAt(F, S)) : H := ⟨⟨toI p, htoI_norm p⟩, htoI_mem p⟩
  have hfrom_inf (g : H) : infiniteIdeleNorm F (Units.map fstInf.toMonoidHom g.val.val) = 1 := by
    apply Units.ext
    have h1 := congrArg Units.val g.val.property
    change (sIdeleNorm F S g.val.val).val = 1 at h1
    rw [hsIdeleNorm_eq] at h1
    have hfin : (∏ v : S, ‖g.val.val.val.2 v‖₊) = 1 := by
      refine Finset.prod_eq_one fun v _ ↦ ?_
      let u : (v.val.adicCompletionIntegers F)ˣ :=
        ⟨⟨g.val.val.val.2 v, (g.property v).1⟩, ⟨g.val.val.inv.2 v, (g.property v).2⟩,
          Subtype.ext (congrFun (congrArg Prod.snd g.val.val.val_inv) v),
          Subtype.ext (congrFun (congrArg Prod.snd g.val.val.inv_val) v)⟩
      exact hnorm_unit v u
    rwa [hfin, mul_one] at h1
  let fromH (g : H) : Ninf × FiniteUnitsAt(F, S) :=
    (⟨Units.map fstInf.toMonoidHom g.val.val, hfrom_inf g⟩,
     fun v ↦ ⟨⟨g.val.val.val.2 v, (g.property v).1⟩, ⟨g.val.val.inv.2 v, (g.property v).2⟩,
       Subtype.ext (congrFun (congrArg Prod.snd g.val.val.val_inv) v),
       Subtype.ext (congrFun (congrArg Prod.snd g.val.val.inv_val) v)⟩)
  have htoH_cont : Continuous toH := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    exact prodEq.symm.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk (hinsert_cont.comp continuous_snd))
  have hfromH_cont : Continuous fromH := by
    have h1 : Continuous (fun g : H ↦ (fromH g).1) :=
      Continuous.subtype_mk ((continuous_fst.units_map fstInf.toMonoidHom).comp
        (continuous_subtype_val.comp continuous_subtype_val)) _
    have h2 : Continuous (fun g : H ↦ (fromH g).2) := by
      refine continuous_pi fun v ↦ Units.continuous_iff.mpr ⟨?_, ?_⟩
      · exact Continuous.subtype_mk ((continuous_apply v).comp (continuous_snd.comp
          (Units.continuous_val.comp (continuous_subtype_val.comp continuous_subtype_val)))) _
      · exact Continuous.subtype_mk ((continuous_apply v).comp (continuous_snd.comp
          (Units.continuous_coe_inv.comp (continuous_subtype_val.comp continuous_subtype_val)))) _
    exact h1.prodMk h2
  let e : Ninf × FiniteUnitsAt(F, S) ≃ₜ* H :=
    { toFun := toH
      invFun := fromH
      left_inv := fun ⟨gInf, gFin⟩ ↦ Prod.ext (Subtype.ext (Units.ext rfl))
        (funext fun v ↦ Units.ext (Subtype.ext rfl))
      right_inv := fun g ↦ Subtype.ext (Subtype.ext (Units.ext (Prod.ext rfl rfl)))
      map_mul' := fun p q ↦ Subtype.ext (Subtype.ext (Units.ext (Prod.ext rfl rfl)))
      continuous_toFun := htoH_cont
      continuous_invFun := hfromH_cont }
  refine ⟨H, e, fun B k ↦ ?_⟩
  ext g
  simp only [standardSLocalNormOne, sLocalIdeleLogNeighborhood, mem_ofPred_eq, mem_image,
    mem_prod, Prod.exists]
  constructor
  · rintro ⟨⟨hInf, hhInf, hInf_eq⟩, ⟨hFin, hhFin, hFin_eq⟩⟩
    refine ⟨e (hInf, hFin), ⟨hInf, hFin, ⟨hhInf, hhFin⟩, rfl⟩, ?_⟩
    apply Subtype.ext
    apply Units.ext
    apply Prod.ext
    · exact congrArg Units.val hInf_eq
    · exact congrArg Units.val hFin_eq
  · rintro ⟨_, ⟨hInf, hFin, ⟨hhInf, hhFin⟩, rfl⟩, rfl⟩
    exact ⟨⟨hInf, hhInf, Units.ext rfl⟩, ⟨hFin, hhFin, Units.ext rfl⟩⟩

section

local notation "U" => standardSLocalNormOne F b S B

include hB hbasis in
/-- Paper: Lemma A.5.2.14(1), p. 695. The standard sets in the norm-one S-ideles
form a D′-sequence. -/
theorem isDPrimeSequence_sLocalIdeleLogNeighborhood (μ : Measure Iₛ₁) [μ.IsHaarMeasure] :
    IsDPrimeSequence μ U := by
  let : T2Space Iₛ := (sIdeleGroup_description F S).2.1
  let : LocallyCompactSpace Iₛ := (sIdeleGroup_description F S).2.2.1
  let : SecondCountableTopology Iₛ := sIdele_secondCountable F S
  let : SecondCountableTopology Iₛ₁ := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let : BorelSpace Iₛ := sIdele_borelSpace_aux F S
  let : LocallyCompactSpace Iₛ₁ := (isClosed_sIdeleNorm_ker F S).locallyCompactSpace
  obtain ⟨hInfT2, hInfLC, hInfSC⟩ := infiniteIdeleNormOne_topology F b
  let : T2Space (MonoidHom.ker (infiniteIdeleNorm F)) := hInfT2
  let : LocallyCompactSpace (MonoidHom.ker (infiniteIdeleNorm F)) := hInfLC
  let : SecondCountableTopology (MonoidHom.ker (infiniteIdeleNorm F)) := hInfSC
  let : MeasurableSpace (MonoidHom.ker (infiniteIdeleNorm F)) := borel _
  let : BorelSpace (MonoidHom.ker (infiniteIdeleNorm F)) := ⟨rfl⟩
  let (v : S) : SecondCountableTopology (v.val.adicCompletion F) :=
    secondCountable_adicCompletion F v.val
  let (v : S) : SecondCountableTopology (v.val.adicCompletionIntegers F) :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let (v : S) : SecondCountableTopology (v.val.adicCompletionIntegers F)ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.isEmbedding.secondCountableTopology
  let (v : S) : SecondCountableTopology (v.val.adicCompletionIntegers F)ˣ :=
    Units.isEmbedding_embedProduct.secondCountableTopology
  let : LocallyCompactSpace FiniteUnitsAt(F, S) :=
    locallyCompactSpace_of_compact_openSubgroup (B 0) (hB 0)
  let : MeasurableSpace FiniteUnitsAt(F, S) := borel _
  let : BorelSpace FiniteUnitsAt(F, S) := ⟨rfl⟩
  obtain ⟨H, e, heq⟩ := sLocalNormOne_openSubgroup_equiv F b S
  have hfun : U = fun k ↦ (H.toSubgroup.subtype : H → Iₛ₁) ''
      (e '' (infiniteIdeleLogNeighborhood F b k ×ˢ (B k : Set _))) := funext (heq B)
  rw [hfun]
  exact openSubgroup_prod_isDPrimeSequence H e Measure.haar
    (isDPrimeSequence_infiniteIdeleLogNeighborhood F b Measure.haar)
    Measure.haar (isDPrimeSequence_of_compact_openSubgroup_basis B hB hbasis Measure.haar) μ

include hB hbasis in
/-- Paper: Lemma A.5.2.14(1), p. 695. The standard sets in the norm-one S-ideles
are open. -/
theorem standardSLocalNormOne_isOpen (k : ℕ) : IsOpen (U k) := by
  obtain ⟨H, e, heq⟩ := sLocalNormOne_openSubgroup_equiv F b S
  rw [heq B k]
  exact H.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _
    (e.toHomeomorph.isOpenMap _ ((infiniteIdeleLogNeighborhood_isOpen F b k).prod (B k).isOpen))

include hB hbasis in
/-- Paper: Lemma A.5.2.14(1), p. 695. The standard sets in the norm-one S-ideles
are symmetric. -/
theorem standardSLocalNormOne_inv (k : ℕ) : (U k)⁻¹ = U k := by
  let insert : FiniteUnitsAt(F, S) →*
      ((v : {v : HeightOneSpectrum (𝓞 F) // v ∈ S}) → v.val.adicCompletion F)ˣ :=
    (ContinuousMulEquiv.piUnits
      (M := fun v : {v : HeightOneSpectrum (𝓞 F) // v ∈ S} ↦ v.val.adicCompletion F)).symm.toMonoidHom.comp
      (MonoidHom.pi fun v ↦ (Units.map (v.val.adicCompletionIntegers F).subtype.toMonoidHom).comp
        (Pi.evalMonoidHom (fun w : S ↦ (w.val.adicCompletionIntegers F)ˣ) v))
  refine inv_sLocalIdeleLogNeighborhood F b S (fun j ↦ insert '' (B j : Set _)) k ?_
  rw [← Set.image_inv]
  congr 1
  exact inv_coe_set (H := (B k).toSubgroup)

include hB hbasis in
/-- Paper: Remark A.5.2.19, p. 698. Doubling each continuous interval multiplies
the Haar measure of the box by two per coordinate. The finite subgroup contributes factor one. -/
theorem standardSLocalNormOne_measure_mul_inv (μ : Measure Iₛ₁) [μ.IsHaarMeasure] (k : ℕ) :
    μ (U k * (U k)⁻¹) = (2 : ℝ≥0∞) ^ (Units.rank F + InfinitePlace.nrComplexPlaces F) * μ (U k) := by
  let : T2Space Iₛ := (sIdeleGroup_description F S).2.1
  let : LocallyCompactSpace Iₛ := (sIdeleGroup_description F S).2.2.1
  let : SecondCountableTopology Iₛ := sIdele_secondCountable F S
  let : SecondCountableTopology Iₛ₁ := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let : BorelSpace Iₛ := sIdele_borelSpace_aux F S
  let : LocallyCompactSpace Iₛ₁ := (isClosed_sIdeleNorm_ker F S).locallyCompactSpace
  obtain ⟨hInfT2, hInfLC, hInfSC⟩ := infiniteIdeleNormOne_topology F b
  let : T2Space (MonoidHom.ker (infiniteIdeleNorm F)) := hInfT2
  let : LocallyCompactSpace (MonoidHom.ker (infiniteIdeleNorm F)) := hInfLC
  let : SecondCountableTopology (MonoidHom.ker (infiniteIdeleNorm F)) := hInfSC
  let : MeasurableSpace (MonoidHom.ker (infiniteIdeleNorm F)) := borel _
  let : BorelSpace (MonoidHom.ker (infiniteIdeleNorm F)) := ⟨rfl⟩
  let (v : S) : SecondCountableTopology (v.val.adicCompletion F) :=
    secondCountable_adicCompletion F v.val
  let (v : S) : SecondCountableTopology (v.val.adicCompletionIntegers F) :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let (v : S) : SecondCountableTopology (v.val.adicCompletionIntegers F)ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.isEmbedding.secondCountableTopology
  let (v : S) : SecondCountableTopology (v.val.adicCompletionIntegers F)ˣ :=
    Units.isEmbedding_embedProduct.secondCountableTopology
  let : LocallyCompactSpace FiniteUnitsAt(F, S) :=
    locallyCompactSpace_of_compact_openSubgroup (B 0) (hB 0)
  let : MeasurableSpace FiniteUnitsAt(F, S) := borel _
  let : BorelSpace FiniteUnitsAt(F, S) := ⟨rfl⟩
  obtain ⟨H, e, heq⟩ := sLocalNormOne_openSubgroup_equiv F b S
  rw [heq B k]
  have hBdiff : (B k : Set FiniteUnitsAt(F, S)) * (B k : Set _)⁻¹ = (B k : Set _) := by
    rw [show (B k : Set FiniteUnitsAt(F, S))⁻¹ = (B k : Set _) by ext x; simp]
    exact (B k).toSubgroup.toSubmonoid.coe_mul_self_eq
  exact openSubgroup_prod_measure_mul_inv H e Measure.haar
    (infiniteIdeleLogNeighborhood_measure_mul_inv F b Measure.haar k) Measure.haar hBdiff μ

include hB hbasis in
/-- Paper: Remark A.5.2.19, p. 698. For the norm-one S-ideles every constant above
2^m satisfies the strict doubling inequality, where m counts the log and angular coordinates. -/
theorem standardSLocalNormOne_doubling (μ : Measure Iₛ₁) [μ.IsHaarMeasure]
    {C : ℝ} (hC : (2 : ℝ) ^ (Units.rank F + InfinitePlace.nrComplexPlaces F) < C) (k : ℕ) :
    μ (U k * (U k)⁻¹) < ENNReal.ofReal C * μ (U k) :=
  doubling_of_measure_mul_inv
    (isDPrimeSequence_sLocalIdeleLogNeighborhood F b S B hB hbasis μ) k
    (standardSLocalNormOne_measure_mul_inv F b S B hB hbasis μ k) hC

end

section

local notation "U" => standardSLocalQuotientNormOne F b S B

/-- Restricting the S-local quotient map to the norm-one subgroups gives an open quotient map. -/
private theorem isOpenQuotientMap_normOneSIdeleQuotientMap :
    IsOpenQuotientMap (normOneSIdeleQuotientMap F S) := by
  refine ⟨?_, ?_, ?_⟩
  · intro y
    obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective y.val
    have hg1 : sIdeleNorm F S g = 1 := by
      rw [← sIdeleQuotientNorm_mk F S g, hg]
      exact y.property
    exact ⟨⟨g, hg1⟩, Subtype.ext hg⟩
  · exact (QuotientGroup.continuous_mk.comp continuous_subtype_val).subtype_mk _
  · intro W hW
    obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp hW
    have hqV : IsOpen ((QuotientGroup.mk : Iₛ → SIdeleQuotient F S) '' V) :=
      QuotientGroup.isOpenMap_coe V hV
    have himg : normOneSIdeleQuotientMap F S '' ((Subtype.val : Iₛ₁ → Iₛ) ⁻¹' V) =
        (Subtype.val : (sIdeleQuotientNorm F S).ker → SIdeleQuotient F S) ⁻¹'
          ((QuotientGroup.mk : Iₛ → SIdeleQuotient F S) '' V) := by
      ext y
      simp only [mem_image, mem_preimage, Subtype.exists]
      constructor
      · rintro ⟨g, hg, hgV, rfl⟩
        exact ⟨g, hgV, rfl⟩
      · rintro ⟨g, hgV, hgy⟩
        have hg1 : sIdeleNorm F S g = 1 := by
          rw [← sIdeleQuotientNorm_mk F S g, hgy]
          exact y.property
        exact ⟨g, hg1, hgV, Subtype.ext hgy⟩
    rw [himg]
    exact hqV.preimage continuous_subtype_val

/-- The kernel of the norm-one S-local quotient map is closed. -/
private theorem isClosed_normOneSIdeleQuotientMap_ker :
    IsClosed ((normOneSIdeleQuotientMap F S).ker : Set Iₛ₁) := by
  have hclosed : IsClosed (sProjectedDiagonal F S : Set Iₛ) := by
    have hpre : (sProjectedDiagonal F S : Set Iₛ) =
        (QuotientGroup.mk : Iₛ → SIdeleQuotient F S) ⁻¹' {1} :=
      Set.ext fun g ↦ (QuotientGroup.eq_one_iff (N := sProjectedDiagonal F S) g).symm
    rw [hpre]
    exact isClosed_singleton.preimage QuotientGroup.continuous_mk
  have heq : ((normOneSIdeleQuotientMap F S).ker : Set Iₛ₁) =
      (Subtype.val : Iₛ₁ → Iₛ) ⁻¹' (sProjectedDiagonal F S : Set Iₛ) := by
    ext g
    exact Subtype.ext_iff.trans (QuotientGroup.eq_one_iff (N := sProjectedDiagonal F S) g.val)
  rw [heq]
  exact hclosed.preimage continuous_subtype_val

/-- The kernel of the norm-one S-local quotient map is discrete. -/
private theorem discreteTopology_normOneSIdeleQuotientMap_ker :
    DiscreteTopology ((normOneSIdeleQuotientMap F S).ker : Subgroup Iₛ₁) := by
  let p := (adeleProjection F S).comp (integralAdelesOutside F S).subtype
  let d := p.comp (integralAdeleDiagonal F S)
  obtain ⟨-, -, hdisc, _⟩ := sAdele_additive_quotient F S
  let : DiscreteTopology (Set.range d) := isDiscrete_iff_discreteTopology.mp hdisc
  let f : (normOneSIdeleQuotientMap F S).ker → Set.range d := fun x ↦ ⟨x.val.val.val, by
    obtain ⟨u, hu⟩ := (normOneSIdeleQuotientMap_mem_ker F S x.val).mp x.property
    exact ⟨u.val, by rw [hu]; rfl⟩⟩
  exact .of_continuous_injective (f := f)
    (continuous_induced_rng.2 (Units.continuous_val.comp
      (continuous_subtype_val.comp continuous_subtype_val)))
    (fun x y h ↦ Subtype.ext (Subtype.ext (Units.ext (congrArg Subtype.val h))))

/-- Paper: Remark A.5.2.19, p. 698. The quotient map on norm-one S-ideles is injective on every
standard S-local box. -/
private theorem injOn_normOneSIdeleQuotientMap_standardSLocalNormOne (k : ℕ) :
    (standardSLocalNormOne F b S B k).InjOn (normOneSIdeleQuotientMap F S) := by
  classical
  intro g hg h hh hgh
  have hker : g * h⁻¹ ∈ (normOneSIdeleQuotientMap F S).ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hgh, mul_inv_cancel]
  obtain ⟨u, hu⟩ := (normOneSIdeleQuotientMap_mem_ker F S (g * h⁻¹)).mp hker
  -- Every finite valuation of `u` is one, so `u` comes from an ordinary unit `ε : (𝓞 F)ˣ`.
  let x : F := u.val.val
  have hxne : x ≠ 0 :=
    (u.isUnit.map (Set.integer (S : Set (HeightOneSpectrum (𝓞 F))) F).subtype).ne_zero
  have hval_le_one (v : HeightOneSpectrum (𝓞 F)) :
      v.valuation F x ≤ 1 ∧ v.valuation F x⁻¹ ≤ 1 := by
    by_cases hv : v ∈ S
    · obtain ⟨bg, _, hbg⟩ := hg.2
      obtain ⟨bh, _, hbh⟩ := hh.2
      have hcoord : algebraMap F (v.adicCompletion F) x =
          (bg ⟨v, hv⟩).val.val * ((bh ⟨v, hv⟩).inv.val) := by
        have h1 := congrArg (fun a : Iₛ ↦ a.val.2 ⟨v, hv⟩) hu
        change g.val.val.2 ⟨v, hv⟩ * (h.val⁻¹).val.2 ⟨v, hv⟩ =
          algebraMap F (v.adicCompletion F) x at h1
        have hgb : g.val.val.2 ⟨v, hv⟩ = (bg ⟨v, hv⟩).val.val := by
          have := congrArg (fun a : ((w : S) → w.val.adicCompletion F)ˣ ↦ a.val ⟨v, hv⟩) hbg
          exact this.symm
        have hhb : (h.val⁻¹).val.2 ⟨v, hv⟩ = (bh ⟨v, hv⟩).inv.val := by
          have := congrArg (fun a : ((w : S) → w.val.adicCompletion F)ˣ ↦ a.inv ⟨v, hv⟩) hbh
          exact this.symm
        rw [← h1, hgb, hhb]
      have hmem_unit : Units.mk0 (algebraMap F (v.adicCompletion F) x)
          ((map_ne_zero_iff _ (RingHom.injective _)).mpr hxne) ∈
            (v.adicCompletionIntegers F).units := by
        refine ⟨?_, ?_⟩
        · change algebraMap F (v.adicCompletion F) x ∈ v.adicCompletionIntegers F
          rw [hcoord]
          exact mul_mem (bg ⟨v, hv⟩).val.property (bh ⟨v, hv⟩).inv.property
        · change (algebraMap F (v.adicCompletion F) x)⁻¹ ∈ v.adicCompletionIntegers F
          rw [hcoord, mul_inv]
          have hinv1 : ((bg ⟨v, hv⟩).val.val)⁻¹ = (bg ⟨v, hv⟩).inv.val :=
            inv_eq_of_mul_eq_one_right (congrArg Subtype.val (bg ⟨v, hv⟩).val_inv)
          have hinv2 : ((bh ⟨v, hv⟩).inv.val)⁻¹ = (bh ⟨v, hv⟩).val.val :=
            inv_eq_of_mul_eq_one_right (congrArg Subtype.val (bh ⟨v, hv⟩).inv_val)
          rw [hinv1, hinv2]
          exact mul_mem (bg ⟨v, hv⟩).inv.property (bh ⟨v, hv⟩).val.property
      have hv1 : Valued.v (algebraMap F (v.adicCompletion F) x) = 1 :=
        (HeightOneSpectrum.adicCompletionIntegers.mem_units_iff_valued_eq_one
          (a := Units.mk0 (algebraMap F (v.adicCompletion F) x)
            ((map_ne_zero_iff _ (RingHom.injective _)).mpr hxne))).mp hmem_unit
      have hv1' : v.valuation F x = 1 :=
        (HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v x).symm.trans hv1
      exact ⟨hv1'.le, by rw [map_inv₀, hv1', inv_one]⟩
    · exact ⟨u.val.property v hv, by
        have hinv : u.inv.val = x⁻¹ :=
          (inv_eq_of_mul_eq_one_right (congrArg Subtype.val u.val_inv)).symm
        rw [← hinv]
        exact u.inv.property v hv⟩
  obtain ⟨y, hy⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one F x fun v ↦ (hval_le_one v).1
  obtain ⟨z, hz⟩ :=
    HeightOneSpectrum.mem_integers_of_valuation_le_one F x⁻¹ fun v ↦ (hval_le_one v).2
  let ε : (𝓞 F)ˣ := ⟨y, z,
    (IsFractionRing.injective (𝓞 F) F) (by rw [map_mul, hy, hz, mul_inv_cancel₀ hxne, map_one]),
    (IsFractionRing.injective (𝓞 F) F) (by rw [map_mul, hz, hy, inv_mul_cancel₀ hxne, map_one])⟩
  have hεx : algebraMap (𝓞 F) F ε.val = x := hy
  -- Logarithmic basis coordinates are integers of absolute value less than one, so `ε` is torsion.
  obtain ⟨gInf, hgInf, hggInf⟩ := hg.1
  obtain ⟨hInf, hhInf, hhhInf⟩ := hh.1
  let a : ℝ := 1 / (4 * (Units.torsionOrder F : ℝ) * ((k : ℝ) + 1))
  obtain ⟨tg, htg, htg_eq⟩ := hgInf.1
  obtain ⟨th, hth, hth_eq⟩ := hhInf.1
  have hinf_eq : gInf.val * hInf.val⁻¹ =
      Units.map (RingHom.toMonoidHom
        (RingHom.comp (algebraMap F (InfiniteAdeleRing F)) (algebraMap (𝓞 F) F))) ε := by
    apply Units.ext
    funext w
    have h1 := congrArg (fun q : Iₛ ↦ q.val.1 w) hu
    change g.val.val.1 w * (h.val⁻¹).val.1 w = algebraMap F w.Completion x at h1
    have h2 : gInf.val.val w = g.val.val.1 w :=
      congrArg (fun q : (InfiniteAdeleRing F)ˣ ↦ q.val w) hggInf
    have h3 : (hInf.val⁻¹).val w = (h.val⁻¹).val.1 w :=
      congrArg (fun q : (InfiniteAdeleRing F)ˣ ↦ (q⁻¹).val w) hhhInf
    change gInf.val.val w * (hInf.val⁻¹).val w =
      algebraMap F w.Completion (algebraMap (𝓞 F) F ε.val)
    rw [h2, h3, h1, hεx]
  let B₀ := (b.map (Units.logEmbeddingEquiv F)).ofZLatticeBasis ℝ (Units.unitLattice F)
  have hB₀ (i : Fin (Units.rank F)) : Units.logEmbeddingQuot F (b i) = B₀ i := by
    rw [Module.Basis.ofZLatticeBasis_apply]
    rfl
  let c : Fin (Units.rank F) → ℤ := b.equivFun (Additive.ofMul (QuotientGroup.mk ε))
  have hc_sum : Units.logEmbedding F (Additive.ofMul ε) = ∑ i, (c i : ℝ) • B₀ i := by
    have h1 := b.sum_equivFun (Additive.ofMul (QuotientGroup.mk ε))
    have h2 := congrArg (Units.logEmbeddingQuot F) h1
    simp only [map_sum, map_zsmul] at h2
    change ∑ i, c i • Units.logEmbeddingQuot F (b i) = Units.logEmbedding F (Additive.ofMul ε) at h2
    rw [← h2]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hB₀ i, Int.cast_smul_eq_zsmul]
  have hdiff_sum : Units.logEmbedding F (Additive.ofMul ε) = ∑ i, (tg i - th i) • B₀ i := by
    funext w
    rw [regulator_eq_infiniteIdeleLog F ε w, ← hinf_eq, infiniteIdeleLog_mul]
    have hinv_log : infiniteIdeleLog F hInf.val⁻¹ = -infiniteIdeleLog F hInf.val := by
      let L : (InfiniteAdeleRing F)ˣ →* Multiplicative (InfinitePlace F → ℝ) :=
        MonoidHom.mk' (fun q ↦ Multiplicative.ofAdd (infiniteIdeleLog F q))
          (infiniteIdeleLog_mul F)
      exact map_inv L hInf.val
    rw [Pi.add_apply, hinv_log, Pi.neg_apply, ← sub_eq_add_neg, htg_eq w, hth_eq w,
      ← Finset.sum_sub_distrib]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← hB₀, sub_mul]
  have hct (i : Fin (Units.rank F)) : (c i : ℝ) = tg i - th i := by
    have hrepr := congrArg B₀.equivFun (hc_sum.symm.trans hdiff_sum)
    have h1 := congrFun hrepr i
    simpa only [map_sum, map_smul, B₀.equivFun_self, Finset.sum_apply, Pi.smul_apply,
      Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true] using h1
  have hwn : (1 : ℝ) ≤ Units.torsionOrder F := by exact_mod_cast Units.torsionOrder_pos F
  have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have ha_lt : 2 * a < 1 := by
    dsimp only [a]
    have hden : (4 : ℝ) ≤ 4 * (Units.torsionOrder F : ℝ) * ((k : ℝ) + 1) := by nlinarith
    rw [mul_one_div, div_lt_one (by linarith)]
    linarith
  have hc0 : c = 0 := by
    funext i
    have habs : |(c i : ℝ)| < 1 := by
      rw [hct i]
      calc |tg i - th i| ≤ |tg i| + |th i| := abs_sub _ _
        _ < a + a := add_lt_add (htg i) (hth i)
        _ = 2 * a := (two_mul a).symm
        _ < 1 := ha_lt
    have habsZ : |c i| < 1 := by exact_mod_cast habs
    rw [abs_lt] at habsZ
    change c i = 0
    omega
  have hε_tors : ε ∈ Units.torsion F := by
    have hq : Additive.ofMul (QuotientGroup.mk ε : (𝓞 F)ˣ ⧸ Units.torsion F) = 0 :=
      b.equivFun.injective (hc0.trans (map_zero _).symm)
    exact (QuotientGroup.eq_one_iff ε).mp hq
  -- At any infinite place, positive real sign or small complex angle forces `ε = 1`.
  obtain ⟨v⟩ := (inferInstance : Nonempty (InfinitePlace F))
  have hpow : ε ^ Units.torsionOrder F = 1 := Units.pow_torsionOrder_eq_one F hε_tors
  have hε1 : ε = 1 := by
    by_cases hv : v.IsReal
    · let eR := InfinitePlace.Completion.extensionEmbeddingOfIsReal hv
      let r : ℝ := eR (algebraMap F v.Completion x)
      have hr_eq : r = eR (gInf.val.val v) * (eR (hInf.val.val v))⁻¹ := by
        have h1 := congrArg (fun q : (InfiniteAdeleRing F)ˣ ↦ eR (q.val v)) hinf_eq
        have hinv : eR ((hInf.val⁻¹).val v) = (eR (hInf.val.val v))⁻¹ := by
          have := congrArg (fun q : v.Completion ↦ eR q)
            (congrArg (fun q : InfiniteAdeleRing F ↦ q v) hInf.val.val_inv)
          rw [Pi.mul_apply, Pi.one_apply, map_mul, map_one] at this
          exact (inv_eq_of_mul_eq_one_right (by simpa using this)).symm
        change eR (gInf.val.val v * (hInf.val⁻¹).val v) =
          eR (algebraMap F v.Completion (algebraMap (𝓞 F) F ε.val)) at h1
        rw [map_mul, hinv, hεx] at h1
        exact h1.symm
      have hr_pos : 0 < r := by
        rw [hr_eq]
        exact mul_pos (hgInf.2.1 v hv) (inv_pos.mpr (hhInf.2.1 v hv))
      have hr_pow : r ^ Units.torsionOrder F = 1 := by
        have : r = eR (algebraMap F v.Completion (algebraMap (𝓞 F) F ε.val)) := by rw [hεx]
        rw [this, ← map_pow, ← map_pow, ← map_pow, ← Units.val_pow_eq_pow_val, hpow,
          Units.val_one, map_one, map_one, map_one]
      have hr1 : r = 1 :=
        (pow_left_inj₀ hr_pos.le zero_le_one (Units.torsionOrder_ne_zero F)).mp
          (hr_pow.trans (one_pow _).symm)
      have hx1 : x = 1 :=
        (RingHom.injective (algebraMap F v.Completion))
          ((RingHom.injective eR) (hr1.trans (map_one _).symm) |>.trans (map_one _).symm)
      exact Units.ext ((IsFractionRing.injective (𝓞 F) F) (hεx.trans (hx1.trans (map_one _).symm)))
    · have hvc : v.IsComplex := InfinitePlace.not_isReal_iff_isComplex.mp hv
      let eC := InfinitePlace.Completion.extensionEmbedding v
      let z₁ : ℂ := eC (gInf.val.val v)
      let z₂ : ℂ := eC (hInf.val.val v)
      let ζ : ℂ := eC (algebraMap F v.Completion x)
      have hz₁_ne : z₁ ≠ 0 := (map_ne_zero eC).mpr
        (Units.map (Pi.evalRingHom InfinitePlace.Completion v).toMonoidHom gInf.val).ne_zero
      have hz₂_ne : z₂ ≠ 0 := (map_ne_zero eC).mpr
        (Units.map (Pi.evalRingHom InfinitePlace.Completion v).toMonoidHom hInf.val).ne_zero
      have hζ_eq : ζ = z₁ / z₂ := by
        have h1 := congrArg (fun q : (InfiniteAdeleRing F)ˣ ↦ eC (q.val v)) hinf_eq
        have hinv : eC ((hInf.val⁻¹).val v) = z₂⁻¹ := by
          have := congrArg (fun q : v.Completion ↦ eC q)
            (congrArg (fun q : InfiniteAdeleRing F ↦ q v) hInf.val.val_inv)
          rw [Pi.mul_apply, Pi.one_apply, map_mul, map_one] at this
          exact (inv_eq_of_mul_eq_one_right (by simpa [z₂] using this)).symm
        change eC (gInf.val.val v * (hInf.val⁻¹).val v) =
          eC (algebraMap F v.Completion (algebraMap (𝓞 F) F ε.val)) at h1
        rw [map_mul, hinv, hεx, ← div_eq_mul_inv] at h1
        exact h1.symm
      have hζ_pow : ζ ^ Units.torsionOrder F = 1 := by
        have : ζ = eC (algebraMap F v.Completion (algebraMap (𝓞 F) F ε.val)) := by rw [hεx]
        rw [this, ← map_pow, ← map_pow, ← map_pow, ← Units.val_pow_eq_pow_val, hpow,
          Units.val_one, map_one, map_one, map_one]
      have hζ_norm : ‖ζ‖ = 1 :=
        Complex.norm_eq_one_of_pow_eq_one hζ_pow (Units.torsionOrder_ne_zero F)
      have hζ_ang : (ζ.arg : Real.Angle) = ((z₁.arg - z₂.arg : ℝ) : Real.Angle) := by
        rw [hζ_eq, Complex.arg_div_coe_angle hz₁_ne hz₂_ne, Real.Angle.coe_sub]
      have hmul_ang : ((((Units.torsionOrder F : ℝ) * (z₁.arg - z₂.arg)) : ℝ) : Real.Angle) =
          ((0 : ℝ) : Real.Angle) := by
        rw [Real.Angle.natCast_mul_eq_nsmul, ← hζ_ang, ← Complex.arg_pow_coe_angle,
          hζ_pow, Complex.arg_one]
      have hbound : |(Units.torsionOrder F : ℝ) * (z₁.arg - z₂.arg)| < Real.pi := by
        have hwpos : (0 : ℝ) < Units.torsionOrder F := Nat.cast_pos.mpr (Units.torsionOrder_pos F)
        rw [abs_mul, abs_of_pos hwpos]
        have h1 : |z₁.arg| < a := hgInf.2.2 v hvc
        have h2 : |z₂.arg| < a := hhInf.2.2 v hvc
        have hsum : (Units.torsionOrder F : ℝ) * (a + a) = 1 / (2 * ((k : ℝ) + 1)) := by
          dsimp only [a]
          field_simp [hwpos.ne']
          ring
        calc (Units.torsionOrder F : ℝ) * |z₁.arg - z₂.arg|
            ≤ (Units.torsionOrder F : ℝ) * (|z₁.arg| + |z₂.arg|) := by
              gcongr; exact abs_sub _ _
          _ < (Units.torsionOrder F : ℝ) * (a + a) := by gcongr
          _ = 1 / (2 * ((k : ℝ) + 1)) := hsum
          _ ≤ 1 / 2 := by
              apply one_div_le_one_div_of_le (by norm_num)
              linarith
          _ < Real.pi := by linarith [Real.pi_gt_three]
      have hmem_Ico (t : ℝ) (ht : |t| < Real.pi) : t ∈ Ico (-Real.pi) (-Real.pi + 2 * Real.pi) := by
        rw [abs_lt] at ht
        exact ⟨ht.1.le, by linarith [ht.2]⟩
      have hprod0 : (Units.torsionOrder F : ℝ) * (z₁.arg - z₂.arg) = 0 :=
        AddCircle.injOn_coe_Ico (2 * Real.pi) (-Real.pi)
          (hmem_Ico _ hbound) (hmem_Ico 0 (by simpa using Real.pi_pos)) hmul_ang
      have hdiff0 : z₁.arg - z₂.arg = 0 :=
        (mul_eq_zero.mp hprod0).resolve_left (Nat.cast_ne_zero.mpr (Units.torsionOrder_ne_zero F))
      have hζ_arg0 : ζ.arg = 0 := by
        rw [hdiff0] at hζ_ang
        calc ζ.arg = (ζ.arg : Real.Angle).toReal :=
              (Real.Angle.toReal_coe_eq_self_iff.mpr
                ⟨Complex.neg_pi_lt_arg ζ, Complex.arg_le_pi ζ⟩).symm
          _ = ((0 : ℝ) : Real.Angle).toReal := congrArg Real.Angle.toReal hζ_ang
          _ = 0 := by simp
      have hζ1 : ζ = 1 :=
        Complex.ext_norm_arg (by simpa using hζ_norm) (by simpa using hζ_arg0)
      have hx1 : x = 1 :=
        (RingHom.injective (algebraMap F v.Completion))
          ((RingHom.injective eC) (hζ1.trans (map_one _).symm) |>.trans (map_one _).symm)
      exact Units.ext ((IsFractionRing.injective (𝓞 F) F) (hεx.trans (hx1.trans (map_one _).symm)))
  have hu1 : u = 1 := Units.ext (Subtype.ext (by change x = 1; rw [← hεx, hε1]; simp))
  rw [hu1, map_one] at hu
  exact mul_inv_eq_one.mp (Subtype.ext hu)

include hB hbasis in
/-- Paper: Lemma A.5.2.14(2), p. 695. The standard sets in the norm-one S-local class group
form a D′-sequence. -/
theorem standardSLocalQuotientNormOne_isDPrimeSequence
    [MeasurableSpace ((sIdeleQuotientNorm F S).ker)] [BorelSpace ((sIdeleQuotientNorm F S).ker)]
    (μ : Measure (sIdeleQuotientNorm F S).ker) [μ.IsHaarMeasure] :
    IsDPrimeSequence μ U := by
  let : T2Space Iₛ := (sIdeleGroup_description F S).2.1
  let : LocallyCompactSpace Iₛ := (sIdeleGroup_description F S).2.2.1
  let : SecondCountableTopology Iₛ := sIdele_secondCountable F S
  let : SecondCountableTopology Iₛ₁ := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let : BorelSpace Iₛ := sIdele_borelSpace_aux F S
  let : LocallyCompactSpace Iₛ₁ := (isClosed_sIdeleNorm_ker F S).locallyCompactSpace
  have hJclosed : IsClosed ((sIdeleQuotientNorm F S).ker : Set (SIdeleQuotient F S)) :=
    isClosed_singleton.preimage (isProperMap_sIdeleQuotientNorm F S).continuous
  let : LocallyCompactSpace (sIdeleQuotientNorm F S).ker := hJclosed.locallyCompactSpace
  let : SecondCountableTopology (sIdeleQuotientNorm F S).ker :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let q₁ := normOneSIdeleQuotientMap F S
  let K := q₁.ker
  let : DiscreteTopology K := discreteTopology_normOneSIdeleQuotientMap_ker F S
  let : MeasurableSpace K := borel _
  let : BorelSpace K := ⟨rfl⟩
  let : (Measure.count : Measure K).IsHaarMeasure := isHaarMeasure_count_discrete
  have hSES : TopologicalGroup.IsSES K.subtype q₁ :=
    { isClosedEmbedding := (isClosed_normOneSIdeleQuotientMap_ker F S).isClosedEmbedding_subtypeVal
      isOpenQuotientMap := isOpenQuotientMap_normOneSIdeleQuotientMap F S
      mulExact := by
        rw [MonoidHom.mulExact_iff]
        simp [K] }
  let μ₁ : Measure Iₛ₁ := hSES.inducedMeasure Measure.count μ
  let : μ₁.IsHaarMeasure := hSES.isHaarMeasure_inducedMeasure Measure.count μ
  let U₁ := standardSLocalNormOne F b S B
  have hD₁ : IsDPrimeSequence μ₁ U₁ :=
    isDPrimeSequence_sLocalIdeleLogNeighborhood F b S B hB hbasis μ₁
  have hU₁_open (k : ℕ) : IsOpen (U₁ k) := standardSLocalNormOne_isOpen F b S B hB hbasis k
  have hU_open (k : ℕ) : IsOpen (U k) :=
    (isOpenQuotientMap_normOneSIdeleQuotientMap F S).isOpenMap _ (hU₁_open k)
  have hmeas_eq (k : ℕ) : μ (U k) = μ₁ (U₁ k) :=
    isSES_inducedMeasure_apply_of_isOpen_injOn hSES μ (hU₁_open k)
      (injOn_normOneSIdeleQuotientMap_standardSLocalNormOne F b S B k)
  let C : ℝ := (2 : ℝ) ^ (Units.rank F + InfinitePlace.nrComplexPlaces F) + 1
  have hC : (2 : ℝ) ^ (Units.rank F + InfinitePlace.nrComplexPlaces F) < C := by
    dsimp only [C]; linarith
  refine ⟨⟨fun k ↦ ?_, fun i j hij ↦ image_mono (hD₁.1.2.1 hij), C, by positivity, fun k ↦ ?_⟩,
    fun W hW ↦ ?_⟩
  · refine ⟨⟨1, (hD₁.1.1 k).1, map_one q₁⟩, (hU_open k).measurableSet.nullMeasurableSet, ?_, ?_⟩
    · rw [hmeas_eq k]; exact (hD₁.1.1 k).2.2.1
    · rw [hmeas_eq k]; exact (hD₁.1.1 k).2.2.2
  · have h1k : 1 ∈ U k := ⟨1, (hD₁.1.1 k).1, map_one q₁⟩
    refine ⟨(hU_open k).mul_right.measurableSet.nullMeasurableSet, ?_, ?_⟩
    · exact ((hmeas_eq k).symm ▸ (hD₁.1.1 k).2.2.1).trans_le
        (measure_mono (Set.subset_mul_left _ (by simpa using h1k)))
    · have hdiff_img : U k * (U k)⁻¹ = q₁ '' (U₁ k * (U₁ k)⁻¹) := by
        change (q₁ '' U₁ k) * (q₁ '' U₁ k)⁻¹ = q₁ '' (U₁ k * (U₁ k)⁻¹)
        rw [← Set.image_inv, Set.image_mul]
      calc μ (U k * (U k)⁻¹) = μ (q₁ '' (U₁ k * (U₁ k)⁻¹)) := by rw [hdiff_img]
        _ ≤ μ₁ (U₁ k * (U₁ k)⁻¹) :=
            isSES_measure_image_le_inducedMeasure_of_isOpen hSES μ (hU₁_open k).mul_right
        _ < ENNReal.ofReal C * μ₁ (U₁ k) :=
            standardSLocalNormOne_doubling F b S B hB hbasis μ₁ hC k
        _ = ENNReal.ofReal C * μ (U k) := by rw [hmeas_eq k]
  · have hpreW : q₁ ⁻¹' W ∈ 𝓝 (1 : Iₛ₁) :=
      (isOpenQuotientMap_normOneSIdeleQuotientMap F S).continuous.continuousAt.preimage_mem_nhds
        (by simpa only [map_one] using hW)
    obtain ⟨k, hk⟩ := hD₁.2 _ hpreW
    exact ⟨k, image_subset_iff.mpr hk⟩

include hB hbasis in
/-- Paper: Lemma A.5.2.14(2), p. 695. The standard sets in the norm-one S-local class group
are open. -/
theorem standardSLocalQuotientNormOne_isOpen (k : ℕ) : IsOpen (U k) :=
  (isOpenQuotientMap_normOneSIdeleQuotientMap F S).isOpenMap _
    (standardSLocalNormOne_isOpen F b S B hB hbasis k)

include hB hbasis in
/-- Paper: Lemma A.5.2.14(2), p. 695. The standard sets in the norm-one S-local class group
are symmetric. -/
theorem standardSLocalQuotientNormOne_inv (k : ℕ) : (U k)⁻¹ = U k := by
  change (normOneSIdeleQuotientMap F S '' standardSLocalNormOne F b S B k)⁻¹ =
    normOneSIdeleQuotientMap F S '' standardSLocalNormOne F b S B k
  rw [← Set.image_inv, standardSLocalNormOne_inv F b S B hB hbasis k]

include hB hbasis in
/-- Paper: Remark A.5.2.19, p. 698. For the norm-one S-local class group every constant above
2^m satisfies the strict doubling inequality, where m counts the log and angular coordinates. -/
theorem standardSLocalQuotientNormOne_doubling
    [MeasurableSpace ((sIdeleQuotientNorm F S).ker)] [BorelSpace ((sIdeleQuotientNorm F S).ker)]
    (μ : Measure (sIdeleQuotientNorm F S).ker) [μ.IsHaarMeasure]
    {C : ℝ} (hC : (2 : ℝ) ^ (Units.rank F + InfinitePlace.nrComplexPlaces F) < C) (k : ℕ) :
    μ (U k * (U k)⁻¹) < ENNReal.ofReal C * μ (U k) := by
  let : T2Space Iₛ := (sIdeleGroup_description F S).2.1
  let : LocallyCompactSpace Iₛ := (sIdeleGroup_description F S).2.2.1
  let : SecondCountableTopology Iₛ := sIdele_secondCountable F S
  let : SecondCountableTopology Iₛ₁ := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let : BorelSpace Iₛ := sIdele_borelSpace_aux F S
  let : LocallyCompactSpace Iₛ₁ := (isClosed_sIdeleNorm_ker F S).locallyCompactSpace
  have hJclosed : IsClosed ((sIdeleQuotientNorm F S).ker : Set (SIdeleQuotient F S)) :=
    isClosed_singleton.preimage (isProperMap_sIdeleQuotientNorm F S).continuous
  let : LocallyCompactSpace (sIdeleQuotientNorm F S).ker := hJclosed.locallyCompactSpace
  let : SecondCountableTopology (sIdeleQuotientNorm F S).ker :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let q₁ := normOneSIdeleQuotientMap F S
  let K := q₁.ker
  let : DiscreteTopology K := discreteTopology_normOneSIdeleQuotientMap_ker F S
  let : MeasurableSpace K := borel _
  let : BorelSpace K := ⟨rfl⟩
  let : (Measure.count : Measure K).IsHaarMeasure := isHaarMeasure_count_discrete
  have hSES : TopologicalGroup.IsSES K.subtype q₁ :=
    { isClosedEmbedding := (isClosed_normOneSIdeleQuotientMap_ker F S).isClosedEmbedding_subtypeVal
      isOpenQuotientMap := isOpenQuotientMap_normOneSIdeleQuotientMap F S
      mulExact := by
        rw [MonoidHom.mulExact_iff]
        simp [K] }
  let μ₁ : Measure Iₛ₁ := hSES.inducedMeasure Measure.count μ
  let : μ₁.IsHaarMeasure := hSES.isHaarMeasure_inducedMeasure Measure.count μ
  let U₁ := standardSLocalNormOne F b S B k
  have hU₁_open : IsOpen U₁ := standardSLocalNormOne_isOpen F b S B hB hbasis k
  have hU₁_inj : U₁.InjOn q₁ := injOn_normOneSIdeleQuotientMap_standardSLocalNormOne F b S B k
  have hmeas_eq : μ (U k) = μ₁ U₁ :=
    isSES_inducedMeasure_apply_of_isOpen_injOn hSES μ hU₁_open hU₁_inj
  have hdiff_img : U k * (U k)⁻¹ = q₁ '' (U₁ * U₁⁻¹) := by
    change (q₁ '' U₁) * (q₁ '' U₁)⁻¹ = q₁ '' (U₁ * U₁⁻¹)
    rw [← Set.image_inv, Set.image_mul]
  have hdiff_le : μ (q₁ '' (U₁ * U₁⁻¹)) ≤ μ₁ (U₁ * U₁⁻¹) :=
    isSES_measure_image_le_inducedMeasure_of_isOpen hSES μ hU₁_open.mul_right
  calc μ (U k * (U k)⁻¹) = μ (q₁ '' (U₁ * U₁⁻¹)) := by rw [hdiff_img]
    _ ≤ μ₁ (U₁ * U₁⁻¹) := hdiff_le
    _ < ENNReal.ofReal C * μ₁ U₁ :=
        standardSLocalNormOne_doubling F b S B hB hbasis μ₁ hC k
    _ = ENNReal.ofReal C * μ (U k) := by rw [hmeas_eq]

end

section

local notation "U" => standardSLocal F b S B τ

include hB hbasis hτ hsec in
/-- Paper: Lemma A.5.2.15, p. 696. The standard sets in the full S-ideles
form a D′-sequence. -/
theorem standardSLocal_isDPrimeSequence (μ : Measure Iₛ) [μ.IsHaarMeasure] :
    IsDPrimeSequence μ U := by
  let : T2Space Iₛ := (sIdeleGroup_description F S).2.1
  let : LocallyCompactSpace Iₛ := (sIdeleGroup_description F S).2.2.1
  let : SecondCountableTopology Iₛ := sIdele_secondCountable F S
  let : BorelSpace Iₛ := sIdele_borelSpace_aux F S
  let : LocallyCompactSpace Iₛ₁ := (isClosed_sIdeleNorm_ker F S).locallyCompactSpace
  exact normSectionNeighborhood_isDPrimeSequence (sIdeleNorm_continuous F S) hτ hsec
    (standardSLocalNormOne F b S B) Measure.haar
    (isDPrimeSequence_sLocalIdeleLogNeighborhood F b S B hB hbasis Measure.haar) μ

include hB hbasis hτ hsec in
/-- Paper: Lemma A.5.2.15, p. 696. The standard sets in the full S-ideles
are open. -/
theorem standardSLocal_isOpen (k : ℕ) : IsOpen (U k) :=
  normSectionNeighborhood_isOpen (sIdeleNorm_continuous F S) hτ hsec
    (standardSLocalNormOne F b S B) k (standardSLocalNormOne_isOpen F b S B hB hbasis k)

include hB hbasis hτ hsec in
/-- Paper: Lemma A.5.2.15, p. 696. The standard sets in the full S-ideles
are symmetric. -/
theorem inv_sLocalNormSectionNeighborhood (k : ℕ) : (U k)⁻¹ = U k :=
  normSectionNeighborhood_inv (sIdeleNorm_continuous F S) hτ hsec
    (standardSLocalNormOne F b S B) k (standardSLocalNormOne_inv F b S B hB hbasis k)

include hB hbasis hτ hsec in
/-- Paper: Remark A.5.2.19, p. 698. Doubling each continuous interval multiplies
the Haar measure of the box by two per coordinate. The finite subgroup contributes factor one. -/
theorem standardSLocal_measure_mul_inv (μ : Measure Iₛ) [μ.IsHaarMeasure] (k : ℕ) :
    μ (U k * (U k)⁻¹) = (2 : ℝ≥0∞) ^ (Units.rank F + InfinitePlace.nrComplexPlaces F + 1) * μ (U k) := by
  let : T2Space Iₛ := (sIdeleGroup_description F S).2.1
  let : LocallyCompactSpace Iₛ := (sIdeleGroup_description F S).2.2.1
  let : SecondCountableTopology Iₛ := sIdele_secondCountable F S
  let : BorelSpace Iₛ := sIdele_borelSpace_aux F S
  let : LocallyCompactSpace Iₛ₁ := (isClosed_sIdeleNorm_ker F S).locallyCompactSpace
  exact normSectionNeighborhood_measure_mul_inv (sIdeleNorm_continuous F S) hτ hsec
    (standardSLocalNormOne F b S B) k (Units.rank F + InfinitePlace.nrComplexPlaces F) Measure.haar
    (standardSLocalNormOne_measure_mul_inv F b S B hB hbasis Measure.haar k) μ

include hB hbasis hτ hsec in
/-- Paper: Remark A.5.2.19, p. 698. For the full S-ideles every constant above
2^(m+1) satisfies the strict doubling inequality, since the log norm adds one coordinate. -/
theorem standardSLocal_doubling (μ : Measure Iₛ) [μ.IsHaarMeasure]
    {C : ℝ} (hC : (2 : ℝ) ^ (Units.rank F + InfinitePlace.nrComplexPlaces F + 1) < C) (k : ℕ) :
    μ (U k * (U k)⁻¹) < ENNReal.ofReal C * μ (U k) := by
  have hD := (standardSLocal_isDPrimeSequence F b S B τ hB hbasis hτ hsec μ).1.1 k
  rw [standardSLocal_measure_mul_inv F b S B τ hB hbasis hτ hsec μ k]
  refine ENNReal.mul_lt_mul_left hD.2.2.1.ne' hD.2.2.2.ne ?_
  have hpow : (2 : ℝ≥0∞) ^ (Units.rank F + InfinitePlace.nrComplexPlaces F + 1) =
      ENNReal.ofReal ((2 : ℝ) ^ (Units.rank F + InfinitePlace.nrComplexPlaces F + 1)) := by
    rw [ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
  rw [hpow]
  exact (ENNReal.ofReal_lt_ofReal_iff (lt_trans (by positivity) hC)).mpr hC

end

section

local notation "U" => standardSLocalQuotient F b S B τ

include hB hbasis hτ hsec in
/-- Paper: Lemma A.5.2.15, p. 696. The standard sets in the full S-local class group
form a D′-sequence. -/
theorem standardSLocalQuotient_isDPrimeSequence
    [MeasurableSpace (SIdeleQuotient F S)] [BorelSpace (SIdeleQuotient F S)]
    (μ : Measure (SIdeleQuotient F S)) [μ.IsHaarMeasure] :
    IsDPrimeSequence μ U := by
  let q := QuotientGroup.mk' (sProjectedDiagonal F S)
  let τQ : ℝ≥0ˣ →* SIdeleQuotient F S := q.comp τ
  have hτQ : Continuous τQ := QuotientGroup.continuous_mk.comp hτ
  have hsecQ : RightInverse τQ (sIdeleQuotientNorm F S) := fun t ↦ by
    change sIdeleQuotientNorm F S (QuotientGroup.mk (τ t)) = t
    rw [sIdeleQuotientNorm_mk, hsec t]
  have hJclosed : IsClosed ((sIdeleQuotientNorm F S).ker : Set (SIdeleQuotient F S)) :=
    isClosed_singleton.preimage (isProperMap_sIdeleQuotientNorm F S).continuous
  let : LocallyCompactSpace (sIdeleQuotientNorm F S).ker := hJclosed.locallyCompactSpace
  have heq : U = normSectionNeighborhood τQ
      (fun j ↦ (sIdeleQuotientNorm F S).ker.subtype '' standardSLocalQuotientNormOne F b S B j) := by
    funext k
    ext x
    simp only [standardSLocalQuotient, standardSLocal, standardSLocalQuotientNormOne,
      normSectionNeighborhood, Set.mem_image, Set.mem_mul]
    constructor
    · rintro ⟨_, ⟨_, ⟨t, ht, rfl⟩, _, ⟨h, hh, rfl⟩, rfl⟩, rfl⟩
      exact ⟨q (τ t), ⟨t, ht, rfl⟩, QuotientGroup.mk h.val,
        ⟨⟨QuotientGroup.mk h.val, (sIdeleQuotientNorm_mk F S h.val).trans h.property⟩,
          ⟨h, hh, rfl⟩, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨t, ht, rfl⟩, _, ⟨_, ⟨h, hh, rfl⟩, rfl⟩, rfl⟩
      exact ⟨τ t * h.val, ⟨τ t, ⟨t, ht, rfl⟩, h.val, ⟨h, hh, rfl⟩, rfl⟩, rfl⟩
  rw [heq]
  exact normSectionNeighborhood_isDPrimeSequence (isProperMap_sIdeleQuotientNorm F S).continuous
    hτQ hsecQ (standardSLocalQuotientNormOne F b S B) Measure.haar
    (standardSLocalQuotientNormOne_isDPrimeSequence F b S B hB hbasis Measure.haar) μ

include hB hbasis hτ hsec in
/-- Paper: Lemma A.5.2.15, p. 696. The standard sets in the full S-local class group
are open. -/
theorem standardSLocalQuotient_isOpen (k : ℕ) : IsOpen (U k) :=
  QuotientGroup.isOpenMap_coe _ (standardSLocal_isOpen F b S B τ hB hbasis hτ hsec k)

include hB hbasis hτ hsec in
/-- Paper: Lemma A.5.2.15, p. 696. The standard sets in the full S-local class group
are symmetric. -/
theorem standardSLocalQuotient_inv (k : ℕ) : (U k)⁻¹ = U k := by
  change (QuotientGroup.mk' (sProjectedDiagonal F S) '' standardSLocal F b S B τ k)⁻¹ =
    QuotientGroup.mk' (sProjectedDiagonal F S) '' standardSLocal F b S B τ k
  rw [← Set.image_inv, inv_sLocalNormSectionNeighborhood F b S B τ hB hbasis hτ hsec k]

include hB hbasis hτ hsec in
/-- Paper: Remark A.5.2.19, p. 698. For the full S-local class group every constant above
2^(m+1) satisfies the strict doubling inequality, since the log norm adds one coordinate. -/
theorem standardSLocalQuotient_doubling
    [MeasurableSpace (SIdeleQuotient F S)] [BorelSpace (SIdeleQuotient F S)]
    (μ : Measure (SIdeleQuotient F S)) [μ.IsHaarMeasure]
    {C : ℝ} (hC : (2 : ℝ) ^ (Units.rank F + InfinitePlace.nrComplexPlaces F + 1) < C) (k : ℕ) :
    μ (U k * (U k)⁻¹) < ENNReal.ofReal C * μ (U k) := by
  let q := QuotientGroup.mk' (sProjectedDiagonal F S)
  let τQ : ℝ≥0ˣ →* SIdeleQuotient F S := q.comp τ
  have hτQ : Continuous τQ := QuotientGroup.continuous_mk.comp hτ
  have hsecQ : RightInverse τQ (sIdeleQuotientNorm F S) := fun t ↦ by
    change sIdeleQuotientNorm F S (QuotientGroup.mk (τ t)) = t
    rw [sIdeleQuotientNorm_mk, hsec t]
  have hJclosed : IsClosed ((sIdeleQuotientNorm F S).ker : Set (SIdeleQuotient F S)) :=
    isClosed_singleton.preimage (isProperMap_sIdeleQuotientNorm F S).continuous
  let : LocallyCompactSpace (sIdeleQuotientNorm F S).ker := hJclosed.locallyCompactSpace
  let : SecondCountableTopology (sIdeleQuotientNorm F S).ker :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let : BorelSpace ℝ≥0ˣ := borelSpace_nnreal_units
  let : SecondCountableTopology ℝ≥0ˣ := Units.isEmbedding_val₀.secondCountableTopology
  let : positiveRealHaar.IsHaarMeasure := positiveRealHaar_isHaarMeasure_of_lebesgue
  let V := standardSLocalQuotientNormOne F b S B
  have heq : U k = normSectionNeighborhood τQ
      (fun j ↦ (sIdeleQuotientNorm F S).ker.subtype '' V j) k := by
    ext x
    simp only [standardSLocalQuotient, standardSLocal, V, standardSLocalQuotientNormOne,
      normSectionNeighborhood, Set.mem_image, Set.mem_mul]
    constructor
    · rintro ⟨_, ⟨_, ⟨t, ht, rfl⟩, _, ⟨h, hh, rfl⟩, rfl⟩, rfl⟩
      exact ⟨q (τ t), ⟨t, ht, rfl⟩, QuotientGroup.mk h.val,
        ⟨⟨QuotientGroup.mk h.val, (sIdeleQuotientNorm_mk F S h.val).trans h.property⟩,
          ⟨h, hh, rfl⟩, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨t, ht, rfl⟩, _, ⟨_, ⟨h, hh, rfl⟩, rfl⟩, rfl⟩
      exact ⟨τ t * h.val, ⟨τ t, ⟨t, ht, rfl⟩, h.val, ⟨h, hh, rfl⟩, rfl⟩, rfl⟩
  let e := normSectionEquiv (isProperMap_sIdeleQuotientNorm F S).continuous hτQ hsecQ
  let μ₁ : Measure (sIdeleQuotientNorm F S).ker := Measure.haar
  let μ_prod : Measure (ℝ≥0ˣ × (sIdeleQuotientNorm F S).ker) := positiveRealHaar.prod μ₁
  let : μ_prod.IsHaarMeasure := Measure.prod.instIsHaarMeasure positiveRealHaar μ₁
  let μ₀ : Measure (SIdeleQuotient F S) := μ_prod.map e
  let : μ₀.IsHaarMeasure := e.isHaarMeasure_map μ_prod
  have hemb : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  have hmap_apply (s : Set (ℝ≥0ˣ × (sIdeleQuotientNorm F S).ker)) : μ₀ (e '' s) = μ_prod s := by
    rw [hemb.map_apply, Set.preimage_image_eq s e.injective]
  let c := Measure.haarScalarFactor μ μ₀
  have hμeq : μ = c • μ₀ := Measure.isMulLeftInvariant_eq_smul μ μ₀
  have hc0 : (c : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr
    (Measure.haarScalarFactor_pos_of_isHaarMeasure μ μ₀).ne'
  have hI := normSectionInterval_isDPrimeSequence.1.1 k
  have hC' : (2 : ℝ) ^ (Units.rank F + InfinitePlace.nrComplexPlaces F) < C / 2 := by
    rw [pow_succ] at hC
    linarith
  have hV_dbl : μ₁ (V k * (V k)⁻¹) < ENNReal.ofReal (C / 2) * μ₁ (V k) :=
    standardSLocalQuotientNormOne_doubling F b S B hB hbasis μ₁ hC' k
  have ha0 : (c : ℝ≥0∞) * (2 * positiveRealHaar (normSectionInterval k)) ≠ 0 :=
    mul_ne_zero hc0 (mul_ne_zero two_ne_zero hI.2.2.1.ne')
  have hatop : (c : ℝ≥0∞) * (2 * positiveRealHaar (normSectionInterval k)) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hI.2.2.2.ne)
  have h2C : (2 : ℝ≥0∞) * ENNReal.ofReal (C / 2) = ENNReal.ofReal C := by
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1; ring
  rw [heq, normSectionNeighborhood_eq_image (isProperMap_sIdeleQuotientNorm F S).continuous hτQ hsecQ V k,
    ← Set.image_inv, ← Set.image_mul, Set.inv_prod, Set.prod_mul_prod_comm, hμeq]
  simp only [Measure.coe_nnreal_smul_apply]
  rw [hmap_apply, hmap_apply, Measure.prod_prod, Measure.prod_prod,
    normSectionInterval_measure_mul_inv k]
  calc (c : ℝ≥0∞) * (2 * positiveRealHaar (normSectionInterval k) * μ₁ (V k * (V k)⁻¹))
      = ((c : ℝ≥0∞) * (2 * positiveRealHaar (normSectionInterval k))) * μ₁ (V k * (V k)⁻¹) := by ring
    _ < ((c : ℝ≥0∞) * (2 * positiveRealHaar (normSectionInterval k))) *
          (ENNReal.ofReal (C / 2) * μ₁ (V k)) :=
        ENNReal.mul_lt_mul_right ha0 hatop hV_dbl
    _ = (2 * ENNReal.ofReal (C / 2)) *
          ((c : ℝ≥0∞) * (positiveRealHaar (normSectionInterval k) * μ₁ (V k))) := by ring
    _ = ENNReal.ofReal C *
          ((c : ℝ≥0∞) * (positiveRealHaar (normSectionInterval k) * μ₁ (V k))) := by rw [h2C]

end

end SLocal

section Global

variable (B : ℕ → OpenSubgroup IntegralUnitsAt(F))

/-- Paper: Definition A.5.2.18(3), p. 698. The global norm-one family in (A.5.2.23)
uses the archimedean boxes and the chosen compact open subgroups in all finite integral units. -/
def standardIdeleNormOne (k : ℕ) : Set I₁ :=
  let insert := fun g : IntegralUnitsAt(F) ↦ RestrictedProduct.mkUnit
    (B := fun v : HeightOneSpectrum (𝓞 F) ↦ v.adicCompletionIntegers F)
    (fun v ↦ (g v).val) (Filter.Eventually.of_forall fun v ↦ (g v).property)
  ideleLogNeighborhood F b (fun j ↦ insert '' (B j : Set _)) k

/-- Paper: Definition A.5.2.18(3), p. 698. The restricted norm-one group carries
the same boxes, pulled back along its inclusion into the norm-one ideles. -/
def standardOutsideNormOne (k : ℕ) : Set Iout₁ :=
  (fun g : Iout₁ ↦ (⟨incl g.val, g.property⟩ : I₁)) ⁻¹' standardIdeleNormOne F b B k

/-- Paper: Definition A.5.2.18(4), p. 698. The norm-one idele class sequence
is the quotient image of the global norm-one boxes. -/
def standardIdeleClassNormOne (k : ℕ) : Set (ideleClassNorm F).ker :=
  (fun g : I₁ ↦ (⟨QuotientGroup.mk g.val, g.property⟩ : (ideleClassNorm F).ker)) ''
    standardIdeleNormOne F b B k

/-- Paper: Definition A.5.2.18(4), p. 698. The restricted norm-one class sequence
uses the quotient by diagonal S-units of the group integral outside S. -/
def standardOutsideClassNormOne (k : ℕ) : Set (sIdeleClassNorm F S).ker :=
  (fun g : Iout₁ ↦ (⟨QuotientGroup.mk g.val, ((sIdeleNorm_spec F S).1 g.val).symm.trans g.property⟩ :
    (sIdeleClassNorm F S).ker)) '' standardOutsideNormOne F b S B k

variable (τ : ℝ≥0ˣ →* IdeleGroup (𝓞 F) F)

/-- Paper: Definition A.5.2.18(1), p. 698. The full idelic boxes in (A.5.2.24)
are products of the global norm-section interval and the global norm-one boxes. -/
def standardIdele (k : ℕ) : Set 𝕀 :=
  normSectionNeighborhood τ (fun j ↦ (ideleNorm F).ker.subtype '' standardIdeleNormOne F b B j) k

/-- Paper: Definition A.5.2.18(1), p. 698. Pull back the full boxes to the ideles
integral and invertible outside S. -/
def standardOutside (k : ℕ) : Set Iout :=
  incl ⁻¹' standardIdele F b B τ k

/-- Paper: Definition A.5.2.18(2), p. 698. The full idele class sequence is the
quotient image of the full global boxes. -/
def standardIdeleClass (k : ℕ) : Set 𝒞 :=
  (QuotientGroup.mk : 𝕀 → 𝒞) '' standardIdele F b B τ k

/-- Paper: Definition A.5.2.18(2), p. 698. The restricted full class sequence is the
image of the restricted full boxes under the quotient by the diagonal S-units. -/
def standardOutsideClass (k : ℕ) : Set (SIdeleClassGroup F S) :=
  (QuotientGroup.mk : Iout → SIdeleClassGroup F S) '' standardOutside F b S B τ k

variable (hB : ∀ k : ℕ, IsCompact (B k : Set IntegralUnitsAt(F)))
variable (hbasis : (𝓝 (1 : IntegralUnitsAt(F))).HasAntitoneBasis (fun k ↦ (B k : Set _)))
variable (hτ : Continuous τ)
variable (hsec : RightInverse τ (ideleNorm F))
variable (hfactor : ∃ τS : ℝ≥0ˣ →* (integralAdelesOutside F S)ˣ, Continuous τS ∧
    (Units.map (integralAdelesOutside F S).subtype.toMonoidHom).comp τS = τ)

/-- Paper: Proof of Lemma A.5.2.17(2), p. 697. A continuous homomorphic norm section
factors through the group of ideles integral and invertible outside any prescribed S. -/
theorem ideleNormSection_factors_outside (hτ : Continuous τ)
    (hsec : RightInverse τ (ideleNorm F)) :
    ∃ τS : ℝ≥0ˣ →* Iout, Continuous τS ∧ (incl).comp τS = τ := by
  let j : Iout →* 𝕀 := incl
  have hj : IsOpenEmbedding j := isOpenEmbedding_integralAdeleUnits F S
  have hclopen : IsClopen (j.range : Set 𝕀) :=
    ⟨j.range.isClosed_of_isOpen hj.isOpen_range, hj.isOpen_range⟩
  let expUnit (x : ℝ) : ℝ≥0ˣ :=
    Units.mk0 (Real.exp x).toNNReal (Real.toNNReal_pos.mpr (Real.exp_pos x)).ne'
  have hexp : Continuous expUnit :=
    Units.isEmbedding_val₀.continuous_iff.mpr
      (continuous_real_toNNReal.comp Real.continuous_exp)
  have hexp_surj : Surjective expUnit := fun t ↦
    ⟨Real.log (t.val : ℝ), Units.ext (NNReal.eq (by
      change ((Real.exp (Real.log (t.val : ℝ))).toNNReal : ℝ) = (t.val : ℝ)
      rw [Real.coe_toNNReal _ (Real.exp_pos _).le,
        Real.exp_log (NNReal.coe_pos.mpr (Units.zero_lt t))]))⟩
  have hpre : (τ ∘ expUnit) ⁻¹' (j.range : Set 𝕀) = univ :=
    (hclopen.preimage (hτ.comp hexp)).eq_univ ⟨0, by
      have hzero : expUnit 0 = 1 := Units.ext (by simp [expUnit])
      change τ (expUnit 0) ∈ j.range
      rw [hzero, map_one]
      exact j.range.one_mem⟩
  have hmem (t : ℝ≥0ˣ) : τ t ∈ j.range := by
    obtain ⟨x, rfl⟩ := hexp_surj t
    change x ∈ (τ ∘ expUnit) ⁻¹' (j.range : Set 𝕀)
    rw [hpre]
    exact mem_univ x
  let e := MonoidHom.ofInjective hj.injective
  let σ := e.symm.toMonoidHom.comp (τ.codRestrict j.range hmem)
  have hσ (t : ℝ≥0ˣ) : j (σ t) = τ t :=
    MonoidHom.apply_ofInjective_symm hj.injective ⟨τ t, hmem t⟩
  refine ⟨σ, hj.isEmbedding.continuous_iff.mpr ?_, MonoidHom.ext hσ⟩
  simpa only [Function.comp_def, hσ] using hτ

/-- Insert the product of local integral unit groups into the finite ideles. -/
private def integralFiniteIdeleInclusion : IntegralUnitsAt(F) →* (FiniteAdeleRing (𝓞 F) F)ˣ where
  toFun g := RestrictedProduct.mkUnit
    (B := fun v : HeightOneSpectrum (𝓞 F) ↦ v.adicCompletionIntegers F)
    (fun v ↦ (g v).val) (Filter.Eventually.of_forall fun v ↦ (g v).property)
  map_one' := Units.ext (by ext v; rfl)
  map_mul' _ _ := Units.ext (by ext v; rfl)

open scoped RestrictedProduct in
/-- The integral finite units form an open subgroup of the finite ideles. -/
private theorem isOpenEmbedding_integralFiniteIdeleInclusion :
    IsOpenEmbedding (integralFiniteIdeleInclusion F) := by
  let K (v : HeightOneSpectrum (𝓞 F)) := v.adicCompletion F
  let O (v : HeightOneSpectrum (𝓞 F)) := v.adicCompletionIntegers F
  have hO (v : HeightOneSpectrum (𝓞 F)) : IsOpen (O v : Set (K v)) :=
    Valued.isOpen_valuationSubring _
  let e := restrictedProductUnitsEquiv O hO
  have h := RestrictedProduct.isOpenEmbedding_structureMap
    (R := fun v ↦ (K v)ˣ) (A := fun v ↦ (O v).units)
    (fun v ↦ Submonoid.isOpen_units (hO v))
  exact e.symm.toHomeomorph.isOpenEmbedding.comp h

local notation "Ninf" => MonoidHom.ker (infiniteIdeleNorm F)
local notation "archProj" => Units.map (RingHom.toMonoidHom (RingHom.fst (InfiniteAdeleRing F)
  (FiniteAdeleRing (𝓞 F) F)))
local notation "finProj" => Units.map (RingHom.toMonoidHom (RingHom.snd (InfiniteAdeleRing F)
  (FiniteAdeleRing (𝓞 F) F)))

/-- Finite integral units contribute one to the idelic norm. -/
private theorem ideleNorm_eq_infinite_of_mem_integralFiniteIdeleInclusion
    (g : 𝕀) (hg : finProj g ∈ (integralFiniteIdeleInclusion F).range) :
    ideleNorm F g = infiniteIdeleNorm F (archProj g) := by
  obtain ⟨u, hu⟩ := hg
  have hfin (v : HeightOneSpectrum (𝓞 F)) : ‖g.val.2 v‖ = 1 := by
    change ‖(finProj g).val v‖ = 1
    rw [← hu]
    exact Valued.toNormedField.norm_eq_one_iff.mpr
      (HeightOneSpectrum.adicCompletionIntegers.mem_units_iff_valued_eq_one.mp (u v).property)
  rw [infiniteIdeleNorm_eq_global]
  let x := Units.map (MonoidHom.inl (InfiniteAdeleRing F) (FiniteAdeleRing (𝓞 F) F)) (archProj g)
  change ideleNorm F g = ideleNorm F x
  apply Units.ext
  apply NNReal.coe_injective
  have hxfin (v : HeightOneSpectrum (𝓞 F)) : x.val.2 v = 1 := rfl
  have hxinf : x.val.1 = g.val.1 := rfl
  rw [((ideleNorm_spec F).1 g).2, ((ideleNorm_spec F).1 x).2, hxinf]
  simp only [hfin, hxfin, norm_one, finprod_one, mul_one]

/-- The open subgroup of the norm-one ideles integral at every finite place
splits into the archimedean norm-one group and the product of finite integral units. -/
private theorem ideleNormOne_openSubgroup_equiv :
    ∃ (H : OpenSubgroup I₁) (e : Ninf × IntegralUnitsAt(F) ≃ₜ* H),
      ∀ (B : ℕ → OpenSubgroup IntegralUnitsAt(F)) (k : ℕ),
        standardIdeleNormOne F b B k =
          H.toSubgroup.subtype '' (e '' (infiniteIdeleLogNeighborhood F b k ×ˢ (B k : Set _))) := by
  let i := integralFiniteIdeleInclusion F
  let p := ContinuousMulEquiv.prodUnits (InfiniteAdeleRing F) (FiniteAdeleRing (𝓞 F) F)
  let f : Ninf × IntegralUnitsAt(F) →* 𝕀 :=
    p.symm.toMonoidHom.comp (MonoidHom.prodMap (Ninf).subtype i)
  have hf_norm (x : Ninf × IntegralUnitsAt(F)) : f x ∈ I₁ :=
    (ideleNorm_eq_infinite_of_mem_integralFiniteIdeleInclusion F (f x) ⟨x.2, rfl⟩).trans x.1.property
  let j := f.codRestrict I₁ hf_norm
  have hf : IsEmbedding f := p.symm.toHomeomorph.isEmbedding.comp
    (IsEmbedding.subtypeVal.prodMap (isOpenEmbedding_integralFiniteIdeleInclusion F).isEmbedding)
  have hj : IsEmbedding j := IsEmbedding.of_comp_iff IsEmbedding.subtypeVal |>.mp hf
  have hrange : (j.range : Set I₁) = (fun g : I₁ ↦ finProj g.val) ⁻¹' (i.range : Set _) := by
    ext g
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x.2, rfl⟩
    · rintro ⟨u, hu⟩
      have hn : archProj g.val ∈ Ninf :=
        (ideleNorm_eq_infinite_of_mem_integralFiniteIdeleInclusion F g.val ⟨u, hu⟩).symm.trans g.property
      refine ⟨(⟨archProj g.val, hn⟩, u), Subtype.ext (p.injective ?_)⟩
      exact Prod.ext rfl hu
  have hopen : IsOpen (j.range : Set I₁) := by
    rw [hrange]
    exact (isOpenEmbedding_integralFiniteIdeleInclusion F).isOpen_range.preimage
      ((continuous_snd.units_map _).comp continuous_subtype_val)
  let H : OpenSubgroup I₁ := ⟨j.range, hopen⟩
  let e₀ := MonoidHom.ofInjective hj.injective
  let e : Ninf × IntegralUnitsAt(F) ≃ₜ* H :=
    { e₀ with
      continuous_toFun := hj.continuous.subtype_mk _
      continuous_invFun := hj.continuous_iff.mpr (by
        change Continuous (fun x : H ↦ j (e₀.symm x))
        have he : (fun x : H ↦ j (e₀.symm x)) = Subtype.val :=
          funext (MonoidHom.apply_ofInjective_symm hj.injective)
        rw [he]
        exact continuous_subtype_val) }
  refine ⟨H, e, fun B k ↦ ?_⟩
  ext g
  change ((∃ x ∈ infiniteIdeleLogNeighborhood F b k, x.val = archProj g.val) ∧
      ∃ u ∈ (B k : Set _), i u = finProj g.val) ↔ _
  simp only [mem_image, mem_prod, Prod.exists]
  constructor
  · rintro ⟨⟨x, hx, hxg⟩, ⟨u, hu, hug⟩⟩
    exact ⟨e (x, u), ⟨x, u, ⟨hx, hu⟩, rfl⟩, Subtype.ext (p.injective (Prod.ext hxg hug))⟩
  · rintro ⟨_, ⟨x, u, ⟨hx, hu⟩, rfl⟩, rfl⟩
    exact ⟨⟨x, hx, rfl⟩, ⟨u, hu, rfl⟩⟩

/-- Each local unit subgroup has the topology induced by the corresponding finite completion. -/
private theorem integralFiniteUnits_secondCountable : SecondCountableTopology IntegralUnitsAt(F) := by
  let : SecondCountableTopology (InfiniteAdeleRing F × FiniteAdeleRing (𝓞 F) F)ˣ :=
    idele_secondCountable F
  let p := ContinuousMulEquiv.prodUnits (InfiniteAdeleRing F) (FiniteAdeleRing (𝓞 F) F)
  have h : IsEmbedding (fun g : (FiniteAdeleRing (𝓞 F) F)ˣ ↦ ((1 : (InfiniteAdeleRing F)ˣ), g)) :=
    IsEmbedding.of_comp (Continuous.prodMk_right _) continuous_snd IsEmbedding.id
  let : SecondCountableTopology (FiniteAdeleRing (𝓞 F) F)ˣ :=
    (p.symm.toHomeomorph.isEmbedding.comp h).secondCountableTopology
  exact (isOpenEmbedding_integralFiniteIdeleInclusion F).isEmbedding.secondCountableTopology

section

local notation "U" => standardIdeleNormOne F b B

include hB hbasis in
/-- Paper: Lemma A.5.2.16(1), p. 696. The standard sets in the norm-one ideles
form a D′-sequence. -/
theorem isDPrimeSequence_ideleLogNeighborhood (μ : Measure I₁) [μ.IsHaarMeasure] :
    IsDPrimeSequence μ U := by
  let : T2Space 𝕀 := (ideleGroup_topology F).1
  let : BorelSpace 𝕀 := ⟨rfl⟩
  let : LocallyCompactSpace 𝕀 := (ideleGroup_topology F).2.1
  let : SecondCountableTopology 𝕀 := idele_secondCountable F
  let : LocallyCompactSpace I₁ := (ideleGroup_topology F).2.2.2.2.2.locallyCompactSpace
  let : SecondCountableTopology I₁ := IsEmbedding.subtypeVal.secondCountableTopology
  obtain ⟨hInfT2, hInfLC, hInfSC⟩ := infiniteIdeleNormOne_topology F b
  let : T2Space Ninf := hInfT2
  let : LocallyCompactSpace Ninf := hInfLC
  let : SecondCountableTopology Ninf := hInfSC
  let : MeasurableSpace Ninf := borel _
  let : BorelSpace Ninf := ⟨rfl⟩
  let : SecondCountableTopology IntegralUnitsAt(F) := integralFiniteUnits_secondCountable F
  let : LocallyCompactSpace IntegralUnitsAt(F) := locallyCompactSpace_of_compact_openSubgroup (B 0) (hB 0)
  let : MeasurableSpace IntegralUnitsAt(F) := borel _
  let : BorelSpace IntegralUnitsAt(F) := ⟨rfl⟩
  obtain ⟨H, e, heq⟩ := ideleNormOne_openSubgroup_equiv F b
  rw [funext (heq B)]
  exact openSubgroup_prod_isDPrimeSequence H e Measure.haar
    (isDPrimeSequence_infiniteIdeleLogNeighborhood F b Measure.haar)
    Measure.haar (isDPrimeSequence_of_compact_openSubgroup_basis B hB hbasis Measure.haar) μ

include hB hbasis in
/-- Paper: Lemma A.5.2.16(1), p. 696. The standard sets in the norm-one ideles
are open. -/
theorem standardIdeleNormOne_isOpen (k : ℕ) : IsOpen (U k) := by
  obtain ⟨H, e, heq⟩ := ideleNormOne_openSubgroup_equiv F b
  rw [heq B k]
  exact H.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _
    (e.toHomeomorph.isOpenMap _ ((infiniteIdeleLogNeighborhood_isOpen F b k).prod (B k).isOpen))

include hB hbasis in
/-- Paper: Lemma A.5.2.16(1), p. 696. The standard sets in the norm-one ideles
are symmetric. -/
theorem standardIdeleNormOne_inv (k : ℕ) : (U k)⁻¹ = U k := by
  refine inv_ideleLogNeighborhood F b (fun j ↦ integralFiniteIdeleInclusion F '' (B j : Set _)) k ?_
  rw [← Set.image_inv]
  congr 1
  exact inv_coe_set (H := (B k).toSubgroup)

include hB hbasis in
/-- Paper: Remark A.5.2.19, p. 698. Doubling each continuous interval multiplies
the Haar measure of the box by two per coordinate. The finite subgroup contributes factor one. -/
theorem standardIdeleNormOne_measure_mul_inv (μ : Measure I₁) [μ.IsHaarMeasure] (k : ℕ) :
    μ (U k * (U k)⁻¹) = (2 : ℝ≥0∞) ^ (Units.rank F + InfinitePlace.nrComplexPlaces F) * μ (U k) := by
  let : T2Space 𝕀 := (ideleGroup_topology F).1
  let : BorelSpace 𝕀 := ⟨rfl⟩
  let : LocallyCompactSpace 𝕀 := (ideleGroup_topology F).2.1
  let : SecondCountableTopology 𝕀 := idele_secondCountable F
  let : LocallyCompactSpace I₁ := (ideleGroup_topology F).2.2.2.2.2.locallyCompactSpace
  let : SecondCountableTopology I₁ := IsEmbedding.subtypeVal.secondCountableTopology
  obtain ⟨hInfT2, hInfLC, hInfSC⟩ := infiniteIdeleNormOne_topology F b
  let : T2Space Ninf := hInfT2
  let : LocallyCompactSpace Ninf := hInfLC
  let : SecondCountableTopology Ninf := hInfSC
  let : MeasurableSpace Ninf := borel _
  let : BorelSpace Ninf := ⟨rfl⟩
  let : SecondCountableTopology IntegralUnitsAt(F) := integralFiniteUnits_secondCountable F
  let : LocallyCompactSpace IntegralUnitsAt(F) := locallyCompactSpace_of_compact_openSubgroup (B 0) (hB 0)
  let : MeasurableSpace IntegralUnitsAt(F) := borel _
  let : BorelSpace IntegralUnitsAt(F) := ⟨rfl⟩
  obtain ⟨H, e, heq⟩ := ideleNormOne_openSubgroup_equiv F b
  rw [heq B k]
  have hdiff : (B k : Set IntegralUnitsAt(F)) * (B k : Set IntegralUnitsAt(F))⁻¹ =
      (B k : Set IntegralUnitsAt(F)) := by
    rw [show (B k : Set IntegralUnitsAt(F))⁻¹ = (B k : Set IntegralUnitsAt(F)) from inv_coe_set]
    exact (B k).toSubgroup.toSubmonoid.coe_mul_self_eq
  exact openSubgroup_prod_measure_mul_inv H e Measure.haar
    (infiniteIdeleLogNeighborhood_measure_mul_inv F b Measure.haar k) Measure.haar hdiff μ

include hB hbasis in
/-- Paper: Remark A.5.2.19, p. 698. For the norm-one ideles every constant above
2^m satisfies the strict doubling inequality, where m counts the log and angular coordinates. -/
theorem standardIdeleNormOne_doubling (μ : Measure I₁) [μ.IsHaarMeasure]
    {C : ℝ} (hC : (2 : ℝ) ^ (Units.rank F + InfinitePlace.nrComplexPlaces F) < C) (k : ℕ) :
    μ (U k * (U k)⁻¹) < ENNReal.ofReal C * μ (U k) := by
  exact doubling_of_measure_mul_inv
    (isDPrimeSequence_ideleLogNeighborhood F b B hB hbasis μ) k
    (standardIdeleNormOne_measure_mul_inv F b B hB hbasis μ k) hC

end

section

/-- An open embedding respecting two homomorphisms restricts to an open embedding of their kernels. -/
private theorem isOpenEmbedding_kerInclusion {G H K : Type*} [Group G] [Group H] [Group K]
    [TopologicalSpace G] [TopologicalSpace H]
    {j : H →* G} (hj : IsOpenEmbedding j) {n : G →* K} {n' : H →* K}
    (hn : ∀ x, n (j x) = n' x) :
    IsOpenEmbedding (fun x : n'.ker ↦ (⟨j x.val, (hn x.val).trans x.property⟩ : n.ker)) := by
  have h : (n'.ker : Set H) = j ⁻¹' (n.ker : Set G) := by
    ext x
    change n' x = 1 ↔ n (j x) = 1
    rw [hn]
  exact (hj.restrictPreimage (n.ker : Set G)).comp (Homeomorph.setCongr h).isOpenEmbedding

/-- A Haar measure on the source of an open embedding is a positive multiple
of the restriction of a Haar measure on the target. -/
private theorem haarMeasure_eq_smul_comap_openEmbedding {G H : Type*}
    [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    [CommGroup H] [TopologicalSpace H] [IsTopologicalGroup H] [MeasurableSpace H] [BorelSpace H]
    [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    (j : H →* G) (hj : IsOpenEmbedding j) (ν : Measure G) [ν.IsHaarMeasure]
    (μ : Measure H) [μ.IsHaarMeasure] :
    ∃ c : ℝ≥0, c ≠ 0 ∧ μ = c • ν.comap j := by
  let : T2Space H := hj.isEmbedding.t2Space
  let : LocallyCompactSpace H := hj.locallyCompactSpace
  let : SecondCountableTopology H := hj.isEmbedding.secondCountableTopology
  let : MeasurableMul H := inferInstance
  let μ₀ := ν.comap j
  let : μ₀.IsHaarMeasure := Measure.IsHaarMeasure.comap (mH := inferInstance) (f := j) ν hj
  exact ⟨Measure.haarScalarFactor μ μ₀,
    (Measure.haarScalarFactor_pos_of_isHaarMeasure μ μ₀).ne',
    Measure.isMulLeftInvariant_eq_smul μ μ₀⟩

/-- An open D′-sequence lying in the range of an open embedding is also a D′-sequence
on its source for any Haar measure. -/
private theorem isDPrimeSequence_of_openEmbedding {G H : Type*}
    [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    [CommGroup H] [TopologicalSpace H] [IsTopologicalGroup H] [MeasurableSpace H] [BorelSpace H]
    [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    (j : H →* G) (hj : IsOpenEmbedding j) (ν : Measure G) [ν.IsHaarMeasure]
    (μ : Measure H) [μ.IsHaarMeasure]
    {U : ℕ → Set G} {V : ℕ → Set H} (heq : ∀ k, j '' V k = U k)
    (hopen : ∀ k, IsOpen (U k)) (hD : IsDPrimeSequence ν U) :
    IsDPrimeSequence μ V := by
  have hpre (k : ℕ) : V k = j ⁻¹' U k := by
    rw [← heq k, preimage_image_eq _ hj.injective]
  have hv_open (k : ℕ) : IsOpen (V k) := hpre k ▸ (hopen k).preimage hj.continuous
  have hmeas (k : ℕ) : ν.comap j (V k) = ν (U k) := by
    rw [hj.measurableEmbedding.comap_apply, heq k]
  have hdiff (k : ℕ) : ν.comap j (V k * (V k)⁻¹) = ν (U k * (U k)⁻¹) := by
    rw [hj.measurableEmbedding.comap_apply, Set.image_mul (m := j), Set.image_inv, heq k]
  obtain ⟨c, hc, hμ⟩ := haarMeasure_eq_smul_comap_openEmbedding j hj ν μ
  rw [hμ]
  apply isDPrimeSequence_smul_nnreal _ hc
  obtain ⟨⟨h1, hanti, C, hC, h2⟩, hcof⟩ := hD
  refine ⟨⟨fun k ↦ ?_, fun a b hab ↦ ?_, C, hC, fun k ↦ ?_⟩, fun W hW ↦ ?_⟩
  · refine ⟨?_, (hv_open k).measurableSet.nullMeasurableSet, ?_⟩
    · rw [hpre k, Set.mem_preimage, map_one]
      exact (h1 k).1
    · rw [hmeas]
      exact (h1 k).2.2
  · rw [hpre a, hpre b]
    exact preimage_mono (hanti hab)
  · rw [hdiff, hmeas]
    exact ⟨(hv_open k).mul_right.measurableSet.nullMeasurableSet, (h2 k).2⟩
  · have hW' : j '' W ∈ 𝓝 (1 : G) := by
      simpa only [map_one] using hj.image_mem_nhds.mpr hW
    obtain ⟨k, hk⟩ := hcof _ hW'
    exact ⟨k, (image_subset_image_iff hj.injective).mp (heq k ▸ hk)⟩

end

/-- The map on norm-one ideles induced by the inclusion of ideles integral outside `S`. -/
private def outsideNormOneInclusion : Iout₁ →* I₁ :=
  ((incl).comp (Iout₁).subtype).codRestrict I₁ (fun x ↦ x.property)

/-- The restricted norm-one ideles form an open subgroup of the global norm-one ideles. -/
private theorem isOpenEmbedding_outsideNormOneInclusion :
    IsOpenEmbedding (outsideNormOneInclusion F S) :=
  isOpenEmbedding_kerInclusion (isOpenEmbedding_integralAdeleUnits F S) (fun _ ↦ rfl)

/-- An idele whose finite part is integral and invertible at every place lifts to
the restricted norm-one ideles for any `S`. -/
private theorem standardIdeleNormOne_subset_outsideNormOneInclusion (k : ℕ) :
    standardIdeleNormOne F b B k ⊆ range (outsideNormOneInclusion F S) := by
  rintro g ⟨_, ⟨u, _, hug⟩⟩
  have hmem (a : AdeleRing (𝓞 F) F)
      (h : ∀ v : HeightOneSpectrum (𝓞 F), a.2 v ∈ v.adicCompletionIntegers F) :
      a ∈ integralAdelesOutside F S := by
    simp only [integralAdelesOutside, Subring.mem_iInf, Subring.mem_comap]
    exact fun v _ ↦ h v
  change integralFiniteIdeleInclusion F u = finProj g.val at hug
  have hgval : g.val.val ∈ integralAdelesOutside F S := hmem _ fun v ↦ by
    change (finProj g.val).val v ∈ v.adicCompletionIntegers F
    rw [← hug]
    exact (u v).property.1
  have hginv : g.val.inv ∈ integralAdelesOutside F S := hmem _ fun v ↦ by
    change (finProj g.val).inv v ∈ v.adicCompletionIntegers F
    rw [← hug]
    exact (u v).property.2
  let x : Iout := ⟨⟨g.val.val, hgval⟩, ⟨g.val.inv, hginv⟩,
    Subtype.ext g.val.val_inv, Subtype.ext g.val.inv_val⟩
  have hx : incl x = g.val := Units.ext rfl
  exact ⟨⟨x, (congrArg (ideleNorm F) hx).trans g.property⟩, Subtype.ext hx⟩

/-- The restricted boxes map onto the original norm-one boxes. -/
private theorem image_standardOutsideNormOne (k : ℕ) :
    outsideNormOneInclusion F S '' standardOutsideNormOne F b S B k = standardIdeleNormOne F b B k :=
  image_preimage_eq_of_subset (standardIdeleNormOne_subset_outsideNormOneInclusion F b S B k)

section

local notation "U" => standardOutsideNormOne F b S B

include hB hbasis in
/-- Paper: Lemma A.5.2.16(1), p. 696. The standard sets in the restricted norm-one ideles
form a D′-sequence. -/
theorem standardOutsideNormOne_isDPrimeSequence
    [MeasurableSpace Iout₁] [BorelSpace Iout₁] (μ : Measure Iout₁) [μ.IsHaarMeasure] :
    IsDPrimeSequence μ U := by
  let : T2Space 𝕀 := (ideleGroup_topology F).1
  let : BorelSpace 𝕀 := ⟨rfl⟩
  let : LocallyCompactSpace 𝕀 := (ideleGroup_topology F).2.1
  let : SecondCountableTopology 𝕀 := idele_secondCountable F
  let : LocallyCompactSpace I₁ := (ideleGroup_topology F).2.2.2.2.2.locallyCompactSpace
  let : SecondCountableTopology I₁ := IsEmbedding.subtypeVal.secondCountableTopology
  exact isDPrimeSequence_of_openEmbedding (outsideNormOneInclusion F S)
    (isOpenEmbedding_outsideNormOneInclusion F S) Measure.haar μ
    (image_standardOutsideNormOne F b S B) (standardIdeleNormOne_isOpen F b B hB hbasis)
    (isDPrimeSequence_ideleLogNeighborhood F b B hB hbasis Measure.haar)

include hB hbasis in
/-- Paper: Lemma A.5.2.16(1), p. 696. The standard sets in the restricted norm-one ideles
are open. -/
theorem standardOutsideNormOne_isOpen (k : ℕ) : IsOpen (U k) := by
  exact (standardIdeleNormOne_isOpen F b B hB hbasis k).preimage
    (isOpenEmbedding_outsideNormOneInclusion F S).continuous

include hB hbasis in
/-- Paper: Lemma A.5.2.16(1), p. 696. The standard sets in the restricted norm-one ideles
are symmetric. -/
theorem standardOutsideNormOne_inv (k : ℕ) : (U k)⁻¹ = U k := by
  apply (isOpenEmbedding_outsideNormOneInclusion F S).injective.image_injective
  rw [Set.image_inv, image_standardOutsideNormOne,
    standardIdeleNormOne_inv F b B hB hbasis k]

include hB hbasis in
/-- Paper: Remark A.5.2.19, p. 698. Doubling each continuous interval multiplies
the Haar measure of the box by two per coordinate. The finite subgroup contributes factor one. -/
theorem standardOutsideNormOne_measure_mul_inv
    [MeasurableSpace Iout₁] [BorelSpace Iout₁] (μ : Measure Iout₁) [μ.IsHaarMeasure] (k : ℕ) :
    μ (U k * (U k)⁻¹) = (2 : ℝ≥0∞) ^ (Units.rank F + InfinitePlace.nrComplexPlaces F) * μ (U k) := by
  let : T2Space 𝕀 := (ideleGroup_topology F).1
  let : BorelSpace 𝕀 := ⟨rfl⟩
  let : LocallyCompactSpace 𝕀 := (ideleGroup_topology F).2.1
  let : SecondCountableTopology 𝕀 := idele_secondCountable F
  let : LocallyCompactSpace I₁ := (ideleGroup_topology F).2.2.2.2.2.locallyCompactSpace
  let : SecondCountableTopology I₁ := IsEmbedding.subtypeVal.secondCountableTopology
  let j := outsideNormOneInclusion F S
  have hj : IsOpenEmbedding j := isOpenEmbedding_outsideNormOneInclusion F S
  let ν : Measure I₁ := Measure.haar
  obtain ⟨c, _, hμ⟩ := haarMeasure_eq_smul_comap_openEmbedding j hj ν μ
  have hmeas (t : Set Iout₁) : μ t = (c : ℝ≥0∞) * ν (j '' t) := by
    rw [hμ, Measure.coe_nnreal_smul_apply, hj.measurableEmbedding.comap_apply]
  rw [hmeas, hmeas, Set.image_mul (m := j), Set.image_inv]
  dsimp only [j]
  rw [image_standardOutsideNormOne, standardIdeleNormOne_measure_mul_inv F b B hB hbasis ν k,
    mul_left_comm]

include hB hbasis in
/-- Paper: Remark A.5.2.19, p. 698. For the restricted norm-one ideles every constant above
2^m satisfies the strict doubling inequality, where m counts the log and angular coordinates. -/
theorem standardOutsideNormOne_doubling
    [MeasurableSpace Iout₁] [BorelSpace Iout₁] (μ : Measure Iout₁) [μ.IsHaarMeasure]
    {C : ℝ} (hC : (2 : ℝ) ^ (Units.rank F + InfinitePlace.nrComplexPlaces F) < C) (k : ℕ) :
    μ (U k * (U k)⁻¹) < ENNReal.ofReal C * μ (U k) := by
  exact doubling_of_measure_mul_inv
    (standardOutsideNormOne_isDPrimeSequence F b S B hB hbasis μ) k
    (standardOutsideNormOne_measure_mul_inv F b S B hB hbasis μ k) hC

end

/-- Passage from a norm-one idele to its norm-one class. -/
private def ideleNormOneClassMap : I₁ →* (ideleClassNorm F).ker :=
  ((QuotientGroup.mk' (IdeleGroup.principalSubgroup (𝓞 F) F)).comp (I₁).subtype).codRestrict _
    (fun x ↦ x.property)

/-- The norm-one class map is the restriction of the open idelic quotient map
to the inverse image of the kernel of the class norm. -/
private theorem isOpenQuotientMap_ideleNormOneClassMap :
    IsOpenQuotientMap (ideleNormOneClassMap F) := by
  have hq : IsOpenQuotientMap (QuotientGroup.mk : 𝕀 → 𝒞) :=
    QuotientGroup.isOpenQuotientMap_mk
  exact hq.restrictPreimage ((ideleClassNorm F).ker : Set 𝒞)

/-- Every archimedean box lies inside the centered regulator domain and torsion sector. -/
private theorem infiniteIdeleLogNeighborhood_subset_centered (v : InfinitePlace F) (k : ℕ) :
    infiniteIdeleLogNeighborhood F b k ⊆ centeredInfiniteIdeleDomain F b v (AlgEquiv.refl : ℂ ≃ₐ[ℝ] ℂ) := by
  classical
  intro g hg
  obtain ⟨⟨t, ht, hlog⟩, hreal, hcomplex⟩ := hg
  have hn : (1 : ℝ) ≤ Units.torsionOrder F := by exact_mod_cast Units.torsionOrder_pos F
  have hk : (1 : ℝ) ≤ (k : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg k)
  have hradius : infiniteBoxRadius F k ≤ 1 / 4 := by
    apply one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4)
    calc (4 : ℝ) ≤ 4 * Units.torsionOrder F := by linarith
      _ ≤ 4 * (Units.torsionOrder F : ℝ) * (k + 1) := le_mul_of_one_le_right (by positivity) hk
  refine ⟨?_, ?_⟩
  · let L := (b.map (Units.logEmbeddingEquiv F)).ofZLatticeBasis ℝ (Units.unitLattice F)
    have hL (i : Fin (Units.rank F)) : Units.logEmbeddingQuot F (b i) = L i := by
      rw [Module.Basis.ofZLatticeBasis_apply]
      rfl
    have heq : (fun w : {w : InfinitePlace F // w ≠ Units.dirichletUnitTheorem.w₀} ↦
        infiniteIdeleLog F g.val w.val) = (∑ i, t i • L i : Units.dirichletUnitTheorem.logSpace F) := by
      funext w
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← hL] using hlog w
    change _ ∈ centeredRegulatorParallelotope F b
    rw [heq]
    simp only [centeredRegulatorParallelotope, show regulatorParallelotope F b =
      ZSpan.fundamentalDomain L from rfl, hL]
    rw [Set.mem_vadd_set_iff_neg_vadd_mem, neg_neg, vadd_eq_add, ← Finset.sum_add_distrib]
    simp only [← add_smul, ZSpan.mem_fundamentalDomain, L.repr_sum_self]
    intro i
    have hi := abs_lt.mp ((ht i).trans_le hradius)
    exact ⟨by linarith [hi.1], by linarith [hi.2]⟩
  · let x := Units.map (Pi.evalRingHom InfinitePlace.Completion v).toMonoidHom g.val
    change inCenteredTorsionSector F v (AlgEquiv.refl : ℂ ≃ₐ[ℝ] ℂ) x
    by_cases hv : v.IsReal
    · exact (inCenteredTorsionSector_real F v _ hv x).mpr (hreal v hv)
    · have ha : infiniteBoxRadius F k ≤ Real.pi / (Units.torsionOrder F : ℝ) := by
        have hn' : (0 : ℝ) < Units.torsionOrder F := by linarith
        calc infiniteBoxRadius F k ≤ 1 / (4 * (Units.torsionOrder F : ℝ)) :=
              one_div_le_one_div_of_le (by positivity) (le_mul_of_one_le_right (by positivity) hk)
          _ = (1 / 4 : ℝ) / Units.torsionOrder F := by rw [div_div]
          _ ≤ Real.pi / Units.torsionOrder F := div_le_div_of_nonneg_right
                (by linarith [Real.pi_gt_three]) hn'.le
      have hi := abs_lt.mp ((hcomplex v (InfinitePlace.not_isReal_iff_isComplex.mp hv)).trans_le ha)
      change (InfinitePlace.Completion.extensionEmbedding v (g.val.val v)).arg ∈ Ico _ _
      rw [neg_div]
      exact ⟨hi.1.le, hi.2⟩

/-- The global quotient is injective on every box by uniqueness of the ordinary unit
moving its archimedean component into the centered domain. -/
private theorem injOn_ideleNormOneClassMap_standardIdeleNormOne
    (k : ℕ) : (standardIdeleNormOne F b B k).InjOn (ideleNormOneClassMap F) := by
  let v : InfinitePlace F := Units.dirichletUnitTheorem.w₀
  let σ : ℂ ≃ₐ[ℝ] ℂ := AlgEquiv.refl
  let d := IdeleGroup.unitEmbedding (𝓞 F) F
  let fieldUnit := Units.map (algebraMap (𝓞 F) F).toMonoidHom
  let H := (Units.map (integralAdelesOutside F ∅).subtype.toMonoidHom).range
  intro x hx y hy hxy
  have hxy' : (QuotientGroup.mk x.val : 𝒞) = QuotientGroup.mk y.val := congrArg Subtype.val hxy
  obtain ⟨a, ha⟩ := (ideleClassGroup_description F).2 x.val y.val |>.mp hxy'
  have hH (z : I₁) (hz : z ∈ standardIdeleNormOne F b B k) : z.val ∈ H := by
    obtain ⟨u, hu⟩ := standardIdeleNormOne_subset_outsideNormOneInclusion F b ∅ B k hz
    exact ⟨u.val, congrArg Subtype.val hu⟩
  obtain ⟨u, hu⟩ := (principal_mem_integralUnits_iff F a).mp (show d a ∈ H by
    have heq : x.val * y.val⁻¹ = d a := by rw [ha, mul_assoc, mul_inv_cancel, mul_one]
    rw [← heq]
    exact H.mul_mem (hH x hx) (H.inv_mem (hH y hy)))
  have hxa : archProj x.val = archProj (d (fieldUnit u)) * archProj y.val := by
    rw [ha, ← hu, map_mul]
  obtain ⟨xInf, hxInf, hxProj⟩ := hx.1
  obtain ⟨yInf, hyInf, hyProj⟩ := hy.1
  change yInf.val = archProj y.val at hyProj
  have hxdom : xInf ∈ centeredInfiniteIdeleDomain F b v σ :=
    infiniteIdeleLogNeighborhood_subset_centered F b v k hxInf
  have hydom : yInf ∈ centeredInfiniteIdeleDomain F b v σ :=
    infiniteIdeleLogNeighborhood_subset_centered F b v k hyInf
  let P (z : (InfiniteAdeleRing F)ˣ) : Prop :=
    (fun w : {w : InfinitePlace F // w ≠ Units.dirichletUnitTheorem.w₀} ↦
      infiniteIdeleLog F z w.val) ∈ centeredRegulatorParallelotope F b ∧
      inCenteredTorsionSector F v σ (Units.map (Pi.evalRingHom InfinitePlace.Completion v).toMonoidHom z)
  obtain ⟨u₀, _, huniq⟩ := centeredInfiniteIdeleDomain_unit_translate F b v σ (archProj y.val)
  have hx_eq : archProj (d (fieldUnit u)) * archProj y.val = xInf.val :=
    hxa.symm.trans hxProj.symm
  have hu₀ : u = u₀ := huniq u (show P (archProj (d (fieldUnit u)) * archProj y.val) from by
    rw [hx_eq]
    exact hxdom)
  have hone : archProj (d (fieldUnit (1 : (𝓞 F)ˣ))) * archProj y.val = yInf.val := by
    simpa only [map_one, one_mul] using hyProj.symm
  have h1 : 1 = u₀ := huniq 1 (show P (archProj (d (fieldUnit 1)) * archProj y.val) from by
    rw [hone]
    exact hydom)
  apply Subtype.ext
  have hau : u = 1 := hu₀.trans h1.symm
  simpa only [← hu, hau, map_one, one_mul] using ha

/-- Counting measure on the principal ideles yields the quotient measure on
each injectively projected box, and bounds from above the measure of the projected difference. -/
private theorem standardIdeleClassNormOne_measure_comparison
    (μ : Measure (ideleClassNorm F).ker) [μ.IsHaarMeasure]
    (hopen : ∀ k, IsOpen (standardIdeleNormOne F b B k)) :
    ∃ ν : Measure I₁, ν.IsHaarMeasure ∧ ∀ k,
      μ (standardIdeleClassNormOne F b B k) = ν (standardIdeleNormOne F b B k) ∧
      μ (standardIdeleClassNormOne F b B k * (standardIdeleClassNormOne F b B k)⁻¹) ≤
        ν (standardIdeleNormOne F b B k * (standardIdeleNormOne F b B k)⁻¹) := by
  let : T2Space 𝕀 := (ideleGroup_topology F).1
  let : LocallyCompactSpace 𝕀 := (ideleGroup_topology F).2.1
  let : SecondCountableTopology 𝕀 := idele_secondCountable F
  let : BorelSpace 𝕀 := ⟨rfl⟩
  let : LocallyCompactSpace I₁ := (ideleGroup_topology F).2.2.2.2.2.locallyCompactSpace
  let : SecondCountableTopology I₁ := IsEmbedding.subtypeVal.secondCountableTopology
  let q := ideleNormOneClassMap F
  have hq := isOpenQuotientMap_ideleNormOneClassMap F
  let : BorelSpace 𝒞 := ⟨rfl⟩
  let : T2Space (ideleClassNorm F).ker := (ideleClassGroup_finiteness F).2.2.1
  let : CompactSpace (ideleClassNorm F).ker := (ideleClassGroup_finiteness F).2.1
  let : SecondCountableTopology (ideleClassNorm F).ker := hq.secondCountableTopology
  obtain ⟨i, p, _, hp, _, hclosed, hdisc, hexact, _, _⟩ := normOne_idele_quotient F
  have hpq : p = q := MonoidHom.ext fun x ↦ Subtype.ext (hp x)
  rw [hpq] at hexact
  have hker : q.ker = i.range := MonoidHom.mulExact_iff.mp hexact
  let K := q.ker
  let : DiscreteTopology K := isDiscrete_iff_discreteTopology.mp (show IsDiscrete (K : Set I₁) by
    change IsDiscrete (q.ker : Set I₁)
    rwa [hker])
  let : MeasurableSpace K := borel _
  let : BorelSpace K := ⟨rfl⟩
  let : (Measure.count : Measure K).IsHaarMeasure := isHaarMeasure_count_discrete
  have hK : IsClosed (K : Set I₁) := by
    change IsClosed (q.ker : Set I₁)
    rwa [hker]
  have hSES : TopologicalGroup.IsSES K.subtype q :=
    ⟨hK.isClosedEmbedding_subtypeVal, hq, by rw [MonoidHom.mulExact_iff]; simp [K]⟩
  let ν : Measure I₁ := hSES.inducedMeasure Measure.count μ
  refine ⟨ν, hSES.isHaarMeasure_inducedMeasure Measure.count μ, fun k ↦ ⟨?_, ?_⟩⟩
  · exact isSES_inducedMeasure_apply_of_isOpen_injOn hSES μ (hopen k)
      (injOn_ideleNormOneClassMap_standardIdeleNormOne F b B k)
  · let V := standardIdeleNormOne F b B k
    change μ ((q '' V) * (q '' V)⁻¹) ≤ ν (V * V⁻¹)
    rw [← Set.image_inv, ← Set.image_mul]
    exact isSES_measure_image_le_inducedMeasure_of_isOpen hSES μ (hopen k).mul_right

section

local notation "U" => standardIdeleClassNormOne F b B

include hB hbasis in
/-- Paper: Lemma A.5.2.16(2), p. 696. The standard sets in the norm-one idele class group
form a D′-sequence. -/
theorem standardIdeleClassNormOne_isDPrimeSequence (μ : Measure (ideleClassNorm F).ker) [μ.IsHaarMeasure] :
    IsDPrimeSequence μ U := by
  let : BorelSpace 𝒞 := ⟨rfl⟩
  let q := ideleNormOneClassMap F
  let V := standardIdeleNormOne F b B
  have hq := isOpenQuotientMap_ideleNormOneClassMap F
  have hV (k : ℕ) : IsOpen (V k) := standardIdeleNormOne_isOpen F b B hB hbasis k
  have hU (k : ℕ) : IsOpen (U k) := hq.isOpenMap _ (hV k)
  obtain ⟨ν, hν, hμ⟩ := standardIdeleClassNormOne_measure_comparison F b B μ hV
  let : ν.IsHaarMeasure := hν
  obtain ⟨⟨h1, hanti, C, hC, hdouble⟩, hcof⟩ := isDPrimeSequence_ideleLogNeighborhood F b B hB hbasis ν
  refine ⟨⟨fun k ↦ ?_, fun i j hij ↦ image_mono (hanti hij), C, hC, fun k ↦ ?_⟩, fun W hW ↦ ?_⟩
  · refine ⟨⟨1, (h1 k).1, map_one q⟩, (hU k).measurableSet.nullMeasurableSet, ?_⟩
    rw [(hμ k).1]
    exact (h1 k).2.2
  · have hk : 1 ∈ U k := ⟨1, (h1 k).1, map_one q⟩
    refine ⟨(hU k).mul_right.measurableSet.nullMeasurableSet, ?_, ?_⟩
    · exact ((hμ k).1.symm ▸ (h1 k).2.2.1).trans_le
        (measure_mono (Set.subset_mul_left _ (by simpa only [Set.mem_inv, inv_one] using hk)))
    · rw [(hμ k).1]
      exact (hμ k).2.trans_lt (hdouble k).2.2
  · have hpre : q ⁻¹' W ∈ 𝓝 (1 : I₁) :=
      hq.continuous.continuousAt.preimage_mem_nhds (by simpa only [map_one] using hW)
    obtain ⟨k, hk⟩ := hcof _ hpre
    exact ⟨k, image_subset_iff.mpr hk⟩

include hB hbasis in
/-- Paper: Lemma A.5.2.16(2), p. 696. The standard sets in the norm-one idele class group
are open. -/
theorem standardIdeleClassNormOne_isOpen (k : ℕ) : IsOpen (U k) := by
  exact (isOpenQuotientMap_ideleNormOneClassMap F).isOpenMap _
    (standardIdeleNormOne_isOpen F b B hB hbasis k)

include hB hbasis in
/-- Paper: Lemma A.5.2.16(2), p. 696. The standard sets in the norm-one idele class group
are symmetric. -/
theorem standardIdeleClassNormOne_inv (k : ℕ) : (U k)⁻¹ = U k := by
  change (ideleNormOneClassMap F '' standardIdeleNormOne F b B k)⁻¹ =
    ideleNormOneClassMap F '' standardIdeleNormOne F b B k
  rw [← Set.image_inv, standardIdeleNormOne_inv F b B hB hbasis k]

include hB hbasis in
/-- Paper: Remark A.5.2.19, p. 698. For the norm-one idele class group every constant above
2^m satisfies the strict doubling inequality, where m counts the log and angular coordinates. -/
theorem standardIdeleClassNormOne_doubling (μ : Measure (ideleClassNorm F).ker) [μ.IsHaarMeasure]
    {C : ℝ} (hC : (2 : ℝ) ^ (Units.rank F + InfinitePlace.nrComplexPlaces F) < C) (k : ℕ) :
    μ (U k * (U k)⁻¹) < ENNReal.ofReal C * μ (U k) := by
  obtain ⟨ν, hν, hμ⟩ := standardIdeleClassNormOne_measure_comparison F b B μ
    (standardIdeleNormOne_isOpen F b B hB hbasis)
  let : ν.IsHaarMeasure := hν
  rw [(hμ k).1]
  exact (hμ k).2.trans_lt (standardIdeleNormOne_doubling F b B hB hbasis ν hC k)

end

/-- The restricted class inclusion is open on the norm-one subgroups. -/
private theorem isOpenEmbedding_outsideClassNormOne :
    IsOpenEmbedding (sNormOneIdeleClassInclusion F S) :=
  isOpenEmbedding_kerInclusion (sIdeleClassGroup_openEmbedding F S).choose_spec.1
    (sIdeleClassGroup_openEmbedding F S).choose_spec.2.1

/-- The restricted class boxes map onto the global class boxes. -/
private theorem image_standardOutsideClassNormOne (k : ℕ) :
    sNormOneIdeleClassInclusion F S '' standardOutsideClassNormOne F b S B k =
      standardIdeleClassNormOne F b B k := by
  let qS (g : Iout₁) : (sIdeleClassNorm F S).ker :=
    ⟨QuotientGroup.mk g.val, ((sIdeleNorm_spec F S).1 g.val).symm.trans g.property⟩
  let j := outsideNormOneInclusion F S
  let q := ideleNormOneClassMap F
  have hcomp : (fun x : Iout₁ ↦ sNormOneIdeleClassInclusion F S (qS x)) =
      (fun x ↦ q (j x)) :=
    funext fun x ↦ Subtype.ext ((sIdeleClassGroup_openEmbedding F S).choose_spec.2.2 x.val)
  change sNormOneIdeleClassInclusion F S '' (qS '' standardOutsideNormOne F b S B k) =
    q '' standardIdeleNormOne F b B k
  rw [Set.image_image, hcomp, ← Set.image_image]
  exact congrArg (fun V ↦ q '' V) (image_standardOutsideNormOne F b S B k)

section

local notation "U" => standardOutsideClassNormOne F b S B

include hB hbasis in
/-- Paper: Lemma A.5.2.16(3), p. 696. The standard sets in the restricted norm-one class group
form a D′-sequence. -/
theorem standardOutsideClassNormOne_isDPrimeSequence
    [MeasurableSpace ((sIdeleClassNorm F S).ker)] [BorelSpace ((sIdeleClassNorm F S).ker)]
    (μ : Measure (sIdeleClassNorm F S).ker) [μ.IsHaarMeasure] :
    IsDPrimeSequence μ U := by
  let : BorelSpace 𝒞 := ⟨rfl⟩
  let : T2Space (ideleClassNorm F).ker := (ideleClassGroup_finiteness F).2.2.1
  let : CompactSpace (ideleClassNorm F).ker := (ideleClassGroup_finiteness F).2.1
  let : SecondCountableTopology 𝕀 := idele_secondCountable F
  let : SecondCountableTopology I₁ := IsEmbedding.subtypeVal.secondCountableTopology
  let : SecondCountableTopology (ideleClassNorm F).ker :=
    (isOpenQuotientMap_ideleNormOneClassMap F).secondCountableTopology
  exact isDPrimeSequence_of_openEmbedding (sNormOneIdeleClassInclusion F S)
    (isOpenEmbedding_outsideClassNormOne F S) Measure.haar μ
    (image_standardOutsideClassNormOne F b S B) (standardIdeleClassNormOne_isOpen F b B hB hbasis)
    (standardIdeleClassNormOne_isDPrimeSequence F b B hB hbasis Measure.haar)

include hB hbasis in
/-- Paper: Lemma A.5.2.16(3), p. 696. The standard sets in the restricted norm-one class group
are open. -/
theorem standardOutsideClassNormOne_isOpen (k : ℕ) : IsOpen (U k) := by
  apply (isOpenEmbedding_outsideClassNormOne F S).isOpen_iff_image_isOpen.mpr
  rw [image_standardOutsideClassNormOne]
  exact standardIdeleClassNormOne_isOpen F b B hB hbasis k

include hB hbasis in
/-- Paper: Lemma A.5.2.16(3), p. 696. The standard sets in the restricted norm-one class group
are symmetric. -/
theorem standardOutsideClassNormOne_inv (k : ℕ) : (U k)⁻¹ = U k := by
  apply (isOpenEmbedding_outsideClassNormOne F S).injective.image_injective
  rw [Set.image_inv, image_standardOutsideClassNormOne,
    standardIdeleClassNormOne_inv F b B hB hbasis k]

include hB hbasis in
/-- Paper: Remark A.5.2.19, p. 698. For the restricted norm-one class group every constant above
2^m satisfies the strict doubling inequality, where m counts the log and angular coordinates. -/
theorem standardOutsideClassNormOne_doubling
    [MeasurableSpace ((sIdeleClassNorm F S).ker)] [BorelSpace ((sIdeleClassNorm F S).ker)]
    (μ : Measure (sIdeleClassNorm F S).ker) [μ.IsHaarMeasure]
    {C : ℝ} (hC : (2 : ℝ) ^ (Units.rank F + InfinitePlace.nrComplexPlaces F) < C) (k : ℕ) :
    μ (U k * (U k)⁻¹) < ENNReal.ofReal C * μ (U k) := by
  let : BorelSpace 𝒞 := ⟨rfl⟩
  let : T2Space (ideleClassNorm F).ker := (ideleClassGroup_finiteness F).2.2.1
  let : CompactSpace (ideleClassNorm F).ker := (ideleClassGroup_finiteness F).2.1
  let : SecondCountableTopology 𝕀 := idele_secondCountable F
  let : SecondCountableTopology I₁ := IsEmbedding.subtypeVal.secondCountableTopology
  let : SecondCountableTopology (ideleClassNorm F).ker :=
    (isOpenQuotientMap_ideleNormOneClassMap F).secondCountableTopology
  let j := sNormOneIdeleClassInclusion F S
  have hj : IsOpenEmbedding j := isOpenEmbedding_outsideClassNormOne F S
  let ν : Measure (ideleClassNorm F).ker := Measure.haar
  obtain ⟨c, hc, hμ⟩ := haarMeasure_eq_smul_comap_openEmbedding j hj ν μ
  have hmeas (t : Set (sIdeleClassNorm F S).ker) : μ t = (c : ℝ≥0∞) * ν (j '' t) := by
    rw [hμ, Measure.coe_nnreal_smul_apply, hj.measurableEmbedding.comap_apply]
  rw [hmeas, hmeas, Set.image_mul (m := j), Set.image_inv]
  dsimp only [j]
  rw [image_standardOutsideClassNormOne, mul_left_comm (ENNReal.ofReal C)]
  exact ENNReal.mul_lt_mul_right (ENNReal.coe_ne_zero.mpr hc) ENNReal.coe_ne_top
    (standardIdeleClassNormOne_doubling F b B hB hbasis ν hC k)

end

section

local notation "U" => standardIdele F b B τ

include hB hbasis hτ hsec in
/-- Paper: Lemma A.5.2.17(1), p. 697. The standard sets in the full ideles
form a D′-sequence. -/
theorem standardIdele_isDPrimeSequence (μ : Measure 𝕀) [μ.IsHaarMeasure] :
    IsDPrimeSequence μ U := by
  let : T2Space 𝕀 := (ideleGroup_topology F).1
  let : BorelSpace 𝕀 := ⟨rfl⟩
  let : LocallyCompactSpace 𝕀 := (ideleGroup_topology F).2.1
  let : SecondCountableTopology 𝕀 := idele_secondCountable F
  let : LocallyCompactSpace I₁ := (ideleGroup_topology F).2.2.2.2.2.locallyCompactSpace
  exact normSectionNeighborhood_isDPrimeSequence (ideleGroup_topology F).2.2.2.2.1 hτ hsec
    (standardIdeleNormOne F b B) Measure.haar
    (isDPrimeSequence_ideleLogNeighborhood F b B hB hbasis Measure.haar) μ

include hB hbasis hτ hsec in
/-- Paper: Lemma A.5.2.17(1), p. 697. The standard sets in the full ideles
are open. -/
theorem standardIdele_isOpen (k : ℕ) : IsOpen (U k) :=
  normSectionNeighborhood_isOpen (ideleGroup_topology F).2.2.2.2.1 hτ hsec
    (standardIdeleNormOne F b B) k (standardIdeleNormOne_isOpen F b B hB hbasis k)

include hB hbasis hτ hsec in
/-- Paper: Lemma A.5.2.17(1), p. 697. The standard sets in the full ideles
are symmetric. -/
theorem inv_ideleNormSectionNeighborhood (k : ℕ) : (U k)⁻¹ = U k :=
  normSectionNeighborhood_inv (ideleGroup_topology F).2.2.2.2.1 hτ hsec
    (standardIdeleNormOne F b B) k (standardIdeleNormOne_inv F b B hB hbasis k)

include hB hbasis hτ hsec in
/-- Paper: Remark A.5.2.19, p. 698. Doubling each continuous interval multiplies
the Haar measure of the box by two per coordinate. The finite subgroup contributes factor one. -/
theorem standardIdele_measure_mul_inv (μ : Measure 𝕀) [μ.IsHaarMeasure] (k : ℕ) :
    μ (U k * (U k)⁻¹) = (2 : ℝ≥0∞) ^ (Units.rank F + InfinitePlace.nrComplexPlaces F + 1) * μ (U k) := by
  let : T2Space 𝕀 := (ideleGroup_topology F).1
  let : LocallyCompactSpace 𝕀 := (ideleGroup_topology F).2.1
  let : SecondCountableTopology 𝕀 := idele_secondCountable F
  let : BorelSpace 𝕀 := ⟨rfl⟩
  let : LocallyCompactSpace I₁ := (ideleGroup_topology F).2.2.2.2.2.locallyCompactSpace
  exact normSectionNeighborhood_measure_mul_inv (ideleGroup_topology F).2.2.2.2.1 hτ hsec
    (standardIdeleNormOne F b B) k (Units.rank F + InfinitePlace.nrComplexPlaces F) Measure.haar
    (standardIdeleNormOne_measure_mul_inv F b B hB hbasis Measure.haar k) μ

include hB hbasis hτ hsec in
/-- Paper: Remark A.5.2.19, p. 698. For the full ideles every constant above
2^(m+1) satisfies the strict doubling inequality, since the log norm adds one coordinate. -/
theorem standardIdele_doubling (μ : Measure 𝕀) [μ.IsHaarMeasure]
    {C : ℝ} (hC : (2 : ℝ) ^ (Units.rank F + InfinitePlace.nrComplexPlaces F + 1) < C) (k : ℕ) :
    μ (U k * (U k)⁻¹) < ENNReal.ofReal C * μ (U k) :=
  doubling_of_measure_mul_inv
    (standardIdele_isDPrimeSequence F b B τ hB hbasis hτ hsec μ) k
    (standardIdele_measure_mul_inv F b B τ hB hbasis hτ hsec μ k) hC

end

/-- Doubling a norm-section product box multiplies a strict norm-one doubling bound by two. -/
private theorem normSectionNeighborhood_doubling {G : Type*}
    [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {n : G →* ℝ≥0ˣ} (hn : Continuous n) {τ : ℝ≥0ˣ →* G} (hτ : Continuous τ)
    (hsec : RightInverse τ n) (V : ℕ → Set n.ker) (k : ℕ)
    (μ₁ : Measure n.ker) [μ₁.IsHaarMeasure] {C : ℝ}
    (hV_dbl : μ₁ (V k * (V k)⁻¹) < ENNReal.ofReal (C / 2) * μ₁ (V k))
    (μ : Measure G) [μ.IsHaarMeasure] :
    let U := normSectionNeighborhood τ (fun j ↦ n.ker.subtype '' V j)
    μ (U k * (U k)⁻¹) < ENNReal.ofReal C * μ (U k) := by
  let : BorelSpace ℝ≥0ˣ := borelSpace_nnreal_units
  let : SecondCountableTopology ℝ≥0ˣ := Units.isEmbedding_val₀.secondCountableTopology
  let : positiveRealHaar.IsHaarMeasure := positiveRealHaar_isHaarMeasure_of_lebesgue
  have hn_closed : IsClosed (n.ker : Set G) := isClosed_singleton.preimage hn
  let : LocallyCompactSpace n.ker := hn_closed.locallyCompactSpace
  let : SecondCountableTopology n.ker := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let e := normSectionEquiv hn hτ hsec
  let μ_prod : Measure (ℝ≥0ˣ × n.ker) := positiveRealHaar.prod μ₁
  let : μ_prod.IsHaarMeasure := Measure.prod.instIsHaarMeasure positiveRealHaar μ₁
  let μ₀ : Measure G := μ_prod.map e
  let : μ₀.IsHaarMeasure := e.isHaarMeasure_map μ_prod
  have hemb : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  have hmap_apply (s : Set (ℝ≥0ˣ × n.ker)) : μ₀ (e '' s) = μ_prod s := by
    rw [hemb.map_apply, Set.preimage_image_eq s e.injective]
  let c := Measure.haarScalarFactor μ μ₀
  have hμeq : μ = c • μ₀ := Measure.isMulLeftInvariant_eq_smul μ μ₀
  have hc0 : (c : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr
    (Measure.haarScalarFactor_pos_of_isHaarMeasure μ μ₀).ne'
  have hI := normSectionInterval_isDPrimeSequence.1.1 k
  have ha0 : (c : ℝ≥0∞) * (2 * positiveRealHaar (normSectionInterval k)) ≠ 0 :=
    mul_ne_zero hc0 (mul_ne_zero two_ne_zero hI.2.2.1.ne')
  have hatop : (c : ℝ≥0∞) * (2 * positiveRealHaar (normSectionInterval k)) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hI.2.2.2.ne)
  have h2C : (2 : ℝ≥0∞) * ENNReal.ofReal (C / 2) = ENNReal.ofReal C := by
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1; ring
  dsimp only
  rw [normSectionNeighborhood_eq_image hn hτ hsec V k,
    ← Set.image_inv, ← Set.image_mul, Set.inv_prod, Set.prod_mul_prod_comm, hμeq]
  simp only [Measure.coe_nnreal_smul_apply]
  rw [hmap_apply, hmap_apply, Measure.prod_prod, Measure.prod_prod,
    normSectionInterval_measure_mul_inv k]
  calc (c : ℝ≥0∞) * (2 * positiveRealHaar (normSectionInterval k) * μ₁ (V k * (V k)⁻¹))
      = ((c : ℝ≥0∞) * (2 * positiveRealHaar (normSectionInterval k))) * μ₁ (V k * (V k)⁻¹) := by ring
    _ < ((c : ℝ≥0∞) * (2 * positiveRealHaar (normSectionInterval k))) *
          (ENNReal.ofReal (C / 2) * μ₁ (V k)) :=
        ENNReal.mul_lt_mul_right ha0 hatop hV_dbl
    _ = (2 * ENNReal.ofReal (C / 2)) *
          ((c : ℝ≥0∞) * (positiveRealHaar (normSectionInterval k) * μ₁ (V k))) := by ring
    _ = ENNReal.ofReal C *
          ((c : ℝ≥0∞) * (positiveRealHaar (normSectionInterval k) * μ₁ (V k))) := by rw [h2C]

section

local notation "U" => standardIdeleClass F b B τ

/-- Each full idele class box is the norm-section product of the reciprocal exponential interval
with the corresponding norm-one idele class box. -/
private theorem standardIdeleClass_eq_normSectionNeighborhood (k : ℕ) :
    U k = normSectionNeighborhood
      ((QuotientGroup.mk' (IdeleGroup.principalSubgroup (𝓞 F) F)).comp τ)
      (fun j ↦ (ideleClassNorm F).ker.subtype '' standardIdeleClassNormOne F b B j) k := by
  ext x
  simp only [standardIdeleClass, standardIdele, standardIdeleClassNormOne,
    normSectionNeighborhood, Set.mem_image, Set.mem_mul]
  constructor
  · rintro ⟨_, ⟨_, ⟨t, ht, rfl⟩, _, ⟨h, hh, rfl⟩, rfl⟩, rfl⟩
    exact ⟨QuotientGroup.mk (τ t), ⟨t, ht, rfl⟩, QuotientGroup.mk h.val,
      ⟨⟨QuotientGroup.mk h.val, h.property⟩, ⟨h, hh, rfl⟩, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨t, ht, rfl⟩, _, ⟨_, ⟨h, hh, rfl⟩, rfl⟩, rfl⟩
    exact ⟨τ t * h.val, ⟨τ t, ⟨t, ht, rfl⟩, h.val, ⟨h, hh, rfl⟩, rfl⟩, rfl⟩

include hB hbasis hτ hsec in
/-- Paper: Lemma A.5.2.17(1), p. 697. The standard sets in the full idele class group
form a D′-sequence. -/
theorem standardIdeleClass_isDPrimeSequence (μ : Measure 𝒞) [μ.IsHaarMeasure] :
    IsDPrimeSequence μ U := by
  let : T2Space 𝒞 := (ideleGroup_quotient.{_, 0} F).2.2.2.2.2.1
  let : LocallyCompactSpace 𝒞 := (ideleGroup_quotient.{_, 0} F).2.2.2.2.2.2.1
  let : BorelSpace 𝒞 := ⟨rfl⟩
  let : SecondCountableTopology 𝕀 := idele_secondCountable F
  let : SecondCountableTopology 𝒞 := inferInstanceAs
    (SecondCountableTopology (𝕀 ⧸ IdeleGroup.principalSubgroup (𝓞 F) F))
  let q := QuotientGroup.mk' (IdeleGroup.principalSubgroup (𝓞 F) F)
  let τC : ℝ≥0ˣ →* 𝒞 := q.comp τ
  have hτC : Continuous τC := QuotientGroup.continuous_mk.comp hτ
  have hsecC : RightInverse τC (ideleClassNorm F) := fun t ↦ hsec t
  have hCclosed : IsClosed ((ideleClassNorm F).ker : Set 𝒞) :=
    isClosed_singleton.preimage (isProperMap_ideleClassNorm F).continuous
  let : LocallyCompactSpace (ideleClassNorm F).ker := hCclosed.locallyCompactSpace
  have heq : U = normSectionNeighborhood τC
      (fun j ↦ (ideleClassNorm F).ker.subtype '' standardIdeleClassNormOne F b B j) :=
    funext (standardIdeleClass_eq_normSectionNeighborhood F b B τ)
  rw [heq]
  exact normSectionNeighborhood_isDPrimeSequence (isProperMap_ideleClassNorm F).continuous
    hτC hsecC (standardIdeleClassNormOne F b B) Measure.haar
    (standardIdeleClassNormOne_isDPrimeSequence F b B hB hbasis Measure.haar) μ

include hB hbasis hτ hsec in
/-- Paper: Lemma A.5.2.17(1), p. 697. The standard sets in the full idele class group
are open. -/
theorem standardIdeleClass_isOpen (k : ℕ) : IsOpen (U k) :=
  QuotientGroup.isOpenMap_coe _ (standardIdele_isOpen F b B τ hB hbasis hτ hsec k)

include hB hbasis hτ hsec in
/-- Paper: Lemma A.5.2.17(1), p. 697. The standard sets in the full idele class group
are symmetric. -/
theorem standardIdeleClass_inv (k : ℕ) : (U k)⁻¹ = U k := by
  change (QuotientGroup.mk' (IdeleGroup.principalSubgroup (𝓞 F) F) '' standardIdele F b B τ k)⁻¹ =
    QuotientGroup.mk' (IdeleGroup.principalSubgroup (𝓞 F) F) '' standardIdele F b B τ k
  rw [← Set.image_inv, inv_ideleNormSectionNeighborhood F b B τ hB hbasis hτ hsec k]

include hB hbasis hτ hsec in
/-- Paper: Remark A.5.2.19, p. 698. For the full idele class group every constant above
2^(m+1) satisfies the strict doubling inequality, since the log norm adds one coordinate. -/
theorem standardIdeleClass_doubling (μ : Measure 𝒞) [μ.IsHaarMeasure]
    {C : ℝ} (hC : (2 : ℝ) ^ (Units.rank F + InfinitePlace.nrComplexPlaces F + 1) < C) (k : ℕ) :
    μ (U k * (U k)⁻¹) < ENNReal.ofReal C * μ (U k) := by
  let : T2Space 𝒞 := (ideleGroup_quotient.{_, 0} F).2.2.2.2.2.1
  let : LocallyCompactSpace 𝒞 := (ideleGroup_quotient.{_, 0} F).2.2.2.2.2.2.1
  let : BorelSpace 𝒞 := ⟨rfl⟩
  let : SecondCountableTopology 𝕀 := idele_secondCountable F
  let : SecondCountableTopology 𝒞 := inferInstanceAs
    (SecondCountableTopology (𝕀 ⧸ IdeleGroup.principalSubgroup (𝓞 F) F))
  let q := QuotientGroup.mk' (IdeleGroup.principalSubgroup (𝓞 F) F)
  let τC : ℝ≥0ˣ →* 𝒞 := q.comp τ
  have hτC : Continuous τC := QuotientGroup.continuous_mk.comp hτ
  have hsecC : RightInverse τC (ideleClassNorm F) := fun t ↦ hsec t
  have hCclosed : IsClosed ((ideleClassNorm F).ker : Set 𝒞) :=
    isClosed_singleton.preimage (isProperMap_ideleClassNorm F).continuous
  let : LocallyCompactSpace (ideleClassNorm F).ker := hCclosed.locallyCompactSpace
  have hC' : (2 : ℝ) ^ (Units.rank F + InfinitePlace.nrComplexPlaces F) < C / 2 := by
    rw [pow_succ] at hC
    linarith
  rw [standardIdeleClass_eq_normSectionNeighborhood F b B τ k]
  exact normSectionNeighborhood_doubling (isProperMap_ideleClassNorm F).continuous
    hτC hsecC (standardIdeleClassNormOne F b B) k Measure.haar
    (standardIdeleClassNormOne_doubling F b B hB hbasis Measure.haar hC' k) μ

end

section

local notation "U" => standardOutside F b S B τ

/-- When the global norm section factors through the restricted ideles, each restricted full box
is the norm-section product of the reciprocal exponential interval with the restricted norm-one
box. -/
private theorem standardOutside_eq_normSectionNeighborhood (τS : ℝ≥0ˣ →* Iout)
    (hτS_eq : (incl).comp τS = τ) (k : ℕ) :
    U k = normSectionNeighborhood τS
      (fun j ↦ ((ideleNorm F).comp incl).ker.subtype '' standardOutsideNormOne F b S B j) k := by
  ext g
  simp only [standardOutside, standardIdele, standardOutsideNormOne, normSectionNeighborhood,
    Set.mem_preimage, Set.mem_mul, Set.mem_image, Subgroup.coe_subtype]
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, _, ⟨h, hh, rfl⟩, hg⟩
    have hτt : τ t = incl (τS t) := (congrArg (fun f : ℝ≥0ˣ →* 𝕀 ↦ f t) hτS_eq).symm
    have hmem : incl ((τS t)⁻¹ * g) = h.val := by
      rw [map_mul, map_inv, ← hτt, ← hg, inv_mul_cancel_left]
    have hker : ((ideleNorm F).comp incl) ((τS t)⁻¹ * g) = 1 := by
      change ideleNorm F (incl ((τS t)⁻¹ * g)) = 1
      rw [hmem]
      exact h.property
    refine ⟨τS t, ⟨t, ht, rfl⟩, (τS t)⁻¹ * g, ⟨⟨(τS t)⁻¹ * g, hker⟩, ?_, rfl⟩,
      mul_inv_cancel_left (τS t) g⟩
    have heq : (⟨incl ((τS t)⁻¹ * g), hker⟩ : I₁) = h := Subtype.ext hmem
    rwa [heq]
  · rintro ⟨_, ⟨t, ht, rfl⟩, _, ⟨h, hh, rfl⟩, rfl⟩
    have hτt : incl (τS t) = τ t := congrArg (fun f : ℝ≥0ˣ →* 𝕀 ↦ f t) hτS_eq
    exact ⟨τ t, ⟨t, ht, rfl⟩, incl h.val, ⟨⟨incl h.val, h.property⟩, hh, rfl⟩,
      by rw [← hτt, ← map_mul]⟩

include hB hbasis hτ hsec hfactor in
/-- Paper: Lemma A.5.2.17(2), p. 697. The standard sets in the restricted ideles
form a D′-sequence. -/
theorem standardOutside_isDPrimeSequence
    [MeasurableSpace Iout] [BorelSpace Iout] (μ : Measure Iout) [μ.IsHaarMeasure] :
    IsDPrimeSequence μ U := by
  obtain ⟨τS, hτS, hτS_eq⟩ := hfactor
  let : T2Space 𝕀 := (ideleGroup_topology F).1
  let : LocallyCompactSpace 𝕀 := (ideleGroup_topology F).2.1
  let : SecondCountableTopology 𝕀 := idele_secondCountable F
  let : T2Space Iout := (isOpenEmbedding_integralAdeleUnits F S).isEmbedding.t2Space
  let : LocallyCompactSpace Iout := (isOpenEmbedding_integralAdeleUnits F S).locallyCompactSpace
  let : SecondCountableTopology Iout :=
    (isOpenEmbedding_integralAdeleUnits F S).isEmbedding.secondCountableTopology
  let nOut : Iout →* ℝ≥0ˣ := (ideleNorm F).comp incl
  have hnOut : Continuous nOut :=
    (ideleGroup_topology F).2.2.2.2.1.comp (isOpenEmbedding_integralAdeleUnits F S).continuous
  have hsecS : RightInverse τS nOut := fun t ↦ by
    change ideleNorm F (incl (τS t)) = t
    have hτt : incl (τS t) = τ t := congrArg (fun f : ℝ≥0ˣ →* 𝕀 ↦ f t) hτS_eq
    rw [hτt, hsec t]
  have hclosed : IsClosed (Iout₁ : Set Iout) := isClosed_singleton.preimage hnOut
  let : LocallyCompactSpace Iout₁ := hclosed.locallyCompactSpace
  have heq : U = normSectionNeighborhood τS
      (fun j ↦ nOut.ker.subtype '' standardOutsideNormOne F b S B j) :=
    funext (standardOutside_eq_normSectionNeighborhood F b S B τ τS hτS_eq)
  rw [heq]
  exact normSectionNeighborhood_isDPrimeSequence hnOut hτS hsecS
    (standardOutsideNormOne F b S B) Measure.haar
    (standardOutsideNormOne_isDPrimeSequence F b S B hB hbasis Measure.haar) μ

include hB hbasis hτ hsec hfactor in
/-- Paper: Lemma A.5.2.17(2), p. 697. The standard sets in the restricted ideles
are open. -/
theorem standardOutside_isOpen (k : ℕ) : IsOpen (U k) :=
  (standardIdele_isOpen F b B τ hB hbasis hτ hsec k).preimage
    (isOpenEmbedding_integralAdeleUnits F S).continuous

include hB hbasis hτ hsec hfactor in
/-- Paper: Lemma A.5.2.17(2), p. 697. The standard sets in the restricted ideles
are symmetric. -/
theorem standardOutside_inv (k : ℕ) : (U k)⁻¹ = U k := by
  ext g
  simp only [standardOutside, Set.mem_inv, Set.mem_preimage, map_inv]
  change (incl g)⁻¹ ∈ standardIdele F b B τ k ↔ incl g ∈ standardIdele F b B τ k
  rw [← Set.mem_inv, inv_ideleNormSectionNeighborhood F b B τ hB hbasis hτ hsec k]

include hB hbasis hτ hsec hfactor in
/-- Paper: Remark A.5.2.19, p. 698. Doubling each continuous interval multiplies
the Haar measure of the box by two per coordinate. The finite subgroup contributes factor one. -/
theorem standardOutside_measure_mul_inv
    [MeasurableSpace Iout] [BorelSpace Iout] (μ : Measure Iout) [μ.IsHaarMeasure] (k : ℕ) :
    μ (U k * (U k)⁻¹) = (2 : ℝ≥0∞) ^ (Units.rank F + InfinitePlace.nrComplexPlaces F + 1) * μ (U k) := by
  obtain ⟨τS, hτS, hτS_eq⟩ := hfactor
  let : T2Space 𝕀 := (ideleGroup_topology F).1
  let : LocallyCompactSpace 𝕀 := (ideleGroup_topology F).2.1
  let : SecondCountableTopology 𝕀 := idele_secondCountable F
  let : T2Space Iout := (isOpenEmbedding_integralAdeleUnits F S).isEmbedding.t2Space
  let : LocallyCompactSpace Iout := (isOpenEmbedding_integralAdeleUnits F S).locallyCompactSpace
  let : SecondCountableTopology Iout :=
    (isOpenEmbedding_integralAdeleUnits F S).isEmbedding.secondCountableTopology
  let nOut : Iout →* ℝ≥0ˣ := (ideleNorm F).comp incl
  have hnOut : Continuous nOut :=
    (ideleGroup_topology F).2.2.2.2.1.comp (isOpenEmbedding_integralAdeleUnits F S).continuous
  have hsecS : RightInverse τS nOut := fun t ↦ by
    change ideleNorm F (incl (τS t)) = t
    have hτt : incl (τS t) = τ t := congrArg (fun f : ℝ≥0ˣ →* 𝕀 ↦ f t) hτS_eq
    rw [hτt, hsec t]
  have hclosed : IsClosed (Iout₁ : Set Iout) := isClosed_singleton.preimage hnOut
  let : LocallyCompactSpace Iout₁ := hclosed.locallyCompactSpace
  rw [standardOutside_eq_normSectionNeighborhood F b S B τ τS hτS_eq k]
  exact normSectionNeighborhood_measure_mul_inv hnOut hτS hsecS
    (standardOutsideNormOne F b S B) k (Units.rank F + InfinitePlace.nrComplexPlaces F) Measure.haar
    (standardOutsideNormOne_measure_mul_inv F b S B hB hbasis Measure.haar k) μ

include hB hbasis hτ hsec hfactor in
/-- Paper: Remark A.5.2.19, p. 698. For the restricted ideles every constant above
2^(m+1) satisfies the strict doubling inequality, since the log norm adds one coordinate. -/
theorem standardOutside_doubling
    [MeasurableSpace Iout] [BorelSpace Iout] (μ : Measure Iout) [μ.IsHaarMeasure]
    {C : ℝ} (hC : (2 : ℝ) ^ (Units.rank F + InfinitePlace.nrComplexPlaces F + 1) < C) (k : ℕ) :
    μ (U k * (U k)⁻¹) < ENNReal.ofReal C * μ (U k) :=
  doubling_of_measure_mul_inv
    (standardOutside_isDPrimeSequence F b S B τ hB hbasis hτ hsec hfactor μ) k
    (standardOutside_measure_mul_inv F b S B τ hB hbasis hτ hsec hfactor μ k) hC

end

section

local notation "U" => standardOutsideClass F b S B τ

/-- When the global norm section factors through the restricted ideles, each restricted idele
class box is the norm-section product of the reciprocal exponential interval with the restricted
norm-one class box. -/
private theorem standardOutsideClass_eq_normSectionNeighborhood (τS : ℝ≥0ˣ →* Iout)
    (hτS_eq : (incl).comp τS = τ) (k : ℕ) :
    U k = normSectionNeighborhood
      ((QuotientGroup.mk' (Units.map (integralAdeleDiagonal F S).toMonoidHom).range).comp τS)
      (fun j ↦ (sIdeleClassNorm F S).ker.subtype '' standardOutsideClassNormOne F b S B j) k := by
  have hout := standardOutside_eq_normSectionNeighborhood F b S B τ τS hτS_eq k
  ext x
  simp only [standardOutsideClass, hout, standardOutsideClassNormOne, normSectionNeighborhood,
    Set.mem_image, Set.mem_mul, Subgroup.coe_subtype]
  constructor
  · rintro ⟨_, ⟨_, ⟨t, ht, rfl⟩, _, ⟨h, hh, rfl⟩, rfl⟩, rfl⟩
    exact ⟨QuotientGroup.mk (τS t), ⟨t, ht, rfl⟩, QuotientGroup.mk h.val,
      ⟨⟨QuotientGroup.mk h.val, ((sIdeleNorm_spec F S).1 h.val).symm.trans h.property⟩,
        ⟨h, hh, rfl⟩, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨t, ht, rfl⟩, _, ⟨_, ⟨h, hh, rfl⟩, rfl⟩, rfl⟩
    exact ⟨τS t * h.val, ⟨τS t, ⟨t, ht, rfl⟩, h.val, ⟨h, hh, rfl⟩, rfl⟩, rfl⟩

include hB hbasis hτ hsec hfactor in
/-- Paper: Lemma A.5.2.17(2), p. 697. The standard sets in the restricted idele class group
form a D′-sequence. -/
theorem standardOutsideClass_isDPrimeSequence
    [MeasurableSpace (SIdeleClassGroup F S)] [BorelSpace (SIdeleClassGroup F S)]
    (μ : Measure (SIdeleClassGroup F S)) [μ.IsHaarMeasure] :
    IsDPrimeSequence μ U := by
  obtain ⟨τS, hτS, hτS_eq⟩ := hfactor
  let : T2Space (SIdeleClassGroup F S) := (sIdeleClassNorm_descent F S).1
  let : LocallyCompactSpace (SIdeleClassGroup F S) := (sIdeleClassNorm_descent F S).2.1
  let : SecondCountableTopology 𝕀 := idele_secondCountable F
  let : SecondCountableTopology Iout :=
    (isOpenEmbedding_integralAdeleUnits F S).isEmbedding.secondCountableTopology
  let : SecondCountableTopology (SIdeleClassGroup F S) := inferInstanceAs
    (SecondCountableTopology (Iout ⧸ (Units.map (integralAdeleDiagonal F S).toMonoidHom).range))
  let qS := QuotientGroup.mk' (Units.map (integralAdeleDiagonal F S).toMonoidHom).range
  let τC : ℝ≥0ˣ →* SIdeleClassGroup F S := qS.comp τS
  have hτC : Continuous τC := QuotientGroup.continuous_mk.comp hτS
  have hsecC : RightInverse τC (sIdeleClassNorm F S) := fun t ↦ by
    change sIdeleClassNorm F S (qS (τS t)) = t
    rw [(sIdeleClassNorm_descent F S).2.2.2.2.1 (τS t), MonoidHom.comp_apply,
      ← (sIdeleNorm_spec F S).1 (τS t)]
    have hτt : incl (τS t) = τ t := congrArg (fun f : ℝ≥0ˣ →* 𝕀 ↦ f t) hτS_eq
    rw [hτt, hsec t]
  have hCclosed : IsClosed ((sIdeleClassNorm F S).ker : Set (SIdeleClassGroup F S)) :=
    isClosed_singleton.preimage (sIdeleClassNorm_descent F S).2.2.1
  let : LocallyCompactSpace (sIdeleClassNorm F S).ker := hCclosed.locallyCompactSpace
  have heq : U = normSectionNeighborhood τC
      (fun j ↦ (sIdeleClassNorm F S).ker.subtype '' standardOutsideClassNormOne F b S B j) :=
    funext (standardOutsideClass_eq_normSectionNeighborhood F b S B τ τS hτS_eq)
  rw [heq]
  exact normSectionNeighborhood_isDPrimeSequence (sIdeleClassNorm_descent F S).2.2.1
    hτC hsecC (standardOutsideClassNormOne F b S B) Measure.haar
    (standardOutsideClassNormOne_isDPrimeSequence F b S B hB hbasis Measure.haar) μ

include hB hbasis hτ hsec hfactor in
/-- Paper: Lemma A.5.2.17(2), p. 697. The standard sets in the restricted idele class group
are open. -/
theorem standardOutsideClass_isOpen (k : ℕ) : IsOpen (U k) :=
  QuotientGroup.isOpenMap_coe _
    (standardOutside_isOpen F b S B τ hB hbasis hτ hsec hfactor k)

include hB hbasis hτ hsec hfactor in
/-- Paper: Lemma A.5.2.17(2), p. 697. The standard sets in the restricted idele class group
are symmetric. -/
theorem standardOutsideClass_inv (k : ℕ) : (U k)⁻¹ = U k := by
  change (QuotientGroup.mk' (Units.map (integralAdeleDiagonal F S).toMonoidHom).range ''
      standardOutside F b S B τ k)⁻¹ =
    QuotientGroup.mk' (Units.map (integralAdeleDiagonal F S).toMonoidHom).range ''
      standardOutside F b S B τ k
  rw [← Set.image_inv, standardOutside_inv F b S B τ hB hbasis hτ hsec hfactor k]

include hB hbasis hτ hsec hfactor in
/-- Paper: Remark A.5.2.19, p. 698. For the restricted idele class group every constant above
2^(m+1) satisfies the strict doubling inequality, since the log norm adds one coordinate. -/
theorem standardOutsideClass_doubling
    [MeasurableSpace (SIdeleClassGroup F S)] [BorelSpace (SIdeleClassGroup F S)]
    (μ : Measure (SIdeleClassGroup F S)) [μ.IsHaarMeasure]
    {C : ℝ} (hC : (2 : ℝ) ^ (Units.rank F + InfinitePlace.nrComplexPlaces F + 1) < C) (k : ℕ) :
    μ (U k * (U k)⁻¹) < ENNReal.ofReal C * μ (U k) := by
  obtain ⟨τS, hτS, hτS_eq⟩ := hfactor
  let : T2Space (SIdeleClassGroup F S) := (sIdeleClassNorm_descent F S).1
  let : LocallyCompactSpace (SIdeleClassGroup F S) := (sIdeleClassNorm_descent F S).2.1
  let : SecondCountableTopology 𝕀 := idele_secondCountable F
  let : SecondCountableTopology Iout :=
    (isOpenEmbedding_integralAdeleUnits F S).isEmbedding.secondCountableTopology
  let : SecondCountableTopology (SIdeleClassGroup F S) := inferInstanceAs
    (SecondCountableTopology (Iout ⧸ (Units.map (integralAdeleDiagonal F S).toMonoidHom).range))
  let qS := QuotientGroup.mk' (Units.map (integralAdeleDiagonal F S).toMonoidHom).range
  let τC : ℝ≥0ˣ →* SIdeleClassGroup F S := qS.comp τS
  have hτC : Continuous τC := QuotientGroup.continuous_mk.comp hτS
  have hsecC : RightInverse τC (sIdeleClassNorm F S) := fun t ↦ by
    change sIdeleClassNorm F S (qS (τS t)) = t
    rw [(sIdeleClassNorm_descent F S).2.2.2.2.1 (τS t), MonoidHom.comp_apply,
      ← (sIdeleNorm_spec F S).1 (τS t)]
    have hτt : incl (τS t) = τ t := congrArg (fun f : ℝ≥0ˣ →* 𝕀 ↦ f t) hτS_eq
    rw [hτt, hsec t]
  have hCclosed : IsClosed ((sIdeleClassNorm F S).ker : Set (SIdeleClassGroup F S)) :=
    isClosed_singleton.preimage (sIdeleClassNorm_descent F S).2.2.1
  let : LocallyCompactSpace (sIdeleClassNorm F S).ker := hCclosed.locallyCompactSpace
  have hC' : (2 : ℝ) ^ (Units.rank F + InfinitePlace.nrComplexPlaces F) < C / 2 := by
    rw [pow_succ] at hC
    linarith
  rw [standardOutsideClass_eq_normSectionNeighborhood F b S B τ τS hτS_eq k]
  exact normSectionNeighborhood_doubling (sIdeleClassNorm_descent F S).2.2.1
    hτC hsecC (standardOutsideClassNormOne F b S B) k Measure.haar
    (standardOutsideClassNormOne_doubling F b S B hB hbasis Measure.haar hC' k) μ

end

end Global

end StandardSequences

end RiemannMasullo
