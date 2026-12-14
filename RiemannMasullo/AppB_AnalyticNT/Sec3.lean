module

import Mathlib.Analysis.Meromorphic.Divisor
import Mathlib.Data.Set.Finite.List
public import RiemannMasullo.AppB_AnalyticNT.Sec2
public import RiemannMasullo.AppC_LCTVS.Sec5b
import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Asymptotics
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import RiemannMasullo.ForMathlib.Analysis.Complex.RectangleIntegral
import RiemannMasullo.ForMathlib.Analysis.LocallyConvex.HahnBanach
import RiemannMasullo.ForMathlib.Analysis.Meromorphic.PrincipalPart

/-!
# Slow growth near poles and the asymptotic residue theorem

Masullo, §B.3, p. 737. The residue limit uses rectangles whose horizontal
edges lie at the selected heights on the two index tails. The relative theorem
takes the limit in a common character stage.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Asymptotics BigOperators Topology

namespace RiemannMasullo

local notation "verticalPoint" =>
  (fun (σ y : ℝ) ↦ (σ : ℂ) + (y : ℂ) * Complex.I)
local notation "verticalTrace" =>
  (fun (f : ℂ → ℂ) (σ : ℝ) (y : ℝ) ↦ f (verticalPoint σ y))
local notation "openStrip" => (fun a b : ℝ ↦ Complex.re ⁻¹' Ioo a b)
local notation "atAbsInfty" => (comap abs atTop)
local notation "twoPiI" => (2 * (Real.pi : ℂ) * Complex.I)

/-- Paper: Definition B.3.1.1, p. 738. The selected integer-indexed heights increase
strictly, escape at the two respective ends, and have polynomial upper growth. -/
structure SlowGrowthHeights (T : ℤ → ℝ) : Prop where
  strictMono : StrictMono T
  atTop : Tendsto T Filter.atTop Filter.atTop
  atBot : Tendsto T Filter.atBot Filter.atBot
  polynomial : ∃ α > (0 : ℝ), T =O[atAbsInfty] (fun k : ℤ ↦ |(k : ℝ)| ^ α)

/-- Paper: Definition B.3.1.1, p. 738. The heights and both interior lines witness
slow growth. One height-weighted bound holds on all horizontal segments, and
the continuous trace on each vertical side grows at most polynomially.
The witnessing sequences of the definition are those admitting two such sides. -/
structure SlowGrowthContour (f : ℂ → ℂ) (a b u v : ℝ) (T : ℤ → ℝ) : Prop where
  meromorphic : MeromorphicOn f (openStrip a b)
  heights : SlowGrowthHeights T
  horizontalHolomorphic : ∀ k : ℤ, ∃ δ > (0 : ℝ), DifferentiableOn ℂ f
    (openStrip a b ∩ Complex.im ⁻¹' Ioo (T k - δ) (T k + δ))
  horizontalBound : ∃ β A : ℝ, 0 < β ∧ 0 < A ∧ ∀ (k : ℤ), ∀ σ ∈ Ioo a b,
    ‖f (verticalPoint σ (T k))‖ ≤ A * (1 + |T k|) ^ β
  left_mem : a < u
  ordered : u < v
  right_mem : v < b
  sides : ∀ σ ∈ ({u, v} : Set ℝ), Continuous (verticalTrace f σ) ∧
    ∃ γ > (0 : ℝ), verticalTrace f σ =O[atAbsInfty] (fun y : ℝ ↦ |y| ^ γ)

/-- Paper: Definition B.3.1.1, p. 738. The heights `T` witness slow growth near the
poles of `f` if two interior vertical lines form a slow-growth contour with them. -/
def WitnessesSlowGrowthNearPoles (f : ℂ → ℂ) (a b : ℝ) (T : ℤ → ℝ) : Prop :=
  ∃ u v : ℝ, SlowGrowthContour f a b u v T

/-- Paper: Definition B.3.1.1, p. 738. A meromorphic function has slow growth near
its poles on the strip if it admits a witnessing sequence of heights. -/
def HasSlowGrowthNearPoles (f : ℂ → ℂ) (a b : ℝ) : Prop :=
  ∃ T : ℤ → ℝ, WitnessesSlowGrowthNearPoles f a b T

private theorem slowGrowthHeights_intCast_add (c : ℝ) :
    SlowGrowthHeights (fun k : ℤ ↦ (k : ℝ) + c) := by
  refine ⟨fun j k hjk ↦ add_lt_add_left (show (j : ℝ) < (k : ℝ) by exact_mod_cast hjk) c, ?_, ?_, ?_⟩
  · exact tendsto_atTop_add_const_right _ _ tendsto_intCast_atTop_atTop
  · exact tendsto_atBot_add_const_right _ _ (tendsto_intCast_atBot_iff.mpr tendsto_id)
  · refine ⟨1, zero_lt_one, Asymptotics.IsBigO.of_bound (1 + |c|) ?_⟩
    have hIndex := (tendsto_intCast_atTop_atTop (R := ℝ)).comp
      (tendsto_comap : Tendsto (abs : ℤ → ℤ) atAbsInfty atTop)
    filter_upwards [hIndex.eventually_ge_atTop 1] with k hk
    rw [Function.comp_apply, Int.cast_abs] at hk
    simp only [Real.rpow_one, Real.norm_eq_abs, abs_abs]
    calc
      |(k : ℝ) + c| ≤ |(k : ℝ)| + |c| := abs_add_le ..
      _ ≤ (1 + |c|) * |(k : ℝ)| := by
        rw [add_mul, one_mul]
        exact add_le_add_right (le_mul_of_one_le_right (abs_nonneg c) hk) _

private theorem exists_slowGrowthSides {a b : ℝ} (hab : a < b) :
    ∃ u v : ℝ, a < u ∧ u < v ∧ v < b := by
  refine ⟨(2 * a + b) / 3, (a + 2 * b) / 3, ?_, ?_, ?_⟩ <;> linarith

/-- Paper: Definition B.3.1.1, p. 738. Integer heights witness slow growth for
the zero function on every nonempty strip.
Deviation: This is a sanity check for the witnessing heights and sides. -/
theorem witnessesSlowGrowthNearPoles_zero {a b : ℝ} (hab : a < b) :
    WitnessesSlowGrowthNearPoles (fun _ ↦ 0) a b (fun k : ℤ ↦ (k : ℝ)) := by
  obtain ⟨u, v, hu, huv, hv⟩ := exists_slowGrowthSides hab
  refine ⟨u, v, ?_, ?_, ?_, ?_, hu, huv, hv, ?_⟩
  · exact fun z _ ↦ (analyticAt_const (x := z) (v := (0 : ℂ))).meromorphicAt
  · simpa only [add_zero] using slowGrowthHeights_intCast_add 0
  · exact fun _ ↦ ⟨1, zero_lt_one, differentiableOn_const (c := (0 : ℂ))⟩
  · refine ⟨1, 1, zero_lt_one, zero_lt_one, fun k σ hσ ↦ ?_⟩
    simp
    positivity
  · exact fun _ _ ↦ ⟨continuous_const, 1, zero_lt_one, Asymptotics.isBigO_zero _ _⟩

/-- Paper: Definition B.3.1.1, p. 738. Half-integer heights witness slow growth
for the reciprocal on the strip from −1 to 1, and its pole at zero is simple.
Deviation: This is a sanity check with explicit witnessing sides. -/
theorem hasSlowGrowthNearPoles_one_div :
    SlowGrowthContour (fun z : ℂ ↦ 1 / z) (-1) 1 (-1 / 2) (1 / 2)
      (fun k : ℤ ↦ (k : ℝ) + 1 / 2) ∧ meromorphicOrderAt (fun z : ℂ ↦ 1 / z) 0 = -1 := by
  constructor
  · let T (k : ℤ) : ℝ := (k : ℝ) + 1 / 2
    have hHeight (k : ℤ) : (1 / 2 : ℝ) ≤ |T k| := by
      change (1 / 2 : ℝ) ≤ |(k : ℝ) + 1 / 2|
      rcases le_or_gt 0 k with hk | hk
      · have hk' : 0 ≤ (k : ℝ) := by exact_mod_cast hk
        linarith [le_abs_self ((k : ℝ) + 1 / 2)]
      · have hk' : (k : ℝ) ≤ -1 := Int.cast_le_neg_one_of_neg hk
        linarith [neg_le_abs ((k : ℝ) + 1 / 2)]
    have hReciprocal (σ y : ℝ) {c : ℝ} (hc : 0 < c) (hy : c ≤ |y|) :
        ‖(1 : ℂ) / verticalPoint σ y‖ ≤ c⁻¹ := by
      have hNorm : c ≤ ‖verticalPoint σ y‖ :=
        hy.trans (by simpa using Complex.abs_im_le_norm (verticalPoint σ y))
      rw [one_div, norm_inv]
      exact (inv_le_inv₀ (hc.trans_le hNorm) hc).2 hNorm
    refine ⟨((Meromorphic.const (1 : ℂ)).div Meromorphic.id).meromorphicOn,
      slowGrowthHeights_intCast_add (1 / 2), ?_, ?_, by norm_num, by norm_num, by norm_num, ?_⟩
    · intro k
      refine ⟨1 / 2, by norm_num, fun z hz ↦ ?_⟩
      have hz₀ : z ≠ 0 := by
        rintro rfl
        have him := hz.2
        change T k - 1 / 2 < (0 : ℂ).im ∧ (0 : ℂ).im < T k + 1 / 2 at him
        rw [Complex.zero_im] at him
        exact (not_lt_of_ge (hHeight k))
          (abs_lt.2 ⟨by linarith [him.2], by linarith [him.1]⟩)
      exact ((differentiableAt_const (1 : ℂ)).div differentiableAt_id hz₀).differentiableWithinAt
    · refine ⟨1, 2, zero_lt_one, by norm_num, fun k σ _ ↦ ?_⟩
      rw [Real.rpow_one]
      calc
        ‖(1 : ℂ) / verticalPoint σ (T k)‖ ≤ 2 := by
          simpa only [one_div, inv_inv] using hReciprocal σ (T k) (by norm_num) (hHeight k)
        _ ≤ 2 * (1 + |T k|) := by linarith [abs_nonneg (T k)]
    · intro σ hσ
      have hσ₀ : σ ≠ 0 := by
        simp only [mem_insert_iff, mem_singleton_iff] at hσ
        rcases hσ with rfl | rfl <;> norm_num
      refine ⟨?_, 1, zero_lt_one, Asymptotics.IsBigO.of_bound 1 ?_⟩
      · refine continuous_const.div
          (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)) fun y hz ↦ ?_
        apply hσ₀
        simpa using congrArg Complex.re hz
      · have hY : ∀ᶠ y : ℝ in atAbsInfty, 1 ≤ |y| :=
          tendsto_comap.eventually (eventually_ge_atTop 1)
        filter_upwards [hY] with y hy
        simp only [Real.rpow_one, Real.norm_eq_abs, abs_abs, one_mul]
        exact (by simpa only [inv_one] using hReciprocal σ y zero_lt_one hy :
          ‖(1 : ℂ) / verticalPoint σ y‖ ≤ 1).trans hy
  · have h : meromorphicOrderAt (fun z : ℂ ↦ (z - 0) ^ (-1 : ℤ)) 0 =
        ((-1 : ℤ) : WithTop ℤ) := meromorphicOrderAt_zpow_id_sub_const
    simpa only [sub_zero, zpow_neg_one, one_div, WithTop.LinearOrderedAddCommGroup.coe_neg,
      WithTop.coe_one] using h

/-- Paper: Lemma B.3.1.2, p. 738. The absolute horizontal integral is finite
at every witnessing height and tends to zero on both index tails. Endpoint
values do not affect the interval integral. -/
theorem tendsto_horizontalIntegral_of_slowGrowthNearPoles
    {f Φ : ℂ → ℂ} {a b u v : ℝ} {T : ℤ → ℝ}
    (_hT : SlowGrowthContour f a b u v T)
    (ε : ℝ) (_hε : 0 < ε) (_hΦ : UniformlySchwartzOnStrip Φ (a - ε) (b + ε)) :
    let F (k : ℤ) (σ : ℝ) := ‖Φ (verticalPoint σ (T k)) * f (verticalPoint σ (T k))‖
    (∀ k : ℤ, IntervalIntegrable (F k) volume a b) ∧
      Tendsto (fun k : ℤ ↦ ∫ σ in a..b, F k σ) atAbsInfty (𝓝 0) := by
  intro F
  have hab := _hT.left_mem.trans (_hT.ordered.trans _hT.right_mem)
  obtain ⟨β, A, hβ, hA, hGrowth⟩ := _hT.horizontalBound
  have hNonneg (k : ℤ) (σ : ℝ) : 0 ≤ F k σ := norm_nonneg _
  have hProduct (k : ℤ) (σ : ℝ) (hσ : σ ∈ Ioo a b) {C : ℝ}
      (hC : ‖Φ (verticalPoint σ (T k))‖ ≤ C) :
      F k σ ≤ C * (A * (1 + |T k|) ^ β) := by
    change ‖Φ (verticalPoint σ (T k)) * f (verticalPoint σ (T k))‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul hC (hGrowth k σ hσ) (norm_nonneg _) ((norm_nonneg _).trans hC)
  have hInt (k : ℤ) : IntervalIntegrable (F k) volume a b := by
    have hPoint : Continuous (fun σ : ℝ ↦ verticalPoint σ (T k)) := by fun_prop
    have hΦCont : ContinuousOn (fun σ ↦ Φ (verticalPoint σ (T k))) (Icc a b) := by
      apply _hΦ.2.1.continuousOn.comp hPoint.continuousOn
      intro σ hσ
      simpa using (show a - ε < σ ∧ σ < b + ε by
        exact ⟨by linarith [hσ.1], by linarith [hσ.2]⟩)
    obtain ⟨δ, hδ, hfDiff⟩ := _hT.horizontalHolomorphic k
    have hfCont : ContinuousOn (fun σ ↦ f (verticalPoint σ (T k))) (Ioo a b) := by
      apply hfDiff.continuousOn.comp hPoint.continuousOn
      intro σ hσ
      simpa using (show σ ∈ Ioo a b ∧ T k - δ < T k ∧ T k < T k + δ from
        ⟨hσ, by linarith, by linarith⟩)
    have hFCont : ContinuousOn (F k) (Ioo a b) :=
      ((hΦCont.mono Ioo_subset_Icc_self).mul hfCont).norm
    obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hΦCont.norm
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le, IntegrableOn,
      ← restrict_Ioo_eq_restrict_Ioc]
    have hConst : IntegrableOn (fun _ : ℝ ↦ M * (A * (1 + |T k|) ^ β)) (Ioo a b) volume :=
      integrableOn_const measure_Ioo_lt_top.ne
    apply hConst.mono_nonneg (hFCont.aestronglyMeasurable measurableSet_Ioo)
      (Eventually.of_forall (hNonneg k))
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := a) (b := b))] with σ hσ
    exact hProduct k σ hσ (hM (mem_image_of_mem _ (Ioo_subset_Icc_self hσ)))
  refine ⟨hInt, ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_gt β
  have hN₁ : 1 ≤ N := by
    exact Nat.one_le_iff_ne_zero.mpr (fun he ↦ by subst N; simp at hN; linarith)
  obtain ⟨C, hC, hBound⟩ := _hΦ.2.2 ε _hε (by linarith) N hN₁
  have hHeight : Tendsto (fun k ↦ |T k|) atAbsInfty atTop := by
    rw [comap_abs_atTop]
    exact (tendsto_abs_atBot_atTop.comp _hT.heights.atBot).sup
      (tendsto_abs_atTop_atTop.comp _hT.heights.atTop)
  let B (k : ℤ) := (C * A * (2 : ℝ) ^ β) * |T k| ^ (β - (N : ℝ))
  have hLimit : Tendsto (fun k : ℤ ↦ (b - a) * B k) atAbsInfty (𝓝 0) := by
    have hPow := (tendsto_rpow_neg_atTop (sub_pos.mpr hN)).comp hHeight
    simpa only [Function.comp_def, B, neg_sub, mul_zero] using
      (hPow.const_mul (C * A * (2 : ℝ) ^ β)).const_mul (b - a)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hLimit
  · exact Eventually.of_forall fun k ↦ intervalIntegral.integral_nonneg_of_forall hab.le
      (hNonneg k)
  · have hDecayT : Tendsto T atAbsInfty (comap abs atTop) := tendsto_comap_iff.mpr hHeight
    filter_upwards [hHeight.eventually_ge_atTop 1, hDecayT.eventually hBound] with k hk hd
    have hMajor : ∀ σ ∈ Ioo a b, F k σ ≤ B k := by
      intro σ hσ
      have hΦLe : ‖Φ (verticalPoint σ (T k))‖ ≤ C / |T k| ^ N := by
        apply hd σ
        simpa using Ioo_subset_Icc_self hσ
      have hβLe : (1 + |T k|) ^ β ≤ (2 * |T k|) ^ β :=
        Real.rpow_le_rpow (by positivity) (by linarith) hβ.le
      calc
        F k σ ≤ (C / |T k| ^ N) * (A * (1 + |T k|) ^ β) := hProduct k σ hσ hΦLe
        _ ≤ (C / |T k| ^ N) * (A * (2 * |T k|) ^ β) := by
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hβLe hA.le) (by positivity)
        _ = B k := by
          dsimp only [B]
          rw [Real.mul_rpow (by norm_num : 0 ≤ (2 : ℝ)) (abs_nonneg _),
            Real.rpow_sub (zero_lt_one.trans_le hk), Real.rpow_natCast]
          ring
    calc
      (∫ σ in a..b, F k σ) ≤ ∫ _ in a..b, B k :=
        intervalIntegral.integral_mono_on_of_le_Ioo hab.le (hInt k) intervalIntegrable_const hMajor
      _ = (b - a) * B k := by rw [intervalIntegral.integral_const, smul_eq_mul]

/-- Paper: Theorem B.3.2.1(2), p. 739. The trace of the product is absolutely
integrable on an interior vertical line where the trace of `f` is continuous
and polynomially bounded. -/
theorem verticalIntegrable_mul_of_polynomialGrowth {f Φ : ℂ → ℂ} {a b σ : ℝ}
    (hΦ : UniformlySchwartzOnStrip Φ a b) (hσ : σ ∈ Ioo a b)
    (hContinuous : Continuous (verticalTrace f σ))
    (hGrowth : ∃ γ > (0 : ℝ), verticalTrace f σ =O[atAbsInfty] (fun y : ℝ ↦ |y| ^ γ)) :
    Complex.VerticalIntegrable (fun z ↦ Φ z * f z) σ := by
  have hΦContinuous : Continuous (verticalTrace Φ σ) := by
    apply hΦ.2.1.continuousOn.comp_continuous
    · fun_prop
    · intro y
      simpa using hσ
  obtain ⟨γ, hγ, hGrowth⟩ := hGrowth
  obtain ⟨A, hA, hBound⟩ := Asymptotics.isBigO_iff'.mp hGrowth
  obtain ⟨N, hN⟩ := exists_nat_gt (γ + 2)
  have hN₁ : 1 ≤ N := by
    exact_mod_cast (show (1 : ℝ) ≤ N by linarith)
  let ε := min (σ - a) (b - σ) / 2
  have hε : 0 < ε := half_pos (lt_min (sub_pos.mpr hσ.1) (sub_pos.mpr hσ.2))
  have hleft : a + ε < σ := by dsimp [ε]; linarith [min_le_left (σ - a) (b - σ), hσ.1]
  have hright : σ < b - ε := by dsimp [ε]; linarith [min_le_right (σ - a) (b - σ), hσ.2]
  obtain ⟨C, hC, hDecay⟩ := hΦ.2.2 ε hε (hleft.trans hright) N hN₁
  unfold Complex.VerticalIntegrable
  apply (hΦContinuous.mul hContinuous).locallyIntegrable.integrable_of_isBigO_cocompact _
    (integrable_inv_one_add_sq.integrableAtFilter _)
  rw [cocompact_eq_atBot_atTop, ← comap_abs_atTop]
  apply Asymptotics.IsBigO.of_bound (2 * (C * A))
  have hLarge : ∀ᶠ y : ℝ in atAbsInfty, 1 ≤ |y| :=
    tendsto_comap.eventually (eventually_ge_atTop 1)
  filter_upwards [hBound, hDecay, hLarge] with y hy hΦy hy₁
  have hyPos : 0 < |y| := zero_lt_one.trans_le hy₁
  have hySq : 1 ≤ y ^ 2 := by
    rw [← sq_abs]
    exact one_le_pow₀ hy₁
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg y) _)] at hy
  calc
    ‖Φ (verticalPoint σ y) * f (verticalPoint σ y)‖
        ≤ (C / |y| ^ N) * (A * |y| ^ γ) := by
      rw [norm_mul]
      exact mul_le_mul (hΦy σ ⟨hleft.le, hright.le⟩) hy (norm_nonneg _) (by positivity)
    _ = (C * A) * |y| ^ (γ - (N : ℝ)) := by
      rw [Real.rpow_sub hyPos, Real.rpow_natCast]
      ring
    _ ≤ (C * A) * |y| ^ (-2 : ℝ) := by
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hy₁ (by linarith))
        (by positivity)
    _ ≤ 2 * (C * A) * ‖(1 + y ^ 2)⁻¹‖ := by
      rw [Real.rpow_neg (abs_nonneg y), Real.rpow_two, sq_abs,
        Real.norm_of_nonneg (by positivity), ← div_eq_mul_inv, ← div_eq_mul_inv]
      apply (div_le_div_iff₀ (by linarith) (by positivity)).mpr
      nlinarith [mul_nonneg (mul_nonneg hC.le hA.le) (sub_nonneg.mpr hySq)]

/-- Paper: Theorem B.3.2.1, p. 739. For a meromorphic germ, the residue is the
normalized counterclockwise circle integral in the limit of small positive radii. -/
def complexResidue (f : ℂ → ℂ) (ρ : ℂ) : ℂ :=
  limUnder (𝓝[>] (0 : ℝ)) (fun r ↦ circleIntegral f ρ r / twoPiI)

/-- Paper: Theorem B.3.2.1, p. 739. Dividing a function holomorphic near `ρ` by
`z - ρ` gives residue equal to the numerator at `ρ`.
Deviation: Sanity check for the residue normalization at a simple pole. -/
theorem complexResidue_div_sub {g : ℂ → ℂ} {ρ : ℂ} (hg : AnalyticAt ℂ g ρ) :
    complexResidue (fun z ↦ g z / (z - ρ)) ρ = g ρ := by
  obtain ⟨R, hR, hgR⟩ := hg.exists_ball_analyticOnNhd
  refine (tendsto_const_nhds.congr' ?_).limUnder_eq
  filter_upwards [Ioo_mem_nhdsGT hR] with r hr
  have hsub : Metric.closedBall ρ r ⊆ Metric.ball ρ R := Metric.closedBall_subset_ball hr.2
  have hint : circleIntegral (fun z ↦ g z / (z - ρ)) ρ r = twoPiI * g ρ := by
    have h := Complex.circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
      (f := g) Set.countable_empty (Metric.mem_ball_self hr.1)
      (fun z hz ↦ (hgR z (hsub hz)).continuousAt.continuousWithinAt)
      (fun z hz ↦ (hgR z (hsub (Metric.ball_subset_closedBall hz.1))).differentiableAt)
    simpa [div_eq_inv_mul] using h
  rw [hint, mul_div_cancel_left₀]
  simp [Real.pi_ne_zero, Complex.I_ne_zero]

set_option quotPrecheck false in
local notation "rectanglePoles" =>
  (fun (f : ℂ → ℂ) (σ₁ σ₂ t₁ t₂ : ℝ) ↦
    {ρ : ℂ | ρ.re ∈ Ioo σ₁ σ₂ ∧ ρ.im ∈ Ioo t₁ t₂ ∧ meromorphicOrderAt f ρ < 0})

/-- Paper: Theorem B.3.2.1(1), p. 739. An open rectangle whose vertical sides
are interior to the strip contains only finitely many poles. -/
theorem finite_rectanglePoles {f : ℂ → ℂ} {a b σ₁ σ₂ t₁ t₂ : ℝ}
    (hf : MeromorphicOn f (openStrip a b)) (hσ₁ : a < σ₁) (hσ₂ : σ₂ < b) :
    (rectanglePoles f σ₁ σ₂ t₁ t₂).Finite := by
  let K := (Icc σ₁ σ₂) ×ℂ (Icc t₁ t₂)
  have hK : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  have hmer : MeromorphicOn f K := fun z hz ↦ hf z ⟨hσ₁.trans_le hz.1.1, hz.1.2.trans_lt hσ₂⟩
  apply ((MeromorphicOn.divisor f K).finiteSupport hK).subset
  intro z hz
  have hzK : z ∈ K := ⟨⟨hz.1.1.le, hz.1.2.le⟩, ⟨hz.2.1.1.le, hz.2.1.2.le⟩⟩
  change (MeromorphicOn.divisor f K z) ≠ 0
  rw [MeromorphicOn.divisor_apply hmer hzK, Ne, WithTop.untop₀_eq_zero]
  exact not_or.mpr ⟨ne_of_lt hz.2.2, ne_top_of_lt (hz.2.2.trans_le le_top)⟩

local notation "polarPart" =>
  (fun (ρ : ℂ) (n : ℕ) (c : ℕ → ℂ) (z : ℂ) ↦
    ∑ k ∈ Finset.range n, c k * (z - ρ) ^ (-(k : ℤ) - 1))

/-- The term of a polar expansion with exponent `-1` determines its circle
residue. The expression also gives zero for the empty expansion. -/
private theorem complexResidue_eq_polar_coefficient {g H : ℂ → ℂ} {ρ : ℂ} {n : ℕ}
    {c : ℕ → ℂ} (hH : AnalyticAt ℂ H ρ)
    (he : g =ᶠ[𝓝[≠] ρ] (fun z ↦ H z + polarPart ρ n c z)) :
    complexResidue g ρ = ∑ k ∈ Finset.range n, (if k = 0 then c k else 0) := by
  obtain ⟨δ, hδ, hEq⟩ := Metric.nhdsWithin_basis_ball.eventually_iff.mp he
  obtain ⟨R, hR, hA⟩ := hH.exists_ball_analyticOnNhd
  refine (tendsto_const_nhds.congr' ?_).limUnder_eq
  filter_upwards [Ioo_mem_nhdsGT (lt_min hδ hR)] with r hr
  have hrδ := hr.2.trans_le (min_le_left δ R)
  have hrR := hr.2.trans_le (min_le_right δ R)
  have hsne (z : ℂ) (hz : z ∈ Metric.sphere ρ r) : z ≠ ρ := by
    rintro rfl
    exact hr.1.ne (by simpa using hz)
  have hC : ∀ k ∈ Finset.range n,
      ContinuousOn (fun z : ℂ ↦ c k * (z - ρ) ^ (-(k : ℤ) - 1)) (Metric.sphere ρ r) := by
    intro k _
    exact continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).zpow₀ _
      fun z hz ↦ Or.inl (sub_ne_zero.mpr (hsne z hz)))
  have hCi : ∀ k ∈ Finset.range n,
      CircleIntegrable (fun z : ℂ ↦ c k * (z - ρ) ^ (-(k : ℤ) - 1)) ρ r :=
    fun k hk ↦ (hC k hk).circleIntegrable hr.1.le
  have hAi := hA.mono (Metric.closedBall_subset_ball hrR)
  have hA0 : circleIntegral H ρ r = 0 :=
    Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hr.1.le countable_empty
      hAi.continuousOn (fun z hz ↦ (hAi z (Metric.ball_subset_closedBall hz.1)).differentiableAt)
  have hCircle : circleIntegral g ρ r =
      twoPiI * ∑ k ∈ Finset.range n, (if k = 0 then c k else 0) := by
    calc
      circleIntegral g ρ r = circleIntegral (fun z ↦ H z + polarPart ρ n c z) ρ r :=
        circleIntegral.integral_congr hr.1.le fun z hz ↦
          hEq ⟨Metric.mem_ball.mpr ((Metric.mem_sphere.mp hz).trans_lt hrδ),
            mem_compl_singleton_iff.mpr (hsne z hz)⟩
      _ = circleIntegral H ρ r + circleIntegral (polarPart ρ n c) ρ r := by
        apply circleIntegral.integral_add
        · exact (hAi.continuousOn.mono Metric.sphere_subset_closedBall).circleIntegrable hr.1.le
        · exact (continuousOn_finsetSum _ hC).circleIntegrable hr.1.le
      _ = twoPiI * ∑ k ∈ Finset.range n, (if k = 0 then c k else 0) := by
        rw [hA0, zero_add, circleIntegral.integral_fun_sum hCi, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        rw [circleIntegral.integral_const_mul]
        by_cases hk : k = 0
        · subst k
          simp only [Nat.cast_zero, neg_zero, zero_sub, zpow_neg_one, ite_true]
          rw [circleIntegral.integral_sub_center_inv ρ hr.1.ne', mul_comm]
        · rw [circleIntegral.integral_sub_zpow_of_ne (by omega), ite_eq_right hk, mul_zero, mul_zero]
  rw [hCircle, mul_div_cancel_left₀]
  simp [Real.pi_ne_zero, Complex.I_ne_zero]

/-- In a rectangle enclosing the center of a polar expansion, the boundary
integral is `2πi` times its coefficient of exponent `-1`. -/
private theorem rectangleIntegral_polarPart {z w ρ : ℂ} {n : ℕ} {c : ℕ → ℂ}
    (hρ : ρ ∈ Ioo z.re w.re ×ℂ Ioo z.im w.im) :
    rectangleIntegral (polarPart ρ n c) z w =
      twoPiI * ∑ k ∈ Finset.range n, (if k = 0 then c k else 0) := by
  rw [rectangleIntegral_finsetSum (hρ.1.1.trans hρ.1.2).le (hρ.2.1.trans hρ.2.2).le,
    Finset.mul_sum]
  · apply Finset.sum_congr rfl
    intro k _
    rw [rectangleIntegral_const_mul]
    by_cases hk : k = 0
    · subst k
      simp only [Nat.cast_zero, neg_zero, zero_sub, zpow_neg_one, ite_true]
      rw [rectangleIntegral_sub_inv hρ, mul_comm]
    · rw [rectangleIntegral_sub_zpow_of_ne hρ (by omega), ite_eq_right hk, mul_zero, mul_zero]
  · intro k _
    exact continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).zpow₀ _
      fun z hz ↦ Or.inl (sub_ne_zero.mpr (ne_of_mem_of_not_mem hρ hz.2 |>.symm)))

/-- Paper: Equation (B.3.2.3), p. 740. The counterclockwise boundary integral
of a meromorphic function on a closed rectangle is `2πi` times the sum of the
residues at its poles.
Deviation: The finite index set may also contain regular interior points,
whose residues vanish. -/
theorem rectangleIntegral_eq_sum_complexResidue {g : ℂ → ℂ} {σ₁ σ₂ t₁ t₂ : ℝ}
    (hσ : σ₁ < σ₂) (ht : t₁ < t₂) (S : Finset ℂ)
    (hg : MeromorphicOn g (Icc σ₁ σ₂ ×ℂ Icc t₁ t₂))
    (hInside : ∀ ρ ∈ S, ρ ∈ Ioo σ₁ σ₂ ×ℂ Ioo t₁ t₂)
    (hOutside : ∀ ρ ∈ Icc σ₁ σ₂ ×ℂ Icc t₁ t₂, ρ ∉ S → 0 ≤ meromorphicOrderAt g ρ) :
    (∫ x in σ₁..σ₂, g (verticalPoint x t₁)) -
      (∫ x in σ₁..σ₂, g (verticalPoint x t₂)) +
      Complex.I * (∫ y in t₁..t₂, g (verticalPoint σ₂ y)) -
      Complex.I * (∫ y in t₁..t₂, g (verticalPoint σ₁ y)) =
      twoPiI * ∑ ρ ∈ S, complexResidue g ρ := by
  classical
  let z : ℂ := ⟨σ₁, t₁⟩
  let w : ℂ := ⟨σ₂, t₂⟩
  let K := Icc σ₁ σ₂ ×ℂ Icc t₁ t₂
  let U := Ioo σ₁ σ₂ ×ℂ Ioo t₁ t₂
  have hUK : U ⊆ K := fun _ h ↦ ⟨Ioo_subset_Icc_self h.1, Ioo_subset_Icc_self h.2⟩
  choose! n H c hH he using fun ρ (hρ : ρ ∈ S) ↦
    MeromorphicAt.exists_polar_expansion (hg ρ (hUK (hInside ρ hρ)))
  let P (ρ : ℂ) := polarPart ρ (n ρ) (c ρ)
  let Q (x : ℂ) := ∑ ρ ∈ S, P ρ x
  let D (x : ℂ) := g x - Q x
  let A := toMeromorphicNFOn D K
  have hPan : ∀ ρ x : ℂ, x ≠ ρ → AnalyticAt ℂ (P ρ) x := by
    intro ρ x hx
    exact (Finset.range _).analyticAt_fun_sum fun k _ ↦ analyticAt_const.mul
      (((analyticAt_id.sub analyticAt_const).zpow (sub_ne_zero.mpr hx)))
  have hQmero : MeromorphicOn Q K := by
    apply MeromorphicOn.fun_sum
    intro ρ _
    apply MeromorphicOn.fun_sum
    intro k _ x _
    exact (MeromorphicAt.const (c ρ k) x).mul
      (((analyticAt_id.sub (analyticAt_const (v := ρ))).meromorphicAt).fun_zpow _)
  have hDmero : MeromorphicOn D K := hg.fun_sub hQmero
  -- Subtracting all principal parts makes every point of the rectangle removable.
  have hDorder (x : ℂ) (hx : x ∈ K) : 0 ≤ meromorphicOrderAt D x := by
    apply (hDmero x hx).meromorphicOrderAt_nonneg_iff.mpr
    by_cases hxS : x ∈ S
    · let Q' (y : ℂ) := ∑ ρ ∈ S.erase x, P ρ y
      have hQ' : AnalyticAt ℂ Q' x := (S.erase x).analyticAt_fun_sum fun ρ hρ ↦
        hPan ρ x (Finset.mem_erase.mp hρ).1.symm
      refine ⟨fun y ↦ H x y - Q' y, (hH x hxS).sub hQ', ?_⟩
      filter_upwards [he x hxS] with y hy
      have hsplit : P x y + Q' y = Q y := Finset.add_sum_erase S (fun ρ ↦ P ρ y) hxS
      change g y - Q y = H x y - Q' y
      rw [← hsplit, hy]
      change H x y + P x y - (P x y + Q' y) = _
      abel
    · have hQan : AnalyticAt ℂ Q x := S.analyticAt_fun_sum fun ρ hρ ↦
        hPan ρ x (fun h ↦ hxS (h.symm ▸ hρ))
      obtain ⟨B, hB, hEq⟩ := ((hg x hx).meromorphicOrderAt_nonneg_iff).mp (hOutside x hx hxS)
      refine ⟨fun y ↦ B y - Q y, hB.sub hQan, ?_⟩
      filter_upwards [hEq] with y hy
      simp only [D, hy]
  have hAan : AnalyticOnNhd ℂ A K := by
    intro x hx
    exact (((hDmero x hx).meromorphicOrderAt_nonneg_iff_analyticAt_toMeromorphicNFAt).mp
      (hDorder x hx)).congr (toMeromorphicNFOn_eq_toMeromorphicNFAt_on_nhds hDmero hx).symm
  have hA0 : rectangleIntegral A z w = 0 := by
    rw [rectangleIntegral_eq]
    have hc : DifferentiableOn ℂ A (uIcc z.re w.re ×ℂ uIcc z.im w.im) := by
      simpa only [z, w, uIcc_of_le hσ.le, uIcc_of_le ht.le] using hAan.differentiableOn
    exact Complex.integral_boundary_rect_eq_zero_of_differentiableOn A z w hc
  have hPbd : ∀ ρ ∈ S, ContinuousOn (P ρ) (K \ U) := fun ρ hρ x hx ↦
    (hPan ρ x (ne_of_mem_of_not_mem (hInside ρ hρ) hx.2).symm).continuousAt.continuousWithinAt
  -- The boundary integrals ignore the finite set where normalization can change a value.
  let E := K \ {x | AnalyticAt ℂ g x}
  have hE : E.Countable :=
    ((isCompact_Icc.reProdIm isCompact_Icc).finite_sdiff_of_mem_codiscreteWithin
      hg.analyticAt_mem_codiscreteWithin).countable
  have hAE : EqOn g (fun x ↦ A x + Q x) ((K \ U) \ E) := by
    intro x hx
    have hxG : AnalyticAt ℂ g x := by
      by_contra hn
      exact hx.2 ⟨hx.1.1, hn⟩
    have hxQ : AnalyticAt ℂ Q x := S.analyticAt_fun_sum fun ρ hρ ↦
      hPan ρ x (ne_of_mem_of_not_mem (hInside ρ hρ) hx.1.2).symm
    have hxD : AnalyticAt ℂ D x := hxG.fun_sub hxQ
    have hDA : A x = D x := by
      change toMeromorphicNFOn D K x = D x
      rw [toMeromorphicNFOn_eq_toMeromorphicNFAt hDmero hx.1.1,
        toMeromorphicNFAt_eq_self.mpr hxD.meromorphicNFAt]
    change g x = A x + Q x
    rw [hDA]
    exact (sub_add_cancel (g x) (Q x)).symm
  rw [← show rectangleIntegral g z w = _ from rectangleIntegral_eq g z w]
  rw [rectangleIntegral_congr_off_countable (z := z) (w := w) hσ.le ht.le hE hAE,
    rectangleIntegral_add hσ.le ht.le (hAan.continuousOn.mono sdiff_subset)
      (continuousOn_finsetSum S hPbd),
    hA0, zero_add, rectangleIntegral_finsetSum hσ.le ht.le hPbd, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ρ hρ
  rw [rectangleIntegral_polarPart (hInside ρ hρ),
    complexResidue_eq_polar_coefficient (hH ρ hρ) (he ρ hρ)]

/-- The circle residue depends only on the germ on a punctured neighborhood. -/
private theorem complexResidue_congr {f g : ℂ → ℂ} {ρ : ℂ}
    (h : f =ᶠ[𝓝[≠] ρ] g) : complexResidue f ρ = complexResidue g ρ := by
  obtain ⟨R, hR, hEq⟩ := Metric.nhdsWithin_basis_ball.eventually_iff.mp h
  unfold complexResidue Filter.limUnder
  apply congrArg Filter.lim
  apply Filter.map_congr
  filter_upwards [Ioo_mem_nhdsGT hR] with r hr
  congr 1
  apply circleIntegral.integral_congr hr.1.le
  intro z hz
  have hdist := Metric.mem_sphere.mp hz
  refine hEq ⟨Metric.mem_ball.mpr (hdist.trans_lt hr.2), mem_compl_singleton_iff.mpr ?_⟩
  rintro rfl
  exact hr.1.ne (by simpa using hdist)

/-- A finite continuous limit along the vertical line rules out a pole there. -/
private theorem verticalTrace_meromorphicOrderAt_nonneg {f : ℂ → ℂ} {σ : ℝ}
    (hcont : Continuous (verticalTrace f σ)) (y : ℝ) :
    0 ≤ meromorphicOrderAt f (verticalPoint σ y) := by
  by_contra! hpole
  have hline : Tendsto (verticalPoint σ) (𝓝[≠] y) (𝓝[≠] verticalPoint σ y) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨(show Continuous (verticalPoint σ) by fun_prop).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin (s := {y}ᶜ)] with v hv
    exact fun heq ↦ hv (by simpa using congrArg Complex.im heq)
  have hPoleLimit := (tendsto_cobounded_of_meromorphicOrderAt_neg hpole).comp hline
  exact not_tendsto_atTop_of_tendsto_nhds (hcont.continuousAt.continuousWithinAt.tendsto.norm)
    (tendsto_norm_atTop_iff_cobounded.mpr hPoleLimit)

section AsymptoticResidue

variable {f Φ : ℂ → ℂ} {a b a' b' σ₁ σ₂ : ℝ} {T : ℤ → ℝ}
  (hT : SlowGrowthContour f a b σ₁ σ₂ T)
  (ha : a' < a) (hb : b < b') (hΦ : UniformlySchwartzOnStrip Φ a' b')

include ha hb hΦ

/-- Paper: Theorem B.3.2.1, p. 739. The residues of the full product at
distinct enclosed poles sum, in the order of the selected rectangles, to the
normalized upward right integral minus the normalized upward left integral.
Both vertical integrals converge absolutely. -/
theorem tendsto_rectangleResidueSum :
    Complex.VerticalIntegrable (fun z ↦ Φ z * f z) σ₁ ∧
    Complex.VerticalIntegrable (fun z ↦ Φ z * f z) σ₂ ∧
    Tendsto (fun k : ℕ ↦
      ∑ ρ ∈ (finite_rectanglePoles (t₁ := T (-(k : ℤ))) (t₂ := T (k : ℤ))
        hT.meromorphic hT.left_mem hT.right_mem).toFinset, complexResidue (fun z ↦ Φ z * f z) ρ)
      atTop (𝓝 ((verticalLineIntegral (fun z ↦ Φ z * f z) σ₂ -
        verticalLineIntegral (fun z ↦ Φ z * f z) σ₁) / twoPiI)) := by
  let g (z : ℂ) := Φ z * f z
  let lower (k : ℕ) := T (-(k : ℤ))
  let upper (k : ℕ) := T (k : ℤ)
  let horizontal (j : ℤ) := ∫ x in σ₁..σ₂, g (verticalPoint x (T j))
  let vertical (σ : ℝ) (k : ℕ) :=
    Complex.I * (∫ y in lower k..upper k, g (verticalPoint σ y))
  have hk : ∀ᶠ k : ℕ in atTop, 0 < k := eventually_gt_atTop 0
  have hIndex : Tendsto (fun k : ℕ ↦ (k : ℤ)) atTop atAbsInfty := by
    apply tendsto_comap_iff.mpr
    simpa [Function.comp_def, abs_of_nonneg (Int.natCast_nonneg _)] using
      (tendsto_natCast_atTop_atTop (R := ℤ))
  have hNegIndex : Tendsto (fun k : ℕ ↦ -(k : ℤ)) atTop atAbsInfty := by
    apply tendsto_comap_iff.mpr
    simpa only [Function.comp_def, abs_neg] using (tendsto_comap_iff.mp hIndex)
  have hσ₁ := hT.left_mem
  have hσ := hT.ordered
  have hσ₂ := hT.right_mem
  have hSides := hT.sides
  have hUpper : Tendsto upper atTop atTop := hT.heights.atTop.comp tendsto_natCast_atTop_atTop
  have hLower : Tendsto lower atTop atBot :=
    hT.heights.atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
  have hVerticalInt (σ : ℝ) (hσab : σ ∈ Ioo a b) (hσside : σ ∈ ({σ₁, σ₂} : Set ℝ)) :
      Complex.VerticalIntegrable g σ := by
    obtain ⟨hcont, hgrowth⟩ := hSides σ hσside
    exact verticalIntegrable_mul_of_polynomialGrowth hΦ
      ⟨ha.trans hσab.1, hσab.2.trans hb⟩ hcont hgrowth
  have hLeftInt := hVerticalInt σ₁ ⟨hσ₁, hσ.trans hσ₂⟩ (by simp)
  have hRightInt := hVerticalInt σ₂ ⟨hσ₁.trans hσ, hσ₂⟩ (by simp)
  have hVertical (σ : ℝ) (hi : Complex.VerticalIntegrable g σ) :
      Tendsto (vertical σ) atTop (𝓝 (verticalLineIntegral g σ)) :=
    (intervalIntegral_tendsto_integral hi hLower hUpper).const_mul Complex.I
  refine ⟨hLeftInt, hRightInt, ?_⟩
  have hHorizontal : Tendsto horizontal atAbsInfty (𝓝 0) := by
    let ε := min (a - a') (b' - b) / 2
    have hε : 0 < ε := half_pos (lt_min (sub_pos.mpr ha) (sub_pos.mpr hb))
    have hLeft : a' < a - ε := by dsimp [ε]; linarith [min_le_left (a - a') (b' - b)]
    have hRight : b + ε < b' := by dsimp [ε]; linarith [min_le_right (a - a') (b' - b)]
    have hΦsmall : UniformlySchwartzOnStrip Φ (a - ε) (b + ε) := by
      refine ⟨by linarith [hσ₁.trans (hσ.trans hσ₂)], hΦ.2.1.mono ?_, ?_⟩
      · exact preimage_mono (Ioo_subset_Ioo hLeft.le hRight.le)
      · intro δ hδ hδ' N hN
        obtain ⟨C, hC, hbound⟩ := hΦ.2.2 δ hδ
          (by linarith : a' + δ < b' - δ) N hN
        exact ⟨C, hC, hbound.mono fun y hy x hx ↦
          hy x ⟨by linarith [hx.1], by linarith [hx.2]⟩⟩
    obtain ⟨hIntegrable, hLimit⟩ :=
      tendsto_horizontalIntegral_of_slowGrowthNearPoles hT ε hε hΦsmall
    apply squeeze_zero_norm' _ hLimit
    filter_upwards with j
    exact (intervalIntegral.norm_integral_le_integral_norm hσ.le).trans
      (intervalIntegral.integral_mono_interval hσ₁.le hσ.le hσ₂.le
        (Eventually.of_forall (fun _ ↦ norm_nonneg _)) (hIntegrable j))
  have hIdentity : ∀ᶠ k : ℕ in atTop,
      (horizontal (-(k : ℤ)) - horizontal (k : ℤ) + vertical σ₂ k - vertical σ₁ k) /
          twoPiI =
        ∑ ρ ∈ (finite_rectanglePoles (t₁ := lower k) (t₂ := upper k)
          hT.meromorphic hσ₁ hσ₂).toFinset, complexResidue g ρ := by
    filter_upwards [hk] with k hpos
    let hFinite := finite_rectanglePoles (t₁ := lower k) (t₂ := upper k) hT.meromorphic hσ₁ hσ₂
    let S := hFinite.toFinset
    have hgΦ (z : ℂ) (hz : z.re ∈ Icc σ₁ σ₂) : AnalyticAt ℂ Φ z :=
      hΦ.2.1.analyticAt ((isOpen_Ioo.preimage Complex.continuous_re).mem_nhds
        ⟨ha.trans (hσ₁.trans_le hz.1), (hz.2.trans_lt hσ₂).trans hb⟩)
    have hf (z : ℂ) (hz : z.re ∈ Icc σ₁ σ₂) : MeromorphicAt f z :=
      hT.meromorphic z ⟨hσ₁.trans_le hz.1, hz.2.trans_lt hσ₂⟩
    have hHorizontalOrder (j : ℤ) (z : ℂ) (hz : z.re ∈ Icc σ₁ σ₂) (hy : z.im = T j) :
        0 ≤ meromorphicOrderAt f z := by
      obtain ⟨δ, hδ, hd⟩ := hT.horizontalHolomorphic j
      apply AnalyticAt.meromorphicOrderAt_nonneg
      apply hd.analyticAt
      apply ((isOpen_Ioo.preimage Complex.continuous_re).inter
        (isOpen_Ioo.preimage Complex.continuous_im)).mem_nhds
      exact ⟨⟨hσ₁.trans_le hz.1, hz.2.trans_lt hσ₂⟩, by
        change T j - δ < z.im ∧ z.im < T j + δ
        rw [hy]
        exact ⟨sub_lt_self _ hδ, lt_add_of_pos_right _ hδ⟩⟩
    have ht : lower k < upper k := by
      apply hT.heights.strictMono
      have hk' : (0 : ℤ) < (k : ℤ) := by exact_mod_cast hpos
      exact (neg_neg_of_pos hk').trans hk'
    have hrect := rectangleIntegral_eq_sum_complexResidue (g := g) hσ ht S
      (fun z hz ↦ (hgΦ z hz.1).meromorphicAt.mul (hf z hz.1))
      (fun ρ hρ ↦ ⟨(hFinite.mem_toFinset.mp hρ).1, (hFinite.mem_toFinset.mp hρ).2.1⟩) ?_
    · have htwoPiI : twoPiI ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
      change _ / twoPiI = ∑ ρ ∈ S, complexResidue g ρ
      exact (div_eq_iff htwoPiI).mpr (by simpa only [mul_comm _ twoPiI] using hrect)
    · intro z hz hzS
      rw [show meromorphicOrderAt g z = meromorphicOrderAt Φ z + meromorphicOrderAt f z
        from meromorphicOrderAt_mul (hgΦ z hz.1).meromorphicAt (hf z hz.1)]
      apply add_nonneg (hgΦ z hz.1).meromorphicOrderAt_nonneg
      rcases hz with ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩⟩
      rcases h₁.eq_or_lt with h₁ | h₁
      · have hz' : z = verticalPoint σ₁ z.im := by rw [h₁]; exact (Complex.re_add_im z).symm
        rw [hz']
        exact verticalTrace_meromorphicOrderAt_nonneg (hSides σ₁ (by simp)).1 z.im
      rcases h₂.eq_or_lt with h₂ | h₂
      · have hz' : z = verticalPoint σ₂ z.im := by rw [← h₂]; exact (Complex.re_add_im z).symm
        rw [hz']
        exact verticalTrace_meromorphicOrderAt_nonneg (hSides σ₂ (by simp)).1 z.im
      rcases h₃.eq_or_lt with h₃ | h₃
      · exact hHorizontalOrder (-(k : ℤ)) z ⟨h₁.le, h₂.le⟩ h₃.symm
      rcases h₄.eq_or_lt with h₄ | h₄
      · exact hHorizontalOrder (k : ℤ) z ⟨h₁.le, h₂.le⟩ h₄
      exact le_of_not_gt fun hzOrder ↦ hzS (hFinite.mem_toFinset.mpr
        ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩, hzOrder⟩)
  have hLim := (((hHorizontal.comp hNegIndex).sub (hHorizontal.comp hIndex)).add
    (hVertical σ₂ hRightInt)).sub
    (hVertical σ₁ hLeftInt)
  simpa only [zero_sub, neg_zero, zero_add] using (hLim.div_const twoPiI).congr' hIdentity

/-- Paper: Theorem B.3.2.1, p. 739. If the poles between the two lines are
simple, each summand is the value of the multiplier times the residue of the
meromorphic factor. -/
theorem tendsto_rectangleResidueSum_of_simplePoles
    (hSimple : ∀ ρ : ℂ, ρ.re ∈ Ioo σ₁ σ₂ →
      meromorphicOrderAt f ρ < 0 → meromorphicOrderAt f ρ = -1) :
    Tendsto
      (fun k : ℕ ↦
        ∑ ρ ∈ (finite_rectanglePoles (t₁ := T (-(k : ℤ))) (t₂ := T (k : ℤ))
          hT.meromorphic hT.left_mem hT.right_mem).toFinset, Φ ρ * complexResidue f ρ)
      atTop
      (𝓝 ((verticalLineIntegral (fun z ↦ Φ z * f z) σ₂ -
        verticalLineIntegral (fun z ↦ Φ z * f z) σ₁) / twoPiI)) := by
  refine (tendsto_rectangleResidueSum hT ha hb hΦ).2.2.congr ?_
  intro k
  apply Finset.sum_congr rfl
  intro ρ hρ
  let hFinite := finite_rectanglePoles (t₁ := T (-(k : ℤ))) (t₂ := T (k : ℤ))
    hT.meromorphic hT.left_mem hT.right_mem
  have hPole := hFinite.mem_toFinset.mp hρ
  have hLeft := hT.left_mem.trans hPole.1.1
  have hRight := hPole.1.2.trans hT.right_mem
  have hf : MeromorphicAt f ρ := hT.meromorphic ρ ⟨hLeft, hRight⟩
  have hΦρ : AnalyticAt ℂ Φ ρ :=
    hΦ.2.1.analyticAt ((isOpen_Ioo.preimage Complex.continuous_re).mem_nhds
      ⟨ha.trans hLeft, hRight.trans hb⟩)
  obtain ⟨g, hg, -, he⟩ := (meromorphicOrderAt_eq_int_iff (n := -1) hf).mp
    (hSimple ρ hPole.1 hPole.2.2)
  have hDiv : f =ᶠ[𝓝[≠] ρ] (fun z ↦ g z / (z - ρ)) := by
    filter_upwards [he] with z hz
    simpa only [zpow_neg_one, smul_eq_mul, div_eq_inv_mul] using hz
  have hMul : (fun z ↦ Φ z * f z) =ᶠ[𝓝[≠] ρ] (fun z ↦ (Φ z * g z) / (z - ρ)) := by
    filter_upwards [hDiv] with z hz
    rw [hz, mul_div_assoc]
  rw [complexResidue_congr hMul,
    complexResidue_div_sub (g := fun z ↦ Φ z * g z) (hΦρ.mul hg),
    complexResidue_congr hDiv, complexResidue_div_sub hg]

end AsymptoticResidue

section RelativeResidue

open UniformSpace
open scoped TensorProduct NNReal
attribute [local instance] uniformContinuousConstSMul_of_continuousConstSMul

local notation "stripOpen" => isOpen_Ioo.preimage Complex.continuous_re

/-- Paper: Definition B.3.3.1, p. 740. A stage-valued meromorphic family has
one pole set and one contour for all its seminorm estimates.
Deviation: As in §B.2.3, the estimates use every continuous seminorm. The
word-length seminorms generate the stage topology and give the same bounds. -/
structure RelativeSlowGrowthContour {Γ : Type*} [CommGroup Γ] [TopologicalSpace Γ]
    (Λ : Subgroup Γ) (F : ℂ → SchwartzBruhat Λ) (D : Set ℂ)
    (a b u v : ℝ) (T : ℤ → ℝ) : Prop where
  fg : Λ.FG
  meromorphic : IsVectorMeromorphicOn F (openStrip a b) D
  poles : ∀ ρ ∈ D, IsVectorPoleAt F ρ
  heights : SlowGrowthHeights T
  horizontal : ∀ k : ℤ, ∃ δ > (0 : ℝ),
    Disjoint D (openStrip a b ∩ Complex.im ⁻¹' Ioo (T k - δ) (T k + δ))
  horizontalBound : ∀ p : Seminorm ℂ (SchwartzBruhat Λ), Continuous p →
    ∃ A β : ℝ, 0 < A ∧ 0 ≤ β ∧ ∀ (k : ℤ), ∀ σ ∈ Ioo a b,
      p (F (verticalPoint σ (T k))) ≤ A * (1 + |T k|) ^ β
  left_mem : a < u
  ordered : u < v
  right_mem : v < b
  vertical : ∀ c ∈ ({u, v} : Set ℝ), ∀ y : ℝ, verticalPoint c y ∉ D
  verticalBound : ∀ c ∈ ({u, v} : Set ℝ), ∀ p : Seminorm ℂ (SchwartzBruhat Λ), Continuous p →
    ∃ B d : ℝ, 0 < B ∧ 0 ≤ d ∧ ∀ y : ℝ, p (F (verticalPoint c y)) ≤ B * (1 + |y|) ^ d

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] (m : G →ₜ* ℝ≥0ˣ)

local notation "Γ" => PontryaginDual m.toMonoidHom.ker
local notation "stageValue" => (fun (L : Subgroup Γ) (g : SchwartzBruhat L) ↦
  Function.extend ((↑) : L → Γ) (fun ω : L ↦ g ω) (fun _ ↦ (0 : ℂ)))

/-- Quasi-completeness for the additive uniformity used by the meromorphic class space. -/
local instance instQuasiCompleteComplexSec3 :
    @QuasiCompleteSpace ℂ ℂ _ (IsTopologicalAddGroup.rightUniformSpace ℂ) _ _ := by
  convert (inferInstance : @QuasiCompleteSpace ℂ ℂ _ PseudoMetricSpace.toUniformSpace _ _)
  exact IsUniformAddGroup.rightUniformSpace_eq

local notation "𝓜" => (fun a b : ℝ ↦
  (vectorMeromorphicSpace ℂ (stripOpen : IsOpen (openStrip a b)) : Type))
local notation "merTensor" => (fun a b : ℝ ↦ InductiveTensor (𝓜 a b) (SchwartzBruhat Γ))

private theorem isConnected_openStrip {a b : ℝ} (hab : a < b) :
    IsConnected (openStrip a b) := by
  apply ((convex_Ioo a b).linear_preimage Complex.reCLM.toLinearMap).isConnected
  obtain ⟨x, hx⟩ := exists_between hab
  exact ⟨(x : ℂ), by simpa using hx⟩

private def schwartzBruhatCharacterEval {A : Type*} [CommGroup A] [TopologicalSpace A]
    (χ : A) : SchwartzBruhat A →L[ℂ] ℂ :=
  let ev : SchwartzBruhat A →ₗ[ℂ] ℂ :=
    ((LinearMap.proj χ).comp (schwartzBruhatSubmodule A).subtype).comp
      (SchwartzBruhat.toSubmodule A).toLinearMap
  ⟨ev, SchwartzBruhat.continuous_of_continuous_comp_ofStage ev
    (fun a e ↦ continuous_schwartzBruhatStage_eval a e χ)⟩

/-- Paper: Definition B.3.3.1, p. 740. Slicing a completed meromorphic tensor
at a character is the unique continuous extension of the pure-tensor rule. -/
theorem existsUnique_meromorphicCharacterSlice (a b : ℝ) (_hab : a < b)
    (_hm : IsModulation m) (_hsurj : Function.Surjective m) (χ : Γ) :
    ∃! L : Completion (merTensor a b) →L[ℂ] Completion (𝓜 a b),
      ∀ (h : 𝓜 a b) (g : SchwartzBruhat Γ),
        L (Completion.coe' (α := merTensor a b) (h ⊗ₜ[ℂ] g)) =
          Completion.coe' (α := 𝓜 a b) (g χ • h) := by
  let M := 𝓜 a b
  let X := merTensor a b
  let : T2Space M := vectorMeromorphicSpace_t2Space stripOpen (isConnected_openStrip _hab)
  let : T2Space (SchwartzBruhat Γ) := schwartzBruhat_t2_of_stages
  let ev := schwartzBruhatCharacterEval χ
  let L : X →ₗ[ℂ] M :=
    TensorProduct.lift (((LinearMap.lsmul ℂ M).comp ev.toLinearMap).flip)
  have hL : Continuous L := by
    refine (continuous_inductiveTensor_iff L).mpr ⟨fun h ↦ ?_, fun g ↦ ?_⟩
    · change Continuous (fun g : SchwartzBruhat Γ ↦ ev g • h)
      exact ev.continuous.smul continuous_const
    · change Continuous (fun h : M ↦ ev g • h)
      exact continuous_const_smul _
  let j := (⟨L, hL⟩ : X →L[ℂ] M).completion
  have hj (h : M) (g : SchwartzBruhat Γ) :
      j (Completion.coe' (α := X) (h ⊗ₜ[ℂ] g)) = Completion.coe' (α := M) (g χ • h) :=
    (⟨L, hL⟩ : X →L[ℂ] M).completion_apply_coe _
  refine ⟨j, hj, fun k hk ↦ ?_⟩
  let J : X →L[ℂ] Completion X := Completion.toComplL
  have hall : (k.comp J).toLinearMap = (j.comp J).toLinearMap :=
    TensorProduct.ext' fun h g ↦ (hk h g).trans (hj h g).symm
  exact ContinuousLinearMap.ext
    (Completion.ext' k.continuous j.continuous (LinearMap.congr_fun hall))

/-- Paper: Definition B.3.3.1, p. 740. A common realization agrees, as a
meromorphic class in the scalar completion, with every character slice of the
tensor. Stage coordinates extend by zero outside the subgroup. -/
def IsMeromorphicCharacterRealization {a b : ℝ} (hab : a < b)
    (hm : IsModulation m) (hsurj : Function.Surjective m)
    (X : Completion (merTensor a b)) {Λ : Subgroup Γ} (F : ℂ → SchwartzBruhat Λ) : Prop :=
  Λ.FG ∧ (∃ D, IsVectorMeromorphicOn F (openStrip a b) D) ∧ ∀ χ : Γ,
    ∃ g : 𝓜 a b, g.val = Germ.ofFun (fun z ↦ stageValue Λ (F z) χ) ∧
      Completion.coe' g = (existsUnique_meromorphicCharacterSlice m a b hab hm hsurj χ).exists.choose X

private def stageCharacterEval {A : Type*} [CommGroup A] [TopologicalSpace A]
    (Λ : Subgroup A) (χ : A) : SchwartzBruhat Λ →L[ℂ] ℂ :=
  open Classical in
  if h : χ ∈ Λ then schwartzBruhatCharacterEval (⟨χ, h⟩ : Λ) else 0

private theorem stageCharacterEval_apply {A : Type*} [CommGroup A] [TopologicalSpace A]
    (Λ : Subgroup A) (χ : A) (u : SchwartzBruhat Λ) :
    stageCharacterEval Λ χ u = Function.extend ((↑) : Λ → A) (fun ω : Λ ↦ u ω) (fun _ ↦ 0) χ := by
  by_cases h : χ ∈ Λ
  · rw [stageCharacterEval, dite_eq_left h]
    exact (Subtype.val_injective.extend_apply (fun ω : Λ ↦ u ω) _ ⟨χ, h⟩).symm
  · rw [stageCharacterEval, dite_eq_right h, zero_apply]
    have hn : ¬ ∃ ω : Λ, (ω : A) = χ := fun ⟨ω, hω⟩ ↦ h (hω ▸ ω.property)
    exact (Function.extend_apply' (fun ω : Λ ↦ u ω) (fun _ ↦ (0 : ℂ)) χ hn).symm

/-- Restrict a structural stage of a discrete character group to its finitely
generated supporting subgroup, using the same elementary quotient coordinates. -/
private theorem exists_structuralStage_characterRestriction
    {A : Type*} [CommGroup A] [TopologicalSpace A] [DiscreteTopology A]
    (a : BruhatStructuralPair A) (e : ElementaryLCAPresentation a.quotient) :
    a.val.1.FG ∧ ∃ L : SchwartzBruhatStage e →L[ℂ] SchwartzBruhat a.val.1,
      ∀ f χ, Function.extend ((↑) : a.val.1 → A) (fun ω : a.val.1 ↦ L f ω)
        (fun _ ↦ 0) χ = schwartzBruhatStageCLM a e f χ := by
  let H := a.val.1
  let N := (OrderDual.ofDual a.val.2).comap H.subtype
  let : DiscreteTopology H :=
    DiscreteTopology.of_continuous_injective continuous_subtype_val Subtype.val_injective
  obtain ⟨S, hS, hcompact, hgen⟩ := a.property.2.1
  have hfg : Group.FG H := Group.fg_iff.mpr ⟨S, hgen, isCompact_iff_finite.mp hcompact⟩
  refine ⟨(Group.fg_iff_subgroup_fg H).mp hfg, ?_⟩
  have hN : IsCompact (N : Set H) := by
    apply isCompact_iff_finite.mpr
    exact (isCompact_iff_finite.mp (compact_bruhat_kernel a)).preimage Subtype.val_injective.injOn
  have hgood : IsBruhatGoodSubgroup N := by
    let : CompactSpace (lcaAnnihilator N) :=
      isCompact_iff_compactSpace.mp (isCompact_lcaAnnihilator N (isOpen_discrete _))
    exact ⟨isClosed_discrete _, isOpen_lcaAnnihilator N hN, isCompactlyGeneratedGroup_of_compact⟩
  let top : H ≃* (⊤ : Subgroup H) := Subgroup.topEquiv.symm
  have htop : IsCompactlyGeneratedGroup (⊤ : Subgroup H) := by
    refine ⟨top.toMonoidHom '' S, (isOpen_discrete _).mem_nhds ?_,
      hcompact.image continuous_of_discreteTopology, ?_⟩
    · exact ⟨1, mem_of_mem_nhds hS, map_one top⟩
    · rw [← MonoidHom.map_closure, hgen]
      exact Subgroup.map_top_of_surjective _ top.surjective
  let b : BruhatStructuralPair H :=
    ⟨(⊤, OrderDual.toDual N), isOpen_univ, htop, hgood, le_top⟩
  have hmap : (N.comap (⊤ : Subgroup H).subtype).map Subgroup.topEquiv.toMonoidHom = N :=
    Subgroup.map_comap_eq_self_of_surjective Subgroup.topEquiv.surjective N
  let q₀ : b.quotient ≃* a.quotient := QuotientGroup.congr _ _ Subgroup.topEquiv hmap
  let : DiscreteTopology b.quotient := QuotientGroup.discreteTopology (isOpen_discrete _)
  let : DiscreteTopology a.quotient := QuotientGroup.discreteTopology (isOpen_discrete _)
  let q : b.quotient ≃ₜ* a.quotient :=
    ⟨q₀, continuous_of_discreteTopology, continuous_of_discreteTopology⟩
  let e' : ElementaryLCAPresentation b.quotient := {e with equiv := q.trans e.equiv}
  refine ⟨schwartzBruhatStageCLM b e', fun f χ ↦ ?_⟩
  by_cases hχ : χ ∈ a.val.1
  · let ω : H := ⟨χ, hχ⟩
    rw [show χ = (ω : A) from rfl, Subtype.val_injective.extend_apply]
    change schwartzBruhatStageRealization b e' f ω = schwartzBruhatStageRealization a e f χ
    have hω : ω ∈ b.val.1 := Subgroup.mem_top _
    have hq : q (QuotientGroup.mk ⟨ω, hω⟩) = QuotientGroup.mk ω := rfl
    calc
      _ = f (e'.equiv (QuotientGroup.mk ⟨ω, hω⟩)).toAdd :=
        (schwartzBruhatStageRealization_apply b e' f ω).trans (dite_eq_left hω)
      _ = f (e.equiv (QuotientGroup.mk ω)).toAdd :=
        congrArg (fun w : a.quotient ↦ f (e.equiv w).toAdd) hq
      _ = _ := ((schwartzBruhatStageRealization_apply a e f χ).trans (dite_eq_left hχ)).symm
  · have hn : ¬ ∃ ω : H, (ω : A) = χ := fun ⟨ω, hω⟩ ↦ hχ (hω ▸ ω.property)
    exact (Function.extend_apply' (fun ω : H ↦ schwartzBruhatStageCLM b e' f ω)
      (fun _ ↦ (0 : ℂ)) χ hn).trans
      ((schwartzBruhatStageRealization_apply a e f χ).trans (dite_eq_right hχ)).symm

private theorem exists_common_characterStage
    {A : Type*} [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A]
    [T2Space A] [LocallyCompactSpace A] [DiscreteTopology A] [SecondCountableTopology A]
    {ι : Type*} (s : Finset ι) (g : ι → SchwartzBruhat A) :
    ∃ (Λ : Subgroup A) (_ : Λ.FG) (w : ι → SchwartzBruhat Λ),
      ∀ i ∈ s, ∀ χ, Function.extend ((↑) : Λ → A) (fun ω : Λ ↦ w i ω) (fun _ ↦ 0) χ = g i χ := by
  classical
  obtain ⟨a, e, C, _, hC⟩ :=
    schwartzBruhat_bounded_image_stage ((s.finite_toSet.image g).isVonNBounded (𝕜 := ℂ))
  obtain ⟨hfg, L, hL⟩ := exists_structuralStage_characterRestriction a e
  have hlift (i : ι) (hi : i ∈ s) : ∃ f : SchwartzBruhatStage e, schwartzBruhatStageCLM a e f = g i := by
    have hmem : g i ∈ (show SchwartzBruhatStage e →ₗ[ℂ] SchwartzBruhat A from
        schwartzBruhatStageInclusion a e) '' C := hC.symm ▸ mem_image_of_mem g hi
    obtain ⟨f, _, hf⟩ := hmem
    exact ⟨f, hf⟩
  let w (i : ι) : SchwartzBruhat a.val.1 :=
    if hi : i ∈ s then L (hlift i hi).choose else 0
  refine ⟨a.val.1, hfg, w, fun i hi χ ↦ ?_⟩
  have hw : w i = L (hlift i hi).choose := dite_eq_left hi
  exact (congrArg (fun u : SchwartzBruhat a.val.1 ↦
    Function.extend ((↑) : a.val.1 → A) (fun ω : a.val.1 ↦ u ω) (fun _ ↦ 0) χ) hw).trans
    ((hL _ χ).trans (congrArg (fun u : SchwartzBruhat A ↦ u χ) (hlift i hi).choose_spec))

private theorem vectorMeromorphicCoeff_postcomp_scalar
    {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℂ E] [T2Space E]
    [PolynormableSpace ℂ E] [@QuasiCompleteSpace ℂ E _ (IsTopologicalAddGroup.rightUniformSpace E) _ _]
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (L : ℂ →L[ℂ] E)
    (u : vectorMeromorphicSpace ℂ hΩ) (z : Ω) (k : ℤ) :
    vectorMeromorphicCoeff (vectorMeromorphicPostcomp hΩ L u) z k =
      L (vectorMeromorphicCoeff u z k) := by
  rcases u with ⟨_, f, D, hf, rfl⟩
  obtain ⟨hL, he⟩ := hf.laurentCoeff_comp_continuousLinearMap hΩ z.property L k
  change vectorMeromorphicCoeff (hL.toClass hΩ) z k =
    L (vectorMeromorphicCoeff (hf.toClass hΩ) z k)
  rw [hL.coeff_toClass, hf.coeff_toClass]
  exact he

private theorem vectorMeromorphicOrder_bound_iff
    {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℂ E] [T2Space E]
    [PolynormableSpace ℂ E] [@QuasiCompleteSpace ℂ E _ (IsTopologicalAddGroup.rightUniformSpace E) _ _]
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (u : vectorMeromorphicSpace E hΩ) (z : Ω) (n : ℕ) :
    (-(n : ℤ) : WithTop ℤ) ≤ vectorMeromorphicOrder u z ↔
      ∀ k < -(n : ℤ), vectorMeromorphicCoeff u z k = 0 := by
  have h := mem_vectorPoleBoundSubmodule_iff hΩ ({z} : Set Ω) (fun _ ↦ n) u
  simp only [mem_singleton_iff, forall_eq, WithTop.LinearOrderedAddCommGroup.coe_neg] at h
  rw [← h]
  simp only [vectorPoleBoundSubmodule, Submodule.mem_iInf, LinearMap.mem_ker]
  constructor
  · intro hu k hk
    exact hu ⟨z, rfl⟩ ⟨k, hk⟩
  · rintro hu ⟨w, rfl⟩ ⟨k, hk⟩
    exact hu k hk

private theorem vectorMeromorphicCharacterEval_smulRight
    {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℂ E] [T2Space E]
    [PolynormableSpace ℂ E] [@QuasiCompleteSpace ℂ E _ (IsTopologicalAddGroup.rightUniformSpace E) _ _]
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (L : E →L[ℂ] ℂ) (w : E) (u : vectorMeromorphicSpace ℂ hΩ) :
    vectorMeromorphicPostcomp hΩ L
      (vectorMeromorphicPostcomp hΩ ((ContinuousLinearMap.id ℂ ℂ).smulRight w) u) = L w • u := by
  rcases u with ⟨_, f, D, hf, rfl⟩
  apply Subtype.ext
  change Germ.ofFun (fun z ↦ L (f z • w)) = Germ.ofFun (fun z ↦ L w • f z)
  congr 1
  funext z
  rw [map_smul, smul_eq_mul, smul_eq_mul, mul_comm]

private theorem meromorphicCharacterSlice_apply_sum {a b : ℝ} (hab : a < b)
    (hm : IsModulation m) (hsurj : Function.Surjective m) (χ : Γ)
    {ι : Type*} (s : Finset ι) (h : ι → 𝓜 a b) (g : ι → SchwartzBruhat Γ) :
    (existsUnique_meromorphicCharacterSlice m a b hab hm hsurj χ).exists.choose
      (Completion.coe' (α := merTensor a b) (∑ i ∈ s, h i ⊗ₜ[ℂ] g i)) =
        Completion.coe' (α := 𝓜 a b) (∑ i ∈ s, g i χ • h i) := by
  let J := (existsUnique_meromorphicCharacterSlice m a b hab hm hsurj χ).exists.choose
  have hJ := (existsUnique_meromorphicCharacterSlice m a b hab hm hsurj χ).exists.choose_spec
  let C : 𝓜 a b →L[ℂ] Completion (𝓜 a b) := Completion.toComplL
  let I : merTensor a b →L[ℂ] Completion (merTensor a b) := Completion.toComplL
  let t (i : ι) : merTensor a b := h i ⊗ₜ[ℂ] g i
  let w (i : ι) : 𝓜 a b := g i χ • h i
  have hEq : ∀ i ∈ s, (J.comp I) (t i) = C (w i) := fun i _ ↦ hJ (h i) (g i)
  exact (map_sum (J.comp I) t s).trans
    ((Finset.sum_congr rfl hEq).trans (map_sum C w s).symm)

private theorem vectorMeromorphicCharacterEval_sum
    {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℂ E] [T2Space E]
    [PolynormableSpace ℂ E] [@QuasiCompleteSpace ℂ E _ (IsTopologicalAddGroup.rightUniformSpace E) _ _]
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (L : E →L[ℂ] ℂ) {ι : Type*} (s : Finset ι)
    (w : ι → E) (h : ι → vectorMeromorphicSpace ℂ hΩ) (c : ι → ℂ)
    (hc : ∀ i ∈ s, L (w i) = c i) :
    vectorMeromorphicPostcomp hΩ L (∑ i ∈ s,
      vectorMeromorphicPostcomp hΩ ((ContinuousLinearMap.id ℂ ℂ).smulRight (w i)) (h i)) =
      ∑ i ∈ s, c i • h i := by
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [vectorMeromorphicCharacterEval_smulRight, hc i hi]

private theorem secondCountableTopology_characterGroup (hm : IsModulation m) :
    SecondCountableTopology Γ := by
  let : CompactSpace m.toMonoidHom.ker := isCompact_iff_compactSpace.mp hm.isCompact_ker
  let : SecondCountableTopology m.toMonoidHom.ker := TopologicalSpace.Subtype.secondCountableTopology _
  let : SecondCountableTopology Circle :=
    inferInstanceAs (SecondCountableTopology (Metric.sphere (0 : ℂ) 1))
  exact (ContinuousMonoidHom.isEmbedding_toContinuousMap m.toMonoidHom.ker Circle).secondCountableTopology

private theorem schwartzBruhat_quasiComplete_rightUniformSpace
    {A : Type*} [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A]
    [T2Space A] [LocallyCompactSpace A] [SecondCountableTopology A] :
    @QuasiCompleteSpace ℂ (SchwartzBruhat A) _ (IsTopologicalAddGroup.rightUniformSpace _) _ _ := by
  rw [IsUniformAddGroup.rightUniformSpace_eq (G := SchwartzBruhat A)]
  exact schwartzBruhat_quasiComplete

/-- Paper: Definition B.3.3.1, p. 740. A finite sum of meromorphic tensors has a
common realization whose poles lie in the union of the scalar factors' pole sets.
At each point, any upper bound on their pole orders also bounds the pole order of the sum. -/
theorem exists_meromorphicCharacterRealization_finset {a b : ℝ} (hab : a < b)
    (hm : IsModulation m) (hsurj : Function.Surjective m) {ι : Type*} (s : Finset ι)
    (h : ι → 𝓜 a b) (g : ι → SchwartzBruhat Γ) :
    let X := Completion.coe' (α := merTensor a b) (∑ i ∈ s, h i ⊗ₜ[ℂ] g i)
    ∃ (Λ : Subgroup Γ) (F : ℂ → SchwartzBruhat Λ) (D : Set ℂ),
      IsMeromorphicCharacterRealization m hab hm hsurj X F ∧
      IsVectorMeromorphicOn F (openStrip a b) D ∧ (∀ ρ ∈ D, IsVectorPoleAt F ρ) ∧
      (D ⊆ ⋃ i ∈ s, vectorMeromorphicPoles (h i)) ∧
      ∀ (ρ : openStrip a b) (n : ℕ),
        (∀ i ∈ s, (-(n : ℤ) : WithTop ℤ) ≤ vectorMeromorphicOrder (h i) ρ) →
        ∀ k : ℤ, HasVectorMeromorphicOrderAt F ρ k → -(n : ℤ) ≤ k := by
  classical
  intro X
  let : CompactSpace m.toMonoidHom.ker := isCompact_iff_compactSpace.mp hm.isCompact_ker
  let : SecondCountableTopology Γ := secondCountableTopology_characterGroup m hm
  obtain ⟨Λ, hΛ, w, hw⟩ := exists_common_characterStage s g
  let : T2Space (SchwartzBruhat Λ) := schwartzBruhat_t2_of_stages
  let := schwartzBruhat_quasiComplete_rightUniformSpace (A := Λ)
  let Ω := openStrip a b
  let hΩ : IsOpen Ω := stripOpen
  let lift (i : ι) := vectorMeromorphicPostcomp hΩ ((ContinuousLinearMap.id ℂ ℂ).smulRight (w i))
  let U : vectorMeromorphicSpace (SchwartzBruhat Λ) hΩ := ∑ i ∈ s, lift i (h i)
  obtain ⟨hF, hFU⟩ := vectorMeromorphicValue_represents U
  let F := vectorMeromorphicValue U
  let D := vectorMeromorphicPoles U
  have hbound (ρ : Ω) (n : ℕ)
      (hn : ∀ i ∈ s, (-(n : ℤ) : WithTop ℤ) ≤ vectorMeromorphicOrder (h i) ρ) :
      (-(n : ℤ) : WithTop ℤ) ≤ vectorMeromorphicOrder U ρ := by
    apply (vectorMeromorphicOrder_bound_iff hΩ U ρ n).2
    intro j hj
    change vectorMeromorphicCoeffLinearMap hΩ ρ j (∑ i ∈ s, lift i (h i)) = 0
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro i hi
    change vectorMeromorphicCoeff (vectorMeromorphicPostcomp hΩ _ (h i)) ρ j = 0
    rw [vectorMeromorphicCoeff_postcomp_scalar,
      (vectorMeromorphicOrder_bound_iff hΩ (h i) ρ n).mp (hn i hi) j hj, map_zero]
  refine ⟨Λ, F, D, ?_, hF, ?_, ?_, ?_⟩
  · refine ⟨hΛ, ⟨D, hF⟩, fun χ ↦ ?_⟩
    let L := stageCharacterEval Λ χ
    let V : 𝓜 a b := vectorMeromorphicPostcomp hΩ L U
    refine ⟨V, ?_, ?_⟩
    · change Germ.map L U.val = _
      rw [← hFU]
      change Germ.ofFun (fun z ↦ L (F z)) = _
      exact congrArg Germ.ofFun (funext fun z ↦ stageCharacterEval_apply Λ χ (F z))
    · have he := vectorMeromorphicCharacterEval_sum hΩ L s w h (fun i ↦ g i χ)
        (fun i hi ↦ (stageCharacterEval_apply Λ χ _).trans (hw i hi χ))
      exact (congrArg (Completion.coe' (α := 𝓜 a b)) he).trans
        (meromorphicCharacterSlice_apply_sum m hab hm hsurj χ s h g).symm
  · rintro ρ ⟨hρ, hneg⟩
    obtain ⟨j, hj⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hneg)
    have hj' : j < 0 := WithTop.coe_lt_coe.mp (hj ▸ hneg)
    exact ⟨j, hj', (hF.order_toClass_eq_int hΩ ⟨ρ, hρ⟩ j).mp (hFU.symm ▸ hj.symm)⟩
  · rintro ρ ⟨hρ, hneg⟩
    by_contra hnot
    have hz := hbound ⟨ρ, hρ⟩ 0 fun i hi ↦ by
      simp only [Nat.cast_zero, neg_zero, WithTop.coe_zero]
      exact le_of_not_gt fun hlt ↦ hnot (mem_iUnion₂.mpr ⟨i, hi, hρ, hlt⟩)
    exact (not_lt_of_ge (by simpa using hz)) hneg
  · intro ρ n hn k hk
    have he := (hF.order_toClass_eq_int hΩ ρ k).mpr hk
    rw [hFU] at he
    exact WithTop.coe_le_coe.mp (he ▸ hbound ρ n hn)

/-- Paper: Definition B.3.3.1, p. 740. Two realizations of the same completed
tensor agree at every character wherever both representatives are regular. -/
theorem IsMeromorphicCharacterRealization.eqOn {a b : ℝ} {hab : a < b}
    {hm : IsModulation m} {hsurj : Function.Surjective m} {X : Completion (merTensor a b)}
    {Λ₁ Λ₂ : Subgroup Γ} {F₁ : ℂ → SchwartzBruhat Λ₁} {F₂ : ℂ → SchwartzBruhat Λ₂}
    (_h₁ : IsMeromorphicCharacterRealization m hab hm hsurj X F₁)
    (_h₂ : IsMeromorphicCharacterRealization m hab hm hsurj X F₂)
    {D₁ D₂ : Set ℂ} (_hF₁ : IsVectorMeromorphicOn F₁ (openStrip a b) D₁)
    (_hF₂ : IsVectorMeromorphicOn F₂ (openStrip a b) D₂) :
    EqOn (fun z ↦ stageValue Λ₁ (F₁ z)) (fun z ↦ stageValue Λ₂ (F₂ z))
      (openStrip a b \ (D₁ ∪ D₂)) := by
  let : T2Space (𝓜 a b) := vectorMeromorphicSpace_t2Space stripOpen (isConnected_openStrip hab)
  let : CompactSpace m.toMonoidHom.ker := isCompact_iff_compactSpace.mp hm.isCompact_ker
  let : SecondCountableTopology Γ := secondCountableTopology_characterGroup m hm
  let : T2Space (SchwartzBruhat Λ₁) := schwartzBruhat_t2_of_stages
  let : T2Space (SchwartzBruhat Λ₂) := schwartzBruhat_t2_of_stages
  let := schwartzBruhat_quasiComplete_rightUniformSpace (A := Λ₁)
  let := schwartzBruhat_quasiComplete_rightUniformSpace (A := Λ₂)
  intro z hz
  funext χ
  obtain ⟨g₁, hv₁, hc₁⟩ := _h₁.2.2 χ
  obtain ⟨g₂, hv₂, hc₂⟩ := _h₂.2.2 χ
  have hg : g₁ = g₂ := Completion.coe_injective _ (hc₁.trans hc₂.symm)
  let L₁ := stageCharacterEval Λ₁ χ
  let L₂ := stageCharacterEval Λ₂ χ
  have hM₁ := _hF₁.postcomp L₁
  have hM₂ := _hF₂.postcomp L₂
  have h₁ : hM₁.toClass stripOpen = g₁ := by
    apply Subtype.ext
    change Germ.ofFun (fun w ↦ L₁ (F₁ w)) = g₁.val
    rw [hv₁]
    exact congrArg Germ.ofFun (funext fun w ↦ stageCharacterEval_apply Λ₁ χ (F₁ w))
  have h₂ : hM₂.toClass stripOpen = g₂ := by
    apply Subtype.ext
    change Germ.ofFun (fun w ↦ L₂ (F₂ w)) = g₂.val
    rw [hv₂]
    exact congrArg Germ.ofFun (funext fun w ↦ stageCharacterEval_apply Λ₂ χ (F₂ w))
  have hEq := (hM₁.toClass_eq_iff stripOpen hM₂).mp (h₁.trans (hg.trans h₂.symm)) hz
  exact (stageCharacterEval_apply Λ₁ χ (F₁ z)).symm.trans
    (hEq.trans (stageCharacterEval_apply Λ₂ χ (F₂ z)))

/-- Paper: Definition B.3.3.1, p. 740. Relative slow growth for a completed
tensor requires a common realization and witnessing heights and sides in that stage. -/
def HasRelativeSlowGrowthNearPoles {a b : ℝ} (hab : a < b) (hm : IsModulation m)
    (hsurj : Function.Surjective m) (X : Completion (merTensor a b)) : Prop :=
  ∃ (Λ : Subgroup Γ) (F : ℂ → SchwartzBruhat Λ) (D : Set ℂ) (u v : ℝ) (T : ℤ → ℝ),
    IsMeromorphicCharacterRealization m hab hm hsurj X F ∧ RelativeSlowGrowthContour Λ F D a b u v T

/-- Paper: Definition B.3.3.1, p. 740. The zero tensor has relative slow growth,
with the zero family as a common realization.
Deviation: This is a sanity check for the completed-tensor definition. -/
theorem hasRelativeSlowGrowthNearPoles_zero {a b : ℝ} (hab : a < b) (hm : IsModulation m)
    (hsurj : Function.Surjective m) :
    HasRelativeSlowGrowthNearPoles m hab hm hsurj 0 ∧
      IsMeromorphicCharacterRealization m hab hm hsurj 0
        (fun _ ↦ (0 : SchwartzBruhat (⊥ : Subgroup Γ))) := by
  let Λ : Subgroup Γ := ⊥
  let F : ℂ → SchwartzBruhat Λ := fun _ ↦ 0
  have hF : IsVectorMeromorphicOn F (openStrip a b) ∅ := by
    refine ⟨empty_subset _, Set.subsingleton_empty.isDiscrete, ?_, differentiableOn_const _, ?_⟩
    · simpa only [sdiff_empty] using (stripOpen : IsOpen (openStrip a b))
    · simp
  have hR : IsMeromorphicCharacterRealization m hab hm hsurj 0 F := by
    refine ⟨Subgroup.FG.bot, ⟨∅, hF⟩, fun χ ↦ ⟨0, ?_, ?_⟩⟩
    · change Germ.ofFun (fun _ : ℂ ↦ (0 : ℂ)) = Germ.ofFun (fun z ↦ stageValue Λ (F z) χ)
      apply congrArg Germ.ofFun
      funext z
      exact (stageCharacterEval Λ χ).map_zero.symm.trans (stageCharacterEval_apply Λ χ (F z))
    · let J := (existsUnique_meromorphicCharacterSlice m a b hab hm hsurj χ).exists.choose
      change (0 : Completion (𝓜 a b)) = J 0
      exact J.map_zero.symm
  obtain ⟨u, v, hu, huv, hv⟩ := exists_slowGrowthSides hab
  let T (k : ℤ) : ℝ := k
  refine ⟨⟨Λ, F, ∅, u, v, T, hR, ?_⟩, hR⟩
  refine ⟨Subgroup.FG.bot, hF, by simp, ?_, ?_, ?_, hu, huv, hv, by simp, ?_⟩
  · simpa only [add_zero] using slowGrowthHeights_intCast_add 0
  · exact fun _ ↦ ⟨1, zero_lt_one, disjoint_bot_left⟩
  · exact fun p _ ↦ ⟨1, 0, zero_lt_one, le_rfl, fun k σ hσ ↦ by simp [F]⟩
  · exact fun c hc p _ ↦ ⟨1, 0, zero_lt_one, le_rfl, fun y ↦ by simp [F]⟩

private theorem IsVectorMeromorphicOn.scalar_meromorphicOn {f : ℂ → ℂ} {Ω D : Set ℂ}
    (hf : IsVectorMeromorphicOn f Ω D) : MeromorphicOn f Ω := by
  intro z hz
  by_cases hD : z ∈ D
  · obtain ⟨n, r, g, hr, _, hg, he⟩ := hf.2.2.2.2 z hD
    apply MeromorphicAt.iff_eventuallyEq_zpow_smul_analyticAt.mpr
    refine ⟨-(n : ℤ), g, hg.analyticAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr)), ?_⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds z hr),
      self_mem_nhdsWithin (s := {z}ᶜ)] with w hw hwz
    have hne := pow_ne_zero n (sub_ne_zero.mpr (mem_compl_singleton_iff.mp hwz))
    rw [he ⟨hw, hwz⟩, zpow_neg, zpow_natCast, smul_smul, inv_mul_cancel₀ hne, one_smul]
  · exact (hf.2.2.2.1.analyticAt (hf.2.2.1.mem_nhds ⟨hz, hD⟩)).meromorphicAt

private theorem rpow_bigO_of_one_add_abs_bound {g : ℝ → ℂ} {B d : ℝ}
    (hB : 0 < B) (hd : 0 ≤ d) (h : ∀ x, ‖g x‖ ≤ B * (1 + |x|) ^ d) :
    ∃ γ > (0 : ℝ), g =O[atAbsInfty] (fun y : ℝ ↦ |y| ^ γ) := by
  refine ⟨max d 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    Asymptotics.IsBigO.of_bound (B * (2 : ℝ) ^ d) ?_⟩
  have hLarge : ∀ᶠ x : ℝ in atAbsInfty, 1 ≤ |x| :=
    tendsto_comap.eventually (eventually_ge_atTop 1)
  filter_upwards [hLarge] with x hx
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg x) _)]
  calc
    ‖g x‖ ≤ B * (1 + |x|) ^ d := h x
    _ ≤ B * (2 * |x|) ^ d :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (by linarith) hd) hB.le
    _ = (B * (2 : ℝ) ^ d) * |x| ^ d := by
      rw [Real.mul_rpow (by norm_num : 0 ≤ (2 : ℝ)) (abs_nonneg x), mul_assoc]
    _ ≤ (B * (2 : ℝ) ^ d) * |x| ^ max d 1 :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx (le_max_left _ _)) (by positivity)

/-- Paper: Definition B.3.3.1, p. 740. Every character slice of a witnessing
stage family satisfies the scalar growth estimates on the very same contour. -/
theorem RelativeSlowGrowthContour.apply (_hm : IsModulation m) (_hsurj : Function.Surjective m)
    {Λ : Subgroup Γ} {F : ℂ → SchwartzBruhat Λ} {D : Set ℂ} {a b u v : ℝ} {T : ℤ → ℝ}
    (_hf : RelativeSlowGrowthContour Λ F D a b u v T) (χ : Γ) :
    SlowGrowthContour (fun s ↦ stageValue Λ (F s) χ) a b u v T := by
  let : CompactSpace m.toMonoidHom.ker := isCompact_iff_compactSpace.mp _hm.isCompact_ker
  let : SecondCountableTopology Γ := secondCountableTopology_characterGroup m _hm
  let : T2Space (SchwartzBruhat Λ) := schwartzBruhat_t2_of_stages
  let := schwartzBruhat_quasiComplete_rightUniformSpace (A := Λ)
  let L := stageCharacterEval Λ χ
  let p : Seminorm ℂ (SchwartzBruhat Λ) := (normSeminorm ℂ ℂ).comp L.toLinearMap
  have hp : Continuous p := continuous_norm.comp L.continuous
  have hM := _hf.meromorphic.postcomp L
  have hEq : (fun z ↦ stageValue Λ (F z) χ) = L ∘ F :=
    funext fun z ↦ (stageCharacterEval_apply Λ χ (F z)).symm
  rw [hEq]
  refine ⟨hM.scalar_meromorphicOn, _hf.heights, ?_, ?_, _hf.left_mem, _hf.ordered, _hf.right_mem, ?_⟩
  · intro k
    obtain ⟨δ, hδ, hDisj⟩ := _hf.horizontal k
    exact ⟨δ, hδ, hM.2.2.2.1.mono (fun z hz ↦ ⟨hz.1, fun hzD ↦
      Set.disjoint_left.mp hDisj hzD hz⟩)⟩
  · obtain ⟨A, β, hA, _, hbound⟩ := _hf.horizontalBound p hp
    refine ⟨max β 1, A, zero_lt_one.trans_le (le_max_right _ _), hA, fun k σ hσ ↦ ?_⟩
    exact (hbound k σ hσ).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg (T k)]) (le_max_left _ _)) hA.le)
  · intro σ hσ
    have hσab : σ ∈ Ioo a b := by
      simp only [mem_insert_iff, mem_singleton_iff] at hσ
      rcases hσ with rfl | rfl
      · exact ⟨_hf.left_mem, _hf.ordered.trans _hf.right_mem⟩
      · exact ⟨_hf.left_mem.trans _hf.ordered, _hf.right_mem⟩
    have hcont : Continuous (verticalTrace (L ∘ F) σ) := by
      apply hM.2.2.2.1.continuousOn.comp_continuous
      · fun_prop
      · exact fun y ↦ ⟨by simpa using hσab, _hf.vertical σ hσ y⟩
    obtain ⟨B, d, hB, hd, hbound⟩ := _hf.verticalBound σ hσ p hp
    exact ⟨hcont, rpow_bigO_of_one_add_abs_bound hB hd hbound⟩

private theorem IsVectorMeromorphicOn.order_postcomp_of_injective
    {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℂ E] [T2Space E] [PolynormableSpace ℂ E]
    [@QuasiCompleteSpace ℂ E _ (IsTopologicalAddGroup.rightUniformSpace E) _ _]
    {f : ℂ → E} {Ω D : Set ℂ} (hΩ : IsOpen Ω) (hf : IsVectorMeromorphicOn f Ω D)
    (L : E →L[ℂ] ℂ) (hL : Function.Injective L) {ρ : ℂ} (hρ : ρ ∈ Ω) {k : ℤ}
    (hk : HasVectorMeromorphicOrderAt f ρ k) : meromorphicOrderAt (L ∘ f) ρ = k := by
  have ho := (hf.order_toClass_eq_int hΩ ⟨ρ, hρ⟩ k).mpr hk
  obtain ⟨r, g, hr, hg, he, _, hgne⟩ := hf.regularize_finite_order hΩ ⟨ρ, hρ⟩ ho
  have hgM : IsVectorMeromorphicOn g (Metric.ball ρ r) ∅ :=
    ⟨empty_subset _, Set.subsingleton_empty.isDiscrete, by simp,
      hg.mono sdiff_subset, by simp⟩
  have hLg := hgM.postcomp L
  have ha : AnalyticAt ℂ (L ∘ g) ρ :=
    hLg.2.2.2.1.analyticAt (hLg.2.2.1.mem_nhds ⟨Metric.mem_ball_self hr, by simp⟩)
  have hm := (hf.postcomp L).scalar_meromorphicOn ρ hρ
  refine (meromorphicOrderAt_eq_int_iff hm).mpr
    ⟨L ∘ g, ha, fun h ↦ hgne (hL (h.trans L.map_zero.symm)), ?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds ρ hr),
    self_mem_nhdsWithin (s := {ρ}ᶜ)] with z hz hzne
  have hsub : z - ρ ≠ 0 := sub_ne_zero.mpr (mem_compl_singleton_iff.mp hzne)
  change L (f z) = (z - ρ) ^ k • L (g z)
  rw [he ⟨hz, hzne⟩, map_smul, smul_smul, ← zpow_add₀ hsub, add_neg_cancel, zpow_zero, one_smul]

private theorem forall_norm_le_one_add_abs_rpow_of_bigO {g : ℝ → ℂ}
    (hcont : Continuous g) {d : ℝ} (hd : 0 ≤ d)
    (h : g =O[atAbsInfty] (fun y : ℝ ↦ |y| ^ d)) :
    ∃ C > (0 : ℝ), ∀ y, ‖g y‖ ≤ C * (1 + |y|) ^ d := by
  obtain ⟨A, hA, hAevent⟩ := Asymptotics.isBigO_iff'.mp h
  obtain ⟨R, hR⟩ := eventually_atTop.mp (eventually_comap.mp hAevent)
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -R) (b := R)).bddAbove_image hcont.norm.continuousOn
  let C := max A (max M 1)
  have hC : 0 < C := zero_lt_one.trans_le ((le_max_right M 1).trans (le_max_right A _))
  refine ⟨C, hC, fun y ↦ ?_⟩
  have hy₁ : 1 ≤ (1 + |y|) ^ d := Real.one_le_rpow (by linarith [abs_nonneg y]) hd
  by_cases hy : R ≤ |y|
  · have hh := hR (|y|) hy y rfl
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg y) _)] at hh
    exact hh.trans (mul_le_mul (le_max_left _ _)
      (Real.rpow_le_rpow (abs_nonneg y) (by linarith) hd) (by positivity) hC.le)
  · have hy' : y ∈ Icc (-R) R := abs_le.mp (le_of_lt (lt_of_not_ge hy))
    exact (hM (mem_image_of_mem _ hy')).trans
      (((le_max_left M 1).trans (le_max_right A _)).trans (le_mul_of_one_le_right hC.le hy₁))

private theorem seminorm_le_norm_eval_of_subsingleton
    {A : Type*} [CommGroup A] [TopologicalSpace A] [Subsingleton A]
    (p : Seminorm ℂ (SchwartzBruhat A)) :
    ∃ C > (0 : ℝ), ∀ x : SchwartzBruhat A, p x ≤ C * ‖x 1‖ := by
  have hinj : Function.Injective (fun x : SchwartzBruhat A ↦ x 1) := by
    intro x y h
    apply SchwartzBruhat.ext
    intro χ
    rw [Subsingleton.elim χ 1]
    exact h
  by_cases hex : ∃ b : SchwartzBruhat A, b 1 ≠ 0
  · obtain ⟨b, hb⟩ := hex
    let e : SchwartzBruhat A := (b 1)⁻¹ • b
    have he : e 1 = 1 := by
      change (b 1)⁻¹ * (b 1) = 1
      exact inv_mul_cancel₀ hb
    refine ⟨max (p e) 1, zero_lt_one.trans_le (le_max_right _ _), fun x ↦ ?_⟩
    have hx : x = x 1 • e := hinj (by change x 1 = x 1 * e 1; rw [he, mul_one])
    calc
      p x = p (x 1 • e) := congrArg p hx
      _ = ‖x 1‖ * p e := map_smul_eq_mul p _ _
      _ ≤ ‖x 1‖ * max (p e) 1 :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) (norm_nonneg (x 1))
      _ = max (p e) 1 * ‖x 1‖ := mul_comm _ _
  · refine ⟨1, zero_lt_one, fun x ↦ ?_⟩
    have hx : x = 0 := hinj (not_ne_iff.mp fun h ↦ hex ⟨x, h⟩)
    simp [hx]

/-- Paper: Definition B.3.3.1, p. 740. On a stage with a single character, a
meromorphic family and its scalar coordinate have exactly the same witnessing contours. -/
theorem relativeSlowGrowthContour_iff_scalar (_hm : IsModulation m) (_hsurj : Function.Surjective m)
    {Λ : Subgroup Γ} [Subsingleton Λ] (_hΛ : Λ.FG) {F : ℂ → SchwartzBruhat Λ} {D : Set ℂ}
    {a b u v : ℝ} {T : ℤ → ℝ} (_hF : IsVectorMeromorphicOn F (openStrip a b) D)
    (_hD : ∀ ρ ∈ D, IsVectorPoleAt F ρ) :
    RelativeSlowGrowthContour Λ F D a b u v T ↔ SlowGrowthContour (fun z ↦ F z 1) a b u v T := by
  let L := schwartzBruhatCharacterEval (1 : Λ)
  let g : ℂ → ℂ := L ∘ F
  have hL : Function.Injective L := by
    intro x y h
    apply SchwartzBruhat.ext
    intro χ
    rw [Subsingleton.elim χ 1]
    exact h
  change RelativeSlowGrowthContour Λ F D a b u v T ↔ SlowGrowthContour g a b u v T
  constructor
  · intro h
    have hEval := h.apply m _hm _hsurj (1 : Γ)
    have hEq : (fun z ↦ stageValue Λ (F z) (1 : Γ)) = g := by
      funext z
      exact Subtype.val_injective.extend_apply (fun χ : Λ ↦ F z χ) _ (1 : Λ)
    rwa [hEq] at hEval
  · intro h
    let : CompactSpace m.toMonoidHom.ker := isCompact_iff_compactSpace.mp _hm.isCompact_ker
    let : SecondCountableTopology Γ := secondCountableTopology_characterGroup m _hm
    let : T2Space (SchwartzBruhat Λ) := schwartzBruhat_t2_of_stages
    let := schwartzBruhat_quasiComplete_rightUniformSpace (A := Λ)
    have hPole (ρ : ℂ) (hρ : ρ ∈ D) : meromorphicOrderAt g ρ < 0 := by
      obtain ⟨k, hk, hord⟩ := _hD ρ hρ
      rw [_hF.order_postcomp_of_injective stripOpen L hL (_hF.1 hρ) hord]
      exact WithTop.coe_lt_coe.mpr hk
    refine ⟨_hΛ, _hF, _hD, h.heights, ?_, ?_, h.left_mem, h.ordered, h.right_mem, ?_, ?_⟩
    · intro k
      obtain ⟨δ, hδ, hd⟩ := h.horizontalHolomorphic k
      refine ⟨δ, hδ, Set.disjoint_left.mpr (fun ρ hρ hs ↦ ?_)⟩
      have hn := (hd.analyticAt (((isOpen_Ioo.preimage Complex.continuous_re).inter
        (isOpen_Ioo.preimage Complex.continuous_im)).mem_nhds hs)).meromorphicOrderAt_nonneg
      exact (not_lt_of_ge hn) (hPole ρ hρ)
    · intro p _
      obtain ⟨C, hC, hp⟩ := seminorm_le_norm_eval_of_subsingleton p
      obtain ⟨β, A, hβ, hA, hB⟩ := h.horizontalBound
      refine ⟨C * A, β, mul_pos hC hA, hβ.le, fun k σ hσ ↦ ?_⟩
      exact (hp _).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hB k σ hσ) hC.le)
    · intro σ hσ y hy
      exact (not_lt_of_ge (verticalTrace_meromorphicOrderAt_nonneg (h.sides σ hσ).1 y))
        (hPole _ hy)
    · intro σ hσ p _
      obtain ⟨C, hC, hp⟩ := seminorm_le_norm_eval_of_subsingleton p
      obtain ⟨hcont, d, hd, hO⟩ := h.sides σ hσ
      obtain ⟨B, hB, hbound⟩ := forall_norm_le_one_add_abs_rpow_of_bigO hcont hd.le hO
      refine ⟨C * B, d, mul_pos hC hB, hd.le, fun y ↦ ?_⟩
      exact (hp _).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hbound y) hC.le)

section

open Classical in
/-- Translate the indicator of the one-point structural stage to the given point. -/
private theorem exists_schwartzBruhat_singleton {A : Type*} [CommGroup A] [TopologicalSpace A]
    [IsTopologicalGroup A] [DiscreteTopology A] (χ : A) :
    ∃ e : SchwartzBruhat A, ∀ ω : A, e ω = if ω = χ then 1 else 0 := by
  classical
  let B : Subgroup A := ⊥
  have hB : IsCompact (B : Set A) := (Subgroup.coe_bot : ((⊥ : Subgroup A) : Set A) = {1}) ▸ isCompact_singleton
  let : CompactSpace B := isCompact_iff_compactSpace.mp hB
  let : CompactSpace (lcaAnnihilator B) :=
    isCompact_iff_compactSpace.mp (isCompact_lcaAnnihilator B (isOpen_discrete _))
  let a : BruhatStructuralPair A :=
    ⟨(B, OrderDual.toDual B), isOpen_discrete _, isCompactlyGeneratedGroup_of_compact,
      ⟨isClosed_discrete _, isOpen_lcaAnnihilator B hB,
        isCompactlyGeneratedGroup_of_compact (G := lcaAnnihilator B)⟩, le_rfl⟩
  let : Subsingleton a.quotient := QuotientGroup.subsingleton_iff.mpr
    (top_unique fun x _ ↦ x.property)
  let : Unique a.quotient := uniqueOfSubsingleton 1
  let Y := Multiplicative (ElementaryLieGroup 0 0 0 PUnit)
  let : Unique Y := uniqueOfSubsingleton 1
  let e : ElementaryLCAPresentation a.quotient :=
    ⟨0, 0, 0, PUnit, (MulEquiv.ofUnique : a.quotient ≃* Y).toContinuousMulEquiv
      (fun S ↦ iff_of_true (isOpen_discrete _) (isOpen_discrete _))⟩
  have hconst : (fun _ ↦ (1 : ℂ)) ∈ elementarySchwartzSubmodule 0 0 0 PUnit := by
    refine ⟨fun _ _ ↦ contDiff_const, fun i ↦ ?_⟩
    rw [Subsingleton.elim i (0, 0, 0, 0), elementarySchwartzBound_zero]
    simp
  let t : SchwartzBruhatStage e := ⟨_, hconst⟩
  let w : SchwartzBruhat A := schwartzBruhatStageInclusion a e t
  refine ⟨schwartzBruhatTranslate χ w, fun ω ↦ ?_⟩
  exact (schwartzBruhatStageRealization_apply a e t (χ⁻¹ * ω)).trans (by
    by_cases h : ω = χ
    · have hm : χ⁻¹ * ω ∈ a.val.1 := by change χ⁻¹ * ω ∈ B; simp [B, h]
      rw [dite_eq_left hm, ite_eq_left h]
    · have hm : χ⁻¹ * ω ∉ a.val.1 := by
        change χ⁻¹ * ω ∉ B
        simpa [B, inv_mul_eq_one, eq_comm] using h
      rw [dite_eq_right hm, ite_eq_right h])

end

/-- The scalar normal form is a vector representative with exceptional set the actual poles. -/
private theorem scalarNormalForm_vectorMeromorphic {f : ℂ → ℂ} {Ω : Set ℂ}
    (hΩ : IsOpen Ω) (hf : MeromorphicOn f Ω) :
    IsVectorMeromorphicOn (toMeromorphicNFOn f Ω) Ω {z ∈ Ω | meromorphicOrderAt f z < 0} := by
  let g := toMeromorphicNFOn f Ω
  let D := {z ∈ Ω | meromorphicOrderAt f z < 0}
  have hg := meromorphicNFOn_toMeromorphicNFOn f Ω
  have hDΩ : D ⊆ Ω := fun _ hz ↦ hz.1
  have hregular : Ω \ D = Ω ∩ {z | AnalyticAt ℂ g z} := by
    ext z
    refine ⟨fun hz ↦ ⟨hz.1, ?_⟩, fun hz ↦ ⟨hz.1, ?_⟩⟩
    · refine (hg hz.1).meromorphicOrderAt_nonneg_iff_analyticAt.mp ?_
      rw [meromorphicOrderAt_toMeromorphicNFOn hf hz.1]
      exact le_of_not_gt fun h ↦ hz.2 ⟨hz.1, h⟩
    · intro h
      have hn := (show AnalyticAt ℂ g z from hz.2).meromorphicOrderAt_nonneg
      rw [meromorphicOrderAt_toMeromorphicNFOn hf hz.1] at hn
      exact (not_lt_of_ge hn) h.2
  have hnear (z : ℂ) (hz : z ∈ Ω) : Ω \ D ∈ 𝓝[≠] z := by
    rw [hregular]
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hΩ.mem_nhds hz),
      hg.meromorphicOn.eventually_analyticAt_or_mem_compl hz] with w hw ha
    exact ⟨hw, ha.resolve_right (fun hn ↦ hn hw)⟩
  have hdisc : IsDiscrete D := by
    have hc : Dᶜ ∈ codiscreteWithin Ω := by
      rw [mem_codiscreteWithin_iff_forall_mem_nhdsNE]
      exact fun z hz ↦ Filter.mem_of_superset (hnear z hz)
        (fun _ hw ↦ Or.inl hw.2)
    simpa only [inter_eq_left.mpr hDΩ] using isDiscrete_of_codiscreteWithin hc
  refine ⟨hDΩ, hdisc, ?_, ?_, fun z hz ↦ ?_⟩
  · rw [hregular]
    exact hΩ.inter (isOpen_iff_mem_nhds.mpr fun _ h ↦ h.eventually_analyticAt)
  · rw [hregular]
    exact fun _ hz ↦ hz.2.differentiableAt.differentiableWithinAt
  · obtain ⟨n, hn⟩ := hg.meromorphicOn z (hDΩ hz)
    obtain ⟨r, hr, hsub⟩ := Metric.nhdsWithin_basis_ball.mem_iff.mp (hnear z (hDΩ hz))
    obtain ⟨s, hs, hhol⟩ := hn.exists_ball_analyticOnNhd
    refine ⟨n, min r s, fun w ↦ (w - z) ^ n • g w, lt_min hr hs, ?_, ?_, fun _ _ ↦ rfl⟩
    · exact (sdiff_subset_sdiff (Metric.ball_subset_ball (min_le_left _ _))
        Subset.rfl).trans hsub
    · exact (hhol.mono (Metric.ball_subset_ball (min_le_right _ _))).differentiableOn

section

private theorem HasVectorLaurentSeriesAt.mapCLM
    {E F : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    {g : ℂ → E} {z : ℂ} {a : ℤ → E}
    (h : HasVectorLaurentSeriesAt g z a) (W : E →L[ℂ] F) :
    HasVectorLaurentSeriesAt (W ∘ g) z (W ∘ a) := by
  let : UniformSpace E := IsTopologicalAddGroup.rightUniformSpace E
  let : UniformSpace F := IsTopologicalAddGroup.rightUniformSpace F
  let : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
  let : IsUniformAddGroup F := isUniformAddGroup_of_addCommGroup
  have hW : UniformContinuous W :=
    uniformContinuous_of_continuousAt_zero W.toAddMonoidHom W.continuous.continuousAt
  obtain ⟨N, r, hr, hN, hconv⟩ := h
  refine ⟨N, r, hr, fun k hk ↦ by simp [hN k hk], fun K hK hKc ↦ ?_⟩
  refine (hW.comp_tendstoUniformlyOn (hconv K hK hKc)).congr
    (Eventually.of_forall fun _ _ _ ↦ ?_)
  simp [map_sum, map_smul]

end

open Classical in
/-- Paper: Definition B.3.3.1, p. 740. A scalar contour gives a stage witness supported
at any chosen character. Its coordinate there is the meromorphic normal form of the
scalar function and agrees with its original values on the witnessing lines. -/
theorem exists_singleCharacter_contour_of_scalar (_hm : IsModulation m)
    (_hsurj : Function.Surjective m) {a b u v : ℝ} {T : ℤ → ℝ} {f : ℂ → ℂ}
    (Λ : Subgroup Γ) (_hΛ : Λ.FG) (χ : Λ) (_hf : SlowGrowthContour f a b u v T) :
    ∃ F : ℂ → SchwartzBruhat Λ,
      (∀ z : ℂ, ∀ ω : Λ, F z ω =
        if ω = χ then toMeromorphicNFOn f (openStrip a b) z else 0) ∧
      EqOn (fun z ↦ F z χ) f
        {z ∈ openStrip a b | z.im ∈ range T ∨ z.re ∈ ({u, v} : Set ℝ)} ∧
      RelativeSlowGrowthContour Λ F {z ∈ openStrip a b | meromorphicOrderAt f z < 0}
        a b u v T := by
  let : CompactSpace m.toMonoidHom.ker := isCompact_iff_compactSpace.mp _hm.isCompact_ker
  let : SecondCountableTopology Γ := secondCountableTopology_characterGroup m _hm
  let : DiscreteTopology Λ :=
    DiscreteTopology.of_continuous_injective continuous_subtype_val Subtype.val_injective
  let : T2Space (SchwartzBruhat Λ) := schwartzBruhat_t2_of_stages
  let := schwartzBruhat_quasiComplete_rightUniformSpace (A := Λ)
  obtain ⟨e, he⟩ := exists_schwartzBruhat_singleton χ
  let Ω := openStrip a b
  let g := toMeromorphicNFOn f Ω
  let D := {z ∈ Ω | meromorphicOrderAt f z < 0}
  let W := (ContinuousLinearMap.id ℂ ℂ).smulRight e
  let F := W ∘ g
  let E := schwartzBruhatCharacterEval χ
  have hFe (z : ℂ) : E (F z) = g z := by
    change g z * e χ = _
    rw [he, ite_eq_left rfl, mul_one]
  have hM := scalarNormalForm_vectorMeromorphic stripOpen _hf.meromorphic
  have hF := hM.postcomp W
  have hSide (c : ℝ) (hc : c ∈ ({u, v} : Set ℝ)) : c ∈ Ioo a b := by
    simp only [mem_insert_iff, mem_singleton_iff] at hc
    rcases hc with rfl | rfl
    · exact ⟨_hf.left_mem, _hf.ordered.trans _hf.right_mem⟩
    · exact ⟨_hf.left_mem.trans _hf.ordered, _hf.right_mem⟩
  have hNoPole (c : ℝ) (hc : c ∈ ({u, v} : Set ℝ)) (y : ℝ) :
      verticalPoint c y ∉ D := fun hd ↦
    (not_lt_of_ge (verticalTrace_meromorphicOrderAt_nonneg (_hf.sides c hc).1 y)) hd.2
  have hEqVert (c : ℝ) (hc : c ∈ ({u, v} : Set ℝ)) (y : ℝ) :
      g (verticalPoint c y) = f (verticalPoint c y) := by
    have hz : verticalPoint c y ∈ Ω := by simpa [Ω] using hSide c hc
    have hlineCont : Continuous (verticalPoint c) := by fun_prop
    have hgCont : ContinuousAt g (verticalPoint c y) :=
      hM.2.2.2.1.continuousOn.continuousAt (hM.2.2.1.mem_nhds ⟨hz, hNoPole c hc y⟩)
    have hCont : ContinuousAt (g ∘ verticalPoint c) y :=
      hgCont.comp (f := verticalPoint c) hlineCont.continuousAt
    have hline : Tendsto (verticalPoint c) (𝓝[≠] y) (𝓝[≠] verticalPoint c y) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨(show Continuous (verticalPoint c) by fun_prop).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin (s := {y}ᶜ)] with w hw
      exact fun h ↦ hw (by simpa using congrArg Complex.im h)
    exact tendsto_nhds_unique_of_eventuallyEq (hCont.tendsto.mono_left nhdsWithin_le_nhds)
      ((_hf.sides c hc).1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      ((_hf.meromorphic.toMeromorphicNFOn_eq_self_on_nhdsNE hz).comp_tendsto hline)
  have hEqAn (z : ℂ) (hz : z ∈ Ω) (ha : AnalyticAt ℂ f z) : g z = f z := by
    change toMeromorphicNFOn f Ω z = f z
    rw [toMeromorphicNFOn_eq_toMeromorphicNFAt _hf.meromorphic hz,
      toMeromorphicNFAt_eq_self.mpr ha.meromorphicNFAt]
  have hBand (k : ℤ) :
      ∃ δ > (0 : ℝ), ∀ z ∈ Ω ∩ Complex.im ⁻¹' Ioo (T k - δ) (T k + δ),
        AnalyticAt ℂ f z := by
    obtain ⟨δ, hδ, hd⟩ := _hf.horizontalHolomorphic k
    exact ⟨δ, hδ, fun z hz ↦ hd.analyticAt
      (((stripOpen).inter (isOpen_Ioo.preimage Complex.continuous_im)).mem_nhds hz)⟩
  have hEqHor (z : ℂ) (hz : z ∈ Ω) (k : ℤ) (hk : z.im = T k) : g z = f z := by
    obtain ⟨δ, hδ, hd⟩ := hBand k
    exact hEqAn z hz (hd z ⟨hz, by
      change z.im ∈ Ioo (T k - δ) (T k + δ)
      rw [hk]
      exact ⟨sub_lt_self _ hδ, lt_add_of_pos_right _ hδ⟩⟩)
  refine ⟨F, ?_, ?_, _hΛ, hF, ?_, _hf.heights, ?_, ?_,
    _hf.left_mem, _hf.ordered, _hf.right_mem, hNoPole, ?_⟩
  · intro z ω
    change g z * e ω = _
    rw [he]
    split_ifs <;> simp [g, Ω]
  · intro z hz
    change E (F z) = f z
    rw [hFe]
    rcases hz.2 with ⟨k, hk⟩ | hside
    · exact hEqHor z hz.1 k hk.symm
    · exact (Complex.re_add_im z) ▸ hEqVert z.re hside z.im
  · intro z hz
    have hneg : meromorphicOrderAt g z < 0 := by
      rw [meromorphicOrderAt_toMeromorphicNFOn _hf.meromorphic hz.1]
      exact hz.2
    let ζ : Ω := ⟨z, hz.1⟩
    have hfinite : vectorMeromorphicOrder (hM.toClass stripOpen) ζ ≠ ⊤ := by
      intro ht
      have hzero := (hM.order_toClass_eq_top stripOpen ζ).mp ht
      exact (ne_top_of_lt hneg) (meromorphicOrderAt_eq_top_iff.mpr hzero)
    obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hfinite
    have hord := (hM.order_toClass_eq_int stripOpen ζ k).mp hk.symm
    have hk' : meromorphicOrderAt g z = k :=
      hM.order_postcomp_of_injective stripOpen (ContinuousLinearMap.id ℂ ℂ)
        Function.injective_id hz.1 hord
    obtain ⟨c, hc, hcn, hc0⟩ := hord
    have hW (x : ℂ) : E (W x) = x := by
      change x * e χ = x
      rw [he, ite_eq_left rfl, mul_one]
    exact ⟨k, WithTop.coe_lt_coe.mp (hk' ▸ hneg), W ∘ c, hc.mapCLM W,
      fun h ↦ hcn ((hW (c k)).symm.trans ((congrArg E h).trans E.map_zero)),
      fun j hj ↦ by simp [hc0 j hj]⟩
  · intro k
    obtain ⟨δ, hδ, hd⟩ := hBand k
    exact ⟨δ, hδ, Set.disjoint_left.mpr fun z hz hband ↦
      (not_lt_of_ge (hd z hband).meromorphicOrderAt_nonneg) hz.2⟩
  · intro p _
    obtain ⟨β, A, hβ, hA, hbnd⟩ := _hf.horizontalBound
    refine ⟨(1 + p e) * A, β, mul_pos (by positivity) hA, hβ.le, fun k σ hσ ↦ ?_⟩
    have heq := hEqHor (verticalPoint σ (T k)) (by simpa [Ω] using hσ) k (by simp)
    change p (g (verticalPoint σ (T k)) • e) ≤ _
    rw [map_smul_eq_mul, heq, mul_comm ‖_‖, mul_assoc]
    exact mul_le_mul (by linarith) (hbnd k σ hσ) (norm_nonneg _) (by positivity)
  · intro c hc p _
    obtain ⟨hcont, d, hd, hO⟩ := _hf.sides c hc
    obtain ⟨B, hB, hbound⟩ := forall_norm_le_one_add_abs_rpow_of_bigO hcont hd.le hO
    refine ⟨(1 + p e) * B, d, mul_pos (by positivity) hB, hd.le, fun y ↦ ?_⟩
    change p (g (verticalPoint c y) • e) ≤ _
    rw [map_smul_eq_mul, hEqVert c hc y, mul_comm ‖_‖, mul_assoc]
    exact mul_le_mul (by linarith) (hbound y) (norm_nonneg _) (by positivity)

section

variable {A ι : Type*} [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A]
  [DiscreteTopology A] [T2Space A] [LocallyCompactSpace A] [SecondCountableTopology A]
  [Finite ι]

/-- Finite word-length truncations realize a rapidly decreasing function in the complete stage. -/
private theorem exists_schwartzBruhat_of_wordLength_bounds (S : Group.Generators A ι)
    {q : ℕ → Seminorm ℂ (SchwartzBruhat A)} (hq : WithSeminorms q)
    (hLUB : ∀ (j : ℕ) (x : SchwartzBruhat A),
      IsLUB (range fun χ : A ↦ (1 + (S.wordLength χ : ℝ)) ^ j * ‖x χ‖) (q j x))
    (g : A → ℂ) (hg : ∀ j : ℕ, ∃ C : ℝ, ∀ χ, (1 + (S.wordLength χ : ℝ)) ^ j * ‖g χ‖ ≤ C) :
    ∃ x : SchwartzBruhat A, ∀ χ, x χ = g χ := by
  classical
  have hfin (n : ℕ) : {χ : A | S.wordLength χ ≤ n}.Finite := by
    refine (List.finite_length_le (ι × Bool) n).image S.wordProd |>.subset ?_
    intro χ hχ
    obtain ⟨w, hw, rfl⟩ := (S.wordLength_le_iff χ).mp hχ
    exact ⟨w, hw, rfl⟩
  choose e he using fun χ : A ↦ exists_schwartzBruhat_singleton χ
  let P (n : ℕ) : SchwartzBruhat A := ∑ χ ∈ (hfin n).toFinset, g χ • e χ
  have hP (n : ℕ) (χ : A) : P n χ = if S.wordLength χ ≤ n then g χ else 0 := by
    change schwartzBruhatCharacterEval χ (P n) = _
    simp only [P, map_sum, map_smul]
    by_cases hχ : S.wordLength χ ≤ n
    · have hm : χ ∈ (hfin n).toFinset := (hfin n).mem_toFinset.mpr hχ
      rw [ite_eq_left hχ, Finset.sum_eq_single_of_mem χ hm]
      · change g χ * e χ χ = g χ
        rw [he, ite_eq_left rfl, mul_one]
      · intro ω _ hω
        change g ω * e ω χ = 0
        rw [he, ite_eq_right hω.symm, mul_zero]
    · rw [ite_eq_right hχ]
      apply Finset.sum_eq_zero
      intro ω hω
      have hne : χ ≠ ω := fun h ↦ hχ (h ▸ ((hfin n).mem_toFinset.mp hω))
      change g ω * e ω χ = 0
      rw [he, ite_eq_right hne, mul_zero]
  let : CompleteSpace (SchwartzBruhat A) := schwartzBruhat_complete
  have hc : CauchySeq P := by
    apply hq.hasBasis_zero_ball.uniformity_of_nhds_zero_swapped.cauchySeq_iff.mpr
    intro ⟨s, ε⟩ hε
    have htail (j : ℕ) : ∃ n : ℕ, ∀ l ≥ n, ∀ k ≥ n, q j (P l - P k) < ε := by
      obtain ⟨C, hC⟩ := hg (j + 1)
      obtain ⟨n, hn⟩ := exists_nat_gt (C / ε)
      refine ⟨n, fun l hl k hk ↦ ?_⟩
      have hε' : 0 < ε := hε
      have hbig : C / (1 + (n : ℝ)) < ε := by
        rw [div_lt_iff₀ (by positivity)]
        rw [div_lt_iff₀ hε'] at hn
        nlinarith
      apply (lt_of_le_of_lt ((hLUB j _).2 ?_) (max_lt (by positivity) hbig))
      rintro _ ⟨χ, rfl⟩
      have hsub : (P l - P k) χ = P l χ - P k χ := rfl
      change (1 + (S.wordLength χ : ℝ)) ^ j * ‖(P l - P k) χ‖ ≤ _
      rw [hsub, hP l, hP k]
      by_cases hnχ : S.wordLength χ ≤ n
      · rw [ite_eq_left (hnχ.trans hl), ite_eq_left (hnχ.trans hk)]
        simp
      · have hw : 1 + (n : ℝ) ≤ 1 + (S.wordLength χ : ℝ) := by
          exact add_le_add_right (Nat.cast_le.mpr (le_of_not_ge hnχ)) _
        have hterm : (1 + (S.wordLength χ : ℝ)) ^ j * ‖g χ‖ ≤ C / (1 + (n : ℝ)) := by
          rw [le_div_iff₀ (by positivity)]
          calc
            _ ≤ ((1 + (S.wordLength χ : ℝ)) ^ j * ‖g χ‖) *
                (1 + (S.wordLength χ : ℝ)) :=
              mul_le_mul_of_nonneg_left hw (by positivity)
            _ = (1 + (S.wordLength χ : ℝ)) ^ (j + 1) * ‖g χ‖ := by rw [pow_succ]; ring
            _ ≤ C := hC χ
        split_ifs <;> simp only [sub_self, sub_zero, zero_sub, norm_neg, norm_zero, mul_zero]
        · exact le_max_left _ _
        · exact hterm.trans (le_max_right _ _)
        · exact hterm.trans (le_max_right _ _)
        · exact le_max_left _ _
    choose N hN using htail
    refine ⟨s.sup N, fun l hl k hk ↦ ?_⟩
    change P l - P k ∈ (s.sup q).ball 0 ε
    rw [Seminorm.mem_ball_zero]
    exact Seminorm.finset_sup_apply_lt hε fun j hj ↦ hN j l ((Finset.le_sup hj).trans hl)
      k ((Finset.le_sup hj).trans hk)
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨x, fun χ ↦ ?_⟩
  have hlim := ((schwartzBruhatCharacterEval χ).continuous.tendsto x).comp hx
  have hconst : (fun n ↦ P n χ) =ᶠ[atTop] fun _ ↦ g χ := by
    filter_upwards [eventually_ge_atTop (S.wordLength χ)] with n hn
    rw [hP, ite_eq_left hn]
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' hconst.symm)

end

section

variable {E B : Type*}
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℂ E]
  [AddCommGroup B] [Module ℂ B] [TopologicalSpace B] [IsTopologicalAddGroup B] [ContinuousSMul ℂ B]

private theorem differentiableOn_bilinear (M : B →ₗ[ℂ] E →ₗ[ℂ] E)
    (hM : Continuous (fun x : B × E ↦ M x.1 x.2)) {U : Set ℂ} (hU : IsOpen U)
    {g : ℂ → B} {f : ℂ → E} (hg : DifferentiableOn ℂ g U) (hf : DifferentiableOn ℂ f U) :
    DifferentiableOn ℂ (fun z ↦ M (g z) (f z)) U := by
  apply (vectorHolomorphicOn_iff_tendsto hU _).mpr
  intro z hz
  obtain ⟨v, hv⟩ := (vectorHolomorphicOn_iff_tendsto hU f).mp hf z hz
  obtain ⟨w, hw⟩ := (vectorHolomorphicOn_iff_tendsto hU g).mp hg z hz
  refine ⟨M (g z) v + M w (f z), ?_⟩
  have hg' : Tendsto g (𝓝[≠] z) (𝓝 (g z)) :=
    (hg.continuousOn.continuousAt (hU.mem_nhds hz)).tendsto.mono_left nhdsWithin_le_nhds
  have h₁ := (hM.tendsto (g z, v)).comp (hg'.prodMk_nhds hv)
  have h₂ := (hM.tendsto (w, f z)).comp (hw.prodMk_nhds tendsto_const_nhds)
  apply (h₁.add h₂).congr
  intro y
  change M (g y) ((y - z)⁻¹ • (f y - f z)) + M ((y - z)⁻¹ • (g y - g z)) (f z) =
    (y - z)⁻¹ • (M (g y) (f y) - M (g z) (f z))
  simp only [map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply, ← smul_add]
  abel_nf

private theorem meromorphicOn_bilinear (M : B →ₗ[ℂ] E →ₗ[ℂ] E)
    (hM : Continuous (fun x : B × E ↦ M x.1 x.2)) {Ω Ω' D : Set ℂ}
    (hΩ' : IsOpen Ω') (hsub : Ω ⊆ Ω') {g : ℂ → B} {f : ℂ → E}
    (hg : DifferentiableOn ℂ g Ω') (hf : IsVectorMeromorphicOn f Ω D) :
    IsVectorMeromorphicOn (fun z ↦ M (g z) (f z)) Ω D := by
  refine ⟨hf.1, hf.2.1, hf.2.2.1, ?_, fun z hz ↦ ?_⟩
  · exact differentiableOn_bilinear M hM hf.2.2.1 (hg.mono (sdiff_subset.trans hsub)) hf.2.2.2.1
  · obtain ⟨n, r, F, hr, hrsub, hF, heq⟩ := hf.2.2.2.2 z hz
    obtain ⟨s, hs, hssub⟩ := Metric.mem_nhds_iff.mp (hΩ'.mem_nhds (hsub (hf.1 hz)))
    have h₁ := Metric.ball_subset_ball (x := z) (min_le_left r s)
    have h₂ := Metric.ball_subset_ball (x := z) (min_le_right r s)
    refine ⟨n, min r s, fun w ↦ M (g w) (F w), lt_min hr hs,
      (sdiff_subset_sdiff h₁ Subset.rfl).trans hrsub,
      differentiableOn_bilinear M hM Metric.isOpen_ball (hg.mono (h₂.trans hssub)) (hF.mono h₁),
      fun w hw ↦ ?_⟩
    change M (g w) (F w) = _
    rw [heq ⟨h₁ hw.1, hw.2⟩, map_smul]

end

/-- Multiplication by a zero-extended character multiplier preserves the support stage of the
second factor. Its zeroth seminorm controls the operator on every word-length seminorm. -/
private theorem exists_characterStage_product (hm : IsModulation m)
    {Λ K : Subgroup Γ} (hΛ : Λ.FG) (hK : K.FG) :
    ∃ (M : SchwartzBruhat K →ₗ[ℂ] SchwartzBruhat Λ →ₗ[ℂ] SchwartzBruhat Λ)
      (q₀ : Seminorm ℂ (SchwartzBruhat K)),
      Continuous q₀ ∧ Continuous (fun x : SchwartzBruhat K × SchwartzBruhat Λ ↦ M x.1 x.2) ∧
      (∀ x y (χ : Λ), M x y χ = stageValue K x (χ : Γ) * y χ) ∧
      ∀ p : Seminorm ℂ (SchwartzBruhat Λ), Continuous p →
        ∃ q : Seminorm ℂ (SchwartzBruhat Λ), Continuous q ∧ ∀ x y, p (M x y) ≤ q₀ x * q y := by
  classical
  let : CompactSpace m.toMonoidHom.ker := isCompact_iff_compactSpace.mp hm.isCompact_ker
  let : SecondCountableTopology Γ := secondCountableTopology_characterGroup m hm
  let : DiscreteTopology Λ :=
    DiscreteTopology.of_continuous_injective continuous_subtype_val Subtype.val_injective
  let : DiscreteTopology K :=
    DiscreteTopology.of_continuous_injective continuous_subtype_val Subtype.val_injective
  obtain ⟨_, ⟨S⟩⟩ := Group.fg_iff_nonempty_finite_generators.mp ((Group.fg_iff_subgroup_fg Λ).mpr hΛ)
  obtain ⟨_, ⟨V⟩⟩ := Group.fg_iff_nonempty_finite_generators.mp ((Group.fg_iff_subgroup_fg K).mpr hK)
  obtain ⟨q, hq, hqLUB⟩ := exists_characterStage_wordLength_seminorms S
  obtain ⟨p, hp, hpLUB⟩ := exists_characterStage_wordLength_seminorms V
  let ev (χ : Λ) := stageCharacterEval K (χ : Γ)
  have hev (χ : Λ) (x : SchwartzBruhat K) : ‖ev χ x‖ ≤ p 0 x := by
    by_cases hχ : (χ : Γ) ∈ K
    · change ‖stageCharacterEval K (χ : Γ) x‖ ≤ _
      rw [stageCharacterEval, dite_eq_left hχ]
      change ‖x (⟨(χ : Γ), hχ⟩ : K)‖ ≤ _
      simpa only [pow_zero, one_mul] using (hpLUB 0 x).1
        (mem_range_self (⟨(χ : Γ), hχ⟩ : K))
    · change ‖stageCharacterEval K (χ : Γ) x‖ ≤ _
      rw [stageCharacterEval, dite_eq_right hχ, zero_apply, norm_zero]
      exact apply_nonneg _ _
  have hweight (j : ℕ) (x : SchwartzBruhat K) (y : SchwartzBruhat Λ) (χ : Λ) :
      (1 + (S.wordLength χ : ℝ)) ^ j * ‖ev χ x * y χ‖ ≤ p 0 x * q j y := by
    rw [norm_mul, mul_left_comm]
    exact mul_le_mul (hev χ x) ((hqLUB j y).1 (mem_range_self χ))
      (by positivity) (apply_nonneg _ _)
  have hprod (x : SchwartzBruhat K) (y : SchwartzBruhat Λ) :
      ∃ z : SchwartzBruhat Λ, ∀ χ, z χ = ev χ x * y χ :=
    exists_schwartzBruhat_of_wordLength_bounds S hq hqLUB _ fun j ↦ ⟨_, hweight j x y⟩
  choose P hP using hprod
  let L (x : SchwartzBruhat K) : SchwartzBruhat Λ →ₗ[ℂ] SchwartzBruhat Λ :=
    { toFun := P x
      map_add' := fun y z ↦ SchwartzBruhat.ext fun χ ↦ by
        change P x (y + z) χ = P x y χ + P x z χ
        simpa only [hP, SchwartzBruhat.coe_add, Pi.add_apply] using mul_add (ev χ x) (y χ) (z χ)
      map_smul' := fun c y ↦ SchwartzBruhat.ext fun χ ↦ by
        change P x (c • y) χ = c * P x y χ
        simp only [hP, SchwartzBruhat.coe_smul, Pi.smul_apply, smul_eq_mul]
        ring }
  let M : SchwartzBruhat K →ₗ[ℂ] SchwartzBruhat Λ →ₗ[ℂ] SchwartzBruhat Λ :=
    { toFun := L
      map_add' := fun x y ↦ LinearMap.ext fun z ↦ SchwartzBruhat.ext fun χ ↦ by
        change P (x + y) z χ = P x z χ + P y z χ
        simp only [hP, map_add, add_mul]
      map_smul' := fun c x ↦ LinearMap.ext fun y ↦ SchwartzBruhat.ext fun χ ↦ by
        change P (c • x) y χ = c * P x y χ
        simp only [hP, map_smul, smul_eq_mul, mul_assoc] }
  have hb (j : ℕ) (x : SchwartzBruhat K) (y : SchwartzBruhat Λ) :
      q j (M x y) ≤ p 0 x * q j y := by
    apply (hqLUB j (M x y)).2
    rintro _ ⟨χ, rfl⟩
    change (1 + (S.wordLength χ : ℝ)) ^ j * ‖P x y χ‖ ≤ _
    rw [hP]
    exact hweight j x y χ
  refine ⟨M, p 0, hp.continuous_seminorm 0, ?_, ?_, ?_⟩
  · apply continuous_iff_continuousAt.mpr
    intro x
    apply (hq.tendsto_nhds _ _).mpr
    intro j ε hε
    have h₁ : Continuous (fun y : SchwartzBruhat K × SchwartzBruhat Λ ↦ p 0 (y.1 - x.1)) :=
      (hp.continuous_seminorm _).comp (continuous_fst.sub continuous_const)
    have h₂ : Continuous (fun y : SchwartzBruhat K × SchwartzBruhat Λ ↦ q j (y.2 - x.2)) :=
      (hq.continuous_seminorm _).comp (continuous_snd.sub continuous_const)
    have h₃ : Continuous (fun y : SchwartzBruhat K × SchwartzBruhat Λ ↦ q j y.2) :=
      (hq.continuous_seminorm _).comp continuous_snd
    have hsmall : Tendsto (fun y : SchwartzBruhat K × SchwartzBruhat Λ ↦
        p 0 (y.1 - x.1) * q j y.2 + p 0 x.1 * q j (y.2 - x.2)) (𝓝 x) (𝓝 0) := by
      simpa only [sub_self, map_zero, zero_mul, mul_zero, add_zero] using
        ((h₁.tendsto x).mul (h₃.tendsto x)).add ((h₂.tendsto x).const_mul (p 0 x.1))
    filter_upwards [hsmall.eventually (gt_mem_nhds hε)] with y hy
    apply lt_of_le_of_lt _ hy
    have heq : M y.1 y.2 - M x.1 x.2 = M (y.1 - x.1) y.2 + M x.1 (y.2 - x.2) := by
      simp only [map_sub, LinearMap.sub_apply]
      abel
    rw [heq]
    exact (map_add_le_add _ _ _).trans (add_le_add (hb j _ _) (hb j _ _))
  · intro x y χ
    exact (hP x y χ).trans (congrArg (· * y χ) (stageCharacterEval_apply K (χ : Γ) x))
  · intro r hr
    obtain ⟨s, C, _, hC⟩ := (withSeminorms_iff_finite_domination q hq.continuous_seminorm).mp hq r hr
    have hmon : Monotone q := by
      intro i j hij y
      apply (hqLUB i y).2
      rintro _ ⟨χ, rfl⟩
      refine (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (le_add_of_nonneg_right (Nat.cast_nonneg _)) hij)
        (norm_nonneg _)).trans ((hqLUB j y).1 (mem_range_self χ))
    let j := s.sup id
    have hj : s.sup q ≤ q j := Finset.sup_le fun i hi ↦ hmon (Finset.le_sup (f := id) hi)
    refine ⟨C • q j, (hq.continuous_seminorm j).const_smul C, fun x y ↦ ?_⟩
    have hle : r (M x y) ≤ (C : ℝ) * q j (M x y) :=
      (hC _).trans (mul_le_mul_of_nonneg_left (hj _) C.coe_nonneg)
    exact hle.trans ((mul_le_mul_of_nonneg_left (hb j x y) C.coe_nonneg).trans_eq (by
      change (C : ℝ) * (p 0 x * q j y) = p 0 x * ((C : ℝ) * q j y)
      ring))

section

private theorem inverse_square_bound_of_mul {ι : Type*} (y : ι → ℝ)
    (g f h : ι → ℝ) (hg : ∀ i, 0 ≤ g i) (hgf : ∀ i, h i ≤ g i * f i)
    (hdecay : ∀ N : ℕ, ∃ C : ℝ, ∀ i, (1 + |y i|) ^ N * g i ≤ C)
    {A d : ℝ} (hA : 0 ≤ A) (hpoly : ∀ i, f i ≤ A * (1 + |y i|) ^ d) :
    ∃ C : ℝ, ∀ i, h i ≤ C * (1 + (y i) ^ 2)⁻¹ := by
  obtain ⟨N, hN⟩ := exists_nat_ge (d + 2)
  obtain ⟨C, hC⟩ := hdecay N
  refine ⟨A * C, fun i ↦ ?_⟩
  let r := 1 + |y i|
  have hr : 1 ≤ r := by dsimp [r]; linarith [abs_nonneg (y i)]
  have hsq : 1 + (y i) ^ 2 ≤ r ^ (2 : ℕ) := by
    dsimp [r]
    nlinarith [abs_nonneg (y i), sq_abs (y i)]
  have hpow : r ^ (2 : ℕ) * r ^ d ≤ r ^ N := by
    rw [← Real.rpow_natCast r 2, ← Real.rpow_add (zero_lt_one.trans_le hr), ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hr (by push_cast; linarith)
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc
    _ ≤ (g i * (A * r ^ d)) * (1 + (y i) ^ 2) :=
      mul_le_mul_of_nonneg_right ((hgf i).trans (mul_le_mul_of_nonneg_left (hpoly i) (hg i)))
        (by positivity)
    _ ≤ (g i * (A * r ^ d)) * r ^ (2 : ℕ) :=
      mul_le_mul_of_nonneg_left hsq (mul_nonneg (hg i) (mul_nonneg hA (Real.rpow_nonneg
        (zero_le_one.trans hr) _)))
    _ = (A * g i) * (r ^ (2 : ℕ) * r ^ d) := by ring
    _ ≤ (A * g i) * r ^ N := mul_le_mul_of_nonneg_left hpow (mul_nonneg hA (hg i))
    _ = A * (r ^ N * g i) := by ring
    _ ≤ A * C := mul_le_mul_of_nonneg_left (hC i) hA

end

section

variable {A : Type*} [CommGroup A] [TopologicalSpace A]

private theorem RelativeSlowGrowthContour.product_decay
    {Λ : Subgroup A} {F H : ℂ → SchwartzBruhat Λ} {D : Set ℂ} {a b u v : ℝ} {T : ℤ → ℝ}
    (hf : RelativeSlowGrowthContour Λ F D a b u v T)
    (g : ℂ → ℝ) (hg : ∀ z, 0 ≤ g z)
    (hdecay : ∀ N : ℕ, ∃ C : ℝ, ∀ σ ∈ Icc u v, ∀ y : ℝ,
      (1 + |y|) ^ N * g (verticalPoint σ y) ≤ C)
    (hprod : ∀ p : Seminorm ℂ (SchwartzBruhat Λ), Continuous p →
      ∃ q : Seminorm ℂ (SchwartzBruhat Λ), Continuous q ∧ ∀ z, p (H z) ≤ g z * q (F z)) :
    ∀ p : Seminorm ℂ (SchwartzBruhat Λ), Continuous p →
      (∃ C : ℝ, ∀ k : ℤ, ∀ σ ∈ Icc u v,
        p (H (verticalPoint σ (T k))) ≤ C * (1 + (T k) ^ 2)⁻¹) ∧
      ∀ c ∈ ({u, v} : Set ℝ), ∃ C : ℝ, ∀ y : ℝ,
        p (H (verticalPoint c y)) ≤ C * (1 + y ^ 2)⁻¹ := by
  intro p hp
  obtain ⟨q, hq, hqprod⟩ := hprod p hp
  have hs (c : ℝ) (hc : c ∈ ({u, v} : Set ℝ)) : c ∈ Icc u v := by
    simp only [mem_insert_iff, mem_singleton_iff] at hc
    rcases hc with rfl | rfl
    · exact ⟨le_rfl, hf.ordered.le⟩
    · exact ⟨hf.ordered.le, le_rfl⟩
  constructor
  · obtain ⟨A, d, hA, _, hF⟩ := hf.horizontalBound q hq
    let pt (i : ℤ × Icc u v) := verticalPoint i.2 (T i.1)
    obtain ⟨C, hC⟩ := inverse_square_bound_of_mul (fun i : ℤ × Icc u v ↦ T i.1)
      (g ∘ pt) (q ∘ F ∘ pt) (p ∘ H ∘ pt) (fun i ↦ hg (pt i))
      (fun i ↦ hqprod (pt i))
      (fun N ↦ by
        obtain ⟨C, hC⟩ := hdecay N
        exact ⟨C, fun i ↦ hC i.2 i.2.property (T i.1)⟩)
      hA.le (fun i ↦ hF i.1 i.2
        ⟨hf.left_mem.trans_le i.2.property.1, i.2.property.2.trans_lt hf.right_mem⟩)
    exact ⟨C, fun k σ hσ ↦ hC (k, ⟨σ, hσ⟩)⟩
  · intro c hc
    obtain ⟨B, d, hB, _, hF⟩ := hf.verticalBound c hc q hq
    exact inverse_square_bound_of_mul id (g ∘ verticalPoint c) (q ∘ F ∘ verticalPoint c)
      (p ∘ H ∘ verticalPoint c) (fun y ↦ hg (verticalPoint c y))
      (fun y ↦ hqprod (verticalPoint c y))
      (fun N ↦ by
        obtain ⟨C, hC⟩ := hdecay N
        exact ⟨C, hC c (hs c hc)⟩)
      hB.le hF

end

private theorem stageValue_characterProduct {Λ K : Subgroup Γ}
    {M : SchwartzBruhat K →ₗ[ℂ] SchwartzBruhat Λ →ₗ[ℂ] SchwartzBruhat Λ}
    (hM : ∀ x y (χ : Λ), M x y χ = stageValue K x (χ : Γ) * y χ)
    (x : SchwartzBruhat K) (y : SchwartzBruhat Λ) (χ : Γ) :
    stageValue Λ (M x y) χ = stageValue K x χ * stageValue Λ y χ := by
  classical
  by_cases hχ : χ ∈ Λ
  · let ω : Λ := ⟨χ, hχ⟩
    change stageValue Λ (M x y) (ω : Γ) = stageValue K x (ω : Γ) * stageValue Λ y (ω : Γ)
    exact (Subtype.val_injective.extend_apply (fun ω : Λ ↦ M x y ω) _ ω).trans
      ((hM x y ω).trans (congrArg (stageValue K x (ω : Γ) * ·)
        (Subtype.val_injective.extend_apply (fun ω : Λ ↦ y ω) _ ω).symm))
  · have hn : ¬ ∃ ω : Λ, (ω : Γ) = χ := fun ⟨ω, hω⟩ ↦ hχ (hω ▸ ω.property)
    have h₁ : stageValue Λ (M x y) χ = 0 :=
      Function.extend_apply' (fun ω : Λ ↦ M x y ω) (fun _ ↦ (0 : ℂ)) χ hn
    have h₂ : stageValue Λ y χ = 0 :=
      Function.extend_apply' (fun ω : Λ ↦ y ω) (fun _ ↦ (0 : ℂ)) χ hn
    rw [h₁, h₂, mul_zero]

private theorem stageValue_smul {Λ : Subgroup Γ} (x : SchwartzBruhat Λ) (c : ℂ) (χ : Γ) :
    stageValue Λ (c • x) χ = c * stageValue Λ x χ := by
  simp only [← stageCharacterEval_apply, map_smul, smul_eq_mul]

private theorem HasVectorLaurentSeriesAt.complexResidue {f : ℂ → ℂ} {z : ℂ} {a : ℤ → ℂ}
    (ha : HasVectorLaurentSeriesAt f z a) : complexResidue f z = a (-1) := by
  classical
  let term (N : ℤ) (j : ℕ) (w : ℂ) := (w - z) ^ (N + (j : ℤ)) • a (N + (j : ℤ))
  have htwoPiI : twoPiI ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  obtain ⟨N, r, hr, hzero, hconv⟩ := ha
  refine (tendsto_const_nhds.congr' ?_).limUnder_eq
  filter_upwards [Ioo_mem_nhdsGT hr] with R hR
  have hne (w : ℂ) (hw : w ∈ Metric.sphere z R) : w - z ≠ 0 :=
    sub_ne_zero.mpr (Metric.ne_of_mem_sphere hw hR.1.ne')
  have hsub : Metric.sphere z R ⊆ Metric.ball z r \ {z} := by
    intro w hw
    exact ⟨Metric.mem_ball.mpr ((Metric.mem_sphere.mp hw).trans_lt hR.2),
      sub_ne_zero.mp (hne w hw)⟩
  have hterm (j : ℕ) : ContinuousOn (term N j) (Metric.sphere z R) :=
    ((continuousOn_id.sub continuousOn_const).zpow₀ _ fun w hw ↦ Or.inl (hne w hw)).smul
      continuousOn_const
  have unif := hconv _ hsub (isCompact_sphere z R)
  rw [IsUniformAddGroup.rightUniformSpace_eq (G := ℂ)] at unif
  have hlim := unif.tendsto_circleIntegral_of_continuousOn hR.1.le
    (Eventually.of_forall fun n ↦ continuousOn_finsetSum _ fun j _ ↦ hterm j)
  have htermInt (j : ℕ) : circleIntegral (term N j) z R =
      if N + (j : ℤ) = -1 then twoPiI * a (-1) else 0 := by
    dsimp only [term]
    rw [circleIntegral.integral_smul_const]
    split_ifs with hj
    · rw [hj]
      simp only [zpow_neg_one, circleIntegral.integral_sub_center_inv z hR.1.ne', smul_eq_mul]
    · rw [circleIntegral.integral_sub_zpow_of_ne hj, zero_smul]
  have hsum : ∀ᶠ n : ℕ in atTop, circleIntegral (fun w ↦ ∑ j ∈ Finset.range n, term N j w)
      z R = twoPiI * a (-1) := by
    filter_upwards [eventually_gt_atTop (-1 - N).toNat] with n hn
    rw [circleIntegral.integral_fun_sum fun j _ ↦ (hterm j).circleIntegrable hR.1.le]
    simp only [htermInt]
    by_cases hN : N ≤ -1
    · have hj : N + ((-1 - N).toNat : ℤ) = -1 := by omega
      rw [Finset.sum_eq_single_of_mem _ (Finset.mem_range.mpr hn), ite_eq_left hj]
      intro j _ hne'
      exact ite_eq_right (by omega)
    · have hj (j : ℕ) : N + (j : ℤ) ≠ -1 := by omega
      simp [hj, hzero _ (lt_of_not_ge hN)]
  rw [tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hsum.mono fun _ h ↦ h.symm)),
    mul_comm, mul_div_cancel_right₀ _ htwoPiI]

section

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [ContinuousSMul ℂ E] [PolynormableSpace ℂ E] [T2Space E] [CompleteSpace E]

/-- Integrate over compact intervals first and use seminorm integrability to pass to the limit. -/
private theorem pettisIntegrable_of_continuous_seminorm_integrable {K : ℝ → E}
    (hK : Continuous K)
    (hInt : ∀ p : Seminorm ℂ E, Continuous p → Integrable (fun y ↦ p (K y))) :
    PettisIntegrable (.positive volume) K := by
  have hi (φ : StrongDual ℂ E) : Integrable (fun y ↦ φ (K y)) :=
    (integrable_norm_iff (φ.continuous.comp hK).aestronglyMeasurable).mp
      (hInt ((normSeminorm ℂ ℂ).comp φ.toLinearMap) (continuous_norm.comp φ.continuous))
  let S (n : ℕ) : Set ℝ := Icc (-(n : ℝ)) n
  have hS (n : ℕ) : IsCompact (S n) := isCompact_Icc
  have hmono : Monotone S := fun _ _ h ↦
    Icc_subset_Icc (neg_le_neg (Nat.cast_le.mpr h)) (Nat.cast_le.mpr h)
  have hunion : ⋃ n, S n = univ := by
    apply eq_univ_of_forall
    intro y
    obtain ⟨n, hn⟩ := exists_nat_ge |y|
    exact mem_iUnion.mpr ⟨n, abs_le.mp hn⟩
  have hsegments (n : ℕ) : ∃ a : E, ∀ φ : StrongDual ℂ E,
      φ a = ∫ y in S n, φ (K y) := by
    let μ := volume.restrict (S n)
    have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (hS n).measure_lt_top.ne
    have : ContinuousSMul ℝ E := IsScalarTower.continuousSMul ℂ
    have : LocallyConvexSpace ℝ E := (PolynormableSpace.withSeminorms ℂ E).toLocallyConvexSpace
    let C := closure (convexHull ℝ (insert 0 (K '' S n)))
    have hC : IsCompact C := isCompact_closure_of_totallyBounded_quasiComplete (𝕜 := ℂ)
      (((hS n).image hK).insert 0).totallyBounded.convexHull
    have hμ : ∀ᵐ y ∂μ, y ∈ S n := ae_restrict_mem (hS n).measurableSet
    obtain ⟨a, _, ha⟩ := exists_hasPettisIntegral_mem_smul_of_isCompact_convex μ
      (fun φ ↦ (hi φ).integrableOn) hC (convex_convexHull ..).closure
      (subset_closure (subset_convexHull _ _ (mem_insert _ _)))
      (hμ.mono fun y hy ↦ subset_closure (subset_convexHull _ _
        (mem_insert_of_mem _ (mem_image_of_mem K hy))))
    exact ⟨a, fun φ ↦ LinearMap.congr_fun ha.choose_spec φ⟩
  choose J hJ using hsegments
  have hcauchy : CauchySeq J := by
    apply (PolynormableSpace.hasBasis_zero_ball ℂ E).uniformity_of_nhds_zero_swapped.cauchySeq_iff'.mpr
    intro p hp
    have htail : Tendsto (fun n ↦ ∫ y in (S n)ᶜ, p (K y)) atTop (𝓝 0) := by
      simpa only [← compl_iUnion, hunion, compl_univ, setIntegral_empty] using
        tendsto_setIntegral_of_antitone (fun n ↦ (hS n).measurableSet.compl)
          (fun _ _ h ↦ compl_subset_compl.mpr (hmono h)) ⟨0, (hInt p hp).integrableOn⟩
    obtain ⟨r, hr⟩ := eventually_atTop.mp (htail.eventually (gt_mem_nhds zero_lt_one))
    refine ⟨r, fun n hn ↦ p.mem_ball_zero.mpr ?_⟩
    change p (J n - J r) < 1
    obtain ⟨φ, hφ, heq⟩ := exists_dual_norm_eq_seminorm p hp (J n - J r)
    rw [← heq, map_sub, hJ n φ, hJ r φ,
      ← setIntegral_sdiff (hS r).measurableSet (hi φ).integrableOn (hmono hn)]
    apply ((norm_integral_le_integral_norm _).trans ?_).trans_lt (hr r le_rfl)
    exact (integral_mono ((hi φ).norm.integrableOn) ((hInt p hp).integrableOn)
      (fun y ↦ hφ (K y))).trans
      (setIntegral_mono_set (hInt p hp).integrableOn
        (Eventually.of_forall fun y ↦ apply_nonneg p (K y))
        (Eventually.of_forall fun _ hy ↦ hy.2))
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨a, hi, LinearMap.ext fun φ ↦ ?_⟩
  change φ a = ∫ y, φ (K y)
  have hlim := tendsto_setIntegral_of_monotone (fun n ↦ (hS n).measurableSet) hmono
    (hi φ).integrableOn
  rw [hunion, setIntegral_univ] at hlim
  exact tendsto_nhds_unique ((φ.continuous.tendsto a).comp ha)
    (hlim.congr fun n ↦ (hJ n φ).symm)

end

section

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℂ E] [PolynormableSpace ℂ E] [T2Space E]
  [@QuasiCompleteSpace ℂ E _ (IsTopologicalAddGroup.rightUniformSpace E) _ _]

/-- Test each error in a functional attaining the chosen seminorm and use the scalar
rectangle identity and seminorm bounds for its four edges. -/
private theorem tendsto_rectangleResidueSum_vector {H : ℂ → E} {D : Set ℂ}
    {a b u v : ℝ} {T : ℤ → ℝ} (hH : IsVectorMeromorphicOn H (openStrip a b) D)
    (hu : a < u) (huv : u < v) (hv : v < b) (hT : SlowGrowthHeights T)
    (S : ℕ → Finset ℂ) (R : ℂ → E) (J : ℝ → E)
    (hInside : ∀ (k : ℕ) z, z ∈ S k → z ∈ D ∧ z ∈ Ioo u v ×ℂ Ioo (T (-(k : ℤ))) (T (k : ℤ)))
    (hOutside : ∀ (k : ℕ) z, z ∈ Icc u v ×ℂ Icc (T (-(k : ℤ))) (T (k : ℤ)) → z ∉ S k → z ∉ D)
    (hR : ∀ z ∈ D, ∀ φ : StrongDual ℂ E, φ (R z) = complexResidue (φ ∘ H) z)
    (hJ : ∀ c ∈ ({u, v} : Set ℝ),
      HasPettisIntegral (.positive volume) (fun y ↦ Complex.I • H (verticalPoint c y)) (J c))
    (hInt : ∀ c ∈ ({u, v} : Set ℝ), ∀ p : Seminorm ℂ E, Continuous p →
      Integrable (fun y ↦ p (H (verticalPoint c y))))
    (hHor : ∀ p : Seminorm ℂ E, Continuous p → ∃ C : ℝ, ∀ j : ℤ, ∀ x ∈ Icc u v,
      p (H (verticalPoint x (T j))) ≤ C * (1 + (T j) ^ 2)⁻¹) :
    Tendsto (fun k ↦ ∑ z ∈ S k, R z) atTop (𝓝 (twoPiI⁻¹ • (J v - J u))) := by
  let lo (k : ℕ) := T (-(k : ℤ))
  let hi (k : ℕ) := T (k : ℤ)
  let sums (k : ℕ) := ∑ z ∈ S k, R z
  have hlo : Tendsto lo atTop atBot :=
    hT.atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
  have hhi : Tendsto hi atTop atTop := hT.atTop.comp tendsto_natCast_atTop_atTop
  have hlt : ∀ᶠ k : ℕ in atTop, lo k < hi k := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
    have hk' : (0 : ℤ) < (k : ℤ) := by exact_mod_cast hk
    exact hT.strictMono ((neg_neg_of_pos hk').trans hk')
  have htwoPiI : twoPiI ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  suffices hlim : Tendsto (fun k ↦ twoPiI • sums k) atTop (𝓝 (J v - J u)) by
    simpa only [inv_smul_smul₀ htwoPiI, sums] using hlim.const_smul (twoPiI⁻¹)
  rw [← tendsto_sub_nhds_zero_iff]
  apply (PolynormableSpace.hasBasis_zero_ball ℂ E).tendsto_right_iff.mpr
  intro p hp
  obtain ⟨C, hC⟩ := hHor p hp
  let head (t : ℝ) := (v - u) * (C * (1 + t ^ 2)⁻¹)
  let normTrace (c y : ℝ) := p (H (verticalPoint c y))
  let tail (c : ℝ) (k : ℕ) := ∫ y in (Ioc (lo k) (hi k))ᶜ, normTrace c y
  have hhead {t : ℕ → ℝ} (ht : Tendsto (fun k ↦ |t k|) atTop atTop) :
      Tendsto (fun k ↦ head (t k)) atTop (𝓝 0) := by
    have htSq := (tendsto_pow_atTop (α := ℝ) (n := 2) (by decide)).comp ht
    have hinv := tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ (1 : ℝ) htSq)
    simpa only [Function.comp_def, sq_abs, mul_zero, head] using
      (hinv.const_mul C).const_mul (v - u)
  have htail (c : ℝ) (hc : c ∈ ({u, v} : Set ℝ)) : Tendsto (tail c) atTop (𝓝 0) := by
    have hpc := hInt c hc p hp
    have := (intervalIntegral_tendsto_integral hpc hlo hhi).const_sub (∫ y, normTrace c y)
    rw [sub_self] at this
    refine this.congr' ?_
    filter_upwards [hlt] with k hk
    rw [intervalIntegral.integral_of_le hk.le]
    exact (setIntegral_compl measurableSet_Ioc hpc).symm
  let errorBound (k : ℕ) := (head (lo k) + head (hi k)) + (tail v k + tail u k)
  have hbound : Tendsto errorBound atTop (𝓝 0) := by
    have hneg := hhead (tendsto_abs_atBot_atTop.comp hlo)
    have hpos := hhead (tendsto_abs_atTop_atTop.comp hhi)
    simpa only [add_zero] using (hneg.add hpos).add (htail v (by simp) |>.add (htail u (by simp)))
  filter_upwards [hlt, hbound.eventually (gt_mem_nhds zero_lt_one)] with k hk heb
  apply p.mem_ball_zero.mpr
  obtain ⟨φ, hφ, heq⟩ := exists_dual_norm_eq_seminorm p hp (twoPiI • sums k - (J v - J u))
  let g := φ ∘ H
  have horBound (j : ℤ) : ‖∫ x in u..v, g (verticalPoint x (T j))‖ ≤ head (T j) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := u) (b := v)
      (C := C * (1 + (T j) ^ 2)⁻¹) (f := fun x ↦ g (verticalPoint x (T j))) (fun x hx ↦
        (hφ _).trans (hC j x (Ioc_subset_Icc_self (by simpa [uIoc_of_le huv.le] using hx))))
    simpa only [head, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr huv.le), mul_comm _ (v - u)]
      using h
  let vert (c : ℝ) := Complex.I * (∫ y in lo k..hi k, g (verticalPoint c y))
  have vertBound (c : ℝ) (hc : c ∈ ({u, v} : Set ℝ)) : ‖vert c - φ (J c)‖ ≤ tail c k := by
    have hpc := hInt c hc p hp
    have hφc := (hJ c hc).choose φ
    change Integrable (fun y ↦ φ (Complex.I • H (verticalPoint c y))) at hφc
    have hgi : Integrable (fun y ↦ g (verticalPoint c y)) := by
      apply (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr Complex.I_ne_zero) _).mp
      simpa only [g, Function.comp_def, map_smul, smul_eq_mul] using hφc
    have hJc := LinearMap.congr_fun (hJ c hc).choose_spec φ
    change φ (J c) = ∫ y, φ (Complex.I • H (verticalPoint c y)) at hJc
    simp only [map_smul, smul_eq_mul, integral_const_mul] at hJc
    change φ (J c) = Complex.I * ∫ y, g (verticalPoint c y) at hJc
    change ‖Complex.I * (∫ y in lo k..hi k, g (verticalPoint c y)) - φ (J c)‖ ≤ tail c k
    rw [hJc, ← mul_sub, norm_mul, Complex.norm_I, one_mul,
      intervalIntegral.integral_of_le hk.le, norm_sub_rev, ← setIntegral_compl measurableSet_Ioc hgi]
    exact (norm_integral_le_integral_norm _).trans
      (integral_mono hgi.norm.integrableOn hpc.integrableOn (fun y ↦ hφ _))
  have hmer := hH.postcomp φ
  have hclosed {z : ℂ} (hz : z ∈ Icc u v ×ℂ Icc (lo k) (hi k)) : z ∈ openStrip a b :=
    ⟨hu.trans_le hz.1.1, hz.1.2.trans_lt hv⟩
  have hrect := rectangleIntegral_eq_sum_complexResidue (g := g) huv hk (S k)
    (fun z hz ↦ hmer.scalar_meromorphicOn z (hclosed hz)) (fun z hz ↦ (hInside k z hz).2)
    (fun z hz hzS ↦ (hmer.2.2.2.1.analyticAt
      (hmer.2.2.1.mem_nhds ⟨hclosed hz, hOutside k z hz hzS⟩)).meromorphicOrderAt_nonneg)
  have hsum : φ (twoPiI • sums k) = twoPiI * ∑ z ∈ S k, complexResidue g z := by
    rw [map_smul, smul_eq_mul]
    congr 1
    change φ (∑ z ∈ S k, R z) = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun z hz ↦ hR z (hInside k z hz).1 φ
  let A := ∫ x in u..v, g (verticalPoint x (lo k))
  let B := ∫ x in u..v, g (verticalPoint x (hi k))
  have he : φ (twoPiI • sums k - (J v - J u)) =
      (A - B) + ((vert v - φ (J v)) - (vert u - φ (J u))) := by
    rw [map_sub, map_sub, hsum, ← hrect]
    change A - B + vert v - vert u - (φ (J v) - φ (J u)) = _
    abel
  calc
    p (twoPiI • sums k - (J v - J u)) = ‖φ (twoPiI • sums k - (J v - J u))‖ := heq.symm
    _ ≤ (‖A‖ + ‖B‖) + (‖vert v - φ (J v)‖ + ‖vert u - φ (J u)‖) := by
      rw [he]
      exact (norm_add_le ..).trans (add_le_add (norm_sub_le ..) (norm_sub_le ..))
    _ ≤ errorBound k := add_le_add (add_le_add (horBound _) (horBound _))
      (add_le_add (vertBound v (by simp)) (vertBound u (by simp)))
    _ < 1 := heb

end

/-- Paper: Theorem B.3.3.2, p. 741. For a scalar or completed tensor multiplier,
the product has seminorm-absolutely convergent upward Pettis integrals in one
character stage. Its residues in the selected rectangles converge there to their
normalized difference, also after zero extension into the full character space.
This applies to every realization witnessing `HasRelativeSlowGrowthNearPoles`.
Evaluation preserves both integrals, each residue, and the limit.
Deviation: The holomorphic tensor uses the character-first factor order of
`relativeCauchyTensorValue` in §B.2.3. -/
theorem relativeAsymptoticResidue (hm : IsModulation m) (hsurj : Function.Surjective m)
    {Λ : Subgroup Γ} {F : ℂ → SchwartzBruhat Λ} {D : Set ℂ} {a b a' b' u v : ℝ} {T : ℤ → ℝ}
    (hf : RelativeSlowGrowthContour Λ F D a b u v T) (ha : a' < a) (hb : b < b')
    (φ : ℂ → Γ → ℂ)
    (_hφ : (∃ ψ : ℂ → ℂ, UniformlySchwartzOnStrip ψ a' b' ∧
          ∀ z ∈ openStrip a' b', ∀ χ, φ z χ = ψ z) ∨
      ∃ Φ : Completion (InductiveTensor (SchwartzBruhat Γ) (SchwartzBergman (Ioo a' b'))),
        ∀ z ∈ openStrip a' b', ∀ χ, φ z χ = relativeCauchyTensorValue m hm hsurj
          (Ioo a' b') isOpen_Ioo ordConnected_Ioo
          (Set.nonempty_Ioo.mpr ((ha.trans hf.left_mem).trans (hf.ordered.trans (hf.right_mem.trans hb))))
          Φ z χ) :
    let product (χ : Γ) (z : ℂ) := φ z χ * stageValue Λ (F z) χ
    let poles (k : ℕ) := {ρ ∈ D | ρ.re ∈ Ioo u v ∧ ρ.im ∈ Ioo (T (-(k : ℤ))) (T (k : ℤ))}
    ∃ (L : Subgroup Γ) (hL : L.FG) (_ : Λ ≤ L) (H : ℂ → SchwartzBruhat L)
      (J : ℝ → SchwartzBruhat L) (R : ℂ → SchwartzBruhat L) (hfin : ∀ k, (poles k).Finite),
      let extendL := (exists_characterStage_zeroExtension m hm hsurj L hL).choose
      let sums (k : ℕ) := ∑ ρ ∈ (hfin k).toFinset, R ρ
      let limitValue := twoPiI⁻¹ • (J v - J u)
      (∀ z ∈ openStrip a b \ D, ∀ χ, stageValue L (H z) χ = product χ z) ∧
      IsVectorMeromorphicOn H (openStrip a b) D ∧
      (∀ ρ ∈ D, ∃ c : ℤ → SchwartzBruhat L, HasVectorLaurentSeriesAt H ρ c ∧ R ρ = c (-1)) ∧
      (∀ c ∈ ({u, v} : Set ℝ),
        HasPettisIntegral (.positive volume) (fun y : ℝ ↦ Complex.I • H (verticalPoint c y)) (J c) ∧
        ∀ p : Seminorm ℂ (SchwartzBruhat L), Continuous p →
          Integrable (fun y : ℝ ↦ p (H (verticalPoint c y)))) ∧
      Tendsto sums atTop (𝓝 limitValue) ∧
      Tendsto (fun k ↦ extendL (sums k)) atTop (𝓝 (extendL limitValue)) ∧
      ∀ χ : Γ,
        (∀ c ∈ ({u, v} : Set ℝ), Complex.VerticalIntegrable (product χ) c ∧
          stageValue L (J c) χ = verticalLineIntegral (product χ) c) ∧
        (∀ ρ ∈ D, stageValue L (R ρ) χ = complexResidue (product χ) ρ) ∧
        Tendsto (fun k ↦ ∑ ρ ∈ (hfin k).toFinset, complexResidue (product χ) ρ) atTop
          (𝓝 ((verticalLineIntegral (product χ) v - verticalLineIntegral (product χ) u) / twoPiI)) := by
  classical
  intro product poles
  let : CompactSpace m.toMonoidHom.ker := isCompact_iff_compactSpace.mp hm.isCompact_ker
  let : SecondCountableTopology Γ := secondCountableTopology_characterGroup m hm
  let : T2Space (SchwartzBruhat Λ) := schwartzBruhat_t2_of_stages
  let : CompleteSpace (SchwartzBruhat Λ) := schwartzBruhat_complete
  let := schwartzBruhat_quasiComplete_rightUniformSpace (A := Λ)
  let Ω := openStrip a b
  let Ω' := openStrip a' b'
  have hsub : Ω ⊆ Ω' := preimage_mono (Ioo_subset_Ioo ha.le hb.le)
  have hu' := ha.trans hf.left_mem
  have hv' := hf.right_mem.trans hb
  have huv := hf.ordered
  have hsub' : Icc u v ⊆ Ioo a' b' := fun _ h ↦ ⟨hu'.trans_le h.1, h.2.trans_lt hv'⟩
  have hprod : ∃ H : ℂ → SchwartzBruhat Λ,
      (∀ z ∈ Ω \ D, ∀ χ, stageValue Λ (H z) χ = product χ z) ∧
      IsVectorMeromorphicOn H Ω D ∧
      ∀ p : Seminorm ℂ (SchwartzBruhat Λ), Continuous p →
        (∃ C : ℝ, ∀ k : ℤ, ∀ σ ∈ Icc u v,
          p (H (verticalPoint σ (T k))) ≤ C * (1 + (T k) ^ 2)⁻¹) ∧
        ∀ c ∈ ({u, v} : Set ℝ), ∃ C : ℝ, ∀ y : ℝ,
          p (H (verticalPoint c y)) ≤ C * (1 + y ^ 2)⁻¹ := by
    rcases _hφ with ⟨ψ, hψ, heψ⟩ | ⟨Φ, hΦ⟩
    · let H (z : ℂ) := ψ z • F z
      refine ⟨H, ?_, meromorphicOn_bilinear (LinearMap.lsmul ℂ (SchwartzBruhat Λ))
        continuous_smul stripOpen hsub hψ.2.1 hf.meromorphic, ?_⟩
      · intro z hz χ
        exact (stageValue_smul m (F z) (ψ z) χ).trans (congrArg (· * stageValue Λ (F z) χ)
          (heψ z (hsub hz.1) χ).symm)
      · apply hf.product_decay (fun z ↦ ‖ψ z‖) (fun _ ↦ norm_nonneg _) ?_
          (fun p hp ↦ ⟨p, hp, fun z ↦ (map_smul_eq_mul p (ψ z) (F z)).le⟩)
        intro N
        simpa only [iteratedDeriv_zero] using hψ.verticalTrace_deriv_bound hu' huv.le hv' N 0
    · let hne := Set.nonempty_Ioo.mpr (hu'.trans (huv.trans hv'))
      obtain ⟨K, hK, Ψ, hΨ, hDecay, hval⟩ :=
        exists_relativeCauchy_characterStage m hm hsurj (Ioo a' b') isOpen_Ioo ordConnected_Ioo hne Φ
      obtain ⟨M, q₀, hq₀, hM, hMval, hP⟩ := exists_characterStage_product m hm hf.fg hK
      let H (z : ℂ) := M (Ψ z) (F z)
      refine ⟨H, ?_, meromorphicOn_bilinear M hM stripOpen hsub hΨ hf.meromorphic, ?_⟩
      · intro z hz χ
        have hz' := hsub hz.1
        refine (stageValue_characterProduct m hMval (Ψ z) (F z) χ).trans
          (congrArg (· * stageValue Λ (F z) χ) ?_)
        by_cases hχ : χ ∈ K
        · let ω : K := ⟨χ, hχ⟩
          exact (Subtype.val_injective.extend_apply (fun ω : K ↦ Ψ z ω) _ ω).trans
            (((hval z hz').1 ω).trans (hΦ z hz' χ).symm)
        · have hn : ¬ ∃ ω : K, (ω : Γ) = χ := fun ⟨ω, hω⟩ ↦ hχ (hω ▸ ω.property)
          exact (Function.extend_apply' (fun ω : K ↦ Ψ z ω) (fun _ ↦ (0 : ℂ)) χ hn).trans
            (((hval z hz').2 χ hχ).symm.trans (hΦ z hz' χ).symm)
      · exact hf.product_decay (q₀ ∘ Ψ) (fun _ ↦ apply_nonneg q₀ _)
          (hDecay u v huv.le hsub' q₀ hq₀) (fun p hp ↦
            let ⟨q, hq, he⟩ := hP p hp
            ⟨q, hq, fun z ↦ he (Ψ z) (F z)⟩)
  obtain ⟨H, hHval, hH, hDecay⟩ := hprod
  have hside (c : ℝ) (hc : c ∈ ({u, v} : Set ℝ)) : c ∈ Icc u v := by
    simp only [mem_insert_iff, mem_singleton_iff] at hc
    rcases hc with rfl | rfl
    · exact ⟨le_rfl, huv.le⟩
    · exact ⟨huv.le, le_rfl⟩
  have hline (c : ℝ) (hc : c ∈ ({u, v} : Set ℝ)) (y : ℝ) : verticalPoint c y ∈ Ω \ D :=
    ⟨by simpa [Ω] using (show c ∈ Ioo a b from ⟨hf.left_mem.trans_le (hside c hc).1,
      (hside c hc).2.trans_lt hf.right_mem⟩), hf.vertical c hc y⟩
  have hCont (c : ℝ) (hc : c ∈ ({u, v} : Set ℝ)) : Continuous (fun y ↦ H (verticalPoint c y)) :=
    hH.2.2.2.1.continuousOn.comp_continuous (by fun_prop) (hline c hc)
  have hInt (c : ℝ) (hc : c ∈ ({u, v} : Set ℝ)) (p : Seminorm ℂ (SchwartzBruhat Λ))
      (hp : Continuous p) : Integrable (fun y ↦ p (H (verticalPoint c y))) := by
    obtain ⟨C, hC⟩ := (hDecay p hp).2 c hc
    exact (integrable_inv_one_add_sq.const_mul C).mono_nonneg
      (hp.comp (hCont c hc)).aestronglyMeasurable (Eventually.of_forall fun _ ↦ apply_nonneg p _)
      (Eventually.of_forall hC)
  have hJex (c : ℝ) (hc : c ∈ ({u, v} : Set ℝ)) :
      PettisIntegrable (.positive volume) (fun y : ℝ ↦ Complex.I • H (verticalPoint c y)) := by
    apply pettisIntegrable_of_continuous_seminorm_integrable ((hCont c hc).const_smul Complex.I)
    intro p hp
    simpa only [Pi.smul_apply, map_smul_eq_mul, Complex.norm_I, one_mul] using hInt c hc p hp
  choose! J hJ using hJex
  let R (z : ℂ) : SchwartzBruhat Λ :=
    if hz : z ∈ Ω then vectorLaurentCoeff (hH.existsUnique_laurentSeries stripOpen hz).exists (-1)
    else 0
  have hR (z : ℂ) (hz : z ∈ D) :
      ∃ c : ℤ → SchwartzBruhat Λ, HasVectorLaurentSeriesAt H z c ∧ R z = c (-1) := by
    obtain ⟨c, hc⟩ := (hH.existsUnique_laurentSeries stripOpen (hH.1 hz)).exists
    refine ⟨c, hc, ?_⟩
    dsimp only [R]
    rw [dite_eq_left (hH.1 hz), vectorLaurentCoeff_eq hc]
  have hR_eval (z : ℂ) (hz : z ∈ D) (φ : StrongDual ℂ (SchwartzBruhat Λ)) :
      φ (R z) = complexResidue (φ ∘ H) z := by
    obtain ⟨c, hc, h⟩ := hR z hz
    exact (congrArg φ h).trans (hc.mapCLM φ).complexResidue.symm
  have hfin (k : ℕ) : (poles k).Finite := by
    let K := Icc u v ×ℂ Icc (T (-(k : ℤ))) (T (k : ℤ))
    have hK : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
    have hKsub : K ⊆ Ω := fun _ hz ↦
      ⟨hf.left_mem.trans_le hz.1.1, hz.1.2.trans_lt hf.right_mem⟩
    apply ((hK.inter_right hH.2.2.1.isClosed_compl).finite
      (hH.2.1.mono fun z hz ↦ by_contra fun hn ↦ hz.2 ⟨hKsub hz.1, hn⟩)).subset
    intro z hz
    exact ⟨⟨Ioo_subset_Icc_self hz.2.1, Ioo_subset_Icc_self hz.2.2⟩, fun h ↦ h.2 hz.1⟩
  have hins (k : ℕ) (z : ℂ) (hz : z ∈ (hfin k).toFinset) :
      z ∈ D ∧ z ∈ Ioo u v ×ℂ Ioo (T (-(k : ℤ))) (T (k : ℤ)) :=
    (hfin k).mem_toFinset.mp hz
  have hout (k : ℕ) (z : ℂ) (hz : z ∈ Icc u v ×ℂ Icc (T (-(k : ℤ))) (T (k : ℤ)))
      (hzS : z ∉ (hfin k).toFinset) : z ∉ D := by
    intro hzD
    have hvrt (c : ℝ) (hc : c ∈ ({u, v} : Set ℝ)) (hre : z.re = c) : False :=
      hf.vertical c hc z.im (by simpa only [← hre, Complex.re_add_im] using hzD)
    have hhor (j : ℤ) (him : z.im = T j) : False := by
      obtain ⟨δ, hδ, hd⟩ := hf.horizontal j
      refine Set.disjoint_left.mp hd hzD ⟨hH.1 hzD, ?_⟩
      change T j - δ < z.im ∧ z.im < T j + δ
      rw [him]
      exact ⟨sub_lt_self _ hδ, lt_add_of_pos_right _ hδ⟩
    exact hzS ((hfin k).mem_toFinset.mpr ⟨hzD,
      ⟨lt_of_le_of_ne hz.1.1 (fun h ↦ hvrt u (by simp) h.symm),
        lt_of_le_of_ne hz.1.2 (fun h ↦ hvrt v (by simp) h)⟩,
      ⟨lt_of_le_of_ne hz.2.1 (fun h ↦ hhor (-(k : ℤ)) h.symm),
        lt_of_le_of_ne hz.2.2 (fun h ↦ hhor (k : ℤ) h)⟩⟩)
  have hlim := tendsto_rectangleResidueSum_vector hH hf.left_mem huv hf.right_mem hf.heights
    (fun k ↦ (hfin k).toFinset) R J hins hout hR_eval hJ hInt (fun p hp ↦ (hDecay p hp).1)
  let extend := (exists_characterStage_zeroExtension m hm hsurj Λ hf.fg).choose
  refine ⟨Λ, hf.fg, le_rfl, H, J, R, hfin, hHval, hH, hR,
    fun c hc ↦ ⟨hJ c hc, hInt c hc⟩, hlim, (extend.continuous.tendsto _).comp hlim, ?_⟩
  intro χ
  let L := stageCharacterEval Λ χ
  have hEq (z : ℂ) (hz : z ∈ Ω \ D) : L (H z) = product χ z :=
    (stageCharacterEval_apply Λ χ _).trans (hHval z hz χ)
  have hVert (c : ℝ) (hc : c ∈ ({u, v} : Set ℝ)) :
      Complex.VerticalIntegrable (product χ) c ∧ L (J c) = verticalLineIntegral (product χ) c := by
    have he (y : ℝ) : L (H (verticalPoint c y)) = product χ (verticalPoint c y) := hEq _ (hline c hc y)
    have hi := (hJ c hc).choose L
    change Integrable (fun y ↦ L (Complex.I • H (verticalPoint c y))) at hi
    simp only [map_smul, smul_eq_mul, he] at hi
    refine ⟨?_, ?_⟩
    · exact (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr Complex.I_ne_zero) _).mp hi
    · have heval := LinearMap.congr_fun (hJ c hc).choose_spec L
      change L (J c) = ∫ y, L (Complex.I • H (verticalPoint c y)) at heval
      simpa only [map_smul, smul_eq_mul, he, integral_const_mul, verticalLineIntegral] using heval
  have hRes (z : ℂ) (hz : z ∈ D) : L (R z) = complexResidue (product χ) z := by
    obtain ⟨_, r, _, hr, hsub, _, _⟩ := hH.2.2.2.2 z hz
    refine (hR_eval z hz L).trans (complexResidue_congr ?_)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds z hr),
      self_mem_nhdsWithin (s := {z}ᶜ)] with w hw hwz
    exact hEq w (hsub ⟨hw, hwz⟩)
  refine ⟨fun c hc ↦ ⟨(hVert c hc).1,
    (stageCharacterEval_apply Λ χ _).symm.trans (hVert c hc).2⟩,
    fun z hz ↦ (stageCharacterEval_apply Λ χ _).symm.trans (hRes z hz), ?_⟩
  have hlimit := (L.continuous.tendsto _).comp hlim
  have helim : L (twoPiI⁻¹ • (J v - J u)) =
      (verticalLineIntegral (product χ) v - verticalLineIntegral (product χ) u) / twoPiI := by
    rw [map_smul, map_sub, (hVert v (by simp)).2, (hVert u (by simp)).2, smul_eq_mul,
      div_eq_inv_mul]
  rw [helim] at hlimit
  apply hlimit.congr
  intro k
  change L (∑ z ∈ (hfin k).toFinset, R z) = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun z hz ↦ hRes z (hins k z hz).1

end RelativeResidue

end RiemannMasullo
