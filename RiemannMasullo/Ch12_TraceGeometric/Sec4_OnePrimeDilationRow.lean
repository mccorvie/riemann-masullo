module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # Centered dilation rows for the one-prime lower cutoff -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped Interval SchwartzMap

namespace RiemannMasullo

/-- Paper: Theorem 12.4.1.1, Step III, p. 517. In the normalized one-prime
frequency cell, remove the mean of the dilated profile in the cell variable.
Deviation: This is the rational real-coordinate description of the centered
row in the one-prime model. -/
def onePrimeDilationRow (p : ℝ) (g : 𝓢(ℝ, ℂ)) (v t : ℝ) : ℂ :=
  g (v * t) - (1 - p⁻¹)⁻¹ • ∫ y in p⁻¹..1, g (v * y)

private theorem onePrimeDilationRow_contDiff (p : ℝ) (g : 𝓢(ℝ, ℂ)) (v : ℝ) :
    ContDiff ℝ 1 (onePrimeDilationRow p g v) := by
  unfold onePrimeDilationRow
  have hv : ContDiff ℝ 1 (fun t : ℝ ↦ v * t) := contDiff_const.mul contDiff_id
  exact ((g.smooth 1).comp hv).sub contDiff_const

private theorem onePrimeDilationRow_integral_zero {p : ℝ} (hp : 1 < p)
    (g : 𝓢(ℝ, ℂ)) (v : ℝ) :
    (∫ t in p⁻¹..1, onePrimeDilationRow p g v t) = 0 := by
  have hv : Continuous (fun t : ℝ ↦ v * t) := continuous_const.mul continuous_id
  have hi : IntervalIntegrable (fun t ↦ g (v * t)) volume p⁻¹ 1 :=
    (g.continuous.comp hv).intervalIntegrable _ _
  have hlen : 0 < 1 - p⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hp)
  unfold onePrimeDilationRow
  rw [intervalIntegral.integral_sub hi intervalIntegrable_const, intervalIntegral.integral_const,
    smul_smul, mul_inv_cancel₀ hlen.ne', one_smul, sub_self]

private theorem norm_le_of_deriv_bound_and_intervalIntegral_eq_zero (F : ℝ → ℂ)
    (hF : ContDiff ℝ 1 F) {a B : ℝ} (ha : a < 1) (ha₀ : 0 ≤ a) (hB : 0 ≤ B)
    (hmean : (∫ y in a..1, F y) = 0)
    (hderiv : ∀ y ∈ Icc a 1, ‖deriv F y‖ ≤ B) {x : ℝ} (hx : x ∈ Icc a 1) :
    ‖F x‖ ≤ B := by
  have hI : (∫ y in a..1, F x - F y) = (1 - a) • F x := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      (hF.continuous.intervalIntegrable _ _), intervalIntegral.integral_const, hmean, sub_zero]
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun y ↦ F x - F y) (a := a) (b := 1) (C := B) (by
    intro y hy
    rw [uIoc_of_le ha.le] at hy
    have hy' : y ∈ Icc a 1 := ⟨hy.1.le, hy.2⟩
    have hdist : ‖x - y‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [ha₀.trans hx.1, hy'.2], by linarith [ha₀.trans hy'.1, hx.2]⟩
    exact ((convex_Icc a 1).norm_image_sub_le_of_norm_deriv_le
      (fun z _ ↦ hF.differentiable_one z) hderiv hy' hx).trans
        (mul_le_of_le_one_right hB hdist))
  rw [hI, norm_smul, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr ha)] at hnorm
  exact (mul_le_mul_iff_of_pos_left (sub_pos.mpr ha)).mp (hnorm.trans_eq (mul_comm _ _))

private theorem onePrimeDilationRow_deriv (p : ℝ) (g : 𝓢(ℝ, ℂ)) (v t : ℝ) :
    deriv (onePrimeDilationRow p g v) t = v • deriv g (v * t) := by
  unfold onePrimeDilationRow
  rw [deriv_sub_const, deriv_comp_mul_left]

private theorem norm_deriv_le_mul_norm_evenSchwartz (g : 𝓢(ℝ, ℂ)) (hg : Function.Even g)
    (x : ℝ) : ‖deriv g x‖ ≤ SchwartzMap.seminorm ℝ 0 2 g * ‖x‖ := by
  have hzero : deriv g 0 = 0 := by
    have h := congrFun (congrArg deriv (show (fun x : ℝ ↦ g (-x)) = g from funext hg)) 0
    rw [deriv_comp_neg, neg_zero] at h
    exact CharZero.eq_neg_self_iff.mp h.symm
  have hsecond (y : ℝ) : ‖deriv (deriv g) y‖ ≤ SchwartzMap.seminorm ℝ 0 2 g := by
    simpa only [pow_zero, one_mul, iteratedDeriv_succ (n := 1), iteratedDeriv_one] using
      SchwartzMap.le_seminorm' ℝ 0 2 g y
  have h := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun y _ ↦ (g.smooth 2).differentiable_deriv_two y) (fun y _ ↦ hsecond y)
    (mem_univ (0 : ℝ)) (mem_univ x)
  simpa only [hzero, sub_zero] using h

private theorem norm_deriv_mul_le_onePrimeDilationEnvelope {p : ℝ} (hp : 1 < p)
    (g : 𝓢(ℝ, ℂ)) (hg : Function.Even g) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ v : ℝ, 0 < v →
      ∀ t ∈ Icc p⁻¹ 1, ‖v • deriv g (v * t)‖ ≤ M * min (v ^ 2) v⁻¹ := by
  let C := SchwartzMap.seminorm ℝ 0 2 g
  let D := SchwartzMap.seminorm ℝ 2 1 g
  let M := C + p^2 * D
  have hC : 0 ≤ C := apply_nonneg _ _
  have hD : 0 ≤ D := apply_nonneg _ _
  have hM : 0 ≤ M := add_nonneg hC (mul_nonneg (sq_nonneg _) hD)
  have hsmall (x : ℝ) : ‖deriv g x‖ ≤ C * ‖x‖ := norm_deriv_le_mul_norm_evenSchwartz g hg x
  refine ⟨M, hM, fun v hv t ht ↦ ?_⟩
  have hp₀ : 0 < p := zero_lt_one.trans hp
  have ht₀ : 0 ≤ t := (inv_pos.mpr hp₀).le.trans ht.1
  have hvt : 0 ≤ v * t := mul_nonneg hv.le ht₀
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hv, mul_min_of_nonneg _ _ hM]
  apply le_min
  · calc
      v * ‖deriv g (v * t)‖ ≤ v * (C * ‖v * t‖) :=
        mul_le_mul_of_nonneg_left (hsmall _) hv.le
      _ ≤ v * (C * v) := by
        rw [Real.norm_eq_abs, abs_of_nonneg hvt]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (by simpa only [mul_one] using mul_le_mul_of_nonneg_left ht.2 hv.le) hC) hv.le
      _ = C * v^2 := by ring
      _ ≤ M * v^2 := mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) hD)) (sq_nonneg _)
  · have hpt : 1 ≤ p * t := by
      simpa only [mul_inv_cancel₀ hp₀.ne'] using mul_le_mul_of_nonneg_left ht.1 hp₀.le
    have hscale : v ≤ p * (v * t) := by
      calc
        v = v * 1 := (mul_one v).symm
        _ ≤ v * (p * t) := mul_le_mul_of_nonneg_left hpt hv.le
        _ = p * (v * t) := mul_left_comm _ _ _
    have hsquare : v^2 ≤ p^2 * (v * t)^2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ hv.le hscale 2
    have hlarge : (v * t)^2 * ‖deriv g (v * t)‖ ≤ D := by
      simpa only [abs_of_nonneg hvt, iteratedDeriv_one, D] using
        SchwartzMap.le_seminorm' ℝ 2 1 g (v*t)
    rw [← div_eq_mul_inv, le_div_iff₀ hv]
    calc
      v * ‖deriv g (v * t)‖ * v = v^2 * ‖deriv g (v * t)‖ := by ring
      _ ≤ (p^2 * (v * t)^2) * ‖deriv g (v * t)‖ :=
        mul_le_mul_of_nonneg_right hsquare (norm_nonneg _)
      _ = p^2 * ((v * t)^2 * ‖deriv g (v * t)‖) := mul_assoc _ _ _
      _ ≤ p^2 * D := mul_le_mul_of_nonneg_left hlarge (sq_nonneg _)
      _ ≤ M := le_add_of_nonneg_left hC

/-- Paper: Theorem 12.4.1.1, Step III, p. 517. A centered dilation row of an
even Schwartz profile has zero cell mean and is uniformly bounded in
`C¹` by a quadratic envelope at small radius and an inverse envelope at
large radius. The bounds are measured in the cell variable. -/
theorem onePrimeDilationRow_bounds {p : ℝ} (hp : 1 < p) (g : 𝓢(ℝ, ℂ))
    (hg : Function.Even g) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ v : ℝ, 0 < v →
      ContDiff ℝ 1 (onePrimeDilationRow p g v) ∧
      (∫ t in p⁻¹..1, onePrimeDilationRow p g v t) = 0 ∧
      ∀ t ∈ Icc p⁻¹ 1,
        ‖onePrimeDilationRow p g v t‖ ≤ M * min (v ^ 2) v⁻¹ ∧
        ‖deriv (onePrimeDilationRow p g v) t‖ ≤ M * min (v ^ 2) v⁻¹ := by
  obtain ⟨M, hM, hb⟩ := norm_deriv_mul_le_onePrimeDilationEnvelope hp g hg
  refine ⟨M, hM, fun v hv ↦ ?_⟩
  have hs := onePrimeDilationRow_contDiff p g v
  have hmean := onePrimeDilationRow_integral_zero hp g v
  have hbound t (ht : t ∈ Icc p⁻¹ 1) :
      ‖deriv (onePrimeDilationRow p g v) t‖ ≤ M * min (v ^ 2) v⁻¹ := by
    rw [onePrimeDilationRow_deriv]
    exact hb v hv t ht
  have hM' : 0 ≤ M * min (v ^ 2) v⁻¹ :=
    mul_nonneg hM (le_min (sq_nonneg _) (inv_nonneg.mpr hv.le))
  exact ⟨hs, hmean, fun t ht ↦
    ⟨norm_le_of_deriv_bound_and_intervalIntegral_eq_zero _ hs
      (inv_lt_one_of_one_lt₀ hp) (inv_nonneg.mpr (zero_lt_one.trans hp).le)
      hM' hmean hbound ht, hbound t ht⟩⟩

/-- Paper: Theorem 12.4.1.1, Step III, p. 517. The low-band density for the
one-prime cutoff with normalized frequency radius one, given the even dilation
profile in additive coordinates. -/
def onePrimeLowDensity (p : ℝ) (g : 𝓢(ℝ, ℂ)) (x : ℝ) : ℂ :=
  (4 : ℝ) • ∫ t in 0..p⁻¹, Real.cos (2 * Real.pi * x * t) • g (x * t)

private theorem onePrimeLowIntegrand_continuous (g : 𝓢(ℝ, ℂ)) :
    Continuous (fun z : ℝ × ℝ ↦ Real.cos (2 * Real.pi * z.1 * z.2) • g (z.1 * z.2)) := by
  have hphase : Continuous (fun z : ℝ × ℝ ↦ 2 * Real.pi * z.1 * z.2) := by fun_prop
  have hmul : Continuous (fun z : ℝ × ℝ ↦ z.1 * z.2) := continuous_fst.mul continuous_snd
  exact (Real.continuous_cos.comp hphase).smul (g.continuous.comp hmul)

private theorem norm_sub_zero_le_sq_evenSchwartz (g : 𝓢(ℝ, ℂ)) (hg : Function.Even g)
    {y : ℝ} (hy : 0 ≤ y) : ‖g y - g 0‖ ≤ SchwartzMap.seminorm ℝ 0 2 g * y^2 := by
  let C := SchwartzMap.seminorm ℝ 0 2 g
  have hC : 0 ≤ C := apply_nonneg _ _
  have h := (convex_Icc (0 : ℝ) y).norm_image_sub_le_of_norm_deriv_le
    (fun z _ ↦ g.differentiableAt (x := z)) (C := C * y) (fun z hz ↦ by
      refine (norm_deriv_le_mul_norm_evenSchwartz g hg z).trans ?_
      rw [Real.norm_eq_abs, abs_of_nonneg hz.1]
      exact mul_le_mul_of_nonneg_left hz.2 hC) (left_mem_Icc.mpr hy) (right_mem_Icc.mpr hy)
  rw [sub_zero, Real.norm_eq_abs, abs_of_nonneg hy] at h
  simpa only [pow_two, mul_assoc, C] using h

/-- Paper: Theorem 12.4.1.1, Step III, p. 517. The normalized low-band
density has constant term `(4/p) • g 0` and quadratic pointwise error.
This gives the low-band contribution to the cubic integrated remainder. -/
theorem onePrimeLowDensity_bounds {p : ℝ} (hp : 1 < p) (g : 𝓢(ℝ, ℂ))
    (hg : Function.Even g) :
    Continuous (onePrimeLowDensity p g) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 ≤ x →
      ‖onePrimeLowDensity p g x - (4 * p⁻¹ : ℝ) • g 0‖ ≤ C * x^2 := by
  have hpinv : 0 < p⁻¹ := inv_pos.mpr (zero_lt_one.trans hp)
  constructor
  · unfold onePrimeLowDensity
    simp_rw [intervalIntegral.integral_of_le hpinv.le, ← integral_Icc_eq_integral_Ioc]
    exact (show Continuous (fun _ : ℝ ↦ (4 : ℝ)) from continuous_const).smul
      (continuous_parametric_integral_of_continuous
      (μ := volume) (f := fun x t ↦ Real.cos (2 * Real.pi * x * t) • g (x * t))
      (onePrimeLowIntegrand_continuous g) isCompact_Icc)
  let A := SchwartzMap.seminorm ℝ 0 2 g
  let B := A + (2 * Real.pi)^2 / 2 * ‖g 0‖
  have hA : 0 ≤ A := apply_nonneg _ _
  have hB : 0 ≤ B := add_nonneg hA (by positivity)
  refine ⟨4 * B * p⁻¹, mul_nonneg (mul_nonneg (by norm_num) hB) hpinv.le, fun x hx ↦ ?_⟩
  let K (t : ℝ) := Real.cos (2 * Real.pi * x * t) • g (x * t)
  have hK : Continuous K := (onePrimeLowIntegrand_continuous g).comp
    (continuous_const.prodMk continuous_id)
  have hb (t : ℝ) (ht : t ∈ Icc 0 p⁻¹) : ‖K t - g 0‖ ≤ B * x^2 := by
    have ht₂ : t ≤ 1 := ht.2.trans (inv_lt_one_of_one_lt₀ hp).le
    have ht_sq : t^2 ≤ 1 := by simpa only [one_pow] using pow_le_pow_left₀ ht.1 ht₂ 2
    have hxt : (x * t)^2 ≤ x^2 := by
      rw [mul_pow]
      exact mul_le_of_le_one_right (sq_nonneg x) ht_sq
    let θ := 2 * Real.pi * x * t
    have hθ : θ^2 ≤ (2 * Real.pi)^2 * x^2 := by
      calc
        θ^2 = (2 * Real.pi)^2 * (x * t)^2 := by dsimp only [θ]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hxt (sq_nonneg _)
    have hcos : |Real.cos θ - 1| ≤ θ^2 / 2 := by
      rw [abs_of_nonpos (sub_nonpos.mpr (Real.cos_le_one θ))]
      linarith [Real.one_sub_sq_div_two_le_cos (x := θ)]
    have hdiff : ‖g (x*t) - g 0‖ ≤ A * x^2 :=
      (norm_sub_zero_le_sq_evenSchwartz g hg (mul_nonneg hx ht.1)).trans
        (mul_le_mul_of_nonneg_left hxt hA)
    have hs : K t - g 0 =
        Real.cos θ • (g (x*t) - g 0) + (Real.cos θ - 1) • g 0 := by
      dsimp only [K, θ]
      simp only [smul_sub, sub_smul, one_smul]
      abel
    rw [hs]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    calc
      _ ≤ ‖g (x*t) - g 0‖ + θ^2 / 2 * ‖g 0‖ := add_le_add
        (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one θ))
        (mul_le_mul_of_nonneg_right hcos (norm_nonneg _))
      _ ≤ A * x^2 + ((2 * Real.pi)^2 * x^2 / 2) * ‖g 0‖ :=
        add_le_add hdiff (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hθ
          (by norm_num)) (norm_nonneg _))
      _ = B * x^2 := by dsimp only [B]; ring
  have hrep : onePrimeLowDensity p g x - (4 * p⁻¹ : ℝ) • g 0 =
      (4 : ℝ) • ∫ t in 0..p⁻¹, (K t - g 0) := by
    unfold onePrimeLowDensity
    rw [intervalIntegral.integral_sub (hK.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, smul_sub, smul_smul]
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun t ↦ K t - g 0) (a := 0) (b := p⁻¹) (C := B*x^2) (by
    intro t ht
    rw [uIoc_of_le hpinv.le] at ht
    exact hb t ⟨ht.1.le, ht.2⟩)
  rw [hrep, norm_smul, show ‖(4 : ℝ)‖ = 4 by norm_num]
  rw [sub_zero, abs_of_pos hpinv] at hi
  exact (mul_le_mul_of_nonneg_left hi (by norm_num : (0 : ℝ) ≤ 4)).trans_eq (by ring)

end RiemannMasullo
