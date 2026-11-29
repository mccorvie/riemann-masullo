module

public import RiemannMasullo.Ch12_TraceGeometric.Sec4_OnePrimeSynthesisDilation
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Order.SuccPred.IntervalSucc
import Mathlib.Order.SuccPred.Nat

/-! # The one-prime phase on real frequency space -/

public noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace RiemannMasullo.OnePrimePW

local notation "ℋ" => Lp ℂ 2 (volume : Measure ℝ)

/-- The contracting term in the one-prime frequency phase. -/
def onePrimeFrequencyContraction (p : ℝ) (hp : 1 < p) : ℋ →L[ℂ] ℋ :=
  (↑(p⁻¹ : ℝ) : ℂ) • spatialDilation p⁻¹ (inv_pos.mpr (zero_lt_one.trans hp))

private theorem onePrimeFrequencyContraction_apply_ae (p : ℝ) (hp : 1 < p) (f : ℋ) :
    (onePrimeFrequencyContraction p hp f : ℝ → ℂ) =ᵐ[volume] fun x ↦
      (↑(p⁻¹ : ℝ) : ℂ) * f (p⁻¹ * x) := by
  let D := spatialDilation p⁻¹ (inv_pos.mpr (zero_lt_one.trans hp))
  change ((↑(p⁻¹ : ℝ) : ℂ) • D f : ℋ) =ᵐ[volume] _
  filter_upwards [Lp.coeFn_smul (↑(p⁻¹ : ℝ) : ℂ) (D f), spatialDilation_apply_ae _ _ f]
    with x h₁ h₂
  change D f x = f (p⁻¹ * x) at h₂
  simpa only [Pi.smul_apply, smul_eq_mul, h₂] using h₁

private theorem adjoint_onePrimeFrequencyContraction (p : ℝ) (hp : 1 < p) :
    (onePrimeFrequencyContraction p hp).adjoint = spatialDilation p (zero_lt_one.trans hp) := by
  symm
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
  intro f g
  have hp₀ : 0 < p := zero_lt_one.trans hp
  rw [L2.inner_def, L2.inner_def]
  calc
    _ = ∫ x : ℝ, ⟪f (p * x), g (p⁻¹ * (p * x))⟫_ℂ := by
      apply integral_congr_ae
      filter_upwards [spatialDilation_apply_ae p hp₀ f] with x hx
      rw [hx, ← mul_assoc, inv_mul_cancel₀ hp₀.ne', one_mul]
    _ = p⁻¹ • ∫ x : ℝ, ⟪f x, g (p⁻¹ * x)⟫_ℂ := by
      rw [Measure.integral_comp_mul_left (fun y : ℝ ↦ ⟪f y, g (p⁻¹ * y)⟫_ℂ),
        abs_of_pos (inv_pos.mpr hp₀)]
    _ = _ := by
      rw [← integral_smul]
      apply integral_congr_ae
      filter_upwards [onePrimeFrequencyContraction_apply_ae p hp g] with x hx
      rw [hx, Complex.real_smul]
      simpa only [smul_eq_mul] using
        (inner_smul_right (𝕜 := ℂ) (f x) (g (p⁻¹ * x)) (↑(p⁻¹ : ℝ) : ℂ)).symm

private theorem norm_onePrimeFrequencyContraction_lt_one (p : ℝ) (hp : 1 < p) :
    ‖onePrimeFrequencyContraction p hp‖ < 1 := by
  have hp₀ : 0 < p := zero_lt_one.trans hp
  have hc₀ : 0 ≤ p⁻¹ := (inv_pos.mpr hp₀).le
  have hs : 0 ≤ Real.sqrt p := Real.sqrt_nonneg p
  have hsq : Real.sqrt p ^ 2 = p := Real.sq_sqrt hp₀.le
  have hnorm : ‖onePrimeFrequencyContraction p hp‖ ≤ p⁻¹ * Real.sqrt p := by
    rw [onePrimeFrequencyContraction, norm_smul, Complex.norm_real, Real.norm_of_nonneg hc₀]
    have h := norm_spatialDilation_le p⁻¹ (inv_pos.mpr hp₀)
    rw [inv_inv] at h
    exact mul_le_mul_of_nonneg_left h hc₀
  refine hnorm.trans_lt ?_
  have hslt : Real.sqrt p < p := by
    have h := Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 1) hp
    rw [Real.sqrt_one] at h
    nlinarith
  simpa only [inv_mul_cancel₀ hp₀.ne'] using mul_lt_mul_of_pos_left hslt (inv_pos.mpr hp₀)

private theorem dilation_mul_frequencyContraction (p : ℝ) (hp : 1 < p) :
    spatialDilation p (zero_lt_one.trans hp) * onePrimeFrequencyContraction p hp =
      (↑(p⁻¹ : ℝ) : ℂ) • (1 : ℋ →L[ℂ] ℋ) := by
  have hp₀ : 0 < p := zero_lt_one.trans hp
  let S := onePrimeFrequencyContraction p hp
  apply ContinuousLinearMap.ext
  intro f
  change spatialDilation p hp₀ (S f) = (↑(p⁻¹ : ℝ) : ℂ) • f
  apply Lp.ext
  have he := (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) hp₀.ne').ae_eq_comp
    (onePrimeFrequencyContraction_apply_ae p hp f)
  filter_upwards [spatialDilation_apply_ae p hp₀ (S f), he, Lp.coeFn_smul (↑(p⁻¹ : ℝ) : ℂ) f]
    with x hx hy hz
  have hy' : S f (p * x) = (↑(p⁻¹ : ℝ) : ℂ) * f (p⁻¹ * (p * x)) := hy
  rw [hx, hy', hz, ← mul_assoc, inv_mul_cancel₀ hp₀.ne', one_mul]
  rfl

private theorem frequencyContraction_mul_dilation (p : ℝ) (hp : 1 < p) :
    onePrimeFrequencyContraction p hp * spatialDilation p (zero_lt_one.trans hp) =
      (↑(p⁻¹ : ℝ) : ℂ) • (1 : ℋ →L[ℂ] ℋ) := by
  have hp₀ : 0 < p := zero_lt_one.trans hp
  let D := spatialDilation p hp₀
  apply ContinuousLinearMap.ext
  intro f
  change onePrimeFrequencyContraction p hp (D f) = (↑(p⁻¹ : ℝ) : ℂ) • f
  apply Lp.ext
  have he := (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ)
    (inv_pos.mpr hp₀).ne').ae_eq_comp (spatialDilation_apply_ae p hp₀ f)
  filter_upwards [onePrimeFrequencyContraction_apply_ae p hp (D f), he,
    Lp.coeFn_smul (↑(p⁻¹ : ℝ) : ℂ) f] with x hx hy hz
  have hy' : D f (p⁻¹ * x) = f (p * (p⁻¹ * x)) := hy
  rw [hx, hy', hz, ← mul_assoc, mul_inv_cancel₀ hp₀.ne', one_mul]
  rfl

/-- The resolvent of the contracting frequency dilation, given by a series
converging in operator norm. -/
def onePrimeFrequencyResolvent (p : ℝ) (hp : 1 < p) : ℋ →L[ℂ] ℋ :=
  ∑' j : ℕ, onePrimeFrequencyContraction p hp ^ j

/-- The frequency phase obtained from the forward and backward one-prime dilations. -/
def onePrimeFrequencyPhase (p : ℝ) (hp : 1 < p) : ℋ →L[ℂ] ℋ :=
  (1 - spatialDilation p (zero_lt_one.trans hp)) * onePrimeFrequencyResolvent p hp

private theorem frequencyPhase_mem_unitary_of_commute {R : Type*} [NormedRing R]
    [HasSummableGeomSeries R] [StarRing R] (S : R) (hS : ‖S‖ < 1)
    (hcomm : Commute S (star S)) : (1 - star S) * (∑' j : ℕ, S ^ j) ∈ unitary R := by
  let u := Units.oneSub S hS
  let v := star u
  have hu : (↑u : R) = 1 - S := rfl
  have hv : (↑v : R) = 1 - star S := by rw [show (↑v : R) = star (↑u : R) from rfl, hu, star_sub, star_one]
  have hi : (↑u⁻¹ : R) = ∑' j : ℕ, S ^ j := rfl
  rw [← hv, ← hi, ← Units.val_mul]
  apply (v.mul_inv_mem_unitary u).mpr
  simp only [v, star_star]
  apply Units.ext
  change (↑u : R) * ↑v = (↑v : R) * ↑u
  rw [hu, hv]
  calc
    _ = 1 - S - star S + S * star S := by noncomm_ring
    _ = _ := by rw [hcomm.eq]; noncomm_ring

/-- The one-prime frequency phase is unitary on ordinary real-coordinate L². -/
theorem onePrimeFrequencyPhase_mem_unitary (p : ℝ) (hp : 1 < p) :
    onePrimeFrequencyPhase p hp ∈ unitary (ℋ →L[ℂ] ℋ) := by
  let S := onePrimeFrequencyContraction p hp
  have hstar : star S = spatialDilation p (zero_lt_one.trans hp) :=
    adjoint_onePrimeFrequencyContraction p hp
  have hcomm : Commute S (star S) := by
    change S * star S = star S * S
    rw [hstar, frequencyContraction_mul_dilation, dilation_mul_frequencyContraction]
  have h := frequencyPhase_mem_unitary_of_commute S (norm_onePrimeFrequencyContraction_lt_one p hp) hcomm
  rwa [hstar] at h

/-- The one-prime phase replaces the first shell by the geometric resolvent
with coefficient `1 - 1/p` and subtracts the reverse dilation. -/
theorem onePrimeFrequencyPhase_eq_resolvent_sub (p : ℝ) (hp : 1 < p) :
    onePrimeFrequencyPhase p hp =
      (↑(1 - p⁻¹ : ℝ) : ℂ) • onePrimeFrequencyResolvent p hp -
        spatialDilation p (zero_lt_one.trans hp) := by
  let S := onePrimeFrequencyContraction p hp
  let D := spatialDilation p (zero_lt_one.trans hp)
  let R := onePrimeFrequencyResolvent p hp
  let u := Units.oneSub S (norm_onePrimeFrequencyContraction_lt_one p hp)
  have hu : (↑u : ℋ →L[ℂ] ℋ) = 1 - S := rfl
  have hR : R * (1 - S) = 1 := u.inv_mul
  change (1 - D) * R = (↑(1 - p⁻¹ : ℝ) : ℂ) • R - D
  apply (Units.mul_left_inj u).mp
  rw [hu, mul_assoc, hR, mul_one, sub_mul, smul_mul_assoc, hR, mul_sub, mul_one]
  have hDS : D * S = (↑(p⁻¹ : ℝ) : ℂ) • (1 : ℋ →L[ℂ] ℋ) := dilation_mul_frequencyContraction p hp
  rw [hDS, Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
  abel

private theorem onePrimeFrequencyResolvent_recurrence (p : ℝ) (hp : 1 < p) (f : ℋ) :
    ∀ᵐ x ∂(volume : Measure ℝ), onePrimeFrequencyResolvent p hp f x =
      f x + (↑(p⁻¹ : ℝ) : ℂ) * onePrimeFrequencyResolvent p hp f (p⁻¹ * x) := by
  let S := onePrimeFrequencyContraction p hp
  let r := onePrimeFrequencyResolvent p hp f
  have h : (1 - S) * onePrimeFrequencyResolvent p hp = 1 :=
    (Units.oneSub S (norm_onePrimeFrequencyContraction_lt_one p hp)).mul_inv
  have he := congrArg (fun A : ℋ →L[ℂ] ℋ ↦ A f) h
  change r - S r = f at he
  have hr : r = f + S r := sub_eq_iff_eq_add.mp he
  filter_upwards [Lp.coeFn_add f (S r), onePrimeFrequencyContraction_apply_ae p hp r] with x hx hs
  change r x = _
  change S r x = _ at hs
  calc
    r x = (f + S r) x := congrArg (fun g : ℋ ↦ g x) hr
    _ = _ := by rw [hx, Pi.add_apply, hs]

private theorem onePrimeFrequencyPhase_apply_ae (p : ℝ) (hp : 1 < p) (f : ℋ) :
    ∀ᵐ x ∂(volume : Measure ℝ), onePrimeFrequencyPhase p hp f x =
      (↑(1 - p⁻¹ : ℝ) : ℂ) * onePrimeFrequencyResolvent p hp f x - f (p * x) := by
  let R := onePrimeFrequencyResolvent p hp
  let D := spatialDilation p (zero_lt_one.trans hp)
  let a : ℂ := ↑(1 - p⁻¹ : ℝ)
  rw [onePrimeFrequencyPhase_eq_resolvent_sub]
  change ∀ᵐ x ∂(volume : Measure ℝ), (a • R f - D f : ℋ) x = _
  filter_upwards [Lp.coeFn_sub (a • R f) (D f), Lp.coeFn_smul a (R f),
    spatialDilation_apply_ae _ _ f] with x hsub hsmul hD
  change D f x = f (p * x) at hD
  rw [hsub, Pi.sub_apply, hsmul, Pi.smul_apply, smul_eq_mul, hD]

/-- If the input vanishes above frequency one, the output extends from its
boundary cell by a factor of `p⁻¹` at each exterior shell. -/
theorem onePrimeFrequencyPhase_exterior_recurrence (p : ℝ) (hp : 1 < p) (f : ℋ)
    (hBand : ∀ᵐ x ∂(volume : Measure ℝ), 1 < x → f x = 0) :
    ∀ᵐ x ∂(volume : Measure ℝ), 1 < x → onePrimeFrequencyPhase p hp f x =
      (↑(p⁻¹ : ℝ) : ℂ) * onePrimeFrequencyPhase p hp f (p⁻¹ * x) := by
  have hp₀ : 0 < p := zero_lt_one.trans hp
  have hP := onePrimeFrequencyPhase_apply_ae p hp f
  have hP' := (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ)
    (inv_pos.mpr hp₀).ne').ae hP
  have hBand' := (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) hp₀.ne').ae hBand
  filter_upwards [hP, hP', hBand, hBand', onePrimeFrequencyResolvent_recurrence p hp f]
    with x hx hx' hb hb' hr
  intro h₁
  have hₚ : 1 < p * x := (mul_one p ▸ mul_lt_mul_of_pos_left h₁ hp₀).trans' hp
  change 1 < p * x → f (p * x) = 0 at hb'
  change onePrimeFrequencyPhase p hp f (p⁻¹ * x) =
    (↑(1 - p⁻¹ : ℝ) : ℂ) * onePrimeFrequencyResolvent p hp f (p⁻¹ * x) -
      f (p * (p⁻¹ * x)) at hx'
  rw [hx, hx', ← mul_assoc p p⁻¹ x, mul_inv_cancel₀ hp₀.ne', one_mul, hb h₁, hb' hₚ,
    hr, hb h₁, zero_add, sub_zero, sub_zero]
  ring

private theorem frequency_exterior_shell_of_recurrence (p : ℝ) (hp : 1 < p) (g : ℋ)
    (hRec : ∀ᵐ x ∂(volume : Measure ℝ), 1 < x → g x = (↑(p⁻¹ : ℝ) : ℂ) * g (p⁻¹ * x))
    (j : ℕ) : ∀ᵐ t ∂(volume : Measure ℝ), p⁻¹ < t →
      g (p ^ j * t) = (↑(p⁻¹ : ℝ) : ℂ) ^ j * g t := by
  have hp₀ : 0 < p := zero_lt_one.trans hp
  induction j with
  | zero => exact .of_forall fun t _ ↦ by simp
  | succ j ih =>
    have h := (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ)
      (pow_pos hp₀ (j + 1)).ne').ae hRec
    filter_upwards [h, ih] with t ht hEq
    intro htI
    have h₁ : 1 < p * t := by
      calc
        1 = p * p⁻¹ := (mul_inv_cancel₀ hp₀.ne').symm
        _ < p * t := mul_lt_mul_of_pos_left htI hp₀
    have hpj : 1 ≤ p ^ j := one_le_pow₀ hp.le
    have hpow : 1 < p ^ (j + 1) * t := by
      rw [pow_succ, mul_assoc]
      exact h₁.trans_le (by simpa only [one_mul] using
        mul_le_mul_of_nonneg_right hpj (zero_lt_one.trans h₁).le)
    change 1 < p ^ (j + 1) * t → g (p ^ (j + 1) * t) =
      (↑(p⁻¹ : ℝ) : ℂ) * g (p⁻¹ * (p ^ (j + 1) * t)) at ht
    have harg : p⁻¹ * (p ^ (j + 1) * t) = p ^ j * t := by
      rw [pow_succ', ← mul_assoc p⁻¹ (p * p ^ j) t, ← mul_assoc p⁻¹ p (p ^ j),
        inv_mul_cancel₀ hp₀.ne', one_mul]
    rw [ht hpow, harg, hEq htI, pow_succ', mul_assoc]

/-- On the `j`-th exterior cell the phase is `p⁻ʲ` times its boundary-cell value. -/
theorem onePrimeFrequencyPhase_exterior_shell (p : ℝ) (hp : 1 < p) (f : ℋ)
    (hBand : ∀ᵐ x ∂(volume : Measure ℝ), 1 < x → f x = 0) (j : ℕ) :
    ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Ioc p⁻¹ 1 →
      onePrimeFrequencyPhase p hp f (p ^ j * t) =
        (↑(p⁻¹ : ℝ) : ℂ) ^ j * onePrimeFrequencyPhase p hp f t :=
  (frequency_exterior_shell_of_recurrence p hp _
    (onePrimeFrequencyPhase_exterior_recurrence p hp f hBand) j).mono fun _ h ht ↦ h ht.1

private theorem frequencyLp_intervalIntegrable (f : ℋ) {a b : ℝ} (hab : a ≤ b) :
    IntervalIntegrable (f : ℝ → ℂ) volume a b :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
    (integrableOn_Lp_of_measure_ne_top f one_le_two (by simp [Real.volume_Ioc]))

/-- The boundary-cell integral is `1 - 1/p` times the integral in the original
frequency band. In particular the band moment gives the boundary mean-zero condition. -/
theorem onePrimeFrequencyPhase_boundary_integral (p : ℝ) (hp : 1 < p) (f : ℋ)
    (hBand : ∀ᵐ x ∂(volume : Measure ℝ), 1 < x → f x = 0) :
    (∫ t in p⁻¹..1, onePrimeFrequencyPhase p hp f t) =
      (1 - p⁻¹ : ℝ) • ∫ t in (0 : ℝ)..1, f t := by
  have hp₀ : 0 < p := zero_lt_one.trans hp
  have hc₀ : 0 < p⁻¹ := inv_pos.mpr hp₀
  have hc₁ : p⁻¹ ≤ 1 := (inv_lt_one_of_one_lt₀ hp).le
  let r := onePrimeFrequencyResolvent p hp f
  have hcomp : IntervalIntegrable (fun x ↦ r (p⁻¹ * x)) volume 0 1 := by
    simpa only [zero_div, div_self hc₀.ne'] using
      (frequencyLp_intervalIntegrable r hc₀.le).comp_mul_left (c := p⁻¹)
  have heq : (∫ t in (0 : ℝ)..1, r t) =
      (∫ t in (0 : ℝ)..1, f t) + ∫ t in (0 : ℝ)..p⁻¹, r t := by
    calc
      _ = ∫ t in (0 : ℝ)..1, f t + p⁻¹ • r (p⁻¹ * t) := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards [onePrimeFrequencyResolvent_recurrence p hp f] with t ht _
        simpa only [Complex.real_smul] using ht
      _ = _ := by
        have hadd : (∫ t in (0 : ℝ)..1, f t + p⁻¹ • r (p⁻¹ * t)) =
            (∫ t in (0 : ℝ)..1, f t) + ∫ t in (0 : ℝ)..1, p⁻¹ • r (p⁻¹ * t) :=
          intervalIntegral.integral_add (frequencyLp_intervalIntegrable f zero_le_one) (hcomp.smul p⁻¹)
        rw [hadd, intervalIntegral.integral_smul, intervalIntegral.smul_integral_comp_mul_left,
          mul_zero, mul_one]
  have ha : (∫ t in p⁻¹..1, r t) = ∫ t in (0 : ℝ)..1, f t := by
    have h := intervalIntegral.integral_add_adjacent_intervals
      (frequencyLp_intervalIntegrable r hc₀.le) (frequencyLp_intervalIntegrable r hc₁)
    rw [heq, add_comm (∫ t in (0 : ℝ)..1, f t)] at h
    exact add_left_cancel h
  have hBand' := (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) hp₀.ne').ae hBand
  calc
    _ = ∫ t in p⁻¹..1, (1 - p⁻¹ : ℝ) • r t := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [onePrimeFrequencyPhase_apply_ae p hp f, hBand'] with t ht hb htI
      rw [uIoc_of_le hc₁] at htI
      change 1 < p * t → f (p * t) = 0 at hb
      have h₁ : 1 < p * t := by
        calc
          1 = p * p⁻¹ := (mul_inv_cancel₀ hp₀.ne').symm
          _ < p * t := mul_lt_mul_of_pos_left htI.1 hp₀
      rw [ht, hb h₁, sub_zero, Complex.real_smul]
    _ = _ := by rw [intervalIntegral.integral_smul, ha]

private theorem geometric_dilation_powers_apply_ae {a : ℝ} (ha : 0 < a) (c : ℂ)
    (f : ℋ) (j : ℕ) :
    (((c • spatialDilation a ha : ℋ →L[ℂ] ℋ) ^ j) f : ℝ → ℂ) =ᵐ[volume]
      fun x ↦ c ^ j * f (a ^ j * x) := by
  let D := spatialDilation a ha
  let A := c • D
  have hA (g : ℋ) : (A g : ℝ → ℂ) =ᵐ[volume] fun x ↦ c * g (a * x) := by
    change (c • D g : ℋ) =ᵐ[volume] _
    filter_upwards [Lp.coeFn_smul c (D g), spatialDilation_apply_ae a ha g] with x hx hd
    change D g x = g (a * x) at hd
    simpa only [Pi.smul_apply, smul_eq_mul, hd] using hx
  induction j with
  | zero => exact .of_forall fun x ↦ by simp
  | succ j ih =>
    have h := (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) ha.ne').ae_eq_comp ih
    rw [pow_succ']
    change (A ((A ^ j) f) : ℝ → ℂ) =ᵐ[volume] _
    filter_upwards [hA ((A ^ j) f), h] with x hx hs
    change (A ^ j) f (a * x) = c ^ j * f (a ^ j * (a * x)) at hs
    rw [hx, hs, ← mul_assoc (a ^ j), ← pow_succ]
    simp only [pow_succ', mul_assoc]

private theorem geometric_dilation_sum_apply_ae {a : ℝ} (ha : 0 < a) (c : ℂ)
    (hc : ‖c • spatialDilation a ha‖ < 1) (f : ℋ) :
    (((∑' j : ℕ, (c • spatialDilation a ha : ℋ →L[ℂ] ℋ) ^ j)) f : ℝ → ℂ) =ᵐ[volume]
      fun x ↦ ∑' j : ℕ, c ^ j * f (a ^ j * x) := by
  let A := c • spatialDilation a ha
  have hterm (j : ℕ) : ‖(A ^ j) f‖ ≤ ‖A‖ ^ j * ‖f‖ := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ']
      change ‖A ((A ^ j) f)‖ ≤ _
      calc
        _ ≤ ‖A‖ * ‖(A ^ j) f‖ := A.le_opNorm _
        _ ≤ _ := by
          rw [pow_succ', mul_assoc]
          exact mul_le_mul_of_nonneg_left ih (norm_nonneg A)
  have hsum : Summable fun j : ℕ ↦ ‖(A ^ j) f‖ :=
    ((summable_geometric_of_lt_one (norm_nonneg A) hc).mul_right ‖f‖).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) hterm
  have he : (∑' j : ℕ, A ^ j) f = ∑' j : ℕ, (A ^ j) f :=
    (ContinuousLinearMap.apply ℂ ℋ f).map_tsum (summable_geometric_of_norm_lt_one hc)
  rw [he]
  have h := Lp.coeFn_tsum (tsum_eNorm_ne_top_iff_summable_norm.mpr hsum)
  have hap := ae_all_iff.mpr (geometric_dilation_powers_apply_ae ha c f)
  filter_upwards [h, hap] with x hx hs
  rw [hx]
  exact tsum_congr hs

/-- The one-prime phase has the geometric forward series and the single
subtracted reverse dilation as an almost-everywhere formula. -/
theorem onePrimeFrequencyPhase_eq_dilation_series_ae (p : ℝ) (hp : 1 < p) (f : ℋ) :
    (onePrimeFrequencyPhase p hp f : ℝ → ℂ) =ᵐ[volume] fun x ↦
      (↑(1 - p⁻¹ : ℝ) : ℂ) * (∑' j : ℕ, (↑(p⁻¹ : ℝ) : ℂ) ^ j * f (p⁻¹ ^ j * x)) - f (p * x) := by
  have h := geometric_dilation_sum_apply_ae (inv_pos.mpr (zero_lt_one.trans hp)) _
    (norm_onePrimeFrequencyContraction_lt_one p hp) f
  filter_upwards [onePrimeFrequencyPhase_apply_ae p hp f, h] with x hx hR
  change onePrimeFrequencyResolvent p hp f x = _ at hR
  rw [hx, hR]

private theorem norm_reverseDilation_lt_one (p : ℝ) (hp : 1 < p) :
    ‖spatialDilation p (zero_lt_one.trans hp)‖ < 1 := by
  refine (norm_spatialDilation_le _ _).trans_lt ?_
  rw [← Real.sqrt_one]
  exact Real.sqrt_lt_sqrt (inv_nonneg.mpr (zero_lt_one.trans hp).le) (inv_lt_one_of_one_lt₀ hp)

private theorem onePrimeFrequencyPhase_vanishes_nonpos (p : ℝ) (hp : 1 < p) (f : ℋ)
    (h : ∀ᵐ x ∂(volume : Measure ℝ), x ≤ 0 → f x = 0) :
    ∀ᵐ x ∂(volume : Measure ℝ), x ≤ 0 → onePrimeFrequencyPhase p hp f x = 0 := by
  have hp₀ : 0 < p := zero_lt_one.trans hp
  have hi := inv_pos.mpr hp₀
  have hR : (onePrimeFrequencyResolvent p hp f : ℝ → ℂ) =ᵐ[volume] fun x ↦
      ∑' j : ℕ, (↑(p⁻¹ : ℝ) : ℂ) ^ j * f (p⁻¹ ^ j * x) :=
    geometric_dilation_sum_apply_ae hi _ (norm_onePrimeFrequencyContraction_lt_one p hp) f
  have hpow : ∀ᵐ x ∂(volume : Measure ℝ), ∀ j : ℕ, p⁻¹ ^ j * x ≤ 0 → f (p⁻¹ ^ j * x) = 0 :=
    ae_all_iff.mpr fun j ↦
      (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) (pow_pos hi j).ne').ae h
  have hD := (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) hp₀.ne').ae h
  filter_upwards [onePrimeFrequencyPhase_apply_ae p hp f, hR, hpow, hD] with x hx hr hpow hd
  intro hx₀
  change p * x ≤ 0 → f (p * x) = 0 at hd
  have hterm (j : ℕ) : f (p⁻¹ ^ j * x) = 0 :=
    hpow j (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hi.le j) hx₀)
  rw [hx, hr, hd (mul_nonpos_of_nonneg_of_nonpos hp₀.le hx₀)]
  simp only [hterm, mul_zero, tsum_zero, sub_self]

private theorem onePrimeFrequencyPhase_exists_band_preimage (p : ℝ) (hp : 1 < p) (g : ℋ)
    (h₀ : ∀ᵐ x ∂(volume : Measure ℝ), x ≤ 0 → g x = 0)
    (hRec : ∀ᵐ x ∂(volume : Measure ℝ), 1 < x → g x = (↑(p⁻¹ : ℝ) : ℂ) * g (p⁻¹ * x)) :
    ∃ f : ℋ, (∀ᵐ x ∂(volume : Measure ℝ), x ∉ Ioc (0 : ℝ) 1 → f x = 0) ∧
      onePrimeFrequencyPhase p hp f = g := by
  have hp₀ : 0 < p := zero_lt_one.trans hp
  have hc₀ : 0 < p⁻¹ := inv_pos.mpr hp₀
  have hc₁ : p⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp
  let D := spatialDilation p hp₀
  let S := onePrimeFrequencyContraction p hp
  let R := ∑' j : ℕ, D ^ j
  let v := R g
  let f := v - S v
  have hv : (v : ℝ → ℂ) =ᵐ[volume] fun x ↦ ∑' j : ℕ, g (p ^ j * x) := by
    simpa only [one_smul, one_pow, one_mul] using
      geometric_dilation_sum_apply_ae hp₀ 1 (by simpa only [one_smul] using norm_reverseDilation_lt_one p hp) g
  have hv₀ : ∀ᵐ x ∂(volume : Measure ℝ), x ≤ 0 → v x = 0 := by
    have hpow : ∀ᵐ x ∂(volume : Measure ℝ), ∀ j : ℕ, p ^ j * x ≤ 0 → g (p ^ j * x) = 0 :=
      ae_all_iff.mpr fun j ↦ (Measure.quasiMeasurePreserving_smul
        (volume : Measure ℝ) (pow_pos hp₀ j).ne').ae h₀
    filter_upwards [hv, hpow] with x hx hs
    intro hx₀
    rw [hx]
    have hterm (j : ℕ) : g (p ^ j * x) = 0 :=
      hs j (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hp₀.le j) hx₀)
    simp only [hterm, tsum_zero]
  let b : ℂ := ↑((1 - p⁻¹)⁻¹ : ℝ)
  have hvCell : ∀ᵐ x ∂(volume : Measure ℝ), p⁻¹ < x → v x = b * g x := by
    have hAll := ae_all_iff.mpr (frequency_exterior_shell_of_recurrence p hp g hRec)
    filter_upwards [hv, hAll] with x hx hs
    intro hxc
    rw [hx, tsum_congr (fun j ↦ hs j hxc), tsum_mul_right]
    have hr : ‖(↑(p⁻¹ : ℝ) : ℂ)‖ < 1 := by
      rwa [Complex.norm_real, Real.norm_of_nonneg hc₀.le]
    rw [tsum_geometric_of_norm_lt_one hr]
    simp only [b, Complex.ofReal_inv, Complex.ofReal_sub, Complex.ofReal_one]
  have hscaled₀ := (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) hc₀.ne').ae hv₀
  have hscaledCell := (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) hc₀.ne').ae hvCell
  refine ⟨f, ?_, ?_⟩
  · filter_upwards [Lp.coeFn_sub v (S v), onePrimeFrequencyContraction_apply_ae p hp v,
      hv₀, hscaled₀, hvCell, hscaledCell, hRec] with x hx hS hvx hvp hCell hCell' hrec
    intro hxI
    change (v - S v : ℋ) x = 0
    change S v x = _ at hS
    rw [hx, Pi.sub_apply, hS]
    by_cases hx₀ : x ≤ 0
    · change p⁻¹ * x ≤ 0 → v (p⁻¹ * x) = 0 at hvp
      rw [hvx hx₀, hvp (mul_nonpos_of_nonneg_of_nonpos hc₀.le hx₀), mul_zero, sub_self]
    · have hx₁ : 1 < x := lt_of_not_ge fun hx₁ ↦ hxI ⟨lt_of_not_ge hx₀, hx₁⟩
      have hpx : p⁻¹ < p⁻¹ * x := by simpa only [mul_one] using mul_lt_mul_of_pos_left hx₁ hc₀
      change p⁻¹ < p⁻¹ * x → v (p⁻¹ * x) = b * g (p⁻¹ * x) at hCell'
      rw [hCell (hc₁.trans hx₁), hCell' hpx, hrec hx₁]
      ring
  · have h₁ : onePrimeFrequencyResolvent p hp * (1 - S) = 1 :=
      (Units.oneSub S (norm_onePrimeFrequencyContraction_lt_one p hp)).inv_mul
    have h₂ : (1 - D) * R = 1 := (Units.oneSub D (norm_reverseDilation_lt_one p hp)).mul_inv
    have he : ((1 - D) * onePrimeFrequencyResolvent p hp) * ((1 - S) * R) = 1 := by
      rw [← mul_assoc, mul_assoc (1 - D), h₁, mul_one, h₂]
    exact congrArg (fun A : ℋ →L[ℂ] ℋ ↦ A g) he

/-- The one-prime phase identifies the zero-moment unit frequency band with
the positive-frequency functions obtained by geometrically extending the mean-zero boundary cell.
The values below the boundary cell are free. -/
theorem onePrimeFrequencyPhase_band_iff (p : ℝ) (hp : 1 < p) (g : ℋ) :
    (∃ f : ℋ, (∀ᵐ x ∂(volume : Measure ℝ), x ∉ Ioc (0 : ℝ) 1 → f x = 0) ∧
      (∫ t in (0 : ℝ)..1, f t) = 0 ∧ onePrimeFrequencyPhase p hp f = g) ↔
    (∀ᵐ x ∂(volume : Measure ℝ), x ≤ 0 → g x = 0) ∧
      (∀ᵐ x ∂(volume : Measure ℝ), 1 < x → g x = (↑(p⁻¹ : ℝ) : ℂ) * g (p⁻¹ * x)) ∧
      (∫ t in p⁻¹..1, g t) = 0 := by
  have hBand (f : ℋ) (hf : ∀ᵐ x ∂(volume : Measure ℝ), x ∉ Ioc (0 : ℝ) 1 → f x = 0) :
      ∀ᵐ x ∂(volume : Measure ℝ), 1 < x → f x = 0 :=
    hf.mono fun _ hx h₁ ↦ hx fun ht ↦ (not_lt_of_ge ht.2) h₁
  constructor
  · rintro ⟨f, hf, hMean, rfl⟩
    refine ⟨onePrimeFrequencyPhase_vanishes_nonpos p hp f ?_,
      onePrimeFrequencyPhase_exterior_recurrence p hp f (hBand f hf), ?_⟩
    · exact hf.mono fun _ hx h₀ ↦ hx fun ht ↦ (not_lt_of_ge h₀) ht.1
    · rw [onePrimeFrequencyPhase_boundary_integral p hp f (hBand f hf), hMean, smul_zero]
  · rintro ⟨h₀, hRec, hMean⟩
    obtain ⟨f, hf, rfl⟩ := onePrimeFrequencyPhase_exists_band_preimage p hp g h₀ hRec
    refine ⟨f, hf, ?_, rfl⟩
    rw [onePrimeFrequencyPhase_boundary_integral p hp f (hBand f hf)] at hMean
    exact (smul_eq_zero.mp hMean).resolve_left (sub_ne_zero.mpr (inv_lt_one_of_one_lt₀ hp).ne')

/-- The square norm of the complete exterior determines the boundary-cell
normalization. The exterior carries `1 / (1 - 1/p)` times the boundary square norm. -/
theorem onePrimeFrequency_exterior_sqNorm (p : ℝ) (hp : 1 < p) (g : ℋ)
    (hRec : ∀ᵐ x ∂(volume : Measure ℝ), 1 < x → g x = (↑(p⁻¹ : ℝ) : ℂ) * g (p⁻¹ * x)) :
    (∫ x in Ioi p⁻¹, ‖g x‖ ^ 2) = (1 - p⁻¹)⁻¹ * ∫ t in Ioc p⁻¹ 1, ‖g t‖ ^ 2 := by
  have hp₀ : 0 < p := zero_lt_one.trans hp
  have hc₀ : 0 < p⁻¹ := inv_pos.mpr hp₀
  have hc₁ : p⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp
  let a (j : ℕ) := p⁻¹ * p ^ j
  let F (x : ℝ) := ‖g x‖ ^ 2
  have ha (j : ℕ) : a (j + 1) = p ^ j := by
    change p⁻¹ * p ^ (j + 1) = p ^ j
    rw [pow_succ', ← mul_assoc, inv_mul_cancel₀ hp₀.ne', one_mul]
  have ha₀ : a 0 = p⁻¹ := by simp [a]
  have hmono : Monotone a := monotone_nat_of_le_succ fun j ↦ by
    rw [ha]
    exact mul_le_of_le_one_left (pow_nonneg hp₀.le j) hc₁.le
  have hnot : ¬ BddAbove (range a) :=
    not_bddAbove_of_tendsto_atTop ((tendsto_pow_atTop_atTop_of_one_lt hp).const_mul_atTop hc₀)
  have hunion : (⋃ j : ℕ, Ioc (a j) (a (j + 1))) = Ioi p⁻¹ := by
    simpa only [Order.succ_eq_add_one, Nat.bot_eq_zero, ha₀] using
      (iUnion_Ioc_map_succ_eq_Ioi (f := a) (fun _ ↦ hmono bot_le) hnot)
  have hint : Integrable F :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp g).aestronglyMeasurable).mp (Lp.memLp g)
  have hterm (j : ℕ) : (∫ x in Ioc (a j) (a (j + 1)), F x) =
      p⁻¹ ^ j * ∫ t in Ioc p⁻¹ 1, F t := by
    have hEq : (∫ t in Ioc p⁻¹ 1, F (p ^ j * t)) =
        (p⁻¹ ^ j) ^ 2 * ∫ t in Ioc p⁻¹ 1, F t := by
      rw [← integral_const_mul]
      apply setIntegral_congr_ae measurableSet_Ioc
      filter_upwards [frequency_exterior_shell_of_recurrence p hp g hRec j] with t ht hI
      simp only [F, ht hI.1, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hc₀.le, mul_pow]
    have hm (j : ℕ) : a j ≤ a (j + 1) := hmono (Nat.le_succ j)
    rw [← intervalIntegral.integral_of_le (hm j), ha]
    have hscale := intervalIntegral.smul_integral_comp_mul_left (f := F) (a := p⁻¹)
      (b := (1 : ℝ)) (p ^ j)
    rw [mul_one, mul_comm (p ^ j) p⁻¹] at hscale
    change (p ^ j) * (∫ t in p⁻¹..1, F (p ^ j * t)) = (∫ x in a j..p ^ j, F x) at hscale
    have hc : p ^ j * (p⁻¹ ^ j) ^ 2 = p⁻¹ ^ j := by
      rw [pow_two, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hp₀.ne', one_pow, one_mul]
    rw [← hscale, intervalIntegral.integral_of_le hc₁.le, hEq, ← mul_assoc, hc]
  rw [← hunion, integral_iUnion (fun _ ↦ measurableSet_Ioc)
    (by simpa only [Order.succ_eq_add_one] using hmono.pairwise_disjoint_on_Ioc_succ) hint.integrableOn]
  have hgeom : |p⁻¹| < 1 := by rwa [abs_of_pos hc₀]
  rw [tsum_congr hterm, tsum_mul_right, tsum_geometric_of_abs_lt_one hgeom]

end RiemannMasullo.OnePrimePW
