module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Finite normalized translation filters for the compact rational Tate wall. -/

public section

namespace Masullo.WallFilter

/-- Mellin multiplier of a finite convolution of normalized two-shift measures,
with `x` the exponential of the common displacement times the Mellin variable. -/
noncomputable def multiplier {ι : Type*} (s : Finset ι) (q : ι → ℝ) (x : ℂ) : ℂ :=
  ∏ i ∈ s, (1 - (q i : ℂ) * x) / ((1 - q i : ℝ) : ℂ)

/-- The signed measures preserve their mass. -/
theorem at_one {ι : Type*} (s : Finset ι) (q : ι → ℝ) (hq : ∀ i ∈ s, q i < 1) :
    multiplier s q 1 = 1 := by
  unfold multiplier
  apply Finset.prod_eq_one
  intro i hi
  have hn : ((1 - q i : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (sub_pos.mpr (hq i hi)).ne'
  simpa only [mul_one, Complex.ofReal_sub, Complex.ofReal_one] using div_self hn

/-- Hitting any chosen real row kills the complete product. -/
theorem at_row {ι : Type*} (s : Finset ι) (q : ι → ℝ) {i : ι} (hi : i ∈ s)
    (x : ℂ) (hx : (q i : ℂ) * x = 1) : multiplier s q x = 0 := by
  unfold multiplier
  apply Finset.prod_eq_zero hi
  simp [hx]

/-- The reverse triangle inequality on every factor gives a simultaneous lower
bound which is independent of the phase of the Mellin observation. -/
theorem radial_lower_bound {ι : Type*} (s : Finset ι) (q : ι → ℝ) (x : ℂ)
    (hq : ∀ i ∈ s, 0 ≤ q i ∧ q i < 1) (hx : ∀ i ∈ s, q i * ‖x‖ ≤ 1) :
    (∏ i ∈ s, (1 - q i * ‖x‖) / (1 - q i)) ≤ ‖multiplier s q x‖ := by
  unfold multiplier
  rw [Complex.norm_prod]
  apply Finset.prod_le_prod₀
  · intro i hi
    exact div_nonneg (sub_nonneg.mpr (hx i hi)) (sub_pos.mpr (hq i hi).2).le
  · intro i hi
    rw [norm_div, Complex.norm_of_nonneg (sub_pos.mpr (hq i hi).2).le]
    apply div_le_div_of_nonneg_right _ (sub_pos.mpr (hq i hi).2).le
    simpa only [norm_one, norm_mul, Complex.norm_of_nonneg (hq i hi).1]
      using norm_sub_norm_le (1 : ℂ) ((q i : ℂ) * x)

/-- On the closed unit disk, corresponding to the left Mellin half-plane, the
filter preserves a modulus lower bound of one at every ordinate. -/
theorem one_le_norm {ι : Type*} (s : Finset ι) (q : ι → ℝ) (x : ℂ)
    (hq : ∀ i ∈ s, 0 ≤ q i ∧ q i < 1) (hx : ‖x‖ ≤ 1) : 1 ≤ ‖multiplier s q x‖ := by
  have h (i : ι) (hi : i ∈ s) : q i * ‖x‖ ≤ q i :=
    mul_le_of_le_one_right (hq i hi).1 hx
  apply le_trans _ (radial_lower_bound s q x hq fun i hi => (h i hi).trans (hq i hi).2.le)
  apply Finset.one_le_prod₀
  intro i hi
  apply (one_le_div (sub_pos.mpr (hq i hi).2)).mpr
  exact sub_le_sub_left (h i hi) 1

/-- Normalization by the inverse first moment annihilates the selected orbital
sum exactly. All sums have finite index sets. -/
theorem center_finite_rows {ι : Type*} (s : Finset ι) (b t : ι → ℝ)
    (hm : ∑ i ∈ s, b i * t i ≠ 0) :
    ∑ i ∈ s, b i * (1 - ((∑ j ∈ s, b j) / (∑ j ∈ s, b j * t j)) * t i) = 0 := by
  let k := (∑ j ∈ s, b j) / (∑ j ∈ s, b j * t j)
  calc
    ∑ i ∈ s, b i * (1 - k * t i)
        = (∑ i ∈ s, b i) - k * ∑ i ∈ s, b i * t i := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro i hi
          ring
    _ = 0 := by rw [show k * ∑ i ∈ s, b i * t i = ∑ i ∈ s, b i from div_mul_cancel₀ _ hm, sub_self]

/-- For same-sign orbital rows above a cutoff, the added derivative costs at
most the reciprocal of that cutoff. -/
theorem inverse_mean_le {ι : Type*} (s : Finset ι) (b t : ι → ℝ) (c : ℝ)
    (hc : 0 < c) (hb : ∀ i ∈ s, 0 ≤ b i) (ht : ∀ i ∈ s, c ≤ t i)
    (hm : 0 < ∑ i ∈ s, b i) :
    0 < (∑ i ∈ s, b i) / (∑ i ∈ s, b i * t i) ∧
      (∑ i ∈ s, b i) / (∑ i ∈ s, b i * t i) ≤ 1 / c := by
  have hmin : (∑ i ∈ s, b i) * c ≤ ∑ i ∈ s, b i * t i := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (ht i hi) (hb i hi)
  have hpos : 0 < ∑ i ∈ s, b i * t i := (mul_pos hm hc).trans_le hmin
  exact ⟨div_pos hm hpos, (div_le_div_iff₀ hpos hc).mpr (by simpa using hmin)⟩

end Masullo.WallFilter

#print axioms Masullo.WallFilter.at_one
#print axioms Masullo.WallFilter.at_row
#print axioms Masullo.WallFilter.radial_lower_bound
#print axioms Masullo.WallFilter.one_le_norm

#print axioms Masullo.WallFilter.center_finite_rows
#print axioms Masullo.WallFilter.inverse_mean_le
