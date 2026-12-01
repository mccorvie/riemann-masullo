module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.Linarith

/-! # Centering reciprocal annuli along cofinal frequency paths -/

public section

open Filter Set
open scoped Topology

namespace RiemannMasullo

private theorem reciprocalAnnulus_width_mem_Icc (L : ℝ) :
    (1 + |L|)⁻¹ ∈ Icc (0 : ℝ) 1 := by
  have h : 1 ≤ 1 + |L| := le_add_of_nonneg_right (abs_nonneg L)
  exact ⟨inv_nonneg.mpr (zero_le_one.trans h), (inv_le_one₀ (zero_lt_one.trans_le h)).mpr h⟩

/-- Each fixed coordinate centered at the logarithmic frequency floor
eventually lies in the reciprocal spatial plateau. The frequency radius
may follow any cofinal route on which its ratio to the spatial radius
minus the transition width tends to zero. -/
theorem eventually_mem_reciprocalAnnulus_centered_cofinal
    (l : Filter (ℝ × ℝ)) (hl : l ≤ atTop ×ˢ atTop) (ε : ℝ × ℝ → ℝ)
    (hε : ∀ p, 0 < ε p ∧ ε p ≤ (1 + |p.1|)⁻¹)
    (hSmall : Tendsto (fun p ↦ (p.1 - ε p)⁻¹ * p.2) l (𝓝 0)) (z : ℝ) :
    ∀ᶠ p in l, Real.exp z / max 1 p.2 ∈ Icc (p.1⁻¹ + ε p) (p.1 - ε p) := by
  have hSpatial : ∀ᶠ p in l, (2 : ℝ) ≤ p.1 :=
    (tendsto_fst.mono_left hl).eventually (eventually_ge_atTop 2)
  have hBand : ∀ᶠ p in l, max 1 (Real.exp z) ≤ p.2 :=
    (tendsto_snd.mono_left hl).eventually (eventually_ge_atTop _)
  have hTwice : Tendsto (fun p ↦ 2 * ((p.1 - ε p)⁻¹ * p.2)) l (𝓝 0) := by
    simpa only [mul_zero] using hSmall.const_mul 2
  filter_upwards [hSpatial, hBand, hTwice.eventually_lt_const (Real.exp_pos z)]
    with p hSpatial hBand hRatio
  have hSpatialPos : 0 < p.1 := (by norm_num : (0 : ℝ) < 2).trans_le hSpatial
  have hBandOne : 1 ≤ p.2 := (le_max_left _ _).trans hBand
  have hBandPos : 0 < p.2 := zero_lt_one.trans_le hBandOne
  have hWidth := (hε p).2.trans (reciprocalAnnulus_width_mem_Icc p.1).2
  have hWidthInv : ε p ≤ p.1⁻¹ :=
    (hε p).2.trans (inv_anti₀ hSpatialPos
      ((le_abs_self p.1).trans (le_add_of_nonneg_left zero_le_one)))
  have hInner : 0 < p.1 - ε p := by linarith
  have hInv : p.1⁻¹ ≤ (p.1 - ε p)⁻¹ :=
    inv_anti₀ hInner (sub_le_self _ (hε p).1.le)
  rw [max_eq_right hBandOne]
  constructor
  · apply (le_div_iff₀ hBandPos).mpr
    calc
      (p.1⁻¹ + ε p) * p.2 ≤ ((p.1 - ε p)⁻¹ + (p.1 - ε p)⁻¹) * p.2 :=
        mul_le_mul_of_nonneg_right (add_le_add hInv (hWidthInv.trans hInv)) hBandPos.le
      _ = 2 * ((p.1 - ε p)⁻¹ * p.2) := by rw [← two_mul, mul_assoc]
      _ ≤ Real.exp z := hRatio.le
  · exact ((div_le_one₀ hBandPos).mpr ((le_max_right _ _).trans hBand)).trans (by linarith)

/-- The square root of the relative frequency transition width tends to
zero on any cofinal radius filter with bounded widths. -/
theorem tendsto_sqrt_reciprocalAnnulus_width_div_cofinal
    (l : Filter (ℝ × ℝ)) (hl : l ≤ atTop ×ˢ atTop) (ε : ℝ × ℝ → ℝ)
    (hε : ∀ p, 0 < ε p ∧ ε p ≤ (1 + |p.1|)⁻¹) :
    Tendsto (fun p ↦ Real.sqrt (ε p / max 1 p.2)) l (𝓝 0) := by
  have hBand : Tendsto (fun p : ℝ × ℝ ↦ max 1 p.2) l atTop :=
    tendsto_atTop_mono (fun p ↦ le_max_right 1 p.2) (tendsto_snd.mono_left hl)
  have hRatio : Tendsto (fun p ↦ ε p / max 1 p.2) l (𝓝 0) := by
    refine squeeze_zero
      (fun p ↦ div_nonneg (hε p).1.le (zero_le_one.trans (le_max_left _ _)))
      ?_ hBand.inv_tendsto_atTop
    intro p
    change ε p / max 1 p.2 ≤ (max 1 p.2)⁻¹
    rw [← one_div (max 1 p.2)]
    exact div_le_div_of_nonneg_right
      ((hε p).2.trans (reciprocalAnnulus_width_mem_Icc p.1).2)
      (zero_le_one.trans (le_max_left _ _))
  simpa only [Real.sqrt_zero] using hRatio.sqrt

/-- Each fixed logarithmic coordinate, shifted by `-log (sqrt L)`, eventually
lies in the plateau of the reciprocal annulus of spatial radius `L`. -/
theorem eventually_mem_reciprocalAnnulus_centered_sqrt (z : ℝ) :
    ∀ᶠ L : ℝ in atTop, Real.exp z / Real.sqrt L ∈
      Icc (L⁻¹ + (1 + |L|)⁻¹) (L - (1 + |L|)⁻¹) := by
  have hSmall : Tendsto (fun L : ℝ ↦ 2 * (Real.sqrt L)⁻¹) atTop (𝓝 0) := by
    simpa only [Pi.inv_apply, mul_zero] using Real.tendsto_sqrt_atTop.inv_tendsto_atTop.const_mul 2
  have hRootLarge : ∀ᶠ L : ℝ in atTop, Real.exp z ≤ Real.sqrt L :=
    Real.tendsto_sqrt_atTop.eventually (eventually_ge_atTop (Real.exp z))
  filter_upwards [eventually_ge_atTop (2 : ℝ), hSmall.eventually_lt_const (Real.exp_pos z),
    hRootLarge] with L hL hLo hHi
  have hLpos : 0 < L := (by norm_num : (0 : ℝ) < 2).trans_le hL
  have hSqrt : 0 < Real.sqrt L := Real.sqrt_pos.mpr hLpos
  have hWidthInv : (1 + |L|)⁻¹ ≤ L⁻¹ :=
    inv_anti₀ hLpos ((le_abs_self L).trans (le_add_of_nonneg_left zero_le_one))
  have hInvMul : L⁻¹ * Real.sqrt L = (Real.sqrt L)⁻¹ := by
    calc
      L⁻¹ * Real.sqrt L = (Real.sqrt L * Real.sqrt L)⁻¹ * Real.sqrt L := by
        rw [Real.mul_self_sqrt hLpos.le]
      _ = (Real.sqrt L)⁻¹ := by
        rw [mul_inv_rev, mul_assoc, inv_mul_cancel₀ hSqrt.ne', mul_one]
  constructor
  · apply (le_div_iff₀ hSqrt).mpr
    calc
      (L⁻¹ + (1 + |L|)⁻¹) * Real.sqrt L ≤ (L⁻¹ + L⁻¹) * Real.sqrt L :=
        mul_le_mul_of_nonneg_right (add_le_add le_rfl hWidthInv) hSqrt.le
      _ = 2 * (Real.sqrt L)⁻¹ := by rw [← two_mul, mul_assoc, hInvMul]
      _ ≤ Real.exp z := hLo.le
  · exact ((div_le_one₀ hSqrt).mpr hHi).trans (by
      linarith [(reciprocalAnnulus_width_mem_Icc L).2])

/-- The square root of the relative frequency transition width tends to zero
along the square-root frequency path. -/
theorem tendsto_sqrt_reciprocalAnnulus_width_div_sqrt :
    Tendsto (fun L : ℝ ↦ Real.sqrt ((1 + |L|)⁻¹ / Real.sqrt L)) atTop (𝓝 0) := by
  have hInv : Tendsto (fun L : ℝ ↦ (Real.sqrt L)⁻¹) atTop (𝓝 0) :=
    Real.tendsto_sqrt_atTop.inv_tendsto_atTop
  have hRatio : Tendsto (fun L : ℝ ↦ (1 + |L|)⁻¹ / Real.sqrt L) atTop (𝓝 0) := by
    refine squeeze_zero
      (fun L ↦ div_nonneg (reciprocalAnnulus_width_mem_Icc L).1 (Real.sqrt_nonneg L)) ?_ hInv
    intro L
    rw [← one_div (Real.sqrt L)]
    exact div_le_div_of_nonneg_right (reciprocalAnnulus_width_mem_Icc L).2 (Real.sqrt_nonneg L)
  simpa only [Real.sqrt_zero] using hRatio.sqrt

end RiemannMasullo
