module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! # Uniqueness of coefficients of exponential sums on a half-line

If `∑ i, b i * exp (w i * y) = 0` for every `y ≥ 0`, where the frequencies `w i` are distinct,
have no accumulation point in `ℂ` and real parts at most `1/2`, and the coefficients are
summable, then every coefficient vanishes.

The growth form: if the sum is only `o(exp (α y))` as `y → ∞`, then every coefficient whose
frequency has real part at least `α` vanishes, and conversely.
-/

public section

open Filter Topology Set MeasureTheory

namespace RiemannMasullo

/-- A set without accumulation points in `ℂ` is closed and countable. -/
private theorem expSum_range_closed_countable {ι : Type*} (w : ι → ℂ)
    (hdisc : ∀ z : ℂ, ∀ᶠ u in 𝓝[≠] z, u ∉ Set.range w) :
    IsClosed (range w) ∧ (range w).Countable := by
  have h : IsClosed (range w) ∧ IsDiscrete (range w) :=
    isClosed_and_discrete_iff.2 fun x => Filter.disjoint_principal_right.2 (hdisc x)
  exact ⟨h.1, h.1.isLindelof.countable_of_isDiscrete h.2⟩

private theorem expSum_norm_div_le {a x : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hx : ρ ≤ ‖x‖) :
    ‖a / x‖ ≤ ‖a‖ * (1 / ρ) := by
  rw [norm_div, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (by rw [one_div]; exact inv_anti₀ hρ hx) (norm_nonneg _)

private theorem expSum_aux_dist {x z w : ℂ} {r : ℝ} (h1 : dist x z < r / 2) (h2 : r ≤ dist w z) :
    r / 2 ≤ ‖x - w‖ := by
  rw [← dist_eq_norm]
  have := dist_triangle w x z
  rw [dist_comm w x] at this
  linarith

/-- Laplace transform step: the resolvent sum vanishes on `Re z > 1/2`. -/
private theorem expSum_resolvent_eq_zero {ι : Type*} [Countable ι] (w b : ι → ℂ)
    (hre : ∀ i, (w i).re ≤ 1 / 2) (hb : Summable b)
    (h : ∀ y : ℝ, 0 ≤ y → HasSum (fun i ↦ b i * Complex.exp (w i * y)) 0)
    (z : ℂ) (hz : 1 / 2 < z.re) :
    ∑' i, b i / (z - w i) = 0 := by
  set F : ι → ℝ → ℂ := fun i y => b i * Complex.exp ((w i - z) * y) with hF
  have hlt : ∀ i, (w i - z).re < 0 := fun i => by simp; linarith [hre i]
  have hint : ∀ i, Integrable (F i) (volume.restrict (Ioi 0)) := fun i =>
    (integrableOn_exp_mul_complex_Ioi (hlt i) 0).const_mul (b i)
  have hval : ∀ i, ∫ y in Ioi (0:ℝ), F i y = b i / (z - w i) := by
    intro i
    simp only [F]
    rw [integral_const_mul, integral_exp_mul_complex_Ioi (hlt i)]
    have h1 : w i - z ≠ 0 := fun h0 => by have := hlt i; rw [h0] at this; simp at this
    have h2 : z - w i ≠ 0 := fun h0 => h1 (by rw [← neg_sub, h0, neg_zero])
    field_simp
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    ring
  have hnorm : ∀ i, ∫ y in Ioi (0:ℝ), ‖F i y‖ = ‖b i‖ * (1 / (z.re - (w i).re)) := by
    intro i
    have : ∀ y : ℝ, ‖F i y‖ = ‖b i‖ * Real.exp ((w i - z).re * y) := by
      intro y; simp [F, Complex.norm_exp]
    simp_rw [this]
    rw [integral_const_mul, integral_exp_mul_Ioi (hlt i)]
    congr 1
    simp only [mul_zero, Real.exp_zero, Complex.sub_re]
    rw [neg_div, ← div_neg, neg_sub]
  have hsum : Summable fun i => ∫ y in Ioi (0:ℝ), ‖F i y‖ := by
    simp_rw [hnorm]
    refine (hb.norm.mul_right (1 / (z.re - 1 / 2))).of_nonneg_of_le (fun i => ?_) (fun i => ?_)
    · have := hre i
      exact mul_nonneg (norm_nonneg _) (by rw [one_div]; exact inv_nonneg.2 (by linarith))
    · have := hre i
      gcongr
  have key := integral_tsum_of_summable_integral_norm hint hsum
  simp_rw [hval] at key
  rw [key]
  refine setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_
  have : ∀ i, F i y = Complex.exp (-z * y) * (b i * Complex.exp (w i * y)) := by
    intro i
    simp only [F, sub_eq_add_neg, add_mul, Complex.exp_add, neg_mul]
    ring
  simp_rw [this, tsum_mul_left, (h y (le_of_lt hy)).tsum_eq, mul_zero]

/-- The resolvent sum is holomorphic off the (closed) range of `w`. -/
private theorem expSum_resolvent_differentiableOn {ι : Type*} (w b : ι → ℂ) (hb : Summable b)
    (hcl : IsClosed (range w)) :
    DifferentiableOn ℂ (fun z => ∑' i, b i / (z - w i)) (range w)ᶜ := by
  intro z hz
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hcl.isOpen_compl z hz
  have hfar : ∀ i, r ≤ dist (w i) z := fun i => by
    by_contra hcon
    exact hball (Metric.mem_ball.2 (not_le.1 hcon)) ⟨i, rfl⟩
  have hd : DifferentiableOn ℂ (fun z => ∑' i, b i / (z - w i)) (Metric.ball z (r / 2)) := by
    refine Complex.differentiableOn_tsum_of_summable_norm
      (F := fun i x => b i / (x - w i)) (u := fun i => ‖b i‖ * (1 / (r / 2)))
      (hb.norm.mul_right _) (fun i => ?_) Metric.isOpen_ball (fun i x hx => ?_)
    · have hne : ∀ x ∈ Metric.ball z (r / 2), x - w i ≠ 0 := fun x hx h0 => by
        have := expSum_aux_dist (Metric.mem_ball.1 hx) (hfar i)
        rw [h0, norm_zero] at this
        linarith
      exact (differentiableOn_const (b i)).div (differentiableOn_id.sub_const (w i)) hne
    · exact expSum_norm_div_le (by linarith) (expSum_aux_dist (Metric.mem_ball.1 hx) (hfar i))
  exact (hd.differentiableAt (Metric.ball_mem_nhds z (by linarith))).differentiableWithinAt

/-- Uniqueness of coefficients of an exponential sum on a half-line. Let the frequencies `w i`
be distinct, have no accumulation point in `ℂ`, and satisfy `Re (w i) ≤ 1/2`. If the
coefficients `b` are summable and `∑ i, b i * exp (w i * y) = 0` for every `y ≥ 0`, then every
`b i` is zero. The proof takes a Laplace transform for `Re z > 1/2`, which gives
`∑ i, b i / (z - w i) = 0`, extends this to the complement of the frequencies by the identity
theorem, and lets `z` tend to each frequency. -/
theorem eq_zero_of_hasSum_exp_eq_zero {ι : Type*} (w : ι → ℂ) (b : ι → ℂ)
    (hw : Function.Injective w)
    (hdisc : ∀ z : ℂ, ∀ᶠ u in nhdsWithin z {z}ᶜ, u ∉ Set.range w)
    (hre : ∀ i, (w i).re ≤ 1 / 2)
    (hb : Summable b)
    (h : ∀ y : ℝ, 0 ≤ y → HasSum (fun i ↦ b i * Complex.exp (w i * y)) 0) :
    ∀ i, b i = 0 := by
  classical
  obtain ⟨hcl, hcount⟩ := expSum_range_closed_countable w hdisc
  have hre' : ∀ i, (w i).re ≤ 1 / 2 := hre
  have : Countable ι := by
    have := hcount.to_subtype
    exact Function.Injective.countable (f := fun i => (⟨w i, i, rfl⟩ : range w))
      fun a b hab => hw (congrArg Subtype.val hab)
  set R : ℂ → ℂ := fun z => ∑' i, b i / (z - w i) with hR
  have hU : IsPreconnected (range w)ᶜ :=
    (hcount.isConnected_compl_of_one_lt_rank (by simp [Complex.rank_real_complex])).isPreconnected
  have han : AnalyticOnNhd ℂ R (range w)ᶜ :=
    (expSum_resolvent_differentiableOn w b hb hcl).analyticOnNhd hcl.isOpen_compl
  have h1 : (1 : ℂ) ∈ (range w)ᶜ := by
    rintro ⟨i, hi⟩
    have := hre' i
    rw [hi] at this
    norm_num at this
  have hev : ∀ᶠ z in 𝓝 (1 : ℂ), R z = 0 := by
    have hopen : IsOpen {z : ℂ | 1 / 2 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds (by norm_num : (1 : ℂ) ∈ {z : ℂ | 1 / 2 < z.re})] with z hz
    exact expSum_resolvent_eq_zero w b hre' hb h z hz
  have hzero := han.eqOn_zero_of_preconnected_of_frequently_eq_zero hU h1
    (hev.filter_mono nhdsWithin_le_nhds).frequently
  intro i₀
  obtain ⟨ε, hε, hεball⟩ := Metric.eventually_nhds_iff.1
    (eventually_nhdsWithin_iff.1 (hdisc (w i₀)))
  have hfar : ∀ i, i ≠ i₀ → ε ≤ dist (w i) (w i₀) := fun i hi => by
    by_contra hcon
    exact hεball (not_le.1 hcon) (fun h0 => hi (hw h0)) ⟨i, rfl⟩
  set C := (∑' i, ‖b i‖) * (1 / (ε / 2)) with hC
  have hbound : ∀ δ : ℝ, δ ∈ Ioo 0 (ε / 2) → ‖b i₀‖ ≤ δ * C := by
    rintro δ ⟨hδ0, hδε⟩
    set z : ℂ := w i₀ + δ with hz
    have hzw : z - w i₀ = δ := by rw [hz]; ring
    have hdist : dist z (w i₀) = δ := by
      rw [dist_eq_norm, hzw, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ0]
    have hzU : z ∈ (range w)ᶜ :=
      hεball (by rw [hdist]; linarith) (fun h0 => by
        rw [h0, dist_self] at hdist; linarith)
    have hRz : R z = 0 := hzero hzU
    have hfar' : ∀ i, i ≠ i₀ → ε / 2 ≤ ‖z - w i‖ := fun i hi => by
      have := hfar i hi
      have := expSum_aux_dist (x := z) (z := w i₀) (w := w i) (r := ε) (by rw [hdist]; linarith) this
      exact this
    have hsumm : Summable fun i => b i / (z - w i) := by
      refine Summable.of_norm_bounded (g := fun i => ‖b i‖ * (1 / δ)) (hb.norm.mul_right _)
        fun i => ?_
      by_cases hi : i = i₀
      · subst hi
        exact expSum_norm_div_le hδ0 (by rw [hzw, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ0])
      · exact expSum_norm_div_le hδ0 (by linarith [hfar' i hi])
    have hsplit := hsumm.tsum_eq_add_tsum_ite i₀
    have hS : ‖∑' i, if i = i₀ then 0 else b i / (z - w i)‖ ≤ C := by
      rw [hC, ← tsum_mul_right]
      refine tsum_of_norm_bounded (hb.norm.mul_right (1 / (ε / 2))).hasSum fun i => ?_
      · by_cases hi : i = i₀
        · simp only [hi, ite_true, norm_zero]
          exact mul_nonneg (norm_nonneg _) (by positivity)
        · simp only [hi, ite_false]
          exact expSum_norm_div_le (by linarith) (hfar' i hi)
    have h0 : b i₀ / (z - w i₀) = -∑' i, if i = i₀ then 0 else b i / (z - w i) := by
      have : R z = ∑' i, b i / (z - w i) := rfl
      rw [hRz, hsplit] at this
      linear_combination -this
    have hn : ‖b i₀‖ / δ ≤ C := by
      have := congrArg norm h0
      rw [norm_neg, norm_div, hzw, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ0] at this
      rw [this]; exact hS
    rw [div_le_iff₀ hδ0] at hn
    linarith
  have hlim : Tendsto (fun δ : ℝ => δ * C) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun δ : ℝ => δ * C) (𝓝 0) (𝓝 (0 * C)) :=
      (continuous_id.mul continuous_const).tendsto 0
    rw [zero_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hle : ‖b i₀‖ ≤ 0 :=
    ge_of_tendsto hlim (Filter.mem_of_superset (Ioo_mem_nhdsGT (half_pos hε))
      fun δ hδ => hbound δ hδ)
  exact norm_le_zero_iff.1 hle

/-- An open right half-plane with a countable set removed is preconnected. -/
private theorem expSum_halfPlane_diff_isPreconnected (α : ℝ) {s : Set ℂ} (hs : s.Countable) :
    IsPreconnected ({z : ℂ | α < z.re} ∩ sᶜ) := by
  set φ : ℂ → ℂ := fun z => ((α + Real.exp z.re : ℝ) : ℂ) + (z.im : ℂ) * Complex.I with hφ
  have hφc : Continuous φ := by
    simp only [hφ]
    fun_prop
  have hre : ∀ z, (φ z).re = α + Real.exp z.re := fun z => by simp [hφ, Complex.exp_ofReal_re]
  have him : ∀ z, (φ z).im = z.im := fun z => by simp [hφ]
  have hφi : Function.Injective φ := fun a b h => by
    have h1 : α + Real.exp a.re = α + Real.exp b.re := by rw [← hre a, ← hre b, h]
    have h2 : a.im = b.im := by rw [← him a, ← him b, h]
    exact Complex.ext (Real.exp_injective (add_left_cancel h1)) h2
  have hpre : (φ ⁻¹' s).Countable := hs.preimage_of_injOn hφi.injOn
  have hconn : IsPreconnected (φ ⁻¹' s)ᶜ :=
    (hpre.isConnected_compl_of_one_lt_rank (by simp [Complex.rank_real_complex])).isPreconnected
  have himg : φ '' (φ ⁻¹' s)ᶜ = {z : ℂ | α < z.re} ∩ sᶜ := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨?_, hx⟩
      change α < (φ x).re
      rw [hre]
      linarith [Real.exp_pos x.re]
    · rintro ⟨hz, hzs⟩
      have hz' : 0 < z.re - α := sub_pos.2 hz
      have hx : φ ⟨Real.log (z.re - α), z.im⟩ = z := by
        apply Complex.ext
        · rw [hre, Real.exp_log hz']
          ring
        · rw [him]
      exact ⟨⟨Real.log (z.re - α), z.im⟩, by change φ _ ∉ s; rw [hx]; exact hzs, hx⟩
  rw [← himg]
  exact hconn.image φ hφc.continuousOn

/-- Laplace transform step with a sum: for `Re z > 1/2` the resolvent sum is the Laplace transform
of the exponential sum. -/
private theorem expSum_resolvent_eq_integral {ι : Type*} [Countable ι] (w b : ι → ℂ)
    (hre : ∀ i, (w i).re ≤ 1 / 2) (hb : Summable b) (S : ℝ → ℂ)
    (h : ∀ y : ℝ, 0 ≤ y → HasSum (fun i ↦ b i * Complex.exp (w i * y)) (S y))
    (z : ℂ) (hz : 1 / 2 < z.re) :
    ∑' i, b i / (z - w i) = ∫ y in Ioi (0:ℝ), S y * Complex.exp (-z * y) := by
  set F : ι → ℝ → ℂ := fun i y => b i * Complex.exp ((w i - z) * y) with hF
  have hlt : ∀ i, (w i - z).re < 0 := fun i => by simp; linarith [hre i]
  have hint : ∀ i, Integrable (F i) (volume.restrict (Ioi 0)) := fun i =>
    (integrableOn_exp_mul_complex_Ioi (hlt i) 0).const_mul (b i)
  have hval : ∀ i, ∫ y in Ioi (0:ℝ), F i y = b i / (z - w i) := by
    intro i
    simp only [F]
    rw [integral_const_mul, integral_exp_mul_complex_Ioi (hlt i)]
    have h1 : w i - z ≠ 0 := fun h0 => by have := hlt i; rw [h0] at this; simp at this
    have h2 : z - w i ≠ 0 := fun h0 => h1 (by rw [← neg_sub, h0, neg_zero])
    field_simp
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    ring
  have hnorm : ∀ i, ∫ y in Ioi (0:ℝ), ‖F i y‖ = ‖b i‖ * (1 / (z.re - (w i).re)) := by
    intro i
    have : ∀ y : ℝ, ‖F i y‖ = ‖b i‖ * Real.exp ((w i - z).re * y) := by
      intro y; simp [F, Complex.norm_exp]
    simp_rw [this]
    rw [integral_const_mul, integral_exp_mul_Ioi (hlt i)]
    congr 1
    simp only [mul_zero, Real.exp_zero, Complex.sub_re]
    rw [neg_div, ← div_neg, neg_sub]
  have hsum : Summable fun i => ∫ y in Ioi (0:ℝ), ‖F i y‖ := by
    simp_rw [hnorm]
    refine (hb.norm.mul_right (1 / (z.re - 1 / 2))).of_nonneg_of_le (fun i => ?_) (fun i => ?_)
    · have := hre i
      exact mul_nonneg (norm_nonneg _) (by rw [one_div]; exact inv_nonneg.2 (by linarith))
    · have := hre i
      gcongr
  have key := integral_tsum_of_summable_integral_norm hint hsum
  simp_rw [hval] at key
  rw [key]
  refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
  have : ∀ i, F i y = Complex.exp (-z * y) * (b i * Complex.exp (w i * y)) := by
    intro i
    simp only [F, sub_eq_add_neg, add_mul, Complex.exp_add, neg_mul]
    ring
  simp_rw [this, tsum_mul_left, (h y (le_of_lt hy)).tsum_eq]
  ring

/-- Growth form of the uniqueness of coefficients of an exponential sum on a half-line. Let the
frequencies `w i` be distinct, have no accumulation point in `ℂ`, and satisfy `Re (w i) ≤ 1/2`, and
let the coefficients `b` be summable. If the sum `S y = ∑ i, b i * exp (w i * y)`, `y ≥ 0`, is
`o(exp (α y))` as `y → ∞` (for every `ε > 0`, eventually `‖S y‖ ≤ ε * exp (α y)`), then
`b i = 0` for every frequency with `α ≤ Re (w i)`, a frequency
with `Re (w i) = α` included. The proof takes the Laplace transform of `S`, which is holomorphic
on `α < Re z` and equals `∑ i, b i / (z - w i)` for `Re z > 1/2`, extends the equality to the
half-plane minus the frequencies by the identity theorem, and lets `z` tend to a frequency
horizontally; on the edge `Re (w i) = α` the transform is `o(1 / (Re z - α))`. -/
theorem eq_zero_of_hasSum_exp_isLittleO {ι : Type*} (w : ι → ℂ) (b : ι → ℂ)
    (hw : Function.Injective w)
    (hdisc : ∀ z : ℂ, ∀ᶠ u in nhdsWithin z {z}ᶜ, u ∉ Set.range w)
    (hre : ∀ i, (w i).re ≤ 1 / 2)
    (hb : Summable b) (S : ℝ → ℂ) {α : ℝ}
    (h : ∀ y : ℝ, 0 ≤ y → HasSum (fun i ↦ b i * Complex.exp (w i * y)) (S y))
    (hS : ∀ ε : ℝ, 0 < ε → ∀ᶠ y : ℝ in atTop, ‖S y‖ ≤ ε * Real.exp (α * y)) :
    ∀ i, α ≤ (w i).re → b i = 0 := by
  classical
  obtain ⟨hcl, hcount⟩ := expSum_range_closed_countable w hdisc
  have : Countable ι := by
    have := hcount.to_subtype
    exact Function.Injective.countable (f := fun i => (⟨w i, i, rfl⟩ : range w))
      fun a b hab => hw (congrArg Subtype.val hab)
  set B : ℝ := ∑' i, ‖b i‖ with hB
  have hB0 : 0 ≤ B := tsum_nonneg fun i => norm_nonneg _
  have hterm : ∀ (i : ι) (y Y : ℝ), 0 ≤ y → y ≤ Y →
      ‖b i * Complex.exp (w i * y)‖ ≤ ‖b i‖ * Real.exp (Y / 2) := by
    intro i y Y hy hyY
    rw [norm_mul, Complex.norm_exp]
    have h1 : (w i * (y : ℂ)).re ≤ Y / 2 := by
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      nlinarith [hre i]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h1) (norm_nonneg _)
  have hSle : ∀ y : ℝ, 0 ≤ y → ‖S y‖ ≤ B * Real.exp (y / 2) := by
    intro y hy
    rw [← (h y hy).tsum_eq, hB, ← tsum_mul_right]
    exact tsum_of_norm_bounded (hb.norm.mul_right _).hasSum fun i => hterm i y y hy le_rfl
  have hSm : AEStronglyMeasurable S (volume.restrict (Ioi (0 : ℝ))) := by
    have hcont : ContinuousOn S (Ici (0 : ℝ)) := by
      intro y hy
      have hc : ContinuousOn (fun x : ℝ => ∑' i, b i * Complex.exp (w i * x)) (Icc 0 (y + 1)) :=
        continuousOn_tsum (u := fun i => ‖b i‖ * Real.exp ((y + 1) / 2))
          (fun i => by fun_prop) (hb.norm.mul_right _) (fun i x hx => hterm i x (y + 1) hx.1 hx.2)
      have heq : EqOn S (fun x : ℝ => ∑' i, b i * Complex.exp (w i * x)) (Icc 0 (y + 1)) :=
        fun x hx => ((h x hx.1).tsum_eq).symm
      have hc' : ContinuousWithinAt S (Icc 0 (y + 1)) y :=
        (hc.congr heq) y ⟨hy, by linarith⟩
      refine hc'.mono_of_mem_nhdsWithin ?_
      refine Filter.mem_of_superset (inter_mem_nhdsWithin (Ici 0) (Iio_mem_nhds (lt_add_one y)))
        fun x hx => ⟨hx.1, le_of_lt hx.2⟩
    exact (hcont.aestronglyMeasurable measurableSet_Ici).mono_measure
      (Measure.restrict_mono Ioi_subset_Ici_self le_rfl)
  -- a global bound `‖S y‖ ≤ K * exp (α y)` on `y ≥ 0`
  obtain ⟨K, hK0, hK⟩ : ∃ K : ℝ, 0 ≤ K ∧ ∀ y : ℝ, 0 ≤ y → ‖S y‖ ≤ K * Real.exp (α * y) := by
    obtain ⟨Y0, hY0⟩ := eventually_atTop.1 (hS 1 one_pos)
    set Y1 : ℝ := max Y0 0 with hY1
    have hY1pos : 0 ≤ Y1 := le_max_right _ _
    refine ⟨1 + B * Real.exp (Y1 / 2) * Real.exp (|α| * Y1), by positivity, fun y hy => ?_⟩
    rcases le_or_gt Y1 y with hyY | hyY
    · have h1 := hY0 y ((le_max_left _ _).trans hyY)
      rw [one_mul] at h1
      have h2 : 0 ≤ B * Real.exp (Y1 / 2) * Real.exp (|α| * Y1) * Real.exp (α * y) := by positivity
      linarith
    · have h1 : ‖S y‖ ≤ B * Real.exp (Y1 / 2) :=
        (hSle y hy).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hB0)
      have h2 : 1 ≤ Real.exp (|α| * Y1) * Real.exp (α * y) := by
        rw [← Real.exp_add]
        refine Real.one_le_exp ?_
        have h3 : -|α| ≤ α := neg_abs_le α
        nlinarith [abs_nonneg α]
      have h4 : B * Real.exp (Y1 / 2) ≤
          B * Real.exp (Y1 / 2) * (Real.exp (|α| * Y1) * Real.exp (α * y)) :=
        le_mul_of_one_le_right (by positivity) h2
      have h5 : 0 ≤ Real.exp (α * y) := (Real.exp_pos _).le
      nlinarith
  set G : ℂ → ℂ := fun z => ∫ y in Ioi (0 : ℝ), S y * Complex.exp (-z * y) with hG
  have hnormF : ∀ (z : ℂ) (y : ℝ), ‖S y * Complex.exp (-z * y)‖ = ‖S y‖ * Real.exp (-z.re * y) := by
    intro z y
    rw [norm_mul, Complex.norm_exp]
    congr 2
    simp
  -- the Laplace transform is holomorphic on `α < Re z`
  have hGd : ∀ z₀ : ℂ, α < z₀.re → DifferentiableAt ℂ G z₀ := by
    intro z₀ hz₀
    set c : ℝ := (z₀.re - α) / 3 with hc
    have hcpos : 0 < c := by rw [hc]; linarith
    have hmeas : ∀ z : ℂ, AEStronglyMeasurable (fun y : ℝ => S y * Complex.exp (-z * y))
        (volume.restrict (Ioi (0 : ℝ))) := fun z =>
      hSm.mul (Continuous.aestronglyMeasurable (by fun_prop))
    have hint : Integrable (fun y : ℝ => S y * Complex.exp (-z₀ * y))
        (volume.restrict (Ioi (0 : ℝ))) := by
      refine Integrable.mono' (g := fun y : ℝ => K * Real.exp (-c * y))
        ((integrableOn_exp_mul_Ioi (neg_lt_zero.2 hcpos) 0).const_mul K) (hmeas z₀) ?_
      refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun y hy => ?_)
      have hy0 : (0 : ℝ) ≤ y := le_of_lt hy
      rw [hnormF]
      calc ‖S y‖ * Real.exp (-z₀.re * y) ≤ K * Real.exp (α * y) * Real.exp (-z₀.re * y) :=
            mul_le_mul_of_nonneg_right (hK y hy0) (Real.exp_pos _).le
        _ = K * Real.exp (α * y + -z₀.re * y) := by rw [mul_assoc, ← Real.exp_add]
        _ ≤ K * Real.exp (-c * y) := by
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hK0
            rw [hc]; nlinarith
    have hmeas' : AEStronglyMeasurable (fun y : ℝ => S y * (Complex.exp (-z₀ * y) * (-(y : ℂ))))
        (volume.restrict (Ioi (0 : ℝ))) :=
      hSm.mul (Continuous.aestronglyMeasurable (by fun_prop))
    have hbound : ∀ᵐ y ∂(volume.restrict (Ioi (0 : ℝ))), ∀ z ∈ Metric.ball z₀ c,
        ‖S y * (Complex.exp (-z * y) * (-(y : ℂ)))‖ ≤ K * (1 / c) * Real.exp (-c * y) := by
      refine (ae_restrict_iff' measurableSet_Ioi).2
        (Filter.Eventually.of_forall fun y hy z hz => ?_)
      have hy0 : (0 : ℝ) ≤ y := le_of_lt hy
      have hzre : z₀.re - c < z.re := by
        have h1 : |z.re - z₀.re| ≤ ‖z - z₀‖ := by
          rw [← Complex.sub_re]; exact Complex.abs_re_le_norm _
        have h2 : ‖z - z₀‖ < c := by rw [← dist_eq_norm]; exact Metric.mem_ball.1 hz
        linarith [(abs_le.1 h1).1]
      have hyexp : y ≤ (1 / c) * Real.exp (c * y) := by
        have h1 : c * y ≤ Real.exp (c * y) := by linarith [Real.add_one_le_exp (c * y)]
        rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hcpos]
        linarith
      rw [← mul_assoc, norm_mul, hnormF, norm_neg, Complex.norm_real, Real.norm_of_nonneg hy0]
      calc ‖S y‖ * Real.exp (-z.re * y) * y
          ≤ K * Real.exp (α * y) * Real.exp (-z.re * y) * ((1 / c) * Real.exp (c * y)) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_right (hK y hy0) (Real.exp_pos _).le) hyexp hy0
              (by positivity)
        _ = K * (1 / c) * Real.exp (α * y + -z.re * y + c * y) := by
            rw [Real.exp_add, Real.exp_add]; ring
        _ ≤ K * (1 / c) * Real.exp (-c * y) := by
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
            rw [hc] at hzre ⊢; nlinarith
    have hdiff : ∀ᵐ y ∂(volume.restrict (Ioi (0 : ℝ))), ∀ z ∈ Metric.ball z₀ c,
        HasDerivAt (fun z : ℂ => S y * Complex.exp (-z * y))
          (S y * (Complex.exp (-z * y) * (-(y : ℂ)))) z := by
      refine Filter.Eventually.of_forall fun y z _ => ?_
      have h1 : HasDerivAt (fun z : ℂ => -z * (y : ℂ)) (-(y : ℂ)) z := by
        simpa using ((hasDerivAt_id z).neg.mul_const (y : ℂ))
      exact (h1.cexp).const_mul (S y)
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun (z : ℂ) (y : ℝ) => S y * Complex.exp (-z * y))
      (F' := fun (z : ℂ) (y : ℝ) => S y * (Complex.exp (-z * y) * (-(y : ℂ))))
      (bound := fun y : ℝ => K * (1 / c) * Real.exp (-c * y))
      (Metric.ball_mem_nhds z₀ hcpos) (Filter.Eventually.of_forall hmeas) hint hmeas' hbound
      ((integrableOn_exp_mul_Ioi (neg_lt_zero.2 hcpos) 0).const_mul _) hdiff).2.differentiableAt
  -- near a frequency on or to the right of the line `Re z = α` the transform is small
  have hGle : ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 ≤ M ∧ ∀ z : ℂ, α < z.re →
      ‖G z‖ ≤ ε * (1 / (z.re - α)) + M := by
    intro ε hε
    obtain ⟨Y0, hY0⟩ := eventually_atTop.1 (hS ε hε)
    set Y1 : ℝ := max Y0 0 with hY1
    refine ⟨K * Real.exp Y1, by positivity, fun z hz => ?_⟩
    set d : ℝ := z.re - α with hd
    have hdpos : 0 < d := sub_pos.2 hz
    have hgi : Integrable
        (fun y : ℝ => ε * Real.exp (-d * y) + K * Real.exp Y1 * Real.exp (-(d + 1) * y))
        (volume.restrict (Ioi (0 : ℝ))) :=
      ((integrableOn_exp_mul_Ioi (neg_lt_zero.2 hdpos) 0).const_mul ε).add
        ((integrableOn_exp_mul_Ioi (neg_lt_zero.2 (by linarith : (0 : ℝ) < d + 1)) 0).const_mul _)
    have hle : ∀ᵐ y ∂(volume.restrict (Ioi (0 : ℝ))), ‖S y * Complex.exp (-z * y)‖ ≤
        ε * Real.exp (-d * y) + K * Real.exp Y1 * Real.exp (-(d + 1) * y) := by
      refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun y hy => ?_)
      have hy0 : (0 : ℝ) ≤ y := le_of_lt hy
      rw [hnormF]
      have hexp : Real.exp (α * y) * Real.exp (-z.re * y) = Real.exp (-d * y) := by
        rw [← Real.exp_add, hd]; congr 1; ring
      rcases le_or_gt Y1 y with hyY | hyY
      · have h1 := hY0 y ((le_max_left _ _).trans hyY)
        have h2 : ‖S y‖ * Real.exp (-z.re * y) ≤ ε * Real.exp (-d * y) := by
          rw [← hexp, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        have h3 : 0 ≤ K * Real.exp Y1 * Real.exp (-(d + 1) * y) := by positivity
        linarith
      · have h1 : ‖S y‖ * Real.exp (-z.re * y) ≤ K * Real.exp (-d * y) := by
          rw [← hexp, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (hK y hy0) (Real.exp_pos _).le
        have h2 : Real.exp (-d * y) ≤ Real.exp Y1 * Real.exp (-(d + 1) * y) := by
          rw [← Real.exp_add]
          exact Real.exp_le_exp.2 (by nlinarith)
        have h3 : K * Real.exp (-d * y) ≤ K * Real.exp Y1 * Real.exp (-(d + 1) * y) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h2 hK0
        have h4 : 0 ≤ ε * Real.exp (-d * y) := by positivity
        linarith
    have hint := norm_integral_le_of_norm_le hgi hle
    have hval : ∫ y in Ioi (0 : ℝ),
        (ε * Real.exp (-d * y) + K * Real.exp Y1 * Real.exp (-(d + 1) * y))
        = ε * (1 / d) + K * Real.exp Y1 * (1 / (d + 1)) := by
      rw [integral_add ((integrableOn_exp_mul_Ioi (neg_lt_zero.2 hdpos) 0).const_mul ε)
        ((integrableOn_exp_mul_Ioi (neg_lt_zero.2 (by linarith : (0 : ℝ) < d + 1)) 0).const_mul _),
        integral_const_mul, integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.2 hdpos),
        integral_exp_mul_Ioi (neg_lt_zero.2 (by linarith : (0 : ℝ) < d + 1))]
      simp only [mul_zero, Real.exp_zero]
      rw [neg_div_neg_eq, neg_div_neg_eq]
    have hlast : K * Real.exp Y1 * (1 / (d + 1)) ≤ K * Real.exp Y1 := by
      refine mul_le_of_le_one_right (by positivity) ?_
      rw [div_le_one (by linarith)]; linarith
    calc ‖G z‖ ≤ ε * (1 / d) + K * Real.exp Y1 * (1 / (d + 1)) := by rw [← hval]; exact hint
      _ ≤ ε * (1 / d) + K * Real.exp Y1 := by linarith
  intro i₀ hi₀
  set R : ℂ → ℂ := fun z => ∑' i, b i / (z - w i) with hR
  set U : Set ℂ := {z : ℂ | α < z.re} ∩ (range w)ᶜ with hU
  have hUopen : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter hcl.isOpen_compl
  have hUpre : IsPreconnected U := expSum_halfPlane_diff_isPreconnected α hcount
  have hRan : AnalyticOnNhd ℂ R U :=
    ((expSum_resolvent_differentiableOn w b hb hcl).mono inter_subset_right).analyticOnNhd hUopen
  have hGan : AnalyticOnNhd ℂ G U :=
    DifferentiableOn.analyticOnNhd (fun z hz => (hGd z hz.1).differentiableWithinAt) hUopen
  have h1U : (1 : ℂ) ∈ U := by
    refine ⟨?_, ?_⟩
    · change α < (1 : ℂ).re
      rw [Complex.one_re]; linarith [hre i₀]
    · rintro ⟨i, hi⟩
      have := hre i
      rw [hi] at this
      norm_num at this
  have hev : R =ᶠ[𝓝 (1 : ℂ)] G := by
    have hopen : IsOpen {z : ℂ | 1 / 2 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds (by norm_num : (1 : ℂ) ∈ {z : ℂ | 1 / 2 < z.re})] with z hz
    exact expSum_resolvent_eq_integral w b hre hb S h z hz
  have hEq : EqOn R G U := hRan.eqOn_of_preconnected_of_eventuallyEq hGan hUpre h1U hev
  obtain ⟨ρ, hρ, hρball⟩ := Metric.eventually_nhds_iff.1
    (eventually_nhdsWithin_iff.1 (hdisc (w i₀)))
  have hfar : ∀ i, i ≠ i₀ → ρ ≤ dist (w i) (w i₀) := fun i hi => by
    by_contra hcon
    exact hρball (not_le.1 hcon) (fun h0 => hi (hw h0)) ⟨i, rfl⟩
  set C : ℝ := B * (1 / (ρ / 2)) with hC
  have hsmall : ∀ ε : ℝ, 0 < ε → ‖b i₀‖ ≤ ε := by
    intro ε hε
    obtain ⟨M, hM0, hM⟩ := hGle ε hε
    have hbound : ∀ δ : ℝ, δ ∈ Ioo 0 (ρ / 2) → ‖b i₀‖ ≤ ε + δ * (M + C) := by
      rintro δ ⟨hδ0, hδρ⟩
      set z : ℂ := w i₀ + δ with hz
      have hzw : z - w i₀ = δ := by rw [hz]; ring
      have hdist : dist z (w i₀) = δ := by
        rw [dist_eq_norm, hzw, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ0]
      have hzre : z.re = (w i₀).re + δ := by rw [hz]; simp
      have hzU : z ∈ U :=
        ⟨by change α < z.re; rw [hzre]; linarith,
          hρball (by rw [hdist]; linarith) (fun h0 => by rw [h0, dist_self] at hdist; linarith)⟩
      have hRz : R z = G z := hEq hzU
      have hfar' : ∀ i, i ≠ i₀ → ρ / 2 ≤ ‖z - w i‖ := fun i hi =>
        expSum_aux_dist (x := z) (z := w i₀) (w := w i) (r := ρ) (by rw [hdist]; linarith)
          (hfar i hi)
      have hsumm : Summable fun i => b i / (z - w i) := by
        refine Summable.of_norm_bounded (g := fun i => ‖b i‖ * (1 / δ)) (hb.norm.mul_right _)
          fun i => ?_
        by_cases hi : i = i₀
        · subst hi
          exact expSum_norm_div_le hδ0
            (by rw [hzw, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ0])
        · exact expSum_norm_div_le hδ0 (by linarith [hfar' i hi])
      have hsplit := hsumm.tsum_eq_add_tsum_ite i₀
      have hSn : ‖∑' i, if i = i₀ then 0 else b i / (z - w i)‖ ≤ C := by
        rw [hC, hB, ← tsum_mul_right]
        refine tsum_of_norm_bounded (hb.norm.mul_right (1 / (ρ / 2))).hasSum fun i => ?_
        by_cases hi : i = i₀
        · simp only [hi, ite_true, norm_zero]
          exact mul_nonneg (norm_nonneg _) (by positivity)
        · simp only [hi, ite_false]
          exact expSum_norm_div_le (by linarith) (hfar' i hi)
      have h0 : b i₀ / (z - w i₀) = G z - ∑' i, if i = i₀ then 0 else b i / (z - w i) := by
        have h1 : R z = ∑' i, b i / (z - w i) := rfl
        rw [hRz, hsplit] at h1
        linear_combination -h1
      have hGz : ‖G z‖ ≤ ε * (1 / δ) + M := by
        have h1 := hM z hzU.1
        have h2 : (1 : ℝ) / (z.re - α) ≤ 1 / δ := by
          rw [hzre]
          exact one_div_le_one_div_of_le hδ0 (by linarith)
        nlinarith
      have hn : ‖b i₀‖ / δ ≤ ε * (1 / δ) + M + C := by
        have h1 := congrArg norm h0
        rw [norm_div, hzw, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ0] at h1
        rw [h1]
        exact (norm_sub_le _ _).trans (add_le_add hGz hSn)
      rw [div_le_iff₀ hδ0] at hn
      have h3 : (ε * (1 / δ) + M + C) * δ = ε + δ * (M + C) := by
        field_simp
        ring
      linarith
    have hlim : Tendsto (fun δ : ℝ => ε + δ * (M + C)) (𝓝[>] 0) (𝓝 ε) := by
      have h1 : Tendsto (fun δ : ℝ => ε + δ * (M + C)) (𝓝 0) (𝓝 (ε + 0 * (M + C))) :=
        (continuous_const.add (continuous_id.mul continuous_const)).tendsto 0
      rw [zero_mul, add_zero] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    exact ge_of_tendsto hlim (Filter.mem_of_superset (Ioo_mem_nhdsGT (half_pos hρ))
      fun δ hδ => hbound δ hδ)
  have hle : ‖b i₀‖ ≤ 0 := le_of_forall_pos_le_add fun ε hε => by
    rw [zero_add]; exact hsmall ε hε
  exact norm_le_zero_iff.1 hle

/-- Converse of `eq_zero_of_hasSum_exp_isLittleO`. If the coefficients are summable and every
frequency with a nonzero coefficient has real part less than `α`, then the exponential sum is
`o(exp (α y))` as `y → ∞`: for every `ε > 0`, eventually `‖S y‖ ≤ ε * exp (α * y)`. -/
theorem hasSum_exp_isLittleO_of_re_lt {ι : Type*} (w : ι → ℂ) (b : ι → ℂ) (hb : Summable b)
    (S : ℝ → ℂ) {α : ℝ}
    (h : ∀ y : ℝ, 0 ≤ y → HasSum (fun i ↦ b i * Complex.exp (w i * y)) (S y))
    (hlt : ∀ i, b i ≠ 0 → (w i).re < α) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ y : ℝ in atTop, ‖S y‖ ≤ ε * Real.exp (α * y) := by
  intro ε hε
  have hterm : ∀ i, Tendsto (fun y : ℝ => b i * Complex.exp ((w i - α) * y)) atTop (𝓝 0) := by
    intro i
    by_cases hbi : b i = 0
    · simp [hbi]
    · have ha : (w i - (α : ℂ)).re < 0 := by
        simp only [Complex.sub_re, Complex.ofReal_re]
        linarith [hlt i hbi]
      have h1 : Tendsto (fun y : ℝ => Complex.exp ((w i - α) * y)) atTop (𝓝 0) := by
        simpa [Complex.tendsto_exp_nhds_zero_iff] using
          tendsto_const_nhds.neg_mul_atTop ha tendsto_id
      simpa using h1.const_mul (b i)
  have hbd : ∀ᶠ y : ℝ in atTop, ∀ i, ‖b i * Complex.exp ((w i - α) * y)‖ ≤ ‖b i‖ := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with y hy i
    by_cases hbi : b i = 0
    · simp [hbi]
    · rw [norm_mul, Complex.norm_exp]
      refine mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.2 ?_)
      have ha : (w i).re - α < 0 := by linarith [hlt i hbi]
      simp only [Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
        sub_zero]
      nlinarith
  have key : Tendsto (fun y : ℝ => ∑' i, b i * Complex.exp ((w i - α) * y)) atTop
      (𝓝 (∑' _ : ι, (0 : ℂ))) :=
    tendsto_tsum_of_dominated_convergence hb.norm hterm hbd
  rw [tsum_zero] at key
  have hev := (Metric.tendsto_nhds.1 key) ε hε
  filter_upwards [hev, eventually_ge_atTop (0 : ℝ)] with y hy hy0
  have hsum : ∑' i, b i * Complex.exp ((w i - α) * y) = Complex.exp (-(α : ℂ) * y) * S y := by
    rw [← (h y hy0).tsum_eq, ← tsum_mul_left]
    refine tsum_congr fun i => ?_
    rw [sub_mul, sub_eq_add_neg, Complex.exp_add]
    ring_nf
  rw [dist_zero_right, hsum, norm_mul, Complex.norm_exp] at hy
  have hre : (-(α : ℂ) * (y : ℂ)).re = -(α * y) := by simp
  rw [hre, Real.exp_neg] at hy
  have hpos : 0 < Real.exp (α * y) := Real.exp_pos _
  rw [inv_mul_lt_iff₀ hpos] at hy
  linarith

/-- Bounded form of `eq_zero_of_hasSum_exp_isLittleO`. If the exponential sum is bounded on
`y ≥ 0`, every coefficient whose frequency has positive real part is zero. -/
theorem eq_zero_of_hasSum_exp_bounded {ι : Type*} (w : ι → ℂ) (b : ι → ℂ)
    (hw : Function.Injective w)
    (hdisc : ∀ z : ℂ, ∀ᶠ u in nhdsWithin z {z}ᶜ, u ∉ Set.range w)
    (hre : ∀ i, (w i).re ≤ 1 / 2)
    (hb : Summable b) (S : ℝ → ℂ) {W : ℝ}
    (h : ∀ y : ℝ, 0 ≤ y → HasSum (fun i ↦ b i * Complex.exp (w i * y)) (S y))
    (hS : ∀ y : ℝ, 0 ≤ y → ‖S y‖ ≤ W) :
    ∀ i, 0 < (w i).re → b i = 0 := by
  intro i hi
  refine eq_zero_of_hasSum_exp_isLittleO w b hw hdisc hre hb S (α := (w i).re) h
    (fun ε hε => ?_) i le_rfl
  have ht : Tendsto (fun y : ℝ => ε * Real.exp ((w i).re * y)) atTop atTop :=
    (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hi)).const_mul_atTop hε
  filter_upwards [ht.eventually_ge_atTop W, eventually_ge_atTop (0 : ℝ)] with y hy hy0
  exact (hS y hy0).trans hy

end RiemannMasullo
