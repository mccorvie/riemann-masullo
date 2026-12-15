module

public import RiemannMasullo.ForMathlib.Analysis.Complex.ExpSumUniqueness
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Recovering a discrete divisor from integer resolvent samples

Vanishing integer Cauchy-transform samples imply that every summable coefficient
is zero. Telescoping adjacent regularized samples gives an emptiness criterion,
also stated directly for shift-by-two samples at the even integers. -/

public section
open Set Filter MeasureTheory Topology
open scoped Polynomial
namespace MasulloSampling

private abbrev K := Icc (0 : ℝ) 1

private theorem real_moments {g : ℝ → ℝ} (hg : ContinuousOn g K)
    (h : ∀ n : ℕ, (∫ x in K, x ^ n * g x) = 0) : EqOn g 0 K := by
  have hp (p : ℝ[X]) : (∫ x in K, p.eval x * g x) = 0 := by
    induction p using Polynomial.induction_on' with
    | add p q ih jh =>
      have hI (r : ℝ[X]) : IntegrableOn (fun x ↦ r.eval x * g x) K :=
        (r.continuous.continuousOn.mul hg).integrableOn_compact isCompact_Icc
      simp only [Polynomial.eval_add, add_mul, integral_add (hI p) (hI q), ih, jh, add_zero]
    | monomial n c =>
      simp only [Polynomial.eval_monomial, mul_assoc, integral_const_mul, h, mul_zero]
  have hi : IntegrableOn (fun x ↦ g x * g x) K :=
    (hg.mul hg).integrableOn_compact isCompact_Icc
  have bound (ε : ℝ) (he : 0 < ε) :
      (∫ x in K, g x * g x) ≤ ε * ∫ x in K, |g x| := by
    obtain ⟨p, hnear⟩ := exists_polynomial_near_of_continuousOn 0 1 g hg ε he
    have hj : IntegrableOn (fun x ↦ p.eval x * g x) K :=
      (p.continuous.continuousOn.mul hg).integrableOn_compact isCompact_Icc
    calc
      _ = ∫ x in K, (g x - p.eval x) * g x := by
        simp only [sub_mul, integral_sub hi hj, hp, sub_zero]
      _ ≤ ∫ x in K, ε * |g x| := by
        apply setIntegral_mono_on ((hg.sub p.continuous.continuousOn).mul hg
          |>.integrableOn_compact isCompact_Icc)
          ((continuousOn_const.mul hg.abs).integrableOn_compact isCompact_Icc) measurableSet_Icc
        intro x hx
        exact (le_abs_self _).trans (by
          change |(g x - p.eval x) * g x| ≤ ε * |g x|
          rw [abs_mul, abs_sub_comm]
          exact mul_le_mul_of_nonneg_right (hnear x hx).le (abs_nonneg _))
      _ = _ := integral_const_mul _ _
  have lim := (tendsto_id (x := 𝓝 (0 : ℝ))).mul_const (∫ x in K, |g x|)
  have le := ge_of_tendsto (lim.mono_left nhdsWithin_le_nhds)
    (mem_of_superset (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0) (fun ε hε ↦ bound ε hε))
  have hzero := (integral_eq_zero_iff_of_nonneg (fun x ↦ mul_self_nonneg (g x)) hi).mp
    (le_antisymm (by simpa using le) (integral_nonneg fun x ↦ mul_self_nonneg (g x)))
  apply Measure.eqOn_Icc_of_ae_eq volume zero_ne_one _ hg continuousOn_const
  filter_upwards [hzero] with x hx
  exact mul_self_eq_zero.mp hx

/-- Integer Cauchy-transform samples determine summable coefficients on an
injectively indexed discrete set of complex sites with real parts at most
one half. Vanishing at every integer starting at two forces each coefficient
to vanish. -/
theorem integer_resolvent_unique {ι : Type*} [Countable ι] (w b : ι → ℂ)
    (hw : Function.Injective w) (hd : ∀ z : ℂ, ∀ᶠ u in 𝓝[≠] z, u ∉ range w)
    (hr : ∀ i, (w i).re ≤ 1/2) (hb : Summable b)
    (samples : ∀ n : ℕ, HasSum (fun i ↦ b i / ((n : ℂ) + 2 - w i)) 0) :
    ∀ i, b i = 0 := by
  let a (n : ℕ) (i : ι) := (n : ℂ) + 1 - w i
  let f (n : ℕ) (i : ι) (x : ℝ) := b i * (x : ℂ) ^ a n i
  have ha (n i) : 0 < (a n i).re := by
    simp only [a, Complex.sub_re, Complex.add_re, Complex.natCast_re, Complex.one_re]
    linarith [hr i, Nat.cast_nonneg (α := ℝ) n]
  have hc (n i) : Continuous (f n i) :=
    continuous_const.mul (Complex.continuous_ofReal_cpow_const (ha n i))
  have bd (n i) (x : ℝ) (hx : x ∈ K) : ‖f n i x‖ ≤ ‖b i‖ := by
    dsimp only [f]
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_nonneg hx.1 (ha n i).ne']
    exact mul_le_of_le_one_right (norm_nonneg _) (Real.rpow_le_one hx.1 hx.2 (ha n i).le)
  let g (x : ℝ) := ∑' i, f 0 i x
  have hg : ContinuousOn g K := continuousOn_tsum (fun i ↦ (hc 0 i).continuousOn) hb.norm (bd 0)
  have moment (n : ℕ) : (∫ x in K, x ^ n • g x) = 0 := by
    have hi (i) : IntegrableOn (f n i) K :=
      (hc n i).continuousOn.integrableOn_compact isCompact_Icc
    have hsum : Summable fun i ↦ ∫ x in K, ‖f n i x‖ := by
      apply hb.norm.of_norm_bounded
      intro i
      have h := norm_setIntegral_le_of_norm_le_const (f := fun x ↦ ‖f n i x‖)
        (μ := volume) (s := K) isCompact_Icc.measure_lt_top (C := ‖b i‖)
        (fun x hx ↦ by simpa using bd n i x hx)
      simpa [K, Measure.real] using h
    have hv (i : ι) : (∫ x in K, f n i x) = b i / ((n : ℂ) + 2 - w i) := by
      have hn : a n i + 1 ≠ 0 := by
        intro he
        have h := congrArg Complex.re he
        simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at h
        linarith [ha n i]
      rw [show (∫ x in K, f n i x) = b i * ∫ x in (0:ℝ)..1, (x : ℂ) ^ a n i by
        rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
        exact integral_const_mul _ _]
      rw [integral_cpow (r := a n i) (Or.inl (by linarith [ha n i])),
        Complex.ofReal_one, Complex.ofReal_zero, Complex.one_cpow,
        Complex.zero_cpow hn, sub_zero, mul_one_div]
      congr 1
      dsimp [a]
      ring
    have hs := hasSum_integral_of_summable_integral_norm hi hsum
    simp only [hv] at hs
    rw [← hs.unique (samples n)]
    rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro x hx
    dsimp only [g]
    rw [← tsum_const_smul'']
    apply tsum_congr
    intro i
    have he : a n i = (n : ℂ) + a 0 i := by dsimp [a]; push_cast; ring
    simp only [f, he, Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hx.1.ne'),
      Complex.cpow_natCast, Complex.real_smul, Complex.ofReal_pow]
    ring
  have component (L : ℂ →L[ℝ] ℝ) : EqOn (fun x ↦ L (g x)) 0 K := by
    apply real_moments (L.continuous.comp_continuousOn hg)
    intro n
    have hh := L.integral_comp_comm (μ := volume.restrict K) (φ := fun x : ℝ ↦ x ^ n • g x)
      (((continuous_id.pow n).continuousOn.smul hg).integrableOn_compact isCompact_Icc)
    simpa only [Function.comp_apply, map_smul, smul_eq_mul, moment, map_zero] using hh
  apply RiemannMasullo.eq_zero_of_hasSum_exp_eq_zero w b hw hd hr hb
  intro y hy
  let x := Real.exp (-y)
  have hx : x ∈ K := ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr hy)⟩
  have hzero : g x = 0 := Complex.ext (component Complex.reCLM hx) (component Complex.imCLM hx)
  have term (i) : f 0 i x = (x : ℂ) * (b i * Complex.exp (w i * y)) := by
    have xp : 0 < x := Real.exp_pos _
    dsimp only [f]
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr xp.ne'),
      ← Complex.ofReal_log xp.le, Real.log_exp]
    simp only [a, Nat.cast_zero, zero_add, Complex.ofReal_neg]
    rw [show -(y : ℂ) * (1 - w i) = -y + w i * y by ring, Complex.exp_add]
    rw [show (x : ℂ) = Complex.exp (-y) by simp [x, Complex.ofReal_exp]]
    ring
  have hs := (Summable.of_norm_bounded hb.norm (fun i ↦ bd 0 i x hx)).hasSum
  change HasSum (fun i ↦ f 0 i x) (g x) at hs
  rw [hzero] at hs
  have hxn : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  simpa only [term, ← mul_assoc, inv_mul_cancel₀ hxn, one_mul, mul_zero] using
    hs.mul_left (x : ℂ)⁻¹

#print axioms integer_resolvent_unique

/-- A discrete family in the open left half-plane with nonzero weights is
empty if its consecutive integer resolvent differences sum to zero.
Telescoping produces the summability input for integer sampling. -/
theorem empty_of_adjacent_samples {ι : Type*} [Countable ι] (v m : ι → ℂ)
    (hv : Function.Injective v) (hd : ∀ z : ℂ, ∀ᶠ u in 𝓝[≠] z, u ∉ range v)
    (hr : ∀ i, (v i).re < 0) (hm : ∀ i, m i ≠ 0)
    (h : ∀ n : ℕ, HasSum (fun i ↦
      m i / ((n : ℂ) - v i) - m i / (((n + 1 : ℕ) : ℂ) - v i)) 0) : IsEmpty ι := by
  let q (n : ℕ) (i : ι) := m i / ((n : ℂ) - v i)
  have chain (k j : ℕ) : HasSum (fun i ↦ q k i - q (k+j) i) 0 := by
    induction j with
    | zero => simp
    | succ j ih =>
      have H := ih.add (h (k+j))
      rw [zero_add] at H
      apply H.congr_fun
      intro i
      change q k i - q (k+j+1) i = q k i - q (k+j) i + (q (k+j) i - q (k+j+1) i)
      ring
  have den (n : ℕ) (i : ι) : (n : ℂ) - v i ≠ 0 := by
    intro e
    have e' := congrArg Complex.re (sub_eq_zero.mp e)
    simp only [Complex.natCast_re] at e'
    linarith [hr i, Nat.cast_nonneg (α := ℝ) n]
  have secant (k n : ℕ) (hkn : k < n) :
      HasSum (fun i ↦ m i / (((k : ℂ) - v i) * ((n : ℂ) - v i))) 0 := by
    have H := chain k (n-k)
    rw [Nat.add_sub_of_le hkn.le] at H
    have H' := H.mul_right (((n : ℂ) - k)⁻¹)
    rw [zero_mul] at H'
    have hne : (n : ℂ) - k ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hkn.ne')
    apply H'.congr_fun
    intro i
    dsimp only [q]
    field_simp [den k i, den n i, hne]
    ring
  let b (i : ι) := m i / (((0 : ℂ) - v i) * (1 - v i))
  have hb : Summable b := by simpa [b] using (secant 0 1 (by decide)).summable
  have obs (n : ℕ) : HasSum (fun i ↦ b i / ((n : ℂ) + 2 - v i)) 0 := by
    have H := (secant 0 (n+2) (by omega)).sub (secant 1 (n+2) (by omega))
    rw [sub_zero] at H
    apply H.congr_fun
    intro i
    have d₀ : (0 : ℂ) - v i ≠ 0 := by simpa using den 0 i
    have d₁ : (1 : ℂ) - v i ≠ 0 := by simpa using den 1 i
    have d₂ : (n : ℂ) + 2 - v i ≠ 0 := by exact_mod_cast den (n+2) i
    simp only [b, Nat.cast_zero, Nat.cast_one, Nat.cast_add, Nat.cast_ofNat]
    field_simp [d₀, d₁, d₂]
    ring
  have H := integer_resolvent_unique v b hv hd (fun i ↦ by linarith [hr i]) hb obs
  refine ⟨fun i ↦ (div_ne_zero (hm i) (mul_ne_zero (den 0 i) (den 1 i))) ?_⟩
  simpa [b] using H i

#print axioms empty_of_adjacent_samples

/-- Vanishing of the shift-by-two regularized resolvent at the even integers
starting at two rules out every nonzero coefficient in a discrete divisor.
The punctured-neighborhood hypothesis is on the original, unscaled sites. -/
theorem empty_of_even_resolvent_samples {ι : Type*} [Countable ι] (w m : ι → ℂ)
    (hw : Function.Injective w) (hd : ∀ z : ℂ, ∀ᶠ u in 𝓝[≠] z, u ∉ range w)
    (hr : ∀ i, (w i).re ≤ 1/2) (hm : ∀ i, m i ≠ 0)
    (h : ∀ n : ℕ, HasSum (fun i ↦
      m i / (2 + 2 * (n : ℂ) - w i) - m i / (4 + 2 * (n : ℂ) - w i)) 0) :
    IsEmpty ι := by
  let v (i : ι) := w i / 2 - 1
  let L (z : ℂ) := 2 + 2 * z
  have invSite (i : ι) : L (v i) = w i := by dsimp [L, v]; ring
  have inj : Function.Injective L := by
    intro x y he
    change (2 : ℂ) + 2 * x = 2 + 2 * y at he
    exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) (add_left_cancel he)
  have hinj : Function.Injective v := by
    intro i j hij
    apply hw
    rw [← invSite i, ← invSite j, hij]
  have hdisc (z : ℂ) : ∀ᶠ u in 𝓝[≠] z, u ∉ range v := by
    have hcont : Continuous L := continuous_const.add (continuous_const.mul continuous_id)
    have hmap : Tendsto L (𝓝[≠] z) (𝓝[≠] (L z)) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin (a := z) (s := {z}ᶜ)] with u hu
      exact fun he => hu (inj he)
    filter_upwards [hmap (hd (L z))] with u hu
    rintro ⟨i, rfl⟩
    exact hu ⟨i, (invSite i).symm⟩
  have hneg (i : ι) : (v i).re < 0 := by
    norm_num [v, Complex.div_re, Complex.normSq_apply]
    linarith [hr i]
  apply empty_of_adjacent_samples v m hinj hdisc hneg hm
  have rescale (t : ℂ) (i : ι) :
      m i / (t - v i) = 2 * (m i / (2 + 2 * t - w i)) := by
    rw [show t - v i = (2 + 2 * t - w i) / 2 by dsimp [v]; ring, div_div_eq_mul_div]
    ring
  intro n
  have hs := (h n).mul_left (2 : ℂ)
  rw [mul_zero] at hs
  apply hs.congr_fun
  intro i
  rw [rescale, rescale, Nat.cast_add, Nat.cast_one]
  rw [show (2 : ℂ) + 2 * ((n : ℂ) + 1) - w i = 4 + 2 * (n : ℂ) - w i by ring]
  ring

#print axioms empty_of_even_resolvent_samples

end MasulloSampling
