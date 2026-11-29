module

public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Support
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # A low-pass Bessel kernel and a probe that pairs with it

This file is pure analysis. It formalizes the analytic core of mrshu's note 21, "A nonzero
discrepancy for the matched weighted two-ended reconstruction" (issue #5571, comment
7255916395), which concerns §12.3, p. 514, and (12.5.1.4), p. 520. The note cites comment
7250772017 (the local wall calculation) and comment 7251093338 (the global two-ended
calculation) for the traces in which the kernel below arises. Nothing from those two comments is
formalized here, and the library does not define the traces they compute.

Write `c_n = 2 (-1)^n π^{2n} / (n! (n-1)!)` for `n ≥ 1`. In Lean the index is shifted by one:
`lowPassBesselCoeff n` is `c_{n+1}`. The file defines

* `lowPassProfile t = ∑_{n ≥ 1} c_n e^{-2nt}` (by the series of `J₁` this is
  `-2π e^{-t} J₁(2π e^{-t})`; that identity is neither proved nor used);
* `lowPassH r = e^{r/2} ∑_{n,m ≥ 1} c_n c_m e^{2nr} / (4(n+m)²)`, the note's kernel `H`;
* `probeLaplace k z = ∫ k(r) e^{zr} dr`, the note's `K`.

## Main results

* `summable_lowPassTerm`: the double series converges absolutely at every `r`.
* `lowPassH_zero_eq_integral`, `lowPassH_zero_pos`: `H(0) = ∫₀^∞ t f(t)² dt > 0`.
* `exists_lowPassH_le_exp`: `|H(r)| ≤ C e^{5r/2}` for `r ≤ 0`.
* `analyticOnNhd_lowPassH`: `H` is real analytic on the line.
* `exists_lowPassH_iteratedDeriv_two_sub_ne_zero`: `H'' - H/4` does not vanish identically on
  `(-log 2, 0)`, so there `H` is not of the form `A e^{r/2} + B e^{-r/2}`.
* `probeLaplace_iteratedDeriv_two_sub`, `integral_iteratedDeriv_two_sub_mul_lowPassH`:
  integration by parts for `k = ψ'' - ψ/4`.
* `exists_probe_polarMoments_eq_zero_integral_mul_lowPassH_ne_zero`: a smooth `ψ` with compact
  support in `(-log 2, 0)` such that `k = ψ'' - ψ/4` has `K(1/2) = K(-1/2) = 0`, vanishes at every
  `±log n` with `n ≥ 1`, and has `∫ k H ≠ 0`.

## What this file does not establish

In the note, `-∫ k H` is the limit, as `β ↑ 1/2` along generic half-widths, of the difference
`L_β - G_β` of a matched weighted local trace and a two-ended global trace, and `∫ k H` is the
limit of an observed low-pass Bessel crossing. None of these objects is defined in Lean, and
nothing here says that `H` arises from them. The file proves only that the scalar `∫ k H` is
nonzero for a probe whose polar moments vanish. It does not prove that any two traces differ.

## Route

`H(r) = ∑_{n ≥ 1} a_n e^{(2n + 1/2) r}` with `a_n = c_n ∑_{m ≥ 1} c_m / (4(n+m)²)`. The bound
`|c_n| ≤ 2π² (π²)^{n-1} / (n-1)!` makes every series `∑ |a_n| Rⁿ` converge, so `H`, its
derivatives and `H'' - H/4` are `e^{5r/2}` times entire power series in `e^{2r}`. If `H'' - H/4`
vanished on `(-log 2, 0)`, the identity theorem would make every `a_n` zero, against `H(0) > 0`.
The note argues instead from the decay `O(e^{5r/2})` and analyticity; the decay is proved here
but not used. The probe `ψ` comes from `IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero`, and
`∫ k H = ∫ ψ (H'' - H/4)` is proved term by term.
-/

@[expose] public noncomputable section

open Real MeasureTheory Set Filter Topology
open scoped ContDiff

namespace RiemannMasullo

/-- The coefficient `c_{n+1} = 2 (-1)^(n+1) π^(2(n+1)) / ((n+1)! n!)`, so that
`lowPassBesselCoeff n` is the note's `c_{n+1}`.
Reconstruction: the Bessel coefficients of mrshu's note 21 (#5571, comment 7255916395, which cites
comments 7250772017 and 7251093338); the paper has no such coefficients. -/
def lowPassBesselCoeff (n : ℕ) : ℝ :=
  2 * (-1) ^ (n + 1) * π ^ (2 * (n + 1)) / ((n + 1).factorial * n.factorial)

/-- The profile `f(t) = ∑_{n ≥ 1} c_n e^{-2nt}`.
Reconstruction: from mrshu's note 21 (#5571, comment 7255916395, which cites comments 7250772017 and
7251093338), where `H(0) = ∫₀^∞ t f(t)² dt` is used for positivity. -/
def lowPassProfile (t : ℝ) : ℝ :=
  ∑' n : ℕ, lowPassBesselCoeff n * Real.exp (-2 * (n + 1) * t)

/-- The `(n, m)` term `c_{n+1} c_{m+1} e^{2(n+1)r} / (4 (n+m+2)²)` of the double series for `H`.
Reconstruction: from mrshu's note 21 (#5571, comment 7255916395, which cites comments 7250772017 and
7251093338). -/
def lowPassTerm (r : ℝ) (p : ℕ × ℕ) : ℝ :=
  lowPassBesselCoeff p.1 * lowPassBesselCoeff p.2 * Real.exp (2 * (p.1 + 1) * r) /
    (4 * ((p.1 + 1 : ℝ) + (p.2 + 1)) ^ 2)

/-- The kernel `H(r) = e^{r/2} ∑_{n,m ≥ 1} c_n c_m e^{2nr} / (4(n+m)²)`, a `tsum` over `ℕ × ℕ`
with indices shifted by one.
Reconstruction: in mrshu's note 21 (#5571, comment 7255916395), `∫ k H` is the limit of the observed
low-pass Bessel crossing of the matched weighted local trace, with the `n = 0` polar direction
removed; for the traces the note relies on comments 7250772017 and 7251093338. Here `H` is only
defined, and that derivation is not formalized. -/
def lowPassH (r : ℝ) : ℝ :=
  Real.exp (r / 2) * ∑' p : ℕ × ℕ, lowPassTerm r p

/-- The two-sided Laplace transform `K(z) = ∫ k(r) e^{zr} dr` of a real function, a Bochner
integral (so `0` when the integrand is not integrable).
Reconstruction: the transform `K` of mrshu's note 21 (#5571, comment 7255916395, which cites
comments 7250772017 and 7251093338). -/
def probeLaplace (k : ℝ → ℝ) (z : ℂ) : ℂ :=
  ∫ r : ℝ, (k r : ℂ) * Complex.exp (z * r)

section ExpSeries

/-- Coefficients `d` for which every series `∑ |d n| R^n`, `R ≥ 0`, converges. -/
private def EntireCoeff (d : ℕ → ℝ) : Prop :=
  ∀ R : ℝ, 0 ≤ R → Summable fun n ↦ |d n| * R ^ n

/-- The exponent `2(n+1) + 1/2` of the `n`-th term of `H`. -/
private def expo (n : ℕ) : ℝ := 2 * (n + 1) + 1 / 2

/-- The series `∑ d n e^{(2(n+1) + 1/2) r}`. -/
private def expSeries (d : ℕ → ℝ) (r : ℝ) : ℝ :=
  ∑' n, d n * Real.exp (expo n * r)

private lemma expo_pos (n : ℕ) : 0 < expo n := by
  simp only [expo]; positivity

private lemma expo_le (n : ℕ) : expo n ≤ 5 / 2 * 2 ^ n := by
  have h : (n : ℝ) + 1 ≤ 2 ^ n := by exact_mod_cast Nat.succ_le_of_lt n.lt_two_pow_self
  simp only [expo]
  nlinarith

private lemma exp_expo_mul (n : ℕ) (r : ℝ) :
    Real.exp (expo n * r) = Real.exp (5 / 2 * r) * Real.exp (2 * r) ^ n := by
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  simp only [expo]
  ring

private lemma EntireCoeff.summable_abs {d : ℕ → ℝ} (hd : EntireCoeff d) :
    Summable fun n ↦ |d n| := by
  simpa using hd 1 zero_le_one

private lemma EntireCoeff.summable_abs_exp {d : ℕ → ℝ} (hd : EntireCoeff d) (r : ℝ) :
    Summable fun n ↦ |d n| * Real.exp (expo n * r) := by
  refine ((hd _ (Real.exp_pos (2 * r)).le).mul_left (Real.exp (5 / 2 * r))).congr fun n ↦ ?_
  rw [exp_expo_mul]
  ring

private lemma EntireCoeff.summable_exp {d : ℕ → ℝ} (hd : EntireCoeff d) (r : ℝ) :
    Summable fun n ↦ d n * Real.exp (expo n * r) :=
  Summable.of_norm <| (hd.summable_abs_exp r).congr fun n ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]

private lemma EntireCoeff.mul_of_abs_le {d e : ℕ → ℝ} (hd : EntireCoeff d) {C K : ℝ}
    (hK : 0 ≤ K) (he : ∀ n, |e n| ≤ C * K ^ n) : EntireCoeff fun n ↦ d n * e n := by
  intro R hR
  refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_)
    ((hd (K * R) (by positivity)).mul_left C)
  rw [abs_mul, mul_pow]
  calc |d n| * |e n| * R ^ n ≤ |d n| * (C * K ^ n) * R ^ n := by gcongr; exact he n
    _ = C * (|d n| * (K ^ n * R ^ n)) := by ring

private lemma EntireCoeff.mul_expo {d : ℕ → ℝ} (hd : EntireCoeff d) :
    EntireCoeff fun n ↦ d n * expo n :=
  hd.mul_of_abs_le zero_le_two fun n ↦ by rw [abs_of_pos (expo_pos n)]; exact expo_le n

private lemma EntireCoeff.hasDerivAt_expSeries {d : ℕ → ℝ} (hd : EntireCoeff d) (r : ℝ) :
    HasDerivAt (expSeries d) (expSeries (fun n ↦ d n * expo n) r) r := by
  have hu := hd.mul_expo.summable_abs_exp (r + 1)
  refine hasDerivAt_tsum_of_isPreconnected (g := fun n y ↦ d n * Real.exp (expo n * y))
    (g' := fun n y ↦ d n * expo n * Real.exp (expo n * y)) hu isOpen_Iio isPreconnected_Iio
    (fun n y _ ↦ ?_) (fun n y hy ↦ ?_) (mem_Iio.2 (lt_add_one r)) (hd.summable_exp r)
    (mem_Iio.2 (lt_add_one r))
  · have := (((hasDerivAt_id' y).const_mul (expo n)).exp).const_mul (d n)
    convert this using 1
    ring
  · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    gcongr
    · exact (expo_pos n).le
    · exact (mem_Iio.1 hy).le

private lemma EntireCoeff.deriv_expSeries {d : ℕ → ℝ} (hd : EntireCoeff d) :
    deriv (expSeries d) = expSeries fun n ↦ d n * expo n :=
  funext fun r ↦ (hd.hasDerivAt_expSeries r).deriv

private lemma EntireCoeff.iteratedDeriv_two_expSeries {d : ℕ → ℝ} (hd : EntireCoeff d) :
    iteratedDeriv 2 (expSeries d) = expSeries fun n ↦ d n * expo n * expo n := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, hd.deriv_expSeries, hd.mul_expo.deriv_expSeries]

private lemma EntireCoeff.continuous_expSeries {d : ℕ → ℝ} (hd : EntireCoeff d) :
    Continuous (expSeries d) :=
  continuous_iff_continuousAt.2 fun r ↦ (hd.hasDerivAt_expSeries r).continuousAt

/-- Below zero the series is dominated by `(∑ |d n|) e^{5r/2}`. -/
private lemma EntireCoeff.abs_expSeries_le {d : ℕ → ℝ} (hd : EntireCoeff d) {r : ℝ}
    (hr : r ≤ 0) : |expSeries d r| ≤ (∑' n, |d n|) * Real.exp (5 / 2 * r) := by
  have hle (n : ℕ) : |d n * Real.exp (expo n * r)| ≤ |d n| * Real.exp (5 / 2 * r) := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _), exp_expo_mul]
    have h1 : Real.exp (2 * r) ^ n ≤ 1 :=
      pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.2 (by linarith))
    have h2 : 0 ≤ |d n| * Real.exp (5 / 2 * r) := by positivity
    nlinarith [Real.exp_pos (5 / 2 * r), pow_nonneg (Real.exp_pos (2 * r)).le n]
  calc |expSeries d r| ≤ ∑' n, |d n * Real.exp (expo n * r)| := by
        show |∑' n, d n * Real.exp (expo n * r)| ≤ _
        simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (hd.summable_exp r).norm
    _ ≤ ∑' n, |d n| * Real.exp (5 / 2 * r) :=
        Summable.tsum_le_tsum hle (hd.summable_exp r).abs
          (hd.summable_abs.mul_right _)
    _ = _ := tsum_mul_right

/-- With entire coefficients, `∑ d n yⁿ` has the power series `d` on the whole line. -/
private lemma EntireCoeff.hasFPowerSeriesOnBall {d : ℕ → ℝ} (hd : EntireCoeff d) :
    HasFPowerSeriesOnBall (fun y ↦ ∑' n, d n * y ^ n) (FormalMultilinearSeries.ofScalars ℝ d)
      0 ⊤ := by
  let p := FormalMultilinearSeries.ofScalars ℝ d
  have hrad : p.radius = ⊤ := p.radius_eq_top_of_summable_norm fun r ↦ by
    simpa [p, FormalMultilinearSeries.ofScalars_norm] using hd r r.2
  have hsum : p.sum = fun y ↦ ∑' n, d n * y ^ n := by
    funext y
    change FormalMultilinearSeries.ofScalarsSum d y = _
    simp [FormalMultilinearSeries.ofScalars_sum_eq]
  rw [← hsum]
  exact hrad ▸ p.hasFPowerSeriesOnBall (by rw [hrad]; exact ENNReal.zero_lt_top)

/-- The power series `∑ d n yⁿ` of entire coefficients is real analytic on the whole line. -/
private lemma EntireCoeff.analyticOnNhd {d : ℕ → ℝ} (hd : EntireCoeff d) :
    AnalyticOnNhd ℝ (fun y ↦ ∑' n, d n * y ^ n) univ :=
  fun _ _ ↦ hd.hasFPowerSeriesOnBall.analyticAt_of_mem (by simp)

/-- Identity theorem: a series that vanishes on `(-log 2, 0)` has zero coefficients. -/
private lemma EntireCoeff.eq_zero_of_expSeries {d : ℕ → ℝ} (hd : EntireCoeff d)
    (h : ∀ r ∈ Ioo (-Real.log 2) 0, expSeries d r = 0) (n : ℕ) : d n = 0 := by
  set P : ℝ → ℝ := fun y ↦ ∑' n, d n * y ^ n
  have hzero : ∀ y ∈ Ioo (1 / 4 : ℝ) 1, P y = 0 := by
    intro y hy
    have hy0 : 0 < y := by linarith [hy.1]
    have hr : Real.log y / 2 ∈ Ioo (-Real.log 2) 0 := by
      constructor
      · have : Real.log (1 / 4) < Real.log y := Real.log_lt_log (by norm_num) hy.1
        rw [one_div, Real.log_inv, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at this
        push_cast at this
        linarith
      · have := Real.log_neg hy0 hy.2
        linarith
    have h2 : Real.exp (2 * (Real.log y / 2)) = y := by
      rw [show 2 * (Real.log y / 2) = Real.log y by ring, Real.exp_log hy0]
    have := h _ hr
    simp only [expSeries] at this
    simp_rw [exp_expo_mul, h2] at this
    have hne : Real.exp (5 / 2 * (Real.log y / 2)) ≠ 0 := (Real.exp_pos _).ne'
    simp_rw [show ∀ n : ℕ, d n * (Real.exp (5 / 2 * (Real.log y / 2)) * y ^ n) =
      Real.exp (5 / 2 * (Real.log y / 2)) * (d n * y ^ n) from fun n ↦ by ring] at this
    rw [tsum_mul_left] at this
    exact (mul_eq_zero.1 this).resolve_left hne
  have hfreq : ∃ᶠ y in 𝓝[≠] (1 / 2 : ℝ), P y = 0 := by
    refine Eventually.frequently ?_
    filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (by norm_num : (1 / 4 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1))] with y hy
    exact hzero y hy
  have heq := hd.analyticOnNhd.eqOn_zero_of_preconnected_of_frequently_eq_zero
    isPreconnected_univ (mem_univ _) hfreq
  have hp0 : HasFPowerSeriesAt 0 (FormalMultilinearSeries.ofScalars ℝ d) 0 :=
    hd.hasFPowerSeriesOnBall.hasFPowerSeriesAt.congr
      (Eventually.of_forall fun y ↦ heq (mem_univ y))
  have := (FormalMultilinearSeries.ofScalars_series_eq_zero ℝ (c := d)).1 hp0.eq_zero
  exact congrFun this n

end ExpSeries

section Coefficients

local notation "c" => lowPassBesselCoeff

/-- `|c_{n+1}| ≤ 2π² (π²)ⁿ / n!`. -/
private lemma abs_lowPassBesselCoeff_le (n : ℕ) :
    |c n| ≤ 2 * π ^ 2 * (π ^ 2) ^ n / n.factorial := by
  have hf1 : (1 : ℝ) ≤ (n + 1).factorial := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf0 : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  unfold lowPassBesselCoeff
  rw [abs_div, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one,
    abs_of_pos (by positivity : (0 : ℝ) < ((n + 1).factorial * n.factorial)),
    abs_of_pos (by positivity : (0 : ℝ) < π ^ (2 * (n + 1))), abs_two]
  rw [div_le_div_iff₀ (by positivity) hf0]
  have : π ^ (2 * (n + 1)) = π ^ 2 * (π ^ 2) ^ n := by ring
  rw [this]
  calc 2 * (π ^ 2 * (π ^ 2) ^ n) * n.factorial
      = 2 * (π ^ 2 * (π ^ 2) ^ n) * n.factorial * 1 := by ring
    _ ≤ 2 * (π ^ 2 * (π ^ 2) ^ n) * n.factorial * (n + 1).factorial := by gcongr
    _ = 2 * π ^ 2 * (π ^ 2) ^ n * ((n + 1).factorial * n.factorial) := by ring

/-- For every `R`, the series `∑ |c_{n+1}| Rⁿ` converges, because
`|c_{n+1}| ≤ 2π² (π²)ⁿ / n!`.
Reconstruction: the convergence used in mrshu's note 21 (#5571, comment 7255916395, which cites
comments 7250772017 and 7251093338). -/
theorem summable_lowPassBesselCoeff_mul_pow (R : ℝ) :
    Summable (fun n : ℕ ↦ |lowPassBesselCoeff n| * R ^ n) := by
  refine Summable.of_norm_bounded
    ((Real.summable_pow_div_factorial (π ^ 2 * |R|)).mul_left (2 * π ^ 2)) fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_pow]
  calc |c n| * |R| ^ n ≤ 2 * π ^ 2 * (π ^ 2) ^ n / n.factorial * |R| ^ n := by
        gcongr; exact abs_lowPassBesselCoeff_le n
    _ = 2 * π ^ 2 * ((π ^ 2 * |R|) ^ n / n.factorial) := by rw [mul_pow]; ring

private lemma entireCoeff_lowPassBesselCoeff : EntireCoeff lowPassBesselCoeff :=
  fun R _ ↦ summable_lowPassBesselCoeff_mul_pow R

private lemma one_le_lowPassDenom (n m : ℕ) : 1 ≤ 4 * ((n + 1 : ℝ) + (m + 1)) ^ 2 := by
  have h : (2 : ℝ) ≤ (n + 1 : ℝ) + (m + 1) := by
    have := n.cast_nonneg (α := ℝ); have := m.cast_nonneg (α := ℝ); linarith
  nlinarith

private lemma abs_div_lowPassDenom_le (x : ℝ) (n m : ℕ) :
    |x / (4 * ((n + 1 : ℝ) + (m + 1)) ^ 2)| ≤ |x| := by
  rw [abs_div, abs_of_pos (show (0 : ℝ) < 4 * ((n + 1 : ℝ) + (m + 1)) ^ 2 by positivity)]
  exact div_le_self (abs_nonneg x) (one_le_lowPassDenom n m)

/-- The single-series coefficient `a_n = c_n ∑_m c_m / (4(n+m)²)` of `H` (shifted). -/
private def lowPassCoeff (n : ℕ) : ℝ :=
  c n * ∑' m : ℕ, c m / (4 * ((n + 1 : ℝ) + (m + 1)) ^ 2)

private lemma summable_lowPassInner (n : ℕ) :
    Summable fun m : ℕ ↦ c m / (4 * ((n + 1 : ℝ) + (m + 1)) ^ 2) :=
  Summable.of_norm_bounded entireCoeff_lowPassBesselCoeff.summable_abs fun m ↦ by
    rw [Real.norm_eq_abs]; exact abs_div_lowPassDenom_le _ n m

private lemma entireCoeff_lowPassCoeff : EntireCoeff lowPassCoeff := by
  refine entireCoeff_lowPassBesselCoeff.mul_of_abs_le (C := ∑' m, |c m|) zero_le_one
    fun n ↦ ?_
  rw [one_pow, mul_one]
  calc |∑' m : ℕ, c m / (4 * ((n + 1 : ℝ) + (m + 1)) ^ 2)|
      ≤ ∑' m : ℕ, |c m / (4 * ((n + 1 : ℝ) + (m + 1)) ^ 2)| := by
        simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (summable_lowPassInner n).norm
    _ ≤ ∑' m, |c m| := Summable.tsum_le_tsum (fun m ↦ abs_div_lowPassDenom_le _ n m)
        (summable_lowPassInner n).abs entireCoeff_lowPassBesselCoeff.summable_abs

private lemma summable_abs_mul_exp (r : ℝ) :
    Summable fun n : ℕ ↦ |c n| * Real.exp (2 * (n + 1) * r) := by
  refine ((entireCoeff_lowPassBesselCoeff _ (Real.exp_pos (2 * r)).le).mul_left
    (Real.exp (2 * r))).congr fun n ↦ ?_
  rw [show 2 * ((n : ℝ) + 1) * r = 2 * r + n * (2 * r) by ring, Real.exp_add, Real.exp_nat_mul]
  ring

private lemma abs_lowPassTerm_le (r : ℝ) (p : ℕ × ℕ) :
    |lowPassTerm r p| ≤ |c p.1| * Real.exp (2 * (p.1 + 1) * r) * |c p.2| := by
  unfold lowPassTerm
  rw [show c p.1 * c p.2 * Real.exp (2 * (p.1 + 1) * r) / (4 * ((p.1 + 1 : ℝ) + (p.2 + 1)) ^ 2) =
      (c p.1 * Real.exp (2 * (p.1 + 1) * r)) * (c p.2 / (4 * ((p.1 + 1 : ℝ) + (p.2 + 1)) ^ 2))
      by ring, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left (abs_div_lowPassDenom_le _ _ _) (by positivity)

/-- For every `r`, the double series of `H(r)` converges absolutely.
Reconstruction: from mrshu's note 21 (#5571, comment 7255916395, which cites comments 7250772017 and
7251093338). -/
theorem summable_lowPassTerm (r : ℝ) : Summable (fun p : ℕ × ℕ ↦ |lowPassTerm r p|) :=
  Summable.of_nonneg_of_le (fun p ↦ abs_nonneg _) (abs_lowPassTerm_le r)
    (Summable.mul_of_nonneg (summable_abs_mul_exp r) entireCoeff_lowPassBesselCoeff.summable_abs
      (fun _ ↦ by positivity) fun _ ↦ abs_nonneg _)

/-- Summing over `m` first: `H(r) = ∑ a_n e^{(2(n+1) + 1/2) r}`. -/
private lemma lowPassH_eq_expSeries : lowPassH = expSeries lowPassCoeff := by
  funext r
  have hs : Summable (lowPassTerm r) := (summable_lowPassTerm r).of_abs
  have hrow (n : ℕ) : ∑' m, lowPassTerm r (n, m) = lowPassCoeff n * Real.exp (2 * (n + 1) * r) := by
    unfold lowPassTerm lowPassCoeff
    simp_rw [show ∀ m : ℕ, c n * c m * Real.exp (2 * ((n : ℝ) + 1) * r) /
        (4 * ((n + 1 : ℝ) + (m + 1)) ^ 2) =
        (c n * Real.exp (2 * ((n : ℝ) + 1) * r)) * (c m / (4 * ((n + 1 : ℝ) + (m + 1)) ^ 2))
        from fun m ↦ by ring]
    rw [tsum_mul_left]
    ring
  rw [lowPassH, hs.tsum_prod' hs.prod_factor]
  simp_rw [hrow]
  show _ = ∑' n, lowPassCoeff n * Real.exp (expo n * r)
  rw [← tsum_mul_left]
  congr 1
  funext n
  rw [show expo n * r = r / 2 + 2 * (n + 1) * r by simp only [expo]; ring, Real.exp_add]
  ring

/-- There is `C` with `|H(r)| ≤ C e^{5r/2}` for all `r ≤ 0`, that is, `H(r) = O(e^{5r/2})` as
`r → -∞`.
Reconstruction: the decay of mrshu's note 21 (#5571, comment 7255916395, which cites comments
7250772017 and 7251093338). -/
theorem exists_lowPassH_le_exp :
    ∃ C : ℝ, ∀ r ≤ 0, |lowPassH r| ≤ C * Real.exp (5 * r / 2) := by
  refine ⟨∑' n, |lowPassCoeff n|, fun r hr ↦ ?_⟩
  rw [lowPassH_eq_expSeries, show 5 * r / 2 = 5 / 2 * r by ring]
  exact entireCoeff_lowPassCoeff.abs_expSeries_le hr

/-- `H` is real analytic on the whole line: it is `e^{5r/2}` times an entire power series in
`e^{2r}`.
Reconstruction: the analyticity of mrshu's note 21 (#5571, comment 7255916395, which cites comments
7250772017 and 7251093338). -/
theorem analyticOnNhd_lowPassH : AnalyticOnNhd ℝ lowPassH univ := by
  have heq : lowPassH = fun r ↦ Real.exp (5 / 2 * r) *
      (fun y ↦ ∑' n, lowPassCoeff n * y ^ n) (Real.exp (2 * r)) := by
    rw [lowPassH_eq_expSeries]
    funext r
    show ∑' n, lowPassCoeff n * Real.exp (expo n * r) = _
    rw [← tsum_mul_left]
    congr 1
    funext n
    rw [exp_expo_mul]
    ring
  rw [heq]
  intro r _
  have hP := entireCoeff_lowPassCoeff.analyticOnNhd (Real.exp (2 * r)) (mem_univ _)
  have h1 : AnalyticAt ℝ (fun r : ℝ ↦ Real.exp (5 / 2 * r)) r :=
    analyticAt_rexp.comp (analyticAt_const.mul analyticAt_id)
  have h2 : AnalyticAt ℝ (fun r : ℝ ↦ Real.exp (2 * r)) r :=
    analyticAt_rexp.comp (analyticAt_const.mul analyticAt_id)
  exact h1.mul (hP.comp_of_eq h2 rfl)

/-- The profile is `e^{-2t}` times the entire power series `∑ c_n yⁿ` at `y = e^{-2t}`. -/
private lemma lowPassProfile_eq (t : ℝ) :
    lowPassProfile t = Real.exp (-2 * t) * ∑' n, c n * Real.exp (-2 * t) ^ n := by
  rw [lowPassProfile, ← tsum_mul_left]
  congr 1
  funext n
  rw [show -2 * ((n : ℝ) + 1) * t = -2 * t + n * (-2 * t) by ring, Real.exp_add, Real.exp_nat_mul]
  ring

private lemma continuous_lowPassPowerSeries : Continuous fun y : ℝ ↦ ∑' n, c n * y ^ n :=
  continuousOn_univ.1 entireCoeff_lowPassBesselCoeff.analyticOnNhd.continuousOn

private lemma continuous_lowPassProfile : Continuous lowPassProfile := by
  rw [show lowPassProfile = fun t ↦ Real.exp (-2 * t) *
    (fun y ↦ ∑' n, c n * y ^ n) (Real.exp (-2 * t)) from funext lowPassProfile_eq]
  exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
    (continuous_lowPassPowerSeries.comp
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)))

private lemma abs_lowPassProfile_le {t : ℝ} (ht : 0 ≤ t) :
    |lowPassProfile t| ≤ Real.exp (-2 * t) * ∑' n, |c n| := by
  rw [lowPassProfile_eq, abs_mul, abs_of_pos (Real.exp_pos _)]
  gcongr
  have hy0 : 0 ≤ Real.exp (-2 * t) := (Real.exp_pos _).le
  have hy1 : Real.exp (-2 * t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hs := entireCoeff_lowPassBesselCoeff _ hy0
  calc |∑' n, c n * Real.exp (-2 * t) ^ n| ≤ ∑' n, |c n| * Real.exp (-2 * t) ^ n := by
        have hs' : Summable fun n ↦ ‖c n * Real.exp (-2 * t) ^ n‖ := hs.congr fun n ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hy0]
        refine (norm_tsum_le_tsum_norm hs').trans_eq ?_
        congr 1; funext n; rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hy0]
    _ ≤ ∑' n, |c n| := Summable.tsum_le_tsum
        (fun n ↦ mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hy0 hy1)) hs
        entireCoeff_lowPassBesselCoeff.summable_abs

/-- `∫₀^∞ t e^{-at} dt = 1/a²`. -/
private lemma integral_mul_exp_neg_mul {a : ℝ} (ha : 0 < a) :
    ∫ t in Ioi (0 : ℝ), t * Real.exp (-(a * t)) = 1 / a ^ 2 := by
  have h := integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := a) two_pos ha
  norm_num at h
  rw [one_div]
  exact h

private lemma integrableOn_mul_exp_neg_mul {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t ↦ t * Real.exp (-(a * t))) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := 1) (p := 1) (b := a) (by norm_num)
    one_pos ha
  refine h.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
  simp

private lemma integrableOn_lowPassIntegrand :
    IntegrableOn (fun t ↦ t * lowPassProfile t ^ 2) (Ioi 0) := by
  set S := ∑' n, |c n|
  have hb : IntegrableOn (fun t ↦ S ^ 2 * (t * Real.exp (-(4 * t)))) (Ioi 0) :=
    (integrableOn_mul_exp_neg_mul four_pos).const_mul _
  refine hb.mono' (continuous_id.mul (continuous_lowPassProfile.pow 2)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht' : (0 : ℝ) < t := ht
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos ht', abs_pow]
  have h1 := abs_lowPassProfile_le ht'.le
  have h2 : |lowPassProfile t| ^ 2 ≤ (Real.exp (-2 * t) * S) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) h1 2
  have h3 : (Real.exp (-2 * t) * S) ^ 2 = S ^ 2 * Real.exp (-(4 * t)) := by
    rw [mul_pow, ← Real.exp_nat_mul]
    push_cast
    ring_nf
  calc t * |lowPassProfile t| ^ 2 ≤ t * (Real.exp (-2 * t) * S) ^ 2 := by gcongr
    _ = S ^ 2 * (t * Real.exp (-(4 * t))) := by rw [h3]; ring

/-- `H(0) = ∫₀^∞ t f(t)² dt` with `f(t) = ∑_{n ≥ 1} c_n e^{-2nt}`, from
`∫₀^∞ t e^{-2(n+m)t} dt = 1/(4(n+m)²)`.
Reconstruction: the integral form of `H(0)` in mrshu's note 21 (#5571, comment 7255916395, which
cites comments 7250772017 and 7251093338). -/
theorem lowPassH_zero_eq_integral :
    lowPassH 0 = ∫ t in Ioi (0 : ℝ), t * lowPassProfile t ^ 2 := by
  let e : ℕ → ℝ → ℝ := fun n t ↦ c n * Real.exp (-2 * (n + 1) * t)
  let a : ℕ × ℕ → ℝ := fun p ↦ 2 * ((p.1 + 1 : ℝ) + (p.2 + 1))
  have ha (p : ℕ × ℕ) : 0 < a p := by simp only [a]; positivity
  have he (n : ℕ) (t : ℝ) : e n t = c n * Real.exp (-2 * t) * Real.exp (-2 * t) ^ n := by
    simp only [e]
    rw [show -2 * ((n : ℝ) + 1) * t = -2 * t + n * (-2 * t) by ring, Real.exp_add,
      Real.exp_nat_mul]
    ring
  have hes (t : ℝ) : Summable fun n ↦ ‖e n t‖ := by
    refine ((entireCoeff_lowPassBesselCoeff _ (Real.exp_pos (-2 * t)).le).mul_left
      (Real.exp (-2 * t))).congr fun n ↦ ?_
    rw [he, Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
    ring
  let G : ℕ × ℕ → ℝ → ℝ := fun p t ↦ c p.1 * c p.2 * (t * Real.exp (-(a p * t)))
  have hG (p : ℕ × ℕ) (t : ℝ) : t * (e p.1 t * e p.2 t) = G p t := by
    simp only [e, G, a]
    rw [mul_mul_mul_comm, ← Real.exp_add]
    ring_nf
  have hsq (t : ℝ) : t * lowPassProfile t ^ 2 = ∑' p : ℕ × ℕ, G p t := by
    rw [sq, show lowPassProfile t = ∑' n, e n t from rfl,
      tsum_mul_tsum_of_summable_norm (hes t) (hes t), ← tsum_mul_left]
    exact tsum_congr fun p ↦ hG p t
  have hint (p : ℕ × ℕ) : Integrable (G p) (volume.restrict (Ioi 0)) :=
    (integrableOn_mul_exp_neg_mul (ha p)).const_mul _
  have hGint (p : ℕ × ℕ) : ∫ t in Ioi (0 : ℝ), G p t = c p.1 * c p.2 / (a p) ^ 2 := by
    simp only [G]
    rw [integral_const_mul, integral_mul_exp_neg_mul (ha p)]
    ring
  have hGnorm (p : ℕ × ℕ) : ∫ t in Ioi (0 : ℝ), ‖G p t‖ = |c p.1 * c p.2| / (a p) ^ 2 := by
    rw [setIntegral_congr_fun measurableSet_Ioi
      (g := fun t ↦ |c p.1 * c p.2| * (t * Real.exp (-(a p * t)))) fun t ht ↦ ?_]
    · rw [integral_const_mul, integral_mul_exp_neg_mul (ha p)]
      ring
    · simp only [G, Real.norm_eq_abs, abs_mul, abs_of_pos (show (0 : ℝ) < t from ht),
        abs_of_pos (Real.exp_pos _)]
  have ha1 (p : ℕ × ℕ) : 1 ≤ (a p) ^ 2 := by
    have : (a p) ^ 2 = 4 * ((p.1 + 1 : ℝ) + (p.2 + 1)) ^ 2 := by simp only [a]; ring
    rw [this]
    exact one_le_lowPassDenom _ _
  have hc := entireCoeff_lowPassBesselCoeff.summable_abs
  have hsum : Summable fun p : ℕ × ℕ ↦ ∫ t in Ioi (0 : ℝ), ‖G p t‖ := by
    simp_rw [hGnorm]
    refine Summable.of_nonneg_of_le (fun p ↦ by positivity) (fun p ↦ ?_)
      (Summable.mul_of_nonneg hc hc (fun _ ↦ abs_nonneg _) fun _ ↦ abs_nonneg _)
    rw [abs_mul]
    exact div_le_self (by positivity) (ha1 p)
  calc lowPassH 0 = ∑' p, ∫ t in Ioi (0 : ℝ), G p t := by
        rw [lowPassH, zero_div, Real.exp_zero, one_mul]
        congr 1
        funext p
        rw [hGint]
        simp only [lowPassTerm, a, mul_zero, Real.exp_zero]
        ring
    _ = ∫ t in Ioi (0 : ℝ), ∑' p, G p t := integral_tsum_of_summable_integral_norm hint hsum
    _ = _ := by
        congr 1
        funext t
        rw [hsq]

/-- The profile `f` is not identically zero on `(0, ∞)`: `e^{2t} f(t) → c_1 = -2π² ≠ 0` as
`t → ∞`.
Reconstruction: a step of the positivity of `H(0)` in mrshu's note 21 (#5571, comment 7255916395,
which cites comments 7250772017 and 7251093338). -/
theorem exists_lowPassProfile_ne_zero : ∃ t ∈ Ioi (0 : ℝ), lowPassProfile t ≠ 0 := by
  have hP0 : (∑' n, c n * (0 : ℝ) ^ n) ≠ 0 := by
    rw [tsum_eq_single 0 fun n hn ↦ by simp [zero_pow hn]]
    simp only [pow_zero, mul_one, lowPassBesselCoeff, zero_add, pow_one, Nat.factorial_one,
      Nat.factorial_zero, Nat.cast_one, mul_one, div_one]
    have := Real.pi_pos
    nlinarith [sq_nonneg π]
  have hev := continuous_lowPassPowerSeries.continuousAt.eventually_ne hP0
  have hlim : Tendsto (fun t : ℝ ↦ Real.exp (-2 * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))
  obtain ⟨t, ht, hne⟩ := ((eventually_gt_atTop 0).and (hlim.eventually hev)).exists
  refine ⟨t, ht, ?_⟩
  rw [lowPassProfile_eq]
  exact mul_ne_zero (Real.exp_pos _).ne' hne

/-- `H(0) > 0`. (Numerically `H(0) ≈ 1.5194`.)
Reconstruction: the positivity of mrshu's note 21 (#5571, comment 7255916395, which cites comments
7250772017 and 7251093338). -/
theorem lowPassH_zero_pos : 0 < lowPassH 0 := by
  rw [lowPassH_zero_eq_integral]
  obtain ⟨t₀, ht₀, hf⟩ := exists_lowPassProfile_ne_zero
  have hcont : Continuous fun t ↦ t * lowPassProfile t ^ 2 :=
    continuous_id.mul (continuous_lowPassProfile.pow 2)
  rw [setIntegral_pos_iff_support_of_nonneg_ae _ integrableOn_lowPassIntegrand]
  · refine (hcont.isOpen_support.inter isOpen_Ioi).measure_pos volume ⟨t₀, ?_, ht₀⟩
    exact mul_ne_zero (ne_of_gt ht₀) (pow_ne_zero 2 hf)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (le_of_lt ht) (sq_nonneg _)

/-- The coefficients of `H'' - H/4 = ∑ a_n (λ_n² - 1/4) e^{λ_n r}`, with `λ_n = 2(n+1) + 1/2`. -/
private def lowPassDefectCoeff (n : ℕ) : ℝ := lowPassCoeff n * (expo n ^ 2 - 1 / 4)

private lemma entireCoeff_lowPassDefectCoeff : EntireCoeff lowPassDefectCoeff := by
  refine entireCoeff_lowPassCoeff.mul_of_abs_le (C := 25 / 4) (K := 4) (by norm_num) fun n ↦ ?_
  have h1 := expo_le n
  have h2 := expo_pos n
  have h3 : expo n ^ 2 ≤ 25 / 4 * 4 ^ n := by
    calc expo n ^ 2 ≤ (5 / 2 * 2 ^ n) ^ 2 := pow_le_pow_left₀ h2.le h1 2
      _ = 25 / 4 * 4 ^ n := by rw [mul_pow, ← pow_mul, mul_comm n 2, pow_mul]; norm_num
  have h4 : (1 : ℝ) ≤ 4 ^ n := one_le_pow₀ (by norm_num)
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (expo n)]

private lemma lowPassH_iteratedDeriv_two_sub :
    (fun r ↦ iteratedDeriv 2 lowPassH r - lowPassH r / 4) = expSeries lowPassDefectCoeff := by
  rw [lowPassH_eq_expSeries, entireCoeff_lowPassCoeff.iteratedDeriv_two_expSeries]
  funext r
  show ∑' n, lowPassCoeff n * expo n * expo n * Real.exp (expo n * r) -
      (∑' n, lowPassCoeff n * Real.exp (expo n * r)) / 4 =
    ∑' n, lowPassDefectCoeff n * Real.exp (expo n * r)
  rw [← tsum_div_const, ← Summable.tsum_sub
    (entireCoeff_lowPassCoeff.mul_expo.mul_expo.summable_exp r)
    ((entireCoeff_lowPassCoeff.summable_exp r).div_const 4)]
  congr 1
  funext n
  simp only [lowPassDefectCoeff]
  ring

/-- Some `r ∈ (-log 2, 0)` has `H''(r) - H(r)/4 ≠ 0`, with `H''` the second derivative. Otherwise
every coefficient of the power series in `e^{2r}` would vanish, and then `H(0) = 0`.
(Numerically `H'' - H/4 ≈ +3.01` at `r = -0.42` and `≈ -6.47` at `r = 0`.)
Reconstruction: the non-degeneracy of mrshu's note 21 (#5571, comment 7255916395, which cites
comments 7250772017 and 7251093338): `H` is not of the form `A e^{r/2} + B e^{-r/2}` on
`(-log 2, 0)`, so the polar directions cannot absorb it. -/
theorem exists_lowPassH_iteratedDeriv_two_sub_ne_zero :
    ∃ r ∈ Ioo (-Real.log 2) 0, iteratedDeriv 2 lowPassH r - lowPassH r / 4 ≠ 0 := by
  by_contra! h
  have hb := entireCoeff_lowPassDefectCoeff.eq_zero_of_expSeries fun r hr ↦ by
    rw [← lowPassH_iteratedDeriv_two_sub]
    exact h r hr
  have ha (n : ℕ) : lowPassCoeff n = 0 := by
    have h1 := hb n
    have h2 : expo n ^ 2 - 1 / 4 ≠ 0 := by
      have : 5 / 2 ≤ expo n := by simp only [expo]; have := n.cast_nonneg (α := ℝ); linarith
      nlinarith
    exact (mul_eq_zero.1 h1).resolve_right h2
  have h0 := lowPassH_zero_pos
  rw [lowPassH_eq_expSeries] at h0
  change 0 < ∑' n, lowPassCoeff n * Real.exp (expo n * 0) at h0
  simp [ha] at h0

end Coefficients

section Probe

/-- Integration by parts against `e^{zr}`: `∫ φ' e^{zr} = -z ∫ φ e^{zr}`. -/
private lemma integral_deriv_mul_cexp {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (z : ℂ) :
    ∫ r : ℝ, ((deriv φ r : ℝ) : ℂ) * Complex.exp (z * r) =
      -(z * ∫ r : ℝ, (φ r : ℂ) * Complex.exp (z * r)) := by
  have hd : Differentiable ℝ φ := hφ.differentiable (by simp)
  have hφ' : Continuous (deriv φ) := hφ.continuous_deriv (by simp)
  have he (r : ℝ) : HasDerivAt (fun x : ℝ ↦ Complex.exp (z * x)) (z * Complex.exp (z * r)) r := by
    have := ((hasDerivAt_id (r : ℂ)).const_mul z).cexp.comp_ofReal
    simpa [mul_comm] using this
  have hv (r : ℝ) : HasDerivAt (fun x : ℝ ↦ (φ x : ℂ)) ((deriv φ r : ℝ) : ℂ) r :=
    (hd r).hasDerivAt.ofReal_comp
  have hce : Continuous fun x : ℝ ↦ Complex.exp (z * x) := by fun_prop
  have hcφ : HasCompactSupport fun x : ℝ ↦ (φ x : ℂ) := hc.comp_left Complex.ofReal_zero
  have hcφ' : HasCompactSupport fun x : ℝ ↦ ((deriv φ x : ℝ) : ℂ) :=
    hc.deriv.comp_left Complex.ofReal_zero
  have key := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := fun x : ℝ ↦ Complex.exp (z * x)) (u' := fun x ↦ z * Complex.exp (z * x))
    (v := fun x ↦ (φ x : ℂ)) (v' := fun x ↦ ((deriv φ x : ℝ) : ℂ)) (fun x _ ↦ he x) (fun x _ ↦ hv x)
    ((hce.mul (Complex.continuous_ofReal.comp hφ')).integrable_of_hasCompactSupport
      hcφ'.mul_left)
    (((continuous_const.mul hce).mul
      (Complex.continuous_ofReal.comp hφ.continuous)).integrable_of_hasCompactSupport hcφ.mul_left)
    ((hce.mul (Complex.continuous_ofReal.comp hφ.continuous)).integrable_of_hasCompactSupport
      hcφ.mul_left)
  calc ∫ r : ℝ, ((deriv φ r : ℝ) : ℂ) * Complex.exp (z * r)
      = ∫ r : ℝ, Complex.exp (z * r) * ((deriv φ r : ℝ) : ℂ) := by simp_rw [mul_comm]
    _ = -∫ r : ℝ, z * Complex.exp (z * r) * (φ r : ℂ) := key
    _ = -(z * ∫ r : ℝ, (φ r : ℂ) * Complex.exp (z * r)) := by
        rw [← integral_const_mul]
        simp_rw [mul_assoc, mul_comm (Complex.exp _)]

private lemma iteratedDeriv_two_eq (ψ : ℝ → ℝ) : iteratedDeriv 2 ψ = deriv (deriv ψ) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]

/-- For smooth compactly supported `ψ` and every `z`, the transform of `ψ'' - ψ/4` is
`(z² - 1/4)` times that of `ψ`; integration by parts twice. Hence both polar moments `K(±1/2)`
of `ψ'' - ψ/4` vanish.
Reconstruction: the choice of probe in mrshu's note 21 (#5571, comment 7255916395, which cites
comments 7250772017 and 7251093338). -/
theorem probeLaplace_iteratedDeriv_two_sub {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hc : HasCompactSupport ψ) (z : ℂ) :
    probeLaplace (fun r ↦ iteratedDeriv 2 ψ r - ψ r / 4) z =
      (z ^ 2 - 1 / 4) * probeLaplace ψ z := by
  have hψ' : ContDiff ℝ ∞ (deriv ψ) := (contDiff_infty_iff_deriv.1 hψ).2
  have hψ'' : Continuous (deriv (deriv ψ)) := hψ'.continuous_deriv (by simp)
  have hce : Continuous fun x : ℝ ↦ Complex.exp (z * x) := by fun_prop
  have h1 := integral_deriv_mul_cexp hψ' hc.deriv z
  have h2 := integral_deriv_mul_cexp hψ hc z
  unfold probeLaplace
  simp_rw [iteratedDeriv_two_eq]
  push_cast
  simp_rw [sub_mul]
  rw [integral_sub, h1, h2]
  · simp_rw [div_mul_eq_mul_div]
    rw [integral_div]
    ring
  · exact ((Complex.continuous_ofReal.comp hψ'').mul hce).integrable_of_hasCompactSupport
      (hc.deriv.deriv.comp_left Complex.ofReal_zero).mul_right
  · exact (((Complex.continuous_ofReal.comp hψ.continuous).div_const 4).mul
      hce).integrable_of_hasCompactSupport
        (hc.comp_left (g := fun x : ℝ ↦ (x : ℂ) / 4) (by simp)).mul_right

/-- On the real axis the transform is real: `K(x) = ∫ k(r) e^{xr} dr`. -/
private lemma probeLaplace_ofReal (k : ℝ → ℝ) (x : ℝ) :
    probeLaplace k x = ((∫ r, k r * Real.exp (x * r) : ℝ) : ℂ) := by
  rw [probeLaplace, ← integral_complex_ofReal]
  congr 1
  funext r
  push_cast
  rfl

private lemma integral_iteratedDeriv_two_sub_mul_exp {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hc : HasCompactSupport ψ) (x : ℝ) :
    ∫ r, (iteratedDeriv 2 ψ r - ψ r / 4) * Real.exp (x * r) =
      (x ^ 2 - 1 / 4) * ∫ r, ψ r * Real.exp (x * r) := by
  have h := probeLaplace_iteratedDeriv_two_sub hψ hc x
  rw [probeLaplace_ofReal, probeLaplace_ofReal] at h
  have h' : ((∫ r, (iteratedDeriv 2 ψ r - ψ r / 4) * Real.exp (x * r) : ℝ) : ℂ) =
      (((x ^ 2 - 1 / 4) * ∫ r, ψ r * Real.exp (x * r) : ℝ) : ℂ) := by
    rw [h]
    push_cast
    ring
  exact_mod_cast h'

/-- Termwise integration of the exponential series against a compactly supported continuous
function. -/
private lemma EntireCoeff.integral_mul_expSeries {d : ℕ → ℝ} (hd : EntireCoeff d) {k : ℝ → ℝ}
    (hk : Continuous k) (hkc : HasCompactSupport k) :
    ∫ r, k r * expSeries d r = ∑' n, d n * ∫ r, k r * Real.exp (expo n * r) := by
  obtain ⟨R, hR⟩ := hkc.isCompact.bddAbove
  let F : ℕ → ℝ → ℝ := fun n r ↦ k r * (d n * Real.exp (expo n * r))
  have hint (n : ℕ) : Integrable (F n) :=
    (hk.mul (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id)))).integrable_of_hasCompactSupport hkc.mul_right
  have hbound (n : ℕ) (r : ℝ) : ‖F n r‖ ≤ |d n| * Real.exp (expo n * R) * |k r| := by
    by_cases hr : r ∈ tsupport k
    · simp only [F, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have : Real.exp (expo n * r) ≤ Real.exp (expo n * R) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hR hr) (expo_pos n).le)
      have h0 : 0 ≤ |k r| * |d n| := by positivity
      nlinarith
    · simp only [F, image_eq_zero_of_notMem_tsupport hr, zero_mul, norm_zero]
      positivity
  have hkint : Integrable fun r ↦ |k r| := (hk.integrable_of_hasCompactSupport hkc).abs
  have hsum : Summable fun n ↦ ∫ r, ‖F n r‖ := by
    refine Summable.of_nonneg_of_le (fun n ↦ integral_nonneg fun r ↦ norm_nonneg _)
      (fun n ↦ ?_) ((hd.summable_abs_exp R).mul_right (∫ r, |k r|))
    rw [← integral_const_mul]
    exact integral_mono (hint n).norm (hkint.const_mul _) (hbound n)
  calc ∫ r, k r * expSeries d r = ∫ r, ∑' n, F n r := by
        congr 1
        funext r
        show k r * ∑' n, d n * Real.exp (expo n * r) = _
        rw [← tsum_mul_left]
    _ = ∑' n, ∫ r, F n r := (integral_tsum_of_summable_integral_norm hint hsum).symm
    _ = ∑' n, d n * ∫ r, k r * Real.exp (expo n * r) := by
        congr 1
        funext n
        rw [← integral_const_mul]
        congr 1
        funext r
        simp only [F]
        ring

/-- For smooth compactly supported `ψ`, `∫ (ψ'' - ψ/4) H = ∫ ψ (H'' - H/4)`, as integrating by
parts twice would give; it is proved term by term in the exponential series of `H`.
Reconstruction: a step of mrshu's note 21 (#5571, comment 7255916395, which cites comments
7250772017 and 7251093338). -/
theorem integral_iteratedDeriv_two_sub_mul_lowPassH {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hc : HasCompactSupport ψ) :
    ∫ r, (iteratedDeriv 2 ψ r - ψ r / 4) * lowPassH r =
      ∫ r, ψ r * (iteratedDeriv 2 lowPassH r - lowPassH r / 4) := by
  have hψ' : ContDiff ℝ ∞ (deriv ψ) := (contDiff_infty_iff_deriv.1 hψ).2
  have hk : Continuous fun r ↦ iteratedDeriv 2 ψ r - ψ r / 4 := by
    rw [iteratedDeriv_two_eq]
    exact (hψ'.continuous_deriv (by simp)).sub (hψ.continuous.div_const 4)
  have hkc : HasCompactSupport fun r ↦ iteratedDeriv 2 ψ r - ψ r / 4 := by
    rw [iteratedDeriv_two_eq]
    exact hc.deriv.deriv.sub (hc.comp_left (g := fun x : ℝ ↦ x / 4) (by simp))
  have hrhs := entireCoeff_lowPassDefectCoeff.integral_mul_expSeries hψ.continuous hc
  rw [← lowPassH_iteratedDeriv_two_sub] at hrhs
  rw [hrhs, lowPassH_eq_expSeries, entireCoeff_lowPassCoeff.integral_mul_expSeries hk hkc]
  congr 1
  funext n
  rw [integral_iteratedDeriv_two_sub_mul_exp hψ hc]
  simp only [lowPassDefectCoeff]
  ring

/-- Paper: §12.3, p. 514, and (12.5.1.4), p. 520, for context only.
There is a smooth `ψ` with compact support in `(-log 2, 0)` such that `k = ψ'' - ψ/4` is smooth
with compact support in `(-log 2, 0)`, has both polar moments `K(1/2)` and `K(-1/2)` equal to
zero, vanishes at every `±log n` with `n ≥ 1` (so it has no prime-power samples and vanishes at
norm one), and pairs nontrivially with the kernel: `∫ k H ≠ 0`.
Reconstruction: the paper's §12.3 is empty (its body is a footnote reading "Include section."), and
neither `H` nor the probe is in the paper. Both are from mrshu's note 21, "A nonzero discrepancy for
the matched weighted two-ended reconstruction" (#5571, comment 7255916395), where `-∫ k H` is what
survives in the limit `β ↑ 1/2` of the difference of the two reconstructed traces of comments
7250772017 and 7251093338. This theorem is only the analytic core of the note. It mentions no trace,
and it does not prove that `-∫ k H` is that limit or that the traces differ. -/
theorem exists_probe_polarMoments_eq_zero_integral_mul_lowPassH_ne_zero :
    ∃ ψ k : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
      tsupport ψ ⊆ Ioo (-Real.log 2) 0 ∧
      (∀ r, k r = iteratedDeriv 2 ψ r - ψ r / 4) ∧
      ContDiff ℝ ∞ k ∧ HasCompactSupport k ∧ tsupport k ⊆ Ioo (-Real.log 2) 0 ∧
      probeLaplace k (1 / 2) = 0 ∧ probeLaplace k (-1 / 2) = 0 ∧
      (∀ n : ℕ, 1 ≤ n → k (Real.log n) = 0 ∧ k (-Real.log n) = 0) ∧
      ∫ r, k r * lowPassH r ≠ 0 := by
  set U : Set ℝ := Ioo (-Real.log 2) 0 with hU
  let g : ℝ → ℝ := fun r ↦ iteratedDeriv 2 lowPassH r - lowPassH r / 4
  have hg : Continuous g := by
    show Continuous fun r ↦ iteratedDeriv 2 lowPassH r - lowPassH r / 4
    rw [lowPassH_iteratedDeriv_two_sub]
    exact entireCoeff_lowPassDefectCoeff.continuous_expSeries
  obtain ⟨r₀, hr₀, hne⟩ := exists_lowPassH_iteratedDeriv_two_sub_ne_zero
  have hψex : ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ U ∧
      ∫ r, ψ r • g r ≠ 0 := by
    by_contra! h
    have hae := isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hg.locallyIntegrable.locallyIntegrableOn U) h
    have hV : IsOpen (U ∩ {x | g x ≠ 0}) := isOpen_Ioo.inter (isOpen_ne_fun hg continuous_const)
    have hpos := hV.measure_pos volume ⟨r₀, hr₀, hne⟩
    rw [ae_iff] at hae
    have hset : {x | ¬(x ∈ U → g x = 0)} = U ∩ {x | g x ≠ 0} := by
      ext x
      simp
    rw [hset] at hae
    exact hpos.ne' hae
  obtain ⟨ψ, hψ, hc, hsupp, hint⟩ := hψex
  have hψ' : ContDiff ℝ ∞ (deriv ψ) := (contDiff_infty_iff_deriv.1 hψ).2
  let k : ℝ → ℝ := fun r ↦ iteratedDeriv 2 ψ r - ψ r / 4
  have hksupp : tsupport k ⊆ tsupport ψ := by
    refine closure_minimal (fun r hr ↦ ?_) (isClosed_tsupport ψ)
    by_contra h
    apply hr
    have h1 : ψ r = 0 := image_eq_zero_of_notMem_tsupport h
    have h2 : deriv (deriv ψ) r = 0 := image_eq_zero_of_notMem_tsupport fun h' ↦
      h (tsupport_deriv_subset (tsupport_deriv_subset h'))
    show iteratedDeriv 2 ψ r - ψ r / 4 = 0
    rw [iteratedDeriv_two_eq, h1, h2]
    ring
  have hkU : tsupport k ⊆ U := hksupp.trans hsupp
  have hkzero (x : ℝ) (hx : x ∉ U) : k x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦
    hx (hkU h)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨ψ, k, hψ, hc, hsupp, fun r ↦ rfl, ?_, ?_, hkU, ?_, ?_, ?_, ?_⟩
  · exact (by rw [iteratedDeriv_two_eq]; exact hψ'.iterate_deriv 1 :
      ContDiff ℝ ∞ (iteratedDeriv 2 ψ)).sub (hψ.div_const 4)
  · show HasCompactSupport fun r ↦ iteratedDeriv 2 ψ r - ψ r / 4
    rw [iteratedDeriv_two_eq]
    exact hc.deriv.deriv.sub (hc.comp_left (g := fun x : ℝ ↦ x / 4) (by simp))
  · rw [probeLaplace_iteratedDeriv_two_sub hψ hc]
    norm_num
  · rw [probeLaplace_iteratedDeriv_two_sub hψ hc]
    norm_num
  · intro n hn
    have hn0 : 0 ≤ Real.log n := Real.log_natCast_nonneg n
    refine ⟨hkzero _ fun h ↦ (not_lt.2 hn0) h.2, hkzero _ fun h ↦ ?_⟩
    rcases Nat.lt_or_ge n 2 with h2 | h2
    · have : n = 1 := by omega
      subst this
      rw [hU] at h
      simp at h
    · have : Real.log 2 ≤ Real.log n := Real.log_le_log two_pos (by exact_mod_cast h2)
      exact (not_lt.2 (by linarith)) h.1
  · show ∫ r, (iteratedDeriv 2 ψ r - ψ r / 4) * lowPassH r ≠ 0
    rw [integral_iteratedDeriv_two_sub_mul_lowPassH hψ hc]
    simpa only [smul_eq_mul] using hint

end Probe

end RiemannMasullo
