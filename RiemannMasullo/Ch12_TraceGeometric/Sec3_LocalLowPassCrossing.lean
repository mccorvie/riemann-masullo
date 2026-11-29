module

public import RiemannMasullo.AppC_LCTVS.Sec3a
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Tactic

/-! # The rational low-pass crossing as the strip width tends to one half

Reconstruction for the missing §12.3, p. 514. The rational real-place, order-zero wall
calculation in issue #5571 (comments 7250772017, 7251125020 and 7255916395) expresses the
causal crossing by a Bessel series. With `d = 1/2 - β`, this file defines that Gram series
directly and bounds its error on the full negative half-line by `O(d)`. Integrated against
a causal test, the bound is uniform in its `L¹` norm.

The final Hilbert-space lemmas give the rank-one removal on a positive compression and
the square-root rate of a one-way crossing when its unprojected remainder is small.
The operator identification with the global geometric trace on p. 520 is open.
-/

@[expose] public noncomputable section
open MeasureTheory Filter Real Set Topology
namespace RiemannMasullo

/-- The product of the first `n` attenuation factors for the shifted gamma coefficients. -/
def lowPassWidthProduct (d : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => lowPassWidthProduct d n * ((n + 1 : ℝ) / (n + 1 + d))

/-- The attenuation product stays in the unit interval and loses at most `n*d` at width `d`. -/
theorem lowPassWidthProduct_bounds {d : ℝ} (hd : 0 ≤ d) (n : ℕ) :
    0 ≤ lowPassWidthProduct d n ∧ lowPassWidthProduct d n ≤ 1 ∧
    1 - lowPassWidthProduct d n ≤ n * d := by
  induction n with
  | zero => simp [lowPassWidthProduct]
  | succ n ih =>
    have h : 0 < (n + 1 : ℝ) + d := by positivity
    let b := (n + 1 : ℝ) / (n + 1 + d)
    have hb : 0 ≤ b := by dsimp [b]; positivity
    have hb' : b ≤ 1 := (div_le_one h).mpr (by linarith)
    have hdiff : 1 - b ≤ d := by
      dsimp [b]
      rw [sub_div' h.ne', one_mul, add_sub_cancel_left, div_le_iff₀ h]
      nlinarith [mul_nonneg hd (Nat.cast_nonneg n), sq_nonneg d]
    simp only [lowPassWidthProduct, Nat.cast_succ]
    change 0 ≤ _ * b ∧ _ * b ≤ 1 ∧ 1 - _ * b ≤ _
    refine ⟨mul_nonneg ih.1 hb, (mul_le_mul ih.2.1 hb' hb zero_le_one).trans_eq (mul_one 1), ?_⟩
    nlinarith [mul_nonneg (sub_nonneg.mpr ih.2.1) (sub_nonneg.mpr hb')]

/-- The gamma recurrence absorbs the polar subtraction into a finite product. -/
theorem lowPassWidthProduct_eq_gamma {d : ℝ} (hd : 0 ≤ d) (n : ℕ) :
    lowPassWidthProduct d n = n.factorial * Real.Gamma (1 + d) / Real.Gamma (n + 1 + d) := by
  induction n with
  | zero => simp [lowPassWidthProduct, (Real.Gamma_pos_of_pos (by positivity : 0 < 1 + d)).ne']
  | succ n ih =>
    have h : 0 < (n + 1 : ℝ) + d := by positivity
    have hG := (Real.Gamma_pos_of_pos h).ne'
    simp only [lowPassWidthProduct, ih, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    rw [show (n + 1 : ℝ) + 1 + d = (n + 1 + d) + 1 by ring, Real.Gamma_add_one h.ne']
    field_simp

/-- The coefficient of mode `n+1` in the positive-displacement Bessel series at width `1/2-d`. -/
def lowPassWidthBesselCoeff (d : ℝ) (n : ℕ) : ℝ :=
  2 * (-1)^(n+1) * π^(2*(n+1)) * π^d / ((n+1).factorial * Real.Gamma (n+1+d))

/-- Removing the normalized polar row gives the endpoint coefficient times a bounded product. -/
theorem lowPassWidthBesselCoeff_normalized {d : ℝ} (hd : 0 ≤ d) (n : ℕ) :
    lowPassWidthBesselCoeff d n * ((n+1 : ℝ)/(n+1+d)) =
      lowPassWidthBesselCoeff 0 n * (π^d / Real.Gamma (1+d)) * lowPassWidthProduct d (n+1) := by
  rw [lowPassWidthProduct_eq_gamma hd]
  unfold lowPassWidthBesselCoeff
  simp only [rpow_zero, mul_one, add_zero, Real.Gamma_nat_eq_factorial]
  push_cast
  have h : 0 < (n+1 : ℝ)+d := by positivity
  rw [show (n+1 : ℝ)+1+d = (n+1+d)+1 by ring, Real.Gamma_add_one h.ne']
  rw [Nat.factorial_succ]
  push_cast
  field_simp [(Real.Gamma_pos_of_pos h).ne', (Real.Gamma_pos_of_pos (by positivity : 0 < 1+d)).ne']

/-- The exact projected Gram matrix divided by the output mass denominator.
Here `n,m` are positive mode indices before the shift by one. -/
theorem lowPassWidth_projectedGram {n m d : ℝ} (hn : 0 < n) (hm : 0 < m) (hd : 0 ≤ d) :
    (1 / ((2*n+d) + (2*m+d)) - 2*d / (((2*n+d)+d) * ((2*m+d)+d))) /
        ((2*n+d)+(2*m+d)) =
      (n / (n+d)) * (m / (m+d)) / (4 * (n+m+d)^2) := by
  field_simp
  ring

/-- The attenuation of a pair of polar-subtracted modes at a fixed width. -/
def lowPassWidthRatio (d : ℝ) (p : ℕ × ℕ) : ℝ :=
  let N : ℝ := (p.1 + 1 : ℝ) + (p.2 + 1 : ℝ)
  lowPassWidthProduct d (p.1 + 1) * lowPassWidthProduct d (p.2 + 1) * (N / (N+d))^2

private def wallTerm (r : ℝ) (p : ℕ × ℕ) : ℝ :=
  lowPassWidthBesselCoeff 0 p.1 * lowPassWidthBesselCoeff 0 p.2 * Real.exp (2 * (p.1+1) * r) /
    (4 * ((p.1+1 : ℝ)+(p.2+1))^2)

private def endpointKernel (r : ℝ) : ℝ :=
  Real.exp (r/2) * ∑' p : ℕ × ℕ, wallTerm r p

private def normalizedKernel (d r : ℝ) : ℝ :=
  (π ^ d / Real.Gamma (1+d))^2 * Real.exp (r/2) *
    ∑' p : ℕ × ℕ, wallTerm r p * lowPassWidthRatio d p

/-- The Gram factor for the input vectors after the normalized polar mode has been removed,
including the output integral on the positive half-line. -/
def lowPassWidthGram (d u v : ℝ) : ℝ :=
  (1 / ((2*u+d) + (2*v+d)) - 2*d / (((2*u+d)+d) * ((2*v+d)+d))) /
    ((2*u+d)+(2*v+d))

/-- The output-positive, polar-subtracted Gram series for the rational local low-pass crossing. -/
def lowPassWidthKernel (d r : ℝ) : ℝ :=
    Real.exp (r/2) * ∑' p : ℕ × ℕ,
      lowPassWidthBesselCoeff d p.1 * lowPassWidthBesselCoeff d p.2 *
      lowPassWidthGram d (p.1+1) (p.2+1) * Real.exp (2*(p.1+1)*r)

private theorem normalizedKernel_eq {d : ℝ} (hd : 0 ≤ d) (r : ℝ) :
    normalizedKernel d r = lowPassWidthKernel d r := by
  unfold lowPassWidthKernel
  unfold normalizedKernel
  rw [mul_comm ((π ^ d / Real.Gamma (1+d))^2), mul_assoc, ← tsum_mul_left]
  congr 1
  apply tsum_congr
  rintro ⟨n,m⟩
  let u : ℝ := n+1
  let v : ℝ := m+1
  have hu : 0 < u := by dsimp [u]; positivity
  have hv : 0 < v := by dsimp [v]; positivity
  have hn := lowPassWidthBesselCoeff_normalized hd n
  have hm := lowPassWidthBesselCoeff_normalized hd m
  dsimp only [Prod.fst, Prod.snd]
  unfold lowPassWidthGram
  rw [lowPassWidth_projectedGram hu hv hd]
  change _ = lowPassWidthBesselCoeff d n * lowPassWidthBesselCoeff d m *
    (u/(u+d)*(v/(v+d))/(4*(u+v+d)^2)) * _
  rw [show lowPassWidthBesselCoeff d n * lowPassWidthBesselCoeff d m *
    (u/(u+d)*(v/(v+d))/(4*(u+v+d)^2)) =
    (lowPassWidthBesselCoeff d n*(u/(u+d))) * (lowPassWidthBesselCoeff d m*(v/(v+d))) /
    (4*(u+v+d)^2) by ring, hn, hm]
  unfold wallTerm lowPassWidthRatio
  change _ * ((_ * _ * _ / (4*(u+v)^2)) * (_ * _ * ((u+v)/(u+v+d))^2)) = _
  field_simp [(show 0 < u+v by positivity).ne', (show 0 < u+v+d by positivity).ne']

private theorem widthRatio_bounds {d : ℝ} (hd : 0 ≤ d) (p : ℕ × ℕ) :
    0 ≤ lowPassWidthRatio d p ∧ lowPassWidthRatio d p ≤ 1 ∧
      1 - lowPassWidthRatio d p ≤ (p.1+p.2+4 : ℝ)*d := by
  let N := (p.1+1 : ℝ) + (p.2+1 : ℝ)
  let a := lowPassWidthProduct d (p.1+1)
  let b := lowPassWidthProduct d (p.2+1)
  let c := N/(N+d)
  have ha := lowPassWidthProduct_bounds hd (p.1+1)
  have hb := lowPassWidthProduct_bounds hd (p.2+1)
  have hN : 1 ≤ N := by dsimp [N]; linarith [Nat.cast_nonneg (α := ℝ) p.1, Nat.cast_nonneg (α := ℝ) p.2]
  have hpos : 0 < N+d := by linarith
  have hc : 0 ≤ c := div_nonneg (by linarith) hpos.le
  have hc' : c ≤ 1 := (div_le_one hpos).mpr (by linarith)
  have hdc : 1 - c ≤ d := by
    dsimp [c]
    rw [sub_div' hpos.ne', one_mul, add_sub_cancel_left, div_le_iff₀ hpos]
    nlinarith [mul_nonneg hd (sub_nonneg.mpr hN), sq_nonneg d]
  change 0 ≤ a*b*c^2 ∧ a*b*c^2 ≤ 1 ∧ 1-a*b*c^2 ≤ _
  change 0 ≤ a ∧ a ≤ 1 ∧ 1-a ≤ _ at ha
  change 0 ≤ b ∧ b ≤ 1 ∧ 1-b ≤ _ at hb
  push_cast at ha hb
  have hab : a*b ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr ha.2.1) hb.1]
  have hc2 : c^2 ≤ 1 := by nlinarith [mul_nonneg hc (sub_nonneg.mpr hc')]
  refine ⟨mul_nonneg (mul_nonneg ha.1 hb.1) (sq_nonneg _), ?_, ?_⟩
  · nlinarith [mul_nonneg (sub_nonneg.mpr hab) (sq_nonneg c)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr ha.2.1) (sub_nonneg.mpr hb.2.1),
      mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hc2), sq_nonneg (1-c)]

private def widthMajorant (p : ℕ × ℕ) : ℝ :=
  |lowPassWidthBesselCoeff 0 p.1| * |lowPassWidthBesselCoeff 0 p.2|

/-- The absolute endpoint coefficients admit a factorial majorant. -/
theorem lowPassWidthBesselCoeff_zero_abs_le (n : ℕ) :
    |lowPassWidthBesselCoeff 0 n| ≤ 2*π^2*((π^2)^n / n.factorial) := by
  have hfac : (1:ℝ) ≤ (n+1).factorial := by exact_mod_cast Nat.factorial_pos (n+1)
  unfold lowPassWidthBesselCoeff
  simp only [rpow_zero, mul_one, add_zero, Real.Gamma_nat_eq_factorial, abs_div, abs_mul,
    abs_pow, abs_neg, abs_one, one_pow, abs_two, abs_of_nonneg pi_pos.le, Nat.abs_cast]
  rw [div_le_iff₀ (by positivity), show π^(2*(n+1)) = π^2 * (π^2)^n by ring]
  calc _ = 2*π^2*((π^2)^n / n.factorial)*n.factorial := by field_simp
       _ ≤ 2*π^2*((π^2)^n / n.factorial)*n.factorial * (n+1).factorial :=
         le_mul_of_one_le_right (by positivity) hfac
       _ = _ := by ring

/-- Absolute convergence of the endpoint Bessel coefficients. -/
theorem summable_lowPassWidthBesselCoeff_zero :
    Summable (fun n ↦ |lowPassWidthBesselCoeff 0 n|) :=
  Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) lowPassWidthBesselCoeff_zero_abs_le
    ((Real.summable_pow_div_factorial (π^2)).mul_left (2*π^2))

private theorem summable_widthMajorant : Summable widthMajorant := by
  have h := summable_lowPassWidthBesselCoeff_zero
  exact Summable.mul_of_nonneg h h (fun _ ↦ abs_nonneg _) (fun _ ↦ abs_nonneg _)

private theorem widthTerm_bound {r : ℝ} (hr : r ≤ 0) (p : ℕ × ℕ) :
    |wallTerm r p| * (p.1+p.2+4 : ℝ) ≤ widthMajorant p := by
  have he : Real.exp (2*(p.1+1)*r) ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (by positivity) hr)
  have hd : 0 < 4*((p.1+1 : ℝ)+(p.2+1))^2 := by positivity
  have hle : (p.1+p.2+4 : ℝ) ≤ 4*((p.1+1 : ℝ)+(p.2+1))^2 := by
    nlinarith [Nat.cast_nonneg (α := ℝ) p.1, Nat.cast_nonneg (α := ℝ) p.2,
      sq_nonneg ((p.1 : ℝ) + p.2)]
  unfold wallTerm widthMajorant
  rw [abs_div, abs_mul, abs_mul, abs_of_pos hd, abs_of_pos (Real.exp_pos _), div_mul_eq_mul_div,
    div_le_iff₀ hd]
  calc _ = |lowPassWidthBesselCoeff 0 p.1| * |lowPassWidthBesselCoeff 0 p.2| * (Real.exp (2*(p.1+1)*r) * (p.1+p.2+4)) := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right he (by positivity)).trans (by simpa using hle))
         (by positivity)

private theorem widthTerm_diff {d r : ℝ} (hd : 0 ≤ d) (hr : r ≤ 0) (p : ℕ × ℕ) :
    |wallTerm r p * lowPassWidthRatio d p - wallTerm r p| ≤ widthMajorant p * d := by
  have h := widthRatio_bounds hd p
  rw [← mul_sub_one, abs_mul, abs_of_nonpos (sub_nonpos.mpr h.2.1), neg_sub]
  calc |wallTerm r p| * (1 - lowPassWidthRatio d p) ≤ |wallTerm r p| * ((p.1+p.2+4 : ℝ)*d) :=
         mul_le_mul_of_nonneg_left h.2.2 (abs_nonneg _)
       _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (widthTerm_bound hr p) hd

private theorem widthSeries_bound {d r : ℝ} (hd : 0 ≤ d) (hr : r ≤ 0) :
    |(∑' p, wallTerm r p * lowPassWidthRatio d p) - ∑' p, wallTerm r p| ≤
      (∑' p, widthMajorant p) * d := by
  have hs : Summable (wallTerm r) := by
    apply Summable.of_norm_bounded summable_widthMajorant
    intro p
    rw [Real.norm_eq_abs]
    calc |wallTerm r p| ≤ |wallTerm r p| * (p.1+p.2+4 : ℝ) :=
           le_mul_of_one_le_right (abs_nonneg _) (by linarith [Nat.cast_nonneg (α := ℝ) p.1, Nat.cast_nonneg (α := ℝ) p.2])
         _ ≤ _ := widthTerm_bound hr p
  have ha : Summable (fun p ↦ |wallTerm r p * lowPassWidthRatio d p - wallTerm r p|) :=
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (widthTerm_diff hd hr) (summable_widthMajorant.mul_right d)
  have hnew : Summable (fun p ↦ wallTerm r p * lowPassWidthRatio d p) := by
    simpa using ha.of_abs.add hs
  rw [← hnew.tsum_sub hs, ← Real.norm_eq_abs]
  calc _ ≤ _ := norm_tsum_le_tsum_norm (by simpa [Real.norm_eq_abs] using ha)
       _ ≤ _ := by
         rw [← tsum_mul_right]
         apply Summable.tsum_le_tsum _ (by simpa [Real.norm_eq_abs] using ha) (summable_widthMajorant.mul_right d)
         exact fun p ↦ by simpa [Real.norm_eq_abs] using widthTerm_diff hd hr p

private theorem endpointKernel_bound {r : ℝ} (hr : r ≤ 0) :
    |endpointKernel r| ≤ ∑' p, widthMajorant p := by
  have hm (p : ℕ × ℕ) : |wallTerm r p| ≤ widthMajorant p :=
    (le_mul_of_one_le_right (abs_nonneg _) (show 1 ≤ (p.1+p.2+4 : ℝ) by
      linarith [Nat.cast_nonneg (α := ℝ) p.1, Nat.cast_nonneg (α := ℝ) p.2])).trans (widthTerm_bound hr p)
  have hs : Summable (fun p ↦ |wallTerm r p|) := Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hm summable_widthMajorant
  rw [endpointKernel, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc _ ≤ 1 * |∑' p, wallTerm r p| := mul_le_mul_of_nonneg_right
         (Real.exp_le_one_iff.mpr (by linarith)) (abs_nonneg _)
       _ ≤ _ := by
         rw [one_mul, ← Real.norm_eq_abs]
         exact (norm_tsum_le_tsum_norm (by simpa [Real.norm_eq_abs] using hs)).trans
           (by simpa only [Real.norm_eq_abs] using hs.tsum_le_tsum hm summable_widthMajorant)

private theorem kernel_zero : lowPassWidthKernel 0 = endpointKernel := by
  have hP (n : ℕ) : lowPassWidthProduct 0 n = 1 := by
    induction n with
    | zero => rfl
    | succ n ih => simp [lowPassWidthProduct, ih, (show (n+1:ℝ) ≠ 0 by positivity)]
  funext r
  rw [← normalizedKernel_eq (by norm_num : (0:ℝ) ≤ 0)]
  unfold normalizedKernel endpointKernel lowPassWidthRatio
  simp [hP, (show ∀ n m : ℕ, (n+1 : ℝ)+(m+1) ≠ 0 from fun _ _ ↦ by positivity)]

private def widthScale (d : ℝ) : ℝ := (π ^ d / Real.Gamma (1+d))^2

private theorem widthScale_zero : widthScale 0 = 1 := by simp [widthScale]

/-- The scalar gamma normalization of a single Bessel coefficient is differentiable at the wall. -/
theorem differentiableAt_lowPassWidthBesselCoeff_scale :
    DifferentiableAt ℝ (fun d : ℝ ↦ π ^ d / Real.Gamma (1+d)) 0 := by
  have hg : DifferentiableAt ℝ Real.Gamma 1 := Real.differentiableAt_Gamma fun n ↦ by
    have := Nat.cast_nonneg (α := ℝ) n
    linarith
  have hg' : DifferentiableAt ℝ (fun d : ℝ ↦ Real.Gamma (1+d)) 0 := by
    apply DifferentiableAt.comp (g := Real.Gamma) (f := (1 + ·))
    · simpa using hg
    · fun_prop
  exact (by fun_prop (disch := positivity) : DifferentiableAt ℝ (fun d : ℝ ↦ Real.pi ^ d) 0).div
    hg' (by simp)

private theorem widthScale_differentiableAt : DifferentiableAt ℝ widthScale 0 :=
  differentiableAt_lowPassWidthBesselCoeff_scale.pow 2

/-- The low-pass width error is linear in the distance to the endpoint, uniformly
over the whole causal half-line. -/
theorem lowPassWidthKernel_uniform_error :
    ∃ C : ℝ, ∀ᶠ d in 𝓝[≥] (0 : ℝ), ∀ r ≤ 0,
      |lowPassWidthKernel d r - lowPassWidthKernel 0 r| ≤ C*d := by
  rw [kernel_zero]
  obtain ⟨A, hA⟩ := Asymptotics.isBigO_iff.mp widthScale_differentiableAt.isBigO_sub
  let M := ∑' p, widthMajorant p
  have hM : 0 ≤ M := tsum_nonneg fun _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have hS : ∀ᶠ d in 𝓝 (0 : ℝ), widthScale d < 2 :=
    widthScale_differentiableAt.continuousAt.eventually_lt continuousAt_const (by rw [widthScale_zero]; norm_num)
  refine ⟨2*M + |A| * M, ?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds hA, mem_nhdsWithin_of_mem_nhds hS, self_mem_nhdsWithin]
    with d hA hS hd
  change 0 ≤ d at hd
  have hs0 : 0 ≤ widthScale d := sq_nonneg _
  have hA' : |widthScale d - 1| ≤ |A| * d := by
    simp only [widthScale_zero, sub_zero, Real.norm_eq_abs, abs_of_nonneg hd] at hA
    exact hA.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hd)
  intro r hr
  have hB' : |endpointKernel r| ≤ M := endpointKernel_bound hr
  have hE : Real.exp (r/2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  let S := ∑' p, wallTerm r p * lowPassWidthRatio d p
  let T := ∑' p, wallTerm r p
  have heq : lowPassWidthKernel d r - endpointKernel r =
      widthScale d * Real.exp (r/2) * (S-T) + (widthScale d-1)*endpointKernel r := by
    rw [← normalizedKernel_eq hd]
    unfold normalizedKernel endpointKernel widthScale S T
    ring
  rw [heq]
  calc _ ≤ |widthScale d * Real.exp (r/2) * (S-T)| + |(widthScale d-1)*endpointKernel r| := abs_add_le _ _
       _ ≤ (2 * 1) * (M*d) + (|A| * d)*M := by
         rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hs0, abs_of_pos (Real.exp_pos _)]
         gcongr
         exact widthSeries_bound hd hr
       _ = _ := by ring

private theorem widthKernel_measurable (d : ℝ) : Measurable (lowPassWidthKernel d) := by
  unfold lowPassWidthKernel
  apply Measurable.mul
  · fun_prop
  · apply Measurable.tsum
    intro p
    fun_prop

/-- The finite-width crossing series tested against any integrable causal probe.
The convergence estimate scales with the probe's `L¹` norm. -/
theorem lowPassWidthKernel_integral_error :
    ∃ C : ℝ, ∀ᶠ d in 𝓝[≥] (0 : ℝ), ∀ k : ℝ → ℝ, IntegrableOn k (Iic 0) →
      |(∫ r in Iic 0, k r * lowPassWidthKernel d r) -
        ∫ r in Iic 0, k r * lowPassWidthKernel 0 r| ≤ (∫ r in Iic 0, |k r|) * (C * d) := by
  rw [kernel_zero]
  obtain ⟨C,hC⟩ := lowPassWidthKernel_uniform_error
  rw [kernel_zero] at hC
  refine ⟨C, hC.mono fun d hd k hk ↦ ?_⟩
  let μ := volume.restrict (Iic (0 : ℝ))
  have hcausal : ∀ᵐ r ∂μ, r ≤ 0 := ae_restrict_mem measurableSet_Iic
  let B := ∑' p, widthMajorant p
  have hmeas : Measurable endpointKernel := by rw [← kernel_zero]; exact widthKernel_measurable 0
  have h0 : Integrable (fun r ↦ k r * endpointKernel r) μ := by
    apply (hk.norm.mul_const |B|).mono' (hk.aestronglyMeasurable.mul hmeas.aestronglyMeasurable)
    filter_upwards [hcausal] with r hr
    change |k r * endpointKernel r| ≤ |k r| * |B|
    rw [abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    exact (endpointKernel_bound hr).trans (le_abs_self _)
  have hφ : ∀ᵐ r ∂μ, ‖k r * (lowPassWidthKernel d r - endpointKernel r)‖ ≤ ‖k r‖ * (C*d) := by
    filter_upwards [hcausal] with r hr
    simpa only [Real.norm_eq_abs, abs_mul] using mul_le_mul_of_nonneg_left (hd r hr) (abs_nonneg (k r))
  have hΔ := (hk.norm.mul_const (C*d)).mono'
    (hk.aestronglyMeasurable.mul ((widthKernel_measurable d).sub hmeas).aestronglyMeasurable) hφ
  have hw : Integrable (fun r ↦ k r * lowPassWidthKernel d r) μ := by
    apply (hΔ.add h0).congr
    exact .of_forall fun r ↦ (show k r * (lowPassWidthKernel d r - endpointKernel r) +
      k r * endpointKernel r = k r * lowPassWidthKernel d r by ring)
  change |(∫ r, k r * lowPassWidthKernel d r ∂μ) - ∫ r, k r * endpointKernel r ∂μ| ≤ _
  rw [← integral_sub hw h0, ← Real.norm_eq_abs]
  have hI := norm_integral_le_of_norm_le (hk.norm.mul_const (C*d)) hφ
  simpa only [mul_sub, Real.norm_eq_abs, integral_mul_const] using hI

/-- On causal probes the explicit finite-width Bessel/Gram crossing converges to the
endpoint observation at `d = 0`. -/
theorem lowPassWidthKernel_integral_tendsto {k : ℝ → ℝ} (hk : Integrable k)
    (hs : Function.support k ⊆ Iic 0) :
    Tendsto (fun d ↦ ∫ r, k r * lowPassWidthKernel d r) (𝓝[≥] (0 : ℝ))
      (𝓝 (∫ r, k r * lowPassWidthKernel 0 r)) := by
  rw [kernel_zero]
  obtain ⟨C,hC⟩ := lowPassWidthKernel_integral_error
  rw [kernel_zero] at hC
  have heq (f : ℝ → ℝ) : (∫ r in Iic 0, k r * f r) = ∫ r, k r * f r :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun r hr ↦ by
      rw [Function.notMem_support.mp (fun h ↦ hr (hs h)), zero_mul]
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
  · filter_upwards [hC] with d hd
    simpa only [heq, Real.norm_eq_abs] using hd k hk.integrableOn
  · have hd : Tendsto (fun d : ℝ ↦ d) (𝓝[≥] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [mul_zero] using ((hd.const_mul C).const_mul (∫ r in Iic 0, |k r|))

/-- The positive vector left by the normalized polar subtraction at width zero. -/
def lowPassWidthEndpointVector (x : ℝ) : ℝ :=
  Real.exp (-2*x) * ∑' n : ℕ, lowPassWidthBesselCoeff 0 n / (2*(n+1)) * Real.exp (-2*n*x)

/-- The slowest surviving mode has coefficient `-π²`, so the vector in the rank-one
correction is nonzero. -/
theorem lowPassWidthEndpointVector_tail :
    Tendsto (fun x ↦ Real.exp (2*x)*lowPassWidthEndpointVector x) atTop (𝓝 (-(π^2))) := by
  let a (n : ℕ) := lowPassWidthBesselCoeff 0 n / (2*(n+1))
  let g (n : ℕ) := if n = 0 then a 0 else 0
  have ha (n : ℕ) : |a n| ≤ |lowPassWidthBesselCoeff 0 n| := by
    dsimp [a]
    rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < 2*(n+1)), div_le_iff₀ (by positivity)]
    apply le_mul_of_one_le_right (abs_nonneg _)
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hpt (n : ℕ) : Tendsto (fun x : ℝ ↦ a n * Real.exp (-2*n*x)) atTop (𝓝 (g n)) := by
    cases n with
    | zero => simp [g]
    | succ n =>
      simp only [g, Nat.succ_ne_zero, ite_false]
      have hn : (-2 * ((n+1:ℕ):ℝ)) < 0 := mul_neg_of_neg_of_pos (by norm_num) (by positivity)
      simpa using (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hn)).const_mul (a (n+1))
  have hbd : ∀ᶠ x : ℝ in atTop, ∀ n : ℕ, ‖a n * Real.exp (-2*n*x)‖ ≤ |lowPassWidthBesselCoeff 0 n| := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx n
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc _ ≤ |a n| * 1 := mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr
           (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Nat.cast_nonneg _)) hx)) (abs_nonneg _)
         _ ≤ _ := by simpa using ha n
  have ht := tendsto_tsum_of_dominated_convergence (g := g) summable_lowPassWidthBesselCoeff_zero hpt hbd
  have hg : ∑' n, g n = -(π^2) := by
    simp [g, a, lowPassWidthBesselCoeff]
    ring
  rw [hg] at ht
  apply ht.congr
  intro x
  unfold lowPassWidthEndpointVector
  rw [← mul_assoc, ← Real.exp_add, show 2*x + -2*x = 0 by ring, Real.exp_zero, one_mul]


open ContinuousLinearMap InnerProductSpace


/-- Removing a unit input row gives an exact subtraction on the positive block. -/
theorem lowPassWidth_positiveCompression {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
    (T : E →L[𝕜] F) (q : E) (hq : ‖q‖=1) :
    let Fd := T - rankOne 𝕜 (T q) q
    Fd ∘L adjoint Fd = T ∘L adjoint T - rankOne 𝕜 (T q) (T q) := by
  dsimp only
  rw [map_sub, adjoint_rankOne, sub_comp, comp_sub, comp_sub,
    comp_rankOne, rankOne_comp, adjoint_adjoint, rankOne_comp_rankOne,
    inner_self_eq_norm_sq_to_K, hq]
  simp

private theorem sub_norm_div_sqrt {V : Type*} [SeminormedAddCommGroup V]
    (T A : ℝ → V) (T₀ : V) (g : ℝ → ℝ) (g₀ : ℝ)
    (hT : Tendsto (fun d ↦ ‖T d-T₀‖/Real.sqrt d) (𝓝[>] 0) (𝓝 0))
    (hn : ∀ d > 0, ‖A d‖/Real.sqrt d = g d)
    (hg : Tendsto g (𝓝[>] 0) (𝓝 g₀)) :
    Tendsto (fun d ↦ ‖T d-A d-T₀‖/Real.sqrt d) (𝓝[>] 0) (𝓝 g₀) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hlim := tendsto_iff_norm_sub_tendsto_zero.mp hg
  apply squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (g := fun d ↦ ‖T d-T₀‖/Real.sqrt d + ‖g d-g₀‖) _ (by simpa using hT.add hlim)
  filter_upwards [self_mem_nhdsWithin] with d hd
  have hs : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd
  let Δ := T d-T₀
  have hrev : |‖Δ-A d‖ - ‖A d‖| ≤ ‖Δ‖ := by
    simpa only [norm_neg, sub_neg_eq_add, sub_add_cancel] using abs_norm_sub_norm_le (Δ-A d) (-(A d))
  rw [show T d-A d-T₀ = Δ-A d by dsimp [Δ]; abel]
  calc _ ≤ |‖Δ-A d‖ / Real.sqrt d - ‖A d‖ / Real.sqrt d| +
             |‖A d‖ / Real.sqrt d - g₀| := by rw [Real.norm_eq_abs]; exact abs_sub_le _ _ _
       _ ≤ _ := by
          rw [← sub_div, abs_div, abs_of_pos hs, hn d hd, Real.norm_eq_abs]
          exact add_le_add (div_le_div_of_nonneg_right hrev hs.le) le_rfl

/-- The square-root operator-norm error from a normalized moving input vector. -/
theorem lowPassWidth_oneWay_norm_tendsto {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (T : ℝ → (E →L[ℝ] F)) (T₀ : E →L[ℝ] F) (q : ℝ → E) (v : ℝ → F) (v₀ : F)
    (hT : Tendsto (fun d ↦ ‖T d - T₀‖ / Real.sqrt d) (𝓝[>] 0) (𝓝 0))
    (hq : ∀ d > 0, ‖q d‖ = 1)
    (hv : Tendsto v (𝓝[>] 0) (𝓝 v₀)) :
    Tendsto (fun d ↦ ‖T d - Real.sqrt (2*d) • rankOne ℝ (v d) (q d) - T₀‖ / Real.sqrt d)
      (𝓝[>] 0) (𝓝 (Real.sqrt 2 * ‖v₀‖)) := by
  apply sub_norm_div_sqrt T _ T₀ (fun d ↦ Real.sqrt 2 * ‖v d‖) _ hT _
    ((tendsto_const_nhds (x := Real.sqrt 2)).mul hv.norm)
  intro d hd
  simp [norm_smul, norm_rankOne, hq d hd, Real.norm_eq_abs, abs_of_nonneg,
    Real.sqrt_nonneg, Real.sqrt_mul (show (0:ℝ) ≤ 2 by norm_num), (Real.sqrt_pos.mpr hd).ne',
    mul_div_right_comm]

section Trace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The complex rank-one operator as a nuclear endomorphism of the common flat space. -/
def lowPassPolarRow (v q : H) : nuclearEndomorphisms H :=
  ⟨(innerSL ℂ q).smulRight v, smulRight_mem_nuclearEndomorphisms _ _⟩

/-- The sharp square-root error also holds in the project's trace norm. -/
theorem lowPassWidth_oneWay_traceNorm_tendsto
    (T : ℝ → nuclearEndomorphisms H) (T₀ : nuclearEndomorphisms H) (q v : ℝ → H) (v₀ : H)
    (hT : Tendsto (fun d ↦ traceNorm (T d - T₀) / Real.sqrt d) (𝓝[>] 0) (𝓝 0))
    (hq : ∀ d > 0, ‖q d‖ = 1) (hv : Tendsto v (𝓝[>] 0) (𝓝 v₀)) :
    Tendsto (fun d ↦ traceNorm (T d - (Real.sqrt (2*d) : ℂ) • lowPassPolarRow (v d) (q d) - T₀) /
      Real.sqrt d) (𝓝[>] 0) (𝓝 (Real.sqrt 2 * ‖v₀‖)) := by
  let : Norm (nuclearEndomorphisms H) := ⟨traceNorm⟩
  let : NormedAddCommGroup (nuclearEndomorphisms H) := NormedAddCommGroup.ofCore
    (traceNorm_normedSpaceCore (H := H))
  let : SeminormedAddCommGroup (nuclearEndomorphisms H) :=
    (inferInstance : NormedAddCommGroup (nuclearEndomorphisms H)).toSeminormedAddCommGroup
  let : NormedSpace ℂ (nuclearEndomorphisms H) := NormedSpace.ofCore (traceNorm_normedSpaceCore (H := H))
  apply sub_norm_div_sqrt T _ T₀ (fun d ↦ Real.sqrt 2 * ‖v d‖) _ hT _
    ((tendsto_const_nhds (x := Real.sqrt 2)).mul hv.norm)
  intro d hd
  rw [norm_smul]
  change ‖(Real.sqrt (2*d) : ℂ)‖ * traceNorm (lowPassPolarRow (v d) (q d)) / Real.sqrt d = _
  rw [lowPassPolarRow, traceNorm_smulRight, innerSL_apply_norm, hq d hd, one_mul]
  simp [Real.sqrt_mul (show (0:ℝ) ≤ 2 by norm_num), abs_of_nonneg, Real.sqrt_nonneg, (Real.sqrt_pos.mpr hd).ne', mul_div_right_comm]
end Trace
end RiemannMasullo
