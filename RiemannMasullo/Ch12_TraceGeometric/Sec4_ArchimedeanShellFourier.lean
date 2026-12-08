module

public import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Archimedean Fourier estimates on dyadic shells

The scaled integration-by-parts bound applies to each shell in the real and
complex completion. The modulus cutoffs satisfy derivative bounds uniform
in the positive rescaling parameter.
-/

open Filter MeasureTheory Set VectorFourier
open scoped ContDiff FourierTransform Topology

public noncomputable section

namespace RiemannMasullo

section Fourier

variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The order-`n` Fourier decay estimate using only the top derivative at that order. -/
theorem norm_pow_mul_norm_fourier_le_integral_iteratedFDeriv
    {f : V → E} {N : ℕ∞} (hf : ContDiff ℝ N f)
    (hfi : ∀ (k : ℕ), k ≤ N → Integrable (iteratedFDeriv ℝ k f))
    {n : ℕ} (hn : n ≤ N) (w : V) :
    (2 * Real.pi * ‖w‖) ^ n * ‖𝓕 f w‖ ≤ ∫ x, ‖iteratedFDeriv ℝ n f x‖ := by
  let M := fourierPowSMulRight (-innerSL ℝ) (𝓕 f) w n
  have hM : ‖M‖ ≤ ∫ x, ‖iteratedFDeriv ℝ n f x‖ := by
    have h := Real.norm_fourier_le_integral_norm (iteratedFDeriv ℝ n f) w
    rw [Real.fourier_iteratedFDeriv hf hfi hn] at h
    exact h
  have hinner : (-(innerSL (E := V) ℝ)) w w = -(‖w‖ ^ 2) := by
    simp only [neg_apply, innerSL_apply_apply, real_inner_self_eq_norm_sq]
  have hcoeff : ‖(- (2 * (Real.pi : ℂ) * Complex.I))‖ = 2 * Real.pi := by
    simp
  have hprod : ‖(∏ _ : Fin n, (-(innerSL (E := V) ℝ)) w w)‖ = (‖w‖ * ‖w‖) ^ n := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hinner, norm_pow, norm_neg,
      Real.norm_of_nonneg (by positivity), pow_two]
  have heval' : (2 * Real.pi * (‖w‖ * ‖w‖)) ^ n * ‖𝓕 f w‖ ≤ ‖M‖ * ‖w‖ ^ n := by
    calc
      _ = ‖M (fun _ : Fin n => w)‖ := by
        dsimp only [M]
        rw [fourierPowSMulRight_apply, norm_smul, norm_smul, norm_pow, hcoeff, hprod,
          mul_pow, mul_assoc]
      _ ≤ _ := by
        simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
          M.le_opNorm (fun _ : Fin n => w)
  have h := heval'.trans (mul_le_mul_of_nonneg_right hM (by positivity))
  rw [← mul_assoc, mul_pow, mul_right_comm] at h
  rcases eq_or_ne n 0 with rfl | hn0
  · simpa only [pow_zero, one_mul, mul_one] using h
  rcases eq_or_ne w 0 with rfl | hw
  · rw [norm_zero, mul_zero, zero_pow hn0, zero_mul]
    exact integral_nonneg (fun _ => norm_nonneg _)
  exact (mul_le_mul_iff_left₀ (pow_pos (norm_pos_iff.mpr hw) n)).mp h

/-- At scale `r`, the Fourier transform is bounded by the zeroth and scaled top derivative
masses. This applies to the real and complex archimedean places viewed as Euclidean spaces. -/
theorem one_add_scaled_norm_pow_mul_norm_fourier_le
    {f : V → E} {N : ℕ∞} (hf : ContDiff ℝ N f)
    (hfi : ∀ (k : ℕ), k ≤ N → Integrable (iteratedFDeriv ℝ k f))
    {n : ℕ} (hn : n ≤ N) (r : ℝ) (hr : 0 ≤ r) (w : V) :
    (1 + (2 * Real.pi * r * ‖w‖) ^ n) * ‖𝓕 f w‖ ≤
      (∫ x, ‖f x‖) + r ^ n * ∫ x, ‖iteratedFDeriv ℝ n f x‖ := by
  have h0 := Real.norm_fourier_le_integral_norm f w
  have hn' := mul_le_mul_of_nonneg_left
    (norm_pow_mul_norm_fourier_le_integral_iteratedFDeriv hf hfi hn w) (pow_nonneg hr n)
  rw [add_mul, one_mul]
  apply add_le_add h0
  rw [mul_right_comm (2 * Real.pi), mul_comm (2 * Real.pi * ‖w‖), mul_pow, mul_assoc]
  exact hn'

/-- The scaled Fourier bound for a compactly supported smooth shell. -/
theorem one_add_scaled_norm_pow_mul_norm_fourier_le_of_hasCompactSupport
    {f : V → E} {n : ℕ} (hf : ContDiff ℝ n f) (hs : HasCompactSupport f)
    (r : ℝ) (hr : 0 ≤ r) (w : V) :
    (1 + (2 * Real.pi * r * ‖w‖) ^ n) * ‖𝓕 f w‖ ≤
      (∫ x, ‖f x‖) + r ^ n * ∫ x, ‖iteratedFDeriv ℝ n f x‖ := by
  apply one_add_scaled_norm_pow_mul_norm_fourier_le (N := n) hf _ (le_refl _) r hr w
  intro k hk
  exact (hf.continuous_iteratedFDeriv (by exact_mod_cast hk)).integrable_of_hasCompactSupport
    (hs.iteratedFDeriv k)

end Fourier

private theorem exists_bound_scaled_iteratedFDeriv_of_constant_outside_ball
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V]
    {g : V → ℝ} {k : ℕ} (hg : ContDiff ℝ k g)
    {R L : ℝ} (hL : ∀ x : V, R < ‖x‖ → g x = L) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (a : ℝ) (x : V),
      ‖x‖ ^ k * ‖iteratedFDeriv ℝ k (fun y : V => g (a • y)) x‖ ≤ B := by
  let G (x : V) := ‖x‖ ^ k * ‖iteratedFDeriv ℝ k g x‖
  have hGc : Continuous G :=
    (continuous_norm.pow k).mul (hg.continuous_iteratedFDeriv' |>.norm)
  obtain ⟨B, hB⟩ := ((isCompact_closedBall (0 : V) R).image hGc).bddAbove
  refine ⟨max ‖L‖ B, (norm_nonneg _).trans (le_max_left _ _), fun a x => ?_⟩
  have hGbound (z : V) : G z ≤ max ‖L‖ B := by
    rcases le_or_gt ‖z‖ R with hz | hz
    · exact (hB ⟨z, by simpa [Metric.mem_closedBall, dist_zero_right] using hz, rfl⟩).trans
        (le_max_right _ _)
    · have hloc : g =ᶠ[𝓝 z] (fun _ : V => L) := by
        filter_upwards [((isOpen_lt continuous_const continuous_norm).mem_nhds hz)] with y hy
        exact hL y hy
      rcases eq_or_ne k 0 with rfl | hk
      · simp [G, norm_iteratedFDeriv_zero, hL z hz]
      · have hd : iteratedFDeriv ℝ k g z = 0 := by
          simpa only [iteratedFDeriv_const_of_ne hk, Pi.zero_apply] using
            (hloc.iteratedFDeriv (𝕜 := ℝ) k).eq_of_nhds
        simp only [G, hd, norm_zero, mul_zero]
        exact (norm_nonneg _).trans (le_max_left _ _)
  rw [iteratedFDeriv_comp_const_smul a hg, norm_smul, norm_pow, ← mul_assoc, ← mul_pow,
    mul_comm ‖x‖ ‖a‖, ← norm_smul]
  exact hGbound (a • x)

/-- Uniform scaled Fréchet derivatives of the cutoff composed with the real
local modulus. The cutoff is constant in a neighborhood of the origin. -/
theorem exists_bound_scaled_iteratedFDeriv_real_norm_cutoff (k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (c : ℝ) (x : ℝ), 0 ≤ c →
      ‖x‖ ^ k * ‖iteratedFDeriv ℝ k
        (fun y : ℝ => Real.smoothTransition (c * ‖y‖ - 1)) x‖ ≤ B := by
  let g (x : ℝ) := Real.smoothTransition (‖x‖ - 1)
  have heq : g = fun x : ℝ =>
      Real.smoothTransition (x - 1) + Real.smoothTransition (-x - 1) := by
    funext x
    rcases le_or_gt 0 x with hx | hx
    · have hzero : Real.smoothTransition (-x - 1) = 0 :=
        Real.smoothTransition.zero_of_nonpos (by linarith)
      simp [g, Real.norm_eq_abs, abs_of_nonneg hx, hzero]
    · have hzero : Real.smoothTransition (x - 1) = 0 :=
        Real.smoothTransition.zero_of_nonpos (by linarith)
      simp [g, Real.norm_eq_abs, abs_of_neg hx, hzero]
  have hg : ContDiff ℝ k g := by rw [heq]; fun_prop
  obtain ⟨B, hB0, hB⟩ :=
    exists_bound_scaled_iteratedFDeriv_of_constant_outside_ball hg (R := 2) (L := 1)
      (fun x hx => Real.smoothTransition.one_of_one_le (by linarith))
  refine ⟨B, hB0, fun c x hc => ?_⟩
  simpa only [g, norm_smul, Real.norm_of_nonneg hc] using hB c x

/-- Uniform scaled Fréchet derivatives of the cutoff composed with the squared
local modulus. The complex place is the real Euclidean space `ℂ`. -/
theorem exists_bound_scaled_iteratedFDeriv_norm_sq_cutoff
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [ProperSpace V] (k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (c : ℝ) (x : V), 0 ≤ c →
      ‖x‖ ^ k * ‖iteratedFDeriv ℝ k
        (fun y : V => Real.smoothTransition (c * ‖y‖ ^ 2 - 1)) x‖ ≤ B := by
  let g (x : V) := Real.smoothTransition (‖x‖ ^ 2 - 1)
  have hg : ContDiff ℝ k g :=
    Real.smoothTransition.contDiff.comp ((contDiff_norm_sq ℝ).sub contDiff_const)
  obtain ⟨B, hB0, hB⟩ :=
    exists_bound_scaled_iteratedFDeriv_of_constant_outside_ball hg (R := 2) (L := 1)
      (fun x hx => Real.smoothTransition.one_of_one_le (by nlinarith))
  refine ⟨B, hB0, fun c x hc => ?_⟩
  simpa only [g, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg c), mul_pow,
    Real.sq_sqrt hc] using hB (Real.sqrt c) x

section Symbol

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private theorem contDiffAt_norm_natPow_cpow (d : ℕ) (s : ℂ) (k : ℕ)
    {x : V} (hx : x ≠ 0) :
    ContDiffAt ℝ k (fun y : V => ((‖y‖ ^ d : ℝ) : ℂ) ^ s) x := by
  have hn : ContDiffAt ℝ k (fun y : V => ‖y‖ ^ d) x :=
    (contDiffAt_norm ℝ hx).pow d
  have hl := Complex.ofRealCLM.contDiff.contDiffAt.comp x
    (hn.log (pow_ne_zero _ (norm_ne_zero_iff.mpr hx)))
  have he := (hl.mul contDiffAt_const : ContDiffAt ℝ k
    (fun y : V => (Real.log (‖y‖ ^ d) : ℂ) * s) x).cexp
  refine he.congr_of_eventuallyEq ?_
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hpos] with y hy
  have hy' : 0 < ‖y‖ ^ d := pow_pos hy _
  change ((‖y‖ ^ d : ℝ) : ℂ) ^ s = Complex.exp ((Real.log (‖y‖ ^ d) : ℂ) * s)
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hy'.ne'), Complex.ofReal_log hy'.le]

/-- Imaginary powers of the normalized local modulus have scale-invariant
Fréchet derivative bounds. Use `d = 1` on the real line and `d = 2` on the
complex line with its real inner product. -/
theorem exists_bound_scaled_iteratedFDeriv_norm_natPow_cpow
    [ProperSpace V] (d : ℕ) {s : ℂ} (hs : s.re = 0) (k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : V, x ≠ 0 →
      ‖x‖ ^ k * ‖iteratedFDeriv ℝ k (fun y : V => ((‖y‖ ^ d : ℝ) : ℂ) ^ s) x‖ ≤ B := by
  let f (y : V) := ((‖y‖ ^ d : ℝ) : ℂ) ^ s
  let g (y : V) := (Real.smoothTransition (4 * ‖y‖ ^ 2 - 1) : ℂ) * f y
  have hg : ContDiff ℝ k g := by
    refine contDiff_iff_contDiffAt.mpr fun x => ?_
    by_cases hx : x = 0
    · subst x
      have hzero : ContDiffAt ℝ k (fun _ : V => (0 : ℂ)) 0 := contDiffAt_const
      refine hzero.congr_of_eventuallyEq ?_
      have hnear : {y : V | ‖y‖ < 1 / 2} ∈ 𝓝 (0 : V) :=
        (isOpen_lt continuous_norm continuous_const).mem_nhds (by norm_num)
      filter_upwards [hnear] with y hy
      change ‖y‖ < 1 / 2 at hy
      have hz : Real.smoothTransition (4 * ‖y‖ ^ 2 - 1) = 0 :=
        Real.smoothTransition.zero_of_nonpos (by nlinarith [norm_nonneg y])
      simp [g, hz]
    · have hcut : ContDiff ℝ k (fun y : V => Real.smoothTransition (4 * ‖y‖ ^ 2 - 1)) :=
        Real.smoothTransition.contDiff.comp
          ((contDiff_const.mul (contDiff_norm_sq ℝ)).sub contDiff_const)
      exact (Complex.ofRealCLM.contDiff.comp hcut).contDiffAt.mul
        (contDiffAt_norm_natPow_cpow d s k hx)
  obtain ⟨B, hB⟩ :=
    ((isCompact_sphere (0 : V) 1).image (hg.continuous_iteratedFDeriv').norm).bddAbove
  refine ⟨max 0 B, le_max_left _ _, fun x hx => ?_⟩
  let r := ‖x‖
  let a := (↑(r ^ d) : ℂ) ^ s
  have hr : 0 < r := norm_pos_iff.mpr hx
  have ha : ‖a‖ = 1 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (pow_pos hr _) s, hs, Real.rpow_zero]
  have hunit : ‖r⁻¹ • x‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_cancel₀ hr.ne']
  have hmem : r⁻¹ • x ∈ Metric.sphere (0 : V) 1 := by
    simpa [Metric.mem_sphere, dist_zero_right] using hunit
  have hcut : (fun y : V => ‖r⁻¹ • y‖) ⁻¹' Ioi (3 / 4) ∈ 𝓝 x := by
    apply IsOpen.mem_nhds (isOpen_Ioi.preimage (continuous_const_smul _ |>.norm))
    simp [hunit]
    norm_num
  have hloc : f =ᶠ[𝓝 x] fun y : V => a • g (r⁻¹ • y) := by
    filter_upwards [hcut] with y hy
    change 3 / 4 < ‖r⁻¹ • y‖ at hy
    have hone : Real.smoothTransition (4 * ‖r⁻¹ • y‖ ^ 2 - 1) = 1 :=
      Real.smoothTransition.one_of_one_le (by nlinarith)
    have hrad : r ^ d * ‖r⁻¹ • y‖ ^ d = ‖y‖ ^ d := by
      rw [← mul_pow, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), ← mul_assoc,
        mul_inv_cancel₀ hr.ne', one_mul]
    simp only [a, g, hone, Complex.ofReal_one, one_mul, f, smul_eq_mul]
    rw [← Complex.mul_cpow_ofReal_nonneg (pow_nonneg hr.le _) (pow_nonneg (norm_nonneg _) _),
      ← Complex.ofReal_mul, hrad]
  have hDer := (hloc.iteratedFDeriv (𝕜 := ℝ) k).eq_of_nhds
  have hgcomp : ContDiff ℝ k (fun y : V => g (r⁻¹ • y)) :=
    hg.comp (contDiff_const_smul _)
  rw [hDer, iteratedFDeriv_const_smul_apply' hgcomp.contDiffAt,
    iteratedFDeriv_comp_const_smul _ hg, norm_smul, ha, one_mul, norm_smul, norm_pow,
    Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
  calc
    _ = ‖iteratedFDeriv ℝ k g (r⁻¹ • x)‖ := by
      change r ^ k * (r⁻¹ ^ k * _) = _
      rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hr.ne', one_pow, one_mul]
    _ ≤ max 0 B := (hB ⟨_, hmem, rfl⟩).trans (le_max_right _ _)

private theorem contDiff_scaledNormCutoff (d : ℕ) (c : ℝ) (hc : 0 ≤ c) (k : ℕ) :
    ContDiff ℝ k (fun y : V => Real.smoothTransition (c * ‖y‖ ^ d - 1)) := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  by_cases hx : x = 0
  · subst x
    by_cases hd : d = 0
    · simp [hd, contDiffAt_const]
    have hpos : 0 < (c + 1)⁻¹ := inv_pos.mpr (by positivity)
    have hnear : {y : V | ‖y‖ < (c + 1)⁻¹} ∈ 𝓝 (0 : V) :=
      (isOpen_lt continuous_norm continuous_const).mem_nhds (by simpa using hpos)
    have hz : ContDiffAt ℝ k (fun _ : V => (0 : ℝ)) 0 := contDiffAt_const
    refine hz.congr_of_eventuallyEq ?_
    filter_upwards [hnear] with y hy
    change ‖y‖ < (c + 1)⁻¹ at hy
    have hu : (c + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have hpow : ‖y‖ ^ d ≤ ‖y‖ :=
      pow_le_of_le_one (norm_nonneg y) (hy.le.trans hu) hd
    apply Real.smoothTransition.zero_of_nonpos
    have h_y : ‖y‖ * (c + 1) ≤ 1 :=
      (le_inv_mul_iff₀' (c := c + 1) (by linarith)).mp (by simpa only [mul_one] using hy.le)
    nlinarith [mul_le_mul_of_nonneg_left hpow hc, norm_nonneg y]
  · have hn : ContDiffAt ℝ k (fun y : V => ‖y‖ ^ d) x := (contDiffAt_norm ℝ hx).pow d
    have hh : ContDiffAt ℝ k (fun y : V => c * ‖y‖ ^ d - 1) x :=
      (contDiffAt_const.mul hn).sub contDiffAt_const
    exact Real.smoothTransition.contDiffAt.comp x hh

private theorem exists_bound_scaled_iteratedFDeriv_norm_cutoff
    [ProperSpace V] {d : ℕ} (hd : d ≠ 0) (k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (c : ℝ) (x : V), 0 ≤ c →
      ‖x‖ ^ k * ‖iteratedFDeriv ℝ k
        (fun y : V => Real.smoothTransition (c * ‖y‖ ^ d - 1)) x‖ ≤ B := by
  let g (x : V) := Real.smoothTransition (1 * ‖x‖ ^ d - 1)
  have hg : ContDiff ℝ k g := contDiff_scaledNormCutoff d 1 one_pos.le k
  obtain ⟨B, hB0, hB⟩ :=
    exists_bound_scaled_iteratedFDeriv_of_constant_outside_ball hg (R := 2) (L := 1)
      (fun x hx => Real.smoothTransition.one_of_one_le (by
        have hxd := le_self_pow₀ (show 1 ≤ ‖x‖ by linarith) hd
        linarith))
  refine ⟨B, hB0, fun c x hc => ?_⟩
  let a := c ^ ((d : ℝ)⁻¹)
  have ha0 : 0 ≤ a := Real.rpow_nonneg hc _
  have had : a ^ d = c := by
    change (c ^ ((d : ℝ)⁻¹)) ^ d = c
    rw [← Real.rpow_natCast, ← Real.rpow_mul hc, inv_mul_cancel₀ (by exact_mod_cast hd),
      Real.rpow_one]
  simpa only [g, norm_smul, Real.norm_of_nonneg ha0, mul_pow, had, one_mul] using hB a x

private theorem scaled_iteratedFDeriv_mul_le
    {U : Set V} (hU : IsOpen U) {f g : V → ℂ} {n : ℕ}
    (hf : ContDiffOn ℝ n f U) (hg : ContDiffOn ℝ n g U)
    {x : V} (hx : x ∈ U) (A B : ℕ → ℝ) (hA0 : ∀ i, 0 ≤ A i)
    (hA : ∀ i, ‖x‖ ^ i * ‖iteratedFDeriv ℝ i f x‖ ≤ A i)
    (hB : ∀ i, ‖x‖ ^ i * ‖iteratedFDeriv ℝ i g x‖ ≤ B i) :
    ‖x‖ ^ n * ‖iteratedFDeriv ℝ n (fun y => f y * g y) x‖ ≤
      ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * A i * B (n - i) := by
  have h := norm_iteratedFDerivWithin_mul_le hf hg hU.uniqueDiffOn hx (le_refl (n : WithTop ℕ∞))
  simp_rw [iteratedFDerivWithin_of_isOpen _ hU hx] at h
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have hi' : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have hpow : ‖x‖ ^ n = ‖x‖ ^ i * ‖x‖ ^ (n - i) := by
    rw [← pow_add, Nat.add_sub_of_le hi']
  rw [hpow]
  have h := mul_le_mul (hA i) (hB (n - i)) (by positivity) (hA0 i)
  calc
    _ = (n.choose i : ℝ) * ((‖x‖ ^ i * ‖iteratedFDeriv ℝ i f x‖) *
        (‖x‖ ^ (n - i) * ‖iteratedFDeriv ℝ (n - i) g x‖)) := by ring
    _ ≤ (n.choose i : ℝ) * (A i * B (n - i)) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

/-- Uniform local symbol estimates for the rising norm cutoff times an imaginary
norm power times a rescaled fixed smooth bump. Both cutoff parameters can vary
independently. The bound is uniform away from the zero of the local norm. -/
theorem exists_bound_scaled_iteratedFDeriv_cutoff_norm_cpow_mul_bump
    [ProperSpace V] {d : ℕ} (hd : d ≠ 0) {s : ℂ} (hs : s.re = 0)
    {b : V → ℝ} (hb : ContDiff ℝ ∞ b) (hbc : HasCompactSupport b) (k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (c a : ℝ) (x : V), 0 ≤ c → x ≠ 0 →
      ‖x‖ ^ k * ‖iteratedFDeriv ℝ k (fun y : V =>
        (Real.smoothTransition (c * ‖y‖ ^ d - 1) : ℂ) *
        (((‖y‖ ^ d : ℝ) : ℂ) ^ s) * (b (a • y) : ℂ)) x‖ ≤ B := by
  obtain ⟨R, hR⟩ := hbc.isBounded.subset_closedBall (0 : V)
  have hb₀ (x : V) (hx : R < ‖x‖) : b x = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro ht
    have := hR ht
    rw [Metric.mem_closedBall, dist_zero_right] at this
    exact hx.not_ge this
  choose A hA₀ hA using fun j : ℕ =>
    exists_bound_scaled_iteratedFDeriv_norm_cutoff (V := V) hd j
  choose C hC₀ hC using fun j : ℕ =>
    exists_bound_scaled_iteratedFDeriv_norm_natPow_cpow (V := V) d hs j
  choose D hD₀ hD using fun j : ℕ =>
    exists_bound_scaled_iteratedFDeriv_of_constant_outside_ball (k := j)
      (hb.of_le (by simp)) hb₀
  let E (j : ℕ) := ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * A i * C (j - i)
  have hE₀ (j : ℕ) : 0 ≤ E j := Finset.sum_nonneg fun i _ => by positivity [hA₀ i, hC₀ (j - i)]
  refine ⟨∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * E i * D (k - i),
    Finset.sum_nonneg fun i _ => by positivity [hE₀ i, hD₀ (k - i)], fun c a x hc hx => ?_⟩
  let q (y : V) := Real.smoothTransition (c * ‖y‖ ^ d - 1)
  let p (y : V) := ((‖y‖ ^ d : ℝ) : ℂ) ^ s
  let u (y : V) := b (a • y)
  let U : Set V := {0}ᶜ
  have hU : IsOpen U := isClosed_singleton.isOpen_compl
  have hxU : x ∈ U := by simpa [U] using hx
  have hq (j : ℕ) : ContDiff ℝ j q := contDiff_scaledNormCutoff d c hc j
  have hp (j : ℕ) : ContDiffOn ℝ j p U := fun y hy =>
    (contDiffAt_norm_natPow_cpow d s j (by simpa [U] using hy)).contDiffWithinAt
  have hu (j : ℕ) : ContDiff ℝ j u := (hb.of_le (by simp)).comp (contDiff_const_smul _)
  have hqC (j : ℕ) : ContDiff ℝ j fun y => (q y : ℂ) := Complex.ofRealCLM.contDiff.comp (hq j)
  have huC (j : ℕ) : ContDiff ℝ j fun y => (u y : ℂ) := Complex.ofRealCLM.contDiff.comp (hu j)
  have hqBound (j : ℕ) : ‖x‖ ^ j * ‖iteratedFDeriv ℝ j (fun y => (q y : ℂ)) x‖ ≤ A j := by
    change ‖x‖ ^ j * ‖iteratedFDeriv ℝ j (Complex.ofRealLI ∘ q) x‖ ≤ A j
    rw [Complex.ofRealLI.norm_iteratedFDeriv_comp_left (hq j).contDiffAt le_rfl]
    exact hA j c x hc
  have huBound (j : ℕ) : ‖x‖ ^ j * ‖iteratedFDeriv ℝ j (fun y => (u y : ℂ)) x‖ ≤ D j := by
    change ‖x‖ ^ j * ‖iteratedFDeriv ℝ j (Complex.ofRealLI ∘ u) x‖ ≤ D j
    rw [Complex.ofRealLI.norm_iteratedFDeriv_comp_left (hu j).contDiffAt le_rfl]
    exact hD j a x
  have hE (j : ℕ) : ‖x‖ ^ j * ‖iteratedFDeriv ℝ j (fun y => (q y : ℂ) * p y) x‖ ≤ E j :=
    scaled_iteratedFDeriv_mul_le hU (hqC j).contDiffOn (hp j) hxU A C hA₀ hqBound
      (fun i => hC i x hx)
  exact scaled_iteratedFDeriv_mul_le hU ((hqC k).contDiffOn.mul (hp k))
    (huC k).contDiffOn hxU E D hE₀ hE huBound

end Symbol

section DyadicSummation

private def dyadicWeight (d n : ℕ) (j : ℤ) : ℝ :=
  ((2 : ℝ) ^ j) ^ d / (1 + ((2 : ℝ) ^ j) ^ n)

private theorem summable_dyadicWeight {d n : ℕ} (hd : 0 < d) (hn : d < n) :
    Summable (dyadicWeight d n) := by
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · have hlt : (2 : ℝ) ^ d / 2 ^ n < 1 :=
      (div_lt_one (by positivity)).mpr (pow_lt_pow_right₀ (by norm_num) hn)
    have hsum : Summable (fun k : ℕ ↦ ((2 : ℝ) ^ d / 2 ^ n) ^ k) :=
      summable_geometric_of_norm_lt_one (by
        rwa [Real.norm_of_nonneg (by positivity)])
    apply hsum.of_nonneg_of_le (fun _ ↦ by unfold dyadicWeight; positivity)
    intro k
    rw [dyadicWeight, zpow_natCast]
    calc
      _ ≤ ((2 : ℝ) ^ k) ^ d / ((2 : ℝ) ^ k) ^ n :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      _ = _ := by rw [div_pow, ← pow_mul, ← pow_mul, mul_comm k d, mul_comm k n,
        pow_mul, pow_mul]
  · have hlt : ((2 : ℝ) ^ d)⁻¹ < 1 :=
      (inv_lt_one₀ (by positivity)).mpr (one_lt_pow₀ (by norm_num) (Nat.ne_of_gt hd))
    have hsum : Summable (fun k : ℕ ↦ (((2 : ℝ) ^ d)⁻¹) ^ k) :=
      summable_geometric_of_norm_lt_one (by
        rwa [Real.norm_of_nonneg (by positivity)])
    apply hsum.of_nonneg_of_le (fun _ ↦ by unfold dyadicWeight; positivity)
    intro k
    rw [dyadicWeight, zpow_neg, zpow_natCast]
    calc
      _ ≤ (((2 : ℝ) ^ k)⁻¹) ^ d / 1 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (le_add_of_nonneg_right (by positivity))
      _ = _ := by rw [div_one, inv_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm k d]

/-- Dyadic shell bounds with arbitrarily rapid decay at large radii sum to
inverse normalized modulus decay. The denominator `1 + u ^ d` includes the
uniform bound for small `u`. -/
theorem exists_bound_sum_dyadicFourierShells {d n : ℕ} (hd : 0 < d) (hn : d < n) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ u : ℝ, 0 ≤ u →
      let F (j : ℤ) := ((2 : ℝ) ^ j) ^ d /
        ((1 + ((2 : ℝ) ^ j) ^ n) * (1 + (u * (2 : ℝ) ^ j) ^ n))
      Summable F ∧ (∑' j, F j) ≤ B / (1 + u ^ d) := by
  have hw := summable_dyadicWeight hd hn
  let S := ∑' j, dyadicWeight d n j
  refine ⟨S * (1 + (2 : ℝ) ^ d), mul_nonneg (tsum_nonneg (fun _ ↦ by unfold dyadicWeight; positivity))
    (by positivity), ?_⟩
  intro u hu F
  have hge (j : ℤ) : 0 ≤ F j := by dsimp [F]; positivity
  have hle (j : ℤ) : F j ≤ dyadicWeight d n j := by
    change _ ≤ _ / _
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    exact le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity))
  have hF := hw.of_nonneg_of_le hge hle
  have hFsum : (∑' j, F j) ≤ S := hF.tsum_le_tsum hle hw
  refine ⟨hF, (le_div_iff₀ (by positivity : 0 < 1 + u ^ d)).mpr ?_⟩
  rw [mul_add, mul_one, mul_add, mul_one]
  apply add_le_add hFsum
  rcases eq_or_lt_of_le hu with rfl | hu
  · simp only [zero_pow (Nat.ne_of_gt hd), mul_zero]
    exact mul_nonneg (tsum_nonneg (fun _ ↦ by unfold dyadicWeight; positivity)) (by positivity)
  obtain ⟨m, hm, hm'⟩ := exists_mem_Ico_zpow hu (by norm_num : (1 : ℝ) < 2)
  rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one] at hm'
  have hShift : Summable (fun j : ℤ ↦ dyadicWeight d n (j + m)) :=
    (Equiv.addRight m).summable_iff.mpr hw
  have hShiftSum : (∑' j : ℤ, dyadicWeight d n (j + m)) = S :=
    (Equiv.addRight m).tsum_eq _
  rw [← hF.tsum_mul_right, ← hShiftSum, ← hShift.tsum_mul_right]
  apply (hF.mul_right _).tsum_le_tsum _ (hShift.mul_right _)
  intro j
  unfold dyadicWeight
  have hLow : (2 : ℝ) ^ (j + m) ≤ u * (2 : ℝ) ^ j := by
    rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    exact mul_le_mul_of_nonneg_left hm (by positivity) |>.trans_eq (mul_comm _ _)
  have hHigh : u ^ d ≤ ((2 : ℝ) ^ m) ^ d * (2 : ℝ) ^ d := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hu.le hm'.le d
  calc
    F j * u ^ d ≤ (((2 : ℝ) ^ j) ^ d / (1 + (u * (2 : ℝ) ^ j) ^ n)) * u ^ d := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      exact le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right (by positivity))
    _ ≤ (((2 : ℝ) ^ j) ^ d / (1 + ((2 : ℝ) ^ (j + m)) ^ n)) * u ^ d := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      gcongr
    _ ≤ (((2 : ℝ) ^ j) ^ d / (1 + ((2 : ℝ) ^ (j + m)) ^ n)) *
        (((2 : ℝ) ^ m) ^ d * (2 : ℝ) ^ d) := mul_le_mul_of_nonneg_left hHigh (by positivity)
    _ = _ := by
      rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), mul_pow]
      ring


open scoped RealInnerProductSpace

/-- The inverse normalized modulus decay follows from the mass and scaled
highest-derivative bounds of an actual dyadic shell decomposition. -/
theorem exists_bound_norm_fourier_of_dyadicShells
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {d n : ℕ} (hd : 0 < d) (hn : d < n) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (f : V → ℂ) (g : ℤ → V → ℂ),
      (∀ j, ContDiff ℝ n (g j)) → (∀ j, HasCompactSupport (g j)) →
      (∀ᵐ x ∂(volume : Measure V), HasSum (fun j ↦ g j x) (f x)) →
      ∀ C : ℝ, 0 ≤ C →
        (∀ j : ℤ,
          (∫ x, ‖g j x‖) + ((2 : ℝ) ^ j) ^ n * (∫ x, ‖iteratedFDeriv ℝ n (g j) x‖) ≤
            C * (((2 : ℝ) ^ j) ^ d / (1 + ((2 : ℝ) ^ j) ^ n))) →
        ∀ w : V, ‖𝓕 f w‖ ≤ C * B / (1 + (2 * Real.pi * ‖w‖) ^ d) := by
  obtain ⟨B, hB, hSum⟩ := exists_bound_sum_dyadicFourierShells hd hn
  refine ⟨B, hB, ?_⟩
  intro f g hSmooth hCompact hDecomp C hC hMass w
  let u := 2 * Real.pi * ‖w‖
  let A (j : ℤ) := ((2 : ℝ) ^ j) ^ d /
    ((1 + ((2 : ℝ) ^ j) ^ n) * (1 + (u * (2 : ℝ) ^ j) ^ n))
  obtain ⟨hA, hAsum⟩ := hSum u (by dsimp [u]; positivity)
  have hL1 (j : ℤ) : (∫ x, ‖g j x‖) ≤ C * dyadicWeight d n j := by
    apply le_trans _ (hMass j)
    exact le_add_of_nonneg_right
      (mul_nonneg (by positivity) (integral_nonneg (fun _ ↦ norm_nonneg _)))
  have hL1sum : Summable (fun j ↦ ∫ x, ‖g j x‖) :=
    ((summable_dyadicWeight hd hn).mul_left C).of_nonneg_of_le
      (fun _ ↦ integral_nonneg (fun _ ↦ norm_nonneg _)) hL1
  let phase (x : V) := Complex.exp ((↑(-2 * Real.pi * ⟪x, w⟫) : ℂ) * Complex.I)
  have hPhase (x : V) : ‖phase x‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hPhaseCont : Continuous phase := by dsimp [phase]; fun_prop
  have hInt (j : ℤ) : Integrable (fun x ↦ phase x * g j x) := by
    have hi : Integrable (g j) (volume : Measure V) :=
      (hSmooth j).continuous.integrable_of_hasCompactSupport (hCompact j)
    exact Integrable.bdd_mul (c := 1) hi hPhaseCont.aestronglyMeasurable
      (ae_of_all _ fun x ↦ (hPhase x).le)
  have hIntSum : Summable (fun j ↦ ∫ x, ‖phase x * g j x‖) := by
    simpa only [norm_mul, hPhase, one_mul] using hL1sum
  have hFourier (h : V → ℂ) : 𝓕 h w = ∫ x, phase x * h x := by
    rw [Real.fourier_eq']
    rfl
  have hEquality : 𝓕 f w = ∑' j, 𝓕 (g j) w := by
    simp_rw [hFourier]
    rw [integral_tsum_of_summable_integral_norm hInt hIntSum]
    apply integral_congr_ae
    filter_upwards [hDecomp] with x hx
    exact (hx.mul_left (phase x)).tsum_eq.symm
  have hPoint (j : ℤ) : ‖𝓕 (g j) w‖ ≤ C * A j := by
    have hf := one_add_scaled_norm_pow_mul_norm_fourier_le_of_hasCompactSupport
      (hSmooth j) (hCompact j) ((2 : ℝ) ^ j) (by positivity) w
    have hscale : 2 * Real.pi * (2 : ℝ) ^ j * ‖w‖ = u * (2 : ℝ) ^ j := by
      dsimp [u]
      ring
    rw [hscale, mul_comm (1 + (u * (2 : ℝ) ^ j) ^ n)] at hf
    have hPos : 0 < 1 + (u * (2 : ℝ) ^ j) ^ n := by dsimp [u]; positivity
    have h := (le_div_iff₀ hPos).mpr (hf.trans (hMass j))
    simpa only [A, div_mul_eq_mul_div, div_div, mul_div_assoc] using h
  have hSummable : Summable (fun j ↦ ‖𝓕 (g j) w‖) :=
    (hA.mul_left C).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hPoint
  rw [hEquality]
  calc
    _ ≤ ∑' j, ‖𝓕 (g j) w‖ := norm_tsum_le_tsum_norm hSummable
    _ ≤ ∑' j, C * A j := hSummable.tsum_le_tsum hPoint (hA.mul_left C)
    _ ≤ C * B / (1 + u ^ d) := by
      rw [hA.tsum_mul_left, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hAsum hC

end DyadicSummation

end RiemannMasullo
