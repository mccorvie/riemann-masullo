module

public import RiemannMasullo.Ch07_PeriodicSchauderBases.Sec2
public import Mathlib.Analysis.Distribution.TestFunction

/-! # A compactly supported dyadic difference -/

@[expose] public noncomputable section

open Function MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions

namespace RiemannMasullo.DyadicDifference

local notation "U" => 𝓓((Opens.mk (Ioo (2 : ℝ) 4) isOpen_Ioo), ℂ)
local notation "K" => (Compacts.mk (Icc (0 : ℝ) (Real.log 4)) isCompact_Icc)

/-- Paper: Example 7.2.2.7, p. 326. With a and b both equal to two, the
support window has endpoints one and four. -/
theorem window : Icc ((2 : ℝ) / 2) (2 * 2) = Icc 1 4 := by
  norm_num

/-- Paper: Example 7.2.2.7, p. 326. There is a nonzero smooth test function
compactly supported in the open interval from two to four. -/
theorem exists_test : ∃ u : U, u ≠ 0 := by
  obtain ⟨b, hs, hc, hd, _, h₃⟩ :=
    exists_contDiff_tsupport_subset (n := ⊤)
      (isOpen_Ioo.mem_nhds (show (3 : ℝ) ∈ Ioo 2 4 by norm_num))
  have hsub : tsupport (Complex.ofRealCLM ∘ b) ⊆ tsupport b :=
    tsupport_comp_subset (map_zero Complex.ofRealCLM) b
  let v : U := ⟨Complex.ofRealCLM ∘ b, Complex.ofRealCLM.contDiff.comp hd,
    hc.of_isClosed_subset (isClosed_tsupport _) hsub, hsub.trans hs⟩
  refine ⟨v, fun hv ↦ ?_⟩
  have hzero : (b 3 : ℂ) = 0 := congrArg (fun f : U ↦ f 3) hv
  simp [h₃] at hzero

variable (u : {u : U // u ≠ 0})

/-- Paper: Example 7.2.2.7, p. 326. Subtract the test function at twice the argument
from its value at the argument.
Deviation: The radial tests use their zero extension to the real line, the domain of
Mathlib’s Mellin transform. -/
def φ (x : ℝ) : ℂ := u.val x - u.val (2 * x)

/-- Paper: Example 7.2.2.7, p. 326. The dilated summand is supported strictly
between one and two. -/
theorem translate_support : tsupport (fun x : ℝ ↦ u.val (2 * x)) ⊆ Ioo 1 2 := by
  intro x hx
  have h : 2 * x ∈ Ioo (2 : ℝ) 4 :=
    u.val.tsupport_subset (tsupport_comp_subset_preimage
      (f := fun y : ℝ ↦ 2 * y) (u.val : ℝ → ℂ) (by fun_prop) hx)
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

private theorem exists_log_profile (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f)
    (hs : tsupport f ⊆ Icc 1 4) :
    ∃ g : 𝓓_{K}(ℝ, ℂ), ∀ y : ℝ, g y = f (Real.exp y) := by
  refine ⟨⟨f ∘ Real.exp, hf.comp Real.contDiff_exp, ?_⟩, fun _ ↦ rfl⟩
  intro y hy
  change f (Real.exp y) = 0
  apply image_eq_zero_of_notMem_tsupport
  intro h
  obtain ⟨hl, hr⟩ := hs h
  change y ∉ Icc (0 : ℝ) (Real.log 4) at hy
  have h0 : Real.exp 0 ≤ Real.exp y := by rwa [Real.exp_zero]
  exact hy ⟨Real.exp_le_exp.mp h0,
    (Real.le_log_iff_exp_le (by norm_num)).mpr hr⟩

/-- Paper: Example 7.2.2.7, p. 326. The difference is a smooth test function
supported in the window from one to four.
Deviation: The section's fixed-support space uses the logarithmic coordinate. -/
theorem supported_profile : ∃ f : 𝓓_{K}(ℝ, ℂ), ∀ y : ℝ, f y = φ u (Real.exp y) := by
  apply exists_log_profile
  · exact u.val.contDiff.sub (u.val.contDiff.comp
      (contDiff_const.mul contDiff_id : ContDiff ℝ ∞ (fun x : ℝ ↦ 2 * x)))
  · exact (tsupport_sub (u.val : ℝ → ℂ) (fun x : ℝ ↦ u.val (2 * x))).trans
      (union_subset
        (u.val.tsupport_subset.trans (Ioo_subset_Icc_self.trans (Icc_subset_Icc_left (by norm_num))))
        ((translate_support u).trans (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right (by norm_num)))))

/-- Paper: Example 7.2.2.7, p. 326. The dyadic periodization of the difference vanishes.
Deviation: Its argument is the fixed-support logarithmic profile of the radial function. -/
theorem periodization_zero :
    cyclicPeriodization 2 (by norm_num) (compactLogProfileInclusion K (supported_profile u).choose)
      = 0 := by
  refine (cyclicPeriodization_mem_ker_iff 2 (by norm_num) _).mpr ?_
  obtain ⟨g, hg⟩ := exists_log_profile (u.val : ℝ → ℂ) u.val.contDiff
    (u.val.tsupport_subset.trans (Ioo_subset_Icc_self.trans (Icc_subset_Icc_left (by norm_num))))
  refine ⟨compactLogProfileInclusion K g, fun y ↦ ?_⟩
  change (supported_profile u).choose y = g y - g (y + Real.log 2)
  rw [(supported_profile u).choose_spec y, hg y, hg (y + Real.log 2)]
  change u.val (Real.exp y) - u.val (2 * Real.exp y) = _
  rw [Real.exp_add, Real.exp_log (by norm_num : 0 < (2 : ℝ)), mul_comm (Real.exp y)]

/-- Paper: Example 7.2.2.7, p. 326. The first n + 1 forward translates telescope. -/
theorem forward_partial_sum (x : ℝ) (hx : 0 < x) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), φ u (2 ^ j * x) = u.val x - u.val (2 ^ (n + 1) * x) := by
  have hterm (j : ℕ) :
      φ u (2 ^ j * x) = u.val (2 ^ j * x) - u.val (2 ^ (j + 1) * x) := by
    change u.val (2 ^ j * x) - u.val (2 * (2 ^ j * x)) = _
    rw [pow_succ', mul_assoc]
  simpa only [hterm, pow_zero, one_mul] using
    Finset.sum_range_sub' (fun j : ℕ ↦ u.val (2 ^ j * x)) (n + 1)

private theorem test_eq_zero_of_four_lt {t : ℝ} (ht : 4 < t) : u.val t = 0 :=
  u.val.zero_on_compl (show t ∉ Ioo (2 : ℝ) 4 from fun h ↦ ht.asymm h.2)

/-- Paper: Example 7.2.2.7, p. 326. Once the last argument exceeds four, the partial
sum already equals the primitive. -/
theorem forward_partial_sum_stable (x : ℝ) (hx : 0 < x) (n : ℕ) (hn : 4 < 2 ^ (n + 1) * x) :
    ∑ j ∈ Finset.range (n + 1), φ u (2 ^ j * x) = u.val x := by
  rw [forward_partial_sum u x hx n, test_eq_zero_of_four_lt u hn, sub_zero]

/-- Paper: Example 7.2.2.7, p. 326. The full forward sum recovers the primitive. -/
theorem forward_sum (x : ℝ) (hx : 0 < x) : HasSum (fun j : ℕ ↦ φ u (2 ^ j * x)) (u.val x) := by
  have ht : Filter.Tendsto (fun j : ℕ ↦ (2 : ℝ) ^ j * x) Filter.atTop Filter.atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).atTop_mul_const hx
  obtain ⟨n, hn⟩ := Filter.eventually_atTop.mp (ht.eventually_gt_atTop 4)
  have hz (j : ℕ) (hj : n ≤ j) : u.val (2 ^ j * x) = 0 :=
    test_eq_zero_of_four_lt u (hn j hj)
  rw [← forward_partial_sum_stable u x hx n (hn (n + 1) (Nat.le_succ n))]
  apply hasSum_sum_of_ne_finset_zero
  intro j hj
  have hj' : n + 1 ≤ j := Nat.le_of_not_gt fun h ↦ hj (Finset.mem_range.mpr h)
  change u.val (2 ^ j * x) - u.val (2 * (2 ^ j * x)) = 0
  rw [← mul_assoc, ← pow_succ', hz j (by omega), hz (j + 1) (by omega), sub_self]

/-- Paper: Example 7.2.2.7, p. 326. The recovered primitive has support in the
closed interval from two to four. -/
theorem primitive_support : tsupport (u.val : ℝ → ℂ) ⊆ Icc 2 4 := by
  exact u.val.tsupport_subset.trans Ioo_subset_Icc_self

/-- Paper: Example 7.2.2.7, p. 326. The Mellin multiplier of the dyadic difference
is one minus two to the power minus s. -/
theorem mellin_difference (s : ℂ) :
    mellin (φ u) s = (1 - (2 : ℂ) ^ (-s)) * mellin (u.val : ℝ → ℂ) s := by
  have hc : ContinuousOn (fun t : ℝ ↦ (t : ℂ) ^ (s - 1)) (Ioo 2 4) :=
    Complex.continuous_ofReal.continuousOn.cpow_const fun _ ht ↦
      Complex.ofReal_mem_slitPlane.mpr (zero_lt_two.trans ht.1)
  have h₁ : MellinConvergent (u.val : ℝ → ℂ) s := by
    unfold MellinConvergent
    refine Integrable.integrableOn ?_
    exact u.val.integrable_bilin (ContinuousLinearMap.mul ℂ ℂ).flip
      (hc.locallyIntegrableOn measurableSet_Ioo)
  have h₂ := (MellinConvergent.comp_mul_left (a := 2) (by norm_num)).mpr h₁
  change mellin (fun t : ℝ ↦ u.val t - u.val (2 * t)) s = _
  rw [(hasMellin_sub h₁ h₂).2, mellin_comp_mul_left _ _ (by norm_num : 0 < (2 : ℝ))]
  simp only [Complex.ofReal_ofNat, smul_eq_mul, sub_mul, one_mul]

local notation "node" => (fun m : ℤ ↦ -2 * (Real.pi : ℂ) * Complex.I * m / Real.log 2)

/-- Paper: Example 7.2.2.7, p. 326. Two to the power minus the sample frequency is one. -/
theorem sample_power (m : ℤ) : (2 : ℂ) ^ (-node m) = 1 := by
  have hlog : (Real.log 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.log_pos (by norm_num)).ne'
  have hlog₂ : Complex.log (2 : ℂ) = (Real.log 2 : ℂ) := by
    simpa only [Complex.ofReal_ofNat] using
      (Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 2)).symm
  rw [Complex.cpow_def_of_ne_zero (by norm_num : (2 : ℂ) ≠ 0), hlog₂]
  calc
    Complex.exp ((Real.log 2 : ℂ) * (-node m)) =
        Complex.exp ((m : ℂ) * (2 * Real.pi * Complex.I)) := by
      congr 1
      dsimp only
      field_simp [hlog]
    _ = 1 := Complex.exp_int_mul_two_pi_mul_I m

/-- Paper: Example 7.2.2.7, p. 326. All the Mellin samples at the negative Fourier
frequencies vanish. -/
theorem mellin_sample (m : ℤ) : mellin (φ u) (node m) = 0 := by
  rw [mellin_difference, sample_power, sub_self, zero_mul]

end RiemannMasullo.DyadicDifference
