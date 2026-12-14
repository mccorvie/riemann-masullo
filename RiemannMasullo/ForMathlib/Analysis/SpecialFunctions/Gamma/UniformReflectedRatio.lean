module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Real.Pi.Bounds

/-! # Uniform polynomial bounds for reflected Gamma ratios -/

public section

open Complex MeasureTheory Set Topology
open scoped ComplexConjugate

namespace RiemannMasullo

private lemma betaIntegral_norm_le {a : ℝ} {z : ℂ} {d : ℝ}
    (ha : 0 < a) (hz : a ≤ z.re) (hd : 1 ≤ d) :
    ‖Complex.betaIntegral z d‖ ≤ 1 / a := by
  have ha' : -1 < a - 1 := by linarith
  have h : ‖Complex.betaIntegral z d‖ ≤ ∫ x : ℝ in 0..1, x ^ (a - 1) := by
    apply intervalIntegral.norm_integral_le_of_norm_le zero_le_one _ (intervalIntegral.intervalIntegrable_rpow' ha')
    filter_upwards [(volume : Measure ℝ).ae_ne (1 : ℝ)] with x hx1 hx
    have hx' : x < 1 := lt_of_le_of_ne hx.2 hx1
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx.1, ← Complex.ofReal_one,
      ← Complex.ofReal_sub, Complex.norm_cpow_eq_rpow_re_of_pos (sub_pos.mpr hx')]
    simp only [Complex.sub_re, Complex.ofReal_re]
    exact (mul_le_of_le_one_right (Real.rpow_nonneg hx.1.le _)
      (Real.rpow_le_one (sub_nonneg.mpr hx.2) (by linarith [hx.1]) (by linarith))).trans
      (Real.rpow_le_rpow_of_exponent_ge hx.1 hx.2 (by linarith))
  rw [integral_rpow (.inl ha'), sub_add_cancel, Real.one_rpow, Real.zero_rpow ha.ne', sub_zero] at h
  exact h
private lemma gamma_ratio_step (z w : ℂ) :
    ‖Complex.Gamma z / Complex.Gamma w‖ =
      ‖w‖ * ‖Complex.Gamma z / Complex.Gamma (w + 1)‖ := by
  have h := Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one w
  have he : Complex.Gamma z / Complex.Gamma w =
      w * (Complex.Gamma z / Complex.Gamma (w + 1)) := by
    simpa only [div_eq_mul_inv, one_mul, mul_left_comm] using congrArg (Complex.Gamma z * ·) h
  rw [he, norm_mul]

private lemma gamma_ratio_shift (z w : ℂ) (n : ℕ) :
    ‖Complex.Gamma z / Complex.Gamma w‖ ≤
      (‖w‖ + n) ^ n * ‖Complex.Gamma z / Complex.Gamma (w + n)‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ha : ‖w + n‖ ≤ ‖w‖ + (n : ℝ) := by simpa only [Complex.norm_natCast] using norm_add_le w (n : ℂ)
    rw [gamma_ratio_step z (w + n)] at ih
    rw [Nat.cast_succ, pow_succ, Nat.cast_succ, ← add_assoc w]
    rw [← mul_assoc] at ih
    refine ih.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) n) (by linarith) (norm_nonneg _) (by positivity)

private lemma uniform_Gamma_ratio_real_shift {a l r : ℝ} (ha : 0 < a) :
    ∃ (C : ℝ) (N : ℕ), ∀ (z : ℂ) (d : ℝ), a ≤ z.re → d ∈ Icc l r →
      ‖Complex.Gamma z / Complex.Gamma (z + d)‖ ≤ C * (1 + ‖z + d‖) ^ N := by
  obtain ⟨N, hN⟩ := exists_nat_ge (1 - l)
  let f (t : ℝ) := ‖1 / Complex.Gamma t‖
  have hf : Continuous f := by simpa only [f, one_div, Function.comp_apply] using (Complex.differentiable_one_div_Gamma.continuous.comp Complex.continuous_ofReal).norm
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image (f := f) (hf.continuousOn : ContinuousOn f (Icc (l+N) (r+N)))
  refine ⟨(1/a * M) * (1+N)^N, N, fun z d hz hd ↦ ?_⟩
  let b := d + N
  have hb : 1 ≤ b := by dsimp [b]; linarith [hd.1]
  have hpos : (0 : ℝ) < b := by linarith
  have hfb : f b ≤ M := hM ⟨b, (show b ∈ Icc (l+N) (r+N) from ⟨by dsimp [b]; linarith [hd.1],by dsimp [b]; linarith [hd.2]⟩), rfl⟩
  have hM0 : 0 ≤ M := (norm_nonneg _).trans hfb
  have hg : Complex.Gamma (b : ℂ) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hpos
  have he : Complex.Gamma z / Complex.Gamma (z + b) = Complex.betaIntegral z b * (1 / Complex.Gamma b) := by
    rw [Complex.betaIntegral_eq_Gamma_mul_div z b (ha.trans_le hz) hpos]
    field_simp [hg]
  have hbase : ‖Complex.Gamma z / Complex.Gamma (z + b)‖ ≤ 1/a * M := by
    rw [he, norm_mul]
    exact mul_le_mul (betaIntegral_norm_le ha hz hb) hfb (norm_nonneg _) (by positivity)
  have hsum : (z + (d : ℂ)) + N = z + (b : ℂ) := by simp [b, add_assoc]
  have hs := gamma_ratio_shift z (z + ↑d) N
  rw [hsum] at hs
  have hscale : ‖z + (d : ℂ)‖ + N ≤ (1+N) * (1+‖z + (d : ℂ)‖) := by
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) N) (norm_nonneg (z+(d:ℂ)))
    nlinarith
  calc
    _ ≤ _ := hs
    _ ≤ ((1+N) * (1+‖z + (d : ℂ)‖)) ^ N * (1/a * M) :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) hscale N) hbase (norm_nonneg _) (by positivity)
    _ = _ := by rw [mul_pow]; ring

private theorem scaled_gamma_ratio (q : ℝ) (hq : 0 < q) (u : ℂ) (d : ℝ) :
    ‖((q : ℂ) ^ (-u) * Complex.Gamma u) /
      ((q : ℂ) ^ (-(u + d)) * Complex.Gamma (u + d))‖ =
        q ^ d * ‖Complex.Gamma u / Complex.Gamma (u + d)‖ := by
  rw [mul_div_mul_comm, norm_mul, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hq,
    Complex.norm_cpow_eq_rpow_re_of_pos hq, ← Real.rpow_sub hq]
  simp only [Complex.neg_re, Complex.add_re, Complex.ofReal_re]
  ring_nf

private theorem uniform_Deligne_gamma_ratio_real_shift {a l r : ℝ} (ha : 0 < a) :
    ∃ (C : ℝ) (N : ℕ), ∀ (z : ℂ) (d : ℝ), a ≤ z.re → d ∈ Icc l r →
      max ‖Complex.Gammaℝ z / Complex.Gammaℝ (z + d)‖
        ‖Complex.Gammaℂ z / Complex.Gammaℂ (z + d)‖ ≤ C * (1 + ‖z + d‖) ^ N := by
  obtain ⟨Cr,Nr,hr⟩ := uniform_Gamma_ratio_real_shift (l := l/2) (r := r/2) (half_pos ha)
  obtain ⟨Cc,Nc,hc⟩ := uniform_Gamma_ratio_real_shift (l := l) (r := r) ha
  let R := Real.pi ^ (r/2) * max Cr 0
  let C := (2 * Real.pi) ^ r * max Cc 0
  have hR : 0 ≤ R := mul_nonneg (Real.rpow_nonneg Real.pi_pos.le _) (le_max_right _ _)
  have hC : 0 ≤ C := mul_nonneg (Real.rpow_nonneg (by positivity) _) (le_max_right _ _)
  refine ⟨max R C,max Nr Nc, fun z d hz hd ↦ max_le ?_ ?_⟩
  · have hden : (z + d) / 2 = z / 2 + ((d/2 : ℝ) : ℂ) := by push_cast; ring
    have hq := scaled_gamma_ratio Real.pi Real.pi_pos (z/2) (d/2)
    rw [Complex.Gammaℝ_def, Complex.Gammaℝ_def, neg_div, neg_div, hden, hq]
    have harg : a / 2 ≤ (z/2).re := by simpa using (div_le_div_of_nonneg_right hz (by norm_num : (0:ℝ) ≤ 2))
    have hb := hr (z/2) (d/2) harg ⟨by linarith [hd.1],by linarith [hd.2]⟩
    calc
      _ ≤ Real.pi ^ (r / 2) * (max Cr 0 * (1 + ‖(z+d)/2‖) ^ Nr) := by
        rw [hden]
        exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le (show 1 ≤ Real.pi by linarith [Real.pi_gt_three]) (by linarith [hd.2]))
          (hb.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))) (norm_nonneg _)
          (Real.rpow_nonneg Real.pi_pos.le _)
      _ ≤ R * (1 + ‖z+d‖) ^ Nr := by
        rw [← mul_assoc]
        apply mul_le_mul_of_nonneg_left _ hR
        apply pow_le_pow_left₀ (by positivity)
        rw [norm_div, Complex.norm_ofNat]
        linarith [norm_nonneg (z+(d:ℂ))]
      _ ≤ _ := mul_le_mul (le_max_left _ _) (pow_le_pow_right₀ (by linarith [norm_nonneg (z+(d:ℂ))]) (le_max_left _ _))
        (by positivity) (hR.trans (le_max_left _ _))
  · have hq := scaled_gamma_ratio (2*Real.pi) (by positivity) z d
    have he : ‖Complex.Gammaℂ z / Complex.Gammaℂ (z + d)‖ =
        (2 * Real.pi) ^ d * ‖Complex.Gamma z / Complex.Gamma (z + d)‖ := by
      rw [Complex.Gammaℂ_def, Complex.Gammaℂ_def, mul_assoc, mul_assoc, mul_div_mul_left _ _ (by norm_num : (2:ℂ) ≠ 0)]
      simpa using hq
    rw [he]
    calc
      _ ≤ (2*Real.pi) ^ r * (max Cc 0 * (1+‖z+d‖)^Nc) :=
        mul_le_mul (Real.rpow_le_rpow_of_exponent_le (by linarith [(show 1 ≤ Real.pi by linarith [Real.pi_gt_three])]) hd.2)
          ((hc z d hz hd).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))) (norm_nonneg _)
          (Real.rpow_nonneg (by positivity) _)
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul (le_max_right R C) (pow_le_pow_right₀ (by linarith [norm_nonneg (z+(d:ℂ))]) (le_max_right Nr Nc))
          (by positivity) (hC.trans (le_max_right _ _))

/-- On a closed positive strip, a reflected real or complex Gamma factor has polynomial
growth in the combined imaginary frequency and nonnegative real shift. The degree and
constant depend only on the strip. -/
theorem uniform_reflected_gamma {l r : ℝ} (hl : 0 < l) :
    ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ (z t : ℂ) (a : ℝ), z.re ∈ Icc l r → t.re = 0 → 0 ≤ a →
      max ‖Complex.Gammaℝ (z + t + a) / Complex.Gammaℝ (1 - (z + t) + a)‖
        ‖Complex.Gammaℂ (z + t + a) / Complex.Gammaℂ (1 - (z + t) + a)‖ ≤
          C * (1 + ‖1 - (z + t) + a‖) ^ N := by
  obtain ⟨C,N,h⟩ := uniform_Deligne_gamma_ratio_real_shift (a := l) (l := 1-2*r) (r := 1-2*l) hl
  refine ⟨max C 0,N,le_max_right _ _,fun z t a hz ht ha ↦ ?_⟩
  let u := z + t + a
  let v := 1 - (z + t) + a
  let d := 1 - 2*z.re
  have he : conj v = u + (d : ℂ) := by
    apply Complex.ext <;> simp [v, u, d, ht] <;> ring
  have hu : l ≤ u.re := by simp [u,ht]; linarith [hz.1]
  have hd : d ∈ Icc (1-2*r) (1-2*l) := ⟨by dsimp [d]; linarith [hz.2],by dsimp [d]; linarith [hz.1]⟩
  have hb := h u d hu hd
  rw [← he, Complex.norm_conj] at hb
  change max ‖Complex.Gammaℝ u / Complex.Gammaℝ v‖ ‖Complex.Gammaℂ u / Complex.Gammaℂ v‖ ≤ _
  rw [norm_div, norm_div, Complex.Gammaℝ_conj, Complex.Gammaℂ_conj, Complex.norm_conj, Complex.norm_conj] at hb
  rw [norm_div, norm_div]
  exact hb.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))

end RiemannMasullo
