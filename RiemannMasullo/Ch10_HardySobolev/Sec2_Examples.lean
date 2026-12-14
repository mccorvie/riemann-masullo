module

public import RiemannMasullo.Ch10_HardySobolev.Sec2
import RiemannMasullo.ForMathlib.MeasureTheory.Group.Arithmetic

/-! # The scalar Mellin transform under dilation -/

public section

namespace RiemannMasullo

open MeasureTheory Set
open scoped Distributions NNReal

variable (f : 𝓓(⟨Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ))

/-- The exponential parametrization carries Lebesgue measure to positive-real Haar measure. -/
private theorem mellinHaar_eq_expIntegral (g : ℝ → ℂ) (s : ℂ) :
    (∫ x : ℝ≥0ˣ, g (x.val : ℝ) * ((x.val : ℝ) : ℂ) ^ s ∂positiveRealHaar) =
      ∫ u : ℝ, g (Real.exp u) * (Real.exp u : ℂ) ^ s := by
  let : BorelSpace ℝ≥0ˣ := borelSpace_units_of_continuousInv₀ ℝ≥0
  let e : ℝ ≃ₜ ℝ≥0ˣ :=
    Real.expOrderIso.toHomeomorph.trans (Nonneg.unitsHomeomorphPos ℝ).symm
  have hmap : positiveRealHaar = volume.map e := by
    unfold positiveRealHaar
    congr 1
    funext u
    apply Units.ext
    exact Subtype.ext (Real.coe_toNNReal _ (Real.exp_pos u).le)
  rw [hmap, e.isClosedEmbedding.integral_map]
  rfl

/-- Paper: Example 10.2.2.14, p. 574.
The Mellin transform on the line of real part `b` integrates the test function against
the character `x ↦ x^(b+it)` with Haar measure `dx/x`. -/
theorem mellin_testFunction_eq_haarIntegral (b t : ℝ) :
    mellin f (b + t * Complex.I) =
      ∫ x : ℝ≥0ˣ, f (x.val : ℝ) * ((x.val : ℝ) : ℂ) ^ (b + t * Complex.I) ∂positiveRealHaar := by
  rw [mellinHaar_eq_expIntegral, mellin, ← integral_comp_exp]
  apply integral_congr_ae
  filter_upwards with u
  let s : ℂ := b + t * Complex.I
  change Real.exp u • ((Real.exp u : ℂ) ^ (s - 1) • f (Real.exp u)) =
    f (Real.exp u) * (Real.exp u : ℂ) ^ s
  have hpow :=
    Complex.cpow_add (1 : ℂ) (s - 1) (Complex.ofReal_ne_zero.mpr (Real.exp_pos u).ne')
  rw [Complex.cpow_one, add_comm 1, sub_add_cancel] at hpow
  rw [Complex.real_smul, smul_eq_mul, ← mul_assoc, ← hpow, mul_comm]

/-- Paper: Example 10.2.2.14, p. 574.
In the coordinate `u = log x`, the Mellin integral has weight `exp (b*u)` and
Fourier kernel `exp (i*t*u)` with respect to Lebesgue measure. -/
theorem mellin_testFunction_eq_logIntegral (b t : ℝ) :
    mellin f (b + t * Complex.I) =
      ∫ u : ℝ, (Real.exp (b * u) : ℂ) * f (Real.exp u) * Complex.exp ((t * u : ℝ) * Complex.I) := by
  rw [mellin_testFunction_eq_haarIntegral, mellinHaar_eq_expIntegral]
  apply integral_congr_ae
  filter_upwards with u
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos u).ne'),
    ← Complex.ofReal_log (Real.exp_pos u).le, Real.log_exp, Complex.ofReal_exp]
  simp only [Complex.ofReal_mul]
  rw [mul_comm _ (f (Real.exp u)), mul_assoc, ← Complex.exp_add]
  congr 2
  ring

/-- Paper: Example 10.2.2.14, p. 574.
Passing from the imaginary axis to the line of real part `b` multiplies the test function
in the logarithmic coordinate by `exp (b*u)`. -/
theorem mellin_testFunction_lineShift (b t : ℝ) :
    mellin f (b + t * Complex.I) =
      mellin (fun x ↦ (Real.exp (b * Real.log x) : ℂ) * f x) (t * Complex.I) := by
  calc
    mellin f (b + t * Complex.I) =
        mellin (fun x ↦ (x : ℂ) ^ (b : ℂ) • f x) (t * Complex.I) := by
      rw [mellin_cpow_smul, add_comm (t * Complex.I) (b : ℂ)]
    _ = _ := by
      unfold mellin
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
      have hx' : 0 < x := hx
      simp only [smul_eq_mul, ← Complex.ofReal_cpow hx'.le, Real.rpow_def_of_pos hx',
        mul_comm (Real.log x) b]

/-- Paper: Example 10.2.2.14, p. 574.
Replacing `f x` by `f (x/a)` multiplies its Mellin transform at `b+it` by `a^(b+it)`. -/
theorem mellin_testFunction_dilate {a : ℝ} (ha : 0 < a) (b t : ℝ) :
    mellin (fun x ↦ f (x / a)) (b + t * Complex.I) =
      (a : ℂ) ^ (b + t * Complex.I) * mellin f (b + t * Complex.I) := by
  simp only [div_eq_mul_inv]
  rw [mellin_comp_mul_right (⇑f) _ (inv_pos.mpr ha), Complex.ofReal_inv,
    Complex.inv_cpow_ofReal_nonneg ha.le, Complex.cpow_neg, inv_inv, smul_eq_mul]

/-- Paper: Example 10.2.2.14, p. 574.
The dilation multiplier has modulus `a^b` at every height `t`. -/
theorem norm_mellin_dilationMultiplier {a : ℝ} (ha : 0 < a) (b t : ℝ) :
    ‖(a : ℂ) ^ (b + t * Complex.I)‖ = a ^ b := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos ha]
  simp [Complex.mul_re]

/-- Paper: Example 10.2.2.14, p. 574.
Dilation multiplies the absolute value of the Mellin transform by `a^b` along the entire line. -/
theorem norm_mellin_testFunction_dilate {a : ℝ} (ha : 0 < a) (b t : ℝ) :
    ‖mellin (fun x ↦ f (x / a)) (b + t * Complex.I)‖ =
      a ^ b * ‖mellin f (b + t * Complex.I)‖ := by
  rw [mellin_testFunction_dilate f ha, norm_mul, norm_mellin_dilationMultiplier ha]

/-- Paper: Example 10.2.2.14, p. 574.
On the imaginary axis the dilation multiplier has modulus one. -/
theorem norm_mellin_dilationMultiplier_imaginaryAxis {a : ℝ} (ha : 0 < a) (t : ℝ) :
    ‖(a : ℂ) ^ (t * Complex.I)‖ = 1 := by
  simpa using norm_mellin_dilationMultiplier ha 0 t

/-- Paper: Example 10.2.2.14, p. 574.
A constant bounds the dilation multiplier on every line of a compact interval exactly when
it bounds `a^b` for every real part `b` in the interval. -/
theorem norm_mellin_dilationMultiplier_le_on_Icc_iff {a : ℝ} (ha : 0 < a)
    {l r : ℝ} (hlr : l ≤ r) (C : ℝ) :
    (∀ b ∈ Icc l r, ∀ t : ℝ, ‖(a : ℂ) ^ (b + t * Complex.I)‖ ≤ C) ↔
      ∀ b ∈ Icc l r, a ^ b ≤ C := by
  simp only [norm_mellin_dilationMultiplier ha, forall_const]

end RiemannMasullo
