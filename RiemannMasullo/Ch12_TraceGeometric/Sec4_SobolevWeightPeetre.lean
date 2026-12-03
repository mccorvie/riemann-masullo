module

public import RiemannMasullo.Ch09_HardySobolev.Sec2
public import RiemannMasullo.ForMathlib.Analysis.SpecialFunctions.PeetreWeight

/-!
# Peetre bounds for the Sobolev weight of the base interval `{0}`

Inputs to the cofinal projection comparison of Theorem 12.4.1.1 at positive Sobolev order
(#7354). The density of `W(s) = CompactIntervalSobolev μ ℓ 0 0 s` in the logarithmic coordinate
is `w_s(t) = intervalSobolevDensity 0 0 s t = (1 + t²)^{s/2}`
(`intervalSobolevDensity_zero_zero`). For `s ≥ 0`:

* `w_s(t) ≤ 2^{s/2} w_s(u) (1 + (t - u)²)^{s/2}` (`intervalSobolevDensity_zero_zero_le_peetre`);
* `w_s(t)⁻¹ ≤ 2^{s/2} w_s(u)⁻¹ (1 + (t - u)²)^{s/2}`
  (`inv_intervalSobolevDensity_zero_zero_le_peetre`);
* `(w_s(t)⁻¹ - w_s(u)⁻¹)² w_s(t) ≤ C_s (1 + u²)^{-(s+2)/2} (1 + (t - u)²)^{(s+2)/2}`
  (`exists_sq_inv_intervalSobolevDensity_sub_inv_mul_le`). This bounds the row
  `‖J* e_u - e_u / w_s(u)‖` of the comparison.
-/

public section

namespace RiemannMasullo

/-- Paper: Theorem 12.4.1.1, pp. 515–519. The Sobolev weight of the base interval `{0}`:
`intervalSobolevDensity 0 0 s t = (1 + t²)^{s/2}`. -/
theorem intervalSobolevDensity_zero_zero (s t : ℝ) :
    intervalSobolevDensity 0 0 s t = (1 + t ^ 2) ^ (s / 2) := by
  simp [intervalSobolevDensity]

/-- Paper: Theorem 12.4.1.1, pp. 515–519. Peetre's inequality for the Sobolev weight of the base
interval `{0}`: for `s ≥ 0`, `w_s(t) ≤ 2^{s/2} w_s(u) (1 + (t - u)²)^{s/2}`. -/
theorem intervalSobolevDensity_zero_zero_le_peetre {s : ℝ} (hs : 0 ≤ s) (t u : ℝ) :
    intervalSobolevDensity 0 0 s t ≤
      2 ^ (s / 2) * intervalSobolevDensity 0 0 s u * (1 + (t - u) ^ 2) ^ (s / 2) := by
  simp only [intervalSobolevDensity_zero_zero]
  exact rpow_one_add_sq_le_peetre hs t u

/-- Paper: Theorem 12.4.1.1, pp. 515–519. Peetre's inequality for the reciprocal of the Sobolev
weight of the base interval `{0}`: for `s ≥ 0`,
`w_s(t)⁻¹ ≤ 2^{s/2} w_s(u)⁻¹ (1 + (t - u)²)^{s/2}`. -/
theorem inv_intervalSobolevDensity_zero_zero_le_peetre {s : ℝ} (hs : 0 ≤ s) (t u : ℝ) :
    (intervalSobolevDensity 0 0 s t)⁻¹ ≤
      2 ^ (s / 2) * (intervalSobolevDensity 0 0 s u)⁻¹ * (1 + (t - u) ^ 2) ^ (s / 2) := by
  simp only [intervalSobolevDensity_zero_zero]
  exact inv_rpow_one_add_sq_le_peetre hs t u

/-- Paper: Theorem 12.4.1.1, pp. 515–519. The difference of the reciprocal Sobolev weights of the
base interval `{0}`: for `s ≥ 0` there is `C ≥ 0` with
`(w_s(t)⁻¹ - w_s(u)⁻¹)² w_s(t) ≤ C (1 + u²)^{-(s+2)/2} (1 + (t - u)²)^{(s+2)/2}` for all `t`
and `u`. Integrated against `|e_u(t)|²`, it bounds the row `‖J* e_u - e_u / w_s(u)‖` of the
comparison. -/
theorem exists_sq_inv_intervalSobolevDensity_sub_inv_mul_le {s : ℝ} (hs : 0 ≤ s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t u : ℝ,
      ((intervalSobolevDensity 0 0 s t)⁻¹ - (intervalSobolevDensity 0 0 s u)⁻¹) ^ 2 *
          intervalSobolevDensity 0 0 s t ≤
        C * (1 + u ^ 2) ^ (-(s + 2) / 2) * (1 + (t - u) ^ 2) ^ ((s + 2) / 2) := by
  simp only [intervalSobolevDensity_zero_zero]
  exact exists_sq_inv_rpow_sub_inv_rpow_mul_le hs

end RiemannMasullo
