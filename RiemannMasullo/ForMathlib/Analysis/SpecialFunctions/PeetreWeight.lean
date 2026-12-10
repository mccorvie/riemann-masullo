module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Peetre's inequality for the Japanese bracket

For `s ≥ 0` let `w_s(t) = (1 + t²)^{s/2}`. This file proves

* Peetre's inequality `w_s(t) ≤ 2^{s/2} w_s(u) (1 + (t - u)²)^{s/2}`
  (`rpow_one_add_sq_le_peetre`), and the same bound for `w_s⁻¹`
  (`inv_rpow_one_add_sq_le_peetre`);
* a bound for the difference of the reciprocal weights,
  `(w_s(t)⁻¹ - w_s(u)⁻¹)² w_s(t) ≤ C_s (1 + u²)^{-(s+2)/2} (1 + (t - u)²)^{(s+2)/2}`
  (`exists_sq_inv_rpow_sub_inv_rpow_mul_le`). Near the diagonal, `|t - u| ≤ |u| / 2`, it follows
  from the mean value theorem for `x ↦ x^{-s/2}`; away from it, `1 + u² ≤ 4 (1 + (t - u)²)`, from
  Peetre's inequality.
-/

public section

namespace RiemannMasullo

/-- Peetre's inequality for squares: `1 + t² ≤ 2 (1 + u²) (1 + (t - u)²)`. -/
theorem one_add_sq_le_two_mul_one_add_sq_mul_one_add_sq (t u : ℝ) :
    1 + t ^ 2 ≤ 2 * (1 + u ^ 2) * (1 + (t - u) ^ 2) := by
  nlinarith [sq_nonneg (u - (t - u)), sq_nonneg (u * (t - u))]

/-- Peetre's inequality for the Japanese bracket: for `s ≥ 0`,
`(1 + t²)^{s/2} ≤ 2^{s/2} (1 + u²)^{s/2} (1 + (t - u)²)^{s/2}`. -/
theorem rpow_one_add_sq_le_peetre {s : ℝ} (hs : 0 ≤ s) (t u : ℝ) :
    (1 + t ^ 2) ^ (s / 2) ≤
      2 ^ (s / 2) * (1 + u ^ 2) ^ (s / 2) * (1 + (t - u) ^ 2) ^ (s / 2) := by
  rw [← Real.mul_rpow (by positivity) (by positivity),
    ← Real.mul_rpow (by positivity) (by positivity)]
  exact Real.rpow_le_rpow (by positivity) (one_add_sq_le_two_mul_one_add_sq_mul_one_add_sq t u)
    (by positivity)

/-- Peetre's inequality for the reciprocal of the Japanese bracket: for `s ≥ 0`,
`(1 + t²)^{-s/2} ≤ 2^{s/2} (1 + u²)^{-s/2} (1 + (t - u)²)^{s/2}`. -/
theorem inv_rpow_one_add_sq_le_peetre {s : ℝ} (hs : 0 ≤ s) (t u : ℝ) :
    ((1 + t ^ 2) ^ (s / 2))⁻¹ ≤
      2 ^ (s / 2) * ((1 + u ^ 2) ^ (s / 2))⁻¹ * (1 + (t - u) ^ 2) ^ (s / 2) := by
  have h := rpow_one_add_sq_le_peetre hs u t
  rw [show (u - t) ^ 2 = (t - u) ^ 2 by ring] at h
  have ht : 0 < (1 + t ^ 2) ^ (s / 2) := Real.rpow_pos_of_pos (by positivity) _
  have hu : 0 < (1 + u ^ 2) ^ (s / 2) := Real.rpow_pos_of_pos (by positivity) _
  rw [inv_le_iff_one_le_mul₀ ht,
    show 2 ^ (s / 2) * ((1 + u ^ 2) ^ (s / 2))⁻¹ * (1 + (t - u) ^ 2) ^ (s / 2) *
        (1 + t ^ 2) ^ (s / 2) =
      (2 ^ (s / 2) * (1 + t ^ 2) ^ (s / 2) * (1 + (t - u) ^ 2) ^ (s / 2)) /
        (1 + u ^ 2) ^ (s / 2) by field_simp,
    one_le_div hu]
  exact h

/-- The mean value theorem for `x ↦ x^{-p}` on `[m, ∞)`, with `m > 0` and `p ≥ 0`. -/
private theorem abs_rpow_neg_sub_rpow_neg_le {p m a b : ℝ} (hp : 0 ≤ p) (hm : 0 < m)
    (ha : m ≤ a) (hb : m ≤ b) :
    |a ^ (-p) - b ^ (-p)| ≤ p * |a - b| / (m * m ^ p) := by
  have hderiv : ∀ x ∈ Set.Ici m,
      HasDerivWithinAt (fun x : ℝ ↦ x ^ (-p)) (-p * x ^ (-p - 1)) (Set.Ici m) x :=
    fun x hx ↦ (Real.hasDerivAt_rpow_const (Or.inl (hm.trans_le hx).ne')).hasDerivWithinAt
  have hbound : ∀ x ∈ Set.Ici m, ‖-p * x ^ (-p - 1)‖ ≤ p * m ^ (-p - 1) := fun x hx ↦ by
    have hx0 : 0 < x := hm.trans_le hx
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg hp,
      abs_of_pos (Real.rpow_pos_of_pos hx0 _)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hm hx (by linarith)) hp
  have h := (convex_Ici m).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound hb ha
  have hm' : m ^ (-p - 1) = (m * m ^ p)⁻¹ := by
    rw [show -p - 1 = -(1 + p) by ring, Real.rpow_neg hm.le, Real.rpow_add hm, Real.rpow_one]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, hm'] at h
  rw [div_eq_mul_inv, mul_right_comm]
  exact h

/-- The difference of the reciprocal Japanese brackets: for `s ≥ 0` there is `C ≥ 0` with
`((1 + t²)^{-s/2} - (1 + u²)^{-s/2})² (1 + t²)^{s/2} ≤
C (1 + u²)^{-(s+2)/2} (1 + (t - u)²)^{(s+2)/2}` for all `t` and `u`. -/
theorem exists_sq_inv_rpow_sub_inv_rpow_mul_le {s : ℝ} (hs : 0 ≤ s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t u : ℝ,
      (((1 + t ^ 2) ^ (s / 2))⁻¹ - ((1 + u ^ 2) ^ (s / 2))⁻¹) ^ 2 * (1 + t ^ 2) ^ (s / 2) ≤
        C * (1 + u ^ 2) ^ (-(s + 2) / 2) * (1 + (t - u) ^ 2) ^ ((s + 2) / 2) := by
  set p := s / 2 with hp_def
  have hp : 0 ≤ p := by positivity
  set C₁ : ℝ := 4 ^ p * 4 + 4 * 2 ^ p
  set C₂ : ℝ := p ^ 2 * (4 ^ p * 4) ^ 2 * (25 / 4) * (9 / 4) ^ p
  have hC₁ : 0 ≤ C₁ := by positivity
  have hC₂ : 0 ≤ C₂ := by positivity
  refine ⟨C₁ + C₂, by positivity, fun t u ↦ ?_⟩
  set A := 1 + t ^ 2 with hA_def
  set B := 1 + u ^ 2 with hB_def
  set D := 1 + (t - u) ^ 2 with hD_def
  have hA1 : 1 ≤ A := by simp only [hA_def]; nlinarith [sq_nonneg t]
  have hB1 : 1 ≤ B := by simp only [hB_def]; nlinarith [sq_nonneg u]
  have hD1 : 1 ≤ D := by simp only [hD_def]; nlinarith [sq_nonneg (t - u)]
  have hA0 : 0 < A := by linarith
  have hB0 : 0 < B := by linarith
  have hD0 : 0 < D := by linarith
  set α := A ^ p with hα_def
  set β := B ^ p with hβ_def
  set δ := D ^ p with hδ_def
  have hα1 : 1 ≤ α := Real.one_le_rpow hA1 hp
  have hβ1 : 1 ≤ β := Real.one_le_rpow hB1 hp
  have hδ1 : 1 ≤ δ := Real.one_le_rpow hD1 hp
  have hα0 : 0 < α := by linarith
  have hβ0 : 0 < β := by linarith
  have hδ0 : 0 < δ := by linarith
  have hRHS : (C₁ + C₂) * B ^ (-(s + 2) / 2) * D ^ ((s + 2) / 2) =
      (C₁ + C₂) * (D * δ / (B * β)) := by
    rw [show -(s + 2) / 2 = -(1 + p) by rw [hp_def]; ring,
      show (s + 2) / 2 = 1 + p by rw [hp_def]; ring, Real.rpow_neg hB0.le,
      Real.rpow_add hB0, Real.rpow_add hD0, Real.rpow_one, Real.rpow_one, ← hβ_def, ← hδ_def]
    field_simp
  rw [hRHS]
  have hR0 : 0 < D * δ / (B * β) := by positivity
  -- Peetre: `α ≤ 2^p β δ`.
  have hPeetre : α ≤ 2 ^ p * β * δ := rpow_one_add_sq_le_peetre hs t u
  by_cases hfar : B ≤ 4 * D
  · -- Away from the diagonal.
    have hβδ : β ≤ 4 ^ p * δ := by
      rw [hβ_def, hδ_def, ← Real.mul_rpow (by norm_num) hD0.le]
      exact Real.rpow_le_rpow hB0.le hfar hp
    have hsq : (α⁻¹ - β⁻¹) ^ 2 * α ≤ (α⁻¹ ^ 2 + β⁻¹ ^ 2) * α := by
      refine mul_le_mul_of_nonneg_right ?_ hα0.le
      nlinarith [mul_pos (inv_pos.mpr hα0) (inv_pos.mpr hβ0)]
    have h1 : α⁻¹ ^ 2 * α ≤ 4 ^ p * 4 * (D * δ / (B * β)) := by
      rw [show α⁻¹ ^ 2 * α = α⁻¹ by field_simp]
      refine (inv_le_one_of_one_le₀ hα1).trans ?_
      rw [mul_div_assoc', le_div_iff₀ (by positivity), one_mul]
      calc B * β ≤ 4 * D * (4 ^ p * δ) := mul_le_mul hfar hβδ hβ0.le (by positivity)
        _ = 4 ^ p * 4 * (D * δ) := by ring
    have h2 : β⁻¹ ^ 2 * α ≤ 4 * 2 ^ p * (D * δ / (B * β)) := by
      rw [show β⁻¹ ^ 2 * α = α / β / β by field_simp, div_le_iff₀ hβ0,
        div_le_iff₀ hβ0]
      calc α ≤ 2 ^ p * β * δ := hPeetre
        _ ≤ 2 ^ p * β * δ * (4 * D / B) := by
            refine le_mul_of_one_le_right (by positivity) ?_
            rw [one_le_div hB0]
            exact hfar
        _ = 4 * 2 ^ p * (D * δ / (B * β)) * β * β := by field_simp
    calc (α⁻¹ - β⁻¹) ^ 2 * α ≤ (α⁻¹ ^ 2 + β⁻¹ ^ 2) * α := hsq
      _ = α⁻¹ ^ 2 * α + β⁻¹ ^ 2 * α := by ring
      _ ≤ C₁ * (D * δ / (B * β)) := by
          simp only [C₁]
          linarith
      _ ≤ (C₁ + C₂) * (D * δ / (B * β)) :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC₂) hR0.le
  · -- Near the diagonal.
    push Not at hfar
    have hd : 4 * (t - u) ^ 2 ≤ u ^ 2 := by simp only [hB_def, hD_def] at hfar; linarith
    have habs : 2 * |t - u| ≤ |u| := by
      have h4 : (2 * |t - u|) ^ 2 ≤ |u| ^ 2 := by
        rw [mul_pow, sq_abs, sq_abs]
        linarith
      exact (sq_le_sq₀ (by positivity) (abs_nonneg u)).mp h4
    have hut : |u| ≤ |t| + |t - u| := by
      have := abs_sub (t) (t - u)
      rwa [show t - (t - u) = u by ring] at this
    have htu' : |t| ≤ |u| + |t - u| := by
      have := abs_add_le (t - u) u
      rwa [show t - u + u = t by ring, add_comm] at this
    have htplus : |t + u| ≤ |t - u| + 2 * |u| := by
      have := abs_add_le (t - u) (2 * u)
      rwa [show t - u + 2 * u = t + u by ring, abs_mul, abs_two] at this
    have ht_lo : u ^ 2 ≤ 4 * t ^ 2 := by
      have h2 : |u| ≤ 2 * |t| := by linarith
      have := pow_le_pow_left₀ (abs_nonneg u) h2 2
      rw [mul_pow, sq_abs, sq_abs] at this
      norm_num at this
      linarith
    have ht_hi : 4 * t ^ 2 ≤ 9 * u ^ 2 := by
      have h2 : 2 * |t| ≤ 3 * |u| := by linarith
      have := pow_le_pow_left₀ (by positivity) h2 2
      rw [mul_pow, mul_pow, sq_abs, sq_abs] at this
      norm_num at this
      linarith
    have hAm : B / 4 ≤ A := by simp only [hA_def, hB_def]; linarith
    have hBm : B / 4 ≤ B := by linarith
    have hAB : |A - B| ≤ 5 / 2 * |u| * |t - u| := by
      rw [show A - B = (t - u) * (t + u) by simp only [hA_def, hB_def]; ring, abs_mul]
      calc |t - u| * |t + u| ≤ |t - u| * (5 / 2 * |u|) :=
            mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
        _ = 5 / 2 * |u| * |t - u| := by ring
    have hMVT := abs_rpow_neg_sub_rpow_neg_le hp (by positivity) hAm hBm
    rw [Real.rpow_neg hA0.le, Real.rpow_neg hB0.le] at hMVT
    have hm : (B / 4) * (B / 4) ^ p = B * β / (4 ^ p * 4) := by
      rw [Real.div_rpow hB0.le (by norm_num), hβ_def]
      field_simp
    rw [hm] at hMVT
    have hdiff : |α⁻¹ - β⁻¹| ≤ p * (4 ^ p * 4) * (5 / 2) * |u| * |t - u| / (B * β) := by
      refine hMVT.trans ?_
      rw [div_div_eq_mul_div, div_le_div_iff_of_pos_right (by positivity)]
      calc p * |A - B| * (4 ^ p * 4) ≤ p * (5 / 2 * |u| * |t - u|) * (4 ^ p * 4) := by
            gcongr
        _ = p * (4 ^ p * 4) * (5 / 2) * |u| * |t - u| := by ring
    have hsq : (α⁻¹ - β⁻¹) ^ 2 ≤
        p ^ 2 * (4 ^ p * 4) ^ 2 * (25 / 4) * (u ^ 2 * (t - u) ^ 2) / (B * β) ^ 2 := by
      rw [← sq_abs]
      calc |α⁻¹ - β⁻¹| ^ 2 ≤ (p * (4 ^ p * 4) * (5 / 2) * |u| * |t - u| / (B * β)) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) hdiff 2
        _ = _ := by
            rw [div_pow]
            congr 1
            rw [show (p * (4 ^ p * 4) * (5 / 2) * |u| * |t - u|) ^ 2 =
                p ^ 2 * (4 ^ p * 4) ^ 2 * (25 / 4) * (|u| ^ 2 * |t - u| ^ 2) by ring,
              sq_abs, sq_abs]
    have hαB : α ≤ (9 / 4) ^ p * β := by
      rw [hα_def, hβ_def, ← Real.mul_rpow (by norm_num) hB0.le]
      refine Real.rpow_le_rpow hA0.le ?_ hp
      simp only [hA_def, hB_def]
      linarith
    have hu2 : u ^ 2 ≤ B := by simp only [hB_def]; linarith
    have htu2 : (t - u) ^ 2 ≤ D * δ := by
      calc (t - u) ^ 2 ≤ D * 1 := by simp only [hD_def]; linarith
        _ ≤ D * δ := mul_le_mul_of_nonneg_left hδ1 hD0.le
    calc (α⁻¹ - β⁻¹) ^ 2 * α
        ≤ p ^ 2 * (4 ^ p * 4) ^ 2 * (25 / 4) * (u ^ 2 * (t - u) ^ 2) / (B * β) ^ 2 *
            ((9 / 4) ^ p * β) :=
          mul_le_mul hsq hαB hα0.le (by positivity)
      _ ≤ p ^ 2 * (4 ^ p * 4) ^ 2 * (25 / 4) * (B * (D * δ)) / (B * β) ^ 2 *
            ((9 / 4) ^ p * β) := by
          have hprod : u ^ 2 * (t - u) ^ 2 ≤ B * (D * δ) :=
            mul_le_mul hu2 htu2 (sq_nonneg _) hB0.le
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          exact mul_le_mul_of_nonneg_left hprod (by positivity)
      _ = C₂ * (D * δ / (B * β)) := by
          simp only [C₂]
          field_simp
      _ ≤ (C₁ + C₂) * (D * δ / (B * β)) :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC₁) hR0.le

end RiemannMasullo
