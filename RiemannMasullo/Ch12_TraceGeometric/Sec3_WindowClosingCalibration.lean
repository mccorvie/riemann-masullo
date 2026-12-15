module

public import Mathlib.LinearAlgebra.SesquilinearForm.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Algebra.Order.Field.GeomSum
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt

/-!
# §12.3: the window-closing acceptance test calibrated on Weil's proof for curves

`Sec3_WindowClosing.lean` states an acceptance test for mechanisms that would carry positivity of
Weil's window forms `Q_X` from one window to the next. This file checks the test against the one
mechanism known to give positivity of every window form: Weil's proof of the Riemann hypothesis
for a curve `C` of genus `g` over `𝔽_q`, in the form of Milne, arXiv:1509.00797, §1. Nothing
here comes from the manuscript, and nothing imports this file.

## The curve datum

For a function field of genus `g` over `𝔽_q` the explicit formula (Deninger, arXiv:math/0204194,
formula (2)) depends on a test only through its values on `(log q)ℤ`. Let `L = log q`, let
`α₁, …, α_{2g}` be the inverse roots of the numerator of the zeta function, and `uᵢ = αᵢ / √q`.
For a test `φ` of the centred log-norm, Weil's distribution is `𝒲(φ) = L ∑ₙ tₙ φ(n)` with
`tₙ = ∑ᵢ uᵢⁿ`. The window form at `X` is the Toeplitz form
`Q_X(h) = L ∑_{j,k} t_{j-k} h(j) conj (h(k))` over the lattice points with `|j| L ≤ ½ log X`.
Its norm-one coefficient `t₀ = 2g` is `2` from the poles minus `2 − 2g` from the prime side, and
`2 − 2g` is the self-intersection of the diagonal of `C × C`.

## The abstract shape

A real vector space `V` (divisor classes on `C × C`) carries a symmetric bilinear form `I` (the
intersection form) and two linear forms `d₁, d₂` (the degrees over the two factors). The
Castelnuovo–Severi inequality `I(D, D) ≤ 2 d₁(D) d₂(D)` holds (Milne, Thm 1.5, from the Hodge
index theorem). Then Severi's form `σ(D, E) = d₁(D) d₂(E) + d₂(D) d₁(E) − I(D, E)` is positive
semidefinite, and its diagonal is Castelnuovo's defect. The diagonal `Δ` and the graphs `Γₙ` of
the powers of Frobenius have `σ(Δ, Δ) = 2g` and `σ(Γₙ, Γₙ) = 2g qⁿ` (Milne, Example 1.7), and
the fixed-point count gives `σ(Δ, Γₙ) = 1 + qⁿ − Nₙ = ∑ᵢ αᵢⁿ` (Milne, pp. 2 and 10).

## Results

* `abs_apply_le_sqrt_of_nonneg` and `castelnuovo_cauchySchwarz` are Milne's Cor. 1.6.
* `weil_pointCount_bound`: `|Nₙ − qⁿ − 1| ≤ 2g q^{n/2}`.
* `norm_le_of_powerSum_le`: the bounds for all `n` give `|αᵢ| ≤ √q`, by a Cesàro mean in place
  of the generating function of Milne, p. 2, footnote 1.
* `weil_riemannHypothesis`: with the functional equation, `|αᵢ| = √q`.
* `toeplitz_window_eq_sum_sq` and `weil_window_eq_sum_sq`: every window form of the curve datum
  is a sum of `2g` squares, so it is nonnegative at every window at once.
* `gram_window_nonneg`: the direct route. A window form whose coefficients are Gram values of a
  positive semidefinite form is nonnegative.
* `exists_null_of_finrank_lt`, `not_coercive_of_finrank_lt` and
  `exists_shift_neg_of_finrank_lt`: at a window with more lattice points than zeros, a window form
  of finite rank has a null vector. So the curve's window forms have bottom `0` at every window
  with `X ≥ q^{2g}`. They are not positive in the sense of `WinPos` there, and every conductor
  shift `c < 0` makes them negative.

## What the calibration shows

The corrected test accepts Weil's proof. Its identities pin the datum, including the norm-one
coefficient, and positivity comes from a separate source, the Hodge index theorem, for every
window at once (requirement 4). The point-count bounds alone are blind to the conductor: they
constrain `tₙ` for `n ≠ 0` only. Positivity of `Q_X` needs in addition `t₀ = 2g`, the number of
zeros. Two misfires follow from the last group of results. Weil's criterion holds with `≥ 0`, and
for curves the bottom is `0` at all long windows, so "positivity" in the test must mean `λ₁ ≥ 0`.
At a window with margin `0` the conductor must be fixed exactly against negative shifts.
-/

@[expose] public noncomputable section

open Finset

namespace RiemannMasullo.WindowClosing

/-! ## 1. Severi's form and the Castelnuovo–Severi inequality -/

section Severi

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Cauchy–Schwarz for a symmetric positive semidefinite bilinear form `σ`:
`|σ(x, y)| ≤ √(σ(x, x) σ(y, y))`. This is Milne's Cor. 1.6 with `σ` Severi's form.
Reconstruction: A calibration of the acceptance test of `Sec3_WindowClosing.lean` on Weil's proof
for curves (Milne, arXiv:1509.00797, §1, Cor. 1.6). -/
theorem abs_apply_le_sqrt_of_nonneg (σ : LinearMap.BilinForm ℝ V)
    (hsymm : ∀ x y, σ x y = σ y x) (hpos : ∀ x, 0 ≤ σ x x) (x y : V) :
    |σ x y| ≤ √(σ x x * σ y y) := by
  have hs : σ.IsSymm := LinearMap.isSymm_def.mpr fun x y ↦ by simpa using hsymm x y
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (σ.apply_sq_le_of_symm hpos hs x y)

/-- Severi's bilinear form `σ(D, E) = d₁(D) d₂(E) + d₂(D) d₁(E) − I(D, E)`, built from an
intersection form `I` and the degrees `d₁ = (· ⬝ C₁ × pt)` and `d₂ = (· ⬝ pt × C₂)`. Its diagonal
`2 d₁(D) d₂(D) − I(D, D)` is Castelnuovo's equivalence defect `def(D)`.
Reconstruction: A calibration of the acceptance test of `Sec3_WindowClosing.lean` on Weil's proof
for curves (Milne, arXiv:1509.00797, §1, p. 12, and the definition of `def(D)` on p. 9). -/
def severiForm (I : LinearMap.BilinForm ℝ V) (d₁ d₂ : V →ₗ[ℝ] ℝ) : LinearMap.BilinForm ℝ V :=
  (LinearMap.mul ℝ ℝ).compl₁₂ d₁ d₂ + (LinearMap.mul ℝ ℝ).compl₁₂ d₂ d₁ - I

/-- The values of Severi's form. -/
theorem severiForm_apply (I : LinearMap.BilinForm ℝ V) (d₁ d₂ : V →ₗ[ℝ] ℝ) (D E : V) :
    severiForm I d₁ d₂ D E = d₁ D * d₂ E + d₂ D * d₁ E - I D E := by
  simp [severiForm]

/-- Milne's Cor. 1.6. If the Castelnuovo–Severi inequality `I(D, D) ≤ 2 d₁(D) d₂(D)` holds for
every `D`, then `|D ⬝ D' − d₁ d₂' − d₂ d₁'| ≤ √(def(D) def(D'))`.
Reconstruction: A calibration of the acceptance test of `Sec3_WindowClosing.lean` on Weil's proof
for curves (Milne, arXiv:1509.00797, §1, Thm 1.5 and Cor. 1.6). The inequality is a hypothesis
here. Milne derives it from the Hodge index theorem (Thm 1.2). -/
theorem castelnuovo_cauchySchwarz (I : LinearMap.BilinForm ℝ V) (hI : ∀ D E, I D E = I E D)
    (d₁ d₂ : V →ₗ[ℝ] ℝ) (hCS : ∀ D, I D D ≤ 2 * d₁ D * d₂ D) (D D' : V) :
    |I D D' - d₁ D * d₂ D' - d₂ D * d₁ D'| ≤
      √((2 * d₁ D * d₂ D - I D D) * (2 * d₁ D' * d₂ D' - I D' D')) := by
  have h := abs_apply_le_sqrt_of_nonneg (severiForm I d₁ d₂)
    (fun x y ↦ by simp only [severiForm_apply, hI x y]; ring)
    (fun x ↦ by rw [severiForm_apply]; linarith [hCS x]) D D'
  simp only [severiForm_apply] at h
  calc |I D D' - d₁ D * d₂ D' - d₂ D * d₁ D'| = |d₁ D * d₂ D' + d₂ D * d₁ D' - I D D'| := by
        rw [← abs_neg]; congr 1; ring
    _ ≤ _ := h
    _ = _ := by congr 1; ring

/-- Weil's bound for one `n`. Take the diagonal `Δ` (`d₁ = d₂ = 1`, `Δ ⬝ Δ = 2 − 2g`) and the
graph `Γ` of the `n`-th power of Frobenius (`d₁ = qⁿ`, `d₂ = 1`, `Γ ⬝ Γ = qⁿ (2 − 2g)`), with
`qⁿ = r²` and `r ≥ 0`. Then the number `N = Δ ⬝ Γ` of fixed points satisfies
`|N − qⁿ − 1| ≤ 2g r`. The genus is not assumed nonnegative: `0 ≤ g` follows from
Castelnuovo–Severi at `Δ`.
Reconstruction: A calibration of the acceptance test of `Sec3_WindowClosing.lean` on Weil's proof
for curves (Milne, arXiv:1509.00797, §1, Example 1.7 and the proof of the Riemann hypothesis for
curves, p. 10). -/
theorem weil_pointCount_bound (I : LinearMap.BilinForm ℝ V) (hI : ∀ D E, I D E = I E D)
    (d₁ d₂ : V →ₗ[ℝ] ℝ) (hCS : ∀ D, I D D ≤ 2 * d₁ D * d₂ D) {Δ Γ : V} {g r N : ℝ}
    (hr : 0 ≤ r) (hΔ₁ : d₁ Δ = 1) (hΔ₂ : d₂ Δ = 1) (hΔΔ : I Δ Δ = 2 - 2 * g)
    (hΓ₁ : d₁ Γ = r ^ 2) (hΓ₂ : d₂ Γ = 1) (hΓΓ : I Γ Γ = r ^ 2 * (2 - 2 * g))
    (hfix : I Δ Γ = N) : |N - r ^ 2 - 1| ≤ 2 * g * r := by
  have hg : 0 ≤ g := by have := hCS Δ; rw [hΔ₁, hΔ₂, hΔΔ] at this; linarith
  have h := castelnuovo_cauchySchwarz I hI d₁ d₂ hCS Δ Γ
  rw [hΔ₁, hΔ₂, hΔΔ, hΓ₁, hΓ₂, hΓΓ, hfix] at h
  have e : (2 * 1 * 1 - (2 - 2 * g)) * (2 * r ^ 2 * 1 - r ^ 2 * (2 - 2 * g)) =
      (2 * g * r) ^ 2 := by ring
  rw [e, Real.sqrt_sq (by positivity)] at h
  convert h using 2
  ring

end Severi

/-! ## 2. From the point-count bounds to the Riemann hypothesis -/

/-- Power sums that grow at most like `C Rⁿ` force every term to have modulus at most `R`. This
is the step from Weil's bounds for every `n` to `|αᵢ| ≤ √q`. The proof takes the term `β` of
largest modulus and averages `∑ᵢ (αᵢ / β)ⁿ` over `1 ≤ n ≤ N`. The terms equal to `β` contribute
`N` each and the others stay bounded, while the hypothesis bounds the average by a geometric
series in `R / |β| < 1`.
Reconstruction: A calibration of the acceptance test of `Sec3_WindowClosing.lean` on Weil's proof
for curves. Milne, arXiv:1509.00797, p. 2, footnote 1, argues with the radius of convergence of a
generating function instead. -/
theorem norm_le_of_powerSum_le {ι : Type*} [Fintype ι] (α : ι → ℂ) {R C : ℝ} (hR : 0 ≤ R)
    (h : ∀ n : ℕ, 1 ≤ n → ‖∑ i, α i ^ n‖ ≤ C * R ^ n) (i : ι) : ‖α i‖ ≤ R := by
  by_contra hlt
  push Not at hlt
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_max_image Finset.univ (fun j ↦ ‖α j‖) ⟨i, mem_univ _⟩
  set β := α i₀ with hβ
  have hβR : R < ‖β‖ := lt_of_lt_of_le hlt (hi₀ i (mem_univ _))
  have hβpos : 0 < ‖β‖ := lt_of_le_of_lt hR hβR
  have hβ0 : β ≠ 0 := norm_pos_iff.mp hβpos
  set w : ι → ℂ := fun j ↦ α j / β with hw_def
  have hw : ∀ j, ‖w j‖ ≤ 1 := fun j ↦ by
    simp only [w, norm_div]; exact div_le_one_of_le₀ (hi₀ j (mem_univ _)) hβpos.le
  have hw0 : w i₀ = 1 := div_self hβ0
  -- the geometric sums of the ratios are bounded below in real part
  set b : ι → ℝ := fun j ↦ if w j = 1 then 0 else 2 / ‖w j - 1‖ with hb_def
  have hgeom : ∀ j (N : ℕ), 0 ≤ (∑ n ∈ range N, w j ^ (n + 1)).re + b j := by
    intro j N
    by_cases h1 : w j = 1
    · simp [b, h1]
    · have hne : w j - 1 ≠ 0 := sub_ne_zero.mpr h1
      have hsum : ∑ n ∈ range N, w j ^ (n + 1) = w j * ((w j ^ N - 1) / (w j - 1)) := by
        rw [← geom_sum_eq h1, mul_sum]
        exact sum_congr rfl fun n _ ↦ by ring
      have hnorm : ‖∑ n ∈ range N, w j ^ (n + 1)‖ ≤ 2 / ‖w j - 1‖ := by
        rw [hsum, norm_mul, norm_div (w j ^ N - 1) (w j - 1)]
        have h2 : ‖w j ^ N - 1‖ ≤ 2 := by
          calc ‖w j ^ N - 1‖ ≤ ‖w j ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
            _ ≤ 1 + 1 := by
              rw [norm_pow, norm_one]
              exact add_le_add (pow_le_one₀ (norm_nonneg _) (hw j)) le_rfl
            _ = 2 := by norm_num
        have hpos : 0 < ‖w j - 1‖ := norm_pos_iff.mpr hne
        calc ‖w j‖ * (‖w j ^ N - 1‖ / ‖w j - 1‖) ≤ 1 * (2 / ‖w j - 1‖) := by
              apply mul_le_mul (hw j) (div_le_div_of_nonneg_right h2 hpos.le)
                (by positivity) zero_le_one
          _ = 2 / ‖w j - 1‖ := one_mul _
      have hre := Complex.abs_re_le_norm (∑ n ∈ range N, w j ^ (n + 1))
      simp only [b, h1, ite_false]
      linarith [neg_abs_le (∑ n ∈ range N, w j ^ (n + 1)).re]
  -- so the Cesàro sums grow linearly
  have hlow : ∀ N : ℕ, (N : ℝ) ≤ (∑ j, ∑ n ∈ range N, w j ^ (n + 1)).re + ∑ j, b j := by
    intro N
    rw [Complex.re_sum, ← sum_add_distrib]
    have h0 := single_le_sum (f := fun j ↦ (∑ n ∈ range N, w j ^ (n + 1)).re + b j)
      (fun j _ ↦ hgeom j N) (mem_univ i₀)
    simp only [hw0, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one, b, ite_true,
      add_zero] at h0
    simpa using h0
  -- and the hypothesis bounds them by a geometric series
  set ρ : ℝ := R / ‖β‖ with hρ
  have hρ0 : 0 ≤ ρ := div_nonneg hR hβpos.le
  have hρ1 : ρ < 1 := (div_lt_one hβpos).mpr hβR
  set C' : ℝ := max C 0
  have hup : ∀ N : ℕ, ‖∑ j, ∑ n ∈ range N, w j ^ (n + 1)‖ ≤ C' / (1 - ρ) := by
    intro N
    have hswap : ∑ j, ∑ n ∈ range N, w j ^ (n + 1) =
        ∑ n ∈ range N, (∑ j, α j ^ (n + 1)) / β ^ (n + 1) := by
      rw [sum_comm]
      exact sum_congr rfl fun n _ ↦ by rw [sum_div]; exact sum_congr rfl fun j _ ↦ div_pow _ _ _
    rw [hswap]
    calc ‖∑ n ∈ range N, (∑ j, α j ^ (n + 1)) / β ^ (n + 1)‖
        ≤ ∑ n ∈ range N, ‖(∑ j, α j ^ (n + 1)) / β ^ (n + 1)‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ range N, C' * ρ ^ n := by
          apply sum_le_sum
          intro n _
          rw [norm_div, norm_pow, div_le_iff₀ (by positivity)]
          have h1 := h (n + 1) (by omega)
          have h2 : C * R ^ (n + 1) ≤ C' * R ^ (n + 1) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
          have h3 : C' * R ^ (n + 1) ≤ C' * ρ ^ n * ‖β‖ ^ (n + 1) := by
            have e : R ^ (n + 1) = ρ ^ (n + 1) * ‖β‖ ^ (n + 1) := by
              rw [hρ, div_pow, div_mul_cancel₀ _ (by positivity)]
            rw [e, ← mul_assoc]
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            apply mul_le_mul_of_nonneg_left _ (le_max_right _ _)
            rw [pow_succ]
            exact mul_le_of_le_one_right (by positivity) hρ1.le
          linarith
      _ = C' * ∑ n ∈ range N, ρ ^ n := by rw [mul_sum]
      _ ≤ C' * (1 - ρ)⁻¹ := by
          apply mul_le_mul_of_nonneg_left _ (le_max_right _ _)
          have := geom_sum_Ico_le_of_lt_one (m := 0) (n := N) hρ0 hρ1
          rwa [← range_eq_Ico, pow_zero, one_div] at this
      _ = C' / (1 - ρ) := (div_eq_mul_inv _ _).symm
  obtain ⟨N, hN⟩ := exists_nat_gt (C' / (1 - ρ) + ∑ j, b j)
  have h1 := hlow N
  have h2 := (Complex.re_le_norm _).trans (hup N)
  linarith

/-- **The Riemann hypothesis for the abstract shape.** Assume the Castelnuovo–Severi inequality,
the diagonal `Δ` and the Frobenius graphs `Γₙ` with their degrees and self-intersections, the
fixed-point counts `Nₙ = Δ ⬝ Γₙ`, the trace formula `Nₙ = 1 + qⁿ − ∑ᵢ αᵢⁿ` for a finite family
`α`, and the functional equation in the form that `q / αᵢ` is again some `αⱼ`. Then
`|αᵢ| = √q` for every `i`.
Reconstruction: A calibration of the acceptance test of `Sec3_WindowClosing.lean` on Weil's proof
for curves (Milne, arXiv:1509.00797, §1, p. 10; the trace formula and the functional equation are
on p. 2). -/
theorem weil_riemannHypothesis {V : Type*} [AddCommGroup V] [Module ℝ V]
    (I : LinearMap.BilinForm ℝ V) (hI : ∀ D E, I D E = I E D) (d₁ d₂ : V →ₗ[ℝ] ℝ)
    (hCS : ∀ D, I D D ≤ 2 * d₁ D * d₂ D) {Δ : V} {Γ : ℕ → V} {g q : ℝ} (hq : 0 < q)
    (hΔ₁ : d₁ Δ = 1) (hΔ₂ : d₂ Δ = 1) (hΔΔ : I Δ Δ = 2 - 2 * g)
    (hΓ₁ : ∀ n, d₁ (Γ n) = q ^ n) (hΓ₂ : ∀ n, d₂ (Γ n) = 1)
    (hΓΓ : ∀ n, I (Γ n) (Γ n) = q ^ n * (2 - 2 * g)) {N : ℕ → ℝ}
    (hfix : ∀ n, I Δ (Γ n) = N n) {ι : Type*} [Fintype ι] (α : ι → ℂ)
    (htrace : ∀ n, 1 ≤ n → (N n : ℂ) = 1 + (q : ℂ) ^ n - ∑ i, α i ^ n)
    (hfe : ∀ i, ∃ j, α i * α j = q) (i : ι) : ‖α i‖ = √q := by
  have hsq : ∀ n : ℕ, q ^ n = (√q ^ n) ^ 2 := fun n ↦ by
    rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt hq.le]
  have hbound : ∀ n : ℕ, 1 ≤ n → ‖∑ i, α i ^ n‖ ≤ 2 * g * √q ^ n := by
    intro n hn
    have hW := weil_pointCount_bound I hI d₁ d₂ hCS (Γ := Γ n) (N := N n)
      (pow_nonneg (Real.sqrt_nonneg q) n) hΔ₁ hΔ₂ hΔΔ (by rw [hΓ₁, hsq]) (hΓ₂ n)
      (by rw [hΓΓ, ← hsq]) (hfix n)
    have e : ∑ i, α i ^ n = ((1 + q ^ n - N n : ℝ) : ℂ) := by
      push_cast
      linear_combination htrace n hn
    rw [e, Complex.norm_real, Real.norm_eq_abs,
      show 1 + q ^ n - N n = -(N n - (√q ^ n) ^ 2 - 1) by rw [← hsq]; ring, abs_neg]
    exact hW
  have hle : ∀ j, ‖α j‖ ≤ √q := norm_le_of_powerSum_le α (Real.sqrt_nonneg q) hbound
  obtain ⟨j, hj⟩ := hfe i
  have hprod : ‖α i‖ * ‖α j‖ = q := by
    rw [← norm_mul, hj, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq]
  have hs : √q * √q = q := Real.mul_self_sqrt hq.le
  refine le_antisymm (hle i) (not_lt.mp fun hlt ↦ ?_)
  have h1 := mul_le_mul_of_nonneg_left (hle j) (norm_nonneg (α i))
  have h2 := mul_lt_mul_of_pos_right hlt (Real.sqrt_pos.mpr hq)
  linarith

/-! ## 3. Positivity of every window form -/

/-- For `uᵢ` on the unit circle, the Toeplitz form `∑_{j,k ∈ S} t_{j-k} c_j conj (c_k)` with
`tₘ = ∑ᵢ uᵢᵐ` equals `∑ᵢ |∑_{j ∈ S} c_j uᵢʲ|²`. With `uᵢ = αᵢ / √q` it is the window form of the
curve datum over the window `S`, up to the factor `log q`, so it is nonnegative.
Reconstruction: A calibration of the acceptance test of `Sec3_WindowClosing.lean` on Weil's proof
for curves. The identification of the window form uses Deninger, arXiv:math/0204194, (2), with
Poisson summation over `(log q)ℤ`. -/
theorem toeplitz_window_eq_sum_sq {ι : Type*} [Fintype ι] (u : ι → ℂ) (hu : ∀ i, ‖u i‖ = 1)
    (S : Finset ℤ) (c : ℤ → ℂ) :
    ∑ j ∈ S, ∑ k ∈ S, (∑ i, u i ^ (j - k)) * (c j * starRingEnd ℂ (c k)) =
      ((∑ i, ‖∑ j ∈ S, c j * u i ^ j‖ ^ 2 : ℝ) : ℂ) := by
  have key : ∀ i (j k : ℤ), u i ^ (j - k) = u i ^ j * starRingEnd ℂ (u i ^ k) := by
    intro i j k
    have hu0 : u i ≠ 0 := by
      intro h0
      have := hu i
      rw [h0, norm_zero] at this
      exact zero_ne_one this
    have hk : ‖u i ^ k‖ = 1 := by rw [norm_zpow, hu i, one_zpow]
    rw [zpow_sub₀ hu0, div_eq_mul_inv, Complex.inv_def, Complex.normSq_eq_norm_sq, hk]
    simp
  push_cast
  simp_rw [← Complex.mul_conj', map_sum, map_mul, sum_mul_sum, sum_mul, key]
  symm
  rw [sum_comm]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [sum_comm]
  exact sum_congr rfl fun k _ ↦ sum_congr rfl fun i _ ↦ by ring

/-- **Every window form of the curve datum is nonnegative.** Under the hypotheses of
`weil_riemannHypothesis`, the Toeplitz form with coefficients `tₘ = ∑ᵢ (αᵢ / √q)ᵐ` over any
finite window `S` is a sum of squares. The Castelnuovo–Severi inequality thus gives positivity at
every window at once, with no step from one window to the next.
Reconstruction: A calibration of the acceptance test of `Sec3_WindowClosing.lean` on Weil's proof
for curves (Milne, arXiv:1509.00797, §1; Deninger, arXiv:math/0204194, (2)). -/
theorem weil_window_eq_sum_sq {V : Type*} [AddCommGroup V] [Module ℝ V]
    (I : LinearMap.BilinForm ℝ V) (hI : ∀ D E, I D E = I E D) (d₁ d₂ : V →ₗ[ℝ] ℝ)
    (hCS : ∀ D, I D D ≤ 2 * d₁ D * d₂ D) {Δ : V} {Γ : ℕ → V} {g q : ℝ} (hq : 0 < q)
    (hΔ₁ : d₁ Δ = 1) (hΔ₂ : d₂ Δ = 1) (hΔΔ : I Δ Δ = 2 - 2 * g)
    (hΓ₁ : ∀ n, d₁ (Γ n) = q ^ n) (hΓ₂ : ∀ n, d₂ (Γ n) = 1)
    (hΓΓ : ∀ n, I (Γ n) (Γ n) = q ^ n * (2 - 2 * g)) {N : ℕ → ℝ}
    (hfix : ∀ n, I Δ (Γ n) = N n) {ι : Type*} [Fintype ι] (α : ι → ℂ)
    (htrace : ∀ n, 1 ≤ n → (N n : ℂ) = 1 + (q : ℂ) ^ n - ∑ i, α i ^ n)
    (hfe : ∀ i, ∃ j, α i * α j = q) (S : Finset ℤ) (c : ℤ → ℂ) :
    ∑ j ∈ S, ∑ k ∈ S, (∑ i, (α i / (√q : ℂ)) ^ (j - k)) * (c j * starRingEnd ℂ (c k)) =
      ((∑ i, ‖∑ j ∈ S, c j * (α i / (√q : ℂ)) ^ j‖ ^ 2 : ℝ) : ℂ) := by
  refine toeplitz_window_eq_sum_sq _ (fun i ↦ ?_) S c
  have hs : 0 < √q := Real.sqrt_pos.mpr hq
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs,
    weil_riemannHypothesis I hI d₁ d₂ hCS hq hΔ₁ hΔ₂ hΔΔ hΓ₁ hΓ₂ hΓΓ hfix α htrace hfe i,
    div_self hs.ne']

/-- **The direct route.** If the window coefficients are Gram values `σ(v_j, v_k) = t(j − k)` of
a positive semidefinite form, every window form `∑_{j,k ∈ S} t(j − k) c_j c_k` is nonnegative.
For a curve, `v_j = q^{-j/2} Γ_j` and `σ` is Severi's form. The Gram identity comes from
`Γ_j ⬝ Γ_k = q^k N_{j-k}` for `j > k`, the projection formula for `π^k × id`, which Milne does
not state. Only differences of indices matter, so windows can be moved to indices `≥ 0`, where
the `v_j` are graphs of powers of Frobenius.
Reconstruction: A calibration of the acceptance test of `Sec3_WindowClosing.lean` on Weil's proof
for curves (Milne, arXiv:1509.00797, §1, the forms `σ` on pp. 12–13). -/
theorem gram_window_nonneg {V : Type*} [AddCommGroup V] [Module ℝ V]
    (σ : LinearMap.BilinForm ℝ V) (hpos : ∀ x, 0 ≤ σ x x) (v : ℕ → V) (t : ℤ → ℝ)
    (ht : ∀ j k : ℕ, σ (v j) (v k) = t ((j : ℤ) - k)) (S : Finset ℕ) (c : ℕ → ℝ) :
    0 ≤ ∑ j ∈ S, ∑ k ∈ S, t ((j : ℤ) - k) * (c j * c k) := by
  have h := hpos (∑ j ∈ S, c j • v j)
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    ht] at h
  refine le_of_le_of_eq h ?_
  rw [sum_comm]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [mul_sum]
  exact sum_congr rfl fun j _ ↦ by ring

/-! ## 4. Finite rank: the bottom is `0` at long windows -/

section FiniteRank

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A form `Q` that vanishes wherever `m` linear forms `ℓᵢ` vanish has a nonzero null vector in
every window `K` that contains a subspace of dimension greater than `m`. For the curve datum
`m = 2g`, the real conditions `ĥ(uᵢ) = 0` counted over the conjugation-closed family of zeros.
Reconstruction: A calibration of the acceptance test of `Sec3_WindowClosing.lean` on Weil's proof
for curves. -/
theorem exists_null_of_finrank_lt {K K' : Submodule ℝ E} (hK' : K' ≤ K) [FiniteDimensional ℝ K']
    {m : ℕ} (ℓ : Fin m → E →ₗ[ℝ] ℝ) (hdim : m < Module.finrank ℝ K') (Q : E → ℝ)
    (hQ : ∀ v ∈ K, (∀ i, ℓ i v = 0) → Q v = 0) : ∃ v ∈ K, v ≠ 0 ∧ Q v = 0 := by
  let L : K' →ₗ[ℝ] (Fin m → ℝ) := LinearMap.pi fun i ↦ (ℓ i).comp K'.subtype
  have hker : LinearMap.ker L ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simpa using hdim)
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).mp hker
  have hvK : (v : E) ∈ K := hK' v.2
  have hℓ : ∀ i, ℓ i v = 0 := fun i ↦ by
    simpa [L] using congrFun (LinearMap.mem_ker.mp hv) i
  exact ⟨v, hvK, fun h0 ↦ hv0 (Subtype.ext h0), hQ v hvK hℓ⟩

/-- Under the hypotheses of `exists_null_of_finrank_lt`, `Q` is not coercive on `K` with any
positive constant. For the curve datum this holds at every window with `X ≥ q^{2g}`, although the
Riemann hypothesis holds, so positivity in the sense of `WinPos` fails there.
Reconstruction: A calibration of the acceptance test of `Sec3_WindowClosing.lean` on Weil's proof
for curves. -/
theorem not_coercive_of_finrank_lt {K K' : Submodule ℝ E} (hK' : K' ≤ K)
    [FiniteDimensional ℝ K'] {m : ℕ} (ℓ : Fin m → E →ₗ[ℝ] ℝ)
    (hdim : m < Module.finrank ℝ K') (Q : E → ℝ) (hQ : ∀ v ∈ K, (∀ i, ℓ i v = 0) → Q v = 0) :
    ¬ ∃ δ > 0, ∀ v ∈ K, δ * ‖v‖ ^ 2 ≤ Q v := by
  rintro ⟨δ, hδ, hc⟩
  obtain ⟨v, hvK, hv0, hQv⟩ := exists_null_of_finrank_lt hK' ℓ hdim Q hQ
  have h1 := hc v hvK
  rw [hQv] at h1
  have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  nlinarith [mul_pos hδ (pow_pos hpos 2)]

/-- Under the hypotheses of `exists_null_of_finrank_lt`, every negative conductor shift
`Q + c ‖·‖²`, `c < 0`, takes a negative value on `K`. For the curve datum the margin at windows
with `X ≥ q^{2g}` is `0`, so a mechanism that leaves any negative shift of the norm-one
coefficient free cannot give positivity there.
Reconstruction: A calibration of the acceptance test of `Sec3_WindowClosing.lean` on Weil's proof
for curves. -/
theorem exists_shift_neg_of_finrank_lt {K K' : Submodule ℝ E} (hK' : K' ≤ K)
    [FiniteDimensional ℝ K'] {m : ℕ} (ℓ : Fin m → E →ₗ[ℝ] ℝ)
    (hdim : m < Module.finrank ℝ K') (Q : E → ℝ) (hQ : ∀ v ∈ K, (∀ i, ℓ i v = 0) → Q v = 0)
    {c : ℝ} (hc : c < 0) : ∃ v ∈ K, Q v + c * ‖v‖ ^ 2 < 0 := by
  obtain ⟨v, hvK, hv0, hQv⟩ := exists_null_of_finrank_lt hK' ℓ hdim Q hQ
  have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  exact ⟨v, hvK, by rw [hQv, zero_add]; exact mul_neg_of_neg_of_pos hc (pow_pos hpos 2)⟩

end FiniteRank

end RiemannMasullo.WindowClosing
