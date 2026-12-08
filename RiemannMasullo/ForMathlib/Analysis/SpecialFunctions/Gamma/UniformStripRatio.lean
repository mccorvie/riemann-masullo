module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import RiemannMasullo.ForMathlib.Analysis.SpecialFunctions.Gamma.VerticalStripRatio
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Gamma ratios at a common height, uniformly in the real part

For real parts `x, x' ≥ 1/8` with `|x - x'| ≤ 1/2` and every height `y`,
`|Γ(x + iy) / Γ(x' + iy)| ≤ C (x'² + y²)^{(x - x')/2}`
with one constant `C` (`exists_norm_Gamma_mk_div_Gamma_mk_le`). This is the uniformity in the real
part that Stirling's formula gives. The lemma `norm_Gamma_div_le_rpow_on_strip` covers only
bounded real parts. As a consequence, for `1/4 ≤ Re z ≤ 3/4` and every real shift `r ≥ 0`,
`|Γ(z + r) / Γ(1 - z + r)| ≤ C (1 + r + |Im z|)^{2 Re z - 1}`
(`exists_norm_Gamma_add_div_Gamma_one_sub_add_le`).

The proof uses no complex Stirling expansion. The recurrence `Γ(w + 1) = w Γ(w)` moves both real
parts down by the same integer `n` into `[1/8, 13/8]`, where the bounded-strip estimate and
compactness apply. The `n` factors `|x₀ + j + iy| / |x₀' + j + iy|` are compared with the
telescoping product of `(|x₀' + j + 1 + iy| / |x₀' + j + iy|)^{x - x'}`: with
`φ(b) = log (b² + y²) / 2`, the error in replacing `φ(a + δ) - φ(a)` by `δ (φ(a + 1) - φ(a))` is at
most `(j + 1/8)⁻²` by the mean value theorem, since `|φ'(b) - φ'(b')| ≤ |b - b'| / (b b')`, and
these errors are summable uniformly in `y`.
-/

public section

open Filter Finset Set
open scoped Topology

namespace RiemannMasullo

section UniformStripRatio

/-- A power of a quantity comparable to `T` within a factor `c ≥ 1` is at most `c^{1/4}` times the
same power of `T`, for exponents of size at most `1/4`. -/
private theorem rpow_le_mul_rpow_of_comparable {t T c e : ℝ} (ht : 0 < t) (hT : 0 < T)
    (hc : 1 ≤ c) (h₁ : t ≤ c * T) (h₂ : T ≤ c * t) (he : |e| ≤ 1 / 4) :
    t ^ e ≤ c ^ (1 / 4 : ℝ) * T ^ e := by
  have hq : t ^ e = (t / T) ^ e * T ^ e := by
    rw [Real.div_rpow ht.le hT.le, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hT e).ne']
  rw [hq]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hT.le e)
  have he' := abs_le.mp he
  rcases le_total 0 e with h0 | h0
  · calc (t / T) ^ e ≤ c ^ e :=
          Real.rpow_le_rpow (div_nonneg ht.le hT.le) ((div_le_iff₀ hT).mpr h₁) h0
      _ ≤ c ^ (1 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hc he'.2
  · have hinv : (t / T) ^ e = (T / t) ^ (-e) := by
      rw [← inv_div T t, Real.inv_rpow (div_nonneg hT.le ht.le),
        ← Real.rpow_neg (div_nonneg hT.le ht.le)]
    rw [hinv]
    calc (T / t) ^ (-e) ≤ c ^ (-e) :=
          Real.rpow_le_rpow (div_nonneg hT.le ht.le) ((div_le_iff₀ ht).mpr h₂) (by linarith)
      _ ≤ c ^ (1 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hc (by linarith)

/-- The gamma recurrence over `n` steps. -/
private theorem Gamma_add_nat_eq_mul_prod (w : ℂ) (hw : 0 < w.re) (n : ℕ) :
    Complex.Gamma (w + n) = Complex.Gamma w * ∏ j ∈ range n, (w + j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hne : w + n ≠ 0 := by
      intro h
      have := congrArg Complex.re h
      simp only [Complex.add_re, Complex.natCast_re, Complex.zero_re] at this
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    rw [Nat.cast_succ, ← add_assoc, Complex.Gamma_add_one _ hne, ih, Finset.prod_range_succ]
    ring

/-- The modulus of `b + iy` is `exp (log (b² + y²) / 2)`. -/
private theorem norm_mk_eq_exp {b y : ℝ} (h : 0 < b ^ 2 + y ^ 2) :
    ‖(⟨b, y⟩ : ℂ)‖ = Real.exp (Real.log (b ^ 2 + y ^ 2) / 2) := by
  rw [Complex.norm_def, Complex.normSq_mk, Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by nlinarith)]
  congr 1
  ring_nf

/-- The derivative of `b ↦ log (b² + y²) / 2` is `b / (b² + y²)`. -/
private theorem hasDerivAt_half_log_sq_add {b y : ℝ} (h : 0 < b ^ 2 + y ^ 2) :
    HasDerivAt (fun b ↦ Real.log (b ^ 2 + y ^ 2) / 2) (b / (b ^ 2 + y ^ 2)) b := by
  have hD : HasDerivAt (fun b : ℝ ↦ b ^ 2 + y ^ 2) (2 * b) b := by
    simpa using ((hasDerivAt_id b).pow 2).add_const (y ^ 2)
  convert (hD.log h.ne').div_const 2 using 1
  field_simp

/-- `|b / (b² + y²) - b' / (b'² + y²)| ≤ |b - b'| / (b b')` for `b, b' > 0`. -/
private theorem abs_div_sq_add_sub_le {b b' y : ℝ} (hb : 0 < b) (hb' : 0 < b') :
    |b / (b ^ 2 + y ^ 2) - b' / (b' ^ 2 + y ^ 2)| ≤ |b - b'| / (b * b') := by
  have h1 : 0 < b ^ 2 + y ^ 2 := by positivity
  have h2 : 0 < b' ^ 2 + y ^ 2 := by positivity
  have he : b / (b ^ 2 + y ^ 2) - b' / (b' ^ 2 + y ^ 2) =
      (b - b') * (y ^ 2 - b * b') / ((b ^ 2 + y ^ 2) * (b' ^ 2 + y ^ 2)) := by
    field_simp
    ring
  rw [he, abs_div, abs_mul, abs_of_pos (mul_pos h1 h2), mul_div_assoc]
  rw [div_eq_mul_inv (|b - b'|)]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [div_le_iff₀ (mul_pos h1 h2), inv_mul_eq_div, le_div_iff₀ (mul_pos hb hb')]
  have hbb : 0 < b * b' := mul_pos hb hb'
  rcases abs_cases (y ^ 2 - b * b') with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;>
    nlinarith [sq_nonneg (b - b'), sq_nonneg y, mul_nonneg (sq_nonneg y) hbb.le]

/-- One step of the comparison of `φ(a + δ) - φ(a)` with `δ (φ(a + 1) - φ(a))`, for
`φ(b) = log (b² + y²) / 2`, `a, a + δ ≥ j + 1/8` and `|δ| ≤ 1/2`. -/
private theorem abs_halfLog_step_le {y a δ : ℝ} {j : ℕ} (ha : (j : ℝ) + 1 / 8 ≤ a)
    (haδ : (j : ℝ) + 1 / 8 ≤ a + δ) (hδ : |δ| ≤ 1 / 2) :
    |(Real.log ((a + δ) ^ 2 + y ^ 2) / 2 - Real.log (a ^ 2 + y ^ 2) / 2) -
      δ * (Real.log ((a + 1) ^ 2 + y ^ 2) / 2 - Real.log (a ^ 2 + y ^ 2) / 2)| ≤
      1 / ((j : ℝ) + 1 / 8) ^ 2 := by
  set φ : ℝ → ℝ := fun b ↦ Real.log (b ^ 2 + y ^ 2) / 2 with hφ
  set c : ℝ := (j : ℝ) + 1 / 8 with hc
  have hc0 : 0 < c := by positivity
  set B : ℝ := 1 / c ^ 2 with hB
  set s : Set ℝ := Icc (min δ 0) 1 with hs
  have hpos (u : ℝ) (hu : u ∈ s) : c ≤ a + u := by
    rcases le_total δ 0 with h | h
    · rw [hs, min_eq_left h] at hu
      linarith [hu.1]
    · rw [hs, min_eq_right h] at hu
      linarith [hu.1]
  let g (u : ℝ) : ℝ := φ (a + u) - u * (a / (a ^ 2 + y ^ 2))
  have hg (u : ℝ) (hu : u ∈ s) :
      HasDerivWithinAt g ((a + u) / ((a + u) ^ 2 + y ^ 2) - a / (a ^ 2 + y ^ 2)) s u := by
    have hau : 0 < (a + u) ^ 2 + y ^ 2 := by nlinarith [hpos u hu, sq_nonneg y]
    have h1 : HasDerivAt (fun u ↦ φ (a + u)) ((a + u) / ((a + u) ^ 2 + y ^ 2)) u :=
      (hasDerivAt_half_log_sq_add (y := y) hau).comp_const_add a u
    have h2 : HasDerivAt (fun u : ℝ ↦ u * (a / (a ^ 2 + y ^ 2))) (a / (a ^ 2 + y ^ 2)) u :=
      hasDerivAt_mul_const _
    exact (h1.sub h2).hasDerivWithinAt
  have hbound (u : ℝ) (hu : u ∈ s) :
      ‖(a + u) / ((a + u) ^ 2 + y ^ 2) - a / (a ^ 2 + y ^ 2)‖ ≤ B := by
    have hau := hpos u hu
    have hac : c ≤ a := ha
    have hu1 : |u| ≤ 1 := by
      have := hu.1
      have := hu.2
      rw [abs_le]
      constructor
      · have : -1 / 2 ≤ min δ 0 := le_min (by linarith [(abs_le.mp hδ).1]) (by norm_num)
        linarith
      · linarith
    rw [Real.norm_eq_abs]
    refine (abs_div_sq_add_sub_le (by linarith) (by linarith)).trans ?_
    rw [show a + u - a = u by ring, hB, div_le_div_iff₀ (by nlinarith) (by positivity)]
    exact mul_le_mul hu1 (by nlinarith) (by positivity) (by norm_num)
  have hconv : Convex ℝ s := convex_Icc _ _
  have h0 : (0 : ℝ) ∈ s := ⟨min_le_right _ _, by norm_num⟩
  have hδs : δ ∈ s := ⟨min_le_left _ _, by linarith [(abs_le.mp hδ).2]⟩
  have h1s : (1 : ℝ) ∈ s := ⟨by linarith [min_le_right δ 0], le_rfl⟩
  have e1 := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le hg hbound h0 hδs
  have e2 := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le hg hbound h0 h1s
  simp only [g, Real.norm_eq_abs, sub_zero, add_zero, zero_mul] at e1 e2
  have hB0 : 0 ≤ B := by positivity
  have key : (φ (a + δ) - φ a) - δ * (φ (a + 1) - φ a) =
      (φ (a + δ) - δ * (a / (a ^ 2 + y ^ 2)) - φ a) -
        δ * (φ (a + 1) - 1 * (a / (a ^ 2 + y ^ 2)) - φ a) := by ring
  change |(φ (a + δ) - φ a) - δ * (φ (a + 1) - φ a)| ≤ B
  rw [key]
  calc _ ≤ |φ (a + δ) - δ * (a / (a ^ 2 + y ^ 2)) - φ a| +
        |δ * (φ (a + 1) - 1 * (a / (a ^ 2 + y ^ 2)) - φ a)| := abs_sub _ _
    _ ≤ B * |δ| + |δ| * (B * |(1 : ℝ)|) := by
        rw [abs_mul]
        exact add_le_add e1 (mul_le_mul_of_nonneg_left e2 (abs_nonneg δ))
    _ ≤ B := by
        rw [abs_one, mul_one]
        nlinarith

/-- `Σ_{j < n} (j + 1/8)⁻² ≤ 72`. -/
private theorem sum_inv_sq_add_eighth_le (n : ℕ) :
    ∑ j ∈ range n, 1 / ((j : ℝ) + 1 / 8) ^ 2 ≤ 72 - 9 / ((n : ℝ) + 1 / 8) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hstep : 1 / ((n : ℝ) + 1 / 8) ^ 2 ≤ 9 / ((n : ℝ) + 1 / 8) - 9 / ((n : ℝ) + 9 / 8) := by
      rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
        (by positivity)]
      nlinarith
    push_cast
    have : (n : ℝ) + 1 + 1 / 8 = n + 9 / 8 := by ring
    rw [this]
    linarith

/-- The product of the `n` recurrence factors: with `x₀, x₀' ≥ 1/8`, `|x₀ - x₀'| ≤ 1/2` and
`δ = x₀ - x₀'`,
`∏_{j<n} |x₀ + j + iy| / |x₀' + j + iy| ≤ e^{72} ((x₀' + n)² + y²)^{δ/2} (x₀'² + y²)^{-δ/2}`. -/
private theorem prod_norm_div_le {x₀ x₀' y : ℝ} (hx₀ : 1 / 8 ≤ x₀) (hx₀' : 1 / 8 ≤ x₀')
    (hδ : |x₀ - x₀'| ≤ 1 / 2) (n : ℕ) :
    (∏ j ∈ range n, ‖(⟨x₀ + j, y⟩ : ℂ)‖) / ∏ j ∈ range n, ‖(⟨x₀' + j, y⟩ : ℂ)‖ ≤
      Real.exp 72 * ((x₀' + n) ^ 2 + y ^ 2) ^ ((x₀ - x₀') / 2) *
        ((x₀' ^ 2 + y ^ 2) ^ ((x₀ - x₀') / 2))⁻¹ := by
  set δ := x₀ - x₀' with hδdef
  set φ : ℝ → ℝ := fun b ↦ Real.log (b ^ 2 + y ^ 2) / 2 with hφ
  have hpos (b : ℝ) (hb : 1 / 8 ≤ b) : 0 < b ^ 2 + y ^ 2 := by nlinarith [sq_nonneg y]
  have hnorm (b : ℝ) (hb : 1 / 8 ≤ b) : ‖(⟨b, y⟩ : ℂ)‖ = Real.exp (φ b) :=
    norm_mk_eq_exp (hpos b hb)
  have hj (j : ℕ) : (1 : ℝ) / 8 ≤ x₀ + j := by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  have hj' (j : ℕ) : (1 : ℝ) / 8 ≤ x₀' + j := by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  rw [Finset.prod_congr rfl fun j _ ↦ hnorm _ (hj j), Finset.prod_congr rfl fun j _ ↦
    hnorm _ (hj' j), ← Real.exp_sum, ← Real.exp_sum, ← Real.exp_sub, ← Finset.sum_sub_distrib]
  -- The sum of the logarithms against the telescoping sum.
  have hstep (j : ℕ) (_ : j ∈ range n) :
      φ (x₀ + j) - φ (x₀' + j) ≤ δ * (φ (x₀' + (j + 1 : ℕ)) - φ (x₀' + j)) +
        1 / ((j : ℝ) + 1 / 8) ^ 2 := by
    have h := abs_halfLog_step_le (y := y) (a := x₀' + j) (δ := δ) (j := j) (by linarith [hx₀'])
      (by rw [hδdef]; linarith [hx₀]) hδ
    have e1 : x₀' + j + δ = x₀ + j := by rw [hδdef]; ring
    have e2 : x₀' + j + 1 = x₀' + (j + 1 : ℕ) := by push_cast; ring
    rw [e1, e2] at h
    have := (abs_le.mp h).2
    simp only [hφ]
    linarith
  have hsum := Finset.sum_le_sum hstep
  rw [Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_range_sub (fun j : ℕ ↦ φ (x₀' + j)) n] at hsum
  simp only [Nat.cast_zero, add_zero] at hsum
  have h72 := sum_inv_sq_add_eighth_le n
  have h9 : 0 ≤ 9 / ((n : ℝ) + 1 / 8) := by positivity
  have hrp (b : ℝ) (hb : 1 / 8 ≤ b) : (b ^ 2 + y ^ 2) ^ (δ / 2) = Real.exp (δ * φ b) := by
    rw [Real.rpow_def_of_pos (hpos b hb), hφ]
    ring_nf
  rw [hrp _ (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]), hrp _ hx₀', ← Real.exp_neg,
    ← Real.exp_add, ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith)

/-- On real parts in `[1/8, 13/8]` with difference at most `1/2`, and every height,
`|Γ(x₀ + iy) / Γ(x₀' + iy)| ≤ C (x₀'² + y²)^{(x₀ - x₀')/2}`. -/
private theorem exists_base_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ x₀ x₀' y : ℝ, 1 / 8 ≤ x₀ → x₀ ≤ 13 / 8 → 1 / 8 ≤ x₀' → x₀' ≤ 13 / 8 →
      |x₀ - x₀'| ≤ 1 / 2 →
      ‖Complex.Gamma ⟨x₀, y⟩ / Complex.Gamma ⟨x₀', y⟩‖ ≤
        C * (x₀' ^ 2 + y ^ 2) ^ ((x₀ - x₀') / 2) := by
  obtain ⟨C₁, hC₁, h₁⟩ := norm_Gamma_div_le_rpow_on_strip (M := 2) (by norm_num)
  -- Compactness for small heights.
  let K : Set (ℝ × ℝ × ℝ) :=
    Set.Icc (1 / 8) (13 / 8) ×ˢ Set.Icc (1 / 8) (13 / 8) ×ˢ Set.Icc (-1) 1
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  let f : ℝ × ℝ × ℝ → ℝ := fun p ↦
    ‖Complex.Gamma ⟨p.1, p.2.2⟩ / Complex.Gamma ⟨p.2.1, p.2.2⟩‖
  have hmk : Continuous fun q : ℝ × ℝ ↦ (⟨q.1, q.2⟩ : ℂ) :=
    Complex.equivRealProdCLM.symm.continuous
  have hΓ (q : ℝ × ℝ) (hq : 0 < q.1) :
      ContinuousAt (fun q : ℝ × ℝ ↦ Complex.Gamma ⟨q.1, q.2⟩) q := by
    refine ContinuousAt.comp (g := Complex.Gamma) ?_ hmk.continuousAt
    refine (Complex.differentiableAt_Gamma _ fun m hm ↦ ?_).continuousAt
    have := congrArg Complex.re hm
    simp only [Complex.neg_re, Complex.natCast_re] at this
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hfc : ContinuousOn f K := by
    intro p hp
    have hp1 : 0 < p.1 := by linarith [hp.1.1]
    have hp2 : 0 < p.2.1 := by linarith [hp.2.1.1]
    have hn : Complex.Gamma ⟨p.2.1, p.2.2⟩ ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hp2
    refine ((((hΓ (p.1, p.2.2) hp1).comp (f := fun p : ℝ × ℝ × ℝ ↦ (p.1, p.2.2))
      (by fun_prop)).div ((hΓ (p.2.1, p.2.2) hp2).comp
        (f := fun p : ℝ × ℝ × ℝ ↦ (p.2.1, p.2.2)) (by fun_prop)) hn).norm).continuousWithinAt
  obtain ⟨C₂, hC₂⟩ := hK.exists_bound_of_continuousOn hfc
  refine ⟨C₁ * 4 ^ (1 / 4 : ℝ) + max C₂ 0 * 64 ^ (1 / 4 : ℝ), by positivity,
    fun x₀ x₀' y h0 h0' h1 h1' hδ ↦ ?_⟩
  have hT : 0 < x₀' ^ 2 + y ^ 2 := by nlinarith [sq_nonneg y]
  have he : |(x₀ - x₀') / 2| ≤ 1 / 4 := by
    rw [abs_div, abs_two]
    linarith
  have hw0 : 0 ≤ (x₀' ^ 2 + y ^ 2) ^ ((x₀ - x₀') / 2) := Real.rpow_nonneg hT.le _
  rcases le_or_gt 1 |y| with hy | hy
  · have hb := h₁ x₀ x₀' y (by rw [abs_le]; constructor <;> linarith)
      (by rw [abs_le]; constructor <;> linarith) hy
    have hy0 : 0 < y ^ 2 := by nlinarith [sq_abs y]
    have hyy : |y| ^ (x₀ - x₀') = (y ^ 2) ^ ((x₀ - x₀') / 2) := by
      rw [← sq_abs, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg y)]
      congr 1
      push_cast
      ring
    have hcmp := rpow_le_mul_rpow_of_comparable hy0 hT (by norm_num : (1 : ℝ) ≤ 4)
      (by nlinarith) (by nlinarith [sq_abs y]) he
    calc _ ≤ C₁ * |y| ^ (x₀ - x₀') := hb
      _ ≤ C₁ * (4 ^ (1 / 4 : ℝ) * (x₀' ^ 2 + y ^ 2) ^ ((x₀ - x₀') / 2)) := by
          rw [hyy]
          exact mul_le_mul_of_nonneg_left hcmp hC₁.le
      _ ≤ _ := by
          have : 0 ≤ max C₂ 0 * 64 ^ (1 / 4 : ℝ) * (x₀' ^ 2 + y ^ 2) ^ ((x₀ - x₀') / 2) := by
            positivity
          nlinarith
  · have hmem : (x₀, x₀', y) ∈ K :=
      ⟨⟨h0, h0'⟩, ⟨h1, h1'⟩, (abs_le.mp hy.le)⟩
    have hb : ‖Complex.Gamma ⟨x₀, y⟩ / Complex.Gamma ⟨x₀', y⟩‖ ≤ max C₂ 0 := by
      have h := hC₂ _ hmem
      rw [Real.norm_of_nonneg (norm_nonneg _)] at h
      exact h.trans (le_max_left _ _)
    have hy2 : y ^ 2 ≤ 1 := by nlinarith [abs_nonneg y, sq_abs y]
    have hx2 : x₀' ^ 2 ≤ 3 := by nlinarith
    have hcmp := rpow_le_mul_rpow_of_comparable (one_pos) hT (by norm_num : (1 : ℝ) ≤ 64)
      (by nlinarith) (by nlinarith) he
    rw [Real.one_rpow] at hcmp
    calc _ ≤ max C₂ 0 := hb
      _ ≤ max C₂ 0 * (64 ^ (1 / 4 : ℝ) * (x₀' ^ 2 + y ^ 2) ^ ((x₀ - x₀') / 2)) :=
          le_mul_of_one_le_right (le_max_right _ _) hcmp
      _ ≤ _ := by
          have : 0 ≤ C₁ * 4 ^ (1 / 4 : ℝ) * (x₀' ^ 2 + y ^ 2) ^ ((x₀ - x₀') / 2) := by positivity
          nlinarith

/-- Uniform gamma ratios at a common height. There is `C > 0` such that for all real parts
`x, x' ≥ 1/8` with `|x - x'| ≤ 1/2` and every height `y`,
`|Γ(x + iy) / Γ(x' + iy)| ≤ C (x'² + y²)^{(x - x')/2}`. -/
theorem exists_norm_Gamma_mk_div_Gamma_mk_le :
    ∃ C : ℝ, 0 < C ∧ ∀ x x' y : ℝ, 1 / 8 ≤ x → 1 / 8 ≤ x' → |x - x'| ≤ 1 / 2 →
      ‖Complex.Gamma ⟨x, y⟩ / Complex.Gamma ⟨x', y⟩‖ ≤
        C * (x' ^ 2 + y ^ 2) ^ ((x - x') / 2) := by
  obtain ⟨C, hC, hb⟩ := exists_base_bound
  refine ⟨C * Real.exp 72, by positivity, fun x x' y hx hx' hδ ↦ ?_⟩
  set m : ℝ := min x x' with hm
  set n : ℕ := ⌊m - 1 / 8⌋₊ with hn
  have hm8 : 0 ≤ m - 1 / 8 := by rw [hm]; exact sub_nonneg.mpr (le_min hx hx')
  have hn1 : (n : ℝ) ≤ m - 1 / 8 := Nat.floor_le hm8
  have hn2 : m - 1 / 8 < n + 1 := Nat.lt_floor_add_one _
  have hmx : m ≤ x := min_le_left _ _
  have hmx' : m ≤ x' := min_le_right _ _
  have hδ' := abs_le.mp hδ
  have hxm : x ≤ m + 1 / 2 := by
    rcases min_choice x x' with h | h <;> rw [hm, h] <;> linarith
  have hx'm : x' ≤ m + 1 / 2 := by
    rcases min_choice x x' with h | h <;> rw [hm, h] <;> linarith
  set x₀ := x - n with hx₀
  set x₀' := x' - n with hx₀'
  have h0 : 1 / 8 ≤ x₀ := by linarith
  have h0' : 1 / 8 ≤ x₀' := by linarith
  have h1 : x₀ ≤ 13 / 8 := by linarith
  have h1' : x₀' ≤ 13 / 8 := by linarith
  have hδ₀ : |x₀ - x₀'| ≤ 1 / 2 := by rw [hx₀, hx₀', sub_sub_sub_cancel_right]; exact hδ
  have hsplit (b : ℝ) (hb : 1 / 8 ≤ b - n) :
      Complex.Gamma ⟨b, y⟩ = Complex.Gamma ⟨b - n, y⟩ * ∏ j ∈ range n, (⟨b - n + j, y⟩ : ℂ) := by
    have h := Gamma_add_nat_eq_mul_prod ⟨b - n, y⟩ (by simp; linarith) n
    have e1 : (⟨b - n, y⟩ : ℂ) + n = ⟨b, y⟩ := by apply Complex.ext <;> simp
    rw [e1] at h
    rw [h]
    congr 1
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    apply Complex.ext <;> simp
  rw [hsplit x h0, hsplit x' h0', mul_div_mul_comm, norm_mul, norm_div, norm_div, norm_prod,
    norm_prod]
  have hbase := hb x₀ x₀' y h0 h1 h0' h1' hδ₀
  have hprod := prod_norm_div_le (y := y) h0 h0' hδ₀ n
  have hxx : x₀ - x₀' = x - x' := by rw [hx₀, hx₀']; ring
  have hx'n : x₀' + n = x' := by rw [hx₀']; ring
  rw [hxx, hx'n] at hprod
  rw [hxx] at hbase
  have hT0 : 0 < x₀' ^ 2 + y ^ 2 := by nlinarith [sq_nonneg y]
  have hw : 0 < (x₀' ^ 2 + y ^ 2) ^ ((x - x') / 2) := Real.rpow_pos_of_pos hT0 _
  calc ‖Complex.Gamma ⟨x₀, y⟩‖ / ‖Complex.Gamma ⟨x₀', y⟩‖ *
        ((∏ j ∈ range n, ‖(⟨x₀ + j, y⟩ : ℂ)‖) / ∏ j ∈ range n, ‖(⟨x₀' + j, y⟩ : ℂ)‖)
      ≤ (C * (x₀' ^ 2 + y ^ 2) ^ ((x - x') / 2)) *
        (Real.exp 72 * (x' ^ 2 + y ^ 2) ^ ((x - x') / 2) *
          ((x₀' ^ 2 + y ^ 2) ^ ((x - x') / 2))⁻¹) := by
        rw [← norm_div]
        exact mul_le_mul hbase hprod (by positivity) (by positivity)
    _ = C * Real.exp 72 * (x' ^ 2 + y ^ 2) ^ ((x - x') / 2) := by
        field_simp

/-- Stirling's bound for gamma quotients, uniformly in a real shift. There is `C > 0` such that
for every `r ≥ 0` and every `z` with `1/4 ≤ Re z ≤ 3/4`,
`|Γ(z + r) / Γ(1 - z + r)| ≤ C (1 + r + |Im z|)^{2 Re z - 1}`. -/
theorem exists_norm_Gamma_add_div_Gamma_one_sub_add_le :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 ≤ r → ∀ z : ℂ, 1 / 4 ≤ z.re → z.re ≤ 3 / 4 →
      ‖Complex.Gamma (z + r) / Complex.Gamma (1 - z + r)‖ ≤
        C * (1 + r + |z.im|) ^ (2 * z.re - 1) := by
  obtain ⟨C, hC, hb⟩ := exists_norm_Gamma_mk_div_Gamma_mk_le
  refine ⟨C * 32 ^ (1 / 4 : ℝ), by positivity, fun r hr z h0 h1 ↦ ?_⟩
  set σ := z.re
  set y := z.im
  have e1 : z + r = ⟨σ + r, y⟩ := by apply Complex.ext <;> simp [σ, y]
  have e2 : ‖Complex.Gamma (1 - z + r)‖ = ‖Complex.Gamma ⟨1 - σ + r, y⟩‖ := by
    have : (⟨1 - σ + r, y⟩ : ℂ) = (starRingEnd ℂ) (1 - z + r) := by
      apply Complex.ext <;> simp [σ, y]
    rw [this, Complex.Gamma_conj, Complex.norm_conj]
  rw [norm_div, e2, ← norm_div, e1]
  have h := hb (σ + r) (1 - σ + r) y (by linarith) (by linarith)
    (by rw [abs_le]; constructor <;> linarith)
  have hδ : (σ + r - (1 - σ + r)) / 2 = (2 * σ - 1) / 2 := by ring
  rw [hδ] at h
  have hT : 0 < (1 - σ + r) ^ 2 + y ^ 2 := by nlinarith [sq_nonneg y]
  have hU : 0 < (1 + r + |y|) ^ 2 := by positivity
  have he : |(2 * σ - 1) / 2| ≤ 1 / 4 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hy := abs_nonneg y
  have hA : 1 + r ≤ 4 * (1 - σ + r) := by linarith
  have hA2 := mul_le_mul hA hA (by linarith) (by linarith)
  have hB : 1 - σ + r ≤ 1 + r + |y| := by linarith
  have hB2 := mul_le_mul hB hB (by linarith) (by linarith)
  have hcmp := rpow_le_mul_rpow_of_comparable hT hU (by norm_num : (1 : ℝ) ≤ 32)
    (by nlinarith [sq_abs y]) (by nlinarith [sq_abs y, sq_nonneg (1 + r - |y|)]) he
  have hpow : ((1 + r + |y|) ^ 2) ^ ((2 * σ - 1) / 2) = (1 + r + |y|) ^ (2 * σ - 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1
    push_cast
    ring
  rw [hpow] at hcmp
  calc _ ≤ C * ((1 - σ + r) ^ 2 + y ^ 2) ^ ((2 * σ - 1) / 2) := h
    _ ≤ C * (32 ^ (1 / 4 : ℝ) * (1 + r + |y|) ^ (2 * σ - 1)) :=
        mul_le_mul_of_nonneg_left hcmp hC.le
    _ = _ := by ring

end UniformStripRatio

end RiemannMasullo
