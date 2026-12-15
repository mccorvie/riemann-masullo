module

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Data.Nat.Choose.Cast

/-! # Hermite interpolation by exponential polynomials

Masullo, Example 1.8.1.1, p. 40, as used for the Paley–Wiener subquotients (11.3.1.3), p. 494.
Pure analysis on the real line, with no number fields.

`expTransform φ z = ∫ φ(u) e^{-zu} du` is the transform of the toy example in the coordinate
`u = log t`. `unimodularExpPoly ℓ n c` is a finite product of factors `1 - c e^{n ℓ z}` with
unimodular `c` and nonzero integer `n`.

* `exists_jetInverse`: Leibniz inversion of a jet that does not vanish at its centre, with
  explicit bounds for the coefficients.
* `exists_hermiteBasis`: for every zero `z₀` of such a product and every order `m` below its
  multiplicity, a smooth function supported in one fixed interval `[0, R]` whose transform is
  `(z - z₀)^m` to the order of `z₀` and vanishes to the full order at every other zero. All its
  derivatives grow at most polynomially in `z₀`.
-/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped BigOperators

namespace RiemannMasullo.ExpPolyInterpolation

open scoped ContDiff

/-- Paper: Example 1.8.1.1, p. 40. The transform in the log coordinate `u = log t` of the
Mellin transform of the toy example, with the sign `e^{-zu}`.
Reconstruction: the toy example uses `t^s`; in the coordinate `u = log t` with `z = -s` this
is `∫ φ(u) e^{-zu} du`. -/
def expTransform (φ : ℝ → ℂ) (z : ℂ) : ℂ :=
  ∫ u : ℝ, φ u * Complex.exp (-(z * u))

/-- Paper: Example 1.8.1.1, p. 40, and the product `∏_{v ∈ S_p} L_v^{-1}` on p. 494. A finite
product of factors `1 - c e^{n ℓ z}` with unimodular `c` and nonzero integer `n`.
Reconstruction: for `ℓ = log p`, `n_v = -f_v` and `c_v = χ_v(π_v)` this is the reciprocal
Euler product of the places above `p`; its zeros lie on `Re z = 0` and it is
`2πi/ℓ`-periodic. -/
def unimodularExpPoly {ι : Type*} [Fintype ι] (ℓ : ℝ) (n : ι → ℤ) (c : ι → ℂ) (z : ℂ) : ℂ :=
  ∏ v, (1 - c v * Complex.exp ((n v : ℂ) * (ℓ : ℂ) * z))

/-! ### The transform -/

section Transform

/-- A continuous compactly supported function times an exponential is integrable. -/
private theorem integrable_mul_cexp {φ : ℝ → ℂ} (hφ : Continuous φ) (hs : HasCompactSupport φ)
    (z : ℂ) : Integrable (fun u : ℝ ↦ φ u * Complex.exp (-(z * u))) := by
  exact (hφ.mul (by fun_prop)).integrable_of_hasCompactSupport hs.mul_right

/-- The exponential kernel is bounded by `exp(‖z‖ |u|)`. -/
private theorem norm_cexp_neg_mul_le (z : ℂ) (u : ℝ) :
    ‖Complex.exp (-(z * u))‖ ≤ Real.exp (‖z‖ * |u|) := by
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  have h1 : (-(z * (u : ℂ))).re ≤ ‖-(z * (u : ℂ))‖ := Complex.re_le_norm _
  have h2 : ‖-(z * (u : ℂ))‖ = ‖z‖ * |u| := by
    rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  linarith

/-- Paper: Example 1.8.1.1, p. 40. The transform of a continuous compactly supported function
is entire.
Reconstruction: standard. -/
theorem expTransform_differentiable {φ : ℝ → ℂ} (hφ : Continuous φ) (hs : HasCompactSupport φ) :
    Differentiable ℂ (expTransform φ) := by
  intro z₀
  let F : ℂ → ℝ → ℂ := fun z u ↦ φ u * Complex.exp (-(z * u))
  let F' : ℂ → ℝ → ℂ := fun z u ↦ φ u * (-(u : ℂ)) * Complex.exp (-(z * u))
  let bound : ℝ → ℝ := fun u ↦ ‖φ u‖ * |u| * Real.exp ((‖z₀‖ + 1) * |u|)
  have hbound : Integrable bound := by
    apply Continuous.integrable_of_hasCompactSupport (by fun_prop)
    exact (hs.norm.mul_right).mul_right
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (x₀ := z₀)
    (Metric.ball_mem_nhds z₀ zero_lt_one) (F := F) (F' := F') (bound := bound)
    (.of_forall fun z ↦ (hφ.mul (by fun_prop)).aestronglyMeasurable)
    (integrable_mul_cexp hφ hs z₀) ((hφ.mul (by fun_prop)).mul (by fun_prop)).aestronglyMeasurable
    (.of_forall fun u z hz ↦ ?_) hbound (.of_forall fun u z _ ↦ ?_)
  · exact key.2.differentiableAt
  · have hz' : ‖z‖ ≤ ‖z₀‖ + 1 := by
      have := mem_ball_iff_norm.mp hz
      linarith [norm_le_norm_add_norm_sub' z z₀]
    simp only [F', bound, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (norm_cexp_neg_mul_le z u).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hz' (abs_nonneg u)))
  · have h : HasDerivAt (fun z : ℂ ↦ -(z * u)) (-(u : ℂ)) z := by
      have := (hasDerivAt_id z).mul_const (-(u : ℂ))
      simpa [mul_neg] using this
    have := (h.cexp).const_mul (φ u)
    simpa [F, F', mul_comm, mul_assoc, mul_left_comm] using this

/-- Multiplying by an exponential shifts the transform. -/
theorem expTransform_cexp_mul (c : ℂ) (G : ℝ → ℂ) (z : ℂ) :
    expTransform (fun u ↦ Complex.exp (c * u) * G u) z = expTransform G (z - c) := by
  unfold expTransform
  congr 1
  funext u
  dsimp only
  rw [mul_comm (Complex.exp _) (G u), mul_assoc, ← Complex.exp_add]
  congr 2
  ring

/-- Translating the argument multiplies the transform by an exponential. -/
theorem expTransform_comp_add (G : ℝ → ℂ) (a : ℝ) (z : ℂ) :
    expTransform (fun u ↦ G (u + a)) z = Complex.exp (a * z) * expTransform G z := by
  unfold expTransform
  rw [← integral_const_mul]
  have h := integral_add_right_eq_self (μ := volume)
    (fun x : ℝ ↦ Complex.exp (a * z) * (G x * Complex.exp (-(z * x)))) a
  rw [← h]
  congr 1
  funext u
  dsimp only
  rw [mul_left_comm, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- Integration by parts: the transform of the derivative of a compactly supported `C¹`
function is `z` times the transform. -/
theorem expTransform_deriv {G : ℝ → ℂ} (hG : ContDiff ℝ 1 G) (hs : HasCompactSupport G)
    (z : ℂ) : expTransform (deriv G) z = z * expTransform G z := by
  have hd : ∀ u, HasDerivAt G (deriv G u) u :=
    fun u ↦ (hG.differentiable one_ne_zero u).hasDerivAt
  have hGc : Continuous G := hG.continuous
  have hG'c : Continuous (deriv G) := hG.continuous_deriv le_rfl
  have hs' : HasCompactSupport (deriv G) := hs.deriv
  let P : ℝ → ℂ := fun u ↦ G u * Complex.exp (-(z * u))
  let P' : ℝ → ℂ := fun u ↦ deriv G u * Complex.exp (-(z * u)) -
    z * (G u * Complex.exp (-(z * u)))
  have hP : ∀ u, HasDerivAt P (P' u) u := by
    intro u
    have h : HasDerivAt (fun x : ℝ ↦ -(z * (x : ℂ))) (-z) u := by
      have := ((hasDerivAt_id u).ofReal_comp).const_mul (-z)
      simpa [neg_mul] using this
    have := (hd u).mul h.cexp
    convert this using 1
    simp only [P']
    ring
  have hP'int : Integrable P' :=
    (integrable_mul_cexp hG'c hs' z).sub ((integrable_mul_cexp hGc hs z).const_mul z)
  have hzero := integral_eq_zero_of_hasDerivAt_of_integrable hP hP'int
    (integrable_mul_cexp hGc hs z)
  simp only [P'] at hzero
  rw [integral_sub (integrable_mul_cexp hG'c hs' z) ((integrable_mul_cexp hGc hs z).const_mul z),
    integral_const_mul, sub_eq_zero] at hzero
  exact hzero

/-- The iterated derivative of a smooth compactly supported function has compact support. -/
theorem hasCompactSupport_iteratedDeriv {G : ℝ → ℂ} (hs : HasCompactSupport G) (k : ℕ) :
    HasCompactSupport (iteratedDeriv k G) := by
  induction k with
  | zero => simpa using hs
  | succ k ih => rw [iteratedDeriv_succ]; exact ih.deriv

/-- Repeated integration by parts. -/
theorem expTransform_iteratedDeriv {G : ℝ → ℂ} (hG : ContDiff ℝ ∞ G) (hs : HasCompactSupport G)
    (k : ℕ) (z : ℂ) : expTransform (iteratedDeriv k G) z = z ^ k * expTransform G z := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, expTransform_deriv _ (hasCompactSupport_iteratedDeriv hs k), ih,
      pow_succ]
    · ring
    · rw [iteratedDeriv_eq_iterate]
      exact (hG.iterate_deriv k).of_le (by exact_mod_cast le_top)

/-- The transform is linear for finite sums of continuous compactly supported functions. -/
theorem expTransform_sum {α : Type*} (s : Finset α) (a : α → ℂ) (G : α → ℝ → ℂ)
    (hG : ∀ i ∈ s, Continuous (G i)) (hs : ∀ i ∈ s, HasCompactSupport (G i)) (z : ℂ) :
    expTransform (fun u ↦ ∑ i ∈ s, a i * G i u) z = ∑ i ∈ s, a i * expTransform (G i) z := by
  unfold expTransform
  simp_rw [Finset.sum_mul]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← integral_const_mul]
    congr 1
    funext u
    ring
  · intro i hi
    have := (integrable_mul_cexp (hG i hi) (hs i hi) z).const_mul (a i)
    refine this.congr (.of_forall fun u ↦ ?_)
    ring

end Transform

/-! ### Leibniz inversion -/

section JetInverse

/-- The derivatives of a centred monomial at its centre. -/
private theorem iteratedDeriv_centeredMonomial (z₀ : ℂ) (i k : ℕ) :
    iteratedDeriv k (fun z : ℂ ↦ (z - z₀) ^ i) z₀ = if k = i then (i.factorial : ℂ) else 0 := by
  have h := congrFun (iteratedDeriv_comp_sub_const (n := k) (f := fun z : ℂ ↦ z ^ i) (s := z₀)) z₀
  rw [h, sub_self, iteratedDeriv_fun_pow_zero]
  split_ifs <;> simp

/-- A geometric sum with ratio at least two is at most twice its top term. -/
private theorem sum_pow_le_two_mul {K : ℝ} (hK : 2 ≤ K) (k : ℕ) :
    ∑ i ∈ Finset.range k, K ^ (k - i) ≤ 2 * K ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ']
    simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
    have hk : 2 * K ^ k ≤ K ^ (k + 1) := by
      rw [pow_succ, mul_comm]
      exact mul_le_mul_of_nonneg_left hK (by positivity)
    have : (2 : ℝ) * K ^ (k + 1) = K ^ (k + 1) + K ^ (k + 1) := by ring
    linarith

/-- Paper: (11.3.1.3), p. 494. Leibniz inversion: a jet that is nonzero at its centre has a
polynomial multiple congruent to `(z - z₀)^m` modulo `(z - z₀)^n`, with coefficients bounded by
the first `n` derivatives and the reciprocal of the value.
Reconstruction: solve the triangular system of the Cauchy product. -/
theorem exists_jetInverse {g : ℂ → ℂ} {z₀ : ℂ} (hg : AnalyticAt ℂ g z₀) (hg₀ : g z₀ ≠ 0)
    {n m : ℕ} (hm : m < n) :
    ∃ q : ℕ → ℂ,
      (n : ℕ∞) ≤ analyticOrderAt
        (fun z ↦ g z * ∑ i ∈ Finset.range n, q i * (z - z₀) ^ i - (z - z₀) ^ m) z₀ ∧
      ∀ i, ‖q i‖ ≤ (2 * (1 + ∑ l ∈ Finset.range n, ‖iteratedDeriv l g z₀‖) *
        (1 + ‖(g z₀)⁻¹‖)) ^ n := by
  classical
  let h : ℂ → ℂ := fun z ↦ (z - z₀) ^ m * (g z)⁻¹
  have hh : AnalyticAt ℂ h z₀ := by
    have := hg.inv hg₀
    fun_prop
  let qt : ℕ → ℂ := fun i ↦ iteratedDeriv i h z₀ / (i.factorial : ℂ)
  let q : ℕ → ℂ := fun i ↦ if i < n then qt i else 0
  let T : ℂ → ℂ := fun z ↦ ∑ i ∈ Finset.range n, q i * (z - z₀) ^ i
  have hT : AnalyticAt ℂ T z₀ := by
    refine Finset.analyticAt_fun_sum _ fun i _ ↦ ?_
    fun_prop
  -- Taylor: `h - T` vanishes to order `n`.
  have htaylor : (n : ℕ∞) ≤ analyticOrderAt (fun z ↦ h z - T z) z₀ := by
    rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hh.fun_sub hT)]
    intro k hk
    rw [iteratedDeriv_fun_sub hh.contDiffAt hT.contDiffAt]
    have hTk : iteratedDeriv k T z₀ = iteratedDeriv k h z₀ := by
      simp only [T]
      rw [iteratedDeriv_fun_sum (fun i _ ↦ by fun_prop)]
      simp only [iteratedDeriv_const_mul_field, iteratedDeriv_centeredMonomial]
      rw [Finset.sum_eq_single k]
      · have hk0 : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
        simp only [↓reduceIte, q, hk, qt]
        field_simp
      · intro i _ hik
        simp [Ne.symm hik]
      · intro hk'
        exact absurd (Finset.mem_range.mpr hk) hk'
    rw [hTk, sub_self]
  -- `g * h = (z - z₀)^m` near `z₀`.
  have hgh : (fun z ↦ g z * h z) =ᶠ[𝓝 z₀] fun z ↦ (z - z₀) ^ m := by
    filter_upwards [hg.continuousAt.eventually_ne hg₀] with z hz
    simp only [h]
    field_simp
  refine ⟨q, ?_, ?_⟩
  · have he : (fun z ↦ g z * T z - (z - z₀) ^ m) =ᶠ[𝓝 z₀]
        fun z ↦ -(g z * (h z - T z)) := by
      filter_upwards [hgh] with z hz
      rw [← hz]
      ring
    rw [show (fun z ↦ g z * ∑ i ∈ Finset.range n, q i * (z - z₀) ^ i - (z - z₀) ^ m) =
      fun z ↦ g z * T z - (z - z₀) ^ m from rfl, analyticOrderAt_congr he]
    have hneg : analyticOrderAt (fun z ↦ -(g z * (h z - T z))) z₀ =
        analyticOrderAt (fun z ↦ g z * (h z - T z)) z₀ := by
      exact analyticOrderAt_neg (f := fun z ↦ g z * (h z - T z)) (z₀ := z₀)
    rw [hneg, analyticOrderAt_fun_mul hg (hh.fun_sub hT)]
    exact htaylor.trans le_add_self
  · -- The bound, from the Cauchy product recursion.
    set A : ℝ := ∑ l ∈ Finset.range n, ‖iteratedDeriv l g z₀‖ with hA
    set K : ℝ := 2 * (1 + A) * (1 + ‖(g z₀)⁻¹‖) with hK
    have hA0 : 0 ≤ A := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have hK2 : 2 ≤ K := by
      have h1 : 1 ≤ (1 + A) * (1 + ‖(g z₀)⁻¹‖) := by
        nlinarith [norm_nonneg (g z₀)⁻¹]
      rw [hK, mul_assoc]
      linarith
    have hK1 : 1 ≤ K := by linarith
    let gt : ℕ → ℂ := fun i ↦ iteratedDeriv i g z₀ / (i.factorial : ℂ)
    have hgt : ∀ i < n, ‖gt i‖ ≤ A := by
      intro i hi
      have hf1 : (1 : ℝ) ≤ (i.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos i
      have h1 : ‖gt i‖ ≤ ‖iteratedDeriv i g z₀‖ := by
        simp only [gt, norm_div, Complex.norm_natCast]
        exact div_le_self (norm_nonneg _) hf1
      exact h1.trans (Finset.single_le_sum (f := fun l ↦ ‖iteratedDeriv l g z₀‖)
        (fun _ _ ↦ norm_nonneg _) (Finset.mem_range.mpr hi))
    -- the recursion
    have hrec : ∀ k : ℕ, ∑ i ∈ Finset.range (k + 1), gt i * qt (k - i) =
        if k = m then 1 else 0 := by
      intro k
      have hL := iteratedDeriv_fun_mul (n := k) (x := z₀) hg.contDiffAt hh.contDiffAt
      rw [hgh.iteratedDeriv_eq k, iteratedDeriv_centeredMonomial] at hL
      have hk0 : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
      have : ∑ i ∈ Finset.range (k + 1), gt i * qt (k - i) =
          (∑ i ∈ Finset.range (k + 1), (k.choose i : ℂ) * iteratedDeriv i g z₀ *
            iteratedDeriv (k - i) h z₀) / (k.factorial : ℂ) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [Nat.cast_choose ℂ hik]
        simp only [gt, qt]
        have h1 : (i.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero i
        have h2 : ((k - i).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
        field_simp
      rw [this, ← hL]
      split_ifs with hkm
      · subst hkm; field_simp
      · simp
    have hbound : ∀ k < n, ‖qt k‖ ≤ K ^ (k + 1) := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro hk
        have hr := hrec k
        rw [Finset.sum_range_succ'] at hr
        simp only [Nat.sub_zero] at hr
        have hgt0 : gt 0 = g z₀ := by simp [gt]
        rw [hgt0] at hr
        have hqk : qt k = (g z₀)⁻¹ * ((if k = m then 1 else 0) -
            ∑ i ∈ Finset.range k, gt (i + 1) * qt (k - (i + 1))) := by
          rw [← hr]
          field_simp
          ring
        rw [hqk, norm_mul]
        have hsum : ‖(if k = m then (1 : ℂ) else 0) -
            ∑ i ∈ Finset.range k, gt (i + 1) * qt (k - (i + 1))‖ ≤ 1 + A * (2 * K ^ k) := by
          refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
          · split_ifs <;> simp
          · refine (norm_sum_le _ _).trans ?_
            calc ∑ i ∈ Finset.range k, ‖gt (i + 1) * qt (k - (i + 1))‖
                ≤ ∑ i ∈ Finset.range k, A * K ^ (k - i) := by
                  refine Finset.sum_le_sum fun i hi ↦ ?_
                  have hik := Finset.mem_range.mp hi
                  rw [norm_mul]
                  have h1 := hgt (i + 1) (by omega)
                  have h2 := ih (k - (i + 1)) (by omega) (by omega)
                  have he : k - (i + 1) + 1 = k - i := by omega
                  rw [he] at h2
                  exact mul_le_mul h1 h2 (norm_nonneg _) hA0
              _ = A * ∑ i ∈ Finset.range k, K ^ (k - i) := by rw [Finset.mul_sum]
              _ ≤ A * (2 * K ^ k) :=
                  mul_le_mul_of_nonneg_left (sum_pow_le_two_mul hK2 k) hA0
        have hKk : 1 ≤ K ^ k := one_le_pow₀ hK1
        calc ‖(g z₀)⁻¹‖ * ‖(if k = m then (1 : ℂ) else 0) -
              ∑ i ∈ Finset.range k, gt (i + 1) * qt (k - (i + 1))‖
            ≤ ‖(g z₀)⁻¹‖ * (1 + A * (2 * K ^ k)) :=
              mul_le_mul_of_nonneg_left hsum (norm_nonneg _)
          _ ≤ ‖(g z₀)⁻¹‖ * ((1 + 2 * A) * K ^ k) := by
              apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
              nlinarith
          _ ≤ K * K ^ k := by
              rw [← mul_assoc]
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              rw [hK]
              nlinarith [norm_nonneg (g z₀)⁻¹]
          _ = K ^ (k + 1) := by ring
    intro i
    by_cases hi : i < n
    · simp only [q, hi, ↓reduceIte]
      exact (hbound i hi).trans (pow_le_pow_right₀ hK1 hi)
    · simp only [q, hi, ↓reduceIte, norm_zero]
      positivity

end JetInverse


/-! ### A bump and its antiderivatives -/

section Antiderivatives

/-- A finite sum of compactly supported functions has compact support. -/
theorem hasCompactSupport_finset_sum {α : Type*} (s : Finset α) (a : α → ℂ) (F : α → ℝ → ℂ)
    (hF : ∀ i ∈ s, HasCompactSupport (F i)) :
    HasCompactSupport (fun u ↦ ∑ i ∈ s, a i * F i u) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact HasCompactSupport.zero
  | insert j s hj ih =>
    have h1 : HasCompactSupport (fun u ↦ a j * F j u) := (hF j (by simp)).mul_left
    have h2 := ih (fun i hi ↦ hF i (by simp [hi]))
    have he : (fun u ↦ ∑ i ∈ insert j s, a i * F i u) =
        (fun u ↦ a j * F j u) + (fun u ↦ ∑ i ∈ s, a i * F i u) := by
      funext u
      simp [Finset.sum_insert hj]
    rw [he]
    exact h1.add h2

/-- The fixed bump: smooth, nonnegative, supported in `[0, 1]`. -/
def bumpReal : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

/-- Paper: Example 1.8.1.1, p. 40. The complex-valued fixed bump used to mollify.
Reconstruction: any nonzero smooth bump in `[0, 1]` will do. -/
def bumpProfile (u : ℝ) : ℂ := ((bumpReal u : ℝ) : ℂ)

/-- The bump is smooth. -/
theorem contDiff_bumpProfile : ContDiff ℝ ∞ bumpProfile :=
  Complex.ofRealCLM.contDiff.comp bumpReal.contDiff

/-- The bump vanishes off `(0, 1)`. -/
theorem bumpProfile_eq_zero {u : ℝ} (hu : u ≤ 0 ∨ 1 ≤ u) : bumpProfile u = 0 := by
  have h : bumpReal.rOut ≤ dist u (1 / 2) := by
    change (1 / 2 : ℝ) ≤ dist u (1 / 2)
    rw [Real.dist_eq]
    rcases hu with hu | hu
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_nonneg (by linarith)]; linarith
  simp [bumpProfile, bumpReal.zero_of_le_dist h]

/-- The bump has compact support. -/
theorem hasCompactSupport_bumpProfile : HasCompactSupport bumpProfile :=
  HasCompactSupport.intro isCompact_Icc (K := Icc 0 1) fun u hu ↦ by
    apply bumpProfile_eq_zero
    simp only [mem_Icc, not_and_or, not_le] at hu
    rcases hu with hu | hu
    · exact Or.inl hu.le
    · exact Or.inr hu.le

/-- The bump has nonzero integral. -/
theorem expTransform_bumpProfile_zero : expTransform bumpProfile 0 ≠ 0 := by
  have h : expTransform bumpProfile 0 = ((∫ u, bumpReal u : ℝ) : ℂ) := by
    simp only [expTransform, zero_mul, neg_zero, Complex.exp_zero, mul_one, bumpProfile]
    exact integral_ofReal
  rw [h]
  exact_mod_cast (bumpReal.integral_pos (μ := volume)).ne'

/-- The antiderivatives of the bump vanishing on `(-∞, 0]`. -/
def antiderivBump : ℕ → ℝ → ℂ
  | 0 => bumpProfile
  | k + 1 => fun u ↦ ∫ s in (0 : ℝ)..u, antiderivBump k s

/-- The antiderivatives are smooth and differentiate to the previous one. -/
theorem contDiff_antiderivBump (k : ℕ) : ContDiff ℝ ∞ (antiderivBump k) ∧
    (k ≠ 0 → deriv (antiderivBump k) = antiderivBump (k - 1)) := by
  induction k with
  | zero => exact ⟨contDiff_bumpProfile, fun h ↦ absurd rfl h⟩
  | succ k ih =>
    have hc : Continuous (antiderivBump k) := ih.1.continuous
    have hd : deriv (antiderivBump (k + 1)) = antiderivBump k := by
      funext u
      exact hc.deriv_integral _ 0 u
    refine ⟨?_, fun _ ↦ by simpa using hd⟩
    rw [contDiff_infty_iff_deriv]
    refine ⟨fun u ↦ (hc.integral_hasStrictDerivAt 0 u).hasDerivAt.differentiableAt, ?_⟩
    rw [hd]
    exact ih.1

/-- Each antiderivative differentiates to the previous one. -/
theorem deriv_antiderivBump_succ (k : ℕ) :
    deriv (antiderivBump (k + 1)) = antiderivBump k := by
  simpa using (contDiff_antiderivBump (k + 1)).2 (Nat.succ_ne_zero k)

/-- The antiderivatives vanish on `(-∞, 0]`. -/
theorem antiderivBump_eq_zero (k : ℕ) {u : ℝ} (hu : u ≤ 0) : antiderivBump k u = 0 := by
  induction k generalizing u with
  | zero => exact bumpProfile_eq_zero (Or.inl hu)
  | succ k ih =>
    change ∫ s in (0 : ℝ)..u, antiderivBump k s = 0
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℂ)) ?_]
    · simp
    · intro s hs
      rw [uIcc_of_ge hu] at hs
      exact ih hs.2

/-- On `[1, ∞)` the `k`-th antiderivative is a polynomial of degree below `k`. -/
theorem antiderivBump_poly (k : ℕ) : ∃ θ : ℕ → ℂ, ∀ u : ℝ, 1 ≤ u →
    antiderivBump k u = ∑ j ∈ Finset.range k, θ j * ((u : ℂ) - 1) ^ j := by
  induction k with
  | zero =>
    refine ⟨0, fun u hu ↦ ?_⟩
    simp only [Finset.range_zero, Finset.sum_empty]
    exact bumpProfile_eq_zero (Or.inr hu)
  | succ k ih =>
    obtain ⟨θ, hθ⟩ := ih
    have hc : Continuous (antiderivBump k) := (contDiff_antiderivBump k).1.continuous
    refine ⟨fun j ↦ if j = 0 then antiderivBump (k + 1) 1 else θ (j - 1) / (j : ℂ),
      fun u hu ↦ ?_⟩
    change ∫ s in (0 : ℝ)..u, antiderivBump k s = _
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := 1)
      (hc.intervalIntegrable 0 1) (hc.intervalIntegrable 1 u)]
    have h1 : ∫ s in (0 : ℝ)..1, antiderivBump k s = antiderivBump (k + 1) 1 := rfl
    have h2 : ∫ s in (1 : ℝ)..u, antiderivBump k s =
        ∑ j ∈ Finset.range k, θ j * (((u : ℂ) - 1) ^ (j + 1) / ((j + 1 : ℕ) : ℂ)) := by
      rw [intervalIntegral.integral_congr (g := fun s ↦
        ∑ j ∈ Finset.range k, θ j * ((s : ℂ) - 1) ^ j)]
      · rw [intervalIntegral.integral_finsetSum]
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [intervalIntegral.integral_const_mul]
          congr 1
          have hderiv : ∀ x ∈ uIcc (1 : ℝ) u, HasDerivAt
              (fun s : ℝ ↦ ((s : ℂ) - 1) ^ (j + 1) / ((j + 1 : ℕ) : ℂ))
              (((x : ℂ) - 1) ^ j) x := by
            intro x _
            have h0 : HasDerivAt (fun s : ℝ ↦ (s : ℂ) - 1) 1 x :=
              ((hasDerivAt_id x).ofReal_comp).sub_const 1
            have := (h0.pow (j + 1)).div_const ((j + 1 : ℕ) : ℂ)
            convert this using 1
            have hj : ((j + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
            field_simp
            push_cast
            ring
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv]
          · simp
          · exact (by fun_prop : Continuous fun x : ℝ ↦ ((x : ℂ) - 1) ^ j).intervalIntegrable _ _
        · intro j _
          exact (by fun_prop : Continuous fun x : ℝ ↦ θ j * ((x : ℂ) - 1) ^ j).intervalIntegrable _ _
      · intro s hs
        rw [uIcc_of_le hu] at hs
        exact hθ s hs.1
    rw [h1, h2, Finset.sum_range_succ']
    simp only [↓reduceIte, pow_zero, mul_one, Nat.add_sub_cancel, add_eq_zero, one_ne_zero,
      and_false]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    push_cast
    ring

/-- Differentiating the `k`-th antiderivative `k + j` times gives the `j`-th derivative of
the bump. -/
theorem iteratedDeriv_antiderivBump (k j : ℕ) :
    iteratedDeriv (k + j) (antiderivBump k) = iteratedDeriv j bumpProfile := by
  induction k with
  | zero => simp [antiderivBump]
  | succ k ih =>
    rw [show k + 1 + j = (k + j) + 1 by omega, iteratedDeriv_succ', deriv_antiderivBump_succ, ih]

end Antiderivatives

/-! ### The exponential polynomial -/

section ExpPoly

variable {ι : Type*} [Fintype ι]

/-- The frequency of a subset in the expansion of the product. -/
def expFreq (ℓ : ℝ) (n : ι → ℤ) (T : Finset ι) : ℝ := ((∑ v ∈ T, n v : ℤ) : ℝ) * ℓ

/-- The coefficient of a subset in the expansion of the product. -/
def expCoeff (c : ι → ℂ) (T : Finset ι) : ℂ := ∏ v ∈ T, -c v

/-- Expansion of the product over the subsets of the index set. -/
theorem unimodularExpPoly_eq_sum (ℓ : ℝ) (n : ι → ℤ) (c : ι → ℂ) (z : ℂ) :
    unimodularExpPoly ℓ n c z = ∑ T ∈ (Finset.univ : Finset ι).powerset,
      expCoeff c T * Complex.exp ((expFreq ℓ n T : ℂ) * z) := by
  classical
  unfold unimodularExpPoly
  have h : ∀ v, (1 - c v * Complex.exp ((n v : ℂ) * (ℓ : ℂ) * z)) =
      (-c v * Complex.exp ((n v : ℂ) * (ℓ : ℂ) * z)) + 1 := fun v ↦ by ring
  simp_rw [h]
  rw [Finset.prod_add]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  simp only [Finset.prod_const_one, mul_one, Finset.prod_mul_distrib, expCoeff, expFreq]
  congr 1
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.sum_mul, Finset.sum_mul]

omit [Fintype ι] in
/-- The expansion coefficients are unimodular. -/
theorem norm_expCoeff (c : ι → ℂ) (hc : ∀ v, ‖c v‖ = 1) (T : Finset ι) :
    ‖expCoeff c T‖ = 1 := by
  simp [expCoeff, norm_prod, hc]

/-- The expansion frequencies are bounded by `ℓ Σ |n_v|`. -/
theorem abs_expFreq_le (ℓ : ℝ) (hℓ : 0 ≤ ℓ) (n : ι → ℤ) (T : Finset ι) :
    |expFreq ℓ n T| ≤ ℓ * ∑ v, |(n v : ℝ)| := by
  unfold expFreq
  rw [abs_mul, abs_of_nonneg hℓ, mul_comm]
  apply mul_le_mul_of_nonneg_left _ hℓ
  push_cast
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T)
    (fun _ _ _ ↦ abs_nonneg _)

/-- The exponential polynomial is entire. -/
theorem differentiable_unimodularExpPoly (ℓ : ℝ) (n : ι → ℤ) (c : ι → ℂ) :
    Differentiable ℂ (unimodularExpPoly ℓ n c) := by
  unfold unimodularExpPoly
  fun_prop

/-- The derivatives of the exponential polynomial, termwise. -/
theorem iteratedDeriv_unimodularExpPoly (ℓ : ℝ) (n : ι → ℤ) (c : ι → ℂ) (r : ℕ) (z : ℂ) :
    iteratedDeriv r (unimodularExpPoly ℓ n c) z = ∑ T ∈ (Finset.univ : Finset ι).powerset,
      expCoeff c T * ((expFreq ℓ n T : ℂ) ^ r * Complex.exp ((expFreq ℓ n T : ℂ) * z)) := by
  have he : unimodularExpPoly ℓ n c = fun z ↦ ∑ T ∈ (Finset.univ : Finset ι).powerset,
      expCoeff c T * Complex.exp ((expFreq ℓ n T : ℂ) * z) :=
    funext (unimodularExpPoly_eq_sum ℓ n c)
  rw [he, iteratedDeriv_fun_sum (fun T _ ↦ by fun_prop)]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_cexp_const_mul]

/-- The moments of the expansion vanish below the order of a zero. -/
theorem sum_expCoeff_moment_eq_zero (ℓ : ℝ) (n : ι → ℤ) (c : ι → ℂ) (z₀ : ℂ) {r : ℕ}
    (hr : r < analyticOrderNatAt (unimodularExpPoly ℓ n c) z₀) :
    ∑ T ∈ (Finset.univ : Finset ι).powerset,
      expCoeff c T * ((expFreq ℓ n T : ℂ) ^ r * Complex.exp ((expFreq ℓ n T : ℂ) * z₀)) = 0 := by
  rw [← iteratedDeriv_unimodularExpPoly]
  have han := (differentiable_unimodularExpPoly ℓ n c).analyticAt z₀
  have hle : ((analyticOrderNatAt (unimodularExpPoly ℓ n c) z₀ : ℕ) : ℕ∞) ≤
      analyticOrderAt (unimodularExpPoly ℓ n c) z₀ := ENat.natCast_toNat_le_self _
  exact (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero han).mp hle r hr

/-- The cancellation behind the compact support: shifted polynomials of degree below the order
are annihilated by the expansion. -/
theorem sum_expCoeff_pow_eq_zero (ℓ : ℝ) (n : ι → ℤ) (c : ι → ℂ) (z₀ x : ℂ) {j : ℕ}
    (hj : j < analyticOrderNatAt (unimodularExpPoly ℓ n c) z₀) :
    ∑ T ∈ (Finset.univ : Finset ι).powerset,
      expCoeff c T * Complex.exp ((expFreq ℓ n T : ℂ) * z₀) * (x + expFreq ℓ n T) ^ j = 0 := by
  simp_rw [add_pow, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun r hr ↦ ?_
  have hrj : r ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have h := sum_expCoeff_moment_eq_zero ℓ n c z₀ (r := j - r) (by omega)
  have : ∑ T ∈ (Finset.univ : Finset ι).powerset,
      expCoeff c T * Complex.exp ((expFreq ℓ n T : ℂ) * z₀) *
        (x ^ r * (expFreq ℓ n T : ℂ) ^ (j - r) * (j.choose r : ℂ)) =
      (x ^ r * (j.choose r : ℂ)) * ∑ T ∈ (Finset.univ : Finset ι).powerset,
        expCoeff c T * ((expFreq ℓ n T : ℂ) ^ (j - r) *
          Complex.exp ((expFreq ℓ n T : ℂ) * z₀)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    ring
  rw [this, h, mul_zero]

/-- The zeros lie on the imaginary axis. -/
theorem re_eq_zero_of_unimodularExpPoly_eq_zero {ℓ : ℝ} (hℓ : 0 < ℓ) {n : ι → ℤ}
    (hn : ∀ v, n v ≠ 0) {c : ι → ℂ} (hc : ∀ v, ‖c v‖ = 1) {z : ℂ}
    (hz : unimodularExpPoly ℓ n c z = 0) : z.re = 0 := by
  obtain ⟨v, -, hv⟩ := Finset.prod_eq_zero_iff.mp hz
  have h1 : c v * Complex.exp ((n v : ℂ) * (ℓ : ℂ) * z) = 1 := (sub_eq_zero.mp hv).symm
  have h2 := congrArg norm h1
  rw [norm_mul, hc v, one_mul, norm_one, Complex.norm_exp] at h2
  have h3 : ((n v : ℂ) * (ℓ : ℂ) * z).re = 0 := by
    have := Real.exp_eq_one_iff _ |>.mp h2
    exact this
  have h4 : ((n v : ℂ) * (ℓ : ℂ) * z).re = (n v : ℝ) * ℓ * z.re := by
    simp [Complex.mul_re]
  rw [h4] at h3
  have hnv : (n v : ℝ) ≠ 0 := by exact_mod_cast hn v
  rcases mul_eq_zero.mp h3 with h | h
  · rcases mul_eq_zero.mp h with h | h
    · exact absurd h hnv
    · exact absurd h hℓ.ne'
  · exact h

/-- The exponential polynomial has period `2πi/ℓ`. -/
theorem unimodularExpPoly_add_period (ℓ : ℝ) (hℓ : 0 < ℓ) (n : ι → ℤ) (c : ι → ℂ) (k : ℤ)
    (z : ℂ) : unimodularExpPoly ℓ n c (z + ((2 * Real.pi / ℓ * k : ℝ) : ℂ) * Complex.I) =
      unimodularExpPoly ℓ n c z := by
  unfold unimodularExpPoly
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  congr 2
  have : (n v : ℂ) * (ℓ : ℂ) * (z + ((2 * Real.pi / ℓ * k : ℝ) : ℂ) * Complex.I) =
      (n v : ℂ) * (ℓ : ℂ) * z + ((n v * k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    have hℓ' : (ℓ : ℂ) ≠ 0 := by exact_mod_cast hℓ.ne'
    push_cast
    field_simp
  rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

end ExpPoly


/-! ### The Hermite profile at one zero -/

section Base

variable {ι : Type*} [Fintype ι]

/-- The translation that puts all supports in `[0, 1 + 2A]`. -/
def expShift (ℓ : ℝ) (n : ι → ℤ) : ℝ := ℓ * ∑ v, |(n v : ℝ)|

/-- The core of the Hermite profile: translates of the antiderivatives of the bump, combined
with the coefficients of the expansion of the exponential polynomial. -/
def hermiteCore (ℓ : ℝ) (n : ι → ℤ) (c : ι → ℂ) (z₀ : ℂ) (N : ℕ) (q : ℕ → ℂ) (u : ℝ) : ℂ :=
  ∑ T ∈ (Finset.univ : Finset ι).powerset,
    expCoeff c T * Complex.exp (((expFreq ℓ n T - expShift ℓ n : ℝ) : ℂ) * z₀) *
      ∑ i ∈ Finset.range N, q i * antiderivBump (N - i) (u + (expFreq ℓ n T - expShift ℓ n))

/-- The Hermite profile at `z₀`. -/
def hermiteProfile (ℓ : ℝ) (n : ι → ℤ) (c : ι → ℂ) (z₀ : ℂ) (N : ℕ) (q : ℕ → ℂ) (u : ℝ) : ℂ :=
  Complex.exp (z₀ * u) * hermiteCore ℓ n c z₀ N q u

/-- The core is smooth. -/
theorem contDiff_hermiteCore (ℓ : ℝ) (n : ι → ℤ) (c : ι → ℂ) (z₀ : ℂ) (N : ℕ) (q : ℕ → ℂ) :
    ContDiff ℝ ∞ (hermiteCore ℓ n c z₀ N q) := by
  have hΘ : ∀ k, ContDiff ℝ ∞ (antiderivBump k) := fun k ↦ (contDiff_antiderivBump k).1
  unfold hermiteCore
  refine ContDiff.sum fun T _ ↦ contDiff_const.mul (ContDiff.sum fun i _ ↦ ?_)
  exact contDiff_const.mul ((hΘ _).comp (contDiff_id.add contDiff_const))

omit [Fintype ι] in
/-- `u ↦ exp(s u)` is smooth on the real line. -/
theorem contDiff_cexp_mul_ofReal (s : ℂ) : ContDiff ℝ ∞ fun u : ℝ ↦ Complex.exp (s * u) :=
  Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)

/-- The Hermite profile is smooth. -/
theorem contDiff_hermiteProfile (ℓ : ℝ) (n : ι → ℤ) (c : ι → ℂ) (z₀ : ℂ) (N : ℕ)
    (q : ℕ → ℂ) : ContDiff ℝ ∞ (hermiteProfile ℓ n c z₀ N q) := by
  unfold hermiteProfile
  exact (contDiff_cexp_mul_ofReal z₀).mul (contDiff_hermiteCore ℓ n c z₀ N q)

/-- The core vanishes off `[0, 1 + 2A]`: on the left because the antiderivatives vanish, on
the right by the cancellation of shifted polynomials. -/
theorem hermiteCore_eq_zero {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (n : ι → ℤ) (c : ι → ℂ) (z₀ : ℂ) (N : ℕ)
    (hN : N ≤ analyticOrderNatAt (unimodularExpPoly ℓ n c) z₀) (q : ℕ → ℂ) {u : ℝ}
    (hu : u < 0 ∨ 1 + 2 * expShift ℓ n < u) : hermiteCore ℓ n c z₀ N q u = 0 := by
  have hA : ∀ T : Finset ι, |expFreq ℓ n T| ≤ expShift ℓ n := abs_expFreq_le ℓ hℓ n
  rcases hu with hu | hu
  · unfold hermiteCore
    refine Finset.sum_eq_zero fun T _ ↦ ?_
    rw [Finset.sum_eq_zero fun i _ ↦ ?_, mul_zero]
    have h1 := (abs_le.mp (hA T)).2
    rw [antiderivBump_eq_zero _ (by linarith), mul_zero]
  · choose θ hθ using antiderivBump_poly
    set A := expShift ℓ n
    let cT : Finset ι → ℝ := fun T ↦ expFreq ℓ n T - A
    have hge : ∀ T : Finset ι, 1 ≤ u + cT T := by
      intro T
      have h1 := (abs_le.mp (hA T)).1
      simp only [cT]
      linarith
    have key : ∀ j < N, ∑ T ∈ (Finset.univ : Finset ι).powerset,
        expCoeff c T * Complex.exp (((cT T : ℝ) : ℂ) * z₀) *
          ((((u + cT T : ℝ) : ℂ) - 1) ^ j) = 0 := by
      intro j hj
      have h := sum_expCoeff_pow_eq_zero ℓ n c z₀ (((u - A - 1 : ℝ) : ℂ)) (j := j) (by omega)
      have : ∑ T ∈ (Finset.univ : Finset ι).powerset,
          expCoeff c T * Complex.exp (((cT T : ℝ) : ℂ) * z₀) * ((((u + cT T : ℝ) : ℂ) - 1) ^ j) =
          Complex.exp (-((A : ℂ) * z₀)) * ∑ T ∈ (Finset.univ : Finset ι).powerset,
            expCoeff c T * Complex.exp ((expFreq ℓ n T : ℂ) * z₀) *
              (((u - A - 1 : ℝ) : ℂ) + expFreq ℓ n T) ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun T _ ↦ ?_
        have he : Complex.exp (((cT T : ℝ) : ℂ) * z₀) =
            Complex.exp (-((A : ℂ) * z₀)) * Complex.exp ((expFreq ℓ n T : ℂ) * z₀) := by
          rw [← Complex.exp_add]
          congr 1
          simp only [cT]
          push_cast
          ring
        rw [he]
        have hx : (((u + cT T : ℝ) : ℂ) - 1) = (((u - A - 1 : ℝ) : ℂ) + expFreq ℓ n T) := by
          simp only [cT]
          push_cast
          ring
        rw [hx]
        ring
      rw [this, h, mul_zero]
    unfold hermiteCore
    have hrw : ∀ T : Finset ι, ∀ i ∈ Finset.range N,
        q i * antiderivBump (N - i) (u + cT T) =
          ∑ j ∈ Finset.range (N - i), q i * (θ (N - i) j * ((((u + cT T : ℝ) : ℂ) - 1) ^ j)) := by
      intro T i _
      rw [hθ (N - i) _ (hge T), Finset.mul_sum]
    calc ∑ T ∈ (Finset.univ : Finset ι).powerset,
          expCoeff c T * Complex.exp (((expFreq ℓ n T - A : ℝ) : ℂ) * z₀) *
            ∑ i ∈ Finset.range N, q i * antiderivBump (N - i) (u + (expFreq ℓ n T - A))
        = ∑ T ∈ (Finset.univ : Finset ι).powerset, ∑ i ∈ Finset.range N,
            ∑ j ∈ Finset.range (N - i), expCoeff c T * Complex.exp (((cT T : ℝ) : ℂ) * z₀) *
              (q i * (θ (N - i) j * ((((u + cT T : ℝ) : ℂ) - 1) ^ j))) := by
          refine Finset.sum_congr rfl fun T _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [show u + (expFreq ℓ n T - A) = u + cT T from rfl, hrw T i hi, Finset.mul_sum]
      _ = ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range (N - i), q i * θ (N - i) j *
            ∑ T ∈ (Finset.univ : Finset ι).powerset,
              expCoeff c T * Complex.exp (((cT T : ℝ) : ℂ) * z₀) *
                ((((u + cT T : ℝ) : ℂ) - 1) ^ j) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun T _ ↦ ?_
          ring
      _ = 0 := by
          refine Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j hj ↦ ?_
          have hi' := Finset.mem_range.mp hi
          have hj' := Finset.mem_range.mp hj
          rw [key j (by omega), mul_zero]

/-- The core has compact support. -/
theorem hasCompactSupport_hermiteCore {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (n : ι → ℤ) (c : ι → ℂ) (z₀ : ℂ)
    (N : ℕ) (hN : N ≤ analyticOrderNatAt (unimodularExpPoly ℓ n c) z₀) (q : ℕ → ℂ) :
    HasCompactSupport (hermiteCore ℓ n c z₀ N q) :=
  HasCompactSupport.intro isCompact_Icc (K := Icc 0 (1 + 2 * expShift ℓ n)) fun u hu ↦ by
    apply hermiteCore_eq_zero hℓ n c z₀ N hN q
    simp only [mem_Icc, not_and_or, not_le] at hu
    exact hu

/-- The Hermite profile is supported in `[0, 1 + 2A]`. -/
theorem tsupport_hermiteProfile {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (n : ι → ℤ) (c : ι → ℂ) (z₀ : ℂ)
    (N : ℕ) (hN : N ≤ analyticOrderNatAt (unimodularExpPoly ℓ n c) z₀) (q : ℕ → ℂ) :
    tsupport (hermiteProfile ℓ n c z₀ N q) ⊆ Icc 0 (1 + 2 * expShift ℓ n) := by
  apply closure_minimal _ isClosed_Icc
  intro u hu
  by_contra h
  apply hu
  simp only [hermiteProfile]
  rw [hermiteCore_eq_zero hℓ n c z₀ N hN q, mul_zero]
  simp only [mem_Icc, not_and_or, not_le] at h
  exact h

/-- The order-`N` derivative of the core is a combination of translates of derivatives of
the bump. -/
theorem iteratedDeriv_hermiteCore (ℓ : ℝ) (n : ι → ℤ) (c : ι → ℂ) (z₀ : ℂ) (N : ℕ)
    (q : ℕ → ℂ) : iteratedDeriv N (hermiteCore ℓ n c z₀ N q) = fun u ↦
      ∑ T ∈ (Finset.univ : Finset ι).powerset,
        expCoeff c T * Complex.exp (((expFreq ℓ n T - expShift ℓ n : ℝ) : ℂ) * z₀) *
          ∑ i ∈ Finset.range N, q i *
            iteratedDeriv i bumpProfile (u + (expFreq ℓ n T - expShift ℓ n)) := by
  have hΘ : ∀ k, ContDiff ℝ ∞ (antiderivBump k) := fun k ↦ (contDiff_antiderivBump k).1
  funext u
  unfold hermiteCore
  rw [iteratedDeriv_fun_sum (fun T _ ↦ ?_)]
  · refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_sum (fun i _ ↦ ?_)]
    · congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [iteratedDeriv_const_mul_field]
      congr 1
      have h := congrFun (iteratedDeriv_comp_add_const (n := N) (f := antiderivBump (N - i))
        (s := expFreq ℓ n T - expShift ℓ n)) u
      rw [h]
      have hi' := Finset.mem_range.mp hi
      have h2 := iteratedDeriv_antiderivBump (N - i) i
      rw [Nat.sub_add_cancel hi'.le] at h2
      rw [h2]
    · exact (contDiff_const.mul ((hΘ _).comp (contDiff_id.add contDiff_const))).contDiffAt.of_le
        (by exact_mod_cast le_top)
  · exact (contDiff_const.mul (ContDiff.sum fun i _ ↦
      contDiff_const.mul ((hΘ _).comp (contDiff_id.add contDiff_const)))).contDiffAt.of_le
        (by exact_mod_cast le_top)

/-- The derivatives of the bump are continuous. -/
theorem continuous_iteratedDeriv_bumpProfile (i : ℕ) : Continuous (iteratedDeriv i bumpProfile) :=
  contDiff_bumpProfile.continuous_iteratedDeriv i (by exact_mod_cast le_top)

/-- Translates of the derivatives of the bump have compact support. -/
theorem hasCompactSupport_iteratedDeriv_bumpProfile_add (i : ℕ) (a : ℝ) :
    HasCompactSupport (fun u ↦ iteratedDeriv i bumpProfile (u + a)) :=
  (hasCompactSupport_iteratedDeriv hasCompactSupport_bumpProfile i).comp_homeomorph
    (Homeomorph.addRight a)

/-- The transform identity for the Hermite profile. -/
theorem hermiteProfile_transform {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (n : ι → ℤ) (c : ι → ℂ) (z₀ : ℂ)
    (N : ℕ) (hN : N ≤ analyticOrderNatAt (unimodularExpPoly ℓ n c) z₀) (q : ℕ → ℂ) (z : ℂ) :
    (z - z₀) ^ N * expTransform (hermiteProfile ℓ n c z₀ N q) z =
      Complex.exp (-((expShift ℓ n : ℂ) * z)) * unimodularExpPoly ℓ n c z *
        (expTransform bumpProfile (z - z₀) * ∑ i ∈ Finset.range N, q i * (z - z₀) ^ i) := by
  set A := expShift ℓ n
  set w := z - z₀
  have hG := contDiff_hermiteCore ℓ n c z₀ N q
  have hGs := hasCompactSupport_hermiteCore hℓ n c z₀ N hN q
  have h1 : expTransform (hermiteProfile ℓ n c z₀ N q) z =
      expTransform (hermiteCore ℓ n c z₀ N q) w :=
    expTransform_cexp_mul z₀ (hermiteCore ℓ n c z₀ N q) z
  rw [h1, ← expTransform_iteratedDeriv hG hGs N, iteratedDeriv_hermiteCore]
  let β : Finset ι → ℂ := fun T ↦ expCoeff c T * Complex.exp (((expFreq ℓ n T - A : ℝ) : ℂ) * z₀)
  let Fn : Finset ι → ℝ → ℂ := fun T u ↦ ∑ i ∈ Finset.range N, q i *
    iteratedDeriv i bumpProfile (u + (expFreq ℓ n T - A))
  have hFc : ∀ T ∈ (Finset.univ : Finset ι).powerset, Continuous (Fn T) := fun T _ ↦
    continuous_finsetSum _ fun i _ ↦ continuous_const.mul
      ((continuous_iteratedDeriv_bumpProfile i).comp (continuous_id.add continuous_const))
  have hFs : ∀ T ∈ (Finset.univ : Finset ι).powerset, HasCompactSupport (Fn T) := fun T _ ↦
    hasCompactSupport_finset_sum _ _ _ fun i _ ↦
      hasCompactSupport_iteratedDeriv_bumpProfile_add i _
  have h2 := expTransform_sum (Finset.univ : Finset ι).powerset β Fn hFc hFs w
  simp only [β, Fn] at h2
  rw [h2]
  set K := expTransform bumpProfile w * ∑ i ∈ Finset.range N, q i * w ^ i with hK
  have h3 : ∀ T : Finset ι, expTransform (Fn T) w =
      Complex.exp (((expFreq ℓ n T - A : ℝ) : ℂ) * w) * K := by
    intro T
    have := expTransform_sum (Finset.range N) q
      (fun i u ↦ iteratedDeriv i bumpProfile (u + (expFreq ℓ n T - A)))
      (fun i _ ↦ (continuous_iteratedDeriv_bumpProfile i).comp
        (continuous_id.add continuous_const))
      (fun i _ ↦ hasCompactSupport_iteratedDeriv_bumpProfile_add i _) w
    rw [this, hK, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [expTransform_comp_add, expTransform_iteratedDeriv contDiff_bumpProfile
      hasCompactSupport_bumpProfile]
    ring
  simp_rw [show ∀ T : Finset ι, expTransform (fun u ↦ ∑ i ∈ Finset.range N, q i *
      iteratedDeriv i bumpProfile (u + (expFreq ℓ n T - A))) w = expTransform (Fn T) w from
    fun T ↦ rfl, h3]
  rw [unimodularExpPoly_eq_sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  have he : Complex.exp (((expFreq ℓ n T - A : ℝ) : ℂ) * z₀) *
      Complex.exp (((expFreq ℓ n T - A : ℝ) : ℂ) * w) =
      Complex.exp (-((A : ℂ) * z)) * Complex.exp ((expFreq ℓ n T : ℂ) * z) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    simp only [w]
    push_cast
    ring
  calc expCoeff c T * Complex.exp (((expFreq ℓ n T - A : ℝ) : ℂ) * z₀) *
        (Complex.exp (((expFreq ℓ n T - A : ℝ) : ℂ) * w) * K)
      = expCoeff c T * (Complex.exp (((expFreq ℓ n T - A : ℝ) : ℂ) * z₀) *
          Complex.exp (((expFreq ℓ n T - A : ℝ) : ℂ) * w)) * K := by ring
    _ = _ := by rw [he]; ring

end Base


/-! ### The basis at one zero -/

section BaseExistence

variable {ι : Type*} [Fintype ι]

/-- Support in a compact interval gives compact support. -/
theorem hasCompactSupport_of_tsupport_subset_Icc {φ : ℝ → ℂ} {a b : ℝ}
    (h : tsupport φ ⊆ Icc a b) : HasCompactSupport φ :=
  IsCompact.of_isClosed_subset isCompact_Icc (isClosed_tsupport _) h

/-- One element of the Hermite basis at a zero `z₀`, without growth control. -/
theorem exists_hermiteBase {ℓ : ℝ} (hℓ : 0 < ℓ) (n : ι → ℤ) (c : ι → ℂ) (z₀ : ℂ) (m : ℕ)
    (hm : m < analyticOrderNatAt (unimodularExpPoly ℓ n c) z₀) :
    ∃ φ : ℝ → ℂ, ContDiff ℝ ∞ φ ∧ tsupport φ ⊆ Icc 0 (1 + 2 * expShift ℓ n) ∧
      (∀ z₁, z₁ ≠ z₀ → (analyticOrderNatAt (unimodularExpPoly ℓ n c) z₁ : ℕ∞) ≤
        analyticOrderAt (expTransform φ) z₁) ∧
      (analyticOrderNatAt (unimodularExpPoly ℓ n c) z₀ : ℕ∞) ≤
        analyticOrderAt (fun z ↦ expTransform φ z - (z - z₀) ^ m) z₀ := by
  set E := unimodularExpPoly ℓ n c with hE
  set N := analyticOrderNatAt E z₀ with hNdef
  have hEd : Differentiable ℂ E := differentiable_unimodularExpPoly ℓ n c
  have hEa : AnalyticAt ℂ E z₀ := hEd.analyticAt z₀
  have hEtop : analyticOrderAt E z₀ ≠ ⊤ := by
    intro h
    have : N = 0 := by simp [hNdef, analyticOrderNatAt, h]
    omega
  obtain ⟨H, hHa, hH0, hEH⟩ := (hEa.analyticOrderNatAt_eq_iff hEtop).mp rfl
  set ϑ := expTransform bumpProfile with hϑdef
  have hϑ : Differentiable ℂ ϑ :=
    expTransform_differentiable contDiff_bumpProfile.continuous hasCompactSupport_bumpProfile
  let g : ℂ → ℂ := fun z ↦ Complex.exp (-((expShift ℓ n : ℂ) * z)) * H z * ϑ (z - z₀)
  have hga : AnalyticAt ℂ g z₀ := by
    have h1 : AnalyticAt ℂ (fun z ↦ ϑ (z - z₀)) z₀ :=
      (hϑ.comp (differentiable_id.sub_const z₀)).analyticAt z₀
    have h2 : AnalyticAt ℂ (fun z ↦ Complex.exp (-((expShift ℓ n : ℂ) * z))) z₀ := by
      fun_prop
    exact (h2.mul hHa).mul h1
  have hg0 : g z₀ ≠ 0 := by
    simp only [g, sub_self]
    exact mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) hH0) expTransform_bumpProfile_zero
  obtain ⟨q, hq, -⟩ := exists_jetInverse hga hg0 hm
  set φ := hermiteProfile ℓ n c z₀ N q with hφ
  have hφs : tsupport φ ⊆ Icc 0 (1 + 2 * expShift ℓ n) :=
    tsupport_hermiteProfile hℓ.le n c z₀ N le_rfl q
  have hφc : ContDiff ℝ ∞ φ := contDiff_hermiteProfile ℓ n c z₀ N q
  set Φ := expTransform φ with hΦdef
  have hΦ : Differentiable ℂ Φ :=
    expTransform_differentiable hφc.continuous (hasCompactSupport_of_tsupport_subset_Icc hφs)
  let S : ℂ → ℂ := fun z ↦ ∑ i ∈ Finset.range N, q i * (z - z₀) ^ i
  have hid : ∀ z, (z - z₀) ^ N * Φ z =
      Complex.exp (-((expShift ℓ n : ℂ) * z)) * E z * (ϑ (z - z₀) * S z) :=
    hermiteProfile_transform hℓ.le n c z₀ N le_rfl q
  have hSa : ∀ z, AnalyticAt ℂ S z := fun z ↦ Finset.analyticAt_fun_sum _ fun i _ ↦ by fun_prop
  refine ⟨φ, hφc, hφs, ?_, ?_⟩
  · intro z₁ hz₁
    have hfun : (fun z ↦ (z - z₀) ^ N * Φ z) = fun z ↦
        (Complex.exp (-((expShift ℓ n : ℂ) * z)) * E z) * (ϑ (z - z₀) * S z) := funext hid
    have hK : AnalyticAt ℂ (fun z ↦ ϑ (z - z₀) * S z) z₁ :=
      ((hϑ.comp (differentiable_id.sub_const z₀)).analyticAt z₁).mul (hSa z₁)
    have hX : AnalyticAt ℂ (fun z ↦ Complex.exp (-((expShift ℓ n : ℂ) * z))) z₁ := by fun_prop
    have hXE : AnalyticAt ℂ (fun z ↦ Complex.exp (-((expShift ℓ n : ℂ) * z)) * E z) z₁ :=
      hX.mul (hEd.analyticAt z₁)
    have h1 := analyticOrderAt_fun_mul (f := fun z ↦ (z - z₀) ^ N) (g := Φ) (z₀ := z₁)
      (by fun_prop) (hΦ.analyticAt z₁)
    rw [hfun, analyticOrderAt_fun_mul (f := fun z ↦ Complex.exp (-((expShift ℓ n : ℂ) * z)) * E z)
      (g := fun z ↦ ϑ (z - z₀) * S z) hXE hK,
      analyticOrderAt_fun_mul (f := fun z ↦ Complex.exp (-((expShift ℓ n : ℂ) * z))) (g := E)
      hX (hEd.analyticAt z₁)] at h1
    have h0 : analyticOrderAt (fun z ↦ (z - z₀) ^ N) z₁ = 0 :=
      analyticOrderAt_eq_zero.mpr (Or.inr (pow_ne_zero _ (sub_ne_zero.mpr hz₁)))
    rw [h0, zero_add] at h1
    calc ((analyticOrderNatAt E z₁ : ℕ) : ℕ∞) ≤ analyticOrderAt E z₁ :=
          ENat.natCast_toNat_le_self _
      _ ≤ analyticOrderAt (fun z ↦ Complex.exp (-((expShift ℓ n : ℂ) * z))) z₁ +
            analyticOrderAt E z₁ := le_add_self
      _ ≤ _ := le_self_add
      _ = analyticOrderAt Φ z₁ := h1
  · have hev : Φ =ᶠ[𝓝 z₀] fun z ↦ g z * S z := by
      have hc1 : ContinuousAt Φ z₀ := hΦ.continuous.continuousAt
      have hc2 : ContinuousAt (fun z ↦ g z * S z) z₀ := (hga.mul (hSa z₀)).continuousAt
      refine (hc1.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE hc2).mp ?_
      filter_upwards [self_mem_nhdsWithin, hEH.filter_mono nhdsWithin_le_nhds] with z hz hEz
      have hz' : (z - z₀) ^ N ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hz)
      apply mul_left_cancel₀ hz'
      rw [hid z, hEz]
      simp only [smul_eq_mul, g]
      ring
    have hev' : (fun z ↦ Φ z - (z - z₀) ^ m) =ᶠ[𝓝 z₀]
        fun z ↦ g z * S z - (z - z₀) ^ m := by
      filter_upwards [hev] with z hz
      rw [hz]
    rw [analyticOrderAt_congr hev']
    exact hq

end BaseExistence

/-! ### Transport along the period and the main theorem -/

section Main

variable {ι : Type*} [Fintype ι]

/-- The analytic order is invariant under translation. -/
theorem analyticOrderAt_comp_add_const {f : ℂ → ℂ} (hf : Differentiable ℂ f) (a z : ℂ) :
    analyticOrderAt (fun w ↦ f (w + a)) z = analyticOrderAt f (z + a) := by
  have hf1 : AnalyticAt ℂ f (z + a) := hf.analyticAt _
  have hf2 : AnalyticAt ℂ (fun w ↦ f (w + a)) z :=
    (hf.comp (differentiable_id.add_const a)).analyticAt z
  have h := meromorphicOrderAt_fun_comp_add_const_eq_meromorphicOrderAt (f := f) (c := a)
    (x := z)
  rw [hf2.meromorphicOrderAt_eq, hf1.meromorphicOrderAt_eq] at h
  generalize analyticOrderAt (fun w ↦ f (w + a)) z = A at h ⊢
  generalize analyticOrderAt f (z + a) = B at h ⊢
  induction A using ENat.recTopCoe <;> induction B using ENat.recTopCoe <;> simp_all

/-- The derivatives of `u ↦ exp(s u)` on the real line. -/
theorem iteratedDeriv_cexp_mul_ofReal (s : ℂ) (t : ℕ) :
    iteratedDeriv t (fun u : ℝ ↦ Complex.exp (s * u)) =
      fun u : ℝ ↦ s ^ t * Complex.exp (s * (u : ℂ)) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [iteratedDeriv_succ, ih]
    funext u
    have h : HasDerivAt (fun u : ℝ ↦ Complex.exp (s * u)) (s * Complex.exp (s * u)) u := by
      have := (((hasDerivAt_id u).ofReal_comp).const_mul s).cexp
      simpa [mul_comm] using this
    rw [deriv_const_mul _ h.differentiableAt, h.deriv]
    ring

/-- In one period strip, the exponential polynomial has finitely many zeros. -/
theorem finite_zeros_strip {ℓ : ℝ} (hℓ : 0 < ℓ) {n : ι → ℤ} (hn : ∀ v, n v ≠ 0) {c : ι → ℂ}
    (hc : ∀ v, ‖c v‖ = 1) :
    {w : ℂ | 0 ≤ w.im ∧ w.im < 2 * Real.pi / ℓ ∧ unimodularExpPoly ℓ n c w = 0}.Finite := by
  have hc0 : ∀ v, c v ≠ 0 := fun v h ↦ by simpa [h] using hc v
  let L : ι → ℂ := fun v ↦ Complex.log (c v)⁻¹
  let f : ι → ℤ → ℂ := fun v K ↦ (L v + K * (2 * Real.pi * Complex.I)) / ((n v : ℂ) * ℓ)
  apply Set.Finite.subset (Set.finite_iUnion fun v ↦
    (Set.finite_Icc (-(|n v| + 1)) (|n v| + 1)).image (f v))
  rintro w ⟨hw0, hw1, hw⟩
  obtain ⟨v, -, hv⟩ := Finset.prod_eq_zero_iff.mp hw
  have h1 : Complex.exp ((n v : ℂ) * ℓ * w) = (c v)⁻¹ := by
    have : c v * Complex.exp ((n v : ℂ) * ℓ * w) = 1 := (sub_eq_zero.mp hv).symm
    exact eq_inv_of_mul_eq_one_right this
  have h2 : Complex.exp ((n v : ℂ) * ℓ * w) = Complex.exp (L v) := by
    rw [h1, Complex.exp_log (inv_ne_zero (hc0 v))]
  obtain ⟨K, hK⟩ := Complex.exp_eq_exp_iff_exists_int.mp h2
  have hnv : (n v : ℝ) ≠ 0 := by exact_mod_cast hn v
  have hnℓ : ((n v : ℂ) * ℓ) ≠ 0 := by
    have : (ℓ : ℂ) ≠ 0 := by exact_mod_cast hℓ.ne'
    exact mul_ne_zero (by exact_mod_cast hn v) this
  refine Set.mem_iUnion.mpr ⟨v, K, ?_, ?_⟩
  · have him := congrArg Complex.im hK
    simp only [Complex.mul_im, Complex.intCast_re, Complex.ofReal_re, Complex.intCast_im,
      Complex.ofReal_im, mul_zero, zero_mul, add_zero, Complex.add_im, Complex.mul_re,
      Complex.I_re, Complex.I_im, mul_one, sub_zero, Complex.re_ofNat,
      Complex.im_ofNat] at him
    have hL1 := Complex.neg_pi_lt_log_im ((c v)⁻¹)
    have hL2 := Complex.log_im_le_pi ((c v)⁻¹)
    have hwb : |(n v : ℝ) * ℓ * w.im| ≤ 2 * Real.pi * |(n v : ℝ)| := by
      rw [abs_mul, abs_mul, abs_of_pos hℓ, abs_of_nonneg hw0]
      have : ℓ * w.im ≤ 2 * Real.pi := by
        have := (lt_div_iff₀ hℓ).mp hw1
        linarith
      nlinarith [abs_nonneg (n v : ℝ)]
    have hKb : 2 * Real.pi * |(K : ℝ)| ≤ 2 * Real.pi * (|(n v : ℝ)| + 1) := by
      have hK' : (K : ℝ) * (2 * Real.pi) = (n v : ℝ) * ℓ * w.im - (L v).im := by
        simp only [L] at him ⊢
        linarith
      have : |(K : ℝ) * (2 * Real.pi)| ≤ 2 * Real.pi * |(n v : ℝ)| + Real.pi := by
        rw [hK']
        refine (abs_sub _ _).trans ?_
        have : |(L v).im| ≤ Real.pi := abs_le.mpr ⟨by simp only [L]; linarith, hL2⟩
        linarith
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at this
      nlinarith [Real.pi_pos]
    have hKb' : |(K : ℝ)| ≤ |(n v : ℝ)| + 1 :=
      le_of_mul_le_mul_left hKb (by positivity)
    have hKz : |K| ≤ |n v| + 1 := by exact_mod_cast hKb'
    exact Set.mem_Icc.mpr (abs_le.mp hKz)
  · simp only [f]
    rw [← hK]
    exact mul_div_cancel_left₀ w hnℓ

/-- Paper: Example 1.8.1.1, p. 40, and (11.3.1.3), p. 494.
For an exponential polynomial with unimodular coefficients, every zero `z₀` and every order
`m` below its multiplicity carry a smooth function supported in one fixed interval `[0, R]`
whose transform is `(z - z₀)^m` to the order of `z₀` and vanishes to the full order at every
other zero. Every derivative of these functions grows at most polynomially in `z₀`.
Reconstruction: at a zero `z₀` of order `N`, take `e^{z₀ u}` times a combination, over the
terms `b_T e^{a_T z}` of the expanded product, of translates by `a_T` of
`Σ_i q_i Θ_{N-i}`, where `Θ_k` is the `k`-th antiderivative of a fixed bump. It vanishes
for `u < 0`. For large `u` the `Θ_k` are polynomials of degree below `N`, and they cancel
because the first `N` moments of the expansion vanish at `z₀`. Integrating by parts `N`
times gives `(z - z₀)^N Φ(z) = e^{-Az} E(z) θ̂(z - z₀) Σ q_i (z - z₀)^i`. The `q_i` come from
`exists_jetInverse`. Representatives of the zeros in one period strip are finitely many;
every other zero is reached by modulating with `e^{2πik u/ℓ}`, which costs a factor
`(1 + |z₀|)` per derivative. -/
theorem exists_hermiteBasis {ι : Type*} [Fintype ι] {ℓ : ℝ} (hℓ : 0 < ℓ) (n : ι → ℤ)
    (hn : ∀ v, n v ≠ 0) (c : ι → ℂ) (hc : ∀ v, ‖c v‖ = 1) :
    let E := unimodularExpPoly ℓ n c
    ∃ R > (0 : ℝ), ∃ φ : ℂ → ℕ → ℝ → ℂ,
      (∀ z m, ContDiff ℝ ∞ (φ z m) ∧ tsupport (φ z m) ⊆ Icc 0 R) ∧
      (∀ z₀ m, m < analyticOrderNatAt E z₀ → ∀ z₁, z₁ ≠ z₀ →
        (analyticOrderNatAt E z₁ : ℕ∞) ≤ analyticOrderAt (expTransform (φ z₀ m)) z₁) ∧
      (∀ z₀ m, m < analyticOrderNatAt E z₀ →
        (analyticOrderNatAt E z₀ : ℕ∞) ≤
          analyticOrderAt (fun z ↦ expTransform (φ z₀ m) z - (z - z₀) ^ m) z₀) ∧
      ∀ j : ℕ, ∃ (C : ℝ) (N : ℕ), ∀ z₀ m, m < analyticOrderNatAt E z₀ →
        ∀ u, ‖iteratedDeriv j (φ z₀ m) u‖ ≤ C * (1 + ‖z₀‖) ^ N := by
  intro E
  set A := expShift ℓ n with hAdef
  set per := 2 * Real.pi / ℓ with hperdef
  have hper : 0 < per := by positivity
  have hA0 : 0 ≤ A := by
    simp only [hAdef, expShift]
    exact mul_nonneg hℓ.le (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hEd : Differentiable ℂ E := differentiable_unimodularExpPoly ℓ n c
  have hperiod : ∀ (k : ℤ) (w : ℂ),
      analyticOrderNatAt E (w + ((per * k : ℝ) : ℂ) * Complex.I) = analyticOrderNatAt E w := by
    intro k w
    have hfun : (fun z ↦ E (z + ((per * k : ℝ) : ℂ) * Complex.I)) = E :=
      funext (unimodularExpPoly_add_period ℓ hℓ n c k)
    have h := analyticOrderAt_comp_add_const hEd (((per * k : ℝ) : ℂ) * Complex.I) w
    rw [hfun] at h
    simp only [analyticOrderNatAt, h]
  -- representatives in the period strip
  let kOf : ℂ → ℤ := fun z ↦ ⌊z.im / per⌋
  let sOf : ℂ → ℂ := fun z ↦ ((per * kOf z : ℝ) : ℂ) * Complex.I
  let rOf : ℂ → ℂ := fun z ↦ z - sOf z
  have hrs : ∀ z, rOf z + sOf z = z := fun z ↦ sub_add_cancel _ _
  have hord : ∀ z, analyticOrderNatAt E (rOf z) = analyticOrderNatAt E z := by
    intro z
    have := hperiod (kOf z) (rOf z)
    rw [hrs] at this
    exact this.symm
  have hsim : ∀ z, (sOf z).re = 0 := fun z ↦ by simp [sOf]
  have hrim : ∀ z, 0 ≤ (rOf z).im ∧ (rOf z).im < per := by
    intro z
    have h1 := Int.floor_le (z.im / per)
    have h2 := Int.lt_floor_add_one (z.im / per)
    have e : (rOf z).im = z.im - per * kOf z := by simp [rOf, sOf]
    rw [e]
    constructor
    · have := (le_div_iff₀ hper).mp h1
      simp only [kOf]
      linarith
    · have := (div_lt_iff₀ hper).mp h2
      simp only [kOf]
      linarith
  have hsnorm : ∀ z, ‖sOf z‖ ≤ ‖z‖ + per := by
    intro z
    have h1 := Int.floor_le (z.im / per)
    have h2 := Int.lt_floor_add_one (z.im / per)
    have hn' : ‖sOf z‖ = |per * kOf z| := by
      simp [sOf, Complex.norm_real, Real.norm_eq_abs]
    rw [hn']
    have him := Complex.abs_im_le_norm z
    have a1 := (le_div_iff₀ hper).mp h1
    have a2 := (div_lt_iff₀ hper).mp h2
    simp only [kOf] at *
    rw [abs_le]
    constructor <;> nlinarith [abs_le.mp (le_refl |z.im|), neg_abs_le z.im, le_abs_self z.im]
  -- the base functions
  have hbase_ex : ∀ (z : ℂ) (m : ℕ), m < analyticOrderNatAt E z →
      ∃ φ : ℝ → ℂ, ContDiff ℝ ∞ φ ∧ tsupport φ ⊆ Icc 0 (1 + 2 * A) ∧
        (∀ z₁, z₁ ≠ z → (analyticOrderNatAt E z₁ : ℕ∞) ≤ analyticOrderAt (expTransform φ) z₁) ∧
        (analyticOrderNatAt E z : ℕ∞) ≤
          analyticOrderAt (fun w ↦ expTransform φ w - (w - z) ^ m) z :=
    fun z m h ↦ exists_hermiteBase hℓ n c z m h
  choose! base hbase using hbase_ex
  let φ : ℂ → ℕ → ℝ → ℂ := fun z m ↦
    if m < analyticOrderNatAt E z then fun u : ℝ ↦ Complex.exp (sOf z * (u : ℂ)) * base (rOf z) m u
    else fun _ ↦ 0
  have hφ : ∀ z m, m < analyticOrderNatAt E z →
      φ z m = fun u : ℝ ↦ Complex.exp (sOf z * (u : ℂ)) * base (rOf z) m u := by
    intro z m h
    simp only [φ, h, ↓reduceIte]
  have hbase' : ∀ z m, m < analyticOrderNatAt E z → _ := fun z m h ↦
    hbase (rOf z) m (by rw [hord]; exact h)
  have hΦb : ∀ z m, m < analyticOrderNatAt E z →
      Differentiable ℂ (expTransform (base (rOf z) m)) := by
    intro z m h
    obtain ⟨h1, h2, -, -⟩ := hbase' z m h
    exact expTransform_differentiable h1.continuous (hasCompactSupport_of_tsupport_subset_Icc h2)
  have htr : ∀ z m, m < analyticOrderNatAt E z →
      expTransform (φ z m) = fun w ↦ expTransform (base (rOf z) m) (w + -sOf z) := by
    intro z m h
    rw [hφ z m h]
    funext w
    rw [expTransform_cexp_mul, sub_eq_add_neg]
  refine ⟨1 + 2 * A, by linarith, φ, ?_, ?_, ?_, ?_⟩
  · intro z m
    by_cases h : m < analyticOrderNatAt E z
    · obtain ⟨h1, h2, -, -⟩ := hbase' z m h
      rw [hφ z m h]
      exact ⟨(contDiff_cexp_mul_ofReal _).mul h1, tsupport_mul_subset_right.trans h2⟩
    · simp only [φ, h, ↓reduceIte]
      refine ⟨contDiff_const, ?_⟩
      rw [show (fun _ : ℝ ↦ (0 : ℂ)) = 0 from rfl, tsupport_zero]
      exact empty_subset _
  · intro z₀ m h z₁ hz₁
    rw [htr z₀ m h, analyticOrderAt_comp_add_const (hΦb z₀ m h)]
    obtain ⟨-, -, h3, -⟩ := hbase' z₀ m h
    have hne : z₁ + -sOf z₀ ≠ rOf z₀ := by
      intro he
      apply hz₁
      have := congrArg (· + sOf z₀) he
      simp only [neg_add_cancel_right] at this
      rw [this, hrs]
    have := h3 _ hne
    have hp := hperiod (kOf z₀) (z₁ + -sOf z₀)
    rw [show z₁ + -sOf z₀ + ((per * kOf z₀ : ℝ) : ℂ) * Complex.I = z₁ by
      simp [sOf]] at hp
    rw [hp]
    exact this
  · intro z₀ m h
    obtain ⟨-, -, -, h4⟩ := hbase' z₀ m h
    have hfun : (fun z ↦ expTransform (φ z₀ m) z - (z - z₀) ^ m) =
        fun z ↦ expTransform (base (rOf z₀) m) (z + -sOf z₀) - (z + -sOf z₀ - rOf z₀) ^ m := by
      rw [htr z₀ m h]
      funext z
      congr 2
      simp only [rOf]
      ring
    have hFd : Differentiable ℂ
        (fun w ↦ expTransform (base (rOf z₀) m) w - (w - rOf z₀) ^ m) :=
      (hΦb z₀ m h).sub (by fun_prop)
    rw [hfun, analyticOrderAt_comp_add_const hFd]
    rw [show z₀ + -sOf z₀ = rOf z₀ by simp [rOf, sub_eq_add_neg]]
    rw [← hord]
    exact h4
  · intro j
    have hZ := finite_zeros_strip hℓ hn hc
    set Zf := hZ.toFinset
    have hb_ex : ∀ (i : ℕ) (w : ℂ) (m : ℕ), m < analyticOrderNatAt E w →
        ∃ M : ℝ, ∀ u, ‖iteratedDeriv i (base w m) u‖ ≤ M := by
      intro i w m h
      obtain ⟨hs, ht, -, -⟩ := hbase w m h
      exact (hs.continuous_iteratedDeriv i (by exact_mod_cast le_top)).bounded_above_of_compact_support
        (hasCompactSupport_iteratedDeriv (hasCompactSupport_of_tsupport_subset_Icc ht) i)
    choose! Mb hMb using hb_ex
    let Mi : ℕ → ℝ := fun i ↦ ∑ w ∈ Zf, ∑ m ∈ Finset.range (analyticOrderNatAt E w), |Mb i w m|
    let Mt : ℝ := ∑ i ∈ Finset.range (j + 1), Mi i
    have hMi0 : ∀ i, 0 ≤ Mi i := fun i ↦
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hMt0 : 0 ≤ Mt := Finset.sum_nonneg fun i _ ↦ hMi0 i
    refine ⟨2 ^ j * (1 + per) ^ j * Mt, j, fun z₀ m hm u ↦ ?_⟩
    set r := rOf z₀
    set s := sOf z₀
    have hmr : m < analyticOrderNatAt E r := by rw [hord]; exact hm
    have hrZ : r ∈ Zf := by
      rw [Set.Finite.mem_toFinset]
      refine ⟨(hrim z₀).1, (hrim z₀).2, ?_⟩
      have hE0 : E r = 0 := apply_eq_zero_of_analyticOrderNatAt_ne_zero (by omega)
      exact hE0
    have hderiv_le : ∀ i ≤ j, ∀ u, ‖iteratedDeriv i (base r m) u‖ ≤ Mt := by
      intro i hi u
      refine (hMb i r m hmr u).trans ((le_abs_self _).trans ?_)
      have h1 : |Mb i r m| ≤ ∑ m' ∈ Finset.range (analyticOrderNatAt E r), |Mb i r m'| :=
        Finset.single_le_sum (f := fun m' ↦ |Mb i r m'|) (fun _ _ ↦ abs_nonneg _)
          (Finset.mem_range.mpr hmr)
      have h2 : ∑ m' ∈ Finset.range (analyticOrderNatAt E r), |Mb i r m'| ≤ Mi i :=
        Finset.single_le_sum (f := fun w ↦ ∑ m' ∈ Finset.range (analyticOrderNatAt E w),
          |Mb i w m'|) (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hrZ
      have h3 : Mi i ≤ Mt := Finset.single_le_sum (f := Mi) (fun i _ ↦ hMi0 i)
        (Finset.mem_range.mpr (by omega))
      linarith
    obtain ⟨hbs, -, -, -⟩ := hbase' z₀ m hm
    rw [hφ z₀ m hm, iteratedDeriv_fun_mul ((contDiff_cexp_mul_ofReal s).contDiffAt.of_le
      (by exact_mod_cast le_top)) (hbs.contDiffAt.of_le (by exact_mod_cast le_top))]
    set B := (1 + per) * (1 + ‖z₀‖) with hB
    have hB1 : 1 ≤ B := by
      rw [hB]; nlinarith [norm_nonneg z₀]
    have hsB : ‖s‖ ≤ B := by
      have := hsnorm z₀
      rw [hB]; nlinarith [norm_nonneg z₀]
    have hexp : ∀ t u, ‖iteratedDeriv t (fun u : ℝ ↦ Complex.exp (s * u)) u‖ ≤ B ^ j ∨ j < t := by
      intro t u
      by_cases ht : t ≤ j
      · left
        rw [iteratedDeriv_cexp_mul_ofReal, norm_mul, norm_pow, Complex.norm_exp]
        have hre : (s * (u : ℂ)).re = 0 := by simp [Complex.mul_re, hsim z₀, s]
        rw [hre, Real.exp_zero, mul_one]
        exact (pow_le_pow_left₀ (norm_nonneg _) hsB t).trans (pow_le_pow_right₀ hB1 ht)
      · right; omega
    calc ‖∑ t ∈ Finset.range (j + 1), (j.choose t : ℂ) *
          iteratedDeriv t (fun u : ℝ ↦ Complex.exp (s * u)) u *
            iteratedDeriv (j - t) (base r m) u‖
        ≤ ∑ t ∈ Finset.range (j + 1), (j.choose t : ℝ) * B ^ j * Mt := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t ht ↦ ?_)
          have ht' : t ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
          rw [norm_mul, norm_mul, Complex.norm_natCast]
          have h1 := (hexp t u).resolve_right (by omega)
          have h2 := hderiv_le (j - t) (Nat.sub_le _ _) u
          have : (0 : ℝ) ≤ j.choose t := Nat.cast_nonneg _
          gcongr
      _ = (2 : ℝ) ^ j * B ^ j * Mt := by
          rw [← Finset.sum_mul, ← Finset.sum_mul]
          congr 2
          exact_mod_cast Nat.sum_range_choose j
      _ = 2 ^ j * (1 + per) ^ j * Mt * (1 + ‖z₀‖) ^ j := by
          rw [hB, mul_pow]; ring

end Main

end RiemannMasullo.ExpPolyInterpolation
