module

public import Mathlib.NumberTheory.LSeries.Nonvanishing
public import Mathlib.Analysis.Analytic.Order
import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Analysis.Complex.Convex
import RiemannMasullo.ForMathlib.Analysis.Complex.BlaschkeFactorization

/-!
# Displacement of zeros of a nonprincipal Dirichlet L-function

For a nonprincipal character modulo `q`, Abel summation bounds `L(s)/s` by
`B / s.re` on the open right half-plane whenever `B` bounds the absolute
values of the partial character sums. Periodicity gives the elementary choice
`B = q/2`. In the half-plane to the right of the critical line, removing any
finite set of zeros gives a product estimate at any nonzero value of the
L-function. Taking logarithms bounds the sum of the displacements of all
such zeros with their analytic multiplicities.
-/

open Set Filter Function MeasureTheory Metric
open scoped Topology BigOperators Asymptotics ComplexConjugate

public noncomputable section
namespace RiemannMasullo

private theorem dirichletZero_partial_sum_eq_sum_range {q : ℕ}
    (χ : DirichletCharacter ℂ q) (n : ℕ) :
    (∑ j ∈ Finset.Icc 1 n, χ (j : ZMod q)) =
      ∑ j ∈ Finset.range n, χ ((j : ZMod q) + 1) := by
  rw [← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
  simp [add_comm]

/-- The partial sums of a nonprincipal Dirichlet character have period its modulus. -/
theorem dirichletCharacter_partialSum_periodic {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    Periodic (fun n : ℕ ↦ ∑ j ∈ Finset.Icc 1 n, χ (j : ZMod q)) q := by
  let a (j : ℕ) := χ ((j : ZMod q) + 1)
  have hq : ∑ i ∈ Finset.range q, a i = 0 := by
    rw [show (∑ i ∈ Finset.range q, a i) = ∑ i : Fin q, a i from (Fin.sum_univ_eq_sum_range a q).symm]
    have hh (i : Fin q) : a i = χ (ZMod.finEquiv q i + 1) := by
      have he : ((ZMod.finEquiv q i).val : ℕ) = i.val := by
        cases q with
        | zero => exact (NeZero.ne 0 rfl).elim
        | succ q => rfl
      rw [← ZMod.natCast_zmod_val (ZMod.finEquiv q i), he]
    simp only [hh]
    exact ((ZMod.finEquiv q).toEquiv.sum_comp (fun x ↦ χ (x + 1))).trans
      ((Equiv.sum_comp (Equiv.addRight (1 : ZMod q)) (fun z ↦ χ z)).trans (χ.sum_eq_zero_of_ne_one hχ))
  intro n
  simp only [dirichletZero_partial_sum_eq_sum_range]
  change (∑ i ∈ Finset.range (n + q), a i) = ∑ i ∈ Finset.range n, a i
  rw [add_comm n q, Finset.sum_range_add, hq, zero_add]
  simp [a]

private theorem dirichletZero_partial_sum_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (n : ℕ) :
    ‖∑ j ∈ Finset.Icc 1 n, χ (j : ZMod q)‖ ≤ (q : ℝ) / 2 := by
  let a (j : ℕ) := χ ((j : ZMod q) + 1)
  let S (n : ℕ) := ∑ j ∈ Finset.range n, a j
  have hs (t : ℕ) : ∑ j ∈ Finset.Icc 1 t, χ (j : ZMod q) = S t :=
    dirichletZero_partial_sum_eq_sum_range χ t
  have hper : Periodic S q := fun t ↦ by
    rw [← hs (t + q), ← hs t]
    exact dirichletCharacter_partialSum_periodic χ hχ t
  have hq : S q = 0 := by simpa [S] using hper 0
  let r := n % q
  have hr : r < q := Nat.mod_lt _ (NeZero.pos q)
  have hSr : S n = S r := by
    have h := (hper.nat_mul (n / q)) r
    change S (r + n / q * q) = S r at h
    rwa [show r + n / q * q = n by rw [Nat.mul_comm (n / q) q]; exact Nat.mod_add_div n q] at h
  have hbd (t l : ℕ) : ‖∑ j ∈ Finset.range l, a (t + j)‖ ≤ (l : ℝ) := by
    exact (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun i _ ↦ χ.norm_le_one _)).trans_eq (by simp))
  have hleft : ‖S r‖ ≤ (r : ℝ) := by simpa [S] using hbd 0 r
  have hright : ‖S r‖ ≤ ((q - r : ℕ) : ℝ) := by
    have hsum : S r + ∑ j ∈ Finset.range (q - r), a (r + j) = 0 := by
      rw [← hq]
      change _ = ∑ j ∈ Finset.range q, a j
      conv_rhs => rw [← Nat.add_sub_of_le hr.le, Finset.sum_range_add]
    rw [eq_neg_of_add_eq_zero_left hsum, norm_neg]
    exact hbd _ _
  rw [hs n, hSr]
  rw [Nat.cast_sub hr.le] at hright
  linarith

private theorem dirichletZero_mellin_summatory_eq_integral {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (s : ℂ) :
    mellin (fun x : ℝ ↦ ∑ j ∈ Finset.Icc 1 ⌊x⌋₊, χ (j : ZMod q)) (-s) =
      ∫ x in Ioi (1 : ℝ), (∑ j ∈ Finset.Icc 1 ⌊x⌋₊, χ (j : ZMod q)) *
        (x : ℂ) ^ (-(s + 1)) := by
  let P (n : ℕ) := ∑ j ∈ Finset.Icc 1 n, χ (j : ZMod q)
  have he (x : ℝ) : (x : ℂ) ^ (-s - 1) • P ⌊x⌋₊ =
      (Ici 1).indicator (fun y : ℝ ↦ P ⌊y⌋₊ * (y : ℂ) ^ (-(s + 1))) x := by
    by_cases hx : x ∈ Ici (1 : ℝ)
    · simp only [indicator_of_mem hx, smul_eq_mul]
      rw [show -s - 1 = -(s + 1) by ring, mul_comm]
    · have hfloor : ⌊x⌋₊ = 0 := Nat.floor_eq_zero.mpr (lt_of_not_ge hx)
      simp [indicator_of_notMem hx, hfloor, P]
  change (∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (-s - 1) • P ⌊x⌋₊) = _
  simp only [he, integral_indicator measurableSet_Ici]
  rw [Measure.restrict_restrict_of_subset
    (show Ici (1 : ℝ) ⊆ Ioi 0 from fun _ hx ↦ zero_lt_one.trans_le hx)]
  exact integral_Ici_eq_integral_Ioi

private theorem dirichletZero_abel_mellin {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) {B : ℝ}
    (hB : ∀ n : ℕ, ‖∑ j ∈ Finset.Icc 1 n, χ (j : ZMod q)‖ ≤ B)
    {s : ℂ} (hs : 0 < s.re) : HasMellin (fun x : ℝ ↦ ∑ j ∈ Finset.Icc 1 ⌊x⌋₊, χ (j : ZMod q)) (-s)
      (χ.LFunction s / s) := by
  let P (n : ℕ) := ∑ j ∈ Finset.Icc 1 n, χ (j : ZMod q)
  let A : ℝ → ℂ := fun x ↦ P ⌊x⌋₊
  have hbd (x : ℝ) : ‖A x‖ ≤ B := hB _
  have hmeas : Measurable A := (measurable_of_countable P).comp measurable_id.nat_floor
  have hloc : LocallyIntegrableOn A (Ioi 0) :=
    (locallyIntegrableOn_const B).mono hmeas.aestronglyMeasurable
      (ae_of_all _ fun x ↦ (hbd x).trans (Real.le_norm_self _))
  have htop : A =O[atTop] (fun t : ℝ ↦ t ^ (-(0 : ℝ))) := by
    exact Asymptotics.isBigO_iff.mpr ⟨B, Eventually.of_forall fun x ↦ by simpa using hbd x⟩
  have hbot (b : ℝ) : A =O[𝓝[>] 0] (fun t : ℝ ↦ t ^ (-b)) := by
    apply Asymptotics.isBigO_iff.mpr
    refine ⟨0, ?_⟩
    filter_upwards [(eventually_lt_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds] with x hx
    simp [A, P, Nat.floor_eq_zero.mpr hx]
  let G (z : ℂ) := z * mellin A (-z)
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hGa : AnalyticOnNhd ℂ G {z : ℂ | 0 < z.re} := by
    apply DifferentiableOn.analyticOnNhd _ hopen
    intro z hz
    have hM := mellin_differentiableAt_of_isBigO_rpow hloc htop (by simpa using hz : (-z).re < 0)
      (hbot ((-z).re - 1)) (by linarith)
    exact (differentiableAt_id.fun_mul (hM.comp z differentiableAt_id.neg)).differentiableWithinAt
  have hO : (fun n : ℕ ↦ P n) =O[atTop] fun n ↦ (n : ℝ) ^ (0 : ℝ) := by
    exact Asymptotics.isBigO_iff.mpr ⟨B, Eventually.of_forall fun n ↦ by simpa using hB n⟩
  have hEq : χ.LFunction =ᶠ[𝓝 (2 : ℂ)] G := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by norm_num : (2 : ℂ) ∈ {z : ℂ | 1 < z.re})] with z hz
    change 1 < z.re at hz
    rw [χ.LFunction_eq_LSeries hz, LSeries_eq_mul_integral _ le_rfl (by linarith : 0 < z.re)
      (ZMod.LSeriesSummable_of_one_lt_re χ hz) hO]
    exact congrArg (z * ·) (dirichletZero_mellin_summatory_eq_integral χ z).symm
  have hLa : AnalyticOnNhd ℂ χ.LFunction {z : ℂ | 0 < z.re} :=
    fun z _ ↦ (DirichletCharacter.differentiable_LFunction hχ).analyticAt z
  have hall := hLa.eqOn_of_preconnected_of_eventuallyEq
    hGa (convex_halfSpace_re_gt 0).isPreconnected (by norm_num : (2 : ℂ) ∈ {z : ℂ | 0 < z.re}) hEq
  have hz : s ≠ 0 := fun e ↦ by simp [e] at hs
  refine ⟨mellinConvergent_of_isBigO_rpow hloc htop (by simpa using hs)
    (hbot ((-s).re - 1)) (by linarith), ?_⟩
  rw [hall hs, show G s / s = mellin A (-s) by dsimp [G]; field_simp]

/-- The order-zero rational dilation column of a Dirichlet character. -/
def dirichletFloorSum {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (a x : ℝ) : ℂ :=
  ∑ j ∈ Finset.Icc 1 ⌊a / x⌋₊, χ (j : ZMod q)

/-- An order-zero column vanishes above its dilation scale. -/
theorem dirichletFloorSum_eq_zero_of_lt {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {a x : ℝ} (ha : 0 < a) (hax : a < x) :
    dirichletFloorSum χ a x = 0 := by
  have hx : a / x < 1 := (div_lt_one (ha.trans hax)).mpr hax
  simp [dirichletFloorSum, Nat.floor_eq_zero.mpr hx]

/-- In the nonnegative reciprocal coordinate, a column of natural scale has the modulus
as a period. This is the periodic tail used in the order-zero rational grid. -/
theorem dirichletFloorSum_reciprocal_add_period {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (j : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    dirichletFloorSum χ j (y + q)⁻¹ = dirichletFloorSum χ j y⁻¹ := by
  simp only [dirichletFloorSum, div_inv_eq_mul]
  rw [mul_add, ← Nat.cast_mul,
    Nat.floor_add_natCast (mul_nonneg (Nat.cast_nonneg j) hy)]
  exact ((dirichletCharacter_partialSum_periodic χ hχ).nat_mul j) ⌊(j : ℝ) * y⌋₊

/-- The summatory column at positive scale for a nonprincipal Dirichlet character
has Mellin transform `a ^ s * (L(s, χ) / s)` on the open right half-plane.
For Theorem 12.5.1.1, pp. 519–520, this identifies the character counts in the
order-zero rational grid with their Mellin multiplier. -/
theorem dirichletFloorSum_hasMellin {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) {a : ℝ} (ha : 0 < a) {s : ℂ} (hs : 0 < s.re) :
    HasMellin (dirichletFloorSum χ a) s
      ((a : ℂ) ^ s * (χ.LFunction s / s)) := by
  let P (x : ℝ) := ∑ j ∈ Finset.Icc 1 ⌊x⌋₊, χ (j : ZMod q)
  obtain ⟨hc, hM⟩ := dirichletZero_abel_mellin χ hχ (dirichletZero_partial_sum_bound χ hχ) hs
  have hinv : MellinConvergent (fun x : ℝ ↦ P x⁻¹) s := by
    have he := MellinConvergent.comp_rpow (f := P) (s := s) (a := -1) (by norm_num)
    simpa only [Real.rpow_neg_one, Complex.ofReal_neg, Complex.ofReal_one, div_neg, div_one]
      using he.mpr (by simpa only [Complex.ofReal_neg, Complex.ofReal_one, div_neg, div_one, P]
        using hc)
  have hfun : (fun x : ℝ ↦ P (a / x)) = fun x ↦ P (a * x⁻¹) := by
    funext x
    rw [div_eq_mul_inv]
  change HasMellin (fun x : ℝ ↦ P (a / x)) s _
  rw [hfun]
  refine ⟨?_, ?_⟩
  · have h := (MellinConvergent.comp_mul_left (f := fun x : ℝ ↦ P x⁻¹)
      (s := s) (a := a⁻¹) (inv_pos.mpr ha)).mpr hinv
    simpa only [mul_inv, inv_inv, mul_comm] using h
  · let Q (x : ℝ) := P (a * x)
    change mellin (fun x : ℝ ↦ Q x⁻¹) s = _
    rw [mellin_comp_inv, mellin_comp_mul_left P (-s) ha, neg_neg, hM, smul_eq_mul]

/-- The Mellin transform of a finite row of nonprincipal character columns at positive
scales factors through the Dirichlet L-function. -/
theorem dirichletFloorGrid_hasMellin {ι : Type*} {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (S : Finset ι) (a : ι → ℝ) (c : ι → ℂ) (hpos : ∀ j ∈ S, 0 < a j)
    {s : ℂ} (hs : 0 < s.re) :
    HasMellin (fun x : ℝ ↦ ∑ j ∈ S, c j * dirichletFloorSum χ (a j) x) s
      ((∑ j ∈ S, c j * (a j : ℂ) ^ s) * (χ.LFunction s / s)) := by
  have hc (j : ι) (hj : j ∈ S) :
      HasMellin (fun x : ℝ ↦ c j * dirichletFloorSum χ (a j) x) s
        ((c j * (a j : ℂ) ^ s) * (χ.LFunction s / s)) := by
    have h := dirichletFloorSum_hasMellin χ hχ (hpos j hj) hs
    simpa only [smul_eq_mul, h.2, mul_assoc] using
      hasMellin_const_smul h.1 (c j)
  refine ⟨?_, ?_⟩
  · simpa only [MellinConvergent, IntegrableOn, Finset.smul_sum] using
      integrable_finsetSum S (fun j hj ↦ (hc j hj).1)
  · simp only [mellin, Finset.smul_sum]
    rw [integral_finsetSum S (fun j hj ↦ (hc j hj).1), Finset.sum_mul]
    exact Finset.sum_congr rfl fun j hj ↦ (hc j hj).2

/-- The Mellin transform of a nonprincipal floor row at positive scales vanishes to at least
the order of its Dirichlet L-function on the open right half-plane. This gives the null moments for the
order-zero comparison for Theorem 12.5.1.1, pp. 519–520. -/
theorem dirichletFloorGrid_analyticOrderAt_ge {ι : Type*} {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (S : Finset ι) (a : ι → ℝ) (c : ι → ℂ)
    (hpos : ∀ j ∈ S, 0 < a j) {ρ : ℂ} (hρ : 0 < ρ.re) :
    analyticOrderAt χ.LFunction ρ ≤
      analyticOrderAt (mellin (fun x : ℝ ↦ ∑ j ∈ S, c j * dirichletFloorSum χ (a j) x)) ρ := by
  let P (s : ℂ) : ℂ := ∑ j ∈ S, c j * (a j : ℂ) ^ s
  have hP : AnalyticAt ℂ P ρ := by
    apply S.analyticAt_fun_sum
    intro j hj
    exact ((differentiable_id.const_cpow (.inl (Complex.ofReal_ne_zero.mpr (hpos j hj).ne'))).const_mul
      (c j)).analyticAt ρ
  have he : mellin (fun x : ℝ ↦ ∑ j ∈ S, c j * dirichletFloorSum χ (a j) x) =ᶠ[𝓝 ρ]
      (fun s ↦ χ.LFunction s * (s⁻¹ * P s)) := by
    have hopen : IsOpen {s : ℂ | (0 : ℝ) < s.re} :=
      isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds hρ] with s hs
    exact (dirichletFloorGrid_hasMellin χ hχ S a c hpos hs).2.trans (by
      dsimp [P]
      ring)
  have hρ₀ : ρ ≠ 0 := fun e ↦ by simp [e] at hρ
  have hL : AnalyticAt ℂ χ.LFunction ρ :=
    (DirichletCharacter.differentiable_LFunction hχ).analyticAt ρ
  have hunit : AnalyticAt ℂ (fun s : ℂ ↦ s⁻¹ * P s) ρ := (analyticAt_id.inv hρ₀).fun_mul hP
  rw [analyticOrderAt_congr he, analyticOrderAt_fun_mul hL hunit]
  exact le_self_add

private theorem dirichletZero_abel_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) {B : ℝ}
    (hB : ∀ n : ℕ, ‖∑ j ∈ Finset.Icc 1 n, χ (j : ZMod q)‖ ≤ B)
    {s : ℂ} (hs : 0 < s.re) : ‖χ.LFunction s / s‖ ≤ B / s.re := by
  let P (n : ℕ) := ∑ j ∈ Finset.Icc 1 n, χ (j : ZMod q)
  have hm := (dirichletZero_abel_mellin χ hχ hB hs).2
  rw [← hm, dirichletZero_mellin_summatory_eq_integral]
  have hi := integrableOn_Ioi_rpow_of_lt (by linarith : -(s.re + 1) < -1) zero_lt_one
  calc
    _ ≤ ∫ x in Ioi (1 : ℝ), ‖P ⌊x⌋₊ * (x : ℂ) ^ (-(s + 1))‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ x in Ioi (1 : ℝ), B * x ^ (-(s.re + 1)) := by
      have h (x : ℝ) (hx : x ∈ Ioi (1 : ℝ)) :
          ‖P ⌊x⌋₊ * (x : ℂ) ^ (-(s + 1))‖ ≤ B * x ^ (-(s.re + 1)) := by
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (lt_trans zero_lt_one hx)]
        simp only [Complex.neg_re, Complex.add_re, Complex.one_re]
        exact mul_le_mul_of_nonneg_right (hB _) (Real.rpow_nonneg (by linarith [show 1 < x from hx]) _)
      apply setIntegral_mono_on _ (hi.const_mul B) measurableSet_Ioi h
      have hmP : Measurable (fun x : ℝ ↦ P ⌊x⌋₊) := (measurable_of_countable P).comp measurable_id.nat_floor
      have hmK : Measurable (fun x : ℝ ↦ (x : ℂ) ^ (-(s+1))) := by fun_prop
      apply (hi.const_mul B).mono' (hmP.mul hmK).norm.aestronglyMeasurable
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      simpa only [Pi.mul_apply, Real.norm_of_nonneg (norm_nonneg _)] using h x hx
    _ = _ := by
      rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith : -(s.re + 1) < -1) zero_lt_one]
      simp
      ring

private theorem dirichletZero_norm_sq_sub (c s : ℂ) :
    ‖s + conj c - 1‖ ^ 2 - ‖s - c‖ ^ 2 = (2 * s.re - 1) * (2 * c.re - 1) := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.add_re, Complex.conj_re,
    Complex.one_re, Complex.sub_im, Complex.add_im, Complex.conj_im, Complex.one_im]
  ring

private theorem dirichletZero_disk_chart (c : ℂ) (hc : 1 / 2 < c.re) :
    let a (s : ℂ) := (s - c) / (s + conj c - 1)
    let D (z : ℂ) := (c + conj c - 1) / (1 - z) - (conj c - 1)
    D 0 = c ∧ (∀ z ∈ ball (0 : ℂ) 1, 1/2 < (D z).re ∧ AnalyticAt ℂ D z ∧ deriv D z ≠ 0) ∧
      ∀ s : ℂ, 1/2 < s.re → ‖a s‖ < 1 ∧ D (a s) = s := by
  intro a D
  have hn : c + conj c - 1 ≠ 0 := by
    intro h
    have hh := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.add_re, Complex.conj_re, Complex.one_re, Complex.zero_re] at hh
    linarith
  refine ⟨by dsimp [D]; ring, ?_, ?_⟩
  · intro z hzb
    have hz := mem_ball_zero_iff.mp hzb
    have hnz : 1 - z ≠ 0 := sub_ne_zero.mpr fun h ↦ by simp [← h] at hz
    have hden : D z + conj c - 1 = (c + conj c - 1) / (1 - z) := by dsimp [D]; ring
    have hnum : D z - c = z * (D z + conj c - 1) := by
      rw [hden]; dsimp only [D]; field_simp; ring
    have hnd : 0 < ‖D z + conj c - 1‖ := norm_pos_iff.mpr (hden ▸ div_ne_zero hn hnz)
    have hlt : ‖D z - c‖ < ‖D z + conj c - 1‖ := by
      rw [hnum, norm_mul]; exact mul_lt_of_lt_one_left hnd hz
    have hpos : 0 < (2 * (D z).re - 1) * (2 * c.re - 1) := by
      rw [← dirichletZero_norm_sq_sub]
      exact sub_pos.mpr (pow_lt_pow_left₀ hlt (norm_nonneg _) (by decide))
    have hder := ((hasDerivAt_const z (c + conj c - 1)).div
      ((hasDerivAt_const z (1 : ℂ)).sub (hasDerivAt_id z)) hnz).sub_const (conj c - 1)
    refine ⟨by nlinarith [pos_of_mul_pos_left hpos (by linarith : 0 ≤ 2 * c.re - 1)], ?_, ?_⟩
    · dsimp only [D]; fun_prop (disch := assumption)
    · have hd : deriv D z = (c + conj c - 1) / (1 - z) ^ 2 := by
        simpa only [D, Pi.div_apply, Pi.sub_apply, id_eq, zero_mul, zero_sub, mul_neg, mul_one, neg_neg] using hder.deriv
      rw [hd]
      exact div_ne_zero hn (pow_ne_zero _ hnz)
  · intro s hs
    have hden : s + conj c - 1 ≠ 0 := by
      intro h
      have hh := congrArg Complex.re h
      simp only [Complex.sub_re, Complex.add_re, Complex.conj_re, Complex.one_re, Complex.zero_re] at hh
      linarith
    have ha : ‖a s‖ < 1 := by
      rw [show ‖a s‖ = ‖s - c‖ / ‖s + conj c - 1‖ from norm_div .., div_lt_one (norm_pos_iff.mpr hden)]
      nlinarith [dirichletZero_norm_sq_sub c s, mul_pos (by linarith : 0 < 2 * s.re - 1) (by linarith : 0 < 2 * c.re - 1),
        norm_nonneg (s + conj c - 1), norm_nonneg (s - c)]
    have he : 1 - a s = (c + conj c - 1) / (s + conj c - 1) := by dsimp [a]; field_simp; ring
    refine ⟨ha, ?_⟩
    dsimp only [D]
    rw [he]
    field_simp
    ring

/-- Every finite set of zeros to the right of the critical line bounds the normalized
L-value at an interior anchor. Each zero contributes its full analytic multiplicity. -/
theorem dirichletLFunction_finite_zero_product {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    {B : ℝ} (hB : ∀ n : ℕ, ‖∑ j ∈ Finset.Icc 1 n, χ (j : ZMod q)‖ ≤ B)
    (c : ℂ) (hc : 1 / 2 < c.re) (hv : χ.LFunction c ≠ 0)
    (S : Finset {ρ : ℂ // 1 / 2 < ρ.re ∧ χ.LFunction ρ = 0}) :
    ‖χ.LFunction c / c‖ ≤ (2 * B) * ∏ ρ ∈ S,
      (‖ρ.val - c‖ / ‖ρ.val + conj c - 1‖) ^ analyticOrderNatAt χ.LFunction ρ.val := by
  let Z := {ρ : ℂ // 1 / 2 < ρ.re ∧ χ.LFunction ρ = 0}
  let a (s : ℂ) := (s - c) / (s + conj c - 1)
  let D (z : ℂ) := (c + conj c - 1) / (1 - z) - (conj c - 1)
  have ⟨h0, hD, ha⟩ := dirichletZero_disk_chart c hc
  change D 0 = c at h0
  change ∀ z ∈ ball (0 : ℂ) 1, 1/2 < (D z).re ∧ AnalyticAt ℂ D z ∧ deriv D z ≠ 0 at hD
  change ∀ s : ℂ, 1/2 < s.re → ‖a s‖ < 1 ∧ D (a s) = s at ha
  let α (ρ : Z) := a ρ.val
  let m (ρ : Z) := analyticOrderNatAt χ.LFunction ρ.val
  have he (ρ : Z) : D (α ρ) = ρ.val := (ha _ ρ.property.1).2
  have hz (ρ : Z) : α ρ ≠ 0 := by
    intro h
    have heq : ρ.val = c := (he ρ).symm.trans ((congrArg D h).trans h0)
    exact hv (heq ▸ ρ.property.2)
  have hmem (ρ : Z) : ‖α ρ‖ < 1 := (ha _ ρ.property.1).1
  let G (z : ℂ) := χ.LFunction (D z) / D z
  have hn (z : ℂ) (h : z ∈ ball 0 1) : D z ≠ 0 := by
    intro h0
    have hu := (hD z h).1
    simp [h0] at hu
    linarith
  have hLa (s : ℂ) : AnalyticAt ℂ χ.LFunction s := (DirichletCharacter.differentiable_LFunction hχ).analyticAt s
  have hG : AnalyticOnNhd ℂ G (ball 0 1) := fun z h ↦
    ((hLa _).comp (hD z h).2.1).div (hD z h).2.1 (hn z h)
  have horder (ρ : Z) : (m ρ : ℕ∞) ≤ analyticOrderAt G (α ρ) := by
    let z := α ρ
    have hzb := mem_ball_zero_iff.mpr (hmem ρ)
    have hs := (hD _ hzb).2.1
    have hc' := analyticOrderAt_comp_of_deriv_ne_zero (f := χ.LFunction) hs (hD _ hzb).2.2
    have hunit := (hs.inv (hn _ hzb)).analyticOrderAt_eq_zero.mpr (inv_ne_zero (hn _ hzb))
    have hmul := analyticOrderAt_fun_mul ((hLa _).comp hs) (hs.inv (hn _ hzb))
    change (m ρ : ℕ∞) ≤ analyticOrderAt (fun t ↦ χ.LFunction (D t) / D t) z
    simp only [div_eq_mul_inv]
    change (m ρ : ℕ∞) ≤ analyticOrderAt (fun i ↦ (χ.LFunction ∘ D) i * D⁻¹ i) (α ρ)
    rw [hmul, hunit, add_zero, hc', he]
    exact ENat.natCast_toNat_le_self _
  have hgb (z : ℂ) (h : z ∈ ball (0 : ℂ) 1) : ‖G z‖ ≤ 2 * B := by
    have hr := (hD _ h).1
    have hB₀ := (norm_nonneg _).trans (hB 0)
    apply (dirichletZero_abel_bound χ hχ hB (by linarith : 0 < (D z).re)).trans
    rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg hB₀ (by linarith : 0 ≤ 2 * (D z).re - 1)]
  obtain ⟨N, -, hbN, hfac⟩ := Blaschke.exists_bounded_finite_blaschke_quotient α m S
    (fun i j hij ↦ Subtype.ext ((he i).symm.trans ((congrArg D hij).trans (he j)))) hz hmem
    G hG (fun ρ _ ↦ horder ρ) _ hgb
  have hbase := congrArg norm (hfac 0 (by simp))
  simp only [Blaschke.finiteProduct, norm_mul, norm_prod, norm_pow, Blaschke.normalizedFactor_apply,
    mul_zero, sub_zero, div_one, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)] at hbase
  calc
    ‖χ.LFunction c / c‖ = ‖G 0‖ := by simp only [G, h0]
    _ = (∏ i ∈ S, ‖α i‖ ^ m i) * ‖N 0‖ := hbase.symm
    _ ≤ (∏ i ∈ S, ‖α i‖ ^ m i) * (2 * B) := mul_le_mul_of_nonneg_left (hbN _ (by simp)) (by positivity)
    _ = _ := by simp only [α, a, m, norm_div]; ring

/-- For a nonprincipal character, the displacements of the zeros to the right of the critical
line, weighted by the half-plane kernel at any interior nonzero L-value, have bounded sum. -/
theorem dirichletLFunction_right_zero_displacement {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (c : ℂ) (hc : 1 / 2 < c.re) (hv : χ.LFunction c ≠ 0) :
    let Z := {ρ : ℂ // 1 / 2 < ρ.re ∧ χ.LFunction ρ = 0}
    let w (ρ : Z) := (analyticOrderNatAt χ.LFunction ρ.val : ℝ) *
      ((2 * ρ.val.re - 1) * (2 * c.re - 1) / ‖ρ.val + conj c - 1‖ ^ 2)
    Summable w ∧ ∑' ρ, w ρ ≤ 2 * Real.log ((q : ℝ) / ‖χ.LFunction c / c‖) := by
  intro Z w
  let b (ρ : Z) := ‖ρ.val - c‖ / ‖ρ.val + conj c - 1‖
  let m (ρ : Z) := analyticOrderNatAt χ.LFunction ρ.val
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have hc₀ : c ≠ 0 := fun e ↦ by norm_num [e] at hc
  have hv₀ : 0 < ‖χ.LFunction c / c‖ := norm_pos_iff.mpr (div_ne_zero hv hc₀)
  have hd (ρ : Z) : 0 < ‖ρ.val + conj c - 1‖ := by
    apply norm_pos_iff.mpr
    intro h
    have he := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.add_re, Complex.conj_re, Complex.one_re, Complex.zero_re] at he
    linarith [ρ.property.1]
  have hb (ρ : Z) : 0 < b ρ := by
    refine div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr ?_)) (hd ρ)
    intro e
    exact hv (e ▸ ρ.property.2)
  have hn (ρ : Z) : 0 ≤ w ρ := by
    dsimp only [w]
    exact mul_nonneg (Nat.cast_nonneg _) (div_nonneg
      (mul_nonneg (by linarith [ρ.property.1]) (by linarith)) (sq_nonneg _))
  have hweight (ρ : Z) : w ρ = (m ρ : ℝ) * (1 - b ρ ^ 2) := by
    dsimp only [w, m, b]
    rw [← dirichletZero_norm_sq_sub, div_pow, sub_div, div_self (pow_ne_zero _ (hd ρ).ne')]
  have hf (S : Finset Z) : ∑ ρ ∈ S, w ρ ≤ 2 * Real.log ((q : ℝ) / ‖χ.LFunction c / c‖) := by
    have hp := dirichletLFunction_finite_zero_product χ hχ (dirichletZero_partial_sum_bound χ hχ) c hc hv S
    change ‖χ.LFunction c / c‖ ≤ (2 * ((q : ℝ) / 2)) * ∏ ρ ∈ S, b ρ ^ m ρ at hp
    rw [show 2 * ((q : ℝ) / 2) = (q : ℝ) by ring] at hp
    have hpn (ρ : Z) (_ : ρ ∈ S) := pow_ne_zero (m ρ) (hb ρ).ne'
    have hlog := Real.log_le_log hv₀ hp
    rw [Real.log_mul hq.ne' (Finset.prod_ne_zero_iff.mpr hpn), Real.log_prod hpn] at hlog
    simp only [Real.log_pow] at hlog
    have hcomp : ∑ ρ ∈ S, w ρ ≤ ∑ ρ ∈ S, (-2) * ((m ρ : ℝ) * Real.log (b ρ)) := by
      apply Finset.sum_le_sum
      intro ρ _
      have h := Real.log_le_sub_one_of_pos (sq_pos_of_pos (hb ρ))
      rw [Real.log_pow, Nat.cast_ofNat] at h
      rw [hweight]
      calc
        _ ≤ (m ρ : ℝ) * (-(2 * Real.log (b ρ))) :=
          mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
        _ = _ := by ring
    rw [← Finset.mul_sum] at hcomp
    rw [Real.log_div hq.ne' hv₀.ne']
    linarith
  exact ⟨summable_of_sum_le hn hf, Real.tsum_le_of_sum_le hn hf⟩

/-- At the anchor `1`, Dirichlet nonvanishing gives the displacement bound unconditionally
for every nonprincipal character, including imprimitive characters. -/
theorem dirichletLFunction_right_zero_displacement_at_one {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    let Z := {ρ : ℂ // 1 / 2 < ρ.re ∧ χ.LFunction ρ = 0}
    let w (ρ : Z) := (analyticOrderNatAt χ.LFunction ρ.val : ℝ) * ((2 * ρ.val.re - 1) / ‖ρ.val‖ ^ 2)
    Summable w ∧ ∑' ρ, w ρ ≤ 2 * Real.log ((q : ℝ) / ‖χ.LFunction 1‖) := by
  simpa [show (2 : ℝ) - 1 = 1 by norm_num] using dirichletLFunction_right_zero_displacement χ hχ 1 (by norm_num) (DirichletCharacter.LFunction_apply_one_ne_zero hχ)

private theorem dirichletZero_norm_lower_bound_at_two {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {c : ℂ} (hc : c.re = 2) :
    1 / 4 ≤ ‖χ.LFunction c‖ := by
  let f := LSeries.term (fun n : ℕ ↦ χ (n : ZMod q)) c
  have hs : 1 < c.re := by linarith
  have hsum : HasSum f (χ.LFunction c) := by
    rw [χ.LFunction_eq_LSeries hs]
    exact (ZMod.LSeriesSummable_of_one_lt_re χ hs).hasSum
  have hterm (n : ℕ) (hn : 0 < n) : ‖f n‖ ≤ 1 / (n : ℝ)^2 := by
    rw [show ‖f n‖ = _ from LSeries.norm_term_eq _ _ _, ite_eq_right hn.ne', hc, Real.rpow_two]
    exact div_le_div_of_nonneg_right (χ.norm_le_one _) (sq_nonneg _)
  have htail (N : ℕ) :
      ‖∑ k ∈ Finset.range N, f (k+3)‖ ≤ 1/2 - 1/((N:ℝ)+2) := by
    induction N with
    | zero => norm_num
    | succ N ih =>
      rw [Finset.sum_range_succ, Nat.cast_succ]
      have hk := hterm (N+3) (by omega)
      push_cast at hk
      have ht : 1 / ((N:ℝ)+3)^2 ≤ 1/((N:ℝ)+2) - 1/((N:ℝ)+3) := by
        field_simp
        nlinarith [Nat.cast_nonneg (α := ℝ) N]
      calc
        _ ≤ _ := norm_add_le _ _
        _ ≤ (1/2 - 1/((N:ℝ)+2)) + (1/((N:ℝ)+2) - 1/((N:ℝ)+3)) := add_le_add ih (hk.trans ht)
        _ = _ := by ring
  have hlim := (hsum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 3))
  have hall (N : ℕ) : 1/4 ≤ ‖∑ k ∈ Finset.range (N+3), f k‖ := by
    rw [Nat.add_comm, Finset.sum_range_add]
    have hfirst : ∑ k ∈ Finset.range 3, f k = 1 + f 2 := by
      simp [Finset.sum_range_succ, f, LSeries.term]
    rw [hfirst]
    have hh := norm_sub_norm_le (1 : ℂ) (1 + f 2 + ∑ k ∈ Finset.range N, f (3+k))
    rw [show (1 : ℂ) - (1 + f 2 + ∑ k ∈ Finset.range N, f (3+k)) =
      -(f 2 + ∑ k ∈ Finset.range N, f (3+k)) by ring, norm_neg] at hh
    have ht := htail N
    simp only [Nat.add_comm 3] at *
    have h₂ := hterm 2 (by decide)
    norm_num at h₂
    simp only [norm_one] at hh
    linarith [norm_add_le (f 2) (∑ k ∈ Finset.range N, f (k+3)), one_div_nonneg.mpr
      (by positivity : 0 ≤ (N : ℝ) + 2)]
  exact ge_of_tendsto hlim.norm (Eventually.of_forall hall)

/-- Anchoring on the vertical line of real part two gives a displacement bound in terms of
the modulus and height alone, uniformly for all nonprincipal characters. -/
theorem dirichletLFunction_right_zero_displacement_at_height {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (c : ℂ) (hc : c.re = 2) :
    let Z := {ρ : ℂ // 1 / 2 < ρ.re ∧ χ.LFunction ρ = 0}
    let w (ρ : Z) := (analyticOrderNatAt χ.LFunction ρ.val : ℝ) *
      ((2 * ρ.val.re - 1) * 3 / ‖ρ.val + conj c - 1‖ ^ 2)
    Summable w ∧ ∑' ρ, w ρ ≤ 2 * Real.log (4 * (q : ℝ) * ‖c‖) := by
  intro Z w
  have hl := dirichletZero_norm_lower_bound_at_two χ hc
  have hv : χ.LFunction c ≠ 0 := norm_pos_iff.mp (by linarith)
  have hc₀ : c ≠ 0 := fun e ↦ by simp [e] at hc
  obtain ⟨hs, hb⟩ := dirichletLFunction_right_zero_displacement χ hχ c (by linarith) hv
  have he : 2*c.re - 1 = 3 := by rw [hc]; norm_num
  rw [he] at hs hb
  refine ⟨hs, hb.trans (mul_le_mul_of_nonneg_left (Real.log_le_log ?_ ?_) (by norm_num))⟩
  · exact div_pos (Nat.cast_pos.mpr (NeZero.pos q)) (norm_pos_iff.mpr (div_ne_zero hv hc₀))
  · rw [norm_div, div_div_eq_mul_div, div_le_iff₀ (norm_pos_iff.mpr hv)]
    nlinarith [mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 4 * (q:ℝ) * ‖c‖)]

end RiemannMasullo
