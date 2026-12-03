module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-! # The two halves of the pole term

The pole term of the comparison step on p. 520 is the pair of polar Mellin values
`M(φ)(|·|^{1/2}) + M(φ)(|·|^{-1/2})`. Read on a window `[-L, L]`, for a test `h ⋆ h̃` with `h` a
real profile, it is the quadratic form of `h` with kernel `2 cosh ((x - y) / 2)`, and this kernel
splits into two halves: `2 cosh (t / 2) = exp (|t| / 2) + exp (-|t| / 2)`. Theorem 12.5.1.1 asks
for tests that vanish on the norm-one classes, which `h ⋆ h̃` does not, so the comparison reaches
these forms through differences `h ⋆ h̃ - k ⋆ k̃` with `∫ h ^ 2 = ∫ k ^ 2`. This file proves facts
about the forms themselves.

* The min half `exp (-|t| / 2)` is already carried by the S-local polar-free level of §12.4: for
  the trivial angular character and twist `1/2`, the polar trace difference of the constructed
  operators tends to `∫ k(t) exp (-|t| / 2) dt` (open pull request #7884,
  `exists_sLocalTrace_sqrtPath_compressedTrace_sub_sharpMass_tendsto_zero_and_polar`), and the
  two polar moments split as the two halves (open pull request #7928,
  `sLocalPolarMoments_eq_angularAverage_max_add_min`). Its form is an integral of squares, so it
  is positive (unless `h = 0` almost everywhere), and it is at most `4 ∫ h ^ 2`.
* The max half `exp (|t| / 2)` is what the comparison of p. 520 must supply. Its form has exactly
  one positive direction: it is negative on the nonzero profiles with `∫ h x * cosh (x / 2) = 0`,
  and positive at the indicator of the window. Written with the autocorrelation `F` of `h` and the
  substitution `y = exp t`, it is the main term of the prime number theorem for the prime terms,
  `∫_{y > 1} y ^ (-1/2) (F (log y) + F (-log y)) dy`.
* The whole pole term has one positive and one negative direction: it equals
  `2 (∫ h x * cosh (x / 2)) ^ 2 - 2 (∫ h x * sinh (x / 2)) ^ 2`. This is Proposition 2 (ii) of
  B. Andrade (B. W. de Andrade Silva), *The pole term is the only obstruction to Perron structure
  in the localized Weil quadratic form*, Zenodo, 13 June 2026, doi:10.5281/zenodo.20682834, and
  the pole term of Lemma 6.1 of X. Zhu, *Weil positivity in compact windows*, arXiv:2608.24827
  (2026). A. Connes and C. Consani, *Spectral triples and ζ-cycles*, arXiv:2106.01715 (2021),
  Lemma 2.7, compute the pole term in a cosine and sine basis of the window, where it already
  has this form: positive of rank one on the even functions and negative of rank one on the odd
  ones.
-/

public noncomputable section

namespace RiemannMasullo

open MeasureTheory

/-- Paper: Theorem 12.5.1.1, p. 520. The pole term `M(φ)(|·|^{1/2}) + M(φ)(|·|^{-1/2})` as a
quadratic form of a real profile `h`: the double integral of `h x * h y * 2 cosh ((x - y) / 2)`. -/
def poleForm (h : ℝ → ℝ) : ℝ :=
  ∫ x, ∫ y, h x * h y * (2 * Real.cosh ((x - y) / 2))

/-- Paper: Theorem 12.5.1.1, p. 520. The min half of the pole term: the double integral of
`h x * h y * exp (-|x - y| / 2)`. -/
def minHalfForm (h : ℝ → ℝ) : ℝ :=
  ∫ x, ∫ y, h x * h y * Real.exp (-|x - y| / 2)

/-- Paper: Theorem 12.5.1.1, p. 520. The max half of the pole term: the double integral of
`h x * h y * exp (|x - y| / 2)`. -/
def maxHalfForm (h : ℝ → ℝ) : ℝ :=
  ∫ x, ∫ y, h x * h y * Real.exp (|x - y| / 2)

/-- Paper: Theorem 12.5.1.1, p. 520. The autocorrelation `t ↦ ∫ h x * h (x - t) dx` of a real
profile `h`. -/
def autocorrelation (h : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x, h x * h (x - t)

/-! ### Integrability on the window -/

private lemma integrable_mul_of_support {h w : ℝ → ℝ} {L : ℝ} (hint : Integrable h)
    (hsupp : ∀ x, x ∉ Set.Icc (-L) L → h x = 0) (hw : Continuous w) :
    Integrable (fun x ↦ h x * w x) := by
  have hon : IntegrableOn (fun x ↦ h x * w x) (Set.Icc (-L) L) :=
    hint.integrableOn.mul_continuousOn hw.continuousOn isCompact_Icc
  refine (integrableOn_iff_integrable_of_support_subset ?_).mp hon
  intro x hx
  by_contra hx'
  exact hx (by simp [hsupp x hx'])

private lemma integrable_prod_kernel {h k : ℝ → ℝ} {L : ℝ} (hint : Integrable h)
    (hsupp : ∀ x, x ∉ Set.Icc (-L) L → h x = 0) (hk : Continuous k) :
    Integrable (fun p : ℝ × ℝ ↦ h p.1 * h p.2 * k (p.1 - p.2)) (volume.prod volume) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -(2 * L)) (b := 2 * L)).exists_bound_of_continuousOn
    hk.continuousOn
  refine Integrable.mono' ((hint.norm.mul_prod hint.norm).const_mul C) ?_ ?_
  · exact ((hint.aestronglyMeasurable.comp_fst).mul hint.aestronglyMeasurable.comp_snd).mul
      (hk.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun p ↦ ?_
    by_cases hx : p.1 ∈ Set.Icc (-L) L
    · by_cases hy : p.2 ∈ Set.Icc (-L) L
      · have hd : p.1 - p.2 ∈ Set.Icc (-(2 * L)) (2 * L) := by
          constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
        have hb := hC _ hd
        rw [norm_mul, norm_mul]
        calc ‖h p.1‖ * ‖h p.2‖ * ‖k (p.1 - p.2)‖ ≤ ‖h p.1‖ * ‖h p.2‖ * C := by gcongr
          _ = C * (‖h p.1‖ * ‖h p.2‖) := by ring
      · simp [hsupp _ hy]
    · simp [hsupp _ hx]

private lemma form_eq_integral_prod {h k : ℝ → ℝ} {L : ℝ} (hint : Integrable h)
    (hsupp : ∀ x, x ∉ Set.Icc (-L) L → h x = 0) (hk : Continuous k) :
    ∫ x, ∫ y, h x * h y * k (x - y) =
      ∫ p : ℝ × ℝ, h p.1 * h p.2 * k (p.1 - p.2) ∂(volume.prod volume) :=
  (integral_prod _ (integrable_prod_kernel hint hsupp hk)).symm

private lemma two_cosh_half_eq (t : ℝ) :
    2 * Real.cosh (t / 2) = Real.exp (|t| / 2) + Real.exp (-|t| / 2) := by
  rw [← Real.cosh_abs, abs_div, abs_two, Real.cosh_eq, neg_div]
  ring

/-! ### The whole pole term -/

/-- Paper: Theorem 12.5.1.1, p. 520. For an integrable profile `h` vanishing outside `[-L, L]`,
the pole term is `2 (∫ h x * cosh (x / 2)) ^ 2 - 2 (∫ h x * sinh (x / 2)) ^ 2`: it has one
positive and one negative direction. This is Proposition 2 (ii) of B. Andrade, Zenodo, 13 June
2026, doi:10.5281/zenodo.20682834 (see the module docstring for this and the other sources). -/
theorem poleForm_eq_sq_sub_sq {h : ℝ → ℝ} {L : ℝ} (hint : Integrable h)
    (hsupp : ∀ x, x ∉ Set.Icc (-L) L → h x = 0) :
    poleForm h = 2 * (∫ x, h x * Real.cosh (x / 2)) ^ 2 -
      2 * (∫ x, h x * Real.sinh (x / 2)) ^ 2 := by
  have hc : Integrable (fun x ↦ h x * Real.cosh (x / 2)) :=
    integrable_mul_of_support hint hsupp (by fun_prop)
  have hs : Integrable (fun x ↦ h x * Real.sinh (x / 2)) :=
    integrable_mul_of_support hint hsupp (by fun_prop)
  set A := ∫ x, h x * Real.cosh (x / 2)
  set B := ∫ x, h x * Real.sinh (x / 2)
  have inner (x : ℝ) : ∫ y, h x * h y * (2 * Real.cosh ((x - y) / 2)) =
      2 * (h x * Real.cosh (x / 2)) * A - 2 * (h x * Real.sinh (x / 2)) * B := by
    have e (y : ℝ) : h x * h y * (2 * Real.cosh ((x - y) / 2)) =
        2 * (h x * Real.cosh (x / 2)) * (h y * Real.cosh (y / 2)) -
          2 * (h x * Real.sinh (x / 2)) * (h y * Real.sinh (y / 2)) := by
      rw [sub_div, Real.cosh_sub]
      ring
    simp_rw [e]
    rw [integral_sub (hc.const_mul _) (hs.const_mul _), integral_const_mul, integral_const_mul]
  rw [poleForm]
  simp_rw [inner]
  rw [integral_sub ((hc.const_mul 2).mul_const A) ((hs.const_mul 2).mul_const B),
    integral_mul_const, integral_mul_const, integral_const_mul, integral_const_mul]
  ring

/-! ### The min half -/

/-- The kernel `1_{s ≤ x} exp ((s - x) / 2)` of the Gram representation of the min half. -/
private def gramKernel (s x : ℝ) : ℝ := if s ≤ x then Real.exp ((s - x) / 2) else 0

private lemma gramKernel_nonneg (s x : ℝ) : 0 ≤ gramKernel s x := by
  unfold gramKernel
  split_ifs
  · exact (Real.exp_pos _).le
  · exact le_rfl

private lemma measurable_gramKernel : Measurable (fun q : ℝ × ℝ ↦ gramKernel q.1 q.2) := by
  unfold gramKernel
  exact Measurable.ite (measurableSet_le measurable_fst measurable_snd) (by fun_prop)
    measurable_const

private lemma gramKernel_mul_eq (x y : ℝ) :
    (fun s ↦ gramKernel s x * gramKernel s y) =
      (Set.Iic (min x y)).indicator (fun s ↦ Real.exp s * Real.exp (-((x + y) / 2))) := by
  funext s
  simp only [gramKernel, Set.indicator_apply, Set.mem_Iic, le_min_iff]
  by_cases hx : s ≤ x <;> by_cases hy : s ≤ y <;> simp only [hx, hy, ↓reduceIte,
    and_true, and_false, mul_zero, zero_mul]
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

private lemma integrable_gramKernel_mul (x y : ℝ) :
    Integrable (fun s ↦ gramKernel s x * gramKernel s y) := by
  rw [gramKernel_mul_eq, integrable_indicator_iff measurableSet_Iic]
  exact (integrableOn_exp_Iic _).mul_const _

private lemma integral_gramKernel_mul (x y : ℝ) :
    ∫ s, gramKernel s x * gramKernel s y = Real.exp (-|x - y| / 2) := by
  rw [gramKernel_mul_eq, integral_indicator measurableSet_Iic, integral_mul_const,
    integral_exp_Iic, ← Real.exp_add]
  congr 1
  rcases le_total x y with hxy | hxy
  · rw [min_eq_left hxy, abs_of_nonpos (by linarith)]
    ring
  · rw [min_eq_right hxy, abs_of_nonneg (by linarith)]
    ring

private lemma integral_mul_gramKernel (h : ℝ → ℝ) (s : ℝ) :
    ∫ x, h x * gramKernel s x = ∫ x in Set.Ici s, h x * Real.exp ((s - x) / 2) := by
  rw [← integral_indicator measurableSet_Ici]
  congr 1
  funext x
  simp only [gramKernel, Set.indicator_apply, Set.mem_Ici]
  split_ifs <;> simp

private lemma integrable_minHalf_prod {h : ℝ → ℝ} (hint : Integrable h) :
    Integrable (fun p : ℝ × ℝ ↦ h p.1 * h p.2 * Real.exp (-|p.1 - p.2| / 2))
      (volume.prod volume) := by
  refine (hint.mul_prod hint).mul_bdd (c := 1) (by fun_prop) ?_
  refine Filter.Eventually.of_forall fun p ↦ ?_
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
  have := abs_nonneg (p.1 - p.2)
  linarith

/-- The integrand `h x 1_{s ≤ x} exp ((s - x) / 2) * h y 1_{s ≤ y} exp ((s - y) / 2)` of the
Gram representation of the min half. -/
private def gramIntegrand (h : ℝ → ℝ) (s : ℝ) (p : ℝ × ℝ) : ℝ :=
  h p.1 * gramKernel s p.1 * (h p.2 * gramKernel s p.2)

private lemma gramIntegrand_eq (h : ℝ → ℝ) (s : ℝ) (p : ℝ × ℝ) :
    gramIntegrand h s p = h p.1 * h p.2 * (gramKernel s p.1 * gramKernel s p.2) := by
  rw [gramIntegrand]
  ring

private lemma integral_gramIntegrand_left (h : ℝ → ℝ) (p : ℝ × ℝ) :
    ∫ s, gramIntegrand h s p = h p.1 * h p.2 * Real.exp (-|p.1 - p.2| / 2) := by
  simp only [gramIntegrand_eq]
  rw [integral_const_mul, integral_gramKernel_mul]

private lemma integral_gramIntegrand_right (h : ℝ → ℝ) (s : ℝ) :
    ∫ p, gramIntegrand h s p ∂(volume.prod volume) =
      (∫ x in Set.Ici s, h x * Real.exp ((s - x) / 2)) ^ 2 := by
  rw [← integral_mul_gramKernel, sq, ← integral_prod_mul]
  rfl

private lemma integrable_gramIntegrand {h : ℝ → ℝ} (hint : Integrable h) :
    Integrable (Function.uncurry (gramIntegrand h)) (volume.prod (volume.prod volume)) := by
  have hmeas : AEStronglyMeasurable (Function.uncurry (gramIntegrand h))
      (volume.prod (volume.prod volume)) := by
    have hk1 : Measurable (fun q : ℝ × (ℝ × ℝ) ↦ gramKernel q.1 q.2.1) :=
      measurable_gramKernel.comp (measurable_fst.prodMk measurable_snd.fst)
    have hk2 : Measurable (fun q : ℝ × (ℝ × ℝ) ↦ gramKernel q.1 q.2.2) :=
      measurable_gramKernel.comp (measurable_fst.prodMk measurable_snd.snd)
    exact ((hint.aestronglyMeasurable.comp_fst.comp_snd).mul hk1.aestronglyMeasurable).mul
      ((hint.aestronglyMeasurable.comp_snd.comp_snd).mul hk2.aestronglyMeasurable)
  refine (integrable_prod_iff' hmeas).2 ⟨Filter.Eventually.of_forall fun p ↦ ?_, ?_⟩
  · simp only [Function.uncurry_apply_pair, gramIntegrand_eq]
    exact (integrable_gramKernel_mul p.1 p.2).const_mul _
  · have e (p : ℝ × ℝ) : ∫ s, ‖Function.uncurry (gramIntegrand h) (s, p)‖ =
        ‖h p.1‖ * ‖h p.2‖ * Real.exp (-|p.1 - p.2| / 2) := by
      simp only [Function.uncurry_apply_pair, gramIntegrand_eq, norm_mul, Real.norm_eq_abs,
        abs_of_nonneg (gramKernel_nonneg _ _)]
      rw [integral_const_mul, integral_gramKernel_mul]
    simp_rw [e]
    exact integrable_minHalf_prod hint.norm

private lemma integrable_gram_sq {h : ℝ → ℝ} (hint : Integrable h) :
    Integrable (fun s ↦ (∫ x in Set.Ici s, h x * Real.exp ((s - x) / 2)) ^ 2) := by
  have := (integrable_gramIntegrand hint).integral_prod_left
  simp only [Function.uncurry_apply_pair, integral_gramIntegrand_right] at this
  exact this

/-- Paper: Theorem 12.5.1.1, p. 520. The Gram representation of the min half: for an integrable
profile `h`, the min half is `∫ s, (∫_{x ≥ s} h x * exp ((s - x) / 2) dx) ^ 2 ds`. It rests on
`exp (-|x - y| / 2) = ∫_{s ≤ min x y} exp (s - (x + y) / 2) ds`. -/
theorem minHalfForm_eq_integral_sq {h : ℝ → ℝ} (hint : Integrable h) :
    minHalfForm h = ∫ s, (∫ x in Set.Ici s, h x * Real.exp ((s - x) / 2)) ^ 2 := by
  calc minHalfForm h
      = ∫ p : ℝ × ℝ, h p.1 * h p.2 * Real.exp (-|p.1 - p.2| / 2) ∂(volume.prod volume) :=
        (integral_prod _ (integrable_minHalf_prod hint)).symm
    _ = ∫ p : ℝ × ℝ, (∫ s, gramIntegrand h s p) ∂(volume.prod volume) := by
        simp only [integral_gramIntegrand_left]
    _ = ∫ s, ∫ p : ℝ × ℝ, gramIntegrand h s p ∂(volume.prod volume) :=
        (integral_integral_swap (integrable_gramIntegrand hint)).symm
    _ = ∫ s, (∫ x in Set.Ici s, h x * Real.exp ((s - x) / 2)) ^ 2 := by
        simp only [integral_gramIntegrand_right]

/-- Paper: Theorem 12.5.1.1, p. 520. For an integrable profile `h`, the min half of the pole term
is nonnegative. -/
theorem minHalfForm_nonneg {h : ℝ → ℝ} (hint : Integrable h) : 0 ≤ minHalfForm h := by
  rw [minHalfForm_eq_integral_sq hint]
  exact integral_nonneg fun s ↦ sq_nonneg _

private lemma integrableOn_mul_exp_neg_half_Ici {h : ℝ → ℝ} (hint : Integrable h) (a : ℝ) :
    IntegrableOn (fun x ↦ h x * Real.exp (-x / 2)) (Set.Ici a) := by
  refine hint.integrableOn.mul_bdd (c := Real.exp (-a / 2)) (by fun_prop) ?_
  refine (ae_restrict_iff' measurableSet_Ici).2 (Filter.Eventually.of_forall fun x hx ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
  have : a ≤ x := hx
  linarith

/-- Paper: Theorem 12.5.1.1, p. 520. For an integrable profile `h` that is not almost everywhere
zero, the min half of the pole term is positive. -/
theorem minHalfForm_pos {h : ℝ → ℝ} (hint : Integrable h) (hne : ¬ h =ᵐ[volume] 0) :
    0 < minHalfForm h := by
  rcases (minHalfForm_nonneg hint).lt_or_eq with hpos | hzero
  · exact hpos
  exfalso
  apply hne
  set f : ℝ → ℝ := fun x ↦ h x * Real.exp (-x / 2) with hfdef
  have hfi (a : ℝ) : IntegrableOn f (Set.Ici a) := integrableOn_mul_exp_neg_half_Ici hint a
  have hloc : LocallyIntegrable f :=
    fun x ↦ ⟨Set.Ici (x - 1), Ici_mem_nhds (by linarith), hfi _⟩
  have hg (s : ℝ) : ∫ x in Set.Ici s, h x * Real.exp ((s - x) / 2) =
      Real.exp (s / 2) * ∫ x in Set.Ici s, f x := by
    rw [← integral_const_mul]
    congr 1
    funext x
    rw [hfdef, mul_left_comm, ← Real.exp_add]
    congr 2
    ring
  have hsq : ∀ᵐ s, (∫ x in Set.Ici s, h x * Real.exp ((s - x) / 2)) ^ 2 = 0 := by
    rw [minHalfForm_eq_integral_sq hint] at hzero
    exact (integral_eq_zero_iff_of_nonneg (fun s ↦ sq_nonneg _) (integrable_gram_sq hint)).1
      hzero.symm
  have hG : ∀ᵐ s, ∫ x in Set.Ici s, f x = 0 := by
    filter_upwards [hsq] with s hs
    rw [hg, pow_eq_zero_iff two_ne_zero] at hs
    exact (mul_eq_zero.1 hs).resolve_left (Real.exp_pos _).ne'
  have hΦ (s : ℝ) : ∫ x in (0 : ℝ)..s, f x = (∫ x in Set.Ici 0, f x) - ∫ x in Set.Ici s, f x :=
    (intervalIntegral.integral_Ici_sub_Ici' (hfi 0) (hfi s)).symm
  have hcont : Continuous (fun s ↦ ∫ x in (0 : ℝ)..s, f x) :=
    intervalIntegral.continuous_primitive
      (fun a b ↦ (hloc.integrableOn_isCompact isCompact_uIcc).intervalIntegrable) 0
  have hconst : (fun s ↦ ∫ x in (0 : ℝ)..s, f x) = fun _ ↦ ∫ x in Set.Ici 0, f x := by
    refine (hcont.ae_eq_iff_eq volume continuous_const).1 ?_
    filter_upwards [hG] with s hs
    rw [hΦ, hs, sub_zero]
  filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hloc] with s hs
  have h1 := hs 0
  rw [hconst] at h1
  have h2 : f s = 0 := h1.unique (hasDerivAt_const s _)
  simpa [hfdef, (Real.exp_pos _).ne'] using h2

private lemma integrable_exp_neg_abs_half : Integrable (fun t : ℝ ↦ Real.exp (-|t| / 2)) := by
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
  refine IntegrableOn.union ?_ ?_
  · refine (integrableOn_exp_mul_Iic (a := 1 / 2) (by norm_num) 0).congr_fun (fun t ht ↦ ?_)
      measurableSet_Iic
    dsimp only
    rw [abs_of_nonpos (Set.mem_Iic.1 ht)]
    congr 1
    ring
  · refine (integrableOn_exp_mul_Ioi (a := -1 / 2) (by norm_num) 0).congr_fun (fun t ht ↦ ?_)
      measurableSet_Ioi
    dsimp only
    rw [abs_of_pos (Set.mem_Ioi.1 ht)]
    congr 1
    ring

private lemma integral_exp_neg_abs_half : ∫ t : ℝ, Real.exp (-|t| / 2) = 4 := by
  rw [integral_comp_abs (f := fun u ↦ Real.exp (-u / 2))]
  have e : ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x / 2) =
      ∫ x in Set.Ioi (0 : ℝ), Real.exp (-1 / 2 * x) := by
    congr 1
    funext x
    congr 1
    ring
  rw [e, integral_exp_mul_Ioi (by norm_num) 0]
  norm_num

private lemma integrable_sq_mul_exp_prod {h : ℝ → ℝ} (hint : Integrable h)
    (hint2 : Integrable (fun x ↦ h x ^ 2)) :
    Integrable (fun p : ℝ × ℝ ↦ h p.1 ^ 2 * Real.exp (-|p.1 - p.2| / 2))
      (volume.prod volume) := by
  have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ h p.1 ^ 2 * Real.exp (-|p.1 - p.2| / 2))
      (volume.prod volume) :=
    (hint.aestronglyMeasurable.comp_fst.pow 2).mul (by fun_prop)
  refine (integrable_prod_iff hmeas).2 ⟨Filter.Eventually.of_forall fun x ↦ ?_, ?_⟩
  · simp only
    exact (integrable_exp_neg_abs_half.comp_sub_left x).const_mul _
  · have e (x : ℝ) : ∫ y, ‖h x ^ 2 * Real.exp (-|x - y| / 2)‖ = h x ^ 2 * 4 := by
      simp only [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), abs_pow, sq_abs]
      rw [integral_const_mul, integral_sub_left_eq_self (fun t ↦ Real.exp (-|t| / 2)) volume x,
        integral_exp_neg_abs_half]
    simp_rw [e]
    exact hint2.mul_const 4

/-- Paper: Theorem 12.5.1.1, p. 520. For a profile `h` with `h` and `h ^ 2` integrable, the min
half of the pole term is at most `4 ∫ h ^ 2`: it is a bounded form, with bound
`∫ exp (-|t| / 2) dt = 4` (Schur test). -/
theorem minHalfForm_le {h : ℝ → ℝ} (hint : Integrable h) (hint2 : Integrable (fun x ↦ h x ^ 2)) :
    minHalfForm h ≤ 4 * ∫ x, h x ^ 2 := by
  have h1 := integrable_sq_mul_exp_prod hint hint2
  have h2 : Integrable (fun p : ℝ × ℝ ↦ h p.2 ^ 2 * Real.exp (-|p.1 - p.2| / 2))
      (volume.prod volume) := by
    refine h1.swap.congr (Filter.Eventually.of_forall fun p ↦ ?_)
    simp only [Function.comp_apply, Prod.fst_swap, Prod.snd_swap, abs_sub_comm]
  have hsum := (h1.add h2).div_const 2
  have hval : ∫ p : ℝ × ℝ, h p.1 ^ 2 * Real.exp (-|p.1 - p.2| / 2) ∂(volume.prod volume) =
      4 * ∫ x, h x ^ 2 := by
    rw [integral_prod _ h1]
    simp only
    have e (x : ℝ) : ∫ y, h x ^ 2 * Real.exp (-|x - y| / 2) = h x ^ 2 * 4 := by
      rw [integral_const_mul, integral_sub_left_eq_self (fun t ↦ Real.exp (-|t| / 2)) volume x,
        integral_exp_neg_abs_half]
    simp_rw [e]
    rw [integral_mul_const]
    ring
  have hval2 : ∫ p : ℝ × ℝ, h p.2 ^ 2 * Real.exp (-|p.1 - p.2| / 2) ∂(volume.prod volume) =
      4 * ∫ x, h x ^ 2 := by
    rw [← hval, ← integral_prod_swap]
    congr 1
    funext p
    simp only [Prod.fst_swap, Prod.snd_swap, abs_sub_comm]
  calc minHalfForm h
      = ∫ p : ℝ × ℝ, h p.1 * h p.2 * Real.exp (-|p.1 - p.2| / 2) ∂(volume.prod volume) :=
        (integral_prod _ (integrable_minHalf_prod hint)).symm
    _ ≤ ∫ p : ℝ × ℝ, (h p.1 ^ 2 * Real.exp (-|p.1 - p.2| / 2) +
          h p.2 ^ 2 * Real.exp (-|p.1 - p.2| / 2)) / 2 ∂(volume.prod volume) := by
        refine integral_mono (integrable_minHalf_prod hint) hsum fun p ↦ ?_
        have he := (Real.exp_pos (-|p.1 - p.2| / 2)).le
        have hsq := two_mul_le_add_sq (h p.1) (h p.2)
        dsimp only
        nlinarith
    _ = 4 * ∫ x, h x ^ 2 := by
        rw [integral_div, integral_add h1 h2, hval, hval2]
        ring

/-! ### The max half -/

/-- Paper: Theorem 12.5.1.1, p. 520. For an integrable profile `h` vanishing outside `[-L, L]`,
the max half is the whole pole term minus the min half, since
`2 cosh (t / 2) = exp (|t| / 2) + exp (-|t| / 2)`. -/
theorem maxHalfForm_eq_poleForm_sub_minHalfForm {h : ℝ → ℝ} {L : ℝ} (hint : Integrable h)
    (hsupp : ∀ x, x ∉ Set.Icc (-L) L → h x = 0) :
    maxHalfForm h = poleForm h - minHalfForm h := by
  have hP := integrable_prod_kernel hint hsupp (k := fun t ↦ 2 * Real.cosh (t / 2)) (by fun_prop)
  have hm := integrable_prod_kernel hint hsupp (k := fun t ↦ Real.exp (-|t| / 2)) (by fun_prop)
  rw [maxHalfForm, poleForm, minHalfForm,
    form_eq_integral_prod hint hsupp (k := fun t ↦ Real.exp (|t| / 2)) (by fun_prop),
    form_eq_integral_prod hint hsupp (k := fun t ↦ 2 * Real.cosh (t / 2)) (by fun_prop),
    form_eq_integral_prod hint hsupp (k := fun t ↦ Real.exp (-|t| / 2)) (by fun_prop),
    ← integral_sub hP hm]
  congr 1
  funext p
  rw [two_cosh_half_eq]
  ring

/-- Paper: Theorem 12.5.1.1, p. 520. For an integrable profile `h` vanishing outside `[-L, L]`,
the max half is at most `2 (∫ h x * cosh (x / 2)) ^ 2`. -/
theorem maxHalfForm_le_sq {h : ℝ → ℝ} {L : ℝ} (hint : Integrable h)
    (hsupp : ∀ x, x ∉ Set.Icc (-L) L → h x = 0) :
    maxHalfForm h ≤ 2 * (∫ x, h x * Real.cosh (x / 2)) ^ 2 := by
  rw [maxHalfForm_eq_poleForm_sub_minHalfForm hint hsupp, poleForm_eq_sq_sub_sq hint hsupp]
  have := minHalfForm_nonneg hint
  nlinarith [sq_nonneg (∫ x, h x * Real.sinh (x / 2))]

/-- Paper: Theorem 12.5.1.1, p. 520. For an integrable profile `h` vanishing outside `[-L, L]`
with `∫ h x * cosh (x / 2) = 0`, the max half is at most `0`: the max half has at most one
positive direction. -/
theorem maxHalfForm_nonpos_of_integral_cosh_eq_zero {h : ℝ → ℝ} {L : ℝ} (hint : Integrable h)
    (hsupp : ∀ x, x ∉ Set.Icc (-L) L → h x = 0) (h0 : ∫ x, h x * Real.cosh (x / 2) = 0) :
    maxHalfForm h ≤ 0 := by
  simpa [h0] using maxHalfForm_le_sq hint hsupp

/-- Paper: Theorem 12.5.1.1, p. 520. For an integrable profile `h` vanishing outside `[-L, L]`
that is not almost everywhere zero and has `∫ h x * cosh (x / 2) = 0`, the max half is negative. -/
theorem maxHalfForm_neg_of_integral_cosh_eq_zero {h : ℝ → ℝ} {L : ℝ} (hint : Integrable h)
    (hsupp : ∀ x, x ∉ Set.Icc (-L) L → h x = 0) (hne : ¬ h =ᵐ[volume] 0)
    (h0 : ∫ x, h x * Real.cosh (x / 2) = 0) :
    maxHalfForm h < 0 := by
  rw [maxHalfForm_eq_poleForm_sub_minHalfForm hint hsupp, poleForm_eq_sq_sub_sq hint hsupp, h0]
  have := minHalfForm_pos hint hne
  nlinarith [sq_nonneg (∫ x, h x * Real.sinh (x / 2))]

/-- Paper: Theorem 12.5.1.1, p. 520. For `L > 0` the max half is positive at the indicator of
`[-L, L]`. With `maxHalfForm_nonpos_of_integral_cosh_eq_zero`, the max half has exactly one
positive direction. -/
theorem maxHalfForm_indicator_pos {L : ℝ} (hL : 0 < L) :
    0 < maxHalfForm ((Set.Icc (-L) L).indicator 1) := by
  set χ : ℝ → ℝ := (Set.Icc (-L) L).indicator 1 with hχdef
  have hχ : Integrable χ :=
    (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const measure_Icc_lt_top.ne)
  have hsupp : ∀ x, x ∉ Set.Icc (-L) L → χ x = 0 := fun x hx ↦ Set.indicator_of_notMem hx _
  have hχnn (x : ℝ) : 0 ≤ χ x := Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x
  have hM := integrable_prod_kernel hχ hsupp (k := fun t ↦ Real.exp (|t| / 2)) (by fun_prop)
  have h1 : Integrable (fun p : ℝ × ℝ ↦ χ p.1 * χ p.2) (volume.prod volume) := hχ.mul_prod hχ
  have hint1 : ∫ x, χ x = 2 * L := by
    rw [hχdef, integral_indicator_one measurableSet_Icc, Real.volume_real_Icc_of_le (by linarith)]
    ring
  rw [maxHalfForm, form_eq_integral_prod hχ hsupp (k := fun t ↦ Real.exp (|t| / 2)) (by fun_prop)]
  calc (0 : ℝ) < (2 * L) * (2 * L) := by positivity
    _ = ∫ p : ℝ × ℝ, χ p.1 * χ p.2 ∂(volume.prod volume) := by
        rw [integral_prod_mul, hint1]
    _ ≤ _ := by
        refine integral_mono h1 hM fun p ↦ ?_
        exact le_mul_of_one_le_right (mul_nonneg (hχnn _) (hχnn _))
          (Real.one_le_exp (by positivity))

/-! ### The autocorrelation form -/

private lemma measurePreserving_shear :
    MeasurePreserving (fun z : ℝ × ℝ ↦ (z.1, z.1 - z.2)) (volume.prod volume)
      (volume.prod volume) := by
  have := (measurePreserving_prod_add (volume : Measure ℝ) volume).comp
    ((MeasurePreserving.id (volume : Measure ℝ)).prod (Measure.measurePreserving_neg volume))
  convert this using 1
  funext z
  simp [sub_eq_add_neg]

private lemma integrable_comp_shear {G : ℝ × ℝ → ℝ} (hG : Integrable G (volume.prod volume)) :
    Integrable (fun z : ℝ × ℝ ↦ G (z.1, z.1 - z.2)) (volume.prod volume) :=
  (measurePreserving_shear.integrable_comp hG.aestronglyMeasurable).2 hG

/-- Paper: Theorem 12.5.1.1, p. 520. For an integrable profile `h` vanishing outside `[-L, L]`
and a continuous weight `w`, integrating the autocorrelation of `h` against `w` gives the double
integral of `h x * h y * w (x - y)`. -/
theorem integral_autocorrelation_mul {h w : ℝ → ℝ} {L : ℝ} (hint : Integrable h)
    (hsupp : ∀ x, x ∉ Set.Icc (-L) L → h x = 0) (hw : Continuous w) :
    ∫ t, autocorrelation h t * w t = ∫ x, ∫ y, h x * h y * w (x - y) := by
  have hI : Integrable (fun z : ℝ × ℝ ↦ h z.1 * h (z.1 - z.2) * w z.2) (volume.prod volume) := by
    refine (integrable_comp_shear (integrable_prod_kernel hint hsupp hw)).congr
      (Filter.Eventually.of_forall fun z ↦ ?_)
    simp only [sub_sub_cancel]
  calc ∫ t, autocorrelation h t * w t = ∫ t, ∫ x, h x * h (x - t) * w t := by
        congr 1
        funext t
        rw [autocorrelation, integral_mul_const]
    _ = ∫ x, ∫ t, h x * h (x - t) * w t :=
        (integral_integral_swap (f := fun x t ↦ h x * h (x - t) * w t) hI).symm
    _ = ∫ x, ∫ y, h x * h y * w (x - y) := by
        congr 1
        funext x
        rw [← integral_sub_left_eq_self (fun y ↦ h x * h y * w (x - y)) volume x]
        simp only [sub_sub_cancel]

/-- Paper: Theorem 12.5.1.1, p. 520. For an integrable profile `h` vanishing outside `[-L, L]`,
the whole pole term is `∫ F t * 2 cosh (t / 2) dt`, with `F` the autocorrelation of `h`. -/
theorem poleForm_eq_integral_autocorrelation {h : ℝ → ℝ} {L : ℝ} (hint : Integrable h)
    (hsupp : ∀ x, x ∉ Set.Icc (-L) L → h x = 0) :
    poleForm h = ∫ t, autocorrelation h t * (2 * Real.cosh (t / 2)) :=
  (integral_autocorrelation_mul (w := fun t ↦ 2 * Real.cosh (t / 2)) hint hsupp
    (by fun_prop)).symm

/-- Paper: Theorem 12.5.1.1, p. 520. For an integrable profile `h` vanishing outside `[-L, L]`,
the min half is `∫ F t * exp (-|t| / 2) dt`, with `F` the autocorrelation of `h`. -/
theorem minHalfForm_eq_integral_autocorrelation {h : ℝ → ℝ} {L : ℝ} (hint : Integrable h)
    (hsupp : ∀ x, x ∉ Set.Icc (-L) L → h x = 0) :
    minHalfForm h = ∫ t, autocorrelation h t * Real.exp (-|t| / 2) :=
  (integral_autocorrelation_mul (w := fun t ↦ Real.exp (-|t| / 2)) hint hsupp
    (by fun_prop)).symm

/-- Paper: Theorem 12.5.1.1, p. 520. For an integrable profile `h` vanishing outside `[-L, L]`,
the max half is `∫ F t * exp (|t| / 2) dt`, with `F` the autocorrelation of `h`. -/
theorem maxHalfForm_eq_integral_autocorrelation {h : ℝ → ℝ} {L : ℝ} (hint : Integrable h)
    (hsupp : ∀ x, x ∉ Set.Icc (-L) L → h x = 0) :
    maxHalfForm h = ∫ t, autocorrelation h t * Real.exp (|t| / 2) :=
  (integral_autocorrelation_mul (w := fun t ↦ Real.exp (|t| / 2)) hint hsupp
    (by fun_prop)).symm

/-! ### The max half as the main term of the prime number theorem -/

/-- Paper: Theorem 12.5.1.1, p. 520. For an integrable `F` vanishing outside `[-2L, 2L]`, the
integral `∫_{y > 1} y ^ (-1/2) (F (log y) + F (-log y)) dy`, which is the main term of the prime
number theorem for the prime terms, equals `∫ F t * exp (|t| / 2) dt` (substitute
`y = exp t`). -/
theorem integral_Ioi_one_rpow_eq_integral_mul_exp_abs {F : ℝ → ℝ} {L : ℝ} (hF : Integrable F)
    (hsupp : ∀ t, t ∉ Set.Icc (-(2 * L)) (2 * L) → F t = 0) :
    ∫ y in Set.Ioi (1 : ℝ), y ^ (-1 / 2 : ℝ) * (F (Real.log y) + F (-Real.log y)) =
      ∫ t, F t * Real.exp (|t| / 2) := by
  have hI : Integrable (fun t ↦ F t * Real.exp (|t| / 2)) :=
    integrable_mul_of_support hF hsupp (by fun_prop)
  have himage : Real.exp '' Set.Ioi 0 = Set.Ioi 1 := by
    ext y
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact Real.one_lt_exp_iff.2 ht
    · intro hy
      exact ⟨Real.log y, Real.log_pos hy, Real.exp_log (by linarith [Set.mem_Ioi.1 hy])⟩
  rw [← himage, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun t _ ↦ (Real.hasDerivAt_exp t).hasDerivWithinAt) Real.exp_injective.injOn]
  have e (t : ℝ) : |Real.exp t| • (Real.exp t ^ (-1 / 2 : ℝ) *
      (F (Real.log (Real.exp t)) + F (-Real.log (Real.exp t)))) =
      F t * Real.exp (t / 2) + F (-t) * Real.exp (t / 2) := by
    rw [abs_of_pos (Real.exp_pos t), smul_eq_mul, Real.log_exp, ← Real.exp_mul,
      mul_add, mul_add, ← mul_assoc, ← mul_assoc, ← Real.exp_add]
    rw [show t + t * (-1 / 2) = t / 2 by ring]
    ring
  simp_rw [e]
  have hpos : IntegrableOn (fun t ↦ F t * Real.exp (t / 2)) (Set.Ioi 0) := by
    refine hI.integrableOn.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
    simp only [abs_of_pos (Set.mem_Ioi.1 ht)]
  have hneg : IntegrableOn (fun t ↦ F (-t) * Real.exp (t / 2)) (Set.Ioi 0) := by
    refine hI.comp_neg.integrableOn.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
    simp only [abs_neg, abs_of_pos (Set.mem_Ioi.1 ht)]
  rw [integral_add hpos hneg, ← integral_add_compl (measurableSet_Ioi (a := (0 : ℝ))) hI,
    Set.compl_Ioi]
  congr 1
  · refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    simp only [abs_of_pos (Set.mem_Ioi.1 ht)]
  · have := integral_comp_neg_Ioi 0 (fun u ↦ F u * Real.exp (|u| / 2))
    simp only [neg_zero, abs_neg] at this
    rw [← this]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    simp only [abs_of_pos (Set.mem_Ioi.1 ht)]

private lemma integrable_autocorrelation {h : ℝ → ℝ} (hint : Integrable h) :
    Integrable (autocorrelation h) :=
  (integrable_comp_shear (hint.mul_prod hint)).integral_prod_right

private lemma autocorrelation_eq_zero {h : ℝ → ℝ} {L : ℝ}
    (hsupp : ∀ x, x ∉ Set.Icc (-L) L → h x = 0) {t : ℝ}
    (ht : t ∉ Set.Icc (-(2 * L)) (2 * L)) : autocorrelation h t = 0 := by
  have hz (x : ℝ) : h x * h (x - t) = 0 := by
    by_cases hx : x ∈ Set.Icc (-L) L
    · have hxt : x - t ∉ Set.Icc (-L) L := by
        intro hxt
        exact ht ⟨by linarith [hx.1, hx.2, hxt.1, hxt.2], by linarith [hx.1, hx.2, hxt.1, hxt.2]⟩
      rw [hsupp _ hxt, mul_zero]
    · rw [hsupp _ hx, zero_mul]
  simp [autocorrelation, hz]

/-- Paper: Theorem 12.5.1.1, p. 520. For an integrable profile `h` vanishing outside `[-L, L]`,
with `F` its autocorrelation, the max half of the pole term equals the main term of the prime
number theorem for the prime terms, `∫_{y > 1} y ^ (-1/2) (F (log y) + F (-log y)) dy`. -/
theorem maxHalfForm_eq_integral_Ioi_one {h : ℝ → ℝ} {L : ℝ} (hint : Integrable h)
    (hsupp : ∀ x, x ∉ Set.Icc (-L) L → h x = 0) :
    maxHalfForm h = ∫ y in Set.Ioi (1 : ℝ), y ^ (-1 / 2 : ℝ) *
      (autocorrelation h (Real.log y) + autocorrelation h (-Real.log y)) := by
  rw [maxHalfForm_eq_integral_autocorrelation hint hsupp,
    integral_Ioi_one_rpow_eq_integral_mul_exp_abs (integrable_autocorrelation hint)
      (fun t ht ↦ autocorrelation_eq_zero hsupp ht)]

end RiemannMasullo
