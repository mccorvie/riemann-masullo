module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.Positivity

/-! # Smooth frequency windows and their Fourier kernels

A compactly supported partition localizes every derivative. For a family of localized
profiles, derivative estimates uniform in the center give weighted integral estimates
for the Fourier kernels. The moment formula uses angular frequency. -/

public section

open Filter Function MeasureTheory Set
open scoped FourierTransform SchwartzMap Topology Real

/-- A nonnegative smooth window supported strictly inside the unit interval, whose
integer translates sum to one. -/
theorem Real.exists_smooth_window_partition :
    ∃ θ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) θ ∧ tsupport θ ⊆ Icc (-(3/4)) (3/4) ∧
      (∀ t, 0 ≤ θ t) ∧ ∀ t : ℝ, HasSum (fun n : ℤ ↦ θ (t - n)) 1 := by
  let u := fun t : ℝ ↦ Real.smoothTransition (2 * t + 3 / 2)
  let θ := fun t : ℝ ↦ u t - u (t - 1)
  have hu : ContDiff ℝ (⊤ : ℕ∞) u := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hzero {t : ℝ} (ht : t ≤ -(3/4)) : u t = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hone {t : ℝ} (ht : -(1/4) ≤ t) : u t = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  have hs : support θ ⊆ Icc (-(3/4)) (3/4) := by
    intro t ht
    by_contra h
    apply ht
    change u t - u (t - 1) = 0
    rcases (not_and_or.mp h) with h | h
    · rw [hzero (by linarith), hzero (by linarith), sub_self]
    · rw [hone (by linarith), hone (by linarith), sub_self]
  refine ⟨θ, hu.sub (hu.comp (contDiff_id.sub contDiff_const)), closure_minimal hs isClosed_Icc,
    fun t ↦ sub_nonneg.mpr (Real.smoothTransition.monotone (by linarith)), fun t ↦ ?_⟩
  let n := ⌊t⌋
  let S : Finset ℤ := {n, n + 1}
  have hn : (n : ℝ) ≤ t := Int.floor_le t
  have hn' : t < (n : ℝ) + 1 := Int.lt_floor_add_one t
  have hout (k : ℤ) (hk : k ∉ S) : θ (t - k) = 0 := by
    by_contra hh
    obtain ⟨h₁,h₂⟩ := hs hh
    have hlo : (n : ℝ) - 1 < k := by linarith
    have hhi : (k : ℝ) < (n : ℝ) + 2 := by linarith
    have hlo' : n - 1 < k := by exact_mod_cast hlo
    have hhi' : k < n + 2 := by exact_mod_cast hhi
    exact hk (by simp only [S, Finset.mem_insert, Finset.mem_singleton]; omega)
  have hsum : HasSum (fun k : ℤ ↦ θ (t - k)) (∑ k ∈ S, θ (t - k)) := hasSum_sum_of_ne_finset_zero hout
  convert hsum using 1
  dsimp [S]
  rw [Finset.sum_insert (by simp), Finset.sum_singleton]
  dsimp [θ]
  push_cast
  rw [hone (by linarith : -(1/4 : ℝ) ≤ t - n),
    hzero (by linarith : t - ((n : ℝ) + 1) - 1 ≤ -(3/4 : ℝ))]
  rw [show t - (↑n + 1) = t - ↑n - 1 by ring]
  ring

private theorem tsupport_iteratedDeriv_subset {f : ℝ → ℂ} (n : ℕ) :
    tsupport (iteratedDeriv n f) ⊆ tsupport f := by
  induction n with
  | zero => simp
  | succ n ih => rw [iteratedDeriv_succ]; exact tsupport_deriv_subset.trans ih

/-- Uniform estimates for Fourier transforms of smooth functions on intervals of
length two. The centers of the intervals may vary with the index. -/
theorem Real.fourier_window_weighted_integral {J : Type*} (Q center : J → ℝ)
    (hQ : ∀ j, 0 < Q j) (f : J → ℝ → ℂ) (hf : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (f j))
    (hs : ∀ j, tsupport (f j) ⊆ Icc (center j - 1) (center j + 1))
    (hD : ∀ (d m : ℕ), ∃ C : ℝ, ∀ j x, Q j ^ m * ‖iteratedDeriv d (f j) x‖ ≤ C)
    (r : ℝ) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j,
      Integrable (fun y : ℝ ↦ ‖𝓕 (f j) y‖ * (1 + |y|) ^ r) ∧
      Q j ^ m * (∫ y : ℝ, ‖𝓕 (f j) y‖ * (1 + |y|) ^ r) ≤ C := by
  choose A hA using hD
  let I (j : J) := Icc (center j - 1) (center j + 1)
  have hcomp (j : J) (d : ℕ) : HasCompactSupport (iteratedDeriv d (f j)) :=
    isCompact_Icc.of_isClosed_subset isClosed_closure ((tsupport_iteratedDeriv_subset d).trans (hs j))
  have hcont (j : J) (d : ℕ) : Continuous (iteratedDeriv d (f j)) :=
    (hf j).continuous_iteratedDeriv d (by simp)
  have hint (j : J) (d : ℕ) := (hcont j d).integrable_of_hasCompactSupport (μ := volume) (hcomp j d)
  have hintb (j : J) (d : ℕ) :
      Q j ^ m * (∫ x : ℝ, ‖iteratedDeriv d (f j) x‖) ≤ 2 * A d m := by
    have he : ∀ x ∉ I j, ‖iteratedDeriv d (f j) x‖ = 0 := fun x hx ↦
      norm_eq_zero.mpr (notMem_support.mp fun hx' ↦ hx (hs j
        (tsupport_iteratedDeriv_subset d (subset_closure hx'))))
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero he, ← integral_const_mul]
    have hconst : IntegrableOn (fun _ : ℝ ↦ A d m) (I j) :=
      integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)
    have hle := setIntegral_mono_on (((hint j d).norm.const_mul _).integrableOn)
      hconst measurableSet_Icc (fun x _ ↦ hA d m j x)
    refine hle.trans_eq ?_
    rw [setIntegral_const, Measure.real, Real.volume_Icc, show center j + 1 - (center j - 1) = 2 by ring]
    norm_num [smul_eq_mul]
  obtain ⟨n, hn⟩ := exists_nat_ge (r + 2)
  let K := 2 ^ n * (2 * |A 0 m| + ((2 * π) ^ n)⁻¹ * (2 * |A n m|))
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hpt (j : J) (y : ℝ) :
      Q j ^ m * (‖𝓕 (f j) y‖ * (1 + |y|) ^ r) ≤ K * (1 + |y|) ^ (-(2 : ℝ)) := by
    have hq := hQ j
    have hfou := one_add_pow_mul_norm_fourier_le ((hf j).of_le (by simp) : ContDiff ℝ n (f j))
      (fun d _ ↦ hint j d) y
    have hzero := hintb j 0
    simp only [iteratedDeriv_zero] at hzero
    have hsum := add_le_add (hzero.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num)))
      (mul_le_mul_of_nonneg_left ((hintb j n).trans (mul_le_mul_of_nonneg_left
        (le_abs_self _) (by norm_num))) (by positivity : 0 ≤ ((2 * π) ^ n)⁻¹))
    have hbase : (1 + |y|) ^ n ≤ 2 ^ n * (1 + |y| ^ n) := by
      rcases le_total |y| 1 with h | h
      · calc
          (1 + |y|) ^ n ≤ (2 : ℝ) ^ n := pow_le_pow_left₀ (by positivity) (by linarith) _
          _ ≤ _ := le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (pow_nonneg (abs_nonneg y) n))
      · calc
          _ ≤ (2 * |y|) ^ n := pow_le_pow_left₀ (by positivity) (by linarith) _
          _ ≤ _ := by rw [mul_pow]; gcongr; linarith
    have hy : 0 < 1 + |y| := by positivity
    rw [Real.rpow_neg hy.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hy _)]
    calc
      _ = (1 + |y|) ^ (r + 2) * (Q j ^ m * ‖𝓕 (f j) y‖) := by rw [Real.rpow_add hy]; ring
      _ ≤ (1 + |y|) ^ n * (Q j ^ m * ‖𝓕 (f j) y‖) := by
        exact mul_le_mul_of_nonneg_right (by rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (abs_nonneg y)) hn) (by positivity)
      _ ≤ (2 ^ n * (1 + |y| ^ n)) * (Q j ^ m * ‖𝓕 (f j) y‖) := by gcongr
      _ = 2 ^ n * (Q j ^ m * ((1 + |y| ^ n) * ‖𝓕 (f j) y‖)) := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        refine (mul_le_mul_of_nonneg_left hfou (pow_nonneg (hQ j).le _)).trans ?_
        linarith only [hsum, mul_add (Q j ^ m) (∫ v : ℝ, ‖f j v‖)
          (((2 * π) ^ n)⁻¹ * ∫ v : ℝ, ‖iteratedDeriv n (f j) v‖),
          mul_left_comm (Q j ^ m) (((2 * π) ^ n)⁻¹) (∫ v : ℝ, ‖iteratedDeriv n (f j) v‖)]
  let w := fun y : ℝ ↦ (1 + |y|) ^ (-(2 : ℝ))
  have hw : Integrable w := integrable_one_add_norm (by simp : (Module.finrank ℝ ℝ : ℝ) < 2)
  refine ⟨∫ y : ℝ, K * w y, integral_nonneg (fun y ↦ mul_nonneg hK (by dsimp [w]; positivity)),
    fun j ↦ ?_⟩
  have hc : Continuous (𝓕 (f j)) := VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ (by simpa using hint j 0)
  have hpow : Continuous (fun y : ℝ ↦ (1 + |y|) ^ r) :=
    (continuous_const.add continuous_abs).rpow_const (fun y ↦ Or.inl (show 1 + |y| ≠ 0 by positivity))
  have hg : Integrable (fun y : ℝ ↦ Q j ^ m * (‖𝓕 (f j) y‖ * (1 + |y|) ^ r)) :=
    (hw.const_mul K).mono' ((continuous_const.mul (hc.norm.mul hpow)).aestronglyMeasurable) (.of_forall fun y ↦ by
      rw [Real.norm_of_nonneg (by positivity [hQ j])]; exact hpt j y)
  refine ⟨(integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (pow_ne_zero m (hQ j).ne')) _).mp hg, ?_⟩
  rw [← integral_const_mul]
  exact integral_mono hg (hw.const_mul K) (hpt j)

private theorem iteratedDeriv_restriction (g : ℂ → ℂ) (hg : Differentiable ℂ g) (n : ℕ) :
    iteratedDeriv n (fun x : ℝ ↦ g x) = fun x : ℝ ↦ iteratedDeriv n g x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih, iteratedDeriv_succ]
    funext x
    exact ((hg.contDiff.differentiable_iteratedDeriv' n).differentiableAt.hasDerivAt.comp_ofReal).deriv

/-- A fixed smooth cutoff times a holomorphic multiplier has uniformly bounded
derivatives when the multiplier is bounded in unit neighborhoods of its window. -/
theorem Real.iteratedDeriv_window_mul_entire {J : Type*} (Q c : J → ℝ) (hQ : ∀ j, 0 < Q j)
    (ψ : ℝ → ℂ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hs : tsupport ψ ⊆ Icc (-1) 1)
    (g : J → ℂ → ℂ) (hg : ∀ j, Differentiable ℂ (g j))
    (hbound : ∀ m : ℕ, ∃ C : ℝ, ∀ j (x : ℝ), |x - c j| ≤ 1 →
      ∀ z ∈ Metric.sphere (x : ℂ) 1, Q j ^ m * ‖g j z‖ ≤ C)
    (d m : ℕ) : ∃ C : ℝ, ∀ j x,
      Q j ^ m * ‖iteratedDeriv d (fun y : ℝ ↦ ψ (y - c j) * g j y) x‖ ≤ C := by
  obtain ⟨K, hK⟩ := hbound m
  have he (i : ℕ) := (isCompact_Icc (α := ℝ) (a := -1) (b := 1)).exists_bound_of_continuousOn
    ((hψ.continuous_iteratedDeriv i (by simp)).continuousOn)
  choose B hB using he
  let A := ∑ i ∈ Finset.range (d + 1), (d.choose i : ℝ) * |B i| * ((d-i).factorial * |K|)
  have hA : 0 ≤ A := Finset.sum_nonneg fun i _ ↦ by positivity
  refine ⟨A, fun j x ↦ ?_⟩
  let p := fun y : ℝ ↦ ψ (y - c j)
  let f := fun y : ℝ ↦ p y * g j y
  have hs' : tsupport f ⊆ Icc (c j - 1) (c j + 1) := by
    apply closure_minimal _ isClosed_Icc
    intro y hy
    have hmem : y - c j ∈ tsupport ψ := subset_closure (left_ne_zero_of_mul (a := p y) hy)
    obtain ⟨hl, hr⟩ := hs hmem
    constructor <;> linarith
  by_cases hx : x ∈ Icc (c j - 1) (c j + 1)
  · have hx' : x - c j ∈ Icc (-1) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hq : 0 < Q j ^ m := pow_pos (hQ j) _
    have hC (i : ℕ) : Q j ^ m * ‖iteratedDeriv i (fun y : ℝ ↦ g j y) x‖ ≤ i.factorial * |K| := by
      rw [iteratedDeriv_restriction (g j) (hg j)]
      have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le i one_pos
        (hg j).diffContOnCl (C := |K| / Q j ^ m) (fun z hz ↦ (le_div_iff₀ hq).mpr (by
          rw [mul_comm]; exact (hK j x (abs_le.mpr hx') z hz).trans (le_abs_self _)))
      rw [one_pow, div_one, ← mul_div_assoc, le_div_iff₀ hq] at h
      rwa [mul_comm]
    have hp : ContDiff ℝ d p := (hψ.comp (contDiff_id.sub contDiff_const)).of_le (by simp)
    have hg' : ContDiff ℝ d (fun y : ℝ ↦ g j y) :=
      ((hg j).contDiff.restrict_scalars ℝ).comp Complex.ofRealCLM.contDiff
    rw [iteratedDeriv_fun_mul hp.contDiffAt hg'.contDiffAt]
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hq.le).trans ?_
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [norm_mul, norm_mul, Complex.norm_natCast]
    have hp' : ‖iteratedDeriv i p x‖ ≤ |B i| := by
      change ‖iteratedDeriv i (fun y ↦ ψ (y - c j)) x‖ ≤ _
      rw [iteratedDeriv_comp_sub_const]
      exact (hB i _ hx').trans (le_abs_self _)
    calc
      _ = ((d.choose i : ℝ) * ‖iteratedDeriv i p x‖) *
          (Q j ^ m * ‖iteratedDeriv (d - i) (fun y : ℝ ↦ g j y) x‖) := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hp' (Nat.cast_nonneg _)) (hC _)
        (mul_nonneg hq.le (norm_nonneg _)) (by positivity)
  · have hzero : iteratedDeriv d f x = 0 := notMem_support.mp
      (fun h ↦ hx (hs' (tsupport_iteratedDeriv_subset d (subset_closure h))))
    change Q j ^ m * ‖iteratedDeriv d f x‖ ≤ A
    rwa [hzero, norm_zero, mul_zero]

/-- The localized partition of a smooth function sums to that function at every
derivative order. Only finitely many summands meet a neighborhood of each point. -/
theorem Real.hasSum_iteratedDeriv_window_mul (θ : ℝ → ℝ) (hs : tsupport θ ⊆ Icc (-1) 1)
    (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hp : ∀ x : ℝ, HasSum (fun n : ℤ ↦ θ (x - n)) 1)
    (f : ℝ → ℂ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (t : ℝ) (d : ℕ) :
    HasSum (fun n : ℤ ↦ iteratedDeriv d (fun x : ℝ ↦ (θ (x - n) : ℂ) * f x) t)
      (iteratedDeriv d f t) := by
  let S := Finset.Icc (⌊t⌋ - 2) (⌊t⌋ + 3)
  let u (n : ℤ) (x : ℝ) := (θ (x - n) : ℂ) * f x
  have hneigh : Ioo (t - 1) (t + 1) ∈ 𝓝 t := Ioo_mem_nhds (by linarith) (by linarith)
  have hout (n : ℤ) (hn : n ∉ S) (x : ℝ) (hx : x ∈ Ioo (t - 1) (t + 1)) : θ (x - n) = 0 := by
    by_contra h
    obtain ⟨hl, hr⟩ := hs (subset_closure h)
    have hfloor := Int.floor_le t
    have hceil := Int.lt_floor_add_one t
    apply hn
    apply Finset.mem_Icc.mpr
    constructor
    · exact_mod_cast (show (⌊t⌋ : ℝ) - 2 ≤ (n : ℝ) by linarith [hx.1])
    · exact_mod_cast (show (n : ℝ) ≤ (⌊t⌋ : ℝ) + 3 by linarith [hx.2])
  have he : (fun x ↦ ∑ n ∈ S, u n x) =ᶠ[𝓝 t] f := by
    filter_upwards [hneigh] with x hx
    have h₁ : HasSum (fun n : ℤ ↦ θ (x - n)) (∑ n ∈ S, θ (x - n)) :=
      hasSum_sum_of_ne_finset_zero fun n hn ↦ hout n hn x hx
    dsimp only [u]
    rw [← Finset.sum_mul, ← Complex.ofReal_sum, h₁.unique (hp x), Complex.ofReal_one, one_mul]
  have htail (n : ℤ) (hn : n ∉ S) : iteratedDeriv d (u n) t = 0 := by
    have hzero : u n =ᶠ[𝓝 t] fun _ ↦ (0 : ℂ) := by
      filter_upwards [hneigh] with x hx
      simp [u, hout n hn x hx]
    simpa using hzero.iteratedDeriv_eq d
  have hfin : HasSum (fun n : ℤ ↦ iteratedDeriv d (u n) t) (∑ n ∈ S, iteratedDeriv d (u n) t) :=
    hasSum_sum_of_ne_finset_zero htail
  have hdiff (n : ℤ) : ContDiff ℝ d (u n) :=
    ((Complex.ofRealCLM.contDiff.comp (hθ.comp (contDiff_id.sub contDiff_const))).mul hf).of_le (by simp)
  convert hfin using 1
  rw [← he.iteratedDeriv_eq d, iteratedDeriv_fun_sum (fun n _ ↦ (hdiff n).contDiffAt)]

/-- Absolute moments through order `k` permit differentiation of the oscillatory integral. -/
theorem iteratedDeriv_integral_exp_mul_I {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (L : X → ℝ) (hL : Measurable L) (f : X → ℂ) (k : ℕ)
    (hi : ∀ j ≤ k, Integrable (fun x ↦ f x * (L x : ℂ) ^ j) μ) (t : ℝ) :
    iteratedDeriv k (fun u : ℝ ↦ ∫ x, f x * Complex.exp (((u * L x : ℝ) : ℂ) * Complex.I) ∂μ) t =
      Complex.I ^ k * ∫ x, f x * (L x : ℂ) ^ k * Complex.exp (((t * L x : ℝ) : ℂ) * Complex.I) ∂μ := by
  let A (j : ℕ) (u : ℝ) (x : X) :=
    (f x * (L x : ℂ) ^ j) * Complex.I ^ j * Complex.exp (((u * L x : ℝ) : ℂ) * Complex.I)
  have hnorm (j u x) : ‖A j u x‖ = ‖f x * (L x : ℂ) ^ j‖ := by
    simp only [A, norm_mul, norm_pow, Complex.norm_I, one_pow, mul_one,
      Complex.norm_exp_ofReal_mul_I]
  have hmeas (j) (hj : j ≤ k) (u : ℝ) : AEStronglyMeasurable (A j u) μ := by
    refine ((hi j hj).aestronglyMeasurable.mul_const _).mul ?_
    exact (Complex.continuous_exp.measurable.comp
      ((Complex.continuous_ofReal.measurable.comp (hL.const_mul u)).mul_const _)).aestronglyMeasurable
  have hint (j) (hj : j ≤ k) (u : ℝ) : Integrable (A j u) μ :=
    (hi j hj).norm.mono' (hmeas j hj u) (.of_forall fun x ↦ (hnorm j u x).le)
  have hder (j) (hj : j+1 ≤ k) (u : ℝ) :
      HasDerivAt (fun v ↦ ∫ x, A j v x ∂μ) (∫ x, A (j+1) u x ∂μ) u := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := univ) univ_mem
      (.of_forall (hmeas j (by omega))) (hint j (by omega) u) (hmeas _ hj u)
      (.of_forall fun x v _ ↦ (hnorm (j+1) v x).le) (hi _ hj).norm ?_).2
    refine .of_forall fun x v _ ↦ ?_
    have hd := (((hasDerivAt_id v).mul_const (L x)).ofReal_comp.mul_const Complex.I).cexp
    convert hd.const_mul ((f x * (L x : ℂ)^j) * Complex.I^j) using 1
    · simp [A]
    · simp [A, pow_succ]
      ring
  have hall (j) (hj : j ≤ k) :
      iteratedDeriv j (fun u : ℝ ↦ ∫ x, f x * Complex.exp (((u * L x : ℝ) : ℂ) * Complex.I) ∂μ) =
        fun u ↦ ∫ x, A j u x ∂μ := by
    induction j with
    | zero => simp [A]
    | succ j ih =>
      rw [iteratedDeriv_succ, ih (by omega)]
      exact funext fun u ↦ (hder j hj u).deriv
  rw [hall k le_rfl, ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun x ↦ by dsimp [A]; ring)

/-- The Fourier transform of a smooth compactly supported profile on the scaled
frequency axis has every absolute moment. Fourier inversion identifies its moments
with the derivatives in angular frequency. -/
theorem Real.fourier_window_moments (f : ℝ → ℂ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hs : HasCompactSupport f) (q : ℕ) (t : ℝ) :
    let r := 𝓕 f
    let u := fun y : ℝ ↦ r y * (Complex.exp (((t : ℂ) * Complex.I) * y) * (y : ℂ) ^ q)
    Integrable u ∧ (∫ y, u y) = (Complex.I ^ q)⁻¹ * iteratedDeriv q (fun v : ℝ ↦ f (v / (2 * π))) t := by
  intro r u
  let a := hs.toSchwartzMap hf
  let b := 𝓕 a
  have hi (p : ℕ) : Integrable (fun y : ℝ ↦ r y * (y : ℂ) ^ p) := by
    have h := b.integrable_pow_mul volume p
    refine h.mono' ((b.continuous.mul (Complex.continuous_ofReal.pow p)).aestronglyMeasurable) (.of_forall fun y ↦ ?_)
    rw [norm_mul, norm_pow, Complex.norm_real]
    exact (mul_comm _ _).le
  let phase (t y : ℝ) := Complex.exp (((t * y : ℝ) : ℂ) * Complex.I)
  have he (y : ℝ) : u y = (r y * (y : ℂ) ^ q) * phase t y := by
    change _ * (Complex.exp _ * _) = _ * Complex.exp _
    rw [show ((t : ℂ) * Complex.I) * y = ((t * y : ℝ) : ℂ) * Complex.I by push_cast; ring]
    ring
  have heq : (fun v : ℝ ↦ ∫ y, r y * phase v y) = fun v : ℝ ↦ f (v / (2 * π)) := by
    funext v
    have h := congrFun (f := 𝓕⁻ (𝓕 f)) (hf.continuous.fourierInv_fourier_eq
      a.integrable b.integrable) (v / (2 * π))
    rw [← h, Real.fourierInv_eq']
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only
    rw [smul_eq_mul, mul_comm]
    congr 1
    dsimp only [phase]
    rw [real_inner_comm, Real.inner_apply]
    congr 3
    field_simp
  rw [funext he]
  refine ⟨(hi q).norm.mono' (((hi q).aestronglyMeasurable).mul (by
    exact (show Continuous (phase t) by dsimp [phase]; fun_prop).aestronglyMeasurable)) (.of_forall fun y ↦ ?_), ?_⟩
  · simp only [phase, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, le_refl]
  · have h := iteratedDeriv_integral_exp_mul_I volume id measurable_id r q (fun i _ ↦ hi i) t
    change iteratedDeriv q (fun v ↦ ∫ y, r y * phase v y) t = _ at h
    rw [heq] at h
    rw [h, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ Complex.I_ne_zero), one_mul]
    rfl
