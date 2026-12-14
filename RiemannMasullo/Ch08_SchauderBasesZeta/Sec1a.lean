module

public import RiemannMasullo.AppB_AnalyticNT.Sec3
public import RiemannMasullo.AppB_AnalyticNT.Sec5
public import RiemannMasullo.Ch03_IdelicZeta.Sec3b

import RiemannMasullo.Ch02_AdelicTheta.Sec2a
import all RiemannMasullo.Ch03_IdelicZeta.Sec3b
import Mathlib.Analysis.Meromorphic.Complex
import RiemannMasullo.ForMathlib.Analysis.SpecialFunctions.Gaussian.Schwartz
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas

/-!
# §8.1.1–8.1.2 Almost periodic functions and S-local theta asymptotics

The finite set `S` lists the finite places. All archimedean places are included.
-/

@[expose] public noncomputable section

open Filter IsDedekindDomain MeasureTheory NumberField Set
open scoped BigOperators NNReal Topology

namespace RiemannMasullo

variable {F : Type*} [Field F] [NumberField F]

local notation "Primes" => HeightOneSpectrum (𝓞 F)
local notation "C𝔽" => IdeleClassGroup (𝓞 F) F

-- The Euler product, its reciprocal, and the upper density in (8.1.1.1),
-- (8.1.1.2), and (8.1.1.4) use the constructions of §B.5.3.

/-- Paper: Equation (8.1.1.1), p. 389.
The zero set is the union of the negatively phase-shifted lattices at unramified places. -/
theorem reciprocalPartialHeckeEulerProduct_zeros_iff (χ : PontryaginDual C𝔽)
    (S : Finset Primes) (s : ℂ) :
    reciprocalPartialHeckeEulerProduct χ S s = 0 ↔
      ∃ v ∈ S, (ideleClassNormTwist χ 0).IsUnramifiedAt v ∧
        ∃ (t : ℝ) (k : ℤ),
          let period := 2 * Real.pi / Real.log (v.asIdeal.absNorm : ℝ)
          t ∈ Ico 0 period ∧ (ideleClassNormTwist χ 0).localValue v =
            (v.asIdeal.absNorm : ℂ) ^ (-(t : ℂ) * Complex.I) ∧
          s = (((k : ℝ) * period - t : ℝ) : ℂ) * Complex.I := by
  classical
  rw [reciprocalPartialHeckeEulerProduct, Finset.prod_eq_zero_iff]
  refine exists_congr fun v ↦ and_congr_right fun _ ↦ ?_
  by_cases hv : (ideleClassNormTwist χ 0).IsUnramifiedAt v
  · rw [finiteHeckeEulerFactor, ite_eq_left hv, inv_inv, sub_eq_zero, eq_comm]
    simp only [hv, true_and]
    have hq : 1 < (v.asIdeal.absNorm : ℝ) := by exact_mod_cast HeightOneSpectrum.one_lt_absNorm v
    have hq0 : (v.asIdeal.absNorm : ℂ) ≠ 0 := by
      exact_mod_cast (zero_lt_one.trans (HeightOneSpectrum.one_lt_absNorm v)).ne'
    set L : ℝ := Real.log (v.asIdeal.absNorm : ℝ) with hL
    have hL0 : 0 < L := Real.log_pos hq
    set T : ℝ := 2 * Real.pi / L with hT
    have hT0 : 0 < T := div_pos (by positivity) hL0
    have hTL : (L : ℂ) * (T : ℂ) = 2 * Real.pi := by
      rw [hT]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hL0.ne']
    have hpow (w : ℂ) : (v.asIdeal.absNorm : ℂ) ^ w = Complex.exp ((L : ℂ) * w) := by
      rw [Complex.cpow_def_of_ne_zero hq0, ← Complex.natCast_log, ← hL]
    have hnorm : ‖(ideleClassNormTwist χ 0).localValue v‖ = 1 := by
      let hπ := (Valued.v : Valuation (v.adicCompletion F)
        (WithZero (Multiplicative ℤ))).exists_isUniformizer_of_isCyclic_of_nontrivial
      let π : (v.adicCompletion F)ˣ := Units.mk0 hπ.choose hπ.choose_spec.ne_zero
      rw [hv.localValue_eq π.val hπ.choose_spec, HeckeCharacter.restrict, MulChar.ofUnitHom_coe]
      change ‖(χ _ : ℂ) * (_ : ℂ) ^ (0 : ℂ)‖ = 1
      rw [Complex.cpow_zero, mul_one, Circle.norm_coe]
    constructor
    · intro hs
      rw [hpow (-s)] at hs
      have hval : (ideleClassNormTwist χ 0).localValue v = Complex.exp ((L : ℂ) * s) := by
        have h2 : Complex.exp ((L : ℂ) * -s) * Complex.exp ((L : ℂ) * s) = 1 := by
          rw [← Complex.exp_add]; ring_nf; exact Complex.exp_zero
        calc (ideleClassNormTwist χ 0).localValue v
            = (ideleClassNormTwist χ 0).localValue v *
                (Complex.exp ((L : ℂ) * -s) * Complex.exp ((L : ℂ) * s)) := by rw [h2, mul_one]
          _ = Complex.exp ((L : ℂ) * s) := by rw [← mul_assoc, hs, one_mul]
      have hre : s.re = 0 := by
        rw [hval, Complex.norm_exp] at hnorm
        have h0 : ((L : ℂ) * s).re = 0 := by simpa using Real.exp_eq_one_iff _ |>.mp hnorm
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at h0
        exact (mul_eq_zero.mp h0).resolve_left hL0.ne'
      have hsI : s = (s.im : ℂ) * Complex.I := Complex.ext (by simp [hre]) (by simp)
      refine ⟨⌈s.im / T⌉ * T - s.im, ⌈s.im / T⌉, ⟨?_, ?_⟩, ?_, ?_⟩
      · have := Int.le_ceil (s.im / T)
        rw [div_le_iff₀ hT0] at this
        linarith
      · have := Int.ceil_lt_add_one (s.im / T)
        rw [← sub_lt_iff_lt_add, lt_div_iff₀ hT0] at this
        linarith
      · rw [hval, hpow, Complex.exp_eq_exp_iff_exists_int]
        refine ⟨⌈s.im / T⌉, ?_⟩
        push_cast
        linear_combination (L : ℂ) * hsI + (⌈s.im / T⌉ : ℂ) * Complex.I * hTL
      · rw [show ((⌈s.im / T⌉ : ℝ) * T - (⌈s.im / T⌉ * T - s.im) : ℝ) = s.im by ring]
        exact hsI
    · rintro ⟨t, k, -, hval, hs⟩
      rw [hval, ← Complex.cpow_add _ _ hq0, hpow, hs]
      have harg : (L : ℂ) * (-(t : ℂ) * Complex.I +
          -((((k : ℝ) * T - t : ℝ) : ℂ) * Complex.I)) =
          (-k : ℤ) * (2 * Real.pi * Complex.I) := by
        push_cast
        linear_combination (-(k : ℂ) * Complex.I) * hTL
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
  · rw [finiteHeckeEulerFactor, ite_eq_right hv, inv_one]
    simp [hv]

open Classical in
/-- Paper: Equation (8.1.1.1), p. 389.
The vanishing order of the reciprocal product counts each vanishing factor once. -/
theorem reciprocalPartialHeckeEulerProduct_orderAt (χ : PontryaginDual C𝔽)
    (S : Finset Primes) (s : ℂ) :
    analyticOrderAt (reciprocalPartialHeckeEulerProduct χ S) s =
      ((S.filter fun v ↦ (ideleClassNormTwist χ 0).IsUnramifiedAt v ∧
        (ideleClassNormTwist χ 0).localValue v * (v.asIdeal.absNorm : ℂ) ^ (-s) = 1).card : ℕ∞) := by
  let g (v : Primes) (z : ℂ) : ℂ := (finiteHeckeEulerFactor χ v z)⁻¹
  have hg_an (v : Primes) : AnalyticAt ℂ (g v) s := by
    by_cases hv : (ideleClassNormTwist χ 0).IsUnramifiedAt v
    · have hq0 : (v.asIdeal.absNorm : ℂ) ≠ 0 := by
        exact_mod_cast (zero_lt_one.trans (HeightOneSpectrum.one_lt_absNorm v)).ne'
      have hfun : g v = fun z ↦
          1 - (ideleClassNormTwist χ 0).localValue v *
            Complex.exp (-((Real.log (v.asIdeal.absNorm : ℝ) : ℂ) * z)) := by
        funext z
        simp only [g, finiteHeckeEulerFactor, ite_eq_left hv, inv_inv]
        rw [Complex.cpow_def_of_ne_zero hq0, ← Complex.natCast_log]
        congr 3; ring
      rw [hfun]
      exact (show Differentiable ℂ _ by fun_prop).analyticAt s
    · have hfun : g v = fun _ ↦ 1 := funext fun z ↦ by
        simp [g, finiteHeckeEulerFactor, hv]
      rw [hfun]
      exact analyticAt_const
  have hprod : ∀ T : Finset Primes,
      AnalyticAt ℂ (fun z ↦ ∏ v ∈ T, g v z) s ∧
        analyticOrderAt (fun z ↦ ∏ v ∈ T, g v z) s = ∑ v ∈ T, analyticOrderAt (g v) s := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty, Finset.sum_empty]
      exact ⟨analyticAt_const, analyticOrderAt_eq_zero.mpr (Or.inr one_ne_zero)⟩
    | @insert a T ha ih =>
      have heq : (fun z ↦ ∏ v ∈ insert a T, g v z) = g a * fun z ↦ ∏ v ∈ T, g v z := by
        funext z; exact Finset.prod_insert ha
      rw [heq, Finset.sum_insert ha]
      exact ⟨(hg_an a).mul ih.1, (analyticOrderAt_mul (hg_an a) ih.1).trans (congrArg _ ih.2)⟩
  have hfac (v : Primes) : analyticOrderAt (g v) s =
      if (ideleClassNormTwist χ 0).IsUnramifiedAt v ∧
          (ideleClassNormTwist χ 0).localValue v * (v.asIdeal.absNorm : ℂ) ^ (-s) = 1 then
        (1 : ℕ∞) else 0 := by
    by_cases hv : (ideleClassNormTwist χ 0).IsUnramifiedAt v
    · have hq : 1 < (v.asIdeal.absNorm : ℝ) := by exact_mod_cast HeightOneSpectrum.one_lt_absNorm v
      have hq0 : (v.asIdeal.absNorm : ℂ) ≠ 0 := by
        exact_mod_cast (zero_lt_one.trans (HeightOneSpectrum.one_lt_absNorm v)).ne'
      set L : ℝ := Real.log (v.asIdeal.absNorm : ℝ)
      have hfun : g v = fun z ↦
          1 - (ideleClassNormTwist χ 0).localValue v * Complex.exp (-((L : ℂ) * z)) := by
        funext z
        simp only [g, finiteHeckeEulerFactor, ite_eq_left hv, inv_inv]
        rw [Complex.cpow_def_of_ne_zero hq0, ← Complex.natCast_log]
        congr 3; ring
      have hd : HasDerivAt (g v) ((ideleClassNormTwist χ 0).localValue v *
          Complex.exp (-((L : ℂ) * s)) * (L : ℂ)) s := by
        rw [hfun]
        have h1 : HasDerivAt (fun z : ℂ ↦ -((L : ℂ) * z)) (-(L : ℂ)) s := by
          simpa using ((hasDerivAt_id s).const_mul (L : ℂ)).fun_neg
        have h2 := ((h1.cexp).const_mul ((ideleClassNormTwist χ 0).localValue v)).const_sub 1
        refine h2.congr_deriv ?_
        ring
      by_cases h1 : (ideleClassNormTwist χ 0).localValue v * (v.asIdeal.absNorm : ℂ) ^ (-s) = 1
      · rw [ite_eq_left ⟨hv, h1⟩]
        have hgs : g v s = 0 := by
          simp [g, finiteHeckeEulerFactor, hv, h1]
        have hexp : (ideleClassNormTwist χ 0).localValue v * Complex.exp (-((L : ℂ) * s)) = 1 :=
          (sub_eq_zero.mp (by simpa [hfun] using hgs)).symm
        refine (hg_an v).analyticOrderAt_eq_one_of_zero_deriv_ne_zero hgs ?_
        rw [hd.deriv, hexp, one_mul]
        exact Complex.ofReal_ne_zero.mpr (Real.log_pos hq).ne'
      · rw [ite_eq_right (fun h ↦ h1 h.2)]
        refine analyticOrderAt_eq_zero.mpr (Or.inr ?_)
        simp [g, finiteHeckeEulerFactor, hv, sub_ne_zero, Ne.symm h1]
    · rw [ite_eq_right (fun h ↦ hv h.1)]
      refine analyticOrderAt_eq_zero.mpr (Or.inr ?_)
      simp [g, finiteHeckeEulerFactor, hv]
  change analyticOrderAt (fun z ↦ ∏ v ∈ S, g v z) s = _
  rw [(hprod S).2, Finset.sum_congr rfl fun v _ ↦ hfac v, Finset.sum_boole]

/-- A factor `1 - u r` with `r ∈ [m, M]` and `0 < m` has norm at least
`max (m |Im u|) (1 - M max (Re u) 0)`, a continuous function of `u` alone. -/
private theorem exists_heights_reciprocalPartialHeckeEulerProduct_strip_boundedBelow_factor
    (u : ℂ) {m M r : ℝ} (hm : 0 < m) (hr : r ∈ Icc m M) :
    max (m * |u.im|) (1 - M * max u.re 0) ≤ ‖1 - u * (r : ℂ)‖ := by
  have hr0 : 0 ≤ r := hm.le.trans hr.1
  refine max_le ?_ ?_
  · calc m * |u.im| ≤ r * |u.im| := mul_le_mul_of_nonneg_right hr.1 (abs_nonneg _)
      _ = |(1 - u * (r : ℂ)).im| := by
          simp [abs_mul, abs_of_nonneg hr0, mul_comm]
      _ ≤ ‖1 - u * (r : ℂ)‖ := Complex.abs_im_le_norm _
  · have h1 : r * u.re ≤ r * max u.re 0 := mul_le_mul_of_nonneg_left (le_max_left _ _) hr0
    have h2 : r * max u.re 0 ≤ M * max u.re 0 :=
      mul_le_mul_of_nonneg_right hr.2 (le_max_right _ _)
    calc 1 - M * max u.re 0 ≤ 1 - u.re * r := by nlinarith
      _ = (1 - u * (r : ℂ)).re := by simp
      _ ≤ ‖1 - u * (r : ℂ)‖ := Complex.re_le_norm _

private theorem exists_heights_reciprocalPartialHeckeEulerProduct_strip_boundedBelow_eventually_pos
    (z : ℂ) {ω m M : ℝ} (hω : ω ≠ 0) (hm : 0 < m) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < max (m * |(z * (Circle.exp (t * ω) : ℂ)).im|)
      (1 - M * max (z * (Circle.exp (t * ω) : ℂ)).re 0) := by
  have hc : Continuous (fun t : ℝ ↦ max (m * |(z * (Circle.exp (t * ω) : ℂ)).im|)
      (1 - M * max (z * (Circle.exp (t * ω) : ℂ)).re 0)) := by fun_prop
  by_cases h0 : 0 < max (m * |z.im|) (1 - M * max z.re 0)
  · have h0' : 0 < (fun t : ℝ ↦ max (m * |(z * (Circle.exp (t * ω) : ℂ)).im|)
        (1 - M * max (z * (Circle.exp (t * ω) : ℂ)).re 0)) 0 := by simpa using h0
    exact ((hc.tendsto 0).mono_left nhdsWithin_le_nhds).eventually (lt_mem_nhds h0')
  · rw [not_lt, max_le_iff] at h0
    have him : z.im = 0 := by
      have := h0.1
      have : |z.im| ≤ 0 := by nlinarith [abs_nonneg z.im]
      exact abs_nonpos_iff.mp this
    have hre : 0 < z.re := by
      by_contra h
      rw [max_eq_right (not_lt.mp h)] at h0
      linarith [h0.2]
    have hI : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo 0 (Real.pi / |ω|) :=
      Ioo_mem_nhdsGT (by positivity)
    filter_upwards [hI] with t ht
    apply lt_max_of_lt_left
    apply mul_pos hm
    apply abs_pos.mpr
    rw [Circle.coe_exp, Complex.mul_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, him, zero_mul, add_zero]
    refine mul_ne_zero hre.ne' ?_
    have hω' : 0 < |ω| := abs_pos.mpr hω
    have hlt : |t * ω| < Real.pi := by
      rw [abs_mul, abs_of_pos ht.1]
      have := ht.2
      rwa [lt_div_iff₀ hω'] at this
    intro hs
    rw [Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [neg_abs_le (t * ω)])
      (lt_of_le_of_lt (le_abs_self _) hlt)] at hs
    exact (mul_ne_zero ht.1.ne' hω) hs

private theorem exists_heights_reciprocalPartialHeckeEulerProduct_strip_boundedBelow_phaseShift
    {ι : Type*} [Fintype ι] (a : ι → ℂ) (ω : ι → ℝ) (hω : ∀ i, ω i ≠ 0) (m M : ι → ℝ)
    (hm : ∀ i, 0 < m i) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : ι → Circle, ∃ t ∈ Ioo (0 : ℝ) 1, ∀ r : ι → ℝ,
      (∀ i, r i ∈ Icc (m i) (M i)) →
      c ≤ ‖∏ i, (1 - a i * (x i : ℂ) * (Circle.exp (t * ω i) : ℂ) * (r i : ℂ))‖ := by
  classical
  let h (i : ι) (u : ℂ) : ℝ := max (m i * |u.im|) (1 - M i * max u.re 0)
  let Q (t : ℝ) (x : ι → Circle) : ℝ :=
    ∏ i, h i (a i * (x i : ℂ) * (Circle.exp (t * ω i) : ℂ))
  have hQ (t : ℝ) : Continuous (Q t) := by
    dsimp [Q, h]
    fun_prop
  have hshift (x : ι → Circle) : ∃ t ∈ Ioo (0 : ℝ) 1, 0 < Q t x := by
    have hI : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
    obtain ⟨t, ht, hf⟩ := (hI.and (eventually_all.mpr fun i ↦
      exists_heights_reciprocalPartialHeckeEulerProduct_strip_boundedBelow_eventually_pos
        (a i * x i) (M := M i) (hω i) (hm i))).exists
    exact ⟨t, ht, Finset.prod_pos fun i _ ↦ hf i⟩
  choose t ht hpos using hshift
  let d (x : ι → Circle) := Q (t x) x / 2
  let U (x : ι → Circle) := {y | d x < Q (t x) y}
  have hU (x) : U x ∈ 𝓝 x :=
    (isOpen_lt continuous_const (hQ (t x))).mem_nhds (half_lt_self (hpos x))
  obtain ⟨s, hs⟩ := CompactSpace.elim_nhds_subcover U hU
  have cover (y : ι → Circle) : ∃ x ∈ s, y ∈ U x := by
    have : y ∈ ⋃ x ∈ s, U x := hs ▸ mem_univ y
    simpa only [mem_iUnion, exists_prop] using this
  obtain ⟨x, hx, _⟩ := cover 1
  obtain ⟨z, _, hz⟩ := s.exists_min_image d ⟨x, hx⟩
  refine ⟨d z, half_pos (hpos z), fun y ↦ ?_⟩
  obtain ⟨x, hx, hy⟩ := cover y
  refine ⟨t x, ht x, fun r hr ↦ (hz x hx).trans ((le_of_lt hy).trans ?_)⟩
  rw [norm_prod]
  exact Finset.prod_le_prod₀ (fun i _ ↦ le_max_of_le_left (mul_nonneg (hm i).le (abs_nonneg _)))
    fun i _ ↦ exists_heights_reciprocalPartialHeckeEulerProduct_strip_boundedBelow_factor
      _ (hm i) (hr i)

/-- Paper: Lemma 8.1.1.1, p. 391.
Strictly increasing heights escape on both tails with at most linear growth. At these
heights the reciprocal Euler polynomial is bounded away from zero throughout the strip. -/
theorem exists_heights_reciprocalPartialHeckeEulerProduct_strip_boundedBelow
    (S : Finset Primes)
    (χ : PontryaginDual C𝔽) (_hχ : ideleClassNormTwist χ 0 ∈ unramifiedOutside F S)
    {δ : ℝ} (_hδ : 0 < δ) :
    ∃ (c : ℝ) (T : ℤ → ℝ), 0 < c ∧ StrictMono T ∧
      (∀ k, 0 ≤ k → 0 < T k) ∧ (∀ k, k < 0 → T k < 0) ∧
      Tendsto (fun k ↦ |T k|) (comap (abs : ℤ → ℤ) atTop) atTop ∧
      Asymptotics.IsBigO (comap (abs : ℤ → ℤ) atTop) T (fun k : ℤ ↦ 1 + |(k : ℝ)|) ∧
      ∀ k : ℤ, ∀ σ ∈ Icc (-δ) (1 + δ),
        c ≤ ‖reciprocalPartialHeckeEulerProduct χ S ((σ : ℂ) + (T k : ℂ) * Complex.I)‖ := by
  classical
  let q (v : S) : ℝ := (v.val.asIdeal.absNorm : ℝ)
  have hq1 (v : S) : 1 < q v := by
    dsimp only [q]; exact_mod_cast HeightOneSpectrum.one_lt_absNorm v.val
  let a (v : S) : ℂ := if (ideleClassNormTwist χ 0).IsUnramifiedAt v.val then
    (ideleClassNormTwist χ 0).localValue v.val else 0
  let ω (v : S) := -Real.log (q v)
  let phase (r : ℝ) (v : S) := Circle.exp (r * ω v)
  have hω (v : S) : ω v ≠ 0 := neg_ne_zero.mpr (Real.log_pos (hq1 v)).ne'
  have hpow (σ r : ℝ) (v : S) :
      (v.val.asIdeal.absNorm : ℂ) ^ (-((σ : ℂ) + (r : ℂ) * Complex.I)) =
        (phase r v : ℂ) * ((q v ^ (-σ) : ℝ) : ℂ) := by
    have hq : (v.val.asIdeal.absNorm : ℂ) ≠ 0 := by
      exact_mod_cast (zero_lt_one.trans (HeightOneSpectrum.one_lt_absNorm v.val)).ne'
    rw [Complex.cpow_def_of_ne_zero hq, ← Complex.natCast_log, Circle.coe_exp,
      Real.rpow_def_of_pos (zero_lt_one.trans (hq1 v)), Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    dsimp [ω, q]
    push_cast
    ring
  have hfac (σ r t : ℝ) (v : S) :
      (finiteHeckeEulerFactor χ v.val ((σ : ℂ) + ((r + t : ℝ) : ℂ) * Complex.I))⁻¹ =
        1 - a v * (phase r v : ℂ) * (Circle.exp (t * ω v) : ℂ) * ((q v ^ (-σ) : ℝ) : ℂ) := by
    by_cases hv : (ideleClassNormTwist χ 0).IsUnramifiedAt v.val
    · rw [finiteHeckeEulerFactor, ite_eq_left hv, inv_inv, hpow]
      simp only [a, ite_eq_left hv, phase, add_mul, Circle.exp_add, Circle.coe_mul]
      ring
    · rw [finiteHeckeEulerFactor, ite_eq_right hv]
      simp [a, hv]
  obtain ⟨c, hc, hshift⟩ :=
    exists_heights_reciprocalPartialHeckeEulerProduct_strip_boundedBelow_phaseShift
      a ω hω (fun v ↦ q v ^ (-(1 + δ))) (fun v ↦ q v ^ δ)
      (fun v ↦ Real.rpow_pos_of_pos (zero_lt_one.trans (hq1 v)) _)
  choose t ht hbound using fun k : ℤ ↦ hshift (phase k)
  let T (k : ℤ) : ℝ := k + t k
  have hI (k : ℤ) : T k ∈ Ioo (k : ℝ) ((k : ℝ) + 1) :=
    ⟨lt_add_of_pos_right _ (ht k).1, add_lt_add_right (ht k).2 _⟩
  refine ⟨c, T, hc, ?_, ?_, ?_, ?_, ?_, fun k σ hσ ↦ ?_⟩
  · apply strictMono_int_of_lt_succ
    intro k
    exact (hI k).2.trans (by simpa only [Int.cast_add, Int.cast_one] using (hI (k + 1)).1)
  · intro k hk
    exact (show 0 ≤ (k : ℝ) by exact_mod_cast hk).trans_lt (hI k).1
  · intro k hk
    have h : (k : ℝ) + 1 ≤ 0 := by exact_mod_cast (show k + 1 ≤ 0 by omega)
    exact (hI k).2.trans_le h
  · have hlim : Tendsto (fun k : ℤ ↦ ((|k| : ℤ) : ℝ)) (comap (abs : ℤ → ℤ) atTop) atTop :=
      tendsto_intCast_atTop_atTop.comp tendsto_comap
    refine tendsto_atTop_mono (fun k ↦ ?_) (tendsto_atTop_add_const_right _ (-1) hlim)
    rw [Int.cast_abs]
    have h := abs_sub_abs_le_abs_sub (k : ℝ) (T k)
    rw [abs_of_nonpos (sub_nonpos.mpr (hI k).1.le)] at h
    linarith [(hI k).2]
  · refine Asymptotics.isBigO_iff.mpr ⟨1, .of_forall fun k ↦ ?_⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 1 + |(k : ℝ)|),
      one_mul]
    calc |T k| ≤ |(k : ℝ)| + |t k| := abs_add_le _ _
         _ ≤ 1 + |(k : ℝ)| := by rw [abs_of_pos (ht k).1]; linarith [(ht k).2]
  · have hr (v : S) : q v ^ (-σ) ∈ Icc (q v ^ (-(1 + δ))) (q v ^ δ) :=
      ⟨Real.rpow_le_rpow_of_exponent_le (hq1 v).le (by linarith [hσ.2]),
        Real.rpow_le_rpow_of_exponent_le (hq1 v).le (by linarith [hσ.1])⟩
    have h := hbound k (fun v ↦ q v ^ (-σ)) hr
    rw [reciprocalPartialHeckeEulerProduct, ← Finset.prod_coe_sort]
    simpa only [T, hfac] using h

/-- Paper: Lemma 8.1.1.1, p. 393.
The same heights estimate applies to arbitrary unitary uniformizer values at a finite set
of unramified places. -/
theorem exists_heights_localEulerPolynomial_strip_boundedBelow
    (U : Finset Primes) (u : U → Circle) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (d : ℝ) (T : ℤ → ℝ), 0 < d ∧ StrictMono T ∧
      (∀ k, 0 ≤ k → 0 < T k) ∧ (∀ k, k < 0 → T k < 0) ∧
      Tendsto T atBot atBot ∧ Tendsto T atTop atTop ∧
      Asymptotics.IsBigO (comap (abs : ℤ → ℤ) atTop) T (fun k : ℤ ↦ 1 + |(k : ℝ)|) ∧
      ∀ k : ℤ, ∀ σ ∈ Icc (-δ) (1 + δ), d ≤ ‖∏ v : U,
        (1 - (u v : ℂ) * (v.val.asIdeal.absNorm : ℂ) ^ (-((σ : ℂ) + (T k : ℂ) * Complex.I)))‖ := by
  classical
  have _ := hδ
  let q (v : U) : ℝ := (v.val.asIdeal.absNorm : ℝ)
  have hq1 (v : U) : 1 < q v := by
    dsimp only [q]; exact_mod_cast HeightOneSpectrum.one_lt_absNorm v.val
  let a (v : U) : ℂ := (u v : ℂ)
  let ω (v : U) : ℝ := -Real.log (q v)
  let phase (r : ℝ) (v : U) := Circle.exp (r * ω v)
  have hω (v : U) : ω v ≠ 0 := neg_ne_zero.mpr (Real.log_pos (hq1 v)).ne'
  have hpow (σ r : ℝ) (v : U) :
      (v.val.asIdeal.absNorm : ℂ) ^ (-((σ : ℂ) + (r : ℂ) * Complex.I)) =
        (phase r v : ℂ) * ((q v ^ (-σ) : ℝ) : ℂ) := by
    have hq : (v.val.asIdeal.absNorm : ℂ) ≠ 0 := by
      exact_mod_cast (zero_lt_one.trans (HeightOneSpectrum.one_lt_absNorm v.val)).ne'
    rw [Complex.cpow_def_of_ne_zero hq, ← Complex.natCast_log, Circle.coe_exp,
      Real.rpow_def_of_pos (zero_lt_one.trans (hq1 v)), Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    dsimp [ω, q]
    push_cast
    ring
  have hfac (σ r t : ℝ) (v : U) :
      1 - (u v : ℂ) * (v.val.asIdeal.absNorm : ℂ) ^ (-((σ : ℂ) + ((r + t : ℝ) : ℂ) * Complex.I)) =
        1 - a v * (phase r v : ℂ) * (Circle.exp (t * ω v) : ℂ) * ((q v ^ (-σ) : ℝ) : ℂ) := by
    rw [hpow]
    simp only [a, phase, add_mul, Circle.exp_add, Circle.coe_mul]
    ring
  obtain ⟨d, hd, hshift⟩ :=
    exists_heights_reciprocalPartialHeckeEulerProduct_strip_boundedBelow_phaseShift
      a ω hω (fun v ↦ q v ^ (-(1 + δ))) (fun v ↦ q v ^ δ)
      (fun v ↦ Real.rpow_pos_of_pos (zero_lt_one.trans (hq1 v)) _)
  choose t ht hbound using fun k : ℤ ↦ hshift (phase k)
  let T (k : ℤ) : ℝ := k + t k
  have hI (k : ℤ) : T k ∈ Ioo (k : ℝ) ((k : ℝ) + 1) :=
    ⟨lt_add_of_pos_right _ (ht k).1, add_lt_add_right (ht k).2 _⟩
  refine ⟨d, T, hd, ?_, ?_, ?_, ?_, ?_, ?_, fun k σ hσ ↦ ?_⟩
  · apply strictMono_int_of_lt_succ
    intro k
    exact (hI k).2.trans (by simpa only [Int.cast_add, Int.cast_one] using (hI (k + 1)).1)
  · intro k hk
    exact (show 0 ≤ (k : ℝ) by exact_mod_cast hk).trans_lt (hI k).1
  · intro k hk
    have h : (k : ℝ) + 1 ≤ 0 := by exact_mod_cast (show k + 1 ≤ 0 by omega)
    exact (hI k).2.trans_le h
  · refine tendsto_atBot_mono (fun k ↦ (hI k).2.le) ?_
    refine tendsto_atBot_add_const_right _ 1 (tendsto_atBot_atBot.mpr fun b ↦ ⟨⌊b⌋, fun k hk ↦ ?_⟩)
    exact (show (k : ℝ) ≤ (⌊b⌋ : ℝ) by exact_mod_cast hk).trans (Int.floor_le b)
  · exact tendsto_atTop_mono (fun k ↦ (hI k).1.le) tendsto_intCast_atTop_atTop
  · refine Asymptotics.isBigO_iff.mpr ⟨1, .of_forall fun k ↦ ?_⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 1 + |(k : ℝ)|),
      one_mul]
    calc |T k| ≤ |(k : ℝ)| + |t k| := abs_add_le _ _
         _ ≤ 1 + |(k : ℝ)| := by rw [abs_of_pos (ht k).1]; linarith [(ht k).2]
  · have hr (v : U) : q v ^ (-σ) ∈ Icc (q v ^ (-(1 + δ))) (q v ^ δ) :=
      ⟨Real.rpow_le_rpow_of_exponent_le (hq1 v).le (by linarith [hσ.2]),
        Real.rpow_le_rpow_of_exponent_le (hq1 v).le (by linarith [hσ.1])⟩
    have h := hbound k (fun v ↦ q v ^ (-σ)) hr
    simpa only [T, hfac] using h

section SLocal

variable {S : Finset (HeightOneSpectrum (𝓞 F))}

local notation "Jₛ" => SIdeleQuotient F S
local notation "ℬₛ" => SchwartzBruhat (Multiplicative (SAdeleRing F S))
local notation "mₛ" => sIdeleQuotientNorm F S
local notation "twistₛ" => quasiCharacterNormTwist (G := Jₛ) mₛ
  (IsProperMap.continuous (isProperMap_sIdeleQuotientNorm F S))
local notation "zetaGerm(" f "," c ")" => fun z ↦ sLocalIdelicZFunction f (twistₛ c z)

/-- Paper: Definition 8.1.2.1, p. 394.
The polar S-multiplicity is the order of the pole of the continued zeta function at `c`.
It is zero at every point without a pole, including when the germ vanishes identically. -/
def sLocalPolarMultiplicity (f : ℬₛ) (c : QuasiCharacter Jₛ) : ℕ :=
  (-(meromorphicOrderAt (zetaGerm(f, c)) 0).untop₀).toNat

/-- Paper: Definition 8.1.2.1, p. 394.
The multiplicity vanishes exactly at the quasi-characters with nonnegative meromorphic order. -/
theorem sLocalPolarMultiplicity_eq_zero_iff (f : ℬₛ) (c : QuasiCharacter Jₛ) :
    sLocalPolarMultiplicity f c = 0 ↔
      0 ≤ meromorphicOrderAt (zetaGerm(f, c)) 0 := by
  unfold sLocalPolarMultiplicity
  generalize meromorphicOrderAt (zetaGerm(f, c)) 0 = o
  induction o using WithTop.recTopCoe with
  | top => simp
  | coe n => simp

/-- Paper: Definition 8.1.2.1, p. 394.
The integer-indexed Laurent coefficient is computed in the norm-twist coordinate centered
at `c`, by taking the residue after shifting the desired power to exponent minus one. -/
def sLocalZLaurentCoeff (f : ℬₛ) (c : QuasiCharacter Jₛ) (m : ℤ) : ℂ :=
  complexResidue (fun z ↦ sLocalIdelicZFunction f (twistₛ c z) / z ^ (m + 1)) 0

/-- Circle integrals of `g z / z ^ (k + 1)` over small circles, for `g = z ^ (-N) * h`. -/
private theorem sLocalZLaurentCoeff_hasLaurentSeries_circleIntegral {g h : ℂ → ℂ} {N : ℕ}
    {R : ℝ≥0} (hR : 0 < R)
    (hh : DifferentiableOn ℂ h (Metric.closedBall 0 R))
    (hg : ∀ z, z ≠ 0 → g z = z ^ (-(N : ℤ)) * h z) (k : ℤ) {r : ℝ} (hr : r ∈ Ioo 0 (R : ℝ)) :
    circleIntegral (fun z ↦ g z / z ^ (k + 1)) 0 r / (2 * (Real.pi : ℂ) * Complex.I) =
      if (-(N : ℤ)) ≤ k then cauchyPowerSeries h 0 R (k + N).toNat (fun _ ↦ 1) else 0 := by
  have hr0 : (0 : ℝ) < r := hr.1
  have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hsub : Metric.closedBall (0 : ℂ) r ⊆ Metric.closedBall 0 R :=
    Metric.closedBall_subset_closedBall hr.2.le
  have hne : ∀ z ∈ Metric.sphere (0 : ℂ) r, z ≠ 0 := fun z hz h0 ↦ by
    rw [h0, mem_sphere_zero_iff_norm, norm_zero] at hz; exact hr0.ne hz
  split_ifs with hk
  · obtain ⟨j, hj⟩ : ∃ j : ℕ, k + N = j := ⟨(k + N).toNat, (Int.toNat_of_nonneg (by omega)).symm⟩
    rw [hj, Int.toNat_natCast]
    let r' : ℝ≥0 := ⟨r, hr0.le⟩
    have hp1 : HasFPowerSeriesOnBall h (cauchyPowerSeries h 0 r') 0 r' :=
      (hh.mono hsub).hasFPowerSeriesOnBall (by exact_mod_cast hr0)
    have hp2 : HasFPowerSeriesOnBall h (cauchyPowerSeries h 0 R) 0 R := hh.hasFPowerSeriesOnBall hR
    rw [← hp1.hasFPowerSeriesAt.eq_formalMultilinearSeries hp2.hasFPowerSeriesAt,
      cauchyPowerSeries_apply, smul_eq_mul, inv_mul_eq_div]
    congr 1
    refine circleIntegral.integral_congr hr0.le fun z hz ↦ ?_
    have hz := hne z hz
    simp only [sub_zero, smul_eq_mul, hg z hz]
    have hk' : k + 1 = (j : ℤ) + 1 - N := by omega
    rw [hk', zpow_sub₀ hz, zpow_neg, zpow_add_one₀ hz, zpow_natCast, zpow_natCast]
    field_simp
    rw [one_div, inv_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hz), mul_one]
  · rw [div_eq_zero_iff]
    left
    obtain ⟨m, hm⟩ : ∃ m : ℕ, -(N : ℤ) - (k + 1) = m := ⟨(-(N : ℤ) - (k + 1)).toNat,
      (Int.toNat_of_nonneg (by omega)).symm⟩
    have hd : DifferentiableOn ℂ (fun z ↦ z ^ m * h z) (Metric.closedBall 0 r) :=
      ((differentiable_pow m).differentiableOn).mul (hh.mono hsub)
    rw [circleIntegral.integral_congr hr0.le (g := fun z ↦ z ^ m * h z) fun z hz ↦ ?_]
    · exact Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hr0.le countable_empty
        hd.continuousOn fun z hz ↦ hd.differentiableAt
          (mem_of_superset (Metric.isOpen_ball.mem_nhds hz.1) Metric.ball_subset_closedBall)
    · have hz := hne z hz
      simp only [hg z hz]
      rw [← zpow_natCast, ← hm, zpow_sub₀ hz]
      field_simp

/-- A germ meromorphic at zero has the Laurent series given by its residue coefficients. -/
private theorem sLocalZLaurentCoeff_hasLaurentSeries_of_meromorphicAt {g : ℂ → ℂ}
    (hg : MeromorphicAt g 0) :
    HasVectorLaurentSeriesAt g 0 (fun k ↦ complexResidue (fun z ↦ g z / z ^ (k + 1)) 0) := by
  obtain ⟨N, hN⟩ := hg
  let h : ℂ → ℂ := fun z ↦ (z - 0) ^ N • g z
  obtain ⟨R₀, hR₀, hR₀h⟩ := hN.exists_ball_analyticOnNhd
  let R : ℝ≥0 := ⟨R₀ / 2, by positivity⟩
  have hR : (0 : ℝ≥0) < R := by
    change (0 : ℝ) < R₀ / 2; positivity
  have hRR : (R : ℝ) < R₀ := by change R₀ / 2 < R₀; linarith
  have hh : DifferentiableOn ℂ h (Metric.closedBall 0 R) := fun z hz ↦
    (hR₀h z (Metric.closedBall_subset_ball hRR hz)).differentiableAt.differentiableWithinAt
  have hgh : ∀ z, z ≠ 0 → g z = z ^ (-(N : ℤ)) * h z := fun z hz ↦ by
    simp only [h, sub_zero, smul_eq_mul, zpow_neg, zpow_natCast]
    field_simp
  let p := cauchyPowerSeries h 0 R
  have hp : HasFPowerSeriesOnBall h p 0 R := hh.hasFPowerSeriesOnBall hR
  have hcoef (k : ℤ) : complexResidue (fun z ↦ g z / z ^ (k + 1)) 0 =
      if (-(N : ℤ)) ≤ k then p (k + N).toNat (fun _ ↦ 1) else 0 := by
    refine (tendsto_const_nhds.congr' ?_).limUnder_eq
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < R from hR)] with r hr
    exact (sLocalZLaurentCoeff_hasLaurentSeries_circleIntegral hR hh hgh k hr).symm
  refine ⟨-(N : ℤ), R, hR, fun k hk ↦ ?_, ?_⟩
  · beta_reduce
    rw [hcoef, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hk)]
  intro K hK hKc
  have hK0 : ∀ w ∈ K, w ≠ 0 := fun w hw ↦ (hK hw).2
  obtain ⟨r', hr', hKr'⟩ := exists_pos_lt_subset_ball (show (0 : ℝ) < R from hR) hKc.isClosed
    (fun w hw ↦ (hK hw).1)
  let r'' : ℝ≥0 := ⟨r', hr'.1.le⟩
  have hU := hp.tendstoUniformlyOn (r' := r'') (by exact_mod_cast hr'.2)
  obtain ⟨C, hC⟩ : ∃ C, ∀ w ∈ K, ‖w ^ (-(N : ℤ))‖ ≤ C :=
    hKc.exists_bound_of_continuousOn (fun w hw ↦
      (continuousAt_zpow₀ _ _ (Or.inl (hK0 w hw))).continuousWithinAt)
  have hsum (n : ℕ) (w : ℂ) (hw : w ≠ 0) :
      ∑ j ∈ Finset.range n, (w - 0) ^ (-(N : ℤ) + (j : ℤ)) •
        complexResidue (fun z ↦ g z / z ^ (-(N : ℤ) + (j : ℤ) + 1)) 0 =
        w ^ (-(N : ℤ)) * p.partialSum n w := by
    rw [FormalMultilinearSeries.partialSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff (z := w), hcoef,
      ite_eq_left_iff.mpr fun h ↦ absurd (show -(N : ℤ) ≤ -(N : ℤ) + j by omega) h,
      show (-(N : ℤ) + j + N).toNat = j by omega, sub_zero, zpow_add₀ hw, zpow_natCast,
      smul_eq_mul, smul_eq_mul, FormalMultilinearSeries.coeff, mul_assoc]
    rfl
  rw [IsUniformAddGroup.rightUniformSpace_eq, Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hC' : 0 < max C 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hU (ε / max C 1) (div_pos hε hC')] with n hn
  intro w hw
  have hwb : w ∈ Metric.ball (0 : ℂ) r'' := hKr' hw
  have h1 := hn w hwb
  rw [zero_add] at h1
  rw [hsum n w (hK0 w hw), hgh w (hK0 w hw), dist_eq_norm, ← mul_sub, norm_mul, ← dist_eq_norm]
  calc ‖w ^ (-(N : ℤ))‖ * dist (h w) (p.partialSum n w)
      ≤ max C 1 * dist (h w) (p.partialSum n w) :=
        mul_le_mul_of_nonneg_right ((hC w hw).trans (le_max_left _ _)) dist_nonneg
    _ < max C 1 * (ε / max C 1) := mul_lt_mul_of_pos_left h1 hC'
    _ = ε := by field_simp

/-- Every S-local quasi-character is a norm twist of a unitary character, so its norm-twist
line is a translate of a unitary chart. -/
private theorem sLocalZLaurentCoeff_hasLaurentSeries_chart (c : QuasiCharacter Jₛ) :
    ∃ (χ : PontryaginDual Jₛ) (s : ℂ), ∀ z : ℂ, twistₛ c z =
      twistₛ ((⟨Circle.coeHom, continuous_subtype_val⟩ : Circle →ₜ* ℂ).comp χ) (s + z) := by
  let : LocallyCompactSpace (SAdeleRing F S)ˣ := (sIdeleGroup_description F S).2.2.1
  have := isClosed_sProjectedDiagonal (F := F) (S := S)
  have hp := isProperMap_sIdeleQuotientNorm F S
  have hne : ∃ g, mₛ g ≠ 1 := by
    obtain ⟨τ, hτ⟩ := sIdeleQuotientNorm_exists_section F S
    obtain ⟨t, ht⟩ := exists_ne (1 : ℝ≥0ˣ)
    exact ⟨τ t, (hτ t).trans_ne ht⟩
  let a := quasiCharacterAbscissa mₛ hp hne c
  let d := twistₛ c (-(a : ℂ))
  have hrad (g : Jₛ) : (((mₛ g : ℝ≥0) : ℝ) : ℂ) ^ (a : ℂ) = (‖c g‖ : ℂ) := by
    rw [← Complex.ofReal_cpow (NNReal.coe_nonneg _) a,
      norm_quasiCharacter_eq_rpow_abscissa mₛ hp hne]
  have hd (g : Jₛ) : d g = c g / (‖c g‖ : ℂ) := by
    change c g * _ ^ (-(a : ℂ)) = _
    rw [Complex.cpow_neg, hrad, div_eq_mul_inv]
  have hn (g : Jₛ) : ‖c g‖ ≠ 0 := norm_ne_zero_iff.mpr ((Group.isUnit g).map c).ne_zero
  let χ : PontryaginDual Jₛ :=
    { toFun := fun g ↦ ⟨d g, mem_sphere_zero_iff_norm.mpr (by
        rw [hd, norm_div, Complex.norm_of_nonneg (norm_nonneg _), div_self (hn g)])⟩
      map_one' := Subtype.ext d.map_one
      map_mul' x y := Subtype.ext (d.map_mul x y)
      continuous_toFun := d.continuous.subtype_mk _ }
  refine ⟨χ, (a : ℂ), fun z ↦ ContinuousMonoidHom.ext fun g ↦ ?_⟩
  have hN : (((mₛ g : ℝ≥0) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (NNReal.coe_ne_zero.mpr (mₛ g).ne_zero)
  change c g * (((mₛ g : ℝ≥0) : ℝ) : ℂ) ^ z =
    d g * (((mₛ g : ℝ≥0) : ℝ) : ℂ) ^ ((a : ℂ) + z)
  rw [hd, Complex.cpow_add _ _ hN, hrad, ← mul_assoc, div_mul_cancel₀ _
    (Complex.ofReal_ne_zero.mpr (hn g))]

/-- Paper: Definition 8.1.2.1, p. 394.
The coefficient sequence gives a Laurent expansion of the centered zeta germ, with partial
sums converging uniformly on compact subsets of a punctured disc. -/
theorem sLocalZLaurentCoeff_hasLaurentSeries (f : ℬₛ) (c : QuasiCharacter Jₛ) :
    HasVectorLaurentSeriesAt (zetaGerm(f, c)) 0 (sLocalZLaurentCoeff f c) := by
  obtain ⟨χ, s, hχ⟩ := sLocalZLaurentCoeff_hasLaurentSeries_chart (F := F) (S := S) c
  refine sLocalZLaurentCoeff_hasLaurentSeries_of_meromorphicAt ?_
  simp only [hχ]
  exact (((sLocalIdelicZFunction_meromorphic f χ).meromorphicOn (s + 0) trivial)).comp_analyticAt
    (g := fun t ↦ s + t) (by fun_prop)

/-- The residue depends only on the germ on a punctured neighborhood. -/
private theorem complexResidue_congr_nhdsNE {g₁ g₂ : ℂ → ℂ} {a : ℂ}
    (h : g₁ =ᶠ[𝓝[≠] a] g₂) : complexResidue g₁ a = complexResidue g₂ a := by
  obtain ⟨R, hR, hEq⟩ := Metric.nhdsWithin_basis_ball.eventually_iff.mp h
  unfold complexResidue Filter.limUnder
  apply congrArg Filter.lim
  apply Filter.map_congr
  filter_upwards [Ioo_mem_nhdsGT hR] with r hr
  congr 1
  apply circleIntegral.integral_congr hr.1.le
  intro z hz
  have hdist := Metric.mem_sphere.mp hz
  refine hEq ⟨Metric.mem_ball.mpr (hdist.trans_lt hr.2), mem_compl_singleton_iff.mpr ?_⟩
  rintro rfl
  exact hr.1.ne (by simpa using hdist)

/-- An analytic germ has zero residue. -/
private theorem complexResidue_eq_zero_of_analyticAt {g : ℂ → ℂ} {a : ℂ}
    (hg : AnalyticAt ℂ g a) : complexResidue g a = 0 := by
  obtain ⟨R, hR, hgR⟩ := hg.exists_ball_analyticOnNhd
  refine (tendsto_const_nhds.congr' ?_).limUnder_eq
  filter_upwards [Ioo_mem_nhdsGT hR] with r hr
  have hsub : Metric.closedBall a r ⊆ Metric.ball a R := Metric.closedBall_subset_ball hr.2
  have h0 : circleIntegral g a r = 0 :=
    Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hr.1.le countable_empty
      (fun z hz ↦ (hgR z (hsub hz)).continuousAt.continuousWithinAt)
      (fun z hz ↦ (hgR z (hsub (Metric.ball_subset_closedBall hz.1))).differentiableAt)
  rw [h0, zero_div]

/-- Paper: Definition 8.1.2.1, p. 394.
Every coefficient below the lower limit of the centered Laurent series vanishes. -/
theorem sLocalZLaurentCoeff_eq_zero_below_pole (f : ℬₛ) (c : QuasiCharacter Jₛ) (m : ℤ)
    (hm : m < -(sLocalPolarMultiplicity f c : ℤ)) : sLocalZLaurentCoeff f c m = 0 := by
  obtain ⟨χ, s, hχ⟩ := sLocalZLaurentCoeff_hasLaurentSeries_chart (F := F) (S := S) c
  have hg : MeromorphicAt (zetaGerm(f, c)) 0 := by
    simp only [hχ]
    exact (((sLocalIdelicZFunction_meromorphic f χ).meromorphicOn (s + 0) trivial)).comp_analyticAt
      (g := fun t ↦ s + t) (by fun_prop)
  cases ho : meromorphicOrderAt (zetaGerm(f, c)) 0 with
  | top =>
    have hzero : zetaGerm(f, c) =ᶠ[𝓝[≠] 0] 0 := meromorphicOrderAt_eq_top_iff.mp ho
    rw [sLocalZLaurentCoeff, complexResidue_congr_nhdsNE (g₂ := fun _ ↦ (0 : ℂ)) ?_]
    · exact complexResidue_eq_zero_of_analyticAt analyticAt_const
    · filter_upwards [hzero] with z hz
      simp [hz]
  | coe k =>
    have hkm : (0 : ℤ) ≤ k - (m + 1) := by
      simp only [sLocalPolarMultiplicity, ho, WithTop.untop₀_coe] at hm
      omega
    obtain ⟨h, hh, -, heq⟩ := (meromorphicOrderAt_eq_int_iff hg).mp ho
    let d : ℕ := (k - (m + 1)).toNat
    have hd : (d : ℤ) = k - (m + 1) := Int.toNat_of_nonneg hkm
    rw [sLocalZLaurentCoeff, complexResidue_congr_nhdsNE (g₂ := fun z ↦ z ^ d * h z) ?_]
    · exact complexResidue_eq_zero_of_analyticAt ((analyticAt_id.pow d).mul hh)
    · filter_upwards [heq, self_mem_nhdsWithin] with z hz hz0
      have hz0' : z ≠ 0 := hz0
      simp only [sub_zero, smul_eq_mul] at hz
      rw [hz, ← zpow_natCast, hd, zpow_sub₀ hz0']
      field_simp

/-- An analytic function of order at most one has a reciprocal of order `-1` at its zeros
and of order `0` elsewhere. -/
private theorem sLocalRhoFactor_poles_iff_order_inv {g : ℂ → ℂ} {x : ℂ}
    (hg : AnalyticAt ℂ g x) (h1 : meromorphicOrderAt g x ≤ 1) :
    meromorphicOrderAt (fun u ↦ (g u)⁻¹) x = if g x = 0 then -1 else 0 := by
  change meromorphicOrderAt g⁻¹ x = _
  rw [meromorphicOrderAt_inv]
  split_ifs with h
  · have hne : analyticOrderAt g x ≠ 0 := by
      rw [Ne, analyticOrderAt_eq_zero]
      push Not
      exact ⟨hg, h⟩
    have hge : (1 : WithTop ℤ) ≤ meromorphicOrderAt g x := by
      rw [hg.meromorphicOrderAt_eq]
      cases hn : analyticOrderAt g x with
      | top => simp
      | coe n =>
        rw [hn] at hne
        have : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast hne)
        simpa using (show ((1 : ℤ) : WithTop ℤ) ≤ ((n : ℤ) : WithTop ℤ) by exact_mod_cast this)
    rw [le_antisymm h1 hge]
  · rw [hg.meromorphicOrderAt_eq, analyticOrderAt_eq_zero.mpr (Or.inr h)]
    simp

/-- The order `-1` is negative. -/
private theorem sLocalRhoFactor_poles_iff_neg_one_lt : (-1 : WithTop ℤ) < 0 :=
  WithTop.coe_lt_coe.mpr (by norm_num)

/-- The reciprocal Gamma function vanishes to order at most one. -/
private theorem sLocalRhoFactor_poles_iff_invGamma_le_one (x : ℂ) :
    meromorphicOrderAt (fun u : ℂ ↦ (Complex.Gamma u)⁻¹) x ≤ 1 := by
  have hg : ∀ y, AnalyticAt ℂ (fun u : ℂ ↦ (Complex.Gamma u)⁻¹) y := fun y ↦
    Complex.differentiable_one_div_Gamma.analyticAt y
  have hzero : ∀ {f : ℂ → ℂ} {y : ℂ}, AnalyticAt ℂ f y → f y ≠ 0 →
      meromorphicOrderAt f y = 0 := by
    intro f y hf hy
    rw [hf.meromorphicOrderAt_eq, analyticOrderAt_eq_zero.mpr (Or.inr hy), ENat.map_zero,
      CharP.cast_eq_zero, WithTop.coe_zero]
  have hstep : ∀ y : ℂ, meromorphicOrderAt (fun u : ℂ ↦ (Complex.Gamma u)⁻¹) y =
      meromorphicOrderAt (id : ℂ → ℂ) y +
        meromorphicOrderAt (fun u : ℂ ↦ (Complex.Gamma u)⁻¹) (y + 1) := by
    intro y
    have heq : (fun u : ℂ ↦ (Complex.Gamma u)⁻¹) =
        (id : ℂ → ℂ) * ((fun u : ℂ ↦ (Complex.Gamma u)⁻¹) ∘ (· + 1)) := by
      funext u
      exact Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one u
    have hcomp : MeromorphicAt ((fun u : ℂ ↦ (Complex.Gamma u)⁻¹) ∘ (· + 1)) y :=
      ((hg (y + 1)).comp (f := fun u : ℂ ↦ u + 1) (by fun_prop)).meromorphicAt
    calc meromorphicOrderAt (fun u : ℂ ↦ (Complex.Gamma u)⁻¹) y
        = meromorphicOrderAt ((id : ℂ → ℂ) *
            ((fun u : ℂ ↦ (Complex.Gamma u)⁻¹) ∘ (· + 1))) y := by rw [← heq]
      _ = _ := by
        rw [meromorphicOrderAt_mul analyticAt_id.meromorphicAt hcomp,
          meromorphicOrderAt_comp_add_const_eq_meromorphicOrderAt]
  by_cases hx : ∃ m : ℕ, x = -(m : ℂ)
  · obtain ⟨m, rfl⟩ := hx
    refine le_of_eq ?_
    induction m with
    | zero =>
      rw [hstep, Nat.cast_zero, neg_zero, zero_add, meromorphicOrderAt_id,
        hzero (hg 1) (by simp [Complex.Gamma_one]), add_zero]
    | succ m ih =>
      rw [hstep, hzero analyticAt_id (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.add_one_ne_zero m))),
        zero_add, show -((m + 1 : ℕ) : ℂ) + 1 = -(m : ℂ) by push_cast; ring]
      exact ih
  · rw [hzero (hg x) (inv_ne_zero (Complex.Gamma_ne_zero fun m hm ↦ hx ⟨m, hm⟩))]
    exact zero_le_one

/-- The Gamma function has order `-1` where its value is the junk value zero, that is at its
poles, and order `0` elsewhere. -/
private theorem sLocalRhoFactor_poles_iff_Gamma_order (x : ℂ) :
    meromorphicOrderAt Complex.Gamma x = if Complex.Gamma x = 0 then -1 else 0 := by
  have h := sLocalRhoFactor_poles_iff_order_inv
    (Complex.differentiable_one_div_Gamma.analyticAt x) (sLocalRhoFactor_poles_iff_invGamma_le_one x)
  simpa only [inv_inv, inv_eq_zero] using h

/-- Order of a product `e * P * Q` with `e` a unit, `Q` analytic and nonvanishing in the closed
left half-plane, and `P` with at most simple poles, all in the closed left half-plane. -/
private theorem sLocalRhoFactor_poles_iff_order_of_eq {f e P Q : ℂ → ℂ} {s : ℂ}
    (hf : f =ᶠ[𝓝[≠] s] fun z ↦ e z * P z * Q z) (he : AnalyticAt ℂ e s) (he0 : e s ≠ 0)
    (hQ : AnalyticAt ℂ Q s) (hQ0 : s.re ≤ 0 → Q s ≠ 0) (hP : MeromorphicAt P s)
    (hPo : meromorphicOrderAt P s = 0 ∨ meromorphicOrderAt P s = -1)
    (hPre : meromorphicOrderAt P s < 0 → s.re ≤ 0) :
    MeromorphicAt f s ∧ (meromorphicOrderAt f s < 0 ↔ meromorphicOrderAt P s < 0) ∧
      (s.re ≤ 0 → meromorphicOrderAt f s = meromorphicOrderAt P s) := by
  have hR : MeromorphicAt (fun z ↦ e z * P z * Q z) s :=
    (he.meromorphicAt.mul hP).mul hQ.meromorphicAt
  have hord : meromorphicOrderAt f s =
      meromorphicOrderAt e s + meromorphicOrderAt P s + meromorphicOrderAt Q s := by
    rw [meromorphicOrderAt_congr hf]
    change meromorphicOrderAt (e * P * Q) s = _
    rw [meromorphicOrderAt_mul (he.meromorphicAt.mul hP) hQ.meromorphicAt,
      meromorphicOrderAt_mul he.meromorphicAt hP]
  have he' : meromorphicOrderAt e s = 0 := by
    rw [he.meromorphicOrderAt_eq, analyticOrderAt_eq_zero.mpr (Or.inr he0)]
    simp
  have hQnn : 0 ≤ meromorphicOrderAt Q s := hQ.meromorphicOrderAt_nonneg
  have hQ' : s.re ≤ 0 → meromorphicOrderAt Q s = 0 := fun hs ↦ by
    rw [hQ.meromorphicOrderAt_eq, analyticOrderAt_eq_zero.mpr (Or.inr (hQ0 hs))]
    simp
  rw [he', zero_add] at hord
  refine ⟨hR.congr hf.symm, ⟨fun h ↦ ?_, fun h ↦ ?_⟩, fun hs ↦ by rw [hord, hQ' hs, add_zero]⟩
  · rcases hPo with h0 | h1
    · rw [hord, h0, zero_add] at h
      exact absurd h (not_lt.mpr hQnn)
    · rw [h1]; exact WithTop.coe_lt_coe.mpr (by norm_num)
  · rw [hord, hQ' (hPre h), add_zero]
    exact h

/-- At a real place, the restricted local Tate factor is the epsilon factor times the ratio of
real Gamma factors. Its poles are those of the Gamma factor of the quasi-character, they are
simple and lie in the closed left half-plane, where the factor has no zeros. -/
theorem sLocalRhoFactor_poles_iff_real (χ : PontryaginDual Jₛ) (w : InfinitePlace F)
    (hw : w.IsReal) (s : ℂ) :
    let c := fun z : ℂ ↦ twistₛ ((⟨Circle.coeHom, continuous_subtype_val⟩ : Circle →ₜ* ℂ).comp χ) z
    let A := fun z ↦ infiniteLocalTateFactor w (sLocalInfiniteRestriction w (c z))
    let p := (realLocalEulerParameters w hw (sLocalInfiniteRestriction w (c 0))).exists.choose
    MeromorphicAt A s ∧
      (meromorphicOrderAt A s < 0 ↔ ∃ n : ℕ, s = -p.1 - ((2 * n + p.2.val : ℕ) : ℂ)) ∧
      (meromorphicOrderAt A s < 0 → s.re ≤ 0) ∧
      (s.re ≤ 0 → meromorphicOrderAt A s = 0 ∨ meromorphicOrderAt A s = -1) := by
  intro c A p
  obtain ⟨η, ha, -⟩ := sLocalInfinite_charts χ w
  obtain ⟨t, a, ht, hbase⟩ := realPlaceUnitary_shape w hw η
  have hsh := realChart_shape w hw η t a hbase
  have hp : p = (0 + t, a) := by
    have h0 := hsh 0
    rw [← ha 0] at h0
    exact (realLocalEulerParameters w hw _).unique
      (realLocalEulerParameters w hw _).exists.choose_spec h0
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  let L : ℂ → ℂ := fun z ↦ (z + t + (a.val : ℂ)) / 2
  let e : ℂ → ℂ := fun z ↦ Complex.I ^ a.val * (Real.pi : ℂ) ^ (-(z + t + (a.val : ℂ)) / 2)
  let P : ℂ → ℂ := fun z ↦ Complex.Gamma (L z)
  let Q : ℂ → ℂ := fun z ↦ (Complex.Gammaℝ (1 - (z + t) + (a.val : ℂ)))⁻¹
  have hstrip : ∀ z : ℂ, z.re ∈ Ioo (0 : ℝ) 1 → A z = e z * P z * Q z := by
    intro z hz
    have h := realTate_ratio_strip w hw η z hz
    have h₁ := realEuler_of_shape w hw _ (z + t) a (hsh z)
    have h₂ := realEuler_of_shape w hw _ (1 - (z + t)) a (realDual_shape w hw _ (z + t) a (hsh z))
    change infiniteLocalTateFactor w (sLocalInfiniteRestriction w (c z)) = _
    rw [ha z, h, h₁.1, h₁.2, h₂.1, Complex.Gammaℝ_def]
    simp only [e, P, Q, L, div_eq_mul_inv]
    ring_nf
  have hAm : Meromorphic A := by
    have hT := ((infiniteLocalTateFactor_spec w).1 η).meromorphicOn
    have hA : A = fun z ↦ infiniteLocalTateFactor w (quasiCharacterNormTwist
        ((Units.map nnNormHom.toMonoidHom) ^ InfinitePlace.mult w :
          (InfinitePlace.Completion w)ˣ →* ℝ≥0ˣ) (continuous_infiniteLocalModule w)
        ((⟨Circle.coeHom, continuous_subtype_val⟩ : Circle →ₜ* ℂ).comp η) z) :=
      funext fun z ↦ congrArg (infiniteLocalTateFactor w) (ha z)
    intro z
    rw [hA]
    exact hT z (mem_univ z)
  have hL : ∀ z, AnalyticAt ℂ L z := fun z ↦ by fun_prop
  have he : ∀ z, AnalyticAt ℂ e z := fun z ↦ by
    have : Differentiable ℂ e := by fun_prop (disch := exact Or.inl hpi)
    exact this.analyticAt z
  have hQ : ∀ z, AnalyticAt ℂ Q z := fun z ↦
    (Complex.differentiable_Gammaℝ_inv.comp (by fun_prop :
      Differentiable ℂ fun z : ℂ ↦ 1 - (z + t) + (a.val : ℂ))).analyticAt z
  have hPm : ∀ z, MeromorphicAt P z := fun z ↦ (Meromorphic.Gamma (L z)).comp_analyticAt (hL z)
  have hRm : Meromorphic fun z ↦ e z * P z * Q z := fun z ↦
    ((he z).meromorphicAt.mul (hPm z)).mul (hQ z).meromorphicAt
  have hmid : ∀ᶠ z : ℂ in 𝓝[≠] (1 / 2 : ℂ), z.re ∈ Ioo (0 : ℝ) 1 :=
    nhdsWithin_le_nhds ((isOpen_Ioo.preimage Complex.continuous_re).mem_nhds
      (by norm_num [mem_preimage, mem_Ioo]))
  have hf : A =ᶠ[𝓝[≠] s] fun z ↦ e z * P z * Q z :=
    nhdsNE_le_codiscrete s (meromorphic_eq_of_germ hAm hRm (hmid.mono fun z hz ↦ hstrip z hz))
  have hdL : deriv L s ≠ 0 := by
    have hd : HasDerivAt L (1 / 2) s :=
      (((hasDerivAt_id' s).add_const t).add_const (a.val : ℂ)).div_const 2
    rw [hd.deriv]
    norm_num
  have hPo : meromorphicOrderAt P s = if Complex.Gamma (L s) = 0 then -1 else 0 := by
    rw [show P = Complex.Gamma ∘ L from rfl, meromorphicOrderAt_comp_of_deriv_ne_zero (hL s) hdL]
    exact sLocalRhoFactor_poles_iff_Gamma_order (L s)
  have hpole : meromorphicOrderAt P s < 0 ↔ ∃ n : ℕ, s = -p.1 - ((2 * n + p.2.val : ℕ) : ℂ) := by
    rw [hPo, hp]
    split_ifs with h
    · rw [Complex.Gamma_eq_zero_iff] at h
      simp only [sLocalRhoFactor_poles_iff_neg_one_lt, true_iff]
      obtain ⟨m, hm⟩ := h
      refine ⟨m, ?_⟩
      simp only [L] at hm
      push_cast
      linear_combination 2 * hm
    · rw [Complex.Gamma_eq_zero_iff] at h
      simp only [lt_irrefl, false_iff, not_exists]
      intro n hn
      exact h ⟨n, by simp only [L]; rw [hn]; push_cast; ring⟩
  have hPre : meromorphicOrderAt P s < 0 → s.re ≤ 0 := fun h ↦ by
    obtain ⟨n, hn⟩ := hpole.mp h
    rw [hp] at hn
    rw [hn]
    simp only [Complex.sub_re, Complex.neg_re, Complex.add_re, Complex.zero_re, ht,
      Complex.natCast_re]
    linarith [Nat.cast_nonneg (α := ℝ) (2 * n + a.val)]
  have hPo' : meromorphicOrderAt P s = 0 ∨ meromorphicOrderAt P s = -1 := by
    rw [hPo]; split_ifs <;> simp
  have he0 : e s ≠ 0 := mul_ne_zero (pow_ne_zero _ Complex.I_ne_zero) (by simp [hpi])
  have hQ0 : s.re ≤ 0 → Q s ≠ 0 := fun hs ↦ inv_ne_zero (Complex.Gammaℝ_ne_zero_of_re_pos (by
    simp [ht]
    linarith [show (0 : ℝ) ≤ (a.val : ℝ) from Nat.cast_nonneg _]))
  obtain ⟨hm, hiff, hre⟩ := sLocalRhoFactor_poles_iff_order_of_eq hf (he s) he0 (hQ s) hQ0 (hPm s)
    hPo' hPre
  exact ⟨hm, hiff.trans hpole, fun h ↦ hPre (hiff.mp h), fun hs ↦ by rw [hre hs]; exact hPo'⟩

/-- At a complex place, the restricted local Tate factor is the epsilon factor times the ratio
of complex Gamma factors. Its poles are those of the Gamma factor of the quasi-character, they
are simple and lie in the closed left half-plane, where the factor has no zeros. -/
private theorem sLocalRhoFactor_poles_iff_complex (χ : PontryaginDual Jₛ) (w : InfinitePlace F)
    (hw : w.IsComplex) (s : ℂ) :
    let c := fun z : ℂ ↦ twistₛ ((⟨Circle.coeHom, continuous_subtype_val⟩ : Circle →ₜ* ℂ).comp χ) z
    let A := fun z ↦ infiniteLocalTateFactor w (sLocalInfiniteRestriction w (c z))
    let p := (complexLocalEulerParameters w hw (sLocalInfiniteRestriction w (c 0))).exists.choose
    MeromorphicAt A s ∧
      (meromorphicOrderAt A s < 0 ↔ ∃ n : ℕ, s = -p.1 - (p.2.natAbs : ℂ) / 2 - (n : ℂ)) ∧
      (meromorphicOrderAt A s < 0 → s.re ≤ 0) ∧
      (s.re ≤ 0 → meromorphicOrderAt A s = 0 ∨ meromorphicOrderAt A s = -1) := by
  intro c A p
  obtain ⟨η, ha, -⟩ := sLocalInfinite_charts χ w
  obtain ⟨t, r, ht, hbase⟩ := complexPlaceUnitary_shape w hw η
  have hsh := complexChart_shape w hw η t r hbase
  have hp : p = (0 + t, r) := by
    have h0 := hsh 0
    rw [← ha 0] at h0
    exact (complexLocalEulerParameters w hw _).unique
      (complexLocalEulerParameters w hw _).exists.choose_spec h0
  have h2pi : (2 * Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  let L : ℂ → ℂ := fun z ↦ z + t + (r.natAbs : ℂ) / 2
  let e : ℂ → ℂ := fun z ↦ Complex.I ^ r.natAbs * (2 * Real.pi : ℂ) ^ (-(z + t + (r.natAbs : ℂ) / 2))
  let P : ℂ → ℂ := fun z ↦ Complex.Gamma (L z)
  let Q : ℂ → ℂ := fun z ↦ 2 * (Complex.Gammaℂ (1 - (z + t) + ((-r).natAbs : ℂ) / 2))⁻¹
  have hstrip : ∀ z : ℂ, z.re ∈ Ioo (0 : ℝ) 1 → A z = e z * P z * Q z := by
    intro z hz
    have h := complexTate_ratio_strip w hw η z hz
    have h₁ := complexEuler_of_shape w hw _ (z + t) r (hsh z)
    have h₂ := complexEuler_of_shape w hw _ (1 - (z + t)) (-r)
      (complexDual_shape w hw _ (z + t) r (hsh z))
    change infiniteLocalTateFactor w (sLocalInfiniteRestriction w (c z)) = _
    rw [ha z, h, h₁.1, h₁.2, h₂.1, Complex.Gammaℂ_def (z + t + (r.natAbs : ℂ) / 2)]
    simp only [e, P, Q, L, div_eq_mul_inv]
    ring
  have hAm : Meromorphic A := by
    have hT := ((infiniteLocalTateFactor_spec w).1 η).meromorphicOn
    have hA : A = fun z ↦ infiniteLocalTateFactor w (quasiCharacterNormTwist
        ((Units.map nnNormHom.toMonoidHom) ^ InfinitePlace.mult w :
          (InfinitePlace.Completion w)ˣ →* ℝ≥0ˣ) (continuous_infiniteLocalModule w)
        ((⟨Circle.coeHom, continuous_subtype_val⟩ : Circle →ₜ* ℂ).comp η) z) :=
      funext fun z ↦ congrArg (infiniteLocalTateFactor w) (ha z)
    intro z
    rw [hA]
    exact hT z (mem_univ z)
  have hL : ∀ z, AnalyticAt ℂ L z := fun z ↦ by fun_prop
  have he : ∀ z, AnalyticAt ℂ e z := fun z ↦ by
    have : Differentiable ℂ e := by fun_prop (disch := exact Or.inl h2pi)
    exact this.analyticAt z
  have hQ : ∀ z, AnalyticAt ℂ Q z := fun z ↦
    ((Complex.differentiable_Gammaℂ_inv.comp (by fun_prop :
      Differentiable ℂ fun z : ℂ ↦ 1 - (z + t) + ((-r).natAbs : ℂ) / 2)).const_mul 2).analyticAt z
  have hPm : ∀ z, MeromorphicAt P z := fun z ↦ (Meromorphic.Gamma (L z)).comp_analyticAt (hL z)
  have hRm : Meromorphic fun z ↦ e z * P z * Q z := fun z ↦
    ((he z).meromorphicAt.mul (hPm z)).mul (hQ z).meromorphicAt
  have hmid : ∀ᶠ z : ℂ in 𝓝[≠] (1 / 2 : ℂ), z.re ∈ Ioo (0 : ℝ) 1 :=
    nhdsWithin_le_nhds ((isOpen_Ioo.preimage Complex.continuous_re).mem_nhds
      (by norm_num [mem_preimage, mem_Ioo]))
  have hf : A =ᶠ[𝓝[≠] s] fun z ↦ e z * P z * Q z :=
    nhdsNE_le_codiscrete s (meromorphic_eq_of_germ hAm hRm (hmid.mono fun z hz ↦ hstrip z hz))
  have hdL : deriv L s ≠ 0 := by
    have hd : HasDerivAt L 1 s := ((hasDerivAt_id' s).add_const t).add_const ((r.natAbs : ℂ) / 2)
    rw [hd.deriv]
    exact one_ne_zero
  have hPo : meromorphicOrderAt P s = if Complex.Gamma (L s) = 0 then -1 else 0 := by
    rw [show P = Complex.Gamma ∘ L from rfl, meromorphicOrderAt_comp_of_deriv_ne_zero (hL s) hdL]
    exact sLocalRhoFactor_poles_iff_Gamma_order (L s)
  have hpole : meromorphicOrderAt P s < 0 ↔ ∃ n : ℕ, s = -p.1 - (p.2.natAbs : ℂ) / 2 - (n : ℂ) := by
    rw [hPo, hp]
    split_ifs with h
    · rw [Complex.Gamma_eq_zero_iff] at h
      simp only [sLocalRhoFactor_poles_iff_neg_one_lt, true_iff]
      obtain ⟨m, hm⟩ := h
      refine ⟨m, ?_⟩
      simp only [L] at hm
      linear_combination hm
    · rw [Complex.Gamma_eq_zero_iff] at h
      simp only [lt_irrefl, false_iff, not_exists]
      intro n hn
      exact h ⟨n, by simp only [L]; rw [hn]; ring⟩
  have hPre : meromorphicOrderAt P s < 0 → s.re ≤ 0 := fun h ↦ by
    obtain ⟨n, hn⟩ := hpole.mp h
    rw [hp] at hn
    rw [hn]
    simp only [Complex.sub_re, Complex.neg_re, Complex.add_re, Complex.zero_re, ht,
      Complex.natCast_re, Complex.div_ofNat_re]
    linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) r.natAbs]
  have hPo' : meromorphicOrderAt P s = 0 ∨ meromorphicOrderAt P s = -1 := by
    rw [hPo]; split_ifs <;> simp
  have he0 : e s ≠ 0 := mul_ne_zero (pow_ne_zero _ Complex.I_ne_zero) (by simp [h2pi])
  have hQ0 : s.re ≤ 0 → Q s ≠ 0 := fun hs ↦ by
    refine mul_ne_zero two_ne_zero (inv_ne_zero ?_)
    rw [Complex.Gammaℂ_def]
    refine mul_ne_zero (mul_ne_zero two_ne_zero (by simp [h2pi])) (Complex.Gamma_ne_zero_of_re_pos ?_)
    simp only [Complex.add_re, Complex.sub_re, Complex.one_re, ht, Complex.div_ofNat_re,
      Complex.natCast_re]
    linarith [Nat.cast_nonneg (α := ℝ) (-r).natAbs]
  obtain ⟨hm, hiff, hre⟩ := sLocalRhoFactor_poles_iff_order_of_eq hf (he s) he0 (hQ s) hQ0 (hPm s)
    hPo' hPre
  exact ⟨hm, hiff.trans hpole, fun h ↦ hPre (hiff.mp h), fun hs ↦ by rw [hre hs]; exact hPo'⟩

/-- At a finite place, the restricted local Tate factor is the epsilon factor times the ratio of
the local Euler factors. It has a pole exactly when the restricted character is unramified and
its Euler factor has a pole, which is simple and lies on the imaginary axis; in the closed left
half-plane the factor has no zeros. -/
theorem sLocalRhoFactor_poles_iff_finite (χ : PontryaginDual Jₛ) (v : S) :
    let c := fun z : ℂ ↦ twistₛ ((⟨Circle.coeHom, continuous_subtype_val⟩ : Circle →ₜ* ℂ).comp χ) z
    let B := fun z ↦ finiteLocalTateFactor v.val (sLocalFiniteRestriction v (c z))
    let ψ := sLocalFiniteRestriction v (c 0)
    ∃ π : (v.val.adicCompletion F)ˣ, ‖π.val‖ = (v.val.asIdeal.absNorm : ℝ)⁻¹ ∧ ∀ s : ℂ,
      MeromorphicAt B s ∧
      (meromorphicOrderAt B s < 0 ↔
        (∀ u : (v.val.adicCompletionIntegers F)ˣ,
          ψ (Units.map (v.val.adicCompletionIntegers F).subtype.toMonoidHom u) = 1) ∧
        ψ π * ((‖π.val‖ : ℝ) : ℂ) ^ s = 1) ∧
      (meromorphicOrderAt B s < 0 → s.re ≤ 0) ∧
      (s.re ≤ 0 → meromorphicOrderAt B s = 0 ∨ meromorphicOrderAt B s = -1) := by
  intro c B ψ
  obtain ⟨η, ha, -⟩ := sLocalFinite_charts χ v
  let hπ := (Valued.v : Valuation (v.val.adicCompletion F)
    (WithZero (Multiplicative ℤ))).exists_isUniformizer_of_isCyclic_of_nontrivial
  let π : (v.val.adicCompletion F)ˣ := Units.mk0 hπ.choose hπ.choose_spec.ne_zero
  have hπn : ‖π.val‖ = (v.val.asIdeal.absNorm : ℝ)⁻¹ :=
    norm_uniformizer_adicCompletion v.val _ hπ.choose_spec
  refine ⟨π, hπn, fun s ↦ ?_⟩
  let ch : PontryaginDual (v.val.adicCompletion F)ˣ → ℂ → QuasiCharacter (v.val.adicCompletion F)ˣ :=
    fun ξ z ↦ quasiCharacterNormTwist
      (Units.map nnNormHom.toMonoidHom : (v.val.adicCompletion F)ˣ →* ℝ≥0ˣ)
      (continuous_finiteLocalModule v.val)
      ((⟨Circle.coeHom, continuous_subtype_val⟩ : Circle →ₜ* ℂ).comp ξ) z
  have hval : ∀ ξ z x, ch ξ z x = (ξ x : ℂ) * ((‖x.val‖ : ℝ) : ℂ) ^ z := fun _ _ _ ↦ rfl
  have hq : 1 < (v.val.asIdeal.absNorm : ℝ) := by
    exact_mod_cast HeightOneSpectrum.one_lt_absNorm v.val
  have hb0 : 0 < ‖π.val‖ := norm_pos_iff.mpr π.ne_zero
  have hb1 : ‖π.val‖ < 1 := by rw [hπn]; exact inv_lt_one_of_one_lt₀ hq
  have hnorm : ∀ ξ z, ‖ch ξ z π‖ = ‖π.val‖ ^ z.re := fun ξ z ↦ by
    rw [hval, norm_mul, Circle.norm_coe, one_mul, Complex.norm_cpow_eq_rpow_re_of_pos hb0]
  have hunit : ∀ ξ z (u : (v.val.adicCompletionIntegers F)ˣ),
      ch ξ z (Units.map (v.val.adicCompletionIntegers F).subtype.toMonoidHom u) =
        (ξ (Units.map (v.val.adicCompletionIntegers F).subtype.toMonoidHom u) : ℂ) := by
    intro ξ z u
    rw [hval, finite_integer_unit_norm v.val u, Complex.ofReal_one, Complex.one_cpow, mul_one]
  let U : PontryaginDual (v.val.adicCompletion F)ˣ → Prop := fun ξ ↦
    ∀ u : (v.val.adicCompletionIntegers F)ˣ,
      (ξ (Units.map (v.val.adicCompletionIntegers F).subtype.toMonoidHom u) : ℂ) = 1
  have hEU : ∀ ξ z, U ξ → finiteLocalEulerFactor v.val (ch ξ z) = (1 - ch ξ z π)⁻¹ := by
    intro ξ z hU
    have h : ∀ u : (v.val.adicCompletionIntegers F)ˣ,
        ch ξ z (Units.map (v.val.adicCompletionIntegers F).subtype.toMonoidHom u) = 1 :=
      fun u ↦ (hunit ξ z u).trans (hU u)
    simp only [finiteLocalEulerFactor, h, implies_true, ite_true]
    rfl
  have hEN : ∀ ξ z, ¬ U ξ → finiteLocalEulerFactor v.val (ch ξ z) = 1 := by
    intro ξ z hU
    have h : ¬ ∀ u : (v.val.adicCompletionIntegers F)ˣ,
        ch ξ z (Units.map (v.val.adicCompletionIntegers F).subtype.toMonoidHom u) = 1 :=
      fun h ↦ hU fun u ↦ (hunit ξ z u).symm.trans (h u)
    simp only [finiteLocalEulerFactor, h, ite_false]
  have hB : B = fun z ↦ finiteLocalTateFactor v.val (ch η z) :=
    funext fun z ↦ congrArg (finiteLocalTateFactor v.val) (ha z)
  have hψ : ψ = ch η 0 := ha 0
  let g : PontryaginDual (v.val.adicCompletion F)ˣ → ℂ → ℂ := fun ξ z ↦ 1 - ch ξ z π
  have hg : ∀ ξ z, HasDerivAt (g ξ) (ch ξ z π * (Real.log (v.val.asIdeal.absNorm : ℝ) : ℂ)) z :=
    fun ξ z ↦ finite_den_hasDerivAt v.val ξ π hπn z
  have hga : ∀ ξ z, AnalyticAt ℂ (g ξ) z := fun ξ z ↦
    (show Differentiable ℂ (g ξ) from fun y ↦ (hg ξ y).differentiableAt).analyticAt z
  let e : ℂ → ℂ := fun z ↦ finiteLocalEpsilonFactor v.val (ch η z)
  let P : ℂ → ℂ := fun z ↦ finiteLocalEulerFactor v.val (ch η z)
  let Q : ℂ → ℂ := fun z ↦ (finiteLocalEulerFactor v.val (ch η⁻¹ (1 - z)))⁻¹
  have hgerm : ∀ᶠ z in 𝓝[≠] (1 / 2 : ℂ), B z = e z * P z * Q z := by
    filter_upwards [finiteTate_ratio_germ v.val η] with z hz
    rw [hB]
    refine hz.trans ?_
    rw [dual_norm_chart (Units.map nnNormHom.toMonoidHom : (v.val.adicCompletion F)ˣ →* ℝ≥0ˣ)
      (continuous_finiteLocalModule v.val) η z]
    simp only [e, P, Q, ch, div_eq_mul_inv, mul_assoc]
    rfl
  have hBm : Meromorphic B := by
    have hT := ((finiteLocalTateFactor_spec v.val).1 η).meromorphicOn
    intro z
    rw [hB]
    exact hT z (mem_univ z)
  have he : ∀ z, AnalyticAt ℂ e z := fun z ↦ finiteLocalEpsilonFactor_entire v.val η z trivial
  have hPm : ∀ z, MeromorphicAt P z := by
    by_cases hU : U η
    · have : P = fun z ↦ (g η z)⁻¹ := funext fun z ↦ hEU η z hU
      intro z; rw [this]; exact (hga η z).meromorphicAt.inv
    · have : P = fun _ ↦ 1 := funext fun z ↦ hEN η z hU
      intro z; rw [this]; exact MeromorphicAt.const _ _
  have hQ : ∀ z, AnalyticAt ℂ Q z := by
    by_cases hU : U η⁻¹
    · have : Q = fun z ↦ g η⁻¹ (1 - z) := funext fun z ↦ by
        simp only [Q]; rw [hEU η⁻¹ (1 - z) hU, inv_inv]
      intro z; rw [this]; exact (hga η⁻¹ (1 - z)).comp (by fun_prop)
    · have : Q = fun _ ↦ 1 := funext fun z ↦ by simp only [Q]; rw [hEN η⁻¹ (1 - z) hU, inv_one]
      intro z; rw [this]; exact analyticAt_const
  have hRm : Meromorphic fun z ↦ e z * P z * Q z := fun z ↦
    ((he z).meromorphicAt.mul (hPm z)).mul (hQ z).meromorphicAt
  have hf : B =ᶠ[𝓝[≠] s] fun z ↦ e z * P z * Q z :=
    nhdsNE_le_codiscrete s (meromorphic_eq_of_germ hBm hRm hgerm)
  have he0 : e s ≠ 0 := by
    have h := sLocalEpsilonFactor_ne_zero (S := S) (c s)
    rw [sLocalEpsilonFactor] at h
    have h' := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul h) v (Finset.mem_univ v)
    rwa [ha s] at h'
  have hQ0 : s.re ≤ 0 → Q s ≠ 0 := fun hs ↦ by
    by_cases hU : U η⁻¹
    · simp only [Q]
      rw [hEU η⁻¹ (1 - s) hU, inv_inv, sub_ne_zero]
      intro h1
      have := hnorm η⁻¹ (1 - s)
      rw [← h1, norm_one, Complex.sub_re, Complex.one_re] at this
      have hlt : ‖π.val‖ ^ (1 - s.re) < 1 := Real.rpow_lt_one hb0.le hb1 (by linarith)
      linarith
    · simp only [Q]; rw [hEN η⁻¹ (1 - s) hU, inv_one]; exact one_ne_zero
  have hU0 : (∀ u : (v.val.adicCompletionIntegers F)ˣ,
      ψ (Units.map (v.val.adicCompletionIntegers F).subtype.toMonoidHom u) = 1) ↔ U η := by
    rw [hψ]; exact forall_congr' fun u ↦ by rw [hunit]
  have hψπ : ψ π * ((‖π.val‖ : ℝ) : ℂ) ^ s = ch η s π := by
    rw [hψ, hval, hval, Complex.cpow_zero, mul_one]
  have hP : (meromorphicOrderAt P s = 0 ∨ meromorphicOrderAt P s = -1) ∧
      (meromorphicOrderAt P s < 0 ↔ U η ∧ ch η s π = 1) := by
    by_cases hU : U η
    · have hPg : P = fun z ↦ (g η z)⁻¹ := funext fun z ↦ hEU η z hU
      have h1 : meromorphicOrderAt (g η) s ≤ 1 := by
        by_cases h0 : g η s = 0
        · rw [(hga η s).meromorphicOrderAt_eq,
            (hga η s).analyticOrderAt_eq_one_of_zero_deriv_ne_zero h0 ?_]
          · simp
          · rw [(hg η s).deriv]
            have h1 : ch η s π = 1 := (sub_eq_zero.mp h0).symm
            rw [h1, one_mul]
            exact Complex.ofReal_ne_zero.mpr (Real.log_pos hq).ne'
        · rw [(hga η s).meromorphicOrderAt_eq, analyticOrderAt_eq_zero.mpr (Or.inr h0)]
          simp
      have ho := sLocalRhoFactor_poles_iff_order_inv (hga η s) h1
      rw [hPg, ho]
      by_cases h0 : g η s = 0
      · have h1 : ch η s π = 1 := (sub_eq_zero.mp h0).symm
        simp [h0, hU, h1, sLocalRhoFactor_poles_iff_neg_one_lt]
      · have h1 : ch η s π ≠ 1 := fun h ↦ h0 (sub_eq_zero.mpr h.symm)
        simp [h0, h1]
    · have hP1 : P = fun _ ↦ 1 := funext fun z ↦ hEN η z hU
      have ho : meromorphicOrderAt P s = 0 := by
        rw [hP1, meromorphicOrderAt_const]
        simp
      simp [ho, hU]
  have hPre : meromorphicOrderAt P s < 0 → s.re ≤ 0 := fun h ↦ by
    obtain ⟨-, h1⟩ := hP.2.mp h
    by_contra hs
    push Not at hs
    have := hnorm η s
    rw [h1, norm_one] at this
    have hlt : ‖π.val‖ ^ s.re < 1 := Real.rpow_lt_one hb0.le hb1 hs
    linarith
  obtain ⟨hm, hiff, hre⟩ := sLocalRhoFactor_poles_iff_order_of_eq hf (he s) he0 (hQ s) hQ0 (hPm s)
    hP.1 hPre
  refine ⟨hm, hiff.trans (hP.2.trans ?_), fun h ↦ hPre (hiff.mp h), fun hs ↦ by
    rw [hre hs]; exact hP.1⟩
  rw [hU0, hψπ]

/-- At a finite place, a unitary character is unramified with value `q^{s}` at a normalized
uniformizer exactly when it is the norm to the power `i t` for a unique `t` in one period and `s`
lies on the corresponding lattice of the imaginary axis. -/
theorem sLocalRhoFactor_poles_iff_finite_explicit (v : HeightOneSpectrum (𝓞 F))
    (ψ : QuasiCharacter (v.adicCompletion F)ˣ) (hψ : ∀ x, ‖ψ x‖ = 1)
    (π : (v.adicCompletion F)ˣ) (hπ : ‖π.val‖ = (v.asIdeal.absNorm : ℝ)⁻¹) (s : ℂ) :
    ((∀ u : (v.adicCompletionIntegers F)ˣ,
        ψ (Units.map (v.adicCompletionIntegers F).subtype.toMonoidHom u) = 1) ∧
      ψ π * ((‖π.val‖ : ℝ) : ℂ) ^ s = 1) ↔
    ∃ (m : ℤ) (t : ℝ),
      let period := 2 * Real.pi / Real.log (v.asIdeal.absNorm : ℝ)
      t ∈ Ico 0 period ∧
        (∀ x : (v.adicCompletion F)ˣ,
          ψ x = ((‖(x : v.adicCompletion F)‖ : ℝ) : ℂ) ^ ((t : ℂ) * Complex.I)) ∧
        s = (((m : ℝ) * period - t : ℝ) : ℂ) * Complex.I := by
  have hq : 1 < (v.asIdeal.absNorm : ℝ) := by exact_mod_cast HeightOneSpectrum.one_lt_absNorm v
  set L := Real.log (v.asIdeal.absNorm : ℝ) with hL
  have hL0 : 0 < L := Real.log_pos hq
  set T := 2 * Real.pi / L with hT
  have hT0 : 0 < T := div_pos (by positivity) hL0
  have hTL : (L : ℂ) * (T : ℂ) = 2 * Real.pi := by
    rw [hT]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hL0.ne']
  have hb0 : 0 < ‖π.val‖ := norm_pos_iff.mpr π.ne_zero
  have hcp : ∀ (k : ℤ) (w : ℂ), ((‖π.val‖ ^ k : ℝ) : ℂ) ^ w = Complex.exp (-(k : ℂ) * L * w) := by
    intro k w
    have hpos : 0 < ‖π.val‖ ^ k := zpow_pos hb0 k
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne'),
      ← Complex.ofReal_log hpos.le, Real.log_zpow, hπ, Real.log_inv, ← hL]
    push_cast
    ring_nf
  have hcp1 : ∀ w : ℂ, ((‖π.val‖ : ℝ) : ℂ) ^ w = Complex.exp (-L * w) := fun w ↦ by
    simpa using hcp 1 w
  obtain ⟨e, heπ, heι⟩ := finitePlace_unitDecomposition v π hπ
  have hdec : ∀ x : (v.adicCompletion F)ˣ, x = π ^ (e x).1.toAdd *
      Units.map (v.adicCompletionIntegers F).subtype.toMonoidHom (e x).2 := by
    intro x
    apply e.injective
    rw [map_mul, map_zpow, heπ, heι]
    exact Prod.ext (by change (e x).1.toAdd = (e x).1.toAdd * 1 + 0; simp) (by simp)
  have hnx : ∀ x : (v.adicCompletion F)ˣ, ‖x.val‖ = ‖π.val‖ ^ (e x).1.toAdd := by
    intro x
    conv_lhs => rw [hdec x]
    rw [Units.val_mul, norm_mul, Units.val_zpow_eq_zpow_val, norm_zpow,
      finite_integer_unit_norm v, mul_one]
  constructor
  · rintro ⟨hU, hs⟩
    rw [hcp1] at hs
    have hψπ : ψ π = Complex.exp (L * s) := by
      have h2 : Complex.exp (-L * s) * Complex.exp (L * s) = 1 := by
        rw [← Complex.exp_add]; ring_nf; exact Complex.exp_zero
      calc ψ π = ψ π * (Complex.exp (-L * s) * Complex.exp (L * s)) := by rw [h2, mul_one]
        _ = Complex.exp (L * s) := by rw [← mul_assoc, hs, one_mul]
    have hre : s.re = 0 := by
      have h := hψ π
      rw [hψπ, Complex.norm_exp] at h
      have : (L * s : ℂ).re = 0 := by simpa using Real.exp_eq_one_iff _ |>.mp h
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at this
      exact (mul_eq_zero.mp this).resolve_left hL0.ne'
    have hsI : s = (s.im : ℂ) * Complex.I := Complex.ext (by simp [hre]) (by simp)
    refine ⟨⌈s.im / T⌉, ⌈s.im / T⌉ * T - s.im, ⟨?_, ?_⟩, ?_, ?_⟩
    · have := Int.le_ceil (s.im / T)
      rw [div_le_iff₀ hT0] at this
      linarith
    · have := Int.ceil_lt_add_one (s.im / T)
      rw [← sub_lt_iff_lt_add, lt_div_iff₀ hT0] at this
      linarith
    · intro x
      rw [hnx x, hcp, show ψ x = ψ π ^ (e x).1.toAdd by
        conv_lhs => rw [hdec x]
        rw [map_mul, map_zpow, hU, mul_one], hψπ, ← Complex.exp_int_mul,
        Complex.exp_eq_exp_iff_exists_int]
      refine ⟨(e x).1.toAdd * ⌈s.im / T⌉, ?_⟩
      push_cast
      linear_combination ((e x).1.toAdd : ℂ) * L * hsI + ((e x).1.toAdd : ℂ) * (⌈s.im / T⌉ : ℂ) *
        Complex.I * hTL
    · rw [show ((⌈s.im / T⌉ : ℝ) * T - (⌈s.im / T⌉ * T - s.im) : ℝ) = s.im by ring]
      exact hsI
  · rintro ⟨m, t, -, hψt, hs⟩
    refine ⟨fun u ↦ ?_, ?_⟩
    · rw [hψt, finite_integer_unit_norm v, Complex.ofReal_one, Complex.one_cpow]
    · rw [hψt, ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hb0.ne'), hcp1, hs]
      have : -(L : ℂ) * ((t : ℂ) * Complex.I + (((m : ℝ) * T - t : ℝ) : ℂ) *
          Complex.I) = (-m : ℤ) * (2 * Real.pi * Complex.I) := by
        push_cast
        linear_combination (-(m : ℂ) * Complex.I) * hTL
      rw [this, Complex.exp_int_mul_two_pi_mul_I]

open Classical in
/-- The order of the correcting factor is the sum of the orders of its local factors. Every pole
of a local factor lies in the closed left half-plane, and there each local factor has order `0`
or `-1`, so the order of the product counts the local poles. -/
private theorem sLocalRhoFactor_poles_iff_count (χ : PontryaginDual Jₛ) (s : ℂ) :
    let χ₀ := (⟨Circle.coeHom, continuous_subtype_val⟩ : Circle →ₜ* ℂ).comp χ
    let c := fun z : ℂ ↦ twistₛ χ₀ z
    let ρ := fun z : ℂ ↦ sLocalRhoFactor (c z)
    let arch := Finset.univ.filter (fun w : InfinitePlace F ↦
      meromorphicOrderAt (fun z ↦ infiniteLocalTateFactor w (sLocalInfiniteRestriction w (c z))) s < 0)
    let fin := Finset.univ.filter (fun v : S ↦
      meromorphicOrderAt (fun z ↦ finiteLocalTateFactor v.val (sLocalFiniteRestriction v (c z))) s < 0)
    (meromorphicOrderAt ρ s < 0 ∨ 0 < arch.card + fin.card → s.re ≤ 0) ∧
      (s.re ≤ 0 → meromorphicOrderAt ρ s = ((-((arch.card + fin.card : ℕ) : ℤ) : ℤ) : WithTop ℤ)) ∧
      (meromorphicOrderAt ρ s < 0 ↔
        (∃ w : InfinitePlace F, meromorphicOrderAt
          (fun z ↦ infiniteLocalTateFactor w (sLocalInfiniteRestriction w (c z))) s < 0) ∨
        ∃ v : S, meromorphicOrderAt
          (fun z ↦ finiteLocalTateFactor v.val (sLocalFiniteRestriction v (c z))) s < 0) := by
  intro χ₀ c ρ arch fin
  let A := fun (w : InfinitePlace F) (z : ℂ) ↦
    infiniteLocalTateFactor w (sLocalInfiniteRestriction w (c z))
  let B := fun (v : S) (z : ℂ) ↦ finiteLocalTateFactor v.val (sLocalFiniteRestriction v (c z))
  have hA : ∀ w, MeromorphicAt (A w) s ∧ (meromorphicOrderAt (A w) s < 0 → s.re ≤ 0) ∧
      (s.re ≤ 0 → meromorphicOrderAt (A w) s = 0 ∨ meromorphicOrderAt (A w) s = -1) := by
    intro w
    by_cases hw : w.IsReal
    · obtain ⟨h1, -, h3, h4⟩ := sLocalRhoFactor_poles_iff_real χ w hw s
      exact ⟨h1, h3, h4⟩
    · obtain ⟨h1, -, h3, h4⟩ := sLocalRhoFactor_poles_iff_complex χ w
        (InfinitePlace.not_isReal_iff_isComplex.mp hw) s
      exact ⟨h1, h3, h4⟩
  have hB : ∀ v, MeromorphicAt (B v) s ∧ (meromorphicOrderAt (B v) s < 0 → s.re ≤ 0) ∧
      (s.re ≤ 0 → meromorphicOrderAt (B v) s = 0 ∨ meromorphicOrderAt (B v) s = -1) := by
    intro v
    obtain ⟨π, -, h⟩ := sLocalRhoFactor_poles_iff_finite χ v
    obtain ⟨h1, -, h3, h4⟩ := h s
    exact ⟨h1, h3, h4⟩
  have hprodA : MeromorphicAt (fun z ↦ ∏ w, A w z) s := by
    have h := MeromorphicAt.prod (s := Finset.univ) (fun w _ ↦ (hA w).1)
    rwa [Finset.prod_fn] at h
  have hprodB : MeromorphicAt (fun z ↦ ∏ v, B v z) s := by
    have h := MeromorphicAt.prod (s := Finset.univ) (fun v _ ↦ (hB v).1)
    rwa [Finset.prod_fn] at h
  have hord : meromorphicOrderAt ρ s =
      (∑ w, meromorphicOrderAt (A w) s) + ∑ v, meromorphicOrderAt (B v) s := by
    change meromorphicOrderAt ((fun z ↦ ∏ w, A w z) * fun z ↦ ∏ v, B v z) s = _
    rw [meromorphicOrderAt_mul hprodA hprodB, meromorphicOrderAt_fun_prod (fun w _ ↦ (hA w).1),
      meromorphicOrderAt_fun_prod (fun v _ ↦ (hB v).1)]
  have hreg : meromorphicOrderAt ρ s < 0 ∨ 0 < arch.card + fin.card → s.re ≤ 0 := by
    intro h
    by_contra hs
    push Not at hs
    have hA0 : ∀ w, 0 ≤ meromorphicOrderAt (A w) s := fun w ↦
      not_lt.mp fun h' ↦ absurd ((hA w).2.1 h') (not_le.mpr hs)
    have hB0 : ∀ v, 0 ≤ meromorphicOrderAt (B v) s := fun v ↦
      not_lt.mp fun h' ↦ absurd ((hB v).2.1 h') (not_le.mpr hs)
    rcases h with h | h
    · rw [hord] at h
      exact absurd h (not_lt.mpr (add_nonneg (Finset.sum_nonneg fun w _ ↦ hA0 w)
        (Finset.sum_nonneg fun v _ ↦ hB0 v)))
    · have harch : arch = ∅ := Finset.filter_eq_empty_iff.mpr fun w _ ↦ not_lt.mpr (hA0 w)
      have hfin : fin = ∅ := Finset.filter_eq_empty_iff.mpr fun v _ ↦ not_lt.mpr (hB0 v)
      rw [harch, hfin] at h
      simp at h
  have hcount : s.re ≤ 0 →
      meromorphicOrderAt ρ s = ((-((arch.card + fin.card : ℕ) : ℤ) : ℤ) : WithTop ℤ) := by
    intro hs
    have hAv : ∀ w, meromorphicOrderAt (A w) s = ((if w ∈ arch then -1 else 0 : ℤ) : WithTop ℤ) := by
      intro w
      rcases (hA w).2.2 hs with h | h
      · have hw : w ∉ arch := by simp [arch, A, h]
        rw [h]
        simp [hw]
      · have hw : w ∈ arch := by
          simp only [arch, Finset.mem_filter, Finset.mem_univ, true_and]
          exact h ▸ (by decide : ((-1 : ℤ) : WithTop ℤ) < 0)
        rw [h]
        simp [hw]
    have hBv : ∀ v, meromorphicOrderAt (B v) s = ((if v ∈ fin then -1 else 0 : ℤ) : WithTop ℤ) := by
      intro v
      rcases (hB v).2.2 hs with h | h
      · have hv : v ∉ fin := by simp [fin, B, h]
        rw [h]
        simp [hv]
      · have hv : v ∈ fin := by
          simp only [fin, Finset.mem_filter, Finset.mem_univ, true_and]
          exact h ▸ (by decide : ((-1 : ℤ) : WithTop ℤ) < 0)
        rw [h]
        simp [hv]
    rw [hord, Finset.sum_congr rfl fun w _ ↦ hAv w, Finset.sum_congr rfl fun v _ ↦ hBv v,
      ← WithTop.coe_sum, ← WithTop.coe_sum, ← WithTop.coe_add]
    congr 1
    simp only [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_neg, nsmul_eq_mul,
      mul_one]
    push_cast
    ring
  refine ⟨hreg, hcount, fun h ↦ ?_, ?_⟩
  · have hs := hreg (Or.inl h)
    rw [hcount hs] at h
    have hpos : 0 < arch.card + fin.card := by
      by_contra h0
      have h0' : arch.card + fin.card = 0 := by omega
      rw [h0'] at h
      exact absurd h (lt_irrefl _)
    rcases Nat.eq_zero_or_pos arch.card with h1 | h1
    · obtain ⟨v, hv⟩ := Finset.card_pos.mp (show 0 < fin.card by omega)
      exact Or.inr ⟨v, (Finset.mem_filter.mp hv).2⟩
    · obtain ⟨w, hw⟩ := Finset.card_pos.mp h1
      exact Or.inl ⟨w, (Finset.mem_filter.mp hw).2⟩
  · rintro (⟨w, hw⟩ | ⟨v, hv⟩)
    · rw [hcount ((hA w).2.1 hw)]
      have hc : 0 < arch.card :=
        Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩⟩
      exact_mod_cast (show -(((arch.card + fin.card : ℕ)) : ℤ) < 0 by omega)
    · rw [hcount ((hB v).2.1 hv)]
      have hc : 0 < fin.card :=
        Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
      exact_mod_cast (show -(((arch.card + fin.card : ℕ)) : ℤ) < 0 by omega)

/-- Paper: Lemma 8.1.2.2, p. 394.
The poles of the S-local correcting factor are the union of the two archimedean families
and the periodic lattices at unramified finite places. -/
theorem sLocalRhoFactor_poles_iff (χ : PontryaginDual Jₛ) (s : ℂ) :
    let χ₀ := (⟨Circle.coeHom, continuous_subtype_val⟩ : Circle →ₜ* ℂ).comp χ
    let c := twistₛ χ₀ 0
    meromorphicOrderAt (fun z ↦ sLocalRhoFactor (twistₛ χ₀ z)) s < 0 ↔
      (∃ (w : InfinitePlace F) (hw : w.IsReal) (n : ℕ),
        let p := (realLocalEulerParameters w hw (sLocalInfiniteRestriction w c)).exists.choose
        s = -p.1 - ((2 * n + p.2.val : ℕ) : ℂ)) ∨
      (∃ (w : InfinitePlace F) (hw : w.IsComplex) (n : ℕ),
        let p := (complexLocalEulerParameters w hw (sLocalInfiniteRestriction w c)).exists.choose
        s = -p.1 - (p.2.natAbs : ℂ) / 2 - (n : ℂ)) ∨
      (∃ (v : S) (m : ℤ) (t : ℝ),
        let period := 2 * Real.pi / Real.log (v.val.asIdeal.absNorm : ℝ)
        t ∈ Ico 0 period ∧
          (∀ x : (v.val.adicCompletion F)ˣ,
            sLocalFiniteRestriction v c x =
              ((‖(x : v.val.adicCompletion F)‖ : ℝ) : ℂ) ^ ((t : ℂ) * Complex.I)) ∧
          s = (((m : ℝ) * period - t : ℝ) : ℂ) * Complex.I) := by
  intro χ₀ c
  have hψ : ∀ (v : S) (x : (v.val.adicCompletion F)ˣ), ‖sLocalFiniteRestriction v c x‖ = 1 := by
    intro v x
    change ‖((χ _ : Circle) : ℂ) * _ ^ (0 : ℂ)‖ = 1
    rw [Complex.cpow_zero, mul_one, Circle.norm_coe]
  refine (sLocalRhoFactor_poles_iff_count χ s).2.2.trans ?_
  rw [← or_assoc]
  refine or_congr ⟨?_, ?_⟩ ⟨?_, ?_⟩
  · rintro ⟨w, hw⟩
    by_cases hr : w.IsReal
    · exact Or.inl ⟨w, hr, (sLocalRhoFactor_poles_iff_real χ w hr s).2.1.mp hw⟩
    · have hc := InfinitePlace.not_isReal_iff_isComplex.mp hr
      exact Or.inr ⟨w, hc, (sLocalRhoFactor_poles_iff_complex χ w hc s).2.1.mp hw⟩
  · rintro (⟨w, hw, h⟩ | ⟨w, hw, h⟩)
    · exact ⟨w, (sLocalRhoFactor_poles_iff_real χ w hw s).2.1.mpr h⟩
    · exact ⟨w, (sLocalRhoFactor_poles_iff_complex χ w hw s).2.1.mpr h⟩
  · rintro ⟨v, hv⟩
    obtain ⟨π, hπ, h⟩ := sLocalRhoFactor_poles_iff_finite χ v
    obtain ⟨m, t, ht⟩ :=
      (sLocalRhoFactor_poles_iff_finite_explicit v.val _ (hψ v) π hπ s).mp ((h s).2.1.mp hv)
    exact ⟨v, m, t, ht⟩
  · rintro ⟨v, m, t, ht⟩
    obtain ⟨π, hπ, h⟩ := sLocalRhoFactor_poles_iff_finite χ v
    exact ⟨v, (h s).2.1.mpr
      ((sLocalRhoFactor_poles_iff_finite_explicit v.val _ (hψ v) π hπ s).mpr ⟨m, t, ht⟩)⟩

open Classical in
/-- Paper: Lemma 8.1.2.2, p. 394.
At a pole of the correcting factor, its order counts all the places where the
restricted local Tate factor has a pole. -/
theorem sLocalRhoFactor_orderAt_pole (χ : PontryaginDual Jₛ) (s : ℂ) :
    let χ₀ := (⟨Circle.coeHom, continuous_subtype_val⟩ : Circle →ₜ* ℂ).comp χ
    let c := fun z : ℂ ↦ twistₛ χ₀ z
    let ρ := fun z : ℂ ↦ sLocalRhoFactor (c z)
    let arch := Finset.univ.filter (fun w : InfinitePlace F ↦
      meromorphicOrderAt (fun z ↦ infiniteLocalTateFactor w (sLocalInfiniteRestriction w (c z))) s < 0)
    let fin := Finset.univ.filter (fun v : S ↦
      meromorphicOrderAt (fun z ↦ finiteLocalTateFactor v.val (sLocalFiniteRestriction v (c z))) s < 0)
    meromorphicOrderAt ρ s < 0 →
      meromorphicOrderAt ρ s = ((-((arch.card + fin.card : ℕ) : ℤ) : ℤ) : WithTop ℤ) := by
  intro χ₀ c ρ arch fin h
  have H := sLocalRhoFactor_poles_iff_count χ s
  exact H.2.1 (H.1 (Or.inl h))

section Expansion

set_option quotPrecheck false in
local notation "chart(" χ ")" => twistₛ
  ((⟨Circle.coeHom, continuous_subtype_val⟩ : Circle →ₜ* ℂ).comp χ)
set_option quotPrecheck false in
local notation "orderₛ(" χ "," s ")" =>
  meromorphicOrderAt (fun z ↦ sLocalRhoFactor (chart(χ) z)) s
set_option quotPrecheck false in
local notation "line(" σ "," y ")" => (σ : ℂ) + (y : ℂ) * Complex.I

/-- Functional equation and analyticity of the reflected zeta germ on the closed left half-plane. -/
private theorem sLocal_reflected_germ (χ : PontryaginDual Jₛ) (a : ℂ) (ha : a.re ≤ 0) (f : ℬₛ) :
    let Z := fun z ↦ sLocalIdelicZFunction f (chart(χ) z)
    let R := fun z ↦ sLocalRhoFactor (chart(χ) z)
    let D := fun z ↦ sLocalIdelicZFunction (sAdeleSchwartzFourier f) (chart(χ⁻¹) (1 - z))
    Z =ᶠ[𝓝[≠] a] (fun z ↦ R z * D z) ∧
      AnalyticAt ℂ D a ∧
      D a = sLocalIdelicZetaIntegral (sAdeleSchwartzFourier f) (chart(χ⁻¹) (1 - a)) ∧
      (zetaGerm(f, chart(χ) a)) = fun z ↦ Z (a + z) := by
  intro Z R D
  have hZm : Meromorphic Z := fun z ↦ ((sLocalIdelicZFunction_meromorphic f χ) (mem_univ z)).meromorphicAt
  have hRm : Meromorphic R := sLocalRhoFactor_meromorphic χ
  have hDm : Meromorphic D := fun z ↦
    (((sLocalIdelicZFunction_meromorphic (sAdeleSchwartzFourier f) χ⁻¹) (mem_univ (1 - z))).meromorphicAt).comp_analyticAt
      (g := fun u : ℂ ↦ 1 - u) (by fun_prop)
  have hmid : ∀ᶠ z : ℂ in 𝓝[≠] (1 / 2 : ℂ), z.re ∈ Ioo (0 : ℝ) 1 :=
    nhdsWithin_le_nhds ((isOpen_Ioo.preimage Complex.continuous_re).mem_nhds
      (by norm_num [mem_preimage, mem_Ioo]))
  have hstrip : ∀ z : ℂ, z.re ∈ Ioo (0 : ℝ) 1 → Z z = R z * D z := by
    intro z hz
    have hd : 0 < (1 - z).re := by simp; linarith [hz.2]
    dsimp only [Z, R, D]
    refine (sLocalIdelicZFunction_eq_integral f ⟨χ, z, hz.1, rfl⟩).trans ?_
    refine (sLocalIdelicZetaIntegral_functionalEquation f χ z hz).trans ?_
    apply congrArg (sLocalRhoFactor (chart(χ) z) * ·)
    exact (congrArg (sLocalIdelicZetaIntegral (sAdeleSchwartzFourier f)) (sLocal_dual_chart χ z)).trans
      (sLocalIdelicZFunction_eq_integral (sAdeleSchwartzFourier f) ⟨χ⁻¹, 1 - z, hd, rfl⟩).symm
  have hEq : Z =ᶠ[𝓝[≠] a] fun z ↦ R z * D z :=
    nhdsNE_le_codiscrete a (meromorphic_eq_of_germ hZm (fun z ↦ (hRm z).mul (hDm z))
      (hmid.mono fun z hz ↦ hstrip z hz))
  have hpos : 0 < (1 - a).re := by simp; linarith
  have hZa : AnalyticOnNhd ℂ (fun z ↦ sLocalIdelicZFunction (sAdeleSchwartzFourier f) (chart(χ⁻¹) z))
      (Complex.re ⁻¹' Ioi (0 : ℝ)) :=
    (sLocalIdelicZetaIntegral_analyticOn (sAdeleSchwartzFourier f) χ⁻¹).congr
      (isOpen_Ioi.preimage Complex.continuous_re)
      (fun z hz ↦ (sLocalIdelicZFunction_eq_integral _ ⟨χ⁻¹, z, hz, rfl⟩).symm)
  have hDa : AnalyticAt ℂ D a :=
    (hZa (1 - a) hpos).comp (analyticAt_const.sub analyticAt_id)
  have hDval : D a = sLocalIdelicZetaIntegral (sAdeleSchwartzFourier f) (chart(χ⁻¹) (1 - a)) :=
    sLocalIdelicZFunction_eq_integral _ ⟨χ⁻¹, 1 - a, hpos, rfl⟩
  have hch : zetaGerm(f, chart(χ) a) = fun z ↦ Z (a + z) :=
    funext fun z ↦ congrArg (sLocalIdelicZFunction f) (sLocal_chart_twist χ a z)
  exact ⟨hEq, hDa, hDval, hch⟩

/-- Polar multiplicity at a correcting-factor pole expressed via the reflected order. -/
private theorem sLocalPolarMultiplicity_reflectedOrder_aux (χ : PontryaginDual Jₛ) (a : ℂ)
    (ha : orderₛ(χ, a) < 0) (f : ℬₛ) :
    let r := meromorphicOrderAt
      (fun z ↦ sLocalIdelicZFunction (sAdeleSchwartzFourier f) (chart(χ⁻¹) (1 - z))) a
    sLocalPolarMultiplicity f (chart(χ) a) =
      if r = ⊤ then 0 else (-(orderₛ(χ, a)).untop₀ - r.untop₀).toNat := by
  intro r
  have hare : a.re ≤ 0 := (sLocalRhoFactor_poles_iff_count χ a).1 (Or.inl ha)
  obtain ⟨hEq, hDa, -, hch⟩ := sLocal_reflected_germ χ a hare f
  have hL : AnalyticAt ℂ (fun z : ℂ ↦ a + z) 0 := analyticAt_const.add analyticAt_id
  have hdL : deriv (fun z : ℂ ↦ a + z) 0 ≠ 0 := by
    rw [((hasDerivAt_id' (0 : ℂ)).const_add a).deriv]
    exact one_ne_zero
  have hord : meromorphicOrderAt (zetaGerm(f, chart(χ) a)) 0 = orderₛ(χ, a) + r := by
    rw [hch]
    change meromorphicOrderAt ((fun z ↦ sLocalIdelicZFunction f (chart(χ) z)) ∘ (fun z ↦ a + z)) 0 = _
    rw [meromorphicOrderAt_comp_of_deriv_ne_zero hL hdL, add_zero, meromorphicOrderAt_congr hEq]
    exact meromorphicOrderAt_mul (sLocalRhoFactor_meromorphic χ a) hDa.meromorphicAt
  cases hR : orderₛ(χ, a) with
  | top =>
    rw [hR] at ha
    exact absurd ha (not_lt.mpr le_top)
  | coe n =>
    rw [sLocalPolarMultiplicity, hord, hR]
    cases hr : r with
    | top => simp
    | coe k =>
      simp only [← WithTop.coe_add, WithTop.untop₀_coe, WithTop.coe_ne_top, ↓reduceIte]
      congr 1
      ring

/-- Paper: Lemma 8.1.2.2, p. 395.
At a correcting-factor pole the largest test multiplicity is the pole order, and some
Schwartz–Bruhat test attains it. -/
theorem isGreatest_sLocalPolarMultiplicity (χ : PontryaginDual Jₛ) (a : ℂ)
    (ha : orderₛ(χ, a) < 0) :
    IsGreatest (Set.range (fun f : ℬₛ ↦ sLocalPolarMultiplicity f (chart(χ) a)))
      (-(orderₛ(χ, a)).untop₀).toNat := by
  have hare : a.re ≤ 0 := (sLocalRhoFactor_poles_iff_count χ a).1 (Or.inl ha)
  have hpos : 0 < (1 - a).re := by simp; linarith
  constructor
  · obtain ⟨g, -, hg⟩ := sLocal_exists_real_test (F := F) (S := S) (chart(χ⁻¹) (1 - a))
      ⟨χ⁻¹, 1 - a, hpos, rfl⟩
    refine ⟨sAdeleSchwartzFourier g, ?_⟩
    dsimp only
    obtain ⟨-, hDa, hDval, -⟩ := sLocal_reflected_germ χ a hare (sAdeleSchwartzFourier g)
    have hneg1 : (QuotientGroup.mk (-1 : (SAdeleRing F S)ˣ) : Jₛ) = 1 :=
      (sIdeleQuotient_mk_eq_one F S (-1)).2 ⟨-1, by apply Units.ext; simp⟩
    have hinv : sLocalIdelicZetaIntegral (sAdeleSchwartzFourier (sAdeleSchwartzFourier g))
        (chart(χ⁻¹) (1 - a)) = sLocalIdelicZetaIntegral g (chart(χ⁻¹) (1 - a)) := by
      let : MeasurableSpace (SAdeleRing F S) := instMeasurableSpaceSAdeleRing F S
      let : T2Space (SAdeleRing F S)ˣ := (sIdeleGroup_description F S).2.1
      let : LocallyCompactSpace (SAdeleRing F S)ˣ := (sIdeleGroup_description F S).2.2.1
      let : BorelSpace (SAdeleRing F S)ˣ := sIdeleGroup_borelSpace
      let := sMultiplicativeTamagawaMeasure_isHaarMeasure (F := F) (S := S)
      change (∫ x : (SAdeleRing F S)ˣ,
        sAdeleSchwartzFourier (sAdeleSchwartzFourier g) (Multiplicative.ofAdd x.val) *
          chart(χ⁻¹) (1 - a) (QuotientGroup.mk x) ∂sMultiplicativeTamagawaMeasure F S) =
        ∫ x : (SAdeleRing F S)ˣ,
          g (Multiplicative.ofAdd x.val) *
            chart(χ⁻¹) (1 - a) (QuotientGroup.mk x) ∂sMultiplicativeTamagawaMeasure F S
      have hcongr : ∀ x : (SAdeleRing F S)ˣ,
          sAdeleSchwartzFourier (sAdeleSchwartzFourier g) (Multiplicative.ofAdd x.val) *
            chart(χ⁻¹) (1 - a) (QuotientGroup.mk x) =
          g (Multiplicative.ofAdd ((-1 : (SAdeleRing F S)ˣ) * x).val) *
            chart(χ⁻¹) (1 - a) (QuotientGroup.mk ((-1 : (SAdeleRing F S)ˣ) * x)) := by
        intro x
        rw [sLocal_fourier_inversion g x.val, Units.val_mul, Units.val_neg, Units.val_one,
          neg_one_mul, QuotientGroup.mk_mul, hneg1, one_mul]
      simp_rw [hcongr]
      exact MeasureTheory.integral_mul_left_eq_self
        (fun x : (SAdeleRing F S)ˣ ↦ g (Multiplicative.ofAdd x.val) *
          chart(χ⁻¹) (1 - a) (QuotientGroup.mk x)) (-1)
    have hDne : sLocalIdelicZFunction (sAdeleSchwartzFourier (sAdeleSchwartzFourier g))
        (chart(χ⁻¹) (1 - a)) ≠ 0 := by
      dsimp only at hDval
      rw [hDval, hinv]
      exact hg
    have hr0 : meromorphicOrderAt
        (fun z ↦ sLocalIdelicZFunction (sAdeleSchwartzFourier (sAdeleSchwartzFourier g))
          (chart(χ⁻¹) (1 - z))) a = 0 := by
      rw [hDa.meromorphicOrderAt_eq,
        analyticOrderAt_eq_zero (f := fun z ↦ sLocalIdelicZFunction
          (sAdeleSchwartzFourier (sAdeleSchwartzFourier g)) (chart(χ⁻¹) (1 - z))) |>.mpr
          (Or.inr hDne)]
      simp
    rw [sLocalPolarMultiplicity_reflectedOrder_aux χ a ha (sAdeleSchwartzFourier g)]
    simp [hr0]
  · rintro _ ⟨f, rfl⟩
    dsimp only
    obtain ⟨-, hDa, -, -⟩ := sLocal_reflected_germ χ a hare f
    rw [sLocalPolarMultiplicity_reflectedOrder_aux χ a ha f]
    have hrnn : 0 ≤ meromorphicOrderAt
        (fun z ↦ sLocalIdelicZFunction (sAdeleSchwartzFourier f) (chart(χ⁻¹) (1 - z))) a :=
      hDa.meromorphicOrderAt_nonneg
    cases hr : meromorphicOrderAt
        (fun z ↦ sLocalIdelicZFunction (sAdeleSchwartzFourier f) (chart(χ⁻¹) (1 - z))) a with
    | top => simp
    | coe k =>
      rw [hr] at hrnn
      have hk : (0 : ℤ) ≤ k := WithTop.coe_le_coe.mp hrnn
      simp only [WithTop.coe_ne_top, ↓reduceIte, WithTop.untop₀_coe]
      exact Int.toNat_le_toNat (by omega)

/-- Paper: Lemma 8.1.2.2, p. 395.
The leading Laurent coefficient is the leading coefficient of the correcting factor times
the reflected Fourier integral. The former is the nonzero limit after clearing the pole. -/
theorem sLocalZLaurentCoeff_leading_reflected (χ : PontryaginDual Jₛ) (a : ℂ)
    (ha : orderₛ(χ, a) < 0) :
    let M := (-(orderₛ(χ, a)).untop₀).toNat
    ∃ b : ℂ, b ≠ 0 ∧
      Tendsto (fun z ↦ (z - a) ^ M * sLocalRhoFactor (chart(χ) z)) (𝓝[≠] a) (𝓝 b) ∧
      ∀ f : ℬₛ, sLocalZLaurentCoeff f (chart(χ) a) (-(M : ℤ)) =
        b * sLocalIdelicZetaIntegral (sAdeleSchwartzFourier f) (chart(χ⁻¹) (1 - a)) := by
  intro M
  have hare : a.re ≤ 0 := (sLocalRhoFactor_poles_iff_count χ a).1 (Or.inl ha)
  have hord : orderₛ(χ, a) = (-(M : ℤ) : WithTop ℤ) := by
    cases hR : orderₛ(χ, a) with
    | top => rw [hR] at ha; exact absurd ha (not_lt.mpr le_top)
    | coe n =>
      rw [hR] at ha
      have hn : n < 0 := WithTop.coe_lt_coe.mp ha
      simp only [M, hR, WithTop.untop₀_coe]
      change (n : WithTop ℤ) = ((-(((-n).toNat : ℤ)) : ℤ) : WithTop ℤ)
      congr 1
      omega
  obtain ⟨h, hh, hha, hReq⟩ :=
    (meromorphicOrderAt_eq_int_iff (sLocalRhoFactor_meromorphic χ a)).mp hord
  refine ⟨h a, hha, ?_, fun f ↦ ?_⟩
  · refine (hh.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [hReq, self_mem_nhdsWithin] with z hz hza
    have hsub : z - a ≠ 0 := sub_ne_zero.mpr hza
    simp only [smul_eq_mul] at hz
    rw [hz, zpow_neg, zpow_natCast, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero M hsub), one_mul]
  · obtain ⟨hEq, hDa, hDval, hch⟩ := sLocal_reflected_germ χ a hare f
    have hshift : Tendsto (fun z : ℂ ↦ a + z) (𝓝[≠] 0) (𝓝[≠] a) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · simpa using ((by fun_prop : Continuous (fun z : ℂ ↦ a + z)).tendsto (0 : ℂ)).mono_left
          nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with z hz
        simpa using hz
    let G : ℂ → ℂ := fun z ↦ h (a + z) *
      sLocalIdelicZFunction (sAdeleSchwartzFourier f) (chart(χ⁻¹) (1 - (a + z)))
    have hGa : AnalyticAt ℂ G 0 :=
      (hh.comp_of_eq (analyticAt_const.add analyticAt_id) (add_zero a)).mul
        (hDa.comp_of_eq (analyticAt_const.add analyticAt_id) (add_zero a))
    have hch' (z : ℂ) : sLocalIdelicZFunction f (twistₛ (chart(χ) a) z) =
        sLocalIdelicZFunction f (chart(χ) (a + z)) := congrFun hch z
    rw [sLocalZLaurentCoeff]
    simp_rw [hch']
    rw [complexResidue_congr_nhdsNE (g₂ := fun z ↦ G z / (z - 0)) ?_]
    · rw [complexResidue_div_sub hGa]
      simp only [G, add_zero]
      dsimp only at hDval
      rw [hDval]
    · filter_upwards [hshift.eventually hEq, hshift.eventually hReq, self_mem_nhdsWithin]
        with z hZz hRz hz0
      have hz0' : z ≠ 0 := hz0
      simp only [add_sub_cancel_left, smul_eq_mul] at hRz
      simp only [G, hZz, hRz, sub_zero]
      rw [zpow_add_one₀ hz0', mul_assoc]
      have hpow : z ^ (-(M : ℤ)) ≠ 0 := zpow_ne_zero _ hz0'
      field_simp [hpow, hz0']

/-- Paper: Lemma 8.1.2.2, p. 395.
A reflected zero of order r cancels r orders of the pole, down to zero. An identically
vanishing reflected germ cancels the entire pole. -/
theorem sLocalPolarMultiplicity_reflectedOrder (χ : PontryaginDual Jₛ) (a : ℂ)
    (ha : orderₛ(χ, a) < 0) (f : ℬₛ) :
    let r := meromorphicOrderAt
      (fun z ↦ sLocalIdelicZFunction (sAdeleSchwartzFourier f) (chart(χ⁻¹) (1 - z))) a
    sLocalPolarMultiplicity f (chart(χ) a) =
      if r = ⊤ then 0 else (-(orderₛ(χ, a)).untop₀ - r.untop₀).toNat :=
  sLocalPolarMultiplicity_reflectedOrder_aux χ a ha f

/-- Paper: Theorem 8.1.2.3, p. 396.
There are finitely many distinct candidate poles between two finite heights, including
both endpoints of the real interval from minus A to zero. -/
theorem finite_sLocalThetaExpansionPoles (χ : PontryaginDual Jₛ) (A lo hi : ℝ) :
    {a : ℂ | a.re ∈ Icc (-A) 0 ∧ a.im ∈ Ioo lo hi ∧ orderₛ(χ, a) < 0}.Finite := by
  refine (finite_rectanglePoles (f := fun z ↦ sLocalRhoFactor (chart(χ) z))
    (a := -A - 2) (b := 2) (σ₁ := -A - 1) (σ₂ := 1) (t₁ := lo) (t₂ := hi)
    (sLocalRhoFactor_meromorphic χ).meromorphicOn (by linarith) (by norm_num)).subset ?_
  rintro a ⟨hre, him, hord⟩
  exact ⟨⟨by linarith [hre.1], by linarith [hre.2]⟩, him, hord⟩

/-- Shifting the center of a circle residue translates its argument. -/
private theorem complexResidue_shift (g : ℂ → ℂ) (a : ℂ) :
    complexResidue g a = complexResidue (fun w ↦ g (a + w)) 0 := by
  unfold complexResidue
  congr 1
  funext r
  congr 1
  simp only [circleIntegral, deriv_circleMap]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  have hmap : circleMap a r θ = a + circleMap 0 r θ := by simp [circleMap]
  rw [hmap]

/-- The `n`-th Cauchy power series coefficient equals the `n`-th derivative divided by `n!`. -/
private theorem cauchyPowerSeries_eq_iteratedDeriv_div_factorial {h : ℂ → ℂ} {R : ℝ≥0}
    (hR : 0 < R) (hh : DifferentiableOn ℂ h (Metric.closedBall 0 R)) (n : ℕ) :
    cauchyPowerSeries h 0 R n (fun _ ↦ 1) = iteratedDeriv n h 0 / (n.factorial : ℂ) := by
  have hp : HasFPowerSeriesOnBall h (cauchyPowerSeries h 0 R) 0 R := hh.hasFPowerSeriesOnBall hR
  have hfac := hp.factorial_smul (1 : ℂ) n
  rw [nsmul_eq_mul, ← iteratedDeriv_eq_iteratedFDeriv] at hfac
  have hne : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  exact eq_div_of_mul_eq hne (by simpa [mul_comm] using hfac)

/-- Paper: Theorem 8.1.2.3, p. 401.
The full Mellin residue uses the negative Laurent coefficients through the test's actual
multiplicity. At a regular point the sum is empty. -/
theorem sLocalZLaurentCoeff_mellinResidue (χ : PontryaginDual Jₛ) (f : ℬₛ)
    (a : ℂ) (t : ℝ) (ht : 0 < t) :
    complexResidue (fun z ↦ (t : ℂ) ^ (-z) * sLocalIdelicZFunction f (chart(χ) z)) a =
      (t : ℂ) ^ (-a) * ∑ j ∈ Finset.range (sLocalPolarMultiplicity f (chart(χ) a)),
        sLocalZLaurentCoeff f (chart(χ) a) (-(j : ℤ) - 1) *
          ((-Real.log t : ℝ) : ℂ) ^ j / j.factorial := by
  let g : ℂ → ℂ := zetaGerm(f, chart(χ) a)
  let N : ℕ := sLocalPolarMultiplicity f (chart(χ) a)
  have hch : ∀ w : ℂ, sLocalIdelicZFunction f (chart(χ) (a + w)) = g w := fun w ↦
    congrArg (sLocalIdelicZFunction f) (sLocal_chart_twist χ a w).symm
  have hg : MeromorphicAt g 0 := by
    have hfun : g = (fun z ↦ sLocalIdelicZFunction f (chart(χ) z)) ∘ (fun w ↦ a + w) :=
      funext fun w ↦ (hch w).symm
    rw [hfun]
    exact (((sLocalIdelicZFunction_meromorphic f χ).meromorphicOn (a + 0) trivial)).comp_analyticAt
      (g := fun w : ℂ ↦ a + w) (by fun_prop)
  -- Express `g` on a punctured neighborhood of `0` as `w ^ (-N) * h₀ w` with `h₀` analytic at `0`.
  have hh0_ex : ∃ h₀ : ℂ → ℂ, AnalyticAt ℂ h₀ 0 ∧ g =ᶠ[𝓝[≠] 0] fun w ↦ w ^ (-(N : ℤ)) * h₀ w := by
    cases ho : meromorphicOrderAt g 0 with
    | top =>
      refine ⟨0, analyticAt_const, ?_⟩
      filter_upwards [meromorphicOrderAt_eq_top_iff.mp ho] with w hw
      simp [hw]
    | coe k =>
      obtain ⟨u, hu, -, heq⟩ := (meromorphicOrderAt_eq_int_iff hg).mp ho
      have hNk : (0 : ℤ) ≤ (N : ℤ) + k := by
        simp only [N, sLocalPolarMultiplicity, g, ho, WithTop.untop₀_coe]
        omega
      let d : ℕ := ((N : ℤ) + k).toNat
      have hd : (d : ℤ) = (N : ℤ) + k := Int.toNat_of_nonneg hNk
      refine ⟨fun w ↦ w ^ d * u w, (analyticAt_id.pow d).mul hu, ?_⟩
      filter_upwards [heq, self_mem_nhdsWithin] with w hw hw0
      have hw0' : w ≠ 0 := hw0
      simp only [sub_zero, smul_eq_mul] at hw
      rw [hw, ← mul_assoc, ← zpow_natCast, hd, ← zpow_add₀ hw0', neg_add_cancel_left]
  obtain ⟨h₀, hh₀, hg_eq⟩ := hh0_ex
  obtain ⟨R₀, hR₀, hR₀h⟩ := hh₀.exists_ball_analyticOnNhd
  let R : ℝ≥0 := ⟨R₀ / 2, by positivity⟩
  have hR : (0 : ℝ≥0) < R := by change (0 : ℝ) < R₀ / 2; positivity
  have hRR : (R : ℝ) < R₀ := by change R₀ / 2 < R₀; linarith
  have hh₀_diff : DifferentiableOn ℂ h₀ (Metric.closedBall 0 R) := fun z hz ↦
    (hR₀h z (Metric.closedBall_subset_ball hRR hz)).differentiableAt.differentiableWithinAt
  let g' : ℂ → ℂ := fun w ↦ w ^ (-(N : ℤ)) * h₀ w
  -- Each negative Laurent coefficient up to `-N` is a Taylor coefficient of `h₀`.
  have hcoeff (j : ℕ) (hj : j < N) :
      sLocalZLaurentCoeff f (chart(χ) a) (-(j : ℤ) - 1) =
        iteratedDeriv (N - 1 - j) h₀ 0 / ((N - 1 - j).factorial : ℂ) := by
    rw [sLocalZLaurentCoeff, complexResidue_congr_nhdsNE (g₂ := fun w ↦ g' w / w ^ ((-(j : ℤ) - 1) + 1)) ?_]
    · have hres : complexResidue (fun w ↦ g' w / w ^ ((-(j : ℤ) - 1) + 1)) 0 =
          cauchyPowerSeries h₀ 0 R (N - 1 - j) (fun _ ↦ 1) := by
        refine (tendsto_const_nhds.congr' ?_).limUnder_eq
        filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < R from hR)] with r hr
        have hc := sLocalZLaurentCoeff_hasLaurentSeries_circleIntegral (g := g') hR hh₀_diff
          (fun w _ ↦ rfl) (-(j : ℤ) - 1) hr
        rw [ite_eq_left (by omega : -(N : ℤ) ≤ -(j : ℤ) - 1),
          show (-(j : ℤ) - 1 + (N : ℤ)).toNat = N - 1 - j by omega] at hc
        exact hc.symm
      rw [hres, cauchyPowerSeries_eq_iteratedDeriv_div_factorial hR hh₀_diff]
    · filter_upwards [hg_eq] with w hw
      change g w / _ = g' w / _
      rw [hw]
  -- Write `(t : ℂ) ^ (-(a + w)) = (t : ℂ) ^ (-a) * exp (λ * w)`.
  set lam : ℂ := ((-Real.log t : ℝ) : ℂ) with hlam
  let E : ℂ → ℂ := fun w ↦ (t : ℂ) ^ (-a) * Complex.exp (lam * w)
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hpow (w : ℂ) : (t : ℂ) ^ (-(a + w)) = E w := by
    dsimp only [E]
    rw [neg_add, Complex.cpow_add _ _ ht0]
    congr 1
    rw [Complex.cpow_def_of_ne_zero ht0, ← Complex.ofReal_log ht.le]
    congr 1
    rw [hlam]
    push_cast
    ring
  have hEdiff : Differentiable ℂ E := by fun_prop
  have hEderiv : ∀ j : ℕ, iteratedDeriv j E = fun w ↦ (t : ℂ) ^ (-a) * lam ^ j * Complex.exp (lam * w) := by
    intro j
    induction j with
    | zero => funext w; simp [E]
    | succ j ih =>
      rw [iteratedDeriv_succ, ih]
      funext w
      have hd : HasDerivAt (fun u : ℂ ↦ (t : ℂ) ^ (-a) * lam ^ j * Complex.exp (lam * u))
          ((t : ℂ) ^ (-a) * lam ^ j * (Complex.exp (lam * w) * lam)) w :=
        (((hasDerivAt_id' w).const_mul lam).cexp.congr_deriv (by ring)).const_mul _
      rw [hd.deriv]
      ring
  have hEderiv0 (j : ℕ) : iteratedDeriv j E 0 = (t : ℂ) ^ (-a) * lam ^ j := by
    rw [hEderiv j]
    simp
  -- Compute the shifted residue using the circle-integral formula at `k = -1`.
  rw [complexResidue_shift]
  have hcongr : (fun w ↦ (t : ℂ) ^ (-(a + w)) * sLocalIdelicZFunction f (chart(χ) (a + w))) =ᶠ[𝓝[≠] 0]
      (fun w ↦ (w ^ (-(N : ℤ)) * (E w * h₀ w)) / w ^ ((-1 : ℤ) + 1)) := by
    filter_upwards [hg_eq] with w hw
    rw [hpow w, hch w, hw]
    simp only [neg_add_cancel, zpow_zero, div_one]
    ring
  rw [complexResidue_congr_nhdsNE hcongr]
  have hEh_diff : DifferentiableOn ℂ (E * h₀) (Metric.closedBall 0 R) :=
    hEdiff.differentiableOn.mul hh₀_diff
  have hres : complexResidue (fun w ↦ (w ^ (-(N : ℤ)) * (E w * h₀ w)) / w ^ ((-1 : ℤ) + 1)) 0 =
      if (-(N : ℤ)) ≤ -1 then cauchyPowerSeries (E * h₀) 0 R (-1 + (N : ℤ)).toNat (fun _ ↦ 1) else 0 := by
    refine (tendsto_const_nhds.congr' ?_).limUnder_eq
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < R from hR)] with r hr
    exact (sLocalZLaurentCoeff_hasLaurentSeries_circleIntegral (g := fun w ↦ w ^ (-(N : ℤ)) * (E w * h₀ w))
      (h := E * h₀) hR hEh_diff (fun w _ ↦ rfl) (-1) hr).symm
  rw [hres]
  by_cases hN : N = 0
  · have hN' : sLocalPolarMultiplicity f (chart(χ) a) = 0 := hN
    simp [hN, hN']
  · have hNpos : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr hN
    rw [ite_eq_left (by omega : -(N : ℤ) ≤ -1), show (-1 + (N : ℤ)).toNat = N - 1 by omega,
      cauchyPowerSeries_eq_iteratedDeriv_div_factorial hR hEh_diff]
    have hE_cd : ContDiffAt ℂ (N - 1) E 0 := (hEdiff.analyticAt 0).contDiffAt.of_le le_top
    have hh₀_cd : ContDiffAt ℂ (N - 1) h₀ 0 := hh₀.contDiffAt.of_le le_top
    rw [iteratedDeriv_mul hE_cd hh₀_cd, show N - 1 + 1 = N by omega, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjN : j < N := Finset.mem_range.mp hj
    rw [hEderiv0 j, hcoeff j hjN]
    have hch_fac : ((N - 1).choose j : ℂ) * (j.factorial : ℂ) * ((N - 1 - j).factorial : ℂ) =
        ((N - 1).factorial : ℂ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial (show j ≤ N - 1 by omega)
    have hfj : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    have hfnj : ((N - 1 - j).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hch0 : ((N - 1).choose j : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (show j ≤ N - 1 by omega)).ne'
    rw [← hch_fac]
    field_simp [hfj, hfnj, hch0]

/-- Every pole of `sLocalRhoFactor (chart(χ) ·)` has nonpositive half-integer real part, and
outside a bounded height range only finite places can contribute poles. -/
private theorem sLocalRhoFactor_pole_halfInt_and_height (χ : PontryaginDual Jₛ) :
    (∀ a : ℂ, orderₛ(χ, a) < 0 → a.re ≤ 0 ∧ ∃ k : ℤ, 2 * a.re = k) ∧
    ∃ R : ℝ, 1 ≤ R ∧ ∀ a : ℂ, orderₛ(χ, a) < 0 → R ≤ |a.im| →
      ∃ v : S, meromorphicOrderAt
        (fun z ↦ finiteLocalTateFactor v.val (sLocalFiniteRestriction v (chart(χ) z))) a < 0 := by
  classical
  have hreal_re (w : InfinitePlace F) (hw : w.IsReal) :
      ((realLocalEulerParameters w hw
        (sLocalInfiniteRestriction w (chart(χ) 0))).exists.choose.1).re = 0 := by
    obtain ⟨η, ha, -⟩ := sLocalInfinite_charts χ w
    obtain ⟨t, a, ht, hbase⟩ := realPlaceUnitary_shape w hw η
    have hsh := realChart_shape w hw η t a hbase
    have h0 := hsh 0
    rw [← ha 0] at h0
    have hp := (realLocalEulerParameters w hw _).unique
      (realLocalEulerParameters w hw _).exists.choose_spec (y₂ := (0 + t, a)) h0
    rw [hp]
    simpa using ht
  have hcomplex_re (w : InfinitePlace F) (hw : w.IsComplex) :
      ((complexLocalEulerParameters w hw
        (sLocalInfiniteRestriction w (chart(χ) 0))).exists.choose.1).re = 0 := by
    obtain ⟨η, ha, -⟩ := sLocalInfinite_charts χ w
    obtain ⟨t, r, ht, hbase⟩ := complexPlaceUnitary_shape w hw η
    have hsh := complexChart_shape w hw η t r hbase
    have h0 := hsh 0
    rw [← ha 0] at h0
    have hp := (complexLocalEulerParameters w hw _).unique
      (complexLocalEulerParameters w hw _).exists.choose_spec (y₂ := (0 + t, r)) h0
    rw [hp]
    simpa using ht
  let imBound (w : InfinitePlace F) : ℝ :=
    if hw : w.IsReal then
      |(-(realLocalEulerParameters w hw
        (sLocalInfiniteRestriction w (chart(χ) 0))).exists.choose.1).im|
    else
      |(-(complexLocalEulerParameters w (InfinitePlace.not_isReal_iff_isComplex.mp hw)
        (sLocalInfiniteRestriction w (chart(χ) 0))).exists.choose.1).im|
  have himBound_nonneg (w : InfinitePlace F) : 0 ≤ imBound w := by
    dsimp only [imBound]; split_ifs <;> exact abs_nonneg _
  let R : ℝ := 1 + ∑ w : InfinitePlace F, imBound w
  have hR_ge1 : 1 ≤ R := by
    have hsum : 0 ≤ ∑ w : InfinitePlace F, imBound w :=
      Finset.sum_nonneg fun w _ ↦ himBound_nonneg w
    linarith
  have himBound_lt (w : InfinitePlace F) : imBound w < R := by
    have hle : imBound w ≤ ∑ w' : InfinitePlace F, imBound w' :=
      Finset.single_le_sum (fun w' _ ↦ himBound_nonneg w') (Finset.mem_univ w)
    linarith
  refine ⟨fun a ha ↦ ?_, R, hR_ge1, fun a ha hR ↦ ?_⟩
  · have hare : a.re ≤ 0 := (sLocalRhoFactor_poles_iff_count χ a).1 (Or.inl ha)
    refine ⟨hare, ?_⟩
    rcases (sLocalRhoFactor_poles_iff χ a).mp ha with
      ⟨w, hw, n, h⟩ | ⟨w, hw, n, h⟩ | ⟨v, m, t, -, -, h⟩
    · dsimp only at h
      let p := (realLocalEulerParameters w hw (sLocalInfiniteRestriction w (chart(χ) 0))).exists.choose
      refine ⟨-((2 * (2 * n + p.2.val) : ℕ) : ℤ), ?_⟩
      have hre : a.re = -((2 * n + p.2.val : ℕ) : ℝ) := by
        rw [h]
        simp only [Complex.sub_re, Complex.neg_re, Complex.natCast_re, hreal_re w hw, neg_zero,
          zero_sub, p]
      rw [hre]; push_cast; ring
    · dsimp only at h
      let p := (complexLocalEulerParameters w hw (sLocalInfiniteRestriction w (chart(χ) 0))).exists.choose
      refine ⟨-((p.2.natAbs + 2 * n : ℕ) : ℤ), ?_⟩
      have hre : a.re = -(p.2.natAbs : ℝ) / 2 - (n : ℝ) := by
        rw [h]
        simp only [Complex.sub_re, Complex.neg_re, Complex.div_ofNat_re, Complex.natCast_re,
          hcomplex_re w hw, neg_zero, zero_sub, neg_div, p]
      rw [hre, Int.cast_neg, Int.cast_natCast, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      ring
    · refine ⟨0, ?_⟩
      rw [h]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_zero, zero_mul, sub_zero, Int.cast_zero]
  · rcases (sLocalRhoFactor_poles_iff_count χ a).2.2.mp ha with ⟨w, hw⟩ | ⟨v, hv⟩
    · exfalso
      by_cases hwr : w.IsReal
      · obtain ⟨n, hn⟩ := (sLocalRhoFactor_poles_iff_real χ w hwr a).2.1.mp hw
        have him : |a.im| = imBound w := by
          rw [hn]; simp [imBound, hwr]
        linarith [himBound_lt w]
      · have hwc := InfinitePlace.not_isReal_iff_isComplex.mp hwr
        obtain ⟨n, hn⟩ := (sLocalRhoFactor_poles_iff_complex χ w hwc a).2.1.mp hw
        have him : |a.im| = imBound w := by
          rw [hn]; simp [imBound, hwr]
        linarith [himBound_lt w]
    · exact ⟨v, hv⟩

/-- Above the archimedean pole height bound, any point where the reciprocal finite Euler product
of a global lift does not vanish is regular for `sLocalRhoFactor (chart(χ) ·)`. -/
private theorem sLocalRhoFactor_nonneg_of_reciprocalEuler_ne_zero (χ : PontryaginDual Jₛ)
    (η : PontryaginDual C𝔽) (hη : ideleClassNormTwist η 0 ∈ unramifiedOutside F S)
    (hχ : sIdeleRestriction F S ⟨ideleClassNormTwist η 0, hη⟩ = chart(χ) 0)
    {R : ℝ}
    (hR : ∀ a : ℂ, orderₛ(χ, a) < 0 → R ≤ |a.im| →
      ∃ v : S, meromorphicOrderAt
        (fun z ↦ finiteLocalTateFactor v.val (sLocalFiniteRestriction v (chart(χ) z))) a < 0)
    {a : ℂ} (haR : R ≤ |a.im|) (hne : reciprocalPartialHeckeEulerProduct η S a ≠ 0) :
    0 ≤ orderₛ(χ, a) := by
  by_contra hlt
  push Not at hlt
  obtain ⟨v, hv⟩ := hR a hlt haR
  obtain ⟨π, hπ, hfin⟩ := sLocalRhoFactor_poles_iff_finite χ v
  have hψnorm (x : (v.val.adicCompletion F)ˣ) : ‖sLocalFiniteRestriction v (chart(χ) 0) x‖ = 1 := by
    change ‖((χ _ : Circle) : ℂ) * _ ^ (0 : ℂ)‖ = 1
    rw [Complex.cpow_zero, mul_one, Circle.norm_coe]
  obtain ⟨m, t, ht_mem, hψt, ha_eq⟩ :=
    (sLocalRhoFactor_poles_iff_finite_explicit v.val _ hψnorm π hπ a).mp ((hfin a).2.1.mp hv)
  have hmatch (x : (v.val.adicCompletion F)ˣ) :
      sLocalFiniteRestriction v (chart(χ) 0) x =
        finitePlaceRestriction F v.val (ideleClassNormTwist η 0) x := by
    let sProdUnits := ContinuousMulEquiv.prodUnits (InfiniteAdeleRing F)
      ((u : S) → u.val.adicCompletion F)
    let g := sProdUnits.symm (1, ContinuousMulEquiv.piUnits.symm
      (@Pi.mulSingle _ _ _ (Classical.decEq _) v x))
    have hbase := DFunLike.congr_fun hχ (QuotientGroup.mk g)
    rw [sIdeleRestriction_mk] at hbase
    have hins : sIdeleInsertion F S g = IdeleGroup.ofAdicCompletion (𝓞 F) F v.val x :=
      sIdeleInsertion_finiteUnit v x
    exact hbase.symm.trans (congrArg (ideleClassNormTwist η 0) (congrArg QuotientGroup.mk hins))
  have hunram : (ideleClassNormTwist η 0).IsUnramifiedAt v.val := by
    rw [HeckeCharacter.isUnramifiedAt_iff]
    intro u
    let x := Units.map (v.val.adicCompletionIntegers F).subtype.toMonoidHom u
    change (ideleClassNormTwist η 0).restrict v.val x.val = 1
    have hrest : (ideleClassNormTwist η 0).restrict v.val x.val =
        finitePlaceRestriction F v.val (ideleClassNormTwist η 0) x := by
      rw [HeckeCharacter.restrict, MulChar.ofUnitHom_coe]; rfl
    rw [hrest, ← hmatch x, hψt x, finite_integer_unit_norm v.val u, Complex.ofReal_one,
      Complex.one_cpow]
  have hloc : (ideleClassNormTwist η 0).localValue v.val =
      (v.val.asIdeal.absNorm : ℂ) ^ (-(t : ℂ) * Complex.I) := by
    let hπ₀ := (Valued.v : Valuation (v.val.adicCompletion F)
      (WithZero (Multiplicative ℤ))).exists_isUniformizer_of_isCyclic_of_nontrivial
    let π₀ : (v.val.adicCompletion F)ˣ := Units.mk0 hπ₀.choose hπ₀.choose_spec.ne_zero
    rw [hunram.localValue_eq π₀.val hπ₀.choose_spec]
    have hrest : (ideleClassNormTwist η 0).restrict v.val π₀.val =
        finitePlaceRestriction F v.val (ideleClassNormTwist η 0) π₀ := by
      rw [HeckeCharacter.restrict, MulChar.ofUnitHom_coe]; rfl
    rw [hrest, ← hmatch π₀, hψt π₀, Units.val_mk0,
      norm_uniformizer_adicCompletion v.val _ hπ₀.choose_spec,
      Complex.ofReal_inv, Complex.inv_cpow_ofReal_nonneg (Nat.cast_nonneg _), ← Complex.cpow_neg,
      Complex.ofReal_natCast, neg_mul]
  exact hne ((reciprocalPartialHeckeEulerProduct_zeros_iff η S a).mpr
    ⟨v.val, v.property, hunram, t, m, ht_mem, hloc, ha_eq⟩)

/-- Mellin inversion on `Re z = 1/2` expresses homogeneous theta as a vertical line integral of the
S-local zeta function. -/
private theorem sLocalHomogeneousAdelicTheta_eq_verticalLineIntegral
    (χ : PontryaginDual Jₛ) (f : ℬₛ) (g : Jₛ) :
    let r (x : Jₛ) : ℝ := (mₛ x).val
    let ω := χ.comp (⟨(mₛ).ker.subtype, continuous_subtype_val⟩ : (mₛ).ker →ₜ* Jₛ)
    sLocalHomogeneousAdelicTheta F S ω f g =
      star (χ g : ℂ) / (2 * (Real.pi : ℂ) * Complex.I) *
        verticalLineIntegral (fun z ↦ (r g : ℂ) ^ (-z) * sLocalIdelicZFunction f (chart(χ) z))
          (1 / 2) := by
  intro r ω
  let p := Units.map (adeleProjection F S).toMonoidHom
  have hp : Continuous p := (continuous_fst.prodMk (continuous_pi fun v : S ↦
    (RestrictedProduct.continuous_eval v.val).comp continuous_snd)).units_map _
  let τ : ℝ≥0ˣ →ₜ* (SAdeleRing F S)ˣ := ⟨p.comp (canonicalIdeleNormSection F),
    hp.comp (canonicalIdeleNormSection_continuous F)⟩
  have hτ : Function.RightInverse τ (sIdeleNorm F S) := thetaSection_rightInverse F S
  let q : (SAdeleRing F S)ˣ →ₜ* Jₛ := ⟨QuotientGroup.mk' _, QuotientGroup.continuous_mk⟩
  obtain ⟨z₀, ⟨hz₀, hχτ⟩, -⟩ :=
    existsUnique_unitaryComplexPower
      (((⟨Circle.coeHom, continuous_subtype_val⟩ : Circle →ₜ* ℂ).comp χ).comp (q.comp τ))
      (fun t ↦ Circle.norm_coe (χ (q (τ t))))
  obtain ⟨φ, hφ⟩ := exists_schwartz_weighted_radialTheta τ hτ ω f ((1 / 2 : ℂ) + z₀)
    (by simp [hz₀])
  -- Identify `Z(f, χ, 1/2 + iy)` with the inverse Fourier transform `𝓕⁻ φ (y / (2π))`.
  have hFT (y : ℝ) :
      sLocalIdelicZFunction f (chart(χ) (line(1 / 2, y))) =
        (FourierTransform.fourierInv φ) (y / (2 * Real.pi)) := by
    have hs : line(1 / 2, y) ∈ (Complex.re ⁻¹' Ioi (0 : ℝ)) := by
      change (0 : ℝ) < (line(1 / 2, y)).re
      simp
    have hZ : sLocalIdelicZFunction f (chart(χ) (line(1 / 2, y))) =
        sLocalRadialMellinIntegral τ f χ (line(1 / 2, y)) := by
      have hc : ∃ (χ' : PontryaginDual Jₛ) (w : ℂ), w ∈ (Complex.re ⁻¹' Ioi (0 : ℝ)) ∧
          chart(χ) (line(1 / 2, y)) = chart(χ') w := ⟨χ, _, hs, rfl⟩
      rw [sLocalIdelicZFunction_eq_integral f hc, ← sLocalThetaMellinIntegral_eq_zeta f hc,
        ← sLocalRadialMellinIntegral_eq_theta τ hτ f χ _ hs]
    rw [hZ]
    let : BorelSpace ℝ≥0ˣ := borelSpace_units_of_continuousInv₀ ℝ≥0
    have hmeasure : positiveRealHaar = volume.map expUnit := by
      apply congrArg (fun h : ℝ → ℝ≥0ˣ ↦ volume.map h)
      funext x
      apply Units.ext
      apply NNReal.eq
      exact Real.coe_toNNReal _ (Real.exp_pos x).le
    change (∫ t : ℝ≥0ˣ, sLocalHomogeneousAdelicTheta F S ω f (q (τ t)) *
        chart(χ) (line(1 / 2, y)) (q (τ t)) ∂positiveRealHaar) = _
    rw [hmeasure, expUnit.measurableEmbedding.integral_map, SchwartzMap.fourierInv_coe,
      Real.fourierInv_eq']
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    have hpow (w : ℂ) : (Real.exp x : ℂ) ^ w = Complex.exp ((x : ℂ) * w) := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos x).ne'),
        ← Complex.ofReal_log (Real.exp_pos x).le, Real.log_exp]
    have hm : mₛ (q (τ (expUnit x))) = expUnit x := hτ (expUnit x)
    have hχx : (χ (q (τ (expUnit x))) : ℂ) = (((expUnit x : ℝ≥0) : ℝ) : ℂ) ^ z₀ :=
      hχτ (expUnit x)
    have hch : chart(χ) (line(1 / 2, y)) (q (τ (expUnit x))) =
        Complex.exp ((x : ℂ) * z₀ + (x : ℂ) * line(1 / 2, y)) := by
      change (χ (q (τ (expUnit x))) : ℂ) *
          ((((mₛ (q (τ (expUnit x))) : ℝ≥0) : ℝ) : ℂ) ^ (line(1 / 2, y))) = _
      rw [hm, hχx, expUnit_val, hpow, hpow, Complex.exp_add]
    dsimp only
    rw [hch, hφ x, Real.inner_apply, smul_eq_mul]
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have hphase : 2 * Real.pi * (x * (y / (2 * Real.pi))) = x * y := by
      field_simp [hpi]
    rw [hphase, ← mul_assoc, ← Complex.exp_add, mul_comm (sLocalHomogeneousAdelicTheta F S ω f _)]
    congr 2
    push_cast
    ring
  -- Invert the Fourier transform at `x = log (r g)`.
  have hrg_pos : 0 < r g := NNReal.coe_pos.mpr (Units.zero_lt (mₛ g))
  have hrg0 : (r g : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrg_pos.ne'
  set x : ℝ := Real.log (r g) with hx_def
  have hexp_eq : expUnit x = mₛ g := by
    apply Units.ext
    apply NNReal.eq
    rw [expUnit_val, hx_def, Real.exp_log hrg_pos]
  have hinv_x : φ x =
      ((2 * Real.pi)⁻¹ : ℂ) * ∫ y : ℝ, Complex.exp (-(x : ℂ) * ((y : ℂ) * Complex.I)) *
        sLocalIdelicZFunction f (chart(χ) (line(1 / 2, y))) := by
    have hff := congrArg (fun ψ : SchwartzMap ℝ ℂ ↦ ψ x)
      (FourierTransform.fourier_fourierInv_eq (E := SchwartzMap ℝ ℂ) (F := SchwartzMap ℝ ℂ) φ)
    rw [← hff, SchwartzMap.fourier_coe, Real.fourier_eq']
    have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
    let ψ (ξ : ℝ) : ℂ := Complex.exp (↑(-2 * Real.pi * inner ℝ ξ x) * Complex.I) •
      (FourierTransform.fourierInv φ) ξ
    have hchg := Measure.integral_comp_div ψ (2 * Real.pi)
    rw [abs_of_pos hpi, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_ofNat] at hchg
    have hpiC : (2 * (Real.pi : ℂ)) ≠ 0 := by simp [Real.pi_ne_zero]
    have heq : (∫ ξ : ℝ, ψ ξ) = ((2 * (Real.pi : ℂ))⁻¹) * ∫ y : ℝ, ψ (y / (2 * Real.pi)) := by
      rw [hchg, ← mul_assoc, inv_mul_cancel₀ hpiC, one_mul]
    change (∫ ξ : ℝ, ψ ξ) = _
    rw [heq]
    congr 1
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only [ψ]
    rw [hFT y, Real.inner_apply, smul_eq_mul]
    congr 2
    have hphase : -2 * Real.pi * (y / (2 * Real.pi) * x) = -(x * y) := by
      field_simp [hpi.ne']
    rw [hphase]
    push_cast
    ring
  -- Connect `φ x` to `θ f g` via `J₁`-equivariance.
  let u : Jₛ := q (τ (mₛ g))
  have hmu : mₛ u = mₛ g := hτ (mₛ g)
  have hker_mem : (g * u⁻¹)⁻¹ ∈ (mₛ).ker := by
    rw [MonoidHom.mem_ker, map_inv, map_mul, map_inv, hmu, mul_inv_cancel, inv_one]
  let h : (mₛ).ker := ⟨(g * u⁻¹)⁻¹, hker_mem⟩
  have hg_eq : g = h.val⁻¹ * u := by
    change g = ((g * u⁻¹)⁻¹)⁻¹ * u
    rw [inv_inv, inv_mul_cancel_right]
  have hθ_hom : sLocalHomogeneousAdelicTheta F S ω f g =
      star (χ g : ℂ) * ((χ u : ℂ) * sLocalHomogeneousAdelicTheta F S ω f u) := by
    conv_lhs => rw [hg_eq]
    rw [sLocalHomogeneousAdelicTheta_homogeneous F S ω f h u]
    have hωh : (ω h : ℂ) = star (χ g : ℂ) * (χ u : ℂ) := by
      change (χ (g * u⁻¹)⁻¹ : ℂ) = _
      rw [map_inv, map_mul, map_inv, mul_inv_rev, inv_inv, Circle.coe_mul, Circle.coe_inv_eq_conj,
        mul_comm]
      rfl
    exact (congrArg (· * _) hωh).trans (mul_assoc _ _ _)
  have hφ_eq : φ x = (r g : ℂ) ^ (1 / 2 : ℂ) * ((χ u : ℂ) * sLocalHomogeneousAdelicTheta F S ω f u) := by
    rw [hφ x]
    dsimp only
    rw [hexp_eq]
    have hpow (w : ℂ) : Complex.exp (w * (x : ℂ)) = (r g : ℂ) ^ w := by
      rw [Complex.cpow_def_of_ne_zero hrg0, ← Complex.ofReal_log hrg_pos.le, hx_def, mul_comm]
    have hχu : (χ u : ℂ) = (r g : ℂ) ^ z₀ := hχτ (mₛ g)
    rw [add_mul, Complex.exp_add, hpow (1 / 2 : ℂ), hpow z₀, ← hχu, mul_assoc]
    rfl
  have htheta_u : (χ u : ℂ) * sLocalHomogeneousAdelicTheta F S ω f u =
      ((2 * Real.pi)⁻¹ : ℂ) * ∫ y : ℝ, (r g : ℂ) ^ (-line(1 / 2, y)) *
        sLocalIdelicZFunction f (chart(χ) (line(1 / 2, y))) := by
    have hmul := congrArg ((r g : ℂ) ^ (-(1 / 2 : ℂ)) * ·) (hφ_eq.symm.trans hinv_x)
    rw [← mul_assoc, ← Complex.cpow_add _ _ hrg0, neg_add_cancel, Complex.cpow_zero, one_mul,
      mul_left_comm, ← integral_const_mul] at hmul
    refine hmul.trans (congrArg _ (integral_congr_ae (.of_forall fun y ↦ ?_)))
    dsimp only
    rw [← mul_assoc]
    congr 1
    rw [neg_add, Complex.cpow_add _ _ hrg0]
    congr 1
    rw [Complex.cpow_def_of_ne_zero hrg0, ← Complex.ofReal_log hrg_pos.le, hx_def]
    congr 1
    ring
  rw [hθ_hom, htheta_u, verticalLineIntegral]
  simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  have hpiC : (2 * (Real.pi : ℂ)) ≠ 0 := by simp [Real.pi_ne_zero]
  set I_int : ℂ := ∫ y : ℝ, (r g : ℂ) ^ (-line(1 / 2, y)) *
    sLocalIdelicZFunction f (chart(χ) (line(1 / 2, y)))
  have : star (χ g : ℂ) * ((2 * (Real.pi : ℂ))⁻¹ * I_int) =
      star (χ g : ℂ) / (2 * (Real.pi : ℂ) * Complex.I) * (Complex.I * I_int) := by
    field_simp [hpiC, Complex.I_ne_zero]
  exact this

/-- An `O(|y|⁻²)` continuous trace on `ℝ` is integrable. -/
private theorem integrable_of_continuous_inv_sq {h : ℝ → ℂ} (hc : Continuous h)
    {C T : ℝ} (hC : 0 ≤ C) (hT : 1 ≤ T) (hb : ∀ y : ℝ, T ≤ |y| → ‖h y‖ ≤ C / |y| ^ 2) :
    Integrable h := by
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := -T) (b := T)).exists_bound_of_continuousOn hc.continuousOn
  let M : ℝ := max (max K 0 * (1 + T) ^ 2) (4 * C)
  have hdom : Integrable (fun y : ℝ ↦ M * (1 + ‖y‖) ^ (-2 : ℝ)) :=
    (integrable_one_add_norm (E := ℝ) (r := 2) (by simp)).const_mul M
  refine hdom.mono' hc.aestronglyMeasurable (.of_forall fun y ↦ ?_)
  have hpos : 0 < 1 + |y| := by positivity
  rw [Real.norm_eq_abs, Real.rpow_neg hpos.le, Real.rpow_two, ← div_eq_mul_inv]
  by_cases hy : T ≤ |y|
  · have hypos : 0 < |y| := lt_of_lt_of_le zero_lt_one (hT.trans hy)
    have h2 : 1 + |y| ≤ 2 * |y| := by linarith
    have hsq : (1 + |y|) ^ 2 ≤ 4 * |y| ^ 2 := by nlinarith
    calc ‖h y‖ ≤ C / |y| ^ 2 := hb y hy
      _ = 4 * C / (4 * |y| ^ 2) := by field_simp [hypos.ne']
      _ ≤ 4 * C / (1 + |y|) ^ 2 :=
        div_le_div_of_nonneg_left (by linarith) (pow_pos hpos 2) hsq
      _ ≤ M / (1 + |y|) ^ 2 := div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)
  · push Not at hy
    have hmem : y ∈ Icc (-T) T := abs_le.mp hy.le
    have hsq : (1 + |y|) ^ 2 ≤ (1 + T) ^ 2 :=
      pow_le_pow_left₀ hpos.le (by linarith) 2
    calc ‖h y‖ ≤ max K 0 := (hK y hmem).trans (le_max_left _ _)
      _ = (max K 0 * (1 + T) ^ 2) / (1 + T) ^ 2 := by
        field_simp [(by positivity : (1 + T) ^ 2 ≠ 0)]
      _ ≤ (max K 0 * (1 + T) ^ 2) / (1 + |y|) ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) (pow_pos hpos 2) hsq
      _ ≤ M / (1 + |y|) ^ 2 := div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)

/-- The finite Euler polynomial clears the inverse-square height bound at every regular value. -/
private theorem sLocalIdelicZFunction_cleared_decay
    (χ : PontryaginDual Jₛ) (η : PontryaginDual C𝔽)
    (hη : ideleClassNormTwist η 0 ∈ unramifiedOutside F S)
    (hχ : sIdeleRestriction F S ⟨ideleClassNormTwist η 0, hη⟩ = chart(χ) 0)
    {B : ℝ} (hB : 0 < B) (f : ℬₛ) :
    let Z := fun z ↦ sLocalIdelicZFunction f (chart(χ) z)
    ∃ M T₀ : ℝ, 0 ≤ M ∧ 1 ≤ T₀ ∧ ∀ z : ℂ, z.re ∈ Icc (-B) (1 / 2) → T₀ ≤ |z.im| →
      0 ≤ meromorphicOrderAt Z z →
      |z.im| ^ 2 * ‖reciprocalPartialHeckeEulerProduct η S z * Z z‖ ≤ M := by
  intro Z
  have hPoly_eq (z : ℂ) :
      reciprocalPartialHeckeEulerProduct η S z = ∏ v : S, (finiteHeckeEulerFactor η v.val z)⁻¹ := by
    rw [reciprocalPartialHeckeEulerProduct, ← Finset.prod_coe_sort]
  obtain ⟨Cpos, Tpos, hCpos, hpos⟩ := cleared_positive_height χ η f 1 (by norm_num) 2
  obtain ⟨D, T₁, hD, hdual⟩ :=
    cleared_positive_height χ⁻¹ η⁻¹ (sAdeleSchwartzFourier f) (B + 2) (by linarith) 2
  obtain ⟨A', T₂, hA', hgam⟩ := cleared_gamma_bound η (-B - 1)
  obtain ⟨E, hE, heps⟩ := sLocalEpsilonFactor_bounded_on_strip χ (-B - 1) 1
  let M : ℝ := max (E * A' * D) Cpos
  have hM : 0 ≤ M := le_trans hCpos (le_max_right _ _)
  let T₀ : ℝ := max (max T₁ T₂) (max Tpos 1) + 1
  have hT₀ : 1 ≤ T₀ := by
    have : 1 ≤ max (max T₁ T₂) (max Tpos 1) := (le_max_right Tpos 1).trans (le_max_right _ _)
    linarith
  have hbound : ∀ z : ℂ, z.re ∈ Icc (-B) (1 / 2) → T₀ ≤ |z.im| → 0 ≤ meromorphicOrderAt Z z →
      |z.im| ^ 2 * ‖reciprocalPartialHeckeEulerProduct η S z * Z z‖ ≤ M := by
    intro z hz hzim hord
    have hZan : AnalyticAt ℂ Z z :=
      ((sLocalIdelicZFunction_meromorphic f χ) (mem_univ z)).meromorphicOrderAt_nonneg_iff_analyticAt.mp
        hord
    have hcont : ContinuousAt
        (fun w : ℂ ↦ |w.im| ^ 2 * ‖reciprocalPartialHeckeEulerProduct η S w * Z w‖) z := by
      have hP : Continuous (fun w : ℂ ↦ reciprocalPartialHeckeEulerProduct η S w) := by
        simpa only [hPoly_eq] using cleared_finite_continuous (S := S) η
      exact ((Complex.continuous_im.abs.pow 2).continuousAt).mul
        ((hP.continuousAt.mul hZan.continuousAt).norm)
    have hnear : ∀ᶠ w in 𝓝 z,
        w.re ∈ Icc (-B - 1) 1 ∧ max (max T₁ T₂) (max Tpos 1) ≤ |w.im| := by
      have h1 := (isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (show -B - 1 < z.re by linarith [hz.1])
      have h2 := (isOpen_lt Complex.continuous_re continuous_const).mem_nhds
        (show z.re < 1 by linarith [hz.2])
      have h3 := (isOpen_lt continuous_const Complex.continuous_im.abs).mem_nhds
        (show max (max T₁ T₂) (max Tpos 1) < |z.im| by linarith)
      filter_upwards [h1, h2, h3] with w hw1 hw2 hw3
      exact ⟨⟨hw1.le, hw2.le⟩, hw3.le⟩
    refine le_of_tendsto (hcont.continuousWithinAt (s := {z}ᶜ)) ?_
    filter_upwards [(cleared_reflection χ η f hη hχ).filter_mono (nhdsNE_le_codiscrete z),
      hnear.filter_mono nhdsWithin_le_nhds] with w href hwn
    rw [hPoly_eq w]
    by_cases hw : 1 / 2 ≤ w.re
    · have hTp : Tpos ≤ |w.im| := (le_max_left Tpos 1).trans ((le_max_right _ _).trans hwn.2)
      exact (hpos w ⟨hw, hwn.1.2⟩ hTp).trans (le_max_right _ _)
    · have h1w : (1 - w).re ∈ Icc (1 / 2) (B + 2) := by
        simp only [Complex.sub_re, Complex.one_re, mem_Icc]
        constructor <;> linarith [hwn.1.1]
      have him : |(1 - w).im| = |w.im| := by simp
      have hT1 : T₁ ≤ |w.im| := (le_max_left T₁ T₂).trans ((le_max_left _ _).trans hwn.2)
      have hT2 : T₂ ≤ |w.im| := (le_max_right T₁ T₂).trans ((le_max_left _ _).trans hwn.2)
      have hD' := hdual (1 - w) h1w (him ▸ hT1)
      rw [him] at hD'
      rw [href, norm_mul, norm_mul, mul_left_comm]
      exact (mul_le_mul (mul_le_mul (heps w hwn.1) (hgam w hwn.1.1 (le_of_not_ge hw) hT2)
        (norm_nonneg _) hE) hD' (by positivity) (mul_nonneg hE hA')).trans (le_max_left _ _)
  exact ⟨M, T₀, hM, hT₀, hbound⟩

/-- On the left of a strictly negative cutoff, the reciprocal finite Euler product
has a positive uniform lower bound. -/
private theorem reciprocalPartialHeckeEulerProduct_lowerBound_neg (η : PontryaginDual C𝔽)
    {B : ℝ} (hB : 0 < B) :
    ∃ c > (0 : ℝ), ∀ z : ℂ, z.re ≤ -B → c ≤ ‖reciprocalPartialHeckeEulerProduct η S z‖ := by
  classical
  let cFac (v : Primes) : ℝ :=
    if (ideleClassNormTwist η 0).IsUnramifiedAt v then
      (v.asIdeal.absNorm : ℝ) ^ B - 1
    else 1
  have hcFac_pos (v : Primes) : 0 < cFac v := by
    dsimp only [cFac]
    split_ifs
    · have hq : 1 < (v.asIdeal.absNorm : ℝ) := by exact_mod_cast HeightOneSpectrum.one_lt_absNorm v
      linarith [Real.one_lt_rpow hq hB]
    · exact zero_lt_one
  let cB : ℝ := ∏ v ∈ S, cFac v
  have hcB_pos : 0 < cB := Finset.prod_pos fun v _ ↦ hcFac_pos v
  refine ⟨cB, hcB_pos, fun z hz ↦ ?_⟩
  rw [reciprocalPartialHeckeEulerProduct, norm_prod]
  refine Finset.prod_le_prod₀ (fun v _ ↦ (hcFac_pos v).le) fun v _ ↦ ?_
  dsimp only [cFac]
  by_cases hv : (ideleClassNormTwist η 0).IsUnramifiedAt v
  · rw [ite_eq_left hv, finiteHeckeEulerFactor, ite_eq_left hv, inv_inv]
    have hq : 1 < (v.asIdeal.absNorm : ℝ) := by exact_mod_cast HeightOneSpectrum.one_lt_absNorm v
    have hlv : ‖(ideleClassNormTwist η 0).localValue v‖ = 1 := by
      let hπ := (Valued.v : Valuation (v.adicCompletion F)
        (WithZero (Multiplicative ℤ))).exists_isUniformizer_of_isCyclic_of_nontrivial
      let π : (v.adicCompletion F)ˣ := Units.mk0 hπ.choose hπ.choose_spec.ne_zero
      rw [hv.localValue_eq π.val hπ.choose_spec, HeckeCharacter.restrict, MulChar.ofUnitHom_coe]
      change ‖(η _ : ℂ) * (_ : ℂ) ^ (0 : ℂ)‖ = 1
      rw [Complex.cpow_zero, mul_one, Circle.norm_coe]
    have hnp : ‖(ideleClassNormTwist η 0).localValue v *
        (v.asIdeal.absNorm : ℂ) ^ (-z)‖ =
        (v.asIdeal.absNorm : ℝ) ^ (-z.re) := by
      rw [norm_mul, hlv, one_mul, ← Complex.ofReal_natCast,
        Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans hq)]
      rw [Complex.neg_re]
    calc (v.asIdeal.absNorm : ℝ) ^ B - 1
        ≤ (v.asIdeal.absNorm : ℝ) ^ (-z.re) - 1 :=
          sub_le_sub_right (Real.rpow_le_rpow_of_exponent_le hq.le (by linarith)) _
      _ = ‖(ideleClassNormTwist η 0).localValue v *
            (v.asIdeal.absNorm : ℂ) ^ (-z)‖ -
            ‖(1 : ℂ)‖ := by rw [hnp, norm_one]
      _ ≤ ‖(ideleClassNormTwist η 0).localValue v *
            (v.asIdeal.absNorm : ℂ) ^ (-z) - 1‖ :=
        norm_sub_norm_le _ _
      _ = ‖1 - (ideleClassNormTwist η 0).localValue v *
            (v.asIdeal.absNorm : ℂ) ^ (-z)‖ :=
        norm_sub_rev _ _
  · rw [ite_eq_right hv, finiteHeckeEulerFactor, ite_eq_right hv, inv_one, norm_one]

/-- Rapid inverse-square decay of the cleared S-local zeta function across `[-B, 1/2]`, and
vertical integrability on both `Re z = -B` (when regular) and `Re z = 1/2`. -/
private theorem sLocalIdelicZFunction_strip_decay_and_integrable
    (χ : PontryaginDual Jₛ) (η : PontryaginDual C𝔽)
    (hη : ideleClassNormTwist η 0 ∈ unramifiedOutside F S)
    (hχ : sIdeleRestriction F S ⟨ideleClassNormTwist η 0, hη⟩ = chart(χ) 0)
    {B : ℝ} (hB : 0 < B) (hreg : ∀ y : ℝ, 0 ≤ orderₛ(χ, line(-B, y))) (f : ℬₛ) :
    let Z := fun z ↦ sLocalIdelicZFunction f (chart(χ) z)
    (∃ M T₀ : ℝ, 0 ≤ M ∧ 1 ≤ T₀ ∧ ∀ z : ℂ, z.re ∈ Icc (-B) (1 / 2) → T₀ ≤ |z.im| →
      0 ≤ orderₛ(χ, z) →
      |z.im| ^ 2 * ‖reciprocalPartialHeckeEulerProduct η S z * Z z‖ ≤ M) ∧
    Complex.VerticalIntegrable Z (-B) ∧
    Complex.VerticalIntegrable Z (1 / 2) := by
  intro Z
  obtain ⟨M, T₀, hM, hT₀, hdecay⟩ := sLocalIdelicZFunction_cleared_decay χ η hη hχ hB f
  have hbound (z : ℂ) (hz : z.re ∈ Icc (-B) (1 / 2)) (ht : T₀ ≤ |z.im|)
      (hr : 0 ≤ orderₛ(χ, z)) :
      |z.im| ^ 2 * ‖reciprocalPartialHeckeEulerProduct η S z * Z z‖ ≤ M :=
    hdecay z hz ht ((le_min le_rfl hr).trans (sLocalIdelicZFunction_poles f χ z))
  -- Left vertical integrability on `Re z = -B`.
  have hVI_left : Complex.VerticalIntegrable Z (-B) := by
    have hcont : Continuous (fun y : ℝ ↦ Z (((-B : ℝ) : ℂ) + (y : ℂ) * Complex.I)) := by
      refine continuous_iff_continuousAt.mpr fun y ↦ ?_
      have hreg' : 0 ≤ orderₛ(χ, ((-B : ℝ) : ℂ) + (y : ℂ) * Complex.I) := by
        simpa [Complex.ofReal_neg] using hreg y
      have hZord : 0 ≤ meromorphicOrderAt Z (((-B : ℝ) : ℂ) + (y : ℂ) * Complex.I) := by
        have h1 := sLocalIdelicZFunction_poles f χ (((-B : ℝ) : ℂ) + (y : ℂ) * Complex.I)
        rwa [min_eq_left hreg'] at h1
      have hZan : AnalyticAt ℂ Z (((-B : ℝ) : ℂ) + (y : ℂ) * Complex.I) :=
        ((sLocalIdelicZFunction_meromorphic f χ) (mem_univ _)).meromorphicOrderAt_nonneg_iff_analyticAt.mp
          hZord
      exact hZan.continuousAt.comp (f := fun u : ℝ ↦ ((-B : ℝ) : ℂ) + (u : ℂ) * Complex.I)
        (by fun_prop)
    -- On `Re z = -B < 0`, every unramified Euler factor has `‖q_v ^ (-z)‖ = q_v ^ B > 1`.
    obtain ⟨cB, hcB_pos, hPoly_lb⟩ :=
      reciprocalPartialHeckeEulerProduct_lowerBound_neg (S := S) η hB
    refine integrable_of_continuous_inv_sq hcont (div_nonneg hM hcB_pos.le) hT₀ fun y hy ↦ ?_
    have hreg' : 0 ≤ orderₛ(χ, ((-B : ℝ) : ℂ) + (y : ℂ) * Complex.I) := by
      simpa [Complex.ofReal_neg] using hreg y
    have h1 := hbound (((-B : ℝ) : ℂ) + (y : ℂ) * Complex.I) (by simp; linarith) (by simpa using hy)
      hreg'
    have him1 : (((-B : ℝ) : ℂ) + (y : ℂ) * Complex.I).im = y := by simp
    rw [him1, norm_mul] at h1
    have hypos : 0 < |y| := lt_of_lt_of_le zero_lt_one (hT₀.trans hy)
    rw [le_div_iff₀ (pow_pos hypos 2), le_div_iff₀ hcB_pos]
    calc ‖Z (((-B : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ * |y| ^ 2 * cB
        = |y| ^ 2 * (cB * ‖Z (((-B : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖) := by ring
      _ ≤ |y| ^ 2 * (‖reciprocalPartialHeckeEulerProduct η S (((-B : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ *
          ‖Z (((-B : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hPoly_lb _ (by simp)) (norm_nonneg _))
          (by positivity)
      _ ≤ M := h1
  -- Right vertical integrability on `Re z = 1/2`.
  have hVI_right : Complex.VerticalIntegrable Z (1 / 2) := by
    have hcont : Continuous (fun y : ℝ ↦ Z ((((1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I))) := by
      refine continuous_iff_continuousAt.mpr fun y ↦ ?_
      have hpos_pt : ((((1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)) ∈ (Complex.re ⁻¹' Ioi (0 : ℝ)) := by
        change (0 : ℝ) < ((((1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)).re; simp
      have hZa : AnalyticOnNhd ℂ Z (Complex.re ⁻¹' Ioi (0 : ℝ)) :=
        (sLocalIdelicZetaIntegral_analyticOn f χ).congr
          (isOpen_Ioi.preimage Complex.continuous_re)
          (fun w hw ↦ (sLocalIdelicZFunction_eq_integral f ⟨χ, w, hw, rfl⟩).symm)
      exact (hZa _ hpos_pt).continuousAt.comp
        (f := fun u : ℝ ↦ (((1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I)) (by fun_prop)
    obtain ⟨C, hC, hdec⟩ :=
      sLocalIdelicZFunction_heightBound f χ (1 / 4) 1 (by norm_num) (by norm_num) 2 (by omega)
    obtain ⟨T', hT'⟩ := eventually_atTop.mp (eventually_comap.mp hdec)
    refine integrable_of_continuous_inv_sq hcont hC.le (le_max_right T' 1) fun y hy ↦ ?_
    exact hT' |y| ((le_max_left T' 1).trans hy) y rfl (1 / 2) (by norm_num)
  exact ⟨⟨M, T₀, hM, hT₀, hbound⟩, hVI_left, hVI_right⟩

/-- Tail integrals of an integrable nonnegative function outside expanding intervals tend to zero. -/
private theorem tendsto_setIntegral_compl_Ioc_zero {φ : ℝ → ℝ} (hφ : Integrable φ)
    (hφ0 : ∀ y, 0 ≤ φ y) {lo hi : ℕ → ℝ} (hlo : Tendsto lo atTop atBot)
    (hhi : Tendsto hi atTop atTop) :
    Tendsto (fun n ↦ ∫ y in (Ioc (lo n) (hi n))ᶜ, φ y) atTop (𝓝 0) := by
  have heq (n : ℕ) : (∫ y in (Ioc (lo n) (hi n))ᶜ, φ y) =
      ∫ y : ℝ, ((Ioc (lo n) (hi n))ᶜ).indicator φ y :=
    (integral_indicator measurableSet_Ioc.compl).symm
  simp_rw [heq]
  have hzero : (0 : ℝ) = ∫ _ : ℝ, (0 : ℝ) := by simp
  rw [hzero]
  refine tendsto_integral_filter_of_dominated_convergence φ
    (.of_forall fun n ↦ hφ.aestronglyMeasurable.indicator measurableSet_Ioc.compl)
    (.of_forall fun n ↦ .of_forall fun y ↦ ?_) hφ (.of_forall fun y ↦ ?_)
  · by_cases hy : y ∈ (Ioc (lo n) (hi n))ᶜ
    · rw [indicator_of_mem hy, Real.norm_of_nonneg (hφ0 y)]
    · rw [indicator_of_notMem hy, norm_zero]; exact hφ0 y
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hlo.eventually (eventually_lt_atBot y),
      hhi.eventually (eventually_ge_atTop y)] with n h1 h2
    exact (indicator_of_notMem (not_not.mpr ⟨h1, h2⟩) φ).symm

/-- Choose a regular vertical cutoff `-B < -A`, a global lift `η` of `χ`, and strictly increasing
heights `T` escaping at both ends on which the reciprocal Euler product is uniformly bounded below
and `sLocalRhoFactor (chart(χ) ·)` has no poles. -/
private theorem exists_heights_sLocal_asymptotic_with_growth (χ : PontryaginDual Jₛ) (A : ℝ) (hA : 0 < A) :
    ∃ (B : ℝ) (η : PontryaginDual C𝔽) (hη : ideleClassNormTwist η 0 ∈ unramifiedOutside F S)
      (c : ℝ) (T : ℤ → ℝ),
      A < B ∧ 0 < c ∧
      sIdeleRestriction F S ⟨ideleClassNormTwist η 0, hη⟩ = chart(χ) 0 ∧
      (∀ a : ℂ, a.re ∈ Ico (-B) (-A) → 0 ≤ orderₛ(χ, a)) ∧
      StrictMono T ∧ Tendsto T atBot atBot ∧ Tendsto T atTop atTop ∧
      (∀ k, 0 ≤ k → 0 < T k) ∧ (∀ k, k < 0 → T k < 0) ∧
      Asymptotics.IsBigO (comap (abs : ℤ → ℤ) atTop) T (fun k : ℤ ↦ 1 + |(k : ℝ)|) ∧
      (∀ k : ℤ, ∀ σ ∈ Icc (-B) 1,
        c ≤ ‖reciprocalPartialHeckeEulerProduct η S (line(σ, T k))‖) ∧
      (∀ k : ℤ, ∀ σ ∈ Icc (-B) 1, 0 ≤ orderₛ(χ, line(σ, T k))) := by
  let B : ℝ := (A + ((⌊2 * A⌋ : ℤ) + 1 : ℝ) / 2) / 2
  have hAB : A < B := by
    have hfl : 2 * A < (⌊2 * A⌋ : ℝ) + 1 := Int.lt_floor_add_one (2 * A)
    dsimp only [B]
    linarith
  have hB_pos : 0 < B := hA.trans hAB
  obtain ⟨hhalf, R, hR1, hR_fin⟩ := sLocalRhoFactor_pole_halfInt_and_height (F := F) (S := S) χ
  have hno_pole_gap (a : ℂ) (ha : a.re ∈ Ico (-B) (-A)) : 0 ≤ orderₛ(χ, a) := by
    by_contra hlt
    push Not at hlt
    obtain ⟨-, k, hk⟩ := hhalf a hlt
    have hfl1 : (⌊2 * A⌋ : ℝ) ≤ 2 * A := Int.floor_le (2 * A)
    have hlt1 : (⌊2 * A⌋ : ℝ) < (-k : ℝ) := by linarith [ha.2]
    have hlt2 : (-k : ℝ) < (⌊2 * A⌋ : ℝ) + 1 := by
      have : 2 * B < (⌊2 * A⌋ : ℝ) + 1 := by
        dsimp only [B]
        linarith [Int.lt_floor_add_one (2 * A)]
      linarith [ha.1]
    have hi1 : ⌊2 * A⌋ < -k := by exact_mod_cast hlt1
    have hi2 : -k < ⌊2 * A⌋ + 1 := by exact_mod_cast hlt2
    omega
  obtain ⟨η, hη, hχ, -⟩ := sLocal_character_extension χ
  obtain ⟨c, T₀, hc, hT₀_mono, hT₀_pos, hT₀_neg, hT₀_lim, hT₀_growth, hT₀_bound⟩ :=
    exists_heights_reciprocalPartialHeckeEulerProduct_strip_boundedBelow S η hη (δ := B + 1)
      (by linarith)
  have hT₀_top : Tendsto T₀ atTop atTop := by
    refine tendsto_atTop.mpr fun b ↦ ?_
    have h1 : ∀ᶠ k : ℤ in comap abs atTop, b ≤ |T₀ k| := hT₀_lim.eventually (eventually_ge_atTop b)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_comap.mp h1)
    refine eventually_atTop.mpr ⟨max N 0, fun k hk ↦ ?_⟩
    have hk0 : 0 ≤ k := (le_max_right N 0).trans hk
    have habs : N ≤ |k| := by rw [abs_of_nonneg hk0]; exact (le_max_left N 0).trans hk
    have hle := hN |k| habs k rfl
    rwa [abs_of_pos (hT₀_pos k hk0)] at hle
  have hT₀_bot : Tendsto T₀ atBot atBot := by
    refine tendsto_atBot.mpr fun b ↦ ?_
    have h1 : ∀ᶠ k : ℤ in comap abs atTop, -b ≤ |T₀ k| := hT₀_lim.eventually (eventually_ge_atTop (-b))
    obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_comap.mp h1)
    refine eventually_atBot.mpr ⟨min (-N) (-1), fun k hk ↦ ?_⟩
    have hkneg : k < 0 := lt_of_le_of_lt (hk.trans (min_le_right _ _)) (by omega)
    have habs : N ≤ |k| := by
      have : k ≤ -N := hk.trans (min_le_left _ _)
      rw [abs_of_neg hkneg]; omega
    have hle := hN |k| habs k rfl
    rw [abs_of_neg (hT₀_neg k hkneg)] at hle
    linarith
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp (hT₀_top.eventually (eventually_ge_atTop R))
  obtain ⟨K₂, hK₂⟩ := eventually_atBot.mp (hT₀_bot.eventually (eventually_le_atBot (-R)))
  let K₀ : ℤ := max (max K₁ (-K₂)) 1
  let T : ℤ → ℝ := fun k ↦ if 0 ≤ k then T₀ (k + K₀) else T₀ (k - K₀)
  have hT_mono : StrictMono T := by
    apply strictMono_int_of_lt_succ
    intro k
    dsimp only [T]
    by_cases hk : 0 ≤ k
    · rw [ite_eq_left hk, ite_eq_left (by omega : 0 ≤ k + 1)]
      exact hT₀_mono (by omega)
    · by_cases hk1 : 0 ≤ k + 1
      · rw [ite_eq_right hk, ite_eq_left hk1]
        exact hT₀_mono (by omega)
      · rw [ite_eq_right hk, ite_eq_right hk1]
        exact hT₀_mono (by omega)
  have hT_top : Tendsto T atTop atTop := by
    refine (hT₀_top.comp (tendsto_atTop_add_const_right _ K₀ tendsto_id)).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℤ)] with k hk
    simp [T, hk]
  have hT_bot : Tendsto T atBot atBot := by
    refine (hT₀_bot.comp (tendsto_atBot_add_const_right _ (-K₀) tendsto_id)).congr' ?_
    filter_upwards [eventually_lt_atBot (0 : ℤ)] with k hk
    have hnk : ¬ (0 ≤ k) := not_le.mpr hk
    simp [T, hnk, sub_eq_add_neg]
  have hT_ge_R (k : ℤ) : R ≤ |T k| := by
    dsimp only [T]
    by_cases hk : 0 ≤ k
    · rw [ite_eq_left hk]
      have h1 : R ≤ T₀ (k + K₀) := hK₁ (k + K₀) (by omega)
      rwa [abs_of_pos (lt_of_lt_of_le (by linarith) h1)]
    · rw [ite_eq_right hk]
      have h1 : T₀ (k - K₀) ≤ -R := hK₂ (k - K₀) (by omega)
      rw [abs_of_neg (by linarith)]
      linarith
  have hT_bound (k : ℤ) (σ : ℝ) (hσ : σ ∈ Icc (-B) 1) :
      c ≤ ‖reciprocalPartialHeckeEulerProduct η S (line(σ, T k))‖ := by
    have hσ' : σ ∈ Icc (-(B + 1)) (1 + (B + 1)) := ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
    dsimp only [T]
    split_ifs <;> exact hT₀_bound _ σ hσ'
  have hT_reg (k : ℤ) (σ : ℝ) (hσ : σ ∈ Icc (-B) 1) :
      0 ≤ orderₛ(χ, line(σ, T k)) := by
    refine sLocalRhoFactor_nonneg_of_reciprocalEuler_ne_zero χ η hη hχ hR_fin ?_ ?_
    · simpa using hT_ge_R k
    · exact norm_pos_iff.mp (hc.trans_le (hT_bound k σ hσ))
  have hT_pos (k : ℤ) (hk : 0 ≤ k) : 0 < T k := by
    rw [show T k = T₀ (k + K₀) from ite_eq_left hk]
    exact hT₀_pos _ (by omega)
  have hT_neg (k : ℤ) (hk : k < 0) : T k < 0 := by
    rw [show T k = T₀ (k - K₀) from ite_eq_right (not_le.mpr hk)]
    exact hT₀_neg _ (by omega)
  have hshift : Tendsto (fun k : ℤ ↦ if 0 ≤ k then k + K₀ else k - K₀)
      (comap abs atTop) (comap abs atTop) := by
    apply tendsto_comap_iff.mpr
    apply tendsto_atTop_mono (f := abs) _ tendsto_comap
    intro k
    change |k| ≤ |if 0 ≤ k then k + K₀ else k - K₀|
    split_ifs with hk
    · rw [abs_of_nonneg hk, abs_of_nonneg (by omega : 0 ≤ k + K₀)]
      omega
    · rw [abs_of_neg (by omega : k < 0), abs_of_neg (by omega : k - K₀ < 0)]
      omega
  have hT_growth : Asymptotics.IsBigO (comap (abs : ℤ → ℤ) atTop) T
      (fun k : ℤ ↦ 1 + |(k : ℝ)|) := by
    obtain ⟨M, hM0, hM⟩ := hT₀_growth.exists_nonneg
    refine Asymptotics.isBigO_iff.mpr ⟨M * (1 + |(K₀ : ℝ)|), ?_⟩
    filter_upwards [hshift.eventually hM.bound] with k hk
    let j : ℤ := if 0 ≤ k then k + K₀ else k - K₀
    change ‖T₀ j‖ ≤ M * ‖1 + |(j : ℝ)|‖ at hk
    have hj : |(j : ℝ)| ≤ |(k : ℝ)| + |(K₀ : ℝ)| := by
      dsimp only [j]
      split_ifs
      · rw [Int.cast_add]; exact abs_add_le _ _
      · rw [Int.cast_sub]; exact abs_sub _ _
    rw [show T k = T₀ j by dsimp only [T, j]; split_ifs <;> rfl]
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ 1 + |(j : ℝ)|)] at hk
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ 1 + |(k : ℝ)|)]
    rw [mul_assoc]
    refine hk.trans (mul_le_mul_of_nonneg_left ?_ hM0)
    nlinarith [mul_nonneg (abs_nonneg (k : ℝ)) (abs_nonneg (K₀ : ℝ))]
  exact ⟨B, η, hη, c, T, hAB, hc, hχ, hno_pole_gap, hT_mono, hT_bot, hT_top,
    hT_pos, hT_neg, hT_growth, hT_bound, hT_reg⟩

private theorem exists_heights_sLocal_asymptotic (χ : PontryaginDual Jₛ) (A : ℝ) (hA : 0 < A) :
    ∃ (B : ℝ) (η : PontryaginDual C𝔽) (hη : ideleClassNormTwist η 0 ∈ unramifiedOutside F S)
      (c : ℝ) (T : ℤ → ℝ),
      A < B ∧ 0 < c ∧
      sIdeleRestriction F S ⟨ideleClassNormTwist η 0, hη⟩ = chart(χ) 0 ∧
      (∀ a : ℂ, a.re ∈ Ico (-B) (-A) → 0 ≤ orderₛ(χ, a)) ∧
      StrictMono T ∧ Tendsto T atBot atBot ∧ Tendsto T atTop atTop ∧
      (∀ k : ℤ, ∀ σ ∈ Icc (-B) (1 / 2),
        c ≤ ‖reciprocalPartialHeckeEulerProduct η S (line(σ, T k))‖) ∧
      (∀ k : ℤ, ∀ σ ∈ Icc (-B) (1 / 2), 0 ≤ orderₛ(χ, line(σ, T k))) := by
  obtain ⟨B, η, hη, c, T, hAB, hc, hχ, hgap, hmono, hbot, htop, -, -, -, hbound, hreg⟩ :=
    exists_heights_sLocal_asymptotic_with_growth χ A hA
  exact ⟨B, η, hη, c, T, hAB, hc, hχ, hgap, hmono, hbot, htop,
    fun k σ hσ ↦ hbound k σ ⟨hσ.1, hσ.2.trans (by norm_num)⟩,
    fun k σ hσ ↦ hreg k σ ⟨hσ.1, hσ.2.trans (by norm_num)⟩⟩

/-- Rectangle residue identity relating the truncated pole sum at height `n ≥ 1` to the limit
`L g` and the horizontal and vertical tail integrals. -/
private theorem sLocalHomogeneousAdelicTheta_asymptotic_rect (χ : PontryaginDual Jₛ)
    {A B : ℝ} (hA : 0 < A) (hAB : A < B) {T : ℤ → ℝ} (hT_mono : StrictMono T)
    (hno_pole_gap : ∀ a : ℂ, a.re ∈ Ico (-B) (-A) → 0 ≤ orderₛ(χ, a))
    (hT_reg : ∀ k : ℤ, ∀ σ ∈ Icc (-B) (1 / 2), 0 ≤ orderₛ(χ, line(σ, T k)))
    (f : ℬₛ) (g : Jₛ) (n : ℕ) (hn : 1 ≤ n) :
    let r (x : Jₛ) : ℝ := (mₛ x).val
    let ω := χ.comp (⟨(mₛ).ker.subtype, continuous_subtype_val⟩ : (mₛ).ker →ₜ* Jₛ)
    let Z (z : ℂ) : ℂ := sLocalIdelicZFunction f (chart(χ) z)
    let H (z : ℂ) : ℂ := (r g : ℂ) ^ (-z) * Z z
    let twoPiI : ℂ := 2 * (Real.pi : ℂ) * Complex.I
    let L : ℂ := sLocalHomogeneousAdelicTheta F S ω f g -
      star (χ g : ℂ) / twoPiI * verticalLineIntegral H (-B)
    star (χ g : ℂ) *
      ∑ a ∈ (finite_sLocalThetaExpansionPoles χ A (T (-(n : ℤ))) (T n)).toFinset,
        (r g : ℂ) ^ (-a) * ∑ j ∈ Finset.range (sLocalPolarMultiplicity f (chart(χ) a)),
          sLocalZLaurentCoeff f (chart(χ) a) (-(j : ℤ) - 1) *
            ((-Real.log (r g) : ℝ) : ℂ) ^ j / j.factorial - L =
    star (χ g : ℂ) / twoPiI * (
      (∫ σ in (-B)..(1 / 2 : ℝ), H (line(σ, T (-(n : ℤ))))) -
      (∫ σ in (-B)..(1 / 2 : ℝ), H (line(σ, T n))) +
      Complex.I * ((∫ y in T (-(n : ℤ))..T n, H (((1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)) -
        ∫ y : ℝ, H (((1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)) -
      Complex.I * ((∫ y in T (-(n : ℤ))..T n, H (((-B : ℝ) : ℂ) + (y : ℂ) * Complex.I)) -
        ∫ y : ℝ, H (((-B : ℝ) : ℂ) + (y : ℂ) * Complex.I))) := by
  intro r ω Z H twoPiI L
  have htwoPiI : twoPiI ≠ 0 := by simp [twoPiI, Real.pi_ne_zero, Complex.I_ne_zero]
  have hrg_pos : 0 < r g := NNReal.coe_pos.mpr (Units.zero_lt (mₛ g))
  have hrg0 : (r g : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrg_pos.ne'
  have hlt_t : T (-(n : ℤ)) < T (n : ℤ) := hT_mono (by omega)
  let Sn := (finite_sLocalThetaExpansionPoles χ A (T (-(n : ℤ))) (T n)).toFinset
  have hH_mero : MeromorphicOn H (Icc (-B) (1 / 2) ×ℂ Icc (T (-(n : ℤ))) (T n)) := by
    intro z _
    have han : AnalyticAt ℂ (fun w : ℂ ↦ (r g : ℂ) ^ (-w)) z :=
      (show Differentiable ℂ (fun w : ℂ ↦ (r g : ℂ) ^ (-w)) by
        fun_prop (disch := exact Or.inl hrg0)).analyticAt z
    exact han.meromorphicAt.mul ((sLocalIdelicZFunction_meromorphic f χ (mem_univ z)).meromorphicAt)
  have hInside : ∀ ρ ∈ Sn, ρ ∈ Ioo (-B) (1 / 2) ×ℂ Ioo (T (-(n : ℤ))) (T n) := by
    intro ρ hρ
    have hmem := (finite_sLocalThetaExpansionPoles χ A (T (-(n : ℤ))) (T n)).mem_toFinset.mp hρ
    exact ⟨⟨lt_of_lt_of_le (by linarith) hmem.1.1, lt_of_le_of_lt hmem.1.2 (by norm_num)⟩, hmem.2.1⟩
  have hOutside : ∀ ρ ∈ Icc (-B) (1 / 2) ×ℂ Icc (T (-(n : ℤ))) (T n), ρ ∉ Sn →
      0 ≤ meromorphicOrderAt H ρ := by
    intro ρ hρ hnot
    have han : AnalyticAt ℂ (fun w : ℂ ↦ (r g : ℂ) ^ (-w)) ρ :=
      (show Differentiable ℂ (fun w : ℂ ↦ (r g : ℂ) ^ (-w)) by
        fun_prop (disch := exact Or.inl hrg0)).analyticAt ρ
    have hne0 : (r g : ℂ) ^ (-ρ) ≠ 0 := by
      rw [Complex.cpow_def_of_ne_zero hrg0]; exact Complex.exp_ne_zero _
    have hord_eq : meromorphicOrderAt H ρ = meromorphicOrderAt Z ρ := by
      change meromorphicOrderAt ((fun w : ℂ ↦ (r g : ℂ) ^ (-w)) * Z) ρ = _
      rw [meromorphicOrderAt_mul han.meromorphicAt
        ((sLocalIdelicZFunction_meromorphic f χ (mem_univ ρ)).meromorphicAt),
        han.meromorphicOrderAt_eq,
        analyticOrderAt_eq_zero (f := fun w : ℂ ↦ (r g : ℂ) ^ (-w)) |>.mpr (Or.inr hne0)]
      simp only [ENat.map_zero, CharP.cast_eq_zero, WithTop.coe_zero, zero_add]
      rfl
    rw [hord_eq]
    refine le_trans ?_ (sLocalIdelicZFunction_poles f χ ρ)
    rw [le_min_iff]
    refine ⟨le_rfl, ?_⟩
    by_contra hlt
    push Not at hlt
    have hre_le0 : ρ.re ≤ 0 := (sLocalRhoFactor_poles_iff_count χ ρ).1 (Or.inl hlt)
    have hre_geA : -A ≤ ρ.re := by
      by_contra hltA
      push Not at hltA
      exact absurd (hno_pole_gap ρ ⟨hρ.1.1, hltA⟩) (not_le.mpr hlt)
    have him_gt : T (-(n : ℤ)) < ρ.im := by
      rcases eq_or_lt_of_le hρ.2.1 with heq | hlt'
      · have hpt : ρ = line(ρ.re, T (-(n : ℤ))) := by
          rw [heq]; exact (Complex.re_add_im ρ).symm
        rw [hpt] at hlt
        exact absurd (hT_reg (-(n : ℤ)) ρ.re hρ.1) (not_le.mpr hlt)
      · exact hlt'
    have him_lt : ρ.im < T (n : ℤ) := by
      rcases eq_or_lt_of_le hρ.2.2 with heq | hlt'
      · have hpt : ρ = line(ρ.re, T (n : ℤ)) := by
          rw [← heq]; exact (Complex.re_add_im ρ).symm
        rw [hpt] at hlt
        exact absurd (hT_reg (n : ℤ) ρ.re hρ.1) (not_le.mpr hlt)
      · exact hlt'
    exact hnot ((finite_sLocalThetaExpansionPoles χ A (T (-(n : ℤ))) (T n)).mem_toFinset.mpr
      ⟨⟨hre_geA, hre_le0⟩, ⟨him_gt, him_lt⟩, hlt⟩)
  have hrect_eq := rectangleIntegral_eq_sum_complexResidue (g := H)
    (by linarith : -B < (1 / 2 : ℝ)) hlt_t Sn hH_mero hInside hOutside
  have hsum_eq :
      ∑ a ∈ Sn,
        (r g : ℂ) ^ (-a) * ∑ j ∈ Finset.range (sLocalPolarMultiplicity f (chart(χ) a)),
          sLocalZLaurentCoeff f (chart(χ) a) (-(j : ℤ) - 1) *
            ((-Real.log (r g) : ℝ) : ℂ) ^ j / j.factorial =
      ∑ a ∈ Sn, complexResidue H a :=
    Finset.sum_congr rfl fun a _ ↦ (sLocalZLaurentCoeff_mellinResidue χ f a (r g) hrg_pos).symm
  have hL_eq : L = star (χ g : ℂ) / twoPiI *
      (verticalLineIntegral H (1 / 2) - verticalLineIntegral H (-B)) := by
    dsimp only [L]
    rw [sLocalHomogeneousAdelicTheta_eq_verticalLineIntegral χ f g]
    ring
  rw [hsum_eq, hL_eq]
  have hdiv : (∑ a ∈ Sn, complexResidue H a) =
      ((∫ σ in (-B)..(1 / 2 : ℝ), H (line(σ, T (-(n : ℤ))))) -
        (∫ σ in (-B)..(1 / 2 : ℝ), H (line(σ, T n))) +
        Complex.I * (∫ y in T (-(n : ℤ))..T n, H (((1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)) -
        Complex.I * (∫ y in T (-(n : ℤ))..T n, H (((-B : ℝ) : ℂ) + (y : ℂ) * Complex.I))) / twoPiI :=
    eq_div_of_mul_eq htwoPiI (by rw [mul_comm]; exact hrect_eq.symm)
  rw [hdiv, verticalLineIntegral, verticalLineIntegral]
  ring

/-- The scalar contour limit at prescribed heights, with its remainder on the regular line. -/
private theorem sLocalHomogeneousAdelicTheta_asymptotic_at_heights (χ : PontryaginDual Jₛ)
    {A B : ℝ} (hA : 0 < A) (hAB : A < B)
    (η : PontryaginDual C𝔽) (hη : ideleClassNormTwist η 0 ∈ unramifiedOutside F S)
    (hχ : sIdeleRestriction F S ⟨ideleClassNormTwist η 0, hη⟩ = chart(χ) 0)
    {c : ℝ} (hc : 0 < c) {T : ℤ → ℝ} (hT_mono : StrictMono T)
    (hT_bot : Tendsto T atBot atBot) (hT_top : Tendsto T atTop atTop)
    (hno_pole_gap : ∀ a : ℂ, a.re ∈ Ico (-B) (-A) → 0 ≤ orderₛ(χ, a))
    (hT_bound : ∀ k σ, σ ∈ Icc (-B) (1 / 2) →
      c ≤ ‖reciprocalPartialHeckeEulerProduct η S (line(σ, T k))‖)
    (hT_reg : ∀ k σ, σ ∈ Icc (-B) (1 / 2) → 0 ≤ orderₛ(χ, line(σ, T k))) (f : ℬₛ) :
    let r (g : Jₛ) : ℝ := (mₛ g).val
    let ω := χ.comp (⟨(mₛ).ker.subtype, continuous_subtype_val⟩ : (mₛ).ker →ₜ* Jₛ)
    let θ := sLocalHomogeneousAdelicTheta F S ω
    let Z (z : ℂ) := sLocalIdelicZFunction f (chart(χ) z)
    let L (g : Jₛ) := θ f g - star (χ g : ℂ) / (2 * (Real.pi : ℂ) * Complex.I) *
      verticalLineIntegral (fun z ↦ (r g : ℂ) ^ (-z) * Z z) (-B)
    (∀ K : Set Jₛ, IsCompact K → TendstoUniformlyOn (fun (n : ℕ) g ↦ star (χ g : ℂ) *
      ∑ a ∈ (finite_sLocalThetaExpansionPoles χ A (T (-(n : ℤ))) (T n)).toFinset,
        (r g : ℂ) ^ (-a) * ∑ j ∈ Finset.range (sLocalPolarMultiplicity f (chart(χ) a)),
          sLocalZLaurentCoeff f (chart(χ) a) (-(j : ℤ) - 1) *
            ((-Real.log (r g) : ℝ) : ℂ) ^ j / j.factorial) L atTop K) ∧
    Asymptotics.IsBigO (comap r (𝓝[>] (0 : ℝ))) (fun g ↦ θ f g - L g)
      (fun g ↦ r g ^ A) := by
  intro r ω θ Z L
  have hB_pos : 0 < B := hA.trans hAB
  have hregB (y : ℝ) : 0 ≤ orderₛ(χ, line(-B, y)) :=
    hno_pole_gap (line(-B, y)) (by simp [hAB])
  let Z (z : ℂ) : ℂ := sLocalIdelicZFunction f (chart(χ) z)
  let H (g : Jₛ) (z : ℂ) : ℂ := (r g : ℂ) ^ (-z) * Z z
  let twoPiI : ℂ := 2 * (Real.pi : ℂ) * Complex.I
  obtain ⟨⟨M, T_dec, hM, hT_dec, hdecay⟩, hVI_left, hVI_right⟩ :=
    sLocalIdelicZFunction_strip_decay_and_integrable χ η hη hχ hB_pos hregB f
  have hnorm_pref (g : Jₛ) : ‖star (χ g : ℂ) / twoPiI‖ = 1 / (2 * Real.pi) := by
    rw [norm_div, norm_star, Circle.norm_coe, norm_mul, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  have hH_VI (g : Jₛ) (σ : ℝ) (hVI : Complex.VerticalIntegrable Z σ) :
      Complex.VerticalIntegrable (H g) σ := by
    have hrg_pos : 0 < r g := NNReal.coe_pos.mpr (Units.zero_lt (mₛ g))
    have hcont : Continuous (fun y : ℝ ↦ (r g : ℂ) ^ (-(((σ : ℂ) + (y : ℂ) * Complex.I)))) :=
      continuous_const.cpow (by fun_prop) (fun _ ↦ Or.inl (by simpa using hrg_pos))
    refine (hVI.norm.const_mul (r g ^ (-σ))).mono'
      (hcont.aestronglyMeasurable.mul hVI.aestronglyMeasurable) (.of_forall fun y ↦ ?_)
    change ‖(r g : ℂ) ^ (-(((σ : ℂ) + (y : ℂ) * Complex.I))) * Z (((σ : ℂ) + (y : ℂ) * Complex.I))‖ ≤ _
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hrg_pos]
    simp
  refine ⟨fun K hK ↦ ?_, ?_⟩
  -- Uniform convergence on compact `K : Set Jₛ`.
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · exact .of_forall fun _ _ h ↦ h.elim
    have hr_cont : Continuous r := NNReal.continuous_coe.comp (Units.continuous_val.comp
      (isProperMap_sIdeleQuotientNorm F S).continuous)
    obtain ⟨gmin, _, hgmin⟩ := hK.exists_isMinOn hKne hr_cont.continuousOn
    obtain ⟨gmax, _, hgmax⟩ := hK.exists_isMaxOn hKne hr_cont.continuousOn
    have hrmin_pos : 0 < r gmin := NNReal.coe_pos.mpr (Units.zero_lt (mₛ gmin))
    let MK : ℝ := max (r gmin ^ (-(1 / 2 : ℝ))) (r gmax ^ B)
    have hMK_pos : 0 < MK := lt_of_lt_of_le (Real.rpow_pos_of_pos hrmin_pos _) (le_max_left _ _)
    have hpow_le (g : Jₛ) (hg : g ∈ K) (z : ℂ) (hz : z.re ∈ Icc (-B) (1 / 2)) :
        ‖(r g : ℂ) ^ (-z)‖ ≤ MK := by
      have hrg_pos : 0 < r g := NNReal.coe_pos.mpr (Units.zero_lt (mₛ g))
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hrg_pos, Complex.neg_re]
      rcases le_total (r g) 1 with hle1 | hge1
      · calc r g ^ (-z.re) ≤ r g ^ (-(1 / 2 : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_ge hrg_pos hle1 (by linarith [hz.2])
          _ ≤ r gmin ^ (-(1 / 2 : ℝ)) :=
              Real.rpow_le_rpow_of_nonpos hrmin_pos (hgmin hg) (by norm_num)
          _ ≤ MK := le_max_left _ _
      · calc r g ^ (-z.re) ≤ r g ^ B :=
              Real.rpow_le_rpow_of_exponent_le hge1 (by linarith [hz.1])
          _ ≤ r gmax ^ B := Real.rpow_le_rpow hrg_pos.le (hgmax hg) hB_pos.le
          _ ≤ MK := le_max_right _ _
    let lo (n : ℕ) : ℝ := T (-(n : ℤ))
    let hi (n : ℕ) : ℝ := T (n : ℤ)
    have hlo : Tendsto lo atTop atBot :=
      hT_bot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
    have hhi : Tendsto hi atTop atTop := hT_top.comp tendsto_natCast_atTop_atTop
    let b (n : ℕ) : ℝ := (1 / (2 * Real.pi)) * (MK * (
      (1 / 2 + B) * ((M / c) / |lo n| ^ 2) +
      (1 / 2 + B) * ((M / c) / |hi n| ^ 2) +
      (∫ y in (Ioc (lo n) (hi n))ᶜ, ‖Z (((1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖) +
      (∫ y in (Ioc (lo n) (hi n))ᶜ, ‖Z (((-B : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖)))
    have hb_lim : Tendsto b atTop (𝓝 0) := by
      have hlo_abs : Tendsto (fun n ↦ |lo n|) atTop atTop := tendsto_abs_atBot_atTop.comp hlo
      have hhi_abs : Tendsto (fun n ↦ |hi n|) atTop atTop := tendsto_abs_atTop_atTop.comp hhi
      have h1 : Tendsto (fun n ↦ (1 / 2 + B) * ((M / c) / |lo n| ^ 2)) atTop (𝓝 0) := by
        have h := (tendsto_inv_atTop_zero.comp
          ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hlo_abs)).const_mul ((1 / 2 + B) * (M / c))
        rw [mul_zero] at h
        exact h.congr fun n ↦ by dsimp only [Function.comp_def]; ring
      have h2 : Tendsto (fun n ↦ (1 / 2 + B) * ((M / c) / |hi n| ^ 2)) atTop (𝓝 0) := by
        have h := (tendsto_inv_atTop_zero.comp
          ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hhi_abs)).const_mul ((1 / 2 + B) * (M / c))
        rw [mul_zero] at h
        exact h.congr fun n ↦ by dsimp only [Function.comp_def]; ring
      have h3 := tendsto_setIntegral_compl_Ioc_zero hVI_right.norm (fun _ ↦ norm_nonneg _) hlo hhi
      have h4 := tendsto_setIntegral_compl_Ioc_zero hVI_left.norm (fun _ ↦ norm_nonneg _) hlo hhi
      have hsum := (((h1.add h2).add h3).add h4).const_mul MK |>.const_mul (1 / (2 * Real.pi))
      simpa only [add_zero, mul_zero] using hsum
    have hbig_lo : ∀ᶠ n : ℕ in atTop, T_dec ≤ |lo n| :=
      (tendsto_abs_atBot_atTop.comp hlo).eventually (eventually_ge_atTop T_dec)
    have hbig_hi : ∀ᶠ n : ℕ in atTop, T_dec ≤ |hi n| :=
      (tendsto_abs_atTop_atTop.comp hhi).eventually (eventually_ge_atTop T_dec)
    filter_upwards [eventually_ge_atTop 1, hbig_lo, hbig_hi,
      hb_lim.eventually (gt_mem_nhds hε)] with n hn hlo_big hhi_big hb_lt g hg
    rw [dist_eq_norm, norm_sub_rev,
      sLocalHomogeneousAdelicTheta_asymptotic_rect χ hA hAB hT_mono hno_pole_gap hT_reg f g n hn,
      norm_mul, hnorm_pref g]
    have hhoriz (k : ℤ) (hk : T_dec ≤ |T k|) :
        ‖∫ σ in (-B)..(1 / 2 : ℝ), H g (line(σ, T k))‖ ≤
          MK * ((1 / 2 + B) * ((M / c) / |T k| ^ 2)) := by
      have hTk_pos : 0 < |T k| := lt_of_lt_of_le zero_lt_one (hT_dec.trans hk)
      have hbd : ∀ σ ∈ uIoc (-B) (1 / 2 : ℝ),
          ‖H g (line(σ, T k))‖ ≤ MK * ((M / c) / |T k| ^ 2) := by
        intro σ hσ
        rw [uIoc_of_le (by linarith : -B ≤ (1 / 2 : ℝ))] at hσ
        have hσIcc : σ ∈ Icc (-B) (1 / 2) := ⟨hσ.1.le, hσ.2⟩
        have h1 := hdecay (line(σ, T k)) (by simpa using hσIcc) (by simpa using hk) (hT_reg k σ hσIcc)
        have him1 : (line(σ, T k)).im = T k := by simp
        rw [him1, norm_mul] at h1
        have hZle : ‖Z (line(σ, T k))‖ ≤ (M / c) / |T k| ^ 2 := by
          rw [le_div_iff₀ (pow_pos hTk_pos 2), le_div_iff₀ hc]
          calc ‖Z (line(σ, T k))‖ * |T k| ^ 2 * c
              = |T k| ^ 2 * (c * ‖Z (line(σ, T k))‖) := by ring
            _ ≤ |T k| ^ 2 * (‖reciprocalPartialHeckeEulerProduct η S (line(σ, T k))‖ *
                ‖Z (line(σ, T k))‖) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right (hT_bound k σ hσIcc) (norm_nonneg _)) (by positivity)
            _ ≤ M := h1
        dsimp only [H]
        rw [norm_mul]
        exact mul_le_mul (hpow_le g hg _ (by simpa using hσIcc)) hZle (norm_nonneg _) hMK_pos.le
      calc ‖∫ σ in (-B)..(1 / 2 : ℝ), H g (line(σ, T k))‖
          ≤ MK * ((M / c) / |T k| ^ 2) * |(1 / 2 : ℝ) - (-B)| :=
            intervalIntegral.norm_integral_le_of_norm_le_const hbd
        _ = MK * ((1 / 2 + B) * ((M / c) / |T k| ^ 2)) := by
            rw [sub_neg_eq_add, abs_of_pos (by positivity : 0 < (1 / 2 : ℝ) + B)]; ring
    have hvert (σ : ℝ) (hσ : σ ∈ Icc (-B) (1 / 2)) (hVI : Complex.VerticalIntegrable Z σ) :
        ‖(∫ y in lo n..hi n, H g (((σ : ℂ) + (y : ℂ) * Complex.I))) -
          ∫ y : ℝ, H g (((σ : ℂ) + (y : ℂ) * Complex.I))‖ ≤
          MK * ∫ y in (Ioc (lo n) (hi n))ᶜ, ‖Z (((σ : ℂ) + (y : ℂ) * Complex.I))‖ := by
      have hle : lo n ≤ hi n := (hT_mono (by omega : -(n : ℤ) < (n : ℤ))).le
      have hH_int : Integrable (fun y : ℝ ↦ H g (((σ : ℂ) + (y : ℂ) * Complex.I))) := hH_VI g σ hVI
      rw [intervalIntegral.integral_of_le hle,
        ← integral_add_compl (s := Ioc (lo n) (hi n)) measurableSet_Ioc hH_int,
        sub_add_cancel_left, norm_neg]
      calc ‖∫ y in (Ioc (lo n) (hi n))ᶜ, H g (((σ : ℂ) + (y : ℂ) * Complex.I))‖
          ≤ ∫ y in (Ioc (lo n) (hi n))ᶜ, ‖H g (((σ : ℂ) + (y : ℂ) * Complex.I))‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ y in (Ioc (lo n) (hi n))ᶜ, MK * ‖Z (((σ : ℂ) + (y : ℂ) * Complex.I))‖ := by
            refine setIntegral_mono_on hH_int.norm.integrableOn
              (hVI.norm.const_mul MK).integrableOn measurableSet_Ioc.compl fun y _ ↦ ?_
            dsimp only [H]
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_right (hpow_le g hg _ (by simpa using hσ)) (norm_nonneg _)
        _ = MK * ∫ y in (Ioc (lo n) (hi n))ᶜ, ‖Z (((σ : ℂ) + (y : ℂ) * Complex.I))‖ :=
            integral_const_mul _ _
    have htri :
        ‖(∫ σ in (-B)..(1 / 2 : ℝ), H g (line(σ, lo n))) -
          (∫ σ in (-B)..(1 / 2 : ℝ), H g (line(σ, hi n))) +
          Complex.I * ((∫ y in lo n..hi n, H g (((1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)) -
            ∫ y : ℝ, H g (((1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)) -
          Complex.I * ((∫ y in lo n..hi n, H g (((-B : ℝ) : ℂ) + (y : ℂ) * Complex.I)) -
            ∫ y : ℝ, H g (((-B : ℝ) : ℂ) + (y : ℂ) * Complex.I))‖ ≤
        MK * ((1 / 2 + B) * ((M / c) / |lo n| ^ 2) +
          (1 / 2 + B) * ((M / c) / |hi n| ^ 2) +
          (∫ y in (Ioc (lo n) (hi n))ᶜ, ‖Z (((1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖) +
          (∫ y in (Ioc (lo n) (hi n))ᶜ, ‖Z (((-B : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖)) := by
      have h1 := hhoriz (-(n : ℤ)) hlo_big
      have h2 := hhoriz (n : ℤ) hhi_big
      have h3 := hvert (1 / 2) ⟨by linarith, le_rfl⟩ hVI_right
      have h4 := hvert (-B) ⟨le_rfl, by linarith⟩ hVI_left
      calc _ ≤ ‖(∫ σ in (-B)..(1 / 2 : ℝ), H g (line(σ, lo n))) -
                (∫ σ in (-B)..(1 / 2 : ℝ), H g (line(σ, hi n))) +
                Complex.I * ((∫ y in lo n..hi n, H g (((1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)) -
                  ∫ y : ℝ, H g (((1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I))‖ +
              ‖Complex.I * ((∫ y in lo n..hi n, H g (((-B : ℝ) : ℂ) + (y : ℂ) * Complex.I)) -
                ∫ y : ℝ, H g (((-B : ℝ) : ℂ) + (y : ℂ) * Complex.I))‖ := norm_sub_le _ _
        _ ≤ (‖(∫ σ in (-B)..(1 / 2 : ℝ), H g (line(σ, lo n))) -
                (∫ σ in (-B)..(1 / 2 : ℝ), H g (line(σ, hi n)))‖ +
              ‖Complex.I * ((∫ y in lo n..hi n, H g (((1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)) -
                ∫ y : ℝ, H g (((1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I))‖) +
              ‖Complex.I * ((∫ y in lo n..hi n, H g (((-B : ℝ) : ℂ) + (y : ℂ) * Complex.I)) -
                ∫ y : ℝ, H g (((-B : ℝ) : ℂ) + (y : ℂ) * Complex.I))‖ := by
            gcongr; exact norm_add_le _ _
        _ ≤ ((‖∫ σ in (-B)..(1 / 2 : ℝ), H g (line(σ, lo n))‖ +
                ‖∫ σ in (-B)..(1 / 2 : ℝ), H g (line(σ, hi n))‖) +
              ‖(∫ y in lo n..hi n, H g (((1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)) -
                ∫ y : ℝ, H g (((1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖) +
              ‖(∫ y in lo n..hi n, H g (((-B : ℝ) : ℂ) + (y : ℂ) * Complex.I)) -
                ∫ y : ℝ, H g (((-B : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ := by
            simp only [norm_mul, Complex.norm_I, one_mul]
            gcongr
            exact norm_sub_le _ _
        _ ≤ _ := by linarith
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left htri (by positivity)) hb_lt
  -- `O(r g ^ A)` remainder estimate as `r g → 0+`.
  · refine Asymptotics.IsBigO.of_bound
      ((∫ y : ℝ, ‖Z (((-B : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖) / (2 * Real.pi)) ?_
    have hI : ∀ᶠ g : Jₛ in comap r (𝓝[>] (0 : ℝ)), r g ∈ Ioo (0 : ℝ) 1 :=
      tendsto_comap.eventually (Ioo_mem_nhdsGT zero_lt_one)
    filter_upwards [hI] with g hg
    have hsub : θ f g - L g = star (χ g : ℂ) / twoPiI * verticalLineIntegral (H g) (-B) := by
      dsimp only [L]; ring
    rw [hsub, verticalLineIntegral, norm_mul, hnorm_pref g, norm_mul, Complex.norm_I, one_mul,
      Real.norm_of_nonneg (Real.rpow_nonneg hg.1.le A)]
    have hint_le : ‖∫ y : ℝ, H g (((-B : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ ≤
        r g ^ B * ∫ y : ℝ, ‖Z (((-B : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ := by
      calc ‖∫ y : ℝ, H g (((-B : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖
          ≤ ∫ y : ℝ, ‖H g (((-B : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ := norm_integral_le_integral_norm _
        _ = ∫ y : ℝ, r g ^ B * ‖Z (((-B : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ := by
            refine integral_congr_ae (.of_forall fun y ↦ ?_)
            dsimp only [H]
            rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hg.1]
            simp
        _ = r g ^ B * ∫ y : ℝ, ‖Z (((-B : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ := integral_const_mul _ _
    have hrBA : r g ^ B ≤ r g ^ A :=
      Real.rpow_le_rpow_of_exponent_ge hg.1 hg.2.le hAB.le
    have hI_nonneg : 0 ≤ ∫ y : ℝ, ‖Z (((-B : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ :=
      integral_nonneg fun _ ↦ norm_nonneg _
    calc 1 / (2 * Real.pi) * ‖∫ y : ℝ, H g (((-B : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖
        ≤ 1 / (2 * Real.pi) * (r g ^ B * ∫ y : ℝ, ‖Z (((-B : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖) :=
          mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ = ((∫ y : ℝ, ‖Z (((-B : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖) / (2 * Real.pi)) * r g ^ B := by ring
      _ ≤ ((∫ y : ℝ, ‖Z (((-B : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖) / (2 * Real.pi)) * r g ^ A :=
          mul_le_mul_of_nonneg_left hrBA (by positivity)

/-- Paper: Theorem 8.1.2.3, p. 396.
For each test the joint residue sums converge uniformly on compact sets. Subtracting their
limit from homogeneous theta gives an error of order at most the A-th power of the norm. -/
theorem sLocalHomogeneousAdelicTheta_asymptotic (χ : PontryaginDual Jₛ) (A : ℝ) (hA : 0 < A) :
    let r (g : Jₛ) : ℝ := (mₛ g).val
    let ω := χ.comp (⟨(mₛ).ker.subtype, continuous_subtype_val⟩ : (mₛ).ker →ₜ* Jₛ)
    let θ := sLocalHomogeneousAdelicTheta F S ω
    ∃ T : ℤ → ℝ, StrictMono T ∧ Tendsto T atBot atBot ∧ Tendsto T atTop atTop ∧
      ∀ f : ℬₛ, ∃ L : Jₛ → ℂ,
        (∀ K : Set Jₛ, IsCompact K → TendstoUniformlyOn (fun (n : ℕ) g ↦ star (χ g : ℂ) *
          ∑ a ∈ (finite_sLocalThetaExpansionPoles χ A (T (-(n : ℤ))) (T n)).toFinset,
            (r g : ℂ) ^ (-a) * ∑ j ∈ Finset.range (sLocalPolarMultiplicity f (chart(χ) a)),
              sLocalZLaurentCoeff f (chart(χ) a) (-(j : ℤ) - 1) *
                ((-Real.log (r g) : ℝ) : ℂ) ^ j / j.factorial) L atTop K) ∧
        Asymptotics.IsBigO (comap r (𝓝[>] (0 : ℝ))) (fun g ↦ θ f g - L g)
          (fun g ↦ r g ^ A) := by
  intro r ω θ
  obtain ⟨B, η, hη, c, T, hAB, hc, hχ, hgap, hmono, hbot, htop, hbound, hreg⟩ :=
    exists_heights_sLocal_asymptotic χ A hA
  exact ⟨T, hmono, hbot, htop, fun f ↦
    ⟨_, sLocalHomogeneousAdelicTheta_asymptotic_at_heights χ hA hAB η hη hχ hc
      hmono hbot htop hgap hbound hreg f⟩⟩

/-- Off the correcting-factor poles, scalar zeta evaluation is holomorphic. -/
private theorem sLocalZ_analytic_of_regular (χ : PontryaginDual Jₛ) (f : ℬₛ) (z : ℂ)
    (hz : 0 ≤ orderₛ(χ, z)) :
    AnalyticAt ℂ (fun w ↦ sLocalIdelicZFunction f (chart(χ) w)) z :=
  ((sLocalIdelicZFunction_meromorphic f χ) (mem_univ z)).meromorphicOrderAt_nonneg_iff_analyticAt.mp
    ((le_min le_rfl hz).trans (sLocalIdelicZFunction_poles f χ z))

/-- The scalar continuations assemble into one strong-dual meromorphic family. -/
private theorem sLocalZ_distribution (χ : PontryaginDual Jₛ) :
    let poles := {z : ℂ | orderₛ(χ, z) < 0}
    ∃ Z : ℂ → StrongDual ℂ ℬₛ, IsVectorMeromorphicOn Z univ poles ∧
      ∀ z ∉ poles, ∀ f, Z z f = sLocalIdelicZFunction f (chart(χ) z) := by
  classical
  intro poles
  let E := ℬₛ
  let G := Multiplicative (SAdeleRing F S)
  let (w : InfinitePlace F) : SecondCountableTopology w.Completion :=
    (InfinitePlace.Completion.isometry_extensionEmbedding w).isEmbedding.secondCountableTopology
  let (v : S) : ProperSpace (v.val.adicCompletion F) := properSpace_adicCompletion v.val
  let : T2Space G := inferInstanceAs (T2Space
    (((w : InfinitePlace F) → w.Completion) × ((v : S) → v.val.adicCompletion F)))
  let : SecondCountableTopology G := inferInstanceAs (SecondCountableTopology
    (((w : InfinitePlace F) → w.Completion) × ((v : S) → v.val.adicCompletion F)))
  let : BarrelledSpace ℂ E := (sAdeleSchwartz_montel F S).1
  let Φ (f : E) (z : ℂ) := sLocalIdelicZFunction f (chart(χ) z)
  let R (z : ℂ) := sLocalRhoFactor (chart(χ) z)
  have hR : Meromorphic R := sLocalRhoFactor_meromorphic χ
  have hpoles : polesᶜ ∈ codiscrete ℂ := by
    apply mem_codiscrete_iff_forall_mem_nhdsNE.mpr
    intro z
    exact (hR z).eventually_analyticAt.mono fun w hw ↦ not_lt.mpr hw.meromorphicOrderAt_nonneg
  obtain ⟨hclosed, hdis⟩ := compl_mem_codiscrete_iff.mp hpoles
  let U := polesᶜ
  have hU : IsOpen U := hclosed.isOpen_compl
  have hcount : poles.Countable := hR.countable_compl_analyticAt.mono fun z hz ↦
    fun h ↦ hz.not_ge h.meromorphicOrderAt_nonneg
  have hconn : IsPreconnected U := (hcount.isConnected_compl_of_one_lt_rank
    (Complex.rank_real_complex ▸ Nat.one_lt_ofNat)).isPreconnected
  have hpositive {z : ℂ} (hz : 0 < z.re) : z ∈ U := by
    intro hp
    exact hz.not_ge ((sLocalRhoFactor_poles_iff_count χ z).1 (Or.inl hp))
  have hbase : ∀ᶠ z : ℂ in 𝓝 (1 : ℂ), ∃ L : StrongDual ℂ E, ∀ f, L f = Φ f z := by
    have hpos : ∀ᶠ z : ℂ in 𝓝 (1 : ℂ), 0 < z.re :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
    apply hpos.mono
    intro z hz
    obtain ⟨L, hL⟩ := sLocalIdelicZetaIntegral_tempered (chart(χ) z) ⟨χ, z, hz, rfl⟩
    exact ⟨L, fun f ↦ (hL f).trans (sLocalIdelicZFunction_eq_integral f ⟨χ, z, hz, rfl⟩).symm⟩
  have he (z : ℂ) (hz : z ∈ U) : ∃ L : StrongDual ℂ E, ∀ f, L f = Φ f z :=
    exists_continuousLinearMap_of_analytic_continuation Φ hU hconn
      (fun f z hz ↦ sLocalZ_analytic_of_regular χ f z (not_lt.mp hz))
      (hpositive (show 0 < (1 : ℂ).re by simp)) hbase hz
  let Z (z : ℂ) : StrongDual ℂ E := if hz : z ∈ U then (he z hz).choose else 0
  have hZ {z : ℂ} (hz : z ∈ U) (f : E) : Z z f = Φ f z := by
    simpa only [Z, dite_eq_left hz] using (he z hz).choose_spec f
  have hol {V : Set ℂ} (hV : IsOpen V) (Q : ℂ → StrongDual ℂ E)
      (hQ : ∀ f, DifferentiableOn ℂ (fun z ↦ Q z f) V) : VectorHolomorphicOn Q V :=
    schwartzDistribution_holomorphic (G := G) hV Q hQ
  refine ⟨Z, ⟨subset_univ _, hdis, isOpen_univ.sdiff hclosed, ?_, ?_⟩,
    fun z hz f ↦ hZ hz f⟩
  · rw [← compl_eq_univ_sdiff]
    change VectorHolomorphicOn Z U
    exact hol hU Z fun f ↦ (fun z hz ↦
      (sLocalZ_analytic_of_regular χ f z (not_lt.mp hz)).differentiableAt.differentiableWithinAt
        |>.congr (fun w hw ↦ hZ hw f) (hZ hz f))
  intro a ha
  have hare : a.re ≤ 0 := (sLocalRhoFactor_poles_iff_count χ a).1 (Or.inl ha)
  obtain ⟨N, hN⟩ := hR a
  let Q (z : ℂ) := (z - a) ^ N * R z
  have hQa : AnalyticAt ℂ Q a := hN
  let V := {z | AnalyticAt ℂ Q z} ∩ {z : ℂ | z.re < 1}
  have hV : IsOpen V := (isOpen_analyticAt ℂ Q).inter
    (isOpen_lt Complex.continuous_re continuous_const)
  have haV : a ∈ V := ⟨hQa, by change a.re < 1; linarith⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds haV)
  obtain ⟨t, ht, htU⟩ := Metric.mem_nhdsWithin_iff.mp (nhdsNE_le_codiscrete a hpoles)
  let b := min r t
  have hb : 0 < b := lt_min hr ht
  have hVb : Metric.ball a b ⊆ V := (Metric.ball_subset_ball (min_le_left _ _)).trans hball
  have hUb : Metric.ball a b \ {a} ⊆ U := fun w hw ↦
    htU ⟨Metric.ball_subset_ball (min_le_right _ _) hw.1, hw.2⟩
  let D (f : E) (z : ℂ) := sLocalIdelicZFunction (sAdeleSchwartzFourier f) (chart(χ⁻¹) (1 - z))
  have hDa (f : E) (z : ℂ) (hz : z ∈ V) : AnalyticAt ℂ (D f) z := by
    have hpos : 0 < (1 - z).re := by
      simpa only [Complex.sub_re, Complex.one_re, sub_pos] using (show z.re < 1 from hz.2)
    have hRa : 0 ≤ orderₛ(χ⁻¹, 1 - z) := not_lt.mp fun hp ↦
      hpos.not_ge ((sLocalRhoFactor_poles_iff_count χ⁻¹ (1 - z)).1 (Or.inl hp))
    exact (sLocalZ_analytic_of_regular χ⁻¹ (sAdeleSchwartzFourier f) (1 - z) hRa).comp
      (analyticAt_const.sub analyticAt_id)
  have hEq (f : E) : Φ f =ᶠ[codiscrete ℂ] fun z ↦ R z * D f z := by
    obtain ⟨heq, -, -, -⟩ := sLocal_reflected_germ χ a hare f
    have hDm (z : ℂ) : MeromorphicAt (D f) z :=
      ((sLocalIdelicZFunction_meromorphic (sAdeleSchwartzFourier f) χ⁻¹
        (mem_univ (1 - z))).meromorphicAt).comp_analyticAt
          (g := fun w : ℂ ↦ 1 - w) (by fun_prop)
    exact meromorphic_eq_of_germ (fun z ↦
      (sLocalIdelicZFunction_meromorphic f χ (mem_univ z)).meromorphicAt)
      (fun z ↦ (hR z).mul (hDm z)) heq
  let A (z : ℂ) : StrongDual ℂ E := (z - a) ^ N • Z z
  let W (f : E) (z : ℂ) := Q z * D f z
  have hWa (f : E) (z : ℂ) (hz : z ∈ V) : AnalyticAt ℂ (W f) z := hz.1.mul (hDa f z hz)
  have hAne (z : ℂ) (hz : z ∈ Metric.ball a b \ {a}) (f : E) : A z f = W f z := by
    have ha1 := (sLocalZ_analytic_of_regular χ f z (not_lt.mp (hUb hz))).continuousAt
    have hc : ContinuousAt (fun w ↦ (w - a) ^ N * Φ f w) z := (by fun_prop :
      ContinuousAt (fun w : ℂ ↦ (w - a) ^ N) z).mul ha1
    have hl := (hWa f z (hVb hz.1)).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := {z}ᶜ))
    have heq : (fun w ↦ (w - a) ^ N * Φ f w) =ᶠ[𝓝[≠] z] W f :=
      ((hEq f).filter_mono (nhdsNE_le_codiscrete z)).mono fun w hw ↦ by
        change (w - a) ^ N * Φ f w = ((w - a) ^ N * R w) * D f w
        rw [hw, mul_assoc]
    change (z - a) ^ N * Z z f = W f z
    rw [hZ (hUb hz) f]
    exact tendsto_nhds_unique (hc.tendsto.mono_left nhdsWithin_le_nhds) (hl.congr' heq.symm)
  have hlim : Tendsto (fun z f ↦ A z f) (𝓝[≠] a) (𝓝 fun f ↦ W f a) := by
    apply tendsto_pi_nhds.mpr
    intro f
    refine ((hWa f a haV).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (Metric.ball_mem_nhds a hb),
      self_mem_nhdsWithin] with z hz hza
    exact (hAne z ⟨hz, hza⟩ f).symm
  let C : StrongDual ℂ E := continuousLinearMapOfTendsto A hlim
  let VZ (z : ℂ) : StrongDual ℂ E := if z = a then C else A z
  have hVZ (z : ℂ) (hz : z ∈ Metric.ball a b) (f : E) : VZ z f = W f z := by
    by_cases heq : z = a
    · subst z
      rw [show VZ a = C by simp [VZ]]
      rfl
    · exact (congrArg (fun L : StrongDual ℂ E ↦ L f) (ite_eq_right heq)).trans
        (hAne z ⟨hz, heq⟩ f)
  refine ⟨N, b, VZ, hb, fun z hz ↦ ⟨mem_univ _, hUb hz⟩, ?_, ?_⟩
  · exact hol Metric.isOpen_ball VZ fun f z hz ↦
      (hWa f z (hVb hz)).differentiableAt.differentiableWithinAt.congr
        (fun w hw ↦ hVZ w hw f) (hVZ z hz f)
  · exact fun z hz ↦ ite_eq_right hz.2

/-- Evaluating the distribution Laurent series gives the centered scalar series. -/
private theorem sLocalZ_distribution_laurent (χ : PontryaginDual Jₛ)
    {Z : ℂ → StrongDual ℂ ℬₛ}
    (hZ : ∀ z, 0 ≤ orderₛ(χ, z) → ∀ f, Z z f = sLocalIdelicZFunction f (chart(χ) z))
    {a : ℂ} {C : ℤ → StrongDual ℂ ℬₛ} (hC : HasVectorLaurentSeriesAt Z a C) (f : ℬₛ) :
    HasVectorLaurentSeriesAt (zetaGerm(f, chart(χ) a)) 0 (fun k ↦ C k f) := by
  obtain ⟨N, r, hr, hn, hconv⟩ := hC
  have hreg : ∀ᶠ z in 𝓝[≠] a, 0 ≤ orderₛ(χ, z) :=
    ((sLocalRhoFactor_meromorphic χ) a).eventually_analyticAt.mono fun _ hz ↦
      hz.meromorphicOrderAt_nonneg
  obtain ⟨t, ht, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hreg
  refine ⟨N, min r t, lt_min hr ht, fun k hk ↦ by simp only [hn k hk, zero_apply], ?_⟩
  intro K hK hKc
  let p (z : ℂ) := a + z
  have hp : Continuous p := continuous_const.add continuous_id
  have hball {z : ℂ} (hz : z ∈ K) : p z ∈ Metric.ball a (min r t) \ {a} := by
    have h := hK hz
    refine ⟨?_, ?_⟩
    · simpa [p, Metric.mem_ball, dist_eq_norm] using h.1
    · simpa [p] using h.2
  have hKr : p '' K ⊆ Metric.ball a r \ {a} := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨Metric.ball_subset_ball (min_le_left _ _) (hball hz).1, (hball hz).2⟩
  let ev : StrongDual ℂ ℬₛ →L[ℂ] ℂ :=
    ContinuousLinearMap.applyₗ (E := ℬₛ) ℂ (RingHom.id ℂ) f
  have hev : UniformContinuous ev :=
    uniformContinuous_of_continuousAt_zero ev.toAddMonoidHom ev.continuous.continuousAt
  have hconvK := hconv (p '' K) hKr (hKc.image hp)
  rw [IsUniformAddGroup.rightUniformSpace_eq] at hconvK ⊢
  have h := hev.comp_tendstoUniformlyOn hconvK
  intro s hs
  filter_upwards [h s hs] with n hn z hz
  have hpz := hn (p z) (mem_image_of_mem p hz)
  have harg := hZ (p z)
    (hsub ⟨Metric.ball_subset_ball (min_le_right _ _) (hball hz).1, (hball hz).2⟩) f
  change (Z (p z) f, (∑ j ∈ Finset.range n, (p z - a) ^ (N + (j : ℤ)) • C (N + (j : ℤ))) f) ∈ s
    at hpz
  rw [harg, ← sLocal_chart_twist] at hpz
  simpa only [p, add_sub_cancel_left, sum_apply, smul_apply,
    sub_zero, smul_eq_mul] using hpz

/-- Every scalar Laurent coefficient is evaluation of the distribution coefficient. -/
private theorem sLocalZ_distribution_coeff (χ : PontryaginDual Jₛ)
    {Z : ℂ → StrongDual ℂ ℬₛ}
    (hZ : ∀ z, 0 ≤ orderₛ(χ, z) → ∀ f, Z z f = sLocalIdelicZFunction f (chart(χ) z))
    {a : ℂ} {C : ℤ → StrongDual ℂ ℬₛ} (hC : HasVectorLaurentSeriesAt Z a C)
    (f : ℬₛ) (m : ℤ) :
    C m f = sLocalZLaurentCoeff f (chart(χ) a) m := by
  let : @QuasiCompleteSpace ℂ ℂ _ (IsTopologicalAddGroup.rightUniformSpace ℂ) _ _ := by
    rw [IsUniformAddGroup.rightUniformSpace_eq]
    infer_instance
  let h : ∃ c, HasVectorLaurentSeriesAt (zetaGerm(f, chart(χ) a)) 0 c :=
    ⟨_, sLocalZLaurentCoeff_hasLaurentSeries f (chart(χ) a)⟩
  exact (vectorLaurentCoeff_eq (sLocalZ_distribution_laurent χ hZ hC f) h m).symm.trans
    (vectorLaurentCoeff_eq (sLocalZLaurentCoeff_hasLaurentSeries f (chart(χ) a)) h m)

/-- A global lift and its S-local chart have identical finite Euler factors on S. -/
private theorem sLocalEulerFactors_eq (χ : PontryaginDual Jₛ) (η : PontryaginDual C𝔽)
    (hη : ideleClassNormTwist η 0 ∈ unramifiedOutside F S)
    (hχ : sIdeleRestriction F S ⟨ideleClassNormTwist η 0, hη⟩ = chart(χ) 0)
    (z : ℂ) (v : S) :
    finiteLocalEulerFactor v.val (sLocalFiniteRestriction v (chart(χ) z)) =
      finiteHeckeEulerFactor η v.val z := by
  classical
  rw [← finiteLocalEulerFactor_eq_finiteHeckeEulerFactor]
  congr 1
  ext1 x
  let e := ContinuousMulEquiv.prodUnits (InfiniteAdeleRing F)
    ((u : S) → u.val.adicCompletion F)
  let g := e.symm (1, ContinuousMulEquiv.piUnits.symm (@Pi.mulSingle _ _ _ (Classical.decEq _) v x))
  have hbase := DFunLike.congr_fun hχ (QuotientGroup.mk g)
  rw [sIdeleRestriction_mk] at hbase
  have hins := sIdeleInsertion_finiteUnit v x
  have hins' : sIdeleInsertion F S g = IdeleGroup.ofAdicCompletion (𝓞 F) F v.val x := by
    simpa only [g, e] using hins
  change ideleClassNormTwist η 0 (QuotientGroup.mk (sIdeleInsertion F S g)) =
    (χ (QuotientGroup.mk g) : ℂ) * _ ^ (0 : ℂ) at hbase
  change (η (QuotientGroup.mk (sIdeleInsertion F S g)) : ℂ) * _ ^ (0 : ℂ) = _ at hbase
  simp only [Complex.cpow_zero, mul_one] at hbase
  change chart(χ) z (QuotientGroup.mk g) =
    ideleClassNormTwist η z (QuotientGroup.mk (IdeleGroup.ofAdicCompletion (𝓞 F) F v.val x))
  rw [← hins']
  change (χ (QuotientGroup.mk g) : ℂ) *
    (((mₛ (QuotientGroup.mk g) : ℝ≥0) : ℝ) : ℂ) ^ z =
    (η (QuotientGroup.mk (sIdeleInsertion F S g)) : ℂ) * _ ^ z
  rw [hbase, sIdeleQuotientNorm_mk, ← ideleNorm_sIdeleInsertion]
  rfl

/-- On a closed negative strip the regular scalar values satisfy an inverse-square height bound. -/
private theorem sLocalZ_decay_on_negative_strip (χ : PontryaginDual Jₛ) (η : PontryaginDual C𝔽)
    (hη : ideleClassNormTwist η 0 ∈ unramifiedOutside F S)
    (hχ : sIdeleRestriction F S ⟨ideleClassNormTwist η 0, hη⟩ = chart(χ) 0)
    {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B) (f : ℬₛ) :
    let Z (z : ℂ) := sLocalIdelicZFunction f (chart(χ) z)
    ∃ M T₀ : ℝ, 0 ≤ M ∧ 1 ≤ T₀ ∧ ∀ z : ℂ, z.re ∈ Icc (-B) (-A) →
      T₀ ≤ |z.im| → 0 ≤ meromorphicOrderAt Z z → ‖Z z‖ ≤ M / |z.im| ^ 2 := by
  intro Z
  obtain ⟨M, T₀, hM, hT₀, hdecay⟩ :=
    sLocalIdelicZFunction_cleared_decay χ η hη hχ (hA.trans_le hAB) f
  obtain ⟨c, hc, hbound⟩ := reciprocalPartialHeckeEulerProduct_lowerBound_neg (S := S) η hA
  refine ⟨M / c, T₀, div_nonneg hM hc.le, hT₀, fun z hz ht hzreg ↦ ?_⟩
  have h := hdecay z ⟨hz.1, hz.2.trans (by linarith)⟩ ht hzreg
  rw [norm_mul] at h
  have him : 0 < |z.im| := zero_lt_one.trans_le (hT₀.trans ht)
  rw [le_div_iff₀ (pow_pos him 2), le_div_iff₀ hc]
  calc
    ‖Z z‖ * |z.im| ^ 2 * c = |z.im| ^ 2 * (c * ‖Z z‖) := by ring
    _ ≤ |z.im| ^ 2 * (‖reciprocalPartialHeckeEulerProduct η S z‖ * ‖Z z‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hbound z hz.2) (norm_nonneg _))
        (sq_nonneg _)
    _ ≤ M := h

/-- A positive norm to the negative Mellin exponent changes the absolute value by a
constant on each vertical trace. -/
private theorem verticalIntegrable_cpow (Z : ℂ → ℂ) {r : ℝ} (hr : 0 < r) (σ : ℝ)
    (hZ : Complex.VerticalIntegrable Z σ) :
    Complex.VerticalIntegrable (fun z ↦ (r : ℂ) ^ (-z) * Z z) σ := by
  have hc : Continuous (fun y : ℝ ↦ (r : ℂ) ^ (-line(σ, y))) :=
    (show Continuous (fun y : ℝ ↦ -line(σ, y)) by fun_prop).const_cpow
      (Or.inl (Complex.ofReal_ne_zero.mpr hr.ne'))
  refine (hZ.norm.const_mul (r ^ (-σ))).mono'
    (hc.aestronglyMeasurable.mul hZ.aestronglyMeasurable) (.of_forall fun y ↦ ?_)
  change ‖(r : ℂ) ^ (-line(σ, y)) * Z (line(σ, y))‖ ≤ r ^ (-σ) * ‖Z (line(σ, y))‖
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hr]
  simp

/-- The normalized Mellin remainder is bounded by the absolute vertical integral. -/
private theorem norm_verticalRemainder_le (χ : PontryaginDual Jₛ) (g : Jₛ)
    (Z : ℂ → ℂ) (B : ℝ) :
    let r : ℝ := (mₛ g).val
    ‖star (χ g : ℂ) / (2 * Real.pi * Complex.I) *
        verticalLineIntegral (fun z ↦ (r : ℂ) ^ (-z) * Z z) (-B)‖ ≤
      r ^ B * ((∫ y : ℝ, ‖Z (line((-B : ℝ), y))‖) / (2 * Real.pi)) := by
  intro r
  have hr : 0 < r := NNReal.coe_pos.mpr (Units.zero_lt (mₛ g))
  rw [norm_mul, norm_div, norm_star, Circle.norm_coe, norm_mul, norm_mul, Complex.norm_I,
    mul_one, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
    verticalLineIntegral, norm_mul, Complex.norm_I, one_mul]
  have hi :
      ‖∫ y : ℝ, (r : ℂ) ^ (-line((-B : ℝ), y)) * Z (line((-B : ℝ), y))‖ ≤
        r ^ B * ∫ y : ℝ, ‖Z (line((-B : ℝ), y))‖ := by
    calc
      _ ≤ ∫ y : ℝ, ‖(r : ℂ) ^ (-line((-B : ℝ), y)) * Z (line((-B : ℝ), y))‖ :=
        norm_integral_le_integral_norm _
      _ = _ := by
        rw [← integral_const_mul]
        apply integral_congr_ae
        exact .of_forall fun y ↦ by
          change ‖(r : ℂ) ^ (-line((-B : ℝ), y)) * Z (line((-B : ℝ), y))‖ =
            r ^ B * ‖Z (line((-B : ℝ), y))‖
          rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hr]
          simp
  calc
    _ ≤ (1 / (2 * Real.pi)) * (r ^ B * ∫ y : ℝ, ‖Z (line((-B : ℝ), y))‖) :=
      mul_le_mul_of_nonneg_left hi (by positivity)
    _ = _ := by ring

/-- A regular scalar trace on the left of the contour has integrable inverse-square decay. -/
private theorem sLocalZ_negative_trace_integrable (χ : PontryaginDual Jₛ)
    (η : PontryaginDual C𝔽) (hη : ideleClassNormTwist η 0 ∈ unramifiedOutside F S)
    (hχ : sIdeleRestriction F S ⟨ideleClassNormTwist η 0, hη⟩ = chart(χ) 0)
    (f : ℬₛ) {A : ℝ} (hA : 0 < A)
    (hreg : ∀ z : ℂ, z.re = -A →
      0 ≤ meromorphicOrderAt (fun w ↦ sLocalIdelicZFunction f (chart(χ) w)) z) :
    Complex.VerticalIntegrable (fun w ↦ sLocalIdelicZFunction f (chart(χ) w)) (-A) := by
  let Z (w : ℂ) := sLocalIdelicZFunction f (chart(χ) w)
  have hcont : Continuous (fun y : ℝ ↦ Z (line((-A : ℝ), y))) := by
    refine continuous_iff_continuousAt.mpr fun y ↦ ?_
    have ha := ((sLocalIdelicZFunction_meromorphic f χ) (mem_univ (line((-A : ℝ), y)))).meromorphicOrderAt_nonneg_iff_analyticAt.mp
      (hreg _ (by simp))
    exact ha.continuousAt.comp (f := fun y : ℝ ↦ line((-A : ℝ), y)) (by fun_prop)
  obtain ⟨M, T, hM, hT, h⟩ := sLocalZ_decay_on_negative_strip χ η hη hχ hA le_rfl f
  refine integrable_of_continuous_inv_sq hcont hM hT fun y hy ↦ ?_
  simpa [Complex.ofReal_neg] using h (line((-A : ℝ), y)) (by simp) (by simpa using hy) (hreg _ (by simp))

/-- There is no residue between the negative lines when the upper cutoff is regular for the test. -/
private theorem sLocalZ_vertical_shift (χ : PontryaginDual Jₛ) (η : PontryaginDual C𝔽)
    (hη : ideleClassNormTwist η 0 ∈ unramifiedOutside F S)
    (hχ : sIdeleRestriction F S ⟨ideleClassNormTwist η 0, hη⟩ = chart(χ) 0)
    {A B : ℝ} (hA : 0 < A) (hAB : A < B) (f : ℬₛ) {r : ℝ} (hr : 0 < r)
    (hreg : ∀ z : ℂ, z.re ∈ Icc (-B) (-A) →
      0 ≤ meromorphicOrderAt (fun w ↦ sLocalIdelicZFunction f (chart(χ) w)) z) :
    let H (w : ℂ) := (r : ℂ) ^ (-w) * sLocalIdelicZFunction f (chart(χ) w)
    verticalLineIntegral H (-A) = verticalLineIntegral H (-B) := by
  intro H
  have hVI (b : ℝ) (hb : b ∈ Icc A B) : Complex.VerticalIntegrable H (-b) :=
    verticalIntegrable_cpow _ hr _ (sLocalZ_negative_trace_integrable χ η hη hχ f
      (hA.trans_le hb.1) fun z hz ↦ hreg z (by rw [hz]; exact ⟨neg_le_neg hb.2, neg_le_neg hb.1⟩))
  obtain ⟨M, T, hM, hT, hdec⟩ := sLocalZ_decay_on_negative_strip χ η hη hχ hA hAB.le f
  let C := max (r ^ A) (r ^ B)
  have hC : 0 ≤ C := (Real.rpow_nonneg hr.le A).trans (le_max_left _ _)
  have hh (y : ℝ) (hy : T ≤ |y|) :
      ‖∫ σ in (-B)..(-A), H (line(σ, y))‖ ≤ (B - A) * C * M / |y| ^ 2 := by
    have hle (σ : ℝ) (hσ : σ ∈ uIoc (-B) (-A)) :
        ‖H (line(σ, y))‖ ≤ C * (M / |y| ^ 2) := by
      have hσ' : σ ∈ Icc (-B) (-A) := by
        rw [uIoc_of_le (neg_le_neg hAB.le)] at hσ
        exact ⟨hσ.1.le, hσ.2⟩
      have hz : (line(σ, y)).re ∈ Icc (-B) (-A) := by simpa using hσ'
      have hZ := hdec (line(σ, y)) hz (by simpa using hy) (hreg _ hz)
      have hpow : r ^ (-σ) ≤ C := by
        rcases le_total r 1 with h | h
        · exact (Real.rpow_le_rpow_of_exponent_ge hr h (by linarith [hσ'.2])).trans (le_max_left _ _)
        · exact (Real.rpow_le_rpow_of_exponent_le h (by linarith [hσ'.1])).trans (le_max_right _ _)
      dsimp only [H]
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hr]
      simp only [Complex.neg_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, zero_mul, sub_zero, add_zero]
      exact mul_le_mul hpow (by simpa using hZ) (norm_nonneg _) hC
    calc
      _ ≤ C * (M / |y| ^ 2) * |(-A) - (-B)| :=
        intervalIntegral.norm_integral_le_of_norm_le_const hle
      _ = _ := by rw [show -A - -B = B - A by ring, abs_of_pos (sub_pos.mpr hAB)]; ring
  let h (y : ℝ) := ∫ σ in (-B)..(-A), H (line(σ, y))
  have hlim {l : Filter ℝ} (hl : Tendsto (fun y : ℝ ↦ |y|) l atTop) :
      Tendsto h l (𝓝 0) := by
    have hden := (tendsto_inv_atTop_zero.comp
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hl)).const_mul ((B - A) * C * M)
    apply squeeze_zero_norm' _ (by simpa only [mul_zero, Function.comp_def, div_eq_mul_inv] using hden)
    filter_upwards [hl.eventually (eventually_ge_atTop T)] with y hy
    exact hh y hy
  have hneg := (hlim tendsto_abs_atBot_atTop).comp tendsto_neg_atTop_atBot
  have hpos := hlim tendsto_abs_atTop_atTop
  have hrect (y : ℝ) :
      h (-y) - h y + Complex.I * (∫ u in -y..y, H (line((-A : ℝ), u))) -
        Complex.I * (∫ u in -y..y, H (line((-B : ℝ), u))) = 0 := by
    simpa only [h, Complex.ofReal_neg, smul_eq_mul] using
      Complex.integral_boundary_rect_eq_zero_of_differentiableOn H
      ⟨-B, -y⟩ ⟨-A, y⟩ (fun z hz ↦ by
        have hZ := (sLocalIdelicZFunction_meromorphic f χ (mem_univ z))
          |>.meromorphicOrderAt_nonneg_iff_analyticAt.mp
            (hreg z (by simpa only [mem_preimage, uIcc_of_le (neg_le_neg hAB.le)] using hz.1))
        have hc : Differentiable ℂ (fun t : ℂ ↦ (r : ℂ) ^ (-t)) :=
          differentiable_neg.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hr.ne'))
        exact (hc.differentiableAt.mul hZ.differentiableAt).differentiableWithinAt)
  have hVert (σ : ℝ) (hint : Complex.VerticalIntegrable H σ) :=
    (intervalIntegral_tendsto_integral hint tendsto_neg_atTop_atBot
      (tendsto_id : Tendsto id atTop (atTop : Filter ℝ))).const_mul Complex.I
  have heq := tendsto_nhds_unique
    (((hneg.sub hpos).add (hVert (-A) (hVI A ⟨le_rfl, hAB.le⟩))).sub
      (hVert (-B) (hVI B ⟨hAB.le, le_rfl⟩)))
    (tendsto_const_nhds.congr fun y ↦ by simpa only [Function.comp_def, id_eq, Complex.ofReal_neg] using (hrect y).symm)
  simpa only [zero_sub, neg_zero, zero_add, sub_eq_zero, verticalLineIntegral] using heq

section

variable {E X ι : Type*} [AddCommGroup E] [Module ℂ E] [UniformSpace E]
  [IsUniformAddGroup E] [ContinuousSMul ℂ E] [BarrelledSpace ℂ E] [PolynormableSpace ℂ E]

/-- The pointwise bound on a family of continuous functionals gives a continuous
dominating seminorm by Banach–Steinhaus. -/
private theorem exists_continuous_seminorm_domination (L : ι → StrongDual ℂ E)
    (hL : ∀ f, ∃ C : ℝ, ∀ i, ‖L i f‖ ≤ C) :
    ∃ p : Seminorm ℂ E, Continuous p ∧ ∀ i f, ‖L i f‖ ≤ p f := by
  let q (i : ι) := (normSeminorm ℂ ℂ).comp (L i).toLinearMap
  have hb : BddAbove (range q) :=
    Seminorm.bddAbove_range_iff.mpr fun f ↦ (hL f).imp fun _ h ↦ forall_mem_range.mpr h
  let p : Seminorm ℂ E := ⨆ i, q i
  refine ⟨p, ?_, fun i f ↦ (le_ciSup hb i : q i ≤ p) f⟩
  change Continuous (⇑(⨆ i, q i))
  rw [Seminorm.coe_iSup_eq hb]
  exact Seminorm.continuous_iSup q (fun i ↦ (L i).continuous.norm) hb

/-- Uniform scalar convergence on a compact parameter set upgrades to uniform convergence
in the strong dual when closures of bounded test sets are compact. -/
private theorem strongDual_tendstoUniformlyOn_of_eval [TopologicalSpace X]
    (P : ℕ → X → StrongDual ℂ E) (L : X → StrongDual ℂ E) {K : Set X} (hK : IsCompact K)
    (hP : ∀ n f, ContinuousOn (fun x ↦ P n x f) K)
    (hlim : ∀ f, TendstoUniformlyOn (fun n x ↦ P n x f) (fun x ↦ L x f) atTop K)
    (hcompact : ∀ D : Set E, Bornology.IsVonNBounded ℂ D → IsCompact (closure D)) :
    TendstoUniformlyOn P L atTop K := by
  classical
  let R (i : ℕ × K) : StrongDual ℂ E := P i.1 i.2 - L i.2
  have hR (f : E) : ∃ C : ℝ, ∀ i, ‖R i f‖ ≤ C := by
    let q (n : ℕ) := sSup ((fun x ↦ ‖P n x f - L x f‖) '' K)
    have hL : ContinuousOn (fun x ↦ L x f) K :=
      (hlim f).continuousOn (.of_forall fun n ↦ hP n f)
    have hq (n : ℕ) : BddAbove ((fun x ↦ ‖P n x f - L x f‖) '' K) :=
      (hK.image_of_continuousOn ((hP n f).sub hL).norm).bddAbove
    have hlimq : Tendsto q atTop (𝓝 0) := by
      refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hlim f) (ε / 2) (half_pos hε)] with n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg]
      · exact (Real.sSup_le (forall_mem_image.mpr fun x hx ↦ by
          simpa only [dist_comm, dist_eq_norm] using (hn x hx).le) (half_pos hε).le).trans_lt
          (half_lt_self hε)
      · exact Real.sSup_nonneg (forall_mem_image.mpr fun _ _ ↦ norm_nonneg _)
    obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto q hlimq).bddAbove
    exact ⟨C, fun ⟨n, x⟩ ↦ (le_csSup (hq n) (mem_image_of_mem _ x.2)).trans
      (hC (mem_range_self n))⟩
  obtain ⟨p, hp, hdom⟩ := exists_continuous_seminorm_domination R hR
  unfold TendstoUniformlyOn
  rw [uniformity_eq_comap_nhds_zero]
  intro U hU
  obtain ⟨V, hV, hVU⟩ := mem_comap.mp hU
  obtain ⟨⟨D, ε⟩, ⟨hD, hε⟩, hDV⟩ :=
    (ContinuousLinearMap.hasBasis_nhds_zero_of_basis (σ := RingHom.id ℂ)
      (Metric.nhds_basis_ball (x := (0 : ℂ)))).mem_iff.mp hV
  let balls (x : E) := {y : E | p (y - x) < ε / 2}
  obtain ⟨A, hA⟩ := (hcompact D hD).elim_finite_subcover balls
    (fun x ↦ isOpen_lt (hp.comp (continuous_id.sub continuous_const)) continuous_const)
    (fun y _ ↦ mem_iUnion.mpr ⟨y, by simpa [balls] using half_pos hε⟩)
  have hsmall (x : E) : ∀ᶠ n in atTop, ∀ g ∈ K, ‖(P n g - L g) x‖ < ε / 2 := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hlim x) (ε / 2) (half_pos hε)] with n hn g hg
    simpa only [sub_apply, dist_eq_norm, norm_sub_rev] using hn g hg
  filter_upwards [A.eventually_all.mpr fun x _ ↦ hsmall x] with n hn g hg
  apply hVU
  apply hDV
  intro f hf
  obtain ⟨x, hx⟩ := mem_iUnion.mp (hA (subset_closure hf))
  obtain ⟨hxA, hxf⟩ := mem_iUnion.mp hx
  rw [Metric.mem_ball, dist_zero_right]
  change ‖R (n, ⟨g, hg⟩) f‖ < ε
  calc
    _ ≤ ‖R (n, ⟨g, hg⟩) (f - x)‖ + ‖R (n, ⟨g, hg⟩) x‖ := by
      simpa only [← map_add, sub_add_cancel] using
        (norm_add_le (R (n, ⟨g, hg⟩) (f - x)) (R (n, ⟨g, hg⟩) x))
    _ ≤ p (f - x) + ‖R (n, ⟨g, hg⟩) x‖ :=
      add_le_add (hdom (n, ⟨g, hg⟩) (f - x)) le_rfl
    _ < ε := by
      have hx' : ‖R (n, ⟨g, hg⟩) x‖ < ε / 2 := hn x hxA g hg
      exact (add_lt_add (show p (f - x) < ε / 2 from hxf) hx').trans_le (by linarith)

/-- Pointwise inverse-square decay of continuous functionals yields an integrable bound on
each von Neumann bounded set of tests. -/
private theorem integrable_sSup_norm_of_pointwise_decay (L : ℝ → StrongDual ℂ E)
    (hc : ∀ f, Continuous (fun y ↦ L y f))
    (hdec : ∀ f, ∃ M T : ℝ, 0 ≤ M ∧ 1 ≤ T ∧ ∀ y, T ≤ |y| → ‖L y f‖ ≤ M / |y| ^ 2)
    (D : Set E) (hD : Bornology.IsVonNBounded ℂ D) :
    let p (y : ℝ) := sSup ((fun f ↦ ‖L y f‖) '' D)
    Integrable p ∧ ∀ y, 0 ≤ p y ∧ ∀ f ∈ D, ‖L y f‖ ≤ p y := by
  intro p
  let w (y : ℝ) := (1 + |y|) ^ 2
  have hw (y : ℝ) : 0 < w y := by dsimp [w]; positivity
  have hbound (f : E) : ∃ C : ℝ, ∀ y, ‖((w y : ℂ) • L y) f‖ ≤ C := by
    obtain ⟨M, T, hM, hT, ht⟩ := hdec f
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := -T) (b := T)).exists_bound_of_continuousOn
      ((continuous_const.add continuous_abs).pow 2 |>.mul (hc f).norm).continuousOn
    refine ⟨max C (4 * M), fun y ↦ ?_⟩
    rw [smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg (hw y).le]
    by_cases hy : T ≤ |y|
    · have hy' : 0 < |y| := zero_lt_one.trans_le (hT.trans hy)
      have hs : w y ≤ 4 * |y| ^ 2 := by
        dsimp [w]
        nlinarith [sq_nonneg (|y| - 1), hT.trans hy]
      refine (mul_le_mul hs (ht y hy) (norm_nonneg _) (by positivity)).trans ?_
      calc
        4 * |y| ^ 2 * (M / |y| ^ 2) = 4 * M := by field_simp
        _ ≤ _ := le_max_right _ _
    · have h := hC y (abs_le.mp (le_of_not_ge hy))
      exact (le_abs_self (w y * ‖L y f‖)).trans ((by simpa [w, Real.norm_eq_abs] using h :
        |w y * ‖L y f‖| ≤ C).trans (le_max_left _ _))
  obtain ⟨q, hq, hdom⟩ := exists_continuous_seminorm_domination
    (fun y ↦ (w y : ℂ) • L y) hbound
  obtain ⟨C, hC, hDq⟩ := (PolynormableSpace.withSeminorms ℂ E).isVonNBounded_iff_seminorm_bounded.mp
    hD ⟨q, hq⟩
  have hle (y : ℝ) (f : E) (hf : f ∈ D) : ‖L y f‖ ≤ C / w y := by
    rw [le_div_iff₀ (hw y), mul_comm]
    have h := hdom y f
    rw [smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg (hw y).le] at h
    exact h.trans (hDq f hf).le
  have hbdd (y : ℝ) : BddAbove ((fun f ↦ ‖L y f‖) '' D) :=
    ⟨C / w y, forall_mem_image.mpr fun f hf ↦ hle y f hf⟩
  have hp0 (y : ℝ) : 0 ≤ p y := Real.sSup_nonneg (forall_mem_image.mpr fun _ _ ↦ norm_nonneg _)
  have hpmeas : Measurable p := by
    have hrange (y : ℝ) : (range fun f : D ↦ ‖L y f‖) = (fun f ↦ ‖L y f‖) '' D := by
      change range ((fun f ↦ ‖L y f‖) ∘ (Subtype.val : D → E)) = _
      rw [range_comp, Subtype.range_coe]
    have heq : p = fun y ↦ ⨆ f : D, ‖L y f‖ := by
      funext y
      change sSup _ = sSup _
      rw [hrange]
    rw [heq]
    exact (lowerSemicontinuous_ciSup (f := fun f : D ↦ fun y ↦ ‖L y f‖)
      (fun y ↦ (hrange y).symm ▸ hbdd y)
      (fun f ↦ (hc f).norm.lowerSemicontinuous)).measurable
  have hi : Integrable (fun y ↦ C / w y) := by
    refine ((integrable_one_add_norm (E := ℝ) (r := 2) (by simp)).const_mul C).congr
      (.of_forall fun y ↦ ?_)
    dsimp [w]
    rw [Real.rpow_neg (by positivity), Real.rpow_two, div_eq_mul_inv]
  refine ⟨hi.mono' hpmeas.aestronglyMeasurable (.of_forall fun y ↦ ?_), fun y ↦
    ⟨hp0 y, fun f hf ↦ le_csSup (hbdd y) (mem_image_of_mem _ hf)⟩⟩
  rw [Real.norm_of_nonneg (hp0 y)]
  exact Real.sSup_le (forall_mem_image.mpr fun f hf ↦ hle y f hf) (div_nonneg hC.le (hw y).le)

end

/-- Paper: Theorem 8.1.2.3, p. 396.
The finite sums of full principal parts over distinct poles converge in the strong dual,
uniformly on compact sets of ideles, along one sequence of heights for all tests.
The remainder bounds on pp. 402–405 use the regular line just to the left of the cutoff. -/
theorem sLocalHomogeneousAdelicTheta_asymptotic_strongDual (χ : PontryaginDual Jₛ) (A : ℝ) (hA : 0 < A) :
    let Z (f : ℬₛ) (s : ℂ) := sLocalIdelicZFunction f (chart(χ) s)
    let M (a : ℂ) := (-(orderₛ(χ, a)).untop₀).toNat
    let r (g : Jₛ) : ℝ := (mₛ g).val
    let ω := χ.comp (⟨(mₛ).ker.subtype, continuous_subtype_val⟩ : (mₛ).ker →ₜ* Jₛ)
    let θ := sLocalHomogeneousAdelicTheta F S ω
    let lineBound (f : ℬₛ) (b : ℝ) := (∫ y : ℝ, ‖Z f (line(-b, y))‖) / (2 * Real.pi)
    let remainder (f : ℬₛ) (g : Jₛ) (b : ℝ) := star (χ g : ℂ) / (2 * Real.pi * Complex.I) *
      verticalLineIntegral (fun z ↦ (r g : ℂ) ^ (-z) * Z f z) (-b)
    ∃ B > A, (∀ a : ℂ, a.re ∈ Ico (-B) (-A) → 0 ≤ orderₛ(χ, a)) ∧
      ∃ (T : ℤ → ℝ) (P : ℕ → Jₛ → StrongDual ℂ ℬₛ) (L : Jₛ → StrongDual ℂ ℬₛ),
        StrictMono T ∧ (∀ k, 0 ≤ k → 0 < T k) ∧ (∀ k, k < 0 → T k < 0) ∧
        Tendsto T atBot atBot ∧ Tendsto T atTop atTop ∧
        Asymptotics.IsBigO (comap (abs : ℤ → ℤ) atTop) T (fun k : ℤ ↦ 1 + |(k : ℝ)|) ∧
        (∀ k (a : ℂ), a.im = T k → a.re ∈ Icc (-B) 1 → 0 ≤ orderₛ(χ, a)) ∧
        (∃ d > (0 : ℝ), ∀ k (σ : ℝ), σ ∈ Icc (-B) 1 →
          d ≤ ‖∏ v : S, (finiteLocalEulerFactor v.val
            (sLocalFiniteRestriction v (chart(χ) (line(σ, T k)))))⁻¹‖) ∧
        (∀ n g f, P n g f = star (χ g : ℂ) *
          ∑ a ∈ (finite_sLocalThetaExpansionPoles χ A (T (-(n : ℤ))) (T n)).toFinset,
            (r g : ℂ) ^ (-a) * ∑ j ∈ Finset.range (M a),
              sLocalZLaurentCoeff f (chart(χ) a) (-(j : ℤ) - 1) *
                ((-Real.log (r g) : ℝ) : ℂ) ^ j / j.factorial) ∧
        (∀ K : Set Jₛ, IsCompact K → TendstoUniformlyOn P L atTop K) ∧
        (∀ f, Complex.VerticalIntegrable (Z f) (-B) ∧
          (∀ g, θ f g - L g f = remainder f g B) ∧
          ∀ g, r g ≤ 1 → ‖θ f g - L g f‖ ≤ r g ^ B * lineBound f B) ∧
        (∀ f, (∀ a : ℂ, a.re = -A → 0 ≤ meromorphicOrderAt (Z f) a) →
          Complex.VerticalIntegrable (Z f) (-A) ∧ (∀ g, θ f g - L g f = remainder f g A) ∧
          ∀ g, r g ≤ 1 → ‖θ f g - L g f‖ ≤ r g ^ A * lineBound f A) ∧
        (∀ D : Set ℬₛ, Bornology.IsVonNBounded ℂ D →
          let p (y : ℝ) := sSup ((fun f ↦ ‖Z f (line(-B, y))‖) '' D)
          Integrable p ∧ ∃ C ≥ (0 : ℝ), ∀ g, r g ≤ 1 →
            let bound := r g ^ B / (2 * Real.pi) * ∫ y : ℝ, p y
            (∀ f ∈ D, ‖θ f g - L g f‖ ≤ bound) ∧ bound ≤ C * r g ^ A) := by
  classical
  intro Z M r ω θ lineBound remainder
  obtain ⟨B, η, hη, c, T, hAB, hc, hχ, hgap, hmono, hbot, htop, hpos, hneg, hgrowth,
    hbound, hreg⟩ := exists_heights_sLocal_asymptotic_with_growth χ A hA
  let E := ℬₛ
  let : BarrelledSpace ℂ E := (sAdeleSchwartz_montel F S).1
  let : MontelSpace ℂ E := (sAdeleSchwartz_montel F S).2
  let : PolynormableSpace ℂ E := (sAdeleSchwartz_nuclear.{_, 0} F S).2.1
  let : T2Space E := (sAdeleSchwartz_nuclear.{_, 0} F S).1
  let : CompleteSpace (StrongDual ℂ E) := sAdeleSchwartz_strongDual_complete F S
  let : PolynormableSpace ℂ (StrongDual ℂ E) := (sAdeleSchwartz_strongDual_nuclear.{_, 0} F S).2.1
  let : @QuasiCompleteSpace ℂ (StrongDual ℂ E) _
      (IsTopologicalAddGroup.rightUniformSpace _) _ _ := by
    rw [IsUniformAddGroup.rightUniformSpace_eq]
    infer_instance
  obtain ⟨D, hD, hval⟩ := sLocalZ_distribution χ
  choose C hC using fun a ↦ (hD.existsUnique_laurentSeries isOpen_univ (mem_univ a)).exists
  have hcoeff (a : ℂ) (m : ℤ) (f : E) :
      C a m f = sLocalZLaurentCoeff f (chart(χ) a) m :=
    sLocalZ_distribution_coeff χ (fun z hz ↦ hval z (not_lt.mpr hz)) (hC a) f m
  let poles (n : ℕ) := (finite_sLocalThetaExpansionPoles χ A (T (-(n : ℤ))) (T n)).toFinset
  let P (n : ℕ) (g : Jₛ) : StrongDual ℂ E := star (χ g : ℂ) •
    ∑ a ∈ poles n, (r g : ℂ) ^ (-a) • ∑ j ∈ Finset.range (M a),
      (((-Real.log (r g) : ℝ) : ℂ) ^ j / j.factorial) • C a (-(j : ℤ) - 1)
  have hP (n : ℕ) (g : Jₛ) (f : E) : P n g f = star (χ g : ℂ) *
      ∑ a ∈ poles n, (r g : ℂ) ^ (-a) * ∑ j ∈ Finset.range (M a),
        sLocalZLaurentCoeff f (chart(χ) a) (-(j : ℤ) - 1) *
          ((-Real.log (r g) : ℝ) : ℂ) ^ j / j.factorial := by
    simp only [P, smul_apply, sum_apply, hcoeff, smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun a _ ↦ congrArg (fun b : ℂ ↦ (r g : ℂ) ^ (-a) * b) ?_
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hscalar (f : E) (K : Set Jₛ) (hK : IsCompact K) :
      TendstoUniformlyOn (fun n g ↦ P n g f) (fun g ↦ θ f g - remainder f g B) atTop K := by
    have h := (sLocalHomogeneousAdelicTheta_asymptotic_at_heights χ hA hAB η hη hχ hc
      hmono hbot htop hgap
      (fun k σ hσ ↦ hbound k σ ⟨hσ.1, hσ.2.trans (by norm_num)⟩)
      (fun k σ hσ ↦ hreg k σ ⟨hσ.1, hσ.2.trans (by norm_num)⟩) f).1 K hK
    refine h.congr (.of_forall fun n g _ ↦ ?_)
    simp only [hP, r, poles]
    congr 1
    refine Finset.sum_congr rfl fun a ha ↦ congrArg (fun b : ℂ ↦ (r g : ℂ) ^ (-a) * b) ?_
    have hpole := ((finite_sLocalThetaExpansionPoles χ A (T (-(n : ℤ))) (T n)).mem_toFinset.mp ha).2.2
    have hle : sLocalPolarMultiplicity f (chart(χ) a) ≤ M a :=
      (isGreatest_sLocalPolarMultiplicity χ a hpole).2 (mem_range_self f)
    apply Finset.sum_subset (Finset.range_mono hle)
    intro j _ hj
    rw [Finset.mem_range, not_lt] at hj
    rw [sLocalZLaurentCoeff_eq_zero_below_pole f _ _ (by omega), zero_mul, zero_div]
  let L (g : Jₛ) : StrongDual ℂ E :=
    continuousLinearMapOfTendsto (fun n ↦ P n g) (f := fun f ↦ θ f g - remainder f g B)
      (tendsto_pi_nhds.mpr fun f ↦ (hscalar f {g} isCompact_singleton).tendsto_at (mem_singleton g))
  have hL (g : Jₛ) (f : E) : L g f = θ f g - remainder f g B := rfl
  have hr (g : Jₛ) : 0 < r g := NNReal.coe_pos.mpr (Units.zero_lt (mₛ g))
  have hrcont : Continuous r := NNReal.continuous_coe.comp (Units.continuous_val.comp
    (isProperMap_sIdeleQuotientNorm F S).continuous)
  have hPcont (n : ℕ) (f : E) : Continuous (fun g ↦ P n g f) := by
    simp only [hP]
    apply (continuous_star.comp (continuous_subtype_val.comp χ.continuous)).mul
    refine continuous_finsetSum _ fun a _ ↦ ?_
    refine (((Complex.continuous_ofReal.comp hrcont).cpow continuous_const
      (fun g ↦ Or.inl (by simpa using hr g)))).mul ?_
    refine continuous_finsetSum _ fun j _ ↦ ?_
    have hlog : Continuous (fun g ↦ ((-Real.log (r g) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (hrcont.log (fun g ↦ (hr g).ne')).neg
    exact ((continuous_const.mul (hlog.pow j)).div_const _)
  have hregB (z : ℂ) (hz : z.re = -B) : 0 ≤ orderₛ(χ, z) :=
    hgap z ⟨hz.ge, hz.trans_lt (neg_lt_neg hAB)⟩
  have hregZ (f : E) (z : ℂ) (hz : 0 ≤ orderₛ(χ, z)) : 0 ≤ meromorphicOrderAt (Z f) z :=
    (le_min le_rfl hz).trans (sLocalIdelicZFunction_poles f χ z)
  have hdiff (f : E) (g : Jₛ) : θ f g - L g f = remainder f g B := by rw [hL, sub_sub_cancel]
  refine ⟨B, hAB, hgap, T, P, L, hmono, hpos, hneg, hbot, htop, hgrowth, ?_, ?_, hP, ?_, ?_, ?_, ?_⟩
  · intro k a him hre
    have ha : a = line(a.re, T k) := by rw [← him]; exact (Complex.re_add_im a).symm
    rw [ha]
    exact hreg k a.re hre
  · refine ⟨c, hc, fun k σ hσ ↦ ?_⟩
    simp only [sLocalEulerFactors_eq χ η hη hχ]
    have hb := hbound k σ hσ
    rwa [reciprocalPartialHeckeEulerProduct, ← Finset.prod_coe_sort] at hb
  · intro K hK
    exact strongDual_tendstoUniformlyOn_of_eval P L hK (fun n f ↦ (hPcont n f).continuousOn)
      (fun f ↦ by simpa only [hL] using hscalar f K hK)
      (fun D hD ↦ MontelSpace.isCompact_of_isClosed_of_isVonNBounded ℂ isClosed_closure hD.closure)
  · intro f
    refine ⟨sLocalZ_negative_trace_integrable χ η hη hχ f (hA.trans hAB)
      (fun z hz ↦ hregZ f z (hregB z hz)), hdiff f, fun g _ ↦ ?_⟩
    rw [hdiff]
    simpa only [r, lineBound, remainder, Complex.ofReal_neg] using norm_verticalRemainder_le χ g (Z f) B
  · intro f hregA
    have hstrip (z : ℂ) (hz : z.re ∈ Icc (-B) (-A)) : 0 ≤ meromorphicOrderAt (Z f) z := by
      rcases hz.2.eq_or_lt with heq | hlt
      · exact hregA z heq
      · exact hregZ f z (hgap z ⟨hz.1, hlt⟩)
    have he (g : Jₛ) : θ f g - L g f = remainder f g A := by
      rw [hdiff]
      exact congrArg (_ * ·) (sLocalZ_vertical_shift χ η hη hχ hA hAB f (hr g) hstrip).symm
    refine ⟨sLocalZ_negative_trace_integrable χ η hη hχ f hA hregA, he, fun g _ ↦ ?_⟩
    rw [he]
    simpa only [r, lineBound, remainder, Complex.ofReal_neg] using norm_verticalRemainder_le χ g (Z f) A
  · intro tests htests p
    let eval (y : ℝ) := D (line((-B : ℝ), y))
    have heval (y : ℝ) (f : E) : eval y f = Z f (line((-B : ℝ), y)) :=
      hval _ (not_lt.mpr (hregB _ (by simp))) f
    have hcont (f : E) : Continuous (fun y ↦ eval y f) := by
      simp only [heval]
      refine continuous_iff_continuousAt.mpr fun y ↦ ?_
      exact (sLocalZ_analytic_of_regular χ f (line((-B : ℝ), y)) (hregB _ (by simp))).continuousAt.comp
        (f := fun y : ℝ ↦ line((-B : ℝ), y)) (by fun_prop)
    have hdec (f : E) : ∃ M T : ℝ, 0 ≤ M ∧ 1 ≤ T ∧
        ∀ y, T ≤ |y| → ‖eval y f‖ ≤ M / |y| ^ 2 := by
      obtain ⟨M, T, hM, hT, h⟩ :=
        sLocalZ_decay_on_negative_strip χ η hη hχ (hA.trans hAB) le_rfl f
      exact ⟨M, T, hM, hT, fun y hy ↦ by
        simpa [heval] using h (line((-B : ℝ), y)) (by simp) (by simpa using hy)
          (hregZ f _ (hregB _ (by simp)))⟩
    obtain ⟨hp, hle⟩ := integrable_sSup_norm_of_pointwise_decay eval hcont hdec tests htests
    simp only [heval, Complex.ofReal_neg] at hp hle
    have hp' : Integrable p := hp
    have hint0 : (0 : ℝ) ≤ ∫ y : ℝ, p y := integral_nonneg (f := p) fun y ↦ (hle y).1
    let C : ℝ := (∫ y : ℝ, p y) / (2 * Real.pi)
    have hC : 0 ≤ C := div_nonneg hint0 (by positivity)
    refine ⟨hp', C, hC, fun g hg ↦ ⟨?_, ?_⟩⟩
    · intro f hf
      have hi := sLocalZ_negative_trace_integrable χ η hη hχ f (hA.trans hAB)
        (fun z hz ↦ hregZ f z (hregB z hz))
      have hle' : (∫ y : ℝ, ‖Z f (line((-B : ℝ), y))‖) ≤ ∫ y : ℝ, p y :=
        integral_mono hi.norm hp' fun y ↦ by simpa only [Complex.ofReal_neg] using (hle y).2 f hf
      rw [hdiff]
      calc
        ‖remainder f g B‖ ≤ r g ^ B * ((∫ y : ℝ, ‖Z f (line((-B : ℝ), y))‖) /
            (2 * Real.pi)) := by
          simpa only [r, remainder] using norm_verticalRemainder_le χ g (Z f) B
        _ ≤ r g ^ B * C := mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right hle' (by positivity)) (Real.rpow_nonneg (hr g).le _)
        _ = _ := by dsimp only [C]; ring
    · calc
        _ = C * r g ^ B := by dsimp only [C]; ring
        _ ≤ C * r g ^ A := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_ge (hr g) hg hAB.le) hC

/-- Paper: Theorem 8.1.2.3, p. 400.
At the trivial character, the number of infinite and finite places bounds the pole order
for every test. -/
theorem sLocalPolarMultiplicity_trivial_origin_le (f : ℬₛ) :
    sLocalPolarMultiplicity f 1 ≤ Fintype.card (InfinitePlace F) + S.card := by
  classical
  let χ : PontryaginDual Jₛ := 1
  have hchart : chart(χ) 0 = (1 : QuasiCharacter Jₛ) := by
    ext1 g
    change (χ g : ℂ) * _ ^ (0 : ℂ) = 1
    simp [χ, PontryaginDual.one_apply, Circle.coe_one]
  have hZ : (fun z ↦ sLocalIdelicZFunction f (chart(χ) z)) = zetaGerm(f, (1 : QuasiCharacter Jₛ)) := by
    funext z
    have hc := sLocal_chart_twist χ 0 z
    rw [hchart, zero_add] at hc
    exact congrArg (sLocalIdelicZFunction f) hc.symm
  let arch := Finset.univ.filter fun w : InfinitePlace F ↦
    meromorphicOrderAt (fun z ↦ infiniteLocalTateFactor w (sLocalInfiniteRestriction w (chart(χ) z))) 0 < 0
  let fin := Finset.univ.filter fun v : S ↦
    meromorphicOrderAt (fun z ↦ finiteLocalTateFactor v.val (sLocalFiniteRestriction v (chart(χ) z))) 0 < 0
  let n := arch.card + fin.card
  have hn : n ≤ Fintype.card (InfinitePlace F) + S.card := by
    apply Nat.add_le_add (Finset.card_le_univ _)
    simpa only [Fintype.card_coe] using Finset.card_le_univ fin
  have hρ : orderₛ(χ, (0 : ℂ)) = ((-(n : ℤ) : ℤ) : WithTop ℤ) :=
    (sLocalRhoFactor_poles_iff_count χ 0).2.1 (by simp)
  have hord := sLocalIdelicZFunction_poles f χ 0
  rw [hZ, hρ, min_eq_right (by exact_mod_cast (show -(n : ℤ) ≤ 0 by omega))] at hord
  refine le_trans ?_ hn
  unfold sLocalPolarMultiplicity
  cases hk : meromorphicOrderAt (zetaGerm(f, (1 : QuasiCharacter Jₛ))) 0 with
  | top => simp
  | coe k =>
    rw [hk] at hord
    have h := WithTop.coe_le_coe.mp hord
    simp only [WithTop.untop₀_coe]
    have hh : -k ≤ (n : ℤ) := by omega
    simpa only [Int.toNat_natCast] using Int.toNat_le_toNat hh

/-- Paper: Theorem 8.1.2.3, p. 405.
The distribution-valued continuation agrees with the scalar zeta functions at regular
parameters. Each Laurent coefficient vanishes on the kernel of homogeneous theta and thus
descends continuously to the quotient (p. 404). A positively oriented contour isolating its
center recovers the coefficient as a Pettis integral in the strong dual. -/
theorem sLocalZLaurentCoeff_pettisIntegral (χ : PontryaginDual Jₛ) :
    let ω := χ.comp (⟨(mₛ).ker.subtype, continuous_subtype_val⟩ : (mₛ).ker →ₜ* Jₛ)
    let θ := sLocalHomogeneousAdelicTheta F S ω
    let poles := {a : ℂ | orderₛ(χ, a) < 0}
    ∃ Z : ℂ → StrongDual ℂ ℬₛ, IsVectorMeromorphicOn Z univ poles ∧
      (∀ a ∉ poles, ∀ f, Z a f = sLocalIdelicZFunction f (chart(χ) a)) ∧
      ∀ (a : ℂ) (m : ℤ), ∃ C : StrongDual ℂ ℬₛ,
        (∀ f, C f = sLocalZLaurentCoeff f (chart(χ) a) m) ∧
        θ.ker ≤ C.ker ∧
        ∀ γ : PositiveSimpleContour, a ∈ γ.interior → Disjoint γ.val.trace poles →
          γ.interior ∩ poles ⊆ {a} →
          HasPettisIntegral (.complex γ.val.measure)
            (fun z ↦ ((z - a) ^ (m + 1))⁻¹ • Z z) ((2 * (Real.pi : ℂ) * Complex.I) • C) := by
  classical
  intro ω θ poles
  let E := ℬₛ
  let D := StrongDual ℂ E
  let : CompleteSpace D := sAdeleSchwartz_strongDual_complete F S
  let : PolynormableSpace ℂ D := (sAdeleSchwartz_strongDual_nuclear.{_, 0} F S).2.1
  let : @QuasiCompleteSpace ℂ D _ (IsTopologicalAddGroup.rightUniformSpace _) _ _ := by
    rw [IsUniformAddGroup.rightUniformSpace_eq]
    infer_instance
  obtain ⟨Z, hZ, hval⟩ := sLocalZ_distribution χ
  have hpoles {z : ℂ} (hz : IsVectorPoleAt Z z) : z ∈ poles := by
    by_contra hz'
    obtain ⟨k, hk, b, hb, hne, -⟩ := hz
    let z' : (univ : Set ℂ) := ⟨z, mem_univ z⟩
    have h := hZ.coeff_of_regular isOpen_univ z' hz' k
    rw [hZ.coeff_toClass, vectorLaurentCoeff_eq hb, ite_eq_left hk] at h
    exact hne h
  refine ⟨Z, hZ, hval, fun a m ↦ ?_⟩
  let hseries := (hZ.existsUnique_laurentSeries isOpen_univ (mem_univ a)).exists
  let C := vectorLaurentCoeff hseries m
  have hC (f : E) : C f = sLocalZLaurentCoeff f (chart(χ) a) m :=
    sLocalZ_distribution_coeff χ (fun z hz ↦ hval z (not_lt.mpr hz)) hseries.choose_spec f m
  refine ⟨C, hC, fun f hf ↦ ?_, fun γ ha htrace hinside ↦ ?_⟩
  · change C f = 0
    rw [hC]
    have hfzero : θ f = 0 := LinearMap.mem_ker.mp hf
    let p := Units.map (adeleProjection F S).toMonoidHom
    have hp : Continuous p := (continuous_fst.prodMk (continuous_pi fun v : S ↦
      (RestrictedProduct.continuous_eval v.val).comp continuous_snd)).units_map _
    let τ : ℝ≥0ˣ →ₜ* (SAdeleRing F S)ˣ := ⟨p.comp (canonicalIdeleNormSection F),
      hp.comp (canonicalIdeleNormSection_continuous F)⟩
    have hτ : Function.RightInverse τ (sIdeleNorm F S) := thetaSection_rightInverse F S
    let Fz (z : ℂ) := sLocalIdelicZFunction f (chart(χ) z)
    have hzero (z : ℂ) (hz : 0 < z.re) : Fz z = 0 := by
      have hpos : ∃ (ψ : PontryaginDual Jₛ) (s : ℂ), 0 < s.re ∧ chart(χ) z = chart(ψ) s :=
        ⟨χ, z, hz, rfl⟩
      change sLocalIdelicZFunction f (chart(χ) z) = 0
      rw [sLocalIdelicZFunction_eq_integral f hpos, ← sLocalThetaMellinIntegral_eq_zeta f hpos,
        ← sLocalRadialMellinIntegral_eq_theta τ hτ f χ z hz]
      change (∫ t : ℝ≥0ˣ, θ f (QuotientGroup.mk (τ t)) *
        chart(χ) z (QuotientGroup.mk (τ t)) ∂positiveRealHaar) = 0
      simp [hfzero]
    have hmero : Meromorphic Fz := fun z ↦
      (sLocalIdelicZFunction_meromorphic f χ (mem_univ z)).meromorphicAt
    have hnear : ∀ᶠ z in 𝓝[≠] (1 : ℂ), 0 < z.re := nhdsWithin_le_nhds
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp))
    have hzero' : Fz =ᶠ[codiscrete ℂ] (0 : ℂ → ℂ) :=
      meromorphic_eq_of_germ hmero (fun z ↦ MeromorphicAt.const _ z) (hnear.mono hzero)
    have hshift : Tendsto (fun z : ℂ ↦ a + z) (𝓝[≠] 0) (𝓝[≠] a) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · simpa using ((by fun_prop : Continuous (fun z : ℂ ↦ a + z)).tendsto (0 : ℂ)).mono_left
          nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with z hz
        simpa using hz
    rw [sLocalZLaurentCoeff, complexResidue_congr_nhdsNE (g₂ := fun _ ↦ 0) ?_]
    · exact complexResidue_eq_zero_of_analyticAt analyticAt_const
    · filter_upwards [hshift.eventually (hzero'.filter_mono (nhdsNE_le_codiscrete a))] with z hz
      rw [sLocal_chart_twist]
      change Fz (a + z) / _ = 0
      simp [show Fz (a + z) = 0 from hz]
  · have havoid (z : ℂ) (hz : z ∈ γ.val.trace) : ¬ IsVectorPoleAt Z z :=
      fun h ↦ Set.disjoint_left.mp htrace hz (hpoles h)
    have honly (z : ℂ) (hz : z ∈ γ.interior) (h : IsVectorPoleAt Z z) : z = a :=
      hinside ⟨hz, hpoles h⟩
    obtain ⟨G, hG, -, hint⟩ := hasPettisIntegral_laurentCoeff isOpen_univ isConnected_univ hZ γ
      (subset_univ _) (subset_univ _) ha havoid honly m
    let μ : PettisMeasure ℂ := .complex γ.val.measure
    let kernel (z : ℂ) := ((z - a) ^ (m + 1))⁻¹
    have htraceAE : ∀ᵐ z ∂μ.variation, z ∈ γ.val.trace :=
      ae_iff.mpr γ.val.variation_compl_trace
    have hAE : (fun z ↦ kernel z • G z) =ᵐ[μ.variation] fun z ↦ kernel z • Z z :=
      htraceAE.mono fun z hz ↦ congrArg (kernel z • ·) (hG ⟨mem_univ z, fun hp ↦
        Set.disjoint_left.mp htrace hz hp⟩)
    obtain ⟨hwi, heq⟩ := hint
    refine ⟨fun φ ↦ (hwi φ).congr (hAE.mono fun z hz ↦ congrArg φ hz), ?_⟩
    refine heq.trans (LinearMap.ext fun φ ↦ ?_)
    exact VectorMeasure.integral_congr_ae (hAE.mono fun z hz ↦ congrArg φ hz)

-- The translation law for principal-part coefficients cited on p. 399 is in §8.2.1.
-- TODO(later): the support statement on p. 400 uses the p-primary quotient of §9.1.2.

end Expansion

end SLocal

/-- Paper: Remark 8.1.2.4, p. 397.
For trivial S-class group a unitary character of the S-idele quotient has a unique
unitary extension to the idele classes unramified outside S. -/
theorem existsUnique_unramifiedOutside_extension_of_trivialPic (S : Finset Primes)
    (_hPic : Subsingleton (CommRing.Pic ((S : Set Primes).integer F)))
    (χ : PontryaginDual (SIdeleQuotient F S)) :
    ∃! η : PontryaginDual C𝔽, ∃ hη : ideleClassNormTwist η 0 ∈ unramifiedOutside F S,
      sIdeleRestriction F S ⟨ideleClassNormTwist η 0, hη⟩ =
        (⟨Circle.coeHom, continuous_subtype_val⟩ : Circle →ₜ* ℂ).comp χ := by
  classical
  let : Subsingleton (CommRing.Pic ((S : Set Primes).integer F)) := _hPic
  obtain ⟨e, he, -⟩ := sIdeleClassGroup_equiv_of_classNumberOne F S
  obtain ⟨η, hη, hr, -⟩ := sLocal_character_extension χ
  let base := (⟨Circle.coeHom, continuous_subtype_val⟩ : Circle →ₜ* ℂ).comp χ
  have hbase : sIdeleRestriction F S ⟨ideleClassNormTwist η 0, hη⟩ = base := by
    refine hr.trans (ContinuousMonoidHom.ext fun g ↦ ?_)
    change (χ g : ℂ) * _ ^ (0 : ℂ) = (χ g : ℂ)
    rw [Complex.cpow_zero, mul_one]
  refine ⟨η, ⟨hη, hbase⟩, fun ψ ⟨hψ, hrψ⟩ ↦ ?_⟩
  let c := ideleClassNormTwist ψ 0
  let d := ideleClassNormTwist η 0
  have hagree (g : (SAdeleRing F S)ˣ) :
      c (QuotientGroup.mk (sIdeleInsertion F S g)) =
        d (QuotientGroup.mk (sIdeleInsertion F S g)) := by
    have h := DFunLike.congr_fun (hrψ.trans hbase.symm) (QuotientGroup.mk g)
    rwa [sIdeleRestriction_mk, sIdeleRestriction_mk] at h
  have hinfinite (w : InfinitePlace F) : infinitePlaceRestriction F w c = infinitePlaceRestriction F w d := by
    ext1 u
    change c (QuotientGroup.mk (IdeleGroup.ofCompletion (𝓞 F) F w u)) =
      d (QuotientGroup.mk (IdeleGroup.ofCompletion (𝓞 F) F w u))
    rw [← sIdeleInsertion_infiniteUnit (S := S) w u]
    exact hagree _
  have hfin (v : S) : finitePlaceRestriction F v.val c = finitePlaceRestriction F v.val d := by
    ext1 u
    change c (QuotientGroup.mk (IdeleGroup.ofAdicCompletion (𝓞 F) F v.val u)) =
      d (QuotientGroup.mk (IdeleGroup.ofAdicCompletion (𝓞 F) F v.val u))
    rw [← sIdeleInsertion_finiteUnit v u]
    exact hagree _
  have hzero (ϕ : PontryaginDual C𝔽) (x : C𝔽) : ideleClassNormTwist ϕ 0 x = (ϕ x : ℂ) := by
    change (ϕ x : ℂ) * _ ^ (0 : ℂ) = (ϕ x : ℂ)
    rw [Complex.cpow_zero, mul_one]
  ext1 x
  apply Circle.ext
  rw [← hzero ψ x, ← hzero η x]
  obtain ⟨y, rfl⟩ := e.surjective x
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
  rw [he g]
  let G := Units.map (integralAdelesOutside F S).subtype.toMonoidHom g
  change c (QuotientGroup.mk G) = d (QuotientGroup.mk G)
  rw [(heckeCharacter_eq_prod_restrictions F c G).2, (heckeCharacter_eq_prod_restrictions F d G).2]
  simp_rw [hinfinite]
  congr 1
  apply congrArg (fun f : Primes → ℂ ↦ ∏ᶠ v, f v)
  funext v
  by_cases hv : v ∈ S
  · rw [hfin ⟨v, hv⟩]
  · let ev := ((RestrictedProduct.evalRingHom (fun w : Primes ↦ w.adicCompletion F) v).comp
        (RingHom.snd _ _)).comp (integralAdelesOutside F S).subtype
    let ev₀ : integralAdelesOutside F S →+* v.adicCompletionIntegers F :=
      ev.codRestrict _ fun a ↦ by
        have hm := a.property
        simp only [integralAdelesOutside, Subring.mem_iInf] at hm
        exact hm v hv
    let u := Units.map ev₀.toMonoidHom g
    change finitePlaceRestriction F v c (Units.map (v.adicCompletionIntegers F).subtype.toMonoidHom u) =
      finitePlaceRestriction F v d (Units.map (v.adicCompletionIntegers F).subtype.toMonoidHom u)
    exact ((mem_unramifiedOutside_iff F S c).mp hψ v hv u).trans
      ((mem_unramifiedOutside_iff F S d).mp hη v hv u).symm

/-- The reciprocal of `1 - b exp(-L z)`, with `exp(-L) ≠ 1`, is meromorphic with a nonpositive
integer order, which is negative exactly at the zeros of `1 - b exp(-L z)`. -/
private theorem finiteHeckeEulerFactor_poles_iff_exp
    (b L : ℂ) (hL : Complex.exp (-L) ≠ 1) (s : ℂ) :
    MeromorphicAt (fun z ↦ (1 - b * Complex.exp (-(L * z)))⁻¹) s ∧ ∃ k : ℤ, k ≤ 0 ∧
      meromorphicOrderAt (fun z ↦ (1 - b * Complex.exp (-(L * z)))⁻¹) s = k ∧
      (k < 0 ↔ 1 - b * Complex.exp (-(L * s)) = 0) := by
  let g : ℂ → ℂ := fun z ↦ 1 - b * Complex.exp (-(L * z))
  have hg : ∀ z, AnalyticAt ℂ g z := fun z ↦ by fun_prop
  have hne : analyticOrderAt g s ≠ ⊤ := by
    intro htop
    have h0 := (AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero s hg).mp htop
    have e0 := congrFun h0 0
    have e1 := congrFun h0 1
    simp only [g, Pi.zero_apply, mul_zero, neg_zero, Complex.exp_zero, mul_one,
      sub_eq_zero] at e0 e1
    subst e0
    exact hL (by simpa using e1.symm)
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hne
  refine ⟨(hg s).meromorphicAt.inv, -(k : ℤ), by omega, ?_, ?_⟩
  · change meromorphicOrderAt g⁻¹ s = _
    rw [meromorphicOrderAt_inv, (hg s).meromorphicOrderAt_eq, ← hk]
    simp
  · have : (-(k : ℤ) < 0) ↔ analyticOrderAt g s ≠ 0 := by
      rw [← hk]; simp; omega
    rw [this, analyticOrderAt_ne_zero]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hg s, h⟩⟩

/-- Every finite Hecke Euler factor is meromorphic with a nonpositive integer order, negative
exactly at the zeros of the Euler polynomial at an unramified place. -/
private theorem finiteHeckeEulerFactor_poles_iff_order
    (χ : PontryaginDual C𝔽) (v : Primes) (s : ℂ) :
    MeromorphicAt (finiteHeckeEulerFactor χ v) s ∧ ∃ k : ℤ, k ≤ 0 ∧
      meromorphicOrderAt (finiteHeckeEulerFactor χ v) s = k ∧
      (k < 0 ↔ (ideleClassNormTwist χ 0).IsUnramifiedAt v ∧
        1 - (ideleClassNormTwist χ 0).localValue v * (v.asIdeal.absNorm : ℂ) ^ (-s) = 0) := by
  classical
  by_cases hv : (ideleClassNormTwist χ 0).IsUnramifiedAt v
  · have hN0 : (v.asIdeal.absNorm : ℂ) ≠ 0 := by
      exact_mod_cast (zero_lt_one.trans (HeightOneSpectrum.one_lt_absNorm v)).ne'
    let L := Complex.log (v.asIdeal.absNorm : ℂ)
    have hpow (z : ℂ) : (v.asIdeal.absNorm : ℂ) ^ (-z) = Complex.exp (-(L * z)) := by
      rw [Complex.cpow_def_of_ne_zero hN0]
      congr 1
      ring
    have hL : Complex.exp (-L) ≠ 1 := by
      rw [Complex.exp_neg, Complex.exp_log hN0]
      intro h
      have := inv_eq_one.mp h
      have h2 := HeightOneSpectrum.one_lt_absNorm v
      have : (v.asIdeal.absNorm : ℕ) = 1 := by exact_mod_cast this
      omega
    have hfun : finiteHeckeEulerFactor χ v = fun z ↦
        (1 - (ideleClassNormTwist χ 0).localValue v * Complex.exp (-(L * z)))⁻¹ := by
      funext z
      rw [finiteHeckeEulerFactor, ite_eq_left hv, hpow]
    obtain ⟨hm, k, hk, ho, hiff⟩ :=
      finiteHeckeEulerFactor_poles_iff_exp ((ideleClassNormTwist χ 0).localValue v) L hL s
    rw [hfun]
    exact ⟨hm, k, hk, ho, by rw [hiff, hpow]; simp [hv]⟩
  · have hfun : finiteHeckeEulerFactor χ v = fun _ ↦ 1 := by
      funext z
      rw [finiteHeckeEulerFactor, ite_eq_right hv]
    rw [hfun]
    refine ⟨MeromorphicAt.const _ _, 0, le_rfl, ?_, by simp [hv]⟩
    rw [meromorphicOrderAt_const]
    simp

/-- Paper: Remark 8.1.2.4, p. 397.
At an unramified finite place the poles of the Hecke Euler factor are equally spaced on
the imaginary axis. The phase is specified by the value at a local uniformizer. -/
theorem finiteHeckeEulerFactor_poles_iff (χ : PontryaginDual C𝔽) (v : Primes)
    (_hv : (ideleClassNormTwist χ 0).IsUnramifiedAt v) (t : ℝ)
    (_ht : (ideleClassNormTwist χ 0).localValue v =
      (v.asIdeal.absNorm : ℂ) ^ (-(t : ℂ) * Complex.I)) (s : ℂ) :
    meromorphicOrderAt (finiteHeckeEulerFactor χ v) s < 0 ↔
      ∃ m : ℤ, s = (((m : ℝ) * (2 * Real.pi / Real.log (v.asIdeal.absNorm : ℝ)) - t : ℝ) : ℂ) *
        Complex.I := by
  obtain ⟨-, k, -, ho, hiff⟩ := finiteHeckeEulerFactor_poles_iff_order χ v s
  have hq : 1 < (v.asIdeal.absNorm : ℝ) := by exact_mod_cast HeightOneSpectrum.one_lt_absNorm v
  have hℓ : 0 < Real.log (v.asIdeal.absNorm : ℝ) := Real.log_pos hq
  have hN0 : (v.asIdeal.absNorm : ℂ) ≠ 0 := by
    exact_mod_cast (zero_lt_one.trans (HeightOneSpectrum.one_lt_absNorm v)).ne'
  set ℓ := Real.log (v.asIdeal.absNorm : ℝ) with hℓdef
  have hlog : Complex.log (v.asIdeal.absNorm : ℂ) = (ℓ : ℂ) := by
    rw [hℓdef, Complex.natCast_log]
  rw [ho, show ((k : WithTop ℤ) < 0 ↔ k < 0) from by exact_mod_cast Iff.rfl, hiff, _ht,
    and_iff_right _hv, sub_eq_zero, ← Complex.cpow_add _ _ hN0, eq_comm,
    Complex.cpow_def_of_ne_zero hN0, hlog, Complex.exp_eq_one_iff]
  have hℓ0 : (ℓ : ℂ) ≠ 0 := by exact_mod_cast hℓ.ne'
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨-n, ?_⟩
    push_cast
    field_simp
    linear_combination -hn
  · rintro ⟨m, hm⟩
    refine ⟨-m, ?_⟩
    rw [hm]
    push_cast
    field_simp
    ring

open Classical in
/-- Inverting the reciprocal Euler polynomial changes its zero count into the
signed meromorphic order of the finite product. -/
private theorem meromorphicOrderAt_finiteHeckeEulerProduct (χ : PontryaginDual C𝔽)
    (U : Finset Primes) (s : ℂ) :
    meromorphicOrderAt (fun z ↦ ∏ v ∈ U, finiteHeckeEulerFactor χ v z) s =
      -(((U.filter fun v ↦ (ideleClassNormTwist χ 0).IsUnramifiedAt v ∧
        (ideleClassNormTwist χ 0).localValue v * (v.asIdeal.absNorm : ℂ) ^ (-s) = 1).card : ℤ) :
          WithTop ℤ) := by
  let R := reciprocalPartialHeckeEulerProduct χ U
  have hfactor (v : Primes) : Differentiable ℂ (fun z ↦ (finiteHeckeEulerFactor χ v z)⁻¹) := by
    unfold finiteHeckeEulerFactor
    split_ifs
    · simp only [inv_inv]
      have hq : (v.asIdeal.absNorm : ℂ) ≠ 0 := by
        exact_mod_cast (zero_lt_one.trans (HeightOneSpectrum.one_lt_absNorm v)).ne'
      exact (differentiable_const _).sub ((differentiable_const _).mul
        (differentiable_neg.const_cpow (Or.inl hq)))
    · simp only [inv_one]
      exact differentiable_const _
  have hR : Differentiable ℂ R := Differentiable.fun_finsetProd fun v _ ↦ hfactor v
  have hinv : (fun z ↦ ∏ v ∈ U, finiteHeckeEulerFactor χ v z) = R⁻¹ := by
    funext z
    simp only [R, Pi.inv_apply, reciprocalPartialHeckeEulerProduct, Finset.prod_inv_distrib, inv_inv]
  rw [hinv, meromorphicOrderAt_inv, (hR.analyticAt s).meromorphicOrderAt_eq,
    reciprocalPartialHeckeEulerProduct_orderAt]
  simp

/-- Paper: Remark 8.1.2.4, p. 397.
Every pole of a finite local Euler factor is simple. -/
theorem finiteHeckeEulerFactor_orderAt_pole (χ : PontryaginDual C𝔽) (v : Primes) (s : ℂ)
    (hs : meromorphicOrderAt (finiteHeckeEulerFactor χ v) s < 0) :
    meromorphicOrderAt (finiteHeckeEulerFactor χ v) s = -1 := by
  classical
  have ho := meromorphicOrderAt_finiteHeckeEulerProduct χ {v} s
  let good (w : Primes) := (ideleClassNormTwist χ 0).IsUnramifiedAt w ∧
    (ideleClassNormTwist χ 0).localValue w * (w.asIdeal.absNorm : ℂ) ^ (-s) = 1
  have h : meromorphicOrderAt (finiteHeckeEulerFactor χ v) s =
      -(((({v} : Finset Primes).filter good).card : ℤ) : WithTop ℤ) := by
    simpa only [Finset.prod_singleton, good] using ho
  by_cases hv : good v
  · simpa [Finset.filter_singleton, hv] using h
  · have hz : meromorphicOrderAt (finiteHeckeEulerFactor χ v) s = 0 := by
      simpa [Finset.filter_singleton, hv] using h
    exact (hs.ne hz).elim

open Classical in
/-- Paper: Remark 8.1.2.4, p. 397.
At a rational prime with all places above it in `S`, the poles of the product are precisely
the poles of the individual local Euler factors at those places. -/
theorem finiteHeckeEulerProduct_poles_iff (χ : PontryaginDual C𝔽) (S : Finset Primes)
    (p : HeightOneSpectrum (𝓞 ℚ)) (_hsat : ∀ v : Primes, v.under (𝓞 ℚ) = p → v ∈ S)
    (s : ℂ) :
    let Sₚ := S.filter (fun v ↦ v.under (𝓞 ℚ) = p)
    meromorphicOrderAt (fun z ↦ ∏ v ∈ Sₚ, finiteHeckeEulerFactor χ v z) s < 0 ↔
      ∃ v ∈ Sₚ, meromorphicOrderAt (finiteHeckeEulerFactor χ v) s < 0 := by
  intro Sₚ
  choose hm k hk ho _ using fun v ↦ finiteHeckeEulerFactor_poles_iff_order χ v s
  have hfun : (fun z ↦ ∏ v ∈ Sₚ, finiteHeckeEulerFactor χ v z) =
      ∏ v ∈ Sₚ, finiteHeckeEulerFactor χ v := by
    funext z
    simp [Finset.prod_apply]
  rw [hfun, meromorphicOrderAt_prod (fun v _ ↦ hm v)]
  simp only [ho]
  norm_cast
  constructor
  · intro h
    by_contra hne
    push Not at hne
    have : ∑ v ∈ Sₚ, k v = 0 :=
      Finset.sum_eq_zero fun v hv ↦ le_antisymm (hk v) (hne v hv)
    omega
  · rintro ⟨v, hv, hlt⟩
    have h := Finset.single_le_sum (f := fun w ↦ -k w) (fun w _ ↦ neg_nonneg.mpr (hk w)) hv
    rw [Finset.sum_neg_distrib] at h
    omega

open Classical in
/-- Paper: Remark 8.1.2.4, p. 397.
At a saturated rational prime the pole multiplicity of the product counts the unramified
places over the prime whose factors have a pole at the given parameter. -/
theorem finiteHeckeEulerProduct_orderAt (χ : PontryaginDual C𝔽) (S : Finset Primes)
    (p : HeightOneSpectrum (𝓞 ℚ)) (_hsat : ∀ v : Primes, v.under (𝓞 ℚ) = p → v ∈ S)
    (s : ℂ) :
    let Sₚ := S.filter (fun v ↦ v.under (𝓞 ℚ) = p)
    meromorphicOrderAt (fun z ↦ ∏ v ∈ Sₚ, finiteHeckeEulerFactor χ v z) s =
      -(((Sₚ.filter fun v ↦ (ideleClassNormTwist χ 0).IsUnramifiedAt v ∧
        (ideleClassNormTwist χ 0).localValue v * (v.asIdeal.absNorm : ℂ) ^ (-s) = 1).card : ℤ) :
          WithTop ℤ) := by
  intro Sₚ
  exact meromorphicOrderAt_finiteHeckeEulerProduct χ Sₚ s

-- TODO(prerequisite): The induced Euler-factor identity in Remark 8.1.2.4 needs
-- global Weil groups and their induction and local L-factor constructions.

end RiemannMasullo
