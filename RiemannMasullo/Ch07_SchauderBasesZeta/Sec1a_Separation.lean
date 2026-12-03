module

public import RiemannMasullo.Ch07_SchauderBasesZeta.Sec1a
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import RiemannMasullo.Ch05_ThetaZSpaces.Sec3b
import RiemannMasullo.ForMathlib.NumberTheory.LinearFormsInLogarithms
import RiemannMasullo.ForMathlib.NumberTheory.NumberField.Completion.FinitePlace
import RiemannMasullo.ForMathlib.Analysis.Normed.Field.UnitCharacters

/-!
# Local phases and the Diophantine conditions of §7.1.2 (#7279)

Helpers for open problem #7279 (Theorem 7.1.2.3, pp. 317–323, ERRATA I210) that do not use the
declarations of `Sec1a_Isolated.lean`. Only the isolation files `Sec1a_Isolated.lean` and
`Sec3b_Isolated.lean` import this file, the latter for the link from cross-prime separation to the
open statement of #7336. Its declarations are in `namespace RiemannMasullo.Isolated` with the
isolated statements they serve.

* The field-free conditions: `TwoExponentialSeparation`, the open input
  `SLocalCrossPrimeOpenInput`, its `ℚ(i)` instance `GaussianCrossPrimeBound` in the
  integer-indexed form of ERRATA I210 (`gaussianCrossPrimeBound_iff`), the shift lemma and Baker
  for phases of finite order (`twoExponentialSeparation_of_pow_eq_one`).
* The determinant form for unimodular phases (`twoExponentialSeparation_iff_logDet`): the open
  input is a lower bound for the nonzero determinants `log p · ℓγ - log q · ℓβ`.
* The local phase `χ_v(π_v)` of a finite place (`sLocalUniformizerPhase`), the reciprocal finite
  Euler product `sLocalFiniteEulerClearing` and its form in the phases, the strip poles and
  residue terms of the expansion.
* Roots of unity after one common shift: when the norm-one part of `χ` has finite order, over
  `ℚ` for every unitary character (from the S-unit relation at the residue cardinalities), and
  over any `F` at the places that are alone above their rational prime (from the S-unit relation
  at that prime).
* The fibre relation at a rational prime whose whole fibre lies in `S` (`exists_fiberRelation`):
  the shifted phases over the fibre, with the ramification indices as exponents, multiply to a
  root of unity. With the fundamental identity in product form it gives the vacuous case of #7336
  in `Sec3b_Isolated.lean`.
* The contributing places of Lemma 7.1.2.2 (`sLocalPoleContributes`), cross-prime separation
  `SLocalCrossPrimeSeparation`, its Diophantine form
  `sLocalCrossPrimeSeparation_iff_twoExponential`, and the cases in which separation holds:
  phases that are roots of unity after one shift (`SLocalRootOfUnityPhases`, by Baker), with the
  finite-order and rational cases and the places alone above their rational prime as instances,
  one rational prime, and the open input for algebraic phases, which every character has when
  `F` has one archimedean place.
-/

@[expose] public noncomputable section

open Filter Function IsDedekindDomain MeasureTheory NumberField Set Topology
open scoped BigOperators NNReal Asymptotics

namespace RiemannMasullo.Isolated

set_option quotPrecheck false

/-! ## Field-free Diophantine conditions -/

/-- Reconstruction: The separation of the zero lattice of `1 - β p^{-s}` from the zeros of
`1 - γ q^{-s}`. At every zero `s` of the first exponential polynomial, the second one is zero or
at least an inverse polynomial in `‖s‖`. For unimodular `β, γ` and integers `1 < p, q` this is a
lower bound for an inhomogeneous linear form in `log p` and `log q`.
It is reconstructed from the obstruction recorded in ERRATA I210 (#7279). -/
def TwoExponentialSeparation (p q : ℕ) (β γ : ℂ) : Prop :=
  ∃ (c : ℝ) (d : ℕ), 0 < c ∧ ∀ s : ℂ, β * (p : ℂ) ^ (-s) = 1 →
    1 - γ * (q : ℂ) ^ (-s) ≠ 0 → c / (1 + ‖s‖) ^ d ≤ ‖1 - γ * (q : ℂ) ^ (-s)‖

/-- Reconstruction: The open Diophantine input of #7279 (ERRATA I210). For integers `1 < p, q`
and unimodular algebraic phases `β, γ`, the two exponential lattices are polynomially separated.
For roots of unity this is Baker's theorem (`twoExponentialSeparation_of_pow_eq_one`). In general,
after clearing denominators it is a lower bound for a linear form in products of two logarithms,
which no known theorem gives. It is stated here as a proposition, which asserts nothing. -/
def SLocalCrossPrimeOpenInput : Prop :=
  ∀ p q : ℕ, 1 < p → 1 < q → ∀ β γ : ℂ, ‖β‖ = 1 → ‖γ‖ = 1 →
    IsAlgebraic ℚ β → IsAlgebraic ℚ γ → TwoExponentialSeparation p q β γ

/-- Paper: Theorem 7.1.2.3, pp. 318, 322–323, and the Gaussian-field obstruction (ERRATA I210).
The phase `ξ = ((2 + i)/√5)^{-4}` of the place of `ℚ(i)` over `5` for the character with angular
component `(z/|z|)^4`, after the shift that makes the phase at the place over `3` trivial. -/
def gaussianCrossPrimePhase : ℂ := ((2 + Complex.I) / (Real.sqrt 5 : ℂ)) ^ (-4 : ℤ)

/-- Paper: Theorem 7.1.2.3, pp. 318, 322–323 (ERRATA I210).
The `ℚ(i)` instance of the open input: the residue norms are `9` (over `3`) and `5`, and the
phases are `1` and `gaussianCrossPrimePhase`. It asserts nothing.
Reconstruction: Taken from the ERRATA I210 row; `gaussianCrossPrimeBound_iff` gives the
integer-indexed form printed there. -/
def GaussianCrossPrimeBound : Prop :=
  TwoExponentialSeparation 9 5 1 gaussianCrossPrimePhase

/-- `(n : ℂ) ^ a * (n : ℂ) ^ b = (n : ℂ) ^ (a + b)` for a positive integer base. -/
private theorem natCast_cpow_mul_cpow {n : ℕ} (hn : 0 < n) (a b : ℂ) :
    (n : ℂ) ^ a * (n : ℂ) ^ b = (n : ℂ) ^ (a + b) :=
  (Complex.cpow_add a b (Nat.cast_ne_zero.mpr hn.ne')).symm

/-- `1 + ‖s + u‖ ≤ (1 + ‖u‖) (1 + ‖s‖)`. -/
private theorem one_add_norm_add_le (s u : ℂ) :
    1 + ‖s + u‖ ≤ (1 + ‖u‖) * (1 + ‖s‖) := by
  nlinarith [norm_add_le s u, norm_nonneg s, norm_nonneg u,
    mul_nonneg (norm_nonneg s) (norm_nonneg u)]

/-- One direction of `twoExponentialSeparation_shift`. -/
private theorem twoExponentialSeparation_shift_mp {p q : ℕ} (hp : 1 < p) (hq : 1 < q)
    {β γ : ℂ} (u : ℂ) (h : TwoExponentialSeparation p q β γ) :
    TwoExponentialSeparation p q (β * (p : ℂ) ^ (-u)) (γ * (q : ℂ) ^ (-u)) := by
  obtain ⟨c, d, hc, hb⟩ := h
  refine ⟨c / (1 + ‖u‖) ^ d, d, by positivity, fun s hs hne ↦ ?_⟩
  have hs' : β * (p : ℂ) ^ (-(s + u)) = 1 := by
    rw [neg_add, ← natCast_cpow_mul_cpow (by omega), ← hs]; ring
  have heq : γ * (q : ℂ) ^ (-u) * (q : ℂ) ^ (-s) = γ * (q : ℂ) ^ (-(s + u)) := by
    rw [neg_add, ← natCast_cpow_mul_cpow (by omega)]; ring
  rw [heq] at hne ⊢
  refine le_trans ?_ (hb (s + u) hs' hne)
  rw [div_div, ← mul_pow]
  gcongr
  linarith [one_add_norm_add_le s u]

/-- Shifting the exponent by a fixed `u` multiplies both phases by the matching powers and
does not change separation.
Reconstruction: A normalization lemma for `TwoExponentialSeparation` (#7279). -/
theorem twoExponentialSeparation_shift (p q : ℕ) (hp : 1 < p) (hq : 1 < q) (β γ u : ℂ) :
    TwoExponentialSeparation p q β γ ↔
      TwoExponentialSeparation p q (β * (p : ℂ) ^ (-u)) (γ * (q : ℂ) ^ (-u)) := by
  refine ⟨twoExponentialSeparation_shift_mp hp hq u, fun h ↦ ?_⟩
  have h' := twoExponentialSeparation_shift_mp hp hq (-u) h
  have hpu : (p : ℂ) ^ (-u) * (p : ℂ) ^ (-(-u)) = 1 := by
    rw [natCast_cpow_mul_cpow (by omega), neg_neg, neg_add_cancel, Complex.cpow_zero]
  have hqu : (q : ℂ) ^ (-u) * (q : ℂ) ^ (-(-u)) = 1 := by
    rw [natCast_cpow_mul_cpow (by omega), neg_neg, neg_add_cancel, Complex.cpow_zero]
  rwa [mul_assoc, hpu, mul_one, mul_assoc, hqu, mul_one] at h'

/-- `(n : ℂ) ^ (-s)` as an exponential. -/
theorem natCast_cpow_neg_eq_exp {n : ℕ} (hn : 0 < n) (s : ℂ) :
    (n : ℂ) ^ (-s) = Complex.exp (-(Real.log n : ℂ) * s) := by
  rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn.ne'), ← Complex.natCast_log]
  ring_nf

/-- Baker's theorem in the form needed for #7279: phases of finite order are polynomially
separated. It follows from `polynomial_bound_inv_one_sub_of_exp_eq_one` (Baker–Wüstholz, proved
in `ForMathlib`).
Reconstruction: The finite-order case of the obstruction of ERRATA I210. -/
theorem twoExponentialSeparation_of_pow_eq_one (p q : ℕ) (hp : 1 < p) (hq : 1 < q)
    {β γ : ℂ} {N : ℕ} (hN : 0 < N) (hβ : β ^ N = 1) (hγ : γ ^ N = 1) :
    TwoExponentialSeparation p q β γ := by
  obtain ⟨d, C, hC, hbound⟩ := polynomial_bound_inv_one_sub_of_exp_eq_one p q N hp hq hN
  refine ⟨1 / (C + 1), d, by positivity, fun s hs hne ↦ ?_⟩
  have h₁ : Complex.exp (N * (-(Real.log p : ℂ) * s)) = 1 := by
    rw [Complex.exp_nat_mul, ← natCast_cpow_neg_eq_exp (by omega)]
    have := congrArg (· ^ N) hs
    simpa only [mul_pow, hβ, one_mul, one_pow] using this
  have h₂ : (γ * (q : ℂ) ^ (-s)) ^ N = Complex.exp (N * (-(Real.log q : ℂ) * s)) := by
    rw [Complex.exp_nat_mul, ← natCast_cpow_neg_eq_exp (by omega), mul_pow, hγ, one_mul]
  have hb := hbound s _ h₁ h₂
  have hpos : 0 < ‖1 - γ * (q : ℂ) ^ (-s)‖ := norm_pos_iff.mpr hne
  have hw : 0 < (1 + ‖s‖) ^ d := by positivity
  rw [norm_inv] at hb
  have hlt : (‖1 - γ * (q : ℂ) ^ (-s)‖)⁻¹ < (C + 1) * (1 + ‖s‖) ^ d := by nlinarith
  rw [div_div, div_le_iff₀ (by positivity)]
  have := (inv_lt_iff_one_lt_mul₀ hpos).mp hlt
  nlinarith

/-- The modulus of `2 + i` is `√5`. -/
private theorem norm_two_add_I : ‖(2 : ℂ) + Complex.I‖ = Real.sqrt 5 := by
  rw [Complex.norm_def, Complex.normSq_apply]
  norm_num

/-- The Gaussian phase of ERRATA I210 is unimodular.
Reconstruction: Used to apply `SLocalCrossPrimeOpenInput` to the `ℚ(i)` instance. -/
theorem norm_gaussianCrossPrimePhase : ‖gaussianCrossPrimePhase‖ = 1 := by
  have h5 : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  rw [gaussianCrossPrimePhase, norm_zpow, norm_div, norm_two_add_I, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos h5, div_self h5.ne', one_zpow]

/-- The Gaussian phase of ERRATA I210 is algebraic.
Reconstruction: Used to apply `SLocalCrossPrimeOpenInput` to the `ℚ(i)` instance. -/
theorem isAlgebraic_gaussianCrossPrimePhase : IsAlgebraic ℚ gaussianCrossPrimePhase := by
  have hI : IsAlgebraic ℚ Complex.I := by
    refine ⟨Polynomial.X ^ 2 + 1, ?_, ?_⟩
    · intro h
      have := congrArg (Polynomial.eval 0) h
      simp at this
    · simp
  have h5 : IsAlgebraic ℚ ((Real.sqrt 5 : ℝ) : ℂ) := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.C 5, ?_, ?_⟩
    · intro h
      have := congrArg (Polynomial.eval 0) h
      simp at this
    · have : ((Real.sqrt 5 : ℝ) : ℂ) ^ 2 = 5 := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
      simp [this]
  have h2 : IsAlgebraic ℚ (2 : ℂ) := by
    simpa using isAlgebraic_algebraMap (R := ℚ) (A := ℂ) (2 : ℚ)
  have hz : IsAlgebraic ℚ ((2 + Complex.I) / (Real.sqrt 5 : ℂ)) :=
    (h2.add hI).mul h5.inv
  rw [gaussianCrossPrimePhase, show (-4 : ℤ) = -((4 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast]
  exact (hz.pow 4).inv

/-- The `ℚ(i)` instance of ERRATA I210 is an instance of the open input.
Reconstruction: Records that `GaussianCrossPrimeBound` is a special case of
`SLocalCrossPrimeOpenInput`. -/
theorem gaussianCrossPrimeBound_of_openInput (h : SLocalCrossPrimeOpenInput) :
    GaussianCrossPrimeBound :=
  h 9 5 (by norm_num) (by norm_num) 1 gaussianCrossPrimePhase norm_one
    norm_gaussianCrossPrimePhase isAlgebraic_one isAlgebraic_gaussianCrossPrimePhase

/-- `(n : ℂ) ^ (-s) = 1` exactly on the lattice `2π i ℤ / log n`. -/
private theorem natCast_cpow_neg_eq_one_iff {n : ℕ} (hn : 1 < n) (s : ℂ) :
    (n : ℂ) ^ (-s) = 1 ↔
      ∃ m : ℤ, s = ((2 * Real.pi * m / Real.log n : ℝ) : ℂ) * Complex.I := by
  have hlog : (Real.log n : ℂ) ≠ 0 := by
    exact_mod_cast (Real.log_pos (by exact_mod_cast hn)).ne'
  rw [natCast_cpow_neg_eq_exp (by omega), Complex.exp_eq_one_iff]
  simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_intCast]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨-k, ?_⟩
    rw [Int.cast_neg, eq_comm, div_mul_eq_mul_div, div_eq_iff hlog]
    linear_combination hk
  · rintro ⟨m, rfl⟩
    refine ⟨-m, ?_⟩
    rw [Int.cast_neg]
    field_simp

/-- Paper: Theorem 7.1.2.3, pp. 318, 322–323, and ERRATA I210. The integer-indexed form of the
`ℚ(i)` instance, as printed in the ERRATA row: `|1 - ξ e^{-2πim log 5/log 9}| ≥ c(1+|m|)^{-d}`
whenever the left side is not zero. -/
theorem gaussianCrossPrimeBound_iff : GaussianCrossPrimeBound ↔
    ∃ (c : ℝ) (d : ℕ), 0 < c ∧ ∀ m : ℤ,
      1 - gaussianCrossPrimePhase *
          Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (Real.log 5 / Real.log 9 : ℝ))) ≠ 0 →
        c / (1 + |(m : ℝ)|) ^ d ≤ ‖1 - gaussianCrossPrimePhase *
          Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (Real.log 5 / Real.log 9 : ℝ)))‖ := by
  set ξ := gaussianCrossPrimePhase
  have h9 : (0 : ℝ) < Real.log 9 := Real.log_pos (by norm_num)
  set κ : ℝ := 2 * Real.pi / Real.log 9 with hκdef
  have hκ : 0 < κ := by positivity
  let sOf (m : ℤ) : ℂ := ((2 * Real.pi * m / Real.log ((9 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I
  have hnorm (m : ℤ) : ‖sOf m‖ = κ * |(m : ℝ)| := by
    simp only [sOf, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), Nat.cast_ofNat,
      abs_of_pos h9, hκdef]
    ring
  have hfive (m : ℤ) : ((5 : ℕ) : ℂ) ^ (-sOf m) =
      Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (Real.log 5 / Real.log 9 : ℝ))) := by
    rw [natCast_cpow_neg_eq_exp (by norm_num)]
    congr 1
    simp only [sOf, Nat.cast_ofNat]
    push_cast
    ring
  have hzero (s : ℂ) : (1 : ℂ) * ((9 : ℕ) : ℂ) ^ (-s) = 1 ↔ ∃ m : ℤ, s = sOf m := by
    rw [one_mul]; exact natCast_cpow_neg_eq_one_iff (by norm_num) s
  constructor
  · rintro ⟨c, d, hc, hb⟩
    refine ⟨c / (max 1 κ) ^ d, d, by positivity, fun m hne ↦ ?_⟩
    have hb' := hb (sOf m) ((hzero _).mpr ⟨m, rfl⟩) (by rwa [hfive])
    rw [hfive, hnorm] at hb'
    refine le_trans ?_ hb'
    rw [div_div, ← mul_pow]
    gcongr
    have : κ * |(m : ℝ)| ≤ max 1 κ * |(m : ℝ)| :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)
    nlinarith [le_max_left 1 κ, abs_nonneg (m : ℝ)]
  · rintro ⟨c, d, hc, hb⟩
    refine ⟨c / (max 1 κ⁻¹) ^ d, d, by positivity, fun s hs hne ↦ ?_⟩
    obtain ⟨m, rfl⟩ := (hzero s).mp hs
    rw [hfive] at hne ⊢
    refine le_trans ?_ (hb m hne)
    rw [hnorm, div_div, ← mul_pow]
    gcongr
    have hm : |(m : ℝ)| = κ⁻¹ * (κ * |(m : ℝ)|) := by field_simp
    have : κ⁻¹ * (κ * |(m : ℝ)|) ≤ max 1 κ⁻¹ * (κ * |(m : ℝ)|) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    nlinarith [le_max_left 1 κ⁻¹, abs_nonneg (m : ℝ), mul_nonneg hκ.le (abs_nonneg (m : ℝ))]

/-- One direction of `twoExponentialSeparation_iff_logDet`, with `P = log p`, `Q = log q` and
`p^{-s} = e^{-Ps}`: at the zero `s = ℓβ / P`, the value of the second polynomial is
`1 - e^{D/P}` for the determinant `D`. -/
private theorem logDet_of_twoExponential {P Q : ℝ} (hP : 0 < P) {β γ : ℂ}
    (h : ∃ (c : ℝ) (d : ℕ), 0 < c ∧ ∀ s : ℂ, β * Complex.exp (-(P : ℂ) * s) = 1 →
      1 - γ * Complex.exp (-(Q : ℂ) * s) ≠ 0 →
      c / (1 + ‖s‖) ^ d ≤ ‖1 - γ * Complex.exp (-(Q : ℂ) * s)‖) :
    ∃ (c : ℝ) (d : ℕ), 0 < c ∧ ∀ ℓβ ℓγ : ℂ, Complex.exp ℓβ = β → Complex.exp ℓγ = γ →
      (P : ℂ) * ℓγ - (Q : ℂ) * ℓβ ≠ 0 →
      c / (1 + ‖ℓβ‖ + ‖ℓγ‖) ^ d ≤ ‖(P : ℂ) * ℓγ - (Q : ℂ) * ℓβ‖ := by
  obtain ⟨c, d, hc, hb⟩ := h
  have hP0 : (P : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hP.ne'
  refine ⟨min P (P * c / (2 * (1 + P⁻¹) ^ d)), d, by positivity,
    fun ℓβ ℓγ hℓβ hℓγ hD ↦ ?_⟩
  have hL : 1 ≤ (1 + ‖ℓβ‖ + ‖ℓγ‖) ^ d :=
    one_le_pow₀ (by linarith [norm_nonneg ℓβ, norm_nonneg ℓγ])
  set D := (P : ℂ) * ℓγ - (Q : ℂ) * ℓβ with hDdef
  have hDw : ‖D‖ = P * ‖D / P‖ := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hP]
    field_simp
  by_cases hw : 1 ≤ ‖D / P‖
  · calc min P (P * c / (2 * (1 + P⁻¹) ^ d)) / (1 + ‖ℓβ‖ + ‖ℓγ‖) ^ d
        ≤ min P (P * c / (2 * (1 + P⁻¹) ^ d)) := div_le_self (by positivity) hL
      _ ≤ P := min_le_left _ _
      _ ≤ ‖D‖ := by rw [hDw]; nlinarith
  rw [not_le] at hw
  have hs : β * Complex.exp (-(P : ℂ) * (ℓβ / P)) = 1 := by
    rw [← hℓβ, ← Complex.exp_add, ← Complex.exp_zero]
    congr 1
    field_simp
    ring
  have hq : γ * Complex.exp (-(Q : ℂ) * (ℓβ / P)) = Complex.exp (D / P) := by
    rw [← hℓγ, ← Complex.exp_add, hDdef]
    congr 1
    field_simp
    ring
  have hne : 1 - Complex.exp (D / P) ≠ 0 := by
    intro h0
    have h1 := Complex.norm_exp_sub_one_sub_id_le hw.le
    rw [← sub_eq_zero.mp h0, sub_self, zero_sub, norm_neg] at h1
    have : 0 < ‖D / P‖ := norm_pos_iff.mpr (div_ne_zero hD hP0)
    nlinarith
  have hb' : c / (1 + ‖ℓβ / P‖) ^ d ≤ 2 * ‖D / P‖ := by
    refine (hb _ hs (by rwa [hq])).trans ?_
    rw [hq, norm_sub_rev]
    exact Complex.norm_exp_sub_one_le hw.le
  have hsn : 1 + ‖ℓβ / P‖ ≤ (1 + P⁻¹) * (1 + ‖ℓβ‖ + ‖ℓγ‖) := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hP, div_eq_inv_mul]
    nlinarith [norm_nonneg ℓβ, norm_nonneg ℓγ, inv_pos.mpr hP]
  calc min P (P * c / (2 * (1 + P⁻¹) ^ d)) / (1 + ‖ℓβ‖ + ‖ℓγ‖) ^ d
      ≤ P * c / (2 * (1 + P⁻¹) ^ d) / (1 + ‖ℓβ‖ + ‖ℓγ‖) ^ d := by
        gcongr
        exact min_le_right _ _
    _ = P / 2 * (c / ((1 + P⁻¹) * (1 + ‖ℓβ‖ + ‖ℓγ‖)) ^ d) := by
        rw [mul_pow]
        field_simp
    _ ≤ P / 2 * (c / (1 + ‖ℓβ / P‖) ^ d) := by gcongr
    _ ≤ P / 2 * (2 * ‖D / P‖) := by gcongr
    _ = ‖D‖ := by rw [hDw]; ring

/-- The other direction of `twoExponentialSeparation_iff_logDet`: at a zero `s`, the value
`z = γ e^{-Qs}` is unimodular, `ℓβ = Ps` and `ℓγ = i arg z + Qs` are logarithms of `β, γ`, and
their determinant is `iP arg z`, while `|1 - z| ≥ (2/π)|arg z|`. -/
private theorem twoExponential_of_logDet {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q) {β γ : ℂ}
    (hβ : ‖β‖ = 1) (hγ : ‖γ‖ = 1)
    (h : ∃ (c : ℝ) (d : ℕ), 0 < c ∧ ∀ ℓβ ℓγ : ℂ, Complex.exp ℓβ = β → Complex.exp ℓγ = γ →
      (P : ℂ) * ℓγ - (Q : ℂ) * ℓβ ≠ 0 →
      c / (1 + ‖ℓβ‖ + ‖ℓγ‖) ^ d ≤ ‖(P : ℂ) * ℓγ - (Q : ℂ) * ℓβ‖) :
    ∃ (c : ℝ) (d : ℕ), 0 < c ∧ ∀ s : ℂ, β * Complex.exp (-(P : ℂ) * s) = 1 →
      1 - γ * Complex.exp (-(Q : ℂ) * s) ≠ 0 →
      c / (1 + ‖s‖) ^ d ≤ ‖1 - γ * Complex.exp (-(Q : ℂ) * s)‖ := by
  obtain ⟨c, d, hc, hb⟩ := h
  refine ⟨2 * c / (Real.pi * P * (1 + Real.pi + P + Q) ^ d), d, by positivity,
    fun s hs hne ↦ ?_⟩
  have hre : s.re = 0 := by
    have h := congrArg norm hs
    rw [norm_mul, hβ, one_mul, norm_one, Complex.norm_exp, Real.exp_eq_one_iff] at h
    simpa [hP.ne'] using h
  set z := γ * Complex.exp (-(Q : ℂ) * s) with hz
  have hz1 : ‖z‖ = 1 := by
    rw [hz, norm_mul, hγ, one_mul, Complex.norm_exp]
    simp [hre]
  have hzy : Complex.exp (Complex.arg z * Complex.I) = z := by
    have h := Complex.norm_mul_exp_arg_mul_I z
    rwa [hz1, Complex.ofReal_one, one_mul] at h
  set y := Complex.arg z
  have hyπ : |y| ≤ Real.pi := Complex.abs_arg_le_pi z
  have hy : y ≠ 0 := by
    rintro h0
    apply hne
    rw [← hzy, h0]
    simp
  have hℓβ : Complex.exp ((P : ℂ) * s) = β := by
    refine mul_right_cancel₀ (Complex.exp_ne_zero (-(P : ℂ) * s)) ?_
    rw [hs, ← Complex.exp_add, ← Complex.exp_zero]
    congr 1
    ring
  have hℓγ : Complex.exp ((y : ℂ) * Complex.I + (Q : ℂ) * s) = γ := by
    rw [Complex.exp_add, hzy, hz, mul_assoc, ← Complex.exp_add,
      show -(Q : ℂ) * s + Q * s = 0 by ring, Complex.exp_zero, mul_one]
  have hD : (P : ℂ) * ((y : ℂ) * Complex.I + (Q : ℂ) * s) - (Q : ℂ) * ((P : ℂ) * s) =
      ((P * y : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  have hb' := hb _ _ hℓβ hℓγ (by rw [hD]; simp [hP.ne', hy])
  have hDn : ‖((P * y : ℝ) : ℂ) * Complex.I‖ = P * |y| := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_pos hP]
  rw [hD, hDn] at hb'
  have hsin : 2 / Real.pi * |y| ≤ ‖1 - z‖ := by
    have h := Real.mul_abs_le_abs_sin (x := y / 2) (by rw [abs_div, abs_two]; linarith)
    rw [abs_div, abs_two] at h
    rw [← hzy, norm_sub_rev, mul_comm (y : ℂ) Complex.I, Complex.norm_exp_I_mul_ofReal_sub_one]
    simp only [norm_mul, Real.norm_eq_abs, abs_two]
    linarith
  have hL : 1 + ‖(P : ℂ) * s‖ + ‖(y : ℂ) * Complex.I + (Q : ℂ) * s‖ ≤
      (1 + Real.pi + P + Q) * (1 + ‖s‖) := by
    have h1 : ‖(P : ℂ) * s‖ = P * ‖s‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hP]
    have h2 : ‖(y : ℂ) * Complex.I + (Q : ℂ) * s‖ ≤ |y| + Q * ‖s‖ := by
      refine (norm_add_le _ _).trans (le_of_eq ?_)
      simp only [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hQ]
    nlinarith [norm_nonneg s, Real.pi_pos]
  have hLd : (1 + ‖(P : ℂ) * s‖ + ‖(y : ℂ) * Complex.I + (Q : ℂ) * s‖) ^ d ≤
      (1 + Real.pi + P + Q) ^ d * (1 + ‖s‖) ^ d := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hL d
  have h3 : c / ((1 + Real.pi + P + Q) ^ d * (1 + ‖s‖) ^ d) ≤ P * |y| :=
    le_trans (by gcongr) hb'
  calc 2 * c / (Real.pi * P * (1 + Real.pi + P + Q) ^ d) / (1 + ‖s‖) ^ d
      = 2 / Real.pi * (c / ((1 + Real.pi + P + Q) ^ d * (1 + ‖s‖) ^ d) / P) := by
        field_simp
    _ ≤ 2 / Real.pi * (P * |y| / P) := by gcongr
    _ = 2 / Real.pi * |y| := by field_simp
    _ ≤ ‖1 - z‖ := hsin

/-- Paper: Theorem 7.1.2.3, pp. 318, 322–323 (ERRATA I210).
For unimodular phases `β, γ`, two-exponential separation is equivalent to a polynomial lower
bound for the nonzero `2 × 2` determinants `log p · ℓγ - log q · ℓβ` of the matrix with rows
`(log p, log q)` and `(ℓβ, ℓγ)`, where `ℓβ` and `ℓγ` are any logarithms of `β` and `γ`. So the
open input `SLocalCrossPrimeOpenInput` is a quantitative four exponentials statement. It is
implied by the lower bound for polynomials in linearly independent logarithms that Waldschmidt
states as a consequence of his quantitative refinement of Schanuel's conjecture (M. Waldschmidt,
Open Diophantine Problems, Moscow Math. J. 4 (2004), §4.3, Conjecture 4.16 and the statement
after it). It asserts nothing about zeros of L-functions.
Reconstruction: The paper does not state it; it is the project's determinant form of the
obstruction of ERRATA I210 (#7279). -/
theorem twoExponentialSeparation_iff_logDet {p q : ℕ} (hp : 1 < p) (hq : 1 < q) {β γ : ℂ}
    (hβ : ‖β‖ = 1) (hγ : ‖γ‖ = 1) :
    TwoExponentialSeparation p q β γ ↔
      ∃ (c : ℝ) (d : ℕ), 0 < c ∧ ∀ ℓβ ℓγ : ℂ, Complex.exp ℓβ = β → Complex.exp ℓγ = γ →
        (Real.log p : ℂ) * ℓγ - (Real.log q : ℂ) * ℓβ ≠ 0 →
        c / (1 + ‖ℓβ‖ + ‖ℓγ‖) ^ d ≤ ‖(Real.log p : ℂ) * ℓγ - (Real.log q : ℂ) * ℓβ‖ := by
  have hP : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp)
  have hQ : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq)
  constructor
  · rintro ⟨c, d, hc, hb⟩
    refine logDet_of_twoExponential hP ⟨c, d, hc, fun s ↦ ?_⟩
    rw [← natCast_cpow_neg_eq_exp (by omega), ← natCast_cpow_neg_eq_exp (by omega)]
    exact hb s
  · intro h
    obtain ⟨c, d, hc, hb⟩ := twoExponential_of_logDet hP hQ hβ hγ h
    refine ⟨c, d, hc, fun s ↦ ?_⟩
    rw [natCast_cpow_neg_eq_exp (by omega), natCast_cpow_neg_eq_exp (by omega)]
    exact hb s

/-- Paper: Theorem 7.1.2.3, pp. 318, 322–323 (ERRATA I210).
The determinant form of the `ℚ(i)` instance: `GaussianCrossPrimeBound` holds if and only if the
nonzero determinants `log 9 · ℓγ - log 5 · ℓβ`, for `ℓβ` a logarithm of `1` and `ℓγ` a logarithm
of `gaussianCrossPrimePhase`, are at least an inverse polynomial in `1 + ‖ℓβ‖ + ‖ℓγ‖`. It is the
case `p = 9`, `q = 5`, `β = 1` of `twoExponentialSeparation_iff_logDet`.
Reconstruction: The `ℚ(i)` instance of the ERRATA I210 row, as in `GaussianCrossPrimeBound`. -/
theorem gaussianCrossPrimeBound_iff_logDet : GaussianCrossPrimeBound ↔
    ∃ (c : ℝ) (d : ℕ), 0 < c ∧ ∀ ℓβ ℓγ : ℂ, Complex.exp ℓβ = 1 →
      Complex.exp ℓγ = gaussianCrossPrimePhase →
      (Real.log 9 : ℂ) * ℓγ - (Real.log 5 : ℂ) * ℓβ ≠ 0 →
      c / (1 + ‖ℓβ‖ + ‖ℓγ‖) ^ d ≤ ‖(Real.log 9 : ℂ) * ℓγ - (Real.log 5 : ℂ) * ℓβ‖ := by
  have h := twoExponentialSeparation_iff_logDet (p := 9) (q := 5) (by norm_num) (by norm_num)
    norm_one norm_gaussianCrossPrimePhase
  simp only [Nat.cast_ofNat] at h
  exact h

/-! ## Residues of germs -/

/-- The circle residue depends only on the germ on a punctured neighbourhood. A copy of the
private `complexResidue_congr` of `AppB_AnalyticNT/Sec3.lean`. -/
theorem complexResidue_congr_of_eventuallyEq {f g : ℂ → ℂ} {ρ : ℂ}
    (h : f =ᶠ[𝓝[≠] ρ] g) : complexResidue f ρ = complexResidue g ρ := by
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

section Sep

variable {F : Type*} [Field F] [NumberField F] {S : Finset (HeightOneSpectrum (𝓞 F))}

local notation "Jₛ" => SIdeleQuotient F S
local notation "Tests" => SchwartzBruhat (Multiplicative (SAdeleRing F S))
local notation "normₛ" => sIdeleQuotientNorm F S
local notation "chart(" χ ")" => quasiCharacterNormTwist (G := Jₛ) normₛ
  (isProperMap_sIdeleQuotientNorm F S).continuous
  ((⟨Circle.coeHom, continuous_subtype_val⟩ : Circle →ₜ* ℂ).comp χ)
local notation "Places" => InfinitePlace F ⊕ S

/-! ## Local phases -/

/-- Paper: Lemma 7.1.2.2(2), p. 317. A finite place of `S` is unramified for `χ` when the
restricted unitary character is trivial on the local units. -/
def SLocalUnramifiedAt (χ : PontryaginDual Jₛ) (v : S) : Prop :=
  ∀ u : (v.val.adicCompletionIntegers F)ˣ,
    sLocalFiniteRestriction v (chart(χ) 0)
      (Units.map (v.val.adicCompletionIntegers F).subtype.toMonoidHom u) = 1

/-- The uniformizer of `F_v` chosen as in `finiteLocalEulerFactor`. -/
def sLocalUniformizer (v : S) : (v.val.adicCompletion F)ˣ :=
  let h := (Valued.v : Valuation (v.val.adicCompletion F)
    (WithZero (Multiplicative ℤ))).exists_isUniformizer_of_isCyclic_of_nontrivial
  Units.mk0 h.choose h.choose_spec.ne_zero

/-- Paper: Lemma 7.1.2.2(2), p. 317. The local phase `χ_v(π_v)` of a finite place: the restricted
unitary character at the chosen uniformizer. -/
def sLocalUniformizerPhase (χ : PontryaginDual Jₛ) (v : S) : ℂ :=
  sLocalFiniteRestriction v (chart(χ) 0) (sLocalUniformizer v)

/-- Paper: Equation (3.3.1.25), p. 134. The reciprocal finite Euler product
`∏_{v ∈ S} (1 - χ_v(π_v) q_v^{-z})` (factor one at ramified places). It is entire, and it clears
the finite poles of the S-local Z-function. -/
def sLocalFiniteEulerClearing (χ : PontryaginDual Jₛ) (z : ℂ) : ℂ :=
  ∏ v : S, (finiteLocalEulerFactor v.val (sLocalFiniteRestriction v (chart(χ) z)))⁻¹

/-- Reconstruction: The phases of `χ` are algebraic after a common imaginary shift `q_v^{iτ}`.
This holds in the `ℚ(i)` example of ERRATA I210, and for every character when `F` has one
archimedean place (`sLocalAlgebraicPhases_of_card_infinitePlace_eq_one`), and makes
`SLocalCrossPrimeOpenInput` apply. -/
def SLocalAlgebraicPhases (χ : PontryaginDual Jₛ) : Prop :=
  ∃ τ : ℝ, ∀ v : S, SLocalUnramifiedAt χ v →
    IsAlgebraic ℚ (sLocalUniformizerPhase χ v *
      ((v.val.asIdeal.absNorm : ℕ) : ℂ) ^ ((τ : ℂ) * Complex.I))

/-! ## Strip poles and residue terms of the expansion -/

/-- Paper: Theorem 7.1.2.3, p. 318. The strip poles of `sLocalRhoFactor (chart(χ) ·)` between the
heights `h.1 < Im < h.2` and `-A < Re < 1`, exactly as summed in
`sLocalHomogeneousAdelicTheta_separatePlaceExpansionFor`. -/
def sLocalStripPoles (χ : PontryaginDual Jₛ) (A : ℝ) (_hA : 0 < A) (h : ℝ × ℝ) : Finset ℂ :=
  (finite_rectanglePoles
    (f := fun z ↦ sLocalRhoFactor (chart(χ) z)) (a := -A - 1) (b := 2)
    (σ₁ := -A) (σ₂ := 1) (t₁ := h.1) (t₂ := h.2)
    (sLocalRhoFactor_meromorphic χ).meromorphicOn (by linarith) (by norm_num)).toFinset

/-- Paper: Theorem 7.1.2.3, pp. 318, 322. The term of the expansion at a pole `a`: the conjugate
character times the residue of `|g|^{-z} Z(f, z)`, as in
`sLocalHomogeneousAdelicTheta_separatePlaceExpansionFor`. -/
def sLocalResidueTerm (χ : PontryaginDual Jₛ) (f : Tests) (g : Jₛ) (a : ℂ) : ℂ :=
  star (χ g : ℂ) * complexResidue
    (fun z ↦ (((normₛ g).val : ℝ) : ℂ) ^ (-z) * sLocalIdelicZFunction f (chart(χ) z)) a

/-- Paper: Theorem 7.1.2.3, p. 318, and its proof, p. 322. The left edge `Re z = -A` of the strip
carries no pole of the correcting factor `sLocalRhoFactor (chart(χ) ·)`.
Deviation: The paper takes every `A > 0`. At a polar edge the parameterized expansion fails for
every assignment (`sLocalHomogeneousAdelicTheta_separatePlaceExpansionFor_false_of_polarEdge`,
ERRATA F90), so the repaired expansion assumes this. -/
def SLocalNonpolarEdge (χ : PontryaginDual Jₛ) (A : ℝ) : Prop :=
  ∀ z : ℂ, z.re = -A → 0 ≤ meromorphicOrderAt (fun z ↦ sLocalRhoFactor (chart(χ) z)) z

/-! ### Charts at a finite place -/

/-- Along a norm-twist chart, the restriction to a finite place is the restriction at exponent
zero times the complex power of the local norm. -/
theorem sLocalFiniteRestriction_chart_apply (χ : PontryaginDual Jₛ) (v : S) (z : ℂ)
    (g : (v.val.adicCompletion F)ˣ) :
    sLocalFiniteRestriction v (chart(χ) z) g =
      sLocalFiniteRestriction v (chart(χ) 0) g *
        ((‖(g : v.val.adicCompletion F)‖ : ℝ) : ℂ) ^ z := by
  obtain ⟨x, hx⟩ : ∃ x : Jₛ, ∀ c : QuasiCharacter Jₛ, sLocalFiniteRestriction v c g = c x :=
    ⟨_, fun _ ↦ rfl⟩
  have hN : ((((normₛ) x : ℝ≥0) : ℝ) : ℂ) = ((‖(g : v.val.adicCompletion F)‖ : ℝ) : ℂ) := by
    have he := sLocalFiniteRestriction_norm (S := S) v g
    rw [hx] at he
    change ((1 : PontryaginDual Jₛ) x : ℂ) * ((((normₛ) x : ℝ≥0) : ℝ) : ℂ) ^ (1 : ℂ) = _ at he
    simp only [PontryaginDual.one_apply, Circle.coe_one, one_mul, Complex.cpow_one] at he
    exact he.trans (by simp)
  rw [hx, hx, ← hN]
  change (χ x : ℂ) * ((((normₛ) x : ℝ≥0) : ℝ) : ℂ) ^ z =
    ((χ x : ℂ) * ((((normₛ) x : ℝ≥0) : ℝ) : ℂ) ^ (0 : ℂ)) * ((((normₛ) x : ℝ≥0) : ℝ) : ℂ) ^ z
  rw [Complex.cpow_zero, mul_one]

/-- Paper: Lemma 7.1.2.2(2), p. 317. The chosen uniformizer `π_v` has norm `q_v⁻¹`. -/
theorem norm_sLocalUniformizer (v : S) :
    ‖((sLocalUniformizer v : (v.val.adicCompletion F)ˣ) : v.val.adicCompletion F)‖ =
      (v.val.asIdeal.absNorm : ℝ)⁻¹ := by
  unfold sLocalUniformizer
  rw [Units.val_mk0]
  exact norm_uniformizer_adicCompletion v.val _
    (Valued.v : Valuation (v.val.adicCompletion F)
      (WithZero (Multiplicative ℤ))).exists_isUniformizer_of_isCyclic_of_nontrivial.choose_spec

/-- `((q⁻¹ : ℝ) : ℂ) ^ z = q ^ (-z)`. -/
theorem ofReal_inv_natCast_cpow (q : ℕ) (z : ℂ) :
    (((q : ℝ)⁻¹ : ℝ) : ℂ) ^ z = (q : ℂ) ^ (-z) := by
  have harg : ((q : ℝ) : ℂ).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg (by positivity)]
    exact Real.pi_ne_zero.symm
  rw [Complex.ofReal_inv, Complex.inv_cpow _ _ harg, ← Complex.cpow_neg, Complex.ofReal_natCast]

/-- A unit of norm one of `F_v` comes from a unit of the integers. -/
private theorem exists_integerUnit_of_norm_eq_one (v : S) (u : (v.val.adicCompletion F)ˣ)
    (hu : ‖(u : v.val.adicCompletion F)‖ = 1) :
    ∃ u' : (v.val.adicCompletionIntegers F)ˣ,
      Units.map (v.val.adicCompletionIntegers F).subtype.toMonoidHom u' = u := by
  have hunit : u ∈ (v.val.adicCompletionIntegers F).units :=
    HeightOneSpectrum.adicCompletionIntegers.mem_units_iff_valued_eq_one.mpr
      (Valued.toNormedField.norm_eq_one_iff.mp hu)
  exact ⟨(v.val.adicCompletionIntegers F).toSubmonoid.unitsEquivUnitsType ⟨u, hunit⟩,
    Units.ext rfl⟩

/-- An unramified restricted character takes the phase at every element of norm `q_v⁻¹`. -/
theorem sLocalFiniteRestriction_eq_phase (χ : PontryaginDual Jₛ) (v : S)
    (hU : SLocalUnramifiedAt χ v) (π : (v.val.adicCompletion F)ˣ)
    (hπ : ‖(π : v.val.adicCompletion F)‖ = (v.val.asIdeal.absNorm : ℝ)⁻¹) :
    sLocalFiniteRestriction v (chart(χ) 0) π = sLocalUniformizerPhase χ v := by
  have hq : (0 : ℝ) < (v.val.asIdeal.absNorm : ℝ)⁻¹ := by
    have := HeightOneSpectrum.one_lt_absNorm v.val
    positivity
  have hu : ‖((π * (sLocalUniformizer v)⁻¹ : (v.val.adicCompletion F)ˣ) :
      v.val.adicCompletion F)‖ = 1 := by
    rw [Units.val_mul, norm_mul, Units.val_inv_eq_inv_val, norm_inv, hπ, norm_sLocalUniformizer,
      mul_inv_cancel₀ hq.ne']
  obtain ⟨u', hu'⟩ := exists_integerUnit_of_norm_eq_one v _ hu
  have h1 := hU u'
  rw [hu', map_mul, map_inv] at h1
  have hne : sLocalFiniteRestriction v (chart(χ) 0) (sLocalUniformizer v) ≠ 0 := by
    have h := map_mul (sLocalFiniteRestriction v (chart(χ) 0)) (sLocalUniformizer v)
      (sLocalUniformizer v)⁻¹
    rw [mul_inv_cancel, map_one] at h
    exact left_ne_zero_of_mul_eq_one h.symm
  exact (mul_inv_eq_one₀ hne).mp h1

/-- Paper: Lemma 7.1.2.2(2), p. 317. The local phase is unimodular. -/
theorem norm_sLocalUniformizerPhase (χ : PontryaginDual Jₛ) (v : S) :
    ‖sLocalUniformizerPhase χ v‖ = 1 := by
  change ‖((χ _ : Circle) : ℂ) * _ ^ (0 : ℂ)‖ = 1
  rw [Complex.cpow_zero, mul_one, Circle.norm_coe]

/-- Paper: Lemma 7.1.2.2(2), p. 317. On the local units the restricted character does not depend
on the chart exponent, so neither does the unramified condition. -/
theorem sLocalFiniteRestriction_chart_unit (χ : PontryaginDual Jₛ) (v : S) (z : ℂ)
    (u : (v.val.adicCompletionIntegers F)ˣ) :
    sLocalFiniteRestriction v (chart(χ) z)
        (Units.map (v.val.adicCompletionIntegers F).subtype.toMonoidHom u) =
      sLocalFiniteRestriction v (chart(χ) 0)
        (Units.map (v.val.adicCompletionIntegers F).subtype.toMonoidHom u) := by
  rw [sLocalFiniteRestriction_chart_apply]
  have hu : ‖((Units.map (v.val.adicCompletionIntegers F).subtype.toMonoidHom u :
      (v.val.adicCompletion F)ˣ) : v.val.adicCompletion F)‖ = 1 :=
    Valued.toNormedField.norm_eq_one_iff.mpr
      ((HeightOneSpectrum.adicCompletionIntegers.mem_units_iff_valued_eq_one
        (a := Units.map (v.val.adicCompletionIntegers F).subtype.toMonoidHom u)).mp
        ⟨u.val.property, u.inv.property⟩)
  rw [hu, Complex.ofReal_one, Complex.one_cpow, mul_one]

open Classical in
/-- Paper: Equation (3.3.1.25), p. 134. The finite clearing factor in terms of the phases. -/
theorem sLocalFiniteEulerClearing_eq (χ : PontryaginDual Jₛ) (z : ℂ) :
    sLocalFiniteEulerClearing χ z = ∏ v : S, if SLocalUnramifiedAt χ v then
      1 - sLocalUniformizerPhase χ v * ((v.val.asIdeal.absNorm : ℕ) : ℂ) ^ (-z) else 1 := by
  unfold sLocalFiniteEulerClearing
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  have hiff : (∀ u : (v.val.adicCompletionIntegers F)ˣ,
      sLocalFiniteRestriction v (chart(χ) z)
        (Units.map (v.val.adicCompletionIntegers F).subtype.toMonoidHom u) = 1) ↔
      SLocalUnramifiedAt χ v := by
    simp only [SLocalUnramifiedAt, sLocalFiniteRestriction_chart_unit]
  have hval : sLocalFiniteRestriction v (chart(χ) z) (sLocalUniformizer v) =
      sLocalUniformizerPhase χ v * ((v.val.asIdeal.absNorm : ℕ) : ℂ) ^ (-z) := by
    rw [sLocalFiniteRestriction_chart_apply, norm_sLocalUniformizer, ofReal_inv_natCast_cpow]
    rfl
  unfold finiteLocalEulerFactor
  split_ifs with h2 hU hU
  · rw [inv_inv]
    exact congrArg (1 - ·) hval
  · exact absurd (hiff.mp h2) hU
  · exact absurd (hiff.mpr hU) h2
  · exact inv_one

/-! ### Finite order and the open input -/

/-- A continuous section of the S-idelic norm, through one infinite place.
Copied from the private `sLocalTrace_exists_normSection` (Ch12 Sec4). -/
theorem exists_sIdeleNorm_section :
    ∃ τ : ℝ≥0ˣ →ₜ* (SAdeleRing F S)ˣ, RightInverse τ (sIdeleNorm F S) := by
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
  let s := singlePlaceIdeleNormSection F w
  let p := Units.map (adeleProjection F S).toMonoidHom
  have hp : Continuous p := (continuous_fst.prodMk (continuous_pi fun v : S ↦
    (RestrictedProduct.continuous_eval v.val).comp continuous_snd)).units_map _
  refine ⟨⟨p.comp s, hp.comp (singlePlaceIdeleNormSection_continuous F w)⟩, fun t ↦ ?_⟩
  let A := integralAdelesOutside F S
  have hmem (u : ℝ≥0ˣ) : (s u).val ∈ A := by
    simp only [A, integralAdelesOutside, Subring.mem_iInf]
    intro v _
    exact (v.adicCompletionIntegers F).one_mem
  have ht : s t ∈ A.toSubmonoid.units :=
    ⟨hmem t, by
      change ((s t)⁻¹).val ∈ A
      rw [← map_inv]
      exact hmem t⁻¹⟩
  let g := A.toSubmonoid.unitsEquivUnitsType ⟨s t, ht⟩
  exact ((sIdeleNorm_spec F S).1 g).symm.trans (singlePlaceIdeleNormSection_rightInverse F w t)

/-- A finite-place insertion: the class through which the restricted characters are evaluated,
and its norm. -/
private theorem exists_finite_insertion (v : S) (g : (v.val.adicCompletion F)ˣ) :
    ∃ x : Jₛ, (∀ c : QuasiCharacter Jₛ, sLocalFiniteRestriction v c g = c x) ∧
      (((normₛ x : ℝ≥0ˣ) : ℝ≥0) : ℝ) = ‖(g : v.val.adicCompletion F)‖ := by
  obtain ⟨x, hx⟩ : ∃ x : Jₛ, ∀ c : QuasiCharacter Jₛ, sLocalFiniteRestriction v c g = c x :=
    ⟨_, fun _ ↦ rfl⟩
  refine ⟨x, hx, ?_⟩
  have he := sLocalFiniteRestriction_norm (S := S) v g
  rw [hx] at he
  change ((1 : PontryaginDual Jₛ) x : ℂ) * ((((normₛ) x : ℝ≥0) : ℝ) : ℂ) ^ (1 : ℂ) = _ at he
  simp only [PontryaginDual.one_apply, Circle.coe_one, one_mul, Complex.cpow_one] at he
  rw [Complex.ofReal_injective he]
  rfl

/-- If the norm-one part of `χ` has finite order, the phases become roots of unity of one
order after one common imaginary shift.
Reconstruction: `χ^N` factors through the norm, where it is `t^{iσ}`; take `τ = σ / N`. -/
theorem exists_sLocalUniformizerPhase_pow_eq_one_of_isOfFinOrder (χ : PontryaginDual Jₛ)
    (hχ : IsOfFinOrder (χ.comp (⟨(normₛ).ker.subtype, continuous_subtype_val⟩ :
      (normₛ).ker →ₜ* Jₛ))) :
    ∃ (τ : ℝ) (N : ℕ), 0 < N ∧ ∀ v : S,
      (sLocalUniformizerPhase χ v * ((v.val.asIdeal.absNorm : ℕ) : ℂ) ^ ((τ : ℂ) * Complex.I)) ^ N
        = 1 := by
  set ω := χ.comp (⟨(normₛ).ker.subtype, continuous_subtype_val⟩ : (normₛ).ker →ₜ* Jₛ)
  set N := orderOf ω
  have hN : 0 < N := hχ.orderOf_pos
  have hωN (k : (normₛ).ker) : (χ k.val) ^ N = 1 := by
    have h := congrArg (fun f : (normₛ).ker →ₜ* Circle ↦ f k) (pow_orderOf_eq_one ω)
    rw [ContinuousMonoidHom.pow_apply] at h
    exact h.trans rfl
  have hfac (g g' : Jₛ) (h : normₛ g = normₛ g') : (χ g) ^ N = (χ g') ^ N := by
    have hk : g * g'⁻¹ ∈ (normₛ).ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, h, mul_inv_cancel]
    have h1 := hωN ⟨_, hk⟩
    rw [map_mul, map_inv, mul_pow, inv_pow, mul_inv_eq_one] at h1
    exact h1
  obtain ⟨τ₀, hτ₀⟩ := exists_sIdeleNorm_section (F := F) (S := S)
  let sec : ℝ≥0ˣ →ₜ* Jₛ := ⟨(QuotientGroup.mk' _).comp τ₀.toMonoidHom,
    QuotientGroup.continuous_mk.comp τ₀.continuous⟩
  have hsec (t : ℝ≥0ˣ) : normₛ (sec t) = t :=
    (sIdeleQuotientNorm_mk F S (τ₀ t)).trans (hτ₀ t)
  let c : ℝ≥0ˣ →ₜ* ℂ := (⟨Circle.coeHom, continuous_subtype_val⟩ : Circle →ₜ* ℂ).comp
    ((χ.comp sec) ^ N)
  have hc (t : ℝ≥0ˣ) : c t = ((χ (sec t) : Circle) : ℂ) ^ N := by
    change (((χ.comp sec) ^ N) t : ℂ) = _
    rw [ContinuousMonoidHom.pow_apply, Circle.coe_pow]
    rfl
  obtain ⟨z, ⟨hz0, hz⟩, -⟩ := existsUnique_unitaryComplexPower c
    (fun t ↦ by rw [hc, norm_pow, Circle.norm_coe, one_pow])
  refine ⟨z.im / N, N, hN, fun v ↦ ?_⟩
  set q := v.val.asIdeal.absNorm
  have hq := HeightOneSpectrum.one_lt_absNorm v.val
  obtain ⟨x, hx, hxn⟩ := exists_finite_insertion v (sLocalUniformizer v)
  have hβ : sLocalUniformizerPhase χ v = ((χ x : Circle) : ℂ) := by
    unfold sLocalUniformizerPhase
    rw [hx]
    change ((χ x : Circle) : ℂ) * _ ^ (0 : ℂ) = _
    rw [Complex.cpow_zero, mul_one]
  have hnx : (((normₛ x : ℝ≥0ˣ) : ℝ≥0) : ℝ) = (q : ℝ)⁻¹ := hxn.trans (norm_sLocalUniformizer v)
  have hβN : sLocalUniformizerPhase χ v ^ N = (q : ℂ) ^ (-z) := by
    rw [hβ, ← Circle.coe_pow, hfac x (sec (normₛ x)) (hsec _).symm, Circle.coe_pow, ← hc, hz]
    beta_reduce
    rw [hnx, ofReal_inv_natCast_cpow]
  have hzI : z = (z.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [hz0]
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  rw [mul_pow, hβN, ← Complex.cpow_nat_mul]
  have hNz : (N : ℂ) * (((z.im / N : ℝ) : ℂ) * Complex.I) = z := by
    have : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    calc (N : ℂ) * (((z.im / N : ℝ) : ℂ) * Complex.I) = (z.im : ℂ) * Complex.I := by
          push_cast; field_simp
      _ = z := hzI.symm
  rw [hNz, ← Complex.cpow_add _ _ hq0, neg_add_cancel, Complex.cpow_zero]

/-- The shift that moves the phases is unimodular. -/
theorem norm_natCast_cpow_mul_I {q : ℕ} (hq : 0 < q) (τ : ℝ) :
    ‖(q : ℂ) ^ ((τ : ℂ) * Complex.I)‖ = 1 := by
  rw [Complex.norm_natCast_cpow_of_pos hq]
  simp

/-- Moving both phases by the common shift `q^{iτ}`. -/
theorem twoExponentialSeparation_of_shifted {p q : ℕ} (hp : 1 < p) (hq : 1 < q)
    {β γ : ℂ} (τ : ℝ)
    (h : TwoExponentialSeparation p q (β * (p : ℂ) ^ ((τ : ℂ) * Complex.I))
      (γ * (q : ℂ) ^ ((τ : ℂ) * Complex.I))) :
    TwoExponentialSeparation p q β γ := by
  have := (twoExponentialSeparation_shift p q hp hq β γ (-((τ : ℂ) * Complex.I))).mpr
  simp only [neg_neg] at this
  exact this h

end Sep

/-! ## The rational case

Over `ℚ` the phases become roots of unity after one common imaginary shift. For a place `v ∈ S`
the residue cardinality `q_v` is a prime, hence an S-unit, with `‖q_v‖_v = q_v⁻¹` and
`‖q_v‖_ℓ = 1` at the other places `ℓ ∈ S`. Its diagonal class is trivial, so the product of the
local restrictions of `χ` at `q_v` is one:

* the archimedean factor is `q_v ^ z` for one exponent `z` with `Re z = 0`, independent of `v`
  (`existsUnique_unitaryComplexPower`);
* the factor at `v` is the phase `χ_v(π_v)`, when `v` is unramified;
* every factor at `ℓ ≠ v` is the value of a continuous character at a unit, which has finite
  order (no small subgroups in `ℂ`, and compactness of the integers of `F_ℓ`).

Baker (`twoExponentialSeparation_of_pow_eq_one`) then gives separation for every pair. -/

/-! ### Places of `ℚ` -/

open Rat.HeightOneSpectrum in
/-- A height-one prime of `𝓞 ℚ` is generated by its rational prime.
Copied from `NumberFieldKB.Chebotarev.RatIdele.asIdeal_eq_span` (vendored in `External`). -/
private theorem rat_asIdeal_eq_span (v : HeightOneSpectrum (𝓞 ℚ)) :
    v.asIdeal = Ideal.span {((natGenerator v : ℕ) : 𝓞 ℚ)} := by
  ext x
  rw [← Ideal.apply_mem_of_equiv_iff (f := Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)),
    ← span_natGenerator, Ideal.mem_span_singleton, Ideal.mem_span_singleton,
    ← map_dvd_iff (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)), map_natCast]

open Rat.HeightOneSpectrum in
/-- A natural number lies in a height-one prime of `𝓞 ℚ` exactly when its rational prime
divides it. Copied from `NumberFieldKB.Chebotarev.RatIdele.natCast_mem_asIdeal_iff`. -/
private theorem rat_natCast_mem_asIdeal_iff (v : HeightOneSpectrum (𝓞 ℚ)) (n : ℕ) :
    (n : 𝓞 ℚ) ∈ v.asIdeal ↔ natGenerator v ∣ n := by
  rw [natGenerator_dvd_iff, ← map_natCast (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)) n,
    Ideal.apply_mem_of_equiv_iff]

open Rat.HeightOneSpectrum in
/-- Over `ℚ` the residue cardinality is the rational prime: the residue degree is one. -/
private theorem rat_absNorm_eq_natGenerator (v : HeightOneSpectrum (𝓞 ℚ)) :
    v.asIdeal.absNorm = natGenerator v := by
  rw [rat_asIdeal_eq_span v, Ideal.absNorm_span_singleton,
    show ((natGenerator v : ℕ) : 𝓞 ℚ) = algebraMap ℤ (𝓞 ℚ) (natGenerator v : ℤ) by simp,
    Algebra.norm_algebraMap, RingOfIntegers.rank, Module.finrank_self, pow_one,
    Int.natAbs_natCast]

open Classical Rat.HeightOneSpectrum in
/-- The valuation at `ℓ` of the residue cardinality `q_v`: a uniformizer at `v`, a unit
elsewhere. -/
private theorem rat_valuation_absNorm (ℓ v : HeightOneSpectrum (𝓞 ℚ)) :
    ℓ.valuation ℚ ((v.asIdeal.absNorm : ℕ) : ℚ) = if ℓ = v then WithZero.exp (-1) else 1 := by
  rw [rat_absNorm_eq_natGenerator,
    show ((natGenerator v : ℕ) : ℚ) = algebraMap (𝓞 ℚ) ℚ (natGenerator v : 𝓞 ℚ) by simp,
    HeightOneSpectrum.valuation_of_algebraMap]
  split_ifs with h
  · subst h
    exact ℓ.intValuation_singleton (by exact_mod_cast (prime_natGenerator ℓ).ne_zero)
      (rat_asIdeal_eq_span ℓ)
  · rw [HeightOneSpectrum.intValuation_eq_one_iff, rat_natCast_mem_asIdeal_iff]
    intro hd
    apply h
    have he := (Nat.prime_dvd_prime_iff_eq (prime_natGenerator ℓ) (prime_natGenerator v)).mp hd
    exact (primesEquiv (R := 𝓞 ℚ)).injective (Subtype.ext he)

open Classical in
/-- The norm at `ℓ` of the residue cardinality `q_v`: `q_v⁻¹` at `v` and one elsewhere. -/
private theorem rat_norm_algebraMap_absNorm (ℓ v : HeightOneSpectrum (𝓞 ℚ)) :
    ‖algebraMap ℚ (ℓ.adicCompletion ℚ) ((v.asIdeal.absNorm : ℕ) : ℚ)‖ =
      if ℓ = v then (v.asIdeal.absNorm : ℝ)⁻¹ else 1 := by
  have hq : (v.asIdeal.absNorm : ℚ) ≠ 0 := by
    have := HeightOneSpectrum.one_lt_absNorm v
    exact_mod_cast (by omega : v.asIdeal.absNorm ≠ 0)
  have hz : algebraMap ℚ (ℓ.adicCompletion ℚ) ((v.asIdeal.absNorm : ℕ) : ℚ) ≠ 0 :=
    (map_ne_zero _).mpr hq
  have hval : Valued.v (algebraMap ℚ (ℓ.adicCompletion ℚ) ((v.asIdeal.absNorm : ℕ) : ℚ)) =
      ℓ.valuation ℚ ((v.asIdeal.absNorm : ℕ) : ℚ) :=
    HeightOneSpectrum.valuedAdicCompletion_eq_valuation' (K := ℚ) ℓ _
  rw [norm_adicCompletion_eq_zpow (F := ℚ) ℓ hz, hval, rat_valuation_absNorm]
  split_ifs with h
  · subst h
    rw [WithZero.log_exp, zpow_neg_one]
  · rw [WithZero.log_one, zpow_zero]

/-- The S-unit given by an element of `F` which is a unit at every place outside `S`. -/
private def sUnitOf {F : Type*} [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F)))
    (x : F) (hx : x ≠ 0) (h : ∀ ℓ ∉ (S : Set (HeightOneSpectrum (𝓞 F))), ℓ.valuation F x = 1) :
    ((S : Set (HeightOneSpectrum (𝓞 F))).integer F)ˣ :=
  ⟨⟨x, fun ℓ hℓ ↦ (h ℓ hℓ).le⟩, ⟨x⁻¹, fun ℓ hℓ ↦ by rw [map_inv₀, h ℓ hℓ, inv_one]⟩,
    Subtype.ext (mul_inv_cancel₀ hx), Subtype.ext (inv_mul_cancel₀ hx)⟩

/-- The residue cardinality of a place of `S` is a unit outside `S`. -/
private theorem rat_valuation_absNorm_of_notMem {S : Finset (HeightOneSpectrum (𝓞 ℚ))} (v : S)
    (ℓ : HeightOneSpectrum (𝓞 ℚ)) (hℓ : ℓ ∉ (S : Set (HeightOneSpectrum (𝓞 ℚ)))) :
    ℓ.valuation ℚ ((v.val.asIdeal.absNorm : ℕ) : ℚ) = 1 := by
  rw [rat_valuation_absNorm, ite_eq_right]
  rintro rfl
  exact hℓ v.property

/-- The positive reals at an infinite place, as a continuous homomorphism. -/
private def infinitePlacePositive {F : Type*} [Field F] [NumberField F] (w : InfinitePlace F) :
    ℝ≥0ˣ →ₜ* w.Completionˣ :=
  ⟨infinitePlaceRealPower F w 1, by
    apply Continuous.of_coeHom_comp
    apply (InfinitePlace.Completion.isometry_extensionEmbedding w).isEmbedding.continuous_iff.mpr
    change Continuous (fun t : ℝ≥0ˣ ↦
      InfinitePlace.Completion.extensionEmbedding w (infinitePlaceRealPower F w 1 t).val)
    simp only [infinitePlaceRealPower_apply]
    exact Complex.continuous_ofReal.comp
      ((Real.continuous_rpow_const zero_le_one).comp
        (NNReal.continuous_coe.comp Units.continuous_val))⟩

/-- At a positive integer, `infinitePlacePositive` is the diagonal image of that integer. -/
private theorem infinitePlacePositive_natCast {F : Type*} [Field F] [NumberField F]
    (w : InfinitePlace F) {n : ℕ} (hn : n ≠ 0) :
    ((infinitePlacePositive w (Units.mk0 (n : ℝ≥0) (by exact_mod_cast hn)) : w.Completionˣ) :
      w.Completion) = algebraMap F w.Completion (n : F) := by
  apply (InfinitePlace.Completion.isometry_extensionEmbedding w).injective
  change InfinitePlace.Completion.extensionEmbedding w (infinitePlaceRealPower F w 1 _).val = _
  rw [infinitePlaceRealPower_apply, map_natCast, map_natCast]
  simp

/-- `∏ q ^ zᵢ = q ^ ∑ zᵢ` for a nonzero natural base. -/
private theorem prod_natCast_cpow {ι : Type*} (s : Finset ι) {q : ℕ} (hq : q ≠ 0) (z : ι → ℂ) :
    ∏ i ∈ s, (q : ℂ) ^ z i = (q : ℂ) ^ (∑ i ∈ s, z i) := by
  have h0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq
  simp only [Complex.cpow_def_of_ne_zero h0, Finset.mul_sum, Complex.exp_sum]

/-- The S-idelic norm as a real number: the product of the local norms over `S`. -/
private theorem sIdeleNorm_coe {F : Type*} [Field F] [NumberField F]
    {S : Finset (HeightOneSpectrum (𝓞 F))} (g : (SAdeleRing F S)ˣ) :
    (((sIdeleNorm F S g : ℝ≥0ˣ) : ℝ≥0) : ℝ) =
      (∏ w : InfinitePlace F, ‖(g : SAdeleRing F S).1 w‖ ^ w.mult) *
        ∏ v : S, ‖(g : SAdeleRing F S).2 v‖ := by
  let ev : ((SAdeleRing F S)ˣ →* ℝ≥0ˣ) →* ℝ :=
    NNReal.toRealHom.toMonoidHom.comp ((Units.coeHom ℝ≥0).comp (MonoidHom.eval g))
  change ev (sIdeleNorm F S) = _
  simp only [sIdeleNorm, map_mul, map_prod, map_pow]
  rfl

/-- The infinite place of `ℚ` is real, so an element of norm one of its completion is `±1`. -/
private theorem sq_eq_one_of_norm_eq_one_rat (w : InfinitePlace ℚ) {x : w.Completion}
    (hx : ‖x‖ = 1) : x ^ 2 = 1 := by
  have hw : w.IsReal := by
    rw [Subsingleton.elim w Rat.infinitePlace]; exact Rat.isReal_infinitePlace
  have hiso := InfinitePlace.Completion.isometry_extensionEmbeddingOfIsReal hw
  have he : ‖InfinitePlace.Completion.extensionEmbeddingOfIsReal hw x‖ = 1 := by
    rw [← hx, ← dist_zero_right, ← dist_zero_right, ← hiso.dist_eq x 0, map_zero]
  apply hiso.injective
  rw [map_pow, map_one, ← sq_abs, ← Real.norm_eq_abs, he, one_pow]

/-! ### The S-unit relation over `ℚ` -/

section RatCase

variable {S : Finset (HeightOneSpectrum (𝓞 ℚ))}

local notation "Jℚ" => SIdeleQuotient ℚ S
local notation "chartℚ(" χ ")" => quasiCharacterNormTwist (G := Jℚ) (sIdeleQuotientNorm ℚ S)
  (isProperMap_sIdeleQuotientNorm ℚ S).continuous
  ((⟨Circle.coeHom, continuous_subtype_val⟩ : Circle →ₜ* ℂ).comp χ)

/-- The diagonal image in the S-ideles of an S-unit of `ℚ`. -/
private abbrev ratDiagonal (u : ((S : Set (HeightOneSpectrum (𝓞 ℚ))).integer ℚ)ˣ) :
    (SAdeleRing ℚ S)ˣ :=
  Units.map ((adeleProjection ℚ S).comp (integralAdelesOutside ℚ S).subtype).toMonoidHom
    (Units.map (integralAdeleDiagonal ℚ S).toMonoidHom u)

/-- The character at exponent zero of the chart is the unitary character. -/
private theorem chartℚ_zero_apply (χ : PontryaginDual Jℚ) (x : Jℚ) :
    (chartℚ(χ) 0) x = ((χ x : Circle) : ℂ) := by
  change ((χ _ : Circle) : ℂ) * _ ^ (0 : ℂ) = _
  rw [Complex.cpow_zero, mul_one]

/-- The archimedean exponent. Unitary characters of the completions at the infinite places,
evaluated at a positive integer `n`, multiply to `n ^ {iτ}` for one `τ` independent of `n`
(`existsUnique_unitaryComplexPower`). -/
private theorem exists_archimedean_exponent {F : Type*} [Field F] [NumberField F]
    (a : (w : InfinitePlace F) → QuasiCharacter w.Completionˣ)
    (ha : ∀ w u, ‖a w u‖ = 1) :
    ∃ τ : ℝ, ∀ (n : ℕ), n ≠ 0 → ∀ x : (w : InfinitePlace F) → w.Completionˣ,
      (∀ w, (x w : w.Completion) = algebraMap F w.Completion (n : F)) →
      ∏ w, a w (x w) = (n : ℂ) ^ ((τ : ℂ) * Complex.I) := by
  have hz (w : InfinitePlace F) : ∃ z : ℂ, z.re = 0 ∧ ∀ t : ℝ≥0ˣ,
      ((a w).comp (infinitePlacePositive w)) t = (((t : ℝ≥0) : ℝ) : ℂ) ^ z :=
    (existsUnique_unitaryComplexPower _ fun t ↦ ha w _).exists
  choose z hz0 hz using hz
  set z₀ := ∑ w, z w with hz₀def
  have hz₀ : z₀.re = 0 := by simp [z₀, hz0]
  have hzI : z₀ = (z₀.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [hz₀]
  refine ⟨z₀.im, fun n hn x hx ↦ ?_⟩
  rw [← hzI, hz₀def, ← prod_natCast_cpow _ hn]
  refine Finset.prod_congr rfl fun w _ ↦ ?_
  have hxe : x w = infinitePlacePositive w (Units.mk0 (n : ℝ≥0) (by exact_mod_cast hn)) :=
    Units.ext ((hx w).trans (infinitePlacePositive_natCast w hn).symm)
  rw [hxe]
  have h := hz w (Units.mk0 (n : ℝ≥0) (by exact_mod_cast hn))
  rw [Units.val_mk0, NNReal.coe_natCast, Complex.ofReal_natCast] at h
  exact h

/-- The S-unit relation at the residue cardinality `q_v` of a place `v ∈ S`: the product of the
local restrictions of `χ` at `q_v` is one. Here `y ℓ` is `q_v` in `F_ℓ`. -/
private theorem rat_sUnit_relation (χ : PontryaginDual Jℚ) (τ : ℝ)
    (a : (w : InfinitePlace ℚ) → QuasiCharacter w.Completionˣ)
    (b : (v : S) → QuasiCharacter (v.val.adicCompletion ℚ)ˣ)
    (hb : ∀ ℓ u, b ℓ u = sLocalFiniteRestriction ℓ (chartℚ(χ) 0) u)
    (hprod : ∀ g : (SAdeleRing ℚ S)ˣ, (chartℚ(χ) 0) (QuotientGroup.mk g) =
      (∏ w, a w (ContinuousMulEquiv.piUnits
        ((ContinuousMulEquiv.prodUnits (InfiniteAdeleRing ℚ)
          ((v : S) → v.val.adicCompletion ℚ)) g).1 w)) *
      ∏ v, b v (ContinuousMulEquiv.piUnits
        ((ContinuousMulEquiv.prodUnits (InfiniteAdeleRing ℚ)
          ((v : S) → v.val.adicCompletion ℚ)) g).2 v))
    (harch : ∀ (n : ℕ), n ≠ 0 → ∀ x : (w : InfinitePlace ℚ) → w.Completionˣ,
      (∀ w, (x w : w.Completion) = algebraMap ℚ w.Completion (n : ℚ)) →
      ∏ w, a w (x w) = (n : ℂ) ^ ((τ : ℂ) * Complex.I))
    (v : S) :
    let q := v.val.asIdeal.absNorm
    ∃ y : (ℓ : S) → (ℓ.val.adicCompletion ℚ)ˣ,
      (∀ ℓ, (y ℓ : ℓ.val.adicCompletion ℚ) = algebraMap ℚ _ (q : ℚ)) ∧
      (q : ℂ) ^ ((τ : ℂ) * Complex.I) *
        ∏ ℓ : S, sLocalFiniteRestriction ℓ (chartℚ(χ) 0) (y ℓ) = 1 := by
  intro q
  have hq := HeightOneSpectrum.one_lt_absNorm v.val
  have hq0 : q ≠ 0 := by omega
  have hqQ : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq0
  let u := sUnitOf S (q : ℚ) hqQ (fun ℓ hℓ ↦ rat_valuation_absNorm_of_notMem v ℓ hℓ)
  have hg : (QuotientGroup.mk (ratDiagonal u) : Jℚ) = 1 :=
    (sIdeleQuotient_mk_eq_one ℚ S _).mpr ⟨u, rfl⟩
  have h1 := hprod (ratDiagonal u)
  rw [hg, map_one] at h1
  let y (ℓ : S) : (ℓ.val.adicCompletion ℚ)ˣ :=
    Units.mk0 (algebraMap ℚ (ℓ.val.adicCompletion ℚ) (q : ℚ)) ((map_ne_zero _).mpr hqQ)
  refine ⟨y, fun ℓ ↦ rfl, Eq.trans ?_ h1.symm⟩
  congr 1
  · refine (harch q hq0 _ fun w ↦ ?_).symm
    rfl
  · refine Finset.prod_congr rfl fun ℓ _ ↦ ?_
    rw [hb ℓ]
    exact congrArg _ (Units.ext rfl)

/-- Over `ℚ`, after one common imaginary shift `q_v^{iτ}`, the phase of every unramified place
of `S` is a root of unity.
Reconstruction: The S-unit relation for `q_v` (`rat_sUnit_relation`): the archimedean factor is
`q_v^{iτ}` with `τ` independent of `v`, the factor at `v` is the phase, and the factors at the
other places of `S` are values at units, of finite order. -/
theorem exists_rat_phase_shift_pow_eq_one (χ : PontryaginDual Jℚ) :
    ∃ τ : ℝ, ∀ v : S, SLocalUnramifiedAt χ v → ∃ N : ℕ, 0 < N ∧
      (sLocalUniformizerPhase χ v *
        ((v.val.asIdeal.absNorm : ℕ) : ℂ) ^ ((τ : ℂ) * Complex.I)) ^ N = 1 := by
  classical
  obtain ⟨a, b, ha, hb, hprod⟩ :=
    sIdeleQuotientCharacter_eq_prod_restrictions ℚ S (chartℚ(χ) 0)
  have hunit (w : InfinitePlace ℚ) (u : w.Completionˣ) : ‖a w u‖ = 1 := by
    rw [ha w u, chartℚ_zero_apply, Circle.norm_coe]
  have hb' (ℓ : S) (x : (ℓ.val.adicCompletion ℚ)ˣ) :
      b ℓ x = sLocalFiniteRestriction ℓ (chartℚ(χ) 0) x := by
    rw [hb ℓ]
    change _ = (chartℚ(χ) 0) _
    congr
    exact Subsingleton.elim _ _
  obtain ⟨τ, harch⟩ := exists_archimedean_exponent a hunit
  refine ⟨τ, fun v hU ↦ ?_⟩
  obtain ⟨y, hy, h2⟩ := rat_sUnit_relation χ τ a b hb' hprod harch v
  set q := v.val.asIdeal.absNorm
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v)] at h2
  have hyv : ‖((y v : (v.val.adicCompletion ℚ)ˣ) : v.val.adicCompletion ℚ)‖ =
      (v.val.asIdeal.absNorm : ℝ)⁻¹ := by
    rw [hy, rat_norm_algebraMap_absNorm, ite_eq_left rfl]
  rw [sLocalFiniteRestriction_eq_phase χ v hU (y v) hyv] at h2
  set R := ∏ ℓ ∈ Finset.univ.erase v, sLocalFiniteRestriction ℓ (chartℚ(χ) 0) (y ℓ)
  have hR : IsOfFinOrder R := by
    refine Finset.prod_induction _ IsOfFinOrder (fun _ _ ↦ IsOfFinOrder.mul) IsOfFinOrder.one
      fun ℓ hℓ ↦ ?_
    have hne : ℓ.val ≠ v.val := fun h ↦ (Finset.ne_of_mem_erase hℓ) (Subtype.ext h)
    have := properSpace_adicCompletion (K := ℚ) ℓ.val
    refine isOfFinOrder_apply_of_norm_eq_one _ ?_
    rw [hy, rat_norm_algebraMap_absNorm, ite_eq_right hne]
  obtain ⟨N, hN, hRN⟩ := isOfFinOrder_iff_pow_eq_one.mp hR
  refine ⟨N, hN, ?_⟩
  calc (sLocalUniformizerPhase χ v * (q : ℂ) ^ ((τ : ℂ) * Complex.I)) ^ N
      = (sLocalUniformizerPhase χ v * (q : ℂ) ^ ((τ : ℂ) * Complex.I)) ^ N * R ^ N := by
        rw [hRN, mul_one]
    _ = ((q : ℂ) ^ ((τ : ℂ) * Complex.I) * (sLocalUniformizerPhase χ v * R)) ^ N := by
        rw [← mul_pow]; ring
    _ = 1 := by rw [h2, one_pow]

/-- Clearing the valuations of an S-idele `g` over `ℚ`: multiplying by the diagonal S-unit
`∏_{ℓ ∈ S} q_ℓ^{n_ℓ}`, with `‖g_ℓ‖ = q_ℓ^{n_ℓ}`, gives an S-idele of the same class which is a unit
at every place of `S`. -/
private theorem exists_rat_clearing (g : (SAdeleRing ℚ S)ˣ) :
    ∃ G : (SAdeleRing ℚ S)ˣ, (QuotientGroup.mk G : Jℚ) = 1 ∧
      ∀ ℓ : S, ‖((g * G : (SAdeleRing ℚ S)ˣ) : SAdeleRing ℚ S).2 ℓ‖ = 1 := by
  classical
  let n (ℓ : S) : ℤ := WithZero.log (Valued.v ((g : SAdeleRing ℚ S).2 ℓ))
  have hg0 (ℓ : S) : (g : SAdeleRing ℚ S).2 ℓ ≠ 0 := by
    have h : (g : SAdeleRing ℚ S).2 ℓ * ((g⁻¹ : (SAdeleRing ℚ S)ˣ) : SAdeleRing ℚ S).2 ℓ = 1 := by
      rw [← Pi.mul_apply, ← Prod.snd_mul, Units.mul_inv]; rfl
    exact left_ne_zero_of_mul_eq_one h
  have hq0 (ℓ : S) : ((ℓ.val.asIdeal.absNorm : ℕ) : ℚ) ≠ 0 := by
    have := HeightOneSpectrum.one_lt_absNorm ℓ.val
    exact_mod_cast (by omega : ℓ.val.asIdeal.absNorm ≠ 0)
  let d : ℚ := ∏ ℓ : S, ((ℓ.val.asIdeal.absNorm : ℕ) : ℚ) ^ n ℓ
  have hd0 : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun ℓ _ ↦ zpow_ne_zero _ (hq0 ℓ)
  have hdval (ℓ' : HeightOneSpectrum (𝓞 ℚ)) (hℓ' : ℓ' ∉ (S : Set (HeightOneSpectrum (𝓞 ℚ)))) :
      ℓ'.valuation ℚ d = 1 := by
    simp only [d, map_prod, map_zpow₀, rat_valuation_absNorm_of_notMem _ ℓ' hℓ', one_zpow,
      Finset.prod_const_one]
  let u := sUnitOf S d hd0 hdval
  refine ⟨ratDiagonal u, (sIdeleQuotient_mk_eq_one ℚ S _).mpr ⟨u, rfl⟩, fun ℓ ↦ ?_⟩
  have hdnorm : ‖algebraMap ℚ (ℓ.val.adicCompletion ℚ) d‖ =
      ((ℓ.val.asIdeal.absNorm : ℝ)⁻¹) ^ n ℓ := by
    simp only [d, map_prod, map_zpow₀, norm_prod, norm_zpow]
    rw [Finset.prod_eq_single ℓ (fun ℓ' _ hne ↦ by
        rw [rat_norm_algebraMap_absNorm, ite_eq_right (fun h ↦ hne (Subtype.ext h).symm),
          one_zpow]) (fun h ↦ absurd (Finset.mem_univ ℓ) h),
      rat_norm_algebraMap_absNorm, ite_eq_left rfl]
  change ‖(g : SAdeleRing ℚ S).2 ℓ * algebraMap ℚ (ℓ.val.adicCompletion ℚ) d‖ = 1
  have hq : (0 : ℝ) < ℓ.val.asIdeal.absNorm := by
    have := HeightOneSpectrum.one_lt_absNorm ℓ.val
    exact_mod_cast (by omega : 0 < ℓ.val.asIdeal.absNorm)
  rw [norm_mul, norm_adicCompletion_eq_zpow (F := ℚ) ℓ.val (hg0 ℓ), hdnorm, inv_zpow,
    mul_inv_cancel₀ (zpow_ne_zero _ hq.ne')]

/-- Over `ℚ`, an S-idele of norm one which is a unit at every place of `S` has norm one at the
infinite place. -/
private theorem norm_infinite_eq_one_rat (g : (SAdeleRing ℚ S)ˣ)
    (hg : sIdeleNorm ℚ S g = 1) (hfin : ∀ ℓ : S, ‖(g : SAdeleRing ℚ S).2 ℓ‖ = 1)
    (w : InfinitePlace ℚ) : ‖(g : SAdeleRing ℚ S).1 w‖ = 1 := by
  have h := sIdeleNorm_coe g
  rw [hg, Finset.prod_eq_one fun ℓ _ ↦ hfin ℓ, mul_one, Fintype.prod_subsingleton _ w] at h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (InfinitePlace.mult_ne_zero (w := w))).mp
    (by simpa using h.symm)

/-- Over `ℚ` the unitary character `χ` has one finite exponent on all norm-one classes.
Reconstruction: Multiply a norm-one S-idele by the S-unit of `exists_rat_clearing`. The product is
a unit at every place of `S` and has norm one, so it is `±1` at the real place. The local
restrictions then have finite order with one exponent. -/
private theorem exists_pow_eq_one_of_norm_eq_one_rat (χ : PontryaginDual Jℚ) :
    ∃ N : ℕ, 0 < N ∧ ∀ k : Jℚ, sIdeleQuotientNorm ℚ S k = 1 → ((χ k : Circle) : ℂ) ^ N = 1 := by
  classical
  obtain ⟨a, b, -, -, hprod⟩ :=
    sIdeleQuotientCharacter_eq_prod_restrictions ℚ S (chartℚ(χ) 0)
  have hM (ℓ : S) : ∃ M : ℕ, 0 < M ∧ ∀ x : (ℓ.val.adicCompletion ℚ)ˣ,
      ‖(x : ℓ.val.adicCompletion ℚ)‖ = 1 → b ℓ x ^ M = 1 := by
    have := properSpace_adicCompletion (K := ℚ) ℓ.val
    exact exists_pow_eq_one_of_norm_eq_one (b ℓ)
  choose M hM0 hM using hM
  set P := ∏ ℓ : S, M ℓ with hPdef
  have hP : 0 < P := Finset.prod_pos fun ℓ _ ↦ hM0 ℓ
  refine ⟨2 * P, by positivity, fun k hk ↦ ?_⟩
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective k
  obtain ⟨G, hG, hfin1⟩ := exists_rat_clearing g
  have hmk : (QuotientGroup.mk (g * G) : Jℚ) = QuotientGroup.mk g := by
    rw [QuotientGroup.mk_mul, hG, mul_one]
  have hnorm : sIdeleNorm ℚ S (g * G) = 1 := by
    rw [← sIdeleQuotientNorm_mk, hmk, hk]
  have hinf1 := norm_infinite_eq_one_rat (g * G) hnorm hfin1
  have harch (w : InfinitePlace ℚ) (x : w.Completionˣ) (hx : ‖(x : w.Completion)‖ = 1) :
      a w x ^ 2 = 1 := by
    have hx2 : x ^ 2 = 1 := Units.ext (by
      rw [Units.val_pow_eq_pow_val, sq_eq_one_of_norm_eq_one_rat w hx, Units.val_one])
    rw [← map_pow, hx2, map_one]
  have hfin (ℓ : S) (x : (ℓ.val.adicCompletion ℚ)ˣ) (hx : ‖(x : ℓ.val.adicCompletion ℚ)‖ = 1) :
      b ℓ x ^ P = 1 := by
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem M (Finset.mem_univ ℓ)
    rw [show P = M ℓ * c from hc, pow_mul, hM ℓ x hx, one_pow]
  rw [← chartℚ_zero_apply, ← hmk, hprod (g * G), mul_pow, ← Finset.prod_pow, ← Finset.prod_pow,
    Finset.prod_eq_one, Finset.prod_eq_one, mul_one]
  · intro ℓ _
    rw [mul_comm 2 P, pow_mul, hfin ℓ _ ?_, one_pow]
    exact hfin1 ℓ
  · intro w _
    rw [pow_mul, harch w _ ?_, one_pow]
    exact hinf1 w

end RatCase

/-- Paper: Theorem 7.1.2.3, pp. 317–323 (scope (c) over `ℚ`). Over `ℚ` the norm-one S-idele
classes are `±∏_{p ∈ S} ℤ_p^×` up to S-units, which is profinite, so the norm-one part of every
unitary character has finite order.
Reconstruction: `exists_pow_eq_one_of_norm_eq_one_rat`, through the continuous characters of
the local units (no small subgroups in `ℂ`). -/
theorem isOfFinOrder_normOne_rat {S : Finset (HeightOneSpectrum (𝓞 ℚ))}
    (χ : PontryaginDual (SIdeleQuotient ℚ S)) :
    IsOfFinOrder (χ.comp (⟨(sIdeleQuotientNorm ℚ S).ker.subtype, continuous_subtype_val⟩ :
      (sIdeleQuotientNorm ℚ S).ker →ₜ* SIdeleQuotient ℚ S)) := by
  obtain ⟨N, hN, hkey⟩ := exists_pow_eq_one_of_norm_eq_one_rat χ
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨N, hN, ?_⟩
  ext k
  rw [ContinuousMonoidHom.pow_apply, Circle.coe_pow]
  change ((χ k.val : Circle) : ℂ) ^ N = ((1 : Circle) : ℂ)
  rw [Circle.coe_one]
  exact hkey k.val k.property

/-! ## Places alone above their rational prime

The argument of the rational case at the rational prime `p` below a place `v ∈ S` that is the
only place of `F` above `p`. Then `p` lies in the prime of `v` and in no other prime of `𝓞 F`,
so it is an S-unit and its diagonal class is trivial. The product of the local restrictions of
`χ` at `p` is one:

* the archimedean factor is `p ^ {iτ₀}` for one `τ₀` independent of `v`
  (`exists_archimedean_exponent`);
* the factor at `v` is `χ_v(π_v)^k`, where `‖p‖_v = q_v^{-k}` and `v` is unramified;
* the factors at the other places of `S` are values at units, of finite order.

The S-unit product formula gives `p^n = q_v^k` with `n = ∑_w mult w`, so after the shift
`q_v^{iτ₀/n}` the phase at `v` is a root of unity. The shift does not depend on `v`. -/

section UniqueAbove

/-- A positive integer has norm itself at every infinite place. -/
private theorem norm_algebraMap_natCast_infinitePlace {F : Type*} [Field F]
    (w : InfinitePlace F) (n : ℕ) : ‖algebraMap F w.Completion (n : F)‖ = n := by
  rw [← (InfinitePlace.Completion.isometry_extensionEmbedding w).norm_map_of_map_zero (map_zero _),
    map_natCast, map_natCast, Complex.norm_natCast]

variable {F : Type*} [Field F] [NumberField F] {S : Finset (HeightOneSpectrum (𝓞 F))}

local notation "Jₛ" => SIdeleQuotient F S
local notation "normₛ" => sIdeleQuotientNorm F S
local notation "chart(" χ ")" => quasiCharacterNormTwist (G := Jₛ) normₛ
  (isProperMap_sIdeleQuotientNorm F S).continuous
  ((⟨Circle.coeHom, continuous_subtype_val⟩ : Circle →ₜ* ℂ).comp χ)

open Rat.HeightOneSpectrum in
/-- A natural number lies in a height-one prime `ℓ` of `𝓞 F` exactly when the rational prime
below `ℓ` divides it. -/
private theorem natCast_mem_asIdeal_iff_under (ℓ : HeightOneSpectrum (𝓞 F)) (n : ℕ) :
    (n : 𝓞 F) ∈ ℓ.asIdeal ↔ natGenerator (ℓ.under (𝓞 ℚ)) ∣ n := by
  rw [← rat_natCast_mem_asIdeal_iff, HeightOneSpectrum.under_asIdeal, Ideal.under_def,
    Ideal.mem_comap, map_natCast]

open Rat.HeightOneSpectrum in
/-- The rational prime below `v` lies in `ℓ` exactly when `ℓ` lies over the same rational
prime. -/
private theorem natGenerator_under_mem_asIdeal_iff (ℓ v : HeightOneSpectrum (𝓞 F)) :
    ((natGenerator (v.under (𝓞 ℚ)) : ℕ) : 𝓞 F) ∈ ℓ.asIdeal ↔
      ℓ.under (𝓞 ℚ) = v.under (𝓞 ℚ) := by
  rw [natCast_mem_asIdeal_iff_under]
  refine ⟨fun hd ↦ ?_, fun h ↦ by rw [h]⟩
  have he := (Nat.prime_dvd_prime_iff_eq (prime_natGenerator _) (prime_natGenerator _)).mp hd
  exact (primesEquiv (R := 𝓞 ℚ)).injective (Subtype.ext he)

/-- An unramified restricted character takes the `k`-th power of the phase at every element of
norm `q_v^{-k}`. -/
private theorem sLocalFiniteRestriction_eq_phase_pow (χ : PontryaginDual Jₛ) (v : S)
    (hU : SLocalUnramifiedAt χ v) (x : (v.val.adicCompletion F)ˣ) (k : ℕ)
    (hx : ‖(x : v.val.adicCompletion F)‖ = ((v.val.asIdeal.absNorm : ℝ)⁻¹) ^ k) :
    sLocalFiniteRestriction v (chart(χ) 0) x = sLocalUniformizerPhase χ v ^ k := by
  have hq : (0 : ℝ) < (v.val.asIdeal.absNorm : ℝ)⁻¹ := by
    have := HeightOneSpectrum.one_lt_absNorm v.val
    positivity
  have hu : ‖((x * (sLocalUniformizer v ^ k)⁻¹ : (v.val.adicCompletion F)ˣ) :
      v.val.adicCompletion F)‖ = 1 := by
    rw [Units.val_mul, norm_mul, Units.val_inv_eq_inv_val, norm_inv, Units.val_pow_eq_pow_val,
      norm_pow, hx, norm_sLocalUniformizer, mul_inv_cancel₀ (pow_pos hq k).ne']
  obtain ⟨u', hu'⟩ := exists_integerUnit_of_norm_eq_one v _ hu
  have h1 := hU u'
  rw [hu', map_mul, map_inv, map_pow] at h1
  have hne : sLocalUniformizerPhase χ v ≠ 0 := by
    intro h
    have := norm_sLocalUniformizerPhase χ v
    rw [h, norm_zero] at this
    exact zero_ne_one this
  exact (mul_inv_eq_one₀ (pow_ne_zero k hne)).mp h1

/-- The diagonal S-idele of a nonzero integer `r` of `F` that lies in no prime outside `S`: an
S-unit, so its class is trivial, and every component is `r`. -/
private theorem exists_sUnit_diagonal (r : 𝓞 F) (hr0 : r ≠ 0)
    (hr : ∀ ℓ : HeightOneSpectrum (𝓞 F), ℓ ∉ S → r ∉ ℓ.asIdeal) :
    ∃ g : (SAdeleRing F S)ˣ, (QuotientGroup.mk g : Jₛ) = 1 ∧
      (∀ w : InfinitePlace F, (g : SAdeleRing F S).1 w = algebraMap F w.Completion (r : F)) ∧
      ∀ ℓ : S, (g : SAdeleRing F S).2 ℓ = algebraMap F (ℓ.val.adicCompletion F) (r : F) := by
  have hrF : (r : F) ≠ 0 := (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 F) F)).mpr hr0
  have hval (ℓ : HeightOneSpectrum (𝓞 F)) (hℓ : ℓ ∉ (S : Set (HeightOneSpectrum (𝓞 F)))) :
      ℓ.valuation F (r : F) = 1 := by
    rw [HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_eq_one_iff]
    exact hr ℓ hℓ
  let u := sUnitOf S (r : F) hrF hval
  exact ⟨Units.map ((adeleProjection F S).comp (integralAdelesOutside F S).subtype).toMonoidHom
      (Units.map (integralAdeleDiagonal F S).toMonoidHom u),
    (sIdeleQuotient_mk_eq_one F S _).mpr ⟨u, rfl⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- The S-unit relation at a nonzero integer `r` of `F` that lies in the prime of an unramified
place `v ∈ S` and in no other prime, for the local restrictions `a`, `b` of `χ`. With
`‖r‖_v = q_v^{-k}`, `k > 0`: the archimedean norms of `r` multiply to `q_v^k` (the S-unit product
formula), and the archimedean factors at `r`, the `k`-th power of the phase at `v` and a factor
of finite order multiply to one. -/
private theorem exists_sUnit_relation (χ : PontryaginDual Jₛ)
    (a : (w : InfinitePlace F) → QuasiCharacter w.Completionˣ)
    (b : (v : S) → QuasiCharacter (v.val.adicCompletion F)ˣ)
    (hb : ∀ ℓ u, b ℓ u = sLocalFiniteRestriction ℓ (chart(χ) 0) u)
    (hprod : ∀ g : (SAdeleRing F S)ˣ, (chart(χ) 0) (QuotientGroup.mk g) =
      (∏ w, a w (ContinuousMulEquiv.piUnits
        ((ContinuousMulEquiv.prodUnits (InfiniteAdeleRing F)
          ((v : S) → v.val.adicCompletion F)) g).1 w)) *
      ∏ v, b v (ContinuousMulEquiv.piUnits
        ((ContinuousMulEquiv.prodUnits (InfiniteAdeleRing F)
          ((v : S) → v.val.adicCompletion F)) g).2 v))
    (v : S) (hU : SLocalUnramifiedAt χ v) (r : 𝓞 F) (hr0 : r ≠ 0) (hrv : r ∈ v.val.asIdeal)
    (hr : ∀ ℓ : HeightOneSpectrum (𝓞 F), ℓ ≠ v.val → r ∉ ℓ.asIdeal) :
    ∃ (k : ℕ) (R : ℂ) (x : (w : InfinitePlace F) → w.Completionˣ), 0 < k ∧ IsOfFinOrder R ∧
      (∀ w, (x w : w.Completion) = algebraMap F w.Completion (r : F)) ∧
      ∏ w, ‖(x w : w.Completion)‖ ^ w.mult = (v.val.asIdeal.absNorm : ℝ) ^ k ∧
      (∏ w, a w (x w)) * (sLocalUniformizerPhase χ v ^ k * R) = 1 := by
  classical
  set q := v.val.asIdeal.absNorm
  have hq1 : 1 < q := HeightOneSpectrum.one_lt_absNorm v.val
  have hrF : (r : F) ≠ 0 := (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 F) F)).mpr hr0
  have hval (ℓ : HeightOneSpectrum (𝓞 F)) (hℓ : ℓ ≠ v.val) : ℓ.valuation F (r : F) = 1 := by
    rw [HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_eq_one_iff]
    exact hr ℓ hℓ
  obtain ⟨g, hg, hgw, hgv⟩ :=
    exists_sUnit_diagonal r hr0 fun ℓ hℓ ↦ hr ℓ fun h ↦ hℓ (h ▸ v.property)
  have hnorm1 (ℓ : S) (hℓ : ℓ ≠ v) : ‖(g : SAdeleRing F S).2 ℓ‖ = 1 := by
    rw [hgv]
    exact Valued.toNormedField.norm_eq_one_iff.mpr
      ((HeightOneSpectrum.valuedAdicCompletion_eq_valuation' (K := F) ℓ.val _).trans
        (hval ℓ.val fun h ↦ hℓ (Subtype.ext h)))
  -- the norm at `v` is `q_v^{-k}` with `k > 0`
  have hg0 : (g : SAdeleRing F S).2 v ≠ 0 := by
    rw [hgv]
    exact (map_ne_zero _).mpr hrF
  have hlt : ‖(g : SAdeleRing F S).2 v‖ < 1 := by
    refine Valued.toNormedField.norm_lt_one_iff.mpr ?_
    rw [hgv]
    exact (HeightOneSpectrum.valuedAdicCompletion_eq_valuation' (K := F) v.val _).trans_lt
      ((HeightOneSpectrum.valuation_lt_one_iff_mem _ _).mpr hrv)
  rw [norm_adicCompletion_eq_zpow (F := F) v.val hg0] at hlt
  set m := WithZero.log (Valued.v ((g : SAdeleRing F S).2 v)) with hmdef
  have hm : m < 0 := by
    by_contra hm
    exact (one_le_zpow₀ (by exact_mod_cast hq1.le) (not_lt.mp hm)).not_gt hlt
  obtain ⟨k, hk⟩ : ∃ k : ℕ, m = -(k : ℤ) := ⟨m.natAbs, by omega⟩
  have hnv : ‖(g : SAdeleRing F S).2 v‖ = ((q : ℝ)⁻¹) ^ k := by
    rw [norm_adicCompletion_eq_zpow (F := F) v.val hg0, ← hmdef, hk, zpow_neg, zpow_natCast,
      inv_pow]
  -- the product formula
  have hN : sIdeleNorm F S g = 1 := by
    rw [← sIdeleQuotientNorm_mk, hg, map_one]
  have hprodN := sIdeleNorm_coe g
  rw [hN, Finset.prod_eq_single v (fun ℓ _ hℓ ↦ hnorm1 ℓ hℓ)
    (fun h ↦ absurd (Finset.mem_univ v) h), hnv, Units.val_one, NNReal.coe_one] at hprodN
  have hq0 : (0 : ℝ) < (q : ℝ) ^ k := pow_pos (by exact_mod_cast (by omega : 0 < q)) k
  -- the character relation
  set y := ContinuousMulEquiv.piUnits ((ContinuousMulEquiv.prodUnits (InfiniteAdeleRing F)
    ((v : S) → v.val.adicCompletion F)) g).2 with hydef
  have hyv : ((y v : (v.val.adicCompletion F)ˣ) : v.val.adicCompletion F) =
      (g : SAdeleRing F S).2 v := rfl
  have h1 := hprod g
  rw [hg, map_one, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v), hb v,
    sLocalFiniteRestriction_eq_phase_pow χ v hU (y v) k (hyv ▸ hnv)] at h1
  set R := ∏ ℓ ∈ Finset.univ.erase v, b ℓ (y ℓ)
  have hR : IsOfFinOrder R := by
    refine Finset.prod_induction _ IsOfFinOrder (fun _ _ ↦ IsOfFinOrder.mul) IsOfFinOrder.one
      fun ℓ hℓ ↦ ?_
    have := properSpace_adicCompletion (K := F) ℓ.val
    have hyℓ : ((y ℓ : (ℓ.val.adicCompletion F)ˣ) : ℓ.val.adicCompletion F) =
        (g : SAdeleRing F S).2 ℓ := rfl
    exact isOfFinOrder_apply_of_norm_eq_one _ (hyℓ ▸ hnorm1 ℓ (Finset.ne_of_mem_erase hℓ))
  refine ⟨k, R, fun w ↦ ContinuousMulEquiv.piUnits ((ContinuousMulEquiv.prodUnits
    (InfiniteAdeleRing F) ((v : S) → v.val.adicCompletion F)) g).1 w, by omega, hR,
    hgw, ?_, h1.symm⟩
  rw [inv_pow] at hprodN
  exact (mul_inv_eq_one₀ hq0.ne').mp hprodN.symm

open Rat.HeightOneSpectrum in
/-- Paper: Theorem 7.1.2.3, pp. 317–323, and ERRATA I210 (#7279). There is one imaginary shift
`q_v^{iτ}` after which the phase `χ_v(π_v)` of every unramified place `v ∈ S` that is the only
place of `F` above its rational prime is a root of unity. Any `F`, any character; the other
places of `S` are not constrained.
Reconstruction: The S-unit relation at the rational prime `p` below `v` (the argument of
`exists_rat_phase_shift_pow_eq_one`): `p` is an S-unit with trivial class, its archimedean
factor is `p^{iτ₀}` with `τ₀` independent of `v`, its factors at the other places of `S` have
finite order, and its factor at `v` is `χ_v(π_v)^k` with `q_v^k = p^n`, `n = [F : ℚ]`; the shift
is `τ = τ₀ / n`. Reconstructed from the scope of #7279, case (b). -/
theorem exists_phase_shift_pow_eq_one_of_unique_above (χ : PontryaginDual Jₛ) :
    ∃ τ : ℝ, ∀ v : S, SLocalUnramifiedAt χ v →
      (∀ w : HeightOneSpectrum (𝓞 F), w.under (𝓞 ℚ) = v.val.under (𝓞 ℚ) → w = v.val) →
      ∃ N : ℕ, 0 < N ∧ (sLocalUniformizerPhase χ v *
        ((v.val.asIdeal.absNorm : ℕ) : ℂ) ^ ((τ : ℂ) * Complex.I)) ^ N = 1 := by
  classical
  obtain ⟨a, b, ha, hb, hprod⟩ :=
    sIdeleQuotientCharacter_eq_prod_restrictions F S (chart(χ) 0)
  have hunit (w : InfinitePlace F) (u : w.Completionˣ) : ‖a w u‖ = 1 := by
    rw [ha w u]
    change ‖((χ _ : Circle) : ℂ) * _ ^ (0 : ℂ)‖ = 1
    rw [Complex.cpow_zero, mul_one, Circle.norm_coe]
  have hb' (ℓ : S) (x : (ℓ.val.adicCompletion F)ˣ) :
      b ℓ x = sLocalFiniteRestriction ℓ (chart(χ) 0) x := by
    rw [hb ℓ]
    change _ = (chart(χ) 0) _
    congr
    exact Subsingleton.elim _ _
  obtain ⟨τ₀, harch⟩ := exists_archimedean_exponent a hunit
  set n : ℕ := ∑ w : InfinitePlace F, w.mult with hndef
  have hn : 0 < n := by
    obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
    exact Finset.sum_pos (fun w _ ↦ InfinitePlace.mult_pos) ⟨w, Finset.mem_univ w⟩
  refine ⟨τ₀ / n, fun v hU hv ↦ ?_⟩
  set p := natGenerator (v.val.under (𝓞 ℚ))
  set q := v.val.asIdeal.absNorm
  have hp1 : 1 < p := (prime_natGenerator _).one_lt
  have hp0 : p ≠ 0 := by omega
  obtain ⟨k, R, x, hk0, hR, hx, hnorm, h1⟩ := exists_sUnit_relation χ a b hb' hprod v hU (p : 𝓞 F)
    (Nat.cast_ne_zero.mpr hp0) ((natGenerator_under_mem_asIdeal_iff _ _).mpr rfl)
    fun ℓ hℓ hmem ↦ hℓ (hv ℓ ((natGenerator_under_mem_asIdeal_iff _ _).mp hmem))
  have hx' (w : InfinitePlace F) : (x w : w.Completion) = algebraMap F w.Completion (p : F) := by
    rw [hx w, RingOfIntegers.coe_eq_algebraMap, map_natCast]
  rw [harch p hp0 x hx'] at h1
  simp only [hx', norm_algebraMap_natCast_infinitePlace, Finset.prod_pow_eq_pow_sum, ← hndef]
    at hnorm
  have hlog : (k : ℝ) * Real.log q = n * Real.log p := by
    rw [← Real.log_pow, ← Real.log_pow, hnorm]
  obtain ⟨N, hN0, hRN⟩ := isOfFinOrder_iff_pow_eq_one.mp hR
  have hshift : ((q : ℂ) ^ (((τ₀ / n : ℝ) : ℂ) * Complex.I)) ^ k =
      (p : ℂ) ^ ((τ₀ : ℂ) * Complex.I) := by
    have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := HeightOneSpectrum.one_lt_absNorm v.val; omega)
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hlog' : (k : ℂ) * (Real.log q : ℂ) = (n : ℂ) * (Real.log p : ℂ) := by
      exact_mod_cast hlog
    rw [← Complex.cpow_nat_mul, Complex.cpow_def_of_ne_zero hq0,
      Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hp0), ← Complex.natCast_log,
      ← Complex.natCast_log, Complex.ofReal_div, Complex.ofReal_natCast]
    congr 1
    calc (Real.log q : ℂ) * ((k : ℂ) * ((τ₀ : ℂ) / n * Complex.I))
        = (k * (Real.log q : ℂ)) * τ₀ / n * Complex.I := by ring
      _ = (n * (Real.log p : ℂ)) * τ₀ / n * Complex.I := by rw [hlog']
      _ = (Real.log p : ℂ) * ((τ₀ : ℂ) * Complex.I) := by field_simp
  have hkey : (sLocalUniformizerPhase χ v *
      (q : ℂ) ^ (((τ₀ / n : ℝ) : ℂ) * Complex.I)) ^ k * R = 1 := by
    rw [mul_pow, hshift]
    linear_combination h1
  refine ⟨k * N, Nat.mul_pos hk0 hN0, ?_⟩
  have hpow := congrArg (· ^ N) hkey
  rwa [mul_pow _ R N, hRN, mul_one, one_pow, ← pow_mul] at hpow

end UniqueAbove

/-! ## One archimedean place

When `F` has one infinite place, the same S-unit relation at a generator `α` of a power of the
prime of `v` shows that the phases are algebraic after one shift: the archimedean factor at `α`
is `(q_v^k)^{iτ}` times an algebraic number. This is a reduction to the open input only. -/

section OneInfinitePlace

variable {F : Type*} [Field F] [NumberField F] {S : Finset (HeightOneSpectrum (𝓞 F))}

local notation "Jₛ" => SIdeleQuotient F S
local notation "normₛ" => sIdeleQuotientNorm F S
local notation "chart(" χ ")" => quasiCharacterNormTwist (G := Jₛ) normₛ
  (isProperMap_sIdeleQuotientNorm F S).continuous
  ((⟨Circle.coeHom, continuous_subtype_val⟩ : Circle →ₜ* ℂ).comp χ)

/-- A nonzero integer of `F` lies in the prime of `v` and in no other prime: a generator of
`𝔭_v^h`, with `h` the class number. -/
private theorem exists_integer_mem_only (v : HeightOneSpectrum (𝓞 F)) :
    ∃ r : 𝓞 F, r ≠ 0 ∧ r ∈ v.asIdeal ∧
      ∀ ℓ : HeightOneSpectrum (𝓞 F), ℓ ≠ v → r ∉ ℓ.asIdeal := by
  classical
  set h := Fintype.card (ClassGroup (𝓞 F))
  have hh : 0 < h := Fintype.card_pos
  have hv0 : v.asIdeal ∈ nonZeroDivisors (Ideal (𝓞 F)) := mem_nonZeroDivisors_of_ne_zero v.ne_bot
  have hp : (v.asIdeal ^ h).IsPrincipal := by
    rw [← ClassGroup.mk0_eq_one_iff (pow_mem hv0 h)]
    have := pow_card_eq_one (x := ClassGroup.mk0 ⟨v.asIdeal, hv0⟩)
    rwa [← map_pow, SubmonoidClass.mk_pow] at this
  obtain ⟨r, hr⟩ := hp
  have hspan : v.asIdeal ^ h = Ideal.span {r} := hr
  have hne : v.asIdeal ^ h ≠ ⊥ := pow_ne_zero h v.ne_bot
  refine ⟨r, fun hr0 ↦ hne (by rw [hspan, hr0, Ideal.span_singleton_eq_bot]), ?_, fun ℓ hℓ hmem ↦ ?_⟩
  · exact Ideal.pow_le_self hh.ne' (hspan ▸ Ideal.mem_span_singleton_self r)
  · have hle : v.asIdeal ^ h ≤ ℓ.asIdeal := by
      rw [hspan, Ideal.span_le, Set.singleton_subset_iff]
      exact hmem
    have hvℓ : v.asIdeal ≤ ℓ.asIdeal := ℓ.isPrime.le_of_pow_le hle
    have hmax : v.asIdeal.IsMaximal := v.isPrime.isMaximal v.ne_bot
    exact hℓ (HeightOneSpectrum.ext (hmax.eq_of_le ℓ.isPrime.ne_top hvℓ).symm)

/-- A unitary exponent: `‖t ^ z‖ = 1` for one real `t > 1` forces `Re z = 0`. -/
private theorem re_eq_zero_of_norm_ofReal_cpow {t : ℝ} (ht : 1 < t) {z : ℂ}
    (h : ‖(t : ℂ) ^ z‖ = 1) : z.re = 0 := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith), Real.rpow_def_of_pos (by linarith),
    Real.exp_eq_one_iff] at h
  exact (mul_eq_zero.mp h).resolve_left (Real.log_pos ht).ne'

/-- `(q^k)^z = (q^z)^k` for a positive integer `q`. -/
private theorem natCast_pow_cpow {q : ℕ} (hq : q ≠ 0) (k : ℕ) (z : ℂ) :
    ((q ^ k : ℕ) : ℂ) ^ z = ((q : ℂ) ^ z) ^ k := by
  have hq' : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq
  rw [← Complex.cpow_nat_mul, Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr (pow_ne_zero k hq)),
    Complex.cpow_def_of_ne_zero hq', ← Complex.natCast_log, ← Complex.natCast_log, Nat.cast_pow,
    Real.log_pow]
  push_cast
  ring_nf

/-- An integer power of an algebraic number is algebraic. -/
private theorem isAlgebraic_zpow {x : ℂ} (hx : IsAlgebraic ℚ x) (n : ℤ) :
    IsAlgebraic ℚ (x ^ n) := by
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · rw [zpow_natCast]
    exact hx.pow m
  · rw [zpow_neg, zpow_natCast]
    exact (hx.pow m).inv

/-- The archimedean factor at an element of `F`. A unitary character `c` of the completion at an
infinite place `w` takes, at an element `y` of `F^×` with `‖y‖_w^{mult w} = Q`, the value
`Q^{iτ}` times an algebraic number, for one `τ` depending only on `c`: the angular part of `c` is
`±1` (real place) or `(y/|y|)^r` (complex place, `complexLocalEulerParameters`), and `|y|` is
algebraic since `|y|^{mult w}` is the integer `Q`. -/
private theorem exists_archimedean_algebraic (w : InfinitePlace F)
    (c : QuasiCharacter w.Completionˣ) (hc : ∀ u, ‖c u‖ = 1) :
    ∃ τ : ℝ, ∀ (y : w.Completionˣ) (x : F), (y : w.Completion) = algebraMap F w.Completion x →
      ∀ Q : ℕ, ‖(y : w.Completion)‖ ^ w.mult = Q →
      IsAlgebraic ℚ (c y * (Q : ℂ) ^ (-((τ : ℂ) * Complex.I))) := by
  by_cases hw : w.IsReal
  · obtain ⟨⟨z, ε⟩, hshape, -⟩ := realLocalEulerParameters w hw c
    let e := InfinitePlace.Completion.ringEquivRealOfIsReal hw
    have hz : z.re = 0 := by
      have h2 := hshape (Units.mk0 (2 : ℝ) two_ne_zero)
      have hn := hc (Units.map e.symm.toMonoidHom (Units.mk0 (2 : ℝ) two_ne_zero))
      rw [h2] at hn
      simp only [Units.val_mk0, Real.norm_ofNat, zero_lt_two, ↓reduceIte, one_pow, mul_one] at hn
      exact re_eq_zero_of_norm_ofReal_cpow one_lt_two (by exact_mod_cast hn)
    refine ⟨z.im, fun y x _ Q hQ ↦ ?_⟩
    have hy0 : e y ≠ 0 := by
      rw [map_ne_zero_iff _ e.injective]
      exact y.ne_zero
    have hye : Units.map e.symm.toMonoidHom (Units.mk0 (e y) hy0) = y :=
      Units.ext (e.symm_apply_apply _)
    have hnorm : ‖e y‖ = ‖(y : w.Completion)‖ :=
      (InfinitePlace.Completion.isometry_extensionEmbeddingOfIsReal hw).norm_map_of_map_zero
        (map_zero _) _
    have hmult : w.mult = 1 := InfinitePlace.mult_isReal ⟨w, hw⟩
    rw [hmult, pow_one] at hQ
    have hQ0 : ((Q : ℝ) : ℂ) ≠ 0 := by
      rw [← hQ, Complex.ofReal_ne_zero, norm_ne_zero_iff]
      exact y.ne_zero
    have h := hshape (Units.mk0 (e y) hy0)
    rw [hye, Units.val_mk0, hnorm, hQ] at h
    have hzI : z = (z.im : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [hz]
    rw [h, ← Complex.ofReal_natCast, mul_right_comm, ← hzI, ← Complex.cpow_add _ _ hQ0,
      add_neg_cancel, Complex.cpow_zero, one_mul]
    refine IsAlgebraic.pow ?_ _
    split_ifs
    · exact isAlgebraic_one
    · exact isAlgebraic_one.neg
  · have hwc : w.IsComplex := InfinitePlace.not_isReal_iff_isComplex.mp hw
    obtain ⟨⟨z, r⟩, hshape, -⟩ := complexLocalEulerParameters w hwc c
    let e := InfinitePlace.Completion.ringEquivComplexOfIsComplex hwc
    have hz : z.re = 0 := by
      have h2 := hshape (Units.mk0 (2 : ℂ) two_ne_zero)
      have hn := hc (Units.map e.symm.toMonoidHom (Units.mk0 (2 : ℂ) two_ne_zero))
      rw [h2] at hn
      have h22 : (2 : ℂ) / ((‖(2 : ℂ)‖ : ℝ) : ℂ) = 1 := by
        rw [Complex.norm_two]; norm_num
      rw [Units.val_mk0, h22, one_zpow, mul_one, Complex.norm_two] at hn
      exact re_eq_zero_of_norm_ofReal_cpow (by norm_num) hn
    refine ⟨z.im, fun y x hyx Q hQ ↦ ?_⟩
    have hy0 : e y ≠ 0 := by
      rw [map_ne_zero_iff _ e.injective]
      exact y.ne_zero
    have hye : Units.map e.symm.toMonoidHom (Units.mk0 (e y) hy0) = y :=
      Units.ext (e.symm_apply_apply _)
    have hnorm : ‖e y‖ = ‖(y : w.Completion)‖ :=
      (InfinitePlace.Completion.isometry_extensionEmbedding w).norm_map_of_map_zero
        (map_zero _) _
    have hmult : w.mult = 2 := InfinitePlace.mult_isComplex ⟨w, hwc⟩
    rw [hmult] at hQ
    have hQ0 : ((Q : ℝ) : ℂ) ≠ 0 := by
      rw [← hQ, Complex.ofReal_ne_zero]
      exact pow_ne_zero 2 (norm_ne_zero_iff.mpr y.ne_zero)
    have h := hshape (Units.mk0 (e y) hy0)
    rw [hye, Units.val_mk0, hnorm, hQ] at h
    have hzI : z = (z.im : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [hz]
    rw [h, ← Complex.ofReal_natCast, mul_right_comm, ← hzI, ← Complex.cpow_add _ _ hQ0,
      add_neg_cancel, Complex.cpow_zero, one_mul, div_eq_mul_inv]
    refine isAlgebraic_zpow (IsAlgebraic.mul ?_ (IsAlgebraic.inv ?_)) r
    · have hx := (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x).algHom
        ((InfinitePlace.Completion.extensionEmbedding w).comp (algebraMap F w.Completion)).toRatAlgHom
      rw [RingHom.toRatAlgHom_apply, RingHom.comp_apply, ← hyx] at hx
      exact hx
    · refine IsAlgebraic.of_pow two_pos ?_
      rw [← Complex.ofReal_pow, hQ, Complex.ofReal_natCast]
      simpa using isAlgebraic_algebraMap (R := ℚ) (A := ℂ) (Q : ℚ)

/-- Paper: Theorem 7.1.2.3, pp. 317–323, and ERRATA I210 (#7279). When `F` has one archimedean
place (`F = ℚ` or an imaginary quadratic field), the phases of every character are algebraic
after one common shift, so the open input `SLocalCrossPrimeOpenInput` gives separation for every
character of `F` (`sLocalCrossPrimeSeparation_of_openInput_of_card_infinitePlace_eq_one`). It
proves no new case unconditionally.
Reconstruction: The statement of the #7902 pull request text. The S-unit relation at a generator
`α` of `𝔭_v^h` (`h` the class number): the factor at `v` is `χ_v(π_v)^k`, the factors at the
other places of `S` are roots of unity, and by the S-unit product formula `|α|^{mult} = q_v^k`
at the archimedean place; there the factor is `(q_v^k)^{iτ}` times `±1` or `(α/|α|)^r`
(`realLocalEulerParameters`, `complexLocalEulerParameters`), which is algebraic, with `τ`
independent of `v`. Reconstructed from the scope of #7279, case (c). -/
theorem sLocalAlgebraicPhases_of_card_infinitePlace_eq_one
    (hF : Fintype.card (InfinitePlace F) = 1) (χ : PontryaginDual Jₛ) :
    SLocalAlgebraicPhases χ := by
  classical
  obtain ⟨a, b, ha, hb, hprod⟩ :=
    sIdeleQuotientCharacter_eq_prod_restrictions F S (chart(χ) 0)
  have hunit (w : InfinitePlace F) (u : w.Completionˣ) : ‖a w u‖ = 1 := by
    rw [ha w u]
    change ‖((χ _ : Circle) : ℂ) * _ ^ (0 : ℂ)‖ = 1
    rw [Complex.cpow_zero, mul_one, Circle.norm_coe]
  have hb' (ℓ : S) (x : (ℓ.val.adicCompletion F)ˣ) :
      b ℓ x = sLocalFiniteRestriction ℓ (chart(χ) 0) x := by
    rw [hb ℓ]
    change _ = (chart(χ) 0) _
    congr
    exact Subsingleton.elim _ _
  obtain ⟨w₀, hw₀⟩ := Fintype.card_eq_one_iff.mp hF
  obtain ⟨τ, harch⟩ := exists_archimedean_algebraic w₀ (a w₀) (hunit w₀)
  refine ⟨τ, fun v hU ↦ ?_⟩
  set q := v.val.asIdeal.absNorm
  have hq0 : q ≠ 0 := by
    have := HeightOneSpectrum.one_lt_absNorm v.val
    omega
  obtain ⟨r, hr0, hrv, hr⟩ := exists_integer_mem_only v.val
  obtain ⟨k, R, x, hk0, hR, hx, hnorm, h1⟩ :=
    exists_sUnit_relation χ a b hb' hprod v hU r hr0 hrv hr
  rw [Fintype.prod_eq_single w₀ fun w hw ↦ absurd (hw₀ w) hw] at hnorm h1
  have hA := harch (x w₀) (r : F) (hx w₀) (q ^ k) (by rw [hnorm, Nat.cast_pow])
  obtain ⟨N, hN0, hRN⟩ := isOfFinOrder_iff_pow_eq_one.mp hR
  have hRalg : IsAlgebraic ℚ R :=
    IsAlgebraic.of_pow hN0 (by rw [hRN]; exact isAlgebraic_one)
  have hQ : ((q ^ k : ℕ) : ℂ) ^ ((τ : ℂ) * Complex.I) *
      ((q ^ k : ℕ) : ℂ) ^ (-((τ : ℂ) * Complex.I)) = 1 := by
    rw [← Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr (pow_ne_zero k hq0)), add_neg_cancel,
      Complex.cpow_zero]
  have hkey : (sLocalUniformizerPhase χ v * (q : ℂ) ^ ((τ : ℂ) * Complex.I)) ^ k *
      (a w₀ (x w₀) * ((q ^ k : ℕ) : ℂ) ^ (-((τ : ℂ) * Complex.I)) * R) = 1 := by
    rw [mul_pow, ← natCast_pow_cpow hq0]
    linear_combination (((q ^ k : ℕ) : ℂ) ^ ((τ : ℂ) * Complex.I) *
      ((q ^ k : ℕ) : ℂ) ^ (-((τ : ℂ) * Complex.I))) * h1 + hQ
  refine IsAlgebraic.of_pow hk0 ?_
  rw [eq_inv_of_mul_eq_one_left hkey]
  exact (hA.mul hRalg).inv

end OneInfinitePlace

/-! ## The fibre relation at a rational prime

The S-unit relation at a rational prime `ℓ` whose whole fibre lies in `S`: `ℓ` is then an S-unit
with trivial class. Its norm at a place `t ∣ ℓ` is `q_t^{-e_t}`, with `e_t` the ramification
index, and one at the other places of `S`, so the S-unit product formula reads
`∏_{t ∣ ℓ} q_t^{e_t} = ℓ^{[F:ℚ]}` (`prod_absNorm_pow_ramificationIdx_eq_pow_finrank`). The value of
`χ` at `ℓ` is one: the archimedean factor is `ℓ^{iτ₀}`, the factor at `t ∣ ℓ` is `χ_t(π_t)^{e_t}`
up to a value at a unit, and the factors at the other places are values at units, of finite
order. After the shift `q_t^{iτ₀/[F:ℚ]}` the product of the shifted phases over the fibre, with the
ramification indices as exponents, is a root of unity (`exists_fiberRelation`). This is the
relation of `exists_phase_shift_pow_eq_one_of_unique_above` for a fibre of any size, and no place
needs to be unramified. -/

section FiberRelation

variable {F : Type*} [Field F] [NumberField F] {S : Finset (HeightOneSpectrum (𝓞 F))}

local notation "Jₛ" => SIdeleQuotient F S
local notation "normₛ" => sIdeleQuotientNorm F S
local notation "chart(" χ ")" => quasiCharacterNormTwist (G := Jₛ) normₛ
  (isProperMap_sIdeleQuotientNorm F S).continuous
  ((⟨Circle.coeHom, continuous_subtype_val⟩ : Circle →ₜ* ℂ).comp χ)

open Rat.HeightOneSpectrum in
/-- The rational prime `ℓ` lies in a height-one prime `t` of `𝓞 F` exactly when `t` lies over
`ℓ`. -/
private theorem natGenerator_mem_asIdeal_iff (t : HeightOneSpectrum (𝓞 F))
    (ℓ : HeightOneSpectrum (𝓞 ℚ)) :
    ((natGenerator ℓ : ℕ) : 𝓞 F) ∈ t.asIdeal ↔ t.under (𝓞 ℚ) = ℓ := by
  rw [natCast_mem_asIdeal_iff_under]
  refine ⟨fun hd ↦ ?_, fun h ↦ by rw [h]⟩
  have he := (Nat.prime_dvd_prime_iff_eq (prime_natGenerator _) (prime_natGenerator _)).mp hd
  exact (primesEquiv (R := 𝓞 ℚ)).injective (Subtype.ext he)

open Rat.HeightOneSpectrum in
/-- The rational prime below `t` has `t`-adic valuation `exp (-e_t)`, with `e_t` the ramification
index of `t` over `ℚ`. -/
private theorem intValuation_natGenerator_under (t : HeightOneSpectrum (𝓞 F)) :
    t.intValuation ((natGenerator (t.under (𝓞 ℚ)) : ℕ) : 𝓞 F) =
      WithZero.exp (-(Ideal.ramificationIdx t.asIdeal (𝓞 ℚ) : ℤ)) := by
  have := t.isPrime
  have hp0 : ((natGenerator (t.under (𝓞 ℚ)) : ℕ) : 𝓞 F) ≠ 0 :=
    Nat.cast_ne_zero.mpr (prime_natGenerator _).ne_zero
  have hmap : (t.asIdeal.under (𝓞 ℚ)).map (algebraMap (𝓞 ℚ) (𝓞 F)) =
      Ideal.span {((natGenerator (t.under (𝓞 ℚ)) : ℕ) : 𝓞 F)} := by
    rw [← HeightOneSpectrum.under_asIdeal, rat_asIdeal_eq_span, Ideal.map_span,
      Set.image_singleton, map_natCast]
  have hne : (t.asIdeal.under (𝓞 ℚ)).map (algebraMap (𝓞 ℚ) (𝓞 F)) ≠ ⊥ := by
    rw [hmap, Ne, Ideal.span_singleton_eq_bot]
    exact hp0
  rw [HeightOneSpectrum.intValuation_eq_exp_neg_multiplicity _ hp0,
    Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity _ t.asIdeal hne, hmap]

open Classical Rat.HeightOneSpectrum in
/-- The rational prime of `ℓ` has norm `q_t^{-e_t}` at a place `t` over `ℓ`, with `e_t` the
ramification index, and norm one at the other places. -/
private theorem norm_algebraMap_natGenerator (t : HeightOneSpectrum (𝓞 F))
    (ℓ : HeightOneSpectrum (𝓞 ℚ)) :
    ‖algebraMap F (t.adicCompletion F) ((natGenerator ℓ : ℕ) : F)‖ =
      ((t.asIdeal.absNorm : ℝ)⁻¹) ^
        (if t.under (𝓞 ℚ) = ℓ then Ideal.ramificationIdx t.asIdeal (𝓞 ℚ) else 0) := by
  have hp0 : ((natGenerator ℓ : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.mpr (prime_natGenerator ℓ).ne_zero
  have hz : algebraMap F (t.adicCompletion F) ((natGenerator ℓ : ℕ) : F) ≠ 0 :=
    (map_ne_zero _).mpr hp0
  have hval : Valued.v (algebraMap F (t.adicCompletion F) ((natGenerator ℓ : ℕ) : F)) =
      t.intValuation ((natGenerator ℓ : ℕ) : 𝓞 F) := by
    refine (HeightOneSpectrum.valuedAdicCompletion_eq_valuation' (K := F) t
      ((natGenerator ℓ : ℕ) : F)).trans ?_
    rw [← map_natCast (algebraMap (𝓞 F) F) (natGenerator ℓ),
      HeightOneSpectrum.valuation_of_algebraMap]
  rw [norm_adicCompletion_eq_zpow (F := F) t hz, hval]
  split_ifs with h
  · subst h
    rw [intValuation_natGenerator_under, WithZero.log_exp, zpow_neg, zpow_natCast, inv_pow]
  · rw [HeightOneSpectrum.intValuation_eq_one_iff.mpr
      fun hmem ↦ h ((natGenerator_mem_asIdeal_iff t ℓ).mp hmem), WithZero.log_one, zpow_zero,
      pow_zero]

/-- The restricted character at an element of norm `q_v^{-k}` is the `k`-th power of the phase
times its value at a unit of `F_v`, which has finite order. No ramification hypothesis. -/
private theorem exists_sLocalFiniteRestriction_eq_phase_pow_mul (χ : PontryaginDual Jₛ) (v : S)
    (x : (v.val.adicCompletion F)ˣ) (k : ℕ)
    (hx : ‖(x : v.val.adicCompletion F)‖ = ((v.val.asIdeal.absNorm : ℝ)⁻¹) ^ k) :
    ∃ R : ℂ, IsOfFinOrder R ∧
      sLocalFiniteRestriction v (chart(χ) 0) x = sLocalUniformizerPhase χ v ^ k * R := by
  have hq : (0 : ℝ) < (v.val.asIdeal.absNorm : ℝ)⁻¹ := by
    have := HeightOneSpectrum.one_lt_absNorm v.val
    positivity
  have hu : ‖(((sLocalUniformizer v ^ k)⁻¹ * x : (v.val.adicCompletion F)ˣ) :
      v.val.adicCompletion F)‖ = 1 := by
    rw [Units.val_mul, norm_mul, Units.val_inv_eq_inv_val, norm_inv, Units.val_pow_eq_pow_val,
      norm_pow, hx, norm_sLocalUniformizer, inv_mul_cancel₀ (pow_pos hq k).ne']
  have := properSpace_adicCompletion (K := F) v.val
  refine ⟨_, isOfFinOrder_apply_of_norm_eq_one (sLocalFiniteRestriction v (chart(χ) 0)) hu, ?_⟩
  conv_lhs => rw [← mul_inv_cancel_left (sLocalUniformizer v ^ k) x]
  rw [map_mul, map_pow]
  rfl

/-- `∏ n_i ^ z = (∏ n_i) ^ z` for natural numbers `n_i`. -/
private theorem prod_natCast_cpow_const {ι : Type*} (s : Finset ι) (n : ι → ℕ) (z : ℂ) :
    ∏ i ∈ s, ((n i : ℕ) : ℂ) ^ z = ((∏ i ∈ s, n i : ℕ) : ℂ) ^ z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, ih, Nat.cast_mul,
      Complex.natCast_mul_natCast_cpow]

open Classical Rat.HeightOneSpectrum in
/-- Paper: Theorem 7.1.2.3, pp. 317–323 (ERRATA I210, #7279), and Theorem 7.3.3.4, p. 360, with
the coefficient change on p. 349 (#7336). The fundamental identity at a rational prime `ℓ` whose
whole fibre lies in `S`, in product form: `∏_{t ∣ ℓ} q_t^{e_t} = ℓ^{[F:ℚ]}`, where `q_t` is the
residue cardinality and `e_t` the ramification index of `t` over `ℚ`.
Reconstruction: The paper uses neither the identity nor its product form. Proved from the S-unit
product formula at the S-unit `ℓ`, whose norm is `q_t^{-e_t}` at `t ∣ ℓ` and `ℓ` at every
archimedean place, with multiplicity. It serves the fibre relation `exists_fiberRelation` and the
vacuous case of #7336 in `Sec3b_Isolated.lean`. -/
theorem prod_absNorm_pow_ramificationIdx_eq_pow_finrank (ℓ : HeightOneSpectrum (𝓞 ℚ))
    (hℓ : ∀ t : HeightOneSpectrum (𝓞 F), t.under (𝓞 ℚ) = ℓ → t ∈ S) :
    ∏ t : S with t.val.under (𝓞 ℚ) = ℓ,
        t.val.asIdeal.absNorm ^ Ideal.ramificationIdx t.val.asIdeal (𝓞 ℚ) =
      natGenerator ℓ ^ Module.finrank ℚ F := by
  have hp0 : natGenerator ℓ ≠ 0 := (prime_natGenerator ℓ).ne_zero
  obtain ⟨g, hg, hgw, hgv⟩ := exists_sUnit_diagonal (S := S) ((natGenerator ℓ : ℕ) : 𝓞 F)
    (Nat.cast_ne_zero.mpr hp0) fun t ht hmem ↦ ht (hℓ t ((natGenerator_mem_asIdeal_iff t ℓ).mp hmem))
  have hcoe : (((natGenerator ℓ : ℕ) : 𝓞 F) : F) = ((natGenerator ℓ : ℕ) : F) := by
    rw [RingOfIntegers.coe_eq_algebraMap, map_natCast]
  have hN : sIdeleNorm F S g = 1 := by
    rw [← sIdeleQuotientNorm_mk, hg, map_one]
  have h := sIdeleNorm_coe g
  rw [hN, Units.val_one, NNReal.coe_one] at h
  simp only [hgw, hgv, hcoe, norm_algebraMap_natCast_infinitePlace, norm_algebraMap_natGenerator,
    Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq] at h
  have hinv : ∏ t : S, ((t.val.asIdeal.absNorm : ℝ)⁻¹) ^
      (if t.val.under (𝓞 ℚ) = ℓ then Ideal.ramificationIdx t.val.asIdeal (𝓞 ℚ) else 0) =
      (∏ t : S, if t.val.under (𝓞 ℚ) = ℓ then
        (t.val.asIdeal.absNorm : ℝ) ^ Ideal.ramificationIdx t.val.asIdeal (𝓞 ℚ) else 1)⁻¹ := by
    rw [← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun t _ ↦ ?_
    split_ifs <;> simp [inv_pow]
  have hne : (∏ t : S, if t.val.under (𝓞 ℚ) = ℓ then
      (t.val.asIdeal.absNorm : ℝ) ^ Ideal.ramificationIdx t.val.asIdeal (𝓞 ℚ) else 1) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun t _ ↦ ?_
    have := HeightOneSpectrum.one_lt_absNorm t.val
    split_ifs
    · exact pow_ne_zero _ (by exact_mod_cast (by omega : t.val.asIdeal.absNorm ≠ 0))
    · exact one_ne_zero
  rw [hinv] at h
  apply Nat.cast_injective (R := ℝ)
  push_cast
  rw [Finset.prod_filter]
  exact ((mul_inv_eq_one₀ hne).mp h.symm).symm

open Classical Rat.HeightOneSpectrum in
/-- The value of `χ` at the S-unit `ℓ`, for a rational prime `ℓ` whose whole fibre lies in `S`:
`ℓ^{iτ₀}` times the phases at the places over `ℓ` with the ramification indices as exponents,
times a root of unity, is one. The exponent `τ₀` does not depend on `ℓ`. -/
private theorem exists_fiber_character_relation (χ : PontryaginDual Jₛ) :
    ∃ τ₀ : ℝ, ∀ ℓ : HeightOneSpectrum (𝓞 ℚ),
      (∀ t : HeightOneSpectrum (𝓞 F), t.under (𝓞 ℚ) = ℓ → t ∈ S) →
      ∃ R : ℂ, IsOfFinOrder R ∧ ((natGenerator ℓ : ℕ) : ℂ) ^ ((τ₀ : ℂ) * Complex.I) *
        ((∏ t : S with t.val.under (𝓞 ℚ) = ℓ,
          sLocalUniformizerPhase χ t ^ Ideal.ramificationIdx t.val.asIdeal (𝓞 ℚ)) * R) = 1 := by
  obtain ⟨a, b, ha, hb, hprod⟩ :=
    sIdeleQuotientCharacter_eq_prod_restrictions F S (chart(χ) 0)
  have hunit (w : InfinitePlace F) (u : w.Completionˣ) : ‖a w u‖ = 1 := by
    rw [ha w u]
    change ‖((χ _ : Circle) : ℂ) * _ ^ (0 : ℂ)‖ = 1
    rw [Complex.cpow_zero, mul_one, Circle.norm_coe]
  have hb' (ℓ : S) (x : (ℓ.val.adicCompletion F)ˣ) :
      b ℓ x = sLocalFiniteRestriction ℓ (chart(χ) 0) x := by
    rw [hb ℓ]
    change _ = (chart(χ) 0) _
    congr
    exact Subsingleton.elim _ _
  obtain ⟨τ₀, harch⟩ := exists_archimedean_exponent a hunit
  refine ⟨τ₀, fun ℓ hℓ ↦ ?_⟩
  have hp0 : natGenerator ℓ ≠ 0 := (prime_natGenerator ℓ).ne_zero
  obtain ⟨g, hg, hgw, hgv⟩ := exists_sUnit_diagonal (S := S) ((natGenerator ℓ : ℕ) : 𝓞 F)
    (Nat.cast_ne_zero.mpr hp0) fun t ht hmem ↦ ht (hℓ t ((natGenerator_mem_asIdeal_iff t ℓ).mp hmem))
  have hcoe : (((natGenerator ℓ : ℕ) : 𝓞 F) : F) = ((natGenerator ℓ : ℕ) : F) := by
    rw [RingOfIntegers.coe_eq_algebraMap, map_natCast]
  let k (t : S) : ℕ :=
    if t.val.under (𝓞 ℚ) = ℓ then Ideal.ramificationIdx t.val.asIdeal (𝓞 ℚ) else 0
  set y := ContinuousMulEquiv.piUnits ((ContinuousMulEquiv.prodUnits (InfiniteAdeleRing F)
    ((v : S) → v.val.adicCompletion F)) g).2 with hydef
  have hy (t : S) : ‖((y t : (t.val.adicCompletion F)ˣ) : t.val.adicCompletion F)‖ =
      ((t.val.asIdeal.absNorm : ℝ)⁻¹) ^ k t := by
    change ‖(g : SAdeleRing F S).2 t‖ = _
    rw [hgv, hcoe]
    exact norm_algebraMap_natGenerator t.val ℓ
  choose R hR hRe using fun t ↦ exists_sLocalFiniteRestriction_eq_phase_pow_mul χ t (y t) (k t) (hy t)
  have hx (w : InfinitePlace F) : ((ContinuousMulEquiv.piUnits ((ContinuousMulEquiv.prodUnits
      (InfiniteAdeleRing F) ((v : S) → v.val.adicCompletion F)) g).1 w : w.Completionˣ) :
        w.Completion) = algebraMap F w.Completion ((natGenerator ℓ : ℕ) : F) := by
    change (g : SAdeleRing F S).1 w = _
    rw [hgw, hcoe]
  have h1 := hprod g
  rw [hg, map_one, harch _ hp0 _ hx] at h1
  have hfin : (∏ t : S with t.val.under (𝓞 ℚ) = ℓ,
      sLocalUniformizerPhase χ t ^ Ideal.ramificationIdx t.val.asIdeal (𝓞 ℚ)) * ∏ t, R t =
      ∏ t : S, b t (y t) := by
    rw [Finset.prod_filter, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun t _ ↦ ?_
    rw [hb', hRe t]
    dsimp only [k]
    split_ifs <;> simp
  refine ⟨∏ t, R t, Finset.prod_induction _ IsOfFinOrder (fun _ _ ↦ IsOfFinOrder.mul)
    IsOfFinOrder.one fun t _ ↦ hR t, ?_⟩
  rw [hfin]
  exact h1.symm

end FiberRelation

section FiberRelationStatement

universe u

open Classical in
/-- Paper: Theorem 7.1.2.3, pp. 317–323 (ERRATA I210, #7279), and Theorem 7.3.3.4, p. 360, with
the coefficient change on p. 349 (#7336). The fibre relation at a rational prime: for one shift
`θ`, at every rational prime `ℓ` whose whole fibre lies in `T` the product over the places
`t ∣ ℓ` of the shifted phases `χ'_t(π_t) q_t^{iθ}`, with the ramification indices `e_t` as
exponents, is a root of unity. No place needs to be unramified, and `θ` does not depend on `ℓ`.
Reconstruction: The core of row (b) of the scope of #7279 in product form, frozen as F1 in the
scope of #7336. `ℓ` is an S-unit with trivial class (`exists_fiber_character_relation`): its
archimedean factor is `ℓ^{iτ₀}`, with `τ₀` from `χ'` on the positive diagonal, its factor at
`t ∣ ℓ` is `χ'_t(π_t)^{e_t}` up to a value at a unit, and its other factors are values at units,
of finite order. By `prod_absNorm_pow_ramificationIdx_eq_pow_finrank` the shifts multiply to
`ℓ^{iτ₀}` for `θ = τ₀ / [F:ℚ]`. When `ℓ` has one place `v`, this is the relation of
`exists_phase_shift_pow_eq_one_of_unique_above`. -/
theorem exists_fiberRelation {F : Type u} [Field F] [NumberField F]
    {T : Finset (HeightOneSpectrum (𝓞 F))} (χ' : PontryaginDual (SIdeleQuotient F T)) :
    ∃ θ : ℝ, ∀ ℓ : HeightOneSpectrum (𝓞 ℚ),
      (∀ t : HeightOneSpectrum (𝓞 F), t.under (𝓞 ℚ) = ℓ → t ∈ T) →
      ∃ N : ℕ, 0 < N ∧
        (∏ t : T with t.val.under (𝓞 ℚ) = ℓ,
          (sLocalUniformizerPhase χ' t *
            ((t.val.asIdeal.absNorm : ℕ) : ℂ) ^ ((θ : ℂ) * Complex.I)) ^
            Ideal.ramificationIdx t.val.asIdeal (𝓞 ℚ)) ^ N = 1 := by
  obtain ⟨τ₀, hrel⟩ := exists_fiber_character_relation χ'
  have hn : 0 < Module.finrank ℚ F := Module.finrank_pos
  have hn' : (Module.finrank ℚ F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  refine ⟨τ₀ / Module.finrank ℚ F, fun ℓ hℓ ↦ ?_⟩
  obtain ⟨R, hR, h1⟩ := hrel ℓ hℓ
  obtain ⟨N, hN0, hRN⟩ := isOfFinOrder_iff_pow_eq_one.mp hR
  refine ⟨N, hN0, ?_⟩
  have hp0 : Rat.HeightOneSpectrum.natGenerator ℓ ≠ 0 :=
    (Rat.HeightOneSpectrum.prime_natGenerator ℓ).ne_zero
  have hshift : ∏ t : T with t.val.under (𝓞 ℚ) = ℓ,
      (((t.val.asIdeal.absNorm : ℕ) : ℂ) ^
        (((τ₀ / Module.finrank ℚ F : ℝ) : ℂ) * Complex.I)) ^
          Ideal.ramificationIdx t.val.asIdeal (𝓞 ℚ) =
      ((Rat.HeightOneSpectrum.natGenerator ℓ : ℕ) : ℂ) ^ ((τ₀ : ℂ) * Complex.I) := by
    calc _ = ∏ t : T with t.val.under (𝓞 ℚ) = ℓ,
          (((t.val.asIdeal.absNorm ^ Ideal.ramificationIdx t.val.asIdeal (𝓞 ℚ) : ℕ) : ℂ) ^
            (((τ₀ / Module.finrank ℚ F : ℝ) : ℂ) * Complex.I)) :=
          Finset.prod_congr rfl fun t _ ↦ (natCast_pow_cpow (by
            have := HeightOneSpectrum.one_lt_absNorm t.val
            omega) _ _).symm
      _ = _ := by
        rw [prod_natCast_cpow_const, prod_absNorm_pow_ramificationIdx_eq_pow_finrank ℓ hℓ,
          natCast_pow_cpow hp0, ← Complex.cpow_nat_mul]
        congr 1
        push_cast
        field_simp
  have hkey : (∏ t : T with t.val.under (𝓞 ℚ) = ℓ,
      (sLocalUniformizerPhase χ' t * ((t.val.asIdeal.absNorm : ℕ) : ℂ) ^
        (((τ₀ / Module.finrank ℚ F : ℝ) : ℂ) * Complex.I)) ^
          Ideal.ramificationIdx t.val.asIdeal (𝓞 ℚ)) * R = 1 := by
    simp_rw [mul_pow]
    rw [Finset.prod_mul_distrib, hshift]
    linear_combination h1
  have hpow := congrArg (· ^ N) hkey
  rwa [mul_pow _ R N, hRN, mul_one, one_pow] at hpow

end FiberRelationStatement

/-! # Contributing places and cross-prime separation (#7279)

The contributing places of Lemma 7.1.2.2, the cross-prime separation of the pole lattices
(`SLocalCrossPrimeSeparation`), its Diophantine form
(`sLocalCrossPrimeSeparation_iff_twoExponential`) and the cases in which it holds. None of them
states or uses the separately summed expansion of `Sec1a_Isolated.lean`. -/

section CrossPrime

variable {F : Type*} [Field F] [NumberField F] {S : Finset (HeightOneSpectrum (𝓞 F))}

local notation "Jₛ" => SIdeleQuotient F S
local notation "normₛ" => sIdeleQuotientNorm F S
local notation "chart(" χ ")" => quasiCharacterNormTwist (G := Jₛ) normₛ
  (isProperMap_sIdeleQuotientNorm F S).continuous
  ((⟨Circle.coeHom, continuous_subtype_val⟩ : Circle →ₜ* ℂ).comp χ)
local notation "Places" => InfinitePlace F ⊕ S

/-! ## Contributing places -/

/-- Paper: Lemma 7.1.2.2, pp. 316–317. Explicit local-pole condition indicating that a place
in `InfinitePlace F ⊕ S` contributes the pole `a` of `sLocalRhoFactor (chart(χ) ·)`.
Deviation: Uses the repaired complex-place sign and shifted finite-place lattice of
`sLocalRhoFactor_poles_iff`. -/
def sLocalPoleContributes (χ : PontryaginDual Jₛ) : Places → ℂ → Prop :=
  Sum.elim
    (fun w a ↦
      (∃ (hw : w.IsReal) (n : ℕ),
        let p := (realLocalEulerParameters w hw
          (sLocalInfiniteRestriction w (chart(χ) 0))).exists.choose
        a = -p.1 - ((2 * n + p.2.val : ℕ) : ℂ)) ∨
      (∃ (hw : w.IsComplex) (n : ℕ),
        let p := (complexLocalEulerParameters w hw
          (sLocalInfiniteRestriction w (chart(χ) 0))).exists.choose
        a = -p.1 - (p.2.natAbs : ℂ) / 2 - (n : ℂ)))
    (fun v a ↦
      ∃ (m : ℤ) (t : ℝ),
        let period := 2 * Real.pi / Real.log (v.val.asIdeal.absNorm : ℝ)
        t ∈ Ico 0 period ∧
          (∀ x : (v.val.adicCompletion F)ˣ,
            sLocalFiniteRestriction v (chart(χ) 0) x =
              ((‖(x : v.val.adicCompletion F)‖ : ℝ) : ℂ) ^ ((t : ℂ) * Complex.I)) ∧
          a = (((m : ℝ) * period - t : ℝ) : ℂ) * Complex.I)

/-- Paper: Lemma 7.1.2.2, pp. 316–317. A complex point is a pole of the S-local correcting
factor if and only if at least one place in `InfinitePlace F ⊕ S` contributes it. -/
theorem sLocalPoleContributes_exists_iff (χ : PontryaginDual Jₛ) (a : ℂ) :
    meromorphicOrderAt (fun z ↦ sLocalRhoFactor (chart(χ) z)) a < 0 ↔
      ∃ v : Places, sLocalPoleContributes χ v a := by
  refine (sLocalRhoFactor_poles_iff χ a).trans ?_
  constructor
  · rintro (⟨w, hw, n, h⟩ | ⟨w, hw, n, h⟩ | ⟨v, m, t, h⟩)
    · exact ⟨Sum.inl w, Or.inl ⟨hw, n, h⟩⟩
    · exact ⟨Sum.inl w, Or.inr ⟨hw, n, h⟩⟩
    · exact ⟨Sum.inr v, m, t, h⟩
  · rintro ⟨w | v, h⟩
    · rcases h with ⟨hw, n, h⟩ | ⟨hw, n, h⟩
      · exact Or.inl ⟨w, hw, n, h⟩
      · exact Or.inr (Or.inl ⟨w, hw, n, h⟩)
    · exact Or.inr (Or.inr ⟨v, h⟩)

/-- Paper: Lemma 7.1.2.2(2), p. 317. At a finite place, the explicit lattice condition agrees
with having a pole of the restricted finite local Tate factor. -/
theorem sLocalPoleContributes_finite_iff_tateFactor (χ : PontryaginDual Jₛ) (v : S) (a : ℂ) :
    sLocalPoleContributes χ (Sum.inr v) a ↔
      meromorphicOrderAt
        (fun z ↦ finiteLocalTateFactor v.val (sLocalFiniteRestriction v (chart(χ) z))) a < 0 := by
  obtain ⟨π, hπ, h⟩ := sLocalRhoFactor_poles_iff_finite χ v
  have hψ : ∀ x : (v.val.adicCompletion F)ˣ, ‖sLocalFiniteRestriction v (chart(χ) 0) x‖ = 1 := by
    intro x
    change ‖((χ _ : Circle) : ℂ) * _ ^ (0 : ℂ)‖ = 1
    rw [Complex.cpow_zero, mul_one, Circle.norm_coe]
  rw [(h a).2.1]
  exact (sLocalRhoFactor_poles_iff_finite_explicit v.val _ hψ π hπ a).symm

/-- Paper: Lemma 7.1.2.2(1), p. 317. At a real archimedean place, the explicit condition agrees
with having a pole of the restricted infinite local Tate factor. -/
theorem sLocalPoleContributes_real_iff_tateFactor (χ : PontryaginDual Jₛ)
    (w : InfinitePlace F) (hw : w.IsReal) (a : ℂ) :
    sLocalPoleContributes χ (Sum.inl w) a ↔
      meromorphicOrderAt
        (fun z ↦ infiniteLocalTateFactor w (sLocalInfiniteRestriction w (chart(χ) z))) a < 0 := by
  rw [(sLocalRhoFactor_poles_iff_real χ w hw a).2.1]
  constructor
  · rintro (⟨_, n, h⟩ | ⟨hc, _⟩)
    · exact ⟨n, h⟩
    · exact absurd hw (InfinitePlace.not_isReal_iff_isComplex.mpr hc)
  · rintro ⟨n, h⟩
    exact Or.inl ⟨hw, n, h⟩

/-! ## Cross-prime separation and its Diophantine form -/

/-- Reconstruction: Cross-prime separation of the pole lattices. At every pole contributed by a
finite place `v ∈ S`, the reciprocal local factor of a place `w ∈ S` over a different rational
prime is either zero or bounded below by an inverse polynomial in the height of the pole.
It is reconstructed from the obstruction of ERRATA I210; by
`sLocalHomogeneousAdelicTheta_nonpolarSeparatePlaceExpansionFor_iff_separation` it is equivalent
to the separately summed expansion at a nonpolar edge. -/
def SLocalCrossPrimeSeparation (χ : PontryaginDual Jₛ) : Prop :=
  ∀ v w : S, v.val.under (𝓞 ℚ) ≠ w.val.under (𝓞 ℚ) →
    ∃ (c : ℝ) (d : ℕ), 0 < c ∧ ∀ a : ℂ, sLocalPoleContributes χ (Sum.inr v) a →
      (finiteLocalTateFactor w.val (sLocalFiniteRestriction w (chart(χ) a)))⁻¹ ≠ 0 →
      c / (1 + ‖a‖) ^ d ≤
        ‖(finiteLocalTateFactor w.val (sLocalFiniteRestriction w (chart(χ) a)))⁻¹‖

/-- Paper: Theorem 7.1.2.3, pp. 317–323 (ERRATA I210), and Theorem 7.3.3.4, p. 360, with the
coefficient change on p. 349 (#7336). Cross-prime separation for one ordered pair of finite
places: at every pole contributed by `v`, the reciprocal local factor of `w` is zero or bounded
below by an inverse polynomial in the height of the pole.
Reconstruction: The body of `SLocalCrossPrimeSeparation` for one pair
(`sLocalCrossPrimeSeparation_iff_forall_pairSeparation`); its Diophantine form is
`sLocalPairSeparation_iff_twoExponential`. The link to #7336 uses it for one pair only
(`otherPrime_bound_of_pairSeparation`, `Sec3b_Isolated.lean`). -/
def SLocalPairSeparation (χ : PontryaginDual Jₛ) (v w : S) : Prop :=
  ∃ (c : ℝ) (d : ℕ), 0 < c ∧ ∀ a : ℂ, sLocalPoleContributes χ (Sum.inr v) a →
    (finiteLocalTateFactor w.val (sLocalFiniteRestriction w (chart(χ) a)))⁻¹ ≠ 0 →
    c / (1 + ‖a‖) ^ d ≤
      ‖(finiteLocalTateFactor w.val (sLocalFiniteRestriction w (chart(χ) a)))⁻¹‖

/-- Paper: Theorem 7.1.2.3, pp. 317–323 (ERRATA I210). Cross-prime separation is separation of
every ordered pair of finite places over distinct rational primes.
Reconstruction: Unfolds `SLocalCrossPrimeSeparation` (#7279, #7336). -/
theorem sLocalCrossPrimeSeparation_iff_forall_pairSeparation (χ : PontryaginDual Jₛ) :
    SLocalCrossPrimeSeparation χ ↔
      ∀ v w : S, v.val.under (𝓞 ℚ) ≠ w.val.under (𝓞 ℚ) → SLocalPairSeparation χ v w :=
  Iff.rfl

/-- Paper: Lemma 7.1.2.2(2), p. 317. A finite place contributes the pole `a` exactly when
it is unramified and `χ_v(π_v) q_v^{-a} = 1`. -/
theorem sLocalPoleContributes_finite_iff_phase (χ : PontryaginDual Jₛ) (v : S) (a : ℂ) :
    sLocalPoleContributes χ (Sum.inr v) a ↔ SLocalUnramifiedAt χ v ∧
      sLocalUniformizerPhase χ v * ((v.val.asIdeal.absNorm : ℕ) : ℂ) ^ (-a) = 1 := by
  rw [sLocalPoleContributes_finite_iff_tateFactor]
  obtain ⟨π, hπ, h⟩ := sLocalRhoFactor_poles_iff_finite χ v
  rw [(h a).2.1]
  refine and_congr_right fun hU ↦ ?_
  rw [sLocalFiniteRestriction_eq_phase χ v hU π hπ, hπ, ofReal_inv_natCast_cpow]

/-- Paper: Theorem 7.1.2.3, pp. 317–323. Separation is vacuous when all finite places of `S` lie
over one rational prime.
Reconstruction: The single-prime case of `SLocalCrossPrimeSeparation` (#7279). -/
theorem sLocalCrossPrimeSeparation_of_same_prime (χ : PontryaginDual Jₛ)
    (hsame : ∀ v w : S, v.val.under (𝓞 ℚ) = w.val.under (𝓞 ℚ)) :
    SLocalCrossPrimeSeparation χ :=
  fun v w hne ↦ absurd (hsame v w) hne

/-! ### The local Tate factor along the chart -/

/-- The local Tate factor of `w` along the norm-twist chart of `χ`. -/
private def tateAt (χ : PontryaginDual Jₛ) (w : S) (z : ℂ) : ℂ :=
  finiteLocalTateFactor w.val (sLocalFiniteRestriction w (chart(χ) z))

open Classical in
/-- The reciprocal local Euler factor of `w` along the chart (one when ramified). -/
private def eulerAt (χ : PontryaginDual Jₛ) (w : S) (z : ℂ) : ℂ :=
  if SLocalUnramifiedAt χ w then
    1 - sLocalUniformizerPhase χ w * ((w.val.asIdeal.absNorm : ℕ) : ℂ) ^ (-z) else 1

/-- The restricted character at a finite place is a unitary chart of the local field. -/
private theorem exists_unitary_finite_chart (χ : PontryaginDual Jₛ) (v : S) :
    ∃ η : PontryaginDual (v.val.adicCompletion F)ˣ, ∀ z : ℂ,
      sLocalFiniteRestriction v (chart(χ) z) =
        quasiCharacterNormTwist
          (Units.map nnNormHom.toMonoidHom : (v.val.adicCompletion F)ˣ →* ℝ≥0ˣ)
          (continuous_finiteLocalModule v.val)
          ((⟨Circle.coeHom, continuous_subtype_val⟩ : Circle →ₜ* ℂ).comp η) z := by
  let ψ := sLocalFiniteRestriction v (chart(χ) 0)
  have hψ (g : (v.val.adicCompletion F)ˣ) : ‖ψ g‖ = 1 := by
    change ‖((χ _ : Circle) : ℂ) * _ ^ (0 : ℂ)‖ = 1
    rw [Complex.cpow_zero, mul_one, Circle.norm_coe]
  let η : (v.val.adicCompletion F)ˣ →ₜ* Circle :=
    { toFun := fun g ↦ ⟨ψ g, mem_sphere_zero_iff_norm.mpr (hψ g)⟩
      map_one' := Circle.ext (map_one ψ)
      map_mul' := fun x y ↦ Circle.ext (map_mul ψ x y)
      continuous_toFun := Continuous.subtype_mk (map_continuous ψ) _ }
  refine ⟨η, fun z ↦ ?_⟩
  ext g
  rw [sLocalFiniteRestriction_chart_apply]
  rfl

/-- The local Tate factor along the chart is meromorphic in normal form. -/
private theorem meromorphicNFOn_tateAt (χ : PontryaginDual Jₛ) (w : S) :
    MeromorphicNFOn (tateAt χ w) univ := by
  obtain ⟨η, hη⟩ := exists_unitary_finite_chart χ w
  have h := (finiteLocalTateFactor_spec w.val).1 η
  have he : tateAt χ w = fun s ↦ finiteLocalTateFactor w.val (quasiCharacterNormTwist
      (Units.map nnNormHom.toMonoidHom : (w.val.adicCompletion F)ˣ →* ℝ≥0ˣ)
      (continuous_finiteLocalModule w.val)
      ((⟨Circle.coeHom, continuous_subtype_val⟩ : Circle →ₜ* ℂ).comp η) s) :=
    funext fun z ↦ congrArg _ (hη z)
  rw [he]
  exact h

/-- Poles of the local Tate factor along the chart. -/
private theorem meromorphicOrderAt_tateAt_neg_iff (χ : PontryaginDual Jₛ) (w : S) (a : ℂ) :
    meromorphicOrderAt (tateAt χ w) a < 0 ↔ SLocalUnramifiedAt χ w ∧
      sLocalUniformizerPhase χ w * ((w.val.asIdeal.absNorm : ℕ) : ℂ) ^ (-a) = 1 :=
  (sLocalPoleContributes_finite_iff_tateFactor χ w a).symm.trans
    (sLocalPoleContributes_finite_iff_phase χ w a)

/-- In the closed left half-plane the local Tate factor has order zero or minus one. -/
private theorem meromorphicOrderAt_tateAt_of_re_nonpos (χ : PontryaginDual Jₛ) (w : S) {a : ℂ}
    (ha : a.re ≤ 0) :
    meromorphicOrderAt (tateAt χ w) a = 0 ∨ meromorphicOrderAt (tateAt χ w) a = -1 := by
  obtain ⟨π, hπ, h⟩ := sLocalRhoFactor_poles_iff_finite χ w
  exact (h a).2.2.2 ha

open Classical in
/-- The reciprocal Euler factor vanishes exactly at the poles of the local Tate factor. -/
private theorem eulerAt_eq_zero_iff (χ : PontryaginDual Jₛ) (w : S) (a : ℂ) :
    eulerAt χ w a = 0 ↔ SLocalUnramifiedAt χ w ∧
      sLocalUniformizerPhase χ w * ((w.val.asIdeal.absNorm : ℕ) : ℂ) ^ (-a) = 1 := by
  unfold eulerAt
  split_ifs with hU
  · rw [sub_eq_zero, eq_comm]
    exact ⟨fun h ↦ ⟨hU, h⟩, fun h ↦ h.2⟩
  · exact ⟨fun h ↦ absurd h one_ne_zero, fun h ↦ absurd h.1 hU⟩

open Classical in
/-- The reciprocal Euler factor as an exponential polynomial. -/
private theorem eulerAt_eq_exp (χ : PontryaginDual Jₛ) (w : S) :
    eulerAt χ w = fun z ↦ if SLocalUnramifiedAt χ w then
      1 - sLocalUniformizerPhase χ w *
        Complex.exp (-(Real.log (w.val.asIdeal.absNorm : ℕ) : ℂ) * z) else 1 := by
  funext z
  unfold eulerAt
  rw [natCast_cpow_neg_eq_exp (by have := HeightOneSpectrum.one_lt_absNorm w.val; omega)]

/-- The reciprocal Euler factor is entire. -/
private theorem analyticAt_eulerAt (χ : PontryaginDual Jₛ) (w : S) (a : ℂ) :
    AnalyticAt ℂ (eulerAt χ w) a := by
  rw [eulerAt_eq_exp]
  split_ifs
  · fun_prop
  · fun_prop

/-- `q ^ (n · 2π i / log q) = 1` for every integral power `q ^ k`. -/
private theorem cpow_period {q : ℕ} (hq : 1 < q) (k n : ℤ) :
    ((((q : ℝ) ^ k : ℝ)) : ℂ) ^ ((((n : ℝ) * (2 * Real.pi / Real.log q) : ℝ) : ℂ) * Complex.I)
      = 1 := by
  have hq0 : (0 : ℝ) < q := by positivity
  have hL : Real.log q ≠ 0 := (Real.log_pos (by exact_mod_cast hq)).ne'
  have hpos : (0 : ℝ) < (q : ℝ) ^ k := zpow_pos hq0 k
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hpos.ne'), ← Complex.ofReal_log hpos.le,
    Real.log_zpow]
  have : ((((k : ℝ) * Real.log q : ℝ)) : ℂ) *
      ((((n : ℝ) * (2 * Real.pi / Real.log q) : ℝ) : ℂ) * Complex.I) =
      ((k * n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    generalize Real.log q = L at hL ⊢
    have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL
    push_cast
    field_simp
  rw [this, Complex.exp_int_mul_two_pi_mul_I]

/-- The restricted character is periodic in the chart exponent, with period `2π i / log q_v`. -/
private theorem sLocalFiniteRestriction_add_period (χ : PontryaginDual Jₛ) (v : S) (z : ℂ)
    (n : ℤ) :
    sLocalFiniteRestriction v (chart(χ) (z + ((((n : ℝ) *
      (2 * Real.pi / Real.log ((v.val.asIdeal.absNorm : ℕ) : ℝ))) : ℝ) : ℂ) * Complex.I)) =
      sLocalFiniteRestriction v (chart(χ) z) := by
  ext g
  rw [sLocalFiniteRestriction_chart_apply, sLocalFiniteRestriction_chart_apply (z := z)]
  have hq := HeightOneSpectrum.one_lt_absNorm v.val
  have hg : ‖(g : v.val.adicCompletion F)‖ = ((v.val.asIdeal.absNorm : ℕ) : ℝ) ^
      (WithZero.log (Valued.v (g : v.val.adicCompletion F))) :=
    norm_adicCompletion_eq_zpow (F := F) v.val g.ne_zero
  have hg0 : ((‖(g : v.val.adicCompletion F)‖ : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast norm_ne_zero_iff.mpr g.ne_zero
  rw [Complex.cpow_add _ _ hg0, hg, cpow_period hq, mul_one]

/-- The local Tate factor is periodic along the chart. -/
private theorem tateAt_add_period (χ : PontryaginDual Jₛ) (w : S) (z : ℂ) (n : ℤ) :
    tateAt χ w (z + ((((n : ℝ) *
      (2 * Real.pi / Real.log ((w.val.asIdeal.absNorm : ℕ) : ℝ))) : ℝ) : ℂ) * Complex.I) =
      tateAt χ w z := by
  unfold tateAt
  rw [sLocalFiniteRestriction_add_period]

/-- The reciprocal Euler factor is periodic along the chart. -/
private theorem eulerAt_add_period (χ : PontryaginDual Jₛ) (w : S) (z : ℂ) (n : ℤ) :
    eulerAt χ w (z + ((((n : ℝ) *
      (2 * Real.pi / Real.log ((w.val.asIdeal.absNorm : ℕ) : ℝ))) : ℝ) : ℂ) * Complex.I) =
      eulerAt χ w z := by
  unfold eulerAt
  split_ifs
  · congr 2
    have hq := HeightOneSpectrum.one_lt_absNorm w.val
    have hq0 : ((w.val.asIdeal.absNorm : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : _ ≠ 0)
    rw [neg_add, Complex.cpow_add _ _ hq0]
    have hc : -(((((n : ℝ) * (2 * Real.pi / Real.log ((w.val.asIdeal.absNorm : ℕ) : ℝ))) : ℝ) :
        ℂ) * Complex.I) = (((((-n : ℤ) : ℝ) *
          (2 * Real.pi / Real.log ((w.val.asIdeal.absNorm : ℕ) : ℝ))) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    have h1 := cpow_period hq 1 (-n)
    rw [zpow_one, Complex.ofReal_natCast] at h1
    rw [hc, h1, mul_one]
  · rfl

/-- The product of the local Tate factor and the reciprocal Euler factor has order zero on the
imaginary axis. -/
private theorem meromorphicOrderAt_tateAt_mul_eulerAt (χ : PontryaginDual Jₛ) (w : S) {a : ℂ}
    (ha : a.re = 0) :
    meromorphicOrderAt (tateAt χ w * eulerAt χ w) a = 0 := by
  have hT := (meromorphicNFOn_tateAt χ w) (mem_univ a)
  have hE := analyticAt_eulerAt χ w a
  rw [meromorphicOrderAt_mul hT.meromorphicAt hE.meromorphicAt]
  rcases meromorphicOrderAt_tateAt_of_re_nonpos χ w ha.le with h0 | h1
  · rw [h0, zero_add, hE.meromorphicOrderAt_eq]
    have hne : eulerAt χ w a ≠ 0 := fun hz ↦ by
      have := (meromorphicOrderAt_tateAt_neg_iff χ w a).mpr ((eulerAt_eq_zero_iff χ w a).mp hz)
      rw [h0] at this
      exact lt_irrefl _ this
    rw [hE.analyticOrderAt_eq_zero.mpr hne]
    rfl
  · rw [h1, hE.meromorphicOrderAt_eq]
    have hneg : meromorphicOrderAt (tateAt χ w) a < 0 := by rw [h1]; decide
    obtain ⟨hU, hβ⟩ := (meromorphicOrderAt_tateAt_neg_iff χ w a).mp hneg
    have hz : eulerAt χ w a = 0 := (eulerAt_eq_zero_iff χ w a).mpr ⟨hU, hβ⟩
    have hLr : Real.log ((w.val.asIdeal.absNorm : ℕ) : ℝ) ≠ 0 := by
      have := HeightOneSpectrum.one_lt_absNorm w.val
      exact (Real.log_pos (by exact_mod_cast this)).ne'
    set L : ℂ := (Real.log (w.val.asIdeal.absNorm : ℕ) : ℂ)
    have hL : L ≠ 0 := Complex.ofReal_ne_zero.mpr hLr
    set β := sLocalUniformizerPhase χ w
    have hβ' : β * Complex.exp (-L * a) = 1 := by
      rwa [natCast_cpow_neg_eq_exp (by have := HeightOneSpectrum.one_lt_absNorm w.val; omega)]
        at hβ
    have hfun : eulerAt χ w = fun z ↦ 1 - β * Complex.exp (-L * z) := by
      rw [eulerAt_eq_exp]; funext z; simp only [hU, ↓reduceIte]; rfl
    have h1d : HasDerivAt (fun z : ℂ ↦ -L * z) (-L) a := by
      simpa using (hasDerivAt_id a).const_mul (-L)
    have hd : HasDerivAt (eulerAt χ w) (-(β * (Complex.exp (-L * a) * (-L)))) a := by
      rw [hfun]; exact (h1d.cexp.const_mul β).const_sub 1
    have hder : deriv (eulerAt χ w) a ≠ 0 := by
      rw [hd.deriv]
      have : -(β * (Complex.exp (-L * a) * (-L))) = L * (β * Complex.exp (-L * a)) := by ring
      rw [this, hβ', mul_one]
      exact hL
    rw [hE.analyticOrderAt_eq_one_of_zero_deriv_ne_zero hz hder]
    rfl

/-- On the imaginary axis away from its poles, the local Tate factor is nonzero. -/
private theorem tateAt_ne_zero (χ : PontryaginDual Jₛ) (w : S) {a : ℂ} (ha : a.re = 0)
    (hE : eulerAt χ w a ≠ 0) : tateAt χ w a ≠ 0 := by
  have hT := (meromorphicNFOn_tateAt χ w) (mem_univ a)
  apply hT.meromorphicOrderAt_eq_zero_iff.mp
  rcases meromorphicOrderAt_tateAt_of_re_nonpos χ w ha.le with h0 | h1
  · exact h0
  · have hneg : meromorphicOrderAt (tateAt χ w) a < 0 := by rw [h1]; decide
    exact absurd ((eulerAt_eq_zero_iff χ w a).mpr
      ((meromorphicOrderAt_tateAt_neg_iff χ w a).mp hneg)) hE

/-- At a pole on the imaginary axis the local Tate factor (in normal form) vanishes. -/
private theorem eulerAt_ne_zero_of_tateAt_inv_ne_zero (χ : PontryaginDual Jₛ) (w : S) {a : ℂ}
    (h : (tateAt χ w a)⁻¹ ≠ 0) : eulerAt χ w a ≠ 0 := by
  intro hz
  have hT := (meromorphicNFOn_tateAt χ w) (mem_univ a)
  have hneg := (meromorphicOrderAt_tateAt_neg_iff χ w a).mpr ((eulerAt_eq_zero_iff χ w a).mp hz)
  have h0 : tateAt χ w a = 0 := by
    by_contra hne
    have hne' := hT.meromorphicOrderAt_eq_zero_iff.mpr hne
    rw [hne'] at hneg
    exact lt_irrefl _ hneg
  exact h (by rw [h0, inv_zero])

/-- Bounds above and below for `tateAt * eulerAt` on the imaginary axis, by periodicity and
compactness of one period. -/
private theorem exists_bounds_tateAt_mul_eulerAt (χ : PontryaginDual Jₛ) (w : S) :
    ∃ m M : ℝ, 0 < m ∧ ∀ a : ℂ, a.re = 0 → eulerAt χ w a ≠ 0 →
      m ≤ ‖tateAt χ w a * eulerAt χ w a‖ ∧ ‖tateAt χ w a * eulerAt χ w a‖ ≤ M := by
  have hq := HeightOneSpectrum.one_lt_absNorm w.val
  set P : ℝ := 2 * Real.pi / Real.log ((w.val.asIdeal.absNorm : ℕ) : ℝ) with hPdef
  have hP : 0 < P := div_pos (by positivity) (Real.log_pos (by exact_mod_cast hq))
  let H := tateAt χ w * eulerAt χ w
  have hHmer : MeromorphicOn H univ := fun z _ ↦
    ((meromorphicNFOn_tateAt χ w) (mem_univ z)).meromorphicAt.mul
      (analyticAt_eulerAt χ w z).meromorphicAt
  let G := toMeromorphicNFOn H univ
  have hGan (y : ℝ) : AnalyticAt ℂ G ((y : ℂ) * Complex.I) ∧ G ((y : ℂ) * Complex.I) ≠ 0 := by
    have hre : ((y : ℂ) * Complex.I).re = 0 := by simp
    have hord := meromorphicOrderAt_tateAt_mul_eulerAt χ w hre
    have hm := hHmer _ (mem_univ ((y : ℂ) * Complex.I))
    have heq := toMeromorphicNFOn_eq_toMeromorphicNFAt_on_nhds hHmer
      (mem_univ ((y : ℂ) * Complex.I))
    refine ⟨?_, ?_⟩
    · exact (hm.meromorphicOrderAt_nonneg_iff_analyticAt_toMeromorphicNFAt.mp
        hord.symm.le).congr heq.symm
    · show toMeromorphicNFOn H univ _ ≠ 0
      rw [toMeromorphicNFOn_eq_toMeromorphicNFAt hHmer (mem_univ _)]
      exact hm.meromorphicOrderAt_eq_zero_iff_toMeromorphicNFAt_ne_zero.mp hord
  have hGH (a : ℂ) (ha : AnalyticAt ℂ H a) : G a = H a := by
    show toMeromorphicNFOn H univ a = H a
    rw [toMeromorphicNFOn_eq_toMeromorphicNFAt hHmer (mem_univ a),
      toMeromorphicNFAt_eq_self.mpr ha.meromorphicNFAt]
  have hHan (a : ℂ) (ha : a.re = 0) (hE : eulerAt χ w a ≠ 0) : AnalyticAt ℂ H a := by
    have hT := (meromorphicNFOn_tateAt χ w) (mem_univ a)
    have hord : 0 ≤ meromorphicOrderAt (tateAt χ w) a := by
      rw [hT.meromorphicOrderAt_eq_zero_iff.mpr (tateAt_ne_zero χ w ha hE)]
    exact (hT.meromorphicOrderAt_nonneg_iff_analyticAt.mp hord).mul (analyticAt_eulerAt χ w a)
  let φ : ℝ → ℂ := fun y ↦ G ((y : ℂ) * Complex.I)
  have hφ : ContinuousOn φ (Icc 0 P) := fun y _ ↦ by
    have hc : ContinuousAt (fun t : ℝ ↦ (t : ℂ) * Complex.I) y := by fun_prop
    exact (ContinuousAt.comp (g := G) (f := fun t : ℝ ↦ (t : ℂ) * Complex.I)
      (hGan y).1.continuousAt hc).continuousWithinAt
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ
  obtain ⟨y₀, hy₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hP.le) hφ.norm
  refine ⟨‖φ y₀‖, M, norm_pos_iff.mpr (hGan y₀).2, fun a ha hE ↦ ?_⟩
  set k : ℤ := ⌊a.im / P⌋
  set y : ℝ := a.im - k * P
  have hy : y ∈ Icc 0 P := by
    have h1 := Int.floor_le (a.im / P)
    have h2 := Int.lt_floor_add_one (a.im / P)
    constructor
    · have := (le_div_iff₀ hP).mp h1
      simp only [y]; linarith
    · have := (div_lt_iff₀ hP).mp h2
      simp only [y]; nlinarith
  have ha' : a = (y : ℂ) * Complex.I + ((((k : ℝ) * P) : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [y, ha]
  have hHa : H a = H ((y : ℂ) * Complex.I) := by
    change tateAt χ w a * eulerAt χ w a = _
    rw [ha', tateAt_add_period, eulerAt_add_period]
    rfl
  have hE' : eulerAt χ w ((y : ℂ) * Complex.I) ≠ 0 := by
    rwa [ha', eulerAt_add_period] at hE
  change ‖φ y₀‖ ≤ ‖H a‖ ∧ ‖H a‖ ≤ M
  rw [hHa, ← hGH _ (hHan _ (by simp) hE')]
  exact ⟨isMinOn_iff.mp hmin y hy, hM y hy⟩

/-- A pole contributed by a unimodular phase lies on the imaginary axis. -/
private theorem re_eq_zero_of_phase_mul_cpow_eq_one {β : ℂ} (hβ : ‖β‖ = 1) {q : ℕ} (hq : 1 < q)
    {s : ℂ} (h : β * (q : ℂ) ^ (-s) = 1) : s.re = 0 := by
  have hn := congrArg norm h
  rw [norm_mul, hβ, one_mul, norm_one, Complex.norm_natCast_cpow_of_pos (by omega),
    Complex.neg_re] at hn
  have hq1 : (1 : ℝ) < q := by exact_mod_cast hq
  have hlog := congrArg Real.log hn
  rw [Real.log_rpow (by linarith), Real.log_one] at hlog
  have := Real.log_pos hq1
  have : -s.re = 0 := by
    rcases mul_eq_zero.mp hlog with h | h
    · exact h
    · linarith
  linarith

/-- Paper: Theorem 7.1.2.3, pp. 317–323, and ERRATA I210; Theorem 7.3.3.4, p. 360, with p. 349
(#7336). Separation of one ordered pair of finite places is the two-exponential separation of
their local phases `χ_v(π_v)`, `χ_w(π_w)` when both places are unramified.
Reconstruction: The Diophantine form of `SLocalPairSeparation` (#7279). On `Re z = 0` the
reciprocal local factor at `w` is comparable to `1 - χ_w(π_w) q_w^{-z}`: their quotient is
periodic, continuous and zero-free. When `v` is ramified it contributes no pole, and when `w` is
ramified its reciprocal local factor is bounded below on `Re z = 0`. -/
theorem sLocalPairSeparation_iff_twoExponential (χ : PontryaginDual Jₛ) (v w : S) :
    SLocalPairSeparation χ v w ↔ (SLocalUnramifiedAt χ v → SLocalUnramifiedAt χ w →
      TwoExponentialSeparation v.val.asIdeal.absNorm w.val.asIdeal.absNorm
        (sLocalUniformizerPhase χ v) (sLocalUniformizerPhase χ w)) := by
  classical
  constructor
  · intro hsep hUv hUw
    obtain ⟨c, d, hc, hb⟩ := hsep
    obtain ⟨m, M, hm, hbd⟩ := exists_bounds_tateAt_mul_eulerAt χ w
    refine ⟨c * m, d, mul_pos hc hm, fun s hs hne ↦ ?_⟩
    have hre : s.re = 0 := re_eq_zero_of_phase_mul_cpow_eq_one (norm_sLocalUniformizerPhase χ v)
      (HeightOneSpectrum.one_lt_absNorm v.val) hs
    have hEw : eulerAt χ w s = 1 - sLocalUniformizerPhase χ w *
        ((w.val.asIdeal.absNorm : ℕ) : ℂ) ^ (-s) := by
      unfold eulerAt; simp only [hUw, ↓reduceIte]
    have hE : eulerAt χ w s ≠ 0 := hEw ▸ hne
    have hT := tateAt_ne_zero χ w hre hE
    have hcontrib : sLocalPoleContributes χ (Sum.inr v) s :=
      (sLocalPoleContributes_finite_iff_phase χ v s).mpr ⟨hUv, hs⟩
    have hb' := hb s hcontrib (inv_ne_zero hT)
    change c / (1 + ‖s‖) ^ d ≤ ‖(tateAt χ w s)⁻¹‖ at hb'
    obtain ⟨hlow, -⟩ := hbd s hre hE
    have hTE : 0 < ‖tateAt χ w s * eulerAt χ w s‖ := hm.trans_le hlow
    have hinv : ‖(tateAt χ w s)⁻¹‖ = ‖eulerAt χ w s‖ / ‖tateAt χ w s * eulerAt χ w s‖ := by
      rw [norm_inv, norm_mul]
      field_simp [norm_ne_zero_iff.mpr hE]
    rw [hinv, le_div_iff₀ hTE] at hb'
    rw [← hEw, mul_div_right_comm]
    calc c / (1 + ‖s‖) ^ d * m ≤ c / (1 + ‖s‖) ^ d * ‖tateAt χ w s * eulerAt χ w s‖ :=
          mul_le_mul_of_nonneg_left hlow (by positivity)
      _ ≤ ‖eulerAt χ w s‖ := hb'
  · intro h
    by_cases hUv : SLocalUnramifiedAt χ v
    swap
    · exact ⟨1, 0, one_pos, fun a ha _ ↦
        absurd ((sLocalPoleContributes_finite_iff_phase χ v a).mp ha).1 hUv⟩
    obtain ⟨m, M, hm, hbd⟩ := exists_bounds_tateAt_mul_eulerAt χ w
    set M' := max M 1
    have hM' : 0 < M' := lt_of_lt_of_le one_pos (le_max_right _ _)
    have hkey (a : ℂ) (ha : sLocalPoleContributes χ (Sum.inr v) a)
        (hT : (tateAt χ w a)⁻¹ ≠ 0) :
        eulerAt χ w a ≠ 0 ∧ ‖eulerAt χ w a‖ / M' ≤ ‖(tateAt χ w a)⁻¹‖ := by
      have hre : a.re = 0 := re_eq_zero_of_phase_mul_cpow_eq_one
        (norm_sLocalUniformizerPhase χ v) (HeightOneSpectrum.one_lt_absNorm v.val)
        ((sLocalPoleContributes_finite_iff_phase χ v a).mp ha).2
      have hE := eulerAt_ne_zero_of_tateAt_inv_ne_zero χ w hT
      obtain ⟨hlow, hup⟩ := hbd a hre hE
      have hTE : 0 < ‖tateAt χ w a * eulerAt χ w a‖ := hm.trans_le hlow
      refine ⟨hE, ?_⟩
      have hinv : ‖(tateAt χ w a)⁻¹‖ =
          ‖eulerAt χ w a‖ / ‖tateAt χ w a * eulerAt χ w a‖ := by
        rw [norm_inv, norm_mul]
        field_simp [norm_ne_zero_iff.mpr hE]
      rw [hinv]
      exact div_le_div_of_nonneg_left (norm_nonneg _) hTE (hup.trans (le_max_left _ _))
    by_cases hUw : SLocalUnramifiedAt χ w
    · obtain ⟨c, d, hc, hb⟩ := h hUv hUw
      refine ⟨c / M', d, div_pos hc hM', fun a ha hT ↦ ?_⟩
      obtain ⟨hE, hle⟩ := hkey a ha hT
      have hEw : eulerAt χ w a = 1 - sLocalUniformizerPhase χ w *
          ((w.val.asIdeal.absNorm : ℕ) : ℂ) ^ (-a) := by
        unfold eulerAt; simp only [hUw, ↓reduceIte]
      have hb' := hb a ((sLocalPoleContributes_finite_iff_phase χ v a).mp ha).2 (hEw ▸ hE)
      rw [← hEw] at hb'
      change c / M' / (1 + ‖a‖) ^ d ≤ ‖(tateAt χ w a)⁻¹‖
      refine le_trans ?_ hle
      rw [div_div, mul_comm, ← div_div]
      exact div_le_div_of_nonneg_right hb' hM'.le
    · refine ⟨1 / M', 0, div_pos one_pos hM', fun a ha hT ↦ ?_⟩
      obtain ⟨-, hle⟩ := hkey a ha hT
      have hEw : eulerAt χ w a = 1 := by unfold eulerAt; simp only [hUw, ↓reduceIte]
      rw [hEw, norm_one] at hle
      change 1 / M' / (1 + ‖a‖) ^ 0 ≤ ‖(tateAt χ w a)⁻¹‖
      rw [pow_zero, div_one]
      exact hle

/-- Paper: Theorem 7.1.2.3, pp. 317–323, and ERRATA I210. Cross-prime separation is the
two-exponential separation of the local phases `χ_v(π_v)`, for every pair of unramified places
over distinct rational primes.
Reconstruction: The Diophantine form of `SLocalCrossPrimeSeparation` (#7279), pair by pair
(`sLocalPairSeparation_iff_twoExponential`). -/
theorem sLocalCrossPrimeSeparation_iff_twoExponential (χ : PontryaginDual Jₛ) :
    SLocalCrossPrimeSeparation χ ↔ ∀ v w : S, v.val.under (𝓞 ℚ) ≠ w.val.under (𝓞 ℚ) →
      SLocalUnramifiedAt χ v → SLocalUnramifiedAt χ w →
      TwoExponentialSeparation v.val.asIdeal.absNorm w.val.asIdeal.absNorm
        (sLocalUniformizerPhase χ v) (sLocalUniformizerPhase χ w) := by
  rw [sLocalCrossPrimeSeparation_iff_forall_pairSeparation]
  exact forall₂_congr fun v w ↦
    imp_congr_right fun _ ↦ sLocalPairSeparation_iff_twoExponential χ v w

/-! ### Roots of unity after one shift, finite order, `ℚ` and the open input -/

/-- Paper: Theorem 7.1.2.3, pp. 317–323, and ERRATA I210 (#7279). After one common imaginary
shift `q_v^{iτ}`, the phase `χ_v(π_v)` of every unramified finite place of `S` is a root of unity.
It holds when the norm-one part of `χ` has finite order
(`sLocalRootOfUnityPhases_of_isOfFinOrder`), over `ℚ` for every unitary character
(`sLocalRootOfUnityPhases_rat`) and when every unramified finite place of `S` is the only place of
`F` above its rational prime (`sLocalRootOfUnityPhases_of_unique_above`), and it gives separation
by Baker's theorem
(`sLocalCrossPrimeSeparation_of_rootOfUnityPhases`).
Reconstruction: The class of characters that Baker's theorem for two logarithms reaches: the
condition is invariant under a common shift, and the two-exponential determinant of
`sLocalCrossPrimeSeparation_iff_twoExponential` is a linear form in logarithms with algebraic
coefficients when both phases are roots of unity. Reconstructed from the scope of #7279. -/
def SLocalRootOfUnityPhases (χ : PontryaginDual Jₛ) : Prop :=
  ∃ τ : ℝ, ∀ v : S, SLocalUnramifiedAt χ v → ∃ N : ℕ, 0 < N ∧
    (sLocalUniformizerPhase χ v *
      ((v.val.asIdeal.absNorm : ℕ) : ℂ) ^ ((τ : ℂ) * Complex.I)) ^ N = 1

/-- Paper: Theorem 7.1.2.3, pp. 317–323, and ERRATA I210. Separation holds when the phases are
roots of unity after one common shift.
Reconstruction: Baker's theorem (`twoExponentialSeparation_of_pow_eq_one`) for the shifted
phases, raised to a common order, and the shift lemma (`twoExponentialSeparation_of_shifted`), in
the form `sLocalCrossPrimeSeparation_iff_twoExponential` (#7279). -/
theorem sLocalCrossPrimeSeparation_of_rootOfUnityPhases (χ : PontryaginDual Jₛ)
    (h : SLocalRootOfUnityPhases χ) : SLocalCrossPrimeSeparation χ := by
  obtain ⟨τ, hτ⟩ := h
  refine (sLocalCrossPrimeSeparation_iff_twoExponential χ).mpr fun v w _ hUv hUw ↦ ?_
  obtain ⟨M, hM, hv⟩ := hτ v hUv
  obtain ⟨N, hN, hw⟩ := hτ w hUw
  have hp := HeightOneSpectrum.one_lt_absNorm v.val
  have hq := HeightOneSpectrum.one_lt_absNorm w.val
  exact twoExponentialSeparation_of_shifted hp hq τ
    (twoExponentialSeparation_of_pow_eq_one _ _ hp hq (Nat.mul_pos hM hN)
      (by rw [pow_mul, hv, one_pow]) (by rw [mul_comm M N, pow_mul, hw, one_pow]))

/-- Paper: Theorem 7.1.2.3, pp. 317–323. When the norm-one part of `χ` has finite order, its
phases are roots of unity after one common shift.
Reconstruction: `exists_sLocalUniformizerPhase_pow_eq_one_of_isOfFinOrder` (#7279). -/
theorem sLocalRootOfUnityPhases_of_isOfFinOrder (χ : PontryaginDual Jₛ)
    (hχ : IsOfFinOrder (χ.comp (⟨(normₛ).ker.subtype, continuous_subtype_val⟩ :
      (normₛ).ker →ₜ* Jₛ))) : SLocalRootOfUnityPhases χ := by
  obtain ⟨τ, N, hN, hpow⟩ := exists_sLocalUniformizerPhase_pow_eq_one_of_isOfFinOrder χ hχ
  exact ⟨τ, fun v _ ↦ ⟨N, hN, hpow v⟩⟩

/-- Paper: Theorem 7.1.2.3, pp. 317–323 (scope (e), ERRATA I210). Over `ℚ` the phases of every
unitary S-local character are roots of unity after one common shift.
Reconstruction: The S-unit relation at the residue cardinalities
(`exists_rat_phase_shift_pow_eq_one`). The finite order of the norm-one part of `χ` is not
needed. -/
theorem sLocalRootOfUnityPhases_rat {S : Finset (HeightOneSpectrum (𝓞 ℚ))}
    (χ : PontryaginDual (SIdeleQuotient ℚ S)) : SLocalRootOfUnityPhases χ :=
  exists_rat_phase_shift_pow_eq_one χ

/-- Paper: Theorem 7.1.2.3, pp. 317–323. Separation holds when the norm-one part of `χ` has
finite order.
Reconstruction: The phases are roots of unity after one shift
(`sLocalRootOfUnityPhases_of_isOfFinOrder`), and Baker's theorem applies
(`sLocalCrossPrimeSeparation_of_rootOfUnityPhases`) (#7279). -/
theorem sLocalCrossPrimeSeparation_of_isOfFinOrder (χ : PontryaginDual Jₛ)
    (hχ : IsOfFinOrder (χ.comp (⟨(normₛ).ker.subtype, continuous_subtype_val⟩ :
      (normₛ).ker →ₜ* Jₛ))) :
    SLocalCrossPrimeSeparation χ :=
  sLocalCrossPrimeSeparation_of_rootOfUnityPhases χ (sLocalRootOfUnityPhases_of_isOfFinOrder χ hχ)

/-- Paper: Theorem 7.1.2.3, pp. 317–323 (scope (e), ERRATA I210). Over `ℚ`, cross-prime
separation holds for every unitary S-local character.
Reconstruction: The phases are roots of unity after one common shift
(`sLocalRootOfUnityPhases_rat`), and Baker's theorem applies
(`sLocalCrossPrimeSeparation_of_rootOfUnityPhases`). The finite order of the norm-one part of `χ`
is not needed. -/
theorem sLocalCrossPrimeSeparation_rat {S : Finset (HeightOneSpectrum (𝓞 ℚ))}
    (χ : PontryaginDual (SIdeleQuotient ℚ S)) :
    SLocalCrossPrimeSeparation χ :=
  sLocalCrossPrimeSeparation_of_rootOfUnityPhases χ (sLocalRootOfUnityPhases_rat χ)

/-- Paper: Theorem 7.1.2.3, pp. 317–323, and ERRATA I210 (#7279). When every unramified finite
place of `S` is the only place of `F` above its rational prime, the phases are roots of unity
after one common shift. In a quadratic field this asks that each such place be inert or
ramified. Any `F` and any character.
Reconstruction: `exists_phase_shift_pow_eq_one_of_unique_above`, the S-unit relation at the
rational prime below each place. Reconstructed from the scope of #7279, case (b). -/
theorem sLocalRootOfUnityPhases_of_unique_above (χ : PontryaginDual Jₛ)
    (h : ∀ v : S, SLocalUnramifiedAt χ v → ∀ w : HeightOneSpectrum (𝓞 F),
      w.under (𝓞 ℚ) = v.val.under (𝓞 ℚ) → w = v.val) :
    SLocalRootOfUnityPhases χ := by
  obtain ⟨τ, hτ⟩ := exists_phase_shift_pow_eq_one_of_unique_above χ
  exact ⟨τ, fun v hU ↦ hτ v hU (h v hU)⟩

/-- Paper: Theorem 7.1.2.3, pp. 317–323, and ERRATA I210 (#7279). The pairwise form: the phases
of two unramified places of `S`, each the only place of `F` above its rational prime, satisfy
the two-exponential bound of `sLocalCrossPrimeSeparation_iff_twoExponential`. The other places
of `S` are not constrained.
Reconstruction: Both phases are roots of unity after the one shift of
`exists_phase_shift_pow_eq_one_of_unique_above`, and Baker's theorem applies
(`twoExponentialSeparation_of_pow_eq_one`). Reconstructed from the scope of #7279, case (b). -/
theorem twoExponentialSeparation_of_unique_above (χ : PontryaginDual Jₛ) (v w : S)
    (hUv : SLocalUnramifiedAt χ v) (hUw : SLocalUnramifiedAt χ w)
    (hv : ∀ w' : HeightOneSpectrum (𝓞 F), w'.under (𝓞 ℚ) = v.val.under (𝓞 ℚ) → w' = v.val)
    (hw : ∀ w' : HeightOneSpectrum (𝓞 F), w'.under (𝓞 ℚ) = w.val.under (𝓞 ℚ) → w' = w.val) :
    TwoExponentialSeparation v.val.asIdeal.absNorm w.val.asIdeal.absNorm
      (sLocalUniformizerPhase χ v) (sLocalUniformizerPhase χ w) := by
  obtain ⟨τ, hτ⟩ := exists_phase_shift_pow_eq_one_of_unique_above χ
  obtain ⟨M, hM, hvM⟩ := hτ v hUv hv
  obtain ⟨N, hN, hwN⟩ := hτ w hUw hw
  have hp := HeightOneSpectrum.one_lt_absNorm v.val
  have hq := HeightOneSpectrum.one_lt_absNorm w.val
  exact twoExponentialSeparation_of_shifted hp hq τ
    (twoExponentialSeparation_of_pow_eq_one _ _ hp hq (Nat.mul_pos hM hN)
      (by rw [pow_mul, hvM, one_pow]) (by rw [mul_comm M N, pow_mul, hwN, one_pow]))

/-- Paper: Theorem 7.1.2.3, pp. 317–323, and ERRATA I210 (#7279). Separation holds when every
unramified place of `S` that has an unramified partner in `S` over another rational prime is the
only place of `F` above its own rational prime. This contains the case where every unramified
finite place of `S` is alone above its prime (`sLocalCrossPrimeSeparation_of_unique_above`) and
the case where all unramified places of `S` lie over one rational prime (no cross pair).
Reconstruction: `twoExponentialSeparation_of_unique_above` for each cross pair, in the form
`sLocalCrossPrimeSeparation_iff_twoExponential`. Reconstructed from the scope of #7279,
case (b). -/
theorem sLocalCrossPrimeSeparation_of_crossPair_unique_above (χ : PontryaginDual Jₛ)
    (h : ∀ v w : S, v.val.under (𝓞 ℚ) ≠ w.val.under (𝓞 ℚ) → SLocalUnramifiedAt χ v →
      SLocalUnramifiedAt χ w → ∀ w' : HeightOneSpectrum (𝓞 F),
        w'.under (𝓞 ℚ) = v.val.under (𝓞 ℚ) → w' = v.val) :
    SLocalCrossPrimeSeparation χ :=
  (sLocalCrossPrimeSeparation_iff_twoExponential χ).mpr fun v w hvw hUv hUw ↦
    twoExponentialSeparation_of_unique_above χ v w hUv hUw (h v w hvw hUv hUw)
      (h w v (Ne.symm hvw) hUw hUv)

/-- Paper: Theorem 7.1.2.3, pp. 317–323, and ERRATA I210 (#7279). Separation, hence the
separately summed expansion, holds when every unramified finite place of `S` is the only place
of `F` above its rational prime: in a quadratic field, when each such place is inert or
ramified. Any `F` and any character.
Reconstruction: The phases are roots of unity after one common shift
(`sLocalRootOfUnityPhases_of_unique_above`), and Baker's theorem applies
(`sLocalCrossPrimeSeparation_of_rootOfUnityPhases`). Reconstructed from the scope of #7279,
case (b). -/
theorem sLocalCrossPrimeSeparation_of_unique_above (χ : PontryaginDual Jₛ)
    (h : ∀ v : S, SLocalUnramifiedAt χ v → ∀ w : HeightOneSpectrum (𝓞 F),
      w.under (𝓞 ℚ) = v.val.under (𝓞 ℚ) → w = v.val) :
    SLocalCrossPrimeSeparation χ :=
  sLocalCrossPrimeSeparation_of_rootOfUnityPhases χ (sLocalRootOfUnityPhases_of_unique_above χ h)

/-- Paper: Theorem 7.1.2.3, pp. 317–323. Separation from the open input, for characters with
algebraic phases.
Reconstruction: The conditional case of #7279 (ERRATA I210). -/
theorem sLocalCrossPrimeSeparation_of_openInput (h : SLocalCrossPrimeOpenInput)
    (χ : PontryaginDual Jₛ) (hχ : SLocalAlgebraicPhases χ) :
    SLocalCrossPrimeSeparation χ := by
  obtain ⟨τ, halg⟩ := hχ
  refine (sLocalCrossPrimeSeparation_iff_twoExponential χ).mpr fun v w _ hUv hUw ↦ ?_
  have hp := HeightOneSpectrum.one_lt_absNorm v.val
  have hq := HeightOneSpectrum.one_lt_absNorm w.val
  refine twoExponentialSeparation_of_shifted hp hq τ
    (h _ _ hp hq _ _ ?_ ?_ (halg v hUv) (halg w hUw))
  · rw [norm_mul, norm_sLocalUniformizerPhase, norm_natCast_cpow_mul_I (by omega), one_mul]
  · rw [norm_mul, norm_sLocalUniformizerPhase, norm_natCast_cpow_mul_I (by omega), one_mul]

/-- Paper: Theorem 7.1.2.3, pp. 317–323, and ERRATA I210 (#7279). When `F` has one archimedean
place, the open input gives separation for every character.
Reconstruction: The phases are algebraic after one shift
(`sLocalAlgebraicPhases_of_card_infinitePlace_eq_one`), and
`sLocalCrossPrimeSeparation_of_openInput` applies. The conditional case of #7279 for `ℚ` and the
imaginary quadratic fields. -/
theorem sLocalCrossPrimeSeparation_of_openInput_of_card_infinitePlace_eq_one
    (h : SLocalCrossPrimeOpenInput) (hF : Fintype.card (InfinitePlace F) = 1)
    (χ : PontryaginDual Jₛ) : SLocalCrossPrimeSeparation χ :=
  sLocalCrossPrimeSeparation_of_openInput h χ
    (sLocalAlgebraicPhases_of_card_infinitePlace_eq_one hF χ)

end CrossPrime

/-! ## Two exceptional zeros

Baker's homogeneous bound with `N = 1` already says that two distinct zeros of `1 - β p^{-s}`
are never both close to zeros of `1 - γ q^{-s}`. So the exceptional set of
`TwoExponentialSeparation` is super-lacunary: the "for all `k` outside a sparse set" form, which
is what is known unconditionally.
-/

/-- For multiplicatively independent `p, q > 1`, the lattices `2πiℤ/log p` and `2πiℤ/log q`
meet only at `0`. -/
private theorem eq_zero_of_natCast_cpow_neg_eq_one_of_independent {p q : ℕ} (hp : 1 < p) (hq : 1 < q)
    (hind : ¬ ∃ k l : ℕ, 0 < k ∧ 0 < l ∧ p ^ k = q ^ l) {u : ℂ}
    (hpu : Complex.exp (-(Real.log p : ℂ) * u) = 1)
    (hqu : Complex.exp (-(Real.log q : ℂ) * u) = 1) : u = 0 := by
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hpu
  obtain ⟨l, hl⟩ := Complex.exp_eq_one_iff.mp hqu
  have hP : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp)
  have hQ : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq)
  have hrel : ((k * Real.log q : ℝ) : ℂ) = ((l * Real.log p : ℝ) : ℂ) := by
    have h2 : (2 * Real.pi * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero]
    apply mul_right_cancel₀ h2
    simp only [Complex.ofReal_mul, Complex.ofReal_intCast]
    linear_combination (Real.log p : ℂ) * hl - (Real.log q : ℂ) * hk
  have hrel' : (k : ℝ) * Real.log q = l * Real.log p := Complex.ofReal_injective hrel
  by_cases hk0 : k = 0
  · have : -(Real.log p : ℂ) * u = 0 := by rw [hk, hk0]; simp
    have hP' : (Real.log p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hP.ne'
    exact (mul_eq_zero.mp this).resolve_left (neg_ne_zero.mpr hP')
  · exfalso
    have hl0 : l ≠ 0 := by
      rintro rfl
      simp only [Int.cast_zero, zero_mul, mul_eq_zero, Int.cast_eq_zero] at hrel'
      exact hrel'.elim hk0 hQ.ne'
    have habs : (k.natAbs : ℝ) * Real.log q = l.natAbs * Real.log p := by
      have h := congrArg abs hrel'
      rwa [abs_mul, abs_mul, abs_of_pos hQ, abs_of_pos hP, ← Int.cast_abs, ← Int.cast_abs,
        Int.abs_eq_natAbs, Int.abs_eq_natAbs, Int.cast_natCast, Int.cast_natCast] at h
    have hpow : ((q : ℝ) ^ k.natAbs) = (p : ℝ) ^ l.natAbs := by
      have h1 : Real.log ((q : ℝ) ^ k.natAbs) = Real.log ((p : ℝ) ^ l.natAbs) := by
        rw [Real.log_pow, Real.log_pow, habs]
      have hq0 : (0 : ℝ) < q := by positivity
      have hp0 : (0 : ℝ) < p := by positivity
      rw [← Real.exp_log (pow_pos hq0 _), ← Real.exp_log (pow_pos hp0 _), h1]
    exact hind ⟨l.natAbs, k.natAbs, Int.natAbs_pos.mpr hl0, Int.natAbs_pos.mpr hk0,
      by exact_mod_cast hpow.symm⟩

/-- Paper: Theorem 7.1.2.3, pp. 318, 322–323 (ERRATA I210).
At two distinct zeros `s ≠ s'` of `1 - β p^{-s}`, for unimodular `β, γ` and multiplicatively
independent `p, q`, the two values of `1 - γ q^{-s}` are not both small: their sum is at least an
inverse polynomial in `‖s‖ + ‖s'‖`. The phases cancel in the quotient `q^{-(s - s')}`, and
`p^{-(s - s')} = 1`, so this is Baker's homogeneous bound
`polynomial_bound_inv_one_sub_of_exp_eq_one` with `N = 1`.
Reconstruction: The paper does not state it; it is the project's two-point form of the
obstruction of ERRATA I210 (#7279, #7336), which shows that the exceptional set of
`TwoExponentialSeparation` is super-lacunary. -/
theorem twoExponentialSeparation_twoPoint (p q : ℕ) (hp : 1 < p) (hq : 1 < q)
    (hind : ¬ ∃ k l : ℕ, 0 < k ∧ 0 < l ∧ p ^ k = q ^ l) {β γ : ℂ} (hβ : ‖β‖ = 1)
    (hγ : ‖γ‖ = 1) :
    ∃ (c : ℝ) (d : ℕ), 0 < c ∧ ∀ s s' : ℂ, β * (p : ℂ) ^ (-s) = 1 →
      β * (p : ℂ) ^ (-s') = 1 → s ≠ s' →
      c / (1 + ‖s‖ + ‖s'‖) ^ d ≤ ‖1 - γ * (q : ℂ) ^ (-s)‖ + ‖1 - γ * (q : ℂ) ^ (-s')‖ := by
  obtain ⟨d, C, hC, hbound⟩ := polynomial_bound_inv_one_sub_of_exp_eq_one p q 1 hp hq one_pos
  refine ⟨1 / (C + 1), d, by positivity, fun s s' hs hs' hne ↦ ?_⟩
  let P : ℂ := Real.log p
  let Q : ℂ := Real.log q
  have hpexp (t : ℂ) : (p : ℂ) ^ (-t) = Complex.exp (-P * t) := natCast_cpow_neg_eq_exp (by omega) t
  have hqexp (t : ℂ) : (q : ℂ) ^ (-t) = Complex.exp (-Q * t) := natCast_cpow_neg_eq_exp (by omega) t
  let u := s - s'
  have hu0 : u ≠ 0 := sub_ne_zero.mpr hne
  have hβ0 : β ≠ 0 := norm_ne_zero_iff.mp (by rw [hβ]; exact one_ne_zero)
  have hpu : Complex.exp (-P * u) = 1 := by
    have h1 : Complex.exp (-P * s) = Complex.exp (-P * s') := by
      rw [← hpexp, ← hpexp]; exact mul_left_cancel₀ hβ0 (hs.trans hs'.symm)
    have h2 : Complex.exp (-P * u) * Complex.exp (-P * s') = Complex.exp (-P * s) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [h1] at h2
    exact (mul_eq_right₀ (Complex.exp_ne_zero _)).mp h2
  let z := Complex.exp (-Q * u)
  have hz1 : z ≠ 1 := fun h ↦ hu0
    (eq_zero_of_natCast_cpow_neg_eq_one_of_independent hp hq hind hpu h)
  have hb := hbound u z (by rw [Nat.cast_one, one_mul]; exact hpu)
    (by rw [pow_one, Nat.cast_one, one_mul])
  have hre' : s'.re = 0 := re_eq_zero_of_phase_mul_cpow_eq_one hβ hp hs'
  have hx' : ‖γ * (q : ℂ) ^ (-s')‖ = 1 := by
    rw [norm_mul, hγ, one_mul, Complex.norm_natCast_cpow_of_pos (by omega), Complex.neg_re,
      hre', neg_zero, Real.rpow_zero]
  have hxz : γ * (q : ℂ) ^ (-s) = γ * (q : ℂ) ^ (-s') * z := by
    rw [hqexp, hqexp, mul_assoc, ← Complex.exp_add]; congr 2; ring
  have hkey : ‖1 - z‖ ≤ ‖1 - γ * (q : ℂ) ^ (-s)‖ + ‖1 - γ * (q : ℂ) ^ (-s')‖ := by
    have he : γ * (q : ℂ) ^ (-s') * (1 - z) =
        (1 - γ * (q : ℂ) ^ (-s)) - (1 - γ * (q : ℂ) ^ (-s')) := by rw [hxz]; ring
    have h := congrArg norm he
    rw [norm_mul, hx', one_mul] at h
    rw [h]
    exact norm_sub_le _ _
  have hpos : 0 < ‖1 - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hz1))
  rw [norm_inv] at hb
  have hu : 1 + ‖u‖ ≤ 1 + ‖s‖ + ‖s'‖ := by
    have := norm_sub_le s s'
    linarith
  have hW : (1 + ‖u‖) ^ d ≤ (1 + ‖s‖ + ‖s'‖) ^ d :=
    pow_le_pow_left₀ (by positivity) hu d
  have h1 : 1 ≤ C * (1 + ‖u‖) ^ d * ‖1 - z‖ := by
    have := (inv_le_iff_one_le_mul₀ hpos).mp hb
    linarith
  have hWpos : 0 < (1 + ‖s‖ + ‖s'‖) ^ d := by positivity
  rw [div_div, div_le_iff₀ (by positivity)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hkey (by positivity))
  have hCW : C * (1 + ‖u‖) ^ d ≤ (C + 1) * (1 + ‖s‖ + ‖s'‖) ^ d :=
    mul_le_mul (by linarith) hW (by positivity) (by linarith)
  nlinarith [norm_nonneg (1 - z)]

/-- Paper: Theorem 7.1.2.3, pp. 318, 322–323 (ERRATA I210).
The exceptional zeros at any level `D` are super-lacunary. If `s, s'` are distinct zeros of
`1 - β p^{-s}` with `‖s‖ ≤ ‖s'‖` at which `‖1 - γ q^{-s}‖ ≤ (1 + ‖s‖)^{-D}` and likewise at
`s'`, then `(1 + 2‖s'‖)^d` is at least `c (1 + ‖s‖)^D / 2`, with `c, d` independent of `D`. So a
failure of `TwoExponentialSeparation` happens only along a sequence whose heights grow like
`H ↦ H^{D/d}` for every `D`. It follows from `twoExponentialSeparation_twoPoint`.
Reconstruction: The paper does not state it; it is the "outside a sparse set" form of the
obstruction of ERRATA I210 that is known unconditionally (#7279, #7336). -/
theorem twoExponentialSeparation_exceptional_lacunary (p q : ℕ) (hp : 1 < p) (hq : 1 < q)
    (hind : ¬ ∃ k l : ℕ, 0 < k ∧ 0 < l ∧ p ^ k = q ^ l) {β γ : ℂ} (hβ : ‖β‖ = 1)
    (hγ : ‖γ‖ = 1) :
    ∃ (c : ℝ) (d : ℕ), 0 < c ∧ ∀ (D : ℕ) (s s' : ℂ), β * (p : ℂ) ^ (-s) = 1 →
      β * (p : ℂ) ^ (-s') = 1 → s ≠ s' → ‖s‖ ≤ ‖s'‖ →
      ‖1 - γ * (q : ℂ) ^ (-s)‖ * (1 + ‖s‖) ^ D ≤ 1 →
      ‖1 - γ * (q : ℂ) ^ (-s')‖ * (1 + ‖s'‖) ^ D ≤ 1 →
      c * (1 + ‖s‖) ^ D ≤ 2 * (1 + 2 * ‖s'‖) ^ d := by
  obtain ⟨c, d, hc, h⟩ := twoExponentialSeparation_twoPoint p q hp hq hind hβ hγ
  refine ⟨c, d, hc, fun D s s' hs hs' hne hle h₁ h₂ ↦ ?_⟩
  have hb := h s s' hs hs' hne
  have hA : 0 < (1 + ‖s‖) ^ D := by positivity
  have hle' : (1 + ‖s‖) ^ D ≤ (1 + ‖s'‖) ^ D :=
    pow_le_pow_left₀ (by positivity) (by linarith) D
  have e₁ : ‖1 - γ * (q : ℂ) ^ (-s)‖ ≤ 1 / (1 + ‖s‖) ^ D := by
    rw [le_div_iff₀ hA]; exact h₁
  have e₂ : ‖1 - γ * (q : ℂ) ^ (-s')‖ ≤ 1 / (1 + ‖s‖) ^ D := by
    rw [le_div_iff₀ hA]
    exact (mul_le_mul_of_nonneg_left hle' (norm_nonneg _)).trans h₂
  have hsum : c / (1 + ‖s‖ + ‖s'‖) ^ d ≤ 2 / (1 + ‖s‖) ^ D := by
    have := add_le_add e₁ e₂
    rw [← add_div, one_add_one_eq_two] at this
    exact hb.trans this
  have hW : (1 + ‖s‖ + ‖s'‖) ^ d ≤ (1 + 2 * ‖s'‖) ^ d :=
    pow_le_pow_left₀ (by positivity) (by linarith) d
  have hWpos : 0 < (1 + ‖s‖ + ‖s'‖) ^ d := by positivity
  rw [div_le_div_iff₀ hWpos hA] at hsum
  nlinarith

/-- `9` and `5` are multiplicatively independent. -/
private theorem nine_five_independent : ¬ ∃ k l : ℕ, 0 < k ∧ 0 < l ∧ 9 ^ k = 5 ^ l := by
  rintro ⟨k, l, hk, -, h⟩
  have h3 : 3 ∣ 5 ^ l := h ▸ dvd_pow (by norm_num : 3 ∣ 9) hk.ne'
  exact absurd (Nat.Prime.dvd_of_dvd_pow Nat.prime_three h3) (by norm_num)

/-- Paper: Theorem 7.1.2.3, pp. 318, 322–323 (ERRATA I210).
The Gaussian instance of `twoExponentialSeparation_exceptional_lacunary`: `9` and `5` are
multiplicatively independent, so the zeros `s` of `1 - 9^{-s}` at which the bound of
`gaussianCrossPrimeBound_iff` fails at level `D` form a super-lacunary set.
Reconstruction: The `ℚ(i)` instance of the ERRATA I210 row, as in `GaussianCrossPrimeBound`. -/
theorem gaussianCrossPrime_exceptional_lacunary :
    ∃ (c : ℝ) (d : ℕ), 0 < c ∧ ∀ (D : ℕ) (s s' : ℂ), (9 : ℂ) ^ (-s) = 1 →
      (9 : ℂ) ^ (-s') = 1 → s ≠ s' → ‖s‖ ≤ ‖s'‖ →
      ‖1 - gaussianCrossPrimePhase * (5 : ℂ) ^ (-s)‖ * (1 + ‖s‖) ^ D ≤ 1 →
      ‖1 - gaussianCrossPrimePhase * (5 : ℂ) ^ (-s')‖ * (1 + ‖s'‖) ^ D ≤ 1 →
      c * (1 + ‖s‖) ^ D ≤ 2 * (1 + 2 * ‖s'‖) ^ d := by
  obtain ⟨c, d, hc, h⟩ := twoExponentialSeparation_exceptional_lacunary 9 5 (by norm_num)
    (by norm_num) nine_five_independent (β := 1) norm_one norm_gaussianCrossPrimePhase
  refine ⟨c, d, hc, fun D s s' hs hs' ↦ ?_⟩
  simpa only [Nat.cast_ofNat, one_mul] using h D s s' (by simpa using hs) (by simpa using hs')

end RiemannMasullo.Isolated
