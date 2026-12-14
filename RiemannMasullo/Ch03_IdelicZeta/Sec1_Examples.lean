module

public import RiemannMasullo.Ch03_IdelicZeta.Sec1
public import RiemannMasullo.Ch03_IdelicZeta.Sec3
public import Mathlib.NumberTheory.Padics.ProperSpace
public import RiemannMasullo.ForMathlib.Analysis.Normed.Field.ProperSpace

/-! # The unramified component of the quasi-characters of ℚₚˣ -/

@[expose] public noncomputable section

namespace RiemannMasullo

open scoped NNReal
set_option quotPrecheck false

variable (p : ℕ) [hp : Fact p.Prime]

local notation "P" => Units.mk0 (p : ℚ_[p]) (Nat.cast_ne_zero.mpr hp.out.ne_zero)
local notation "U" => Units.map (PadicInt.Coe.ringHom (p := p)).toMonoidHom
local notation "M" => (Units.map nnNormHom.toMonoidHom : ℚ_[p]ˣ →* ℝ≥0ˣ)
local notation "cₛ" => quasiCharacterNormTwist M (continuous_nnNorm.units_map _) 1
local notation "dual" => dualQuasiCharacter M (continuous_nnNorm.units_map _)
local notation "σ" => quasiCharacterAbscissa M
  (pow_one M ▸ isProperMap_units_nnNorm_pow (K := ℚ_[p]) 1 one_ne_zero)
  (Exists.intro P (fun h ↦ (Padic.norm_p_lt_one (p := p)).ne
    (congrArg (fun t : ℝ≥0ˣ ↦ ((t : ℝ≥0) : ℝ)) h)))

/-- Paper: Example 3.1.1.3, p. 86. The normalized absolute value of p is its reciprocal. -/
theorem ratPadic_norm_prime : ‖(p : ℚ_[p])‖ = (p : ℝ)⁻¹ := by
  exact Padic.norm_p

/-- The image of an integer unit has p-adic norm one. -/
private theorem ratPadic_norm_map_unit (u : ℤ_[p]ˣ) : ‖(U u : ℚ_[p]ˣ).val‖ = 1 := by
  change ‖((u : ℤ_[p]) : ℚ_[p])‖ = 1
  rw [PadicInt.norm_coe, PadicInt.norm_units]

/-- Paper: Example 3.1.1.3, p. 86. Every nonzero p-adic number is uniquely an integral
power of p times an integer unit. -/
theorem ratPadic_existsUnique_primePow_mul_unit (x : ℚ_[p]ˣ) :
    ∃! a : ℤ × ℤ_[p]ˣ, x = P ^ a.1 * U a.2 := by
  have hpReal : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hpPadic : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  let n := x.val.valuation
  let y := (p : ℚ_[p]) ^ (-n) * x.val
  have hy : ‖y‖ = 1 := by
    change ‖(p : ℚ_[p]) ^ (-n) * x.val‖ = 1
    rw [norm_mul, Padic.norm_p_zpow, neg_neg, Padic.norm_eq_zpow_neg_valuation x.ne_zero,
      ← zpow_add₀ (zero_lt_one.trans hpReal).ne']
    change (p : ℝ) ^ (n + -n) = 1
    rw [add_neg_cancel, zpow_zero]
  let u := PadicInt.mkUnits hy
  have hx : x = P ^ n * U u := by
    apply Units.ext
    rw [Units.val_mul, Units.val_zpow_eq_zpow_val]
    change x.val = (p : ℚ_[p]) ^ n * y
    dsimp only [y]
    rw [← mul_assoc, ← zpow_add₀ hpPadic, add_neg_cancel, zpow_zero, one_mul]
  refine ⟨(n, u), hx, ?_⟩
  rintro ⟨m, v⟩ hv
  change x = P ^ m * U v at hv
  have hnorm := congrArg (fun t : ℚ_[p]ˣ ↦ ‖t.val‖) hv
  simp only [Units.val_mul, Units.val_zpow_eq_zpow_val, norm_mul,
    ratPadic_norm_map_unit, mul_one] at hnorm
  change ‖x.val‖ = ‖(p : ℚ_[p]) ^ m‖ at hnorm
  rw [Padic.norm_eq_zpow_neg_valuation x.ne_zero, Padic.norm_p_zpow,
    zpow_right_inj₀ (zero_lt_one.trans hpReal) hpReal.ne', neg_inj] at hnorm
  change n = m at hnorm
  subst m
  have hU : Function.Injective (U : ℤ_[p]ˣ → ℚ_[p]ˣ) :=
    Units.map_injective (f := (PadicInt.Coe.ringHom (p := p)).toMonoidHom) Subtype.val_injective
  exact Prod.ext rfl (hU (mul_left_cancel (hv.symm.trans hx)))

/-- The logarithm of the prime is positive. -/
private theorem ratPadic_log_prime_pos : 0 < Real.log p :=
  Real.log_pos (by exact_mod_cast hp.out.one_lt)

/-- A power of the norm is trivial on the integer units. -/
private theorem ratPadic_normTwist_map_unit (s : ℂ) (u : ℤ_[p]ˣ) : cₛ s (U u) = 1 := by
  change (1 : ℂ) * (↑‖(U u : ℚ_[p]ˣ).val‖ : ℂ) ^ s = 1
  rw [ratPadic_norm_map_unit, Complex.ofReal_one, Complex.one_cpow, mul_one]

/-- Evaluation of a norm twist at p in exponential form. -/
private theorem ratPadic_normTwist_prime_exp (s : ℂ) :
    cₛ s P = Complex.exp (-(s * (Real.log p : ℂ))) := by
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  change (1 : ℂ) * (↑‖(p : ℚ_[p])‖ : ℂ) ^ s = _
  rw [one_mul, ratPadic_norm_prime, Complex.cpow_def_of_ne_zero
    (Complex.ofReal_ne_zero.mpr (inv_ne_zero hp0)),
    ← Complex.ofReal_log (inv_nonneg.mpr (Nat.cast_nonneg p)),
    Real.log_inv, Complex.ofReal_neg, neg_mul, mul_comm (↑(Real.log p) : ℂ) s]

/-- Every nonzero complex value occurs at p in the norm-twist family. -/
private theorem ratPadic_exists_normTwist_prime_eq (z : ℂ) (hz : z ≠ 0) :
    ∃ s : ℂ, cₛ s P = z := by
  have hlog := Complex.ofReal_ne_zero.mpr (ratPadic_log_prime_pos p).ne'
  refine ⟨-Complex.log z / (Real.log p : ℂ), ?_⟩
  rw [ratPadic_normTwist_prime_exp, div_mul_cancel₀ _ hlog, neg_neg, Complex.exp_log hz]

/-- Paper: Example 3.1.1.3, p. 86. Evaluation at p bijects the quasi-characters trivial
on the integer units with the nonzero complex numbers. -/
theorem ratPadic_unramified_eval_prime_bijOn :
    Set.BijOn (fun c : QuasiCharacter ℚ_[p]ˣ ↦ c P)
      {c | ∀ u : ℤ_[p]ˣ, c (U u) = 1} {z : ℂ | z ≠ 0} := by
  refine ⟨fun c _ ↦ ((Group.isUnit P).map c).ne_zero, ?_, ?_⟩
  · intro c hc d hd h
    ext1 x
    obtain ⟨⟨n, u⟩, hx, _⟩ := ratPadic_existsUnique_primePow_mul_unit p x
    change c P = d P at h
    rw [hx, map_mul, map_mul, map_zpow, map_zpow, hc u, hd u, h]
  · intro z hz
    obtain ⟨s, hs⟩ := ratPadic_exists_normTwist_prime_eq p z hz
    exact ⟨cₛ s, ratPadic_normTwist_map_unit p s, hs⟩

/-- Paper: Example 3.1.1.3, p. 86. The norm powers with trivial unitary origin
parametrize the entire unramified component. -/
theorem ratPadic_range_normTwist :
    Set.range cₛ = {c : QuasiCharacter ℚ_[p]ˣ | ∀ u : ℤ_[p]ˣ, c (U u) = 1} := by
  ext c
  constructor
  · rintro ⟨s, rfl⟩
    exact ratPadic_normTwist_map_unit p s
  · intro hc
    obtain ⟨s, hs⟩ := ratPadic_exists_normTwist_prime_eq p (c P) ((Group.isUnit P).map c).ne_zero
    exact ⟨s, (ratPadic_unramified_eval_prime_bijOn p).injOn
      (ratPadic_normTwist_map_unit p s) hc hs⟩

/-- Paper: Example 3.1.1.3, p. 86. In the coordinate s the value at p is p to the
power −s. -/
theorem ratPadic_normTwist_prime (s : ℂ) : cₛ s P = (p : ℂ) ^ (-s) := by
  rw [ratPadic_normTwist_prime_exp, Complex.cpow_def_of_ne_zero
    (Nat.cast_ne_zero.mpr hp.out.ne_zero), ← Complex.natCast_log, mul_neg,
    mul_comm (↑(Real.log p) : ℂ) s]

/-- Paper: Example 3.1.1.3, p. 86. Two coordinates have the same value at p precisely
when their difference times log p belongs to 2πiℤ. -/
theorem ratPadic_normTwist_prime_eq_iff (s t : ℂ) :
    cₛ s P = cₛ t P ↔
      (s - t) * (Real.log p : ℂ) ∈ AddSubgroup.zmultiples (2 * (Real.pi : ℂ) * Complex.I) := by
  rw [ratPadic_normTwist_prime_exp, ratPadic_normTwist_prime_exp, eq_comm,
    Complex.exp_eq_exp_iff_exp_sub_eq_one,
    show -(t * (Real.log p : ℂ)) - -(s * (Real.log p : ℂ)) = (s - t) * (Real.log p : ℂ) by ring,
    Complex.exp_eq_one_iff, AddSubgroup.mem_zmultiples_iff]
  exact exists_congr fun _ ↦ by rw [zsmul_eq_mul, eq_comm]

/-- The norm homomorphism is nontrivial, as witnessed by p. -/
private theorem ratPadic_module_prime_ne_one : M P ≠ 1 := by
  intro h
  exact (Padic.norm_p_lt_one (p := p)).ne
    (congrArg (fun t : ℝ≥0ˣ ↦ ((t : ℝ≥0) : ℝ)) h)

/-- Paper: Example 3.1.1.3, p. 86. The abscissa on the unramified component is
−log |c(p)| / log p. -/
theorem ratPadic_unramified_abscissa (c : QuasiCharacter ℚ_[p]ˣ)
    (hc : ∀ u : ℤ_[p]ˣ, c (U u) = 1) :
    σ c = -Real.log ‖c P‖ / Real.log p := by
  have hc' : c ∈ Set.range cₛ := by rwa [ratPadic_range_normTwist]
  obtain ⟨s, rfl⟩ := hc'
  have habs : σ (cₛ s) = s.re :=
    quasiCharacterAbscissa_of_unitary_twist M
      (pow_one M ▸ isProperMap_units_nnNorm_pow (K := ℚ_[p]) 1 one_ne_zero)
      ⟨P, ratPadic_module_prime_ne_one p⟩ (cₛ s) 1 s (fun _ ↦ rfl)
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp.out.pos
  rw [habs, ratPadic_normTwist_prime, ← Complex.ofReal_natCast,
    Complex.norm_cpow_eq_rpow_re_of_pos hp0, Real.log_rpow hp0, Complex.neg_re,
    neg_mul, neg_neg, mul_div_cancel_right₀ _ (ratPadic_log_prime_pos p).ne']

/-- Paper: Example 3.1.1.3, p. 86. At p the dual of an unramified character has value
p⁻¹ / c(p). -/
theorem ratPadic_unramified_dual_prime (c : QuasiCharacter ℚ_[p]ˣ)
    (hc : ∀ u : ℤ_[p]ˣ, c (U u) = 1) : dual c P = (p : ℂ)⁻¹ / c P := by
  -- The defining duality formula applies to every quasi-character.
  have _ := hc
  change (↑‖(p : ℚ_[p])‖ : ℂ) * c (P⁻¹) = _
  rw [map_inv, ratPadic_norm_prime, Complex.ofReal_inv, Complex.ofReal_natCast, div_eq_mul_inv]

/-- Paper: Example 3.1.1.3, p. 86. In the norm coordinate the dual takes the value
p to the power −(1−s) at p. -/
theorem ratPadic_normTwist_dual_prime (s : ℂ) : dual (cₛ s) P = (p : ℂ) ^ (-(1 - s)) := by
  rw [ratPadic_unramified_dual_prime p _ (ratPadic_normTwist_map_unit p s),
    ratPadic_normTwist_prime, show -(1 - s) = (-1 : ℂ) - (-s) by ring,
    Complex.cpow_sub _ _ (Nat.cast_ne_zero.mpr hp.out.ne_zero), Complex.cpow_neg_one]

/-- Paper: Example 3.1.1.3, p. 86. The coordinates taking value −1 at p are precisely
iπ/log p modulo the period lattice. -/
theorem ratPadic_normTwist_prime_eq_neg_one_iff (s : ℂ) :
    cₛ s P = -1 ↔ s - Complex.I * Real.pi / (Real.log p : ℂ) ∈
      AddSubgroup.zmultiples (2 * (Real.pi : ℂ) * Complex.I / (Real.log p : ℂ)) := by
  let L : ℂ := Real.log p
  let t := Complex.I * Real.pi / L
  have hL : L ≠ 0 := Complex.ofReal_ne_zero.mpr (ratPadic_log_prime_pos p).ne'
  have ht : cₛ t P = -1 := by
    have htL : t * L = Complex.I * Real.pi := div_mul_cancel₀ _ hL
    rw [ratPadic_normTwist_prime_exp, show (Real.log p : ℂ) = L from rfl, htL,
      mul_comm Complex.I, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
  rw [← ht, ratPadic_normTwist_prime_eq_iff]
  change (s - t) * L ∈ AddSubgroup.zmultiples _ ↔ s - t ∈ AddSubgroup.zmultiples (_ / L)
  simp only [AddSubgroup.mem_zmultiples_iff, zsmul_eq_mul, ← mul_div_assoc, div_eq_iff hL]

/-- Paper: Example 3.1.1.3, p. 86. The unramified character taking −1 at p has abscissa
zero. -/
theorem ratPadic_abscissa_of_prime_eq_neg_one (c : QuasiCharacter ℚ_[p]ˣ)
    (hc : ∀ u : ℤ_[p]ˣ, c (U u) = 1) (h : c P = -1) : σ c = 0 := by
  rw [ratPadic_unramified_abscissa p c hc, h, norm_neg, norm_one, Real.log_one, neg_zero, zero_div]

/-- Paper: Example 3.1.1.3, p. 86. The dual of the unramified character taking −1 at p
takes −p⁻¹ there. -/
theorem ratPadic_dual_prime_of_prime_eq_neg_one (c : QuasiCharacter ℚ_[p]ˣ)
    (hc : ∀ u : ℤ_[p]ˣ, c (U u) = 1) (h : c P = -1) : dual c P = -(p : ℂ)⁻¹ := by
  rw [ratPadic_unramified_dual_prime p c hc, h, div_neg, div_one]

/-- Paper: Example 3.1.1.3, p. 86. The dual of the unramified character taking −1 at p
has abscissa one. -/
theorem ratPadic_dual_abscissa_of_prime_eq_neg_one (c : QuasiCharacter ℚ_[p]ˣ)
    (hc : ∀ u : ℤ_[p]ˣ, c (U u) = 1) (h : c P = -1) : σ (dual c) = 1 := by
  have hdual : σ (dual c) = 1 - σ c :=
    quasiCharacterAbscissa_dual M
      (pow_one M ▸ isProperMap_units_nnNorm_pow (K := ℚ_[p]) 1 one_ne_zero)
      ⟨P, ratPadic_module_prime_ne_one p⟩ c
  rw [hdual, ratPadic_abscissa_of_prime_eq_neg_one p c hc h, sub_zero]

end RiemannMasullo
