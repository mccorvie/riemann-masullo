module

public import RiemannMasullo.Ch03_IdelicZeta.Sec3b
public import RiemannMasullo.Ch03_IdelicZeta.Sec4
public import Mathlib.NumberTheory.Padics.HeightOneSpectrum

/-! # The two rational p-adic balls and their unit shell -/

@[expose] public noncomputable section

namespace RiemannMasullo

open Filter IsDedekindDomain MeasureTheory NumberField Set
open scoped Classical NNReal Topology

set_option quotPrecheck false

attribute [local instance] instMeasurableSpaceUnitsAdicCompletionSec4

variable (p : Nat.Primes)

local notation "v" => (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm p
local notation "K" => HeightOneSpectrum.adicCompletion ℚ v
local notation "O" => HeightOneSpectrum.adicCompletionIntegers ℚ v
local notation "μ" => finiteLocalMultiplicativeTamagawaMeasure ℚ v
local notation "P" => Units.map (algebraMap ℚ K).toMonoidHom
  (Units.mk0 (p.val : ℚ) (Nat.cast_ne_zero.mpr p.property.ne_zero))
local notation "B₀" => finiteStandardGaussian v 1
local notation "B₁" => schwartzBruhatUnitTranslate P B₀
local notation "cₛ" => quasiCharacterNormTwist (Units.map nnNormHom.toMonoidHom)
  (continuous_finiteLocalModule v) 1
local notation "sₖ(" k ")" => 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (Real.log p.val : ℂ)

/-- Paper: Example 3.3.2.3, p. 117. The constant bₚ is the multiplicative Tamagawa
mass of the units in the p-adic integers. -/
def ratPadicUnitMass : ℝ := (μ).real (O).units

private theorem ratPadic_integerUnits_measure : μ (O).units = 1 := by
  have hd : differentIdeal ℤ (𝓞 ℚ) = 1 := by
    rw [Ideal.one_eq_top, Ideal.eq_top_iff_one]
    have h : Algebra.adjoin ℚ {algebraMap (𝓞 ℚ) ℚ 0} = ⊤ :=
      top_unique fun x _ ↦
        (Algebra.adjoin ℚ {algebraMap (𝓞 ℚ) ℚ 0}).algebraMap_mem x
    have hmin : minpoly ℤ (0 : 𝓞 ℚ) = Polynomial.X := by
      simpa using minpoly.eq_X_sub_C_of_algebraMap_inj (0 : ℤ)
        (FaithfulSMul.algebraMap_injective ℤ (𝓞 ℚ))
    simpa only [hmin, Polynomial.derivative_X, map_one] using
      aeval_derivative_mem_differentIdeal ℤ ℚ ℚ (0 : 𝓞 ℚ) h
  have hv : ¬ (v).asIdeal ∣ (1 : Ideal (𝓞 ℚ)) := fun h ↦
    (v).isPrime.ne_top (Ideal.isUnit_iff.mp (isUnit_iff_dvd_one.mpr h))
  rw [finiteLocalMultiplicativeTamagawaMeasure_integerUnits, hd,
    multiplicity_eq_zero_of_not_dvd hv]
  simp

/-- Paper: Example 3.3.2.3, p. 117. The first Schwartz–Bruhat function is the indicator
of the p-adic integers. -/
theorem ratPadic_integerBall_apply (x : K) :
    B₀ (Multiplicative.ofAdd x) = (O : Set K).indicator (fun _ ↦ (1 : ℂ)) x := by
  rw [normalizedFiniteGaussian_apply, ratPadic_integerUnits_measure]
  simp

private theorem ratPadic_prime_val : (P : Kˣ).val = (p.val : K) := by
  change algebraMap ℚ K (p.val : ℚ) = (p.val : K)
  exact map_natCast _ _

private theorem ratPadic_mem_primeBall_iff (x : K) :
    x ∈ (fun y : K ↦ (p.val : K) * y) '' (O : Set K) ↔
      (↑(P : Kˣ)⁻¹ : K) * x ∈ (O : Set K) := by
  rw [← ratPadic_prime_val]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rwa [Units.inv_mul_cancel_left]
  · intro hx
    exact ⟨_, hx, Units.mul_inv_cancel_left _ _⟩

/-- Paper: Example 3.3.2.3, p. 117. The second Schwartz–Bruhat function is the indicator
of the ball pℤₚ. -/
theorem ratPadic_primeBall_apply (x : K) :
    B₁ (Multiplicative.ofAdd x) =
      ((fun y : K ↦ (p.val : K) * y) '' (O : Set K)).indicator (fun _ ↦ (1 : ℂ)) x := by
  rw [schwartzBruhatUnitTranslate_apply, ratPadic_integerBall_apply]
  by_cases hx : x ∈ (fun y : K ↦ (p.val : K) * y) '' (O : Set K)
  · rw [indicator_of_mem hx, indicator_of_mem ((ratPadic_mem_primeBall_iff p x).mp hx)]
  · rw [indicator_of_notMem hx, indicator_of_notMem (mt (ratPadic_mem_primeBall_iff p x).mpr hx)]

/-- Paper: Example 3.3.2.3, p. 117. Both ball indicators take the value one at zero. -/
theorem ratPadic_ballValues_zero :
    B₀ (Multiplicative.ofAdd 0) = 1 ∧ B₁ (Multiplicative.ofAdd 0) = 1 := by
  rw [schwartzBruhatUnitTranslate_apply, mul_zero, ratPadic_integerBall_apply,
    indicator_of_mem (O).zero_mem]
  exact ⟨rfl, rfl⟩

private theorem ratPadic_prime_span : Ideal.span {(p.val : 𝓞 ℚ)} = (v).asIdeal := by
  let e := Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)
  have hp : Rat.HeightOneSpectrum.natGenerator v = p.val :=
    congrArg Subtype.val ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).apply_symm_apply p)
  apply (Ideal.relIsoOfBijective e.toRingHom e.bijective).symm.injective
  change Ideal.map e.toRingHom _ = Ideal.map e.toRingHom _
  rw [Ideal.map_span, Set.image_singleton, map_natCast, ← hp]
  exact Rat.HeightOneSpectrum.span_natGenerator v

private theorem ratPadic_absNorm : (v).asIdeal.absNorm = p.val := by
  rw [← ratPadic_prime_span, Ideal.absNorm_span_natCast, RingOfIntegers.rank, Module.finrank_self,
    pow_one]

private theorem ratPadic_one_lt_prime : 1 < (p.val : ℝ) := by
  exact_mod_cast p.property.one_lt

private theorem ratPadic_norm_zpow (x : K) (hx : x ≠ 0) :
    ‖x‖ = (p.val : ℝ) ^ WithZero.log (Valued.v x) := by
  rw [FinitePlace.norm_def, WithZeroMulInt.toNNReal_neg_apply _ ((Valuation.ne_zero_iff _).mpr hx),
    NNReal.coe_zpow, NNReal.coe_natCast, ratPadic_absNorm]

open scoped algebraMap WithZero in
private theorem ratPadic_prime_norm : ‖(P : Kˣ).val‖ = (p.val : ℝ)⁻¹ := by
  rw [ratPadic_norm_zpow p _ (P : Kˣ).ne_zero, ratPadic_prime_val]
  have h := (v).valuedAdicCompletion_eq_valuation («K» := ℚ) (p.val : 𝓞 ℚ)
  rw [HeightOneSpectrum.valuation_of_algebraMap] at h
  change Valued.v (algebraMap (𝓞 ℚ) K (p.val : 𝓞 ℚ)) = _ at h
  have hval : Valued.v (p.val : K) = WithZero.exp (-1 : ℤ) := by
    rw [← map_natCast (algebraMap (𝓞 ℚ) K), h]
    exact (v).intValuation_singleton (Nat.cast_ne_zero.mpr p.property.ne_zero)
      (ratPadic_prime_span p).symm
  rw [hval, WithZero.log_exp, zpow_neg_one]

private theorem ratPadic_mem_integerBall_iff (x : K) :
    x ∈ (O : Set K) ↔ ‖x‖ ≤ 1 := by
  change Valued.v x ≤ 1 ↔ ‖x‖ ≤ 1
  exact (Valued.toNormedField.norm_le_one_iff (x := x)).symm

private theorem ratPadic_mem_primeBall_iff_norm_lt (x : K) :
    x ∈ (fun y : K ↦ (p.val : K) * y) '' (O : Set K) ↔ ‖x‖ < 1 := by
  rw [ratPadic_mem_primeBall_iff, ratPadic_mem_integerBall_iff, norm_mul,
    Units.val_inv_eq_inv_val, norm_inv, ← div_eq_inv_mul,
    div_le_one (norm_pos_iff.mpr (P : Kˣ).ne_zero), ratPadic_prime_norm]
  by_cases hx : x = 0
  · simp [hx, show 0 ≤ (p.val : ℝ)⁻¹ by positivity]
  · rw [ratPadic_norm_zpow p x hx, ← zpow_neg_one (p.val : ℝ), ← zpow_zero (p.val : ℝ),
      zpow_le_zpow_iff_right₀ (ratPadic_one_lt_prime p),
      zpow_lt_zpow_iff_right₀ (ratPadic_one_lt_prime p)]
    omega

private theorem ratPadic_mem_integerUnits_iff (u : Kˣ) :
    u ∈ (O).units ↔ ‖u.val‖ = 1 :=
  HeightOneSpectrum.adicCompletionIntegers.mem_units_iff_valued_eq_one.trans
    Valued.toNormedField.norm_eq_one_iff.symm

private theorem ratPadic_mem_unitShell_iff (x : K) :
    x ∈ Units.val '' (O).units ↔ ‖x‖ = 1 := by
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact (ratPadic_mem_integerUnits_iff p u).mp hu
  · intro hx
    have hne : x ≠ 0 := by rintro rfl; simp at hx
    exact ⟨Units.mk0 x hne, (ratPadic_mem_integerUnits_iff p _).mpr hx, rfl⟩

private theorem ratPadic_ballDifference_eq_indicator :
    (fun x : K ↦ (B₀ - B₁) (Multiplicative.ofAdd x)) =
      (Units.val '' (O).units).indicator (fun _ ↦ (1 : ℂ)) := by
  funext x
  change B₀ (Multiplicative.ofAdd x) - B₁ (Multiplicative.ofAdd x) = _
  rw [ratPadic_integerBall_apply, ratPadic_primeBall_apply]
  rcases lt_trichotomy ‖x‖ 1 with h | h | h
  · rw [indicator_of_mem ((ratPadic_mem_integerBall_iff p x).mpr h.le),
      indicator_of_mem ((ratPadic_mem_primeBall_iff_norm_lt p x).mpr h),
      indicator_of_notMem (mt (ratPadic_mem_unitShell_iff p x).mp h.ne), sub_self]
  · rw [indicator_of_mem ((ratPadic_mem_integerBall_iff p x).mpr h.le),
      indicator_of_notMem (mt (ratPadic_mem_primeBall_iff_norm_lt p x).mp h.not_lt),
      indicator_of_mem ((ratPadic_mem_unitShell_iff p x).mpr h), sub_zero]
  · rw [indicator_of_notMem (mt (ratPadic_mem_integerBall_iff p x).mp h.not_ge),
      indicator_of_notMem (mt (ratPadic_mem_primeBall_iff_norm_lt p x).mp h.asymm),
      indicator_of_notMem (mt (ratPadic_mem_unitShell_iff p x).mp h.ne'), sub_self]

private theorem ratPadic_normTwist_apply (s : ℂ) (u : Kˣ) :
    cₛ s u = (‖u.val‖ : ℂ) ^ s := by
  change (1 : ℂ) * (‖u.val‖ : ℂ) ^ s = _
  exact one_mul _

private theorem ratPadic_unitShell_integral (s : ℂ) :
    localIdelicZetaIntegral μ ((Units.val '' (O).units).indicator (fun _ ↦ 1)) (cₛ s) =
      (ratPadicUnitMass p : ℂ) := by
  let : BorelSpace Kˣ := ⟨rfl⟩
  have hU : IsOpen ((O).units : Set Kˣ) :=
    Submonoid.isOpen_units (Valued.isOpen_valuationSubring K)
  apply localIdelicZetaIntegral_indicator μ (cₛ s) _ hU.measurableSet
  · rw [ratPadic_integerUnits_measure]
    exact ENNReal.one_ne_top
  · intro u hu
    rw [ratPadic_normTwist_apply, (ratPadic_mem_integerUnits_iff p u).mp hu,
      Complex.ofReal_one, Complex.one_cpow]

private theorem ratPadic_primeBall_dilate (s : ℂ) :
    localIdelicZetaIntegral μ (fun x ↦ B₁ (Multiplicative.ofAdd x)) (cₛ s) =
      (p.val : ℂ) ^ (-s) *
        localIdelicZetaIntegral μ (fun x ↦ B₀ (Multiplicative.ofAdd x)) (cₛ s) := by
  let : BorelSpace Kˣ := ⟨rfl⟩
  let : (μ).IsHaarMeasure := finiteLocalMultiplicativeTamagawaMeasure_isHaarMeasure v
  have hP : cₛ s P = (p.val : ℂ) ^ (-s) := by
    rw [ratPadic_normTwist_apply, ratPadic_prime_norm, Complex.ofReal_inv,
      Complex.inv_cpow_ofReal_nonneg (Nat.cast_nonneg _), ← Complex.cpow_neg,
      Complex.ofReal_natCast]
  rw [← hP, localIdelicZetaIntegral, ← integral_mul_left_eq_self («μ» := μ) _ P,
    localIdelicZetaIntegral, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with u
  rw [schwartzBruhatUnitTranslate_apply, Units.val_mul, Units.inv_mul_cancel_left, map_mul,
    mul_left_comm]

private theorem ratPadic_trivial_unitary :
    (⟨Circle.coeHom, continuous_subtype_val⟩ : ContinuousMonoidHom Circle ℂ).comp
      (1 : PontryaginDual Kˣ) = (1 : QuasiCharacter Kˣ) := by
  ext u
  rfl

/-- Paper: Example 3.3.2.3, p. 117. On Re s > 0 the local integral on ℤₚ is
bₚ / (1 − p⁻ˢ). -/
theorem ratPadic_integerBall_integral (s : ℂ) (hs : 0 < s.re) :
    localIdelicZetaIntegral μ (fun x ↦ B₀ (Multiplicative.ofAdd x)) (cₛ s) =
      (ratPadicUnitMass p : ℂ) / (1 - (p.val : ℂ) ^ (-s)) := by
  have h₀ := finiteLocalIdelicZetaIntegral_integrable v B₀ 1 hs
  have h₁ := finiteLocalIdelicZetaIntegral_integrable v B₁ 1 hs
  rw [ratPadic_trivial_unitary p] at h₀ h₁
  have hsplit :
      localIdelicZetaIntegral μ (fun x ↦ B₀ (Multiplicative.ofAdd x)) (cₛ s) -
        localIdelicZetaIntegral μ (fun x ↦ B₁ (Multiplicative.ofAdd x)) (cₛ s) =
        (ratPadicUnitMass p : ℂ) := by
    rw [← ratPadic_unitShell_integral p s, ← ratPadic_ballDifference_eq_indicator]
    simp only [localIdelicZetaIntegral]
    rw [← integral_sub h₀ h₁]
    exact integral_congr_ae (ae_of_all _ fun u ↦ (sub_mul _ _ _).symm)
  have hpow : ‖(p.val : ℂ) ^ (-s)‖ < 1 := by
    have hp := ratPadic_one_lt_prime p
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans hp),
      Complex.neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg hp (neg_lt_zero.mpr hs)
  have hD : 1 - (p.val : ℂ) ^ (-s) ≠ 0 := by
    intro h
    rw [← sub_eq_zero.mp h, norm_one] at hpow
    exact lt_irrefl _ hpow
  apply (eq_div_iff hD).mpr
  rw [ratPadic_primeBall_dilate] at hsplit
  linear_combination hsplit

/-- Paper: Example 3.3.2.3, p. 117. On Re s > 0 the local integral on pℤₚ is
bₚ p⁻ˢ / (1 − p⁻ˢ). -/
theorem ratPadic_primeBall_integral (s : ℂ) (hs : 0 < s.re) :
    localIdelicZetaIntegral μ (fun x ↦ B₁ (Multiplicative.ofAdd x)) (cₛ s) =
      (ratPadicUnitMass p : ℂ) * (p.val : ℂ) ^ (-s) / (1 - (p.val : ℂ) ^ (-s)) := by
  rw [ratPadic_primeBall_dilate, ratPadic_integerBall_integral p s hs, ← mul_div_assoc,
    mul_comm ((p.val : ℂ) ^ (-s))]

private theorem ratPadic_complex_log : Complex.log (p.val : ℂ) = (Real.log p.val : ℂ) := by
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg _)]

private theorem ratPadic_log_mul_period (k : ℤ) :
    (Real.log p.val : ℂ) * sₖ(k) = (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
  have hl : (Real.log p.val : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.log_pos (ratPadic_one_lt_prime p)).ne'
  rw [mul_div_cancel₀ _ hl, mul_comm]

/-- Paper: Example 3.3.2.3, p. 117. At every lift sₖ = 2πik/log p, the power p^(−sₖ) is one. -/
theorem ratPadic_negPow_at_period (k : ℤ) : (p.val : ℂ) ^ (-sₖ(k)) = 1 := by
  rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr p.property.ne_zero), ratPadic_complex_log,
    mul_neg, ratPadic_log_mul_period, ← neg_mul, ← Int.cast_neg,
    Complex.exp_int_mul_two_pi_mul_I]

/-- Paper: Example 3.3.2.3, p. 117. At each sₖ the derivative of 1 − p⁻ˢ is log p. -/
theorem ratPadic_denominator_hasDerivAt_period (k : ℤ) :
    HasDerivAt (fun s : ℂ ↦ 1 - (p.val : ℂ) ^ (-s)) (Real.log p.val : ℂ) sₖ(k) := by
  have hp : (p.val : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr p.property.ne_zero
  simpa only [Pi.neg_apply, id_eq, ratPadic_negPow_at_period, ratPadic_complex_log, one_mul, mul_neg,
    mul_one, neg_neg] using
    ((hasDerivAt_id sₖ(k)).neg.const_cpow (c := (p.val : ℂ)) (Or.inl hp)).const_sub 1

private theorem ratPadic_normTwist_at_period (k : ℤ) :
    (cₛ sₖ(k) : QuasiCharacter Kˣ) = 1 := by
  ext1 u
  have hu : 0 < ‖u.val‖ := norm_pos_iff.mpr u.ne_zero
  change cₛ sₖ(k) u = 1
  rw [ratPadic_normTwist_apply, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hu.ne'),
    ← Complex.ofReal_log hu.le, ratPadic_norm_zpow p u.val u.ne_zero,
    Real.log_zpow, Complex.ofReal_mul, Complex.ofReal_intCast,
    mul_assoc, ratPadic_log_mul_period, ← mul_assoc, ← Int.cast_mul,
    Complex.exp_int_mul_two_pi_mul_I]

/-- Paper: Example 3.3.2.3, p. 117. At each sₖ the continued local integral of
the integer ball has residue bₚ / log p. -/
theorem ratPadic_integerBall_residue (k : ℤ) :
    Tendsto (fun s : ℂ ↦ (s - sₖ(k)) * finiteLocalIdelicZFunction v B₀ (cₛ s))
      (𝓝[≠] sₖ(k)) (𝓝 ((ratPadicUnitMass p : ℂ) / (Real.log p.val : ℂ))) := by
  have h := finiteLocalIdelicZFunction_residue v B₀ 1 sₖ(k)
  rw [ratPadic_trivial_unitary p] at h
  simpa only [ratPadic_absNorm p, (ratPadic_ballValues_zero p).1, mul_one, ratPadicUnitMass,
    measureReal_def] using
    h (ratPadic_normTwist_at_period p k)

/-- Paper: Example 3.3.2.3, p. 117. At each sₖ the continued local integral of
the ball pℤₚ has the same residue bₚ / log p. -/
theorem ratPadic_primeBall_residue (k : ℤ) :
    Tendsto (fun s : ℂ ↦ (s - sₖ(k)) * finiteLocalIdelicZFunction v B₁ (cₛ s))
      (𝓝[≠] sₖ(k)) (𝓝 ((ratPadicUnitMass p : ℂ) / (Real.log p.val : ℂ))) := by
  have h := finiteLocalIdelicZFunction_residue v B₁ 1 sₖ(k)
  rw [ratPadic_trivial_unitary p] at h
  simpa only [ratPadic_absNorm p, (ratPadic_ballValues_zero p).2, mul_one, ratPadicUnitMass,
    measureReal_def] using
    h (ratPadic_normTwist_at_period p k)

/-- Paper: Example 3.3.2.3, p. 117. The difference of the ball indicators is the
indicator of the integer units, as functions on the whole local field. -/
theorem ratPadic_ballDifference_apply (x : K) :
    (B₀ - B₁) (Multiplicative.ofAdd x) =
      (Units.val '' (O).units).indicator (fun _ ↦ (1 : ℂ)) x := by
  exact congrFun (ratPadic_ballDifference_eq_indicator p) x

/-- Paper: Example 3.3.2.3, p. 117. The normalized absolute value equals one on the
support of the unit-shell test. -/
theorem ratPadic_norm_on_ballDifference_support (x : K)
    (hx : (B₀ - B₁) (Multiplicative.ofAdd x) ≠ 0) : ‖x‖ = 1 := by
  by_contra hn
  rw [ratPadic_ballDifference_apply,
    indicator_of_notMem (mt (ratPadic_mem_unitShell_iff p x).mp hn)] at hx
  exact hx rfl

/-- Paper: Example 3.3.2.3, p. 117. The actual integral of the difference of the
two tests equals the unit mass for every complex exponent. -/
theorem ratPadic_ballDifference_integral (s : ℂ) :
    localIdelicZetaIntegral μ (fun x ↦ (B₀ - B₁) (Multiplicative.ofAdd x)) (cₛ s) =
      (ratPadicUnitMass p : ℂ) := by
  rw [ratPadic_ballDifference_eq_indicator]
  exact ratPadic_unitShell_integral p s

/-- Paper: Example 3.3.2.3, p. 117. The chapter's multiplicative measure gives the
p-adic integer units mass one. -/
theorem ratPadicUnitMass_eq_one : ratPadicUnitMass p = 1 := by
  rw [ratPadicUnitMass, measureReal_def, ratPadic_integerUnits_measure, ENNReal.toReal_one]

/-- Paper: Example 3.3.2.3, p. 117. The different of ℚₚ over itself is the unit ideal. -/
theorem ratPadic_different_self : differentIdeal O O = 1 := by
  rw [Ideal.one_eq_top, Ideal.eq_top_iff_one]
  have h : Algebra.adjoin K {algebraMap O K 0} = ⊤ :=
    top_unique fun x _ ↦
      (Algebra.adjoin K {algebraMap O K 0}).algebraMap_mem x
  have hmin : minpoly O (0 : O) = Polynomial.X := by
    simpa using minpoly.eq_X_sub_C_of_algebraMap_inj (0 : O)
      (FaithfulSMul.algebraMap_injective O O)
  simpa only [hmin, Polynomial.derivative_X, map_one] using
    aeval_derivative_mem_differentIdeal O K K (0 : O) h

end RiemannMasullo
