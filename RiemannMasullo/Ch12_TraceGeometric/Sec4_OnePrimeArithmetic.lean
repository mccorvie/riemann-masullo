module

public import RiemannMasullo.AppA_AlgebraicNT.Sec3
import Mathlib.Data.Nat.Factors

/-! # The local unit coefficient in the rational one-prime chart -/

public noncomputable section

open IsDedekindDomain MeasureTheory NumberField Set

namespace RiemannMasullo.OnePrimePW

local instance {p : ℕ} [Fact p.Prime] : MeasurableSpace ℚ_[p] := borel _
local instance {p : ℕ} [Fact p.Prime] : BorelSpace ℚ_[p] := ⟨rfl⟩

/-- Paper: Example A.3.1.6, p. 557. Evaluating the Fourier transform of the
integer-unit indicator on a valuation shell gives the two nonzero shell coefficients. -/
theorem padicTamagawaFourier_integerUnits_zpow (p : ℕ) [Fact p.Prime] (k : ℤ)
    {u : ℚ_[p]} (hu : ‖u‖ = 1) :
    tamagawaFourier (padicTamagawaMeasure p) (padicStandardCharacter p)
        ({x : ℚ_[p] | ‖x‖ = 1}.indicator (fun _ ↦ (1 : ℂ)))
        ((p : ℚ_[p]) ^ k * u) =
      if 0 ≤ k then 1 - (p : ℂ)⁻¹ else if k = -1 then -(p : ℂ)⁻¹ else 0 := by
  let y : ℚ_[p] := (p : ℚ_[p]) ^ k * u
  let Z := Metric.closedBall (0 : ℚ_[p]) 1
  have hp : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp₀ : 0 < (p : ℝ) := zero_lt_one.trans hp
  have hp' : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hy : ‖y‖ = ((p : ℝ)⁻¹) ^ k := by
    simp only [y, norm_mul, norm_zpow, Padic.norm_p, hu, mul_one]
  have hy₁ : y ∈ Z ↔ 0 ≤ k := by
    rw [Metric.mem_closedBall, dist_zero_right, hy]
    exact zpow_le_one_iff_right_of_lt_one₀ (inv_pos.mpr hp₀) (inv_lt_one_of_one_lt₀ hp)
  have hscale : y ∈ (((p : ℚ_[p])⁻¹ * ·) '' Z) ↔ ‖(p : ℚ_[p]) * y‖ ≤ 1 := by
    constructor
    · rintro ⟨z, hz, hzy⟩
      rw [← hzy, ← mul_assoc, mul_inv_cancel₀ hp', one_mul]
      simpa only [Z, Metric.mem_closedBall, dist_zero_right] using hz
    · intro h
      refine ⟨(p : ℚ_[p]) * y, ?_, ?_⟩
      · simpa only [Z, Metric.mem_closedBall, dist_zero_right] using h
      · change (p : ℚ_[p])⁻¹ * ((p : ℚ_[p]) * y) = y
        rw [← mul_assoc, inv_mul_cancel₀ hp', one_mul]
  have hy₂ : y ∈ (((p : ℚ_[p])⁻¹ * ·) '' Z) ↔ -1 ≤ k := by
    have ha := zpow_add₀ (inv_ne_zero hp₀.ne') k (1 : ℤ)
    rw [zpow_one] at ha
    rw [hscale, norm_mul, Padic.norm_p, hy, mul_comm, ← ha,
      zpow_le_one_iff_right_of_lt_one₀ (inv_pos.mpr hp₀) (inv_lt_one_of_one_lt₀ hp)]
    omega
  change tamagawaFourier _ _ _ y = _
  simp only [padicTamagawaFourier_integerUnits, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  change Z.indicator _ y - (p : ℂ)⁻¹ * ((((p : ℚ_[p])⁻¹ * ·) '' Z).indicator _) y = _
  by_cases hk : 0 ≤ k
  · simp [hk, hy₁.mpr hk, hy₂.mpr (by omega)]
  · by_cases hk' : k = -1
    · simp [hk', mt hy₁.mp hk, hy₂.mpr (by omega)]
    · simp [hk, hk', mt hy₁.mp hk, mt hy₂.mp (by omega)]

/-- Paper: Example A.3.1.6, p. 557. At zero frequency the unit indicator
transform is its Tamagawa mass, `1 - p⁻¹`. -/
theorem padicTamagawaMeasure_real_integerUnits (p : ℕ) [Fact p.Prime] :
    (padicTamagawaMeasure p).real {x : ℚ_[p] | ‖x‖ = 1} = 1 - (p : ℝ)⁻¹ := by
  let U : Set ℚ_[p] := {x | ‖x‖ = 1}
  let Z := Metric.closedBall (0 : ℚ_[p]) 1
  have hU : MeasurableSet U := (isClosed_eq continuous_norm continuous_const).measurableSet
  have h₀ : (0 : ℚ_[p]) ∈ Z := Metric.mem_closedBall_self zero_le_one
  have h₁ : (0 : ℚ_[p]) ∈ (((p : ℚ_[p])⁻¹ * ·) '' Z) := ⟨0, h₀, mul_zero _⟩
  have h := congrFun (padicTamagawaFourier_integerUnits p) 0
  change tamagawaFourier (padicTamagawaMeasure p) (padicStandardCharacter p)
    (U.indicator fun _ ↦ (1 : ℂ)) 0 = Z.indicator (fun _ ↦ (1 : ℂ)) 0 -
      (p : ℂ)⁻¹ * ((((p : ℚ_[p])⁻¹ * ·) '' Z).indicator (fun _ ↦ (1 : ℂ))) 0 at h
  simp only [tamagawaFourier, mul_zero, padicStandardCharacter_zero, Circle.coe_one, star_one,
    mul_one, integral_indicator hU, setIntegral_const, Complex.real_smul, indicator_of_mem h₀,
    indicator_of_mem h₁] at h
  apply Complex.ofReal_injective
  simpa only [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_inv, Complex.ofReal_natCast] using h

/-- Paper: Example A.3.1.6, p. 557. The conjugate character average for the
mass-one p-adic unit sphere is constant on each valuation shell. -/
theorem padicUnitOrbitCharacterAverage_zpow (p : ℕ) [Fact p.Prime] (k : ℤ)
    {u : ℚ_[p]} (hu : ‖u‖ = 1) :
    (1 - (p : ℂ)⁻¹)⁻¹ *
      (∫ x in {x : ℚ_[p] | ‖x‖ = 1},
        star (padicStandardCharacter p (x * ((p : ℚ_[p]) ^ k * u)) : ℂ)
        ∂padicTamagawaMeasure p) =
      if 0 ≤ k then 1 else if k = -1 then -(p : ℂ)⁻¹ / (1 - (p : ℂ)⁻¹) else 0 := by
  let U : Set ℚ_[p] := {x | ‖x‖ = 1}
  have hU : MeasurableSet U := (isClosed_eq continuous_norm continuous_const).measurableSet
  have hp : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hc₀ : 0 < 1 - (p : ℝ)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hp)
  have hc : (1 - (p : ℂ)⁻¹) ≠ 0 := by
    simpa only [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_inv, Complex.ofReal_natCast]
      using (Complex.ofReal_ne_zero.mpr hc₀.ne')
  have hf := padicTamagawaFourier_integerUnits_zpow p k hu
  let g (x : ℚ_[p]) : ℂ := star (padicStandardCharacter p (x * ((p : ℚ_[p]) ^ k * u)) : ℂ)
  have he : (fun x ↦ U.indicator (fun _ ↦ (1 : ℂ)) x * g x) = U.indicator g := by
    funext x
    by_cases hx : x ∈ U <;> simp [hx]
  change (∫ x, U.indicator (fun _ ↦ (1 : ℂ)) x * g x ∂padicTamagawaMeasure p) = _ at hf
  rw [he, integral_indicator hU] at hf
  change (1 - (p : ℂ)⁻¹)⁻¹ * (∫ x in U, g x ∂padicTamagawaMeasure p) = _
  rw [hf]
  by_cases hk : 0 ≤ k
  · simp [hk, hc]
  · by_cases hk' : k = -1 <;> simp [hk, hk', div_eq_mul_inv, mul_comm]

/-- A nonzero finite coordinate has a unique valuation shell and can be
dilated into the unit sphere by the opposite prime power. -/
theorem padic_existsUnique_unit_shell (p : ℕ) [Fact p.Prime] {x : ℚ_[p]} (hx : x ≠ 0) :
    ∃! k : ℤ, ∃ u : ℚ_[p], ‖u‖ = 1 ∧ x = (p : ℚ_[p]) ^ k * u := by
  let k := x.valuation
  have hp : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp₀ : (p : ℝ) ≠ 0 := (zero_lt_one.trans hp).ne'
  have hp' : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  refine ⟨k, ⟨((p : ℚ_[p]) ^ k)⁻¹ * x, ?_, ?_⟩, ?_⟩
  · rw [norm_mul, norm_inv, norm_zpow, Padic.norm_p, inv_zpow, inv_inv,
      Padic.norm_eq_zpow_neg_valuation hx]
    change (p : ℝ) ^ k * (p : ℝ) ^ (-k) = 1
    rw [← zpow_add₀ hp₀, add_neg_cancel, zpow_zero]
  · rw [← mul_assoc, mul_inv_cancel₀ (zpow_ne_zero _ hp'), one_mul]
  · rintro j ⟨z, hz, hEq⟩
    have hj : ‖x‖ = (p : ℝ) ^ (-j) := by
      rw [hEq, norm_mul, norm_zpow, Padic.norm_p, hz, mul_one, inv_zpow, zpow_neg]
    have he : (p : ℝ) ^ (-j) = (p : ℝ) ^ (-k) :=
      hj.symm.trans (Padic.norm_eq_zpow_neg_valuation hx)
    exact neg_injective ((zpow_right_strictMono₀ hp).injective he)

private theorem ratNatGenerator_dvd_iff (v : HeightOneSpectrum (𝓞 ℚ)) (n : ℕ) :
    Rat.HeightOneSpectrum.natGenerator v ∣ n ↔ (n : 𝓞 ℚ) ∈ v.asIdeal := by
  rw [Rat.HeightOneSpectrum.natGenerator_dvd_iff,
    ← map_natCast (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)), Ideal.apply_mem_of_equiv_iff]

/-- In the rational one-prime chart the diagonal S-units are the signed
integer powers of the selected prime. The exponent is unique and the powers
have positive sign before taking the optional negation. -/
theorem rat_mem_singletonSUnits_iff_signed_prime_zpow (p : ℕ) (hp : p.Prime) (u : ℚˣ) :
    let v := (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨p, hp⟩
    u ∈ ({v} : Set (HeightOneSpectrum (𝓞 ℚ))).unit ℚ ↔
      ∃! j : ℤ, (u : ℚ) = (p : ℚ) ^ j ∨ (u : ℚ) = -((p : ℚ) ^ j) := by
  let e := Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)
  let v := e.symm ⟨p, hp⟩
  let S : Set (HeightOneSpectrum (𝓞 ℚ)) := {v}
  change u ∈ S.unit ℚ ↔ ∃! j : ℤ, (u : ℚ) = (p : ℚ) ^ j ∨ (u : ℚ) = -((p : ℚ) ^ j)
  have hV : Rat.HeightOneSpectrum.natGenerator v = p :=
    congrArg Subtype.val (e.apply_symm_apply (⟨p, hp⟩ : Nat.Primes))
  have hpLarge : 1 < (p : ℚ) := by exact_mod_cast hp.one_lt
  have hpPos : 0 < (p : ℚ) := zero_lt_one.trans hpLarge
  constructor
  · intro hu
    have hdenom (r : ℚ) (hr : ∀ w ≠ v, w.valuation ℚ r ≤ 1) :
        r.den = p ^ r.den.primeFactorsList.length := by
      refine Nat.eq_prime_pow_of_unique_prime_dvd r.den_ne_zero fun {q} hq hqd ↦ ?_
      by_contra hqp
      let w := e.symm ⟨q, hq⟩
      have hW : Rat.HeightOneSpectrum.natGenerator w = q :=
        congrArg Subtype.val (e.apply_symm_apply (⟨q, hq⟩ : Nat.Primes))
      have hwv : w ≠ v := fun heq ↦ hqp (hW.symm.trans ((congrArg _ heq).trans hV))
      refine (Rat.valuation_le_one_iff_den.mp (hr w hwv)) ((ratNatGenerator_dvd_iff w r.den).mp ?_)
      simpa only [hW] using hqd
    let r : ℚ := u
    let m := (r⁻¹).den.primeFactorsList.length
    let n := r.den.primeFactorsList.length
    have hrden : r.den = p ^ n :=
      hdenom r fun w hw ↦ (Set.unit_valuation_eq_one S ℚ ⟨u, hu⟩ (by simpa [S] using hw)).le
    have huri : u⁻¹ ∈ S.unit ℚ := (S.unit ℚ).inv_mem hu
    have hrnum : r.num.natAbs = p ^ m := by
      have h' := hdenom (r⁻¹) fun w hw ↦ by
        have h := Set.unit_valuation_eq_one S ℚ ⟨u⁻¹, huri⟩ (by simpa [S] using hw)
        simpa only [r, Units.val_inv_eq_inv_val] using h.le
      have hInv : (r⁻¹).den = r.num.natAbs := Rat.den_inv_of_ne_zero (show r ≠ 0 from u.ne_zero)
      exact hInv.symm.trans h'
    let j : ℤ := (m : ℤ) - (n : ℤ)
    have hAbs : |r| = (p : ℚ) ^ j := by
      calc
        |r| = (r.num.natAbs : ℚ) / (r.den : ℚ) := by
          conv_lhs => rw [← Rat.num_div_den r]
          rw [abs_div, abs_of_nonneg (show (0 : ℚ) ≤ (r.den : ℚ) from Nat.cast_nonneg _),
            Nat.cast_natAbs, Int.cast_abs]
        _ = (p : ℚ) ^ j := by
          change _ = (p : ℚ) ^ ((m : ℤ) - (n : ℤ))
          rw [hrnum, hrden, zpow_sub₀ hpPos.ne']
          simp only [Nat.cast_pow, zpow_natCast]
    refine ⟨j, ?_, ?_⟩
    · by_cases hr : 0 ≤ r
      · exact Or.inl (by simpa only [abs_of_nonneg hr] using hAbs)
      · exact Or.inr (neg_eq_iff_eq_neg.mp (by simpa only [abs_of_neg (lt_of_not_ge hr)] using hAbs))
    · intro k hk
      have hK : |r| = (p : ℚ) ^ k := by
        have hpos : 0 < (p : ℚ) ^ k := zpow_pos hpPos _
        rcases hk with h | h
        · change r = _ at h
          rw [h, abs_of_pos hpos]
        · change r = _ at h
          rw [h, abs_neg, abs_of_pos hpos]
      exact (zpow_right_strictMono₀ hpLarge).injective (hK.symm.trans hAbs)
  · rintro ⟨j, hj, _⟩
    let w : ℚˣ := Units.mk0 (p : ℚ) hpPos.ne'
    have hw : w ∈ S.unit ℚ := by
      change ∀ t : HeightOneSpectrum (𝓞 ℚ), t ∉ S → t.valuation ℚ (p : ℚ) = 1
      intro t ht
      have ht' : Rat.HeightOneSpectrum.natGenerator t ≠ p := fun he ↦
        ht (mem_singleton_iff.mpr (e.injective (Subtype.ext (he.trans hV.symm))))
      have h₁ : t.valuation ℚ (p : ℚ) ≤ 1 := by
        apply Rat.valuation_le_one_iff_den.mpr
        simp only [Rat.den_natCast, Nat.cast_one]
        exact fun h ↦ t.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h)
      have h₂ : t.valuation ℚ ((p : ℚ)⁻¹) ≤ 1 := by
        apply Rat.valuation_le_one_iff_den.mpr
        rw [Rat.den_inv_of_ne_zero hpPos.ne', Rat.num_natCast, Int.natAbs_natCast,
          ← ratNatGenerator_dvd_iff]
        exact fun hd ↦ ht' ((Nat.prime_dvd_prime_iff_eq (Rat.HeightOneSpectrum.prime_natGenerator t) hp).mp hd)
      rw [map_inv₀] at h₂
      have ht₀ : 0 < t.valuation ℚ (p : ℚ) :=
        WithZero.pos_iff_ne_zero.mpr ((map_ne_zero _).mpr hpPos.ne')
      exact h₁.antisymm ((inv_le_one₀ ht₀).mp h₂)
    have hnegu : (-1 : ℚˣ) ∈ S.unit ℚ := by
      change ∀ t : HeightOneSpectrum (𝓞 ℚ), t ∉ S → t.valuation ℚ ((-1 : ℚˣ) : ℚ) = 1
      intro t _
      simp
    have hpow : w ^ j ∈ S.unit ℚ := (S.unit ℚ).zpow_mem hw j
    rcases hj with hj | hj
    · have he : u = w ^ j := Units.ext (by simpa only [w, Units.val_zpow_eq_zpow_val, Units.val_mk0] using hj)
      exact he ▸ hpow
    · have he : u = (-1 : ℚˣ) * w ^ j := Units.ext (by
        simpa only [w, Units.val_mul, Units.coe_neg_one, Units.val_zpow_eq_zpow_val, Units.val_mk0,
          neg_one_mul, Units.val_neg] using hj)
      exact he ▸ (S.unit ℚ).mul_mem hnegu hpow

/-- Distinct sign and exponent pairs give distinct diagonal rational units. -/
theorem ratSignedPrimePower_injective (p : ℕ) (hp : p.Prime) :
    Function.Injective (fun a : Bool × ℤ ↦ if a.1 then (p : ℚ) ^ a.2 else -((p : ℚ) ^ a.2)) := by
  rintro ⟨s, j⟩ ⟨t, k⟩ h
  have hpLarge : 1 < (p : ℚ) := by exact_mod_cast hp.one_lt
  have hpPos : 0 < (p : ℚ) := zero_lt_one.trans hpLarge
  have hAbs (b : Bool) (n : ℤ) : |if b then (p : ℚ) ^ n else -((p : ℚ) ^ n)| = (p : ℚ) ^ n := by
    cases b <;> simp [abs_of_pos (zpow_pos hpPos n)]
  have hExp : j = k := (zpow_right_strictMono₀ hpLarge).injective (by
    simpa only [hAbs] using congrArg abs h)
  subst k
  have hPos : 0 < (p : ℚ) ^ j := zpow_pos hpPos j
  cases s <;> cases t <;> simp at h ⊢ <;> linarith

end RiemannMasullo.OnePrimePW
