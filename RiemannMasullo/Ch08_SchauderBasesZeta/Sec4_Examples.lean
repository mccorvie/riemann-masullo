module

public import RiemannMasullo.Ch08_SchauderBasesZeta.Sec4
public import Mathlib.NumberTheory.Padics.HeightOneSpectrum

/-! # The invariant Fourier region at a single rational prime -/

@[expose] public noncomputable section

open IsDedekindDomain NumberField

namespace RiemannMasullo
set_option quotPrecheck false

variable (p : Nat.Primes)

local notation "place" => (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm p
local notation "S" => ({place} : Finset (HeightOneSpectrum (𝓞 ℚ)))
local notation "A" => SAdeleRing ℚ S
local notation "point(" n ")" => ((p.val : A) ^ (n : ℕ))

/-- Paper: Example 8.4.2.3, p. 473. The diagonal rational power comes from an S-unit. -/
theorem ratPrimePower_isSUnit (n : ℕ) :
    ∃ u : ((S : Set (HeightOneSpectrum (𝓞 ℚ))).integer ℚ)ˣ,
      (u.val : ℚ) = (p.val : ℚ) ^ n := by
  have hp : (p.val : ℚ) ≠ 0 := by exact_mod_cast p.property.ne_zero
  have hval (v : HeightOneSpectrum (𝓞 ℚ)) (hv : v ∉ (S : Set _)) :
      v.valuation ℚ (p.val : ℚ) = 1 := by
    rw [← map_natCast (algebraMap (𝓞 ℚ) ℚ)]
    apply v.valuation_eq_one_iff_notMem.mpr
    intro hmem
    have hd : (Rat.HeightOneSpectrum.primesEquiv v).val ∣ p.val :=
      (Rat.HeightOneSpectrum.natGenerator_dvd_iff v).mpr (by
        rw [← map_natCast (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ))]
        exact Ideal.mem_map_of_mem _ hmem)
    rcases (Nat.dvd_prime p.property).mp hd with h | h
    · exact (Rat.HeightOneSpectrum.primesEquiv v).property.ne_one h
    · apply hv
      have he : v = place := Rat.HeightOneSpectrum.primesEquiv.eq_symm_apply.mpr (Subtype.ext h)
      exact Finset.mem_singleton.mpr he
  let u : (S : Set (HeightOneSpectrum (𝓞 ℚ))).unit ℚ :=
    ⟨Units.mk0 ((p.val : ℚ) ^ n) (pow_ne_zero _ hp), fun v hv ↦ by
      simp only [Units.val_mk0, map_pow, hval v hv, one_pow]⟩
  exact ⟨(S : Set (HeightOneSpectrum (𝓞 ℚ))).unitEquivUnitsInteger ℚ u, rfl⟩

/-- Paper: Example 8.4.2.3, p. 473. The product of the local absolute values at
the point with both coordinates one is one. -/
theorem ratPrimePW_one_product :
    ‖(1 : A).1 Rat.infinitePlace‖ * ‖(1 : A).2 ⟨place, Finset.mem_singleton_self _⟩‖ = 1 := by
  change ‖(1 : Rat.infinitePlace.Completion)‖ * ‖(1 : (place).adicCompletion ℚ)‖ = 1
  simp only [norm_one, mul_one]

/-- Paper: Example 8.4.2.3, p. 473. The real absolute value of the diagonal
power is the ordinary positive power of the prime. -/
theorem ratPrimePower_real_norm (n : ℕ) :
    ‖point(n).1 Rat.infinitePlace‖ = (p.val : ℝ) ^ n := by
  change ‖(p.val : Rat.infinitePlace.Completion) ^ n‖ = _
  rw [norm_pow, ← Rat.cast_natCast, InfinitePlace.Completion.Rat.norm_infinitePlace_completion,
    abs_of_nonneg (show 0 ≤ (p.val : ℚ) from Nat.cast_nonneg _), Rat.cast_natCast]

/-- Paper: Example 8.4.2.3, p. 473. The finite absolute value of the same
power is the reciprocal of its real absolute value. -/
theorem ratPrimePower_finite_norm (n : ℕ) :
    ‖point(n).2 ⟨place, Finset.mem_singleton_self _⟩‖ = ((p.val : ℝ) ^ n)⁻¹ := by
  let v : HeightOneSpectrum (𝓞 ℚ) := place
  change ‖(p.val : v.adicCompletion ℚ) ^ n‖ = _
  let e := Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)
  have hp : Rat.HeightOneSpectrum.natGenerator v = p.val :=
    congrArg Subtype.val (Rat.HeightOneSpectrum.primesEquiv.apply_symm_apply p)
  have hspan : v.asIdeal = Ideal.span {(p.val : 𝓞 ℚ)} := by
    apply (Ideal.relIsoOfBijective e.toRingHom e.bijective).symm.injective
    change Ideal.map e.toRingHom _ = Ideal.map e.toRingHom _
    rw [Ideal.map_span, Set.image_singleton, map_natCast, ← hp]
    exact (Rat.HeightOneSpectrum.span_natGenerator v).symm
  have hnorm : v.asIdeal.absNorm = p.val := by
    rw [hspan, Ideal.absNorm_span_natCast,
      Rat.ringOfIntegersEquiv.toAddEquiv.toIntLinearEquiv.finrank_eq, Module.finrank_self, pow_one]
  have hval : v.intValuation (p.val : 𝓞 ℚ) = WithZero.exp (-1 : ℤ) :=
    v.intValuation_singleton (by exact_mod_cast p.property.ne_zero) hspan
  have hcast : FinitePlace.embedding v (algebraMap (𝓞 ℚ) ℚ (p.val : 𝓞 ℚ)) =
      (p.val : v.adicCompletion ℚ) := by rw [map_natCast, map_natCast]
  have hbase : ‖(p.val : v.adicCompletion ℚ)‖ = (p.val : ℝ)⁻¹ := by
    rw [← hcast, FinitePlace.norm_embedding_int, hval,
      WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero, WithZero.log_exp]
    simp [hnorm]
  rw [norm_pow, hbase, inv_pow]

/-- Paper: Example 8.4.2.3, p. 473. The two absolute values multiply to one. -/
theorem ratPrimePower_norm_product (n : ℕ) :
    ‖point(n).1 Rat.infinitePlace‖ * ‖point(n).2 ⟨place, Finset.mem_singleton_self _⟩‖ = 1 := by
  rw [ratPrimePower_real_norm, ratPrimePower_finite_norm]
  exact mul_inv_cancel₀ (pow_ne_zero _ (by exact_mod_cast p.property.ne_zero))

/-- Paper: Example 8.4.2.3, p. 473. Every diagonal power belongs to the invariant
region at level one. -/
theorem ratPrimePower_mem_productRegion (n : ℕ) :
    point(n) ∈ sLocalPWProductRegion S 1 := by
  let : Subsingleton (S : Type _) := Finset.card_le_one_iff_subsingleton_coe.mp (by simp)
  change (∏ w : InfinitePlace ℚ, ‖point(n).1 w‖ ^ w.mult) *
    (∏ v : S, ‖point(n).2 v‖) ≤ 1
  rw [Fintype.prod_subsingleton _ Rat.infinitePlace,
    Fintype.prod_subsingleton _ (⟨place, Finset.mem_singleton_self _⟩ : S),
    Rat.isReal_infinitePlace.mult_eq_one, pow_one, ratPrimePower_norm_product]

/-- Paper: Example 8.4.2.3, p. 473. For each positive box radius there is a
diagonal power whose real coordinate exceeds the radius and hence lies outside the box. -/
theorem ratPrimePower_exists_outside_box (X : ℝ) (hX : 0 < X) :
    ∃ n : ℕ, X < (p.val : ℝ) ^ n ∧ point(n) ∉ sLocalPWBox S X := by
  have hp : (1 : ℝ) < p.val := by exact_mod_cast p.property.one_lt
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (X + X) hp
  have hlt : X < (p.val : ℝ) ^ n := (lt_add_of_pos_right X hX).trans hn
  refine ⟨n, hlt, fun hbox ↦ ?_⟩
  have h := hbox.1 Rat.infinitePlace
  rw [Rat.isReal_infinitePlace.mult_eq_one, pow_one, ratPrimePower_real_norm] at h
  exact (not_lt_of_ge h) hlt

/-- Paper: Example 8.4.2.3, p. 473. No fixed positive coordinate bound contains
the invariant region at level one. -/
theorem ratPrimePW_productRegion_not_subset_box (X : ℝ) (hX : 0 < X) :
    ¬ sLocalPWProductRegion S 1 ⊆ sLocalPWBox S X := by
  intro hsub
  obtain ⟨n, _, hn⟩ := ratPrimePower_exists_outside_box p X hX
  exact hn (hsub (ratPrimePower_mem_productRegion p n))

end RiemannMasullo
