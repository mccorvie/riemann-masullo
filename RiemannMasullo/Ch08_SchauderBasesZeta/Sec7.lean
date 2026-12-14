module

public import RiemannMasullo.Ch08_SchauderBasesZeta.Sec2

/-! # §8.7 The rational pole divisor

`S` lists the finite places of ℚ. The real place is included in the S-local Hecke
L-function. At a finite place the absolute ideal norm is the rational prime itself.
-/

public noncomputable section

open IsDedekindDomain NumberField

namespace RiemannMasullo

variable (S : Finset (HeightOneSpectrum (𝓞 ℚ)))

local notation "trivialChart" => quasiCharacterNormTwist (G := SIdeleQuotient ℚ S)
  (sIdeleQuotientNorm ℚ S) (IsProperMap.continuous (isProperMap_sIdeleQuotientNorm ℚ S)) 1

private theorem rat_trivial_archEuler (w : InfinitePlace ℚ) (s : ℂ) :
    infiniteLocalEulerFactor w (sLocalInfiniteRestriction w (trivialChart s)) =
      Complex.Gammaℝ s := by
  have hw : w.IsReal := (Subsingleton.elim Rat.infinitePlace w) ▸ Rat.isReal_infinitePlace
  convert infiniteLocalEulerFactor_real_norm w hw s using 2
  apply ContinuousMonoidHom.ext
  intro g
  change _ = (((1 : PontryaginDual w.Completionˣ) g : Circle) : ℂ) * _ ^ s
  rw [PontryaginDual.one_apply, Circle.coe_one, one_mul]
  exact sLocalInfiniteRestriction_normTwist (S := S) w s g

private theorem rat_trivial_finiteEuler (v : S) (s : ℂ) :
    finiteLocalEulerFactor v.val (sLocalFiniteRestriction v (trivialChart s)) =
      (1 - (v.val.asIdeal.absNorm : ℂ) ^ (-s))⁻¹ := by
  have hval (g : (v.val.adicCompletion ℚ)ˣ) :
      sLocalFiniteRestriction v (trivialChart s) g = ((‖g.val‖ : ℝ) : ℂ) ^ s := by
    obtain ⟨y, hy⟩ : ∃ y : SIdeleQuotient ℚ S, ∀ c : QuasiCharacter (SIdeleQuotient ℚ S),
        sLocalFiniteRestriction v c g = c y := ⟨_, fun _ ↦ rfl⟩
    have hn : sLocalFiniteRestriction v (trivialChart 1) g = (‖g.val‖ : ℂ) :=
      sLocalFiniteRestriction_norm v g
    rw [hy] at hn ⊢
    let N : ℂ := (((sIdeleQuotientNorm ℚ S y : NNReal) : ℝ) : ℂ)
    change (1 : ℂ) * N ^ (1 : ℂ) = _ at hn
    change (1 : ℂ) * N ^ s = _
    rw [one_mul, Complex.cpow_one] at hn
    rw [one_mul, hn]
  have hunr (u : (HeightOneSpectrum.adicCompletionIntegers ℚ v.val)ˣ) :
      sLocalFiniteRestriction v (trivialChart s)
        (Units.map (HeightOneSpectrum.adicCompletionIntegers ℚ v.val).subtype.toMonoidHom u) =
        1 := by
    have hu : ‖(Units.map (HeightOneSpectrum.adicCompletionIntegers ℚ v.val).subtype.toMonoidHom
        u : (v.val.adicCompletion ℚ)ˣ).val‖ = 1 :=
      Valued.toNormedField.norm_eq_one_iff.mpr
        ((HeightOneSpectrum.adicCompletionIntegers.mem_units_iff_valued_eq_one
          (a := Units.map (v.val.adicCompletionIntegers ℚ).subtype.toMonoidHom u)).mp
          ⟨u.val.property, u.inv.property⟩)
    rw [hval, hu, Complex.ofReal_one, Complex.one_cpow]
  unfold finiteLocalEulerFactor
  rw [ite_eq_left hunr]
  dsimp only
  rw [hval, Units.val_mk0, norm_uniformizer_adicCompletion v.val _
    (Valued.v : Valuation (v.val.adicCompletion ℚ)
      (WithZero (Multiplicative ℤ))).exists_isUniformizer_of_isCyclic_of_nontrivial.choose_spec,
    Complex.ofReal_inv, Complex.inv_cpow_ofReal_nonneg (Nat.cast_nonneg _) s,
    ← Complex.cpow_neg, Complex.ofReal_natCast]

/-- Paper: §8.7, p. 512.
On the norm twists of the trivial character, the S-local Hecke L-function is the
real gamma factor times the geometric Euler factor for each selected prime. -/
theorem sLocalHeckeL_rat_trivial (s : ℂ) :
    sLocalHeckeL (trivialChart s) =
      Complex.Gammaℝ s * ∏ p ∈ S, (1 - (p.asIdeal.absNorm : ℂ) ^ (-s))⁻¹ := by
  let : Unique (InfinitePlace ℚ) := ⟨⟨Rat.infinitePlace⟩, fun _ ↦ Subsingleton.elim _ _⟩
  rw [sLocalHeckeL, Fintype.prod_unique, rat_trivial_archEuler]
  simp only [rat_trivial_finiteEuler, Finset.univ_eq_attach]
  rw [Finset.prod_attach S (fun p ↦ (1 - (p.asIdeal.absNorm : ℂ) ^ (-s))⁻¹)]

/-- Centering the norm coordinate at the twist by `s` shifts the order computation to `s`. -/
private theorem meromorphicOrderAt_rat_trivialChart (E : QuasiCharacter (SIdeleQuotient ℚ S) → ℂ)
    (s : ℂ) :
    meromorphicOrderAt (fun z ↦ E (quasiCharacterNormTwist (sIdeleQuotientNorm ℚ S)
      (isProperMap_sIdeleQuotientNorm ℚ S).continuous (trivialChart s) z)) 0 =
    meromorphicOrderAt (fun z ↦ E (trivialChart z)) s := by
  have he : (fun z ↦ E (quasiCharacterNormTwist (sIdeleQuotientNorm ℚ S)
      (isProperMap_sIdeleQuotientNorm ℚ S).continuous (trivialChart s) z)) =
      (fun z ↦ E (trivialChart z)) ∘ (· + s) := by
    funext z
    apply congrArg E
    ext1 g
    let N : ℂ := (((sIdeleQuotientNorm ℚ S g : NNReal) : ℝ) : ℂ)
    have hN : N ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (NNReal.coe_ne_zero.mpr (sIdeleQuotientNorm ℚ S g).ne_zero)
    change (1 : ℂ) * N ^ s * N ^ z = 1 * N ^ (z + s)
    rw [add_comm z s, Complex.cpow_add _ _ hN, mul_assoc]
  rw [he, meromorphicOrderAt_comp_add_const_eq_meromorphicOrderAt, zero_add]

/-- The poles of the reciprocal of a nonzero entire function are exactly its zeros. -/
private theorem meromorphicOrderAt_inv_lt_zero_iff {G : ℂ → ℂ} (hG : Differentiable ℂ G)
    {y : ℂ} (hy : G y ≠ 0) (s : ℂ) :
    meromorphicOrderAt (fun z ↦ (G z)⁻¹) s < 0 ↔ G s = 0 := by
  have hA := hG.analyticAt s
  have htop : analyticOrderAt G s ≠ ⊤ := by
    intro h
    rw [analyticOrderAt_eq_top] at h
    exact hy (AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (fun z _ ↦ hG.analyticAt z) isPreconnected_univ (Set.mem_univ s) h (Set.mem_univ y))
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp htop
  change meromorphicOrderAt G⁻¹ s < 0 ↔ _
  rw [meromorphicOrderAt_inv, hA.meromorphicOrderAt_eq, ← hA.analyticOrderAt_ne_zero, ← hn]
  rw [ENat.map_natCast]
  change ((-(n : ℤ) : ℤ) : WithTop ℤ) < ((0 : ℤ) : WithTop ℤ) ↔ _
  have hzero : (n : ENat) = 0 ↔ n = 0 := by exact_mod_cast Iff.rfl
  simpa only [WithTop.coe_lt_coe, neg_lt_zero, Int.natCast_pos, Ne, hzero] using
    (Nat.pos_iff_ne_zero : 0 < n ↔ n ≠ 0)

/-- Paper: §8.7, p. 512.
The real place contributes precisely at the nonpositive even integers. -/
theorem mem_sLocalArchPolePlaces_rat_iff (w : InfinitePlace ℚ) (s : ℂ) :
    w ∈ sLocalArchPolePlaces (trivialChart s) ↔ ∃ n : ℕ, s = -(2 * (n : ℂ)) := by
  simp only [sLocalArchPolePlaces, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [meromorphicOrderAt_rat_trivialChart S (fun c ↦
    infiniteLocalEulerFactor w (sLocalInfiniteRestriction w c)) s]
  simp_rw [rat_trivial_archEuler]
  have h₁ : (Complex.Gammaℝ 1)⁻¹ ≠ 0 :=
    inv_ne_zero (Complex.Gammaℝ_ne_zero_of_re_pos (by simp))
  simpa only [inv_inv, inv_eq_zero, Complex.Gammaℝ_eq_zero_iff] using
    meromorphicOrderAt_inv_lt_zero_iff Complex.differentiable_Gammaℝ_inv h₁ s

private theorem rat_absNorm_log_pos (p : HeightOneSpectrum (𝓞 ℚ)) :
    0 < Real.log (p.asIdeal.absNorm : ℝ) :=
  Real.log_pos (by exact_mod_cast HeightOneSpectrum.one_lt_absNorm p)

/-- Paper: §8.7, p. 512.
The place at a prime `p` contributes precisely at the integer multiples of
`2πi / log p`. -/
theorem mem_sLocalFinitePolePlaces_rat_iff (p : S) (s : ℂ) :
    p ∈ sLocalFinitePolePlaces (trivialChart s) ↔
      ∃ k : ℤ, s = 2 * (Real.pi : ℂ) * Complex.I * k / Real.log p.val.asIdeal.absNorm := by
  simp only [sLocalFinitePolePlaces, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [meromorphicOrderAt_rat_trivialChart S (fun c ↦
    finiteLocalEulerFactor p.val (sLocalFiniteRestriction p c)) s]
  simp_rw [rat_trivial_finiteEuler]
  let q := p.val.asIdeal.absNorm
  have hq : 1 < q := HeightOneSpectrum.one_lt_absNorm p.val
  have hq₀ : (q : ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans hq).ne'
  let G : ℂ → ℂ := fun z ↦ 1 - (q : ℂ) ^ (-z)
  have hG : Differentiable ℂ G :=
    (differentiable_const _).sub (differentiable_id.neg.const_cpow (Or.inl hq₀))
  have hG_neg_one : G (-1) ≠ 0 := by
    have hq₁ : (1 : ℂ) ≠ q := by exact_mod_cast hq.ne
    simpa only [G, neg_neg, Complex.cpow_one, sub_ne_zero] using hq₁
  rw [meromorphicOrderAt_inv_lt_zero_iff hG hG_neg_one s]
  have hlog : (Real.log (q : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (rat_absNorm_log_pos p.val).ne'
  change 1 - (q : ℂ) ^ (-s) = 0 ↔ _
  rw [sub_eq_zero, eq_comm (a := (1 : ℂ)), Complex.cpow_def_of_ne_zero hq₀,
    ← Complex.natCast_log, Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨-k, (eq_div_iff hlog).2 ?_⟩
    rw [Int.cast_neg]
    linear_combination -hk
  · rintro ⟨k, hk⟩
    refine ⟨-k, ?_⟩
    have hk' := (eq_div_iff hlog).1 hk
    rw [Int.cast_neg]
    linear_combination -hk'

/-- Paper: §8.7, p. 512.
At zero the pole multiplicity is one for the real place plus the number of finite primes. -/
theorem sLocalRhoPoleOrder_rat_zero :
    sLocalRhoPoleOrder (trivialChart 0) = 1 + S.card := by
  let : Unique (InfinitePlace ℚ) := ⟨⟨Rat.infinitePlace⟩, fun _ ↦ Subsingleton.elim _ _⟩
  have ha : sLocalArchPolePlaces (trivialChart 0) = Finset.univ :=
    Finset.eq_univ_iff_forall.mpr fun w ↦ (mem_sLocalArchPolePlaces_rat_iff S w 0).2 ⟨0, by simp⟩
  have hf : sLocalFinitePolePlaces (trivialChart 0) = Finset.univ :=
    Finset.eq_univ_iff_forall.mpr fun p ↦ (mem_sLocalFinitePolePlaces_rat_iff S p 0).2 ⟨0, by simp⟩
  rw [sLocalRhoPoleOrder_eq_card_polePlaces, ha, hf]
  simp only [Finset.card_univ, Fintype.card_unique, Fintype.card_coe]

/-- The absolute norm of a rational prime ideal is its associated prime number. -/
private theorem rat_absNorm_eq_prime (p : HeightOneSpectrum (𝓞 ℚ)) :
    p.asIdeal.absNorm = (Rat.HeightOneSpectrum.primesEquiv p).val := by
  have h : Ideal.span {((Rat.HeightOneSpectrum.primesEquiv p).val : 𝓞 ℚ)} = p.asIdeal := by
    let e := Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)
    apply (Ideal.relIsoOfBijective e.toRingHom e.bijective).symm.injective
    change Ideal.map e.toRingHom _ = Ideal.map e.toRingHom _
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
    exact Rat.HeightOneSpectrum.span_natGenerator p
  rw [← h, RatRingOfIntegers.absNorm_span_natCast]

/-- A shared nonzero pole gives an equality of positive powers of the two primes. -/
private theorem rat_finitePolePlaces_unique {s : ℂ} (hs : s ≠ 0) {p q : S}
    (hp : p ∈ sLocalFinitePolePlaces (trivialChart s))
    (hq : q ∈ sLocalFinitePolePlaces (trivialChart s)) : p = q := by
  obtain ⟨k, hk⟩ := (mem_sLocalFinitePolePlaces_rat_iff S p s).1 hp
  obtain ⟨l, hl⟩ := (mem_sLocalFinitePolePlaces_rat_iff S q s).1 hq
  have hk₀ : k ≠ 0 := by
    rintro rfl
    exact hs (by simpa using hk)
  have hl₀ : l ≠ 0 := by
    rintro rfl
    exact hs (by simpa using hl)
  have hpLog := rat_absNorm_log_pos p.val
  have hqLog := rat_absNorm_log_pos q.val
  have h := congrArg norm (hk.symm.trans hl)
  simp only [norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos, Complex.norm_I, mul_one, Complex.norm_intCast,
    abs_of_pos hpLog, abs_of_pos hqLog] at h
  have hmul := (div_eq_div_iff hpLog.ne' hqLog.ne').mp h
  have hlog : (l.natAbs : ℝ) * Real.log p.val.asIdeal.absNorm =
      (k.natAbs : ℝ) * Real.log q.val.asIdeal.absNorm := by
    rw [Nat.cast_natAbs, Nat.cast_natAbs, Int.cast_abs, Int.cast_abs]
    exact mul_left_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero)
      (by simpa only [mul_assoc] using hmul.symm)
  have hpow : (p.val.asIdeal.absNorm : ℝ) ^ l.natAbs =
      (q.val.asIdeal.absNorm : ℝ) ^ k.natAbs := by
    have hp₀ : (0 : ℝ) < p.val.asIdeal.absNorm := by
      exact_mod_cast zero_lt_one.trans (HeightOneSpectrum.one_lt_absNorm p.val)
    have hq₀ : (0 : ℝ) < q.val.asIdeal.absNorm := by
      exact_mod_cast zero_lt_one.trans (HeightOneSpectrum.one_lt_absNorm q.val)
    apply Real.log_injOn_pos (Set.mem_Ioi.mpr (pow_pos hp₀ _)) (Set.mem_Ioi.mpr (pow_pos hq₀ _))
    rwa [Real.log_pow, Real.log_pow]
  have hpowNat : p.val.asIdeal.absNorm ^ l.natAbs = q.val.asIdeal.absNorm ^ k.natAbs := by
    exact_mod_cast hpow
  rw [rat_absNorm_eq_prime, rat_absNorm_eq_prime] at hpowNat
  let e := Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)
  have he := (e p.val).property.pow_inj' (e q.val).property
    (Int.natAbs_ne_zero.mpr hl₀) (Int.natAbs_ne_zero.mpr hk₀) hpowNat
  exact Subtype.ext (e.injective (Subtype.ext he.1))

open Classical in
/-- Paper: §8.7, p. 512.
Away from zero the pole divisor has multiplicity one on the union of the real and
finite progressions and zero elsewhere. -/
theorem sLocalRhoPoleOrder_rat_of_ne_zero (s : ℂ) (hs : s ≠ 0) :
    sLocalRhoPoleOrder (trivialChart s) =
      if (∃ n : ℕ, s = -(2 * (n : ℂ))) ∨
          (∃ p ∈ S, ∃ k : ℤ, s = 2 * (Real.pi : ℂ) * Complex.I * k / Real.log p.asIdeal.absNorm)
        then 1 else 0 := by
  rw [sLocalRhoPoleOrder_eq_card_polePlaces]
  by_cases hArch : ∃ n : ℕ, s = -(2 * (n : ℂ))
  · rw [ite_eq_left (Or.inl hArch)]
    let : Unique (InfinitePlace ℚ) := ⟨⟨Rat.infinitePlace⟩, fun _ ↦ Subsingleton.elim _ _⟩
    have ha : sLocalArchPolePlaces (trivialChart s) = Finset.univ :=
      Finset.eq_univ_iff_forall.mpr fun w ↦ (mem_sLocalArchPolePlaces_rat_iff S w s).2 hArch
    have hf : sLocalFinitePolePlaces (trivialChart s) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨n, hn⟩ := hArch
      obtain ⟨k, hk⟩ := (mem_sLocalFinitePolePlaces_rat_iff S p s).1 hp
      have him : s.im = 0 := by simp [hn, Complex.mul_im]
      have hre : s.re = 0 := by
        rw [hk, Complex.div_ofReal_re]
        simp [Complex.mul_re, Complex.mul_im]
      exact hs (Complex.ext hre him)
    simp only [ha, hf, Finset.card_univ, Fintype.card_unique, Finset.card_empty, add_zero]
  · have ha : sLocalArchPolePlaces (trivialChart s) = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun w hw ↦
        hArch ((mem_sLocalArchPolePlaces_rat_iff S w s).1 hw)
    by_cases hFin : ∃ p ∈ S, ∃ k : ℤ,
        s = 2 * (Real.pi : ℂ) * Complex.I * k / Real.log p.asIdeal.absNorm
    · rw [ite_eq_left (Or.inr hFin)]
      obtain ⟨p, hp, hk⟩ := hFin
      let v : S := ⟨p, hp⟩
      have hv : v ∈ sLocalFinitePolePlaces (trivialChart s) :=
        (mem_sLocalFinitePolePlaces_rat_iff S v s).2 hk
      have hf : sLocalFinitePolePlaces (trivialChart s) = {v} :=
        Finset.eq_singleton_iff_unique_mem.mpr ⟨hv, fun w hw ↦ rat_finitePolePlaces_unique S hs hw hv⟩
      simp only [ha, hf, Finset.card_empty, Finset.card_singleton, zero_add]
    · have hf : sLocalFinitePolePlaces (trivialChart s) = ∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr fun p hp ↦
          hFin ⟨p.val, p.property, (mem_sLocalFinitePolePlaces_rat_iff S p s).1 hp⟩
      rw [ite_eq_right (not_or.mpr ⟨hArch, hFin⟩), ha, hf]
      simp only [Finset.card_empty, zero_add]

end RiemannMasullo
