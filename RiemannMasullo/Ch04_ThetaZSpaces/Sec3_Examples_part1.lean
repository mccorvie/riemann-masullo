module

public import RiemannMasullo.Ch04_ThetaZSpaces.Sec3a
public import Mathlib.NumberTheory.Padics.HeightOneSpectrum
public import RiemannMasullo.ForMathlib.NumberTheory.NumberField.Completion.FinitePlace

import Mathlib.NumberTheory.NumberField.Discriminant.Different

/-! # Principal value at the rational prime three and a complex Taylor monomial -/

@[expose] public noncomputable section

namespace RiemannMasullo

open Filter IsDedekindDomain MeasureTheory NumberField Set Topology
open scoped Classical Distributions SchwartzMap

namespace ThreeAdicPrincipalValue

set_option quotPrecheck false

local notation "v₃" => (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨3, Nat.prime_three⟩
local notation "K" => HeightOneSpectrum.adicCompletion ℚ v₃
local notation "O" => HeightOneSpectrum.adicCompletionIntegers ℚ v₃
local notation "U" => (O).unitGroup
local notation "V" => (O).principalUnitGroup
local notation "π₃" => Units.map (algebraMap ℚ K).toMonoidHom
  (Units.mk0 (3 : ℚ) (Nat.cast_ne_zero.mpr Nat.prime_three.ne_zero))
local notation "ball" => finiteStandardGaussian v₃ 1
local notation "smallBall" => schwartzBruhatUnitTranslate π₃ ball
local notation "shell" => (ball - smallBall)
local notation "PV" => finitePlacePrincipalValue v₃
local notation "μ" => finiteLocalMultiplicativeTamagawaMeasure ℚ v₃

local notation "ν₃" => (Valued.v : Valuation K (WithZero (Multiplicative ℤ)))

private theorem three_primeIdeal : (v₃).asIdeal = Ideal.span {(3 : 𝓞 ℚ)} := by
  let e := Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)
  have hgen : Rat.HeightOneSpectrum.natGenerator v₃ = 3 :=
    congrArg Subtype.val ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).apply_symm_apply
      ⟨3, Nat.prime_three⟩)
  have hmap : (v₃).asIdeal.map e = Ideal.span {(3 : ℤ)} := by
    dsimp only [e]
    simpa only [hgen, Nat.cast_ofNat] using (Rat.HeightOneSpectrum.span_natGenerator v₃).symm
  have hspan : (Ideal.span {(3 : 𝓞 ℚ)}).map e = Ideal.span {(3 : ℤ)} := by
    rw [Ideal.map_span, Set.image_singleton, map_ofNat]
  have h := congrArg (Ideal.comap e) (hmap.trans hspan.symm)
  rw [Ideal.comap_map_of_bijective e e.bijective,
    Ideal.comap_map_of_bijective e e.bijective] at h
  exact h

private theorem three_valuation : ν₃ (3 : K) = WithZero.exp (-1 : ℤ) := by
  have h : ν₃ (algebraMap (𝓞 ℚ) K 3) = (v₃).valuation ℚ (algebraMap (𝓞 ℚ) ℚ 3) :=
    (v₃).valuedAdicCompletion_eq_valuation (3 : 𝓞 ℚ)
  rw [HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.intValuation_singleton _ (by norm_num) three_primeIdeal] at h
  simpa only [map_ofNat] using h

/-- Paper: Example 4.3.1.6, p. 175. The element three is a uniformizer in
the completion of the rationals at three. -/
theorem three_isUniformizer :
    (Valued.v : Valuation K (WithZero (Multiplicative ℤ))).IsUniformizer (3 : K) := by
  rw [Valuation.IsUniformizer,
    Valuation.IsRankOneDiscrete.generator_eq_exp_neg_one_of_surjective
      ((v₃).valuedAdicCompletion_surjective ℚ)]
  exact three_valuation

private theorem mem_principalUnits (u : Kˣ) : u ∈ V ↔ ν₃ ((u : K) - 1) < 1 :=
  (O).mem_principalUnitGroup_iff u |>.trans
    ((ν₃).isEquiv_valuation_valuationSubring.lt_one_iff_lt_one).symm

private theorem div_three_mem_integers (x : K) : x / 3 ∈ (O : Set K) ↔ ν₃ x < 1 := by
  change ν₃ (x / 3) ≤ 1 ↔ _
  rw [map_div₀, three_valuation, div_le_iff₀ WithZero.exp_pos, one_mul]
  simpa only [← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero] using
    (WithZero.lt_mul_exp_iff_le (x := ν₃ x) (y := WithZero.exp (-1 : ℤ)) (by simp)).symm

private theorem three_ne_zero : (3 : K) ≠ 0 := by
  intro h
  have hval := three_valuation
  rw [h, map_zero] at hval
  exact WithZero.exp_pos.ne' hval.symm

private theorem mem_principalUnits_image (x : K) :
    x ∈ Units.val '' (V : Set Kˣ) ↔ ν₃ (x - 1) < 1 := by
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact (mem_principalUnits u).1 hu
  · intro hx
    have hval := (ν₃).map_one_add_of_lt hx
    rw [add_comm (1 : K), sub_add_cancel] at hval
    have hne : x ≠ 0 := by
      intro hz
      rw [hz, map_zero] at hval
      exact zero_ne_one hval
    exact ⟨Units.mk0 x hne, (mem_principalUnits _).2 hx, rfl⟩

/-- Paper: Example 4.3.1.6, p. 175. The principal units in the field are
the elements of the additive coset 1 + 3ℤ₃. -/
theorem principalUnits_eq :
    Units.val '' (V : Set Kˣ) = (fun x : K ↦ 1 + 3 * x) '' (O : Set K) := by
  ext y
  rw [mem_principalUnits_image, ← div_three_mem_integers]
  constructor
  · intro hy
    refine ⟨(y - 1) / 3, hy, ?_⟩
    change 1 + 3 * ((y - 1) / 3) = y
    rw [mul_comm (3 : K), div_mul_cancel₀ _ three_ne_zero, add_comm 1, sub_add_cancel]
  · rintro ⟨x, hx, rfl⟩
    change (1 + 3 * x - 1) / 3 ∈ (O : Set K)
    rwa [add_comm (1 : K), add_sub_cancel_right, mul_comm (3 : K),
      mul_div_cancel_right₀ _ three_ne_zero]

/-- Paper: Example 4.3.1.6, p. 175. The quotient of the integer units by
the principal units has two elements. -/
theorem quotient_card : Nat.card (U ⧸ (V).subgroupOf U) = 2 := by
  have hnorm : (v₃).asIdeal.absNorm = 3 := by
    rw [three_primeIdeal, Ideal.absNorm_span_singleton]
    change (Algebra.norm ℤ ((3 : ℕ) : 𝓞 ℚ)).natAbs = 3
    rw [Algebra.norm_natCast, RingOfIntegers.rank, Module.finrank_self, pow_one]
    rfl
  have hcard : Nat.card (IsLocalRing.ResidueField O) = (v₃).asIdeal.absNorm :=
    card_residueField_adicCompletion v₃
  calc
    _ = Nat.card (IsLocalRing.ResidueField O)ˣ :=
      Nat.card_congr (O).unitsModPrincipalUnitsEquivResidueFieldUnits.toEquiv
    _ = 2 := by rw [Nat.card_units, hcard, hnorm]

private theorem mem_integerUnits (u : Kˣ) : u ∈ U ↔ ν₃ (u : K) = 1 :=
  ((O).mem_unitGroup_iff u).trans
    ((ν₃).isEquiv_valuation_valuationSubring.eq_one_iff_eq_one).symm

private theorem neg_mem_integerUnits (u : Kˣ) : -u ∈ U ↔ u ∈ U := by
  rw [mem_integerUnits, Units.val_neg, Valuation.map_neg, ← mem_integerUnits]

private theorem neg_one_notMem_principalUnits : (-1 : Kˣ) ∉ V := by
  intro h
  have hthree : ν₃ (3 : K) < 1 := by rw [three_valuation]; simp
  have hsum := (ν₃).map_add_lt ((mem_principalUnits _).1 h) hthree
  rw [Units.coe_neg_one, show -(1 : K) - 1 + 3 = 1 by ring, map_one] at hsum
  exact (lt_irrefl _ hsum)

/-- Paper: Example 4.3.1.6, p. 175. The cosets represented by 1 and −1
exhaust the integer units. -/
theorem cosets_cover : (U : Set Kˣ) = (V : Set Kˣ) ∪ (Neg.neg '' (V : Set Kˣ)) := by
  let minusOne : U := ⟨-1, (neg_mem_integerUnits 1).2 (U).one_mem⟩
  have hminus : (minusOne : U ⧸ (V).subgroupOf U) ≠ 1 := fun h ↦
    neg_one_notMem_principalUnits ((QuotientGroup.eq_one_iff minusOne).1 h)
  obtain ⟨a, _, ha⟩ := (Nat.card_eq_two_iff' (1 : U ⧸ (V).subgroupOf U)).1 quotient_card
  ext u
  constructor
  · intro hu
    by_cases hv : u ∈ V
    · exact Or.inl hv
    · let b : U := ⟨u, hu⟩
      have hb : (b : U ⧸ (V).subgroupOf U) ≠ 1 := fun h ↦
        hv ((QuotientGroup.eq_one_iff b).1 h)
      have heq := (ha _ hb).trans (ha _ hminus).symm
      have hdiv := QuotientGroup.eq_iff_div_mem.mp heq
      change u / (-1 : Kˣ) ∈ V at hdiv
      have hneg : u / (-1 : Kˣ) = -u := by
        rw [div_neg, div_one]
      rw [hneg] at hdiv
      exact Or.inr ⟨-u, hdiv, neg_neg u⟩
  · rintro (hv | ⟨w, hw, rfl⟩)
    · exact (O).principal_units_le_units hv
    · exact (neg_mem_integerUnits w).2 ((O).principal_units_le_units hw)

/-- Paper: Example 4.3.1.6, p. 175. The cosets represented by the two signs
are disjoint. -/
theorem cosets_disjoint : Disjoint (V : Set Kˣ) (Neg.neg '' (V : Set Kˣ)) := by
  refine Set.disjoint_left.2 ?_
  rintro _ hu ⟨w, hw, rfl⟩
  apply neg_one_notMem_principalUnits
  simpa only [neg_mul, mul_inv_cancel] using (V).mul_mem hu ((V).inv_mem hw)

/-- Paper: Example 4.3.1.6, p. 175. Translating the indicator of 3ℤ₃
additively by one gives the test g on the whole field. -/
def principalUnitTest : SchwartzBruhat (Multiplicative K) :=
  letI : LocallyCompactSpace (Multiplicative K) := locallyCompactSpace_adicCompletion v₃
  schwartzBruhatTranslate (.ofAdd (1 : K)) smallBall

private theorem unitGroup_eq_units : U = (O).units := by
  ext u
  exact (Valuation.mem_unitGroup_iff K (Valued.v : Valuation K (WithZero (Multiplicative ℤ)))
    u).trans HeightOneSpectrum.adicCompletionIntegers.mem_units_iff_valued_eq_one.symm

private theorem uniformizer_val : (π₃ : K) = 3 := by
  change algebraMap ℚ K (3 : ℚ) = 3
  exact map_ofNat (algebraMap ℚ K) 3

private theorem unitMass : μ (U : Set Kˣ) = 1 := by
  have hdiff : differentIdeal ℤ (𝓞 ℚ) = ⊤ := by
    apply Ideal.absNorm_eq_one_iff.mp
    rw [NumberField.absNorm_differentIdeal ℚ (𝓞 ℚ)]
    simp
  have hnot : ¬ (v₃).asIdeal ∣ differentIdeal ℤ (𝓞 ℚ) := by
    rw [hdiff, Ideal.dvd_iff_le, top_le_iff]
    exact (v₃).isPrime.ne_top
  rw [unitGroup_eq_units, finiteLocalMultiplicativeTamagawaMeasure_integerUnits]
  simp [multiplicity_eq_zero_of_not_dvd hnot]

private theorem ball_apply (x : K) :
    ball (.ofAdd x) = (O : Set K).indicator (fun _ ↦ (1 : ℂ)) x := by
  have hm : (μ (O).units).toReal = 1 := by
    rw [← unitGroup_eq_units, unitMass, ENNReal.toReal_one]
  rw [normalizedFiniteGaussian_apply, hm,
    ite_eq_left (show ∀ u ∈ (O).units, (1 : QuasiCharacter Kˣ) u = 1 from fun _ _ ↦ rfl),
    Complex.ofReal_one, inv_one, one_mul]

/-- Paper: Example 4.3.1.6, p. 175. The test is one on V and zero everywhere
else in the field. -/
theorem principalUnitTest_apply (x : K) :
    principalUnitTest (.ofAdd x) = (Units.val '' (V : Set Kˣ)).indicator (fun _ ↦ (1 : ℂ)) x := by
  change smallBall (.ofAdd (-(1 : K) + x)) = _
  rw [add_comm (-(1 : K)), ← sub_eq_add_neg, schwartzBruhatUnitTranslate_apply,
    Units.val_inv_eq_inv_val, uniformizer_val, ← div_eq_inv_mul, ball_apply]
  simp only [indicator_apply, div_three_mem_integers, mem_principalUnits_image]

/-- Paper: Example 4.3.1.6, p. 175. Every term with a nonzero shell index
vanishes at an integer unit. -/
theorem shell_term_zero (u : Kˣ) (hu : u ∈ U) (m : ℤ) (hm : m ≠ 0) :
    principalUnitTest (.ofAdd ((3 : K) ^ m * (u : K))) = 0 := by
  rw [principalUnitTest_apply]
  apply indicator_of_notMem
  rintro ⟨w, hw, heq⟩
  have h := (mem_integerUnits w).1 ((O).principal_units_le_units hw)
  rw [heq, map_mul, map_zpow₀, three_valuation, (mem_integerUnits u).1 hu, mul_one,
    ← WithZero.exp_zsmul, ← WithZero.exp_zero, WithZero.exp_inj] at h
  exact hm (by simpa only [zsmul_eq_mul, Int.cast_id, mul_neg, mul_one, neg_eq_zero] using h)

/-- Paper: Example 4.3.1.6, p. 175. On the principal units the shell series
sums to one. -/
theorem shell_sum_pos (u : Kˣ) (hu : u ∈ V) :
    HasSum (fun m : ℤ ↦ principalUnitTest (.ofAdd ((3 : K) ^ m * (u : K)))) 1 := by
  have hs := hasSum_single
    (f := fun m : ℤ ↦ principalUnitTest (.ofAdd ((3 : K) ^ m * (u : K)))) 0
    (fun m hm ↦ shell_term_zero u ((O).principal_units_le_units hu) m hm)
  simpa only [zpow_zero, one_mul, principalUnitTest_apply,
    indicator_of_mem (mem_image_of_mem Units.val hu)] using hs

/-- Paper: Example 4.3.1.6, p. 175. On the negative coset the shell series
sums to zero. -/
theorem shell_sum_neg (u : Kˣ) (hu : u ∈ Neg.neg '' (V : Set Kˣ)) :
    HasSum (fun m : ℤ ↦ principalUnitTest (.ofAdd ((3 : K) ^ m * (u : K)))) 0 := by
  have huU : u ∈ U := by
    change u ∈ (U : Set Kˣ)
    rw [cosets_cover]
    exact Or.inr hu
  convert (hasSum_zero : HasSum (fun _ : ℤ ↦ (0 : ℂ)) 0) using 1
  funext m
  by_cases hm : m = 0
  · subst m
    rw [zpow_zero, one_mul, principalUnitTest_apply, indicator_of_notMem]
    rintro ⟨w, hw, heq⟩
    exact Set.disjoint_left.mp cosets_disjoint (Units.ext heq ▸ hw) hu
  · exact shell_term_zero u huU m hm

private theorem uniformizer_isUniformizer :
    (Valued.v : Valuation K (WithZero (Multiplicative ℤ))).IsUniformizer (π₃ : K) :=
  uniformizer_val.symm ▸ three_isUniformizer

/-- Paper: Example 4.3.1.6, p. 175. The test has no preimage under the
difference operator for the uniformizer three. -/
theorem notMem_difference_range : principalUnitTest ∉ Set.range (finitePlaceDifference v₃ π₃) := by
  intro h
  obtain ⟨-, c, hc⟩ :=
    (finitePlaceDifference_mem_range_iff v₃ π₃ uniformizer_isUniformizer principalUnitTest).mp h
  have hsum (u : Kˣ) (hu : u ∈ U) :
      HasSum (fun m : ℤ ↦ principalUnitTest (.ofAdd ((3 : K) ^ m * (u : K)))) c := by
    simpa only [Units.val_mul, Units.val_zpow_eq_zpow_val, uniformizer_val] using
      hc u (unitGroup_eq_units ▸ hu)
  have hneg : -(1 : Kˣ) ∈ Neg.neg '' (V : Set Kˣ) := ⟨1, (V).one_mem, rfl⟩
  have hnegU : -(1 : Kˣ) ∈ U := by
    change -(1 : Kˣ) ∈ (U : Set Kˣ)
    rw [cosets_cover]
    exact Or.inr hneg
  have hone : c = 1 := (hsum 1 (U).one_mem).unique (shell_sum_pos 1 (V).one_mem)
  have hzero : c = 0 := (hsum (-1) hnegU).unique (shell_sum_neg (-1) hneg)
  exact one_ne_zero (hone.symm.trans hzero)

private theorem negativeCoset_eq_preimage :
    Neg.neg '' (V : Set Kˣ) = (fun u : Kˣ ↦ (-1) * u) ⁻¹' (V : Set Kˣ) := by
  ext u
  change (∃ w ∈ V, -w = u) ↔ (-1) * u ∈ V
  rw [neg_mul, one_mul]
  constructor
  · rintro ⟨w, hw, rfl⟩
    rwa [neg_neg]
  · intro hu
    exact ⟨-u, hu, neg_neg u⟩

/-- Paper: Example 4.3.1.6, p. 175. The two unit cosets have equal
multiplicative Haar measure. -/
theorem cosets_measure : μ (V : Set Kˣ) = μ (Neg.neg '' (V : Set Kˣ)) := by
  borelize Kˣ
  have : (μ).IsHaarMeasure := finiteLocalMultiplicativeTamagawaMeasure_isHaarMeasure v₃
  rw [negativeCoset_eq_preimage]
  exact (measure_preimage_mul μ (-1) (V : Set Kˣ)).symm

private theorem principalUnits_isOpen : IsOpen (V : Set Kˣ) := by
  let ν : Valuation K (WithZero (Multiplicative ℤ)) := Valued.v
  have hball : IsOpen {x : K | ν x < 1} := by
    simpa only [Valuation.restrict_lt_one_iff] using (Valued.isOpen_ball K (Γ₀ := WithZero
      (Multiplicative ℤ)) 1)
  have hcont : Continuous (fun u : Kˣ ↦ (u : K) - 1) := Units.continuous_val.sub continuous_const
  have heq : (V : Set Kˣ) = (fun u : Kˣ ↦ (u : K) - 1) ⁻¹' {x : K | ν x < 1} := by
    ext u
    exact ((O).mem_principalUnitGroup_iff u).trans
      ((Valuation.isEquiv_valuation_valuationSubring ν).lt_one_iff_lt_one).symm
  rw [heq]
  exact hball.preimage hcont

private theorem unitMass_real : (μ).real (U : Set Kˣ) = 1 := by
  simp [Measure.real, unitMass]

private theorem unitGroup_isOpen : IsOpen (U : Set Kˣ) := by
  rw [unitGroup_eq_units]
  exact Submonoid.isOpen_units (Valued.isOpen_valuationSubring K)

/-- Paper: Example 4.3.1.6, p. 175. Probability Haar averaging of g over U
gives half the unit indicator on the whole field. -/
theorem unit_average (x : K) :
    ((μ).real (U : Set Kˣ) : ℂ)⁻¹ *
        (∫ u in (U : Set Kˣ), principalUnitTest (.ofAdd ((↑u⁻¹ : K) * x)) ∂μ) =
      (1 / 2 : ℂ) * (Units.val '' (U : Set Kˣ)).indicator (fun _ ↦ (1 : ℂ)) x := by
  borelize Kˣ
  have : (μ).IsHaarMeasure := finiteLocalMultiplicativeTamagawaMeasure_isHaarMeasure v₃
  have hV : MeasurableSet (V : Set Kˣ) := principalUnits_isOpen.measurableSet
  have hU : MeasurableSet (U : Set Kˣ) := unitGroup_isOpen.measurableSet
  have hle : V ≤ U := (O).principal_units_le_units
  simp only [unitMass_real, Complex.ofReal_one, inv_one, one_mul]
  by_cases hx : x ∈ Units.val '' (U : Set Kˣ)
  · rw [indicator_of_mem hx]
    obtain ⟨a, ha, rfl⟩ := hx
    let C := (fun u : Kˣ ↦ a⁻¹ * u) ⁻¹' (V : Set Kˣ)
    have hC : MeasurableSet C := hV.preimage (measurable_const_mul a⁻¹)
    have hCU : C ⊆ (U : Set Kˣ) := fun u hu ↦
      (Subgroup.mul_mem_cancel_left U ((U).inv_mem ha)).mp (hle hu)
    calc
      (∫ u in (U : Set Kˣ), principalUnitTest (.ofAdd ((↑u⁻¹ : K) * ↑a)) ∂μ) =
          ∫ u in (U : Set Kˣ), C.indicator (fun _ ↦ (1 : ℂ)) u ∂μ := by
        apply setIntegral_congr_fun hU
        intro u _
        have hmem : (↑u⁻¹ : K) * (a : K) ∈ Units.val '' (V : Set Kˣ) ↔ u ∈ C := by
          change _ ↔ a⁻¹ * u ∈ V
          rw [← Units.val_mul, ← (V).inv_mem_iff (x := a⁻¹ * u), mul_inv_rev, inv_inv]
          refine ⟨?_, Set.mem_image_of_mem _⟩
          rintro ⟨w, hw, heq⟩
          exact (Units.ext heq) ▸ hw
        change principalUnitTest (.ofAdd ((↑u⁻¹ : K) * ↑a)) = C.indicator (fun _ ↦ 1) u
        rw [principalUnitTest_apply]
        by_cases hu : u ∈ C
        · rw [indicator_of_mem hu, indicator_of_mem (hmem.mpr hu)]
        · rw [indicator_of_notMem hu, indicator_of_notMem (fun hm ↦ hu (hmem.mp hm))]
      _ = ((μ).real (V : Set Kˣ) : ℂ) := by
        rw [setIntegral_indicator hC, inter_eq_right.mpr hCU, setIntegral_const,
          Complex.real_smul, mul_one]
        change (↑(μ C).toReal : ℂ) = ↑(μ (V : Set Kˣ)).toReal
        rw [measure_preimage_mul]
      _ = (1 / 2 : ℂ) * 1 := by
        have hN : MeasurableSet (Neg.neg '' (V : Set Kˣ)) := by
          rw [negativeCoset_eq_preimage]
          exact hV.preimage (measurable_const_mul (-1))
        have hfin : μ (V : Set Kˣ) ≠ ⊤ :=
          (measure_lt_top_mono hle (unitMass.trans_lt ENNReal.one_lt_top)).ne
        have hsum := measureReal_union cosets_disjoint hN hfin (cosets_measure ▸ hfin)
        have heq := congrArg ENNReal.toReal cosets_measure
        change (μ).real (V : Set Kˣ) = (μ).real (Neg.neg '' (V : Set Kˣ)) at heq
        rw [← cosets_cover, unitMass_real, ← heq] at hsum
        have hhalf : (μ).real (V : Set Kˣ) = 1 / 2 := by linarith
        simp [hhalf]
  · rw [indicator_of_notMem hx, mul_zero]
    calc
      (∫ u in (U : Set Kˣ), principalUnitTest (.ofAdd ((↑u⁻¹ : K) * x)) ∂μ) =
          ∫ _ in (U : Set Kˣ), (0 : ℂ) ∂μ := by
        apply setIntegral_congr_fun hU
        intro u hu
        change principalUnitTest (.ofAdd ((↑u⁻¹ : K) * x)) = 0
        rw [principalUnitTest_apply, indicator_of_notMem]
        rintro ⟨a, ha, haeq⟩
        apply hx
        refine ⟨u * a, (U).mul_mem hu (hle ha), ?_⟩
        rw [Units.val_mul, haeq, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one,
          one_mul]
      _ = 0 := integral_zero _ _

private theorem shell_apply (x : K) :
    shell (.ofAdd x) = (Units.val '' (U : Set Kˣ)).indicator (fun _ ↦ (1 : ℂ)) x := by
  change finitePlaceDifference v₃ π₃ ball (.ofAdd x) = _
  rw [unitGroup_eq_units]
  exact finitePlaceDifference_integerIndicator v₃ π₃ uniformizer_isUniformizer ball_apply x

private theorem ball_unitInvariant (u : Kˣ) (hu : u ∈ U) (x : K) :
    ball (.ofAdd ((↑u⁻¹ : K) * x)) = ball (.ofAdd x) := by
  let ν : Valuation K (WithZero (Multiplicative ℤ)) := Valued.v
  have huinv : u⁻¹ ∈ (O).units := unitGroup_eq_units ▸ (U).inv_mem hu
  have heq : (↑u⁻¹ : K) * x ∈ O ↔ x ∈ O := by
    change ν ((↑u⁻¹ : K) * x) ≤ 1 ↔ ν x ≤ 1
    have hv : ν (↑u⁻¹ : K) = 1 :=
      HeightOneSpectrum.adicCompletionIntegers.mem_units_iff_valued_eq_one.mp huinv
    rw [map_mul, hv, one_mul]
  rw [ball_apply, ball_apply]
  by_cases hx : x ∈ O
  · rw [indicator_of_mem hx, indicator_of_mem (heq.mpr hx)]
  · rw [indicator_of_notMem hx, indicator_of_notMem (fun h ↦ hx (heq.mp h))]

private theorem unitIntegral_eq_of_invariant (f : K → ℂ) (x : K)
    (hf : ∀ u : Kˣ, u ∈ U → f ((↑u⁻¹ : K) * x) = f x) :
    (∫ u in (U : Set Kˣ), f ((↑u⁻¹ : K) * x) ∂μ) = f x := by
  borelize Kˣ
  calc
    _ = ∫ _ in (U : Set Kˣ), f x ∂μ :=
      setIntegral_congr_fun unitGroup_isOpen.measurableSet hf
    _ = f x := by rw [setIntegral_const, unitMass_real, one_smul]

/-- Paper: Example 4.3.1.6, p. 175. Principal value fixes the difference of
g and half the indicator of the integer units. -/
theorem principalValue_fixed :
    PV (principalUnitTest - (1 / 2 : ℂ) • shell) = principalUnitTest - (1 / 2 : ℂ) • shell := by
  apply SchwartzBruhat.ext
  intro x
  rw [finitePlacePrincipalValue_spec v₃ π₃ uniformizer_isUniformizer]
  let y := (↑π₃⁻¹ : K) * x.toAdd
  have hg := (finitePlacePrincipalValue_integrable v₃ π₃ principalUnitTest x).2
  have hs := (finitePlacePrincipalValue_integrable v₃ π₃ shell x).2
  have htest := unit_average y
  simp only [unitMass_real, Complex.ofReal_one, inv_one, one_mul, ← shell_apply] at htest
  have hshell := unitIntegral_eq_of_invariant (fun z ↦ shell (.ofAdd z)) y (by
    intro u hu
    change ball (.ofAdd ((↑u⁻¹ : K) * y)) - ball (.ofAdd ((↑π₃⁻¹ : K) * ((↑u⁻¹ : K) * y))) =
      ball (.ofAdd y) - ball (.ofAdd ((↑π₃⁻¹ : K) * y))
    rw [ball_unitInvariant u hu, mul_left_comm (↑π₃⁻¹ : K), ball_unitInvariant u hu])
  unfold finitePlacePrincipalValueFun
  rw [← unitGroup_eq_units]
  rw [← unitGroup_eq_units] at hg hs
  change _ - _ * (∫ u in (U : Set Kˣ),
    principalUnitTest (.ofAdd ((↑u⁻¹ : K) * y)) -
      (1 / 2 : ℂ) * shell (.ofAdd ((↑u⁻¹ : K) * y)) ∂μ) = _
  rw [integral_sub hg (hs.const_mul _), integral_const_mul, htest, hshell,
    sub_self, mul_zero, sub_zero]

/-- Paper: Example 4.3.1.6, p. 175. Principal value sends the indicator
of the integer ring to the indicator of its units. -/
theorem principalValue_ball : PV ball = shell := by
  apply SchwartzBruhat.ext
  intro x
  rw [finitePlacePrincipalValue_spec v₃ π₃ uniformizer_isUniformizer]
  unfold finitePlacePrincipalValueFun
  rw [← unitGroup_eq_units, unitMass_real, Complex.ofReal_one, inv_one, one_mul]
  rw [unitIntegral_eq_of_invariant (fun z ↦ ball (.ofAdd z)) ((↑π₃⁻¹ : K) * x.toAdd)
    (fun u hu ↦ ball_unitInvariant u hu _)]
  rfl

/-- Paper: Example 4.3.1.6, p. 175. Adding half the integer-ring indicator
to the fixed difference gives an explicit preimage of g. -/
theorem principalValue_preimage :
    PV (principalUnitTest - (1 / 2 : ℂ) • shell + (1 / 2 : ℂ) • ball) = principalUnitTest := by
  rw [map_add, map_smul, principalValue_fixed, principalValue_ball, sub_add_cancel]

private theorem zero_notMem_units_val_image (S : Set Kˣ) :
    (0 : K) ∉ Units.val '' S := by
  rintro ⟨a, _, ha⟩
  exact a.ne_zero ha

private theorem principalUnitTest_zero : principalUnitTest (.ofAdd (0 : K)) = 0 :=
  (principalUnitTest_apply 0).trans (indicator_of_notMem (zero_notMem_units_val_image _) _)

/-- Paper: Example 4.3.1.6, p. 175. The displayed preimage takes value
one half at the origin. -/
theorem preimage_at_zero :
    (principalUnitTest - (1 / 2 : ℂ) • shell + (1 / 2 : ℂ) • ball) (.ofAdd (0 : K)) = 1 / 2 := by
  change principalUnitTest (.ofAdd (0 : K)) - (1 / 2 : ℂ) * shell (.ofAdd (0 : K)) +
    (1 / 2 : ℂ) * ball (.ofAdd (0 : K)) = 1 / 2
  rw [principalUnitTest_zero, shell_apply, indicator_of_notMem (zero_notMem_units_val_image _),
    ball_apply, indicator_of_mem (O).zero_mem, mul_zero, sub_zero, zero_add, mul_one]

/-- Paper: Example 4.3.1.6, p. 175. The target g vanishes at the origin. -/
theorem principalUnitTest_at_zero : principalUnitTest (.ofAdd (0 : K)) = 0 :=
  principalUnitTest_zero

end ThreeAdicPrincipalValue

namespace ComplexCutoffMonomial

open scoped MvPowerSeries.WithPiTopology

local notation "𝒟ℂ" => 𝓓((⊤ : TopologicalSpace.Opens ℂ), ℂ)
local notation "q" => complexSchwartzFlatAtOrigin.mkQ
local notation "Taylor" => complexSchwartzTaylor_equiv.choose
local notation "T" => complexDiracDerivatives_polynomialEquiv.choose
  ((MvPolynomial.X (0 : Fin 2)) ^ 2 * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ)

/-- Paper: Example 4.3.2.6, p. 185. Multiply a smooth compactly supported
cutoff by z² times the complex conjugate of z. -/
def test (ρ : 𝒟ℂ) : SchwartzMap ℂ ℂ :=
  SchwartzMap.smulLeftCLM ℂ (fun z : ℂ ↦ z ^ 2 * star z)
    (ρ.hasCompactSupport.toSchwartzMap ρ.contDiff)

/-- Paper: Example 4.3.2.6, p. 185. The cutoff test has the specified
pointwise values. -/
theorem test_apply (ρ : 𝒟ℂ) (z : ℂ) : test ρ z = ρ z * z ^ 2 * star z := by
  have hg : (fun w : ℂ ↦ w ^ 2 * star w).HasTemperateGrowth :=
    (Function.HasTemperateGrowth.id'.pow 2).mul Complex.conjCLE.hasTemperateGrowth
  rw [test, SchwartzMap.smulLeftCLM_apply_apply hg]
  change (z ^ 2 * star z) * ρ z = ρ z * z ^ 2 * star z
  rw [mul_comm (z ^ 2 * star z), mul_assoc]

private theorem wirtinger_monomial (c : ℂ) (k l : ℕ) (z : ℂ) :
    wirtingerDeriv (fun w : ℂ ↦ c * (w ^ k * (star w) ^ l)) z =
      (c * k) * (z ^ (k - 1) * (star z) ^ l) ∧
    wirtingerConjDeriv (fun w : ℂ ↦ c * (w ^ k * (star w) ^ l)) z =
      (c * l) * (z ^ k * (star z) ^ (l - 1)) := by
  have hi := (hasFDerivAt_id (𝕜 := ℝ) z).pow k
  have hc := (Complex.conjCLE.hasFDerivAt (x := z)).pow l
  have h := (hi.mul hc).const_mul c
  simp only [Pi.mul_apply, id_eq, Complex.conjCLE_apply, ← Complex.star_def] at h
  unfold wirtingerDeriv wirtingerConjDeriv
  rw [h.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, Complex.conjCLE_apply,
    smul_eq_mul, map_one, Complex.star_def, Complex.conj_I, nsmul_eq_mul,
    ContinuousLinearEquiv.coe_coe]
  constructor
  · linear_combination (c * (l : ℂ) * z ^ k * ((starRingEnd ℂ) z) ^ (l - 1) -
      c * (k : ℂ) * z ^ (k - 1) * ((starRingEnd ℂ) z) ^ l) * Complex.I_sq / 2
  · linear_combination (c * (k : ℂ) * z ^ (k - 1) * ((starRingEnd ℂ) z) ^ l -
      c * (l : ℂ) * z ^ k * ((starRingEnd ℂ) z) ^ (l - 1)) * Complex.I_sq / 2

private theorem wirtinger_monomialGerm (f : SchwartzMap ℂ ℂ) (c : ℂ) (k l : ℕ)
    (hf : (f : ℂ → ℂ) =ᶠ[𝓝 0] fun z ↦ c * (z ^ k * (star z) ^ l)) :
    (schwartzWirtingerZ f : ℂ → ℂ) =ᶠ[𝓝 0]
      (fun z ↦ (c * k) * (z ^ (k - 1) * (star z) ^ l)) ∧
    (schwartzWirtingerZBar f : ℂ → ℂ) =ᶠ[𝓝 0]
      (fun z ↦ (c * l) * (z ^ k * (star z) ^ (l - 1))) := by
  have hd := hf.fderiv (𝕜 := ℝ)
  constructor
  · filter_upwards [hd] with z hz
    rw [(schwartzWirtinger_apply f z).1, wirtingerDeriv, hz]
    exact (wirtinger_monomial c k l z).1
  · filter_upwards [hd] with z hz
    rw [(schwartzWirtinger_apply f z).2, wirtingerConjDeriv, hz]
    exact (wirtinger_monomial c k l z).2

private theorem mixedWirtinger_monomialGerm_at_zero (f : SchwartzMap ℂ ℂ) (k l : ℕ)
    (hf : (f : ℂ → ℂ) =ᶠ[𝓝 0] fun z ↦ z ^ k * (star z) ^ l) (i j : ℕ) :
    (schwartzWirtingerZ ^ i) ((schwartzWirtingerZBar ^ j) f) 0 =
      if i = k ∧ j = l then (k.factorial * l.factorial : ℂ) else 0 := by
  have hb (b : ℕ) : ((schwartzWirtingerZBar ^ b) f : ℂ → ℂ) =ᶠ[𝓝 0]
      fun z ↦ (l.descFactorial b : ℂ) * (z ^ k * (star z) ^ (l - b)) := by
    induction b with
    | zero => simpa using hf
    | succ b ih =>
      have h := (wirtinger_monomialGerm _ _ _ _ ih).2
      rw [pow_succ']
      filter_upwards [h] with z hz
      change schwartzWirtingerZBar ((schwartzWirtingerZBar ^ b) f) z = _
      rw [hz, Nat.descFactorial_succ, Nat.sub_sub]
      push_cast
      ring
  have hz (a : ℕ) :
      ((schwartzWirtingerZ ^ a) ((schwartzWirtingerZBar ^ j) f) : ℂ → ℂ) =ᶠ[𝓝 0]
        fun z ↦ ((l.descFactorial j : ℂ) * (k.descFactorial a : ℂ)) *
          (z ^ (k - a) * (star z) ^ (l - j)) := by
    induction a with
    | zero => simpa using hb j
    | succ a ih =>
      have h := (wirtinger_monomialGerm _ _ _ _ ih).1
      rw [pow_succ']
      filter_upwards [h] with z hz
      change schwartzWirtingerZ ((schwartzWirtingerZ ^ a) ((schwartzWirtingerZBar ^ j) f)) z = _
      rw [hz, Nat.descFactorial_succ, Nat.sub_sub]
      push_cast
      ring
  rw [(hz i).eq_of_nhds]
  rcases lt_trichotomy i k with hi | rfl | hi
  · simp [hi.ne, Nat.sub_ne_zero_of_lt hi]
  · rcases lt_trichotomy j l with hj | rfl | hj
    · simp [hj.ne, Nat.sub_ne_zero_of_lt hj]
    · simp [Nat.descFactorial_self, mul_comm]
    · simp [hj.ne', Nat.descFactorial_eq_zero_iff_lt.mpr hj]
  · simp [hi.ne', Nat.descFactorial_eq_zero_iff_lt.mpr hi]

variable (ρ : 𝒟ℂ) (hρ : ∀ᶠ z in 𝓝 (0 : ℂ), ρ z = 1)
include hρ

private theorem test_mixedWirtinger_at_zero (i j : ℕ) :
    (schwartzWirtingerZ ^ i) ((schwartzWirtingerZBar ^ j) (test ρ)) 0 =
      if i = 2 ∧ j = 1 then (2 : ℕ).factorial * ((1 : ℕ).factorial : ℂ) else 0 := by
  refine mixedWirtinger_monomialGerm_at_zero (test ρ) 2 1 ?_ i j
  filter_upwards [hρ] with z hz
  rw [test_apply, hz, one_mul, pow_one]

/-- Paper: Example 4.3.2.6, p. 185. The Taylor isomorphism sends the class
of the cutoff test in the flat quotient to X²Y. -/
theorem taylor_class : Taylor (q (test ρ)) =
    (MvPowerSeries.X (0 : Fin 2)) ^ 2 * MvPowerSeries.X 1 := by
  ext d
  have hd : d = Finsupp.single (0 : Fin 2) 2 + Finsupp.single 1 1 ↔ d 0 = 2 ∧ d 1 = 1 := by
    constructor
    · rintro rfl
      simp
    · rintro ⟨h0, h1⟩
      apply Finsupp.ext
      intro i
      fin_cases i <;> simp [h0, h1]
  rw [complexSchwartzTaylor_equiv.choose_spec, test_mixedWirtinger_at_zero ρ hρ,
    MvPowerSeries.X_pow_eq, MvPowerSeries.X_def, MvPowerSeries.monomial_mul_monomial,
    mul_one, MvPowerSeries.coeff_monomial]
  by_cases h : d 0 = 2 ∧ d 1 = 1
  · rw [ite_eq_left h, ite_eq_left (hd.mpr h), h.1, h.2]
    norm_num
  · rw [ite_eq_right h, ite_eq_right (fun he ↦ h (hd.mp he)), zero_div]

/-- Paper: Example 4.3.2.6, p. 185. The mixed Wirtinger derivative of
bidegree (2,1) takes value two at zero. -/
theorem derivative_two_one :
    (schwartzWirtingerZ ^ 2) (schwartzWirtingerZBar (test ρ)) 0 = 2 := by
  simpa [Nat.factorial] using test_mixedWirtinger_at_zero ρ hρ 2 1

/-- Paper: Example 4.3.2.6, p. 185. Every other mixed Wirtinger derivative
of the cutoff monomial vanishes at zero. -/
theorem derivative_other (k l : ℕ) (hkl : (k, l) ≠ (2, 1)) :
    (schwartzWirtingerZ ^ k) ((schwartzWirtingerZBar ^ l) (test ρ)) 0 = 0 := by
  rw [test_mixedWirtinger_at_zero ρ hρ, ite_eq_right (fun h ↦ hkl (Prod.ext h.1 h.2))]

/-- Paper: Example 4.3.2.6, p. 185. The polynomial isomorphism sends X²Y
to the normalized Dirac derivative whose pairing is the displayed signed derivative. -/
theorem pairing_derivative :
    T (q (test ρ)) = (-1 : ℂ) ^ 3 / ((2 : ℕ).factorial * (1 : ℕ).factorial : ℂ) *
      (schwartzWirtingerZ ^ 2) (schwartzWirtingerZBar (test ρ)) 0 := by
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X, MvPolynomial.monomial_mul_monomial,
    one_mul, complexDiracDerivatives_polynomialEquiv.choose_spec.1]
  simp only [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne Fin.zero_ne_one,
    Finsupp.single_eq_of_ne (Ne.symm Fin.zero_ne_one), add_zero, zero_add]
  change ((-1 : ℂ) ^ 3 * (schwartzWirtingerZ ^ 2) ((schwartzWirtingerZBar ^ 1) (test ρ)) 0) /
    _ = _
  rw [pow_one, mul_div_right_comm]

/-- Paper: Example 4.3.2.6, p. 185. Pairing the distribution corresponding
to X²Y with the cutoff test gives minus one. -/
theorem pairing_value : T (q (test ρ)) = -1 := by
  rw [pairing_derivative ρ hρ, derivative_two_one ρ hρ]
  norm_num [Nat.factorial]

/-- Paper: Example 4.3.2.6, p. 185. The coefficient of X²Y in the Taylor
series of the quotient class is one. -/
theorem taylor_coefficient :
    MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) 2 + Finsupp.single 1 1)
      (Taylor (q (test ρ))) = 1 := by
  rw [taylor_class ρ hρ, MvPowerSeries.X_pow_eq, MvPowerSeries.X_def,
    MvPowerSeries.monomial_mul_monomial, MvPowerSeries.coeff_monomial_same, mul_one]

end ComplexCutoffMonomial

end RiemannMasullo
