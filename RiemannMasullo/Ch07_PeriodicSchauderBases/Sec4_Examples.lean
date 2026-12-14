module

public import RiemannMasullo.Ch07_PeriodicSchauderBases.Sec4b
import RiemannMasullo.ForMathlib.MeasureTheory.Group.Arithmetic

/-! # The two exponential families for the generator (2,−1) -/

@[expose] public noncomputable section

open Function MeasureTheory Set Topology
open scoped NNReal

set_option quotPrecheck false

namespace RiemannMasullo.SignedDyadicQuotient

local notation "G" => ℝ≥0ˣ × ℤˣ
local notation "p" => ContinuousMonoidHom.fst ℝ≥0ˣ ℤˣ
local notation "K" => (p).toMonoidHom.ker
local notation "τ" => ContinuousMonoidHom.inl ℝ≥0ˣ ℤˣ
local notation "two" => Units.mk0 (2 : ℝ≥0) two_ne_zero
local notation "γ" => ((two, -1) : G)
local notation "Q" => G ⧸ Subgroup.zpowers γ
local notation "L" => Real.log 2
local notation "rad" => (fun t : ℝ≥0ˣ ↦ ((t.val : ℝ) : ℂ))
local notation "point" => (fun (t : ℝ≥0ˣ) (ε : ℤˣ) ↦ (QuotientGroup.mk (t, ε) : Q))

/-- Paper: Example 7.4.2.10, p. 354. Projection onto the positive-real coordinate
is a modulation of the product with the two signs. -/
theorem isModulation_fst : IsModulation p := by
  refine ⟨isProperMap_fst_of_compactSpace, γ, ?_⟩
  intro h
  have hval : (2 : ℝ≥0) = 1 := congrArg Units.val h
  norm_num at hval

/-- Paper: Example 7.4.2.10, p. 354. Extend each norm-one character by
making it independent of the radial coordinate. -/
def representative (ω : PontryaginDual K) : PontryaginDual G :=
  ω.comp ⟨((MonoidHom.inr ℝ≥0ˣ ℤˣ).comp (MonoidHom.snd ℝ≥0ˣ ℤˣ)).codRestrict K (fun _ ↦ rfl),
    (continuous_const.prodMk continuous_snd).subtype_mk _⟩

/-- Paper: Example 7.4.2.10, p. 354. Restricting a representative to the norm-one
subgroup recovers its character. -/
theorem representative_restrict (ω : PontryaginDual K) (k : K) : representative ω k.val = ω k := by
  change ω ⟨(1, k.val.2), rfl⟩ = ω k
  have hk : k.val.1 = 1 := k.property
  exact congrArg (fun u : K ↦ ω u) (Subtype.ext (Prod.ext hk.symm rfl))

/-- Paper: Example 7.4.2.10, p. 354. The sign character on the norm-one subgroup
takes the integer unit as its complex value. -/
theorem exists_sign : ∃ ω : PontryaginDual K, ∀ k : K, (ω k : ℂ) = (k.val.2.val : ℂ) := by
  let value (ε : ℤˣ) : Circle := ⟨(ε.val : ℂ), by
    rcases Int.units_eq_one_or ε with rfl | rfl <;> simp [Submonoid.unitSphere]⟩
  let ω : K →ₜ* Circle :=
    { toFun := fun k ↦ value k.val.2
      map_one' := Circle.ext (by simp [value])
      map_mul' := fun k l ↦ Circle.ext (Int.cast_mul k.val.2.val l.val.2.val)
      continuous_toFun :=
        (continuous_of_discreteTopology : Continuous value).comp
          (continuous_snd.comp continuous_subtype_val) }
  exact ⟨ω, fun _ ↦ rfl⟩

local notation "sign" => exists_sign.choose

/-- Paper: Example 7.4.2.10, p. 354. The two characters are precisely the trivial
character and the sign. -/
theorem norm_one_characters :
    (univ : Set (PontryaginDual K)) = {1, sign} ∧ sign ≠ 1 := by
  let kNeg : K := ⟨(1, -1), rfl⟩
  have hsign : (sign kNeg : ℂ) = -1 := by
    simpa only [kNeg, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
      using exists_sign.choose_spec kNeg
  have hext {ω η : PontryaginDual K} (h : (ω kNeg : ℂ) = η kNeg) : ω = η := by
    apply PontryaginDual.ext
    intro k
    have hfst : k.val.1 = 1 := k.property
    rcases Int.units_eq_one_or k.val.2 with hs | hs
    · rw [show k = 1 from Subtype.ext (Prod.ext hfst hs), map_one, map_one]
    · rw [show k = kNeg from Subtype.ext (Prod.ext hfst hs)]
      exact Circle.ext h
  have hsq : kNeg ^ 2 = 1 := by
    apply Subtype.ext
    change ((1 : ℝ≥0ˣ) ^ 2, (-1 : ℤˣ) ^ 2) = (1, 1)
    simp
  constructor
  · symm
    apply eq_univ_of_forall
    intro ω
    have hωsq : (ω kNeg : ℂ) ^ 2 = 1 := by
      rw [← Circle.coe_pow, ← map_pow, hsq, map_one, Circle.coe_one]
    rw [mem_insert_iff, mem_singleton_iff]
    rcases sq_eq_one_iff.mp hωsq with hω | hω
    · exact Or.inl (hext hω)
    · exact Or.inr (hext (hω.trans hsign.symm))
  · intro h
    rw [h, PontryaginDual.one_apply, Circle.coe_one] at hsign
    norm_num at hsign

/-- Paper: Example 7.4.2.10, p. 354. The representatives on the product are the
constant one and the second coordinate. -/
theorem representative_values (t : ℝ≥0ˣ) (ε : ℤˣ) :
    representative 1 (t, ε) = 1 ∧ (representative sign (t, ε) : ℂ) = (ε.val : ℂ) := by
  exact ⟨rfl, exists_sign.choose_spec ⟨(1, ε), rfl⟩⟩

/-- Paper: Example 7.4.2.10, p. 354. The sign is one on the chosen section and
minus one at the generator. -/
theorem sign_section_generator (t : ℝ≥0ˣ) :
    representative sign (τ t) = 1 ∧ (representative sign γ : ℂ) = -1 := by
  constructor
  · change representative sign (t, (1 : ℤˣ)) = 1
    apply Circle.coe_eq_one.mp
    simpa only [Units.val_one, Int.cast_one] using (representative_values t 1).2
  · simpa only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
      using (representative_values two (-1)).2

/-- Paper: Example 7.4.2.10, p. 354. The unique section frequency of the sign is zero. -/
theorem sign_section_frequency (b : ℝ) :
    (∀ t : ℝ≥0ˣ, representative sign (τ t) = Circle.exp (b * Real.log (t.val : ℝ))) ↔ b = 0 := by
  constructor
  · intro h
    by_contra hb
    let t := positiveRealLogEquiv.symm (Multiplicative.ofAdd (Real.pi / b))
    have ht : Real.log (t.val : ℝ) = Real.pi / b :=
      (positiveRealLogEquiv_apply t).symm.trans
        (congrArg Multiplicative.toAdd (positiveRealLogEquiv.apply_symm_apply _))
    have he := h t
    rw [(sign_section_generator t).1, ht, mul_div_cancel₀ _ hb] at he
    exact Circle.exp_pi_ne_one he.symm
  · rintro rfl t
    rw [zero_mul, Circle.exp_zero]
    exact (sign_section_generator t).1

local notation "hγ" => (show 1 < (p γ).val from (by change (1 : ℝ≥0) < 2; norm_num))
local notation "phaseSpec" => (fun ω ↦ (existsUnique_modulatedCharacterPhase p γ hγ
  (representative ω)).exists)
local notation "phase" => (fun ω ↦ (phaseSpec ω).choose)

private theorem log_two_pos : 0 < L := Real.log_pos one_lt_two

private theorem phase_eq_of_exp (ω : PontryaginDual K) (r : ℝ)
    (hr : r ∈ Ico 0 (2 * Real.pi / L)) (hexp : Circle.exp (r * L) = representative ω γ) :
    phase ω = r :=
  (existsUnique_modulatedCharacterPhase p γ hγ (representative ω)).unique
    ((phaseSpec ω).choose_spec) ⟨hr, hexp⟩

/-- Paper: Example 7.4.2.10, p. 354. In the prescribed half-open range the
generator phase of the sign is pi divided by log two. -/
theorem sign_phase : phase sign = Real.pi / L := by
  apply phase_eq_of_exp
  · exact ⟨(div_pos Real.pi_pos log_two_pos).le,
      div_lt_div_of_pos_right (by linarith [Real.pi_pos]) log_two_pos⟩
  · apply Circle.ext
    rw [div_mul_cancel₀ _ log_two_pos.ne', Circle.coe_exp, Complex.exp_pi_mul_I,
      (sign_section_generator two).2]

local notation "basis" => (fun (ω : PontryaginDual K) (m : ℤ) ↦
  modulatedCyclicExponential p γ isModulation_fst hγ representative phase
    (fun η ↦ (phaseSpec η).choose_spec) (ω, m) (representative_restrict ω))
local notation "a₁" => (fun m : ℤ ↦ -2 * (Real.pi : ℂ) * Complex.I * m / L)
local notation "aχ" => (fun m : ℤ ↦ (1 - 2 * (m : ℂ)) * Real.pi * Complex.I / L)

private theorem rad_cpow_eq_exp (t : ℝ≥0ˣ) (z : ℂ) :
    rad t ^ z = Complex.exp ((Real.log (t.val : ℝ) : ℂ) * z) := by
  have ht : 0 < (t.val : ℝ) := NNReal.coe_pos.mpr (Units.zero_lt t)
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne'), ← Complex.ofReal_log ht.le]

private theorem basis_apply_phase (ω : PontryaginDual K) (m : ℤ) (t : ℝ≥0ˣ) (ε : ℤˣ) :
    basis ω m (point t ε) = (representative ω (t, ε) : ℂ)⁻¹ *
      rad t ^ (((phase ω - 2 * Real.pi * (m : ℝ) / L : ℝ) : ℂ) * Complex.I) := by
  change (modulatedCyclicCharacter p γ hγ representative phase
    (fun η ↦ (phaseSpec η).choose_spec) (ω, m) (representative_restrict ω)
    (point t ε) : ℂ) = _
  rw [modulatedCyclicCharacter_mk, Circle.coe_mul, Circle.coe_inv, Circle.coe_exp, rad_cpow_eq_exp]
  apply congrArg ((representative ω (t, ε) : ℂ)⁻¹ * ·)
  apply congrArg Complex.exp
  change (((phase ω - 2 * Real.pi * (m : ℝ) / L) * Real.log (t.val : ℝ) : ℝ) : ℂ) *
    Complex.I = _
  rw [Complex.ofReal_mul]
  ring

private theorem trivial_phase : phase 1 = 0 := by
  apply phase_eq_of_exp
  · exact ⟨le_rfl, div_pos (mul_pos two_pos Real.pi_pos) log_two_pos⟩
  · rw [zero_mul, Circle.exp_zero, (representative_values two (-1)).1]

/-- Paper: Example 7.4.2.10, p. 354. The trivial family's basis vector is the
radial power with frequency minus two pi m over L. -/
theorem trivial_basis_apply (m : ℤ) (t : ℝ≥0ˣ) (ε : ℤˣ) :
    basis 1 m (point t ε) = rad t ^ a₁ m := by
  rw [basis_apply_phase, trivial_phase, (representative_values t ε).1, Circle.coe_one, inv_one, one_mul]
  congr 1
  push_cast
  ring

/-- Paper: Example 7.4.2.10, p. 354. The sign family's basis vector is the sign
times the radial power with frequency (1 − 2m) pi over L. -/
theorem sign_basis_apply (m : ℤ) (t : ℝ≥0ˣ) (ε : ℤˣ) :
    basis sign m (point t ε) = (ε.val : ℂ) * rad t ^ aχ m := by
  have hε : (ε.val : ℂ)⁻¹ = (ε.val : ℂ) := by
    rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
  have he : (((Real.pi / L - 2 * Real.pi * (m : ℝ) / L : ℝ) : ℂ) * Complex.I) = aχ m := by
    push_cast
    ring
  rw [basis_apply_phase, sign_phase, (representative_values t ε).2, hε, he]

/-- Paper: Example 7.4.2.10, p. 354. Doubling the radial coordinate multiplies its
power by the exponential of (1 − 2m) pi i, which is minus one. -/
theorem radial_sign_change (m : ℤ) (t : ℝ≥0ˣ) :
    let c := Complex.exp ((1 - 2 * (m : ℂ)) * Real.pi * Complex.I)
    rad (two * t) ^ aχ m = c * rad t ^ aχ m ∧ c = -1 := by
  dsimp only
  constructor
  · have hlog : Real.log ((two * t).val : ℝ) = L + Real.log (t.val : ℝ) := by
      rw [Units.val_mul, NNReal.coe_mul]
      change Real.log ((2 : ℝ) * (t.val : ℝ)) = _
      rw [Real.log_mul two_ne_zero (NNReal.coe_ne_zero.mpr t.ne_zero)]
    have hphase : (L : ℂ) * aχ m = (1 - 2 * (m : ℂ)) * Real.pi * Complex.I :=
      mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr log_two_pos.ne')
    rw [rad_cpow_eq_exp, rad_cpow_eq_exp, hlog, Complex.ofReal_add, add_mul,
      Complex.exp_add, hphase]
  · rw [show (1 - 2 * (m : ℂ)) * Real.pi * Complex.I =
        (Real.pi : ℂ) * Complex.I - (m : ℂ) * (2 * Real.pi * Complex.I) by ring,
      Complex.exp_sub, Complex.exp_pi_mul_I, Complex.exp_int_mul_two_pi_mul_I, div_one]

/-- Paper: Example 7.4.2.10, p. 354. The two sign changes give the same function
value on replacing (t,ε) by (2t,−ε). -/
theorem generator_invariance (m : ℤ) (t : ℝ≥0ˣ) (ε : ℤˣ) :
    ((-ε).val : ℂ) * rad (two * t) ^ aχ m = (ε.val : ℂ) * rad t ^ aχ m := by
  obtain ⟨hrad, hc⟩ := radial_sign_change m t
  simp only [hrad, hc, Units.val_neg, Int.cast_neg, neg_one_mul, neg_mul_neg]

/-- Paper: Example 7.4.2.10, p. 354. The test function with radial frequency
pi over L is the sign basis vector at zero. -/
theorem test_eq_basis (t : ℝ≥0ˣ) (ε : ℤˣ) :
    (ε.val : ℂ) * rad t ^ ((Real.pi : ℂ) * Complex.I / L) = basis sign 0 (point t ε) := by
  rw [sign_basis_apply]
  simp only [Int.cast_zero, mul_zero, sub_zero, one_mul]

local notation "φ" => basis sign 0

private theorem trivial_integrand_neg (m : ℤ) (t : ℝ≥0ˣ) (ε : ℤˣ) :
    φ (point t (-ε)) * star (basis 1 m (point t (-ε))) =
      -(φ (point t ε) * star (basis 1 m (point t ε))) := by
  rw [sign_basis_apply 0 t (-ε), sign_basis_apply 0 t ε,
    trivial_basis_apply m t (-ε), trivial_basis_apply m t ε,
    Units.val_neg, Int.cast_neg, neg_mul, neg_mul]

/-- Paper: Example 7.4.2.10, p. 354. Averaging the trivial-family coefficient
integrand over the two signs gives zero at every radius. -/
theorem trivial_sign_average (m : ℤ) (t : ℝ≥0ˣ) :
    let F := fun ε ↦ φ (point t ε) * star (basis 1 m (point t ε))
    (F 1 + F (-1)) / 2 = 0 := by
  dsimp only
  rw [trivial_integrand_neg m t 1, add_neg_cancel, zero_div]

/-- Paper: Example 7.4.2.10, p. 354. In the sign-family coefficient the signs
cancel and the remaining integrand is an exponential in log t. -/
theorem sign_integrand (m : ℤ) (t : ℝ≥0ˣ) (ε : ℤˣ) :
    φ (point t ε) * star (basis sign m (point t ε)) =
      Complex.exp (2 * Real.pi * Complex.I * m * Real.log (t.val : ℝ) / L) := by
  have hε : (ε.val : ℂ) * (ε.val : ℂ) = 1 := by
    rcases Int.units_eq_one_or ε with rfl | rfl <;> norm_num
  rw [sign_basis_apply, sign_basis_apply, rad_cpow_eq_exp, rad_cpow_eq_exp, Complex.star_def,
    map_mul, map_intCast, ← Complex.exp_conj, mul_mul_mul_comm, hε, one_mul, ← Complex.exp_add]
  congr 1
  simp only [Int.cast_zero, mul_zero, sub_zero, one_mul, map_mul, map_sub, map_ofNat,
    map_intCast, map_one, map_div₀, Complex.conj_ofReal, Complex.conj_I]
  ring

local instance instBorelSpaceProductSec4Examples : BorelSpace G := by
  have : BorelSpace ℝ≥0ˣ := borelSpace_units_of_continuousInv₀ ℝ≥0
  have : MeasurableSingletonClass ℤˣ :=
    ⟨fun ε ↦ ⟨{ε.val}, measurableSet_singleton _, Set.ext fun _ ↦ Units.val_injective.eq_iff⟩⟩
  have : SecondCountableTopology ℝ≥0ˣ := Units.isEmbedding_val₀.secondCountableTopology
  infer_instance
local instance instMeasurableSpaceQuotientSec4Examples : MeasurableSpace Q := borel _

variable (μ₁ : Measure K) [μ₁.IsHaarMeasure] (ν : Measure Q) [ν.IsHaarMeasure]
  (hν : ν univ = ENNReal.ofReal L * μ₁ univ)

local notation "coeff" => (fun (ω : PontryaginDual K) (m : ℤ) ↦
  modulatedCyclicFourierCoeff p γ isModulation_fst hγ representative phase
    (fun η ↦ (phaseSpec η).choose_spec) μ₁ ν hν (ω, m) (representative_restrict ω))
local notation "freq" => (fun m : ℤ ↦ 2 * (Real.pi : ℂ) * Complex.I * m / L)
local notation "integralAt" => (fun m : ℤ ↦ ∫ y : ℝ in 0..L, Complex.exp (freq m * y))

/-- Paper: Example 7.4.2.10, p. 354. Every coefficient of the test function in
the trivial family vanishes. -/
theorem trivial_coefficient (m : ℤ) : coeff 1 m φ = 0 := by
  have : BorelSpace Q := ⟨rfl⟩
  let f (q : Q) : ℂ := φ q * star (basis 1 m q)
  rw [(modulatedCyclicFourierCoeff_apply p γ isModulation_fst hγ representative phase
    (fun η ↦ (phaseSpec η).choose_spec) μ₁ ν hν (1, m) (representative_restrict 1) φ).2]
  change _ * (∫ q, f q ∂ν) = 0
  suffices h : (∫ q, f q ∂ν) = 0 by rw [h, mul_zero]
  apply integral_eq_zero_of_mul_left_eq_neg (g := point 1 (-1))
  intro q
  induction q using QuotientGroup.induction_on with
  | _ x =>
    obtain ⟨t, ε⟩ := x
    change f (point 1 (-1) * point t ε) = -f (point t ε)
    rw [← QuotientGroup.mk_mul]
    change f (point (1 * t) ((-1) * ε)) = -f (point t ε)
    rw [one_mul, neg_one_mul]
    exact trivial_integrand_neg m t ε

/-- The radial logarithm modulo the period forgets the sign and descends to the quotient. -/
private theorem log_circle_coordinate :
    ∃ c : Q →ₜ* Multiplicative (AddCircle L), Surjective c ∧
      ∀ t ε, (c (point t ε)).toAdd = (Real.log (t.val : ℝ) : AddCircle L) := by
  let e : G →* Multiplicative (AddCircle L) :=
    (QuotientAddGroup.mk' (AddSubgroup.zmultiples L)).toMultiplicative.comp
      (positiveRealLogEquiv.toMulEquiv.toMonoidHom.comp (p).toMonoidHom)
  have hker : Subgroup.zpowers γ ≤ e.ker := by
    apply Subgroup.zpowers_le.mpr
    change ((positiveRealLogEquiv two).toAdd : AddCircle L) = 0
    rw [positiveRealLogEquiv_apply]
    exact AddCircle.coe_period L
  let c := QuotientGroup.lift (Subgroup.zpowers γ) e hker
  have hcont : Continuous c := (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr
    ((AddCircle.continuous_mk' L).comp (positiveRealLogEquiv.continuous.comp continuous_fst))
  refine ⟨⟨c, hcont⟩, ?_, fun t ε ↦ ?_⟩
  · intro z
    obtain ⟨y, hy⟩ := QuotientAddGroup.mk_surjective z.toAdd
    refine ⟨point (positiveRealLogEquiv.symm (Multiplicative.ofAdd y)) 1, ?_⟩
    change ((positiveRealLogEquiv (positiveRealLogEquiv.symm (Multiplicative.ofAdd y))).toAdd :
      AddCircle L) = z.toAdd
    rw [ContinuousMulEquiv.apply_symm_apply]
    exact hy
  · exact congrArg (fun y : ℝ ↦ (y : AddCircle L)) (positiveRealLogEquiv_apply t)

/-- Paper: Example 7.4.2.10, p. 354. With y = log t the sign coefficient is the
integral on [0,L] divided by L. -/
theorem sign_coefficient_integral (m : ℤ) : coeff sign m φ = integralAt m / L := by
  have hB : BorelSpace (Additive Q) := ⟨rfl⟩
  have : CompactSpace K :=
    isCompact_iff_compactSpace.mp (isModulation_fst.1.isCompact_preimage (isCompact_singleton (x := 1)))
  have : Fact (0 < L) := ⟨Real.log_pos one_lt_two⟩
  obtain ⟨q, hsurj, hq⟩ := log_circle_coordinate
  let c := q.toMonoidHom.toAdditiveLeft
  have hνadd : @Measure.IsAddHaarMeasure (Additive Q) _ _ _ ν :=
    { toIsFiniteMeasureOnCompacts := inferInstanceAs (IsFiniteMeasureOnCompacts ν)
      toIsOpenPosMeasure := inferInstanceAs (Measure.IsOpenPosMeasure ν)
      map_add_left_eq_self := fun x ↦ map_mul_left_eq_self ν x.toMul }
  let ρ : Measure (AddCircle L) := μ₁ univ • volume
  have : ρ.IsAddHaarMeasure :=
    Measure.IsAddHaarMeasure.smul _ (NeZero.ne (μ₁ univ)) (measure_ne_top _ _)
  have hmass : ν univ = ρ univ := by
    rw [hν, show ρ univ = μ₁ univ * volume (univ : Set (AddCircle L)) from rfl,
      AddCircle.measure_univ, mul_comm]
  have hmp : MeasurePreserving c ν ρ :=
    @AddMonoidHom.measurePreserving (Additive Q) _ _ _ _ hB (AddCircle L) _ _ _ _ _ _
      ν hνadd ρ inferInstance c q.continuous hsurj hmass
  have hi : (∫ z : Q, φ z * star (basis sign m z) ∂ν) = (μ₁.real univ : ℂ) * integralAt m := by
    calc
      _ = ∫ z : Q, fourier m (c (Additive.ofMul z)) ∂ν := by
        apply integral_congr_ae
        apply ae_of_all
        intro z
        induction z using QuotientGroup.induction_on with
        | _ x =>
          obtain ⟨t, ε⟩ := x
          change φ (point t ε) * star (basis sign m (point t ε)) =
            fourier m (q (point t ε)).toAdd
          rw [sign_integrand, hq, fourier_coe_apply]
      _ = ∫ z, fourier m z ∂ρ := by
        rw [← hmp.map_eq]
        exact (integral_map hmp.measurable.aemeasurable
          (fourier m).continuous.aestronglyMeasurable).symm
      _ = _ := by
        have hperiod : (∫ z : AddCircle L, fourier m z) = integralAt m := by
          rw [← AddCircle.intervalIntegral_preimage L 0 (fourier m), zero_add]
          simp_rw [fourier_coe_apply, div_mul_eq_mul_div₀]
        rw [show ρ = μ₁ univ • volume from rfl, integral_smul_measure, hperiod, Complex.real_smul]
        rfl
  rw [(modulatedCyclicFourierCoeff_apply p γ isModulation_fst hγ representative phase
    (fun η ↦ (phaseSpec η).choose_spec) μ₁ ν hν (sign, m) (representative_restrict sign) φ).2, hi]
  have hμ : (μ₁.real univ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (measureReal_univ_pos (μ := μ₁)).ne'
  change (((L * μ₁.real univ)⁻¹ : ℝ) : ℂ) * ((μ₁.real univ : ℂ) * integralAt m) = _
  rw [Complex.ofReal_inv, Complex.ofReal_mul, mul_inv, mul_assoc,
    inv_mul_cancel_left₀ hμ, div_eq_inv_mul]

/-- Paper: Example 7.4.2.10, p. 354. The integral at zero frequency is L. -/
theorem integral_zero_frequency : integralAt 0 = (L : ℂ) := by
  simp only [Int.cast_zero, mul_zero, zero_div, zero_mul, Complex.exp_zero,
    intervalIntegral.integral_const, sub_zero, Complex.real_smul, mul_one]

/-- Paper: Example 7.4.2.10, p. 354. For each nonzero frequency the integrand has
a primitive with equal endpoint values. -/
theorem primitive_endpoints (m : ℤ) (hm : m ≠ 0) :
    let F := fun y : ℝ ↦ Complex.exp (freq m * y) / freq m
    (∀ y : ℝ, HasDerivAt F (Complex.exp (freq m * y)) y) ∧ F 0 = F L := by
  dsimp only
  have hL : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.log_pos one_lt_two).ne'
  have hm' : freq m ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero) (Int.cast_ne_zero.mpr hm)) hL
  constructor
  · intro y
    have hd : HasDerivAt (fun x : ℝ ↦ freq m * (x : ℂ)) (freq m) y := by
      simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one] using
        (Complex.ofRealCLM.hasDerivAt (x := y)).const_mul (freq m)
    simpa only [mul_div_cancel_right₀ _ hm'] using hd.cexp.div_const (freq m)
  · have hperiod : freq m * (L : ℂ) = (m : ℂ) * (2 * Real.pi * Complex.I) := by
      rw [div_mul_cancel₀ _ hL, mul_comm]
    rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero, hperiod, Complex.exp_int_mul_two_pi_mul_I]

/-- Paper: Example 7.4.2.10, p. 354. The sign coefficient is one at zero and
zero at every other frequency. -/
theorem sign_coefficient (m : ℤ) : coeff sign m φ = if m = 0 then 1 else 0 := by
  rw [sign_coefficient_integral]
  by_cases hm : m = 0
  · rw [ite_eq_left hm, hm, integral_zero_frequency,
      div_self (Complex.ofReal_ne_zero.mpr (Real.log_pos one_lt_two).ne')]
  · rw [ite_eq_right hm]
    obtain ⟨hd, hF⟩ := primitive_endpoints m hm
    have hc : Continuous (fun y : ℝ ↦ Complex.exp (freq m * y)) := by fun_prop
    have hi : integralAt m = 0 :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hd y)
        (hc.intervalIntegrable 0 L)).trans (sub_eq_zero.mpr hF.symm)
    rw [hi, zero_div]

end RiemannMasullo.SignedDyadicQuotient
