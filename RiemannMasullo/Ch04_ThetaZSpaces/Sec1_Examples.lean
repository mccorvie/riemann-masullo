module

public import RiemannMasullo.Ch04_ThetaZSpaces.Sec1
import RiemannMasullo.ForMathlib.Analysis.MellinTransform.Gaussian
import RiemannMasullo.ForMathlib.MeasureTheory.Group.Arithmetic
import Mathlib.Topology.Algebra.IsOpenUnits

/-! # The real-place theta sum and its Gaussian Mellin transform over the rationals -/

@[expose] public noncomputable section

namespace RiemannMasullo

open IsDedekindDomain MeasureTheory NumberField Set Topology
open scoped NNReal

namespace RatRealTheta
set_option quotPrecheck false

local notation "A" => SAdeleRing ℚ ∅
local notation "E" => SchwartzBruhat (Multiplicative A)
local notation "Φ" => sLocalAdelicTheta ℚ ∅
local notation "ΦJ" => sLocalAdelicThetaOnClasses ℚ ∅
local notation "m" => sIdeleQuotientNorm ℚ ∅
local notation "xpos(" r ")" => adeleProjection ℚ ∅ (ratIdeleNormSection r).val
local notation "normChar" => quasiCharacterNormTwist (G := SIdeleQuotient ℚ ∅)
  m (isProperMap_sIdeleQuotientNorm ℚ ∅).continuous 1
local notation "G" => exists_ratGaussian_sLocalAdelicTheta_ne_adelicTheta.choose

private def integerUnitsEquiv :
    ℤˣ ≃* ((↑(∅ : Finset (HeightOneSpectrum (𝓞 ℚ))) :
      Set (HeightOneSpectrum (𝓞 ℚ))).integer ℚ)ˣ :=
  let R := (↑(∅ : Finset (HeightOneSpectrum (𝓞 ℚ))) :
    Set (HeightOneSpectrum (𝓞 ℚ))).integer ℚ
  have hR : R = ⊥ := by simp only [R, Finset.coe_empty, integer_empty]
  let e : ℤ ≃+* R := (((Subalgebra.equivOfEq _ _ hR).trans
    (Algebra.botEquivOfInjective (IsFractionRing.injective (𝓞 ℚ) ℚ))).toRingEquiv.trans
    Rat.ringOfIntegersEquiv).symm
  Units.mapEquiv e.toMulEquiv

private theorem unitEmbedding_one : sUnitEmbedding ℚ ∅ (integerUnitsEquiv 1) = 1 := by
  rw [map_one, map_one]

private theorem unitEmbedding_neg_one : sUnitEmbedding ℚ ∅ (integerUnitsEquiv (-1)) = -1 := by
  apply Units.ext
  change (adeleProjection ℚ ∅)
    ((integralAdeleDiagonal ℚ ∅ (integerUnitsEquiv (-1)).val).val) = _
  change _ = (-1 : A)
  change (adeleProjection ℚ ∅)
    ((integralAdeleDiagonal ℚ ∅ ((_ : ℤ ≃+* _) (-1))).val) = _
  simp only [map_neg, map_one, NegMemClass.coe_neg, OneMemClass.coe_one]

/-- Paper: Example 4.1.3.2, p. 152. The rational units at the stage with only
the real place are precisely the two signs. -/
theorem sUnits :
    Set.range (sUnitEmbedding ℚ ∅) = ({1, -1} : Set Aˣ) := by
  classical
  ext x
  constructor
  · rintro ⟨u, rfl⟩
    obtain ⟨v, rfl⟩ := integerUnitsEquiv.surjective u
    have hv : v ∈ (Finset.univ : Finset ℤˣ) := Finset.mem_univ v
    rw [UnitsInt.univ, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · rw [unitEmbedding_one]
      exact Or.inl rfl
    · rw [unitEmbedding_neg_one]
      exact Or.inr rfl
  · rintro (rfl | hx)
    · exact ⟨integerUnitsEquiv 1, unitEmbedding_one⟩
    · have hx' : x = -1 := hx
      exact ⟨integerUnitsEquiv (-1), unitEmbedding_neg_one.trans hx'.symm⟩

private def realCoordinate : A →+* ℝ :=
  (InfinitePlace.Completion.ringEquivRealOfIsReal Rat.isReal_infinitePlace).toRingHom.comp
    ((Pi.evalRingHom _ Rat.infinitePlace).comp (RingHom.fst _ _))

private theorem norm_eq_abs_realCoordinate (x : A) :
    ‖x.1 Rat.infinitePlace‖ = |realCoordinate x| := by
  rw [← Real.norm_eq_abs]
  exact ((InfinitePlace.Completion.isometryEquivRealOfIsReal
    Rat.isReal_infinitePlace).isometry.norm_map_of_map_zero
      (map_zero (InfinitePlace.Completion.ringEquivRealOfIsReal Rat.isReal_infinitePlace)) _).symm

/-- Paper: Example 4.1.3.2, p. 152. The norm of an idele class is the absolute
value of its representative's real coordinate. -/
theorem norm_mk (x : Aˣ) :
    ((m (QuotientGroup.mk x)).val : ℝ) =
      |InfinitePlace.Completion.ringEquivRealOfIsReal Rat.isReal_infinitePlace
        (x.val.1 Rat.infinitePlace)| := by
  rw [sIdeleQuotientNorm_mk, sIdeleNorm, Fintype.prod_subsingleton _ Rat.infinitePlace,
    Finset.univ_eq_empty, Finset.prod_empty, mul_one, Rat.isReal_infinitePlace.mult_eq_one,
    pow_one]
  exact norm_eq_abs_realCoordinate x.val

private theorem realCoordinate_injective : Function.Injective realCoordinate := by
  intro x y h
  refine Prod.ext (funext fun w ↦ ?_) (Subsingleton.elim _ _)
  obtain rfl := Subsingleton.elim w Rat.infinitePlace
  exact (InfinitePlace.Completion.ringEquivRealOfIsReal Rat.isReal_infinitePlace).injective h

/-- Paper: Example 4.1.3.2, p. 152. Absolute value identifies the quotient
of the real units by the signs with the multiplicative group of positive reals. -/
theorem norm_isHomeomorph : IsHomeomorph m := by
  have hp := isProperMap_sIdeleQuotientNorm ℚ ∅
  refine isHomeomorph_iff_continuous_isClosedMap_bijective.mpr
    ⟨hp.continuous, hp.isClosedMap, ?_, (sIdeleQuotientNormSection_rightInverse ℚ ∅).surjective⟩
  apply (injective_iff_map_eq_one m).mpr
  intro q
  refine QuotientGroup.induction_on q fun x hx ↦ ?_
  have habs : |realCoordinate x.val| = 1 := (norm_mk x).symm.trans
    (congrArg (fun r : ℝ≥0ˣ ↦ (r.val : ℝ)) hx)
  apply (sIdeleQuotient_mk_eq_one ℚ ∅ x).mpr
  have hmem : x ∈ ({1, -1} : Set Aˣ) := by
    rcases abs_choice (realCoordinate x.val) with h | h
    · left
      apply Units.ext
      apply realCoordinate_injective
      rw [Units.val_one, map_one, ← habs, h]
    · right
      apply Units.ext
      apply realCoordinate_injective
      rw [Units.val_neg, Units.val_one, map_neg, map_one]
      linarith only [h, habs]
  rw [← sUnits] at hmem
  obtain ⟨u, hu⟩ := hmem
  exact ⟨u, hu.symm⟩

private theorem theta_sum_at_unit (f : E) (x : Aˣ) :
    Φ f x = f (.ofAdd x.val) + f (.ofAdd (-x.val)) := by
  classical
  rw [sLocalAdelicTheta_apply]
  change (∑' u, f (.ofAdd ((sUnitEmbedding ℚ ∅ u * x).val))) = _
  rw [← integerUnitsEquiv.toEquiv.tsum_eq, tsum_fintype, UnitsInt.univ,
    Finset.sum_pair (by decide : (1 : ℤˣ) ≠ -1)]
  change f (.ofAdd ((sUnitEmbedding ℚ ∅ (integerUnitsEquiv 1) * x).val)) +
    f (.ofAdd ((sUnitEmbedding ℚ ∅ (integerUnitsEquiv (-1)) * x).val)) = _
  simp only [unitEmbedding_one, unitEmbedding_neg_one, one_mul, Units.val_neg, neg_one_mul]

private theorem realCoordinate_normSection (r : ℝ≥0ˣ) :
    realCoordinate (xpos(r)) = (r.val : ℝ) := by
  let e := InfinitePlace.Completion.ringEquivRealOfIsReal Rat.isReal_infinitePlace
  let := Classical.decEq (InfinitePlace ℚ)
  change e (Pi.mulSingle Rat.infinitePlace (e.symm (r.val : ℝ)) Rat.infinitePlace) = _
  rw [Pi.mulSingle_eq_same, e.apply_symm_apply]

private theorem projected_canonicalNormSection_val (r : ℝ≥0ˣ) :
    (Units.map (adeleProjection ℚ ∅).toMonoidHom (canonicalIdeleNormSection ℚ r)).val =
      xpos(r) := by
  apply realCoordinate_injective
  rw [realCoordinate_normSection]
  apply Complex.ofReal_injective
  change ((InfinitePlace.Completion.ringEquivRealOfIsReal Rat.isReal_infinitePlace
    ((canonicalIdeleNormSection ℚ r).val.1 Rat.infinitePlace) : ℝ) : ℂ) = _
  rw [InfinitePlace.Completion.ringEquivRealOfIsReal_apply,
    InfinitePlace.Completion.extensionEmbeddingOfIsReal_apply, canonicalIdeleNormSection_infinite]
  simp

/-- Paper: Example 4.1.3.2, p. 152. At a positive radius the theta sum is
the sum of the test function's values at that radius and its negative. -/
theorem theta_apply (f : E) (r : ℝ≥0ˣ) :
    ΦJ f (sIdeleQuotientNormSection ℚ ∅ r) =
      f (.ofAdd (xpos(r))) + f (.ofAdd (-(xpos(r)))) := by
  rw [sIdeleQuotientNormSection_apply, sLocalAdelicThetaOnClasses_mk, theta_sum_at_unit,
    projected_canonicalNormSection_val]

private def realPoint (t : ℝ) : A :=
  (Pi.mulSingle Rat.infinitePlace
    ((InfinitePlace.Completion.ringEquivRealOfIsReal Rat.isReal_infinitePlace).symm t), 1)

private theorem realCoordinate_realPoint (t : ℝ) : realCoordinate (realPoint t) = t := by
  let e := InfinitePlace.Completion.ringEquivRealOfIsReal Rat.isReal_infinitePlace
  change e (Pi.mulSingle Rat.infinitePlace (e.symm t) Rat.infinitePlace) = _
  rw [Pi.mulSingle_eq_same, e.apply_symm_apply]

/-- Paper: Example 4.1.3.2, p. 152. If the two values cancel at every
positive radius, twice the value at zero vanishes. -/
theorem two_mul_at_zero (f : E)
    (hf : ∀ r : ℝ≥0ˣ, f (.ofAdd (xpos(r))) + f (.ofAdd (-(xpos(r)))) = 0) :
    2 * f (.ofAdd (0 : A)) = 0 := by
  have hi : Continuous (fun x : Rat.infinitePlace.Completion ↦
      (Pi.mulSingle Rat.infinitePlace x : InfiniteAdeleRing ℚ)) := continuous_mulSingle _
  have hp : Continuous realPoint :=
    (hi.comp
      (InfinitePlace.Completion.isometryEquivRealOfIsReal
        Rat.isReal_infinitePlace).symm.continuous).prodMk continuous_const
  let g (t : ℝ) := f (.ofAdd (realPoint t)) + f (.ofAdd (-(realPoint t)))
  have hfc := (schwartzBruhat_continuous f).comp continuous_ofAdd
  have hg : Continuous g := (hfc.comp hp).add (hfc.comp hp.neg)
  have hpos : Ioi (0 : ℝ) ⊆ {t | g t = 0} := by
    intro t ht
    change 0 < t at ht
    let r : ℝ≥0ˣ := Units.mk0 t.toNNReal (Real.toNNReal_eq_zero.not.mpr (not_le_of_gt ht))
    have he : realPoint t = xpos(r) := realCoordinate_injective (by
      rw [realCoordinate_realPoint, realCoordinate_normSection]
      exact (Real.coe_toNNReal _ ht.le).symm)
    change g t = 0
    dsimp only [g]
    rw [he]
    exact hf r
  have hzero : g 0 = 0 := closure_minimal hpos (isClosed_eq hg continuous_const)
    (by rw [closure_Ioi]; exact le_rfl)
  have hp0 : realPoint 0 = 0 := realCoordinate_injective (by rw [realCoordinate_realPoint, map_zero])
  simpa only [g, hp0, neg_zero, two_mul] using hzero

/-- Paper: Example 4.1.3.2, p. 152. The kernel consists of the odd tests. -/
theorem mem_ker_iff_odd (f : E) :
    f ∈ (Φ).ker ↔ ∀ x : A, f (.ofAdd (-x)) = -f (.ofAdd x) := by
  rw [LinearMap.mem_ker]
  constructor
  · intro hf
    have h (u : Aˣ) : f (.ofAdd u.val) + f (.ofAdd (-u.val)) = 0 := by
      rw [← theta_sum_at_unit, hf, ContinuousMap.zero_apply]
    have hzero := two_mul_at_zero f fun r ↦ h
      (Units.map (adeleProjection ℚ ∅).toMonoidHom (ratIdeleNormSection r))
    intro x
    apply eq_neg_of_add_eq_zero_right
    by_cases hx : x = 0
    · simpa only [hx, neg_zero, two_mul] using hzero
    have hr : realCoordinate x ≠ 0 := fun hz ↦
      hx (realCoordinate_injective (hz.trans (map_zero realCoordinate).symm))
    have h_inv : x * realPoint (realCoordinate x)⁻¹ = 1 := realCoordinate_injective (by
      rw [map_mul, realCoordinate_realPoint, mul_inv_cancel₀ hr, map_one])
    exact h (Units.mkOfMulEqOne _ _ h_inv)
  · intro hf
    ext u
    rw [theta_sum_at_unit, hf, add_neg_cancel, ContinuousMap.zero_apply]

/-- Paper: Example 4.1.3.2, p. 152. Every odd test is the difference of its
half and the translate of that half by the negative unit. -/
theorem odd_eq_half_sub_translate (f : E) (hf : ∀ x : A, f (.ofAdd (-x)) = -f (.ofAdd x)) :
    let h := (2 : ℂ)⁻¹ • f
    f = h - schwartzBruhatUnitTranslate (-1 : Aˣ) h := by
  dsimp only
  apply SchwartzBruhat.ext
  intro y
  change f (.ofAdd y.toAdd) =
    ((2 : ℂ)⁻¹ • f - schwartzBruhatUnitTranslate (-1 : Aˣ) ((2 : ℂ)⁻¹ • f)) (.ofAdd y.toAdd)
  have hinv : (-1 : Aˣ)⁻¹ = -1 := rfl
  rw [SchwartzBruhat.coe_sub, Pi.sub_apply, schwartzBruhatUnitTranslate_apply, hinv]
  simp only [Units.val_neg, Units.val_one, neg_one_mul, SchwartzBruhat.coe_smul,
    Pi.smul_apply, smul_eq_mul, hf]
  ring

/-- Paper: Example 4.1.3.2, p. 152. The Gaussian on the real stage has
value exp(−πx²) in its real coordinate. -/
theorem gaussian_apply (x : A) :
    G (.ofAdd x) = (Real.exp (-Real.pi * ‖x.1 Rat.infinitePlace‖ ^ 2) : ℂ) :=
  exists_ratGaussian_sLocalAdelicTheta_ne_adelicTheta.choose_spec.1 x

/-- Paper: Example 4.1.3.2, p. 152. The Gaussian is even. -/
theorem gaussian_even (x : A) : G (.ofAdd (-x)) = G (.ofAdd x) := by
  rw [gaussian_apply, gaussian_apply]
  change (Real.exp (-Real.pi * ‖-(x.1 Rat.infinitePlace)‖ ^ 2) : ℂ) = _
  rw [norm_neg]

/-- Paper: Example 4.1.3.2, p. 152. The Gaussian theta sum at a positive
radius is twice the Gaussian value. -/
theorem gaussian_theta (r : ℝ≥0ˣ) :
    ΦJ G (sIdeleQuotientNormSection ℚ ∅ r) =
      (2 * Real.exp (-Real.pi * (r.val : ℝ) ^ 2) : ℝ) := by
  have hcoord : (xpos(r)).1 Rat.infinitePlace =
      (InfinitePlace.Completion.ringEquivRealOfIsReal Rat.isReal_infinitePlace).symm
        (r.val : ℝ) := by
    change InfiniteAdeleRing.ofCompletion Rat.infinitePlace
      ((InfinitePlace.Completion.ringEquivRealOfIsReal Rat.isReal_infinitePlace).symm
        (r.val : ℝ)) Rat.infinitePlace = _
    rw [InfiniteAdeleRing.ofCompletion_apply]
    exact @Pi.mulSingle_eq_same _ InfinitePlace.Completion _ (Classical.decEq _) _ _
  have hnorm : ‖(xpos(r)).1 Rat.infinitePlace‖ = (r.val : ℝ) := by
    rw [hcoord]
    have hiso := (InfinitePlace.Completion.isometryEquivRealOfIsReal Rat.isReal_infinitePlace).symm.isometry
    exact (hiso.norm_map_of_map_zero
        (map_zero (InfinitePlace.Completion.ringEquivRealOfIsReal
          Rat.isReal_infinitePlace).symm) (r.val : ℝ)).trans
      (Real.norm_of_nonneg r.val.coe_nonneg)
  rw [theta_apply, gaussian_even, gaussian_apply, hnorm, Complex.ofReal_mul,
    Complex.ofReal_ofNat, two_mul]

section

attribute [local instance] instMeasurableSpaceCompletion_riemannMasullo
  instMeasurableSpaceAdicCompletionRingOfIntegers_riemannMasullo instMeasurableSpaceSAdeleRing
  instMeasurableSpaceUnitsAdicCompletionRingOfIntegers_riemannMasullo

/-- At the rational stage with no finite places, the idelic product measure
reduces to the measure on the units of the unique real completion. -/
private theorem integral_ratSIdele (H : Rat.infinitePlace.Completion → ℂ) :
    (∫ g : Aˣ, H (g.val.1 Rat.infinitePlace) ∂sMultiplicativeTamagawaMeasure ℚ ∅) =
      ∫ u : Rat.infinitePlace.Completionˣ, H u.val
        ∂infiniteLocalMultiplicativeTamagawaMeasure ℚ Rat.infinitePlace := by
  let : BorelSpace Aˣ := sIdeleGroup_borelSpace
  let (w : InfinitePlace ℚ) : BorelSpace w.Completion := ⟨rfl⟩
  let (w : InfinitePlace ℚ) : BorelSpace w.Completionˣ :=
    borelSpace_units_of_continuousInv₀ _
  let (w : InfinitePlace ℚ) : SecondCountableTopology w.Completion :=
    (InfinitePlace.Completion.isometry_extensionEmbedding w).isEmbedding.secondCountableTopology
  let (w : InfinitePlace ℚ) : SecondCountableTopology w.Completionˣ :=
    Units.isEmbedding_val₀.secondCountableTopology
  let (w : InfinitePlace ℚ) : LocallyCompactSpace w.Completionˣ :=
    (IsOpenUnits.isOpenEmbedding_unitsVal (M := w.Completion)).locallyCompactSpace
  let (v : (∅ : Finset (HeightOneSpectrum (𝓞 ℚ)))) :
      BorelSpace (v.val.adicCompletion ℚ)ˣ := isEmptyElim v
  let : Unique (InfinitePlace ℚ) := uniqueOfSubsingleton Rat.infinitePlace
  let μ := infiniteLocalMultiplicativeTamagawaMeasure ℚ
  let (w : InfinitePlace ℚ) : (μ w).IsHaarMeasure := infiniteLocalMultiplicative_isHaar ℚ w
  let μfin (v : (∅ : Finset (HeightOneSpectrum (𝓞 ℚ)))) :
      Measure (v.val.adicCompletion ℚ)ˣ := finiteLocalMultiplicativeTamagawaMeasure ℚ v.val
  let ν := Measure.pi μfin
  let e := (sIdeleUnitsEquiv ℚ ∅).toHomeomorph.toMeasurableEquiv
  change (∫ g : Aˣ, H (g.val.1 Rat.infinitePlace) ∂((Measure.pi μ).prod ν).map e) = _
  rw [integral_map_equiv]
  change (∫ x, H (x.1 Rat.infinitePlace).val ∂(Measure.pi μ).prod ν) = _
  have hν : ν = Measure.dirac 1 := Measure.pi_of_empty _ _
  rw [hν, Measure.prod_dirac, (measurableEmbedding_prod_mk_right 1).integral_map]
  exact (measurePreserving_piUnique μ).integral_comp' (fun u ↦ H u.val)

/-- For a radial integrand, the real multiplicative Tamagawa measure gives
two copies of the positive ray with density `1 / r`. -/
private theorem integral_ratRealUnits_radial (H : ℝ → ℂ) :
    (∫ u : Rat.infinitePlace.Completionˣ, H ‖u.val‖
        ∂infiniteLocalMultiplicativeTamagawaMeasure ℚ Rat.infinitePlace) =
      2 * ∫ r : ℝ in Ioi 0, H r / (r : ℂ) := by
  let K := Rat.infinitePlace.Completion
  let : BorelSpace K := ⟨rfl⟩
  let : BorelSpace Kˣ := borelSpace_units_of_continuousInv₀ K
  let e := (InfinitePlace.Completion.isometryEquivRealOfIsReal
    Rat.isReal_infinitePlace).symm.toHomeomorph.toMeasurableEquiv
  let μ := infiniteLocalAdditiveTamagawaMeasure ℚ Rat.infinitePlace
  let D (x : K) : ENNReal := (↑‖x‖₊ : ENNReal)⁻¹
  have hμ : μ = (volume : Measure ℝ).map e := dite_eq_left Rat.isReal_infinitePlace
  have hD : Measurable D := (measurable_coe_nnreal_ennreal.comp continuous_nnNorm.measurable).inv
  have hzero : μ {0} = 0 := by
    rw [hμ, e.map_apply]
    rw [show e ⁻¹' ({0} : Set K) = ({0} : Set ℝ) from
      Set.ext fun x ↦ (map_eq_zero
        (InfinitePlace.Completion.ringEquivRealOfIsReal Rat.isReal_infinitePlace).symm),
      measure_singleton]
  have hne : ∀ᵐ x ∂μ, x ≠ 0 := by
    simpa only [ae_iff, not_not, ofPred_eq_eq_singleton] using hzero
  have hval := (IsOpenUnits.isOpenEmbedding_unitsVal (M := K)).measurableEmbedding
  have hfull : ∀ᵐ x ∂μ.withDensity D, x ∈ range (Units.val : Kˣ → K) :=
    (withDensity_absolutelyContinuous μ D).ae_le
      (hne.mono fun x hx ↦ ⟨Units.mk0 x hx, rfl⟩)
  have hfinite : ∀ᵐ x ∂μ, D x < ⊤ :=
    hne.mono fun x hx ↦ by simpa [D] using hx
  have hn (r : ℝ) : ‖e r‖ = |r| := by
    have hiso := (InfinitePlace.Completion.isometryEquivRealOfIsReal Rat.isReal_infinitePlace).symm.isometry
    exact hiso.norm_map_of_map_zero
      (map_zero (InfinitePlace.Completion.ringEquivRealOfIsReal Rat.isReal_infinitePlace).symm) r
  unfold infiniteLocalMultiplicativeTamagawaMeasure
  rw [Rat.isReal_infinitePlace.mult_eq_one]
  simp only [pow_one]
  change (∫ u : Kˣ, (fun x : K ↦ H ‖x‖) u.val ∂(μ.withDensity D).comap Units.val) = _
  rw [← hval.integral_map (fun x : K ↦ H ‖x‖), hval.map_comap,
    Measure.restrict_eq_self_of_ae_mem hfull, integral_withDensity_eq_integral_toReal_smul hD hfinite,
    hμ, integral_map_equiv]
  simp only [D, ENNReal.toReal_inv, ENNReal.coe_toReal, coe_nnNorm, hn, Complex.real_smul,
    Complex.ofReal_inv, ← div_eq_inv_mul]
  exact integral_comp_abs_complex (fun r ↦ H r / (r : ℂ))

end

/-- Paper: Example 4.1.3.2, p. 152. On the right half-plane the Mellin
transform of the Gaussian theta sum is twice the radial integral with measure dr/r. -/
theorem gaussian_mellin_integral (s : ℂ) (hs : 0 < s.re) :
    sLocalThetaMellinIntegral G (normChar s) =
      2 * ∫ r : ℝ in Ioi 0, (Real.exp (-Real.pi * r ^ 2) : ℂ) * (r : ℂ) ^ s / r := by
  have hpositive : ∃ (χ : PontryaginDual (SIdeleQuotient ℚ ∅)) (z : ℂ),
      0 < z.re ∧ normChar s = quasiCharacterNormTwist m
        (isProperMap_sIdeleQuotientNorm ℚ ∅).continuous
          ((⟨Circle.coeHom, continuous_subtype_val⟩ : Circle →ₜ* ℂ).comp χ) z :=
    ⟨1, s, hs, rfl⟩
  rw [sLocalThetaMellinIntegral_eq_zeta G hpositive]
  let H (r : ℝ) : ℂ := (Real.exp (-Real.pi * r ^ 2) : ℂ) * (r : ℂ) ^ s
  have hnorm (g : Aˣ) : ((m (QuotientGroup.mk g)).val : ℝ) = ‖g.val.1 Rat.infinitePlace‖ := by
    rw [sIdeleQuotientNorm_mk, sIdeleNorm, Fintype.prod_subsingleton _ Rat.infinitePlace,
      Finset.univ_eq_empty, Finset.prod_empty, mul_one, Rat.isReal_infinitePlace.mult_eq_one, pow_one]
    rfl
  calc
    _ = ∫ g : Aˣ, H ‖g.val.1 Rat.infinitePlace‖ ∂sMultiplicativeTamagawaMeasure ℚ ∅ := by
      unfold sLocalIdelicZetaIntegral
      apply integral_congr_ae (.of_forall fun g ↦ ?_)
      change G (.ofAdd g.val) * (1 * (((m (QuotientGroup.mk g)).val : ℝ) : ℂ) ^ s) = _
      rw [one_mul, hnorm, exists_ratGaussian_sLocalAdelicTheta_ne_adelicTheta.choose_spec.1]
    _ = ∫ u : Rat.infinitePlace.Completionˣ, H ‖u.val‖
          ∂infiniteLocalMultiplicativeTamagawaMeasure ℚ Rat.infinitePlace :=
      integral_ratSIdele (fun x ↦ H ‖x‖)
    _ = _ := integral_ratRealUnits_radial H

/-- Paper: Example 4.1.3.2, p. 152. Twice the radial Gaussian integral is
π to the power −s/2 times the gamma function at s/2. -/
theorem gaussian_integral_gamma (s : ℂ) (hs : 0 < s.re) :
    2 * (∫ r : ℝ in Ioi 0, (Real.exp (-Real.pi * r ^ 2) : ℂ) * (r : ℂ) ^ s / r) =
      (Real.pi : ℂ) ^ (-s / 2) * Complex.Gamma (s / 2) := by
  have h :
      (∫ r : ℝ in Ioi 0, (Real.exp (-Real.pi * r ^ 2) : ℂ) * (r : ℂ) ^ s / r) =
        mellin (fun r : ℝ ↦ (Real.exp (-Real.pi * r ^ 2) : ℂ)) s := by
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    have hr₀ : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr)
    simp only [smul_eq_mul, Complex.cpow_sub _ _ hr₀, Complex.cpow_one, div_eq_mul_inv]
    ac_rfl
  rw [h, mellin_gaussian Real.pi_pos hs, ← mul_assoc, mul_inv_cancel₀ two_ne_zero, one_mul, neg_div]

/-- Paper: Example 4.1.3.2, p. 152. The idelic Mellin transform annihilates
exactly the odd tests. -/
theorem mem_mellinKer_iff_odd (f : E) :
    f ∈ (sLocalIdelicMellin (F := ℚ) (S := ∅)).ker ↔
      ∀ x : A, f (.ofAdd (-x)) = -f (.ofAdd x) := by
  rw [sLocalIdelicMellin_ker_eq]
  exact mem_ker_iff_odd f

end RatRealTheta

end RiemannMasullo
