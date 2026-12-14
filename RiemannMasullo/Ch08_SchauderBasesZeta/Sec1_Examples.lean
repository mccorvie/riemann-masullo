module

public import RiemannMasullo.Ch08_SchauderBasesZeta.Sec1b
public import RiemannMasullo.Ch05_LocalGlobal.Sec3
public import Mathlib.NumberTheory.Padics.HeightOneSpectrum
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import RiemannMasullo.ForMathlib.Analysis.MellinTransform.Gaussian
import RiemannMasullo.ForMathlib.MeasureTheory.Group.Arithmetic
import Mathlib.Analysis.MellinInversion
import Mathlib.NumberTheory.Harmonic.GammaDeriv
import Mathlib.Order.Filter.AtTopBot.Interval
import RiemannMasullo.ForMathlib.Analysis.SpecialFunctions.Gamma.Bounds

/-! # Four rational examples for the Euler products, theta expansions and jets of §8.1 -/

@[expose] public noncomputable section

open Asymptotics Filter Function IsDedekindDomain MeasureTheory NumberField Set
open scoped Classical NNReal Topology

namespace RiemannMasullo

local notation "RatPlace" => HeightOneSpectrum (𝓞 ℚ)
set_option quotPrecheck false in
local notation "place" => (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm
set_option quotPrecheck false in
local notation "v₂" => place ⟨2, Nat.prime_two⟩
set_option quotPrecheck false in
local notation "v₃" => place ⟨3, Nat.prime_three⟩

namespace RatEulerHeights

local notation "φ" => reciprocalPartialHeckeEulerProduct (F := ℚ) 1 {v₂}

/-- Paper: Example 8.1.1.2, p. 393. The single reciprocal Euler factor at two is
`1 - 2^(-s)`. -/
theorem factor (s : ℂ) : φ s = 1 - (2 : ℂ) ^ (-s) := by
  let v : RatPlace := v₂
  have hspan : Ideal.span {(2 : 𝓞 ℚ)} = v.asIdeal := by
    let e := Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)
    apply (Ideal.relIsoOfBijective e.toRingHom e.bijective).symm.injective
    change Ideal.map e.toRingHom _ = Ideal.map e.toRingHom _
    rw [Ideal.map_span, Set.image_singleton, map_ofNat]
    have hp := congrArg Subtype.val
      (Equiv.apply_symm_apply (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ))
        (⟨2, Nat.prime_two⟩ : Nat.Primes))
    change Rat.HeightOneSpectrum.natGenerator v = 2 at hp
    change Ideal.span {(2 : ℤ)} = Ideal.map (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)) v.asIdeal
    simpa only [hp, Nat.cast_ofNat] using Rat.HeightOneSpectrum.span_natGenerator v
  have hnorm : v.asIdeal.absNorm = 2 := by
    rw [← hspan]
    exact RatRingOfIntegers.absNorm_span_natCast 2
  have hval (u : (v.adicCompletion ℚ)ˣ) : (ideleClassNormTwist 1 0).restrict v u = 1 := by
    rw [HeckeCharacter.restrict, MulChar.ofUnitHom_coe]
    change (1 : ℂ) * _ ^ (0 : ℂ) = 1
    rw [Complex.cpow_zero, mul_one]
  have hu := HeckeCharacter.isUnramifiedAt_iff.mpr fun x ↦
    hval (Units.map (v.adicCompletionIntegers ℚ).subtype.toMonoidHom x)
  let val : Valuation (v.adicCompletion ℚ) (WithZero (Multiplicative ℤ)) := Valued.v
  obtain ⟨π, hπ⟩ := val.exists_isUniformizer_of_isCyclic_of_nontrivial
  have hlocal : (ideleClassNormTwist 1 0).localValue v = 1 := by
    rw [hu.localValue_eq π hπ]
    exact hval (Units.mk0 π hπ.ne_zero)
  change reciprocalPartialHeckeEulerProduct (F := ℚ) 1 {v} s = _
  rw [reciprocalPartialHeckeEulerProduct_singleton 1 v hu, hlocal, one_mul, hnorm, Nat.cast_ofNat]

private theorem log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

private theorem two_cpow_eq_exp (z : ℂ) :
    (2 : ℂ) ^ z = Complex.exp (z * Real.log 2) := by
  have hlog : Complex.log 2 = (Real.log 2 : ℂ) := by
    simpa only [Nat.cast_ofNat] using (Complex.natCast_log (n := 2)).symm
  rw [Complex.cpow_def_of_ne_zero (by norm_num), hlog, mul_comm]

/-- Paper: Example 8.1.1.2, p. 393. The zeros are exactly the imaginary points
with ordinates `2πk / log 2`. -/
theorem zeros (s : ℂ) :
    φ s = 0 ↔ ∃ k : ℤ, s = (2 * Real.pi * (k : ℝ) / Real.log 2 : ℝ) * Complex.I := by
  rw [factor, sub_eq_zero, eq_comm, two_cpow_eq_exp, neg_mul, Complex.exp_neg, inv_eq_one,
    Complex.exp_eq_one_iff]
  have hlog : (Real.log 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr log_two_pos.ne'
  refine exists_congr fun k ↦ ?_
  push_cast
  rw [← eq_div_iff hlog]
  have he : (k : ℂ) * (2 * Real.pi * Complex.I) / Real.log 2 =
      2 * Real.pi * k / Real.log 2 * Complex.I := by ring
  rw [he]

/-- Paper: Example 8.1.1.2, p. 393. The chosen horizontal lines have heights
`(2k + 1)π / log 2`. -/
def height (k : ℤ) : ℝ := (2 * (k : ℝ) + 1) * Real.pi / Real.log 2

/-- Paper: Example 8.1.1.2, p. 393. Each height bisects two consecutive zero ordinates. -/
theorem midpoint (k : ℤ) :
    height k = (2 * Real.pi * k / Real.log 2 + 2 * Real.pi * (k + 1 : ℝ) / Real.log 2) / 2 := by
  change (2 * (k : ℝ) + 1) * Real.pi / Real.log 2 = _
  ring

/-- Paper: Example 8.1.1.2, p. 393. The exponential phase is minus one at each midpoint. -/
theorem phase (k : ℤ) :
    Complex.exp (-Complex.I * height k * Real.log 2) = -1 := by
  have h : -Complex.I * (height k : ℂ) * Real.log 2 =
      (-k : ℤ) * (2 * Real.pi * Complex.I) - Real.pi * Complex.I := by
    change -Complex.I * (((2 * (k : ℝ) + 1) * Real.pi / Real.log 2 : ℝ) : ℂ) * Real.log 2 = _
    push_cast
    have hlog : (Real.log 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr log_two_pos.ne'
    field_simp [hlog]
    ring
  rw [h, Complex.exp_sub_pi_mul_I, Complex.exp_int_mul_two_pi_mul_I]

/-- Paper: Example 8.1.1.2, p. 393. On each chosen line the Euler polynomial is
the positive real number `1 + 2^(-σ)`. -/
theorem horizontalValue (σ : ℝ) (k : ℤ) :
    φ (σ + (height k : ℂ) * Complex.I) = ((1 + (2 : ℝ) ^ (-σ) : ℝ) : ℂ) := by
  have hσ : (2 : ℂ) ^ (-(σ : ℂ)) = (((2 : ℝ) ^ (-σ) : ℝ) : ℂ) := by
    simpa only [Complex.ofReal_neg, Complex.ofReal_ofNat] using
      (Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 2) (-σ)).symm
  rw [factor, neg_add, Complex.cpow_add _ _ (by norm_num), hσ, two_cpow_eq_exp,
    show -((height k : ℂ) * Complex.I) * Real.log 2 = -Complex.I * height k * Real.log 2 by ring,
    phase, mul_neg_one, sub_neg_eq_add, Complex.ofReal_add, Complex.ofReal_one]

/-- Paper: Example 8.1.1.2, p. 393. One bounds the inverse on the whole horizontal
line, hence is a common strip bound for every positive strip width. -/
theorem horizontalBound (σ : ℝ) (k : ℤ) : ‖(φ (σ + (height k : ℂ) * Complex.I))⁻¹‖ ≤ 1 := by
  have h : (1 : ℝ) ≤ 1 + (2 : ℝ) ^ (-σ) :=
    le_add_of_nonneg_right (Real.rpow_nonneg (by norm_num) _)
  rw [horizontalValue, norm_inv, Complex.norm_of_nonneg (zero_le_one.trans h)]
  exact inv_le_one_of_one_le₀ h

/-- Paper: Example 8.1.1.2, p. 393. The two central heights straddle zero. -/
theorem centralHeights : height (-1) < 0 ∧ 0 < height 0 := by
  constructor
  · exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) Real.pi_pos) log_two_pos
  · exact div_pos (mul_pos (by norm_num) Real.pi_pos) log_two_pos

/-- Paper: Example 8.1.1.2, p. 393. Consecutive heights differ by `2π / log 2`. -/
theorem spacing (k : ℤ) : height (k + 1) - height k = 2 * Real.pi / Real.log 2 := by
  simp only [height, Int.cast_add, Int.cast_one]
  ring

end RatEulerHeights

namespace RatThetaGaussian

local notation "testSpace" S => SchwartzBruhat (Multiplicative (SAdeleRing ℚ S))
local notation "rad" => fun r : ℝ ↦ (2 * Real.exp (-Real.pi * r ^ 2) : ℂ)
local notation "weightedRad" => fun r : ℝ ↦ (r : ℂ) ^ 2 * rad r
set_option quotPrecheck false in
local notation "normQ" S => fun g : SIdeleQuotient ℚ S ↦ ((sIdeleQuotientNorm ℚ S g).val : ℝ)
set_option quotPrecheck false in
local notation "mass" S => (sLocalNormOneQuotientMeasure ℚ S).real univ

/-- Paper: Example 8.1.2.5, p. 406. This is the real Gaussian with the integer
indicator at the selected finite places.
Deviation: The test is bundled for arbitrary finite place sets as used in Example 8.1.3.4. -/
def test (S : Finset RatPlace) : testSpace S :=
  (sLocalHomogeneousAdelicTheta_rat_gaussian_log_lower S).choose

/-- Paper: Example 8.1.2.5, p. 406. The test is the real Gaussian when every
finite coordinate is integral and vanishes otherwise. -/
theorem test_apply (S : Finset RatPlace) (x : SAdeleRing ℚ S) :
    test S (Multiplicative.ofAdd x) = if ∀ v : S, x.2 v ∈ v.val.adicCompletionIntegers ℚ then
      (Real.exp (-Real.pi * ‖x.1 Rat.infinitePlace‖ ^ 2) : ℂ) else 0 := by
  exact (sLocalHomogeneousAdelicTheta_rat_gaussian_log_lower S).choose_spec.1 x

/-- Paper: Example 8.1.2.5, p. 406. With only the real place the rational
S-units are exactly one and minus one. -/
theorem units_infty :
    range (fun u : ((∅ : Set RatPlace).integer ℚ)ˣ ↦ (u.val : ℚ)) = {1, -1} := by
  ext x
  simp only [mem_range, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨u, rfl⟩
    have lift (y : (∅ : Set RatPlace).integer ℚ) :
        ∃ a : 𝓞 ℚ, algebraMap (𝓞 ℚ) ℚ a = (y : ℚ) := by
      have hy : (y : ℚ) ∈ (⊥ : Subalgebra (𝓞 ℚ) ℚ) :=
        (integer_empty (𝓞 ℚ) ℚ) ▸ y.property
      exact Algebra.mem_bot.mp hy
    obtain ⟨a, ha⟩ := lift u.val
    obtain ⟨b, hb⟩ := lift (u⁻¹).val
    have hab : a * b = 1 := by
      apply IsFractionRing.injective (𝓞 ℚ) ℚ
      rw [map_mul, ha, hb, map_one]
      exact congrArg (fun y : (∅ : Set RatPlace).integer ℚ ↦ (y : ℚ)) u.mul_inv
    rw [← ha]
    exact Rat.RingOfIntegers.isUnit_iff.mp (IsUnit.of_mul_eq_one b hab)
  · rintro (rfl | rfl)
    · exact ⟨1, rfl⟩
    · exact ⟨-1, rfl⟩

/-- Paper: Example 8.1.2.5, p. 406. The Gaussian orbit sum at norm `r` is
`2 exp(-πr²)`. -/
theorem orbit_infty (g : SIdeleQuotient ℚ ∅) :
    sLocalAdelicThetaOnClasses ℚ ∅ (test ∅) g = rad ((normQ ∅) g) := by
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective g
  let U := (((∅ : Finset RatPlace) : Set RatPlace).integer ℚ)ˣ
  let coeQ (u : U) : ℚ := u.val
  have hinj : Injective coeQ := fun _ _ h ↦ Units.ext (Subtype.ext h)
  have hne : (1 : U) ≠ -1 := fun h ↦ (by norm_num : (1 : ℚ) ≠ -1) (congrArg coeQ h)
  have hrange : range coeQ = {1, -1} := by
    change range (fun u : (((∅ : Finset RatPlace) : Set RatPlace).integer ℚ)ˣ ↦ (u.val : ℚ)) = _
    rw [Finset.coe_empty]
    exact units_infty
  have hall (u : U) : u ∈ ({1, -1} : Finset U) := by
    have h : coeQ u ∈ ({1, -1} : Set ℚ) := hrange ▸ ⟨u, rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rw [Finset.mem_insert, Finset.mem_singleton]
    exact h.imp (fun h ↦ hinj h) (fun h ↦ hinj h)
  have hnorm (y : (SAdeleRing ℚ ∅)ˣ) :
      ((sIdeleNorm ℚ ∅ y).val : ℝ) = ‖y.val.1 Rat.infinitePlace‖ := by
    simp [sIdeleNorm]
    rw [Unique.eq_default Rat.infinitePlace]
  have htest (u : U) :
      test ∅ (Multiplicative.ofAdd (sUnitEmbedding ℚ ∅ u * a).val) =
        (Real.exp (-Real.pi * ((sIdeleNorm ℚ ∅ a).val : ℝ) ^ 2) : ℂ) := by
    have hu : sIdeleNorm ℚ ∅ (sUnitEmbedding ℚ ∅ u) = 1 :=
      (sIdeleNorm_spec ℚ ∅).2 ⟨u, rfl⟩
    rw [test_apply, ite_eq_left (fun v ↦ (Finset.notMem_empty _ v.property).elim),
      ← hnorm, map_mul, hu, one_mul]
  rw [sLocalAdelicThetaOnClasses_mk, sLocalAdelicTheta_apply]
  change (∑' u : U, test ∅ (Multiplicative.ofAdd (sUnitEmbedding ℚ ∅ u * a).val)) =
    rad ((sIdeleQuotientNorm ℚ ∅ (QuotientGroup.mk a)).val : ℝ)
  dsimp only
  rw [sIdeleQuotientNorm_mk, tsum_eq_sum (s := {1, -1}) (fun u hu ↦ (hu (hall u)).elim),
    Finset.sum_pair hne, htest, htest, two_mul]

/-- Paper: Example 8.1.2.5, p. 406. For the radial measure `dr/r` the Gaussian
orbit sum has Mellin transform `π^(-s/2) Γ(s/2)` on its convergence half-plane. -/
theorem mellin_infty (s : ℂ) (hs : 0 < s.re) :
    MellinConvergent rad s ∧ mellin rad s = (Real.pi : ℂ) ^ (-s / 2) * Complex.Gamma (s / 2) := by
  let f (r : ℝ) : ℂ := Real.exp (-r)
  have hrad : (rad) = fun r : ℝ ↦ (2 : ℂ) • f (Real.pi * r ^ (2 : ℝ)) := by
    funext r
    simp only [f, Real.rpow_two, smul_eq_mul, neg_mul]
  have hs₂ : 0 < (s / (2 : ℂ)).re := by simpa using hs
  rw [hrad]
  constructor
  · apply MellinConvergent.const_smul _ (2 : ℂ)
    apply (MellinConvergent.comp_rpow (f := fun r ↦ f (Real.pi * r)) (a := 2) (by norm_num)).mpr
    apply (MellinConvergent.comp_mul_left (f := f) Real.pi_pos).mpr
    simpa only [MellinConvergent, f, Complex.ofReal_ofNat, smul_eq_mul, mul_comm] using
      Complex.GammaIntegral_convergent hs₂
  · have hΓ : mellin f (s / 2) = Complex.Gamma (s / 2) := by
      simpa only [Complex.GammaIntegral, mellin, smul_eq_mul, f, mul_comm] using
        (Complex.Gamma_eq_integral hs₂).symm
    rw [mellin_const_smul, mellin_comp_rpow (fun r ↦ f (Real.pi * r)) s 2,
      mellin_comp_mul_left f _ Real.pi_pos]
    simp only [Complex.ofReal_ofNat, abs_of_pos (by norm_num : 0 < (2 : ℝ)), hΓ,
      Complex.real_smul, Complex.ofReal_inv, smul_eq_mul, neg_div]
    ring

private theorem analyticAt_gammaReal_of_re_pos {s : ℂ} (hs : 0 < s.re) :
    AnalyticAt ℂ Complex.Gammaℝ s := by
  exact ((Complex.differentiable_Gammaℝ_inv.analyticAt s).inv
    (inv_ne_zero (Complex.Gammaℝ_ne_zero_of_re_pos hs))).congr
    (Eventually.of_forall fun _ ↦ inv_inv _)

/-- The residue only depends on the values away from the center of sufficiently small circles. -/
private theorem residue_congr_punctured {f g : ℂ → ℂ} {a : ℂ}
    (h : f =ᶠ[𝓝[≠] a] g) : complexResidue f a = complexResidue g a := by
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

/-- Repeatedly shifting by two gives a holomorphic numerator at each Gamma pole. -/
private theorem gammaReal_pole_numerator (j : ℕ) :
    ∃ h : ℂ → ℂ, AnalyticAt ℂ h (-(2 * j)) ∧
      (Complex.Gammaℝ =ᶠ[𝓝[≠] (-(2 * (j : ℂ)))] fun z ↦ h z / (z - (-(2 * (j : ℂ))))) ∧
      h (-(2 * j)) = 2 * (-(Real.pi : ℂ)) ^ j / j.factorial := by
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hrec {z : ℂ} (hz : z ≠ 0) :
      Complex.Gammaℝ z = 2 * (Real.pi : ℂ) * Complex.Gammaℝ (z + 2) / z := by
    rw [Complex.Gammaℝ_add_two hz]
    field_simp
  induction j with
  | zero =>
      simp only [Nat.cast_zero, mul_zero, neg_zero, sub_zero, pow_zero, Nat.factorial_zero,
        Nat.cast_one, mul_one, div_one]
      have h := (analyticAt_gammaReal_of_re_pos (s := 2) (by norm_num)).fun_comp_of_eq
        (f := fun z : ℂ ↦ z + 2) (x := 0) (by fun_prop) (zero_add _)
      refine ⟨fun z ↦ 2 * (Real.pi : ℂ) * Complex.Gammaℝ (z + 2), analyticAt_const.mul h, ?_, ?_⟩
      · filter_upwards [self_mem_nhdsWithin (s := ({0} : Set ℂ)ᶜ) (a := 0)] with z hz
        exact hrec (mem_compl_singleton_iff.mp hz)
      · change 2 * (Real.pi : ℂ) * Complex.Gammaℝ (0 + 2) = 2
        rw [zero_add, Complex.Gammaℝ_def, show -(2 : ℂ) / 2 = -1 by norm_num,
          show (2 : ℂ) / 2 = 1 by norm_num, Complex.cpow_neg_one, Complex.Gamma_one, mul_one,
          mul_assoc, mul_inv_cancel₀ hπ, mul_one]
  | succ j ih =>
      obtain ⟨g, hg, he, hval⟩ := ih
      let a : ℂ := -(2 * (j.succ : ℂ))
      let b : ℂ := -(2 * (j : ℂ))
      have hab : a + 2 = b := by dsimp [a, b]; push_cast; ring
      have hj : (j.succ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
      have ha : a ≠ 0 := neg_ne_zero.mpr (mul_ne_zero two_ne_zero hj)
      have hg' : AnalyticAt ℂ (fun z ↦ g (z + 2)) a := hg.fun_comp_of_eq (by fun_prop) hab
      let h (z : ℂ) := 2 * (Real.pi : ℂ) * g (z + 2) / z
      refine ⟨h, (analyticAt_const.mul hg').div analyticAt_id ha, ?_, ?_⟩
      · have ht : Tendsto (fun z : ℂ ↦ z + 2) (𝓝[≠] a) (𝓝[≠] b) := by
          apply tendsto_nhdsWithin_iff.mpr
          refine ⟨((continuous_id.add continuous_const).tendsto' a b hab).mono_left
            nhdsWithin_le_nhds, ?_⟩
          filter_upwards [self_mem_nhdsWithin (s := ({a} : Set ℂ)ᶜ) (a := a)] with z hz
          exact mem_compl_singleton_iff.mpr (fun e ↦ mem_compl_singleton_iff.mp hz
            (add_right_cancel (e.trans hab.symm)))
        filter_upwards [he.comp_tendsto ht, eventually_ne_nhdsWithin ha] with z hz hz0
        change Complex.Gammaℝ (z + 2) = g (z + 2) / (z + 2 - b) at hz
        change Complex.Gammaℝ z = h z / (z - a)
        rw [hrec hz0, hz, ← hab]
        dsimp only [h]
        rw [show z + 2 - (a + 2) = z - a by ring]
        ring
      · change 2 * (Real.pi : ℂ) * g (a + 2) / a = _
        rw [hab, show g b = _ from hval, Nat.factorial_succ, Nat.cast_mul, pow_succ]
        have hf : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
        dsimp only [a]
        field_simp

/-- Paper: Example 8.1.2.5, p. 406. The residue of the continued Gaussian Mellin
transform at `-2j` is `2(-π)^j / j!`. -/
theorem residue_infty (j : ℕ) :
    complexResidue Complex.Gammaℝ (-2 * j) = 2 * (-(Real.pi : ℂ)) ^ j / j.factorial := by
  rw [neg_mul]
  obtain ⟨h, ha, he, hv⟩ := gammaReal_pole_numerator j
  exact (residue_congr_punctured he).trans ((complexResidue_div_sub ha).trans hv)

private theorem gaussian_taylor (n : ℕ) :
    (fun r : ℝ ↦ Real.exp (-Real.pi * r ^ 2) -
      ∑ i ∈ Finset.range n, (-Real.pi * r ^ 2) ^ i / (i.factorial : ℝ))
      =O[𝓝[>] 0] (fun r : ℝ ↦ r ^ (2 * n)) := by
  have hc : Continuous (fun r : ℝ ↦ -Real.pi * r ^ 2) := by fun_prop
  have ht : Tendsto (fun r : ℝ ↦ -Real.pi * r ^ 2) (𝓝[>] 0) (𝓝 0) :=
    (hc.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  refine ((Real.exp_sub_sum_range_isBigO_pow n).comp_tendsto ht).trans ?_
  exact ((isBigO_refl (fun r : ℝ ↦ r ^ (2 * n)) _).const_mul_left ((-Real.pi) ^ n)).congr_left
    (fun r ↦ by simp only [Function.comp_apply, mul_pow, pow_mul])

/-- Paper: Example 8.1.2.5, p. 406. The first three terms of the orbit sum at
zero have coefficients `2`, `-2π` and `π²`. -/
theorem expansion_infty :
    (fun r : ℝ ↦ rad r - (2 - 2 * Real.pi * r ^ 2 + Real.pi ^ 2 * r ^ 4 : ℝ))
      =O[𝓝[>] 0] (fun r : ℝ ↦ r ^ 6) := by
  refine (Complex.isBigO_ofReal_left.mpr ((gaussian_taylor 3).const_mul_left 2)).congr_left ?_
  intro r
  norm_num [Finset.sum_range_succ, ← Complex.ofReal_mul, ← Complex.ofReal_sub]
  push_cast
  ring

/-- Paper: Example 8.1.2.5, p. 406. The second real-place test is the Gaussian
multiplied by the square of its argument. -/
theorem weightedTest_mem :
    (fun x : Multiplicative (SAdeleRing ℚ ∅) ↦ (‖x.toAdd.1 Rat.infinitePlace‖ : ℂ) ^ 2 *
      test ∅ x) ∈ schwartzBruhatSubmodule (Multiplicative (SAdeleRing ℚ ∅)) := by
  let w := Rat.infinitePlace
  let j := InfinitePlace.Completion.isometryEquivRealOfIsReal Rat.isReal_infinitePlace
  let e : SAdeleRing ℚ ∅ ≃ₜ ℝ := ((Homeomorph.prodUnique _ _).trans
    (Homeomorph.piUnique fun v : InfinitePlace ℚ ↦ v.Completion)).trans j.toHomeomorph
  let a : SAdeleRing ℚ ∅ ≃+ ℝ :=
    { e.toEquiv with
      map_add' := fun x y ↦ map_add
        (InfinitePlace.Completion.ringEquivRealOfIsReal Rat.isReal_infinitePlace) (x.1 w) (y.1 w) }
  let E : Multiplicative (SAdeleRing ℚ ∅) ≃ₜ* Multiplicative ℝ :=
    { a.toMultiplicative with continuous_toFun := e.continuous, continuous_invFun := e.symm.continuous }
  let : T2Space (Multiplicative (SAdeleRing ℚ ∅)) := e.isEmbedding.t2Space
  let : LocallyCompactSpace (Multiplicative (SAdeleRing ℚ ∅)) := e.isOpenEmbedding.locallyCompactSpace
  let : T2Space (Multiplicative ℝ) := inferInstanceAs (T2Space ℝ)
  let : LocallyCompactSpace (Multiplicative ℝ) := inferInstanceAs (LocallyCompactSpace ℝ)
  obtain ⟨A, hA⟩ := realSchwartzBruhat_equiv
  let b : SchwartzBruhat (Multiplicative ℝ) :=
    ⟨(test ∅).val ∘ E.symm, schwartzBruhat_mem_comp_equiv E.symm (test ∅).property⟩
  have hp : (fun r : ℝ ↦ r ^ 2).HasTemperateGrowth := by fun_prop
  let f := SchwartzMap.smulLeftCLM ℂ (fun r : ℝ ↦ r ^ 2) (A.symm b)
  have h (x : Multiplicative (SAdeleRing ℚ ∅)) :
      (A f).val (E x) = (‖x.toAdd.1 w‖ : ℂ) ^ 2 * test ∅ x := by
    let y := j (x.toAdd.1 w)
    change A f (Multiplicative.ofAdd y) = _
    have hb : A.symm b y = test ∅ x := by
      rw [← hA, A.apply_symm_apply]
      change test ∅ (E.symm (E x)) = _
      rw [E.symm_apply_apply]
    have hy : ‖y‖ = ‖x.toAdd.1 w‖ := j.isometry.norm_map_of_map_zero (map_zero
      (InfinitePlace.Completion.ringEquivRealOfIsReal Rat.isReal_infinitePlace)) _
    rw [hA, show f y = y ^ 2 • A.symm b y from SchwartzMap.smulLeftCLM_apply_apply hp _ _,
      hb, Complex.real_smul, ← hy,
      Real.norm_eq_abs, ← Complex.ofReal_pow, sq_abs]
  rw [← funext h]
  exact schwartzBruhat_mem_comp_equiv E (A f).property

/-- Paper: Example 8.1.2.5, p. 406. The weighted Gaussian is a Schwartz–Bruhat
function at the real place. -/
def weightedTest : testSpace ∅ := ⟨_, weightedTest_mem⟩

/-- Paper: Example 8.1.2.5, p. 406. The original test takes value one at zero,
and the weighted test takes value zero. -/
theorem test_values_zero :
    test ∅ (Multiplicative.ofAdd 0) = 1 ∧ weightedTest (Multiplicative.ofAdd 0) = 0 := by
  have hz : (0 : SAdeleRing ℚ ∅).1 Rat.infinitePlace = 0 := rfl
  constructor
  · have h : ∀ v : (∅ : Finset RatPlace),
        (0 : SAdeleRing ℚ ∅).2 v ∈ v.val.adicCompletionIntegers ℚ := fun v ↦ isEmptyElim v
    rw [test_apply, ite_eq_left h, hz]
    simp
  · change (‖(0 : SAdeleRing ℚ ∅).1 Rat.infinitePlace‖ : ℂ) ^ 2 * test ∅ (Multiplicative.ofAdd 0) = 0
    simp [hz]

private theorem rat_ideleNorm_eq (S : Finset RatPlace) (g : (SAdeleRing ℚ S)ˣ) :
    ((sIdeleNorm ℚ S g).val : ℝ) = ‖g.val.1 Rat.infinitePlace‖ * ∏ v : S, ‖g.val.2 v‖ := by
  let eval : ((SAdeleRing ℚ S)ˣ →* ℝ≥0ˣ) →* ℝ :=
    NNReal.toRealHom.toMonoidHom.comp ((Units.coeHom ℝ≥0).comp (MonoidHom.eval g))
  change eval (sIdeleNorm ℚ S) = _
  simp only [sIdeleNorm, map_mul, map_prod]
  rw [Fintype.prod_subsingleton _ Rat.infinitePlace, Rat.isReal_infinitePlace.mult_eq_one, pow_one]
  rfl

private theorem rat_ideleNorm_sUnit_mul (S : Finset RatPlace) (a : (SAdeleRing ℚ S)ˣ)
    (u : ((S : Set RatPlace).integer ℚ)ˣ) :
    sIdeleNorm ℚ S (sUnitEmbedding ℚ S u * a) = sIdeleNorm ℚ S a := by
  have hu : sIdeleNorm ℚ S (sUnitEmbedding ℚ S u) = 1 :=
    (sIdeleNorm_spec ℚ S).2 ⟨u, rfl⟩
  rw [map_mul, hu, one_mul]

/-- Paper: Example 8.1.2.5, p. 406. Weighting by the square multiplies the
two-term orbit sum by `r²`. -/
theorem weightedOrbit (g : SIdeleQuotient ℚ ∅) :
    sLocalAdelicThetaOnClasses ℚ ∅ weightedTest g = weightedRad ((normQ ∅) g) := by
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective g
  have h := orbit_infty (QuotientGroup.mk a)
  rw [sLocalAdelicThetaOnClasses_mk, sLocalAdelicTheta_apply] at h ⊢
  change _ = (((normQ ∅) (QuotientGroup.mk a) : ℝ) : ℂ) ^ 2 * rad ((normQ ∅) (QuotientGroup.mk a))
  rw [← h, ← tsum_mul_left]
  refine tsum_congr fun u ↦ ?_
  let b := sUnitEmbedding ℚ ∅ u * a
  have hb : sIdeleNorm ℚ ∅ b = sIdeleNorm ℚ ∅ a := rat_ideleNorm_sUnit_mul ∅ a u
  have he := rat_ideleNorm_eq ∅ b
  rw [hb, ← sIdeleQuotientNorm_mk, Finset.univ_eq_empty, Finset.prod_empty, mul_one] at he
  change (‖b.val.1 Rat.infinitePlace‖ : ℂ) ^ 2 * test ∅ (.ofAdd b.val) =
    ((normQ ∅) (QuotientGroup.mk a) : ℂ) ^ 2 * test ∅ (.ofAdd b.val)
  exact congrArg (fun r : ℝ ↦ (r : ℂ) ^ 2 * test ∅ (.ofAdd b.val)) he.symm

/-- Paper: Example 8.1.2.5, p. 406. The weighted transform is the original
transform at `s+2`, throughout the shifted convergence half-plane. -/
theorem weightedMellin (s : ℂ) (hs : -2 < s.re) :
    MellinConvergent weightedRad s ∧ mellin weightedRad s = mellin rad (s + 2) := by
  have h : 0 < (s + 2).re := by
    rw [Complex.add_re, show (2 : ℂ).re = 2 by norm_num]
    linarith
  exact ⟨by simpa only [Complex.cpow_two, smul_eq_mul] using
      (MellinConvergent.cpow_smul (a := 2)).2 (mellin_infty (s + 2) h).1,
    by simpa only [Complex.cpow_two, smul_eq_mul] using mellin_cpow_smul rad s 2⟩

/-- Paper: Example 8.1.2.5, p. 406. The shifted Mellin transform is regular at zero. -/
theorem weightedMellin_regular : AnalyticAt ℂ (fun s ↦ Complex.Gammaℝ (s + 2)) 0 := by
  exact (analyticAt_gammaReal_of_re_pos (s := 2) (by norm_num)).comp_of_eq
    (f := fun s : ℂ ↦ s + 2) (by fun_prop) (zero_add _)

/-- Paper: Example 8.1.2.5, p. 406. The expansion for the weighted Gaussian
starts with `2r² - 2πr⁴`. -/
theorem weightedExpansion :
    (fun r : ℝ ↦ weightedRad r - (2 * r ^ 2 - 2 * Real.pi * r ^ 4 : ℝ))
      =O[𝓝[>] 0] (fun r : ℝ ↦ r ^ 6) := by
  have h := (isBigO_refl (fun r : ℝ ↦ r ^ 2) _).mul ((gaussian_taylor 2).const_mul_left 2)
  refine (Complex.isBigO_ofReal_left.mpr h).congr ?_ ?_
  · intro r
    norm_num [Finset.sum_range_succ, ← Complex.ofReal_mul, ← Complex.ofReal_sub]
    push_cast
    ring
  · intro r
    ring

local notation "Sₚ" p => ({place p} : Finset RatPlace)

/-- Paper: Example 8.1.2.5, p. 406. The one-prime profile `h(r)` is twice the
sum of the Gaussian values at `p^n r` for nonnegative `n` and positive radius `r`. -/
def onePrimeProfile (p : Nat.Primes) (r : ℝ) : ℂ :=
  2 * ∑' n : ℕ, (Real.exp (-Real.pi * (p.val : ℝ) ^ (2 * n) * r ^ 2) : ℂ)

set_option quotPrecheck false in
local notation "primeCoord(" p ")" => (⟨place p, Finset.mem_singleton_self _⟩ : Sₚ p)
set_option quotPrecheck false in
local notation "primeUnits(" p ")" => (((Sₚ p : Set RatPlace).integer ℚ)ˣ)
set_option quotPrecheck false in
local notation "normA(" S "," g ")" => ((sIdeleNorm ℚ S g).val : ℝ)

/-- Rational S-units realize every prescribed finite order. -/
private theorem rat_sUnitOrders_surjective (S : Finset RatPlace) :
    Surjective (sUnitOrders ℚ S S) := by
  obtain ⟨j, hj, -⟩ := picard_localization_exact_orders ℚ ∅ S (Finset.empty_subset S)
  have hp : Subsingleton (CommRing.Pic (((∅ : Finset RatPlace) : Set RatPlace).integer ℚ)) := by
    rw [Finset.coe_empty, integer_empty]
    let e := (Algebra.botEquivOfInjective (IsFractionRing.injective (𝓞 ℚ) ℚ)).toRingEquiv.trans
      Rat.ringOfIntegersEquiv
    let : IsPrincipalIdealRing (⊥ : Subalgebra (𝓞 ℚ) ℚ) :=
      IsPrincipalIdealRing.of_surjective e.symm.toRingHom e.symm.surjective
    infer_instance
  have hs : Surjective (sUnitOrders ℚ S (S \ ∅)) := fun n ↦
    (QuotientGroup.eq_one_iff n).mp (hj (Subsingleton.elim (j (QuotientGroup.mk n)) (j 1)))
  exact (congrArg (fun A : Finset RatPlace ↦ Surjective (sUnitOrders ℚ S A))
    (Finset.sdiff_empty (s := S))).mp hs

private theorem onePrime_absNorm (p : Nat.Primes) : (place p).asIdeal.absNorm = p.val := by
  have hspan : Ideal.span {(p.val : 𝓞 ℚ)} = (place p).asIdeal := by
    let e := Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)
    apply (Ideal.relIsoOfBijective e.toRingHom e.bijective).symm.injective
    change Ideal.map e.toRingHom _ = Ideal.map e.toRingHom _
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
    exact (congrArg (fun n : Nat.Primes ↦ Ideal.span {(n.val : ℤ)})
      (Rat.HeightOneSpectrum.primesEquiv.apply_symm_apply p)).symm.trans
        (Rat.HeightOneSpectrum.span_natGenerator (place p))
  rw [← hspan, RatRingOfIntegers.absNorm_span_natCast]

private theorem onePrime_norm_eq (p : Nat.Primes) (g : (SAdeleRing ℚ (Sₚ p))ˣ) :
    normA(Sₚ p,g) = ‖g.val.1 Rat.infinitePlace‖ * ‖g.val.2 primeCoord(p)‖ := by
  rw [rat_ideleNorm_eq]
  congr 1
  exact Fintype.prod_subsingleton _ primeCoord(p)

/-- The integral S-unit translates are indexed by the finite order and the sign. -/
private theorem onePrime_shells (p : Nat.Primes) (g : (SAdeleRing ℚ (Sₚ p))ˣ) :
    let y (u : primeUnits(p)) := sUnitEmbedding ℚ (Sₚ p) u * g
    ∃ e : ℕ × Bool ≃ {u : primeUnits(p) // ‖(y u).val.2 primeCoord(p)‖ ≤ 1},
      ∀ n, ‖(y (e n).val).val.2 primeCoord(p)‖ = (p.val : ℝ) ^ (-(n.1 : ℤ)) := by
  classical
  let S := Sₚ p
  let U := primeUnits(p)
  let v := primeCoord(p)
  let y (u : U) := sUnitEmbedding ℚ S u * g
  let d (u : U) : ℤ := -WithZero.log (Valued.v ((y u).val.2 v))
  let P : Set U := {u | ‖(y u).val.2 v‖ ≤ 1}
  let index (u : P) : ℕ × Bool := ((d u.val).toNat, decide (0 ≤ (u.val.val : ℚ)))
  have hp : 1 < (p.val : ℝ) := by exact_mod_cast p.property.one_lt
  have hp₀ := (zero_lt_one.trans hp).ne'
  let ev : SAdeleRing ℚ S →+* (place p).adicCompletion ℚ :=
    (Pi.evalRingHom _ v).comp (RingHom.snd _ _)
  have hg : g.val.2 v ≠ 0 := (g.isUnit.map ev).ne_zero
  have hd (u : U) : ‖(y u).val.2 v‖ = (p.val : ℝ) ^ (-d u) := by
    have hy : (y u).val.2 v ≠ 0 := ((y u).isUnit.map ev).ne_zero
    rw [FinitePlace.norm_def, WithZeroMulInt.toNNReal_neg_apply _ (Valued.v.ne_zero_iff.mpr hy)]
    simp [d, v, onePrime_absNorm]
  have hmem (u : U) : u ∈ P ↔ 0 ≤ d u := by
    change ‖(y u).val.2 v‖ ≤ 1 ↔ _
    rw [hd, ← zpow_zero (p.val : ℝ), (zpow_right_strictMono₀ hp).le_iff_le, neg_nonpos]
  have hchoose (n : ℤ) : ∃ u : U, d u = n := by
    let l := WithZero.log (Valued.v (g.val.2 v))
    obtain ⟨a, ha⟩ := rat_sUnitOrders_surjective S (fun _ ↦ Multiplicative.ofAdd (n + l))
    have hv := congrArg Multiplicative.toAdd (congrFun ha v)
    rw [sUnitOrders_apply] at hv
    let u := (S : Set RatPlace).unitEquivUnitsInteger ℚ a
    refine ⟨u, ?_⟩
    change -WithZero.log (Valued.v (algebraMap ℚ ((place p).adicCompletion ℚ) (a.val : ℚ) *
      g.val.2 v)) = n
    have hval : Valued.v (algebraMap ℚ ((place p).adicCompletion ℚ) (a.val : ℚ)) =
        v.val.valuation ℚ (a.val : ℚ) := (place p).valuedAdicCompletion_eq_valuation' _
    rw [map_mul, hval,
      WithZero.log_mul ((v.val.valuation ℚ).ne_zero_iff.mpr a.val.ne_zero)
        (Valued.v.ne_zero_iff.mpr hg)]
    change -WithZero.log (v.val.valuation ℚ (a.val : ℚ)) = n + l at hv
    change -(_ + l) = n
    omega
  have hsign (u : U) : d (-u) = d u := by
    change -WithZero.log (Valued.v (algebraMap ℚ ((place p).adicCompletion ℚ) (-(u.val : ℚ)) *
      g.val.2 v)) = _
    rw [map_neg, neg_mul, Valuation.map_neg]
    rfl
  have hsurj : Surjective index := by
    rintro ⟨n, b⟩
    obtain ⟨u, hu⟩ := hchoose n
    have huP : u ∈ P := (hmem u).mpr (hu.symm ▸ Int.natCast_nonneg n)
    by_cases hs : decide (0 ≤ (u.val : ℚ)) = b
    · exact ⟨⟨u, huP⟩, Prod.ext (by simp [index, hu]) hs⟩
    · have hu' : d (-u) = n := (hsign u).trans hu
      have huP' : -u ∈ P := (hmem (-u)).mpr (hu'.symm ▸ Int.natCast_nonneg n)
      refine ⟨⟨-u, huP'⟩, Prod.ext (by simp [index, hu']) ?_⟩
      have hne : (u.val : ℚ) ≠ 0 :=
        ((S : Set RatPlace).unitEquivUnitsInteger ℚ).symm u |>.val.ne_zero
      have hflip : decide (0 ≤ -(u.val : ℚ)) = !(decide (0 ≤ (u.val : ℚ))) := by
        rcases lt_or_gt_of_ne hne with hn | hn
        · simp [hn.not_ge, (neg_pos.mpr hn).le]
        · simp [hn.le, (neg_neg_of_pos hn).not_ge]
      exact hflip.trans (Bool.eq_not_of_ne (Ne.symm hs)).symm
  have hinj : Injective index := by
    intro u z he
    have hn : (d u.val).toNat = (d z.val).toNat := congrArg Prod.fst he
    have hu := (hmem u.val).mp u.property
    have hz := (hmem z.val).mp z.property
    have hdz : d u.val = d z.val := by omega
    have hnorm (a : U) : normA(S,g) = ‖(y a).val.1 Rat.infinitePlace‖ * (p.val : ℝ) ^ (-d a) := by
      have he : sIdeleNorm ℚ S (y a) = sIdeleNorm ℚ S g := rat_ideleNorm_sUnit_mul S g a
      rw [← hd, ← onePrime_norm_eq p (y a), he]
    have ha := (hnorm u.val).symm.trans (hnorm z.val)
    rw [hdz] at ha
    have harch (a : U) : ‖(y a).val.1 Rat.infinitePlace‖ = ((|(a.val : ℚ)| : ℚ) : ℝ) *
        ‖g.val.1 Rat.infinitePlace‖ := by
      change ‖algebraMap ℚ Rat.infinitePlace.Completion (a.val : ℚ) *
        g.val.1 Rat.infinitePlace‖ = _
      rw [norm_mul, eq_ratCast, InfinitePlace.Completion.Rat.norm_infinitePlace_completion]
    rw [harch, harch] at ha
    let arch : SAdeleRing ℚ S →+* Rat.infinitePlace.Completion :=
      (Pi.evalRingHom _ Rat.infinitePlace).comp (RingHom.fst _ _)
    have hg₀ : g.val.1 Rat.infinitePlace ≠ 0 := (g.isUnit.map arch).ne_zero
    have hreal := mul_right_cancel₀ (norm_ne_zero_iff.mpr hg₀)
      (mul_right_cancel₀ (zpow_ne_zero _ hp₀) ha)
    have habs : |(u.val.val : ℚ)| = |(z.val.val : ℚ)| := Rat.cast_injective hreal
    have hsgn : (0 ≤ (u.val.val : ℚ)) ↔ (0 ≤ (z.val.val : ℚ)) :=
      decide_eq_decide.mp (congrArg Prod.snd he)
    apply Subtype.ext
    apply Units.ext
    apply Subtype.ext
    by_cases h : 0 ≤ (u.val.val : ℚ)
    · simpa only [abs_of_nonneg h, abs_of_nonneg (hsgn.mp h)] using habs
    · simpa only [abs_of_neg (lt_of_not_ge h), abs_of_neg (lt_of_not_ge (mt hsgn.mpr h)),
        neg_inj] using habs
  let e := Equiv.ofBijective index ⟨hinj, hsurj⟩
  refine ⟨e.symm, fun a ↦ ?_⟩
  have hindex : index (e.symm a) = a := e.apply_symm_apply a
  have hn : (d (e.symm a).val).toNat = a.1 := congrArg Prod.fst hindex
  have hnon := (hmem (e.symm a).val).mp (e.symm a).property
  have he : d (e.symm a).val = (a.1 : ℤ) := by omega
  change ‖(y (e.symm a).val).val.2 v‖ = _
  rw [hd, he]

/-- The single-prime orbit depends only on the norm of the idele. -/
private theorem onePrime_orbit_at_idele (p : Nat.Primes) (g : (SAdeleRing ℚ (Sₚ p))ˣ) :
    let r := normA(Sₚ p,g)
    Summable (fun n : ℕ ↦ Real.exp (-Real.pi * (p.val : ℝ) ^ (2 * n) * r ^ 2)) ∧
      sLocalAdelicTheta ℚ (Sₚ p) (test (Sₚ p)) g = onePrimeProfile p r := by
  classical
  let S := Sₚ p
  let U := primeUnits(p)
  let v := primeCoord(p)
  let r := normA(S,g)
  let y (u : U) := sUnitEmbedding ℚ S u * g
  let term (u : U) := test S (Multiplicative.ofAdd (y u).val)
  let a (n : ℕ) := Real.exp (-Real.pi * (p.val : ℝ) ^ (2 * n) * r ^ 2)
  obtain ⟨e, he⟩ := onePrime_shells p g
  let i : ℕ × Bool → U := fun x ↦ (e x).val
  have hi : Injective i := Subtype.val_injective.comp e.injective
  have hcut (u : U) : (∀ w : S, (y u).val.2 w ∈ w.val.adicCompletionIntegers ℚ) ↔
      ‖(y u).val.2 v‖ ≤ 1 := by
    refine ⟨fun h ↦ Valued.toNormedField.norm_le_one_iff.mpr (h v), fun h w ↦ ?_⟩
    have hw : w = v := Subtype.ext (Finset.mem_singleton.mp w.property)
    subst w
    exact Valued.toNormedField.norm_le_one_iff.mp h
  have hsupport : support term ⊆ range i := by
    intro u hu
    rw [Function.mem_support] at hu
    have h : ‖(y u).val.2 v‖ ≤ 1 := by
      by_contra h
      exact hu (by simp only [term, test_apply, ite_eq_right (mt (hcut u).mp h)])
    obtain ⟨b, hb⟩ := e.surjective ⟨u, h⟩
    exact ⟨b, congrArg Subtype.val hb⟩
  have hterm (b : ℕ × Bool) : term (i b) = (a b.1 : ℂ) := by
    have hb : ∀ w : S, (y (i b)).val.2 w ∈ w.val.adicCompletionIntegers ℚ :=
      (hcut (i b)).mpr (e b).property
    have hy : sIdeleNorm ℚ S (y (i b)) = sIdeleNorm ℚ S g := rat_ideleNorm_sUnit_mul S g (i b)
    have hn := onePrime_norm_eq p (y (i b))
    rw [hy, show ‖(y (i b)).val.2 v‖ = _ from he b, zpow_neg, zpow_natCast] at hn
    have hp : (0 : ℝ) < p.val := by exact_mod_cast p.property.pos
    have hreal : ‖(y (i b)).val.1 Rat.infinitePlace‖ = r * (p.val : ℝ) ^ b.1 := by
      change r = _ at hn
      rw [hn, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hp.ne'), mul_one]
    change test S (Multiplicative.ofAdd (y (i b)).val) =
      (Real.exp (-Real.pi * (p.val : ℝ) ^ (2 * b.1) * r ^ 2) : ℂ)
    rw [test_apply, ite_eq_left hb, hreal, Nat.mul_comm 2 b.1, pow_mul, mul_pow]
    congr 2
    ring
  have hs : Summable term :=
    ((sLocalAdelicTheta_hasSumUniformlyOn ℚ S (test S) {g} isCompact_singleton).hasSum
      (mem_singleton g)).summable
  have hprod : Summable (fun b : ℕ × Bool ↦ (a b.1 : ℂ)) :=
    (hs.comp_injective hi).congr hterm
  change Summable a ∧ _
  refine ⟨?_, ?_⟩
  · have h := hprod.comp_injective (show Injective (fun n : ℕ ↦ (n, false))
        from fun _ _ h ↦ congrArg Prod.fst h)
    exact (Complex.hasSum_re h.hasSum).summable
  · change (∑' u, term u) = 2 * ∑' n, (a n : ℂ)
    rw [← hi.tsum_eq hsupport, tsum_congr hterm, hprod.tsum_prod]
    simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_bool,
      nsmul_eq_mul, Nat.cast_ofNat, tsum_mul_left]

/-- Paper: Example 8.1.2.5, p. 406. The series for the radial profile converges
at positive r and gives the orbit sum at the representative `(r,1)`. -/
theorem onePrimeOrbit (p : Nat.Primes) (t : ℝ≥0ˣ) :
    let r := (t.val : ℝ)
    Summable (fun n : ℕ ↦ Real.exp (-Real.pi * (p.val : ℝ) ^ (2 * n) * r ^ 2)) ∧
      sLocalAdelicThetaOnClasses ℚ (Sₚ p) (test (Sₚ p)) (sIdeleQuotientNormSection ℚ (Sₚ p) t) =
        onePrimeProfile p r := by
  let S := Sₚ p
  let a := Units.map (adeleProjection ℚ S).toMonoidHom (canonicalIdeleNormSection ℚ t)
  have ha : sIdeleNorm ℚ (Sₚ p) a = t := by
    rw [← sIdeleQuotientNorm_mk, ← sIdeleQuotientNormSection_apply]
    exact sIdeleQuotientNormSection_rightInverse ℚ S t
  rw [sIdeleQuotientNormSection_apply, sLocalAdelicThetaOnClasses_mk]
  simpa only [ha] using onePrime_orbit_at_idele p a

private theorem onePrime_orbit_at_class (p : Nat.Primes) (g : SIdeleQuotient ℚ (Sₚ p)) :
    sLocalAdelicThetaOnClasses ℚ (Sₚ p) (test (Sₚ p)) g =
      onePrimeProfile p ((normQ (Sₚ p)) g) := by
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective g
  rw [sLocalAdelicThetaOnClasses_mk]
  change _ = onePrimeProfile p ((sIdeleQuotientNorm ℚ (Sₚ p) (QuotientGroup.mk a)).val : ℝ)
  rw [sIdeleQuotientNorm_mk]
  exact (onePrime_orbit_at_idele p a).2

/-- Paper: Example 8.1.2.5, p. 406. The orbit sum is invariant under the
norm-one group. -/
theorem onePrimeInvariant (p : Nat.Primes) (g : SIdeleQuotient ℚ (Sₚ p))
    (k : (sIdeleQuotientNorm ℚ (Sₚ p)).ker) :
    let θ := sLocalAdelicThetaOnClasses ℚ (Sₚ p) (test (Sₚ p))
    θ (k.val * g) = θ g := by
  have hk : sIdeleQuotientNorm ℚ (Sₚ p) (k.val * g) = sIdeleQuotientNorm ℚ (Sₚ p) g := by
    rw [map_mul, show sIdeleQuotientNorm ℚ (Sₚ p) k.val = 1 from k.property, one_mul]
  exact (onePrime_orbit_at_class p (k.val * g)).trans
    ((congrArg (fun t : ℝ≥0ˣ ↦ onePrimeProfile p (t.val : ℝ)) hk).trans
      (onePrime_orbit_at_class p g).symm)

/-- Paper: Example 8.1.2.5, p. 406. Haar probability averaging on a norm fibre
returns the radial profile itself. -/
theorem onePrimeAverage (p : Nat.Primes) (g : SIdeleQuotient ℚ (Sₚ p)) :
    let μ := sLocalNormOneQuotientMeasure ℚ (Sₚ p)
    (∫ k : (sIdeleQuotientNorm ℚ (Sₚ p)).ker,
      sLocalAdelicThetaOnClasses ℚ (Sₚ p) (test (Sₚ p)) (k.val * g) ∂((μ univ)⁻¹ • μ)) =
      onePrimeProfile p ((normQ (Sₚ p)) g) := by
  let μ := sLocalNormOneQuotientMeasure ℚ (Sₚ p)
  have hcompact : CompactSpace (sIdeleQuotientNorm ℚ (Sₚ p)).ker :=
    isCompact_iff_compactSpace.mp
      ((isProperMap_sIdeleQuotientNorm ℚ (Sₚ p)).isCompact_preimage
        (isCompact_singleton (x := 1)))
  have hfinite : μ univ ≠ ⊤ := isCompact_univ.measure_lt_top.ne
  have hnonzero : μ univ ≠ 0 := Measure.measure_univ_ne_zero.mpr (NeZero.ne μ)
  calc
    _ = ∫ _k, onePrimeProfile p ((normQ (Sₚ p)) g) ∂((μ univ)⁻¹ • μ) :=
      integral_congr_ae (.of_forall fun k ↦
        (onePrimeInvariant p g k).trans (onePrime_orbit_at_class p g))
    _ = _ := by
      simp only [integral_const, measureReal_def, smul_apply, smul_eq_mul,
        ENNReal.inv_mul_cancel hnonzero hfinite, ENNReal.toReal_one, one_smul]

/-- Paper: Example 8.1.2.5, p. 406. Using the original fibre measure multiplies
the radial profile by the mass of the norm-one group. -/
theorem onePrimeIntegral (p : Nat.Primes) (g : SIdeleQuotient ℚ (Sₚ p)) :
    sLocalHomogeneousAdelicTheta ℚ (Sₚ p) 1 (test (Sₚ p)) g =
      (mass (Sₚ p) : ℂ) * onePrimeProfile p ((normQ (Sₚ p)) g) := by
  rw [sLocalHomogeneousAdelicTheta_apply]
  calc
    _ = ∫ _k, onePrimeProfile p ((normQ (Sₚ p)) g)
        ∂sLocalNormOneQuotientMeasure ℚ (Sₚ p) := by
      refine integral_congr_ae (.of_forall fun k ↦ ?_)
      simp only [PontryaginDual.one_apply, Circle.coe_one, mul_one, mul_comm g k.val]
      exact (onePrimeInvariant p g k).trans (onePrime_orbit_at_class p g)
    _ = _ := by rw [integral_const, Complex.real_smul]

/-- Paper: Example 8.1.2.5, p. 406. The meromorphic expression for `Mh` is the
real gamma factor divided by `1-p^(-s)`. -/
def onePrimeTransform (p : Nat.Primes) (s : ℂ) : ℂ :=
  Complex.Gammaℝ s / (1 - (p.val : ℂ) ^ (-s))

private theorem primeReal_one_lt (p : Nat.Primes) : 1 < (p.val : ℝ) := by
  exact_mod_cast p.property.one_lt

/-- Paper: Example 8.1.2.5, p. 406. On the right half-plane the radial Mellin
integral converges and equals the stated meromorphic expression. -/
theorem onePrimeMellin (p : Nat.Primes) (s : ℂ) (hs : 0 < s.re) :
    MellinConvergent (onePrimeProfile p) s ∧ mellin (onePrimeProfile p) s = onePrimeTransform p s := by
  let a : ℝ := p.val
  have ha : 1 < a := primeReal_one_lt p
  have ha₀ : 0 < a := zero_lt_one.trans ha
  let G (r : ℝ) : ℂ := Real.exp (-Real.pi * r ^ 2)
  let F (n : ℕ) (r : ℝ) : ℂ := (r : ℂ) ^ (s - 1) * G (a ^ n * r)
  let μ := volume.restrict (Ioi (0 : ℝ))
  have hG : MellinConvergent G s := by
    have hcont : Continuous G := by unfold G; fun_prop
    refine (mellin_convergent_iff_norm Subset.rfl measurableSet_Ioi
      hcont.aestronglyMeasurable).mpr ?_
    simpa only [G, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le] using
      integrableOn_rpow_mul_exp_neg_mul_sq Real.pi_pos (by linarith : -1 < s.re - 1)
  have hF (n : ℕ) : Integrable (F n) μ :=
    (MellinConvergent.comp_mul_left (pow_pos ha₀ n)).mpr hG
  -- Scaling the absolute integrals gives the real geometric ratio.
  let A (r : ℝ) := r ^ (s.re - 1) * Real.exp (-Real.pi * r ^ 2)
  have hnorm (n : ℕ) : (∫ r, ‖F n r‖ ∂μ) =
      (a ^ (-s.re)) ^ n * (∫ r, A r ∂μ) := by
    have hb : 0 < a ^ n := pow_pos ha₀ n
    calc
      _ = ∫ r in Ioi (0 : ℝ), (a ^ n) ^ (1 - s.re) * A (a ^ n * r) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
        simp only [F, G, A, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hr,
          Complex.sub_re, Complex.one_re, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        rw [Real.mul_rpow hb.le (le_of_lt hr), ← mul_assoc, ← mul_assoc, ← Real.rpow_add hb,
          show 1 - s.re + (s.re - 1) = 0 by ring, Real.rpow_zero, one_mul]
      _ = _ := by
        rw [integral_const_mul, integral_comp_mul_left_Ioi A 0 hb, mul_zero, smul_eq_mul,
          ← mul_assoc, ← Real.rpow_neg_one, ← Real.rpow_add hb,
          show 1 - s.re + (-1) = -s.re by ring,
          ← Real.rpow_natCast_mul ha₀.le, mul_comm (n : ℝ) (-s.re),
          Real.rpow_mul_natCast ha₀.le (-s.re) n]
  have hratio : ‖(p.val : ℂ) ^ (-s)‖ < 1 := by
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos ha₀, Complex.neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg ha (neg_neg_of_pos hs)
  have hsum : Summable (fun n ↦ ∫ r, ‖F n r‖ ∂μ) := by
    simp only [hnorm]
    apply Summable.mul_right
    exact summable_geometric_of_lt_one (Real.rpow_nonneg ha₀.le _)
      (Real.rpow_lt_one_of_one_lt_of_neg ha (neg_neg_of_pos hs))
  have hsumIntegrable : Integrable (fun r ↦ ∑' n, F n r) μ := by
    refine ⟨.tsum (fun n ↦ (hF n).aestronglyMeasurable), hasFiniteIntegral_iff_eNorm.mpr ?_⟩
    refine (lintegral_mono fun r ↦ eNorm_tsum_le_tsum_eNorm).trans_lt ?_
    rw [lintegral_tsum (fun n ↦ (hF n).aestronglyMeasurable.aemeasurable.eNorm)]
    simp_rw [← ofReal_integral_norm_eq_lintegral_eNorm (hF _)]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _) hsum]
    exact ENNReal.ofReal_lt_top
  have hprofile (r : ℝ) : (r : ℂ) ^ (s - 1) * onePrimeProfile p r = 2 * ∑' n, F n r := by
    have harg (n : ℕ) : -Real.pi * (a ^ n * r) ^ 2 =
        -Real.pi * a ^ (2 * n) * r ^ 2 := by rw [mul_pow, mul_comm 2 n, pow_mul]; ring
    simp only [onePrimeProfile, F, G, harg, ← tsum_mul_left, mul_left_comm _ (2 : ℂ)]
    rfl
  constructor
  · change Integrable (fun r : ℝ ↦ (r : ℂ) ^ (s - 1) * onePrimeProfile p r) μ
    simp_rw [hprofile]
    exact hsumIntegrable.const_mul 2
  · simp only [mellin, smul_eq_mul, hprofile]
    rw [integral_const_mul, ← integral_tsum_of_summable_integral_norm hF hsum]
    have hterm (n : ℕ) : (∫ r, F n r ∂μ) = ((p.val : ℂ) ^ (-s)) ^ n * (2⁻¹ * Complex.Gammaℝ s) := by
      change mellin (fun r ↦ G (a ^ n * r)) s = _
      rw [mellin_comp_mul_left G s (pow_pos ha₀ n), mellin_gaussian Real.pi_pos hs,
        ← neg_div, ← Complex.Gammaℝ_def, smul_eq_mul]
      simp only [a, Complex.ofReal_pow, Complex.ofReal_natCast,
        ← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul]
    simp_rw [hterm]
    rw [tsum_mul_right, tsum_geometric_of_norm_lt_one hratio, onePrimeTransform, div_eq_mul_inv]
    ring

/-- Paper: Example 8.1.2.5, p. 406. The same Haar mass multiplies the Mellin
transform in the unnormalized convention. -/
theorem onePrimeIntegral_mellin (p : Nat.Primes) (s : ℂ) (hs : 0 < s.re) :
    sLocalIdelicZFunction (test (Sₚ p))
      (quasiCharacterNormTwist (G := SIdeleQuotient ℚ (Sₚ p)) (sIdeleQuotientNorm ℚ (Sₚ p))
        (isProperMap_sIdeleQuotientNorm ℚ (Sₚ p)).continuous 1 s) =
      (mass (Sₚ p) : ℂ) * onePrimeTransform p s := by
  let S := Sₚ p
  let m := sIdeleQuotientNorm ℚ S
  let hm := (isProperMap_sIdeleQuotientNorm ℚ S).continuous
  let c := quasiCharacterNormTwist m hm 1 s
  let circleToComplex : Circle →ₜ* ℂ := ⟨Circle.coeHom, continuous_subtype_val⟩
  have hc : ∃ (χ : PontryaginDual (SIdeleQuotient ℚ S)) (z : ℂ), 0 < z.re ∧
      c = quasiCharacterNormTwist m hm (circleToComplex.comp χ) z := ⟨1, s, hs, rfl⟩
  let q := Units.map (adeleProjection ℚ S).toMonoidHom
  have hq : Continuous q := (continuous_fst.prodMk (continuous_pi fun v : S ↦
    (RestrictedProduct.continuous_eval v.val).comp continuous_snd)).units_map _
  let τ : ℝ≥0ˣ →ₜ* (SAdeleRing ℚ S)ˣ :=
    ⟨q.comp (canonicalIdeleNormSection ℚ), hq.comp (canonicalIdeleNormSection_continuous ℚ)⟩
  have hτ (t : ℝ≥0ˣ) : m (QuotientGroup.mk (τ t)) = t := by
    change m (QuotientGroup.mk (q (canonicalIdeleNormSection ℚ t))) = t
    rw [← sIdeleQuotientNormSection_apply]
    exact sIdeleQuotientNormSection_rightInverse ℚ S t
  have hradial : sLocalThetaMellinIntegral (test S) c =
      sLocalRadialMellinIntegral τ (test S) 1 s :=
    (sLocalRadialMellinIntegral_eq_theta τ hτ (test S) 1 s hs).symm
  change sLocalIdelicZFunction (test S) c = (mass S : ℂ) * onePrimeTransform p s
  rw [sLocalIdelicZFunction_eq_integral (test S) hc,
    ← sLocalThetaMellinIntegral_eq_zeta (test S) hc,
    hradial,
    ← (onePrimeMellin p s hs).2]
  let e : ℝ ≃ₜ ℝ≥0ˣ := Real.expOrderIso.toHomeomorph.trans (Nonneg.unitsHomeomorphPos ℝ).symm
  let : BorelSpace ℝ≥0ˣ := borelSpace_units_of_continuousInv₀ ℝ≥0
  have he (x : ℝ) : ((e x).val : ℝ) = Real.exp x := rfl
  have hmeasure : positiveRealHaar = volume.map e := by
    apply congrArg (fun f : ℝ → ℝ≥0ˣ ↦ volume.map f)
    funext x
    apply Units.ext
    apply NNReal.eq
    exact Real.coe_toNNReal _ (Real.exp_pos x).le
  unfold sLocalRadialMellinIntegral
  rw [hmeasure, e.measurableEmbedding.integral_map, mellin, ← integral_comp_exp, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  have hchar : c (QuotientGroup.mk (τ (e x))) = (Real.exp x : ℂ) ^ s := by
    change (1 : ℂ) *
      (((m (QuotientGroup.mk (τ (e x)))).val : ℝ) : ℂ) ^ s = _
    simp only [hτ, he, one_mul]
  change sLocalHomogeneousAdelicTheta ℚ S 1 (test S) (QuotientGroup.mk (τ (e x))) *
    c (QuotientGroup.mk (τ (e x))) = _
  have htheta := onePrimeIntegral p (QuotientGroup.mk (τ (e x)))
  change sLocalHomogeneousAdelicTheta ℚ S 1 (test S) (QuotientGroup.mk (τ (e x))) =
      (mass S : ℂ) * onePrimeProfile p ((m (QuotientGroup.mk (τ (e x)))).val : ℝ) at htheta
  rw [htheta, hτ, he]
  change (mass S : ℂ) * onePrimeProfile p (Real.exp x) * c (QuotientGroup.mk (τ (e x))) =
    (mass S : ℂ) * (Real.exp x • ((Real.exp x : ℂ) ^ (s - 1) • onePrimeProfile p (Real.exp x)))
  rw [hchar, Complex.real_smul, smul_eq_mul,
    Complex.cpow_sub _ _ (Complex.ofReal_ne_zero.mpr (Real.exp_pos x).ne'), Complex.cpow_one]
  field_simp [Complex.ofReal_ne_zero.mpr (Real.exp_pos x).ne']

private theorem primeCpow_neg_eq_exp (p : Nat.Primes) (s : ℂ) :
    (p.val : ℂ) ^ (-s) = Complex.exp (-s * (Real.log p.val : ℂ)) := by
  have hp : 0 < (p.val : ℝ) := zero_lt_one.trans (primeReal_one_lt p)
  rw [← Complex.ofReal_natCast, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hp.ne'),
    ← Complex.ofReal_log hp.le, mul_comm]

/-- Paper: Example 8.1.2.5, p. 406. The linear term of the Euler denominator
at zero is `s log p`. -/
theorem denominatorExpansion (p : Nat.Primes) :
    (fun s : ℂ ↦ (1 - (p.val : ℂ) ^ (-s)) - s * Real.log p.val)
      =O[𝓝 0] (fun s : ℂ ↦ s ^ 2) := by
  let L : ℂ := Real.log p.val
  have ht : Tendsto (fun s : ℂ ↦ -s * L) (𝓝 0) (𝓝 0) := by
    simpa only [neg_zero, zero_mul] using
      (show ContinuousAt (fun s : ℂ ↦ -s * L) 0 by fun_prop).tendsto
  have hsmall : ∀ᶠ s : ℂ in 𝓝 0, ‖-s * L‖ ≤ 1 := by
    exact (ht.norm.eventually (eventually_lt_nhds (by simp : ‖(0 : ℂ)‖ < 1))).mono
      fun _ h ↦ h.le
  refine IsBigO.of_bound (‖L‖ ^ 2) ?_
  filter_upwards [hsmall] with s hs
  have he : (1 : ℂ) - Complex.exp (-s * L) - s * L =
      -(Complex.exp (-s * L) - 1 - (-s * L)) := by ring
  rw [primeCpow_neg_eq_exp, he, norm_neg, norm_pow]
  calc
    _ ≤ ‖-s * L‖ ^ 2 := Complex.norm_exp_sub_one_sub_id_le hs
    _ = _ := by rw [norm_mul, norm_neg, mul_pow, mul_comm]

private theorem gammaReal_analyticAt {z : ℂ} (hz : Complex.Gammaℝ z ≠ 0) :
    AnalyticAt ℂ Complex.Gammaℝ z := by
  have h := (Complex.differentiable_Gammaℝ_inv.analyticAt z).inv (inv_ne_zero hz)
  simpa only [Pi.inv_def, inv_inv] using h

local notation "gammaNumerator" => (fun s : ℂ ↦ 2 * (Real.pi : ℂ) * Complex.Gammaℝ (s + 2))

private theorem gammaNumerator_analyticAt_zero : AnalyticAt ℂ gammaNumerator 0 :=
  analyticAt_const.mul
    ((gammaReal_analyticAt (Complex.Gammaℝ_ne_zero_of_re_pos (by norm_num :
      0 < ((0 : ℂ) + 2).re))).comp (f := fun s : ℂ ↦ s + 2) (by fun_prop))

private theorem gammaNumerator_zero : gammaNumerator 0 = 2 := by
  change 2 * (Real.pi : ℂ) * Complex.Gammaℝ (0 + 2) = 2
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [zero_add, Complex.Gammaℝ_def, show -(2 : ℂ) / 2 = -1 by norm_num, Complex.cpow_neg_one,
    show (2 : ℂ) / 2 = 1 by norm_num, Complex.Gamma_one, mul_one, mul_assoc, mul_inv_cancel₀ hπ,
    mul_one]

private theorem gammaReal_eq_div (s : ℂ) : Complex.Gammaℝ s = gammaNumerator s / s := by
  rcases eq_or_ne s 0 with rfl | hs
  · rw [div_zero]
    exact Complex.Gammaℝ_eq_zero_iff.mpr ⟨0, by simp⟩
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  change Complex.Gammaℝ s = 2 * (Real.pi : ℂ) * Complex.Gammaℝ (s + 2) / s
  rw [Complex.Gammaℝ_add_two hs]
  field_simp

/-- Paper: Example 8.1.2.5, p. 406. The gamma factor is `2/s + O(1)` at zero. -/
theorem gammaPrincipalPart :
    (fun s : ℂ ↦ Complex.Gammaℝ s - 2 / s) =O[𝓝[≠] 0] (fun _ : ℂ ↦ (1 : ℝ)) := by
  have h := (gammaNumerator_analyticAt_zero.dslope 0).continuousAt.tendsto
  refine ((h.mono_left nhdsWithin_le_nhds).isBigO_one ℝ).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs₀ : s ≠ 0 := hs
  have hfactor : s * dslope gammaNumerator 0 s = gammaNumerator s - 2 := by
    simpa only [sub_zero, smul_eq_mul, gammaNumerator_zero] using
      sub_smul_dslope gammaNumerator 0 s
  rw [gammaReal_eq_div s, ← sub_div, ← hfactor, mul_comm s, mul_div_cancel_right₀ _ hs₀]

local notation "primeDenominator" p => (fun s : ℂ ↦ 1 - ((Subtype.val (p : Nat.Primes) : ℕ) : ℂ) ^ (-s))

private theorem primeLog_pos (p : Nat.Primes) : 0 < Real.log p.val :=
  Real.log_pos (primeReal_one_lt p)

private theorem primeDenominator_hasDerivAt (p : Nat.Primes) (z : ℂ) :
    HasDerivAt (primeDenominator p) ((p.val : ℂ) ^ (-z) * Real.log p.val) z := by
  simpa only [primeCpow_neg_eq_exp, Pi.neg_apply, neg_one_mul, one_mul, mul_neg, neg_mul, neg_neg] using
    (((hasDerivAt_id' z).neg.mul_const (Real.log p.val : ℂ)).cexp.const_sub 1)

private theorem primeDenominator_analyticAt (p : Nat.Primes) (z : ℂ) :
    AnalyticAt ℂ (primeDenominator p) z :=
  (show Differentiable ℂ (primeDenominator p) from fun w ↦
    (primeDenominator_hasDerivAt p w).differentiableAt).analyticAt z

private theorem primeDenominator_factor (p : Nat.Primes) {z : ℂ}
    (hz : (primeDenominator p) z = 0) (s : ℂ) :
    (primeDenominator p) s = (s - z) * dslope (primeDenominator p) z s := by
  simpa only [smul_eq_mul, hz, sub_zero] using (sub_smul_dslope (primeDenominator p) z s).symm

private theorem primeDenominator_dslope_at_root (p : Nat.Primes) {z : ℂ}
    (hz : (primeDenominator p) z = 0) :
    dslope (primeDenominator p) z z = (Real.log p.val : ℂ) := by
  have hc : (p.val : ℂ) ^ (-z) = 1 := (sub_eq_zero.mp hz).symm
  rw [dslope_same, (primeDenominator_hasDerivAt p z).deriv, hc, one_mul]

private theorem primeDenominator_zero (p : Nat.Primes) : (primeDenominator p) 0 = 0 := by
  simp

private theorem onePrimeTransform_div_sq (p : Nat.Primes) :
    onePrimeTransform p = fun s ↦ (gammaNumerator s / dslope (primeDenominator p) 0 s) / s ^ 2 := by
  funext s
  change Complex.Gammaℝ s / (primeDenominator p) s = _
  rw [gammaReal_eq_div s, primeDenominator_factor p (primeDenominator_zero p) s, sub_zero,
    div_div, div_div]
  congr 1
  ring

private theorem onePrimeNumerator_analyticAt (p : Nat.Primes) :
    AnalyticAt ℂ (fun s ↦ gammaNumerator s / dslope (primeDenominator p) 0 s) 0 :=
  gammaNumerator_analyticAt_zero.div ((primeDenominator_analyticAt p 0).dslope 0)
    (by rw [primeDenominator_dslope_at_root p (primeDenominator_zero p)]
        exact Complex.ofReal_ne_zero.mpr (primeLog_pos p).ne')

private theorem meromorphicOrderAt_of_analytic_ne_zero {f : ℂ → ℂ} {z : ℂ}
    (hf : AnalyticAt ℂ f z) (hz : f z ≠ 0) : meromorphicOrderAt f z = 0 := by
  rw [hf.meromorphicOrderAt_eq, hf.analyticOrderAt_eq_zero.mpr hz]
  rfl

/-- Paper: Example 8.1.2.5, p. 406. The one-prime transform has a double pole
at zero. -/
theorem onePrimeOrder_zero (p : Nat.Primes) :
    meromorphicOrderAt (onePrimeTransform p) 0 = -2 := by
  have hA := onePrimeNumerator_analyticAt p
  have hA₀ : gammaNumerator 0 / dslope (primeDenominator p) 0 0 ≠ 0 := by
    rw [gammaNumerator_zero, primeDenominator_dslope_at_root p (primeDenominator_zero p)]
    exact div_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr (primeLog_pos p).ne')
  rw [onePrimeTransform_div_sq p]
  change meromorphicOrderAt
    ((fun s ↦ gammaNumerator s / dslope (primeDenominator p) 0 s) / (id : ℂ → ℂ) ^ 2) 0 = _
  rw [meromorphicOrderAt_div hA.meromorphicAt (analyticAt_id.pow 2).meromorphicAt,
    meromorphicOrderAt_of_analytic_ne_zero hA hA₀,
    meromorphicOrderAt_pow analyticAt_id.meromorphicAt, meromorphicOrderAt_id]
  norm_num

/-- Paper: Example 8.1.2.5, p. 406. Its coefficient at exponent minus two
equals `2 / log p`. -/
theorem onePrimeLeading (p : Nat.Primes) :
    complexResidue (fun s ↦ s * onePrimeTransform p s) 0 = 2 / (Real.log p.val : ℂ) := by
  have he : (fun s ↦ s * onePrimeTransform p s) =
      (fun s ↦ (gammaNumerator s / dslope (primeDenominator p) 0 s) / (s - 0)) := by
    funext s
    rw [onePrimeTransform_div_sq p, sub_zero]
    dsimp only
    by_cases hs : s = 0
    · simp [hs]
    · rw [pow_two, ← div_div, ← mul_div_assoc, ← mul_div_assoc, mul_div_cancel_left₀ _ hs]
  rw [he, complexResidue_div_sub (onePrimeNumerator_analyticAt p), gammaNumerator_zero,
    primeDenominator_dslope_at_root p (primeDenominator_zero p)]

/-- Paper: Example 8.1.2.5, p. 406. The imaginary-axis poles are indexed by
`zₖ = 2πik / log p`. -/
def pole (p : Nat.Primes) (k : ℤ) : ℂ :=
  2 * Real.pi * Complex.I * k / Real.log p.val

private theorem primeDenominator_eq_zero_iff (p : Nat.Primes) (z : ℂ) :
    (primeDenominator p) z = 0 ↔ ∃ k : ℤ, z = pole p k := by
  have hL : (Real.log p.val : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (primeLog_pos p).ne'
  change 1 - (p.val : ℂ) ^ (-z) = 0 ↔ _
  rw [sub_eq_zero, eq_comm, primeCpow_neg_eq_exp, Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨-k, (eq_div_iff hL).mpr ?_⟩
    simp only [Int.cast_neg]
    linear_combination -hk
  · rintro ⟨k, hk⟩
    refine ⟨-k, ?_⟩
    have h : z * (Real.log p.val : ℂ) = 2 * Real.pi * Complex.I * (k : ℂ) :=
      (eq_div_iff hL).mp hk
    simp only [Int.cast_neg]
    linear_combination -h

private theorem primeDenominator_order_at_root (p : Nat.Primes) {z : ℂ}
    (hz : (primeDenominator p) z = 0) :
    meromorphicOrderAt (primeDenominator p) z = 1 := by
  have ha := primeDenominator_analyticAt p z
  have hder : deriv (primeDenominator p) z ≠ 0 := by
    rw [← dslope_same, primeDenominator_dslope_at_root p hz]
    exact Complex.ofReal_ne_zero.mpr (primeLog_pos p).ne'
  rw [ha.meromorphicOrderAt_eq, ha.analyticOrderAt_eq_one_of_zero_deriv_ne_zero hz hder]
  rfl

private theorem gammaReal_ne_zero_of_imaginary {z : ℂ} (hre : z.re = 0) (hz : z ≠ 0) :
    Complex.Gammaℝ z ≠ 0 := by
  intro h
  obtain ⟨n, hn⟩ := Complex.Gammaℝ_eq_zero_iff.mp h
  have hn' : z = ((-(2 * (n : ℝ)) : ℝ) : ℂ) := by exact_mod_cast hn
  have hnre : 0 = -(2 * (n : ℝ)) := by
    simpa only [hre, Complex.ofReal_re] using congrArg Complex.re hn'
  have hzero : n = 0 := by exact_mod_cast (show (n : ℝ) = 0 by linarith)
  exact hz (by simpa only [hzero, Nat.cast_zero, mul_zero, neg_zero] using hn)

private theorem onePrimeOrder_of_imaginary_ne_zero (p : Nat.Primes) {z : ℂ}
    (hre : z.re = 0) (hz : z ≠ 0) :
    meromorphicOrderAt (onePrimeTransform p) z =
      -meromorphicOrderAt (primeDenominator p) z := by
  have hG := gammaReal_ne_zero_of_imaginary hre hz
  have ha := gammaReal_analyticAt hG
  change meromorphicOrderAt (Complex.Gammaℝ / (primeDenominator p)) z = _
  rw [meromorphicOrderAt_div ha.meromorphicAt (primeDenominator_analyticAt p z).meromorphicAt,
    meromorphicOrderAt_of_analytic_ne_zero ha hG, zero_sub]

/-- Paper: Example 8.1.2.5, p. 406. The imaginary-axis poles are precisely
the lattice points. -/
theorem onePrimePoles (p : Nat.Primes) (z : ℂ) (hz : z.re = 0) :
    meromorphicOrderAt (onePrimeTransform p) z < 0 ↔ ∃ k : ℤ, z = pole p k := by
  rw [← primeDenominator_eq_zero_iff]
  rcases eq_or_ne z 0 with rfl | hz₀
  · rw [onePrimeOrder_zero, primeDenominator_zero]
    exact iff_of_true (WithTop.coe_lt_coe.mpr (show (-2 : ℤ) < 0 by norm_num)) rfl
  rw [onePrimeOrder_of_imaginary_ne_zero p hz hz₀]
  by_cases h : (primeDenominator p) z = 0
  · rw [primeDenominator_order_at_root p h]
    exact iff_of_true (WithTop.coe_lt_coe.mpr (show (-1 : ℤ) < 0 by norm_num)) h
  · rw [meromorphicOrderAt_of_analytic_ne_zero (primeDenominator_analyticAt p z) h]
    simp [h]

private theorem pole_eq_imaginary (p : Nat.Primes) (k : ℤ) :
    pole p k = ((2 * Real.pi * (k : ℝ) / Real.log p.val : ℝ) : ℂ) * Complex.I := by
  unfold pole
  push_cast
  ring

private theorem pole_re (p : Nat.Primes) (k : ℤ) : (pole p k).re = 0 := by
  rw [pole_eq_imaginary, Complex.mul_I_re, Complex.ofReal_im, neg_zero]

private theorem pole_ne_zero (p : Nat.Primes) {k : ℤ} (hk : k ≠ 0) : pole p k ≠ 0 := by
  rw [pole_eq_imaginary]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (div_ne_zero
    (mul_ne_zero (by positivity) (Int.cast_ne_zero.mpr hk)) (primeLog_pos p).ne')) Complex.I_ne_zero

/-- Paper: Example 8.1.2.5, p. 406. Each nonzero lattice index gives a simple pole. -/
theorem onePrimeOrder_nonzero (p : Nat.Primes) (k : ℤ) (hk : k ≠ 0) :
    meromorphicOrderAt (onePrimeTransform p) (pole p k) = -1 := by
  have hz := (primeDenominator_eq_zero_iff p (pole p k)).mpr ⟨k, rfl⟩
  rw [onePrimeOrder_of_imaginary_ne_zero p (pole_re p k) (pole_ne_zero p hk),
    primeDenominator_order_at_root p hz]

/-- Paper: Example 8.1.2.5, p. 406. The coefficient of the oscillatory term at
a nonzero lattice pole `zₖ` is the real gamma factor at `zₖ` divided by `log p`. -/
def oscillatoryCoeff (p : Nat.Primes) (k : ℤ) : ℂ :=
  Complex.Gammaℝ (pole p k) / Real.log p.val

/-- Paper: Example 8.1.2.5, p. 406. Mellin inversion at a nonzero lattice
pole contributes its coefficient times `r^(-zₖ)`. -/
theorem onePrimeResidue_nonzero (p : Nat.Primes) (k : ℤ) (hk : k ≠ 0) (r : ℝ) (hr : 0 < r) :
    complexResidue (fun s : ℂ ↦ (r : ℂ) ^ (-s) * onePrimeTransform p s) (pole p k) =
      oscillatoryCoeff p k * (r : ℂ) ^ (-pole p k) := by
  let z := pole p k
  have hz : (primeDenominator p) z = 0 := (primeDenominator_eq_zero_iff p z).mpr ⟨k, rfl⟩
  have hL : (Real.log p.val : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (primeLog_pos p).ne'
  have hd := primeDenominator_dslope_at_root p hz
  let A (s : ℂ) := (r : ℂ) ^ (-s) * Complex.Gammaℝ s / dslope (primeDenominator p) z s
  have hp : AnalyticAt ℂ (fun s : ℂ ↦ (r : ℂ) ^ (-s)) z := by
    have hp' : Differentiable ℂ (fun s : ℂ ↦ (r : ℂ) ^ (-s)) :=
      differentiable_neg.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hr.ne'))
    exact hp'.analyticAt z
  have hA : AnalyticAt ℂ A z :=
    (hp.mul (gammaReal_analyticAt (gammaReal_ne_zero_of_imaginary (pole_re p k)
      (pole_ne_zero p hk)))).div ((primeDenominator_analyticAt p z).dslope z) (by rwa [hd])
  have he : (fun s ↦ (r : ℂ) ^ (-s) * onePrimeTransform p s) = fun s ↦ A s / (s - z) := by
    funext s
    change (r : ℂ) ^ (-s) * (Complex.Gammaℝ s / (primeDenominator p) s) =
      ((r : ℂ) ^ (-s) * Complex.Gammaℝ s / dslope (primeDenominator p) z s) / (s - z)
    rw [primeDenominator_factor p hz s, ← mul_div_assoc, div_div, mul_comm (s - z)]
  rw [he, complexResidue_div_sub hA]
  change (r : ℂ) ^ (-z) * Complex.Gammaℝ z / dslope (primeDenominator p) z z =
    (Complex.Gammaℝ z / Real.log p.val) * (r : ℂ) ^ (-z)
  rw [hd]
  ring

private theorem gammaReal_double_imaginary_norm (t : ℝ) :
    ‖Complex.Gammaℝ (((2 * t : ℝ) : ℂ) * Complex.I)‖ = ‖Complex.Gamma ((t : ℂ) * Complex.I)‖ := by
  let z := ((2 * t : ℝ) : ℂ) * Complex.I
  have hre : z.re = 0 := by simp [z]
  have hhalf : z / 2 = (t : ℂ) * Complex.I := by dsimp [z]; push_cast; ring
  change ‖Complex.Gammaℝ z‖ = _
  rw [Complex.Gammaℝ_def, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos,
    Complex.div_ofNat_re, Complex.neg_re, hre, neg_zero, zero_div, Real.rpow_zero, one_mul, hhalf]

private theorem gamma_imaginary_sq_mul (t : ℝ) (ht : t ≠ 0) :
    ‖Complex.Gamma ((t : ℂ) * Complex.I)‖ ^ 2 * (|t| * Real.sinh (Real.pi * |t|)) = Real.pi := by
  let z := (t : ℂ) * Complex.I
  have hz : z ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr ht) Complex.I_ne_zero
  have hconj : -z = (starRingEnd ℂ) z := by
    simp [z, map_mul, Complex.conj_I, mul_neg]
  have hconjNorm : ‖Complex.Gamma (-z)‖ = ‖Complex.Gamma z‖ := by
    rw [hconj, Complex.Gamma_conj, Complex.norm_conj]
  have hnorm : ‖z‖ = |t| := by simp [z, Real.norm_eq_abs]
  have hsin : ‖Complex.sin (Real.pi * z)‖ = Real.sinh (Real.pi * |t|) := by
    rw [show (Real.pi : ℂ) * z = ((Real.pi * t : ℝ) : ℂ) * Complex.I by
      simp only [z, Complex.ofReal_mul, mul_assoc]]
    rw [Complex.sin_mul_I, norm_mul, Complex.norm_I, mul_one, ← Complex.ofReal_sinh,
      Complex.norm_real, Real.norm_eq_abs, Real.abs_sinh, abs_mul, abs_of_pos Real.pi_pos]
  have hreflect := congrArg (fun w : ℂ ↦ ‖w‖) (Complex.Gamma_mul_Gamma_one_sub z)
  rw [show 1 - z = -z + 1 by ring, Complex.Gamma_add_one _ (neg_ne_zero.mpr hz)] at hreflect
  simp only [norm_mul, norm_neg, hnorm, hconjNorm, norm_div, hsin, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le] at hreflect
  have hpos : 0 < Real.sinh (Real.pi * |t|) :=
    Real.sinh_pos_iff.mpr (mul_pos Real.pi_pos (abs_pos.mpr ht))
  change ‖Complex.Gamma z‖ ^ 2 * (|t| * Real.sinh (Real.pi * |t|)) = Real.pi
  calc
    _ = (‖Complex.Gamma z‖ * (|t| * ‖Complex.Gamma z‖)) * Real.sinh (Real.pi * |t|) := by ring
    _ = _ := by rw [hreflect, div_mul_cancel₀ _ hpos.ne']

/-- Paper: Example 8.1.2.5, p. 406. The gamma coefficients decay exponentially
with the absolute value of the nonzero lattice index. -/
theorem oscillatoryCoeff_decay (p : Nat.Primes) :
    ∃ C > (0 : ℝ), ∃ c > (0 : ℝ), ∀ k : ℤ, k ≠ 0 →
      ‖oscillatoryCoeff p k‖ ≤ C * Real.exp (-c * |(k : ℝ)|) := by
  let L := Real.log p.val
  have hL : 0 < L := primeLog_pos p
  let a := Real.pi / L
  have ha : 0 < a := div_pos Real.pi_pos hL
  -- Every nonzero lattice index gives an absolute Gamma argument of at least `a`.
  let B := (1 - Real.exp (-(2 * Real.pi * a))) / 2
  have hB : 0 < B := by
    apply half_pos
    exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity)))
  let K := Real.sqrt (Real.pi / (a * B))
  have hK : 0 < K := Real.sqrt_pos_of_pos (by positivity)
  refine ⟨K / L, div_pos hK hL, Real.pi * a / 2, by positivity, ?_⟩
  intro k hk
  let t : ℝ := a * k
  have ht : |t| = a * |(k : ℝ)| := by simp only [t, abs_mul, abs_of_pos ha]
  have hk₁ : 1 ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
  have hta : a ≤ |t| := by
    rw [ht]
    exact le_mul_of_one_le_right ha.le hk₁
  have ht₀ : t ≠ 0 := abs_pos.mp (ha.trans_le hta)
  have hpole : pole p k = ((2 * t : ℝ) : ℂ) * Complex.I := by
    rw [pole_eq_imaginary]
    congr 2
    dsimp [t, a, L]
    ring
  have hsin : B * Real.exp (Real.pi * |t|) ≤ Real.sinh (Real.pi * |t|) := by
    have hmono : Real.exp (-(2 * Real.pi * |t|)) ≤ Real.exp (-(2 * Real.pi * a)) :=
      Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hta (by positivity)))
    calc
      _ ≤ (1 - Real.exp (-(2 * Real.pi * |t|))) / 2 * Real.exp (Real.pi * |t|) := by
        dsimp only [B]
        gcongr
      _ = _ := by
        rw [Real.sinh_eq]
        have he : Real.exp (-(2 * Real.pi * |t|)) * Real.exp (Real.pi * |t|) =
            Real.exp (-(Real.pi * |t|)) := by rw [← Real.exp_add]; congr 1; ring
        rw [div_mul_eq_mul_div₀, sub_mul, one_mul, he]
  have hden : (a * B) * Real.exp (Real.pi * |t|) ≤ |t| * Real.sinh (Real.pi * |t|) := by
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left hsin ha.le).trans (mul_le_mul_of_nonneg_right hta
      (Real.sinh_pos_iff.mpr (mul_pos Real.pi_pos (abs_pos.mpr ht₀))).le)
  have hgamma : ‖Complex.Gamma ((t : ℂ) * Complex.I)‖ ≤ K * Real.exp (-Real.pi * |t| / 2) := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    dsimp only [K]
    rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul,
      show (↑(2 : ℕ) : ℝ) * (-Real.pi * |t| / 2) = -(Real.pi * |t|) by push_cast; ring,
      Real.exp_neg, ← div_eq_mul_inv, div_div]
    refine (le_div_iff₀ (by positivity)).mpr ?_
    exact (mul_le_mul_of_nonneg_left hden (sq_nonneg _)).trans_eq (gamma_imaginary_sq_mul t ht₀)
  rw [oscillatoryCoeff, norm_div, Complex.norm_real, Real.norm_of_nonneg hL.le,
    hpole, gammaReal_double_imaginary_norm]
  calc
    _ ≤ K * Real.exp (-Real.pi * |t| / 2) / L := div_le_div_of_nonneg_right hgamma hL.le
    _ = _ := by
      rw [ht, show -Real.pi * (a * |(k : ℝ)|) / 2 = -(Real.pi * a / 2) * |(k : ℝ)| by ring]
      ring

/-- Paper: Example 8.1.2.5, p. 406. The nonzero pole contributions sum to a
function of the logarithmic coordinate `t = log r`. -/
def oscillation (p : Nat.Primes) (t : ℝ) : ℂ :=
  ∑' k : {k : ℤ // k ≠ 0}, oscillatoryCoeff p k * Complex.exp (-pole p k * t)

private theorem radial_cpow_eq_exp (r : ℝ) (hr : 0 < r) (s : ℂ) :
    (r : ℂ) ^ (-s) = Complex.exp (-s * Real.log r) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne'),
    ← Complex.ofReal_log hr.le, mul_comm]

private theorem oscillatorySummand_norm (p : Nat.Primes) (k : ℤ) (t : ℝ) :
    ‖oscillatoryCoeff p k * Complex.exp (-pole p k * t)‖ = ‖oscillatoryCoeff p k‖ := by
  rw [norm_mul, Complex.norm_exp]
  simp only [Complex.mul_re, Complex.neg_re, pole_re, neg_zero, zero_mul,
    Complex.ofReal_im, mul_zero, sub_zero, Real.exp_zero, mul_one]

private theorem summable_oscillatoryCoeff_norm (p : Nat.Primes) :
    Summable (fun k : {k : ℤ // k ≠ 0} ↦ ‖oscillatoryCoeff p k‖) := by
  obtain ⟨C, -, c, hc, h⟩ := oscillatoryCoeff_decay p
  have hg : Summable (fun k : ℤ ↦ Real.exp (-c * |(k : ℝ)|)) := by
    apply summable_int_iff_summable_nat_and_neg.mpr
    have hn : Summable (fun n : ℕ ↦ Real.exp (-c) ^ n) :=
      summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hc))
    constructor <;> simpa only [Int.cast_natCast, Int.cast_neg, abs_neg,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _), ← Real.exp_nat_mul, mul_comm] using hn
  exact ((hg.mul_left C).subtype (fun k : ℤ ↦ k ≠ 0)).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) (fun k ↦ h k k.property)

/-- Paper: Example 8.1.2.5, p. 406. The nonzero pole residues sum absolutely
to the oscillating term at `log r`. -/
theorem oscillation_hasSum (p : Nat.Primes) (r : ℝ) (hr : 0 < r) :
    HasSum (fun k : {k : ℤ // k ≠ 0} ↦
      complexResidue (fun s : ℂ ↦ (r : ℂ) ^ (-s) * onePrimeTransform p s) (pole p k))
      (oscillation p (Real.log r)) := by
  unfold oscillation
  have hs : Summable (fun k : {k : ℤ // k ≠ 0} ↦
      oscillatoryCoeff p k * Complex.exp (-pole p k * Real.log r)) :=
    (summable_oscillatoryCoeff_norm p).of_norm_bounded
      (fun k ↦ (oscillatorySummand_norm p k (Real.log r)).le)
  convert hs.hasSum using 1
  funext k
  rw [onePrimeResidue_nonzero p k k.property r hr, radial_cpow_eq_exp r hr]

/-- Paper: Example 8.1.2.5, p. 406. The sum is bounded on the entire logarithmic axis. -/
theorem oscillation_bounded (p : Nat.Primes) :
    ∃ C : ℝ, ∀ t, ‖oscillation p t‖ ≤ C := by
  refine ⟨∑' k : {k : ℤ // k ≠ 0}, ‖oscillatoryCoeff p k‖, fun t ↦ ?_⟩
  have he : (fun k : {k : ℤ // k ≠ 0} ↦
      ‖oscillatoryCoeff p k * Complex.exp (-pole p k * t)‖) =
      (fun k : {k : ℤ // k ≠ 0} ↦ ‖oscillatoryCoeff p k‖) := funext (fun k ↦ oscillatorySummand_norm p k t)
  unfold oscillation
  rw [← he]
  apply norm_tsum_le_tsum_norm
  rw [he]
  exact summable_oscillatoryCoeff_norm p

/-- Paper: Example 8.1.2.5, p. 406. The logarithmic period is `log p`. -/
theorem oscillation_periodic (p : Nat.Primes) : Periodic (oscillation p) (Real.log p.val) := by
  intro t
  unfold oscillation
  apply tsum_congr
  intro k
  have hL : (Real.log p.val : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (primeLog_pos p).ne'
  have hk : -pole p k * (Real.log p.val : ℂ) = ((-k.val : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [pole, neg_mul, div_mul_cancel₀ _ hL, Int.cast_neg]
    ring
  rw [Complex.ofReal_add, mul_add, Complex.exp_add, hk, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private theorem gaussian_geometric_bound (p : Nat.Primes) {a r : ℝ} (ha : 0 < a) (hr : a ≤ r)
    (n : ℕ) :
    Real.exp (-Real.pi * (p.val : ℝ) ^ (2 * n) * r ^ 2) ≤
      Real.exp (-Real.pi * a ^ 2) ^ n := by
  have hp : 2 ≤ p.val := p.property.two_le
  have hpow : n ≤ p.val ^ (2 * n) := by
    have hn : n ≤ 2 ^ n := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ]
        have hpos : 0 < 2 ^ n := by positivity
        omega
    exact hn.trans ((Nat.pow_le_pow_left hp _).trans
      (Nat.pow_le_pow_right p.property.pos (by omega)))
  have hSq : a ^ 2 ≤ r ^ 2 := by nlinarith [sq_nonneg (r - a), mul_nonneg ha.le (sub_nonneg.mpr hr)]
  have hproduct : (n : ℝ) * a ^ 2 ≤ (p.val : ℝ) ^ (2 * n) * r ^ 2 :=
    mul_le_mul (by exact_mod_cast hpow) hSq (sq_nonneg _) (by positivity)
  rw [← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  nlinarith [mul_le_mul_of_nonneg_left hproduct Real.pi_pos.le]

private theorem gaussian_geometric_summable {a : ℝ} (ha : 0 < a) :
    Summable (fun n : ℕ ↦ Real.exp (-Real.pi * a ^ 2) ^ n) :=
  summable_geometric_of_lt_one (Real.exp_pos _).le
    (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos Real.pi_pos) (sq_pos_of_pos ha)))

private theorem onePrimeSeries_summable (p : Nat.Primes) {r : ℝ} (hr : 0 < r) :
    Summable (fun n : ℕ ↦ (Real.exp (-Real.pi * (p.val : ℝ) ^ (2 * n) * r ^ 2) : ℂ)) :=
  (gaussian_geometric_summable hr).of_norm_bounded fun n ↦ by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact gaussian_geometric_bound p hr le_rfl n

/-- Paper: Example 8.1.2.5, p. 406. Subtracting the profile at `pr` leaves
only the first Gaussian summand. -/
theorem onePrimeDifference (p : Nat.Primes) (r : ℝ) (hr : 0 < r) :
    onePrimeProfile p r - onePrimeProfile p (p.val * r) = rad r := by
  have hshift (n : ℕ) :
      (p.val : ℝ) ^ (2 * n) * ((p.val : ℝ) * r) ^ 2 =
        (p.val : ℝ) ^ (2 * (n + 1)) * r ^ 2 := by
    rw [mul_add, mul_one, pow_add, mul_pow, mul_assoc]
  have htail : (fun n : ℕ ↦ (Real.exp (-Real.pi * (p.val : ℝ) ^ (2 * n) *
      ((p.val : ℝ) * r) ^ 2) : ℂ)) =
      (fun n : ℕ ↦ (Real.exp (-Real.pi * (p.val : ℝ) ^ (2 * (n + 1)) * r ^ 2) : ℂ)) := by
    funext n
    simp only [mul_assoc (-Real.pi), hshift]
  unfold onePrimeProfile
  rw [htail, (onePrimeSeries_summable p hr).tsum_eq_zero_add]
  simp only [mul_zero, pow_zero, mul_one, mul_add, add_sub_cancel_right]

private theorem onePrimeProfile_split (p : Nat.Primes) {r : ℝ} (hr : 0 < r) (n : ℕ) :
    onePrimeProfile p r = onePrimeProfile p ((p.val : ℝ) ^ n * r) +
      ∑ j ∈ Finset.range n, rad ((p.val : ℝ) ^ j * r) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hp : 0 < (p.val : ℝ) := by exact_mod_cast p.property.pos
    have h := onePrimeDifference p ((p.val : ℝ) ^ n * r) (mul_pos (pow_pos hp _) hr)
    rw [← mul_assoc, ← pow_succ'] at h
    rw [Finset.sum_range_succ, ih]
    linear_combination h

/-- Stop the telescoping sum at the first scale where the radius is at least one. -/
private theorem onePrimeProfile_centered_bound (p : Nat.Primes) :
    ∃ C : ℝ, ∀ r ∈ Ioo (0 : ℝ) 1,
      ‖onePrimeProfile p r - (2 * Real.log (1 / r) / Real.log p.val : ℝ)‖ ≤ C := by
  let q := (p.val : ℝ)
  have hq : 1 < q := by dsimp [q]; exact_mod_cast p.property.one_lt
  have hq₀ : 0 < q := zero_lt_one.trans hq
  let L := Real.log q
  have hL : 0 < L := primeLog_pos p
  let B := ∑' n : ℕ, Real.exp (-Real.pi * (1 : ℝ) ^ 2) ^ n
  refine ⟨2 * B + 2 * Real.pi * (q ^ 2 / (q ^ 2 - 1)) + 2, ?_⟩
  intro r hr
  let x := Real.log (1 / r) / L
  have hlog : Real.log (1 / r) = -Real.log r := by rw [one_div, Real.log_inv]
  have hx : 0 ≤ x := div_nonneg (by rw [hlog]; exact neg_nonneg.mpr (Real.log_nonpos hr.1.le hr.2.le)) hL.le
  let n := ⌈x⌉₊
  have hn1 : x ≤ n := Nat.le_ceil _
  have hn2 : (n : ℝ) < x + 1 := Nat.ceil_lt_add_one hx
  have hqr : 0 < q ^ n * r := mul_pos (pow_pos hq₀ _) hr.1
  have hscale : Real.log (q ^ n * r) = n * L + Real.log r := by
    rw [Real.log_mul (by positivity) hr.1.ne', Real.log_pow]
  have hxL : x * L = -Real.log r := by dsimp [x]; rw [div_mul_cancel₀ _ hL.ne', hlog]
  have hnorm : 1 ≤ q ^ n * r ∧ q ^ n * r ≤ q := by
    constructor
    · apply (Real.log_le_log_iff (by norm_num) hqr).mp
      rw [Real.log_one, hscale]
      linarith [mul_le_mul_of_nonneg_right hn1 hL.le]
    · apply (Real.log_le_log_iff hqr hq₀).mp
      rw [hscale]
      change _ ≤ L
      linarith [mul_le_mul_of_nonneg_right hn2.le hL.le]
  have htail : ‖onePrimeProfile p (q ^ n * r)‖ ≤ 2 * B := by
    unfold onePrimeProfile
    rw [norm_mul, Complex.norm_two]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    have hs := onePrimeSeries_summable p hqr
    refine (norm_tsum_le_tsum_norm hs.norm).trans ?_
    apply hs.norm.tsum_le_tsum _ (gaussian_geometric_summable zero_lt_one)
    intro j
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact gaussian_geometric_bound p zero_lt_one hnorm.1 j
  have hdelta (u : ℝ) : ‖rad u - 2‖ ≤ 2 * Real.pi * u ^ 2 := by
    have he : Real.exp (-Real.pi * u ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr Real.pi_pos.le) (sq_nonneg u))
    change ‖(2 : ℂ) * (Real.exp (-Real.pi * u ^ 2) : ℝ) - 2‖ ≤ _
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    linarith [Real.add_one_le_exp (-Real.pi * u ^ 2)]
  have hsum : (∑ j ∈ Finset.range n, (q ^ j * r) ^ 2) ≤ q ^ 2 / (q ^ 2 - 1) := by
    have hq2 : 1 < q ^ 2 := by nlinarith [sq_nonneg (q - 1)]
    calc
      _ = (∑ j ∈ Finset.range n, (q ^ 2) ^ j) * r ^ 2 := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j _
        rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm]
      _ = ((q ^ n * r) ^ 2 - r ^ 2) / (q ^ 2 - 1) := by
        rw [geom_sum_eq hq2.ne', ← mul_div_right_comm, mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm]
        ring
      _ ≤ _ := by
        apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr hq2.le)
        have hsq := mul_le_mul hnorm.2 hnorm.2 hqr.le hq₀.le
        nlinarith
  have hcenter : onePrimeProfile p r - (2 * (n : ℂ)) = onePrimeProfile p (q ^ n * r) +
      ∑ j ∈ Finset.range n, (rad (q ^ j * r) - 2) := by
    rw [onePrimeProfile_split p hr.1 n, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
    ring
  have herr : ‖2 * (n : ℂ) - (2 * Real.log (1 / r) / Real.log p.val : ℝ)‖ ≤ 2 := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    change |2 * (n : ℝ) - 2 * Real.log (1 / r) / L| ≤ 2
    rw [mul_div_assoc]
    change |2 * (n : ℝ) - 2 * x| ≤ 2
    rw [← mul_sub, abs_of_nonneg (by linarith)]
    linarith
  calc
    _ ≤ ‖onePrimeProfile p r - (2 * (n : ℂ))‖ +
        ‖2 * (n : ℂ) - (2 * Real.log (1 / r) / Real.log p.val : ℝ)‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ _ := by
      rw [hcenter]
      have hs := (norm_sum_le (Finset.range n) (fun j ↦ rad (q ^ j * r) - 2)).trans
        (Finset.sum_le_sum (fun j _ ↦ hdelta (q ^ j * r)))
      rw [← Finset.mul_sum] at hs
      have h₁ := (norm_add_le _ _).trans (add_le_add htail
        (hs.trans (mul_le_mul_of_nonneg_left hsum (by positivity))))
      linarith

/-- Paper: Example 8.1.2.5, p. 406. The leading coefficient of `log(1/r)`
in the orbit sum is `2 / log p`. -/
theorem onePrimeLogCoefficient (p : Nat.Primes) :
    Tendsto (fun r : ℝ ↦ onePrimeProfile p r / Real.log (1 / r)) (𝓝[>] 0)
      (𝓝 (2 / (Real.log p.val : ℂ))) := by
  obtain ⟨C, hC⟩ := onePrimeProfile_centered_bound p
  let ℓ := fun r : ℝ ↦ Real.log (1 / r)
  have hℓ : Tendsto ℓ (𝓝[>] 0) atTop := by
    simp only [ℓ, one_div, Real.log_inv]
    exact tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  have hlim : Tendsto (fun r ↦ ‖((ℓ r : ℝ) : ℂ)⁻¹‖) (𝓝[>] 0) (𝓝 0) := by
    simpa only [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_zero, Function.comp_apply, abs_inv] using
      (tendsto_inv_atTop_zero.comp hℓ).abs
  have herr : Tendsto (fun r ↦ (onePrimeProfile p r - (2 * ℓ r / Real.log p.val : ℝ)) /
      (ℓ r : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    have hlim' := hlim.const_mul C
    rw [mul_zero] at hlim'
    refine squeeze_zero_norm' ?_ hlim'
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with r hr
    rw [div_eq_mul_inv, norm_mul]
    exact mul_le_mul_of_nonneg_right (hC r hr) (norm_nonneg _)
  have h := herr.add_const (2 / (Real.log p.val : ℂ))
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [hℓ.eventually (eventually_gt_atTop (0 : ℝ))] with r hr
  have hn : (ℓ r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  push_cast
  change _ = onePrimeProfile p r / (ℓ r : ℂ)
  field_simp
  ring

private theorem analytic_sub_affine_isBigO {f : ℂ → ℂ} {d : ℂ}
    (hf : AnalyticAt ℂ f 0) (hd : HasDerivAt f d 0) :
    (fun s ↦ f s - (f 0 + d * s)) =O[𝓝 0] (fun s : ℂ ↦ s ^ 2) := by
  have h := (hf.dslope 0).differentiableAt.hasDerivAt.isBigO_sub
  have hmul := (isBigO_refl (id : ℂ → ℂ) (𝓝 0)).mul h
  refine hmul.congr (fun s ↦ ?_) (fun s ↦ by simp [pow_two])
  have hs := sub_smul_dslope f 0 s
  simp only [id_eq, sub_zero, smul_eq_mul] at hs ⊢
  rw [dslope_same, hd.deriv, mul_sub, hs]
  ring

private theorem simplePole_expansion {f g : ℂ → ℂ} {d : ℂ}
    (he : f =ᶠ[𝓝[≠] 0] fun s ↦ g s / s) (hg : AnalyticAt ℂ g 0)
    (hd : HasDerivAt g d 0) :
    (fun s ↦ f s - (g 0 / s + d)) =O[𝓝[≠] 0] (fun s : ℂ ↦ s) := by
  have hn : ∀ᶠ s : ℂ in 𝓝[≠] 0, s ≠ 0 := eventually_mem_nhdsWithin
  have h : (fun s ↦ s * (f s - (g 0 / s + d))) =O[𝓝[≠] 0] (fun s : ℂ ↦ s ^ 2) := by
    refine ((analytic_sub_affine_isBigO hg hd).mono nhdsWithin_le_nhds).congr' ?_
      Filter.EventuallyEq.rfl
    filter_upwards [he, hn] with s hs hs₀
    simp only [hs]
    field_simp
  exact ((isBigO_mul_iff_isBigO_div hn).mp h).congr' Filter.EventuallyEq.rfl (by
    filter_upwards [hn] with s hs
    rw [sq, mul_div_cancel_right₀ _ hs])

private def regularGamma (s : ℂ) : ℂ :=
  2 * Complex.exp (-(s / 2) * Real.log Real.pi) * Complex.Gamma (1 + s / 2)

private theorem regularGamma_eq (s : ℂ) (hs : s ≠ 0) :
    Complex.Gammaℝ s = regularGamma s / s := by
  rw [Complex.Gammaℝ_def, neg_div, radial_cpow_eq_exp Real.pi Real.pi_pos]
  unfold regularGamma
  rw [add_comm (1 : ℂ), Complex.Gamma_add_one _ (div_ne_zero hs two_ne_zero)]
  field_simp

private theorem regularGamma_analytic : AnalyticAt ℂ regularGamma 0 := by
  have h : AnalyticAt ℂ Complex.Gamma 1 := by
    simpa only [inv_inv] using
      (Complex.differentiable_one_div_Gamma.analyticAt (1 : ℂ)).fun_inv
        (by simp [Complex.Gamma_one])
  have harg : AnalyticAt ℂ (fun s : ℂ ↦ 1 + s / 2) 0 := by fun_prop
  have hg := h.fun_comp_of_eq harg (by simp)
  exact (show AnalyticAt ℂ (fun s : ℂ ↦ 2 * Complex.exp (-(s / 2) * Real.log Real.pi)) 0
    by fun_prop).mul hg

private theorem regularGamma_zero : regularGamma 0 = 2 := by
  simp [regularGamma, Complex.Gamma_one]

private theorem regularGamma_deriv :
    HasDerivAt regularGamma (-(Real.eulerMascheroniConstant : ℂ) - Real.log Real.pi) 0 := by
  have hs := (hasDerivAt_id (0 : ℂ)).div_const 2
  have hg := HasDerivAt.comp_of_eq 0 Complex.hasDerivAt_Gamma_one (hs.const_add 1) (by simp)
  have he := (hs.neg.mul_const (Real.log Real.pi : ℂ)).cexp
  have h := (he.const_mul 2).fun_mul hg
  change HasDerivAt regularGamma _ 0 at h
  convert h using 1
  simp only [Pi.neg_apply, id_eq, zero_div, neg_zero, zero_mul, Complex.exp_zero,
    Function.comp_apply, add_zero, Complex.Gamma_one]
  ring

/-- Paper: Example 8.1.2.5, p. 406. The constant Laurent coefficient of the
real gamma factor is minus Euler's constant minus `log π`. -/
theorem gammaExpansion :
    (fun s : ℂ ↦ Complex.Gammaℝ s - (2 / s - Real.eulerMascheroniConstant - Real.log Real.pi))
      =O[𝓝[≠] 0] (fun s : ℂ ↦ s) := by
  have he : Complex.Gammaℝ =ᶠ[𝓝[≠] 0] fun s ↦ regularGamma s / s :=
    eventually_mem_nhdsWithin.mono regularGamma_eq
  refine (simplePole_expansion he regularGamma_analytic regularGamma_deriv).congr
    (fun s ↦ ?_) (fun _ ↦ rfl)
  rw [regularGamma_zero]
  ring

private def eulerDenominator (p : Nat.Primes) (s : ℂ) : ℂ :=
  1 - Complex.exp (-s * Real.log p.val)

private theorem eulerDenominator_eq (p : Nat.Primes) (s : ℂ) :
    eulerDenominator p s = 1 - (p.val : ℂ) ^ (-s) := by
  simpa only [eulerDenominator, Complex.ofReal_natCast] using
    congrArg (fun w : ℂ ↦ 1 - w)
      (radial_cpow_eq_exp (p.val : ℝ) (by exact_mod_cast p.property.pos) s).symm

private theorem eulerDenominator_analytic (p : Nat.Primes) (s : ℂ) :
    AnalyticAt ℂ (eulerDenominator p) s := by
  unfold eulerDenominator
  fun_prop

private theorem eulerDenominator_zero (p : Nat.Primes) : eulerDenominator p 0 = 0 := by
  simp [eulerDenominator]

private def regularEulerInverse (p : Nat.Primes) (s : ℂ) : ℂ :=
  (dslope (eulerDenominator p) 0 s)⁻¹

private theorem denominator_dslope_zero (p : Nat.Primes) :
    dslope (eulerDenominator p) 0 0 = (Real.log p.val : ℂ) := by
  rw [dslope_same]
  have h := (((hasDerivAt_id (0 : ℂ)).neg.mul_const (Real.log p.val : ℂ)).cexp).const_sub 1
  change HasDerivAt (eulerDenominator p) _ 0 at h
  simpa only [Pi.neg_apply, id_eq, neg_zero, zero_mul, Complex.exp_zero, one_mul, neg_one_mul,
    neg_neg] using h.deriv

private theorem regularEulerInverse_zero (p : Nat.Primes) :
    regularEulerInverse p 0 = 1 / (Real.log p.val : ℂ) := by
  rw [regularEulerInverse, denominator_dslope_zero, one_div]

private theorem regularEulerInverse_analytic (p : Nat.Primes) :
    AnalyticAt ℂ (regularEulerInverse p) 0 :=
  ((eulerDenominator_analytic p 0).dslope 0).fun_inv
    (by rw [denominator_dslope_zero]; exact Complex.ofReal_ne_zero.mpr (primeLog_pos p).ne')

private theorem regularEulerInverse_eq (p : Nat.Primes) (s : ℂ) (hs : s ≠ 0) :
    regularEulerInverse p s = s / eulerDenominator p s := by
  rw [regularEulerInverse, dslope_of_ne _ hs, slope_def_field, sub_zero,
    eulerDenominator_zero, sub_zero, inv_div]

private theorem regularEulerInverse_deriv (p : Nat.Primes) :
    HasDerivAt (regularEulerInverse p) (1 / 2) 0 := by
  let f := regularEulerInverse p
  have hf : HasDerivAt f (deriv f 0) 0 :=
    (regularEulerInverse_analytic p).differentiableAt.hasDerivAt
  have hn : ∀ᶠ s : ℂ in 𝓝 0, eulerDenominator p s ≠ 0 ∨ s = 0 := by
    have hd := ((eulerDenominator_analytic p 0).dslope 0).continuousAt.eventually_ne
      (by rw [denominator_dslope_zero]; exact Complex.ofReal_ne_zero.mpr (primeLog_pos p).ne')
    filter_upwards [hd] with s hs
    by_cases h : s = 0
    · exact Or.inr h
    · left
      rw [dslope_of_ne _ h, slope_def_field, eulerDenominator_zero, sub_zero, sub_zero] at hs
      exact (div_ne_zero_iff.mp hs).1
  -- The odd part of the regularized reciprocal is s / 2.
  have hsym : (fun s ↦ f s - f (-s)) =ᶠ[𝓝 0] (fun s ↦ s) := by
    filter_upwards [hn] with s h
    rcases h with hd | rfl
    · have hs : s ≠ 0 := fun h ↦ hd (h ▸ eulerDenominator_zero p)
      let e := Complex.exp (-s * Real.log p.val)
      have he : e ≠ 0 := Complex.exp_ne_zero _
      have he₁ : 1 - e ≠ 0 := hd
      have hneg : eulerDenominator p (-s) = 1 - e⁻¹ := by
        simp only [eulerDenominator, neg_neg, e, ← Complex.exp_neg, neg_mul]
      change regularEulerInverse p s - regularEulerInverse p (-s) = s
      rw [regularEulerInverse_eq p s hs, regularEulerInverse_eq p (-s) (neg_ne_zero.mpr hs),
        hneg]
      change s / (1 - e) - -s / (1 - e⁻¹) = s
      have he₂ : 1 - e⁻¹ ≠ 0 := by
        intro h
        have h' := congrArg Inv.inv (sub_eq_zero.mp h)
        simp only [inv_one, inv_inv] at h'
        exact he₁ (sub_eq_zero.mpr h')
      have he₃ : e - 1 ≠ 0 := sub_ne_zero.mpr (sub_ne_zero.mp he₁).symm
      field_simp [he, he₁, he₂, he₃]
      ring
    · simp
  have hneg := HasDerivAt.comp_of_eq 0 hf (hasDerivAt_id (0 : ℂ)).neg (by simp)
  have hd := (hf.sub hneg).congr_of_eventuallyEq hsym.symm
  have h := hd.unique (hasDerivAt_id (0 : ℂ))
  have h' : deriv f 0 = 1 / 2 := by linear_combination h / 2
  exact h' ▸ hf

/-- Paper: Example 8.1.2.5, p. 406. The reciprocal finite Euler denominator
has constant Laurent coefficient one half. -/
theorem inverseDenominatorExpansion (p : Nat.Primes) :
    (fun s : ℂ ↦ 1 / (1 - (p.val : ℂ) ^ (-s)) - (1 / (Real.log p.val * s) + 1 / 2))
      =O[𝓝[≠] 0] (fun s : ℂ ↦ s) := by
  have he : (fun s ↦ 1 / (1 - (p.val : ℂ) ^ (-s))) =ᶠ[𝓝[≠] 0]
      (fun s ↦ regularEulerInverse p s / s) := by
    filter_upwards [eventually_mem_nhdsWithin (a := (0 : ℂ)) (s := {0}ᶜ)] with s hs
    have hs₀ : s ≠ 0 := hs
    rw [regularEulerInverse_eq p s hs₀, ← eulerDenominator_eq,
      div_right_comm, div_self hs₀]
  have h := simplePole_expansion he (regularEulerInverse_analytic p) (regularEulerInverse_deriv p)
  simpa only [regularEulerInverse_zero, div_div, one_mul] using h

private theorem residue_eq_deriv_of_double_pole {f g : ℂ → ℂ}
    (hg : AnalyticAt ℂ g 0) (he : ∀ s ≠ 0, f s = g s / s ^ 2) :
    complexResidue f 0 = deriv g 0 := by
  obtain ⟨R, hR, hgR⟩ := hg.exists_ball_analyticOnNhd
  refine (tendsto_const_nhds.congr' ?_).limUnder_eq
  filter_upwards [Ioo_mem_nhdsGT hR] with r hr
  have hd : DifferentiableOn ℂ g (Metric.closedBall 0 r) :=
    (hgR.mono (Metric.closedBall_subset_ball hr.2)).differentiableOn
  have heq : circleIntegral f 0 r = circleIntegral (fun s ↦ (1 / (s - 0) ^ 2) • g s) 0 r := by
    apply circleIntegral.integral_congr hr.1.le
    intro s hs
    have hs₀ : s ≠ 0 := by
      intro h
      exact hr.1.ne (by simpa [h] using Metric.mem_sphere.mp hs)
    simp only [he s hs₀, sub_zero, smul_eq_mul, div_eq_inv_mul, mul_one]
  rw [heq, hd.deriv_eq_smul_circleIntegral hr.1, smul_eq_mul]
  rw [mul_div_cancel_left₀]
  exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    Complex.I_ne_zero

private theorem onePrimeTransform_eq_regular (p : Nat.Primes) (s : ℂ) (hs : s ≠ 0) :
    onePrimeTransform p s = (regularGamma s * regularEulerInverse p s) / s ^ 2 := by
  rw [onePrimeTransform, ← eulerDenominator_eq, regularGamma_eq s hs,
    regularEulerInverse_eq p s hs]
  by_cases h : eulerDenominator p s = 0
  · simp [h]
  · field_simp

private theorem regularTransform_jet (p : Nat.Primes) :
    regularGamma 0 * regularEulerInverse p 0 = 2 / (Real.log p.val : ℂ) ∧
      HasDerivAt (fun s ↦ regularGamma s * regularEulerInverse p s)
        (1 - ((Real.eulerMascheroniConstant + Real.log Real.pi) / Real.log p.val : ℝ)) 0 := by
  rw [regularGamma_zero, regularEulerInverse_zero]
  refine ⟨by ring, ?_⟩
  have h := regularGamma_deriv.fun_mul (regularEulerInverse_deriv p)
  rw [regularGamma_zero, regularEulerInverse_zero] at h
  convert h using 1
  push_cast
  ring

/-- Paper: Example 8.1.2.5, p. 406. The coefficient at exponent minus one
gives the constant contributed by the double pole. -/
theorem onePrimeResidue_zero (p : Nat.Primes) :
    complexResidue (onePrimeTransform p) 0 =
      1 - ((Real.eulerMascheroniConstant + Real.log Real.pi) / Real.log p.val : ℝ) := by
  rw [residue_eq_deriv_of_double_pole
    (regularGamma_analytic.mul (regularEulerInverse_analytic p)) (onePrimeTransform_eq_regular p)]
  exact (regularTransform_jet p).2.deriv

private theorem radial_exp_deriv (r : ℝ) :
    HasDerivAt (fun s : ℂ ↦ Complex.exp (-s * Real.log r)) (-(Real.log r : ℂ)) 0 := by
  simpa only [Pi.neg_apply, id_eq, neg_zero, zero_mul, Complex.exp_zero, one_mul, neg_mul] using
    ((hasDerivAt_id (0 : ℂ)).neg.mul_const (Real.log r : ℂ)).cexp

/-- Paper: Example 8.1.2.5, p. 406. The radial Mellin inversion multiplier
has linear term `-s log r`. -/
theorem radialExpansion (r : ℝ) (hr : 0 < r) :
    (fun s : ℂ ↦ (r : ℂ) ^ (-s) - (1 - s * Real.log r))
      =O[𝓝 0] (fun s : ℂ ↦ s ^ 2) := by
  have h : AnalyticAt ℂ (fun s : ℂ ↦ Complex.exp (-s * Real.log r)) 0 := by fun_prop
  refine (analytic_sub_affine_isBigO h (radial_exp_deriv r)).congr (fun s ↦ ?_) (fun _ ↦ rfl)
  rw [radial_cpow_eq_exp r hr]
  simp only [neg_zero, zero_mul, Complex.exp_zero]
  ring

/-- Paper: Example 8.1.2.5, p. 406. The double pole contributes the constant
residue of the transform together with `-2 log r / log p = 2 log(1/r) / log p`. -/
theorem onePrimeInversion_zero (p : Nat.Primes) (r : ℝ) (hr : 0 < r) :
    complexResidue (fun s : ℂ ↦ (r : ℂ) ^ (-s) * onePrimeTransform p s) 0 =
      1 - ((Real.eulerMascheroniConstant + Real.log Real.pi) / Real.log p.val : ℝ) -
        (2 * Real.log r / Real.log p.val : ℝ) := by
  let w := fun s : ℂ ↦ Complex.exp (-s * Real.log r)
  have hw : AnalyticAt ℂ w 0 := by dsimp [w]; fun_prop
  have hg := hw.mul (regularGamma_analytic.mul (regularEulerInverse_analytic p))
  have he (s : ℂ) (hs : s ≠ 0) : (r : ℂ) ^ (-s) * onePrimeTransform p s =
      w s * (regularGamma s * regularEulerInverse p s) / s ^ 2 := by
    simp only [w, radial_cpow_eq_exp r hr, onePrimeTransform_eq_regular p s hs, mul_div_assoc]
  rw [residue_eq_deriv_of_double_pole hg he]
  have h := (radial_exp_deriv r).fun_mul (regularTransform_jet p).2
  change HasDerivAt (fun s ↦ w s * (regularGamma s * regularEulerInverse p s)) _ 0 at h
  change deriv (fun s ↦ w s * (regularGamma s * regularEulerInverse p s)) 0 = _
  rw [h.deriv, (regularTransform_jet p).1]
  simp only [neg_zero, zero_mul, Complex.exp_zero, one_mul]
  push_cast
  ring

local notation "vertical" =>
  (fun (x y : ℝ) ↦ (x : ℂ) + (y : ℂ) * Complex.I)

private theorem vertical_re (x y : ℝ) : (vertical x y).re = x := by
  simp [Complex.add_re, Complex.mul_re]

private theorem vertical_im (x y : ℝ) : (vertical x y).im = y := by
  simp [Complex.add_im, Complex.mul_im]

private theorem exp_mul_norm_on_strip {z : ℂ} (hz : z.re ∈ Icc (-1 : ℝ) 1) (u : ℝ) :
    ‖Complex.exp (-z * u)‖ ≤ Real.exp |u| := by
  have hz' : |z.re| ≤ 1 := abs_le.mpr hz
  rw [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    sub_zero, Complex.neg_re]
  apply Real.exp_le_exp.mpr
  calc
    -z.re * u ≤ |(-z.re) * u| := le_abs_self _
    _ ≤ |u| := by
      rw [abs_mul, abs_neg]
      exact mul_le_of_le_one_left (abs_nonneg _) hz'

/-- Two applications of the Gamma recurrence give an integrable height bound. -/
private theorem gammaR_strip_bound :
    ∃ C > (0 : ℝ), ∀ z : ℂ, z.re ∈ Icc (-1 : ℝ) 1 → 1 ≤ |z.im| →
      ‖Complex.Gammaℝ z‖ ≤ C / z.im ^ 2 := by
  have hcont : ContinuousOn Real.Gamma (Icc (3 / 2 : ℝ) (5 / 2)) :=
    Real.differentiableOn_Gamma_Ioi.continuousOn.mono fun x hx ↦
      (show (0 : ℝ) < 3 / 2 by norm_num).trans_le hx.1
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  let A := Real.exp |Real.log Real.pi / 2|
  refine ⟨4 * (max M 1) * A, by positivity, ?_⟩
  intro z hz hy
  let w := z / 2
  have hwr : w.re = z.re / 2 := by
    dsimp [w]
    exact Complex.div_ofReal_re z 2
  have hwi : w.im = z.im / 2 := by
    dsimp [w]
    exact Complex.div_ofReal_im z 2
  have hy₀ : z.im ≠ 0 := abs_pos.mp (zero_lt_one.trans_le hy)
  have hw₀ : w ≠ 0 := by
    intro h
    have h' := congrArg Complex.im h
    rw [hwi, Complex.zero_im, div_eq_zero_iff] at h'
    exact h'.elim hy₀ two_ne_zero
  have hw₁ : w + 1 ≠ 0 := by
    intro h
    have h' := congrArg Complex.im h
    rw [Complex.add_im, Complex.one_im, add_zero, hwi, Complex.zero_im, div_eq_zero_iff] at h'
    exact h'.elim hy₀ two_ne_zero
  have hwRe : (w + 1 + 1).re ∈ Icc (3 / 2 : ℝ) (5 / 2) := by
    simp only [Complex.add_re, Complex.one_re, hwr, mem_Icc]
    exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hG : ‖Complex.Gamma (w + 1 + 1)‖ ≤ max M 1 :=
    (norm_Gamma_le_real_Gamma (zero_lt_one.trans (by linarith [hwRe.1]))).trans
      ((le_abs_self _).trans ((hM _ hwRe).trans (le_max_left _ _)))
  rw [Complex.Gamma_add_one (w + 1) hw₁, Complex.Gamma_add_one w hw₀, norm_mul, norm_mul] at hG
  have h₁ : |z.im| / 2 ≤ ‖w‖ := by
    simpa only [hwi, abs_div, abs_of_pos (show (0 : ℝ) < 2 by norm_num)] using
      Complex.abs_im_le_norm w
  have h₂ : |z.im| / 2 ≤ ‖w + 1‖ := by
    simpa only [Complex.add_im, Complex.one_im, add_zero, hwi, abs_div,
      abs_of_pos (show (0 : ℝ) < 2 by norm_num)] using Complex.abs_im_le_norm (w + 1)
  have hb : ‖Complex.Gamma w‖ ≤ 4 * max M 1 / z.im ^ 2 := by
    apply (le_div_iff₀ (sq_pos_of_ne_zero hy₀)).mpr
    have hm := mul_le_mul (mul_le_mul h₂ h₁ (by positivity) (norm_nonneg _))
      (le_refl ‖Complex.Gamma w‖) (norm_nonneg _) (by positivity)
    rw [← mul_assoc] at hG
    have h := hm.trans hG
    rw [← sq, div_pow, sq_abs] at h
    norm_num only [show (2 : ℝ) ^ 2 = 4 by norm_num] at h
    nlinarith only [h]
  rw [Complex.Gammaℝ_def, neg_div, radial_cpow_eq_exp Real.pi Real.pi_pos, norm_mul]
  have hA : ‖Complex.exp (-(z / 2) * Real.log Real.pi)‖ ≤ A := by
    have he : -(z / 2) * (Real.log Real.pi : ℂ) =
        -z * (↑(Real.log Real.pi / 2) : ℂ) := by
      push_cast
      ring
    rw [he]
    exact exp_mul_norm_on_strip hz _
  calc
    _ ≤ A * (4 * max M 1 / z.im ^ 2) := mul_le_mul hA hb (norm_nonneg _) (by positivity)
    _ = _ := by ring

private theorem eulerDenominator_norm_bound (p : Nat.Primes) (s : ℂ) :
    |1 - Real.exp (-s.re * Real.log p.val)| ≤ ‖eulerDenominator p s‖ := by
  have h := abs_norm_sub_norm_le (1 : ℂ) (Complex.exp (-s * Real.log p.val))
  simpa only [eulerDenominator, norm_one, Complex.norm_exp, Complex.mul_re, Complex.neg_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] using h

private theorem eulerDenominator_ne_zero_of_re (p : Nat.Primes) {s : ℂ} (hs : s.re ≠ 0) :
    eulerDenominator p s ≠ 0 := by
  have h : Real.exp (-s.re * Real.log p.val) ≠ 1 := fun he ↦
    (mul_ne_zero (neg_ne_zero.mpr hs) (primeLog_pos p).ne') (Real.exp_injective (he.trans Real.exp_zero.symm))
  exact norm_pos_iff.mp ((abs_pos.mpr (sub_ne_zero.mpr h.symm)).trans_le
    (eulerDenominator_norm_bound p s))

private theorem gammaR_analytic_on_strip {s : ℂ} (hs : -1 ≤ s.re) (hn : s ≠ 0) :
    AnalyticAt ℂ Complex.Gammaℝ s := by
  have hg : Complex.Gammaℝ s ≠ 0 := by
    intro h
    obtain ⟨n, h⟩ := Complex.Gammaℝ_eq_zero_iff.mp h
    have hRe := congrArg Complex.re h
    norm_num [Complex.neg_re, Complex.mul_re] at hRe
    have h₀ : n = 0 := by
      by_contra hn
      have hn' : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
      linarith
    exact hn (by simpa [h₀] using h)
  simpa only [inv_inv] using (Complex.differentiable_Gammaℝ_inv.analyticAt s).fun_inv
    (inv_ne_zero hg)

private theorem onePrimeTransform_meromorphic (p : Nat.Primes) : Meromorphic (onePrimeTransform p) :=
  fun s ↦ (by
    rw [show onePrimeTransform p = fun z ↦ Complex.Gammaℝ z / eulerDenominator p z by
      funext z; rw [onePrimeTransform, eulerDenominator_eq]]
    have h : MeromorphicAt Complex.Gammaℝ s := by
      simpa only [inv_inv] using (Complex.differentiable_Gammaℝ_inv.analyticAt s).meromorphicAt.fun_inv
    exact h.div (eulerDenominator_analytic p s).meromorphicAt)

private theorem onePrimeTransform_analytic (p : Nat.Primes) {s : ℂ}
    (hs : -1 ≤ s.re) (h₀ : s ≠ 0) (hd : eulerDenominator p s ≠ 0) :
    AnalyticAt ℂ (onePrimeTransform p) s := by
  have h := (gammaR_analytic_on_strip hs h₀).fun_div (eulerDenominator_analytic p s) hd
  change AnalyticAt ℂ (fun z ↦ Complex.Gammaℝ z / (1 - (p.val : ℂ) ^ (-z))) s
  simpa only [eulerDenominator_eq] using h

local notation "kernel(" p "," r ")" =>
  (fun z : ℂ ↦ ((r : ℝ) : ℂ) ^ (-z) * onePrimeTransform p z)

private theorem kernel_bound (p : Nat.Primes) {r d : ℝ} (hr : 0 < r) (hd : 0 < d) :
    ∃ C > (0 : ℝ), ∀ z : ℂ, z.re ∈ Icc (-1 : ℝ) 1 → 1 ≤ |z.im| →
      d ≤ ‖eulerDenominator p z‖ → ‖kernel(p,r) z‖ ≤ C / z.im ^ 2 := by
  obtain ⟨B, hB, h⟩ := gammaR_strip_bound
  refine ⟨Real.exp |Real.log r| * B / d, by positivity, ?_⟩
  intro z hz hy hden
  rw [show kernel(p,r) z = (r : ℂ) ^ (-z) * (Complex.Gammaℝ z / eulerDenominator p z) by
    change (r : ℂ) ^ (-z) * onePrimeTransform p z = _
    rw [onePrimeTransform, eulerDenominator_eq], norm_mul, norm_div, radial_cpow_eq_exp r hr]
  calc
    _ ≤ Real.exp |Real.log r| * ((B / z.im ^ 2) / d) := by
      exact mul_le_mul (exp_mul_norm_on_strip hz _)
        (div_le_div_of_nonneg_left (norm_nonneg _) hd hden |>.trans
          (div_le_div_of_nonneg_right (h z hz hy) hd.le)) (by positivity) (by positivity)
    _ = _ := by ring

private theorem radial_analytic (r : ℝ) (hr : 0 < r) (s : ℂ) :
    AnalyticAt ℂ (fun z : ℂ ↦ (r : ℂ) ^ (-z)) s := by
  simp only [radial_cpow_eq_exp r hr]
  fun_prop

private theorem kernel_vertical_integrable (p : Nat.Primes) {r σ : ℝ} (hr : 0 < r)
    (hσ : σ ∈ Icc (-1 : ℝ) 1) (hσ₀ : σ ≠ 0) :
    Complex.VerticalIntegrable (kernel(p,r)) σ := by
  let d := |1 - Real.exp (-σ * Real.log p.val)|
  have hd : 0 < d := by
    apply abs_pos.mpr
    rw [sub_ne_zero, ne_comm]
    exact fun h ↦ (mul_ne_zero (neg_ne_zero.mpr hσ₀) (primeLog_pos p).ne')
      (Real.exp_injective (h.trans Real.exp_zero.symm))
  obtain ⟨C, hC, h⟩ := kernel_bound p hr hd
  have hcont : Continuous (fun y : ℝ ↦ kernel(p,r) (vertical σ y)) := by
    apply continuous_iff_continuousAt.mpr
    intro y
    let z := vertical σ y
    have hre : z.re ≠ 0 := by simpa only [z, vertical_re] using hσ₀
    have ha := onePrimeTransform_analytic p (by simpa only [z, vertical_re] using hσ.1)
      (fun he ↦ hre (by simp [he])) (eulerDenominator_ne_zero_of_re p hre)
    have hv : ContinuousAt (fun t : ℝ ↦ vertical σ t) y := by fun_prop
    have hc : ContinuousAt (kernel(p,r)) z := ((radial_analytic r hr z).mul ha).continuousAt
    change ContinuousAt (kernel(p,r) ∘ (fun t : ℝ ↦ vertical σ t)) y
    exact ContinuousAt.comp (f := fun t : ℝ ↦ vertical σ t) hc hv
  unfold Complex.VerticalIntegrable
  apply hcont.locallyIntegrable.integrable_of_isBigO_cocompact _
    (integrable_inv_one_add_sq.integrableAtFilter _)
  rw [cocompact_eq_atBot_atTop, ← comap_abs_atTop]
  apply IsBigO.of_bound (2 * C)
  filter_upwards [tendsto_comap.eventually (eventually_ge_atTop (1 : ℝ))] with y hy
  have hy' : 1 ≤ y ^ 2 := by rw [← sq_abs]; exact one_le_pow₀ hy
  have hb := h (vertical σ y) (by simpa only [vertical_re] using hσ)
    (by simpa only [vertical_im] using hy)
    (by simpa only [d, vertical_re] using eulerDenominator_norm_bound p (vertical σ y))
  rw [vertical_im] at hb
  refine hb.trans ?_
  rw [Real.norm_of_nonneg (by positivity), ← div_eq_mul_inv]
  apply (div_le_div_iff₀ (by linarith) (by positivity)).mpr
  nlinarith [mul_nonneg hC.le (sub_nonneg.mpr hy')]

private def heightStep (p : Nat.Primes) : ℝ := 2 * Real.pi / Real.log p.val

private theorem heightStep_pos (p : Nat.Primes) : 0 < heightStep p :=
  div_pos (by positivity) (primeLog_pos p)

private def contourHeight (p : Nat.Primes) (n : ℕ) : ℝ := ((n : ℝ) + 1 / 2) * heightStep p

private theorem contourHeight_pos (p : Nat.Primes) (n : ℕ) : 0 < contourHeight p n :=
  mul_pos (by positivity) (heightStep_pos p)

private theorem contourHeight_tendsto (p : Nat.Primes) : Tendsto (contourHeight p) atTop atTop :=
  (tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop (R := ℝ))).atTop_mul_const
    (heightStep_pos p)

private theorem eulerDenominator_norm_horizontal (p : Nat.Primes) (n : ℕ) (x y : ℝ)
    (hy : |y| = contourHeight p n) : 1 ≤ ‖eulerDenominator p (vertical x y)‖ := by
  let L := Real.log p.val
  have hL : (Real.log p.val : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (primeLog_pos p).ne'
  have hPhase₀ : Complex.exp ((contourHeight p n : ℂ) * Complex.I * (L : ℂ)) = -1 := by
    have heq : (contourHeight p n : ℂ) * Complex.I * (L : ℂ) =
        ((n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) + Real.pi * Complex.I := by
      unfold contourHeight heightStep
      dsimp only [L]
      simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div,
        Complex.ofReal_natCast, Complex.ofReal_ofNat, Complex.ofReal_one, Int.cast_natCast]
      field_simp [hL]
    rw [heq, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, Complex.exp_pi_mul_I, one_mul]
  have hPhase : Complex.exp (-(y : ℂ) * Complex.I * (L : ℂ)) = -1 := by
    rcases le_total 0 y with h | h
    · have he := (abs_of_nonneg h).symm.trans hy
      rw [he, neg_mul, neg_mul, Complex.exp_neg, hPhase₀]
      norm_num
    · have he := (abs_of_nonpos h).symm.trans hy
      simpa only [← he, Complex.ofReal_neg] using hPhase₀
  rw [eulerDenominator, show -vertical x y * (L : ℂ) =
      -(x : ℂ) * L + -(y : ℂ) * Complex.I * L by ring,
    Complex.exp_add, hPhase, mul_neg_one, sub_neg_eq_add]
  rw [← Complex.ofReal_one, ← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_exp,
    ← Complex.ofReal_add, Complex.norm_of_nonneg (by positivity)]
  linarith [Real.exp_pos (-x * L)]

private theorem kernel_horizontal_integral_tendsto (p : Nat.Primes) {r : ℝ} (hr : 0 < r)
    (y : ℕ → ℝ) (hy : ∀ n, |y n| = contourHeight p n) :
    Tendsto (fun n ↦ ∫ x in (-1 : ℝ)..1, kernel(p,r) (vertical x (y n))) atTop (𝓝 0) := by
  obtain ⟨C, -, hb⟩ := kernel_bound p hr (show (0 : ℝ) < 1 by norm_num)
  have hY := contourHeight_tendsto p
  have hlim : Tendsto (fun n ↦ 2 * C / contourHeight p n ^ 2) atTop (𝓝 0) :=
    ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hY).const_div_atTop _
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [hY.eventually (eventually_ge_atTop (1 : ℝ))] with n hn
  calc
    _ ≤ C / (y n) ^ 2 * |1 - (-1 : ℝ)| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro x hx
      rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
      simpa only [vertical_im] using hb _ (by simpa only [vertical_re] using Ioc_subset_Icc_self hx)
        (by simpa only [vertical_im, hy n] using hn)
        (eulerDenominator_norm_horizontal p n x (y n) (hy n))
    _ = _ := by rw [← sq_abs (y n), hy n]; norm_num; ring

private theorem pole_imagPart (p : Nat.Primes) (k : ℤ) :
    (pole p k).im = heightStep p * k := by
  rw [pole_eq_imaginary]
  simp only [Complex.mul_im, Complex.I_im, Complex.ofReal_re, Complex.I_re, mul_one, mul_zero,
    add_zero, heightStep]
  ring

private theorem pole_injective (p : Nat.Primes) : Injective (pole p) := by
  intro k l h
  have h' := congrArg Complex.im h
  rw [pole_imagPart, pole_imagPart, mul_right_inj' (heightStep_pos p).ne'] at h'
  exact_mod_cast h'

private theorem pole_in_contour_iff (p : Nat.Primes) (n : ℕ) (k : ℤ) :
    (pole p k).im ∈ Icc (-contourHeight p n) (contourHeight p n) ↔
      k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ) := by
  rw [pole_imagPart, contourHeight, mem_Icc, Finset.mem_Icc]
  have hd := heightStep_pos p
  rw [← neg_mul, mul_comm (heightStep p)]
  simp only [mul_le_mul_iff_left₀ hd]
  constructor
  · rintro ⟨hlo, hhi⟩
    have h₁ : -(n : ℤ) ≤ k := by
      by_contra! hn
      have hh : k ≤ -(n : ℤ) - 1 := by omega
      have hh' : (k : ℝ) ≤ -(n : ℝ) - 1 := by exact_mod_cast hh
      linarith
    have h₂ : k ≤ (n : ℤ) := by
      by_contra! hn
      have hh : (n : ℤ) + 1 ≤ k := by omega
      have hh' : (n : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hh
      linarith
    exact ⟨h₁, h₂⟩
  · rintro ⟨hlo, hhi⟩
    have hlo' : -(n : ℝ) ≤ (k : ℝ) := by exact_mod_cast hlo
    have hhi' : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hhi
    exact ⟨by linarith, by linarith⟩

private theorem mellinInv_eq_vertical_kernel (p : Nat.Primes) (r σ : ℝ) :
    mellinInv σ (onePrimeTransform p) r =
      verticalLineIntegral (kernel(p,r)) σ / (2 * (Real.pi : ℂ) * Complex.I) := by
  unfold mellinInv verticalLineIntegral
  simp only [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_mul,
    Complex.ofReal_ofNat, smul_eq_mul]
  field_simp [Complex.I_ne_zero, Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  simp only [mul_comm Complex.I]

/-- Shift from real part one to minus one with horizontal sides between successive poles. -/
private theorem onePrime_contour_shift (p : Nat.Primes) (r : ℝ) (hr : 0 < r) :
    mellinInv 1 (onePrimeTransform p) r - mellinInv (-1) (onePrimeTransform p) r =
      complexResidue (kernel(p,r)) 0 + oscillation p (Real.log r) := by
  let K := kernel(p,r)
  let H := contourHeight p
  let F := fun k : ℤ ↦ complexResidue K (pole p k)
  have hHs := contourHeight_tendsto p
  have hHl : Tendsto (fun n ↦ -H n) atTop atBot := tendsto_neg_atTop_atBot.comp hHs
  have hH (n : ℕ) : 0 < H n := contourHeight_pos p n
  have hHabs (n : ℕ) : |-H n| = H n := by rw [abs_neg, abs_of_pos (hH n)]
  have hTop := kernel_horizontal_integral_tendsto p hr H (fun n ↦ abs_of_pos (hH n))
  have hBot := kernel_horizontal_integral_tendsto p hr (fun n ↦ -H n) hHabs
  have hvert (σ : ℝ) (hσ : σ ∈ Icc (-1 : ℝ) 1) (hσ₀ : σ ≠ 0) :
      Tendsto (fun n ↦ Complex.I * ∫ y in -H n..H n, K (vertical σ y)) atTop
        (𝓝 (verticalLineIntegral K σ)) :=
    (intervalIntegral_tendsto_integral (kernel_vertical_integrable p hr hσ hσ₀) hHl hHs).const_mul _
  have hLim := (((hBot.sub hTop).add (hvert 1 (by norm_num) one_ne_zero)).sub
    (hvert (-1) (by norm_num) (by norm_num))).div_const (2 * (Real.pi : ℂ) * Complex.I)
  simp only [zero_sub, neg_zero, zero_add] at hLim
  have hnorm (n : ℕ) :
      (∫ x in (-1 : ℝ)..1, K (vertical x (-H n))) -
        (∫ x in (-1 : ℝ)..1, K (vertical x (H n))) +
        Complex.I * (∫ y in -H n..H n, K (vertical 1 y)) -
        Complex.I * (∫ y in -H n..H n, K (vertical (-1) y)) =
      (2 * (Real.pi : ℂ) * Complex.I) * ∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), F k := by
    let S := Finset.Icc (-(n : ℤ)) (n : ℤ)
    change _ = _ * ∑ k ∈ S, complexResidue K (pole p k)
    rw [← Finset.sum_image (f := fun z ↦ complexResidue K z)
      (fun k _ l _ h ↦ pole_injective p h)]
    refine rectangleIntegral_eq_sum_complexResidue (by norm_num) (by linarith [hH n])
      (S.image (pole p))
      (fun z _ ↦ (radial_analytic r hr z).meromorphicAt.mul (onePrimeTransform_meromorphic p z))
      ?_ ?_
    · intro z hz
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hz
      have hh : |(pole p k).im| < H n := by
        change |(pole p k).im| < contourHeight p n
        rw [pole_imagPart, abs_mul, abs_of_pos (heightStep_pos p), mul_comm, contourHeight]
        apply mul_lt_mul_of_pos_right _ (heightStep_pos p)
        have hK := Finset.mem_Icc.mp hk
        have hlo : -(n : ℝ) ≤ (k : ℝ) := by exact_mod_cast hK.1
        have hhi : (k : ℝ) ≤ n := by exact_mod_cast hK.2
        exact (abs_le.mpr ⟨hlo, hhi⟩).trans_lt (by linarith)
      exact ⟨by change (pole p k).re ∈ Ioo (-1 : ℝ) 1; rw [pole_re]; norm_num,
        abs_lt.mp hh⟩
    · intro z hz hzS
      have hzR : -1 ≤ z.re := hz.1.1
      by_cases hre : z.re = 0
      · have hn : 0 ≤ meromorphicOrderAt (onePrimeTransform p) z := by
          apply le_of_not_gt
          intro h
          obtain ⟨k, rfl⟩ := (onePrimePoles p z hre).mp h
          exact hzS (Finset.mem_image.mpr ⟨k, (pole_in_contour_iff p n k).mp hz.2, rfl⟩)
        rw [show meromorphicOrderAt K z =
          meromorphicOrderAt (fun s ↦ (r : ℂ) ^ (-s)) z + meromorphicOrderAt (onePrimeTransform p) z
          from meromorphicOrderAt_mul (radial_analytic r hr z).meromorphicAt
            (onePrimeTransform_meromorphic p z)]
        exact add_nonneg (radial_analytic r hr z).meromorphicOrderAt_nonneg hn
      · have h₀ : z ≠ 0 := fun he ↦ hre (by simp [he])
        exact ((radial_analytic r hr z).mul
          (onePrimeTransform_analytic p hzR h₀ (eulerDenominator_ne_zero_of_re p hre))).meromorphicOrderAt_nonneg
  have hzero : pole p 0 = 0 := by simp [pole]
  have hs : HasSum F (complexResidue K 0 + oscillation p (Real.log r)) := by
    have hs' : HasSum (fun k : {k : ℤ // k ≠ 0} ↦ F k) (oscillation p (Real.log r)) :=
      oscillation_hasSum p r hr
    have hcomp : HasSum (fun k : {k : ℤ // k ∉ ({0} : Finset ℤ)} ↦ F k)
        (oscillation p (Real.log r)) := by
      have heq : (fun k : ℤ ↦ k ∉ ({0} : Finset ℤ)) = (fun k : ℤ ↦ k ≠ 0) :=
        funext (fun k ↦ propext (by simp only [Finset.mem_singleton]))
      rw [heq]
      exact hs'
    have he := (({0} : Finset ℤ).hasSum_compl_iff (f := F)).mp hcomp
    simpa only [F, Finset.sum_singleton, hzero, add_comm] using he
  have hlimSum := hs.comp (Finset.tendsto_Icc_neg (R := ℤ))
  have hπI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  have heq := tendsto_nhds_unique (hLim.congr fun n ↦ by
    rw [hnorm, mul_div_cancel_left₀ _ hπI]
    rfl) hlimSum
  simpa only [mellinInv_eq_vertical_kernel, ← sub_div] using heq

private theorem onePrimeProfile_continuousAt (p : Nat.Primes) {r : ℝ} (hr : 0 < r) :
    ContinuousAt (onePrimeProfile p) r := by
  let a := r / 2
  have ha : 0 < a := half_pos hr
  apply ContinuousOn.continuousAt (s := Ici a) _ (Ici_mem_nhds (half_lt_self hr))
  unfold onePrimeProfile
  apply continuousOn_const.mul
  refine continuousOn_tsum (fun n ↦ by fun_prop) (gaussian_geometric_summable ha) ?_
  intro n x hx
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact gaussian_geometric_bound p ha hx n

private theorem onePrimeTransform_vertical_integrable (p : Nat.Primes) {σ : ℝ}
    (hσ : σ ∈ Icc (-1 : ℝ) 1) (hσ₀ : σ ≠ 0) :
    Complex.VerticalIntegrable (onePrimeTransform p) σ := by
  have he : kernel(p,1) = onePrimeTransform p := by funext z; simp
  rw [← he]
  exact kernel_vertical_integrable p zero_lt_one hσ hσ₀

private theorem onePrime_right_inversion (p : Nat.Primes) {r : ℝ} (hr : 0 < r) :
    mellinInv 1 (onePrimeTransform p) r = onePrimeProfile p r := by
  have he (y : ℝ) : mellin (onePrimeProfile p) (vertical 1 y) =
      onePrimeTransform p (vertical 1 y) :=
    (onePrimeMellin p (vertical 1 y) (by rw [vertical_re]; norm_num)).2
  have hi : Complex.VerticalIntegrable (mellin (onePrimeProfile p)) 1 := by
    unfold Complex.VerticalIntegrable
    simp only [he]
    exact onePrimeTransform_vertical_integrable p (by norm_num) one_ne_zero
  have h := mellinInv_mellin_eq 1 (onePrimeProfile p) hr
    (onePrimeMellin p 1 (by norm_num)).1 hi (onePrimeProfile_continuousAt p hr)
  convert h using 1
  unfold mellinInv
  congr 1
  exact integral_congr_ae (Eventually.of_forall fun y ↦ by
    change _ • onePrimeTransform p (vertical 1 y) = _ • mellin (onePrimeProfile p) (vertical 1 y)
    rw [he y])

/-- On the left line the radial multiplier has norm exactly r. -/
private theorem onePrime_left_inversion_tendsto (p : Nat.Primes) :
    Tendsto (mellinInv (-1) (onePrimeTransform p)) (𝓝[>] 0) (𝓝 0) := by
  let C := (1 / (2 * Real.pi)) * ∫ y : ℝ, ‖onePrimeTransform p (vertical (-1) y)‖
  have hlim : Tendsto (fun r : ℝ ↦ r * C) (𝓝[>] 0) (𝓝 0) := by
    simpa only [id_eq, zero_mul] using (continuous_id.continuousAt.continuousWithinAt.tendsto
      (x := (0 : ℝ)) (s := Ioi 0)).mul_const C
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with r hr
  have hr₀ : 0 < r := hr
  have h (y : ℝ) : ‖(r : ℂ) ^ (-vertical (-1) y)‖ = r := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hr₀, Complex.neg_re, vertical_re,
      neg_neg, Real.rpow_one]
  unfold mellinInv
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)).trans_eq ?_
  simp only [norm_smul, h, integral_const_mul, C]
  ring

/-- Paper: Example 8.1.2.5, p. 406. Subtracting the logarithm and the sum of the
nonzero-pole contributions from the orbit sum leaves the double-pole constant in the limit. -/
theorem onePrimeExpansion (p : Nat.Primes) :
    Tendsto (fun r : ℝ ↦ onePrimeProfile p r - (2 * Real.log (1 / r) / Real.log p.val : ℝ) -
      oscillation p (Real.log r)) (𝓝[>] 0)
      (𝓝 (1 - ((Real.eulerMascheroniConstant + Real.log Real.pi) / Real.log p.val : ℝ) : ℂ)) := by
  let c : ℂ := 1 - ((Real.eulerMascheroniConstant + Real.log Real.pi) / Real.log p.val : ℝ)
  have h := (onePrime_left_inversion_tendsto p).const_add c
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with r hr
  have hr₀ : 0 < r := hr
  have he := onePrime_contour_shift p r hr₀
  rw [onePrime_right_inversion p hr₀, onePrimeInversion_zero p r hr₀] at he
  simp only [one_div, Real.log_inv, mul_neg, neg_div, Complex.ofReal_neg]
  dsimp only [c]
  linear_combination -he

/-- Paper: Example 8.1.3.4, p. 414. The Mellin transform of the projected
Gaussian uses the section's S-local zeta function on the trivial norm-twist chart. -/
def zeta (S : Finset RatPlace) (s : ℂ) : ℂ :=
  sLocalIdelicZFunction (test S)
    (quasiCharacterNormTwist (G := SIdeleQuotient ℚ S) (sIdeleQuotientNorm ℚ S)
      (isProperMap_sIdeleQuotientNorm ℚ S).continuous 1 s)

/-- Paper: Example 8.1.3.4, p. 414. The function H is the meromorphic product
of the Mellin transform and its finite Euler denominators.
Deviation: Lean uses meromorphic normal form to fill in values at canceled poles. -/
def cleared (S : Finset RatPlace) : ℂ → ℂ :=
  toMeromorphicNFOn (fun s ↦ reciprocalPartialHeckeEulerProduct (F := ℚ) 1 S s * zeta S s) univ

set_option quotPrecheck false in
local notation "chart(" S ")" => (quasiCharacterNormTwist (G := SIdeleQuotient ℚ S)
  (sIdeleQuotientNorm ℚ S) (isProperMap_sIdeleQuotientNorm ℚ S).continuous
  ((⟨Circle.coeHom, continuous_subtype_val⟩ : Circle →ₜ* ℂ).comp
    (1 : PontryaginDual (SIdeleQuotient ℚ S))))

private theorem zeta_normalForm (S : Finset RatPlace) : MeromorphicNFOn (zeta S) univ := by
  exact sLocalIdelicZFunction_meromorphic (test S) 1

private theorem gamma_normalForm : MeromorphicNFOn Complex.Gammaℝ univ := by
  apply meromorphicNFOn_fun_inv.mp
  exact (show AnalyticOnNhd ℂ (fun z ↦ (Complex.Gammaℝ z)⁻¹) univ from
    fun z _ ↦ Complex.differentiable_Gammaℝ_inv.analyticAt z).meromorphicNFOn

private theorem meromorphicNF_eq_of_codiscrete {f g : ℂ → ℂ} (hf : MeromorphicNFOn f univ)
    (hg : MeromorphicNFOn g univ) (h : f =ᶠ[codiscrete ℂ] g) : f = g := by
  funext z
  exact (((hf (mem_univ z)).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds (hg (mem_univ z))).mp
    (nhdsNE_le_codiscrete z h)).eq_of_nhds

private theorem rat_euler_factor (v : RatPlace) (s : ℂ) :
    (finiteHeckeEulerFactor (F := ℚ) 1 v s)⁻¹ = 1 - (v.asIdeal.absNorm : ℂ) ^ (-s) := by
  have hval (u : (v.adicCompletion ℚ)ˣ) :
      (ideleClassNormTwist (F := ℚ) 1 0).restrict v u = 1 := by
    rw [HeckeCharacter.restrict, MulChar.ofUnitHom_coe]
    change (1 : ℂ) * _ ^ (0 : ℂ) = 1
    simp
  have hu := HeckeCharacter.isUnramifiedAt_iff.mpr fun u ↦
    hval (Units.map (v.adicCompletionIntegers ℚ).subtype.toMonoidHom u)
  let val : Valuation (v.adicCompletion ℚ) (WithZero (Multiplicative ℤ)) := Valued.v
  obtain ⟨π, hπ⟩ := val.exists_isUniformizer_of_isCyclic_of_nontrivial
  have hπval : (ideleClassNormTwist (F := ℚ) 1 0).restrict v (π : v.adicCompletion ℚ) = 1 :=
    hval (Units.mk0 (π : v.adicCompletion ℚ) hπ.ne_zero)
  rw [finiteHeckeEulerFactor, ite_eq_left hu, inv_inv, hu.localValue_eq π hπ,
    hπval, one_mul]

private theorem rat_euler_differentiable (S : Finset RatPlace) :
    Differentiable ℂ (reciprocalPartialHeckeEulerProduct (F := ℚ) 1 S) := by
  rw [show reciprocalPartialHeckeEulerProduct (F := ℚ) 1 S =
    (fun z ↦ ∏ v ∈ S, (1 - (v.asIdeal.absNorm : ℂ) ^ (-z))) from
    funext fun z ↦ by simp only [reciprocalPartialHeckeEulerProduct, rat_euler_factor]]
  refine Differentiable.fun_finsetProd fun v _ ↦ (differentiable_const _).sub ?_
  exact differentiable_id.neg.const_cpow
    (Or.inl (Nat.cast_ne_zero.mpr (NumberField.HeightOneSpectrum.one_lt_absNorm v).ne_zero))

private theorem rat_euler_ne_zero (S : Finset RatPlace) {s : ℂ} (hs : 0 < s.re) :
    reciprocalPartialHeckeEulerProduct (F := ℚ) 1 S s ≠ 0 := by
  simp only [reciprocalPartialHeckeEulerProduct, rat_euler_factor]
  apply Finset.prod_ne_zero_iff.mpr
  intro v _
  have hq : (1 : ℝ) < v.asIdeal.absNorm := by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v
  have hp : ‖(v.asIdeal.absNorm : ℂ) ^ (-s)‖ < 1 := by
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans hq),
      Complex.neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg hq (neg_neg_of_pos hs)
  intro he
  exact hp.ne (by rw [← sub_eq_zero.mp he, norm_one])

/-- The rational test is the unscaled Gaussian tensor used for the normalized local zeta integral. -/
private theorem test_factors (S : Finset RatPlace) (s : ℂ) (x : SAdeleRing ℚ S) :
    test S (Multiplicative.ofAdd x) =
      (∏ w : InfinitePlace ℚ, infiniteStandardGaussian w 1 (Multiplicative.ofAdd (x.1 w))) *
        ∏ v : S, finiteStandardGaussian_prev v.val (sLocalFiniteRestriction v (chart(S) s))
          (Multiplicative.ofAdd (x.2 v)) := by
  let : Unique (InfinitePlace ℚ) := ⟨⟨Rat.infinitePlace⟩, fun _ ↦ Subsingleton.elim _ _⟩
  rw [Fintype.prod_unique]
  change _ = infiniteStandardGaussian Rat.infinitePlace 1 _ * _
  have harch : infiniteStandardGaussian Rat.infinitePlace 1 (Multiplicative.ofAdd
      (x.1 Rat.infinitePlace)) = (Real.exp (-Real.pi * ‖x.1 Rat.infinitePlace‖ ^ 2) : ℂ) := by
    let e := InfinitePlace.Completion.ringEquivRealOfIsReal Rat.isReal_infinitePlace
    let i := InfinitePlace.Completion.isometryEquivRealOfIsReal Rat.isReal_infinitePlace
    have he (y : Rat.infinitePlace.Completion) : |e y| = ‖y‖ :=
      i.isometry.norm_map_of_map_zero (map_zero e) y
    simp only [infiniteStandardGaussian, infiniteStandardGaussianValue, Rat.isReal_infinitePlace,
      dite_true, PontryaginDual.one_apply, ite_true, one_mul]
    change ((Real.exp (-Real.pi * (e (x.1 Rat.infinitePlace)) ^ 2) : ℝ) : ℂ) = _
    rw [← he, sq_abs]
  have hfin (v : S) : finiteStandardGaussian_prev v.val (sLocalFiniteRestriction v (chart(S) s))
      (Multiplicative.ofAdd (x.2 v)) = if x.2 v ∈ v.val.adicCompletionIntegers ℚ then 1 else 0 := by
    have hunr (u : (v.val.adicCompletion ℚ)ˣ)
        (hu : u ∈ (v.val.adicCompletionIntegers ℚ).units) :
        sLocalFiniteRestriction v (chart(S) s) u = 1 := by
      obtain ⟨y, hy⟩ : ∃ y : SIdeleQuotient ℚ S, ∀ c : QuasiCharacter (SIdeleQuotient ℚ S),
          sLocalFiniteRestriction v c u = c y := ⟨_, fun _ ↦ rfl⟩
      have hn := sLocalFiniteRestriction_norm v u
      rw [hy] at hn ⊢
      let N : ℂ := ((sIdeleQuotientNorm ℚ S y : ℝ≥0) : ℝ)
      change (1 : ℂ) * N ^ (1 : ℂ) = _ at hn
      change (1 : ℂ) * N ^ s = _
      rw [one_mul, Complex.cpow_one] at hn
      rw [one_mul, hn]
      change (‖u.val‖ : ℂ) ^ s = 1
      rw [Valued.toNormedField.norm_eq_one_iff.mpr
        (HeightOneSpectrum.adicCompletionIntegers.mem_units_iff_valued_eq_one.mp hu),
        Complex.ofReal_one, Complex.one_cpow]
    change finiteStandardGaussianValue_prev v.val _ (x.2 v) = _
    rw [finiteStandardGaussianValue_prev, ite_eq_left hunr, indicator_apply]
    rfl
  change test S (Multiplicative.ofAdd x) =
    infiniteStandardGaussian Rat.infinitePlace 1 (Multiplicative.ofAdd (x.1 Rat.infinitePlace)) * _
  have htest : test S (Multiplicative.ofAdd x) =
      if ∀ v : S, x.2 v ∈ v.val.adicCompletionIntegers ℚ then
        (Real.exp (-Real.pi * ‖x.1 Rat.infinitePlace‖ ^ 2) : ℂ) else 0 :=
    (sLocalHomogeneousAdelicTheta_rat_gaussian_log_lower S).choose_spec.1 x
  rw [harch, htest]
  simp_rw [hfin]
  split_ifs with h
  · simp [h]
  · obtain ⟨v, hv⟩ := not_forall.mp h
    rw [Finset.prod_eq_zero (Finset.mem_univ v) (ite_eq_right hv), mul_zero]

private theorem test_normalized (S : Finset RatPlace) (s : ℂ) :
    sLocalNormalizedZFunction (test S) (chart(S) s) =
      ((∏ v : S, ((finiteLocalMultiplicativeTamagawaMeasure ℚ v.val)
        (v.val.adicCompletionIntegers ℚ).units).toReal : ℝ) : ℂ) := by
  exact sLocalNormalizedZFunction_unscaledGaussian 1 s (fun _ ↦ 1)
    (fun w ↦ ContinuousMonoidHom.ext fun _ ↦ rfl) (test S) (test_factors S s)

private theorem rat_partial_product (S : Finset RatPlace) (s : ℂ) :
    sLocalHeckeL (chart(S) s) =
      Complex.Gammaℝ s * (reciprocalPartialHeckeEulerProduct (F := ℚ) 1 S s)⁻¹ := by
  have ht : ideleClassNormTwist (F := ℚ) 1 0 = 1 := by
    ext1 g
    change (1 : ℂ) * _ ^ (0 : ℂ) = 1
    rw [Complex.cpow_zero, mul_one]
  have hu : ideleClassNormTwist (F := ℚ) 1 0 ∈ unramifiedOutside ℚ S := by
    rw [ht]
    exact (mem_unramifiedOutside_iff ℚ S 1).mpr (fun _ _ _ ↦ rfl)
  have hbase : sIdeleRestriction ℚ S ⟨ideleClassNormTwist (F := ℚ) 1 0, hu⟩ = chart(S) 0 := by
    ext1 x
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    rw [sIdeleRestriction_mk]
    change ideleClassNormTwist (F := ℚ) 1 0 (QuotientGroup.mk (sIdeleInsertion ℚ S g)) =
      (1 : ℂ) * _ ^ (0 : ℂ)
    rw [ht, Complex.cpow_zero, mul_one]
    rfl
  have hRank : Module.finrank ℚ ℚ = 1 := Module.finrank_self ℚ
  have hR := InfinitePlace.nrRealPlaces_eq_one_of_finrank_eq_one hRank
  have hC := InfinitePlace.nrComplexPlaces_eq_zero_of_finrank_eq_one hRank
  have h := sLocalHeckeL_eq_partialEulerProduct 1 1 hu hbase s
  rw [heckeGammaFactor_one, hR, hC, pow_one, pow_zero, mul_one] at h
  rw [h, reciprocalPartialHeckeEulerProduct, Finset.prod_inv_distrib]
  rw [← Finset.prod_coe_sort S, inv_inv]

private theorem rat_unitMass_pos (v : RatPlace) :
    0 < ((finiteLocalMultiplicativeTamagawaMeasure ℚ v)
      (v.adicCompletionIntegers ℚ).units).toReal := by
  rw [finiteLocalMultiplicativeTamagawaMeasure_integerUnits, ENNReal.toReal_pos_iff]
  refine ⟨ENNReal.inv_pos.mpr ENNReal.ofReal_ne_top, ENNReal.inv_lt_top.mpr ?_⟩
  apply ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr (pow_pos ?_ _))
  exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v).trans' zero_lt_one

/-- Paper: Example 8.1.3.4, p. 414. H is a positive real multiple of
`π^(-s/2) Γ(s/2)`. -/
theorem cleared_eq_gamma (S : Finset RatPlace) :
    ∃ c > (0 : ℝ), ∀ s, cleared S s = c * Complex.Gammaℝ s := by
  let c := ∏ v : S, ((finiteLocalMultiplicativeTamagawaMeasure ℚ v.val)
    (v.val.adicCompletionIntegers ℚ).units).toReal
  have hc : 0 < c := Finset.prod_pos fun v _ ↦ rat_unitMass_pos v.val
  let f (s : ℂ) := reciprocalPartialHeckeEulerProduct (F := ℚ) 1 S s * zeta S s
  let g (s : ℂ) := (c : ℂ) * Complex.Gammaℝ s
  have hf : MeromorphicOn f univ := fun z hz ↦
    ((rat_euler_differentiable S).analyticAt z).meromorphicAt.mul
      ((zeta_normalForm S hz).meromorphicAt)
  have hg : MeromorphicNFOn g univ := by
    exact (meromorphicNFOn_fun_const_smul_iff_meromorphicNFOn
      (Complex.ofReal_ne_zero.mpr hc.ne')).mpr gamma_normalForm
  have hpos (s : ℂ) (hs : 0 < s.re) : f s = g s := by
    have h := test_normalized S s
    change sLocalNormalizedZFunction (test S) (chart(S) s) = (c : ℂ) at h
    rw [sLocalNormalizedZFunction_eq_div (test S) 1 hs,
      ← sLocalIdelicZFunction_eq_integral (test S) ⟨1, s, hs, rfl⟩,
      rat_partial_product] at h
    change zeta S s / _ = _ at h
    have hP := rat_euler_ne_zero S hs
    have hΓ := Complex.Gammaℝ_ne_zero_of_re_pos hs
    rw [div_eq_iff (mul_ne_zero hΓ (inv_ne_zero hP))] at h
    dsimp only [f, g]
    rw [h]
    field_simp
  have hnear : ∀ᶠ s in 𝓝 (1 : ℂ), 0 < s.re :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
  have ho : meromorphicOrderAt (f - g) 1 = ⊤ :=
    meromorphicOrderAt_eq_top_iff.mpr
      ((hnear.filter_mono nhdsWithin_le_nhds).mono fun s hs ↦ sub_eq_zero.mpr (hpos s hs))
  have he : f =ᶠ[codiscrete ℂ] g := by
    apply eventuallyEq_codiscrete_iff_forall_eventuallyEq_nhdsNE.mpr
    intro z
    have hz := (hf.sub hg.meromorphicOn).meromorphicOrderAt_eq_top_of_isPreconnected
      isPreconnected_univ (mem_univ _) (mem_univ z) ho
    exact (meromorphicOrderAt_eq_top_iff.mp hz).mono fun s hs ↦ sub_eq_zero.mp hs
  exact ⟨c, hc, congrFun (meromorphicNF_eq_of_codiscrete (meromorphicNFOn_toMeromorphicNFOn f univ) hg
    ((toMeromorphicNFOn_eqOn_codiscrete hf).symm.trans he))⟩

private theorem gamma_eq_scaled_zeta :
    ∃ d : ℂ, ∀ z, Complex.Gammaℝ z = d * zeta ∅ z := by
  have he : cleared ∅ = zeta ∅ := by
    change toMeromorphicNFOn
      (fun s ↦ reciprocalPartialHeckeEulerProduct (F := ℚ) 1 ∅ s * zeta ∅ s) univ = zeta ∅
    simpa only [reciprocalPartialHeckeEulerProduct, Finset.prod_empty, one_mul] using
      (toMeromorphicNFOn_eq_self.mpr (zeta_normalForm ∅))
  obtain ⟨c, hc, h⟩ := cleared_eq_gamma ∅
  refine ⟨(c : ℂ)⁻¹, fun z ↦ ?_⟩
  rw [← he, h, ← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hc.ne'), one_mul]

private theorem gamma_verticalIntegrable (b : ℝ) (hb : 0 < b) :
    Complex.VerticalIntegrable Complex.Gammaℝ b := by
  obtain ⟨d, hd⟩ := gamma_eq_scaled_zeta
  have hs : UniformlySchwartzOnStrip (zeta ∅) (b / 2) (b + 1) := by
    change UniformlySchwartzOnStrip
      (fun z ↦ sLocalIdelicZFunction (test ∅) (chart(∅) z)) (b / 2) (b + 1)
    simpa only [iteratedDeriv_zero] using
      sLocalIdelicZFunction_schwartzOnStrip (test ∅) 1 (b / 2) (b + 1) (by linarith) (by linarith) 0
  have h := hs.verticalIntegrable b ⟨by linarith, by linarith⟩
  exact (h.const_mul d).congr (Eventually.of_forall fun y ↦ (hd _).symm)

/-- Paper: Example 8.1.3.4, p. 414. On the positive ray the inverse Mellin
transform of H is a positive multiple of the Gaussian. -/
theorem cleared_inverse (S : Finset RatPlace) (b : ℝ) (hb : b ∈ Ioo 0 (1 / 2)) :
    ∃ c > (0 : ℝ), ∀ y > (0 : ℝ),
      mellinInv b (cleared S) y = (c * Real.exp (-Real.pi * y ^ 2) : ℝ) := by
  obtain ⟨c, hc, hcleared⟩ := cleared_eq_gamma S
  let f (y : ℝ) : ℂ := (c : ℂ) • rad y
  have hm (z : ℂ) (hz : 0 < z.re) : mellin f z = cleared S z := by
    rw [mellin_const_smul, (mellin_infty z hz).2, hcleared, Complex.Gammaℝ_def, smul_eq_mul]
  have hv : Complex.VerticalIntegrable (mellin f) b := by
    apply ((gamma_verticalIntegrable b hb.1).const_mul (c : ℂ)).congr
    refine Eventually.of_forall fun y ↦ ?_
    change (c : ℂ) * Complex.Gammaℝ ((b : ℂ) + y * Complex.I) =
      mellin f ((b : ℂ) + y * Complex.I)
    rw [hm _ (by simpa using hb.1), hcleared]
  refine ⟨2 * c, mul_pos (by norm_num) hc, fun y hy ↦ ?_⟩
  have he : mellinInv b (cleared S) y = mellinInv b (mellin f) y := by
    unfold mellinInv
    congr 1
    apply integral_congr_ae
    refine .of_forall fun t ↦ ?_
    change (y : ℂ) ^ (-((b : ℂ) + t * Complex.I)) • cleared S ((b : ℂ) + t * Complex.I) =
      (y : ℂ) ^ (-((b : ℂ) + t * Complex.I)) • mellin f ((b : ℂ) + t * Complex.I)
    rw [hm _ (by simpa using hb.1)]
  have hcont : Continuous f := by dsimp only [f]; fun_prop
  rw [he, mellinInv_mellin_eq b f hy
    ((mellin_infty (b : ℂ) (by simpa using hb.1)).1.const_smul _) hv hcont.continuousAt]
  simp only [f, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_ofNat]
  ring

set_option quotPrecheck false in
local notation "qNorm" v => ((v).val.asIdeal.absNorm : ℝ)

/-- Paper: Example 8.1.3.4, p. 414. The logarithmic size of a nonnegative
tuple is the sum of its entries weighted by the prime logarithms. -/
def logSize {S : Finset RatPlace} (n : S → ℕ) : ℝ := ∑ v, n v * Real.log (qNorm v)

private theorem qNorm_gt_one {S : Finset RatPlace} (v : S) : 1 < qNorm v := by
  exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v.val

/-- Paper: Example 8.1.3.4, p. 414. Every tuple term in the first proof of the
logarithmic bound is real and nonnegative. -/
theorem summand_nonneg (S : Finset RatPlace) (b : ℝ) (hb : b ∈ Ioo 0 (1 / 2))
    (r : ℝ) (hr : 0 < r) (n : S → ℕ) :
    mellinInv b (cleared S) (r * ∏ v, (qNorm v) ^ n v) ∈
      Complex.ofReal '' Ici 0 := by
  obtain ⟨c, hc, hg⟩ := cleared_inverse S b hb
  have hy : 0 < r * ∏ v, (qNorm v) ^ n v := mul_pos hr
    (Finset.prod_pos fun v _ ↦ pow_pos (zero_lt_one.trans (qNorm_gt_one v)) _)
  rw [hg _ hy]
  exact ⟨_, mul_nonneg hc.le (Real.exp_pos _).le, rfl⟩

/-- Paper: Example 8.1.3.4, p. 414. The box with coordinate bounds
`L/(r log p)` lies in the simplex of logarithmic size at most L. -/
theorem box_logSize (S : Finset RatPlace) (hS : 0 < S.card) :
    ∀ᶠ L : ℝ in atTop, ∀ n : S → ℕ, (∀ v, n v ≤ L / (S.card * Real.log (qNorm v))) →
      logSize n ≤ L := by
  have hcard : 0 < (S.card : ℝ) := Nat.cast_pos.mpr hS
  refine Eventually.of_forall fun L n hn ↦ ?_
  calc
    logSize n ≤ ∑ _v : S, L / S.card := by
      apply Finset.sum_le_sum
      intro v _
      have hv := (le_div_iff₀ (mul_pos hcard (Real.log_pos (qNorm_gt_one v)))).mp (hn v)
      apply (le_div_iff₀ hcard).mpr
      convert hv using 1
      ring
    _ = L := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
      mul_comm, div_mul_cancel₀ _ hcard.ne']

/-- Paper: Example 8.1.3.4, p. 414. Every tuple in the specified box makes
a contribution bounded below by the same positive constant for all large L. -/
theorem box_summand_lower (S : Finset RatPlace) (hS : 0 < S.card)
    (b : ℝ) (hb : b ∈ Ioo 0 (1 / 2)) :
    ∃ c > (0 : ℝ), ∀ᶠ L : ℝ in atTop, ∀ n : S → ℕ,
      (∀ v, n v ≤ L / (S.card * Real.log (qNorm v))) →
      c ≤ (mellinInv b (cleared S) (Real.exp (-L) * ∏ v, (qNorm v) ^ n v)).re := by
  obtain ⟨c, hc, hg⟩ := cleared_inverse S b hb
  refine ⟨c * Real.exp (-Real.pi), mul_pos hc (Real.exp_pos _), ?_⟩
  filter_upwards [box_logSize S hS] with L hL
  intro n hn
  let P : ℝ := ∏ v, (qNorm v) ^ n v
  have hP : 0 < P := Finset.prod_pos fun v _ ↦ pow_pos (zero_lt_one.trans (qNorm_gt_one v)) _
  let y := Real.exp (-L) * P
  have hy : 0 < y := mul_pos (Real.exp_pos _) hP
  have hlog : Real.log P = logSize n := by
    dsimp only [P, logSize]
    rw [Real.log_prod (fun v _ ↦ pow_ne_zero _ (zero_lt_one.trans (qNorm_gt_one v)).ne')]
    simp only [Real.log_pow]
  have hle : y ≤ 1 := by
    rw [← Real.log_le_log_iff hy zero_lt_one, Real.log_one]
    change Real.log (Real.exp (-L) * P) ≤ 0
    rw [Real.log_mul (Real.exp_pos _).ne' hP.ne', Real.log_exp, hlog]
    linarith [hL n hn]
  change _ ≤ (mellinInv b (cleared S) y).re
  rw [hg _ hy, Complex.ofReal_re]
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hc.le
  simpa only [one_pow, mul_one] using
    mul_le_mul_of_nonpos_left (pow_le_pow_left₀ hy.le hle 2) (neg_nonpos.mpr Real.pi_pos.le)

/-- Paper: Example 8.1.3.4, p. 414. The number of tuples in the box is at
least a positive constant times the indicated power of L. -/
theorem box_count (S : Finset RatPlace) (hS : 0 < S.card) :
    ∃ c > (0 : ℝ), ∀ᶠ L : ℝ in atTop, c * L ^ S.card ≤
      ({n : S → ℕ | ∀ v, n v ≤ L / (S.card * Real.log (qNorm v))}.ncard : ℝ) := by
  classical
  let D (v : S) : ℝ := S.card * Real.log (qNorm v)
  have hD (v : S) : 0 < D v := mul_pos (Nat.cast_pos.mpr hS) (Real.log_pos (qNorm_gt_one v))
  refine ⟨∏ v, (D v)⁻¹, Finset.prod_pos fun v _ ↦ inv_pos.mpr (hD v), ?_⟩
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with L hL
  let N (v : S) := ⌊L / D v⌋₊ + 1
  let B : Set (S → ℕ) := {n | ∀ v, n v ≤ L / D v}
  change (∏ v, (D v)⁻¹) * L ^ S.card ≤ (B.ncard : ℝ)
  let e : B ≃ ((v : S) → Fin (N v)) :=
    { toFun := fun n v ↦ ⟨n.val v, Nat.lt_succ_of_le (Nat.le_floor (n.property v))⟩
      invFun := fun n ↦ ⟨fun v ↦ n v, fun v ↦
        (Nat.le_floor_iff (div_nonneg hL (hD v).le)).mp (Nat.le_of_lt_succ (n v).isLt)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hB : B.ncard = ∏ v, N v := by
    rw [← Nat.card_coe_set_eq, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_pi]
    simp only [Fintype.card_fin]
  rw [hB, Nat.cast_prod, ← Fintype.card_coe S, ← Finset.card_univ,
    ← Finset.prod_const, ← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod₀
  · exact fun v _ ↦ mul_nonneg (inv_nonneg.mpr (hD v).le) hL
  · intro v _
    rw [mul_comm, ← div_eq_mul_inv]
    exact (Nat.lt_floor_add_one _).le.trans_eq (by simp [N])

/-- Paper: Example 8.1.3.4, p. 414. The projected Gaussian attains the
logarithmic exponent equal to the number of finite places. -/
theorem projected_lower (S : Finset RatPlace) :
    ∃ c > (0 : ℝ), ∀ᶠ g in comap (normQ S) (𝓝[>] 0),
      c * (-Real.log ((normQ S) g)) ^ S.card ≤
        ‖sLocalHomogeneousAdelicTheta ℚ S 1 (test S) g‖ := by
  exact (sLocalHomogeneousAdelicTheta_rat_gaussian_log_lower S).choose_spec.2

local notation "places(" p "," q ")" => ({place p, place q} : Finset RatPlace)
local notation "residueH(" p "," q ")" => complexResidue (cleared (places(p,q))) 0

private theorem gamma_simple_pole :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ g 0 = 2 ∧
      Complex.Gammaℝ =ᶠ[𝓝[≠] (0 : ℂ)] fun z ↦ g z / z := by
  let g (z : ℂ) := (2 * (Real.pi : ℂ)) * Complex.Gammaℝ (z + 2)
  have hA : AnalyticAt ℂ Complex.Gammaℝ 2 := by
    have h := (Complex.differentiable_Gammaℝ_inv.analyticAt (2 : ℂ)).inv
      (inv_ne_zero (Complex.Gammaℝ_ne_zero_of_re_pos (by norm_num)))
    exact h.congr (Eventually.of_forall fun z ↦ inv_inv (Complex.Gammaℝ z))
  have hg : AnalyticAt ℂ g 0 := by
    have hshift : AnalyticAt ℂ (fun z : ℂ ↦ z + 2) 0 := analyticAt_id.add analyticAt_const
    have hcomp : AnalyticAt ℂ (fun z : ℂ ↦ Complex.Gammaℝ (z + 2)) 0 :=
      hA.comp_of_eq hshift (zero_add _)
    exact analyticAt_const.mul hcomp
  have he : ∀ᶠ z in 𝓝[≠] (0 : ℂ), g z = z * Complex.Gammaℝ z := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hz₀ : z ≠ 0 := hz
    dsimp only [g]
    rw [Complex.Gammaℝ_add_two hz₀]
    field_simp [Real.pi_ne_zero]
  refine ⟨g, hg, tendsto_nhds_unique
    (hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (Complex.Gammaℝ_residue_zero.congr' (he.mono fun _ hz ↦ hz.symm)), ?_⟩
  filter_upwards [he, self_mem_nhdsWithin] with z hz hzmem
  have hz₀ : z ≠ 0 := hzmem
  rw [hz, mul_comm, mul_div_cancel_right₀ _ hz₀]

/-- Paper: Example 8.1.3.4, p. 414. The residue A of H at zero for the two
distinct finite primes is a positive real number. -/
theorem twoPrimeResidue_pos (p q : Nat.Primes) (hpq : p ≠ q) :
    residueH(p,q) ∈ Complex.ofReal '' Ioi 0 := by
  obtain ⟨c, hc, hcleared⟩ := cleared_eq_gamma (places(p,q))
  obtain ⟨g, hg, hg₀, he⟩ := gamma_simple_pole
  refine ⟨2 * c, mul_pos (by norm_num) hc, ?_⟩
  have h : cleared (places(p,q)) =ᶠ[𝓝[≠] (0 : ℂ)]
      fun z ↦ (c * g z) / (z - 0) := by
    filter_upwards [he] with z hz
    rw [hcleared, hz, sub_zero, mul_div_assoc]
  have hA : AnalyticAt ℂ (fun z ↦ (c : ℂ) * g z) 0 := analyticAt_const.mul hg
  rw [residue_congr_punctured h, complexResidue_div_sub hA]
  simp [hg₀, mul_comm]

private theorem twoPrimeEuler (p q : Nat.Primes) (hpq : p ≠ q) (s : ℂ) :
    reciprocalPartialHeckeEulerProduct (F := ℚ) 1 (places(p,q)) s =
      (1 - (p.val : ℂ) ^ (-s)) * (1 - (q.val : ℂ) ^ (-s)) := by
  have hne : place p ≠ place q := fun h ↦ hpq (Equiv.injective _ h)
  rw [reciprocalPartialHeckeEulerProduct, Finset.prod_insert (by simpa using hne),
    Finset.prod_singleton, rat_euler_factor, rat_euler_factor, onePrime_absNorm, onePrime_absNorm]

/-- Paper: Example 8.1.3.4, p. 414. The continued Mellin transform is H
divided by the two finite Euler denominators.
Deviation: Lean expresses the meromorphic identity using normal form. -/
theorem twoPrimeMellin (p q : Nat.Primes) (hpq : p ≠ q) :
    zeta (places(p,q)) = toMeromorphicNFOn (fun s ↦ cleared (places(p,q)) s /
      ((1 - (p.val : ℂ) ^ (-s)) * (1 - (q.val : ℂ) ^ (-s)))) univ := by
  let S := places(p,q)
  let E := reciprocalPartialHeckeEulerProduct (F := ℚ) 1 S
  have hE : AnalyticOnNhd ℂ E univ := fun z _ ↦ (rat_euler_differentiable S).analyticAt z
  have hf : MeromorphicOn (fun s ↦ E s * zeta S s) univ :=
    hE.meromorphicOn.mul (zeta_normalForm S).meromorphicOn
  have he : ∀ᶠ s in codiscrete ℂ, E s ≠ 0 := by
    apply hE.meromorphicOn.eventually_codiscreteWithin_apply_ne_zero
    intro s hs ho
    have h₁ := hE.meromorphicOn.meromorphicOrderAt_eq_top_of_isPreconnected
      isPreconnected_univ hs (mem_univ (1 : ℂ)) ho
    have h₀ := (hE 1 (mem_univ 1)).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr
      (rat_euler_ne_zero S (s := 1) (by simp))
    simp [h₀] at h₁
  have hd : MeromorphicOn (fun s ↦ cleared S s / E s) univ :=
    (meromorphicNFOn_toMeromorphicNFOn _ _).meromorphicOn.div hE.meromorphicOn
  have hq : zeta S =ᶠ[codiscrete ℂ] (fun s ↦ cleared S s / E s) := by
    filter_upwards [he, toMeromorphicNFOn_eqOn_codiscrete hf] with s hs h
    exact (eq_div_iff hs).mpr ((mul_comm _ _).trans h)
  have hZ := meromorphicNF_eq_of_codiscrete (zeta_normalForm S) (meromorphicNFOn_toMeromorphicNFOn _ _)
    (hq.trans (toMeromorphicNFOn_eqOn_codiscrete hd))
  simpa only [E, S, twoPrimeEuler p q hpq] using hZ

private theorem gamma_scaled_order_zero {c : ℂ} (hc : c ≠ 0) :
    meromorphicOrderAt (fun z ↦ c * Complex.Gammaℝ z) 0 = -1 := by
  obtain ⟨g, hg, hg₀, he⟩ := gamma_simple_pole
  have hM : MeromorphicAt (fun z ↦ c * Complex.Gammaℝ z) 0 :=
    analyticAt_const.meromorphicAt.mul ((gamma_normalForm (mem_univ 0)).meromorphicAt)
  refine (meromorphicOrderAt_eq_int_iff hM).mpr ⟨fun z ↦ c * g z, analyticAt_const.mul hg, ?_, ?_⟩
  · exact mul_ne_zero hc (hg₀.trans_ne two_ne_zero)
  · filter_upwards [he] with z hz
    simp only [hz, sub_zero, zpow_neg_one, smul_eq_mul, div_eq_mul_inv]
    ring

private theorem primeDenom_analyticOrder_zero (p : Nat.Primes) :
    analyticOrderAt (fun z : ℂ ↦ 1 - (p.val : ℂ) ^ (-z)) 0 = 1 := by
  have hp : 1 < (p.val : ℝ) := by exact_mod_cast p.prop.one_lt
  let l : ℂ := Real.log p.val
  have he : (fun z : ℂ ↦ 1 - (p.val : ℂ) ^ (-z)) =
      fun z ↦ 1 - Complex.exp ((-z) * l) := by
    funext z
    rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr p.prop.ne_zero), ← Complex.natCast_log]
    dsimp only [l]
    rw [mul_comm (-z)]
  have hd : HasDerivAt (fun z : ℂ ↦ 1 - (p.val : ℂ) ^ (-z)) l 0 := by
    rw [he]
    simpa only [id, neg_zero, zero_mul, Complex.exp_zero, one_mul, neg_one_mul, neg_neg] using
      (((hasDerivAt_neg (0 : ℂ)).mul_const l).cexp.const_sub (1 : ℂ))
  have hA : AnalyticAt ℂ (fun z : ℂ ↦ 1 - (p.val : ℂ) ^ (-z)) 0 := by
    rw [he]
    exact analyticAt_const.sub ((analyticAt_id.neg.mul analyticAt_const).cexp')
  apply hA.analyticOrderAt_eq_one_of_zero_deriv_ne_zero
  · simp
  · rw [hd.deriv]
    exact Complex.ofReal_ne_zero.mpr (Real.log_pos hp).ne'

/-- Paper: Example 8.1.3.4, p. 414. The Gaussian Mellin transform with two
finite primes has a triple pole at the origin. -/
theorem twoPrimeOrder (p q : Nat.Primes) (hpq : p ≠ q) :
    sLocalPolarMultiplicity (test (places(p,q))) 1 = 3 := by
  let S := places(p,q)
  let E := reciprocalPartialHeckeEulerProduct (F := ℚ) 1 S
  let H := cleared S
  have hD (a : Nat.Primes) : AnalyticAt ℂ (fun z : ℂ ↦ 1 - (a.val : ℂ) ^ (-z)) 0 :=
    ((differentiable_const (1 : ℂ)).sub
      (differentiable_id.neg.const_cpow (Or.inl (Nat.cast_ne_zero.mpr a.prop.ne_zero)))).analyticAt 0
  have hE : meromorphicOrderAt E 0 = 2 := by
    rw [show E = (fun z ↦ (1 - (p.val : ℂ) ^ (-z)) * (1 - (q.val : ℂ) ^ (-z))) from
      funext (twoPrimeEuler p q hpq)]
    change meromorphicOrderAt
      ((fun z : ℂ ↦ 1 - (p.val : ℂ) ^ (-z)) * (fun z : ℂ ↦ 1 - (q.val : ℂ) ^ (-z))) 0 = 2
    rw [meromorphicOrderAt_mul (hD p).meromorphicAt (hD q).meromorphicAt,
      (hD p).meromorphicOrderAt_eq, (hD q).meromorphicOrderAt_eq, primeDenom_analyticOrder_zero,
      primeDenom_analyticOrder_zero]
    norm_num
  have hH : meromorphicOrderAt H 0 = -1 := by
    obtain ⟨c, hc, he⟩ := cleared_eq_gamma S
    rw [show H = (fun z ↦ (c : ℂ) * Complex.Gammaℝ z) from funext he]
    exact gamma_scaled_order_zero (Complex.ofReal_ne_zero.mpr hc.ne')
  change (-(meromorphicOrderAt (zeta S) 0).untop₀).toNat = 3
  have hZ : zeta S = toMeromorphicNFOn (fun z ↦ H z / E z) univ := by
    simpa only [E, S, H, twoPrimeEuler p q hpq] using twoPrimeMellin p q hpq
  have hHm : MeromorphicOn H univ := (meromorphicNFOn_toMeromorphicNFOn _ _).meromorphicOn
  have hEm : MeromorphicOn E univ := fun z _ ↦ ((rat_euler_differentiable S).analyticAt z).meromorphicAt
  rw [hZ]
  change (-(meromorphicOrderAt (toMeromorphicNFOn (H / E) univ) 0).untop₀).toNat = 3
  rw [meromorphicOrderAt_toMeromorphicNFOn (hHm.div hEm) (mem_univ 0),
    meromorphicOrderAt_div (hHm 0 (mem_univ 0)) (hEm 0 (mem_univ 0)), hH, hE]
  rfl

/-- Removing the zero at the origin of one Euler denominator leaves its logarithm there. -/
private theorem eulerDenominator_regular (p : Nat.Primes) :
    ∃ d : ℂ → ℂ, Differentiable ℂ d ∧ d 0 = Real.log p.val ∧
      ∀ s, 1 - (p.val : ℂ) ^ (-s) = s * d s := by
  let E (s : ℂ) := 1 - (p.val : ℂ) ^ (-s)
  have hp : (p.val : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr p.property.ne_zero
  have hE (s : ℂ) : HasDerivAt E ((p.val : ℂ) ^ (-s) * Complex.log p.val) s := by
    have h := ((Complex.hasStrictDerivAt_const_cpow
      (y := -s) (.inl hp)).hasDerivAt.comp s (hasDerivAt_id s).neg).const_sub 1
    simpa only [E, Function.comp_apply, id_eq, mul_neg, mul_one, neg_neg] using h
  have hdiff : Differentiable ℂ E := fun s ↦ (hE s).differentiableAt
  have hzero : E 0 = 0 := by simp [E]
  refine ⟨dslope E 0, fun s ↦ ((hdiff.analyticAt s).dslope 0).differentiableAt, ?_, ?_⟩
  · simp only [dslope_same, (hE 0).deriv, neg_zero, Complex.cpow_zero, one_mul,
      Complex.natCast_log]
  · intro s
    simpa only [sub_zero, hzero, smul_eq_mul] using (sub_smul_dslope E 0 s).symm

/-- The gamma recurrence gives the numerator of the simple pole at zero. -/
private theorem gammaReal_regular :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G 0 ∧
      Complex.Gammaℝ =ᶠ[𝓝[≠] 0] fun s ↦ G s / (s - 0) := by
  have h₁ : AnalyticAt ℂ (Complex.Gammaℝ)⁻¹ 2 :=
    Complex.differentiable_Gammaℝ_inv.analyticAt 2
  have h₂ : AnalyticAt ℂ Complex.Gammaℝ 2 := by
    simpa only [inv_inv] using h₁.inv
      (inv_ne_zero (Complex.Gammaℝ_ne_zero_of_re_pos (by norm_num)))
  have ht : AnalyticAt ℂ (fun s : ℂ ↦ s + 2) 0 := by fun_prop
  have hG : AnalyticAt ℂ (fun s : ℂ ↦ Complex.Gammaℝ (s + 2)) 0 :=
    (show AnalyticAt ℂ Complex.Gammaℝ ((fun s : ℂ ↦ s + 2) 0) by simpa using h₂).comp (x := (0 : ℂ)) (f := fun s : ℂ ↦ s + 2) ht
  refine ⟨fun s ↦ 2 * (Real.pi : ℂ) * Complex.Gammaℝ (s + 2), analyticAt_const.mul hG, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : s ≠ 0 := mem_compl_singleton_iff.mp hs
  rw [Complex.Gammaℝ_add_two hs', sub_zero]
  field_simp

/-- On the punctured chart, multiplying by the cube of the coordinate clears the pole. -/
private theorem twoPrimeZeta_regular (p q : Nat.Primes) (hpq : p ≠ q) :
    ∃ P : ℂ → ℂ, AnalyticAt ℂ P 0 ∧
      P 0 = residueH(p,q) / (Real.log p.val * Real.log q.val : ℝ) ∧
      zeta (places(p,q)) =ᶠ[𝓝[≠] 0] fun s ↦ P s / s ^ 3 := by
  obtain ⟨c, _, hc⟩ := cleared_eq_gamma (places(p,q))
  obtain ⟨G, hG, hGamma⟩ := gammaReal_regular
  obtain ⟨d, hd, hd₀, hdp⟩ := eulerDenominator_regular p
  obtain ⟨e, he, he₀, heq⟩ := eulerDenominator_regular q
  have hH : cleared (places(p,q)) =ᶠ[𝓝[≠] 0] fun s ↦ ((c : ℂ) * G s) / (s - 0) := by
    filter_upwards [hGamma] with s hs
    rw [hc, hs, mul_div_assoc]
  have hres : residueH(p,q) = c * G 0 :=
    (residue_congr_punctured hH).trans (complexResidue_div_sub (analyticAt_const.mul hG))
  have hne : d 0 * e 0 ≠ 0 := by
    rw [hd₀, he₀]
    exact mul_ne_zero
      (Complex.ofReal_ne_zero.mpr (Real.log_pos (by exact_mod_cast p.property.one_lt)).ne')
      (Complex.ofReal_ne_zero.mpr (Real.log_pos (by exact_mod_cast q.property.one_lt)).ne')
  let P (s : ℂ) := (c : ℂ) * G s / (d s * e s)
  refine ⟨P, (analyticAt_const.mul hG).div ((hd.analyticAt 0).mul (he.analyticAt 0)) hne, ?_, ?_⟩
  · simp only [P, hres, hd₀, he₀, Complex.ofReal_mul]
  let D (s : ℂ) := cleared (places(p,q)) s / ((s * d s) * (s * e s))
  have hD : Meromorphic D := by
    intro s
    have hΓ : MeromorphicAt Complex.Gammaℝ s := (MeromorphicAt.inv_iff (f := Complex.Gammaℝ)).mp
      (Complex.differentiable_Gammaℝ_inv.analyticAt s).meromorphicAt
    have hcleared : MeromorphicAt (cleared (places(p,q))) s := by
      rw [show cleared (places(p,q)) = fun x ↦ (c : ℂ) * Complex.Gammaℝ x from funext hc]
      exact (analyticAt_const (v := (c : ℂ))).meromorphicAt.mul hΓ
    exact hcleared.div (((analyticAt_id.mul (hd.analyticAt s)).mul
      (analyticAt_id.mul (he.analyticAt s))).meromorphicAt)
  rw [twoPrimeMellin p q hpq, show (fun s ↦ cleared (places(p,q)) s /
      ((1 - (p.val : ℂ) ^ (-s)) * (1 - (q.val : ℂ) ^ (-s)))) = D by
        funext s
        simp only [D, hdp, heq]]
  filter_upwards [hD.meromorphicOn.toMeromorphicNFOn_eq_self_on_nhdsNE (mem_univ 0), hH] with s hs hsH
  rw [hs]
  dsimp only [D, P]
  rw [hsH, sub_zero]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- Paper: Example 8.1.3.4, p. 414. The coefficient at exponent minus three
is `A / (log p log q)`. -/
theorem twoPrimeLeading (p q : Nat.Primes) (hpq : p ≠ q) :
    sLocalZLaurentCoeff (test (places(p,q))) 1 (-3) =
      residueH(p,q) / (Real.log p.val * Real.log q.val : ℝ) := by
  obtain ⟨P, hP, hP₀, hz⟩ := twoPrimeZeta_regular p q hpq
  rw [← hP₀]
  change complexResidue (fun s ↦ zeta (places(p,q)) s / s ^ ((-3 : ℤ) + 1)) 0 = P 0
  refine (residue_congr_punctured (g := fun s ↦ P s / (s - 0)) ?_).trans (complexResidue_div_sub hP)
  filter_upwards [hz, self_mem_nhdsWithin] with s hs hs'
  have hne : s ≠ 0 := mem_compl_singleton_iff.mp hs'
  rw [hs, sub_zero, show (-3 : ℤ) + 1 = -(2 : ℤ) by decide, zpow_neg, zpow_ofNat]
  field_simp

/-- Paper: Example 8.1.3.4, p. 414. In logarithmic coordinates the Mellin
inversion factor is `exp(sL)`. -/
theorem inversionFactor (r : ℝ) (hr : 0 < r) (s : ℂ) :
    (r : ℂ) ^ (-s) = Complex.exp (s * (-Real.log r : ℝ)) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne'),
    ← Complex.ofReal_log hr.le, Complex.ofReal_neg]
  congr 1
  ring

/-- Paper: Example 8.1.3.4, p. 414. The coefficient of s² in the inversion
multiplier is L²/2. -/
theorem inversionFactor_quadratic (L : ℝ) :
    iteratedDeriv 2 (fun s : ℂ ↦ Complex.exp (s * L)) 0 / 2 = (L : ℂ) ^ 2 / 2 := by
  have h : (fun s : ℂ ↦ Complex.exp (s * L)) = fun s : ℂ ↦ Complex.exp ((L : ℂ) * s) :=
    funext fun s ↦ congrArg Complex.exp (mul_comm _ _)
  rw [h, iteratedDeriv_cexp_const_mul]
  simp

/-- Paper: Example 8.1.3.4, p. 414. The quadratic Taylor term of the
exponential contributes `AL² / (2 log p log q)` to the residue. -/
theorem twoPrimeQuadraticResidue (p q : Nat.Primes) (hpq : p ≠ q) (L : ℝ) :
    complexResidue (fun s ↦ (s ^ 2 * (L : ℂ) ^ 2 / 2) * zeta (places(p,q)) s) 0 =
      residueH(p,q) * L ^ 2 / (2 * Real.log p.val * Real.log q.val : ℝ) := by
  obtain ⟨P, hP, hP₀, hz⟩ := twoPrimeZeta_regular p q hpq
  have h : (fun s ↦ (s ^ 2 * (L : ℂ) ^ 2 / 2) * zeta (places(p,q)) s) =ᶠ[𝓝[≠] 0]
      fun s ↦ (((L : ℂ) ^ 2 / 2) * P s) / (s - 0) := by
    filter_upwards [hz, self_mem_nhdsWithin] with s hs hs'
    have hne : s ≠ 0 := mem_compl_singleton_iff.mp hs'
    rw [hs, sub_zero]
    field_simp
  have hA : AnalyticAt ℂ (fun s ↦ ((L : ℂ) ^ 2 / 2) * P s) 0 := analyticAt_const.mul hP
  rw [residue_congr_punctured h, complexResidue_div_sub hA, hP₀]
  push_cast
  ring

/-- Distinct rational primes give two finite places. -/
private theorem twoPrimePlaces_card (p q : Nat.Primes) (hpq : p ≠ q) :
    (places(p,q)).card = 2 := by
  have h : place p ≠ place q := fun e ↦ hpq (Equiv.injective _ e)
  simp [Finset.card_insert_of_notMem, h]

/-- Paper: Example 8.1.3.4, p. 414. The projected two-prime Gaussian has
leading quadratic coefficient `A / (2 log p log q)`. -/
theorem twoPrimeProjected_leading (p q : Nat.Primes) (hpq : p ≠ q) :
    let S := places(p,q)
    Tendsto (fun g ↦ sLocalHomogeneousAdelicTheta ℚ S 1 (test S) g /
      (-Real.log ((normQ S) g) : ℝ) ^ 2) (comap (normQ S) (𝓝[>] 0))
      (𝓝 (residueH(p,q) / (2 * Real.log p.val * Real.log q.val : ℝ))) := by
  intro S
  let J := SIdeleQuotient ℚ S
  let m := sIdeleQuotientNorm ℚ S
  let ψ : PontryaginDual J := 1
  let chart := quasiCharacterNormTwist m (isProperMap_sIdeleQuotientNorm ℚ S).continuous
    ((⟨Circle.coeHom, continuous_subtype_val⟩ : Circle →ₜ* ℂ).comp ψ)
  have hz : chart 0 = 1 := by
    ext g
    change (ψ g : ℂ) * _ ^ (0 : ℂ) = 1
    simp [ψ]
  have hfin (v : S) (a : (v.val.adicCompletionIntegers ℚ)ˣ) :
      sLocalFiniteRestriction v (chart 0)
        (Units.map (v.val.adicCompletionIntegers ℚ).subtype.toMonoidHom a) = 1 := by
    rw [hz]
    rfl
  let U := (@Finset.filter S (fun v : S ↦ ∀ a : (v.val.adicCompletionIntegers ℚ)ˣ,
    sLocalFiniteRestriction v (chart 0)
      (Units.map (v.val.adicCompletionIntegers ℚ).subtype.toMonoidHom a) = 1)
    (Classical.decPred _) Finset.univ)
  have hU : U = Finset.univ := Finset.filter_eq_self.mpr fun v _ ↦ hfin v
  have hcard : U.card = 2 := by rw [hU, Finset.card_univ, Fintype.card_coe, twoPrimePlaces_card p q hpq]
  have harch : Fintype.card (InfinitePlace ℚ) = 1 := Fintype.card_unique
  have hlim := sLocalHomogeneousAdelicTheta_asymptotic_log harch Rat.infinitePlace ψ
    {test S} (Bornology.isVonNBounded_singleton (𝕜 := ℂ) (test S))
  change 0 < U.card → _ at hlim
  obtain ⟨C, hC, h⟩ := hlim (hcard.symm ▸ (by decide : 0 < (2 : ℕ)))
  have hrestrict : sLocalInfiniteRestriction Rat.infinitePlace (chart 0) = 1 := by
    rw [hz]
    ext
    rfl
  let lam : ℂ := -(infiniteLocalRadialExponent Rat.infinitePlace
    (sLocalInfiniteRestriction Rat.infinitePlace (chart 0))).im * Complex.I
  have hlam : lam = 0 := by
    dsimp only [lam]
    rw [hrestrict, infiniteLocalRadialExponent_one]
    simp
  let L (g : J) := -Real.log ((normQ S) g)
  let A := residueH(p,q) / (2 * Real.log p.val * Real.log q.val : ℝ)
  let θ (g : J) := sLocalHomogeneousAdelicTheta ℚ S 1 (test S) g
  let l := comap (normQ S) (𝓝[>] 0)
  have herr : ∀ᶠ g in l, ‖θ g - A * (L g : ℂ) ^ 2‖ ≤ C * (1 + L g) := by
    filter_upwards [h] with g hg
    specialize hg (test S) (mem_singleton _)
    change ‖θ g - star (ψ g : ℂ) * ((normQ S) g : ℂ) ^ (-lam) *
      sLocalZLaurentCoeff (test S) (chart lam) (-((U.card : ℤ) + 1)) /
        (U.card.factorial : ℂ) * (-(Real.log ((normQ S) g) : ℂ)) ^ U.card‖ ≤
        C * (1 - Real.log ((normQ S) g)) ^ (U.card - 1) at hg
    have hA : sLocalZLaurentCoeff (test S) 1 (-3) / 2 = A := by
      rw [twoPrimeLeading p q hpq]
      simp only [A, Complex.ofReal_mul, Complex.ofReal_ofNat, div_div]
      congr 1
      ring
    rw [hcard, hlam, hz] at hg
    change ‖θ g - A * (L g : ℂ) ^ 2‖ ≤ C * (1 + L g)
    simpa [ψ, L, sub_eq_add_neg, hA] using hg
  have hlarge : Tendsto L l atTop :=
    tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp tendsto_comap)
  change Tendsto (fun g ↦ θ g / (L g : ℂ) ^ 2) l (𝓝 A)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (g := fun g ↦ (2 * C) / L g) (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (tendsto_const_nhds.div_atTop hlarge)
  filter_upwards [herr, hlarge.eventually (eventually_ge_atTop 1)] with g hg hL
  have hpos : 0 < L g := zero_lt_one.trans_le hL
  have hne : (L g : ℂ) ^ 2 ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hpos.ne')
  have heq : θ g / (L g : ℂ) ^ 2 - A = (θ g - A * (L g : ℂ) ^ 2) / (L g : ℂ) ^ 2 := by
    rw [sub_div, mul_div_cancel_right₀ _ hne]
  change ‖θ g / (L g : ℂ) ^ 2 - A‖ ≤ (2 * C) / L g
  rw [heq, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
  apply (div_le_div_of_nonneg_right hg (sq_nonneg _)).trans
  apply (div_le_div_iff₀ (sq_pos_of_pos hpos) hpos).mpr
  nlinarith [mul_nonneg (mul_nonneg hC.le hpos.le) (sub_nonneg.mpr hL)]

/-- The zero twist of the trivial global character is the trivial quasi-character. -/
private theorem rat_trivialHeckeTwist : ideleClassNormTwist (F := ℚ) 1 0 = 1 := by
  ext g
  change (1 : ℂ) * _ ^ (0 : ℂ) = 1
  simp

/-- The trivial global character takes value one on every finite uniformizer. -/
private theorem rat_trivialHeckeLocalValue (v : RatPlace) :
    (ideleClassNormTwist (F := ℚ) 1 0).localValue v = 1 := by
  rw [rat_trivialHeckeTwist]
  let val : Valuation (v.adicCompletion ℚ) (WithZero (Multiplicative ℤ)) := Valued.v
  let π := val.exists_isUniformizer_of_isCyclic_of_nontrivial.choose
  let u := Units.mk0 (π : v.adicCompletion ℚ) val.exists_isUniformizer_of_isCyclic_of_nontrivial.choose_spec.ne_zero
  change (1 : HeckeCharacter (𝓞 ℚ) ℚ).restrict v (u : v.adicCompletion ℚ) = 1
  rw [HeckeCharacter.restrict, MulChar.ofUnitHom_coe]
  rfl

/-- Paper: Example 8.1.3.4, p. 414. For the trivial character each lattice
tuple carries unit weight in the leading count. -/
theorem twoPrimeWeight (p q : Nat.Primes) (hpq : p ≠ q) (n : (places(p,q)) → ℕ) :
    (∏ v : (places(p,q)), (ideleClassNormTwist (F := ℚ) 1 0).localValue v.val ^ n v) = 1 := by
  simp only [rat_trivialHeckeLocalValue, one_pow, Finset.prod_const_one]

/-- Integrate the vertical slices of the triangle with positive coordinate weights. -/
private theorem weightedTriangle_volume (a b L : ℝ) (ha : 0 < a) (hb : 0 < b) (hL : 0 ≤ L) :
    volume {x : ℝ × ℝ | 0 ≤ x.1 ∧ 0 ≤ x.2 ∧ x.1 * a + x.2 * b ≤ L} =
      ENNReal.ofReal (L ^ 2 / (2 * a * b)) := by
  let f (x : ℝ) := (L - x * a) / b
  let I := Icc (0 : ℝ) (L / a)
  let T : Set (ℝ × ℝ) := {x | 0 ≤ x.1 ∧ 0 ≤ x.2 ∧ x.1 * a + x.2 * b ≤ L}
  have hf : Continuous f := by fun_prop
  have hI : MeasurableSet I := measurableSet_Icc
  have hT : MeasurableSet T :=
    (isClosed_le continuous_const continuous_fst).measurableSet.inter
      ((isClosed_le continuous_const continuous_snd).measurableSet.inter
        (isClosed_le (show Continuous (fun x : ℝ × ℝ ↦ x.1 * a + x.2 * b) by fun_prop)
          continuous_const).measurableSet)
  have hs (x : ℝ) : Prod.mk x ⁻¹' T = if x ∈ I then Icc 0 (f x) else ∅ := by
    ext y
    change (0 ≤ x ∧ 0 ≤ y ∧ x * a + y * b ≤ L) ↔ _
    by_cases hx : x ∈ I
    · rw [ite_eq_left hx]
      exact ⟨fun h ↦ ⟨h.2.1, (le_div_iff₀ hb).mpr (by linarith [h.2.2])⟩,
        fun h ↦ ⟨hx.1, h.1, by linarith [(le_div_iff₀ hb).mp h.2]⟩⟩
    · rw [ite_eq_right hx, mem_empty_iff_false, iff_false]
      intro h
      exact hx ⟨h.1, (le_div_iff₀ ha).mpr
        (by linarith [h.2.2, mul_nonneg h.2.1 hb.le])⟩
  change volume T = _
  rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl, Measure.prod_apply hT]
  have hsection (x : ℝ) : volume (Prod.mk x ⁻¹' T) =
      I.indicator (fun y ↦ ENNReal.ofReal (f y)) x := by
    by_cases hx : x ∈ I
    · simp [hs, hx, Real.volume_Icc]
    · simp [hs, hx]
  simp_rw [hsection]
  rw [lintegral_indicator hI]
  have hn : 0 ≤ᵐ[(volume : Measure ℝ).restrict I] f :=
    (ae_restrict_iff' hI).mpr (.of_forall fun x hx ↦
      div_nonneg (sub_nonneg.mpr ((le_div_iff₀ ha).mp hx.2)) hb.le)
  rw [← ofReal_integral_eq_lintegral_ofReal (hf.integrableOn_Icc (a := 0) (b := L / a)) hn]
  congr 1
  rw [integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (div_nonneg hL ha.le)]
  have hD (x : ℝ) : HasDerivAt (fun t : ℝ ↦ (L * t - a * t ^ 2 / 2) / b) (f x) x := by
    convert (((hasDerivAt_id x).const_mul L).sub
      ((((hasDerivAt_id x).pow 2).const_mul a).div_const 2)).div_const b using 1
    all_goals dsimp [f]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hD x) (hf.intervalIntegrable _ _)]
  field_simp; ring

/-- Paper: Example 8.1.3.4, p. 414. The triangle in the nonnegative quadrant
has area `L² / (2 log p log q)`. -/
theorem twoPrimeArea (p q : Nat.Primes) (hpq : p ≠ q) (L : ℝ) (hL : 0 ≤ L) :
    volume.real {x : ℝ × ℝ | 0 ≤ x.1 ∧ 0 ≤ x.2 ∧
      x.1 * Real.log p.val + x.2 * Real.log q.val ≤ L} =
      L ^ 2 / (2 * Real.log p.val * Real.log q.val) := by
  have hp : 0 < Real.log p.val := Real.log_pos (by exact_mod_cast p.property.one_lt)
  have hq : 0 < Real.log q.val := Real.log_pos (by exact_mod_cast q.property.one_lt)
  rw [measureReal_def, weightedTriangle_volume _ _ _ hp hq hL, ENNReal.toReal_ofReal (by positivity)]

/-- The union of the counted unit squares lies between two triangles whose thresholds differ
by the sum of the coordinate weights. -/
private theorem weightedTriangle_count_bounds (a b L : ℝ) (ha : 0 < a) (hb : 0 < b) (hL : 0 ≤ L) :
    let N := {n : ℕ × ℕ | n.1 * a + n.2 * b ≤ L}
    L ^ 2 / (2 * a * b) ≤ (N.ncard : ℝ) ∧
      (N.ncard : ℝ) ≤ (L + a + b) ^ 2 / (2 * a * b) := by
  intro N
  let T (t : ℝ) : Set (ℝ × ℝ) := {x | 0 ≤ x.1 ∧ 0 ≤ x.2 ∧ x.1 * a + x.2 * b ≤ t}
  let box (n : ℕ × ℕ) : Set (ℝ × ℝ) :=
    Ico (n.1 : ℝ) (n.1 + 1) ×ˢ Ico (n.2 : ℝ) (n.2 + 1)
  have hN : N.Finite := ((finite_Iic ⌊L / a⌋₊).prod
      (finite_Iic ⌊L / b⌋₊)).subset (by
    intro n (hn : (n.1 : ℝ) * a + (n.2 : ℝ) * b ≤ L)
    exact ⟨Nat.le_floor ((le_div_iff₀ ha).mpr (by linarith [mul_nonneg (Nat.cast_nonneg n.2) hb.le])),
      Nat.le_floor ((le_div_iff₀ hb).mpr (by linarith [mul_nonneg (Nat.cast_nonneg n.1) ha.le]))⟩)
  let K := hN.toFinset
  let B := ⋃ n ∈ K, box n
  have hfloor {n : ℕ × ℕ} {x : ℝ × ℝ} (hx : x ∈ box n) : (⌊x.1⌋₊, ⌊x.2⌋₊) = n :=
    Prod.ext ((Nat.floor_eq_iff ((Nat.cast_nonneg _).trans hx.1.1)).mpr hx.1)
      ((Nat.floor_eq_iff ((Nat.cast_nonneg _).trans hx.2.1)).mpr hx.2)
  have hdisj : (K : Set (ℕ × ℕ)).PairwiseDisjoint box := by
    intro i _ j _ hij
    exact Set.disjoint_left.mpr fun _ hi hj ↦ hij ((hfloor hi).symm.trans (hfloor hj))
  have hvol : volume B = (N.ncard : ENNReal) := by
    rw [show B = ⋃ n ∈ K, box n from rfl, measure_biUnion_finset hdisj
      (fun _ _ ↦ measurableSet_Ico.prod measurableSet_Ico)]
    change (∑ n ∈ K, (volume : Measure ℝ).prod volume (box n)) = _
    simp [box, Measure.prod_prod, Real.volume_Ico, ncard_eq_toFinset_card N hN, K]
  have hleft : T L ⊆ B := by
    intro x hx
    refine mem_iUnion₂.mpr ⟨(⌊x.1⌋₊, ⌊x.2⌋₊), ?_, ?_⟩
    · apply hN.mem_toFinset.mpr
      exact (add_le_add (mul_le_mul_of_nonneg_right (Nat.floor_le hx.1) ha.le)
        (mul_le_mul_of_nonneg_right (Nat.floor_le hx.2.1) hb.le)).trans hx.2.2
    · exact ⟨⟨Nat.floor_le hx.1, Nat.lt_floor_add_one _⟩,
        ⟨Nat.floor_le hx.2.1, Nat.lt_floor_add_one _⟩⟩
  have hright : B ⊆ T (L + a + b) := by
    intro x hx
    obtain ⟨n, hn, hx⟩ := mem_iUnion₂.mp hx
    have hn' : (n.1 : ℝ) * a + (n.2 : ℝ) * b ≤ L := hN.mem_toFinset.mp hn
    refine ⟨(Nat.cast_nonneg _).trans hx.1.1, (Nat.cast_nonneg _).trans hx.2.1, ?_⟩
    linarith [mul_lt_mul_of_pos_right hx.1.2 ha, mul_lt_mul_of_pos_right hx.2.2 hb]
  have hleftVol := weightedTriangle_volume a b L ha hb hL
  have hrightVol := weightedTriangle_volume a b (L + a + b) ha hb (by positivity)
  change volume (T L) = _ at hleftVol
  change volume (T (L + a + b)) = _ at hrightVol
  have h₁ := measureReal_mono (μ := (volume : Measure (ℝ × ℝ))) hleft (by simp [hvol])
  have h₂ := measureReal_mono (μ := (volume : Measure (ℝ × ℝ))) hright (by simp [hrightVol])
  simp only [measureReal_def, hvol, hleftVol, hrightVol, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (show 0 ≤ L ^ 2 / (2 * a * b) by positivity),
    ENNReal.toReal_ofReal (show 0 ≤ (L + a + b) ^ 2 / (2 * a * b) by positivity)] at h₁ h₂
  exact ⟨h₁, h₂⟩

/-- Paper: Example 8.1.3.4, p. 414. The unit-weight lattice count has the
same leading coefficient as the triangle area. -/
theorem twoPrimeTriangle_count (p q : Nat.Primes) (hpq : p ≠ q) :
    Tendsto (fun L : ℝ ↦ ({n : ℕ × ℕ |
      n.1 * Real.log p.val + n.2 * Real.log q.val ≤ L}.ncard : ℝ) / L ^ 2) atTop
      (𝓝 (1 / (2 * Real.log p.val * Real.log q.val))) := by
  let a := Real.log p.val
  let b := Real.log q.val
  have ha : 0 < a := Real.log_pos (by exact_mod_cast p.property.one_lt)
  have hb : 0 < b := Real.log_pos (by exact_mod_cast q.property.one_lt)
  let c := 1 / (2 * a * b)
  have hupper : Tendsto (fun L : ℝ ↦ c * (1 + (a + b) / L) ^ 2) atTop (𝓝 c) := by
    have h : Tendsto (fun L : ℝ ↦ (a + b) / L) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa only [add_zero, one_pow, mul_one] using
      ((tendsto_const_nhds (x := (1 : ℝ))).add h).pow 2 |>.const_mul c
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    have h := (weightedTriangle_count_bounds a b L ha hb hL.le).1
    apply (le_div_iff₀ (sq_pos_of_pos hL)).mpr
    simpa only [c, one_div, div_eq_mul_inv, one_mul, mul_comm] using h
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    have h := (weightedTriangle_count_bounds a b L ha hb hL.le).2
    refine (div_le_div_of_nonneg_right h (sq_nonneg L)).trans_eq ?_
    dsimp [c]
    field_simp; ring

/-- Paper: Example 8.1.3.4, p. 414. With only the real place the projected
Gaussian tends to a positive constant as the norm tends to zero. -/
theorem projected_infty_limit :
    ∃ c > (0 : ℝ), Tendsto (sLocalHomogeneousAdelicTheta ℚ ∅ 1 (test ∅))
      (comap (normQ ∅) (𝓝[>] 0)) (𝓝 (c : ℂ)) := by
  let K := (sIdeleQuotientNorm ℚ ∅).ker
  let : MeasurableSpace K := borel K
  let μ := sLocalNormOneQuotientMeasure ℚ ∅
  let : CompactSpace K := isCompact_iff_compactSpace.mp
    ((isProperMap_sIdeleQuotientNorm ℚ ∅).isCompact_preimage (isCompact_singleton (x := 1)))
  let : BorelSpace K := ⟨rfl⟩
  have hmass : 0 < μ.real univ := measureReal_univ_pos
  have hθ (g : SIdeleQuotient ℚ ∅) :
      sLocalHomogeneousAdelicTheta ℚ ∅ 1 (test ∅) g = (μ.real univ : ℂ) * rad ((normQ ∅) g) := by
    rw [sLocalHomogeneousAdelicTheta_apply]
    trans ∫ _ : K, rad ((normQ ∅) g) ∂μ
    · refine integral_congr_ae (.of_forall fun k ↦ ?_)
      change sLocalAdelicThetaOnClasses ℚ ∅ (test ∅) (g * k.val) * ((1 : PontryaginDual K) k : ℂ) = _
      rw [PontryaginDual.one_apply, Circle.coe_one, mul_one, orbit_infty]
      have hnorm : sIdeleQuotientNorm ℚ ∅ (g * k.val) = sIdeleQuotientNorm ℚ ∅ g := by
        rw [map_mul, k.property, mul_one]
      simp only [hnorm]
    · rw [integral_const]
      rfl
  refine ⟨μ.real univ * 2, by positivity, ?_⟩
  have hcont : Continuous (fun r : ℝ ↦ (μ.real univ : ℂ) * rad r) := by fun_prop
  have hlim := (hcont.continuousAt (x := (0 : ℝ))).tendsto.comp
    ((tendsto_comap (f := normQ ∅) (x := 𝓝[>] (0 : ℝ))).mono_right nhdsWithin_le_nhds)
  have hzero : (μ.real univ : ℂ) * rad (0 : ℝ) = ((μ.real univ * 2 : ℝ) : ℂ) := by simp
  rw [hzero] at hlim
  exact hlim.congr fun g ↦ (hθ g).symm

/-- Paper: Example 8.1.3.4, p. 414. In the real-place case the set of
orders of poles of the Mellin transform is the singleton consisting of one. -/
theorem inftyPoleOrders :
    {k : ℕ | 0 < k ∧ ∃ s, meromorphicOrderAt (zeta ∅) s = -(k : ℤ)} = {1} := by
  let ψ : PontryaginDual (SIdeleQuotient ℚ ∅) := 1
  let chart := quasiCharacterNormTwist (sIdeleQuotientNorm ℚ ∅)
    (isProperMap_sIdeleQuotientNorm ℚ ∅).continuous
    ((⟨Circle.coeHom, continuous_subtype_val⟩ : Circle →ₜ* ℂ).comp ψ)
  let R (s : ℂ) := sLocalRhoFactor (chart s)
  have hNF : MeromorphicNFOn (zeta ∅) univ := sLocalIdelicZFunction_meromorphic (test ∅) ψ
  have hbound (s : ℂ) : ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (zeta ∅) s := by
    have h := sLocalIdelicZFunction_poles (test ∅) ψ s
    change min 0 (meromorphicOrderAt R s) ≤ meromorphicOrderAt (zeta ∅) s at h
    have hbase : ((-1 : ℤ) : WithTop ℤ) ≤ 0 := WithTop.coe_le_coe.mpr (by decide : (-1 : ℤ) ≤ 0)
    refine (le_min hbase ?_).trans h
    by_cases hs : meromorphicOrderAt R s < 0
    · let V := Finset.univ.filter (fun w : InfinitePlace ℚ ↦
        meromorphicOrderAt (fun z ↦ infiniteLocalTateFactor w (sLocalInfiniteRestriction w (chart z))) s < 0)
      let W := Finset.univ.filter (fun v : (∅ : Finset RatPlace) ↦
        meromorphicOrderAt (fun z ↦ finiteLocalTateFactor v.val (sLocalFiniteRestriction v (chart z))) s < 0)
      have he := sLocalRhoFactor_orderAt_pole ψ s hs
      change meromorphicOrderAt R s = ((-((V.card + W.card : ℕ) : ℤ) : ℤ) : WithTop ℤ) at he
      have hW : W = ∅ := Finset.eq_empty_of_isEmpty _
      have hV : V.card ≤ 1 := (Finset.card_le_univ V).trans
        (le_of_eq (Fintype.card_unique : Fintype.card (InfinitePlace ℚ) = 1))
      rw [he, hW, Finset.card_empty, Nat.add_zero]
      exact_mod_cast (show (-1 : ℤ) ≤ -(V.card : ℤ) by exact neg_le_neg (by exact_mod_cast hV))
    · exact hbase.trans (le_of_not_gt hs)
  have horder : meromorphicOrderAt (zeta ∅) 0 = ((-1 : ℤ) : WithTop ℤ) := by
    obtain ⟨c, hc, hγ⟩ := cleared_eq_gamma (∅ : Finset RatPlace)
    have hclear : cleared (∅ : Finset RatPlace) = zeta ∅ := by
      rw [cleared, show (fun s ↦ reciprocalPartialHeckeEulerProduct (F := ℚ) 1
        (∅ : Finset RatPlace) s * zeta ∅ s) = zeta ∅ from funext fun s ↦ by
          simp [reciprocalPartialHeckeEulerProduct]]
      exact toMeromorphicNFOn_eq_self.mpr hNF
    obtain ⟨G, hG, hGamma⟩ := gammaReal_regular
    have hG₀ : G 0 = 2 := by
      have hGt : Tendsto G (𝓝[≠] (0 : ℂ)) (𝓝 (G 0)) :=
        hG.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      apply tendsto_nhds_unique hGt
      refine Complex.Gammaℝ_residue_zero.congr' ?_
      filter_upwards [hGamma, self_mem_nhdsWithin] with s hs hs'
      have hne : s ≠ 0 := mem_compl_singleton_iff.mp hs'
      rw [hs, sub_zero, mul_div_cancel₀ _ hne]
    apply (meromorphicOrderAt_eq_int_iff (n := -1) ((hNF (mem_univ 0)).meromorphicAt)).mpr
    refine ⟨fun s ↦ (c : ℂ) * G s, analyticAt_const.mul hG, ?_, ?_⟩
    · exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hc.ne') (hG₀ ▸ two_ne_zero)
    · filter_upwards [hGamma] with s hs
      rw [← hclear, hγ, hs, zpow_neg_one, smul_eq_mul]
      ring
  ext k
  change (0 < k ∧ ∃ s, meromorphicOrderAt (zeta ∅) s = (-(k : ℤ) : WithTop ℤ)) ↔ k ∈ {1}
  rw [mem_singleton_iff]
  constructor
  · rintro ⟨hk, s, hs⟩
    have h := hbound s
    rw [hs] at h
    have h' : (-1 : ℤ) ≤ -(k : ℤ) := WithTop.coe_le_coe.mp h
    omega
  · rintro rfl
    exact ⟨Nat.zero_lt_one, 0, horder⟩

end RatThetaGaussian

namespace RatOrbitalJets

variable (τ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 ℚ) ℚ) (hτ : RightInverse τ (ideleNorm ℚ))

local notation "χ₀" => (1 : PontryaginDual (IdeleClassGroup (𝓞 ℚ) ℚ))
local notation "L₀" => continuedCompletedHeckeL χ₀
set_option quotPrecheck false in
local notation "Λ₀" => regularizedCompletedHeckeL χ₀ τ hτ L₀
  (continuedCompletedHeckeL_spec χ₀).1 (continuedCompletedHeckeL_spec χ₀).2
set_option quotPrecheck false in
local notation "G₀" => orbitalHeckeGenerator χ₀ τ hτ L₀
  (continuedCompletedHeckeL_spec χ₀).1 (continuedCompletedHeckeL_spec χ₀).2 {v₂, v₃}
local notation "X" => SchwartzBergman (univ : Set ℝ)

/-- The norm of the rational place corresponding to a prime is that prime. -/
private theorem rat_place_absNorm (p : Nat.Primes) : (place p).asIdeal.absNorm = p.val := by
  let v := place p
  let e := Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)
  let i := Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)
  have hspan : Ideal.span {((e v).val : 𝓞 ℚ)} = v.asIdeal := by
    apply (Ideal.relIsoOfBijective i.toRingHom i.bijective).symm.injective
    change Ideal.map i.toRingHom _ = Ideal.map i.toRingHom _
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
    exact Rat.HeightOneSpectrum.span_natGenerator v
  change v.asIdeal.absNorm = p.val
  rw [← hspan, RatRingOfIntegers.absNorm_span_natCast, e.apply_symm_apply p]

/-- The inverse finite Euler factor for the trivial character is the prime denominator. -/
private theorem rat_trivialEulerFactor_inv (p : Nat.Primes) (s : ℂ) :
    (finiteHeckeEulerFactor (F := ℚ) 1 (place p) s)⁻¹ = 1 - (p.val : ℂ) ^ (-s) := by
  have hu : (ideleClassNormTwist (F := ℚ) 1 0).IsUnramifiedAt (place p) := by
    rw [RatThetaGaussian.rat_trivialHeckeTwist, HeckeCharacter.isUnramifiedAt_iff]
    intro x
    let v := place p
    let u := Units.map (v.adicCompletionIntegers ℚ).subtype.toMonoidHom x
    change (1 : HeckeCharacter (𝓞 ℚ) ℚ).restrict v (u : v.adicCompletion ℚ) = 1
    rw [HeckeCharacter.restrict, MulChar.ofUnitHom_coe]
    rfl
  rw [finiteHeckeEulerFactor, ite_eq_left hu, inv_inv, RatThetaGaussian.rat_trivialHeckeLocalValue,
    one_mul, rat_place_absNorm]

/-- Paper: Example 8.1.4.4, p. 423. The rational generator is the product
of the Euler denominators at two and three and the regularized completed L-function. -/
theorem generator (s : ℂ) :
    (G₀).val s = (1 - (2 : ℂ) ^ (-s)) * (1 - (3 : ℂ) ^ (-s)) * (Λ₀).val s := by
  change reciprocalPartialHeckeEulerProduct χ₀ {v₂, v₃} s * (Λ₀).val s = _
  have h : v₂ ≠ v₃ := fun e ↦ (by decide : (2 : ℕ) ≠ 3)
    (congrArg Subtype.val (Equiv.injective _ e))
  unfold reciprocalPartialHeckeEulerProduct
  rw [Finset.prod_insert (by simpa only [Finset.mem_singleton] using h), Finset.prod_singleton,
    rat_trivialEulerFactor_inv ⟨2, Nat.prime_two⟩ s, rat_trivialEulerFactor_inv ⟨3, Nat.prime_three⟩ s]
  simp only [Nat.cast_ofNat]

/-- Paper: Example 8.1.4.4, p. 423. The regularized completed L-function
for the trivial character is nonzero at the origin. -/
theorem lambda_zero : (Λ₀).val 0 ≠ 0 := by
  have h := existsUnique_ideleNormSection_character_phase χ₀ τ hτ
  have hx : h.exists.choose = 0 :=
    h.unique h.exists.choose_spec (by intro t; simp)
  have hne := (regularizedCompletedHeckeL_ne_zero_at_canceled_poles
    χ₀ τ hτ L₀ (continuedCompletedHeckeL_spec χ₀).1 (continuedCompletedHeckeL_spec χ₀).2
    (by ext; rfl)).1
  change (Λ₀).val (-((h.exists.choose : ℂ) * Complex.I)) ≠ 0 at hne
  simpa only [hx, Complex.ofReal_zero, zero_mul, neg_zero] using hne

private theorem eulerDenominator_hasDerivAt_zero (p : ℝ) (hp : 0 < p) :
    HasDerivAt (fun s : ℂ ↦ 1 - (p : ℂ) ^ (-s)) (Real.log p : ℂ) 0 := by
  have hp₀ : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  have hlin : HasDerivAt (fun s : ℂ ↦ -(Real.log p : ℂ) * s) (-(Real.log p : ℂ)) 0 := by
    simpa only [mul_one, id_eq] using (hasDerivAt_id (0 : ℂ)).const_mul (-(Real.log p : ℂ))
  simpa only [Complex.cpow_def_of_ne_zero hp₀, ← Complex.ofReal_log hp.le, mul_neg, neg_mul,
    Pi.sub_apply, mul_zero, Complex.exp_zero, one_mul, zero_sub, neg_neg] using
    (hasDerivAt_const (0 : ℂ) (1 : ℂ)).fun_sub hlin.cexp

private theorem eulerDenominator_differentiable (p : ℝ) (hp : 0 < p) :
    Differentiable ℂ (fun s : ℂ ↦ 1 - (p : ℂ) ^ (-s)) :=
  (differentiable_const _).sub
    (differentiable_id.neg.const_cpow (.inl (Complex.ofReal_ne_zero.mpr hp.ne')))

private theorem eulerDenominator_order (p : ℝ) (hp : 1 < p) :
    analyticOrderAt (fun s : ℂ ↦ 1 - (p : ℂ) ^ (-s)) 0 = 1 := by
  have ha := (eulerDenominator_differentiable p (zero_lt_one.trans hp)).analyticAt 0
  apply ha.analyticOrderAt_eq_one_of_zero_deriv_ne_zero
  · simp
  · rw [(eulerDenominator_hasDerivAt_zero p (zero_lt_one.trans hp)).deriv]
    exact Complex.ofReal_ne_zero.mpr (Real.log_pos hp).ne'

/-- Paper: Example 8.1.4.4, p. 423. G has a double zero at the origin. -/
theorem generator_order : analyticOrderAt ((G₀).val : ℂ → ℂ) 0 = 2 := by
  have h₂ := (eulerDenominator_differentiable 2 (by norm_num)).analyticAt 0
  have h₃ := (eulerDenominator_differentiable 3 (by norm_num)).analyticAt 0
  have hΛ := (Λ₀).property.analyticAt 0
  have hG : ((G₀).val : ℂ → ℂ) =
      ((fun s : ℂ ↦ 1 - ((2 : ℝ) : ℂ) ^ (-s)) * (fun s : ℂ ↦ 1 - ((3 : ℝ) : ℂ) ^ (-s))) *
        ((Λ₀).val : ℂ → ℂ) := by
    funext s
    simpa only [Pi.mul_apply, Complex.ofReal_ofNat] using generator τ hτ s
  rw [hG, analyticOrderAt_mul (h₂.mul h₃) hΛ, analyticOrderAt_mul h₂ h₃,
    eulerDenominator_order 2 (by norm_num), eulerDenominator_order 3 (by norm_num),
    hΛ.analyticOrderAt_eq_zero.mpr (lambda_zero τ hτ), add_zero]
  norm_num

/-- Paper: Example 8.1.4.4, p. 423. V is the twice-divided function with
its removable value at zero, formed by two successive divided differences. -/
def V : ℂ → ℂ := dslope (dslope ((G₀).val : ℂ → ℂ) 0) 0

/-- Paper: Example 8.1.4.4, p. 423. V is entire. -/
theorem V_entire : Differentiable ℂ (V τ hτ) := by
  intro s
  exact ((((G₀).property.analyticAt s).dslope 0).dslope 0).differentiableAt

/-- Paper: Example 8.1.4.4, p. 423. The factorization `G(s) = s² V(s)`
holds on the entire plane. -/
theorem factorization (s : ℂ) : (G₀).val s = s ^ 2 * V τ hτ s := by
  let g : ℂ → ℂ := (G₀).val
  have hg : AnalyticAt ℂ g 0 := (G₀).property.analyticAt 0
  have hj := (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero hg).mp (generator_order τ hτ)
  have h₀ : g 0 = 0 := by simpa only [iteratedDeriv_zero] using hj.1 0 (by decide)
  have h₁ : dslope g 0 0 = 0 := by
    simpa only [dslope_same, iteratedDeriv_one] using hj.1 1 (by decide)
  change g s = s ^ 2 * dslope (dslope g 0) 0 s
  calc
    g s = s * dslope g 0 s := by
      simpa only [sub_zero, smul_eq_mul] using (sub_smul_dslope_of_zero h₀ s).symm
    _ = s * (s * dslope (dslope g 0) 0 s) := by
      rw [show s * dslope (dslope g 0) 0 s = dslope g 0 s by
        simpa only [sub_zero, smul_eq_mul] using sub_smul_dslope_of_zero h₁ s]
    _ = _ := by rw [pow_two, mul_assoc]

private theorem eulerDenominator_factor (p : ℝ) (s : ℂ) :
    1 - (p : ℂ) ^ (-s) = s * dslope (fun z : ℂ ↦ 1 - (p : ℂ) ^ (-z)) 0 s := by
  have hz : (fun z : ℂ ↦ 1 - (p : ℂ) ^ (-z)) 0 = 0 := by simp
  simpa only [sub_zero, smul_eq_mul] using
    (sub_smul_dslope_of_zero (f := fun z : ℂ ↦ 1 - (p : ℂ) ^ (-z)) (a := 0) hz s).symm

/-- Paper: Example 8.1.4.4, p. 423. The value a of V at zero is
`log 2 log 3 Λ(0,1)`. -/
theorem V_zero : V τ hτ 0 = (Real.log 2 * Real.log 3 : ℝ) * (Λ₀).val 0 := by
  let e₂ := dslope (fun s : ℂ ↦ 1 - ((2 : ℝ) : ℂ) ^ (-s)) 0
  let e₃ := dslope (fun s : ℂ ↦ 1 - ((3 : ℝ) : ℂ) ^ (-s)) 0
  have h₂ := ((eulerDenominator_differentiable 2 (by norm_num)).analyticAt 0).dslope 0
  have h₃ := ((eulerDenominator_differentiable 3 (by norm_num)).analyticAt 0).dslope 0
  have hΛ := (Λ₀).property.analyticAt 0
  let u : ℂ → ℂ := fun s ↦ e₂ s * e₃ s * (Λ₀).val s
  have hu : ContinuousAt u 0 := ((h₂.mul h₃).mul hΛ).continuousAt
  have hEq : V τ hτ =ᶠ[𝓝[≠] 0] u := by
    filter_upwards [eventually_mem_nhdsWithin] with s hs
    have hs₀ : s ≠ 0 := hs
    apply mul_left_cancel₀ (pow_ne_zero 2 hs₀)
    rw [← factorization τ hτ s, generator τ hτ s]
    rw [← Complex.ofReal_ofNat (n := 2), ← Complex.ofReal_ofNat (n := 3),
      eulerDenominator_factor 2 s, eulerDenominator_factor 3 s]
    change (s * e₂ s) * (s * e₃ s) * (Λ₀).val s = s ^ 2 * (e₂ s * e₃ s * (Λ₀).val s)
    ring
  have hv := (V_entire τ hτ).continuous.continuousAt (x := 0)
  rw [tendsto_nhds_unique_of_eventuallyEq hv.continuousWithinAt hu.continuousWithinAt hEq]
  dsimp only [u, e₂, e₃]
  rw [dslope_same, dslope_same, (eulerDenominator_hasDerivAt_zero 2 (by norm_num)).deriv,
    (eulerDenominator_hasDerivAt_zero 3 (by norm_num)).deriv, Complex.ofReal_mul]

/-- Paper: Example 8.1.4.4, p. 423. The two starting functions V and sV
are the extensions of G/s² and G/s, respectively. -/
theorem startingFunctions (s : ℂ) (hs : s ≠ 0) :
    (G₀).val s / s ^ 2 = V τ hτ s ∧ (G₀).val s / s = s * V τ hτ s := by
  rw [factorization τ hτ s]
  exact ⟨(div_eq_iff (pow_ne_zero 2 hs)).mpr (mul_comm _ _),
    (div_eq_iff hs).mpr (by ring)⟩

private theorem mul_V_hasDerivAt_zero :
    HasDerivAt (fun s ↦ s * V τ hτ s) (V τ hτ 0) 0 := by
  simpa only [id_eq, one_mul, zero_mul, add_zero] using
    (hasDerivAt_id (0 : ℂ)).fun_mul ((V_entire τ hτ 0).hasDerivAt)

/-- Paper: Example 8.1.4.4, p. 423. With a = V(0) and b = V'(0), the
starting functions have value row (a,0) and first-derivative row (b,a). -/
theorem startingJets :
    let v := V τ hτ
    let a := v 0
    let b := deriv v 0
    let w := fun s ↦ s * v s
    (v 0, w 0) = (a, 0) ∧ (deriv v 0, deriv w 0) = (b, a) := by
  dsimp only
  rw [(mul_V_hasDerivAt_zero τ hτ).deriv, zero_mul]
  exact ⟨rfl, rfl⟩

/-- Paper: Example 8.1.4.4, p. 423. The representative dual to evaluation
is V/a minus `(b/a²)sV`. -/
def psiValue (s : ℂ) : ℂ :=
  let a := V τ hτ 0
  let b := deriv (V τ hτ) 0
  V τ hτ s / a - b / a ^ 2 * s * V τ hτ s

/-- Paper: Example 8.1.4.4, p. 423. The representative dual to the first
derivative is sV/a. -/
def psiDeriv (s : ℂ) : ℂ := s * V τ hτ s / V τ hτ 0

private theorem V_zero_ne : V τ hτ 0 ≠ 0 := by
  rw [V_zero τ hτ]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (mul_ne_zero
    (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
    (Real.log_pos (by norm_num : (1 : ℝ) < 3)).ne')) (lambda_zero τ hτ)

/-- Paper: Example 8.1.4.4, p. 423. The evaluation representative has value
one and first derivative zero at zero. -/
theorem psiValue_jet :
    psiValue τ hτ 0 = 1 ∧ deriv (psiValue τ hτ) 0 = 0 := by
  let a := V τ hτ 0
  let b := deriv (V τ hτ) 0
  have ha : a ≠ 0 := V_zero_ne τ hτ
  constructor
  · change a / a - b / a ^ 2 * 0 * a = 1
    simp [ha]
  · have hV : HasDerivAt (V τ hτ) b 0 := (V_entire τ hτ 0).hasDerivAt
    have hw := (mul_V_hasDerivAt_zero τ hτ).const_mul (b / a ^ 2)
    have hψ : HasDerivAt (psiValue τ hτ) (b / a - b / a ^ 2 * a) 0 := by
      change HasDerivAt (fun s ↦ V τ hτ s / a - b / a ^ 2 * s * V τ hτ s) _ 0
      simpa only [mul_assoc] using (hV.div_const a).fun_sub hw
    rw [hψ.deriv]
    field_simp [ha]
    ring

/-- Paper: Example 8.1.4.4, p. 423. The derivative representative has value
zero and first derivative one at zero. -/
theorem psiDeriv_jet :
    psiDeriv τ hτ 0 = 0 ∧ deriv (psiDeriv τ hτ) 0 = 1 := by
  constructor
  · change 0 * V τ hτ 0 / V τ hτ 0 = 0
    rw [zero_mul, zero_div]
  · change deriv (fun s ↦ s * V τ hτ s / V τ hτ 0) 0 = 1
    rw [((mul_V_hasDerivAt_zero τ hτ).div_const (V τ hτ 0)).deriv]
    exact div_self (V_zero_ne τ hτ)

/-- Paper: Example 8.1.4.4, p. 423. At every other zero, both divided
functions retain the full zero order of G. -/
theorem startingOrders (z : ℂ) (hz : z ≠ 0) (hG : (G₀).val z = 0) :
    analyticOrderAt (V τ hτ) z = analyticOrderAt ((G₀).val : ℂ → ℂ) z ∧
      analyticOrderAt (fun s ↦ s * V τ hτ s) z = analyticOrderAt ((G₀).val : ℂ → ℂ) z := by
  have hv := (V_entire τ hτ).analyticAt z
  have hid : AnalyticAt ℂ (fun s : ℂ ↦ s) z := analyticAt_id
  have hsq : AnalyticAt ℂ (fun s : ℂ ↦ s ^ 2) z := by fun_prop
  have ho : analyticOrderAt ((G₀).val : ℂ → ℂ) z = analyticOrderAt (V τ hτ) z := by
    rw [show ((G₀).val : ℂ → ℂ) = fun s ↦ s ^ 2 * V τ hτ s from funext (factorization τ hτ),
      analyticOrderAt_fun_mul hsq hv, hsq.analyticOrderAt_eq_zero.mpr (pow_ne_zero 2 hz), zero_add]
  refine ⟨ho.symm, ?_⟩
  rw [ho, analyticOrderAt_fun_mul hid hv, hid.analyticOrderAt_eq_zero.mpr hz, zero_add]

/-- Paper: Example 8.1.4.4, p. 423. Both representatives have zero jets
of every order below the multiplicity at every other zero of G. -/
theorem otherJets (z : ℂ) (hz : z ≠ 0) (hG : (G₀).val z = 0) (m : ℕ)
    (hm : (m : ℕ∞) < analyticOrderAt ((G₀).val : ℂ → ℂ) z) :
    iteratedDeriv m (psiValue τ hτ) z = 0 ∧ iteratedDeriv m (psiDeriv τ hτ) z = 0 := by
  let a := V τ hτ 0
  let b := deriv (V τ hτ) 0
  let p₀ (s : ℂ) := a⁻¹ - b / a ^ 2 * s
  let p₁ (s : ℂ) := s / a
  have h₀ : psiValue τ hτ = fun s ↦ p₀ s * V τ hτ s := by
    funext s
    change V τ hτ s / a - b / a ^ 2 * s * V τ hτ s = (a⁻¹ - b / a ^ 2 * s) * V τ hτ s
    rw [sub_mul, div_eq_inv_mul]
  have h₁ : psiDeriv τ hτ = fun s ↦ p₁ s * V τ hτ s := by
    funext s
    change s * V τ hτ s / a = (s / a) * V τ hτ s
    simp only [div_eq_mul_inv]
    ring
  have hv := (V_entire τ hτ).analyticAt z
  have horder := (startingOrders τ hτ z hz hG).1
  have hvanish (p : ℂ → ℂ) (hp : AnalyticAt ℂ p z) :
      iteratedDeriv m (fun s ↦ p s * V τ hτ s) z = 0 := by
    apply (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hp.mul hv)).mp _ m
      (Nat.lt_succ_self m)
    rw [analyticOrderAt_mul hp hv, horder]
    exact (Order.add_one_le_of_lt hm).trans le_add_self
  rw [h₀, h₁]
  exact ⟨hvanish p₀ (by dsimp [p₀]; fun_prop), hvanish p₁ (by dsimp [p₁]; fun_prop)⟩

/-- Away from the two poles the pole-clearing product needs no normalization. -/
private theorem lambda_apply_of_regular (z : ℂ) (hz : z ∈ ({0, 1}ᶜ : Set ℂ)) :
    (Λ₀).val z = z * (1 - z) * L₀ z := by
  have hphase := existsUnique_ideleNormSection_character_phase χ₀ τ hτ
  have hzero : (existsUnique_ideleNormSection_character_phase χ₀ τ hτ).exists.choose = 0 :=
    hphase.unique hphase.exists.choose_spec (fun t ↦ by simp [PontryaginDual.one_apply])
  have hχ : (χ₀).toMonoidHom.comp (ideleClassNorm ℚ).ker.subtype = 1 := by
    ext x
    rfl
  have heq : ((Λ₀).val : ℂ → ℂ) =
      toMeromorphicNFOn (fun s ↦ s * (1 - s) * L₀ s) univ := by
    simp only [regularizedCompletedHeckeL, hzero, hχ, ite_true, pow_one,
      Complex.ofReal_zero, zero_mul, add_zero, sub_zero]
    rfl
  rw [heq]
  let p (s : ℂ) := s * (1 - s)
  have hp (s : ℂ) : AnalyticAt ℂ p s := by dsimp [p]; fun_prop
  have hL := (continuedCompletedHeckeL_spec χ₀).1
  have hm : MeromorphicOn (p * L₀) univ :=
    fun s hs ↦ (hp s).meromorphicAt.mul (hL hs).meromorphicAt
  have hLz := completedHeckeL_one_analyticOnNhd L₀ hL (continuedCompletedHeckeL_spec χ₀).2 z hz
  change toMeromorphicNFOn (p * L₀) univ z = _
  rw [toMeromorphicNFOn_eq_toMeromorphicNFAt hm (mem_univ z),
    toMeromorphicNFAt_eq_self.mpr ((hp z).mul hLz).meromorphicNFAt]
  rfl

/-- A Hecke test realizing the completion gives its pole-cleared Schwartz–Bergman function. -/
private theorem lambda_mem_schwartzBergman :
    ((Λ₀).val : ℂ → ℂ) ∈ schwartzBergmanSubmodule (univ : Set ℝ) := by
  obtain ⟨f, hf⟩ := exists_globalIdelicZetaIntegral_eq_completedHeckeL χ₀
  obtain ⟨_, M, _, _, hM, _, _, hRange, _⟩ :=
    globalConverse_normTwist_meromorphic_exact χ₀ 0 (by simp)
  let x := (LinearMap.ker (homogeneousAdelicThetaLinearMap ℚ 1)).mkQ f
  obtain ⟨b, -, hb⟩ := (hRange (M x)).mp ⟨x, rfl⟩
  have hEq : b.val = ((Λ₀).val : ℂ → ℂ) := by
    have hb_entire : Differentiable ℂ b.val := fun z ↦
      b.property.2.1.differentiableAt (by simp)
    apply eq_of_agree_rightHalf (fun z _ ↦ (hb_entire.analyticAt z).meromorphicNFAt)
      (fun z _ ↦ ((Λ₀).property.analyticAt z).meromorphicNFAt) 1
    intro z hz
    have hreg : z ∈ ({0, 1}ᶜ : Set ℂ) := by
      simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
      constructor <;> rintro rfl <;> norm_num at hz
    have hhalf : 1 < quasiCharacterAbscissa (ideleClassNorm ℚ) (isProperMap_ideleClassNorm ℚ)
        (ideleClassNorm_ne_one (F := ℚ)) (ideleClassNormTwist χ₀ z) := by
      rwa [quasiCharacterAbscissa_ideleClassNormTwist]
    have hZ : globalIdelicZFunction f (ideleClassNormTwist χ₀ z) = L₀ z :=
      (globalIdelicZFunction_eq_integral f hhalf).trans
        ((hf ⟨z, hz⟩).trans ((continuedCompletedHeckeL_spec χ₀).2 ⟨z, hz⟩).symm)
    let w : ({-(((0 : ℝ) : ℂ) * Complex.I), 1 - ((0 : ℝ) : ℂ) * Complex.I}ᶜ : Set ℂ) :=
      ⟨z, by simpa using hreg⟩
    rw [lambda_apply_of_regular τ hτ z hreg]
    have he := hb w
    rw [hM f w] at he
    simpa only [w, Complex.ofReal_zero, zero_mul, add_zero, sub_zero, hZ] using he
  rw [← hEq]
  exact b.property

private theorem eulerDenominator_norm_le (p : ℝ) (hp : 1 ≤ p) (a : ℝ) {z : ℂ} (hz : a ≤ z.re) :
    ‖1 - (p : ℂ) ^ (-z)‖ ≤ 1 + p ^ (-a) := by
  refine norm_sub_le _ _ |>.trans ?_
  rw [norm_one, Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans_le hp), Complex.neg_re]
  exact add_le_add_right (Real.rpow_le_rpow_of_exponent_le hp (neg_le_neg hz)) _

private theorem generator_mem_schwartzBergman :
    ((G₀).val : ℂ → ℂ) ∈ schwartzBergmanSubmodule (univ : Set ℝ) := by
  refine ⟨fun z hz ↦ (hz (mem_univ _)).elim, (G₀).property.differentiableOn, ?_⟩
  intro a b hab hI N
  obtain ⟨C, hC⟩ := (lambda_mem_schwartzBergman τ hτ).2.2 a b hab hI N
  refine ⟨(1 + (2 : ℝ) ^ (-a)) * (1 + (3 : ℝ) ^ (-a)) * max C 0, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  have hΛ : ‖z ^ N * (Λ₀).val z‖ ≤ max C 0 := (hC ⟨z, hz, rfl⟩).trans (le_max_left _ _)
  have h₂ := eulerDenominator_norm_le 2 (by norm_num) a hz.1
  have h₃ := eulerDenominator_norm_le 3 (by norm_num) a hz.1
  change ‖z ^ N * (G₀).val z‖ ≤ _
  rw [generator τ hτ z, ← mul_assoc, mul_comm (z ^ N), mul_assoc, norm_mul, norm_mul]
  rw [Complex.ofReal_ofNat] at h₂ h₃
  gcongr

/-- Dividing by a power of the coordinate preserves strip bounds if the quotient is entire. -/
private theorem schwartzBergman_divide_pow {g v : ℂ → ℂ}
    (hg : g ∈ schwartzBergmanSubmodule (univ : Set ℝ)) (hv : Differentiable ℂ v)
    (k : ℕ) (hfactor : ∀ s, g s = s ^ k * v s) :
    v ∈ schwartzBergmanSubmodule (univ : Set ℝ) := by
  refine ⟨fun z hz ↦ (hz (mem_univ _)).elim, hv.differentiableOn, ?_⟩
  intro a b hab hI N
  obtain ⟨A, hA⟩ := hg.2.2 a b hab hI N
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    (f := fun s : ℂ ↦ s ^ N * v s) ((continuous_pow N).mul hv.continuous).continuousOn
  refine ⟨max A B, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  change ‖z ^ N * v z‖ ≤ max A B
  by_cases hball : z ∈ Metric.closedBall (0 : ℂ) 1
  · exact (hB z hball).trans (le_max_right _ _)
  · have hnorm : 1 ≤ ‖z‖ := by
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hball
      exact hball.le
    have hgz : ‖z ^ N * g z‖ ≤ A := hA ⟨z, hz, rfl⟩
    calc
      ‖z ^ N * v z‖ ≤ ‖z‖ ^ k * ‖z ^ N * v z‖ :=
        le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ hnorm)
      _ = ‖z ^ N * g z‖ := by
        rw [hfactor z, mul_left_comm (z ^ N)]
        simp only [norm_mul, norm_pow]
      _ ≤ max A B := hgz.trans (le_max_left _ _)

private theorem psi_mem_schwartzBergman :
    psiValue τ hτ ∈ schwartzBergmanSubmodule (univ : Set ℝ) ∧
    psiDeriv τ hτ ∈ schwartzBergmanSubmodule (univ : Set ℝ) := by
  let W := schwartzBergmanSubmodule (univ : Set ℝ)
  let a := V τ hτ 0
  let b := deriv (V τ hτ) 0
  let w : ℂ → ℂ := fun s ↦ s * V τ hτ s
  have hG := generator_mem_schwartzBergman τ hτ
  have hv : V τ hτ ∈ W :=
    schwartzBergman_divide_pow hG (V_entire τ hτ) 2 (factorization τ hτ)
  have hw : w ∈ W := schwartzBergman_divide_pow hG (differentiable_id.mul (V_entire τ hτ)) 1 (by
    intro s
    rw [factorization τ hτ s, pow_one]
    change s ^ 2 * V τ hτ s = s * (s * V τ hτ s)
    rw [pow_two, mul_assoc])
  have h₀ : psiValue τ hτ = a⁻¹ • V τ hτ - (b / a ^ 2) • w := by
    funext s
    change V τ hτ s / a - b / a ^ 2 * s * V τ hτ s =
      a⁻¹ * V τ hτ s - b / a ^ 2 * (s * V τ hτ s)
    rw [div_eq_inv_mul, mul_assoc]
  have h₁ : psiDeriv τ hτ = a⁻¹ • w := by
    funext s
    change (s * V τ hτ s) / a = a⁻¹ * (s * V τ hτ s)
    exact div_eq_inv_mul _ _
  exact ⟨h₀.symm ▸ W.sub_mem (W.smul_mem _ hv) (W.smul_mem _ hw), h₁.symm ▸ W.smul_mem _ hw⟩

/-- A jet of order below the generator's multiplicity vanishes on the divisibility submodule. -/
private theorem jet_ker_of_lt_order (z : ℂ) (m : ℕ)
    (hm : (m : ℕ∞) < analyticOrderAt ((G₀).val : ℂ → ℂ) z) :
    schwartzBergmanDivisible G₀ ≤ ((entireJet z m).comp schwartzBergmanEntireInclusion).ker := by
  intro f hf
  have hmem : schwartzBergmanEntireInclusion f ∈ Ideal.span {G₀} := hf
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.mp hmem
  change entireJet z m (schwartzBergmanEntireInclusion f) = 0
  rw [entireJet_apply, ← hu]
  change iteratedDeriv m ((u.val : ℂ → ℂ) * ((G₀).val : ℂ → ℂ)) z = 0
  have huA := u.property.analyticAt z
  have hGA := (G₀).property.analyticAt z
  apply (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (huA.mul hGA)).mp _ m
    (Nat.lt_succ_self m)
  rw [analyticOrderAt_mul huA hGA]
  exact (Order.add_one_le_of_lt hm).trans le_add_self

/-- Paper: Example 8.1.4.4, p. 423. The two explicit functions belong to X.
The jet functionals on X/Y_D pair with their classes as the coordinate vectors
for evaluation and first derivative at zero. -/
theorem quotientBiorthogonal :
    let Y := schwartzBergmanDivisible G₀
    ∃ f₀ f₁ : X, f₀.val = psiValue τ hτ ∧ f₁.val = psiDeriv τ hτ ∧
      ∀ (z : ℂ) (m : ℕ), (G₀).val z = 0 → (m : ℕ∞) < analyticOrderAt ((G₀).val : ℂ → ℂ) z →
        ∃ jet : StrongDual ℂ (X ⧸ Y),
          (∀ f : X, jet (Submodule.Quotient.mk f) = iteratedDeriv m f.val z) ∧
          jet (Submodule.Quotient.mk f₀) = (if z = 0 ∧ m = 0 then 1 else 0) ∧
          jet (Submodule.Quotient.mk f₁) = (if z = 0 ∧ m = 1 then 1 else 0) := by
  dsimp only
  obtain ⟨h₀, h₁⟩ := psi_mem_schwartzBergman τ hτ
  let f₀ : X := ⟨_, h₀⟩
  let f₁ : X := ⟨_, h₁⟩
  refine ⟨f₀, f₁, rfl, rfl, fun z m hG hm ↦ ?_⟩
  let J := (entireJet z m).comp schwartzBergmanEntireInclusion
  let jet := (schwartzBergmanDivisible G₀).liftQL J (jet_ker_of_lt_order τ hτ z m hm)
  have hval (f : X) : jet (Submodule.Quotient.mk f) = iteratedDeriv m f.val z := by
    change entireJet z m (schwartzBergmanEntireInclusion f) = _
    rw [entireJet_apply]
    exact congrArg (fun v : ℂ → ℂ ↦ iteratedDeriv m v z)
      (funext (schwartzBergmanEntireInclusion_apply f))
  suffices hj : iteratedDeriv m (psiValue τ hτ) z = (if z = 0 ∧ m = 0 then 1 else 0) ∧
      iteratedDeriv m (psiDeriv τ hτ) z = (if z = 0 ∧ m = 1 then 1 else 0) by
    exact ⟨jet, hval, (hval f₀).trans hj.1, (hval f₁).trans hj.2⟩
  by_cases hz : z = 0
  · subst z
    rw [generator_order τ hτ] at hm
    have hm₂ : m < 2 := by exact_mod_cast hm
    have hcases : m = 0 ∨ m = 1 := by omega
    rcases hcases with hm₀ | hm₁
    · simp [hm₀, iteratedDeriv_zero, (psiValue_jet τ hτ).1, (psiDeriv_jet τ hτ).1]
    · simp [hm₁, iteratedDeriv_one, (psiValue_jet τ hτ).2, (psiDeriv_jet τ hτ).2]
  · simpa only [hz, false_and, ite_false] using otherJets τ hτ z hz hG m hm

end RatOrbitalJets

end RiemannMasullo
