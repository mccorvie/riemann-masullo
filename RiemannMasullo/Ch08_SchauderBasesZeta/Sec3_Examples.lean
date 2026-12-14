module

public import RiemannMasullo.Ch08_SchauderBasesZeta.Sec4
public import RiemannMasullo.Ch04_ThetaZSpaces.Sec3b
public import RiemannMasullo.ForMathlib.Analysis.Distribution.SchwartzSpace.Gaussian
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import Mathlib.NumberTheory.Padics.HeightOneSpectrum
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Notation

import RiemannMasullo.Ch08_SchauderBasesZeta.Sec7
import RiemannMasullo.ForMathlib.Analysis.MellinTransform.Holomorphic
import RiemannMasullo.ForMathlib.MeasureTheory.Group.Arithmetic

/-! # Orbital coordinates at the split prime five and interpolation at two real poles -/

@[expose] public noncomputable section

open Asymptotics Filter IsDedekindDomain MeasureTheory NumberField Set Topology
open scoped Classical Matrix ContDiff

namespace RiemannMasullo

set_option quotPrecheck false

section GaussianPlaces

local notation "K" => CyclotomicField 4 ℚ
local notation "V" => HeightOneSpectrum (𝓞 K)
local notation "five" => (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨5, Nat.prime_five⟩
local notation "ι" => (@IsCyclotomicExtension.zeta_spec 4 _ ℚ K _ _ (CyclotomicField.algebra 4 ℚ)
  (CyclotomicField.isCyclotomicExtension 4 ℚ)).toInteger

/-- The chosen primitive fourth root squares to minus one in the ring of integers. -/
private theorem gaussianFive_i_sq : ι ^ 2 = (-1 : 𝓞 K) := by
  have hι : IsPrimitiveRoot (ι : 𝓞 K) 4 :=
    (@IsCyclotomicExtension.zeta_spec 4 _ ℚ K _ _ (CyclotomicField.algebra 4 ℚ)
      (CyclotomicField.isCyclotomicExtension 4 ℚ)).toInteger_isPrimitiveRoot
  have h : (ι ^ 2) ^ 2 = 1 := by
    rw [← pow_mul]
    exact hι.pow_eq_one
  exact (sq_eq_one_iff.mp h).resolve_left (hι.pow_ne_one_of_pos_of_lt (by decide) (by decide))

/-- Paper: Example 8.3.1.8, p. 451. Five factors in the Gaussian integers as
the product of two plus and two minus a primitive fourth root of unity.
Deviation: The Gaussian integers are the ring of integers of the fourth cyclotomic field. -/
theorem gaussianFive_factorization : (5 : 𝓞 K) = (2 + ι) * (2 - ι) := by
  rw [← sq_sub_sq, gaussianFive_i_sq]
  norm_num

/-- Paper: Example 8.3.1.8, p. 451. The finite part of S consists of the prime
ideal divisors of (5) in the fourth cyclotomic field. -/
def gaussianFivePlaces : Finset V :=
  (Ideal.finite_factors (I := Ideal.span {(5 : 𝓞 K)})
    (Ideal.span_singleton_eq_bot.not.mpr (OfNat.ofNat_ne_zero 5))).toFinset

/-- Paper: Example 8.3.1.8, p. 451. These are precisely the places over five. -/
theorem gaussianFivePlaces_mem (v : V) : v ∈ gaussianFivePlaces ↔ v.under (𝓞 ℚ) = five := by
  have hf : Ideal.span {(5 : 𝓞 ℚ)} = (five).asIdeal := by
    change Ideal.span {(5 : 𝓞 ℚ)} =
      (Ideal.span {(5 : ℤ)}).map (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)).symm
    rw [Ideal.map_span, Set.image_singleton, map_ofNat]
  have hm : (5 : 𝓞 K) ∈ v.asIdeal ↔ (5 : 𝓞 ℚ) ∈ (v.under (𝓞 ℚ)).asIdeal := by
    change _ ↔ algebraMap (𝓞 ℚ) (𝓞 K) 5 ∈ v.asIdeal
    rw [map_ofNat]
  rw [gaussianFivePlaces, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Ideal.dvd_span_singleton,
    hm, ← Ideal.span_singleton_le_iff_mem, hf]
  exact ⟨fun h ↦ HeightOneSpectrum.ext ((five).isMaximal.eq_of_le
    (v.under (𝓞 ℚ)).isPrime.ne_top h).symm, fun h ↦ h ▸ le_rfl⟩

/-- The fourth cyclotomic field has signature (0, 1). -/
private theorem gaussianFive_signature :
    InfinitePlace.nrRealPlaces K = 0 ∧ InfinitePlace.nrComplexPlaces K = 1 := by
  have : @IsCyclotomicExtension {4} ℚ K _ _ DivisionRing.toRatAlgebra := by
    rw [Subsingleton.elim (DivisionRing.toRatAlgebra : Algebra ℚ K) (CyclotomicField.algebra 4 ℚ)]
    exact CyclotomicField.isCyclotomicExtension 4 ℚ
  refine ⟨IsCyclotomicExtension.Rat.nrRealPlaces_eq_zero K (n := 4) (by decide), ?_⟩
  rw [IsCyclotomicExtension.Rat.nrComplexPlaces_eq_totient_div_two 4 K]
  decide

/-- The two principal ideal norms are the squared complex moduli of their generators. -/
private theorem gaussianFive_factors_absNorm :
    (Ideal.span {(2 : 𝓞 K) + ι}).absNorm = 5 ∧ (Ideal.span {(2 : 𝓞 K) - ι}).absNorm = 5 := by
  classical
  let w : InfinitePlace K := Classical.choice inferInstance
  have hw : w.IsComplex := (nrRealPlaces_eq_zero_iff.mp gaussianFive_signature.1).isComplex w
  have hcard : Fintype.card (InfinitePlace K) = 1 := by
    rw [InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
      gaussianFive_signature.1, gaussianFive_signature.2, zero_add]
  let e : 𝓞 K →+* ℂ := w.embedding.comp (algebraMap (𝓞 K) K)
  have hsq : (e ι) ^ 2 = Complex.I ^ 2 := by
    rw [← map_pow, gaussianFive_i_sq, map_neg, map_one, Complex.I_sq]
  have hnorm (a : 𝓞 K) : ((Ideal.span {a}).absNorm : ℝ) = ‖e a‖ ^ 2 := by
    rw [Ideal.absNorm_span_singleton, Nat.cast_natAbs, ← Rat.cast_intCast, Int.cast_abs,
      Algebra.coe_norm_int, ← InfinitePlace.prod_eq_abs_norm,
      univ_eq_singleton_of_card_one w hcard, Finset.prod_singleton, hw.mult_eq_two]
    rw [← InfinitePlace.norm_embedding_eq]
    rfl
  constructor <;> apply Nat.cast_injective (R := ℝ) <;> rw [hnorm, Complex.sq_norm]
  · rw [map_add, map_ofNat]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hi | hi <;>
      norm_num [hi, Complex.normSq_apply, Complex.add_re, Complex.add_im]
  · rw [map_sub, map_ofNat]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hi | hi <;>
      norm_num [hi, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]

/-- The Gaussian factors generate distinct height-one primes and exhaust the places over five. -/
private theorem gaussianFivePlaces_pair :
    ∃ p q : V, gaussianFivePlaces = {p, q} ∧ p ≠ q ∧
      p.asIdeal = Ideal.span {2 + ι} ∧ q.asIdeal = Ideal.span {2 - ι} := by
  have prime (a : 𝓞 K) (h : (Ideal.span {a}).absNorm = 5) :
      ∃ v : V, v.asIdeal = Ideal.span {a} := by
    have hirr : Irreducible (Ideal.span {a}).absNorm := by
      rw [h]
      exact Nat.prime_five
    refine ⟨⟨Ideal.span {a}, Ideal.isPrime_of_irreducible_absNorm hirr, ?_⟩, rfl⟩
    intro hbot
    rw [hbot, Ideal.absNorm_bot] at h
    omega
  obtain ⟨p, hp⟩ := prime _ gaussianFive_factors_absNorm.1
  obtain ⟨q, hq⟩ := prime _ gaussianFive_factors_absNorm.2
  have hplus : 2 + ι ∈ p.asIdeal := hp ▸ Ideal.subset_span (Set.mem_singleton _)
  have hminus : 2 - ι ∈ q.asIdeal := hq ▸ Ideal.subset_span (Set.mem_singleton _)
  have hp5 : (5 : 𝓞 K) ∈ p.asIdeal :=
    gaussianFive_factorization ▸ p.asIdeal.mul_mem_right _ hplus
  have hq5 : (5 : 𝓞 K) ∈ q.asIdeal :=
    gaussianFive_factorization ▸ q.asIdeal.mul_mem_left _ hminus
  have hpq : p ≠ q := by
    intro heq
    have h4 : (4 : 𝓞 K) ∈ p.asIdeal := by
      convert p.asIdeal.add_mem hplus (heq ▸ hminus) using 1
      ring
    have h1 : (1 : 𝓞 K) ∈ p.asIdeal := by
      convert p.asIdeal.sub_mem hp5 h4 using 1
      norm_num
    exact p.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h1)
  refine ⟨p, q, ?_, hpq, hp, hq⟩
  ext v
  rw [gaussianFivePlaces, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Ideal.dvd_span_singleton,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hv
    rw [gaussianFive_factorization] at hv
    rcases v.isPrime.mem_or_mem hv with h | h
    · left
      apply HeightOneSpectrum.ext
      exact (p.isMaximal.eq_of_le v.isPrime.ne_top (hp ▸ (Ideal.span_singleton_le_iff_mem _).mpr h)).symm
    · right
      apply HeightOneSpectrum.ext
      exact (q.isMaximal.eq_of_le v.isPrime.ne_top (hq ▸ (Ideal.span_singleton_le_iff_mem _).mpr h)).symm
  · rintro (h | h)
    · exact h ▸ hp5
    · exact h ▸ hq5

/-- Paper: Example 8.3.1.8, p. 451. There are two places over five. -/
theorem gaussianFivePlaces_card : gaussianFivePlaces.card = 2 := by
  obtain ⟨p, q, hpq, hne, _, _⟩ := gaussianFivePlaces_pair
  rw [hpq, Finset.card_pair_eq_two_iff.mpr hne]

/-- Paper: Example 8.3.1.8, p. 451. The two places are generated by the two Gaussian factors. -/
theorem gaussianFivePlaces_ideals :
    gaussianFivePlaces.image (fun v ↦ v.asIdeal) = {Ideal.span {2 + ι}, Ideal.span {2 - ι}} := by
  obtain ⟨p, q, hpq, _, hp, hq⟩ := gaussianFivePlaces_pair
  rw [hpq, Finset.image_insert, Finset.image_singleton, hp, hq]

/-- Paper: Example 8.3.1.8, p. 451. Both finite residue fields have five elements. -/
theorem gaussianFivePlaces_residue_card (v : gaussianFivePlaces) :
    Nat.card (𝓞 K ⧸ v.val.asIdeal) = 5 := by
  have hv := Finset.mem_image_of_mem (fun w : V ↦ w.asIdeal) v.property
  rw [gaussianFivePlaces_ideals, Finset.mem_insert, Finset.mem_singleton] at hv
  rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply]
  rcases hv with h | h
  · rw [h, gaussianFive_factors_absNorm.1]
  · rw [h, gaussianFive_factors_absNorm.2]

/-- Paper: Example 8.3.1.8, p. 451. The archimedean part of S has one place. -/
theorem gaussianFivePlaces_archimedean_card : Fintype.card (InfinitePlace K) = 1 := by
  rw [InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
    gaussianFive_signature.1, gaussianFive_signature.2, zero_add]

/-- Paper: Example 8.3.1.8, p. 451. The infinite place of the Gaussian field is complex. -/
theorem gaussianFivePlaces_isComplex (w : InfinitePlace K) : w.IsComplex :=
  (nrRealPlaces_eq_zero_iff.mp gaussianFive_signature.1).isComplex w

local notation "S₅" => gaussianFivePlaces
local notation "G₅" => SIdeleQuotient K S₅
local notation "normG" => sIdeleQuotientNorm K S₅
local notation "c₀" => (1 : QuasiCharacter G₅)
local notation "chart" => quasiCharacterNormTwist (G := G₅) normG (isProperMap_sIdeleQuotientNorm K S₅).continuous c₀
local notation "ℓ" => Real.log 5

/-- Paper: Example 8.3.1.8, p. 451. The common ordinates are integer multiples
of two pi i divided by log five. -/
def gaussianFiveOrdinate (m : ℤ) : ℂ := 2 * Real.pi * Complex.I * m / ℓ

/-- Every point of the trivial norm chart restricts trivially to the norm-one subgroup. -/
private theorem gaussianFive_chart_component (s : ℂ) :
    normOneRestriction normG (chart s) =
      (⟨Circle.coeHom, continuous_subtype_val⟩ : Circle →ₜ* ℂ).comp
        (1 : PontryaginDual (normG).ker) := by
  ext1 u
  change (1 : ℂ) * (((normG u.val).val : ℝ) : ℂ) ^ s =
    ((1 : PontryaginDual (normG).ker) u : ℂ)
  rw [MonoidHom.mem_ker.mp u.property]
  simp

/-- The exponential period gives the zero set of the Euler denominator at five. -/
private theorem gaussianFive_cpow_eq_one_iff (s : ℂ) :
    (5 : ℂ) ^ (-s) = 1 ↔ ∃ m : ℤ, s = gaussianFiveOrdinate m := by
  have hlog : (ℓ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.log_pos (by norm_num : (1 : ℝ) < 5)).ne'
  rw [Complex.cpow_def_of_ne_zero (by norm_num : (5 : ℂ) ≠ 0),
    show Complex.log 5 = (ℓ : ℂ) from (Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 5)).symm,
    Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨-m, (eq_div_iff hlog).2 ?_⟩
    rw [Int.cast_neg]
    linear_combination -hm
  · rintro ⟨m, hm⟩
    have h := (eq_div_iff hlog).1 hm
    refine ⟨-m, ?_⟩
    rw [Int.cast_neg]
    linear_combination -h

/-- Paper: Example 8.3.1.8, p. 451. For either place the set of finite poles is
the same progression in the trivial character's norm chart. -/
theorem gaussianFive_progression (v : S₅) (s : ℂ) :
    v ∈ sLocalFinitePolePlaces (chart s) ↔ ∃ m : ℤ, s = gaussianFiveOrdinate m := by
  rw [sLocalOrbitalFinitePole_iff (F := K) (S := S₅) 1 v _ (gaussianFive_chart_component s)]
  have hunram : sLocalOrbitalUnramified (F := K) (S := S₅) 1 v := fun u ↦ PontryaginDual.one_apply _
  rw [and_iff_right hunram]
  let π := sLocalOrbitalUniformizer (F := K) v
  let x := sLocalOrbitalInsert (F := K) v π
  have hmod : ((normG x).val : ℝ) = ‖π.val‖ := by
    have h := sLocalFiniteRestriction_norm (F := K) v π
    change ((1 : PontryaginDual G₅) x : ℂ) *
      (((normG x).val : ℝ) : ℂ) ^ (1 : ℂ) = (‖π.val‖ : ℂ) at h
    simp only [PontryaginDual.one_apply, Circle.coe_one, one_mul, Complex.cpow_one] at h
    exact_mod_cast h
  have hq : v.val.asIdeal.absNorm = 5 := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
    exact gaussianFivePlaces_residue_card v
  have hπ := sLocalOrbitalUniformizer_norm (F := K) v
  change ‖π.val‖ = (v.val.asIdeal.absNorm : ℝ)⁻¹ at hπ
  change (1 : ℂ) * (((normG x).val : ℝ) : ℂ) ^ s = 1 ↔ _
  rw [one_mul, hmod, hπ, hq]
  change (((5 : ℝ)⁻¹ : ℝ) : ℂ) ^ s = 1 ↔ _
  rw [Complex.ofReal_inv,
    Complex.inv_cpow_ofReal_nonneg (by norm_num : (0 : ℝ) ≤ 5) s, ← Complex.cpow_neg]
  exact gaussianFive_cpow_eq_one_iff s

/-- Paper: Example 8.3.1.8, p. 451. At each common ordinate the primary multiplicity is two. -/
theorem gaussianFive_primaryMultiplicity (m : ℤ) :
    sLocalPrimaryPoleMultiplicity five (chart (gaussianFiveOrdinate m)) = 2 := by
  have hplaces : sLocalFinitePolePlaces (chart (gaussianFiveOrdinate m)) = Finset.univ :=
    Finset.eq_univ_of_forall fun v ↦ (gaussianFive_progression v _).2 ⟨m, rfl⟩
  have hprimary (v : S₅) : v.val ∈ sLocalPrimaryPlaces S₅ five :=
    (mem_sLocalPrimaryPlaces five v.val).2
      ⟨v.property, (gaussianFivePlaces_mem v.val).1 v.property⟩
  rw [sLocalPrimaryPoleMultiplicity, sLocalFinitePoleMultiplicity, hplaces,
    Finset.filter_true_of_mem (fun v _ ↦ hprimary v), Finset.card_univ,
    Fintype.card_coe, gaussianFivePlaces_card]

/-- Paper: Example 8.3.1.8, p. 451. The two Fourier indices at each shared
ordinate correspond to derivative orders zero and one. -/
theorem gaussianFive_fourierIndices (m : ℤ) (k : ℕ) :
    (∃ j : SLocalOrbitalIndex (S := S₅) (sLocalPrimaryPlaces S₅ five) 1,
      j.val = (chart (gaussianFiveOrdinate m), k)) ↔ k = 0 ∨ k = 1 := by
  have hm : sLocalFinitePoleMultiplicity (sLocalPrimaryPlaces S₅ five)
      (chart (gaussianFiveOrdinate m)) = 2 := gaussianFive_primaryMultiplicity m
  rw [← show k < 2 ↔ k = 0 ∨ k = 1 by omega]
  constructor
  · rintro ⟨j, hj⟩
    have h := j.property.2
    rw [hj] at h
    exact hm ▸ h
  · intro hk
    exact ⟨⟨(chart (gaussianFiveOrdinate m), k),
      gaussianFive_chart_component _, hm.symm ▸ hk⟩, rfl⟩

/-- Paper: Example 8.3.1.8, p. 451. The negative prime power equals one on the progression. -/
theorem gaussianFive_cpow_ordinate (m : ℤ) : (5 : ℂ) ^ (-gaussianFiveOrdinate m) = 1 :=
  (gaussianFive_cpow_eq_one_iff _).2 ⟨m, rfl⟩

section Splitting

local notation "cutoff" => {b : ℝ → ℝ // ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧
  (∀ t, 0 ≤ b t) ∧ (∀ t ∈ Icc 0 ℓ, 0 < b t) ∧ ∀ t : ℝ, ∑' k : ℤ, b (t + k * ℓ) = 1}
local notation "circleTest" => SchwartzBruhat (Multiplicative (AddCircle ℓ))
local notation "mass" => (sLocalNormOneQuotientMeasure K S₅).real univ
local notation "logNorm(" x ")" => Real.log ((normG x).val : ℝ)
local notation "mG" => continuousSIdeleQuotientNorm K S₅
local notation "hmG" => sLocalOrbital_modulation (F := K) (S := S₅)
local notation "E₁" => ↥(modulatedDecayIsotype (G := G₅) mG univ (mem_univ (0 : ℝ)) 1)
local notation "curve(" x ")" => Multiplicative.ofAdd (logNorm(x) : AddCircle ℓ)
local notation "liftValue(" b ", " φ ", " x ")" =>
  ((mass * ℓ : ℝ) : ℂ)⁻¹ * (b).val (logNorm(x)) * (φ) (curve(x))
local notation "M(" u ")" => (fun s : ℂ ↦ ∫ x : G₅, (u).val.val x * chart s x ∂sLocalQuotientTamagawaMeasure K S₅)

/-- Pull a circle Schwartz–Bruhat function back to the real covering line. -/
private theorem gaussianFive_circleProfile_smooth (φ : circleTest) :
    ContDiff ℝ ∞ (fun t : ℝ ↦ φ (Multiplicative.ofAdd (t : AddCircle ℓ))) := by
  let C := Multiplicative (AddCircle ℓ)
  let : ConnectedSpace C := inferInstanceAs (ConnectedSpace (AddCircle ℓ))
  obtain ⟨a, e, f, hf⟩ := (mem_schwartzBruhatSubmodule_iff (G := C) φ.val).mp φ.property
  have ha (x : C) : x ∈ a.val.1 := by
    have ht := (OpenSubgroup.isClopen ⟨a.val.1, a.property.1⟩).eq_univ ⟨1, a.val.1.one_mem⟩
    change (a.val.1 : Set C) = univ at ht
    rw [← SetLike.mem_coe, ht]
    exact Set.mem_univ _
  let q : Multiplicative ℝ →* a.val.1 :=
    (QuotientAddGroup.mk' (AddSubgroup.zmultiples ℓ)).toMultiplicative.codRestrict _
      (fun _ ↦ ha _)
  have hq : Continuous q := (AddCircle.continuous_mk' ℓ).subtype_mk _
  let U := ElementaryLieGroup 1 0 0 PUnit.{1}
  let L : U →+ ℝ :=
    { toFun := fun u ↦ u.1 0, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  have hL : Continuous L := (EuclideanSpace.proj 0).continuous.comp continuous_fst
  let A := AddMonoidHom.toMultiplicative.symm
    (e.equiv.toMulEquiv.toMonoidHom.comp ((QuotientGroup.mk' _).comp (q.comp L.toMultiplicative)))
  have hA : Continuous A :=
    e.equiv.continuous.comp (QuotientGroup.continuous_mk.comp (hq.comp hL))
  let line (t : ℝ) : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 0) :=
    (t • EuclideanSpace.single 0 1, 0)
  have hline : ContDiff ℝ ∞ line := (contDiff_id.smul contDiff_const).prodMk contDiff_const
  let g : ElementaryLieGroup e.realDim e.torusDim e.latticeRank e.finiteFactor → ℂ := f
  have hg : ∀ z d, ContDiff ℝ ∞ (fun xt ↦ g (elementaryCover xt z d)) := f.property.1
  have h := (contDiff_comp_elementaryHom A hA hg 0 PUnit.unit).comp hline
  have he : ((fun u ↦ g (A (elementaryCover u 0 PUnit.unit))) ∘ line) =
      (fun t : ℝ ↦ φ (Multiplicative.ofAdd (t : AddCircle ℓ))) := by
    funext t
    have ht : L (elementaryCover (line t) 0 PUnit.unit) = t := by
      change (t • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 = t
      simp [PiLp.smul_apply, PiLp.single_eq_same]
    change _ = φ.val _
    rw [← hf, schwartzBruhatStageRealization_apply, dite_eq_left (ha _)]
    exact congrArg (fun r : ℝ ↦ g ((e.equiv (QuotientGroup.mk (q (Multiplicative.ofAdd r)))).toAdd)) ht
  exact he ▸ h

/-- A smooth real profile of the log of a positive character is Bruhat smooth. -/
private theorem gaussianFive_logProfile_smooth {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] (m : G →ₜ* NNRealˣ)
    {ρ : ℝ → ℂ} (hρ : ContDiff ℝ ∞ ρ) :
    IsBruhatSmooth (fun x : G ↦ ρ (Real.log ((m x).val : ℝ))) := by
  let χ : QuasiCharacter G :=
    { toFun := fun x ↦ ((m x).val : ℝ)
      map_one' := by simp
      map_mul' := fun x y ↦ by simp
      continuous_toFun := Complex.continuous_ofReal.comp (NNReal.continuous_coe.comp
        (Units.continuous_val.comp m.continuous)) }
  intro p
  obtain ⟨k, hk, hinv, hdesc⟩ :=
    (mem_bruhatSmoothSubmodule_iff _).1 (quasiCharacter_mem_bruhatSmooth χ) p
  let profile (z : ℂ) := ρ (Real.log z.re)
  refine ⟨k, hk, fun u x ↦ congrArg profile (hinv u x), fun a ha ↦ ?_⟩
  obtain ⟨q, hq, hd⟩ := hdesc a ha
  have hpos (y : a.quotient) : 0 < (q y).re := by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
    rw [hq]
    exact NNReal.coe_pos.mpr (m x.val).zero_lt
  refine ⟨profile ∘ q, fun x ↦ congrArg profile (hq x), fun e z d ↦ ?_⟩
  exact (hρ.of_le (by simp)).comp
    ((Complex.reCLM.contDiff.comp (hd e z d)).log fun _ ↦ (hpos _).ne')

/-- Paper: Example 8.3.1.8, p. 451. The compact radial lift in (8.3.1.24)
belongs to the trivial norm-one isotype of the all-weight decay space. -/
theorem gaussianFiveCyclicLift_exists (b : cutoff) (φ : circleTest) :
    ∃ u : E₁, ∀ x : G₅, u.val.val x = liftValue(b, φ, x) := by
  let ρ (t : ℝ) : ℂ := ((mass * ℓ : ℝ) : ℂ)⁻¹ * (b.val t : ℂ) *
    φ (Multiplicative.ofAdd (t : AddCircle ℓ))
  let L (x : G₅) := logNorm(x)
  have hρ : ContDiff ℝ ∞ ρ :=
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp b.property.1)).mul
      (gaussianFive_circleProfile_smooth φ)
  have hb : HasCompactSupport (fun t : ℝ ↦ (b.val t : ℂ)) :=
    b.property.2.1.comp_left Complex.ofReal_zero
  have hρc : HasCompactSupport ρ := hb.mul_left.mul_right
  have hL : IsProperMap L := by
    let e := (Nonneg.unitsHomeomorphPos ℝ).trans Real.expOrderIso.symm.toHomeomorph
    have h (x : G₅) : e (normG x) = L x :=
      (Real.log_of_pos (NNReal.coe_pos.mpr (normG x).zero_lt)).symm
    exact (funext h) ▸ e.isProperMap.comp (isProperMap_sIdeleQuotientNorm K S₅)
  have hcomp : HasCompactSupport (ρ ∘ L) := HasCompactSupport.intro
    (hL.isCompact_preimage hρc) fun x hx ↦ image_eq_zero_of_notMem_tsupport (f := ρ) (x := L x) hx
  have hsmooth : IsBruhatSmooth (ρ ∘ L) := gaussianFive_logProfile_smooth mG hρ
  let f : ModulatedExponentialDecay mG univ :=
    ⟨ρ ∘ L, bruhatCompactSupport_le_modulatedExponentialDecay mG univ (hmG).1 (hmG).2
      ⟨(mem_bruhatSmoothSubmodule_iff _).mpr hsmooth, hcomp⟩⟩
  refine ⟨⟨f, (mem_modulatedDecayIsotype_iff mG 1 univ (mem_univ (0 : ℝ)) f).mpr ?_⟩,
    fun x ↦ rfl⟩
  intro u x
  have hu : normG u.val = 1 := u.property
  have hx : L (u.val⁻¹ * x) = L x := by
    change Real.log (((normG (u.val⁻¹ * x)).val : ℝ)) = _
    rw [map_mul, map_inv, hu, inv_one, one_mul]
  change ρ (L (u.val⁻¹ * x)) = ((1 : PontryaginDual (normG).ker) u : ℂ) * ρ (L x)
  rw [hx, PontryaginDual.one_apply, Circle.coe_one, one_mul]

/-- Paper: Example 8.3.1.8, p. 451. The section in (8.3.1.24) lifts the cyclic
profile to the all-weight isotype using the fixed cutoff and the quotient mass. -/
def gaussianFiveCyclicLift (b : cutoff) (φ : circleTest) : E₁ :=
  (gaussianFiveCyclicLift_exists b φ).choose

/-- Paper: Example 8.3.1.8, p. 451. Evaluation gives the compact radial cutoff
times the cyclic test divided by the mass of the cyclic quotient. -/
theorem gaussianFiveCyclicLift_apply (b : cutoff) (φ : circleTest) (x : G₅) :
    (gaussianFiveCyclicLift b φ).val.val x = liftValue(b, φ, x) :=
  (gaussianFiveCyclicLift_exists b φ).choose_spec x

/-- Paper: Example 8.3.1.8, p. 451. The function B is the Mellin transform
of the corresponding cyclic lift. -/
def gaussianFiveLiftMellin (b : cutoff) (φ : circleTest) : ℂ → ℂ := M(gaussianFiveCyclicLift b φ)

variable (v : S₅) (πv : {u : (v.val.adicCompletion K)ˣ // ‖u.val‖ = (5 : ℝ)⁻¹})
local notation "γ" => (sLocalOrbitalInsert (F := K) (S := S₅) v πv.val)⁻¹
/-- Paper: Example 8.3.1.8, p. 451. The inverse of the inserted uniformizer
has module five. -/
theorem gaussianFiveGenerator_norm : ((mG γ).val : ℝ) = 5 := by
  have h := sLocalFiniteRestriction_norm (F := K) (S := S₅) v πv.val
  change ((1 : PontryaginDual G₅) (sLocalOrbitalInsert v πv.val) : ℂ) *
    (((mG (sLocalOrbitalInsert v πv.val)).val : ℝ) : ℂ) ^ (1 : ℂ) =
      (‖πv.val.val‖ : ℂ) at h
  simp only [PontryaginDual.one_apply, Circle.coe_one, one_mul, Complex.cpow_one] at h
  have hinsert : ((mG (sLocalOrbitalInsert v πv.val)).val : ℝ) = (5 : ℝ)⁻¹ := by
    exact_mod_cast h.trans (congrArg Complex.ofReal πv.property)
  rw [map_inv, Units.val_inv_eq_inv_val, NNReal.coe_inv, hinsert, inv_inv]

section CyclicQuotient

-- Elaborate the cyclic quotient before specializing to the S-idele quotient.
local notation "uniqueProfiles" => fun (H : Type) [CommGroup H] [TopologicalSpace H]
    (g : H) (N : Subgroup H) (t : H → Multiplicative (AddCircle ℓ)) ↦
  ∀ h : SchwartzBruhat (H ⧸ Subgroup.zpowers g),
    (∀ (k : N) (x : H), h (QuotientGroup.mk (k.val * x)) = h (QuotientGroup.mk x)) →
      ∃! φ : circleTest, ∀ x : H, h (QuotientGroup.mk x) = φ (t x)

private theorem gaussianFive_log_pos : 0 < ℓ := Real.log_pos (by norm_num)

private theorem gaussianFive_log_shift (k : ℤ) (x : G₅) :
    logNorm(γ ^ k * x) = logNorm(x) + k * ℓ := by
  change Real.log ((mG (γ ^ k * x)).val : ℝ) = _
  rw [map_mul, map_zpow, Units.val_mul, Units.val_zpow_eq_zpow_val, NNReal.coe_mul,
    NNReal.coe_zpow, gaussianFiveGenerator_norm v πv,
    Real.log_mul (zpow_ne_zero _ (by norm_num))
      (NNReal.coe_pos.mpr (Units.zero_lt (mG x))).ne',
    Real.log_zpow, add_comm]
  rfl

private theorem gaussianFive_circle_shift (t : ℝ) (k : ℤ) :
    ((t + k * ℓ : ℝ) : AddCircle ℓ) = t := by
  rw [AddCircle.coe_add, ← zsmul_eq_mul, AddCircle.coe_zsmul, AddCircle.coe_period,
    zsmul_zero, add_zero]

local notation "C₅" => Multiplicative (AddCircle ℓ)
local notation "Torus" => Multiplicative (ElementaryLieGroup 0 1 0 (PUnit : Type))

private theorem gaussianFive_circleCoordinates : Nonempty (C₅ ≃ₜ* Torus) := by
  let e := AddCircle.equivAddCircle ℓ (1 : ℝ) gaussianFive_log_pos.ne' one_ne_zero
  let d : C₅ ≃ₜ* Multiplicative (AddCircle (1 : ℝ)) :=
    ⟨e.toMultiplicative,
      AddCircle.continuous_equivAddCircle ℓ 1 gaussianFive_log_pos.ne' one_ne_zero,
      (AddCircle.homeomorphAddCircle ℓ 1 gaussianFive_log_pos.ne' one_ne_zero).symm.continuous⟩
  let j : Multiplicative (AddCircle (1 : ℝ)) ≃ₜ* Torus :=
    { toFun := fun z ↦ Multiplicative.ofAdd (0, fun _ : Fin 1 ↦ z.toAdd, 0, PUnit.unit)
      invFun := fun z ↦ Multiplicative.ofAdd (z.toAdd.2.1 0)
      left_inv := fun _ ↦ rfl
      right_inv := fun z ↦ by
        change (0, fun _ : Fin 1 ↦ z.toAdd.2.1 0, 0, PUnit.unit) = z.toAdd
        refine Prod.ext (Subsingleton.elim _ _) (Prod.ext ?_ (Subsingleton.elim _ _))
        funext i
        rw [Subsingleton.elim i 0]
      map_mul' := fun _ _ ↦ Prod.ext (Subsingleton.elim _ _) (Prod.ext rfl (Subsingleton.elim _ _))
      continuous_toFun := continuous_const.prodMk ((continuous_pi fun _ ↦ continuous_id).prodMk
        continuous_const)
      continuous_invFun := (continuous_apply 0).comp (continuous_fst.comp continuous_snd) }
  exact ⟨d.trans j⟩

section

variable {H : Type*} [CommGroup H] [TopologicalSpace H] [IsTopologicalGroup H]
  [T2Space H] [CompactSpace H]

private theorem gaussianFive_quotientCircle (p : H →ₜ* C₅) (hp : Function.Surjective p) :
    ∃ e : H ⧸ (p.toMonoidHom.ker) ≃ₜ* C₅, ∀ x : H, e (QuotientGroup.mk x) = p x := by
  let : Fact (0 < ℓ) := ⟨gaussianFive_log_pos⟩
  let e := QuotientGroup.quotientKerEquivOfSurjective p.toMonoidHom hp
  have hc : Continuous e := (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr p.continuous
  exact ⟨⟨e, hc, (Continuous.homeoOfEquivCompactToT2 (f := e.toEquiv) hc).symm.continuous⟩,
    fun _ ↦ rfl⟩

-- On a compact group the open subgroup of the structural pair can be the whole group.
private theorem gaussianFive_circleStage (coord : C₅ ≃ₜ* Torus)
    (p : H →ₜ* C₅) (hp : Function.Surjective p) :
    ∃ (a : BruhatStructuralPair H) (e : a.quotient ≃ₜ* Torus),
      (∀ x : H, x ∈ a.val.1) ∧
      (∀ k : (OrderDual.ofDual a.val.2 : Subgroup H), p k.val = 1) ∧
      ∀ x : a.val.1, e (QuotientGroup.mk x) = coord (p x.val) := by
  obtain ⟨e, -⟩ := gaussianFive_quotientCircle p hp
  let d : ElementaryLCAPresentation (H ⧸ p.toMonoidHom.ker) :=
    ⟨0, 1, 0, PUnit, e.trans coord⟩
  have hK : IsClosed (p.toMonoidHom.ker : Set H) := isClosed_eq p.continuous continuous_const
  let : T1Space (H ⧸ p.toMonoidHom.ker) := QuotientGroup.t1Space_iff.mpr hK
  have hk := (isBruhatGoodSubgroup_iff_compact_locallyEuclidean p.toMonoidHom.ker).mpr
    ⟨hK.isCompact, ((lca_elementary_iff (G := H ⧸ p.toMonoidHom.ker)).mpr ⟨d⟩).2⟩
  let : CompactSpace (⊤ : Subgroup H) :=
    isCompact_iff_compactSpace.mp (by simpa only [Subgroup.coe_top] using isCompact_univ)
  let a : BruhatStructuralPair H :=
    ⟨(⊤, OrderDual.toDual p.toMonoidHom.ker), isOpen_univ,
      isCompactlyGeneratedGroup_of_compact, hk, le_top⟩
  let p₀ : a.val.1 →ₜ* C₅ :=
    ⟨p.toMonoidHom.comp a.val.1.subtype, p.continuous.comp continuous_subtype_val⟩
  have hp₀ : Function.Surjective p₀ := fun y ↦ by
    obtain ⟨x, hx⟩ := hp y
    exact ⟨⟨x, Subgroup.mem_top x⟩, hx⟩
  obtain ⟨e₀, he₀⟩ := gaussianFive_quotientCircle p₀ hp₀
  exact ⟨a, e₀.trans coord, Subgroup.mem_top, fun k ↦ k.property,
    fun x ↦ congrArg coord (he₀ x)⟩

private theorem gaussianFive_average_fixed (a : BruhatStructuralPair H) (h : SchwartzBruhat H)
    (x : H) (hx : x ∈ a.val.1)
    (hfixed : ∀ k : (OrderDual.ofDual a.val.2 : Subgroup H), h (k.val * x) = h x) :
    schwartzBruhatStageAverage a h x = h x := by
  rw [schwartzBruhatStageAverage, ite_eq_left hx]
  refine (integral_congr_ae (.of_forall hfixed)).trans ?_
  rw [integral_const, measureReal_def]
  let k : Subgroup H := OrderDual.ofDual a.val.2
  let : MeasurableSpace k := borel _
  let : BorelSpace k := ⟨rfl⟩
  let : CompactSpace k := isCompact_iff_compactSpace.mp a.property.2.2.1.isCompact
  let U : TopologicalSpace.PositiveCompacts k := ⟨⟨univ, isCompact_univ⟩, by simp⟩
  change ((Measure.haarMeasure U) (U : Set k)).toReal • h x = h x
  rw [Measure.haarMeasure_self, ENNReal.toReal_one, one_smul]

private theorem gaussianFive_stage_profile (coord : C₅ ≃ₜ* Torus)
    (p : H →ₜ* C₅) (hp : Function.Surjective p) (h : SchwartzBruhat H)
    (hinv : ∀ k : p.toMonoidHom.ker, ∀ x : H, h (k.val * x) = h x) :
    ∃ u : ElementarySchwartz 0 1 0 (PUnit : Type), ∀ x : H, h x = u (coord (p x)).toAdd := by
  obtain ⟨a, e, ha, hk, he⟩ := gaussianFive_circleStage coord p hp
  let d : ElementaryLCAPresentation a.quotient := ⟨0, 1, 0, PUnit, e⟩
  obtain ⟨R, -, hR⟩ := schwartzBruhatStage_average_retraction a d
  refine ⟨R h, fun x ↦ ?_⟩
  have havg : schwartzBruhatStageAverage a h x = h x :=
    gaussianFive_average_fixed a h x (ha x) (fun k ↦ hinv ⟨k.val, hk k⟩ x)
  have hval : schwartzBruhatStageRealization a d (R h) x = (R h) (coord (p x)).toAdd := by
    rw [schwartzBruhatStageRealization_apply, dite_eq_left (ha x)]
    exact congrArg (fun t : Torus ↦ (R h) t.toAdd) (he ⟨x, ha x⟩)
  exact havg.symm.trans ((hR h x).symm.trans hval)

private theorem gaussianFive_circle_test (coord : C₅ ≃ₜ* Torus)
    (u : ElementarySchwartz 0 1 0 (PUnit : Type)) :
    ∃ φ : circleTest, ∀ t : C₅, φ t = u (coord t).toAdd := by
  let : Fact (0 < ℓ) := ⟨gaussianFive_log_pos⟩
  obtain ⟨a, e, ha, -, he⟩ :=
    gaussianFive_circleStage coord (ContinuousMonoidHom.id C₅) Function.surjective_id
  let d : ElementaryLCAPresentation a.quotient := ⟨0, 1, 0, PUnit, e⟩
  refine ⟨schwartzBruhatStageInclusion a d u, fun t ↦ ?_⟩
  change schwartzBruhatStageRealization a d u t = _
  rw [schwartzBruhatStageRealization_apply, dite_eq_left (ha t)]
  exact congrArg (fun z : Torus ↦ u z.toAdd) (he ⟨t, ha t⟩)

private theorem gaussianFive_descent (p : H →ₜ* C₅) (hp : Function.Surjective p)
    (h : SchwartzBruhat H)
    (hinv : ∀ k : p.toMonoidHom.ker, ∀ x : H, h (k.val * x) = h x) :
    ∃ φ : circleTest, ∀ x : H, h x = φ (p x) := by
  obtain ⟨coord⟩ := gaussianFive_circleCoordinates
  obtain ⟨u, hu⟩ := gaussianFive_stage_profile coord p hp h hinv
  obtain ⟨φ, hφ⟩ := gaussianFive_circle_test coord u
  exact ⟨φ, fun x ↦ (hu x).trans (hφ (p x)).symm⟩

end

private theorem gaussianFive_circleMap :
    ∃ p : G₅ →ₜ* C₅, ∀ x : G₅, p x = curve(x) := by
  let q : Multiplicative ℝ →ₜ* C₅ :=
    ⟨(QuotientAddGroup.mk' (AddSubgroup.zmultiples ℓ)).toMultiplicative, AddCircle.continuous_mk' ℓ⟩
  let L : NNRealˣ →ₜ* Multiplicative ℝ :=
    ⟨positiveRealLogEquiv.toMulEquiv.toMonoidHom, positiveRealLogEquiv.continuous⟩
  refine ⟨q.comp (L.comp mG), fun x ↦ ?_⟩
  exact congrArg (fun t : ℝ ↦ Multiplicative.ofAdd (t : AddCircle ℓ))
    (positiveRealLogEquiv_apply (mG x))

private theorem gaussianFive_curve_surjective : Function.Surjective (fun x : G₅ ↦ curve(x)) := by
  intro y
  obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective y.toAdd
  obtain ⟨u, hu⟩ := positiveRealLogEquiv.surjective (Multiplicative.ofAdd t)
  obtain ⟨x, hx⟩ := (hmG).2 u
  refine ⟨x, ?_⟩
  change ((Real.log ((mG x).val : ℝ) : ℝ) : AddCircle ℓ) = y.toAdd
  rw [← positiveRealLogEquiv_apply (mG x), hx, hu]
  exact ht

/-- Paper: Example 8.3.1.8, p. 451. A cyclic test invariant under the norm-one
group has a unique log-norm circle profile, for either place above five. -/
theorem gaussianFiveCyclicProfile : uniqueProfiles G₅ γ (normG).ker (fun x ↦ curve(x)) := by
  let Γ := Subgroup.zpowers γ
  let Q := G₅ ⧸ Γ
  have hγ : 1 < (mG γ).val := by
    have hr : (1 : ℝ) < ((mG γ).val : ℝ) := by
      rw [gaussianFiveGenerator_norm v πv]
      norm_num
    exact_mod_cast hr
  let : CompactSpace Q := modulatedCyclicQuotient_compact mG γ (hmG).1 hγ
  let : T1Space Q :=
    QuotientGroup.t1Space_iff.mpr (modulatedCyclicSubgroup_closed mG γ hγ)
  let q : G₅ →* Q := QuotientGroup.mk' Γ
  obtain ⟨r, hr⟩ := gaussianFive_circleMap
  have hΓ : Γ ≤ r.toMonoidHom.ker := by
    intro x hx
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    change r (γ ^ k) = 1
    rw [hr]
    change ((logNorm(γ ^ k) : ℝ) : AddCircle ℓ) = 0
    rw [← mul_one (γ ^ k), gaussianFive_log_shift v πv, gaussianFive_circle_shift]
    simp only [map_one, Units.val_one, NNReal.coe_one, Real.log_one, AddCircle.coe_zero]
  let p : Q →ₜ* C₅ :=
    ⟨QuotientGroup.lift Γ r.toMonoidHom hΓ,
      (QuotientGroup.isQuotientMap_mk Γ).continuous_iff.mpr r.continuous⟩
  have hp (x : G₅) : p (q x) = r x := rfl
  have hsurj : Function.Surjective p := fun y ↦ by
    obtain ⟨x, hx⟩ := gaussianFive_curve_surjective y
    exact ⟨q x, (hp x).trans ((hr x).trans hx)⟩
  intro h hinv
  have hfixed (k : p.toMonoidHom.ker) (z : Q) : h (k.val * z) = h z := by
    obtain ⟨y, hy⟩ := QuotientGroup.mk_surjective k.val
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective z
    have hky : r y = 1 := (hp y).symm.trans
      ((congrArg p hy).trans k.property)
    rw [hr] at hky
    have hmem : logNorm(y) ∈ AddSubgroup.zmultiples ℓ :=
      (QuotientAddGroup.eq_zero_iff _).mp (show (logNorm(y) : AddCircle ℓ) = 0 from hky)
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp hmem
    have hlog : logNorm(γ ^ (-n) * y) = 0 := by
      rw [gaussianFive_log_shift v πv, ← hn, zsmul_eq_mul, Int.cast_neg, neg_mul, add_neg_cancel]
    let d : (normG).ker :=
      ⟨γ ^ (-n) * y, MonoidHom.mem_ker.mpr (positiveRealLogEquiv.injective (by
        apply Multiplicative.toAdd.injective
        rw [positiveRealLogEquiv_apply, map_one]
        exact hlog))⟩
    have hqd : q d.val = k.val := by
      change q (γ ^ (-n) * y) = _
      rw [map_mul, show q (γ ^ (-n)) = 1 from
        (QuotientGroup.eq_one_iff _).mpr (Subgroup.zpow_mem_zpowers γ _), one_mul]
      exact hy
    change h (k.val * q x) = h (q x)
    rw [← hqd, ← map_mul q d.val x]
    exact hinv d x
  obtain ⟨φ, hφ⟩ := gaussianFive_descent p hsurj h hfixed
  have hcheck (x : G₅) : h (QuotientGroup.mk x) = φ (curve(x)) :=
    (hφ (q x)).trans (congrArg φ ((hp x).trans (hr x)))
  refine ⟨φ, hcheck, fun ψ hψ ↦ SchwartzBruhat.ext fun y ↦ ?_⟩
  obtain ⟨x, hx⟩ := gaussianFive_curve_surjective y
  exact hx ▸ (hψ x).symm.trans (hcheck x)

private theorem gaussianFive_cutoff_hasSum (b : cutoff) (t : ℝ) :
    HasSum (fun k : ℤ ↦ b.val (t + k * ℓ)) 1 := by
  let e := (Homeomorph.mulRight₀ ℓ gaussianFive_log_pos.ne').trans (Homeomorph.addLeft t)
  have hc : IsCompact ((fun k : ℤ ↦ t + k * ℓ) ⁻¹' tsupport b.val) :=
    Int.isClosedEmbedding_coe_real.isProperMap.isCompact_preimage
      (e.isProperMap.isCompact_preimage b.property.2.1)
  have hs : Summable (fun k : ℤ ↦ b.val (t + k * ℓ)) :=
    summable_of_ne_finset_zero (s := hc.finite_of_discrete.toFinset) (fun k hk ↦ by
      rw [Set.Finite.mem_toFinset] at hk
      change t + k * ℓ ∉ tsupport b.val at hk
      exact image_eq_zero_of_notMem_tsupport hk)
  simpa only [b.property.2.2.2.2 t] using hs.hasSum

/-- Paper: Example 8.3.1.8, p. 451. The orbit sum of Definition 7.4.2.1
recovers the input circle profile after multiplication by the quotient mass. -/
theorem gaussianFiveCyclicLift_section (b : cutoff) (φ : circleTest) (x : G₅) :
    HasSum (fun k : ℤ ↦ (gaussianFiveCyclicLift b φ).val.val (γ ^ k * x))
      (((mass * ℓ : ℝ) : ℂ)⁻¹ * φ (curve(x))) := by
  have hs := (Complex.ofRealCLM.hasSum (gaussianFive_cutoff_hasSum b (logNorm(x)))).mul_left
    (((mass * ℓ : ℝ) : ℂ)⁻¹ * φ (curve(x)))
  convert hs using 1
  · funext k
    rw [gaussianFiveCyclicLift_apply, gaussianFive_log_shift v πv, gaussianFive_circle_shift]
    change _ = (_ * _) * (↑(b.val (logNorm(x) + k * ℓ)) : ℂ)
    ring
  · simp

end CyclicQuotient

/-- Paper: Example 8.3.1.8, p. 451. The representative w is the first lift
plus the first cyclic difference applied to the second lift. -/
def gaussianFiveSplitRep (b : Fin 2 → cutoff) (φ : Fin 2 → circleTest) : E₁ :=
  gaussianFiveCyclicLift (b 0) (φ 0) +
    modulatedIsotypicDifferenceProduct (G := G₅) mG (hmG).1 (hmG).2 1 univ ordConnected_univ
      (mem_univ (0 : ℝ)) [γ] (gaussianFiveCyclicLift (b 1) (φ 1))

variable (b : Fin 2 → cutoff) (φ : Fin 2 → circleTest)
local notation "B(" j ")" => gaussianFiveLiftMellin (b j) (φ j)
local notation "W" => gaussianFiveSplitRep v πv b φ
local notation "sc(" m ")" => gaussianFiveOrdinate m

local notation "μ₅" => sLocalQuotientTamagawaMeasure K S₅
local notation "D₅" => ModulatedExponentialDecay mG (univ : Set ℝ)

private theorem gaussianFive_chart_apply (s : ℂ) (x : G₅) :
    chart s x = ((((mG x).val : ℝ) : ℂ) ^ s) := by
  change (1 : ℂ) * ((((mG x).val : ℝ) : ℂ) ^ s) = _
  exact one_mul _

private theorem gaussianFive_mellin_integrable (u : D₅) (s : ℂ) :
    Integrable (fun x : G₅ ↦ u.val x * chart s x) μ₅ := by
  let : MeasurableSpace G₅ := borel _
  let : BorelSpace G₅ := ⟨rfl⟩
  let : Measure.IsHaarMeasure μ₅ := (sLocalQuotientTamagawaMeasure_isWeil (F := K) (S := S₅)).1
  have hmem : chart s ∈ relativeVerticalStrip (mG).toMonoidHom (hmG).1.1 (hmG).1.2
      (univ : Set ℝ) := mem_univ _
  exact modulatedFourierMellin_integrable mG univ (hmG).1 ordConnected_univ
    univ_nonempty μ₅ isOpen_univ (hmG).2 u ⟨chart s, hmem⟩

private theorem gaussianFive_difference_apply (g x : G₅) (u : E₁) :
    (modulatedIsotypicDifferenceProduct mG (hmG).1 (hmG).2 1 univ
      ordConnected_univ (mem_univ (0 : ℝ)) [g] u).val.val x =
        u.val.val x - u.val.val (g * x) := by
  rw [modulatedIsotypicDifferenceProduct_apply_coe]
  change (modulatedCyclicDifference mG g (hmG).1 (hmG).2 univ
    ordConnected_univ ⟨0, mem_univ 0⟩ u.val).val x = _
  exact modulatedCyclicDifference_apply _ _ _ _ _ _ _ _ _

private theorem gaussianFive_integral_difference (g : G₅) (u w : G₅ → ℂ) (s : ℂ)
    (hu : Integrable (fun x ↦ u x * chart s x) μ₅)
    (hw : Integrable (fun x ↦ w x * chart s x) μ₅) :
    (∫ x : G₅, (u x + (w x - w (g * x))) * chart s x ∂μ₅) =
      (∫ x : G₅, u x * chart s x ∂μ₅) +
        (1 - chart s g⁻¹) * (∫ x : G₅, w x * chart s x ∂μ₅) := by
  let : MeasurableSpace G₅ := borel _
  let : BorelSpace G₅ := ⟨rfl⟩
  let : Measure.IsHaarMeasure μ₅ := (sLocalQuotientTamagawaMeasure_isWeil (F := K) (S := S₅)).1
  have htranslate (x : G₅) : w (g * x) * chart s x =
      chart s g⁻¹ * (w (g * x) * chart s (g * x)) := by
    have hx : chart s g⁻¹ * chart s (g * x) = chart s x := by
      rw [← map_mul, inv_mul_cancel_left]
    rw [← hx, mul_left_comm]
  have hint : Integrable (fun x : G₅ ↦ w (g * x) * chart s x) μ₅ := by
    simp_rw [htranslate]
    exact (hw.comp_mul_left g).const_mul _
  have hsub : Integrable (fun x : G₅ ↦ w x * chart s x - w (g * x) * chart s x) μ₅ :=
    hw.sub hint
  simp_rw [add_mul, sub_mul]
  rw [integral_add hu hsub, integral_sub hw hint]
  simp_rw [htranslate]
  rw [integral_const_mul, integral_mul_left_eq_self (fun x : G₅ ↦ w x * chart s x) g, one_mul]

/-- Paper: Example 8.3.1.8, p. 451. The Mellin transform of w is the first
transform plus the second transform multiplied by the Euler denominator at five. -/
theorem gaussianFiveSplit_mellin (s : ℂ) :
    M(W) s = B(0) s + (1 - (5 : ℂ) ^ (-s)) * B(1) s := by
  let u := (gaussianFiveCyclicLift (b 0) (φ 0)).val
  let w := (gaussianFiveCyclicLift (b 1) (φ 1)).val
  have hc : chart s γ⁻¹ = (5 : ℂ) ^ (-s) := by
    rw [gaussianFive_chart_apply, map_inv, Units.val_inv_eq_inv_val, NNReal.coe_inv,
      gaussianFiveGenerator_norm v πv, Complex.ofReal_inv,
      Complex.inv_cpow_ofReal_nonneg (by norm_num : (0 : ℝ) ≤ 5), Complex.cpow_neg]
    norm_num
  calc
    M(W) s = ∫ x : G₅, (u.val x + (w.val x - w.val (γ * x))) * chart s x ∂μ₅ := by
      apply integral_congr_ae (.of_forall fun x ↦ ?_)
      change (_ + _) * chart s x = _
      rw [gaussianFive_difference_apply]
    _ = B(0) s + (1 - (5 : ℂ) ^ (-s)) * B(1) s := by
      rw [gaussianFive_integral_difference γ u.val w.val s
        (gaussianFive_mellin_integrable u s) (gaussianFive_mellin_integrable w s), hc]
      rfl

/-- Paper: Example 8.3.1.8, p. 451. The second summand vanishes at each shared ordinate. -/
theorem gaussianFiveSplit_second_zero (m : ℤ) :
    (1 - (5 : ℂ) ^ (-sc(m))) * B(1) (sc(m)) = 0 := by
  rw [gaussianFive_cpow_ordinate, sub_self, zero_mul]

private theorem gaussianFive_mellin_differentiable (u : E₁) :
    Differentiable ℂ M(u) := by
  let : MeasurableSpace G₅ := borel _
  let : BorelSpace G₅ := ⟨rfl⟩
  let r (x : G₅) : ℝ := (mG x).val
  have hr : Continuous r :=
    NNReal.continuous_coe.comp (Units.continuous_val.comp (mG).continuous)
  have hp (x : G₅) : 0 < r x := NNReal.coe_pos.mpr (Units.zero_lt (mG x))
  have h := analyticOnNhd_integral_mul_cpow_of_integrable μ₅ u.val.val r hr.measurable hp
    (I := univ) isOpen_univ (fun z _ ↦ by
      simpa only [gaussianFive_chart_apply] using gaussianFive_mellin_integrable u.val z)
  intro z
  simpa only [gaussianFive_chart_apply] using (h z (mem_univ _)).differentiableAt

private theorem gaussianFive_euler_hasDerivAt (s : ℂ) :
    HasDerivAt (fun z : ℂ ↦ 1 - (5 : ℂ) ^ (-z))
      ((ℓ : ℂ) * (5 : ℂ) ^ (-s)) s := by
  refine (((hasDerivAt_id s).neg.const_cpow (Or.inl (by norm_num))).const_sub 1).congr_deriv ?_
  have hlog := Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 5)
  push_cast at hlog
  change -((5 : ℂ) ^ (-s) * Complex.log 5 * -1) = _
  rw [← hlog]
  ring

/-- Paper: Example 8.3.1.8, p. 451. Differentiating the second summand at the
shared ordinate gives log five times the value of the second lift transform. -/
theorem gaussianFiveSplit_second_derivative (m : ℤ) :
    deriv (fun s : ℂ ↦ (1 - (5 : ℂ) ^ (-s)) * B(1) s) (sc(m)) = ℓ * B(1) (sc(m)) := by
  have hB : DifferentiableAt ℂ B(1) (sc(m)) :=
    gaussianFive_mellin_differentiable (gaussianFiveCyclicLift (b 1) (φ 1)) _
  change deriv ((fun z : ℂ ↦ 1 - (5 : ℂ) ^ (-z)) * B(1)) (sc(m)) = _
  rw [((gaussianFive_euler_hasDerivAt (sc(m))).mul hB.hasDerivAt).deriv,
    gaussianFive_cpow_ordinate, mul_one, sub_self, zero_mul, add_zero]

/-- Paper: Example 8.3.1.8, p. 451. Evaluating the representative recovers the
first lift transform at every shared ordinate. -/
theorem gaussianFiveSplit_value (m : ℤ) : M(W) (sc(m)) = B(0) (sc(m)) := by
  rw [gaussianFiveSplit_mellin, gaussianFiveSplit_second_zero, add_zero]

open scoped NNReal in
private theorem gaussianFive_radial_integral (F : ℝ → ℂ) (hF : Continuous F) :
    (∫ x : G₅, F (logNorm(x)) ∂μ₅) = mass • ∫ t : ℝ, F t := by
  let : MeasurableSpace G₅ := borel _
  let : BorelSpace G₅ := ⟨rfl⟩
  let : MeasurableSpace (normG).ker := borel _
  let : BorelSpace (normG).ker := ⟨rfl⟩
  let : BorelSpace ℝ≥0ˣ := borelSpace_units_of_continuousInv₀ _
  let : SecondCountableTopology ℝ≥0ˣ := Units.isEmbedding_val₀.secondCountableTopology
  let : SecondCountableTopology (normG).ker := IsEmbedding.subtypeVal.secondCountableTopology
  let μ := sLocalNormOneQuotientMeasure K S₅
  let : CompactSpace (normG).ker := isCompact_iff_compactSpace.mp (hmG).1.isCompact_ker
  let : μ.IsHaarMeasure := (sLocalNormOneQuotientMeasure_normProduct (F := K) (S := S₅)).1
  let : SFinite positiveRealHaar := by unfold positiveRealHaar; infer_instance
  let p := Units.map (adeleProjection K S₅).toMonoidHom
  have hp : Continuous p := (continuous_fst.prodMk (continuous_pi fun v : S₅ ↦
    (RestrictedProduct.continuous_eval v.val).comp continuous_snd)).units_map _
  let τ : ℝ≥0ˣ →ₜ* (SAdeleRing K S₅)ˣ :=
    ⟨p.comp (canonicalIdeleNormSection K), hp.comp (canonicalIdeleNormSection_continuous K)⟩
  have hτ : Function.RightInverse τ (sIdeleNorm K S₅) :=
    sIdeleNorm_project_canonicalSection K S₅
  let P (u : (normG).ker × ℝ≥0ˣ) : G₅ := u.1.val * QuotientGroup.mk (τ u.2)
  have hP : Continuous P :=
    (continuous_subtype_val.comp continuous_fst).mul
      (QuotientGroup.continuous_mk.comp (τ.continuous.comp continuous_snd))
  have hμ : (μ.prod positiveRealHaar).map P = μ₅ :=
    (sLocalNormOneQuotientMeasure_normProduct (F := K) (S := S₅)).2 τ hτ
  have hlog : Continuous (fun x : G₅ ↦ logNorm(x)) :=
    (NNReal.continuous_coe.comp (Units.continuous_val.comp (mG).continuous)).log
      (fun x ↦ (NNReal.coe_pos.mpr (Units.zero_lt (mG x))).ne')
  have heval (u : (normG).ker × ℝ≥0ˣ) : logNorm(P u) = Real.log (u.2.val : ℝ) := by
    change Real.log ((normG (u.1.val * QuotientGroup.mk (τ u.2))).val : ℝ) = _
    rw [map_mul, u.1.property, one_mul, sIdeleQuotientNorm_mk, hτ]
  have hmeas : AEStronglyMeasurable (fun x : G₅ ↦ F (logNorm(x)))
      ((μ.prod positiveRealHaar).map P) := (hF.comp hlog).aestronglyMeasurable
  rw [← hμ, integral_map hP.measurable.aemeasurable hmeas]
  simp_rw [heval]
  have hsplit := integral_prod_smul (μ := μ) (ν := positiveRealHaar)
    (fun _ : (normG).ker ↦ (1 : ℝ)) (fun t : ℝ≥0ˣ ↦ F (Real.log (t.val : ℝ)))
  simp only [one_smul, integral_const, smul_eq_mul, mul_one] at hsplit
  rw [hsplit]
  let e : ℝ ≃ₜ ℝ≥0ˣ := Real.expOrderIso.toHomeomorph.trans (Nonneg.unitsHomeomorphPos ℝ).symm
  have hval (t : ℝ) : (e t).val.val = Real.exp t := rfl
  have hmap : positiveRealHaar = volume.map e := by
    unfold positiveRealHaar
    congr 1
    funext t
    exact Units.ext (NNReal.eq ((Real.coe_toNNReal _ (Real.exp_pos t).le).trans (hval t).symm))
  rw [hmap, e.measurableEmbedding.integral_map]
  congr 1
  exact integral_congr_ae (.of_forall fun t ↦
    congrArg F ((congrArg Real.log (hval t)).trans (Real.log_exp t)))

private theorem gaussianFive_integral_cutoff (b₀ : cutoff) (F : AddCircle ℓ → ℂ)
    (hF : Continuous F) :
    (∫ t : ℝ, (b₀.val t : ℂ) * F t) = ∫ t in (0 : ℝ)..ℓ, F (t : AddCircle ℓ) := by
  let f (t : ℝ) : ℂ := (b₀.val t : ℂ) * F t
  have hf : Continuous f :=
    (Complex.continuous_ofReal.comp b₀.property.1.continuous).mul
      (hF.comp (AddCircle.continuous_mk' ℓ))
  have hsupp : HasCompactSupport f :=
    (b₀.property.2.1.comp_left Complex.ofReal_zero).mul_right
  have hint : Integrable f := hf.integrable_of_hasCompactSupport hsupp
  let e : ℤ ≃ AddSubgroup.zmultiples ℓ :=
    Equiv.ofInjective (fun k : ℤ ↦ k • ℓ) (zsmul_left_strictMono gaussianFive_log_pos).injective
  let J := Ioc (0 : ℝ) ℓ
  let g (k : ℤ) (t : ℝ) := f (t + k * ℓ)
  have hg (k : ℤ) : Integrable (g k) (volume.restrict J) :=
    (hint.comp_add_right (k * ℓ)).integrableOn
  -- Only finitely many translates meet the support on this entire interval.
  let C := (fun p : ℝ × ℝ ↦ p.1 - p.2) '' (tsupport b₀.val ×ˢ Icc 0 ℓ)
  have hC : IsCompact C := (b₀.property.2.1.prod isCompact_Icc).image
    (continuous_fst.sub continuous_snd)
  have hfin : ((fun k : ℤ ↦ k * ℓ) ⁻¹' C).Finite :=
    (Int.isClosedEmbedding_coe_real.isProperMap.isCompact_preimage
      ((Homeomorph.mulRight₀ ℓ gaussianFive_log_pos.ne').isProperMap.isCompact_preimage hC)).finite_of_discrete
  let A := hfin.toFinset
  have hz {k : ℤ} (hk : k ∉ A) {t : ℝ} (ht : t ∈ J) : g k t = 0 := by
    have hbt : t + k * ℓ ∉ tsupport b₀.val := by
      intro hbt
      apply hk
      apply hfin.mem_toFinset.mpr
      exact ⟨(t + k * ℓ, t), ⟨hbt, ht.1.le, ht.2⟩, add_sub_cancel_left t _⟩
    simp [g, f, image_eq_zero_of_notMem_tsupport hbt]
  have hsum (t : ℝ) : HasSum (fun k : ℤ ↦ g k t) (F t) := by
    have hs := (Complex.ofRealCLM.hasSum (gaussianFive_cutoff_hasSum b₀ t)).mul_right
      (F (t : AddCircle ℓ))
    simpa only [g, f, gaussianFive_circle_shift, Complex.ofRealCLM_apply, Complex.ofReal_one,
      one_mul] using hs
  have hfund := (isAddFundamentalDomain_Ioc gaussianFive_log_pos 0).integral_eq_tsum'' f hint
  have hreindex :
      (∑' k : AddSubgroup.zmultiples ℓ, ∫ t in Ioc 0 (0 + ℓ), f (k +ᵥ t)) =
        ∑' k : ℤ, ∫ t in J, g k t := by
    rw [← e.tsum_eq]
    simp only [zero_add, J, g]
    refine tsum_congr fun k ↦ ?_
    congr 1
    funext t
    change f (k • ℓ + t) = f (t + k * ℓ)
    rw [zsmul_eq_mul, add_comm]
  change (∫ t : ℝ, f t) = _
  rw [hfund, hreindex, tsum_eq_sum (s := A) (fun k hk ↦ ?_),
    ← integral_finsetSum _ (fun k _ ↦ hg k), intervalIntegral.integral_of_le gaussianFive_log_pos.le]
  · refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    exact (tsum_eq_sum (s := A) (fun k hk ↦ hz hk ht)).symm.trans (hsum t).tsum_eq
  · exact setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ hz hk ht

/-- Paper: Example 8.3.1.8, p. 451. Each sampled lift transform is the Fourier
coefficient of the corresponding cyclic test at the conjugate character. In log
coordinates that character has Fourier index minus m. -/
theorem gaussianFiveLiftMellin_fourierCoeff (b₀ : cutoff) (φ₀ : circleTest) (m : ℤ) :
    gaussianFiveLiftMellin b₀ φ₀ (sc(m)) =
      fourierCoeffOn (show (0 : ℝ) < ℓ from Real.log_pos (by norm_num))
        (fun t ↦ φ₀ (Multiplicative.ofAdd (t : AddCircle ℓ))) (-m) := by
  let F (t : AddCircle ℓ) : ℂ := fourier m t * φ₀ (Multiplicative.ofAdd t)
  have hF : Continuous F :=
    (fourier m).continuous.mul ((schwartzBruhat_continuous φ₀).comp continuous_ofAdd)
  have hchar (x : G₅) : chart (sc(m)) x = fourier m (logNorm(x) : AddCircle ℓ) := by
    have hpos : 0 < ((mG x).val : ℝ) := NNReal.coe_pos.mpr (Units.zero_lt (mG x))
    rw [gaussianFive_chart_apply, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne'),
      ← Complex.ofReal_log hpos.le, fourier_coe_apply]
    congr 1
    change (logNorm(x) : ℂ) * (2 * Real.pi * Complex.I * m / ℓ) = _
    ring
  let A : ℂ := ((mass * ℓ : ℝ) : ℂ)⁻¹
  let f (t : ℝ) := A * ((b₀.val t : ℂ) * F (t : AddCircle ℓ))
  have hf : Continuous f :=
    ((Complex.continuous_ofReal.comp b₀.property.1.continuous).mul
      (hF.comp (AddCircle.continuous_mk' ℓ))).const_mul A
  have hEq : gaussianFiveLiftMellin b₀ φ₀ (sc(m)) = ∫ x : G₅, f (logNorm(x)) ∂μ₅ := by
    apply integral_congr_ae (.of_forall fun x ↦ ?_)
    rw [gaussianFiveCyclicLift_apply, hchar]
    change A * _ * _ * _ = A * (_ * (_ * _))
    rw [mul_assoc (A * _), mul_comm (φ₀ _)]
    exact mul_assoc A _ _
  have hmass : mass ≠ 0 := by
    let : MeasurableSpace (normG).ker := borel _
    let : BorelSpace (normG).ker := ⟨rfl⟩
    let : CompactSpace (normG).ker := isCompact_iff_compactSpace.mp (hmG).1.isCompact_ker
    exact measureReal_univ_ne_zero (μ := sLocalNormOneQuotientMeasure K S₅)
  rw [hEq, gaussianFive_radial_integral f hf]
  change mass • (∫ t : ℝ, A * ((b₀.val t : ℂ) * F (t : AddCircle ℓ))) = _
  rw [integral_const_mul, gaussianFive_integral_cutoff b₀ F hF, fourierCoeffOn_eq_integral]
  simp only [F, sub_zero, neg_neg, smul_eq_mul, Complex.real_smul]
  dsimp only [A]
  push_cast
  simp only [fourier_coe_apply, sub_zero]
  field_simp [Complex.ofReal_ne_zero.mpr hmass, Complex.ofReal_ne_zero.mpr gaussianFive_log_pos.ne']

/-- Paper: Example 8.3.1.8, p. 451. The first cyclic test is determined by all
values of the split representative on the progression. -/
theorem gaussianFiveSplit_first_unique (ψ : Fin 2 → circleTest)
    (h : ∀ m : ℤ, M(W) (sc(m)) = M(gaussianFiveSplitRep v πv b ψ) (sc(m))) :
    φ 0 = ψ 0 := by
  let : Fact (0 < ℓ) := ⟨gaussianFive_log_pos⟩
  let f : C(AddCircle ℓ, ℂ) := ⟨fun t ↦ φ 0 (Multiplicative.ofAdd t),
    (schwartzBruhat_continuous (φ 0)).comp continuous_ofAdd⟩
  let g : C(AddCircle ℓ, ℂ) := ⟨fun t ↦ ψ 0 (Multiplicative.ofAdd t),
    (schwartzBruhat_continuous (ψ 0)).comp continuous_ofAdd⟩
  have hOn (n : ℤ) : fourierCoeffOn gaussianFive_log_pos (fun t : ℝ ↦ f (t : AddCircle ℓ)) n =
      fourierCoeffOn gaussianFive_log_pos (fun t : ℝ ↦ g (t : AddCircle ℓ)) n := by
    have he := h (-n)
    rw [gaussianFiveSplit_value, gaussianFiveSplit_value, gaussianFiveLiftMellin_fourierCoeff,
      gaussianFiveLiftMellin_fourierCoeff, neg_neg] at he
    exact he
  have hcoeff (n : ℤ) : fourierCoeff f n = fourierCoeff g n := by
    simpa only [fourierCoeffOn_eq_integral, sub_zero, fourierCoeff_eq_intervalIntegral _ n 0,
      zero_add, fourier_coe_apply] using hOn n
  have hfg : f = g := by
    apply ContinuousMap.toLp_injective (𝕜 := ℂ) (p := 2) AddCircle.haarAddCircle
    apply fourierBasis.repr.injective
    apply lp.ext
    funext n
    rw [fourierBasis_repr, fourierBasis_repr, fourierCoeff_toLp, fourierCoeff_toLp]
    exact hcoeff n
  exact SchwartzBruhat.ext fun t ↦ DFunLike.congr_fun hfg t.toAdd

/-- Paper: Example 8.3.1.8, p. 451. Subtracting the derivative of the recovered
first lift from the derivative of the representative and dividing by log five
recovers the second Fourier coefficient. -/
theorem gaussianFiveSplit_recover_second (m : ℤ) :
    (deriv M(W) (sc(m)) - deriv B(0) (sc(m))) / ℓ = B(1) (sc(m)) := by
  have he := funext (gaussianFiveSplit_mellin v πv b φ)
  rw [he, deriv_fun_add]
  · rw [gaussianFiveSplit_second_derivative, add_sub_cancel_left,
      mul_comm (ℓ : ℂ), mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr gaussianFive_log_pos.ne')]
  · exact gaussianFive_mellin_differentiable (gaussianFiveCyclicLift (b 0) (φ 0)) _
  · exact (gaussianFive_euler_hasDerivAt (sc(m))).differentiableAt.mul
      (gaussianFive_mellin_differentiable (gaussianFiveCyclicLift (b 1) (φ 1)) _)

end Splitting

local notation "index₅" => SLocalOrbitalIndex (S := S₅) (sLocalPrimaryPlaces S₅ five) 1
local notation "class₅" => (LinearMap.ker (sLocalHomogeneousAdelicTheta K S₅ 1)).mkQL
local notation "reflected(" f ")" =>
  (fun s : ℂ ↦ sLocalIdelicZFunction (sAdeleSchwartzFourier f) (chart (1 - s)))

local notation "twist₅" => quasiCharacterNormTwist (G := G₅) normG
  (isProperMap_sIdeleQuotientNorm K S₅).continuous
local notation "dual₅" => dualQuasiCharacter (G := G₅) normG
  (isProperMap_sIdeleQuotientNorm K S₅).continuous

private theorem gaussianFive_twist_chart (a z : ℂ) :
    twist₅ (chart a) z = chart (z + a) := by
  ext1 x
  let N : ℂ := (((normG x : NNReal) : ℝ) : ℂ)
  have hN : N ≠ 0 := Complex.ofReal_ne_zero.mpr (NNReal.coe_ne_zero.mpr (normG x).ne_zero)
  change (1 : ℂ) * N ^ a * N ^ z = 1 * N ^ (z + a)
  simp only [one_mul]
  rw [add_comm z a, Complex.cpow_add _ _ hN]

private theorem gaussianFive_dual_chart (z : ℂ) : dual₅ (chart z) = chart (1 - z) := by
  ext1 x
  let N : ℂ := (((normG x : NNReal) : ℝ) : ℂ)
  have hN : N ≠ 0 := Complex.ofReal_ne_zero.mpr (NNReal.coe_ne_zero.mpr (normG x).ne_zero)
  change N * chart z x⁻¹ = 1 * N ^ (1 - z)
  rw [map_inv]
  change N * (1 * N ^ z)⁻¹ = 1 * N ^ (1 - z)
  simp only [one_mul]
  rw [Complex.cpow_sub _ _ hN, Complex.cpow_one, div_eq_mul_inv]

private theorem gaussianFive_fourierJet_apply (j : index₅) (a : ℂ)
    (hj : j.val.1 = chart a) (f : SchwartzBruhat (Multiplicative (SAdeleRing K S₅))) :
    sLocalOrbitalFourierJet j (class₅ f) =
      iteratedDeriv j.val.2 (fun z ↦ reflected(f) (z + a)) 0 := by
  refine (sLocalOrbitalFourierJet_mk j f).trans ?_
  apply congrArg (fun ψ : ℂ → ℂ ↦ iteratedDeriv j.val.2 ψ 0)
  funext z
  change sLocalIdelicZFunction (sAdeleSchwartzFourier f) (dual₅ (twist₅ j.val.1 z)) = _
  rw [hj, gaussianFive_twist_chart, gaussianFive_dual_chart]

/-- Paper: Example 8.3.1.8, p. 451. The order-zero orbital Fourier functional
at each shared ordinate evaluates the reflected Mellin transform there. -/
theorem gaussianFive_fourierJet_value (m : ℤ) :
    ∃ j : index₅, j.val = (chart (gaussianFiveOrdinate m), 0) ∧
      ∀ f, sLocalOrbitalFourierJet j (class₅ f) = reflected(f) (gaussianFiveOrdinate m) := by
  have hidx : ∃ j : index₅, j.val = (chart (gaussianFiveOrdinate m), 0) :=
    (gaussianFive_fourierIndices m 0).mpr (Or.inl rfl)
  let j : index₅ := hidx.choose
  have hj : j.val = (chart (gaussianFiveOrdinate m), 0) := hidx.choose_spec
  refine ⟨j, hj, fun f ↦ ?_⟩
  have horder : j.val.2 = 0 := congrArg Prod.snd hj
  simpa only [horder, iteratedDeriv_zero, zero_add] using
    gaussianFive_fourierJet_apply j (gaussianFiveOrdinate m) (congrArg Prod.fst hj) f

/-- Paper: Example 8.3.1.8, p. 451. The order-one orbital Fourier functional
at the same ordinate evaluates the first derivative of the reflected Mellin transform. -/
theorem gaussianFive_fourierJet_derivative (m : ℤ) :
    ∃ j : index₅, j.val = (chart (gaussianFiveOrdinate m), 1) ∧
      ∀ f, sLocalOrbitalFourierJet j (class₅ f) = deriv reflected(f) (gaussianFiveOrdinate m) := by
  have hindex : ∃ j : index₅, j.val = (chart (gaussianFiveOrdinate m), 1) :=
    (gaussianFive_fourierIndices m 1).mpr (Or.inr rfl)
  let j := hindex.choose
  have hj : j.val = (chart (gaussianFiveOrdinate m), 1) := hindex.choose_spec
  refine ⟨j, hj, fun f ↦ ?_⟩
  have hcenter := congrArg Prod.fst hj
  have horder := congrArg Prod.snd hj
  rw [sLocalOrbitalFourierJet_mk]
  change iteratedDeriv j.val.2
    (fun z ↦ sLocalIdelicZFunction (sAdeleSchwartzFourier f) (dual₅ (twist₅ j.val.1 z))) 0 = _
  simp only [horder, hcenter, iteratedDeriv_one, gaussianFive_twist_chart, gaussianFive_dual_chart]
  simpa only [zero_add] using deriv_comp_add_const reflected(f) (gaussianFiveOrdinate m) 0

section PolarJet

local notation "testSpace" => SchwartzBruhat (Multiplicative (SAdeleRing K S₅))

private theorem eq_neg_one_of_neg_of_neg_one_le {n : WithTop ℤ}
    (hneg : n < 0) (hle : (-1 : WithTop ℤ) ≤ n) : n = -1 := by
  cases n using WithTop.recTopCoe with
  | top => exact (not_lt_of_ge le_top hneg).elim
  | coe n =>
    have h₀ : n < 0 := WithTop.coe_lt_coe.mp hneg
    have h₁ : -1 ≤ n := WithTop.coe_le_coe.mp hle
    exact congrArg (fun k : ℤ ↦ (k : WithTop ℤ)) (show n = -1 by omega)

/-- Paper: Example 8.3.2.4, p. 458. Each finite Euler factor has a simple pole at zero. -/
theorem gaussianFive_finite_order (v : S₅) :
    meromorphicOrderAt (fun s ↦ finiteLocalEulerFactor v.val (sLocalFiniteRestriction v (chart s))) 0 = -1 := by
  have hv : v ∈ sLocalFinitePolePlaces c₀ := by
    rw [(sLocalPolePlaces_one (F := K) (S := S₅)).2]
    exact Finset.mem_univ v
  exact eq_neg_one_of_neg_of_neg_one_le
    (Finset.mem_filter.mp (show v ∈ Finset.univ.filter _ from hv)).2
    (sLocalPrincipalPartCoeff_leading_formula_fin_factor c₀ v).2

/-- Paper: Example 8.3.2.4, p. 458. The complex Euler factor has a simple pole at zero. -/
theorem gaussianFive_complex_order (w : InfinitePlace K) :
    meromorphicOrderAt (fun s ↦ infiniteLocalEulerFactor w (sLocalInfiniteRestriction w (chart s))) 0 = -1 := by
  have hw : w ∈ sLocalArchPolePlaces c₀ := by
    rw [(sLocalPolePlaces_one (F := K) (S := S₅)).1]
    exact Finset.mem_univ w
  exact eq_neg_one_of_neg_of_neg_one_le
    (Finset.mem_filter.mp (show w ∈ Finset.univ.filter _ from hw)).2
    (sLocalPrincipalPartCoeff_leading_formula_arch_factor c₀ w).2

/-- Paper: Example 8.3.2.4, p. 458. The three local poles give total order three. -/
theorem gaussianFive_poleOrder_zero : sLocalRhoPoleOrder c₀ = 3 := by
  obtain ⟨ha, hf⟩ := sLocalPolePlaces_one (F := K) (S := S₅)
  rw [sLocalRhoPoleOrder_eq_card_polePlaces, ha, hf]
  simp only [Finset.card_univ, Fintype.card_coe, gaussianFivePlaces_archimedean_card,
    gaussianFivePlaces_card]

/-- Paper: Example 8.3.2.4, p. 458. Two of the three local poles belong to the primary part. -/
theorem gaussianFive_primary_zero : sLocalPrimaryPoleMultiplicity five c₀ = 2 := by
  have hplaces : sLocalPrimaryPlaces S₅ five = S₅ := by
    ext v
    rw [mem_sLocalPrimaryPlaces]
    exact ⟨And.left, fun hv ↦ ⟨hv, (gaussianFivePlaces_mem v).mp hv⟩⟩
  rw [sLocalPrimaryPoleMultiplicity_one, hplaces, gaussianFivePlaces_card]

/-- Paper: Example 8.3.2.4, p. 458. Exactly the orders three and two occur in
the primary polar system at zero. This excludes the residue. -/
theorem gaussianFive_primary_orders (k : ℕ) :
    (∃ j : SLocalOrbitalIndex (S := S₅) (sLocalPrimaryPlaces S₅ five) 1,
      j.val.1 = c₀ ∧ sLocalRhoPoleOrder c₀ - j.val.2 = k) ↔ k = 3 ∨ k = 2 := by
  rw [gaussianFive_poleOrder_zero]
  constructor
  · rintro ⟨j, hc, hk⟩
    have hj : j.val.2 < sLocalPrimaryPoleMultiplicity five j.val.1 := j.property.2
    rw [hc, gaussianFive_primary_zero] at hj
    omega
  · intro hk
    have hr : 3 - k < (sLocalPrimaryPlaces S₅ five).card := by
      rw [← sLocalPrimaryPoleMultiplicity_one (S := S₅), gaussianFive_primary_zero]
      omega
    have hindex : ∃ j : index₅, j.val = (c₀, 3 - k) :=
      (sLocalOrbitalIndex_one_iff (sLocalPrimaryPlaces_subset S₅ five) (3 - k)).mpr hr
    let j := hindex.choose
    have hj := hindex.choose_spec
    refine ⟨j, congrArg Prod.fst hj, ?_⟩
    rw [show j.val.2 = 3 - k from congrArg Prod.snd hj]
    omega

/-- Paper: Example 8.3.2.4, p. 458. H is the reflected Mellin transform of the
Fourier test in the norm coordinate of the trivial character. -/
def gaussianFiveReflectedMellin (f : testSpace) (s : ℂ) : ℂ :=
  sLocalIdelicZFunction (sAdeleSchwartzFourier f)
    (dualQuasiCharacter (G := G₅) normG (isProperMap_sIdeleQuotientNorm K S₅).continuous (chart s))

local notation "χ₀" => (1 : PontryaginDual G₅)
local notation "circleToComplex" => (⟨Circle.coeHom, continuous_subtype_val⟩ : Circle →ₜ* ℂ)

private theorem gaussianFive_circle_one : (circleToComplex).comp χ₀ = c₀ := by
  ext1 x
  exact map_one Circle.coeHom

/-- Paper: Example 8.3.2.4, p. 458. The first two entries of the Fourier jet
give the expansion of H up to a remainder of order two. -/
theorem gaussianFiveReflectedMellin_taylor (f : testSpace) :
    let H := gaussianFiveReflectedMellin f
    (fun s ↦ H s - (H 0 + deriv H 0 * s)) =O[𝓝 0] (fun s : ℂ ↦ s ^ 2) := by
  intro H
  let g := sAdeleSchwartzFourier f
  let Z : ℂ → ℂ := fun s ↦ sLocalIdelicZFunction g (chart s)
  have hZ : AnalyticOnNhd ℂ Z {s : ℂ | 0 < s.re} := by
    have h := sLocalIdelicZetaIntegral_analyticOn g χ₀
    rw [gaussianFive_circle_one] at h
    refine h.congr (isOpen_lt continuous_const Complex.continuous_re) fun s hs ↦ ?_
    exact (sLocalIdelicZFunction_eq_integral g ⟨χ₀, s, hs,
      congrArg (fun c ↦ twist₅ c s) gaussianFive_circle_one.symm⟩).symm
  have hH : AnalyticAt ℂ H 0 := by
    have he : H = Z ∘ (fun s : ℂ ↦ 1 - s) :=
      funext fun s ↦ congrArg (sLocalIdelicZFunction g) (gaussianFive_dual_chart s)
    rw [he]
    exact (hZ 1 (by simp)).comp_of_eq (analyticAt_const.sub analyticAt_id) (sub_zero 1)
  obtain ⟨p, hp⟩ := hH
  have hlinear (s : ℂ) : p 1 (fun _ ↦ s) = deriv H 0 * s := by
    rw [← fderiv_eq_deriv_mul, hp.fderiv_eq, continuousMultilinearCurryFin1_apply]
    refine congrArg (p 1) ?_
    funext i
    rw [Subsingleton.elim i (Fin.last 0), Fin.snoc_last]
  have hsum (s : ℂ) : p.partialSum 2 s = H 0 + deriv H 0 * s := by
    rw [FormalMultilinearSeries.partialSum, Finset.sum_range_succ, Finset.sum_range_one,
      hp.coeff_zero, hlinear]
  rw [← isBigO_norm_right]
  simpa only [zero_add, hsum, norm_pow] using hp.isBigO_sub_partialSum_pow 2

/-- Paper: Example 8.3.2.4, p. 458. The coefficient b of degree minus k is
the residue of the correcting factor multiplied by the power of degree k minus one. -/
def gaussianFiveRhoCoeff (k : ℕ) : ℂ :=
  complexResidue (fun s : ℂ ↦ sLocalRhoFactor (chart s) * s ^ ((k : ℤ) - 1)) 0

/-- Paper: Example 8.3.2.4, p. 458. The leading coefficient is nonzero and can
serve as the denominator in the projection formulas. -/
theorem gaussianFiveRhoCoeff_three_ne_zero : gaussianFiveRhoCoeff 3 ≠ 0 := by
  let R : ℂ → ℂ := fun s ↦ sLocalRhoFactor (chart s)
  have hR : MeromorphicAt R 0 := by
    have h := sLocalRhoFactor_meromorphic χ₀
    rw [gaussianFive_circle_one] at h
    exact h 0
  have hmin : min 0 (meromorphicOrderAt R 0) = (-3 : WithTop ℤ) := by
    have h := sLocalIdelicOrderBound_eq_neg_poleOrder c₀
    rw [gaussianFive_poleOrder_zero] at h
    exact h
  have hneg : meromorphicOrderAt R 0 < 0 := by
    have h : min 0 (meromorphicOrderAt R 0) < 0 := by rw [hmin]; decide
    exact (min_lt_iff.mp h).resolve_left (lt_irrefl 0)
  have hord : meromorphicOrderAt R 0 = (-3 : WithTop ℤ) :=
    (min_eq_right hneg.le).symm.trans hmin
  obtain ⟨A, hA, hA₀, hrep⟩ := (meromorphicOrderAt_eq_int_iff (n := -3) hR).mp hord
  have he : (fun z : ℂ ↦ R z * z ^ ((3 : ℤ) - 1)) =ᶠ[𝓝[≠] (0 : ℂ)]
      (fun z ↦ A z / (z - 0)) := by
    filter_upwards [hrep, self_mem_nhdsWithin] with z hz hne
    have hz₀ : z ≠ 0 := hne
    rw [hz, sub_zero, smul_eq_mul, mul_right_comm, ← zpow_add₀ hz₀]
    rw [show (-3 : ℤ) + (3 - 1) = -1 by decide, zpow_neg_one, div_eq_mul_inv, mul_comm]
  change complexResidue (fun z : ℂ ↦ R z * z ^ ((3 : ℤ) - 1)) 0 ≠ 0
  rw [mem_sLocalThetaPoleBound_iff_residue_congr he, complexResidue_div_sub hA]
  exact hA₀

local notation "b₃" => gaussianFiveRhoCoeff 3
local notation "b₂" => gaussianFiveRhoCoeff 2
local notation "β" => b₂ / b₃

/-- Paper: Example 8.3.2.4, p. 458. The leading Laurent coefficient is the
leading coefficient of the correcting factor times the value of H. -/
theorem gaussianFive_coeff_neg_three (f : testSpace) :
    sLocalPrincipalPartCoeff c₀ 3 f = b₃ * gaussianFiveReflectedMellin f 0 := by
  have h := sLocalPrincipalPartCoeff_lower_formula c₀ f 3
    (by rw [gaussianFive_poleOrder_zero]; decide) (by rw [gaussianFive_poleOrder_zero])
  rw [gaussianFive_poleOrder_zero] at h
  norm_num [Finset.sum_range_one, gaussianFiveRhoCoeff, gaussianFiveReflectedMellin,
    iteratedDeriv_zero] at h ⊢
  exact h

/-- Paper: Example 8.3.2.4, p. 458. The next Laurent coefficient uses the
value and first derivative of H. -/
theorem gaussianFive_coeff_neg_two (f : testSpace) :
    let H := gaussianFiveReflectedMellin f
    sLocalPrincipalPartCoeff c₀ 2 f = b₂ * H 0 + b₃ * deriv H 0 := by
  have h := sLocalPrincipalPartCoeff_lower_formula c₀ f 2
    (by rw [gaussianFive_poleOrder_zero]; decide) (by rw [gaussianFive_poleOrder_zero]; decide)
  rw [gaussianFive_poleOrder_zero] at h
  norm_num [Finset.sum_range_succ, gaussianFiveRhoCoeff, gaussianFiveReflectedMellin,
    iteratedDeriv_zero, iteratedDeriv_one] at h ⊢
  exact h.trans (add_comm _ _)

local notation "B₀" => (!![b₃, 0; b₂, b₃] : Matrix (Fin 2) (Fin 2) ℂ)

/-- Paper: Example 8.3.2.4, p. 458. On the Fourier jet the j-th projection
changes to the two primary Laurent coordinates, retains only coordinate j,
and changes back to the Fourier coordinates. -/
def gaussianFivePolarProjection (j : Fin 2) (x : Fin 2 → ℂ) : Fin 2 → ℂ :=
  B₀⁻¹ *ᵥ Pi.single j ((B₀ *ᵥ x) j)

private theorem gaussianFive_matrix_isUnit_det : IsUnit (Matrix.det B₀) := by
  rw [Matrix.det_fin_two_of, zero_mul, sub_zero, isUnit_iff_ne_zero]
  exact mul_ne_zero gaussianFiveRhoCoeff_three_ne_zero gaussianFiveRhoCoeff_three_ne_zero

private theorem gaussianFivePolarProjection_polar (j : Fin 2) (x : Fin 2 → ℂ) :
    B₀ *ᵥ gaussianFivePolarProjection j x = Pi.single j ((B₀ *ᵥ x) j) := by
  change B₀ *ᵥ (B₀⁻¹ *ᵥ Pi.single j ((B₀ *ᵥ x) j)) = _
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ gaussianFive_matrix_isUnit_det,
    Matrix.one_mulVec]

/-- Paper: Example 8.3.2.4, p. 458. The first projection preserves the leading
Laurent coordinate and kills the next one. -/
theorem gaussianFivePolarProjection_first_polar (x : Fin 2 → ℂ) :
    B₀ *ᵥ gaussianFivePolarProjection 0 x = ![(B₀ *ᵥ x) 0, 0] := by
  rw [gaussianFivePolarProjection_polar]
  funext i
  fin_cases i <;> simp

/-- Paper: Example 8.3.2.4, p. 458. The second projection kills the leading
Laurent coordinate and preserves the next one. -/
theorem gaussianFivePolarProjection_second_polar (x : Fin 2 → ℂ) :
    B₀ *ᵥ gaussianFivePolarProjection 1 x = ![0, (B₀ *ᵥ x) 1] := by
  rw [gaussianFivePolarProjection_polar]
  funext i
  fin_cases i <;> simp

private theorem gaussianFive_matrix_mulVec (x₀ x₁ : ℂ) :
    B₀ *ᵥ ![x₀, x₁] = ![b₃ * x₀, b₂ * x₀ + b₃ * x₁] := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Paper: Example 8.3.2.4, p. 458. In the first projection the value is x₀
and the derivative is minus beta times x₀. -/
theorem gaussianFivePolarProjection_first (x₀ x₁ : ℂ) :
    gaussianFivePolarProjection 0 ![x₀, x₁] = ![x₀, -(β) * x₀] := by
  apply Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr
    gaussianFive_matrix_isUnit_det)
  rw [gaussianFivePolarProjection_polar, gaussianFive_matrix_mulVec, gaussianFive_matrix_mulVec]
  have h : b₂ * x₀ + b₃ * (-(β) * x₀) = 0 := by
    field_simp [gaussianFiveRhoCoeff_three_ne_zero]
    ring
  rw [h]
  ext i
  fin_cases i
  · exact Pi.single_eq_same 0 _
  · exact Pi.single_eq_of_ne (show (1 : Fin 2) ≠ 0 by decide) _

/-- Paper: Example 8.3.2.4, p. 458. In the second projection the value is zero
and the derivative is x₁ plus beta times x₀. -/
theorem gaussianFivePolarProjection_second (x₀ x₁ : ℂ) :
    gaussianFivePolarProjection 1 ![x₀, x₁] = ![0, x₁ + (β) * x₀] := by
  apply Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr
    gaussianFive_matrix_isUnit_det)
  rw [gaussianFivePolarProjection_polar, gaussianFive_matrix_mulVec, gaussianFive_matrix_mulVec]
  simp only [mul_zero, zero_add]
  have h : b₃ * (x₁ + β * x₀) = b₂ * x₀ + b₃ * x₁ := by
    field_simp [gaussianFiveRhoCoeff_three_ne_zero]
    ring
  rw [h]
  ext i
  fin_cases i
  · exact Pi.single_eq_of_ne (show (0 : Fin 2) ≠ 1 by decide) _
  · exact Pi.single_eq_same 1 _

/-- Paper: Example 8.3.2.4, p. 458. Summing the projections recovers both Fourier coordinates. -/
theorem gaussianFivePolarProjection_sum (x : Fin 2 → ℂ) :
    gaussianFivePolarProjection 0 x + gaussianFivePolarProjection 1 x = x := by
  have hx : x = ![x 0, x 1] := by
    ext i
    fin_cases i <;> rfl
  conv => lhs; rw [hx]
  rw [gaussianFivePolarProjection_first, gaussianFivePolarProjection_second]
  ext i
  fin_cases i
  · change x 0 + 0 = x 0
    exact add_zero _
  · change -(β) * x 0 + (x 1 + β * x 0) = x 1
    ring

/-- Paper: Example 8.3.2.4, p. 458. The residue also uses the second derivative,
with coefficient one half of the nonzero leading coefficient. -/
theorem gaussianFive_coeff_neg_one (f : testSpace) :
    let H := gaussianFiveReflectedMellin f
    sLocalPrincipalPartCoeff c₀ 1 f =
      gaussianFiveRhoCoeff 1 * H 0 + b₂ * deriv H 0 + b₃ * iteratedDeriv 2 H 0 / 2 := by
  have hpos : 0 < sLocalRhoPoleOrder c₀ := by rw [gaussianFive_poleOrder_zero]; decide
  have hle : 1 ≤ sLocalRhoPoleOrder c₀ := by rw [gaussianFive_poleOrder_zero]; decide
  have h := sLocalPrincipalPartCoeff_lower_formula c₀ f 1 hpos hle
  dsimp only at h ⊢
  simp only [gaussianFive_poleOrder_zero] at h
  norm_num [Finset.sum_range_succ, iteratedDeriv_zero, iteratedDeriv_one] at h
  rw [h]
  delta gaussianFiveRhoCoeff gaussianFiveReflectedMellin
  norm_num
  ring

end PolarJet
end GaussianPlaces

section RealInterpolation

local notation "g" => ((SchwartzMap.gaussian (E := ℝ) Real.pi Real.pi_pos).postcompCLM Complex.ofRealCLM)
local notation "g₂" => (SchwartzMap.smulLeftCLM ℂ (fun x : ℝ ↦ (x : ℂ) ^ 2) g)
local notation "πℂ" => (Real.pi : ℂ)
local notation "Gℝ" => Complex.Gammaℝ
local notation "S∞" => (∅ : Finset (HeightOneSpectrum (𝓞 ℚ)))
local notation "chart" => quasiCharacterNormTwist (G := SIdeleQuotient ℚ S∞) (sIdeleQuotientNorm ℚ S∞)
  (isProperMap_sIdeleQuotientNorm ℚ S∞).continuous (1 : QuasiCharacter (SIdeleQuotient ℚ S∞))

local notation "Jℚ" => SIdeleQuotient ℚ S∞
local notation "mℚ" => sIdeleQuotientNorm ℚ S∞
local notation "twistℚ" => quasiCharacterNormTwist mℚ
  (isProperMap_sIdeleQuotientNorm ℚ S∞).continuous

private theorem ratGaussian_trivial_component (c : QuasiCharacter Jℚ) :
    normOneRestriction mℚ c = 1 ↔ ∃ s : ℂ, chart s = c := by
  constructor
  · intro hc
    let σ := sIdeleQuotientNormSection ℚ S∞
    have hσ := sIdeleQuotientNormSection_rightInverse ℚ S∞
    obtain ⟨s, hs, -⟩ := existsUnique_complexPower (c.comp σ)
    refine ⟨s, ContinuousMonoidHom.ext fun x ↦ ?_⟩
    let t := mℚ x
    have hk : x / σ t ∈ (mℚ).ker := by
      rw [MonoidHom.mem_ker, map_div, hσ t]
      exact div_self' t
    have h := DFunLike.congr_fun hc ⟨x / σ t, hk⟩
    change c (x / σ t) = 1 at h
    have hn : c (σ t) ≠ 0 := ((Group.isUnit _).map c.toMonoidHom).ne_zero
    rw [map_div, div_eq_one_iff_eq hn] at h
    change (1 : ℂ) * ((t.val : ℝ) : ℂ) ^ s = c x
    rw [one_mul, h]
    exact (hs t).symm
  · rintro ⟨s, rfl⟩
    ext1 x
    change (1 : ℂ) * (((mℚ x.val).val : ℝ) : ℂ) ^ s = 1
    rw [x.property]
    simp

private theorem ratGaussian_twist_chart (s z : ℂ) : twistℚ (chart s) z = chart (z + s) := by
  ext1 x
  let N : ℂ := (((mℚ x).val : ℝ) : ℂ)
  change (1 : ℂ) * N ^ s * N ^ z = 1 * N ^ (z + s)
  rw [add_comm z s, Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr
    (NNReal.coe_ne_zero.mpr (mℚ x).ne_zero)), mul_assoc]

private theorem ratGaussian_encard_right_poles (w : InfinitePlace ℚ) (n : ℕ) :
    ({t : ℝ | 0 < t ∧ w ∈ sLocalArchPolePlaces
      (twistℚ (chart (-(2 * (n : ℂ)))) (t : ℂ))} : Set ℝ).encard = n := by
  let offset (k : ℕ) : ℝ := 2 * ((n : ℝ) - (k : ℝ))
  have heq : {t : ℝ | 0 < t ∧ w ∈ sLocalArchPolePlaces
      (twistℚ (chart (-(2 * (n : ℂ)))) (t : ℂ))} = offset '' {k : ℕ | k < n} := by
    ext t
    change (0 < t ∧ w ∈ sLocalArchPolePlaces
      (twistℚ (chart (-(2 * (n : ℂ)))) (t : ℂ))) ↔ t ∈ offset '' {k : ℕ | k < n}
    rw [ratGaussian_twist_chart, mem_sLocalArchPolePlaces_rat_iff]
    constructor
    · rintro ⟨ht, k, hk⟩
      have hreal := congrArg Complex.re hk
      simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_re,
        Complex.re_ofNat, Complex.im_ofNat, Complex.natCast_re, Complex.natCast_im] at hreal
      have he : t = offset k := by dsimp [offset]; linarith
      have hlt : (k : ℝ) < (n : ℝ) := by dsimp [offset] at he; linarith
      exact ⟨k, by exact_mod_cast hlt, he.symm⟩
    · rintro ⟨k, hk, rfl⟩
      have hlt : (k : ℝ) < (n : ℝ) := by exact_mod_cast (show k < n from hk)
      refine ⟨by dsimp [offset]; linarith, k, ?_⟩
      push_cast [offset]
      ring
  have hinj : Function.Injective offset := by
    intro i j h
    have h' : (i : ℝ) = (j : ℝ) := by dsimp [offset] at h; linarith
    exact_mod_cast h'
  rw [heq, hinj.encard_image, Set.Nat.encard_range]

/-- Paper: Example 8.3.3.2, p. 463. The depth-one real cutoff on the trivial
component selects just the two centers of exponent zero and minus two. -/
theorem ratGaussian_twoPoleStage :
    sLocalGammaPoleCutoff (F := ℚ) (S := S∞) 1 (fun _ ↦ 1) = {chart 0, chart (-2)} := by
  let w := Rat.infinitePlace
  have hbase : ((⟨Circle.coeHom, continuous_subtype_val⟩ : Circle →ₜ* ℂ).comp
      (1 : PontryaginDual (mℚ).ker)) = 1 := by
    ext1 x
    exact Circle.coe_one
  have hstage (c : QuasiCharacter Jℚ) :
      c ∈ sLocalGammaPoleCutoff (F := ℚ) (S := S∞) 1 (fun _ ↦ 1) ↔
        normOneRestriction mℚ c = 1 ∧
          w ∈ sLocalArchPolePlaces c ∧
          ({t : ℝ | 0 < t ∧ w ∈ sLocalArchPolePlaces (twistℚ c (t : ℂ))} : Set ℝ).encard ≤ 1 := by
    change normOneRestriction mℚ c = _ ∧ (∃ w' ∈ sLocalArchPolePlaces c, _) ↔ _
    rw [hbase]
    constructor
    · rintro ⟨hc, w', hw', hcard⟩
      have h : w' = w := Subsingleton.elim _ _
      subst w'
      exact ⟨hc, hw', hcard⟩
    · rintro ⟨hc, hw, hcard⟩
      exact ⟨hc, w, hw, hcard⟩
  ext c
  rw [hstage, ratGaussian_trivial_component]
  constructor
  · rintro ⟨⟨s, rfl⟩, hp, hcard⟩
    obtain ⟨n, rfl⟩ := (mem_sLocalArchPolePlaces_rat_iff S∞ w s).mp hp
    rw [ratGaussian_encard_right_poles w n] at hcard
    have hn : n ≤ 1 := by exact_mod_cast hcard
    interval_cases n <;> norm_num
  · have hmem (n : ℕ) (hn : n ≤ 1) :
        (∃ s : ℂ, chart s = chart (-(2 * (n : ℂ)))) ∧
          w ∈ sLocalArchPolePlaces (chart (-(2 * (n : ℂ)))) ∧
          ({t : ℝ | 0 < t ∧ w ∈ sLocalArchPolePlaces
            (twistℚ (chart (-(2 * (n : ℂ)))) (t : ℂ))} : Set ℝ).encard ≤ 1 := by
      refine ⟨⟨_, rfl⟩, (mem_sLocalArchPolePlaces_rat_iff S∞ w _).mpr ⟨n, rfl⟩, ?_⟩
      rw [ratGaussian_encard_right_poles]
      exact_mod_cast hn
    rw [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (rfl | rfl)
    · simpa using hmem 0 (by decide)
    · simpa only [Nat.cast_one, mul_one] using hmem 1 (by decide)

/-- Paper: Example 8.3.3.2, p. 463. The trivial-character real Mellin transform
of the standard Gaussian is pi to the minus half power times Gamma of the half argument. -/
theorem ratGaussian_realMellin (s : ℂ) :
    realArchimedeanMellin g 0 s = πℂ ^ (-s / 2) * Complex.Gamma (s / 2) := by
  change realArchimedeanMellin g 0 s = Gℝ s
  have hcont := realArchimedeanMellin_existsUnique g 0
  have hNF : MeromorphicNFOn Gℝ univ := by
    intro z _
    simpa only [Pi.inv_def, inv_inv] using
      (Complex.differentiable_Gammaℝ_inv.analyticAt z).meromorphicNFAt.inv
  apply congrFun (hcont.unique hcont.exists.choose_spec ⟨hNF, fun z hz ↦ ?_⟩) s
  refine ⟨(hcont.exists.choose_spec.2 z hz).1, ?_⟩
  change mellin (fun x : ℝ ↦ g x + (-1 : ℂ) ^ (0 : Fin 2).val * g (-x)) z = _
  let e (x : ℝ) : ℂ := Real.exp (-x)
  have hg (x : ℝ) : g x = Real.exp (-Real.pi * x ^ 2) := by
    rw [SchwartzMap.postcompCLM_apply, SchwartzMap.gaussian_apply, Complex.ofRealCLM_apply,
      Real.norm_eq_abs, sq_abs]
  have hprofile : (fun x : ℝ ↦ g x + (-1 : ℂ) ^ (0 : Fin 2).val * g (-x)) =
      fun x : ℝ ↦ (2 : ℂ) • e (Real.pi * x ^ (2 : ℝ)) := by
    funext x
    simp only [hg, Fin.val_zero, pow_zero, one_mul, neg_sq, e, Real.rpow_two, smul_eq_mul]
    rw [neg_mul, two_mul]
  have hΓ : Complex.Gamma (z / 2) = mellin e (z / 2) := by
    rw [Complex.Gamma_eq_integral (by simpa using hz)]
    simp only [Complex.GammaIntegral, mellin, e, smul_eq_mul, mul_comm]
  rw [hprofile, mellin_const_smul, mellin_comp_rpow (fun x ↦ e (Real.pi * x)) z 2,
    mellin_comp_mul_left e _ Real.pi_pos, Complex.Gammaℝ_def, hΓ]
  simp [Complex.real_smul, smul_eq_mul, neg_div]

/-- The circle residue depends on the germ on a punctured neighborhood. -/
private theorem ratGaussian_residue_congr {F H : ℂ → ℂ} {a : ℂ}
    (h : F =ᶠ[𝓝[≠] a] H) : complexResidue F a = complexResidue H a := by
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

/-- A simple-pole numerator on a punctured neighborhood determines the residue. -/
private theorem ratGaussian_residue_of_pole_germ {f A : ℂ → ℂ} {a : ℂ}
    (hA : AnalyticAt ℂ A a) (h : f =ᶠ[𝓝[≠] a] fun z ↦ A z / (z - a)) :
    complexResidue f a = A a := by
  rw [ratGaussian_residue_congr h, complexResidue_div_sub hA]

local notation "N₀" => (fun z : ℂ ↦ Complex.Gamma (z + 1))

private theorem ratGaussian_gamma_analyticAt_one : AnalyticAt ℂ Complex.Gamma 1 := by
  simpa only [Pi.inv_def, inv_inv] using
    (Complex.differentiable_one_div_Gamma.analyticAt 1).inv (by simp [Complex.Gamma_one])

private theorem ratGaussian_gamma_zero_germ :
    AnalyticAt ℂ N₀ 0 ∧ Complex.Gamma =ᶠ[𝓝[≠] 0] fun z ↦ N₀ z / (z - 0) := by
  refine ⟨ratGaussian_gamma_analyticAt_one.fun_comp_of_eq (by fun_prop) (by simp), ?_⟩
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [sub_zero, Complex.Gamma_add_one z hz, mul_comm, mul_div_cancel_right₀ _ hz]

/-- Paper: Example 8.3.3.2, p. 463. Gamma has residue one at zero. -/
theorem ratGaussian_gamma_residue_zero : complexResidue Complex.Gamma 0 = 1 := by
  simpa only [zero_add, Complex.Gamma_one] using
    ratGaussian_residue_of_pole_germ ratGaussian_gamma_zero_germ.1 ratGaussian_gamma_zero_germ.2

local notation "N₁" => (fun z : ℂ ↦ Complex.Gamma (z + 2) / z)

private theorem ratGaussian_gamma_neg_one_germ :
    AnalyticAt ℂ N₁ (-1) ∧ Complex.Gamma =ᶠ[𝓝[≠] (-1 : ℂ)] fun z ↦ N₁ z / (z - (-1)) := by
  have hA : AnalyticAt ℂ (fun z : ℂ ↦ Complex.Gamma (z + 2)) (-1) :=
    ratGaussian_gamma_analyticAt_one.fun_comp_of_eq
      (f := fun z : ℂ ↦ z + 2) (by fun_prop) (by norm_num)
  refine ⟨hA.div analyticAt_id (by norm_num), ?_⟩
  have hne : ∀ᶠ z : ℂ in 𝓝[≠] (-1 : ℂ), z ≠ 0 :=
    nhdsWithin_le_nhds (isOpen_ne.mem_nhds (by norm_num : (-1 : ℂ) ≠ 0))
  filter_upwards [self_mem_nhdsWithin, hne] with z hz hz₀
  have hz₁ : z + 1 ≠ 0 := by
    rwa [← sub_neg_eq_add, sub_ne_zero]
  rw [show z + 2 = (z + 1) + 1 by ring, Complex.Gamma_add_one (z + 1) hz₁,
    Complex.Gamma_add_one z hz₀, sub_neg_eq_add]
  field_simp

/-- Paper: Example 8.3.3.2, p. 463. Gamma has residue minus one at minus one. -/
theorem ratGaussian_gamma_residue_neg_one : complexResidue Complex.Gamma (-1) = -1 := by
  have h := ratGaussian_residue_of_pole_germ ratGaussian_gamma_neg_one_germ.1
    ratGaussian_gamma_neg_one_germ.2
  norm_num [Complex.Gamma_one] at h
  exact h

/-- Halving the argument doubles the simple-pole numerator at the new center.
An analytic weight contributes its value at that center. -/
private theorem ratGaussian_residue_div_two {f A W : ℂ → ℂ} {a : ℂ}
    (hA : AnalyticAt ℂ A a) (hW : AnalyticAt ℂ W (2 * a))
    (h : f =ᶠ[𝓝[≠] a] fun z ↦ A z / (z - a)) :
    complexResidue (fun z ↦ W z * f (z / 2)) (2 * a) = W (2 * a) * (2 * A a) := by
  have he : (2 * a) / 2 = a := by ring
  have hcomp : AnalyticAt ℂ (fun z ↦ A (z / 2)) (2 * a) :=
    hA.fun_comp_of_eq (by fun_prop) he
  have hs : Tendsto (fun z : ℂ ↦ z / 2) (𝓝[≠] (2 * a)) (𝓝[≠] a) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have ht : Tendsto (fun z : ℂ ↦ z / 2) (𝓝 (2 * a)) (𝓝 ((2 * a) / 2)) :=
        (continuous_id.div_const (2 : ℂ)).continuousAt
      rw [he] at ht
      exact ht.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz
      change z ≠ 2 * a at hz
      change z / 2 ≠ a
      intro hz'
      exact hz (by linear_combination 2 * hz')
  have hr : complexResidue (fun z ↦ W z * f (z / 2)) (2 * a) =
      W (2 * a) * (2 * A ((2 * a) / 2)) := by
    apply ratGaussian_residue_of_pole_germ (hW.mul (analyticAt_const.mul hcomp))
    filter_upwards [hs.eventually h] with z hz
    change W z * f (z / 2) = W z * (2 * A (z / 2)) / (z - 2 * a)
    rw [hz, show z / 2 - a = (z - 2 * a) / 2 by ring, div_div_eq_mul_div]
    ring
  simpa only [he] using hr

/-- Paper: Example 8.3.3.2, p. 463. Halving the argument doubles the Gamma residue at zero. -/
theorem ratGaussian_gamma_half_residue_zero :
    complexResidue (fun s : ℂ ↦ Complex.Gamma (s / 2)) 0 = 2 := by
  simpa only [mul_zero, one_mul, zero_add, Complex.Gamma_one, mul_one] using
    ratGaussian_residue_div_two (W := fun _ ↦ 1) ratGaussian_gamma_zero_germ.1
      analyticAt_const ratGaussian_gamma_zero_germ.2

/-- Paper: Example 8.3.3.2, p. 463. Halving the argument moves the pole at
minus one to minus two and doubles its residue. -/
theorem ratGaussian_gamma_half_residue_neg_two :
    complexResidue (fun s : ℂ ↦ Complex.Gamma (s / 2)) (-2) = -2 := by
  have h := ratGaussian_residue_div_two (W := fun _ ↦ 1) ratGaussian_gamma_neg_one_germ.1
    analyticAt_const ratGaussian_gamma_neg_one_germ.2
  norm_num [Complex.Gamma_one] at h
  exact h

/-- The Gamma recurrence exhibits the simple-pole form of the half-argument factor. -/
private theorem ratGaussian_halfGamma_simplePole (a : ℂ) (ha : a = 0 ∨ a = -2) :
    ∃ N : ℂ → ℂ, AnalyticAt ℂ N a ∧
      (fun s ↦ Complex.Gamma (s / 2)) =ᶠ[𝓝[≠] a] fun s ↦ N s / (s - a) := by
  have hΓ := ratGaussian_gamma_analyticAt_one
  rcases ha with rfl | rfl
  · refine ⟨fun s ↦ 2 * Complex.Gamma (s / 2 + 1), ?_, ?_⟩
    · exact analyticAt_const.mul (hΓ.comp_of_eq (by fun_prop) (by norm_num))
    · filter_upwards [self_mem_nhdsWithin] with s hs
      have hs' : s ≠ 0 := hs
      rw [Complex.Gamma_add_one _ (div_ne_zero hs' two_ne_zero), sub_zero]
      field_simp
  · refine ⟨fun s ↦ 4 * Complex.Gamma (s / 2 + 1 + 1) / s, ?_, ?_⟩
    · exact (analyticAt_const.mul (hΓ.comp_of_eq (by fun_prop) (by norm_num))).div
        analyticAt_id (by norm_num)
    · filter_upwards [self_mem_nhdsWithin,
        eventually_ne_nhdsWithin (show (-2 : ℂ) ≠ 0 by norm_num)] with s hs hs₀
      have hs' : s ≠ -2 := hs
      have hshift : s / 2 + 1 ≠ 0 := by
        intro h
        apply hs'
        linear_combination 2 * h
      rw [Complex.Gamma_add_one _ hshift, Complex.Gamma_add_one _ (div_ne_zero hs₀ two_ne_zero)]
      have hden : s - (-2 : ℂ) ≠ 0 := sub_ne_zero.mpr hs'
      field_simp
      ring

/-- Multiplication by an analytic function scales the residue at a simple pole. -/
private theorem ratGaussian_halfGamma_residue_mul {a : ℂ} (ha : a = 0 ∨ a = -2)
    {H : ℂ → ℂ} (hH : AnalyticAt ℂ H a) :
    complexResidue (fun s ↦ H s * Complex.Gamma (s / 2)) a =
      H a * complexResidue (fun s ↦ Complex.Gamma (s / 2)) a := by
  obtain ⟨N, hN, h⟩ := ratGaussian_halfGamma_simplePole a ha
  have hprod : (fun s ↦ H s * Complex.Gamma (s / 2)) =ᶠ[𝓝[≠] a]
      fun s ↦ (H s * N s) / (s - a) := by
    filter_upwards [h] with s hs
    change Complex.Gamma (s / 2) = N s / (s - a) at hs
    rw [hs, mul_div_assoc]
  have hHN : AnalyticAt ℂ (fun s ↦ H s * N s) a := hH.mul hN
  rw [ratGaussian_residue_congr hprod, complexResidue_div_sub hHN,
    ratGaussian_residue_congr h, complexResidue_div_sub hN]

/-- The pi power in the real Gamma factor is entire. -/
private theorem ratGaussian_piPow_analytic (a : ℂ) :
    AnalyticAt ℂ (fun s : ℂ ↦ πℂ ^ (-s / 2)) a :=
  ((differentiable_neg.div_const (2 : ℂ)).const_cpow
    (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))).analyticAt a

/-- Paper: Example 8.3.3.2, p. 463. The Gaussian transform has residue two at zero. -/
theorem ratGaussian_realMellin_residue_zero : complexResidue Gℝ 0 = 2 := by
  simp only [show Gℝ = _ from funext Complex.Gammaℝ_def,
    ratGaussian_halfGamma_residue_mul (Or.inl rfl) (ratGaussian_piPow_analytic 0),
    ratGaussian_gamma_half_residue_zero, neg_zero, zero_div, Complex.cpow_zero, one_mul]

/-- Paper: Example 8.3.3.2, p. 463. Its residue at minus two is minus two pi. -/
theorem ratGaussian_realMellin_residue_neg_two : complexResidue Gℝ (-2) = -2 * πℂ := by
  rw [show Gℝ = _ from funext Complex.Gammaℝ_def,
    ratGaussian_halfGamma_residue_mul (Or.inr rfl) (ratGaussian_piPow_analytic (-2)),
    ratGaussian_gamma_half_residue_neg_two, show -(-2 : ℂ) / 2 = 1 by norm_num,
    Complex.cpow_one, mul_comm]

/-- The two residues of the real Gamma factor scale by the analytic multiplier. -/
private theorem ratGaussian_realMellin_residue_mul {a : ℂ} (ha : a = 0 ∨ a = -2)
    {H : ℂ → ℂ} (hH : AnalyticAt ℂ H a) :
    complexResidue (fun s ↦ H s * Gℝ s) a = H a * complexResidue Gℝ a := by
  have hprod : AnalyticAt ℂ (fun s ↦ H s * πℂ ^ (-s / 2)) a :=
    hH.mul (ratGaussian_piPow_analytic a)
  simp only [show Gℝ = _ from funext Complex.Gammaℝ_def, ← mul_assoc,
    ratGaussian_halfGamma_residue_mul ha hprod,
    ratGaussian_halfGamma_residue_mul ha (ratGaussian_piPow_analytic a)]

/-- Paper: Example 8.3.3.2, p. 463. Multiplication by a polynomial scales
the first residue by the value of the polynomial at zero. -/
theorem ratGaussian_polynomial_residue_zero (P : Polynomial ℂ) :
    complexResidue (fun s ↦ P.eval s * Gℝ s) 0 = 2 * P.eval 0 := by
  have hP : AnalyticAt ℂ P.eval 0 := (Polynomial.differentiable P).analyticAt 0
  rw [ratGaussian_realMellin_residue_mul (Or.inl rfl) hP, ratGaussian_realMellin_residue_zero,
    mul_comm]

/-- Paper: Example 8.3.3.2, p. 463. Multiplication by a polynomial scales
the second residue by the value of the polynomial at minus two. -/
theorem ratGaussian_polynomial_residue_neg_two (P : Polynomial ℂ) :
    complexResidue (fun s ↦ P.eval s * Gℝ s) (-2) = -2 * πℂ * P.eval (-2) := by
  have hP : AnalyticAt ℂ P.eval (-2) := (Polynomial.differentiable P).analyticAt (-2)
  rw [ratGaussian_realMellin_residue_mul (Or.inr rfl) hP,
    ratGaussian_realMellin_residue_neg_two, mul_comm (P.eval (-2))]

/-- Paper: Example 8.3.3.2, p. 463. The interpolating polynomial is linear in
the exponent and in the two prescribed residues. -/
def ratGaussianResiduePolynomial (A₀ A₁ : ℂ) : Polynomial ℂ :=
  Polynomial.C (A₀ / 4) * (Polynomial.X + 2) + Polynomial.C (A₁ / (4 * πℂ)) * Polynomial.X

/-- Paper: Example 8.3.3.2, p. 463. Evaluation gives the displayed interpolation formula. -/
theorem ratGaussianResiduePolynomial_eval (A₀ A₁ s : ℂ) :
    (ratGaussianResiduePolynomial A₀ A₁).eval s = A₀ * (s + 2) / 4 + A₁ * s / (4 * πℂ) := by
  simp only [ratGaussianResiduePolynomial, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_ofNat]
  ring

/-- Paper: Example 8.3.3.2, p. 463. The polynomial at zero is half the first residue. -/
theorem ratGaussianResiduePolynomial_zero (A₀ A₁ : ℂ) :
    (ratGaussianResiduePolynomial A₀ A₁).eval 0 = A₀ / 2 := by
  rw [ratGaussianResiduePolynomial_eval]
  ring

/-- Paper: Example 8.3.3.2, p. 463. At minus two the polynomial is minus the
second residue divided by two pi. -/
theorem ratGaussianResiduePolynomial_neg_two (A₀ A₁ : ℂ) :
    (ratGaussianResiduePolynomial A₀ A₁).eval (-2) = -A₁ / (2 * πℂ) := by
  have hπ : πℂ ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [ratGaussianResiduePolynomial_eval]
  field_simp
  ring

/-- Paper: Example 8.3.3.2, p. 463. The transform of the quadratic monomial
times the Gaussian is s G(s) divided by two pi.
Deviation: Equality on the codiscrete filter accounts for removable singularities of the product. -/
theorem ratGaussian_quadratic_mellin :
    realArchimedeanMellin g₂ 0 =ᶠ[codiscrete ℂ] fun s ↦ s * Gℝ s / (2 * πℂ) := by
  have hshift : realArchimedeanMellin g₂ 0 = fun s ↦ Gℝ (s + 2) := by
    have hpar : Fin.ofNat 2 ((0 : Fin 2).val + 2) = 0 := rfl
    rw [realArchimedeanMellin_monomial 2 0 g, hpar]
    funext s
    exact ratGaussian_realMellin (s + 2)
  rw [hshift]
  have hne : ∀ᶠ s : ℂ in codiscrete ℂ, s ≠ 0 :=
    compl_singleton_mem_codiscreteWithin (s := univ) 0
  filter_upwards [hne] with s hs
  rw [Complex.Gammaℝ_add_two hs, div_div, mul_comm (Gℝ s)]

/-- Paper: Example 8.3.3.2, p. 463. The real Schwartz test is the specified
linear combination of the standard Gaussian and its quadratic multiple. -/
def ratGaussianResidueTest (A₀ A₁ : ℂ) : SchwartzMap ℝ ℂ :=
  (A₀ / 2) • g + ((πℂ * A₀ + A₁) / 2) • g₂

/-- Paper: Example 8.3.3.2, p. 463. The interpolating test is the displayed
quadratic polynomial in x times the Gaussian. -/
theorem ratGaussianResidueTest_apply (A₀ A₁ : ℂ) (x : ℝ) :
    ratGaussianResidueTest A₀ A₁ x =
      (A₀ / 2 + ((πℂ * A₀ + A₁) / 2) * (x : ℂ) ^ 2) * Real.exp (-Real.pi * x ^ 2) := by
  have hpow : (fun y : ℝ ↦ (y : ℂ) ^ 2).HasTemperateGrowth :=
    Complex.hasTemperateGrowth_ofReal.pow 2
  simp only [ratGaussianResidueTest, add_apply, smul_apply, SchwartzMap.smulLeftCLM_apply_apply hpow,
    SchwartzMap.postcompCLM_apply, SchwartzMap.gaussian_apply, Complex.ofRealCLM_apply,
    Real.norm_eq_abs, sq_abs, smul_eq_mul]
  ring

/-- Linearity of the real Mellin integral extends to the meromorphic germs. -/
private theorem ratGaussian_realMellin_linear (f₁ f₂ : SchwartzMap ℝ ℂ) (a₁ a₂ : ℂ) :
    realArchimedeanMellin (a₁ • f₁ + a₂ • f₂) 0 =ᶠ[codiscrete ℂ]
      fun s ↦ a₁ * realArchimedeanMellin f₁ 0 s + a₂ * realArchimedeanMellin f₂ 0 s := by
  let L (f : SchwartzMap ℝ ℂ) := realArchimedeanMellin f 0
  let evenProfile (f : SchwartzMap ℝ ℂ) (t : ℝ) := f t + f (-t)
  let D (s : ℂ) := L (a₁ • f₁ + a₂ • f₂) s - (a₁ * L f₁ s + a₂ * L f₂ s)
  have hM (f : SchwartzMap ℝ ℂ) : Meromorphic (L f) :=
    fun s ↦ ((realArchimedeanMellin_existsUnique f 0).exists.choose_spec.1
      (mem_univ s)).meromorphicAt
  have hdiff : MeromorphicOn D univ :=
    fun s _ ↦ (hM _ s).sub
      (((MeromorphicAt.const a₁ s).mul (hM f₁ s)).add ((MeromorphicAt.const a₂ s).mul (hM f₂ s)))
  have hlinear (s : ℂ) (hs : 0 < s.re) :
      L (a₁ • f₁ + a₂ • f₂) s = a₁ * L f₁ s + a₂ * L f₂ s := by
    have hₘ (f : SchwartzMap ℝ ℂ) : HasMellin (evenProfile f) s (L f s) := by
      constructor
      · simpa only [evenProfile, Fin.val_zero, pow_zero, one_mul] using
          ((realArchimedeanMellin_existsUnique f 0).exists.choose_spec.2 s hs).1
      · simpa only [L, evenProfile, Fin.val_zero, pow_zero, one_mul] using
          (realArchimedeanMellin_eq_integral f 0 s hs).symm
    have hprofile : evenProfile (a₁ • f₁ + a₂ • f₂) =
        fun t ↦ a₁ • evenProfile f₁ t + a₂ • evenProfile f₂ t := by
      funext t
      simp only [evenProfile, add_apply, smul_apply, smul_eq_mul]
      ring
    rw [← (hₘ (a₁ • f₁ + a₂ • f₂)).2, hprofile, ← (hₘ f₁).2, ← (hₘ f₂).2,
      (hasMellin_add ((hₘ f₁).1.const_smul a₁) ((hₘ f₂).1.const_smul a₂)).2,
      mellin_const_smul, mellin_const_smul, smul_eq_mul, smul_eq_mul]
  have hnear : ∀ᶠ s : ℂ in 𝓝[≠] (1 : ℂ), 0 < s.re :=
    nhdsWithin_le_nhds ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num))
  have horder : meromorphicOrderAt D (1 : ℂ) = ⊤ :=
    meromorphicOrderAt_eq_top_iff.mpr (hnear.mono fun s hs ↦ sub_eq_zero.mpr (hlinear s hs))
  apply eventuallyEq_codiscrete_iff_forall_eventuallyEq_nhdsNE.mpr
  intro a
  have ha := hdiff.meromorphicOrderAt_eq_top_of_isPreconnected isPreconnected_univ
    (mem_univ (1 : ℂ)) (mem_univ a) horder
  exact (meromorphicOrderAt_eq_top_iff.mp ha).mono fun _ hz ↦ sub_eq_zero.mp hz

/-- Paper: Example 8.3.3.2, p. 463. The continued transform of the interpolating
test is the polynomial multiplier times G.
Deviation: Equality on the codiscrete filter accounts for removable singularities of the product. -/
theorem ratGaussianResidueTest_mellin (A₀ A₁ : ℂ) :
    realArchimedeanMellin (ratGaussianResidueTest A₀ A₁) 0 =ᶠ[codiscrete ℂ]
      fun s ↦ (ratGaussianResiduePolynomial A₀ A₁).eval s * Gℝ s := by
  refine (ratGaussian_realMellin_linear g g₂ (A₀ / 2) ((πℂ * A₀ + A₁) / 2)).trans ?_
  filter_upwards [ratGaussian_quadratic_mellin] with s hs
  change realArchimedeanMellin g₂ 0 s = s * Gℝ s / (2 * πℂ) at hs
  change A₀ / 2 * realArchimedeanMellin g 0 s +
    (πℂ * A₀ + A₁) / 2 * realArchimedeanMellin g₂ 0 s = _
  rw [hs, ratGaussian_realMellin, ← Complex.Gammaℝ_def, ratGaussianResiduePolynomial_eval]
  have hπ : πℂ ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp
  ring

/-- Paper: Example 8.3.3.2, p. 463. The test realizes the prescribed first residue. -/
theorem ratGaussianResidueTest_residue_zero (A₀ A₁ : ℂ) :
    complexResidue (realArchimedeanMellin (ratGaussianResidueTest A₀ A₁) 0) 0 = A₀ := by
  have h := (ratGaussianResidueTest_mellin A₀ A₁).filter_mono (nhdsNE_le_codiscrete 0)
  rw [ratGaussian_residue_congr h,
    ratGaussian_polynomial_residue_zero, ratGaussianResiduePolynomial_zero]
  ring

/-- Paper: Example 8.3.3.2, p. 463. The test realizes the prescribed second residue. -/
theorem ratGaussianResidueTest_residue_neg_two (A₀ A₁ : ℂ) :
    complexResidue (realArchimedeanMellin (ratGaussianResidueTest A₀ A₁) 0) (-2) = A₁ := by
  have h := (ratGaussianResidueTest_mellin A₀ A₁).filter_mono (nhdsNE_le_codiscrete (-2))
  rw [ratGaussian_residue_congr h,
    ratGaussian_polynomial_residue_neg_two, ratGaussianResiduePolynomial_neg_two]
  have hπ : πℂ ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp

/-- Paper: Example 8.3.3.2, p. 463. The poles starting at minus four impose no
conditions because they lie outside this finite cutoff. -/
theorem ratGaussian_twoPoleStage_excludes_later (n : ℕ) :
    chart (-(4 + 2 * (n : ℂ))) ∉ sLocalGammaPoleCutoff (F := ℚ) (S := S∞) 1 (fun _ ↦ 1) := by
  rw [show 4 + 2 * (n : ℂ) = 2 * ((n + 2 : ℕ) : ℂ) by push_cast; ring]
  rintro ⟨_, w, _, hcount⟩
  rw [ratGaussian_encard_right_poles w (n + 2)] at hcount
  have h : n + 2 ≤ 1 := by exact_mod_cast hcount
  omega

local notation "wℝ" => Rat.infinitePlace
local notation "eℝ" => InfinitePlace.Completion.ringEquivRealOfIsReal Rat.isReal_infinitePlace

attribute [local instance] instMeasurableSpaceCompletion_riemannMasullo

open scoped NNReal in
/-- At the rational real place the restricted norm character has exponent `s` and even parity.
The local zeta integral therefore computes the two-sign Mellin transform. -/
private theorem ratGaussian_localIntegral (φ : SchwartzMap ℝ ℂ)
    (u : SchwartzBruhat (Multiplicative (wℝ).Completion))
    (hu : ∀ x : (wℝ).Completion, u (Multiplicative.ofAdd x) = φ (eℝ x))
    (s : ℂ) (hs : 0 < s.re) :
    localIdelicZetaIntegral (infiniteLocalMultiplicativeTamagawaMeasure ℚ wℝ)
      (fun x ↦ u (Multiplicative.ofAdd x)) (sLocalInfiniteRestriction wℝ (chart s)) =
      realArchimedeanMellin φ 0 s := by
  let c := sLocalInfiniteRestriction wℝ (chart s)
  let m := (Units.map nnNormHom.toMonoidHom ^ (wℝ).mult : (wℝ).Completionˣ →* ℝ≥0ˣ)
  let η : PontryaginDual (wℝ).Completionˣ := 1
  let unit := (⟨Circle.coeHom, continuous_subtype_val⟩ : Circle →ₜ* ℂ).comp η
  have hc : c = quasiCharacterNormTwist m (continuous_infiniteLocalModule wℝ) unit s := by
    ext1 x
    change c x = (1 : ℂ) * _
    rw [one_mul]
    exact sLocalInfiniteRestriction_normTwist (S := S∞) wℝ s x
  obtain ⟨ψ, hψ, hZ⟩ := realArchimedeanMellin_eq_infiniteLocalIdelicZFunction wℝ
    Rat.isReal_infinitePlace u
  have heq : ψ = φ := by
    ext t
    obtain ⟨x, rfl⟩ := (eℝ).surjective t
    exact (hψ x).trans (hu x)
  have hp : (realLocalEulerParameters wℝ Rat.isReal_infinitePlace c).exists.choose = (s, 0) := by
    apply (realLocalEulerParameters wℝ Rat.isReal_infinitePlace c).unique
      (realLocalEulerParameters wℝ Rat.isReal_infinitePlace c).exists.choose_spec
    intro x
    have hn := (InfinitePlace.Completion.isometryEquivRealOfIsReal
      Rat.isReal_infinitePlace).symm.isometry.norm_map_of_map_zero (map_zero (eℝ).symm) x.val
    rw [hc]
    change (1 : ℂ) * ((‖(eℝ).symm x.val‖ ^ (wℝ).mult : ℝ) : ℂ) ^ s = _
    simp only [Rat.isReal_infinitePlace.mult_eq_one, pow_one, one_mul, Fin.val_zero, pow_zero,
      mul_one]
    exact congrArg (fun b : ℝ ↦ (b : ℂ) ^ s) hn
  have hlocal := infiniteLocalIdelicZFunction_eq_integral wℝ u η (s := s) hs
  rw [← hc] at hlocal
  change localIdelicZetaIntegral _ _ c = _
  rw [← hlocal]
  simpa only [heq, hp] using hZ c

open scoped TensorProduct in
/-- With one real place and no finite places, the tensor of the real test has the same
meromorphic Mellin transform in the trivial norm chart. -/
private theorem ratGaussian_adelicMellin (φ : SchwartzMap ℝ ℂ) :
    ∃ f : SchwartzBruhat (Multiplicative (SAdeleRing ℚ S∞)),
      (∀ x : SAdeleRing ℚ S∞, f (Multiplicative.ofAdd x) = φ (eℝ (x.1 wℝ))) ∧
      (fun s ↦ sLocalIdelicZFunction f (chart s)) = realArchimedeanMellin φ 0 := by
  let e : Multiplicative (wℝ).Completion ≃ₜ* Multiplicative ℝ :=
    { (eℝ).toAddEquiv.toMultiplicative with
      continuous_toFun := (InfinitePlace.Completion.isometryEquivRealOfIsReal
        Rat.isReal_infinitePlace).continuous
      continuous_invFun := (InfinitePlace.Completion.isometryEquivRealOfIsReal
        Rat.isReal_infinitePlace).symm.continuous }
  obtain ⟨E, hE⟩ := schwartzBruhat_realCoordinate_equiv e
  let arch (w : InfinitePlace ℚ) : SchwartzBruhat (Multiplicative w.Completion) :=
    (Subsingleton.elim wℝ w) ▸ E φ
  let fin (v : S∞) : SchwartzBruhat (Multiplicative (v.val.adicCompletion ℚ)) := isEmptyElim v
  let (w : InfinitePlace ℚ) : SecondCountableTopology (Multiplicative w.Completion) :=
    (InfinitePlace.Completion.isometry_extensionEmbedding w).isEmbedding.secondCountableTopology
  obtain ⟨a, ha⟩ := schwartzBruhat_pi_test
    (fun w : InfinitePlace ℚ ↦ Multiplicative w.Completion) arch
  obtain ⟨T, hT⟩ := sAdeleSchwartz_inductiveTensor_equiv ℚ S∞
  let f := T (a ⊗ₜ[ℂ] (⨂ₜ[ℂ] v, fin v))
  have hf (x : SAdeleRing ℚ S∞) : f (Multiplicative.ofAdd x) =
      (∏ w, arch w (Multiplicative.ofAdd (x.1 w))) *
        ∏ v : S∞, fin v (Multiplicative.ofAdd (x.2 v)) :=
    (hT a fin x).trans (congrArg (· * _) (ha (fun w ↦ Multiplicative.ofAdd (x.1 w))))
  have hreal (x : (wℝ).Completion) : arch wℝ (Multiplicative.ofAdd x) = φ (eℝ x) :=
    hE φ (Multiplicative.ofAdd x)
  refine ⟨f, fun x ↦ ?_, ?_⟩
  · rw [hf, Fintype.prod_unique, Finset.prod_of_isEmpty (ι := ↥S∞), mul_one]
    exact hreal (x.1 wℝ)
  · have hM := realArchimedeanMellin_existsUnique φ 0
    apply hM.unique _ hM.exists.choose_spec
    refine ⟨sLocalIdelicZFunction_meromorphic f 1, fun s hs ↦ ?_⟩
    have hpos : sLocalIdelicZFunction f (chart s) = realArchimedeanMellin φ 0 s := by
      have hI : sLocalIdelicZFunction f (chart s) = sLocalIdelicZetaIntegral f (chart s) :=
        sLocalIdelicZFunction_eq_integral f ⟨1, s, hs, rfl⟩
      rw [hI, sLocalIdelicZetaIntegral_pureTensor (chart s) ⟨1, s, hs, rfl⟩ f arch fin hf,
        Fintype.prod_unique, Finset.prod_of_isEmpty (ι := ↥S∞), mul_one]
      exact ratGaussian_localIntegral φ _ hreal s hs
    have hspec := hM.exists.choose_spec.2 s hs
    exact ⟨hspec.1, hspec.2.trans hpos.symm⟩

/-- Translation moves the integration circle to the center of the real Mellin residue. -/
private theorem ratGaussian_residue_translate (F : ℂ → ℂ) (a : ℂ) :
    complexResidue (fun z ↦ F (z + a)) 0 = complexResidue F a := by
  unfold complexResidue
  congr 1
  funext r
  simp only [circleIntegral, deriv_circleMap, circleMap, zero_add, add_comm _ a]

/-- Paper: Example 8.3.3.2, p. 463. In the rational S-adelic real coordinate,
the explicit Schwartz function realizes both principal-part functionals of the stage. -/
theorem ratGaussianResidueTest_adelic (A₀ A₁ : ℂ) :
    ∃ f : SchwartzBruhat (Multiplicative (SAdeleRing ℚ S∞)),
      (∀ x : SAdeleRing ℚ S∞, f (Multiplicative.ofAdd x) =
        ratGaussianResidueTest A₀ A₁ (InfinitePlace.Completion.ringEquivRealOfIsReal
          Rat.isReal_infinitePlace (x.1 Rat.infinitePlace))) ∧
      sLocalPrincipalPartCoeff (chart 0) 1 f = A₀ ∧
      sLocalPrincipalPartCoeff (chart (-2)) 1 f = A₁ := by
  let φ := ratGaussianResidueTest A₀ A₁
  obtain ⟨f, hf, hM⟩ := ratGaussian_adelicMellin φ
  have coeff (a : ℂ) : sLocalPrincipalPartCoeff (chart a) 1 f =
      complexResidue (realArchimedeanMellin φ 0) a := by
    rw [sLocalPrincipalPartCoeff_apply, sLocalZLaurentCoeff]
    simp only [Nat.cast_one, neg_add_cancel, zpow_zero, div_one, ratGaussian_twist_chart,
      congrFun hM, ratGaussian_residue_translate]
  exact ⟨f, hf, (coeff 0).trans (ratGaussianResidueTest_residue_zero A₀ A₁),
    (coeff (-2)).trans (ratGaussianResidueTest_residue_neg_two A₀ A₁)⟩

end RealInterpolation

end RiemannMasullo
