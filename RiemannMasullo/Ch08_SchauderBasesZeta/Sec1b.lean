module

public import RiemannMasullo.Ch08_SchauderBasesZeta.Sec1a
public import RiemannMasullo.AppD_SchwartzBruhat.Sec3a
public import RiemannMasullo.Ch04_ThetaZSpaces.Sec2
public import Mathlib.FieldTheory.Galois.Abelian
public import Mathlib.NumberTheory.NumberField.DirichletDensity
public import Mathlib.RingTheory.RamificationInertia.Inertia
public import Mathlib.RingTheory.RamificationInertia.Ramification
import RiemannMasullo.Ch05_LocalGlobal.Sec3
import RiemannMasullo.Ch07_PeriodicSchauderBases.Sec2
public import RiemannMasullo.Ch07_PeriodicSchauderBases.Sec6
public import RiemannMasullo.Ch04_ThetaZSpaces.Sec3a
import RiemannMasullo.ForMathlib.Topology.ContinuousMap.LocallyConvex
import RiemannMasullo.ForMathlib.Topology.Algebra.Group.CompactOpen
import RiemannMasullo.ForMathlib.Topology.Algebra.Group.Units
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.PhragmenLindelof
import Mathlib.Analysis.MellinInversion
import Mathlib.NumberTheory.LSeries.WeakPNT
import RiemannMasullo.ForMathlib.Analysis.LocallyConvex.Barrelled
import RiemannMasullo.ForMathlib.Analysis.LocallyConvex.Bounded
import RiemannMasullo.ForMathlib.Analysis.LocallyConvex.MittagLefflerLift
import RiemannMasullo.ForMathlib.Analysis.SpecialFunctions.Gaussian.Schwartz
import RiemannMasullo.ForMathlib.Analysis.SpecialFunctions.Pow.Complex
import RiemannMasullo.ForMathlib.NumberTheory.NumberField.Completion.FinitePlace
import RiemannMasullo.ForMathlib.NumberTheory.NumberField.SplitPrimeDensity
import all RiemannMasullo.AppB_AnalyticNT.Sec1
import all RiemannMasullo.Ch03_IdelicZeta.Sec2
import RiemannMasullo.ForMathlib.Analysis.LocallyConvex.WithSeminorms
import RiemannMasullo.ForMathlib.Analysis.LocallyConvex.SeparatingDual

/-!
# §8.1.3–8.1.4 Polar multiplicities and spectral biorthogonal sequences

A finite set of finite places is used to specify an S-local space. Every infinite place is
included in the S-local space regardless of this set.
-/

@[expose] public noncomputable section

open Filter Function IsDedekindDomain MeasureTheory NumberField Set
open scoped DirectSum NNReal Topology

namespace RiemannMasullo

variable {F : Type*} [Field F] [NumberField F]

local notation "Primes" => HeightOneSpectrum (𝓞 F)
local notation "RatPrimes" => HeightOneSpectrum (𝓞 ℚ)
local notation "C𝔽" => IdeleClassGroup (𝓞 F) F
local notation "U𝔽" => PontryaginDual C𝔽
local notation "degree" => Module.finrank ℚ F
local notation "archCount" => Fintype.card (InfinitePlace F)

section Polar

/-- Paper: §8.1.3, p. 406.
A quasi-character of Galois type is a complex norm twist of a finite-order unitary character. -/
def IsGaloisType (c : HeckeCharacter (𝓞 F) F) : Prop :=
  ∃ (χ₀ : U𝔽) (s : ℂ), IsOfFinOrder χ₀ ∧ c = ideleClassNormTwist χ₀ s

/-- Paper: §8.1.3, p. 406.
A pure norm power is of Galois type.
Deviation: States a sanity check using the trivial finite-order character. -/
theorem isGaloisType_normPower (s : ℂ) :
    IsGaloisType (ideleClassNormTwist (1 : U𝔽) s) :=
  ⟨1, s, IsOfFinOrder.one, rfl⟩

/-- Paper: Remark 8.1.3.1, p. 406.
A rational prime splits completely when every prime over it has ramification index one
and residue degree one. -/
def rationalPrimeSplitsCompletely (F : Type*) [Field F] [NumberField F] (p : RatPrimes) : Prop :=
  ∀ v : HeightOneSpectrum (𝓞 F), v.under (𝓞 ℚ) = p →
    v.asIdeal.ramificationIdx (𝓞 ℚ) = 1 ∧ v.asIdeal.inertiaDeg (𝓞 ℚ) = 1

/-- Paper: Remark 8.1.3.1, p. 406.
Every rational prime splits completely in the base field.
Deviation: States a sanity check for the definition of complete splitting. -/
theorem rationalPrimeSplitsCompletely_rat (p : RatPrimes) :
    rationalPrimeSplitsCompletely ℚ p := by
  intro v _
  let q := v.asIdeal
  let : q.IsPrime := v.isPrime
  let : q.IsMaximal := v.isMaximal
  let : q.LiesOver q := ⟨(Ideal.comap_id q).symm⟩
  refine ⟨Ideal.ramificationIdx_eq_one q (𝓞 ℚ), ?_⟩
  exact (Ideal.inertiaDeg_eq_of_isMaximal q q).trans (Module.finrank_self (𝓞 ℚ ⧸ q))

local notation "overₚ(" T "," p ")" =>
  @Finset.filter Primes (fun v : Primes ↦ HeightOneSpectrum.under (𝓞 ℚ) v = p)
    (Classical.decPred _) T


/-- Paper: Remark 8.1.3.1, p. 406. The uniformizer value of an unramified character
determines one phase representative in the half-open period interval. -/
theorem reciprocalEulerFactor_existsUnique_phase (χ : U𝔽) (v : Primes)
    (hv : (ideleClassNormTwist χ 0).IsUnramifiedAt v) :
    let q := v.asIdeal.absNorm
    ∃! t : ℝ, t ∈ Ico 0 (2 * Real.pi / Real.log (q : ℝ)) ∧
      (ideleClassNormTwist χ 0).localValue v = (q : ℂ) ^ (-(t : ℂ) * Complex.I) := by
  dsimp only
  set q : ℕ := v.asIdeal.absNorm
  have hq1 : 1 < (q : ℝ) := by exact_mod_cast HeightOneSpectrum.one_lt_absNorm v
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans hq1).ne'
  set ℓ := Real.log (q : ℝ) with hℓdef
  have hℓ : 0 < ℓ := Real.log_pos hq1
  have hP : 0 < 2 * Real.pi / ℓ := div_pos Real.two_pi_pos hℓ
  set a := (ideleClassNormTwist χ 0).localValue v
  have ha1 : ‖a‖ = 1 := norm_ideleClassNormTwist_zero_localValue χ v
  have hlog : Complex.log (q : ℂ) = (ℓ : ℂ) := by rw [hℓdef, Complex.natCast_log]
  have hcpow (t : ℝ) : (q : ℂ) ^ (-(t : ℂ) * Complex.I) =
      Complex.exp (((-t * ℓ : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.cpow_def_of_ne_zero hq0, hlog]
    congr 1
    push_cast
    ring
  set t₀ : ℝ := -Complex.arg a / ℓ
  set t : ℝ := toIcoMod hP 0 t₀
  have ht : t ∈ Ico 0 (2 * Real.pi / ℓ) := by simpa using toIcoMod_mem_Ico hP 0 t₀
  have hta : a = (q : ℂ) ^ (-(t : ℂ) * Complex.I) := by
    rw [hcpow]
    have hm := toIcoMod_add_toIcoDiv_zsmul hP 0 t₀
    set m := toIcoDiv hP 0 t₀
    have : -t * ℓ = Complex.arg a + (m : ℝ) * (2 * Real.pi) := by
      have h1 : t = t₀ - m * (2 * Real.pi / ℓ) := by rw [zsmul_eq_mul] at hm; linarith
      rw [h1]
      simp only [t₀]
      field_simp
      ring
    rw [this]
    push_cast
    rw [add_mul, Complex.exp_add, show (m : ℂ) * (2 * Real.pi) * Complex.I =
      m * (2 * Real.pi * Complex.I) by ring, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I a, ha1]
    simp
  refine ⟨t, ⟨ht, hta⟩, fun u ⟨hu, hua⟩ ↦ ?_⟩
  have hexp := (hcpow u).symm.trans (hua.symm.trans (hta.trans (hcpow t)))
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  have him := congrArg Complex.im hk
  have htwo : (2 : ℂ).re = 2 := by norm_num
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im, Complex.mul_re,
    htwo, mul_one, mul_zero, zero_mul, sub_zero, add_zero, zero_add] at him
  have hu' : u = t + (-k) • (2 * Real.pi / ℓ) := by
    rw [zsmul_eq_mul, Int.cast_neg]
    field_simp
    linarith
  have ht' : toIcoMod hP 0 u = t :=
    (toIcoMod_eq_iff hP).mpr ⟨by simpa only [zero_add] using ht, -k, hu'⟩
  exact ((toIcoMod_eq_self hP).mpr (by simpa only [zero_add] using hu)).symm.trans ht'

/-- A reciprocal factor vanishes exactly at its unramified uniformizer equation. -/
private theorem reciprocalEulerFactor_zero_iff (χ : U𝔽) (v : Primes) (s : ℂ) :
    (finiteHeckeEulerFactor χ v s)⁻¹ = 0 ↔
      (ideleClassNormTwist χ 0).IsUnramifiedAt v ∧
        (v.asIdeal.absNorm : ℂ) ^ s = (ideleClassNormTwist χ 0).localValue v := by
  classical
  by_cases hv : (ideleClassNormTwist χ 0).IsUnramifiedAt v
  · have hq : (v.asIdeal.absNorm : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (zero_lt_one.trans (HeightOneSpectrum.one_lt_absNorm v)).ne'
    rw [finiteHeckeEulerFactor, ite_eq_left hv, inv_inv, sub_eq_zero, Complex.cpow_neg,
      eq_comm (a := (1 : ℂ)), mul_inv_eq_iff_eq_mul₀ (Complex.cpow_ne_zero_iff.mpr (Or.inl hq)), one_mul]
    simp only [hv, true_and, eq_comm]
  · rw [finiteHeckeEulerFactor, ite_eq_right hv, inv_one]
    simp [hv]

/-- Paper: Remark 8.1.3.1, p. 406. The derivative of a reciprocal Euler factor
at a zero is the logarithm of its residue norm. -/
theorem reciprocalEulerFactor_hasDerivAt_zero (χ : U𝔽) (v : Primes) (s : ℂ)
    (hs : (finiteHeckeEulerFactor χ v s)⁻¹ = 0) :
    HasDerivAt (fun z ↦ (finiteHeckeEulerFactor χ v z)⁻¹) (Real.log (v.asIdeal.absNorm : ℝ) : ℂ) s := by
  classical
  have hv := ((reciprocalEulerFactor_zero_iff χ v s).mp hs).1
  let q := v.asIdeal.absNorm
  let a := (ideleClassNormTwist χ 0).localValue v
  have hq : (q : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (zero_lt_one.trans (HeightOneSpectrum.one_lt_absNorm v)).ne'
  have he : (fun z ↦ (finiteHeckeEulerFactor χ v z)⁻¹) =
      fun z ↦ 1 - a * (q : ℂ) ^ (-z) := by
    funext z
    rw [finiteHeckeEulerFactor, ite_eq_left hv, inv_inv]
  change (fun z ↦ (finiteHeckeEulerFactor χ v z)⁻¹) s = 0 at hs
  rw [he] at hs ⊢
  have hval : a * (q : ℂ) ^ (-s) = 1 := (sub_eq_zero.mp hs).symm
  have hd : HasDerivAt (fun z : ℂ ↦ 1 - a * (q : ℂ) ^ (-z))
      (a * (q : ℂ) ^ (-s) * Complex.log q) s := by
    convert (((hasDerivAt_neg' s).const_cpow (Or.inl hq)).const_mul a).const_sub 1 using 1
    ring
  rwa [hval, one_mul, ← Complex.natCast_log] at hd

/-- Paper: Remark 8.1.3.1, p. 406.
The zero set is the union of the phase lattices of the selected unramified places above
the prime. With no contributing places this set is empty. -/
theorem reciprocalEulerProduct_over_prime_zero (χ : U𝔽) (S₀ : Finset Primes) (p : RatPrimes) :
    {s : ℂ | reciprocalPartialHeckeEulerProduct χ overₚ(S₀, p) s = 0} =
      {s | ∃ v ∈ overₚ(S₀, p), (ideleClassNormTwist χ 0).IsUnramifiedAt v ∧
        ∃ (k : ℤ) (t : ℝ), let q := v.asIdeal.absNorm
          let period := 2 * Real.pi / Real.log (q : ℝ)
          t ∈ Ico 0 period ∧
            (ideleClassNormTwist χ 0).localValue v = (q : ℂ) ^ (-(t : ℂ) * Complex.I) ∧
            s = (((k : ℝ) * period - t : ℝ) : ℂ) * Complex.I} := by
  ext s
  simp only [Set.mem_ofPred_eq, reciprocalPartialHeckeEulerProduct, Finset.prod_eq_zero_iff,
    reciprocalEulerFactor_zero_iff]
  refine exists_congr fun v ↦ and_congr_right fun _ ↦ ?_
  refine and_congr_right fun hun ↦ ?_
  set q : ℕ := v.asIdeal.absNorm
  set ℓ := Real.log (q : ℝ)
  have hq1 : 1 < (q : ℝ) := by exact_mod_cast HeightOneSpectrum.one_lt_absNorm v
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans hq1).ne'
  have hℓ : (ℓ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.log_pos hq1).ne'
  have hlog : Complex.log (q : ℂ) = (ℓ : ℂ) := Complex.natCast_log.symm
  have hlattice (t : ℝ) :
      (q : ℂ) ^ s = (q : ℂ) ^ (-(t : ℂ) * Complex.I) ↔
        ∃ k : ℤ, s = (((k : ℝ) * (2 * Real.pi / ℓ) - t : ℝ) : ℂ) * Complex.I := by
    simp only [Complex.cpow_def_of_ne_zero hq0, hlog, Complex.exp_eq_exp_iff_exists_int]
    refine exists_congr fun k ↦ ?_
    push_cast
    constructor
    · intro hk
      field_simp
      linear_combination hk
    · rintro rfl
      field_simp
      ring
  constructor
  · intro hs
    obtain ⟨t, ⟨ht, hta⟩, -⟩ := reciprocalEulerFactor_existsUnique_phase χ v hun
    obtain ⟨k, hk⟩ := (hlattice t).mp (hs.trans hta)
    exact ⟨k, t, ht, hta, hk⟩
  · rintro ⟨k, t, -, hta, hk⟩
    exact ((hlattice t).mpr ⟨k, hk⟩).trans hta.symm

/-- The places over a rational prime in a finite set inject into the primes over it, and
bijectively when the set contains all of them. -/
private theorem reciprocalEulerProduct_over_prime_order_le_map (p : RatPrimes) (T : Finset Primes) :
    ∃ e : overₚ(T, p) → p.asIdeal.primesOver (𝓞 F), (∀ v, (e v).1 = v.1.asIdeal) ∧ Injective e ∧
      ((∀ v : Primes, v.under (𝓞 ℚ) = p → v ∈ T) → Surjective e) := by
  classical
  refine ⟨fun v ↦ ⟨v.1.asIdeal, v.1.isPrime,
    ⟨(congrArg HeightOneSpectrum.asIdeal (Finset.mem_filter.mp v.2).2).symm⟩⟩, fun _ ↦ rfl, ?_, ?_⟩
  · intro a b h
    exact Subtype.ext (HeightOneSpectrum.ext (congrArg Subtype.val h))
  · intro hT q
    have hq0 : q.1 ≠ ⊥ := by
      intro h
      have := q.2.2.over
      rw [h, Ideal.under_bot] at this
      exact p.ne_bot this
    let w : Primes := ⟨q.1, q.2.1, hq0⟩
    have hw : w.under (𝓞 ℚ) = p := HeightOneSpectrum.ext q.2.2.over.symm
    exact ⟨⟨w, Finset.mem_filter.mpr ⟨hT w hw, hw⟩⟩, rfl⟩

/-- The fundamental identity for the places of `F` over a rational prime. -/
private theorem reciprocalEulerProduct_over_prime_order_le_sum (p : RatPrimes) :
    ∑ q : p.asIdeal.primesOver (𝓞 F), q.1.ramificationIdx (𝓞 ℚ) * q.1.inertiaDeg (𝓞 ℚ) =
      degree := by
  rw [Ideal.sum_ramification_inertia_eq_finrank, IsFractionRing.finrank_eq (𝓞 ℚ) ℚ (𝓞 F) F]

/-- A rational prime has at most `[F : ℚ]` primes of `F` above it. -/
theorem reciprocalEulerProduct_over_prime_order_le_card_le (p : RatPrimes) :
    Fintype.card (p.asIdeal.primesOver (𝓞 F)) ≤ degree := by
  rw [← reciprocalEulerProduct_over_prime_order_le_sum p, Fintype.card_eq_sum_ones]
  refine Finset.sum_le_sum fun q _ ↦ ?_
  have := q.2.1
  have := q.2.2
  exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero
    (Ideal.ramificationIdx_pos (𝓞 ℚ) q.1).ne' (Ideal.inertiaDeg_pos q.1 (𝓞 ℚ)).ne')

/-- Each reciprocal finite Euler factor is entire with zeros of order at most one. -/
theorem reciprocalEulerProduct_over_prime_order_le_factor (χ : U𝔽) (v : Primes) (s : ℂ) :
    AnalyticAt ℂ (fun z ↦ (finiteHeckeEulerFactor χ v z)⁻¹) s ∧
      analyticOrderAt (fun z ↦ (finiteHeckeEulerFactor χ v z)⁻¹) s ≤ 1 := by
  classical
  by_cases hv : (ideleClassNormTwist χ 0).IsUnramifiedAt v
  · have hq1 : (1 : ℝ) < (v.asIdeal.absNorm : ℝ) := by
      exact_mod_cast HeightOneSpectrum.one_lt_absNorm v
    have hN0 : (v.asIdeal.absNorm : ℂ) ≠ 0 := by
      exact_mod_cast (zero_lt_one.trans (HeightOneSpectrum.one_lt_absNorm v)).ne'
    set L := Complex.log (v.asIdeal.absNorm : ℂ)
    have hL : L ≠ 0 := by
      simp only [L, ← Complex.natCast_log]
      exact_mod_cast (Real.log_pos hq1).ne'
    set a := (ideleClassNormTwist χ 0).localValue v
    have hfun : (fun z ↦ (finiteHeckeEulerFactor χ v z)⁻¹) =
        fun z ↦ 1 - a * Complex.exp (-(L * z)) := by
      funext z
      rw [finiteHeckeEulerFactor, ite_eq_left hv, inv_inv, Complex.cpow_def_of_ne_zero hN0]
      congr 3
      ring
    rw [hfun]
    refine ⟨by fun_prop, ?_⟩
    by_cases h0 : 1 - a * Complex.exp (-(L * s)) = 0
    · have hd : HasDerivAt (fun z ↦ 1 - a * Complex.exp (-(L * z)))
          (-(a * (Complex.exp (-(L * s)) * -(L * 1)))) s :=
        ((((hasDerivAt_id s).const_mul L).neg.cexp).const_mul a).const_sub 1
      have ha : a ≠ 0 := by intro ha; rw [ha] at h0; simp at h0
      exact (AnalyticAt.analyticOrderAt_eq_one_of_zero_deriv_ne_zero
        (f := fun z ↦ 1 - a * Complex.exp (-(L * z))) (by fun_prop) h0
        (by rw [hd.deriv]; simp [ha, hL, Complex.exp_ne_zero])).le
    · rw [(analyticOrderAt_eq_zero (f := fun z ↦ 1 - a * Complex.exp (-(L * z))) (z₀ := s)).mpr
        (Or.inr h0)]
      exact zero_le_one
  · have hfun : (fun z ↦ (finiteHeckeEulerFactor χ v z)⁻¹) = fun _ ↦ 1 := by
      funext z
      rw [finiteHeckeEulerFactor, ite_eq_right hv, inv_one]
    rw [hfun]
    refine ⟨analyticAt_const, ?_⟩
    rw [(analyticOrderAt_eq_zero (f := fun _ : ℂ ↦ (1 : ℂ)) (z₀ := s)).mpr (Or.inr one_ne_zero)]
    exact zero_le_one

open Classical in
/-- The zero order of the product counts the factors satisfying the uniformizer equation. -/
private theorem reciprocalPartialHeckeEulerProduct_order_eq_card
    (χ : U𝔽) (T : Finset Primes) (s : ℂ) :
    AnalyticAt ℂ (reciprocalPartialHeckeEulerProduct χ T) s ∧
      analyticOrderAt (reciprocalPartialHeckeEulerProduct χ T) s =
        ((T.filter fun v ↦ (ideleClassNormTwist χ 0).IsUnramifiedAt v ∧
          (v.asIdeal.absNorm : ℂ) ^ s = (ideleClassNormTwist χ 0).localValue v).card : ℕ∞) := by
  classical
  induction T using Finset.induction with
  | empty =>
    have he : reciprocalPartialHeckeEulerProduct χ ∅ = fun _ ↦ 1 := by
      funext z; simp [reciprocalPartialHeckeEulerProduct]
    rw [he]
    exact ⟨analyticAt_const, by simp⟩
  | insert v T hvT ih =>
    let f : ℂ → ℂ := fun z ↦ (finiteHeckeEulerFactor χ v z)⁻¹
    have he : reciprocalPartialHeckeEulerProduct χ (insert v T) =
        f * reciprocalPartialHeckeEulerProduct χ T := by
      funext z
      simp [f, reciprocalPartialHeckeEulerProduct, Finset.prod_insert hvT]
    have ha : AnalyticAt ℂ f s := (reciprocalEulerProduct_over_prime_order_le_factor χ v s).1
    rw [he]
    refine ⟨ha.mul ih.1, ?_⟩
    rw [analyticOrderAt_mul ha ih.1, ih.2, Finset.filter_insert]
    split_ifs with h
    · have hz : f s = 0 := (reciprocalEulerFactor_zero_iff χ v s).mpr h
      have hd := reciprocalEulerFactor_hasDerivAt_zero χ v s hz
      have hℓ : (Real.log (v.asIdeal.absNorm : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.log_pos (by
          exact_mod_cast HeightOneSpectrum.one_lt_absNorm v)).ne'
      rw [ha.analyticOrderAt_eq_one_of_zero_deriv_ne_zero hz (hd.deriv.symm ▸ hℓ),
        Finset.card_insert_of_notMem (fun hm ↦ hvT (Finset.mem_filter.mp hm).1)]
      simp [add_comm]
    · rw [ha.analyticOrderAt_eq_zero.mpr (fun hz ↦ h ((reciprocalEulerFactor_zero_iff χ v s).mp hz)),
        zero_add]

open Classical in
/-- Paper: Remark 8.1.3.1, p. 406. Each selected unramified place contributes one to
the order at exactly the points where its uniformizer value equals the residue norm to s. -/
theorem reciprocalEulerProduct_over_prime_order_eq_card (χ : U𝔽) (S₀ : Finset Primes)
    (p : RatPrimes) (s : ℂ) :
    analyticOrderAt (reciprocalPartialHeckeEulerProduct χ overₚ(S₀, p)) s =
      ((overₚ(S₀, p).filter fun v ↦ (ideleClassNormTwist χ 0).IsUnramifiedAt v ∧
        (v.asIdeal.absNorm : ℂ) ^ s = (ideleClassNormTwist χ 0).localValue v).card : ℕ∞) := by
  exact (reciprocalPartialHeckeEulerProduct_order_eq_card χ _ s).2

/-- Paper: Remark 8.1.3.1, p. 406. The field degree is attained at s precisely when
the prime splits completely and every place above it is selected, unramified and has value p^s. -/
theorem reciprocalEulerProduct_over_prime_order_eq_degree_iff (χ : U𝔽) (S₀ : Finset Primes)
    (p : RatPrimes) (s : ℂ) :
    analyticOrderAt (reciprocalPartialHeckeEulerProduct χ overₚ(S₀, p)) s = (degree : ℕ∞) ↔
      rationalPrimeSplitsCompletely F p ∧ ∀ v : Primes, v.under (𝓞 ℚ) = p →
        v ∈ S₀ ∧ (ideleClassNormTwist χ 0).IsUnramifiedAt v ∧
          (ideleClassNormTwist χ 0).localValue v = (p.asIdeal.absNorm : ℂ) ^ s := by
  classical
  rw [reciprocalEulerProduct_over_prime_order_eq_card, ENat.natCast_inj]
  let T := overₚ(S₀, p)
  let P (v : Primes) := (ideleClassNormTwist χ 0).IsUnramifiedAt v ∧
    (v.asIdeal.absNorm : ℂ) ^ s = (ideleClassNormTwist χ 0).localValue v
  change (T.filter P).card = degree ↔ _
  obtain ⟨e, hev, hinj, hsurj⟩ := reciprocalEulerProduct_over_prime_order_le_map p S₀
  have hcard : T.card ≤ Fintype.card (p.asIdeal.primesOver (𝓞 F)) := by
    rw [← Fintype.card_coe]
    exact Fintype.card_le_of_injective e hinj
  have hnorm (H : rationalPrimeSplitsCompletely F p) (v : Primes) (hv : v.under (𝓞 ℚ) = p) :
      v.asIdeal.absNorm = p.asIdeal.absNorm := by
    have : v.asIdeal.LiesOver p.asIdeal := ⟨(congrArg HeightOneSpectrum.asIdeal hv).symm⟩
    rw [← Ideal.absNorm_pow_inertiaDeg p.asIdeal v.asIdeal, (H v hv).2, pow_one]
  constructor
  · intro heq
    have hdeg := reciprocalEulerProduct_over_prime_order_le_card_le (F := F) p
    have hT : T.filter P = T :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (heq ▸ hcard.trans hdeg)
    have hTc : T.card = degree := by rwa [hT] at heq
    have hpc : Fintype.card (p.asIdeal.primesOver (𝓞 F)) = degree :=
      le_antisymm hdeg (hTc ▸ hcard)
    have hes : Surjective e := by
      by_contra hs
      have hlt := Fintype.card_lt_of_injective_not_surjective e hinj hs
      rw [Fintype.card_coe, hTc, hpc] at hlt
      exact (lt_irrefl _ hlt)
    have hsplit : rationalPrimeSplitsCompletely F p := by
      intro v hv
      let q : p.asIdeal.primesOver (𝓞 F) :=
        ⟨v.asIdeal, v.isPrime, ⟨(congrArg HeightOneSpectrum.asIdeal hv).symm⟩⟩
      have hpos (r : p.asIdeal.primesOver (𝓞 F)) :
          1 ≤ r.val.ramificationIdx (𝓞 ℚ) * r.val.inertiaDeg (𝓞 ℚ) := by
        have := r.2.1
        have := r.2.2
        exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero
          (Ideal.ramificationIdx_pos (𝓞 ℚ) r.val).ne' (Ideal.inertiaDeg_pos r.val (𝓞 ℚ)).ne')
      have hone : q.val.ramificationIdx (𝓞 ℚ) * q.val.inertiaDeg (𝓞 ℚ) = 1 := by
        apply le_antisymm _ (hpos q)
        by_contra! hlt
        have hs := Finset.sum_lt_sum (s := Finset.univ) (fun r _ ↦ hpos r)
          ⟨q, Finset.mem_univ _, hlt⟩
        rw [← Fintype.card_eq_sum_ones, reciprocalEulerProduct_over_prime_order_le_sum,
          hpc] at hs
        exact (lt_irrefl _ hs)
      exact mul_eq_one.mp hone
    refine ⟨hsplit, fun v hv ↦ ?_⟩
    let q : p.asIdeal.primesOver (𝓞 F) :=
      ⟨v.asIdeal, v.isPrime, ⟨(congrArg HeightOneSpectrum.asIdeal hv).symm⟩⟩
    obtain ⟨a, ha⟩ := hes q
    have hav : a.val = v := HeightOneSpectrum.ext ((hev a).symm.trans (congrArg Subtype.val ha))
    have hvT : v ∈ T := hav ▸ a.property
    obtain ⟨hun, hval⟩ := (Finset.mem_filter.mp (hT.symm ▸ hvT)).2
    rw [hnorm hsplit v hv] at hval
    exact ⟨(Finset.mem_filter.mp hvT).1, hun, hval.symm⟩
  · rintro ⟨hsplit, h⟩
    have hT : T.filter P = T := by
      apply Finset.filter_eq_self.mpr
      intro v hv
      have hpv := (Finset.mem_filter.mp hv).2
      obtain ⟨-, hu, hvalue⟩ := h v hpv
      exact ⟨hu, by rw [hnorm hsplit v hpv, hvalue]⟩
    have hes := hsurj fun v hv ↦ (h v hv).1
    rw [hT, ← Fintype.card_coe, Fintype.card_of_bijective ⟨hinj, hes⟩,
      ← reciprocalEulerProduct_over_prime_order_le_sum p, Fintype.card_eq_sum_ones]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    obtain ⟨a, rfl⟩ := hes q
    obtain ⟨he1, hf1⟩ := hsplit a.val (Finset.mem_filter.mp a.property).2
    rw [hev, he1, hf1]

/-- The trivial character is unramified and has value one at every uniformizer. -/
private theorem excess_trivial_local (v : Primes) :
    (ideleClassNormTwist (1 : U𝔽) 0).IsUnramifiedAt v ∧
      (ideleClassNormTwist (1 : U𝔽) 0).localValue v = 1 := by
  have hval (u : (v.adicCompletion F)ˣ) : (ideleClassNormTwist (1 : U𝔽) 0).restrict v u = 1 := by
    rw [HeckeCharacter.restrict, MulChar.ofUnitHom_coe]
    change (1 : ℂ) * _ ^ (0 : ℂ) = 1
    simp
  have hu := HeckeCharacter.isUnramifiedAt_iff.mpr fun x ↦
    hval (Units.map (v.adicCompletionIntegers F).subtype.toMonoidHom x)
  refine ⟨hu, ?_⟩
  let val : Valuation (v.adicCompletion F) (WithZero (Multiplicative ℤ)) := Valued.v
  obtain ⟨π, hπ⟩ := val.exists_isUniformizer_of_isCyclic_of_nontrivial
  rw [hu.localValue_eq π hπ]
  exact hval (Units.mk0 π hπ.ne_zero)

/-- Paper: Remark 8.1.3.1, p. 406. The field degree is attained for some choice of
character, rational prime, selected finite places and point. -/
theorem exists_reciprocalEulerProduct_over_prime_order_eq_degree (F : Type*) [Field F]
    [NumberField F] : ∃ (χ : U𝔽) (p : RatPrimes) (S₀ : Finset Primes) (s : ℂ),
      analyticOrderAt (reciprocalPartialHeckeEulerProduct χ overₚ(S₀, p)) s = (degree : ℕ∞) := by
  classical
  rename_i K _ _ _ _
  obtain ⟨p, hp⟩ := (infinite_rational_primes_splitting_completely K).nonempty
  let toPlace (q : p.asIdeal.primesOver (𝓞 K)) : Primes :=
    ⟨q.val, q.property.1, Ideal.ne_bot_of_mem_primesOver p.ne_bot q.property⟩
  let S₀ := Finset.univ.image toPlace
  refine ⟨1, p, S₀, 0, (reciprocalEulerProduct_over_prime_order_eq_degree_iff _ _ _ _).mpr
    ⟨hp, fun v hv ↦ ?_⟩⟩
  have hvS : v ∈ S₀ := by
    let q : p.asIdeal.primesOver (𝓞 K) :=
      ⟨v.asIdeal, v.isPrime, ⟨(congrArg HeightOneSpectrum.asIdeal hv).symm⟩⟩
    exact Finset.mem_image.mpr ⟨q, Finset.mem_univ _, HeightOneSpectrum.ext rfl⟩
  simpa only [Complex.cpow_zero] using And.intro hvS (excess_trivial_local v)


open Classical in
/-- Paper: Remark 8.1.3.1, p. 406. The order is bounded by the number of selected
unramified places above the prime, which is at most the field degree. -/
theorem reciprocalEulerProduct_over_prime_order_le (χ : U𝔽) (S₀ : Finset Primes)
    (p : RatPrimes) (s : ℂ) :
    let U := overₚ(S₀, p).filter fun v ↦ (ideleClassNormTwist χ 0).IsUnramifiedAt v
    analyticOrderAt (reciprocalPartialHeckeEulerProduct χ overₚ(S₀, p)) s ≤ (U.card : ℕ∞) ∧
      (U.card : ℕ∞) ≤ (degree : ℕ∞) := by
  classical
  dsimp only
  rw [reciprocalEulerProduct_over_prime_order_eq_card]
  obtain ⟨e, -, he, -⟩ := reciprocalEulerProduct_over_prime_order_le_map p S₀
  have hcard := Fintype.card_le_of_injective e he
  rw [Fintype.card_coe] at hcard
  constructor
  · exact_mod_cast (Finset.card_le_card (fun v hv ↦
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).1, (Finset.mem_filter.mp hv).2.1⟩) :
        ((overₚ(S₀, p).filter fun v ↦ (ideleClassNormTwist χ 0).IsUnramifiedAt v ∧
          (v.asIdeal.absNorm : ℂ) ^ s = (ideleClassNormTwist χ 0).localValue v).card) ≤ _)
  · exact_mod_cast (Finset.card_filter_le _ _).trans
      (hcard.trans (reciprocalEulerProduct_over_prime_order_le_card_le (F := F) p))

open Classical in
/-- Paper: Remark 8.1.3.1, p. 406. All selected unramified places contribute to
the order precisely when their uniformizer equations hold simultaneously. -/
theorem reciprocalEulerProduct_over_prime_order_eq_card_iff (χ : U𝔽) (S₀ : Finset Primes)
    (p : RatPrimes) (s : ℂ) :
    let U := overₚ(S₀, p).filter fun v ↦ (ideleClassNormTwist χ 0).IsUnramifiedAt v
    analyticOrderAt (reciprocalPartialHeckeEulerProduct χ overₚ(S₀, p)) s = (U.card : ℕ∞) ↔
      ∀ v ∈ U, (v.asIdeal.absNorm : ℂ) ^ s = (ideleClassNormTwist χ 0).localValue v := by
  classical
  dsimp only
  rw [reciprocalEulerProduct_over_prime_order_eq_card, ENat.natCast_inj]
  have he : (overₚ(S₀, p).filter fun v ↦ (ideleClassNormTwist χ 0).IsUnramifiedAt v ∧
      (v.asIdeal.absNorm : ℂ) ^ s = (ideleClassNormTwist χ 0).localValue v) =
      ((overₚ(S₀, p).filter fun v ↦ (ideleClassNormTwist χ 0).IsUnramifiedAt v).filter
        fun v ↦ (v.asIdeal.absNorm : ℂ) ^ s = (ideleClassNormTwist χ 0).localValue v) := by
    ext v
    simp only [Finset.mem_filter, and_assoc]
  rw [he, Finset.card_filter_eq_iff]

/-- Paper: Remark 8.1.3.1, p. 406. If no selected place over p is unramified, the
reciprocal product is identically one. -/
theorem reciprocalEulerProduct_over_prime_of_ramified (χ : U𝔽) (S₀ : Finset Primes)
    (p : RatPrimes) (h : ∀ v ∈ overₚ(S₀, p), ¬(ideleClassNormTwist χ 0).IsUnramifiedAt v) (s : ℂ) :
    reciprocalPartialHeckeEulerProduct χ overₚ(S₀, p) s = 1 := by
  classical
  rw [reciprocalPartialHeckeEulerProduct]
  apply Finset.prod_eq_one
  intro v hv
  rw [finiteHeckeEulerFactor, ite_eq_right (h v hv), inv_one]

/-- Paper: Remark 8.1.3.1, p. 406.
At a completely split rational prime, the product of the reciprocal unramified factors
is a power of the rational Euler polynomial when all uniformizer values are one. -/
theorem reciprocalEulerProduct_over_split_prime (χ : U𝔽) (S₀ : Finset Primes)
    (p : RatPrimes) (hp : rationalPrimeSplitsCompletely F p)
    (hS₀ : ∀ v : Primes, v.under (𝓞 ℚ) = p → v ∈ S₀)
    (hχ : ∀ v : Primes, v.under (𝓞 ℚ) = p →
      (ideleClassNormTwist χ 0).IsUnramifiedAt v ∧ (ideleClassNormTwist χ 0).localValue v = 1)
    (s : ℂ) :
    reciprocalPartialHeckeEulerProduct χ overₚ(S₀, p) s =
      (1 - (p.asIdeal.absNorm : ℂ) ^ (-s)) ^ degree := by
  classical
  have hfac : ∀ v ∈ overₚ(S₀, p),
      (finiteHeckeEulerFactor χ v s)⁻¹ = 1 - (p.asIdeal.absNorm : ℂ) ^ (-s) := by
    intro v hv
    have hvp := (Finset.mem_filter.mp hv).2
    obtain ⟨hun, h1⟩ := hχ v hvp
    have hN : v.asIdeal.absNorm = p.asIdeal.absNorm := by
      have : v.asIdeal.LiesOver p.asIdeal := ⟨(congrArg HeightOneSpectrum.asIdeal hvp).symm⟩
      rw [← Ideal.absNorm_pow_inertiaDeg p.asIdeal v.asIdeal, (hp v hvp).2, pow_one]
    rw [finiteHeckeEulerFactor, ite_eq_left hun, inv_inv, h1, one_mul, hN]
  rw [reciprocalPartialHeckeEulerProduct, Finset.prod_congr rfl hfac, Finset.prod_const]
  congr 1
  obtain ⟨e, hev, he, hsurj⟩ := reciprocalEulerProduct_over_prime_order_le_map p S₀
  rw [← Fintype.card_coe, Fintype.card_of_bijective ⟨he, hsurj hS₀⟩,
    ← reciprocalEulerProduct_over_prime_order_le_sum p,
    Fintype.card_eq_sum_ones]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  obtain ⟨⟨w, hw⟩, rfl⟩ := hsurj hS₀ q
  obtain ⟨he1, hf1⟩ := hp w (Finset.mem_filter.mp hw).2
  rw [hev, he1, hf1]


/-- Paper: Remark 8.1.3.1, p. 407. The Dirichlet density of the completely split
rational primes is the reciprocal of the degree of the Galois closure. -/
theorem split_rationalPrimes_pos_dirichletDensity (F : Type*) [Field F] [NumberField F] :
    Tendsto (fun s : ℝ ↦
      NumberField.Set.primeIdealZetaSum {p : RatPrimes | rationalPrimeSplitsCompletely F p} s /
        NumberField.Set.primeIdealZetaSum (univ : Set RatPrimes) s) (𝓝[>] 1)
      (𝓝 (1 / (Module.finrank ℚ (IntermediateField.normalClosure ℚ F (AlgebraicClosure F)) : ℝ))) :=
  tendsto_split_primeIdealZetaSum_div F

/-- The trivial character is one on nonzero ideals. -/
private theorem splitPrimeDensity_trivialIdealValue (N : Type*) [Field N] [NumberField N]
    {I : Ideal (𝓞 N)} (hI : I ≠ ⊥) :
    heckeIdealValue (ideleClassNormTwist (1 : PontryaginDual (IdeleClassGroup (𝓞 N) N)) 0) I = 1 := by
  classical
  rw [heckeIdealValue, ite_eq_right hI]
  apply finprod_eq_one_of_forall_eq_one
  intro v
  obtain ⟨hv, he⟩ := excess_trivial_local v
  simp only [hv, ite_true, he, one_pow]

/-- The trivial Hecke logarithmic-derivative coefficients are real and nonnegative. -/
private theorem splitPrimeDensity_trivialCoefficient (N : Type*) [Field N] [NumberField N]
    (m : ℕ) :
    let a := heckeLogDerivCoefficient (ideleClassNormTwist
      (1 : PontryaginDual (IdeleClassGroup (𝓞 N) N)) 0) m
    ((a.re : ℝ) : ℂ) = a ∧ 0 ≤ a.re := by
  dsimp only
  let C := IdeleClassGroup (𝓞 N) N
  let χ := ideleClassNormTwist (1 : PontryaginDual C) 0
  let A := {I : Ideal (𝓞 N) // I ≠ ⊥ ∧ I.absNorm = m}
  have hfin : {I : Ideal (𝓞 N) | I ≠ ⊥ ∧ I.absNorm = m}.Finite :=
    (Ring.HasFiniteQuotients.finite_absNorm_eq (S := 𝓞 N) m).subset fun _ h ↦ h.2
  let : Finite A := hfin.to_subtype
  let : Fintype A := Fintype.ofFinite _
  change ((heckeLogDerivCoefficient χ m).re : ℂ) = _ ∧ 0 ≤ _
  rw [heckeLogDerivCoefficient, finsum_eq_sum_of_fintype]
  have hf (I : A) : heckeIdealVonMangoldt χ I.val = (idealVonMangoldt I.val : ℂ) := by
    rw [heckeIdealVonMangoldt, splitPrimeDensity_trivialIdealValue N I.property.1, one_mul]
  simp_rw [hf, ← Complex.ofReal_sum, Complex.ofReal_re]
  refine ⟨trivial, Finset.sum_nonneg fun I _ ↦ ?_⟩
  unfold idealVonMangoldt
  split_ifs
  · exact Real.log_natCast_nonneg _
  · exact le_rfl

/-- A simple pole at one gives the continuous boundary function for Wiener–Ikehara. -/
private theorem splitPrimeDensity_logDeriv_continuous (L : ℂ → ℂ)
    (hL : MeromorphicNFOn L univ) (h₁ : meromorphicOrderAt L 1 = -1)
    (h₀ : ∀ s : ℂ, 1 ≤ s.re → s ≠ 1 → meromorphicOrderAt L s = 0) :
    ∃ G : ℂ → ℂ, ContinuousOn G {s | 1 ≤ s.re} ∧
      ∀ s, 1 < s.re → G s = -logDeriv L s - 1 / (s - 1) := by
  classical
  obtain ⟨g, hga, hg₀, hLg⟩ :=
    (meromorphicOrderAt_eq_int_iff (hL (mem_univ (1 : ℂ))).meromorphicAt).mp h₁
  let H (s : ℂ) : ℂ := -logDeriv L s - 1 / (s - 1)
  let G := Function.update H 1 (-logDeriv g 1)
  have hH : H =ᶠ[𝓝[≠] 1] fun s ↦ -logDeriv g s := by
    have he := logDeriv_congr_nhdsNE hLg
    filter_upwards [he, hga.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
      (hga.continuousAt.eventually_ne hg₀).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
      with z hz hgz hgn hne
    change z ≠ 1 at hne
    have hd : DifferentiableAt ℂ (fun w : ℂ ↦ w - 1) z := by fun_prop
    rw [show H z = -logDeriv L z - 1 / (z - 1) from rfl, hz]
    have hfun : (fun w : ℂ ↦ (w - 1) ^ (-1 : ℤ) • g w) =
        (fun w : ℂ ↦ (w - 1) ^ (-1 : ℤ)) * g := by
      ext w
      rw [smul_eq_mul]
      rfl
    rw [hfun, logDeriv_mul (f := fun w : ℂ ↦ (w - 1) ^ (-1 : ℤ)) (g := g) z (zpow_ne_zero _ (sub_ne_zero.mpr hne)) hgn
      (hd.zpow (Or.inl (sub_ne_zero.mpr hne))) hgz.differentiableAt,
      logDeriv_fun_zpow hd]
    simp only [Int.cast_neg, Int.cast_one]
    have hder : deriv (fun w : ℂ ↦ w - 1) z = 1 := ((hasDerivAt_id z).sub_const 1).deriv
    rw [logDeriv_apply, hder]
    ring
  refine ⟨G, fun z hz ↦ ?_, fun z hz ↦ Function.update_of_ne
    (by rintro rfl; simp at hz) _ _⟩
  by_cases hne : z = 1
  · subst z
    have heq : G =ᶠ[𝓝 (1 : ℂ)] fun s ↦ -logDeriv g s := by
      rw [← nhdsNE_sup_pure]
      change ∀ᶠ z in 𝓝[≠] (1 : ℂ) ⊔ pure 1, G z = -logDeriv g z
      rw [Filter.eventually_sup]
      exact ⟨by
        filter_upwards [hH, self_mem_nhdsWithin] with s hs hne
        exact (Function.update_of_ne hne _ _).trans hs,
        by simp [G]⟩
    exact (((hga.deriv.continuousAt.div hga.continuousAt hg₀).neg :
      ContinuousAt (fun s ↦ -logDeriv g s) 1).congr heq.symm).continuousWithinAt
  · have hn := h₀ z hz hne
    have hnf := hL (mem_univ z)
    have hLa := hnf.meromorphicOrderAt_nonneg_iff_analyticAt.mp hn.ge
    have hLn := hnf.meromorphicOrderAt_eq_zero_iff.mp hn
    have hcont : ContinuousAt H z :=
      (hLa.deriv.continuousAt.div hLa.continuousAt hLn).neg.sub
        (continuousAt_const.div (continuousAt_id.sub continuousAt_const) (sub_ne_zero.mpr hne))
    exact (hcont.congr (by
      filter_upwards [eventually_ne_nhds hne] with s hs
      exact (Function.update_of_ne hs _ _).symm)).continuousWithinAt

/-- Group the ideal logarithmic-derivative series by absolute norm. -/
private theorem splitPrimeDensity_logDeriv_series (χ : U𝔽) (L : ℂ → ℂ)
    (hL : MeromorphicNFOn L univ) (hSeries : ∀ s : {z : ℂ | 1 < z.re}, L s = finiteHeckeL χ s)
    (w : ℂ) (hw : 1 < w.re) :
    LSeriesHasSum (heckeLogDerivCoefficient (ideleClassNormTwist χ 0)) w (-logDeriv L w) := by
  classical
  have hf := (finiteHeckeL_logDeriv_hasSum_ideals χ L hL hSeries ⟨w, hw⟩).2.2.neg
  simp only [neg_div, neg_neg] at hf
  have hg := hf.tsum_fiberwise (fun I : {I : Ideal (𝓞 F) // I ≠ ⊥} ↦ I.val.absNorm)
  refine hg.congr_fun fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · have : IsEmpty ↑((fun I : {I : Ideal (𝓞 F) // I ≠ ⊥} ↦ I.val.absNorm) ⁻¹' {0}) :=
      ⟨fun b ↦ b.val.property (Ideal.absNorm_eq_zero_iff.mp b.property)⟩
    rw [tsum_empty, LSeries.term_zero]
  · let S := {I : Ideal (𝓞 F) // I ≠ ⊥ ∧ I.absNorm = n}
    have hfin : {I : Ideal (𝓞 F) | I ≠ ⊥ ∧ I.absNorm = n}.Finite :=
      (Ring.HasFiniteQuotients.finite_absNorm_eq (S := 𝓞 F) n).subset fun _ h ↦ h.2
    have : Finite S := hfin.to_subtype
    have : Fintype S := Fintype.ofFinite _
    let e : ↑((fun I : {I : Ideal (𝓞 F) // I ≠ ⊥} ↦ I.val.absNorm) ⁻¹' {n}) ≃ S :=
      { toFun := fun b ↦ ⟨b.val.val, b.val.property, b.property⟩
        invFun := fun I ↦ ⟨⟨I.val, I.property.1⟩, I.property.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [← e.symm.tsum_eq, tsum_fintype, LSeries.term_of_ne_zero hn, heckeLogDerivCoefficient,
      finsum_eq_sum_of_fintype, Finset.sum_div]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    change _ = _ / ((I.val.absNorm : ℕ) : ℂ) ^ w
    rw [I.property.2]
    rfl

/-- Weighted prime-ideal counts follow from the logarithmic derivative on the one line. -/
private theorem splitPrimeDensity_weighted (N : Type*) [Field N] [NumberField N] :
    Tendsto (fun x : ℝ ↦ (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊ with n.Prime,
      (heckeLogDerivCoefficient (ideleClassNormTwist
        (1 : PontryaginDual (IdeleClassGroup (𝓞 N) N)) 0) n).re) / x) atTop (𝓝 1) := by
  classical
  let χ : PontryaginDual (IdeleClassGroup (𝓞 N) N) := 1
  obtain ⟨Λ, hΛ, hΛeq⟩ := completedHeckeL_exists_continuation χ
  let D : ℂ → ℂ := (heckeGammaFactor χ)⁻¹ * Λ
  have hD : MeromorphicOn D univ := fun z hz ↦
    ((differentiable_inv_heckeGammaFactor χ).analyticAt z).meromorphicAt.mul (hΛ hz).meromorphicAt
  let L := toMeromorphicNFOn D univ
  have hL := meromorphicNFOn_toMeromorphicNFOn D (univ : Set ℂ)
  have horder (z : ℂ) (hz : 0 < z.re) : meromorphicOrderAt L z = meromorphicOrderAt Λ z := by
    rw [show L = toMeromorphicNFOn D univ from rfl, meromorphicOrderAt_toMeromorphicNFOn hD (mem_univ z)]
    exact meromorphicOrderAt_mul_of_ne_zero
      ((differentiable_inv_heckeGammaFactor χ).analyticAt z)
      (inv_ne_zero (heckeGammaFactor_ne_zero_of_re_pos χ hz))
  have hL_eq (s : {z : ℂ | 1 < z.re}) : L s = finiteHeckeL χ s := by
    have hγ := heckeGammaFactor_ne_zero_of_re_pos χ (zero_lt_one.trans s.property)
    have hNF : MeromorphicNFAt D s :=
      (meromorphicNFAt_mul_iff_right ((differentiable_inv_heckeGammaFactor χ).analyticAt s)
        (inv_ne_zero hγ)).2 (hΛ (mem_univ _))
    rw [show L = toMeromorphicNFOn D univ from rfl, toMeromorphicNFOn_eq_toMeromorphicNFAt hD (mem_univ _),
      toMeromorphicNFAt_eq_self.mpr hNF]
    simp [D, hΛeq s, completedHeckeL, finiteHeckeL, hγ]
  have h₁ : meromorphicOrderAt L 1 = -1 :=
    (horder 1 (by simp)).trans (completedHeckeL_one_order_one Λ hΛ hΛeq)
  have h₀ (z : ℂ) (hz : 1 ≤ z.re) (hn : z ≠ 1) : meromorphicOrderAt L z = 0 := by
    have hpos : 0 < z.re := zero_lt_one.trans_le hz
    rw [horder z hpos]
    refine le_antisymm (le_of_not_gt fun h ↦ (not_lt_of_ge hz)
      (completedHeckeL_continuation_zeros χ Λ hΛ hΛeq hpos h)) ?_
    have hn₀ : z ≠ 0 := by
      intro he
      have hz₀ : z.re = 0 := by rw [he, Complex.zero_re]
      exact hpos.ne' hz₀
    exact (completedHeckeL_one_analyticOnNhd Λ hΛ hΛeq z
      (by simp [hn, hn₀])).meromorphicOrderAt_nonneg
  obtain ⟨G, hG, hGeq⟩ := splitPrimeDensity_logDeriv_continuous L hL h₁ h₀
  let b (n : ℕ) : ℝ := (heckeLogDerivCoefficient (ideleClassNormTwist χ 0) n).re
  have hb (n : ℕ) : 0 ≤ b n := (splitPrimeDensity_trivialCoefficient N n).2
  have hb' (n : ℕ) : (b n : ℂ) = heckeLogDerivCoefficient (ideleClassNormTwist χ 0) n :=
    (splitPrimeDensity_trivialCoefficient N n).1
  have hbound (n : ℕ) : ∑ j ∈ Finset.range n, b j ≤ ((Module.finrank ℚ N : ℝ) * (Real.log 4 + 4)) * n := by
    -- Compare pointwise with the rational von Mangoldt function.
    calc
      _ ≤ ∑ j ∈ Finset.range n, (Module.finrank ℚ N : ℝ) * ArithmeticFunction.vonMangoldt j :=
        Finset.sum_le_sum fun j _ ↦ (Complex.re_le_norm _).trans (heckeLogDerivCoefficient_le_vonMangoldt χ j)
      _ = (Module.finrank ℚ N : ℝ) * ∑ j ∈ Finset.range n, ArithmeticFunction.vonMangoldt j := by rw [Finset.mul_sum]
      _ ≤ (Module.finrank ℚ N : ℝ) * Chebyshev.psi n := by
        gcongr
        rw [Chebyshev.psi]
        simp only [Nat.floor_natCast]
        -- Extend the range by its endpoint, and discard the term at zero.
        have hψ : ∑ j ∈ Finset.Ioc 0 n, ArithmeticFunction.vonMangoldt j =
            ∑ j ∈ Finset.range (n + 1), ArithmeticFunction.vonMangoldt j := by
          rw [Nat.range_eq_Icc_zero_sub_one _ (by omega), Nat.add_sub_cancel,
            ← Finset.add_sum_Ioc_eq_sum_Icc (by omega : 0 ≤ n)]
          simp
        rw [hψ]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
          (fun _ _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg)
      _ ≤ _ := by
        rw [mul_assoc]
        gcongr
        exact Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg _)
  have hall := WienerIkehara.tendsto_sum_div hbound hG
    (fun s hs ↦ by
      rw [hGeq s hs]
      change -logDeriv L s - 1 / (s - 1) = LSeries (fun n ↦ (b n : ℂ)) s - 1 / (s - 1)
      rw [funext hb', (splitPrimeDensity_logDeriv_series χ L hL hL_eq s hs).LSeries_eq])
    hb
  have hb₀ : b 0 = 0 := by
    apply le_antisymm _ (hb 0)
    exact (Complex.re_le_norm _).trans (by simpa using heckeLogDerivCoefficient_le_vonMangoldt χ 0)
  have htail : Tendsto (fun x : ℝ ↦ (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊ with ¬n.Prime, b n) / x)
      atTop (𝓝 0) := by
    have hu := (Chebyshev.isLittleO_psi_sub_theta_id.tendsto_div_nhds_zero).const_mul
      (Module.finrank ℚ N : ℝ)
    rw [mul_zero] at hu
    refine squeeze_zero' ?_ ?_ hu
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
      exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ hb _) hx
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
      simp only [Pi.sub_apply, id_eq]
      rw [← mul_div_assoc, Chebyshev.psi_sub_theta_eq_sum_not_prime, Finset.mul_sum]
      exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun n _ ↦
        (Complex.re_le_norm _).trans (heckeLogDerivCoefficient_le_vonMangoldt χ n)) hx
  convert hall.sub htail using 1
  · funext x
    rw [← Finset.add_sum_Ioc_eq_sum_Icc (Nat.zero_le _), hb₀, zero_add,
      ← Finset.sum_filter_add_sum_filter_not (s := Finset.Ioc 0 ⌊x⌋₊) Nat.Prime b, add_div, add_sub_cancel_right]
  · simp
/-- Norm identifies height-one ideals of the rational integers with natural primes. -/
private def splitPrimeDensity_normEquiv : RatPrimes ≃ {n : ℕ // n.Prime} := by
  classical
  have norm_eq (v : RatPrimes) : v.asIdeal = Ideal.span {(v.asIdeal.absNorm : 𝓞 ℚ)} := by
    obtain ⟨n, hn⟩ := RatRingOfIntegers.exists_eq_span_natCast v.asIdeal
    have hnorm := congrArg Ideal.absNorm hn
    rw [RatRingOfIntegers.absNorm_span_natCast] at hnorm
    rw [hnorm]
    exact hn
  have hn (v : RatPrimes) : v.asIdeal.absNorm.Prime := by
    have hp : (Ideal.span {(v.asIdeal.absNorm : 𝓞 ℚ)}).IsPrime := norm_eq v ▸ v.isPrime
    exact RatRingOfIntegers.prime_natCast_iff.mp ((Ideal.span_singleton_prime
      (RatRingOfIntegers.natCast_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr v.ne_bot))).mp hp)
  let mk (n : {n : ℕ // n.Prime}) : RatPrimes :=
    ⟨Ideal.span {(n.val : 𝓞 ℚ)},
      (Ideal.span_singleton_prime (RatRingOfIntegers.natCast_ne_zero n.property.ne_zero)).mpr
        (RatRingOfIntegers.prime_natCast_iff.mpr n.property),
      Ideal.span_singleton_eq_bot.not.mpr (RatRingOfIntegers.natCast_ne_zero n.property.ne_zero)⟩
  exact ⟨fun v ↦ ⟨v.asIdeal.absNorm, hn v⟩, mk,
    fun v ↦ HeightOneSpectrum.ext (norm_eq v).symm,
    fun n ↦ Subtype.ext (RatRingOfIntegers.absNorm_span_natCast n.val)⟩

/-- Outside the primes below the different, the ramification indices are one. -/
private theorem splitPrimeDensity_finiteRamified (N : Type*) [Field N] [NumberField N] :
    ∃ R : Finset ℕ, ∀ p : RatPrimes, p.asIdeal.absNorm ∉ R →
      ∀ v : HeightOneSpectrum (𝓞 N), v.under (𝓞 ℚ) = p → v.asIdeal.ramificationIdx (𝓞 ℚ) = 1 := by
  classical
  let d := differentIdeal (𝓞 ℚ) (𝓞 N)
  have hd : d ≠ 0 := differentIdeal_ne_bot
  let T := (Ideal.finite_factors hd).toFinset
  refine ⟨T.image (fun v ↦ (v.under (𝓞 ℚ)).asIdeal.absNorm), fun p hp v hv ↦ ?_⟩
  have hn : ¬ v.asIdeal ∣ d := fun h ↦ hp (Finset.mem_image.mpr
    ⟨v, (Ideal.finite_factors hd).mem_toFinset.mpr h, congrArg (Ideal.absNorm ∘ HeightOneSpectrum.asIdeal) hv⟩)
  let : Algebra.IsUnramifiedAt (𝓞 ℚ) v.asIdeal := not_dvd_differentIdeal_iff.mp hn
  exact v.asIdeal.ramificationIdx_eq_one (𝓞 ℚ)

open Classical in
/-- At a rational prime norm, the trivial coefficient is the weighted count of degree-one
places above that prime. -/
private theorem splitPrimeDensity_coefficient (N : Type*) [Field N] [NumberField N] [IsGalois ℚ N]
    (p : RatPrimes) (hp : ∀ v : HeightOneSpectrum (𝓞 N), v.under (𝓞 ℚ) = p →
      v.asIdeal.ramificationIdx (𝓞 ℚ) = 1) :
    let a := heckeLogDerivCoefficient (ideleClassNormTwist
      (1 : PontryaginDual (IdeleClassGroup (𝓞 N) N)) 0) p.asIdeal.absNorm
    a.re = if rationalPrimeSplitsCompletely N p then Module.finrank ℚ N * Real.log p.asIdeal.absNorm else 0 := by
  classical
  dsimp only
  let C := IdeleClassGroup (𝓞 N) N
  let χ := ideleClassNormTwist (1 : PontryaginDual C) 0
  let n := p.asIdeal.absNorm
  have hn : n.Prime := (splitPrimeDensity_normEquiv p).property
  let A := {I : Ideal (𝓞 N) // I ≠ ⊥ ∧ I.absNorm = n}
  have hfin : {I : Ideal (𝓞 N) | I ≠ ⊥ ∧ I.absNorm = n}.Finite :=
    (Ring.HasFiniteQuotients.finite_absNorm_eq (S := 𝓞 N) n).subset fun _ h ↦ h.2
  let : Finite A := hfin.to_subtype
  let : Fintype A := Fintype.ofFinite _
  change (heckeLogDerivCoefficient χ n).re = _
  rw [heckeLogDerivCoefficient, finsum_eq_sum_of_fintype]
  have hf (I : A) : heckeIdealVonMangoldt χ I.val = (idealVonMangoldt I.val : ℂ) := by
    rw [heckeIdealVonMangoldt, splitPrimeDensity_trivialIdealValue N I.property.1, one_mul]
  simp only [hf, ← Complex.ofReal_sum, Complex.ofReal_re]
  rw [← Finset.sum_filter_ne_zero]
  let U := Finset.univ.filter fun I : A ↦ idealVonMangoldt I.val ≠ 0
  have hsupport (I : U) : ∃ v : HeightOneSpectrum (𝓞 N), v.asIdeal = I.val.val ∧
      v.under (𝓞 ℚ) = p ∧ v.asIdeal.inertiaDeg (𝓞 ℚ) = 1 := by
    have hi := (Finset.mem_filter.mp I.property).2
    unfold idealVonMangoldt at hi
    split_ifs at hi with h
    · obtain ⟨v, k, hk, hv⟩ := h
      let q := v.under (𝓞 ℚ)
      have : v.asIdeal.LiesOver q.asIdeal := ⟨rfl⟩
      let f := v.asIdeal.inertiaDeg (𝓞 ℚ)
      have hpower : q.asIdeal.absNorm ^ (f * k) = n := by
        rw [pow_mul, Ideal.absNorm_pow_inertiaDeg q.asIdeal v.asIdeal, ← map_pow, ← hv]
        exact I.val.property.2
      obtain ⟨he, hfk⟩ := hn.pow_eq_iff.mp hpower
      obtain ⟨hf', hk'⟩ := mul_eq_one.mp hfk
      have hq : q = p :=
        splitPrimeDensity_normEquiv.injective (Subtype.ext he)
      exact ⟨v, by simpa only [hk', pow_one] using hv.symm, hq, hf'⟩
    · exact (hi rfl).elim
  split_ifs with hs
  · let e : p.asIdeal.primesOver (𝓞 N) → U := fun q ↦ by
      let w : HeightOneSpectrum (𝓞 N) :=
        ⟨q.val, q.property.1, Ideal.ne_bot_of_mem_primesOver p.ne_bot q.property⟩
      have hw : w.under (𝓞 ℚ) = p := HeightOneSpectrum.ext q.property.2.over.symm
      have hnorm : q.val.absNorm = n := by
        rw [← Ideal.absNorm_pow_inertiaDeg p.asIdeal q.val, (hs w hw).2, pow_one]
      refine ⟨⟨q.val, w.ne_bot, hnorm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      have hv : idealVonMangoldt q.val = Real.log n := by
        rw [← hnorm, ← idealVonMangoldt_prime_pow w (k := 1) (by decide), pow_one]
      rw [hv]
      exact (Real.log_pos (by exact_mod_cast hn.one_lt)).ne'
    have he : Bijective e := by
      refine ⟨fun q r h ↦ Subtype.ext (congrArg (fun I : U ↦ I.val.val) h), fun I ↦ ?_⟩
      obtain ⟨v, hv, hvp, -⟩ := hsupport I
      let q : p.asIdeal.primesOver (𝓞 N) :=
        ⟨v.asIdeal, v.isPrime, ⟨(congrArg HeightOneSpectrum.asIdeal hvp).symm⟩⟩
      exact ⟨q, Subtype.ext (Subtype.ext hv)⟩
    rw [← Finset.sum_attach U]
    change (∑ I : U, idealVonMangoldt I.val.val) = _
    rw [← Fintype.sum_equiv (Equiv.ofBijective e he)
      (fun q ↦ idealVonMangoldt (e q).val.val) _ (fun _ ↦ rfl)]
    have hsum := Ideal.sum_ramification_inertia_eq_finrank p.asIdeal (𝓞 N)
    rw [← IsFractionRing.finrank_eq (𝓞 ℚ) ℚ (𝓞 N) N] at hsum
    have hcard : Fintype.card (p.asIdeal.primesOver (𝓞 N)) = Module.finrank ℚ N := by
      rw [← hsum, Fintype.card_eq_sum_ones]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      let w : HeightOneSpectrum (𝓞 N) :=
        ⟨q.val, q.property.1, Ideal.ne_bot_of_mem_primesOver p.ne_bot q.property⟩
      obtain ⟨he, hf⟩ := hs w (HeightOneSpectrum.ext q.property.2.over.symm)
      change 1 = w.asIdeal.ramificationIdx (𝓞 ℚ) * w.asIdeal.inertiaDeg (𝓞 ℚ)
      rw [he, hf]
    have heval (q : p.asIdeal.primesOver (𝓞 N)) : idealVonMangoldt (e q).val.val = Real.log n := by
      let w : HeightOneSpectrum (𝓞 N) :=
        ⟨q.val, q.property.1, Ideal.ne_bot_of_mem_primesOver p.ne_bot q.property⟩
      have hw : w.under (𝓞 ℚ) = p := HeightOneSpectrum.ext q.property.2.over.symm
      change idealVonMangoldt w.asIdeal = Real.log n
      rw [← pow_one w.asIdeal, idealVonMangoldt_prime_pow w (k := 1) (by decide),
        ← Ideal.absNorm_pow_inertiaDeg p.asIdeal w.asIdeal, (hs w hw).2, pow_one]
    simp only [heval, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, n]
  · have hU : U = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro I hI
      obtain ⟨v, -, hv, hf⟩ := hsupport ⟨I, hI⟩
      apply hs
      intro w hw
      refine ⟨hp w hw, ?_⟩
      let : v.asIdeal.LiesOver p.asIdeal := ⟨(congrArg HeightOneSpectrum.asIdeal hv).symm⟩
      let : w.asIdeal.LiesOver p.asIdeal := ⟨(congrArg HeightOneSpectrum.asIdeal hw).symm⟩
      rw [Ideal.inertiaDeg_eq_of_isGaloisGroup p.asIdeal w.asIdeal v.asIdeal (N ≃ₐ[ℚ] N), hf]
    change ∑ I ∈ U, idealVonMangoldt I.val = 0
    rw [hU, Finset.sum_empty]

open Classical in
/-- The finite ramified set contributes a bounded error to the weighted split-prime
count. -/
private theorem splitPrimeDensity_weighted_split (N : Type*) [Field N] [NumberField N]
    [IsGalois ℚ N] :
    let P (n : ℕ) := ∃ p : RatPrimes, p.asIdeal.absNorm = n ∧ rationalPrimeSplitsCompletely N p
    Tendsto (fun x : ℝ ↦ (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊ with n.Prime ∧ P n, Real.log n) / x)
      atTop (𝓝 (1 / (Module.finrank ℚ N : ℝ))) := by
  classical
  dsimp only
  let P (n : ℕ) := ∃ p : RatPrimes, p.asIdeal.absNorm = n ∧ rationalPrimeSplitsCompletely N p
  let χ : PontryaginDual (IdeleClassGroup (𝓞 N) N) := 1
  let b (n : ℕ) : ℝ := (heckeLogDerivCoefficient (ideleClassNormTwist χ 0) n).re
  let d : ℝ := Module.finrank ℚ N
  have hd : d ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  obtain ⟨R, hR⟩ := splitPrimeDensity_finiteRamified N
  let c (n : ℕ) : ℝ := if P n then d * Real.log n else 0
  have hgood (n : ℕ) (hn : n.Prime) (h : n ∉ R) : b n = c n := by
    let p := splitPrimeDensity_normEquiv.symm ⟨n, hn⟩
    have hpn : p.asIdeal.absNorm = n :=
      congrArg Subtype.val (splitPrimeDensity_normEquiv.apply_symm_apply ⟨n, hn⟩)
    have he := splitPrimeDensity_coefficient N p (hR p (hpn.symm ▸ h))
    have hc : rationalPrimeSplitsCompletely N p ↔ P n := by
      constructor
      · exact fun hp ↦ ⟨p, hpn, hp⟩
      · rintro ⟨q, hqn, hq⟩
        have hqp := splitPrimeDensity_normEquiv.injective (Subtype.ext (hqn.trans hpn.symm))
        exact hqp ▸ hq
    rw [hc, hpn] at he
    exact he
  have hdnn : 0 ≤ d := Nat.cast_nonneg _
  have hpoint (n : ℕ) (hn : n.Prime) : ‖b n - c n‖ ≤ d * Real.log n := by
    have hb₀ := (splitPrimeDensity_trivialCoefficient N n).2
    have hb₁ := (Complex.re_le_norm _).trans (heckeLogDerivCoefficient_le_vonMangoldt χ n)
    rw [ArithmeticFunction.vonMangoldt_apply_prime hn] at hb₁
    have hc₀ : 0 ≤ c n := by dsimp [c]; split <;> positivity
    have hc₁ : c n ≤ d * Real.log n := by
      dsimp [c]
      split
      · exact le_rfl
      · exact mul_nonneg hdnn (Real.log_natCast_nonneg n)
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith, by linarith⟩
  let E (x : ℝ) := ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊ with n.Prime, (b n - c n)
  have herror (x : ℝ) : ‖E x‖ ≤ ∑ n ∈ R, d * Real.log n := by
    let T := (Finset.Ioc 0 ⌊x⌋₊).filter Nat.Prime
    have he : E x = ∑ n ∈ T ∩ R, (b n - c n) := by
      change ∑ n ∈ T, (b n - c n) = _
      symm
      apply Finset.sum_subset Finset.inter_subset_left
      intro n hn hn'
      have hprime := (Finset.mem_filter.mp hn).2
      exact sub_eq_zero.mpr (hgood n hprime (fun h ↦ hn' (Finset.mem_inter.mpr ⟨hn, h⟩)))
    rw [he]
    exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun n hn ↦
      hpoint n (Finset.mem_filter.mp (Finset.mem_inter.mp hn).1).2).trans
      (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun _ _ _ ↦ by positivity)))
  have hlim : Tendsto (fun x ↦ E x / x) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_
      (show Tendsto (fun x : ℝ ↦ (∑ n ∈ R, d * Real.log n) / x) atTop (𝓝 0) from by
        simpa only [div_eq_mul_inv, mul_zero] using
          (tendsto_inv_atTop_zero : Tendsto (fun x : ℝ ↦ x⁻¹) atTop (𝓝 0)).const_mul
            (∑ n ∈ R, d * Real.log n))
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    rw [norm_div, Real.norm_of_nonneg hx]
    exact div_le_div_of_nonneg_right (herror x) hx
  have hmain := ((splitPrimeDensity_weighted N).sub hlim).div_const d
  rw [sub_zero] at hmain
  change Tendsto (fun x : ℝ ↦ (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊ with n.Prime ∧ P n, Real.log n) / x)
    atTop (𝓝 (1 / d))
  refine hmain.congr fun x ↦ ?_
  change ((∑ n ∈ Finset.Ioc 0 ⌊x⌋₊ with n.Prime, b n) / x - E x / x) / d = _
  rw [← sub_div]
  dsimp only [E]
  rw [Finset.sum_sub_distrib, sub_sub_cancel]
  have hsum : ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊ with n.Prime, c n =
      d * ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊ with n.Prime ∧ P n, Real.log n := by
    simp only [c, Finset.mul_sum, ← Finset.filter_filter, Finset.sum_filter, mul_ite, mul_zero]
  rw [hsum, mul_div_assoc, mul_div_cancel_left₀ _ hd]

/-- Transfer rational prime counts through the norm equivalence. -/
private theorem splitPrimeDensity_count (P : RatPrimes → Prop) (x : ℕ) :
    open Classical in
    {p : RatPrimes | p.asIdeal.absNorm ≤ x ∧ P p}.ncard =
      ((Finset.Ioc 0 x).filter fun n ↦ n.Prime ∧
        ∃ p : RatPrimes, p.asIdeal.absNorm = n ∧ P p).card := by
  classical
  let T := (Finset.Ioc 0 x).filter fun n ↦ n.Prime ∧
    ∃ p : RatPrimes, p.asIdeal.absNorm = n ∧ P p
  rw [← Set.ncard_coe_finset T]
  apply Set.BijOn.ncard_eq (f := fun p : RatPrimes ↦ p.asIdeal.absNorm)
  refine ⟨?_, ?_, ?_⟩
  · rintro p ⟨hx, hp⟩
    have hprime := (splitPrimeDensity_normEquiv p).property
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hprime.pos, hx⟩, hprime, p, rfl, hp⟩
  · exact fun p _ q _ h ↦ splitPrimeDensity_normEquiv.injective (Subtype.ext h)
  · intro n hn
    obtain ⟨hm, -, p, he, hp⟩ := Finset.mem_filter.mp hn
    exact ⟨p, ⟨he.symm ▸ (Finset.mem_Ioc.mp hm).2, hp⟩, he⟩

/-- Paper: Remark 8.1.3.1, p. 407. Rational primes splitting completely in a Galois
number field have natural density the reciprocal of its degree. This applies to the
Galois closure of the class field cut out by the finite-order character. -/
theorem split_rationalPrimes_naturalDensity (N : Type*) [Field N] [NumberField N]
    [IsGalois ℚ N] :
    Tendsto (fun x : ℕ ↦
      (({p : RatPrimes | p.asIdeal.absNorm ≤ x ∧ rationalPrimeSplitsCompletely N p}.ncard : ℕ) : ℝ) /
        ({p : RatPrimes | p.asIdeal.absNorm ≤ x}.ncard : ℝ)) atTop
      (𝓝 (1 / (Module.finrank ℚ N : ℝ))) := by
  classical
  let P (n : ℕ) := ∃ p : RatPrimes, p.asIdeal.absNorm = n ∧ rationalPrimeSplitsCompletely N p
  have hnum := (splitPrimeDensity_weighted_split N).add
    (Chebyshev.isLittleO_card_prime_with_mul_log_sum_prime_log_with P).tendsto_div_nhds_zero
  rw [add_zero] at hnum
  have hn : Tendsto (fun x : ℝ ↦ ((Finset.Ioc 0 ⌊x⌋₊).filter
      (fun n ↦ n.Prime ∧ P n)).card * Real.log x / x) atTop
      (𝓝 (1 / (Module.finrank ℚ N : ℝ))) := hnum.congr (by
    intro x
    simp only [id_eq]
    rw [← add_div, add_sub_cancel])
  have hden := Chebyshev.tendsto_theta_div_atTop.add
    (Chebyshev.isLittleO_primeCounting_mul_log_sub_theta).tendsto_div_nhds_zero
  rw [add_zero] at hden
  have hd : Tendsto (fun x : ℝ ↦ (Nat.primeCounting ⌊x⌋₊ : ℝ) * Real.log x / x)
      atTop (𝓝 1) := hden.congr (by intro x; simp only [id_eq]; rw [← add_div, add_sub_cancel])
  have h := (hn.div hd one_ne_zero).comp tendsto_natCast_atTop_atTop
  rw [div_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
  simp only [Function.comp_apply, Pi.div_apply, Nat.floor_natCast]
  rw [splitPrimeDensity_count]
  have heq : {p : RatPrimes | p.asIdeal.absNorm ≤ n}.ncard = Nat.primeCounting n := by
    have h := splitPrimeDensity_count (fun _ ↦ True) n
    have ht : (Finset.Ioc 0 n).filter (fun k ↦ k.Prime ∧ ∃ p : RatPrimes, p.asIdeal.absNorm = k ∧ True) =
        n.primesLE := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_Ioc, Nat.mem_primesLE, and_true]
      exact ⟨fun ⟨⟨_, hle⟩, hp, _⟩ ↦ ⟨hle, hp⟩, fun ⟨hle, hp⟩ ↦
        ⟨⟨hp.pos, hle⟩, hp, splitPrimeDensity_normEquiv.symm ⟨k, hp⟩,
          congrArg Subtype.val (splitPrimeDensity_normEquiv.apply_symm_apply ⟨k, hp⟩)⟩⟩
    rw [ht, Nat.primesLE_card_eq_primeCounting] at h
    simpa only [and_true] using h
  rw [heq]
  have hn' : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  let a : ℝ := ((Finset.Ioc 0 n).filter (fun k ↦ k.Prime ∧ P k)).card
  let b : ℝ := n.primeCounting
  let t : ℝ := Real.log n / n
  have ht : t ≠ 0 := div_ne_zero (Real.log_pos hn').ne' (ne_of_gt (zero_lt_one.trans hn'))
  change (a * Real.log n / n) / (b * Real.log n / n) = a / b
  calc
    _ = (a * t) / (b * t) := congrArg₂ (· / ·) (mul_div_assoc _ _ _) (mul_div_assoc _ _ _)
    _ = _ := mul_div_mul_right a b ht

/-- Paper: Remark 8.1.3.1, p. 407. A finite place splits completely in the class field
of `χ₀` exactly when `χ₀` is unramified there with uniformizer value one. The rational
primes splitting completely in its normal closure `N` have natural density `1 / [N : ℚ]`,
and each gives the shifted Euler identity for every selection containing all places above it. -/
theorem split_classField_primes_density_and_eulerProduct (χ₀ : U𝔽) (hχ₀ : IsOfFinOrder χ₀) :
    ∃ (E : IntermediateField F (AlgebraicClosure F)) (hfin : FiniteDimensional F E),
      letI := hfin
      IsAbelianGalois F E ∧
      (∀ v : Primes, (∀ w : v.asIdeal.primesOver (𝓞 E),
          w.val.ramificationIdx (𝓞 F) = 1 ∧ w.val.inertiaDeg (𝓞 F) = 1) ↔
        (ideleClassNormTwist χ₀ 0).IsUnramifiedAt v ∧ (ideleClassNormTwist χ₀ 0).localValue v = 1) ∧
      ∀ (N : Type _) [Field N] [NumberField N] [IsNormalClosure ℚ E N],
        Tendsto (fun n : ℕ ↦
          (({p : RatPrimes | p.asIdeal.absNorm ≤ n ∧ rationalPrimeSplitsCompletely N p}.ncard : ℕ) : ℝ) /
            ({p : RatPrimes | p.asIdeal.absNorm ≤ n}.ncard : ℝ)) atTop
          (𝓝 (1 / (Module.finrank ℚ N : ℝ))) ∧
        ∀ (p : RatPrimes), rationalPrimeSplitsCompletely N p →
          rationalPrimeSplitsCompletely F p ∧
          (∀ v : Primes, v.under (𝓞 ℚ) = p →
            (ideleClassNormTwist χ₀ 0).IsUnramifiedAt v ∧ (ideleClassNormTwist χ₀ 0).localValue v = 1) ∧
          ∀ (χ : U𝔽) (x : ℝ),
            ideleClassNormTwist χ 0 = ideleClassNormTwist χ₀ ((x : ℂ) * Complex.I) →
            ∀ (S₀ : Finset Primes), (∀ v : Primes, v.under (𝓞 ℚ) = p → v ∈ S₀) →
              ∀ s : ℂ, reciprocalPartialHeckeEulerProduct χ overₚ(S₀, p) s =
                (1 - (p.asIdeal.absNorm : ℂ) ^ (-(s + (x : ℂ) * Complex.I))) ^ degree := by
  sorry

/-- Paper: Remark 8.1.3.1, p. 407. In the normal closure, the norm pullbacks through
all embeddings generate a finite group X. The primes splitting completely in F with
all local values one have Dirichlet density 1/([K:ℚ] |X|).
Deviation: The pullbacks are specified by their unramified Euler values outside finitely many primes. -/
theorem split_rationalPrimes_trivial_values_dirichletDensity (χ₀ : U𝔽)
    (hχ₀ : IsOfFinOrder χ₀) (K : Type*) [Field K] [NumberField K] [IsNormalClosure ℚ F K] :
    let good := {p : RatPrimes | rationalPrimeSplitsCompletely F p ∧
      ∀ v : Primes, v.under (𝓞 ℚ) = p → (ideleClassNormTwist χ₀ 0).IsUnramifiedAt v ∧
        (ideleClassNormTwist χ₀ 0).localValue v = 1}
    ∃ ψ : (F →ₐ[ℚ] K) → PontryaginDual (IdeleClassGroup (𝓞 K) K),
      (∀ σ : F →ₐ[ℚ] K, letI : Algebra F K := σ.toRingHom.toAlgebra
        letI : Algebra (𝓞 F) (𝓞 K) := (RingOfIntegers.mapRingHom σ.toRingHom).toAlgebra
        ∀ᶠ w : HeightOneSpectrum (𝓞 K) in cofinite,
          let v := w.under (𝓞 F)
          (ideleClassNormTwist (ψ σ) 0).IsUnramifiedAt w ∧
          (ideleClassNormTwist χ₀ 0).IsUnramifiedAt v ∧
          (ideleClassNormTwist (ψ σ) 0).localValue w =
            (ideleClassNormTwist χ₀ 0).localValue v ^ w.asIdeal.inertiaDeg (𝓞 F)) ∧
      let X := Subgroup.closure (range ψ)
      Finite X ∧ Tendsto (fun s : ℝ ↦ NumberField.Set.primeIdealZetaSum good s /
        NumberField.Set.primeIdealZetaSum (univ : Set RatPrimes) s) (𝓝[>] 1)
        (𝓝 (1 / ((Module.finrank ℚ K : ℝ) * Nat.card X))) := by
  sorry

/-- Classical input, not a statement of the paper. A consequence of the existence theorem of
global class field theory (Takagi 1920, Artin 1927), which Remark 8.1.3.1, p. 406, uses under
the words "By Chebotarev". For every unitary character `χ₀` of finite order of the idele class
group of `F` there is a number field `L` over `F` such that, at every prime `v` of `F` that
lies under a prime of `L` of ramification index one and residue degree one, `χ₀` is unramified
and has local value one. (Take the class field of the kernel of `χ₀`: where `L_w = F_v` the
local norm is the identity, so all of `F_v^×` lies in the norm group.) The proof from Yamaguchi's
class field theory is in `RiemannMasulloClassField/Remark8131.lean`. -/
def FiniteOrderCharacterSplitsInClassField.{u} (F : Type u) [Field F] [NumberField F] : Prop :=
  ∀ χ₀ : PontryaginDual (IdeleClassGroup (𝓞 F) F), IsOfFinOrder χ₀ →
    ∃ (L : Type u) (_ : Field L) (_ : NumberField L) (_ : Algebra F L),
      ∀ (v : HeightOneSpectrum (𝓞 F)) (w : v.asIdeal.primesOver (𝓞 L)),
        w.val.ramificationIdx (𝓞 F) = 1 → w.val.inertiaDeg (𝓞 F) = 1 →
          (ideleClassNormTwist χ₀ 0).IsUnramifiedAt v ∧
            (ideleClassNormTwist χ₀ 0).localValue v = 1

section ClassFieldInput

local notation "U" => PontryaginDual (IdeleClassGroup (𝓞 F) F)
local notation "χ₀(" c ")" => ideleClassNormTwist c 0

-- Local calculation in Ch03_IdelicZeta/Sec2, finiteHeckeL_imaginary_twist.
private theorem eulerFactor_twist (χ ψ : U) (a : ℂ)
    (hψ : χ₀(ψ) = ideleClassNormTwist χ a) (s : ℂ) (v : Primes) :
    finiteHeckeEulerFactor ψ v s = finiteHeckeEulerFactor χ v (s + a) := by
  have hval (t : (v.adicCompletion F)ˣ) :
      χ₀(ψ).restrict v t = χ₀(χ).restrict v t * (‖(t : v.adicCompletion F)‖ : ℂ) ^ a := by
    rw [hψ, HeckeCharacter.restrict, HeckeCharacter.restrict,
      MulChar.ofUnitHom_coe, MulChar.ofUnitHom_coe]
    change _ * (((ideleClassNorm F (IdeleClassGroup.ofAdicCompletion (𝓞 F) F v t) : ℝ≥0) : ℝ) : ℂ) ^ a =
      (_ * _ ^ (0 : ℂ)) * _
    dsimp only
    rw [Complex.cpow_zero, mul_one, ideleClassNorm_ofAdicCompletion]
    rfl
  have hu : χ₀(ψ).IsUnramifiedAt v ↔ χ₀(χ).IsUnramifiedAt v := by
    rw [HeckeCharacter.isUnramifiedAt_iff, HeckeCharacter.isUnramifiedAt_iff]
    apply forall_congr'
    intro t
    let u := Units.map (v.adicCompletionIntegers F).subtype.toMonoidHom t
    have hn : ‖(u : v.adicCompletion F)‖ = 1 := by
      apply Valued.toNormedField.norm_eq_one_iff.mpr
      exact HeightOneSpectrum.adicCompletionIntegers.mem_units_iff_valued_eq_one.mp
        (show u ∈ (v.adicCompletionIntegers F).units from ⟨t.val.property, t.inv.property⟩)
    change χ₀(ψ).restrict v u = 1 ↔ χ₀(χ).restrict v u = 1
    rw [hval, hn, Complex.ofReal_one, Complex.one_cpow, mul_one]
  by_cases hx : χ₀(χ).IsUnramifiedAt v
  · let val : Valuation (v.adicCompletion F) (WithZero (Multiplicative ℤ)) := Valued.v
    obtain ⟨π, hπ⟩ := val.exists_isUniformizer_of_isCyclic_of_nontrivial
    let u := Units.mk0 (π : v.adicCompletion F) hπ.ne_zero
    have hn := norm_uniformizer_adicCompletion v _ hπ
    have hq : (v.asIdeal.absNorm : ℂ) ≠ 0 := by
      exact_mod_cast (zero_lt_one.trans (HeightOneSpectrum.one_lt_absNorm v)).ne'
    rw [finiteHeckeEulerFactor, finiteHeckeEulerFactor, ite_eq_left hx, ite_eq_left (hu.mpr hx),
      hx.localValue_eq u hπ, (hu.mpr hx).localValue_eq u hπ, hval]
    change (1 - (_ * (‖(π : v.adicCompletion F)‖ : ℂ) ^ a) * _)⁻¹ = (1 - _ * _ ^ (-((s : ℂ) + a)))⁻¹
    rw [hn, Complex.ofReal_inv, Complex.inv_cpow_ofReal_nonneg (Nat.cast_nonneg _) a,
      ← Complex.cpow_neg, Complex.ofReal_natCast, mul_assoc, ← Complex.cpow_add _ _ hq]
    rw [show -a + -(s : ℂ) = -((s : ℂ) + a) by ring]
  · simp [finiteHeckeEulerFactor, hx, hu.not.mpr hx]

/-- Reduction of #4049 to the local splitting criterion for a class field of the character. -/
private theorem normTwist_of_character_field (χ χ₀ : U) (x : ℝ)
    (hχ : ideleClassNormTwist χ 0 = ideleClassNormTwist χ₀ ((x : ℂ) * Complex.I))
    (L : Type*) [Field L] [NumberField L] [Algebra F L]
    (hL : ∀ (v : Primes) (w : v.asIdeal.primesOver (𝓞 L)),
      w.val.ramificationIdx (𝓞 F) = 1 → w.val.inertiaDeg (𝓞 F) = 1 →
      (ideleClassNormTwist χ₀ 0).IsUnramifiedAt v ∧ (ideleClassNormTwist χ₀ 0).localValue v = 1) :
    {p : RatPrimes | rationalPrimeSplitsCompletely F p ∧
      ∀ S₀ : Finset Primes, (∀ v : Primes, v.under (𝓞 ℚ) = p → v ∈ S₀) →
        ∀ s : ℂ, reciprocalPartialHeckeEulerProduct χ overₚ(S₀, p) s =
          (1 - (p.asIdeal.absNorm : ℂ) ^ (-(s + (x : ℂ) * Complex.I))) ^ Module.finrank ℚ F}.Infinite := by
  apply (infinite_rational_primes_splitting_completely L).mono
  intro p hp
  have hlocal (v : Primes) (hv : v.under (𝓞 ℚ) = p) :
      (v.asIdeal.ramificationIdx (𝓞 ℚ) = 1 ∧ v.asIdeal.inertiaDeg (𝓞 ℚ) = 1) ∧
      (ideleClassNormTwist χ₀ 0).IsUnramifiedAt v ∧ (ideleClassNormTwist χ₀ 0).localValue v = 1 := by
    obtain ⟨Q⟩ := (inferInstance : Nonempty (v.asIdeal.primesOver (𝓞 L)))
    let w : HeightOneSpectrum (𝓞 L) := ⟨Q.val, Q.property.1, Ideal.ne_bot_of_mem_primesOver v.ne_bot Q.property⟩
    have hwp : w.under (𝓞 ℚ) = p := by
      rw [← hv]
      apply HeightOneSpectrum.ext
      change Q.val.under (𝓞 ℚ) = v.asIdeal.under (𝓞 ℚ)
      rw [← Ideal.under_under (A := 𝓞 ℚ) (B := 𝓞 F) Q.val, ← Q.property.2.over]
    obtain ⟨he, hf⟩ := hp w hwp
    change Q.val.ramificationIdx (𝓞 ℚ) = 1 at he
    change Q.val.inertiaDeg (𝓞 ℚ) = 1 at hf
    rw [Ideal.ramificationIdx_tower (R := 𝓞 ℚ) v.asIdeal Q.val] at he
    rw [Ideal.inertiaDeg_tower (R := 𝓞 ℚ) v.asIdeal Q.val] at hf
    exact ⟨⟨(mul_eq_one.mp he).1, (mul_eq_one.mp hf).1⟩,
      hL v Q (mul_eq_one.mp he).2 (mul_eq_one.mp hf).2⟩
  have hpF : rationalPrimeSplitsCompletely F p := fun v hv ↦ (hlocal v hv).1
  refine ⟨hpF, fun S₀ hS s ↦ ?_⟩
  rw [← reciprocalEulerProduct_over_split_prime χ₀ S₀ p hpF hS (fun v hv ↦ (hlocal v hv).2)]
  apply Finset.prod_congr rfl
  intro v _
  exact congrArg Inv.inv (eulerFactor_twist χ₀ χ _ hχ s v)

end ClassFieldInput

/-- Paper: Remark 8.1.3.1, p. 406.
The rational primes that split completely in the field supplied by
`FiniteOrderCharacterSplitsInClassField` also split completely in `F`. There are infinitely many,
and at each of them every local factor of the character is the translated one. The classical input
is proved in `RiemannMasulloClassField/Remark8131.lean` from Yamaguchi's class field theory. -/
theorem infinite_split_primes_reciprocalEulerProduct_normTwist_of_classField
    (h : FiniteOrderCharacterSplitsInClassField F)
    (χ χ₀ : U𝔽) (hχ₀ : IsOfFinOrder χ₀) (x : ℝ)
    (hχ : ideleClassNormTwist χ 0 = ideleClassNormTwist χ₀ ((x : ℂ) * Complex.I)) :
    {p : RatPrimes | rationalPrimeSplitsCompletely F p ∧
      ∀ S₀ : Finset Primes, (∀ v : Primes, v.under (𝓞 ℚ) = p → v ∈ S₀) →
        ∀ s : ℂ, reciprocalPartialHeckeEulerProduct χ overₚ(S₀, p) s =
          (1 - (p.asIdeal.absNorm : ℂ) ^ (-(s + (x : ℂ) * Complex.I))) ^ degree}.Infinite := by
  obtain ⟨L, _, _, _, hL⟩ := h χ₀ hχ₀
  exact normTwist_of_character_field χ χ₀ x hχ L hL

/-- Paper: Remark 8.1.3.1, p. 406.
There are infinitely many completely split rational primes at which the character
is unramified at every place above the prime. -/
theorem infinite_split_primes_unramified (χ : U𝔽) :
    {p : RatPrimes | rationalPrimeSplitsCompletely F p ∧
      ∀ v : Primes, v.under (𝓞 ℚ) = p → (ideleClassNormTwist χ 0).IsUnramifiedAt v}.Infinite := by
  have hsplit : {p : RatPrimes | rationalPrimeSplitsCompletely F p}.Infinite :=
    infinite_rational_primes_splitting_completely F
  obtain ⟨T, hT⟩ : ∃ T : Finset Primes, ideleClassNormTwist χ 0 ∈ unramifiedOutside F T :=
    Set.mem_iUnion.mp ((iUnion_unramifiedOutside F).symm ▸ Set.mem_univ _)
  have hf := T.finite_toSet.image (fun v : Primes ↦ v.under (𝓞 ℚ))
  apply (hsplit.sdiff hf).mono
  rintro p ⟨hp, hgood⟩
  exact ⟨hp, fun v hv ↦ hT v (fun hvT ↦ hgood ⟨v, hvT, hv⟩)⟩

variable {S : Finset (HeightOneSpectrum (𝓞 F))}

local notation "Jₛ" => SIdeleQuotient F S
local notation "mₛ" => sIdeleQuotientNorm F S
local notation "twistₛ" => quasiCharacterNormTwist (G := Jₛ) mₛ
  (IsProperMap.continuous (isProperMap_sIdeleQuotientNorm F S))
local notation "chartₛ(" χ "," h ")" => twistₛ (sIdeleRestriction F S (Subtype.mk (ideleClassNormTwist χ 0) h))
local notation "rhoChart(" χ "," h ")" => fun z ↦ sLocalRhoFactor (chartₛ(χ, h) z)

/-- Paper: Lemma 8.1.2.2, p. 394 and Theorem 8.1.3.2, p. 408.
The multiplicity of the correcting factor is the order of its pole in the norm-twist
coordinate at the chosen quasi-character. It is zero at a point without a pole. -/
def sLocalRhoPoleOrder (c : QuasiCharacter (SIdeleQuotient F S)) : ℕ :=
  (-(sLocalIdelicOrderBound c).untop₀).toNat

/-- Paper: Lemma 8.1.2.2, p. 394. The pole order is the negative of the
order bound used in the target space of the S-local Mellin transform of §4.1. -/
theorem sLocalIdelicOrderBound_eq_neg_poleOrder (c : QuasiCharacter (SIdeleQuotient F S)) :
    sLocalIdelicOrderBound c = ((-(sLocalRhoPoleOrder c : ℤ) : ℤ) : WithTop ℤ) := by
  have hle : sLocalIdelicOrderBound c ≤ 0 := min_le_left _ _
  unfold sLocalRhoPoleOrder
  generalize sLocalIdelicOrderBound c = b at hle ⊢
  induction b using WithTop.recTopCoe with
  | top => exact absurd hle (by simp)
  | coe n =>
    have hn : n ≤ 0 := by exact_mod_cast hle
    simp only [WithTop.untop₀_coe]
    norm_cast
    omega

/-- Paper: Theorem 8.1.3.2, p. 408.
A simple pole of the correcting factor has multiplicity one in a unitary chart.
Deviation: States a sanity check comparing the centered and uncentered coordinates. -/
theorem sLocalRhoPoleOrder_eq_one_iff (χ : U𝔽)
    (hχ : ideleClassNormTwist χ 0 ∈ unramifiedOutside F S) (s : ℂ) :
    sLocalRhoPoleOrder (chartₛ(χ, hχ) s) = 1 ↔
      meromorphicOrderAt rhoChart(χ, hχ) s = -1 := by
  have hcomp : (fun z ↦ sLocalRhoFactor (F := F) (S := S)
        (quasiCharacterNormTwist (G := Jₛ) mₛ
          (IsProperMap.continuous (isProperMap_sIdeleQuotientNorm F S)) (chartₛ(χ, hχ) s) z)) =
      (fun z ↦ sLocalRhoFactor (chartₛ(χ, hχ) z)) ∘ (· + s) := by
    funext z
    simp only [Function.comp]
    congr 1
    ext1 g
    simp only [quasiCharacterNormTwist]
    have hn : (((mₛ g : ℝ≥0ˣ) : ℝ≥0) : ℂ) ≠ 0 := by simp
    change ((_ : ℂ) * _) * _ = (_ : ℂ) * _
    rw [mul_assoc]
    congr 1
    change (((mₛ g : ℝ≥0ˣ) : ℝ≥0) : ℂ) ^ s * (((mₛ g : ℝ≥0ˣ) : ℝ≥0) : ℂ) ^ z = _
    rw [← Complex.cpow_add _ _ hn, add_comm]
    rfl
  have key : meromorphicOrderAt (fun z ↦ sLocalRhoFactor (F := F) (S := S)
        (quasiCharacterNormTwist (G := Jₛ) mₛ
          (IsProperMap.continuous (isProperMap_sIdeleQuotientNorm F S)) (chartₛ(χ, hχ) s) z)) 0
      = meromorphicOrderAt rhoChart(χ, hχ) s := by
    rw [hcomp, meromorphicOrderAt_comp_add_const_eq_meromorphicOrderAt, zero_add]
  unfold sLocalRhoPoleOrder sLocalIdelicOrderBound
  rw [key]
  generalize meromorphicOrderAt rhoChart(χ, hχ) s = o
  induction o using WithTop.recTopCoe with
  | top =>
    have h0 : (-WithTop.untop₀ (0 : WithTop ℤ)).toNat = 0 := by
      rw [← WithTop.coe_zero, WithTop.untop₀_coe]; rfl
    simp only [min_eq_left le_top, h0]
    have : (⊤ : WithTop ℤ) ≠ -1 := by
      first
        | exact WithTop.top_ne_coe
        | simp
        | decide
    simp [this]
  | coe n =>
    rw [← WithTop.coe_zero, ← WithTop.coe_min]
    simp only [WithTop.untop₀_coe]
    constructor
    · intro h
      have : (-(min 0 n)).toNat = 1 := h
      have : n = -1 := by omega
      subst this
      rfl
    · intro h
      have : n = -1 := by
        first
          | exact_mod_cast h
          | exact WithTop.coe_injective h
          | simpa using h
      subst this
      rfl

variable (χ : PontryaginDual (IdeleClassGroup (𝓞 F) F))
  (hχ : ideleClassNormTwist χ 0 ∈ unramifiedOutside F S)

/-- Paper: §8.1.3, p. 407. Over the rational function field of the field of three
elements the two degree-two places give a double pole at −1 in the global coordinate T.
The reflected Euler denominator there is nonzero. -/
theorem rationalFunctionField_three_quadraticEuler_pole :
    let X := Polynomial.X (R := ZMod 3)
    Irreducible (X ^ 2 + 1) ∧ Irreducible (X ^ 2 + X + 2) ∧
      meromorphicOrderAt (fun T : ℂ ↦ ((1 - T ^ 2) ^ 2)⁻¹) (-1) = -2 ∧
      (1 - (3 : ℂ) ^ (-2 : ℤ) * (-1 : ℂ) ^ (-2 : ℤ)) ≠ 0 := by
  dsimp only
  let X := Polynomial.X (R := ZMod 3)
  have hd₁ : (X ^ 2 + 1).natDegree = 2 := by
    simp [X]
  have hd₂ : (X ^ 2 + X + 2).natDegree = 2 := by
    rw [add_assoc, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · simp [X]
    · change (Polynomial.X + Polynomial.C (2 : ZMod 3)).natDegree <
        (Polynomial.X (R := ZMod 3) ^ 2).natDegree
      simp
  have irreducible_of_no_roots (p : Polynomial (ZMod 3)) (hm : p.Monic)
      (hd : p.natDegree = 2) (hroot : ∀ x, ¬ p.IsRoot x) : Irreducible p := by
    have hp1 : p ≠ 1 := by
      intro h
      simp [h] at hd
    rw [hm.irreducible_iff_lt_natDegree_lt hp1]
    intro q hq hdeg hdiv
    rw [Finset.mem_Ioc, hd] at hdeg
    have hq1 : q.natDegree = 1 := by omega
    rw [hq.eq_X_add_C hq1, ← sub_neg_eq_add, ← Polynomial.C_neg, Polynomial.dvd_iff_isRoot] at hdiv
    exact hroot _ hdiv
  have hm₁ : (X ^ 2 + 1).Monic := by
    simpa [X] using (Polynomial.monic_X_pow_add_C (R := ZMod 3) (a := 1) (n := 2) (by decide))
  have hm₂ : (X ^ 2 + X + 2).Monic := by
    rw [add_assoc]
    apply Polynomial.monic_X_pow_add
    have h := Polynomial.degree_add_le X (2 : Polynomial (ZMod 3))
    have ht : (2 : Polynomial (ZMod 3)) = Polynomial.C (2 : ZMod 3) := rfl
    rw [ht, show X.degree = 1 by simp [X]] at h
    exact h.trans_lt (max_lt (by decide) (Polynomial.degree_C_le.trans_lt (by decide)))
  have hor₁ : ∀ x : ZMod 3, x ^ 2 + 1 ≠ 0 := by decide
  have hor₂ : ∀ x : ZMod 3, x ^ 2 + x + 2 ≠ 0 := by decide
  refine ⟨irreducible_of_no_roots _ hm₁ hd₁ (fun x ↦ by simpa [Polynomial.IsRoot, X] using hor₁ x),
    irreducible_of_no_roots _ hm₂ hd₂ (fun x ↦ by simpa [Polynomial.IsRoot, X] using hor₂ x),
    ?_, by norm_num⟩
  let D : ℂ → ℂ := fun T ↦ 1 - T ^ 2
  have ha : AnalyticAt ℂ D (-1) := by dsimp [D]; fun_prop
  have hd : HasDerivAt D 2 (-1) := by
    convert (((hasDerivAt_id (-1 : ℂ)).pow 2).const_sub 1) using 1 <;> norm_num [D]
  have hord : analyticOrderAt D (-1) = 1 :=
    ha.analyticOrderAt_eq_one_of_zero_deriv_ne_zero (by norm_num [D]) (by rw [hd.deriv]; norm_num)
  change meromorphicOrderAt (D ^ 2)⁻¹ (-1) = -2
  rw [meromorphicOrderAt_inv, meromorphicOrderAt_pow ha.meromorphicAt, ha.meromorphicOrderAt_eq, hord]
  norm_num

/-- The absolute norm of a finite place is a positive power of the rational prime below it. -/
private theorem finiteHeckeEulerFactors_common_pole_subsingleton_norm (v : Primes) :
    ∃ ℓ : ℕ, ℓ.Prime ∧ v.asIdeal.under ℤ = Ideal.span {(ℓ : ℤ)} ∧
      ∃ f : ℕ, 0 < f ∧ v.asIdeal.absNorm = ℓ ^ f := by
  set P := v.asIdeal.under ℤ with hPdef
  have hP : P.IsPrime := Ideal.IsPrime.under ℤ v.asIdeal
  have hP0 : P ≠ ⊥ := mt Ideal.eq_bot_of_under_eq_bot v.ne_bot
  obtain ⟨g, hg⟩ := (IsPrincipalIdealRing.principal P).principal
  have hg' : P = Ideal.span {g} := hg
  have hg0 : g ≠ 0 := by rintro rfl; exact hP0 (by rw [hg']; simp)
  have hgp : Prime g := (Ideal.span_singleton_prime hg0).mp (hg' ▸ hP)
  refine ⟨g.natAbs, Int.prime_iff_natAbs_prime.mp hgp, by rw [hg', Int.span_natAbs], ?_⟩
  have : v.asIdeal.LiesOver P := ⟨rfl⟩
  refine ⟨v.asIdeal.inertiaDeg ℤ, Ideal.inertiaDeg_pos v.asIdeal ℤ, ?_⟩
  rw [← Ideal.absNorm_pow_inertiaDeg P v.asIdeal, hg', Ideal.absNorm_span_singleton]
  simp

/-- The rationals have a single prime above each nonzero prime of the integers. -/
private theorem finiteHeckeEulerFactors_common_pole_subsingleton_unique
    (P : Ideal ℤ) [P.IsMaximal] (a b : HeightOneSpectrum (𝓞 ℚ))
    (ha : a.asIdeal.under ℤ = P) (hb : b.asIdeal.under ℤ = P) : a = b := by
  have hsum := Ideal.sum_ramification_inertia_eq_finrank P (𝓞 ℚ)
  rw [RingOfIntegers.rank, Module.finrank_self] at hsum
  have hcard : Fintype.card (P.primesOver (𝓞 ℚ)) ≤ 1 := by
    rw [← hsum, Fintype.card_eq_sum_ones]
    refine Finset.sum_le_sum fun q _ ↦ ?_
    have := q.2.1
    have := q.2.2
    exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero
      (Ideal.ramificationIdx_pos ℤ q.1).ne' (Ideal.inertiaDeg_pos q.1 ℤ).ne')
  let ea : P.primesOver (𝓞 ℚ) := ⟨a.asIdeal, a.isPrime, ⟨ha.symm⟩⟩
  let eb : P.primesOver (𝓞 ℚ) := ⟨b.asIdeal, b.isPrime, ⟨hb.symm⟩⟩
  have := Fintype.card_le_one_iff.mp hcard ea eb
  exact HeightOneSpectrum.ext (congrArg Subtype.val this)

/-- Places with multiplicatively dependent absolute norms lie over the same rational prime. -/
private theorem finiteHeckeEulerFactors_common_pole_subsingleton_eq
    (v w : Primes) {m n : ℕ} (hm : 0 < m) (_hn : 0 < n)
    (h : v.asIdeal.absNorm ^ m = w.asIdeal.absNorm ^ n) : v.under (𝓞 ℚ) = w.under (𝓞 ℚ) := by
  obtain ⟨ℓ, hℓ, hvP, f, hf, hvN⟩ := finiteHeckeEulerFactors_common_pole_subsingleton_norm v
  obtain ⟨ℓ', hℓ', hwP, g, hg, hwN⟩ := finiteHeckeEulerFactors_common_pole_subsingleton_norm w
  rw [hvN, hwN, ← pow_mul, ← pow_mul] at h
  have hdvd : ℓ ∣ ℓ' := hℓ.dvd_of_dvd_pow (h ▸ dvd_pow_self ℓ (by positivity))
  have hll : ℓ = ℓ' := (Nat.prime_dvd_prime_iff_eq hℓ hℓ').mp hdvd
  subst hll
  have hpr : (Ideal.span {(ℓ : ℤ)}).IsPrime := hvP ▸ Ideal.IsPrime.under ℤ v.asIdeal
  have : (Ideal.span {(ℓ : ℤ)}).IsMaximal := hpr.isMaximal (by
    rw [Ne, Ideal.span_singleton_eq_bot]; exact_mod_cast hℓ.ne_zero)
  apply finiteHeckeEulerFactors_common_pole_subsingleton_unique (Ideal.span {(ℓ : ℤ)})
  · change (v.asIdeal.under (𝓞 ℚ)).under ℤ = _
    rw [Ideal.under_under, hvP]
  · change (w.asIdeal.under (𝓞 ℚ)).under ℤ = _
    rw [Ideal.under_under, hwP]

/-- Any two poles of an unramified Euler factor differ by a multiple of `2πi / log q`. -/
private theorem finiteHeckeEulerFactors_common_pole_subsingleton_pole
    (χ : U𝔽) (v : Primes) (hv : (ideleClassNormTwist χ 0).IsUnramifiedAt v)
    {s : ℂ} (hs : meromorphicOrderAt (finiteHeckeEulerFactor χ v) s < 0) :
    ∀ s' : ℂ, meromorphicOrderAt (finiteHeckeEulerFactor χ v) s' < 0 →
      ∃ k : ℤ, (Real.log (v.asIdeal.absNorm : ℝ) : ℂ) * (s' - s) =
        k * (2 * Real.pi * Complex.I) := by
  classical
  have hN0 : (v.asIdeal.absNorm : ℂ) ≠ 0 := by
    exact_mod_cast (zero_lt_one.trans (HeightOneSpectrum.one_lt_absNorm v)).ne'
  set L := Complex.log (v.asIdeal.absNorm : ℂ) with hLdef
  have hL : (Real.log (v.asIdeal.absNorm : ℝ) : ℂ) = L := by rw [hLdef, Complex.natCast_log]
  set a := (ideleClassNormTwist χ 0).localValue v
  have hfun : finiteHeckeEulerFactor χ v = fun z ↦ (1 - a * Complex.exp (-(L * z)))⁻¹ := by
    funext z
    rw [finiteHeckeEulerFactor, ite_eq_left hv, Complex.cpow_def_of_ne_zero hN0]
    congr 4
    ring
  have hzero (z : ℂ) (hz : meromorphicOrderAt (finiteHeckeEulerFactor χ v) z < 0) :
      a * Complex.exp (-(L * z)) = 1 := by
    by_contra h
    have h0 : 1 - a * Complex.exp (-(L * z)) ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    have han : AnalyticAt ℂ (finiteHeckeEulerFactor χ v) z := by
      rw [hfun]
      exact (by fun_prop : AnalyticAt ℂ (fun z ↦ 1 - a * Complex.exp (-(L * z))) z).inv h0
    exact absurd hz (not_lt.mpr han.meromorphicOrderAt_nonneg)
  intro s' hs'
  have e1 := hzero s hs
  have e2 := hzero s' hs'
  have ha : a ≠ 0 := by intro ha; rw [ha, zero_mul] at e1; exact zero_ne_one e1
  have : Complex.exp (-(L * s')) = Complex.exp (-(L * s)) :=
    mul_left_cancel₀ ha (e2.trans e1.symm)
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp this
  exact ⟨-k, by rw [hL]; push_cast; linear_combination -hk⟩

/-- Paper: Theorem 8.1.3.2(1), p. 408.
Two unramified finite places above different rational primes have at most one shared
pole of their local Euler factors. -/
theorem finiteHeckeEulerFactors_common_pole_subsingleton
    (_hχ : ideleClassNormTwist χ 0 ∈ unramifiedOutside F S)
    (v w : ↥S) (hv : (ideleClassNormTwist (F := F) χ 0).IsUnramifiedAt v.val)
    (hw : (ideleClassNormTwist (F := F) χ 0).IsUnramifiedAt w.val)
    (hp : (v.val : Primes).under (𝓞 ℚ) ≠ w.val.under (𝓞 ℚ)) :
    {s : ℂ | meromorphicOrderAt (finiteHeckeEulerFactor (F := F) χ v.val) s < 0 ∧
      meromorphicOrderAt (finiteHeckeEulerFactor (F := F) χ w.val) s < 0}.Subsingleton := by
  intro s₁ hs₁ s₂ hs₂
  by_contra hne
  have hkv := finiteHeckeEulerFactors_common_pole_subsingleton_pole χ v.val hv hs₁.1
  have hkw := finiteHeckeEulerFactors_common_pole_subsingleton_pole χ w.val hw hs₁.2
  obtain ⟨m, hm⟩ := hkv s₂ hs₂.1
  obtain ⟨n, hn⟩ := hkw s₂ hs₂.2
  set lv := Real.log (v.val.asIdeal.absNorm : ℝ)
  set lw := Real.log (w.val.asIdeal.absNorm : ℝ)
  have hqv : 1 < (v.val.asIdeal.absNorm : ℝ) := by
    exact_mod_cast HeightOneSpectrum.one_lt_absNorm v.val
  have hqw : 1 < (w.val.asIdeal.absNorm : ℝ) := by
    exact_mod_cast HeightOneSpectrum.one_lt_absNorm w.val
  have hlv : 0 < lv := Real.log_pos hqv
  have hlw : 0 < lw := Real.log_pos hqw
  have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hreal : lw * m = lv * n := by
    have : ((lw * m - lv * n : ℝ) : ℂ) * (2 * Real.pi * Complex.I) = 0 := by
      push_cast
      linear_combination -(lw : ℂ) * hm + (lv : ℂ) * hn
    have := (mul_eq_zero.mp this).resolve_right h2pi
    exact_mod_cast sub_eq_zero.mp (by exact_mod_cast this)
  have hm0 : m ≠ 0 := by
    rintro rfl
    apply hne
    have : (lv : ℂ) * (s₂ - s₁) = 0 := by simpa using hm
    have hlv0 : (lv : ℂ) ≠ 0 := by exact_mod_cast hlv.ne'
    exact (sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hlv0)).symm
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp only [Int.cast_zero, mul_zero, mul_eq_zero, hlw.ne', false_or] at hreal
    exact hm0 (by exact_mod_cast hreal)
  have habs : (m.natAbs : ℝ) * lw = (n.natAbs : ℝ) * lv := by
    have := congrArg abs hreal
    rw [abs_mul, abs_mul, abs_of_pos hlw, abs_of_pos hlv] at this
    rw [Nat.cast_natAbs, Nat.cast_natAbs]
    push_cast
    linarith
  have hpow : ((v.val.asIdeal.absNorm ^ n.natAbs : ℕ) : ℝ) =
      ((w.val.asIdeal.absNorm ^ m.natAbs : ℕ) : ℝ) := by
    push_cast
    apply Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity))
    rw [Real.log_pow, Real.log_pow]
    linarith
  exact hp (finiteHeckeEulerFactors_common_pole_subsingleton_eq v.val w.val
    (Int.natAbs_pos.mpr hn0) (Int.natAbs_pos.mpr hm0)
    (by exact_mod_cast hpow))

/-- Paper: Theorem 8.1.3.2(2)–(3), p. 408.
The pole order is bounded by the number of places in S, including all infinite places.
Deviation: Uses the proof's bound at every point of the component, which includes the
archimedean points of abscissa zero and all the indicated finite-place poles. -/
theorem sLocalRhoPoleOrder_le_card (s : ℂ) :
    sLocalRhoPoleOrder (chartₛ(χ, hχ) s) ≤ archCount + S.card := by
  classical
  let c := sIdeleRestriction F S ⟨ideleClassNormTwist χ 0, hχ⟩
  have hc (x : Jₛ) : ‖c x‖ = 1 := by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    rw [show c (QuotientGroup.mk g) = ideleClassNormTwist χ 0
      (QuotientGroup.mk (sIdeleInsertion F S g)) from sIdeleRestriction_mk F S _ g]
    change ‖(χ _ : ℂ) * _ ^ (0 : ℂ)‖ = 1
    simp
  let ψ : PontryaginDual Jₛ :=
    { toFun := fun x ↦ ⟨c x, mem_sphere_zero_iff_norm.mpr (hc x)⟩
      map_one' := Subtype.ext (map_one c)
      map_mul' := fun x y ↦ Subtype.ext (map_mul c x y)
      continuous_toFun := c.continuous.subtype_mk _ }
  have hψ : (⟨Circle.coeHom, continuous_subtype_val⟩ : Circle →ₜ* ℂ).comp ψ = c := by
    ext x
    rfl
  have hcomp : (fun z ↦ sLocalRhoFactor (F := F) (S := S)
        (twistₛ (chartₛ(χ, hχ) s) z)) = rhoChart(χ, hχ) ∘ (· + s) := by
    funext z
    simp only [Function.comp]
    congr 1
    ext1 g
    simp only [quasiCharacterNormTwist]
    have hn : (((mₛ g : ℝ≥0ˣ) : ℝ≥0) : ℂ) ≠ 0 := by simp
    change ((_ : ℂ) * _) * _ = (_ : ℂ) * _
    rw [mul_assoc]
    congr 1
    change (((mₛ g : ℝ≥0ˣ) : ℝ≥0) : ℂ) ^ s * (((mₛ g : ℝ≥0ˣ) : ℝ≥0) : ℂ) ^ z = _
    rw [← Complex.cpow_add _ _ hn, add_comm]
    rfl
  have key : sLocalIdelicOrderBound (chartₛ(χ, hχ) s) =
      min 0 (meromorphicOrderAt rhoChart(χ, hχ) s) := by
    unfold sLocalIdelicOrderBound
    rw [hcomp, meromorphicOrderAt_comp_add_const_eq_meromorphicOrderAt, zero_add]
  have hord := sLocalRhoFactor_orderAt_pole (F := F) (S := S) ψ s
  dsimp only at hord
  rw [hψ] at hord
  change meromorphicOrderAt rhoChart(χ, hχ) s < 0 → _ at hord
  have hbound : (-( (archCount + S.card : ℕ) : ℤ) : WithTop ℤ) ≤
      meromorphicOrderAt rhoChart(χ, hχ) s := by
    by_cases h : meromorphicOrderAt rhoChart(χ, hχ) s < 0
    · rw [hord h]
      have ha := Finset.card_filter_le (s := (Finset.univ : Finset (InfinitePlace F)))
        (p := fun w ↦ meromorphicOrderAt (fun z ↦ infiniteLocalTateFactor w
          (sLocalInfiniteRestriction w (twistₛ c z))) s < 0)
      have hf := Finset.card_filter_le (s := (Finset.univ : Finset S))
        (p := fun v ↦ meromorphicOrderAt (fun z ↦ finiteLocalTateFactor v.val
          (sLocalFiniteRestriction v (twistₛ c z))) s < 0)
      simp only [Finset.card_univ, Fintype.card_coe] at ha hf
      exact_mod_cast (show -((archCount + S.card : ℕ) : ℤ) ≤
        -(((_ + _ : ℕ)) : ℤ) by omega)
    · exact le_trans (by exact_mod_cast (show -((archCount + S.card : ℕ) : ℤ) ≤ 0 by omega))
        (le_of_not_gt h)
  have hb : (-( (archCount + S.card : ℕ) : ℤ) : WithTop ℤ) ≤
      sLocalIdelicOrderBound (chartₛ(χ, hχ) s) := by
    rw [key]
    exact le_min (by exact_mod_cast (show -((archCount + S.card : ℕ) : ℤ) ≤ 0 by omega)) hbound
  rw [sLocalIdelicOrderBound_eq_neg_poleOrder] at hb
  have : -((archCount + S.card : ℕ) : ℤ) ≤ -(sLocalRhoPoleOrder (chartₛ(χ, hχ) s) : ℤ) := by
    exact_mod_cast hb
  omega

/-- Off the imaginary axis the finite Euler factor of a unitary chart is analytic
and nonzero. In the unramified case the uniformizer value has norm different from one. -/
private theorem finiteLocalEulerFactor_regular_of_re_ne_zero (v : Primes)
    (ξ : PontryaginDual (v.adicCompletion F)ˣ) (z : ℂ) (hz : z.re ≠ 0) :
    let ch := quasiCharacterNormTwist (Units.map nnNormHom.toMonoidHom)
      (continuous_finiteLocalModule v) ((⟨Circle.coeHom, continuous_subtype_val⟩ :
        Circle →ₜ* ℂ).comp ξ)
    let E := fun t ↦ finiteLocalEulerFactor v (ch t)
    AnalyticAt ℂ E z ∧ E z ≠ 0 := by
  classical
  intro ch E
  let hπ := (Valued.v : Valuation (v.adicCompletion F)
    (WithZero (Multiplicative ℤ))).exists_isUniformizer_of_isCyclic_of_nontrivial
  let π : (v.adicCompletion F)ˣ := Units.mk0 hπ.choose hπ.choose_spec.ne_zero
  let b := ‖π.val‖
  have hb : 0 < b := norm_pos_iff.mpr π.ne_zero
  have hb₁ : b < 1 := by
    change ‖(hπ.choose : v.adicCompletion F)‖ < 1
    rw [norm_uniformizer_adicCompletion v _ hπ.choose_spec]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast HeightOneSpectrum.one_lt_absNorm v)
  let ι := Units.map (v.adicCompletionIntegers F).subtype.toMonoidHom
  have hu (t : ℂ) (u : (v.adicCompletionIntegers F)ˣ) :
      ch t (ι u) = (ξ (ι u) : ℂ) := by
    have hn : ‖(ι u).val‖ = 1 := Valued.toNormedField.norm_eq_one_iff.mpr
      ((HeightOneSpectrum.adicCompletionIntegers.mem_units_iff_valued_eq_one
        (a := ι u)).mp ⟨u.val.prop, u.inv.prop⟩)
    change (ξ (ι u) : ℂ) * (‖(ι u).val‖ : ℂ) ^ t = _
    simp only [hn, Complex.ofReal_one, Complex.one_cpow, mul_one]
  have hfun (t : ℂ) : E t = if ∀ u, (ξ (ι u) : ℂ) = 1 then
      (1 - (ξ π : ℂ) * (b : ℂ) ^ t)⁻¹ else 1 := by
    change (if ∀ u, ch t (ι u) = 1 then (1 - ch t π)⁻¹ else 1) = _
    simp_rw [hu]
    rfl
  by_cases h : ∀ u, (ξ (ι u) : ℂ) = 1
  · have heq : E = fun t ↦ (1 - (ξ π : ℂ) * (b : ℂ) ^ t)⁻¹ :=
      funext fun t ↦ (hfun t).trans (ite_eq_left h)
    have hn : 1 - (ξ π : ℂ) * (b : ℂ) ^ z ≠ 0 := by
      intro he
      have he' := congrArg norm (sub_eq_zero.mp he)
      rw [norm_one, norm_mul, Circle.norm_coe, one_mul,
        Complex.norm_cpow_eq_rpow_re_of_pos hb] at he'
      exact hz ((Real.rpow_right_inj hb hb₁.ne).mp (he'.symm.trans (Real.rpow_zero _).symm))
    have hpow := differentiable_id.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hb.ne'))
    rw [heq]
    exact ⟨(((hpow.const_mul (ξ π : ℂ)).const_sub 1).analyticAt z).inv hn, inv_ne_zero hn⟩
  · rw [show E = fun _ ↦ 1 from funext fun t ↦ (hfun t).trans (ite_eq_right h)]
    exact ⟨analyticAt_const, one_ne_zero⟩

open Classical in
/-- Paper: Theorem 8.1.3.2(2), p. 408. No finite place of `S` contributes a pole to the
correcting factor at an abscissa in the open left half-plane: the restricted finite Tate
factor at a place of `S` is holomorphic there, so the finite-place count in
`sLocalRhoFactor_orderAt_pole` vanishes. -/
private theorem sLocalRhoPoleOrder_le_archimedean_of_re_neg_finite
    (c : QuasiCharacter Jₛ) (_hc : ∀ x : Jₛ, ‖c x‖ = 1) {s : ℂ} (_hs : s.re < 0) :
    (Finset.univ.filter (fun v : S ↦ meromorphicOrderAt (fun z ↦ finiteLocalTateFactor v.val
      (sLocalFiniteRestriction v (twistₛ c z))) s < 0)).card
      = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro v _
  let ψ : PontryaginDual Jₛ :=
    { toFun := fun x ↦ ⟨c x, mem_sphere_zero_iff_norm.mpr (_hc x)⟩
      map_one' := Subtype.ext (map_one c)
      map_mul' := fun x y ↦ Subtype.ext (map_mul c x y)
      continuous_toFun := c.continuous.subtype_mk _ }
  obtain ⟨η, hη, -⟩ := sLocalFiniteRestriction_exists_normTwistChart ψ v
  let M := (Units.map nnNormHom.toMonoidHom : (v.val.adicCompletion F)ˣ →* ℝ≥0ˣ)
  let twist := quasiCharacterNormTwist M (continuous_finiteLocalModule v.val)
  let ch (ξ : PontryaginDual (v.val.adicCompletion F)ˣ) :=
    twist ((⟨Circle.coeHom, continuous_subtype_val⟩ : Circle →ₜ* ℂ).comp ξ)
  have hc (z) : sLocalFiniteRestriction v (twistₛ c z) = ch η z := hη z
  simp_rw [hc]
  let E (ξ : PontryaginDual (v.val.adicCompletion F)ˣ) (z : ℂ) :=
    finiteLocalEulerFactor v.val (ch ξ z)
  let ρ (z : ℂ) := finiteLocalTateFactor v.val (ch η z)
  let G (t : ℂ) := (E η (t + s))⁻¹ * E η⁻¹ (1 - (t + s))
  have hs₁ : (1 - s).re ≠ 0 := by simp only [Complex.sub_re, Complex.one_re]; linarith
  obtain ⟨hA, hA₀⟩ : AnalyticAt ℂ (E η) s ∧ E η s ≠ 0 :=
    finiteLocalEulerFactor_regular_of_re_ne_zero v.val η s _hs.ne
  obtain ⟨hB, hB₀⟩ : AnalyticAt ℂ (E η⁻¹) (1 - s) ∧ E η⁻¹ (1 - s) ≠ 0 :=
    finiteLocalEulerFactor_regular_of_re_ne_zero v.val η⁻¹ (1 - s) hs₁
  have hG : AnalyticAt ℂ G 0 := by
    have ha : AnalyticAt ℂ (E η) (0 + s) := by simpa only [zero_add] using hA
    have hb : AnalyticAt ℂ (E η⁻¹) (1 - (0 + s)) := by simpa only [zero_add] using hB
    exact ((ha.inv (by simpa only [zero_add] using hA₀)).comp (f := fun t : ℂ ↦ t + s)
      (by fun_prop)).mul (hb.comp (f := fun t : ℂ ↦ 1 - (t + s)) (by fun_prop))
  have hG₀ : G 0 ≠ 0 := by simpa only [G, zero_add] using mul_ne_zero (inv_ne_zero hA₀) hB₀
  have heps := sLocalEpsilonFactor_ne_zero (twistₛ c s)
  rw [sLocalEpsilonFactor] at heps
  have he := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul heps) v (Finset.mem_univ v)
  rw [hc, finiteLocalEpsilonFactor] at he
  -- Recenter the local epsilon factor. Its normalized value is nonzero, and the Euler
  -- factors removed in its definition are analytic units at this point.
  -- The chart identities are the local versions of norm_chart_twist and dual_norm_chart
  -- in Ch03_IdelicZeta/Sec3b.
  have hadd (t : ℂ) : twist (ch η s) t = ch η (t + s) := by
    ext1 x
    change (η x : ℂ) * (‖x.val‖ : ℂ) ^ s * (‖x.val‖ : ℂ) ^ t = _
    rw [mul_assoc, ← Complex.cpow_add _ _ (by exact_mod_cast norm_ne_zero_iff.mpr x.ne_zero),
      add_comm s t]
    rfl
  have hdual (z : ℂ) : dualQuasiCharacter M (continuous_finiteLocalModule v.val) (ch η z) =
      ch η⁻¹ (1 - z) := by
    ext1 x
    change (‖x.val‖ : ℂ) * ch η z x⁻¹ = _
    rw [map_inv]
    change (‖x.val‖ : ℂ) * ((η x : ℂ) * (‖x.val‖ : ℂ) ^ z)⁻¹ =
      (η x : ℂ)⁻¹ * (‖x.val‖ : ℂ) ^ (1 - z)
    rw [mul_inv_rev, Complex.cpow_sub _ _ (by exact_mod_cast norm_ne_zero_iff.mpr x.ne_zero),
      Complex.cpow_one, div_eq_mul_inv]
    ac_rfl
  let H := G * (ρ ∘ (· + s))
  have heq (t : ℂ) : let d := twist (ch η s) t
      finiteLocalTateFactor v.val d / finiteLocalEulerFactor v.val d *
        finiteLocalEulerFactor v.val (dualQuasiCharacter M (continuous_finiteLocalModule v.val) d)
        = H t := by
    dsimp only
    rw [hadd, hdual, div_eq_mul_inv]
    change ρ (t + s) * (E η (t + s))⁻¹ * E η⁻¹ (1 - (t + s)) =
      ((E η (t + s))⁻¹ * E η⁻¹ (1 - (t + s))) * ρ (t + s)
    ac_rfl
  change toMeromorphicNFOn _ univ 0 ≠ 0 at he
  rw [funext heq] at he
  have hm : MeromorphicOn H univ := by
    by_contra hf
    exact he (by rw [toMeromorphicNFOn_of_not_meromorphicOn hf]; rfl)
  have hnf := meromorphicNFOn_toMeromorphicNFOn H univ (mem_univ (0 : ℂ))
  have ho := hnf.meromorphicOrderAt_eq_zero_iff.mpr he
  rw [meromorphicOrderAt_toMeromorphicNFOn hm (mem_univ 0),
    show H = G * (ρ ∘ (· + s)) from rfl, meromorphicOrderAt_mul_of_ne_zero hG hG₀,
    meromorphicOrderAt_comp_add_const_eq_meromorphicOrderAt, zero_add] at ho
  exact not_lt.mpr ho.ge

/-- Paper: Theorem 8.1.3.2(2), p. 408.
In the open left half-plane the pole order is bounded by the number of infinite places. -/
theorem sLocalRhoPoleOrder_le_archimedean_of_re_neg {s : ℂ} (hs : s.re < 0) :
    sLocalRhoPoleOrder (chartₛ(χ, hχ) s) ≤ archCount := by
  classical
  let c := sIdeleRestriction F S ⟨ideleClassNormTwist χ 0, hχ⟩
  have hc (x : Jₛ) : ‖c x‖ = 1 := by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    rw [show c (QuotientGroup.mk g) = ideleClassNormTwist χ 0
      (QuotientGroup.mk (sIdeleInsertion F S g)) from sIdeleRestriction_mk F S _ g]
    change ‖(χ _ : ℂ) * _ ^ (0 : ℂ)‖ = 1
    simp
  let ψ : PontryaginDual Jₛ :=
    { toFun := fun x ↦ ⟨c x, mem_sphere_zero_iff_norm.mpr (hc x)⟩
      map_one' := Subtype.ext (map_one c)
      map_mul' := fun x y ↦ Subtype.ext (map_mul c x y)
      continuous_toFun := c.continuous.subtype_mk _ }
  have hψ : (⟨Circle.coeHom, continuous_subtype_val⟩ : Circle →ₜ* ℂ).comp ψ = c := by
    ext x
    rfl
  have hcomp : (fun z ↦ sLocalRhoFactor (F := F) (S := S)
        (twistₛ (chartₛ(χ, hχ) s) z)) = rhoChart(χ, hχ) ∘ (· + s) := by
    funext z
    simp only [Function.comp]
    congr 1
    ext1 g
    simp only [quasiCharacterNormTwist]
    have hn : (((mₛ g : ℝ≥0ˣ) : ℝ≥0) : ℂ) ≠ 0 := by simp
    change ((_ : ℂ) * _) * _ = (_ : ℂ) * _
    rw [mul_assoc]
    congr 1
    change (((mₛ g : ℝ≥0ˣ) : ℝ≥0) : ℂ) ^ s * (((mₛ g : ℝ≥0ˣ) : ℝ≥0) : ℂ) ^ z = _
    rw [← Complex.cpow_add _ _ hn, add_comm]
    rfl
  have key : sLocalIdelicOrderBound (chartₛ(χ, hχ) s) =
      min 0 (meromorphicOrderAt rhoChart(χ, hχ) s) := by
    unfold sLocalIdelicOrderBound
    rw [hcomp, meromorphicOrderAt_comp_add_const_eq_meromorphicOrderAt, zero_add]
  have hord := sLocalRhoFactor_orderAt_pole (F := F) (S := S) ψ s
  dsimp only at hord
  rw [hψ] at hord
  change meromorphicOrderAt rhoChart(χ, hχ) s < 0 → _ at hord
  have hbound : (-((archCount : ℕ) : ℤ) : WithTop ℤ) ≤
      meromorphicOrderAt rhoChart(χ, hχ) s := by
    by_cases h : meromorphicOrderAt rhoChart(χ, hχ) s < 0
    · rw [hord h,
        sLocalRhoPoleOrder_le_archimedean_of_re_neg_finite (F := F) (S := S) c hc hs, Nat.add_zero]
      have ha : (Finset.univ.filter (fun w : InfinitePlace F ↦ meromorphicOrderAt (fun z ↦
          infiniteLocalTateFactor w (sLocalInfiniteRestriction w (twistₛ c z))) s < 0)).card
          ≤ archCount := Finset.card_le_univ _
      exact_mod_cast (show -((archCount : ℕ) : ℤ) ≤ -((_ : ℕ) : ℤ) by omega)
    · exact le_trans (by exact_mod_cast (show -((archCount : ℕ) : ℤ) ≤ 0 by omega))
        (le_of_not_gt h)
  have hb : (-((archCount : ℕ) : ℤ) : WithTop ℤ) ≤
      sLocalIdelicOrderBound (chartₛ(χ, hχ) s) := by
    rw [key]
    exact le_min (by exact_mod_cast (show -((archCount : ℕ) : ℤ) ≤ 0 by omega)) hbound
  rw [sLocalIdelicOrderBound_eq_neg_poleOrder] at hb
  have : -((archCount : ℕ) : ℤ) ≤ -(sLocalRhoPoleOrder (chartₛ(χ, hχ) s) : ℤ) := by
    exact_mod_cast hb
  omega

/-- Paper: Theorem 8.1.3.2(2), p. 408, finite-place computation.
The restricted finite Tate factor of a unitary twist is holomorphic in the open left
half-plane, so no place of `S` contributes to the pole count there. -/
private theorem sLocalRhoPoleOrder_finite_filter_eq_zero (ψ : PontryaginDual Jₛ) {s : ℂ}
    (hs : s.re < 0) :
    (Finset.univ.filter (fun v : S ↦ meromorphicOrderAt (fun z ↦ finiteLocalTateFactor v.val
      (sLocalFiniteRestriction v (twistₛ ((⟨Circle.coeHom, continuous_subtype_val⟩ :
        Circle →ₜ* ℂ).comp ψ) z))) s < 0)).card = 0 := by
  classical
  have hunit : ∀ (v : S) (x : (v.val.adicCompletion F)ˣ),
      ‖sLocalFiniteRestriction v (twistₛ ((⟨Circle.coeHom, continuous_subtype_val⟩ :
        Circle →ₜ* ℂ).comp ψ) 0) x‖ = 1 := by
    intro v x
    change ‖(ψ _ : ℂ) * _ ^ (0 : ℂ)‖ = 1
    simp
  refine Finset.card_eq_zero.mpr ?_
  rw [Finset.filter_eq_empty_iff]
  intro v _ hv
  obtain ⟨π, hπ, hall⟩ := sLocalRhoFactor_poles_iff_finite (S := S) ψ v
  obtain ⟨-, hiff, -, -⟩ := hall s
  obtain ⟨m, t, -, -, hse⟩ := sLocalRhoFactor_poles_iff_finite_explicit v.val
    (sLocalFiniteRestriction v (twistₛ ((⟨Circle.coeHom, continuous_subtype_val⟩ :
      Circle →ₜ* ℂ).comp ψ) 0)) (hunit v) π hπ s |>.mp (hiff.mp hv)
  have hs0 : s.re = 0 := by
    rw [hse, Complex.mul_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero,
      mul_one, sub_zero]
  rw [hs0] at hs
  exact lt_irrefl (0 : ℝ) hs

/-- Paper: Theorem 8.1.3.2(2), p. 408, archimedean computation.
At a negative odd abscissa a real place contributes a pole only when its sign character
is odd, that is, only when the restricted character takes the value `-1` at `-1`. -/
private theorem sLocalRhoPoleOrder_real_pole_odd (ψ : PontryaginDual Jₛ) (w : InfinitePlace F)
    {s : ℂ} (n : ℕ) (hs : s.re = -((2 * n + 1 : ℕ) : ℝ))
    (hpole : meromorphicOrderAt (fun z ↦ infiniteLocalTateFactor w (sLocalInfiniteRestriction w
      (twistₛ ((⟨Circle.coeHom, continuous_subtype_val⟩ : Circle →ₜ* ℂ).comp ψ) z))) s < 0)
    (hw : w.IsReal) :
    sLocalInfiniteRestriction w (twistₛ ((⟨Circle.coeHom, continuous_subtype_val⟩ :
      Circle →ₜ* ℂ).comp ψ) 0) (-1) = -1 := by
  classical
  let c₀ : QuasiCharacter w.Completionˣ :=
    sLocalInfiniteRestriction w (twistₛ ((⟨Circle.coeHom, continuous_subtype_val⟩ :
      Circle →ₜ* ℂ).comp ψ) 0)
  have hunit (x : w.Completionˣ) : ‖c₀ x‖ = 1 := by
    change ‖(ψ _ : ℂ) * _ ^ (0 : ℂ)‖ = 1
    simp
  let p := (realLocalEulerParameters w hw c₀).exists.choose
  obtain ⟨-, hiff, -, -⟩ := sLocalRhoFactor_poles_iff_real (S := S) ψ w hw s
  obtain ⟨k, hk⟩ := hiff.mp hpole
  change s = -p.1 - ((2 * k + p.2.val : ℕ) : ℂ) at hk
  have hp1 : p.1.re = 0 := by
    have hsp := (realLocalEulerParameters w hw c₀).exists.choose_spec
      (Units.mk0 (2 : ℝ) (by norm_num))
    rw [Units.val_mk0] at hsp
    have hnorm : ‖c₀ (Units.map
        (InfinitePlace.Completion.ringEquivRealOfIsReal hw).symm.toMonoidHom
        (Units.mk0 (2 : ℝ) (by norm_num)))‖ = 1 := hunit _
    rw [hsp] at hnorm
    have hsign : ‖(if (0 : ℝ) < 2 then (1 : ℂ) else -1) ^ p.2.val‖ = 1 := by
      norm_num
    rw [norm_mul, hsign, mul_one] at hnorm
    have hlog := congrArg Real.log (show (2 : ℝ) ^ p.1.re = 1 from by
      rw [show (2 : ℝ) = ‖(2 : ℝ)‖ by simp]
      rw [← Complex.norm_cpow_eq_rpow_re_of_pos (x := ‖(2 : ℝ)‖)
        (by norm_num : (0 : ℝ) < ‖(2 : ℝ)‖) p.1]
      exact hnorm)
    rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2), Real.log_one,
      mul_eq_zero] at hlog
    rcases hlog with h | h
    · exact h
    · exact absurd h (ne_of_gt (Real.log_pos (by norm_num)))
  have hp2 : p.2.val = 1 := by
    have hre := congrArg Complex.re hk
    simp only [Complex.sub_re, Complex.neg_re, Complex.natCast_re] at hre
    rw [hs, hp1] at hre
    have hcast : ((2 * k + p.2.val : ℕ) : ℝ) = ((2 * n + 1 : ℕ) : ℝ) := by
      push_cast at hre ⊢
      linarith
    have hnk : 2 * k + p.2.val = 2 * n + 1 := by exact_mod_cast hcast
    have := p.2.isLt
    omega
  have he := (realLocalEulerParameters w hw c₀).exists.choose_spec (-1 : ℝˣ)
  have hneg : Units.map (InfinitePlace.Completion.ringEquivRealOfIsReal hw).symm.toMonoidHom
      (-1 : ℝˣ) = -1 := Units.ext (by simp)
  change _ = _ * _ ^ p.2.val at he
  rw [hneg, hp2] at he
  refine he.trans ?_
  norm_num

private theorem excess_center (c : QuasiCharacter Jₛ) (s z : ℂ) :
    twistₛ (twistₛ c s) z = twistₛ c (z + s) := by
  ext1 g
  let N : ℂ := (((mₛ g : ℝ≥0) : ℝ) : ℂ)
  change c g * N ^ s * N ^ z = c g * N ^ (z + s)
  have hn : N ≠ 0 := Complex.ofReal_ne_zero.mpr (NNReal.coe_ne_zero.mpr (mₛ g).ne_zero)
  rw [add_comm z s, Complex.cpow_add _ _ hn, mul_assoc]

private theorem excess_orderBound_eq (c : QuasiCharacter Jₛ) (s : ℂ) :
    sLocalIdelicOrderBound (twistₛ c s) =
      min 0 (meromorphicOrderAt (fun z ↦ sLocalRhoFactor (twistₛ c z)) s) := by
  unfold sLocalIdelicOrderBound
  simp only [excess_center]
  rw [← zero_add s, ← meromorphicOrderAt_comp_add_const_eq_meromorphicOrderAt (x := (0 : ℂ))
    (f := fun z ↦ sLocalRhoFactor (twistₛ c z))]
  simp only [zero_add]
  rfl

/-- The restricted global unitary character takes values in the circle. -/
private theorem excess_unitary_restriction :
    ∃ η : PontryaginDual Jₛ, sIdeleRestriction F S ⟨ideleClassNormTwist χ 0, hχ⟩ =
      (⟨Circle.coeHom, continuous_subtype_val⟩ : Circle →ₜ* ℂ).comp η := by
  let c := sIdeleRestriction F S ⟨ideleClassNormTwist χ 0, hχ⟩
  have hn (g : Jₛ) : ‖c g‖ = 1 := by
    induction g using QuotientGroup.induction_on with
    | H a =>
      change ‖(χ (QuotientGroup.mk (sIdeleInsertion F S a)) : ℂ) * _ ^ (0 : ℂ)‖ = 1
      rw [Complex.cpow_zero, mul_one, Circle.norm_coe]
  let η : PontryaginDual Jₛ :=
    { toFun := fun g ↦ ⟨c g, mem_sphere_zero_iff_norm.mpr (hn g)⟩
      map_one' := Circle.ext (map_one c)
      map_mul' := fun u v ↦ Circle.ext (map_mul c u v)
      continuous_toFun := c.continuous.subtype_mk _ }
  exact ⟨η, ContinuousMonoidHom.ext fun _ ↦ rfl⟩

open Classical in
/-- At negative real part, only infinite local poles contribute to the multiplicity. -/
private theorem sLocalRhoPoleOrder_le_infinite_pole_count {s : ℂ} (hs : s.re < 0) :
    sLocalRhoPoleOrder (chartₛ(χ, hχ) s) ≤
      (Finset.univ.filter (fun w : InfinitePlace F ↦ meromorphicOrderAt (fun z ↦
        infiniteLocalTateFactor w (sLocalInfiniteRestriction w (chartₛ(χ, hχ) z))) s < 0)).card := by
  classical
  obtain ⟨ψ, hψ⟩ := excess_unitary_restriction χ hχ
  have key : sLocalIdelicOrderBound (chartₛ(χ, hχ) s) =
      min 0 (meromorphicOrderAt rhoChart(χ, hχ) s) :=
    excess_orderBound_eq _ s
  by_cases hpole : meromorphicOrderAt rhoChart(χ, hχ) s < 0
  · have hord := sLocalRhoFactor_orderAt_pole (F := F) (S := S) ψ s
    dsimp only at hord
    rw [← hψ] at hord
    change meromorphicOrderAt rhoChart(χ, hχ) s < 0 → _ at hord
    let arch := Finset.univ.filter (fun w : InfinitePlace F ↦ meromorphicOrderAt (fun z ↦
      infiniteLocalTateFactor w (sLocalInfiniteRestriction w (chartₛ(χ, hχ) z))) s < 0)
    let fin := Finset.univ.filter (fun v : S ↦ meromorphicOrderAt (fun z ↦
      finiteLocalTateFactor v.val (sLocalFiniteRestriction v (chartₛ(χ, hχ) z))) s < 0)
    have hpe : sLocalRhoPoleOrder (chartₛ(χ, hχ) s) = arch.card + fin.card := by
      have hb : sLocalIdelicOrderBound (chartₛ(χ, hχ) s) =
          ((-((arch.card + fin.card : ℕ) : ℤ)) : WithTop ℤ) := by
        rw [key, min_eq_right hpole.le]
        exact hord hpole
      have h2 := sLocalIdelicOrderBound_eq_neg_poleOrder (chartₛ(χ, hχ) s)
      rw [hb] at h2
      have h3 : (-((arch.card + fin.card : ℕ) : ℤ)) =
          -(sLocalRhoPoleOrder (chartₛ(χ, hχ) s) : ℤ) := WithTop.coe_injective h2
      omega
    have hfin : fin.card = 0 := by
      dsimp only [fin]
      rw [hψ]
      exact sLocalRhoPoleOrder_finite_filter_eq_zero ψ hs
    rw [hpe, hfin, Nat.add_zero]
  · have hzero : sLocalIdelicOrderBound (chartₛ(χ, hχ) s) = 0 := by
      rw [key, min_eq_left (le_of_not_gt hpole)]
    simp [sLocalRhoPoleOrder, hzero]

/-- The real local pole sequence in the unitary chart has integral abscissae. -/
private theorem sLocalRealPole_parameters (w : InfinitePlace F) (hw : w.IsReal) {s : ℂ}
    (hp : meromorphicOrderAt (fun z ↦ infiniteLocalTateFactor w
      (sLocalInfiniteRestriction w (chartₛ(χ, hχ) z))) s < 0) :
    let c := sLocalInfiniteRestriction w (chartₛ(χ, hχ) 0)
    let p := (realLocalEulerParameters w hw c).exists.choose
    ∃ k : ℕ, s = -p.1 - ((2 * k + p.2.val : ℕ) : ℂ) ∧ p.1.re = 0 := by
  dsimp only
  obtain ⟨ψ, hψ⟩ := excess_unitary_restriction χ hχ
  rw [hψ] at hp ⊢
  let c₀ : QuasiCharacter w.Completionˣ :=
    sLocalInfiniteRestriction w (twistₛ ((⟨Circle.coeHom, continuous_subtype_val⟩ :
      Circle →ₜ* ℂ).comp ψ) 0)
  have hunit (x : w.Completionˣ) : ‖c₀ x‖ = 1 := by
    change ‖(ψ _ : ℂ) * _ ^ (0 : ℂ)‖ = 1
    simp
  let p := (realLocalEulerParameters w hw c₀).exists.choose
  obtain ⟨-, hiff, -, -⟩ := sLocalRhoFactor_poles_iff_real (S := S) ψ w hw s
  obtain ⟨k, hk⟩ := hiff.mp hp
  change s = -p.1 - ((2 * k + p.2.val : ℕ) : ℂ) at hk
  have hp1 : p.1.re = 0 := by
    have hsp := (realLocalEulerParameters w hw c₀).exists.choose_spec
      (Units.mk0 (2 : ℝ) (by norm_num))
    rw [Units.val_mk0] at hsp
    have hnorm : ‖c₀ (Units.map
        (InfinitePlace.Completion.ringEquivRealOfIsReal hw).symm.toMonoidHom
        (Units.mk0 (2 : ℝ) (by norm_num)))‖ = 1 := hunit _
    rw [hsp] at hnorm
    have hsign : ‖(if (0 : ℝ) < 2 then (1 : ℂ) else -1) ^ p.2.val‖ = 1 := by
      norm_num
    rw [norm_mul, hsign, mul_one] at hnorm
    have hlog := congrArg Real.log (show (2 : ℝ) ^ p.1.re = 1 from by
      rw [show (2 : ℝ) = ‖(2 : ℝ)‖ by simp]
      rw [← Complex.norm_cpow_eq_rpow_re_of_pos (x := ‖(2 : ℝ)‖)
        (by norm_num : (0 : ℝ) < ‖(2 : ℝ)‖) p.1]
      exact hnorm)
    rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2), Real.log_one,
      mul_eq_zero] at hlog
    rcases hlog with h | h
    · exact h
    · exact absurd h (ne_of_gt (Real.log_pos (by norm_num)))
  exact ⟨k, hk, hp1⟩

/-- Paper: Theorem 8.1.3.2(2), p. 408. Only complex places can contribute at a
negative nonintegral real part. -/
theorem sLocalRhoPoleOrder_le_of_re_nonintegral {s : ℂ} (hs : s.re < 0)
    (hn : ∀ n : ℤ, s.re ≠ (n : ℝ)) :
    sLocalRhoPoleOrder (chartₛ(χ, hχ) s) ≤ InfinitePlace.nrComplexPlaces F := by
  classical
  refine (sLocalRhoPoleOrder_le_infinite_pole_count χ hχ hs).trans ?_
  rw [show InfinitePlace.nrComplexPlaces F =
      (Finset.univ.filter (fun w : InfinitePlace F ↦ w.IsComplex)).card from
    Fintype.card_subtype _]
  apply Finset.card_le_card
  intro w hw
  rw [Finset.mem_filter] at hw ⊢
  refine ⟨hw.1, InfinitePlace.not_isReal_iff_isComplex.mp ?_⟩
  intro hr
  obtain ⟨k, hk, hp⟩ := sLocalRealPole_parameters χ hχ w hr hw.2
  have hre := congrArg Complex.re hk
  simp only [Complex.sub_re, Complex.neg_re, hp, neg_zero, zero_sub, Complex.natCast_re] at hre
  exact hn (-((2 * k + ((realLocalEulerParameters w hr
    (sLocalInfiniteRestriction w (chartₛ(χ, hχ) 0))).exists.choose.2.val) : ℕ) : ℤ))
    (by simpa only [Int.cast_neg, Int.cast_natCast] using hre)

/-- Paper: Theorem 8.1.3.2(2), p. 408. At real part −n a contributing real place
has sign parity n and the imaginary part agrees with its local pole ordinate. -/
theorem realPlace_pole_sign_parity (w : InfinitePlace F) (hw : w.IsReal) {n : ℕ}
    (hn : 0 < n) {s : ℂ} (hs : s.re = -(n : ℝ))
    (hp : meromorphicOrderAt (fun z ↦ infiniteLocalTateFactor w
      (sLocalInfiniteRestriction w (chartₛ(χ, hχ) z))) s < 0) :
    let c := sLocalInfiniteRestriction w (chartₛ(χ, hχ) 0)
    c (-1) = (-1 : ℂ) ^ n ∧ s.im = -((realLocalEulerParameters w hw c).exists.choose.1.im) := by
  dsimp only
  let c := sLocalInfiniteRestriction w (chartₛ(χ, hχ) 0)
  let p := (realLocalEulerParameters w hw c).exists.choose
  obtain ⟨k, hk, hp₀⟩ := sLocalRealPole_parameters χ hχ w hw hp
  change s = -p.1 - ((2 * k + p.2.val : ℕ) : ℂ) at hk
  change p.1.re = 0 at hp₀
  have hre := congrArg Complex.re hk
  simp only [Complex.sub_re, Complex.neg_re, hp₀, neg_zero, zero_sub, Complex.natCast_re] at hre
  rw [hs, neg_inj] at hre
  have hn' : n = 2 * k + p.2.val := by exact_mod_cast hre
  refine ⟨?_, ?_⟩
  · have h := (realLocalEulerParameters w hw c).exists.choose_spec (-1 : ℝˣ)
    have hneg : Units.map (InfinitePlace.Completion.ringEquivRealOfIsReal hw).symm.toMonoidHom
        (-1 : ℝˣ) = -1 := Units.ext (by simp)
    change _ = _ * _ ^ p.2.val at h
    rw [hneg] at h
    rw [hn', pow_add, pow_mul]
    norm_num at h ⊢
    exact h
  · simpa only [Complex.sub_im, Complex.neg_im, Complex.natCast_im, sub_zero]
      using congrArg Complex.im hk

open Classical in
/-- Paper: Theorem 8.1.3.2(2), p. 408. At a negative even abscissa the order is bounded
by the number of complex places plus the number of even real places. -/
theorem sLocalRhoPoleOrder_le_of_re_neg_even (n : ℕ) {s : ℂ}
    (hs : s.re = -((2 * (n + 1) : ℕ) : ℝ)) :
    sLocalRhoPoleOrder (chartₛ(χ, hχ) s) ≤
      (Finset.univ.filter (fun w : InfinitePlace F ↦ w.IsComplex ∨
        w.IsReal ∧ sLocalInfiniteRestriction w (chartₛ(χ, hχ) 0) (-1) = 1)).card := by
  classical
  have hpos : 0 < 2 * (n + 1) := by omega
  have hsneg : s.re < 0 := by rw [hs]; exact neg_neg_of_pos (by exact_mod_cast hpos)
  refine (sLocalRhoPoleOrder_le_infinite_pole_count χ hχ hsneg).trans (Finset.card_le_card ?_)
  intro w hw
  rw [Finset.mem_filter] at hw ⊢
  refine ⟨hw.1, ?_⟩
  by_cases hr : w.IsReal
  · refine Or.inr ⟨hr, ?_⟩
    simpa only [pow_mul, neg_one_sq, one_pow] using
      (realPlace_pole_sign_parity χ hχ w hr hpos hs hw.2).1
  · exact Or.inl (InfinitePlace.not_isReal_iff_isComplex.mp hr)

open Classical in
/-- Paper: Theorem 8.1.3.2(2), p. 408. At a negative odd abscissa the order
is bounded by the number of complex places plus the number of odd real places. -/
theorem sLocalRhoPoleOrder_le_of_re_neg_odd (n : ℕ) {s : ℂ}
    (hs : s.re = -((2 * n + 1 : ℕ) : ℝ)) :
    sLocalRhoPoleOrder (chartₛ(χ, hχ) s) ≤
      (Finset.univ.filter (fun w : InfinitePlace F ↦ w.IsComplex ∨
        w.IsReal ∧ sLocalInfiniteRestriction w (chartₛ(χ, hχ) 0) (-1) = -1)).card := by
  classical
  have hsneg : s.re < 0 := by
    rw [hs]
    have hpos : (0 : ℝ) < ((2 * n + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_pos (2 * n)
    linarith
  let c := sIdeleRestriction F S ⟨ideleClassNormTwist χ 0, hχ⟩
  have hc (x : Jₛ) : ‖c x‖ = 1 := by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    rw [show c (QuotientGroup.mk g) = ideleClassNormTwist χ 0
      (QuotientGroup.mk (sIdeleInsertion F S g)) from sIdeleRestriction_mk F S _ g]
    change ‖(χ _ : ℂ) * _ ^ (0 : ℂ)‖ = 1
    simp
  let ψ : PontryaginDual Jₛ :=
    { toFun := fun x ↦ ⟨c x, mem_sphere_zero_iff_norm.mpr (hc x)⟩
      map_one' := Subtype.ext (map_one c)
      map_mul' := fun x y ↦ Subtype.ext (map_mul c x y)
      continuous_toFun := c.continuous.subtype_mk _ }
  have hψ : (⟨Circle.coeHom, continuous_subtype_val⟩ : Circle →ₜ* ℂ).comp ψ = c := by
    ext x
    rfl
  have hcomp : (fun z ↦ sLocalRhoFactor (F := F) (S := S)
        (twistₛ (chartₛ(χ, hχ) s) z)) = rhoChart(χ, hχ) ∘ (· + s) := by
    funext z
    simp only [Function.comp]
    congr 1
    ext1 g
    simp only [quasiCharacterNormTwist]
    have hn : (((mₛ g : ℝ≥0ˣ) : ℝ≥0) : ℂ) ≠ 0 := by simp
    change ((_ : ℂ) * _) * _ = (_ : ℂ) * _
    rw [mul_assoc]
    congr 1
    change (((mₛ g : ℝ≥0ˣ) : ℝ≥0) : ℂ) ^ s * (((mₛ g : ℝ≥0ˣ) : ℝ≥0) : ℂ) ^ z = _
    rw [← Complex.cpow_add _ _ hn, add_comm]
    rfl
  have key : sLocalIdelicOrderBound (chartₛ(χ, hχ) s) =
      min 0 (meromorphicOrderAt rhoChart(χ, hχ) s) := by
    unfold sLocalIdelicOrderBound
    rw [hcomp, meromorphicOrderAt_comp_add_const_eq_meromorphicOrderAt, zero_add]
  by_cases hpole : meromorphicOrderAt rhoChart(χ, hχ) s < 0
  · have hord := sLocalRhoFactor_orderAt_pole (F := F) (S := S) ψ s
    dsimp only at hord
    rw [hψ] at hord
    change meromorphicOrderAt rhoChart(χ, hχ) s < 0 → _ at hord
    let arch := Finset.univ.filter (fun w : InfinitePlace F ↦ meromorphicOrderAt (fun z ↦
      infiniteLocalTateFactor w (sLocalInfiniteRestriction w (chartₛ(χ, hχ) z))) s < 0)
    let fin := Finset.univ.filter (fun v : S ↦ meromorphicOrderAt (fun z ↦
      finiteLocalTateFactor v.val (sLocalFiniteRestriction v (chartₛ(χ, hχ) z))) s < 0)
    have hpe : sLocalRhoPoleOrder (chartₛ(χ, hχ) s) = arch.card + fin.card := by
      have hb : sLocalIdelicOrderBound (chartₛ(χ, hχ) s) =
          ((-((arch.card + fin.card : ℕ) : ℤ)) : WithTop ℤ) := by
        rw [key, min_eq_right hpole.le]
        exact hord hpole
      have h2 := sLocalIdelicOrderBound_eq_neg_poleOrder (chartₛ(χ, hχ) s)
      rw [hb] at h2
      have h3 : (-((arch.card + fin.card : ℕ) : ℤ)) =
          -(sLocalRhoPoleOrder (chartₛ(χ, hχ) s) : ℤ) := WithTop.coe_injective h2
      omega
    have hfin : fin.card = 0 :=
      sLocalRhoPoleOrder_finite_filter_eq_zero (F := F) (S := S) ψ hsneg
    have harch : arch.card ≤ (Finset.univ.filter (fun w : InfinitePlace F ↦ w.IsComplex ∨
        w.IsReal ∧ sLocalInfiniteRestriction w (chartₛ(χ, hχ) 0) (-1) = -1)).card := by
      refine Finset.card_le_card ?_
      intro w hw
      rw [Finset.mem_filter] at hw ⊢
      refine ⟨Finset.mem_univ w, ?_⟩
      by_cases hr : w.IsReal
      · exact Or.inr ⟨hr, sLocalRhoPoleOrder_real_pole_odd (F := F) (S := S) ψ w n hs hw.2 hr⟩
      · exact Or.inl (InfinitePlace.not_isReal_iff_isComplex.mp hr)
    rw [hpe, hfin, Nat.add_zero]
    exact harch
  · have hzero : sLocalIdelicOrderBound (chartₛ(χ, hχ) s) = 0 := by
      rw [key, min_eq_left (le_of_not_gt hpole)]
    have hpz : sLocalRhoPoleOrder (chartₛ(χ, hχ) s) = 0 := by
      unfold sLocalRhoPoleOrder
      rw [hzero]
      simp
    rw [hpz]
    exact Nat.zero_le _

-- On a radial subgroup, taking a power kills the finite-order part of the character.

private theorem excess_gamma_radial_inj {a b : ℂ} {n : ℕ} (hn : 0 < n)
    (h : ∀ r : ℝ, 0 < r → ((r : ℂ) ^ a) ^ n = ((r : ℂ) ^ b) ^ n) : a = b := by
  have he : (n : ℂ) * a - n * b = 0 := by
    apply (existsUnique_complexPower (1 : ℝ≥0ˣ →ₜ* ℂ)).unique
    · intro t
      let r : ℝ := (t : ℝ≥0)
      have hr : 0 < r := NNReal.coe_pos.mpr (Units.zero_lt t)
      change (1 : ℂ) = (r : ℂ) ^ _
      have hr' := Complex.ofReal_ne_zero.mpr hr.ne'
      rw [Complex.cpow_sub _ _ hr', Complex.cpow_nat_mul, Complex.cpow_nat_mul, h r hr,
        div_self (pow_ne_zero _ (Complex.cpow_ne_zero_iff.mpr (.inl hr')))]
    · simp
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hn.ne') (sub_eq_zero.mp he)

private theorem excess_gamma_twist_power (χ χ₀ : U𝔽) {a : ℂ}
    (hx : ideleClassNormTwist χ 0 = ideleClassNormTwist χ₀ a) {n : ℕ}
    (hn : χ₀ ^ n = 1) (g : C𝔽) :
    (ideleClassNormTwist χ 0 g) ^ n =
      ((((ideleClassNorm F g : ℝ≥0) : ℝ) : ℂ) ^ a) ^ n := by
  have hv : (χ₀ g : ℂ) ^ n = 1 := by
    rw [← Circle.coe_pow]
    have hp : (χ₀ g) ^ n = (χ₀ ^ n) g := (ContinuousMonoidHom.pow_apply χ₀ n g).symm
    rw [hp, hn, PontryaginDual.one_apply, Circle.coe_one]
  rw [hx]
  change ((χ₀ g : ℂ) * (((ideleClassNorm F g : ℝ≥0) : ℝ) : ℂ) ^ a) ^ n = _
  rw [mul_pow, hv, one_mul]

private theorem excess_gamma_real_parameter (χ χ₀ : U𝔽) (hχ₀ : IsOfFinOrder χ₀) {a : ℂ}
    (hx : ideleClassNormTwist χ 0 = ideleClassNormTwist χ₀ a)
    (v : InfinitePlace F) (hv : v.IsReal) :
    (realHeckeCharacter_parameters χ v hv).exists.choose.1 = a := by
  obtain ⟨n, hn, hp⟩ := hχ₀.exists_pow_eq_one
  apply excess_gamma_radial_inj hn
  intro r hr
  let t := Units.mk0 r hr.ne'
  let e := (InfinitePlace.Completion.ringEquivRealOfIsReal hv).symm
  let u := Units.map e.toMonoidHom t
  let g := IdeleClassGroup.ofCompletion (𝓞 F) F v u
  have hloc := (realHeckeCharacter_parameters χ v hv).exists.choose_spec.2 t
  change ideleClassNormTwist χ 0 g = (‖r‖ : ℂ) ^ _ * (if 0 < r then 1 else (-1 : ℂ)) ^ _ at hloc
  rw [ite_eq_left hr, one_pow, mul_one, Real.norm_eq_abs, abs_of_pos hr] at hloc
  rw [← hloc, excess_gamma_twist_power χ χ₀ hx hp]
  have hnorm : (((ideleClassNorm F g : ℝ≥0) : ℝ)) = r := by
    dsimp only [g]
    rw [ideleClassNorm_ofCompletion, hv.mult_eq_one, pow_one]
    change ‖e r‖ = r
    exact ((InfinitePlace.Completion.isometryEquivRealOfIsReal hv).symm.isometry.norm_map_of_map_zero
      (map_zero e) r).trans (abs_of_pos hr)
  rw [hnorm]

private theorem excess_gamma_complex_parameter (χ χ₀ : U𝔽) (hχ₀ : IsOfFinOrder χ₀) {a : ℂ}
    (hx : ideleClassNormTwist χ 0 = ideleClassNormTwist χ₀ a)
    (v : InfinitePlace F) (hv : v.IsComplex) :
    (complexHeckeCharacter_parameters χ v hv).exists.choose.1 = a := by
  obtain ⟨n, hn, hp⟩ := hχ₀.exists_pow_eq_one
  apply excess_gamma_radial_inj hn
  intro r hr
  let y := Real.sqrt r
  have hy : 0 < y := Real.sqrt_pos.2 hr
  have hy' := Complex.ofReal_ne_zero.mpr hy.ne'
  have hsq : y ^ 2 = r := Real.sq_sqrt hr.le
  let t := Units.mk0 (y : ℂ) hy'
  let e := (InfinitePlace.Completion.ringEquivComplexOfIsComplex hv).symm
  let u := Units.map e.toMonoidHom t
  let g := IdeleClassGroup.ofCompletion (𝓞 F) F v u
  have hloc := (complexHeckeCharacter_parameters χ v hv).exists.choose_spec.2 t
  change ideleClassNormTwist χ 0 g = ((‖(y : ℂ)‖ ^ 2 : ℝ) : ℂ) ^ _ *
    ((y : ℂ) / (‖(y : ℂ)‖ : ℂ)) ^ _ at hloc
  rw [Complex.norm_of_nonneg hy.le, div_self hy', one_zpow, mul_one, hsq] at hloc
  rw [← hloc, excess_gamma_twist_power χ χ₀ hx hp]
  have hnorm : (((ideleClassNorm F g : ℝ≥0) : ℝ)) = r := by
    dsimp only [g]
    rw [ideleClassNorm_ofCompletion, hv.mult_eq_two, Units.val_pow_eq_pow_val, NNReal.coe_pow]
    change ‖e (y : ℂ)‖ ^ 2 = r
    have hi := (InfinitePlace.Completion.isometryEquivComplexOfIsComplex hv).symm.isometry.norm_map_of_map_zero
      (map_zero e) (y : ℂ)
    change ‖e (y : ℂ)‖ = ‖(y : ℂ)‖ at hi
    rw [hi, Complex.norm_of_nonneg hy.le, hsq]
  rw [hnorm]

private theorem excess_gamma_real_ne_zero (z : ℂ) (hz : 0 ≤ z.re) (hne : z ≠ 0)
    (r : ℝ) (hr : 0 ≤ r) : Complex.Gammaℝ (z + (r : ℂ)) ≠ 0 := by
  intro h
  obtain ⟨n, h⟩ := Complex.Gammaℝ_eq_zero_iff.mp h
  have hre := congrArg Complex.re h
  norm_num [Complex.mul_re] at hre
  have hn : n = 0 := by exact_mod_cast (show (n : ℝ) = 0 by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hr0 : r = 0 := by subst n; simp at hre; linarith
  exact hne (by simpa [hr0, hn] using h)

private theorem excess_gamma_analytic (χ χ₀ : U𝔽) (hχ₀ : IsOfFinOrder χ₀) (x : ℝ)
    (hx : ideleClassNormTwist χ 0 = ideleClassNormTwist χ₀ ((x : ℂ) * Complex.I))
    (s : ℂ) (hs : 0 ≤ s.re) (hne : s ≠ -((x : ℂ) * Complex.I)) :
    AnalyticAt ℂ (heckeGammaFactor χ) s := by
  classical
  let z := s + (x : ℂ) * Complex.I
  have hz : 0 ≤ z.re := by simpa [z] using hs
  have hnz : z ≠ 0 := fun h ↦ hne (eq_neg_of_add_eq_zero_left h)
  have hΓ : heckeGammaFactor χ s ≠ 0 := by
    unfold heckeGammaFactor
    apply Finset.prod_ne_zero_iff.mpr
    intro v _
    split_ifs with hv
    · dsimp only
      rw [excess_gamma_real_parameter χ χ₀ hχ₀ hx v hv]
      exact_mod_cast excess_gamma_real_ne_zero z hz hnz _ (Nat.cast_nonneg _)
    · dsimp only
      have hv' := InfinitePlace.not_isReal_iff_isComplex.mp hv
      rw [excess_gamma_complex_parameter χ χ₀ hχ₀ hx v hv']
      let k := (complexHeckeCharacter_parameters χ v hv').exists.choose.2.natAbs
      change Complex.Gammaℂ (z + (k : ℂ) / 2) / 2 ≠ 0
      apply (div_ne_zero · two_ne_zero)
      rw [← Complex.Gammaℝ_mul_Gammaℝ_add_one]
      refine mul_ne_zero ?_ (Complex.Gammaℝ_ne_zero_of_re_pos ?_)
      · simpa only [Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_natCast] using
          excess_gamma_real_ne_zero z hz hnz ((k : ℝ) / 2) (by positivity)
      · simp only [Complex.add_re, Complex.div_ofNat_re, Complex.natCast_re, Complex.one_re]
        positivity
  simpa only [inv_inv] using (((differentiable_inv_heckeGammaFactor χ).analyticAt s).fun_inv
    (inv_ne_zero hΓ))

-- A common pole translates, after taking a power, to a common pole of trivial-character
-- Euler factors. Those factors already have a common pole at zero.

private theorem excess_geometric_pole (q : ℕ) (hq : 1 < q) (a s : ℂ) :
    meromorphicOrderAt (fun z : ℂ ↦ (1 - a * (q : ℂ) ^ (-z))⁻¹) s < 0 ↔
      a * (q : ℂ) ^ (-s) = 1 := by
  let D (z : ℂ) := 1 - a * (q : ℂ) ^ (-z)
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (zero_lt_one.trans hq).ne'
  have hd (z : ℂ) : HasDerivAt D (a * (q : ℂ) ^ (-z) * Complex.log q) z := by
    have hpow := (hasDerivAt_neg' z).const_cpow (Or.inl hq0)
    convert (hpow.const_mul a).const_sub 1 using 1
    ring
  have ha : AnalyticAt ℂ D s := (show Differentiable ℂ D from fun z ↦ (hd z).differentiableAt).analyticAt s
  change meromorphicOrderAt D⁻¹ s < 0 ↔ _
  constructor
  · intro h
    by_contra hne
    exact (not_lt_of_ge (ha.inv (sub_ne_zero.mpr (Ne.symm hne))).meromorphicOrderAt_nonneg) h
  · intro h
    have hlog : Complex.log (q : ℂ) ≠ 0 := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg q)]
      exact Complex.ofReal_ne_zero.mpr (Real.log_pos (by exact_mod_cast hq)).ne'
    have hzero : D s = 0 := sub_eq_zero.mpr h.symm
    have hderiv : deriv D s ≠ 0 := by rwa [(hd s).deriv, h, one_mul]
    rw [meromorphicOrderAt_inv, ha.meromorphicOrderAt_eq,
      ha.analyticOrderAt_eq_one_of_zero_deriv_ne_zero hzero hderiv]
    exact WithTop.coe_lt_coe.mpr (show (-1 : ℤ) < 0 by decide)

private theorem excess_finite_pole (χ : U𝔽) (v : Primes) (s : ℂ) :
    meromorphicOrderAt (finiteHeckeEulerFactor χ v) s < 0 ↔
      (ideleClassNormTwist χ 0).IsUnramifiedAt v ∧
      (ideleClassNormTwist χ 0).localValue v * (v.asIdeal.absNorm : ℂ) ^ (-s) = 1 := by
  classical
  by_cases hu : (ideleClassNormTwist χ 0).IsUnramifiedAt v
  · have he : finiteHeckeEulerFactor χ v = fun z : ℂ ↦
        (1 - (ideleClassNormTwist χ 0).localValue v * (v.asIdeal.absNorm : ℂ) ^ (-z))⁻¹ := by
      funext z; rw [finiteHeckeEulerFactor, ite_eq_left hu]
    rw [he, excess_geometric_pole _ (HeightOneSpectrum.one_lt_absNorm v)]
    simp [hu]
  · have he : finiteHeckeEulerFactor χ v = fun _ : ℂ ↦ 1 := by
      funext z; rw [finiteHeckeEulerFactor, ite_eq_right hu]
    simp [he, hu, meromorphicOrderAt_const]

private theorem excess_kill_phase (χ χ₀ : U𝔽) (N : ℕ) (hN : χ₀ ^ N = 1) (b s : ℂ)
    (hx : ideleClassNormTwist χ 0 = ideleClassNormTwist χ₀ b) (v : Primes)
    (hv : meromorphicOrderAt (finiteHeckeEulerFactor χ v) s < 0) :
    (v.asIdeal.absNorm : ℂ) ^ (-((s + b) * (N : ℂ))) = 1 := by
  obtain ⟨hu, hp⟩ := (excess_finite_pole χ v s).mp hv
  let val : Valuation (v.adicCompletion F) (WithZero (Multiplicative ℤ)) := Valued.v
  obtain ⟨π, hπ⟩ := val.exists_isUniformizer_of_isCyclic_of_nontrivial
  let u := Units.mk0 (π : v.adicCompletion F) hπ.ne_zero
  let g := IdeleClassGroup.ofAdicCompletion (𝓞 F) F v u
  have hnorm : (((ideleClassNorm F g : ℝ≥0) : ℝ) : ℂ) = ((v.asIdeal.absNorm : ℝ)⁻¹ : ℝ) := by
    apply congrArg Complex.ofReal
    dsimp only [g]
    rw [ideleClassNorm_ofAdicCompletion]
    have hval : Valued.v (π : v.adicCompletion F) = WithZero.exp (-1 : ℤ) := hπ.trans
      (congrArg Units.val (Valuation.IsRankOneDiscrete.generator_eq_exp_neg_one_of_surjective
        (v.valuedAdicCompletion_surjective F)))
    change ‖(π : v.adicCompletion F)‖ = (v.asIdeal.absNorm : ℝ)⁻¹
    rw [FinitePlace.norm_def, hval, WithZeroMulInt.toNNReal_neg_apply _ (by simp)]
    simp
  have he : (ideleClassNormTwist χ 0).localValue v =
      (χ₀ g : ℂ) * (v.asIdeal.absNorm : ℂ) ^ (-b) := by
    rw [hu.localValue_eq u hπ, hx, HeckeCharacter.restrict, MulChar.ofUnitHom_coe]
    change (χ₀ g : ℂ) * (((ideleClassNorm F g : ℝ≥0) : ℝ) : ℂ) ^ b = _
    rw [hnorm, Complex.ofReal_inv, Complex.inv_cpow_ofReal_nonneg (Nat.cast_nonneg _) b,
      ← Complex.cpow_neg, Complex.ofReal_natCast]
  have hq0 : (v.asIdeal.absNorm : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr
    (zero_lt_one.trans (HeightOneSpectrum.one_lt_absNorm v)).ne'
  rw [he, mul_assoc, ← Complex.cpow_add _ _ hq0, ← neg_add, add_comm b s] at hp
  have hroot : (χ₀ g : ℂ) ^ N = 1 := by
    have hunit : (χ₀ g) ^ N = 1 := by
      exact (ContinuousMonoidHom.pow_apply (χ₀ : C𝔽 →ₜ* Circle) N g).symm.trans
        (DFunLike.congr_fun hN g)
    exact (map_pow Circle.coeHom (χ₀ g) N).symm.trans (by rw [hunit, map_one])
  have hpN := congrArg (fun z : ℂ ↦ z ^ N) hp
  rw [← neg_mul, Complex.cpow_mul_nat]
  simpa only [mul_pow, hroot, one_mul, one_pow] using hpN

private theorem excess_same_prime (χ χ₀ : U𝔽) (hχ₀ : IsOfFinOrder χ₀) (x : ℝ)
    (hx : ideleClassNormTwist χ 0 = ideleClassNormTwist χ₀ ((x : ℂ) * Complex.I))
    (S : Finset Primes) (s : ℂ) (hne : s ≠ -((x : ℂ) * Complex.I)) (v w : S)
    (hv : meromorphicOrderAt (finiteHeckeEulerFactor χ v.val) s < 0)
    (hw : meromorphicOrderAt (finiteHeckeEulerFactor χ w.val) s < 0) :
    (v.val : Primes).under (𝓞 ℚ) = w.val.under (𝓞 ℚ) := by
  by_contra hp
  obtain ⟨N, hpos, hN⟩ := hχ₀.exists_pow_eq_one
  have hS : ideleClassNormTwist (1 : U𝔽) 0 ∈ unramifiedOutside F S :=
    fun t _ ↦ (excess_trivial_local t).1
  have hsub := finiteHeckeEulerFactors_common_pole_subsingleton (1 : U𝔽) hS v w
    (excess_trivial_local v.val).1 (excess_trivial_local w.val).1 hp
  have htriv (t : Primes) (z : ℂ) (hz : (t.asIdeal.absNorm : ℂ) ^ (-z) = 1) :
      meromorphicOrderAt (finiteHeckeEulerFactor (1 : U𝔽) t) z < 0 := by
    obtain ⟨hu, hval⟩ := excess_trivial_local t
    exact (excess_finite_pole _ _ _).mpr ⟨hu, by rw [hval, one_mul, hz]⟩
  have hzero : (s + (x : ℂ) * Complex.I) * N = 0 := hsub
    ⟨htriv v.val _ (excess_kill_phase χ χ₀ N hN _ s hx v.val hv),
     htriv w.val _ (excess_kill_phase χ χ₀ N hN _ s hx w.val hw)⟩
    ⟨htriv v.val 0 (by simp), htriv w.val 0 (by simp)⟩
  exact hne (eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hzero).resolve_right
    (Nat.cast_ne_zero.mpr hpos.ne')))

private theorem excess_finite_inv_analyticAt (χ : U𝔽) (v : Primes) (s : ℂ) :
    AnalyticAt ℂ (fun z ↦ (finiteHeckeEulerFactor χ v z)⁻¹) s := by
  apply Differentiable.analyticAt
  unfold finiteHeckeEulerFactor
  split_ifs
  · simp only [inv_inv]
    have hq : (v.asIdeal.absNorm : ℂ) ≠ 0 := by
      exact_mod_cast (zero_lt_one.trans (HeightOneSpectrum.one_lt_absNorm v)).ne'
    fun_prop (disch := simp [hq])
  · exact differentiable_const _

private theorem excess_finite_meromorphicAt (χ : U𝔽) (v : Primes) (s : ℂ) :
    MeromorphicAt (finiteHeckeEulerFactor χ v) s := by
  simpa only [Pi.inv_def, inv_inv] using (excess_finite_inv_analyticAt χ v s).meromorphicAt.inv

private theorem excess_finite_product_meromorphicAt (χ : U𝔽) (S : Finset Primes) (s : ℂ) :
    MeromorphicAt (fun z ↦ ∏ v : S, finiteHeckeEulerFactor χ v.val z) s :=
  MeromorphicAt.fun_prod fun v _ ↦ excess_finite_meromorphicAt χ v.val s

private theorem excess_finite_order_over_prime (χ : U𝔽) (S : Finset Primes) (p : RatPrimes)
    (s : ℂ) : -(degree : WithTop ℤ) ≤
      ∑ v ∈ overₚ(S, p), meromorphicOrderAt (finiteHeckeEulerFactor χ v) s := by
  let T := overₚ(S, p)
  let R := reciprocalPartialHeckeEulerProduct χ T
  have hR : AnalyticAt ℂ R s :=
    T.analyticAt_fun_prod fun v _ ↦ excess_finite_inv_analyticAt χ v s
  have hprod : (fun z ↦ ∏ v ∈ T, finiteHeckeEulerFactor χ v z) = R⁻¹ := by
    funext z
    simp [R, reciprocalPartialHeckeEulerProduct, Finset.prod_inv_distrib]
  have hbound : analyticOrderAt R s ≤ (degree : ℕ∞) :=
    let h := reciprocalEulerProduct_over_prime_order_le χ S p s
    h.1.trans h.2
  change _ ≤ ∑ v ∈ T, meromorphicOrderAt (finiteHeckeEulerFactor χ v) s
  rw [← meromorphicOrderAt_fun_prod (fun v (_ : v ∈ T) ↦ excess_finite_meromorphicAt χ v s),
    hprod, meromorphicOrderAt_inv, hR.meromorphicOrderAt_eq]
  lift analyticOrderAt R s to ℕ using ne_top_of_le_ne_top (ENat.natCast_ne_top _) hbound with n
  have hn : n ≤ degree := by exact_mod_cast hbound
  change ((-((degree : ℕ) : ℤ) : ℤ) : WithTop ℤ) ≤ ((-(n : ℤ) : ℤ) : WithTop ℤ)
  exact WithTop.coe_le_coe.mpr (neg_le_neg (by exact_mod_cast hn))

private theorem excess_finite_order (χ χ₀ : U𝔽) (hχ₀ : IsOfFinOrder χ₀) (x : ℝ)
    (hx : ideleClassNormTwist χ 0 = ideleClassNormTwist χ₀ ((x : ℂ) * Complex.I))
    (S : Finset Primes) (s : ℂ) (hne : s ≠ -((x : ℂ) * Complex.I)) :
    -(degree : WithTop ℤ) ≤ meromorphicOrderAt (fun z ↦ ∏ v : S, finiteHeckeEulerFactor χ v.val z) s := by
  classical
  have hprod : (fun z ↦ ∏ v : S, finiteHeckeEulerFactor χ v.val z) =
      (fun z ↦ ∏ v ∈ S, finiteHeckeEulerFactor χ v z) :=
    funext fun z ↦ Finset.prod_coe_sort S (fun v ↦ finiteHeckeEulerFactor χ v z)
  rw [hprod, meromorphicOrderAt_fun_prod (fun v (_ : v ∈ S) ↦ excess_finite_meromorphicAt χ v s)]
  by_cases h : ∃ v : S, meromorphicOrderAt (finiteHeckeEulerFactor χ v.val) s < 0
  · obtain ⟨v, hv⟩ := h
    refine (excess_finite_order_over_prime χ S (v.val.under (𝓞 ℚ)) s).trans ?_
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    intro w hw houtside
    exact le_of_not_gt fun hwneg ↦ houtside (Finset.mem_filter.mpr
      ⟨hw, excess_same_prime χ χ₀ hχ₀ x hx S s hne ⟨w, hw⟩ v hwneg hv⟩)
  · have hdeg : -(degree : WithTop ℤ) ≤ 0 := by
      change ((-((degree : ℕ) : ℤ) : ℤ) : WithTop ℤ) ≤ ((0 : ℤ) : WithTop ℤ)
      exact WithTop.coe_le_coe.mpr (neg_nonpos.mpr (Int.natCast_nonneg _))
    exact hdeg.trans (Finset.sum_nonneg fun w hw ↦ le_of_not_gt fun hn ↦ h ⟨⟨w, hw⟩, hn⟩)

-- The epsilon factor and the reciprocal dual Euler product are holomorphic, so passing
-- from the Euler product to the correcting factor cannot increase a pole order.

private theorem excess_differentiable_inv (η : PontryaginDual Jₛ) :
    let j := (⟨Circle.coeHom, continuous_subtype_val⟩ : Circle →ₜ* ℂ)
    Differentiable ℂ (fun z ↦ (sLocalHeckeL (F := F) (S := S) (twistₛ (j.comp η) z))⁻¹) := by
  classical
  obtain ⟨ψ, h, hη, -⟩ := sLocal_character_extension (F := F) (S := S) η
  dsimp only
  simp_rw [sLocalHeckeL_eq_partialEulerProduct η ψ h hη, mul_inv, ← Finset.prod_inv_distrib]
  refine (differentiable_inv_heckeGammaFactor ψ).mul (Differentiable.fun_finsetProd fun v _ ↦ ?_)
  unfold finiteHeckeEulerFactor
  split_ifs
  · simp_rw [inv_inv]
    have hq : (v.val.asIdeal.absNorm : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr
      (Ideal.absNorm_eq_zero_iff.not.mpr v.val.ne_bot)
    exact (differentiable_const _).sub ((differentiable_const _).mul
      (differentiable_neg.const_cpow (Or.inl hq)))
  · simp_rw [inv_one]
    exact differentiable_const _

private theorem excess_dual (η : PontryaginDual Jₛ) (z : ℂ) :
    let j : Circle →ₜ* ℂ := ⟨Circle.coeHom, continuous_subtype_val⟩
    dualQuasiCharacter mₛ (isProperMap_sIdeleQuotientNorm F S).continuous (twistₛ (j.comp η) z) =
      twistₛ (j.comp η⁻¹) (1 - z) := by
  dsimp only
  ext1 u
  let N : ℂ := (((mₛ u : ℝ≥0) : ℝ) : ℂ)
  have hN : N ≠ 0 := Complex.ofReal_ne_zero.mpr (NNReal.coe_ne_zero.mpr (mₛ u).ne_zero)
  change N * twistₛ _ z u⁻¹ = (η⁻¹ u : ℂ) * N ^ (1 - z)
  rw [map_inv]
  change N * ((η u : ℂ) * N ^ z)⁻¹ = (η u : ℂ)⁻¹ * N ^ (1 - z)
  rw [mul_inv_rev, Complex.cpow_sub 1 z hN, Complex.cpow_one, div_eq_mul_inv]
  ac_rfl

private theorem excess_euler_ratio (η : PontryaginDual Jₛ) (s : ℂ) :
    let j : Circle →ₜ* ℂ := ⟨Circle.coeHom, continuous_subtype_val⟩
    let C := twistₛ (j.comp η)
    let D (z : ℂ) := twistₛ (j.comp η⁻¹) (1 - z)
    (fun z ↦ sLocalRhoFactor (C z)) =ᶠ[𝓝[≠] s]
      fun z ↦ (sLocalEpsilonFactor (C z) * (sLocalHeckeL (D z))⁻¹) * sLocalHeckeL (C z) := by
  intro j C D
  filter_upwards [(sLocalRhoFactor_eq_epsilon_mul η).filter_mono (nhdsNE_le_codiscrete s)] with z hz
  change sLocalRhoFactor (C z) = sLocalEpsilonFactor (C z) * (_ / _) at hz
  rw [hz, excess_dual η z]
  rw [div_eq_mul_inv, mul_assoc, mul_comm (sLocalHeckeL (C z))]

private theorem excess_correction_analytic (η : PontryaginDual Jₛ) (s : ℂ) :
    let j : Circle →ₜ* ℂ := ⟨Circle.coeHom, continuous_subtype_val⟩
    let C := twistₛ (j.comp η)
    let D (z : ℂ) := twistₛ (j.comp η⁻¹) (1 - z)
    AnalyticAt ℂ (fun z ↦ sLocalEpsilonFactor (C z) * (sLocalHeckeL (D z))⁻¹) s := by
  intro j C D
  let I (z : ℂ) := (sLocalHeckeL (twistₛ (j.comp η⁻¹) z))⁻¹
  have hI : AnalyticAt ℂ I (1 - s) := (excess_differentiable_inv (η⁻¹)).analyticAt (1 - s)
  have hR : AnalyticAt ℂ (fun z : ℂ ↦ 1 - z) s := by fun_prop
  have hIR : AnalyticAt ℂ (I ∘ (fun z : ℂ ↦ 1 - z)) s := hI.comp hR
  have hE : AnalyticAt ℂ (fun z ↦ sLocalEpsilonFactor (C z)) s := (sLocalEpsilonFactor_entire η) s trivial
  exact hE.mul hIR

private theorem excess_L_meromorphic (η : PontryaginDual Jₛ) (s : ℂ) :
    let j : Circle →ₜ* ℂ := ⟨Circle.coeHom, continuous_subtype_val⟩
    let C := twistₛ (j.comp η)
    MeromorphicAt (fun z ↦ sLocalHeckeL (C z)) s := by
  intro j C
  let L (z : ℂ) := sLocalHeckeL (C z)
  have hm : MeromorphicAt L⁻¹ s := ((excess_differentiable_inv η).analyticAt s).meromorphicAt
  simpa only [inv_inv] using hm.inv

private theorem excess_order_ge_L (η : PontryaginDual Jₛ) (s : ℂ) :
    let j : Circle →ₜ* ℂ := ⟨Circle.coeHom, continuous_subtype_val⟩
    let C := twistₛ (j.comp η)
    meromorphicOrderAt (fun z ↦ sLocalHeckeL (C z)) s ≤
      meromorphicOrderAt (fun z ↦ sLocalRhoFactor (C z)) s := by
  intro j C
  let D (z : ℂ) := twistₛ (j.comp η⁻¹) (1 - z)
  let A (z : ℂ) := sLocalEpsilonFactor (C z) * (sLocalHeckeL (D z))⁻¹
  let L (z : ℂ) := sLocalHeckeL (C z)
  have hA : AnalyticAt ℂ A s := excess_correction_analytic η s
  have hm : MeromorphicAt L s := excess_L_meromorphic η s
  have heq : (fun z ↦ sLocalRhoFactor (C z)) =ᶠ[𝓝[≠] s] A * L := excess_euler_ratio η s
  rw [meromorphicOrderAt_congr heq, meromorphicOrderAt_mul hA.meromorphicAt hm]
  exact le_add_of_nonneg_left hA.meromorphicOrderAt_nonneg

private theorem excess_order_le_of_factors (s : ℂ)
    (hΓ : AnalyticAt ℂ (heckeGammaFactor (F := F) χ) s)
    (hmer : MeromorphicAt (fun z ↦ ∏ v : S, finiteHeckeEulerFactor χ v.val z) s)
    (hb : -(degree : WithTop ℤ) ≤
      meromorphicOrderAt (fun z ↦ ∏ v : S, finiteHeckeEulerFactor χ v.val z) s) :
    sLocalRhoPoleOrder (chartₛ(χ, hχ) s) ≤ degree := by
  obtain ⟨η, hη⟩ := excess_unitary_restriction χ hχ
  let j : Circle →ₜ* ℂ := ⟨Circle.coeHom, continuous_subtype_val⟩
  let C := twistₛ (j.comp η)
  have hc : sIdeleRestriction F S ⟨ideleClassNormTwist χ 0, hχ⟩ = C 0 := by
    rw [hη]
    ext1 g
    change (η g : ℂ) = (η g : ℂ) * _ ^ (0 : ℂ)
    rw [Complex.cpow_zero, mul_one]
  have he : (fun z ↦ sLocalHeckeL (C z)) = (heckeGammaFactor χ) *
      (fun z ↦ ∏ v : S, finiteHeckeEulerFactor χ v.val z) :=
    funext (sLocalHeckeL_eq_partialEulerProduct η χ hχ hc)
  have hle := excess_order_ge_L η s
  change meromorphicOrderAt (fun z ↦ sLocalHeckeL (C z)) s ≤ _ at hle
  rw [he, meromorphicOrderAt_mul hΓ.meromorphicAt hmer] at hle
  have h := (add_le_add hΓ.meromorphicOrderAt_nonneg hb).trans hle
  rw [zero_add] at h
  have hdeg : -(degree : WithTop ℤ) ≤ 0 :=
    WithTop.coe_le_coe.mpr (neg_nonpos.mpr (Int.natCast_nonneg degree))
  have hmin := le_min hdeg h
  rw [← excess_orderBound_eq, sLocalIdelicOrderBound_eq_neg_poleOrder] at hmin
  rw [hη]
  exact_mod_cast neg_le_neg_iff.mp (WithTop.coe_le_coe.mp hmin)

/-- Outside the finitely many radial parameters, the archimedean product is
holomorphic in the closed right half-plane. -/
private theorem exists_excess_gamma_parameters (χ : U𝔽) :
    ∃ A : InfinitePlace F → ℂ, ∀ s : ℂ, 0 ≤ s.re →
      (∀ v, s ≠ A v) → AnalyticAt ℂ (heckeGammaFactor χ) s := by
  classical
  let a (v : InfinitePlace F) : ℂ := if hv : v.IsReal then
    (realHeckeCharacter_parameters χ v hv).exists.choose.1 else
    (complexHeckeCharacter_parameters χ v (InfinitePlace.not_isReal_iff_isComplex.mp hv)).exists.choose.1
  refine ⟨fun v ↦ -a v, fun s hs hne ↦ ?_⟩
  have hΓ : heckeGammaFactor χ s ≠ 0 := by
    unfold heckeGammaFactor
    apply Finset.prod_ne_zero_iff.mpr
    intro v _
    have hn : s + a v ≠ 0 := fun h ↦ hne v (eq_neg_of_add_eq_zero_left h)
    have ha : (a v).re = 0 := by
      dsimp only [a]
      split_ifs with hv
      · exact (realHeckeCharacter_parameters χ v hv).exists.choose_spec.1
      · exact (complexHeckeCharacter_parameters χ v _).exists.choose_spec.1
    have hz : 0 ≤ (s + a v).re := by simpa only [Complex.add_re, ha, add_zero] using hs
    split_ifs with hv
    · dsimp only
      have hv' : a v = _ := dite_eq_left hv
      rw [← hv']
      exact_mod_cast excess_gamma_real_ne_zero (s + a v) hz hn _ (Nat.cast_nonneg _)
    · dsimp only
      have hc := InfinitePlace.not_isReal_iff_isComplex.mp hv
      let k := (complexHeckeCharacter_parameters χ v hc).exists.choose.2.natAbs
      change Complex.Gammaℂ (s + (complexHeckeCharacter_parameters χ v hc).exists.choose.1 + (k : ℂ) / 2) / 2 ≠ 0
      rw [← show a v = _ from dite_eq_right hv]
      apply (div_ne_zero · two_ne_zero)
      rw [← Complex.Gammaℝ_mul_Gammaℝ_add_one]
      refine mul_ne_zero ?_ (Complex.Gammaℝ_ne_zero_of_re_pos ?_)
      · simpa only [Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_natCast] using
          excess_gamma_real_ne_zero (s + a v) hz hn ((k : ℝ) / 2) (by positivity)
      · rw [Complex.add_re, Complex.add_re (s + a v), Complex.div_ofNat_re, Complex.natCast_re, Complex.one_re]
        positivity
  simpa only [inv_inv] using (((differentiable_inv_heckeGammaFactor χ).analyticAt s).fun_inv
    (inv_ne_zero hΓ))

open Classical in
/-- Paper: Theorem 8.1.3.2(3), p. 408.
Excess pole orders at finite-place poles can occur at at most the number of infinite
places plus the number of unordered pairs of unramified finite places. -/
theorem sLocalRhoPoleOrder_exceptions_encard_le :
    let S₀ := S.filter (fun v ↦ (ideleClassNormTwist (F := F) χ 0).IsUnramifiedAt v)
    {s : ℂ | degree < sLocalRhoPoleOrder (chartₛ(χ, hχ) s) ∧
      ∃ v ∈ S₀, meromorphicOrderAt (finiteHeckeEulerFactor χ v) s < 0}.encard ≤
        (archCount + S₀.card.choose 2 : ℕ) := by
  classical
  dsimp only
  let S₀ := S.filter (fun v ↦ (ideleClassNormTwist (F := F) χ 0).IsUnramifiedAt v)
  let pole (v : Primes) (s : ℂ) := meromorphicOrderAt (finiteHeckeEulerFactor χ v) s < 0
  obtain ⟨A, hA⟩ := exists_excess_gamma_parameters χ
  let common (P : Finset Primes) (s : ℂ) := ∀ v ∈ P, pole v s
  let B (P : Finset Primes) : ℂ := if h : ∃ s, common P s then h.choose else 0
  let E := Finset.univ.image A ∪ (S₀.powersetCard 2).image B
  have hsub : {s : ℂ | degree < sLocalRhoPoleOrder (chartₛ(χ, hχ) s) ∧
      ∃ v ∈ S₀, pole v s} ⊆ (E : Set ℂ) := by
    intro s hs
    obtain ⟨hex, v, hv, hp⟩ := hs
    by_cases harch : ∃ w, s = A w
    · obtain ⟨w, hw⟩ := harch
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨w, Finset.mem_univ _, hw.symm⟩)
    have hre : 0 ≤ s.re := by
      by_contra! hn
      have hi := sLocalRhoPoleOrder_le_archimedean_of_re_neg χ hχ hn
      rw [InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces] at hi
      have hdeg := InfinitePlace.card_add_two_mul_card_eq_rank (K := F)
      omega
    have hΓ := hA s hre (fun w he ↦ harch ⟨w, he⟩)
    have hvS := (Finset.mem_filter.mp hv).1
    have hw : ∃ w ∈ S, pole w s ∧ w.under (𝓞 ℚ) ≠ v.under (𝓞 ℚ) := by
      by_contra! h
      apply (not_le.mpr hex)
      apply excess_order_le_of_factors χ hχ s hΓ (excess_finite_product_meromorphicAt χ S s)
      rw [show (fun z ↦ ∏ w : S, finiteHeckeEulerFactor χ w.val z) =
          (fun z ↦ ∏ w ∈ S, finiteHeckeEulerFactor χ w z) from
          funext fun z ↦ Finset.prod_coe_sort S (fun w ↦ finiteHeckeEulerFactor χ w z)]
      rw [meromorphicOrderAt_fun_prod (fun w (_ : w ∈ S) ↦ excess_finite_meromorphicAt χ w s)]
      refine (excess_finite_order_over_prime χ S (v.under (𝓞 ℚ)) s).trans ?_
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro w hw hn
      exact le_of_not_gt fun hpw ↦ hn (Finset.mem_filter.mpr ⟨hw, h w hw hpw⟩)
    obtain ⟨w, hwS, hw, hdiff⟩ := hw
    have hwU := ((excess_finite_pole χ w s).mp hw).1
    let P : Finset Primes := {w, v}
    have hne : w ≠ v := fun he ↦ hdiff (congrArg (fun u : Primes ↦ u.under (𝓞 ℚ)) he)
    have hmem : P ∈ S₀.powersetCard 2 := Finset.mem_powersetCard.mpr
      ⟨Finset.insert_subset (Finset.mem_filter.mpr ⟨hwS, hwU⟩) (Finset.singleton_subset_iff.mpr hv),
        by simp [P, hne]⟩
    have hcs : common P s := by simpa [common, P] using And.intro hw hp
    have hexs : ∃ z, common P z := ⟨s, hcs⟩
    have hB : common P (B P) := by simpa only [B, dite_eq_left hexs] using hexs.choose_spec
    have he := finiteHeckeEulerFactors_common_pole_subsingleton χ hχ ⟨w, hwS⟩ ⟨v, hvS⟩
      hwU (Finset.mem_filter.mp hv).2 hdiff
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨P, hmem,
      he ⟨hB w (by simp [P]), hB v (by simp [P])⟩ ⟨hw, hp⟩⟩)
  refine (Set.encard_mono hsub).trans ?_
  rw [Set.encard_coe_eq_coe_finsetCard]
  exact_mod_cast (Finset.card_union_le _ _).trans
    ((Nat.add_le_add (Finset.card_image_le) (Finset.card_image_le)).trans_eq
      (by rw [Finset.card_univ, Finset.card_powersetCard]))

/-- Paper: Theorem 8.1.3.2(3)(a), p. 408. Two Euler factors over different primes
of a finite-order norm twist share a pole exactly at the translated origin, when both
finite-order local characters are unramified with trivial uniformizer value. -/
theorem finiteHeckeEulerFactors_common_pole_normTwist_iff (χ₀ : U𝔽) (hχ₀ : IsOfFinOrder χ₀)
    (x : ℝ) (hx : ideleClassNormTwist χ 0 = ideleClassNormTwist χ₀ ((x : ℂ) * Complex.I))
    (v w : Primes) (hp : v.under (𝓞 ℚ) ≠ w.under (𝓞 ℚ)) (s : ℂ) :
    (meromorphicOrderAt (finiteHeckeEulerFactor χ v) s < 0 ∧
      meromorphicOrderAt (finiteHeckeEulerFactor χ w) s < 0) ↔
      s = -((x : ℂ) * Complex.I) ∧ (ideleClassNormTwist χ₀ 0).IsUnramifiedAt v ∧
      (ideleClassNormTwist χ₀ 0).localValue v = 1 ∧ (ideleClassNormTwist χ₀ 0).IsUnramifiedAt w ∧
      (ideleClassNormTwist χ₀ 0).localValue w = 1 := by
  classical
  let b : ℂ := (x : ℂ) * Complex.I
  have hshift (u : Primes) :
      meromorphicOrderAt (finiteHeckeEulerFactor χ u) s =
        meromorphicOrderAt (finiteHeckeEulerFactor χ₀ u) (s + b) := by
    rw [show finiteHeckeEulerFactor χ u = finiteHeckeEulerFactor χ₀ u ∘ (· + b) from
      funext fun z ↦ eulerFactor_twist χ₀ χ b hx z u]
    exact meromorphicOrderAt_comp_add_const_eq_meromorphicOrderAt
  have hzero (u : Primes) :
      meromorphicOrderAt (finiteHeckeEulerFactor χ₀ u) 0 < 0 ↔
        (ideleClassNormTwist χ₀ 0).IsUnramifiedAt u ∧
          (ideleClassNormTwist χ₀ 0).localValue u = 1 := by
    simpa only [neg_zero, Complex.cpow_zero, mul_one] using excess_finite_pole χ₀ u 0
  constructor
  · rintro ⟨hv, hw⟩
    have hs : s = -b := by
      by_contra hne
      exact hp (excess_same_prime χ χ₀ hχ₀ x hx {v, w} s hne
        ⟨v, by simp⟩ ⟨w, by simp⟩ hv hw)
    have hsum : s + b = 0 := by rw [hs, neg_add_cancel]
    rw [hshift, hsum] at hv hw
    exact ⟨hs, (hzero v).mp hv |>.1, (hzero v).mp hv |>.2,
      (hzero w).mp hw |>.1, (hzero w).mp hw |>.2⟩
  · rintro ⟨hs, hv, hv', hw, hw'⟩
    have hsum : s + b = 0 := by rw [hs, neg_add_cancel]
    rw [hshift v, hshift w, hsum]
    exact ⟨(hzero v).mpr ⟨hv, hv'⟩, (hzero w).mpr ⟨hw, hw'⟩⟩

/-- Paper: Theorem 8.1.3.2(3)(a), p. 408.
For a finite-order character twisted by an imaginary norm power, an excess pole order
can occur only at the negative of that twist parameter. -/
theorem sLocalRhoPoleOrder_excess_eq_neg_normTwist (χ₀ : U𝔽) (hχ₀ : IsOfFinOrder χ₀) (x : ℝ)
    (hx : ideleClassNormTwist χ 0 = ideleClassNormTwist χ₀ ((x : ℂ) * Complex.I))
    {s : ℂ} (hs : degree < sLocalRhoPoleOrder (chartₛ(χ, hχ) s)) :
    s = -((x : ℂ) * Complex.I) := by
  by_contra hne
  apply (not_le.mpr hs)
  by_cases hneg : s.re < 0
  · refine (sLocalRhoPoleOrder_le_archimedean_of_re_neg χ hχ hneg).trans ?_
    rw [InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
      ← InfinitePlace.card_add_two_mul_card_eq_rank]
    omega
  · exact excess_order_le_of_factors χ hχ s
      (excess_gamma_analytic χ χ₀ hχ₀ x hx s (le_of_not_gt hneg) hne)
      (excess_finite_product_meromorphicAt χ S s)
      (excess_finite_order χ χ₀ hχ₀ x hx S s hne)

set_option quotPrecheck false

section AlgebraicTwists

variable (η : HeckeCharacter (𝓞 F) F) (s₀ : ℂ)

/-- The algebraic infinity type on the identity components is an integral power at a
real place and a monomial in z and its conjugate at a complex place. -/
local notation "algebraicInfinityType(" c ")" =>
  (∀ w : InfinitePlace F,
    (∀ hw : w.IsReal, ∃ a : ℤ, ∀ z : ℝˣ, 0 < (z : ℝ) →
      infinitePlaceRestriction F w c
        (Units.map (InfinitePlace.Completion.ringEquivRealOfIsReal hw).symm.toMonoidHom z) =
        ((z : ℝ) : ℂ) ^ a) ∧
    (∀ hw : w.IsComplex, ∃ a b : ℤ, ∀ z : ℂˣ, infinitePlaceRestriction F w c
        (Units.map (InfinitePlace.Completion.ringEquivComplexOfIsComplex hw).symm.toMonoidHom z) =
        (z : ℂ) ^ a * (star (z : ℂ)) ^ b))

local notation "fourExponentials" =>
  (∀ a b : Fin 2 → ℂ, LinearIndependent ℚ a → LinearIndependent ℚ b →
    ∃ i j, ¬ IsAlgebraic ℚ (Complex.exp (a i * b j)))

/-- The value at a unit in the finite valuation ring has finite order. -/
private theorem finiteUnit_character_order (η : HeckeCharacter (𝓞 F) F) (v : Primes)
    (u : (v.adicCompletion F)ˣ) (hu : Valued.v u.val = 1) :
    IsOfFinOrder (finitePlaceRestriction F v η u) := by
  let O := v.adicCompletionIntegers F
  let k : Oˣ →* (v.adicCompletion F)ˣ := Units.map O.subtype.toMonoidHom
  have hk : Continuous k := (continuous_subtype_val : Continuous
    (fun a : O ↦ (a : v.adicCompletion F))).units_map O.subtype.toMonoidHom
  let c := (finitePlaceRestriction F v η).comp
    (⟨k, hk⟩ : Oˣ →ₜ* (v.adicCompletion F)ˣ)
  have hU : c ⁻¹' Metric.ball (1 : ℂ) 1 ∈ 𝓝 (1 : Oˣ) := by
    apply c.continuous.continuousAt.preimage_mem_nhds
    change Metric.ball (1 : ℂ) 1 ∈ 𝓝 (c 1)
    rw [map_one]
    exact Metric.ball_mem_nhds _ zero_lt_one
  let : CompactSpace O := compactSpace_adicCompletionIntegers v
  let : CompactSpace Oˣ := compactSpace_units_of_compactSpace O
  let : TotallyDisconnectedSpace Oˣ := ⟨isTotallyDisconnected_of_image Units.continuous_val.continuousOn
    Units.val_injective (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩
  obtain ⟨H, hK, hsub⟩ := exists_compact_openSubgroup_sub_mem_nhds hU
  let : CompactSpace H := isCompact_iff_compactSpace.mp hK
  let f := c.toMonoidHom.comp H.toSubgroup.subtype
  have hf : f = 1 := monoidHom_eq_one_of_compact_range_subset_ball f
    (isCompact_range (c.continuous.comp continuous_subtype_val))
    (by rintro _ ⟨z, rfl⟩; exact hsub z.property)
  have hu' := HeightOneSpectrum.adicCompletionIntegers.mem_units_iff_valued_eq_one.mpr hu
  let x : Oˣ := O.toSubmonoid.unitsEquivUnitsType ⟨u, hu'⟩
  obtain ⟨n, hn, hpow⟩ := (isOfFinOrder_of_finite (QuotientGroup.mk x : Oˣ ⧸ H.toSubgroup)).exists_pow_eq_one
  have hm : x ^ n ∈ H := (QuotientGroup.eq_one_iff (x ^ n)).mp (by
    change QuotientGroup.mk' H.toSubgroup (x ^ n) = 1
    rw [map_pow]
    exact hpow)
  have hc : c x ^ n = 1 := by
    rw [← map_pow]
    exact DFunLike.congr_fun hf (⟨x ^ n, hm⟩ : H)
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, hc⟩

/-- Local character values on valuation-ring units are algebraic. -/
private theorem algebraicTwist_finite_unit_algebraic (v : Primes)
    (u : (v.adicCompletion F)ˣ) (hu : Valued.v u.val = 1) :
    IsAlgebraic ℚ (finitePlaceRestriction F v η u) := by
  obtain ⟨n, hn, hpow⟩ := (finiteUnit_character_order η v u hu).exists_pow_eq_one
  apply IsAlgebraic.of_pow hn
  rw [hpow]
  exact isAlgebraic_one

/-- Integral powers preserve algebraicity. -/
private theorem algebraicTwist_isAlgebraic_zpow {z : ℂ} (hz : IsAlgebraic ℚ z) (n : ℤ) :
    IsAlgebraic ℚ (z ^ n) := by
  cases n with
  | ofNat n => simpa only [Int.ofNat_eq_natCast, zpow_natCast] using hz.pow n
  | negSucc n => rw [zpow_negSucc]; exact (hz.pow _).inv

/-- An algebraic infinity type has algebraic value on the infinite coordinate of a
principal idèle. -/
private theorem algebraicTwist_infinite_principal_algebraic (hη : algebraicInfinityType(η))
    (w : InfinitePlace F) (x : Fˣ) :
    IsAlgebraic ℚ (infinitePlaceRestriction F w η
      (Units.map (algebraMap F w.Completion).toMonoidHom x)) := by
  let u := Units.map (algebraMap F w.Completion).toMonoidHom x
  have ha : IsAlgebraic ℚ (x : F) := Algebra.IsAlgebraic.isAlgebraic _
  by_cases hr : w.IsReal
  · let e := InfinitePlace.Completion.ringEquivRealOfIsReal hr
    let t := Units.map e.toMonoidHom u
    let f := infinitePlaceRestriction F w η
    have ht : Units.map e.symm.toMonoidHom t = u := Units.ext (e.symm_apply_apply _)
    have htA : IsAlgebraic ℚ ((t : ℝ) : ℂ) := by
      exact ha.algHom ((Complex.ofRealHom.comp e.toRingHom).comp
        (algebraMap F w.Completion)).toRatAlgHom
    obtain ⟨a, hap⟩ := (hη w).1 hr
    change IsAlgebraic ℚ (f u)
    rw [← ht]
    by_cases hp : 0 < (t : ℝ)
    · rw [hap t hp]
      exact algebraicTwist_isAlgebraic_zpow htA a
    · have hn : 0 < (-(t : ℝ)) := neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt hp) t.ne_zero)
      have hneg := hap (-t) (by simpa using hn)
      let j := Units.map e.symm.toMonoidHom
      have hsign : IsAlgebraic ℚ (f (j (-1))) := by
        apply IsAlgebraic.of_pow (n := 2) (by decide)
        rw [← map_pow, ← map_pow, neg_one_sq, map_one, map_one]
        exact isAlgebraic_one
      have hmul : t = (-1) * (-t) := by simp
      have hv : f (j t) = f (j (-1)) * f (j (-t)) := by
        conv_lhs => rw [hmul]
        rw [map_mul, map_mul]
      change IsAlgebraic ℚ (f (j t))
      rw [hv, hneg]
      exact hsign.mul (algebraicTwist_isAlgebraic_zpow (by simpa using htA.neg) a)
  · have hc := InfinitePlace.not_isReal_iff_isComplex.mp hr
    let e := InfinitePlace.Completion.ringEquivComplexOfIsComplex hc
    let t := Units.map e.toMonoidHom u
    have ht : Units.map e.symm.toMonoidHom t = u := Units.ext (e.symm_apply_apply _)
    have htA : IsAlgebraic ℚ (t : ℂ) := by
      exact ha.algHom (e.toRingHom.comp (algebraMap F w.Completion)).toRatAlgHom
    have htC : IsAlgebraic ℚ (star (t : ℂ)) :=
      htA.algHom (Complex.conjAe.restrictScalars ℚ).toAlgHom
    obtain ⟨a, b, h⟩ := (hη w).2 hc
    change IsAlgebraic ℚ (infinitePlaceRestriction F w η u)
    rw [← ht, h t]
    exact (algebraicTwist_isAlgebraic_zpow htA a).mul (algebraicTwist_isAlgebraic_zpow htC b)

/-- A power of a one-place idèle equals a principal idèle times an idèle integral
at every finite place. -/
private theorem algebraicTwist_finite_value_algebraic (hη : algebraicInfinityType(η))
    (v : Primes) (u : (v.adicCompletion F)ˣ) :
    IsAlgebraic ℚ (finitePlaceRestriction F v η u) := by
  classical
  let I := IdeleGroup (𝓞 F) F
  let g : I := IdeleGroup.ofAdicCompletion (𝓞 F) F v u
  let q := QuotientGroup.mk' (IdeleGroup.principalSubgroup (𝓞 F) F)
  obtain ⟨_, _, _, _, _, hFin, ⟨ePic⟩⟩ := ideleClassGroup_finiteness F
  let : Finite (CommRing.Pic (𝓞 F)) := @Finite.of_equiv _ _ hFin ePic.toEquiv
  obtain ⟨p, _, _, hker, _⟩ := idele_ideal_class_exact F
  obtain ⟨n, hn, hpow⟩ := (isOfFinOrder_of_finite (p g)).exists_pow_eq_one
  have hgn : p (g ^ n) = 1 := by rw [map_pow, hpow]
  obtain ⟨d, hd⟩ := (hker (g ^ n)).mp hgn
  obtain ⟨_, ⟨a, rfl⟩, h, hh, he⟩ := Subgroup.mem_sup.mp d.property
  have heq : IdeleGroup.unitEmbedding (𝓞 F) F a * h = g ^ n := he.trans hd
  have hval : η (q g) ^ n = η (q h) := by
    rw [← map_pow, ← map_pow, ← heq, map_mul, map_mul]
    have ha : q (IdeleGroup.unitEmbedding (𝓞 F) F a) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr ⟨a, rfl⟩
    rw [ha, map_one, one_mul]
  change IsAlgebraic ℚ (η (q g))
  refine IsAlgebraic.of_pow hn ?_
  rw [hval]
  obtain ⟨hf, hηh⟩ := heckeCharacter_eq_prod_restrictions F η h
  dsimp only at hf hηh
  change IsAlgebraic ℚ (η (QuotientGroup.mk h))
  rw [hηh, finprod_eq_prod_of_mulSupport_subset (s := hf.toFinset) _ hf.coe_toFinset.ge]
  apply IsAlgebraic.mul
  · apply isAlgebraic_iff_isIntegral.mpr
    apply IsIntegral.prod
    intro w _
    apply isAlgebraic_iff_isIntegral.mp
    have hc : (Units.map ((Pi.evalRingHom _ w).comp (RingHom.fst _ _)).toMonoidHom h) =
        (Units.map (algebraMap F w.Completion).toMonoidHom a)⁻¹ := by
      have harg := congrArg (Units.map ((Pi.evalRingHom _ w).comp
        (RingHom.fst (InfiniteAdeleRing F) (FiniteAdeleRing (𝓞 F) F))).toMonoidHom) heq
      rw [map_mul, map_pow] at harg
      change (Units.map (algebraMap F w.Completion).toMonoidHom a) * _ = (1 : w.Completionˣ) ^ n at harg
      rw [one_pow] at harg
      exact eq_inv_of_mul_eq_one_right harg
    rw [hc, map_inv]
    exact (algebraicTwist_infinite_principal_algebraic η hη w a).inv
  · apply isAlgebraic_iff_isIntegral.mpr
    apply IsIntegral.prod
    intro w _
    apply isAlgebraic_iff_isIntegral.mp
    refine algebraicTwist_finite_unit_algebraic η w _ ?_
    exact (mem_integralIdeleRange_iff F h).mp hh w

/-- At a finite Euler pole the twisted residue-norm power is an algebraic local value. -/
private theorem algebraicTwist_pole_power (hη : algebraicInfinityType(η))
    (htwist : ∀ g : C𝔽, (χ g : ℂ) = η g * ((ideleClassNorm F g).val : ℂ) ^ s₀)
    (v : Primes) {s : ℂ} (hv : meromorphicOrderAt (finiteHeckeEulerFactor χ v) s < 0) :
    IsAlgebraic ℚ ((v.asIdeal.absNorm : ℂ) ^ (s + s₀)) := by
  obtain ⟨hu, hp⟩ := (excess_finite_pole χ v s).mp hv
  let val : Valuation (v.adicCompletion F) (WithZero (Multiplicative ℤ)) := Valued.v
  obtain ⟨π, hπ⟩ := val.exists_isUniformizer_of_isCyclic_of_nontrivial
  let u := Units.mk0 (π : v.adicCompletion F) hπ.ne_zero
  let g := IdeleClassGroup.ofAdicCompletion (𝓞 F) F v u
  have hq : (v.asIdeal.absNorm : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (zero_lt_one.trans (HeightOneSpectrum.one_lt_absNorm v)).ne'
  have hnorm : (((ideleClassNorm F g).val : ℝ≥0) : ℝ) = (v.asIdeal.absNorm : ℝ)⁻¹ := by
    dsimp only [g]
    rw [ideleClassNorm_ofAdicCompletion]
    exact norm_uniformizer_adicCompletion v _ hπ
  have hval : (ideleClassNormTwist χ 0).localValue v =
      η g * (v.asIdeal.absNorm : ℂ) ^ (-s₀) := by
    rw [hu.localValue_eq u hπ, HeckeCharacter.restrict, MulChar.ofUnitHom_coe]
    change (χ g : ℂ) * _ ^ (0 : ℂ) = _
    rw [Complex.cpow_zero, mul_one, htwist,
      show ((ideleClassNorm F g).val : ℂ) = ((v.asIdeal.absNorm : ℝ)⁻¹ : ℝ) by exact_mod_cast hnorm,
      Complex.ofReal_inv, Complex.inv_cpow_ofReal_nonneg (Nat.cast_nonneg _) s₀,
      ← Complex.cpow_neg, Complex.ofReal_natCast]
  rw [hval, mul_assoc, ← Complex.cpow_add _ _ hq, ← neg_add, add_comm s₀ s,
    Complex.cpow_neg, mul_inv_eq_iff_eq_mul₀ (Complex.cpow_ne_zero_iff.mpr (Or.inl hq)),
    one_mul] at hp
  rw [← hp]
  exact algebraicTwist_finite_value_algebraic η hη v u

/-- Residue norms over distinct rational primes have independent logarithms. -/
private theorem algebraicTwist_log_independent (v w : Primes)
    (hp : v.under (𝓞 ℚ) ≠ w.under (𝓞 ℚ)) :
    LinearIndependent ℚ ![(Real.log (v.asIdeal.absNorm : ℝ) : ℂ),
      (Real.log (w.asIdeal.absNorm : ℝ) : ℂ)] := by
  let lv := Real.log (v.asIdeal.absNorm : ℝ)
  let lw := Real.log (w.asIdeal.absNorm : ℝ)
  have hv : 0 < lv := Real.log_pos (by exact_mod_cast HeightOneSpectrum.one_lt_absNorm v)
  have hw : 0 < lw := Real.log_pos (by exact_mod_cast HeightOneSpectrum.one_lt_absNorm w)
  apply (LinearIndependent.pair_iff' (Complex.ofReal_ne_zero.mpr hv.ne')).mpr
  intro a ha
  have hr := congrArg Complex.re ha
  simp only [Rat.smul_def, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.ratCast_re,
    mul_zero, sub_zero] at hr
  change (a : ℝ) * lv = lw at hr
  have hden : (a.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr a.den_nz
  rw [Rat.cast_def] at hr
  field_simp at hr
  have hm : a.num ≠ 0 := by
    intro h
    rw [h, Int.cast_zero, zero_mul] at hr
    exact (mul_ne_zero hw.ne' hden) (by linarith)
  have habs := congrArg abs hr
  simp only [abs_mul, abs_of_pos hv, abs_of_pos hw, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) a.den)] at habs
  have hv0 : 0 < (v.asIdeal.absNorm : ℝ) := by
    exact_mod_cast zero_lt_one.trans (HeightOneSpectrum.one_lt_absNorm v)
  have hw0 : 0 < (w.asIdeal.absNorm : ℝ) := by
    exact_mod_cast zero_lt_one.trans (HeightOneSpectrum.one_lt_absNorm w)
  have hpow : (v.asIdeal.absNorm : ℝ) ^ a.num.natAbs = (w.asIdeal.absNorm : ℝ) ^ a.den := by
    apply Real.log_injOn_pos (Set.mem_Ioi.mpr (pow_pos hv0 _)) (Set.mem_Ioi.mpr (pow_pos hw0 _))
    rw [Real.log_pow, Real.log_pow, Nat.cast_natAbs, Int.cast_abs]
    exact habs
  exact hp (finiteHeckeEulerFactors_common_pole_subsingleton_eq v w
    (Int.natAbs_pos.mpr hm) a.pos (by exact_mod_cast hpow))

/-- Paper: Theorem 8.1.3.2(3)(b), p. 408. Under Four Exponentials, two Euler
factors of an algebraic twist over distinct primes can meet only at −i Im(s₀). -/
theorem finiteHeckeEulerFactors_common_pole_algebraicTwist (hη : algebraicInfinityType(η))
    (htwist : ∀ g : C𝔽, (χ g : ℂ) = η g * ((ideleClassNorm F g).val : ℂ) ^ s₀)
    (hfour : fourExponentials) (v w : Primes) (hp : v.under (𝓞 ℚ) ≠ w.under (𝓞 ℚ))
    {s : ℂ} (hv : meromorphicOrderAt (finiteHeckeEulerFactor χ v) s < 0)
    (hw : meromorphicOrderAt (finiteHeckeEulerFactor χ w) s < 0) :
    s = -(s₀.im : ℂ) * Complex.I := by
  have hq1 : 1 < (v.asIdeal.absNorm : ℝ) := by
    exact_mod_cast HeightOneSpectrum.one_lt_absNorm v
  have hq0 := zero_lt_one.trans hq1
  have hq : (v.asIdeal.absNorm : ℂ) ≠ 0 := by exact_mod_cast hq0.ne'
  obtain ⟨hu, hval⟩ := (excess_finite_pole χ v s).mp hv
  rw [Complex.cpow_neg, mul_inv_eq_iff_eq_mul₀ (Complex.cpow_ne_zero_iff.mpr (Or.inl hq)),
    one_mul] at hval
  have hn := norm_ideleClassNormTwist_zero_localValue χ v
  rw [hval, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hq0] at hn
  have hsre : s.re = 0 := by
    have he := congrArg Real.log hn
    rw [Real.log_rpow hq0, Real.log_one] at he
    exact (mul_eq_zero.mp he).resolve_right (Real.log_pos hq1).ne'
  by_contra hne
  have him : (s + s₀).im ≠ 0 := by
    intro h
    apply hne
    apply Complex.ext
    · simp [hsre, Complex.mul_re]
    · simp only [Complex.add_im] at h
      simp only [Complex.neg_im, Complex.neg_re, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero]
      linarith
  have hi : LinearIndependent ℚ ![(1 : ℂ), s + s₀] := by
    apply (LinearIndependent.pair_iff' one_ne_zero).mpr
    intro a ha
    apply him
    rw [← ha]
    simp [Rat.smul_def]
  obtain ⟨i, j, ht⟩ := hfour _ _ hi (algebraicTwist_log_independent v w hp)
  apply ht
  have hbase (u : Primes) : Complex.log (u.asIdeal.absNorm : ℂ) = (Real.log (u.asIdeal.absNorm : ℝ) : ℂ) :=
    Complex.natCast_log.symm
  have hAlgebraic (u : Primes) (hu : meromorphicOrderAt (finiteHeckeEulerFactor χ u) s < 0)
      (i : Fin 2) : IsAlgebraic ℚ (Complex.exp (![1, s + s₀] i * (Real.log (u.asIdeal.absNorm : ℝ) : ℂ))) := by
    have hqU : (u.asIdeal.absNorm : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (zero_lt_one.trans (HeightOneSpectrum.one_lt_absNorm u)).ne'
    fin_cases i
    · change IsAlgebraic ℚ (Complex.exp (1 * (Real.log (u.asIdeal.absNorm : ℝ) : ℂ)))
      rw [one_mul, ← hbase u, Complex.exp_log hqU]
      exact isAlgebraic_natCast _
    · change IsAlgebraic ℚ (Complex.exp ((s + s₀) * (Real.log (u.asIdeal.absNorm : ℝ) : ℂ)))
      rw [← hbase u, mul_comm (s + s₀), ← Complex.cpow_def_of_ne_zero hqU]
      exact algebraicTwist_pole_power χ η s₀ hη htwist u hu
  fin_cases j
  · exact hAlgebraic v hv i
  · exact hAlgebraic w hw i

/-- Algebraic infinity type forces the radial exponent at a real place
to be the imaginary part of the twist, times `I`. -/
private theorem algebraicTwist_real_parameter (hη : algebraicInfinityType(η))
    (htwist : ∀ g : C𝔽, (χ g : ℂ) = η g * ((ideleClassNorm F g).val : ℂ) ^ s₀)
    (w : InfinitePlace F) (hw : w.IsReal) :
    (realHeckeCharacter_parameters χ w hw).exists.choose.1 = (s₀.im : ℂ) * Complex.I := by
  let p := (realHeckeCharacter_parameters χ w hw).exists.choose
  obtain ⟨a, ha⟩ := (hη w).1 hw
  have he : p.1 = (a : ℂ) + s₀ := by
    apply excess_gamma_radial_inj (n := 1) (by decide)
    intro r hr
    let t := Units.mk0 r hr.ne'
    let e := (InfinitePlace.Completion.ringEquivRealOfIsReal hw).symm
    let u := Units.map e.toMonoidHom t
    let g := IdeleClassGroup.ofCompletion (𝓞 F) F w u
    have hloc := (realHeckeCharacter_parameters χ w hw).exists.choose_spec.2 t
    change ideleClassNormTwist χ 0 g = (‖r‖ : ℂ) ^ p.1 * (if 0 < r then 1 else (-1 : ℂ)) ^ _ at hloc
    rw [ite_eq_left hr, one_pow, mul_one, Real.norm_eq_abs, abs_of_pos hr] at hloc
    have hg : ideleClassNormTwist χ 0 g = (χ g : ℂ) := by
      change (χ g : ℂ) * _ ^ (0 : ℂ) = _
      rw [Complex.cpow_zero, mul_one]
    have hηg : η g = (r : ℂ) ^ a := ha t hr
    have hnorm : (((ideleClassNorm F g).val : ℝ≥0) : ℝ) = r := by
      dsimp only [g]
      rw [ideleClassNorm_ofCompletion, hw.mult_eq_one, pow_one]
      change ‖e r‖ = r
      exact ((InfinitePlace.Completion.isometryEquivRealOfIsReal hw).symm.isometry.norm_map_of_map_zero
        (map_zero e) r).trans (abs_of_pos hr)
    rw [pow_one, pow_one, ← hloc, hg, htwist, hηg,
      show ((ideleClassNorm F g).val : ℂ) = (r : ℂ) by exact_mod_cast hnorm,
      ← Complex.cpow_intCast, ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hr.ne')]
  have hp₀ : p.1.re = 0 := (realHeckeCharacter_parameters χ w hw).exists.choose_spec.1
  change p.1 = (s₀.im : ℂ) * Complex.I
  apply Complex.ext
  · simp [hp₀, Complex.mul_re]
  · simpa [Complex.add_im, Complex.mul_im] using congrArg Complex.im he

/-- For a complex place the radial parameter uses the square of the positive radius. -/
private theorem algebraicTwist_complex_parameter (hη : algebraicInfinityType(η))
    (htwist : ∀ g : C𝔽, (χ g : ℂ) = η g * ((ideleClassNorm F g).val : ℂ) ^ s₀)
    (w : InfinitePlace F) (hw : w.IsComplex) :
    (complexHeckeCharacter_parameters χ w hw).exists.choose.1 = (s₀.im : ℂ) * Complex.I := by
  let p := (complexHeckeCharacter_parameters χ w hw).exists.choose
  obtain ⟨a, b, ha⟩ := (hη w).2 hw
  have he : 2 * p.1 = (a : ℂ) + (b : ℂ) + 2 * s₀ := by
    apply excess_gamma_radial_inj (n := 1) (by decide)
    intro r hr
    have hr₀ := Complex.ofReal_ne_zero.mpr hr.ne'
    let t := Units.mk0 (r : ℂ) hr₀
    let e := (InfinitePlace.Completion.ringEquivComplexOfIsComplex hw).symm
    let u := Units.map e.toMonoidHom t
    let g := IdeleClassGroup.ofCompletion (𝓞 F) F w u
    have hloc := (complexHeckeCharacter_parameters χ w hw).exists.choose_spec.2 t
    change ideleClassNormTwist χ 0 g =
      ((‖(r : ℂ)‖ ^ 2 : ℝ) : ℂ) ^ p.1 * ((r : ℂ) / (‖(r : ℂ)‖ : ℂ)) ^ _ at hloc
    rw [Complex.norm_of_nonneg hr.le, div_self hr₀, one_zpow, mul_one] at hloc
    have hg : ideleClassNormTwist χ 0 g = (χ g : ℂ) := by
      change (χ g : ℂ) * _ ^ (0 : ℂ) = _
      rw [Complex.cpow_zero, mul_one]
    have hηg : η g = (r : ℂ) ^ a * (r : ℂ) ^ b := by
      have h := ha t
      change η g = (r : ℂ) ^ a * (star (r : ℂ)) ^ b at h
      simpa only [Complex.star_def, Complex.conj_ofReal] using h
    have hnorm : (((ideleClassNorm F g).val : ℝ≥0) : ℝ) = r ^ 2 := by
      dsimp only [g]
      rw [ideleClassNorm_ofCompletion, hw.mult_eq_two, Units.val_pow_eq_pow_val, NNReal.coe_pow]
      change ‖e (r : ℂ)‖ ^ 2 = r ^ 2
      have hi := (InfinitePlace.Completion.isometryEquivComplexOfIsComplex hw).symm.isometry.norm_map_of_map_zero
        (map_zero e) (r : ℂ)
      change ‖e (r : ℂ)‖ = ‖(r : ℂ)‖ at hi
      rw [hi, Complex.norm_of_nonneg hr.le]
    have hpow (z : ℂ) : (r : ℂ) ^ (2 * z) = ((r ^ 2 : ℝ) : ℂ) ^ z := by
      rw [pow_two, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hr.le hr.le, two_mul,
        Complex.cpow_add _ _ hr₀]
    rw [pow_one, pow_one, hpow, ← hloc, hg, htwist, hηg,
      show ((ideleClassNorm F g).val : ℂ) = ((r ^ 2 : ℝ) : ℂ) by exact_mod_cast hnorm,
      ← hpow, ← Complex.cpow_intCast, ← Complex.cpow_intCast,
      ← Complex.cpow_add _ _ hr₀, ← Complex.cpow_add _ _ hr₀]
  have hp₀ : p.1.re = 0 := (complexHeckeCharacter_parameters χ w hw).exists.choose_spec.1
  change p.1 = (s₀.im : ℂ) * Complex.I
  apply Complex.ext
  · simp [hp₀, Complex.mul_re]
  · have him := congrArg Complex.im he
    norm_num [Complex.mul_im] at him ⊢
    linarith

/-- Away from the translated origin the archimedean product is holomorphic
on the closed right half-plane. -/
private theorem algebraicTwist_gamma_analytic (hη : algebraicInfinityType(η))
    (htwist : ∀ g : C𝔽, (χ g : ℂ) = η g * ((ideleClassNorm F g).val : ℂ) ^ s₀)
    (s : ℂ) (hs : 0 ≤ s.re) (hne : s ≠ -((s₀.im : ℂ) * Complex.I)) :
    AnalyticAt ℂ (heckeGammaFactor χ) s := by
  classical
  let z := s + (s₀.im : ℂ) * Complex.I
  have hz : 0 ≤ z.re := by simpa [z] using hs
  have hnz : z ≠ 0 := fun h ↦ hne (eq_neg_of_add_eq_zero_left h)
  have hΓ : heckeGammaFactor χ s ≠ 0 := by
    unfold heckeGammaFactor
    apply Finset.prod_ne_zero_iff.mpr
    intro v _
    split_ifs with hv
    · dsimp only
      rw [algebraicTwist_real_parameter χ η s₀ hη htwist v hv]
      exact_mod_cast excess_gamma_real_ne_zero z hz hnz _ (Nat.cast_nonneg _)
    · dsimp only
      have hv' := InfinitePlace.not_isReal_iff_isComplex.mp hv
      rw [algebraicTwist_complex_parameter χ η s₀ hη htwist v hv']
      let k := (complexHeckeCharacter_parameters χ v hv').exists.choose.2.natAbs
      change Complex.Gammaℂ (z + (k : ℂ) / 2) / 2 ≠ 0
      apply (div_ne_zero · two_ne_zero)
      rw [← Complex.Gammaℝ_mul_Gammaℝ_add_one]
      refine mul_ne_zero ?_ (Complex.Gammaℝ_ne_zero_of_re_pos ?_)
      · simpa only [Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_natCast] using
          excess_gamma_real_ne_zero z hz hnz ((k : ℝ) / 2) (by positivity)
      · simp only [Complex.add_re, Complex.div_ofNat_re, Complex.natCast_re, Complex.one_re]
        positivity
  simpa only [inv_inv] using (((differentiable_inv_heckeGammaFactor χ).analyticAt s).fun_inv
    (inv_ne_zero hΓ))

/-- If all finite poles lie over one rational prime, their product has pole order at most
the field degree. -/
private theorem algebraicTwist_finite_order (s : ℂ)
    (hprime : ∀ v w : Primes, meromorphicOrderAt (finiteHeckeEulerFactor χ v) s < 0 →
      meromorphicOrderAt (finiteHeckeEulerFactor χ w) s < 0 →
      v.under (𝓞 ℚ) = w.under (𝓞 ℚ)) :
    -(degree : WithTop ℤ) ≤ meromorphicOrderAt (fun z ↦ ∏ v : S, finiteHeckeEulerFactor χ v.val z) s := by
  classical
  have hprod : (fun z ↦ ∏ v : S, finiteHeckeEulerFactor χ v.val z) =
      (fun z ↦ ∏ v ∈ S, finiteHeckeEulerFactor χ v z) :=
    funext fun z ↦ Finset.prod_coe_sort S (fun v ↦ finiteHeckeEulerFactor χ v z)
  rw [hprod, meromorphicOrderAt_fun_prod (fun v (_ : v ∈ S) ↦ excess_finite_meromorphicAt χ v s)]
  by_cases h : ∃ v : S, meromorphicOrderAt (finiteHeckeEulerFactor χ v.val) s < 0
  · obtain ⟨v, hv⟩ := h
    refine (excess_finite_order_over_prime χ S (v.val.under (𝓞 ℚ)) s).trans ?_
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    intro w hw houtside
    exact le_of_not_gt fun hwneg ↦ houtside (Finset.mem_filter.mpr
      ⟨hw, hprime w v.val hwneg hv⟩)
  · have hdeg : -(degree : WithTop ℤ) ≤ 0 := by
      change ((-((degree : ℕ) : ℤ) : ℤ) : WithTop ℤ) ≤ ((0 : ℤ) : WithTop ℤ)
      exact WithTop.coe_le_coe.mpr (neg_nonpos.mpr (Int.natCast_nonneg _))
    exact hdeg.trans (Finset.sum_nonneg fun w hw ↦ le_of_not_gt fun hn ↦ h ⟨⟨w, hw⟩, hn⟩)

/-- Paper: Theorem 8.1.3.2(3)(b), p. 408. Under Four Exponentials, excess over the
field degree for an algebraic twist can occur only at −i Im(s₀). -/
theorem sLocalRhoPoleOrder_algebraicTwist (hη : algebraicInfinityType(η))
    (htwist : ∀ g : C𝔽, (χ g : ℂ) = η g * ((ideleClassNorm F g).val : ℂ) ^ s₀)
    (hfour : fourExponentials) {s : ℂ} (hs : degree < sLocalRhoPoleOrder (chartₛ(χ, hχ) s)) :
    s = -(s₀.im : ℂ) * Complex.I := by
  by_contra hne
  apply (not_le.mpr hs)
  by_cases hneg : s.re < 0
  · refine (sLocalRhoPoleOrder_le_archimedean_of_re_neg χ hχ hneg).trans ?_
    rw [InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
      ← InfinitePlace.card_add_two_mul_card_eq_rank]
    omega
  · refine excess_order_le_of_factors χ hχ s
      (algebraicTwist_gamma_analytic χ η s₀ hη htwist s (le_of_not_gt hneg) (by simpa only [neg_mul] using hne))
      (excess_finite_product_meromorphicAt χ S s) (algebraicTwist_finite_order (S := S) χ s ?_)
    intro v w hv hw
    by_contra hp
    exact hne (finiteHeckeEulerFactors_common_pole_algebraicTwist χ η s₀ hη htwist hfour v w hp hv hw)

/-- Paper: Theorem 8.1.3.2(3)(b), p. 408. For an algebraic twist the unconditional
threshold away from −i Im(s₀) is twice the field degree. -/
theorem sLocalRhoPoleOrder_algebraicTwist_twice_degree (hη : algebraicInfinityType(η))
    (htwist : ∀ g : C𝔽, (χ g : ℂ) = η g * ((ideleClassNorm F g).val : ℂ) ^ s₀)
    {s : ℂ} (hs : 2 * degree < sLocalRhoPoleOrder (chartₛ(χ, hχ) s)) :
    s = -(s₀.im : ℂ) * Complex.I := by
  sorry

end AlgebraicTwists

open Classical in
/-- Paper: Theorem 8.1.3.2(3)(c), p. 408. The radial parameter is the exponent
of the local absolute value at infinity. -/
def infiniteLocalRadialExponent (w : InfinitePlace F) (c : QuasiCharacter w.Completionˣ) : ℂ :=
  if h : w.IsReal then (realLocalEulerParameters w h c).exists.choose.1
  else (complexLocalEulerParameters w (InfinitePlace.not_isReal_iff_isComplex.mp h) c).exists.choose.1

/-- Paper: Theorem 8.1.3.2(3)(c), p. 408. The trivial local character has zero radial exponent. -/
theorem infiniteLocalRadialExponent_one (w : InfinitePlace F) : infiniteLocalRadialExponent w 1 = 0 := by
  classical
  unfold infiniteLocalRadialExponent
  split_ifs with hw
  · have h := (realLocalEulerParameters w hw 1).unique
      (realLocalEulerParameters w hw 1).exists.choose_spec
      (y₂ := ((0 : ℂ), (0 : Fin 2))) (fun x ↦ by simp)
    exact congrArg Prod.fst h
  · have hc := InfinitePlace.not_isReal_iff_isComplex.mp hw
    have h := (complexLocalEulerParameters w hc 1).unique
      (complexLocalEulerParameters w hc 1).exists.choose_spec
      (y₂ := ((0 : ℂ), (0 : ℤ))) (fun x ↦ by simp)
    exact congrArg Prod.fst h

local notation "centerFrequency(" ψ ")" =>
  ((∑ w : InfinitePlace F, (w.mult : ℝ) *
    (infiniteLocalRadialExponent w (infinitePlaceRestriction F w (ideleClassNormTwist ψ 0))).im) / degree)

local notation "schanuel" =>
  (∀ (n : ℕ) (z : Fin n → ℂ), LinearIndependent ℚ z →
    ∃ b : Fin n → ℂ, (∀ i, b i ∈ range z ∪ range (Complex.exp ∘ z)) ∧ AlgebraicIndependent ℚ b)

section SchanuelCollisions

/-- Taking rational multiples of a group of additive logarithms amounts to
allowing a positive integral multiple in the original group. -/
private def saturatedLogs (H : AddSubgroup ℂ) : Submodule ℚ ℂ where
  carrier := {z | ∃ n : ℕ, 0 < n ∧ n • z ∈ H}
  zero_mem' := ⟨1, one_pos, by simp⟩
  add_mem' := by
    rintro x y ⟨m, hm, hx⟩ ⟨n, hn, hy⟩
    refine ⟨m * n, Nat.mul_pos hm hn, ?_⟩
    rw [nsmul_add]
    exact H.add_mem (by simpa only [mul_nsmul] using H.nsmul_mem hx n)
      (by rw [Nat.mul_comm, mul_nsmul]; exact H.nsmul_mem hy m)
  smul_mem' := by
    rintro q z ⟨n, hn, hz⟩
    refine ⟨q.den * n, Nat.mul_pos q.pos hn, ?_⟩
    convert H.zsmul_mem hz q.num using 1
    rw [Rat.smul_def, nsmul_eq_mul, nsmul_eq_mul, zsmul_eq_mul, Nat.cast_mul, Rat.cast_def]
    field_simp

private def additiveLogs (P : Subgroup ℂˣ) : AddSubgroup ℂ :=
  (P.comap Complex.expMonoidHom.toHomUnits).toAddSubgroup

private def normOneValues (E : IntermediateField ℚ ℂ) : Subgroup ℂˣ :=
  ((Units.map (Algebra.norm ℚ : E →* ℚ)).ker).map (Units.map E.val.toMonoidHom)

private def normOneLogs (E : IntermediateField ℚ ℂ) := saturatedLogs (additiveLogs (normOneValues E))

private def logarithmField (E : IntermediateField ℚ ℂ) := IntermediateField.adjoin ℚ (normOneLogs E : Set ℂ)

private theorem mem_normOneLogs_iff (E : IntermediateField ℚ ℂ) (z : ℂ) :
    z ∈ normOneLogs E ↔ ∃ n : ℕ, 0 < n ∧ ∃ x : E, Algebra.norm ℚ x = 1 ∧
      Complex.exp z ^ n = (x : ℂ) := by
  constructor
  · rintro ⟨n, hn, u, hu, he⟩
    refine ⟨n, hn, u.val, congrArg Units.val (show (Units.map (Algebra.norm ℚ)) u = 1 from hu), ?_⟩
    have h := congrArg Units.val he
    change (u.val : ℂ) = Complex.exp (n • z) at h
    simpa only [nsmul_eq_mul, Complex.exp_nat_mul] using h.symm
  · rintro ⟨n, hn, x, hx, hz⟩
    have hnz : x ≠ 0 := fun he ↦ (pow_ne_zero n (Complex.exp_ne_zero z)) (hz.trans (by simp [he]))
    let u := Units.mk0 x hnz
    refine ⟨n, hn, u, Units.ext hx, Units.ext ?_⟩
    change (x : ℂ) = Complex.exp (n • z)
    simpa only [nsmul_eq_mul, Complex.exp_nat_mul] using hz.symm

private theorem normOneLogs_exp_algebraic (E : IntermediateField ℚ ℂ) [FiniteDimensional ℚ E]
    (z : ℂ) (hz : z ∈ normOneLogs E) : IsAlgebraic ℚ (Complex.exp z) := by
  obtain ⟨n, hn, x, _, he⟩ := (mem_normOneLogs_iff E z).mp hz
  apply IsAlgebraic.of_pow hn
  rw [he]
  exact (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x).algHom E.val

private theorem schanuel_independent_logs (hS : schanuel) {ι : Type*} (z : ι → ℂ)
    (hz : LinearIndependent ℚ z) (hAlg : ∀ j, IsAlgebraic ℚ (Complex.exp (z j))) :
    AlgebraicIndependent ℚ z := by
  classical
  apply algebraicIndependent_of_finite_type
  intro T hT
  let : Fintype T := hT.fintype
  let e := (Fintype.equivFin T).symm
  let w (i : Fin (Fintype.card T)) := z (e i).val
  have hw := (hz.comp (Subtype.val : T → ι) Subtype.val_injective).comp e e.injective
  obtain ⟨b, hb, ht⟩ := hS _ w hw
  have hpre (i) : ∃ j, w j = b i := by
    rcases hb i with h | ⟨j, hj⟩
    · exact h
    · exact (ht.transcendental i (hj ▸ hAlg (e j).val)).elim
  choose f hf using hpre
  have hinj : Injective f := fun i j he ↦ ht.injective ((hf i).symm.trans ((congrArg w he).trans (hf j)))
  let p := Equiv.ofBijective f ((Finite.injective_iff_bijective.mp hinj))
  have hw' : AlgebraicIndependent ℚ w :=
    (algebraicIndependent_equiv' p (f := w) (g := b) (funext hf)).mp ht
  exact (algebraicIndependent_equiv e).mp hw'

private theorem schanuel_over_logarithmField (E : IntermediateField ℚ ℂ) [FiniteDimensional ℚ E]
    (hS : schanuel) {ι : Type*} (z : ι → ℂ) (hz : LinearIndependent ℚ z)
    (hAlg : ∀ i, IsAlgebraic ℚ (Complex.exp (z i))) (hdis : Disjoint (Submodule.span ℚ (range z)) (normOneLogs E)) :
    AlgebraicIndependent (logarithmField E) z := by
  let V := normOneLogs E
  let b := Module.Free.chooseBasis ℚ V
  let x := V.subtype ∘ b
  have hx : LinearIndependent ℚ x := b.linearIndependent.map' V.subtype (Submodule.ker_subtype _)
  have hspan : Submodule.span ℚ (range x) = V := by
    rw [show range x = V.subtype '' range b from Set.range_comp _ _, ← Submodule.map_span, b.span_eq,
      Submodule.map_top, Submodule.range_subtype]
  have h := schanuel_independent_logs hS (Sum.elim z x)
    (hz.sum_type hx (by rw [hspan]; exact hdis)) (fun j ↦ by
      cases j with
      | inl i => exact hAlg i
      | inr i => exact normOneLogs_exp_algebraic E _ (b i).property)
  have heq : IntermediateField.adjoin ℚ (range x) = logarithmField E := by
    refine le_antisymm (IntermediateField.adjoin_le_iff.mpr ?_) (IntermediateField.adjoin_le_iff.mpr ?_)
    · rintro _ ⟨i,rfl⟩
      exact IntermediateField.subset_adjoin _ _ (b i).property
    · change (V : Set ℂ) ⊆ _
      intro z hz
      let W := (IntermediateField.adjoin ℚ (range x)).toSubalgebra.toSubmodule
      have hle : Submodule.span ℚ (range x) ≤ W :=
        Submodule.span_le.mpr (show range x ⊆ (W : Set ℂ) from IntermediateField.subset_adjoin _ _)
      exact hle (hspan.ge hz)
  rw [← heq, IntermediateField.algebraicIndependent_adjoin_iff]
  exact (AlgebraicIndependent.sumElim_iff.mp h).2

private def rationalLogs := saturatedLogs (additiveLogs (Units.map (algebraMap ℚ ℂ).toMonoidHom).range)

private theorem ratLog_mem (a : ℕ) (ha : 0 < a) : (Real.log (a : ℝ) : ℂ) ∈ rationalLogs := by
  let u := Units.mk0 (a : ℚ) (by exact_mod_cast ha.ne')
  refine ⟨1, one_pos, ?_⟩
  rw [one_smul]
  exact ⟨u, Units.ext (show ((a : ℚ) : ℂ) = Complex.exp (Real.log (a : ℝ)) from by
    rw [← Complex.ofReal_exp, Real.exp_log (by exact_mod_cast ha)]
    norm_num)⟩

/-- A real rational logarithm which also comes from an algebraic number of
absolute norm one is zero, by taking the field norm after clearing powers. -/
private theorem real_rationalLog_normOne (E : IntermediateField ℚ ℂ) [FiniteDimensional ℚ E]
    (z : ℂ) (hV : z ∈ normOneLogs E) (hQ : z ∈ rationalLogs) (him : z.im = 0) : z = 0 := by
  obtain ⟨m, hm, x, hx, hxm⟩ := (mem_normOneLogs_iff E z).mp hV
  obtain ⟨n, hn, u, hu⟩ := hQ
  have he := congrArg Units.val hu
  change ((u.val : ℚ) : ℂ) = Complex.exp (n • z) at he
  rw [nsmul_eq_mul, Complex.exp_nat_mul] at he
  have hxq : x ^ n = algebraMap ℚ E (u.val ^ m) := by
    apply E.val.injective
    change ((x : ℂ) ^ n) = ((u.val ^ m : ℚ) : ℂ)
    rw [← hxm, Rat.cast_pow, he, ← pow_mul, ← pow_mul, Nat.mul_comm]
  have h1 := congrArg (Algebra.norm ℚ) hxq
  rw [map_pow, hx, one_pow, Algebra.norm_algebraMap] at h1
  have hz : Complex.exp z ^ (n * m * Module.finrank ℚ E) = 1 := by
    rw [pow_mul, pow_mul, ← he, ← Rat.cast_pow, ← Rat.cast_pow, ← h1, Rat.cast_one]
  have hr := congrArg norm hz
  simp only [norm_pow, Complex.norm_exp, norm_one, ← Real.exp_nat_mul, Real.exp_eq_one_iff] at hr
  have hd : 0 < Module.finrank ℚ E := Module.finrank_pos
  apply Complex.ext
  · change z.re = 0
    exact (mul_eq_zero.mp hr).resolve_left (by positivity)
  · exact him

private theorem schanuel_primeLogs (E : IntermediateField ℚ ℂ) [FiniteDimensional ℚ E]
    (hS : schanuel) {ι : Type*} (q : ι → ℕ) (hq : ∀ i, 0 < q i)
    (hi : LinearIndependent ℚ (fun i ↦ (Real.log (q i : ℝ) : ℂ))) :
    AlgebraicIndependent (logarithmField E) (fun i ↦ (Real.log (q i : ℝ) : ℂ)) := by
  let v (i : ι) := (Real.log (q i : ℝ) : ℂ)
  apply schanuel_over_logarithmField E hS v hi
  · intro i
    dsimp only [v]
    rw [← Complex.ofReal_exp, Real.exp_log (by exact_mod_cast hq i), Complex.ofReal_natCast]
    exact isAlgebraic_natCast (q i)
  · have h1 : Submodule.span ℚ (range v) ≤ rationalLogs :=
      Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact ratLog_mem _ (hq i))
    have h2 : Submodule.span ℚ (range v) ≤ (Complex.imLm.restrictScalars ℚ).ker :=
      Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact Complex.ofReal_im (Real.log (q i : ℝ)))
    exact Submodule.disjoint_def.mpr fun z hz hV ↦ real_rationalLog_normOne E z hV (h1 hz) (h2 hz)

/-- Exponentials with a logarithm in a rational vector space, as a
multiplicative submonoid of the complex numbers. -/
private def expImage (V : Submodule ℚ ℂ) : Submonoid ℂ where
  carrier := {x | ∃ z ∈ V, Complex.exp z = x}
  one_mem' := ⟨0, V.zero_mem, Complex.exp_zero⟩
  mul_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a+b, V.add_mem ha hb, Complex.exp_add _ _⟩

private theorem expImage_inv {V : Submodule ℚ ℂ} {z : ℂ} (hz : z ∈ expImage V) :
    z⁻¹ ∈ expImage V := by
  obtain ⟨a,ha,rfl⟩ := hz
  exact ⟨-a, V.neg_mem ha, Complex.exp_neg _⟩

private theorem expImage_zpow {V : Submodule ℚ ℂ} {z : ℂ} (hz : z ∈ expImage V) (n : ℤ) :
    z ^ n ∈ expImage V := by
  obtain ⟨a,ha,rfl⟩ := hz
  exact ⟨n • a, V.toAddSubgroup.zsmul_mem ha n, by rw [zsmul_eq_mul, Complex.exp_int_mul]⟩

private theorem expImage_log_mem {V : Submodule ℚ ℂ}
    (hker : ∀ a, Complex.exp a = 1 → a ∈ V) (z : ℂ) (hz : Complex.exp z ∈ expImage V) :
    z ∈ V := by
  obtain ⟨a, ha, h⟩ := hz
  have hd := hker (z-a) (by rw [Complex.exp_sub, h, div_self (Complex.exp_ne_zero z)])
  simpa only [sub_add_cancel] using V.add_mem hd ha

private theorem expImage_root {V : Submodule ℚ ℂ}
    (hker : ∀ a, Complex.exp a = 1 → a ∈ V) {z : ℂ} {n : ℕ}
    (hn : 0 < n) (hz : z^n ∈ expImage V) : z ∈ expImage V := by
  obtain ⟨b, hb, he⟩ := hz
  have hne : z ≠ 0 := by
    intro h
    rw [h, zero_pow hn.ne'] at he
    exact Complex.exp_ne_zero _ he
  let a := Complex.log z
  have hna : (n : ℂ) * a ∈ V := expImage_log_mem hker _ ⟨b, hb, by
    rw [Complex.exp_nat_mul, Complex.exp_log hne]; exact he⟩
  have hmem := V.smul_mem ((n : ℚ)⁻¹) hna
  refine ⟨a, ?_, Complex.exp_log hne⟩
  simpa only [Rat.smul_def, Rat.cast_inv, Rat.cast_natCast, ← mul_assoc, inv_mul_cancel₀
    (Nat.cast_ne_zero.mpr hn.ne' : (n : ℂ) ≠ 0), one_mul] using hmem

private theorem normOneLogs_period (E : IntermediateField ℚ ℂ) (z : ℂ)
    (hz : Complex.exp z = 1) : z ∈ normOneLogs E :=
  (mem_normOneLogs_iff E z).mpr ⟨1, one_pos, 1, map_one _, by rw [pow_one, hz]; rfl⟩

private theorem normOneLogs_le_field (E : IntermediateField ℚ ℂ) :
    normOneLogs E ≤ (logarithmField E).toSubalgebra.toSubmodule :=
  fun _ hx ↦ IntermediateField.subset_adjoin _ _ hx

private theorem expImage_mono {U V : Submodule ℚ ℂ} (h : U ≤ V) : expImage U ≤ expImage V := by
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨z, h hz, rfl⟩

private theorem normOne_root_of_unity (E : IntermediateField ℚ ℂ) {z : ℂ}
    (h : IsOfFinOrder z) : z ∈ expImage (normOneLogs E) := by
  obtain ⟨n, hn, hh⟩ := h.exists_pow_eq_one
  exact expImage_root (normOneLogs_period E) hn (hh ▸ (expImage (normOneLogs E)).one_mem)

local notation "normalField" => IntermediateField.normalClosure ℚ F ℂ

/-- A conjugate of an element of absolute norm one has a logarithm in the
norm-one space. The square removes the possible negative sign of the norm. -/
private theorem normOne_embedding (σ : F →+* ℂ) (a : Fˣ) (ha : |Algebra.norm ℚ a.val| = 1) :
    σ a.val ∈ expImage (normOneLogs normalField) := by
  let E := normalField
  let f : F →ₐ[ℚ] E := (normalClosure.algHomEquiv ℚ F ℂ).symm σ.toRatAlgHom
  let : Algebra F E := f.toRingHom.toAlgebra
  let : IsScalarTower ℚ F E := IsScalarTower.of_algebraMap_eq fun r ↦ (f.commutes r).symm
  let : FiniteDimensional F E := Module.Finite.of_restrictScalars_finite ℚ F E
  let x := f a.val
  have hx : (x : ℂ) = σ a.val := rfl
  have hN : Algebra.norm ℚ x = Algebra.norm ℚ a.val ^ Module.finrank F E := by
    change Algebra.norm ℚ (algebraMap F E a.val) = _
    rw [← Algebra.norm_norm (R := ℚ) (S := F), Algebra.norm_algebraMap, map_pow]
  have hx2 : Algebra.norm ℚ (x^2) = 1 := by
    rw [map_pow, hN, ← pow_mul, Nat.mul_comm, pow_mul]
    have hsq : Algebra.norm ℚ a.val ^ 2 = 1 := by
      rw [← sq_abs, ha, one_pow]
    rw [hsq, one_pow]
  have hne := (map_ne_zero σ).mpr a.ne_zero
  refine ⟨Complex.log (σ a.val), (mem_normOneLogs_iff E _).mpr ⟨2, by decide, x^2, hx2, ?_⟩,
    Complex.exp_log hne⟩
  rw [Complex.exp_log hne]
  rfl

private theorem normOne_embedding_norm (σ : F →+* ℂ) (a : Fˣ) (ha : |Algebra.norm ℚ a.val| = 1) :
    (‖σ a.val‖ : ℂ) ∈ expImage (normOneLogs normalField) := by
  have hcon := normOne_embedding (Complex.conjAe.toRingHom.comp σ) a ha
  have hm := (expImage (normOneLogs normalField)).mul_mem (normOne_embedding σ a ha) hcon
  refine expImage_root (normOneLogs_period normalField) (n := 2) (by decide) ?_
  change σ a.val * (starRingEnd ℂ) (σ a.val) ∈ _ at hm
  simpa only [Complex.mul_conj, ← Complex.sq_norm,
    Complex.ofReal_pow] using hm

private theorem normOne_log_at_place (w : InfinitePlace F) (a : Fˣ) (ha : |Algebra.norm ℚ a.val| = 1) :
    (Real.log (w a.val) : ℂ) ∈ normOneLogs normalField := by
  apply expImage_log_mem (normOneLogs_period normalField)
  rw [← Complex.ofReal_exp, Real.exp_log ((InfinitePlace.pos_iff (w := w)).mpr a.ne_zero), ← w.norm_embedding_eq]
  exact normOne_embedding_norm w.embedding a ha

local notation "radial(" ψ "," w ")" =>
  infiniteLocalRadialExponent w (infinitePlaceRestriction F w (ideleClassNormTwist ψ 0))
local notation "center(" ψ ")" => ((centerFrequency(ψ) : ℂ) * Complex.I)
local notation "logAt(" w "," a ")" => (((w : InfinitePlace F).mult : ℂ) * (Real.log (w (a : Fˣ).val) : ℂ))
local notation "principalAt(" w "," a ")" => Units.map (algebraMap F (w : InfinitePlace F).Completion).toMonoidHom a
local notation "centeredChar(" ψ ")" => ideleClassNormTwist ψ (-center(ψ))

/-- A unitary local character has purely imaginary radial exponent.
Evaluate its defining power on the positive scalar two. -/
private theorem unitary_radialExponent_re (u : InfinitePlace F) (c : QuasiCharacter u.Completionˣ)
    (hc : ∀ x, ‖c x‖ = 1) : (infiniteLocalRadialExponent u c).re = 0 := by
  classical
  unfold infiniteLocalRadialExponent
  split_ifs with hu
  · let p := (realLocalEulerParameters u hu c).exists.choose
    have h := (realLocalEulerParameters u hu c).exists.choose_spec (Units.mk0 2 (by norm_num))
    have hn := (congrArg norm h).symm.trans (hc _)
    change p.1.re = 0
    apply (Real.rpow_right_inj (x := 2) (by norm_num) (by norm_num)).mp
    rw [← Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_zero]
    simpa [p] using hn
  · let hu' := InfinitePlace.not_isReal_iff_isComplex.mp hu
    let p := (complexLocalEulerParameters u hu' c).exists.choose
    have h := (complexLocalEulerParameters u hu' c).exists.choose_spec (Units.mk0 2 (by norm_num))
    have hn := (congrArg norm h).symm.trans (hc _)
    change p.1.re = 0
    apply (Real.rpow_right_inj (x := 4) (by norm_num) (by norm_num)).mp
    rw [← Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0 : ℝ) < 4), Real.rpow_zero]
    norm_num [p] at hn ⊢
    exact hn

private theorem schanuel_radial_re (χ : U𝔽) (w : InfinitePlace F) : (radial(χ,w)).re = 0 :=
  unitary_radialExponent_re _ _ (by intro x; change ‖(χ _ : ℂ) * _ ^ (0 : ℂ)‖ = 1; simp)

private theorem schanuel_center_sum (χ : U𝔽) :
    ∑ w : InfinitePlace F, (w.mult : ℂ) * (radial(χ,w) - center(χ)) = 0 := by
  have hrad (w : InfinitePlace F) : radial(χ,w) = ((radial(χ,w)).im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [schanuel_radial_re]
  have hsum : ∑ w : InfinitePlace F, (w.mult : ℂ) = (degree : ℂ) := by
    exact_mod_cast (InfinitePlace.sum_mult_eq (K := F))
  have hsum' : ∑ w : InfinitePlace F, (w.mult : ℂ) * radial(χ,w) =
      (↑(∑ w : InfinitePlace F, (w.mult : ℝ) * (radial(χ,w)).im) : ℂ) * Complex.I := by
    push_cast
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun w _ ↦ (congrArg ((w.mult : ℂ) * ·) (hrad w)).trans (mul_assoc _ _ _).symm
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, hsum']
  field_simp [Nat.cast_ne_zero.mpr (Module.finrank_pos (R := ℚ) (M := F)).ne']
  ring

private theorem radial_power_exp (r : ℝ) (hr : 0 < r) (n : ℕ) (p : ℂ) :
    ((r ^ n : ℝ) : ℂ) ^ p = Complex.exp (((n : ℂ) * (Real.log r : ℂ)) * p) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (pow_pos hr n).ne'),
    ← Complex.ofReal_log (pow_nonneg hr.le n), Real.log_pow, Complex.ofReal_mul, Complex.ofReal_natCast]

private theorem centeredChar_at_arch (χ : U𝔽) (w : InfinitePlace F) (a : Fˣ) :
    ∃ ω : ℂ, infinitePlaceRestriction F w (centeredChar(χ)) (principalAt(w,a)) =
        ω * Complex.exp (logAt(w,a) * (radial(χ,w) - center(χ))) ∧
      (|Algebra.norm ℚ a.val| = 1 → ω ∈ expImage (normOneLogs normalField)) ∧
      (∀ r : ℚ, 0 < r → a.val = (r : F) → ω = 1) := by
  classical
  let u := principalAt(w,a)
  let c := infinitePlaceRestriction F w (ideleClassNormTwist χ 0)
  have hnorm : ‖u.val‖ = w a.val := by
    change ‖algebraMap F w.Completion a.val‖ = w a.val
    rw [AbsoluteValue.Completion.algebraMap_def, AbsoluteValue.Completion.norm_coe]
    rfl
  have hp : 0 < w a.val := InfinitePlace.pos_iff.mpr a.ne_zero
  have htwist : infinitePlaceRestriction F w (centeredChar(χ)) u =
      c u * Complex.exp (logAt(w,a) * (-center(χ))) := by
    let g := IdeleClassGroup.ofCompletion (𝓞 F) F w u
    change (χ g : ℂ) * (((ideleClassNorm F g : ℝ≥0) : ℝ) : ℂ) ^ (-center(χ)) =
      (χ g : ℂ) * (((ideleClassNorm F g : ℝ≥0) : ℝ) : ℂ) ^ (0 : ℂ) * _
    rw [Complex.cpow_zero, mul_one, ideleClassNorm_ofCompletion]
    exact congrArg ((χ g : ℂ) * ·) (by
      change ((‖u.val‖ ^ w.mult : ℝ) : ℂ) ^ _ = _
      rw [hnorm, radial_power_exp _ hp])
  have finish {ω : ℂ} (h : c u = Complex.exp (logAt(w,a) * radial(χ,w)) * ω) :
      infinitePlaceRestriction F w (centeredChar(χ)) u =
        ω * Complex.exp (logAt(w,a) * (radial(χ,w) - center(χ))) := by
    rw [htwist, h, sub_eq_add_neg, mul_add, Complex.exp_add]
    ring
  by_cases hw : w.IsReal
  · let e := InfinitePlace.Completion.ringEquivRealOfIsReal hw
    let t := Units.map e.toMonoidHom u
    let p := (realLocalEulerParameters w hw c).exists.choose
    let ω := (if 0 < (t : ℝ) then 1 else (-1 : ℂ)) ^ p.2.val
    have ht : Units.map e.symm.toMonoidHom t = u := Units.ext (e.symm_apply_apply _)
    have hn : ‖(t : ℝ)‖ = w a.val :=
      ((InfinitePlace.Completion.isometryEquivRealOfIsReal hw).isometry.norm_map_of_map_zero (map_zero e) _).trans hnorm
    have herr : radial(χ,w) = p.1 := dite_eq_left hw
    have h := (realLocalEulerParameters w hw c).exists.choose_spec t
    rw [ht, hn] at h
    refine ⟨ω, finish (h.trans ?_), fun _ ↦ ?_, fun r hr hrat ↦ ?_⟩
    · have h1 := radial_power_exp (w a.val) hp 1 p.1
      simpa only [herr, InfinitePlace.mult, hw, ite_true, Nat.cast_one, one_mul, pow_one] using
        congrArg (· * ω) h1
    · apply (expImage _).pow_mem
      split_ifs
      · exact (expImage _).one_mem
      · exact normOne_root_of_unity _ (isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by decide, neg_one_sq⟩)
    · have he : (t : ℝ) = (r : ℝ) := by
        change e (algebraMap F w.Completion a.val) = _
        rw [hrat, map_ratCast, map_ratCast]
      simp [ω, he, show (0 : ℝ) < r by exact_mod_cast hr]
  · let hc := InfinitePlace.not_isReal_iff_isComplex.mp hw
    let e := InfinitePlace.Completion.ringEquivComplexOfIsComplex hc
    let t := Units.map e.toMonoidHom u
    let p := (complexLocalEulerParameters w hc c).exists.choose
    let ω := ((t : ℂ) / (‖(t : ℂ)‖ : ℂ)) ^ p.2
    have ht : Units.map e.symm.toMonoidHom t = u := Units.ext (e.symm_apply_apply _)
    have hn : ‖(t : ℂ)‖ = w a.val :=
      ((InfinitePlace.Completion.isometryEquivComplexOfIsComplex hc).isometry.norm_map_of_map_zero (map_zero e) _).trans hnorm
    have herr : radial(χ,w) = p.1 := dite_eq_right hw
    have h := (complexLocalEulerParameters w hc c).exists.choose_spec t
    rw [ht] at h
    refine ⟨ω, finish (h.trans ?_), fun hN ↦ ?_, fun r hr hrat ↦ ?_⟩
    · exact congrArg (· * ω) (by
        rw [hn, radial_power_exp _ hp, herr]
        simp [InfinitePlace.mult, hw, p])
    · let σ := e.toRingHom.comp (algebraMap F w.Completion)
      apply expImage_zpow
      rw [div_eq_mul_inv]
      exact (expImage _).mul_mem (normOne_embedding σ a hN) (expImage_inv (normOne_embedding_norm σ a hN))
    · have he : (t : ℂ) = (r : ℂ) := by
        change e (algebraMap F w.Completion a.val) = _
        rw [hrat, map_ratCast, map_ratCast]
      have hpos : 0 < (r : ℝ) := by exact_mod_cast hr
      change _ ^ _ = 1
      rw [he, ← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_of_nonneg hpos.le,
        div_self (Complex.ofReal_ne_zero.mpr hpos.ne'), one_zpow]

private def principalArchProduct (η : HeckeCharacter (𝓞 F) F) : Fˣ →* ℂ where
  toFun a := ∏ w : InfinitePlace F, infinitePlaceRestriction F w η (principalAt(w,a))
  map_one' := by simp
  map_mul' a b := by simp [Finset.prod_mul_distrib]

private theorem centeredArchProduct_shape (χ : U𝔽) (a : Fˣ) :
    ∃ ω : ℂ, principalArchProduct (centeredChar(χ)) a = ω *
      Complex.exp (∑ w : InfinitePlace F, logAt(w,a) * (radial(χ,w) - center(χ))) ∧
      (|Algebra.norm ℚ a.val| = 1 → ω ∈ expImage (normOneLogs normalField)) ∧
      (∀ r : ℚ, 0 < r → a.val = (r : F) → ω = 1) := by
  choose ω hω hn hr using fun w ↦ centeredChar_at_arch χ w a
  refine ⟨∏ w, ω w, ?_, fun h ↦ (expImage _).prod_mem (fun w _ ↦ hn w h), fun r hp ha ↦ ?_⟩
  · change (∏ w, infinitePlaceRestriction F w _ _) = _
    simp_rw [hω]
    rw [Finset.prod_mul_distrib, Complex.exp_sum]
  · exact Finset.prod_eq_one fun w _ ↦ hr w r hp ha

private theorem finiteIntegral_character_product (η : HeckeCharacter (𝓞 F) F)
    (g : IdeleGroup (𝓞 F) F) (hg : ∀ v : Primes, Valued.v (g.val.2 v) = 1) :
    ∃ z ∈ expImage (normOneLogs normalField), η (QuotientGroup.mk g) =
      (∏ w : InfinitePlace F, infinitePlaceRestriction F w η
        (Units.map ((Pi.evalRingHom _ w).comp (RingHom.fst _ _)).toMonoidHom g)) * z := by
  obtain ⟨hf, he⟩ := heckeCharacter_eq_prod_restrictions F η g
  dsimp only at hf he
  rw [finprod_eq_prod_of_mulSupport_subset (s := hf.toFinset) _ hf.coe_toFinset.ge] at he
  let b (v : Primes) := Units.map ((RestrictedProduct.evalRingHom
    (fun w : Primes ↦ w.adicCompletion F) v).comp (RingHom.snd _ _)).toMonoidHom g
  refine ⟨∏ v ∈ hf.toFinset, finitePlaceRestriction F v η (b v), ?_, he⟩
  apply (expImage (normOneLogs normalField)).prod_mem
  intro v _
  exact normOne_root_of_unity _ (finiteUnit_character_order η v (b v) (hg v))

private theorem principalArchProduct_unit (η : HeckeCharacter (𝓞 F) F) (ε : (𝓞 F)ˣ) :
    principalArchProduct η (Units.map (algebraMap (𝓞 F) F).toMonoidHom ε) ∈
      expImage (normOneLogs normalField) := by
  let a := Units.map (algebraMap (𝓞 F) F).toMonoidHom ε
  let g := IdeleGroup.unitEmbedding (𝓞 F) F a
  obtain ⟨z, hz, he⟩ := finiteIntegral_character_product η g (by
    intro v
    change Valued.v ((algebraMap (𝓞 F) F ε.val : F) : v.adicCompletion F) = 1
    rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation', HeightOneSpectrum.valuation_eq_one_iff_notMem]
    exact v.asIdeal.notMem_of_isUnit ε.isUnit)
  have h1 : (QuotientGroup.mk g : C𝔽) = 1 := (QuotientGroup.eq_one_iff _).mpr ⟨a,rfl⟩
  rw [h1, map_one] at he
  change 1 = principalArchProduct η a * z at he
  rw [eq_inv_of_mul_eq_one_left he.symm]
  exact expImage_inv hz

private theorem fundamental_log_equation (χ : U𝔽) (ε : (𝓞 F)ˣ) :
    let a := Units.map (algebraMap (𝓞 F) F).toMonoidHom ε
    ∑ w : InfinitePlace F, logAt(w,a) * (radial(χ,w) - center(χ)) ∈ logarithmField normalField := by
  intro a
  have hnorm : |Algebra.norm ℚ a.val| = 1 := NumberField.Units.norm F ε
  obtain ⟨ω, he, hh, _⟩ := centeredArchProduct_shape χ a
  have hω := hh hnorm
  have hne : ω ≠ 0 := by obtain ⟨x, _, rfl⟩ := hω; exact Complex.exp_ne_zero _
  apply normOneLogs_le_field
  apply expImage_log_mem (normOneLogs_period _)
  have h := (expImage _).mul_mem (expImage_inv hω) (principalArchProduct_unit (centeredChar(χ)) ε)
  change ω⁻¹ * principalArchProduct (centeredChar(χ)) a ∈ _ at h
  simpa only [he, inv_mul_cancel_left₀ hne] using h

/-- An invertible linear system with coefficients and right hand side in a
subfield has its unique solution in that subfield. -/
private theorem logarithmField_linear_system {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : IntermediateField ℚ ℂ) (M : Matrix ι ι ℝ) (hM : M.det ≠ 0)
    (hc : ∀ i j, (M i j : ℂ) ∈ K) (x : ι → ℂ)
    (hy : ∀ i, ∑ j, (M i j : ℂ) * x j ∈ K) (i : ι) : x i ∈ K := by
  let A : Matrix ι ι K := fun i j ↦ ⟨_, hc i j⟩
  let f := K.val.toRingHom
  let B := Complex.ofRealHom.mapMatrix M
  have he : f.mapMatrix A = B := rfl
  have hdet : A.det ≠ 0 := by
    intro h
    have h' := f.map_det A
    rw [he, h, map_zero, ← Complex.ofRealHom.map_det M] at h'
    exact Complex.ofReal_ne_zero.mpr hM h'.symm
  have hprev : (f.mapMatrix A⁻¹ * B) = 1 := by
    rw [← he, ← map_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet), map_one]
  have hx : (f.mapMatrix A⁻¹).mulVec (B.mulVec x) = x := by
    rw [Matrix.mulVec_mulVec, hprev, Matrix.one_mulVec]
  rw [← congrFun hx i]
  exact K.sum_mem fun j _ ↦ K.mul_mem (A⁻¹ i j).property (hy j)

/-- The unit equations and the zero weighted mean solve for all the centered
archimedean exponents over the logarithm field. -/
private theorem centered_radial_mem (χ : U𝔽) (w : InfinitePlace F) :
    radial(χ,w) - center(χ) ∈ logarithmField normalField := by
  classical
  let K := logarithmField normalField
  let w₀ := w
  let I := {v : InfinitePlace F // v ≠ w₀}
  let e : I ≃ Fin (NumberField.Units.rank F) := Fintype.equivFinOfCardEq (by
    change Fintype.card {v : InfinitePlace F // v ≠ w₀} = Fintype.card (InfinitePlace F) - 1
    simp)
  let M := Matrix.of fun i v : InfinitePlace F ↦ if h : i = w₀ then (v.mult : ℝ)
    else v.mult * Real.log (v (NumberField.Units.fundSystem F (e ⟨i,h⟩)))
  have hdet : M.det ≠ 0 := by
    have h := NumberField.Units.finrank_mul_regulator_eq_det F w₀ e
    change (degree : ℝ) * _ = |M.det| at h
    exact abs_ne_zero.mp (h ▸ (mul_ne_zero (Nat.cast_ne_zero.mpr Module.finrank_pos.ne') (NumberField.Units.regulator_ne_zero F)))
  let x (v : InfinitePlace F) := radial(χ,v) - center(χ)
  apply logarithmField_linear_system K M hdet _ x _ w
  · intro i v
    dsimp only [M, Matrix.of_apply]
    split_ifs with h
    · simp
    · let ε := NumberField.Units.fundSystem F (e ⟨i,h⟩)
      let a := Units.map (algebraMap (𝓞 F) F).toMonoidHom ε
      rw [Complex.ofReal_mul, Complex.ofReal_natCast]
      exact K.mul_mem (K.natCast_mem _) (normOneLogs_le_field _ (normOne_log_at_place v a (NumberField.Units.norm F ε)))
  · intro i
    by_cases h : i = w₀
    · simpa only [M, Matrix.of_apply, h, dite_true, Complex.ofReal_natCast, x, schanuel_center_sum] using K.zero_mem
    · let ε := NumberField.Units.fundSystem F (e ⟨i,h⟩)
      simp only [M, Matrix.of_apply, dite_eq_right h, Complex.ofReal_mul, Complex.ofReal_natCast, x]
      exact fundamental_log_equation χ ε

private theorem centeredArchProduct_posRat (χ : U𝔽) (a : Fˣ) (r : ℚ)
    (hr : 0 < r) (ha : a.val = (r : F)) : principalArchProduct (centeredChar(χ)) a = 1 := by
  obtain ⟨ω, he, _, hω⟩ := centeredArchProduct_shape χ a
  rw [he, hω r hr ha, one_mul]
  have hs (w : InfinitePlace F) : logAt(w,a) * (radial(χ,w) - center(χ)) =
      (Real.log ‖r‖ : ℂ) * ((w.mult : ℂ) * (radial(χ,w) - center(χ))) := by
    rw [ha, w.map_ratCast]
    ring
  simp_rw [hs, ← Finset.mul_sum, schanuel_center_sum, mul_zero, Complex.exp_zero]

private theorem centeredArchProduct_mem (χ : U𝔽) (a : Fˣ) :
    principalArchProduct (centeredChar(χ)) a ∈ expImage (logarithmField normalField).toSubalgebra.toSubmodule := by
  let K := logarithmField normalField
  let A := principalArchProduct (centeredChar(χ))
  have hunit (b : Fˣ) (hN : |Algebra.norm ℚ b.val| = 1) : A b ∈ expImage K.toSubalgebra.toSubmodule := by
    obtain ⟨ω, he, hω, _⟩ := centeredArchProduct_shape χ b
    refine he ▸ (expImage _).mul_mem (expImage_mono (normOneLogs_le_field _) (hω hN)) ⟨_, ?_, rfl⟩
    apply K.sum_mem
    intro w _
    apply K.mul_mem _ (centered_radial_mem χ w)
    exact K.mul_mem (K.natCast_mem _) (normOneLogs_le_field _ (normOne_log_at_place w b hN))
  let r := |Algebra.norm ℚ a.val|
  have hr : 0 < r := abs_pos.mpr (Algebra.norm_ne_zero_iff.mpr a.ne_zero)
  let c := Units.mk0 (r : F) (Rat.cast_ne_zero.mpr hr.ne')
  let b := a ^ degree / c
  have hN : |Algebra.norm ℚ b.val| = 1 := by
    dsimp only [b]
    rw [Units.val_div_eq_div_val, Units.val_pow_eq_pow_val]
    change |Algebra.norm ℚ (a.val ^ degree / algebraMap ℚ F r)| = 1
    rw [div_eq_mul_inv, map_mul, Algebra.norm_inv, ← div_eq_mul_inv, map_pow, Algebra.norm_algebraMap, abs_div, abs_pow, abs_pow, abs_of_pos hr]
    exact div_self (pow_ne_zero _ hr.ne')
  have hb := hunit b hN
  have he := congrArg A (show b * c = a ^ degree from div_mul_cancel _ _)
  rw [map_mul, map_pow, show A c = 1 from centeredArchProduct_posRat χ c r hr rfl, mul_one] at he
  rw [he] at hb
  exact expImage_root (fun z hz ↦ normOneLogs_le_field _ (normOneLogs_period _ z hz)) Module.finrank_pos hb

/-- For a centered character the value on a finite one-place idele has a
logarithm in the logarithm field, by principalizing a power of its ideal class. -/
private theorem centeredFiniteValue_mem (χ : U𝔽) (v : Primes) (u : (v.adicCompletion F)ˣ) :
    finitePlaceRestriction F v (centeredChar(χ)) u ∈ expImage (logarithmField normalField).toSubalgebra.toSubmodule := by
  classical
  let η := centeredChar(χ)
  let K := logarithmField normalField
  let I := IdeleGroup (𝓞 F) F
  let g : I := IdeleGroup.ofAdicCompletion (𝓞 F) F v u
  let q := QuotientGroup.mk' (IdeleGroup.principalSubgroup (𝓞 F) F)
  obtain ⟨_, _, _, _, _, hFin, ⟨ePic⟩⟩ := ideleClassGroup_finiteness F
  let : Finite (CommRing.Pic (𝓞 F)) := @Finite.of_equiv _ _ hFin ePic.toEquiv
  obtain ⟨p, _, _, hker, _⟩ := idele_ideal_class_exact F
  obtain ⟨n, hn, hpow⟩ := (isOfFinOrder_of_finite (p g)).exists_pow_eq_one
  have hgn : p (g ^ n) = 1 := by rw [map_pow, hpow]
  obtain ⟨d, hd⟩ := (hker (g ^ n)).mp hgn
  obtain ⟨_, ⟨a, rfl⟩, h, hh, he⟩ := Subgroup.mem_sup.mp d.property
  have heq : IdeleGroup.unitEmbedding (𝓞 F) F a * h = g ^ n := he.trans hd
  have hval : η (q g) ^ n = η (q h) := by
    rw [← map_pow, ← map_pow, ← heq, map_mul, map_mul]
    have ha : q (IdeleGroup.unitEmbedding (𝓞 F) F a) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr ⟨a, rfl⟩
    rw [ha, map_one, one_mul]
  change η (q g) ∈ expImage K.toSubalgebra.toSubmodule
  apply expImage_root (fun z hz ↦ normOneLogs_le_field _ (normOneLogs_period _ z hz)) hn
  obtain ⟨z, hz, hfact⟩ := finiteIntegral_character_product η h ((mem_integralIdeleRange_iff F h).mp hh)
  rw [hval]
  change η (QuotientGroup.mk h) ∈ _
  rw [hfact]
  apply (expImage _).mul_mem _ (expImage_mono (normOneLogs_le_field _) hz)
  have hc (w : InfinitePlace F) : (Units.map ((Pi.evalRingHom _ w).comp (RingHom.fst _ _)).toMonoidHom h) =
        (principalAt(w,a))⁻¹ := by
    have harg := congrArg (Units.map ((Pi.evalRingHom _ w).comp
      (RingHom.fst (InfiniteAdeleRing F) (FiniteAdeleRing (𝓞 F) F))).toMonoidHom) heq
    rw [map_mul, map_pow] at harg
    change (principalAt(w,a)) * _ = (1 : w.Completionˣ) ^ n at harg
    rw [one_pow] at harg
    exact eq_inv_of_mul_eq_one_right harg
  have heprod : (∏ w : InfinitePlace F, infinitePlaceRestriction F w η
      (Units.map ((Pi.evalRingHom _ w).comp (RingHom.fst _ _)).toMonoidHom h)) =
        (principalArchProduct η a)⁻¹ := by
    change _ = (∏ w : InfinitePlace F, infinitePlaceRestriction F w η (principalAt(w,a)))⁻¹
    rw [← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun w _ ↦ ?_
    rw [hc]
    apply eq_inv_of_mul_eq_one_right
    rw [← map_mul, mul_inv_cancel, map_one]
  rw [heprod]
  exact expImage_inv (centeredArchProduct_mem χ a)

/-- At a finite pole the shifted frequency times the logarithm of the
residue norm lies in the logarithm field. -/
private theorem centeredFinitePole_log (χ : U𝔽) (v : Primes) {s : ℂ}
    (hv : meromorphicOrderAt (finiteHeckeEulerFactor χ v) s < 0) :
    s.re = 0 ∧ (Real.log (v.asIdeal.absNorm : ℝ) : ℂ) * (s + center(χ)) ∈ logarithmField normalField := by
  have hq1 : 1 < (v.asIdeal.absNorm : ℝ) := by exact_mod_cast HeightOneSpectrum.one_lt_absNorm v
  have hq0 := zero_lt_one.trans hq1
  have hq : (v.asIdeal.absNorm : ℂ) ≠ 0 := by exact_mod_cast hq0.ne'
  obtain ⟨hu, hp⟩ := (excess_finite_pole χ v s).mp hv
  rw [Complex.cpow_neg, mul_inv_eq_iff_eq_mul₀ (Complex.cpow_ne_zero_iff.mpr (Or.inl hq)), one_mul] at hp
  constructor
  · have hn := norm_ideleClassNormTwist_zero_localValue χ v
    rw [hp, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hq0] at hn
    have he := congrArg Real.log hn
    rw [Real.log_rpow hq0, Real.log_one] at he
    exact (mul_eq_zero.mp he).resolve_right (Real.log_pos hq1).ne'
  let val : Valuation (v.adicCompletion F) (WithZero (Multiplicative ℤ)) := Valued.v
  obtain ⟨π, hπ⟩ := val.exists_isUniformizer_of_isCyclic_of_nontrivial
  let u := Units.mk0 (π : v.adicCompletion F) hπ.ne_zero
  let g := IdeleClassGroup.ofAdicCompletion (𝓞 F) F v u
  have hn : (((ideleClassNorm F g).val : ℝ≥0) : ℝ) = (v.asIdeal.absNorm : ℝ)⁻¹ := by
    dsimp only [g]
    rw [ideleClassNorm_ofAdicCompletion]
    exact norm_uniformizer_adicCompletion v _ hπ
  rw [hu.localValue_eq u hπ, HeckeCharacter.restrict, MulChar.ofUnitHom_coe] at hp
  change (χ g : ℂ) * _ ^ (0 : ℂ) = _ at hp
  rw [Complex.cpow_zero, mul_one] at hp
  have he : finitePlaceRestriction F v (centeredChar(χ)) u =
      (v.asIdeal.absNorm : ℂ) ^ (s + center(χ)) := by
    change (χ g : ℂ) * (((ideleClassNorm F g).val : ℝ) : ℂ) ^ (-center(χ)) = _
    rw [hp, hn, Complex.ofReal_inv, Complex.inv_cpow_ofReal_nonneg (Nat.cast_nonneg _),
      Complex.cpow_neg, inv_inv, Complex.ofReal_natCast, Complex.cpow_add _ _ hq]
  apply expImage_log_mem (fun z hz ↦ normOneLogs_le_field _ (normOneLogs_period _ z hz))
  have h := centeredFiniteValue_mem χ v u
  rwa [he, Complex.cpow_def_of_ne_zero hq, ← Complex.natCast_log] at h

/-- Paper: Theorem 8.1.3.2(3)(c), p. 408. Under Schanuel, a distinct-prime
collision for a unitary character determines the negative diagonal norm frequency. -/
theorem finiteHeckeEulerFactors_common_pole_of_schanuel (hSchanuel : schanuel)
    (v w : Primes) (hp : v.under (𝓞 ℚ) ≠ w.under (𝓞 ℚ)) {s : ℂ}
    (hv : meromorphicOrderAt (finiteHeckeEulerFactor χ v) s < 0)
    (hw : meromorphicOrderAt (finiteHeckeEulerFactor χ w) s < 0) :
    s = -(centerFrequency(χ) : ℂ) * Complex.I := by
  let K := logarithmField normalField
  let q : Fin 2 → ℕ := ![v.asIdeal.absNorm, w.asIdeal.absNorm]
  let L (u : Primes) := (Real.log (u.asIdeal.absNorm : ℝ) : ℂ)
  have hL : (fun i ↦ (Real.log (q i : ℝ) : ℂ)) = ![L v, L w] := by
    funext i
    fin_cases i <;> rfl
  have hq (i : Fin 2) : 0 < q i := by
    fin_cases i
    · exact zero_lt_one.trans (HeightOneSpectrum.one_lt_absNorm v)
    · exact zero_lt_one.trans (HeightOneSpectrum.one_lt_absNorm w)
  have hi : LinearIndependent K ![L v, L w] := by
    rw [← hL]
    exact (schanuel_primeLogs normalField hSchanuel q hq (hL ▸ algebraicTwist_log_independent v w hp)).linearIndependent
  have hnv : L v ≠ 0 := Complex.ofReal_ne_zero.mpr
    (Real.log_pos (by exact_mod_cast HeightOneSpectrum.one_lt_absNorm v)).ne'
  suffices s + center(χ) = 0 by simpa only [neg_mul] using eq_neg_of_add_eq_zero_left this
  by_contra hn
  have hmem : L w / L v ∈ K := by
    rw [← mul_div_mul_right (L w) (L v) hn]
    exact K.div_mem (centeredFinitePole_log χ w hw).2 (centeredFinitePole_log χ v hv).2
  apply (LinearIndependent.pair_iff' hnv).mp hi (⟨L w / L v, hmem⟩ : K)
  change L w / L v * L v = L w
  exact div_mul_cancel₀ _ hnv

/-- On the imaginary axis an archimedean pole specifies the radial parameter.
The parity, angular weight and gamma pole index translate only the real part. -/
private theorem radial_eq_neg_of_infinite_pole (χ : U𝔽) (w : InfinitePlace F) {s : ℂ}
    (hs : s.re = 0) (hw : meromorphicOrderAt (fun z ↦ infiniteLocalEulerFactor w
      (infinitePlaceRestriction F w (ideleClassNormTwist χ z))) s < 0) :
    s = -radial(χ,w) := by
  apply Complex.ext
  · rw [hs, Complex.neg_re, schanuel_radial_re, neg_zero]
  let c := infinitePlaceRestriction F w (ideleClassNormTwist χ 0)
  by_cases hr : w.IsReal
  · let p := (realHeckeCharacter_parameters χ w hr).exists.choose
    have hp : radial(χ,w) = p.1 := by
      rw [show radial(χ,w) = (realLocalEulerParameters w hr c).exists.choose.1 from dite_eq_left hr]
      exact congrArg Prod.fst ((realLocalEulerParameters w hr c).unique
        (realLocalEulerParameters w hr c).exists.choose_spec (realHeckeCharacter_parameters χ w hr).exists.choose_spec.2)
    rw [infiniteLocalEulerFactor_order_real χ w hr s] at hw
    split_ifs at hw with h
    · obtain ⟨j, hj⟩ := h
      rw [hp, hj]
      simp [Complex.mul_im, p]
    · exact (lt_irrefl _ hw).elim
  · let hc := InfinitePlace.not_isReal_iff_isComplex.mp hr
    let p := (complexHeckeCharacter_parameters χ w hc).exists.choose
    have hp : radial(χ,w) = p.1 := by
      rw [show radial(χ,w) = (complexLocalEulerParameters w hc c).exists.choose.1 from dite_eq_right hr]
      exact congrArg Prod.fst ((complexLocalEulerParameters w hc c).unique
        (complexLocalEulerParameters w hc c).exists.choose_spec (complexHeckeCharacter_parameters χ w hc).exists.choose_spec.2)
    rw [infiniteLocalEulerFactor_order_complex χ w hc s] at hw
    split_ifs at hw with h
    · obtain ⟨j, hj⟩ := h
      rw [hp, hj]
      simp [Complex.div_ofNat_im, p]
    · exact (lt_irrefl _ hw).elim

/-- Paper: Theorem 8.1.3.2(3)(c), p. 408. Under Schanuel, a finite and an infinite
Euler factor can meet only at the same centered parameter. -/
theorem mixedHeckeEulerFactors_common_pole_of_schanuel (hSchanuel : schanuel)
    (v : Primes) (w : InfinitePlace F) {s : ℂ}
    (hv : meromorphicOrderAt (finiteHeckeEulerFactor χ v) s < 0)
    (hw : meromorphicOrderAt (fun z ↦ infiniteLocalEulerFactor w
      (infinitePlaceRestriction F w (ideleClassNormTwist χ z))) s < 0) :
    s = -(centerFrequency(χ) : ℂ) * Complex.I := by
  let K := logarithmField normalField
  let l := (Real.log (v.asIdeal.absNorm : ℝ) : ℂ)
  have hq : 1 < v.asIdeal.absNorm := HeightOneSpectrum.one_lt_absNorm v
  have hl : l ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.log_pos (by exact_mod_cast hq)).ne'
  obtain ⟨hs, hprod⟩ := centeredFinitePole_log χ v hv
  have hmem : s + center(χ) ∈ K := by
    rw [radial_eq_neg_of_infinite_pole χ w hs hw, show -radial(χ,w) + center(χ) = -(radial(χ,w) - center(χ)) by ring]
    exact K.neg_mem (centered_radial_mem χ w)
  suffices s + center(χ) = 0 by simpa only [neg_mul] using eq_neg_of_add_eq_zero_left this
  by_contra hn
  have h : l ∈ K := by
    rw [← mul_div_cancel_right₀ l hn]
    exact K.div_mem hprod hmem
  have hi := schanuel_primeLogs normalField hSchanuel (fun _ : Unit ↦ v.asIdeal.absNorm)
    (fun _ ↦ zero_lt_one.trans hq) (linearIndependent_unique_iff.mpr hl)
  exact (hi.transcendental ()) (isAlgebraic_algebraMap (A := ℂ) (⟨l, h⟩ : K))

end SchanuelCollisions

include hχ in
/-- Compute the archimedean order by cancelling the finite factors in the local order sum
at a stage with trivial Picard group. -/
private theorem gammaOrder_eq_sum_local (s : ℂ) :
    meromorphicOrderAt (heckeGammaFactor χ) s = ∑ w : InfinitePlace F,
      meromorphicOrderAt (fun z ↦ infiniteLocalEulerFactor w
        (infinitePlaceRestriction F w (ideleClassNormTwist χ z))) s := by
  classical
  obtain ⟨T, hST, hPic⟩ := (picard_uniformization F S).1
  have hT : ideleClassNormTwist χ 0 ∈ unramifiedOutside F T :=
    fun v hv ↦ hχ v (fun h ↦ hv (hST h))
  obtain ⟨ψ, hψ⟩ := excess_unitary_restriction χ hT
  let c := sIdeleRestriction F T ⟨ideleClassNormTwist χ 0, hT⟩
  have hc : c = quasiCharacterNormTwist (sIdeleQuotientNorm F T)
      (isProperMap_sIdeleQuotientNorm F T).continuous
      ((⟨Circle.coeHom, continuous_subtype_val⟩ : Circle →ₜ* ℂ).comp ψ) 0 := by
    rw [show c = _ from hψ]
    ext1 x
    change (ψ x : ℂ) = (ψ x : ℂ) * _ ^ (0 : ℂ)
    rw [Complex.cpow_zero, mul_one]
  have hprod := sLocalHeckeL_order_eq_sum T hPic χ hT s
  dsimp only at hprod
  have heq (z : ℂ) : sLocalHeckeL (quasiCharacterNormTwist (sIdeleQuotientNorm F T)
      (isProperMap_sIdeleQuotientNorm F T).continuous c z) =
      heckeGammaFactor χ z * ∏ v ∈ T, finiteHeckeEulerFactor χ v z := by
    rw [show c = _ from hψ, sLocalHeckeL_eq_partialEulerProduct ψ χ hT hc,
      Finset.prod_coe_sort T (fun v ↦ finiteHeckeEulerFactor χ v z)]
  rw [funext heq] at hprod
  rw [show (fun z ↦ heckeGammaFactor χ z * ∏ v ∈ T, finiteHeckeEulerFactor χ v z) =
      heckeGammaFactor χ * (fun z ↦ ∏ v ∈ T, finiteHeckeEulerFactor χ v z) from rfl,
    meromorphicOrderAt_mul (meromorphic_heckeGammaFactor χ s)
    (MeromorphicAt.fun_prod fun v _ ↦ excess_finite_meromorphicAt χ v s),
    meromorphicOrderAt_fun_prod (fun v (_ : v ∈ T) ↦ excess_finite_meromorphicAt χ v s)] at hprod
  apply (WithTop.add_right_inj _).mp hprod
  apply WithTop.sum_ne_top.mpr
  intro v _
  by_cases hv : (ideleClassNormTwist χ 0).IsUnramifiedAt v
  · obtain ⟨t, ht, -⟩ := reciprocalEulerFactor_existsUnique_phase χ v hv
    rw [finiteHeckeEulerFactor_order_of_phase χ v hv t ht.2]
    split <;> decide
  · rw [show finiteHeckeEulerFactor χ v = fun _ ↦ 1 from funext fun z ↦ by
      simp [finiteHeckeEulerFactor, hv]]
    simp [meromorphicOrderAt_const]

/-- Paper: Theorem 8.1.3.2(3)(c), p. 408. Under Schanuel, excess over the field
degree can occur only at the negative diagonal norm frequency. -/
theorem sLocalRhoPoleOrder_excess_of_schanuel (hSchanuel : schanuel)
    {s : ℂ} (hs : degree < sLocalRhoPoleOrder (chartₛ(χ, hχ) s)) :
    s = -(centerFrequency(χ) : ℂ) * Complex.I := by
  classical
  by_contra hne
  let A (w : InfinitePlace F) := meromorphicOrderAt (fun z ↦ infiniteLocalEulerFactor w
    (infinitePlaceRestriction F w (ideleClassNormTwist χ z))) s
  let E (v : Primes) := meromorphicOrderAt (finiteHeckeEulerFactor χ v) s
  have hdeg : -(degree : WithTop ℤ) ≤ 0 :=
    WithTop.coe_le_coe.mpr (neg_nonpos.mpr (Int.natCast_nonneg degree))
  have hb : -(degree : WithTop ℤ) ≤ (∑ w, A w) + ∑ v ∈ S, E v := by
    by_cases h : ∃ v ∈ S, E v < 0
    · obtain ⟨v, hvS, hv⟩ := h
      have ha : 0 ≤ ∑ w, A w := Finset.sum_nonneg fun w _ ↦ le_of_not_gt fun hw ↦
        hne (mixedHeckeEulerFactors_common_pole_of_schanuel χ hSchanuel v w hv hw)
      refine le_add_of_nonneg_left ha |>.trans' ?_
      apply (excess_finite_order_over_prime χ S (v.under (𝓞 ℚ)) s).trans
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro w hw hnot
      exact le_of_not_gt fun hp ↦ hne (finiteHeckeEulerFactors_common_pole_of_schanuel χ
        hSchanuel w v (fun he ↦ hnot (Finset.mem_filter.mpr ⟨hw, he⟩)) hp hv)
    · apply le_add_of_nonneg_right (Finset.sum_nonneg fun v hv ↦ le_of_not_gt fun hp ↦ h ⟨v, hv, hp⟩) |>.trans'
      have ha (w : InfinitePlace F) : (-1 : WithTop ℤ) ≤ A w := by
        dsimp only [A]
        by_cases hw : w.IsReal
        · rw [infiniteLocalEulerFactor_order_real χ w hw]
          split <;> decide
        · rw [infiniteLocalEulerFactor_order_complex χ w (InfinitePlace.not_isReal_iff_isComplex.mp hw)]
          split <;> decide
      have hc : archCount ≤ degree := by
        rw [InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
          ← InfinitePlace.card_add_two_mul_card_eq_rank]
        omega
      calc
        -(degree : WithTop ℤ) ≤ ((-(archCount : ℤ) : ℤ) : WithTop ℤ) := WithTop.coe_le_coe.mpr (neg_le_neg (Int.ofNat_le.mpr hc))
        _ = ∑ _ : InfinitePlace F, (-1 : WithTop ℤ) := by simp
        _ ≤ ∑ w, A w := Finset.sum_le_sum fun w _ ↦ ha w
  obtain ⟨ψ, hψ⟩ := excess_unitary_restriction χ hχ
  have hc : sIdeleRestriction F S ⟨ideleClassNormTwist χ 0, hχ⟩ =
      twistₛ ((⟨Circle.coeHom, continuous_subtype_val⟩ : Circle →ₜ* ℂ).comp ψ) 0 := by
    rw [hψ]
    ext1 x
    change (ψ x : ℂ) = (ψ x : ℂ) * _ ^ (0 : ℂ)
    rw [Complex.cpow_zero, mul_one]
  have hle := excess_order_ge_L ψ s
  dsimp only at hle
  have heq (z : ℂ) := (sLocalHeckeL_eq_partialEulerProduct ψ χ hχ hc z).trans
    (congrArg (heckeGammaFactor χ z * ·) (Finset.prod_coe_sort S (fun v ↦ finiteHeckeEulerFactor χ v z)))
  rw [funext heq] at hle
  rw [show (fun z ↦ heckeGammaFactor χ z * ∏ v ∈ S, finiteHeckeEulerFactor χ v z) =
      heckeGammaFactor χ * (fun z ↦ ∏ v ∈ S, finiteHeckeEulerFactor χ v z) from rfl,
    meromorphicOrderAt_mul (meromorphic_heckeGammaFactor χ s)
    (MeromorphicAt.fun_prod fun v _ ↦ excess_finite_meromorphicAt χ v s),
    meromorphicOrderAt_fun_prod (fun v (_ : v ∈ S) ↦ excess_finite_meromorphicAt χ v s),
    gammaOrder_eq_sum_local χ hχ] at hle
  have hmin := le_min hdeg (hb.trans hle)
  rw [← hψ, ← excess_orderBound_eq, sLocalIdelicOrderBound_eq_neg_poleOrder] at hmin
  exact (not_le.mpr hs) (by exact_mod_cast neg_le_neg_iff.mp (WithTop.coe_le_coe.mp hmin))

local instance instMeasurableSLocalNormOneSec1b :
    MeasurableSpace (MonoidHom.ker (sIdeleQuotientNorm F S)) := borel _

local instance instHaarSLocalNormOneSec1b :
    (sLocalNormOneQuotientMeasure F S).IsHaarMeasure :=
  (sLocalNormOneQuotientMeasure_normProduct (F := F) (S := S)).1

local notation "unitaryChart(" ψ ")" =>
  twistₛ ((⟨Circle.coeHom, continuous_subtype_val⟩ : Circle →ₜ* ℂ).comp ψ)
local notation "compactType(" ψ ")" =>
  (ψ : PontryaginDual Jₛ).comp (⟨(MonoidHom.ker mₛ).subtype, continuous_subtype_val⟩ : MonoidHom.ker mₛ →ₜ* Jₛ)
local notation "thetaValue(" ψ "," f "," g ")" =>
  sLocalHomogeneousAdelicTheta F S (compactType(ψ)) f g
local notation "normReal(" g ")" => ((mₛ g : ℝ≥0) : ℝ)
local notation "testSpace" => SchwartzBruhat (Multiplicative (SAdeleRing F S))

/-- Paper: Corollary 8.1.3.3, p. 412. On each bounded set of tests, one constant bounds
homogeneous theta for every unitary character and every idele of norm less than one. -/
theorem sLocalHomogeneousAdelicTheta_log_bound (harch : archCount = 1)
    (B : Set testSpace) (hB : Bornology.IsVonNBounded ℂ B) :
    ∃ C > (0 : ℝ), ∀ (ψ : PontryaginDual Jₛ), ∀ f ∈ B, ∀ g : Jₛ, normReal(g) < 1 →
      ‖thetaValue(ψ, f, g)‖ ≤ C * (1 + |Real.log (normReal(g))|) ^ S.card := by
  let μ := sLocalNormOneQuotientMeasure F S
  have : CompactSpace (MonoidHom.ker mₛ) := isCompact_iff_compactSpace.mp
    ((isProperMap_sIdeleQuotientNorm F S).isCompact_preimage (isCompact_singleton (x := 1)))
  let : IsFiniteMeasure μ := ⟨isCompact_univ.measure_lt_top⟩
  obtain ⟨A, B₀, hA, hB₀, hb⟩ := sLocalAdelicTheta_log_growth_bounded F S B hB
  have hrank : archCount + S.card - 1 = S.card := by omega
  simp only [hrank] at hb
  let V := μ.real univ
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  refine ⟨(A + B₀) * V + 1, by positivity, fun ψ f hf g hg ↦ ?_⟩
  let x := |Real.log (normReal(g))|
  have hx0 : 0 ≤ x := abs_nonneg _
  have hL : 1 ≤ (1 + x) ^ S.card := one_le_pow₀ (by linarith)
  have hxL : x ^ S.card ≤ (1 + x) ^ S.card := pow_le_pow_left₀ hx0 (by linarith) _
  have hpoint (h : MonoidHom.ker mₛ) :
      ‖sLocalAdelicThetaOnClasses F S f (g * h.val) * (compactType(ψ) h : ℂ)‖ ≤
        (A + B₀) * (1 + x) ^ S.card := by
    obtain ⟨k, hk⟩ := QuotientGroup.mk_surjective (g * h.val)
    have hn : sIdeleNorm F S k = mₛ g := by
      rw [← sIdeleQuotientNorm_mk F S k, hk, map_mul, h.property, mul_one]
    rw [norm_mul, Circle.norm_coe, mul_one, ← hk, sLocalAdelicThetaOnClasses_mk]
    have he := hb f hf k (by simpa only [hn] using hg)
    rw [hn] at he
    refine he.trans ?_
    change A * x ^ S.card + B₀ ≤ (A + B₀) * (1 + x) ^ S.card
    rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hxL hA.le) (le_mul_of_one_le_right hB₀.le hL)
  have hi := norm_integral_le_of_norm_le_const (μ := μ) (.of_forall hpoint)
  change ‖∫ h : MonoidHom.ker mₛ, sLocalAdelicThetaOnClasses F S f (g * h.val) * (compactType(ψ) h : ℂ) ∂μ‖ ≤ _
  calc
    ‖∫ h : MonoidHom.ker mₛ, sLocalAdelicThetaOnClasses F S f (g * h.val) * (compactType(ψ) h : ℂ) ∂μ‖
        ≤ ((A + B₀) * (1 + x) ^ S.card) * V := hi
    _ ≤ ((A + B₀) * V + 1) * (1 + x) ^ S.card := by nlinarith [hL]

local notation "unramifiedCount(" ψ ")" =>
  (@Finset.filter S (fun v : S ↦ ∀ a : (v.val.adicCompletionIntegers F)ˣ,
    sLocalFiniteRestriction v (unitaryChart(ψ) 0)
      (Units.map (v.val.adicCompletionIntegers F).subtype.toMonoidHom a) = 1)
    (Classical.decPred _) Finset.univ).card
local notation "lambdaAt(" ψ "," u ")" =>
  -(infiniteLocalRadialExponent u (sLocalInfiniteRestriction u (unitaryChart(ψ) 0))).im * Complex.I
local notation "coeffAt(" ψ "," f "," r "," lam ")" =>
  sLocalZLaurentCoeff f (unitaryChart(ψ) lam) (-((r : ℤ) + 1))
local notation "leadingTerm(" ψ "," f "," g "," r "," lam ")" =>
  star ((ψ : PontryaginDual Jₛ) g : ℂ) * (normReal(g) : ℂ) ^ (-lam) *
    coeffAt(ψ, f, r, lam) / (Nat.factorial r : ℂ) * (-(Real.log (normReal(g)) : ℂ)) ^ r

/-- If a meromorphic germ at `0` has order at least `-(r : ℤ)`, then the residue after dividing
by `z ^ (-(r : ℤ))` vanishes. -/
private theorem sLocalHomogeneousAdelicTheta_leadingCoeff_eq_zero_aux {h : ℂ → ℂ} {r : ℕ}
    (hm : MeromorphicAt h 0) (ho : ((-(r : ℤ) : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt h 0) :
    complexResidue (fun z ↦ h z / z ^ (-((r : ℤ) + 1) + 1)) 0 = 0 := by
  let g : ℂ → ℂ := (id ^ r) * h
  have hgm : MeromorphicAt g 0 := ((analyticAt_id.pow r).meromorphicAt).mul hm
  have hgo : 0 ≤ meromorphicOrderAt g 0 := by
    change 0 ≤ meromorphicOrderAt ((id ^ r) * h) 0
    rw [meromorphicOrderAt_mul (analyticAt_id.pow r).meromorphicAt hm,
      (analyticAt_id.pow r).meromorphicOrderAt_eq, analyticOrderAt_pow analyticAt_id,
      analyticOrderAt_id]
    simp only [nsmul_eq_mul, mul_one, ENat.map_natCast, WithTop.coe_natCast]
    have hadd : ((r : ℤ) : WithTop ℤ) + ((-(r : ℤ) : ℤ) : WithTop ℤ) ≤
        ((r : ℤ) : WithTop ℤ) + meromorphicOrderAt h 0 := add_le_add le_rfl ho
    have hzero : ((r : ℤ) : WithTop ℤ) + ((-(r : ℤ) : ℤ) : WithTop ℤ) = 0 := by
      rw [← WithTop.coe_add, add_neg_cancel, WithTop.coe_zero]
    rw [hzero, WithTop.coe_natCast] at hadd
    exact hadd
  obtain ⟨B, hB, hBg⟩ := hgm.meromorphicOrderAt_nonneg_iff.mp hgo
  have hEq : (fun z : ℂ ↦ h z / z ^ (-((r : ℤ) + 1) + 1)) =ᶠ[𝓝[≠] 0] B := by
    filter_upwards [hBg, self_mem_nhdsWithin] with z hz hzne
    have hzne' : z ≠ 0 := hzne
    have hpow : -((r : ℤ) + 1) + 1 = -(r : ℤ) := by ring
    rw [hpow, zpow_neg, div_inv_eq_mul, zpow_natCast, mul_comm]
    exact hz
  obtain ⟨δ, hδ, hδEq⟩ := Metric.nhdsWithin_basis_ball.eventually_iff.mp hEq
  obtain ⟨R, hR, hBR⟩ := hB.exists_ball_analyticOnNhd
  refine (tendsto_const_nhds.congr' ?_).limUnder_eq
  filter_upwards [Ioo_mem_nhdsGT (lt_min hδ hR)] with ρ hρ
  have hρδ := hρ.2.trans_le (min_le_left δ R)
  have hρR := hρ.2.trans_le (min_le_right δ R)
  have hB0 : circleIntegral B 0 ρ = 0 := by
    have hAi := hBR.mono (Metric.closedBall_subset_ball hρR)
    exact Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hρ.1.le countable_empty
      hAi.continuousOn (fun z hz ↦ (hAi z (Metric.ball_subset_closedBall hz.1)).differentiableAt)
  have hc : circleIntegral (fun z : ℂ ↦ h z / z ^ (-((r : ℤ) + 1) + 1)) 0 ρ =
      circleIntegral B 0 ρ := by
    refine circleIntegral.integral_congr hρ.1.le fun z hz ↦ hδEq ?_
    have hdist := Metric.mem_sphere.mp hz
    exact ⟨Metric.mem_ball.mpr (hdist.trans_lt hρδ), mem_compl_singleton_iff.mpr fun h0 ↦
      hρ.1.ne (by simpa [h0] using hdist)⟩
  rw [hc, hB0, zero_div]

private theorem sLocalHomogeneousAdelicTheta_leadingCoeff_eq_zero_shift
    {Z : ℂ → ℂ} {lam : ℂ} (h : MeromorphicAt Z lam) : MeromorphicAt (Z ∘ (· + lam)) 0 := by
  have h' : MeromorphicAt Z (0 + lam) := by simpa only [zero_add] using h
  exact h'.comp_analyticAt (g := fun z : ℂ ↦ z + lam) (by fun_prop)

/-- With one archimedean place, at most one archimedean and one pole per
unramified finite place contribute to the multiplicity. -/
private theorem thetaMultiplicity_le (harch : archCount = 1)
    (ψ : PontryaginDual Jₛ) (f : testSpace) (lam : ℂ) :
    sLocalPolarMultiplicity f (unitaryChart(ψ) lam) ≤ unramifiedCount(ψ) + 1 := by
  classical
  let r := unramifiedCount(ψ)
  let χ₀ : QuasiCharacter Jₛ :=
    (⟨Circle.coeHom, continuous_subtype_val⟩ : Circle →ₜ* ℂ).comp ψ
  have hshift : (fun z ↦ sLocalIdelicZFunction f (twistₛ (twistₛ χ₀ lam) z)) =
      (fun z ↦ sLocalIdelicZFunction f (twistₛ χ₀ z)) ∘ (· + lam) := by
    funext z
    simp only [Function.comp_apply, excess_center]
  have hgerm : meromorphicOrderAt (fun z ↦ sLocalIdelicZFunction f (twistₛ (twistₛ χ₀ lam) z)) 0 =
      meromorphicOrderAt (fun z ↦ sLocalIdelicZFunction f (twistₛ χ₀ z)) lam := by
    rw [hshift, meromorphicOrderAt_comp_add_const_eq_meromorphicOrderAt, zero_add]
  have hρ : ((-(r + 1 : ℕ) : ℤ) : WithTop ℤ) ≤
      meromorphicOrderAt (fun z ↦ sLocalRhoFactor (twistₛ χ₀ z)) lam := by
    by_cases hlt : meromorphicOrderAt (fun z ↦ sLocalRhoFactor (twistₛ χ₀ z)) lam < 0
    · rw [sLocalRhoFactor_orderAt_pole (F := F) (S := S) ψ lam hlt]
      have ha : (Finset.univ.filter (fun w : InfinitePlace F ↦ meromorphicOrderAt (fun z ↦
          infiniteLocalTateFactor w (sLocalInfiniteRestriction w (twistₛ χ₀ z))) lam < 0)).card ≤ 1 := by
        rw [← harch]
        exact Finset.card_le_univ _
      have hf : (Finset.univ.filter (fun v : S ↦ meromorphicOrderAt (fun z ↦
          finiteLocalTateFactor v.val (sLocalFiniteRestriction v (twistₛ χ₀ z))) lam < 0)).card ≤ r := by
        apply Finset.card_le_card
        intro v hv
        have hv' := (Finset.mem_filter.mp hv).2
        obtain ⟨_, _, hfin⟩ := sLocalRhoFactor_poles_iff_finite (F := F) (S := S) ψ v
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, ((hfin lam).2.1.mp hv').1⟩
      exact_mod_cast (show -((r + 1 : ℕ) : ℤ) ≤ -(((
          (Finset.univ.filter (fun w : InfinitePlace F ↦ meromorphicOrderAt (fun z ↦
            infiniteLocalTateFactor w (sLocalInfiniteRestriction w (twistₛ χ₀ z))) lam < 0)).card +
          (Finset.univ.filter (fun v : S ↦ meromorphicOrderAt (fun z ↦
            finiteLocalTateFactor v.val (sLocalFiniteRestriction v (twistₛ χ₀ z))) lam < 0)).card : ℕ)) : ℤ) by
        omega)
    · exact (show ((-(r + 1 : ℕ) : ℤ) : WithTop ℤ) ≤ 0 from by
        exact_mod_cast (show -((r + 1 : ℕ) : ℤ) ≤ 0 by omega)).trans (le_of_not_gt hlt)
  have horder : ((-(r + 1 : ℕ) : ℤ) : WithTop ℤ) ≤
      meromorphicOrderAt (fun z ↦ sLocalIdelicZFunction f (twistₛ (twistₛ χ₀ lam) z)) 0 := by
    rw [hgerm]
    exact (le_min (by exact_mod_cast (show -((r + 1 : ℕ) : ℤ) ≤ 0 by omega)) hρ).trans
      (sLocalIdelicZFunction_poles (F := F) (S := S) f ψ lam)
  unfold sLocalPolarMultiplicity
  generalize meromorphicOrderAt (fun z ↦ sLocalIdelicZFunction f (twistₛ (twistₛ χ₀ lam) z)) 0 = o at horder ⊢
  induction o using WithTop.recTopCoe with
  | top => simp
  | coe n =>
    have hn : -((r + 1 : ℕ) : ℤ) ≤ n := by exact_mod_cast horder
    rw [WithTop.untop₀_coe]
    omega

/-- Paper: Corollary 8.1.3.3, p. 412. The leading Laurent coefficient vanishes
unless the local zeta function of the test has pole order r+1 at the indicated point. -/
theorem sLocalHomogeneousAdelicTheta_leadingCoeff_eq_zero (harch : archCount = 1)
    (u : InfinitePlace F) (ψ : PontryaginDual Jₛ) (f : testSpace) :
    let r := unramifiedCount(ψ)
    let lam : ℂ := lambdaAt(ψ, u)
    sLocalPolarMultiplicity f (unitaryChart(ψ) lam) ≠ r + 1 → coeffAt(ψ, f, r, lam) = 0 := by
  classical
  intro r lam hne
  let χ₀ : QuasiCharacter Jₛ :=
    (⟨Circle.coeHom, continuous_subtype_val⟩ : Circle →ₜ* ℂ).comp ψ
  have hshift : (fun z ↦ sLocalIdelicZFunction f (twistₛ (twistₛ χ₀ lam) z)) =
      (fun z ↦ sLocalIdelicZFunction f (twistₛ χ₀ z)) ∘ (· + lam) := by
    funext z
    simp only [Function.comp_apply, excess_center]
  have hmer : MeromorphicAt (fun z ↦ sLocalIdelicZFunction f (twistₛ (twistₛ χ₀ lam) z)) 0 := by
    rw [hshift]
    exact sLocalHomogeneousAdelicTheta_leadingCoeff_eq_zero_shift
      ((sLocalIdelicZFunction_meromorphic (F := F) (S := S) f ψ) (mem_univ lam)).meromorphicAt
  have hle : sLocalPolarMultiplicity f (twistₛ χ₀ lam) ≤ r + 1 := thetaMultiplicity_le harch ψ f lam
  have hne' : sLocalPolarMultiplicity f (twistₛ χ₀ lam) ≠ r + 1 := hne
  have hler : sLocalPolarMultiplicity f (twistₛ χ₀ lam) ≤ r := by omega
  have hordr : ((-(r : ℤ) : ℤ) : WithTop ℤ) ≤
      meromorphicOrderAt (fun z ↦ sLocalIdelicZFunction f (twistₛ (twistₛ χ₀ lam) z)) 0 := by
    unfold sLocalPolarMultiplicity at hler
    generalize meromorphicOrderAt (fun z ↦ sLocalIdelicZFunction f (twistₛ (twistₛ χ₀ lam) z)) 0 = o at hler ⊢
    induction o using WithTop.recTopCoe with
    | top => exact le_top
    | coe n =>
      rw [WithTop.untop₀_coe] at hler
      exact_mod_cast (show -(r : ℤ) ≤ n by omega)
  exact sLocalHomogeneousAdelicTheta_leadingCoeff_eq_zero_aux hmer hordr

/-- The fully differenced remainder decays exponentially. Each inverse difference
after the first increases the degree of its polynomial bound by one. -/
private def thetaRemainderWeight (k : ℕ) (x : ℝ) : ℝ :=
  if k = 0 then Real.exp (-x / 4) else (1 + x) ^ (k - 1)

private theorem thetaRemainder_step {G : Type*} [CommGroup G] (l : G → ℝ)
    (a : G) {d : ℝ} (hd : 0 < d) (hstep : ∀ g, l (a * g) = l g - d)
    (k : ℕ) {C A : ℝ} (hC : 0 ≤ C) (hA : 0 ≤ A) :
    ∃ K > (0 : ℝ), ∀ (E : G → ℂ),
      (∀ g, l g ∈ Icc (-d) 0 → ‖E g‖ ≤ A) →
      (∀ g, 0 ≤ l g → ‖E g - E (a * g)‖ ≤ C * thetaRemainderWeight k (l g)) →
      ∀ g, 0 ≤ l g → ‖E g‖ ≤ K * thetaRemainderWeight (k+1) (l g) := by
  have iterate (E : G → ℂ) (W : ℝ → ℝ)
      (hband : ∀ g, l g ∈ Icc (-d) 0 → ‖E g‖ ≤ W (l g))
      (hpos : ∀ g, 0 ≤ l g → ‖E g - E (a * g)‖ ≤ W (l g) - W (l g - d))
      (n : ℕ) (g : G) (hg : -d ≤ l g) (hn : l g ≤ n * d) :
      ‖E g‖ ≤ W (l g) := by
    induction n generalizing g with
    | zero => exact hband g ⟨hg, by simpa only [Nat.cast_zero, zero_mul] using hn⟩
    | succ n ih =>
      by_cases h : l g ≤ 0
      · exact hband g ⟨hg, h⟩
      have hind := ih (a * g) (by rw [hstep]; linarith) (by
        rw [hstep]
        push_cast at hn
        linarith)
      rw [hstep] at hind
      have he := norm_add_le (E g - E (a * g)) (E (a * g))
      rw [sub_add_cancel] at he
      linarith [hpos g (le_of_not_ge h)]
  have large (g : G) : ∃ n : ℕ, l g ≤ (n : ℝ) * d := by
    obtain ⟨n, hn⟩ := exists_nat_ge (l g / d)
    exact ⟨n, (div_le_iff₀ hd).mp hn⟩
  simp only [thetaRemainderWeight, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
  cases k with
  | zero =>
    let q := Real.exp (d / 4)
    have hq : 1 < q := Real.one_lt_exp_iff.mpr (by positivity)
    let B := C / (q - 1)
    have hB : 0 ≤ B := div_nonneg hC (sub_nonneg.mpr hq.le)
    have hBC : B * (q - 1) = C := div_mul_cancel₀ _ (sub_ne_zero.mpr hq.ne')
    let K := A + B * q + 1
    have hK : 0 < K := by dsimp [K]; positivity
    refine ⟨K, hK, fun E hband herr g hg ↦ ?_⟩
    let W (x : ℝ) := K - B * Real.exp (-x / 4)
    obtain ⟨n, hn⟩ := large g
    have h := iterate E W (fun x hx ↦ ?_) (fun x hx ↦ ?_) n g (by linarith) hn
    · simpa only [pow_zero, mul_one] using h.trans (sub_le_self K (mul_nonneg hB (Real.exp_pos _).le))
    · have hle : Real.exp (-l x / 4) ≤ q := Real.exp_le_exp.mpr (by linarith [hx.1])
      dsimp [W, K]
      linarith [hband x hx, mul_le_mul_of_nonneg_left hle hB]
    · have he : Real.exp (-(l x - d) / 4) = Real.exp (-l x / 4) * q := by
        rw [show -(l x - d) / 4 = -l x / 4 + d / 4 by ring, Real.exp_add]
      change _ ≤ (K - B * _) - (K - B * _)
      rw [he, show K - B * Real.exp (-l x / 4) - (K - B * (Real.exp (-l x / 4) * q)) =
        (B * (q - 1)) * Real.exp (-l x / 4) by ring, hBC]
      exact herr x hx
  | succ k =>
    let B := C / d
    have hB : 0 ≤ B := div_nonneg hC hd.le
    let W (x : ℝ) := A + B * (1 + x + d) ^ (k + 1)
    let K := A + B * (1 + d) ^ (k + 1) + 1
    have hK : 0 < K := by dsimp [K]; positivity
    refine ⟨K, hK, fun E hband herr g hg ↦ ?_⟩
    obtain ⟨n, hn⟩ := large g
    have h := iterate E W (fun x hx ↦ ?_) (fun x hx ↦ ?_) n g (by linarith) hn
    · have hmul : 1 + l g + d ≤ (1 + d) * (1 + l g) := by nlinarith
      have hpow := pow_le_pow_left₀ (by linarith : 0 ≤ 1 + l g + d) hmul (k + 1)
      rw [mul_pow] at hpow
      have hone : 1 ≤ (1 + l g) ^ (k+1) := one_le_pow₀ (by linarith)
      dsimp only [K]
      refine h.trans ?_
      dsimp [W]
      nlinarith [mul_le_mul_of_nonneg_left hpow hB, mul_le_mul_of_nonneg_left hone hA]
    · exact (hband x hx).trans (le_add_of_nonneg_right (mul_nonneg hB
        (pow_nonneg (by linarith [hx.1]) _)))
    · have hpow : (1 + l x) ^ k ≤ (1 + l x + d) ^ k :=
        pow_le_pow_left₀ (by linarith) (by linarith) _
      have hineq := mul_le_mul_of_nonneg_right hpow (by linarith : 0 ≤ 1 + l x + d)
      have hlow : (1 + l x) ^ k * d ≤ (1 + l x + d) ^ (k+1) - (1+l x) ^ (k+1) := by
        rw [pow_succ, pow_succ]
        linarith
      have hBC : B * d = C := div_mul_cancel₀ _ hd.ne'
      have h := mul_le_mul_of_nonneg_left hlow hB
      dsimp only [W]
      rw [show 1 + (l x - d) + d = 1 + l x by ring]
      have hb := herr x hx
      simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel] at hb
      nlinarith [h, hBC ▸ (show (B * d) * (1 + l x) ^ k = B * ((1 + l x) ^ k * d) by ring)]

/-- Along a norm-twist chart, the restriction to an archimedean place is the restriction
at exponent zero times the complex power of the local module. -/
private theorem thetaArch_chart_apply (χ : PontryaginDual Jₛ)
    (w : InfinitePlace F) (z : ℂ) (g : w.Completionˣ) :
    sLocalInfiniteRestriction w (unitaryChart(χ) z) g =
      sLocalInfiniteRestriction w (unitaryChart(χ) 0) g *
        ((((Units.map nnNormHom.toMonoidHom ^ w.mult : w.Completionˣ →* ℝ≥0ˣ) g : ℝ≥0) : ℝ) :
          ℂ) ^ z := by
  obtain ⟨x, hx⟩ : ∃ x : Jₛ, ∀ c : QuasiCharacter Jₛ, sLocalInfiniteRestriction w c g = c x :=
    ⟨_, fun _ ↦ rfl⟩
  have hN : (((mₛ x : ℝ≥0) : ℝ) : ℂ) =
      ((((Units.map nnNormHom.toMonoidHom ^ w.mult : w.Completionˣ →* ℝ≥0ˣ) g : ℝ≥0) : ℝ) :
        ℂ) := by
    have he := sLocalInfiniteRestriction_norm (S := S) w g
    rw [hx] at he
    change ((1 : PontryaginDual Jₛ) x : ℂ) * (((mₛ x : ℝ≥0) : ℝ) : ℂ) ^ (1 : ℂ) = _ at he
    simpa only [PontryaginDual.one_apply, Circle.coe_one, one_mul, Complex.cpow_one] using he
  rw [hx, hx, ← hN]
  change (χ x : ℂ) * (((mₛ x : ℝ≥0) : ℝ) : ℂ) ^ z =
    ((χ x : ℂ) * (((mₛ x : ℝ≥0) : ℝ) : ℂ) ^ (0 : ℂ)) * (((mₛ x : ℝ≥0) : ℝ) : ℂ) ^ z
  rw [Complex.cpow_zero, mul_one]

/-- Along a norm-twist chart, the Euler factor at a real place is a translate of the real
Gamma factor. -/
private theorem thetaArch_factor_real (χ : PontryaginDual Jₛ)
    (w : InfinitePlace F) (hw : w.IsReal) :
    let p := (realLocalEulerParameters w hw (sLocalInfiniteRestriction w (unitaryChart(χ) 0))).exists.choose
    ∀ z : ℂ, infiniteLocalEulerFactor w (sLocalInfiniteRestriction w (unitaryChart(χ) z)) =
      Complex.Gammaℝ (z + p.1 + (p.2.val : ℂ)) := by
  intro p z
  let e := (InfinitePlace.Completion.ringEquivRealOfIsReal hw).symm
  have hp := (realLocalEulerParameters w hw
    (sLocalInfiniteRestriction w (unitaryChart(χ) 0))).exists.choose_spec
  have hshape : ∀ x : ℝˣ, sLocalInfiniteRestriction w (unitaryChart(χ) z)
      (Units.map e.toMonoidHom x) =
        (‖(x : ℝ)‖ : ℂ) ^ (z + p.1) * (if 0 < (x : ℝ) then 1 else (-1 : ℂ)) ^ p.2.val := by
    intro x
    have hn : ‖(e (x : ℝ) : w.Completion)‖ = ‖(x : ℝ)‖ :=
      (InfinitePlace.Completion.isometryEquivRealOfIsReal hw).symm.isometry.norm_map_of_map_zero
        (map_zero e) (x : ℝ)
    have hm : (((Units.map nnNormHom.toMonoidHom ^ w.mult : w.Completionˣ →* ℝ≥0ˣ)
        (Units.map e.toMonoidHom x) : ℝ≥0) : ℝ) = ‖(x : ℝ)‖ := by
      simp [InfinitePlace.mult, hw, hn]
    rw [thetaArch_chart_apply, hp x, hm,
      Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr x.ne_zero))]
    ring
  have hq := (realLocalEulerParameters w hw (sLocalInfiniteRestriction w (unitaryChart(χ) z))).unique
    (realLocalEulerParameters w hw (sLocalInfiniteRestriction w (unitaryChart(χ) z))).exists.choose_spec
    (y₂ := (z + p.1, p.2)) hshape
  simp only [infiniteLocalEulerFactor, hw, ↓reduceDIte, hq, p, add_assoc]

/-- Along a norm-twist chart, the Euler factor at a complex place is half a translate of the
complex Gamma factor. -/
private theorem thetaArch_factor_complex (χ : PontryaginDual Jₛ)
    (w : InfinitePlace F) (hw : w.IsComplex) :
    let p := (complexLocalEulerParameters w hw (sLocalInfiniteRestriction w (unitaryChart(χ) 0))).exists.choose
    ∀ z : ℂ, infiniteLocalEulerFactor w (sLocalInfiniteRestriction w (unitaryChart(χ) z)) =
      Complex.Gammaℂ (z + p.1 + (p.2.natAbs : ℂ) / 2) / 2 := by
  intro p z
  let e := (InfinitePlace.Completion.ringEquivComplexOfIsComplex hw).symm
  have hp := (complexLocalEulerParameters w hw
    (sLocalInfiniteRestriction w (unitaryChart(χ) 0))).exists.choose_spec
  have hshape : ∀ x : ℂˣ, sLocalInfiniteRestriction w (unitaryChart(χ) z)
      (Units.map e.toMonoidHom x) =
        ((‖(x : ℂ)‖ ^ 2 : ℝ) : ℂ) ^ (z + p.1) * ((x : ℂ) / (‖(x : ℂ)‖ : ℂ)) ^ p.2 := by
    intro x
    have hn : ‖(e (x : ℂ) : w.Completion)‖ = ‖(x : ℂ)‖ :=
      (InfinitePlace.Completion.isometryEquivComplexOfIsComplex
        hw).symm.isometry.norm_map_of_map_zero (map_zero e) (x : ℂ)
    have hm : (((Units.map nnNormHom.toMonoidHom ^ w.mult : w.Completionˣ →* ℝ≥0ˣ)
        (Units.map e.toMonoidHom x) : ℝ≥0) : ℝ) = ‖(x : ℂ)‖ ^ 2 := by
      simp [InfinitePlace.mult, InfinitePlace.not_isReal_iff_isComplex.mpr hw, hn]
    rw [thetaArch_chart_apply, hp x, hm,
      Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr
        (pow_ne_zero _ (norm_ne_zero_iff.mpr x.ne_zero)))]
    ring
  have hq := (complexLocalEulerParameters w hw
      (sLocalInfiniteRestriction w (unitaryChart(χ) z))).unique
    (complexLocalEulerParameters w hw
      (sLocalInfiniteRestriction w (unitaryChart(χ) z))).exists.choose_spec
    (y₂ := (z + p.1, p.2)) hshape
  simp only [infiniteLocalEulerFactor, InfinitePlace.not_isReal_iff_isComplex.mpr hw,
    ↓reduceDIte, hq, p, add_assoc]

private theorem thetaArch_gamma_regular {a p : ℂ} (ha : -(1/2 : ℝ) < a.re)
    (hp : p.re = 0) (hne : a ≠ -(p.im : ℂ) * Complex.I) (k : ℕ) :
    AnalyticAt ℂ (fun z ↦ Complex.Gammaℝ (z + p + (k : ℂ) / 2)) a := by
  have hG : Complex.Gammaℝ (a + p + (k : ℂ) / 2) ≠ 0 := by
    intro h
    obtain ⟨n, hn⟩ := Complex.Gammaℝ_eq_zero_iff.mp h
    have h := congrArg Complex.re hn
    simp only [Complex.add_re, Complex.div_ofNat_re, Complex.natCast_re, hp, add_zero,
      Complex.neg_re, Complex.mul_re, Complex.natCast_im] at h
    norm_num at h
    have hk : k + 4 * n = 0 := by
      by_contra! hpos
      have h1 : (1 : ℝ) ≤ (k + 4 * n : ℕ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hpos
      push_cast at h1
      linarith
    have hk' : k = 0 := by omega
    have hn' : n = 0 := by omega
    rw [hk', hn'] at hn
    simp only [Nat.cast_zero, zero_div, add_zero, mul_zero, neg_zero] at hn
    exact hne ((eq_neg_of_add_eq_zero_left hn).trans (by apply Complex.ext <;> simp [hp]))
  have hG' := (Complex.differentiable_Gammaℝ_inv.comp
    (show Differentiable ℂ (fun z : ℂ ↦ z + p + (k : ℂ) / 2) by fun_prop)).analyticAt a
  simpa only [Function.comp_def, inv_inv] using hG'.fun_inv (inv_ne_zero hG)

private theorem thetaArch_regular_off_center (harch : archCount = 1)
    (u : InfinitePlace F) (ψ : PontryaginDual Jₛ) (a : ℂ)
    (ha : -(1/2 : ℝ) < a.re) (hne : a ≠ lambdaAt(ψ,u)) :
    sLocalArchimedeanPoleMultiplicity ψ a = 0 := by
  classical
  rw [sLocalArchimedeanPoleMultiplicity, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro w _ hw
  have hu : w = u := (Fintype.card_le_one_iff_subsingleton.mp harch.le).elim _ _
  subst w
  let c := sLocalInfiniteRestriction u (unitaryChart(ψ) 0)
  have hp := unitary_radialExponent_re u c (by intro x; change ‖(ψ _ : ℂ) * _ ^ (0 : ℂ)‖ = 1; simp)
  apply (not_le.mpr hw)
  apply AnalyticAt.meromorphicOrderAt_nonneg
  by_cases h : u.IsReal
  · let p := (realLocalEulerParameters u h c).exists.choose
    have he : infiniteLocalRadialExponent u c = p.1 := dite_eq_left h
    have hr := thetaArch_gamma_regular ha (he ▸ hp) (p := p.1) (he ▸ hne) (2 * p.2.val)
    have hF := thetaArch_factor_real ψ u h
    simpa only [hF, Nat.cast_mul, Nat.cast_ofNat, mul_div_cancel_left₀ _ (two_ne_zero : (2 : ℂ) ≠ 0)] using hr
  · let h' := InfinitePlace.not_isReal_iff_isComplex.mp h
    let p := (complexLocalEulerParameters u h' c).exists.choose
    have he : infiniteLocalRadialExponent u c = p.1 := dite_eq_right h
    have hr := thetaArch_gamma_regular ha (he ▸ hp) (p := p.1) (he ▸ hne) p.2.natAbs
    have hs := thetaArch_gamma_regular ha (he ▸ hp) (p := p.1) (he ▸ hne) (p.2.natAbs + 2)
    have hF := thetaArch_factor_complex ψ u h'
    have heq : (fun z ↦ infiniteLocalEulerFactor u (sLocalInfiniteRestriction u (unitaryChart(ψ) z))) =
        fun z ↦ (Complex.Gammaℝ (z + p.1 + (p.2.natAbs : ℂ) / 2) *
          Complex.Gammaℝ (z + p.1 + ((p.2.natAbs + 2 : ℕ) : ℂ) / 2)) / 2 := by
      funext z
      rw [hF, ← Complex.Gammaℝ_mul_Gammaℝ_add_one]
      change (_ * Complex.Gammaℝ (z + p.1 + (p.2.natAbs : ℂ) / 2 + 1)) / 2 = _
      congr 3
      push_cast
      ring
    rw [heq]
    exact (hr.mul hs).div analyticAt_const two_ne_zero

/-- All small circle integrals of a meromorphic germ give the same residue. -/
private theorem thetaResidue_circles {f : ℂ → ℂ} {a : ℂ} (hf : MeromorphicAt f a) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, CircleIntegrable f a r ∧
      complexResidue f a = circleIntegral f a r / (2 * (Real.pi : ℂ) * Complex.I) := by
  obtain ⟨R, hR, ha⟩ := Metric.nhdsWithin_basis_ball.eventually_iff.mp hf.eventually_analyticAt
  have hreg (z : ℂ) (h : dist z a ∈ Ioo 0 R) : AnalyticAt ℂ f z :=
    ha ⟨Metric.mem_ball.mpr h.2, mem_compl_singleton_iff.mpr (dist_pos.mp h.1)⟩
  have key (r t : ℝ) (hr : 0 < r) (hrt : r ≤ t) (ht : t < R) :
      circleIntegral f a t = circleIntegral f a r := by
    apply Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable hr hrt countable_empty
    · intro z hz
      exact (hreg z ⟨hr.trans_le (not_lt.mp (mt Metric.mem_ball.mpr hz.2)),
        (Metric.mem_closedBall.mp hz.1).trans_lt ht⟩).continuousAt.continuousWithinAt
    · intro z hz
      exact (hreg z ⟨hr.trans (not_le.mp (mt Metric.mem_closedBall.mpr hz.1.2)),
        (Metric.mem_ball.mp hz.1.1).trans ht⟩).differentiableAt
  filter_upwards [Ioo_mem_nhdsGT hR] with r hr
  refine ⟨ContinuousOn.circleIntegrable hr.1.le (fun z hz ↦ (hreg z
    ((Metric.mem_sphere.mp hz).symm ▸ hr)).continuousAt.continuousWithinAt), ?_⟩
  refine (tendsto_const_nhds.congr' ?_).limUnder_eq
  filter_upwards [Ioo_mem_nhdsGT hR] with t ht
  congr 1
  rcases le_total r t with h | h
  · exact (key r t hr.1 h ht.2).symm
  · exact key t r ht.1 h hr.2

/-- A germ identity for a difference of translated Mellin integrands is inherited
by their residues, including at a pole. -/
private theorem thetaResidue_sub {h f g : ℂ → ℂ} {a : ℂ} (c : ℂ)
    (hh : MeromorphicAt h a) (hf : MeromorphicAt f a) (hg : MeromorphicAt g a)
    (he : h =ᶠ[𝓝[≠] a] fun z ↦ f z - c * g z) :
    complexResidue h a = complexResidue f a - c * complexResidue g a := by
  obtain ⟨R, hR, hEq⟩ := Metric.nhdsWithin_basis_ball.eventually_iff.mp he
  obtain ⟨r, hh', hf', hg', hr⟩ := ((thetaResidue_circles hh).and ((thetaResidue_circles hf).and
    ((thetaResidue_circles hg).and (Ioo_mem_nhdsGT hR)))).exists
  have hc : circleIntegral h a r = circleIntegral (fun z ↦ f z - c * g z) a r := by
    apply circleIntegral.integral_congr hr.1.le
    intro z hz
    have hd := Metric.mem_sphere.mp hz
    exact hEq ⟨Metric.mem_ball.mpr (hd.trans_lt hr.2),
      mem_compl_singleton_iff.mpr (dist_pos.mp (hd.symm ▸ hr.1))⟩
  rw [hh'.2, hf'.2, hg'.2, hc, circleIntegral.integral_sub hf'.1 (show CircleIntegrable (fun z ↦ c * g z) a r from hg'.1.const_mul c),
    circleIntegral.integral_const_mul]
  ring

private def thetaPolePart (ψ : PontryaginDual Jₛ) (a : ℂ) (f : testSpace) (g : Jₛ) : ℂ :=
  star (ψ g : ℂ) * complexResidue (fun z ↦ (normReal(g) : ℂ) ^ (-z) *
    sLocalIdelicZFunction f (unitaryChart(ψ) z)) a

private theorem thetaPolePart_difference (ψ : PontryaginDual Jₛ) (a : ℂ) (f : testSpace)
    (b : (SAdeleRing F S)ˣ) (g : Jₛ) :
    let q : Jₛ := QuotientGroup.mk b
    thetaPolePart ψ a (f - schwartzBruhatUnitTranslate b f) g =
      thetaPolePart ψ a f g - thetaPolePart ψ a f (q⁻¹ * g) := by
  intro q
  let wt (x : Jₛ) (z : ℂ) := (normReal(x) : ℂ) ^ (-z)
  let Z (u : testSpace) (z : ℂ) := sLocalIdelicZFunction u (unitaryChart(ψ) z)
  have hpos (x : Jₛ) : 0 < normReal(x) := NNReal.coe_pos.mpr (Units.zero_lt _)
  have hm (u : testSpace) (x : Jₛ) : MeromorphicAt (fun z ↦ wt x z * Z u z) a :=
    ((differentiable_neg.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr (hpos x).ne'))).analyticAt a).meromorphicAt.mul
      (sLocalIdelicZFunction_meromorphic u ψ (mem_univ a)).meromorphicAt
  let D := f - schwartzBruhatUnitTranslate b f
  have hχ : (ψ q : ℂ) * star (ψ g : ℂ) = star (ψ (q⁻¹ * g) : ℂ) := by
    simp only [map_mul, map_inv, Circle.coe_mul, Circle.coe_inv_eq_conj, Complex.star_def, map_mul,
      RingHomCompTriple.comp_apply, RingHom.id_apply]
  have h := thetaResidue_sub (ψ q : ℂ) (hm D g) (hm f g) (hm f (q⁻¹ * g)) ?_
  · unfold thetaPolePart
    change star (ψ g : ℂ) * complexResidue (fun z ↦ wt g z * Z D z) a = _
    rw [h, mul_sub, ← mul_assoc, mul_comm (star (ψ g : ℂ)) (ψ q : ℂ), hχ]
  filter_upwards [(sLocalRhoFactor_meromorphic ψ a).eventually_analyticAt] with z hz
  have hr : 0 ≤ sLocalIdelicOrderBound (unitaryChart(ψ) z) := by
    change 0 ≤ min 0 (meromorphicOrderAt (fun t ↦ sLocalRhoFactor (twistₛ (unitaryChart(ψ) z) t)) 0)
    apply le_min le_rfl
    have he : (fun t ↦ sLocalRhoFactor (twistₛ (unitaryChart(ψ) z) t)) =
        (fun t ↦ sLocalRhoFactor (unitaryChart(ψ) t)) ∘ (· + z) :=
      funext fun t ↦ congrArg sLocalRhoFactor (excess_center _ _ _)
    rw [he, meromorphicOrderAt_comp_add_const_eq_meromorphicOrderAt, zero_add]
    exact hz.meromorphicOrderAt_nonneg
  let e := sLocalIdelicMellin_prev (F := F) (S := S)
  let c : {c : QuasiCharacter Jₛ // 0 ≤ sLocalIdelicOrderBound c} := ⟨unitaryChart(ψ) z, hr⟩
  have hsub : Z D z = Z f z - Z (schwartzBruhatUnitTranslate b f) z :=
    DFunLike.congr_fun (congrArg Subtype.val (e.map_sub _ _)) c
  have htr := sLocalIdelicMellin_prev_unitTranslate b f c
  change Z (schwartzBruhatUnitTranslate b f) z = ((ψ q : ℂ) * (normReal(q) : ℂ) ^ z) * Z f z at htr
  have hw : wt (q⁻¹ * g) z = wt g z * (normReal(q) : ℂ) ^ z := by
    dsimp only [wt]
    rw [map_mul, map_inv]
    simp only [Units.val_mul, Units.val_inv_eq_inv_val, NNReal.coe_mul, NNReal.coe_inv]
    rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (inv_nonneg.mpr (hpos q).le) (hpos g).le,
      Complex.ofReal_inv, Complex.inv_cpow_ofReal_nonneg (hpos q).le, Complex.cpow_neg, inv_inv, mul_comm]
  change wt g z * Z D z = _
  rw [hsub, htr, hw]
  ring

/-- On a bounded family the complete residue polynomial and its truncation
one degree below the leading term have uniform polynomial bounds. -/
private theorem thetaPolePart_polynomial_bounds (harch : archCount = 1) (u : InfinitePlace F)
    (ψ : PontryaginDual Jₛ) (B : Set testSpace) (hB : Bornology.IsVonNBounded ℂ B) :
    let r := unramifiedCount(ψ)
    let lam : ℂ := lambdaAt(ψ,u)
    ∃ A ≥ (0 : ℝ), ∀ f ∈ B, ∀ g : Jₛ,
      let L := -Real.log (normReal(g))
      ‖thetaPolePart ψ lam f g‖ ≤ A * (1 + |L|) ^ r ∧
      ‖thetaPolePart ψ lam f g - leadingTerm(ψ,f,g,r,lam)‖ ≤ A * (1 + |L|) ^ (r-1) := by
  classical
  intro r lam
  obtain ⟨_, _, _, H⟩ := sLocalZLaurentCoeff_pettisIntegral ψ
  let c (f : testSpace) (j : ℕ) := sLocalZLaurentCoeff f (unitaryChart(ψ) lam) (-(j : ℤ) - 1) / j.factorial
  have hb (j : ℕ) : ∃ b ≥ (0 : ℝ), ∀ f ∈ B, ‖c f j‖ ≤ b := by
    obtain ⟨C, hC, -⟩ := H lam (-(j : ℤ) - 1)
    let d := (j.factorial : ℂ)⁻¹ • C
    obtain ⟨M, hM⟩ := (NormedSpace.isVonNBounded_iff' ℂ).mp (hB.image d)
    refine ⟨max 0 M, le_max_left _ _, fun f hf ↦ ?_⟩
    have he : d f = c f j := by
      change _ * C f = _
      dsimp only [c]
      rw [hC, div_eq_inv_mul]
    rw [← he]
    exact (hM _ (mem_image_of_mem d hf)).trans (le_max_right _ _)
  choose b hb hdom using hb
  let A := ∑ j ∈ Finset.range (r+1), b j
  refine ⟨A, Finset.sum_nonneg (fun j _ ↦ hb j), fun f hf g ↦ ?_⟩
  intro L
  let phase := star (ψ g : ℂ) * (normReal(g) : ℂ) ^ (-lam)
  have hpos : 0 < normReal(g) := NNReal.coe_pos.mpr (Units.zero_lt _)
  have hphase : ‖phase‖ = 1 := by
    rw [norm_mul, norm_star, Circle.norm_coe, Complex.norm_cpow_eq_rpow_re_of_pos hpos]
    simp [lam]
  let t (j : ℕ) := c f j * (L : ℂ) ^ j
  have hpart : thetaPolePart ψ lam f g = phase * ∑ j ∈ Finset.range (r+1), t j := by
    rw [thetaPolePart, sLocalZLaurentCoeff_mellinResidue ψ f lam _ hpos, ← mul_assoc]
    apply congrArg (phase * ·)
    have hle := thetaMultiplicity_le harch ψ f lam
    let N := sLocalPolarMultiplicity f (unitaryChart(ψ) lam)
    trans ∑ j ∈ Finset.range N, t j
    · apply Finset.sum_congr rfl
      intro j _
      dsimp only [t, c, L]
      ring
    · apply Finset.sum_subset (Finset.range_mono hle)
      intro j _ hj
      rw [Finset.mem_range, not_lt] at hj
      dsimp only [t, c]
      rw [sLocalZLaurentCoeff_eq_zero_below_pole f _ _ (by change _ < -(N : ℤ); omega), zero_div, zero_mul]
  have hlead : leadingTerm(ψ,f,g,r,lam) = phase * t r := by
    change phase * _ / _ * _ = phase * (_ / _ * _)
    dsimp only [L]
    rw [Complex.ofReal_neg, show -((r : ℤ) + 1) = -(r : ℤ) - 1 by ring]
    ring
  have hsum (n k : ℕ) (hn : n ≤ r+1) (hk : n ≤ k+1) :
      ‖∑ j ∈ Finset.range n, t j‖ ≤ A * (1 + |L|) ^ k := by
    refine (norm_sum_le _ _).trans ?_
    have hW : 0 ≤ (1+|L|)^k := by positivity
    calc
      ∑ j ∈ Finset.range n, ‖t j‖ ≤ ∑ j ∈ Finset.range n, b j * (1 + |L|) ^ k := by
        apply Finset.sum_le_sum
        intro j hj
        dsimp only [t]
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
        apply mul_le_mul (hdom j f hf) _ (by positivity) (hb j)
        refine (pow_le_pow_left₀ (abs_nonneg L) (by linarith : |L| ≤ 1 + |L|) j).trans ?_
        apply pow_le_pow_right₀ (by linarith [abs_nonneg L])
        have hj' := Finset.mem_range.mp hj
        omega
      _ ≤ _ := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono hn) (fun j _ _ ↦ hb j)) hW
  rw [hpart, hlead, ← mul_sub]
  simp only [norm_mul phase, hphase, one_mul]
  refine ⟨hsum _ _ le_rfl le_rfl, ?_⟩
  rw [Finset.sum_range_succ, add_sub_cancel_right]
  exact hsum _ _ (by omega) (by omega)

/-- A uniformizer inserted in one finite component contracts the idele norm
and fixes its zero-coordinate hyperplane. -/
private theorem thetaUniformizer_step (ψ : PontryaginDual Jₛ) (v : S) :
    ∃ b : (SAdeleRing F S)ˣ, normReal((QuotientGroup.mk b : Jₛ)) < 1 ∧
      ∀ x : SAdeleRing F S, x.2 v = 0 → ((b⁻¹).val : SAdeleRing F S) * x = x := by
  classical
  obtain ⟨π, hπ, _⟩ := sLocalRhoFactor_poles_iff_finite ψ v
  let e := @Pi.mulSingle S (fun w : S ↦ (w.val.adicCompletion F)ˣ) _ (Classical.decEq _) v π
  let b : (SAdeleRing F S)ˣ := (ContinuousMulEquiv.prodUnits (InfiniteAdeleRing F) _).symm
    (1, ContinuousMulEquiv.piUnits.symm e)
  have hn := sLocalFiniteRestriction_norm v π
  change ((1 : PontryaginDual Jₛ) (QuotientGroup.mk b) : ℂ) *
    (normReal((QuotientGroup.mk b : Jₛ)) : ℂ) ^ (1 : ℂ) = (‖π.val‖ : ℂ) at hn
  simp only [PontryaginDual.one_apply, Circle.coe_one, one_mul, Complex.cpow_one,
    Complex.ofReal_inj] at hn
  refine ⟨b, ?_, fun x hx ↦ ?_⟩
  · rw [hn, hπ]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast HeightOneSpectrum.one_lt_absNorm v.val)
  · apply Prod.ext
    · change 1 * x.1 = x.1
      exact one_mul _
    · funext w
      change ((e w)⁻¹).val * x.2 w = x.2 w
      by_cases hw : w = v
      · subst w
        simp [hx]
      · have he := @Pi.mulSingle_eq_of_ne S (fun w : S ↦ (w.val.adicCompletion F)ˣ)
          _ (Classical.decEq _) v w hw π
        change e w = 1 at he
        rw [he]
        simp

private def thetaDifference (b : (SAdeleRing F S)ˣ) : testSpace →L[ℂ] testSpace :=
  ContinuousLinearMap.id ℂ _ -
    { toFun := schwartzBruhatUnitTranslate b
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := continuous_sAdeleSchwartz_unitTranslate.comp (continuous_const.prodMk continuous_id) }

/-- Translation of a test translates both theta and its full polar contribution
by the inverse idele class. -/
private theorem thetaRemainder_difference (ψ : PontryaginDual Jₛ) (a : ℂ)
    (b : (SAdeleRing F S)ˣ) (f : testSpace) (g : Jₛ) :
    let q : Jₛ := QuotientGroup.mk b
    let E (f : testSpace) (g : Jₛ) := thetaValue(ψ,f,g) - thetaPolePart ψ a f g
    E (thetaDifference b f) g = E f g - E f (q⁻¹ * g) := by
  intro q E
  have htranslate : thetaValue(ψ, schwartzBruhatUnitTranslate b f, g) =
      thetaValue(ψ, f, q⁻¹ * g) := by
    rw [sLocalHomogeneousAdelicTheta_apply (compactType(ψ)) (schwartzBruhatUnitTranslate b f) g,
      sLocalHomogeneousAdelicTheta_apply (compactType(ψ)) f (q⁻¹ * g)]
    refine integral_congr_ae (.of_forall fun h ↦ ?_)
    change _ * _ = _ * _
    exact congrArg (fun z : ℂ ↦ z * (compactType(ψ) h : ℂ))
      ((sLocalTheta_translate_onClasses b f (g * h.val)).trans
        (congrArg (sLocalAdelicThetaOnClasses F S f) (mul_assoc _ _ _).symm))
  change thetaValue(ψ, f - schwartzBruhatUnitTranslate b f, g) -
    thetaPolePart ψ a (f - schwartzBruhatUnitTranslate b f) g = _
  rw [map_sub, ContinuousMap.sub_apply, htranslate, thetaPolePart_difference]
  dsimp only [E, q]
  ring

private def thetaUnramifiedPlaces (ψ : PontryaginDual Jₛ) : Finset S :=
  @Finset.filter S (fun v : S ↦ ∀ u : (v.val.adicCompletionIntegers F)ˣ,
    sLocalFiniteRestriction v (unitaryChart(ψ) 0)
      (Units.map (v.val.adicCompletionIntegers F).subtype.toMonoidHom u) = 1)
    (Classical.decPred _) Finset.univ

private theorem thetaMultiplicity_zero_of_regular (ψ : PontryaginDual Jₛ) (f : testSpace) (a : ℂ)
    (h : 0 ≤ meromorphicOrderAt (fun z ↦ sLocalIdelicZFunction f (unitaryChart(ψ) z)) a) :
    sLocalPolarMultiplicity f (unitaryChart(ψ) a) = 0 := by
  apply (sLocalPolarMultiplicity_eq_zero_iff _ _).mpr
  have he : (fun t ↦ sLocalIdelicZFunction f (twistₛ (unitaryChart(ψ) a) t)) =
      (fun t ↦ sLocalIdelicZFunction f (unitaryChart(ψ) t)) ∘ (· + a) :=
    funext fun t ↦ congrArg (sLocalIdelicZFunction f) (excess_center _ _ _)
  rwa [he, meromorphicOrderAt_comp_add_const_eq_meromorphicOrderAt, zero_add]

/-- Vanishing on the unramified finite coordinate hyperplanes removes all the
finite poles after projection to the character. -/
private theorem thetaResidue_zero_on_hyperplanes (harch : archCount = 1)
    (u : InfinitePlace F) (ψ : PontryaginDual Jₛ) (f : testSpace)
    (hzero : ∀ v ∈ thetaUnramifiedPlaces ψ, ∀ x : SAdeleRing F S, x.2 v = 0 →
      f (Multiplicative.ofAdd x) = 0)
    (a : ℂ) (ha : -(1/2 : ℝ) < a.re) (hne : a ≠ lambdaAt(ψ,u)) (j : ℕ) :
    sLocalZLaurentCoeff f (unitaryChart(ψ) a) (-(j : ℤ) - 1) = 0 := by
  classical
  let T := (thetaUnramifiedPlaces ψ).map ⟨Subtype.val, Subtype.val_injective⟩
  have hT (v : S) : v.val ∈ T ↔ v ∈ thetaUnramifiedPlaces ψ := by simp [T]
  have hTS : T ⊆ S := by
    intro v hv
    obtain ⟨w, _, rfl⟩ := Finset.mem_map.mp hv
    exact w.property
  have hm : f ∈ sAdeleFiniteZeroSchwartz S T := by
    rw [sAdeleFiniteZeroSchwartz, Submodule.mem_iInf]
    intro x
    obtain ⟨v, hv, hx⟩ := x.property
    exact hzero v ((hT v).mp hv) x.val hx
  let K := (sLocalHomogeneousAdelicTheta F S (compactType(ψ))).ker
  have hq : K.mkQ f ∈ (sAdeleFiniteZeroSchwartz S T).map K.mkQ := Submodule.mem_map_of_mem hm
  have hrange := sLocalPrincipalValue_homogeneousTheta_range_unramified ψ T hTS
    (fun v ↦ (hT v).trans <| by simp [thetaUnramifiedPlaces])
  rw [← hrange] at hq
  obtain ⟨y, hy⟩ := hq
  induction y using Submodule.Quotient.induction_on with
  | _ g =>
    let P := sAdelePrincipalValue F (Finset.Subset.refl S)
    have he : K.mkQ (P g) = K.mkQ f := hy
    have hker := (Submodule.Quotient.eq K).mp he
    obtain ⟨_, _, _, HC⟩ := sLocalZLaurentCoeff_pettisIntegral ψ
    obtain ⟨C, hC, hKC, -⟩ := HC a (-(j : ℤ) - 1)
    have hh : C (P g) = C f := sub_eq_zero.mp ((C.map_sub _ _).symm.trans (hKC hker))
    have hb := sLocalIdelicZFunction_principalValue_pole_bound g ψ a
    rw [thetaArch_regular_off_center harch u ψ a ha hne] at hb
    have h0 := thetaMultiplicity_zero_of_regular ψ (P g) a (by simpa only [Nat.cast_zero, neg_zero,
      WithTop.coe_zero] using hb)
    rw [← hC, ← hh, hC]
    exact sLocalZLaurentCoeff_eq_zero_below_pole _ _ _ (by rw [h0]; omega)

/-- For tests vanishing on the finite hyperplanes, the full residue at the
one possible archimedean pole accounts for the contour expansion. -/
private theorem thetaRemainder_on_hyperplanes (harch : archCount = 1)
    (u : InfinitePlace F) (ψ : PontryaginDual Jₛ) (B : Set testSpace)
    (hB : Bornology.IsVonNBounded ℂ B)
    (hzero : ∀ f ∈ B, ∀ v ∈ thetaUnramifiedPlaces ψ, ∀ x : SAdeleRing F S, x.2 v = 0 →
      f (Multiplicative.ofAdd x) = 0) :
    ∃ C ≥ (0 : ℝ), ∀ f ∈ B, ∀ g : Jₛ, normReal(g) ≤ 1 →
      ‖thetaValue(ψ,f,g) - thetaPolePart ψ (lambdaAt(ψ,u)) f g‖ ≤ C * normReal(g) ^ (1/4 : ℝ) := by
  classical
  let lam : ℂ := lambdaAt(ψ,u)
  let o (a : ℂ) := meromorphicOrderAt (fun z ↦ sLocalRhoFactor (unitaryChart(ψ) z)) a
  obtain ⟨_, _, _, T, P, L, _, _, _, hbot, htop, _, _, _, hP, hL, _, _, hbound⟩ :=
    sLocalHomogeneousAdelicTheta_asymptotic_strongDual ψ (1/4) (by norm_num)
  have hlim (f : testSpace) (hf : f ∈ B) (g : Jₛ) : L g f = thetaPolePart ψ lam f g := by
    have ht := (hL {g} isCompact_singleton).tendsto_at (mem_singleton g)
    apply tendsto_nhds_unique (((ContinuousLinearMap.applyₗ ℂ (RingHom.id ℂ) f).continuous.tendsto (L g)).comp ht)
    apply tendsto_const_nhds.congr'
    filter_upwards [(hbot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)).eventually
      (eventually_lt_atBot lam.im), (htop.comp tendsto_natCast_atTop_atTop).eventually (eventually_gt_atTop lam.im)]
      with n hlo hhi
    let Q := finite_sLocalThetaExpansionPoles ψ (1/4) (T (-(n : ℤ))) (T n)
    change thetaPolePart ψ lam f g = P n g f
    rw [hP, thetaPolePart]
    congr 1
    rw [sLocalZLaurentCoeff_mellinResidue _ _ _ _ (NNReal.coe_pos.mpr (Units.zero_lt _))]
    let M (a : ℂ) := (-(o a).untop₀).toNat
    let N (a : ℂ) := sLocalPolarMultiplicity f (unitaryChart(ψ) a)
    let term (a : ℂ) (j : ℕ) := sLocalZLaurentCoeff f (unitaryChart(ψ) a) (-(j : ℤ) - 1) *
      ((-Real.log (normReal(g)) : ℝ) : ℂ) ^ j / j.factorial
    change (normReal(g) : ℂ) ^ (-lam) * ∑ j ∈ Finset.range (N lam), term lam j =
      ∑ a ∈ Q.toFinset, ((normReal(g) : ℂ) ^ (-a) * ∑ j ∈ Finset.range (M a), term a j)
    have haway (a : ℂ) (ha : a ∈ Q.toFinset) (hne : a ≠ lam) : ∀ j, term a j = 0 := by
      intro j
      have hre := (Q.mem_toFinset.mp ha).1.1
      dsimp only [term]
      rw [thetaResidue_zero_on_hyperplanes harch u ψ f (hzero f hf) a (by linarith) hne j,
        zero_mul, zero_div]
    rw [Finset.sum_eq_single lam (fun a ha hne ↦ by
      rw [Finset.sum_eq_zero fun j _ ↦ haway a ha hne j, mul_zero]) (fun hn ↦ ?_)]
    · by_cases hp : o lam < 0
      · have hle : N lam ≤ M lam := (isGreatest_sLocalPolarMultiplicity ψ lam hp).2 (mem_range_self f)
        congr 1
        apply Finset.sum_subset (Finset.range_mono hle)
        intro j _ hj
        rw [Finset.mem_range, not_lt] at hj
        dsimp only [term]
        rw [sLocalZLaurentCoeff_eq_zero_below_pole f _ _ (by change _ < -(N lam : ℤ); omega),
          zero_mul, zero_div]
      · have hN := thetaMultiplicity_zero_of_regular ψ f lam ((le_min le_rfl (le_of_not_gt hp)).trans
          (sLocalIdelicZFunction_poles f ψ lam))
        have hM : M lam = 0 := by
          dsimp only [M]
          cases ho : o lam with
          | top => rfl
          | coe k =>
            have hk : 0 ≤ k := by exact_mod_cast (show 0 ≤ (k : WithTop ℤ) by rw [← ho]; exact le_of_not_gt hp)
            simp [hk]
        simp [N, hN, hM]
    · have hre : lam.re = 0 := by simp [lam]
      have hp : ¬ o lam < 0 := fun h ↦ hn (Q.mem_toFinset.mpr
        ⟨by rw [hre]; norm_num, ⟨hlo, hhi⟩, h⟩)
      apply mul_eq_zero_of_right
      apply Finset.sum_eq_zero
      intro j hj
      dsimp only [term]
      have hN := thetaMultiplicity_zero_of_regular ψ f lam ((le_min le_rfl (le_of_not_gt hp)).trans
        (sLocalIdelicZFunction_poles f ψ lam))
      rw [sLocalZLaurentCoeff_eq_zero_below_pole f _ _ (by rw [hN]; omega), zero_mul, zero_div]
  obtain ⟨_, C, hC, h⟩ := hbound B hB
  refine ⟨C, hC, fun f hf g hg ↦ ?_⟩
  rw [← hlim f hf g]
  exact ((h g hg).1 f hf).trans (h g hg).2

/-- Restore the selected finite hyperplanes by telescoping in one uniformizer
at a time, stopping when the idele norm reaches one. -/
private theorem thetaRemainder_restore (harch : archCount = 1) (u : InfinitePlace F)
    (ψ : PontryaginDual Jₛ) (D : Finset S) (B : Set testSpace)
    (hB : Bornology.IsVonNBounded ℂ B)
    (hzero : ∀ f ∈ B, ∀ v ∈ thetaUnramifiedPlaces ψ, v ∉ D → ∀ x : SAdeleRing F S,
      x.2 v = 0 → f (Multiplicative.ofAdd x) = 0) :
    ∃ C ≥ (0 : ℝ), ∀ f ∈ B, ∀ g : Jₛ, 0 ≤ -Real.log (normReal(g)) →
      ‖thetaValue(ψ,f,g) - thetaPolePart ψ (lambdaAt(ψ,u)) f g‖ ≤
        C * thetaRemainderWeight D.card (-Real.log (normReal(g))) := by
  classical
  let l (g : Jₛ) := -Real.log (normReal(g))
  let lam : ℂ := lambdaAt(ψ,u)
  let E (f : testSpace) (g : Jₛ) := thetaValue(ψ,f,g) - thetaPolePart ψ lam f g
  have hpos (g : Jₛ) : 0 < normReal(g) := NNReal.coe_pos.mpr (Units.zero_lt _)
  induction D using Finset.induction_on generalizing B with
  | empty =>
    obtain ⟨C, hC, hh⟩ := thetaRemainder_on_hyperplanes harch u ψ B hB
      (fun f hf v hv ↦ hzero f hf v hv (Finset.notMem_empty v))
    refine ⟨C, hC, fun f hf g hg ↦ ?_⟩
    have hle : normReal(g) ≤ 1 := (Real.log_nonpos_iff (hpos g).le).mp (by linarith)
    have h := hh f hf g hle
    simpa only [Finset.card_empty, thetaRemainderWeight, ite_true, neg_neg,
      Real.rpow_def_of_pos (hpos g), one_div, div_eq_mul_inv, one_mul] using h
  | @insert v D hv ih =>
    obtain ⟨b, hb, hfix⟩ := thetaUniformizer_step ψ v
    let q : Jₛ := QuotientGroup.mk b
    let d := -Real.log (normReal(q))
    have hd : 0 < d := neg_pos.mpr (Real.log_neg (hpos _) hb)
    have hstep (g : Jₛ) : l (q⁻¹ * g) = l g - d := by
      dsimp only [l, d]
      rw [map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val, NNReal.coe_mul, NNReal.coe_inv,
        Real.log_mul (inv_ne_zero (hpos _).ne') (hpos _).ne', Real.log_inv]
      ring
    let δ := thetaDifference b
    obtain ⟨C, hC, hdiff⟩ := ih (δ '' B) (hB.image δ) (by
      rintro _ ⟨f, hf, rfl⟩ w hw hwD x hx
      change f (Multiplicative.ofAdd x) - f (Multiplicative.ofAdd (b⁻¹.val * x)) = 0
      by_cases he : w = v
      · subst w
        rw [hfix x hx, sub_self]
      · have hvan := hzero f hf w hw (Finset.mem_insert.not.mpr (not_or.mpr ⟨he, hwD⟩))
        rw [hvan x hx, hvan _ (show (b⁻¹.val * x).2 w = 0 by change _ * x.2 w = 0; rw [hx, mul_zero]), sub_self])
    obtain ⟨A, hA, hpoly⟩ := thetaPolePart_polynomial_bounds harch u ψ B hB
    obtain ⟨H, hH, htheta⟩ := sLocalHomogeneousAdelicTheta_decay_bounded_threshold_one F S B hB 0
    let r := unramifiedCount(ψ)
    let A' := H + A * (1+d)^r
    have hA' : 0 ≤ A' := by dsimp [A']; positivity
    obtain ⟨K, hK, hrec⟩ := thetaRemainder_step l q⁻¹ hd hstep D.card hC hA'
    refine ⟨K, hK.le, fun f hf g hg ↦ ?_⟩
    rw [Finset.card_insert_of_notMem hv]
    apply hrec (E f) _ _ g hg
    · intro x hx
      have hx' : 1 ≤ normReal(x) := (Real.log_nonneg_iff (hpos x)).mp (by linarith [hx.2])
      obtain ⟨y, hy⟩ := QuotientGroup.mk_surjective x
      have hy' : 1 ≤ ((sIdeleNorm F S y).val : ℝ) := by rwa [← sIdeleQuotientNorm_mk, hy]
      have hθ : ‖thetaValue(ψ,f,x)‖ ≤ H := by
        simpa only [hy, pow_zero, inv_one, mul_one] using htheta (compactType(ψ)) f hf y hy'
      have hnorm := (hpoly f hf x).1
      change ‖thetaPolePart ψ lam f x‖ ≤ A * (1 + |l x|)^r at hnorm
      have hxl : 1 + |l x| ≤ 1+d := by rw [abs_of_nonpos hx.2]; linarith [hx.1]
      exact (norm_sub_le _ _).trans (add_le_add hθ (hnorm.trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hxl r) hA)))
    · intro x hx
      change ‖E f x - E f (q⁻¹ * x)‖ ≤ _
      rw [← thetaRemainder_difference ψ lam b f x]
      exact hdiff (δ f) (mem_image_of_mem δ hf) x hx

/-- Paper: Corollary 8.1.3.3, p. 412. For r positive the leading term is the top
Laurent coefficient times the character and norm phases and L^r/r!. The remainder is
bounded by a constant times (1+L)^(r−1), uniformly on each bounded family of tests. -/
theorem sLocalHomogeneousAdelicTheta_asymptotic_log (harch : archCount = 1)
    (u : InfinitePlace F) (ψ : PontryaginDual Jₛ) (B : Set testSpace)
    (hB : Bornology.IsVonNBounded ℂ B) :
    let r := unramifiedCount(ψ)
    let lam : ℂ := lambdaAt(ψ, u)
    0 < r → ∃ C > (0 : ℝ), ∀ᶠ g in comap (fun g : Jₛ ↦ normReal(g)) (𝓝[>] 0),
      ∀ f ∈ B, ‖thetaValue(ψ, f, g) - leadingTerm(ψ, f, g, r, lam)‖ ≤
        C * (1 - Real.log (normReal(g))) ^ (r - 1) := by
  classical
  intro r lam hr
  obtain ⟨C, hC, hsmall⟩ := thetaRemainder_restore harch u ψ (thetaUnramifiedPlaces ψ)
    B hB (fun _ _ _ hv hn ↦ (hn hv).elim)
  obtain ⟨A, hA, hpoly⟩ := thetaPolePart_polynomial_bounds harch u ψ B hB
  refine ⟨C + A + 1, by positivity, ?_⟩
  have hnear : ∀ᶠ g in comap (fun g : Jₛ ↦ normReal(g)) (𝓝[>] 0), normReal(g) < 1 :=
    tendsto_comap.eventually (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one))
  filter_upwards [hnear] with g hg f hf
  have hL : 0 ≤ -Real.log (normReal(g)) := neg_nonneg.mpr (Real.log_nonpos (by positivity) hg.le)
  have he := hsmall f hf g hL
  change _ ≤ C * thetaRemainderWeight r _ at he
  simp only [thetaRemainderWeight, ite_eq_right hr.ne', ← sub_eq_add_neg] at he
  have hp := (hpoly f hf g).2
  rw [abs_of_nonneg hL, ← sub_eq_add_neg] at hp
  have ht := (norm_sub_le_norm_sub_add_norm_sub (thetaValue(ψ,f,g))
    (thetaPolePart ψ lam f g) (leadingTerm(ψ,f,g,r,lam))).trans (add_le_add he hp)
  rw [← add_mul] at ht
  have hw : 0 ≤ (1 - Real.log (normReal(g)))^(r-1) := pow_nonneg (by linarith) _
  exact ht.trans (mul_le_mul_of_nonneg_right (by linarith) hw)

/-- In the strip to the right of minus one half, a single archimedean place and no
unramified finite place give at most one pole. When present it is simple. -/
private theorem ramifiedChart_strip_pole (harch : archCount = 1)
    (u : InfinitePlace F) (ψ : PontryaginDual Jₛ) (hr : unramifiedCount(ψ) = 0)
    {a : ℂ} (ha : -(1/2 : ℝ) < a.re)
    (hp : meromorphicOrderAt (fun z ↦ sLocalRhoFactor (unitaryChart(ψ) z)) a < 0) :
    a = lambdaAt(ψ, u) ∧
      meromorphicOrderAt (fun z ↦ sLocalRhoFactor (unitaryChart(ψ) z)) a = -1 := by
  classical
  let c := sLocalInfiniteRestriction u (unitaryChart(ψ) 0)
  have hc : (infiniteLocalRadialExponent u c).re = 0 := unitary_radialExponent_re u c (by
    intro x
    change ‖(ψ _ : ℂ) * _ ^ (0 : ℂ)‖ = 1
    simp)
  have hnone := Finset.filter_eq_empty_iff.mp (Finset.card_eq_zero.mp hr)
  have hu (w : InfinitePlace F) : w = u := (Fintype.card_le_one_iff_subsingleton.mp harch.le).elim _ _
  constructor
  · rcases (sLocalRhoFactor_poles_iff ψ a).mp hp with
      ⟨w, hw, n, e⟩ | ⟨w, hw, n, e⟩ | ⟨v, _, t, _, hval, _⟩
    · have heq := hu w
      subst w
      let p := (realLocalEulerParameters u hw c).exists.choose
      have hrp : infiniteLocalRadialExponent u c = p.1 := dite_eq_left hw
      change a = -p.1 - ((2 * n + p.2.val : ℕ) : ℂ) at e
      rw [hrp] at hc
      have he := congrArg Complex.re e
      simp only [Complex.sub_re, Complex.neg_re, hc, neg_zero, Complex.natCast_re, zero_sub] at he
      have hn : (2 * n + p.2.val : ℕ) = 0 := by
        by_contra! h
        have : (1 : ℝ) ≤ (2 * n + p.2.val : ℕ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
        linarith
      rw [e, hn]
      change -p.1 - ((0 : ℕ) : ℂ) = -((infiniteLocalRadialExponent u c).im : ℂ) * Complex.I
      rw [hrp]
      apply Complex.ext <;> simp [hc]
    · have heq := hu w
      subst w
      let p := (complexLocalEulerParameters u hw c).exists.choose
      have hrp : infiniteLocalRadialExponent u c = p.1 := dite_eq_right (InfinitePlace.not_isReal_iff_isComplex.mpr hw)
      change a = -p.1 - (p.2.natAbs : ℂ) / 2 - n at e
      rw [hrp] at hc
      have he := congrArg Complex.re e
      simp only [Complex.sub_re, Complex.neg_re, hc, neg_zero, Complex.div_ofNat_re,
        Complex.natCast_re] at he
      have hz : p.2.natAbs + 2 * n = 0 := by
        by_contra! h
        have : (1 : ℝ) ≤ (p.2.natAbs + 2 * n : ℕ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
        push_cast at this
        linarith
      have hk : p.2.natAbs = 0 := by omega
      have hn : n = 0 := by omega
      rw [e, hk, hn]
      change _ = -((infiniteLocalRadialExponent u c).im : ℂ) * Complex.I
      rw [hrp]
      apply Complex.ext <;> simp [hc]
    · exfalso
      apply hnone (Finset.mem_univ v)
      intro x
      let y := Units.map (v.val.adicCompletionIntegers F).subtype.toMonoidHom x
      have hy : ‖y.val‖ = 1 := Valued.toNormedField.norm_eq_one_iff.mpr
        ((HeightOneSpectrum.adicCompletionIntegers.mem_units_iff_valued_eq_one
          (a := y)).mp ⟨x.val.prop, x.inv.prop⟩)
      rw [hval y, hy, Complex.ofReal_one, Complex.one_cpow]
  · have h := sLocalRhoFactor_orderAt_pole ψ a hp
    have hfin : (Finset.univ.filter (fun v : S ↦ meromorphicOrderAt (fun z ↦
        finiteLocalTateFactor v.val (sLocalFiniteRestriction v (unitaryChart(ψ) z))) a < 0)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro v hv hpv
      obtain ⟨_, _, h⟩ := sLocalRhoFactor_poles_iff_finite ψ v
      exact hnone hv (((h a).2.1.mp hpv).1)
    rw [hfin, Nat.add_zero] at h
    let V := Finset.univ.filter (fun w : InfinitePlace F ↦ meromorphicOrderAt (fun z ↦
      infiniteLocalTateFactor w (sLocalInfiniteRestriction w (unitaryChart(ψ) z))) a < 0)
    have hle : V.card ≤ 1 := (Finset.card_le_univ V).trans harch.le
    have hn : V.card ≠ 0 := by
      intro h0
      change _ = ((-(V.card : ℤ) : ℤ) : WithTop ℤ) at h
      rw [h0] at h
      simp [h] at hp
    have h1 : V.card = 1 := by omega
    change _ = ((-(V.card : ℤ) : ℤ) : WithTop ℤ) at h
    rw [h1] at h
    exact h

/-- Paper: Corollary 8.1.3.3, p. 412. With no unramified finite places the leading
residue has a remainder of order |g|^b for each 0 < b < 1/2, uniformly on bounded tests. -/
theorem sLocalHomogeneousAdelicTheta_asymptotic_power (harch : archCount = 1)
    (u : InfinitePlace F) (ψ : PontryaginDual Jₛ) (B : Set testSpace)
    (hB : Bornology.IsVonNBounded ℂ B) (b : ℝ) (hb : b ∈ Ioo (0 : ℝ) (1/2)) :
    let lam : ℂ := lambdaAt(ψ, u)
    unramifiedCount(ψ) = 0 → ∃ C > (0 : ℝ), ∀ᶠ g in comap (fun g : Jₛ ↦ normReal(g)) (𝓝[>] 0),
      ∀ f ∈ B, ‖thetaValue(ψ, f, g) - leadingTerm(ψ, f, g, 0, lam)‖ ≤ C * normReal(g) ^ b := by
  classical
  intro lam hr
  let o (a : ℂ) := meromorphicOrderAt (fun z ↦ sLocalRhoFactor (unitaryChart(ψ) z)) a
  have onePole (a : ℂ) (ha : a.re ∈ Icc (-b) 0) (hp : o a < 0) : a = lam ∧ o a = -1 :=
    ramifiedChart_strip_pole harch u ψ hr (by linarith [hb.2, ha.1]) hp
  obtain ⟨B', hb', _, T, P, L, _, _, _, hbot, htop, _, _, _, hP, hL, _, _, hbound⟩ :=
    sLocalHomogeneousAdelicTheta_asymptotic_strongDual ψ b hb.1
  have hlim (g : Jₛ) (f : testSpace) : L g f = leadingTerm(ψ, f, g, 0, lam) := by
    have ht := (hL {g} isCompact_singleton).tendsto_at (mem_singleton g)
    have hf := (ContinuousLinearMap.applyₗ ℂ (RingHom.id ℂ) f).continuous.tendsto (L g)
    have hpoint := hf.comp ht
    apply tendsto_nhds_unique hpoint
    apply tendsto_const_nhds.congr'
    have hlo := (hbot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)).eventually
      (eventually_lt_atBot lam.im)
    have hhi := (htop.comp tendsto_natCast_atTop_atTop).eventually (eventually_gt_atTop lam.im)
    filter_upwards [hlo, hhi] with n hn hn'
    let Q := finite_sLocalThetaExpansionPoles ψ b (T (-(n : ℤ))) (T n)
    change _ = P n g f
    rw [hP]
    by_cases hp : o lam < 0
    · have hlre : lam.re = 0 := by simp [lam]
      have hQ : Q.toFinset = {lam} := by
        ext a
        rw [Q.mem_toFinset, Finset.mem_singleton]
        exact ⟨fun h ↦ (onePole a h.1 h.2.2).1, fun h ↦ h ▸
          ⟨by rw [hlre]; exact ⟨neg_nonpos.mpr hb.1.le, le_rfl⟩, ⟨hn, hn'⟩, hp⟩⟩
      have hord := (onePole lam (by rw [hlre]; exact ⟨neg_nonpos.mpr hb.1.le, le_rfl⟩) hp).2
      change _ = star (ψ g : ℂ) * ∑ a ∈ Q.toFinset, _
      rw [hQ, Finset.sum_singleton]
      change _ = _ * (_ * ∑ j ∈ Finset.range (-(o lam).untop₀).toNat, _)
      rw [hord, show (-(-1 : WithTop ℤ).untop₀).toNat = 1 from rfl]
      simp [mul_assoc]
    · have hQ : Q.toFinset = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro a ha
        obtain ⟨hreal, _, ho⟩ := Q.mem_toFinset.mp ha
        exact hp ((onePole a hreal ho).1 ▸ ho)
      have hzero : sLocalPolarMultiplicity f (unitaryChart(ψ) lam) = 0 := by
        apply (sLocalPolarMultiplicity_eq_zero_iff _ _).mpr
        have he : (fun z ↦ sLocalIdelicZFunction f (twistₛ (unitaryChart(ψ) lam) z)) =
            (fun z ↦ sLocalIdelicZFunction f (unitaryChart(ψ) z)) ∘ (· + lam) := by
          funext z
          simp only [Function.comp_apply, excess_center]
        rw [he, meromorphicOrderAt_comp_add_const_eq_meromorphicOrderAt, zero_add]
        exact (le_min le_rfl (le_of_not_gt hp)).trans (sLocalIdelicZFunction_poles f ψ lam)
      have hc := sLocalZLaurentCoeff_eq_zero_below_pole f (unitaryChart(ψ) lam) (-1) (by rw [hzero]; decide)
      change _ = star (ψ g : ℂ) * ∑ a ∈ Q.toFinset, _
      simp [hQ, hc]
  obtain ⟨_, C, hC, hbnd⟩ := hbound B hB
  refine ⟨C + 1, by positivity, ?_⟩
  have hsmall : ∀ᶠ g in comap (fun g : Jₛ ↦ normReal(g)) (𝓝[>] 0), normReal(g) < 1 :=
    tendsto_comap.eventually (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one))
  filter_upwards [hsmall] with g hg
  intro f hf
  obtain ⟨h, h'⟩ := hbnd g (le_of_lt hg)
  rw [← hlim]
  exact ((h f hf).trans h').trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

section RationalGaussianBound

variable (T : Finset RatPrimes)

local notation "AQ" => SAdeleRing ℚ T
local notation "UQ" => ((T : Set RatPrimes).integer ℚ)ˣ
local notation "normQ(" g ")" => (((sIdeleNorm ℚ T g).val : ℝ≥0) : ℝ)
local notation "qQ(" v ")" => ((v : T).val.asIdeal.absNorm : ℝ)

/-- The Gaussian on the unique real completion extends by the integer indicator at
each selected finite place. -/
private theorem ratGaussian_integer_test :
    ∃ f : SchwartzBruhat (Multiplicative AQ), ∀ x : AQ,
      f (Multiplicative.ofAdd x) = open Classical in
        if ∀ v : T, x.2 v ∈ v.val.adicCompletionIntegers ℚ then
          (Real.exp (-Real.pi * ‖x.1 Rat.infinitePlace‖ ^ 2) : ℂ) else 0 := by
  classical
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
  obtain ⟨b, hb⟩ := exists_gaussian_schwartz (E := ℝ) Real.pi Real.pi_pos
  obtain ⟨A, hA⟩ := realSchwartzBruhat_equiv
  let f : SchwartzBruhat (Multiplicative (SAdeleRing ℚ ∅)) :=
    ⟨(A b).val ∘ E, schwartzBruhat_mem_comp_equiv E (A b).property⟩
  refine ⟨sAdeleSchwartzTransition ℚ (Finset.empty_subset T) f, fun x ↦ ?_⟩
  rw [sAdeleSchwartzTransition_apply]
  simp only [Finset.notMem_empty, not_false_eq_true, true_implies]
  split_ifs
  · change A b (Multiplicative.ofAdd (j (x.1 w))) = _
    rw [hA, hb, j.isometry.norm_map_of_map_zero (map_zero
      (InfinitePlace.Completion.ringEquivRealOfIsReal Rat.isReal_infinitePlace))]
  · rfl

/-- Rational S-units realize every vector of finite orders, since the ordinary
integer ring has trivial Picard group. -/
private theorem ratGaussian_orders_surjective : Surjective (sUnitOrders ℚ T T) := by
  classical
  have h := picard_localization_exact_orders ℚ ∅ T (Finset.empty_subset T)
  obtain ⟨j, hj, -⟩ := h
  have hp : Subsingleton (CommRing.Pic (((∅ : Finset RatPrimes) : Set RatPrimes).integer ℚ)) := by
    rw [Finset.coe_empty, integer_empty]
    let e := (Algebra.botEquivOfInjective (IsFractionRing.injective (𝓞 ℚ) ℚ)).toRingEquiv.trans
      Rat.ringOfIntegersEquiv
    let : IsPrincipalIdealRing (⊥ : Subalgebra (𝓞 ℚ) ℚ) :=
      IsPrincipalIdealRing.of_surjective e.symm.toRingHom e.symm.surjective
    infer_instance
  have hs : Surjective (sUnitOrders ℚ T (T \ ∅)) := fun n ↦
    (QuotientGroup.eq_one_iff n).mp (hj (Subsingleton.elim (j (QuotientGroup.mk n)) (j 1)))
  exact (congrArg (fun A : Finset RatPrimes ↦ Surjective (sUnitOrders ℚ T A))
    (show T \ ∅ = T by ext v; simp)).mp hs

/-- After multiplying by a rational S-unit the finite norms of an idele can be
prescribed as inverse powers of the residue cardinalities. -/
private theorem ratGaussian_grid (g : AQˣ) (n : T → ℕ) :
    ∃ u : UQ, ∀ v : T, ‖(sUnitEmbedding ℚ T u * g).val.2 v‖ = qQ(v) ^ (-(n v : ℤ)) := by
  let ev (v : T) : AQ →+* v.val.adicCompletion ℚ := (Pi.evalRingHom _ v).comp (RingHom.snd _ _)
  have hg (v : T) : g.val.2 v ≠ 0 := (g.isUnit.map (ev v)).ne_zero
  obtain ⟨u, hu⟩ := ratGaussian_orders_surjective T
    (fun v ↦ Multiplicative.ofAdd (WithZero.log (Valued.v (g.val.2 v)) + (n v : ℤ)))
  let a := Set.unitEquivUnitsInteger (T : Set RatPrimes) ℚ u
  refine ⟨a, fun v ↦ ?_⟩
  have hurd := congrArg Multiplicative.toAdd (congrFun hu v)
  rw [sUnitOrders_apply] at hurd
  let y := sUnitEmbedding ℚ T a * g
  have hy : y.val.2 v ≠ 0 := (y.isUnit.map (ev v)).ne_zero
  have hval : WithZero.log (Valued.v (y.val.2 v)) = -(n v : ℤ) := by
    change WithZero.log (Valued.v ((algebraMap ℚ (v.val.adicCompletion ℚ) (u.val : ℚ)) * g.val.2 v)) = _
    have hv : Valued.v (algebraMap ℚ (v.val.adicCompletion ℚ) (u.val : ℚ)) =
        v.val.valuation ℚ (u.val : ℚ) := HeightOneSpectrum.valuedAdicCompletion_eq_valuation' _ _
    rw [map_mul, hv,
      WithZero.log_mul ((v.val.valuation ℚ).ne_zero_iff.mpr u.val.ne_zero)
        (Valued.v.ne_zero_iff.mpr (hg v))]
    change -WithZero.log (v.val.valuation ℚ (u.val : ℚ)) = _ + _ at hurd
    omega
  change ‖y.val.2 v‖ = _
  rw [FinitePlace.norm_def, WithZeroMulInt.toNNReal_neg_apply _ (Valued.v.ne_zero_iff.mpr hy)]
  simp [hval]

/-- A box of rational S-units lies in the finite integer cutoffs and in the archimedean
unit ball. Each of their Gaussian values is at least exp(-π). -/
private theorem ratGaussian_theta_lower
    (f : SchwartzBruhat (Multiplicative AQ))
    (hf : ∀ x : AQ, f (Multiplicative.ofAdd x) = open Classical in
      if ∀ v : T, x.2 v ∈ v.val.adicCompletionIntegers ℚ then
        (Real.exp (-Real.pi * ‖x.1 Rat.infinitePlace‖ ^ 2) : ℂ) else 0) :
    ∃ C > (0 : ℝ), ∀ g : AQˣ, normQ(g) < 1 →
      C * (-Real.log normQ(g)) ^ T.card ≤ (sLocalAdelicTheta ℚ T f g).re := by
  classical
  let D : ℝ := 1 + ∑ v : T, Real.log qQ(v)
  have hq (v : T) : 1 < qQ(v) := by exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v.val
  have hsum : 0 ≤ ∑ v : T, Real.log qQ(v) := Finset.sum_nonneg fun v _ ↦ (Real.log_pos (hq v)).le
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨Real.exp (-Real.pi) / D ^ T.card, by positivity, fun g hg ↦ ?_⟩
  let L := -Real.log normQ(g)
  have hg0 : 0 < normQ(g) := NNReal.coe_pos.mpr (Units.zero_lt _)
  have hL : 0 ≤ L := neg_nonneg.mpr (Real.log_nonpos hg0.le hg.le)
  let N := ⌊L / D⌋₊ + 1
  let I := T → Fin N
  choose a ha using fun n : I ↦ ratGaussian_grid T g (fun v ↦ (n v).val)
  have hinj : Injective a := by
    intro n k he
    funext v
    apply Fin.ext
    have hz := (ha n v).symm.trans (he ▸ ha k v)
    have he' := (zpow_right_strictMono₀ (hq v)).injective hz
    omega
  let y (u : UQ) := sUnitEmbedding ℚ T u * g
  have hy (u : UQ) : normQ(g) = ‖(y u).val.1 Rat.infinitePlace‖ * ∏ v : T, ‖(y u).val.2 v‖ := by
    have hn : sIdeleNorm ℚ T (sUnitEmbedding ℚ T u) = 1 := (sIdeleNorm_spec ℚ T).2 ⟨u, rfl⟩
    have h := show normQ(y u) = normQ(g) by dsimp only [y]; rw [map_mul, hn, one_mul]
    rw [← h]
    let eval : ((AQˣ →* ℝ≥0ˣ) →* ℝ) :=
      NNReal.toRealHom.toMonoidHom.comp ((Units.coeHom ℝ≥0).comp (MonoidHom.eval (y u)))
    change eval (sIdeleNorm ℚ T) = _
    simp only [sIdeleNorm, map_mul, map_prod]
    rw [Fintype.prod_subsingleton _ Rat.infinitePlace]
    simp only [Rat.isReal_infinitePlace.mult_eq_one, pow_one]
    rfl
  let term (u : UQ) := f (Multiplicative.ofAdd (y u).val)
  have hnon (u : UQ) : 0 ≤ (term u).re := by
    dsimp only [term]
    rw [hf]
    split_ifs
    · exact (Real.exp_pos _).le
    · exact le_rfl
  have hlower (n : I) : Real.exp (-Real.pi) ≤ (term (a n)).re := by
    have hfin (v : T) : ‖(y (a n)).val.2 v‖ = (qQ(v) ^ (n v).val)⁻¹ := by
      simpa only [zpow_neg, zpow_natCast] using ha n v
    have hmem (v : T) : (y (a n)).val.2 v ∈ v.val.adicCompletionIntegers ℚ :=
      Valued.toNormedField.norm_le_one_iff.mp ((hfin v).trans_le
        (inv_le_one_of_one_le₀ (one_le_pow₀ (hq v).le)))
    have hn (v : T) : ((n v).val : ℝ) ≤ L / D :=
      (Nat.cast_le.mpr (Nat.le_of_lt_succ (n v).isLt)).trans (Nat.floor_le (div_nonneg hL hD.le))
    have hsumle : ∑ v : T, ((n v).val : ℝ) * Real.log qQ(v) ≤ L := by
      calc
        _ ≤ ∑ v : T, (L / D) * Real.log qQ(v) := Finset.sum_le_sum fun v _ ↦
          mul_le_mul_of_nonneg_right (hn v) (Real.log_pos (hq v)).le
        _ = (L / D) * ∑ v : T, Real.log qQ(v) := (Finset.mul_sum ..).symm
        _ ≤ (L / D) * D := mul_le_mul_of_nonneg_left (by dsimp [D]; linarith) (div_nonneg hL hD.le)
        _ = L := div_mul_cancel₀ _ hD.ne'
    have harch : ‖(y (a n)).val.1 Rat.infinitePlace‖ ≤ 1 := by
      have hh := hy (a n)
      simp only [hfin, Finset.prod_inv_distrib] at hh
      have hpos : 0 < ∏ v : T, qQ(v) ^ (n v).val := Finset.prod_pos fun v _ ↦
        pow_pos (zero_lt_one.trans (hq v)) _
      have ha' : ‖(y (a n)).val.1 Rat.infinitePlace‖ = normQ(g) * ∏ v : T, qQ(v) ^ (n v).val := by
        rw [hh, mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one]
      rw [ha', ← Real.log_le_log_iff (mul_pos hg0 hpos) zero_lt_one, Real.log_mul hg0.ne' hpos.ne',
        Real.log_prod (fun v _ ↦ pow_ne_zero _ (zero_lt_one.trans (hq v)).ne'), Real.log_one]
      simp only [Real.log_pow]
      dsimp only [L] at hsumle
      linarith
    change Real.exp _ ≤ (f _).re
    rw [hf, ite_eq_left hmem, Complex.ofReal_re, Real.exp_le_exp]
    have hsq := pow_le_pow_left₀ (norm_nonneg _) harch 2
    simpa only [one_pow, mul_one] using mul_le_mul_of_nonpos_left hsq (neg_nonpos.mpr Real.pi_pos.le)
  have hs : Summable term :=
    ((sLocalAdelicTheta_hasSumUniformlyOn ℚ T f {g} (isCompact_singleton)).hasSum (mem_singleton g)).summable
  have hBox : (∑' _ : I, Real.exp (-Real.pi)) ≤ ∑' u : UQ, (term u).re :=
    (Summable.of_finite (f := fun _ : I ↦ Real.exp (-Real.pi))).tsum_le_tsum_of_inj
      a hinj (fun u _ ↦ hnon u) hlower (Complex.hasSum_re hs.hasSum).summable
  dsimp only [I] at hBox
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_coe, nsmul_eq_mul, Nat.cast_pow] at hBox
  rw [sLocalAdelicTheta_apply, Complex.re_tsum hs]
  refine le_trans ?_ hBox
  have hN : L / D ≤ (N : ℝ) := (Nat.lt_floor_add_one _).le.trans_eq (by simp [N])
  calc
    _ = (L / D) ^ T.card * Real.exp (-Real.pi) := by rw [div_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (div_nonneg hL hD.le) hN _) (Real.exp_pos _).le

end RationalGaussianBound

open Classical in
/-- Paper: Corollary 8.1.3.3, p. 413. For the rational Gaussian times the finite
integer indicators, homogeneous theta is bounded below near zero by a positive
multiple of L to the number of selected finite places. -/
theorem sLocalHomogeneousAdelicTheta_rat_gaussian_log_lower (T : Finset RatPrimes) :
    ∃ f : SchwartzBruhat (Multiplicative (SAdeleRing ℚ T)),
      (∀ x : SAdeleRing ℚ T, f (Multiplicative.ofAdd x) =
        if ∀ v : T, x.2 v ∈ v.val.adicCompletionIntegers ℚ then
          (Real.exp (-Real.pi * ‖x.1 Rat.infinitePlace‖ ^ 2) : ℂ) else 0) ∧
      ∃ C > (0 : ℝ), ∀ᶠ g in comap
        (fun g : SIdeleQuotient ℚ T ↦ ((sIdeleQuotientNorm ℚ T g).val : ℝ)) (𝓝[>] 0),
        C * (-Real.log ((sIdeleQuotientNorm ℚ T g).val : ℝ)) ^ T.card ≤
          ‖sLocalHomogeneousAdelicTheta ℚ T 1 f g‖ := by
  obtain ⟨f, hf⟩ := ratGaussian_integer_test T
  obtain ⟨C, hC, hθ⟩ := ratGaussian_theta_lower T f hf
  let μ := sLocalNormOneQuotientMeasure ℚ T
  let : CompactSpace (sIdeleQuotientNorm ℚ T).ker := isCompact_iff_compactSpace.mp
    ((isProperMap_sIdeleQuotientNorm ℚ T).isCompact_preimage (isCompact_singleton (x := 1)))
  let : BorelSpace (sIdeleQuotientNorm ℚ T).ker := ⟨rfl⟩
  refine ⟨f, hf, μ.real univ * C, mul_pos (measureReal_univ_pos (μ := μ)) hC, ?_⟩
  have hsmall : ∀ᶠ g in comap (fun g : SIdeleQuotient ℚ T ↦ ((sIdeleQuotientNorm ℚ T g).val : ℝ))
      (𝓝[>] 0), ((sIdeleQuotientNorm ℚ T g).val : ℝ) < 1 :=
    tendsto_comap.eventually (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one))
  filter_upwards [hsmall] with g hg
  let θ := sLocalAdelicThetaOnClasses ℚ T f
  let p (k : (sIdeleQuotientNorm ℚ T).ker) := θ (g * k.val)
  have hp : Continuous p := θ.continuous.comp (continuous_const.mul continuous_subtype_val)
  have hi : Integrable p μ := hp.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let L := -Real.log ((sIdeleQuotientNorm ℚ T g).val : ℝ)
  have hpoint (k : (sIdeleQuotientNorm ℚ T).ker) : C * L ^ T.card ≤ (p k).re := by
    obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective (g * k.val)
    have he : sIdeleNorm ℚ T a = sIdeleQuotientNorm ℚ T g := by
      rw [← sIdeleQuotientNorm_mk, ha, map_mul, k.property, mul_one]
    have h := hθ a (he ▸ hg)
    rw [he] at h
    exact h.trans_eq (congrArg Complex.re ((sLocalAdelicThetaOnClasses_mk ℚ T f a).symm.trans (congrArg θ ha)))
  have h := integral_mono (integrable_const (C * L ^ T.card)) hi.re hpoint
  rw [integral_const, smul_eq_mul, integral_re hi] at h
  change _ ≤ ‖∫ k : (sIdeleQuotientNorm ℚ T).ker, p k * ((1 : PontryaginDual _) k : ℂ) ∂μ‖
  simp only [PontryaginDual.one_apply, Circle.coe_one, mul_one]
  exact (mul_assoc _ _ _).le.trans (h.trans (Complex.re_le_norm _))

end Polar

section Spectral

local notation "I𝔽" => IdeleGroup (𝓞 F) F
local notation "Aℂ" => SchwartzBergman (univ : Set ℝ)
local notation "halfPlane" => Complex.re ⁻¹' Ioi (1 : ℝ)

/-- Paper: Situation 8.1.4.1, p. 414.
The restriction of a unitary character along the chosen idelic norm section is a
purely imaginary power with a unique real frequency. -/
theorem existsUnique_ideleNormSection_character_phase (χ : U𝔽) (τ : ℝ≥0ˣ →ₜ* I𝔽)
    (_hτ : RightInverse τ (ideleNorm F)) :
    ∃! x : ℝ, ∀ t : ℝ≥0ˣ, (χ (QuotientGroup.mk (τ t)) : ℂ) =
      (((t : ℝ≥0) : ℝ) : ℂ) ^ ((x : ℂ) * Complex.I) := by
  let q : I𝔽 →ₜ* C𝔽 := ⟨QuotientGroup.mk' _, continuous_quotient_mk'⟩
  let incl : Circle →ₜ* ℂ := ⟨Circle.coeHom, continuous_subtype_val⟩
  let c := (incl.comp χ).comp (q.comp τ)
  obtain ⟨z, ⟨hz, hval⟩, huniq⟩ := existsUnique_unitaryComplexPower c
    (fun t ↦ Circle.norm_coe (χ (q (τ t))))
  have him : (z.im : ℂ) * Complex.I = z := by
    apply Complex.ext <;> simp [hz]
  refine ⟨z.im, fun t ↦ (hval t).trans (by rw [him]), fun x hx ↦ ?_⟩
  have he := huniq ((x : ℂ) * Complex.I) ⟨by simp, hx⟩
  simpa using congrArg Complex.im he



/-- Sec5 and Sec6 use the factored polar Mellin map with its two pointwise evaluations.
The edition additionally identifies its image and gives the normalized full-group integral. -/
theorem exists_globalPolarThetaMellin_prev (χ : U𝔽) (τ : ℝ≥0ˣ →ₜ* I𝔽)
    (_hτ : RightInverse τ (ideleNorm F)) :
    let ω := χ.comp (⟨(ideleClassNorm F).ker.subtype, continuous_subtype_val⟩ :
      (ideleClassNorm F).ker →ₜ* C𝔽)
    let P := adelePolarSubspace F
    let T := (homogeneousAdelicThetaLinearMap F ω).domRestrict P
    ∃ Z : (↥P ⧸ LinearMap.ker T) →L[ℂ] Aℂ, ∀ (f : P) (s : ℂ),
      (Z (Submodule.Quotient.mk f)).val s =
        homogeneousThetaMellinIntegral τ ω f.val (ideleClassNormTwist χ s) ∧
      (Z (Submodule.Quotient.mk f)).val s =
        globalIdelicZFunction f.val (ideleClassNormTwist χ s) := by
  intro ω P T
  -- The polar section integral is entire, so it is already its own continuation.
  have hM (f : P) : (fun s ↦ homogeneousThetaMellinIntegral τ ω f.val (ideleClassNormTwist χ s)) =
      (fun s ↦ globalIdelicZFunction f.val (ideleClassNormTwist χ s)) := by
    have h := homogeneousThetaMellinIntegral_entire_on_component τ ω f.val _hτ
      (Or.inl f.property) χ (fun _ ↦ rfl)
    exact (homogeneousThetaMellinIntegral_meromorphicContinuation τ ω f.val _hτ χ
      (fun _ ↦ rfl) _).mp ⟨fun s _ ↦ (h.analyticAt s).meromorphicNFAt, fun _ _ ↦ rfl⟩
  -- On the trivial component use the pole-free converse theorem. On every other
  -- component restrict the transform on the full homogeneous quotient to polar tests.
  have hex : ∃ M : P →L[ℂ] Aℂ, T.ker ≤ M.ker ∧
      ∀ (f : P) (s : ℂ), (M f).val s = globalIdelicZFunction f.val (ideleClassNormTwist χ s) := by
    by_cases hω : ω = 1
    · have ht := (globalConverse_existsUnique_normTwist χ hω).exists
      refine (globalConverse_normTwist χ ht.choose ht.choose_spec).elim fun M h ↦ ?_
      refine ⟨M, ?_, h.2.2.1⟩
      exact (congrArg (fun ψ ↦ (homogeneousAdelicThetaLinearMap F ψ).ker.comap P.subtype)
        hω).le.trans h.2.2.2.2.ge
    · refine (globalConverse_nontrivial χ hω).elim fun B h ↦ ?_
      let K := (homogeneousAdelicThetaLinearMap F ω).ker
      refine ⟨B.comp (K.mkQL.comp P.subtypeL), ?_, fun f s ↦ h.2.1 f.val s⟩
      intro f hf
      change B (K.mkQ f.val) = 0
      exact (congrArg B ((Submodule.Quotient.mk_eq_zero K).mpr hf)).trans B.map_zero
  refine hex.elim fun M h ↦ ?_
  refine ⟨T.ker.liftQL M h.1, fun f s ↦ ?_⟩
  change (M f).val s = _ ∧ (M f).val s = _
  exact ⟨(h.2 f s).trans (congrFun (hM f) s).symm, h.2 f s⟩

/-- Paper: §8.1.4, p. 414.
The entire functions in the compact-open continuous function algebra are closed under
addition and multiplication and contain every constant function. -/
theorem entireContinuousMap_subalgebra_properties :
    (∀ c : ℂ, Differentiable ℂ (algebraMap ℂ C(ℂ, ℂ) c : ℂ → ℂ)) ∧
    (∀ f g : C(ℂ, ℂ), Differentiable ℂ f → Differentiable ℂ g →
      Differentiable ℂ (f + g : C(ℂ, ℂ))) ∧
    (∀ f g : C(ℂ, ℂ), Differentiable ℂ f → Differentiable ℂ g →
      Differentiable ℂ (f * g : C(ℂ, ℂ))) := by
  exact ⟨fun c ↦ differentiable_const c, fun _ _ hf hg ↦ hf.add hg,
    fun _ _ hf hg ↦ hf.mul hg⟩

/-- Paper: §8.1.4, p. 414.
The ring of entire functions carries the compact-open topology of uniform convergence
on compact sets inherited from the ambient space of continuous functions. -/
def entireContinuousMapSubalgebra : Subalgebra ℂ C(ℂ, ℂ) where
  carrier := {f | Differentiable ℂ f}
  algebraMap_mem' := entireContinuousMap_subalgebra_properties.1
  zero_mem' := entireContinuousMap_subalgebra_properties.1 0
  one_mem' := entireContinuousMap_subalgebra_properties.1 1
  add_mem' := fun hf hg ↦ entireContinuousMap_subalgebra_properties.2.1 _ _ hf hg
  mul_mem' := fun hf hg ↦ entireContinuousMap_subalgebra_properties.2.2 _ _ hf hg

/-- Paper: §8.1.4, p. 414.
Complex conjugation is excluded from the algebra of entire functions.
Deviation: States a sanity check distinguishing the entire subalgebra from the ambient space. -/
theorem conj_not_mem_entireContinuousMapSubalgebra :
    (⟨starRingEnd ℂ, Complex.continuous_conj⟩ : C(ℂ, ℂ)) ∉ entireContinuousMapSubalgebra :=
  by
  intro h
  change Differentiable ℂ (starRingEnd ℂ : ℂ → ℂ) at h
  let D := fderiv ℂ (starRingEnd ℂ : ℂ → ℂ) 0
  have hD : D.restrictScalars ℝ = Complex.conjCLE.toContinuousLinearMap :=
    ((h 0).hasFDerivAt.restrictScalars ℝ).unique Complex.conjCLE.hasFDerivAt
  have hval (z : ℂ) : D z = (starRingEnd ℂ) z := DFunLike.congr_fun hD z
  have he : D Complex.I = Complex.I * D 1 := by
    simpa only [smul_eq_mul, mul_one] using D.map_smul Complex.I (1 : ℂ)
  rw [hval, hval] at he
  have hIm := congrArg Complex.im he
  norm_num at hIm

local notation "Entire" => Subtype (fun f : C(ℂ, ℂ) ↦ f ∈ entireContinuousMapSubalgebra)

/-- Paper: Theorem 8.1.4.2(1), p. 415.
The pole-removing multiple of the completed Hecke continuation is entire, with values
at the canceled poles supplied by meromorphic normalization. -/
theorem regularizedCompletedHeckeL_differentiable (χ : U𝔽) (τ : ℝ≥0ˣ →ₜ* I𝔽)
    (hτ : RightInverse τ (ideleNorm F)) (L : ℂ → ℂ) (_hL : MeromorphicNFOn L univ)
    (_hEq : ∀ s : halfPlane, L s = completedHeckeL χ s) :
    let x₀ := (existsUnique_ideleNormSection_character_phase χ τ hτ).exists.choose
    let b := (x₀ : ℂ) * Complex.I
    let δ : ℕ := open Classical in
      if χ.toMonoidHom.comp (ideleClassNorm F).ker.subtype = 1 then 1 else 0
    Differentiable ℂ (toMeromorphicNFOn (fun s ↦ (s + b) ^ δ * (1 - s - b) ^ δ * L s) univ) :=
  by
    classical
    have hphase := existsUnique_ideleNormSection_character_phase χ τ hτ
    let x := hphase.exists.choose
    let b := (x : ℂ) * Complex.I
    by_cases hχ : χ.toMonoidHom.comp (ideleClassNorm F).ker.subtype = 1
    · simp only [ite_eq_left hχ, pow_one]
      let P (s : ℂ) := (s + b) * (1 - s - b)
      change Differentiable ℂ (toMeromorphicNFOn (P * L) univ)
      obtain ⟨t, ⟨hchar, hzero, hone, haway⟩, _⟩ :=
        completedHeckeL_continuation_simplePoles χ L _hL _hEq hχ
      have hx : -t = x := by
        refine hphase.unique ?_ hphase.exists.choose_spec
        intro u
        have he := DFunLike.congr_fun hchar (QuotientGroup.mk (τ u))
        change (χ (QuotientGroup.mk (τ u)) : ℂ) * _ ^ (0 : ℂ) =
          1 * ((((ideleNorm F (τ u)).val : ℝ) : ℂ) ^ (-Complex.I * (t : ℂ))) at he
        rw [Complex.cpow_zero, mul_one, one_mul, hτ u] at he
        rw [Complex.ofReal_neg, show -(t : ℂ) * Complex.I = -Complex.I * (t : ℂ) by ring]
        exact he
      have hb : b = -(Complex.I * (t : ℂ)) := by
        dsimp only [b]
        rw [← hx, Complex.ofReal_neg]
        ring
      have hP (s : ℂ) : AnalyticAt ℂ P s := by
        dsimp only [P]
        fun_prop
      have hmer : MeromorphicOn (P * L) univ :=
        fun s hs ↦ (hP s).meromorphicAt.mul (_hL hs).meromorphicAt
      have hcancel (s : ℂ) (hz : P s = 0) (hp : meromorphicOrderAt L s = -1) :
          0 ≤ meromorphicOrderAt (P * L) s := by
        rw [meromorphicOrderAt_mul (hP s).meromorphicAt (_hL (mem_univ s)).meromorphicAt, hp]
        have hpos : 0 < meromorphicOrderAt P s := by
          apply (tendsto_zero_iff_meromorphicOrderAt_pos (hP s).meromorphicAt).mp
          rw [← hz]
          exact (hP s).continuousAt.continuousWithinAt
        generalize meromorphicOrderAt P s = w at hpos ⊢
        cases w with
        | top => simp
        | coe k =>
          have hk : (0 : ℤ) < k := WithTop.coe_lt_coe.mp hpos
          exact WithTop.coe_le_coe.mpr (show (0 : ℤ) ≤ k + (-1) by omega)
      intro s
      apply AnalyticAt.differentiableAt
      have hNF := meromorphicNFOn_toMeromorphicNFOn (P * L) univ (mem_univ s)
      apply hNF.meromorphicOrderAt_nonneg_iff_analyticAt.mp
      rw [meromorphicOrderAt_toMeromorphicNFOn hmer (mem_univ s)]
      by_cases hs₀ : s = Complex.I * (t : ℂ)
      · subst s
        exact hcancel _ (by dsimp only [P]; rw [hb]; ring) hzero
      by_cases hs₁ : s = 1 + Complex.I * (t : ℂ)
      · subst s
        exact hcancel _ (by dsimp only [P]; rw [hb]; ring) hone
      exact ((hP s).mul (haway s (by simp [hs₀, hs₁]))).meromorphicOrderAt_nonneg
    · simpa only [ite_eq_right hχ, pow_zero, one_mul, toMeromorphicNFOn_eq_self.mpr _hL] using
        completedHeckeL_continuation_entire χ L _hL _hEq hχ

/-- Paper: Theorem 8.1.4.2(1), p. 415.
The generator of the spectral ideal is the completed Hecke continuation multiplied by
the indicated pole-removing polynomial. -/
def regularizedCompletedHeckeL (χ : U𝔽) (τ : ℝ≥0ˣ →ₜ* I𝔽)
    (hτ : RightInverse τ (ideleNorm F)) (L : ℂ → ℂ) (hL : MeromorphicNFOn L univ)
    (hEq : ∀ s : halfPlane, L s = completedHeckeL χ s) : Entire :=
  open Classical in
  let x₀ := (existsUnique_ideleNormSection_character_phase χ τ hτ).exists.choose
  let b := (x₀ : ℂ) * Complex.I
  let δ : ℕ := if χ.toMonoidHom.comp (ideleClassNorm F).ker.subtype = 1 then 1 else 0
  let h := regularizedCompletedHeckeL_differentiable χ τ hτ L hL hEq
  ⟨⟨toMeromorphicNFOn (fun s ↦ (s + b) ^ δ * (1 - s - b) ^ δ * L s) univ, h.continuous⟩, h⟩

/-- Paper: Theorem 8.1.4.2(1), pp. 415–416.
At the two poles of a pure imaginary norm twist, the regularized generator is nonzero. -/
theorem regularizedCompletedHeckeL_ne_zero_at_canceled_poles
    (χ : U𝔽) (τ : ℝ≥0ˣ →ₜ* I𝔽) (hτ : RightInverse τ (ideleNorm F))
    (L : ℂ → ℂ) (hL : MeromorphicNFOn L univ) (hEq : ∀ s : halfPlane, L s = completedHeckeL χ s)
    (hχ : χ.toMonoidHom.comp (ideleClassNorm F).ker.subtype = 1) :
    let x₀ := (existsUnique_ideleNormSection_character_phase χ τ hτ).exists.choose
    let b := (x₀ : ℂ) * Complex.I
    let Λ := regularizedCompletedHeckeL χ τ hτ L hL hEq
    Λ.val (-b) ≠ 0 ∧ Λ.val (1 - b) ≠ 0 := by
  classical
  have hphase := existsUnique_ideleNormSection_character_phase χ τ hτ
  let x := hphase.exists.choose
  let b := (x : ℂ) * Complex.I
  obtain ⟨t, ⟨hchar, hzero, hone, _⟩, _⟩ :=
    completedHeckeL_continuation_simplePoles χ L hL hEq hχ
  have hx : -t = x := by
    refine hphase.unique ?_ hphase.exists.choose_spec
    intro u
    have he := DFunLike.congr_fun hchar (QuotientGroup.mk (τ u))
    change (χ (QuotientGroup.mk (τ u)) : ℂ) * _ ^ (0 : ℂ) =
      1 * ((((ideleNorm F (τ u)).val : ℝ) : ℂ) ^ (-Complex.I * (t : ℂ))) at he
    rw [Complex.cpow_zero, mul_one, one_mul, hτ u] at he
    rw [Complex.ofReal_neg, show -(t : ℂ) * Complex.I = -Complex.I * (t : ℂ) by ring]
    exact he
  have hb : b = -(Complex.I * (t : ℂ)) := by
    dsimp only [b]
    rw [← hx, Complex.ofReal_neg]
    ring
  let P (z : ℂ) := (z + b) * (1 - z - b)
  have hP (s : ℂ) : AnalyticAt ℂ P s := by
    dsimp only [P]
    fun_prop
  have hD (s : ℂ) : HasDerivAt P ((1 - s - b) - (s + b)) s := by
    simpa [P, sub_eq_add_neg] using ((hasDerivAt_id s).add_const b).fun_mul
      (((hasDerivAt_const s (1 : ℂ)).fun_sub (hasDerivAt_id s)).sub_const b)
  have hmer : MeromorphicOn (P * L) univ :=
    fun s hs ↦ (hP s).meromorphicAt.mul (hL hs).meromorphicAt
  have cancel (s : ℂ) (hz : P s = 0) (hd : (1 - s - b) - (s + b) ≠ 0)
      (hord : meromorphicOrderAt L s = -1) : toMeromorphicNFOn (P * L) univ s ≠ 0 := by
    have h1 := (hP s).analyticOrderAt_eq_one_of_zero_deriv_ne_zero hz (by rwa [(hD s).deriv])
    apply (meromorphicNFOn_toMeromorphicNFOn (P * L) univ (mem_univ s)).meromorphicOrderAt_eq_zero_iff.mp
    rw [meromorphicOrderAt_toMeromorphicNFOn hmer (mem_univ s),
      meromorphicOrderAt_mul (hP s).meromorphicAt (hL (mem_univ s)).meromorphicAt,
      (hP s).meromorphicOrderAt_eq, h1, hord]
    norm_num
  change toMeromorphicNFOn _ univ (-b) ≠ 0 ∧ toMeromorphicNFOn _ univ (1 - b) ≠ 0
  simp only [ite_eq_left hχ, pow_one]
  refine ⟨cancel _ (by dsimp only [P]; ring) (by ring_nf <;> norm_num) ?_,
    cancel _ (by dsimp only [P]; ring) (by ring_nf <;> norm_num) ?_⟩
  · simpa [hb] using hzero
  · simpa [hb] using hone

/-- Paper: Equation (8.1.4.4), p. 415.
Evaluation of the m-th complex derivative at a point defines a continuous linear
functional in the compact-open topology. -/
theorem entireJet_properties (ρ : ℂ) (m : ℕ) :
    let jet (f : Entire) := iteratedDeriv m (f.val : ℂ → ℂ) ρ
    (∀ f g : Entire, jet (f + g) = jet f + jet g) ∧
      (∀ (a : ℂ) (f : Entire), jet (a • f) = a • jet f) ∧ Continuous jet := by
  dsimp only
  have hd (f : Entire) : Differentiable ℂ (f.val : ℂ → ℂ) := f.property
  refine ⟨fun f g ↦ iteratedDeriv_add (hd f).contDiff.contDiffAt (hd g).contDiff.contDiffAt,
    fun a f ↦ iteratedDeriv_const_smul_field a (f.val : ℂ → ℂ), ?_⟩
  apply continuous_iff_continuousAt.mpr
  intro f
  have hlim (n : ℕ) : TendstoLocallyUniformlyOn
      (fun g : Entire ↦ iteratedDeriv n (g.val : ℂ → ℂ))
      (iteratedDeriv n (f.val : ℂ → ℂ)) (𝓝 f) univ := by
    induction n with
    | zero =>
      exact tendstoLocallyUniformlyOn_univ.mpr
        (ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp
          (show Tendsto (fun g : Entire ↦ g.val) (𝓝 f) (𝓝 f.val) from
            continuous_subtype_val.continuousAt))
    | succ n ih =>
      simpa only [iteratedDeriv_succ, Function.comp_def] using
        ih.deriv (Filter.Eventually.of_forall fun g ↦
          ((hd g).contDiff.differentiable_iteratedDeriv' n).differentiableOn) isOpen_univ
  exact (hlim m).tendsto_at (mem_univ ρ)

/-- Paper: Equation (8.1.4.4), p. 415.
The jet functional takes the m-th derivative of an entire function at the indicated point. -/
def entireJet (ρ : ℂ) (m : ℕ) : StrongDual ℂ Entire where
  toFun f := iteratedDeriv m (f.val : ℂ → ℂ) ρ
  map_add' := (entireJet_properties ρ m).1
  map_smul' := (entireJet_properties ρ m).2.1
  cont := (entireJet_properties ρ m).2.2

/-- Paper: Equation (8.1.4.4), p. 415.
The functional evaluates the prescribed complex derivative.
Deviation: Its evaluation law is the sanity check for the bundled functional. -/
theorem entireJet_apply (ρ : ℂ) (m : ℕ) (f : Entire) :
    entireJet ρ m f = iteratedDeriv m (f.val : ℂ → ℂ) ρ := rfl

/-- Paper: Theorem 8.1.4.2(1), p. 416, and Theorem 8.1.4.3(3), p. 421.
At an order-n zero, the raw derivatives pair as the dual basis to the classes
of the Taylor monomials divided by their factorials. -/
theorem entireJet_divided_monomial (ρ : ℂ) (n : ℕ) (m j : Fin n) :
    iteratedDeriv m.val (fun z : ℂ ↦ (z - ρ) ^ j.val / j.val.factorial) ρ =
      if m = j then 1 else 0 := by
  have h : (fun z : ℂ ↦ (z - ρ) ^ j.val / (j.val.factorial : ℂ)) =
      ((j.val.factorial : ℂ)⁻¹) • (fun z : ℂ ↦ (z - ρ) ^ j.val) := by
    funext z
    simp [div_eq_inv_mul]
  rw [h, iteratedDeriv_const_smul_field,
    iteratedDeriv_comp_sub_const (f := fun z : ℂ ↦ z ^ j.val)]
  dsimp only
  rw [sub_self, iteratedDeriv_fun_pow_zero]
  by_cases hm : m = j
  · subst hm
    simp [Nat.factorial_ne_zero]
  · have hval : m.val ≠ j.val := fun he ↦ hm (Fin.ext he)
    simp [hm, hval]

/-- Paper: Equation (8.1.4.3), p. 415.
The jet space at a zero of multiplicity n is spanned by evaluations of the first n
derivatives, beginning with the value. It inherits the topology of the strong dual. -/
def entireJetSpace (ρ : ℂ) (n : ℕ) : Submodule ℂ (StrongDual ℂ Entire) :=
  Submodule.span ℂ (range fun m : Fin n ↦ entireJet ρ m.val)

/-- Paper: Equation (8.1.4.3), p. 415.
There are exactly n independent jet coordinates at a point for order n. -/
theorem entireJetSpace_finrank (ρ : ℂ) (n : ℕ) :
    Module.finrank ℂ (entireJetSpace ρ n) = n := by
  classical
  let J (i : Fin n) := entireJet ρ i.val
  have hJ : LinearIndependent ℂ J := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc i
    let p : Entire := ⟨⟨fun z ↦ (z - ρ) ^ i.val, by fun_prop⟩,
      (differentiable_id.sub (differentiable_const ρ)).pow _⟩
    have hp (j : Fin n) : J j p = if j = i then (i.val.factorial : ℂ) else 0 := by
      change iteratedDeriv j.val (fun z : ℂ ↦ (z - ρ) ^ i.val) ρ = _
      simp only [iteratedDeriv_comp_sub_const (f := fun z : ℂ ↦ z ^ i.val), sub_self,
        iteratedDeriv_fun_pow_zero, Fin.val_inj, apply_ite Nat.cast, Nat.cast_zero]
    have h := congrArg (fun ℓ : StrongDual ℂ Entire ↦ ℓ p) hc
    simp only [sum_apply, smul_apply,
      hp, zero_apply, smul_eq_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
    exact (mul_eq_zero.mp h).resolve_right (by exact_mod_cast Nat.factorial_ne_zero i.val)
  change Module.finrank ℂ (Submodule.span ℂ (range J)) = n
  exact (finrank_span_eq_card hJ).trans (Fintype.card_fin n)

/-- Paper: Theorem 8.1.4.2(1), p. 415.
The annihilator of a principal ideal consists of the continuous linear functionals
that vanish on that ideal. Its topology is inherited from the strong dual. -/
def entireIdealAnnihilator (g : Entire) : Submodule ℂ (StrongDual ℂ Entire) :=
  ((Ideal.span ({g} : Set Entire)).restrictScalars ℂ).dualAnnihilator.comap (ContinuousLinearMap.coeLM ℂ)

/-- Paper: Theorem 8.1.4.2(1), p. 415.
The annihilator for the constant unit generator is zero.
Deviation: States a sanity check for the annihilator. -/
theorem entireIdealAnnihilator_one : entireIdealAnnihilator 1 = ⊥ := by
  ext φ
  simp only [entireIdealAnnihilator, Submodule.mem_comap, Submodule.mem_dualAnnihilator, Submodule.mem_bot]
  have hmem : ∀ w : Entire, w ∈ Submodule.restrictScalars ℂ (Ideal.span ({1} : Set Entire)) := by
    intro w
    simp [Ideal.span_singleton_one]
  constructor
  · intro h
    ext w
    simpa using h w (hmem w)
  · intro h w _
    simp [h]

private theorem entire_analyticAt (f : Entire) (z : ℂ) : AnalyticAt ℂ (f.val : ℂ → ℂ) z :=
  (show Differentiable ℂ (f.val : ℂ → ℂ) from f.property).analyticAt z

/-- (A) Jets below the order of `g` kill the principal ideal. -/
private theorem entireJet_mem_entireIdealAnnihilator (g : Entire) (ρ : ℂ) (m : ℕ)
    (h : (m : ℕ∞) < analyticOrderAt (g.val : ℂ → ℂ) ρ) :
    entireJet ρ m ∈ entireIdealAnnihilator g := by
  simp only [entireIdealAnnihilator, Submodule.mem_comap, Submodule.mem_dualAnnihilator]
  intro w hw
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hw
  change iteratedDeriv m ((a * g).val : ℂ → ℂ) ρ = 0
  have hfun : ((a * g).val : ℂ → ℂ) = (a.val : ℂ → ℂ) * (g.val : ℂ → ℂ) := rfl
  have hord : ((m + 1 : ℕ) : ℕ∞) ≤ analyticOrderAt ((a * g).val : ℂ → ℂ) ρ := by
    rw [hfun, analyticOrderAt_mul (entire_analyticAt a ρ) (entire_analyticAt g ρ)]
    exact (Order.add_one_le_of_lt h).trans le_add_self
  exact (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (entire_analyticAt _ ρ)).mp hord m
    (Nat.lt_succ_self m)

/-- A nonvanishing-somewhere entire function has finite order everywhere. -/
private theorem entire_analyticOrderAt_ne_top (G : ℂ → ℂ) (hG : Differentiable ℂ G)
    (hG0 : ∃ z, G z ≠ 0) (z : ℂ) : analyticOrderAt G z ≠ ⊤ := by
  obtain ⟨z₀, h⟩ := hG0
  have hA : AnalyticOnNhd ℂ G univ := fun x _ ↦ hG.analyticAt x
  exact hA.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ (mem_univ z₀) (mem_univ z)
    (by simp [analyticOrderAt_eq_zero.mpr (Or.inr h)])

/-- (D) A nonzero entire function has finitely many jet indices in a disc. -/
private theorem entire_jetIndices_finite (g : Entire) (hg : ∃ z, g.val z ≠ 0) (R : ℝ) :
    {p : ℂ × ℕ | (p.2 : ℕ∞) < analyticOrderAt (g.val : ℂ → ℂ) p.1 ∧ ‖p.1‖ ≤ R}.Finite := by
  have hd : Differentiable ℂ (g.val : ℂ → ℂ) := g.property
  have hZ : (Metric.closedBall (0 : ℂ) R \ {z | g.val z ≠ 0}).Finite := by
    apply (isCompact_closedBall (0 : ℂ) R).finite_sdiff_of_mem_codiscreteWithin
    have hA : AnalyticOnNhd ℂ (g.val : ℂ → ℂ) univ := fun x _ ↦ hd.analyticAt x
    rcases hA.eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_univ with h1 | h1
    · obtain ⟨z, hz⟩ := hg
      exact absurd (h1 (mem_univ z)) hz
    · exact Filter.codiscreteWithin_mono (subset_univ _) h1
  refine (hZ.prod (hZ.biUnion fun z _ ↦
    Set.finite_Iio (analyticOrderAt (g.val : ℂ → ℂ) z).toNat)).subset ?_
  rintro ⟨z, k⟩ ⟨hk, hz⟩
  have hne := entire_analyticOrderAt_ne_top _ hd hg z
  have hz0 : g.val z = 0 := by
    by_contra h0
    rw [analyticOrderAt_eq_zero.mpr (Or.inr h0)] at hk
    exact (not_lt_zero hk).elim
  have hmem : z ∈ Metric.closedBall (0 : ℂ) R \ {z | g.val z ≠ 0} :=
    ⟨mem_closedBall_zero_iff.mpr hz, by simpa using hz0⟩
  refine ⟨hmem, mem_biUnion hmem ?_⟩
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hne
  simp only at hk ⊢
  rw [← hn] at hk ⊢
  simpa using hk

/-- Division of entire functions where the orders allow it: the quotient is analytic. -/
private theorem entire_div_of_order_le (G F : ℂ → ℂ) (hG : Differentiable ℂ G)
    (hF : Differentiable ℂ F) (hG0 : ∃ z, G z ≠ 0) (U : Set ℂ)
    (h : ∀ z ∈ U, analyticOrderAt G z ≤ analyticOrderAt F z) :
    ∃ w : ℂ → ℂ, (∀ z ∈ U, AnalyticAt ℂ w z) ∧ ∀ z ∈ U, F z = G z * w z := by
  have hmero : MeromorphicOn (F / G) univ := fun z _ ↦
    (hF.analyticAt z).meromorphicAt.div (hG.analyticAt z).meromorphicAt
  have hw : ∀ z ∈ U, AnalyticAt ℂ (toMeromorphicNFOn (F / G) univ) z := by
    intro z hz
    have hNF := meromorphicNFOn_toMeromorphicNFOn (F / G) univ (mem_univ z)
    rw [← hNF.meromorphicOrderAt_nonneg_iff_analyticAt,
      meromorphicOrderAt_toMeromorphicNFOn hmero (mem_univ z),
      meromorphicOrderAt_div (hF.analyticAt z).meromorphicAt (hG.analyticAt z).meromorphicAt,
      (hF.analyticAt z).meromorphicOrderAt_eq, (hG.analyticAt z).meromorphicOrderAt_eq]
    have hz' := h z hz
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (entire_analyticOrderAt_ne_top G hG hG0 z)
    rw [← hn] at hz' ⊢
    by_cases hFt : analyticOrderAt F z = ⊤
    · rw [hFt]
      simp
    · obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hFt
      rw [← hm] at hz' ⊢
      have hnm : n ≤ m := by exact_mod_cast hz'
      simp only [ENat.map_natCast]
      have h0 : (0 : ℤ) ≤ (m : ℤ) - n := by omega
      show (0 : WithTop ℤ) ≤ (((m : ℤ) - n : ℤ) : WithTop ℤ)
      exact WithTop.coe_le_coe.mpr h0
  refine ⟨toMeromorphicNFOn (F / G) univ, hw, fun z hz ↦ ?_⟩
  have hne : ∀ᶠ y in 𝓝[≠] z, G y ≠ 0 :=
    ((hG.analyticAt z).eventually_eq_zero_or_eventually_ne_zero).resolve_left
      (fun h' ↦ entire_analyticOrderAt_ne_top G hG hG0 z (analyticOrderAt_eq_top.mpr h'))
  have heq := hmero.toMeromorphicNFOn_eq_self_on_nhdsNE (mem_univ z)
  have h1 : F =ᶠ[𝓝[≠] z] fun y ↦ G y * toMeromorphicNFOn (F / G) univ y := by
    filter_upwards [hne, heq] with y hy hy'
    rw [hy', Pi.div_apply]
    field_simp
  exact (((hF.continuous.continuousAt).eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
    ((hG.continuous.continuousAt).mul (hw z hz).continuousAt)).mp h1).eq_of_nhds

/-- (L1) Division plus Taylor approximation on a disc. -/
private theorem entire_approx_of_order_le (g f : Entire) (hg : ∃ z, g.val z ≠ 0) {r r' : ℝ}
    (hr : r' < r)
    (h : ∀ z ∈ Metric.ball (0 : ℂ) r,
      analyticOrderAt (g.val : ℂ → ℂ) z ≤ analyticOrderAt (f.val : ℂ → ℂ) z)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ P : Entire, ∀ z ∈ Metric.closedBall (0 : ℂ) r', ‖f.val z - g.val z * P.val z‖ ≤ ε := by
  have hgd : Differentiable ℂ (g.val : ℂ → ℂ) := g.property
  have hfd : Differentiable ℂ (f.val : ℂ → ℂ) := f.property
  rcases lt_or_ge r' 0 with hr0 | hr0
  · exact ⟨0, fun z hz ↦ absurd (Metric.nonempty_closedBall.mp ⟨z, hz⟩) (not_le.mpr hr0)⟩
  obtain ⟨w, hwa, hw⟩ := entire_div_of_order_le _ _ hgd hfd hg (Metric.ball 0 r) h
  have hR0 : 0 < (r' + r) / 2 := by linarith
  let Rn : ℝ≥0 := ⟨(r' + r) / 2, hR0.le⟩
  have hd : DifferentiableOn ℂ w (Metric.closedBall 0 (Rn : ℝ)) := fun z hz ↦
    (hwa z (Metric.closedBall_subset_ball (show (Rn : ℝ) < r by
      change (r' + r) / 2 < r; linarith) hz)).differentiableAt.differentiableWithinAt
  have hps := hd.hasFPowerSeriesOnBall (show (0 : ℝ≥0) < Rn from hR0)
  let Rm : ℝ≥0 := ⟨(r' + (r' + r) / 2) / 2, by linarith⟩
  have hu := hps.tendstoUniformlyOn (r' := Rm)
    (ENNReal.coe_lt_coe.mpr (show Rm < Rn by change (r' + (r' + r) / 2) / 2 < (r' + r) / 2; linarith))
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) r').exists_bound_of_continuousOn
    hgd.continuous.continuousOn
  have hδ : 0 < ε / (|C| + 1) := by positivity
  obtain ⟨n, hn⟩ := (Metric.tendstoUniformlyOn_iff.mp hu _ hδ).exists
  set p := cauchyPowerSeries w 0 Rn
  have hpart : ∀ y, p.partialSum n y = ∑ k ∈ Finset.range n, y ^ k * p.coeff k := by
    intro y
    simp [FormalMultilinearSeries.partialSum]
  have hPd : Differentiable ℂ fun y : ℂ ↦ ∑ k ∈ Finset.range n, y ^ k * p.coeff k := by fun_prop
  refine ⟨⟨⟨fun y ↦ ∑ k ∈ Finset.range n, y ^ k * p.coeff k, hPd.continuous⟩, hPd⟩,
    fun z hz ↦ ?_⟩
  have hz' : ‖z‖ ≤ r' := mem_closedBall_zero_iff.mp hz
  have hzm : z ∈ Metric.ball (0 : ℂ) Rm := mem_ball_zero_iff.mpr (by
    change ‖z‖ < (r' + (r' + r) / 2) / 2; linarith)
  have hzr : z ∈ Metric.ball (0 : ℂ) r := mem_ball_zero_iff.mpr (by linarith)
  rw [hw z hzr]
  change ‖g.val z * w z - g.val z * (∑ k ∈ Finset.range n, z ^ k * p.coeff k)‖ ≤ ε
  rw [← mul_sub, norm_mul]
  have h1 := hn z hzm
  rw [zero_add, dist_eq_norm, hpart] at h1
  calc ‖g.val z‖ * ‖w z - ∑ k ∈ Finset.range n, z ^ k * p.coeff k‖
      ≤ |C| * (ε / (|C| + 1)) :=
        mul_le_mul ((hC z hz).trans (le_abs_self C)) h1.le (norm_nonneg _) (abs_nonneg _)
    _ ≤ ε := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith [abs_nonneg C]
/-- (J) Divide out the zero at `ρ` and correct by a polynomial: Kronecker jets against the
divisor of `G`. -/
private theorem exists_div_mul_polynomial_jets (G : ℂ → ℂ) (hG : Differentiable ℂ G)
    (hG0 : ∃ z, G z ≠ 0) (ρ : ℂ) (m : ℕ) (hm : (m : ℕ∞) < analyticOrderAt G ρ) :
    ∃ (f₀ : ℂ → ℂ) (n : ℕ) (q : Polynomial ℂ), Differentiable ℂ f₀ ∧
      (∀ z, G z = (z - ρ) ^ n * f₀ z) ∧
      ∀ (z : ℂ) (k : ℕ), (k : ℕ∞) < analyticOrderAt G z →
        iteratedDeriv k (fun w ↦ f₀ w * q.eval w) z = if (z, k) = (ρ, m) then 1 else 0 := by
  have hne := entire_analyticOrderAt_ne_top G hG hG0
  set n := (analyticOrderAt G ρ).toNat with hn_def
  have hn : analyticOrderAt G ρ = n := (ENat.coe_toNat (hne ρ)).symm
  have hpd : Differentiable ℂ fun z : ℂ ↦ (z - ρ) ^ n := by fun_prop
  have hp0 : ∃ z, (fun z : ℂ ↦ (z - ρ) ^ n) z ≠ 0 := ⟨ρ + 1, by simp⟩
  have hpord : ∀ z, analyticOrderAt (fun z : ℂ ↦ (z - ρ) ^ n) z = if z = ρ then n else 0 := by
    intro z
    split_ifs with hz
    · subst hz
      exact (hpd.analyticAt z).analyticOrderAt_eq_natCast.mpr
        ⟨fun _ ↦ 1, analyticAt_const, one_ne_zero, Eventually.of_forall fun w ↦ by simp⟩
    · exact analyticOrderAt_eq_zero.mpr (Or.inr (pow_ne_zero _ (sub_ne_zero.mpr hz)))
  have hle : ∀ z ∈ (univ : Set ℂ),
      analyticOrderAt (fun z : ℂ ↦ (z - ρ) ^ n) z ≤ analyticOrderAt G z := by
    intro z _
    rw [hpord]
    split_ifs with hz
    · rw [hz, hn]
    · exact zero_le
  obtain ⟨f₀, hf₀a, hf₀⟩ := entire_div_of_order_le _ G hpd hG hp0 univ hle
  have hf₀d : Differentiable ℂ f₀ := fun z ↦ (hf₀a z (mem_univ z)).differentiableAt
  have hGfac : ∀ z, G z = (z - ρ) ^ n * f₀ z := fun z ↦ hf₀ z (mem_univ z)
  have hGeq : G = fun z ↦ (z - ρ) ^ n * f₀ z := funext hGfac
  have hordG : ∀ z, analyticOrderAt G z =
      analyticOrderAt (fun z : ℂ ↦ (z - ρ) ^ n) z + analyticOrderAt f₀ z := by
    intro z
    rw [hGeq]
    exact analyticOrderAt_mul (hpd.analyticAt z) (hf₀d.analyticAt z)
  have hf₀ρ : f₀ ρ ≠ 0 := by
    have h1 := hordG ρ
    rw [hn, hpord, if_pos rfl] at h1
    have h0 : analyticOrderAt f₀ ρ = 0 := by
      by_cases ht : analyticOrderAt f₀ ρ = ⊤
      · rw [ht, add_top] at h1
        exact absurd h1 (ENat.natCast_ne_top n)
      · obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp ht
        rw [← hk] at h1 ⊢
        have : n = n + k := by exact_mod_cast h1
        exact_mod_cast (by omega : k = 0)
    exact (analyticOrderAt_eq_zero.mp h0).resolve_left (not_not.mpr (hf₀d.analyticAt ρ))
  let u : ℂ → ℂ := fun z ↦ (z - ρ) ^ m / (m.factorial : ℂ) / f₀ z
  have hua : AnalyticAt ℂ u ρ :=
    (by fun_prop : AnalyticAt ℂ (fun z : ℂ ↦ (z - ρ) ^ m / (m.factorial : ℂ)) ρ).div
      (hf₀d.analyticAt ρ) hf₀ρ
  let u' : ℂ → ℂ := fun y ↦ u (y + ρ)
  have hu'a : AnalyticAt ℂ u' 0 := by
    have h0 : AnalyticAt ℂ u ((fun y : ℂ ↦ y + ρ) 0) := by simpa using hua
    exact AnalyticAt.comp (g := u) (f := fun y : ℂ ↦ y + ρ) (x := 0) h0 (by fun_prop)
  obtain ⟨Fr, hFra, hFr⟩ := hu'a.exists_eventuallyEq_sum_add_pow_mul n
  let c : ℕ → ℂ := fun i ↦ iteratedDeriv i u' 0 / (i.factorial : ℂ)
  let q : Polynomial ℂ :=
    ∑ i ∈ Finset.range n, Polynomial.C (c i) * (Polynomial.X - Polynomial.C ρ) ^ i
  have hq : ∀ z, q.eval z =
      ∑ i ∈ Finset.range n, ((z - ρ) ^ i / (i.factorial : ℂ)) • iteratedDeriv i u' 0 := by
    intro z
    simp only [q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [c, smul_eq_mul]
    ring
  have hT : ∀ᶠ z in 𝓝 ρ, u z = q.eval z + (z - ρ) ^ n * Fr (z - ρ) := by
    have ht : Tendsto (fun z : ℂ ↦ z - ρ) (𝓝 ρ) (𝓝 0) := by
      simpa using (continuous_sub_right ρ).tendsto ρ
    filter_upwards [ht.eventually hFr] with z hz
    simp only [u', sub_add_cancel] at hz
    rw [hz, hq, smul_eq_mul]
  let Pm : ℂ → ℂ := fun z ↦ (z - ρ) ^ m / (m.factorial : ℂ)
  have hf₀ne : ∀ᶠ z in 𝓝 ρ, f₀ z ≠ 0 := (hf₀d.continuous.continuousAt).eventually_ne hf₀ρ
  have hvd : Differentiable ℂ fun w ↦ f₀ w * q.eval w := hf₀d.mul (Polynomial.differentiable q)
  have hPmd : Differentiable ℂ Pm := by fun_prop
  have hDd : Differentiable ℂ fun w ↦ f₀ w * q.eval w - Pm w := hvd.sub hPmd
  have hD : (n : ℕ∞) ≤ analyticOrderAt (fun w ↦ f₀ w * q.eval w - Pm w) ρ := by
    rw [natCast_le_analyticOrderAt (hDd.analyticAt ρ)]
    refine ⟨fun z ↦ -(f₀ z * Fr (z - ρ)), ?_, ?_⟩
    · have h0 : AnalyticAt ℂ Fr ((fun z : ℂ ↦ z - ρ) ρ) := by simpa using hFra
      exact ((hf₀d.analyticAt ρ).mul
        (AnalyticAt.comp (g := Fr) (f := fun z : ℂ ↦ z - ρ) (x := ρ) h0 (by fun_prop))).neg
    · filter_upwards [hT, hf₀ne] with z hz hz0
      have hPm : Pm z = f₀ z * u z := by
        simp only [u, Pm]
        field_simp
      rw [hPm, hz, smul_eq_mul]
      ring
  refine ⟨f₀, n, q, hf₀d, hGfac, fun z k hk ↦ ?_⟩
  by_cases hz : z = ρ
  · subst hz
    have hkn : k < n := by
      rw [hn] at hk
      exact_mod_cast hk
    have e1 : iteratedDeriv k (fun w ↦ f₀ w * q.eval w) z =
        iteratedDeriv k Pm z + iteratedDeriv k (fun w ↦ f₀ w * q.eval w - Pm w) z := by
      rw [← iteratedDeriv_add hPmd.contDiff.contDiffAt hDd.contDiff.contDiffAt]
      congr 1
      funext w
      simp only [Pi.add_apply]
      ring
    have e2 : iteratedDeriv k Pm z = if k = m then 1 else 0 := by
      simp only [Pm]
      rw [iteratedDeriv_div_const (fun w : ℂ ↦ (w - z) ^ m) (m.factorial : ℂ)]
      simp only [iteratedDeriv_comp_sub_const (f := fun w : ℂ ↦ w ^ m), sub_self,
        iteratedDeriv_fun_pow_zero]
      split_ifs <;> simp [Nat.factorial_ne_zero]
    have e3 : iteratedDeriv k (fun w ↦ f₀ w * q.eval w - Pm w) z = 0 :=
      (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hDd.analyticAt z)).mp hD k hkn
    rw [e1, e2, e3, add_zero]
    simp
  · have hz' : (z, k) ≠ (ρ, m) := fun h ↦ hz (congrArg Prod.fst h)
    rw [if_neg hz']
    have hordz : analyticOrderAt G z = analyticOrderAt f₀ z := by
      rw [hordG, hpord, if_neg hz, Nat.cast_zero, zero_add]
    have hle' : analyticOrderAt f₀ z ≤ analyticOrderAt (fun w ↦ f₀ w * q.eval w) z := by
      rw [show (fun w ↦ f₀ w * q.eval w) = f₀ * fun w ↦ q.eval w from rfl,
        analyticOrderAt_mul (hf₀d.analyticAt z) ((Polynomial.differentiable q).analyticAt z)]
      exact le_self_add
    have hk' : ((k + 1 : ℕ) : ℕ∞) ≤ analyticOrderAt (fun w ↦ f₀ w * q.eval w) z :=
      (Order.add_one_le_of_lt (hordz ▸ hk)).trans hle'
    exact (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hvd.analyticAt z)).mp hk' k
      (Nat.lt_succ_self k)

/-- (B) Biorthogonal entire functions, as small as wanted on the half-radius disc. -/
private theorem entire_jet_biorthogonal (g : Entire) (hg : ∃ z, g.val z ≠ 0) (i : ℂ × ℕ)
    (hi : (i.2 : ℕ∞) < analyticOrderAt (g.val : ℂ → ℂ) i.1) (c : ℝ) :
    ∃ f : Entire,
      (∀ j : ℂ × ℕ, (j.2 : ℕ∞) < analyticOrderAt (g.val : ℂ → ℂ) j.1 →
        entireJet j.1 j.2 f = if j = i then 1 else 0) ∧
      ∀ z : ℂ, ‖z‖ < ‖i.1‖ / 2 → c * ‖f.val z‖ ≤ 1 := by
  have hgd : Differentiable ℂ (g.val : ℂ → ℂ) := g.property
  obtain ⟨f₀, n, q, hf₀d, hfac, hjet⟩ := exists_div_mul_polynomial_jets _ hgd hg i.1 i.2 hi
  have hvd : Differentiable ℂ fun w ↦ f₀ w * q.eval w := hf₀d.mul (Polynomial.differentiable q)
  let V : Entire := ⟨⟨fun w ↦ f₀ w * q.eval w, hvd.continuous⟩, hvd⟩
  have hVjet : ∀ j : ℂ × ℕ, (j.2 : ℕ∞) < analyticOrderAt (g.val : ℂ → ℂ) j.1 →
      entireJet j.1 j.2 V = if j = i then 1 else 0 := fun j hj ↦ by
    rw [entireJet_apply]
    change iteratedDeriv j.2 (fun w ↦ f₀ w * q.eval w) j.1 = _
    exact hjet j.1 j.2 hj
  have hV : ∀ z, z ≠ i.1 →
      analyticOrderAt (g.val : ℂ → ℂ) z ≤ analyticOrderAt (V.val : ℂ → ℂ) z := by
    intro z hz
    have hgeq : (g.val : ℂ → ℂ) = (fun w : ℂ ↦ (w - i.1) ^ n) * f₀ := funext hfac
    have hVeq : (V.val : ℂ → ℂ) = f₀ * fun w ↦ q.eval w := rfl
    have hpd : Differentiable ℂ fun w : ℂ ↦ (w - i.1) ^ n := by fun_prop
    rw [hgeq, hVeq, analyticOrderAt_mul (hpd.analyticAt z) (hf₀d.analyticAt z),
      analyticOrderAt_mul (hf₀d.analyticAt z) ((Polynomial.differentiable q).analyticAt z),
      (analyticOrderAt_eq_zero (f := fun w : ℂ ↦ (w - i.1) ^ n)).mpr
        (Or.inr (pow_ne_zero _ (sub_ne_zero.mpr hz))), zero_add]
    exact le_self_add
  rcases eq_or_ne i.1 0 with h0 | h0
  · refine ⟨V, hVjet, fun z hz ↦ ?_⟩
    rw [h0, norm_zero, zero_div] at hz
    exact absurd hz (not_lt.mpr (norm_nonneg z))
  have hpos : 0 < ‖i.1‖ := norm_pos_iff.mpr h0
  obtain ⟨P, hP⟩ := entire_approx_of_order_le g V hg (r := ‖i.1‖) (r' := ‖i.1‖ / 2)
    (by linarith)
    (fun z hz ↦ hV z (fun h ↦ by
      rw [h, mem_ball_zero_iff] at hz
      exact lt_irrefl _ hz))
    (ε := 1 / (|c| + 1)) (by positivity)
  refine ⟨V - g * P, fun j hj ↦ ?_, fun z hz ↦ ?_⟩
  · have h0' : entireJet j.1 j.2 (g * P) = 0 := by
      have hm := entireJet_mem_entireIdealAnnihilator g j.1 j.2 hj
      simp only [entireIdealAnnihilator, Submodule.mem_comap,
        Submodule.mem_dualAnnihilator] at hm
      exact hm (g * P) (Ideal.mem_span_singleton'.mpr ⟨P, mul_comm P g⟩)
    rw [map_sub, hVjet j hj, h0', sub_zero]
  · have h1 := hP z (mem_closedBall_zero_iff.mpr hz.le)
    change c * ‖V.val z - g.val z * P.val z‖ ≤ 1
    calc c * ‖V.val z - g.val z * P.val z‖
        ≤ |c| * (1 / (|c| + 1)) :=
          (mul_le_mul_of_nonneg_right (le_abs_self c) (norm_nonneg _)).trans
            (mul_le_mul_of_nonneg_left h1 (abs_nonneg c))
      _ ≤ 1 := by
          rw [mul_one_div, div_le_one (by positivity)]
          linarith
/-- A continuous functional on entire functions is controlled by a sup norm on a compact set. -/
private theorem entire_strongDual_bound (ℓ : StrongDual ℂ Entire) :
    ∃ K : Set ℂ, IsCompact K ∧ ∃ δ > 0, ∀ f : Entire,
      (∀ x ∈ K, ‖f.val x‖ < δ) → ‖ℓ f‖ < 1 := by
  have h0 : ℓ ⁻¹' Metric.ball 0 1 ∈ 𝓝 (0 : Entire) :=
    ℓ.continuous.continuousAt.preimage_mem_nhds (by
      rw [map_zero]
      exact Metric.ball_mem_nhds 0 one_pos)
  rw [nhds_subtype, mem_comap] at h0
  obtain ⟨t, ht, hts⟩ := h0
  rw [nhds_eq_comap_uniformity, mem_comap] at ht
  obtain ⟨X, hX, hXt⟩ := ht
  obtain ⟨⟨K, ε⟩, ⟨hK, hε⟩, hKX⟩ :=
    (Metric.uniformity_basis_dist.compactConvergenceUniformity (α := ℂ)).mem_iff.mp hX
  refine ⟨K, hK, ε, hε, fun f hf ↦ ?_⟩
  have hf' : f ∈ (Subtype.val ⁻¹' t : Set Entire) := hXt (hKX fun x hx ↦ by
    have := hf x hx
    simpa [dist_eq_norm] using this)
  simpa using hts hf'

/-- (C) Every functional killing `g · H(ℂ)` is a finite combination of jets. -/
private theorem entireIdealAnnihilator_le_span_jets (g : Entire) (hg : ∃ z, g.val z ≠ 0)
    (ℓ : StrongDual ℂ Entire) (hℓ : ℓ ∈ entireIdealAnnihilator g) :
    ∃ s : Finset (ℂ × ℕ), (∀ j ∈ s, (j.2 : ℕ∞) < analyticOrderAt (g.val : ℂ → ℂ) j.1) ∧
      ℓ ∈ Submodule.span ℂ ((fun j : ℂ × ℕ ↦ entireJet j.1 j.2) '' (s : Set (ℂ × ℕ))) := by
  obtain ⟨K, hK, δ, hδ, hKδ⟩ := entire_strongDual_bound ℓ
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  have hfin := entire_jetIndices_finite g hg (R + 1)
  refine ⟨hfin.toFinset, fun j hj ↦ (hfin.mem_toFinset.mp hj).1, ?_⟩
  have hℓ' : ∀ w : Entire, w ∈ Ideal.span ({g} : Set Entire) → ℓ w = 0 := by
    simp only [entireIdealAnnihilator, Submodule.mem_comap,
      Submodule.mem_dualAnnihilator] at hℓ
    exact fun w hw ↦ hℓ w hw
  have hker : ∀ f : Entire, (∀ j ∈ hfin.toFinset, entireJet j.1 j.2 f = 0) → ℓ f = 0 := by
    intro f hf
    have hord : ∀ z ∈ Metric.ball (0 : ℂ) (R + 1),
        analyticOrderAt (g.val : ℂ → ℂ) z ≤ analyticOrderAt (f.val : ℂ → ℂ) z := by
      intro z hz
      obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp
        (entire_analyticOrderAt_ne_top _ g.property hg z)
      rw [← hn, natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (entire_analyticAt f z)]
      intro i hi
      have h1 := hf (z, i) (hfin.mem_toFinset.mpr
        ⟨by rw [← hn]; exact_mod_cast hi, (mem_ball_zero_iff.mp hz).le⟩)
      rwa [entireJet_apply] at h1
    refine norm_le_zero_iff.mp (le_of_forall_pos_lt_add fun η hη ↦ ?_)
    obtain ⟨P, hP⟩ := entire_approx_of_order_le g f hg (r := R + 1) (r' := R) (by linarith)
      hord (ε := η * δ / 2) (by positivity)
    have hgP : ℓ (P * g) = 0 := hℓ' _ (Ideal.mem_span_singleton'.mpr ⟨P, rfl⟩)
    have hh : ∀ x ∈ K, ‖(((η : ℂ)⁻¹) • (f - P * g)).val x‖ < δ := by
      intro x hx
      have h1 := hP x (hR hx)
      change ‖(η : ℂ)⁻¹ * (f.val x - P.val x * g.val x)‖ < δ
      rw [norm_mul, norm_inv, Complex.norm_of_nonneg hη.le, mul_comm (P.val x)]
      calc η⁻¹ * ‖f.val x - g.val x * P.val x‖ ≤ η⁻¹ * (η * δ / 2) :=
            mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hη.le)
        _ < δ := by
            rw [show η⁻¹ * (η * δ / 2) = δ / 2 by field_simp]
            linarith
    have h1 := hKδ _ hh
    rw [map_smul, map_sub, hgP, sub_zero, smul_eq_mul, norm_mul, norm_inv,
      Complex.norm_of_nonneg hη.le, inv_mul_lt_iff₀ hη, mul_one] at h1
    rwa [zero_add]
  let L : hfin.toFinset → (Entire →ₗ[ℂ] ℂ) := fun j ↦
    ContinuousLinearMap.coeLM ℂ (entireJet j.1.1 j.1.2)
  have h := mem_span_of_iInf_ker_le_ker (L := L) (K := ContinuousLinearMap.coeLM ℂ ℓ) (by
    intro f hf
    simp only [Submodule.mem_iInf, LinearMap.mem_ker] at hf
    exact hker f fun j hj ↦ hf ⟨j, hj⟩)
  have hrange : range L = (ContinuousLinearMap.coeLM ℂ) ''
      ((fun j : ℂ × ℕ ↦ entireJet j.1 j.2) '' (hfin.toFinset : Set (ℂ × ℕ))) := by
    rw [Set.image_image, Set.image_eq_range]
    rfl
  rw [hrange, ← Submodule.map_span] at h
  obtain ⟨y, hy, hyℓ⟩ := Submodule.mem_map.mp h
  rwa [← ContinuousLinearMap.coe_injective hyℓ]
/-- (M1) Entire Schwartz–Bergman functions are stable under division by `(z - ρ) ^ n`. -/
private theorem schwartzBergman_univ_div_pow (H f₀ : ℂ → ℂ)
    (hH : H ∈ schwartzBergmanSubmodule (univ : Set ℝ)) (hf : Differentiable ℂ f₀) (ρ : ℂ)
    (n : ℕ) (h : ∀ z, H z = (z - ρ) ^ n * f₀ z) :
    f₀ ∈ schwartzBergmanSubmodule (univ : Set ℝ) := by
  refine ⟨fun z hz ↦ (hz (mem_univ _)).elim, hf.differentiableOn, fun a b hab hI N ↦ ?_⟩
  obtain ⟨A, hA⟩ := hH.2.2 a b hab hI N
  obtain ⟨B, hB⟩ := (isCompact_closedBall ρ 1).exists_bound_of_continuousOn
    (f := fun z : ℂ ↦ z ^ N * f₀ z) ((continuous_pow N).mul hf.continuous).continuousOn
  refine ⟨max A B, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  show ‖z ^ N * f₀ z‖ ≤ max A B
  by_cases hzρ : z ∈ Metric.closedBall ρ 1
  · have hb : ‖z ^ N * f₀ z‖ ≤ B := hB z hzρ
    exact hb.trans (le_max_right _ _)
  · have h1 : 1 ≤ ‖z - ρ‖ ^ n := by
      refine one_le_pow₀ ?_
      rw [Metric.mem_closedBall, dist_eq_norm] at hzρ
      exact (not_le.mp hzρ).le
    have hA' : ‖z ^ N * H z‖ ≤ A := hA ⟨z, hz, rfl⟩
    rw [h] at hA'
    refine le_trans ?_ (hA'.trans (le_max_left _ _))
    calc ‖z ^ N * f₀ z‖ ≤ ‖z - ρ‖ ^ n * ‖z ^ N * f₀ z‖ :=
          le_mul_of_one_le_left (norm_nonneg _) h1
      _ = ‖z ^ N * ((z - ρ) ^ n * f₀ z)‖ := by simp only [norm_mul, norm_pow]; ring

private theorem schwartzBergman_univ_mul_pow (f : ℂ → ℂ)
    (hf : f ∈ schwartzBergmanSubmodule (univ : Set ℝ)) (k : ℕ) :
    (fun z ↦ z ^ k * f z) ∈ schwartzBergmanSubmodule (univ : Set ℝ) := by
  refine ⟨fun z hz ↦ (hz (mem_univ _)).elim, ?_, fun a b hab hI N ↦ ?_⟩
  · exact (differentiable_pow k).differentiableOn.mul hf.2.1
  · obtain ⟨A, hA⟩ := hf.2.2 a b hab hI (N + k)
    refine ⟨A, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    have hA' : ‖z ^ (N + k) * f z‖ ≤ A := hA ⟨z, hz, rfl⟩
    show ‖z ^ N * (z ^ k * f z)‖ ≤ A
    rwa [← mul_assoc, ← pow_add]

/-- (M2) ... and under multiplication by polynomials. -/
private theorem schwartzBergman_univ_mul_polynomial (f : ℂ → ℂ)
    (hf : f ∈ schwartzBergmanSubmodule (univ : Set ℝ)) (q : Polynomial ℂ) :
    (fun z ↦ f z * q.eval z) ∈ schwartzBergmanSubmodule (univ : Set ℝ) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    have e : (fun z ↦ f z * (p + q).eval z) = (fun z ↦ f z * p.eval z) + fun z ↦ f z * q.eval z := by
      funext z; simp [mul_add]
    rw [e]; exact Submodule.add_mem _ hp hq
  | monomial k c =>
    have e : (fun z ↦ f z * (Polynomial.monomial k c).eval z) = c • fun z ↦ z ^ k * f z := by
      funext z; simp only [Polynomial.eval_monomial, Pi.smul_apply, smul_eq_mul]; ring
    rw [e]; exact Submodule.smul_mem _ c (schwartzBergman_univ_mul_pow f hf k)


/-- A continuous function that agrees near every point, off the point, with `P · L` inherits the
bound of `L` on an open set. -/
private theorem norm_le_of_eventuallyEq_nhdsNE (h P L : ℂ → ℂ) (hh : Continuous h)
    (hP : Continuous P) (hEv : ∀ z, h =ᶠ[𝓝[≠] z] fun s ↦ P s * L s) (C₀ : ℝ) (U : Set ℂ)
    (hU : IsOpen U) (hLU : ∀ s ∈ U, ‖L s‖ ≤ C₀) (z : ℂ) (hz : z ∈ U) :
    ‖h z‖ ≤ ‖P z‖ * C₀ := by
  have ht : Tendsto (fun s ↦ ‖h s‖ - ‖P s‖ * C₀) (𝓝[≠] z) (𝓝 (‖h z‖ - ‖P z‖ * C₀)) :=
    (((hh.norm.sub (hP.norm.mul continuous_const)).tendsto z)).mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ s in 𝓝[≠] z, ‖h s‖ - ‖P s‖ * C₀ ≤ 0 := by
    filter_upwards [hEv z, nhdsWithin_le_nhds (hU.mem_nhds hz)] with s hs hsU
    rw [hs, norm_mul, sub_nonpos]
    exact mul_le_mul_of_nonneg_left (hLU s hsU) (norm_nonneg _)
  exact sub_nonpos.mp (le_of_tendsto ht hev)

/-- The pole-removing polynomial grows at most polynomially. -/
private theorem norm_poleFactor_le (b : ℂ) (δ : ℕ) (s : ℂ) :
    ‖(s + b) ^ δ * (1 - s - b) ^ δ‖ ≤ (1 + ‖b‖) ^ (2 * δ) * (1 + ‖s‖) ^ (2 * δ) := by
  have h1 : ‖s + b‖ ≤ (1 + ‖b‖) * (1 + ‖s‖) := by
    nlinarith [norm_add_le s b, norm_nonneg s, norm_nonneg b]
  have h2 : ‖1 - s - b‖ ≤ (1 + ‖b‖) * (1 + ‖s‖) := by
    have : ‖1 - s - b‖ ≤ 1 + ‖s‖ + ‖b‖ := by
      calc ‖1 - s - b‖ ≤ ‖1 - s‖ + ‖b‖ := norm_sub_le _ _
        _ ≤ ‖(1 : ℂ)‖ + ‖s‖ + ‖b‖ := by gcongr; exact norm_sub_le _ _
        _ = 1 + ‖s‖ + ‖b‖ := by rw [norm_one]
    nlinarith [norm_nonneg s, norm_nonneg b]
  calc ‖(s + b) ^ δ * (1 - s - b) ^ δ‖ = ‖s + b‖ ^ δ * ‖1 - s - b‖ ^ δ := by
        rw [norm_mul, norm_pow, norm_pow]
    _ ≤ ((1 + ‖b‖) * (1 + ‖s‖)) ^ δ * ((1 + ‖b‖) * (1 + ‖s‖)) ^ δ :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h1 δ)
          (pow_le_pow_left₀ (norm_nonneg _) h2 δ) (by positivity) (by positivity)
    _ = _ := by rw [← pow_add, ← two_mul, mul_pow]

/-- Strip bound for the normal form of `(s + b)^δ (1 - s - b)^δ L(s)` when `L` is bounded at
large height on a slightly wider strip. -/
private theorem poleFactor_mul_strip_bound (L h : ℂ → ℂ) (b : ℂ) (δ : ℕ) (hh : Continuous h)
    (hEv : ∀ z, h =ᶠ[𝓝[≠] z] fun s ↦ (s + b) ^ δ * (1 - s - b) ^ δ * L s) (a c : ℝ)
    (hLb : L =O[comap (abs ∘ Complex.im) atTop ⊓ 𝓟 (Complex.re ⁻¹' Icc (a - 1) (c + 1))]
      fun _ ↦ (1 : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, z.re ∈ Icc a c → ‖h z‖ ≤ C * (1 + ‖z‖) ^ (2 * δ) := by
  obtain ⟨C₀, hC₀⟩ := hLb.bound
  rw [eventually_inf_principal, eventually_comap, eventually_atTop] at hC₀
  obtain ⟨T, hT⟩ := hC₀
  let U : Set ℂ := {s | T < |s.im| ∧ a - 1 < s.re ∧ s.re < c + 1}
  have hU : IsOpen U :=
    (isOpen_lt continuous_const (continuous_abs.comp Complex.continuous_im)).inter
      ((isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt Complex.continuous_re continuous_const))
  have hLU : ∀ s ∈ U, ‖L s‖ ≤ max C₀ 0 := by
    intro s hs
    have := hT |s.im| hs.1.le s rfl ⟨hs.2.1.le, hs.2.2.le⟩
    simp only [norm_one, mul_one] at this
    exact this.trans (le_max_left _ _)
  let K : ℝ := (1 + ‖b‖) ^ (2 * δ)
  let R : ℝ := |a| + |c| + T + 1
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn hh.continuousOn
  refine ⟨max (K * max C₀ 0) (max B 0), by positivity, fun z hz ↦ ?_⟩
  have hpow : 1 ≤ (1 + ‖z‖) ^ (2 * δ) := one_le_pow₀ (by linarith [norm_nonneg z])
  by_cases hzT : T + 1 ≤ |z.im|
  · have hzU : z ∈ U := ⟨by linarith, by linarith [hz.1], by linarith [hz.2]⟩
    have hP : Continuous fun s : ℂ ↦ (s + b) ^ δ * (1 - s - b) ^ δ := by fun_prop
    have h1 := norm_le_of_eventuallyEq_nhdsNE h (fun s ↦ (s + b) ^ δ * (1 - s - b) ^ δ) L hh hP
      hEv (max C₀ 0) U hU hLU z hzU
    calc ‖h z‖ ≤ ‖(z + b) ^ δ * (1 - z - b) ^ δ‖ * max C₀ 0 := h1
      _ ≤ (K * (1 + ‖z‖) ^ (2 * δ)) * max C₀ 0 :=
          mul_le_mul_of_nonneg_right (norm_poleFactor_le b δ z) (le_max_right _ _)
      _ = (K * max C₀ 0) * (1 + ‖z‖) ^ (2 * δ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · have hzR : z ∈ Metric.closedBall (0 : ℂ) R := by
      rw [mem_closedBall_zero_iff]
      have hre : |z.re| ≤ |a| + |c| := by
        rcases le_total 0 z.re with h0 | h0
        · rw [abs_of_nonneg h0]; linarith [hz.2, le_abs_self c, abs_nonneg a]
        · rw [abs_of_nonpos h0]; linarith [hz.1, neg_abs_le a, abs_nonneg c]
      linarith [Complex.norm_le_abs_re_add_abs_im z, not_le.mp hzT]
    calc ‖h z‖ ≤ max B 0 := (hB z hzR).trans (le_max_left _ _)
      _ = max B 0 * 1 := (mul_one _).symm
      _ ≤ max B 0 * (1 + ‖z‖) ^ (2 * δ) := mul_le_mul_of_nonneg_left hpow (le_max_right _ _)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- The reciprocal Euler factors are bounded on vertical strips. -/
private theorem norm_inv_finiteHeckeEulerFactor_le (χ : PontryaginDual (IdeleClassGroup (𝓞 F) F))
    (v : Primes) (a : ℝ) (s : ℂ) (hs : a ≤ s.re) :
    ‖(finiteHeckeEulerFactor χ v s)⁻¹‖ ≤ 1 + (v.asIdeal.absNorm : ℝ) ^ (-a) := by
  classical
  have hq : (1 : ℝ) < v.asIdeal.absNorm := by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v
  have hpos : (0 : ℝ) ≤ (v.asIdeal.absNorm : ℝ) ^ (-a) := by positivity
  unfold finiteHeckeEulerFactor
  split_ifs
  · rw [inv_inv]
    calc _ ≤ ‖(1 : ℂ)‖ + ‖(ideleClassNormTwist χ 0).localValue v *
          (v.asIdeal.absNorm : ℂ) ^ (-s)‖ := norm_sub_le _ _
      _ ≤ _ := by
        rw [norm_one, norm_mul, norm_ideleClassNormTwist_zero_localValue, one_mul,
          ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans hq),
          Complex.neg_re]
        gcongr
        exact hq.le
  · rw [inv_one, norm_one]; linarith
/-- Coordinates in a jet space against a biorthogonal family. -/
private theorem entireJetSpace_coord (ρ : ℂ) (n : ℕ) (f : Fin n → Entire)
    (hf : ∀ m m' : Fin n, entireJet ρ m' (f m) = if m' = m then 1 else 0)
    (a : StrongDual ℂ Entire) (ha : a ∈ entireJetSpace ρ n) :
    ∑ m : Fin n, a (f m) • entireJet ρ m = a := by
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨m', rfl⟩ := hx
    simp only [hf, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
  | zero => simp
  | add x y _ _ hx hy =>
    simp only [ContinuousLinearMap.add_apply, add_smul, Finset.sum_add_distrib, hx, hy]
  | smul c x _ hx =>
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, hx]

/-- A jet-space functional vanishes on a function whose jets there vanish. -/
private theorem entireJetSpace_apply_eq_zero (ρ : ℂ) (n : ℕ) (h : Entire)
    (hh : ∀ m : Fin n, entireJet ρ m h = 0) (a : StrongDual ℂ Entire)
    (ha : a ∈ entireJetSpace ρ n) : a h = 0 := by
  induction ha using Submodule.span_induction with
  | mem x hx => obtain ⟨m, rfl⟩ := hx; exact hh m
  | zero => rfl
  | add x y _ _ hx hy => simp [hx, hy]
  | smul c x _ hx => simp [hx]

private theorem natCast_lt_toNat (O : ℕ∞) (hO : O ≠ ⊤) (m : ℕ) (h : (m : ℕ∞) < O) :
    m < O.toNat := by
  lift O to ℕ using hO
  simpa using h

private theorem natCast_lt_of_lt_toNat (O : ℕ∞) (m : ℕ) (h : m < O.toNat) : (m : ℕ∞) < O := by
  cases O with
  | top => simp at h
  | coe k => simpa using h

private theorem entireJet_mem_entireJetSpace_toNat (O : ℂ → ℕ∞) (hO : ∀ z, O z ≠ ⊤)
    (i : {i : ℂ × ℕ // (i.2 : ℕ∞) < O i.1}) :
    entireJet i.1.1 i.1.2 ∈ entireJetSpace i.1.1 (O i.1.1).toNat :=
  Submodule.subset_span ⟨⟨i.1.2, natCast_lt_toNat _ (hO _) _ i.2⟩, rfl⟩

open Classical in
/-- Every element of the jet direct sum is the finite sum of its coordinates against a
biorthogonal family, over any large enough finite set of indices. -/
private theorem jetDirectSum_expansion (O : ℂ → ℕ∞) (hO : ∀ z, O z ≠ ⊤)
    (f : {i : ℂ × ℕ // (i.2 : ℕ∞) < O i.1} → Entire)
    (hf : ∀ i j : {i : ℂ × ℕ // (i.2 : ℕ∞) < O i.1},
      entireJet j.1.1 j.1.2 (f i) = if j = i then 1 else 0)
    (x : ⨁ ρ : {ρ : ℂ // 0 < O ρ}, ↥(entireJetSpace ρ.val (O ρ.val).toNat)) :
    ∃ I₀ : Finset {i : ℂ × ℕ // (i.2 : ℕ∞) < O i.1}, ∀ I, I₀ ⊆ I →
      x = ∑ i ∈ I, (DirectSum.toModule ℂ {ρ : ℂ // 0 < O ρ} (StrongDual ℂ Entire)
          (fun ρ ↦ (entireJetSpace ρ.val (O ρ.val).toNat).subtype) x) (f i) •
        DirectSum.lof ℂ {ρ : ℂ // 0 < O ρ} (fun ρ ↦ ↥(entireJetSpace ρ.val (O ρ.val).toNat))
          ⟨i.1.1, zero_le.trans_lt i.2⟩ ⟨_, entireJet_mem_entireJetSpace_toNat O hO i⟩ := by
  induction x using DirectSum.induction_on with
  | zero => exact ⟨∅, fun I _ ↦ by simp⟩
  | of ρ a =>
    let ι : Fin (O ρ.val).toNat → {i : ℂ × ℕ // (i.2 : ℕ∞) < O i.1} :=
      fun m ↦ ⟨(ρ.val, m.val), natCast_lt_of_lt_toNat _ _ m.2⟩
    have hι : Function.Injective ι := fun m m' h ↦ Fin.ext (by
      have := congrArg (fun i ↦ i.1.2) h
      simpa [ι] using this)
    refine ⟨Finset.univ.image ι, fun I hI ↦ ?_⟩
    rw [← DirectSum.lof_eq_of ℂ, DirectSum.toModule_lof]
    have hcoord := entireJetSpace_coord ρ.val (O ρ.val).toNat (fun m ↦ f (ι m))
      (fun m m' ↦ (hf (ι m) (ι m')).trans (if_congr hι.eq_iff rfl rfl)) a.val a.2
    symm
    rw [← Finset.sum_subset hI ?_, Finset.sum_image hι.injOn]
    · conv_rhs => rw [← Subtype.ext (show (∑ m : Fin (O ρ.val).toNat,
          a.val (f (ι m)) • (⟨entireJet ρ.val m, entireJet_mem_entireJetSpace_toNat O hO (ι m)⟩ :
            ↥(entireJetSpace ρ.val (O ρ.val).toNat))).val = a.val by
          rw [Submodule.coe_sum]; exact hcoord)]
      rw [map_sum]
      exact Finset.sum_congr rfl fun m _ ↦ by rw [LinearMap.map_smul]; rfl
    · intro i _ hi
      have hne : i.1.1 ≠ ρ.val := by
        intro he
        apply hi
        refine Finset.mem_image.mpr ⟨⟨i.1.2, natCast_lt_toNat _ (hO _) _ (he ▸ i.2)⟩,
          Finset.mem_univ _, ?_⟩
        apply Subtype.ext
        exact Prod.ext he.symm rfl
      have h0 : a.val (f i) = 0 := entireJetSpace_apply_eq_zero ρ.val _ (f i) (fun m ↦ by
        rw [show entireJet ρ.val m (f i) = entireJet (ι m).1.1 (ι m).1.2 (f i) from rfl,
          hf i (ι m), if_neg]
        intro h
        exact hne (congrArg (fun j ↦ j.1.1) h).symm) a.val a.2
      rw [Submodule.subtype_apply, h0, ← LinearMap.map_smul, zero_smul, LinearMap.map_zero]
  | add x y hx hy =>
    obtain ⟨I₁, h₁⟩ := hx
    obtain ⟨I₂, h₂⟩ := hy
    refine ⟨I₁ ∪ I₂, fun I hI ↦ ?_⟩
    simp only [map_add, add_apply, add_smul, Finset.sum_add_distrib]
    rw [← h₁ I (Finset.subset_union_left.trans hI), ← h₂ I (Finset.subset_union_right.trans hI)]

open Classical in
/-- Seminorm bound from the jet expansion. -/
private theorem jetDirectSum_seminorm_le (O : ℂ → ℕ∞) (hO : ∀ z, O z ≠ ⊤)
    (f : {i : ℂ × ℕ // (i.2 : ℕ∞) < O i.1} → Entire)
    (hf : ∀ i j : {i : ℂ × ℕ // (i.2 : ℕ∞) < O i.1},
      entireJet j.1.1 j.1.2 (f i) = if j = i then 1 else 0)
    (x : ⨁ ρ : {ρ : ℂ // 0 < O ρ}, ↥(entireJetSpace ρ.val (O ρ.val).toNat)) :
    letI instA : ∀ ρ : {ρ : ℂ // 0 < O ρ}, AddCommGroup ↥(entireJetSpace ρ.val (O ρ.val).toNat) :=
      fun ρ ↦ Submodule.addCommGroup _
    ∀ p : Seminorm ℂ (⨁ ρ : {ρ : ℂ // 0 < O ρ}, ↥(entireJetSpace ρ.val (O ρ.val).toNat)),
    ∃ I : Finset {i : ℂ × ℕ // (i.2 : ℕ∞) < O i.1},
      p x ≤ ∑ i ∈ I, ‖(DirectSum.toModule ℂ {ρ : ℂ // 0 < O ρ} (StrongDual ℂ Entire)
          (fun ρ ↦ (entireJetSpace ρ.val (O ρ.val).toNat).subtype) x) (f i)‖ *
        p (DirectSum.lof ℂ {ρ : ℂ // 0 < O ρ} (fun ρ ↦ ↥(entireJetSpace ρ.val (O ρ.val).toNat))
          ⟨i.1.1, zero_le.trans_lt i.2⟩ ⟨_, entireJet_mem_entireJetSpace_toNat O hO i⟩) := by
  intro p
  letI instA : ∀ ρ : {ρ : ℂ // 0 < O ρ}, AddCommGroup ↥(entireJetSpace ρ.val (O ρ.val).toNat) :=
    fun ρ ↦ Submodule.addCommGroup _
  obtain ⟨I, hI⟩ := jetDirectSum_expansion O hO f hf x
  refine ⟨I, ?_⟩
  conv_lhs => rw [hI I subset_rfl]
  refine (Finset.le_sum_of_subadditive p (map_zero p).le (map_add_le_add p) _ _).trans
    (le_of_eq (Finset.sum_congr rfl fun i _ ↦ map_smul_eq_mul _ _ _))

/-- Basic neighbourhoods of zero for the compact-open topology on entire functions. -/
private theorem entire_nhds_zero (V : Set Entire) (hV : V ∈ 𝓝 (0 : Entire)) :
    ∃ K : Set ℂ, IsCompact K ∧ ∃ ε > 0, ∀ f : Entire, (∀ x ∈ K, ‖f.val x‖ < ε) → f ∈ V := by
  rw [nhds_subtype, mem_comap] at hV
  obtain ⟨t, ht, hts⟩ := hV
  rw [nhds_eq_comap_uniformity, mem_comap] at ht
  obtain ⟨X, hX, hXt⟩ := ht
  obtain ⟨⟨K, ε⟩, ⟨hK, hε⟩, hKX⟩ :=
    (Metric.uniformity_basis_dist.compactConvergenceUniformity (α := ℂ)).mem_iff.mp hX
  refine ⟨K, hK, ε, hε, fun f hf ↦ ?_⟩
  have hf' : f ∈ (Subtype.val ⁻¹' t : Set Entire) := hXt (hKX fun x hx ↦ by
    have := hf x hx
    simpa [dist_eq_norm] using this)
  exact hts hf'

/-- Locally uniformly bounded families of entire functions are von Neumann bounded. -/
private theorem entire_isVonNBounded (S : Set Entire)
    (hS : ∀ R : ℝ, ∃ M : ℝ, ∀ f ∈ S, ∀ z ∈ Metric.closedBall (0 : ℂ) R, ‖f.val z‖ ≤ M) :
    Bornology.IsVonNBounded ℂ S := by
  intro V hV
  obtain ⟨K, hK, ε, hε, hKV⟩ := entire_nhds_zero V hV
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  obtain ⟨M, hM⟩ := hS R
  rw [absorbs_iff_norm]
  refine ⟨(|M| + 1) / ε, fun c hc f hf ↦ ?_⟩
  have hc0 : 0 < ‖c‖ := lt_of_lt_of_le (by positivity) hc
  have hc0' : c ≠ 0 := norm_pos_iff.mp hc0
  refine ⟨c⁻¹ • f, hKV _ fun x hx ↦ ?_, smul_inv_smul₀ hc0' f⟩
  have hfx := hM f hf x (hR hx)
  have e : ‖(c⁻¹ • f).val x‖ = ‖f.val x‖ / ‖c‖ := by
    rw [show (c⁻¹ • f).val x = c⁻¹ * f.val x from rfl, norm_mul, norm_inv]; ring
  rw [e, div_lt_iff₀ hc0]
  calc ‖f.val x‖ ≤ |M| := hfx.trans (le_abs_self M)
    _ < |M| + 1 := by linarith
    _ = ε * ((|M| + 1) / ε) := by field_simp
    _ ≤ ε * ‖c‖ := by gcongr

private theorem sum_half_pow_succ_le_one {ι : Type*} (s : Finset ι) (ν : ι → ℕ)
    (hν : Injective ν) : ∑ i ∈ s, (1 / 2 : ℝ) ^ (ν i + 1) ≤ 1 := by
  classical
  rw [← Finset.sum_image (f := fun k ↦ (1 / 2 : ℝ) ^ (k + 1)) hν.injOn]
  obtain ⟨N, hN⟩ := Finset.exists_nat_subset_range (s.image ν)
  calc ∑ k ∈ s.image ν, (1 / 2 : ℝ) ^ (k + 1) ≤ ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ (k + 1) :=
        Finset.sum_le_sum_of_subset_of_nonneg hN fun _ _ _ ↦ by positivity
    _ = (∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ k) * (1 / 2) := by
        rw [Finset.sum_mul]; simp only [pow_succ]
    _ ≤ 2 * (1 / 2) := by gcongr; exact sum_geometric_two_le N
    _ = 1 := by norm_num
open Classical in
/-- (E) Generic form of Theorem 8.1.4.3(1): the jet direct sum against a submodule of the
strong dual that the jets span finitely, given biorthogonal families small near the origin. -/
private theorem jetDirectSum_equiv (O : ℂ → ℕ∞) (hO : ∀ z, O z ≠ ⊤)
    (A : Submodule ℂ (StrongDual ℂ Entire))
    (hA : ∀ i : {i : ℂ × ℕ // (i.2 : ℕ∞) < O i.1}, entireJet i.1.1 i.1.2 ∈ A)
    (hB : ∀ (i : {i : ℂ × ℕ // (i.2 : ℕ∞) < O i.1}) (c : ℝ), ∃ f : Entire,
      (∀ j : ℂ × ℕ, (j.2 : ℕ∞) < O j.1 → entireJet j.1 j.2 f = if j = i.1 then 1 else 0) ∧
      ∀ z : ℂ, ‖z‖ < ‖i.1.1‖ / 2 → c * ‖f.val z‖ ≤ 1)
    (hC : ∀ ℓ ∈ A, ∃ s : Finset (ℂ × ℕ), (∀ j ∈ s, (j.2 : ℕ∞) < O j.1) ∧
      ℓ ∈ Submodule.span ℂ ((fun j : ℂ × ℕ ↦ entireJet j.1 j.2) '' (s : Set (ℂ × ℕ))))
    (hD : ∀ R : ℝ, {p : ℂ × ℕ | (p.2 : ℕ∞) < O p.1 ∧ ‖p.1‖ ≤ R}.Finite) :
    let Zeros := {ρ : ℂ // 0 < O ρ}
    let J (ρ : Zeros) := entireJetSpace ρ.val (O ρ.val).toNat
    letI instJetAddSec1b : ∀ ρ : Zeros, AddCommGroup ↥(J ρ) :=
      fun ρ ↦ Submodule.addCommGroup (J ρ)
    letI instJetModuleSec1b : ∀ ρ : Zeros, Module ℂ ↥(J ρ) :=
      fun ρ ↦ Submodule.module (J ρ)
    let inclusion := DirectSum.lof ℂ Zeros (fun ρ ↦ ↥(J ρ))
    letI instJetSumTopologySec1b : TopologicalSpace (⨁ ρ : Zeros, ↥(J ρ)) :=
      locallyConvexFinalTopology inclusion
    ∃ e : (⨁ ρ : Zeros, ↥(J ρ)) ≃L[ℂ] A,
      ∀ (ρ : Zeros) (a : ↥(J ρ)), (e (inclusion ρ a)).val = a.val := by
  intro Zeros J inclusion
  letI instA : ∀ ρ : Zeros, AddCommGroup ↥(J ρ) := fun ρ ↦ Submodule.addCommGroup (J ρ)
  letI instM : ∀ ρ : Zeros, Module ℂ ↥(J ρ) := fun ρ ↦ Submodule.module (J ρ)
  let D := ⨁ ρ : Zeros, ↥(J ρ)
  letI : TopologicalSpace D := locallyConvexFinalTopology inclusion
  let P : SeminormFamily ℂ D {p : Seminorm ℂ D // ∀ k, Continuous (p ∘ inclusion k)} :=
    Subtype.val
  have hP : WithSeminorms P := ⟨rfl⟩
  haveI : IsTopologicalAddGroup D := hP.isTopologicalAddGroup
  let T : D →ₗ[ℂ] StrongDual ℂ Entire := DirectSum.toModule ℂ Zeros _ fun ρ ↦ (J ρ).subtype
  have hT (ρ : Zeros) (a : ↥(J ρ)) : T (inclusion ρ a) = a.val :=
    DirectSum.toModule_lof (R := ℂ) (M := fun ρ : Zeros ↦ ↥(J ρ)) ρ a
  have hBf : ∀ c : {i : ℂ × ℕ // (i.2 : ℕ∞) < O i.1} → ℝ,
      ∃ f : {i : ℂ × ℕ // (i.2 : ℕ∞) < O i.1} → Entire,
      (∀ i j : {i : ℂ × ℕ // (i.2 : ℕ∞) < O i.1},
        entireJet j.1.1 j.1.2 (f i) = if j = i then 1 else 0) ∧
      ∀ i z, ‖z‖ < ‖i.1.1‖ / 2 → c i * ‖(f i).val z‖ ≤ 1 := by
    intro c
    choose f hf1 hf2 using fun i ↦ hB i (c i)
    exact ⟨f, fun i j ↦ (hf1 i j.1 j.2).trans (if_congr Subtype.ext_iff.symm rfl rfl), hf2⟩
  have hexp : ∀ (f : {i : ℂ × ℕ // (i.2 : ℕ∞) < O i.1} → Entire),
      (∀ i j : {i : ℂ × ℕ // (i.2 : ℕ∞) < O i.1},
        entireJet j.1.1 j.1.2 (f i) = if j = i then 1 else 0) → ∀ x : D,
      ∃ I₀ : Finset {i : ℂ × ℕ // (i.2 : ℕ∞) < O i.1}, ∀ I, I₀ ⊆ I →
        x = ∑ i ∈ I, (T x) (f i) • inclusion ⟨i.1.1, zero_le.trans_lt i.2⟩
          ⟨_, entireJet_mem_entireJetSpace_toNat O hO i⟩ :=
    fun f hf x ↦ jetDirectSum_expansion O hO f hf x
  have hJA : ∀ ρ : Zeros, J ρ ≤ A := fun ρ ↦ Submodule.span_le.mpr (by
    rintro _ ⟨m, rfl⟩
    exact hA ⟨(ρ.val, m.val), natCast_lt_of_lt_toNat _ _ m.2⟩)
  have hmem : ∀ x, T x ∈ A := by
    intro x
    induction x using DirectSum.induction_on with
    | zero => rw [map_zero]; exact A.zero_mem
    | of ρ a =>
      show T (inclusion ρ a) ∈ A
      rw [hT ρ a]
      exact hJA ρ a.2
    | add x y hx hy => rw [map_add]; exact A.add_mem hx hy
  obtain ⟨f₀, hf₀, -⟩ := hBf fun _ ↦ 0
  have hinj : Injective T := by
    refine (injective_iff_map_eq_zero T).mpr fun x hx ↦ ?_
    obtain ⟨I, hI⟩ := hexp f₀ hf₀ x
    rw [hI I subset_rfl, hx]
    simp
  have hsurj : ∀ ℓ ∈ A, ∃ x, T x = ℓ := by
    intro ℓ hℓ
    obtain ⟨s, hs, hℓs⟩ := hC ℓ hℓ
    have hle : Submodule.span ℂ ((fun j : ℂ × ℕ ↦ entireJet j.1 j.2) '' (s : Set (ℂ × ℕ))) ≤
        LinearMap.range T := by
      rw [Submodule.span_le]
      rintro _ ⟨j, hj, rfl⟩
      exact ⟨inclusion ⟨j.1, zero_le.trans_lt (hs j hj)⟩
        ⟨_, entireJet_mem_entireJetSpace_toNat O hO ⟨j, hs j hj⟩⟩, hT _ _⟩
    exact hle hℓs
  letI instAA : AddCommGroup A := A.addCommGroup
  letI instAM : Module ℂ A := A.module
  let e₀ : D ≃ₗ[ℂ] A :=
    LinearEquiv.ofBijective (T.codRestrict _ hmem)
      ⟨fun x y h ↦ hinj (congrArg Subtype.val h), fun ℓ ↦ by
        obtain ⟨x, hx⟩ := hsurj ℓ.val ℓ.property
        exact ⟨x, Subtype.ext hx⟩⟩
  haveI := isUniformAddGroup_continuousMap ℂ ℂ
  haveI : IsUniformAddGroup Entire :=
    inferInstanceAs (IsUniformAddGroup entireContinuousMapSubalgebra.toSubring.toAddSubgroup)
  letI : PolynormableSpace ℂ (StrongDual ℂ Entire) :=
    uniformConvergenceCLM_polynormable (F := ℂ) {B : Set Entire | Bornology.IsVonNBounded ℂ B}
      (fun _ h ↦ h) (by rw [Bornology.sUnion_isVonNBounded_eq_univ, Submodule.span_univ]; simp)
  have hTc : Continuous T := by
    refine WithSeminorms.continuous_of_continuous_comp
      (PolynormableSpace.withSeminorms ℂ (StrongDual ℂ Entire)) T fun q ↦ ?_
    refine hP.continuous_seminorm ⟨q.1.comp T, fun k ↦ ?_⟩
    have e : (q.1.comp T) ∘ inclusion k = q.1 ∘ Subtype.val := funext fun a ↦ by
      simp only [Function.comp_apply, Seminorm.comp_apply, hT]
    rw [e]
    exact q.2.comp continuous_subtype_val
  have hcont : Continuous e₀ := continuous_induced_rng.2 hTc
  have hcountable : Countable {i : ℂ × ℕ // (i.2 : ℕ∞) < O i.1} := by
    have e : {i : ℂ × ℕ | (i.2 : ℕ∞) < O i.1} =
        ⋃ n : ℕ, {p : ℂ × ℕ | (p.2 : ℕ∞) < O p.1 ∧ ‖p.1‖ ≤ n} := by
      ext p
      simp only [mem_setOf_eq, mem_iUnion]
      exact ⟨fun h ↦ ⟨⌈‖p.1‖⌉₊, h, Nat.le_ceil _⟩, fun ⟨_, h, _⟩ ↦ h⟩
    have hc : {i : ℂ × ℕ | (i.2 : ℕ∞) < O i.1}.Countable := by
      rw [e]; exact countable_iUnion fun n ↦ (hD n).countable
    exact hc.to_subtype
  obtain ⟨ν, hν⟩ := exists_injective_nat {i : ℂ × ℕ // (i.2 : ℕ∞) < O i.1}
  let v : {i : ℂ × ℕ // (i.2 : ℕ∞) < O i.1} → D := fun i ↦
    inclusion ⟨i.1.1, zero_le.trans_lt i.2⟩ ⟨_, entireJet_mem_entireJetSpace_toNat O hO i⟩
  have key : ∀ p : Seminorm ℂ D, Continuous (p.comp e₀.symm.toLinearMap) := by
    intro p
    let c : {i : ℂ × ℕ // (i.2 : ℕ∞) < O i.1} → ℝ := fun i ↦ 2 ^ (ν i + 1) * (p (v i) + 1)
    have hc : ∀ i, 0 < c i := fun i ↦ by positivity
    obtain ⟨f, hf, hfs⟩ := hBf c
    obtain ⟨b, hb⟩ : ∃ b : {i : ℂ × ℕ // (i.2 : ℕ∞) < O i.1} → Entire,
        ∀ i, b i = ((c i : ℝ) : ℂ) • f i := ⟨_, fun _ ↦ rfl⟩
    have hbval : ∀ i z, (b i).val z = (c i : ℂ) * (f i).val z := fun i z ↦ by rw [hb]; rfl
    have hbd : Bornology.IsVonNBounded ℂ (range b) := by
      apply entire_isVonNBounded
      intro R
      have hfin := (hD (2 * R)).preimage
        (f := (Subtype.val : {i : ℂ × ℕ // (i.2 : ℕ∞) < O i.1} → ℂ × ℕ)) Subtype.val_injective.injOn
      choose M hM using fun i : {i : ℂ × ℕ // (i.2 : ℕ∞) < O i.1} ↦
        (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn
          (b i).val.continuous.continuousOn
      have hMs : 0 ≤ ∑ j ∈ hfin.toFinset, |M j| := Finset.sum_nonneg fun j _ ↦ abs_nonneg _
      refine ⟨1 + ∑ i ∈ hfin.toFinset, |M i|, ?_⟩
      rintro _ ⟨i, rfl⟩ z hz
      by_cases hi : ‖i.1.1‖ ≤ 2 * R
      · have hi' : i ∈ hfin.toFinset := hfin.mem_toFinset.mpr ⟨i.2, hi⟩
        calc ‖(b i).val z‖ ≤ M i := hM i z hz
          _ ≤ |M i| := le_abs_self _
          _ ≤ ∑ j ∈ hfin.toFinset, |M j| :=
              Finset.single_le_sum (f := fun j ↦ |M j|) (fun j _ ↦ abs_nonneg (M j)) hi'
          _ ≤ _ := by linarith
      · have hz' : ‖z‖ < ‖i.1.1‖ / 2 := by
          rw [mem_closedBall_zero_iff] at hz; linarith [not_le.mp hi]
        have h1 := hfs i z hz'
        rw [hbval, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hc i)]
        linarith
    have hW : {ℓ : StrongDual ℂ Entire | ∀ x ∈ range b, ℓ x ∈ Metric.ball (0 : ℂ) 1} ∈
        𝓝 (0 : StrongDual ℂ Entire) :=
      (ContinuousLinearMap.hasBasis_nhds_zero).mem_of_mem
        (i := (range b, Metric.ball (0 : ℂ) 1)) ⟨hbd, Metric.ball_mem_nhds 0 one_pos⟩
    have hWA : Subtype.val ⁻¹'
        {ℓ : StrongDual ℂ Entire | ∀ x ∈ range b, ℓ x ∈ Metric.ball (0 : ℂ) 1} ∈ 𝓝 (0 : A) :=
      continuous_subtype_val.continuousAt.preimage_mem_nhds hW
    refine Seminorm.continuous' (r := 1) (Filter.mem_of_superset hWA ?_)
    intro ℓ hℓ
    rw [Seminorm.mem_closedBall_zero, Seminorm.comp_apply]
    have hTx : T (e₀.symm ℓ) = ℓ.val := congrArg Subtype.val (e₀.apply_symm_apply ℓ)
    obtain ⟨I, hI⟩ := jetDirectSum_seminorm_le O hO f hf (e₀.symm ℓ) p
    rw [LinearEquiv.coe_coe]
    refine hI.trans (le_trans (Finset.sum_le_sum fun i _ ↦ ?_) (sum_half_pow_succ_le_one I ν hν))
    show ‖(T (e₀.symm ℓ)) (f i)‖ * p (v i) ≤ _
    rw [hTx]
    have hlt0 : (ℓ : StrongDual ℂ Entire) (b i) ∈ Metric.ball (0 : ℂ) 1 := hℓ (b i) ⟨i, rfl⟩
    have hlt : ‖ℓ.val (b i)‖ < 1 := mem_ball_zero_iff.mp hlt0
    have hbi : ℓ.val (b i) = (c i : ℂ) * ℓ.val (f i) := by
      rw [hb]; exact (ℓ.val).map_smul ((c i : ℝ) : ℂ) (f i)
    rw [hbi, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hc i)] at hlt
    have h2 : (0 : ℝ) < 2 ^ (ν i + 1) := by positivity
    show ‖ℓ.val (f i)‖ * p (v i) ≤ _
    calc ‖ℓ.val (f i)‖ * p (v i) ≤ ‖ℓ.val (f i)‖ * (p (v i) + 1) := by
          gcongr; linarith
      _ = (c i * ‖ℓ.val (f i)‖) / 2 ^ (ν i + 1) := by
          simp only [c]; field_simp
      _ ≤ 1 / 2 ^ (ν i + 1) := by gcongr
      _ = (1 / 2) ^ (ν i + 1) := (one_div_pow _ _).symm
  have hcontinv : Continuous e₀.symm :=
    WithSeminorms.continuous_of_continuous_comp hP e₀.symm.toLinearMap fun p ↦ key p.1
  exact ⟨{ e₀ with continuous_toFun := hcont, continuous_invFun := hcontinv },
    fun ρ a ↦ hT ρ a⟩

variable (χ : PontryaginDual (IdeleClassGroup (𝓞 F) F))
  (τ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 F) F) (hτ : RightInverse τ (ideleNorm F))
  (L : ℂ → ℂ) (hL : MeromorphicNFOn L univ) (hEq : ∀ s : halfPlane, L s = completedHeckeL χ s)

/-- The regularized completed generator is nonzero somewhere in the right half-plane. -/
private theorem spectralAnnihilator_directSum_nonzero
    {F : Type*} [Field F] [NumberField F]
    (χ : PontryaginDual (IdeleClassGroup (𝓞 F) F))
    (τ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 F) F) (hτ : RightInverse τ (ideleNorm F))
    (L : ℂ → ℂ) (hL : MeromorphicNFOn L univ)
    (hEq : ∀ s : halfPlane, L s = completedHeckeL χ s) :
    ∃ z, (regularizedCompletedHeckeL χ τ hτ L hL hEq).val z ≠ 0 := by
  classical
  let x₀ := (existsUnique_ideleNormSection_character_phase χ τ hτ).exists.choose
  let b := (x₀ : ℂ) * Complex.I
  let δ : ℕ := if χ.toMonoidHom.comp (ideleClassNorm F).ker.subtype = 1 then 1 else 0
  let φ : ℂ → ℂ := fun s ↦ (s + b) ^ δ * (1 - s - b) ^ δ * L s
  have hreg : ((regularizedCompletedHeckeL χ τ hτ L hL hEq).val : ℂ → ℂ) =
      toMeromorphicNFOn φ univ := rfl
  have hφm : MeromorphicOn φ univ := fun s hs ↦
    ((by fun_prop : AnalyticAt ℂ (fun s : ℂ ↦ (s + b) ^ δ * (1 - s - b) ^ δ) s).meromorphicAt).mul
      (hL.meromorphicOn s hs)
  have heq := hφm.toMeromorphicNFOn_eq_self_on_nhdsNE (mem_univ (2 : ℂ))
  have hhalf : ∀ᶠ s in 𝓝[≠] (2 : ℂ), 1 < s.re :=
    nhdsWithin_le_nhds ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by norm_num))
  obtain ⟨s, hs1, hs2⟩ := (heq.and hhalf).exists
  refine ⟨s, ?_⟩
  rw [hreg, hs1]
  have hb : b.re = 0 := by simp [b]
  have hLs : L s = heckeGammaFactor χ s * finiteHeckeL χ ⟨s, hs2⟩ := hEq ⟨s, hs2⟩
  refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ ?_) (pow_ne_zero _ ?_)) ?_
  · intro h
    have := congrArg Complex.re h
    simp only [Complex.add_re, hb, Complex.zero_re] at this
    linarith
  · intro h
    have := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.one_re, hb, Complex.zero_re] at this
    linarith
  · rw [hLs]
    exact mul_ne_zero (heckeGammaFactor_ne_zero_of_re_pos χ (by linarith))
      (finiteHeckeL_ne_zero_of_one_lt_re χ ⟨s, hs2⟩)

/-- Removing two simple poles preserves every positive order and removes exactly the
negative orders at the two canceled points. -/
private theorem spectralAnnihilator_directSum_regularized_orders
    (L : ℂ → ℂ) (hL : MeromorphicNFOn L univ) (b : ℂ) (δ : ℕ)
    (hδ : δ = 0 ∨ δ = 1) (g : Entire)
    (hg : (g.val : ℂ → ℂ) =
      toMeromorphicNFOn (fun z ↦ (z + b) ^ δ * (1 - z - b) ^ δ * L z) univ)
    (hg0 : ∃ z, g.val z ≠ 0)
    (hpoles : δ = 1 → g.val (-b) ≠ 0 ∧ g.val (1 - b) ≠ 0) :
    ∀ z : ℂ,
      analyticOrderAt (g.val : ℂ → ℂ) z =
        ((meromorphicOrderAt L z).untop₀.toNat : ℕ∞) ∧
      (0 < analyticOrderAt (g.val : ℂ → ℂ) z ↔ 0 < meromorphicOrderAt L z) := by
  have hrel (z : ℂ) :
      meromorphicOrderAt (g.val : ℂ → ℂ) z = meromorphicOrderAt L z ∨
        (analyticOrderAt (g.val : ℂ → ℂ) z = 0 ∧ meromorphicOrderAt L z = -1) := by
    rcases hδ with hδ | hδ
    · subst δ
      left
      have he : (g.val : ℂ → ℂ) = L := by
        simpa only [pow_zero, one_mul, toMeromorphicNFOn_eq_self.mpr hL] using hg
      rw [he]
    · subst δ
      let P : ℂ → ℂ := fun w ↦ (w + b) * (1 - w - b)
      have hP (w : ℂ) : AnalyticAt ℂ P w := by dsimp only [P]; fun_prop
      have hPL : MeromorphicOn (P * L) univ := fun w hw ↦
        (hP w).meromorphicAt.mul (hL hw).meromorphicAt
      have hg' : (g.val : ℂ → ℂ) = toMeromorphicNFOn (P * L) univ := by
        simpa only [P, Pi.mul_def, pow_one] using hg
      have hord : meromorphicOrderAt (g.val : ℂ → ℂ) z =
          meromorphicOrderAt P z + meromorphicOrderAt L z := by
        rw [hg', meromorphicOrderAt_toMeromorphicNFOn hPL (mem_univ z),
          meromorphicOrderAt_mul (hP z).meromorphicAt (hL (mem_univ z)).meromorphicAt]
      by_cases hz : z = -b ∨ z = 1 - b
      · right
        have hgz : g.val z ≠ 0 := by
          rcases hz with rfl | rfl
          · exact (hpoles rfl).1
          · exact (hpoles rfl).2
        have hzero : analyticOrderAt (g.val : ℂ → ℂ) z = 0 :=
          analyticOrderAt_eq_zero.mpr (.inr hgz)
        have hPzero : P z = 0 := by rcases hz with rfl | rfl <;> dsimp only [P] <;> ring
        have hder : HasDerivAt P ((1 - z - b) - (z + b)) z := by
          simpa [P, sub_eq_add_neg] using ((hasDerivAt_id z).add_const b).fun_mul
            (((hasDerivAt_const z (1 : ℂ)).fun_sub (hasDerivAt_id z)).sub_const b)
        have hderne : deriv P z ≠ 0 := by
          rw [hder.deriv]
          rcases hz with rfl | rfl <;> ring_nf <;> norm_num
        have hPone : analyticOrderAt P z = 1 :=
          (hP z).analyticOrderAt_eq_one_of_zero_deriv_ne_zero hPzero hderne
        rw [(entire_analyticAt g z).meromorphicOrderAt_eq, hzero,
          (hP z).meromorphicOrderAt_eq, hPone] at hord
        norm_num only [ENat.map_zero, ENat.map_one] at hord
        refine ⟨hzero, ?_⟩
        generalize meromorphicOrderAt L z = o at hord ⊢
        cases o with
        | top => simp at hord
        | coe k =>
          have hk : (0 : ℤ) = 1 + k := by exact_mod_cast hord
          have he : k = -1 := by omega
          rw [he]
          norm_num
      · left
        have hPne : P z ≠ 0 := by
          apply mul_ne_zero
          · exact fun h ↦ hz (.inl (eq_neg_of_add_eq_zero_left h))
          · intro h
            apply hz (.inr ?_)
            linear_combination -h
        rw [(hP z).meromorphicOrderAt_eq,
          analyticOrderAt_eq_zero.mpr (.inr hPne)] at hord
        simpa only [ENat.map_zero, Nat.cast_zero, WithTop.coe_zero, zero_add] using hord
  intro z
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp
    (entire_analyticOrderAt_ne_top (g.val : ℂ → ℂ) g.property hg0 z)
  have hm := (entire_analyticAt g z).meromorphicOrderAt_eq
  rw [← hn] at hm
  simp only [ENat.map_natCast] at hm
  rcases hrel z with he | ⟨hzero, hpole⟩
  · have hLz : meromorphicOrderAt L z = ((n : ℤ) : WithTop ℤ) := he.symm.trans hm
    rw [hLz, ← hn]
    simp
  · rw [hzero, hpole]
    norm_num


open Classical in
/-- Paper: Theorem 8.1.4.2(1), pp. 415–416.
The strong annihilator of the regularized Hecke ideal is the locally convex direct
sum of the jet spaces of the completed Hecke zeros. -/
theorem spectralAnnihilator_directSum :
    let Λ := regularizedCompletedHeckeL χ τ hτ L hL hEq
    let Zeros := {ρ : ℂ // 0 < meromorphicOrderAt L ρ}
    let J (ρ : Zeros) := entireJetSpace ρ.val (meromorphicOrderAt L ρ.val).untop₀.toNat
    letI instJetAddSec1b : ∀ ρ : Zeros, AddCommGroup ↥(J ρ) :=
      fun ρ ↦ Submodule.addCommGroup (J ρ)
    letI instJetModuleSec1b : ∀ ρ : Zeros, Module ℂ ↥(J ρ) :=
      fun ρ ↦ Submodule.module (J ρ)
    let inclusion := DirectSum.lof ℂ Zeros (fun ρ ↦ ↥(J ρ))
    letI instJetSumTopologySec1b : TopologicalSpace (⨁ ρ : Zeros, ↥(J ρ)) :=
      locallyConvexFinalTopology inclusion
    ∃ e : (⨁ ρ : Zeros, ↥(J ρ)) ≃L[ℂ] entireIdealAnnihilator Λ,
      ∀ (ρ : Zeros) (a : ↥(J ρ)), (e (inclusion ρ a)).val = a.val := by
  classical
  let g := regularizedCompletedHeckeL χ τ hτ L hL hEq
  let x₀ := (existsUnique_ideleNormSection_character_phase χ τ hτ).exists.choose
  let b := (x₀ : ℂ) * Complex.I
  let δ : ℕ := if χ.toMonoidHom.comp (ideleClassNorm F).ker.subtype = 1 then 1 else 0
  have hg0 : ∃ z, g.val z ≠ 0 :=
    spectralAnnihilator_directSum_nonzero χ τ hτ L hL hEq
  have hδ : δ = 0 ∨ δ = 1 := by
    dsimp only [δ]
    split_ifs <;> simp
  have hpoles : δ = 1 → g.val (-b) ≠ 0 ∧ g.val (1 - b) ≠ 0 := by
    intro hδ1
    have hχ : χ.toMonoidHom.comp (ideleClassNorm F).ker.subtype = 1 := by
      by_contra h
      simp only [δ, ite_eq_right h] at hδ1
      exact zero_ne_one hδ1
    exact regularizedCompletedHeckeL_ne_zero_at_canceled_poles χ τ hτ L hL hEq hχ
  have ho := spectralAnnihilator_directSum_regularized_orders L hL b δ hδ g rfl hg0 hpoles
  have he := jetDirectSum_equiv (fun z ↦ analyticOrderAt (g.val : ℂ → ℂ) z)
    (entire_analyticOrderAt_ne_top (g.val : ℂ → ℂ) g.property hg0)
    (entireIdealAnnihilator g)
    (fun i ↦ entireJet_mem_entireIdealAnnihilator g i.1.1 i.1.2 i.2)
    (fun i c ↦ entire_jet_biorthogonal g hg0 i.1 i.2 c)
    (entireIdealAnnihilator_le_span_jets g hg0)
    (entire_jetIndices_finite g hg0)
  have hpos : (fun z : ℂ ↦ 0 < analyticOrderAt (g.val : ℂ → ℂ) z) =
      (fun z : ℂ ↦ 0 < meromorphicOrderAt L z) :=
    funext fun z ↦ propext (ho z).2
  have hord : analyticOrderAt (g.val : ℂ → ℂ) =
      (fun z : ℂ ↦ ((meromorphicOrderAt L z).untop₀.toNat : ℕ∞)) :=
    funext fun z ↦ (ho z).1
  dsimp only at he
  rw [hpos] at he
  rw [hord] at he
  simp only [ENat.toNat_natCast] at he
  convert he using 1
  rfl

/-- On a strip, a Schwartz–Bergman function is bounded by its bounds on the two boundary
lines (Phragmén–Lindelöf). -/
private theorem exists_schwartzBergman_entireInclusion_strip_bound (f : SchwartzBergman (univ : Set ℝ)) (R : ℝ) (hR : 0 < R)
    (C : ℝ) (hl : ∀ y : ℝ, ‖f.val ((-R : ℝ) + y * Complex.I)‖ ≤ C)
    (hr : ∀ y : ℝ, ‖f.val ((R : ℝ) + y * Complex.I)‖ ≤ C) (z : ℂ) (hz : ‖z‖ ≤ R) :
    ‖f.val z‖ ≤ C := by
  have hd : Differentiable ℂ f.val := fun w ↦
    (f.property.2.1 w (by simp)).differentiableAt (by simp)
  obtain ⟨M, hM⟩ := f.property.2.2 (-R) R (by linarith) (subset_univ _) 0
  have hre : |z.re| ≤ R := (Complex.abs_re_le_norm z).trans hz
  refine PhragmenLindelof.vertical_strip (a := -R) (b := R) hd.diffContOnCl
    ⟨0, by have : 0 < R - -R := by linarith
           positivity, 0, ?_⟩ ?_ ?_ (by linarith [neg_abs_le z.re]) (le_of_abs_le hre)
  · refine Asymptotics.IsBigO.of_bound M (eventually_inf_principal.2 (Eventually.of_forall ?_))
    intro w hw
    have := hM ⟨w, ⟨hw.1.le, hw.2.le⟩, rfl⟩
    simpa using this
  · intro w hw
    have := hl w.im
    rwa [← hw, Complex.re_add_im] at this
  · intro w hw
    have := hr w.im
    rwa [← hw, Complex.re_add_im] at this


private theorem exists_schwartzBergman_entireInclusion_tendsto_zero (R : ℝ) (hR : 0 < R) :
    ∀ ε > 0, ∀ᶠ f : SchwartzBergman (univ : Set ℝ) in 𝓝 0, ∀ z : ℂ, ‖z‖ ≤ R → ‖f.val z‖ < ε := by
  obtain ⟨T, hT, hTe⟩ := schwartzBergman_schwartzLine_topology (univ : Set ℝ) isOpen_univ
    ordConnected_univ univ_nonempty
  let a : (univ : Set ℝ) := ⟨-R, trivial⟩
  let b : (univ : Set ℝ) := ⟨R, trivial⟩
  let q : SchwartzBergman (univ : Set ℝ) → ℝ := fun f ↦
    SchwartzMap.seminorm ℂ 0 0 (T f a) + SchwartzMap.seminorm ℂ 0 0 (T f b)
  have hsc := (schwartz_withSeminorms ℂ ℝ ℂ).continuous_seminorm (0, 0)
  have hq : Continuous q :=
    (hsc.comp ((continuous_apply a).comp hTe.continuous)).add
      (hsc.comp ((continuous_apply b).comp hTe.continuous))
  have hT0 (c : (univ : Set ℝ)) : T 0 c = 0 := by
    ext x
    rw [hT]
    simp [weightedVerticalTrace]
    rfl
  have hq0 : q 0 = 0 := by simp [q, hT0]
  intro ε hε
  have hev : ∀ᶠ f in 𝓝 (0 : SchwartzBergman (univ : Set ℝ)), q f < ε :=
    (hq.tendsto 0) (by rw [hq0]; exact Iio_mem_nhds hε)
  filter_upwards [hev] with f hf z hz
  refine lt_of_le_of_lt (exists_schwartzBergman_entireInclusion_strip_bound f R hR (q f) (fun y ↦ ?_) (fun y ↦ ?_) z hz) hf
  · have h1 := SchwartzMap.norm_le_seminorm ℂ (T f a) y
    have h2 : 0 ≤ SchwartzMap.seminorm ℂ 0 0 (T f b) := apply_nonneg _ _
    rw [hT] at h1
    simp only [weightedVerticalTrace, pow_zero, one_mul] at h1
    exact h1.trans (le_add_of_nonneg_right h2)
  · have h1 := SchwartzMap.norm_le_seminorm ℂ (T f b) y
    have h2 : 0 ≤ SchwartzMap.seminorm ℂ 0 0 (T f a) := apply_nonneg _ _
    rw [hT] at h1
    simp only [weightedVerticalTrace, pow_zero, one_mul] at h1
    exact h1.trans (le_add_of_nonneg_left h2)

private theorem exists_schwartzBergman_entireInclusion_continuousMap :
    ∃ i : SchwartzBergman (univ : Set ℝ) →L[ℂ] C(ℂ, ℂ),
      ∀ (f : SchwartzBergman (univ : Set ℝ)) (z : ℂ), i f z = f.val z := by
  have hd (f : SchwartzBergman (univ : Set ℝ)) : Differentiable ℂ f.val := fun w ↦
    (f.property.2.1 w (by simp)).differentiableAt (by simp)
  let L : SchwartzBergman (univ : Set ℝ) →ₗ[ℂ] C(ℂ, ℂ) :=
    { toFun f := ⟨f.val, (hd f).continuous⟩
      map_add' _ _ := by ext; rfl
      map_smul' _ _ := by ext; rfl }
  have hL : Continuous L := by
    refine continuous_of_continuousAt_zero L.toAddMonoidHom ?_
    change Tendsto L (𝓝 0) (𝓝 (L 0))
    rw [map_zero, ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn]
    intro K hK
    obtain ⟨R, hR, hKR⟩ := hK.isBounded.subset_closedBall_lt 0 0
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [exists_schwartzBergman_entireInclusion_tendsto_zero R hR ε hε] with f hf z hz
    have hz' : ‖z‖ ≤ R := by simpa using hKR hz
    change dist 0 (f.val z) < ε
    rw [dist_zero_left]
    exact hf z hz'
  exact ⟨⟨L, hL⟩, fun _ _ ↦ rfl⟩

/-- Paper: Theorem 8.1.4.2(2), p. 415.
An entire Schwartz–Bergman function includes continuously into the compact-open space
by keeping its value at each point. -/
theorem exists_schwartzBergman_entireInclusion :
    ∃ i : Aℂ →L[ℂ] Entire, ∀ (f : Aℂ) (z : ℂ), (i f).val z = f.val z := by
  obtain ⟨i, hi⟩ := exists_schwartzBergman_entireInclusion_continuousMap
  have hd (f : Aℂ) : i f ∈ entireContinuousMapSubalgebra := by
    have h : (i f : ℂ → ℂ) = f.val := funext (hi f)
    change Differentiable ℂ (i f : ℂ → ℂ)
    rw [h]
    exact fun w ↦ (f.property.2.1 w (by simp)).differentiableAt (by simp)
  exact ⟨{ toFun := fun f ↦ ⟨i f, hd f⟩
           map_add' := fun f g ↦ Subtype.ext (i.map_add f g)
           map_smul' := fun c f ↦ Subtype.ext (i.map_smul c f)
           cont := continuous_induced_rng.2 i.continuous }, hi⟩

/-- Paper: Theorem 8.1.4.2(2), pp. 415–416. The canonical map includes entire
Schwartz–Bergman functions into the compact-open space of entire functions. -/
def schwartzBergmanEntireInclusion : Aℂ →L[ℂ] Entire :=
  exists_schwartzBergman_entireInclusion.choose

/-- Paper: Theorem 8.1.4.2(2), p. 415. Inclusion preserves the value at every point. -/
theorem schwartzBergmanEntireInclusion_apply (f : Aℂ) (s : ℂ) :
    (schwartzBergmanEntireInclusion f).val s = f.val s :=
  exists_schwartzBergman_entireInclusion.choose_spec f s

/-- Paper: Theorem 8.1.4.2(2), pp. 415–416. The preimage of the entire principal
ideal consists of the Schwartz–Bergman functions divisible by its generator. -/
def schwartzBergmanDivisible (g : Entire) : Submodule ℂ Aℂ :=
  ((Ideal.span ({g} : Set Entire)).restrictScalars ℂ).comap
    schwartzBergmanEntireInclusion.toLinearMap

/-- An entire function is divisible by `g` exactly when it vanishes to at least the order of
`g` at every point. In that case the normalized quotient gives an entire factor. -/
private theorem schwartzBergmanDivisible_isClosed_dvd (g f : Entire) :
    g ∣ f ↔ ∀ z, analyticOrderAt (g.val : ℂ → ℂ) z ≤ analyticOrderAt (f.val : ℂ → ℂ) z := by
  have ha (a : Entire) (z : ℂ) : AnalyticAt ℂ (a.val : ℂ → ℂ) z :=
    (show Differentiable ℂ a.val from a.property).analyticAt z
  constructor
  · rintro ⟨k, rfl⟩ z
    change _ ≤ analyticOrderAt ((g.val : ℂ → ℂ) * (k.val : ℂ → ℂ)) z
    rw [analyticOrderAt_mul (ha g z) (ha k z)]
    exact self_le_add_right _ _
  · intro hord
    let q := (f.val : ℂ → ℂ) / (g.val : ℂ → ℂ)
    have hq : MeromorphicOn q univ := fun z _ ↦ (ha f z).meromorphicAt.div (ha g z).meromorphicAt
    have hdiff : Differentiable ℂ (toMeromorphicNFOn q univ) := by
      intro z
      apply AnalyticAt.differentiableAt
      have hnf := meromorphicNFOn_toMeromorphicNFOn q univ (mem_univ z)
      apply hnf.meromorphicOrderAt_nonneg_iff_analyticAt.mp
      rw [meromorphicOrderAt_toMeromorphicNFOn hq (mem_univ z),
        meromorphicOrderAt_div (ha f z).meromorphicAt (ha g z).meromorphicAt,
        (ha f z).meromorphicOrderAt_eq, (ha g z).meromorphicOrderAt_eq]
      have hle := hord z
      generalize analyticOrderAt (f.val : ℂ → ℂ) z = m at hle ⊢
      generalize analyticOrderAt (g.val : ℂ → ℂ) z = n at hle ⊢
      cases m using ENat.recTopCoe with
      | top => simp
      | coe m =>
        cases n using ENat.recTopCoe with
        | top => simp at hle
        | coe n =>
          exact WithTop.coe_le_coe.mpr (sub_nonneg.mpr (by exact_mod_cast hle : (n : ℤ) ≤ m))
    refine ⟨⟨⟨_, hdiff.continuous⟩, hdiff⟩, Subtype.ext (ContinuousMap.ext fun z ↦ ?_)⟩
    change f.val z = g.val z * toMeromorphicNFOn q univ z
    by_cases hz : g.val z = 0
    · have hpos := lt_of_lt_of_le (pos_iff_ne_zero.mpr ((ha g z).analyticOrderAt_ne_zero.mpr hz))
          (hord z)
      rw [hz, zero_mul]
      exact (ha f z).analyticOrderAt_ne_zero.mp hpos.ne'
    · rw [toMeromorphicNFOn_eq_toMeromorphicNFAt hq (mem_univ z),
        toMeromorphicNFAt_eq_self.mpr ((ha f z).div (ha g z) hz).meromorphicNFAt]
      exact (mul_div_cancel₀ _ hz).symm

/-- A principal ideal of entire functions is the intersection of its vanishing jet kernels. -/
private theorem schwartzBergmanDivisible_isClosed_span (g : Entire) :
    IsClosed (Ideal.span ({g} : Set Entire) : Set Entire) := by
  have heq : (Ideal.span ({g} : Set Entire) : Set Entire) =
      ⋂ (z : ℂ) (n : ℕ) (_ : (n : ℕ∞) ≤ analyticOrderAt (g.val : ℂ → ℂ) z)
        (i : ℕ) (_ : i < n), ((entireJet z i).ker : Set Entire) := by
    ext f
    simp only [SetLike.mem_coe, Ideal.mem_span_singleton,
      schwartzBergmanDivisible_isClosed_dvd, mem_iInter, LinearMap.mem_ker,
      ContinuousLinearMap.coe_coe, entireJet_apply]
    apply forall_congr'
    intro z
    rw [← ENat.forall_natCast_le_iff_le]
    simp_rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero
      ((show Differentiable ℂ f.val from f.property).analyticAt z)]
  rw [heq]
  exact isClosed_iInter fun z ↦ isClosed_iInter fun n ↦ isClosed_iInter fun _ ↦
    isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦ (entireJet z i).isClosed_ker

/-- Paper: Theorem 8.1.4.2(2), pp. 415–416. Divisibility defines a closed subspace,
so its quotient with the Schwartz–Bergman quotient topology is Hausdorff. -/
theorem schwartzBergmanDivisible_isClosed (g : Entire) :
    IsClosed (schwartzBergmanDivisible g : Set Aℂ) :=
  (schwartzBergmanDivisible_isClosed_span g).preimage schwartzBergmanEntireInclusion.continuous

/-- Gaussian times polynomials approximate every entire function on each closed disc. -/
private theorem exists_schwartzBergman_jetRestriction_approx (f : Entire) (R : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ a : SchwartzBergman (univ : Set ℝ),
      ∀ z ∈ Metric.closedBall (0 : ℂ) R, ‖f.val z - a.val z‖ ≤ ε := by
  rcases lt_or_ge R 0 with hR | hR
  · exact ⟨0, fun z hz ↦ absurd (Metric.nonempty_closedBall.mp ⟨z, hz⟩) (not_le.mpr hR)⟩
  let G : ℂ → ℂ := fun z ↦ Complex.exp (z ^ 2)
  have hG : G ∈ schwartzBergmanSubmodule (univ : Set ℝ) := by
    simpa only [Set.preimage_univ, Set.indicator_univ] using
      gaussian_mem_schwartzBergmanSubmodule univ isOpen_univ
  let w : ℂ → ℂ := fun z ↦ f.val z * Complex.exp (-(z ^ 2))
  have hwd : Differentiable ℂ w :=
    (show Differentiable ℂ (f.val : ℂ → ℂ) from f.property).mul (by fun_prop)
  have hw (z : ℂ) : f.val z = G z * w z := by
    dsimp only [G, w]
    rw [mul_left_comm, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
  let Rn : ℝ≥0 := ⟨R + 1, by linarith⟩
  let Rm : ℝ≥0 := ⟨R + 1 / 2, by linarith⟩
  have hps := hwd.differentiableOn.hasFPowerSeriesOnBall (c := (0 : ℂ))
    (show (0 : ℝ≥0) < Rn by change 0 < R + 1; linarith)
  have hu := hps.tendstoUniformlyOn (r' := Rm)
    (ENNReal.coe_lt_coe.mpr (show Rm < Rn by change R + 1 / 2 < R + 1; linarith))
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn
    (f := G) (by fun_prop)
  have hδ : 0 < ε / (|C| + 1) := by positivity
  obtain ⟨n, hn⟩ := (Metric.tendstoUniformlyOn_iff.mp hu _ hδ).exists
  let p := cauchyPowerSeries w 0 Rn
  have hpart (y : ℂ) : p.partialSum n y = ∑ k ∈ Finset.range n, y ^ k * p.coeff k := by
    simp [FormalMultilinearSeries.partialSum]
  have hmem : (fun z ↦ G z * ∑ k ∈ Finset.range n, z ^ k * p.coeff k) ∈
      schwartzBergmanSubmodule (univ : Set ℝ) := by
    have he : (fun z ↦ G z * ∑ k ∈ Finset.range n, z ^ k * p.coeff k) =
        ∑ k ∈ Finset.range n, p.coeff k • (fun z ↦ z ^ k * G z) := by
      funext z
      simp only [Finset.mul_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      apply Finset.sum_congr rfl
      intro k hk
      ring
    rw [he]
    exact Submodule.sum_mem _ fun k hk ↦ Submodule.smul_mem _ _
      (schwartzBergman_univ_mul_pow G hG k)
  refine ⟨⟨_, hmem⟩, fun z hz ↦ ?_⟩
  have hzm : z ∈ Metric.ball (0 : ℂ) Rm := mem_ball_zero_iff.mpr (by
    have hz' := mem_closedBall_zero_iff.mp hz
    change ‖z‖ < R + 1 / 2
    linarith)
  change ‖f.val z - G z * ∑ k ∈ Finset.range n, z ^ k * p.coeff k‖ ≤ ε
  rw [hw z, ← mul_sub, norm_mul]
  have h1 := hn z hzm
  rw [zero_add, dist_eq_norm, hpart] at h1
  calc ‖G z‖ * ‖w z - ∑ k ∈ Finset.range n, z ^ k * p.coeff k‖
      ≤ |C| * (ε / (|C| + 1)) :=
        mul_le_mul ((hC z hz).trans (le_abs_self C)) h1.le (norm_nonneg _) (abs_nonneg _)
    _ ≤ ε := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith [abs_nonneg C]

/-- Restricting an entire functional to Schwartz–Bergman functions is injective. -/
private theorem exists_schwartzBergman_jetRestriction_separates (ℓ : StrongDual ℂ Entire)
    (hℓ : ∀ f : SchwartzBergman (univ : Set ℝ), ℓ (schwartzBergmanEntireInclusion f) = 0) :
    ℓ = 0 := by
  ext f
  obtain ⟨K, hK, δ, hδ, hKδ⟩ := entire_strongDual_bound ℓ
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  refine norm_le_zero_iff.mp (le_of_forall_pos_lt_add fun η hη ↦ ?_)
  obtain ⟨a, ha⟩ := exists_schwartzBergman_jetRestriction_approx f R
    (ε := η * δ / 2) (by positivity)
  have hh : ∀ x ∈ K,
      ‖(((η : ℂ)⁻¹) • (f - schwartzBergmanEntireInclusion a)).val x‖ < δ := by
    intro x hx
    have h1 := ha x (hR hx)
    change ‖(η : ℂ)⁻¹ * (f.val x - (schwartzBergmanEntireInclusion a).val x)‖ < δ
    rw [schwartzBergmanEntireInclusion_apply, norm_mul, norm_inv,
      Complex.norm_of_nonneg hη.le]
    calc η⁻¹ * ‖f.val x - a.val x‖ ≤ η⁻¹ * (η * δ / 2) :=
        mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hη.le)
      _ < δ := by
        rw [show η⁻¹ * (η * δ / 2) = δ / 2 by field_simp]
        linarith
  have h1 := hKδ _ hh
  rw [map_smul, map_sub, hℓ, sub_zero, smul_eq_mul, norm_mul, norm_inv,
    Complex.norm_of_nonneg hη.le, inv_mul_lt_iff₀ hη, mul_one] at h1
  rwa [zero_add]

/-- A continuous linear equivalence transports nuclearity between spaces in the same universe. -/
private theorem exists_schwartzBergman_jetRestriction_nuclear_equiv
    {Source Target : Type} [AddCommGroup Source] [Module ℂ Source]
    [TopologicalSpace Source] [AddCommGroup Target] [Module ℂ Target]
    [TopologicalSpace Target] [PolynormableSpace ℂ Target]
    (e : Source ≃L[ℂ] Target) (hSource : IsNuclearTVS.{0} Source) :
    IsNuclearTVS.{0} Target := by
  let : T2Space Source := hSource.1
  let : PolynormableSpace ℂ Source := hSource.2.1
  let : T2Space Target := e.toHomeomorph.t2Space
  refine ⟨inferInstance, inferInstance, ?_⟩
  intro Test _ _ _ _ _
  let comparison := (hSource.2.2 Test inferInstance inferInstance inferInstance
    inferInstance inferInstance).homeomorph
  have hback : Continuous (show InjectiveTensor Source Test → ProjectiveTensor Source Test from id) :=
    comparison.continuous_symm.congr fun z ↦ comparison.apply_symm_apply z
  let idTest := ContinuousLinearMap.id ℂ Test
  have hroundtrip (z : TensorProduct ℂ Target Test) :
      e.toLinearMap.rTensor Test (e.symm.toLinearMap.rTensor Test z) = z := by
    rw [← LinearMap.rTensor_comp_apply, show e.toLinearMap.comp e.symm.toLinearMap =
      LinearMap.id from LinearMap.ext e.apply_symm_apply, LinearMap.rTensor_id_apply]
  have hTargetForward : Continuous (show ProjectiveTensor Target Test → InjectiveTensor Target Test from id) := by
    refine ((injectiveTensorMap_continuous e.toContinuousLinearMap idTest).comp
      (comparison.continuous.comp
        (projectiveTensorMap_continuous e.symm.toContinuousLinearMap idTest))).congr fun z ↦ ?_
    exact hroundtrip z
  have hTarget : Continuous (show InjectiveTensor Target Test → ProjectiveTensor Target Test from id) := by
    refine ((projectiveTensorMap_continuous e.toContinuousLinearMap idTest).comp hback |>.comp
      (injectiveTensorMap_continuous e.symm.toContinuousLinearMap idTest)).congr fun z ↦ ?_
    exact hroundtrip z
  exact (⟨Equiv.refl (TensorProduct ℂ Target Test), hTargetForward, hTarget⟩ :
      ProjectiveTensor Target Test ≃ₜ InjectiveTensor Target Test).isHomeomorph

/-- The entire Schwartz–Bergman space is nuclear through the Fourier–Mellin equivalence. -/
private theorem exists_schwartzBergman_jetRestriction_nuclear :
    IsNuclearTVS.{0} (SchwartzBergman (univ : Set ℝ)) := by
  let : PolynormableSpace ℂ (SchwartzBergman (univ : Set ℝ)) :=
    (schwartzBergman_frechet univ isOpen_univ ordConnected_univ univ_nonempty).choose_spec.1
  exact exists_schwartzBergman_jetRestriction_nuclear_equiv
    (positiveRealFourierMellin univ isOpen_univ ordConnected_univ univ_nonempty)
    (positiveRealExponentialDecay_nuclear univ ordConnected_univ univ_nonempty)

/-- A nuclear Fréchet space has compact closed bounded subsets. -/
private theorem exists_schwartzBergman_jetRestriction_montel
    {Space : Type} [AddCommGroup Space] [Module ℂ Space] [TopologicalSpace Space]
    (hN : IsNuclearTVS.{0} Space) (hF : IsFrechetTVS Space) : MontelSpace ℂ Space := by
  let : T2Space Space := hN.1
  let : PolynormableSpace ℂ Space := hN.2.1
  obtain ⟨hadd, _, _, hcomplete⟩ := hF
  let : IsTopologicalAddGroup Space := hadd
  let : UniformSpace Space := IsTopologicalAddGroup.rightUniformSpace Space
  let : IsUniformAddGroup Space := isUniformAddGroup_of_addCommGroup
  let : CompleteSpace Space := hcomplete
  refine ⟨fun bounded hc hb ↦ ?_⟩
  simpa only [hc.closure_eq] using isCompact_closure_of_isNuclearTVS Space hN hb


/-- Restriction along a separating inclusion descends to the preimage quotient; Montel reflexivity makes its range strongly dense. -/
private theorem exists_schwartzBergman_jetRestriction_restriction
    (E B : Type*) [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℂ E] [PolynormableSpace ℂ E] [T2Space E]
    [AddCommGroup B] [Module ℂ B] [TopologicalSpace B]
    [IsTopologicalAddGroup B] [ContinuousSMul ℂ B] [PolynormableSpace ℂ B] [T2Space B]
    (i : E →L[ℂ] B) (K : Submodule ℂ B) (hK : IsClosed (K : Set B))
    (hsep : ∀ ℓ : StrongDual ℂ B, (∀ x : E, ℓ (i x) = 0) → ℓ = 0)
    (hemb : Topology.IsEmbedding (ContinuousLinearMap.precomp (τ := RingHom.id ℂ) ℂ
      (K.comap i.toLinearMap).mkQL))
    (hMontel : MontelSpace ℂ (E ⧸ K.comap i.toLinearMap)) :
    let P := K.comap i.toLinearMap
    let A := K.dualAnnihilator.comap (ContinuousLinearMap.coeLM ℂ)
    ∃ U : A →L[ℂ] StrongDual ℂ (E ⧸ P), Injective U ∧ DenseRange U ∧
      ∀ (ℓ : A) (x : E), U ℓ (P.mkQ x) = ℓ.val (i x) := by
  intro P A
  have hP : IsClosed (P : Set E) := hK.preimage i.continuous
  let : IsClosed (P : Set E) := hP
  let Q := E ⧸ P
  let : PolynormableSpace ℂ Q := polynormableSpace_quotient P
  let : MontelSpace ℂ Q := hMontel
  let V : A →ₗ[ℂ] StrongDual ℂ Q :=
    { toFun := fun ℓ ↦ P.liftQL (ℓ.val.comp i) (fun x hx ↦
        (Submodule.mem_dualAnnihilator ℓ.val.toLinearMap).mp ℓ.property (i x) hx)
      map_add' := fun ℓ m ↦ by
        ext x
        obtain ⟨a, rfl⟩ := P.mkQ_surjective x
        rfl
      map_smul' := fun c ℓ ↦ by
        ext x
        obtain ⟨a, rfl⟩ := P.mkQ_surjective x
        rfl }
  have hV : Continuous V := by
    apply hemb.isInducing.continuous_iff.mpr
    have hc := (ContinuousLinearMap.precomp (τ := RingHom.id ℂ) ℂ i).continuous.comp
      (continuous_subtype_val : Continuous (Subtype.val : A → StrongDual ℂ B))
    exact hc.congr (fun ℓ ↦ by ext x; rfl)
  let U : A →L[ℂ] StrongDual ℂ Q := ⟨V, hV⟩
  have hU (ℓ : A) (x : E) : U ℓ (P.mkQ x) = ℓ.val (i x) := rfl
  refine ⟨U, ?_, ?_, hU⟩
  · intro ℓ m h
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply hsep (ℓ.val - m.val)
    intro x
    have he := congrArg (fun t : StrongDual ℂ Q ↦ t (P.mkQ x)) h
    change ℓ.val (i x) - m.val (i x) = 0
    exact sub_eq_zero.mpr he
  · let : UniformSpace Q := IsTopologicalAddGroup.rightUniformSpace Q
    let : IsUniformAddGroup Q := isUniformAddGroup_of_addCommGroup
    let : PolynormableSpace ℂ (StrongDual ℂ Q) :=
      uniformConvergenceCLM_polynormable (F := ℂ)
        {S : Set Q | Bornology.IsVonNBounded ℂ S} (fun _ h ↦ h)
        (by rw [Bornology.sUnion_isVonNBounded_eq_univ, Submodule.span_univ]; simp)
    let : Module ℝ (StrongDual ℂ Q) := Module.restrictScalars ℝ ℂ _
    let : IsScalarTower ℝ ℂ (StrongDual ℂ Q) := IsScalarTower.restrictScalars ℝ ℂ _
    let : LocallyConvexSpace ℝ (StrongDual ℂ Q) :=
      (PolynormableSpace.withSeminorms ℂ (StrongDual ℂ Q)).toLocallyConvexSpace
    let : Module ℝ B := Module.restrictScalars ℝ ℂ B
    let : IsScalarTower ℝ ℂ B := IsScalarTower.restrictScalars ℝ ℂ B
    let : LocallyConvexSpace ℝ B := (PolynormableSpace.withSeminorms ℂ B).toLocallyConvexSpace
    intro T
    by_contra hnot
    have hnot' : T ∉ U.toLinearMap.range.topologicalClosure := hnot
    obtain ⟨φ, hφne, hφzero⟩ := exists_dual_eq_zero_on_submodule_of_notMem
      U.toLinearMap.range.topologicalClosure U.toLinearMap.range.isClosed_topologicalClosure hnot'
    obtain ⟨x, rfl⟩ := surjective_strongBidual_eval (E := Q) φ
    obtain ⟨a, rfl⟩ := P.mkQ_surjective x
    have ha : i a ∈ K := by
      by_contra hanot
      obtain ⟨ℓ, hℓne, hℓzero⟩ := exists_dual_eq_zero_on_submodule_of_notMem K hK hanot
      let l : A := ⟨ℓ, (Submodule.mem_dualAnnihilator ℓ.toLinearMap).mpr hℓzero⟩
      have hz := hφzero (U l) (U.toLinearMap.range.le_topologicalClosure ⟨l, rfl⟩)
      exact hℓne hz
    apply hφne
    change T (P.mkQ a) = 0
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero P).mpr ha, map_zero]

/-- Paper: Theorem 8.1.4.2(2), pp. 415–416 and Theorem 8.1.4.3(2), p. 421.
Restriction to Schwartz–Bergman functions induces an injective map with dense image
in the strong dual of the quotient by the corresponding divisibility conditions.
Deviation: States the analytic restriction map for every entire generator. -/
theorem exists_schwartzBergman_jetRestriction (g : Entire) :
    ∃ U : ↥(entireIdealAnnihilator g) →L[ℂ] StrongDual ℂ (Aℂ ⧸ schwartzBergmanDivisible g),
      Injective U ∧ DenseRange U ∧ ∀ (ℓ : entireIdealAnnihilator g) (f : Aℂ),
        U ℓ (Submodule.Quotient.mk f) = ℓ.val (schwartzBergmanEntireInclusion f) := by
  let A := SchwartzBergman (univ : Set ℝ)
  let K := (Ideal.span ({g} : Set Entire)).restrictScalars ℂ
  let P := K.comap schwartzBergmanEntireInclusion.toLinearMap
  have hN : IsNuclearTVS.{0} A := exists_schwartzBergman_jetRestriction_nuclear
  have hF : IsFrechetTVS A :=
    schwartzBergman_frechet univ isOpen_univ ordConnected_univ univ_nonempty
  let : IsTopologicalAddGroup A := hF.choose
  let : PolynormableSpace ℂ A := hN.2.1
  let : T2Space A := hN.1
  let : ContinuousSMul ℂ A := PolynormableSpace.continuousSMul ℂ A
  let : PolynormableSpace ℂ C(ℂ, ℂ) := polynormableSpace_continuousMap ℂ ℂ ℂ
  let : PolynormableSpace ℂ Entire :=
    inferInstanceAs (PolynormableSpace ℂ entireContinuousMapSubalgebra.toSubmodule)
  let : IsTopologicalAddGroup Entire :=
    inferInstanceAs (IsTopologicalAddGroup entireContinuousMapSubalgebra.toSubring.toAddSubgroup)
  let : ContinuousSMul ℂ Entire := PolynormableSpace.continuousSMul ℂ Entire
  have hK : IsClosed (K : Set Entire) := schwartzBergmanDivisible_isClosed_span g
  have hP : IsClosed (P : Set A) := schwartzBergmanDivisible_isClosed g
  let : IsClosed (P : Set A) := hP
  have hemb := quotientDual_strongEmbedding_of_nuclear P hP hN hF
  have hMontel : MontelSpace ℂ (A ⧸ P) :=
    exists_schwartzBergman_jetRestriction_montel (isNuclearTVS_quotient hN P)
      (isFrechetTVS_quotient hF P hP)
  exact exists_schwartzBergman_jetRestriction_restriction A Entire
    schwartzBergmanEntireInclusion K hK
    exists_schwartzBergman_jetRestriction_separates hemb hMontel

/-- Paper: Situation 8.1.4.1, p. 414. The Chapter 4 projector on theta classes is the
full Haar average divided by the fibre mass. Its value on a polar test class is the
probability integral, and multiplying this value by the mass gives homogeneous theta. -/
theorem homogeneousAdelicTheta_eq_mass_mul_probabilityAverage
    (ω : PontryaginDual (ideleClassNorm F).ker) :
    let μ := normOneIdeleClassTamagawaMeasure F
    let m : ℂ := μ.real univ
    let A := (existsUnique_globalThetaIsotypicAverage_prev (F := F) ω).exists.choose
    let P := (existsUnique_globalThetaIsotypicAverage (F := F) ω).exists.choose
    P = m⁻¹ • A ∧ ∀ (f : adelePolarSubspace F) (g : C𝔽),
      let ev := thetaQuotientEval (adelicThetaLinearMap F) g (adelicTheta_eval_continuous g)
      let q := (adelicThetaLinearMap F).ker.mkQ
      homogeneousAdelicTheta ω f.val g = m * ev (P (q f.val)) ∧
        ev (P (q f.val)) =
          ∫ h : (ideleClassNorm F).ker, adelicTheta f.val (h.val * g) * (ω h : ℂ)
            ∂((μ univ)⁻¹ • μ) := by
  intro μ m A P
  let : MeasurableSpace C𝔽 := borel _
  let : CompactSpace (ideleClassNorm F).ker := (ideleClassGroup_finiteness F).2.1
  let : μ.IsHaarMeasure := (multiplicativeTamagawaMeasures_existsUnique F).exists.choose_spec.2.2.2.1
  have hm : m ≠ 0 := Complex.ofReal_ne_zero.mpr (measureReal_univ_ne_zero (μ := μ))
  have hscale : (((μ univ)⁻¹).toReal : ℂ) = m⁻¹ := by
    rw [ENNReal.toReal_inv, Complex.ofReal_inv]
    rfl
  constructor
  · apply (existsUnique_globalThetaIsotypicAverage (F := F) ω).unique
      (existsUnique_globalThetaIsotypicAverage (F := F) ω).exists.choose_spec
    intro x
    have h := (existsUnique_globalThetaIsotypicAverage_prev (F := F) ω).exists.choose_spec x
    simp only [Measure.restrict_univ] at h ⊢
    refine ⟨fun φ ↦ (h.1 φ).smul_measure (ENNReal.inv_ne_top.mpr (NeZero.ne (μ univ))), ?_⟩
    apply LinearMap.ext
    intro φ
    have hφ := LinearMap.congr_fun h.2 φ
    change φ (m⁻¹ • A x) = ∫ g, _ ∂((μ univ)⁻¹ • μ)
    rw [map_smul, smul_eq_mul, integral_smul_measure, Complex.real_smul, hscale]
    exact congrArg (m⁻¹ * ·) hφ
  · intro f g ev q
    let θ := adelicThetaLinearMap F
    have heval (x : GlobalAdelicThetaSpace F) : (θ.ker.liftQ θ le_rfl x) g = ev x := by
      induction x using Submodule.Quotient.induction_on with
      | _ f => rfl
    have h := congrArg (fun v : C(C𝔽, ℂ) ↦ v g) (globalHomogeneousTheta_eq_mass_smul_projector ω f.val)
    change homogeneousAdelicTheta ω f.val g = m * (θ.ker.liftQ θ le_rfl (P (q f.val))) g at h
    rw [heval] at h
    refine ⟨h, ?_⟩
    rw [integral_smul_measure, Complex.real_smul, hscale]
    change _ = m⁻¹ * homogeneousAdelicTheta ω f.val g
    rw [h, inv_mul_cancel_left₀ hm]

/-- The submodule cut out by entire divisibility is the set of pointwise products
with a differentiable factor used in the global converse theorem. -/
private theorem mem_divisible_iff_entire_factor (G : Entire) (f : Aℂ) :
    f ∈ schwartzBergmanDivisible G ↔
      ∃ u : ℂ → ℂ, Differentiable ℂ u ∧ ∀ s, f.val s = G.val s * u s := by
  change schwartzBergmanEntireInclusion f ∈ Ideal.span {G} ↔ _
  rw [Ideal.mem_span_singleton]
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨u.val, u.property, fun s ↦ ?_⟩
    rw [← schwartzBergmanEntireInclusion_apply f s, hu]
    rfl
  · rintro ⟨u, hu, hf⟩
    refine ⟨⟨⟨u, hu.continuous⟩, hu⟩, ?_⟩
    apply Subtype.ext
    exact ContinuousMap.ext fun s ↦ (schwartzBergmanEntireInclusion_apply f s).trans (hf s)

/-- On a polar test the compact fibre integral is its mass times the section integral
at every complex parameter. -/
private theorem polarTheta_class_integral (χ : U𝔽) (τ : ℝ≥0ˣ →ₜ* I𝔽)
    (hτ : RightInverse τ (ideleNorm F)) (f : adelePolarSubspace F) (s : ℂ) :
    let ω : PontryaginDual (ideleClassNorm F).ker := χ.comp (⟨(ideleClassNorm F).ker.subtype, continuous_subtype_val⟩ :
      (ideleClassNorm F).ker →ₜ* C𝔽)
    let c := ideleClassNormTwist χ s
    let W := fun g : C𝔽 ↦ homogeneousAdelicTheta ω f.val g * c g
    Integrable W (ideleClassTamagawaMeasure F) ∧
      homogeneousThetaMellinIntegral τ ω f.val c =
        (∫ g, W g ∂ideleClassTamagawaMeasure F) / ((normOneIdeleClassTamagawaMeasure F).real univ : ℂ) := by
  intro ω c W
  let : MeasurableSpace C𝔽 := borel _
  let : BorelSpace C𝔽 := ⟨rfl⟩
  let : SecondCountableTopology I𝔽 := idele_secondCountable F
  let : SecondCountableTopology C𝔽 := inferInstanceAs (SecondCountableTopology
    (I𝔽 ⧸ IdeleGroup.principalSubgroup (𝓞 F) F))
  let : BorelSpace ℝ≥0ˣ := borelSpace_units_of_continuousInv₀ _
  let : SecondCountableTopology ℝ≥0ˣ := Units.isEmbedding_val₀.secondCountableTopology
  let : SFinite positiveRealHaar := by unfold positiveRealHaar; infer_instance
  let ν := normOneIdeleClassTamagawaMeasure F
  let : CompactSpace (ideleClassNorm F).ker := (ideleClassGroup_finiteness F).2.1
  let : ν.IsHaarMeasure := (multiplicativeTamagawaMeasures_existsUnique F).exists.choose_spec.2.2.2.1
  let q (t : ℝ≥0ˣ) : C𝔽 := QuotientGroup.mk (τ t)
  have hq : Continuous q := continuous_quotient_mk'.comp τ.continuous
  let j (p : ℝ≥0ˣ × (ideleClassNorm F).ker) := q p.1 * p.2.val
  have hj : Measurable j := ((hq.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)).measurable
  have hμ : (positiveRealHaar.prod ν).map j = ideleClassTamagawaMeasure F :=
    classTamagawa_normProduct q hq hτ
  have hu (u : (ideleClassNorm F).ker) : c u.val = (ω u : ℂ) := by
    change (χ u.val : ℂ) * ((((ideleClassNorm F u.val).val : ℝ) : ℂ) ^ s) = _
    simp [MonoidHom.mem_ker.mp u.property, ω]
    rfl
  have hconst : W ∘ j = (W ∘ q) ∘ Prod.fst := by
    funext ⟨t, k⟩
    have hh := homogeneousAdelicTheta_homogeneous ω f.val k⁻¹ (q t)
    simp only [Subgroup.coe_inv, inv_inv, map_inv, Circle.coe_inv] at hh
    change homogeneousAdelicTheta ω f.val (q t * k.val) * c (q t * k.val) = _
    rw [mul_comm (q t) k.val, hh, map_mul, hu]
    change _ = homogeneousAdelicTheta ω f.val (q t) * c (q t)
    field_simp [Circle.coe_ne_zero]
  have hr : Integrable (W ∘ q) positiveRealHaar :=
    homogeneousThetaMellinIntegral_integrable_on_component τ ω f.val hτ (Or.inl f.property) c ⟨trivial, hu⟩
  have hprod : Integrable (W ∘ j) (positiveRealHaar.prod ν) := by
    rw [hconst]
    exact memLp_one_iff_integrable.mp ((memLp_one_iff_integrable.mpr hr).comp_fst ν)
  have hw : Continuous W := (homogeneousAdelicTheta ω f.val).continuous.mul c.continuous
  rw [← hμ]
  refine ⟨(integrable_map_measure hw.aestronglyMeasurable hj.aemeasurable).mpr hprod, ?_⟩
  rw [integral_map hj.aemeasurable hw.aestronglyMeasurable]
  change _ = (∫ p, (W ∘ j) p ∂positiveRealHaar.prod ν) / _
  rw [integral_prod (W ∘ j) hprod, hconst]
  simp only [comp_apply, integral_const, Complex.real_smul, integral_const_mul]
  change _ = ((ν.real univ : ℂ) * homogeneousThetaMellinIntegral τ ω f.val c) / _
  exact (mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (measureReal_univ_ne_zero (μ := ν)))).symm

/-- The generator in the chosen norm section agrees with the generator of the
global converse theorem on both compact-character components. -/
private theorem regularizedCompletedHeckeL_converse (χ : U𝔽) (τ : ℝ≥0ˣ →ₜ* I𝔽)
    (hτ : RightInverse τ (ideleNorm F)) (L : ℂ → ℂ) (hL : MeromorphicNFOn L univ)
    (hEq : ∀ s : halfPlane, L s = completedHeckeL χ s) :
    let ω := χ.comp (⟨(ideleClassNorm F).ker.subtype, continuous_subtype_val⟩ :
      (ideleClassNorm F).ker →ₜ* C𝔽)
    let G := regularizedCompletedHeckeL χ τ hτ L hL hEq
    (∀ t : ℝ, ω = 1 → ideleClassNormTwist χ 0 = ideleClassNormTwist (1 : U𝔽) ((t : ℂ) * Complex.I) →
      (G.val : ℂ → ℂ) = toMeromorphicNFOn (fun s : ℂ ↦
        (s + (t : ℂ) * Complex.I) * (1 - s - (t : ℂ) * Complex.I) * continuedCompletedHeckeL χ s) univ) ∧
      (ω ≠ 1 → (G.val : ℂ → ℂ) = continuedCompletedHeckeL χ) := by
  classical
  intro ω G
  have hcont := continuedCompletedHeckeL_spec χ
  have hsame : L = continuedCompletedHeckeL χ := by
    have hn := heckeEulerProductOutside_eq_finite_nf_eq L (continuedCompletedHeckeL χ)
      hL.meromorphicOn hcont.1.meromorphicOn (fun z hz ↦ (hEq ⟨z, hz⟩).trans (hcont.2 ⟨z, hz⟩).symm)
    rwa [toMeromorphicNFOn_eq_self.mpr hL, toMeromorphicNFOn_eq_self.mpr hcont.1] at hn
  have hχ : ω = 1 ↔ χ.toMonoidHom.comp (ideleClassNorm F).ker.subtype = 1 :=
    ⟨fun h ↦ congrArg ContinuousMonoidHom.toMonoidHom h,
      fun h ↦ PontryaginDual.ext fun x ↦ DFunLike.congr_fun h x⟩
  constructor
  · intro t hω ht
    have ht' : (existsUnique_ideleNormSection_character_phase χ τ hτ).exists.choose = t := by
      refine (existsUnique_ideleNormSection_character_phase χ τ hτ).unique
        (existsUnique_ideleNormSection_character_phase χ τ hτ).exists.choose_spec ?_
      intro u
      have h := DFunLike.congr_fun ht (QuotientGroup.mk (τ u))
      change (χ (QuotientGroup.mk (τ u)) : ℂ) * _ ^ (0 : ℂ) =
        1 * ((((ideleNorm F (τ u)).val : ℝ) : ℂ) ^ ((t : ℂ) * Complex.I)) at h
      simpa only [Complex.cpow_zero, mul_one, one_mul, hτ u] using h
    simp only [G, regularizedCompletedHeckeL, ite_eq_left (hχ.mp hω), pow_one, ht', hsame]
    rfl
  · intro hω
    simp only [G, regularizedCompletedHeckeL, ite_eq_right (hω ∘ hχ.mpr), pow_zero, one_mul,
      hsame]
    exact toMeromorphicNFOn_eq_self.mpr hcont.1

/-- Paper: Situation 8.1.4.1, p. 414. The factored polar Mellin map is a topological
linear isomorphism onto the closed subspace divisible by the regularized completed L-function.
Its section integral equals the full class integral divided by the compact fibre mass. -/
theorem exists_globalPolarThetaMellin (χ : U𝔽) (τ : ℝ≥0ˣ →ₜ* I𝔽)
    (hτ : RightInverse τ (ideleNorm F)) (L : ℂ → ℂ) (hL : MeromorphicNFOn L univ)
    (hEq : ∀ s : halfPlane, L s = completedHeckeL χ s) :
    let ω := χ.comp (⟨(ideleClassNorm F).ker.subtype, continuous_subtype_val⟩ :
      (ideleClassNorm F).ker →ₜ* C𝔽)
    let P := adelePolarSubspace F
    let T := (homogeneousAdelicThetaLinearMap F ω).domRestrict P
    let Y := schwartzBergmanDivisible (regularizedCompletedHeckeL χ τ hτ L hL hEq)
    let Z := (exists_globalPolarThetaMellin_prev χ τ hτ).choose
    ∃ e : (↥P ⧸ LinearMap.ker T) ≃L[ℂ] ↥Y,
      (∀ x, (e x).val = Z x) ∧ LinearMap.range Z.toLinearMap = Y ∧ ∀ (f : P) (s : ℂ),
        let integrand := fun g : C𝔽 ↦ homogeneousAdelicTheta ω f.val g * ideleClassNormTwist χ s g
        Integrable integrand (ideleClassTamagawaMeasure F) ∧
          (Z (Submodule.Quotient.mk f)).val s =
            (∫ g, integrand g ∂ideleClassTamagawaMeasure F) /
              ((normOneIdeleClassTamagawaMeasure F).real univ : ℂ) := by
  classical
  intro ω P T Y Z
  let G := regularizedCompletedHeckeL χ τ hτ L hL hEq
  have hGform := regularizedCompletedHeckeL_converse χ τ hτ L hL hEq
  have hex : ∃ A : P →L[ℂ] ↥Y, IsOpenQuotientMap A ∧ A.ker = T.ker ∧
      ∀ f : P, (A f).val = Z (Submodule.Quotient.mk f) := by
    by_cases hω : ω = 1
    · obtain ⟨t, ht, -⟩ := globalConverse_existsUnique_normTwist χ hω
      obtain ⟨B, hopen, -, heval, hrange, hker⟩ := globalConverse_normTwist χ t ht
      have hG := hGform.1 t hω ht
      have hy : B.range = Y := by
        ext b
        change b ∈ Set.range B ↔ b ∈ schwartzBergmanDivisible G
        rw [hrange, mem_divisible_iff_entire_factor, hG]
        rfl
      let e : ↥B.range ≃L[ℂ] ↥Y :=
        { LinearEquiv.ofEq B.range Y hy with
          continuous_toFun := continuous_subtype_val.subtype_mk _
          continuous_invFun := continuous_subtype_val.subtype_mk _ }
      refine ⟨e.toContinuousLinearMap.comp B.rangeRestrict, e.toHomeomorph.isOpenQuotientMap.comp
        ⟨B.surjective_rangeRestrict, B.rangeRestrict.continuous, hopen⟩, ?_, ?_⟩
      · have hk : B.ker = T.ker := hker.trans (congrArg
          (fun ψ ↦ (homogeneousAdelicThetaLinearMap F ψ).ker.comap P.subtype) hω.symm)
        refine Eq.trans ?_ hk
        ext f
        change e (B.rangeRestrict f) = 0 ↔ B f = 0
        rw [map_eq_zero_iff e e.injective]
        exact Subtype.ext_iff
      · intro f
        exact Subtype.ext (funext fun s ↦ (heval f s).trans
          ((exists_globalPolarThetaMellin_prev χ τ hτ).choose_spec f s).2.symm)
    · obtain ⟨B, hemb, heval, hrange⟩ := globalConverse_nontrivial χ hω
      let K := (homogeneousAdelicThetaLinearMap F ω).ker
      let q := K.mkQL.comp P.subtypeL
      have hq : IsOpenQuotientMap q := globalConverse_nontrivial_exact ω hω
      have hG := hGform.2 hω
      have hy : B.range = Y := by
        ext b
        change b ∈ Set.range B ↔ b ∈ schwartzBergmanDivisible G
        rw [hrange, mem_divisible_iff_entire_factor, hG]
        rfl
      let e : ↥B.range ≃L[ℂ] ↥Y :=
        { LinearEquiv.ofEq B.range Y hy with
          continuous_toFun := continuous_subtype_val.subtype_mk _
          continuous_invFun := continuous_subtype_val.subtype_mk _ }
      have hbEmb : Topology.IsEmbedding B.rangeRestrict :=
        (Topology.IsEmbedding.subtypeVal : Topology.IsEmbedding ((↑) : B.range → Aℂ)).of_comp_iff.mp hemb.isEmbedding
      have hb : IsOpenQuotientMap B.rangeRestrict :=
        hbEmb.isInducing.isOpenQuotientMap_of_surjective
          B.surjective_rangeRestrict
      refine ⟨(e.toContinuousLinearMap.comp B.rangeRestrict).comp q,
        (e.toHomeomorph.isOpenQuotientMap.comp hb).comp hq, ?_, ?_⟩
      · ext f
        change e (B.rangeRestrict (q f)) = 0 ↔ f.val ∈ K
        rw [map_eq_zero_iff e e.injective]
        rw [← B.rangeRestrict.map_zero]
        rw [hbEmb.injective.eq_iff]
        exact Submodule.Quotient.mk_eq_zero K
      · intro f
        exact Subtype.ext (funext fun s ↦ (heval f.val s).trans
          ((exists_globalPolarThetaMellin_prev χ τ hτ).choose_spec f s).2.symm)
  obtain ⟨A, hA, hker, hval⟩ := hex
  let e := (Submodule.quotEquivOfEq _ _ hker.symm).trans
    (A.toLinearMap.quotKerEquivOfSurjective hA.surjective)
  have he (f : P) : e (T.ker.mkQ f) = A f := by
    simp only [e, LinearEquiv.trans_apply, Submodule.mkQ_apply, Submodule.quotEquivOfEq_mk,
      LinearMap.quotKerEquivOfSurjective_apply_mk]
    rfl
  have hc : Continuous e := T.ker.isQuotientMap_mkQ.continuous_iff.mpr
    ((show e ∘ T.ker.mkQ = A from funext he).symm ▸ A.continuous)
  have hi : Continuous e.symm := hA.isQuotientMap.continuous_iff.mpr (by
    rw [show e.symm ∘ A = T.ker.mkQ by funext f; change e.symm (A f) = _; rw [← he, e.symm_apply_apply]]
    exact T.ker.continuous_mkQ)
  let E : (↥P ⧸ T.ker) ≃L[ℂ] ↥Y := {e with continuous_toFun := hc, continuous_invFun := hi}
  have hE (x) : (E x).val = Z x := by
    obtain ⟨f, rfl⟩ := T.ker.mkQ_surjective x
    exact (congrArg Subtype.val (he f)).trans (hval f)
  refine ⟨E, hE, ?_, fun f s ↦ ?_⟩
  · ext b
    constructor
    · rintro ⟨x, rfl⟩
      exact hE x ▸ (E x).property
    · intro hb
      exact ⟨E.symm ⟨b, hb⟩, (hE _).symm.trans (congrArg Subtype.val (E.apply_symm_apply ⟨b, hb⟩))⟩
  · obtain ⟨hi, heq⟩ := polarTheta_class_integral χ τ hτ f s
    exact ⟨hi, ((exists_globalPolarThetaMellin_prev χ τ hτ).choose_spec f s).1.trans heq⟩

/-- Paper: Theorem 8.1.4.2(2), pp. 415–416. The range identification from
the global converse transports restriction to the dual of the theta Mellin quotient.
The range equality holds for every compact type. -/
theorem spectralTheta_jetRestriction_of_range_eq :
    let Z := (exists_globalPolarThetaMellin_prev χ τ hτ).choose
    let g := regularizedCompletedHeckeL χ τ hτ L hL hEq
    LinearMap.range Z.toLinearMap = schwartzBergmanDivisible g ∧
      ∃ U : ↥(entireIdealAnnihilator g) →L[ℂ] StrongDual ℂ (Aℂ ⧸ LinearMap.range Z.toLinearMap),
        Injective U ∧ DenseRange U ∧ ∀ (ℓ : entireIdealAnnihilator g) (f : Aℂ),
          U ℓ (Submodule.Quotient.mk f) = ℓ.val (schwartzBergmanEntireInclusion f) := by
  intro Z g
  have h := (exists_globalPolarThetaMellin χ τ hτ L hL hEq).choose_spec.2.1
  exact ⟨h, h.symm ▸ exists_schwartzBergman_jetRestriction g⟩

/-- In logarithmic coordinates the positive-real Haar integral with weight t^s
is the ordinary Mellin transform. -/
private theorem sectionProfile_mellin (p : ℝ → ℂ) (s : ℂ)
    (hi : Integrable (fun t : ℝ≥0ˣ ↦ p (Real.log (t.val : ℝ)) * (t.val : ℂ) ^ s)
      positiveRealHaar) :
    MellinConvergent (fun t ↦ p (Real.log t)) s ∧
      mellin (fun t ↦ p (Real.log t)) s =
        ∫ t : ℝ≥0ˣ, p (Real.log (t.val : ℝ)) * (t.val : ℂ) ^ s ∂positiveRealHaar := by
  let E (x : ℝ) : ℝ≥0ˣ := Units.mk0 (Real.exp x).toNNReal (by positivity)
  have hE : Measurable E :=
    measurable_comap_iff.mpr (continuous_real_toNNReal.comp Real.continuous_exp).measurable
  have hμ : positiveRealHaar = Measure.map E volume := rfl
  let k (t : ℝ≥0ˣ) := p (Real.log (t.val : ℝ)) * (t.val : ℂ) ^ s
  let g (t : ℝ) := (t : ℂ) ^ (s - 1) • p (Real.log t)
  have h (x : ℝ) : k (E x) = Real.exp x • g (Real.exp x) := by
    have hval : ((E x).val : ℝ) = Real.exp x := Real.coe_toNNReal _ (Real.exp_pos x).le
    change p (Real.log ((E x).val : ℝ)) * ((((E x).val : ℝ) : ℂ) ^ s) = _
    rw [hval]
    simp only [g, Complex.real_smul, smul_eq_mul, Complex.cpow_sub _ _ (Complex.ofReal_ne_zero.mpr (Real.exp_pos x).ne'),
      Complex.cpow_one]
    field_simp [Complex.ofReal_ne_zero.mpr (Real.exp_pos x).ne']
  change Integrable k positiveRealHaar at hi
  rw [hμ] at hi
  have hi' := (integrable_map_measure hi.aestronglyMeasurable hE.aemeasurable).mp hi
  refine ⟨(integrable_comp_exp g).mp (hi'.congr (.of_forall h)), ?_⟩
  change (∫ t in Ioi 0, g t) = ∫ t, k t ∂positiveRealHaar
  rw [← integral_comp_exp, hμ, integral_map hE.aemeasurable hi.aestronglyMeasurable]
  exact integral_congr_ae (.of_forall fun x ↦ (h x).symm)


/-- Mellin inversion recovers a continuous section profile when its absolutely
convergent radial transforms are the values of a Schwartz–Bergman function. -/
private theorem sectionProfile_inversion (u : ℝ≥0ˣ → ℂ) (hu : Continuous u) (φ : Aℂ)
    (H : ∀ s : ℂ, let k := fun v : ℝ≥0ˣ ↦ u v * (v.val : ℂ) ^ s
      Integrable k positiveRealHaar ∧ φ.val s = ∫ v, k v ∂positiveRealHaar) (t : ℝ≥0ˣ) :
    mellinInv 0 φ.val (t.val : ℝ) = u t := by
  let E : ℝ ≃ₜ ℝ≥0ˣ := Real.expOrderIso.toHomeomorph.trans (Nonneg.unitsHomeomorphPos ℝ).symm
  let p := u ∘ E
  have hp : Continuous p := hu.comp E.continuous
  have hE (v : ℝ≥0ˣ) : E (Real.log (v.val : ℝ)) = v := by
    apply Units.ext
    apply NNReal.eq
    exact Real.exp_log (NNReal.coe_pos.mpr v.zero_lt)
  have hk (v : ℝ≥0ˣ) : p (Real.log (v.val : ℝ)) = u v := congrArg u (hE v)
  have hM (s : ℂ) : MellinConvergent (fun x ↦ p (Real.log x)) s ∧
      φ.val s = mellin (fun x ↦ p (Real.log x)) s := by
    have h := sectionProfile_mellin p s (by simpa only [hk] using (H s).1)
    exact ⟨h.1, (H s).2.trans (by simpa only [hk] using h.2.symm)⟩
  have he : φ.val = mellin (fun x ↦ p (Real.log x)) := funext fun s ↦ (hM s).2
  obtain ⟨T, hT, -⟩ := schwartzBergman_schwartzLine_topology (univ : Set ℝ) isOpen_univ
    ordConnected_univ univ_nonempty
  have hv : Complex.VerticalIntegrable φ.val 0 := by
    refine (T φ ⟨0, trivial⟩).integrable.congr (.of_forall fun y ↦ ?_)
    rw [hT]
    simp [weightedVerticalTrace]
  have ht := NNReal.coe_pos.mpr t.zero_lt
  calc
    _ = mellinInv 0 (mellin (fun x ↦ p (Real.log x))) (t.val : ℝ) := congrArg (fun v ↦ mellinInv 0 v (t.val : ℝ)) he
    _ = p (Real.log (t.val : ℝ)) := mellinInv_mellin_eq 0 (fun x ↦ p (Real.log x)) ht
      (by simpa using (hM 0).1) (he ▸ hv) (hp.continuousAt.comp (Real.continuousAt_log ht.ne'))
    _ = _ := hk t

/-- Paper: Theorem 8.1.4.2(2), p. 415. On a theta Mellin image the inverse
Mellin transform is the radial theta profile multiplied by the section character. -/
theorem globalPolarThetaMellin_mellinInv (f : adelePolarSubspace F) (t : ℝ≥0ˣ) :
    let Z := (exists_globalPolarThetaMellin_prev χ τ hτ).choose
    let ω := χ.comp (⟨(ideleClassNorm F).ker.subtype, continuous_subtype_val⟩ :
      (ideleClassNorm F).ker →ₜ* C𝔽)
    let g : C𝔽 := QuotientGroup.mk (τ t)
    mellinInv 0 (Z (Submodule.Quotient.mk f)).val (t.val : ℝ) =
      (χ g : ℂ) * homogeneousAdelicTheta ω f.val g := by
  intro Z ω g
  let q (v : ℝ≥0ˣ) : C𝔽 := QuotientGroup.mk (τ v)
  let u (v : ℝ≥0ˣ) := (χ (q v) : ℂ) * homogeneousAdelicTheta ω f.val (q v)
  have hq : Continuous q := continuous_quotient_mk'.comp τ.continuous
  have hu : Continuous u := ((continuous_subtype_val.comp χ.continuous).mul
    (homogeneousAdelicTheta ω f.val).continuous).comp hq
  apply sectionProfile_inversion u hu
  intro s
  let c := ideleClassNormTwist χ s
  have hc : c ∈ componentVerticalStrip (ideleClassNorm F) (isProperMap_ideleClassNorm F)
      ideleClassNorm_ne_one ω univ := ⟨trivial, fun v ↦ normOneRestriction_unitaryChart
        (ideleClassNorm F) (isProperMap_ideleClassNorm F).continuous χ s v⟩
  have hi := homogeneousThetaMellinIntegral_integrable_on_component τ ω f.val hτ
    (Or.inl f.property) c hc
  have heq (v : ℝ≥0ˣ) : homogeneousAdelicTheta ω f.val (q v) * c (q v) =
      u v * (v.val : ℂ) ^ s := by
    change _ * ((χ _ : ℂ) * ((((ideleNorm F (τ v)).val : ℝ) : ℂ) ^ s)) = _
    rw [hτ]
    dsimp only [u]
    ring
  exact ⟨hi.congr (.of_forall heq), ((exists_globalPolarThetaMellin_prev χ τ hτ).choose_spec f s).1.trans
    (integral_congr_ae (.of_forall heq))⟩

/-- Log-moment profiles of a decay profile are bounded by every power. -/
private theorem schwartzBergman_jet_eq_mellinInv_moment_bound (g : logExponentialDecaySubmodule (univ : Set ℝ)) (a : ℝ) (k : ℕ) :
    ∃ C : ℝ, ∀ t : ℝ, 0 < t →
      ‖(Real.log t : ℂ) ^ k * g.val (Real.log t)‖ ≤ C * t ^ (-a) := by
  let S := logExponentialDecayTwist (univ : Set ℝ) ⟨a, trivial⟩ g
  refine ⟨SchwartzMap.seminorm ℂ k 0 S, fun t ht ↦ ?_⟩
  have hS := SchwartzMap.norm_pow_mul_le_seminorm ℂ S k (Real.log t)
  rw [logExponentialDecayTwist_apply] at hS
  have he : Real.exp (a * Real.log t) = t ^ a := by
    rw [Real.rpow_def_of_pos ht, mul_comm]
  rw [norm_mul, Complex.norm_real, he, Real.norm_of_nonneg (Real.rpow_nonneg ht.le _)] at hS
  have htp : 0 < t ^ a := Real.rpow_pos_of_pos ht a
  rw [Real.rpow_neg ht.le, ← div_eq_mul_inv, le_div_iff₀ htp, norm_mul, norm_pow,
    Complex.norm_real]
  calc ‖Real.log t‖ ^ k * ‖g.val (Real.log t)‖ * t ^ a
      = ‖Real.log t‖ ^ k * (t ^ a * ‖g.val (Real.log t)‖) := by ring
    _ ≤ _ := hS

private theorem schwartzBergman_jet_eq_mellinInv_moment_cont (g : logExponentialDecaySubmodule (univ : Set ℝ)) :
    Continuous g.val := by
  let S := logExponentialDecayTwist (univ : Set ℝ) ⟨0, trivial⟩ g
  have : g.val = S := by
    funext x
    rw [logExponentialDecayTwist_apply]
    simp
  rw [this]
  exact S.continuous

private theorem schwartzBergman_jet_eq_mellinInv_moment_props (g : logExponentialDecaySubmodule (univ : Set ℝ)) (k : ℕ) (s : ℂ) :
    let f := fun t : ℝ ↦ (Real.log t : ℂ) ^ k * g.val (Real.log t)
    MellinConvergent f s ∧ HasDerivAt (mellin f)
      (mellin (fun t : ℝ ↦ (Real.log t : ℂ) ^ (k + 1) * g.val (Real.log t)) s) s := by
  intro f
  have hc : ContinuousOn f (Ioi 0) := by
    intro t ht
    have hl : ContinuousAt Real.log t := Real.continuousAt_log (ne_of_gt ht)
    exact (((Complex.continuous_ofReal.continuousAt.comp hl).pow k).mul
      ((schwartzBergman_jet_eq_mellinInv_moment_cont g).continuousAt.comp hl)).continuousWithinAt
  have hfc : LocallyIntegrableOn f (Ioi 0) := hc.locallyIntegrableOn measurableSet_Ioi
  have hO (a : ℝ) (l : Filter ℝ) (hl : ∀ᶠ t in l, 0 < t) : Asymptotics.IsBigO l f (· ^ (-a)) := by
    obtain ⟨C, hC⟩ := schwartzBergman_jet_eq_mellinInv_moment_bound g a k
    refine Asymptotics.IsBigO.of_bound C ?_
    filter_upwards [hl] with t ht
    rw [Real.norm_of_nonneg (Real.rpow_nonneg ht.le _)]
    exact hC t ht
  have htop : ∀ᶠ t : ℝ in atTop, 0 < t := eventually_gt_atTop 0
  have hbot : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have h1 := mellinConvergent_of_isBigO_rpow hfc (hO (s.re + 1) atTop htop) (by linarith)
    (hO (s.re - 1) _ hbot) (by linarith)
  have h2 := (mellin_hasDerivAt_of_isBigO_rpow hfc (hO (s.re + 1) atTop htop) (by linarith)
    (hO (s.re - 1) _ hbot) (by linarith)).2
  refine ⟨h1, ?_⟩
  convert h2 using 2
  funext t
  simp only [f, Complex.real_smul, pow_succ]
  ring

private theorem schwartzBergman_jet_eq_mellinInv_moment_iter (g : logExponentialDecaySubmodule (univ : Set ℝ)) (m : ℕ) :
    iteratedDeriv m (mellin fun t : ℝ ↦ g.val (Real.log t)) =
      mellin (fun t : ℝ ↦ (Real.log t : ℂ) ^ m * g.val (Real.log t)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ, ih]
    funext s
    exact (schwartzBergman_jet_eq_mellinInv_moment_props g m s).2.deriv

private theorem schwartzBergman_jet_eq_mellinInv_moment_aux (f : SchwartzBergman (univ : Set ℝ)) (ρ : ℂ) (m : ℕ) :
    let φ : ℂ → ℂ := f.val
    let moment := fun t : ℝ ↦ (Real.log t : ℂ) ^ m * mellinInv 0 φ t
    Complex.VerticalIntegrable φ 0 ∧ MellinConvergent moment ρ.re ∧
      iteratedDeriv m φ ρ = mellin moment ρ := by
  intro φ moment
  let M := positiveRealFourierMellin (univ : Set ℝ) isOpen_univ ordConnected_univ univ_nonempty
  let g : logExponentialDecaySubmodule (univ : Set ℝ) := M.symm f
  have hφ : φ = mellin (fun t : ℝ ↦ g.val (Real.log t)) := by
    funext s
    have h := positiveRealFourierMellin_apply (univ : Set ℝ) isOpen_univ ordConnected_univ
      univ_nonempty (M.symm f) s trivial
    rw [M.apply_symm_apply] at h
    exact h
  obtain ⟨T, hT, -⟩ := schwartzBergman_schwartzLine_topology (univ : Set ℝ) isOpen_univ
    ordConnected_univ univ_nonempty
  have hvi : Complex.VerticalIntegrable φ 0 := by
    refine (T f ⟨0, trivial⟩).integrable.congr (Eventually.of_forall fun y ↦ ?_)
    rw [hT]
    simp [weightedVerticalTrace, φ]
  have hinv (t : ℝ) (ht : t ∈ Ioi 0) : mellinInv 0 φ t = g.val (Real.log t) := by
    have hc : MellinConvergent (fun t : ℝ ↦ g.val (Real.log t)) ((0 : ℝ) : ℂ) := by
      simpa using (schwartzBergman_jet_eq_mellinInv_moment_props g 0 0).1
    have hcont : ContinuousAt (fun t : ℝ ↦ g.val (Real.log t)) t :=
      (schwartzBergman_jet_eq_mellinInv_moment_cont g).continuousAt.comp (Real.continuousAt_log (ne_of_gt ht))
    rw [hφ]
    exact mellinInv_mellin_eq 0 _ ht hc (hφ ▸ hvi) hcont
  have heq : EqOn moment (fun t : ℝ ↦ (Real.log t : ℂ) ^ m * g.val (Real.log t)) (Ioi 0) :=
    fun t ht ↦ by simp only [moment, hinv t ht]
  refine ⟨hvi, ?_, ?_⟩
  · have h := (schwartzBergman_jet_eq_mellinInv_moment_props g m (ρ.re : ℂ)).1
    refine IntegrableOn.congr_fun h (fun t ht ↦ ?_) measurableSet_Ioi
    simp only [heq ht]
  · rw [hφ, schwartzBergman_jet_eq_mellinInv_moment_iter]
    refine (setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_)
    simp only [heq ht]

/-- Paper: Equation (8.1.4.6), p. 415, and Equation (8.1.4.24), p. 422.
On the Schwartz–Bergman space, jet evaluation is a logarithmic moment of the inverse
Mellin transform. Both the inverse integral at positive t and the moment converge. -/
theorem schwartzBergman_jet_eq_mellinInv_moment (f : Aℂ) (ρ : ℂ) (m : ℕ) :
    let φ : ℂ → ℂ := f.val
    let moment := fun t : ℝ ↦ (Real.log t : ℂ) ^ m * mellinInv 0 φ t
    Complex.VerticalIntegrable φ 0 ∧ MellinConvergent moment ρ.re ∧
      iteratedDeriv m φ ρ = mellin moment ρ :=
  schwartzBergman_jet_eq_mellinInv_moment_aux f ρ m

/-- Paper: Theorem 8.1.4.2(4), pp. 415–416. On the entire Schwartz–Bergman
space the factorial-normalized derivatives across the closed critical strip are
equicontinuous and bounded in the strong dual.
The estimate holds for all derivative orders. -/
theorem schwartzBergman_normalizedJets_strip :
    let jets := fun i : {z : ℂ // z.re ∈ Icc 0 1} × ℕ ↦
      (i.2.factorial : ℂ)⁻¹ • (entireJet i.1.val i.2).comp schwartzBergmanEntireInclusion
    Equicontinuous (fun i (f : Aℂ) ↦ jets i f) ∧
      Bornology.IsVonNBounded ℂ (range jets) := by
  intro jets
  have hb (f : Aℂ) : Bornology.IsVonNBounded ℂ (range fun i ↦ jets i f) := by
    rw [NormedSpace.isVonNBounded_iff, isBounded_iff_forall_norm_le]
    -- The unit circles about all jet centers lie in the same enlarged strip.
    obtain ⟨M, hM⟩ := f.property.2.2 (-1) 2 (by norm_num) (subset_univ _) 0
    refine ⟨M, forall_mem_range.mpr ?_⟩
    rintro ⟨⟨z, hz⟩, m⟩
    let g := schwartzBergmanEntireInclusion f
    have hcircle (w : ℂ) (hw : w ∈ Metric.sphere z 1) : ‖g.val w‖ ≤ M := by
      have hd := (Complex.abs_re_le_norm (w - z)).trans
        (mem_closedBall_iff_norm.mp (Metric.sphere_subset_closedBall hw))
      rw [Complex.sub_re, abs_le] at hd
      have hs : w.re ∈ Icc (-1 : ℝ) 2 := ⟨by linarith [hd.1, hz.1], by linarith [hd.2, hz.2]⟩
      simpa only [g, schwartzBergmanEntireInclusion_apply, pow_zero, one_mul] using hM ⟨w, hs, rfl⟩
    have hd : Differentiable ℂ (g.val : ℂ → ℂ) := g.property
    have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le m one_pos
      hd.diffContOnCl hcircle
    change ‖(m.factorial : ℂ)⁻¹ * iteratedDeriv m (g.val : ℂ → ℂ) z‖ ≤ M
    rw [norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ (by positivity)]
    simpa only [one_pow, div_one] using h
  have hF := schwartzBergman_frechet univ isOpen_univ inferInstance univ_nonempty
  let : BarrelledSpace ℂ Aℂ := isFrechetTVS_barrelled hF
  obtain ⟨_, _, hm, hc⟩ := hF
  exact ⟨(PolynormableSpace.banach_steinhaus hb).equicontinuous,
    isVonNBounded_range_clm_of_pointwise jets hb⟩

/-- Paper: Theorem 8.1.4.2(4), p. 419. The sum of the L¹ norms on the two boundary
lines, divided by 2π, bounds every factorial-normalized derivative throughout the strip. -/
theorem schwartzBergman_normalizedJet_le_boundary_sum (f : Aℂ) (s : ℂ)
    (hs : s.re ∈ Icc 0 1) (k : ℕ) :
    ‖iteratedDeriv k f.val s‖ / k.factorial ≤
      ((∫ t : ℝ, ‖f.val (-1 + t * Complex.I)‖) + (∫ t : ℝ, ‖f.val (2 + t * Complex.I)‖)) /
        (2 * Real.pi) := by
  have hf : Differentiable ℂ f.val := fun z ↦
    (f.property.2.1 z (mem_univ _)).differentiableAt (Filter.univ_mem' fun _ ↦ mem_univ _)
  let g (z : ℂ) : ℂ := f.val z / (z - s) ^ (k + 1)
  have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hres : complexResidue g s = iteratedDeriv k f.val s / (k.factorial : ℂ) := by
    refine (tendsto_const_nhds.congr' ?_).limUnder_eq
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr' : 0 < r := hr
    have hc : circleIntegral g s r = (2 * (Real.pi : ℂ) * Complex.I / k.factorial) • iteratedDeriv k f.val s := by
      have h1 := hf.differentiableOn.circleIntegral_one_div_sub_center_pow_smul (c := s) hr' k
      refine (circleIntegral.integral_congr hr'.le fun z _ ↦ ?_).trans h1
      change f.val z / (z - s) ^ (k + 1) = (1 / (z - s) ^ (k + 1)) • f.val z
      rw [smul_eq_mul, one_div, div_eq_inv_mul]
    rw [hc, smul_eq_mul, div_mul_eq_mul_div, div_div, mul_comm (k.factorial : ℂ), ← div_div,
      mul_div_cancel_left₀ _ hpi]
  obtain ⟨M₀, hM₀⟩ := f.property.2.2 (-1) 2 (by norm_num) (subset_univ _) 0
  obtain ⟨M₂, hM₂⟩ := f.property.2.2 (-1) 2 (by norm_num) (subset_univ _) 2
  let M : ℝ := max M₀ 0 + max M₂ 0
  have hMnn : 0 ≤ M := by dsimp [M]; positivity
  have hdecay (z : ℂ) (hz : z.re ∈ Icc (-1 : ℝ) 2) : ‖f.val z‖ ≤ M / (1 + z.im ^ 2) := by
    have h0 : ‖f.val z‖ ≤ max M₀ 0 := by
      have := hM₀ ⟨z, hz, rfl⟩
      dsimp only at this
      simp only [pow_zero, one_mul] at this
      exact this.trans (le_max_left _ _)
    have h2 : z.im ^ 2 * ‖f.val z‖ ≤ max M₂ 0 := by
      have := hM₂ ⟨z, hz, rfl⟩
      dsimp only at this
      rw [norm_mul, norm_pow] at this
      have him : z.im ^ 2 ≤ ‖z‖ ^ 2 := by
        rw [← sq_abs z.im]
        exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm z) 2
      exact (mul_le_mul_of_nonneg_right him (norm_nonneg _)).trans (this.trans (le_max_left _ _))
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 1 + z.im ^ 2)]
    nlinarith
  have hline_norm (c : ℝ) (hc : c = -1 ∨ c = 2) (y : ℝ) :
      1 ≤ ‖((c : ℂ) + (y : ℂ) * Complex.I) - s‖ := by
    have hre : 1 ≤ |(((c : ℂ) + (y : ℂ) * Complex.I) - s).re| := by
      simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
      rcases hc with rfl | rfl
      · rw [abs_of_nonpos (by linarith [hs.1])]; linarith [hs.1]
      · rw [abs_of_nonneg (by linarith [hs.2])]; linarith [hs.2]
    exact hre.trans (Complex.abs_re_le_norm _)
  have hg_le (c : ℝ) (hc : c = -1 ∨ c = 2) (y : ℝ) :
      ‖g ((c : ℂ) + (y : ℂ) * Complex.I)‖ ≤ ‖f.val ((c : ℂ) + (y : ℂ) * Complex.I)‖ := by
    dsimp [g]
    rw [norm_div, norm_pow]
    exact div_le_self (norm_nonneg _) (one_le_pow₀ (hline_norm c hc y))
  have hf_int (c : ℝ) (hc : c = -1 ∨ c = 2) :
      Integrable (fun y : ℝ ↦ ‖f.val ((c : ℂ) + (y : ℂ) * Complex.I)‖) := by
    have hmem : c ∈ Icc (-1 : ℝ) 2 := by rcases hc with rfl | rfl <;> constructor <;> norm_num
    have hcont : Continuous (fun y : ℝ ↦ ‖f.val ((c : ℂ) + (y : ℂ) * Complex.I)‖) :=
      continuous_norm.comp (hf.continuous.comp (by fun_prop))
    refine (integrable_inv_one_add_sq.const_mul M).mono' hcont.aestronglyMeasurable
      (.of_forall fun y ↦ ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _), ← div_eq_mul_inv]
    simpa only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
      Complex.mul_im, zero_add] using hdecay ((c : ℂ) + (y : ℂ) * Complex.I) (by simpa using hmem)
  have hg_int (c : ℝ) (hc : c = -1 ∨ c = 2) :
      Integrable (fun y : ℝ ↦ g ((c : ℂ) + (y : ℂ) * Complex.I)) := by
    have hcont : Continuous (fun y : ℝ ↦ g ((c : ℂ) + (y : ℂ) * Complex.I)) := by
      refine (hf.continuous.comp (by fun_prop)).div
        (((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).sub
          continuous_const).pow _) fun y ↦ ?_
      exact pow_ne_zero _ (norm_pos_iff.mp (lt_of_lt_of_le one_pos (hline_norm c hc y)))
    exact (hf_int c hc).mono' hcont.aestronglyMeasurable (.of_forall (hg_le c hc))
  have hrect (T : ℝ) (hT : |s.im| + 1 < T) :
      (∫ x in (-1 : ℝ)..2, g ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) -
        (∫ x in (-1 : ℝ)..2, g ((x : ℂ) + (T : ℂ) * Complex.I)) +
        Complex.I * (∫ y in (-T)..T, g ((2 : ℂ) + (y : ℂ) * Complex.I)) -
        Complex.I * (∫ y in (-T)..T, g ((-1 : ℂ) + (y : ℂ) * Complex.I)) =
        (2 * (Real.pi : ℂ) * Complex.I) * (iteratedDeriv k f.val s / (k.factorial : ℂ)) := by
    have hTpos : 0 < T := by linarith [abs_nonneg s.im]
    have hmer : MeromorphicOn g (Icc (-1 : ℝ) 2 ×ℂ Icc (-T) T) := fun z _ ↦
      (hf.analyticAt z).meromorphicAt.div (((analyticAt_id.sub analyticAt_const).pow (k + 1)).meromorphicAt)
    have hsIn : s ∈ Ioo (-1 : ℝ) 2 ×ℂ Ioo (-T) T := by
      refine ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, ?_⟩
      have habs := abs_le.mp (show |s.im| ≤ T - 1 by linarith)
      exact ⟨by linarith [habs.1], by linarith [habs.2]⟩
    have hOut : ∀ ρ ∈ Icc (-1 : ℝ) 2 ×ℂ Icc (-T) T, ρ ∉ ({s} : Finset ℂ) → 0 ≤ meromorphicOrderAt g ρ := by
      intro ρ _ hρ
      have hne : ρ ≠ s := by simpa using hρ
      exact ((hf.analyticAt ρ).div ((analyticAt_id.sub analyticAt_const).pow (k + 1))
        (pow_ne_zero _ (sub_ne_zero.mpr hne))).meromorphicOrderAt_nonneg
    have h := rectangleIntegral_eq_sum_complexResidue (g := g) (σ₁ := -1) (σ₂ := 2) (t₁ := -T) (t₂ := T)
      (by norm_num) (by linarith) {s} hmer (by simpa using hsIn) hOut
    simpa only [Finset.sum_singleton, hres, Complex.ofReal_neg, Complex.ofReal_one,
      Complex.ofReal_ofNat] using h
  have hhoriz (sgn : ℝ) (hsgn : sgn = 1 ∨ sgn = -1) :
      Tendsto (fun T : ℝ ↦ ∫ x in (-1 : ℝ)..2, g ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I))
        atTop (𝓝 0) := by
    have hbound : Tendsto (fun T : ℝ ↦ (M / (1 + T ^ 2)) * |(2 : ℝ) - (-1)|) atTop (𝓝 0) := by
      have h1 : Tendsto (fun T : ℝ ↦ 1 + T ^ 2) atTop atTop :=
        tendsto_atTop_add_const_left _ 1 (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
      have h2 := tendsto_const_nhds (x := M).div_atTop h1
      simpa only [zero_mul] using h2.mul_const |(2 : ℝ) - (-1)|
    refine squeeze_zero_norm' ?_ hbound
    filter_upwards [eventually_gt_atTop (|s.im| + 1)] with T hT
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx ↦ ?_
    rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 2)] at hx
    have hxIcc : x ∈ Icc (-1 : ℝ) 2 := ⟨hx.1.le, hx.2⟩
    have hdist : 1 ≤ ‖((x : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I) - s‖ := by
      have him : 1 ≤ |(((x : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I) - s).im| := by
        simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
          Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
        rcases hsgn with rfl | rfl
        · rw [one_mul, abs_of_nonneg (by linarith [le_abs_self s.im])]
          linarith [le_abs_self s.im]
        · rw [neg_one_mul, abs_of_nonpos (by linarith [neg_le_abs s.im])]
          linarith [neg_le_abs s.im]
      exact him.trans (Complex.abs_im_le_norm _)
    have hle : ‖g ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I)‖ ≤
        ‖f.val ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I)‖ := by
      dsimp [g]
      rw [norm_div, norm_pow]
      exact div_le_self (norm_nonneg _) (one_le_pow₀ hdist)
    refine hle.trans ?_
    have hsq : (sgn * T) ^ 2 = T ^ 2 := by rcases hsgn with rfl | rfl <;> ring
    simpa only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
      Complex.mul_im, zero_add, hsq] using
        hdecay ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I) (by simpa using hxIcc)
  have hv2 : Tendsto (fun T : ℝ ↦ ∫ y in (-T)..T, g ((2 : ℂ) + (y : ℂ) * Complex.I))
      atTop (𝓝 (∫ y : ℝ, g ((2 : ℂ) + (y : ℂ) * Complex.I))) :=
    intervalIntegral_tendsto_integral (by simpa using hg_int 2 (Or.inr rfl))
      tendsto_neg_atTop_atBot tendsto_id
  have hv1 : Tendsto (fun T : ℝ ↦ ∫ y in (-T)..T, g ((-1 : ℂ) + (y : ℂ) * Complex.I))
      atTop (𝓝 (∫ y : ℝ, g ((-1 : ℂ) + (y : ℂ) * Complex.I))) :=
    intervalIntegral_tendsto_integral (by simpa using hg_int (-1) (Or.inl rfl))
      tendsto_neg_atTop_atBot tendsto_id
  have hlim_lhs : Tendsto (fun T : ℝ ↦
      (∫ x in (-1 : ℝ)..2, g ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) -
        (∫ x in (-1 : ℝ)..2, g ((x : ℂ) + (T : ℂ) * Complex.I)) +
        Complex.I * (∫ y in (-T)..T, g ((2 : ℂ) + (y : ℂ) * Complex.I)) -
        Complex.I * (∫ y in (-T)..T, g ((-1 : ℂ) + (y : ℂ) * Complex.I))) atTop
      (𝓝 (Complex.I * (∫ y : ℝ, g ((2 : ℂ) + (y : ℂ) * Complex.I)) -
        Complex.I * (∫ y : ℝ, g ((-1 : ℂ) + (y : ℂ) * Complex.I)))) := by
    have hbot := by simpa only [neg_one_mul] using hhoriz (-1) (Or.inr rfl)
    have htop := by simpa only [one_mul] using hhoriz 1 (Or.inl rfl)
    simpa only [sub_zero, zero_add] using
      (((hbot.sub htop).add (hv2.const_mul Complex.I)).sub (hv1.const_mul Complex.I))
  have hlim_rhs : Tendsto (fun T : ℝ ↦
      (∫ x in (-1 : ℝ)..2, g ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) -
        (∫ x in (-1 : ℝ)..2, g ((x : ℂ) + (T : ℂ) * Complex.I)) +
        Complex.I * (∫ y in (-T)..T, g ((2 : ℂ) + (y : ℂ) * Complex.I)) -
        Complex.I * (∫ y in (-T)..T, g ((-1 : ℂ) + (y : ℂ) * Complex.I))) atTop
      (𝓝 ((2 * (Real.pi : ℂ) * Complex.I) * (iteratedDeriv k f.val s / (k.factorial : ℂ)))) :=
    tendsto_const_nhds.congr' (by filter_upwards [eventually_gt_atTop (|s.im| + 1)] with T hT; exact (hrect T hT).symm)
  have heq := tendsto_nhds_unique hlim_lhs hlim_rhs
  have hform : iteratedDeriv k f.val s / (k.factorial : ℂ) =
      ((∫ y : ℝ, g ((2 : ℂ) + (y : ℂ) * Complex.I)) -
        (∫ y : ℝ, g ((-1 : ℂ) + (y : ℂ) * Complex.I))) / (2 * (Real.pi : ℂ)) := by
    have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 := by simp [Real.pi_ne_zero]
    rw [eq_div_iff h2pi]
    apply mul_right_cancel₀ Complex.I_ne_zero
    linear_combination -heq
  have h2pipos : 0 < 2 * Real.pi := by positivity
  calc
    ‖iteratedDeriv k f.val s‖ / k.factorial
        = ‖iteratedDeriv k f.val s / (k.factorial : ℂ)‖ := by rw [norm_div, Complex.norm_natCast]
    _ = ‖(∫ y : ℝ, g ((2 : ℂ) + (y : ℂ) * Complex.I)) -
          (∫ y : ℝ, g ((-1 : ℂ) + (y : ℂ) * Complex.I))‖ / (2 * Real.pi) := by
        rw [hform, norm_div, show ‖(2 * (Real.pi : ℂ))‖ = 2 * Real.pi by
          rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.norm_real,
            Real.norm_of_nonneg h2pipos.le]]
    _ ≤ (‖∫ y : ℝ, g ((2 : ℂ) + (y : ℂ) * Complex.I)‖ +
          ‖∫ y : ℝ, g ((-1 : ℂ) + (y : ℂ) * Complex.I)‖) / (2 * Real.pi) := by
        gcongr; exact norm_sub_le _ _
    _ ≤ ((∫ y : ℝ, ‖g ((2 : ℂ) + (y : ℂ) * Complex.I)‖) +
          (∫ y : ℝ, ‖g ((-1 : ℂ) + (y : ℂ) * Complex.I)‖)) / (2 * Real.pi) := by
        gcongr <;> exact norm_integral_le_integral_norm _
    _ ≤ ((∫ y : ℝ, ‖f.val ((2 : ℂ) + (y : ℂ) * Complex.I)‖) +
          (∫ y : ℝ, ‖f.val ((-1 : ℂ) + (y : ℂ) * Complex.I)‖)) / (2 * Real.pi) := by
        refine div_le_div_of_nonneg_right (add_le_add ?_ ?_) h2pipos.le
        · exact integral_mono (by simpa using (hg_int 2 (Or.inr rfl)).norm)
            (by simpa using hf_int 2 (Or.inr rfl))
            (fun y ↦ by simpa using hg_le 2 (Or.inr rfl) y)
        · exact integral_mono (by simpa using (hg_int (-1) (Or.inl rfl)).norm)
            (by simpa using hf_int (-1) (Or.inl rfl))
            (fun y ↦ by simpa using hg_le (-1) (Or.inl rfl) y)
    _ = ((∫ t : ℝ, ‖f.val (-1 + t * Complex.I)‖) + (∫ t : ℝ, ‖f.val (2 + t * Complex.I)‖)) /
          (2 * Real.pi) := by rw [add_comm]

/-- Every zero of the regularized completed Hecke L-function lies in the closed critical strip. -/
private theorem regularizedCompletedHeckeL_zero_re_mem_Icc (ρ : ℂ)
    (hρ : (regularizedCompletedHeckeL χ τ hτ L hL hEq).val ρ = 0) :
    ρ.re ∈ Icc (0 : ℝ) 1 := by
  classical
  let x₀ := (existsUnique_ideleNormSection_character_phase χ τ hτ).exists.choose
  let b := (x₀ : ℂ) * Complex.I
  let δ : ℕ := if χ.toMonoidHom.comp (ideleClassNorm F).ker.subtype = 1 then 1 else 0
  let P (s : ℂ) := (s + b) ^ δ * (1 - s - b) ^ δ
  let φ : ℂ → ℂ := P * L
  have hb : b.re = 0 := by simp [b]
  have hP : Differentiable ℂ P := by dsimp [P]; fun_prop
  have hmer : MeromorphicOn φ univ := fun s hs ↦ (hP.analyticAt s).meromorphicAt.mul (hL hs).meromorphicAt
  have hne_of (hLne : L ρ ≠ 0) (hPne : P ρ ≠ 0) : False := by
    have hLa : AnalyticAt ℂ L ρ :=
      (hL (mem_univ ρ)).meromorphicOrderAt_nonneg_iff_analyticAt.mp
        ((hL (mem_univ ρ)).meromorphicOrderAt_eq_zero_iff.mpr hLne).ge
    have hφa : AnalyticAt ℂ φ ρ := (hP.analyticAt ρ).mul hLa
    have hval : toMeromorphicNFOn φ univ ρ = φ ρ := by
      rw [toMeromorphicNFOn_eq_toMeromorphicNFAt hmer (mem_univ ρ),
        toMeromorphicNFAt_eq_self.mpr hφa.meromorphicNFAt]
    have h0 : φ ρ = 0 := hval.symm.trans hρ
    exact mul_ne_zero hPne hLne h0
  refine ⟨?_, ?_⟩
  · by_contra! hlt
    have h1 : 1 < (1 - ρ).re := by simp; linarith
    obtain ⟨Ldual, hLdual, hEqdual⟩ := completedHeckeL_exists_continuation χ⁻¹
    obtain ⟨ε, _, hεne, hFE⟩ := completedHeckeL_continuation_functionalEquation χ L Ldual
      hL hEq hLdual hEqdual
    have hLdual_ne : Ldual (1 - ρ) ≠ 0 := by
      rw [show Ldual (1 - ρ) = completedHeckeL χ⁻¹ ⟨1 - ρ, h1⟩ from hEqdual ⟨1 - ρ, h1⟩,
        completedHeckeL]
      exact mul_ne_zero (heckeGammaFactor_ne_zero_of_re_pos χ⁻¹ (by linarith))
        (finiteHeckeL_ne_zero_of_one_lt_re χ⁻¹ ⟨1 - ρ, h1⟩)
    have hLne : L ρ ≠ 0 := fun h0 ↦ hLdual_ne (by rw [hFE ρ, h0, mul_zero])
    have hPne : P ρ ≠ 0 := by
      refine mul_ne_zero (pow_ne_zero _ fun h0 ↦ ?_) (pow_ne_zero _ fun h0 ↦ ?_)
      · have := congrArg Complex.re h0; simp only [Complex.add_re, hb, Complex.zero_re] at this; linarith
      · have := congrArg Complex.re h0; simp only [Complex.sub_re, Complex.one_re, hb, Complex.zero_re] at this; linarith
    exact hne_of hLne hPne
  · by_contra! hgt
    have hLne : L ρ ≠ 0 := by
      rw [show L ρ = completedHeckeL χ ⟨ρ, hgt⟩ from hEq ⟨ρ, hgt⟩, completedHeckeL]
      exact mul_ne_zero (heckeGammaFactor_ne_zero_of_re_pos χ (by linarith))
        (finiteHeckeL_ne_zero_of_one_lt_re χ ⟨ρ, hgt⟩)
    have hPne : P ρ ≠ 0 := by
      refine mul_ne_zero (pow_ne_zero _ fun h0 ↦ ?_) (pow_ne_zero _ fun h0 ↦ ?_)
      · have := congrArg Complex.re h0; simp only [Complex.add_re, hb, Complex.zero_re] at this; linarith
      · have := congrArg Complex.re h0; simp only [Complex.sub_re, Complex.one_re, hb, Complex.zero_re] at this; linarith
    exact hne_of hLne hPne

/-- Paper: Theorem 8.1.4.2(4), p. 415. The normalized jets at the zeros of Λ,
up to their multiplicities, descend to an equicontinuous family on X/Y whose range
is bounded in the strong dual. -/
theorem schwartzBergman_normalizedJets :
    let Λ := regularizedCompletedHeckeL χ τ hτ L hL hEq
    let Q := Aℂ ⧸ schwartzBergmanDivisible Λ
    let indices := {i : ℂ × ℕ // Λ.val i.1 = 0 ∧ (i.2 : ℕ∞) < analyticOrderAt (Λ.val : ℂ → ℂ) i.1}
    ∃ jets : indices → StrongDual ℂ Q,
      (∀ i (f : Aℂ), jets i (Submodule.Quotient.mk f) =
        iteratedDeriv i.val.2 f.val i.val.1 / i.val.2.factorial) ∧
      Equicontinuous (fun i (q : Q) ↦ jets i q) ∧ Bornology.IsVonNBounded ℂ (range jets) := by
  intro Λ Q indices
  let raw (i : indices) : StrongDual ℂ Aℂ :=
    (i.val.2.factorial : ℂ)⁻¹ • (entireJet i.val.1 i.val.2).comp schwartzBergmanEntireInclusion
  have hker (i : indices) : schwartzBergmanDivisible Λ ≤ (raw i).ker := by
    intro f hf
    change ((i.val.2.factorial : ℂ)⁻¹) • entireJet i.val.1 i.val.2 (schwartzBergmanEntireInclusion f) = 0
    have hmem : entireJet i.val.1 i.val.2 ∈ entireIdealAnnihilator Λ :=
      entireJet_mem_entireIdealAnnihilator Λ i.val.1 i.val.2 i.property.2
    have hzero : entireJet i.val.1 i.val.2 (schwartzBergmanEntireInclusion f) = 0 := by
      simp only [entireIdealAnnihilator, Submodule.mem_comap, Submodule.mem_dualAnnihilator] at hmem
      exact hmem _ hf
    rw [hzero, smul_zero]
  let jets (i : indices) : StrongDual ℂ Q := (schwartzBergmanDivisible Λ).liftQL (raw i) (hker i)
  have heval (i : indices) (f : Aℂ) :
      jets i (Submodule.Quotient.mk f) = iteratedDeriv i.val.2 f.val i.val.1 / i.val.2.factorial := by
    change (i.val.2.factorial : ℂ)⁻¹ *
      iteratedDeriv i.val.2 ((schwartzBergmanEntireInclusion f).val : ℂ → ℂ) i.val.1 = _
    rw [show ((schwartzBergmanEntireInclusion f).val : ℂ → ℂ) = f.val from
      funext (schwartzBergmanEntireInclusion_apply f), inv_mul_eq_div]
  have hb (q : Q) : Bornology.IsVonNBounded ℂ (range fun i ↦ jets i q) := by
    obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [NormedSpace.isVonNBounded_iff, isBounded_iff_forall_norm_le]
    refine ⟨((∫ t : ℝ, ‖f.val (-1 + t * Complex.I)‖) + (∫ t : ℝ, ‖f.val (2 + t * Complex.I)‖)) /
      (2 * Real.pi), forall_mem_range.mpr fun i ↦ ?_⟩
    rw [heval i f, norm_div, Complex.norm_natCast]
    exact schwartzBergman_normalizedJet_le_boundary_sum f i.val.1
      (regularizedCompletedHeckeL_zero_re_mem_Icc χ τ hτ L hL hEq i.val.1 i.property.1) i.val.2
  have hF := schwartzBergman_frechet univ isOpen_univ ordConnected_univ univ_nonempty
  have hP : IsClosed (schwartzBergmanDivisible Λ : Set Aℂ) := schwartzBergmanDivisible_isClosed Λ
  let : IsClosed (schwartzBergmanDivisible Λ : Set Aℂ) := hP
  have hFQ := isFrechetTVS_quotient hF (schwartzBergmanDivisible Λ) hP
  obtain ⟨hT, hP', hM, hC⟩ := hFQ
  let : IsTopologicalAddGroup Q := hT
  let : PolynormableSpace ℂ Q := hP'
  let : ContinuousSMul ℂ Q := PolynormableSpace.continuousSMul ℂ Q
  let : UniformSpace Q := IsTopologicalAddGroup.rightUniformSpace Q
  let : IsUniformAddGroup Q := isUniformAddGroup_of_addCommGroup
  let : CompleteSpace Q := hC
  let : BarrelledSpace ℂ Q := isFrechetTVS_barrelled ⟨hT, hP', hM, hC⟩
  exact ⟨jets, heval, (PolynormableSpace.banach_steinhaus hb).equicontinuous,
    isVonNBounded_range_clm_of_pointwise jets hb⟩

/-- Paper: Theorem 8.1.4.3(1), p. 421.
The finite Euler correction multiplies the regularized completed L-function by the
reciprocal factors of the selected places, with factor one at ramified places. -/
theorem orbitalHeckeGenerator_differentiable (S₀ : Finset Primes) :
    Differentiable ℂ (fun s ↦
      reciprocalPartialHeckeEulerProduct χ S₀ s *
        (regularizedCompletedHeckeL χ τ hτ L hL hEq).val s) := by
  classical
  refine Differentiable.mul ?_ (regularizedCompletedHeckeL χ τ hτ L hL hEq).property
  unfold reciprocalPartialHeckeEulerProduct
  apply Differentiable.fun_finsetProd
  intro v _
  by_cases hv : (ideleClassNormTwist χ 0).IsUnramifiedAt v
  · simp only [finiteHeckeEulerFactor, ite_eq_left hv, inv_inv]
    have hq : (v.asIdeal.absNorm : ℂ) ≠ 0 := by
      exact_mod_cast (Ideal.absNorm_eq_zero_iff.not.mpr v.ne_bot)
    exact (differentiable_const _).sub ((differentiable_const _).mul
      (differentiable_id.neg.const_cpow (.inl hq)))
  · simp only [finiteHeckeEulerFactor, ite_eq_right hv, inv_one]
    exact differentiable_const _

/-- Paper: Theorem 8.1.4.3(1), p. 421.
The entire generator of the orbital ideal is the finite Euler correction of the regularized
completed Hecke L-function. -/
def orbitalHeckeGenerator (S₀ : Finset Primes) : Entire :=
  let g := fun s ↦ reciprocalPartialHeckeEulerProduct χ S₀ s *
    (regularizedCompletedHeckeL χ τ hτ L hL hEq).val s
  let hg := orbitalHeckeGenerator_differentiable χ τ hτ L hL hEq S₀
  ⟨⟨g, hg.continuous⟩, hg⟩

/-- Paper: Theorem 8.1.4.3(1), p. 421.
Removing an empty set of Euler factors recovers the spectral generator. -/
theorem orbitalHeckeGenerator_empty :
    orbitalHeckeGenerator χ τ hτ L hL hEq ∅ = regularizedCompletedHeckeL χ τ hτ L hL hEq :=
  by
  apply Subtype.ext
  apply ContinuousMap.ext
  intro s
  simp [orbitalHeckeGenerator, reciprocalPartialHeckeEulerProduct]

/-- Paper: Theorem 8.1.4.3(1), p. 421. Removing any collection of ramified places
leaves the primitive generator unchanged. -/
theorem orbitalHeckeGenerator_of_ramified (S₀ : Finset Primes)
    (h : ∀ v ∈ S₀, ¬(ideleClassNormTwist χ 0).IsUnramifiedAt v) :
    orbitalHeckeGenerator χ τ hτ L hL hEq S₀ = regularizedCompletedHeckeL χ τ hτ L hL hEq := by
  classical
  apply Subtype.ext
  apply ContinuousMap.ext
  intro s
  change reciprocalPartialHeckeEulerProduct χ S₀ s *
    (regularizedCompletedHeckeL χ τ hτ L hL hEq).val s = _
  have h1 : reciprocalPartialHeckeEulerProduct χ S₀ s = 1 :=
    Finset.prod_eq_one fun v hv ↦ by rw [finiteHeckeEulerFactor, ite_eq_right (h v hv), inv_one]
  rw [h1, one_mul]

open Classical in
/-- The analytic order of a reciprocal finite Euler factor is `1` at a zero of an unramified
factor and `0` otherwise. -/
private theorem orbitalHeckeGenerator_order_factor (v : Primes) (s : ℂ) :
    analyticOrderAt (fun z ↦ (finiteHeckeEulerFactor χ v z)⁻¹) s =
      if (ideleClassNormTwist χ 0).IsUnramifiedAt v ∧
        (v.asIdeal.absNorm : ℂ) ^ s = (ideleClassNormTwist χ 0).localValue v then 1 else 0 := by
  by_cases hv : (ideleClassNormTwist χ 0).IsUnramifiedAt v
  · have hq1 : (1 : ℝ) < (v.asIdeal.absNorm : ℝ) := by
      exact_mod_cast HeightOneSpectrum.one_lt_absNorm v
    have hq0 : (v.asIdeal.absNorm : ℂ) ≠ 0 := by
      exact_mod_cast (zero_lt_one.trans (HeightOneSpectrum.one_lt_absNorm v)).ne'
    have hpow0 : (v.asIdeal.absNorm : ℂ) ^ s ≠ 0 := by
      rw [Complex.cpow_def_of_ne_zero hq0]
      exact Complex.exp_ne_zero _
    set a := (ideleClassNormTwist χ 0).localValue v
    have hfun : (fun z ↦ (finiteHeckeEulerFactor χ v z)⁻¹) =
        fun z ↦ 1 - a * (v.asIdeal.absNorm : ℂ) ^ (-z) := by
      funext z
      rw [finiteHeckeEulerFactor, ite_eq_left hv, inv_inv]
    have ha : AnalyticAt ℂ (fun z ↦ 1 - a * (v.asIdeal.absNorm : ℂ) ^ (-z)) s := by
      rw [← hfun]
      exact (reciprocalEulerProduct_over_prime_order_le_factor χ v s).1
    have hiff : (v.asIdeal.absNorm : ℂ) ^ s = a ↔ 1 - a * (v.asIdeal.absNorm : ℂ) ^ (-s) = 0 := by
      rw [Complex.cpow_neg, sub_eq_zero, ← div_eq_mul_inv, eq_div_iff hpow0, one_mul, eq_comm]
    rw [hfun]
    by_cases h0 : (v.asIdeal.absNorm : ℂ) ^ s = a
    · have hzero : 1 - a * (v.asIdeal.absNorm : ℂ) ^ (-s) = 0 := hiff.mp h0
      have hd : HasDerivAt (fun z ↦ 1 - a * (v.asIdeal.absNorm : ℂ) ^ (-z))
          (a * (v.asIdeal.absNorm : ℂ) ^ (-s) * Complex.log (v.asIdeal.absNorm : ℂ)) s := by
        have hpow := (hasDerivAt_neg' s).const_cpow (Or.inl hq0)
        convert (hpow.const_mul a).const_sub 1 using 1
        ring
      have hlog : Complex.log (v.asIdeal.absNorm : ℂ) ≠ 0 := by
        rw [← Complex.natCast_log]
        exact_mod_cast (Real.log_pos hq1).ne'
      have hder : deriv (fun z ↦ 1 - a * (v.asIdeal.absNorm : ℂ) ^ (-z)) s ≠ 0 := by
        rw [hd.deriv, (sub_eq_zero.mp hzero).symm, one_mul]
        exact hlog
      rw [ite_eq_left ⟨hv, h0⟩]
      exact ha.analyticOrderAt_eq_one_of_zero_deriv_ne_zero hzero hder
    · rw [ite_eq_right (fun h : _ ∧ _ ↦ h0 h.2)]
      exact analyticOrderAt_eq_zero.mpr (Or.inr fun hz ↦ h0 (hiff.mpr hz))
  · have hfun : (fun z ↦ (finiteHeckeEulerFactor χ v z)⁻¹) = fun _ ↦ 1 := by
      funext z
      rw [finiteHeckeEulerFactor, ite_eq_right hv, inv_one]
    rw [hfun, ite_eq_right (fun h : _ ∧ _ ↦ hv h.1)]
    exact analyticOrderAt_eq_zero.mpr (Or.inr one_ne_zero)

open Classical in
/-- Paper: Theorem 8.1.4.3(1), p. 421. The order at each point adds the primitive
order to the number of vanishing unramified Euler factors, across all rational primes. -/
theorem orbitalHeckeGenerator_order (S₀ : Finset Primes) (s : ℂ) :
    analyticOrderAt ((orbitalHeckeGenerator χ τ hτ L hL hEq S₀).val : ℂ → ℂ) s =
      analyticOrderAt ((regularizedCompletedHeckeL χ τ hτ L hL hEq).val : ℂ → ℂ) s +
      ((S₀.filter fun v ↦ (ideleClassNormTwist χ 0).IsUnramifiedAt v ∧
        (v.asIdeal.absNorm : ℂ) ^ s = (ideleClassNormTwist χ 0).localValue v).card : ℕ∞) := by
  have hprodA : AnalyticAt ℂ (reciprocalPartialHeckeEulerProduct χ S₀) s :=
    S₀.analyticAt_fun_prod fun v _ ↦ (reciprocalEulerProduct_over_prime_order_le_factor χ v s).1
  have hLA : AnalyticAt ℂ ((regularizedCompletedHeckeL χ τ hτ L hL hEq).val : ℂ → ℂ) s :=
    (regularizedCompletedHeckeL χ τ hτ L hL hEq).property.analyticAt s
  have hmul : ((orbitalHeckeGenerator χ τ hτ L hL hEq S₀).val : ℂ → ℂ) =
      reciprocalPartialHeckeEulerProduct χ S₀ *
        ((regularizedCompletedHeckeL χ τ hτ L hL hEq).val : ℂ → ℂ) := rfl
  rw [hmul, analyticOrderAt_mul hprodA hLA, add_comm]
  congr 1
  clear hprodA hmul
  induction S₀ using Finset.induction_on with
  | empty =>
    have he : reciprocalPartialHeckeEulerProduct χ ∅ = fun _ ↦ 1 := by
      funext z; exact Finset.prod_empty
    rw [he]
    simp only [Finset.filter_empty, Finset.card_empty, Nat.cast_zero]
    exact analyticOrderAt_eq_zero.mpr (Or.inr one_ne_zero)
  | @insert v T hv ih =>
    have hTA : AnalyticAt ℂ (reciprocalPartialHeckeEulerProduct χ T) s :=
      T.analyticAt_fun_prod fun w _ ↦ (reciprocalEulerProduct_over_prime_order_le_factor χ w s).1
    have hvA : AnalyticAt ℂ (fun z ↦ (finiteHeckeEulerFactor χ v z)⁻¹) s :=
      (reciprocalEulerProduct_over_prime_order_le_factor χ v s).1
    have hins : reciprocalPartialHeckeEulerProduct χ (insert v T) =
        (fun z ↦ (finiteHeckeEulerFactor χ v z)⁻¹) * reciprocalPartialHeckeEulerProduct χ T := by
      funext z
      exact Finset.prod_insert hv
    rw [hins, analyticOrderAt_mul hvA hTA, orbitalHeckeGenerator_order_factor χ v s, ih]
    by_cases hp : (ideleClassNormTwist χ 0).IsUnramifiedAt v ∧
        (v.asIdeal.absNorm : ℂ) ^ s = (ideleClassNormTwist χ 0).localValue v
    · rw [ite_eq_left hp, Finset.filter_insert, ite_eq_left hp,
        Finset.card_insert_of_notMem (fun h ↦ hv (Finset.mem_filter.mp h).1),
        Nat.cast_add_one, add_comm]
    · rw [ite_eq_right hp, zero_add, Finset.filter_insert, ite_eq_right hp]

private theorem orbitalHeckeGenerator_order_at_canceled_pole_factor (χ : U𝔽) (b : ℂ)
    (hχ : ∀ g : C𝔽, (χ g : ℂ) = (((ideleClassNorm F g : ℝ≥0) : ℝ) : ℂ) ^ b)
    (v : Primes) (s : ℂ) :
    (finiteHeckeEulerFactor χ v s)⁻¹ = 1 - (v.asIdeal.absNorm : ℂ) ^ (-(s + b)) := by
  classical
  have hval (u : (v.adicCompletion F)ˣ) :
      (ideleClassNormTwist χ 0).restrict v u = (‖(u : v.adicCompletion F)‖ : ℂ) ^ b := by
    rw [HeckeCharacter.restrict, MulChar.ofUnitHom_coe]
    let g := IdeleClassGroup.ofAdicCompletion (𝓞 F) F v u
    change (χ g : ℂ) * _ ^ (0 : ℂ) = _
    rw [Complex.cpow_zero, mul_one, hχ,
      show ideleClassNorm F g = _ from ideleClassNorm_ofAdicCompletion F v u]
    rfl
  have hu : (ideleClassNormTwist χ 0).IsUnramifiedAt v := by
    apply HeckeCharacter.isUnramifiedAt_iff.mpr
    intro x
    let u := Units.map (v.adicCompletionIntegers F).subtype.toMonoidHom x
    change (ideleClassNormTwist χ 0).restrict v u = 1
    rw [hval, show ‖(u : v.adicCompletion F)‖ = 1 from ?_, Complex.ofReal_one, Complex.one_cpow]
    apply Valued.toNormedField.norm_eq_one_iff.mpr
    exact HeightOneSpectrum.adicCompletionIntegers.mem_units_iff_valued_eq_one.mp
      (show u ∈ (v.adicCompletionIntegers F).units from ⟨x.val.property, x.inv.property⟩)
  let val : Valuation (v.adicCompletion F) (WithZero (Multiplicative ℤ)) := Valued.v
  obtain ⟨π, hπ⟩ := val.exists_isUniformizer_of_isCyclic_of_nontrivial
  let u := Units.mk0 (π : v.adicCompletion F) hπ.ne_zero
  have hn : ‖(u : v.adicCompletion F)‖ = (v.asIdeal.absNorm : ℝ)⁻¹ :=
    norm_uniformizer_adicCompletion v _ hπ
  have hq : (v.asIdeal.absNorm : ℂ) ≠ 0 := by
    exact_mod_cast (zero_lt_one.trans (HeightOneSpectrum.one_lt_absNorm v)).ne'
  rw [finiteHeckeEulerFactor, ite_eq_left hu, inv_inv, hu.localValue_eq u hπ, hval, hn,
    Complex.ofReal_inv, Complex.inv_cpow_ofReal_nonneg (Nat.cast_nonneg _) b, ← Complex.cpow_neg,
    Complex.ofReal_natCast, ← Complex.cpow_add _ _ hq, neg_add, add_comm (-b)]

/-- Paper: Theorem 8.1.4.3(1), p. 421. At the canceled pole on the
imaginary axis of a pure norm power, every removed finite place adds one jet. -/
theorem orbitalHeckeGenerator_order_at_canceled_pole (S₀ : Finset Primes)
    (hχ : χ.toMonoidHom.comp (ideleClassNorm F).ker.subtype = 1) :
    let x := (existsUnique_ideleNormSection_character_phase χ τ hτ).exists.choose
    let g := orbitalHeckeGenerator χ τ hτ L hL hEq S₀
    analyticOrderAt (g.val : ℂ → ℂ) (-((x : ℂ) * Complex.I)) = (S₀.card : ℕ∞) := by
  classical
  let x := (existsUnique_ideleNormSection_character_phase χ τ hτ).exists.choose
  let b := (x : ℂ) * Complex.I
  have hpower (g : C𝔽) : (χ g : ℂ) = (((ideleClassNorm F g : ℝ≥0) : ℝ) : ℂ) ^ b := by
    let t := ideleClassNorm F g
    let k : C𝔽 := QuotientGroup.mk (τ t)
    have hk : ideleClassNorm F k = t := hτ t
    have hg : g / k ∈ (ideleClassNorm F).ker := by simp [MonoidHom.mem_ker, hk, t]
    have h1 : χ (g / k) = 1 := DFunLike.congr_fun hχ (⟨_, hg⟩ : (ideleClassNorm F).ker)
    have he : χ g = χ k := div_eq_one.mp ((map_div χ g k).symm.trans h1)
    rw [he]
    exact (existsUnique_ideleNormSection_character_phase χ τ hτ).exists.choose_spec t
  let G (T : Finset Primes) : ℂ → ℂ := (orbitalHeckeGenerator χ τ hτ L hL hEq T).val
  change analyticOrderAt (G S₀) (-b) = _
  induction S₀ using Finset.induction_on with
  | empty =>
    change analyticOrderAt ((orbitalHeckeGenerator χ τ hτ L hL hEq ∅).val : ℂ → ℂ) (-b) = 0
    rw [orbitalHeckeGenerator_empty]
    exact analyticOrderAt_eq_zero.mpr (.inr
      (regularizedCompletedHeckeL_ne_zero_at_canceled_poles χ τ hτ L hL hEq hχ).1)
  | @insert v T hv ih =>
    let q : ℂ := v.asIdeal.absNorm
    let f (s : ℂ) := 1 - q ^ (-(s + b))
    have hq : q ≠ 0 := by
      dsimp only [q]
      exact_mod_cast (zero_lt_one.trans (HeightOneSpectrum.one_lt_absNorm v)).ne'
    have hlog : Complex.log q ≠ 0 := by
      dsimp only [q]
      rw [← Complex.natCast_log]
      exact_mod_cast (Real.log_pos (by exact_mod_cast HeightOneSpectrum.one_lt_absNorm v)).ne'
    have hdiff : Differentiable ℂ f :=
      (differentiable_const _).sub (((differentiable_id.add_const b).neg).const_cpow (.inl hq))
    have hder : HasDerivAt f (Complex.log q) (-b) := by
      simpa [f] using (hasDerivAt_const (-b) (1 : ℂ)).fun_sub
        ((((hasDerivAt_id (-b)).add_const b).neg).const_cpow (.inl hq))
    have ho := (hdiff.analyticAt (-b)).analyticOrderAt_eq_one_of_zero_deriv_ne_zero
      (by simp [f]) (hder.deriv ▸ hlog)
    have hmul : G (insert v T) = f * G T := by
      funext s
      change (∏ w ∈ insert v T, (finiteHeckeEulerFactor χ w s)⁻¹) * _ = f s * ((∏ w ∈ T, _) * _)
      rw [Finset.prod_insert hv, mul_assoc,
        orbitalHeckeGenerator_order_at_canceled_pole_factor χ b hpower]
    have hG : Differentiable ℂ (G T) := (orbitalHeckeGenerator χ τ hτ L hL hEq T).property
    rw [hmul, analyticOrderAt_mul (hdiff.analyticAt _) (hG.analyticAt _), ho, ih,
      Finset.card_insert_of_notMem hv, Nat.cast_add_one, add_comm]

/-- Euler factors do not vanish on `Re s > 0`. -/
private theorem finiteHeckeEulerFactor_ne_zero_of_re_pos (v : Primes) {s : ℂ} (hs : 0 < s.re) :
    finiteHeckeEulerFactor χ v s ≠ 0 := by
  classical
  unfold finiteHeckeEulerFactor
  split_ifs
  · apply inv_ne_zero
    have hq : (1 : ℝ) < v.asIdeal.absNorm := by
      exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v
    have hlt : ‖(ideleClassNormTwist χ 0).localValue v *
        (v.asIdeal.absNorm : ℂ) ^ (-s)‖ < 1 := by
      rw [norm_mul, norm_ideleClassNormTwist_zero_localValue, one_mul, ← Complex.ofReal_natCast,
        Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans hq), Complex.neg_re]
      exact Real.rpow_lt_one_of_one_lt_of_neg hq (by linarith)
    exact fun he ↦ hlt.ne (by rw [← sub_eq_zero.mp he, norm_one])
  · exact one_ne_zero

open Classical in
/-- The orbital generator is not identically zero: it is nonzero near `s = 2`. -/
private theorem orbitalHeckeGenerator_ne_zero (S₀ : Finset Primes) :
    ∃ z, (orbitalHeckeGenerator χ τ hτ L hL hEq S₀).val z ≠ 0 := by
  let x₀ := (existsUnique_ideleNormSection_character_phase χ τ hτ).exists.choose
  let b := (x₀ : ℂ) * Complex.I
  let δ : ℕ := if χ.toMonoidHom.comp (ideleClassNorm F).ker.subtype = 1 then 1 else 0
  let φ : ℂ → ℂ := fun s ↦ (s + b) ^ δ * (1 - s - b) ^ δ * L s
  have hreg : ((regularizedCompletedHeckeL χ τ hτ L hL hEq).val : ℂ → ℂ) =
      toMeromorphicNFOn φ univ := rfl
  have hφm : MeromorphicOn φ univ := fun s hs ↦
    ((by fun_prop : AnalyticAt ℂ (fun s : ℂ ↦ (s + b) ^ δ * (1 - s - b) ^ δ) s).meromorphicAt).mul
      (hL.meromorphicOn s hs)
  have heq := hφm.toMeromorphicNFOn_eq_self_on_nhdsNE (mem_univ (2 : ℂ))
  have hhalf : ∀ᶠ s in 𝓝[≠] (2 : ℂ), 1 < s.re :=
    nhdsWithin_le_nhds ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by norm_num))
  obtain ⟨s, hs1, hs2⟩ := (heq.and hhalf).exists
  refine ⟨s, ?_⟩
  change reciprocalPartialHeckeEulerProduct χ S₀ s *
    (regularizedCompletedHeckeL χ τ hτ L hL hEq).val s ≠ 0
  rw [hreg, hs1]
  have hb : b.re = 0 := by simp [b]
  have hLs : L s = heckeGammaFactor χ s * finiteHeckeL χ ⟨s, hs2⟩ := hEq ⟨s, hs2⟩
  refine mul_ne_zero ?_ (mul_ne_zero (mul_ne_zero (pow_ne_zero _ ?_) (pow_ne_zero _ ?_)) ?_)
  · exact Finset.prod_ne_zero_iff.mpr fun v _ ↦
      inv_ne_zero (finiteHeckeEulerFactor_ne_zero_of_re_pos χ v (by linarith))
  · intro h
    have := congrArg Complex.re h
    simp only [Complex.add_re, hb, Complex.zero_re] at this
    linarith
  · intro h
    have := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.one_re, hb, Complex.zero_re] at this
    linarith
  · rw [hLs]
    exact mul_ne_zero (heckeGammaFactor_ne_zero_of_re_pos χ (by linarith))
      (finiteHeckeL_ne_zero_of_one_lt_re χ ⟨s, hs2⟩)

open Classical in
/-- (G) Polynomial growth of the orbit generator on vertical strips. -/
private theorem orbitalHeckeGenerator_strip_bound (S₀ : Finset Primes) (a c : ℝ) (hac : a ≤ c) :
    ∃ C : ℝ, ∃ M : ℕ, 0 ≤ C ∧ ∀ z : ℂ, z.re ∈ Icc a c →
      ‖(orbitalHeckeGenerator χ τ hτ L hL hEq S₀).val z‖ ≤ C * (1 + ‖z‖) ^ M := by
  let x₀ := (existsUnique_ideleNormSection_character_phase χ τ hτ).exists.choose
  let b := (x₀ : ℂ) * Complex.I
  let δ : ℕ := if χ.toMonoidHom.comp (ideleClassNorm F).ker.subtype = 1 then 1 else 0
  let φ : ℂ → ℂ := fun s ↦ (s + b) ^ δ * (1 - s - b) ^ δ * L s
  have hreg : ((regularizedCompletedHeckeL χ τ hτ L hL hEq).val : ℂ → ℂ) =
      toMeromorphicNFOn φ univ := rfl
  have hφm : MeromorphicOn φ univ := fun s hs ↦
    ((by fun_prop : AnalyticAt ℂ (fun s : ℂ ↦ (s + b) ^ δ * (1 - s - b) ^ δ) s).meromorphicAt).mul
      (hL.meromorphicOn s hs)
  have hc : Continuous (toMeromorphicNFOn φ univ) :=
    hreg ▸ (regularizedCompletedHeckeL χ τ hτ L hL hEq).val.continuous
  obtain ⟨C, hC0, hC⟩ := poleFactor_mul_strip_bound L (toMeromorphicNFOn φ univ) b δ hc
    (fun z ↦ hφm.toMeromorphicNFOn_eq_self_on_nhdsNE (mem_univ z)) a c
    (completedHeckeL_continuation_isBigO_one χ L hL hEq (a - 1) (c + 1) (by linarith))
  let KR : ℝ := ∏ v ∈ S₀, (1 + (v.asIdeal.absNorm : ℝ) ^ (-a))
  have hKR : 0 ≤ KR := Finset.prod_nonneg fun v _ ↦ by positivity
  refine ⟨KR * C, 2 * δ, mul_nonneg hKR hC0, fun z hz ↦ ?_⟩
  change ‖reciprocalPartialHeckeEulerProduct χ S₀ z *
    (regularizedCompletedHeckeL χ τ hτ L hL hEq).val z‖ ≤ _
  rw [hreg, norm_mul, mul_assoc]
  refine mul_le_mul ?_ (hC z hz) (norm_nonneg _) hKR
  unfold reciprocalPartialHeckeEulerProduct
  rw [norm_prod]
  exact Finset.prod_le_prod₀ (fun v _ ↦ norm_nonneg _)
    fun v _ ↦ norm_inv_finiteHeckeEulerFactor_le χ v a z hz.1

private theorem one_add_pow_le_two_pow_mul (x : ℝ) (hx : 0 ≤ x) (M : ℕ) :
    (1 + x) ^ M ≤ 2 ^ M * (1 + x ^ M) := by
  rcases le_total x 1 with h1 | h1
  · calc (1 + x) ^ M ≤ 2 ^ M := pow_le_pow_left₀ (by positivity) (by linarith) M
      _ ≤ 2 ^ M * (1 + x ^ M) :=
          le_mul_of_one_le_right (by positivity) (by linarith [pow_nonneg hx M])
  · calc (1 + x) ^ M ≤ (2 * x) ^ M := pow_le_pow_left₀ (by positivity) (by linarith) M
      _ = 2 ^ M * x ^ M := mul_pow _ _ _
      _ ≤ 2 ^ M * (1 + x ^ M) := by gcongr; linarith

/-- (GE) The generator times the Gaussian is Schwartz–Bergman. -/
private theorem orbitalHeckeGenerator_mul_gaussian_mem (S₀ : Finset Primes) :
    (fun z : ℂ ↦ (orbitalHeckeGenerator χ τ hτ L hL hEq S₀).val z * Complex.exp (z ^ 2)) ∈
      schwartzBergmanSubmodule (univ : Set ℝ) := by
  set g := orbitalHeckeGenerator χ τ hτ L hL hEq S₀
  have hgd : Differentiable ℂ (g.val : ℂ → ℂ) := g.property
  refine ⟨fun z hz ↦ (hz (mem_univ _)).elim, ?_, fun a b hab hI N ↦ ?_⟩
  · exact (hgd.mul (by fun_prop)).differentiableOn
  · obtain ⟨C, M, hC0, hC⟩ := orbitalHeckeGenerator_strip_bound χ τ hτ L hL hEq S₀ a b hab
    have hGa := (gaussian_mem_schwartzBergmanSubmodule univ isOpen_univ).2.2 a b hab hI
    obtain ⟨A₁, hA₁⟩ := hGa N
    obtain ⟨A₂, hA₂⟩ := hGa (N + M)
    refine ⟨C * 2 ^ M * A₁ + C * 2 ^ M * A₂, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    have h₁ : ‖z ^ N * Complex.exp (z ^ 2)‖ ≤ A₁ := by
      have := hA₁ ⟨z, hz, rfl⟩
      simpa only [preimage_univ, indicator_univ] using this
    have h₂ : ‖z ^ (N + M) * Complex.exp (z ^ 2)‖ ≤ A₂ := by
      have := hA₂ ⟨z, hz, rfl⟩
      simpa only [preimage_univ, indicator_univ] using this
    have hp := one_add_pow_le_two_pow_mul ‖z‖ (norm_nonneg z) M
    show ‖z ^ N * (g.val z * Complex.exp (z ^ 2))‖ ≤ _
    calc ‖z ^ N * (g.val z * Complex.exp (z ^ 2))‖
        = ‖g.val z‖ * ‖z ^ N * Complex.exp (z ^ 2)‖ := by rw [mul_left_comm, norm_mul]
      _ ≤ C * (1 + ‖z‖) ^ M * ‖z ^ N * Complex.exp (z ^ 2)‖ :=
          mul_le_mul_of_nonneg_right (hC z hz) (norm_nonneg _)
      _ ≤ C * (2 ^ M * (1 + ‖z‖ ^ M)) * ‖z ^ N * Complex.exp (z ^ 2)‖ := by gcongr
      _ = C * 2 ^ M * ‖z ^ N * Complex.exp (z ^ 2)‖ +
          C * 2 ^ M * ‖z ^ (N + M) * Complex.exp (z ^ 2)‖ := by
          simp only [norm_mul, norm_pow, pow_add]; ring
      _ ≤ C * 2 ^ M * A₁ + C * 2 ^ M * A₂ := by gcongr

open Classical in
/-- Paper: Theorem 8.1.4.3(1), p. 421.
The strong annihilator of the orbital ideal is a locally convex direct sum of jets. -/
theorem orbitalAnnihilator_directSum (S₀ : Finset Primes) :
    let g := orbitalHeckeGenerator χ τ hτ L hL hEq S₀
    let Zeros := {ρ : ℂ // 0 < analyticOrderAt (g.val : ℂ → ℂ) ρ}
    let J (ρ : Zeros) := entireJetSpace ρ.val (analyticOrderAt (g.val : ℂ → ℂ) ρ.val).toNat
    letI instJetAddSec1b : ∀ ρ : Zeros, AddCommGroup ↥(J ρ) :=
      fun ρ ↦ Submodule.addCommGroup (J ρ)
    letI instJetModuleSec1b : ∀ ρ : Zeros, Module ℂ ↥(J ρ) :=
      fun ρ ↦ Submodule.module (J ρ)
    let inclusion := DirectSum.lof ℂ Zeros (fun ρ ↦ ↥(J ρ))
    letI instJetSumTopologySec1b : TopologicalSpace (⨁ ρ : Zeros, ↥(J ρ)) :=
      locallyConvexFinalTopology inclusion
    ∃ e : (⨁ ρ : Zeros, ↥(J ρ)) ≃L[ℂ] entireIdealAnnihilator g,
      ∀ (ρ : Zeros) (a : ↥(J ρ)), (e (inclusion ρ a)).val = a.val := by
  intro g
  have hg := orbitalHeckeGenerator_ne_zero χ τ hτ L hL hEq S₀
  exact jetDirectSum_equiv (analyticOrderAt (g.val : ℂ → ℂ))
    (entire_analyticOrderAt_ne_top _ g.property hg) (entireIdealAnnihilator g)
    (fun i ↦ entireJet_mem_entireIdealAnnihilator g _ _ i.2)
    (fun i c ↦ entire_jet_biorthogonal g hg i.1 i.2 c)
    (entireIdealAnnihilator_le_span_jets g hg) (entire_jetIndices_finite g hg)

open Classical in
/-- Paper: Theorem 8.1.4.2(3), p. 415 and Theorem 8.1.4.3(3), p. 421.
The derivative functionals of the regularized generator have biorthogonal
Schwartz–Bergman representatives. Their classes work in the divisibility quotient. -/
theorem orbitalSchwartzBergman_biorthogonal (S₀ : Finset Primes) :
    let g := orbitalHeckeGenerator χ τ hτ L hL hEq S₀
    let indices := {p : ℂ × ℕ // (p.2 : ℕ∞) < analyticOrderAt (g.val : ℂ → ℂ) p.1}
    ∃ b : indices → Aℂ, ∀ i j : indices,
      iteratedDeriv i.val.2 (b j).val i.val.1 = if i = j then 1 else 0 := by
  intro g indices
  let H : ℂ → ℂ := fun z ↦ g.val z * Complex.exp (z ^ 2)
  have hH : H ∈ schwartzBergmanSubmodule (univ : Set ℝ) :=
    orbitalHeckeGenerator_mul_gaussian_mem χ τ hτ L hL hEq S₀
  have hgd : Differentiable ℂ (g.val : ℂ → ℂ) := g.property
  have hHd : Differentiable ℂ H := hgd.mul (by fun_prop)
  have hH0 : ∃ z, H z ≠ 0 := by
    obtain ⟨z, hz⟩ := orbitalHeckeGenerator_ne_zero χ τ hτ L hL hEq S₀
    exact ⟨z, mul_ne_zero hz (Complex.exp_ne_zero _)⟩
  have hord : ∀ z, analyticOrderAt H z = analyticOrderAt (g.val : ℂ → ℂ) z := by
    intro z
    have he : AnalyticAt ℂ (fun z : ℂ ↦ Complex.exp (z ^ 2)) z := by fun_prop
    change analyticOrderAt ((g.val : ℂ → ℂ) * fun z : ℂ ↦ Complex.exp (z ^ 2)) z = _
    rw [analyticOrderAt_mul (hgd.analyticAt z) he, he.analyticOrderAt_eq_zero.mpr
      (Complex.exp_ne_zero _), add_zero]
  have key := fun j : indices ↦
    exists_div_mul_polynomial_jets H hHd hH0 j.1.1 j.1.2 (by rw [hord]; exact j.2)
  choose f₀ n q hf hfac hjet using key
  refine ⟨fun j ↦ ⟨fun w ↦ f₀ j w * (q j).eval w,
    schwartzBergman_univ_mul_polynomial _
      (schwartzBergman_univ_div_pow H _ hH (hf j) _ _ (hfac j)) _⟩, fun i j ↦ ?_⟩
  have h := hjet j i.1.1 i.1.2 (by rw [hord]; exact i.2)
  have hiff : ((i.1.1, i.1.2) = (j.1.1, j.1.2)) ↔ i = j := by
    rw [Subtype.ext_iff]
  simpa only [hiff] using h


section LeftJetInterpolation

open Classical Topology TopologicalSpace

local notation "I" => (univ : Set ℝ)

/-- Exponential damping centred at a jet point. The norm is constant on each vertical line. -/
private def archInterpDamp (w : ℂ) (n : ℕ) (f : Aℂ) : Aℂ := by
  let E (z : ℂ) := Complex.exp ((n : ℂ) * (w - z))
  have hE : Differentiable ℂ E := by dsimp [E]; fun_prop
  refine ⟨E * f.val, fun z hz ↦ (hz (mem_univ _)).elim, hE.differentiableOn.mul f.property.2.1,
    fun a b hab hI k ↦ ?_⟩
  obtain ⟨C, hC⟩ := f.property.2.2 a b hab hI k
  refine ⟨Real.exp ((n : ℝ) * (w.re - a)) * max C 0, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  have hz₁ : a ≤ z.re := hz.1
  have hc : ‖z ^ k * f.val z‖ ≤ C := hC ⟨z, hz, rfl⟩
  have he : ‖E z‖ ≤ Real.exp ((n : ℝ) * (w.re - a)) := by
    rw [show ‖E z‖ = Real.exp ((n : ℝ) * (w.re - z.re)) by simp [E, Complex.norm_exp, Complex.mul_re]]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_left hz₁ _) (Nat.cast_nonneg _))
  change ‖z ^ k * (E z * f.val z)‖ ≤ _
  rw [mul_left_comm, norm_mul]
  exact mul_le_mul he (hc.trans (le_max_left _ _)) (norm_nonneg _) (Real.exp_pos _).le

private def archInterpL2 : (I × ℕ) → Seminorm ℂ Aℂ := fun i ↦ Seminorm.of
  (fun f : schwartzBergmanSubmodule I ↦ (eLpNorm (weightedVerticalTrace i.1 i.2 f.val) 2 volume).toReal)
  (schwartzBergman_l2_seminorm I i).1 (schwartzBergman_l2_seminorm I i).2

private theorem archInterpL2_spec : WithSeminorms archInterpL2 :=
  withGeneratingSeminorms_spec (schwartzBergmanSubmodule I) archInterpL2

private theorem archInterpL2_damp (w : ℂ) (n : ℕ) (f : Aℂ) (i : I × ℕ) :
    archInterpL2 i (archInterpDamp w n f) =
      Real.exp ((n : ℝ) * (w.re - (i.1 : ℝ))) * archInterpL2 i f := by
  let F := weightedVerticalTrace i.1 i.2 f.val
  let G := weightedVerticalTrace i.1 i.2 (archInterpDamp w n f).val
  let c := Real.exp ((n : ℝ) * (w.re - (i.1 : ℝ)))
  have hf : MemLp F 2 volume :=
    schwartzBergman_trace_memLp I i.1 2 (by norm_num) (by norm_num) i.2 f
  have hg : MemLp G 2 volume :=
    schwartzBergman_trace_memLp I i.1 2 (by norm_num) (by norm_num) i.2 (archInterpDamp w n f)
  have hFG : (fun x ↦ ‖G x‖) = c • (fun x ↦ ‖F x‖) := by
    funext x
    dsimp [G,F, c, weightedVerticalTrace, archInterpDamp]
    rw [mul_left_comm, norm_mul]
    simp [Complex.norm_exp, Complex.mul_re]
  change lpNorm G 2 volume = c * lpNorm F 2 volume
  rw [← lpNorm_norm hg.aestronglyMeasurable, hFG, lpNorm_const_smul, lpNorm_norm hf.aestronglyMeasurable]
  change ‖c‖ * lpNorm F 2 volume = c * lpNorm F 2 volume
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]

private theorem archInterpL2_damp_tendsto (w : ℂ) (f : Aℂ) (i : I × ℕ) (hi : w.re < (i.1 : ℝ)) :
    Tendsto (fun n : ℕ ↦ archInterpL2 i (archInterpDamp w n f)) atTop (𝓝 0) := by
  have hn : Tendsto (fun n : ℕ ↦ (n : ℝ) * (w.re - (i.1 : ℝ))) atTop atBot :=
    tendsto_natCast_atTop_atTop.atTop_mul_const_of_neg (sub_neg.mpr hi)
  simpa only [archInterpL2_damp, zero_mul, Function.comp_apply] using (Real.tendsto_exp_atBot.comp hn).mul_const
    (archInterpL2 i f)

private theorem archInterp_iteratedDeriv_pow_mul {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (w : ℂ) (k l : ℕ) (hl : l ≤ k) :
    iteratedDeriv l (fun z ↦ (z - w) ^ k * f z) w =
      if l = k then (k.factorial : ℂ) * f w else 0 := by
  have hP : Differentiable ℂ (fun z : ℂ ↦ (z - w) ^ k) := by fun_prop
  change iteratedDeriv l ((fun z ↦ (z - w) ^ k) * f) w = _
  rw [iteratedDeriv_mul hP.contDiff.contDiffAt hf.contDiff.contDiffAt]
  simp only [iteratedDeriv_comp_sub_const (f := fun z : ℂ ↦ z ^ k), sub_self, iteratedDeriv_fun_pow_zero]
  by_cases he : l = k
  · subst l
    rw [ite_eq_left rfl, Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr (Nat.lt_succ_self k))]
    · simp
    · intro i hi hne
      simp [hne]
  · rw [ite_eq_right he]
    apply Finset.sum_eq_zero
    intro i hi
    have hne : i ≠ k := fun e ↦ he (le_antisymm hl (by simpa [e] using Finset.mem_range.mp hi))
    simp [hne]

/-- A polynomial factor fixes one derivative and vanishes at the other prescribed jets.
Damping preserves the derivative at the chosen centre because its lower derivatives vanish. -/
private theorem archInterp_basis (H : Aℂ) (S : Finset (ℂ × ℕ)) (j : ℂ × ℕ)
    (hH : H.val j.1 ≠ 0)
    (hord : ∀ i ∈ S, i.1 = j.1 → i.2 ≤ j.2) :
    ∃ (b : Aℂ) (P : Polynomial ℂ), (∀ z, b.val z = H.val z * P.eval z) ∧
      ∀ n : ℕ, ∀ i ∈ S,
        iteratedDeriv i.2 (archInterpDamp j.1 n b).val i.1 = if i = j then 1 else 0 := by
  classical
  let T := S.filter fun i ↦ i.1 ≠ j.1
  let A (i : ℂ × ℕ) : Polynomial ℂ := (Polynomial.X - Polynomial.C i.1) ^ (i.2 + 1)
  let Q := ∏ i ∈ T, A i
  have hQ (z : ℂ) : Q.eval z = ∏ i ∈ T, (z - i.1) ^ (i.2 + 1) := by
    simp [Q, A, Polynomial.eval_prod]
  have hQne : Q.eval j.1 ≠ 0 := by
    rw [hQ]
    exact Finset.prod_ne_zero_iff.mpr fun i hi ↦ pow_ne_zero _ (sub_ne_zero.mpr
      (Finset.mem_filter.mp hi).2.symm)
  let a := ((j.2.factorial : ℂ) * (H.val j.1 * Q.eval j.1))⁻¹
  let P := Polynomial.C a * (Polynomial.X - Polynomial.C j.1) ^ j.2 * Q
  let b : Aℂ := ⟨fun z ↦ H.val z * P.eval z, schwartzBergman_univ_mul_polynomial _ H.property P⟩
  refine ⟨b, P, fun _ ↦ rfl, fun n i hi ↦ ?_⟩
  let E (z : ℂ) := Complex.exp ((n : ℂ) * (j.1 - z))
  have hE : Differentiable ℂ E := by dsimp [E]; fun_prop
  have hHd : Differentiable ℂ H.val := fun z ↦
    (H.property.2.1 z (by simp)).differentiableAt (Filter.univ_mem' fun _ ↦ mem_univ _)
  change iteratedDeriv i.2 (fun z ↦ E z * (H.val z * P.eval z)) i.1 = _
  by_cases he : i.1 = j.1
  · let g (z : ℂ) := E z * ((H.val z * Q.eval z) * a)
    have hg : Differentiable ℂ g :=
      hE.mul ((hHd.mul (Polynomial.differentiable Q)).mul_const a)
    have hfac : (fun z ↦ E z * (H.val z * P.eval z)) = fun z ↦ (z - j.1) ^ j.2 * g z := by
      funext z
      simp [P, g]
      ring
    rw [hfac, he, archInterp_iteratedDeriv_pow_mul hg j.1 j.2 i.2 (hord i hi he)]
    have hi' : i.2 = j.2 ↔ i = j := ⟨Prod.ext he, congrArg Prod.snd⟩
    by_cases hij : i = j
    · rw [ite_eq_left (hi'.2 hij), ite_eq_left hij]
      have hne : (j.2.factorial : ℂ) * (H.val j.1 * Q.eval j.1) ≠ 0 :=
        mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) (mul_ne_zero hH hQne)
      dsimp [g, E, a]
      simp only [sub_self, mul_zero, Complex.exp_zero, one_mul, ← mul_assoc]
      rw [mul_assoc (j.2.factorial : ℂ), mul_inv_cancel₀ hne]
    · rw [ite_eq_right (fun hk ↦ hij (hi'.1 hk)), ite_eq_right hij]
  · have hiT : i ∈ T := Finset.mem_filter.mpr ⟨hi, he⟩
    let R := ∏ r ∈ T.erase i, A r
    have hR : Q = A i * R := (Finset.mul_prod_erase _ _ hiT).symm
    let g (z : ℂ) := E z * (H.val z * (a * (z - j.1) ^ j.2 * R.eval z))
    have hg : Differentiable ℂ g :=
      hE.mul (hHd.mul (((differentiable_id.sub_const j.1).pow j.2).const_mul a
        |>.mul (Polynomial.differentiable R)))
    have hfac : (fun z ↦ E z * (H.val z * P.eval z)) = fun z ↦ (z - i.1) ^ (i.2 + 1) * g z := by
      funext z
      simp [P, hR, A, g]
      ring
    rw [hfac, archInterp_iteratedDeriv_pow_mul hg i.1 (i.2 + 1) i.2 (Nat.le_succ _)]
    simp [show i ≠ j from fun h ↦ he (congrArg Prod.fst h)]

private theorem archInterp_damp_divisible (g : Entire) (H b : Aℂ) (P : Polynomial ℂ)
    (hH : ∀ z, H.val z = g.val z * Complex.exp (z ^ 2))
    (hb : ∀ z, b.val z = H.val z * P.eval z)
    (w : ℂ) (n : ℕ) : archInterpDamp w n b ∈ schwartzBergmanDivisible g := by
  rw [schwartzBergmanDivisible, Submodule.mem_comap, Submodule.restrictScalars_mem,
    Ideal.mem_span_singleton']
  let u (z : ℂ) := Complex.exp ((n : ℂ) * (w - z)) * (Complex.exp (z ^ 2) * P.eval z)
  have hu : Differentiable ℂ u := by dsimp [u]; fun_prop
  refine ⟨⟨⟨u, hu.continuous⟩, hu⟩, ?_⟩
  apply Subtype.ext
  ext z
  change u z * g.val z = (schwartzBergmanEntireInclusion (archInterpDamp w n b)).val z
  rw [schwartzBergmanEntireInclusion_apply]
  change u z * g.val z = Complex.exp ((n : ℂ) * (w - z)) * b.val z
  rw [hb, hH]
  dsimp [u]
  ring

private theorem archInterp_damp_small {D : Submodule ℂ Aℂ} (b : Aℂ) (w : ℂ)
    (hD : ∀ n, archInterpDamp w n b ∈ D)
    (s : Finset (I × ℕ)) (hr : ∀ i ∈ s, w.re < (i.1 : ℝ))
    (q : Seminorm ℂ D) (C : ℝ≥0) (hC : 0 < C)
    (hq : q ≤ C • s.sup (fun i ↦ (archInterpL2 i).comp D.subtype))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ n : ℕ, q ⟨archInterpDamp w n b, hD n⟩ < ε := by
  have hC' : 0 < (C : ℝ) := hC
  have hδ : 0 < ε / (C : ℝ) := div_pos hε hC'
  have hev := (eventually_all_finset s).mpr fun i hi ↦
    (archInterpL2_damp_tendsto w b i (hr i hi)).eventually (Iio_mem_nhds hδ)
  obtain ⟨n, hn⟩ := hev.exists
  refine ⟨n, (hq _).trans_lt ?_⟩
  rw [smul_apply]
  have hs : (s.sup (fun i ↦ (archInterpL2 i).comp D.subtype)) ⟨archInterpDamp w n b, hD n⟩ < ε / (C : ℝ) :=
    Seminorm.finset_sup_apply_lt hδ fun i hi ↦ hn i hi
  exact (mul_comm (C : ℝ) _).trans_lt ((lt_div_iff₀ hC').mp hs)

private theorem archInterp_jet_apply {D : Submodule ℂ Aℂ} (j : ℂ × ℕ) (x : D) :
    (((entireJet j.1 j.2).comp schwartzBergmanEntireInclusion).comp D.subtypeL) x =
      iteratedDeriv j.2 x.val.val j.1 := by
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, entireJet_apply]
  exact congrArg (fun f : ℂ → ℂ ↦ iteratedDeriv j.2 f j.1)
    (funext (schwartzBergmanEntireInclusion_apply x.val))

local notation "J(" m ")" => Subtype (fun j : ℂ × ℕ ↦ Prod.snd j < m (Prod.fst j))
local notation "D(" g ")" => schwartzBergmanDivisible g
private def archInterpJetCLM (g : Entire) (j : ℂ × ℕ) : D(g) →L[ℂ] ℂ :=
  ((entireJet j.1 j.2).comp schwartzBergmanEntireInclusion).comp (D(g)).subtypeL

local notation "jet(" g ", " j ")" => archInterpJetCLM g j

private theorem archInterp_level (m : ℂ → ℕ) (rank : J(m) → ℕ)
    (g : Entire) (H : Aℂ) (hH : ∀ z, H.val z = g.val z * Complex.exp (z ^ 2))
    (hne : ∀ j : J(m), g.val j.val.1 ≠ 0)
    (hord : ∀ a b : J(m), a.val.1 = b.val.1 → rank a ≤ rank b → a.val.2 ≤ b.val.2)
    (hfin : ∀ k, {j : J(m) | rank j ≤ k}.Finite)
    (k : ℕ) (c : {j : J(m) // rank j = k} → ℂ)
    (s : Finset (I × ℕ)) (hr : ∀ j : J(m), rank j = k → ∀ i ∈ s, j.val.1.re < (i.1 : ℝ))
    (q : Seminorm ℂ D(g)) (C : ℝ≥0) (hC : 0 < C)
    (hq : q ≤ C • s.sup (fun i ↦ (archInterpL2 i).comp (D(g)).subtype))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ x : D(g), (∀ j : J(m), rank j < k → jet(g, j.val) x = 0) ∧
      (∀ j : {j : J(m) // rank j = k}, jet(g, j.val.val) x = c j) ∧ q x < ε := by
  classical
  let S : Finset (ℂ × ℕ) := (hfin k).toFinset.image Subtype.val
  let A := {j : J(m) // rank j = k}
  have hA : {j : J(m) | rank j = k}.Finite := (hfin k).subset fun _ h ↦ h.le
  let : Fintype A := hA.fintype
  have hS (j : J(m)) (hj : rank j ≤ k) : j.val ∈ S :=
    Finset.mem_image.mpr ⟨j, (hfin k).mem_toFinset.mpr hj, rfl⟩
  have hbasis (j : A) := archInterp_basis H S j.val.val
    (by rw [hH]; exact mul_ne_zero (hne j.val) (Complex.exp_ne_zero _))
    (fun i hi he ↦ by
      change i ∈ (hfin k).toFinset.image Subtype.val at hi
      obtain ⟨p, hp, hp'⟩ := Finset.mem_image.mp hi
      have hp₁ : rank p ≤ k := (hfin k).mem_toFinset.mp hp
      rw [← hp'] at he ⊢
      exact hord p j.val he (hp₁.trans_eq j.property.symm))
  choose b P hb hjets using hbasis
  let N : ℝ := ∑ j : A, ‖c j‖
  have hN : 0 ≤ N := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  let δ := ε / (N + 1)
  have hδ : 0 < δ := by positivity
  have hD (j : A) (n : ℕ) : archInterpDamp j.val.val.1 n (b j) ∈ D(g) :=
    archInterp_damp_divisible g H (b j) (P j) hH (hb j) _ n
  have hsmall (j : A) := archInterp_damp_small (b j) j.val.val.1 (hD j) s
    (hr j.val j.property) q C hC hq δ hδ
  choose n hn using hsmall
  let y (j : A) : D(g) := ⟨archInterpDamp j.val.val.1 (n j) (b j), hD j (n j)⟩
  let x : D(g) := ∑ j : A, c j • y j
  have hjet (i : J(m)) (hi : rank i ≤ k) (j : A) :
      jet(g, i.val) (y j) = if i = j.val then 1 else 0 := by
    rw [archInterpJetCLM, archInterp_jet_apply]
    have h := hjets j (n j) i.val (hS i hi)
    simpa only [y, Subtype.mk.injEq, Subtype.ext_iff] using h
  refine ⟨x, ?_, ?_, ?_⟩
  · intro i hi
    simp only [x, map_sum, map_smul, smul_eq_mul, hjet i hi.le]
    apply Finset.sum_eq_zero
    intro j _
    have he : i ≠ j.val := fun h ↦ hi.ne (h ▸ j.property)
    rw [ite_eq_right he, mul_zero]
  · intro i
    simp only [x, map_sum, map_smul, smul_eq_mul, hjet i.val i.property.le]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      have he : i.val ≠ j.val := fun h ↦ hj (Subtype.ext h.symm)
      rw [ite_eq_right he, mul_zero]
    · intro h
      exact (h (Finset.mem_univ _)).elim
  · calc
      q x ≤ ∑ j : A, q (c j • y j) :=
        Finset.le_sum_of_subadditive q (map_zero q).le (map_add_le_add q) _ _
      _ ≤ ∑ j : A, ‖c j‖ * δ := by
        exact Finset.sum_le_sum fun j _ ↦ by
          rw [map_smul_eq_mul]
          exact mul_le_mul_of_nonneg_left (hn j).le (norm_nonneg _)
      _ = N * δ := (Finset.sum_mul _ _ _).symm
      _ < ε := by
        dsimp only [δ]
        rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
        nlinarith

/-- Lift the jet values in the closed divisible ideal using the weighted line seminorms. -/
private theorem archInterp_lift (m : ℂ → ℕ) (rank : J(m) → ℕ)
    (g : Entire) (H : Aℂ) (hH : ∀ z, H.val z = g.val z * Complex.exp (z ^ 2))
    (hne : ∀ j : J(m), g.val j.val.1 ≠ 0)
    (hord : ∀ a b : J(m), a.val.1 = b.val.1 → rank a ≤ rank b → a.val.2 ≤ b.val.2)
    (hfin : ∀ k, {j : J(m) | rank j ≤ k}.Finite)
    (hleft : ∀ x : ℝ, ∃ K : ℕ, ∀ j : J(m), K ≤ rank j → j.val.1.re < x) :
    ∀ c : J(m) → ℂ, ∃ f : D(g), ∀ j, jet(g, j.val) f = c j := by
  classical
  obtain ⟨hTop, _, hM, hC⟩ := schwartzBergman_frechet I isOpen_univ ordConnected_univ univ_nonempty
  let : IsTopologicalAddGroup Aℂ := hTop
  let : MetrizableSpace Aℂ := hM
  let : UniformSpace Aℂ := IsTopologicalAddGroup.rightUniformSpace Aℂ
  let : IsUniformAddGroup Aℂ := inferInstance
  let : CompleteSpace Aℂ := hC
  let : IsUniformAddGroup D(g) :=
    IsUniformInducing.isUniformAddGroup (D(g)).subtype.toAddMonoidHom ⟨rfl⟩
  let : MetrizableSpace D(g) := IsEmbedding.subtypeVal.metrizableSpace
  let : CompleteSpace D(g) := (schwartzBergmanDivisible_isClosed g).completeSpace_coe
  let p (i : I × ℕ) : Seminorm ℂ D(g) := (archInterpL2 i).comp (D(g)).subtype
  have hp : WithSeminorms p := (D(g)).subtype.withSeminorms_induced archInterpL2_spec
  let : PolynormableSpace ℂ D(g) := hp.toPolynormableSpace
  let L (k : ℕ) (j : {j : J(m) // rank j = k}) : D(g) →L[ℂ] ℂ := jet(g, j.val.val)
  have h1 (k : ℕ) (c : {j : J(m) // rank j = k} → ℂ) :
      ∃ x : D(g), (∀ i < k, ∀ j, L i j x = 0) ∧ (∀ j, L k j x = c j) := by
    obtain ⟨x, hx, hc, -⟩ := archInterp_level m rank g H hH hne hord hfin k c ∅
      (by simp) 0 1 one_pos (by simp [Seminorm.bot_eq_zero]) 1 one_pos
    exact ⟨x, fun i hi j ↦ hx j.val (j.property.trans_lt hi), hc⟩
  have h2 (q : Seminorm ℂ D(g)) (hq : Continuous q) :
      ∃ K, ∀ k ≥ K, ∀ (c : {j : J(m) // rank j = k} → ℂ) (ε : ℝ), 0 < ε →
      ∃ x : D(g), (∀ i < k, ∀ j, L i j x = 0) ∧ (∀ j, L k j x = c j) ∧ q x < ε := by
    obtain ⟨s, C, hC, hq⟩ := Seminorm.bound_of_continuous hp q hq
    choose K hK using hleft
    refine ⟨s.sup (fun i ↦ K i.1), fun k hk c ε hε ↦ ?_⟩
    have hr (j : J(m)) (hj : rank j = k) (i : I × ℕ) (hi : i ∈ s) : j.val.1.re < (i.1 : ℝ) :=
      hK i.1 j ((Finset.le_sup (f := fun i ↦ K i.1) hi).trans (hk.trans_eq hj.symm))
    obtain ⟨x, hx, hc, hε'⟩ := archInterp_level m rank g H hH hne hord hfin k c s hr q C
      (pos_iff_ne_zero.mpr hC) hq ε hε
    exact ⟨x, fun i hi j ↦ hx j.val (j.property.trans_lt hi), hc, hε'⟩
  intro c
  obtain ⟨x, hx⟩ := surjective_coeff_of_eventually_small L h1 h2 (fun _ j ↦ c j.val)
  exact ⟨x, fun j ↦ congrFun (congrFun hx (rank j)) ⟨j, rfl⟩⟩

/-- Order jets by unit bands in the real part, then by derivative index.
Every initial segment is finite, and later bands are to the left of each fixed line. -/
private theorem archInterp_rank (m : ℂ → ℕ) (d : ℕ) (hd : 0 < d)
    (horder : ∀ z, m z ≤ d) (hfinite : ∀ a : ℝ, {z : ℂ | 0 < m z ∧ a ≤ z.re}.Finite) :
    ∃ rank : J(m) → ℕ,
      (∀ a b : J(m), a.val.1 = b.val.1 → rank a ≤ rank b → a.val.2 ≤ b.val.2) ∧
      (∀ k, {j : J(m) | rank j ≤ k}.Finite) ∧
      (∀ x : ℝ, ∃ K : ℕ, ∀ j : J(m), K ≤ rank j → j.val.1.re < x) := by
  let rank (j : J(m)) := ⌊-j.val.1.re⌋₊ * d + j.val.2
  refine ⟨rank, ?_, ?_, ?_⟩
  · intro a b he hr
    dsimp [rank] at hr
    rw [he] at hr
    exact Nat.le_of_add_le_add_left hr
  · intro k
    let Z := {z : ℂ // 0 < m z ∧ -(k : ℝ) - 1 ≤ z.re}
    have : Finite Z := (hfinite _).to_subtype
    have hR (j : J(m)) (hj : rank j ≤ k) : -(k : ℝ) - 1 ≤ j.val.1.re := by
      have ha : ⌊-j.val.1.re⌋₊ ≤ k :=
        ((Nat.le_mul_of_pos_right _ hd).trans (Nat.le_add_right _ _)).trans hj
      have hb : (⌊-j.val.1.re⌋₊ : ℝ) ≤ (k : ℝ) := by exact_mod_cast ha
      linarith [Nat.lt_floor_add_one (-j.val.1.re)]
    let f (j : {j : J(m) // rank j ≤ k}) : Z × Fin d :=
      (⟨j.val.val.1, j.val.property.pos, hR j.val j.property⟩,
        ⟨j.val.val.2, j.val.property.trans_le (horder _)⟩)
    have hf : Injective f := fun a b e ↦
      Subtype.ext (Subtype.ext (Prod.ext (congrArg (fun x : Z × Fin d ↦ x.1.val) e)
        (congrArg (fun x : Z × Fin d ↦ x.2.val) e)))
    have : Finite {j : J(m) // rank j ≤ k} := Finite.of_injective f hf
    exact Set.toFinite _
  · intro x
    obtain ⟨n, hn⟩ := exists_nat_gt (max (-x) 0)
    have hn₀ : n ≠ 0 := by
      intro h
      have hle : 0 ≤ max (-x) 0 := le_max_right _ _
      simp [h, not_lt.mpr hle] at hn
    refine ⟨n * d, fun j hj ↦ ?_⟩
    have hf : n ≤ ⌊-j.val.1.re⌋₊ := by
      by_contra! hf
      have hj' : rank j < (⌊-j.val.1.re⌋₊ + 1) * d := by
        dsimp [rank]
        rw [Nat.add_mul, one_mul]
        exact Nat.add_lt_add_left (j.property.trans_le (horder _)) _
      exact (not_lt_of_ge hj) (hj'.trans_le (Nat.mul_le_mul_right d hf))
    have hf' : (n : ℝ) ≤ -j.val.1.re := (Nat.le_floor_iff' hn₀).mp hf
    linarith [lt_of_le_of_lt (le_max_left (-x) (0 : ℝ)) hn]

/-- A family of jets with finitely many centers in every right half-plane,
all at nonzeros of the orbital generator, can be prescribed simultaneously
by a Schwartz–Bergman multiple of that generator. -/
theorem orbitalSchwartzBergman_jetInterpolation (S₀ : Finset Primes) (m : ℂ → ℕ)
    (d : ℕ) (hd : 0 < d) (horder : ∀ z, m z ≤ d)
    (hfinite : ∀ a : ℝ, {z : ℂ | 0 < m z ∧ a ≤ z.re}.Finite)
    (hne : ∀ z, 0 < m z → (orbitalHeckeGenerator χ τ hτ L hL hEq S₀).val z ≠ 0)
    (c : J(m) → ℂ) :
    ∃ f : Aℂ, f ∈ schwartzBergmanDivisible (orbitalHeckeGenerator χ τ hτ L hL hEq S₀) ∧
      ∀ j : J(m), iteratedDeriv j.val.2 f.val j.val.1 = c j := by
  let g := orbitalHeckeGenerator χ τ hτ L hL hEq S₀
  let H : Aℂ := ⟨fun z ↦ g.val z * Complex.exp (z ^ 2),
    orbitalHeckeGenerator_mul_gaussian_mem χ τ hτ L hL hEq S₀⟩
  obtain ⟨rank, hord, hfin, hleft⟩ := archInterp_rank m d hd horder hfinite
  obtain ⟨f, hf⟩ := archInterp_lift m rank g H (fun _ ↦ rfl)
    (fun j ↦ hne _ j.property.pos) hord hfin hleft c
  refine ⟨f.val, f.property, fun j ↦ ?_⟩
  have hj := hf j
  rw [archInterpJetCLM, archInterp_jet_apply] at hj
  exact hj

end LeftJetInterpolation

section DecayQuotient

set_option quotPrecheck false

local instance instIdeleClassT2Sec1b : T2Space C𝔽 :=
  (ideleGroup_quotient.{_, 0} F).2.2.2.2.2.1
local instance instIdeleClassLocallyCompactSec1b : LocallyCompactSpace C𝔽 :=
  (ideleGroup_quotient.{_, 0} F).2.2.2.2.2.2.1
local instance instIdeleClassSecondCountableSec1b : SecondCountableTopology C𝔽 :=
  letI := idele_secondCountable F
  inferInstanceAs (SecondCountableTopology (I𝔽 ⧸ IdeleGroup.principalSubgroup (𝓞 F) F))

local notation "omegaOf(" ψ ")" =>
  (ψ : U𝔽).comp (⟨(ideleClassNorm F).ker.subtype, continuous_subtype_val⟩ :
    (ideleClassNorm F).ker →ₜ* C𝔽)
local notation "decaySpace(" ψ ")" =>
  ↥(modulatedDecayIsotype (continuousIdeleClassNorm F) univ (mem_univ (0 : ℝ)) (omegaOf(ψ)))

/-- The unitary phase on the positive reals is an imaginary power. -/
private theorem radialCharacter_phase (ψ : PontryaginDual ℝ≥0ˣ) :
    ∃ b : ℝ, ∀ t, ψ t = Circle.exp (b * Real.log (t.val : ℝ)) := by
  let c := (⟨Circle.coeHom, continuous_subtype_val⟩ : Circle →ₜ* ℂ).comp ψ
  obtain ⟨z, ⟨hz0, hz⟩, -⟩ := existsUnique_unitaryComplexPower c (fun t ↦ Circle.norm_coe (ψ t))
  have hz' : (z.im : ℂ) * Complex.I = z := by apply Complex.ext <;> simp [hz0]
  refine ⟨z.im, fun t ↦ Circle.ext ((hz t).trans ?_)⟩
  have hpos : 0 < (t.val : ℝ) := NNReal.coe_pos.mpr (Units.zero_lt t)
  rw [Circle.coe_exp, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne'),
    ← Complex.ofReal_log hpos.le]
  conv_lhs => rw [← hz']
  congr 1
  push_cast
  ring

/-- The compact average realizes the section profile of the isotype. Its inverse
inserts the inverse compact character in the split tensor product. -/
private theorem decayIsotype_section_mellin
    {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [SecondCountableTopology G]
    (m : G →ₜ* ℝ≥0ˣ) (hm : IsModulation m) (τ : ℝ≥0ˣ →ₜ* G) (hτ : RightInverse τ m)
    (χ : PontryaginDual G) :
    let K := m.toMonoidHom.ker
    let ω := χ.comp (⟨K.subtype, continuous_subtype_val⟩ : K →ₜ* G)
    let E := modulatedDecayIsotype m univ (mem_univ 0) ω
    ∃ M : E ≃L[ℂ] SchwartzBergman univ, ∀ (u : E) (s : ℂ),
      let v (t : ℝ≥0ˣ) := u.val.val (τ t) * ((χ (τ t) : ℂ) * ((t.val : ℝ) : ℂ) ^ s)
      Integrable v positiveRealHaar ∧ (M u).val s = ∫ t, v t ∂positiveRealHaar := by
  intro K ω E
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let : CompactSpace K := isCompact_iff_compactSpace.mp hm.isCompact_ker
  let μ₁ : Measure K := Measure.haarMeasure ⊤
  have hμ₁ : μ₁ univ = 1 := Measure.haarMeasure_self
  let μ := canonicalModulatedHaar m hm
  let : μ.IsHaarMeasure := (Classical.choose_spec (existsUnique_canonicalModulatedHaar m hm).exists).1
  have hμ := canonicalModulatedHaar_eq_map_prod m hm τ hτ μ₁ hμ₁
  obtain ⟨b, hb⟩ := radialCharacter_phase (χ.comp τ)
  obtain ⟨A, F, T, e, hA, hF, _, he, hT⟩ := modulatedMellin_isotypicDiagram
    m hm hτ.surjective univ isOpen_univ ordConnected_univ univ_nonempty τ hτ μ₁ μ hμ χ b hb
  obtain ⟨ρ, hρ, -⟩ := exists_modulatedExponentialDecay_translationAction m univ hm
    hτ.surjective ordConnected_univ univ_nonempty
  let H := actionIsotype (ρ.comp K.subtype) ω
  have hEH : E = H := by
    ext f
    dsimp only [E, H]
    refine (mem_modulatedDecayIsotype_iff m ω univ (mem_univ _) f).trans (Iff.trans ?_ (mem_actionIsotype (ρ.comp K.subtype) ω f).symm)
    constructor
    · intro h k
      exact Subtype.ext (funext fun x ↦ (hρ k.val f x).trans (h k x))
    · intro h k x
      exact (hρ k.val f x).symm.trans (congrArg (fun v : ModulatedExponentialDecay m univ ↦ v.val x) (h k))
  let j : ↥E ≃L[ℂ] ↥H :=
    { LinearEquiv.ofEq E H hEH with
      continuous_toFun := continuous_subtype_val.subtype_mk _
      continuous_invFun := continuous_subtype_val.subtype_mk _ }
  obtain ⟨R, hR, -⟩ := modulatedMellin_homogeneousSectionEquiv m hm univ isOpen_univ
    ordConnected_univ univ_nonempty τ hτ χ ρ hρ
  let r := j.trans R
  have havg (u : E) (t : ℝ≥0ˣ) :
      (∫ k : K, (χ k.val : ℂ) * u.val.val (k.val * τ t) ∂μ₁) = u.val.val (τ t) := by
    have hc (k : K) : (χ k.val : ℂ) * u.val.val (k.val * τ t) = u.val.val (τ t) := by
      have h := (mem_modulatedDecayIsotype_iff m ω univ (mem_univ _) u.val).mp u.property k (k.val * τ t)
      exact h.symm.trans (congrArg u.val.val (inv_mul_cancel_left _ _))
    rw [integral_congr_ae (.of_forall hc), integral_const, measureReal_def, hμ₁, ENNReal.toReal_one, one_smul]
  have hr (u : E) : r u = A u.val := by
    apply Subtype.ext
    funext x
    let t : ℝ≥0ˣ := Units.mk0 (Real.exp x).toNNReal (by positivity)
    have ht : Real.log (t.val : ℝ) = x := by
      change Real.log ((Real.exp x).toNNReal : ℝ) = x
      rw [Real.coe_toNNReal _ (Real.exp_pos x).le, Real.log_exp]
    rw [← ht, hA, havg]
    exact hR (j u) t
  let scalarMellin := positiveRealFourierMellin univ isOpen_univ ordConnected_univ univ_nonempty
  let M := (r.trans scalarMellin).trans T.symm
  refine ⟨M, fun u s ↦ ?_⟩
  let avg (t : ℝ≥0ˣ) := ∫ k : K, (χ k.val : ℂ) * u.val.val (k.val * τ t) ∂μ₁
  have ha (t : ℝ≥0ˣ) : avg t = u.val.val (τ t) := havg u t
  have hval (t : ℝ≥0ˣ) : ((t.val : ℝ) : ℂ) ^ s * (χ (τ t) : ℂ) * avg t =
      u.val.val (τ t) * ((χ (τ t) : ℂ) * ((t.val : ℝ) : ℂ) ^ s) := by rw [ha]; ring
  have hsplit := modulatedMellin_split m hm hτ.surjective univ isOpen_univ ordConnected_univ
    univ_nonempty τ hτ μ₁ μ hμ χ u.val s (mem_univ _)
  have hFT : M u = F u.val := by
    apply T.injective
    change T (T.symm (scalarMellin (r u))) = _
    rw [T.apply_symm_apply, hT, he, hr]
  exact ⟨hsplit.2.1.congr (.of_forall hval), (congrArg (fun H : SchwartzBergman univ ↦ H.val s) hFT).trans
    ((hF u.val s (mem_univ _)).trans (hsplit.2.2.trans (integral_congr_ae (.of_forall hval))))⟩

/-- The two polar evaluations of a principal value vanish on a polar test, by the global residue formula. -/
private theorem orbitalPrincipalValue_mem_polar
    (S : Finset Primes) (f : adelePolarSubspace F) : adelePrincipalValue F S f.val ∈ adelePolarSubspace F := by
  let μ := normOneIdeleClassTamagawaMeasure F
  let : MeasurableSpace C𝔽 := borel _
  let : CompactSpace (ideleClassNorm F).ker := (ideleClassGroup_finiteness F).2.1
  let : μ.IsHaarMeasure := (multiplicativeTamagawaMeasures_existsUnique F).exists.choose_spec.2.2.2.1
  have hm : ((μ.real univ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (measureReal_univ_pos (μ := μ)).ne'
  have ht : ideleClassNormTwist (1 : U𝔽) 0 = ideleClassNormTwist (1 : U𝔽) (((0 : ℝ) : ℂ) * Complex.I) := by simp
  have h := globalPrincipalValueConverse_normTwist_residues S 1 0 ht f.val
  have h₀ := globalPrincipalValueConverse_normTwist_residues ∅ 1 0 ht (adelePrincipalValue F S f.val)
  simp only [globalThetaPrincipalValue_isotypicAverage_emptyTest, LinearMap.id_apply,
    reciprocalPartialHeckeEulerProduct, Finset.prod_empty, one_mul] at h₀
  obtain ⟨hz, hF⟩ := (mem_adelePolarSubspace f.val).mp f.property
  rw [hz, hF, mul_zero, mul_zero, mul_zero, mul_zero] at h
  have he := h₀.symm.trans h
  exact (mem_adelePolarSubspace _).mpr
    ⟨(mul_eq_zero.mp (congrArg Prod.fst he)).resolve_left (neg_ne_zero.mpr hm),
     (mul_eq_zero.mp (congrArg Prod.snd he)).resolve_left hm⟩


private theorem orbital_values_of_range {X Y : Type*} (q : X → Y) (hsur : Surjective q)
    (A : Y → Aℂ) (b : Aℂ) (val : X → ℂ → ℂ) (hval : ∀ f s, (A (q f)).val s = val f s) :
    b ∈ Set.range A ↔ ∃ f : X, ∀ s, b.val s = val f s := by
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨f, rfl⟩ := hsur x
    exact ⟨f, hval f⟩
  · rintro ⟨f, hf⟩
    exact ⟨q f, Subtype.ext (funext fun s ↦ (hval f s).trans (hf s).symm)⟩

/-- The principal-value converse gives every divisible Schwartz–Bergman function
as the Mellin transform of a principal value of a polar test. -/
private theorem orbitalPrincipalValue_range (S₀ : Finset Primes) (b : Aℂ) :
    b ∈ schwartzBergmanDivisible (orbitalHeckeGenerator χ τ hτ L hL hEq S₀) ↔
      ∃ f : adelePolarSubspace F, ∀ s : ℂ, b.val s =
        globalIdelicZFunction (adelePrincipalValue F S₀ f.val) (ideleClassNormTwist χ s) := by
  classical
  rw [mem_divisible_iff_entire_factor]
  let ω := omegaOf(χ)
  let Λ := regularizedCompletedHeckeL χ τ hτ L hL hEq
  let R := reciprocalPartialHeckeEulerProduct χ S₀
  let val (f : adelePolarSubspace F) s :=
    globalIdelicZFunction (adelePrincipalValue F S₀ f.val) (ideleClassNormTwist χ s)
  change (∃ u : ℂ → ℂ, Differentiable ℂ u ∧ ∀ s, b.val s = (R s * Λ.val s) * u s) ↔
    ∃ f : adelePolarSubspace F, ∀ s, b.val s = val f s
  have hG := regularizedCompletedHeckeL_converse χ τ hτ L hL hEq
  by_cases hω : ω = 1
  · obtain ⟨t, ht, -⟩ := globalConverse_existsUnique_normTwist χ hω
    obtain ⟨A, -, -, hev, hrange, -⟩ := globalPrincipalValueConverse_normTwist S₀ χ t ht
    let P := adelePolarSubspace F
    let q (f : P) : P.map (adelePrincipalValue F S₀) :=
      ⟨adelePrincipalValue F S₀ f.val, Submodule.mem_map_of_mem f.property⟩
    have hs : Surjective q := by
      rintro ⟨_, f, hf, rfl⟩
      exact ⟨⟨f, hf⟩, rfl⟩
    have htr := orbital_values_of_range q hs (fun x ↦ A x) b val (fun f s ↦ hev (q f) s)
    rw [← htr, hrange]
    simp only [Λ, congrFun (hG.1 t hω ht)]
    rfl
  · obtain ⟨A, -, hev, hrange⟩ := globalPrincipalValueConverse_nontrivial S₀ χ hω
    let K := (homogeneousAdelicThetaLinearMap F ω).ker
    let p := K.mkQ.comp (adelePrincipalValue F S₀)
    let q (f : adelePolarSubspace F) := p.rangeRestrict f.val
    have hs : Surjective q := (globalPrincipalValueConverse_nontrivial_exact S₀ ω hω).surjective
    have htr := orbital_values_of_range q hs (fun x ↦ A x) b val (fun f s ↦ hev f.val s)
    rw [← htr, hrange]
    simp only [Λ, congrFun (hG.2 hω)]
    rfl

/-- Paper: Theorem 8.1.4.2(3), p. 415, and Theorem 8.1.4.3(2), p. 421.
Principal-value theta sends every polar test continuously and linearly into the decay
isotype. The twisted radial Mellin isomorphism takes its range onto the subspace
divisible by G. The empty selection gives the primitive theta image. -/
theorem orbitalTheta_decayMellin (S₀ : Finset Primes) :
    let D := decaySpace(χ)
    let G := orbitalHeckeGenerator χ τ hτ L hL hEq S₀
    ∃ M : D ≃L[ℂ] Aℂ,
      (∀ (φ : D) (s : ℂ),
        let integrand := fun t : ℝ≥0ˣ ↦ φ.val.val (QuotientGroup.mk (τ t)) *
          ideleClassNormTwist χ s (QuotientGroup.mk (τ t))
        Integrable integrand positiveRealHaar ∧ (M φ).val s = ∫ t, integrand t ∂positiveRealHaar) ∧
      ∃ T : adelePolarSubspace F →L[ℂ] D,
        (∀ (f : adelePolarSubspace F) (g : C𝔽),
          (T f).val.val g = homogeneousAdelicTheta (omegaOf(χ)) (adelePrincipalValue F S₀ f.val) g) ∧
        LinearMap.range T.toLinearMap = (schwartzBergmanDivisible G).comap M.toLinearMap := by
  intro D G
  let : MeasurableSpace C𝔽 := borel _
  let : BorelSpace C𝔽 := ⟨rfl⟩
  let m := continuousIdeleClassNorm F
  let q : I𝔽 →ₜ* C𝔽 := ⟨QuotientGroup.mk' _, continuous_quotient_mk'⟩
  let σ := q.comp τ
  have hσ : RightInverse σ m := hτ
  obtain ⟨M, hM⟩ := decayIsotype_section_mellin m ⟨isProperMap_ideleClassNorm F, ideleClassNorm_ne_one⟩ σ hσ χ
  have hchar (s : ℂ) (v : ℝ≥0ˣ) : ideleClassNormTwist χ s (σ v) =
      (χ (σ v) : ℂ) * (v.val : ℂ) ^ s := by
    change (χ _ : ℂ) * (((m (σ v)).val : ℂ) ^ s) = _
    rw [hσ]
  refine ⟨M, fun u s ↦ ?_, ?_⟩
  · change Integrable (fun t ↦ u.val.val (σ t) * ideleClassNormTwist χ s (σ t)) positiveRealHaar ∧
      (M u).val s = ∫ t, u.val.val (σ t) * ideleClassNormTwist χ s (σ t) ∂positiveRealHaar
    simpa only [hchar] using hM u s
  let P := adelePolarSubspace F
  let PV := adelePrincipalValue F S₀
  let pv : P →L[ℂ] P := ((⟨PV, (adelePrincipalValue_isClosedEmbedding S₀).continuous⟩ :
    _ →L[ℂ] _).comp P.subtypeL).codRestrict P (fun f ↦ orbitalPrincipalValue_mem_polar S₀ f)
  let K := ((homogeneousAdelicThetaLinearMap F (omegaOf(χ))).domRestrict P).ker
  let Z := (exists_globalPolarThetaMellin_prev χ τ hτ).choose
  let T := M.symm.toContinuousLinearMap.comp (Z.comp (K.mkQL.comp pv))
  have hZT (f : P) : M (T f) = Z (Submodule.Quotient.mk (pv f)) := M.apply_symm_apply _
  refine ⟨T, fun f g ↦ ?_, ?_⟩
  · let u := T f
    let p (v : ℝ≥0ˣ) := (χ (σ v) : ℂ) * u.val.val (σ v)
    have hc : Continuous u.val.val := by
      let z := modulatedExponentialDecayTwist m univ ⟨0, mem_univ _⟩ u.val
      exact (schwartzBruhat_continuous z).congr
        ((modulatedExponentialDecay_zeroTwist_injective m univ (mem_univ _)).2 u.val)
    have hp : Continuous p := ((continuous_subtype_val.comp χ.continuous).mul hc).comp σ.continuous
    have hI (t : ℝ≥0ˣ) : mellinInv 0 (M u).val (t.val : ℝ) = p t := by
      apply sectionProfile_inversion p hp
      intro s
      simpa only [p, mul_assoc, mul_left_comm] using hM u s
    have hsec (t : ℝ≥0ˣ) : u.val.val (σ t) = homogeneousAdelicTheta (omegaOf(χ)) (PV f.val) (σ t) := by
      have h := hI t
      change mellinInv 0 (M (T f)).val _ = _ at h
      rw [hZT] at h
      exact mul_left_cancel₀ (Circle.coe_ne_zero _) (h.symm.trans
        (globalPolarThetaMellin_mellinInv χ τ hτ (pv f) t))
    let k : m.toMonoidHom.ker := ⟨σ (m g) / g, by change m (σ (m g) / g) = 1; rw [map_div, hσ, div_self']⟩
    have hk : k.val⁻¹ * σ (m g) = g := by change (_ / _)⁻¹ * _ = _; rw [inv_div, div_mul_cancel]
    have hu := (mem_modulatedDecayIsotype_iff m (omegaOf(χ)) univ (mem_univ _) u.val).mp u.property k (σ (m g))
    have ht := homogeneousAdelicTheta_homogeneous (omegaOf(χ)) (PV f.val) k (σ (m g))
    exact hk ▸ hu.trans ((congrArg ((omegaOf(χ) k : ℂ) * ·) (hsec _)).trans ht.symm)
  · ext u
    change (∃ f : P, T f = u) ↔ M u ∈ schwartzBergmanDivisible G
    rw [orbitalPrincipalValue_range]
    refine exists_congr fun f ↦ ?_
    have hz (s) : (M (T f)).val s = globalIdelicZFunction (PV f.val) (ideleClassNormTwist χ s) :=
      (congrArg (fun b : Aℂ ↦ b.val s) (hZT f)).trans
        ((exists_globalPolarThetaMellin_prev χ τ hτ).choose_spec (pv f) s).2
    exact ⟨fun he s ↦ he ▸ hz s, fun h ↦ M.injective (Subtype.ext (funext fun s ↦ (hz s).trans (h s).symm))⟩

open Classical in
private theorem jets_on_divisible_quotient {D : Type*} [AddCommGroup D] [Module ℂ D]
    [TopologicalSpace D] [IsTopologicalAddGroup D] [ContinuousSMul ℂ D]
    (G : Entire) (M : D ≃L[ℂ] Aℂ) (Y : Submodule ℂ D)
    (hr : Y = (schwartzBergmanDivisible G).comap M.toLinearMap)
    (hbi : let I := {p : ℂ × ℕ // (p.2 : ℕ∞) < analyticOrderAt (G.val : ℂ → ℂ) p.1}
      ∃ a : I → Aℂ, ∀ i j : I, iteratedDeriv i.val.2 (a j).val i.val.1 =
        if i = j then 1 else 0) :
    let indices := {i : ℂ × ℕ // G.val i.1 = 0 ∧ (i.2 : ℕ∞) < analyticOrderAt (G.val : ℂ → ℂ) i.1}
    ∃ jets : indices → StrongDual ℂ (D ⧸ Y),
      (∀ i (φ : D), jets i (Submodule.Quotient.mk φ) = iteratedDeriv i.val.2 (M φ).val i.val.1) ∧
      (∃ b : indices → D ⧸ Y, ∀ i j, jets i (b j) = if i = j then 1 else 0) ∧
      ∀ i, jets i ∉ closure (Submodule.span ℂ (jets '' ({i}ᶜ : Set indices)) : Set _) := by
  intro indices
  let J (i : indices) : StrongDual ℂ D :=
    ((entireJet i.val.1 i.val.2).comp schwartzBergmanEntireInclusion).comp M.toContinuousLinearMap
  have hker (i : indices) : Y ≤ (J i).ker := by
    intro φ hφ
    have hmem : M φ ∈ schwartzBergmanDivisible G := hr.le hφ
    have hj := entireJet_mem_entireIdealAnnihilator G i.val.1 i.val.2 i.property.2
    simp only [entireIdealAnnihilator, Submodule.mem_comap, Submodule.mem_dualAnnihilator] at hj
    exact hj _ hmem
  let jets (i : indices) := Y.liftQL (J i) (hker i)
  have hval (i : indices) (φ : D) : jets i (Submodule.Quotient.mk φ) =
      iteratedDeriv i.val.2 (M φ).val i.val.1 := by
    change entireJet _ _ (schwartzBergmanEntireInclusion (M φ)) = _
    rw [entireJet_apply]
    exact congrArg (fun v : ℂ → ℂ ↦ iteratedDeriv i.val.2 v i.val.1)
      (funext (schwartzBergmanEntireInclusion_apply (M φ)))
  obtain ⟨a, ha⟩ := hbi
  let ix (i : indices) : {p : ℂ × ℕ // (p.2 : ℕ∞) < analyticOrderAt (G.val : ℂ → ℂ) p.1} :=
    ⟨i.val, i.property.2⟩
  have hinj : Injective ix := fun _ _ he ↦ Subtype.ext (Subtype.mk.inj he)
  let b (i : indices) : D ⧸ Y := Submodule.Quotient.mk (M.symm (a (ix i)))
  have hb (i j : indices) : jets i (b j) = if i = j then 1 else 0 := by
    dsimp only [b]
    rw [hval, M.apply_symm_apply]
    simpa only [hinj.eq_iff] using ha (ix i) (ix j)
  refine ⟨jets, hval, ⟨b, hb⟩, fun i hi ↦ ?_⟩
  let ev := ContinuousLinearMap.applyₗ ℂ (RingHom.id ℂ) (b i)
  have hspan : Submodule.span ℂ (jets '' ({i}ᶜ : Set indices)) ≤ ev.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, hj, rfl⟩
    exact (hb j i).trans (ite_eq_right (mem_compl_singleton_iff.mp hj))
  have hz : jets i (b i) = 0 := closure_minimal hspan ev.isClosed_ker hi
  simp [hb] at hz

open Classical in
/-- Paper: Theorem 8.1.4.2(3), p. 415, and Theorem 8.1.4.3(3), p. 421.
In the decay quotient by the theta image, every jet has a biorthogonal class.
Each jet lies outside the strong closed linear span of the others. Indexing by the
pairs themselves gives the assertion for every enumeration. -/
theorem orbitalSchwartzBergman_biorthogonal_quotient (S₀ : Finset Primes) :
    let D := decaySpace(χ)
    let G := orbitalHeckeGenerator χ τ hτ L hL hEq S₀
    let h := orbitalTheta_decayMellin χ τ hτ L hL hEq S₀
    let M := h.choose
    let T := h.choose_spec.2.choose
    let Y := LinearMap.range T.toLinearMap
    let indices := {i : ℂ × ℕ // G.val i.1 = 0 ∧ (i.2 : ℕ∞) < analyticOrderAt (G.val : ℂ → ℂ) i.1}
    ∃ jets : indices → StrongDual ℂ (D ⧸ Y),
      (∀ i (φ : D), jets i (Submodule.Quotient.mk φ) = iteratedDeriv i.val.2 (M φ).val i.val.1) ∧
      (∃ b : indices → D ⧸ Y, ∀ i j, jets i (b j) = if i = j then 1 else 0) ∧
      ∀ i, jets i ∉ closure (Submodule.span ℂ (jets '' ({i}ᶜ : Set indices)) : Set _) := by
  intro D G h M T Y
  exact jets_on_divisible_quotient G M Y h.choose_spec.2.choose_spec.2
    (orbitalSchwartzBergman_biorthogonal χ τ hτ L hL hEq S₀)

end DecayQuotient

end Spectral

end RiemannMasullo
