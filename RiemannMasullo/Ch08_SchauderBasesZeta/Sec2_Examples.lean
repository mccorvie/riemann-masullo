module

public import RiemannMasullo.Ch08_SchauderBasesZeta.Sec2
public import Mathlib.NumberTheory.Padics.HeightOneSpectrum

import Mathlib.NumberTheory.NumberField.Discriminant.Different

import RiemannMasullo.ForMathlib.Analysis.Distribution.SchwartzSpace.Gaussian

/-! # §8.2.1 Two finite Euler factors over the rationals -/

@[expose] public noncomputable section

open Asymptotics Filter IsDedekindDomain NumberField Topology

namespace RiemannMasullo

/-- Paper: Example 8.2.1.5, p. 432.
The function `Z` is the product of the two finite Euler factors of the trivial character. -/
def ratTwoPrimeEulerProduct (p q : Nat.Primes) (s : ℂ) : ℂ :=
  let place := (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm
  finiteHeckeEulerFactor (F := ℚ) 1 (place p) s * finiteHeckeEulerFactor 1 (place q) s

/-- Paper: Example 8.2.1.5, p. 432.
The denominator of the two-prime product is `(1 - p^(-s)) (1 - q^(-s))`. -/
theorem ratTwoPrimeEulerProduct_eq (p q : Nat.Primes) (hpq : p ≠ q) (s : ℂ) :
    ratTwoPrimeEulerProduct p q s =
      1 / ((1 - (p.val : ℂ) ^ (-s)) * (1 - (q.val : ℂ) ^ (-s))) := by
  classical
  let e := Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)
  have hnorm (v : HeightOneSpectrum (𝓞 ℚ)) : v.asIdeal.absNorm = (e v).val := by
    let i := Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)
    have hspan : Ideal.span {((e v).val : 𝓞 ℚ)} = v.asIdeal := by
      apply (Ideal.relIsoOfBijective i.toRingHom i.bijective).symm.injective
      change Ideal.map i.toRingHom _ = Ideal.map i.toRingHom _
      rw [Ideal.map_span, Set.image_singleton, map_natCast]
      exact Rat.HeightOneSpectrum.span_natGenerator v
    rw [← hspan, RatRingOfIntegers.absNorm_span_natCast]
  have hχ : ideleClassNormTwist (F := ℚ) 1 0 = 1 := by
    ext1 g
    change (1 : ℂ) * _ ^ (0 : ℂ) = 1
    simp
  have hfactor (r : Nat.Primes) :
      finiteHeckeEulerFactor (F := ℚ) 1 (e.symm r) s = (1 - (r.val : ℂ) ^ (-s))⁻¹ := by
    let v := e.symm r
    have hunit (u : (v.adicCompletion ℚ)ˣ) : (1 : HeckeCharacter (𝓞 ℚ) ℚ).restrict v u = 1 := by
      rw [HeckeCharacter.restrict, MulChar.ofUnitHom_coe]
      rfl
    have hu : (1 : HeckeCharacter (𝓞 ℚ) ℚ).IsUnramifiedAt v :=
      HeckeCharacter.isUnramifiedAt_iff.mpr fun x ↦
        hunit (Units.map (v.adicCompletionIntegers ℚ).subtype.toMonoidHom x)
    let val : Valuation (v.adicCompletion ℚ) (WithZero (Multiplicative ℤ)) := Valued.v
    let u := Units.mk0 (val.exists_isUniformizer_of_isCyclic_of_nontrivial.choose : v.adicCompletion ℚ)
      val.exists_isUniformizer_of_isCyclic_of_nontrivial.choose_spec.ne_zero
    have hval : (1 : HeckeCharacter (𝓞 ℚ) ℚ).localValue v = 1 := hunit u
    change finiteHeckeEulerFactor (F := ℚ) 1 v s = _
    rw [finiteHeckeEulerFactor, hχ, ite_eq_left hu, hval, one_mul, hnorm, show e v = r from
      e.apply_symm_apply r]
  change finiteHeckeEulerFactor (F := ℚ) 1 (e.symm p) s *
    finiteHeckeEulerFactor (F := ℚ) 1 (e.symm q) s = _
  rw [hfactor p, hfactor q, one_div, mul_inv_rev, mul_comm]

private theorem ratPrime_log_ne_zero (r : Nat.Primes) : (Real.log r.val : ℂ) ≠ 0 := by
  exact_mod_cast (Real.log_pos (by exact_mod_cast r.property.one_lt : (1 : ℝ) < r.val)).ne'

/-- The analytic numerator obtained by removing the simple pole of one Euler factor. -/
private theorem ratPrimeEulerFactor_numerator (r : Nat.Primes) :
    ∃ H : ℂ → ℂ, AnalyticAt ℂ H 0 ∧ H 0 = 1 / (Real.log r.val : ℂ) ∧
      HasDerivAt H (1 / 2) 0 ∧ ∀ s : ℂ, 1 / (1 - (r.val : ℂ) ^ (-s)) = H s / s := by
  let L : ℂ := Real.log r.val
  have hL : L ≠ 0 := ratPrime_log_ne_zero r
  let D := dslope Complex.exp 0
  have hseries : HasFPowerSeriesAt Complex.exp (NormedSpace.expSeries ℂ ℂ) 0 := by
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.exp_hasFPowerSeriesAt_zero
  have hD := hseries.dslope_fslope
  have hD₀ : D 0 = 1 := by simp [D, Complex.deriv_exp]
  have hD₁ : HasDerivAt D (1 / 2) 0 := by
    have hcoeff : (NormedSpace.expSeries ℂ ℂ).coeff (1 + 1) = 1 / 2 := by
      change NormedSpace.expSeries ℂ ℂ 2 (fun _ ↦ 1) = _
      rw [NormedSpace.expSeries_apply_eq_div]
      norm_num [Nat.factorial]
    have h := hD.hasDerivAt
    change HasDerivAt D ((NormedSpace.expSeries ℂ ℂ).fslope.coeff 1) 0 at h
    simpa only [FormalMultilinearSeries.coeff_fslope, hcoeff] using h
  let f : ℂ → ℂ := fun s ↦ -s * L
  have hf₀ : f 0 = 0 := by simp [f]
  have hf : HasDerivAt f (-L) 0 := by
    simpa only [Pi.neg_apply, id_eq, neg_one_mul, f] using
      ((hasDerivAt_id (0 : ℂ)).neg.mul_const L)
  have hfA : AnalyticAt ℂ f 0 := by dsimp [f]; fun_prop
  let G : ℂ → ℂ := fun s ↦ L * D (f s)
  have hG₀ : G 0 = L := by simp [G, hf₀, hD₀]
  have hG : AnalyticAt ℂ G 0 :=
    analyticAt_const.mul (hD.analyticAt.comp_of_eq hfA hf₀)
  have hG₁ : HasDerivAt G (L * (1 / 2 * -L)) 0 :=
    (hD₁.comp_of_eq 0 hf hf₀.symm).const_mul L
  refine ⟨fun s ↦ (G s)⁻¹, hG.inv (hG₀ ▸ hL), ?_, ?_, ?_⟩
  · change (G 0)⁻¹ = 1 / L
    rw [hG₀, one_div]
  · convert hG₁.inv (hG₀ ▸ hL) using 1
    rw [hG₀]
    field_simp
  · intro s
    have hpow : (r.val : ℂ) ^ (-s) = Complex.exp (f s) := by
      rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast r.property.ne_zero), ← Complex.natCast_log]
      exact congrArg Complex.exp (mul_comm L (-s))
    have hmul : f s * D (f s) = Complex.exp (f s) - 1 := by
      simpa only [sub_zero, smul_eq_mul, Complex.exp_zero] using sub_smul_dslope Complex.exp 0 (f s)
    have hden : 1 - (r.val : ℂ) ^ (-s) = s * G s := by
      rw [hpow, ← neg_sub (Complex.exp (f s)) 1, ← hmul]
      simp only [f, G, neg_mul, neg_neg, mul_assoc]
    rw [hden, one_div, mul_inv_rev, div_eq_mul_inv]

/-- Paper: Example 8.2.1.5, p. 432.
For either prime, subtracting the polar term and the constant term leaves an `O(s)`
remainder as the complex variable tends to zero. -/
theorem ratPrimeEulerFactor_expansion_zero (r : Nat.Primes) :
    (fun s : ℂ ↦ 1 / (1 - (r.val : ℂ) ^ (-s)) - 1 / (s * Real.log r.val) - 1 / 2)
      =O[𝓝[≠] 0] (fun s : ℂ ↦ s) := by
  obtain ⟨H, hH, hH₀, hH₁, hfactor⟩ := ratPrimeEulerFactor_numerator r
  have hO : (fun s ↦ dslope H 0 s - dslope H 0 0) =O[𝓝[≠] (0 : ℂ)] (fun s ↦ s) := by
    simpa only [sub_zero] using
      ((hH.dslope 0).differentiableAt.hasDerivAt.isBigO_sub).mono nhdsWithin_le_nhds
  refine hO.congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ 0)
  have hmul : s * dslope H 0 s = H s - H 0 := by
    simpa only [sub_zero, smul_eq_mul] using sub_smul_dslope H 0 s
  rw [dslope_same, hH₁.deriv, hfactor, div_mul_eq_div_div_swap, ← sub_div, ← hH₀, ← hmul,
    mul_div_cancel_left₀ _ hs]

/-- Multiplying the two analytic numerators gives the first two Taylor coefficients
of the product after removing its double pole. -/
private theorem ratTwoPrimeEulerProduct_numerator (p q : Nat.Primes) (hpq : p ≠ q) :
    ∃ H : ℂ → ℂ, AnalyticAt ℂ H 0 ∧ H 0 = 1 / ((Real.log p.val : ℂ) * Real.log q.val) ∧
      HasDerivAt H (1 / (2 * (Real.log p.val : ℂ)) + 1 / (2 * (Real.log q.val : ℂ))) 0 ∧
      ∀ s : ℂ, ratTwoPrimeEulerProduct p q s = H s / s ^ 2 := by
  obtain ⟨P, hP, hP₀, hP₁, hp⟩ := ratPrimeEulerFactor_numerator p
  obtain ⟨Q, hQ, hQ₀, hQ₁, hq⟩ := ratPrimeEulerFactor_numerator q
  refine ⟨fun s ↦ P s * Q s, hP.mul hQ, ?_, ?_, ?_⟩
  · change P 0 * Q 0 = _
    rw [hP₀, hQ₀, one_div_mul_one_div]
  · convert hP₁.mul hQ₁ using 1
    rw [hP₀, hQ₀, one_div_mul_one_div, mul_one_div,
      div_mul_eq_div_div_swap (1 : ℂ) 2 (Real.log p.val : ℂ), add_comm]
  · intro s
    rw [ratTwoPrimeEulerProduct_eq p q hpq, ← one_div_mul_one_div, hp, hq, div_mul_div_comm,
      pow_two]

/-- Paper: Example 8.2.1.5, p. 432.
The coefficient of `s⁻²` is the residue of `s Z(s)` and equals the reciprocal of
the product of the two prime logarithms. -/
theorem ratTwoPrimeEulerProduct_coeff_neg_two (p q : Nat.Primes) (hpq : p ≠ q) :
    complexResidue (fun s ↦ s * ratTwoPrimeEulerProduct p q s) 0 =
      1 / ((Real.log p.val : ℂ) * Real.log q.val) := by
  obtain ⟨H, hH, hH₀, _, hfactor⟩ := ratTwoPrimeEulerProduct_numerator p q hpq
  have he : (fun s ↦ s * ratTwoPrimeEulerProduct p q s) = fun s ↦ H s / (s - 0) := by
    funext s
    rw [hfactor, sub_zero, pow_two, div_mul_eq_div_div_swap, mul_div_assoc', mul_comm s (H s / s)]
    by_cases hs : s = 0
    · simp [hs]
    · exact mul_div_cancel_right₀ _ hs
  rw [he, complexResidue_div_sub hH, hH₀]

/-- Paper: Example 8.2.1.5, p. 432.
The coefficient of `s⁻¹` is the sum of the two contributions from multiplying
the constant term of one Euler factor by the residue of the other. -/
theorem ratTwoPrimeEulerProduct_residue (p q : Nat.Primes) (hpq : p ≠ q) :
    complexResidue (ratTwoPrimeEulerProduct p q) 0 =
      1 / (2 * (Real.log p.val : ℂ)) + 1 / (2 * (Real.log q.val : ℂ)) := by
  obtain ⟨H, hH, _, hH₁, hfactor⟩ := ratTwoPrimeEulerProduct_numerator p q hpq
  rw [funext hfactor, ← hH₁.deriv]
  obtain ⟨R, hR, hball⟩ := hH.exists_ball_analyticOnNhd
  unfold complexResidue
  refine (tendsto_const_nhds.congr' ?_).limUnder_eq
  filter_upwards [Ioo_mem_nhdsGT hR] with r hr
  have hd : DifferentiableOn ℂ H (Metric.closedBall 0 r) :=
    (hball.mono (Metric.closedBall_subset_ball hr.2)).differentiableOn
  have hcircle : circleIntegral (fun s : ℂ ↦ H s / s ^ 2) 0 r =
      (2 * (Real.pi : ℂ) * Complex.I) * deriv H 0 := by
    simpa only [sub_zero, smul_eq_mul, div_eq_inv_mul, mul_one] using
      hd.deriv_eq_smul_circleIntegral hr.1
  rw [hcircle, mul_div_cancel_left₀]
  simp [Real.pi_ne_zero, Complex.I_ne_zero]

/-- Paper: Example 8.2.1.5, p. 432.
The two-prime product has a double pole at zero. -/
theorem ratTwoPrimeEulerProduct_order_zero (p q : Nat.Primes) (hpq : p ≠ q) :
    meromorphicOrderAt (ratTwoPrimeEulerProduct p q) 0 = -2 := by
  obtain ⟨H, hH, hH₀, _, hfactor⟩ := ratTwoPrimeEulerProduct_numerator p q hpq
  have hne : H 0 ≠ 0 := by
    rw [hH₀]
    exact one_div_ne_zero (mul_ne_zero (ratPrime_log_ne_zero p) (ratPrime_log_ne_zero q))
  have hmer : MeromorphicAt (ratTwoPrimeEulerProduct p q) 0 := by
    rw [funext hfactor]
    exact hH.meromorphicAt.div (analyticAt_id.pow 2).meromorphicAt
  change meromorphicOrderAt (ratTwoPrimeEulerProduct p q) 0 = ((-2 : ℤ) : WithTop ℤ)
  refine (meromorphicOrderAt_eq_int_iff hmer).mpr ⟨H, hH, hne, .of_forall fun s ↦ ?_⟩
  rw [hfactor, sub_zero, smul_eq_mul, zpow_neg, zpow_ofNat, div_eq_inv_mul]

/-- Paper: Example 8.2.1.5, p. 432.
A holomorphic multiplier with a simple zero at the origin leaves a simple pole. -/
theorem ratTwoPrimeEulerProduct_mul_order_zero (p q : Nat.Primes) (hpq : p ≠ q)
    (a : ℂ → ℂ) (ha : AnalyticAt ℂ a 0) (ha₀ : a 0 = 0) (ha₁ : deriv a 0 ≠ 0) :
    meromorphicOrderAt (fun s ↦ a s * ratTwoPrimeEulerProduct p q s) 0 = -1 := by
  obtain ⟨H, hH, _, _, hfactor⟩ := ratTwoPrimeEulerProduct_numerator p q hpq
  have hmer : MeromorphicAt (ratTwoPrimeEulerProduct p q) 0 := by
    rw [funext hfactor]
    exact hH.meromorphicAt.div (analyticAt_id.pow 2).meromorphicAt
  have haord : meromorphicOrderAt a 0 = 1 := by
    rw [ha.meromorphicOrderAt_eq, ha.analyticOrderAt_eq_one_of_zero_deriv_ne_zero ha₀ ha₁]
    simp
  change meromorphicOrderAt (a * ratTwoPrimeEulerProduct p q) 0 = -1
  rw [meromorphicOrderAt_mul ha.meromorphicAt hmer, haord, ratTwoPrimeEulerProduct_order_zero p q hpq]
  rfl

/-- Paper: Example 8.2.1.5, p. 432.
After multiplication by a holomorphic function with a simple zero, the residue is
its derivative at zero divided by the product of the prime logarithms. -/
theorem ratTwoPrimeEulerProduct_mul_residue (p q : Nat.Primes) (hpq : p ≠ q)
    (a : ℂ → ℂ) (ha : AnalyticAt ℂ a 0) (ha₀ : a 0 = 0) (ha₁ : deriv a 0 ≠ 0) :
    complexResidue (fun s ↦ a s * ratTwoPrimeEulerProduct p q s) 0 =
      deriv a 0 / ((Real.log p.val : ℂ) * Real.log q.val) := by
  obtain ⟨H, hH, hH₀, _, hfactor⟩ := ratTwoPrimeEulerProduct_numerator p q hpq
  have he : (fun s ↦ a s * ratTwoPrimeEulerProduct p q s) =
      fun s ↦ (dslope a 0 s * H s) / (s - 0) := by
    funext s
    have ha' : s * dslope a 0 s = a s := by
      simpa only [sub_zero, smul_eq_mul] using sub_smul_dslope_of_zero ha₀ s
    rw [hfactor, sub_zero, ← ha', mul_div_assoc', mul_assoc]
    by_cases hs : s = 0
    · simp [hs]
    · rw [pow_two, div_mul_eq_div_div, mul_div_cancel_left₀ _ hs]
  rw [he, complexResidue_div_sub (g := fun s ↦ dslope a 0 s * H s) ((ha.dslope 0).mul hH)]
  simp only [dslope_same, hH₀, mul_one_div]

end RiemannMasullo

namespace RiemannMasullo

section ExceptionalCoefficient

set_option quotPrecheck false

open MeasureTheory
open scoped Classical NNReal

variable (p : Nat.Primes)

local notation "vₚ" => (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm p
local notation "Sₚ" => ({vₚ} : Finset (HeightOneSpectrum (𝓞 ℚ)))
local notation "Aₚ" => SAdeleRing ℚ Sₚ
local notation "testSpace" => SchwartzBruhat (Multiplicative Aₚ)
local notation "c₀" => (1 : QuasiCharacter (SIdeleQuotient ℚ Sₚ))
local notation "chart" => quasiCharacterNormTwist (G := SIdeleQuotient ℚ Sₚ) (sIdeleQuotientNorm ℚ Sₚ)
  (isProperMap_sIdeleQuotientNorm ℚ Sₚ).continuous c₀
local notation "hValue(" x ")" =>
  (if (x : Aₚ).2 ⟨vₚ, Finset.mem_singleton_self _⟩ ∈ (vₚ).adicCompletionIntegers ℚ then
    let t := ‖(x : Aₚ).1 Rat.infinitePlace‖
    ((Real.exp (-Real.pi * t ^ 2) - 2 * Real.exp (-4 * Real.pi * t ^ 2) : ℝ) : ℂ)
  else 0)

/-- Paper: Example 8.2.2.3, p. 437. The local pole order at the trivial character is two. -/
theorem ratExceptional_poleOrder : sLocalRhoPoleOrder c₀ = 2 := by
  obtain ⟨hArch, hFin⟩ := sLocalPolePlaces_one (F := ℚ) (S := Sₚ)
  rw [sLocalRhoPoleOrder_eq_card_polePlaces, hArch, hFin, Finset.card_univ, Finset.card_univ,
    Fintype.card_unique, Fintype.card_coe, Finset.card_singleton]

/-- Paper: Example 8.2.2.3, p. 437. The selected finite place contributes multiplicity one. -/
theorem ratExceptional_finiteMultiplicity : sLocalFinitePoleMultiplicity Sₚ c₀ = 1 := by
  rw [sLocalFinitePoleMultiplicity_one Sₚ Finset.Subset.rfl, Finset.card_singleton]

local notation "realPart" => InfinitePlace.Completion.extensionEmbeddingOfIsReal Rat.isReal_infinitePlace
local notation "gaussianDifference(" t ")" =>
  (Real.exp (-Real.pi * (t : ℝ) ^ 2) - 2 * Real.exp (-4 * Real.pi * t ^ 2))

local notation "archValue(" x ")" =>
  ((gaussianDifference(‖(x : InfiniteAdeleRing ℚ) Rat.infinitePlace‖) : ℝ) : ℂ)

/-- The real embedding preserves the norm of the completed real coordinate. -/
private theorem ratExceptional_realPart_norm (x : Rat.infinitePlace.Completion) :
    ‖realPart x‖ = ‖x‖ :=
  Isometry.norm_map_of_map_zero
    (InfinitePlace.Completion.isometry_extensionEmbeddingOfIsReal Rat.isReal_infinitePlace)
    (map_zero realPart) x

/-- The Gaussian difference is Schwartz in the unique real coordinate. -/
private theorem ratExceptional_archSchwartz :
    ∃ f : SchwartzBruhat (Multiplicative (InfiniteAdeleRing ℚ)),
      ∀ x : InfiniteAdeleRing ℚ,
        f (Multiplicative.ofAdd x) = archValue(x) := by
  let w : {v : InfinitePlace ℚ // v.IsReal} := ⟨Rat.infinitePlace, Rat.isReal_infinitePlace⟩
  let : Unique {v : InfinitePlace ℚ // v.IsReal} :=
    ⟨⟨w⟩, fun v ↦ Subtype.ext (Subsingleton.elim v.val w.val)⟩
  let : IsEmpty {v : InfinitePlace ℚ // v.IsComplex} :=
    ⟨fun v ↦ (InfinitePlace.not_isReal_iff_isComplex.mpr v.property)
      (Subsingleton.elim v.val Rat.infinitePlace ▸ Rat.isReal_infinitePlace)⟩
  let e : mixedEmbedding.mixedSpace ℚ ≃L[ℝ] ℝ :=
    (ContinuousLinearEquiv.prodUnique ℝ _ _).trans (ContinuousLinearEquiv.piUnique ℝ fun _ ↦ ℝ)
  let g : SchwartzMap ℝ ℝ := SchwartzMap.gaussian Real.pi Real.pi_pos -
    2 • SchwartzMap.gaussian (4 * Real.pi) (by positivity)
  let f : InfiniteAdeleRing ℚ → ℂ := fun x ↦ archValue(x)
  have hf : f ∘ Multiplicative.toAdd ∈
      schwartzBruhatSubmodule (Multiplicative (InfiniteAdeleRing ℚ)) := by
    apply (mem_archimedeanSchwartzBruhat_iff f).mpr
    refine ⟨SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e
      (g.postcompCLM Complex.ofRealCLM), fun x ↦ ?_⟩
    change (g (realPart (x Rat.infinitePlace)) : ℂ) = _
    simp only [g, sub_apply, smul_apply, SchwartzMap.gaussian_apply, nsmul_eq_mul,
      Nat.cast_ofNat, ratExceptional_realPart_norm, neg_mul, f]
  exact ⟨⟨_, hf⟩, fun _ ↦ rfl⟩

open scoped TensorProduct in
/-- Paper: Example 8.2.2.3, p. 437. The Gaussian difference times the indicator
of the local integers is Schwartz–Bruhat. -/
theorem ratExceptionalTest_mem :
    (fun x : Multiplicative Aₚ ↦ hValue(x.toAdd)) ∈ schwartzBruhatSubmodule (Multiplicative Aₚ) := by
  obtain ⟨a, ha⟩ := ratExceptional_archSchwartz
  have hfinite (v : Sₚ) :
      ∃ b : SchwartzBruhat (Multiplicative (v.val.adicCompletion ℚ)),
        ∀ y : v.val.adicCompletion ℚ, b (Multiplicative.ofAdd y) =
          (v.val.adicCompletionIntegers ℚ : Set _).indicator (fun _ ↦ (1 : ℂ)) y := by
    let O : Set (v.val.adicCompletion ℚ) := v.val.adicCompletionIntegers ℚ
    have hc : IsCompact O :=
      isCompact_iff_compactSpace.mpr (compactSpace_adicCompletionIntegers v.val)
    have ho : IsOpen O := Valued.isOpen_valuationSubring _
    exact (mem_finitePlaceSchwartz_iff ℚ v.val _).mpr
      ⟨(LocallyConstant.charFn ℂ ⟨hc.isClosed, ho⟩).isLocallyConstant,
        HasCompactSupport.of_support_subset_isCompact hc Set.support_indicator_subset⟩
  choose b hb using hfinite
  obtain ⟨e, he⟩ := sAdeleSchwartz_inductiveTensor_equiv ℚ Sₚ
  let f : testSpace := e (a ⊗ₜ[ℂ] (⨂ₜ[ℂ] v, b v))
  have hf (x : Aₚ) : f (Multiplicative.ofAdd x) = hValue(x) := by
    change e (a ⊗ₜ[ℂ] (⨂ₜ[ℂ] v, b v)) (Multiplicative.ofAdd x) = _
    rw [he, ha, Fintype.prod_unique,
      show (default : Sₚ) = ⟨vₚ, Finset.mem_singleton_self _⟩ from rfl, hb, Set.indicator_apply]
    simp only [SetLike.mem_coe]
    split_ifs <;> simp only [mul_one, mul_zero]
  rw [← funext fun x : Multiplicative Aₚ ↦ hf x.toAdd]
  exact f.property

/-- Paper: Example 8.2.2.3, p. 437. The test h is the difference of two real
Gaussians, with the finite coordinate restricted to the local integers. -/
def ratExceptionalTest : testSpace :=
  ⟨fun x ↦ hValue(x.toAdd), ratExceptionalTest_mem p⟩

/-- Paper: Example 8.2.2.3, p. 437. Evaluating h gives the printed two Gaussians
on the integral finite ball and zero off it. -/
theorem ratExceptionalTest_apply (x : Aₚ) :
    ratExceptionalTest p (Multiplicative.ofAdd x) = hValue(x) := by
  rfl

/-- Paper: Example 8.2.2.3, p. 437. The value of h at the origin is minus one. -/
theorem ratExceptionalTest_zero : ratExceptionalTest p (Multiplicative.ofAdd 0) = -1 := by
  have hmem : (0 : Aₚ).2 ⟨vₚ, Finset.mem_singleton_self _⟩ ∈ (vₚ).adicCompletionIntegers ℚ :=
    ((vₚ).adicCompletionIntegers ℚ).zero_mem
  have hnorm : ‖(0 : Aₚ).1 Rat.infinitePlace‖ = 0 := norm_zero
  rw [ratExceptionalTest_apply, ite_eq_left hmem]
  dsimp only
  rw [hnorm]
  norm_num

/-- Paper: Example 8.2.2.3, p. 437. The dilation by two makes the two real
Gaussian summands have the same additive integral. -/
theorem ratExceptional_real_integrals :
    (∫ t : ℝ, Real.exp (-Real.pi * t ^ 2)) = ∫ t : ℝ, 2 * Real.exp (-4 * Real.pi * t ^ 2) := by
  have hscale : (fun t : ℝ ↦ Real.exp (-4 * Real.pi * t ^ 2)) =
      fun t : ℝ ↦ Real.exp (-Real.pi * (2 * t) ^ 2) := by
    funext t
    congr 1
    ring
  rw [integral_const_mul, hscale,
    Measure.integral_comp_mul_left (fun t : ℝ ↦ Real.exp (-Real.pi * t ^ 2))]
  norm_num [smul_eq_mul, ← mul_assoc]

local notation "integerIndicator(" y ")" =>
  (if (y : (v : Sₚ) → v.val.adicCompletion ℚ) ⟨vₚ, Finset.mem_singleton_self _⟩ ∈
    (vₚ).adicCompletionIntegers ℚ then (1 : ℂ) else 0)

/-- The test separates into a real Gaussian difference and a finite indicator. -/
private theorem ratExceptionalTest_factor (x : Aₚ) :
    ratExceptionalTest p (Multiplicative.ofAdd x) = archValue(x.1) * integerIndicator(x.2) := by
  rw [ratExceptionalTest_apply]
  split_ifs <;> simp only [mul_one, mul_zero]

/-- A test with the same archimedean factor has zero integral for any finite factor. -/
private theorem ratExceptional_integral_mul_finite (b : ((v : Sₚ) → v.val.adicCompletion ℚ) → ℂ) :
    (∫ x : Aₚ, archValue(x.1) * b x.2 ∂sAdditiveTamagawaMeasure ℚ Sₚ) = 0 := by
  let (w : InfinitePlace ℚ) : MeasurableSpace w.Completion := borel _
  let (w : InfinitePlace ℚ) : BorelSpace w.Completion := ⟨rfl⟩
  let (w : InfinitePlace ℚ) : SecondCountableTopology w.Completion :=
    (InfinitePlace.Completion.isometry_extensionEmbedding w).isEmbedding.secondCountableTopology
  let (v : Sₚ) : ProperSpace (v.val.adicCompletion ℚ) := properSpace_adicCompletion v.val
  let (v : Sₚ) : MeasurableSpace (v.val.adicCompletion ℚ) := borel _
  let (w : InfinitePlace ℚ) : (infiniteLocalAdditiveTamagawaMeasure ℚ w).IsAddHaarMeasure :=
    infiniteLocalAdditiveTamagawaMeasure_haar ℚ w
  let (v : Sₚ) : (finiteLocalAdditiveTamagawaMeasure ℚ v.val).IsAddHaarMeasure :=
    finiteLocalAdditiveTamagawaMeasure_isAddHaar ℚ v.val
  let μ := Measure.pi (infiniteLocalAdditiveTamagawaMeasure ℚ)
  let ν := Measure.pi (fun v : Sₚ ↦ finiteLocalAdditiveTamagawaMeasure ℚ v.val)
  let eReal := InfinitePlace.Completion.isometryEquivRealOfIsReal Rat.isReal_infinitePlace
  let e := eReal.toHomeomorph.toMeasurableEquiv
  let E : ((w : InfinitePlace ℚ) → w.Completion) ≃ᵐ ℝ :=
    (MeasurableEquiv.piUnique (fun w : InfinitePlace ℚ ↦ w.Completion)).trans e
  have he : MeasurePreserving e (infiniteLocalAdditiveTamagawaMeasure ℚ Rat.infinitePlace) volume := by
    refine ⟨e.measurable, ?_⟩
    rw [infiniteLocalAdditiveTamagawaMeasure, dite_eq_left Rat.isReal_infinitePlace]
    change (Measure.map e.symm volume).map e = volume
    rw [Measure.map_map e.measurable e.symm.measurable, e.self_comp_symm, Measure.map_id]
  have hE : MeasurePreserving E μ volume :=
    he.comp (measurePreserving_piUnique (infiniteLocalAdditiveTamagawaMeasure ℚ))
  have hGauss (a : ℝ) (ha : 0 < a) : Integrable (fun t : ℝ ↦ Real.exp (-a * t ^ 2)) := by
    let g := SchwartzMap.gaussian (E := ℝ) a ha
    have hg : (g : ℝ → ℝ) = fun t ↦ Real.exp (-a * t ^ 2) :=
      funext fun t ↦ by simp only [g, SchwartzMap.gaussian_apply, Real.norm_eq_abs, sq_abs]
    rw [← hg]
    exact g.integrable
  have hScaled : Integrable (fun t : ℝ ↦ 2 * Real.exp (-4 * Real.pi * t ^ 2)) := by
    simpa only [neg_mul] using (hGauss (4 * Real.pi) (by positivity)).const_mul 2
  have hArch : (∫ x : (w : InfinitePlace ℚ) → w.Completion, archValue(x) ∂μ) = 0 := by
    calc
      _ = ∫ x, ((gaussianDifference(E x) : ℝ) : ℂ) ∂μ := by
        apply integral_congr_ae
        filter_upwards with x
        have hsquare : (E x) ^ 2 = ‖x Rat.infinitePlace‖ ^ 2 := calc
          _ = ‖E x‖ ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
          _ = _ := congrArg (· ^ (2 : ℕ)) (ratExceptional_realPart_norm (x Rat.infinitePlace))
        rw [hsquare]
      _ = ∫ t : ℝ, ((gaussianDifference(t) : ℝ) : ℂ) :=
        hE.integral_comp' (fun t : ℝ ↦ ((gaussianDifference(t) : ℝ) : ℂ))
      _ = 0 := by
        rw [integral_complex_ofReal, integral_sub (hGauss Real.pi Real.pi_pos) hScaled,
          ratExceptional_real_integrals, sub_self, Complex.ofReal_zero]
  refine (integral_prod_mul (μ := μ) (ν := ν)
    (fun x : (w : InfinitePlace ℚ) → w.Completion ↦ archValue(x)) b).trans ?_
  rw [hArch, zero_mul]

/-- Paper: Example 8.2.2.3, p. 437. The additive integral of h vanishes. -/
theorem ratExceptionalTest_integral :
    (∫ x : Aₚ, ratExceptionalTest p (Multiplicative.ofAdd x) ∂sAdditiveTamagawaMeasure ℚ Sₚ) = 0 := by
  simp_rw [ratExceptionalTest_factor]
  exact ratExceptional_integral_mul_finite p (fun y ↦ integerIndicator(y))

/-- Paper: Example 8.2.2.3, p. 437. The translating idele has real coordinate one
and finite coordinate the rational prime. -/
def ratExceptionalIdele : Aₚˣ :=
  (ContinuousMulEquiv.prodUnits _ _).symm
    (1, Units.map (algebraMap ℚ (∀ v : Sₚ, v.val.adicCompletion ℚ)).toMonoidHom
      (Units.mk0 (p.val : ℚ) (Nat.cast_ne_zero.mpr p.property.ne_zero)))

/-- Paper: Example 8.2.2.3, p. 437. The two coordinates of the translating idele are (1,p). -/
theorem ratExceptionalIdele_val :
    (ratExceptionalIdele p).val = ((1, fun _ ↦ p.val) : Aₚ) := by
  change ((1, algebraMap ℚ ((v : Sₚ) → v.val.adicCompletion ℚ) (p.val : ℚ)) : Aₚ) = _
  rw [map_natCast, Pi.natCast_def]

/-- Paper: Example 8.2.2.3, p. 437. The test f subtracts the translate of h from h. -/
def ratExceptionalDifference : testSpace :=
  ratExceptionalTest p - schwartzBruhatUnitTranslate (ratExceptionalIdele p) (ratExceptionalTest p)

/-- Paper: Example 8.2.2.3, p. 437. The translated summand evaluates h at the
product of the argument and the inverse idele. -/
theorem ratExceptionalDifference_apply (x : Aₚ) :
    ratExceptionalDifference p (Multiplicative.ofAdd x) =
      ratExceptionalTest p (Multiplicative.ofAdd x) -
        ratExceptionalTest p (Multiplicative.ofAdd ((ratExceptionalIdele p)⁻¹.val * x)) := by
  change ratExceptionalTest p (Multiplicative.ofAdd x) -
    schwartzBruhatUnitTranslate (ratExceptionalIdele p) (ratExceptionalTest p)
      (Multiplicative.ofAdd x) = _
  rw [schwartzBruhatUnitTranslate_apply]

/-- Paper: Example 8.2.2.3, p. 437. The difference vanishes at the origin. -/
theorem ratExceptionalDifference_zero :
    ratExceptionalDifference p (Multiplicative.ofAdd 0) = 0 := by
  rw [ratExceptionalDifference_apply, mul_zero, sub_self]

/-- Paper: Example 8.2.2.3, p. 437. The additive integral of the difference vanishes. -/
theorem ratExceptionalDifference_integral :
    (∫ x : Aₚ, ratExceptionalDifference p (Multiplicative.ofAdd x) ∂sAdditiveTamagawaMeasure ℚ Sₚ) = 0 := by
  let u : Aₚ := (ratExceptionalIdele p)⁻¹.val
  have hu : u.1 = 1 := rfl
  have hfactor (x : Aₚ) :
      ratExceptionalDifference p (Multiplicative.ofAdd x) =
        archValue(x.1) * (integerIndicator(x.2) - integerIndicator(u.2 * x.2)) := by
    rw [ratExceptionalDifference_apply, ratExceptionalTest_factor, ratExceptionalTest_factor]
    change archValue(x.1) * integerIndicator(x.2) -
      archValue(u.1 * x.1) * integerIndicator(u.2 * x.2) = _
    rw [hu, one_mul, mul_sub]
  simp_rw [hfactor]
  exact ratExceptional_integral_mul_finite p (fun y ↦ integerIndicator(y) - integerIndicator(u.2 * y))

/-- Paper: Example 8.2.2.3, p. 437. The difference belongs to the subspace with both zero moments. -/
theorem ratExceptionalDifference_mem : ratExceptionalDifference p ∈ sAdelePolarSubspace ℚ Sₚ := by
  refine (mem_sAdelePolarSubspace _).mpr ⟨ratExceptionalDifference_zero p, ?_⟩
  rw [sAdeleSchwartzFourier_apply_zero, ratExceptionalDifference_integral]

/-- The prime ideal corresponding to a rational prime is generated by that prime. -/
private theorem ratExceptional_primeIdeal :
    Ideal.span {(p.val : 𝓞 ℚ)} = (vₚ).asIdeal := by
  let e := Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)
  apply (Ideal.relIsoOfBijective e.toRingHom e.bijective).symm.injective
  change Ideal.map e.toRingHom _ = Ideal.map e.toRingHom _
  rw [Ideal.map_span, Set.image_singleton, map_natCast]
  have hp : (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ) vₚ).val = p.val :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  rw [← hp]
  exact Rat.HeightOneSpectrum.span_natGenerator vₚ

/-- The finite place attached to the rational prime has residue field of size `p`. -/
private theorem ratExceptional_absNorm : (vₚ).asIdeal.absNorm = p.val := by
  rw [← ratExceptional_primeIdeal p, RatRingOfIntegers.absNorm_span_natCast]

open scoped WithZero in
/-- The translating idele has norm `p⁻¹` because the rational prime is a local uniformizer. -/
private theorem ratExceptional_ideleNorm :
    ((sIdeleNorm ℚ Sₚ (ratExceptionalIdele p)).val : ℝ) = (p.val : ℝ)⁻¹ := by
  have hπ : (Valued.v : Valuation ((vₚ).adicCompletion ℚ) ℤᵐ⁰).IsUniformizer
      (p.val : (vₚ).adicCompletion ℚ) := by
    have hval := (vₚ).valuedAdicCompletion_eq_valuation (K := ℚ) (p.val : 𝓞 ℚ)
    rw [HeightOneSpectrum.valuation_of_algebraMap] at hval
    change Valued.v (p.val : (vₚ).adicCompletion ℚ) = _
    rw [congrArg Units.val (Valuation.IsRankOneDiscrete.generator_eq_exp_neg_one_of_surjective
      ((vₚ).valuedAdicCompletion_surjective ℚ))]
    simpa only [Units.val_mk0, map_natCast] using hval.trans
      ((vₚ).intValuation_singleton (Nat.cast_ne_zero.mpr p.property.ne_zero) (ratExceptional_primeIdeal p).symm)
  let eval : (Aₚˣ →* ℝ≥0ˣ) →* ℝ :=
    NNReal.toRealHom.toMonoidHom.comp
      ((Units.coeHom ℝ≥0).comp (MonoidHom.eval (ratExceptionalIdele p)))
  change eval (sIdeleNorm ℚ Sₚ) = _
  simp only [sIdeleNorm, map_mul, map_prod]
  rw [Fintype.prod_subsingleton _ Rat.infinitePlace, Fintype.prod_subsingleton _
    (⟨vₚ, Finset.mem_singleton_self _⟩ : Sₚ)]
  change ‖(ratExceptionalIdele p).val.1 Rat.infinitePlace‖ ^ Rat.infinitePlace.mult *
    ‖(ratExceptionalIdele p).val.2 ⟨vₚ, Finset.mem_singleton_self _⟩‖ = _
  rw [ratExceptionalIdele_val]
  change ‖(1 : Rat.infinitePlace.Completion)‖ ^ Rat.infinitePlace.mult *
    ‖(p.val : (vₚ).adicCompletion ℚ)‖ = _
  simpa only [norm_one, one_pow, one_mul, ratExceptional_absNorm p] using
    norm_uniformizer_adicCompletion vₚ _ hπ

/-- Meromorphic functions agreeing on an open right half-plane agree off a discrete set. -/
private theorem ratExceptional_codiscrete_of_eq_right {U V : ℂ → ℂ}
    (hU : Meromorphic U) (hV : Meromorphic V)
    (h : ∀ z : ℂ, 1 < z.re → U z = V z) : U =ᶠ[codiscrete ℂ] V := by
  have hnear : ∀ᶠ z in 𝓝 (2 : ℂ), 1 < z.re :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
  have he : meromorphicOrderAt (U - V) 2 = ⊤ :=
    meromorphicOrderAt_eq_top_iff.mpr
      ((hnear.filter_mono nhdsWithin_le_nhds).mono fun z hz ↦ sub_eq_zero.mpr (h z hz))
  apply eventuallyEq_codiscrete_iff_forall_eventuallyEq_nhdsNE.mpr
  intro z
  exact (meromorphicOrderAt_eq_top_iff.mp ((hU.sub hV).meromorphicOn
    |>.meromorphicOrderAt_eq_top_of_isPreconnected
      isPreconnected_univ (Set.mem_univ (2 : ℂ)) (Set.mem_univ z) he)).mono
    fun _ hw ↦ sub_eq_zero.mp hw

/-- The zeta function on the trivial norm-twist chart is meromorphic. -/
private theorem ratExceptional_local_meromorphic (f : testSpace) :
    Meromorphic (fun u ↦ sLocalIdelicZFunction f (chart u)) := by
  intro u
  exact (sLocalIdelicZFunction_meromorphic f (1 : PontryaginDual (SIdeleQuotient ℚ Sₚ))
    (Set.mem_univ u)).meromorphicAt

/-- Paper: Example 8.2.2.3, p. 437. The Mellin transform acquires the factor one minus
the inverse prime power.
Deviation: Equality on the codiscrete filter expresses the printed meromorphic identity. -/
theorem ratExceptionalDifference_mellin :
    (fun u ↦ sLocalIdelicZFunction (ratExceptionalDifference p) (chart u)) =ᶠ[codiscrete ℂ]
      (fun u ↦ (1 - (p.val : ℂ) ^ (-u)) * sLocalIdelicZFunction (ratExceptionalTest p) (chart u)) := by
  let h := ratExceptionalTest p
  let t := schwartzBruhatUnitTranslate (ratExceptionalIdele p) h
  have hsub : (fun u ↦ sLocalIdelicZFunction (ratExceptionalDifference p) (chart u))
      =ᶠ[codiscrete ℂ] (fun u ↦ sLocalIdelicZFunction h (chart u) -
        sLocalIdelicZFunction t (chart u)) := by
    apply ratExceptional_codiscrete_of_eq_right (ratExceptional_local_meromorphic p _)
      ((ratExceptional_local_meromorphic p h).sub (ratExceptional_local_meromorphic p t))
    intro u hu
    have hc : ∃ (χ : PontryaginDual (SIdeleQuotient ℚ Sₚ)) (s : ℂ),
        0 < s.re ∧ chart u = quasiCharacterNormTwist (sIdeleQuotientNorm ℚ Sₚ)
          (isProperMap_sIdeleQuotientNorm ℚ Sₚ).continuous
          ((⟨Circle.coeHom, continuous_subtype_val⟩ : Circle →ₜ* ℂ).comp χ) s :=
      ⟨1, u, zero_lt_one.trans hu, rfl⟩
    simp only [Pi.sub_apply, sLocalIdelicZFunction_eq_integral _ hc]
    exact (integral_congr_ae (.of_forall fun _ ↦ sub_mul _ _ _)).trans
      (integral_sub (sLocalIdelicZetaIntegral_integrable h _ hc)
        (sLocalIdelicZetaIntegral_integrable t _ hc))
  filter_upwards [hsub] with u hu
  have hval : chart u (QuotientGroup.mk (ratExceptionalIdele p)) = (p.val : ℂ) ^ (-u) := by
    change (1 : ℂ) * (((((sIdeleQuotientNorm ℚ Sₚ) (QuotientGroup.mk (ratExceptionalIdele p))).val
      : ℝ≥0) : ℝ) : ℂ) ^ u = _
    rw [one_mul, sIdeleQuotientNorm_mk, ratExceptional_ideleNorm, Complex.ofReal_inv,
      Complex.ofReal_natCast, Complex.inv_cpow, Complex.cpow_neg]
    rw [Complex.natCast_arg]
    exact Real.pi_pos.ne
  rw [hu, show t = schwartzBruhatUnitTranslate (ratExceptionalIdele p) h from rfl,
    sLocalPrincipalPartCoeff_translate_zeta, hval, sub_mul, one_mul]

/-- Paper: Example 8.2.2.3, p. 437. The constant of the preceding proof is the real
residue scalar two times the finite unit mass divided by the prime logarithm. -/
def ratExceptionalResidueConstant : ℝ :=
  2 * ((finiteLocalMultiplicativeTamagawaMeasure ℚ vₚ) ((vₚ).adicCompletionIntegers ℚ).units).toReal /
    Real.log p.val

/-- The rational different is trivial, so each finite integer unit group has mass one. -/
private theorem ratExceptional_unitMass (v : HeightOneSpectrum (𝓞 ℚ)) :
    finiteLocalMultiplicativeTamagawaMeasure ℚ v (v.adicCompletionIntegers ℚ).units = 1 := by
  have hd : differentIdeal ℤ (𝓞 ℚ) = 1 := by
    rw [Ideal.one_eq_top, ← Ideal.absNorm_eq_one_iff,
      NumberField.absNorm_differentIdeal ℚ (𝓞 ℚ), NumberField.discr_rat]
    rfl
  have hdvd : ¬ v.asIdeal ∣ (1 : Ideal (𝓞 ℚ)) := fun h ↦
    v.isPrime.ne_top (Ideal.isUnit_iff.mp (isUnit_iff_dvd_one.mpr h))
  rw [finiteLocalMultiplicativeTamagawaMeasure_integerUnits, hd,
    multiplicity_eq_zero_of_not_dvd hdvd]
  simp

/-- Paper: Example 8.2.2.3, p. 437. The residue constant is positive. -/
theorem ratExceptionalResidueConstant_pos : 0 < ratExceptionalResidueConstant p := by
  rw [ratExceptionalResidueConstant, ratExceptional_unitMass, ENNReal.toReal_one, mul_one]
  exact div_pos (by norm_num) (Real.log_pos (by exact_mod_cast p.property.one_lt))

/-- Dividing the prime multiplier by its simple zero leaves an analytic factor. -/
private theorem ratExceptional_multiplier_factor :
    ∃ D : ℂ → ℂ, AnalyticAt ℂ D 0 ∧ D 0 = Real.log p.val ∧
      ∀ u : ℂ, 1 - (p.val : ℂ) ^ (-u) = u * D u := by
  let M (u : ℂ) := 1 - (p.val : ℂ) ^ (-u)
  let L : ℂ := Real.log p.val
  have he : M = fun u ↦ 1 - Complex.exp (L * -u) := by
    funext u
    change 1 - (p.val : ℂ) ^ (-u) = _
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast p.property.ne_zero), ← Complex.natCast_log]
  have ha : AnalyticAt ℂ M 0 := by rw [he]; fun_prop
  have h₀ : M 0 = 0 := by simp [M]
  have hd : HasDerivAt M L 0 := by
    rw [he]
    have hlin : HasDerivAt (fun u : ℂ ↦ L * -u) (-L) 0 := by
      simpa only [id_eq, mul_neg, mul_one] using ((hasDerivAt_id (0 : ℂ)).fun_neg.const_mul L)
    simpa only [mul_neg, mul_zero, neg_zero, Complex.exp_zero, one_mul, neg_neg, Function.comp_apply] using
      ((Complex.hasDerivAt_exp (L * -(0 : ℂ))).comp 0 hlin).const_sub (1 : ℂ)
  refine ⟨dslope M 0, ha.dslope 0, ?_, fun u ↦ ?_⟩
  · rw [dslope_same, hd.deriv]
  · simpa only [M, sub_zero, smul_eq_mul] using (sub_smul_dslope_of_zero h₀ u).symm

local notation "χ₀" => (1 : PontryaginDual (IdeleClassGroup (𝓞 ℚ) ℚ))
local notation "Zₛ(" f ")" => (fun u : ℂ ↦ sLocalIdelicZFunction f (chart u))
local notation "Z𝔽(" f ")" =>
  (fun u : ℂ ↦ globalIdelicZFunction (sAdeleSchwartzToGlobal ℚ Sₚ f) (ideleClassNormTwist χ₀ u))

/-- The finite Hecke L-function for the trivial rational character is Riemann zeta. -/
private theorem ratExceptional_finiteL (s : ℂ) (hs : 1 < s.re) :
    finiteHeckeL χ₀ ⟨s, hs⟩ = riemannZeta s := by
  have hd : dedekindZeta ℚ s = riemannZeta s := by
    rw [dedekindZeta, zeta_eq_tsum_one_div_nat_cpow hs]
    have hc (n : ℕ) : Nat.card {I : Ideal (𝓞 ℚ) // I.absNorm = n} = 1 := by
      let : Unique {I : Ideal (𝓞 ℚ) // I.absNorm = n} :=
        { default := ⟨_, RatRingOfIntegers.absNorm_span_natCast n⟩
          uniq := fun I ↦ by
            apply Subtype.ext
            obtain ⟨m, hm⟩ := RatRingOfIntegers.exists_eq_span_natCast I.val
            have hmn : m = n := by simpa only [hm, RatRingOfIntegers.absNorm_span_natCast] using I.property
            simpa only [hmn] using hm }
      exact Nat.card_unique
    simp only [hc, Nat.cast_one, LSeries]
    apply tsum_congr
    intro n
    by_cases hn : n = 0
    · subst n
      simp [LSeries.term, Complex.zero_cpow (Complex.ne_zero_of_one_lt_re hs)]
    · simp [LSeries.term, hn]
  have he := completedHeckeL_one_eq_dedekindZeta (F := ℚ) ⟨s, hs⟩
  rw [← heckeGammaFactor_one, hd] at he
  exact mul_left_cancel₀ (heckeGammaFactor_ne_zero_of_re_pos χ₀ (zero_lt_one.trans hs)) he

/-- Riemann zeta is meromorphic also at its pole at one. -/
private theorem ratExceptional_riemannZeta_meromorphic : Meromorphic riemannZeta := by
  intro z
  by_cases hz : z = 1
  · subst z
    have hΛ : MeromorphicAt completedRiemannZeta 1 := by
      rw [funext completedRiemannZeta_eq]
      exact ((differentiable_completedZeta₀.analyticAt 1).meromorphicAt.sub
        (analyticAt_const.meromorphicAt.div analyticAt_id.meromorphicAt)).sub
        (analyticAt_const.meromorphicAt.div ((analyticAt_const.sub analyticAt_id).meromorphicAt))
    refine (hΛ.mul (Complex.differentiable_Gammaℝ_inv.analyticAt 1).meromorphicAt).congr ?_
    filter_upwards [nhdsWithin_le_nhds (isOpen_compl_singleton.mem_nhds
      (show (1 : ℂ) ∈ ({0} : Set ℂ)ᶜ by simp))] with u hu
    exact (riemannZeta_def_of_ne_zero hu).symm
  · exact (analyticOn_riemannZeta z hz).meromorphicAt

/-- For the singleton set of finite places, insertion supplies the factor
`(1 - p^(-u)) ζ(u)`. -/
private theorem ratExceptional_insertion (f : testSpace) :
    Z𝔽(f) =ᶠ[codiscrete ℂ] fun u ↦ Zₛ(f) u * (1 - (p.val : ℂ) ^ (-u)) * riemannZeta u := by
  have hχ : ideleClassNormTwist χ₀ 0 = 1 := by
    ext1 g
    change (1 : ℂ) * _ ^ (0 : ℂ) = 1
    simp
  have hunit (v : HeightOneSpectrum (𝓞 ℚ)) (u : (v.adicCompletion ℚ)ˣ) :
      (1 : HeckeCharacter (𝓞 ℚ) ℚ).restrict v u = 1 := by
    rw [HeckeCharacter.restrict, MulChar.ofUnitHom_coe]
    rfl
  have hu (v : HeightOneSpectrum (𝓞 ℚ)) : (1 : HeckeCharacter (𝓞 ℚ) ℚ).IsUnramifiedAt v :=
    HeckeCharacter.isUnramifiedAt_iff.mpr fun x ↦
      hunit v (Units.map (v.adicCompletionIntegers ℚ).subtype.toMonoidHom x)
  have hS : ideleClassNormTwist χ₀ 0 ∈ unramifiedOutside ℚ Sₚ := by
    rw [hχ]
    exact fun v _ ↦ hu v
  have hc : sIdeleRestriction ℚ Sₚ ⟨ideleClassNormTwist χ₀ 0, hS⟩ = c₀ := by
    ext1 g
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective g
    rw [sIdeleRestriction_mk]
    change ideleClassNormTwist χ₀ 0 _ = 1
    rw [hχ]
    rfl
  have hEuler (u : ℂ) :
      (finiteHeckeEulerFactor χ₀ vₚ u)⁻¹ = 1 - (p.val : ℂ) ^ (-u) := by
    let val : Valuation ((vₚ).adicCompletion ℚ) (WithZero (Multiplicative ℤ)) := Valued.v
    let g := Units.mk0 (val.exists_isUniformizer_of_isCyclic_of_nontrivial.choose : (vₚ).adicCompletion ℚ)
      val.exists_isUniformizer_of_isCyclic_of_nontrivial.choose_spec.ne_zero
    have hv : (1 : HeckeCharacter (𝓞 ℚ) ℚ).localValue vₚ = 1 := hunit vₚ g
    rw [finiteHeckeEulerFactor, hχ, ite_eq_left (hu vₚ), hv, one_mul, inv_inv,
      ratExceptional_absNorm p]
  obtain ⟨L, hL, hLe⟩ := finiteHeckeL_exists_continuation χ₀
  have hζ : L =ᶠ[codiscrete ℂ] riemannZeta :=
    ratExceptional_codiscrete_of_eq_right (fun u ↦ hL.meromorphicOn u (Set.mem_univ u))
      ratExceptional_riemannZeta_meromorphic fun u hu ↦ (hLe ⟨u, hu⟩).trans (ratExceptional_finiteL u hu)
  have hI := weilIdentity_unramifiedOutside_meromorphic Sₚ f χ₀ hS L hL
    (fun u hu ↦ hLe ⟨u, hu⟩)
  dsimp only at hI
  rw [hc] at hI
  filter_upwards [hI, hζ] with u hIu hζu
  simpa only [ratExceptional_unitMass, ENNReal.toReal_one, Complex.ofReal_one, finprod_one,
    one_mul, Finset.prod_singleton, hEuler, hζu] using hIu

/-- The volume formula over the rationals has class number and regulator one,
and two roots of unity. -/
private theorem ratExceptional_classMass :
    normOneIdeleClassTamagawaMeasure ℚ Set.univ = 1 := by
  have hRank : Module.finrank ℚ ℚ = 1 := Module.finrank_self ℚ
  have hreg : NumberField.Units.regulator ℚ = 1 := by
    let : IsEmpty {w : InfinitePlace ℚ // w ≠ Rat.infinitePlace} :=
      ⟨fun w ↦ w.property (Subsingleton.elim _ _)⟩
    have hr : NumberField.Units.rank ℚ = 0 := by
      rw [NumberField.Units.rank, Fintype.card_unique]
    let : IsEmpty (Fin (NumberField.Units.rank ℚ)) := by
      rw [hr]
      infer_instance
    rw [NumberField.Units.regulator_eq_det ℚ Rat.infinitePlace (Equiv.equivOfIsEmpty _ _),
      Matrix.det_isEmpty, abs_one]
  rw [normOneIdeleClassTamagawaMeasure_volume,
    InfinitePlace.nrRealPlaces_eq_one_of_finrank_eq_one hRank,
    InfinitePlace.nrComplexPlaces_eq_zero_of_finrank_eq_one hRank,
    classNumber_eq_one_iff.mpr inferInstance, hreg, NumberField.discr_rat,
    NumberField.Units.torsionOrder_eq_two_of_odd_finrank (by rw [hRank]; decide)]
  norm_num

/-- The insertion factor divided by the coordinate is analytic and nonzero at zero. -/
private theorem ratExceptional_insertion_factor (f : testSpace) :
    ∃ C : ℂ → ℂ, AnalyticAt ℂ C 0 ∧ C 0 = -(Real.log p.val : ℂ) / 2 ∧
      Z𝔽(f) =ᶠ[𝓝[≠] (0 : ℂ)] fun u ↦ u * C u * Zₛ(f) u := by
  obtain ⟨D, hD, hD₀, hfactor⟩ := ratExceptional_multiplier_factor p
  have hζ : AnalyticAt ℂ riemannZeta 0 := analyticOn_riemannZeta 0 (by simp)
  refine ⟨fun u ↦ D u * riemannZeta u, hD.mul hζ, ?_, ?_⟩
  · change D 0 * riemannZeta 0 = _
    rw [hD₀, riemannZeta_zero]
    ring
  · filter_upwards [nhdsNE_le_codiscrete 0 (ratExceptional_insertion p f)] with u hu
    rw [hu, hfactor]
    ring

/-- The numerator of the local transform after clearing the double pole.
Its value is computed from the global residue and the insertion factor. -/
private theorem ratExceptional_local_numerator (f : testSpace) :
    ∃ H : ℂ → ℂ, AnalyticAt ℂ H 0 ∧
      H 0 = ratExceptionalResidueConstant p * f (Multiplicative.ofAdd 0) ∧
      Zₛ(f) =ᶠ[𝓝[≠] (0 : ℂ)] fun u ↦ H u / u ^ 2 := by
  let F := sAdeleSchwartzToGlobal ℚ Sₚ f
  have hF₀ : F (Multiplicative.ofAdd 0) = f (Multiplicative.ofAdd 0) := by
    dsimp only [F]
    rw [sAdeleSchwartzToGlobal_apply, ite_eq_left (fun w _ ↦
      (w.adicCompletionIntegers ℚ).zero_mem), map_zero]
  let W (u : ℂ) := u * Z𝔽(f) u
  have hlim : Tendsto W (𝓝[≠] 0) (𝓝 (-f (Multiplicative.ofAdd 0))) := by
    simpa only [W, F, ratExceptional_classMass, ENNReal.toReal_one, Complex.ofReal_one, neg_one_mul,
      hF₀] using globalIdelicZFunction_residue_zero F
  have hW : MeromorphicAt W 0 := (MeromorphicAt.id 0).mul
    ((globalIdelicZFunction_meromorphic F χ₀ (Set.mem_univ 0)).meromorphicAt)
  obtain ⟨B, hB, hWB⟩ := (hW.meromorphicOrderAt_nonneg_iff.mp
    ((tendsto_nhds_iff_meromorphicOrderAt_nonneg hW).mp ⟨_, hlim⟩))
  have hB₀ : B 0 = -f (Multiplicative.ofAdd 0) :=
    tendsto_nhds_unique (hB.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) (hlim.congr' hWB)
  obtain ⟨C, hC, hC₀, hI⟩ := ratExceptional_insertion_factor p f
  have hCne : C 0 ≠ 0 := by
    rw [hC₀]
    exact div_ne_zero (neg_ne_zero.mpr (ratPrime_log_ne_zero p)) two_ne_zero
  refine ⟨fun u ↦ B u / C u, hB.div hC hCne, ?_, ?_⟩
  · change B 0 / C 0 = _
    rw [hB₀, hC₀, ratExceptionalResidueConstant, ratExceptional_unitMass, ENNReal.toReal_one,
      mul_one, Complex.ofReal_div, Complex.ofReal_ofNat]
    field_simp [ratPrime_log_ne_zero p]
  · filter_upwards [hWB, hI, self_mem_nhdsWithin,
      nhdsWithin_le_nhds (hC.continuousAt.eventually_ne hCne)] with u hBu hIu (hu : u ≠ 0) hCu
    have hBu' : u * (u * C u * Zₛ(f) u) = B u := by
      simpa only [W, hIu] using hBu
    rw [← hBu']
    field_simp

/-- The coefficient of exponent minus two reads the value of the analytic numerator. -/
private theorem ratExceptional_coeff_two (f : testSpace) :
    sLocalPrincipalPartCoeff c₀ 2 f = ratExceptionalResidueConstant p * f (Multiplicative.ofAdd 0) := by
  obtain ⟨H, hH, hH₀, hZ⟩ := ratExceptional_local_numerator p f
  rw [← hH₀]
  change complexResidue (fun u ↦ Zₛ(f) u / u ^ (-(2 : ℤ) + 1)) 0 = _
  refine (sLocalPrincipalPartCoeff_translate_congr (h := fun u ↦ H u / (u - 0)) ?_).trans
    (complexResidue_div_sub hH)
  filter_upwards [hZ, self_mem_nhdsWithin] with u hu (hune : u ≠ 0)
  rw [hu, sub_zero, show (-(2 : ℤ) + 1) = -(1 : ℤ) by decide, zpow_neg, zpow_one]
  field_simp

/-- Paper: Example 8.2.2.3, p. 437. The double-pole coefficient of h is the constant
times its value at zero, hence minus that constant. -/
theorem ratExceptionalTest_leading :
    sLocalPrincipalPartCoeff c₀ 2 (ratExceptionalTest p) =
        ratExceptionalResidueConstant p * ratExceptionalTest p (Multiplicative.ofAdd 0) ∧
      sLocalPrincipalPartCoeff c₀ 2 (ratExceptionalTest p) = -(ratExceptionalResidueConstant p : ℂ) := by
  rw [ratExceptional_coeff_two p, ratExceptionalTest_zero, mul_neg_one]
  exact ⟨rfl, rfl⟩

/-- A nonzero analytic numerator gives the exact Laurent order of the local transform. -/
private theorem ratExceptional_local_order_of_numerator (f : testSpace) (n : ℕ) {H : ℂ → ℂ}
    (hH : AnalyticAt ℂ H 0) (hH₀ : H 0 ≠ 0)
    (hZ : Zₛ(f) =ᶠ[𝓝[≠] (0 : ℂ)] fun u ↦ H u / u ^ n) :
    meromorphicOrderAt Zₛ(f) 0 = ((-(n : ℤ) : ℤ) : WithTop ℤ) := by
  refine (meromorphicOrderAt_eq_int_iff (ratExceptional_local_meromorphic p f 0)).mpr
    ⟨H, hH, hH₀, hZ.mono fun u hu ↦ ?_⟩
  calc
    sLocalIdelicZFunction f (chart u) = H u / u ^ n := hu
    _ = (u - 0) ^ (-(n : ℤ)) • H u := by
      rw [sub_zero, smul_eq_mul, zpow_neg, zpow_natCast, div_eq_inv_mul]

/-- Paper: Example 8.2.2.3, p. 437. Before subtraction, the local transform of
h has a double pole at the trivial character. -/
theorem ratExceptionalTest_local_order :
    meromorphicOrderAt (fun u ↦ sLocalIdelicZFunction (ratExceptionalTest p) (chart u)) 0 = -2 := by
  obtain ⟨H, hH, hH₀, hZ⟩ := ratExceptional_local_numerator p (ratExceptionalTest p)
  have hHne : H 0 ≠ 0 := by
    rw [hH₀, ratExceptionalTest_zero, mul_neg_one]
    exact neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (ratExceptionalResidueConstant_pos p).ne')
  exact ratExceptional_local_order_of_numerator p (ratExceptionalTest p) 2 hH hHne hZ

/-- Paper: Example 8.2.2.3, p. 437. Removing the linear term from the prime multiplier
leaves a remainder of order at least two. -/
theorem ratExceptional_multiplier_expansion :
    (fun u : ℂ ↦ 1 - (p.val : ℂ) ^ (-u) - u * Real.log p.val) =O[𝓝 0] (fun u : ℂ ↦ u ^ 2) := by
  obtain ⟨D, hD, hD₀, hfactor⟩ := ratExceptional_multiplier_factor p
  have hO : (fun u ↦ D u - D 0) =O[𝓝 (0 : ℂ)] (fun u ↦ u) := by
    simpa only [sub_zero] using hD.differentiableAt.hasDerivAt.isBigO_sub
  refine ((isBigO_refl (fun u : ℂ ↦ u) (𝓝 0)).mul hO).congr'
    (.of_forall fun u ↦ ?_) (.of_forall fun u ↦ (pow_two u).symm)
  simp only [hfactor, ← hD₀, mul_sub]

/-- Paper: Example 8.2.2.3, p. 437. Every test with the two zero moments loses the
coefficient of the double pole. -/
theorem ratExceptional_polar_leading (f : sAdelePolarSubspace ℚ Sₚ) :
    sLocalPrincipalPartCoeff c₀ 2 f.val = 0 := by
  rw [ratExceptional_coeff_two p, ((mem_sAdelePolarSubspace f.val).mp f.property).1, mul_zero]

/-- Paper: Example 8.2.2.3, p. 437. The double-pole coefficient of f vanishes. -/
theorem ratExceptionalDifference_leading : sLocalPrincipalPartCoeff c₀ 2 (ratExceptionalDifference p) = 0 := by
  exact ratExceptional_polar_leading p ⟨ratExceptionalDifference p, ratExceptionalDifference_mem p⟩

/-- The prime multiplier uses up one pole of the test and multiplies its leading coefficient
by the logarithm of the prime. -/
private theorem ratExceptional_difference_numerator :
    ∃ H : ℂ → ℂ, AnalyticAt ℂ H 0 ∧ H 0 = -(ratExceptionalResidueConstant p : ℂ) * Real.log p.val ∧
      Zₛ(ratExceptionalDifference p) =ᶠ[𝓝[≠] (0 : ℂ)] fun u ↦ H u / u := by
  obtain ⟨D, hD, hD₀, hfactor⟩ := ratExceptional_multiplier_factor p
  obtain ⟨B, hB, hB₀, hZ⟩ := ratExceptional_local_numerator p (ratExceptionalTest p)
  refine ⟨fun u ↦ B u * D u, hB.mul hD, ?_, ?_⟩
  · change B 0 * D 0 = _
    rw [hB₀, hD₀, ratExceptionalTest_zero, mul_neg_one]
  · filter_upwards [nhdsNE_le_codiscrete 0 (ratExceptionalDifference_mellin p), hZ,
      self_mem_nhdsWithin] with u hdiff hu (hune : u ≠ 0)
    rw [hdiff, hu, hfactor]
    field_simp

/-- Paper: Example 8.2.2.3, p. 437. The residue of f is minus the residue constant times log p. -/
theorem ratExceptionalDifference_residue :
    sLocalPrincipalPartCoeff c₀ 1 (ratExceptionalDifference p) =
      -(ratExceptionalResidueConstant p : ℂ) * Real.log p.val := by
  obtain ⟨H, hH, hH₀, hZ⟩ := ratExceptional_difference_numerator p
  rw [← hH₀]
  change complexResidue (fun u ↦ Zₛ(ratExceptionalDifference p) u / u ^ (-(1 : ℤ) + 1)) 0 = _
  refine (sLocalPrincipalPartCoeff_translate_congr (h := fun u ↦ H u / (u - 0)) ?_).trans
    (complexResidue_div_sub hH)
  filter_upwards [hZ] with u hu
  simpa only [sub_zero, neg_add_cancel, zpow_zero, div_one] using hu

/-- Paper: Example 8.2.2.3, p. 437. The extra vanishing condition on the residue fails. -/
theorem ratExceptionalDifference_residue_ne_zero :
    sLocalPrincipalPartCoeff c₀ 1 (ratExceptionalDifference p) ≠ 0 := by
  rw [ratExceptionalDifference_residue p]
  exact mul_ne_zero
    (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (ratExceptionalResidueConstant_pos p).ne'))
    (ratPrime_log_ne_zero p)

/-- Paper: Example 8.2.2.3, p. 437. The local transform of the difference has a simple pole. -/
theorem ratExceptionalDifference_local_order :
    meromorphicOrderAt (fun u ↦ sLocalIdelicZFunction (ratExceptionalDifference p) (chart u)) 0 = -1 := by
  obtain ⟨H, hH, hH₀, hZ⟩ := ratExceptional_difference_numerator p
  have hHne : H 0 ≠ 0 := by
    rw [hH₀, ← ratExceptionalDifference_residue p]
    exact ratExceptionalDifference_residue_ne_zero p
  exact ratExceptional_local_order_of_numerator p (ratExceptionalDifference p) 1 hH hHne
    (by simpa only [pow_one] using hZ)

/-- Paper: Example 8.2.2.3, p. 437. Global insertion gives order zero at the
trivial character, one below the required finite multiplicity. -/
theorem ratExceptionalDifference_global_order :
    meromorphicOrderAt (fun u ↦ globalIdelicZFunction (sAdeleSchwartzToGlobal ℚ Sₚ (ratExceptionalDifference p))
      (ideleClassNormTwist 1 u)) 0 = 0 := by
  let f := ratExceptionalDifference p
  obtain ⟨C, hC, hC₀, hI⟩ := ratExceptional_insertion_factor p f
  have hCne : C 0 ≠ 0 := by
    rw [hC₀]
    exact div_ne_zero (neg_ne_zero.mpr (ratPrime_log_ne_zero p)) two_ne_zero
  have he : Z𝔽(f) =ᶠ[𝓝[≠] (0 : ℂ)] C * (id * Zₛ(f)) :=
    hI.mono fun u hu ↦ hu.trans
      ((mul_assoc u (C u) (Zₛ(f) u)).trans (mul_left_comm u (C u) (Zₛ(f) u)))
  rw [meromorphicOrderAt_congr he, meromorphicOrderAt_mul_of_ne_zero hC hCne,
    meromorphicOrderAt_mul (MeromorphicAt.id 0) (ratExceptional_local_meromorphic p f 0),
    meromorphicOrderAt_id, ratExceptionalDifference_local_order p]
  rfl

end ExceptionalCoefficient

end RiemannMasullo
