module

public import RiemannMasullo.Ch02_AdelicTheta.Sec4
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Topology.LocallyConstant.Algebra
import RiemannMasullo.ForMathlib.NumberTheory.NumberField.Completion.FinitePlace

/-! # Exact rational S-local theta growth at one finite prime -/

@[expose] public noncomputable section

open Asymptotics Filter IsDedekindDomain NumberField Set TopologicalSpace
open scoped Classical Distributions NNReal

namespace RiemannMasullo

variable (p : Nat.Primes)

set_option quotPrecheck false in
local notation "place" => (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm p
local notation "S" => ({place} : Finset (HeightOneSpectrum (𝓞 ℚ)))
local notation "A" => SAdeleRing ℚ S
local notation "D" => 𝓓((⊤ : Opens ℝ), ℂ)
local notation "realPart" => InfinitePlace.Completion.extensionEmbeddingOfIsReal
  Rat.isReal_infinitePlace

/-- Paper: Example 2.4.1.3, p. 75. An even real-place test can be chosen to equal
one on the closed unit interval and to have support in `(-p,p)`. -/
theorem exists_ratOnePrimeCutoff :
    ∃ h : D, Function.Even (⇑h) ∧ (∀ x ∈ Icc (-1 : ℝ) 1, h x = 1) ∧
      tsupport (⇑h) ⊆ Ioo (-(p.val : ℝ)) (p.val : ℝ) := by
  have hp : 1 < (p.val : ℝ) := by exact_mod_cast p.property.one_lt
  let b : ContDiffBump (0 : ℝ) := ⟨1, (1 + p.val) / 2, zero_lt_one, by linarith⟩
  let f : ℝ → ℂ := fun x ↦ (b x : ℂ)
  have hsupport : tsupport f = Metric.closedBall 0 b.rOut := by
    have hs : Function.support f = Function.support (⇑b) :=
      Set.ext fun x ↦ Complex.ofReal_ne_zero
    rw [tsupport, hs, ← tsupport, b.tsupport_eq]
  let h : D := ⟨f, Complex.ofRealCLM.contDiff.comp b.contDiff,
    by rw [HasCompactSupport, hsupport]; exact isCompact_closedBall _ _,
    subset_univ _⟩
  refine ⟨h, fun x ↦ congrArg Complex.ofReal (b.neg x), ?_, ?_⟩
  · intro x hx
    have hb : x ∈ Metric.closedBall 0 b.rIn := by
      simpa only [b, Real.closedBall_eq_Icc, zero_sub, zero_add] using hx
    change (b x : ℂ) = 1
    rw [b.one_of_mem_closedBall hb, Complex.ofReal_one]
  · change tsupport f ⊆ _
    rw [hsupport, Real.closedBall_eq_Icc, zero_sub, zero_add]
    intro x hx
    change -((1 + (p.val : ℝ)) / 2) ≤ x ∧ x ≤ (1 + (p.val : ℝ)) / 2 at hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

set_option quotPrecheck false in
local notation "tensorValue" => fun (h : D) ↦
  {a : A | ∀ v : S, a.2 v ∈ v.val.adicCompletionIntegers ℚ}.indicator
    (fun a ↦ h (realPart (a.1 Rat.infinitePlace)))

/-- The real test is Schwartz in the mixed coordinates of the rational infinite adeles. -/
private theorem ratOnePrimeTensor_arch (h : D) :
    ∃ f : SchwartzBruhat (Multiplicative (InfiniteAdeleRing ℚ)),
      ∀ x : InfiniteAdeleRing ℚ, f (Multiplicative.ofAdd x) = h (realPart (x Rat.infinitePlace)) := by
  let w : {v : InfinitePlace ℚ // v.IsReal} := ⟨Rat.infinitePlace, Rat.isReal_infinitePlace⟩
  let : Unique {v : InfinitePlace ℚ // v.IsReal} :=
    ⟨⟨w⟩, fun v ↦ Subtype.ext (Subsingleton.elim v.val w.val)⟩
  let : IsEmpty {v : InfinitePlace ℚ // v.IsComplex} :=
    ⟨fun v ↦ (InfinitePlace.not_isReal_iff_isComplex.mpr v.property)
      (Subsingleton.elim v.val Rat.infinitePlace ▸ Rat.isReal_infinitePlace)⟩
  let e : mixedEmbedding.mixedSpace ℚ ≃L[ℝ] ℝ :=
    (ContinuousLinearEquiv.prodUnique ℝ _ _).trans (ContinuousLinearEquiv.piUnique ℝ fun _ ↦ ℝ)
  let g : InfiniteAdeleRing ℚ → ℂ := fun x ↦ h (realPart (x Rat.infinitePlace))
  have hg : g ∘ Multiplicative.toAdd ∈
      schwartzBruhatSubmodule (Multiplicative (InfiniteAdeleRing ℚ)) := by
    apply (mem_archimedeanSchwartzBruhat_iff g).2
    refine ⟨SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e
      (h.hasCompactSupport.toSchwartzMap h.contDiff), fun x ↦ ?_⟩
    rfl
  exact ⟨⟨_, hg⟩, fun _ ↦ rfl⟩

open scoped TensorProduct in
/-- Paper: Example 2.4.1.3, p. 75. The tensor of the real test and the p-adic
unit-ball indicator is an S-local Schwartz–Bruhat function. -/
theorem ratOnePrimeTensor_mem (h : D) :
    (fun x : Multiplicative A ↦ tensorValue h x.toAdd) ∈
      schwartzBruhatSubmodule (Multiplicative A) := by
  classical
  obtain ⟨f, hf⟩ := ratOnePrimeTensor_arch h
  have hfinite (v : S) :
      ∃ g : SchwartzBruhat (Multiplicative (v.val.adicCompletion ℚ)),
        ∀ x : v.val.adicCompletion ℚ, g (Multiplicative.ofAdd x) =
          (v.val.adicCompletionIntegers ℚ : Set _).indicator (fun _ ↦ (1 : ℂ)) x := by
    let O : Set (v.val.adicCompletion ℚ) := v.val.adicCompletionIntegers ℚ
    have hc : IsCompact O :=
      isCompact_iff_compactSpace.mpr (compactSpace_adicCompletionIntegers v.val)
    have ho : IsOpen O := Valued.isOpen_valuationSubring _
    exact (mem_finitePlaceSchwartz_iff ℚ v.val _).2
      ⟨(LocallyConstant.charFn ℂ ⟨hc.isClosed, ho⟩).isLocallyConstant,
        HasCompactSupport.of_support_subset_isCompact hc support_indicator_subset⟩
  choose g hg using hfinite
  obtain ⟨e, he⟩ := sAdeleSchwartz_inductiveTensor_equiv ℚ S
  let F : SchwartzBruhat (Multiplicative A) := e (f ⊗ₜ[ℂ] (⨂ₜ[ℂ] v, g v))
  have hF (x : A) : F (Multiplicative.ofAdd x) = tensorValue h x := by
    change e (f ⊗ₜ[ℂ] (⨂ₜ[ℂ] v, g v)) (Multiplicative.ofAdd x) = _
    rw [he, hf]
    simp only [hg]
    by_cases hx : ∀ v : S, x.2 v ∈ v.val.adicCompletionIntegers ℚ
    · rw [indicator_of_mem (show x ∈ {a : A | ∀ v : S,
        a.2 v ∈ v.val.adicCompletionIntegers ℚ} from hx)]
      rw [Finset.prod_eq_one (fun v _ ↦ indicator_of_mem (hx v) _), mul_one]
    · obtain ⟨v, hv⟩ := not_forall.mp hx
      rw [indicator_of_notMem (show x ∉ {a : A | ∀ v : S,
        a.2 v ∈ v.val.adicCompletionIntegers ℚ} from hx)]
      rw [Finset.prod_eq_zero (Finset.mem_univ v) (indicator_of_notMem hv _), mul_zero]
  rw [← funext fun x : Multiplicative A ↦ hF x.toAdd]
  exact F.property

/-- Paper: Example 2.4.1.3, p. 75. The S-local test is the product of `h` at
infinity and the indicator of the integer ring at the unique finite place. -/
def ratOnePrimeTensor (h : D) : SchwartzBruhat (Multiplicative A) :=
  ⟨fun x ↦ tensorValue h x.toAdd, ratOnePrimeTensor_mem p h⟩

/-- Paper: Example 2.4.1.3, p. 75. The S-idele at index `m` has real component
`p⁻ᵐ` and finite component one. -/
def ratOnePrimeIdele (m : ℕ) : Aˣ :=
  let u : ℝ≥0ˣ := Units.mk0 (p.val : ℝ≥0) (Nat.cast_ne_zero.mpr p.property.ne_zero)
  Units.map (adeleProjection ℚ S).toMonoidHom (ratIdeleNormSection (u ^ (-(m : ℤ))))

local notation "normAt" => fun m ↦ ((Units.val (sIdeleNorm ℚ S (ratOnePrimeIdele p m)) : ℝ≥0) : ℝ)

/-- Projection of the norm section has the chosen positive real coordinate. -/
private theorem ratOnePrimeIdele_real (m : ℕ) :
    realPart ((ratOnePrimeIdele p m).val.1 Rat.infinitePlace) =
      (p.val : ℝ) ^ (-(m : ℤ)) := by
  let u : ℝ≥0ˣ := Units.mk0 (p.val : ℝ≥0) (Nat.cast_ne_zero.mpr p.property.ne_zero)
  let e := InfinitePlace.Completion.ringEquivRealOfIsReal Rat.isReal_infinitePlace
  change e (Pi.mulSingle Rat.infinitePlace (e.symm (((u ^ (-(m : ℤ))).val : ℝ≥0) : ℝ))
    Rat.infinitePlace) = _
  rw [Pi.mulSingle_eq_same, e.apply_symm_apply, Units.val_zpow_eq_zpow_val, NNReal.coe_zpow]
  rfl

/-- Projection of the norm section leaves every finite coordinate equal to one. -/
private theorem ratOnePrimeIdele_finite (m : ℕ) (v : S) :
    (ratOnePrimeIdele p m).val.2 v = 1 := rfl

/-- Paper: Example 2.4.1.3, p. 75. The S-idelic norm on the given sequence is `p⁻ᵐ`. -/
theorem ratOnePrimeIdele_norm {m : ℕ} (hm : 1 ≤ m) :
    normAt m = (p.val : ℝ) ^ (-(m : ℤ)) := by
  let g := ratOnePrimeIdele p m
  let ev : (Aˣ →* ℝ≥0ˣ) →* ℝ :=
    NNReal.toRealHom.toMonoidHom.comp ((Units.coeHom ℝ≥0).comp (MonoidHom.eval g))
  change ev (sIdeleNorm ℚ S) = _
  simp only [sIdeleNorm, map_mul, map_prod]
  rw [Fintype.prod_subsingleton _ Rat.infinitePlace]
  simp only [Rat.isReal_infinitePlace.mult_eq_one, pow_one]
  change ‖g.val.1 Rat.infinitePlace‖ * ∏ v : S, ‖g.val.2 v‖ = _
  simp only [g, ratOnePrimeIdele_finite, norm_one, Finset.prod_const_one, mul_one]
  let e := InfinitePlace.Completion.isometry_extensionEmbeddingOfIsReal Rat.isReal_infinitePlace
  rw [← e.norm_map_of_map_zero (map_zero realPart), ratOnePrimeIdele_real, Real.norm_eq_abs,
    abs_of_pos (zpow_pos (by exact_mod_cast p.property.pos) _)]

open scoped WithZero in
/-- A rational prime power has valuation `exp (-k)` at its own place and one elsewhere. -/
private theorem ratOnePrime_valuation (v : HeightOneSpectrum (𝓞 ℚ)) (k : ℤ) :
    v.valuation ℚ ((p.val : ℚ) ^ k) =
      if v = place then WithZero.exp (-k) else 1 := by
  classical
  let e := Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)
  have hp : (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ) (place)).val = p.val :=
    congrArg Subtype.val (Rat.HeightOneSpectrum.primesEquiv.apply_symm_apply p)
  rw [map_zpow₀ (v.valuation ℚ) (p.val : ℚ) k]
  split_ifs with hv
  · subst v
    have hspan : (place).asIdeal = Ideal.span {(p.val : 𝓞 ℚ)} := by
      apply (Ideal.relIsoOfBijective e.toRingHom e.bijective).symm.injective
      change Ideal.map e.toRingHom _ = Ideal.map e.toRingHom _
      rw [Ideal.map_span, Set.image_singleton, map_natCast, ← hp]
      exact (Rat.HeightOneSpectrum.span_natGenerator (place)).symm
    have hvp : (place).valuation ℚ (p.val : ℚ) = WithZero.exp (-1 : ℤ) := by
      rw [← map_natCast (algebraMap (𝓞 ℚ) ℚ), HeightOneSpectrum.valuation_of_algebraMap]
      exact (place).intValuation_singleton (by exact_mod_cast p.property.ne_zero) hspan
    rw [hvp, ← WithZero.exp_zsmul]
    simp
  · have hvp : v.valuation ℚ (p.val : ℚ) = 1 := by
      rw [← map_natCast (algebraMap (𝓞 ℚ) ℚ)]
      apply v.valuation_eq_one_iff_notMem.mpr
      intro hmem
      have hd : (Rat.HeightOneSpectrum.primesEquiv v).val ∣ p.val :=
        (Rat.HeightOneSpectrum.natGenerator_dvd_iff v).mpr (by
          rw [← map_natCast e]
          exact Ideal.mem_map_of_mem e hmem)
      rcases (Nat.dvd_prime p.property).mp hd with h | h
      · exact (Rat.HeightOneSpectrum.primesEquiv v).property.ne_one h
      · exact hv (Rat.HeightOneSpectrum.primesEquiv.injective (Subtype.ext (h.trans hp.symm)))
    rw [hvp, one_zpow]

/-- A rational with all finite valuations equal to one is a signed integer unit. -/
private theorem ratOnePrime_eq_one_or_neg_one (q : ℚ)
    (hq : ∀ v : HeightOneSpectrum (𝓞 ℚ), v.valuation ℚ q = 1) : q = 1 ∨ q = -1 := by
  obtain ⟨a, ha⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one ℚ q
    (fun v ↦ (hq v).le)
  obtain ⟨b, hb⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one ℚ q⁻¹ (fun v ↦ by
    rw [map_inv₀, hq, inv_one])
  rw [← Rat.ringOfIntegersEquiv_apply_coe] at ha hb
  have hq0 : q ≠ 0 := by
    intro h
    simpa [h] using hq (Rat.HeightOneSpectrum.primesEquiv.symm ⟨2, Nat.prime_two⟩)
  have hab : Rat.ringOfIntegersEquiv a * Rat.ringOfIntegersEquiv b = 1 := by
    exact_mod_cast (show (Rat.ringOfIntegersEquiv a : ℚ) *
      (Rat.ringOfIntegersEquiv b : ℚ) = 1 by rw [ha, hb, mul_inv_cancel₀ hq0])
  rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hab with h | h
  · left
    rw [← ha, h.1, Int.cast_one]
  · right
    rw [← ha, h.1, Int.cast_neg, Int.cast_one]

open scoped WithZero in
/-- Paper: Example 2.4.1.3, p. 75. The rational S-units for the singleton
finite set are exactly the signed integer powers of its prime. -/
theorem ratOnePrime_sUnits :
    Set.range (fun ξ : (Set.integer (S : Set (HeightOneSpectrum (𝓞 ℚ))) ℚ)ˣ ↦ (ξ.val : ℚ)) =
      {q : ℚ | ∃ k : ℤ, q = (p.val : ℚ) ^ k ∨ q = -(p.val : ℚ) ^ k} := by
  classical
  ext q
  let T : Set (HeightOneSpectrum (𝓞 ℚ)) := S
  let e := T.unitEquivUnitsInteger ℚ
  constructor
  · rintro ⟨ξ, rfl⟩
    let u := e.symm ξ
    change ∃ k : ℤ, ((u.val : ℚˣ) : ℚ) = (p.val : ℚ) ^ k ∨
      ((u.val : ℚˣ) : ℚ) = -(p.val : ℚ) ^ k
    let k := -WithZero.log ((place).valuation ℚ (u.val : ℚ))
    have hpow : (p.val : ℚ) ^ k ≠ 0 := zpow_ne_zero _ (by exact_mod_cast p.property.ne_zero)
    have hval (v : HeightOneSpectrum (𝓞 ℚ)) :
        v.valuation ℚ ((u.val : ℚ) / (p.val : ℚ) ^ k) = 1 := by
      rw [map_div₀, ratOnePrime_valuation]
      split_ifs with hv
      · subst v
        rw [show -k = WithZero.log ((place).valuation ℚ (u.val : ℚ)) from neg_neg _,
          WithZero.exp_log ((place).valuation ℚ |>.ne_zero_iff.mpr u.val.ne_zero)]
        exact div_self ((place).valuation ℚ |>.ne_zero_iff.mpr u.val.ne_zero)
      · rw [T.unit_valuation_eq_one ℚ u (by simpa [T] using hv), div_one]
    refine ⟨k, ?_⟩
    rcases ratOnePrime_eq_one_or_neg_one _ hval with h | h
    · exact Or.inl (by simpa using (div_eq_iff hpow).mp h)
    · exact Or.inr (by simpa using (div_eq_iff hpow).mp h)
  · rintro ⟨k, hq⟩
    have hp0 : (p.val : ℚ) ^ k ≠ 0 := zpow_ne_zero _ (by exact_mod_cast p.property.ne_zero)
    have hq0 : q ≠ 0 := hq.elim (· ▸ hp0) (· ▸ neg_ne_zero.mpr hp0)
    have hval (v : HeightOneSpectrum (𝓞 ℚ)) (hv : v ∉ T) : v.valuation ℚ q = 1 := by
      have hv' : v ≠ place := by simpa [T] using hv
      rcases hq with h | h
      · rw [h, ratOnePrime_valuation, ite_eq_right hv']
      · rw [h, Valuation.map_neg, ratOnePrime_valuation, ite_eq_right hv']
    let u : T.unit ℚ := ⟨Units.mk0 q hq0, hval⟩
    exact ⟨e u, rfl⟩

open scoped WithZero in
/-- Paper: Example 2.4.1.3, p. 75. For either sign, the finite indicator
retains a power of the prime exactly when its exponent is nonnegative. -/
theorem ratOnePrime_integral_iff (k : ℤ) (q : ℚ)
    (hq : q = (p.val : ℚ) ^ k ∨ q = -(p.val : ℚ) ^ k) :
    algebraMap ℚ ((place).adicCompletion ℚ) q ∈ (place).adicCompletionIntegers ℚ ↔ 0 ≤ k := by
  have hv : (place).valuation ℚ q = WithZero.exp (-k) := by
    rcases hq with h | h
    · rw [h, ratOnePrime_valuation, ite_eq_left rfl]
    · rw [h, Valuation.map_neg, ratOnePrime_valuation, ite_eq_left rfl]
  have he : Valued.v (algebraMap ℚ ((place).adicCompletion ℚ) q) = (place).valuation ℚ q :=
    (place).valuedAdicCompletion_eq_valuation' q
  rw [HeightOneSpectrum.mem_adicCompletionIntegers, he, hv, WithZero.exp_le_one_iff, neg_nonpos]

variable (h : D) (heven : Function.Even (⇑h)) (hone : ∀ x ∈ Icc (-1 : ℝ) 1, h x = 1)
    (hsupp : tsupport (⇑h) ⊆ Ioo (-(p.val : ℝ)) (p.val : ℝ))

include heven hone hsupp

/-- Paper: Example 2.4.1.3, p. 75. Both signs give real factor one for
exponents from zero through `m`. -/
theorem ratOnePrime_real_value {m : ℕ} (hm : 1 ≤ m) (k : ℤ) (hk : 0 ≤ k) (hkm : k ≤ m) :
    let x := (p.val : ℝ) ^ (k - (m : ℤ))
    h x = 1 ∧ h (-x) = 1 := by
  dsimp only
  have hp : 1 ≤ (p.val : ℝ) := by exact_mod_cast p.property.one_lt.le
  let x := (p.val : ℝ) ^ (k - (m : ℤ))
  have hx : 0 < x := zpow_pos (zero_lt_one.trans_le hp) _
  have hx' : x ≤ 1 := by
    simpa only [zpow_zero] using zpow_le_zpow_right₀ hp (sub_nonpos.mpr hkm)
  have hval : h x = 1 := hone x ⟨by linarith [hx.le], hx'⟩
  exact ⟨hval, (heven x).trans hval⟩

/-- Paper: Example 2.4.1.3, p. 75. For exponents at least `m + 1`, both
signed real arguments lie outside the support of the real test. -/
theorem ratOnePrime_outside_support {m : ℕ} (hm : 1 ≤ m) (k : ℤ) (hk : (m : ℤ) + 1 ≤ k) :
    let x := (p.val : ℝ) ^ (k - (m : ℤ))
    x ∉ tsupport (⇑h) ∧ -x ∉ tsupport (⇑h) := by
  dsimp only
  have hp : 1 ≤ (p.val : ℝ) := by exact_mod_cast p.property.one_lt.le
  let x := (p.val : ℝ) ^ (k - (m : ℤ))
  have hx : (p.val : ℝ) ≤ x := by
    simpa only [zpow_one] using zpow_le_zpow_right₀ hp (le_sub_iff_add_le.mpr (by omega) :
      (1 : ℤ) ≤ k - (m : ℤ))
  exact ⟨fun hx' ↦ (not_lt_of_ge hx) (hsupp hx').2,
    fun hx' ↦ (not_lt_of_ge (neg_le_neg hx)) (hsupp hx').1⟩

omit heven hone hsupp in
/-- The sign and exponent give a bijective indexing of rational units at the selected prime. -/
private theorem ratOnePrimeTheta_index :
    ∃ e : (Bool × ℤ) ≃ (Set.integer (S : Set (HeightOneSpectrum (𝓞 ℚ))) ℚ)ˣ,
      ∀ z, ((e z).val : ℚ) = if z.1 then (p.val : ℚ) ^ z.2 else -(p.val : ℚ) ^ z.2 := by
  classical
  let U := (Set.integer (S : Set (HeightOneSpectrum (𝓞 ℚ))) ℚ)ˣ
  let q (z : Bool × ℤ) : ℚ := if z.1 then (p.val : ℚ) ^ z.2 else -(p.val : ℚ) ^ z.2
  have hr (z : Bool × ℤ) : q z ∈ Set.range (fun ξ : U ↦ (ξ.val : ℚ)) := by
    rw [ratOnePrime_sUnits]
    refine ⟨z.2, ?_⟩
    cases hz : z.1 <;> simp [q, hz]
  choose f hf using hr
  refine ⟨Equiv.ofBijective f ⟨?_, ?_⟩, hf⟩
  · intro a b hab
    have hp : 1 < (p.val : ℚ) := by exact_mod_cast p.property.one_lt
    have hpow (k : ℤ) : 0 < (p.val : ℚ) ^ k := zpow_pos (zero_lt_one.trans hp) _
    have hq : q a = q b :=
      (hf a).symm.trans ((congrArg (fun ξ : U ↦ (ξ.val : ℚ)) hab).trans (hf b))
    have habs (z : Bool × ℤ) : |q z| = (p.val : ℚ) ^ z.2 := by
      cases hz : z.1 <;> simp [q, hz, abs_of_pos (hpow z.2)]
    have hk : a.2 = b.2 := (zpow_right_strictMono₀ hp).injective
      (by simpa only [habs] using congrArg abs hq)
    refine Prod.ext ?_ hk
    cases ha : a.1 <;> cases hb : b.1
    · rfl
    · simp only [q, ha, hb, Bool.false_eq_true, ite_false, ite_true] at hq
      linarith [hpow a.2, hpow b.2]
    · simp only [q, ha, hb, Bool.false_eq_true, ite_false, ite_true] at hq
      linarith [hpow a.2, hpow b.2]
    · rfl
  · intro ξ
    have hξ : (ξ.val : ℚ) ∈ Set.range (fun ξ : U ↦ (ξ.val : ℚ)) := ⟨ξ, rfl⟩
    rw [ratOnePrime_sUnits] at hξ
    obtain ⟨k, hk | hk⟩ := hξ
    · refine ⟨(true, k), Units.ext (Subtype.ext ((hf (true, k)).trans hk.symm))⟩
    · refine ⟨(false, k), Units.ext (Subtype.ext ((hf (false, k)).trans hk.symm))⟩

/-- The finite indicator discards negative exponents, and the real cutoff
keeps exactly the exponents at most `m` among those remaining. -/
private theorem ratOnePrimeTheta_term {m : ℕ} (hm : 1 ≤ m)
    (ξ : (Set.integer (S : Set (HeightOneSpectrum (𝓞 ℚ))) ℚ)ˣ) (k : ℤ)
    (hξ : (ξ.val : ℚ) = (p.val : ℚ) ^ k ∨ (ξ.val : ℚ) = -(p.val : ℚ) ^ k) :
    ratOnePrimeTensor p h (Multiplicative.ofAdd ((sUnitEmbedding ℚ S ξ * ratOnePrimeIdele p m).val)) =
      if 0 ≤ k ∧ k ≤ (m : ℤ) then 1 else 0 := by
  let a := (sUnitEmbedding ℚ S ξ * ratOnePrimeIdele p m).val
  let K : Set A := {a | ∀ v : S, a.2 v ∈ v.val.adicCompletionIntegers ℚ}
  change K.indicator (fun a ↦ h (realPart (a.1 Rat.infinitePlace))) a = _
  have hcoord (v : S) : a.2 v = algebraMap ℚ (v.val.adicCompletion ℚ) (ξ.val : ℚ) := by
    change algebraMap ℚ (v.val.adicCompletion ℚ) (ξ.val : ℚ) * (ratOnePrimeIdele p m).val.2 v = _
    rw [ratOnePrimeIdele_finite, mul_one]
  have hv (v : S) : a.2 v ∈ v.val.adicCompletionIntegers ℚ ↔ 0 ≤ k := by
    rw [hcoord]
    obtain ⟨v, hv⟩ := v
    have he : v = place := Finset.mem_singleton.mp hv
    subst v
    exact ratOnePrime_integral_iff p k _ hξ
  have hK : a ∈ K ↔ 0 ≤ k :=
    ⟨fun ha ↦ (hv ⟨place, Finset.mem_singleton_self _⟩).mp (ha _),
      fun hk v ↦ (hv v).mpr hk⟩
  by_cases hk : 0 ≤ k
  · rw [indicator_of_mem (hK.mpr hk)]
    have ha : realPart (a.1 Rat.infinitePlace) =
        (ξ.val : ℚ) * (p.val : ℝ) ^ (-(m : ℤ)) := by
      change realPart (algebraMap ℚ Rat.infinitePlace.Completion (ξ.val : ℚ) *
        (ratOnePrimeIdele p m).val.1 Rat.infinitePlace) = _
      rw [map_mul, ratOnePrimeIdele_real, eq_ratCast, map_ratCast]
    have hp : (p.val : ℝ) ≠ 0 := by exact_mod_cast p.property.ne_zero
    let x := (p.val : ℝ) ^ (k - (m : ℤ))
    have harg : realPart (a.1 Rat.infinitePlace) = x ∨ realPart (a.1 Rat.infinitePlace) = -x := by
      rw [ha]
      rcases hξ with hq | hq
      · left
        rw [hq, Rat.cast_zpow, Rat.cast_natCast, ← zpow_add₀ hp, ← sub_eq_add_neg]
      · right
        rw [hq, Rat.cast_neg, Rat.cast_zpow, Rat.cast_natCast, neg_mul,
          ← zpow_add₀ hp, ← sub_eq_add_neg]
    by_cases hkm : k ≤ (m : ℤ)
    · rw [ite_eq_left ⟨hk, hkm⟩]
      obtain ⟨hpos, hneg⟩ := ratOnePrime_real_value p h heven hone hsupp hm k hk hkm
      exact harg.elim (· ▸ hpos) (· ▸ hneg)
    · rw [ite_eq_right (fun hh ↦ hkm hh.2)]
      obtain ⟨hpos, hneg⟩ := ratOnePrime_outside_support p h heven hone hsupp hm k (by omega)
      exact image_eq_zero_of_notMem_tsupport (harg.elim (· ▸ hpos) (· ▸ hneg))
  · rw [indicator_of_notMem (mt hK.mp hk), ite_eq_right (fun hh ↦ hk hh.1)]

/-- Paper: Example 2.4.1.3, p. 75. The two signs at each exponent from zero
through `m` give the exact theta value `2 (m + 1)`. -/
theorem ratOnePrimeTheta_count {m : ℕ} (hm : 1 ≤ m) :
    sLocalAdelicTheta ℚ S (ratOnePrimeTensor p h) (ratOnePrimeIdele p m) =
      2 * ((m : ℂ) + 1) := by
  classical
  obtain ⟨e, he⟩ := ratOnePrimeTheta_index p
  let term (ξ : (Set.integer (S : Set (HeightOneSpectrum (𝓞 ℚ))) ℚ)ˣ) : ℂ :=
    ratOnePrimeTensor p h (Multiplicative.ofAdd ((sUnitEmbedding ℚ S ξ * ratOnePrimeIdele p m).val))
  rw [sLocalAdelicTheta_apply]
  change (∑' ξ, term ξ) = _
  let B : Finset (Bool × ℤ) := Finset.univ ×ˢ Finset.Icc 0 (m : ℤ)
  have hterm (z : Bool × ℤ) :
      term (e z) = if z ∈ B then 1 else 0 := by
    have hz : ((e z).val : ℚ) = (p.val : ℚ) ^ z.2 ∨ ((e z).val : ℚ) = -(p.val : ℚ) ^ z.2 := by
      rw [he]
      split_ifs <;> simp
    simpa only [B, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_Icc] using
      ratOnePrimeTheta_term p h heven hone hsupp hm (e z) z.2 hz
  calc
    _ = ∑' z, term (e z) := (e.tsum_eq term).symm
    _ = ∑' z : Bool × ℤ, if z ∈ B then (1 : ℂ) else 0 := tsum_congr hterm
    _ = ∑ z ∈ B, (1 : ℂ) := by
      rw [tsum_eq_sum (s := B) (fun z hz ↦ ite_eq_right hz)]
      exact Finset.sum_congr rfl fun z hz ↦ ite_eq_left hz
    _ = 2 * ((m : ℂ) + 1) := by
      have hcard : (Finset.Icc (0 : ℤ) (m : ℤ)).card = m + 1 := by
        rw [Int.card_Icc, sub_zero, ← Int.natCast_succ, Int.toNat_natCast]
      simp [B, Finset.card_product, hcard]

omit heven hone hsupp in
/-- The absolute logarithm of the chosen idele's norm is linear in the index. -/
private theorem ratOnePrimeIdele_abs_log {m : ℕ} (hm : 1 ≤ m) :
    |Real.log (normAt m)| = Real.log (p.val : ℝ) * (m : ℝ) := by
  have hp : 1 ≤ (p.val : ℝ) := by exact_mod_cast p.property.one_lt.le
  rw [ratOnePrimeIdele_norm p hm, Real.log_zpow, Int.cast_neg, Int.cast_natCast,
    neg_mul, abs_neg, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg m) (Real.log_nonneg hp)),
    mul_comm]

/-- Paper: Example 2.4.1.3, p. 75. The same value is affine in the absolute
logarithm of the S-idelic norm, with slope `2 / log p` and intercept two. -/
theorem ratOnePrimeTheta_log {m : ℕ} (hm : 1 ≤ m) :
    sLocalAdelicTheta ℚ S (ratOnePrimeTensor p h) (ratOnePrimeIdele p m) =
      ((2 + 2 / Real.log (p.val : ℝ) * |Real.log (normAt m)| : ℝ) : ℂ) := by
  have hp : 1 < (p.val : ℝ) := by exact_mod_cast p.property.one_lt
  rw [ratOnePrimeTheta_count p h heven hone hsupp hm, ratOnePrimeIdele_abs_log p hm,
    ← mul_assoc, div_mul_cancel₀ _ (Real.log_pos hp).ne']
  push_cast
  ring

/-- Paper: Example 2.4.1.3, p. 75. For the fixed test the first logarithmic
power is attained along this sequence tending to small norm. -/
theorem ratOnePrimeTheta_log_sharp :
    (fun m : ℕ ↦ sLocalAdelicTheta ℚ S (ratOnePrimeTensor p h) (ratOnePrimeIdele p m))
      =Θ[atTop] (fun m ↦ |Real.log (normAt m)|) := by
  let L := Real.log (p.val : ℝ)
  have hL : 0 < L := Real.log_pos (by exact_mod_cast p.property.one_lt)
  have htheta (m : ℕ) (hm : 1 ≤ m) :
      ‖sLocalAdelicTheta ℚ S (ratOnePrimeTensor p h) (ratOnePrimeIdele p m)‖ =
        2 * ((m : ℝ) + 1) := by
    rw [ratOnePrimeTheta_count p h heven hone hsupp hm, norm_mul, Complex.norm_two,
      ← Nat.cast_succ, Complex.norm_natCast, Nat.cast_succ]
  constructor
  · refine IsBigO.of_bound (4 / L) ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
    change ‖sLocalAdelicTheta ℚ S (ratOnePrimeTensor p h) (ratOnePrimeIdele p m)‖ ≤
      (4 / L) * ‖|Real.log (normAt m)|‖
    rw [htheta m hm, Real.norm_eq_abs, abs_abs, ratOnePrimeIdele_abs_log p hm]
    change 2 * ((m : ℝ) + 1) ≤ (4 / L) * (L * (m : ℝ))
    rw [← mul_assoc, div_mul_cancel₀ _ hL.ne']
    have hm' : 1 ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  · refine IsBigO.of_bound L ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
    change ‖|Real.log (normAt m)|‖ ≤
      L * ‖sLocalAdelicTheta ℚ S (ratOnePrimeTensor p h) (ratOnePrimeIdele p m)‖
    rw [htheta m hm, Real.norm_eq_abs, abs_abs, ratOnePrimeIdele_abs_log p hm]
    apply mul_le_mul_of_nonneg_left _ hL.le
    linarith [Nat.cast_nonneg (α := ℝ) m]

end RiemannMasullo
