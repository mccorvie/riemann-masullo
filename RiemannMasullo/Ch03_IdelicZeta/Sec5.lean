module

public import RiemannMasullo.Ch03_IdelicZeta.Sec4
public import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import RiemannMasullo.ForMathlib.NumberTheory.NumberField.Basic
import RiemannMasullo.ForMathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.Topology.Algebra.IsOpenUnits

/-! # The completed rational zeta function and a unit-shell test at one prime -/

@[expose] public noncomputable section

namespace RiemannMasullo

open Filter Function IsDedekindDomain MeasureTheory NumberField Set
open scoped Classical NNReal NumberField.AdeleRing Topology

set_option quotPrecheck false

local notation "V" => HeightOneSpectrum (𝓞 ℚ)
local notation "χ₀" => (1 : PontryaginDual (IdeleClassGroup (𝓞 ℚ) ℚ))
local notation "cₛ" => ideleClassNormTwist χ₀
local notation "E" => adelicStandardGaussian χ₀
local notation "Δ" => (adelicEigendistribution_normalized χ₀).choose

private theorem eq_codiscrete_of_eq_on_right {f g : ℂ → ℂ}
    (hf : Meromorphic f) (hg : Meromorphic g)
    (h : ∀ z : ℂ, 1 < z.re → f z = g z) : f =ᶠ[codiscrete ℂ] g := by
  have hnear : ∀ᶠ z in 𝓝 (2 : ℂ), 1 < z.re :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
  have he : meromorphicOrderAt (f - g) 2 = ⊤ :=
    meromorphicOrderAt_eq_top_iff.mpr
      ((hnear.filter_mono nhdsWithin_le_nhds).mono fun z hz ↦ sub_eq_zero.mpr (h z hz))
  apply eventuallyEq_codiscrete_iff_forall_eventuallyEq_nhdsNE.mpr
  intro z
  exact (meromorphicOrderAt_eq_top_iff.mp ((hf.sub hg).meromorphicOn
    |>.meromorphicOrderAt_eq_top_of_isPreconnected
      isPreconnected_univ (mem_univ (2 : ℂ)) (mem_univ z) he)).mono fun _ hw ↦ sub_eq_zero.mp hw

private theorem completedRiemannZeta_meromorphic : Meromorphic completedRiemannZeta := by
  intro z
  rw [show completedRiemannZeta = (fun s ↦ completedRiemannZeta₀ s - 1 / s - 1 / (1 - s)) from
    funext completedRiemannZeta_eq]
  exact ((differentiable_completedZeta₀.analyticAt z).meromorphicAt.sub
    (analyticAt_const.meromorphicAt.div analyticAt_id.meromorphicAt)).sub
      (analyticAt_const.meromorphicAt.div ((analyticAt_const.sub analyticAt_id).meromorphicAt))

private theorem ratDedekindZeta_eq (s : ℂ) (hs : 1 < s.re) :
    dedekindZeta ℚ s = riemannZeta s := by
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

/-- Paper: §3.5, p. 135. On the trivial norm-one component the continued global
integral of the standard rational Gaussian is the completed Riemann zeta function.
Equality as meromorphic functions is expressed on the codiscrete filter. -/
theorem ratGaussian_zFunction_eq_completedRiemannZeta :
    (fun s : ℂ ↦ globalIdelicZFunction E (cₛ s)) =ᶠ[codiscrete ℂ] completedRiemannZeta := by
  apply eq_codiscrete_of_eq_on_right
    (fun z ↦ (globalIdelicZFunction_meromorphic E χ₀ (mem_univ z)).meromorphicAt)
    completedRiemannZeta_meromorphic
  intro s hs
  change gaussianCompletedHeckeL χ₀ s = _
  have hRank : Module.finrank ℚ ℚ = 1 := Module.finrank_self ℚ
  have hR := InfinitePlace.nrRealPlaces_eq_one_of_finrank_eq_one hRank
  have hC := InfinitePlace.nrComplexPlaces_eq_zero_of_finrank_eq_one hRank
  have hn : s ≠ 0 := Complex.ne_zero_of_one_lt_re hs
  have hg : Complex.Gammaℝ s ≠ 0 := by
    simpa only [heckeGammaFactor_one, hR, hC, pow_one, pow_zero, mul_one] using
      heckeGammaFactor_ne_zero_of_re_pos χ₀ (zero_lt_one.trans hs)
  rw [gaussianCompletedHeckeL_eq_completedHeckeL_of_one_lt χ₀ s hs,
    completedHeckeL_one_eq_dedekindZeta, hR, hC]
  change Complex.Gammaℝ s ^ 1 * (Complex.Gammaℂ s / 2) ^ (0 : ℕ) * dedekindZeta ℚ s = _
  rw [pow_one, pow_zero, mul_one, ratDedekindZeta_eq s hs, riemannZeta_def_of_ne_zero hn,
    mul_div_cancel₀ _ hg]

attribute [local instance] instMeasurableSpaceUnitsAdicCompletionSec4

variable (p : Nat.Primes)

local notation "vₚ" => (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm p
local notation "μ(" w ")" => finiteLocalMultiplicativeTamagawaMeasure ℚ w
local notation "cᵥ(" w "," s ")" => finitePlaceRestriction ℚ w (cₛ s)
local notation "Eᵥ(" w ")" => finiteStandardGaussian w 1

/-- Paper: Example 3.5.0.1, p. 135. The finite factor at p is the unit indicator.
Every other finite factor is the standard Gaussian for the trivial character. -/
def ratUnitShellFiniteFactor (w : V) (x : w.adicCompletion ℚ) : ℂ :=
  if w = vₚ then
    (Units.val '' (w.adicCompletionIntegers ℚ).units).indicator (fun _ ↦ 1) x
  else Eᵥ(w) (Multiplicative.ofAdd x)

local notation "shellTensor" => (fun x : Multiplicative 𝔸[ℚ] ↦
  (∏ w : InfinitePlace ℚ, infiniteStandardGaussian w 1 (Multiplicative.ofAdd (x.toAdd.1 w))) *
    ∏ᶠ w : V, ratUnitShellFiniteFactor p w (x.toAdd.2 w))

local notation "O(" w ")" => HeightOneSpectrum.adicCompletionIntegers ℚ w
local notation "U(" w ")" => ((O(w)).units : Set (HeightOneSpectrum.adicCompletion ℚ w)ˣ)
local notation "disk(" w ")" =>
  ((O(w)) : Set (HeightOneSpectrum.adicCompletion ℚ w)).indicator (fun _ ↦ (1 : ℂ))
local notation "A∞" => (fun w : InfinitePlace ℚ ↦ infiniteStandardGaussian w 1)

private theorem rat_unitMass (v : V) : μ(v) U(v) = 1 := by
  have hd : differentIdeal ℤ (𝓞 ℚ) = 1 := by
    rw [Ideal.one_eq_top, ← Ideal.absNorm_eq_one_iff,
      NumberField.absNorm_differentIdeal ℚ (𝓞 ℚ), NumberField.discr_rat]
    rfl
  have hdvd : ¬ v.asIdeal ∣ (1 : Ideal (𝓞 ℚ)) := fun h ↦
    v.isPrime.ne_top (Ideal.isUnit_iff.mp (isUnit_iff_dvd_one.mpr h))
  rw [finiteLocalMultiplicativeTamagawaMeasure_integerUnits, hd,
    multiplicity_eq_zero_of_not_dvd hdvd]
  simp

private theorem rat_finiteTwist (v : V) (s : ℂ) (u : (v.adicCompletion ℚ)ˣ) :
    cᵥ(v, s) u = (‖u.val‖ : ℂ) ^ s := by
  let g := IdeleClassGroup.ofAdicCompletion (𝓞 ℚ) ℚ v u
  change (χ₀ g : ℂ) * (((ideleClassNorm ℚ g : ℝ≥0) : ℝ) : ℂ) ^ s = _
  dsimp only [g]
  rw [PontryaginDual.one_apply, Circle.coe_one, one_mul, ideleClassNorm_ofAdicCompletion]
  rfl

private theorem rat_finiteGaussian_apply (v : V) (x : v.adicCompletion ℚ) :
    Eᵥ(v) (Multiplicative.ofAdd x) = disk(v) x := by
  rw [normalizedFiniteGaussian_apply, rat_unitMass, ENNReal.toReal_one, Complex.ofReal_one,
    inv_one, one_mul, ite_eq_left]
  intro u _
  rfl

private theorem rat_gaussian_tensor (x : 𝔸[ℚ]) :
    E (Multiplicative.ofAdd x) =
      (∏ w, A∞ w (Multiplicative.ofAdd (x.1 w))) *
        ∏ᶠ v : V, Eᵥ(v) (Multiplicative.ofAdd (x.2 v)) := by
  rw [normalizedAdelicGaussian_apply]
  congr 1
  apply finprod_congr
  intro v
  have h : cᵥ(v, 0) = 1 := by
    apply ContinuousMonoidHom.ext
    intro u
    rw [rat_finiteTwist, Complex.cpow_zero]
    rfl
  rw [h]

private theorem ratUnitShell_set (v : V) :
    IsOpen (Units.val '' U(v)) ∧ IsCompact (Units.val '' U(v)) := by
  have ho := Valued.isOpen_valuationSubring (v.adicCompletion ℚ)
  have hc : IsCompact (O(v) : Set (v.adicCompletion ℚ)) :=
    (isCompact_iff_compactSpace (s := (O(v) : Set (v.adicCompletion ℚ)))).mpr
      (compactSpace_adicCompletionIntegers (K := ℚ) v)
  exact ⟨(IsOpenUnits.isOpenEmbedding_unitsVal (M := v.adicCompletion ℚ)).isOpenMap _
      (Submonoid.isOpen_units ho),
    (Submonoid.units_isCompact hc).image Units.continuous_val⟩

private theorem exists_ratUnitShell_localTest :
    ∃ b : SchwartzBruhat (Multiplicative ((vₚ).adicCompletion ℚ)),
      ∀ x, b (Multiplicative.ofAdd x) = ratUnitShellFiniteFactor p vₚ x := by
  apply (mem_finitePlaceSchwartz_iff ℚ vₚ _).mpr
  let K := Units.val '' U(vₚ)
  have hK : IsOpen K ∧ IsCompact K := ratUnitShell_set vₚ
  have h : ratUnitShellFiniteFactor p vₚ = K.indicator (fun _ ↦ 1) := by
    funext x
    rw [ratUnitShellFiniteFactor, ite_eq_left rfl]
  rw [h]
  refine ⟨(IsLocallyConstant.iff_eventually_eq _).mpr fun x ↦ ?_,
    HasCompactSupport.of_support_subset_isCompact hK.2 (support_indicator_subset ..)⟩
  by_cases hx : x ∈ K
  · filter_upwards [hK.1.mem_nhds hx] with y hy
    rw [indicator_of_mem hx, indicator_of_mem hy]
  · filter_upwards [hK.2.isClosed.isOpen_compl.mem_nhds hx] with y hy
    rw [indicator_of_notMem hx, indicator_of_notMem hy]

open scoped TensorProduct in
private theorem exists_ratTensor_stage (S : Finset V)
    (b : (v : V) → SchwartzBruhat (Multiplicative (v.adicCompletion ℚ))) :
    ∃ fS : SchwartzBruhat (Multiplicative (SAdeleRing ℚ S)),
      ∀ x : SAdeleRing ℚ S, fS (Multiplicative.ofAdd x) =
        (∏ w, A∞ w (Multiplicative.ofAdd (x.1 w))) *
          ∏ v : S, b v.val (Multiplicative.ofAdd (x.2 v)) := by
  let G (w : InfinitePlace ℚ) := Multiplicative w.Completion
  let (w : InfinitePlace ℚ) : T2Space (G w) := (inferInstance : T2Space w.Completion)
  let (w : InfinitePlace ℚ) : LocallyCompactSpace (G w) :=
    (inferInstance : LocallyCompactSpace w.Completion)
  let (w : InfinitePlace ℚ) : SecondCountableTopology (G w) :=
    (InfinitePlace.Completion.isometry_extensionEmbedding w).isEmbedding.secondCountableTopology
  obtain ⟨g, hg⟩ := schwartzBruhat_pi_test G A∞
  let e : Multiplicative (InfiniteAdeleRing ℚ) ≃ₜ* ((w : InfinitePlace ℚ) → G w) :=
    ContinuousMulEquiv.mk' (Homeomorph.refl _) (fun _ _ ↦ rfl)
  let : T2Space (Multiplicative (InfiniteAdeleRing ℚ)) := e.toHomeomorph.isEmbedding.t2Space
  let : LocallyCompactSpace (Multiplicative (InfiniteAdeleRing ℚ)) :=
    e.toHomeomorph.isOpenEmbedding.locallyCompactSpace
  let arch : SchwartzBruhat (Multiplicative (InfiniteAdeleRing ℚ)) :=
    ⟨g.val ∘ e, schwartzBruhat_mem_comp_equiv e g.property⟩
  obtain ⟨t, ht⟩ := sAdeleSchwartz_inductiveTensor_equiv ℚ S
  refine ⟨t (arch ⊗ₜ[ℂ] (⨂ₜ[ℂ] v : S, b v.val)), fun x ↦ ?_⟩
  rw [ht]
  exact congrArg (· * ∏ v : S, b v.val (Multiplicative.ofAdd (x.2 v)))
    (hg (e (Multiplicative.ofAdd x.1)))

private theorem ratTensor_glue (S : Finset V)
    (b : (v : V) → v.adicCompletion ℚ → ℂ)
    (hb : ∀ v ∉ S, b v = disk(v))
    (fS : SchwartzBruhat (Multiplicative (SAdeleRing ℚ S)))
    (hf : ∀ x : SAdeleRing ℚ S, fS (Multiplicative.ofAdd x) =
      (∏ w, A∞ w (Multiplicative.ofAdd (x.1 w))) * ∏ v : S, b v.val (x.2 v))
    (x : 𝔸[ℚ]) :
    sAdeleSchwartzToGlobal ℚ S fS (Multiplicative.ofAdd x) =
      (∏ w, A∞ w (Multiplicative.ofAdd (x.1 w))) * ∏ᶠ v, b v (x.2 v) := by
  rw [sAdeleSchwartzToGlobal_apply]
  by_cases hx : ∀ v : V, v ∉ S → x.2 v ∈ O(v)
  · rw [ite_eq_left hx, hf, finprod_eq_prod_of_mulSupport_subset (s := S) _
      (mulSupport_subset_iff'.mpr fun v hv ↦ by rw [hb v hv, indicator_of_mem (hx v hv)]),
      Finset.prod_subtype S (fun _ ↦ Iff.rfl)]
    rfl
  · push Not at hx
    obtain ⟨v, hv, hx⟩ := hx
    have hz : b v (x.2 v) = 0 := by rw [hb v hv, indicator_of_notMem hx]
    have hs : HasFiniteMulSupport (fun v : V ↦ b v (x.2 v)) := by
      apply eventually_cofinite.mp
      filter_upwards [S.eventually_cofinite_notMem, x.2.property] with w hw hxw
      rw [hb w hw]
      exact indicator_of_mem (show x.2 w ∈ (O(w) : Set _) from hxw) _
    rw [ite_eq_right (fun h ↦ hx (h v hv)), finprod_eq_zero (fun w ↦ b w (x.2 w)) v hz hs, mul_zero]

private theorem exists_ratUnitShell_stage :
    ∃ (b : (v : V) → SchwartzBruhat (Multiplicative (v.adicCompletion ℚ)))
      (fS : SchwartzBruhat (Multiplicative (SAdeleRing ℚ ({vₚ} : Finset V)))),
      (∀ v x, b v (Multiplicative.ofAdd x) = ratUnitShellFiniteFactor p v x) ∧
      (∀ x : SAdeleRing ℚ ({vₚ} : Finset V), fS (Multiplicative.ofAdd x) =
        (∏ w, A∞ w (Multiplicative.ofAdd (x.1 w))) * ∏ v : ({vₚ} : Finset V),
          b v.val (Multiplicative.ofAdd (x.2 v))) := by
  obtain ⟨g, hg⟩ := exists_ratUnitShell_localTest p
  let b := Function.update (fun v : V ↦ Eᵥ(v)) vₚ g
  obtain ⟨fS, hfS⟩ := exists_ratTensor_stage {vₚ} b
  refine ⟨b, fS, fun v x ↦ ?_, hfS⟩
  dsimp only [b]
  by_cases hv : v = vₚ
  · subst v
    rw [Function.update_self]
    exact hg x
  · rw [Function.update_of_ne hv, ratUnitShellFiniteFactor, ite_eq_right hv]

private theorem ratUnitShellFiniteFactor_away_apply (v : V) (hv : v ≠ vₚ) :
    ratUnitShellFiniteFactor p v = disk(v) := by
  funext x
  rw [ratUnitShellFiniteFactor, ite_eq_right hv, rat_finiteGaussian_apply]

/-- Paper: Example 3.5.0.1, p. 135. Replacing the one finite factor of the standard
Gaussian by the unit indicator gives an adelic Schwartz–Bruhat function. -/
theorem ratUnitShellTest_mem :
    shellTensor ∈ schwartzBruhatSubmodule (Multiplicative 𝔸[ℚ]) := by
  obtain ⟨b, fS, hb, hfS⟩ := exists_ratUnitShell_stage p
  have h := ratTensor_glue {vₚ} (ratUnitShellFiniteFactor p)
    (fun v hv ↦ ratUnitShellFiniteFactor_away_apply p v (Finset.notMem_singleton.mp hv)) fS
    (fun x ↦ by simpa only [hb] using hfS x)
  have he : shellTensor = (sAdeleSchwartzToGlobal ℚ {vₚ} fS).val :=
    funext fun x ↦ (h x.toAdd).symm
  rw [he]
  exact (sAdeleSchwartzToGlobal ℚ {vₚ} fS).property

/-- Paper: Example 3.5.0.1, p. 135. The adelic test is the tensor of the real Gaussian
and the finite factors with the unit indicator at p. -/
def ratUnitShellTest : SchwartzBruhat (Multiplicative 𝔸[ℚ]) :=
  ⟨shellTensor, ratUnitShellTest_mem p⟩

/-- Paper: Example 3.5.0.1, p. 135. The modified test is the standard Gaussian
restricted to adeles with a p-adic unit in the p-coordinate. -/
theorem ratUnitShellTest_apply (x : 𝔸[ℚ]) :
    ratUnitShellTest p (Multiplicative.ofAdd x) =
      if x.2 vₚ ∈ Units.val '' ((vₚ).adicCompletionIntegers ℚ).units then
        E (Multiplicative.ofAdd x) else 0 := by
  let b (v : V) := ratUnitShellFiniteFactor p v (x.2 v)
  change (∏ w, A∞ w (Multiplicative.ofAdd (x.1 w))) * (∏ᶠ v, b v) = _
  by_cases hx : x.2 vₚ ∈ Units.val '' U(vₚ)
  · rw [ite_eq_left hx, rat_gaussian_tensor]
    congr 1
    apply finprod_congr
    intro v
    dsimp only [b]
    by_cases hv : v = vₚ
    · subst v
      have hi : x.2 vₚ ∈ (O(vₚ) : Set _) := by
        obtain ⟨u, hu, he⟩ := hx
        exact he ▸ hu.1
      rw [ratUnitShellFiniteFactor, ite_eq_left rfl, indicator_of_mem hx,
        rat_finiteGaussian_apply, indicator_of_mem hi]
    · rw [ratUnitShellFiniteFactor, ite_eq_right hv]
  · have hs : b.HasFiniteMulSupport := by
      apply eventually_cofinite.mp
      filter_upwards [({vₚ} : Finset V).eventually_cofinite_notMem, x.2.property] with v hv hi
      dsimp only [b]
      rw [ratUnitShellFiniteFactor_away_apply p v (Finset.notMem_singleton.mp hv)]
      exact indicator_of_mem (show x.2 v ∈ (O(v) : Set _) from hi) _
    have hz : b vₚ = 0 := by
      dsimp only [b]
      rw [ratUnitShellFiniteFactor, ite_eq_left rfl, indicator_of_notMem hx]
    rw [ite_eq_right hx, finprod_eq_zero b vₚ hz hs, mul_zero]

private theorem rat_prime_span (v : V) :
    Ideal.span {((Rat.HeightOneSpectrum.primesEquiv v).val : 𝓞 ℚ)} = v.asIdeal := by
  let e := Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)
  apply (Ideal.relIsoOfBijective e.toRingHom e.bijective).symm.injective
  change Ideal.map e.toRingHom _ = Ideal.map e.toRingHom _
  rw [Ideal.map_span, Set.image_singleton, map_natCast]
  exact Rat.HeightOneSpectrum.span_natGenerator v

private theorem rat_prime_absNorm : (vₚ).asIdeal.absNorm = p.val := by
  rw [← rat_prime_span vₚ, Equiv.apply_symm_apply, RatRingOfIntegers.absNorm_span_natCast]

open scoped WithZero in
private theorem rat_prime_isUniformizer :
    (Valued.v : Valuation ((vₚ).adicCompletion ℚ) ℤᵐ⁰).IsUniformizer
      (p.val : (vₚ).adicCompletion ℚ) := by
  have hspan : (vₚ).asIdeal = Ideal.span {(p.val : 𝓞 ℚ)} := by
    simpa only [Equiv.apply_symm_apply] using (rat_prime_span vₚ).symm
  have hval := (vₚ).valuedAdicCompletion_eq_valuation (K := ℚ) (p.val : 𝓞 ℚ)
  rw [HeightOneSpectrum.valuation_of_algebraMap] at hval
  change Valued.v (p.val : (vₚ).adicCompletion ℚ) = _
  rw [congrArg Units.val (Valuation.IsRankOneDiscrete.generator_eq_exp_neg_one_of_surjective
    ((vₚ).valuedAdicCompletion_surjective ℚ))]
  simpa only [Units.val_mk0, map_natCast] using hval.trans
    ((vₚ).intValuation_singleton (Nat.cast_ne_zero.mpr p.prop.ne_zero) hspan)

private theorem rat_prime_norm :
    ‖(p.val : (vₚ).adicCompletion ℚ)‖ = (p.val : ℝ)⁻¹ := by
  rw [norm_uniformizer_adicCompletion _ _ (rat_prime_isUniformizer p), rat_prime_absNorm]

private theorem rat_integerUnits_iff (v : V) (u : (v.adicCompletion ℚ)ˣ) :
    u ∈ U(v) ↔ ‖u.val‖ = 1 :=
  HeightOneSpectrum.adicCompletionIntegers.mem_units_iff_valued_eq_one.trans
    Valued.toNormedField.norm_eq_one_iff.symm

private theorem rat_eulerPower_nat (s : ℂ) (j : ℕ) :
    ((p.val : ℂ) ^ (-s)) ^ j = (p.val : ℂ) ^ (-(j : ℂ) * s) := by
  simpa only [mul_neg, neg_mul] using (Complex.cpow_nat_mul (p.val : ℂ) j (-s)).symm

private theorem rat_finiteTwist_uniformizer (s : ℂ) (π : ((vₚ).adicCompletion ℚ)ˣ)
    (hπ : π.val = (p.val : (vₚ).adicCompletion ℚ)) :
    cᵥ(vₚ, s) π = (p.val : ℂ) ^ (-s) := by
  rw [rat_finiteTwist, hπ, rat_prime_norm, Complex.ofReal_inv,
    Complex.inv_cpow_ofReal_nonneg (Nat.cast_nonneg _) s, Complex.cpow_neg, Complex.ofReal_natCast]

private theorem rat_gaussian_local_integrable (v : V) (s : ℂ) (hs : 0 < s.re) :
    Integrable (fun u : (v.adicCompletion ℚ)ˣ ↦ Eᵥ(v) (Multiplicative.ofAdd u.val) *
      cᵥ(v, s) u) (μ(v)) := by
  refine (finiteLocalIdelicZetaIntegral_integrable v (Eᵥ(v)) 1 hs).congr ?_
  filter_upwards with u
  rw [rat_finiteTwist]
  change _ * ((1 : ℂ) * (‖u.val‖ : ℂ) ^ s) = _
  rw [one_mul]

/-- Paper: Example 3.5.0.1, p. 135. The integral of the Gaussian factor at p is
the sum of p⁻ʲˢ over the nonnegative valuation shells on Re s > 1. -/
theorem ratGaussian_primeIntegral_hasSum (s : ℂ) (hs : 1 < s.re) :
    HasSum (fun j : ℕ ↦ (p.val : ℂ) ^ (-(j : ℂ) * s))
      (localIdelicZetaIntegral μ(vₚ) (fun x ↦ Eᵥ(vₚ) (Multiplicative.ofAdd x)) cᵥ(vₚ, s)) := by
  let K := (vₚ).adicCompletion ℚ
  let : BorelSpace Kˣ := ⟨rfl⟩
  let μ : Measure Kˣ := μ(vₚ)
  let : μ.IsHaarMeasure := finiteLocalMultiplicativeTamagawaMeasure_isHaarMeasure vₚ
  let π : Kˣ := Units.mk0 (p.val : K) (rat_prime_isUniformizer p).ne_zero
  have hπ : ‖π.val‖ = ((vₚ).asIdeal.absNorm : ℝ)⁻¹ := by
    rw [rat_prime_absNorm]
    exact rat_prime_norm p
  have hπ₀ : 0 < ‖π.val‖ := norm_pos_iff.mpr π.ne_zero
  have hπ₁ : ‖π.val‖ < 1 := by
    rw [hπ, rat_prime_absNorm]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast p.prop.one_lt)
  let W (j : ℕ) : Set Kˣ := (fun u : Kˣ ↦ π ^ j * u) '' U(vₚ)
  have hW (j : ℕ) : MeasurableSet (W j) :=
    ((Homeomorph.mulLeft (π ^ j)).isOpenMap _
      (Submonoid.isOpen_units (Valued.isOpen_valuationSubring K))).measurableSet
  have hmass (j : ℕ) : μ (W j) = 1 := (measure_smul μ (π ^ j) U(vₚ)).trans
    (rat_unitMass vₚ)
  have hnorm (j : ℤ) (u : Kˣ) (hu : u ∈ U(vₚ)) :
      ‖(π ^ j * u).val‖ = ‖π.val‖ ^ j := by
    rw [Units.val_mul, norm_mul, Units.val_zpow_eq_zpow_val, norm_zpow,
      (rat_integerUnits_iff vₚ u).mp hu, mul_one]
  have hmem {j : ℕ} {u : Kˣ} (hu : u ∈ W j) : ‖u.val‖ = ‖π.val‖ ^ j := by
    obtain ⟨t, ht, rfl⟩ := hu
    simpa only [zpow_natCast] using hnorm (j : ℤ) t ht
  have hdis : Pairwise (Disjoint on W) := by
    intro i j hij
    exact disjoint_left.mpr fun u hi hj ↦ hij
      (pow_right_injective₀ hπ₀ hπ₁.ne ((hmem hi).symm.trans (hmem hj)))
  have hcover : (⋃ j, W j) = {u : Kˣ | u.val ∈ O(vₚ)} := by
    ext u
    constructor
    · intro hu
      obtain ⟨j, hj⟩ := mem_iUnion.mp hu
      exact Valued.toNormedField.norm_le_one_iff.mp
        ((hmem hj).trans_le (pow_le_one₀ hπ₀.le hπ₁.le))
    · intro hu
      obtain ⟨e, heπ, heU⟩ := finitePlace_unitDecomposition vₚ π hπ
      let j := (e u).1.toAdd
      let t := Units.map (O(vₚ)).subtype.toMonoidHom (e u).2
      have ht : t ∈ U(vₚ) := ⟨(e u).2.val.property, (e u).2.inv.property⟩
      have hu' : u = π ^ j * t := by
        apply e.injective
        rw [map_mul, map_zpow, heπ, heU]
        refine Prod.ext ?_ (by simp)
        change (e u).1.toAdd = j * 1 + 0
        simp [j]
      have hn : ‖u.val‖ ≤ 1 := Valued.toNormedField.norm_le_one_iff.mpr
        ((HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).mp hu)
      rw [hu', hnorm _ _ ht] at hn
      have hj := (zpow_le_one_iff_right_of_lt_one₀ hπ₀ hπ₁).mp hn
      lift j to ℕ using hj with n
      exact mem_iUnion.mpr ⟨n, t, ht, by simpa only [zpow_natCast] using hu'.symm⟩
  let f (u : Kˣ) := Eᵥ(vₚ) (Multiplicative.ofAdd u.val) * cᵥ(vₚ, s) u
  have hint : Integrable f μ :=
    rat_gaussian_local_integrable vₚ s (zero_lt_one.trans hs)
  have hval (j : ℕ) : ∫ u in W j, f u ∂μ = (p.val : ℂ) ^ (-(j : ℂ) * s) := by
    have he (u : Kˣ) (hu : u ∈ W j) : f u = (p.val : ℂ) ^ (-(j : ℂ) * s) := by
      have hin : u.val ∈ (O(vₚ) : Set K) := by
        exact Valued.toNormedField.norm_le_one_iff.mp
          ((hmem hu).trans_le (pow_le_one₀ hπ₀.le hπ₁.le))
      dsimp only [f]
      rw [rat_finiteGaussian_apply, indicator_of_mem hin, one_mul]
      obtain ⟨t, ht, rfl⟩ := hu
      rw [map_mul, map_pow, rat_finiteTwist vₚ s t, (rat_integerUnits_iff vₚ t).mp ht,
        Complex.ofReal_one, Complex.one_cpow, mul_one, rat_finiteTwist_uniformizer p s π rfl,
        rat_eulerPower_nat]
    rw [setIntegral_congr_fun (hW j) he, setIntegral_const, measureReal_def, hmass j,
      ENNReal.toReal_one, one_smul]
  have hsum : HasSum (fun j ↦ ∫ u in W j, f u ∂μ) (∫ u in ⋃ j, W j, f u ∂μ) :=
    hasSum_integral_iUnion hW hdis hint.integrableOn
  simp_rw [hval] at hsum
  convert hsum using 1
  rw [hcover, ← integral_indicator]
  · apply integral_congr_ae
    filter_upwards with u
    by_cases hu : u.val ∈ (O(vₚ) : Set K)
    · exact (indicator_of_mem (show u ∈ {u : Kˣ | u.val ∈ O(vₚ)} from hu) f).symm
    · rw [indicator_of_notMem (show u ∉ {u : Kˣ | u.val ∈ O(vₚ)} from hu)]
      change f u = _
      dsimp only [f]
      rw [rat_finiteGaussian_apply, indicator_of_notMem hu, zero_mul]
  · rw [← hcover]
    exact MeasurableSet.iUnion hW

private theorem rat_eulerPower_norm_lt_one (s : ℂ) (hs : 0 < s.re) :
    ‖(p.val : ℂ) ^ (-s)‖ < 1 := by
  have hp : 1 < (p.val : ℝ) := by exact_mod_cast p.prop.one_lt
  rw [← Complex.ofReal_natCast,
    Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans hp), Complex.neg_re]
  exact Real.rpow_lt_one_of_one_lt_of_neg hp (neg_neg_of_pos hs)

/-- Paper: Example 3.5.0.1, p. 135. The geometric series for the integral of the
Gaussian factor at p sums to (1 − p⁻ˢ)⁻¹ on Re s > 1. -/
theorem ratGaussian_primeIntegral (s : ℂ) (hs : 1 < s.re) :
    localIdelicZetaIntegral μ(vₚ) (fun x ↦ Eᵥ(vₚ) (Multiplicative.ofAdd x)) cᵥ(vₚ, s) =
      (1 - (p.val : ℂ) ^ (-s))⁻¹ := by
  refine (ratGaussian_primeIntegral_hasSum p s hs).unique ?_
  simpa only [rat_eulerPower_nat] using
    hasSum_geometric_of_norm_lt_one (rat_eulerPower_norm_lt_one p s (zero_lt_one.trans hs))

private theorem rat_shell_iff (v : V) (x : v.adicCompletion ℚ) :
    x ∈ Units.val '' U(v) ↔ ‖x‖ = 1 := by
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact (rat_integerUnits_iff v u).mp hu
  · intro h
    have hx : x ≠ 0 := by rw [← norm_ne_zero_iff, h]; exact one_ne_zero
    exact ⟨Units.mk0 x hx, (rat_integerUnits_iff v _).mpr h, rfl⟩

/-- Paper: Example 3.5.0.1, p. 135. Among all the shells pʲℤₚˣ only the shell j = 0
contributes to the modified factor. -/
theorem ratUnitShellFiniteFactor_on_shell (j : ℤ) (u : ((vₚ).adicCompletionIntegers ℚ)ˣ) :
    ratUnitShellFiniteFactor p vₚ
      ((p.val : (vₚ).adicCompletion ℚ) ^ j * (u.val : (vₚ).adicCompletion ℚ)) =
        if j = 0 then 1 else 0 := by
  let u' := Units.map (O(vₚ)).subtype.toMonoidHom u
  have hu' : u' ∈ U(vₚ) := ⟨u.val.property, u.inv.property⟩
  have hp : 1 < (p.val : ℝ) := by exact_mod_cast p.prop.one_lt
  have hpow : (p.val : ℝ)⁻¹ ^ j = 1 ↔ j = 0 := by
    rw [← zpow_zero ((p.val : ℝ)⁻¹)]
    exact (zpow_right_injective₀ (inv_pos.mpr (zero_lt_one.trans hp))
      (inv_lt_one_of_one_lt₀ hp).ne).eq_iff
  have hmem : (p.val : (vₚ).adicCompletion ℚ) ^ j * (u.val : (vₚ).adicCompletion ℚ) ∈
      Units.val '' U(vₚ) ↔ j = 0 := by
    rw [rat_shell_iff, norm_mul, norm_zpow, rat_prime_norm,
      show ‖(u.val : (vₚ).adicCompletion ℚ)‖ = 1 from (rat_integerUnits_iff vₚ u').mp hu',
      mul_one, hpow]
  rw [ratUnitShellFiniteFactor, ite_eq_left rfl, indicator_apply]
  simp only [hmem]

/-- Paper: Example 3.5.0.1, p. 135. The integral of the replacement factor at p is
one on the half-plane Re s > 1. -/
theorem ratUnitShell_primeIntegral (s : ℂ) (hs : 1 < s.re) :
    localIdelicZetaIntegral μ(vₚ) (ratUnitShellFiniteFactor p vₚ) cᵥ(vₚ, s) = 1 := by
  have hf : ratUnitShellFiniteFactor p vₚ = (Units.val '' U(vₚ)).indicator (fun _ ↦ 1) := by
    funext x
    rw [ratUnitShellFiniteFactor, ite_eq_left rfl]
  let : BorelSpace ((vₚ).adicCompletion ℚ)ˣ := ⟨rfl⟩
  have ho : IsOpen U(vₚ) :=
    Submonoid.isOpen_units (Valued.isOpen_valuationSubring ((vₚ).adicCompletion ℚ))
  have hfin : μ(vₚ) U(vₚ) ≠ ⊤ := (rat_unitMass vₚ).trans_ne ENNReal.one_ne_top
  rw [hf, localIdelicZetaIntegral_indicator _ _ _ ho.measurableSet hfin, rat_unitMass,
    ENNReal.toReal_one, Complex.ofReal_one]
  intro u hu
  rw [rat_finiteTwist, (rat_integerUnits_iff vₚ u).mp hu, Complex.ofReal_one, Complex.one_cpow]

/-- Paper: Example 3.5.0.1, p. 135. At every other finite place the local integral
equals the integral of the Gaussian factor on the same half-plane. -/
theorem ratUnitShell_primeIntegral_away (w : V) (hw : w ≠ vₚ) (s : ℂ) (hs : 1 < s.re) :
    localIdelicZetaIntegral μ(w) (ratUnitShellFiniteFactor p w) cᵥ(w, s) =
      localIdelicZetaIntegral μ(w) (fun x ↦ Eᵥ(w) (Multiplicative.ofAdd x)) cᵥ(w, s) := by
  congr 1
  funext x
  rw [ratUnitShellFiniteFactor, ite_eq_right hw]

private theorem rat_twist_mem_rightHalf (s : ℂ) (hs : 1 < s.re) :
    1 < quasiCharacterAbscissa (ideleClassNorm ℚ) (isProperMap_ideleClassNorm ℚ)
      (ideleClassNorm_ne_one (F := ℚ)) (cₛ s) := by
  rwa [quasiCharacterAbscissa_ideleClassNormTwist]

private theorem rat_finiteTwist_unit (v : V) (s : ℂ) (u : (v.adicCompletion ℚ)ˣ)
    (hu : u ∈ U(v)) : cᵥ(v, s) u = 1 := by
  rw [rat_finiteTwist, (rat_integerUnits_iff v u).mp hu, Complex.ofReal_one, Complex.one_cpow]

private theorem rat_twist_unramifiedOutside (S : Finset V) (s : ℂ) :
    cₛ s ∈ unramifiedOutside ℚ S := by
  apply (mem_unramifiedOutside_iff ℚ S (cₛ s)).mpr
  intro v _ u
  exact rat_finiteTwist_unit v s _ ⟨u.val.property, u.inv.property⟩

private theorem rat_sIdeleRestriction_eq_normTwist (S : Finset V) (s : ℂ) :
    sIdeleRestriction ℚ S ⟨cₛ s, rat_twist_unramifiedOutside S s⟩ =
      quasiCharacterNormTwist (sIdeleQuotientNorm ℚ S)
        (isProperMap_sIdeleQuotientNorm ℚ S).continuous 1 s := by
  apply ContinuousMonoidHom.ext
  intro x
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  rw [sIdeleRestriction_mk]
  change (1 : ℂ) * (((ideleNorm ℚ (sIdeleInsertion ℚ S g) : ℝ≥0) : ℝ) : ℂ) ^ s =
    (1 : ℂ) * (((sIdeleQuotientNorm ℚ S (QuotientGroup.mk g) : ℝ≥0) : ℝ) : ℂ) ^ s
  rw [ideleNorm_sIdeleInsertion, sIdeleQuotientNorm_mk]

private theorem rat_sLocalFiniteRestriction (S : Finset V) (v : S) (s : ℂ) :
    sLocalFiniteRestriction v
      (sIdeleRestriction ℚ S ⟨cₛ s, rat_twist_unramifiedOutside S s⟩) = cᵥ(v.val, s) := by
  apply ContinuousMonoidHom.ext
  intro u
  let e := ContinuousMulEquiv.prodUnits (InfiniteAdeleRing ℚ)
    ((v : S) → v.val.adicCompletion ℚ)
  let eFin := ContinuousMulEquiv.piUnits (M := fun v : S ↦ v.val.adicCompletion ℚ)
  let : DecidableEq S := Classical.decEq _
  let oneCoordinate : (w : S) → (w.val.adicCompletion ℚ)ˣ := Pi.mulSingle v u
  let g : (SAdeleRing ℚ S)ˣ := e.symm (1, eFin.symm oneCoordinate)
  unfold sLocalFiniteRestriction
  change sIdeleRestriction ℚ S ⟨cₛ s, rat_twist_unramifiedOutside S s⟩ (QuotientGroup.mk g) = _
  rw [sIdeleRestriction_mk]
  change cₛ s (QuotientGroup.mk (sIdeleInsertion ℚ S g)) =
    cₛ s (QuotientGroup.mk (IdeleGroup.ofAdicCompletion (𝓞 ℚ) ℚ v.val u))
  have he : sIdeleInsertion ℚ S g = IdeleGroup.ofAdicCompletion (𝓞 ℚ) ℚ v.val u := by
    apply Units.ext
    obtain ⟨hArch, hS, hout⟩ := sIdeleInsertion_apply ℚ S g
    apply Prod.ext
    · exact hArch
    · apply Subtype.ext
      funext w
      change (sIdeleInsertion ℚ S g).val.2 w = (FiniteAdeleRing.ofAdicCompletion ℚ v.val u.val) w
      by_cases hv : w = v.val
      · subst w
        rw [hS v]
        change (oneCoordinate v).val = _
        rw [show oneCoordinate v = u from Pi.mulSingle_eq_same _ _]
        exact (RestrictedProduct.mulSingle_eq_same _ _ _).symm
      · by_cases hw : w ∈ S
        · rw [hS ⟨w, hw⟩]
          change (oneCoordinate ⟨w, hw⟩).val = _
          rw [show oneCoordinate ⟨w, hw⟩ = 1 from
            Pi.mulSingle_eq_of_ne (fun h ↦ hv (congrArg Subtype.val h)) _]
          exact (RestrictedProduct.mulSingle_eq_of_ne _ _ hv).symm
        · rw [hout w hw]
          exact (RestrictedProduct.mulSingle_eq_of_ne _ _ hv).symm
  rw [he]

/-- Paper: Example 3.5.0.1, p. 135. On Re s > 1 the global integral of the modified
test is (1 − p⁻ˢ) times the completed L-function. -/
theorem ratUnitShellTest_zetaIntegral (s : ℂ) (hs : 1 < s.re) :
    globalIdelicZetaIntegral (ratUnitShellTest p) (cₛ s) =
      (1 - (p.val : ℂ) ^ (-s)) * gaussianCompletedHeckeL χ₀ s := by
  let S : Finset V := {vₚ}
  let v : S := ⟨vₚ, Finset.mem_singleton_self _⟩
  let c := sIdeleRestriction ℚ S ⟨cₛ s, rat_twist_unramifiedOutside S s⟩
  let ι := (⟨Circle.coeHom, continuous_subtype_val⟩ : Circle →ₜ* ℂ)
  have hc : ∃ (χ : PontryaginDual (SIdeleQuotient ℚ S)) (z : ℂ), 0 < z.re ∧
      c = quasiCharacterNormTwist (sIdeleQuotientNorm ℚ S)
        (isProperMap_sIdeleQuotientNorm ℚ S).continuous (ι.comp χ) z := by
    refine ⟨1, s, zero_lt_one.trans hs, ?_⟩
    exact rat_sIdeleRestriction_eq_normTwist S s
  obtain ⟨b, fS, hb, hfS⟩ := exists_ratUnitShell_stage p
  obtain ⟨gS, hgS⟩ := exists_ratTensor_stage S (fun w ↦ Eᵥ(w))
  have hf : sAdeleSchwartzToGlobal ℚ S fS = ratUnitShellTest p := by
    apply Subtype.ext
    funext x
    change sAdeleSchwartzToGlobal ℚ S fS (Multiplicative.ofAdd x.toAdd) = _
    exact ratTensor_glue S (ratUnitShellFiniteFactor p)
      (fun w hw ↦ ratUnitShellFiniteFactor_away_apply p w (Finset.notMem_singleton.mp hw))
      fS (fun y ↦ by simpa only [hb] using hfS y) x.toAdd
  have hg : sAdeleSchwartzToGlobal ℚ S gS = E := by
    apply Subtype.ext
    funext x
    change sAdeleSchwartzToGlobal ℚ S gS (Multiplicative.ofAdd x.toAdd) =
      E (Multiplicative.ofAdd x.toAdd)
    rw [rat_gaussian_tensor]
    exact ratTensor_glue S (fun w y ↦ Eᵥ(w) (Multiplicative.ofAdd y))
      (fun w _ ↦ funext (rat_finiteGaussian_apply w)) gS hgS x.toAdd
  have hL := sLocalIdelicZetaIntegral_pureTensor c hc fS A∞ (fun w : S ↦ b w.val) hfS
  have hG := sLocalIdelicZetaIntegral_pureTensor c hc gS A∞ (fun w : S ↦ Eᵥ(w.val)) hgS
  have hfactors (H : S → ℂ) : (∏ w : S, H w) = H v := by
    refine Finset.prod_eq_single_of_mem v (Finset.mem_univ _) fun w _ hw ↦ ?_
    exact (hw (Subtype.ext (Finset.mem_singleton.mp w.property))).elim
  rw [hfactors, rat_sLocalFiniteRestriction S v s] at hL hG
  simp only [hb] at hL
  change _ = _ * localIdelicZetaIntegral μ(vₚ) (ratUnitShellFiniteFactor p vₚ) cᵥ(vₚ, s) at hL
  change _ = _ * localIdelicZetaIntegral μ(vₚ)
    (fun x ↦ Eᵥ(vₚ) (Multiplicative.ofAdd x)) cᵥ(vₚ, s) at hG
  rw [ratUnitShell_primeIntegral p s hs, mul_one] at hL
  rw [ratGaussian_primeIntegral p s hs] at hG
  rw [← hf, gaussianCompletedHeckeL_eq_integral χ₀ s hs, ← hg,
    weilIdentity_unramifiedOutside S fS χ₀ s hs (rat_twist_unramifiedOutside S s),
    weilIdentity_unramifiedOutside S gS χ₀ s hs (rat_twist_unramifiedOutside S s)]
  change _ * sLocalIdelicZetaIntegral fS c * _ =
    _ * (_ * sLocalIdelicZetaIntegral gS c * _)
  rw [hL, hG]
  have hne : 1 - (p.val : ℂ) ^ (-s) ≠ 0 := by
    intro h
    exact (rat_eulerPower_norm_lt_one p s (zero_lt_one.trans hs)).ne
      (by rw [← sub_eq_zero.mp h, norm_one])
  rw [← mul_assoc (1 - (p.val : ℂ) ^ (-s)), mul_left_comm (1 - (p.val : ℂ) ^ (-s)),
    mul_left_comm (1 - (p.val : ℂ) ^ (-s)), mul_inv_cancel₀ hne, mul_one]

private theorem rat_eulerMultiplier_analytic (s : ℂ) :
    AnalyticAt ℂ (fun z : ℂ ↦ 1 - (p.val : ℂ) ^ (-z)) s := by
  have hp : (p.val : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr p.prop.ne_zero
  have hpow : Differentiable ℂ (fun z : ℂ ↦ (p.val : ℂ) ^ (-z)) :=
    differentiable_id.neg.const_cpow (Or.inl hp)
  exact analyticAt_const.sub (hpow.analyticAt s)

/-- Paper: Example 3.5.0.1, p. 135. The identity for the global integral extends
as an equality of meromorphic functions on the complex plane. -/
theorem ratUnitShellTest_zFunction :
    (fun s : ℂ ↦ globalIdelicZFunction (ratUnitShellTest p) (cₛ s)) =ᶠ[codiscrete ℂ]
      fun s ↦ (1 - (p.val : ℂ) ^ (-s)) * gaussianCompletedHeckeL χ₀ s := by
  have hG : Meromorphic (gaussianCompletedHeckeL χ₀) := fun s ↦
    (globalIdelicZFunction_meromorphic E χ₀ (mem_univ s)).meromorphicAt
  apply eq_codiscrete_of_eq_on_right
    (fun s ↦ (globalIdelicZFunction_meromorphic (ratUnitShellTest p) χ₀ (mem_univ s)).meromorphicAt)
    (fun s ↦ (rat_eulerMultiplier_analytic p s).meromorphicAt.mul (hG s))
  intro s hs
  rw [globalIdelicZFunction_eq_integral _ (rat_twist_mem_rightHalf s hs)]
  exact ratUnitShellTest_zetaIntegral p s hs

/-- Paper: Example 3.5.0.1, p. 135. The normalized eigendistribution pairs with
the modified test to give 1 − p⁻ˢ at every s. -/
theorem ratUnitShellTest_pairing (s : ℂ) :
    Δ s (ratUnitShellTest p) = 1 - (p.val : ℂ) ^ (-s) := by
  have hA := analytic_eval_normalized (adelicEigendistribution_normalized χ₀).choose_spec.1
    (ratUnitShellTest p)
  have hB : AnalyticOnNhd ℂ (fun z : ℂ ↦ 1 - (p.val : ℂ) ^ (-z)) univ :=
    fun z _ ↦ rat_eulerMultiplier_analytic p z
  have hnear : ∀ᶠ z : ℂ in 𝓝 (2 : ℂ), 1 < z.re :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
  apply congrFun (hA.eq_of_frequently_eq hB (z₀ := 2) ?_) s
  refine ((hnear.filter_mono nhdsWithin_le_nhds).mono fun z hz ↦ ?_).frequently
  have h := (globalIntegral_normalized_ratio χ₀ hz (ratUnitShellTest p)).symm.trans
    (ratUnitShellTest_zetaIntegral p z hz)
  rw [mul_comm (1 - (p.val : ℂ) ^ (-z))] at h
  exact mul_left_cancel₀ (normalizedGaussian_ne_zero χ₀ z hz) h

/-- Paper: Example 3.5.0.1, p. 135. The pairing with the modified test vanishes at zero. -/
theorem ratUnitShellTest_pairing_zero : Δ 0 (ratUnitShellTest p) = 0 := by
  rw [ratUnitShellTest_pairing, neg_zero, Complex.cpow_zero, sub_self]

/-- Paper: Example 3.5.0.1, p. 135. Cancellation of the simple pole gives a
holomorphic continued Z-function at zero for the modified test. -/
theorem ratUnitShellTest_zFunction_analyticAt_zero :
    AnalyticAt ℂ (fun s ↦ globalIdelicZFunction (ratUnitShellTest p) (cₛ s)) 0 := by
  have hZ := globalIdelicZFunction_meromorphic (ratUnitShellTest p) χ₀ (mem_univ (0 : ℂ))
  have hG := (globalIdelicZFunction_meromorphic E χ₀ (mem_univ (0 : ℂ))).meromorphicAt
  have hGord := (globalIdelicZFunction_poles E χ₀).2 0
  have hnear := eventuallyEq_codiscrete_iff_forall_eventuallyEq_nhdsNE.mp
    (ratUnitShellTest_zFunction p) 0
  have hA := rat_eulerMultiplier_analytic p 0
  have hAord : (1 : WithTop ℤ) ≤
      meromorphicOrderAt (fun z : ℂ ↦ 1 - (p.val : ℂ) ^ (-z)) 0 := by
    rw [hA.meromorphicOrderAt_eq]
    have hn := (hA.analyticOrderAt_ne_zero).mpr (by simp)
    have hle : (1 : ℕ∞) ≤ analyticOrderAt (fun z : ℂ ↦ 1 - (p.val : ℂ) ^ (-z)) 0 :=
      Order.one_le_iff_ne_zero.mpr hn
    cases h : analyticOrderAt (fun z : ℂ ↦ 1 - (p.val : ℂ) ^ (-z)) 0 with
    | top => simp
    | coe n =>
      simp only [ENat.map_natCast]
      exact_mod_cast (show 1 ≤ n from by exact_mod_cast (h ▸ hle))
  apply hZ.meromorphicOrderAt_nonneg_iff_analyticAt.mp
  rw [meromorphicOrderAt_congr hnear]
  change 0 ≤ meromorphicOrderAt ((fun z : ℂ ↦ 1 - (p.val : ℂ) ^ (-z)) *
    (fun s : ℂ ↦ globalIdelicZFunction E (cₛ s))) 0
  rw [meromorphicOrderAt_mul hA.meromorphicAt hG]
  have hadd := add_le_add hAord hGord
  simpa using hadd

/-- Paper: Example 3.5.0.1, p. 135. At zero the normalized eigendistribution takes
the value one on the unmodified Gaussian. -/
theorem ratGaussian_pairing_zero : Δ 0 E = 1 := by
  exact (((adelicEigendistribution_normalized χ₀).choose_spec.2.1 0 (Δ 0)).mp rfl).2

/-- Paper: Example 3.5.0.1, p. 135. The continued integral for the unmodified
Gaussian retains the simple pole at zero. -/
theorem ratGaussian_zFunction_order_zero :
    meromorphicOrderAt (fun s : ℂ ↦ globalIdelicZFunction E (cₛ s)) 0 = -1 := by
  rw [meromorphicOrderAt_congr (eventuallyEq_codiscrete_iff_forall_eventuallyEq_nhdsNE.mp
    ratGaussian_zFunction_eq_completedRiemannZeta 0)]
  let A (s : ℂ) := s * completedRiemannZeta₀ s - 1 - s / (1 - s)
  have hA : AnalyticAt ℂ A 0 :=
    ((analyticAt_id.mul (differentiable_completedZeta₀.analyticAt 0)).sub analyticAt_const).sub
      (analyticAt_id.div (analyticAt_const.sub analyticAt_id) (by simp))
  have hA₀ : A 0 ≠ 0 := by simp [A]
  apply (meromorphicOrderAt_eq_int_iff (completedRiemannZeta_meromorphic 0)).mpr
  refine ⟨A, hA, hA₀, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : s ≠ 0 := hs
  rw [completedRiemannZeta_eq, sub_zero, zpow_neg_one, smul_eq_mul, ← div_eq_inv_mul, eq_div_iff hs']
  dsimp only [A]
  have h : (1 / s) * s = 1 := by rw [one_div, inv_mul_cancel₀ hs']
  rw [sub_mul, sub_mul, h, div_mul_eq_mul_div, one_mul, mul_comm (completedRiemannZeta₀ s) s]

end RiemannMasullo
