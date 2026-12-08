module

public import RiemannMasullo.Ch07_SchauderBasesZeta.Sec1a_Separation
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.PSeries
import RiemannMasullo.Ch05_ThetaZSpaces.Sec3b
import RiemannMasullo.ForMathlib.Analysis.Complex.GrowthBounds
import RiemannMasullo.ForMathlib.Analysis.Complex.PeriodicStrip
import RiemannMasullo.ForMathlib.Analysis.LocallyConvex.Barrelled
import RiemannMasullo.ForMathlib.Analysis.LocallyConvex.SeminormBounded
import RiemannMasullo.ForMathlib.NumberTheory.NumberField.Completion.FinitePlace

/-!
# Cleared decay of the S-local Z-function (#7279)

Helpers for open problem #7279 (Theorem 7.1.2.3, pp. 317–323) that do not use the declarations
of `Sec1a_Isolated.lean`. Only `Sec1a_Isolated.lean` imports this file.

One clearing polynomial `P`, with roots only at poles of the correcting factor, and the finite
Euler clearing factor `E` give rapid decay of `P E Z(f, ·)` on every closed vertical strip
(`sLocalClearedDecay_singleton`), uniformly on von Neumann bounded sets of tests
(`sLocalClearedDecay_of_isVonNBounded`).
* Large height: the reflection formula with the Euler polynomials cleared, the Stirling bound for
  the gamma ratio and the periodic bound for the epsilon factor (after
  `sLocalIdelicZFunction_cleared_strips`, Ch03 §3b).
* Bounded height: `P E Z` is regular on the closed strip (pole orders of `ρ` from
  `sLocalRhoFactor_orderAt_pole`), so its normal form is continuous there.
* Bounded sets: evaluation of `Z` at a regular point of `ρ` is a continuous linear functional
  (after `sLocalZ_chart_evalCLM`, Ch05 §1), and the Schwartz–Bruhat space is barrelled, so the
  supremum of the cleared evaluations is a continuous seminorm (Banach–Steinhaus).
-/

@[expose] public noncomputable section

open Filter Function IsDedekindDomain MeasureTheory NumberField Set Topology
open scoped BigOperators NNReal Asymptotics

namespace RiemannMasullo.Isolated

set_option quotPrecheck false

section Sep

variable {F : Type*} [Field F] [NumberField F] {S : Finset (HeightOneSpectrum (𝓞 F))}

local notation "Jₛ" => SIdeleQuotient F S
local notation "Tests" => SchwartzBruhat (Multiplicative (SAdeleRing F S))
local notation "normₛ" => sIdeleQuotientNorm F S
local notation "chart(" χ ")" => quasiCharacterNormTwist (G := Jₛ) normₛ
  (isProperMap_sIdeleQuotientNorm F S).continuous
  ((⟨Circle.coeHom, continuous_subtype_val⟩ : Circle →ₜ* ℂ).comp χ)
local notation "Places" => InfinitePlace F ⊕ S

/-- Reconstruction: Uniform rapid decay of the cleared S-local Z-functions of a set `B` of tests
on the closed strip `a ≤ Re z ≤ b`. One nonzero polynomial `P`, with roots only at poles of the
correcting factor, and the finite clearing factor make every `Z(f, ·)`, `f ∈ B`, bounded by
`C_N ‖z‖^{-N}` at every point of the strip where it is regular. -/
def SLocalClearedDecay (χ : PontryaginDual Jₛ) (a b : ℝ) (B : Set Tests) : Prop :=
  ∃ P : Polynomial ℂ, P ≠ 0 ∧
    (∀ z : ℂ, P.IsRoot z → meromorphicOrderAt (fun z ↦ sLocalRhoFactor (chart(χ) z)) z < 0) ∧
    ∀ N : ℕ, ∃ C : ℝ, ∀ f ∈ B, ∀ z : ℂ, z.re ∈ Icc a b →
      0 ≤ meromorphicOrderAt (fun z ↦ sLocalIdelicZFunction f (chart(χ) z)) z →
      ‖z‖ ^ N * ‖P.eval z * sLocalFiniteEulerClearing χ z *
        sLocalIdelicZFunction f (chart(χ) z)‖ ≤ C

/-! ## Cleared rapid decay of the S-local Z-function -/

section ClearedDecay

local notation "C𝔽" => IdeleClassGroup (𝓞 F) F
local notation "U" => PontryaginDual (IdeleClassGroup (𝓞 F) F)
local notation "cc" => (⟨Circle.coeHom, continuous_subtype_val⟩ : Circle →ₜ* ℂ)
local notation "Zc(" f ", " χ ", " z ")" => sLocalIdelicZFunction f (chart(χ) z)
local notation "Poly(" η ", " z ")" => ∏ v : S, (finiteHeckeEulerFactor η v.val z)⁻¹
local notation "sProdUnits" => ContinuousMulEquiv.prodUnits
  (InfiniteAdeleRing F) ((v : S) → v.val.adicCompletion F)
local notation "sFiniteUnit(" v ", " x ")" => (sProdUnits).symm
  (1, ContinuousMulEquiv.piUnits.symm (@Pi.mulSingle _ _ _ (Classical.decEq _) v x))
local notation "unramified[" v "," c "]" =>
  (∀ u : (HeightOneSpectrum.adicCompletionIntegers F v)ˣ,
    c (Units.map (HeightOneSpectrum.adicCompletionIntegers F v).subtype.toMonoidHom u) = 1)

/-- Inserting a finite local unit through the S-ideles gives its full idele insertion.
(Copy of the private `sIdeleInsertion_finiteUnit` of Ch03 §3b.) -/
private theorem decay_sIdeleInsertion_finiteUnit (v : S) (x : (v.val.adicCompletion F)ˣ) :
    sIdeleInsertion F S (sFiniteUnit(v, x)) = IdeleGroup.ofAdicCompletion (𝓞 F) F v.val x := by
  classical
  let : DecidableEq S := Classical.decEq _
  obtain ⟨ha, hf, ho⟩ := sIdeleInsertion_apply F S (sFiniteUnit(v, x))
  apply Units.ext
  apply Prod.ext
  · exact ha
  · apply RestrictedProduct.ext
    intro u
    change (sIdeleInsertion F S (sFiniteUnit(v, x))).val.2 u =
      RestrictedProduct.mulSingle (fun w : HeightOneSpectrum (𝓞 F) ↦ w.adicCompletionIntegers F)
        v.val x.val u
    by_cases hu : u = v.val
    · subst u
      rw [hf v, RestrictedProduct.mulSingle_eq_same]
      change ((Pi.mulSingle (M := fun t : S ↦ (t.val.adicCompletion F)ˣ) v x v :
        (v.val.adicCompletion F)ˣ) : v.val.adicCompletion F) = _
      rw [Pi.mulSingle_eq_same]
    · rw [RestrictedProduct.mulSingle_eq_of_ne _ _ hu]
      by_cases hm : u ∈ S
      · rw [hf ⟨u, hm⟩]
        change ((Pi.mulSingle (M := fun t : S ↦ (t.val.adicCompletion F)ˣ) v x ⟨u, hm⟩ :
          (u.adicCompletion F)ˣ) : u.adicCompletion F) = 1
        rw [Pi.mulSingle_eq_of_ne (fun e ↦ hu (congrArg Subtype.val e)), Units.val_one]
      · exact ho u hm

/-- The finite local Euler factor of a restricted global twist is the global finite Euler factor.
(Copy of the private `finiteLocalEulerFactor_eq_finiteHeckeEulerFactor` of Ch03 §3b.) -/
private theorem decay_finiteLocalEulerFactor_eq_finiteHeckeEulerFactor
    (χ' : U) (v : HeightOneSpectrum (𝓞 F)) (s : ℂ) :
    finiteLocalEulerFactor v (finitePlaceRestriction F v (ideleClassNormTwist χ' s)) =
      finiteHeckeEulerFactor χ' v s := by
  classical
  let c := finitePlaceRestriction F v (ideleClassNormTwist χ' s)
  let c₀ := finitePlaceRestriction F v (ideleClassNormTwist χ' 0)
  have htwist (x : (v.adicCompletion F)ˣ) :
      c x = c₀ x * (‖x.val‖ : ℂ) ^ s := by
    let g := IdeleClassGroup.ofAdicCompletion (𝓞 F) F v x
    change (χ' g : ℂ) * (((ideleClassNorm F g : ℝ≥0) : ℝ) : ℂ) ^ s =
      (χ' g : ℂ) * (((ideleClassNorm F g : ℝ≥0) : ℝ) : ℂ) ^ (0 : ℂ) * _
    rw [Complex.cpow_zero, mul_one, ideleClassNorm_ofAdicCompletion]
    rfl
  have hrestrict (x : (v.adicCompletion F)ˣ) :
      (ideleClassNormTwist χ' 0).restrict v x.val = c₀ x := by
    rw [HeckeCharacter.restrict, MulChar.ofUnitHom_coe]
    rfl
  have hunram : unramified[v, c] ↔ (ideleClassNormTwist χ' 0).IsUnramifiedAt v := by
    rw [HeckeCharacter.isUnramifiedAt_iff]
    refine forall_congr' fun u ↦ ?_
    let x := Units.map (v.adicCompletionIntegers F).subtype.toMonoidHom u
    change c x = 1 ↔ (ideleClassNormTwist χ' 0).restrict v x.val = 1
    have hn : ‖x.val‖ = 1 :=
      Valued.toNormedField.norm_eq_one_iff.mpr
        ((HeightOneSpectrum.adicCompletionIntegers.mem_units_iff_valued_eq_one (a := x)).mp
          ⟨u.val.property, u.inv.property⟩)
    rw [htwist, hn, Complex.ofReal_one, Complex.one_cpow, mul_one, hrestrict]
  change finiteLocalEulerFactor v c = finiteHeckeEulerFactor χ' v s
  by_cases hv : (ideleClassNormTwist χ' 0).IsUnramifiedAt v
  · rw [finiteLocalEulerFactor, ite_eq_left (hunram.mpr hv), finiteHeckeEulerFactor,
      ite_eq_left hv]
    let val : Valuation (v.adicCompletion F) (WithZero (Multiplicative ℤ)) := Valued.v
    let hπ := val.exists_isUniformizer_of_isCyclic_of_nontrivial.choose_spec
    let π := Units.mk0 _ hπ.ne_zero
    change (1 - c π)⁻¹ = _
    have hn := norm_uniformizer_adicCompletion v π.val hπ
    rw [htwist, hv.localValue_eq π.val hπ, hrestrict, hn,
      Complex.ofReal_inv, Complex.inv_cpow_ofReal_nonneg (Nat.cast_nonneg _) s,
      Complex.cpow_neg, Complex.ofReal_natCast]
  · rw [finiteLocalEulerFactor, ite_eq_right (mt hunram.mp hv), finiteHeckeEulerFactor,
      ite_eq_right hv]

/-- Restricting the chart of `χ` to a finite place of `S` gives the restriction of the twisted
global lift. (From the proof of `sLocalHeckeL_eq_partialEulerProduct`.) -/
private theorem decay_finiteRestriction_eq (χ : PontryaginDual Jₛ) (η : U)
    (h : ideleClassNormTwist η 0 ∈ unramifiedOutside F S)
    (he : sIdeleRestriction F S ⟨ideleClassNormTwist η 0, h⟩ = chart(χ) 0) (s : ℂ) (v : S) :
    sLocalFiniteRestriction v (chart(χ) s) =
      finitePlaceRestriction F v.val (ideleClassNormTwist η s) := by
  classical
  have htwist (g : (SAdeleRing F S)ˣ) :
      chart(χ) s (QuotientGroup.mk g) =
        ideleClassNormTwist η s (QuotientGroup.mk (sIdeleInsertion F S g)) := by
    have hbase := DFunLike.congr_fun he (QuotientGroup.mk g)
    rw [sIdeleRestriction_mk] at hbase
    change (η (QuotientGroup.mk (sIdeleInsertion F S g)) : ℂ) * _ ^ (0 : ℂ) =
      (χ (QuotientGroup.mk g) : ℂ) * _ ^ (0 : ℂ) at hbase
    simp only [Complex.cpow_zero, mul_one] at hbase
    change (χ (QuotientGroup.mk g) : ℂ) *
        (((normₛ (QuotientGroup.mk g) : ℝ≥0) : ℝ) : ℂ) ^ s =
      (η (QuotientGroup.mk (sIdeleInsertion F S g)) : ℂ) * _ ^ s
    rw [← hbase, sIdeleQuotientNorm_mk, ← ideleNorm_sIdeleInsertion]
    rfl
  ext1 x
  change chart(χ) s (QuotientGroup.mk (sFiniteUnit(v, x))) =
    ideleClassNormTwist η s (QuotientGroup.mk (IdeleGroup.ofAdicCompletion (𝓞 F) F v.val x))
  rw [htwist, decay_sIdeleInsertion_finiteUnit]

/-- The finite clearing factor is the reciprocal partial Euler product of any global lift. -/
theorem sLocalFiniteEulerClearing_eq_lift (χ : PontryaginDual Jₛ) (η : U)
    (h : ideleClassNormTwist η 0 ∈ unramifiedOutside F S)
    (he : sIdeleRestriction F S ⟨ideleClassNormTwist η 0, h⟩ = chart(χ) 0) (z : ℂ) :
    sLocalFiniteEulerClearing χ z = Poly(η, z) := by
  unfold sLocalFiniteEulerClearing
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  rw [decay_finiteRestriction_eq χ η h he z v, decay_finiteLocalEulerFactor_eq_finiteHeckeEulerFactor]

/-- A meromorphic identity on the open critical strip holds off a discrete set.
(Copy of the private `sLocal_meromorphic_identity` of Ch03 §3.) -/
private theorem decay_meromorphic_identity {a b : ℂ → ℂ} (ha : Meromorphic a) (hb : Meromorphic b)
    (h : EqOn a b (Complex.re ⁻¹' Ioo (0 : ℝ) 1)) : a =ᶠ[codiscrete ℂ] b := by
  let Δ := a - b
  have hΔ : MeromorphicOn Δ univ := fun x _ ↦ (ha x).sub (hb x)
  have h₀ : meromorphicOrderAt Δ (1 / 2) = ⊤ := by
    apply meromorphicOrderAt_eq_top_iff.mpr
    have ho : IsOpen (Complex.re ⁻¹' Ioo (0 : ℝ) 1) := isOpen_Ioo.preimage Complex.continuous_re
    have hm : (1 / 2 : ℂ) ∈ Complex.re ⁻¹' Ioo (0 : ℝ) 1 := by
      change 0 < (1 / 2 : ℂ).re ∧ (1 / 2 : ℂ).re < 1
      norm_num
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hm)] with z hz using
      sub_eq_zero.mpr (h hz)
  apply eventuallyEq_codiscrete_iff_forall_eventuallyEq_nhdsNE.2
  intro x
  exact (meromorphicOrderAt_eq_top_iff.mp (hΔ.meromorphicOrderAt_eq_top_of_isPreconnected
    isPreconnected_univ (mem_univ _) (mem_univ x) h₀)).mono fun z hz ↦ sub_eq_zero.mp hz

/-- Stirling bound for the gamma ratio on the left of a strip. (Copy of the private
`cleared_gamma_bound` of Ch03 §3b.) -/
private theorem decay_gamma_bound (η : U) (a : ℝ) :
    ∃ C T : ℝ, 0 ≤ C ∧ ∀ z : ℂ, a ≤ z.re → z.re ≤ 1/2 → T ≤ |z.im| →
      ‖heckeGammaFactor η z / heckeGammaFactor η⁻¹ (1-z)‖ ≤ C := by
  obtain ⟨C,T,hC,_,h⟩ := heckeGamma_reflection_bound η⁻¹ (1/2) (1-a)
  refine ⟨C,max T 1,hC.le,fun z ha hb ht ↦ ?_⟩
  have hre : (1-z).re = 1-z.re := by simp
  have him : |(1-z).im| = |z.im| := by simp
  have hh := h (1-z) (by rw [hre]; linarith) (by rw [hre]; linarith)
    (him ▸ (le_max_left _ _).trans ht)
  rw [inv_inv,sub_sub_cancel,him,hre] at hh
  apply hh.trans
  apply mul_le_of_le_one_right hC.le
  apply Real.rpow_le_one_of_one_le_of_nonpos ((le_max_right _ _).trans ht)
  exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by linarith)

/-- In the closed right half-plane the reciprocal Euler polynomial is bounded. (Copy of the
private `cleared_finite_positive_bound` of Ch03 §3b.) -/
private theorem decay_finite_positive_bound (η : U) :
    ∃ D ≥ (0 : ℝ), ∀ z : ℂ, 0 ≤ z.re → ‖Poly(η,z)‖ ≤ D := by
  classical
  let V (v : S) := 1 + ‖(ideleClassNormTwist η 0).localValue v.val‖
  refine ⟨∏ v, V v, Finset.prod_nonneg (fun v _ ↦ by dsimp [V]; positivity), fun z hz ↦ ?_⟩
  rw [norm_prod]
  apply Finset.prod_le_prod₀ (fun v _ ↦ norm_nonneg _)
  intro v _
  unfold finiteHeckeEulerFactor
  split_ifs
  · rw [inv_inv]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, norm_mul]
    have hq : 1 < (v.val.asIdeal.absNorm : ℝ) := by
      exact_mod_cast HeightOneSpectrum.one_lt_absNorm v.val
    have hpow : ‖(v.val.asIdeal.absNorm : ℂ) ^ (-z)‖ ≤ 1 := by
      rw [← Complex.ofReal_natCast,
        Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans hq)]
      exact Real.rpow_le_one_of_one_le_of_nonpos hq.le (by simpa using hz)
    exact add_le_add_right (mul_le_of_le_one_right (norm_nonneg _) hpow) _
  · simp [V]

/-- The partial Euler product of the dual chart, for the inverse lift. (Copy of the private
`cleared_inverse_factors` of Ch03 §3b.) -/
private theorem decay_inverse_factors (χ : PontryaginDual Jₛ) (η : U)
    (h : ideleClassNormTwist η 0 ∈ unramifiedOutside F S)
    (he : sIdeleRestriction F S ⟨ideleClassNormTwist η 0,h⟩ = chart(χ) 0) (w : ℂ) :
    sLocalHeckeL (chart(χ⁻¹) w) =
      heckeGammaFactor η⁻¹ w * ∏ v : S, finiteHeckeEulerFactor η⁻¹ v.val w := by
  have hη (g : IdeleClassGroup (𝓞 F) F) :
      ideleClassNormTwist η⁻¹ 0 g = (ideleClassNormTwist η 0 g)⁻¹ := by
    change (((η g)⁻¹ : Circle) : ℂ) * _ ^ (0 : ℂ) = ((η g : ℂ) * _ ^ (0 : ℂ))⁻¹
    simp
  have hr : ideleClassNormTwist η⁻¹ 0 ∈ unramifiedOutside F S := by
    rw [mem_unramifiedOutside_iff] at h ⊢
    intro v hv u
    have hu := h v hv u
    exact (hη _).trans ((congrArg Inv.inv hu).trans inv_one)
  apply sLocalHeckeL_eq_partialEulerProduct _ _ hr
  ext1 x
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective x
  have hbase := DFunLike.congr_fun he (QuotientGroup.mk g)
  rw [sIdeleRestriction_mk] at hbase ⊢
  rw [hη, hbase]
  change ((χ _ : ℂ) * _ ^ (0 : ℂ))⁻¹ = (((χ _)⁻¹ : Circle) : ℂ) * _ ^ (0 : ℂ)
  simp

/-- Off a discrete set, the functional equation with the Euler polynomials cleared. (Copy of the
private `cleared_reflection` of Ch03 §3b.) -/
private theorem decay_reflection (χ : PontryaginDual Jₛ) (η : U) (f : Tests)
    (h : ideleClassNormTwist η 0 ∈ unramifiedOutside F S)
    (he : sIdeleRestriction F S ⟨ideleClassNormTwist η 0,h⟩ = chart(χ) 0) :
    ∀ᶠ z : ℂ in codiscrete ℂ, Poly(η,z) * Zc(f,χ,z) =
      sLocalEpsilonFactor (chart(χ) z) * (heckeGammaFactor η z / heckeGammaFactor η⁻¹ (1-z)) *
        (Poly(η⁻¹,1-z) * Zc(sAdeleSchwartzFourier f,χ⁻¹,1-z)) := by
  have hZ : (fun z ↦ Zc(f,χ,z)) =ᶠ[codiscrete ℂ] (fun z ↦ sLocalRhoFactor (chart(χ) z) *
      Zc(sAdeleSchwartzFourier f,χ⁻¹,1-z)) := by
    apply decay_meromorphic_identity
      (fun z ↦ ((sLocalIdelicZFunction_meromorphic f χ) (mem_univ z)).meromorphicAt)
      (fun z ↦ (sLocalRhoFactor_meromorphic χ z).mul
        (((sLocalIdelicZFunction_meromorphic (sAdeleSchwartzFourier f) χ⁻¹)
          (mem_univ (1-z))).meromorphicAt.comp_analyticAt (g := fun u : ℂ ↦ 1-u) (by fun_prop)))
    intro z hz
    have hd : 0 < (1 - z).re := by simpa using sub_pos.mpr hz.2
    refine (sLocalIdelicZFunction_eq_integral f ⟨χ,z,hz.1,rfl⟩).trans ?_
    refine (sLocalIdelicZetaIntegral_functionalEquation f χ z hz).trans ?_
    apply congrArg (sLocalRhoFactor (chart(χ) z) * ·)
    exact (congrArg (sLocalIdelicZetaIntegral (sAdeleSchwartzFourier f))
      (sLocalNormTwistChart_dual χ z)).trans
      (sLocalIdelicZFunction_eq_integral _ ⟨χ⁻¹,1-z,hd,rfl⟩).symm
  filter_upwards [hZ,sLocalRhoFactor_eq_epsilon_mul χ,sLocalRhoFactor_mul_dual χ] with
    z hz hρ hpair
  have hne : sLocalRhoFactor (chart(χ) z) ≠ 0 := left_ne_zero_of_mul
    (hpair.trans_ne ((Group.isUnit (QuotientGroup.mk (-1 : (SAdeleRing F S)ˣ) : Jₛ)).map
      (chart(χ) z)).ne_zero)
  simp only [sLocalNormTwistChart_dual, sLocalHeckeL_eq_partialEulerProduct χ η h he,
    decay_inverse_factors χ η h he] at hρ
  have hprod : ∏ v : S, finiteHeckeEulerFactor η v.val z ≠ 0 := by
    intro hh
    exact hne (hρ.trans (by rw [hh, mul_zero, zero_div, mul_zero]))
  rw [hz,hρ]
  simp only [Finset.prod_inv_distrib, div_eq_mul_inv, mul_inv]
  field_simp [hprod]

/-- In the positive half-plane the cleared Z-function decays rapidly in height. (Copy of the
private `cleared_positive_height` of Ch03 §3b.) -/
private theorem decay_positive_height (χ : PontryaginDual Jₛ) (η : U) (f : Tests)
    (b : ℝ) (hb : 1/2 < b) (N : ℕ) :
    ∃ C T : ℝ, 0 ≤ C ∧ ∀ z : ℂ, z.re ∈ Icc (1/2) b → T ≤ |z.im| →
      |z.im| ^ N * ‖Poly(η,z) * Zc(f,χ,z)‖ ≤ C := by
  obtain ⟨D,hD,hV⟩ := decay_finite_positive_bound (S := S) η
  obtain ⟨K,hK,hZ⟩ := sLocalIdelicZFunction_rapid_decay_on_positive_strip f χ (1/2) b
    (by norm_num) hb (N+1) (by omega)
  obtain ⟨T,hT⟩ := eventually_atTop.mp (eventually_comap.mp hZ)
  refine ⟨D * K, max T 1, mul_nonneg hD hK.le, fun z hz ht ↦ ?_⟩
  have h1 : 1 ≤ |z.im| := (le_max_right _ _).trans ht
  have hp : 0 < |z.im| := zero_lt_one.trans_le h1
  have hval := hT |z.im| ((le_max_left _ _).trans ht) z.im rfl z.re hz
  rw [Complex.re_add_im] at hval
  have hpow : |z.im| ^ N * ‖Zc(f,χ,z)‖ ≤ K := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (Nat.le_succ _)) (norm_nonneg _)).trans
      ((le_div_iff₀ (pow_pos hp _)).mp hval)
  rw [norm_mul, mul_left_comm]
  exact mul_le_mul (hV z (by linarith [hz.1])) hpow (by positivity) hD

/-- The norm powers of a nonarchimedean local character are periodic in height. (Copy of the
private `finiteLocal_chart_periodic` of Ch03 §3b.) -/
private theorem decay_finiteLocal_chart_periodic (v : HeightOneSpectrum (𝓞 F))
    (η : PontryaginDual (v.adicCompletion F)ˣ) :
    ∃ T : ℝ, 0 < T ∧ Periodic (quasiCharacterNormTwist
      (Units.map nnNormHom.toMonoidHom : (HeightOneSpectrum.adicCompletion F v)ˣ →* ℝ≥0ˣ)
      (continuous_finiteLocalModule v) ((cc).comp η)) ((T : ℂ) * Complex.I) := by
  let q := (v.asIdeal.absNorm : ℝ)
  have hq : 1 < q := by
    dsimp only [q]
    exact_mod_cast HeightOneSpectrum.one_lt_absNorm v
  let T := 2 * Real.pi / Real.log q
  refine ⟨T, div_pos (by positivity) (Real.log_pos hq), fun z ↦ ?_⟩
  ext1 u
  let k := WithZero.log (Valued.v u.val)
  have hnorm : ‖u.val‖ = q ^ k := by
    rw [FinitePlace.norm_def, WithZeroMulInt.toNNReal_neg_apply _
      ((Valuation.ne_zero_iff _).mpr u.ne_zero)]
    push_cast
    rfl
  have hu : 0 < ‖u.val‖ := norm_pos_iff.mpr u.ne_zero
  have hlog : Complex.log (‖u.val‖ : ℂ) = (k : ℂ) * (Real.log q : ℂ) := by
    rw [← Complex.ofReal_log hu.le, hnorm, Real.log_zpow, Complex.ofReal_mul,
      Complex.ofReal_intCast]
  have hprod : (Real.log q : ℂ) * ((T : ℂ) * Complex.I) =
      2 * (Real.pi : ℂ) * Complex.I := by
    dsimp only [T]
    push_cast
    field_simp [(Real.log_pos hq).ne']
  have hpow : (‖u.val‖ : ℂ) ^ ((T : ℂ) * Complex.I) = 1 := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hu.ne'), hlog, mul_assoc, hprod,
      Complex.exp_int_mul_two_pi_mul_I]
  change (η u : ℂ) * (‖u.val‖ : ℂ) ^ (z + (T : ℂ) * Complex.I) =
    (η u : ℂ) * (‖u.val‖ : ℂ) ^ z
  rw [Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hu.ne'), hpow, mul_one]

/-- The S-local epsilon factor is bounded on every closed strip. (After the private
`sLocalEpsilonFactor_bounded_on_strip` of Ch03 §3b.) -/
private theorem decay_epsilon_bounded (χ : PontryaginDual Jₛ) (a b : ℝ) :
    ∃ C ≥ (0 : ℝ), ∀ z : ℂ, z.re ∈ Icc a b → ‖sLocalEpsilonFactor (chart(χ) z)‖ ≤ C := by
  classical
  have hfinite (v : S) : ∃ C ≥ (0 : ℝ), ∀ z : ℂ, z.re ∈ Icc a b →
      ‖finiteLocalEpsilonFactor v.val (sLocalFiniteRestriction v (chart(χ) z))‖ ≤ C := by
    obtain ⟨η, hη, _⟩ := sLocalFiniteRestriction_exists_normTwistChart χ v
    obtain ⟨T, hT, hperiod⟩ := decay_finiteLocal_chart_periodic v.val η
    have hE : Periodic (fun z ↦ finiteLocalEpsilonFactor v.val (quasiCharacterNormTwist
        (Units.map nnNormHom.toMonoidHom : (HeightOneSpectrum.adicCompletion F v.val)ˣ →* ℝ≥0ˣ)
        (continuous_finiteLocalModule v.val) ((cc).comp η) z)) ((T : ℂ) * Complex.I) :=
      fun z ↦ congrArg (finiteLocalEpsilonFactor v.val) (hperiod z)
    obtain ⟨C, hC⟩ := norm_bounded_on_strip_of_imaginary_period
      (continuous_iff_continuousAt.mpr fun z ↦
        ((finiteLocalEpsilonFactor_entire v.val η) z (mem_univ z)).continuousAt) hT hE a b
    refine ⟨max C 0, le_max_right _ _, fun z hz ↦ ?_⟩
    rw [hη z]
    exact (hC z hz).trans (le_max_left _ _)
  choose C hC hbound using hfinite
  refine ⟨∏ v : S, C v, Finset.prod_nonneg fun v _ ↦ hC v, fun z hz ↦ ?_⟩
  have harch (w : InfinitePlace F) :
      ‖infiniteLocalEpsilonFactor w (sLocalInfiniteRestriction w (chart(χ) z))‖ = 1 := by
    unfold infiniteLocalEpsilonFactor
    split <;> rw [norm_pow, Complex.norm_I, one_pow]
  rw [sLocalEpsilonFactor, norm_mul, norm_prod, norm_prod]
  simp only [harch, Finset.prod_const_one, one_mul]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun v _ ↦ hbound v z hz)

/-- Off a discrete set and at large height, the cleared Z-function decays rapidly on every
closed strip. (The height estimate in the proof of `sLocalIdelicZFunction_cleared_strips`.) -/
private theorem decay_cleared_height (χ : PontryaginDual Jₛ) (η : U)
    (h : ideleClassNormTwist η 0 ∈ unramifiedOutside F S)
    (he : sIdeleRestriction F S ⟨ideleClassNormTwist η 0,h⟩ = chart(χ) 0) (f : Tests)
    (a b : ℝ) (N : ℕ) :
    ∃ C T : ℝ, ∀ᶠ z : ℂ in codiscrete ℂ, z.re ∈ Icc (a-1) (b+1) → T ≤ |z.im| →
      ‖z‖ ^ N * ‖Poly(η,z) * Zc(f,χ,z)‖ ≤ C := by
  let m := 3 + |a| + |b|
  have hm : 1/2 < m := by dsimp only [m]; linarith [abs_nonneg a,abs_nonneg b]
  obtain ⟨C,T,hC,hp⟩ := decay_positive_height χ η f m hm N
  obtain ⟨D,T',hD,hd⟩ := decay_positive_height χ⁻¹ η⁻¹ (sAdeleSchwartzFourier f) m hm N
  obtain ⟨A,Tg,hA,hg⟩ := decay_gamma_bound η (a-1)
  obtain ⟨E,hE,heps⟩ := decay_epsilon_bounded χ (a - 1) (b + 1)
  let T₀ := max (max T T') (max Tg (max m 1))
  refine ⟨2 ^ N * max C (E * A * D), T₀, ?_⟩
  filter_upwards [decay_reflection χ η f h he] with z hz
  intro hr ht
  have ht₁ : T ≤ |z.im| := (le_max_left T T').trans ((le_max_left _ _).trans ht)
  have ht₂ : T' ≤ |z.im| := (le_max_right T T').trans ((le_max_left _ _).trans ht)
  have ht₃ : Tg ≤ |z.im| := (le_max_left Tg _).trans ((le_max_right _ _).trans ht)
  have ht₄ : m ≤ |z.im| :=
    (le_max_left m _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ht))
  have hweighted : |z.im| ^ N * ‖Poly(η,z) * Zc(f,χ,z)‖ ≤ max C (E * A * D) := by
    by_cases hh : 1/2 ≤ z.re
    · exact (hp z ⟨hh, by dsimp only [m]; linarith [hr.2, le_abs_self b, abs_nonneg a]⟩
        ht₁).trans (le_max_left _ _)
    · have hw : (1-z).re ∈ Icc (1/2) m := by
        change 1/2 ≤ 1-z.re ∧ 1-z.re ≤ m
        dsimp only [m]; constructor <;> linarith [hr.1, neg_abs_le a, abs_nonneg b]
      have him : |(1-z).im| = |z.im| := by simp
      have hhD := hd (1-z) hw (him ▸ ht₂)
      rw [him] at hhD
      rw [hz,norm_mul,norm_mul,mul_left_comm]
      exact (mul_le_mul (mul_le_mul (heps z hr) (hg z hr.1 (le_of_not_ge hh) ht₃)
        (norm_nonneg _) hE) hhD (by positivity) (mul_nonneg hE hA)).trans (le_max_right _ _)
  have hnorm : ‖z‖ ≤ 2 * |z.im| := by
    apply z.norm_le_abs_re_add_abs_im.trans
    have : |z.re| ≤ m := by
      rw [abs_le]; dsimp only [m]
      constructor <;> linarith [hr.1, hr.2, neg_abs_le a, le_abs_self b, abs_nonneg a,
        abs_nonneg b]
    linarith
  calc
    _ ≤ (2 * |z.im|)^N * ‖Poly(η,z) * Zc(f,χ,z)‖ :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hnorm N) (norm_nonneg _)
    _ = 2 ^ N * (|z.im| ^ N * ‖Poly(η,z) * Zc(f,χ,z)‖) := by rw [mul_pow,mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left hweighted (by positivity)

/-- The reciprocal Euler polynomial of a lift is entire. -/
private theorem decay_poly_differentiable (η : U) : Differentiable ℂ (fun z : ℂ ↦ Poly(η,z)) := by
  classical
  refine Differentiable.fun_finsetProd fun v _ ↦ ?_
  unfold finiteHeckeEulerFactor
  split_ifs
  · simp_rw [inv_inv]
    have hq : (v.val.asIdeal.absNorm : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr
      ((Ideal.absNorm_eq_zero_iff).not.mpr v.val.ne_bot)
    exact (differentiable_const _).sub ((differentiable_const _).mul
      ((differentiable_neg).const_cpow (Or.inl hq)))
  · simp_rw [inv_one]
    exact differentiable_const _

/-- The finite clearing factor is entire. -/
theorem sLocalFiniteEulerClearing_differentiable (χ : PontryaginDual Jₛ) :
    Differentiable ℂ (sLocalFiniteEulerClearing χ) := by
  obtain ⟨η, h, he, _⟩ := sLocal_character_extension χ
  have hE : sLocalFiniteEulerClearing χ = fun z ↦ Poly(η,z) :=
    funext (sLocalFiniteEulerClearing_eq_lift χ η h he)
  rw [hE]
  exact decay_poly_differentiable η

/-- The correcting factor is regular on the open right half-plane. -/
theorem sLocalRhoFactor_analyticAt_of_re_pos (χ : PontryaginDual Jₛ) {z : ℂ} (hz : 0 < z.re) :
    AnalyticAt ℂ (fun z ↦ sLocalRhoFactor (chart(χ) z)) z := by
  have h := sLocalRhoFactor_iteratedDeriv_analyticOn χ 0 z hz
  simpa only [iteratedDeriv_zero] using h

/-- Where the correcting factor is regular, so is every Z-function. -/
theorem sLocalIdelicZFunction_order_nonneg_of_rho (χ : PontryaginDual Jₛ) (f : Tests) {z : ℂ}
    (h : 0 ≤ meromorphicOrderAt (fun z ↦ sLocalRhoFactor (chart(χ) z)) z) :
    0 ≤ meromorphicOrderAt (fun z ↦ Zc(f,χ,z)) z :=
  le_trans (le_min le_rfl h) (sLocalIdelicZFunction_poles f χ z)

/-- A Z-function is analytic at every point where it is regular (it is in normal form). -/
theorem sLocalIdelicZFunction_analyticAt_of_order_nonneg (χ : PontryaginDual Jₛ) (f : Tests)
    {z : ℂ} (h : 0 ≤ meromorphicOrderAt (fun z ↦ Zc(f,χ,z)) z) :
    AnalyticAt ℂ (fun z ↦ Zc(f,χ,z)) z :=
  (sLocalIdelicZFunction_meromorphic f χ (mem_univ z)).meromorphicOrderAt_nonneg_iff_analyticAt.mp h

/-- A Z-function is analytic on the open right half-plane. -/
theorem sLocalIdelicZFunction_analyticAt_of_re_pos (χ : PontryaginDual Jₛ) (f : Tests) {z : ℂ}
    (hz : 0 < z.re) : AnalyticAt ℂ (fun z ↦ Zc(f,χ,z)) z :=
  sLocalIdelicZFunction_analyticAt_of_order_nonneg χ f
    (sLocalIdelicZFunction_order_nonneg_of_rho χ f
      (sLocalRhoFactor_analyticAt_of_re_pos χ hz).meromorphicOrderAt_nonneg)

/-- Every pole of the correcting factor has order at least `-(#archimedean places + #S)`. -/
theorem sLocalRhoFactor_order_ge (χ : PontryaginDual Jₛ) (s : ℂ) :
    (((-((Fintype.card (InfinitePlace F) + Fintype.card S : ℕ) : ℤ)) : ℤ) : WithTop ℤ) ≤
      meromorphicOrderAt (fun z ↦ sLocalRhoFactor (chart(χ) z)) s := by
  classical
  by_cases h : meromorphicOrderAt (fun z ↦ sLocalRhoFactor (chart(χ) z)) s < 0
  · have key := sLocalRhoFactor_orderAt_pole χ s
    simp only at key
    rw [key h]
    apply WithTop.coe_le_coe.mpr
    have h1 := Finset.card_filter_le (Finset.univ : Finset (InfinitePlace F))
      (fun w ↦ meromorphicOrderAt (fun z ↦ infiniteLocalTateFactor w
        (sLocalInfiniteRestriction w (chart(χ) z))) s < 0)
    have h2 := Finset.card_filter_le (Finset.univ : Finset S)
      (fun v ↦ meromorphicOrderAt (fun z ↦ finiteLocalTateFactor v.val
        (sLocalFiniteRestriction v (chart(χ) z))) s < 0)
    rw [Finset.card_univ] at h1 h2
    omega
  · push Not at h
    refine le_trans ?_ h
    exact WithTop.coe_le_coe.mpr (by omega)

/-- The finitely many poles of the correcting factor in a compact set. -/
theorem sLocalRhoFactor_poles_finite_of_isCompact (χ : PontryaginDual Jₛ) {K : Set ℂ}
    (hK : IsCompact K) :
    {z | z ∈ K ∧ meromorphicOrderAt (fun z ↦ sLocalRhoFactor (chart(χ) z)) z < 0}.Finite := by
  have hmer : MeromorphicOn (fun z ↦ sLocalRhoFactor (chart(χ) z)) K :=
    fun z _ ↦ sLocalRhoFactor_meromorphic χ z
  apply ((MeromorphicOn.divisor (fun z ↦ sLocalRhoFactor (chart(χ) z)) K).finiteSupport hK).subset
  intro z hz
  change (MeromorphicOn.divisor _ K z) ≠ 0
  rw [MeromorphicOn.divisor_apply hmer hz.1, Ne, WithTop.untop₀_eq_zero]
  exact not_or.mpr ⟨ne_of_lt hz.2, ne_top_of_lt (hz.2.trans_le le_top)⟩

/-- The polynomial with a root of order `M` at every point of `R`. -/
private def decay_clearingPolynomial (R : Finset ℂ) (M : ℕ) : Polynomial ℂ :=
  ∏ ζ ∈ R, (Polynomial.X - Polynomial.C ζ) ^ M

private theorem decay_clearingPolynomial_eval (R : Finset ℂ) (M : ℕ) (z : ℂ) :
    (decay_clearingPolynomial R M).eval z = ∏ ζ ∈ R, (z - ζ) ^ M := by
  simp [decay_clearingPolynomial, Polynomial.eval_prod]

private theorem decay_clearingPolynomial_ne_zero (R : Finset ℂ) (M : ℕ) :
    decay_clearingPolynomial R M ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun ζ _ ↦ pow_ne_zero _ (Polynomial.X_sub_C_ne_zero ζ)

private theorem decay_mem_of_isRoot_clearingPolynomial {R : Finset ℂ} {M : ℕ} {z : ℂ}
    (h : (decay_clearingPolynomial R M).IsRoot z) : z ∈ R := by
  rw [Polynomial.IsRoot, decay_clearingPolynomial_eval] at h
  obtain ⟨ζ, hζ, h0⟩ := Finset.prod_eq_zero_iff.mp h
  rwa [sub_eq_zero.mp (pow_eq_zero_iff'.mp h0).1]

/-- At a point of `R`, the clearing polynomial vanishes to order at least `M`. -/
private theorem decay_clearingPolynomial_order_ge {R : Finset ℂ} {ζ : ℂ} (hζ : ζ ∈ R) (M : ℕ) :
    ((M : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (fun z ↦ (decay_clearingPolynomial R M).eval z) ζ := by
  have hsplit : (fun z ↦ (decay_clearingPolynomial R M).eval z) =
      fun z ↦ (z - ζ) ^ M * ∏ ξ ∈ R.erase ζ, (z - ξ) ^ M := by
    funext z
    rw [decay_clearingPolynomial_eval, Finset.mul_prod_erase R (fun ξ ↦ (z - ξ) ^ M) hζ]
  have hQ : AnalyticAt ℂ (fun z ↦ ∏ ξ ∈ R.erase ζ, (z - ξ) ^ M) ζ :=
    (Differentiable.fun_finsetProd fun ξ _ ↦ (differentiable_id.sub_const ξ).pow M).analyticAt ζ
  have hp : AnalyticAt ℂ (fun z ↦ (z - ζ) ^ M) ζ := by fun_prop
  rw [hsplit, show (fun z ↦ (z - ζ) ^ M * ∏ ξ ∈ R.erase ζ, (z - ξ) ^ M) =
      (fun z ↦ (z - ζ) ^ M) * (fun z ↦ ∏ ξ ∈ R.erase ζ, (z - ξ) ^ M) from rfl,
    meromorphicOrderAt_mul hp.meromorphicAt hQ.meromorphicAt]
  have hpow : meromorphicOrderAt (fun z ↦ (z - ζ) ^ M) ζ = ((M : ℤ) : WithTop ℤ) := by
    exact_mod_cast (meromorphicOrderAt_pow_id_sub_const (x := ζ) (n := M))
  rw [hpow]
  exact le_add_of_nonneg_right hQ.meromorphicOrderAt_nonneg

/-- Away from finitely many ordinates, the Euler-cleared Z-function of every test is regular on
the half-plane `Re z ≥ a`: on `Re z < 1/2` it is bounded by the reflection formula and the
Stirling bound. -/
private theorem decay_order_nonneg_high (χ : PontryaginDual Jₛ) (η : U)
    (h : ideleClassNormTwist η 0 ∈ unramifiedOutside F S)
    (he : sIdeleRestriction F S ⟨ideleClassNormTwist η 0,h⟩ = chart(χ) 0) (a : ℝ) :
    ∃ T : ℝ, ∀ (f : Tests) (z : ℂ), a ≤ z.re → T < |z.im| →
      0 ≤ meromorphicOrderAt (fun z ↦ Poly(η,z) * Zc(f,χ,z)) z := by
  obtain ⟨A, Tg, hA, hg⟩ := decay_gamma_bound η (a-1)
  refine ⟨Tg, fun f z hre him ↦ ?_⟩
  by_cases hpos : 0 < z.re
  · exact (((decay_poly_differentiable η).analyticAt z).mul
      (sLocalIdelicZFunction_analyticAt_of_re_pos χ f hpos)).meromorphicOrderAt_nonneg
  push Not at hpos
  let ε := fun w ↦ sLocalEpsilonFactor (chart(χ) w)
  let Q := fun w ↦ Poly(η⁻¹,1-w) * Zc(sAdeleSchwartzFourier f,χ⁻¹,1-w)
  have hε : ContinuousAt ε z := ((sLocalEpsilonFactor_entire χ) z (mem_univ z)).continuousAt
  have hQ : ContinuousAt Q z := by
    have h1 : ContinuousAt (fun w ↦ Poly(η⁻¹,1-w)) z :=
      ((decay_poly_differentiable η⁻¹).comp (by fun_prop : Differentiable ℂ fun w : ℂ ↦ 1 - w)
        ).continuous.continuousAt
    have h2 : ContinuousAt (fun w ↦ Zc(sAdeleSchwartzFourier f,χ⁻¹,1-w)) z :=
      (sLocalIdelicZFunction_analyticAt_of_re_pos χ⁻¹ (sAdeleSchwartzFourier f)
        (show 0 < (1 - z).re by simp; linarith)).continuousAt.comp
        (by fun_prop : ContinuousAt (fun w : ℂ ↦ 1 - w) z)
    exact h1.mul h2
  have hnear : ∀ᶠ w in 𝓝 z, a - 1 ≤ w.re ∧ w.re ≤ 1/2 ∧ Tg ≤ |w.im| := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (show a - 1 < z.re by linarith),
      (isOpen_lt Complex.continuous_re continuous_const).mem_nhds (show z.re < 1/2 by linarith),
      (isOpen_lt continuous_const Complex.continuous_im.abs).mem_nhds him] with w h1 h2 h3
    exact ⟨le_of_lt h1, le_of_lt h2, le_of_lt h3⟩
  have hε' : ∀ᶠ w in 𝓝 z, ‖ε w‖ ≤ ‖ε z‖ + 1 :=
    hε.norm.eventually (Iic_mem_nhds (lt_add_one _))
  have hQ' : ∀ᶠ w in 𝓝 z, ‖Q w‖ ≤ ‖Q z‖ + 1 :=
    hQ.norm.eventually (Iic_mem_nhds (lt_add_one _))
  refine meromorphicOrderAt_nonneg_of_eventually_norm_le (M := (‖ε z‖ + 1) * A * (‖Q z‖ + 1)) ?_
  filter_upwards [(decay_reflection χ η f h he).filter_mono (nhdsNE_le_codiscrete z),
    nhdsWithin_le_nhds hnear, nhdsWithin_le_nhds hε', nhdsWithin_le_nhds hQ'] with w hw hn hε'' hQ''
  rw [hw, norm_mul, norm_mul]
  exact mul_le_mul (mul_le_mul hε'' (hg w hn.1 hn.2.1 hn.2.2) (norm_nonneg _) (by positivity))
    hQ'' (norm_nonneg _) (by positivity)

/-- Regularity of the fully cleared Z-function on a closed strip: the Euler polynomial clears the
finite poles, and the clearing polynomial the remaining poles of bounded height. -/
private theorem decay_cleared_order_nonneg (χ : PontryaginDual Jₛ) (η : U)
    (h : ideleClassNormTwist η 0 ∈ unramifiedOutside F S)
    (he : sIdeleRestriction F S ⟨ideleClassNormTwist η 0,h⟩ = chart(χ) 0) (a b T : ℝ)
    (hT : ∀ (f : Tests) (z : ℂ), a ≤ z.re → T < |z.im| →
      0 ≤ meromorphicOrderAt (fun z ↦ Poly(η,z) * Zc(f,χ,z)) z)
    (R : Finset ℂ) (hR : ∀ z : ℂ, z.re ∈ Icc a b → |z.im| ≤ T →
      meromorphicOrderAt (fun z ↦ sLocalRhoFactor (chart(χ) z)) z < 0 → z ∈ R)
    (f : Tests) (z : ℂ) (hz : z.re ∈ Icc a b) :
    0 ≤ meromorphicOrderAt (fun z ↦ (decay_clearingPolynomial R
      (Fintype.card (InfinitePlace F) + Fintype.card S)).eval z *
        sLocalFiniteEulerClearing χ z * Zc(f,χ,z)) z := by
  set M := Fintype.card (InfinitePlace F) + Fintype.card S
  set P := decay_clearingPolynomial R M
  have hfun : (fun z ↦ P.eval z * sLocalFiniteEulerClearing χ z * Zc(f,χ,z)) =
      fun z ↦ P.eval z * (Poly(η,z) * Zc(f,χ,z)) := by
    funext w
    rw [sLocalFiniteEulerClearing_eq_lift χ η h he, mul_assoc]
  have hPa : AnalyticAt ℂ (fun z ↦ P.eval z) z := P.differentiable.analyticAt z
  have hPoly : AnalyticAt ℂ (fun z ↦ Poly(η,z)) z := (decay_poly_differentiable η).analyticAt z
  have hZm : MeromorphicAt (fun z ↦ Zc(f,χ,z)) z :=
    (sLocalIdelicZFunction_meromorphic f χ (mem_univ z)).meromorphicAt
  rw [hfun, show (fun z ↦ P.eval z * (Poly(η,z) * Zc(f,χ,z))) =
      (fun z ↦ P.eval z) * ((fun z ↦ Poly(η,z)) * (fun z ↦ Zc(f,χ,z))) from rfl,
    meromorphicOrderAt_mul hPa.meromorphicAt (hPoly.meromorphicAt.mul hZm)]
  by_cases him : T < |z.im|
  · exact add_nonneg hPa.meromorphicOrderAt_nonneg (hT f z hz.1 him)
  push Not at him
  rw [meromorphicOrderAt_mul hPoly.meromorphicAt hZm]
  by_cases hρ : meromorphicOrderAt (fun z ↦ sLocalRhoFactor (chart(χ) z)) z < 0
  · have hP := decay_clearingPolynomial_order_ge (hR z hz him hρ) M
    have hZ : meromorphicOrderAt (fun z ↦ sLocalRhoFactor (chart(χ) z)) z ≤
        meromorphicOrderAt (fun z ↦ Zc(f,χ,z)) z := by
      have := sLocalIdelicZFunction_poles f χ z
      rwa [min_eq_right hρ.le] at this
    have hlow := (sLocalRhoFactor_order_ge χ z).trans hZ
    have hsum := add_le_add hP (add_le_add hPoly.meromorphicOrderAt_nonneg hlow)
    rw [zero_add, ← WithTop.coe_add, add_neg_cancel, WithTop.coe_zero] at hsum
    exact hsum
  · push Not at hρ
    exact add_nonneg hPa.meromorphicOrderAt_nonneg (add_nonneg hPoly.meromorphicOrderAt_nonneg
      (sLocalIdelicZFunction_order_nonneg_of_rho χ f hρ))

/-- A function meromorphic on `ℂ` and regular on a closed strip, with a bound at large height off a
discrete set, is bounded on the strip at its points of continuity. -/
private theorem decay_strip_bound {g : ℂ → ℂ} (hg : MeromorphicOn g univ) {a b : ℝ}
    (hord : ∀ z : ℂ, z.re ∈ Icc a b → 0 ≤ meromorphicOrderAt g z) (N : ℕ) {C T : ℝ}
    (hhigh : ∀ᶠ z : ℂ in codiscrete ℂ, z.re ∈ Icc (a-1) (b+1) → T ≤ |z.im| →
      ‖z‖ ^ N * ‖g z‖ ≤ C) :
    ∃ D : ℝ, ∀ z : ℂ, z.re ∈ Icc a b → ContinuousAt g z → ‖z‖ ^ N * ‖g z‖ ≤ D := by
  let G := toMeromorphicNFOn g univ
  have hGa (z : ℂ) (hz : z.re ∈ Icc a b) : AnalyticAt ℂ G z := by
    apply (meromorphicNFOn_toMeromorphicNFOn g univ (mem_univ z)
      ).meromorphicOrderAt_nonneg_iff_analyticAt.mp
    rw [meromorphicOrderAt_toMeromorphicNFOn hg (mem_univ z)]
    exact hord z hz
  let H := |T| + 1
  let K : Set ℂ := (Icc a b) ×ℂ (Icc (-H) H)
  have hK : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  have hcont : ContinuousOn (fun z ↦ ‖z‖ ^ N * ‖G z‖) K := by
    intro z hz
    exact ((continuous_norm.pow N).continuousAt.mul
      (hGa z hz.1).continuousAt.norm).continuousWithinAt
  obtain ⟨D₁, hD₁⟩ := hK.bddAbove_image hcont
  refine ⟨max D₁ C, fun z hz hgz ↦ ?_⟩
  have hGg : G z = g z := by
    refine tendsto_nhds_unique (l := 𝓝[≠] z)
      ((hGa z hz).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
    exact (hgz.tendsto.mono_left nhdsWithin_le_nhds).congr'
      (hg.toMeromorphicNFOn_eq_self_on_nhdsNE (mem_univ z)).symm
  by_cases hH : |z.im| ≤ H
  · have hzK : z ∈ K := ⟨hz, abs_le.mp hH⟩
    rw [← hGg]
    exact (hD₁ (mem_image_of_mem _ hzK)).trans (le_max_left _ _)
  push Not at hH
  have hTz : T < |z.im| := by linarith [le_abs_self T]
  have hc : ContinuousAt (fun w ↦ ‖w‖ ^ N * ‖g w‖) z :=
    (continuous_norm.pow N).continuousAt.mul hgz.norm
  have hnear : ∀ᶠ w in 𝓝 z, w.re ∈ Icc (a-1) (b+1) ∧ T ≤ |w.im| := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (show a - 1 < z.re by linarith [hz.1]),
      (isOpen_lt Complex.continuous_re continuous_const).mem_nhds
        (show z.re < b + 1 by linarith [hz.2]),
      (isOpen_lt continuous_const Complex.continuous_im.abs).mem_nhds hTz] with w h1 h2 h3
    exact ⟨⟨le_of_lt h1, le_of_lt h2⟩, le_of_lt h3⟩
  have hb : ∀ᶠ w in 𝓝[≠] z, ‖w‖ ^ N * ‖g w‖ ≤ C := by
    filter_upwards [hhigh.filter_mono (nhdsNE_le_codiscrete z), nhdsWithin_le_nhds hnear]
      with w hw hn
    exact hw hn.1 hn.2
  exact (le_of_tendsto (hc.tendsto.mono_left nhdsWithin_le_nhds) hb).trans (le_max_right _ _)

/-- Pointwise cleared decay, with one clearing polynomial for all tests. -/
theorem sLocalClearedDecay_pointwise (χ : PontryaginDual Jₛ) (a b : ℝ) :
    ∃ P : Polynomial ℂ, P ≠ 0 ∧
      (∀ z : ℂ, P.IsRoot z → meromorphicOrderAt (fun z ↦ sLocalRhoFactor (chart(χ) z)) z < 0) ∧
      ∀ (f : Tests) (N : ℕ), ∃ C : ℝ, ∀ z : ℂ, z.re ∈ Icc a b →
        0 ≤ meromorphicOrderAt (fun z ↦ Zc(f,χ,z)) z →
        ‖z‖ ^ N * ‖P.eval z * sLocalFiniteEulerClearing χ z * Zc(f,χ,z)‖ ≤ C := by
  classical
  obtain ⟨η, h, he, _⟩ := sLocal_character_extension χ
  obtain ⟨T, hT⟩ := decay_order_nonneg_high χ η h he a
  let K : Set ℂ := (Icc a b) ×ℂ (Icc (-T) T)
  have hK : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  have hfin := sLocalRhoFactor_poles_finite_of_isCompact χ hK
  let R := hfin.toFinset
  let M := Fintype.card (InfinitePlace F) + Fintype.card S
  have hR : ∀ z : ℂ, z.re ∈ Icc a b → |z.im| ≤ T →
      meromorphicOrderAt (fun z ↦ sLocalRhoFactor (chart(χ) z)) z < 0 → z ∈ R :=
    fun z hz him hρ ↦ hfin.mem_toFinset.mpr ⟨⟨hz, abs_le.mp him⟩, hρ⟩
  refine ⟨decay_clearingPolynomial R M, decay_clearingPolynomial_ne_zero R M, fun z hz ↦ ?_,
    fun f N ↦ ?_⟩
  · exact (hfin.mem_toFinset.mp (decay_mem_of_isRoot_clearingPolynomial hz)).2
  set P := decay_clearingPolynomial R M
  let g : ℂ → ℂ := fun z ↦ P.eval z * sLocalFiniteEulerClearing χ z * Zc(f,χ,z)
  have hEd := sLocalFiniteEulerClearing_differentiable χ
  have hg : MeromorphicOn g univ := fun z _ ↦
    ((P.differentiable.mul hEd).analyticAt z).meromorphicAt.mul
      (sLocalIdelicZFunction_meromorphic f χ (mem_univ z)).meromorphicAt
  have hord := decay_cleared_order_nonneg χ η h he a b T hT R hR f
  let d := P.natDegree
  let KP := ∑ i ∈ Finset.range (d + 1), ‖P.coeff i‖
  obtain ⟨C', T', hC'⟩ := decay_cleared_height χ η h he f a b (N + d)
  have hhigh : ∀ᶠ z : ℂ in codiscrete ℂ, z.re ∈ Icc (a-1) (b+1) → max T' 1 ≤ |z.im| →
      ‖z‖ ^ N * ‖g z‖ ≤ KP * C' := by
    filter_upwards [hC'] with z hz hre him
    have h1 : 1 ≤ ‖z‖ := ((le_max_right _ _).trans him).trans (Complex.abs_im_le_norm z)
    have hb := hz hre ((le_max_left _ _).trans him)
    have hPb := polynomial_norm_eval_le_of_one_le_norm P h1
    have hg' : ‖g z‖ = ‖P.eval z‖ * ‖Poly(η,z) * Zc(f,χ,z)‖ := by
      simp only [g, sLocalFiniteEulerClearing_eq_lift χ η h he, mul_assoc, norm_mul]
    rw [hg', pow_add] at *
    calc ‖z‖ ^ N * (‖P.eval z‖ * ‖Poly(η,z) * Zc(f,χ,z)‖)
        ≤ ‖z‖ ^ N * ((KP * ‖z‖ ^ d) * ‖Poly(η,z) * Zc(f,χ,z)‖) := by gcongr
      _ = KP * (‖z‖ ^ N * ‖z‖ ^ d * ‖Poly(η,z) * Zc(f,χ,z)‖) := by ring
      _ ≤ KP * C' := by gcongr
  obtain ⟨D, hD⟩ := decay_strip_bound hg hord N hhigh
  refine ⟨D, fun z hz hreg ↦ hD z hz ?_⟩
  exact ((P.differentiable.continuous.continuousAt.mul hEd.continuous.continuousAt).mul
    (sLocalIdelicZFunction_analyticAt_of_order_nonneg χ f hreg).continuousAt)

/-- Cleared decay for one test. It generalizes `sLocalIdelicZFunction_cleared_strips` (which
assumes an entire Z-function) to every test: clear the finitely many archimedean poles of the
strip with a polynomial and the finite ones with `sLocalFiniteEulerClearing`. -/
theorem sLocalClearedDecay_singleton (χ : PontryaginDual Jₛ) (a b : ℝ) (f : Tests) :
    SLocalClearedDecay χ a b {f} := by
  obtain ⟨P, hP0, hProot, hbound⟩ := sLocalClearedDecay_pointwise χ a b
  refine ⟨P, hP0, hProot, fun N ↦ ?_⟩
  obtain ⟨C, hC⟩ := hbound f N
  exact ⟨C, fun g hg ↦ by rw [mem_singleton_iff.mp hg]; exact hC⟩

/-- Evaluation of the Z-function at a regular point of the correcting factor is a continuous
linear functional on tests. (After the private `sLocalZ_chart_evalCLM` of Ch05 §1.) -/
theorem sLocalIdelicZFunction_evalCLM (χ : PontryaginDual Jₛ) {s : ℂ}
    (hs : 0 ≤ meromorphicOrderAt (fun z ↦ sLocalRhoFactor (chart(χ) z)) s) :
    ∃ L : Tests →L[ℂ] ℂ, ∀ f, L f = Zc(f,χ,s) := by
  classical
  let : BarrelledSpace ℂ Tests := (sAdeleSchwartz_montel F S).1
  let ρ := fun z ↦ sLocalRhoFactor (chart(χ) z)
  let V := {z : ℂ | 0 ≤ meromorphicOrderAt ρ z}
  have hr : Meromorphic ρ := sLocalRhoFactor_meromorphic χ
  have hV : IsOpen V := by
    refine isOpen_iff_mem_nhds.mpr fun z hz ↦ ?_
    rw [← nhdsNE_sup_pure z, Filter.mem_sup]
    exact ⟨(hr z).eventually_analyticAt.mono fun _ ha ↦ ha.meromorphicOrderAt_nonneg, hz⟩
  have ha : {z | AnalyticAt ℂ ρ z} ⊆ V := fun ⦃_⦄ hz ↦ hz.meromorphicOrderAt_nonneg
  have hb : Vᶜ.Countable := hr.countable_compl_analyticAt.mono (Set.compl_subset_compl.mpr ha)
  have hcon : IsPreconnected V := by
    simpa only [compl_compl] using (hb.isConnected_compl_of_one_lt_rank
      (Complex.rank_real_complex ▸ Nat.one_lt_ofNat)).isPreconnected
  have hpos : ∀ᶠ z : ℂ in 𝓝 1, 0 < z.re :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
  have hright (z : ℂ) (hz : 0 < z.re) : ∃ L : Tests →L[ℂ] ℂ, ∀ f, L f = Zc(f,χ,z) := by
    have hd : ∃ (ψ : PontryaginDual Jₛ), ∃ t ∈ Complex.re ⁻¹' Ioi (0 : ℝ),
        chart(χ) z = chart(ψ) t := ⟨χ, z, hz, rfl⟩
    have h := sLocalIdelicZetaIntegral_tempered (chart(χ) z) hd
    exact ⟨h.choose, fun f ↦ (h.choose_spec f).trans (sLocalIdelicZFunction_eq_integral f hd).symm⟩
  exact exists_continuousLinearMap_of_analytic_continuation
    (fun f : Tests ↦ fun z ↦ Zc(f,χ,z)) hV hcon
    (fun f z hz ↦ sLocalIdelicZFunction_analyticAt_of_order_nonneg χ f
      (sLocalIdelicZFunction_order_nonneg_of_rho χ f hz))
    (b := 1) (sLocalRhoFactor_analyticAt_of_re_pos χ (by norm_num)).meromorphicOrderAt_nonneg
    (hpos.mono fun _ ↦ hright _) hs

/-- Paper: Theorem 7.1.2.3, pp. 322–323, "uniformly on bounded sets". A clearing polynomial `P`
with pointwise cleared decay on `a - 1 ≤ Re ≤ b + 1` gives cleared decay on `a ≤ Re ≤ b` that is
uniform on every von Neumann bounded set of tests, with the same `P`. -/
theorem sLocalClearedDecay_of_isVonNBounded_of_pointwise (χ : PontryaginDual Jₛ) (a b : ℝ)
    (P : Polynomial ℂ)
    (hbound : ∀ (f : Tests) (N : ℕ), ∃ C : ℝ, ∀ z : ℂ, z.re ∈ Icc (a-1) (b+1) →
      0 ≤ meromorphicOrderAt (fun z ↦ Zc(f,χ,z)) z →
      ‖z‖ ^ N * ‖P.eval z * sLocalFiniteEulerClearing χ z * Zc(f,χ,z)‖ ≤ C)
    (B : Set Tests) (hB : Bornology.IsVonNBounded ℂ B) (N : ℕ) :
    ∃ C : ℝ, ∀ f ∈ B, ∀ z : ℂ, z.re ∈ Icc a b →
      0 ≤ meromorphicOrderAt (fun z ↦ Zc(f,χ,z)) z →
      ‖z‖ ^ N * ‖P.eval z * sLocalFiniteEulerClearing χ z * Zc(f,χ,z)‖ ≤ C := by
  classical
  let : BarrelledSpace ℂ Tests := (sAdeleSchwartz_montel F S).1
  let ρ := fun z ↦ sLocalRhoFactor (chart(χ) z)
  let I := {z : ℂ // z.re ∈ Icc (a-1) (b+1) ∧ 0 ≤ meromorphicOrderAt ρ z}
  have hL : ∀ z : I, ∃ L : Tests →L[ℂ] ℂ, ∀ f, L f = Zc(f,χ,z.1) :=
    fun z ↦ sLocalIdelicZFunction_evalCLM χ z.2.2
  choose L hL using hL
  let c : I → ℂ := fun z ↦ ((‖z.1‖ ^ N : ℝ) : ℂ) * (P.eval z.1 * sLocalFiniteEulerClearing χ z.1)
  let Λ : I → Tests →L[ℂ] ℂ := fun z ↦ c z • L z
  let p : I → Seminorm ℂ Tests := fun z ↦ (normSeminorm ℂ ℂ).comp (Λ z : Tests →ₗ[ℂ] ℂ)
  have hp_apply (z : I) (f : Tests) : p z f =
      ‖z.1‖ ^ N * ‖P.eval z.1 * sLocalFiniteEulerClearing χ z.1 * Zc(f,χ,z.1)‖ := by
    change ‖c z * L z f‖ = _
    simp only [c, hL, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_pow, abs_norm]
    ring
  have hpc (z : I) : Continuous (p z) := by
    change Continuous fun f ↦ ‖Λ z f‖
    exact continuous_norm.comp (Λ z).continuous
  have hbdd : BddAbove (range p) := by
    rw [Seminorm.bddAbove_range_iff]
    intro f
    obtain ⟨C, hC⟩ := hbound f N
    refine ⟨C, ?_⟩
    rintro _ ⟨z, rfl⟩
    change p z f ≤ C
    rw [hp_apply]
    exact hC z.1 z.2.1 (sLocalIdelicZFunction_order_nonneg_of_rho χ f z.2.2)
  have hq := Seminorm.continuous_iSup p hpc hbdd
  rw [← Seminorm.coe_iSup_eq hbdd] at hq
  obtain ⟨C₀, hC₀⟩ := seminorm_exists_bound_of_isVonNBounded _ hq hB
  refine ⟨C₀, fun f hf z hz hreg ↦ ?_⟩
  have hle (w : I) : p w f ≤ C₀ := by
    refine le_trans ?_ (hC₀ f hf)
    rw [Seminorm.coe_iSup_eq hbdd, iSup_apply]
    exact le_ciSup (Seminorm.bddAbove_range_iff.mp hbdd f) w
  have hcont : ContinuousAt (fun w ↦ ‖w‖ ^ N *
      ‖P.eval w * sLocalFiniteEulerClearing χ w * Zc(f,χ,w)‖) z :=
    (continuous_norm.pow N).continuousAt.mul
      (((P.differentiable.continuous.continuousAt.mul
        (sLocalFiniteEulerClearing_differentiable χ).continuous.continuousAt).mul
        (sLocalIdelicZFunction_analyticAt_of_order_nonneg χ f hreg).continuousAt).norm)
  have hre : ∀ᶠ w in 𝓝 z, w.re ∈ Icc (a-1) (b+1) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (show a - 1 < z.re by linarith [hz.1]),
      (isOpen_lt Complex.continuous_re continuous_const).mem_nhds
        (show z.re < b + 1 by linarith [hz.2])] with w h1 h2
    exact ⟨le_of_lt h1, le_of_lt h2⟩
  have hev : ∀ᶠ w in 𝓝[≠] z, ‖w‖ ^ N *
      ‖P.eval w * sLocalFiniteEulerClearing χ w * Zc(f,χ,w)‖ ≤ C₀ := by
    filter_upwards [(sLocalRhoFactor_meromorphic χ z).eventually_analyticAt,
      nhdsWithin_le_nhds hre] with w hw hwr
    have h := hle ⟨w, hwr, hw.meromorphicOrderAt_nonneg⟩
    rwa [hp_apply] at h
  exact le_of_tendsto (hcont.tendsto.mono_left nhdsWithin_le_nhds) hev

/-- The cleared decay is uniform on every von Neumann bounded
set of tests (Theorem 7.1.2.3, pp. 322–323, "uniformly on bounded sets"). -/
theorem sLocalClearedDecay_of_isVonNBounded (χ : PontryaginDual Jₛ) (a b : ℝ) (B : Set Tests)
    (hB : Bornology.IsVonNBounded ℂ B) :
    SLocalClearedDecay χ a b B := by
  obtain ⟨P, hP0, hProot, hbound⟩ := sLocalClearedDecay_pointwise χ (a-1) (b+1)
  exact ⟨P, hP0, hProot, sLocalClearedDecay_of_isVonNBounded_of_pointwise χ a b P hbound B hB⟩

end ClearedDecay

end Sep

end RiemannMasullo.Isolated
