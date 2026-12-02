module

public import RiemannMasullo.Ch12_TraceGeometric.Sec4_FiniteAngularDecomposition
public import RiemannMasullo.Ch10_TraceSpectral.Sec3_TraceClass

/-!
# Homogeneous tests with positive strip trace

A strip quotient trace with positive real part detects at least one of the finite
angular components of a degree-one test. Independence of characters on norm
fibers keeps the norm support of this component inside the original one.
-/

open Function Set Filter Topology IsDedekindDomain NumberField MeasureTheory
open scoped BigOperators NNReal NumberField.AdeleRing

public noncomputable section

namespace RiemannMasullo

set_option quotPrecheck false
set_option maxSynthPendingDepth 8

variable {F : Type*} [Field F] [NumberField F]
local notation "V" => HeightOneSpectrum (𝓞 F)
local notation "C𝔽" => IdeleClassGroup (𝓞 F) F
local notation "C₁" => (ideleClassNorm F).ker
local notation "strip(" hα ")" => (neg_nonpos.mpr hα |>.trans hα)
attribute [local instance] instIdeleClassT2Sec1 instIdeleClassLocallyCompactSec1
  instSIdeleLocallyCompactSec1 instSIdeleQuotientT2Sec1 instSIdeleQuotientLocallyCompactSec1

local instance instSIdeleT2AngularTrace (S : Finset V) : T2Space (SAdeleRing F S)ˣ :=
  (sIdeleGroup_description F S).2.1

/-- Distinct angular characters cannot cancel identically on a norm fiber.
Consequently every homogeneous summand has topological support in the norm
saturation of the support of the original test. -/
private theorem tsupport_angularComponent_subset_norm
    {ι : Type*} [Fintype ι] (χ : ι → PontryaginDual C₁) (hi : Injective χ)
    (φ : BruhatCompactSupport C𝔽) (φj : ι → BruhatCompactSupport C𝔽)
    (hsum : ∑ j, φj j = φ)
    (hh : ∀ j (x : C𝔽) (k : C₁), (φj j).val (x * k.val) = (χ j k : ℂ)⁻¹ * (φj j).val x)
    (j : ι) : tsupport (φj j).val ⊆ ideleClassNorm F ⁻¹' (ideleClassNorm F '' tsupport φ.val) := by
  classical
  let c (i : ι) : C₁ →* ℂ := Circle.coeHom.comp ((χ i)⁻¹).toMonoidHom
  have hc : Injective c := by
    intro i j h
    apply hi
    apply inv_injective
    ext k
    exact congrArg (fun t : C₁ →* ℂ ↦ t k) h
  have hlin := (linearIndependent_monoidHom C₁ ℂ).comp c hc
  have hN := (isProperMap_ideleClassNorm F).continuous
  apply closure_minimal _ (((show HasCompactSupport φ.val from φ.property.2).image hN).isClosed.preimage hN)
  intro x hx
  by_contra he
  have hn (k : C₁) : φ.val (x * k.val) = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hk
    exact he ⟨_, hk, by rw [map_mul, k.property, mul_one]⟩
  let a (i : ι) := (φj i).val x
  have hz : ∑ i, a i • ((c i : C₁ →* ℂ) : C₁ → ℂ) = 0 := by
    funext k
    have hv := congrArg (fun v : BruhatCompactSupport C𝔽 ↦ v.val (x * k.val)) hsum
    let ev : BruhatCompactSupport C𝔽 →ₗ[ℂ] ℂ :=
      { toFun := fun f ↦ f.val (x * k.val), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have ht : ∑ i, ev (φj i) = 0 := (map_sum ev φj Finset.univ).symm.trans (hv.trans (hn k))
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    apply Eq.trans _ ht
    apply Finset.sum_congr rfl
    intro i _
    change (φj i).val x * ((χ i k)⁻¹ : Circle) = (φj i).val (x * k.val)
    simp [hh, mul_comm]
  exact hx ((Fintype.linearIndependent_iff.mp hlin a hz) j)

local notation "I(" S ")" => (SAdeleRing F S)ˣ
local notation "J(" S ")" => SIdeleQuotient F S
local notation "K(" S ")" => (sIdeleQuotientNorm F S).ker
local notation "atS(" S ")" => ((QuotientGroup.mk' _).comp (sIdeleInsertion F S) : I(S) →* C𝔽)
local notation "H(" a "," hα "," hs ")" => spectralSobolevQuotient F a strip(hα) hs

set_option maxHeartbeats 1000000 in
/-- Paper: Theorem 12.4.1.1, p. 515. On a fixed strip, a test with positive real
quotient trace in degree one has a homogeneous summand with positive real quotient
trace. Its norm support is contained in the original norm support. At every
sufficiently large finite stage it has matching homogeneous restriction and lift. -/
theorem eventually_exists_homogeneousTest_positive_stripTrace
    (hF : Module.finrank ℚ F = 1) (a : ℝ) {α s : ℝ} (hα : 0 ≤ α) (hs : 0 ≤ s)
    (φ : BruhatCompactSupport C𝔽) (T : nuclearEndomorphisms H(a, hα, hs))
    (hT : T.val = spectralConvolution (F := F) a strip(hα) hs φ) (hpos : 0 < (hilbertTrace T).re) :
    ∀ᶠ S : Finset V in atTop,
      ∃ (ψ : BruhatCompactSupport C𝔽) (Φ : BruhatCompactSupport J(S)) (f : BruhatCompactSupport I(S))
        (χ : PontryaginDual K(S)) (π : C₁ →ₜ* K(S)),
        Surjective π ∧ (∀ x ∈ tsupport ψ.val, ideleClassNorm F x ∈ ideleClassNorm F '' tsupport φ.val) ∧
        (∀ (k : outsideIntegralIdeleUnits F S) (x : C𝔽), ψ.val (QuotientGroup.mk k.val * x) = ψ.val x) ∧
        (∀ (x : C𝔽) (k : C₁), ψ.val (x * k.val) = (χ (π k) : ℂ)⁻¹ * ψ.val x) ∧
        (∀ x : I(S), Φ.val (QuotientGroup.mk x) = ψ.val (atS(S) x)) ∧
        (∀ x : I(S), HasSum (fun ξ : sProjectedDiagonal F S ↦ f.val (ξ.val * x)) (Φ.val (QuotientGroup.mk x))) ∧
        (∀ (x : J(S)) (k : K(S)), Φ.val (x * k.val) = (χ k : ℂ)⁻¹ * Φ.val x) ∧
        ∃ Tψ : nuclearEndomorphisms H(a, hα, hs),
          Tψ.val = spectralConvolution (F := F) a strip(hα) hs ψ ∧ 0 < (hilbertTrace Tψ).re := by
  classical
  let A := (spectralConvolution_isLinear (F := F) a strip(hα) hs).mk'
    (spectralConvolution (F := F) a strip(hα) hs)
  let N := A.codRestrict (nuclearEndomorphisms H(a, hα, hs))
    (spectralStripConvolution_nuclear_of_summable_clusterTraceNorms (F := F) a hα hs)
  obtain ⟨tr, htr⟩ := hilbertTrace_linear (H := H(a, hα, hs))
  let L := tr.comp N
  have he : N φ = T := Subtype.ext hT.symm
  have hp : 0 < (L φ).re := by
    change 0 < (tr (N φ)).re
    rwa [he, htr]
  filter_upwards [eventually_sLocalTrace_finiteAngularDecomposition hF φ] with S hS
  obtain ⟨ι, _, χ, φj, Φj, fj, hi, hsum, hout, hshared, hlift, hlocal, π, hπ, hglobal⟩ := hS
  have hsum' : ∑ j, (L (φj j)).re = (L φ).re := by
    rw [← Complex.re_sum, ← map_sum, hsum]
  obtain ⟨j, hj⟩ : ∃ j, 0 < (L (φj j)).re := by
    by_contra! h
    exact hp.not_ge (hsum' ▸ Finset.sum_nonpos (fun j _ ↦ h j))
  have hi' : Injective (fun j ↦ (χ j).comp π) := by
    intro i j h
    exact hi (ContinuousMonoidHom.ext fun k ↦ by
      obtain ⟨g, rfl⟩ := hπ k
      exact congrArg (fun q : PontryaginDual C₁ ↦ q g) h)
  refine ⟨φj j, Φj j, fj j, χ j, π, hπ,
    fun x hx ↦ tsupport_angularComponent_subset_norm _ hi' φ φj hsum hglobal j hx,
    hout j, hglobal j, hshared j, hlift j, hlocal j, N (φj j), rfl, ?_⟩
  exact (htr (N (φj j))) ▸ hj

end RiemannMasullo
