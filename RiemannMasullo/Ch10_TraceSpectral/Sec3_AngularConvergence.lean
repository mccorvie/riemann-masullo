module

public import RiemannMasullo.Ch10_TraceSpectral.Sec3_AngularTrace
import RiemannMasullo.AppD_SchwartzBruhat.Sec1d
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Angular Fourier series of compact Bruhat tests

Fourier inversion on the angular fibers gives a summable uniform majorant for
each invariant derivative of the angular projections. In an elementary quotient
these estimates give convergence in the Schwartz topology. All projections of
one test share a compact support and period group, so the Fourier series
converges in the strict LF topology of compact tests. The quotient comparison
applies to the global and S-local angular characters in §12.4, p. 515.
-/

public noncomputable section

open Classical Filter Function MeasureTheory Set Topology TopologicalSpace
open scoped ENNReal NNReal Pointwise BigOperators

namespace RiemannMasullo

set_option quotPrecheck false

section

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [hT2 : T2Space G] [hLC : LocallyCompactSpace G] [hSC : SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (m : G →ₜ* ℝ≥0ˣ) (hm : IsModulation m)
  (ν : Measure m.toMonoidHom.ker) [ν.IsHaarMeasure]
local notation "K" => m.toMonoidHom.ker
local notation "P(" ω "," f ")" => bruhatCompactAngularProjection m hm ν ω f
local notation "res" => PontryaginDual.map (⟨Subgroup.subtype m.toMonoidHom.ker, continuous_subtype_val⟩ : K →ₜ* G)
local instance instDualMeasurableAngularNormal : MeasurableSpace (PontryaginDual G) := borel _
local instance instDualBorelAngularNormal : BorelSpace (PontryaginDual G) := ⟨rfl⟩
variable (μ : Measure G) [μ.IsHaarMeasure]

/-- An invariant differential operator is local: its output vanishes off the
topological support of its input, including for noncompact smooth functions. -/
theorem bruhatDiff_tsupport_subset (D : bruhatDiffAlgebra G) (f : bruhatSmoothSubmodule (G := G)) :
    tsupport (D.val f).val ⊆ tsupport f.val := by
  apply Algebra.adjoin_induction (s := range (bruhatFirstOrder (G := G)))
    (p := fun A _ ↦ ∀ u : bruhatSmoothSubmodule (G := G), tsupport (A u).val ⊆ tsupport u.val)
    ?_ ?_ ?_ ?_ D.property f
  · rintro _ ⟨a, rfl⟩ u
    apply closure_minimal _ (isClosed_tsupport _)
    intro x hx
    by_contra h
    apply hx
    rw [bruhatFirstOrder_apply, bruhatDirectionalDeriv]
    let t (r : ℝ) := x * a (Multiplicative.ofAdd r)
    have ht : Continuous t := continuous_const.mul (a.continuous.comp continuous_ofAdd)
    apply deriv_of_notMem_tsupport
    intro hy
    exact h (by simpa [t] using tsupport_comp_subset_preimage u.val ht hy)
  · intro c u
    apply closure_minimal _ (isClosed_tsupport _)
    intro x hx
    by_contra h
    apply hx
    change c * u.val x = 0
    rw [image_eq_zero_of_notMem_tsupport h, mul_zero]
  · intro A B _ _ hA hB u
    apply closure_minimal _ (isClosed_tsupport _)
    intro x hx
    by_contra h
    apply hx
    change (A u).val x + (B u).val x = 0
    rw [image_eq_zero_of_notMem_tsupport fun hx ↦ h (hA u hx),
      image_eq_zero_of_notMem_tsupport fun hx ↦ h (hB u hx), add_zero]
  · intro A B _ _ hA hB u
    exact (hA (B u)).trans (hB u)

private theorem angularProjection_lcaFourier (φ : BruhatCompactSupport G) (ω : PontryaginDual K)
    (γ : PontryaginDual G) :
    lcaFourier μ (P(ω,φ)).val γ = if ω = (res γ)⁻¹ then lcaFourier μ φ.val γ else 0 := by
  let ξ := (⟨Circle.coeHom, continuous_subtype_val⟩ : Circle →ₜ* ℂ).comp γ⁻¹
  have he (x : G) : ξ x = star (γ x : ℂ) := Circle.coe_inv_eq_conj _
  simpa only [lcaFourier, he] using bruhatCompactAngularProjection_integral_mul
    m hm ν μ ω (res γ)⁻¹ ξ (fun _ ↦ rfl) φ

include hm hT2 hLC hSC in
/-- Uniformly dominated Fourier inversion along a partition of the dual. -/
private theorem normal_angular_fibers (μd : Measure (PontryaginDual G))
    (p : PontryaginDual G → PontryaginDual K) (hp : Continuous p)
    (c : PontryaginDual G → ℂ) (hc : Integrable c μd)
    (v : PontryaginDual K → G → ℂ) (f : G → ℂ)
    (hv : ∀ ω x, v ω x = ∫ γ in p ⁻¹' {ω}, c γ * (γ x : ℂ) ∂μd)
    (hf : ∀ x, f x = ∫ γ, c γ * (γ x : ℂ) ∂μd) :
    ∃ b : PontryaginDual K → ℝ, Summable b ∧ (∀ ω x, ‖v ω x‖ ≤ b ω) ∧
      (∀ x, HasSum (fun ω ↦ v ω x) (f x)) ∧
      TendstoUniformly (fun E : Finset (PontryaginDual K) ↦ fun x ↦ ∑ ω ∈ E, v ω x) f atTop := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hm.isCompact_ker
  let : LocallyCompactSpace K := hm.isCompact_ker.isClosed.locallyCompactSpace
  let : SecondCountableTopology K := TopologicalSpace.Subtype.secondCountableTopology (K : Set G)
  let : SecondCountableTopology Circle := inferInstanceAs (SecondCountableTopology (Metric.sphere (0 : ℂ) 1))
  let : SecondCountableTopology (PontryaginDual K) :=
    (ContinuousMonoidHom.isEmbedding_toContinuousMap K Circle).secondCountableTopology
  let : Countable (PontryaginDual K) := countable_of_Lindelof_of_discrete
  let S (ω : PontryaginDual K) := p ⁻¹' {ω}
  have hS (ω : PontryaginDual K) : MeasurableSet (S ω) := (isClosed_singleton.preimage hp).measurableSet
  have hd : Pairwise (Disjoint on S) := fun i j hij ↦ (Set.disjoint_singleton.mpr hij).preimage p
  have hu : ⋃ ω, S ω = univ := eq_univ_of_forall fun γ ↦ mem_iUnion.mpr ⟨p γ, rfl⟩
  let b ω := ∫ γ in S ω, ‖c γ‖ ∂μd
  have hb : Summable b := (hasSum_integral_iUnion hS hd hc.norm.integrableOn).summable
  have hbound (ω x) : ‖v ω x‖ ≤ b ω := by
    rw [hv]
    simpa [b, S, norm_mul] using
      (norm_integral_le_integral_norm (μ := μd.restrict (S ω)) (fun γ ↦ c γ * (γ x : ℂ)))
  have hs (x : G) : HasSum (fun ω ↦ v ω x) (f x) := by
    have hc' : Continuous (fun γ : PontryaginDual G ↦ (γ x : ℂ)) :=
      continuous_subtype_val.comp (pontryaginDual_eval (G := G) x).continuous
    have hint := hc.mul_bdd (c := 1) hc'.aestronglyMeasurable (.of_forall fun γ ↦ (Circle.norm_coe _).le)
    have ht := hasSum_integral_iUnion hS hd hint.integrableOn
    rw [hu, Measure.restrict_univ] at ht
    simpa only [hv, hf, S] using ht
  refine ⟨b, hb, hbound, hs, ?_⟩
  convert tendstoUniformly_tsum hb hbound using 1
  funext x
  exact (hs x).tsum_eq.symm

local notation "d(" D "," f ")" => ((D : bruhatDiffAlgebra G).val
  ⟨(f : BruhatCompactSupport G).val, (f : BruhatCompactSupport G).property.1⟩).val

/-- Every invariant derivative of a compact Bruhat test is the normally and uniformly
convergent sum of the same derivatives of its compact angular projections. -/
theorem bruhatCompactAngularProjection_normal_bruhatDiff
    (D : bruhatDiffAlgebra G) (φ : BruhatCompactSupport G) :
    ∃ b : PontryaginDual K → ℝ, Summable b ∧
      (∀ ω x, ‖d(D,P(ω,φ)) x‖ ≤ b ω) ∧
      (∀ x, HasSum (fun ω ↦ d(D,P(ω,φ)) x) (d(D,φ) x)) ∧
      TendstoUniformly (fun E : Finset (PontryaginDual K) ↦ fun x ↦ ∑ ω ∈ E, d(D,P(ω,φ)) x)
        d(D,φ) atTop := by
  let μ : Measure G := Measure.haar
  obtain ⟨μd, hdual, _⟩ := lcaPlancherelMeasure_existsUnique μ
  have hinv := schwartzBruhat_fourier_inversion μ μd hdual
  let : μd.IsHaarMeasure := hdual.1
  let : μd.Regular := hdual.2.1
  let p (γ : PontryaginDual G) := (res γ)⁻¹
  have hp : Continuous p := (res).continuous.inv
  have hd (ψ : BruhatCompactSupport G) :
      ∃ g : SchwartzBruhat G, g.val = d(D,ψ) ∧
        ∀ γ, lcaFourier μ g γ = bruhatDiffSymbol D γ * lcaFourier μ ψ.val γ := by
    let f : SchwartzBruhat G := ⟨ψ.val, ψ.mem_schwartz⟩
    obtain ⟨_, g, hg, _, _, h⟩ := lcaFourier_bruhatDiff μ D f
    exact ⟨g, hg, congrFun h⟩
  choose g hg hgF using hd
  let c := lcaFourier μ (g φ)
  have hc : Integrable c μd := by
    obtain ⟨T, hT⟩ := schwartzBruhat_fourier_continuousLinear μ
    exact (SchwartzBruhat.integrable μd (T (g φ))).congr (.of_forall (hT (g φ)))
  apply normal_angular_fibers m hm μd p hp c hc
  · intro ω x
    rw [← hg, ← integral_indicator ((isClosed_singleton.preimage hp).measurableSet)]
    apply (hinv (g (P(ω,φ))) x).trans
    apply integral_congr_ae (.of_forall fun γ ↦ ?_)
    rw [hgF, angularProjection_lcaFourier]
    change bruhatDiffSymbol D γ * (if ω = p γ then lcaFourier μ φ.val γ else 0) * (γ x : ℂ) =
      (p ⁻¹' {ω}).indicator (fun γ ↦ c γ * (γ x : ℂ)) γ
    by_cases h : ω = p γ
    · simp [h, c, hgF]
    · simp [h, Ne.symm h, Set.indicator]
  · intro x
    rw [← hg]
    exact hinv _ _

/-- Finite angular partial sums converge uniformly to the original compact Bruhat test. -/
theorem bruhatCompactAngularProjection_hasSum_uniformly (φ : BruhatCompactSupport G) :
    (∀ x, HasSum (fun ω : PontryaginDual K ↦ (P(ω,φ)).val x) (φ.val x)) ∧
      TendstoUniformly (fun E : Finset (PontryaginDual K) ↦ fun x ↦ ∑ ω ∈ E, (P(ω,φ)).val x)
        φ.val atTop := by
  obtain ⟨_, _, _, hs, hu⟩ := bruhatCompactAngularProjection_normal_bruhatDiff m hm ν 1 φ
  exact ⟨hs, hu⟩

end

section

variable {K L : Type*} [CommGroup K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] [T2Space K]
  [MeasurableSpace K] [BorelSpace K] [CommGroup L] [TopologicalSpace L] [IsTopologicalGroup L]
  [CompactSpace L] [T2Space L] [MeasurableSpace L] [BorelSpace L]

private theorem normalizedIntegral_map_compact_surjective (q : K →ₜ* L) (hq : Surjective q)
    (μ : Measure K) [μ.IsHaarMeasure] (ν : Measure L) [ν.IsHaarMeasure] (f : L → ℂ) (hf : Continuous f) :
    (μ.real univ)⁻¹ • (∫ x, f (q x) ∂μ) = (ν.real univ)⁻¹ • (∫ y, f y ∂ν) := by
  let ρ := μ.map q
  let : ρ.IsHaarMeasure := Measure.isHaarMeasure_map μ q.toMonoidHom q.continuous hq
    (isProperMap_iff_tendsto_cocompact.mp q.continuous.isProperMap).2
  let c := Measure.haarScalarFactor ρ ν
  have he : ρ = c • ν := Measure.isMulInvariant_eq_smul_of_compactSpace ρ ν
  have hc : (c : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr (Measure.haarScalarFactor_pos_of_isHaarMeasure ρ ν).ne'
  have hm : μ.real univ = (c : ℝ) * ν.real univ := by
    have h := congrArg (fun σ : Measure L ↦ σ.real univ) he
    have H : ρ univ = μ univ := (Measure.map_apply q.continuous.measurable MeasurableSet.univ).trans rfl
    simpa [Measure.real, H] using h
  have hi : ∫ x, f (q x) ∂μ = ∫ y, f y ∂ρ :=
    (integral_map q.continuous.aemeasurable hf.aestronglyMeasurable).symm
  rw [hi, he, integral_smul_nnreal_measure, hm]
  change ((c : ℝ) * ν.real univ)⁻¹ • ((c : ℝ) • ∫ y, f y ∂ν) = _
  rw [mul_inv_rev, mul_smul, inv_smul_smul₀ hc]

/-- A character on a compact group factors through a quotient precisely when
it is trivial on the kernel of the quotient map. -/
private theorem compactCharacter_factors (q : K →ₜ* L) (hq : Surjective q)
    (η : PontryaginDual K) (hη : q.toMonoidHom.ker ≤ η.toMonoidHom.ker) :
    ∃ ω : PontryaginDual L, ω.comp q = η := by
  let e := QuotientGroup.quotientKerEquivOfSurjective q.toMonoidHom hq
  let a := (QuotientGroup.lift q.toMonoidHom.ker η.toMonoidHom hη).comp e.symm.toMonoidHom
  have ha (k : K) : a (q k) = η k := by
    change (QuotientGroup.lift _ η.toMonoidHom hη) (e.symm (e (QuotientGroup.mk k))) = _
    rw [e.symm_apply_apply]
    rfl
  have hc : Continuous a :=
    (IsQuotientMap.of_surjective_continuous hq q.continuous).continuous_iff.mpr
      (η.continuous.congr fun k ↦ (ha k).symm)
  exact ⟨⟨a, hc⟩, ContinuousMonoidHom.ext ha⟩

end

section

variable {G J : Type*}
  [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [CommGroup J] [TopologicalSpace J] [IsTopologicalGroup J] [T2Space J] [LocallyCompactSpace J]
  [SecondCountableTopology J] [MeasurableSpace J] [BorelSpace J]
  (m : G →ₜ* ℝ≥0ˣ) (hm : IsModulation m) (n : J →ₜ* ℝ≥0ˣ) (hn : IsModulation n)
  (μ : Measure m.toMonoidHom.ker) [μ.IsHaarMeasure] (ν : Measure n.toMonoidHom.ker) [ν.IsHaarMeasure]
local notation "K" => m.toMonoidHom.ker
local notation "L" => n.toMonoidHom.ker

/-- Normalized angular projection commutes with pullback through a morphism
that is surjective on the norm-one group, for arbitrary Haar normalizations. -/
theorem bruhatCompactAngularProjection_pullback
    (p : G →ₜ* J) (q : K →ₜ* L) (hq : Surjective q) (hk : ∀ k : K, (q k).val = p k.val)
    (φ : BruhatCompactSupport G) (Φ : BruhatCompactSupport J) (hφ : ∀ x, Φ.val (p x) = φ.val x)
    (ω : PontryaginDual L) (x : G) :
    (bruhatCompactAngularProjection m hm μ (ω.comp q) φ).val x =
      (bruhatCompactAngularProjection n hn ν ω Φ).val (p x) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hm.isCompact_ker
  let : CompactSpace L := isCompact_iff_compactSpace.mp hn.isCompact_ker
  let f (z : L) := star (ω z : ℂ) * Φ.val (z.val⁻¹ * p x)
  have hc : Continuous f := by
    exact (continuous_subtype_val.comp ω.continuous).star.mul
      ((schwartzBruhat_continuous (⟨Φ.val, Φ.mem_schwartz⟩ : SchwartzBruhat J)).comp
        (continuous_subtype_val.inv.mul continuous_const))
  rw [bruhatCompactAngularProjection_apply m hm μ (ω.comp q) φ x,
    bruhatCompactAngularProjection_apply n hn ν ω Φ (p x)]
  apply Eq.trans _ (normalizedIntegral_map_compact_surjective q hq μ ν f hc)
  congr 1
  apply integral_congr_ae (.of_forall fun k ↦ ?_)
  simp only [f, hk, ← map_inv, ← map_mul, hφ]
  rfl

include hn in
/-- A test pulled back through a quotient has zero projection at every
angular character that does not factor through the quotient's norm-one group. -/
theorem bruhatCompactAngularProjection_eq_zero_of_not_mem_pullback_range
    (p : G →ₜ* J) (q : K →ₜ* L) (hq : Surjective q) (hk : ∀ k : K, (q k).val = p k.val)
    (φ : BruhatCompactSupport G) (f : J → ℂ) (hφ : ∀ x, f (p x) = φ.val x)
    (η : PontryaginDual K) (hη : η ∉ range (fun ω : PontryaginDual L ↦ ω.comp q)) :
    bruhatCompactAngularProjection m hm μ η φ = 0 := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hm.isCompact_ker
  let : CompactSpace L := isCompact_iff_compactSpace.mp hn.isCompact_ker
  have hnker : ¬ q.toMonoidHom.ker ≤ η.toMonoidHom.ker :=
    fun h ↦ hη (compactCharacter_factors q hq η h)
  obtain ⟨k, hkq, hkη⟩ := Set.not_subset.mp hnker
  have hpk : p k.val = 1 := (hk k).symm.trans (congrArg Subtype.val (show q k = 1 from hkq))
  have hper (x : G) : φ.val (k.val⁻¹ * x) = φ.val x := by simp [← hφ, hpk]
  apply Subtype.ext
  funext x
  let y := (bruhatCompactAngularProjection m hm μ η φ).val x
  have he : (η k : ℂ) * y = 1 * y :=
    (bruhatCompactAngularProjection_homogeneous m hm μ η φ k x).symm.trans
      ((bruhatCompactAngularProjection_period m hm μ η φ _ hper x).trans (one_mul y).symm)
  exact (mul_eq_mul_right_iff.mp he).resolve_left (fun h ↦ hkη (Subtype.ext h))

end

section

variable {X Y ι κ : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]

private def angularSeminormSummable (u : ι → X) : Prop :=
  ∀ p : Seminorm ℂ X, Continuous p → Summable (fun i ↦ p (u i))

private theorem angularSeminormSummable_of_generators {u : ι → X} {P : κ → Seminorm ℂ X}
    (hP : WithSeminorms P) (h : ∀ j, Summable (fun i ↦ P j (u i))) : angularSeminormSummable u := by
  intro p hp
  obtain ⟨s,c,_,hc⟩ := Seminorm.bound_of_continuous hP p hp
  have hs : Summable (fun i ↦ ∑ j ∈ s, P j (u i)) := summable_sum fun j _ ↦ h j
  apply Summable.of_nonneg_of_le (fun _ ↦ apply_nonneg _ _) _ (hs.mul_left (c : ℝ))
  intro i
  apply (hc (u i)).trans
  change (c : ℝ) * (s.sup P) (u i) ≤ (c : ℝ) * (∑ j ∈ s, P j (u i))
  apply mul_le_mul_of_nonneg_left _ c.coe_nonneg
  apply Finset.apply_sup_le_sum (f := fun q : Seminorm ℂ X ↦ q (u i)) rfl
  intro q r
  change max (q _) (r _) ≤ _
  exact max_le (le_add_of_nonneg_right (apply_nonneg _ _)) (le_add_of_nonneg_left (apply_nonneg _ _))

private theorem angularSeminormSummable_map {u : ι → X} (L : X →L[ℂ] Y)
    (hu : angularSeminormSummable u) : angularSeminormSummable (fun i ↦ L (u i)) :=
  fun p hp ↦ hu (p.comp L.toLinearMap) (hp.comp L.continuous)

private theorem angularSeminormSummable_of_isInducing [PolynormableSpace ℂ Y]
    {u : ι → X} (L : X →ₗ[ℂ] Y) (hL : IsInducing L)
    (hu : angularSeminormSummable (fun i ↦ L (u i))) : angularSeminormSummable u :=
  angularSeminormSummable_of_generators (hL.withSeminorms (f := L) (PolynormableSpace.withSeminorms ℂ Y))
    (fun p ↦ hu p.val p.property)

/-- Reindex a normally convergent series on an induced subspace. Indices
outside the injection have zero term. -/
private theorem angularSeries_of_reindex [PolynormableSpace ℂ Y]
    (T : X →ₗ[ℂ] Y) (hT : IsInducing T) (θ : κ → ι) (hθ : Injective θ)
    (u : ι → X) (v : X) (g : κ → Y)
    (hzero : ∀ i, i ∉ range θ → u i = 0) (hmatch : ∀ j, T (u (θ j)) = g j)
    (hs : HasSum g (T v)) (hn : angularSeminormSummable g) :
    HasSum u v ∧ angularSeminormSummable u := by
  have H1 : HasSum (fun j ↦ T (u (θ j))) (T v) := (funext hmatch) ▸ hs
  have H2 : HasSum (fun i ↦ T (u i)) (T v) :=
    (hθ.hasSum_iff fun i hi ↦ by rw [hzero i hi, map_zero]).mp H1
  refine ⟨hT.tendsto_nhds_iff.mpr ?_, angularSeminormSummable_of_isInducing T hT ?_⟩
  · simpa only [HasSum, Function.comp_def, map_sum] using H2
  · intro p hp
    apply (hθ.summable_iff (f := fun i ↦ p (T (u i))) (fun i hi ↦ by rw [hzero i hi, map_zero]; exact map_zero p)).mp
    exact (hn p hp).congr fun j ↦ congrArg p (hmatch j).symm

end

section

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [SecondCountableTopology G] {ι : Type*}
local notation "B" => BruhatCompactSupport G

private def angularTestSchwartz : B →ₗ[ℂ] SchwartzBruhat G :=
  Submodule.inclusion fun f hf ↦ BruhatCompactSupport.mem_schwartz (⟨f, hf⟩ : B)

/-- A Schwartz-convergent series of tests converges in the test topology when
its terms and its sum have a common compact support and period subgroup. -/
private theorem hasSum_tests_of_fixed_periods (hcG : IsCompactlyGeneratedGroup G)
    (k : Subgroup G) (hgood : IsBruhatGoodSubgroup k) (C : Compacts G)
    (u : ι → B) (v : B)
    (hcu : ∀ i, tsupport (u i).val ⊆ C) (hcv : tsupport v.val ⊆ C)
    (hpu : ∀ i (z : k) x, (u i).val (z.val * x) = (u i).val x)
    (hpv : ∀ (z : k) x, v.val (z.val * x) = v.val x)
    (hs : HasSum (fun i ↦ angularTestSchwartz (u i)) (angularTestSchwartz v))
    (hn : angularSeminormSummable (fun i ↦ angularTestSchwartz (u i))) :
    HasSum u v ∧ angularSeminormSummable u := by
  let top : (⊤ : Subgroup G) ≃ₜ* G := { Subgroup.topEquiv with
    continuous_toFun := continuous_subtype_val, continuous_invFun := continuous_id.subtype_mk _ }
  let a : BruhatStructuralPair G := ⟨(⊤, OrderDual.toDual k), isOpen_univ,
    isCompactlyGeneratedGroup_of_continuousMulEquiv top.symm hcG, hgood, le_top⟩
  let e := Classical.choice a.elementary
  obtain ⟨R, _, hR⟩ := schwartzBruhatStage_average_retraction a e
  let i := bruhatCompactSupportStageInclusion a e C
  have realize (f : B) (hf : ∀ (z : k) x, f.val (z.val * x) = f.val x) :
      schwartzBruhatStageRealization a e (R (angularTestSchwartz f)) = f.val := by
    funext x
    refine (hR _ x).trans (schwartzBruhatStageAverage_eq_of_invariant a _ ?_ _ (Subgroup.mem_top x))
    exact (mem_schwartzBruhatInvariantSubmodule_iff _ _).mpr fun x z ↦ mul_comm x z.val ▸ hf z x
  have liftTest (f : B) (hf : ∀ (z : k) x, f.val (z.val * x) = f.val x) (hC : tsupport f.val ⊆ C) :
      ∃ s : bruhatCompactSupportStage a e C, s.val = R (angularTestSchwartz f) ∧ i s = f := by
    have H := realize f hf
    let s : bruhatCompactSupportStage a e C := ⟨R (angularTestSchwartz f),
      (mem_bruhatCompactSupportStage_iff ..).mpr (H.symm ▸ hC)⟩
    exact ⟨s, rfl, Subtype.ext H⟩
  choose U hU hiU using fun j ↦ liftTest (u j) (hpu j) (hcu j)
  obtain ⟨V,hV,hiV⟩ := liftTest v hpv hcv
  have hUV : HasSum U V := by
    apply IsInducing.subtypeVal.tendsto_nhds_iff.mpr
    simpa only [HasSum, Function.comp_def, Submodule.coe_sum, hU, hV] using R.hasSum hs
  let j : bruhatCompactSupportStage a e C →L[ℂ] B := ⟨i, (bruhatCompactSupportStage_isEmbedding a e C).continuous⟩
  refine ⟨?_, ?_⟩
  · simpa only [show ⇑j = ⇑i from rfl, hiU, hiV] using j.hasSum hUV
  · have H : angularSeminormSummable U := by
      apply angularSeminormSummable_of_isInducing (bruhatCompactSupportStage a e C).subtype IsInducing.subtypeVal
      simpa only [Submodule.subtype_apply, hU] using angularSeminormSummable_map R hn
    simpa only [show ⇑j = ⇑i from rfl, hiU] using angularSeminormSummable_map j H

end

section

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] {ι : Type*}

private def angularDiffApply (D : bruhatDiffAlgebra G) : SchwartzBruhat G →ₗ[ℂ] (G → ℂ) :=
  bruhatSmoothSubmodule.subtype.comp (D.val.comp (Submodule.inclusion
    fun f hf ↦ (mem_bruhatSmoothSubmodule_iff _).mpr (schwartzBruhat_isBruhatSmooth ⟨f, hf⟩)))

private theorem elementarySchwartz_hasSum_of_uniformDerivatives (e : ElementaryLCAPresentation G)
    (b : G ≃ₜ* PontryaginDual (PontryaginDual G)) (hb : ∀ x χ, b x χ = χ x)
    (hbs : ∀ E : bruhatDiffAlgebra (PontryaginDual G), Continuous (fun x ↦ bruhatDiffSymbol E (b x)))
    (f : ι → SchwartzBruhat G) (v : SchwartzBruhat G) (C : TopologicalSpace.Compacts G)
    (hf : ∀ (D : bruhatDiffAlgebra G) i x, x ∉ C → angularDiffApply D (f i) x = 0)
    (hv : ∀ (D : bruhatDiffAlgebra G) x, x ∉ C → angularDiffApply D v x = 0)
    (hu : ∀ D : bruhatDiffAlgebra G, TendstoUniformly
      (fun S : Finset ι ↦ fun x ↦ ∑ i ∈ S, angularDiffApply D (f i) x) (angularDiffApply D v) atTop) :
    HasSum f v := by
  obtain ⟨P, hP, hval⟩ := elementarySchwartz_operatorSup_generates e b hb
  apply (hP.tendsto_nhds _ _).mpr
  rintro ⟨D,E⟩ ε hε
  obtain ⟨R, hR⟩ := C.isCompact.exists_bound_of_continuousOn (hbs E).continuousOn
  let M := max R 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right ..)
  have he : 0 < ε / (2 * M) := by positivity
  filter_upwards [Metric.tendstoUniformly_iff.mp (hu D) _ he] with S hS
  have hbound (x : G) : ‖bruhatDiffSymbolWeightedApply b D E (∑ i ∈ S, f i) x -
      bruhatDiffSymbolWeightedApply b D E v x‖ ≤ ε / 2 := by
    change ‖bruhatDiffSymbol E (b x) * angularDiffApply D (∑ i ∈ S, f i) x -
      bruhatDiffSymbol E (b x) * angularDiffApply D v x‖ ≤ _
    rw [← mul_sub, norm_mul, map_sum, Finset.sum_apply]
    by_cases hx : x ∈ C
    · have hεx := hS x
      rw [dist_comm, dist_eq_norm] at hεx
      exact (mul_le_mul (le_trans (hR x hx) (le_max_left ..)) hεx.le (norm_nonneg _) hM.le).trans_eq
        (by change M * (ε / (2 * M)) = ε / 2; field_simp)
    · simp [hv D x hx, hf D _ x hx, show 0 ≤ ε / 2 by positivity]
  have hb' : ENNReal.ofReal (P (D,E) ((∑ i ∈ S, f i) - v)) ≤ ENNReal.ofReal (ε / 2) := by
    rw [hval]
    apply iSup_le
    intro x
    have H := hbound x
    change (‖bruhatDiffSymbol E (b x) * angularDiffApply D ((∑ i ∈ S, f i) - v) x‖ₑ : ℝ≥0∞) ≤ _
    rw [map_sub, Pi.sub_apply, mul_sub]
    exact (ofReal_norm _).symm.le.trans (ENNReal.ofReal_le_ofReal H)
  exact ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hb').trans_lt (by linarith)

variable [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] (m : G →ₜ* ℝ≥0ˣ)
  (hm : IsModulation m) (ν : Measure m.toMonoidHom.ker) [ν.IsHaarMeasure]
local notation "K" => m.toMonoidHom.ker
local notation "P(" ω "," f ")" => bruhatCompactAngularProjection m hm ν ω f
local notation "d(" D "," f ")" => ((D : bruhatDiffAlgebra G).val
  ⟨(f : BruhatCompactSupport G).val, (f : BruhatCompactSupport G).property.1⟩).val

private theorem angularProjection_hasSum_schwartz_elementary
    (e : ElementaryLCAPresentation G) (φ : BruhatCompactSupport G) :
    HasSum (fun ω : PontryaginDual K ↦ angularTestSchwartz (P(ω,φ))) (angularTestSchwartz φ) ∧
      angularSeminormSummable (fun ω : PontryaginDual K ↦ angularTestSchwartz (P(ω,φ))) := by
  obtain ⟨b,hb⟩ := pontryaginDual_bidual (G := G)
  let C : TopologicalSpace.Compacts G := ⟨m ⁻¹' (m '' tsupport φ.val),
    hm.1.isCompact_preimage (φ.property.2.image m.continuous)⟩
  have hout (D : bruhatDiffAlgebra G) (ω : PontryaginDual K) (x : G) (hx : x ∉ C) :
      angularDiffApply D (angularTestSchwartz (P(ω,φ))) x = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    exact fun h ↦ hx (bruhatCompactAngularProjection_norm_support m hm ν ω φ (bruhatDiff_tsupport_subset D _ h))
  refine ⟨elementarySchwartz_hasSum_of_uniformDerivatives e b hb (continuous_bruhatDiffSymbol_bidual e b)
    _ _ C hout ?_ (fun D ↦ (bruhatCompactAngularProjection_normal_bruhatDiff m hm ν D φ).choose_spec.2.2.2), ?_⟩
  · intro D x hx
    apply image_eq_zero_of_notMem_tsupport
    exact fun h ↦ hx (mem_image_of_mem m (bruhatDiff_tsupport_subset D _ h))
  · obtain ⟨P, hP, hval⟩ := elementarySchwartz_operatorSup_generates e b hb
    apply angularSeminormSummable_of_generators hP
    rintro ⟨D,E⟩
    obtain ⟨v,hv,hbound,_⟩ := bruhatCompactAngularProjection_normal_bruhatDiff m hm ν D φ
    obtain ⟨R,hR⟩ := C.isCompact.exists_bound_of_continuousOn (continuous_bruhatDiffSymbol_bidual e b E).continuousOn
    let M := max R 0
    apply Summable.of_nonneg_of_le (fun _ ↦ apply_nonneg _ _) _ (hv.mul_left M)
    intro ω
    have hpos : 0 ≤ M * v ω := mul_nonneg (le_max_right ..) ((norm_nonneg _).trans (hbound ω 1))
    apply (ENNReal.ofReal_le_ofReal_iff hpos).mp
    rw [hval]
    apply iSup_le
    intro x
    change ‖bruhatDiffSymbolWeightedApply b D E (angularTestSchwartz (P(ω,φ))) x‖ₑ ≤ _
    rw [← ofReal_norm]
    apply ENNReal.ofReal_le_ofReal
    change ‖bruhatDiffSymbol E (b x) * angularDiffApply D (angularTestSchwartz (P(ω,φ))) x‖ ≤ _
    rw [norm_mul]
    by_cases hx : x ∈ C
    · exact mul_le_mul ((hR x hx).trans (le_max_left ..)) (hbound ω x) (norm_nonneg _) (le_max_right ..)
    · simpa only [hout D ω x hx, norm_zero, mul_zero] using hpos

end

section GeneralQuotient
variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (m : G →ₜ* ℝ≥0ˣ) (hm : IsModulation m) (ν : Measure m.toMonoidHom.ker) [ν.IsHaarMeasure]
local notation "K" => m.toMonoidHom.ker
local notation "P(" ω "," f ")" => bruhatCompactAngularProjection m hm ν ω f
local notation "B" => BruhatCompactSupport G

include hm in
private theorem angular_quotientModulation (k : Subgroup G) (hc : IsCompact (k : Set G)) :
    IsModulation (quotientModulation m k hc) := by
  let n := quotientModulation m k hc
  let q : G →ₜ* (G ⧸ k) := ⟨QuotientGroup.mk' k, QuotientGroup.continuous_mk⟩
  let : IsClosed (k : Set G) := hc.isClosed
  refine ⟨isProperMap_iff_isCompact_preimage.mpr ⟨n.continuous, ?_⟩, ?_⟩
  · intro U hU
    have H : q '' (m ⁻¹' U) = n ⁻¹' U := by
      ext y
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
      exact ⟨fun ⟨z,hz,he⟩ ↦ he ▸ show n (q z) ∈ U from hz,
        fun h ↦ ⟨x, h, rfl⟩⟩
    exact H ▸ (hm.1.isCompact_preimage hU).image q.continuous
  · obtain ⟨g, hg⟩ := hm.2
    exact ⟨q g, hg⟩

set_option maxHeartbeats 1000000 in
/-- On a compactly generated modulated group, the compact angular projections
sum unconditionally in the strict LF topology of compact Bruhat tests. -/
private theorem normalSeriesOnCompactTests (hgen : IsCompactlyGeneratedGroup G)
    (φ : B) : HasSum (fun ω : PontryaginDual K ↦ P(ω,φ)) φ ∧
      angularSeminormSummable (fun ω : PontryaginDual K ↦ P(ω,φ)) := by
  obtain ⟨k,hk,hper,_⟩ := (mem_bruhatSmoothSubmodule_iff _).mp φ.property.1 0
  have hc : IsCompact (k : Set G) := by
    rw [← lcaDualAnnihilator_annihilator k hk.1]
    exact isCompact_lcaDualAnnihilator _ hk.2.1
  let : IsClosed (k : Set G) := hk.1
  let q : G →ₜ* (G ⧸ k) := ⟨QuotientGroup.mk' k, QuotientGroup.continuous_mk⟩
  let n := quotientModulation m k hc
  have hn := angular_quotientModulation m hm k hc
  let : MeasurableSpace (G ⧸ k) := borel _
  let : BorelSpace (G ⧸ k) := ⟨rfl⟩
  let : LocallyCompactSpace (G ⧸ k) := inferInstance
  let L := n.toMonoidHom.ker
  let qK : K →ₜ* L :=
    { toFun := fun x ↦ ⟨q x.val, x.property⟩
      map_one' := Subtype.ext (map_one q)
      map_mul' := fun x y ↦ Subtype.ext (map_mul q x.val y.val)
      continuous_toFun := (q.continuous.comp continuous_subtype_val).subtype_mk _ }
  have hqK : Surjective qK := by
    intro w
    obtain ⟨x,hx⟩ := QuotientGroup.mk_surjective w.val
    exact ⟨⟨x, (congrArg n hx).trans w.property⟩, Subtype.ext hx⟩
  let θ (ω : PontryaginDual L) := ω.comp qK
  have hθ : Injective θ := fun x y h ↦ ContinuousMonoidHom.ext fun z ↦ by
    obtain ⟨w,rfl⟩ := hqK z
    exact DFunLike.congr_fun h w
  let v : schwartzBruhatInvariantSubmodule k := ⟨angularTestSchwartz φ,
    (mem_schwartzBruhatInvariantSubmodule_iff _ _).mpr fun x z ↦ mul_comm x z.val ▸ hper z x⟩
  have hωper (ω : PontryaginDual K) (z : k) x : (P(ω,φ)).val (z.val * x) = (P(ω,φ)).val x :=
    bruhatCompactAngularProjection_period m hm ν ω φ z.val (hper z) x
  let u (ω : PontryaginDual K) : schwartzBruhatInvariantSubmodule k :=
    ⟨angularTestSchwartz (P(ω,φ)), (mem_schwartzBruhatInvariantSubmodule_iff _ _).mpr
      fun x z ↦ mul_comm x z.val ▸ hωper ω z x⟩
  obtain ⟨⟨e⟩, T, hT, hTx⟩ := schwartzBruhatInvariantSubmodule_quotient hgen k hc hk
  have hdesc (x : G) : T v (q x) = φ.val x := hTx v x
  have hC : HasCompactSupport (T v).val := by
    apply HasCompactSupport.of_support_subset_isCompact (φ.property.2.image q.continuous)
    intro y hy
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
    exact mem_image_of_mem q (subset_tsupport _ (fun h ↦ hy ((hdesc x).trans h)))
  let Φ : BruhatCompactSupport (G ⧸ k) := ⟨(T v).val, (mem_bruhatSmoothSubmodule_iff _).mpr
    (schwartzBruhat_isBruhatSmooth _), hC⟩
  let : LocallyCompactSpace L := hn.isCompact_ker.isClosed.locallyCompactSpace
  let μ : Measure L := Measure.haar
  let : μ.IsHaarMeasure := inferInstanceAs (Measure.haar : Measure L).IsHaarMeasure
  have hsource (η : PontryaginDual K) (hη : η ∉ range θ) : u η = 0 := by
    have H := bruhatCompactAngularProjection_eq_zero_of_not_mem_pullback_range m hm n hn ν q qK
      hqK (fun _ ↦ rfl) φ (T v).val hdesc η hη
    apply Subtype.ext
    change angularTestSchwartz (P(η,φ)) = 0
    rw [H, map_zero]
  have htarget (ω : PontryaginDual L) :
      T (u (θ ω)) = angularTestSchwartz (bruhatCompactAngularProjection n hn μ ω Φ) := by
    apply Subtype.ext
    funext y
    obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective y
    exact (hTx (u (θ ω)) x).trans (bruhatCompactAngularProjection_pullback m hm n hn ν μ q qK
      hqK (fun _ ↦ rfl) φ Φ hdesc ω x)
  obtain ⟨hQ, hQN⟩ := angularProjection_hasSum_schwartz_elementary n hn μ e Φ
  obtain ⟨hs,hN⟩ := angularSeries_of_reindex T hT θ hθ u v _ hsource htarget hQ hQN
  let C : TopologicalSpace.Compacts G := ⟨m ⁻¹' (m '' tsupport φ.val),
    hm.1.isCompact_preimage (φ.property.2.image m.continuous)⟩
  have hs' : HasSum (fun ω : PontryaginDual K ↦ angularTestSchwartz (P(ω,φ))) (angularTestSchwartz φ) :=
    (schwartzBruhatInvariantSubmodule k).subtypeL.hasSum hs
  have hN' : angularSeminormSummable (fun ω : PontryaginDual K ↦ angularTestSchwartz (P(ω,φ))) := by
    intro p hp
    let j : schwartzBruhatInvariantSubmodule k →L[ℂ] SchwartzBruhat G := (schwartzBruhatInvariantSubmodule k).subtypeL
    exact hN (p.comp j.toLinearMap) (hp.comp j.continuous)
  exact hasSum_tests_of_fixed_periods hgen k hk C (fun ω : PontryaginDual K ↦ P(ω,φ)) φ
    (fun ω _ hx ↦ bruhatCompactAngularProjection_norm_support m hm ν ω φ hx)
    (fun _ hx ↦ mem_image_of_mem m hx) hωper hper
    hs' hN'
include hm in
/-- A modulated group is compactly generated. If the norm image is cyclic,
one lift of its generator suffices together with the compact norm-one group. -/
theorem IsModulation.isCompactlyGeneratedGroup : IsCompactlyGeneratedGroup G := by
  by_cases hs : Surjective m
  · exact compactlyGenerated_of_surjective_modulation m hm hs
  obtain ⟨t, _, hr⟩ := (hm.range_eq_zpowers hs).exists
  have ht : t ∈ m.toMonoidHom.range := hr ▸ Subgroup.mem_zpowers t
  obtain ⟨c, hc⟩ := ht
  obtain ⟨V, hV, hN⟩ := exists_compact_mem_nhds (1 : G)
  let U := (V ∪ (m.toMonoidHom.ker : Set G)) ∪ {c}
  have hker : m.toMonoidHom.ker ≤ Subgroup.closure U := fun _ h ↦ Subgroup.subset_closure (.inl (.inr h))
  have hgen : c ∈ Subgroup.closure U := Subgroup.subset_closure (.inr rfl)
  refine ⟨U, mem_of_superset hN (fun _ hx ↦ .inl (.inl hx)), (hV.union hm.isCompact_ker).union isCompact_singleton, ?_⟩
  apply top_unique
  intro x _
  have hx : m x ∈ Subgroup.zpowers t := hr ▸ (show m x ∈ m.toMonoidHom.range from ⟨x, rfl⟩)
  obtain ⟨z, hz⟩ := hx
  have hdiv : x / c ^ z ∈ m.toMonoidHom.ker := by
    change m (x / c ^ z) = 1
    rw [map_div, map_zpow, show m c = t from hc, ← hz, div_self']
  exact div_mul_cancel x (c ^ z) ▸ (Subgroup.closure U).mul_mem (hker hdiv) ((Subgroup.closure U).zpow_mem hgen z)

/-- The angular projections of a compact Bruhat test sum to it in its strict LF
topology. Their values under every continuous seminorm are absolutely summable. -/
theorem bruhatCompactAngularProjection_hasSum_normal (φ : B) : HasSum (fun ω : PontryaginDual K ↦ P(ω,φ)) φ ∧
      ∀ p : Seminorm ℂ B, Continuous p → Summable (fun ω : PontryaginDual K ↦ p (P(ω,φ))) :=
  normalSeriesOnCompactTests m hm ν (hm.isCompactlyGeneratedGroup) φ

/-- A common continuous test seminorm dominating a family of functionals on the
angular components suffices to pass from the individual limits to the full test
along any filter, including a filter on two cutoff radii. -/
theorem bruhatCompactAngularProjection_tendsto_of_dominated
    {I Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y] {l : Filter I}
    (φ : B) (D : I → B →L[ℂ] Y) (v : PontryaginDual K → Y)
    (p : Seminorm ℂ B) (hp : Continuous p)
    (hbound : ∀ᶠ i in l, ∀ ω : PontryaginDual K, ‖D i (P(ω,φ))‖ ≤ p (P(ω,φ)))
    (hlim : ∀ ω : PontryaginDual K, Tendsto (fun i ↦ D i (P(ω,φ))) l (𝓝 (v ω))) :
    Tendsto (fun i ↦ D i φ) l (𝓝 (∑' ω, v ω)) := by
  obtain ⟨hs,hn⟩ := bruhatCompactAngularProjection_hasSum_normal m hm ν φ
  exact (tendsto_tsum_of_dominated_convergence (hn p hp) hlim hbound).congr
    fun i ↦ ((D i).hasSum hs).tsum_eq

end GeneralQuotient

end RiemannMasullo
