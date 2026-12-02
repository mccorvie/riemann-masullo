module

public import RiemannMasullo.Ch10_TraceSpectral.Sec3_AngularConvergence
public import RiemannMasullo.Ch12_TraceGeometric.Sec4_FiniteAngularDecomposition
public import RiemannMasullo.Ch12_TraceGeometric.Sec4_CutoffLiftOperator

/-!
# Compatible angular expansions in the global and S-local trace calculation

For any number field and any sufficiently large set of places, a compact global
test and its descended S-local quotient test have matching normal angular
series. One compact cutoff simultaneously lifts all terms as in (12.4.1.4).
-/

public noncomputable section

open Classical Filter Function IsDedekindDomain MeasureTheory NumberField Set Topology
open scoped BigOperators NNReal NumberField.AdeleRing

namespace RiemannMasullo

set_option quotPrecheck false

universe u

variable {F : Type u} [Field F] [NumberField F]
  {S : Finset (HeightOneSpectrum (𝓞 F))}

attribute [local instance] instIdeleClassMeasurableSpaceSec1 instIdeleClassBorelSpaceSec1
  instIdeleClassT2Sec1 instIdeleClassLocallyCompactSec1 instIdeleClassSecondCountableSec1
  instSIdeleQuotientMeasurableSpaceSec1 instSIdeleQuotientBorelSpaceSec1
  instSIdeleQuotientT2Sec1 instSIdeleQuotientLocallyCompactSec1 instSIdeleQuotientSecondCountableSec1
  instSIdeleLocallyCompactSec1

local notation "V" => HeightOneSpectrum (𝓞 F)
local notation "I" => (SAdeleRing F S)ˣ
local notation "J" => SIdeleQuotient F S
local notation "C𝔽" => IdeleClassGroup (𝓞 F) F
local notation "K" => (ideleClassNorm F).ker
local notation "L" => (sIdeleQuotientNorm F S).ker
local notation "H" => sProjectedDiagonal F S
local notation "m" => (continuousIdeleClassNorm F : C𝔽 →ₜ* ℝ≥0ˣ)
local notation "n" => (continuousSIdeleQuotientNorm F S : J →ₜ* ℝ≥0ˣ)
local notation "hm" => (⟨isProperMap_ideleClassNorm F, ideleClassNorm_ne_one (F := F)⟩ : IsModulation m)
local notation "hn" => (isModulation_continuousSIdeleQuotientNorm (F := F) (S := S))
local notation "μ" => normOneIdeleClassTamagawaMeasure F
local instance instAngularNormOneLocallyCompact : LocallyCompactSpace (n).toMonoidHom.ker :=
  (hn).isCompact_ker.isClosed.locallyCompactSpace
local notation "ν" => (Measure.haar : Measure (n).toMonoidHom.ker)
local notation "atS" => ((QuotientGroup.mk' _).comp (sIdeleInsertion F S) : I →* C𝔽)
local notation "P(" ω "," φ ")" => bruhatCompactAngularProjection m hm μ ω φ
local notation "Q(" ω "," Φ ")" => bruhatCompactAngularProjection n hn ν ω Φ

local instance instSIdeleT2NormalAngular : T2Space I := (sIdeleGroup_description F S).2.1

local instance instGlobalHaarAngularDescent : (μ).IsHaarMeasure :=
  (multiplicativeTamagawaMeasures_existsUnique F).exists.choose_spec.2.2.2.1

/-- At trivial S-class number, the global class quotient induces a surjection
of compact norm-one groups. Every descended compact test has matching angular
projections, and all global types not inflated from the local group vanish. -/
theorem exists_sLocalTrace_angularProjection_descent
    (hPic : Subsingleton (CommRing.Pic ((S : Set V).integer F))) :
    ∃ (q : C𝔽 →ₜ* J) (π : K →ₜ* L), IsOpenQuotientMap q ∧ Surjective π ∧
      (∀ g : I, q (atS g) = QuotientGroup.mk g) ∧ (∀ k : K, (π k).val = q k.val) ∧
      ∀ φ : BruhatCompactSupport C𝔽, (∀ (a : outsideIntegralIdeleUnits F S) (x : C𝔽),
        φ.val (QuotientGroup.mk a.val * x) = φ.val x) →
      ∃ Φ : BruhatCompactSupport J, (∀ c, Φ.val (q c) = φ.val c) ∧
        (∀ (ω : PontryaginDual L) (c : C𝔽), (P(ω.comp π,φ)).val c = (Q(ω,Φ)).val (q c)) ∧
        ∀ η : PontryaginDual K, η ∉ range (fun ω : PontryaginDual L ↦ ω.comp π) → P(η,φ) = 0 := by
  obtain ⟨q, hq, hNorm, hInsert, hRep⟩ := exists_sLocalTrace_globalQuotient_of_classNumberOne hPic
  let p : C𝔽 →ₜ* J := ⟨q, hq.continuous⟩
  let π : K →ₜ* L :=
    ⟨(q.comp (ideleClassNorm F).ker.subtype).codRestrict _ (fun k ↦ (hNorm k.val).trans k.property),
      (hq.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hπ : Surjective π := by
    intro k
    obtain ⟨x, hx⟩ := hq.surjective k.val
    have hx₁ : ideleClassNorm F x = 1 := by rw [← hNorm, hx]; exact k.property
    exact ⟨⟨x, hx₁⟩, Subtype.ext hx⟩
  refine ⟨p, π, hq, hπ, hInsert, fun _ ↦ rfl, fun φ hOutside ↦ ?_⟩
  obtain ⟨f, hf⟩ := exists_sLocalTraceLift hPic φ hOutside
  obtain ⟨Φ, hΦ⟩ := exists_sLocalTrace_quotientTest_of_lift f
  have hShared (g : I) := (hΦ g).unique (hf g)
  have hDesc (c : C𝔽) : Φ.val (p c) = φ.val c := by
    obtain ⟨a, g, hc, hg⟩ := hRep c
    change Φ.val (q c) = _
    rw [hg, hShared, hc, hOutside]
  exact ⟨Φ, hDesc, fun ω ↦ bruhatCompactAngularProjection_pullback m hm n hn μ ν p π hπ
    (fun _ ↦ rfl) φ Φ hDesc ω, fun η ↦ bruhatCompactAngularProjection_eq_zero_of_not_mem_pullback_range
      m hm n hn μ p π hπ (fun _ ↦ rfl) φ Φ.val hDesc η⟩

private theorem angularProjection_hasSum_onLocalTypes (π : K →ₜ* L) (hπ : Surjective π)
    (φ : BruhatCompactSupport C𝔽)
    (hzero : ∀ η : PontryaginDual K, η ∉ range (fun ω : PontryaginDual L ↦ ω.comp π) → P(η,φ) = 0) :
    HasSum (fun ω : PontryaginDual L ↦ P(ω.comp π,φ)) φ ∧
      ∀ p : Seminorm ℂ (BruhatCompactSupport C𝔽), Continuous p →
        Summable (fun ω : PontryaginDual L ↦ p (P(ω.comp π,φ))) := by
  have hi : Injective (fun ω : PontryaginDual L ↦ ω.comp π) := by
    intro ω η he
    ext k
    obtain ⟨x, rfl⟩ := hπ k
    exact congrArg (fun γ : PontryaginDual K ↦ (γ x : ℂ)) he
  obtain ⟨hs, hp⟩ := bruhatCompactAngularProjection_hasSum_normal m hm μ φ
  refine ⟨(hi.hasSum_iff hzero).mpr hs, fun p hcont ↦ ?_⟩
  exact (hi.summable_iff (f := fun η : PontryaginDual K ↦ p (P(η,φ))) (fun η hη ↦ by
    rw [hzero η hη, map_zero])).mpr (hp p hcont)

private theorem update_normalSeries_at_one {X ι : Type*}
    [AddCommGroup X] [Module ℂ X] [TopologicalSpace X] [IsTopologicalAddGroup X] [One ι]
    (v : ι → X) (x y : X) (hv : HasSum v x)
    (hNormal : ∀ p : Seminorm ℂ X, Continuous p → Summable (fun i ↦ p (v i))) :
    let u : ι → X := fun i ↦ v i + if i = 1 then y - x else 0
    HasSum u y ∧ ∀ p : Seminorm ℂ X, Continuous p → Summable (fun i ↦ p (u i)) := by
  classical
  intro u
  have hd : HasSum (fun i : ι ↦ if i = 1 then y - x else 0) (y - x) := hasSum_ite_eq _ _
  refine ⟨?_, fun p hp ↦ ?_⟩
  · simpa only [add_sub_cancel] using hv.add hd
  · have hb : Summable (fun i : ι ↦ if i = 1 then p (y - x) else 0) := (hasSum_ite_eq _ _).summable
    apply Summable.of_nonneg_of_le (fun _ ↦ apply_nonneg _ _) _ ((hNormal p hp).add hb)
    intro i
    apply (map_add_le_add p _ _).trans
    split_ifs with h
    · exact le_rfl
    · simp

/-- Even a previously chosen compact lift can be split into a normal series
whose counting periodizations are the normalized quotient projections. The
difference from the fixed-cutoff lift has zero periodization and can be
assigned to the trivial angular component. -/
theorem exists_sLocalTrace_normalAngularLifts_of_lift (Φ : BruhatCompactSupport J)
    (f : BruhatCompactSupport I)
    (hf : ∀ g : I, HasSum (fun ξ : H ↦ f.val (ξ.val * g)) (Φ.val (QuotientGroup.mk g))) :
    ∃ (v : PontryaginDual L → BruhatCompactSupport I) (w : BruhatCompactSupport I),
      HasSum v f ∧ (∀ p : Seminorm ℂ (BruhatCompactSupport I), Continuous p → Summable (fun ω ↦ p (v ω))) ∧
      (∀ ω (g : I), HasSum (fun ξ : H ↦ (v ω).val (ξ.val * g)) ((Q(ω,Φ)).val (QuotientGroup.mk g))) ∧
      ∀ ω : PontryaginDual L, ω ≠ 1 → ∀ g : I, (v ω).val g = w.val g * (Q(ω,Φ)).val (QuotientGroup.mk g) := by
  let C := n ⁻¹' (n '' tsupport Φ.val)
  obtain ⟨w, T, hT, hL⟩ := exists_sLocalTrace_commonLiftOperator C ((hn).1.isCompact_preimage (Φ.property.2.image (n).continuous))
  have hLΦ := hL Φ (fun _ hx ↦ mem_image_of_mem n hx)
  have hLu (ω : PontryaginDual L) := hL (Q(ω,Φ))
    (fun _ hx ↦ bruhatCompactAngularProjection_norm_support n hn ν ω Φ hx)
  obtain ⟨hs, hp⟩ := bruhatCompactAngularProjection_hasSum_normal n hn ν Φ
  let v (ω : PontryaginDual L) := T (Q(ω,Φ)) + if ω = 1 then f - T Φ else 0
  have hN := update_normalSeries_at_one (fun ω : PontryaginDual L ↦ T (Q(ω,Φ))) (T Φ) f
    (T.hasSum hs) (fun p hcont ↦ hp (p.comp T.toLinearMap) (hcont.comp T.continuous))
  refine ⟨v, w, hN.1, hN.2, ?_, ?_⟩
  · intro ω g
    by_cases h : ω = 1
    · have hsum := (hLu ω g).add ((hf g).sub (hLΦ g))
      let ev (x : I) : BruhatCompactSupport I →ₗ[ℂ] ℂ :=
        (LinearMap.proj x).comp (bruhatCompactSupportSubmodule I).subtype
      have he (ξ : H) : (v ω).val (ξ.val * g) =
          (T (Q(ω,Φ))).val (ξ.val * g) + (f.val (ξ.val * g) - (T Φ).val (ξ.val * g)) := by
        change ev (ξ.val * g) (v ω) = _
        simp only [v, ite_eq_left h, map_add, map_sub]
        rfl
      simpa only [he, sub_self, add_zero] using hsum
    · simpa only [v, ite_eq_right h, add_zero] using hLu ω g
  · intro ω h g
    simpa only [v, ite_eq_right h, add_zero] using hT (Q(ω,Φ)) g

variable (S) in
/-- The compact global and quotient tests share a normally convergent angular
series indexed by the local types. A continuous linear cutoff lift gives a
normal series of raw S-idele tests with the required orbit sums. -/
@[expose] def HasNormalSLocalAngularDecomposition (φ : BruhatCompactSupport C𝔽) : Prop :=
  ∃ (π : K →ₜ* L) (Φ : BruhatCompactSupport J) (w : BruhatCompactSupport I)
    (T : BruhatCompactSupport J →L[ℂ] BruhatCompactSupport I),
    Surjective π ∧ (∀ g : I, Φ.val (QuotientGroup.mk g) = φ.val (atS g)) ∧
    HasSum (fun ω : PontryaginDual L ↦ P(ω.comp π,φ)) φ ∧
    (∀ p : Seminorm ℂ (BruhatCompactSupport C𝔽), Continuous p →
      Summable (fun ω : PontryaginDual L ↦ p (P(ω.comp π,φ)))) ∧
    HasSum (fun ω : PontryaginDual L ↦ Q(ω,Φ)) Φ ∧
    (∀ p : Seminorm ℂ (BruhatCompactSupport J), Continuous p →
      Summable (fun ω : PontryaginDual L ↦ p (Q(ω,Φ)))) ∧
    (∀ ω (g : I), (Q(ω,Φ)).val (QuotientGroup.mk g) = (P(ω.comp π,φ)).val (atS g)) ∧
    (∀ ψ g, (T ψ).val g = w.val g * ψ.val (QuotientGroup.mk g)) ∧
    (∀ g : I, HasSum (fun ξ : H ↦ (T Φ).val (ξ.val * g)) (Φ.val (QuotientGroup.mk g))) ∧
    (∀ ω (g : I), HasSum (fun ξ : H ↦ (T (Q(ω,Φ))).val (ξ.val * g)) ((Q(ω,Φ)).val (QuotientGroup.mk g))) ∧
    HasSum (fun ω : PontryaginDual L ↦ T (Q(ω,Φ))) (T Φ) ∧
    ∀ p : Seminorm ℂ (BruhatCompactSupport I), Continuous p → Summable (fun ω : PontryaginDual L ↦ p (T (Q(ω,Φ))))

/-- Each compact test invariant under the outside units has a compatible
normal angular decomposition at an S-level of trivial class number. -/
theorem exists_sLocalTrace_normalAngularDecomposition
    (hPic : Subsingleton (CommRing.Pic ((S : Set V).integer F))) (φ : BruhatCompactSupport C𝔽)
    (hOutside : ∀ (a : outsideIntegralIdeleUnits F S) (x : C𝔽), φ.val (QuotientGroup.mk a.val * x) = φ.val x) :
    HasNormalSLocalAngularDecomposition S φ := by
  obtain ⟨q, π, _, hπ, hInsert, _, hDesc⟩ := exists_sLocalTrace_angularProjection_descent hPic
  obtain ⟨Φ, hΦ, hMatch, hZero⟩ := hDesc φ hOutside
  have hShared (g : I) : Φ.val (QuotientGroup.mk g) = φ.val (atS g) := hInsert g ▸ hΦ (atS g)
  have hShareP (ω : PontryaginDual L) (g : I) : (Q(ω,Φ)).val (QuotientGroup.mk g) = (P(ω.comp π,φ)).val (atS g) :=
    hInsert g ▸ (hMatch ω (atS g)).symm
  let C := n ⁻¹' (n '' tsupport Φ.val)
  obtain ⟨w, T, hT, hLift⟩ := exists_sLocalTrace_commonLiftOperator C ((hn).1.isCompact_preimage (Φ.property.2.image (n).continuous))
  obtain ⟨hG, hGn⟩ := angularProjection_hasSum_onLocalTypes π hπ φ hZero
  obtain ⟨hJ, hJn⟩ := bruhatCompactAngularProjection_hasSum_normal n hn ν Φ
  exact ⟨π, Φ, w, T, hπ, hShared, hG, hGn, hJ, hJn, hShareP, hT,
    hLift Φ (fun _ hx ↦ mem_image_of_mem n hx),
    fun ω ↦ hLift (Q(ω,Φ)) (fun _ hx ↦ bruhatCompactAngularProjection_norm_support n hn ν ω Φ hx),
    T.hasSum hJ, fun p hp ↦ hJn (p.comp T.toLinearMap) (hp.comp T.continuous)⟩

/-- Paper: Theorem 12.4.1.1, p. 515. For every number field, a compact global
test admits the compatible angular expansion and periodized lifts at every
sufficiently large finite S. The expansion is normal in all three test spaces. -/
theorem eventually_sLocalTrace_normalAngularDecomposition (φ : BruhatCompactSupport C𝔽) :
    ∀ᶠ S : Finset V in atTop, HasNormalSLocalAngularDecomposition S φ := by
  obtain ⟨T, hT⟩ := bruhatCompactSupport_exists_outsideIntegralIdeleUnits_periods φ
  obtain ⟨U, hU⟩ := eventually_trivial_sIdealClassGroup F
  refine eventually_atTop.mpr ⟨T ∪ U, fun S hS ↦ ?_⟩
  exact exists_sLocalTrace_normalAngularDecomposition (hU S (Finset.union_subset_iff.mp hS).2) φ
    (hT S (Finset.union_subset_iff.mp hS).1)

end RiemannMasullo
