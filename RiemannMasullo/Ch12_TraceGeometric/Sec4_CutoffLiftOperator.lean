module

public import RiemannMasullo.Ch12_TraceGeometric.Sec4
import RiemannMasullo.AppD_SchwartzBruhat.Sec1d

/-!
# Continuous cutoff lifts

Pullback through a continuous group homomorphism, followed by multiplication
by a fixed compact test, is continuous into the compact Bruhat test space.
For the S-idele quotient this gives a continuous lift operator for an entire
family of quotient tests on one compact support.
-/

open Classical Filter Function MeasureTheory Set Topology TopologicalSpace

namespace RiemannMasullo

public noncomputable section

set_option quotPrecheck false

variable {G H : Type*}
  [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [CommGroup H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] [LocallyCompactSpace H]

/-- A barrelled linear family with a common support and common good periods
is continuous in the compact test topology if its evaluations are continuous. -/
private theorem continuous_testFamily_of_fixed_support_periods
    {U : Type*} [AddCommGroup U] [Module ℂ U] [UniformSpace U] [IsUniformAddGroup U]
    [ContinuousSMul ℂ U] [BarrelledSpace ℂ U] (T : U →ₗ[ℂ] BruhatCompactSupport G)
    (k : Subgroup G) (hk : IsBruhatGoodSubgroup k) (C : Compacts G)
    (hs : ∀ u, tsupport (T u).val ⊆ C)
    (hp : ∀ u (z : k) x, (T u).val (z.val * x) = (T u).val x)
    (he : ∀ x, ∃ l : U →L[ℂ] ℂ, ∀ u, l u = (T u).val x) : Continuous T := by
  obtain ⟨O, hO⟩ := exists_openCompactlyGeneratedSubgroup_contains (C.isCompact.union hk.isCompact)
  let a : BruhatStructuralPair G := ⟨(O.val, OrderDual.toDual k), O.property.1,
    O.property.2, hk, fun _ hz ↦ hO (.inr hz)⟩
  let e := Classical.choice a.elementary
  obtain ⟨R, _, hR⟩ := schwartzBruhatStage_average_retraction a e
  let toS : BruhatCompactSupport G →ₗ[ℂ] SchwartzBruhat G :=
    Submodule.inclusion fun f hf ↦ BruhatCompactSupport.mem_schwartz (⟨f, hf⟩ : BruhatCompactSupport G)
  let A := R.toLinearMap.comp (toS.comp T)
  have hA (u) : schwartzBruhatStageRealization a e (A u) = (T u).val := by
    funext x
    by_cases hx : x ∈ a.val.1
    · refine (hR _ x).trans (schwartzBruhatStageAverage_eq_of_invariant a _ ?_ x hx)
      exact (mem_schwartzBruhatInvariantSubmodule_iff _ _).mpr fun x z ↦ mul_comm x z.val ▸ hp u z x
    · rw [schwartzBruhatStageRealization_apply, dite_eq_right hx]
      exact (image_eq_zero_of_notMem_tsupport (f := (T u).val) (fun h ↦ hx (hO (.inl (hs u h))))).symm
  have hAc : Continuous A := by
    apply continuous_toElementarySchwartz_of_eval
    intro t
    let y := e.equiv.symm (Multiplicative.ofAdd t)
    obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective y
    obtain ⟨l, hl⟩ := he (x.val : G)
    refine ⟨l, fun u ↦ ?_⟩
    have h := congrFun (hA u) x.val
    rw [schwartzBruhatStageRealization_apply, dite_eq_left x.property] at h
    change (A u) (e.equiv (QuotientGroup.mk x)).toAdd = (T u).val x.val at h
    rw [hx, e.equiv.apply_symm_apply] at h
    exact (hl u).trans h.symm
  let A' := A.codRestrict (bruhatCompactSupportStage a e C) fun u ↦
    (mem_bruhatCompactSupportStage_iff ..).mpr ((hA u).symm ▸ hs u)
  have hAc' : Continuous A' := hAc.subtype_mk _
  exact ((bruhatCompactSupportStage_isEmbedding a e C).continuous.comp hAc').congr fun u ↦
    Subtype.ext (hA u)

/-- Multiplication by a compact cutoff makes pullback from the Schwartz–Bruhat
space continuous into the compact Bruhat test space, even for a nonproper map. -/
theorem schwartzBruhat_cutoffPullback (j : G →ₜ* H) (w : BruhatCompactSupport G) :
    ∃ T : SchwartzBruhat H →L[ℂ] BruhatCompactSupport G, ∀ f x, (T f).val x = w.val x * f (j x) := by
  have hSmooth (f : SchwartzBruhat H) : IsBruhatSmooth (fun x ↦ w.val x * f (j x)) :=
    fun p ↦ isBruhatContDiff_mul ((mem_bruhatSmoothSubmodule_iff _).mp w.property.1 p)
      (isBruhatSmooth_comp_continuousMonoidHom j (schwartzBruhat_isBruhatSmooth f) p)
  let T : SchwartzBruhat H →ₗ[ℂ] BruhatCompactSupport G :=
    { toFun := fun f ↦ ⟨fun x ↦ w.val x * f (j x), (mem_bruhatSmoothSubmodule_iff _).mpr (hSmooth f),
        w.property.2.mul_right⟩
      map_add' := fun f f' ↦ Subtype.ext (funext fun x ↦ mul_add (w.val x) (f (j x)) (f' (j x)))
      map_smul' := fun r f ↦ Subtype.ext (funext fun x ↦ mul_left_comm (w.val x) r (f (j x))) }
  refine ⟨⟨T, ?_⟩, fun _ _ ↦ rfl⟩
  apply SchwartzBruhat.continuous_of_continuous_comp_ofStage
  intro a e
  obtain ⟨kw, hkw, hw, _⟩ := (mem_bruhatSmoothSubmodule_iff _).mp w.property.1 0
  obtain ⟨k, hk, hkj⟩ := exists_good_subgroup_image_in_kernel j a
  let : BarrelledSpace ℂ (SchwartzBruhatStage e) := elementarySchwartz_barrelled
  let : ContinuousSMul ℂ (SchwartzBruhatStage e) := elementarySchwartz_withSeminorms.continuousSMul
  apply continuous_testFamily_of_fixed_support_periods (T.comp (SchwartzBruhat.ofStage a e))
    (kw ⊓ k) (isBruhatGoodSubgroup_inf hkw hk) ⟨tsupport w.val, w.property.2⟩
  · intro u
    exact tsupport_mul_subset_left
  · intro u z x
    change w.val (z.val * x) * schwartzBruhatStageRealization a e u (j (z.val * x)) = _
    rw [hw ⟨z.val, z.property.1⟩ x, map_mul]
    exact congrArg (w.val x * ·) (stage_realization_mul_kernel a e u (hkj ⟨z.val, z.property.2, rfl⟩) (j x))
  · intro x
    let ev : SchwartzBruhatStage e →L[ℂ] ℂ :=
      ⟨(LinearMap.proj (j x)).comp (schwartzBruhatStageRealization a e), continuous_schwartzBruhatStage_eval a e (j x)⟩
    exact ⟨w.val x • ev, fun _ ↦ rfl⟩

/-- The same cutoff pullback is continuous for the compact test topology of
the source. -/
theorem bruhatCompactSupport_cutoffPullback [SecondCountableTopology H] (j : G →ₜ* H) (w : BruhatCompactSupport G) :
    ∃ T : BruhatCompactSupport H →L[ℂ] BruhatCompactSupport G, ∀ f x, (T f).val x = w.val x * f.val (j x) := by
  obtain ⟨A, hA⟩ := schwartzBruhat_cutoffPullback j w
  let i : BruhatCompactSupport H →L[ℂ] SchwartzBruhat H :=
    ⟨Submodule.inclusion (fun f hf ↦ BruhatCompactSupport.mem_schwartz (⟨f, hf⟩ : BruhatCompactSupport H)),
      bruhatCompactSupport_continuous_toSchwartzBruhat⟩
  exact ⟨A.comp i, fun f x ↦ hA (i f) x⟩

section SLocal

open IsDedekindDomain NumberField
open scoped NumberField.AdeleRing

variable {F : Type*} [Field F] [NumberField F] {S : Finset (HeightOneSpectrum (𝓞 F))}

local notation "I" => (SAdeleRing F S)ˣ
local notation "J" => SIdeleQuotient F S
local notation "D" => sProjectedDiagonal F S
attribute [local instance] instSIdeleLocallyCompactSec1 instSIdeleSecondCountableSec1
  instSIdeleQuotientT2Sec1 instSIdeleQuotientLocallyCompactSec1 instSIdeleQuotientSecondCountableSec1
local instance instSIdeleT2CutoffLift : T2Space I := (sIdeleGroup_description F S).2.1

/-- Paper: (12.4.1.4), p. 515. On any compact set of the S-idele quotient
one compact cutoff gives a continuous linear lift operator. Counting
periodization recovers every quotient test supported on the given set. -/
theorem exists_sLocalTrace_commonLiftOperator (C : Set J) (hC : IsCompact C) :
    ∃ (w : BruhatCompactSupport I) (T : BruhatCompactSupport J →L[ℂ] BruhatCompactSupport I),
      (∀ Φ g, (T Φ).val g = w.val g * Φ.val (QuotientGroup.mk g)) ∧
      ∀ Φ : BruhatCompactSupport J, tsupport Φ.val ⊆ C →
        ∀ g : I, HasSum (fun ξ : D ↦ (T Φ).val (ξ.val * g)) (Φ.val (QuotientGroup.mk g)) := by
  obtain ⟨w, hw⟩ := exists_sLocalTraceCutoff C hC
  let j : I →ₜ* J := ⟨QuotientGroup.mk' D, QuotientGroup.continuous_mk⟩
  obtain ⟨T, hT⟩ := bruhatCompactSupport_cutoffPullback j w
  refine ⟨w, T, hT, fun Φ hΦ g ↦ ?_⟩
  have he (ξ : D) : j (ξ.val * g) = j g := by
    rw [map_mul, show j ξ.val = 1 from (QuotientGroup.eq_one_iff _).mpr ξ.property, one_mul]
  simp_rw [hT, he]
  change HasSum (fun ξ : D ↦ w.val (ξ.val * g) * Φ.val (j g)) (Φ.val (j g))
  by_cases hg : Φ.val (j g) = 0
  · simp [hg]
  simpa only [one_mul] using (hw g (hΦ (subset_tsupport _ hg))).mul_right (Φ.val (j g))

end SLocal

end
end RiemannMasullo
