module

public import RiemannMasullo.Ch06_LocalGlobal.Sec1
public import RiemannMasullo.AppD_SchwartzBruhat.Sec3b

/-!
# Outside-unit periods of global Bruhat tests

The complementary unit groups of (6.1.2.2), p. 288, fix a given compact Bruhat
test on the idele classes once a single finite set of places is included in S.
This gives the outside-unit invariance used in Theorem 12.4.1.1, p. 515.
-/

public noncomputable section

open Function Set Filter Topology

namespace RiemannMasullo

section Periods

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G]

/-- Restricting the compactly generated annihilator of a Bruhat period group to
a compact group gives a finitely generated discrete group of characters. Their
common kernel therefore consists of periods of the original test. -/
private theorem exists_finite_angular_period_characters {L : Type*} [CommGroup L]
    [TopologicalSpace L] [IsTopologicalGroup L] [CompactSpace L] (p : L →ₜ* G)
    {f : G → ℂ} (hf : IsBruhatContDiff 0 f) :
    ∃ B : Finset (PontryaginDual L),
      (∀ ψ ∈ B, ∃ χ : PontryaginDual G, ψ = χ.comp p) ∧
        ∀ k : L, (∀ ψ ∈ B, ψ k = 1) → ∀ x, f (p k * x) = f x := by
  classical
  obtain ⟨H, hH, hp, _⟩ := hf
  let A := lcaAnnihilator H
  let res : A →ₜ* PontryaginDual L := (PontryaginDual.map p).comp ⟨A.subtype, continuous_subtype_val⟩
  obtain ⟨C, _, hc, hgen⟩ := hH.2.2
  have hfin : (res '' C).Finite := (hc.image res.continuous).finite_of_discrete
  refine ⟨hfin.toFinset, ?_, ?_⟩
  · intro ψ hψ
    obtain ⟨χ, _, rfl⟩ := hfin.mem_toFinset.mp hψ
    exact ⟨χ.val, rfl⟩
  · intro k hk
    apply hp ⟨p k, ?_⟩
    rw [← lcaDualAnnihilator_annihilator H hH.1, mem_lcaDualAnnihilator_iff]
    let ev : A →* Circle :=
      { toFun := fun η ↦ res η k
        map_one' := rfl
        map_mul' := fun _ _ ↦ rfl }
    have ht : ⊤ ≤ ev.ker := hgen ▸ (Subgroup.closure_le _).mpr
      (fun η hη ↦ hk (res η) (hfin.mem_toFinset.mpr (mem_image_of_mem _ hη)))
    exact fun η ↦ ht (Subgroup.mem_top η)

/-- A Bruhat test has an open group of angular periods when every character has
open kernel on the compact angular group. -/
theorem IsBruhatContDiff.exists_open_angular_periods (K : Subgroup G) [CompactSpace K]
    {f : G → ℂ} (hf : IsBruhatContDiff 0 f)
    (hopen : ∀ χ : PontryaginDual G,
      IsOpen (((χ.toMonoidHom.comp K.subtype).ker) : Set K)) :
    ∃ D : Subgroup K, IsOpen (D : Set K) ∧ ∀ d ∈ D, ∀ x, f (d.val * x) = f x := by
  classical
  let p : K →ₜ* G := ⟨K.subtype, continuous_subtype_val⟩
  obtain ⟨B, hB, hper⟩ := exists_finite_angular_period_characters p hf
  let D := ⨅ ψ : B, ψ.val.toMonoidHom.ker
  have hnear : ∀ᶠ k : K in 𝓝 1, ∀ ψ ∈ B, ψ k = 1 := by
    apply B.finite_toSet.eventually_all.mpr
    intro ψ hψ
    obtain ⟨χ, rfl⟩ := hB ψ hψ
    exact (hopen χ).mem_nhds (Subgroup.one_mem _)
  refine ⟨D, D.isOpen_of_mem_nhds (g := 1) ?_, ?_⟩
  · filter_upwards [hnear] with k hk
    exact Subgroup.mem_iInf.mpr fun ψ ↦ hk ψ.val ψ.property
  · intro k hk
    exact hper k fun ψ hψ ↦ Subgroup.mem_iInf.mp hk (⟨ψ, hψ⟩ : B)

end Periods

section OutsideUnits

open IsDedekindDomain NumberField
open scoped NumberField.AdeleRing

set_option quotPrecheck false

variable {F : Type*} [Field F] [NumberField F]

local notation "C𝔽" => IdeleClassGroup (𝓞 F) F

local instance instIdeleClassT2OutsideUnitPeriods : T2Space C𝔽 :=
  (ideleGroup_quotient.{_, 0} F).2.2.2.2.2.1
local instance instIdeleClassLocallyCompactOutsideUnitPeriods : LocallyCompactSpace C𝔽 :=
  (ideleGroup_quotient.{_, 0} F).2.2.2.2.2.2.1

local notation "V" => HeightOneSpectrum (𝓞 F)
local notation "U" => outsideIntegralIdeleUnits F (∅ : Finset V)

/-- A character of the compact group of finite integer units is trivial on all
families equal to one on a finite set of coordinates. The coordinate complements
cover the compact complement of the inverse image of a small circle arc. -/
private theorem outsideUnitCharacter_finite_places (ψ : PontryaginDual U) :
    ∃ T : Finset V, ∀ b : U, (∀ v ∈ T, b.val.val.2 v = 1) → ψ b = 1 := by
  classical
  let : CompactSpace U := isCompact_iff_compactSpace.mp outsideIntegralIdeleUnits_isCompact
  let A := ψ ⁻¹' Circle.centeredArc (Real.pi / 2)
  have ho : IsOpen A := (Circle.isOpen_centeredArc _).preimage ψ.continuous
  have h1 : (1 : U) ∈ A := by
    change ψ 1 ∈ Circle.centeredArc (Real.pi / 2)
    rw [map_one]
    exact mem_of_mem_nhds (by simpa using
      Circle.hasBasis_centeredArc_div_two_pow.mem_of_mem (i := 0) trivial)
  let W (v : V) := {b : U | b.val.val.2 v ≠ 1}
  have hw (v : V) : IsOpen (W v) := by
    have hc : Continuous (fun x : AdeleRing (𝓞 F) F ↦ x.2 v) :=
      (RestrictedProduct.continuous_eval v).comp continuous_snd
    have hi : Continuous (fun x : IdeleGroup (𝓞 F) F ↦ x.val) := Units.continuous_val
    exact isOpen_ne_fun (hc.comp (hi.comp continuous_subtype_val)) continuous_const
  have hcov : Aᶜ ⊆ ⋃ v, W v := by
    intro b hb
    by_contra hn
    have he (v : V) : b.val.val.2 v = 1 := by
      by_contra h
      exact hn (mem_iUnion.mpr ⟨v, h⟩)
    have harch := ((mem_outsideIntegralIdeleUnits_iff b.val).mp b.property).1
    have heq : b = 1 := Subtype.ext (Units.ext (Prod.ext harch (Subtype.ext (funext he))))
    exact hb (heq ▸ h1)
  obtain ⟨T, hT⟩ := ho.isClosed_compl.isCompact.elim_finite_subcover W hw hcov
  have hnear (b : U) (hb : ∀ v ∈ T, b.val.val.2 v = 1) : b ∈ A := by
    by_contra h
    obtain ⟨v, hv, hne⟩ := mem_iUnion₂.mp (hT h)
    exact hne (hb v hv)
  refine ⟨T, fun b hb ↦ Circle.eq_one_of_forall_pow_mem_centeredArc_pi_div_two ?_⟩
  intro n _
  rw [← map_pow]
  apply hnear
  intro v hv
  change b.val.val.2 v ^ n = 1
  rw [hb v hv, one_pow]

/-- Every outside-S group consists of finite integer units, including at the
places in S where its coordinates are one. -/
private theorem outsideIntegralIdeleUnits_le_empty (S : Finset V) :
    outsideIntegralIdeleUnits F S ≤ U := by
  intro a ha
  obtain ⟨harch, hS, hO⟩ := (mem_outsideIntegralIdeleUnits_iff a).mp ha
  refine (mem_outsideIntegralIdeleUnits_iff a).mpr ⟨harch, by simp, fun v _ ↦ ?_⟩
  by_cases hv : v ∈ S
  · have hinv := congrFun (congrArg (fun x : AdeleRing (𝓞 F) F ↦ ⇑x.2) a.inv_val) v
    change (a⁻¹).val.2 v * a.val.2 v = 1 at hinv
    rw [hS v hv, mul_one] at hinv
    rw [hS v hv, hinv]
    exact ⟨one_mem _, one_mem _⟩
  · exact hO v hv

/-- Paper: Theorem 12.4.1.1, p. 515. A compact Bruhat test on the global idele
classes of any number field is fixed by all integral units outside a single finite
set of places. The same test descends at every larger finite stage. -/
theorem bruhatCompactSupport_exists_outsideIntegralIdeleUnits_periods (φ : BruhatCompactSupport C𝔽) :
    ∃ T : Finset V, ∀ S : Finset V, T ⊆ S → ∀ (a : outsideIntegralIdeleUnits F S) (x : C𝔽),
      φ.val (QuotientGroup.mk a.val * x) = φ.val x := by
  classical
  let : CompactSpace U := isCompact_iff_compactSpace.mp outsideIntegralIdeleUnits_isCompact
  let p : U →ₜ* C𝔽 := ⟨(QuotientGroup.mk' _).comp (U).subtype,
    QuotientGroup.continuous_mk.comp continuous_subtype_val⟩
  obtain ⟨B, _, hper⟩ := exists_finite_angular_period_characters p
    ((mem_bruhatSmoothSubmodule_iff _).mp φ.property.1 0)
  choose T hT using fun ψ : B ↦ outsideUnitCharacter_finite_places ψ.val
  refine ⟨Finset.univ.biUnion T, fun S hS a ↦ ?_⟩
  let b : U := ⟨a.val, outsideIntegralIdeleUnits_le_empty S a.property⟩
  apply hper b
  intro ψ hψ
  let j : B := ⟨ψ, hψ⟩
  exact hT j b fun v hv ↦ ((mem_outsideIntegralIdeleUnits_iff a.val).mp a.property).2.1 v
    (hS (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hv⟩))

end OutsideUnits

end RiemannMasullo
