module

public import RiemannMasullo.Ch06_LocalGlobal.Sec1_OutsideUnitPeriods
public import RiemannMasullo.Ch11_ShellStructure.Sec3

/-! # The finite base chosen at the start of the geometric trace comparison -/

public noncomputable section

open Function IsDedekindDomain NumberField Set
open scoped NNReal NumberField.AdeleRing

namespace RiemannMasullo

set_option quotPrecheck false

attribute [local instance] instIdeleClassT2Sec1 instIdeleClassLocallyCompactSec1

variable {F : Type*} [Field F] [NumberField F]
local notation "V" => HeightOneSpectrum (𝓞 F)
local notation "C𝔽" => IdeleClassGroup (𝓞 F) F
local notation "normR(" g ")" => ((↑(ideleClassNorm F g).val : ℝ))

/-- Paper: Theorem 12.5.1.1, p. 520, first paragraph. The finite places in the
base kill the S-class group, contain the primes of the different and all
ramification of the chosen character, control the support in both norm directions,
and give the test its outside-unit periods. The infinite places are implicit. -/
structure IsGeometricTraceBase (φ : BruhatCompactSupport C𝔽) (χ : HeckeCharacter (𝓞 F) F)
    (S : Finset V) : Prop where
  pic : Subsingleton (CommRing.Pic ((S : Set V).integer F))
  different : ∀ v : V, differentIdeal ℤ (𝓞 F) ≤ v.asIdeal → v ∈ S
  character : ∀ v ∉ S, χ.IsUnramifiedAt v
  period : ∀ (a : outsideIntegralIdeleUnits F S) (x : C𝔽), φ.val (QuotientGroup.mk a.val * x) = φ.val x
  support : ∃ B : ℝ, (∀ g ∈ tsupport φ.val, normR(g) < B ∧ (normR(g))⁻¹ < B) ∧
    ∀ v : V, v ∉ S → B < (v.asIdeal.absNorm : ℝ)

/-- Paper: Theorem 12.5.1.1, p. 520, first paragraph. For every compact test and
every Hecke character, all sufficiently large finite bases meet the simultaneous
requirements on the support, the class group and the ramification. -/
theorem eventually_isGeometricTraceBase (φ : BruhatCompactSupport C𝔽)
    (χ : HeckeCharacter (𝓞 F) F) : ∃ T : Finset V, ∀ S : Finset V, T ⊆ S → IsGeometricTraceBase φ χ S := by
  classical
  obtain ⟨P, hP⟩ := eventually_trivial_sIdealClassGroup F
  obtain ⟨U, hU⟩ := bruhatCompactSupport_exists_outsideIntegralIdeleUnits_periods φ
  obtain ⟨A, hA⟩ : ∃ A : Finset V, χ ∈ unramifiedOutside F A :=
    mem_iUnion.mp ((iUnion_unramifiedOutside F).symm ▸ mem_univ χ)
  let R := (Ideal.finite_factors (differentIdeal_ne_bot (A := ℤ) (B := 𝓞 F))).toFinset
  have hn : Continuous (fun x : C𝔽 ↦ normR(x)) :=
    NNReal.continuous_coe.comp (Units.continuous_val.comp (isProperMap_ideleClassNorm F).continuous)
  have hn' := hn.inv₀ (fun x ↦ (NNReal.coe_pos.mpr (Units.zero_lt (ideleClassNorm F x))).ne')
  have hc : IsCompact (tsupport φ.val) := φ.property.2
  obtain ⟨M, hM⟩ := hc.bddAbove_image (hn.max hn').continuousOn
  obtain ⟨N, hN⟩ := exists_nat_gt M
  let L := (Ring.HasFiniteQuotients.finite_absNorm_heightOneSpectrum_le (S := 𝓞 F) N).toFinset
  let T := P ∪ U ∪ A ∪ R ∪ L
  have hp : P ⊆ T := by intro v hv; simp [T, hv]
  have hu : U ⊆ T := by intro v hv; simp [T, hv]
  have ha : A ⊆ T := by intro v hv; simp [T, hv]
  have hr : R ⊆ T := by intro v hv; simp [T, hv]
  have hl : L ⊆ T := Finset.subset_union_right
  refine ⟨T, fun S hS ↦ ⟨hP S (hp.trans hS), ?_, ?_, hU S (hu.trans hS), N, ?_, ?_⟩⟩
  · intro v hv
    apply hS (hr ?_)
    simpa [R] using Ideal.dvd_iff_le.mpr hv
  · intro v hv
    exact hA v (fun h ↦ hv (hS (ha h)))
  · intro g hg
    have h := hM ⟨g, hg, rfl⟩
    exact ⟨(le_max_left _ _).trans_lt (h.trans_lt hN), (le_max_right _ _).trans_lt (h.trans_lt hN)⟩
  · intro v hv
    by_contra! h
    apply hv (hS (hl ?_))
    have h' : v.asIdeal.absNorm ≤ N := by exact_mod_cast h
    simpa only [L, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] using h'

/-- Every finite set of places is contained in a finite union of complete fibres
over rational primes, as used in the enumeration of the primary shells. -/
theorem exists_saturated_finitePlace_superset (T : Finset V) :
    ∃ S : Finset V, T ⊆ S ∧ ∀ v ∈ S, ∀ w : V, w.under (𝓞 ℚ) = v.under (𝓞 ℚ) → w ∈ S := by
  classical
  let Q := T.image (fun v ↦ v.under (𝓞 ℚ))
  let S := Q.biUnion (fun p ↦ (finite_nuclearityPlacesAbove (F := F) p).toFinset)
  refine ⟨S, fun v hv ↦ Finset.mem_biUnion.mpr ⟨_, Finset.mem_image_of_mem _ hv,
    (finite_nuclearityPlacesAbove (F := F) _).mem_toFinset.mpr rfl⟩, ?_⟩
  intro v hv w he
  obtain ⟨p, hp, hvp⟩ := Finset.mem_biUnion.mp hv
  exact Finset.mem_biUnion.mpr ⟨p, hp, (finite_nuclearityPlacesAbove (F := F) p).mem_toFinset.mpr
    (he.trans ((finite_nuclearityPlacesAbove (F := F) p).mem_toFinset.mp hvp))⟩

end RiemannMasullo
