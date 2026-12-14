module

public import RiemannMasullo.Ch07_PeriodicSchauderBases.Sec3b
public import Mathlib.FieldTheory.AbsoluteGaloisGroup
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Topology.Instances.ZMod
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.RingTheory.Algebraic.Cardinality

/-! # Characters of the abelian Galois group and the regular average on the cyclic group of order three -/

@[expose] public noncomputable section

namespace RiemannMasullo

section GaloisCharacters

open scoped Topology

variable (F : Type*) [Field F] [hF : NumberField F]

local notation "P" => Field.absoluteGaloisGroupAbelianization F

include hF

/-- Paper: Remark 7.3.2.1, p. 332. The abelian Galois group of a number field
has a countable neighborhood basis of open subgroups at the identity. Each
quotient by a basic subgroup and its character group are finite.
Deviation: Lean uses the topological abelianization of the absolute Galois
group for the canonically isomorphic group `Gal(Fᵃᵇ/F)`. -/
theorem abelianGaloisGroup_exists_openSubgroup_basis :
    ∃ U : ℕ → OpenSubgroup P,
      (𝓝 (1 : P)).HasBasis (fun _ : ℕ ↦ True) (fun n ↦ (U n : Set P)) ∧
      ∀ n, Finite (P ⧸ (U n).toSubgroup) ∧
        Finite (PontryaginDual (P ⧸ (U n).toSubgroup)) := by
  classical
  let K := AlgebraicClosure F
  let G := Field.absoluteGaloisGroup F
  let : Countable F := Countable.of_moduleFinite (R := ℚ)
  let : Countable K := by
    apply Cardinal.mk_le_aleph0_iff.mp
    apply Cardinal.lift_le_aleph0.mp
    exact (Algebra.IsAlgebraic.lift_cardinalMk_le_max F K).trans
      (max_le (Cardinal.lift_le_aleph0.mpr Cardinal.mk_le_aleph0) le_rfl)
  obtain ⟨s, hs⟩ := exists_surjective_nat (Finset K)
  let E (n : ℕ) : IntermediateField F K := IntermediateField.adjoin F (s n : Set K)
  let V (n : ℕ) : OpenSubgroup G :=
    have : FiniteDimensional F (E n) :=
      IntermediateField.finiteDimensional_adjoin fun x _ ↦ Algebra.IsIntegral.isIntegral x
    ⟨(E n).fixingSubgroup, (E n).fixingSubgroup_isOpen⟩
  have hV : (𝓝 (1 : G)).HasBasis (fun _ : ℕ ↦ True) (fun n ↦ (V n : Set G)) := by
    apply Filter.hasBasis_iff.mpr
    intro W
    refine ⟨fun hW ↦ ?_, fun ⟨n, _, hn⟩ ↦ Filter.mem_of_superset
      ((V n).isOpen.mem_nhds (V n).one_mem) hn⟩
    obtain ⟨L, hL, hLW⟩ := (krullTopology_mem_nhds_one_iff F K W).mp hW
    have : FiniteDimensional F L := hL
    obtain ⟨t, ht⟩ := IntermediateField.essFiniteType_iff.mp
      (show Algebra.EssFiniteType F L from inferInstance)
    obtain ⟨n, rfl⟩ := hs t
    refine ⟨n, trivial, ?_⟩
    change ((E n).fixingSubgroup : Set (K ≃ₐ[F] K)) ⊆ W
    rwa [show E n = L from ht]
  let q : G →* P := QuotientGroup.mk' (commutator G).topologicalClosure
  have hq : IsOpenQuotientMap q := QuotientGroup.isOpenQuotientMap_mk
  let U (n : ℕ) : OpenSubgroup P :=
    ⟨(V n).toSubgroup.map q, by
      change IsOpen (q '' (V n : Set G))
      exact hq.isOpenMap _ (V n).isOpen⟩
  refine ⟨U, ?_, fun n ↦ ?_⟩
  · change (𝓝 (1 : P)).HasBasis (fun _ : ℕ ↦ True) (fun n ↦ q '' (V n : Set G))
    simpa only [hq.map_nhds_eq, map_one] using hV.map q
  · let : CompactSpace G := inferInstanceAs (CompactSpace (K ≃ₐ[F] K))
    let : DiscreteTopology (P ⧸ (U n).toSubgroup) := QuotientGroup.discreteTopology (U n).isOpen
    exact ⟨finite_of_compact_of_discrete, inferInstance⟩

/-- Paper: Remark 7.3.2.1, p. 332. Every continuous character factors through
a quotient by a subgroup in the chosen countable basis. Pulling back the
quotient characters and taking their union gives the whole dual.
Deviation: Lean represents `Gal(Fᵃᵇ/F)` by the topological abelianization
of the absolute Galois group. -/
theorem abelianGaloisGroup_dual_eq_iUnion_pullbacks (U : ℕ → OpenSubgroup P)
    (hU : (𝓝 (1 : P)).HasBasis (fun _ : ℕ ↦ True) (fun n ↦ (U n : Set P))) :
    (Set.univ : Set (PontryaginDual P)) = ⋃ n : ℕ,
      Set.range (fun χ : PontryaginDual (P ⧸ (U n).toSubgroup) ↦
        χ.comp ⟨QuotientGroup.mk' (U n).toSubgroup, QuotientGroup.continuous_mk⟩) := by
  refine Set.Subset.antisymm (fun χ _ ↦ ?_) (Set.subset_univ _)
  have hArc : Circle.centeredArc (Real.pi / 2) ∈ 𝓝 (1 : Circle) := by
    simpa using Circle.hasBasis_centeredArc_div_two_pow.mem_of_mem (i := 0) trivial
  have hpre : χ ⁻¹' Circle.centeredArc (Real.pi / 2) ∈ 𝓝 (1 : P) :=
    χ.continuous.continuousAt.preimage_mem_nhds (by
      change Circle.centeredArc (Real.pi / 2) ∈ 𝓝 (χ 1)
      rwa [map_one])
  obtain ⟨n, _, hn⟩ := hU.mem_iff.mp hpre
  have hker : (U n).toSubgroup ≤ χ.toMonoidHom.ker := by
    intro g hg
    change χ g = 1
    apply Circle.eq_one_of_forall_pow_mem_centeredArc_pi_div_two
    intro k _
    rw [← map_pow]
    exact hn ((U n).toSubgroup.pow_mem hg k)
  let ψ : PontryaginDual (P ⧸ (U n).toSubgroup) :=
    ⟨QuotientGroup.lift (U n).toSubgroup χ.toMonoidHom hker,
      (QuotientGroup.isQuotientMap_mk (U n).toSubgroup).continuous_iff.mpr χ.continuous⟩
  exact Set.mem_iUnion.mpr ⟨n, ψ, PontryaginDual.ext fun _ ↦ rfl⟩

end GaloisCharacters

section CyclicThree

local notation "C₃" => Multiplicative (ZMod 3)
local notation "a" => Multiplicative.ofAdd (1 : ZMod 3)
local notation "ζ" => Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 3)
local notation "δ[" g "]" => Pi.single (M := fun _ : C₃ ↦ ℂ) g (1 : ℂ)
local notation "L[" g "]" => ContinuousLinearEquiv.piCongrLeft ℂ (fun _ : C₃ ↦ ℂ) (Equiv.mulLeft g)

/-- Paper: Example 7.3.3.6, p. 340. The character on the cyclic group of order
three is the standard circle character on the integers modulo three. -/
def cyclicThreeCharacter : PontryaginDual C₃ :=
  ⟨(ZMod.toCircle (N := 3)).toMonoidHom, continuous_of_discreteTopology⟩

/-- Paper: Example 7.3.3.6, p. 340. The character sends the generator
to the specified root of unity `exp(2πi/3)`. -/
theorem cyclicThreeCharacter_apply_generator :
    (cyclicThreeCharacter a : ℂ) = ζ := by
  change (ZMod.toCircle (N := 3) (1 : ZMod 3) : ℂ) = ζ
  simpa only [Nat.cast_one, Nat.cast_ofNat, mul_one] using ZMod.toCircle_natCast (N := 3) 1

/-- Paper: Example 7.3.3.6, p. 340. In the basis indexed by `1, a, a²`,
the vector `v` has coefficients `1/3, ζ²/3, ζ/3`. -/
def cyclicThreeIsotypicVector : C₃ → ℂ :=
  (3 : ℂ)⁻¹ • (δ[1] + ζ ^ 2 • δ[a] + ζ • δ[a ^ 2])

private theorem cyclicThree_translate_apply (g : C₃) (u : C₃ → ℂ) (x : C₃) :
    L[g] u x = u (g⁻¹ * x) := by
  change Equiv.piCongrLeft (fun _ : C₃ ↦ ℂ) (Equiv.mulLeft g) u x = _
  rw [Equiv.piCongrLeft_apply_eq_cast]
  rfl

private theorem cyclicThree_translate_single (g h : C₃) : L[g] δ[h] = δ[g * h] := by
  funext x
  simp only [cyclicThree_translate_apply, Pi.single_apply, inv_mul_eq_iff_eq_mul]

private theorem cyclicThree_star_character (g : C₃) :
    star (cyclicThreeCharacter g : ℂ) = (cyclicThreeCharacter g⁻¹ : ℂ) := by
  rw [map_inv]
  exact (Circle.coe_inv_eq_conj _).symm

/-- Paper: Example 7.3.3.6, p. 340. The normalized character average sends
the basis vector at the identity to the displayed vector `v`. -/
theorem cyclicThree_projector_single_one :
    finiteRegularIsotypicProjector cyclicThreeCharacter δ[1] = cyclicThreeIsotypicVector := by
  classical
  let e : Fin 3 ≃ C₃ := (ZMod.finEquiv 3).toEquiv.trans Multiplicative.ofAdd
  let w (g : C₃) : C₃ → ℂ := star (cyclicThreeCharacter g : ℂ) • L[g] δ[1]
  have hsum : (∑ g : C₃, w g) = w 1 + w a + w (a ^ 2) := by
    calc
      (∑ g : C₃, w g) = ∑ i : Fin 3, w (e i) :=
        (Fintype.sum_equiv e (w ∘ e) w (fun _ ↦ rfl)).symm
      _ = _ := Fin.sum_univ_three _
  have haInv : a⁻¹ = a ^ 2 := by decide
  have haSqInv : (a ^ 2)⁻¹ = a := by decide
  have hχsq : (cyclicThreeCharacter (a ^ 2) : ℂ) = ζ ^ 2 := by
    rw [map_pow, Circle.coe_pow, cyclicThreeCharacter_apply_generator]
  calc
    finiteRegularIsotypicProjector cyclicThreeCharacter δ[1] = (3 : ℂ)⁻¹ • ∑ g, w g := by
      rw [finiteRegularIsotypicProjector, Fintype.card_multiplicative, ZMod.card]
      simp only [Nat.cast_ofNat, smul_apply, sum_apply, ContinuousLinearEquiv.coe_coe, w]
    _ = cyclicThreeIsotypicVector := by
      rw [hsum]
      simp only [w, cyclicThree_translate_single, mul_one, cyclicThree_star_character, inv_one,
        haInv, haSqInv, map_one, Circle.coe_one, one_smul, hχsq,
        cyclicThreeCharacter_apply_generator, cyclicThreeIsotypicVector]

private theorem cyclicThree_generator_cube : a ^ 3 = 1 := by decide

/-- Paper: Example 7.3.3.6, p. 340. Left translation by the generator takes
the basis vector at its square to the basis vector at the identity. -/
theorem cyclicThree_translate_single_sq :
    L[a] δ[a ^ 2] = δ[1] := by
  rw [cyclicThree_translate_single, ← pow_succ', cyclicThree_generator_cube]

/-- Paper: Example 7.3.3.6, p. 340. Left translation by `a` rotates the
coefficients of `v` to `ζ/3, 1/3, ζ²/3`. -/
theorem cyclicThree_translate_isotypicVector :
    L[a] cyclicThreeIsotypicVector = (3 : ℂ)⁻¹ • (ζ • δ[1] + δ[a] + ζ ^ 2 • δ[a ^ 2]) := by
  simp only [cyclicThreeIsotypicVector, map_smul, map_add]
  rw [cyclicThree_translate_single_sq]
  simp only [cyclicThree_translate_single, mul_one, ← pow_two]
  rw [add_comm _ (ζ • δ[1]), ← add_assoc]

/-- Paper: Example 7.3.3.6, p. 340. The translated vector equals `ζ v`. -/
theorem cyclicThree_isotypicVector_eigenvalue :
    L[a] cyclicThreeIsotypicVector = ζ • cyclicThreeIsotypicVector := by
  have hζ : ζ ^ 3 = 1 := by
    rw [← cyclicThreeCharacter_apply_generator, ← Circle.coe_pow, ← map_pow,
      cyclicThree_generator_cube, map_one, Circle.coe_one]
  rw [cyclicThree_translate_isotypicVector, cyclicThreeIsotypicVector, smul_comm ζ (3 : ℂ)⁻¹]
  congr 1
  rw [smul_add, smul_add, smul_smul, smul_smul, ← pow_succ', hζ, one_smul, ← pow_two]

/-- Paper: Example 7.3.3.6, p. 340. For each group element the conjugate
character value times the translate of `v` equals `v`. -/
theorem cyclicThree_weightedTranslate_isotypicVector (g : C₃) :
    star (cyclicThreeCharacter g : ℂ) • L[g] cyclicThreeIsotypicVector =
      cyclicThreeIsotypicVector := by
  have hmul (k l : C₃) :
      L[k * l] cyclicThreeIsotypicVector = L[k] (L[l] cyclicThreeIsotypicVector) := by
    funext x
    simp only [cyclicThree_translate_apply, mul_inv_rev, mul_assoc]
  have hcases : ∀ k : C₃, k = 1 ∨ k = a ∨ k = a ^ 2 := by decide
  have heigen : L[g] cyclicThreeIsotypicVector =
      (cyclicThreeCharacter g : ℂ) • cyclicThreeIsotypicVector := by
    rcases hcases g with rfl | rfl | rfl
    · funext x
      simp only [cyclicThree_translate_apply, inv_one, one_mul, map_one, Circle.coe_one, one_smul]
    · rw [cyclicThreeCharacter_apply_generator]
      exact cyclicThree_isotypicVector_eigenvalue
    · rw [pow_two, hmul, cyclicThree_isotypicVector_eigenvalue, map_smul,
        cyclicThree_isotypicVector_eigenvalue, smul_smul, map_mul, Circle.coe_mul,
        cyclicThreeCharacter_apply_generator]
  rw [heigen, cyclicThree_star_character, smul_smul, ← Circle.coe_mul, ← map_mul,
    inv_mul_cancel, map_one, Circle.coe_one, one_smul]

/-- Paper: Example 7.3.3.6, p. 340. Averaging the displayed vector `v`
a second time fixes it. -/
theorem cyclicThree_projector_isotypicVector :
    finiteRegularIsotypicProjector cyclicThreeCharacter cyclicThreeIsotypicVector =
      cyclicThreeIsotypicVector := by
  funext x
  rw [finiteRegularIsotypicProjector_apply]
  have hterm (g : C₃) :
      star (cyclicThreeCharacter g : ℂ) * cyclicThreeIsotypicVector (g⁻¹ * x) =
        cyclicThreeIsotypicVector x := by
    simpa only [Pi.smul_apply, smul_eq_mul, cyclicThree_translate_apply] using
      congrFun (cyclicThree_weightedTranslate_isotypicVector g) x
  simp only [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_mul]

end CyclicThree

end RiemannMasullo
