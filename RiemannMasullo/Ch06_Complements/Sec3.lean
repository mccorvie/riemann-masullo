module

public import RiemannMasullo.Ch06_Complements.Sec2
public import Mathlib.RepresentationTheory.Homological.GroupHomology.Basic
import Mathlib.RepresentationTheory.Homological.GroupHomology.Functoriality
import Mathlib.RepresentationTheory.Homological.GroupHomology.Shapiro
import RiemannMasullo.ForMathlib.NumberTheory.NumberField.Completion.FinitePlace

/-! # Higher Tor of the additive Schwartz–Bruhat spaces

Masullo, §§6.3–6.4. The right action on coefficients is inverse-multiplication
pullback. The topology on algebraic Tor comes from the inhomogeneous bar chains.
-/

@[expose] public noncomputable section

namespace RiemannMasullo

open CategoryTheory IsDedekindDomain NumberField Set
open scoped NumberField.AdeleRing

set_option quotPrecheck false

universe u

section RightAction

variable {Γ E : Type u} [CommGroup Γ] [AddCommGroup E] [Module ℂ E]
variable (ρ : Representation ℂ Γ E)

/-- Paper: §6.3.1, p. 294. Regard the given action as a right action of the
abelian group. Mathlib encodes it by the left representation at the inverse
element. The universe lift puts the complex scalars in the universe of the group.
Deviation: The convention is parameterized by the action so the local and
global spaces can use the same bar construction. -/
def SchwartzBar.leftRepresentation : Representation (ULift.{u} ℂ) Γ E :=
  let τ := ρ.comp invMonoidHom
  { toFun := fun g ↦ (τ g).restrictScalars (ULift.{u} ℂ)
    map_one' := congrArg (LinearMap.restrictScalars (ULift.{u} ℂ)) τ.map_one
    map_mul' := fun g h ↦ congrArg (LinearMap.restrictScalars (ULift.{u} ℂ)) (τ.map_mul g h) }

end RightAction

local notation "Tor(" τ ", " j ")" =>
  (((Rep.Tor _ _ j).obj (Rep.of (SchwartzBar.leftRepresentation τ))).obj
    (Rep.trivial _ _ (ULift ℂ)))

namespace SchwartzBar

variable {Γ E : Type u} [CommGroup Γ] [AddCommGroup E] [Module ℂ E]
variable (ρ : Representation ℂ Γ E)

local notation "A" => Rep.of (leftRepresentation ρ)

/-- Paper: §6.3.1, p. 294. In degree zero the free bar resolution has the
empty symbol as basis over the group algebra. Its augmentation sums the
complex coefficients of that symbol. -/
theorem augmentation_empty_symbol (r : MonoidAlgebra (ULift.{u} ℂ) Γ) :
    ((Rep.barResolution (ULift.{u} ℂ) Γ).π.f 0).hom (Finsupp.single Fin.elim0 r) =
      r.coeff.sum (fun _ c ↦ c) := by
  classical
  let k := ULift.{u} ℂ
  let aug : ((Fin 0 → Γ) →₀ MonoidAlgebra k Γ) →ₗ[k] k :=
    ((Rep.barResolution k Γ).π.f 0).hom.toLinearMap
  change aug (Finsupp.single Fin.elim0 r) = _
  induction r using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [Finsupp.single_add, map_add, ha, hb, MonoidAlgebra.coeff_add, Finsupp.sum_add_index']
    · simp
    · simp
  | single g c =>
    change (Rep.standardComplex.ε k Γ).hom
      ((Rep.diagonalSuccIsoFree k Γ 0).inv.hom
        (Finsupp.single Fin.elim0 (MonoidAlgebra.single g c))) = _
    simp only [Rep.diagonalSuccIsoFree, Rep.diagonalSuccIsoTensorTrivial, Iso.trans_inv,
      Rep.hom_comp, Representation.IntertwiningMap.comp_apply, Rep.mkIso_inv,
      ConcreteCategory.hom_ofHom, Action.tensorObj_V, Rep.tensor_V, Rep.tensor_ρ,
      Representation.Equiv.coe_toIntertwiningMap]
    rw [Representation.leftRegularTensorTrivialIsoFree_symm_apply_single_single]
    change (Rep.standardComplex.ε k Γ).hom
      (Representation.linearizeMap (Action.diagonalSuccIsoTensorTrivial Γ 0).inv
        (Representation.LinearizeMonoidal.μ (Action.leftRegular Γ)
          (Action.trivial Γ (Fin 0 → Γ))
          (TensorProduct.tmul k (MonoidAlgebra.single g 1) (MonoidAlgebra.single Fin.elim0 c)))) = _
    erw [Representation.LinearizeMonoidal.μ_apply_single_single, one_mul,
      Representation.linearizeMap_single]
    change Finsupp.linearCombination k (fun _ ↦ (1 : k)) (Finsupp.single _ c) = _
    simp [MonoidAlgebra.coeff_single]

/-- Paper: §6.3.1, p. 294. On a symbol, the first face applies the given
right action to the coefficient. The remaining alternating faces multiply
neighbors, with the final face dropping the last entry. -/
theorem differential_single (n : ℕ) (g : Fin (n + 1) → Γ) (f : E) :
    groupHomology.inhomogeneousChains.d A n (Finsupp.single g f) =
      Finsupp.single (fun i ↦ g i.succ) (ρ (g 0) f) +
        ∑ i : Fin (n + 1), (-1 : ℂ) ^ (i.val + 1) •
          Finsupp.single (Fin.contractNth i (· * ·) g) f := by
  rw [groupHomology.inhomogeneousChains.d_single]
  have h : (Rep.of (leftRepresentation ρ)).ρ (g 0)⁻¹ f = ρ (g 0) f := by
    change ρ ((g 0)⁻¹)⁻¹ f = ρ (g 0) f
    rw [inv_inv]
  rw [h]
  rfl

variable [TopologicalSpace E]

/-- Paper: §6.3.1, p. 294. The chain group of finitely supported families
indexed by bar symbols has the locally convex final topology for the
inclusions of its coefficient summands. -/
@[instance_reducible]
def chainTopology (Γ E : Type*) [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    (j : ℕ) : TopologicalSpace ((Fin j → Γ) →₀ E) :=
  locallyConvexFinalTopology (X := fun _ : Fin j → Γ ↦ E) Finsupp.lsingle

private theorem chainSeminorms (j : ℕ) :
    letI := chainTopology Γ E j
    WithSeminorms (Subtype.val :
      {p : Seminorm ℂ ((Fin j → Γ) →₀ E) //
        ∀ g : Fin j → Γ, Continuous (p ∘ Finsupp.lsingle (R := ℂ) g)} → _) := by
  let := chainTopology Γ E j
  exact ⟨rfl⟩

private theorem continuous_chainSingle [PolynormableSpace ℂ E] (j : ℕ) (g : Fin j → Γ) :
    letI := chainTopology Γ E j
    Continuous (Finsupp.lsingle (R := ℂ) (M := E) g) := by
  let := chainTopology Γ E j
  let := PolynormableSpace.isTopologicalAddGroup ℂ E
  exact (chainSeminorms (Γ := Γ) (E := E) j).continuous_of_continuous_comp
    (Finsupp.lsingle g) (fun p ↦ p.property g)

/-- Paper: §6.3.1, p. 294. Evaluation at the empty symbol identifies the
degree-zero chain space homeomorphically with the coefficient space. -/
theorem chainTopology_zero [PolynormableSpace ℂ E] :
    @IsHomeomorph ((Fin 0 → Γ) →₀ E) E (chainTopology Γ E 0) _
      (fun c ↦ c Fin.elim0) := by
  let := chainTopology Γ E 0
  let ev : ((Fin 0 → Γ) →₀ E) →ₗ[ℂ] E := Finsupp.lapply Fin.elim0
  have hev : Continuous ev := by
    refine continuous_of_locallyConvexFinalTopology (X := fun _ : Fin 0 → Γ ↦ E)
      (Finsupp.lsingle (R := ℂ)) ev ?_
    intro g
    have h : g = Fin.elim0 := Subsingleton.elim _ _
    subst g
    change Continuous (ev ∘ₗ Finsupp.lsingle Fin.elim0)
    simpa only [ev, Finsupp.lapply_comp_lsingle_same, LinearMap.id_coe] using
      (continuous_id : Continuous (id : E → E))
  let h : ((Fin 0 → Γ) →₀ E) ≃ₜ E :=
    { toFun := ev
      invFun := Finsupp.lsingle Fin.elim0
      left_inv := fun c ↦ Finsupp.ext fun g ↦ by
        have h : g = Fin.elim0 := Subsingleton.elim _ _
        subst g
        exact Finsupp.single_eq_same
      right_inv := fun _ ↦ Finsupp.single_eq_same
      continuous_toFun := hev
      continuous_invFun := continuous_chainSingle 0 Fin.elim0 }
  exact (show IsHomeomorph (h : ((Fin 0 → Γ) →₀ E) → E) from h.isHomeomorph)

/-- Paper: §6.3.1, p. 294. If each group element acts continuously, all the
bar differentials are continuous for the locally convex direct sum topologies. -/
theorem continuous_differential [PolynormableSpace ℂ E] (hρ : ∀ g, Continuous (ρ g))
    (n : ℕ) :
    @Continuous ((Fin (n + 1) → Γ) →₀ E) ((Fin n → Γ) →₀ E)
      (chainTopology Γ E (n + 1)) (chainTopology Γ E n)
      (groupHomology.inhomogeneousChains.d A n) := by
  let := chainTopology Γ E (n + 1)
  let := chainTopology Γ E n
  have h := chainSeminorms (Γ := Γ) (E := E) n
  let := h.toPolynormableSpace
  let := h.isTopologicalAddGroup
  let := h.continuousSMul
  let d := (groupHomology.inhomogeneousChains.d A n).hom
  let dℂ : ((Fin (n + 1) → Γ) →₀ E) →ₗ[ℂ] ((Fin n → Γ) →₀ E) :=
    { toAddHom := d.toAddHom
      map_smul' := fun c f ↦ d.map_smul (ULift.up c) f }
  change Continuous dℂ
  refine continuous_of_locallyConvexFinalTopology (X := fun _ : Fin (n + 1) → Γ ↦ E)
    (Finsupp.lsingle (R := ℂ)) dℂ ?_
  intro g
  change Continuous (fun f : E ↦ groupHomology.inhomogeneousChains.d A n (Finsupp.single g f))
  have hd := funext (differential_single ρ n g)
  rw [hd]
  exact ((continuous_chainSingle (E := E) n (fun i ↦ g i.succ)).comp (hρ (g 0))).add
    (continuous_finsetSum _ fun i _ ↦
      (continuous_chainSingle (E := E) n (Fin.contractNth i (· * ·) g)).const_smul ((-1 : ℂ) ^ (i.val + 1)))

/-- Paper: §6.3.1, p. 294. The cycles have the subspace topology induced by
their canonical inclusion into the locally convex space of bar chains. -/
@[instance_reducible]
def cycleTopology (j : ℕ) : TopologicalSpace (groupHomology.cycles A j) :=
  TopologicalSpace.induced (groupHomology.iCycles A j) (chainTopology Γ E j)

/-- Paper: §6.3.1, p. 294. Including the cycles into the locally convex
chain space is a topological embedding. -/
theorem isEmbedding_iCycles (j : ℕ) :
    letI := chainTopology Γ E j
    letI := cycleTopology ρ j
    Topology.IsEmbedding (groupHomology.iCycles A j) := by
  let := chainTopology Γ E j
  let := cycleTopology ρ j
  exact ⟨⟨rfl⟩, (ModuleCat.mono_iff_injective (groupHomology.iCycles A j)).mp inferInstance⟩

/-- Paper: §6.3.1, p. 294. Send a cycle to its class modulo algebraic
boundaries, using the canonical identification of bar homology with Tor
against the trivial scalar module. -/
def torClass (j : ℕ) : groupHomology.cycles A j ⟶ Tor(ρ, j) :=
  groupHomology.π A j ≫ (groupHomologyIsoTor A j).hom

/-- Paper: §6.3.1, p. 294. A cycle represents zero in algebraic Tor
exactly when it is the boundary of a chain one degree higher. -/
theorem torClass_eq_zero_iff (j : ℕ) (z : groupHomology.cycles A j) :
    torClass ρ j z = 0 ↔ z ∈ range (groupHomology.toCycles A (j + 1) j) := by
  let K := groupHomology.inhomogeneousChains A
  let B := ShortComplex.mk (K.toCycles (j + 1) j) (K.homologyπ j)
    (K.toCycles_comp_homologyπ (j + 1) j)
  have hj : (ComplexShape.down ℕ).prev j = j + 1 :=
    (ComplexShape.down ℕ).prev_eq' (show (ComplexShape.down ℕ).Rel (j + 1) j from rfl)
  have hB : B.Exact := B.exact_of_g_is_cokernel (K.homologyIsCokernel (j + 1) j hj)
  have h := hB.moduleCat_range_eq_ker
  change torClass ρ j z = 0 ↔ z ∈ (LinearMap.range B.f.hom : Set B.X₂)
  rw [h]
  change torClass ρ j z = 0 ↔ groupHomology.π A j z = 0
  let e := (groupHomologyIsoTor A j).hom
  have he := (ModuleCat.mono_iff_injective e).mp (inferInstanceAs (Mono (groupHomologyIsoTor A j).hom))
  change e (groupHomology.π A j z) = 0 ↔ _
  change e.hom (groupHomology.π A j z) = 0 ↔ _
  rw [← map_zero e.hom]
  exact he.eq_iff

/-- Paper: §6.3.1, p. 294. Tor carries the quotient of the subspace
topology on cycles via the canonical class map. -/
@[instance_reducible]
def torTopology (j : ℕ) : TopologicalSpace Tor(ρ, j) :=
  TopologicalSpace.coinduced (torClass ρ j) (cycleTopology ρ j)

private theorem torClass_isOpenQuotientMap (j : ℕ) :
    letI := cycleTopology ρ j
    letI := torTopology ρ j
    IsOpenQuotientMap (torClass ρ j) := by
  let := chainTopology Γ E j
  let := cycleTopology ρ j
  let := torTopology ρ j
  let := (chainSeminorms (Γ := Γ) (E := E) j).isTopologicalAddGroup
  let : ContinuousAdd (groupHomology.cycles A j) :=
    continuousAdd_induced (groupHomology.iCycles A j).hom.toAddMonoidHom
  have hπ : Epi (groupHomology.π A j) := inferInstance
  have he : Epi (torClass ρ j) := by
    unfold torClass
    infer_instance
  let f := (torClass ρ j).hom.toAddMonoidHom
  have hf : Topology.IsQuotientMap f :=
    ⟨⟨rfl⟩, (ModuleCat.epi_iff_surjective (torClass ρ j)).mp he⟩
  exact AddMonoidHom.isOpenQuotientMap_of_isQuotientMap hf

private theorem preimage_zero_torClass (j : ℕ) :
    torClass ρ j ⁻¹' ({0} : Set Tor(ρ, j)) =
      range (groupHomology.toCycles A (j + 1) j) :=
  Set.ext fun z ↦ torClass_eq_zero_iff ρ j z

/-- Paper: §6.3.1, p. 294. The closure of zero in Tor is the image of
the closure, taken in the cycles, of the algebraic boundaries. -/
theorem closure_zero_tor (j : ℕ) :
    letI := cycleTopology ρ j
    letI := torTopology ρ j
    closure ({0} : Set Tor(ρ, j)) =
      torClass ρ j '' closure (range (groupHomology.toCycles A (j + 1) j)) := by
  let := cycleTopology ρ j
  let := torTopology ρ j
  have hq := torClass_isOpenQuotientMap ρ j
  calc
    closure ({0} : Set Tor(ρ, j)) =
        torClass ρ j '' (torClass ρ j ⁻¹' closure {0}) :=
      (hq.surjective.image_preimage _).symm
    _ = _ := by
      rw [hq.isOpenMap.preimage_closure_eq_closure_preimage hq.continuous,
        preimage_zero_torClass]

end SchwartzBar

private theorem SchwartzBar.denseBoundaries_iff_closure_zero
    {Γ E : Type u} [CommGroup Γ] [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    (τ : Representation ℂ Γ E) (j : ℕ) :
    letI := SchwartzBar.cycleTopology τ j
    letI := SchwartzBar.torTopology τ j
    DenseRange (groupHomology.toCycles (Rep.of (SchwartzBar.leftRepresentation τ)) (j + 1) j) ↔
      closure ({0} : Set Tor(τ, j)) = univ := by
  let := SchwartzBar.cycleTopology τ j
  let := SchwartzBar.torTopology τ j
  have hq := SchwartzBar.torClass_isOpenQuotientMap τ j
  constructor
  · intro hd
    rw [SchwartzBar.closure_zero_tor, hd.closure_range, image_univ, hq.surjective.range_eq]
  · intro ht z
    rw [← SchwartzBar.preimage_zero_torClass,
      ← hq.isOpenMap.preimage_closure_eq_closure_preimage hq.continuous, ht]
    trivial

section Local

variable (F : Type u) [Field F] [NumberField F]
variable (S : Finset (HeightOneSpectrum (𝓞 F)))

local notation "ρ" => schwartzBruhatUnitRepresentation.comp (sUnitEmbedding F S)

local notation "Γₛ" => ((S : Set (HeightOneSpectrum (𝓞 F))).integer F)ˣ
local notation "Eₛ" => SchwartzBruhat (Multiplicative (SAdeleRing F S))
local notation "BarRep(" τ ")" => Rep.of (SchwartzBar.leftRepresentation τ)
local notation "Aₛ" => BarRep(ρ)
local notation "Logₛ" => (InfinitePlace F → ℝ)

/-- Paper: Theorem 6.3.1.1 (proof), p. 294. The log profiles have finite
exponentially weighted bounds on the full real derivative of every order.
In finite dimension these give the bounds on mixed partial derivatives.
Deviation: This submodule supplies the algebraic carrier for group homology.
The Fréchet topology of pp. 294–295 is generated by the weighted derivative seminorms. -/
private def sLocalSchwartzTor_logProfiles : Submodule ℂ (Logₛ → ℂ) where
  carrier := {h | ContDiff ℝ (⊤ : ℕ∞) h ∧ ∀ N k : ℕ, ∃ C : ℝ, ∀ x,
    Real.exp (N * ‖x‖) * ‖iteratedFDeriv ℝ k h x‖ ≤ C}
  zero_mem' := ⟨contDiff_const, fun _ _ ↦ ⟨0, by simp⟩⟩
  add_mem' := by
    rintro f g ⟨hf, hF⟩ ⟨hg, hG⟩
    refine ⟨hf.add hg, fun N k ↦ ?_⟩
    obtain ⟨C, hC⟩ := hF N k
    obtain ⟨D, hD⟩ := hG N k
    refine ⟨C + D, fun x ↦ ?_⟩
    rw [iteratedFDeriv_add_apply (hf.of_le (mod_cast le_top)).contDiffAt
      (hg.of_le (mod_cast le_top)).contDiffAt]
    exact (mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.exp_pos _).le).trans
      (by rw [mul_add]; exact add_le_add (hC x) (hD x))
  smul_mem' := by
    rintro c f ⟨hf, hF⟩
    refine ⟨hf.const_smul c, fun N k ↦ ?_⟩
    obtain ⟨C, hC⟩ := hF N k
    refine ⟨‖c‖ * C, fun x ↦ ?_⟩
    rw [iteratedFDeriv_const_smul_apply (hf.of_le (mod_cast le_top)).contDiffAt,
      norm_smul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hC x) (norm_nonneg _)

/-- Paper: Theorem 6.3.1.1 (proof), p. 295. Translation preserves the log profiles.
At weight N the bound increases by at most a factor exp(N‖v‖). -/
private def sLocalSchwartzTor_logTranslate (v : Logₛ) :
    Module.End ℂ (sLocalSchwartzTor_logProfiles F) where
  toFun h := ⟨fun x ↦ h.val (x + v), by
    refine ⟨h.property.1.comp (contDiff_id.add contDiff_const), fun N k ↦ ?_⟩
    obtain ⟨C, hC⟩ := h.property.2 N k
    refine ⟨Real.exp (N * ‖v‖) * C, fun x ↦ ?_⟩
    rw [iteratedFDeriv_comp_add_right]
    have hx : ‖x‖ ≤ ‖v‖ + ‖x + v‖ := by
      simpa only [add_sub_cancel_right, add_comm ‖v‖] using norm_sub_le (x + v) v
    have hw : Real.exp (N * ‖x‖) ≤ Real.exp (N * ‖v‖) * Real.exp (N * ‖x + v‖) := by
      rw [← Real.exp_add, ← mul_add]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _))
    exact (mul_le_mul_of_nonneg_right hw (norm_nonneg _)).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hC _) (Real.exp_pos _).le)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Paper: Theorem 6.3.1.1 (proof), p. 296. The stabilizer of a finite
template index is the kernel of the valuation vector. -/
private def sLocalSchwartzTor_ordinaryUnits : Subgroup Γₛ :=
  let e := (S : Set (HeightOneSpectrum (𝓞 F))).unitEquivUnitsInteger F
  ((sUnitOrders F S S).comp e.symm.toMonoidHom).ker

local notation "Hₛ" => sLocalSchwartzTor_ordinaryUnits F S

/-- Paper: Theorem 6.3.1.1 (proof), p. 296. The ordinary units act on
log profiles at one valuation index. Mathlib's left action
uses the inverse of the paper's right action, giving a positive log shift. -/
private def sLocalSchwartzTor_logRep (χ : Hₛ →* Circle) : Rep.{u} (ULift.{u} ℂ) Hₛ := by
  let v (g : Hₛ) : Logₛ := fun w ↦ Real.log (w (g.val.val.val : F))
  let T := sLocalSchwartzTor_logTranslate F
  refine Rep.of { toFun := fun g ↦ (((χ g : ℂ) • T (v g)).restrictScalars (ULift.{u} ℂ))
                  map_one' := ?_, map_mul' := ?_ }
  · ext h x
    change (χ 1 : ℂ) * h.val (x + v 1) = h.val x
    have hv : v 1 = 0 := funext fun w ↦ by
      change Real.log (w 1) = 0
      simp
    simp [hv]
  · intro g g'
    apply LinearMap.ext
    intro h
    apply Subtype.ext
    funext x
    change (χ (g * g') : ℂ) * h.val (x + v (g * g')) =
      (χ g : ℂ) * ((χ g' : ℂ) * h.val (x + v g + v g'))
    have hv : v (g * g') = v g + v g' := by
      funext w
      change Real.log (w ((g.val.val.val : F) * (g'.val.val.val : F))) = _
      have hn (a : Hₛ) : w (a.val.val.val : F) ≠ 0 :=
        (map_ne_zero w).mpr ((a.val.isUnit.map ((S : Set _).integer F).val).ne_zero)
      rw [map_mul, Real.log_mul (hn g) (hn g')]
      rfl
    rw [map_mul, Circle.coe_mul, hv, add_assoc, mul_assoc]

/-- Equivariant linear operators viewed as functions, so that the induced
topology is pointwise convergence on coefficients. -/
private def sLocalSchwartzTor_intertwiners {G E : Type u} [CommGroup G]
    [AddCommGroup E] [Module ℂ E] (τ : Representation ℂ G E) : Submodule ℂ (E → E) where
  carrier := {f | (∀ x y, f (x + y) = f x + f y) ∧ (∀ (c : ℂ) x, f (c • x) = c • f x) ∧
    ∀ g x, f (τ g x) = τ g (f x)}
  zero_mem' := by simp
  add_mem' := by
    rintro f h ⟨fa, fs, ft⟩ ⟨ha, hs, ht⟩
    exact ⟨fun x y ↦ by simp [fa, ha, add_add_add_comm],
      fun c x ↦ by simp [fs, hs, smul_add], fun g x ↦ by simp [ft, ht]⟩
  smul_mem' := by
    rintro c f ⟨fa, fs, ft⟩
    exact ⟨fun x y ↦ by simp [fa, smul_add], fun d x ↦ by simp [fs, smul_comm c d],
      fun g x ↦ by simp [ft]⟩

/-- Apply compact-character density in the space of equivariant linear operators.
Evaluation at any finite list uses its pointwise topology. -/
private theorem sLocalSchwartzTor_compactApprox {G E K : Type u} [CommGroup G] [CommGroup K]
    [TopologicalSpace K] [CompactSpace K] [T2Space K] [IsTopologicalGroup K]
    [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E] [T2Space E]
    [CompleteSpace E] [ContinuousSMul ℂ E] [PolynormableSpace ℂ E]
    (τ : Representation ℂ G E) (hτ : ∀ g, Continuous (τ g))
    (σ : Representation ℂ K E) (hs : Continuous fun p : K × E ↦ σ p.1 p.2)
    (hc : ∀ g k x, σ k (τ g x) = τ g (σ k x))
    (M : AddSubmonoid (E → E)) (hM : IsClosed (M : Set (E → E)))
    (hP : ∀ P : BarRep(τ) ⟶ BarRep(τ),
      (∃ ω : PontryaginDual K, ∀ k (x : E), σ k (P.hom x) = (ω k : ℂ) • P.hom x) →
      (fun x : E ↦ P.hom x) ∈ M) :
    (id : E → E) ∈ M := by
  let X := sLocalSchwartzTor_intertwiners τ
  have hclosed : IsClosed (X : Set (E → E)) := by
    change IsClosed {f : E → E | _ ∧ _ ∧ _}
    simp only [ofPred_and, ofPred_forall]
    exact (isClosed_iInter fun x ↦ isClosed_iInter fun y ↦ isClosed_eq (continuous_apply (x + y))
      ((continuous_apply x).add (continuous_apply y))).inter
      ((isClosed_iInter fun c : ℂ ↦ isClosed_iInter fun x ↦ isClosed_eq (continuous_apply (c • x))
        ((continuous_apply x).const_smul c)).inter
      (isClosed_iInter fun g ↦ isClosed_iInter fun x ↦ isClosed_eq (continuous_apply (τ g x))
        ((hτ g).comp (continuous_apply x))))
  let : IsUniformAddGroup X := .comap X.subtype.toAddMonoidHom
  let : CompleteSpace X := hclosed.completeSpace_coe
  let : Module ℝ X := Module.restrictScalars ℝ ℂ X
  let : IsScalarTower ℝ ℂ X := IsScalarTower.restrictScalars ℝ ℂ X
  let : LocallyConvexSpace ℝ X := (PolynormableSpace.withSeminorms ℂ X).toLocallyConvexSpace
  let act (k : K) (f : X) : X := ⟨fun x ↦ σ k (f.val x),
    fun x y ↦ by dsimp only; rw [f.property.1, map_add],
    fun c x ↦ by dsimp only; rw [f.property.2.1, map_smul],
    fun g x ↦ by dsimp only; rw [f.property.2.2, hc]⟩
  have ha : Continuous (fun p : K × X ↦ act p.1 p.2) := by
    refine Continuous.subtype_mk (continuous_pi fun x ↦ ?_) _
    exact hs.comp (continuous_fst.prodMk
      ((continuous_apply x).comp (continuous_subtype_val.comp continuous_snd)))
  let π : K →* (X →L[ℂ] X) :=
    { toFun k :=
        { toFun := act k
          map_add' f h := Subtype.ext (funext fun x ↦ (σ k).map_add (f.val x) (h.val x))
          map_smul' c f := Subtype.ext (funext fun x ↦ (σ k).map_smul c (f.val x))
          cont := ha.comp (continuous_const.prodMk continuous_id) }
      map_one' := ContinuousLinearMap.ext fun f ↦ Subtype.ext (funext fun x ↦
        LinearMap.congr_fun σ.map_one (f.val x))
      map_mul' := fun a b ↦ ContinuousLinearMap.ext fun f ↦ Subtype.ext (funext fun x ↦
        LinearMap.congr_fun (σ.map_mul a b) (f.val x)) }
  have hequi : EquicontinuousAt (fun g : K ↦ (π g : X → X)) 0 := by
    intro U hU
    obtain ⟨V, hV, h⟩ := (isCompact_univ (X := K)).mem_uniformity_of_prod
      (f := fun x g ↦ π g x) (s := Set.univ) (q := (0 : X))
      (ha.comp continuous_swap).continuousOn (Set.mem_univ _) (symm_le_uniformity hU)
    rw [nhdsWithin_univ] at hV
    exact Filter.mem_of_superset hV fun x hx g ↦ h x hx g (Set.mem_univ g)
  let Y := ⨆ ω : PontryaginDual K, actionIsotype π ω
  have hY : (Y : Set X) ⊆ Subtype.val ⁻¹' (M : Set (E → E)) := by
    intro f hf
    refine Submodule.iSup_induction _ (motive := fun f : X ↦ f.val ∈ M) hf ?_ M.zero_mem
      (fun f h hf hh ↦ M.add_mem hf hh)
    intro ω f hf
    let L : E →ₗ[ℂ] E := ⟨⟨f.val, f.property.1⟩, f.property.2.1⟩
    let P : BarRep(τ) ⟶ BarRep(τ) :=
      Rep.ofHom ⟨L.restrictScalars (ULift.{u} ℂ), fun g ↦ LinearMap.ext (f.property.2.2 g⁻¹)⟩
    exact hP P ⟨ω, fun k x ↦
      congrArg (fun q : X ↦ q.val x) ((mem_actionIsotype ..).mp hf k)⟩
  let i : X := ⟨id, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  have hd := compactAction_isotypes_dense π ha (Or.inl hequi)
  exact closure_minimal hY (hM.preimage continuous_subtype_val)
    (show i ∈ Y.topologicalClosure by rw [show Y.topologicalClosure = ⊤ from hd]; trivial)

local notation "Angles" => ((∀ w : InfinitePlace F, Metric.sphere (0 : w.Completion) 1) ×
  (∀ w : S, Metric.sphere (0 : w.val.adicCompletion F) 1))

/-- Paper: Theorem 6.3.1.1 (proof), p. 295. The angular group consists of
the unit spheres at the infinite places and the local units at the finite places. -/
private def sLocalSchwartzTor_angles : Angles →* (SAdeleRing F S)ˣ :=
  let i := (MulEquiv.piUnits (M := fun w : InfinitePlace F ↦ w.Completion)).symm.toMonoidHom
  let f := (MulEquiv.piUnits (M := fun w : S ↦ w.val.adicCompletion F)).symm.toMonoidHom
  let arch := MonoidHom.pi fun w : InfinitePlace F ↦ (unitSphereToUnits w.Completion).comp
    (Pi.evalMonoidHom _ w)
  let fin := MonoidHom.pi fun w : S ↦ (unitSphereToUnits (w.val.adicCompletion F)).comp
    (Pi.evalMonoidHom _ w)
  (ContinuousMulEquiv.prodUnits (InfiniteAdeleRing F) ((w : S) → w.val.adicCompletion F)).symm.toMonoidHom.comp
    ((i.comp arch).prodMap (f.comp fin))

private theorem sLocalSchwartzTor_angles_continuous : Continuous (sLocalSchwartzTor_angles F S) := by
  have hv : Continuous (fun g : Angles ↦ (sLocalSchwartzTor_angles F S g).val) :=
    (continuous_pi fun w ↦ continuous_subtype_val.comp ((continuous_apply w).comp continuous_fst)).prodMk
      (continuous_pi fun w ↦ continuous_subtype_val.comp ((continuous_apply w).comp continuous_snd))
  apply Units.continuous_iff.mpr
  exact ⟨hv, (hv.comp continuous_inv).congr (fun g ↦ congrArg Units.val (map_inv _ g))⟩

local notation "Orbit(" χ ")" => Rep.ind (Hₛ).subtype (sLocalSchwartzTor_logRep F S χ)

/-- Paper: Theorem 6.3.1.1 (proof), p. 296. The valuation kernel consists of
the ordinary units, with the same underlying elements of the number field. -/
private theorem sLocalSchwartzTor_logHomology_units :
    ∃ e : (𝓞 F)ˣ ≃* Hₛ, ∀ a, ((e a).val.val.val : F) = (a : F) := by
  let U := (S : Set (HeightOneSpectrum (𝓞 F))).integer F
  let i := Units.map (algebraMap (𝓞 F) U).toMonoidHom
  let s := (S : Set (HeightOneSpectrum (𝓞 F))).unitEquivUnitsInteger F
  have hi (a : (𝓞 F)ˣ) : i a ∈ Hₛ := by
    change sUnitOrders F S S (s.symm (i a)) = 1
    funext v
    apply Multiplicative.toAdd.injective
    rw [sUnitOrders_apply]
    change -WithZero.log (v.val.valuation F (algebraMap (𝓞 F) F a.val)) = 0
    rw [v.val.valuation_of_algebraMap,
      v.val.intValuation_eq_one_iff.mpr (v.val.asIdeal.notMem_of_isUnit a.isUnit)]
    simp
  let f := i.codRestrict _ hi
  have hf : Function.Injective f := fun a b h ↦ Units.ext <| RingOfIntegers.coe_injective
    (congrArg (fun g : Hₛ ↦ (g.val.val.val : F)) h)
  have hs : Function.Surjective f := by
    have hall (g : Hₛ) (v : HeightOneSpectrum (𝓞 F)) : v.valuation F g.val.val.val = 1 := by
      by_cases hv : v ∈ S
      · have he := congrArg Multiplicative.toAdd (congrFun g.property (⟨v, hv⟩ : S))
        change (sUnitOrders F S S (s.symm g.val) ⟨v, hv⟩).toAdd = 0 at he
        rw [sUnitOrders_apply, neg_eq_zero] at he
        have hn : v.valuation F g.val.val.val ≠ 0 :=
          (map_ne_zero _).mpr (s.symm g.val).val.ne_zero
        exact (WithZero.exp_log hn).symm.trans ((congrArg WithZero.exp he).trans WithZero.exp_zero)
      · exact (s.symm g.val).property v hv
    intro g
    obtain ⟨x, hx⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one F g.val.val.val
      (fun v ↦ (hall g v).le)
    obtain ⟨y, hy⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one F g⁻¹.val.val.val
      (fun v ↦ (hall g⁻¹ v).le)
    have hxy : x * y = 1 := RingOfIntegers.coe_injective (by
      rw [map_mul, hx, hy, map_one]
      exact congrArg Subtype.val g.val.val_inv)
    exact ⟨⟨x, y, hxy, (mul_comm _ _).trans hxy⟩, Subtype.ext (Units.ext (Subtype.ext hx))⟩
  exact ⟨MulEquiv.ofBijective f ⟨hf, hs⟩, fun _ ↦ rfl⟩

/-- Paper: Theorem 6.3.1.1 (proof), p. 296. Each element of the stabilizer
is uniquely a torsion unit times powers of free generators. The unweighted
Euclidean logarithms of those generators are real-linearly independent. -/
private theorem sLocalSchwartzTor_logHomology_generators :
    ∃ (μ : Subgroup Hₛ) (_ : Finite μ) (g : Fin (NumberField.Units.rank F) → Hₛ),
      Function.Bijective (fun p : μ × (Fin (NumberField.Units.rank F) → ℤ) ↦
        p.1.val * ∏ i, g i ^ p.2 i) ∧
      LinearIndependent ℝ (fun i w ↦ Real.log (w ((g i).val.val.val : F)) : _ → Logₛ) := by
  classical
  obtain ⟨e, he⟩ := sLocalSchwartzTor_logHomology_units F S
  let μ := NumberField.Units.torsion F
  let t := e.subgroupMap μ
  let g := NumberField.Units.fundSystem F
  refine ⟨μ.map e.toMonoidHom, Finite.of_equiv μ t.toEquiv, fun i ↦ e (g i), ?_, ?_⟩
  · have hb : Function.Bijective (fun p : μ × (Fin (NumberField.Units.rank F) → ℤ) ↦
        p.1.val * ∏ i, g i ^ p.2 i) := by
      rw [Function.bijective_iff_existsUnique]
      intro a
      simpa only [eq_comm (a := a)] using NumberField.Units.exist_unique_eq_mul_prod F a
    let p := t.symm.toEquiv.prodCongr (Equiv.refl (Fin (NumberField.Units.rank F) → ℤ))
    let product (q : μ × (Fin (NumberField.Units.rank F) → ℤ)) := q.1.val * ∏ i, g i ^ q.2 i
    have hfun : (fun q : μ.map e.toMonoidHom × (Fin (NumberField.Units.rank F) → ℤ) ↦
        q.1.val * ∏ i, e (g i) ^ q.2 i) = e ∘ product ∘ p := by
      funext ⟨z, n⟩
      change z.val * _ = e ((t.symm z).val * ∏ i, g i ^ n i)
      rw [map_mul, map_prod]
      simp only [map_zpow]
      exact congrArg (· * _) (congrArg Subtype.val (t.apply_symm_apply z)).symm
    rw [hfun]
    exact e.bijective.comp (hb.comp p.bijective)
  · simp only [he]
    let L : Logₛ →ₗ[ℝ] NumberField.Units.dirichletUnitTheorem.logSpace F := LinearMap.pi fun w ↦
      (w.val.mult : ℝ) • LinearMap.proj w.val
    apply LinearIndependent.of_comp L
    change LinearIndependent ℝ (fun i ↦ NumberField.Units.logEmbedding F (.ofMul (g i)))
    let B := (NumberField.Units.basisUnitLattice F).ofZLatticeBasis ℝ (NumberField.Units.unitLattice F)
    have hb (i) : NumberField.Units.logEmbedding F (.ofMul (g i)) = B i :=
      (NumberField.Units.logEmbedding_fundSystem F i).trans
        ((NumberField.Units.basisUnitLattice F).ofZLatticeBasis_apply ℝ _ i).symm
    simpa only [hb] using B.linearIndependent

/-- Paper: Theorem 6.3.1.1 (proof), p. 296. The exponential majorant on the
integer lattice is summable by the product of the one-variable geometric sums. -/
private theorem sLocalSchwartzTor_logHomology_geometric (r : ℕ) :
    Summable (fun n : Fin r → ℤ ↦ Real.exp (-(∑ k, |(n k : ℝ)|))) := by
  induction r with
  | zero => exact .of_finite
  | succ r ih =>
    have hz : Summable (fun m : ℤ ↦ Real.exp (-|(m : ℝ)|)) := by
      rw [summable_int_iff_summable_nat_and_neg]
      simpa using And.intro Real.summable_exp_neg_nat Real.summable_exp_neg_nat
    apply (Fin.consEquiv (fun _ : Fin (r + 1) ↦ ℤ)).summable_iff.mp
    convert hz.mul_of_nonneg ih (fun _ ↦ (Real.exp_pos _).le) (fun _ ↦ (Real.exp_pos _).le) using 1
    funext p
    simp [Fin.consEquiv, Fin.sum_univ_succ, Real.exp_add, mul_comm]

/-- Paper: Theorem 6.3.1.1 (proof), p. 296. Sampling on any coset of a
lattice of independent log vectors gives an absolutely summable family.
A linear left inverse bounds the integer coordinates by the ambient norm. -/
private theorem sLocalSchwartzTor_logHomology_summable {r : ℕ} (v : Fin r → Logₛ)
    (hv : LinearIndependent ℝ v) (f : sLocalSchwartzTor_logProfiles F) (x : Logₛ) :
    Summable (fun n : Fin r → ℤ ↦ ‖f.val (x + ∑ k, (n k : ℝ) • v k)‖) := by
  let V := Fintype.linearCombination ℝ v
  obtain ⟨L, hL⟩ := V.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (linearIndependent_iff_injective_fintypeLinearCombination.mp hv))
  let A := L.toContinuousLinearMap
  obtain ⟨N, hN⟩ := exists_nat_ge ((r : ℝ) * ‖A‖)
  obtain ⟨C, hC⟩ := f.property.2 N 0
  apply Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) _
    ((sLocalSchwartzTor_logHomology_geometric r).mul_left (Real.exp (N * ‖x‖) * C))
  intro n
  let c (k : Fin r) : ℝ := n k
  let y := V c
  have he : A y = c := LinearMap.congr_fun hL c
  have hsum : ∑ k, |c k| ≤ (N : ℝ) * ‖y‖ := calc
    _ ≤ ∑ _k : Fin r, ‖A‖ * ‖y‖ := Finset.sum_le_sum fun k _ ↦
      (show |c k| ≤ ‖A y‖ by rw [he]; exact norm_le_pi_norm c k).trans (A.le_opNorm y)
    _ = ((r : ℝ) * ‖A‖) * ‖y‖ := by simp [mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right hN (norm_nonneg _)
  have hy : ‖y‖ ≤ ‖x‖ + ‖x + y‖ := by
    simpa only [add_sub_cancel_left, add_comm ‖x‖] using norm_sub_le (x + y) x
  change ‖f.val (x + y)‖ ≤ (Real.exp (N * ‖x‖) * C) * Real.exp (-(∑ k, |c k|))
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_comm ‖_‖]
  calc
    _ ≤ (Real.exp (N * ‖x‖) * Real.exp (N * ‖x + y‖)) * ‖f.val (x + y)‖ := by
      gcongr
      rw [← Real.exp_add, ← mul_add]
      exact Real.exp_le_exp.mpr (hsum.trans (mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg _)))
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (by simpa only [norm_iteratedFDeriv_zero] using hC (x + y))
        (Real.exp_pos _).le

/-- Paper: Theorem 6.3.1.1 (proof), p. 296. A smooth cutoff for the positive
half-line and its reflection sum to one. All derivatives of the cutoff are
bounded since it is constant outside the transition interval. -/
private theorem sLocalSchwartzTor_logHomology_primitive_cutoff :
    ∃ H : ℝ → ℂ, ContDiff ℝ (⊤ : ℕ∞) H ∧ (∀ t ≤ -1, H t = 0) ∧
      (∀ t, H t + H (-t) = 1) ∧ ∀ k : ℕ, ∃ C : ℝ, ∀ t, ‖iteratedFDeriv ℝ k H t‖ ≤ C := by
  let S (t : ℝ) : ℂ := Real.smoothTransition t
  let H (t : ℝ) := (S t + 1 - S (-t)) / 2
  have hS : ContDiff ℝ (⊤ : ℕ∞) S := Complex.ofRealCLM.contDiff.comp Real.smoothTransition.contDiff
  have hH : ContDiff ℝ (⊤ : ℕ∞) H :=
    ((hS.add contDiff_const).sub (hS.comp contDiff_neg)).div_const _
  have hlow (t : ℝ) (ht : t ≤ -1) : H t = 0 := by
    simp [H, S, Real.smoothTransition.zero_of_nonpos (show t ≤ 0 by linarith),
      Real.smoothTransition.one_of_one_le (show 1 ≤ -t by linarith)]
  have hflip (t : ℝ) : H t + H (-t) = 1 := by simp only [H, neg_neg]; ring
  refine ⟨H, hH, hlow, hflip, fun k ↦ ?_⟩
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hH.continuous_iteratedFDeriv (m := k) (by simp)).continuousOn
  refine ⟨max C 1, fun t ↦ ?_⟩
  by_cases ht : t ∈ Icc (-1 : ℝ) 1
  · exact (hC t ht).trans (le_max_left _ _)
  have hconst : ∃ c : ℂ, ‖c‖ ≤ 1 ∧ H =ᶠ[nhds t] (fun _ ↦ c) := by
    rcases lt_or_ge t (-1) with h | h
    · exact ⟨0, by simp, (gt_mem_nhds h).mono fun y hy ↦ hlow y hy.le⟩
    · have h' : 1 < t := lt_of_not_ge fun h' ↦ ht ⟨h, h'⟩
      refine ⟨1, by simp, (lt_mem_nhds h').mono fun y hy ↦ ?_⟩
      simpa only [hlow (-y) (by linarith [show 1 < y from hy]), add_zero] using hflip y
  obtain ⟨c, hc, he⟩ := hconst
  rw [(he.iteratedFDeriv ℝ k).eq_of_nhds]
  apply le_trans _ (le_max_right C 1)
  cases k with
  | zero => simpa only [norm_iteratedFDeriv_zero] using hc
  | succ k => simp [iteratedFDeriv_succ_const]

/-- Paper: Theorem 6.3.1.1 (proof), p. 296. In the positive half-space the
weight at the evaluation point and an extra geometric factor along the ray
are controlled by a single exponential weight at the translated point. -/
private theorem sLocalSchwartzTor_logHomology_primitive_weight
    (v : Logₛ) (L : Logₛ →L[ℝ] ℝ) (hL : L v = 1) (N : ℕ) :
    ∃ (M : ℕ) (K : ℝ), ∀ (n : ℕ) (x : Logₛ), -1 ≤ L x →
      N * ‖x‖ + n ≤ M * ‖x + (n : ℝ) • v‖ + K := by
  let K := (N : ℝ) * ‖v‖ + 1
  obtain ⟨M, hM⟩ := exists_nat_ge ((N : ℝ) + K * ‖L‖)
  refine ⟨M, K, fun n x hx ↦ ?_⟩
  let y := x + (n : ℝ) • v
  have hn : (n : ℝ) ≤ ‖L‖ * ‖y‖ + 1 := by
    have h := (le_abs_self (L y)).trans (L.le_opNorm y)
    simp only [y, map_add, map_smul, hL, smul_eq_mul, mul_one] at h
    linarith
  have hxy : ‖x‖ ≤ ‖y‖ + n * ‖v‖ := by
    simpa [y, norm_smul] using norm_sub_le y ((n : ℝ) • v)
  calc
    _ ≤ N * (‖y‖ + n * ‖v‖) + n := by gcongr
    _ = N * ‖y‖ + K * n := by dsimp [K]; ring
    _ ≤ N * ‖y‖ + K * (‖L‖ * ‖y‖ + 1) := by gcongr
    _ = ((N : ℝ) + K * ‖L‖) * ‖y‖ + K := by ring
    _ ≤ _ := by gcongr

/-- Paper: Theorem 6.3.1.1 (proof), p. 296. Summable majorants for all
derivative orders justify termwise differentiation of the one-sided series.
For counting measure this is differentiation under a dominated integral. -/
private theorem sLocalSchwartzTor_logHomology_primitive_series
    (b : ℕ → Logₛ → ℂ) (hb : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (b n))
    (u : ℕ → ℕ → ℝ) (hu : ∀ k, Summable (u k))
    (hbound : ∀ k n x, ‖iteratedFDeriv ℝ k (b n) x‖ ≤ u k n) :
    HasFTaylorSeriesUpTo (⊤ : ℕ∞) (fun x ↦ ∑' n, b n x)
      (fun x k ↦ ∑' n, iteratedFDeriv ℝ k (b n) x) := by
  let d (k n : ℕ) := iteratedFDeriv ℝ k (b n)
  have hs (k x) : Summable fun n ↦ ‖d k n x‖ :=
    (hu k).of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ hbound k n x)
  have hi (k x) := MeasureTheory.integrable_count_iff.mpr (hs k x)
  refine ⟨fun x ↦ ?_, fun k hk x ↦ ?_, fun k hk ↦ ?_⟩
  · exact ((continuousMultilinearCurryFin0 ℝ Logₛ ℂ).toContinuousLinearEquiv.map_tsum).trans
      (tsum_congr fun n ↦ (hb n).ftaylorSeries.zero_eq x)
  · let A := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) ↦ Logₛ) ℂ
    have hi' : MeasureTheory.Integrable (fun n ↦ A (d (k + 1) n x)) MeasureTheory.Measure.count :=
      MeasureTheory.integrable_count_iff.mpr (by simpa only [A.norm_map] using hs (k + 1) x)
    have hder := hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ)
      (F := fun y n ↦ d k n y) (F' := fun y n ↦ A (d (k + 1) n y))
      (s := Set.univ) (Filter.univ_mem (f := nhds x))
      (Filter.Eventually.of_forall fun y ↦ (hi k y).aestronglyMeasurable) (hi k x)
      hi'.aestronglyMeasurable (MeasureTheory.ae_of_all _ fun n y _ ↦
        (A.norm_map _).le.trans (hbound (k + 1) n y))
      (MeasureTheory.integrable_count_iff.mpr (hu (k + 1)).norm)
      (MeasureTheory.ae_of_all _ fun n y _ ↦ (hb n).ftaylorSeries.fderiv k hk y)
    change HasFDerivAt (fun y ↦ ∑' n, d k n y) (A.toContinuousLinearEquiv (∑' n, d (k + 1) n x)) x
    rw [A.toContinuousLinearEquiv.map_tsum]
    simpa only [MeasureTheory.integral_countable (hi k _), MeasureTheory.integral_countable hi',
      MeasureTheory.count_real_singleton, one_smul] using! hder
  · exact continuous_tsum (fun n ↦ (hb n).continuous_iteratedFDeriv hk) (hu k) (hbound k)

/-- Paper: Theorem 6.3.1.1 (proof), p. 296. After cutting off the negative
half-space, the forward series of twisted translates is a log profile. The
Leibniz bounds for its summands are geometric in every weighted derivative. -/
private theorem sLocalSchwartzTor_logHomology_primitive_tail
    (v : Logₛ) (L : Logₛ →L[ℝ] ℝ) (hL : L v = 1) (z : Circle)
    (H : ℝ → ℂ) (hH : ContDiff ℝ (⊤ : ℕ∞) H) (hlow : ∀ t ≤ -1, H t = 0)
    (hB : ∀ k : ℕ, ∃ C : ℝ, ∀ t, ‖iteratedFDeriv ℝ k H t‖ ≤ C)
    (f : sLocalSchwartzTor_logProfiles F) :
    (fun x ↦ H (L x) * ∑' n : ℕ, (z : ℂ) ^ n * f.val (x + (n : ℝ) • v)) ∈
      sLocalSchwartzTor_logProfiles F := by
  let W := H ∘ L
  let a (n : ℕ) (x : Logₛ) := f.val (x + (n : ℝ) • v)
  let b (n : ℕ) (x : Logₛ) := (z : ℂ) ^ n • (W x * a n x)
  have hW : ContDiff ℝ (⊤ : ℕ∞) W := hH.comp L.contDiff
  have ha (n) : ContDiff ℝ (⊤ : ℕ∞) (a n) := f.property.1.comp (contDiff_id.add contDiff_const)
  have hb (n) : ContDiff ℝ (⊤ : ℕ∞) (b n) := (hW.mul (ha n)).const_smul _
  choose B hbound using hB
  have hWb (i : ℕ) (x : Logₛ) : ‖iteratedFDeriv ℝ i W x‖ ≤ B i * ‖L‖ ^ i := by
    rw [show W = H ∘ L from rfl, L.iteratedFDeriv_comp_right hH x (mod_cast le_top)]
    apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
    simpa using mul_le_mul_of_nonneg_right (hbound i (L x)) (pow_nonneg (norm_nonneg L) i)
  have hgeom (N k : ℕ) : ∃ C : ℝ, ∀ (n : ℕ) (x : Logₛ),
      Real.exp (N * ‖x‖) * ‖iteratedFDeriv ℝ k (b n) x‖ ≤ C * Real.exp (-n : ℝ) := by
    obtain ⟨M, K, hweight⟩ := sLocalSchwartzTor_logHomology_primitive_weight F v L hL N
    choose A hA using f.property.2 M
    let coeff (i : ℕ) := (k.choose i : ℝ) * (B i * ‖L‖ ^ i)
    let C := ∑ i ∈ Finset.range (k + 1), coeff i * (Real.exp K * A (k - i))
    have hcoeff i : 0 ≤ coeff i := mul_nonneg (Nat.cast_nonneg _) (mul_nonneg
      ((norm_nonneg _).trans (hbound i 0)) (pow_nonneg (norm_nonneg _) _))
    have hC : 0 ≤ C := Finset.sum_nonneg fun i _ ↦ mul_nonneg (hcoeff i) (mul_nonneg
      (Real.exp_pos _).le ((mul_nonneg (Real.exp_pos _).le (norm_nonneg _)).trans (hA _ 0)))
    refine ⟨C, fun n x ↦ ?_⟩
    by_cases hx : -1 ≤ L x
    · have hderiv (j : ℕ) : Real.exp (N * ‖x‖) * ‖iteratedFDeriv ℝ j (a n) x‖ ≤
          (Real.exp K * A j) * Real.exp (-n : ℝ) := by
        simp only [a, iteratedFDeriv_comp_add_right]
        rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
        calc
          _ = Real.exp (N * ‖x‖ + n) * ‖iteratedFDeriv ℝ j f.val (x + (n : ℝ) • v)‖ := by
            rw [Real.exp_add]; ring
          _ ≤ Real.exp (M * ‖x + (n : ℝ) • v‖ + K) * _ :=
            mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (hweight n x hx)) (norm_nonneg _)
          _ ≤ _ := by
            rw [Real.exp_add, mul_right_comm, mul_comm _ (Real.exp K)]
            exact mul_le_mul_of_nonneg_left (hA j _) (Real.exp_pos _).le
      change Real.exp _ * ‖iteratedFDeriv ℝ k ((z : ℂ) ^ n • fun y ↦ W y * a n y) x‖ ≤ _
      rw [iteratedFDeriv_const_smul_apply ((hW.mul (ha n)).of_le (mod_cast le_top)).contDiffAt,
        norm_smul, norm_pow, Circle.norm_coe, one_pow, one_mul]
      apply (mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_mul_le hW (ha n) x
        (n := k) (mod_cast le_top)) (Real.exp_pos _).le).trans
      rw [Finset.mul_sum, show C = _ from rfl, Finset.sum_mul]
      apply Finset.sum_le_sum
      intro i _
      calc
        _ ≤ Real.exp (N * ‖x‖) * (coeff i * ‖iteratedFDeriv ℝ (k - i) (a n) x‖) := by
          dsimp only [coeff]; gcongr; exact hWb i x
        _ = coeff i * (Real.exp (N * ‖x‖) * _) := by ring
        _ ≤ coeff i * ((Real.exp K * A (k - i)) * Real.exp (-n : ℝ)) :=
          mul_le_mul_of_nonneg_left (hderiv _) (hcoeff i)
        _ = _ := (mul_assoc ..).symm
    · have he : b n =ᶠ[nhds x] 0 := by
        filter_upwards [L.continuous.continuousAt.eventually_lt (g := fun _ ↦ (-1 : ℝ))
          continuousAt_const (lt_of_not_ge hx)] with y hy
        simp [b, W, hlow _ hy.le]
      rw [(he.iteratedFDeriv ℝ k).eq_of_nhds]
      simpa using mul_nonneg hC (Real.exp_pos (-n : ℝ)).le
  choose C hC using hgeom
  have hs (N k : ℕ) := Real.summable_exp_neg_nat.mul_left (C N k)
  have h0 (k n : ℕ) (x : Logₛ) : ‖iteratedFDeriv ℝ k (b n) x‖ ≤
      C 0 k * Real.exp (-n : ℝ) := by simpa using hC 0 k n x
  have heq : (fun x ↦ H (L x) * ∑' n : ℕ, (z : ℂ) ^ n * f.val (x + (n : ℝ) • v)) =
      fun x ↦ ∑' n, b n x := by
    funext x
    rw [← tsum_mul_left]
    exact tsum_congr fun n ↦ mul_left_comm ..
  rw [heq]
  have hseries := sLocalSchwartzTor_logHomology_primitive_series F b hb _ (hs 0) h0
  refine ⟨hseries.contDiff, fun N k ↦ ⟨∑' n : ℕ, C N k * Real.exp (-n : ℝ),
    fun x ↦ ?_⟩⟩
  rw [← hseries.eq_iteratedFDeriv (m := k) (by simp) x]
  have hn := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ h0 k n x) (hs 0 k)
  calc
    _ ≤ Real.exp (N * ‖x‖) * ∑' n, ‖iteratedFDeriv ℝ k (b n) x‖ :=
      mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hn) (Real.exp_pos _).le
    _ = _ := tsum_mul_left.symm
    _ ≤ _ := (hn.mul_left _).tsum_le_tsum (fun n ↦ hC N k n x) (hs N k)

/-- Paper: Theorem 6.3.1.1 (proof), p. 296. Along a single lattice direction,
subtracting a difference leaves the twisted periodization multiplied by a
cutoff in the dual coordinate. The cutoff is a difference of translates of
the smooth transition used to join the two one-sided primitives. -/
private theorem sLocalSchwartzTor_logHomology_primitive_direction
    (v : Logₛ) (L : Logₛ →L[ℝ] ℝ) (hL : L v = 1) (z : Circle)
    (f : sLocalSchwartzTor_logProfiles F) :
    ∃ (g : sLocalSchwartzTor_logProfiles F) (β : ℝ → ℂ), ∀ x,
      f.val x - ((z : ℂ) * g.val (x + v) - g.val x) =
        β (L x) * ∑' n : ℤ, (z : ℂ) ^ n * f.val (x + (n : ℝ) • v) := by
  classical
  obtain ⟨H, hH, hlow, hflip, hB⟩ := sLocalSchwartzTor_logHomology_primitive_cutoff
  let q (x : Logₛ) (n : ℤ) := (z : ℂ) ^ n * f.val (x + (n : ℝ) • v)
  let p (x : Logₛ) := ∑' n : ℤ, q x n
  let pos (x : Logₛ) := ∑' n : ℕ, q x n
  let neg (x : Logₛ) := ∑' n : ℕ, q x (-(n + 1))
  have hv : LinearIndependent ℝ (fun _ : Fin 1 ↦ v) := by
    apply linearIndependent_unique_iff.mpr
    intro he
    change v = 0 at he
    simp [he] at hL
  have hs (x : Logₛ) : Summable (q x) := by
    have h := sLocalSchwartzTor_logHomology_summable F _ hv f x
    apply Summable.of_norm
    apply (Equiv.funUnique (Fin 1) ℤ).summable_iff.mp
    simpa [q, norm_zpow, Function.comp_def, Equiv.funUnique] using h
  have hp (x : Logₛ) : Summable (fun n : ℕ ↦ q x n) := (hs x).comp_injective Nat.cast_injective
  have hsum (x : Logₛ) : p x = pos x + neg x := tsum_of_nat_of_neg_add_one (hp x)
    ((hs x).comp_injective (fun (i j : ℕ) (h : -((i : ℤ) + 1) = -((j : ℤ) + 1)) ↦ by omega))
  have hshift (x : Logₛ) (n : ℤ) : (z : ℂ) * q (x + v) n = q x (n + 1) := by
    simp [q, zpow_add₀ (Circle.coe_ne_zero z), add_smul, add_comm, add_left_comm, add_assoc,
      mul_comm, mul_assoc]
  have hper (x : Logₛ) : (z : ℂ) * p (x + v) = p x := by
    simp only [p, ← tsum_mul_left, hshift]
    exact (Equiv.addRight (1 : ℤ)).tsum_eq (q x)
  have hpos (x : Logₛ) : (z : ℂ) * pos (x + v) = pos x - f.val x := by
    rw [eq_sub_iff_add_eq, add_comm]
    change f.val x + (z : ℂ) * (∑' n : ℕ, q (x + v) n) = ∑' n : ℕ, q x n
    rw [← tsum_mul_left, (hp x).tsum_eq_zero_add]
    simp [q, ← hshift x]
  have hforward : (fun x ↦ H (L x) * pos x) ∈ sLocalSchwartzTor_logProfiles F := by
    simpa only [pos, q, zpow_natCast, Int.cast_natCast] using
      sLocalSchwartzTor_logHomology_primitive_tail F v L hL z H hH hlow hB f
  let f' := ((z⁻¹ : Circle) : ℂ) • sLocalSchwartzTor_logTranslate F (-v) f
  have hbackward : (fun x ↦ H (-L x) * neg x) ∈ sLocalSchwartzTor_logProfiles F := by
    convert sLocalSchwartzTor_logHomology_primitive_tail F (-v) (-L) (by simp [hL]) z⁻¹
      H hH hlow hB f' using 2 with x
    apply congrArg (H (-L x) * ·)
    apply tsum_congr
    intro n
    change q x (-(n + 1)) = ((z⁻¹ : Circle) : ℂ) ^ n *
      (((z⁻¹ : Circle) : ℂ) * f.val (x + (n : ℝ) • (-v) + -v))
    simp [q, zpow_add₀ (Circle.coe_ne_zero z), add_smul, smul_neg, neg_smul, mul_assoc,
      add_comm, add_left_comm, mul_left_comm]
  let g : sLocalSchwartzTor_logProfiles F := ⟨_, (sLocalSchwartzTor_logProfiles F).sub_mem
    hbackward hforward⟩
  have hg (x) : g.val x = H (-L x) * p x - pos x := by
    change H (-L x) * neg x - H (L x) * pos x = _
    rw [hsum]
    linear_combination -(pos x) * hflip (L x)
  refine ⟨g, fun t ↦ H (-t) - H (-(t + 1)), fun x ↦ ?_⟩
  change f.val x - ((z : ℂ) * g.val (x + v) - g.val x) = _ * p x
  rw [hg, hg, mul_sub, mul_left_comm, hper, hpos, map_add, hL]
  ring

/-- Paper: Theorem 6.3.1.1 (proof), p. 296. Subtracting the first difference
leaves a lift whose periodization in the remaining directions is zero. The
cutoff is constant along those directions, so it factors out of their sum. -/
private theorem sLocalSchwartzTor_logHomology_primitive_peel {r : ℕ} (v : Fin (r + 1) → Logₛ)
    (hv : LinearIndependent ℝ v) (z : Fin (r + 1) → Circle) (f : sLocalSchwartzTor_logProfiles F)
    (h : ∀ x : Logₛ, (∑' n : Fin (r + 1) → ℤ, (∏ k, (z k : ℂ) ^ n k) *
      f.val (x + ∑ k, (n k : ℝ) • v k)) = 0) :
    ∃ g : sLocalSchwartzTor_logProfiles F,
      let rem := f - (((z 0 : ℂ) • sLocalSchwartzTor_logTranslate F (v 0)) - 1) g
      ∀ x : Logₛ, (∑' n : Fin r → ℤ, (∏ k, (z k.succ : ℂ) ^ n k) *
        rem.val (x + ∑ k, (n k : ℝ) • v k.succ)) = 0 := by
  classical
  let V := Fintype.linearCombination ℝ v
  obtain ⟨A, hA⟩ := V.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (linearIndependent_iff_injective_fintypeLinearCombination.mp hv))
  let L := ((LinearMap.proj 0).comp A).toContinuousLinearMap
  have hL (j : Fin (r + 1)) : L (v j) = (Pi.single (M := fun _ : Fin (r + 1) ↦ ℝ) j 1) 0 := by
    have e := LinearMap.congr_fun hA (Pi.single j 1)
    change (A (v j)) 0 = _
    simpa [V, Fintype.linearCombination_apply] using congrFun e 0
  obtain ⟨g, β, hg⟩ := sLocalSchwartzTor_logHomology_primitive_direction F (v 0) L
    (by simp [hL]) (z 0) f
  refine ⟨g, fun x ↦ ?_⟩
  let b (n : Fin r → ℤ) : Logₛ := ∑ k, (n k : ℝ) • v k.succ
  let c (n : Fin r → ℤ) : ℂ := ∏ k, (z k.succ : ℂ) ^ n k
  let term (n : Fin (r + 1) → ℤ) := (∏ k, (z k : ℂ) ^ n k) *
    f.val (x + ∑ k, (n k : ℝ) • v k)
  let e := (Equiv.prodComm (Fin r → ℤ) ℤ).trans (Fin.consEquiv (fun _ : Fin (r + 1) ↦ ℤ))
  have hs : Summable term := by
    apply Summable.of_norm
    simpa only [term, norm_mul, norm_prod, norm_zpow, Circle.norm_coe, one_zpow,
      Finset.prod_const_one, one_mul] using! sLocalSchwartzTor_logHomology_summable F v hv f x
  have he (n : Fin r → ℤ) (m : ℤ) : term (e (n, m)) =
      c n * ((z 0 : ℂ) ^ m * f.val (x + b n + (m : ℝ) • v 0)) := by
    simp [term, e, Fin.prod_univ_succ, Fin.sum_univ_succ, c, b, add_left_comm, add_comm,
      mul_left_comm, mul_assoc]
  have hzero : (∑' n : Fin r → ℤ, ∑' m : ℤ, term (e (n, m))) = 0 :=
    (e.summable_iff.mpr hs).tsum_prod.symm.trans ((e.tsum_eq term).trans (h x))
  have hcoord (n) : L (x + b n) = L x := by
    simp [b, map_sum, hL]
  calc
    _ = β (L x) * ∑' n : Fin r → ℤ, ∑' m : ℤ, term (e (n, m)) := by
      rw [← tsum_mul_left]
      apply tsum_congr
      intro n
      change c n * (f.val (x + b n) - ((z 0 : ℂ) * g.val (x + b n + v 0) - g.val (x + b n))) = _
      rw [hg, hcoord]
      simp_rw [he]
      rw [tsum_mul_left, mul_left_comm]
    _ = 0 := by rw [hzero, mul_zero]

/-- Paper: Theorem 6.3.1.1 (proof), p. 296. A log profile of zero joint twisted
periodization is a sum of differences of log profiles. The two one-sided
primitives and the compactly supported lifts give the successive divisions. -/
private theorem sLocalSchwartzTor_logHomology_primitive {r : ℕ} (v : Fin (r + 1) → Logₛ)
    (hv : LinearIndependent ℝ v) (z : Fin (r + 1) → Circle) (f : sLocalSchwartzTor_logProfiles F)
    (h : ∀ x : Logₛ, (∑' n : Fin (r + 1) → ℤ, (∏ k, (z k : ℂ) ^ n k) *
      f.val (x + ∑ k, (n k : ℝ) • v k)) = 0) :
    f ∈ (⨆ k, LinearMap.range ((((z k : ℂ) • sLocalSchwartzTor_logTranslate F (v k)) -
      1).restrictScalars (ULift.{u} ℂ))) := by
  classical
  let D {d : ℕ} (v : Fin d → Logₛ) (z : Fin d → Circle) (k : Fin d) :=
    (((z k : ℂ) • sLocalSchwartzTor_logTranslate F (v k)) - 1).restrictScalars (ULift.{u} ℂ)
  have allRanks (d : ℕ) (v : Fin d → Logₛ) (hv : LinearIndependent ℝ v)
      (z : Fin d → Circle) (f : sLocalSchwartzTor_logProfiles F)
      (hf : ∀ x : Logₛ, (∑' n : Fin d → ℤ, (∏ k, (z k : ℂ) ^ n k) *
        f.val (x + ∑ k, (n k : ℝ) • v k)) = 0) : f ∈ ⨆ k, (D v z k).range := by
    induction d generalizing f with
    | zero =>
      have he : f = 0 := Subtype.ext (funext fun x ↦ by simpa using hf x)
      rw [he]
      exact Submodule.zero_mem _
    | succ d ih =>
      obtain ⟨g, hg⟩ := sLocalSchwartzTor_logHomology_primitive_peel F v hv z f hf
      let rem := f - D v z 0 g
      have hr := ih (v ∘ Fin.succ) (hv.comp _ (Fin.succ_injective _)) (z ∘ Fin.succ) rem hg
      let M := ⨆ k, (D v z k).range
      have hle : (⨆ k : Fin d, (D v z k.succ).range) ≤ M := iSup_le fun k ↦
        le_iSup (fun j ↦ (D v z j).range) k.succ
      have hfirst : D v z 0 g ∈ M := (le_iSup (fun j ↦ (D v z j).range) 0) ⟨g, rfl⟩
      simpa only [rem, sub_add_cancel] using M.add_mem (hle hr) hfirst
  exact allRanks _ v hv z f h

/-- Paper: Theorem 6.3.1.1 (proof), p. 296. The kernel of periodization
along independent directions is the sum of the images of their differences.
The product of unit phases writes periodization in the original coordinates. -/
private theorem sLocalSchwartzTor_logHomology_periodKernel {r : ℕ} (v : Fin r → Logₛ)
    (hv : LinearIndependent ℝ v) (z : Fin r → Circle) (f : sLocalSchwartzTor_logProfiles F) :
    f ∈ (⨆ k, LinearMap.range ((((z k : ℂ) • sLocalSchwartzTor_logTranslate F (v k)) -
      1).restrictScalars (ULift.{u} ℂ))) ↔
    ∀ x : Logₛ, (∑' n : Fin r → ℤ, (∏ k, (z k : ℂ) ^ n k) *
      f.val (x + ∑ k, (n k : ℝ) • v k)) = 0 := by
  classical
  let D (k : Fin r) := (((z k : ℂ) • sLocalSchwartzTor_logTranslate F (v k)) -
    1).restrictScalars (ULift.{u} ℂ)
  let c (n : Fin r → ℤ) : ℂ := ∏ k, (z k : ℂ) ^ n k
  let b (n : Fin r → ℤ) : Logₛ := ∑ k, (n k : ℝ) • v k
  let P (h : sLocalSchwartzTor_logProfiles F) (x : Logₛ) := ∑' n, c n * h.val (x + b n)
  have hs (h : sLocalSchwartzTor_logProfiles F) (x : Logₛ) :
      Summable (fun n ↦ c n * h.val (x + b n)) := by
    apply Summable.of_norm
    simpa only [norm_mul, c, norm_prod, norm_zpow, Circle.norm_coe, one_zpow,
      Finset.prod_const_one, one_mul] using! sLocalSchwartzTor_logHomology_summable F v hv h x
  constructor
  · intro hf
    refine Submodule.iSup_induction _ (motive := fun h ↦ ∀ x, P h x = 0) hf ?_ ?_ ?_
    · rintro i _ ⟨h, rfl⟩ x
      let e : Fin r → ℤ := Pi.single i (1 : ℤ)
      have hb (n : Fin r → ℤ) : b (n + e) = b n + v i := by
        simp only [b, Pi.add_apply, Int.cast_add, add_smul, Finset.sum_add_distrib]
        have he : (∑ k, ((e k : ℤ) : ℝ) • v k) = v i := by
          rw [Finset.sum_eq_single i] <;> simp_all [e]
        rw [he]
      have hc (n : Fin r → ℤ) : c (n + e) = c n * z i := by
        simp only [c, Pi.add_apply, zpow_add₀ (Circle.coe_ne_zero _), Finset.prod_mul_distrib]
        have he : (∏ k, (z k : ℂ) ^ e k) = z i := by
          rw [Finset.prod_eq_single i] <;> simp_all [e]
        rw [he]
      let term (n : Fin r → ℤ) := c n * h.val (x + b n)
      have hshift := (Equiv.addRight e).tsum_eq term
      have hterm : Summable term := hs h x
      have hsum : Summable (fun n ↦ term ((Equiv.addRight e) n)) :=
        (Equiv.addRight e).summable_iff.mpr hterm
      change (∑' n, c n * ((z i : ℂ) * h.val (x + b n + v i) - h.val (x + b n))) = 0
      calc
        _ = ∑' n, (term ((Equiv.addRight e) n) - term n) := by
          apply tsum_congr
          intro n
          change _ = term (n + e) - term n
          simp only [term, hb, hc, mul_sub, add_assoc, mul_assoc]
        _ = _ := by rw [hsum.tsum_sub hterm, hshift, sub_self]
    · intro x
      simp [P]
    · intro h₁ h₂ hp hq x
      simp only [P, Submodule.coe_add, Pi.add_apply, mul_add,
        (hs h₁ x).tsum_add (hs h₂ x), hp x, hq x, add_zero]
  · intro h
    cases r with
    | zero =>
      have hf : f = 0 := Subtype.ext (funext fun x ↦ by simpa using h x)
      rw [hf]
      exact Submodule.zero_mem _
    | succ r => exact sLocalSchwartzTor_logHomology_primitive F v hv z f h

/-- Paper: Theorem 6.3.1.1 (proof), p. 296. If a difference already lies in
the preceding difference images, the preceding periodization has constant norm
along the new generator. Absolute summability there forces this norm to vanish. -/
private theorem sLocalSchwartzTor_logHomology_regular {r : ℕ} (v : Fin r → Logₛ)
    (hv : LinearIndependent ℝ v) (z : Fin r → Circle) (i : Fin r) :
    let D (k : Fin r) := (((z k : ℂ) • sLocalSchwartzTor_logTranslate F (v k)) -
      1).restrictScalars (ULift.{u} ℂ)
    let Q := ⨆ k : Fin i.val, (D (Fin.castLE i.isLt.le k)).range
    ∀ f, D i f ∈ Q → f ∈ Q := by
  intro D Q f hf
  let prev := Fin.castLE i.isLt.le
  let b (n : Fin i.val → ℤ) : Logₛ := ∑ k, (n k : ℝ) • v (prev k)
  let c (n : Fin i.val → ℤ) : ℂ := ∏ k, (z (prev k) : ℂ) ^ n k
  let P (x : Logₛ) : ℂ := ∑' n, c n * f.val (x + b n)
  have hb := hv.comp prev (Fin.castLE_injective _)
  have hc (n) : ‖c n‖ = 1 := by simp [c, norm_prod, norm_zpow]
  have hs (x : Logₛ) : Summable (fun n ↦ c n * f.val (x + b n)) := by
    apply Summable.of_norm
    simpa only [norm_mul, hc, one_mul] using!
      sLocalSchwartzTor_logHomology_summable F (v ∘ prev) hb f x
  have hker := (sLocalSchwartzTor_logHomology_periodKernel F _ hb (z ∘ prev) (D i f)).mp hf
  apply (sLocalSchwartzTor_logHomology_periodKernel F _ hb (z ∘ prev) f).mpr
  intro x
  have hstep (y : Logₛ) : (z i : ℂ) * P (y + v i) - P y = 0 := by
    rw [show (z i : ℂ) * P (y + v i) =
      ∑' n, (z i : ℂ) * (c n * f.val (y + v i + b n)) from tsum_mul_left.symm,
      ← ((hs (y + v i)).mul_left (z i : ℂ)).tsum_sub (hs y)]
    convert hker y using 1
    apply tsum_congr
    intro n
    change _ = c n * ((z i : ℂ) * f.val (y + b n + v i) - f.val (y + b n))
    rw [add_right_comm y (b n), mul_sub, mul_left_comm]
  have hnorm (m : ℕ) : ‖P (x + m • v i)‖ = ‖P x‖ := by
    induction m with
    | zero => simp
    | succ m ih =>
      have h := congrArg norm (sub_eq_zero.mp (hstep (x + m • v i)))
      simpa only [succ_nsmul, ← add_assoc, norm_mul, Circle.norm_coe, one_mul] using
        h.trans ih
  let next := Fin.castLE i.isLt
  have hfull := sLocalSchwartzTor_logHomology_summable F (v ∘ next)
    (hv.comp next (Fin.castLE_injective _)) f x
  have hslices : Summable (fun p : ℤ × (Fin i.val → ℤ) ↦
      ‖f.val (x + (p.1 : ℝ) • v i + b p.2)‖) := by
    convert (Fin.snocEquiv (fun _ : Fin (i.val + 1) ↦ ℤ)).summable_iff.mpr hfull using 1
    funext p
    simp only [Function.comp_apply, Fin.snocEquiv_apply, Fin.sum_univ_castSucc, Fin.snoc_castSucc,
      Fin.snoc_last]
    change _ = ‖f.val (x + (b p.2 + (p.1 : ℝ) • v i))‖
    rw [add_comm (b p.2), add_assoc]
  have hslices' := ((summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).mp hslices).2
  have hsum : Summable (fun m : ℕ ↦ ‖P (x + m • v i)‖) := by
    apply Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) _
      (hslices'.comp_injective (Nat.cast_injective (R := ℤ)))
    intro m
    simpa only [Function.comp_apply, Int.cast_natCast, Nat.cast_smul_eq_nsmul, norm_mul, hc, one_mul]
      using norm_tsum_le_tsum_norm (hs (x + m • v i)).norm
  simp_rw [hnorm] at hsum
  exact norm_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hsum.tendsto_atTop_zero)

/-- Paper: Theorem 6.3.1.1 (proof), p. 296. Averaging over the finite torsion
factor splits the map from the module induced from the free factor to the
original module. Shapiro then transfers vanishing in each degree. -/
private theorem sLocalSchwartzTor_logHomology_average {G : Type u} [CommGroup G]
    (A : Rep.{u} (ULift.{u} ℂ) G) (μ K : Subgroup G) [Finite μ]
    (hgen : ∀ g : G, ∃ (t : μ) (k : K), g = t.val * k.val)
    (j : ℕ) (hK : Limits.IsZero (groupHomology (Rep.res K.subtype A) j)) :
    Limits.IsZero (groupHomology A j) := by
  classical
  let _ := Fintype.ofFinite μ
  let k := ULift.{u} ℂ
  let X := Rep.res K.subtype A
  let B := Rep.ind K.subtype X
  let unit : X ⟶ Rep.res K.subtype B := Rep.indResHomEquiv K.subtype X B (𝟙 B)
  let p : B ⟶ A := (Rep.indResHomEquiv K.subtype X A).symm (𝟙 X)
  have hp (x : A) : p.hom (unit.hom x) = x :=
    congrArg (fun q : X ⟶ X ↦ q.hom x) ((Rep.indResHomEquiv K.subtype X A).apply_symm_apply (𝟙 X))
  let T (t : μ) : A →ₗ[k] B := B.ρ t.val ∘ₗ unit.hom.toLinearMap ∘ₗ A.ρ t.val⁻¹
  have mulAct (C : Rep.{u} k G) (g h : G) (x : C) :
      C.ρ g (C.ρ h x) = C.ρ (g * h) x := LinearMap.congr_fun (C.ρ.map_mul g h).symm x
  have commAct (C : Rep.{u} k G) (g h : G) (x : C) :
      C.ρ g (C.ρ h x) = C.ρ h (C.ρ g x) := by rw [mulAct, mul_comm, ← mulAct]
  have hfree (s : K) (t : μ) (x : A) : T t (A.ρ s.val x) = B.ρ s.val (T t x) := by
    change B.ρ _ (unit.hom (A.ρ _ (A.ρ _ x))) = B.ρ _ (B.ρ _ (unit.hom (A.ρ _ x)))
    rw [commAct A, commAct B s.val]
    exact congrArg (B.ρ t.val) (Rep.hom_comm_apply unit s _)
  have htors (s t : μ) (x : A) : T (s * t) (A.ρ s.val x) = B.ρ s.val (T t x) := by
    change B.ρ (s.val * t.val) (unit.hom (A.ρ (s.val * t.val)⁻¹ (A.ρ s.val x))) =
      B.ρ s.val (B.ρ t.val (unit.hom (A.ρ t.val⁻¹ x)))
    rw [mulAct, mul_inv_rev, inv_mul_cancel_right, mulAct]
  let weight : k := ULift.up ((Fintype.card μ : ℂ)⁻¹)
  let avg := weight • ∑ t, T t
  have hval (x : A) : avg x = weight • ∑ t, T t x := by simp [avg, LinearMap.sum_apply]
  have hμ (s : μ) (x : A) : avg (A.ρ s.val x) = B.ρ s.val (avg x) := by
    rw [hval, hval, map_smul, map_sum]
    apply congrArg (weight • ·)
    exact (Equiv.sum_comp (Equiv.mulLeft s) (fun t ↦ T t (A.ρ s.val x))).symm.trans
      (Finset.sum_congr rfl fun t _ ↦ htors s t x)
  let i : A ⟶ B := Rep.ofHom ⟨avg, fun g ↦ LinearMap.ext fun x ↦ by
    obtain ⟨t, s, rfl⟩ := hgen g
    change avg (A.ρ _ x) = B.ρ _ (avg x)
    rw [← mulAct, ← mulAct, hμ]
    apply congrArg (B.ρ t.val)
    simp only [hval, hfree, map_smul, map_sum]⟩
  have hcard : weight * (Fintype.card μ : k) = 1 := by
    apply ULift.ext
    exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero : (Fintype.card μ : ℂ) ≠ 0)
  have retract : Retract A B := by
    refine ⟨i, p, Rep.hom_ext <| Representation.IntertwiningMap.ext <| LinearMap.ext fun x ↦ ?_⟩
    have hterm (t : μ) : p.hom (T t x) = x := by
      change p.hom (B.ρ _ (unit.hom (A.ρ _ x))) = x
      rw [Rep.hom_comm_apply, hp, mulAct, mul_inv_cancel, A.ρ.map_one]
      rfl
    change p.hom (avg x) = x
    simp only [hval, map_smul, map_sum, hterm, Finset.sum_const, Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul k, smul_smul, hcard, one_smul]
  have hz : Limits.IsZero (groupHomology B j) := hK.of_iso (groupHomology.indIso K X j)
  let d : Retract (groupHomology A j) (groupHomology B j) := retract.map (groupHomology.functor k G j)
  rw [Limits.IsZero.iff_id_eq_zero, ← d.retract, hz.eq_of_tgt d.i 0, Limits.zero_comp]

/-- Paper: Theorem 6.3.1.1 (proof), p. 296. For a short exact sequence
with vanishing positive homology in its first two positions, injectivity on
degree zero forces the positive homology of the cokernel to vanish. -/
private theorem sLocalSchwartzTor_logHomology_koszul_cokernel {G : Type u} [CommGroup G]
    {B A : Rep.{u} (ULift.{u} ℂ) G} (f : B ⟶ B) (q : B ⟶ A)
    (hf : Function.Injective f.hom) (hq : Function.Surjective q.hom)
    (hex : LinearMap.range f.hom.toLinearMap = LinearMap.ker q.hom.toLinearMap)
    (hzero : Mono (groupHomology.map (MonoidHom.id G) f 0))
    (hB : ∀ j, Limits.IsZero (groupHomology B (j + 1)))
    (j : ℕ) : Limits.IsZero (groupHomology A (j + 1)) := by
  let k := ULift.{u} ℂ
  let : Zero (ChainComplex (ModuleCat.{u} k) ℕ) := Limits.HasZeroObject.zero' _
  have hcomp : f ≫ q = 0 := by
    ext x
    change q.hom (f.hom x) = 0
    apply LinearMap.mem_ker.mp
    rw [← hex]
    exact LinearMap.mem_range_self _ _
  let X := (ShortComplex.mk f q hcomp).map (groupHomology.chainsFunctor k G)
  have hdeg (n : ℕ) : (X.map (HomologicalComplex.eval _ _ n)).ShortExact := by
    let E := X.map (HomologicalComplex.eval _ _ n)
    have hf' : E.f.hom = Finsupp.mapRange.linearMap (α := Fin n → G) f.hom.toLinearMap :=
      groupHomology.chainsMap_id_f_hom_eq_mapRange n f
    have hq' : E.g.hom = Finsupp.mapRange.linearMap (α := Fin n → G) q.hom.toLinearMap :=
      groupHomology.chainsMap_id_f_hom_eq_mapRange n q
    apply ShortComplex.ShortExact.mk' (S := E)
    · rw [ShortComplex.moduleCat_exact_iff_range_eq_ker, hf', hq']
      exact (Finsupp.range_mapRange_linearMap _ (LinearMap.ker_eq_bot.mpr hf) _).trans
        ((congrArg (fun P : Submodule k B ↦ Finsupp.submodule fun _ : Fin n → G ↦ P) hex).trans
          (Finsupp.ker_mapRange _ _).symm)
    · rw [ModuleCat.mono_iff_injective]
      change Function.Injective E.f.hom
      rw [hf']
      exact Finsupp.mapRange_injective f.hom (map_zero f.hom) hf
    · rw [ModuleCat.epi_iff_surjective]
      change Function.Surjective E.g.hom
      rw [hq']
      exact Finsupp.mapRange_surjective q.hom (map_zero q.hom) hq
  have hX : X.ShortExact := by
    have hkernel : Limits.IsLimit (Limits.KernelFork.ofι X.f X.zero) :=
      HomologicalComplex.isLimitOfEval _ _ fun n ↦
        (Limits.KernelFork.isLimitMapConeEquiv _ _).symm (hdeg n).fIsKernel
    have hcoker : Limits.IsColimit (Limits.CokernelCofork.ofπ X.g X.zero) :=
      HomologicalComplex.isColimitOfEval _ _ fun n ↦
        (Limits.CokernelCofork.isColimitMapCoconeEquiv _ _).symm (hdeg n).gIsCokernel
    let L : X.LeftHomologyData :=
      { K := X.X₁, H := 0, i := X.f, wi := X.zero, hi := hkernel, π := 0
        wπ := Limits.comp_zero
        hπ := Limits.CokernelCofork.IsColimit.ofEpiOfIsZero _ (by simp; infer_instance)
          (Limits.isZero_zero _) }
    let R : X.RightHomologyData :=
      { Q := X.X₃, H := 0, p := X.g, wp := X.zero, hp := hcoker, ι := 0
        wι := Limits.zero_comp
        hι := Limits.KernelFork.IsLimit.ofMonoOfIsZero _ (by simp; infer_instance)
          (Limits.isZero_zero _) }
    let data : X.HomologyData :=
      { left := L, right := R, iso := Iso.refl _, comm := by simp [L, R] }
    exact ShortComplex.ShortExact.mk' ⟨data, Limits.isZero_zero _⟩
      (HomologicalComplex.mono_of_mono_f _ fun n ↦ (hdeg n).mono_f)
      (HomologicalComplex.epi_of_epi_f _ fun n ↦ (hdeg n).epi_g)
  cases j with
  | zero =>
    have h := (hX.homology_exact₁ 1 0 rfl).mono_g_iff.mp hzero
    have hδ := hX.mono_δ 1 0 rfl (hB 0)
    change hX.δ 1 0 rfl = 0 at h
    change Limits.IsZero (X.X₃.homology 1)
    rw [Limits.IsZero.iff_id_eq_zero]
    apply (cancel_mono (hX.δ 1 0 rfl)).1
    simp [h]
  | succ j =>
    have : Mono (hX.δ (j + 2) (j + 1) rfl) := hX.mono_δ _ _ rfl (hB (j + 1))
    exact @Limits.IsZero.of_mono _ _ _ _ _ (hX.δ (j + 2) (j + 1) rfl) this (hB j)

/-- Paper: Theorem 6.3.1.1 (proof), p. 296. In the one-variable Laurent
resolution with vector coefficients the shift minus the identity is injective,
and its image is the kernel of summing the coefficients. -/
private theorem sLocalSchwartzTor_logHomology_koszul_laurent (V : Type u)
    [AddCommGroup V] [Module (ULift.{u} ℂ) V] :
    let S := Finsupp.lmapDomain V (ULift.{u} ℂ) (fun n : ℤ ↦ n - 1)
    let ε := Finsupp.lsum (R := ULift.{u} ℂ) (ULift.{u} ℂ) (fun _ : ℤ ↦ LinearMap.id (M := V))
    let D : Module.End (ULift.{u} ℂ) (ℤ →₀ V) := S - 1
    Function.Injective D ∧ D.range = ε.ker := by
  classical
  intro S ε D
  have hs (n : ℤ) (a : V) : D (Finsupp.single n a) =
      Finsupp.single (n - 1) a - Finsupp.single n a := by
    simp [D, S, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  have he (n : ℤ) (a : V) : ε (Finsupp.single n a) = a := by simp [ε]
  constructor
  · apply (injective_iff_map_eq_zero _).2
    intro x hx
    have heq : S x = x := sub_eq_zero.mp hx
    by_contra hn
    obtain ⟨n, hn, hmin⟩ := x.support.exists_min_image id (Finsupp.support_nonempty_iff.mpr hn)
    have hx' : x (n - 1) = x n := by
      simpa [S, Finsupp.lmapDomain_apply, Finsupp.mapDomain_apply_of_injective
        (show Function.Injective (fun i : ℤ ↦ i - 1) from sub_left_injective)] using
          (Finsupp.ext_iff.mp heq (n - 1)).symm
    have h := hmin (n - 1) (Finsupp.mem_support_iff.mpr (hx' ▸ Finsupp.mem_support_iff.mp hn))
    change n ≤ n - 1 at h
    omega
  · have step (n : ℤ) (a : V) :
        Finsupp.single (n - 1) a - Finsupp.single n a ∈ D.range := ⟨_, hs n a⟩
    have diff (a : V) (n : ℤ) : Finsupp.single n a - Finsupp.single 0 a ∈ D.range := by
      induction n using Int.induction_on with
      | zero => simp
      | succ i ih =>
        have h := D.range.sub_mem ih (step ((i : ℤ) + 1) a)
        simpa only [add_sub_cancel_right, sub_sub_sub_cancel_left] using h
      | pred i ih =>
        simpa only [sub_add_sub_cancel] using D.range.add_mem (step (-(i : ℤ)) a) ih
    refine le_antisymm ?_ ?_
    · rintro _ ⟨x, rfl⟩
      change ε (D x) = 0
      induction x using Finsupp.induction_linear with
      | zero => simp
      | add _ _ hx hy => simp [hx, hy]
      | single n a => rw [hs, map_sub, he, he, sub_self]
    · intro x hx
      have h : x - Finsupp.single 0 (ε x) ∈ D.range := by
        clear hx
        induction x using Finsupp.induction_linear with
        | zero => simp
        | single n a => simpa only [he] using diff a n
        | add y z hy hz =>
          simpa only [map_add, Finsupp.single_add, add_sub_add_comm] using D.range.add_mem hy hz
      simpa only [LinearMap.mem_ker.mp hx, Finsupp.single_zero, sub_zero] using h

/-- Paper: Theorem 6.3.1.1 (proof), p. 296. On the Laurent module supported
on the integer cosets, a map out of the copy at zero that intertwines the
kernel action extends by translation to an equivariant map. -/
private theorem sLocalSchwartzTor_logHomology_koszul_lift {G : Type u} [CommGroup G]
    (A : Rep.{u} (ULift.{u} ℂ) G) (p : G →* Multiplicative ℤ) (t : G)
    (ht : p t = Multiplicative.ofAdd 1)
    (σ : Representation (ULift.{u} ℂ) G (ℤ →₀ A))
    (hσ : ∀ h n x, σ h (Finsupp.single n x) = Finsupp.single (n + (p h).toAdd) (A.ρ h x))
    (Y : Rep.{u} (ULift.{u} ℂ) G) (l : Rep.res p.ker.subtype A ⟶ Rep.res p.ker.subtype Y) :
    ∃ L : Rep.of σ ⟶ Y, ∀ x, L.hom (Finsupp.single 0 x) = l.hom x := by
  let k := ULift.{u} ℂ
  let T : (ℤ →₀ A) →ₗ[k] Y := Finsupp.lsum k fun n ↦
    Y.ρ (t ^ n) ∘ₗ l.hom.toLinearMap ∘ₗ A.ρ ((t ^ n)⁻¹)
  have hT (n : ℤ) (x : A) : T (Finsupp.single n x) =
      Y.ρ (t ^ n) (l.hom (A.ρ ((t ^ n)⁻¹) x)) := by simp [T]
  refine ⟨Rep.ofHom ⟨T, fun h ↦ ?_⟩, fun x ↦ by simpa using hT 0 x⟩
  apply Finsupp.lhom_ext'
  intro n
  ext x
  change T (σ h (Finsupp.single n x)) = Y.ρ h (T (Finsupp.single n x))
  rw [hσ, hT, hT]
  let m := n + (p h).toAdd
  let a := (t ^ m)⁻¹ * h * t ^ n
  have ha : p a = 1 := by
    apply Multiplicative.toAdd.injective
    simp [a, m, ht, map_zpow]
  have ha' : (t ^ m)⁻¹ * h = a * (t ^ n)⁻¹ := by simp [a]
  have hY : t ^ m * a = h * t ^ n := by simp [a, ← mul_assoc]
  have hl := Rep.hom_comm_apply l (⟨a, ha⟩ : p.ker) (A.ρ ((t ^ n)⁻¹) x)
  change l.hom (A.ρ a _) = Y.ρ a _ at hl
  change Y.ρ (t ^ m) (l.hom (A.ρ ((t ^ m)⁻¹) (A.ρ h x))) = _
  have act (V : Rep.{u} k G) (b c : G) (v : V) :
      V.ρ (b * c) v = V.ρ b (V.ρ c v) := by rw [V.ρ.map_mul]; rfl
  rw [← act, ha', act, hl, ← act, hY, act]

/-- Paper: Theorem 6.3.1.1 (proof), p. 296. A retraction onto the Laurent
coefficient module transfers vanishing from the induced module. Shapiro's
lemma computes the latter over the kernel of the last coordinate. -/
private theorem sLocalSchwartzTor_logHomology_koszul_induced {G : Type u} [CommGroup G]
    (A : Rep.{u} (ULift.{u} ℂ) G) (p : G →* Multiplicative ℤ) (t : G)
    (ht : p t = Multiplicative.ofAdd 1)
    (σ : Representation (ULift.{u} ℂ) G (ℤ →₀ A))
    (hσ : ∀ h n x, σ h (Finsupp.single n x) = Finsupp.single (n + (p h).toAdd) (A.ρ h x))
    (j : ℕ) (hj : Limits.IsZero (groupHomology (Rep.res p.ker.subtype A) j)) :
    Limits.IsZero (groupHomology (Rep.of σ) j) := by
  let H := p.ker
  let X := Rep.res H.subtype A
  let B := Rep.of σ
  let I := Rep.ind H.subtype X
  let unit : X ⟶ Rep.res H.subtype I := Rep.indResHomEquiv H.subtype X I (𝟙 I)
  obtain ⟨s, hs⟩ := sLocalSchwartzTor_logHomology_koszul_lift A p t ht σ hσ I unit
  let incl : X ⟶ Rep.res H.subtype B := Rep.ofHom ⟨Finsupp.lsingle 0, fun h ↦ by
    apply LinearMap.ext
    intro x
    change Finsupp.single 0 (A.ρ h.val x) = σ h.val (Finsupp.single 0 x)
    rw [hσ, h.property]; rfl⟩
  let q : I ⟶ B := (Rep.indResHomEquiv H.subtype X B).symm incl
  have hq (x : A) : q.hom (unit.hom x) = Finsupp.single 0 x :=
    congrArg (fun l : X ⟶ Rep.res H.subtype B ↦ l.hom x)
      ((Rep.indResHomEquiv H.subtype X B).apply_symm_apply incl)
  have retract : Retract B I := by
    refine ⟨s, q, Rep.hom_ext <| Representation.IntertwiningMap.ext <| Finsupp.lhom_ext' fun n ↦ ?_⟩
    apply LinearMap.ext
    intro x
    have htranslate (x : A) :
        σ (t ^ n) (Finsupp.single 0 (A.ρ ((t ^ n)⁻¹) x)) = Finsupp.single n x := by
      simp [hσ, ht]
    change q.hom (s.hom (Finsupp.single n x)) = Finsupp.single n x
    rw [← htranslate x]
    change q.hom (s.hom (B.ρ _ _)) = B.ρ _ _
    rw [Rep.hom_comm_apply, Rep.hom_comm_apply, hs, hq]
  have hz := hj.of_iso (groupHomology.indIso H X j)
  let d := retract.map (groupHomology.functor (ULift.{u} ℂ) G j)
  rw [Limits.IsZero.iff_id_eq_zero]
  exact d.retract.symm.trans ((congrArg (· ≫ d.r) (hz.eq_of_tgt d.i 0)).trans Limits.zero_comp)

/-- Paper: Theorem 6.3.1.1 (proof), p. 296. On degree-zero homology of the
Laurent module, shifting the index down one acts by the last generator on the
kernel coinvariants. Its difference is therefore injective under regularity. -/
private theorem sLocalSchwartzTor_logHomology_koszul_degreeZero {G : Type u} [CommGroup G]
    (A : Rep.{u} (ULift.{u} ℂ) G) (p : G →* Multiplicative ℤ) (t : G)
    (ht : p t = Multiplicative.ofAdd 1)
    (σ : Representation (ULift.{u} ℂ) G (ℤ →₀ A))
    (hσ : ∀ h n x, σ h (Finsupp.single n x) = Finsupp.single (n + (p h).toAdd) (A.ρ h x))
    (f : Rep.of σ ⟶ Rep.of σ)
    (hf : ∀ n x, f.hom (Finsupp.single n x) = Finsupp.single (n - 1) x - Finsupp.single n x)
    (hreg : ∀ x, A.ρ t x - x ∈ Representation.Coinvariants.ker (A.ρ.comp p.ker.subtype) →
      x ∈ Representation.Coinvariants.ker (A.ρ.comp p.ker.subtype)) :
    Mono ((groupHomology.functor (ULift.{u} ℂ) G 0).map f) := by
  let k := ULift.{u} ℂ
  let X := Rep.res p.ker.subtype A
  let B := Rep.of σ
  let Y := Rep.trivial k G X.ρ.Coinvariants
  let l : X ⟶ Rep.res p.ker.subtype Y := Rep.ofHom ⟨Representation.Coinvariants.mk X.ρ,
    fun h ↦ LinearMap.ext fun x ↦ Representation.Coinvariants.mk_self_apply X.ρ h x⟩
  obtain ⟨L, hL⟩ := sLocalSchwartzTor_logHomology_koszul_lift A p t ht σ hσ Y l
  let J := (Representation.Coinvariants.mk σ) ∘ₗ (Finsupp.lsingle (R := k) (M := A) (0 : ℤ))
  have hJ (n : ℤ) (x : A) : Representation.Coinvariants.mk σ (Finsupp.single n x) =
      J (A.ρ (t ^ n)⁻¹ x) := by
    have h := Representation.Coinvariants.mk_self_apply σ (t ^ n)
      (Finsupp.single 0 (A.ρ ((t ^ n)⁻¹) x))
    simpa [hσ, ht, J] using h
  have hsurj : Function.Surjective J := by
    intro y
    obtain ⟨b, rfl⟩ := Representation.Coinvariants.mk_surjective σ y
    change Representation.Coinvariants.mk σ b ∈ J.range
    induction b using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simpa only [map_add] using J.range.add_mem hx hy
    | single n x => exact ⟨_, (hJ n x).symm⟩
  have hker (x : A) : J x = 0 ↔ x ∈ Representation.Coinvariants.ker X.ρ := by
    constructor
    · intro hx
      let K := Representation.Coinvariants.lift σ L.hom.toLinearMap
        (fun h ↦ LinearMap.ext fun b ↦ Rep.hom_comm_apply L h b)
      apply (Representation.Coinvariants.mk_eq_zero X.ρ).mp
      change l.hom x = 0
      rw [← hL]
      exact (congrArg K hx).trans (map_zero K)
    · intro hx
      have hi (h : p.ker) : J ∘ₗ X.ρ h = J := by
        apply LinearMap.ext
        intro x
        change Representation.Coinvariants.mk σ (Finsupp.single 0 (A.ρ h.val x)) =
          Representation.Coinvariants.mk σ (Finsupp.single 0 x)
        have hh : p h.val = 1 := h.property
        simpa [hσ, hh] using
          Representation.Coinvariants.mk_self_apply σ h.val (Finsupp.single 0 x)
      let K := Representation.Coinvariants.lift X.ρ J hi
      exact (congrArg K ((Representation.Coinvariants.mk_eq_zero X.ρ).mpr hx)).trans (map_zero K)
  let F := (Rep.coinvariantsFunctor k G).map f
  have hF : Mono F := by
    rw [ModuleCat.mono_iff_injective]
    apply (injective_iff_map_eq_zero F.hom).mpr
    intro b hb
    obtain ⟨x, rfl⟩ := hsurj b
    change Representation.Coinvariants.mk σ (f.hom (Finsupp.single 0 x)) = 0 at hb
    rw [hf, map_sub, hJ] at hb
    change J x = 0
    apply (hker x).mpr
    apply hreg
    apply (hker _).mp
    simpa [map_sub, J] using hb
  have he := groupHomology.map_id_comp_H0Iso_hom f
  have : Mono ((groupHomology.H0Iso B).hom ≫ F) := mono_comp _ _
  rw [← he] at this
  exact @mono_of_mono _ _ _ _ _ _ (groupHomology.H0Iso B).hom this

/-- Paper: Theorem 6.3.1.1 (proof), p. 296. Adjoining one Laurent generator to
a subgroup with vanishing positive homology preserves that vanishing when the
new difference is injective on the subgroup coinvariants. -/
private theorem sLocalSchwartzTor_logHomology_koszul_adjoin {G : Type u} [CommGroup G]
    (A : Rep.{u} (ULift.{u} ℂ) G) (p : G →* Multiplicative ℤ) (t : G)
    (ht : p t = Multiplicative.ofAdd 1)
    (hreg : ∀ x, A.ρ t x - x ∈ Representation.Coinvariants.ker (A.ρ.comp p.ker.subtype) →
      x ∈ Representation.Coinvariants.ker (A.ρ.comp p.ker.subtype))
    (hH : ∀ j, Limits.IsZero (groupHomology (Rep.res p.ker.subtype A) (j + 1)))
    (j : ℕ) : Limits.IsZero (groupHomology A (j + 1)) := by
  let k := ULift.{u} ℂ
  let T (h : G) : Module.End k (ℤ →₀ A) := Finsupp.lsum k fun n ↦
    Finsupp.lsingle (n + (p h).toAdd) ∘ₗ A.ρ h
  have hT (h : G) (n : ℤ) (x : A) :
      T h (Finsupp.single n x) = Finsupp.single (n + (p h).toAdd) (A.ρ h x) := by simp [T]
  let σ : Representation k G (ℤ →₀ A) :=
    { toFun := T
      map_one' := Finsupp.lhom_ext' fun n ↦ LinearMap.ext fun x ↦ by simp [hT]
      map_mul' := fun h l ↦ Finsupp.lhom_ext' fun n ↦ LinearMap.ext fun x ↦ by
        change T (h * l) (Finsupp.single n x) = T h (T l (Finsupp.single n x))
        simp [hT, add_left_comm, add_comm] }
  let B := Rep.of σ
  let S := Finsupp.lmapDomain A k (fun n : ℤ ↦ n - 1)
  let ε := Finsupp.lsum (R := k) k (fun _ : ℤ ↦ LinearMap.id (M := A))
  have hs (n : ℤ) (x : A) : S (Finsupp.single n x) = Finsupp.single (n - 1) x := by
    simp [S, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  have he (n : ℤ) (x : A) : ε (Finsupp.single n x) = x := by simp [ε]
  let shift : B ⟶ B := Rep.ofHom ⟨S, fun h ↦ Finsupp.lhom_ext' fun n ↦ LinearMap.ext fun x ↦ by
    change S (T h (Finsupp.single n x)) = T h (S (Finsupp.single n x))
    rw [hT, hs, hs, hT]
    congr 1
    omega⟩
  let q : B ⟶ A := Rep.ofHom ⟨ε, fun h ↦ Finsupp.lhom_ext' fun n ↦ LinearMap.ext fun x ↦ by
    change ε (T h (Finsupp.single n x)) = A.ρ h (ε (Finsupp.single n x))
    rw [hT, he, he]⟩
  let f := shift - 𝟙 B
  obtain ⟨hinj, hker⟩ := sLocalSchwartzTor_logHomology_koszul_laurent A
  refine sLocalSchwartzTor_logHomology_koszul_cokernel f q hinj
    (fun x ↦ ⟨Finsupp.single 0 x, he 0 x⟩) hker ?_ ?_ j
  · apply sLocalSchwartzTor_logHomology_koszul_degreeZero A p t ht σ hT f _ hreg
    intro n x
    change S (Finsupp.single n x) - Finsupp.single n x = _
    rw [hs]
  · exact fun m ↦ sLocalSchwartzTor_logHomology_koszul_induced A p t ht σ hT _ (hH m)

/-- Paper: Theorem 6.3.1.1 (proof), p. 296. The relations defining
coinvariants are generated by the differences of any generating family. -/
private theorem sLocalSchwartzTor_logHomology_koszul_relations {G : Type u} [CommGroup G]
    (A : Rep.{u} (ULift.{u} ℂ) G) {r : ℕ} (g : Fin r → G)
    (hg : Function.Surjective (fun n : Fin r → ℤ ↦ ∏ k, g k ^ n k)) :
    Representation.Coinvariants.ker A.ρ = ⨆ k, (A.ρ (g k) - 1).range := by
  let Q := ⨆ k, (A.ρ (g k) - 1).range
  let H : Subgroup G :=
    { carrier := {a | ∀ x, Q.mkQ (A.ρ a x) = Q.mkQ x}
      one_mem' := by simp
      mul_mem' := fun {a b} ha hb x ↦ by
        rw [A.ρ.map_mul]
        change Q.mkQ (A.ρ a (A.ρ b x)) = _
        exact (ha _).trans (hb _)
      inv_mem' := fun {a} h x ↦ by
        have e := h (A.ρ a⁻¹ x)
        simpa using e.symm }
  have hm (k : Fin r) : g k ∈ H := fun x ↦
    (Submodule.Quotient.eq Q).2 ((le_iSup (fun i ↦ (A.ρ (g i) - 1).range) k)
      (LinearMap.mem_range_self _ x))
  refine le_antisymm (Submodule.span_le.mpr ?_) (iSup_le fun k x ⟨v, hv⟩ ↦ ?_)
  · rintro _ ⟨⟨a, x⟩, rfl⟩
    obtain ⟨n, rfl⟩ := hg a
    have h : (∏ k, g k ^ n k) ∈ H := H.prod_mem fun k _ ↦ H.zpow_mem (hm k) _
    exact (Submodule.Quotient.eq Q).1 (h x)
  · exact hv ▸ Representation.Coinvariants.sub_mem_ker (g k) v

/-- Paper: Theorem 6.3.1.1 (proof), p. 296. In integer coordinates the
kernel of the last coordinate has the preceding generators as a basis.
Iterating the one-generator step starts with the trivial group. -/
private theorem sLocalSchwartzTor_logHomology_koszul_induction {r : ℕ} {G : Type u} [CommGroup G]
    (A : Rep.{u} (ULift.{u} ℂ) G) (g : Fin r → G)
    (hg : Function.Bijective (fun n : Fin r → ℤ ↦ ∏ k, g k ^ n k))
    (hreg : ∀ i : Fin r,
      let D (k : Fin r) := A.ρ (g k) - 1
      let Q := ⨆ k : Fin i.val, (D (Fin.castLE i.isLt.le k)).range
      ∀ f, D i f ∈ Q → f ∈ Q)
    (j : ℕ) : Limits.IsZero (groupHomology A (j + 1)) := by
  classical
  induction r generalizing G j with
  | zero =>
    have := Function.Surjective.subsingleton hg.2
    exact isZero_groupHomology_succ_of_subsingleton A j
  | succ r ih =>
    let pow : Multiplicative (Fin (r + 1) → ℤ) →* G :=
      { toFun := fun n ↦ ∏ i, g i ^ n.toAdd i
        map_one' := by change (∏ i, g i ^ (0 : ℤ)) = 1; simp
        map_mul' := fun n m ↦ by
          change (∏ i, g i ^ (n.toAdd i + m.toAdd i)) = _
          simp only [zpow_add, Finset.prod_mul_distrib] }
    let e : Multiplicative (Fin (r + 1) → ℤ) ≃* G :=
      MulEquiv.ofBijective pow (show Function.Bijective pow from hg)
    let p : G →* Multiplicative ℤ :=
      (Pi.evalAddMonoidHom (fun _ : Fin (r + 1) ↦ ℤ) (Fin.last r)).toMultiplicative.comp
        e.symm.toMonoidHom
    have hp (n : Fin (r + 1) → ℤ) :
        p (∏ i, g i ^ n i) = Multiplicative.ofAdd (n (Fin.last r)) :=
      congrArg (fun m : Multiplicative (Fin (r + 1) → ℤ) ↦ Multiplicative.ofAdd (m.toAdd (Fin.last r)))
        (e.symm_apply_apply (.ofAdd n))
    have hsingle (i : Fin (r + 1)) :
        (∏ k, g k ^ ((Pi.single i 1 : Fin (r + 1) → ℤ) k)) = g i := by
      rw [Finset.prod_eq_single i] <;> simp_all
    have ht : p (g (Fin.last r)) = Multiplicative.ofAdd 1 := by
      rw [← hsingle (Fin.last r), hp, Pi.single_eq_same]
    let gen (i : Fin r) : p.ker := ⟨g i.castSucc, by
      change p (g i.castSucc) = 1
      rw [← hsingle i.castSucc, hp, Pi.single_eq_of_ne (Fin.ne_of_lt (Fin.castSucc_lt_last i)).symm]
      rfl⟩
    have hprod (n : Fin r → ℤ) (a : ℤ) :
        (∏ i, g i ^ ((Fin.snoc n a : Fin (r + 1) → ℤ) i)) =
          (∏ i, (gen i : G) ^ n i) * g (Fin.last r) ^ a := by
      simp [Fin.prod_univ_castSucc, gen]
    have hval (n : Fin r → ℤ) :
        ((∏ i, gen i ^ n i : p.ker) : G) = ∏ i, (gen i : G) ^ n i := by
      simp
    have hb : Function.Bijective (fun n : Fin r → ℤ ↦ ∏ k, gen k ^ n k) := by
      constructor
      · intro n m he
        have h := congrArg Subtype.val he
        rw [hval, hval] at h
        have hn := hg.1 (a₁ := Fin.snoc n 0) (a₂ := Fin.snoc m 0) (by simpa [hprod] using h)
        exact funext fun i ↦ by simpa using congrFun hn i.castSucc
      · rintro ⟨a, ha⟩
        obtain ⟨n, rfl⟩ := hg.2 a
        have hlast : n (Fin.last r) = 0 := congrArg Multiplicative.toAdd ((hp n).symm.trans ha)
        refine ⟨fun i ↦ n i.castSucc, Subtype.ext ?_⟩
        rw [hval]
        change _ = ∏ i, g i ^ n i
        rw [Fin.prod_univ_castSucc, hlast, zpow_zero, mul_one]
    apply sLocalSchwartzTor_logHomology_koszul_adjoin A p (g (Fin.last r)) ht
    · have hrel := sLocalSchwartzTor_logHomology_koszul_relations (Rep.res p.ker.subtype A) gen hb.2
      rw [show Representation.Coinvariants.ker (A.ρ.comp p.ker.subtype) = _ from hrel]
      exact hreg (Fin.last r)
    · exact fun m ↦ ih (Rep.res p.ker.subtype A) gen hb (fun i ↦ hreg i.castSucc) m

/-- Paper: Theorem 6.3.1.1 (proof), p. 296. For a free abelian group of
positive rank, injectivity of each generator difference modulo its predecessors
gives vanishing of positive bar homology via the Koszul resolution. -/
private theorem sLocalSchwartzTor_logHomology_koszul {G : Type u} [CommGroup G]
    (A : Rep.{u} (ULift.{u} ℂ) G) {r : ℕ} (g : Fin (r + 1) → G)
    (hg : Function.Bijective (fun n : Fin (r + 1) → ℤ ↦ ∏ k, g k ^ n k))
    (hreg : ∀ i : Fin (r + 1),
      let D (k : Fin (r + 1)) := A.ρ (g k) - 1
      let Q := ⨆ k : Fin i.val, (D (Fin.castLE i.isLt.le k)).range
      ∀ f, D i f ∈ Q → f ∈ Q)
    (j : ℕ) (hj : 1 ≤ j) : Limits.IsZero (groupHomology A j) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  exact sLocalSchwartzTor_logHomology_koszul_induction A g hg hreg n

/-- Paper: Theorem 6.3.1.1 (proof), p. 296. Restrict to the subgroup generated
by the free generators. Its differences act on the original coefficient module.
When there are no free generators its positive homology vanishes directly. -/
private theorem sLocalSchwartzTor_logHomology_freeFactor {G : Type u} [CommGroup G]
    (A : Rep.{u} (ULift.{u} ℂ) G) (μ : Subgroup G) [Finite μ] {r : ℕ} (g : Fin r → G)
    (hg : Function.Bijective (fun p : μ × (Fin r → ℤ) ↦ p.1.val * ∏ k, g k ^ p.2 k))
    (hreg : ∀ i : Fin r,
      let D (k : Fin r) := A.ρ (g k) - 1
      let Q := ⨆ k : Fin i.val, (D (Fin.castLE i.isLt.le k)).range
      ∀ f, D i f ∈ Q → f ∈ Q)
    (j : ℕ) (hj : 1 ≤ j) : Limits.IsZero (groupHomology A j) := by
  classical
  let pow : Multiplicative (Fin r → ℤ) →* G :=
    { toFun := fun n ↦ ∏ i, g i ^ n.toAdd i
      map_one' := by change (∏ i, g i ^ (0 : ℤ)) = 1; simp
      map_mul' := fun n m ↦ by
        change (∏ i, g i ^ (n.toAdd i + m.toAdd i)) = _
        simp only [zpow_add, Finset.prod_mul_distrib] }
  let K := pow.range
  let gen (i : Fin r) : K := ⟨g i, Multiplicative.ofAdd (Pi.single i (1 : ℤ)), by
    change (∏ k, g k ^ ((Pi.single i 1 : Fin r → ℤ) k)) = g i
    rw [Finset.prod_eq_single i] <;> simp_all⟩
  have hprod (n : Fin r → ℤ) : ((∏ i, gen i ^ n i : K) : G) = pow (.ofAdd n) := by
    change K.subtype (∏ i, gen i ^ n i) = _
    rw [map_prod]
    simp only [map_zpow]
    rfl
  have hb : Function.Bijective (fun n : Fin r → ℤ ↦ ∏ i, gen i ^ n i) := by
    constructor
    · intro n m h
      have he : pow (.ofAdd n) = pow (.ofAdd m) := by
        simpa only [← hprod] using congrArg Subtype.val h
      have hp := hg.1 (a₁ := (1, n)) (a₂ := (1, m)) (by simpa [pow] using he)
      exact congrArg Prod.snd hp
    · rintro ⟨_, n, rfl⟩
      exact ⟨n.toAdd, Subtype.ext (hprod n.toAdd)⟩
  refine sLocalSchwartzTor_logHomology_average A μ K ?_ j ?_
  · intro a
    obtain ⟨⟨t, n⟩, h⟩ := hg.2 a
    exact ⟨t, ∏ i, gen i ^ n i, by rw [hprod]; exact h.symm⟩
  · cases r with
    | zero =>
      have : Subsingleton K := Function.Surjective.subsingleton hb.2
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      exact isZero_groupHomology_succ_of_subsingleton _ _
    | succ r =>
      exact sLocalSchwartzTor_logHomology_koszul (Rep.res K.subtype A) gen hb hreg j hj

/-- Paper: Theorem 6.3.1.1 (proof), p. 296. On one valuation index the
ordinary units act by character-twisted translations of the log profiles.
Their positive algebraic homology vanishes. After torsion averaging, the
periodizations in successive independent unit directions compute the
degree-zero quotients of the successive Koszul complexes.
Deviation: The torsion average and the phase change apply to every unitary twist. -/
private theorem sLocalSchwartzTor_logHomology (χ : Hₛ →* Circle) (j : ℕ) (hj : 1 ≤ j) :
    Limits.IsZero (groupHomology (sLocalSchwartzTor_logRep F S χ) j) := by
  obtain ⟨μ, hμ, g, hg, hv⟩ := sLocalSchwartzTor_logHomology_generators F S
  exact sLocalSchwartzTor_logHomology_freeFactor (sLocalSchwartzTor_logRep F S χ) μ g hg
    (sLocalSchwartzTor_logHomology_regular F _ hv (χ ∘ g)) j hj

/-- Paper: Theorem 6.3.1.1 (proof), p. 295. On a single-character image,
one continuous angular character gives the action on every output coefficient. -/
private def sLocalSchwartzTor_angularOperator (P : Aₛ ⟶ Aₛ) : Prop :=
  ∃ ω : PontryaginDual Angles, ∀ k (f : Eₛ),
    schwartzBruhatUnitRepresentation (sLocalSchwartzTor_angles F S k) (P.hom f) = (ω k : ℂ) • P.hom f

/-- Paper: Theorem 6.3.1.1 (proof), p. 295. Finite angular sums approximate
the identity pointwise in the Schwartz–Bruhat topology. Equivalently, any
closed additive submonoid of coefficient maps containing the equivariant
operators with single-character image contains the identity.
Deviation: Compact abelian isotype density supplies the approximation proved with Fejér means on the page. -/
private theorem sLocalSchwartzTor_angularApprox
    (M : AddSubmonoid (Eₛ → Eₛ)) (hM : IsClosed (M : Set (Eₛ → Eₛ)))
    (hP : ∀ P : Aₛ ⟶ Aₛ, sLocalSchwartzTor_angularOperator F S P →
      (fun f : Eₛ ↦ P.hom f) ∈ M) :
    (id : Eₛ → Eₛ) ∈ M := by
  let (w : InfinitePlace F) : ProperSpace w.Completion := ⟨fun x r ↦ by
    have he := InfinitePlace.Completion.isometry_extensionEmbedding w
    rw [← he.preimage_closedBall x r]
    exact he.isClosedEmbedding.isCompact_preimage (isCompact_closedBall _ _)⟩
  let (w : S) : ProperSpace (w.val.adicCompletion F) := properSpace_adicCompletion w.val
  let : T2Space Eₛ := schwartzBruhat_eval_t2
  let : CompleteSpace Eₛ := sAdeleSchwartz_complete F S
  let σ := schwartzBruhatUnitRepresentation.comp (sLocalSchwartzTor_angles F S)
  have hjoint : Continuous fun p : (SAdeleRing F S)ˣ × Eₛ ↦
      schwartzBruhatUnitRepresentation p.1 p.2 := continuous_sAdeleSchwartz_unitTranslate
  have hρ (g : Γₛ) : Continuous (ρ g) := by
    change Continuous (fun f : Eₛ ↦ schwartzBruhatUnitRepresentation (sUnitEmbedding F S g) f)
    exact hjoint.comp (f := fun f : Eₛ ↦ (sUnitEmbedding F S g, f))
      (continuous_const.prodMk continuous_id)
  have hσ : Continuous (fun p : Angles × Eₛ ↦ σ p.1 p.2) := by
    exact hjoint.comp (f := fun p : Angles × Eₛ ↦ (sLocalSchwartzTor_angles F S p.1, p.2))
      (((sLocalSchwartzTor_angles_continuous F S).comp continuous_fst).prodMk continuous_snd)
  apply sLocalSchwartzTor_compactApprox ρ hρ σ hσ _ M hM hP
  intro g k x
  let T := schwartzBruhatUnitRepresentation (R := SAdeleRing F S)
  let a := sUnitEmbedding F S g
  let b := sLocalSchwartzTor_angles F S k
  exact LinearMap.congr_fun ((T.map_mul b a).symm.trans
    ((congrArg T (mul_comm b a)).trans (T.map_mul a b))) x

/-- Paper: Theorem 6.3.1.1 (proof), p. 294. The archimedean coefficients on a
fixed angular character, with the topology inherited from the Schwartz space. -/
private def sLocalSchwartzTor_mellinApprox_archIsotype
    (ω : PontryaginDual (∀ w : InfinitePlace F, Metric.sphere (0 : w.Completion) 1)) :
    Submodule ℂ (SchwartzBruhat (Multiplicative (InfiniteAdeleRing F))) where
  carrier := {f | ∀ k (x : InfiniteAdeleRing F),
    f (Multiplicative.ofAdd (fun w ↦ (k w).val * x w)) = (ω k : ℂ) * f (Multiplicative.ofAdd x)}
  zero_mem' := by simp
  add_mem' := by
    intro f g hf hg k x
    simp only [SchwartzBruhat.coe_add, Pi.add_apply, hf k, hg k, mul_add]
  smul_mem' := by
    intro c f hf k x
    simp only [SchwartzBruhat.coe_smul, Pi.smul_apply, smul_eq_mul, hf k, mul_left_comm c]

/-- Paper: Theorem 6.3.1.1 (proof), p. 295. Forward pullback by an
archimedean idele preserves each angular character. -/
private def sLocalSchwartzTor_mellinApprox_pullback
    (ω : PontryaginDual (∀ w : InfinitePlace F, Metric.sphere (0 : w.Completion) 1)) :
    Representation ℂ (InfiniteAdeleRing F)ˣ (sLocalSchwartzTor_mellinApprox_archIsotype F ω) := by
  let X := sLocalSchwartzTor_mellinApprox_archIsotype F ω
  let L := (schwartzBruhatUnitRepresentation (R := InfiniteAdeleRing F)).comp invMonoidHom
  have hL (g : (InfiniteAdeleRing F)ˣ) (f : SchwartzBruhat (Multiplicative (InfiniteAdeleRing F)))
      (x : InfiniteAdeleRing F) : L g f (Multiplicative.ofAdd x) = f (Multiplicative.ofAdd (g.val * x)) := by
    rw [show L g f = schwartzBruhatUnitTranslate g⁻¹ f from rfl, schwartzBruhatUnitTranslate_apply, inv_inv]
  have hX (g : (InfiniteAdeleRing F)ˣ) (f : X) : L g f.val ∈ X := by
    intro k x
    rw [hL, hL]
    convert f.property k (g.val * x) using 2
    funext w
    exact mul_left_comm _ _ _
  refine
    { toFun := fun g ↦ ((L g).domRestrict X).codRestrict X (hX g)
      map_one' := LinearMap.ext fun f ↦ Subtype.ext (LinearMap.congr_fun L.map_one f.val)
      map_mul' := fun g g' ↦ LinearMap.ext fun f ↦ Subtype.ext (LinearMap.congr_fun (L.map_mul g g') f.val) }

/-- The archimedean component of a diagonal ordinary unit. -/
private def sLocalSchwartzTor_mellinApprox_archEmbedding : Hₛ →* (InfiniteAdeleRing F)ˣ :=
  ((MonoidHom.fst _ _).comp MulEquiv.prodUnits.toMonoidHom).comp
    ((sUnitEmbedding F S).comp (Hₛ).subtype)

/-- Paper: Theorem 6.3.1.1 (proof), pp. 294–295. Divide each archimedean component
by its positive Euclidean radius to get its angular component. -/
private def sLocalSchwartzTor_mellinApprox_archAngle : (InfiniteAdeleRing F)ˣ →*
    (∀ w : InfinitePlace F, Metric.sphere (0 : w.Completion) 1) := by
  refine MonoidHom.pi fun w ↦ ?_
  let ev := Units.map (Pi.evalRingHom InfinitePlace.Completion w).toMonoidHom
  let radius := (Units.map (nnNormHom (α := w.Completion)).toMonoidHom).comp ev
  let pos := (infinitePlaceRealPower F w 1).comp radius
  let angle := (Units.coeHom w.Completion).comp (ev / pos)
  refine angle.codRestrict (Submonoid.unitSphere w.Completion) fun g ↦ ?_
  apply mem_sphere_zero_iff_norm.mpr
  change ‖((ev g / pos g : w.Completionˣ) : w.Completion)‖ = 1
  have hr : ‖(pos g).val‖ = ‖(ev g).val‖ := by
    rw [← (InfinitePlace.Completion.isometry_extensionEmbedding w).norm_map_of_map_zero (map_zero _)]
    change ‖InfinitePlace.Completion.extensionEmbedding w (infinitePlaceRealPower F w 1 (radius g)).val‖ = _
    rw [infinitePlaceRealPower_apply, Real.rpow_one, Complex.norm_real, Real.norm_of_nonneg (radius g).val.coe_nonneg]
    rfl
  rw [Units.val_div_eq_div_val, norm_div, hr, div_self (norm_ne_zero_iff.mpr (ev g).ne_zero)]

/-- Paper: Theorem 6.3.1.1 (proof), p. 295. The ordinary-unit action on
an archimedean coefficient also includes the scalar of its finite template. -/
private def sLocalSchwartzTor_mellinApprox_archRep
    (ω : PontryaginDual (∀ w : InfinitePlace F, Metric.sphere (0 : w.Completion) 1))
    (η : Hₛ →* Circle) :
    Representation (ULift.{u} ℂ) Hₛ (sLocalSchwartzTor_mellinApprox_archIsotype F ω) := by
  let v := sLocalSchwartzTor_mellinApprox_archEmbedding F S
  let r := (sLocalSchwartzTor_mellinApprox_pullback F ω).comp v
  let T (g : Hₛ) := (η g : ℂ) • r g
  refine
    { toFun := fun g ↦ (T g).restrictScalars (ULift.{u} ℂ)
      map_one' := ?_
      map_mul' := ?_ }
  · have he : T 1 = 1 := by simp [T]
    exact congrArg (LinearMap.restrictScalars (ULift.{u} ℂ)) he
  · intro g g'
    have he : T (g * g') = T g * T g' := by
      simp only [T, map_mul, Circle.coe_mul, smul_mul_assoc, mul_smul_comm,
        smul_smul, mul_comm (η g : ℂ)]
    exact congrArg (LinearMap.restrictScalars (ULift.{u} ℂ)) he

open scoped Classical in
/-- Paper: Theorem 6.3.1.1 (proof), p. 294. In the mixed real and complex
coordinates, log dilation and its inverse have operator norm at most exp ‖t‖. -/
private theorem sLocalSchwartzTor_mellinApprox_archimedean_dilates
    (D : Logₛ → InfiniteAdeleRing F)
    (hD : ∀ t w, InfinitePlace.Completion.extensionEmbedding w (D t w) = (Real.exp (t w) : ℂ)) :
    let V := mixedEmbedding.mixedSpace F
    let M := InfiniteAdeleRing.ringEquiv_mixedSpace F
    ∃ A : Logₛ → V ≃L[ℝ] V, (∀ t x, A t (M x) = M (D (-t) * x)) ∧
      Continuous (fun t ↦ (A t).toContinuousLinearMap) ∧
      ∀ t, ‖(A t).toContinuousLinearMap‖ ≤ Real.exp ‖t‖ ∧
        ‖(A t).symm.toContinuousLinearMap‖ ≤ Real.exp ‖t‖ := by
  intro V M
  let z (t : Logₛ) : V := (fun w ↦ Real.exp (t w.val), fun w ↦ (Real.exp (t w.val) : ℂ))
  have hz (t : Logₛ) : M (D t) = z t := by
    rw [InfiniteAdeleRing.ringEquiv_mixedSpace_apply]
    apply Prod.ext <;> funext w
    · apply Complex.ofReal_injective
      exact (InfinitePlace.Completion.extensionEmbeddingOfIsReal_apply w.property _).trans (hD t w.val)
    · exact hD t w.val
  have hinv (t : Logₛ) : z (-t) * z t = 1 := by
    apply Prod.ext <;> funext w
    · change Real.exp (-t w.val) * Real.exp (t w.val) = 1
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    · change (Real.exp (-t w.val) : ℂ) * (Real.exp (t w.val) : ℂ) = 1
      rw [← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, Complex.ofReal_one]
  let u (t : Logₛ) : Vˣ := ⟨z (-t), z t, hinv t, (mul_comm ..).trans (hinv t)⟩
  let A (t : Logₛ) := mulUnitLinearEquiv (u t)
  have hcont : Continuous z :=
    (continuous_pi fun w ↦ Real.continuous_exp.comp (continuous_apply w.val)).prodMk
      (continuous_pi fun w ↦ Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_apply w.val)))
  have hnorm (t : Logₛ) : ‖z t‖ ≤ Real.exp ‖t‖ := by
    have he (w : InfinitePlace F) : Real.exp (t w) ≤ Real.exp ‖t‖ :=
      Real.exp_le_exp.mpr ((le_abs_self _).trans (norm_le_pi_norm t w))
    change max _ _ ≤ _
    apply max_le <;> apply (pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).mpr <;> intro w
    · exact (Real.norm_of_nonneg (Real.exp_pos _).le).trans_le (he w.val)
    · exact (Complex.norm_real _).trans_le ((Real.norm_of_nonneg (Real.exp_pos _).le).trans_le (he w.val))
  have hmul (t : Logₛ) : ‖ContinuousLinearMap.mul ℝ V (z t)‖ ≤ Real.exp ‖t‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le (fun x ↦
      (norm_mul_le (z t) x).trans (mul_le_mul_of_nonneg_right (hnorm t) (norm_nonneg x)))
  refine ⟨A, fun t x ↦ ?_, (ContinuousLinearMap.mul ℝ V).continuous.comp (hcont.comp continuous_neg),
    fun t ↦ ⟨?_, hmul t⟩⟩
  · change z (-t) * M x = _
    rw [map_mul, hz]
  · exact (hmul (-t)).trans_eq (congrArg Real.exp (norm_neg t))

/-- Paper: Theorem 6.3.1.1 (proof), p. 295. A family of dilates averaged
against uniformly superexponentially decreasing weights lies in a compact
subset of Schwartz space. A polynomially decaying density converts the integral
to one against a finite measure. The reweighted integrands have bounded
Schwartz seminorms, hence their closed convex hull is compact. -/
private theorem sLocalSchwartzTor_mellinApprox_archimedean_averages
    {ι : Type} (D : Logₛ → InfiniteAdeleRing F)
    (hD : ∀ t w, InfinitePlace.Completion.extensionEmbedding w (D t w) = (Real.exp (t w) : ℂ))
    (f : SchwartzBruhat (Multiplicative (InfiniteAdeleRing F))) (q : ι → Logₛ → ℂ)
    (hq : ∀ i, Continuous (q i)) (hdec : ∀ N : ℕ, ∃ C : ℝ, ∀ i t,
      Real.exp (N * ‖t‖) * ‖q i t‖ ≤ C)
    (s : ι → ℝ) (hs : ∀ i, ‖s i‖ ≤ 1) :
    ∃ C : Set (SchwartzBruhat (Multiplicative (InfiniteAdeleRing F))), IsCompact C ∧
      ∀ i, ∃ v ∈ C, ∀ x,
        MeasureTheory.Integrable (fun t ↦ q i t * f (Multiplicative.ofAdd (D (-(s i • t)) * x))) ∧
        v (Multiplicative.ofAdd x) = ∫ t, q i t * f (Multiplicative.ofAdd (D (-(s i • t)) * x)) := by
  classical
  let V := mixedEmbedding.mixedSpace F
  let M := InfiniteAdeleRing.ringEquiv_mixedSpace F
  let : MontelSpace ℂ (SchwartzMap V ℂ) := finiteDimensional_schwartz_montel
  obtain ⟨J, hJ⟩ := archimedeanSchwartzBruhat_equiv (F := F)
  obtain ⟨A, hA, hcA, hn⟩ := sLocalSchwartzTor_mellinApprox_archimedean_dilates F D hD
  let p (k n : ℕ) := SchwartzMap.seminorm ℂ k n (E := V) (F := ℂ)
  let d := Module.finrank ℝ Logₛ + 1
  let W (t : Logₛ) := (1 + ‖t‖) ^ d
  have hW (t : Logₛ) : 0 < W t := pow_pos (by positivity) _
  let density (t : Logₛ) := ENNReal.ofReal (W t)⁻¹
  have hm : Measurable density := by dsimp [density, W]; fun_prop
  have hfq (t : Logₛ) : (density t).toReal = (W t)⁻¹ := ENNReal.toReal_ofReal (inv_nonneg.mpr (hW t).le)
  let μ := MeasureTheory.volume.withDensity density
  have hi : MeasureTheory.Integrable (fun t : Logₛ ↦ (W t)⁻¹) := by
    have h := integrable_one_add_norm (E := Logₛ) (μ := MeasureTheory.volume) (r := (d : ℝ))
      (by dsimp [d]; exact_mod_cast Nat.lt_succ_self _)
    apply h.congr (MeasureTheory.ae_of_all _ fun t ↦ ?_)
    exact (Real.rpow_neg (by positivity : 0 ≤ 1 + ‖t‖) (d : ℝ)).trans
      (congrArg Inv.inv (Real.rpow_natCast _ _))
  let : MeasureTheory.IsFiniteMeasure μ := MeasureTheory.isFiniteMeasure_withDensity <| by
    simpa only [density, ← Real.eNorm_of_nonneg (inv_nonneg.mpr (hW _).le)] using hi.hasFiniteIntegral.ne
  let U (i : ι) (t : Logₛ) := ((W t : ℂ) * q i t) •
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (A (s i • t)) (J.symm f)
  let B := Set.range (fun z : ι × Logₛ ↦ U z.1 z.2)
  have hB : Bornology.IsVonNBounded ℂ B := by
    rw [show B = (fun z : ι × Logₛ ↦ U z.1 z.2) '' univ from (image_univ ..).symm]
    apply ((schwartz_withSeminorms ℂ V ℂ).image_isVonNBounded_iff_seminorm_bounded _).mpr
    rintro ⟨k,n⟩
    obtain ⟨C, hC⟩ := hdec (d + k + n)
    refine ⟨|C| * p k n (J.symm f) + 1, by positivity, ?_⟩
    rintro ⟨i,t⟩ _
    change p k n (U i t) < _
    have ht : ‖s i • t‖ ≤ ‖t‖ := by
      rw [norm_smul]; exact mul_le_of_le_one_left (norm_nonneg _) (hs i)
    have hb := Real.exp_le_exp.mpr ht
    have hw : W t ≤ Real.exp ‖t‖ ^ d := pow_le_pow_left₀ (by positivity)
      (by simpa only [add_comm] using Real.add_one_le_exp ‖t‖) _
    let L := A (s i • t)
    let g := J.symm f
    have hL : ‖L.toContinuousLinearMap‖ ≤ Real.exp ‖t‖ := (hn _).1.trans hb
    have hInv : ‖L.symm.toContinuousLinearMap‖ ≤ Real.exp ‖t‖ := (hn _).2.trans hb
    have hp : p k n (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ L g) ≤
        Real.exp ‖t‖ ^ k * Real.exp ‖t‖ ^ n * p k n g := by
      apply SchwartzMap.seminorm_le_bound _ _ _ _ (by positivity)
      intro x
      have hx : ‖x‖ ≤ Real.exp ‖t‖ * ‖L x‖ := by
        simpa only [ContinuousLinearEquiv.coe_coe, L.symm_apply_apply] using
          (L.symm.toContinuousLinearMap.le_opNorm (L x)).trans (mul_le_mul_of_nonneg_right hInv (norm_nonneg _))
      change ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (g ∘ L.toContinuousLinearMap) x‖ ≤ _
      rw [L.toContinuousLinearMap.iteratedFDeriv_comp_right (g.smooth n) x (by simp)]
      have hd := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
        (iteratedFDeriv ℝ n g (L x)) (fun _ ↦ L.toContinuousLinearMap)
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hd
      calc
        _ ≤ (Real.exp ‖t‖ * ‖L x‖) ^ k * (‖iteratedFDeriv ℝ n g (L x)‖ * Real.exp ‖t‖ ^ n) :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hx _) (hd.trans (by gcongr)) (norm_nonneg _) (by positivity)
        _ = _ * (‖L x‖ ^ k * ‖iteratedFDeriv ℝ n g (L x)‖) := by rw [mul_pow]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (g.le_seminorm ℂ k n _) (by positivity)
    calc
      p k n (U i t) = W t * ‖q i t‖ * p k n (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
          (A (s i • t)) (J.symm f)) := by
        dsimp only [U]
        rw [map_smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hW t).le]
      _ ≤ (Real.exp ‖t‖ ^ d) * ‖q i t‖ *
          ((Real.exp ‖t‖ ^ k) * (Real.exp ‖t‖ ^ n) * p k n (J.symm f)) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_right hw (norm_nonneg _)) hp (apply_nonneg ..) (by positivity)
      _ = (Real.exp ((d + k + n : ℕ) * ‖t‖) * ‖q i t‖) * p k n (J.symm f) := by
        rw [Real.exp_nat_mul, pow_add, pow_add]; ring
      _ ≤ |C| * p k n (J.symm f) := mul_le_mul_of_nonneg_right ((hC i t).trans (le_abs_self _)) (apply_nonneg ..)
      _ < _ := lt_add_one _
  let C := closure (convexHull ℝ (insert 0 B))
  have hcB := MontelSpace.isCompact_of_isClosed_of_isVonNBounded ℂ isClosed_closure hB.closure
  let : CompleteSpace (SchwartzMap V ℂ) := completeSpace_schwartzMap
  have htB : TotallyBounded (insert 0 B) :=
    (hcB.insert 0).totallyBounded.subset (insert_subset_insert subset_closure)
  have hc : IsCompact C := htB.convexHull.closure.isCompact_of_isClosed isClosed_closure
  have h0 : 0 ∈ C := subset_closure (subset_convexHull _ _ (mem_insert _ _))
  have hU (i : ι) (t : Logₛ) : U i t ∈ C := subset_closure <| subset_convexHull _ _ <|
    mem_insert_of_mem _ ⟨(i,t),rfl⟩
  let mass := μ.real univ
  refine ⟨(fun v ↦ J (mass • v)) '' C, hc.image (J.continuous.comp (continuous_const_smul _)), fun i ↦ ?_⟩
  have hUc : Continuous (U i) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    apply hc.tendsto_nhds_of_unique_mapClusterPt (Filter.Eventually.of_forall (hU i))
    intro v _ hv
    apply SchwartzMap.ext
    intro x
    let ev := (BoundedContinuousFunction.evalCLM ℂ x).comp (SchwartzMap.toBoundedContinuousFunctionCLM ℂ V ℂ)
    have hx : Continuous fun a ↦ ev (U i a) := by
      change Continuous fun a ↦ ((W a : ℂ) * q i a) * J.symm f (A (s i • a) x)
      exact ((Complex.continuous_ofReal.comp (by dsimp [W]; fun_prop)).mul (hq i)).mul
        ((J.symm f).continuous.comp ((hcA.comp (continuous_const_smul _)).clm_apply continuous_const))
    exact eq_of_nhds_neBot ((hv.continuousAt_comp ev.continuous.continuousAt).clusterPt.mono hx.continuousAt)
  have hweak : PettisWeaklyIntegrable (.positive μ) (U i) := by
    intro φ
    change MeasureTheory.Integrable (fun t ↦ φ (U i t)) μ
    obtain ⟨c,hc'⟩ := hc.exists_bound_of_continuousOn φ.continuous.continuousOn
    exact (MeasureTheory.integrable_const c).mono' (φ.continuous.comp hUc).aestronglyMeasurable
      (MeasureTheory.ae_of_all _ fun t ↦ hc' _ (hU i t))
  obtain ⟨v, ⟨v₀,hv₀,hev⟩, hv⟩ := exists_hasPettisIntegral_mem_smul_of_isCompact_convex μ hweak
    hc (convex_convexHull ..).closure h0 (MeasureTheory.ae_of_all _ (hU i))
  refine ⟨J v, ⟨v₀,hv₀,congrArg J hev⟩, fun x ↦ ?_⟩
  let ev := (BoundedContinuousFunction.evalCLM ℂ (M x)).comp (SchwartzMap.toBoundedContinuousFunctionCLM ℂ V ℂ)
  have hval (t : Logₛ) : (density t).toReal • ev (U i t) =
      q i t * f (Multiplicative.ofAdd (D (-(s i • t)) * x)) := by
    change (density t).toReal • (((W t : ℂ) * q i t) * J.symm f (A (s i • t) (M x))) = _
    rw [hfq, hA, ← hJ, J.apply_symm_apply, Complex.real_smul, Complex.ofReal_inv]
    field_simp [ne_of_gt (hW t)]
  have hfin : ∀ᵐ t ∂MeasureTheory.volume, density t < ⊤ := MeasureTheory.ae_of_all _ (fun _ ↦ ENNReal.ofReal_lt_top)
  refine ⟨((MeasureTheory.integrable_withDensity_iff_integrable_smul' hm hfin).mp (hweak ev)).congr
    (MeasureTheory.ae_of_all _ hval), ?_⟩
  have he := LinearMap.congr_fun hv.choose_spec ev
  change ev v = ∫ t, ev (U i t) ∂μ at he
  rw [hJ]
  exact he.trans ((integral_withDensity_eq_integral_toReal_smul hm hfin _).trans
    (MeasureTheory.integral_congr_ae (MeasureTheory.ae_of_all _ hval)))

/-- Paper: Theorem 6.3.1.1 (proof), p. 294. Integrating the dilates of a fixed
Schwartz vector against a log profile defines a Schwartz vector on the same
angular character. The exponential bounds on the dilates in each Schwartz
seminorm give this synthesis map for any choice of the vector. -/
private theorem sLocalSchwartzTor_mellinApprox_archimedean_synthesis
    (ω : PontryaginDual (∀ w : InfinitePlace F, Metric.sphere (0 : w.Completion) 1))
    (D : Logₛ → InfiniteAdeleRing F)
    (hD : ∀ t w, InfinitePlace.Completion.extensionEmbedding w (D t w) = (Real.exp (t w) : ℂ))
    (ψ : sLocalSchwartzTor_mellinApprox_archIsotype F ω) :
    ∃ b : sLocalSchwartzTor_logProfiles F →ₗ[ℂ] sLocalSchwartzTor_mellinApprox_archIsotype F ω,
      ∀ h x, (b h).val (Multiplicative.ofAdd x) =
        ∫ t, h.val t * ψ.val (Multiplicative.ofAdd (D (-t) * x)) := by
  let X := sLocalSchwartzTor_mellinApprox_archIsotype F ω
  let Y := sLocalSchwartzTor_logProfiles F
  let kernel (h : Y) (x : InfiniteAdeleRing F) (t : Logₛ) :=
    h.val t * ψ.val (Multiplicative.ofAdd (D (-t) * x))
  have existsIntegral (h : Y) : ∃ v : X, ∀ x, MeasureTheory.Integrable (kernel h x) ∧
      v.val (Multiplicative.ofAdd x) = ∫ t, kernel h x t := by
    have hdec (N : ℕ) : ∃ C : ℝ, ∀ (_ : Unit) t, Real.exp (N * ‖t‖) * ‖h.val t‖ ≤ C := by
      obtain ⟨C, hC⟩ := h.property.2 N 0
      exact ⟨C, fun _ t ↦ by simpa only [norm_iteratedFDeriv_zero] using hC t⟩
    obtain ⟨_, _, ha⟩ := sLocalSchwartzTor_mellinApprox_archimedean_averages F D hD ψ.val
      (fun _ : Unit ↦ h.val) (fun _ ↦ h.property.1.continuous) hdec (fun _ ↦ 1) (by simp)
    obtain ⟨v, _, hv⟩ := ha ()
    simp only [one_smul] at hv
    refine ⟨⟨v, ?_⟩, hv⟩
    intro k x
    rw [(hv _).2, (hv _).2, ← MeasureTheory.integral_const_mul]
    apply MeasureTheory.integral_congr_ae
    filter_upwards with t
    have e : D (-t) * (show InfiniteAdeleRing F from fun w ↦ (k w).val * x w) =
        fun w ↦ (k w).val * (D (-t) * x) w := by
      funext w; exact mul_left_comm _ _ _
    rw [e, ψ.property, mul_left_comm]
  choose B hB using existsIntegral
  refine ⟨{ toFun := B, map_add' := ?_, map_smul' := ?_ }, fun h x ↦ (hB h x).2⟩
  · intro h j
    apply Subtype.ext
    apply Subtype.ext
    funext x
    change (B (h+j)).val (Multiplicative.ofAdd x.toAdd) =
      (B h).val (Multiplicative.ofAdd x.toAdd) + (B j).val (Multiplicative.ofAdd x.toAdd)
    rw [(hB _ _).2, (hB _ _).2, (hB _ _).2, ← MeasureTheory.integral_add (hB h _).1 (hB j _).1]
    exact MeasureTheory.integral_congr_ae (MeasureTheory.ae_of_all _ fun t ↦ add_mul _ _ _)
  · intro c h
    apply Subtype.ext
    apply Subtype.ext
    funext x
    change (B (c • h)).val (Multiplicative.ofAdd x.toAdd) =
      c * (B h).val (Multiplicative.ofAdd x.toAdd)
    rw [(hB _ _).2, (hB _ _).2, ← MeasureTheory.integral_const_mul]
    exact MeasureTheory.integral_congr_ae (MeasureTheory.ae_of_all _ fun t ↦ mul_assoc _ _ _)

/-- Paper: Theorem 6.3.1.1 (proof), p. 295. After scaling by √ε the Gaussian
density has mass one. Completing the square bounds it with every exponential
log weight, uniformly over all logarithmic radii. -/
private theorem sLocalSchwartzTor_mellinApprox_archimedean_gaussian
    (K : Logₛ → ℝ) (hK : ∀ t, K t = ∏ w, Real.exp (-(t w)^2 / 4) / Real.sqrt (4 * Real.pi)) :
    Continuous K ∧ (∀ t, 0 ≤ K t) ∧ MeasureTheory.Integrable K ∧ (∫ t, K t) = 1 ∧
      ∀ N : ℕ, ∃ C : ℝ, ∀ t, Real.exp (N * ‖t‖) * K t ≤ C := by
  let d (x : ℝ) := Real.exp (-(1/4 : ℝ) * x^2) / Real.sqrt (4 * Real.pi)
  have hd (x : ℝ) : 0 ≤ d x := by dsimp [d]; positivity
  have he (t : Logₛ) : K t = ∏ w, d (t w) := by
    rw [hK]
    apply Finset.prod_congr rfl
    intro w _
    dsimp only [d]
    ring_nf
  have hdint : MeasureTheory.Integrable d :=
    (integrable_exp_neg_mul_sq (by norm_num : 0 < (1/4 : ℝ))).div_const _
  have hmass : (∫ x, d x) = 1 := by
    simp only [d, MeasureTheory.integral_div, integral_gaussian]
    rw [show Real.pi / (1 / 4) = 4 * Real.pi by ring, div_self (by positivity)]
  have hci : Continuous K := by rw [funext he]; dsimp only [d]; fun_prop
  refine ⟨hci, fun t ↦ (he t).symm ▸ Finset.prod_nonneg (fun _ _ ↦ hd _), ?_, ?_, ?_⟩
  · rw [funext he]
    exact MeasureTheory.Integrable.fintype_prod (fun _ ↦ hdint)
  · rw [funext he]
    exact (MeasureTheory.integral_fintype_prod_eq_prod (μ := fun _ : InfinitePlace F ↦ MeasureTheory.volume)
      (fun _ ↦ d)).trans (by simp [hmass])
  intro N
  let C := Real.exp ((N : ℝ)^2) / Real.sqrt (4 * Real.pi)
  refine ⟨∏ _ : InfinitePlace F, C, fun t ↦ ?_⟩
  have hn : ‖t‖ ≤ ∑ w, |t w| := (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun w ↦
    Finset.single_le_sum (fun j _ ↦ abs_nonneg (t j)) (Finset.mem_univ w)
  calc
    _ ≤ Real.exp (N * ∑ w, |t w|) * K t := by
      rw [he]; gcongr
    _ = ∏ w, Real.exp (N * |t w|) * d (t w) := by
      rw [Finset.mul_sum, Real.exp_sum, he, Finset.prod_mul_distrib]
    _ ≤ _ := Finset.prod_le_prod₀ (fun w _ ↦ mul_nonneg (Real.exp_pos _).le (hd _)) fun w _ ↦ by
      dsimp only [C, d]
      rw [← mul_div_assoc, ← Real.exp_add]
      apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
      apply Real.exp_le_exp.mpr
      nlinarith [sq_nonneg (|t w| / 2 - N), sq_abs (t w)]

/-- Paper: Theorem 6.3.1.1 (proof), p. 295. The product Gaussian averages
of the dilates define linear operators converging to the identity in the
Schwartz topology. Here the variance at every place is twice ε. -/
private theorem sLocalSchwartzTor_mellinApprox_archimedean_heat
    (ω : PontryaginDual (∀ w : InfinitePlace F, Metric.sphere (0 : w.Completion) 1))
    (D : Logₛ → InfiniteAdeleRing F)
    (hD : ∀ t w, InfinitePlace.Completion.extensionEmbedding w (D t w) = (Real.exp (t w) : ℂ))
    (K : Logₛ → ℝ)
    (hK : ∀ t, K t = ∏ w, Real.exp (-(t w)^2 / 4) / Real.sqrt (4 * Real.pi)) :
    let X := sLocalSchwartzTor_mellinApprox_archIsotype F ω
    ∃ H : ℕ → Module.End ℂ X,
      (∀ m f x, (H m f).val (Multiplicative.ofAdd x) =
        ∫ t, (K t : ℂ) * f.val (Multiplicative.ofAdd (D (-(Real.sqrt (1 / (m + 1 : ℝ)) • t)) * x))) ∧
      ∀ f, Filter.Tendsto (fun m ↦ H m f) Filter.atTop (nhds f) := by
  classical
  let X := sLocalSchwartzTor_mellinApprox_archIsotype F ω
  let s (m : ℕ) := Real.sqrt (1 / ((m : ℝ) + 1))
  have hs (m : ℕ) : ‖s m‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    apply Real.sqrt_le_one.mpr
    exact (div_le_one (by positivity : 0 < (m : ℝ) + 1)).mpr (le_add_of_nonneg_left (Nat.cast_nonneg m))
  have hs0 : Filter.Tendsto s Filter.atTop (nhds 0) := by
    simpa only [s, Function.comp_def, Real.sqrt_zero] using Real.continuous_sqrt.continuousAt.tendsto.comp
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  obtain ⟨hcK, hpK, hiK, hmass, hdec⟩ := sLocalSchwartzTor_mellinApprox_archimedean_gaussian F K hK
  have decay (N : ℕ) : ∃ C : ℝ, ∀ (_ : ℕ) t, Real.exp (N * ‖t‖) * ‖(K t : ℂ)‖ ≤ C := by
    obtain ⟨C, hC⟩ := hdec N
    exact ⟨C, fun _ t ↦ by simpa only [Complex.norm_real, Real.norm_of_nonneg (hpK t)] using hC t⟩
  let kernel (f : X) (m : ℕ) (x : InfiniteAdeleRing F) (t : Logₛ) :=
    (K t : ℂ) * f.val (Multiplicative.ofAdd (D (-(s m • t)) * x))
  have hcD : Continuous D := continuous_pi fun w ↦
    (InfinitePlace.Completion.isometry_extensionEmbedding w).isEmbedding.continuous_iff.mpr <|
      (Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_apply w))).congr
        (fun t ↦ (hD t w).symm)
  have hzero : D 0 = 1 := by
    funext w
    apply (InfinitePlace.Completion.extensionEmbedding w).injective
    change InfinitePlace.Completion.extensionEmbedding w (D 0 w) = InfinitePlace.Completion.extensionEmbedding w 1
    rw [hD, Pi.zero_apply, Real.exp_zero, Complex.ofReal_one, map_one]
  obtain ⟨J, hJ⟩ := archimedeanSchwartzBruhat_equiv (F := F)
  let M := InfiniteAdeleRing.ringEquiv_mixedSpace F
  have hcEval (x : InfiniteAdeleRing F) :
      Continuous (fun v : SchwartzBruhat (Multiplicative (InfiniteAdeleRing F)) ↦ v (Multiplicative.ofAdd x)) := by
    let ev := (BoundedContinuousFunction.evalCLM ℂ (M x)).comp (SchwartzMap.toBoundedContinuousFunctionCLM ℂ _ ℂ)
    exact (ev.continuous.comp J.symm.continuous).congr fun v ↦
      (hJ (J.symm v) x).symm.trans (congrArg (fun u ↦ u (Multiplicative.ofAdd x)) (J.apply_symm_apply v))
  have avg (f : X) : ∃ Q : ℕ → X,
      (∀ m x, MeasureTheory.Integrable (kernel f m x) ∧
        (Q m).val (Multiplicative.ofAdd x) = ∫ t, kernel f m x t) ∧
      Filter.Tendsto Q Filter.atTop (nhds f) := by
    obtain ⟨C, hc, hv⟩ := sLocalSchwartzTor_mellinApprox_archimedean_averages F D hD f.val
      (fun _ : ℕ ↦ fun t ↦ (K t : ℂ)) (fun _ ↦ Complex.continuous_ofReal.comp hcK) decay s hs
    choose v hvC hv using hv
    have hX (m : ℕ) : v m ∈ X := by
      intro k x
      rw [(hv _ _).2, (hv _ _).2, ← MeasureTheory.integral_const_mul]
      apply MeasureTheory.integral_congr_ae
      filter_upwards with t
      have e : D (-(s m • t)) * (show InfiniteAdeleRing F from fun w ↦ (k w).val * x w) =
          fun w ↦ (k w).val * (D (-(s m • t)) * x) w := by
        funext w; exact mul_left_comm _ _ _
      rw [e, f.property, mul_left_comm]
    refine ⟨fun m ↦ ⟨v m, hX m⟩, hv, tendsto_subtype_rng.mpr ?_⟩
    apply hc.tendsto_nhds_of_unique_mapClusterPt (Filter.Eventually.of_forall hvC)
    intro y _ hy
    apply Subtype.ext
    funext x
    have hyx := (hy.continuousAt_comp (hcEval x.toAdd).continuousAt).clusterPt
    apply eq_of_nhds_neBot (hyx.mono ?_)
    change Filter.Tendsto (fun m ↦ v m x) Filter.atTop (nhds (f.val x))
    let B := SchwartzMap.toBoundedContinuousFunctionCLM ℂ _ ℂ (J.symm f.val)
    have hb (u : InfiniteAdeleRing F) : ‖f.val (Multiplicative.ofAdd u)‖ ≤ ‖B‖ := by
      rw [← J.apply_symm_apply f.val, hJ]
      exact B.norm_coe_le_norm (M u)
    have hp (t : Logₛ) : Filter.Tendsto (fun m ↦ kernel f m x.toAdd t) Filter.atTop
        (nhds ((K t : ℂ) * f.val x)) := by
      have ht : Filter.Tendsto (fun m ↦ D (-(s m • t))) Filter.atTop (nhds 1) := by
        simpa only [Function.comp_def, zero_smul, neg_zero, hzero] using
          (hcD.tendsto _).comp ((hs0.smul_const t).neg)
      have hm := (schwartzBruhat_continuous f.val).continuousAt.tendsto.comp
        ((continuous_ofAdd.tendsto _).comp (ht.mul_const x.toAdd))
      simpa only [kernel, Function.comp_def, one_mul] using! hm.const_mul (K t : ℂ)
    have hlim := MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun t ↦ K t * ‖B‖) (fun m ↦ (hv m x.toAdd).1.aestronglyMeasurable) (hiK.mul_const _) (fun m ↦
        MeasureTheory.ae_of_all _ fun t ↦ by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hpK t)]
          exact mul_le_mul_of_nonneg_left (hb _) (hpK t)) (MeasureTheory.ae_of_all _ hp)
    have hmass' : (∫ t, (K t : ℂ) * f.val x) = f.val x := by
      rw [MeasureTheory.integral_mul_const, integral_complex_ofReal, hmass, Complex.ofReal_one, one_mul]
    simpa only [← (hv _ _).2, hmass'] using! hlim
  choose Q hQ hlim using avg
  let H (m : ℕ) : Module.End ℂ X :=
    { toFun := fun f ↦ Q f m
      map_add' := fun f g ↦ by
        apply Subtype.ext
        apply Subtype.ext
        funext x
        change (Q (f+g) m).val (Multiplicative.ofAdd x.toAdd) =
          (Q f m).val (Multiplicative.ofAdd x.toAdd) + (Q g m).val (Multiplicative.ofAdd x.toAdd)
        rw [(hQ _ _ _).2, (hQ _ _ _).2, (hQ _ _ _).2, ← MeasureTheory.integral_add (hQ f _ _).1 (hQ g _ _).1]
        exact MeasureTheory.integral_congr_ae (MeasureTheory.ae_of_all _ fun t ↦ mul_add _ _ _)
      map_smul' := fun c f ↦ by
        apply Subtype.ext
        apply Subtype.ext
        funext x
        change (Q (c • f) m).val (Multiplicative.ofAdd x.toAdd) =
          c * (Q f m).val (Multiplicative.ofAdd x.toAdd)
        rw [(hQ _ _ _).2, (hQ _ _ _).2, ← MeasureTheory.integral_const_mul]
        exact MeasureTheory.integral_congr_ae (MeasureTheory.ae_of_all _ fun t ↦ mul_left_comm _ _ _) }
  exact ⟨H, fun m f x ↦ (hQ f m x).2, hlim⟩

/-- Paper: Theorem 6.3.1.1 (proof), p. 294. In the complex embedding a local
angular character is an integer power. At a real place the exponent is 0 or 1. -/
private theorem sLocalSchwartzTor_mellinApprox_archimedean_profileBounds_localWeight
    (w : InfinitePlace F) (χ : PontryaginDual (Metric.sphere (0 : w.Completion) 1)) :
    ∃ m : ℤ, (w.IsReal → m = 0 ∨ m = 1) ∧ ∀ k,
      (χ k : ℂ) = (InfinitePlace.Completion.extensionEmbedding w k.val) ^ m := by
  classical
  let E := InfinitePlace.Completion.extensionEmbedding w
  have hn (k : Metric.sphere (0 : w.Completion) 1) : ‖E k.val‖ = 1 :=
    ((InfinitePlace.Completion.isometry_extensionEmbedding w).norm_map_of_map_zero
      (map_zero _) k.val).trans (mem_sphere_zero_iff_norm.mp k.property)
  by_cases hw : w.IsReal
  · let a : Metric.sphere (0 : w.Completion) 1 := ⟨-1, mem_sphere_zero_iff_norm.mpr (by simp)⟩
    have ha : a ^ 2 = 1 := Subtype.ext (show (-1 : w.Completion) ^ 2 = 1 by norm_num)
    have hc : (χ a : ℂ) ^ 2 = 1 := by
      rw [← Circle.coe_pow, ← map_pow, ha, map_one, Circle.coe_one]
    have hk (k : Metric.sphere (0 : w.Completion) 1) : k = 1 ∨ k = a := by
      let e := InfinitePlace.Completion.ringEquivRealOfIsReal hw
      have he : ((e k.val : ℝ) : ℂ) = E k.val :=
        InfinitePlace.Completion.extensionEmbeddingOfIsReal_apply hw _
      have habs : |e k.val| = 1 := by
        rw [← Real.norm_eq_abs, ← Complex.norm_real, he, hn]
      rcases eq_or_eq_neg_of_abs_eq habs with h | h
      · exact Or.inl (Subtype.ext (e.injective (h.trans (map_one e).symm)))
      · exact Or.inr (Subtype.ext (e.injective (h.trans (by simp [a]))))
    rcases sq_eq_one_iff.mp hc with hc | hc
    · exact ⟨0, fun _ ↦ Or.inl rfl, fun k ↦ by
        rcases hk k with rfl | rfl <;> simp [hc]⟩
    · refine ⟨1, fun _ ↦ Or.inr rfl, fun k ↦ ?_⟩
      rcases hk k with rfl | rfl
      · simp
      · simpa [a] using hc
  · have hw' := InfinitePlace.not_isReal_iff_isComplex.mp hw
    let e := InfinitePlace.Completion.ringEquivComplexOfIsComplex hw'
    let j : Circle →ₜ* Metric.sphere (0 : w.Completion) 1 :=
      { toFun := fun z ↦ ⟨e.symm z.val, mem_sphere_zero_iff_norm.mpr (by
          rw [← (InfinitePlace.Completion.isometry_extensionEmbedding w).norm_map_of_map_zero
            (map_zero _), ← InfinitePlace.Completion.ringEquivComplexOfIsComplex_apply hw',
            e.apply_symm_apply, Circle.norm_coe])⟩
        map_one' := Subtype.ext (map_one e.symm)
        map_mul' := fun z u ↦ Subtype.ext (map_mul e.symm z.val u.val)
        continuous_toFun := ((InfinitePlace.Completion.isometryEquivComplexOfIsComplex
          hw').symm.continuous.comp continuous_subtype_val).subtype_mk _ }
    let coe : Circle →ₜ* ℂ := ⟨Circle.coeHom, continuous_subtype_val⟩
    obtain ⟨m, hm⟩ := (existsUnique_circleCharacter_zpow (coe.comp (χ.comp j))).exists
    refine ⟨m, fun h ↦ (hw h).elim, fun k ↦ ?_⟩
    let z : Circle := ⟨E k.val, mem_sphere_zero_iff_norm.mpr (hn k)⟩
    have hj : j z = k := Subtype.ext (e.symm_apply_apply k.val)
    exact (congrArg (fun b ↦ (χ b : ℂ)) hj.symm).trans (hm z)

/-- Paper: Theorem 6.3.1.1 (proof), p. 295. Factor the joint angular character
into its signed local weights, with the parity representatives at real places. -/
private theorem sLocalSchwartzTor_mellinApprox_archimedean_profileBounds_weights
    (ω : PontryaginDual (∀ w : InfinitePlace F, Metric.sphere (0 : w.Completion) 1)) :
    ∃ m : InfinitePlace F → ℤ, (∀ w, w.IsReal → m w = 0 ∨ m w = 1) ∧
      ∀ k, (ω k : ℂ) = ∏ w, (InfinitePlace.Completion.extensionEmbedding w (k w).val) ^ m w := by
  classical
  let G (w : InfinitePlace F) : Type u := Metric.sphere (0 : w.Completion) 1
  let j (w : InfinitePlace F) : G w →ₜ* (∀ v, G v) :=
    ⟨MonoidHom.mulSingle G w, continuous_mulSingle (A := G) w⟩
  let coe : Circle →ₜ* ℂ := ⟨Circle.coeHom, continuous_subtype_val⟩
  choose m hp hm using fun w ↦
    sLocalSchwartzTor_mellinApprox_archimedean_profileBounds_localWeight F w (ω.comp (j w))
  refine ⟨m, hp, fun k ↦ ?_⟩
  calc
    (ω k : ℂ) = (coe.comp ω) (∏ w, Pi.mulSingle w (k w)) := by
      rw [Finset.univ_prod_mulSingle]; rfl
    _ = _ := (map_prod _ _ _).trans (Finset.prod_congr rfl fun w _ ↦ hm w (k w))

/-- Paper: Theorem 6.3.1.1 (proof), p. 294. The signed angular monomial
times the Euclidean Gaussian is a local Schwartz–Bruhat function. -/
private theorem sLocalSchwartzTor_mellinApprox_archimedean_profileBounds_localGaussian
    (w : InfinitePlace F) (m : ℤ) :
    let E := InfinitePlace.Completion.extensionEmbedding w
    ∃ g : SchwartzBruhat (Multiplicative w.Completion), ∀ x : w.Completion,
      g (Multiplicative.ofAdd x) =
        (if 0 ≤ m then E x else star (E x)) ^ m.natAbs * (Real.exp (-‖E x‖ ^ 2) : ℂ) := by
  intro E
  have gaussian {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] :
      ∃ g : SchwartzMap V ℂ, ∀ x, g x = (Real.exp (-‖x‖ ^ 2) : ℂ) := by
    let p (x : V) := -(‖x‖ ^ 2)
    have hp : p.HasTemperateGrowth := (Function.hasTemperateGrowth_norm_sq V).neg
    let g : SchwartzMap V ℝ :=
      { toFun := Real.exp ∘ p
        smooth' := Real.contDiff_exp.comp hp.1
        decay' := by
          intro k n
          obtain ⟨j, C, hC, hbound⟩ := hp.norm_iteratedFDeriv_le_uniform n
          let d := k + j * n
          refine ⟨(n.factorial * (C + 1) ^ n) * (d.factorial * Real.exp 2), fun x ↦ ?_⟩
          let X := 1 + ‖x‖
          have hX : 1 ≤ X := le_add_of_nonneg_right (norm_nonneg _)
          have hB : 1 ≤ (C + 1) * X ^ j :=
            one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ hX)
          have h := norm_iteratedFDeriv_comp_le (𝕜 := ℝ) (n := n) (N := (⊤ : ℕ∞))
            Real.contDiff_exp hp.1 (by simp) x (C := Real.exp (p x)) (D := (C + 1) * X ^ j)
            (fun i _ ↦ by rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate,
                              Real.iter_deriv_exp, Real.norm_of_nonneg (Real.exp_pos _).le])
            (fun i hi hin ↦ (hbound i hin x).trans ((by gcongr; linarith :
              C * X ^ j ≤ (C + 1) * X ^ j).trans (le_self_pow₀ hB (by omega))))
          have hd := (div_le_iff₀ (by positivity : 0 < (d.factorial : ℝ))).mp
            (Real.pow_div_factorial_le_exp X (by linarith) d)
          calc
            _ ≤ X ^ k * (n.factorial * Real.exp (p x) * ((C + 1) * X ^ j) ^ n) := by
              gcongr; dsimp [X]; linarith
            _ = (n.factorial * (C + 1) ^ n) * (X ^ d * Real.exp (p x)) := by
              rw [mul_pow, pow_add, pow_mul]; ring
            _ ≤ (n.factorial * (C + 1) ^ n) * ((Real.exp X * d.factorial) * Real.exp (p x)) := by
              gcongr
            _ ≤ _ := by
              rw [mul_right_comm (Real.exp X), ← Real.exp_add, mul_comm _ (d.factorial : ℝ)]
              gcongr
              dsimp [X, p]; nlinarith [sq_nonneg (‖x‖ - 1)] }
    exact ⟨g.postcompCLM Complex.ofRealCLM, fun x ↦ rfl⟩
  by_cases hw : w.IsReal
  · obtain ⟨Φ, _, hΦ⟩ := realSchwartzBruhat_surjective w hw
    obtain ⟨b, hb⟩ := gaussian (V := ℝ)
    let p (r : ℝ) := (r : ℂ) ^ m.natAbs
    have hp : p.HasTemperateGrowth := Complex.ofRealCLM.hasTemperateGrowth.pow _
    let g := SchwartzMap.smulLeftCLM ℂ p b
    refine ⟨Φ g, fun x ↦ ?_⟩
    let r := InfinitePlace.Completion.ringEquivRealOfIsReal hw x
    have hr : (r : ℂ) = E x := InfinitePlace.Completion.extensionEmbeddingOfIsReal_apply hw x
    rw [hΦ, ← hr]
    simp only [g, SchwartzMap.smulLeftCLM_apply_apply hp, hb, smul_eq_mul, p,
      Complex.star_def, Complex.conj_ofReal, ite_self, Complex.norm_real, r]
  · have hc := InfinitePlace.not_isReal_iff_isComplex.mp hw
    obtain ⟨Φ, _, hΦ⟩ := complexSchwartzBruhat_surjective w hc
    let p (z : ℂ) := (if 0 ≤ m then z else star z) ^ m.natAbs
    have hp : p.HasTemperateGrowth := by
      by_cases hm : 0 ≤ m
      · simp only [p, ite_eq_left hm]; fun_prop
      · simp only [p, ite_eq_right hm]
        exact Complex.conjCLE.hasTemperateGrowth.pow _
    obtain ⟨b, hb⟩ := gaussian (V := ℂ)
    let g := SchwartzMap.smulLeftCLM ℂ p b
    refine ⟨Φ g, fun x ↦ ?_⟩
    rw [hΦ]
    simp only [g, SchwartzMap.smulLeftCLM_apply_apply hp, hb, smul_eq_mul]
    rfl

/-- Paper: Theorem 6.3.1.1 (proof), p. 294. The product of the local monomial
Gaussians transforms by the given angular character. On positive radii the
monomial at each place has degree the absolute value of its signed weight. -/
private theorem sLocalSchwartzTor_mellinApprox_archimedean_profileBounds_template
    (ω : PontryaginDual (∀ w : InfinitePlace F, Metric.sphere (0 : w.Completion) 1))
    (m : InfinitePlace F → ℤ)
    (hm : ∀ k, (ω k : ℂ) = ∏ w, (InfinitePlace.Completion.extensionEmbedding w (k w).val) ^ m w)
    (D : Logₛ → InfiniteAdeleRing F)
    (hD : ∀ t w, InfinitePlace.Completion.extensionEmbedding w (D t w) = (Real.exp (t w) : ℂ)) :
    ∃ ψ : sLocalSchwartzTor_mellinApprox_archIsotype F ω, ∀ t,
      ψ.val (Multiplicative.ofAdd (D t)) =
        ∏ w, ((Real.exp (t w) ^ (m w).natAbs * Real.exp (-(Real.exp (t w))^2) : ℝ) : ℂ) := by
  classical
  let E := InfinitePlace.Completion.extensionEmbedding (K := F)
  choose g hg using fun w ↦ sLocalSchwartzTor_mellinApprox_archimedean_profileBounds_localGaussian F w (m w)
  let G (w : InfinitePlace F) := Multiplicative w.Completion
  let (w : InfinitePlace F) : SecondCountableTopology (G w) :=
    (InfinitePlace.Completion.isometry_extensionEmbedding w).isEmbedding.secondCountableTopology
  obtain ⟨q, hq⟩ := schwartzBruhat_pi_test G g
  let e : Multiplicative (InfiniteAdeleRing F) ≃ₜ* ((w : InfinitePlace F) → G w) :=
    { toFun := fun x w ↦ Multiplicative.ofAdd (x.toAdd w)
      invFun := fun x ↦ Multiplicative.ofAdd (fun w ↦ (x w).toAdd)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      continuous_toFun := continuous_id
      continuous_invFun := continuous_id }
  let : T2Space (Multiplicative (InfiniteAdeleRing F)) := e.toHomeomorph.isEmbedding.t2Space
  let : LocallyCompactSpace (Multiplicative (InfiniteAdeleRing F)) := InfiniteAdeleRing.locallyCompactSpace F
  let ψ : SchwartzBruhat (Multiplicative (InfiniteAdeleRing F)) :=
    ⟨q.val ∘ e, schwartzBruhat_mem_comp_equiv e q.property⟩
  have hψ (x : InfiniteAdeleRing F) : ψ (Multiplicative.ofAdd x) =
      ∏ w, g w (Multiplicative.ofAdd (x w)) := hq _
  have hrot (z : Circle) (v : ℂ) (a : ℤ) :
      (if 0 ≤ a then z.val * v else star (z.val * v)) ^ a.natAbs =
        z.val ^ a * (if 0 ≤ a then v else star v) ^ a.natAbs := by
    cases a with
    | ofNat n => simp [mul_pow]
    | negSucc n =>
      simp only [Int.negSucc_not_nonneg, ite_false, Int.natAbs_negSucc, star_mul,
        mul_pow, zpow_negSucc, ← inv_pow]
      rw [Complex.star_def, ← Circle.coe_inv_eq_conj, Circle.coe_inv, mul_comm]
  refine ⟨⟨ψ, ?_⟩, fun t ↦ ?_⟩
  · intro k x
    rw [hψ, hψ, hm, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro w _
    have hn : ‖E w (k w).val‖ = 1 :=
      ((InfinitePlace.Completion.isometry_extensionEmbedding w).norm_map_of_map_zero
        (map_zero _) _).trans (mem_sphere_zero_iff_norm.mp (k w).property)
    let z : Circle := ⟨E w (k w).val, mem_sphere_zero_iff_norm.mpr hn⟩
    rw [hg, hg, map_mul, norm_mul, hn, one_mul, hrot z, mul_assoc]
  · rw [hψ]
    apply Finset.prod_congr rfl
    intro w _
    rw [hg, hD]
    simp only [Complex.star_def, Complex.conj_ofReal, ite_self, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, Complex.ofReal_mul, Complex.ofReal_pow]

/-- Paper: Theorem 6.3.1.1 (proof), p. 295. For an integrable product
contour, Fubini reduces changing its real abscissas to changing one abscissa
with the other variables fixed. -/
private theorem sLocalSchwartzTor_mellinApprox_archimedean_profileBounds_shift
    [DecidableEq (InfinitePlace F)] (G : (InfinitePlace F → ℂ) → ℂ)
    (hint : ∀ c : Logₛ, MeasureTheory.Integrable (fun y : Logₛ ↦ G (fun w ↦ c w + y w * Complex.I)))
    (hslice : ∀ (i : InfinitePlace F) (z : InfinitePlace F → ℂ) (a b : ℝ),
      (∫ r : ℝ, G (Function.update z i (a + r * Complex.I))) =
       ∫ r : ℝ, G (Function.update z i (b + r * Complex.I))) (c d : Logₛ) :
    (∫ y : Logₛ, G (fun w ↦ c w + y w * Complex.I)) =
     ∫ y : Logₛ, G (fun w ↦ d w + y w * Complex.I) := by
  let line (a y : Logₛ) (w : InfinitePlace F) : ℂ := a w + y w * Complex.I
  let J (a : Logₛ) := ∫ y : Logₛ, G (line a y)
  have step (a : Logₛ) (i : InfinitePlace F) : J a = J (Function.update a i (d i)) := by
    let P := {w : InfinitePlace F // w = i}
    let Q := {w : InfinitePlace F // w ≠ i}
    let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : InfinitePlace F ↦ ℝ) (· = i)
    let : Fintype P := Subtype.fintype (· = i)
    let : Unique P := ⟨⟨⟨i, rfl⟩⟩, fun w ↦ Subtype.ext w.property⟩
    let v := MeasurableEquiv.funUnique P ℝ
    have he := MeasureTheory.volume_preserving_piEquivPiSubtypeProd
      (fun _ : InfinitePlace F ↦ ℝ) (· = i)
    have hv : MeasureTheory.MeasurePreserving v MeasureTheory.volume MeasureTheory.volume := by
      convert! MeasureTheory.volume_preserving_funUnique P ℝ using 4
    have split (b : Logₛ) : J b =
        ∫ q : Q → ℝ, ∫ r : ℝ, G (line b (e.symm (v.symm r, q))) := by
      rw [show J b = ∫ p, G (line b (e.symm p)) from (he.symm.integral_comp' (fun y ↦ G (line b y))).symm]
      trans ∫ q : Q → ℝ, ∫ p : P → ℝ, G (line b (e.symm (p, q)))
      · apply MeasureTheory.integral_prod_symm
        exact he.symm.integrable_comp_of_integrable (hint b)
      apply MeasureTheory.integral_congr_ae
      filter_upwards with q
      exact (hv.symm.integral_comp' (fun p ↦ G (line b (e.symm (p, q))))).symm
    rw [split, split]
    apply MeasureTheory.integral_congr_ae
    filter_upwards with q
    let z := line a (e.symm (v.symm 0, q))
    have hz (b r : ℝ) : line (Function.update a i b) (e.symm (v.symm r, q)) =
        Function.update z i (b + r * Complex.I) := by
      funext w
      by_cases hw : w = i
      · subst w
        simp [line, e, v, MeasurableEquiv.piEquivPiSubtypeProd, MeasurableEquiv.funUnique,
          Equiv.piEquivPiSubtypeProd]
      · simp [line, e, v, z, hw, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd]
    have h₁ (r : ℝ) := hz (a i) r
    simp only [Function.update_eq_self] at h₁
    simp_rw [h₁, hz]
    exact hslice i z _ _
  have hpartial (I : Finset (InfinitePlace F)) : J c = J (I.piecewise d c) := by
    induction I using Finset.induction_on with
    | empty => simp
    | insert i I hi ih =>
      rw [Finset.piecewise_insert]
      exact ih.trans (step _ i)
  simpa [J, line] using hpartial Finset.univ

/-- Paper: Theorem 6.3.1.1 (proof), p. 294. On a fixed line the oscillatory
integral has bounded derivatives of every order, by the absolute moments of
the density in the imaginary coordinates. -/
private theorem sLocalSchwartzTor_mellinApprox_archimedean_profileBounds_fourier
    (g : Logₛ → ℂ) (hg : Continuous g)
    (hm : ∀ n : ℕ, MeasureTheory.Integrable (fun y ↦ ‖y‖ ^ n * ‖g y‖)) :
    let Q (t : Logₛ) := ∫ y : Logₛ, Complex.exp (-(∑ w, y w * t w : ℝ) * Complex.I) * g y
    ContDiff ℝ (⊤ : ℕ∞) Q ∧ ∀ n : ℕ, ∃ C : ℝ, ∀ t, ‖iteratedFDeriv ℝ n Q t‖ ≤ C := by
  intro Q
  let P (w : InfinitePlace F) : Logₛ →L[ℝ] ℝ := ContinuousLinearMap.proj w
  let L : Logₛ →L[ℝ] Logₛ →L[ℝ] ℝ := (2 * Real.pi)⁻¹ • ∑ w, (P w).smulRight (P w)
  have hL (y t : Logₛ) : 2 * Real.pi * (L y t) = ∑ w, y w * t w := by
    simp only [L, smul_apply, sum_apply,
      ContinuousLinearMap.smulRight_apply, smul_eq_mul, P, ContinuousLinearMap.proj_apply]
    field_simp
  have hQ : Q = VectorFourier.fourierIntegral Real.fourierChar MeasureTheory.volume
      L.toLinearMap₁₂ g := by
    funext t
    apply MeasureTheory.integral_congr_ae
    filter_upwards with y
    simp only [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, mul_neg,
      Complex.ofReal_neg]
    rw [← hL y t]
    rfl
  rw [hQ]
  have hs := VectorFourier.hasFTaylorSeriesUpTo_fourierIntegral' L (N := ⊤)
    (fun n _ ↦ hm n) hg.aestronglyMeasurable
  refine ⟨hs.contDiff, fun n ↦ ⟨∫ y, ‖VectorFourier.fourierPowSMulRight L g y n‖, fun t ↦ ?_⟩⟩
  rw [← hs.eq_iteratedFDeriv (mod_cast le_top) t]
  exact VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _

/-- Paper: Theorem 6.3.1.1 (proof), p. 294. Choose the real abscissas
according to the signs of the logarithmic radii. The finitely many choices
give one exponentially weighted bound for each full derivative. -/
private theorem sLocalSchwartzTor_mellinApprox_archimedean_profileBounds_orthants
    (h : Logₛ → ℂ)
    (hline : ∀ c : Logₛ, ∃ Q : Logₛ → ℂ, ContDiff ℝ (⊤ : ℕ∞) Q ∧
      (∀ n : ℕ, ∃ C : ℝ, ∀ t, ‖iteratedFDeriv ℝ n Q t‖ ≤ C) ∧
      ∀ t, h t = (Real.exp (-(∑ w, c w * t w)) : ℂ) * Q t) :
    h ∈ sLocalSchwartzTor_logProfiles F := by
  classical
  obtain ⟨Q₀, hQ₀, _, hh₀⟩ := hline 0
  have he : h = Q₀ := funext (fun t ↦ by simpa only [Pi.zero_apply, zero_mul,
    Finset.sum_const_zero, neg_zero, Real.exp_zero, Complex.ofReal_one, one_mul] using hh₀ t)
  refine ⟨he ▸ hQ₀, fun N n ↦ ?_⟩
  let c (b : InfinitePlace F → Bool) (w : InfinitePlace F) : ℝ := if b w then N else -(N : ℝ)
  have bound (b : InfinitePlace F → Bool) : ∃ C : ℝ, ∀ x : Logₛ,
      Real.exp (∑ w, c b w * x w) * ‖iteratedFDeriv ℝ n h x‖ ≤ C := by
    obtain ⟨Q, hs, hbound, hQ⟩ := hline (c b)
    choose B hB using hbound
    let E (v : Logₛ) : ℂ := Real.exp (-(∑ w, c b w * v w))
    have hE : ContDiff ℝ (⊤ : ℕ∞) E := Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp (by fun_prop))
    refine ⟨∑ i ∈ Finset.range (n+1), n.choose i * ‖iteratedFDeriv ℝ i E 0‖ * B (n-i), fun x ↦ ?_⟩
    let q (v : Logₛ) := Q (x + v)
    have hq : ContDiff ℝ (⊤ : ℕ∞) q := hs.comp (contDiff_const.add contDiff_id)
    have eqn : (fun v ↦ h (x + v)) = E x • (fun v ↦ E v * q v) := by
      funext v
      simp only [hQ, E, Pi.add_apply, mul_add, Finset.sum_add_distrib, neg_add,
        Real.exp_add, Complex.ofReal_mul, Pi.smul_apply, smul_eq_mul, q, mul_assoc]
    have hn := norm_iteratedFDeriv_mul_le hE hq 0 (n := n) (mod_cast le_top)
    rw [← add_zero x, ← iteratedFDeriv_comp_add_left n x 0, eqn,
      iteratedFDeriv_const_smul_apply ((hE.mul hq).of_le (mod_cast le_top)).contDiffAt,
      norm_smul, show ‖E x‖ = Real.exp (-(∑ w, c b w * x w)) from
        (Complex.norm_real _).trans (Real.norm_of_nonneg (Real.exp_pos _).le),
      ← mul_assoc, ← Real.exp_add, add_zero x, add_neg_cancel, Real.exp_zero, one_mul]
    apply hn.trans (Finset.sum_le_sum fun i _ ↦ ?_)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa only [q, iteratedFDeriv_comp_add_left, add_zero] using hB (n-i) x
  choose C hC using bound
  refine ⟨∑ b, |C b|, fun x ↦ ?_⟩
  let b (w : InfinitePlace F) := decide (0 ≤ x w)
  have hc (w) : c b w * x w = N * |x w| := by
    by_cases hw : 0 ≤ x w
    · simp [c, b, hw, abs_of_nonneg hw]
    · simp [c, b, hw, abs_of_neg (lt_of_not_ge hw)]
  have hx : ‖x‖ ≤ ∑ w, |x w| := (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun w ↦
    Finset.single_le_sum (fun i _ ↦ abs_nonneg (x i)) (Finset.mem_univ w)
  calc
    _ ≤ Real.exp (∑ w, c b w * x w) * ‖iteratedFDeriv ℝ n h x‖ := by
      simp_rw [hc, ← Finset.mul_sum]; gcongr
    _ ≤ C b := hC b x
    _ ≤ _ := (le_abs_self _).trans (Finset.single_le_sum (fun i _ ↦ abs_nonneg (C i)) (Finset.mem_univ b))

/-- Paper: Theorem 6.3.1.1 (proof), p. 294. Invert the continued multiplier
on the lines of real part one. One-variable Mellin inversion shifts each
coordinate, and the finite moments on the new lines bound the derivatives. -/
private theorem sLocalSchwartzTor_mellinApprox_archimedean_profileBounds_inverse
    [DecidableEq (InfinitePlace F)] (H : (InfinitePlace F → ℂ) → ℂ) (hH : Continuous H)
    (hs : ∀ (w : InfinitePlace F) (z : InfinitePlace F → ℂ),
      SchwartzOnVerticalStrips (fun s ↦ H (Function.update z w s)))
    (hm : ∀ (c : Logₛ) (n : ℕ), MeasureTheory.Integrable (fun y : Logₛ ↦
      ‖y‖ ^ n * ‖H (fun w ↦ c w + y w * Complex.I)‖)) :
    (fun t : Logₛ ↦ ∫ y : Logₛ, Complex.exp (∑ w, (1 + (y w : ℂ) * Complex.I) * ((-t w : ℝ) : ℂ)) *
      H (fun w ↦ 1 + (y w : ℂ) * Complex.I)) ∈ sLocalSchwartzTor_logProfiles F := by
  let line (c y : Logₛ) (w : InfinitePlace F) : ℂ := c w + y w * Complex.I
  let K (t : Logₛ) (z : InfinitePlace F → ℂ) := Complex.exp (∑ w, z w * ((-t w : ℝ) : ℂ))
  have factor (t c y : Logₛ) : K t (line c y) =
      (Real.exp (-(∑ w, c w * t w)) : ℂ) * Complex.exp (-(∑ w, y w * t w : ℝ) * Complex.I) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    apply congrArg Complex.exp
    simp only [line, Complex.ofReal_neg, Complex.ofReal_sum, Complex.ofReal_mul,
      ← Finset.sum_neg_distrib, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun w _ ↦ by ring
  have hcont (c : Logₛ) : Continuous (fun y ↦ H (line c y)) :=
    hH.comp (continuous_pi fun w ↦ continuous_const.add
      ((Complex.continuous_ofReal.comp (continuous_apply w)).mul continuous_const))
  have hint (t c : Logₛ) : MeasureTheory.Integrable (fun y ↦ K t (line c y) * H (line c y)) := by
    have hi : MeasureTheory.Integrable (fun y ↦ H (line c y)) :=
      (MeasureTheory.integrable_norm_iff (hcont c).aestronglyMeasurable).mp (by simpa [line] using hm c 0)
    apply hi.bdd_mul (c := Real.exp (-(∑ w, c w * t w)))
    · apply Continuous.aestronglyMeasurable
      dsimp [K, line]; fun_prop
    · filter_upwards with y
      rw [factor, norm_mul, Complex.norm_exp, Complex.mul_I_re]
      simp only [Complex.neg_im, Complex.ofReal_im, neg_zero, Real.exp_zero, mul_one,
        Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, le_refl]
  apply sLocalSchwartzTor_mellinApprox_archimedean_profileBounds_orthants F
  intro c
  let Q (t : Logₛ) := ∫ y : Logₛ, Complex.exp (-(∑ w, y w * t w : ℝ) * Complex.I) * H (line c y)
  obtain ⟨hq, hder⟩ := sLocalSchwartzTor_mellinApprox_archimedean_profileBounds_fourier F
    (fun y ↦ H (line c y)) (hcont c) (hm c)
  refine ⟨Q, hq, hder, fun t ↦ ?_⟩
  have slice (i : InfinitePlace F) (z : InfinitePlace F → ℂ) (a b : ℝ) :
      let G (v : ℂ) := K t (Function.update z i v) * H (Function.update z i v)
      (∫ r : ℝ, G (a + r * Complex.I)) = ∫ r : ℝ, G (b + r * Complex.I) := by
    intro G
    let A := ∑ w ∈ Finset.univ.erase i, z w * ((-t w : ℝ) : ℂ)
    have hG (v : ℂ) : G v = Complex.exp A *
        ((Real.exp (t i) : ℂ) ^ (-v) * H (Function.update z i v)) := by
      have he : ∑ w, Function.update z i v w * ((-t w : ℝ) : ℂ) = A + v * ((-t i : ℝ) : ℂ) := by
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), Function.update_self]
        congr 1
        exact Finset.sum_congr rfl fun w hw ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hw)]
      change Complex.exp _ * _ = _
      rw [he,
        Complex.exp_add, mul_assoc, Complex.cpow_def_of_ne_zero
          (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'), ← Complex.ofReal_log (Real.exp_pos _).le,
        Real.log_exp, Complex.ofReal_neg, mul_neg, mul_neg, mul_comm v]
    simp_rw [hG, MeasureTheory.integral_const_mul]
    apply congrArg (Complex.exp A * ·)
    have h := mellinInv_eqOn_of_schwartzOnVerticalStrips (hs i z) a b (Real.exp_pos (t i))
    exact smul_right_injective ℂ (by positivity : (1 / (2 * Real.pi)) ≠ 0)
      (by simpa only [mellinInv, smul_eq_mul] using h)
  have shift := sLocalSchwartzTor_mellinApprox_archimedean_profileBounds_shift F
    (fun z ↦ K t z * H z) (hint t) slice (fun _ ↦ 1) c
  change (∫ y, K t (line (fun _ ↦ 1) y) * H (line (fun _ ↦ 1) y)) = _
  rw [shift, ← MeasureTheory.integral_const_mul]
  exact MeasureTheory.integral_congr_ae (MeasureTheory.ae_of_all _ fun y ↦ by
    change K t (line c y) * H (line c y) = _
    rw [factor, mul_assoc])

/-- Paper: Theorem 6.3.1.1 (proof), p. 294. Restrict the archimedean
Schwartz function to the signed real radius in every coordinate. -/
private theorem sLocalSchwartzTor_mellinApprox_archimedean_profileBounds_continuation_mixedTaylor_restrict
    (f : SchwartzBruhat (Multiplicative (InfiniteAdeleRing F))) :
    let M := InfiniteAdeleRing.ringEquiv_mixedSpace F
    let L := mixedEmbedding.mixedSpaceOfRealSpace (K := F)
    ∃ H : SchwartzMap Logₛ ℂ, ∀ r : Logₛ, H r = f (Multiplicative.ofAdd (M.symm (L r))) := by
  classical
  intro M L
  obtain ⟨J, hJ⟩ := archimedeanSchwartzBruhat_equiv (F := F)
  obtain ⟨K, _, hK⟩ := (LinearMap.injective_iff_antilipschitz (𝕜 := ℝ) (E := Logₛ)
    (F := mixedEmbedding.mixedSpace F) L.toLinearMap).mp (mixedEmbedding.injective_mixedSpaceOfRealSpace F)
  refine ⟨SchwartzMap.compCLMOfAntilipschitz ℂ L.hasTemperateGrowth hK (J.symm f), fun r ↦ ?_⟩
  have h := hJ (J.symm f) (M.symm (L r))
  change (J.symm f) (L r) = _
  change J (J.symm f) _ = (J.symm f) (M (M.symm (L r))) at h
  simpa only [J.apply_symm_apply, M.apply_symm_apply] using h.symm

/-- Varying one signed radius differentiates in its coordinate direction. -/
private theorem sLocalSchwartzTor_mellinApprox_archimedean_profileBounds_continuation_mixedTaylor_update
    [DecidableEq (InfinitePlace F)] (x : Logₛ) (w : InfinitePlace F) (t : ℝ) :
    HasDerivAt (Function.update x w) (Pi.single w 1) t := by
  let e : Logₛ := Pi.single w 1
  have h : Function.update x w = fun a : ℝ ↦ Function.update x w 0 + a • e := by
    ext a i
    by_cases hi : i = w
    · subst i; simp [e]
    · simp [Function.update_of_ne hi, e, Pi.single_eq_of_ne hi]
  rw [h]
  simpa using (((hasDerivAt_id t).smul_const e).const_add (Function.update x w 0))

/-- Paper: Theorem 6.3.1.1 (proof), p. 294. The ordinary derivatives along a
coordinate line are the restrictions of the corresponding Schwartz derivatives. -/
private theorem sLocalSchwartzTor_mellinApprox_archimedean_profileBounds_continuation_mixedTaylor_slice
    [DecidableEq (InfinitePlace F)] (w : InfinitePlace F) (j : ℕ) (x : Logₛ)
    (H : SchwartzMap Logₛ ℂ) :
    let P := (LineDeriv.lineDerivOpCLM ℂ (SchwartzMap Logₛ ℂ) (Pi.single w 1 : Logₛ) :
      SchwartzMap Logₛ ℂ →L[ℂ] SchwartzMap Logₛ ℂ)
    iteratedDeriv j (fun t ↦ H (Function.update x w t)) =
      fun t ↦ (P^[j] H) (Function.update x w t) := by
  intro P
  induction j generalizing H with
  | zero => rfl
  | succ j ih =>
    have hd : deriv (fun t ↦ H (Function.update x w t)) = fun t ↦ P H (Function.update x w t) :=
      funext fun t ↦ ((H.hasFDerivAt _).comp_hasDerivAt t (sLocalSchwartzTor_mellinApprox_archimedean_profileBounds_continuation_mixedTaylor_update F x w t)).deriv
    rw [iteratedDeriv_succ', hd, ih (P H)]
    rfl

/-- Paper: Theorem 6.3.1.1 (proof), p. 294. Turning one coordinate of an
archimedean test function multiplies its value by the local character. -/
private theorem sLocalSchwartzTor_mellinApprox_archimedean_profileBounds_continuation_mixedTaylor_rotate
    [DecidableEq (InfinitePlace F)]
    (ω : PontryaginDual (∀ w : InfinitePlace F, Metric.sphere (0 : w.Completion) 1))
    (m : InfinitePlace F → ℤ)
    (hm : ∀ k, (ω k : ℂ) = ∏ w, (InfinitePlace.Completion.extensionEmbedding w (k w).val) ^ m w)
    (f : sLocalSchwartzTor_mellinApprox_archIsotype F ω) (w : InfinitePlace F)
    (a : Metric.sphere (0 : w.Completion) 1) (y : InfiniteAdeleRing F) :
    f.val (Multiplicative.ofAdd (Function.update y w (a.val * y w))) =
      (InfinitePlace.Completion.extensionEmbedding w a.val) ^ m w * f.val (Multiplicative.ofAdd y) := by
  let k : ∀ v : InfinitePlace F, Metric.sphere (0 : v.Completion) 1 := Pi.mulSingle w a
  have h := f.property k y
  have hy : (fun v ↦ (k v).val * y v) = Function.update y w (a.val * y w) := by
    funext v
    by_cases hv : v = w
    · subst v; simp [k]
    · simp [k, Pi.mulSingle_eq_of_ne hv, Function.update_of_ne hv]
  rw [hy, hm, Finset.prod_eq_single w (fun v _ hv ↦ by simp [k, Pi.mulSingle_eq_of_ne hv])
    (by simp)] at h
  simpa [k] using h

/-- Paper: Theorem 6.3.1.1 (proof), p. 294. The degree-`j` Taylor term of
a smooth circle eigenfunction of weight `m` vanishes unless `j = |m| + 2n`.
Differentiating in the two Wirtinger directions changes the weight by one. -/
private theorem sLocalSchwartzTor_mellinApprox_archimedean_profileBounds_continuation_mixedTaylor_complex
    (j : ℕ) (m : ℤ) (g : ℂ → ℂ) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hrot : ∀ (a : Circle) z, g ((a : ℂ) * z) = (a : ℂ) ^ m * g z)
    (hj : ¬ ∃ n : ℕ, j = m.natAbs + 2 * n) :
    iteratedDeriv j (fun t : ℝ ↦ g (t : ℂ)) 0 = 0 := by
  induction j generalizing m g with
  | zero =>
    change g 0 = 0
    by_contra hn
    apply hj
    have hm : m = 0 := (existsUnique_circleCharacter_zpow (1 : Circle →ₜ* ℂ)).unique (fun a ↦ by
      change 1 = (a : ℂ) ^ m
      apply mul_right_cancel₀ hn
      simpa only [one_mul, mul_zero] using hrot a 0) (fun a ↦ by simp)
    exact ⟨0, by simp [hm]⟩
  | succ j ih =>
    let D (v z : ℂ) := fderiv ℝ g z v
    let p (z : ℂ) := (D 1 z - Complex.I * D Complex.I z) / 2
    let q (z : ℂ) := (D 1 z + Complex.I * D Complex.I z) / 2
    have hD (v : ℂ) : ContDiff ℝ (⊤ : ℕ∞) (D v) :=
      (hg.fderiv_right (by simp)).clm_apply contDiff_const
    have hp : ContDiff ℝ (⊤ : ℕ∞) p :=
      ((hD 1).sub (contDiff_const.mul (hD Complex.I))).div_const _
    have hq : ContDiff ℝ (⊤ : ℕ∞) q :=
      ((hD 1).add (contDiff_const.mul (hD Complex.I))).div_const _
    have dir (z v : ℂ) : D v z = v * p z + star v * q z := by
      let T := fderiv ℝ g z
      have h : T v = v.re • T 1 + v.im • T Complex.I := by
        rw [← map_smul, ← map_smul, ← map_add]
        congr 1
        simp [Complex.real_smul]
      change T v = v * ((T 1 - Complex.I * T Complex.I) / 2) + star v * ((T 1 + Complex.I * T Complex.I) / 2)
      rw [h]
      conv_rhs => rw [← Complex.re_add_im v]
      simp only [Complex.real_smul, star_add, star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
      linear_combination (T Complex.I * (v.im : ℂ)) * Complex.I_sq
    -- Rotation acts separately on the holomorphic and antiholomorphic derivatives.
    have rotation (a : Circle) (z : ℂ) :
        p ((a : ℂ) * z) = (a : ℂ) ^ (m - 1) * p z ∧ q ((a : ℂ) * z) = (a : ℂ) ^ (m + 1) * q z := by
      let R := (a : ℂ) • ContinuousLinearMap.id ℝ ℂ
      have h := ((hg.differentiable (by simp) (R z)).hasFDerivAt.comp z R.hasFDerivAt)
      have he : g ∘ R = fun y ↦ (a : ℂ) ^ m * g y := funext (hrot a)
      rw [he] at h
      have hd := h.unique (((hg.differentiable (by simp) z).hasFDerivAt).const_mul ((a : ℂ) ^ m))
      have identity (v : ℂ) : D ((a : ℂ) * v) ((a : ℂ) * z) = (a : ℂ) ^ m * D v z :=
        DFunLike.congr_fun hd v
      have plus := identity 1
      have minus := identity Complex.I
      simp only [mul_one, dir, star_one, one_mul] at plus
      simp only [dir, star_mul', Complex.star_def, Complex.conj_I] at minus
      have minus' : (a : ℂ) * p ((a : ℂ) * z) - star (a : ℂ) * q ((a : ℂ) * z) =
          (a : ℂ) ^ m * (p z - q z) := by
        apply mul_left_cancel₀ Complex.I_ne_zero
        simp only [Complex.star_def]
        linear_combination minus
      have ha : (a : ℂ) ≠ 0 := Circle.coe_ne_zero _
      have ha' : star (a : ℂ) = (a : ℂ)⁻¹ := (Circle.coe_inv_eq_conj a).symm.trans (Circle.coe_inv a)
      constructor
      · apply mul_left_cancel₀ ha
        have poweq : (a : ℂ) * (a : ℂ) ^ (m - 1) = (a : ℂ) ^ m := by
          calc
            _ = (a : ℂ) ^ (1 + (m - 1)) := by rw [zpow_add₀ ha, zpow_one]
            _ = _ := by congr 1; omega
        rw [← mul_assoc, poweq]
        linear_combination (plus + minus') / 2
      · apply mul_left_cancel₀ (inv_ne_zero ha)
        have poweq : (a : ℂ)⁻¹ * (a : ℂ) ^ (m + 1) = (a : ℂ) ^ m := by
          calc
            _ = (a : ℂ) ^ (-1 + (m + 1)) := by rw [zpow_add₀ ha (-1) (m + 1), zpow_neg_one]
            _ = _ := by congr 1; omega
        rw [← mul_assoc, poweq]
        rw [ha'] at plus minus'
        linear_combination (plus - minus') / 2
    have deg (s : ℤ) (hs : s = m - 1 ∨ s = m + 1) : ¬ ∃ n : ℕ, j = s.natAbs + 2 * n := by
      rintro ⟨n, rfl⟩
      apply hj
      by_cases hlt : s.natAbs < m.natAbs
      · exact ⟨n, by omega⟩
      · exact ⟨n + 1, by omega⟩
    have hder : deriv (fun t : ℝ ↦ g (t : ℂ)) = fun t : ℝ ↦ p (t : ℂ) + q (t : ℂ) := by
      funext t
      have h := ((hg.differentiable (by simp) (t : ℂ)).hasFDerivAt.comp_hasDerivAt t
        (Complex.ofRealCLM.hasFDerivAt.hasDerivAt)).deriv
      rw [show Complex.ofRealCLM 1 = 1 from Complex.ofReal_one] at h
      exact h.trans (by simpa only [star_one, one_mul] using dir (t : ℂ) 1)
    have hp' : ContDiffAt ℝ j (fun t : ℝ ↦ p (t : ℂ)) 0 :=
      ((hp.comp Complex.ofRealCLM.contDiff).of_le (by simp)).contDiffAt
    have hq' : ContDiffAt ℝ j (fun t : ℝ ↦ q (t : ℂ)) 0 :=
      ((hq.comp Complex.ofRealCLM.contDiff).of_le (by simp)).contDiffAt
    rw [iteratedDeriv_succ', hder, iteratedDeriv_fun_add hp' hq',
      ih (m - 1) p hp (fun a z ↦ (rotation a z).1) (deg _ (Or.inl rfl)),
      ih (m + 1) q hq (fun a z ↦ (rotation a z).2) (deg _ (Or.inr rfl)), add_zero]

/-- Paper: Theorem 6.3.1.1 (proof), p. 294. On a face, every normal Taylor
coefficient of the signed radial restriction whose degree is outside the
angular character's progression vanishes, for each choice of the other radii. -/
private theorem sLocalSchwartzTor_mellinApprox_archimedean_profileBounds_continuation_mixedTaylor_angular
    [DecidableEq (InfinitePlace F)]
    (ω : PontryaginDual (∀ w : InfinitePlace F, Metric.sphere (0 : w.Completion) 1))
    (m : InfinitePlace F → ℤ) (hp : ∀ w, w.IsReal → m w = 0 ∨ m w = 1)
    (hm : ∀ k, (ω k : ℂ) = ∏ w, (InfinitePlace.Completion.extensionEmbedding w (k w).val) ^ m w)
    (f : sLocalSchwartzTor_mellinApprox_archIsotype F ω) (H : SchwartzMap Logₛ ℂ)
    (hH : ∀ r : Logₛ, H r = f.val (Multiplicative.ofAdd
      ((InfiniteAdeleRing.ringEquiv_mixedSpace F).symm (mixedEmbedding.mixedSpaceOfRealSpace r))))
    (w : InfinitePlace F) (j : ℕ) (hj : ¬ ∃ n : ℕ, j = (m w).natAbs + 2 * n)
    (x : Logₛ) (hx : x w = 0) :
    (((LineDeriv.lineDerivOpCLM ℂ (SchwartzMap Logₛ ℂ) (Pi.single w 1 : Logₛ) :
      SchwartzMap Logₛ ℂ →L[ℂ] SchwartzMap Logₛ ℂ)^[j]) H) x = 0 := by
  classical
  let M := InfiniteAdeleRing.ringEquiv_mixedSpace F
  let L := mixedEmbedding.mixedSpaceOfRealSpace (K := F)
  let b (r : Logₛ) := M.symm (L r)
  let E := InfinitePlace.Completion.extensionEmbedding (K := F)
  have coord (r : Logₛ) (v : InfinitePlace F) : E v (b r v) = (r v : ℂ) := by
    have he : M (b r) = L r := M.apply_symm_apply _
    rcases InfinitePlace.isReal_or_isComplex v with hv | hv
    · exact (InfinitePlace.Completion.extensionEmbeddingOfIsReal_apply hv _).symm.trans
        (congrArg (fun y : mixedEmbedding.mixedSpace F ↦ (y.1 ⟨v, hv⟩ : ℂ)) he)
    · exact congrArg (fun y : mixedEmbedding.mixedSpace F ↦ y.2 ⟨v, hv⟩) he
  let line (t : ℝ) := Function.update x w t
  let g (t : ℝ) := H (line t)
  suffices hz : iteratedDeriv j g 0 = 0 by
    have he := congrFun (sLocalSchwartzTor_mellinApprox_archimedean_profileBounds_continuation_mixedTaylor_slice F w j x H) 0
    simpa only [← hx, Function.update_eq_self] using he.symm.trans hz
  have off (v : InfinitePlace F) (hv : v ≠ w) (t : ℝ) : b (line t) v = b x v :=
    (E v).injective (by simp [coord, line, Function.update_of_ne hv])
  by_cases hw : w.IsReal
  · let a : Metric.sphere (0 : w.Completion) 1 := ⟨-1, mem_sphere_zero_iff_norm.mpr (by simp)⟩
    have rot : (fun t ↦ g (-t)) = fun t ↦ (-1 : ℂ) ^ m w * g t := by
      funext t
      have he : Function.update (b (line t)) w (a.val * b (line t) w) = b (line (-t)) := by
        funext v
        by_cases hv : v = w
        · subst v
          apply (E w).injective
          simp [Function.update_self, coord, a, line]
        · simp [Function.update_of_ne hv, off v hv]
      have h := sLocalSchwartzTor_mellinApprox_archimedean_profileBounds_continuation_mixedTaylor_rotate F ω m hm f w a (b (line t))
      rw [he] at h
      simpa only [g, hH, a, map_neg, map_one] using h
    have hg : ContDiff ℝ (⊤ : ℕ∞) g := by
      apply (H.smooth _).comp
      change ContDiff ℝ _ (Function.update x w)
      apply contDiff_pi.mpr
      intro i
      by_cases hi : i = w
      · subst i; simp only [Function.update_self]; exact contDiff_id
      · simpa [Function.update_of_ne hi] using (contDiff_const (c := x i) : ContDiff ℝ (⊤ : ℕ∞) _)
    have h := congrArg (fun h : ℝ → ℂ ↦ iteratedDeriv j h 0) rot
    change iteratedDeriv j (fun t ↦ g (-t)) 0 = iteratedDeriv j (fun t ↦ (-1 : ℂ) ^ m w * g t) 0 at h
    rw [iteratedDeriv_comp_neg, neg_zero, Complex.real_smul, Complex.ofReal_pow, Complex.ofReal_neg,
      Complex.ofReal_one, iteratedDeriv_const_mul _ (hg.of_le (by simp) |>.contDiffAt)] at h
    by_contra hn
    have hsign := mul_right_cancel₀ hn h
    apply hj
    rcases hp w hw with he | he
    · rw [he, zpow_zero] at hsign
      obtain ⟨n, hn⟩ := (neg_one_pow_eq_one_iff_even (by norm_num : (-1 : ℂ) ≠ 1)).mp hsign
      exact ⟨n, by simp [he]; omega⟩
    · rw [he, zpow_one] at hsign
      obtain ⟨n, hn⟩ := (neg_one_pow_eq_neg_one_iff_odd (by norm_num : (-1 : ℂ) ≠ 1)).mp hsign
      exact ⟨n, by simp [he]; omega⟩
  · have hc := InfinitePlace.not_isReal_iff_isComplex.mp hw
    let e := InfinitePlace.Completion.ringEquivComplexOfIsComplex hc
    let y (z : ℂ) := Function.update (b x) w (e.symm z)
    let q (z : ℂ) := f.val (Multiplicative.ofAdd (y z))
    have ey (z : ℂ) : E w (y z w) = z := by
      change e (Function.update (b x) w (e.symm z) w) = _
      rw [Function.update_self, e.apply_symm_apply]
    have hline : g = fun t : ℝ ↦ q (t : ℂ) := by
      funext t
      rw [show g t = f.val (Multiplicative.ofAdd (b (line t))) from hH _]
      apply congrArg (fun z ↦ f.val (Multiplicative.ofAdd z))
      funext v
      by_cases hv : v = w
      · subst v; apply (E w).injective; simp [coord, ey, line]
      · simp [y, Function.update_of_ne hv, off v hv]
    have hrot (a : Circle) (z : ℂ) : q ((a : ℂ) * z) = (a : ℂ) ^ m w * q z := by
      let k : Metric.sphere (0 : w.Completion) 1 := ⟨e.symm a.val, mem_sphere_zero_iff_norm.mpr (by
        rw [← (InfinitePlace.Completion.isometry_extensionEmbedding w).norm_map_of_map_zero
          (map_zero _), ← InfinitePlace.Completion.ringEquivComplexOfIsComplex_apply hc,
          e.apply_symm_apply, Circle.norm_coe])⟩
      have he : Function.update (y z) w (k.val * y z w) = y ((a : ℂ) * z) := by
        funext v
        by_cases hv : v = w
        · subst v; simp [y, k]
        · simp [y, Function.update_of_ne hv]
      have h := sLocalSchwartzTor_mellinApprox_archimedean_profileBounds_continuation_mixedTaylor_rotate F ω m hm f w k (y z)
      rw [he] at h
      change q ((a : ℂ) * z) = (E w k.val) ^ m w * q z at h
      rwa [show E w k.val = (a : ℂ) from e.apply_symm_apply _] at h
    rw [hline]
    apply sLocalSchwartzTor_mellinApprox_archimedean_profileBounds_continuation_mixedTaylor_complex j (m w) q _ hrot hj
    obtain ⟨J, hJ⟩ := archimedeanSchwartzBruhat_equiv (F := F)
    have he : q = (J.symm f.val) ∘ fun z ↦ M (y z) := by
      funext z
      change f.val (Multiplicative.ofAdd (y z)) = (J.symm f.val) (M (y z))
      exact (congrArg (fun a ↦ a (Multiplicative.ofAdd (y z))) (J.apply_symm_apply f.val)).symm.trans
        (hJ (J.symm f.val) (y z))
    rw [he]
    apply ((J.symm f.val).smooth _).comp
    apply ContDiff.prodMk
    · apply contDiff_pi.mpr
      intro v
      have hv : v.val ≠ w := fun h ↦ hw (h ▸ v.property)
      change ContDiff ℝ _ (fun z ↦ InfinitePlace.Completion.extensionEmbeddingOfIsReal v.property (y z v.val))
      simp only [y, Function.update_of_ne hv]
      exact contDiff_const
    · apply contDiff_pi.mpr
      intro v
      change ContDiff ℝ _ (fun z ↦ E v.val (y z v.val))
      by_cases hv : v.val = w
      · have heq : v = ⟨w, hc⟩ := Subtype.ext hv
        subst v
        change ContDiff ℝ _ (fun z ↦ E w (y z w))
        simp only [ey]
        exact contDiff_id
      · simp only [y, Function.update_of_ne hv]
        exact contDiff_const

/-- Paper: Theorem 6.3.1.1 (proof), p. 295. Coordinate derivatives of a
Schwartz function in the signed radii commute. -/
private theorem sLocalSchwartzTor_mellinApprox_archimedean_profileBounds_continuation_mixedTaylor_comm
    [DecidableEq (InfinitePlace F)] (v w : InfinitePlace F) :
    let P (i : InfinitePlace F) : SchwartzMap Logₛ ℂ →L[ℂ] SchwartzMap Logₛ ℂ :=
      LineDeriv.lineDerivOpCLM ℂ (SchwartzMap Logₛ ℂ) (Pi.single i 1 : Logₛ)
    Function.Commute (P v) (P w) := by
  intro P H
  have eval (i : InfinitePlace F) (q : SchwartzMap Logₛ ℂ) (x : Logₛ) :
      P i q x = fderiv ℝ q x (Pi.single i 1) := rfl
  have snd (i j : InfinitePlace F) (x : Logₛ) :
      P i (P j H) x = fderiv ℝ (fderiv ℝ H) x (Pi.single i 1) (Pi.single j 1) := by
    rw [eval, show (P j H : Logₛ → ℂ) = _ from funext (eval j H)]
    rw [fderiv_clm_apply (c := fderiv ℝ (H : Logₛ → ℂ)) (u := fun _ ↦ Pi.single j 1)
      (((H.smooth 2).fderiv_right (m := 1) (by decide)).differentiable (by decide) _)
      (differentiableAt_const _)]
    simp
  ext x
  rw [snd, snd]
  exact ((H.smooth 2).contDiffAt.isSymmSndFDerivAt (by simp)) _ _

/-- Paper: Theorem 6.3.1.1 (proof), p. 295. Differentiation tangent to a
coordinate face preserves vanishing on that face. -/
private theorem sLocalSchwartzTor_mellinApprox_archimedean_profileBounds_continuation_mixedTaylor_tangent
    [DecidableEq (InfinitePlace F)] (v w : InfinitePlace F) (hvw : v ≠ w)
    (q : SchwartzMap Logₛ ℂ) (hq : ∀ x : Logₛ, x v = 0 → q x = 0)
    (x : Logₛ) (hx : x v = 0) :
    (LineDeriv.lineDerivOpCLM ℂ (SchwartzMap Logₛ ℂ) (Pi.single w 1 : Logₛ) q :
      SchwartzMap Logₛ ℂ) x = 0 := by
  have hz : (fun t : ℝ ↦ q (Function.update x w t)) = fun _ ↦ 0 :=
    funext fun t ↦ hq _ (by simpa only [Function.update_of_ne hvw] using hx)
  have hd := (q.hasFDerivAt (Function.update x w (x w))).comp_hasDerivAt (x w)
    (sLocalSchwartzTor_mellinApprox_archimedean_profileBounds_continuation_mixedTaylor_update F x w (x w))
  change HasDerivAt (fun t : ℝ ↦ q (Function.update x w t)) _ _ at hd
  rw [hz, Function.update_eq_self] at hd
  exact hd.unique (hasDerivAt_const _ _)

/-- Induct on a multi-index by increasing one coordinate at a time. -/
private theorem sLocalSchwartzTor_mellinApprox_archimedean_profileBounds_continuation_mixedTaylor_induction
    [DecidableEq (InfinitePlace F)] (Q : (InfinitePlace F → ℕ) → Prop) (hz : Q 0)
    (hs : ∀ k i, Q k → Q (k + Pi.single i 1)) (d : InfinitePlace F → ℕ) : Q d := by
  suffices h : ∀ k, Q k → Q (k + d) by simpa using h 0 hz
  induction d using Pi.single_induction with
  | zero => simp
  | add a b ha hb =>
    intro k hk
    simpa only [add_assoc] using hb _ (ha k hk)
  | single i n =>
    induction n with
    | zero => simp
    | succ n ih =>
      intro k hk
      simpa only [Pi.single_add, add_assoc] using hs _ i (ih k hk)

/-- Paper: Theorem 6.3.1.1 (proof), p. 294. In signed radii, the commuting
Euler operators give Schwartz functions at every multi-index. Each operator
annihilates the Taylor coefficient of its current degree and preserves the
orders of vanishing at the other faces. -/
private theorem sLocalSchwartzTor_mellinApprox_archimedean_profileBounds_continuation_mixedTaylor_euler
    [DecidableEq (InfinitePlace F)] (l : InfinitePlace F → ℕ) (H : SchwartzMap Logₛ ℂ) :
    let P (w : InfinitePlace F) : SchwartzMap Logₛ ℂ →L[ℂ] SchwartzMap Logₛ ℂ :=
      LineDeriv.lineDerivOpCLM ℂ (SchwartzMap Logₛ ℂ) (Pi.single w 1 : Logₛ)
    (∀ w j, (¬ ∃ n : ℕ, j = l w + 2 * n) → ∀ x : Logₛ, x w = 0 → ((P w)^[j] H) x = 0) →
    ∃ A : (InfinitePlace F → ℕ) → SchwartzMap Logₛ ℂ, A 0 = H ∧
      (∀ k w x, A (k + Pi.single w 1) x =
        ((l w : ℂ) / 2 + k w) * A k x - (x w : ℂ) * P w (A k) x / 2) ∧
      ∀ k w j, j < l w + 2 * k w → ∀ x : Logₛ, x w = 0 → ((P w)^[j] (A k)) x = 0 := by
  intro P hH
  let S := SchwartzMap Logₛ ℂ
  let X (w : InfinitePlace F) : S →L[ℂ] S := SchwartzMap.smulLeftCLM ℂ (fun x : Logₛ ↦ (x w : ℂ))
  let B (w : InfinitePlace F) : S →ₗ[ℂ] S := (X w).toLinearMap.comp (P w).toLinearMap
  let E (w : InfinitePlace F) (n : ℕ) : Module.End ℂ S :=
    ((l w : ℂ) / 2 + n) • LinearMap.id - (2 : ℂ)⁻¹ • B w
  have xval (w) (q : S) (x : Logₛ) : X w q x = (x w : ℂ) * q x :=
    SchwartzMap.smulLeftCLM_apply_apply
      ((Complex.ofRealCLM.comp (ContinuousLinearMap.proj w : Logₛ →L[ℝ] ℝ)).hasTemperateGrowth) q x
  have bval (w) (q : S) (x : Logₛ) : B w q x = (x w : ℂ) * P w q x := xval ..
  have eval (w n) (q : S) : E w n q = ((l w : ℂ) / 2 + n) • q - (2 : ℂ)⁻¹ • B w q := rfl
  have prodRule (v w : InfinitePlace F) (q : S) :
      P v (X w q) = X w (P v q) + (if v = w then (1 : ℂ) else 0) • q := by
    ext x
    let L := Complex.ofRealCLM.comp (ContinuousLinearMap.proj w : Logₛ →L[ℝ] ℝ)
    have hp : (X w q : Logₛ → ℂ) = fun y ↦ L y * q y := funext (xval w q)
    change fderiv ℝ (X w q) x (Pi.single v 1) = _
    rw [hp, (L.hasFDerivAt.fun_mul (q.hasFDerivAt x)).fderiv]
    simp only [add_apply, smul_apply, xval, smul_eq_mul]
    change (x w : ℂ) * P v q x + q x * ((Pi.single v 1 : Logₛ) w : ℂ) = _
    by_cases h : v = w
    · subst w; simp
    · simp [h]
  have commuteP (v w) (q : S) : P v (P w q) = P w (P v q) := sLocalSchwartzTor_mellinApprox_archimedean_profileBounds_continuation_mixedTaylor_comm F v w q
  have commuteB (v w) (q : S) : B v (B w q) = B w (B v q) := by
    by_cases h : v = w
    · rw [h]
    change X v (P v (X w (P w q))) = X w (P w (X v (P v q)))
    simp only [prodRule, h, Ne.symm h, ite_false, zero_smul, add_zero, commuteP v w]
    ext x
    simp only [xval, mul_left_comm]
  have comm (v w i j) : Commute (E v i) (E w j) := by
    apply LinearMap.ext
    intro q
    simp only [mul_apply_eq_comp, eval, map_sub, map_smul, commuteB v w]
    module
  -- Index the product by all degrees removed at each place.
  let indices (k : InfinitePlace F → ℕ) := Finset.univ.sigma fun w ↦ Finset.range (k w)
  let op (p : (w : InfinitePlace F) × ℕ) := E p.1 p.2
  let A (k : InfinitePlace F → ℕ) : S := ((indices k).noncommProd op
    (fun i _ j _ _ ↦ comm i.1 j.1 i.2 j.2)) H
  have hzero : A 0 = H := by
    have he : indices 0 = ∅ := by ext i; simp [indices]
    simp [A, he]
  have step (k : InfinitePlace F → ℕ) (w : InfinitePlace F) :
      A (k + Pi.single w 1) = E w (k w) (A k) := by
    have he : indices (k + Pi.single w 1) = insert ⟨w, k w⟩ (indices k) := by
      ext ⟨v, j⟩
      by_cases hv : v = w
      · subst v; simp [indices]; omega
      · simp [indices, hv]
    have hn : (⟨w, k w⟩ : (w : InfinitePlace F) × ℕ) ∉ indices k := by simp [indices]
    dsimp only [A]
    simp only [he, Finset.noncommProd_insert_of_notMem _ _ _ _ hn, mul_apply_eq_comp, op]
  refine ⟨A, hzero, fun k w x ↦ ?_, ?_⟩
  · rw [step, eval]
    simp only [sub_apply, smul_apply, bval, smul_eq_mul, div_eq_inv_mul]
  -- Commuting j normal derivatives through the Euler operator adds j on its own axis.
  have normal (v w j) (q : S) : (P v)^[j] (B w q) =
      B w ((P v)^[j] q) + (if v = w then (j : ℂ) else 0) • (P v)^[j] q := by
    induction j with
    | zero => simp
    | succ j ih =>
      simp only [Function.iterate_succ_apply', ih, map_add, map_smul]
      change P v (X w (P w _)) + _ = _
      rw [prodRule, commuteP v w]
      by_cases hv : v = w
      · subst w
        simp only [ite_true, one_smul, Nat.cast_succ, add_smul, B, LinearMap.comp_apply,
          ContinuousLinearMap.coe_coe]
        abel
      · simp [hv, B]
  have lin (v j) (q r : S) (a b : ℂ) : (P v)^[j] (a • q - b • r) =
      a • (P v)^[j] q - b • (P v)^[j] r := by
    induction j with
    | zero => rfl
    | succ n ih => simp only [Function.iterate_succ_apply', ih, map_sub, map_smul]
  have vanishes (k : InfinitePlace F → ℕ) : ∀ w j,
      (¬ ∃ n : ℕ, j = l w + 2 * (k w + n)) →
      ∀ x : Logₛ, x w = 0 → ((P w)^[j] (A k)) x = 0 := by
    induction k using sLocalSchwartzTor_mellinApprox_archimedean_profileBounds_continuation_mixedTaylor_induction F with
    | hz => simpa [hzero] using hH
    | hs k w ih =>
      intro v j hj x hx
      rw [step, eval, lin, normal]
      simp only [sub_apply, add_apply, smul_apply,
        smul_eq_mul, bval]
      by_cases hv : v = w
      · subst v
        simp only [hx, Complex.ofReal_zero, zero_mul, zero_add, ite_true]
        by_cases hdeg : j = l w + 2 * k w
        · rw [hdeg]; push_cast; ring
        · rw [ih w j (by
            rintro ⟨n, hn⟩
            cases n with
            | zero => exact hdeg (by simpa using hn)
            | succ n => exact hj ⟨n, by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hn⟩) x hx]
          ring
      · have hz := ih v j (by simpa [Pi.single_eq_of_ne hv] using hj)
        have hd := sLocalSchwartzTor_mellinApprox_archimedean_profileBounds_continuation_mixedTaylor_tangent F v w hv _ hz x hx
        change P w ((P v)^[j] (A k)) x = 0 at hd
        simp [hz x hx, hd, hv]
  exact fun k w j hj ↦ vanishes k w j (by rintro ⟨n, rfl⟩; omega)

/-- Paper: Theorem 6.3.1.1 (proof), p. 295. Vanishing of the first `d w`
normal derivatives on each face gives the product of the indicated powers
on the closed positive orthant. A polynomially bounded weight in the other
coordinates is held fixed in each application of the mean value bound. -/
private theorem sLocalSchwartzTor_mellinApprox_archimedean_profileBounds_continuation_mixedTaylor_corner
    [DecidableEq (InfinitePlace F)] (d : InfinitePlace F → ℕ)
    (H : SchwartzMap Logₛ ℂ) (W : Logₛ → ℝ) (N : ℕ)
    (hW : ∀ x, 0 ≤ W x ∧ W x ≤ (1 + ‖x‖) ^ N)
    (hfix : ∀ w, 0 < d w → ∀ x t, W (Function.update x w t) = W x)
    (hjet : ∀ w j, j < d w → ∀ x : Logₛ, x w = 0 →
      (((LineDeriv.lineDerivOpCLM ℂ (SchwartzMap Logₛ ℂ) (Pi.single w 1 : Logₛ) :
        SchwartzMap Logₛ ℂ →L[ℂ] SchwartzMap Logₛ ℂ)^[j]) H) x = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Logₛ, 0 ≤ x → W x * ‖H x‖ ≤ C * ∏ i, x i ^ d i := by
  let P (i : InfinitePlace F) : SchwartzMap Logₛ ℂ → SchwartzMap Logₛ ℂ :=
    LineDeriv.lineDerivOpCLM ℂ (SchwartzMap Logₛ ℂ) (Pi.single i 1 : Logₛ)
  change ∀ w j, j < d w → ∀ x : Logₛ, x w = 0 → ((P w)^[j] H) x = 0 at hjet
  induction d using sLocalSchwartzTor_mellinApprox_archimedean_profileBounds_continuation_mixedTaylor_induction F generalizing H with
  | hz =>
    have hb := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (N, 0))
      le_rfl le_rfl H
    simp only [norm_iteratedFDeriv_zero] at hb
    refine ⟨_, (by simpa using (hb 0).trans' (by positivity)), fun x _ ↦ ?_⟩
    simpa using (mul_le_mul_of_nonneg_right (hW x).2 (norm_nonneg (H x))).trans (hb x)
  | hs d w ih =>
    have hw : 0 < (d + Pi.single w 1 : InfinitePlace F → ℕ) w := by simp
    have hle : d ≤ d + Pi.single w 1 := le_self_add
    obtain ⟨C, hC, hb⟩ := ih (P w H) (fun i hi ↦ hfix i (hi.trans_le (hle i))) (by
      intro v j hj x hx
      by_cases hv : v = w
      · subst v
        exact hjet w (j + 1) (by simpa using hj) x hx
      · rw [((sLocalSchwartzTor_mellinApprox_archimedean_profileBounds_continuation_mixedTaylor_comm F v w).iterate_left j) H]
        exact sLocalSchwartzTor_mellinApprox_archimedean_profileBounds_continuation_mixedTaylor_tangent F v w hv _ (hjet v j (hj.trans_le (hle v))) x hx)
    refine ⟨C, hC, fun x hx ↦ ?_⟩
    let q (t : ℝ) := (W x : ℂ) * H (Function.update x w t)
    let q' (t : ℝ) := (W x : ℂ) * P w H (Function.update x w t)
    have hd (t : ℝ) : HasDerivAt q (q' t) t :=
      ((H.hasFDerivAt _).comp_hasDerivAt t (sLocalSchwartzTor_mellinApprox_archimedean_profileBounds_continuation_mixedTaylor_update F x w t)).const_mul _
    have bound (t : ℝ) (ht : t ∈ Ico 0 (x w)) : ‖q' t‖ ≤ C * ∏ i, x i ^ d i := by
      let y := Function.update x w t
      have hy : 0 ≤ y := le_update_iff.mpr ⟨ht.1, fun i _ ↦ hx i⟩
      have hyx : y ≤ x := update_le_iff.mpr ⟨ht.2.le, fun _ _ ↦ le_rfl⟩
      rw [show ‖q' t‖ = W x * ‖P w H y‖ by
        simp only [q', y, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hW x).1]]
      rw [← hfix w hw x t]
      exact (hb y hy).trans (mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun i _ ↦ pow_nonneg (hy i) _)
        (fun i _ ↦ pow_le_pow_left₀ (hy i) (hyx i) _)) hC)
    have h := norm_image_sub_le_of_norm_deriv_le_segment' (fun t _ ↦ (hd t).hasDerivWithinAt)
      bound (x w) (right_mem_Icc.mpr (hx w))
    have hzero : H (Function.update x w 0) = 0 := hjet w 0 hw _ (Function.update_self ..)
    simpa only [q, Function.update_eq_self, hzero, mul_zero, sub_zero, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (hW x).1, Pi.add_apply, pow_add,
      Finset.prod_mul_distrib, Finset.prod_ite_eq', Pi.single_apply, pow_ite,
      pow_one, pow_zero, Finset.mem_univ, ite_true, mul_assoc] using h

/-- Paper: Theorem 6.3.1.1 (proof), p. 295. On each orthant of logarithmic
radii, the small radii contribute their vanishing orders and the large radii
absorb any positive weight by Schwartz decay. -/
private theorem sLocalSchwartzTor_mellinApprox_archimedean_profileBounds_continuation_mixedTaylor_weight
    [DecidableEq (InfinitePlace F)] (d : InfinitePlace F → ℕ) (H : SchwartzMap Logₛ ℂ)
    (hjet : ∀ w j, j < d w → ∀ x : Logₛ, x w = 0 →
      (((LineDeriv.lineDerivOpCLM ℂ (SchwartzMap Logₛ ℂ) (Pi.single w 1 : Logₛ) :
        SchwartzMap Logₛ ℂ →L[ℂ] SchwartzMap Logₛ ℂ)^[j]) H) x = 0)
    (c : Logₛ) (hc : ∀ w, 0 ≤ c w + d w) :
    ∃ C : ℝ, ∀ u : Logₛ, Real.exp (∑ w, c w * u w) * ‖H (Real.exp ∘ u)‖ ≤ C := by
  classical
  have orthant (s : Finset (InfinitePlace F)) : ∃ C : ℝ, ∀ u : Logₛ,
      (∀ i, i ∈ s ↔ u i ≤ 0) → Real.exp (∑ w, c w * u w) * ‖H (Real.exp ∘ u)‖ ≤ C := by
    let a (i : InfinitePlace F) := if i ∈ s then d i else 0
    let p (i : InfinitePlace F) := if i ∈ s then 0 else ⌈c i⌉₊
    let W (x : Logₛ) := ∏ i, |x i| ^ p i
    have hW (x : Logₛ) : 0 ≤ W x ∧ W x ≤ (1 + ‖x‖) ^ ∑ i, p i := by
      refine ⟨by dsimp [W]; positivity, ?_⟩
      dsimp [W]
      rw [← Finset.prod_pow_eq_pow_sum]
      gcongr with i
      exact (norm_le_pi_norm x i).trans (le_add_of_nonneg_left zero_le_one)
    have hfix (w) (hw : 0 < a w) (x : Logₛ) (t : ℝ) : W (Function.update x w t) = W x := by
      have hws : w ∈ s := by by_contra hn; simp [a, hn] at hw
      apply Finset.prod_congr rfl
      intro i _
      by_cases hi : i = w
      · subst i; simp [p, hws]
      · simp [Function.update_of_ne hi]
    have had (i) : a i ≤ d i := by by_cases hi : i ∈ s <;> simp [a, hi]
    obtain ⟨C, hC, hb⟩ := sLocalSchwartzTor_mellinApprox_archimedean_profileBounds_continuation_mixedTaylor_corner F a H W _ hW hfix
      (fun w j hj ↦ hjet w j (hj.trans_le (had w)))
    refine ⟨C, fun u hu ↦ ?_⟩
    let x := Real.exp ∘ u
    have hx (i) : 0 < x i := Real.exp_pos _
    have hpow (e : InfinitePlace F → ℕ) : (∏ i, x i ^ e i) = Real.exp (∑ i, (e i : ℝ) * u i) := by
      simp only [Real.exp_sum, Real.exp_nat_mul, x, Function.comp_apply]
    have hWx : W x = Real.exp (∑ i, (p i : ℝ) * u i) := by
      simpa only [W, abs_of_pos (hx _)] using hpow p
    apply le_of_mul_le_mul_left (a := W x) _ (hWx ▸ Real.exp_pos _)
    calc
      W x * (Real.exp (∑ w, c w * u w) * ‖H x‖) =
          Real.exp (∑ w, c w * u w) * (W x * ‖H x‖) := mul_left_comm ..
      _ ≤ Real.exp (∑ w, c w * u w) * (C * ∏ i, x i ^ a i) :=
        mul_le_mul_of_nonneg_left (hb x (fun i ↦ (hx i).le)) (Real.exp_pos _).le
      _ = Real.exp (∑ i, (c i + a i) * u i) * C := by
        rw [hpow, mul_left_comm, ← Real.exp_add, ← Finset.sum_add_distrib, mul_comm]
        simp only [add_mul]
      _ ≤ W x * C := by
        rw [hWx]
        apply mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (Finset.sum_le_sum ?_)) hC
        intro i _
        by_cases hi : i ∈ s
        · simp only [a, p, hi, ite_true, Nat.cast_zero, zero_mul]
          exact mul_nonpos_of_nonneg_of_nonpos (hc i) ((hu i).mp hi)
        · simp only [a, p, hi, ite_false, Nat.cast_zero, add_zero]
          exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) (not_le.mp (mt (hu i).mpr hi)).le
  choose C hC using orthant
  obtain ⟨s, _, hs⟩ := Finset.exists_max_image Finset.univ C Finset.univ_nonempty
  exact ⟨C s, fun u ↦ (hC (Finset.univ.filter fun i ↦ u i ≤ 0) u (by simp)).trans
    (hs _ (Finset.mem_univ _))⟩

/-- Paper: Theorem 6.3.1.1 (proof), pp. 294–295. In logarithmic radii the
operator `(|mᵥ| + 2kᵥ - ∂ᵥ)/2` kills the jet of degree `|mᵥ| + 2kᵥ`.
After removing the first `kᵥ` allowed jets in every variable, the mixed Taylor
remainder vanishes to order `|mᵥ| + 2kᵥ` on the corresponding face. Together
with Schwartz decay at large radii this bounds every indicated real weight.
Deviation: The page subtracts the Taylor jets; here the commuting Euler operators remove
them. The bound is for each fixed function, without the page's control by seminorms. -/
private theorem sLocalSchwartzTor_mellinApprox_archimedean_profileBounds_continuation_mixedTaylor
    [DecidableEq (InfinitePlace F)]
    (ω : PontryaginDual (∀ w : InfinitePlace F, Metric.sphere (0 : w.Completion) 1))
    (m : InfinitePlace F → ℤ) (hp : ∀ w, w.IsReal → m w = 0 ∨ m w = 1)
    (hm : ∀ k, (ω k : ℂ) = ∏ w, (InfinitePlace.Completion.extensionEmbedding w (k w).val) ^ m w)
    (D : Logₛ → InfiniteAdeleRing F)
    (hD : ∀ t w, InfinitePlace.Completion.extensionEmbedding w (D t w) = (Real.exp (t w) : ℂ))
    (f : sLocalSchwartzTor_mellinApprox_archIsotype F ω) :
    ∃ g : (InfinitePlace F → ℕ) → Logₛ → ℂ,
      (∀ u, g 0 u = f.val (Multiplicative.ofAdd (D u))) ∧
      (∀ k, Differentiable ℝ (g k)) ∧
      (∀ k w u, g (k + Pi.single w 1) u =
        (((m w).natAbs : ℂ) / 2 + k w) * g k u - fderiv ℝ (g k) u (Pi.single w 1) / 2) ∧
      ∀ k (c : Logₛ), (∀ w, 0 < c w + (m w).natAbs + 2 * k w) →
        ∃ C : ℝ, ∀ u : Logₛ, Real.exp (∑ w, c w * u w) * ‖g k u‖ ≤ C := by
  classical
  let l (w : InfinitePlace F) := (m w).natAbs
  let M := InfiniteAdeleRing.ringEquiv_mixedSpace F
  let L := mixedEmbedding.mixedSpaceOfRealSpace (K := F)
  let r (u : Logₛ) := Real.exp ∘ u
  have hMD (u : Logₛ) : M (D u) = L (r u) := by
    rw [InfiniteAdeleRing.ringEquiv_mixedSpace_apply]
    apply Prod.ext <;> funext w
    · apply Complex.ofReal_injective
      exact (InfinitePlace.Completion.extensionEmbeddingOfIsReal_apply w.property _).trans (hD u w.val)
    · exact hD u w.val
  obtain ⟨H, hH⟩ := sLocalSchwartzTor_mellinApprox_archimedean_profileBounds_continuation_mixedTaylor_restrict F f.val
  have hdegrees := sLocalSchwartzTor_mellinApprox_archimedean_profileBounds_continuation_mixedTaylor_angular F ω m hp hm f H hH
  obtain ⟨A, hzero, hstep, hjet⟩ :=
    sLocalSchwartzTor_mellinApprox_archimedean_profileBounds_continuation_mixedTaylor_euler F l H hdegrees
  have dr (u : Logₛ) : HasFDerivAt r (ContinuousLinearMap.pi fun w ↦
      (r u w) • (ContinuousLinearMap.proj w : Logₛ →L[ℝ] ℝ)) u :=
    hasFDerivAt_pi.mpr fun w ↦ (Real.hasDerivAt_exp _).comp_hasFDerivAt u (hasFDerivAt_apply w u)
  refine ⟨fun k ↦ A k ∘ r, fun u ↦ ?_, fun k u ↦ ((A k).hasFDerivAt _).differentiableAt.comp u
    (dr u).differentiableAt, fun k w u ↦ ?_, fun k c hc ↦ ?_⟩
  · change A 0 (r u) = _
    rw [hzero, hH, ← hMD, M.symm_apply_apply]
  · have he : (ContinuousLinearMap.pi fun i ↦ r u i • (ContinuousLinearMap.proj i : Logₛ →L[ℝ] ℝ))
        (Pi.single w 1) = r u w • Pi.single w 1 := by
      ext i
      by_cases hi : i = w
      · subst i; simp
      · simp [Pi.single_eq_of_ne hi]
    change A (k + Pi.single w 1) (r u) = _
    rw [hstep, (((A k).hasFDerivAt _).comp u (dr u)).fderiv,
      ContinuousLinearMap.comp_apply, he, map_smul, Complex.real_smul]
    rfl
  · apply sLocalSchwartzTor_mellinApprox_archimedean_profileBounds_continuation_mixedTaylor_weight F (fun w ↦ l w + 2 * k w) (A k) (hjet k) c
    intro w
    simpa [l, add_assoc] using (hc w).le

/-- Paper: Theorem 6.3.1.1 (proof), p. 295. Bound the density at the corners
of a slightly larger box of abscissas. The margin gives exponential decay in
each logarithmic radius, so a single integrable function dominates the density
and its first logarithmic moment throughout the original box. -/
private theorem sLocalSchwartzTor_mellinApprox_archimedean_profileBounds_continuation_box
    (g : Logₛ → ℂ) (lo a b : Logₛ) (ha : ∀ w, lo w < a w) (hab : a ≤ b)
    (hbound : ∀ c : Logₛ, (∀ w, lo w < c w) → ∃ C : ℝ, ∀ u : Logₛ,
      Real.exp (∑ w, c w * u w) * ‖g u‖ ≤ C) :
    ∃ B : Logₛ → ℝ, MeasureTheory.Integrable B ∧
      ∀ (z : InfinitePlace F → ℂ), (∀ w, (z w).re ∈ Icc (a w) (b w)) →
        ∀ u : Logₛ, (1 + ∑ w, |u w|) * ‖Complex.exp (∑ w, z w * (u w : ℂ)) * g u‖ ≤ B u := by
  classical
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ (fun w ↦ a w - lo w) Finset.univ_nonempty
  let d := (a i - lo i) / 4
  have hd : 0 < d := by dsimp [d]; linarith [ha i]
  let c (v : InfinitePlace F → Bool) (w : InfinitePlace F) :=
    if v w then b w + 2 * d else a w - 2 * d
  have hc (v : InfinitePlace F → Bool) : ∀ w, lo w < c v w := by
    intro w
    dsimp [c, d]
    split <;> linarith [hi w (Finset.mem_univ w), ha i, ha w, hab w]
  choose C hC using fun v ↦ hbound (c v) (hc v)
  let M := ∑ v, |C v|
  have hM (v) : C v ≤ M := (le_abs_self _).trans
    (Finset.single_le_sum (fun j _ ↦ abs_nonneg (C j)) (Finset.mem_univ v))
  let D (x : ℝ) := Real.exp (-d * |x|)
  have hD : MeasureTheory.Integrable D := by
    rw [← MeasureTheory.integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ)), MeasureTheory.integrableOn_union]
    constructor
    · exact (integrableOn_exp_mul_Iic hd 0).congr_fun
        (fun x hx ↦ by simp [D, abs_of_nonpos (mem_Iic.mp hx)]) measurableSet_Iic
    · exact (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hd) 0).congr_fun
        (fun x hx ↦ by simp [D, abs_of_pos (mem_Ioi.mp hx)]) measurableSet_Ioi
  refine ⟨fun u ↦ ((1 + d⁻¹) * M) * ∏ w, D (u w),
    (MeasureTheory.Integrable.fintype_prod (fun _ ↦ hD)).const_mul _, fun z hz u ↦ ?_⟩
  let S := ∑ w, |u w|
  have hS : 0 ≤ S := by dsimp [S]; positivity
  let v (w : InfinitePlace F) := decide (0 ≤ u w)
  have he (w) : (z w).re * u w ≤ c v w * u w - 2 * d * |u w| := by
    by_cases h : 0 ≤ u w
    · simp only [c, v, decide_eq_true h, ite_true, abs_of_nonneg h]
      linarith [mul_le_mul_of_nonneg_right (hz w).2 h]
    · simp [c, v, h, abs_of_neg (lt_of_not_ge h)]
      linarith [mul_le_mul_of_nonpos_right (hz w).1 (le_of_not_ge h)]
  have he' := Finset.sum_le_sum (s := Finset.univ) fun w _ ↦ he w
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at he'
  have hweight : Real.exp (∑ w, (z w).re * u w) * ‖g u‖ ≤ M * Real.exp (-2 * d * S) := by
    calc
      _ ≤ Real.exp ((∑ w, c v w * u w) - 2 * d * S) * ‖g u‖ := by gcongr
      _ = (Real.exp (∑ w, c v w * u w) * ‖g u‖) * Real.exp (-2 * d * S) := by
        rw [sub_eq_add_neg, Real.exp_add, neg_mul, neg_mul]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ((hC v u).trans (hM v)) (Real.exp_pos _).le
  have hpoly : 1 + S ≤ (1 + d⁻¹) * Real.exp (d * S) := by
    have h := Real.add_one_le_exp (d * S)
    have h' : S ≤ d⁻¹ * Real.exp (d * S) := by
      rw [← div_eq_inv_mul, le_div_iff₀ hd]
      linarith [mul_comm S d]
    nlinarith [Real.one_le_exp (mul_nonneg hd.le hS)]
  simp only [norm_mul, Complex.norm_exp, Complex.re_sum, Complex.re_mul_ofReal]
  change (1 + S) * _ ≤ _
  calc
    _ ≤ ((1 + d⁻¹) * Real.exp (d * S)) * (M * Real.exp (-2 * d * S)) :=
      mul_le_mul hpoly hweight (by positivity) (by positivity)
    _ = ((1 + d⁻¹) * M) * ∏ w, D (u w) := by
      simp only [D, ← Real.exp_sum, ← Finset.mul_sum]
      rw [mul_mul_mul_comm, ← Real.exp_add]
      congr 2
      dsimp [S]
      ring

/-- Paper: Theorem 6.3.1.1 (proof), p. 294. A first absolute logarithmic
moment, uniform on a box around the abscissa, permits complex differentiation
of the radial Mellin integral in all its parameters. -/
private theorem sLocalSchwartzTor_mellinApprox_archimedean_profileBounds_continuation_differentiable
    (g : Logₛ → ℂ) (hg : Continuous g) (z : InfinitePlace F → ℂ)
    (U : Set (InfinitePlace F → ℂ)) (hU : U ∈ nhds z)
    (B : Logₛ → ℝ) (hB : MeasureTheory.Integrable B)
    (hb : ∀ t ∈ U, ∀ u : Logₛ, (1 + ∑ w, |u w|) *
      ‖Complex.exp (∑ w, t w * (u w : ℂ)) * g u‖ ≤ B u) :
    MeasureTheory.Integrable (fun u : Logₛ ↦ Complex.exp (∑ w, z w * (u w : ℂ)) * g u) ∧
      DifferentiableAt ℂ (fun t : InfinitePlace F → ℂ ↦
      ∫ u : Logₛ, Complex.exp (∑ w, t w * (u w : ℂ)) * g u) z := by
  let L (u : Logₛ) : (InfinitePlace F → ℂ) →L[ℂ] ℂ :=
    ∑ w, (u w : ℂ) • ContinuousLinearMap.proj w
  let K (t : InfinitePlace F → ℂ) (u : Logₛ) := Complex.exp (L u t) * g u
  have hL (u : Logₛ) (t : InfinitePlace F → ℂ) : L u t = ∑ w, t w * (u w : ℂ) := by
    simp [L, mul_comm]
  have hn (u : Logₛ) : ‖L u‖ ≤ ∑ w, |u w| := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro t
    rw [hL]
    refine (norm_sum_le ..).trans ?_
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Finset.sum_mul]
    exact Finset.sum_le_sum fun w _ ↦ by
      rw [mul_comm]
      gcongr
      exact norm_le_pi_norm t w
  have hK (t) : Continuous (K t) := by
    simp only [K, hL]
    fun_prop
  have hdiff (u : Logₛ) (t : InfinitePlace F → ℂ) :
      HasFDerivAt (fun x ↦ K x u) (K t u • L u) t := by
    simpa only [K, smul_smul, mul_comm (g u)] using
      (((L u).hasFDerivAt (x := t)).cexp.mul_const (g u))
  have hi : MeasureTheory.Integrable (K z) := hB.mono' (hK z).aestronglyMeasurable <|
    MeasureTheory.ae_of_all _ fun u ↦ by
      have h := hb z (mem_of_mem_nhds hU) u
      apply (le_mul_of_one_le_left (norm_nonneg (K z u))
        (show 1 ≤ 1 + ∑ w, |u w| by simp [Finset.sum_nonneg])).trans
      simpa only [K, hL] using h
  have hD : Continuous (fun u ↦ K z u • L u) := (hK z).smul (by dsimp [L]; fun_prop)
  simp_rw [← hL]
  refine ⟨hi, ?_⟩
  exact (hasFDerivAt_integral_of_dominated_of_fderiv_le (F := K) hU
    (.of_forall fun t ↦ (hK t).aestronglyMeasurable) hi hD.aestronglyMeasurable
    (MeasureTheory.ae_of_all _ fun u t ht ↦ by
      rw [norm_smul, mul_comm]
      apply le_trans (mul_le_mul_of_nonneg_right ((hn u).trans (by linarith :
        (∑ w, |u w|) ≤ 1 + ∑ w, |u w|)) (norm_nonneg (K t u)))
      simpa only [K, hL] using hb t ht u) hB
    (MeasureTheory.ae_of_all _ fun u t _ ↦ hdiff u t)).differentiableAt

/-- Paper: Theorem 6.3.1.1 (proof), p. 294. Integrating the Euler derivative
by parts gives the linear Mellin factor of the jet removed in one radius. -/
private theorem sLocalSchwartzTor_mellinApprox_archimedean_profileBounds_continuation_parts
    [DecidableEq (InfinitePlace F)] (z : InfinitePlace F → ℂ) (w : InfinitePlace F)
    (q : ℂ) (g h : Logₛ → ℂ) (hg : Differentiable ℝ g)
    (hh : ∀ u, h u = q * g u - fderiv ℝ g u (Pi.single w 1) / 2)
    (ig : MeasureTheory.Integrable (fun u : Logₛ ↦ Complex.exp (∑ i, z i * (u i : ℂ)) * g u))
    (ih : MeasureTheory.Integrable (fun u : Logₛ ↦ Complex.exp (∑ i, z i * (u i : ℂ)) * h u)) :
    (∫ u : Logₛ, Complex.exp (∑ i, z i * (u i : ℂ)) * h u) =
      (q + z w / 2) * ∫ u : Logₛ, Complex.exp (∑ i, z i * (u i : ℂ)) * g u := by
  let L : Logₛ →L[ℝ] ℂ := ∑ i, z i • (Complex.ofRealCLM.comp (ContinuousLinearMap.proj i))
  let K (u : Logₛ) := Complex.exp (∑ i, z i * (u i : ℂ))
  let v : Logₛ := Pi.single w 1
  have hL (u : Logₛ) : L u = ∑ i, z i * (u i : ℂ) := by simp [L]
  have hv : L v = z w := by
    rw [hL, Finset.sum_eq_single w]
    · simp [v]
    · intro i _ hi
      simp [v, Pi.single_eq_of_ne hi]
    · simp
  have dK (u : Logₛ) : HasFDerivAt K (K u • L) u := by
    simpa only [K, ← hL] using (L.hasFDerivAt (x := u)).cexp
  have df (u : Logₛ) : fderiv ℝ K u v * g u = z w * (K u * g u) := by
    rw [(dK u).fderiv]
    simp [hv, mul_assoc, mul_left_comm]
  have dg (u : Logₛ) : K u * fderiv ℝ g u v = (2 * q) * (K u * g u) - 2 * (K u * h u) := by
    rw [hh]
    dsimp only [v]
    ring
  have i₁ : MeasureTheory.Integrable (fun u ↦ fderiv ℝ K u v * g u) := by
    simp_rw [df]
    exact ig.const_mul _
  have i₂ : MeasureTheory.Integrable (fun u ↦ K u * fderiv ℝ g u v) := by
    simp_rw [dg]
    exact (ig.const_mul _).sub (ih.const_mul _)
  have ibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable i₁ i₂ ig
    (fun u _ ↦ (dK u).differentiableAt) (fun u _ ↦ hg u)
  simp_rw [df, dg] at ibp
  rw [MeasureTheory.integral_sub (ig.const_mul _) (ih.const_mul _)] at ibp
  simp only [MeasureTheory.integral_const_mul] at ibp
  change (∫ u, K u * h u) = (q + z w / 2) * ∫ u, K u * g u
  linear_combination -ibp / 2

/-- Paper: Theorem 6.3.1.1 (proof), p. 294. The reciprocal gamma factor
has at most exponential growth on a positive strip. Reflection and the gamma
integral suffice for this consequence of the printed Stirling estimate. -/
private theorem sLocalSchwartzTor_mellinApprox_archimedean_profileBounds_continuation_gamma
    (a b : ℝ) (ha : 0 < a) :
    ∃ C > 0, ∀ t : ℂ, t.re ∈ Icc a b →
      ‖2 / Complex.Gamma t‖ ≤ C * Real.exp (Real.pi * |t.im|) := by
  have normGamma {z : ℂ} (hz : 0 < z.re) : ‖Complex.Gamma z‖ ≤ Real.Gamma z.re := by
    rw [Complex.Gamma_eq_integral hz, Real.Gamma_eq_integral hz, Complex.GammaIntegral]
    refine (MeasureTheory.norm_integral_le_integral_norm _).trans_eq (MeasureTheory.integral_congr_ae ?_)
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with x hx
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.sub_re, Complex.one_re]
  obtain ⟨n, hn⟩ := exists_nat_gt b
  have hCont : ContinuousOn Real.Gamma (Icc (1 - b + n) (1 - a + n)) :=
    Real.differentiableOn_Gamma_Ioi.continuousOn.mono fun x hx ↦
      show 0 < x from lt_of_lt_of_le (by linarith) hx.1
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hCont
  have hShift (w : ℂ) (hw : 1 ≤ |w.im|) (k : ℕ) :
      ‖Complex.Gamma w‖ ≤ ‖Complex.Gamma (w + k)‖ := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ, ← add_assoc]
      exact ih.trans (Complex.norm_Gamma_le_norm_Gamma_add_one
        ((show 1 ≤ |(w + k).im| by simpa using hw).trans (Complex.abs_im_le_norm _)))
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) (|a| + |b| + 1)).exists_bound_of_continuousOn
    Complex.differentiable_one_div_Gamma.continuous.continuousOn
  let C := 1 + |B| + max M 0 / Real.pi
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨2 * C, by positivity, fun z hz ↦ ?_⟩
  rw [div_eq_mul_inv, norm_mul, Complex.norm_ofNat, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  by_cases hlow : |z.im| < 1
  · have hnorm : ‖z‖ ≤ |a| + |b| + 1 := by
      refine (Complex.norm_le_abs_re_add_abs_im z).trans ?_
      rw [abs_of_nonneg (ha.le.trans hz.1)]
      linarith [hz.2, le_abs_self b, abs_nonneg a]
    have hsmall := hB z (Metric.mem_closedBall.mpr (by simpa using hnorm))
    apply (hsmall.trans (show B ≤ C from ?_)).trans (le_mul_of_one_le_right hC.le ?_)
    · dsimp [C]
      linarith [le_abs_self B, div_nonneg (le_max_right M 0) Real.pi_pos.le]
    · apply Real.one_le_exp
      positivity
  have ht := le_of_not_gt hlow
  have hRe : (1 - z + (n : ℂ)).re ∈ Icc (1 - b + n) (1 - a + n) := by
    simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.natCast_re, mem_Icc]
    exact ⟨by linarith [hz.2], by linarith [hz.1]⟩
  have hGamma : ‖Complex.Gamma (1 - z)‖ ≤ max M 0 := by
    refine (hShift (1 - z) (by simpa using ht) n).trans ?_
    refine (normGamma (lt_of_lt_of_le (by linarith) hRe.1)).trans ?_
    exact (le_abs_self _).trans ((hM _ hRe).trans (le_max_left _ _))
  have hSin (w : ℂ) : ‖Complex.sin w‖ ≤ Real.exp |w.im| := by
    have h := norm_sub_le (Complex.exp (-w * Complex.I)) (Complex.exp (w * Complex.I))
    have he := congrArg (fun z : ℂ ↦ ‖z‖) (Complex.two_sin w)
    simp only [norm_mul, Complex.norm_I, mul_one] at he
    norm_num [Complex.norm_exp, Complex.mul_re] at he h
    have h₁ := Real.exp_le_exp.mpr (le_abs_self w.im)
    have h₂ := Real.exp_le_exp.mpr (neg_le_abs w.im)
    linarith
  have him : z.im ≠ 0 := by
    intro he
    norm_num [he] at ht
  have hnz : Complex.Gamma (1 - z) ≠ 0 := Complex.Gamma_ne_zero fun k he ↦ by
    apply him
    have h := congrArg Complex.im he
    simpa using h
  have hReflect : (Complex.Gamma z)⁻¹ =
      Complex.Gamma (1 - z) * (Complex.sin ((Real.pi : ℂ) * z) / (Real.pi : ℂ)) := by
    have h := congrArg Inv.inv (Complex.Gamma_mul_Gamma_one_sub z)
    rw [mul_inv, inv_div] at h
    rw [← h, mul_left_comm, mul_inv_cancel₀ hnz, mul_one]
  rw [hReflect, norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
    ← mul_div_assoc]
  apply le_trans (b := max M 0 / Real.pi * Real.exp (Real.pi * |z.im|))
  swap
  · apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    dsimp [C]
    linarith [abs_nonneg B]
  rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ Real.pi_pos.le
  refine mul_le_mul hGamma ?_ (norm_nonneg _) (le_max_right _ _)
  simpa only [Complex.im_ofReal_mul, abs_mul, abs_of_pos Real.pi_pos] using
    hSin ((Real.pi : ℂ) * z)

/-- Paper: Theorem 6.3.1.1 (proof), p. 295. Once a one-coordinate increase
of the Taylor order preserves the normalized transform on its old domain,
any two orders agree on their overlap. The transforms therefore define one
holomorphic function on the union of the tubes. -/
private theorem sLocalSchwartzTor_mellinApprox_archimedean_profileBounds_continuation_glue
    [DecidableEq (InfinitePlace F)]
    (U : (InfinitePlace F → ℕ) → Set (InfinitePlace F → ℂ)) (hmono : Monotone U)
    (hopen : ∀ k, IsOpen (U k)) (hcover : ∀ z, ∃ k, z ∈ U k)
    (Q : (InfinitePlace F → ℕ) → (InfinitePlace F → ℂ) → ℂ)
    (hd : ∀ k z, z ∈ U k → DifferentiableAt ℂ (Q k) z)
    (hs : ∀ k w z, z ∈ U k → Q (k + Pi.single w 1) z = Q k z) :
    ∃ P : (InfinitePlace F → ℂ) → ℂ, Differentiable ℂ P ∧ ∀ k, EqOn P (Q k) (U k) := by
  have hadd (d : InfinitePlace F → ℕ) : ∀ k z, z ∈ U k → Q (k + d) z = Q k z := by
    induction d using Pi.single_induction with
    | zero => simp
    | add a b ha hb =>
      intro k z hz
      rw [← add_assoc, hb _ _ (hmono (by exact le_self_add) hz), ha _ _ hz]
    | single w n =>
      induction n with
      | zero => simp
      | succ n ih =>
        intro k z hz
        rw [Pi.single_add, ← add_assoc, hs _ _ _ (hmono (by exact le_self_add) hz), ih _ _ hz]
  choose k hk using hcover
  let P (z : InfinitePlace F → ℂ) := Q (k z) z
  have agree (j) : EqOn P (Q j) (U j) := by
    intro z hz
    exact (hadd j (k z) z (hk z)).symm.trans (by rw [add_comm, hadd _ j z hz])
  refine ⟨P, fun z ↦ (hd (k z) z (hk z)).congr_of_eventuallyEq ?_, agree⟩
  exact Filter.Eventually.mono ((hopen (k z)).mem_nhds (hk z)) fun _ h ↦ agree _ h

/-- Paper: Theorem 6.3.1.1 (proof), pp. 294–295. The radial Mellin transform
divided by the Mellin factors of the angular templates extends to an entire
function of the independent complex parameters, of at most exponential growth
in the imaginary directions on bounded real strips. In each coordinate the
isotypic Taylor expansion has degrees |m| + 2j. Subtracting its finite jets
exhibits the poles canceled by reciprocal gamma.
Deviation: The page estimates one place at a time; this is the joint statement in all
the places at once. The constant may depend on the function and on the strip. -/
private theorem sLocalSchwartzTor_mellinApprox_archimedean_profileBounds_continuation
    (ω : PontryaginDual (∀ w : InfinitePlace F, Metric.sphere (0 : w.Completion) 1))
    (m : InfinitePlace F → ℤ) (hp : ∀ w, w.IsReal → m w = 0 ∨ m w = 1)
    (hm : ∀ k, (ω k : ℂ) = ∏ w, (InfinitePlace.Completion.extensionEmbedding w (k w).val) ^ m w)
    (D : Logₛ → InfiniteAdeleRing F)
    (hD : ∀ t w, InfinitePlace.Completion.extensionEmbedding w (D t w) = (Real.exp (t w) : ℂ))
    (f : sLocalSchwartzTor_mellinApprox_archIsotype F ω) :
    let s (y : Logₛ) (w : InfinitePlace F) : ℂ := 1 + (y w : ℂ) * Complex.I
    ∃ P : (InfinitePlace F → ℂ) → ℂ, Differentiable ℂ P ∧
      (∀ R : ℝ, 0 ≤ R → ∃ A : ℝ, ∀ z : InfinitePlace F → ℂ,
        (∀ w, |(z w).re| ≤ R) → ‖P z‖ ≤ Real.exp (A + A * ∑ w, |(z w).im|)) ∧
      ∀ y, P (s y) = (∏ w, 2 / Complex.Gamma ((s y w + (m w).natAbs) / 2)) *
        ∫ u : Logₛ, Complex.exp (∑ w, s y w * (u w : ℂ)) * f.val (Multiplicative.ofAdd (D u)) := by
  classical
  intro s
  obtain ⟨g, hzero, hdiff, hstep, hdecay⟩ :=
    sLocalSchwartzTor_mellinApprox_archimedean_profileBounds_continuation_mixedTaylor F ω m hp hm D hD f
  let lo (k : InfinitePlace F → ℕ) (w : InfinitePlace F) : ℝ :=
    -((m w).natAbs : ℝ) - 2 * k w
  let U (k : InfinitePlace F → ℕ) := {z : InfinitePlace F → ℂ | ∀ w, lo k w < (z w).re}
  let t (k : InfinitePlace F → ℕ) (z : InfinitePlace F → ℂ) (w : InfinitePlace F) : ℂ :=
    (z w + (m w).natAbs) / 2 + k w
  let K (z : InfinitePlace F → ℂ) (u : Logₛ) := Complex.exp (∑ w, z w * (u w : ℂ))
  let M (k : InfinitePlace F → ℕ) (z : InfinitePlace F → ℂ) := ∫ u, K z u * g k u
  let Q (k : InfinitePlace F → ℕ) (z : InfinitePlace F → ℂ) :=
    (∏ w, 2 / Complex.Gamma (t k z w)) * M k z
  have monoU : Monotone U := by
    intro k j h z hz w
    have hw : (k w : ℝ) ≤ j w := by exact_mod_cast h w
    dsimp only [lo] at *
    linarith [show -((m w).natAbs : ℝ) - 2 * k w < (z w).re from hz w]
  have openU (k) : IsOpen (U k) := by
    simp only [U, ofPred_forall]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (by fun_prop)
  have box (k : InfinitePlace F → ℕ) (a b : Logₛ)
      (ha : ∀ w, lo k w < a w) (hab : a ≤ b) :=
    sLocalSchwartzTor_mellinApprox_archimedean_profileBounds_continuation_box F (g k) (lo k) a b ha hab
      (fun c hc ↦ hdecay k c (fun w ↦ by
        have h := hc w
        dsimp only [lo] at h
        linarith))
  have localM (k z) (hz : z ∈ U k) :
      MeasureTheory.Integrable (fun u ↦ K z u * g k u) ∧ DifferentiableAt ℂ (M k) z := by
    let a (w : InfinitePlace F) := (lo k w + (z w).re) / 2
    let b (w : InfinitePlace F) := (z w).re + 1
    have ha (w) : lo k w < a w := by dsimp [a]; linarith [hz w]
    have hza (w) : a w < (z w).re := by dsimp [a]; linarith [hz w]
    have hzb (w) : (z w).re < b w := lt_add_one _
    obtain ⟨B, hB, hbound⟩ := box k a b ha (fun w ↦ ((hza w).trans (hzb w)).le)
    apply sLocalSchwartzTor_mellinApprox_archimedean_profileBounds_continuation_differentiable F
      (g k) (hdiff k).continuous z {x | ∀ w, (x w).re ∈ Ioo (a w) (b w)} _ B hB
      (fun x hx ↦ hbound x (fun w ↦ Ioo_subset_Icc_self (hx w)))
    have ho : IsOpen {x : InfinitePlace F → ℂ | ∀ w, (x w).re ∈ Ioo (a w) (b w)} := by
      rw [ofPred_forall]
      exact isOpen_iInter_of_finite fun w ↦ isOpen_Ioo.preimage (by fun_prop)
    exact ho.mem_nhds (fun w ↦ ⟨hza w, hzb w⟩)
  have dQ (k z) (hz : z ∈ U k) : DifferentiableAt ℂ (Q k) z := by
    refine DifferentiableAt.mul ?_ (localM k z hz).2
    have each (w) : DifferentiableAt ℂ (fun x ↦ 2 / Complex.Gamma (t k x w)) z := by
      simp only [div_eq_mul_inv]
      exact (Complex.differentiable_one_div_Gamma.differentiableAt.comp z
        (show DifferentiableAt ℂ (fun x ↦ t k x w) z by dsimp [t]; fun_prop)).const_mul 2
    induction (Finset.univ : Finset (InfinitePlace F)) using Finset.induction_on with
    | empty => simp
    | insert w I hw ih =>
      simp only [Finset.prod_insert hw]
      exact (each w).mul ih
  have stepQ (k w z) (hz : z ∈ U k) : Q (k + Pi.single w 1) z = Q k z := by
    let j := k + Pi.single w 1
    have hj : z ∈ U j := monoU (by exact le_self_add) hz
    have hs : M j z = t k z w * M k z := by
      have h := sLocalSchwartzTor_mellinApprox_archimedean_profileBounds_continuation_parts F z w
        (((m w).natAbs : ℂ) / 2 + k w) (g k) (g j) (hdiff k) (hstep k w)
        (localM k z hz).1 (localM j z hj).1
      convert h using 2
      dsimp [t]
      ring
    have prod : (∏ i, 2 / Complex.Gamma (t j z i)) * t k z w =
        ∏ i, 2 / Complex.Gamma (t k z i) := by
      have single : (∏ i, if i = w then t k z i else 1) = t k z w := by simp
      rw [← single, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i _
      by_cases hi : i = w
      · subst i
        have he : t j z w = t k z w + 1 := by simp [t, j, add_assoc]
        simp only [ite_true, he, div_eq_mul_inv]
        rw [Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (t k z w)]
        ring
      · simp [t, j, hi]
    change (∏ i, 2 / Complex.Gamma (t j z i)) * M j z = _
    rw [hs, ← mul_assoc, prod]
  have cover (z : InfinitePlace F → ℂ) : ∃ k, z ∈ U k := by
    refine ⟨fun w ↦ ⌈|(z w).re|⌉₊ + 1, fun w ↦ ?_⟩
    dsimp [lo]
    push_cast
    linarith [Nat.le_ceil |(z w).re|, neg_abs_le (z w).re,
      (Nat.cast_nonneg (m w).natAbs : (0 : ℝ) ≤ _), abs_nonneg (z w).re]
  obtain ⟨P, hP, agree⟩ :=
    sLocalSchwartzTor_mellinApprox_archimedean_profileBounds_continuation_glue F U monoU openU cover Q dQ stepQ
  refine ⟨P, hP, ?_, fun y ↦ ?_⟩
  · intro R hR
    let n := ⌈R⌉₊ + 1
    let k (_ : InfinitePlace F) := n
    have hn : R < (n : ℝ) := by dsimp [n]; push_cast; linarith [Nat.le_ceil R]
    have ha (w) : lo k w < -R := by
      dsimp [lo, k]
      linarith [(Nat.cast_nonneg (m w).natAbs : (0 : ℝ) ≤ _)]
    obtain ⟨B, hB, hb⟩ := box k (fun _ ↦ -R) (fun _ ↦ R) ha (fun _ ↦ neg_le_self hR)
    let b (w : InfinitePlace F) : ℝ := (R + (m w).natAbs) / 2 + n
    choose C hC hΓ using fun w ↦
      sLocalSchwartzTor_mellinApprox_archimedean_profileBounds_continuation_gamma (1 / 2) (b w) (by norm_num)
    let A := (∏ w, C w) * |∫ u, B u| + Real.pi
    refine ⟨A, fun z hz ↦ ?_⟩
    have hz' (w) := abs_le.mp (hz w)
    have hM : ‖M k z‖ ≤ |∫ u, B u| := by
      refine (MeasureTheory.norm_integral_le_integral_norm _).trans
        ((MeasureTheory.integral_mono_of_nonneg (MeasureTheory.ae_of_all _ fun _ ↦ norm_nonneg _)
          hB (MeasureTheory.ae_of_all _ fun u ↦ ?_)).trans (le_abs_self _))
      exact (le_mul_of_one_le_left (norm_nonneg _) (by simp [Finset.sum_nonneg])).trans (hb z hz' u)
    have hfactor (w) : ‖2 / Complex.Gamma (t k z w)‖ ≤ C w * Real.exp (Real.pi * |(z w).im|) := by
      have hr : (t k z w).re = ((z w).re + (m w).natAbs) / 2 + n := by
        simp only [t, k, Complex.add_re, Complex.div_ofNat_re, Complex.natCast_re]
      have hh : |(t k z w).im| ≤ |(z w).im| := by
        simp only [t, Complex.add_im, Complex.div_ofNat_im, Complex.natCast_im, add_zero,
          abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith [abs_nonneg (z w).im]
      have hlow : 1 / 2 ≤ (t k z w).re := by
        rw [hr]
        have hn' : R + 1 ≤ (n : ℝ) := by dsimp [n]; push_cast; linarith [Nat.le_ceil R]
        linarith [(hz' w).1, (Nat.cast_nonneg (m w).natAbs : (0 : ℝ) ≤ _)]
      have hupp : (t k z w).re ≤ b w := by
        rw [hr]
        dsimp [b]
        linarith [(hz' w).2]
      apply (hΓ w _ ⟨hlow, hupp⟩).trans
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left hh (by positivity))) (hC w).le
    rw [agree k (fun w ↦ (ha w).trans_le (hz' w).1 : z ∈ U k)]
    simp only [Q, norm_mul, norm_prod]
    calc
      _ ≤ (∏ w, (C w * Real.exp (Real.pi * |(z w).im|))) * |∫ u, B u| := by
        exact mul_le_mul (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun w _ ↦ hfactor w))
          hM (norm_nonneg _) (Finset.prod_nonneg fun w _ ↦ mul_nonneg (hC w).le (Real.exp_pos _).le)
      _ = ((∏ w, C w) * |∫ u, B u|) * Real.exp (Real.pi * ∑ w, |(z w).im|) := by
        rw [Finset.prod_mul_distrib, ← Real.exp_sum, Finset.mul_sum]
        ring
      _ ≤ Real.exp A * Real.exp (A * ∑ w, |(z w).im|) := by
        have hprod : 0 ≤ (∏ w, C w) * |∫ u, B u| :=
          mul_nonneg (Finset.prod_nonneg fun w _ ↦ (hC w).le) (abs_nonneg _)
        gcongr
        · exact (le_add_of_nonneg_right Real.pi_pos.le).trans (by linarith [Real.add_one_le_exp A])
        · dsimp [A]; linarith
      _ = _ := (Real.exp_add ..).symm
  · have hs (w) : ((s y w).re) = 1 := by simp [s]
    have hz : s y ∈ U 0 := fun w ↦ by
      simp only [lo, Pi.zero_apply, Nat.cast_zero, mul_zero, sub_zero, hs]
      exact lt_of_le_of_lt (neg_nonpos.mpr (Nat.cast_nonneg _)) zero_lt_one
    simpa only [Q, M, K, t, Pi.zero_apply, Nat.cast_zero, add_zero, hzero] using agree 0 hz

/-- Paper: Theorem 6.3.1.1 (proof), p. 294. Multiplication by the heat
factor absorbs exponential growth in the imaginary coordinates of an entire
multiplier. Its coordinate slices are Schwartz on vertical strips and all
polynomial moments on each product of lines are absolutely integrable. -/
private theorem sLocalSchwartzTor_mellinApprox_archimedean_profileBounds_regularize
    [DecidableEq (InfinitePlace F)] (P : (InfinitePlace F → ℂ) → ℂ) (hP : Differentiable ℂ P)
    (hgrowth : ∀ R : ℝ, 0 ≤ R → ∃ A : ℝ, ∀ z : InfinitePlace F → ℂ,
      (∀ w, |(z w).re| ≤ R) → ‖P z‖ ≤ Real.exp (A + A * ∑ w, |(z w).im|))
    (ε : ℝ) (hε : 0 < ε) :
    let H (z : InfinitePlace F → ℂ) := Complex.exp (ε * ∑ w, z w ^ 2) * P z
    Continuous H ∧ (∀ (w : InfinitePlace F) (z : InfinitePlace F → ℂ),
      SchwartzOnVerticalStrips (fun s ↦ H (Function.update z w s))) ∧
      ∀ (c : Logₛ) (n : ℕ), MeasureTheory.Integrable (fun y : Logₛ ↦
        ‖y‖ ^ n * ‖H (fun w ↦ c w + y w * Complex.I)‖) := by
  intro H
  have hd : Differentiable ℂ H := by dsimp [H]; fun_prop
  let im (z : InfinitePlace F → ℂ) : Logₛ := fun w ↦ (z w).im
  have decay (R : ℝ) (hR : 0 ≤ R) (n : ℕ) : ∃ B > (0 : ℝ), ∀ z : InfinitePlace F → ℂ,
      (∀ w, |(z w).re| ≤ R) → (1 + ‖im z‖) ^ n * ‖H z‖ ≤ B := by
    obtain ⟨A, hA⟩ := hgrowth R hR
    let T := ε * R ^ 2 + (1 + A) ^ 2 / (4 * ε)
    refine ⟨n.factorial * Real.exp (1 + A + ∑ _ : InfinitePlace F, T), by positivity, fun z hz ↦ ?_⟩
    have hy : ‖im z‖ ≤ ∑ w, |(z w).im| := (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun w ↦
      Finset.single_le_sum (fun j _ ↦ abs_nonneg ((z j).im)) (Finset.mem_univ w)
    have hterm (w : InfinitePlace F) :
        |(z w).im| + ε * ((z w).re ^ 2 - (z w).im ^ 2) + A * |(z w).im| ≤ T := by
      have hr : (z w).re ^ 2 ≤ R ^ 2 := (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) (hz w) 2)
      dsimp only [T]
      have hs : (1 + A) * |(z w).im| - ε * (z w).im ^ 2 ≤ (1 + A) ^ 2 / (4 * ε) := by
        apply (le_div_iff₀ (by positivity : 0 < 4 * ε)).mpr
        rw [← sq_abs (z w).im]
        nlinarith only [sq_nonneg (2 * ε * |(z w).im| - (1 + A))]
      linarith [mul_le_mul_of_nonneg_left hr hε.le]
    have hr : (↑ε * ∑ w, z w ^ 2 : ℂ).re = ∑ w, ε * ((z w).re ^ 2 - (z w).im ^ 2) := by
      simp [Complex.mul_re, Complex.re_sum, pow_two, Finset.mul_sum]
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun w _ ↦ hterm w
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    have hp := (div_le_iff₀ (by positivity : (0 : ℝ) < n.factorial)).mp
      (Real.pow_div_factorial_le_exp (1 + ‖im z‖) (by positivity) n)
    rw [show ‖H z‖ = Real.exp ((↑ε * ∑ w, z w ^ 2 : ℂ).re) * ‖P z‖ from
      (norm_mul _ _).trans (congrArg (· * ‖P z‖) (Complex.norm_exp _)), hr]
    calc
      _ ≤ (Real.exp (1 + ‖im z‖) * n.factorial) *
          (Real.exp (∑ w, ε * ((z w).re ^ 2 - (z w).im ^ 2)) *
          Real.exp (A + A * ∑ w, |(z w).im|)) := by gcongr; exact hA z hz
      _ = n.factorial * Real.exp (1 + ‖im z‖ + (∑ w, ε * ((z w).re ^ 2 - (z w).im ^ 2)) +
          (A + A * ∑ w, |(z w).im|)) := by simp only [Real.exp_add]; ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Real.exp_le_exp.mpr
        rw [← Finset.mul_sum]
        linarith
  refine ⟨hd.continuous, ?_, ?_⟩
  · intro i z
    have du : Differentiable ℂ (Function.update z i) := by
      apply differentiable_pi.mpr
      intro w
      by_cases hw : w = i
      · subst w; simp only [Function.update_self]; exact differentiable_id
      · simp only [Function.update_of_ne hw]; exact differentiable_const _
    have d := hd.comp du
    refine ⟨d, fun a b hab ↦ ⟨hab, d.differentiableOn, ?_⟩⟩
    intro δ hδ _ n _
    let R := max ‖z‖ (max |a| |b|)
    obtain ⟨C, hC, hb⟩ := decay R ((norm_nonneg _).trans (le_max_left ..)) n
    refine ⟨C, hC, ?_⟩
    have ht : Filter.Tendsto (abs : ℝ → ℝ) (Filter.comap abs Filter.atTop) Filter.atTop := Filter.tendsto_comap
    filter_upwards [ht.eventually (Filter.eventually_ge_atTop 1)] with y hy
    intro σ hσ
    let u := Function.update z i ((σ : ℂ) + y * Complex.I)
    have hu : ∀ w, |(u w).re| ≤ R := by
      intro w
      by_cases hw : w = i
      · subst w
        simp only [u, Function.update_self, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re,
          Complex.ofReal_im, neg_zero, add_zero]
        exact (abs_le_max_abs_abs (show a ≤ σ by linarith [hσ.1]) (show σ ≤ b by linarith [hσ.2])).trans (le_max_right ..)
      · rw [show u w = z w from Function.update_of_ne hw _ _]
        exact (Complex.abs_re_le_norm _).trans ((norm_le_pi_norm z w).trans (le_max_left ..))
    have hyu : |y| ≤ ‖im u‖ := by
      simpa [im, u, Real.norm_eq_abs] using norm_le_pi_norm (im u) i
    apply (le_div_iff₀ (pow_pos (by linarith : 0 < |y|) _)).mpr
    rw [mul_comm]
    apply le_trans _ (hb u hu)
    gcongr
    linarith
  · intro c n
    let d := Module.finrank ℝ Logₛ + 1
    obtain ⟨C, hC, hb⟩ := decay ‖c‖ (norm_nonneg _) (n+d)
    have hi := integrable_one_add_norm (E := Logₛ) (μ := MeasureTheory.volume) (r := (d : ℝ))
      (by dsimp only [d]; exact_mod_cast Nat.lt_succ_self _)
    apply (hi.const_mul C).mono'
    · apply Continuous.aestronglyMeasurable
      exact (continuous_norm.pow _).mul ((hd.continuous.comp
        (continuous_pi fun w ↦ continuous_const.add
          ((Complex.continuous_ofReal.comp (continuous_apply w)).mul continuous_const))).norm)
    filter_upwards with y
    let z (w : InfinitePlace F) : ℂ := c w + y w * Complex.I
    have hz : ∀ w, |(z w).re| ≤ ‖c‖ := fun w ↦ by
      simpa [z, Real.norm_eq_abs] using norm_le_pi_norm c w
    have he : im z = y := by funext w; simp [im, z]
    have hb' := hb z hz
    rw [he, pow_add] at hb'
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _)),
      Real.rpow_neg (by positivity : 0 ≤ 1 + ‖y‖), Real.rpow_natCast, ← div_eq_mul_inv,
      le_div_iff₀ (pow_pos (by positivity) _)]
    calc
      _ ≤ ((1 + ‖y‖) ^ n * ‖H z‖) * (1 + ‖y‖) ^ d := by gcongr; linarith
      _ ≤ C := by rwa [mul_right_comm]

/-- Paper: Theorem 6.3.1.1 (proof), p. 294. For the angular Gaussian template,
take degree 0 or 1 for even or odd real parity and |k| for complex circle weight k.
The regularized inverse Mellin integral on the lines Re s = 1
is a log profile. Shifting the contours after cancellation of the Taylor poles
gives the exponential bounds on all mixed derivatives. -/
private theorem sLocalSchwartzTor_mellinApprox_archimedean_profileBounds
    (ω : PontryaginDual (∀ w : InfinitePlace F, Metric.sphere (0 : w.Completion) 1))
    (D : Logₛ → InfiniteAdeleRing F)
    (hD : ∀ t w, InfinitePlace.Completion.extensionEmbedding w (D t w) = (Real.exp (t w) : ℂ)) :
    let X := sLocalSchwartzTor_mellinApprox_archIsotype F ω
    let s (y : Logₛ) (w : InfinitePlace F) : ℂ := 1 + (y w : ℂ) * Complex.I
    let pairing (y t : Logₛ) := Complex.exp (∑ w, s y w * (t w : ℂ))
    let radialMellin (f : X) (y : Logₛ) :=
      ∫ u, pairing y u * f.val (Multiplicative.ofAdd (D u))
    let profile (l : InfinitePlace F → ℕ) (ε : ℝ) (f : X) (t : Logₛ) :=
      (∫ y, pairing y (-t) * (∏ w, 2 * Complex.exp (ε * s y w ^ 2) /
        Complex.Gamma ((s y w + l w) / 2)) * radialMellin f y) /
        (2 * (Real.pi : ℂ)) ^ Fintype.card (InfinitePlace F)
    ∃ (l : InfinitePlace F → ℕ) (ψ : X),
      (∀ t, ψ.val (Multiplicative.ofAdd (D t)) =
        ∏ w, ((Real.exp (t w) ^ l w * Real.exp (-(Real.exp (t w))^2) : ℝ) : ℂ)) ∧
      ∀ ε : ℝ, 0 < ε → ∀ f : X, profile l ε f ∈ sLocalSchwartzTor_logProfiles F := by
  classical
  intro X s pairing radialMellin profile
  obtain ⟨m, hp, hm⟩ := sLocalSchwartzTor_mellinApprox_archimedean_profileBounds_weights F ω
  let l (w : InfinitePlace F) := (m w).natAbs
  obtain ⟨ψ, hψ⟩ := sLocalSchwartzTor_mellinApprox_archimedean_profileBounds_template F ω m hm D hD
  refine ⟨l, ψ, hψ, fun ε hε f ↦ ?_⟩
  obtain ⟨P, hP, hg, hline⟩ :=
    sLocalSchwartzTor_mellinApprox_archimedean_profileBounds_continuation F ω m hp hm D hD f
  let H (z : InfinitePlace F → ℂ) := Complex.exp (ε * ∑ w, z w ^ 2) * P z
  obtain ⟨hc, hs, hmom⟩ :=
    sLocalSchwartzTor_mellinApprox_archimedean_profileBounds_regularize F P hP hg ε hε
  have hH (y : Logₛ) : H (s y) =
      (∏ w, 2 * Complex.exp (ε * s y w ^ 2) / Complex.Gamma ((s y w + l w) / 2)) * radialMellin f y := by
    change Complex.exp _ * P (s y) = _
    rw [hline, Finset.mul_sum, Complex.exp_sum, ← mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    exact Finset.prod_congr rfl fun w _ ↦ by dsimp only [s, l]; ring
  have hinv := sLocalSchwartzTor_mellinApprox_archimedean_profileBounds_inverse F H hc hs hmom
  let B := (2 * (Real.pi : ℂ)) ^ Fintype.card (InfinitePlace F)
  have he : profile l ε f = B⁻¹ • (fun t : Logₛ ↦ ∫ y : Logₛ, pairing y (-t) * H (s y)) := by
    funext t
    change (_ / B) = B⁻¹ * _
    rw [div_eq_inv_mul]
    apply congrArg (B⁻¹ * ·)
    exact MeasureTheory.integral_congr_ae (MeasureTheory.ae_of_all _ fun y ↦ by
      change (_ * _) * _ = pairing y (-t) * H (s y)
      rw [hH, mul_assoc])
  exact he ▸ (sLocalSchwartzTor_logProfiles F).smul_mem B⁻¹ hinv

omit [NumberField F] in
/-- Paper: Theorem 6.3.1.1 (proof), p. 295. Two Schwartz vectors on the
same angular character agree if they agree on the positive log radii.
Polar decomposition gives equality on tuples of nonzero coordinates,
and continuity extends it to their closure. -/
private theorem sLocalSchwartzTor_mellinApprox_archimedean_radial_ext
    (ω : PontryaginDual (∀ w : InfinitePlace F, Metric.sphere (0 : w.Completion) 1))
    (D : Logₛ → InfiniteAdeleRing F)
    (hD : ∀ t w, InfinitePlace.Completion.extensionEmbedding w (D t w) = (Real.exp (t w) : ℂ))
    (f g : sLocalSchwartzTor_mellinApprox_archIsotype F ω) :
    f = g ↔ ∀ t, f.val (Multiplicative.ofAdd (D t)) = g.val (Multiplicative.ofAdd (D t)) := by
  refine ⟨fun e _ ↦ e ▸ rfl, fun he ↦ ?_⟩
  have hd (w : InfinitePlace F) : Dense ({0}ᶜ : Set w.Completion) := by
    by_cases hw : w.IsReal
    · let e := InfinitePlace.Completion.isometryEquivRealOfIsReal hw
      refine ((dense_compl_singleton (0 : ℝ)).preimage e.toHomeomorph.isOpenMap).mono ?_
      intro x hx hzero
      exact hx ((congrArg e hzero).trans (map_zero (InfinitePlace.Completion.ringEquivRealOfIsReal hw)))
    · have hc := InfinitePlace.not_isReal_iff_isComplex.mp hw
      let e := InfinitePlace.Completion.isometryEquivComplexOfIsComplex hc
      refine ((dense_compl_singleton (0 : ℂ)).preimage e.toHomeomorph.isOpenMap).mono ?_
      intro x hx hzero
      exact hx ((congrArg e hzero).trans (map_zero (InfinitePlace.Completion.ringEquivComplexOfIsComplex hc)))
  have hall := dense_pi univ (fun w _ ↦ hd w)
  apply Subtype.ext
  apply Subtype.ext
  apply funext
  intro x
  apply congrFun (Continuous.ext_on hall ((schwartzBruhat_continuous f.val).comp continuous_ofAdd)
    ((schwartzBruhat_continuous g.val).comp continuous_ofAdd) ?_) x.toAdd
  intro y hy
  let v : Logₛ := fun w ↦ Real.log ‖y w‖
  have hn (w : InfinitePlace F) : ‖D v w‖ = ‖y w‖ := by
    rw [← (InfinitePlace.Completion.isometry_extensionEmbedding w).norm_map_of_map_zero (map_zero _),
      hD, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.exp_log (norm_pos_iff.mpr (hy w (mem_univ w)))]
  let k (w : InfinitePlace F) : Metric.sphere (0 : w.Completion) 1 :=
    ⟨y w / D v w, mem_sphere_zero_iff_norm.mpr (by rw [norm_div, hn, div_self
      (norm_ne_zero_iff.mpr (hy w (mem_univ w)))])⟩
  have hky : (fun w ↦ (k w).val * D v w) = y := by
    funext w
    exact div_mul_cancel₀ _ (norm_ne_zero_iff.mp ((hn w).trans_ne (norm_ne_zero_iff.mpr (hy w (mem_univ w)))))
  exact hky ▸ (f.property k (D v)).trans ((congrArg ((ω k : ℂ) * ·) (he v)).trans (g.property k (D v)).symm)

/-- Paper: Theorem 6.3.1.1 (proof), p. 295. The Mellin integral of one
radial template on a positive vertical line is half a gamma factor. -/
private theorem sLocalSchwartzTor_mellinApprox_archimedean_scalarInversion_template
    (z : ℂ) (hz : 0 < z.re) (n : ℕ) :
    (∫ t : ℝ, Complex.exp (z * t) * ((Real.exp t ^ n * Real.exp (-(Real.exp t)^2) : ℝ) : ℂ)) =
      Complex.Gamma ((z + n) / 2) / 2 := by
  have hz' : 0 < ((z + n) / 2).re := by simp; positivity
  have h := mellin_comp_rpow (fun r : ℝ ↦ (Real.exp (-r) : ℂ)) (z + n) 2
  simp only [Real.rpow_two, Complex.ofReal_ofNat, abs_of_pos (zero_lt_two : (0 : ℝ) < 2),
    ← Complex.GammaIntegral_eq_mellin, ← Complex.Gamma_eq_integral hz'] at h
  rw [mellin, ← MeasureTheory.integral_comp_exp] at h
  convert h using 1
  · apply MeasureTheory.integral_congr_ae
    filter_upwards with t
    rw [Complex.real_smul, smul_eq_mul, Complex.cpow_def_of_ne_zero
      (Complex.ofReal_ne_zero.mpr (Real.exp_pos t).ne'), ← Complex.ofReal_log (Real.exp_pos t).le,
      Real.log_exp, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_exp,
      ← Complex.exp_nat_mul, ← mul_assoc, ← Complex.exp_add, ← mul_assoc, ← Complex.exp_add]
    congr 2; ring
  · simp [Complex.real_smul, div_eq_mul_inv, mul_comm]

/-- Paper: Theorem 6.3.1.1 (proof), p. 295. The normalized heat kernel at
one place has exponential moment exp(εs²) after the substitution t = √ε w. -/
private theorem sLocalSchwartzTor_mellinApprox_archimedean_scalarInversion_gaussian
    (z : ℂ) (ε : ℝ) (hε : 0 < ε) :
    (∫ t : ℝ, Complex.exp (z * ((Real.sqrt ε * t : ℝ) : ℂ)) *
      ((Real.exp (-t^2 / 4) / Real.sqrt (4 * Real.pi) : ℝ) : ℂ)) =
      Complex.exp (ε * z ^ 2) := by
  have hd : (Real.sqrt (4 * Real.pi) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : Real.sqrt (4 * Real.pi) ≠ 0)
  have hs : (Real.sqrt (4 * Real.pi) : ℂ) = (4 * (Real.pi : ℂ)) ^ (1 / 2 : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]
    push_cast
    rfl
  have hsq : (Real.sqrt ε : ℂ) ^ 2 = ε := by exact_mod_cast Real.sq_sqrt hε.le
  calc
    _ = (∫ t : ℝ, Complex.exp ((-1/4 : ℂ) * t^2 + (z * Real.sqrt ε) * t + 0)) /
        (Real.sqrt (4 * Real.pi) : ℂ) := by
      rw [← MeasureTheory.integral_div]
      apply MeasureTheory.integral_congr_ae
      filter_upwards with t
      rw [Complex.ofReal_div, mul_div_assoc', Complex.ofReal_exp, ← Complex.exp_add]
      push_cast
      ring_nf
    _ = _ := by
      rw [integral_cexp_quadratic (by norm_num : (-1/4 : ℂ).re < 0),
        show (Real.pi : ℂ) / -(-1/4) = 4 * Real.pi by ring,
        show (0 : ℂ) - (z * Real.sqrt ε)^2 / (4 * (-1/4)) = ε * z^2 by
          rw [mul_pow, hsq]; ring, ← hs, mul_div_cancel_left₀ _ hd]

/-- Paper: Theorem 6.3.1.1 (proof), p. 294. On the line Re s = 1 the
reciprocal gamma factor grows at most exponentially in the frequency.
For integral template degrees, reflection and the gamma recurrence suffice. -/
private theorem sLocalSchwartzTor_mellinApprox_archimedean_scalarInversion_reciprocal
    (n : ℕ) :
    let z (y : ℝ) := (1 + (y : ℂ) * Complex.I + n) / 2
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y, ‖(Complex.Gamma (z y))⁻¹‖ ≤ C * Real.exp (Real.pi * |y|) := by
  intro z
  have hc : Continuous (fun y ↦ (Complex.Gamma (z y))⁻¹) :=
    Complex.differentiable_one_div_Gamma.continuous.comp (by dsimp [z]; fun_prop)
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (-2 : ℝ)) (b := 2)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max B 1, le_trans zero_le_one (le_max_right ..), fun y ↦ ?_⟩
  have he : 1 ≤ Real.exp (Real.pi * |y|) := Real.one_le_exp (by positivity)
  by_cases hy : |y| ≤ 2
  · exact (hB y (abs_le.mp hy)).trans ((le_max_left B 1).trans (le_mul_of_one_le_right (by positivity) he))
  have him : (z y).im = y / 2 := by simp [z]
  have hshift (j : ℕ) : ‖Complex.Gamma (1 - z y)‖ ≤ ‖Complex.Gamma (1 - z y + j)‖ := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.cast_succ, ← add_assoc]
      apply ih.trans (Complex.norm_Gamma_le_norm_Gamma_add_one (le_trans ?_ (Complex.abs_im_le_norm _)))
      simp only [Complex.add_im, Complex.sub_im, Complex.one_im, zero_sub, Complex.natCast_im,
        add_zero, abs_neg, him, abs_div, abs_of_pos (zero_lt_two : 0 < (2 : ℝ))]
      linarith
  have hreflect : 1 - z y + n = (starRingEnd ℂ) (z y) := by
    apply Complex.ext
    · rw [Complex.conj_re]; simp [z]; ring
    · rw [Complex.conj_im]; simp [z]
  have hG := hshift n
  rw [hreflect, Complex.Gamma_conj, Complex.norm_conj] at hG
  have hG₁ : Complex.Gamma (1 - z y) ≠ 0 := Complex.Gamma_ne_zero fun m hm ↦ by
    have hm' := congrArg Complex.im hm
    simp [him] at hm'
    simp [hm'] at hy
  have hsin (w : ℂ) : ‖Complex.sin w‖ ≤ Real.exp |w.im| := by
    have ht := norm_sub_le (Complex.exp (-w * Complex.I)) (Complex.exp (w * Complex.I))
    have hs := congrArg (fun a : ℂ ↦ ‖a‖) (Complex.two_sin w)
    simp only [norm_mul, Complex.norm_I, mul_one] at hs
    norm_num [Complex.norm_exp, Complex.mul_re] at hs ht
    linarith [Real.exp_le_exp.mpr (le_abs_self w.im), Real.exp_le_exp.mpr (neg_le_abs w.im)]
  have hsq : ‖(Complex.Gamma (z y))⁻¹‖ ^ 2 ≤ Real.exp (Real.pi * |y|) := calc
    _ ≤ ‖(Complex.Gamma (z y) * Complex.Gamma (1 - z y))⁻¹‖ := by
      rw [sq, mul_inv, norm_mul, norm_inv, norm_inv]
      gcongr
    _ = ‖Complex.sin ((Real.pi : ℂ) * z y)‖ / Real.pi := by
      rw [Complex.Gamma_mul_Gamma_one_sub, inv_div, norm_div, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le]
    _ ≤ Real.exp |((Real.pi : ℂ) * z y).im| :=
      (div_le_self (norm_nonneg _) (by linarith [Real.pi_gt_three])).trans (hsin _)
    _ ≤ _ := by
      rw [Complex.im_ofReal_mul, abs_mul, abs_of_pos Real.pi_pos, him, abs_div]
      gcongr; norm_num
  apply le_trans _ (le_mul_of_one_le_left (Real.exp_pos _).le (le_max_right B 1))
  nlinarith [sq_nonneg (‖(Complex.Gamma (z y))⁻¹‖ - 1)]

/-- Paper: Theorem 6.3.1.1 (proof), p. 294. The heat multiplier divided
by the template's Mellin transform is continuous and absolutely integrable
in the frequency of each place. -/
private theorem sLocalSchwartzTor_mellinApprox_archimedean_scalarInversion_multiplier
    (n : ℕ) (ε : ℝ) (hε : 0 < ε) :
    let s (y : ℝ) := 1 + (y : ℂ) * Complex.I
    let m (y : ℝ) := 2 * Complex.exp (ε * s y ^ 2) / Complex.Gamma ((s y + n) / 2)
    Continuous m ∧ MeasureTheory.Integrable m := by
  intro s m
  have hc : Continuous m := by
    dsimp only [m, s, div_eq_mul_inv]
    apply Continuous.mul (by fun_prop)
    exact Complex.differentiable_one_div_Gamma.continuous.comp (by fun_prop)
  refine ⟨hc, ?_⟩
  obtain ⟨C, hC, hΓ⟩ := sLocalSchwartzTor_mellinApprox_archimedean_scalarInversion_reciprocal n
  let A := Real.pi ^ 2 / (2 * ε)
  refine ((integrable_exp_neg_mul_sq (show 0 < ε / 2 by positivity)).const_mul
    (2 * C * Real.exp (ε + A))).mono' hc.aestronglyMeasurable (.of_forall fun y ↦ ?_)
  have hre : ((ε : ℂ) * s y ^ 2).re = ε * (1 - y^2) := by simp [s, sq, Complex.mul_re]
  have hlin : Real.pi * |y| ≤ ε / 2 * y ^ 2 + A := by
    dsimp [A]
    rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity : 0 < 2 * ε)]
    nlinarith [sq_nonneg (ε * |y| - Real.pi), sq_abs y,
      show ε ^ 2 * |y| ^ 2 = ε ^ 2 * y ^ 2 by rw [sq_abs]]
  calc
    ‖m y‖ ≤ 2 * Real.exp (ε * (1 - y^2)) * (C * Real.exp (Real.pi * |y|)) := by
      dsimp only [m]
      rw [div_eq_mul_inv, norm_mul, norm_mul, Complex.norm_two, Complex.norm_exp, hre]
      exact mul_le_mul_of_nonneg_left (hΓ y) (by positivity)
    _ ≤ _ := by
      rw [show 2 * Real.exp (ε * (1 - y^2)) * (C * Real.exp (Real.pi * |y|)) =
        2 * C * Real.exp (ε * (1 - y^2) + Real.pi * |y|) by rw [Real.exp_add]; ring,
        mul_assoc (2 * C), ← Real.exp_add]
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      linarith

open MeasureTheory in
/-- Paper: Theorem 6.3.1.1 (proof), p. 295. The product of the one-dimensional
densities exp(−|tᵥ|) is an integrable majorant in log coordinates. -/
private theorem sLocalSchwartzTor_mellinApprox_archimedean_scalarInversion_ofDecay
    (ι : Type u) [Fintype ι] (g : (ι → ℝ) → ℂ) (hc : Continuous g)
    (C : ℝ) (hC : ∀ t, Real.exp (∑ w, |t w|) * ‖g t‖ ≤ C) : Integrable g := by
  have h : Integrable (fun r : ℝ ↦ Real.exp (-|r|)) := by
    by_contra he
    have eq := integral_comp_abs (f := fun r ↦ Real.exp (-r))
    rw [integral_undef he, integral_exp_neg_Ioi_zero] at eq
    norm_num at eq
  refine ((Integrable.fintype_prod (fun _ : ι ↦ h)).const_mul C).mono' hc.aestronglyMeasurable
    (.of_forall fun t ↦ ?_)
  rw [← Real.exp_sum, Finset.sum_neg_distrib, Real.exp_neg, ← div_eq_mul_inv,
    le_div_iff₀ (Real.exp_pos _), mul_comm]
  exact hC t

/-- Paper: Theorem 6.3.1.1 (proof), p. 295. A log profile is integrable both
before and after weighting by exp(∑ tᵥ) on the inversion line. -/
private theorem sLocalSchwartzTor_mellinApprox_archimedean_scalarInversion_logIntegrable
    (h : sLocalSchwartzTor_logProfiles F) (a : ℝ) (ha : |a| ≤ 1) :
    MeasureTheory.Integrable (fun t ↦ Complex.exp ((a * ∑ w, t w : ℝ) : ℂ) * h.val t) := by
  let d := Fintype.card (InfinitePlace F)
  obtain ⟨C, hC⟩ := h.property.2 (2 * d) 0
  apply sLocalSchwartzTor_mellinApprox_archimedean_scalarInversion_ofDecay _ _
    ((by fun_prop : Continuous fun t : Logₛ ↦ Complex.exp ((a * ∑ w, t w : ℝ) : ℂ)).mul h.property.1.continuous) C
  intro t
  rw [Pi.mul_apply, norm_mul, Complex.norm_exp, Complex.ofReal_re, ← mul_assoc, ← Real.exp_add]
  apply (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _)).trans
    (by simpa only [norm_iteratedFDeriv_zero] using hC t)
  have hsum : ∑ w, |t w| ≤ (d : ℝ) * ‖t‖ := by
    simpa [d] using Finset.sum_le_sum (s := Finset.univ) (fun (w : InfinitePlace F) _ ↦
      (show |t w| ≤ ‖t‖ from norm_le_pi_norm t w))
  have h₁ : a * ∑ w, t w ≤ ∑ w, |t w| := calc
    _ ≤ |a| * |∑ w, t w| := (le_abs_self _).trans_eq (abs_mul ..)
    _ ≤ 1 * ∑ w, |t w| := mul_le_mul ha (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _) zero_le_one
    _ = _ := one_mul _
  push_cast
  linarith

open scoped Classical in
/-- Paper: Theorem 6.3.1.1 (proof), p. 295. A Schwartz function restricted
to the positive radii is continuous and bounded. After weighting by exp(∑ tᵥ)
it is integrable: the Schwartz bound of order twice the number of places
controls the product of the squares of all radii greater than one. -/
private theorem sLocalSchwartzTor_mellinApprox_archimedean_scalarInversion_radial
    (D : Logₛ → InfiniteAdeleRing F)
    (hD : ∀ t w, InfinitePlace.Completion.extensionEmbedding w (D t w) = (Real.exp (t w) : ℂ))
    (f : SchwartzBruhat (Multiplicative (InfiniteAdeleRing F))) :
    let g (t : Logₛ) := f (Multiplicative.ofAdd (D t))
    Continuous g ∧ (∃ C : ℝ, ∀ t, ‖g t‖ ≤ C) ∧
      MeasureTheory.Integrable (fun t ↦ Complex.exp ((∑ w, t w : ℝ) : ℂ) * g t) := by
  intro g
  let M := InfiniteAdeleRing.ringEquiv_mixedSpace F
  obtain ⟨J, hJ⟩ := archimedeanSchwartzBruhat_equiv (F := F)
  have heval (t) : g t = (J.symm f) (M (D t)) := by
    rw [← hJ]; simp [g]
  have hcD : Continuous D := continuous_pi fun w ↦
    (InfinitePlace.Completion.isometry_extensionEmbedding w).isEmbedding.continuous_iff.mpr <|
      (Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_apply w))).congr
        (fun t ↦ (hD t w).symm)
  have hc : Continuous g := (schwartzBruhat_continuous f).comp (continuous_ofAdd.comp hcD)
  refine ⟨hc, ⟨_, fun t ↦ (heval t) ▸ SchwartzMap.norm_le_seminorm ℂ (J.symm f) _⟩, ?_⟩
  have hcoord (t : Logₛ) (w : InfinitePlace F) : Real.exp (t w) ≤ ‖M (D t)‖ := by
    by_cases hw : w.IsReal
    · let i : {w : InfinitePlace F // w.IsReal} := ⟨w, hw⟩
      have he : (M (D t)).1 i = Real.exp (t w) := by
        apply Complex.ofReal_injective
        exact (InfinitePlace.Completion.extensionEmbeddingOfIsReal_apply hw _).trans (hD t w)
      simpa only [he, Real.norm_of_nonneg (Real.exp_pos _).le] using
        (norm_le_pi_norm (M (D t)).1 i).trans (norm_fst_le _)
    · let i : {w : InfinitePlace F // w.IsComplex} := ⟨w, InfinitePlace.not_isReal_iff_isComplex.mp hw⟩
      have he : (M (D t)).2 i = (Real.exp (t w) : ℂ) := hD t w
      simpa only [he, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le] using
        (norm_le_pi_norm (M (D t)).2 i).trans (norm_snd_le _)
  let k := 2 * Fintype.card (InfinitePlace F)
  apply sLocalSchwartzTor_mellinApprox_archimedean_scalarInversion_ofDecay _ _
    ((by fun_prop : Continuous fun t : Logₛ ↦ Complex.exp ((∑ w, t w : ℝ) : ℂ)).mul hc)
  intro t
  have hp (w : InfinitePlace F) : Real.exp (|t w| + t w) ≤ (1 + ‖M (D t)‖)^2 := by
    rcases le_total 0 (t w) with hw | hw
    · rw [abs_of_nonneg hw, Real.exp_add, ← sq]
      gcongr
      linarith [hcoord t w]
    · rw [abs_of_nonpos hw, neg_add_cancel, Real.exp_zero]
      nlinarith [norm_nonneg (M (D t)), sq_nonneg ‖M (D t)‖]
  rw [Pi.mul_apply, norm_mul, Complex.norm_exp, Complex.ofReal_re, ← mul_assoc, ← Real.exp_add,
    ← Finset.sum_add_distrib, Real.exp_sum, heval]
  have hprod := Finset.prod_le_prod₀ (fun (w : InfinitePlace F) _ ↦ (Real.exp_pos (|t w| + t w)).le)
    (fun w (_ : w ∈ Finset.univ) ↦ hp w)
  rw [Finset.prod_const, Finset.card_univ, ← pow_mul] at hprod
  exact (mul_le_mul_of_nonneg_right hprod (norm_nonneg _)).trans
    (by simpa only [norm_iteratedFDeriv_zero] using
      SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (k, 0)) le_rfl le_rfl (J.symm f) (M (D t)))

open MeasureTheory in
/-- Paper: Theorem 6.3.1.1 (proof), p. 295. The real part of the Mellin
exponent is independent of frequency. Absolute convergence at frequency zero
gives continuity and a uniform bound on the whole line. -/
private theorem sLocalSchwartzTor_mellinApprox_archimedean_scalarInversion_transform
    (ι : Type u) [Fintype ι] (g : (ι → ℝ) → ℂ) (hg : Continuous g)
    (hi : Integrable (fun t ↦ Complex.exp ((∑ w, t w : ℝ) : ℂ) * g t)) :
    let P (y t : ι → ℝ) := Complex.exp (∑ w, (1 + (y w : ℂ) * Complex.I) * (t w : ℂ))
    let M (y : ι → ℝ) := ∫ t, P y t * g t
    (∀ y, Integrable (fun t ↦ P y t * g t)) ∧ Continuous M ∧ ∃ C : ℝ, ∀ y, ‖M y‖ ≤ C := by
  intro P M
  let b (t : ι → ℝ) := ‖Complex.exp ((∑ w, t w : ℝ) : ℂ) * g t‖
  have hn (y t) : ‖P y t * g t‖ = b t := by
    simp [P, b, Complex.norm_exp, Complex.mul_re]
  have hm (y) : AEStronglyMeasurable (fun t ↦ P y t * g t) volume := by dsimp [P]; fun_prop
  exact ⟨fun y ↦ hi.norm.mono' (hm y) (.of_forall fun t ↦ (hn y t).le),
    continuous_of_dominated hm (fun y ↦ .of_forall fun t ↦ (hn y t).le) hi.norm
      (.of_forall fun t ↦ by dsimp [P]; fun_prop), ∫ t, b t, fun y ↦
      (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (.of_forall (hn y)))⟩

open MeasureTheory in
/-- Paper: Theorem 6.3.1.1 (proof), p. 295. Taking the product over places
gives the Mellin multipliers of synthesis and heat averaging. -/
private theorem sLocalSchwartzTor_mellinApprox_archimedean_scalarInversion_products
    (ι : Type u) [Fintype ι] (s : ι → ℂ) (hs : ∀ i, 0 < (s i).re)
    (l : ι → ℕ) (ε : ℝ) (hε : 0 < ε) :
    let P (t : ι → ℝ) := Complex.exp (∑ w, s w * (t w : ℂ))
    let T (t : ι → ℝ) := ∏ w, ((Real.exp (t w) ^ l w * Real.exp (-(Real.exp (t w))^2) : ℝ) : ℂ)
    let K (t : ι → ℝ) := ∏ w, Real.exp (-(t w)^2 / 4) / Real.sqrt (4 * Real.pi)
    (∫ t, P t * T t) = (∏ w, Complex.Gamma ((s w + l w) / 2) / 2) ∧
      (∫ t, P (Real.sqrt ε • t) * (K t : ℂ)) = ∏ w, Complex.exp (ε * s w ^ 2) := by
  intro P T K
  constructor
  · simp only [P, T, Complex.exp_sum, ← Finset.prod_mul_distrib]
    rw [integral_fintype_prod_volume_eq_prod (fun w (t : ℝ) ↦ Complex.exp (s w * t) *
      ((Real.exp t ^ l w * Real.exp (-(Real.exp t)^2) : ℝ) : ℂ))]
    exact Finset.prod_congr rfl fun w _ ↦
      sLocalSchwartzTor_mellinApprox_archimedean_scalarInversion_template (s w) (hs w) (l w)
  · simp only [P, K, Complex.ofReal_prod, Complex.exp_sum, ← Finset.prod_mul_distrib,
      Pi.smul_apply, smul_eq_mul]
    rw [integral_fintype_prod_volume_eq_prod (fun w (t : ℝ) ↦ Complex.exp (s w * ((Real.sqrt ε * t : ℝ) : ℂ)) *
      ((Real.exp (-t^2 / 4) / Real.sqrt (4 * Real.pi) : ℝ) : ℂ))]
    exact Finset.prod_congr rfl fun w _ ↦
      sLocalSchwartzTor_mellinApprox_archimedean_scalarInversion_gaussian (s w) ε hε

/-- Paper: Theorem 6.3.1.1 (proof), p. 295. In product Lebesgue coordinates,
the inverse transform for angular frequency carries a factor (2π)⁻¹ per
coordinate. For continuous integrable functions the two formulas are equivalent. -/
private theorem sLocalSchwartzTor_mellinApprox_archimedean_scalarInversion_fourier
    (ι : Type u) [Fintype ι] (a b : (ι → ℝ) → ℂ)
    (ha : Continuous a) (hia : MeasureTheory.Integrable a)
    (hb : Continuous b) (hib : MeasureTheory.Integrable b) :
    let phase (y x : ι → ℝ) := Complex.exp (((∑ i, x i * y i : ℝ) : ℂ) * Complex.I)
    (∀ y, (∫ x, phase y x * a x) = b y) ↔
      ∀ x, a x = (∫ y, phase (-x) y * b y) / (2 * (Real.pi : ℂ)) ^ Fintype.card ι := by
  intro phase
  let c := 2 * Real.pi
  have hc : 0 < c := mul_pos two_pos Real.pi_pos
  let E := EuclideanSpace ℝ ι
  let A (x : E) := a (WithLp.ofLp x)
  let B (v : E) := b (c • WithLp.ofLp v)
  let e := MeasurableEquiv.toLp 2 (ι → ℝ)
  have hiA : MeasureTheory.Integrable A :=
    ((PiLp.volume_preserving_ofLp ι).integrable_comp_emb e.symm.measurableEmbedding).mpr hia
  have hiB : MeasureTheory.Integrable B :=
    ((PiLp.volume_preserving_ofLp ι).integrable_comp_emb e.symm.measurableEmbedding).mpr
      (hib.comp_smul hc.ne')
  have hcA : Continuous A := ha.comp (PiLp.continuous_ofLp 2 _)
  have hcB : Continuous B := hb.comp ((PiLp.continuous_ofLp 2 (fun _ : ι ↦ ℝ)).const_smul c)
  have dot (x : ι → ℝ) (v : E) :
      inner ℝ (WithLp.toLp 2 x) v = ∑ i, x i * v i := by
    simp [PiLp.inner_apply, RCLike.inner_apply, mul_comm]
  have forward (v : E) : FourierTransformInv.fourierInv A v =
      ∫ x, phase (c • WithLp.ofLp v) x * a x := by
    rw [Real.fourierInv_eq', ← (PiLp.volume_preserving_toLp ι).integral_comp e.measurableEmbedding]
    apply MeasureTheory.integral_congr_ae
    filter_upwards with x
    simp only [dot, smul_eq_mul, A, phase, Pi.smul_apply]
    congr 3
    dsimp only [c, smul_eq_mul]
    rw [Finset.mul_sum]
    exact congrArg Complex.ofReal (Finset.sum_congr rfl fun _ _ ↦ by ring)
  have backward (x : ι → ℝ) : FourierTransform.fourier B (WithLp.toLp 2 x) =
      (∫ y, phase (-x) y * b y) / (2 * (Real.pi : ℂ)) ^ Fintype.card ι := by
    rw [Real.fourier_eq', ← (PiLp.volume_preserving_toLp ι).integral_comp e.measurableEmbedding]
    calc
      _ = ∫ y, phase (-x) (c • y) * b (c • y) := by
        apply MeasureTheory.integral_congr_ae
        filter_upwards with y
        simp only [dot, smul_eq_mul, B, phase, Pi.smul_apply, Pi.neg_apply]
        congr 3
        dsimp only [c, smul_eq_mul]
        rw [Finset.mul_sum]
        exact congrArg Complex.ofReal (Finset.sum_congr rfl fun _ _ ↦ by ring)
      _ = _ := by
        rw [MeasureTheory.Measure.integral_comp_smul_of_nonneg MeasureTheory.volume
          (fun y ↦ phase (-x) y * b y) c (hR := hc.le), Module.finrank_pi, Complex.real_smul]
        push_cast
        simp [c, div_eq_mul_inv, mul_comm]
  have hinv : (FourierTransformInv.fourierInv A = B) ↔ A = FourierTransform.fourier B := by
    constructor
    · intro he
      have hi : MeasureTheory.Integrable (FourierTransform.fourier A) := by
        have hi := hiB.comp_neg
        rw [← he] at hi
        simpa only [Real.fourierInv_eq_fourier_neg, neg_neg] using hi
      exact (hcA.fourier_fourierInv_eq hiA hi).symm.trans (congrArg FourierTransform.fourier he)
    · intro he
      rw [he] at hiA ⊢
      exact hcB.fourierInv_fourier_eq hiB hiA
  constructor
  · intro h x
    exact (congrFun (hinv.mp (funext fun v ↦ (forward v).trans (h _))) (WithLp.toLp 2 x)).trans (backward x)
  · intro h y
    have hAB : A = FourierTransform.fourier B :=
      funext fun x ↦ (h (WithLp.ofLp x)).trans (backward _).symm
    let v := WithLp.toLp 2 (c⁻¹ • y)
    have ecy : c • WithLp.ofLp v = y := by simp [v, smul_smul, hc.ne']
    rw [← ecy, ← forward]
    exact congrFun (hinv.mpr hAB) v

/-- Paper: Theorem 6.3.1.1 (proof), p. 295. Multiplying a log profile by
exp(∑ tᵥ) converts Mellin inversion on Re s = 1 into Fourier inversion. -/
private theorem sLocalSchwartzTor_mellinApprox_archimedean_scalarInversion_line
    (ι : Type u) [Fintype ι] (g q : (ι → ℝ) → ℂ)
    (hg : Continuous g)
    (hi : MeasureTheory.Integrable (fun x ↦ Complex.exp ((∑ i, x i : ℝ) : ℂ) * g x))
    (hq : Continuous q) (hiq : MeasureTheory.Integrable q) :
    let P (y x : ι → ℝ) := Complex.exp (∑ i, (1 + (y i : ℂ) * Complex.I) * (x i : ℂ))
    (∀ y, (∫ x, P y x * g x) = q y) ↔
      ∀ x, g x = (∫ y, P y (-x) * q y) / (2 * (Real.pi : ℂ)) ^ Fintype.card ι := by
  intro P
  let W (x : ι → ℝ) := Complex.exp ((∑ i, x i : ℝ) : ℂ)
  let phase (y x : ι → ℝ) := Complex.exp (((∑ i, x i * y i : ℝ) : ℂ) * Complex.I)
  have hP (y x) : P y x = phase y x * W x := by
    dsimp only [P, phase, W]
    rw [← Complex.exp_add, Complex.ofReal_sum, Complex.ofReal_sum, Finset.sum_mul,
      ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by push_cast; ring
  have hneg (y x) : P y (-x) = (W x)⁻¹ * phase (-x) y := by
    rw [hP]
    simp only [W, phase, Pi.neg_apply, neg_mul, mul_neg, Finset.sum_neg_distrib,
      Complex.ofReal_neg, Complex.exp_neg]
    rw [mul_comm]
    simp only [mul_comm (y _) (x _)]
  have hforward (y) : (∫ x, P y x * g x) = ∫ x, phase y x * (W x * g x) := by
    simp only [hP, mul_assoc]
  have hback (x) : (∫ y, P y (-x) * q y) = (W x)⁻¹ * ∫ y, phase (-x) y * q y := by
    simp only [hneg, mul_assoc, MeasureTheory.integral_const_mul]
  simp only [hforward, hback]
  refine (sLocalSchwartzTor_mellinApprox_archimedean_scalarInversion_fourier ι
    (fun x ↦ W x * g x) q (by dsimp [W]; fun_prop) hi hq hiq).trans ?_
  apply forall_congr'
  intro x
  rw [mul_div_assoc]
  exact (eq_inv_mul_iff_mul_eq₀ (Complex.exp_ne_zero _)).symm

open MeasureTheory in
/-- Paper: Theorem 6.3.1.1 (proof), p. 295. The Mellin transform of an
average of translates factors into the exponential moment of the translation
kernel and the Mellin transform of the input. -/
private theorem sLocalSchwartzTor_mellinApprox_archimedean_scalarInversion_fubini
    (ι : Type u) [Fintype ι] (P k g : (ι → ℝ) → ℂ) (r : ℝ)
    (hP : ∀ u v, P (u + v) = P u * P v)
    (hcP : Continuous P) (hck : Continuous k) (hcg : Continuous g)
    (hk : Integrable (fun v ↦ P (r • v) * k v)) (hg : Integrable (fun v ↦ P v * g v)) :
    let avg (u : ι → ℝ) := ∫ t, k t * g (u - r • t)
    Integrable (fun u ↦ P u * avg u) ∧
      (∫ u, P u * avg u) = (∫ t, P (r • t) * k t) * ∫ u, P u * g u := by
  intro avg
  let A (t : ι → ℝ) := P (r • t) * k t
  let B (u : ι → ℝ) := P u * g u
  let J (p : (ι → ℝ) × (ι → ℝ)) := A p.2 * B (p.1 - r • p.2)
  have hj : Integrable J (volume.prod volume) := by
    apply (integrable_prod_iff' (f := J) (by dsimp [J, A, B]; fun_prop)).mpr
    refine ⟨.of_forall fun t ↦ (hg.comp_sub_right (r • t)).const_mul (A t), ?_⟩
    simpa only [J, norm_mul, integral_const_mul, integral_sub_right_eq_self (fun u ↦ ‖B u‖)]
      using (show Integrable (fun t ↦ ‖A t‖ * ∫ u, ‖B u‖) from hk.norm.mul_const _)
  have hinner (u) : P u * avg u = ∫ t, J (u,t) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with t
    have hu := hP (u - r • t) (r • t)
    rw [sub_add_cancel] at hu
    dsimp only [J, A, B]
    rw [hu]
    ring
  simp only [hinner]
  refine ⟨hj.integral_prod_left, (integral_integral_swap hj).trans ?_⟩
  simp only [J, integral_const_mul, integral_sub_right_eq_self B, integral_mul_const, A, B]

open MeasureTheory in
/-- Paper: Theorem 6.3.1.1 (proof), p. 295. Equality of the radial Mellin
transforms on the line gives pointwise equality of the two continuous averages. -/
private theorem sLocalSchwartzTor_mellinApprox_archimedean_scalarInversion_unique
    (ι : Type u) [Fintype ι] (a b : (ι → ℝ) → ℂ) (ha : Continuous a) (hb : Continuous b) :
    let P (y t : ι → ℝ) := Complex.exp (∑ w, (1 + (y w : ℂ) * Complex.I) * (t w : ℂ))
    (∀ y, Integrable (fun u ↦ P y u * a u)) → (∀ y, Integrable (fun u ↦ P y u * b u)) →
    ((∀ u, a u = b u) ↔ ∀ y, (∫ u, P y u * a u) = ∫ u, P y u * b u) := by
  intro P hia hib
  refine ⟨fun h y ↦ by rw [funext h], fun h u ↦ ?_⟩
  have hi : Integrable (fun t ↦ Complex.exp ((∑ i, t i : ℝ) : ℂ) * (a t - b t)) := by
    simpa [P, Complex.ofReal_sum, mul_sub] using (hia 0).sub' (hib 0)
  have hz (y) : (∫ t, P y t * (a t - b t)) = 0 := by
    simp only [mul_sub, integral_sub (hia y) (hib y), h y, sub_self]
  have e := (sLocalSchwartzTor_mellinApprox_archimedean_scalarInversion_line ι
    (fun t ↦ a t - b t) (fun _ ↦ 0) (ha.sub hb) hi continuous_const (by simp)).mp hz u
  exact sub_eq_zero.mp (by simpa only [mul_zero, integral_zero, zero_div] using e)

/-- Paper: Theorem 6.3.1.1 (proof), p. 295. An integrable kernel acting by
log translations on a bounded continuous function gives a continuous average. -/
private theorem sLocalSchwartzTor_mellinApprox_archimedean_scalarInversion_continuousAverage
    (ι : Type u) [Fintype ι] (k g : (ι → ℝ) → ℂ) (r : ℝ)
    (hk : MeasureTheory.Integrable k) (hc : Continuous g) (C : ℝ) (hg : ∀ u, ‖g u‖ ≤ C) :
    Continuous (fun u ↦ ∫ t, k t * g (u - r • t)) :=
  MeasureTheory.continuous_of_dominated
    (fun u ↦ hk.aestronglyMeasurable.mul ((hc.comp (by fun_prop)).aestronglyMeasurable))
    (fun u ↦ .of_forall fun t ↦ (norm_mul ..).trans_le (mul_le_mul_of_nonneg_left (hg _) (norm_nonneg (k t))))
    (hk.norm.mul_const C) (.of_forall fun t ↦ continuous_const.mul (hc.comp (by fun_prop)))

/-- Paper: Theorem 6.3.1.1 (proof), p. 295. On positive log radii, convolution
against the product of the radial Gaussian templates gives the heat average
exactly when the input equals the scalar inverse Mellin integral on Re s = 1.
Fubini gives the product of gamma factors there, and Fourier inversion on
that line identifies the profile. -/
private theorem sLocalSchwartzTor_mellinApprox_archimedean_scalarInversion
    (ω : PontryaginDual (∀ w : InfinitePlace F, Metric.sphere (0 : w.Completion) 1))
    (D : Logₛ → InfiniteAdeleRing F)
    (hD : ∀ t w, InfinitePlace.Completion.extensionEmbedding w (D t w) = (Real.exp (t w) : ℂ))
    (K : Logₛ → ℝ)
    (hK : ∀ t, K t = ∏ w, Real.exp (-(t w)^2 / 4) / Real.sqrt (4 * Real.pi))
    (l : InfinitePlace F → ℕ) :
    let X := sLocalSchwartzTor_mellinApprox_archIsotype F ω
    let template (t : Logₛ) := ∏ w, ((Real.exp (t w) ^ l w * Real.exp (-(Real.exp (t w))^2) : ℝ) : ℂ)
    let s (y : Logₛ) (w : InfinitePlace F) : ℂ := 1 + (y w : ℂ) * Complex.I
    let pairing (y t : Logₛ) := Complex.exp (∑ w, s y w * (t w : ℂ))
    let radialMellin (f : X) (y : Logₛ) :=
      ∫ u, pairing y u * f.val (Multiplicative.ofAdd (D u))
    let profile (l : InfinitePlace F → ℕ) (ε : ℝ) (f : X) (t : Logₛ) :=
      (∫ y, pairing y (-t) * (∏ w, 2 * Complex.exp (ε * s y w ^ 2) /
        Complex.Gamma ((s y w + l w) / 2)) * radialMellin f y) /
        (2 * (Real.pi : ℂ)) ^ Fintype.card (InfinitePlace F)
    ∀ (ε : ℝ), 0 < ε → ∀ (f : X) (h : sLocalSchwartzTor_logProfiles F),
      (∀ u, (∫ t, h.val t * template (u - t)) =
        ∫ t, (K t : ℂ) * f.val (Multiplicative.ofAdd (D (u - Real.sqrt ε • t)))) ↔
      h.val = profile l ε f := by
  classical
  intro X template s pairing radialMellin profile ε hε f h
  let g (u : Logₛ) := f.val (Multiplicative.ofAdd (D u))
  let synth (u : Logₛ) := ∫ t, h.val t * template (u - t)
  let heat (u : Logₛ) := ∫ t, (K t : ℂ) * g (u - Real.sqrt ε • t)
  let M (a : Logₛ → ℂ) (y : Logₛ) := ∫ t, pairing y t * a t
  let T (y : Logₛ) := ∏ w, Complex.Gamma ((s y w + l w) / 2) / 2
  let H (y : Logₛ) := ∏ w, Complex.exp (ε * s y w ^ 2)
  let m (w : InfinitePlace F) (v : ℝ) :=
    2 * Complex.exp (ε * (1 + (v : ℂ) * Complex.I) ^ 2) / Complex.Gamma ((1 + (v : ℂ) * Complex.I + l w) / 2)
  let q (y : Logₛ) := (∏ w, m w (y w)) * M g y
  have hg := sLocalSchwartzTor_mellinApprox_archimedean_scalarInversion_radial F D hD f.val
  obtain ⟨hcg, ⟨Cg, hCg⟩, hig⟩ := hg
  obtain ⟨hMg, hcMg, B, hB⟩ := sLocalSchwartzTor_mellinApprox_archimedean_scalarInversion_transform
    _ g hcg hig
  have hwh := sLocalSchwartzTor_mellinApprox_archimedean_scalarInversion_logIntegrable F h 1 (by norm_num)
  simp only [one_mul] at hwh
  have hch := h.property.1.continuous
  have hMh := (sLocalSchwartzTor_mellinApprox_archimedean_scalarInversion_transform
    _ h.val hch hwh).1
  have hih : MeasureTheory.Integrable h.val := by
    simpa using sLocalSchwartzTor_mellinApprox_archimedean_scalarInversion_logIntegrable F h 0 (by norm_num)
  obtain ⟨hcK, _, hiK, _⟩ := sLocalSchwartzTor_mellinApprox_archimedean_gaussian F K hK
  have hct : Continuous template := by dsimp [template]; fun_prop
  have htemp (t : Logₛ) : ‖template t‖ ≤ ∏ w, Real.exp ((l w : ℝ)^2) := by
    dsimp only [template]
    rw [norm_prod]
    apply Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
    intro w _
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), ← Real.exp_nat_mul, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hx : t w ≤ Real.exp (t w) := by linarith [Real.add_one_le_exp (t w)]
    nlinarith [mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (l w) : (0 : ℝ) ≤ _),
      sq_nonneg ((l w : ℝ) - Real.exp (t w)), sq_nonneg (l w : ℝ), sq_nonneg (Real.exp (t w))]
  have hcs : Continuous synth := by
    simpa only [one_smul] using sLocalSchwartzTor_mellinApprox_archimedean_scalarInversion_continuousAverage
      _ h.val template 1 hih hct _ htemp
  have hca : Continuous heat :=
    sLocalSchwartzTor_mellinApprox_archimedean_scalarInversion_continuousAverage _
      (fun t ↦ (K t : ℂ)) g _ hiK.ofReal hcg Cg hCg
  have hT₀ (y : Logₛ) (w : InfinitePlace F) : Complex.Gamma ((s y w + l w) / 2) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp [s]; positivity)
  have hT (y : Logₛ) : T y ≠ 0 := Finset.prod_ne_zero_iff.mpr fun w _ ↦ div_ne_zero (hT₀ y w) two_ne_zero
  have hH (y : Logₛ) : H y ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Complex.exp_ne_zero _
  have hprod (y : Logₛ) : M template y = T y ∧
      (∫ t, pairing y (Real.sqrt ε • t) * (K t : ℂ)) = H y := by
    simpa only [funext hK] using sLocalSchwartzTor_mellinApprox_archimedean_scalarInversion_products
      _ (s y) (fun w ↦ by simp [s]) l ε hε
  have hmul (y u v : Logₛ) : pairing y (u + v) = pairing y u * pairing y v := by
    simp only [pairing, Pi.add_apply, Complex.ofReal_add, mul_add, Finset.sum_add_distrib, Complex.exp_add]
  have hcP (y : Logₛ) : Continuous (pairing y) := by dsimp [pairing]; fun_prop
  have hsynth (y : Logₛ) : MeasureTheory.Integrable (fun u ↦ pairing y u * synth u) ∧
      M synth y = M h.val y * T y := by
    have ht := MeasureTheory.Integrable.of_integral_ne_zero ((hprod y).1.trans_ne (hT y))
    simpa only [one_smul, ← (hprod y).1] using
      sLocalSchwartzTor_mellinApprox_archimedean_scalarInversion_fubini _ (pairing y)
        h.val template 1 (hmul y) (hcP y) hch hct (by simpa using hMh y) ht
  have hheat (y : Logₛ) : MeasureTheory.Integrable (fun u ↦ pairing y u * heat u) ∧
      M heat y = H y * M g y := by
    have hk := MeasureTheory.Integrable.of_integral_ne_zero ((hprod y).2.trans_ne (hH y))
    simpa only [← (hprod y).2] using sLocalSchwartzTor_mellinApprox_archimedean_scalarInversion_fubini
      _ (pairing y) (fun t ↦ (K t : ℂ)) g (Real.sqrt ε) (hmul y) (hcP y)
      (Complex.continuous_ofReal.comp hcK) hcg hk (hMg y)
  have hm (w) : Continuous (m w) ∧ MeasureTheory.Integrable (m w) :=
    sLocalSchwartzTor_mellinApprox_archimedean_scalarInversion_multiplier (l w) ε hε
  have hcq : Continuous q :=
    (continuous_finsetProd _ fun w _ ↦ (hm w).1.comp (continuous_apply w)).mul hcMg
  have hiq : MeasureTheory.Integrable q :=
    (MeasureTheory.Integrable.fintype_prod fun w ↦ (hm w).2).mul_bdd hcMg.aestronglyMeasurable
      (.of_forall hB)
  have cancel (y : Logₛ) : q y * T y = H y * M g y := by
    dsimp only [q, T, H]
    rw [mul_right_comm, ← Finset.prod_mul_distrib]
    congr 1
    apply Finset.prod_congr rfl
    intro w _
    change (2 * Complex.exp (ε * s y w ^ 2) / Complex.Gamma ((s y w + l w) / 2)) * _ = _
    field_simp [hT₀ y w]
  change (∀ u, synth u = heat u) ↔ _
  refine (sLocalSchwartzTor_mellinApprox_archimedean_scalarInversion_unique _ synth heat
    hcs hca (fun y ↦ (hsynth y).1) (fun y ↦ (hheat y).1)).trans ?_
  change (∀ y, M synth y = M heat y) ↔ _
  simp only [fun y ↦ (hsynth y).2, fun y ↦ (hheat y).2, ← cancel,
    mul_left_inj' (hT _)]
  refine (sLocalSchwartzTor_mellinApprox_archimedean_scalarInversion_line _
    h.val q hch hwh hcq hiq).trans ?_
  rw [funext_iff]
  simp only [profile, radialMellin, q, M, m, g, pairing, s, mul_assoc]


/-- Paper: Theorem 6.3.1.1 (proof), p. 295. Translating the synthesis integral
by the log radii of an idele gives its pullback. The angular component acts
on the template by the prescribed character. -/
private theorem sLocalSchwartzTor_mellinApprox_archimedean_synthesis_translate
    (ω : PontryaginDual (∀ w : InfinitePlace F, Metric.sphere (0 : w.Completion) 1))
    (D : Logₛ → InfiniteAdeleRing F)
    (hD : ∀ t w, InfinitePlace.Completion.extensionEmbedding w (D t w) = (Real.exp (t w) : ℂ))
    (ψ : sLocalSchwartzTor_mellinApprox_archIsotype F ω)
    (b : sLocalSchwartzTor_logProfiles F →ₗ[ℂ] sLocalSchwartzTor_mellinApprox_archIsotype F ω)
    (hb : ∀ h x, (b h).val (Multiplicative.ofAdd x) =
      ∫ t, h.val t * ψ.val (Multiplicative.ofAdd (D (-t) * x)))
    (g : (InfiniteAdeleRing F)ˣ) (h : sLocalSchwartzTor_logProfiles F) :
    let k := sLocalSchwartzTor_mellinApprox_archAngle F g
    let v : Logₛ := fun w ↦ Real.log ‖g.val w‖
    b ((ω k : ℂ) • (sLocalSchwartzTor_logTranslate F v h)) =
      sLocalSchwartzTor_mellinApprox_pullback F ω g (b h) := by
  intro k v
  have hpolar (w : InfinitePlace F) (t : Logₛ) :
      (k w).val * D (-t) w = D (-(t + v)) w * g.val w := by
    let ev := Units.map (Pi.evalRingHom InfinitePlace.Completion w).toMonoidHom
    let rad := Units.map (nnNormHom (α := w.Completion)).toMonoidHom (ev g)
    have hk : (k w).val = ((ev g / infinitePlaceRealPower F w 1 rad : w.Completionˣ) : w.Completion) := rfl
    rw [hk, Units.val_div_eq_div_val]
    apply (InfinitePlace.Completion.extensionEmbedding w).injective
    have hg : 0 < ‖g.val w‖ := norm_pos_iff.mpr (ev g).ne_zero
    simp only [map_mul, map_div₀, infinitePlaceRealPower_apply F w 1 rad, Real.rpow_one, hD, Pi.neg_apply,
      Pi.add_apply, neg_add_rev, Real.exp_add, Real.exp_neg, Real.exp_log hg,
      Complex.ofReal_mul, Complex.ofReal_inv, v]
    change InfinitePlace.Completion.extensionEmbedding w (g.val w) / (‖g.val w‖ : ℂ) * _ = _
    ring
  apply Subtype.ext
  apply Subtype.ext
  funext x
  change (b _).val (Multiplicative.ofAdd x.toAdd) =
    schwartzBruhatUnitTranslate g⁻¹ (b h).val (Multiplicative.ofAdd x.toAdd)
  rw [schwartzBruhatUnitTranslate_apply, inv_inv, hb, hb]
  change (∫ t : Logₛ, ((ω k : ℂ) * h.val (t + v)) * ψ.val (Multiplicative.ofAdd (D (-t) * x.toAdd))) =
    ∫ t : Logₛ, h.val t * ψ.val (Multiplicative.ofAdd (D (-t) * (g.val * x.toAdd)))
  rw [← MeasureTheory.integral_add_right_eq_self
    (fun t : Logₛ ↦ h.val t * ψ.val (Multiplicative.ofAdd (D (-t) * (g.val * x.toAdd)))) v]
  apply MeasureTheory.integral_congr_ae
  filter_upwards with t
  have he := ψ.property k (D (-t) * x.toAdd)
  have hx : (fun w ↦ (k w).val * ((D (-t) * x.toAdd) w)) = D (-(t + v)) * (g.val * x.toAdd) := by
    funext w
    exact (mul_assoc (k w).val (D (-t) w) (x.toAdd w)).symm.trans
      ((congrArg (· * x.toAdd w) (hpolar w t)).trans (mul_assoc _ _ _))
  rw [hx] at he
  rw [he]
  ring

/-- Paper: Theorem 6.3.1.1 (proof), p. 295. On the given angular character there
are equivariant linear maps through log profiles whose composites converge pointwise
in the Schwartz topology. Forward pullback acts by the log translation times the
value of the character on the angular component.
Deviation: This is the consequence of the printed continuous Mellin analysis and
Gaussian synthesis used by the bar argument. Taking ε = 1/(m+1) supplies the sequence. -/
private theorem sLocalSchwartzTor_mellinApprox_archimedean
    (ω : PontryaginDual (∀ w : InfinitePlace F, Metric.sphere (0 : w.Completion) 1)) :
    let X := sLocalSchwartzTor_mellinApprox_archIsotype F ω
    let Y := sLocalSchwartzTor_logProfiles F
    let R := sLocalSchwartzTor_mellinApprox_pullback F ω
    let κ := (MonoidHom.ofClass ω).comp (sLocalSchwartzTor_mellinApprox_archAngle F)
    ∃ (a : ℕ → (X →ₗ[ℂ] Y)) (b : Y →ₗ[ℂ] X),
      let T (g : (InfiniteAdeleRing F)ˣ) := (κ g : ℂ) •
        sLocalSchwartzTor_logTranslate F (fun w ↦ Real.log ‖g.val w‖)
      (∀ m g f, a m (R g f) = T g (a m f)) ∧
      (∀ g h, b (T g h) = R g (b h)) ∧
      ∀ f : X, Filter.Tendsto (fun m ↦ b (a m f)) Filter.atTop (nhds f) := by
  let X := sLocalSchwartzTor_mellinApprox_archIsotype F ω
  let Y := sLocalSchwartzTor_logProfiles F
  let R := sLocalSchwartzTor_mellinApprox_pullback F ω
  let pos := Real.expOrderIso.toHomeomorph.trans (Nonneg.unitsHomeomorphPos ℝ).symm
  let D (t : Logₛ) : InfiniteAdeleRing F := fun w ↦ (infinitePlaceRealPower F w 1 (pos (t w))).val
  have hD (t : Logₛ) (w : InfinitePlace F) :
      InfinitePlace.Completion.extensionEmbedding w (D t w) = (Real.exp (t w) : ℂ) := by
    exact (infinitePlaceRealPower_apply F w 1 (pos (t w))).trans
      (congrArg Complex.ofReal (Real.rpow_one (Real.exp (t w))))
  let K (t : Logₛ) : ℝ := ∏ w, Real.exp (-(t w)^2 / 4) / Real.sqrt (4 * Real.pi)
  obtain ⟨l, ψ, hψ, hmem⟩ := sLocalSchwartzTor_mellinApprox_archimedean_profileBounds F ω D hD
  have hsub (v u : Logₛ) : D (-v) * D u = D (u - v) := by
    funext w
    apply (InfinitePlace.Completion.extensionEmbedding w).injective
    change InfinitePlace.Completion.extensionEmbedding w (D (-v) w * D u w) = _
    rw [map_mul, hD, hD, hD, Pi.neg_apply, Pi.sub_apply, sub_eq_add_neg, add_comm (u w),
      Real.exp_add, Complex.ofReal_mul]
  obtain ⟨b, hb⟩ := sLocalSchwartzTor_mellinApprox_archimedean_synthesis F ω D hD ψ
  obtain ⟨H, hH, hlim⟩ := sLocalSchwartzTor_mellinApprox_archimedean_heat F ω D hD K (fun _ ↦ rfl)
  have lift (m : ℕ) (f : X) : ∃! h : Y, b h = H m f := by
    let ε := 1 / (m + 1 : ℝ)
    have hε : 0 < ε := by dsimp [ε]; positivity
    let h₀ : Y := ⟨_, hmem ε hε f⟩
    have hcrit (h : Y) : b h = H m f ↔ h.val = h₀.val := by
      refine (sLocalSchwartzTor_mellinApprox_archimedean_radial_ext F ω D hD _ _).trans ?_
      simp only [hb, hH, hsub, hψ]
      exact sLocalSchwartzTor_mellinApprox_archimedean_scalarInversion F ω D hD K (fun _ ↦ rfl) l ε hε f h
    exact ⟨h₀, (hcrit h₀).mpr rfl, fun h he ↦ Subtype.ext ((hcrit h).mp he)⟩
  choose a ha using fun m f ↦ (lift m f).exists
  have unique (m : ℕ) (f : X) (h : Y) (he : b h = H m f) : a m f = h :=
    (lift m f).unique (ha m f) he
  let A (m : ℕ) : X →ₗ[ℂ] Y :=
    { toFun := a m
      map_add' := fun f f' ↦ unique _ _ _ (by rw [map_add, ha, ha, map_add])
      map_smul' := fun c f ↦ unique _ _ _ (by simp only [map_smul, ha, RingHom.id_apply]) }
  have hR (g : (InfiniteAdeleRing F)ˣ) (f : X) (x : InfiniteAdeleRing F) :
      (R g f).val (Multiplicative.ofAdd x) = f.val (Multiplicative.ofAdd (g.val * x)) := by
    change schwartzBruhatUnitTranslate g⁻¹ f.val _ = _
    rw [schwartzBruhatUnitTranslate_apply, inv_inv]
  have hcomm (m : ℕ) (g : (InfiniteAdeleRing F)ˣ) (f : X) : R g (H m f) = H m (R g f) := by
    apply Subtype.ext
    apply Subtype.ext
    funext x
    change (R g (H m f)).val (Multiplicative.ofAdd x.toAdd) = (H m (R g f)).val (Multiplicative.ofAdd x.toAdd)
    simp only [hR, hH, mul_left_comm (g.val)]
  have hT := sLocalSchwartzTor_mellinApprox_archimedean_synthesis_translate F ω D hD ψ b hb
  refine ⟨A, b, fun m g f ↦ unique m (R g f) _ ?_, hT, fun f ↦ ?_⟩
  · exact (hT g (a m f)).trans ((congrArg (R g) (ha m f)).trans (hcomm m g f))
  · simpa only [show ∀ m, b (A m f) = H m f from fun m ↦ ha m f] using hlim f

/-- Paper: Theorem 6.3.1.1 (proof), p. 295. Restrict the archimedean maps to
ordinary units. The twist on log profiles is the product of the archimedean
angular character with the scalar of the finite template. -/
private theorem sLocalSchwartzTor_mellinApprox_ordinaryMaps
    (ω : PontryaginDual (∀ w : InfinitePlace F, Metric.sphere (0 : w.Completion) 1))
    (η : Hₛ →* Circle) :
    let V := Rep.of (sLocalSchwartzTor_mellinApprox_archRep F S ω η)
    let κ := (MonoidHom.ofClass ω).comp (sLocalSchwartzTor_mellinApprox_archAngle F)
    let χ := η * κ.comp (sLocalSchwartzTor_mellinApprox_archEmbedding F S)
    ∃ (a : ℕ → (V ⟶ sLocalSchwartzTor_logRep F S χ))
      (b : sLocalSchwartzTor_logRep F S χ ⟶ V),
      ∀ f : sLocalSchwartzTor_mellinApprox_archIsotype F ω,
        Filter.Tendsto (fun m ↦ b.hom ((a m).hom f)) Filter.atTop
          (nhds (X := sLocalSchwartzTor_mellinApprox_archIsotype F ω) f) := by
  let κ := (MonoidHom.ofClass ω).comp (sLocalSchwartzTor_mellinApprox_archAngle F)
  obtain ⟨a, b, ha, hb, ht⟩ := sLocalSchwartzTor_mellinApprox_archimedean F ω
  let v := sLocalSchwartzTor_mellinApprox_archEmbedding F S
  let χ := η * κ.comp v
  let R := sLocalSchwartzTor_mellinApprox_pullback F ω
  let T (g : Hₛ) := sLocalSchwartzTor_logTranslate F (fun w ↦ Real.log ‖(v g).val w‖)
  have hv (g : Hₛ) (w : InfinitePlace F) : ‖(v g).val w‖ = w (g.val.val.val : F) := by
    change ‖algebraMap F (InfiniteAdeleRing F) (g.val.val.val : F) w‖ = _
    rw [InfiniteAdeleRing.algebraMap_apply]
    exact AbsoluteValue.Completion.norm_coe ((WithAbs.equiv w.1).symm (g.val.val.val : F))
  let V := Rep.of (sLocalSchwartzTor_mellinApprox_archRep F S ω η)
  let W := sLocalSchwartzTor_logRep F S χ
  have hW (g : Hₛ) (h : sLocalSchwartzTor_logProfiles F) :
      W.ρ g h = (η g : ℂ) • ((κ (v g) : ℂ) • T g h) := by
    change (χ g : ℂ) • sLocalSchwartzTor_logTranslate F _ h = _
    simp only [χ, MonoidHom.mul_apply, MonoidHom.comp_apply, Circle.coe_mul, smul_smul, T, hv]
  have hV (g : Hₛ) (f : sLocalSchwartzTor_mellinApprox_archIsotype F ω) :
      V.ρ g f = (η g : ℂ) • R (v g) f := rfl
  let A (m : ℕ) : V ⟶ W := Rep.ofHom ⟨(a m).restrictScalars (ULift.{u} ℂ), fun g ↦ by
    apply LinearMap.ext
    intro f
    change a m (V.ρ g f) = W.ρ g (a m f)
    rw [hV, hW, map_smul, ha]
    rfl⟩
  let B : W ⟶ V := Rep.ofHom ⟨b.restrictScalars (ULift.{u} ℂ), fun g ↦ by
    apply LinearMap.ext
    intro h
    change b (W.ρ g h) = V.ρ g (b h)
    rw [hV, hW, map_smul]
    exact congrArg ((η g : ℂ) • ·) (hb (v g) h)⟩
  exact ⟨A, B, ht⟩

/-- Paper: Theorem 6.3.1.1 (proof), p. 296. Ordinary units already have
valuation zero at every finite place, so their finite components lie on the unit spheres. -/
private def sLocalSchwartzTor_mellinApprox_finiteAngles : Hₛ →*
    (∀ v : S, Metric.sphere (0 : v.val.adicCompletion F) 1) := by
  refine MonoidHom.pi fun v ↦ ?_
  let toFinite := (MonoidHom.snd (InfiniteAdeleRing F) ((v : S) → v.val.adicCompletion F)).comp
    (Units.coeHom (SAdeleRing F S))
  let ev := (Pi.evalMonoidHom _ v).comp (toFinite.comp ((sUnitEmbedding F S).comp (Hₛ).subtype))
  refine ev.codRestrict (Submonoid.unitSphere (v.val.adicCompletion F)) fun g ↦ ?_
  apply mem_sphere_zero_iff_norm.mpr
  change ‖((g.val.val.val : F) : v.val.adicCompletion F)‖ = 1
  apply Valued.toNormedField.norm_eq_one_iff.mpr
  rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
  let e := (S : Set (HeightOneSpectrum (𝓞 F))).unitEquivUnitsInteger F
  have ho := congrArg Multiplicative.toAdd (congrFun g.property v)
  change (sUnitOrders F S S (e.symm g.val) v).toAdd = 0 at ho
  rw [sUnitOrders_apply, neg_eq_zero] at ho
  have hne := (e.symm g.val).val.ne_zero
  change v.val.valuation F ((e.symm g.val).val : F) = 1
  rw [← WithZero.exp_log ((map_ne_zero (v.val.valuation F)).mpr hne), ho, WithZero.exp_zero]

/-- Paper: Theorem 6.3.1.1 (proof), p. 295. Divide each finite component by
the uniformizer to its order. The resulting unit-sphere components form a
homomorphism, which on the valuation kernel is the ordinary finite embedding. -/
private theorem sLocalSchwartzTor_mellinApprox_finiteOrbits_unitParts :
    let σ := (sUnitOrders F S S).comp
      ((S : Set (HeightOneSpectrum (𝓞 F))).unitEquivUnitsInteger F).symm.toMonoidHom
    ∃ (π : ∀ v : S, (v.val.adicCompletion F)ˣ)
      (k : Γₛ →* (∀ v : S, Metric.sphere (0 : v.val.adicCompletion F) 1)),
      (∀ v, Valued.v (π v).val = WithZero.exp (-1 : ℤ)) ∧
      (∀ g v, (sUnitEmbedding F S g).val.2 v = (k g v).val * (π v).val ^ (σ g v).toAdd) ∧
      ∀ h : Hₛ, k h.val = sLocalSchwartzTor_mellinApprox_finiteAngles F S h := by
  intro σ
  have unif (v : S) : ∃ p : (v.val.adicCompletion F)ˣ, Valued.v p.val = WithZero.exp (-1 : ℤ) := by
    obtain ⟨x, hx⟩ := v.val.valuedAdicCompletion_surjective F (WithZero.exp (-1 : ℤ))
    exact ⟨Units.mk0 x (fun hz ↦ WithZero.exp_ne_zero (hx.symm.trans (by simp [hz]))), hx⟩
  choose π hπ using unif
  let ev (v : S) := (Units.map ((Pi.evalMonoidHom _ v).comp
    (MonoidHom.snd (InfiniteAdeleRing F) (∀ v : S, v.val.adicCompletion F)))).comp (sUnitEmbedding F S)
  let pow (v : S) : Multiplicative ℤ →* (v.val.adicCompletion F)ˣ :=
    { toFun n := π v ^ n.toAdd
      map_one' := zpow_zero _
      map_mul' _ _ := zpow_add _ _ _ }
  let angle (v : S) := ev v / (pow v).comp ((Pi.evalMonoidHom _ v).comp σ)
  have val_angle (g : Γₛ) (v : S) : (angle v g).val = (ev v g).val / (π v).val ^ (σ g v).toAdd := by
    change (ev v g / π v ^ (σ g v).toAdd).val = _
    rw [Units.val_div_eq_div_val, Units.val_zpow_eq_zpow_val]
  have norm_one (v : S) (g : Γₛ) : ‖(angle v g).val‖ = 1 := by
    apply Valued.toNormedField.norm_eq_one_iff.mpr
    have hord : (σ g v).toAdd = -WithZero.log (Valued.v (ev v g).val) := by
      rw [show (σ g v).toAdd = (sUnitOrders F S S
        (((S : Set (HeightOneSpectrum (𝓞 F))).unitEquivUnitsInteger F).symm g) v).toAdd from rfl,
        sUnitOrders_apply]
      change _ = -WithZero.log (Valued.v ((g.val.val : F) : v.val.adicCompletion F))
      rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
      rfl
    have hn : Valued.v (ev v g).val ≠ 0 := (map_ne_zero _).mpr (ev v g).ne_zero
    rw [val_angle, map_div₀, map_zpow₀, hπ, ← WithZero.exp_zsmul, hord, zsmul_eq_mul]
    change Valued.v (ev v g).val / WithZero.exp (-(Valued.v (ev v g).val).log * -1) = 1
    rw [neg_mul_neg, mul_one, WithZero.exp_log hn, div_self hn]
  let k := MonoidHom.pi fun v : S ↦ ((Units.coeHom _).comp (angle v)).codRestrict
    (Submonoid.unitSphere (v.val.adicCompletion F)) (fun g ↦ mem_sphere_zero_iff_norm.mpr (norm_one v g))
  have he (g : Γₛ) (v : S) : (sUnitEmbedding F S g).val.2 v =
      (k g v).val * (π v).val ^ (σ g v).toAdd := by
    change (ev v g).val = (angle v g).val * _
    rw [val_angle, div_mul_cancel₀ _ (zpow_ne_zero _ (π v).ne_zero)]
  refine ⟨π, k, hπ, he, fun h ↦ ?_⟩
  funext v
  apply Subtype.ext
  have hz : (σ h.val v).toAdd = 0 := congrArg Multiplicative.toAdd (congrFun h.property v)
  change (k h.val v).val = (sUnitEmbedding F S h.val).val.2 v
  simpa only [hz, zpow_zero, mul_one] using (he h.val v).symm

/-- Paper: Theorem 6.3.1.1 (proof), p. 295. For a fixed finite-unit character,
one finite template and its uniformizer dilates give unique finitely supported
expansions with archimedean coefficients. The paper takes the product of
integer-ball indicators at trivial characters and unit-shell characters at the
remaining places as its template at zero index. The index d
labels the template evaluated at π to the power d times the finite argument. -/
private theorem sLocalSchwartzTor_mellinApprox_finiteOrbits_expansion
    (ν : PontryaginDual (∀ v : S, Metric.sphere (0 : v.val.adicCompletion F) 1))
    (π : ∀ v : S, (v.val.adicCompletion F)ˣ)
    (hπ : ∀ v, Valued.v (π v).val = WithZero.exp (-1 : ℤ)) :
    let B := SchwartzBruhat (Multiplicative (InfiniteAdeleRing F))
    let D := S → Multiplicative ℤ
    ∃ (T : (D →₀ B) →ₗ[ℂ] Eₛ) (b : ∀ v : S, SchwartzBruhat (Multiplicative (v.val.adicCompletion F))),
      let φ (y : ∀ v : S, v.val.adicCompletion F) := ∏ v, b v (Multiplicative.ofAdd (y v))
      Function.Injective T ∧
      (∀ f : Eₛ, (∀ k, schwartzBruhatUnitRepresentation (sLocalSchwartzTor_angles F S (1, k)) f =
        (ν k : ℂ) • f) → f ∈ T.range) ∧
      (∀ d (a : B) (x : SAdeleRing F S), T (Finsupp.single d a) (Multiplicative.ofAdd x) =
        a (Multiplicative.ofAdd x.1) * φ (fun v ↦ (π v).val ^ (d v).toAdd * x.2 v)) ∧
      ∀ (k : ∀ v : S, Metric.sphere (0 : v.val.adicCompletion F) 1) y,
        φ (fun v ↦ (k v).val * y v) = ((ν k)⁻¹ : Circle) * (φ y : ℂ) := by
  classical
  intro B D
  let U := ∀ v : S, (v.val.adicCompletionIntegers F).units
  let K := ∀ v : S, Metric.sphere (0 : v.val.adicCompletion F) 1
  let q : U →ₜ* K :=
    { toFun := fun u v ↦ ⟨(u v).val.val, mem_sphere_zero_iff_norm.mpr
        (Valued.toNormedField.norm_eq_one_iff.mpr
          (HeightOneSpectrum.adicCompletionIntegers.mem_units_iff_valued_eq_one.mp (u v).property))⟩
      map_one' := rfl
      map_mul' _ _ := rfl
      continuous_toFun := continuous_pi fun v ↦ (Units.continuous_val.comp
        (continuous_subtype_val.comp (continuous_apply v))).subtype_mk _ }
  let η := ν.comp q
  obtain ⟨e, b, he, hb⟩ := sAdeleSchwartzFiniteUnitIsotype_exists_templateExpansion S η π hπ
  let negIndex : D ≃ (S → ℤ) :=
    Equiv.piCongrRight fun _ ↦ Multiplicative.toAdd.trans (Equiv.neg ℤ)
  let reindex : (D →₀ B) ≃ₗ[ℂ] ((S → ℤ) →₀ B) := Finsupp.domLCongr negIndex
  let synth := reindex.trans e
  let T := (sAdeleSchwartzFiniteUnitIsotype F S η).subtype.comp synth.toLinearMap
  refine ⟨T, b, Subtype.val_injective.comp synth.injective, fun f hf ↦ ?_, fun d a x ↦ ?_, fun k y ↦ ?_⟩
  · have hmem : f ∈ sAdeleSchwartzFiniteUnitIsotype F S η := by
      apply (mem_sAdeleSchwartzFiniteUnitIsotype η f).mpr
      intro u
      have hangle : sLocalSchwartzTor_angles F S (1, q u) = sFiniteUnitIdele u := Units.ext rfl
      rw [← hangle]
      exact hf (q u)
    exact ⟨synth.symm ⟨f, hmem⟩, congrArg Subtype.val (synth.apply_symm_apply ⟨f, hmem⟩)⟩
  · change (e (reindex (Finsupp.single d a))).val (Multiplicative.ofAdd x) = _
    rw [show reindex (Finsupp.single d a) = Finsupp.single (negIndex d) a from
      Finsupp.domLCongr_single negIndex d a, he]
    change _ * (∏ v, b v (Multiplicative.ofAdd ((π v).val ^ (- -(d v).toAdd) * x.2 v))) = _
    simp only [neg_neg]
  · let u : U := fun v ↦ ⟨unitSphereToUnits _ (k v),
        HeightOneSpectrum.adicCompletionIntegers.mem_units_iff_valued_eq_one.mpr
          (Valued.toNormedField.norm_eq_one_iff.mp (mem_sphere_zero_iff_norm.mp (k v).property))⟩
    exact hb u y

/-- Paper: Theorem 6.3.1.1 (proof), p. 295. Insertion of an archimedean
coefficient against a fixed product of finite tests is a continuous slice of
the inductive tensor product of Proposition 2.1.4.1. -/
private theorem sLocalSchwartzTor_mellinApprox_finiteOrbits_insertContinuous
    (b : ∀ v : S, SchwartzBruhat (Multiplicative (v.val.adicCompletion F)))
    (J : SchwartzBruhat (Multiplicative (InfiniteAdeleRing F)) → Eₛ)
    (hJ : ∀ a (x : SAdeleRing F S), J a (Multiplicative.ofAdd x) =
      a (Multiplicative.ofAdd x.1) * ∏ v, b v (Multiplicative.ofAdd (x.2 v))) : Continuous J := by
  let B := SchwartzBruhat (Multiplicative (InfiniteAdeleRing F))
  let Z := FinestLocallyConvex (PiTensorProduct ℂ
    (fun v : S ↦ SchwartzBruhat (Multiplicative (v.val.adicCompletion F))))
  let t : Z := PiTensorProduct.tprod ℂ b
  let : T2Space (Multiplicative (InfiniteAdeleRing F)) :=
    inferInstanceAs (T2Space (∀ w : InfinitePlace F, w.Completion))
  let : T2Space B := schwartzBruhat_t2_of_stages
  let : T2Space Z := finestLocallyConvex_t2 _
  obtain ⟨E, hE⟩ := sAdeleSchwartz_inductiveTensor_equiv F S
  have h : Continuous (fun a : B ↦ E (TensorProduct.tmul ℂ a t)) :=
    ((continuous_inductiveTensor_iff E.toLinearMap).mp E.continuous).2 t
  apply h.congr
  intro a
  apply Subtype.ext
  funext x
  exact (hE a b x.toAdd).trans (hJ a x.toAdd).symm

/-- Paper: Theorem 6.3.1.1 (proof), p. 295. On a fixed finite-unit character,
multiplication by the finite templates embeds the finitely supported families of
archimedean coefficients, with image containing the finite isotype. Each insertion
is continuous. Label a template by the negative of its shell or ball exponent,
so forward pullback adds the order vector. Its scalar is the forward unit character
of the finite angular part, which on ordinary units is the inverse of ν. -/
private theorem sLocalSchwartzTor_mellinApprox_finiteOrbits_templates
    (ν : PontryaginDual (∀ v : S, Metric.sphere (0 : v.val.adicCompletion F) 1)) :
    let B := SchwartzBruhat (Multiplicative (InfiniteAdeleRing F))
    let D := S → Multiplicative ℤ
    let σ := (sUnitOrders F S S).comp
      ((S : Set (HeightOneSpectrum (𝓞 F))).unitEquivUnitsInteger F).symm.toMonoidHom
    ∃ (T : (D →₀ B) →ₗ[ℂ] Eₛ) (ψ : D → (∀ v : S, v.val.adicCompletion F) → ℂ) (χ : Γₛ →* Circle),
      Function.Injective T ∧
      (∀ f : Eₛ, (∀ k, schwartzBruhatUnitRepresentation (sLocalSchwartzTor_angles F S (1, k)) f =
        (ν k : ℂ) • f) → f ∈ T.range) ∧
      (∀ d (a : B) (x : SAdeleRing F S), T (Finsupp.single d a) (Multiplicative.ofAdd x) =
        a (Multiplicative.ofAdd x.1) * ψ d x.2) ∧
      (∀ d, Continuous (fun a : B ↦ T (Finsupp.single d a))) ∧
      (∀ g d y, ψ d ((sUnitEmbedding F S g).val.2 * y) = (χ g : ℂ) * ψ (σ g * d) y) ∧
      ∀ h : Hₛ, χ h.val = (ν (sLocalSchwartzTor_mellinApprox_finiteAngles F S h))⁻¹ := by
  intro B D σ
  obtain ⟨π, k, hπ, hk, hker⟩ := sLocalSchwartzTor_mellinApprox_finiteOrbits_unitParts F S
  obtain ⟨T, b, hi, hrange, hfun, hφ⟩ :=
    sLocalSchwartzTor_mellinApprox_finiteOrbits_expansion F S ν π hπ
  let φ (y : ∀ v : S, v.val.adicCompletion F) := ∏ v, b v (Multiplicative.ofAdd (y v))
  let ψ (d : D) (y : ∀ v : S, v.val.adicCompletion F) := φ (fun v ↦ (π v).val ^ (d v).toAdd * y v)
  let χ := ((MonoidHom.ofClass ν).comp k)⁻¹
  refine ⟨T, ψ, χ, hi, hrange, hfun, fun d ↦ ?_, fun g d y ↦ ?_, fun h ↦ ?_⟩
  · apply sLocalSchwartzTor_mellinApprox_finiteOrbits_insertContinuous F S
      (fun v ↦ schwartzBruhatUnitTranslate (π v ^ (d v).toAdd)⁻¹ (b v))
    intro a x
    rw [hfun]
    congr 1
    apply Finset.prod_congr rfl
    intro v _
    rw [schwartzBruhatUnitTranslate_apply, inv_inv, Units.val_zpow_eq_zpow_val]
  · refine Eq.trans (congrArg φ (funext fun v ↦ ?_)) (hφ (k g) _)
    change (π v).val ^ (d v).toAdd * ((sUnitEmbedding F S g).val.2 v * y v) =
      (k g v).val * ((π v).val ^ ((σ g v).toAdd + (d v).toAdd) * y v)
    rw [hk, zpow_add₀ (π v).ne_zero]
    ac_rfl
  · change (ν (k h.val))⁻¹ = _
    rw [hker]

/-- Paper: Theorem 6.3.1.1 (proof), p. 295. Rotating the infinite argument acts
coefficientwise in the finite template expansion. Uniqueness puts each coefficient
of an angular eigenvector in the prescribed archimedean isotype. -/
private theorem sLocalSchwartzTor_mellinApprox_finiteOrbits_archCoefficients
    (θ : PontryaginDual Angles) {D : Type u}
    (T : (D →₀ SchwartzBruhat (Multiplicative (InfiniteAdeleRing F))) →ₗ[ℂ] Eₛ)
    (hi : Function.Injective T) (ψ : D → (∀ v : S, v.val.adicCompletion F) → ℂ)
    (hfun : ∀ d (a : SchwartzBruhat (Multiplicative (InfiniteAdeleRing F))) (x : SAdeleRing F S),
      T (Finsupp.single d a) (Multiplicative.ofAdd x) = a (Multiplicative.ofAdd x.1) * ψ d x.2)
    (y : D →₀ SchwartzBruhat (Multiplicative (InfiniteAdeleRing F)))
    (hy : ∀ k, schwartzBruhatUnitRepresentation (sLocalSchwartzTor_angles F S k) (T y) =
      (θ k : ℂ) • T y) :
    let ω := ((θ : Angles →ₜ* Circle).comp (ContinuousMonoidHom.inl _ _))⁻¹
    ∀ d, y d ∈ sLocalSchwartzTor_mellinApprox_archIsotype F ω := by
  intro ω d k x
  let U := sLocalSchwartzTor_angles F S (k, 1)
  let arch := Units.map (MonoidHom.fst (InfiniteAdeleRing F) ((v : S) → v.val.adicCompletion F)) U
  let act := schwartzBruhatUnitRepresentation (R := InfiniteAdeleRing F) arch⁻¹
  let rot := schwartzBruhatUnitRepresentation (R := SAdeleRing F S) U⁻¹
  let L := Finsupp.mapRange.linearMap (α := D) act
  have he : T ∘ₗ L = rot ∘ₗ T := by
    apply Finsupp.lhom_ext
    intro i a
    apply Subtype.ext
    funext z
    change T (L (Finsupp.single i a)) (Multiplicative.ofAdd z.toAdd) =
      schwartzBruhatUnitTranslate U⁻¹ (T (Finsupp.single i a)) (Multiplicative.ofAdd z.toAdd)
    rw [show L (Finsupp.single i a) = Finsupp.single i (act a) from Finsupp.mapRange_single (hf := act.map_zero),
      schwartzBruhatUnitTranslate_apply, inv_inv, hfun, hfun]
    change schwartzBruhatUnitTranslate arch⁻¹ a (Multiplicative.ofAdd z.toAdd.1) * _ = _
    rw [schwartzBruhatUnitTranslate_apply, inv_inv]
    change _ * ψ i z.toAdd.2 = _ * ψ i (1 * z.toAdd.2)
    rw [one_mul]
    rfl
  have hr : rot (T y) = (ω k : ℂ) • T y := by
    have h := hy ((k, 1)⁻¹)
    rw [map_inv (sLocalSchwartzTor_angles F S), map_inv θ] at h
    exact h
  have ey : L y = (ω k : ℂ) • y := hi ((LinearMap.congr_fun he y).trans (hr.trans (T.map_smul _ _).symm))
  have ex := congrArg (fun z ↦ (z : D →₀ SchwartzBruhat (Multiplicative (InfiniteAdeleRing F)))
      d (Multiplicative.ofAdd x)) ey
  change schwartzBruhatUnitTranslate arch⁻¹ (y d) (Multiplicative.ofAdd x) = _ at ex
  rw [schwartzBruhatUnitTranslate_apply, inv_inv] at ex
  exact ex

/-- Paper: Theorem 6.3.1.1 (proof), p. 296. Choose one template index in each
valuation orbit. Transport from its stabilizer gives a map into the induced
representation independent of the translating unit. Grouping coefficients by orbit
and then synthesizing recovers the original template expansion. -/
private theorem sLocalSchwartzTor_mellinApprox_finiteOrbits_group
    {k G D : Type u} [CommRing k] [CommGroup G] [CommGroup D] (σ : G →* D)
    (A : Rep.{u} k G) (V : Rep.{u} k σ.ker) [TopologicalSpace A] [TopologicalSpace V]
    (τ : Representation k G V) (hτ : ∀ h : σ.ker, τ h.val = V.ρ h)
    (T : (D →₀ V) →ₗ[k] A)
    (hT : ∀ (g : G) d x, A.ρ g (T (Finsupp.single d x)) =
      T (Finsupp.single (σ g * d) (τ g x)))
    (hc : ∀ d, Continuous (fun x : V ↦ T (Finsupp.single d x)))
    (hA : ∀ g, Continuous (A.ρ g)) :
    let I := Rep.ind σ.ker.subtype V
    let C := D ⧸ σ.range
    ∃ (L : (D →₀ V) →ₗ[k] (C →₀ I)) (b : C → (I ⟶ A)),
      (∀ c g, Continuous (fun x : V ↦ (b c).hom (Representation.IndV.mk σ.ker.subtype V.ρ g x))) ∧
      (∀ g d x c, L (Finsupp.single (σ g * d) (τ g x)) c = I.ρ g (L (Finsupp.single d x) c)) ∧
      (∀ y, (Finsupp.lsum k (fun c ↦ (b c).hom.toLinearMap)) (L y) = T y) := by
  classical
  intro I C
  let q : D →* C := QuotientGroup.mk' σ.range
  have hsurj : Function.Surjective q := QuotientGroup.mk_surjective
  choose r hr using hsurj
  have hq (g : G) (d : D) : q (σ g * d) = q d := by
    rw [map_mul, show q (σ g) = 1 from (QuotientGroup.eq_one_iff _).mpr ⟨g, rfl⟩, one_mul]
  have existsTranslate (d : D) : ∃ g, σ g * r (q d) = d := by
    have hz : q (d * (r (q d))⁻¹) = 1 := by rw [map_mul, map_inv, hr, mul_inv_cancel]
    obtain ⟨g, hg⟩ := (QuotientGroup.eq_one_iff _).mp hz
    exact ⟨g, by rw [hg, mul_assoc, inv_mul_cancel, mul_one]⟩
  choose t ht using existsTranslate
  let adj := Rep.indResHomEquiv σ.ker.subtype V
  let unit : V ⟶ Rep.res σ.ker.subtype I := adj I (𝟙 I)
  let j (g : G) := I.ρ g ∘ₗ unit.hom.toLinearMap ∘ₗ τ g⁻¹
  have independent (a b : G) (hab : σ a = σ b) (x : V) : j a x = j b x := by
    let h : σ.ker := ⟨b⁻¹ * a, by change σ (b⁻¹ * a) = 1; rw [map_mul, map_inv, hab, inv_mul_cancel]⟩
    have hh : b * h.val = a := mul_inv_cancel_left b a
    have he (y : V) : I.ρ h.val (unit.hom y) = unit.hom (τ h.val y) :=
      (Rep.hom_comm_apply unit h y).symm.trans (by rw [hτ])
    change I.ρ a (unit.hom (τ a⁻¹ x)) = I.ρ b (unit.hom (τ b⁻¹ x))
    rw [← hh, map_mul I.ρ, mul_inv_rev, map_mul τ]
    change I.ρ b (I.ρ h.val (unit.hom (τ h.val⁻¹ (τ b⁻¹ x)))) = _
    rw [he, ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
  have transport (g : G) (d : D) (x : V) :
      j (t (σ g * d)) (τ g x) = I.ρ g (j (t d) x) := by
    have h := ht (σ g * d)
    rw [hq] at h
    have h' : σ (g * t d) * r (q d) = σ g * d := by rw [map_mul, mul_assoc, ht]
    rw [independent _ (g * t d) (mul_right_cancel (h.trans h'.symm))]
    change I.ρ (g * t d) (unit.hom (τ ((g * t d)⁻¹) (τ g x))) = _
    rw [map_mul I.ρ, mul_inv_rev, map_mul τ]
    change I.ρ g (I.ρ (t d) (unit.hom (τ (t d)⁻¹ (τ g⁻¹ (τ g x))))) = _
    rw [← mul_apply_eq_comp (τ g⁻¹), ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]
    rfl
  let L : (D →₀ V) →ₗ[k] (C →₀ I) := Finsupp.lsum k fun d ↦ Finsupp.lsingle (q d) ∘ₗ j (t d)
  let insert (c : C) : V ⟶ Rep.res σ.ker.subtype A := Rep.ofHom
    ⟨T ∘ₗ Finsupp.lsingle (r c), fun h ↦ LinearMap.ext fun x ↦ by
      change T (Finsupp.single (r c) (V.ρ h x)) = A.ρ h.val (T (Finsupp.single (r c) x))
      rw [hT, h.property, one_mul, hτ]⟩
  let b (c : C) : I ⟶ A := (adj A).symm (insert c)
  have atOne (c : C) (x : V) : (b c).hom (unit.hom x) = T (Finsupp.single (r c) x) :=
    congrArg (fun m : V ⟶ Rep.res σ.ker.subtype A ↦ m.hom x) ((adj A).apply_symm_apply (insert c))
  refine ⟨L, b, ?_, ?_, ?_⟩
  · intro c g
    apply ((hA g⁻¹).comp (hc (r c))).congr
    intro x
    change A.ρ g⁻¹ (T (Finsupp.single (r c) x)) = _
    rw [← atOne, ← Rep.hom_comm_apply]
    apply congrArg (b c).hom
    change V.ρ.ind σ.ker.subtype g⁻¹ (Representation.IndV.mk _ _ 1 x) = _
    rw [Representation.ind_mk, inv_inv, one_mul]
  · intro g d x c
    simp only [L, Finsupp.lsum_single, LinearMap.comp_apply, Finsupp.lsingle_apply, hq, transport]
    by_cases h : q d = c
    · simp [h]
    · simp [Ne.symm h]
  · intro y
    apply LinearMap.congr_fun (f := (Finsupp.lsum k (fun c ↦ (b c).hom.toLinearMap)) ∘ₗ L)
    apply Finsupp.lhom_ext
    intro d x
    simp only [L, Finsupp.lsum_single, LinearMap.comp_apply, Finsupp.lsingle_apply]
    change (b (q d)).hom (I.ρ (t d) (unit.hom (τ (t d)⁻¹ x))) = _
    rw [Rep.hom_comm_apply, atOne, hT, ht, ← mul_apply_eq_comp, ← map_mul,
      mul_inv_cancel, map_one, one_apply_eq_self]

/-- Paper: Theorem 6.3.1.1 (proof), p. 296. Pull the output back to its unique
finite template expansion and retain the union of the orbit supports of the tests. -/
private theorem sLocalSchwartzTor_mellinApprox_finiteOrbits_retain
    {k G D : Type u} [CommRing k] [CommGroup G] [CommGroup D] (σ : G →* D)
    (A : Rep.{u} k G) (V : Rep.{u} k σ.ker) [TopologicalSpace A] [TopologicalSpace V]
    (τ : Representation k G V) (hτ : ∀ h : σ.ker, τ h.val = V.ρ h)
    (T : (D →₀ V) →ₗ[k] A) (hi : Function.Injective T)
    (hT : ∀ (g : G) d x, A.ρ g (T (Finsupp.single d x)) =
      T (Finsupp.single (σ g * d) (τ g x)))
    (hc : ∀ d, Continuous (fun x : V ↦ T (Finsupp.single d x)))
    (hA : ∀ g, Continuous (A.ρ g)) (P : A ⟶ A)
    (hp : ∀ f, P.hom f ∈ T.range) (tests : Finset A) :
    let I := Rep.ind σ.ker.subtype V
    ∃ (n : ℕ) (a : Fin n → (A ⟶ I)) (b : Fin n → (I ⟶ A)),
      (∀ i g, Continuous (fun x : V ↦ (b i).hom (Representation.IndV.mk σ.ker.subtype V.ρ g x))) ∧
      ∀ f ∈ tests, P.hom f = ∑ i, (b i).hom ((a i).hom f) := by
  classical
  intro I
  obtain ⟨L, b, hb, hL, hsum⟩ :=
    sLocalSchwartzTor_mellinApprox_finiteOrbits_group σ A V τ hτ T hT hc hA
  let e := LinearEquiv.ofInjective T hi
  let coord := e.symm.toLinearMap ∘ₗ P.hom.toLinearMap.codRestrict T.range hp
  have hcoord (f : A) : T (coord f) = P.hom f :=
    congrArg Subtype.val (e.apply_symm_apply ⟨P.hom f, hp f⟩)
  let shift (g : G) : (D →₀ V) →ₗ[k] (D →₀ V) :=
    Finsupp.lsum k (fun d ↦ Finsupp.lsingle (σ g * d) ∘ₗ τ g)
  have hshift (g : G) : T ∘ₗ shift g = A.ρ g ∘ₗ T := by
    apply Finsupp.lhom_ext
    intro d x
    simpa only [shift, LinearMap.comp_apply, Finsupp.lsum_single, Finsupp.lsingle_apply] using
      (hT g d x).symm
  have hequiv (g : G) (f : A) : coord (A.ρ g f) = shift g (coord f) := by
    apply hi
    rw [hcoord, Rep.hom_comm_apply, ← hcoord f]
    exact (LinearMap.congr_fun (hshift g) (coord f)).symm
  let a (c : D ⧸ σ.range) : A ⟶ I := Rep.ofHom
    ⟨Finsupp.lapply c ∘ₗ L ∘ₗ coord, fun g ↦ LinearMap.ext fun f ↦ by
      change L (coord (A.ρ g f)) c = I.ρ g (L (coord f) c)
      rw [hequiv]
      have he : Finsupp.lapply c ∘ₗ L ∘ₗ shift g = I.ρ g ∘ₗ Finsupp.lapply c ∘ₗ L := by
        apply Finsupp.lhom_ext
        intro d x
        simpa only [shift, LinearMap.comp_apply, Finsupp.lsum_single, Finsupp.lsingle_apply,
          Finsupp.lapply_apply] using hL g d x c
      exact LinearMap.congr_fun he (coord f)⟩
  let Z := tests.biUnion fun f ↦ (L (coord f)).support
  let index := Z.equivFin.symm
  refine ⟨Z.card, fun i ↦ a (index i).val, fun i ↦ b (index i).val, fun i ↦ hb _, ?_⟩
  intro f hf
  have sub : (L (coord f)).support ⊆ Z := Finset.subset_biUnion_of_mem (fun f ↦ (L (coord f)).support) hf
  calc
    P.hom f = (L (coord f)).sum (fun c x ↦ (b c).hom x) := (hcoord f).symm.trans (hsum _).symm
    _ = ∑ c ∈ Z, (b c).hom ((a c).hom f) :=
      Finsupp.sum_of_support_subset _ sub _ (fun _ _ ↦ map_zero _)
    _ = ∑ i, (b (index i).val).hom ((a (index i).val).hom f) := by
      rw [← Finset.sum_coe_sort]
      exact (index.sum_comp (fun c ↦ (b c.val).hom ((a c.val).hom f))).symm

/-- Paper: Theorem 6.3.1.1 (proof), pp. 295–296. The component of the operator
on a finite list of tests factors through finitely many copies of the representation
induced from its fixed angular type. Synthesis is continuous on each translate.
Deviation: The paper gives the full valuation-orbit decomposition. Equality on the
test list follows by retaining the orbits meeting the supports of its outputs. -/
private theorem sLocalSchwartzTor_mellinApprox_finiteOrbits
    (P : Aₛ ⟶ Aₛ) (θ : PontryaginDual Angles)
    (hP : ∀ k (f : Eₛ), schwartzBruhatUnitRepresentation (sLocalSchwartzTor_angles F S k)
      (P.hom f) = (θ k : ℂ) • P.hom f) (tests : Finset Eₛ) :
    let ω := ((θ : Angles →ₜ* Circle).comp (ContinuousMonoidHom.inl _ _))⁻¹
    let η := (((MonoidHom.ofClass θ).comp (MonoidHom.inr _ _)).comp
      (sLocalSchwartzTor_mellinApprox_finiteAngles F S))⁻¹
    let V := Rep.of (sLocalSchwartzTor_mellinApprox_archRep F S ω η)
    let I := Rep.ind (Hₛ).subtype V
    ∃ (n : ℕ) (a : Fin n → (Aₛ ⟶ I)) (b : Fin n → (I ⟶ Aₛ)),
      (∀ i (g : Γₛ), Continuous (fun f : sLocalSchwartzTor_mellinApprox_archIsotype F ω ↦
        (b i).hom (Representation.IndV.mk (Hₛ).subtype V.ρ g f))) ∧
      ∀ f ∈ tests, P.hom f = ∑ i, (b i).hom ((a i).hom f) := by
  classical
  intro ω η V I
  let D := S → Multiplicative ℤ
  let B := SchwartzBruhat (Multiplicative (InfiniteAdeleRing F))
  let X := sLocalSchwartzTor_mellinApprox_archIsotype F ω
  let σ := (sUnitOrders F S S).comp
    ((S : Set (HeightOneSpectrum (𝓞 F))).unitEquivUnitsInteger F).symm.toMonoidHom
  let ν := (θ : Angles →ₜ* Circle).comp (ContinuousMonoidHom.inr _ _)
  obtain ⟨T, ψ, χ, hi, hrange, hfun, hc, hψ, hχ⟩ :=
    sLocalSchwartzTor_mellinApprox_finiteOrbits_templates F S ν
  let arch : Γₛ →* (InfiniteAdeleRing F)ˣ := (Units.map (MonoidHom.fst _ _)).comp (sUnitEmbedding F S)
  let r := (sLocalSchwartzTor_mellinApprox_pullback F ω).comp arch
  let twist (g : Γₛ) := (χ g : ℂ) • r g
  let τ : Representation (ULift.{u} ℂ) Γₛ X :=
    { toFun := fun g ↦ (twist g).restrictScalars (ULift.{u} ℂ)
      map_one' := congrArg (LinearMap.restrictScalars (ULift.{u} ℂ))
        (show twist 1 = 1 by simp [twist])
      map_mul' := fun g g' ↦ congrArg (LinearMap.restrictScalars (ULift.{u} ℂ))
        (show twist (g * g') = twist g * twist g' by
          simp only [twist, map_mul, Circle.coe_mul, smul_mul_assoc, mul_smul_comm,
            smul_smul, mul_comm (χ g : ℂ)]) }
  have hτ (h : Hₛ) : τ h.val = V.ρ h := by
    change (((χ h.val : ℂ) • r h.val).restrictScalars (ULift.{u} ℂ)) = _
    rw [hχ]
    rfl
  let incl : (D →₀ X) →ₗ[ℂ] (D →₀ B) := Finsupp.mapRange.linearMap X.subtype
  let J := (T ∘ₗ incl).restrictScalars (ULift.{u} ℂ)
  have hj (d : D) (a : X) : J (Finsupp.single d a) = T (Finsupp.single d a.val) :=
    congrArg T (Finsupp.mapRange_single (hf := X.subtype.map_zero))
  refine sLocalSchwartzTor_mellinApprox_finiteOrbits_retain σ Aₛ V τ hτ J
      (hi.comp (Finsupp.mapRange_injective _ X.subtype.map_zero Subtype.val_injective))
      ?_ (fun d ↦ ((hc d).comp continuous_subtype_val).congr (fun a ↦ (hj d a).symm))
      (fun g ↦ continuous_sAdeleSchwartz_unitTranslate.comp (continuous_const.prodMk continuous_id)) P ?_ tests
  · intro g d a
    rw [hj, hj]
    apply Subtype.ext
    funext x
    change schwartzBruhatUnitTranslate (sUnitEmbedding F S g⁻¹) (T (Finsupp.single d a.val))
      (Multiplicative.ofAdd x.toAdd) = T (Finsupp.single (σ g * d) (τ g a).val) (Multiplicative.ofAdd x.toAdd)
    rw [schwartzBruhatUnitTranslate_apply, map_inv, inv_inv, hfun, hfun]
    change _ * ψ d ((sUnitEmbedding F S g).val.2 * x.toAdd.2) = _
    rw [hψ]
    change _ = ((χ g : ℂ) * schwartzBruhatUnitTranslate (arch g)⁻¹ a.val
      (Multiplicative.ofAdd x.toAdd.1)) * _
    rw [schwartzBruhatUnitTranslate_apply, inv_inv]
    exact (mul_left_comm _ _ _).trans (mul_assoc _ _ _).symm
  · intro f
    obtain ⟨y, hy⟩ := hrange (P.hom f) (fun k ↦ hP (1, k) f)
    have hmem := sLocalSchwartzTor_mellinApprox_finiteOrbits_archCoefficients F S θ T hi ψ hfun y
      (fun k ↦ by rw [hy]; exact hP k f)
    let z : D →₀ X := Finsupp.onFinset y.support (fun d ↦ ⟨y d, hmem d⟩) fun d hd ↦
      Finsupp.mem_support_iff.mpr (fun h ↦ hd (Subtype.ext h))
    exact ⟨z, (congrArg T (show incl z = y from Finsupp.ext fun _ ↦ rfl)).trans hy⟩

/-- Paper: Theorem 6.3.1.1 (proof), p. 296. Inducing a pointwise convergent
family of coefficient maps preserves convergence after synthesis. Every
element of the induced module is a finite linear combination of translates,
and synthesis is continuous on each translate. -/
private theorem sLocalSchwartzTor_mellinApprox_ind_tendsto
    {V : Rep.{u} (ULift.{u} ℂ) Hₛ} [TopologicalSpace V]
    (T : ℕ → (V ⟶ V)) (hT : ∀ v : V, Filter.Tendsto (fun m ↦ (T m).hom v) Filter.atTop (nhds v))
    (b : Rep.ind (Hₛ).subtype V ⟶ Aₛ)
    (hb : ∀ g : Γₛ, Continuous (fun v : V ↦ b.hom (Representation.IndV.mk (Hₛ).subtype V.ρ g v)))
    (x : Rep.ind (Hₛ).subtype V) :
    Filter.Tendsto (fun m ↦ b.hom ((Rep.indMap (Hₛ).subtype (T m)).hom x))
      Filter.atTop (nhds (b.hom x)) := by
  let U : Submodule (ULift.{u} ℂ) (Rep.ind (Hₛ).subtype V) :=
    { carrier := {y | Filter.Tendsto (fun m ↦ b.hom ((Rep.indMap (Hₛ).subtype (T m)).hom y))
          Filter.atTop (nhds (b.hom y))}
      zero_mem' := by simp [tendsto_const_nhds]
      add_mem' := by
        intro y z hy hz
        simp only [Set.mem_ofPred_eq, map_add]
        exact hy.add hz
      smul_mem' := by
        intro c y hy
        simp only [Set.mem_ofPred_eq, map_smul]
        exact hy.const_smul c.down }
  -- The quotient map vanishes once it vanishes on all the inducing generators.
  have hq : U.mkQ = 0 := by
    apply Representation.IndV.hom_ext
    intro g
    apply LinearMap.ext
    intro v
    apply (Submodule.Quotient.mk_eq_zero U).mpr
    change Filter.Tendsto _ _ _
    simpa [Rep.indMap, Representation.IndV.mk, Function.comp_def] using
      ((hb g).continuousAt.tendsto.comp (hT v))
  exact (Submodule.Quotient.mk_eq_zero U).mp (LinearMap.congr_fun hq x)

/-- Paper: Theorem 6.3.1.1 (proof), p. 295. A coefficient operator with
single-character image lies in the pointwise closure of the finite sums of
equivariant composites through valuation orbits of log profiles. The paper
takes a Mellin analysis map with multiplier 2 exp(εs²)/Γ((s+l)/2) at each
infinite place, then synthesizes by dilating the character Gaussian.
The product topology gives simultaneous approximation on any finite list
of tests in the original Schwartz–Bruhat topology.
Deviation: The factors here are algebraic representation maps. The continuous maps on the page
give such factors by composing analysis with P and taking the components on valuation orbits. -/
private theorem sLocalSchwartzTor_mellinApprox
    (P : Aₛ ⟶ Aₛ) (hP : sLocalSchwartzTor_angularOperator F S P) :
    (fun f : Eₛ ↦ P.hom f) ∈ closure {u : Eₛ → Eₛ |
      ∃ (n : ℕ) (χ : Fin n → Hₛ →* Circle)
        (a : ∀ i, Aₛ ⟶ Orbit(χ i)) (b : ∀ i, Orbit(χ i) ⟶ Aₛ),
        u = ∑ i, fun f : Eₛ ↦ (b i).hom ((a i).hom f)} := by
  classical
  apply mem_closure_iff_nhds.mpr
  intro U hU
  rw [nhds_pi, Filter.mem_pi, exists_finite_iff_finset] at hU
  obtain ⟨tests, N, hN, hU⟩ := hU
  obtain ⟨θ, hθ⟩ := hP
  let ω := ((θ : Angles →ₜ* Circle).comp (ContinuousMonoidHom.inl _ _))⁻¹
  let η := (((MonoidHom.ofClass θ).comp (MonoidHom.inr _ _)).comp
    (sLocalSchwartzTor_mellinApprox_finiteAngles F S))⁻¹
  let κ := (MonoidHom.ofClass ω).comp (sLocalSchwartzTor_mellinApprox_archAngle F)
  let χ := η * κ.comp (sLocalSchwartzTor_mellinApprox_archEmbedding F S)
  obtain ⟨n, a, b, hb, hP'⟩ := sLocalSchwartzTor_mellinApprox_finiteOrbits F S P θ hθ tests
  obtain ⟨analysis, synth, hlim⟩ := sLocalSchwartzTor_mellinApprox_ordinaryMaps F S ω η
  let V := Rep.of (sLocalSchwartzTor_mellinApprox_archRep F S ω η)
  let T (m : ℕ) : V ⟶ V := analysis m ≫ synth
  let approx (m : ℕ) (f : Eₛ) := ∑ i, (b i).hom ((Rep.indMap (Hₛ).subtype (T m)).hom ((a i).hom f))
  have hmem : ∀ᶠ m in Filter.atTop, ∀ f ∈ tests, approx m f ∈ N f := by
    apply (Filter.eventually_all_finset tests).mpr
    intro f hf
    apply Filter.Tendsto.eventually_mem _ (hN f)
    rw [hP' f hf]
    exact tendsto_finsetSum _ fun i _ ↦
      sLocalSchwartzTor_mellinApprox_ind_tendsto F S T hlim (b i) (hb i) ((a i).hom f)
  obtain ⟨m, hm⟩ := hmem.exists
  refine ⟨approx m, hU hm, n, fun _ ↦ χ, fun i ↦ a i ≫ Rep.indMap (Hₛ).subtype (analysis m),
    fun i ↦ Rep.indMap (Hₛ).subtype synth ≫ b i, ?_⟩
  funext f
  rw [Finset.sum_apply]
  change approx m f = ∑ i, (b i).hom ((Rep.indMap (Hₛ).subtype synth).hom
    ((Rep.indMap (Hₛ).subtype (analysis m)).hom ((a i).hom f)))
  have he := (Rep.indFunctor (ULift.{u} ℂ) (Hₛ).subtype).map_comp (analysis m) synth
  exact Finset.sum_congr rfl fun i _ ↦ congrArg (b i).hom (ConcreteCategory.congr_hom he ((a i).hom f))

/-- Apply a function to the original finite list of bar coefficients.
Summing over the fixed support makes evaluation additive in the function. -/
private def sLocalSchwartzTor_evalChain {I E : Type*} [AddCommGroup E] (c : I →₀ E) :
    (E → E) →+ (I →₀ E) where
  toFun p := c.sum (fun g f ↦ Finsupp.single g (p f))
  map_zero' := by simp [Finsupp.sum]
  map_add' p q := by simp [Finsupp.sum, Finsupp.single_add, Finset.sum_add_distrib]

private theorem sLocalSchwartzTor_evalChain_hom {Γ E : Type u} [CommGroup Γ]
    [AddCommGroup E] [Module ℂ E] (τ : Representation ℂ Γ E)
    (P : BarRep(τ) ⟶ BarRep(τ))
    (j : ℕ) (c : (Fin j → Γ) →₀ E) :
    sLocalSchwartzTor_evalChain c (fun f : E ↦ P.hom f) =
      (groupHomology.chainsMap (B := BarRep(τ)) (MonoidHom.id Γ) P).f j c := by
  let T := (groupHomology.chainsMap (B := BarRep(τ)) (MonoidHom.id Γ) P).f j
  change (∑ g ∈ c.support, Finsupp.single g (P.hom (c g))) = T c
  conv_rhs => rw [← Finsupp.sum_single c]
  change _ = T.hom (∑ g ∈ c.support, Finsupp.single g (c g))
  rw [map_sum]
  exact Finset.sum_congr rfl (fun g _ ↦
    (groupHomology.chainsMap_f_single (B := BarRep(τ)) (MonoidHom.id Γ) P j g (c g)).symm)

/-- A coefficient operator factoring through a module with zero homology
takes every cycle to an actual boundary in the original bar chains. -/
private theorem sLocalSchwartzTor_factorBoundary {Γ E : Type u} [CommGroup Γ]
    [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] (τ : Representation ℂ Γ E)
    (B : Rep.{u} (ULift.{u} ℂ) Γ)
    (a : BarRep(τ) ⟶ B) (b : B ⟶ BarRep(τ)) (j : ℕ)
    (hB : Limits.IsZero (groupHomology B j))
    (z : groupHomology.cycles (BarRep(τ)) j) :
    let A := BarRep(τ)
    sLocalSchwartzTor_evalChain (groupHomology.iCycles A j z) (fun f : E ↦ b.hom (a.hom f)) ∈
      range ((groupHomology.inhomogeneousChains A).d (j + 1) j) := by
  let A := BarRep(τ)
  let K := groupHomology.inhomogeneousChains A
  let P := a ≫ b
  let z' := groupHomology.cyclesMap (B := A) (MonoidHom.id Γ) P j z
  have hmap : groupHomology.map (B := A) (MonoidHom.id Γ) P j = 0 := by
    rw [groupHomology.map_id_comp, hB.eq_of_tgt (groupHomology.map (B := B) (MonoidHom.id Γ) a j) 0,
      Limits.zero_comp]
  have hz : groupHomology.π A j z' = 0 := by
    have h := ConcreteCategory.congr_hom (groupHomology.π_map (B := A) (MonoidHom.id Γ) P j) z
    rw [hmap, Limits.comp_zero] at h
    exact h.symm
  have hz' : SchwartzBar.torClass τ j z' = 0 := by
    change (groupHomologyIsoTor A j).hom.hom (groupHomology.π A j z') = 0
    rw [hz, map_zero]
  obtain ⟨v, hv⟩ := (SchwartzBar.torClass_eq_zero_iff τ j z').mp hz'
  refine ⟨v, ?_⟩
  calc
    K.d (j + 1) j v = groupHomology.iCycles A j z' :=
      (ConcreteCategory.congr_hom (K.toCycles_i (j + 1) j) v).symm.trans
        (congrArg (groupHomology.iCycles A j) hv)
    _ = _ := (ConcreteCategory.congr_hom
      (HomologicalComplex.cyclesMap_i (groupHomology.chainsMap (B := A) (MonoidHom.id Γ) P) j) z).trans
        (sLocalSchwartzTor_evalChain_hom τ P j _).symm

/-- Coefficientwise pointwise approximation suffices because a bar cycle
has finite support and the inclusions of its summands are continuous. -/
private theorem sLocalSchwartzTor_dense_of_approx {Γ E : Type u} [CommGroup Γ]
    [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [PolynormableSpace ℂ E]
    (τ : Representation ℂ Γ E) (j : ℕ)
    (h : ∀ M : AddSubmonoid (E → E), IsClosed (M : Set (E → E)) →
      (∀ (B : Rep.{u} (ULift.{u} ℂ) Γ), Limits.IsZero (groupHomology B j) →
        ∀ (a : BarRep(τ) ⟶ B) (b : B ⟶ BarRep(τ)),
          (fun f : E ↦ b.hom (a.hom f)) ∈ M) → (id : E → E) ∈ M) :
    letI := SchwartzBar.cycleTopology τ j
    DenseRange (groupHomology.toCycles (BarRep(τ)) (j + 1) j) := by
  let := SchwartzBar.cycleTopology τ j
  let := SchwartzBar.chainTopology Γ E j
  let := (SchwartzBar.chainSeminorms (Γ := Γ) (E := E) j).isTopologicalAddGroup
  let A := BarRep(τ)
  let K := groupHomology.inhomogeneousChains A
  let D := (K.d (j + 1) j).hom.range.toAddSubmonoid
  intro z
  let c := groupHomology.iCycles A j z
  let ev := sLocalSchwartzTor_evalChain c
  have hev : Continuous ev := by
    change Continuous (fun p : E → E ↦ ∑ g ∈ c.support, Finsupp.single g (p (c g)))
    exact continuous_finsetSum _ fun g _ ↦
      (SchwartzBar.continuous_chainSingle (Γ := Γ) (E := E) j g).comp (continuous_apply _)
  have hM := h (D.topologicalClosure.comap ev) (D.isClosed_topologicalClosure.preimage hev)
    (fun B hB a b ↦ D.le_topologicalClosure
      (sLocalSchwartzTor_factorBoundary τ B a b j hB z))
  have hId : ev id = c := Finsupp.sum_single c
  change ev id ∈ closure (D : Set _) at hM
  rw [hId] at hM
  rw [(SchwartzBar.isEmbedding_iCycles τ j).isInducing.closure_eq_preimage_closure_image]
  have heq : groupHomology.iCycles A j '' range (K.toCycles (j + 1) j) = (D : Set _) := by
    rw [← Set.range_comp]
    exact congrArg range (funext (ConcreteCategory.congr_hom (K.toCycles_i (j + 1) j)))
  rw [heq]
  exact hM

/-- Paper: Theorem 6.3.1.1, p. 294. For the action of the S-units on
additive S-adelic tests, the closure of zero is the whole positive-degree Tor
with trivial complex coefficients. The finite set indexes the finite places. -/
theorem sLocalSchwartzTor_closure_zero (j : ℕ) (hj : 1 ≤ j) :
    letI := SchwartzBar.torTopology ρ j
    closure ({0} : Set Tor(ρ, j)) = univ := by
  let := SchwartzBar.cycleTopology ρ j
  let := SchwartzBar.torTopology ρ j
  apply (SchwartzBar.denseBoundaries_iff_closure_zero ρ j).mp
  apply sLocalSchwartzTor_dense_of_approx
  intro M hM h
  apply sLocalSchwartzTor_angularApprox F S M hM
  intro P hP
  refine closure_minimal ?_ hM (sLocalSchwartzTor_mellinApprox F S P hP)
  rintro _ ⟨n, χ, a, b, rfl⟩
  exact M.sum_mem fun i _ ↦ h _ ((sLocalSchwartzTor_logHomology F S (χ i) j hj).of_iso
    (groupHomology.indIso Hₛ (sLocalSchwartzTor_logRep F S (χ i)) j)) (a i) (b i)

private theorem SchwartzBar.torTopology_isTopologicalAddGroup
    {Γ E : Type u} [CommGroup Γ] [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    (τ : Representation ℂ Γ E) (j : ℕ) :
    letI := SchwartzBar.torTopology τ j
    IsTopologicalAddGroup Tor(τ, j) := by
  let := SchwartzBar.chainTopology Γ E j
  let := SchwartzBar.cycleTopology τ j
  let := SchwartzBar.torTopology τ j
  let := (SchwartzBar.chainSeminorms (Γ := Γ) (E := E) j).isTopologicalAddGroup
  let A := Rep.of (SchwartzBar.leftRepresentation τ)
  let : IsTopologicalAddGroup (groupHomology.cycles A j) :=
    isTopologicalAddGroup_induced (groupHomology.iCycles A j).hom.toAddMonoidHom
  let q := (SchwartzBar.torClass τ j).hom
  have hq : IsOpenQuotientMap q := SchwartzBar.torClass_isOpenQuotientMap τ j
  refine
    { continuous_add := (hq.prodMap hq).isQuotientMap.continuous_iff.mpr ?_
      continuous_neg := hq.isQuotientMap.continuous_iff.mpr ?_ }
  · change Continuous (fun p : groupHomology.cycles A j × groupHomology.cycles A j ↦
      q p.1 + q p.2)
    simp_rw [← map_add q]
    exact hq.continuous.comp continuous_add
  · change Continuous (fun z ↦ -q z)
    simp_rw [← map_neg q]
    exact hq.continuous.comp continuous_neg

private theorem subsingleton_separationQuotient_of_closure_singleton {X : Type*}
    [TopologicalSpace X] [R0Space X] (x₀ : X) (h : closure {x₀} = univ) :
    Subsingleton (SeparationQuotient X) := by
  let : T1Space (SeparationQuotient X) := SeparationQuotient.t1Space_iff.mpr ‹R0Space X›
  have he (x : X) : SeparationQuotient.mk x = SeparationQuotient.mk x₀ := by
    have hx : x ∈ closure {x₀} := h ▸ trivial
    have hm := image_closure_subset_closure_image SeparationQuotient.continuous_mk
      (mem_image_of_mem SeparationQuotient.mk hx)
    simpa only [image_singleton, closure_singleton, mem_singleton_iff] using hm
  refine ⟨SeparationQuotient.surjective_mk.forall₂.mpr (fun x y ↦ ?_)⟩
  exact (he x).trans (he y).symm

/-- Paper: Theorem 6.3.1.1, p. 294. The maximal Hausdorff quotient of
each positive-degree S-local Tor is zero. -/
theorem sLocalSchwartzTor_hausdorffQuotient (j : ℕ) (hj : 1 ≤ j) :
    letI := SchwartzBar.torTopology ρ j
    Subsingleton (SeparationQuotient Tor(ρ, j)) := by
  let := SchwartzBar.torTopology ρ j
  let := SchwartzBar.torTopology_isTopologicalAddGroup ρ j
  exact subsingleton_separationQuotient_of_closure_singleton 0
    (sLocalSchwartzTor_closure_zero F S j hj)

end Local

section RationalUnits

local notation "Γ" => (Set.integer ((∅ : Finset (HeightOneSpectrum (𝓞 ℚ))) :
  Set (HeightOneSpectrum (𝓞 ℚ))) ℚ)ˣ
local notation "R" => MonoidAlgebra ℂ Γ
local notation "A" => SAdeleRing ℚ ∅
local notation "E" => SchwartzBruhat (Multiplicative A)
local notation "ρ" => schwartzBruhatUnitRepresentation.comp (sUnitEmbedding ℚ ∅)

/-- Paper: Example after Theorem 6.3.1.1, p. 297. The half-sum of the
identity and the basis element of the negative unit is the even projector. -/
def ratUnitEvenIdempotent : R :=
  (2 : ℂ)⁻¹ • (1 + MonoidAlgebra.of ℂ Γ (-1))

/-- Paper: Example after Theorem 6.3.1.1, p. 297. The half-difference
of the same two elements is the odd projector. -/
def ratUnitOddIdempotent : R :=
  (2 : ℂ)⁻¹ • (1 - MonoidAlgebra.of ℂ Γ (-1))

private theorem ratUnit_negOne_mul_self :
    MonoidAlgebra.of ℂ Γ (-1) * MonoidAlgebra.of ℂ Γ (-1) = 1 := by
  rw [← map_mul, neg_mul_neg, one_mul, map_one]

private theorem ratUnit_two_mul_half : 2 * algebraMap ℂ R (2 : ℂ)⁻¹ = 1 := by
  rw [← map_ofNat (algebraMap ℂ R) 2, ← map_mul]
  rw [show (2 : ℂ) * (2 : ℂ)⁻¹ = 1 by norm_num, map_one]

/-- Paper: Example after Theorem 6.3.1.1, p. 297. The even group-algebra
element is idempotent. -/
theorem ratUnitEvenIdempotent_isIdempotent : IsIdempotentElem ratUnitEvenIdempotent := by
  change ratUnitEvenIdempotent * ratUnitEvenIdempotent = ratUnitEvenIdempotent
  simp only [ratUnitEvenIdempotent, Algebra.smul_def]
  let a := MonoidAlgebra.of ℂ Γ (-1)
  let c := algebraMap ℂ R (2 : ℂ)⁻¹
  change c * (1 + a) * (c * (1 + a)) = c * (1 + a)
  have ha : a * a = 1 := ratUnit_negOne_mul_self
  have hc : 2 * c = 1 := ratUnit_two_mul_half
  linear_combination c ^ 2 * ha + c * (1 + a) * hc

/-- Paper: Example after Theorem 6.3.1.1, p. 297. The odd group-algebra
element is idempotent. -/
theorem ratUnitOddIdempotent_isIdempotent : IsIdempotentElem ratUnitOddIdempotent := by
  change ratUnitOddIdempotent * ratUnitOddIdempotent = ratUnitOddIdempotent
  simp only [ratUnitOddIdempotent, Algebra.smul_def]
  let a := MonoidAlgebra.of ℂ Γ (-1)
  let c := algebraMap ℂ R (2 : ℂ)⁻¹
  change c * (1 - a) * (c * (1 - a)) = c * (1 - a)
  have ha : a * a = 1 := ratUnit_negOne_mul_self
  have hc : 2 * c = 1 := ratUnit_two_mul_half
  linear_combination c ^ 2 * ha + c * (1 - a) * hc

private theorem ratUnit_sUnitEmbedding_neg_one : sUnitEmbedding ℚ ∅ (-1) = -1 := by
  let a := integralAdeleDiagonal ℚ ∅
  let b := (adeleProjection ℚ ∅).comp (integralAdelesOutside ℚ ∅).subtype
  change Units.map b.toMonoidHom (Units.map a.toMonoidHom (-1)) = -1
  have ha : Units.map a.toMonoidHom (-1) = -1 := Units.map_neg_one a
  rw [ha]
  exact Units.map_neg_one b

private theorem ratUnit_rep_neg_one (f : E) (x : A) :
    (ρ (-1) f) (.ofAdd x) = f (.ofAdd (-x)) := by
  change (schwartzBruhatUnitRepresentation (sUnitEmbedding ℚ ∅ (-1)) f) (.ofAdd x) = _
  rw [schwartzBruhatUnitRepresentation_apply, schwartzBruhatUnitTranslate_apply,
    ratUnit_sUnitEmbedding_neg_one, inv_neg, inv_one,
    Units.val_neg, Units.val_one, neg_one_mul]

/-- Paper: Example after Theorem 6.3.1.1, p. 297. The even projector
takes the half-sum of a Schwartz function and its reflection. -/
theorem ratUnitEvenIdempotent_apply (f : E) (x : A) :
    (Representation.asAlgebraHom ρ ratUnitEvenIdempotent f) (.ofAdd x) =
      (f (.ofAdd x) + f (.ofAdd (-x))) / 2 := by
  rw [ratUnitEvenIdempotent, map_smul, map_add, map_one, Representation.asAlgebraHom_of]
  change (2 : ℂ)⁻¹ * (f (.ofAdd x) + (ρ (-1) f) (.ofAdd x)) = _
  rw [ratUnit_rep_neg_one, div_eq_mul_inv, mul_comm]

/-- Paper: Example after Theorem 6.3.1.1, p. 297. The odd projector
takes the half-difference of a Schwartz function and its reflection. -/
theorem ratUnitOddIdempotent_apply (f : E) (x : A) :
    (Representation.asAlgebraHom ρ ratUnitOddIdempotent f) (.ofAdd x) =
      (f (.ofAdd x) - f (.ofAdd (-x))) / 2 := by
  rw [ratUnitOddIdempotent, map_smul, map_sub, map_one, Representation.asAlgebraHom_of]
  change (2 : ℂ)⁻¹ * (f (.ofAdd x) - (ρ (-1) f) (.ofAdd x)) = _
  rw [ratUnit_rep_neg_one, div_eq_mul_inv, mul_comm]

private theorem ratUnit_eq_one_or_neg_one (g : Γ) : g = 1 ∨ g = -1 := by
  let Z₀ := (Set.integer ((∅ : Finset (HeightOneSpectrum (𝓞 ℚ))) :
    Set (HeightOneSpectrum (𝓞 ℚ))) ℚ)
  have hZ₀ : Z₀ = ⊥ := by
    simp [Z₀]
  let e : Z₀ ≃+* ℤ := ((Subalgebra.equivOfEq Z₀ ⊥ hZ₀).trans
    (Algebra.botEquivOfInjective (IsFractionRing.injective (𝓞 ℚ) ℚ))).toRingEquiv.trans
      Rat.ringOfIntegersEquiv
  let m := Units.map e.toMonoidHom
  have hm : Function.Injective m := Units.map_injective e.injective
  rcases Int.units_eq_one_or (m g) with h | h
  · exact Or.inl (hm (h.trans (map_one m).symm))
  · exact Or.inr (hm (h.trans (Units.map_neg_one e).symm))

private theorem ratUnit_one_ne_neg_one : (1 : Γ) ≠ -1 := by
  intro h
  have h' := congrArg (fun g : Γ ↦ (g.val.val : ℚ)) h
  change (1 : ℚ) = -1 at h'
  norm_num at h'

/-- Paper: Example after Theorem 6.3.1.1, p. 297. Periodization at a
nonzero real argument is twice the even projection there. -/
theorem ratEmpty_theta_eq_twice_even (f : E) (x : Aˣ) :
    sLocalAdelicTheta ℚ ∅ f x =
      2 * (Representation.asAlgebraHom ρ ratUnitEvenIdempotent f) (.ofAdd (x : A)) := by
  classical
  rw [ratUnitEvenIdempotent_apply]
  let t (g : Γ) := f (.ofAdd (sUnitEmbedding ℚ ∅ g * x).val)
  have h : (∑' g, t g) = ∑ g ∈ ({1, -1} : Finset Γ), t g := by
    apply tsum_eq_sum
    intro g hg
    rcases ratUnit_eq_one_or_neg_one g with rfl | rfl <;> simp at hg
  change (∑' g, t g) = _
  rw [h, Finset.sum_pair ratUnit_one_ne_neg_one]
  have ht₁ : t 1 = f (.ofAdd (x : A)) := by
    dsimp only [t]
    rw [map_one, one_mul]
  have ht₂ : t (-1) = f (.ofAdd (-(x : A))) := by
    dsimp only [t]
    rw [ratUnit_sUnitEmbedding_neg_one, neg_mul, one_mul, Units.val_neg]
  rw [ht₁, ht₂]
  ring

/-- Averaging the two units splits the augmentation of the regular representation. -/
private def ratUnit_trivialRetract {k : Type*} [CommRing k] (half : k) (hhalf : half * (1 + 1) = 1) :
    Retract (Rep.trivial k Γ k) (Rep.leftRegular k Γ) := by
  let b : MonoidAlgebra k Γ :=
    half • (MonoidAlgebra.single 1 1 + MonoidAlgebra.single (-1) 1)
  have hb (g : Γ) : Representation.leftRegular k Γ g b = b := by
    rcases ratUnit_eq_one_or_neg_one g with rfl | rfl
    · exact LinearMap.congr_fun ((Representation.leftRegular k Γ).map_one) b
    · simp only [b, map_smul, map_add, Representation.leftRegular, Representation.ofMulAction_single,
        smul_eq_mul, mul_one, neg_mul_neg, add_comm]
  let s : k →ₗ[k] MonoidAlgebra k Γ := (LinearMap.id : k →ₗ[k] k).smulRight b
  let i : Rep.trivial k Γ k ⟶ Rep.leftRegular k Γ :=
    Rep.ofHom ⟨s, fun g ↦ LinearMap.ext fun x ↦ by
      change x • b = Representation.leftRegular k Γ g (x • b)
      rw [map_smul, hb]⟩
  let p := Rep.leftRegularHom (Rep.trivial k Γ k) (1 : k)
  refine ⟨i, p, ?_⟩
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro x
  change p.hom (x • b) = x
  have hp (g : Γ) : p.hom (MonoidAlgebra.single g 1) = 1 := by
    have h := @Rep.leftRegularHom_hom_single k Γ _ _ (Rep.trivial k Γ k) g 1 1
    simpa only [p, Rep.trivial_ρ_apply, Representation.trivial_apply, one_smul] using h
  simp only [b, map_smul, map_add, hp, smul_eq_mul]
  rw [hhalf, mul_one]

/-- Paper: Example after Theorem 6.3.1.1, p. 297. The trivial complex
module is isomorphic over the group algebra to the ideal of the even
idempotent, with the odd ideal as its direct complement. -/
theorem ratUnit_trivialModule_directSummand :
    Nonempty ((Representation.trivial ℂ Γ ℂ).asModule ≃ₗ[R]
      ↥(Ideal.span ({ratUnitEvenIdempotent} : Set R))) ∧
    IsCompl (Ideal.span ({ratUnitEvenIdempotent} : Set R))
      (Ideal.span ({ratUnitOddIdempotent} : Set R)) := by
  let T := (Representation.trivial ℂ Γ ℂ).asModule
  let I := Ideal.span ({ratUnitEvenIdempotent} : Set R)
  let e := Representation.ofMulActionSelfAsModuleEquiv (k := ℂ) (G := Γ)
  let r := ratUnit_trivialRetract (2 : ℂ)⁻¹ (by norm_num)
  let i := (Rep.toModuleMonoidAlgebra.map r.i).hom
  let p := (Rep.toModuleMonoidAlgebra.map r.r).hom
  have hpi (x : T) : p (i x) = x := by
    let U : Rep ℂ Γ ⥤ ModuleCat R := Rep.toModuleMonoidAlgebra
    have h := congrArg (fun f ↦ U.map f) r.retract
    rw [U.map_comp, U.map_id] at h
    exact ConcreteCategory.congr_hom h x
  let L : T →ₗ[R] R := e.toLinearMap.comp i
  have hL (x : T) : L x = ((Representation.trivial ℂ Γ ℂ).asModuleEquiv x) • ratUnitEvenIdempotent := by
    let z := (Representation.trivial ℂ Γ ℂ).asModuleEquiv x
    change z • ((2 : ℂ)⁻¹ • (MonoidAlgebra.single 1 1 + MonoidAlgebra.single (-1) 1)) =
      z • ratUnitEvenIdempotent
    rw [ratUnitEvenIdempotent, MonoidAlgebra.one_def, MonoidAlgebra.of_apply]
  let x₀ : T := (Representation.trivial ℂ Γ ℂ).asModuleEquiv.symm 1
  have hL₀ : L x₀ = ratUnitEvenIdempotent := by
    rw [hL, LinearEquiv.apply_symm_apply, one_smul]
  have hmem (x : T) : L x ∈ I := by
    rw [hL, Algebra.smul_def]
    apply Ideal.mem_span_singleton'.mpr
    exact ⟨_, rfl⟩
  refine ⟨⟨LinearEquiv.ofBijective (L.codRestrict I hmem) ⟨?_, ?_⟩⟩, ?_⟩
  · intro x y hxy
    have h : L x = L y := congrArg Subtype.val hxy
    exact (hpi x).symm.trans ((congrArg p (e.injective h)).trans (hpi y))
  · intro y
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp y.property
    refine ⟨a • x₀, Subtype.ext ?_⟩
    change L (a • x₀) = y.val
    rw [map_smul, hL₀]
    exact ha
  have hsum : ratUnitEvenIdempotent + ratUnitOddIdempotent = 1 := by
    simp only [ratUnitEvenIdempotent, ratUnitOddIdempotent, Algebra.smul_def]
    have h : (1 + MonoidAlgebra.of ℂ Γ (-1)) + (1 - MonoidAlgebra.of ℂ Γ (-1)) = 2 := by
      ring
    rw [← mul_add, h, mul_comm, ratUnit_two_mul_half]
  have hmul : ratUnitEvenIdempotent * ratUnitOddIdempotent = 0 := by
    rw [eq_sub_of_add_eq' hsum, mul_sub, mul_one,
      ratUnitEvenIdempotent_isIdempotent.eq, sub_self]
  refine ⟨?_, ?_⟩
  · rw [disjoint_iff_inf_le]
    intro x hx
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hx.1
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp hx.2
    have hxe : x * ratUnitEvenIdempotent = x := by
      rw [← ha, mul_assoc, ratUnitEvenIdempotent_isIdempotent.eq]
    rw [← hxe, ← hb, mul_assoc, mul_comm ratUnitOddIdempotent, hmul, mul_zero]
    exact (⊥ : Ideal R).zero_mem
  · rw [codisjoint_iff, Ideal.eq_top_iff_one, ← hsum]
    exact Submodule.add_mem_sup (Ideal.mem_span_singleton_self _) (Ideal.mem_span_singleton_self _)

/-- Paper: Example after Theorem 6.3.1.1, p. 297. The trivial module of
complex scalars is projective over the group algebra of the ordinary rational units. -/
theorem ratUnit_trivialModule_projective :
    Module.Projective R (Representation.trivial ℂ Γ ℂ).asModule := by
  have h : Projective (Rep.trivial ℂ Γ ℂ) :=
    (ratUnit_trivialRetract (2 : ℂ)⁻¹ (by norm_num)).projective
  exact (IsProjective.iff_projective _).mpr
    ((Rep.equivalenceModuleMonoidAlgebra.map_projective_iff (Rep.trivial ℂ Γ ℂ)).mpr h)

/-- Paper: Example after Theorem 6.3.1.1, p. 297. For the two rational
units all higher algebraic Tor groups of the real Schwartz space vanish. -/
theorem ratUnit_schwartzTor_subsingleton (j : ℕ) (hj : 1 ≤ j) :
    Subsingleton Tor(ρ, j) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  let half : ULift.{0} ℂ := ULift.up ((2 : ℂ)⁻¹)
  have hhalf : half * (1 + 1) = 1 := by
    apply ULift.ext
    change (2 : ℂ)⁻¹ * (1 + 1) = 1
    norm_num
  let := (ratUnit_trivialRetract half hhalf).projective
  exact ModuleCat.isZero_iff_subsingleton.mp
    (Rep.isZero_Tor_succ_of_projective _ (Rep.trivial (ULift ℂ) Γ (ULift ℂ)) n)

end RationalUnits

section BarMaps

variable {Γ Δ E V : Type u} [CommGroup Γ] [CommGroup Δ]
  [AddCommGroup E] [Module ℂ E] [AddCommGroup V] [Module ℂ V]

/-- Apply a coefficient map on each summand and reindex the bar symbols. -/
private def mapBarChains (e : Γ →* Δ) (L : E →ₗ[ℂ] V) (n : ℕ) :
    ((Fin n → Γ) →₀ E) →ₗ[ℂ] ((Fin n → Δ) →₀ V) :=
  (Finsupp.lmapDomain V ℂ (fun g ↦ e ∘ g)).comp (Finsupp.mapRange.linearMap L)

private theorem mapBarChains_single (e : Γ →* Δ) (L : E →ₗ[ℂ] V) (n : ℕ)
    (g : Fin n → Γ) (f : E) :
    mapBarChains e L n (Finsupp.single g f) = Finsupp.single (e ∘ g) (L f) := by
  change Finsupp.mapDomain (fun h ↦ e ∘ h) (Finsupp.mapRange L (map_zero L) (Finsupp.single g f)) = _
  rw [Finsupp.mapRange_single, Finsupp.mapDomain_single]

private theorem mapBarChains_injective (e : Γ →* Δ) (L : E →ₗ[ℂ] V) (n : ℕ)
    (he : Function.Injective e) (hL : Function.Injective L) :
    Function.Injective (mapBarChains e L n) :=
  (Finsupp.mapDomain_injective (fun _ _ h ↦ funext fun i ↦ he (congrFun h i))).comp
    (Finsupp.mapRange_injective L (map_zero L) hL)

private theorem continuous_mapBarChains [TopologicalSpace E] [TopologicalSpace V]
    [PolynormableSpace ℂ V] (e : Γ →* Δ) (L : E →ₗ[ℂ] V) (hL : Continuous L) (n : ℕ) :
    @Continuous _ _ (SchwartzBar.chainTopology Γ E n) (SchwartzBar.chainTopology Δ V n)
      (mapBarChains e L n) := by
  let := SchwartzBar.chainTopology Γ E n
  let := SchwartzBar.chainTopology Δ V n
  let := (SchwartzBar.chainSeminorms (Γ := Δ) (E := V) n).toPolynormableSpace
  refine continuous_of_locallyConvexFinalTopology (X := fun _ : Fin n → Γ ↦ E)
    (Finsupp.lsingle (R := ℂ)) (mapBarChains e L n) ?_
  intro g
  change Continuous (fun f ↦ mapBarChains e L n (Finsupp.single g f))
  simp only [mapBarChains_single]
  exact (SchwartzBar.continuous_chainSingle n _).comp hL

private theorem mapBarChains_d (ρ : Representation ℂ Γ E) (τ : Representation ℂ Δ V)
    (e : Γ →* Δ) (L : E →ₗ[ℂ] V) (hL : ∀ g f, L (ρ g f) = τ (e g) (L f)) (n : ℕ)
    (c : (Fin (n + 1) → Γ) →₀ E) :
    let d₁ := groupHomology.inhomogeneousChains.d (Rep.of (SchwartzBar.leftRepresentation ρ)) n
    let d₂ := groupHomology.inhomogeneousChains.d (Rep.of (SchwartzBar.leftRepresentation τ)) n
    mapBarChains e L n (d₁ c) = d₂ (mapBarChains e L (n + 1) c) := by
  let d₁ := groupHomology.inhomogeneousChains.d (Rep.of (SchwartzBar.leftRepresentation ρ)) n
  let d₂ := groupHomology.inhomogeneousChains.d (Rep.of (SchwartzBar.leftRepresentation τ)) n
  change mapBarChains e L n (d₁ c) = d₂ (mapBarChains e L (n + 1) c)
  induction c using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero, map_zero, map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | single g f =>
    dsimp only [d₁, d₂]
    rw [mapBarChains_single e L (n + 1) g f, SchwartzBar.differential_single ρ n g f,
      SchwartzBar.differential_single τ n (e ∘ g) (L f)]
    simp only [map_add, map_sum, map_smul, mapBarChains_single, hL]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [Fin.comp_contractNth (· * ·) (· * ·) (fun x y ↦ map_mul e x y)]

private def mapBarComplex (ρ : Representation ℂ Γ E) (τ : Representation ℂ Δ V)
    (e : Γ →* Δ) (L : E →ₗ[ℂ] V) (hL : ∀ g f, L (ρ g f) = τ (e g) (L f)) :
    groupHomology.inhomogeneousChains (Rep.of (SchwartzBar.leftRepresentation ρ)) ⟶
      groupHomology.inhomogeneousChains (Rep.of (SchwartzBar.leftRepresentation τ)) where
  f j := ModuleCat.ofHom ((mapBarChains e L j).restrictScalars (ULift.{u} ℂ))
  comm' := by
    rintro _ j (rfl : j + 1 = _)
    rw [groupHomology.inhomogeneousChains.d_def, groupHomology.inhomogeneousChains.d_def]
    exact ModuleCat.hom_ext (LinearMap.ext fun c ↦ (mapBarChains_d ρ τ e L hL j c).symm)

end BarMaps

section Global

variable (F : Type u) [Field F] [NumberField F]

local notation "ρ" => schwartzBruhatUnitRepresentation.comp (IdeleGroup.unitEmbedding (𝓞 F) F)

local notation "Places" => HeightOneSpectrum (𝓞 F)
local notation "UnitsAt(" S ")" => ((S : Set Places).integer F)ˣ
local notation "LocalAction(" S ")" =>
  schwartzBruhatUnitRepresentation.comp (sUnitEmbedding F S)

private def sUnitToField (S : Finset Places) : UnitsAt(S) →* Fˣ :=
  Units.map ((S : Set Places).integer F).val.toMonoidHom

private theorem sUnitToField_injective (S : Finset Places) :
    Function.Injective (sUnitToField F S) :=
  Units.map_injective Subtype.val_injective

private theorem sUnitToField_exists (S : Finset Places) (g : Fˣ)
    (h : ∀ v : Places, v ∉ S → v.valuation F g.val ≤ 1 ∧ v.valuation F g.inv ≤ 1) :
    ∃ u : UnitsAt(S), sUnitToField F S u = g := by
  let u : UnitsAt(S) :=
    ⟨⟨g.val, fun v hv ↦ (h v hv).1⟩, ⟨g.inv, fun v hv ↦ (h v hv).2⟩,
      Subtype.ext g.val_inv, Subtype.ext g.inv_val⟩
  exact ⟨u, Units.ext rfl⟩

private theorem sUnitToField_intertwines (S : Finset Places) (g : UnitsAt(S))
    (f : SchwartzBruhat (Multiplicative (SAdeleRing F S))) :
    sAdeleSchwartzToGlobal F S (LocalAction(S) g f) =
      ρ (sUnitToField F S g) (sAdeleSchwartzToGlobal F S f) := by
  let gi := IdeleGroup.unitEmbedding (𝓞 F) F (sUnitToField F S g)
  let gInt : (integralAdelesOutside F S)ˣ :=
    Units.map (integralAdeleDiagonal F S).toMonoidHom g
  have hi : integralIdeleInsertion F S gInt = gi := Units.ext rfl
  have hp : Units.map (adeleProjection F S).toMonoidHom gi = sUnitEmbedding F S g :=
    Units.ext rfl
  change sAdeleSchwartzToGlobal F S (schwartzBruhatUnitTranslate (sUnitEmbedding F S g) f) =
    schwartzBruhatUnitTranslate gi (sAdeleSchwartzToGlobal F S f)
  rw [← hp, sAdeleSchwartzToGlobal_unitTranslate ⟨gInt, hi⟩ f]

/-- Fit the coefficients and the entries of all supported symbols into one local stage. -/
private theorem exists_localBarChain (j : ℕ)
    (c : (Fin j → Fˣ) →₀ SchwartzBruhat (Multiplicative 𝔸[F])) :
    ∃ (S : Finset Places) (a : (Fin j → UnitsAt(S)) →₀
        SchwartzBruhat (Multiplicative (SAdeleRing F S))),
      mapBarChains (sUnitToField F S) (sAdeleSchwartzToGlobal F S) j a = c := by
  classical
  choose T f hf using fun g : Fin j → Fˣ ↦ sAdeleSchwartzToGlobal_exhaustive F (c g)
  let U (g : Fˣ) : Finset Places :=
    (HeightOneSpectrum.Support.finite (𝓞 F) g.val).toFinset ∪
      (HeightOneSpectrum.Support.finite (𝓞 F) g.inv).toFinset
  let S := c.support.biUnion (fun g ↦ T g ∪ Finset.univ.biUnion (fun i ↦ U (g i)))
  have hT (g : c.support) : T g ⊆ S := fun v hv ↦
    Finset.mem_biUnion.mpr ⟨g, g.property, Finset.mem_union_left _ hv⟩
  have hU (g : c.support) (i : Fin j) : U (g.val i) ⊆ S := fun v hv ↦
    Finset.mem_biUnion.mpr ⟨g, g.property, Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hv⟩)⟩
  have h (g : c.support) (i : Fin j) : ∃ u : UnitsAt(S), sUnitToField F S u = g.val i := by
    apply sUnitToField_exists
    intro v hv
    have hnot : v ∉ U (g.val i) := fun hm ↦ hv (hU g i hm)
    simpa only [U, Finset.mem_union, Set.Finite.mem_toFinset, HeightOneSpectrum.Support,
      Set.mem_ofPred_eq, not_or, not_lt] using hnot
  choose a ha using h
  let fs (g : c.support) := sAdeleSchwartzTransition F (hT g) (f g)
  have hfs (g : c.support) : sAdeleSchwartzToGlobal F S (fs g) = c g :=
    (LinearMap.congr_fun (sAdeleSchwartzToGlobal_comp F (hT g)) (f g)).trans (hf g)
  refine ⟨S, ∑ g ∈ c.support.attach, Finsupp.single (a g) (fs g), ?_⟩
  simp only [map_sum, mapBarChains_single, show ∀ g : c.support, sUnitToField F S ∘ a g = g.val
      from fun g ↦ funext (ha g), hfs]
  exact (Finset.sum_attach c.support (fun g ↦ Finsupp.single g (c g))).trans (Finsupp.sum_single c)

/-- Paper: Theorem 6.3.2.1, p. 298. For principal ideles acting on
additive adelic tests, the closure of zero is the whole positive-degree Tor
with trivial complex coefficients. -/
theorem globalSchwartzTor_closure_zero (j : ℕ) (hj : 1 ≤ j) :
    letI := SchwartzBar.torTopology ρ j
    closure ({0} : Set Tor(ρ, j)) = univ := by
  let := SchwartzBar.cycleTopology ρ j
  let := SchwartzBar.torTopology ρ j
  apply (SchwartzBar.denseBoundaries_iff_closure_zero ρ j).mp
  intro z
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  let A := Rep.of (SchwartzBar.leftRepresentation ρ)
  let K := groupHomology.inhomogeneousChains A
  obtain ⟨T, a, ha⟩ := exists_localBarChain F (n + 1) (groupHomology.iCycles A (n + 1) z)
  let τ := LocalAction(T)
  let Aₜ := Rep.of (SchwartzBar.leftRepresentation τ)
  let Kₜ := groupHomology.inhomogeneousChains Aₜ
  let L := sAdeleSchwartzToGlobal F T
  let e := sUnitToField F T
  let hL := (sAdeleSchwartzToGlobal_isEmbedding F T)
  let I : Kₜ ⟶ K := mapBarComplex τ ρ e L (sUnitToField_intertwines F T)
  have hI (k : ℕ) : Function.Injective (I.f k) :=
    mapBarChains_injective e L k (sUnitToField_injective F T) hL.injective
  have hdz : K.d (n + 1) n (groupHomology.iCycles A (n + 1) z) = 0 := by
    have h := ConcreteCategory.congr_hom (K.iCycles_d (i := n + 1) (j := n)) z
    change K.d (n + 1) n (groupHomology.iCycles A (n + 1) z) =
      (0 : K.cycles (n + 1) ⟶ K.X n).hom z at h
    simpa only [ModuleCat.hom_zero, LinearMap.zero_apply] using h
  have hd : Kₜ.d (n + 1) n a = 0 := by
    apply hI n
    have h := ConcreteCategory.congr_hom (I.comm (n + 1) n) a
    change K.d (n + 1) n
      (mapBarChains e L (n + 1) a) = I.f n (Kₜ.d (n + 1) n a) at h
    rw [ha, hdz] at h
    exact h.symm.trans (map_zero (I.f n).hom).symm
  have hn : (ComplexShape.down ℕ).next (n + 1) = n :=
    (ComplexShape.down ℕ).next_eq' (show (ComplexShape.down ℕ).Rel (n + 1) n from rfl)
  let az := groupHomology.cyclesMk (A := Aₜ) (n + 1) n hn a hd
  let v := HomologicalComplex.cyclesMap I (n + 1)
  let := SchwartzBar.chainTopology Fˣ (SchwartzBruhat (Multiplicative 𝔸[F])) (n + 1)
  let := SchwartzBar.chainTopology (UnitsAt(T))
    (SchwartzBruhat (Multiplicative (SAdeleRing F T))) (n + 1)
  let := SchwartzBar.cycleTopology τ (n + 1)
  have hv (w : groupHomology.cycles Aₜ (n + 1)) :
      groupHomology.iCycles A (n + 1) (v w) =
        mapBarChains e L (n + 1) (groupHomology.iCycles Aₜ (n + 1) w) :=
    ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i I (n + 1)) w
  have hvaz : v az = z := by
    apply (SchwartzBar.isEmbedding_iCycles ρ (n + 1)).injective
    have hi : groupHomology.iCycles Aₜ (n + 1) az = a :=
      groupHomology.iCycles_mk (A := Aₜ) hn a hd
    rw [hv, hi]
    exact ha
  have hcv : Continuous v := by
    refine (SchwartzBar.isEmbedding_iCycles ρ (n + 1)).isInducing.continuous_iff.mpr ?_
    change Continuous (fun w ↦ groupHomology.iCycles A (n + 1) (v w))
    simp only [hv]
    exact (continuous_mapBarChains e L hL.continuous (n + 1)).comp
      (SchwartzBar.isEmbedding_iCycles τ (n + 1)).continuous
  have hboundary : v '' range (groupHomology.toCycles Aₜ (n + 2) (n + 1)) ⊆
      range (groupHomology.toCycles A (n + 2) (n + 1)) := by
    rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    refine ⟨I.f (n + 2) x, ?_⟩
    apply (SchwartzBar.isEmbedding_iCycles ρ (n + 1)).injective
    have h₁ := ConcreteCategory.congr_hom (K.toCycles_i (n + 2) (n + 1)) (I.f (n + 2) x)
    have h₂ := ConcreteCategory.congr_hom (Kₜ.toCycles_i (n + 2) (n + 1)) x
    have h₃ := ConcreteCategory.congr_hom (I.comm (n + 2) (n + 1)) x
    exact h₁.trans (h₃.trans
      ((congrArg (mapBarChains e L (n + 1)) h₂.symm).trans (hv _).symm))
  have hlocal := (SchwartzBar.denseBoundaries_iff_closure_zero τ (n + 1)).mpr
    (sLocalSchwartzTor_closure_zero F T (n + 1) hj)
  exact hvaz ▸ closure_mono hboundary
    (image_closure_subset_closure_image hcv ⟨az, hlocal az, rfl⟩)

/-- Paper: Theorem 6.3.2.1, p. 298. The maximal Hausdorff quotient of
each positive-degree global Tor is zero. -/
theorem globalSchwartzTor_hausdorffQuotient (j : ℕ) (hj : 1 ≤ j) :
    letI := SchwartzBar.torTopology ρ j
    Subsingleton (SeparationQuotient Tor(ρ, j)) := by
  let := SchwartzBar.torTopology ρ j
  let := SchwartzBar.torTopology_isTopologicalAddGroup ρ j
  exact subsingleton_separationQuotient_of_closure_singleton 0
    (globalSchwartzTor_closure_zero F j hj)

end Global

section Summary

/-- Paper: §6.4 (Summary), p. 299. For every finite set of rational finite
places, the S-unit bar boundaries are dense in cycles in positive degree.
This is the cycle form of `sLocalSchwartzTor_closure_zero` at the rational field. -/
theorem ratSLocalSchwartzBar_dense_boundaries (S : Finset (HeightOneSpectrum (𝓞 ℚ)))
    (j : ℕ) (hj : 1 ≤ j) :
    let ρ := schwartzBruhatUnitRepresentation.comp (sUnitEmbedding ℚ S)
    letI := SchwartzBar.cycleTopology ρ j
    DenseRange (groupHomology.toCycles (Rep.of (SchwartzBar.leftRepresentation ρ)) (j + 1) j) :=
  by
  exact (SchwartzBar.denseBoundaries_iff_closure_zero _ j).mpr
    (sLocalSchwartzTor_closure_zero ℚ S j hj)

/-- Paper: §6.4 (Summary), p. 299. For the action of all nonzero rational
numbers on adelic tests, the bar boundaries are dense in cycles in positive degree.
This is the cycle form of `globalSchwartzTor_closure_zero` at the rational field. -/
theorem ratGlobalSchwartzBar_dense_boundaries (j : ℕ) (hj : 1 ≤ j) :
    let ρ := schwartzBruhatUnitRepresentation.comp (IdeleGroup.unitEmbedding (𝓞 ℚ) ℚ)
    letI := SchwartzBar.cycleTopology ρ j
    DenseRange (groupHomology.toCycles (Rep.of (SchwartzBar.leftRepresentation ρ)) (j + 1) j) :=
  by
  exact (SchwartzBar.denseBoundaries_iff_closure_zero _ j).mpr
    (globalSchwartzTor_closure_zero ℚ j hj)

end Summary

end RiemannMasullo
