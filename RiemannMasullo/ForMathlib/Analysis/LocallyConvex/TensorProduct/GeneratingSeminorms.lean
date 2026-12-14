module

public import RiemannMasullo.ForMathlib.Analysis.LocallyConvex.TensorProduct.Bounded

/-! # Generating seminorms on a dense image of a locally convex tensor product -/

public section

open Function Set Topology
open scoped TensorProduct

namespace RiemannMasullo

private theorem le_topology_withSeminorms {E ι : Type*} [AddCommGroup E] [Module ℂ E]
    [t : TopologicalSpace E] [IsTopologicalAddGroup E] {u : TopologicalSpace E}
    {P : ι → Seminorm ℂ E} (hP : WithSeminorms (topology := u) P)
    (hc : ∀ i, Continuous[t, _] (P i)) : t ≤ u :=
  continuous_id_iff_le.mp (@WithSeminorms.continuous_of_continuous_comp ℂ ℂ E E ι
    _ _ _ _ _ _ (RingHom.id ℂ) _ P t _ u hP (LinearMap.id (R := ℂ)) hc)

section WithSeminormsDense

private theorem withSeminorms_of_dense_linearMap {X Y ι : Type*}
    [AddCommGroup X] [Module ℂ X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [AddCommGroup Y] [Module ℂ Y] [t : TopologicalSpace Y] [PolynormableSpace ℂ Y]
    (q : SeminormFamily ℂ Y ι) (hq : ∀ i, Continuous (q i))
    (j : X →ₗ[ℂ] Y) (hj : Continuous j) (hd : DenseRange j)
    (he : @IsInducing X Y _ q.moduleFilterBasis.topology j) : WithSeminorms q := by
  let hTopY := PolynormableSpace.isTopologicalAddGroup ℂ Y
  have horig := PolynormableSpace.withSeminorms ℂ Y
  let u := q.moduleFilterBasis.topology
  have hu : WithSeminorms (topology := u) q := ⟨rfl⟩
  have htu : t ≤ u := @le_topology_withSeminorms Y _ _ _ t hTopY u q hu hq
  have hcont : @Continuous Y Y t u id := continuous_id_iff_le.mpr htu
  refine WithSeminorms.mk (topology := t) (le_antisymm htu ?_)
  let : TopologicalSpace Y := u
  let : IsTopologicalAddGroup Y := hu.isTopologicalAddGroup
  let : PolynormableSpace ℂ Y := hu.toPolynormableSpace
  refine @le_topology_withSeminorms Y _ _ _ u hu.isTopologicalAddGroup t _ horig ?_
  intro p
  have hp : Continuous (p.val.comp j) :=
    @Continuous.comp X Y ℝ _ t _ j p.val p.property hj
  obtain ⟨Q, hQ, hle⟩ := Seminorm.exists_le_comp_of_isInducing hp he
  have hevery (y : Y) : p.val y ≤ Q y := by
    let : TopologicalSpace Y := t
    have hQold : @Continuous Y ℝ t _ Q :=
      @Continuous.comp Y Y ℝ t u _ _ _ hQ hcont
    have hclosed : @IsClosed Y t {z | p.val z ≤ Q z} := isClosed_le p.property hQold
    have hr : range j ⊆ {z | p.val z ≤ Q z} := by rintro _ ⟨x, rfl⟩; exact hle x
    exact closure_minimal hr hclosed (hd y)
  exact Seminorm.continuous_of_le hQ hevery

end WithSeminormsDense


section TensorEvaluationTopology

private theorem withSeminorms_of_tensor_evaluations {X Y W I J : Type*}
    [AddCommGroup X] [Module ℂ X] [TopologicalSpace X] [PolynormableSpace ℂ X] [T2Space X]
    [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y] [PolynormableSpace ℂ Y] [T2Space Y]
    [AddCommGroup W] [Module ℂ W] [t : TopologicalSpace W] [hPol : PolynormableSpace ℂ W]
    (hc : @IsHomeomorph (InductiveTensor X Y) (InjectiveTensor X Y) _ _ id)
    {p : SeminormFamily ℂ X I} {q : SeminormFamily ℂ Y J} (hp : WithSeminorms p) (hq : WithSeminorms q)
    {A : I → Type*} {B : J → Type*} (a : ∀ i, A i → StrongDual ℂ X) (b : ∀ j, B j → StrongDual ℂ Y)
    (ha : ∀ i x {M : ℝ}, 0 ≤ M → (∀ s, ‖a i s x‖ ≤ M) → p i x ≤ M)
    (hb : ∀ j y {M : ℝ}, 0 ≤ M → (∀ t, ‖b j t y‖ ≤ M) → q j y ≤ M)
    (v : InductiveTensor X Y →ₗ[ℂ] W) (hv : Continuous v) (hd : DenseRange v)
    (r : SeminormFamily ℂ W (I × J)) (hr : ∀ ij, Continuous (r ij))
    (hbound : ∀ i j s t z, ‖tensorDualForm (a i s) (b j t) z‖ ≤ r (i, j) (v z)) :
    WithSeminorms r := by
  let hTopW := PolynormableSpace.isTopologicalAddGroup ℂ W
  let u := r.moduleFilterBasis.topology
  have hu : WithSeminorms (topology := u) r := ⟨rfl⟩
  have htu : t ≤ u := @le_topology_withSeminorms W _ _ _ t hTopW u r hu hr
  have hid : @Continuous W W t u id := continuous_id_iff_le.mpr htu
  let w : InjectiveTensor X Y →ₗ[ℂ] W := v
  have hback : @Continuous (InjectiveTensor X Y) (InductiveTensor X Y) _ _ id :=
    hc.isInducing.continuous_iff.mpr (@continuous_id (InjectiveTensor X Y) _)
  have hv' : @Continuous (InjectiveTensor X Y) W _ t w :=
    @Continuous.comp (InjectiveTensor X Y) (InductiveTensor X Y) W _ _ t _ _ hv hback
  have hw : @Continuous (InjectiveTensor X Y) W _ u w :=
    @Continuous.comp (InjectiveTensor X Y) W W _ t u _ _ hid hv'
  have he : @IsEmbedding (InjectiveTensor X Y) W _ u w := by
    let : TopologicalSpace W := u
    let : IsTopologicalAddGroup W := hu.isTopologicalAddGroup
    exact injectiveTensor_isEmbedding_of_generating_evaluations hp hq a b ha hb w hw
      fun i j ↦ ⟨r (i, j), hu.continuous_seminorm (i, j), hbound i j⟩
  exact @withSeminorms_of_dense_linearMap (InductiveTensor X Y) W (I × J)
    _ _ _ _ _ _ t hPol r hr v hv hd (he.isInducing.comp hc.isInducing)

end TensorEvaluationTopology

section Comparison

universe a b
/-- If the factor seminorms are suprema of evaluations, their products generate the
topology on a locally convex space receiving a dense inductive tensor of nuclear
Fréchet and Fréchet factors. The joint suprema are assumed continuous on that space. -/
theorem withSeminorms_of_dense_nuclear_tensor_evaluations {X : Type a} {Y : Type b} {W I J : Type*}
    [AddCommGroup X] [Module ℂ X] [TopologicalSpace X] [PolynormableSpace ℂ X] [T2Space X]
    [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y] [PolynormableSpace ℂ Y] [T2Space Y]
    [AddCommGroup W] [Module ℂ W] [TopologicalSpace W] [PolynormableSpace ℂ W]
    (hX : IsFrechetTVS X) (hY : IsFrechetTVS Y) (hn : IsNuclearTVS.{b} X)
    {p : SeminormFamily ℂ X I} {q : SeminormFamily ℂ Y J} (hp : WithSeminorms p) (hq : WithSeminorms q)
    {A : I → Type*} {B : J → Type*} (a : ∀ i, A i → StrongDual ℂ X) (b : ∀ j, B j → StrongDual ℂ Y)
    (ha : ∀ i x, IsLUB (range fun s ↦ ‖a i s x‖) (p i x))
    (hb : ∀ j y, IsLUB (range fun t ↦ ‖b j t y‖) (q j y))
    (v : InductiveTensor X Y →L[ℂ] W) (hd : DenseRange v)
    (c : ∀ i j, A i → B j → W →ₗ[ℂ] ℂ)
    (hc : ∀ i j s t x y, c i j s t (v (x ⊗ₜ[ℂ] y)) = a i s x * b j t y)
    (r : SeminormFamily ℂ W (I × J)) (hr : ∀ ij, Continuous (r ij))
    (hval : ∀ i j x, IsLUB (range fun st : A i × B j ↦ ‖c i j st.1 st.2 x‖) (r (i,j) x)) :
    WithSeminorms r := by
  have ht : @IsHomeomorph (InductiveTensor X Y) (InjectiveTensor X Y) _ _ id :=
    hn.tensorComparison.comp (inductiveTensor_to_projectiveTensor_of_frechet hX hY)
  refine withSeminorms_of_tensor_evaluations ht hp hq a b
    (fun i x _ _ h ↦ (ha i x).2 (forall_mem_range.mpr h))
    (fun j y _ _ h ↦ (hb j y).2 (forall_mem_range.mpr h)) v.toLinearMap v.continuous hd r hr ?_
  intro i j s t z
  have h : tensorDualForm (a i s) (b j t) = (c i j s t).comp v.toLinearMap :=
    TensorProduct.ext' fun x y ↦ (tensorDualForm_tmul _ _ _ _).trans (hc i j s t x y).symm
  exact (h ▸ (hval i j (v z)).1 (mem_range_self (s,t)))

end Comparison

end RiemannMasullo
