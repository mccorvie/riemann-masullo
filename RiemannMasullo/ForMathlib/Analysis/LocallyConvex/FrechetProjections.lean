module

public import RiemannMasullo.AppC_LCTVS.Sec1
import Mathlib.Analysis.LocallyConvex.Barrelled

/-! # Closed embeddings detected by countably many Fréchet projections -/

public section

open Function Set Topology

namespace RiemannMasullo

section LevelProjectionSeminorms

open Filter

private theorem inducing_of_finite_projection_sum {X Y : Type*}
    [AddCommGroup X] [Module ℂ X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [PolynormableSpace ℂ X]
    [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
    [PolynormableSpace ℂ Y] [BarrelledSpace ℂ Y]
    (u : X →L[ℂ] Y) (hu : Injective u) {W : ℕ → Submodule ℂ Y}
    (P : ℕ → Y →L[ℂ] Y) (hP : ∀ y, ∃ I : Finset ℕ,
      (∑ n ∈ I, P n y) = y ∧ ∀ n ∉ I, P n y = 0)
    (hW : ∀ n x, P n (u x) ∈ W n)
    (B : ∀ n, W n →L[ℂ] X) (hB : ∀ n y, u (B n y) = y.val) : IsInducing u := by
  classical
  rw [IsTopologicalAddGroup.isInducing_iff_nhds_zero]
  refine le_antisymm (by simpa only [map_zero] using (u.continuous.tendsto 0).le_comap) ?_
  intro U hU
  obtain ⟨p, hp, hpU⟩ := (PolynormableSpace.hasBasis_zero_ball ℂ X).mem_iff.mp hU
  have hloc (n : ℕ) : ∃ q : Seminorm ℂ Y, Continuous q ∧ ∀ y : W n, p (B n y) ≤ q y.val := by
    exact Seminorm.exists_le_comp_of_isInducing (p := p.comp (B n).toLinearMap)
      (hp.comp (B n).continuous) (f := (W n).subtype) IsInducing.subtypeVal
  choose q hq hle using hloc
  let b (I : Finset ℕ) : Seminorm ℂ Y := ∑ n ∈ I, (q n).comp (P n).toLinearMap
  have hb (I : Finset ℕ) (y : Y) : b I y = ∑ n ∈ I, q n (P n y) := by
    induction I using Finset.induction_on with
    | empty => simp [b]
    | insert n I hn ih => simp [b, Finset.sum_insert hn] at ih ⊢
  have hbd : BddAbove (range b) := by
    apply Seminorm.bddAbove_range_iff.mpr
    intro y
    obtain ⟨I, -, hI⟩ := hP y
    refine ⟨b I y, forall_mem_range.mpr fun J ↦ ?_⟩
    rw [hb, hb]
    calc
      ∑ n ∈ J, q n (P n y) = ∑ n ∈ J ∩ I, q n (P n y) := by
        symm
        apply Finset.sum_subset Finset.inter_subset_left
        intro n hn hni
        rw [hI n (fun hi ↦ hni (Finset.mem_inter.mpr ⟨hn, hi⟩)), map_zero]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
        (fun _ _ _ ↦ apply_nonneg _ _)
  have hcont := Seminorm.continuous_iSup b (fun I ↦ Seminorm.continuous_finsetSum
    (fun n _ ↦ (hq n).comp (P n).continuous)) hbd
  rw [← Seminorm.coe_iSup_eq hbd] at hcont
  refine ⟨(⨆ I, b I).ball 0 1, Seminorm.ball_mem_nhds hcont one_pos, fun x hx ↦ hpU ?_⟩
  obtain ⟨I, hI, -⟩ := hP (u x)
  let v (n : ℕ) := B n ⟨P n (u x), hW n x⟩
  have hv : (∑ n ∈ I, v n) = x := hu (by
    rw [map_sum]
    simpa only [v, hB] using hI)
  apply p.mem_ball_zero.mpr
  calc
    p x = p (∑ n ∈ I, v n) := congrArg p hv.symm
    _ ≤ ∑ n ∈ I, p (v n) := Finset.le_sum_of_subadditive p (map_zero p).le (map_add_le_add p) _ _
    _ ≤ b I (u x) := (Finset.sum_le_sum fun n _ ↦ hle n ⟨P n (u x), hW n x⟩).trans_eq (hb I _).symm
    _ ≤ (⨆ I, b I) (u x) := le_ciSup hbd I _
    _ < 1 := (Seminorm.mem_ball_zero _).mp hx

end LevelProjectionSeminorms

section LFInverseOnStage

private theorem leftInverse_on_frechet_image {X Y W : Type*}
    [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
    [ContinuousSMul ℂ Y] [T2Space Y]
    [AddCommGroup W] [Module ℂ W] [TopologicalSpace W]
    (hX : IsLFSpace X) (hW : IsFrechetTVS W) (u : X →L[ℂ] Y) (hu : Injective u)
    (j : W →L[ℂ] Y) (hj : ∀ w, j w ∈ u.toLinearMap.range) :
    ∃ R : W →L[ℂ] X, ∀ w, u (R w) = j w := by
  let Y₀ := u.toLinearMap.range
  let P := u.rangeRestrict
  let J := j.codRestrict Y₀ hj
  obtain ⟨Z, _, _, _, hZ, t, a, ha⟩ := hX.2
  let i (n : ℕ) := P.comp (a n)
  have hi (n : ℕ) : Injective (i n) := fun x y h ↦ ha.injective n (hu (congrArg Subtype.val h))
  have hmono (n : ℕ) : range (i n) ⊆ range (i (n + 1)) := by
    rintro _ ⟨z, rfl⟩
    exact ⟨t n z, congrArg P (DFunLike.congr_fun (ha.compatible n) z)⟩
  have hcov (y : Y₀) : ∃ n, y ∈ range (i n) := by
    obtain ⟨x, hx⟩ := y.property
    obtain ⟨n, z, hz⟩ := ha.exhaustive x
    exact ⟨n, z, Subtype.ext ((congrArg u hz).trans hx)⟩
  obtain ⟨n, g, hg⟩ := frechet_factorization hZ i hi hmono hcov hW J
  exact ⟨(a n).comp g, fun w ↦ congrArg Subtype.val (DFunLike.congr_fun hg w)⟩

end LFInverseOnStage

section ClosedEmbeddingByStages

/-- An injection from an LF space with closed image is a closed embedding if the target
has an increasing sequence of continuous projections fixing each vector eventually,
preserving the image, and meeting the image in Fréchet subspaces. -/
theorem closedEmbedding_of_frechet_projections {X Y : Type*}
    [AddCommGroup X] [Module ℂ X] [TopologicalSpace X] [IsTopologicalAddGroup X] [PolynormableSpace ℂ X]
    [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y] [ContinuousSMul ℂ Y]
    [T2Space Y] [PolynormableSpace ℂ Y] [BarrelledSpace ℂ Y]
    (u : X →L[ℂ] Y) (hu : Injective u) (hX : IsLFSpace X) (hcl : IsClosed (range u))
    (Q : ℕ → Y →L[ℂ] Y) (hF : ∀ n, IsFrechetTVS ((Q n).toLinearMap.range ⊓ u.toLinearMap.range : Submodule ℂ Y))
    (hcomp : ∀ n m, n ≤ m → ∀ y, Q m (Q n y) = Q n y)
    (hcover : ∀ y, ∃ N, ∀ n ≥ N, Q n y = y)
    (hmem : ∀ n y, y ∈ u.toLinearMap.range → Q n y ∈ u.toLinearMap.range) :
    IsClosedEmbedding u := by
  let W (n : ℕ) := (Q n).toLinearMap.range ⊓ u.toLinearMap.range
  have hInv (n : ℕ) : ∃ B : W n →L[ℂ] X, ∀ y, u (B y) = y.val :=
    leftInverse_on_frechet_image hX (hF n) u hu (W n).subtypeL fun y ↦ y.property.2
  choose B hB using hInv
  let P : ℕ → Y →L[ℂ] Y
    | 0 => Q 0
    | n + 1 => Q (n + 1) - Q n
  have hsum (y : Y) (n : ℕ) : (∑ j ∈ Finset.range (n + 1), P j y) = Q n y := by
    induction n with
    | zero => simp [P]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      change Q n y + (Q (n + 1) y - Q n y) = Q (n + 1) y
      abel
  have hP (y : Y) : ∃ I : Finset ℕ, (∑ n ∈ I, P n y) = y ∧ ∀ n ∉ I, P n y = 0 := by
    obtain ⟨N, hN⟩ := hcover y
    refine ⟨Finset.range (N + 1), (hsum y N).trans (hN N le_rfl), fun n hn ↦ ?_⟩
    have ht := Nat.le_of_not_lt (fun ht ↦ hn (Finset.mem_range.mpr ht))
    have hn0 : n ≠ 0 := by omega
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
    change Q (n + 1) y - Q n y = 0
    rw [hN (n + 1) (by omega), hN n (by omega), sub_self]
  have hPW (n : ℕ) (x : X) : P n (u x) ∈ W n := by
    let y := u x
    have hy : y ∈ u.toLinearMap.range := ⟨x, rfl⟩
    cases n with
    | zero => exact ⟨⟨y, rfl⟩, hmem 0 y hy⟩
    | succ n =>
      refine ⟨⟨y - Q n y, ?_⟩, (u.toLinearMap.range).sub_mem (hmem (n + 1) y hy) (hmem n y hy)⟩
      change Q (n + 1) (y - Q n y) = Q (n + 1) y - Q n y
      rw [map_sub, hcomp n (n + 1) n.le_succ]
  have hind := inducing_of_finite_projection_sum u hu P hP hPW B hB
  exact ⟨⟨hind, hu⟩, hcl⟩

end ClosedEmbeddingByStages

end RiemannMasullo
