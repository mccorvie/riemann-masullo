module

public import RiemannMasullo.Ch04_ThetaZSpaces.Sec3b

/-! # A flat archimedean test

The example at the identity is used in Chapter 9, §9.1.
-/

@[expose] public noncomputable section

namespace RiemannMasullo

open Function Set in
open scoped Topology in
/-- An archimedean flat Schwartz function can take the value one at the identity. -/
theorem exists_archimedeanFlatSchwartz_one (ι κ : Type*) [Fintype ι] [Fintype κ] :
    ∃ h : archimedeanFlatSchwartz (ι := ι) (κ := κ), h.val (1, 1) = 1 := by
  let U : Set ((ι → ℝ) × (κ → ℂ)) :=
    {x | (∀ i, x.1 i ≠ 0) ∧ (∀ j, x.2 j ≠ 0)}
  have hU : IsOpen U := by
    rw [show U = (⋂ i, {x : (ι → ℝ) × (κ → ℂ) | x.1 i ≠ 0}) ∩
      ⋂ j, {x : (ι → ℝ) × (κ → ℂ) | x.2 j ≠ 0} from by ext x; simp [U]]
    exact (isOpen_iInter_of_finite fun i ↦
      isOpen_ne_fun ((continuous_apply i).comp continuous_fst) continuous_const).inter
      (isOpen_iInter_of_finite fun j ↦
        isOpen_ne_fun ((continuous_apply j).comp continuous_snd) continuous_const)
  have h1 : ((1, 1) : (ι → ℝ) × (κ → ℂ)) ∈ U := by simp [U]
  obtain ⟨u, hsupport, hcompact, hsmooth, -, hvalue⟩ :=
    exists_contDiff_tsupport_subset (n := ⊤) (hU.mem_nhds h1)
  let g := Complex.ofRealCLM ∘ u
  have hgSupport : tsupport g ⊆ U := (tsupport_comp_subset rfl _).trans hsupport
  have hgCompact : HasCompactSupport g := hcompact.comp_left rfl
  let f := hgCompact.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hsmooth)
  have hf : f ∈ archimedeanFlatSchwartz := by
    refine mem_archimedeanFlatSchwartz_of_tsupport f (Set.disjoint_left.mpr ?_)
    intro x hx hw
    have hxU := hgSupport hx
    rcases hw with ⟨i, hi⟩ | ⟨j, hj⟩
    · exact hxU.1 i hi
    · exact hxU.2 j hj
  refine ⟨⟨f, hf⟩, ?_⟩
  change (u (1, 1) : ℂ) = 1
  simp [hvalue]

end RiemannMasullo
