module

public import RiemannMasullo.AppD_SchwartzBruhat.Sec1a
import RiemannMasullo.ForMathlib.Analysis.Distribution.DixmierMalliavin
import RiemannMasullo.ForMathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Instances.AddCircle.Defs

/-!
# Dixmier–Malliavin along a line in an elementary group

The elementary groups `ℝᵐ × (ℝ/ℤ)ⁿ × ℤʳ × D` of Appendix D (`ElementaryLieGroup`), with `D` a
finite discrete group, carry the translations `x ↦ x + elementaryCover (t • v) 0 0` along a
vector `v` of the covering space `ℝᵐ × ℝⁿ`.

* `elementaryLieGroup_schwartz_of_compactSupport`: a compactly supported function that is smooth
  on the cover of every discrete fibre is an elementary Schwartz function.
* `elementaryLieGroup_direction_fibre`: a compactly supported elementary Schwartz function carried
  by one discrete fibre is `φ ⋆ᵥ h₁ + ψ ⋆ᵥ h` for test functions `φ`, `ψ` on the line.
* `elementaryLieGroup_direction_factorization`: every compactly supported elementary Schwartz
  function is a finite sum of functions `φ ⋆ᵥ h₁` (J. Dixmier, P. Malliavin, Bull. Sci. Math. (2)
  102 (1978), 307–330, §2 and Théorème 3.1 for a one-parameter group).
* `exists_elementaryCover_smul_eq`: every continuous additive homomorphism from `ℝ` to the
  elementary group is `t ↦ elementaryCover (t • v) 0 0`.
* `elementaryLieGroup_eq_zero_of_forall_nsmul`: elementary groups have no small subgroups.

The first three lemmas were private in `Ch10_TraceSpectral/Sec4a_Isolated.lean`.
-/

@[expose] public noncomputable section

open Function Set MeasureTheory

namespace RiemannMasullo

section ElementaryDirection

/-- A compactly supported function on the elementary group that is smooth on the cover of
every discrete fibre is an elementary Schwartz function. This repeats the private
`elementarySchwartz_of_compactSupport` of Appendix D, §1. -/
theorem elementaryLieGroup_schwartz_of_compactSupport {m n r : ℕ} {F : Type}
    [AddCommGroup F] [Fintype F] [TopologicalSpace F] [DiscreteTopology F]
    {f : ElementaryLieGroup m n r F → ℂ}
    (hf : ∀ a b, ContDiff ℝ (⊤ : ℕ∞) (fun xt ↦ f (elementaryCover xt a b)))
    (hc : HasCompactSupport f) :
    f ∈ elementarySchwartzSubmodule m n r F := by
  classical
  refine ⟨hf, fun i ↦ ?_⟩
  let Em := EuclideanSpace ℝ (Fin m)
  let N := EuclideanSpace ℝ (Fin n)
  let T := Fin n → AddCircle (1 : ℝ)
  let Z := Fin r → ℤ
  let q (v : N) : T := fun j ↦ (v j : AddCircle (1 : ℝ))
  have hq : IsOpenQuotientMap q := (IsOpenQuotientMap.piMap
    (fun _ ↦ QuotientAddGroup.isOpenQuotientMap_mk)).comp
    (PiLp.homeomorph 2 (fun _ : Fin n ↦ ℝ)).isOpenQuotientMap
  let lift (t : T) := hq.surjective.hasRightInverse.choose t
  have hl (t : T) : q (lift t) = t := hq.surjective.hasRightInverse.choose_spec t
  let d (y : ElementaryLieGroup m n r F) := elementaryPartial f i.2.1 i.2.2.1
    (y.1, lift y.2.1) y.2.2.1 y.2.2.2
  have hd (v : Em × N) (z : Z) (b : F) :
      d (elementaryCover v z b) = elementaryPartial f i.2.1 i.2.2.1 v z b := by
    apply (elementaryPartial_descends _ _ _ _ _ (hf z b)).2
    exact Prod.ext rfl (Prod.ext (hl (q v.2)) rfl)
  have hdc : Continuous d := by
    apply (Homeomorph.prodAssoc Em T (Z × F)).isQuotientMap.continuous_iff.mpr
    apply continuous_prod_of_discrete_right.mpr
    intro z
    apply (IsOpenQuotientMap.id.prodMap hq).continuous_comp_iff.mp
    exact ((elementaryPartial_descends _ _ _ _ _ (hf z.1 z.2)).1.continuous).congr
      (fun w ↦ (hd w z.1 z.2).symm)
  have hdz {y : ElementaryLieGroup m n r F} (hy : y ∉ tsupport f) : d y = 0 := by
    let v : Em × N := (y.1, lift y.2.1)
    let p (w : Em × N) := elementaryCover w y.2.2.1 y.2.2.2
    have hp : Continuous p :=
      continuous_fst.prodMk ((hq.continuous.comp continuous_snd).prodMk continuous_const)
    have hpv : p v = y := Prod.ext rfl (Prod.ext (hl y.2.1) rfl)
    have hv : v ∉ tsupport (f ∘ p) := fun hv ↦ hy (hpv ▸ tsupport_comp_subset_preimage f hp hv)
    have h0 (j : ℕ) : iteratedFDeriv ℝ j (f ∘ p) v = 0 := by
      by_contra hn
      exact hv (support_iteratedFDeriv_subset j hn)
    dsimp only [d, elementaryPartial]
    change (iteratedFDeriv ℝ _ (f ∘ p) v) _ = 0
    rw [h0]
    rfl
  let w (y : ElementaryLieGroup m n r F) : ℂ :=
    ((∏ j, (y.1 j : ℂ) ^ i.1 j) * (∏ j, (y.2.2.1 j : ℂ) ^ i.2.2.2 j)) * d y
  have hw : Continuous w := by
    apply Continuous.mul _ hdc
    apply Continuous.mul
    · fun_prop
    · exact (continuous_of_discreteTopology (f := fun z : Z ↦ ∏ j, (z j : ℂ) ^ i.2.2.2 j)).comp
        (continuous_fst.comp (continuous_snd.comp continuous_snd))
  have hwK : HasCompactSupport w := HasCompactSupport.intro hc fun y hy ↦ by simp [w, hdz hy]
  obtain ⟨C,hC⟩ := hw.bounded_above_of_compact_support hwK
  apply lt_of_le_of_lt (b := ENNReal.ofReal C) _ ENNReal.ofReal_lt_top
  refine iSup_le fun v ↦ iSup_le fun a ↦ iSup_le fun b ↦ ?_
  rw [ENNReal.coe_nnreal_eq]
  apply ENNReal.ofReal_le_ofReal
  have h := hC (elementaryCover v a b)
  dsimp only [w] at h
  rw [hd] at h
  exact h

/-- One-parameter Dixmier–Malliavin on the elementary group for a function supported on
one discrete fibre `d`: the two-term factorization `h = φ ⋆ᵥ h₁ + ψ ⋆ᵥ h`. The fibre is
lifted to `ℝᵐ × ℝⁿ`, where the function is periodic in the torus coordinates, and
`dixmierMalliavin_periodic_direction` applies. -/
theorem elementaryLieGroup_direction_fibre {m n r : ℕ} {D : Type}
    [AddCommGroup D] [Fintype D] [TopologicalSpace D] [DiscreteTopology D]
    (h : ElementarySchwartz m n r D)
    (hh : HasCompactSupport (h : ElementaryLieGroup m n r D → ℂ))
    (v : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) (d : (Fin r → ℤ) × D)
    (hd : ∀ g : ElementaryLieGroup m n r D, g.2.2 ≠ d → h g = 0) :
    ∃ (φ ψ : ℝ → ℂ) (h₁ : ElementarySchwartz m n r D),
      ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧ ContDiff ℝ (⊤ : ℕ∞) ψ ∧
      HasCompactSupport ψ ∧ HasCompactSupport (h₁ : ElementaryLieGroup m n r D → ℂ) ∧
      ∀ x, h x = (∫ t : ℝ, φ t * h₁ (x + elementaryCover (t • v) 0 0)) +
        ∫ t : ℝ, ψ t * h (x + elementaryCover (t • v) 0 0) := by
  classical
  let G := ElementaryLieGroup m n r D
  let e₁ := EuclideanSpace.equiv (Fin m) ℝ
  let e₂ := EuclideanSpace.equiv (Fin n) ℝ
  let P : ((Fin m → ℝ) × (Fin n → ℝ)) ≃L[ℝ]
      (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) := e₁.symm.prodCongr e₂.symm
  let Fh : (Fin m → ℝ) × (Fin n → ℝ) → ℂ := fun w ↦ h (elementaryCover (P w) d.1 d.2)
  have hFh : ContDiff ℝ (⊤ : ℕ∞) Fh := (h.property.1 d.1 d.2).comp P.contDiff
  have hint (k : ℤ) : ((k : ℝ) : AddCircle (1 : ℝ)) = 0 :=
    (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨k, by simp⟩
  have hcover (x : Fin m → ℝ) (t : Fin n → ℝ) (k : Fin n → ℤ) (c : (Fin r → ℤ) × D) :
      (elementaryCover (P (x, fun j ↦ t j + k j)) c.1 c.2 : G) =
        elementaryCover (P (x, t)) c.1 c.2 := by
    refine Prod.ext rfl (Prod.ext (funext fun j ↦ ?_) rfl)
    change ((t j + k j : ℝ) : AddCircle (1 : ℝ)) = (t j : AddCircle (1 : ℝ))
    rw [AddCircle.coe_add, hint, add_zero]
  let K : Set (Fin m → ℝ) := (fun g : G ↦ e₁ g.1) '' tsupport (h : G → ℂ)
  have hK : IsCompact K := hh.isCompact.image (e₁.continuous.comp continuous_fst)
  have hFK (x : Fin m → ℝ) (t : Fin n → ℝ) (hx : x ∉ K) : Fh (x, t) = 0 := by
    by_contra h0
    exact hx ⟨_, subset_tsupport _ h0, e₁.apply_symm_apply x⟩
  obtain ⟨F₁, φ, ψ, hF₁, hper₁, hF₁K, hφ, hφc, hψ, hψc, heq⟩ :=
    dixmierMalliavin_periodic_direction (e₁ v.1) (e₂ v.2) Fh hFh
      (fun x t k ↦ congrArg h (hcover x t k d)) K hK hFK
  choose sec hsec using fun z : AddCircle (1 : ℝ) ↦ QuotientAddGroup.mk_surjective z
  let h₁f : G → ℂ := fun g ↦ if g.2.2 = d then F₁ (e₁ g.1, fun j ↦ sec (g.2.1 j)) else 0
  have star (w : (Fin m → ℝ) × (Fin n → ℝ)) (c : (Fin r → ℤ) × D) :
      h₁f (elementaryCover (P w) c.1 c.2) = if c = d then F₁ w else 0 := by
    by_cases hc : c = d
    · have hk : ∀ j, ∃ k : ℤ, sec ((w.2 j : ℝ) : AddCircle (1 : ℝ)) = w.2 j + k := fun j ↦ by
        have h0 : ((sec ((w.2 j : ℝ) : AddCircle (1 : ℝ)) - w.2 j : ℝ) :
            AddCircle (1 : ℝ)) = 0 := by
          rw [AddCircle.coe_sub]
          exact sub_eq_zero.mpr (hsec _)
        obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp h0
        exact ⟨k, by simp at hk; linarith⟩
      choose k hk using hk
      have e : h₁f (elementaryCover (P w) c.1 c.2) = F₁ (w.1, fun j ↦ w.2 j + k j) := by
        change (if (c.1, c.2) = d then
          F₁ (e₁ (e₁.symm w.1), fun j ↦ sec ((w.2 j : ℝ) : AddCircle (1 : ℝ))) else 0) = _
        rw [ite_eq_left (show (c.1, c.2) = d from hc), e₁.apply_symm_apply]
        exact congrArg F₁ (Prod.ext rfl (funext hk))
      rw [e, hper₁, ite_eq_left hc]
    · change (if (c.1, c.2) = d then _ else 0) = _
      rw [ite_eq_right (show ¬(c.1, c.2) = d from hc), ite_eq_right hc]
  have hsm (a : Fin r → ℤ) (b : D) :
      ContDiff ℝ (⊤ : ℕ∞) (fun xt ↦ h₁f (elementaryCover xt a b)) := by
    have e : (fun xt ↦ h₁f (elementaryCover xt a b)) =
        fun xt ↦ if (a, b) = d then F₁ (P.symm xt) else 0 := funext fun xt ↦ by
      have := star (P.symm xt) (a, b)
      rwa [P.apply_symm_apply] at this
    rw [e]
    by_cases hc : (a, b) = d
    · simp only [ite_eq_left hc]
      exact hF₁.comp P.symm.contDiff
    · simp only [ite_eq_right hc]
      exact contDiff_const
  have hh₁c : HasCompactSupport h₁f := by
    have hKc : IsCompact ((e₁.symm '' K) ×ˢ ((univ : Set (Fin n → AddCircle (1 : ℝ))) ×ˢ
        ({d} : Set ((Fin r → ℤ) × D)))) :=
      (hK.image e₁.symm.continuous).prod (isCompact_univ.prod isCompact_singleton)
    refine HasCompactSupport.intro hKc fun g hg ↦ ?_
    by_cases hc : g.2.2 = d
    · have hx : e₁ g.1 ∉ K := fun hx ↦
        hg ⟨⟨_, hx, e₁.symm_apply_apply g.1⟩, mem_univ _, hc⟩
      change (if g.2.2 = d then _ else 0) = 0
      rw [ite_eq_left hc]
      exact hF₁K _ _ hx
    · change (if g.2.2 = d then _ else 0) = 0
      rw [ite_eq_right hc]
  let h₁ : ElementarySchwartz m n r D :=
    ⟨h₁f, elementaryLieGroup_schwartz_of_compactSupport hsm hh₁c⟩
  refine ⟨φ, ψ, h₁, hφ, hφc, hψ, hψc, hh₁c, fun x ↦ ?_⟩
  obtain ⟨t₀, ht₀⟩ := elementaryCover_surjective x.2.2.1 x.2.2.2 x.1 x.2.1
  let w : (Fin m → ℝ) × (Fin n → ℝ) := P.symm (x.1, t₀)
  let c : (Fin r → ℤ) × D := x.2.2
  have hx : x = elementaryCover (P w) c.1 c.2 := by
    rw [P.apply_symm_apply]
    exact ht₀.symm
  have hshift (t : ℝ) : x + elementaryCover (t • v) 0 0 =
      elementaryCover (P (w + t • (e₁ v.1, e₂ v.2))) c.1 c.2 := by
    have hv : P (e₁ v.1, e₂ v.2) = v :=
      Prod.ext (e₁.symm_apply_apply v.1) (e₂.symm_apply_apply v.2)
    rw [map_add, map_smul, hv, hx]
    refine Prod.ext rfl (Prod.ext (funext fun j ↦ ?_) (Prod.ext (add_zero _) (add_zero _)))
    exact (AddCircle.coe_add (1 : ℝ) _ _).symm
  have h1 (t : ℝ) : h₁ (x + elementaryCover (t • v) 0 0) =
      if c = d then F₁ (w + t • (e₁ v.1, e₂ v.2)) else 0 := by
    rw [hshift]
    exact star _ c
  by_cases hc : c = d
  · have h2 (t : ℝ) : h (x + elementaryCover (t • v) 0 0) = Fh (w + t • (e₁ v.1, e₂ v.2)) := by
      rw [hshift, hc]
    have h3 : h x = Fh w := by rw [hx, hc]
    simp only [h1, h2, h3, ite_eq_left hc]
    exact heq w
  · have h2 (t : ℝ) : h (x + elementaryCover (t • v) 0 0) = 0 := by
      rw [hshift]
      exact hd _ hc
    have h3 : h x = 0 := hd x hc
    simp only [h1, h2, h3, ite_eq_right hc, mul_zero, integral_zero, add_zero]

/-- Dixmier–Malliavin for one one-parameter subgroup of the elementary group
`ℝᵐ × (ℝ/ℤ)ⁿ × ℤʳ × D`. For a vector `v` of the covering space `ℝᵐ × ℝⁿ`, each compactly
supported elementary Schwartz function `h` is a finite sum of functions
`x ↦ ∫ φ t * h₁ (x + elementaryCover (t • v) 0 0) dt` with `φ` a test function on the line
and `h₁` a compactly supported elementary Schwartz function (J. Dixmier, P. Malliavin, Bull.
Sci. Math. (2) 102 (1978), 307–330, §2 and Théorème 3.1 for a one-parameter group).
The function is split over the finitely many discrete fibres that meet its support, and
`elementaryLieGroup_direction_fibre` applies on each fibre. -/
theorem elementaryLieGroup_direction_factorization {m n r : ℕ} {D : Type}
    [AddCommGroup D] [Fintype D] [TopologicalSpace D] [DiscreteTopology D]
    (h : ElementarySchwartz m n r D)
    (hh : HasCompactSupport (h : ElementaryLieGroup m n r D → ℂ))
    (v : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    (h : ElementaryLieGroup m n r D → ℂ) ∈ AddSubmonoid.closure
      {θ : ElementaryLieGroup m n r D → ℂ | ∃ (φ : ℝ → ℂ) (h₁ : ElementarySchwartz m n r D),
        ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧
        HasCompactSupport (h₁ : ElementaryLieGroup m n r D → ℂ) ∧
        θ = fun x ↦ ∫ t : ℝ, φ t * h₁ (x + elementaryCover (t • v) 0 0)} := by
  classical
  let G := ElementaryLieGroup m n r D
  have hfin : ((fun g : G ↦ g.2.2) '' tsupport (h : G → ℂ)).Finite :=
    (hh.isCompact.image (continuous_snd.comp continuous_snd)).finite_of_discrete
  let hf (d : (Fin r → ℤ) × D) : G → ℂ := fun g ↦ if g.2.2 = d then h g else 0
  have hfs (d : (Fin r → ℤ) × D) (a : Fin r → ℤ) (b : D) :
      ContDiff ℝ (⊤ : ℕ∞) (fun xt ↦ hf d (elementaryCover xt a b)) := by
    by_cases hc : (a, b) = d
    · have e : (fun xt ↦ hf d (elementaryCover xt a b)) = fun xt ↦ h (elementaryCover xt a b) :=
        funext fun xt ↦ ite_eq_left hc
      rw [e]
      exact h.property.1 a b
    · have e : (fun xt ↦ hf d (elementaryCover xt a b)) = fun _ ↦ 0 :=
        funext fun xt ↦ ite_eq_right hc
      rw [e]
      exact contDiff_const
  have hfc (d : (Fin r → ℤ) × D) : HasCompactSupport (hf d) :=
    hh.mono fun g hg h0 ↦ hg (by
      change (if g.2.2 = d then h g else 0) = 0
      rw [h0, ite_self])
  let hd (d : (Fin r → ℤ) × D) : ElementarySchwartz m n r D :=
    ⟨hf d, elementaryLieGroup_schwartz_of_compactSupport (hfs d) (hfc d)⟩
  have hsum : (h : G → ℂ) = ∑ d ∈ hfin.toFinset, (hd d : G → ℂ) := by
    funext g
    rw [Finset.sum_apply]
    change h g = ∑ d ∈ hfin.toFinset, if g.2.2 = d then h g else 0
    rw [Finset.sum_ite_eq hfin.toFinset g.2.2 (fun _ ↦ h g)]
    split_ifs with hg
    · rfl
    · by_contra h0
      exact hg (hfin.mem_toFinset.mpr ⟨g, subset_tsupport _ h0, rfl⟩)
  rw [hsum]
  refine sum_mem fun d _ ↦ ?_
  obtain ⟨φ, ψ, h₁, hφ, hφc, hψ, hψc, hh₁, heq⟩ :=
    elementaryLieGroup_direction_fibre (hd d) (hfc d) v d (fun g hg ↦ ite_eq_right hg)
  rw [show ((hd d : ElementarySchwartz m n r D) : G → ℂ) =
    (fun x ↦ ∫ t : ℝ, φ t * h₁ (x + elementaryCover (t • v) 0 0)) +
      (fun x ↦ ∫ t : ℝ, ψ t * (hd d) (x + elementaryCover (t • v) 0 0)) from funext heq]
  exact add_mem (AddSubmonoid.subset_closure ⟨φ, h₁, hφ, hφc, hh₁, rfl⟩)
    (AddSubmonoid.subset_closure ⟨ψ, hd d, hψ, hψc, hfc d, rfl⟩)

end ElementaryDirection

section OneParameter

/-- A continuous additive homomorphism `ρ` from the real line to the elementary group
`ℝᵐ × (ℝ/ℤ)ⁿ × ℤʳ × D` runs along a line of the covering space: `ρ t = elementaryCover (t • v) 0 0`
for a vector `v` of `ℝᵐ × ℝⁿ`. The discrete coordinates of `ρ` vanish because the line is
connected, and each torus coordinate lifts to a real multiple (`exists_addCircle_coe_mul_eq`). -/
theorem exists_elementaryCover_smul_eq {m n r : ℕ} {D : Type} [AddCommGroup D]
    [TopologicalSpace D] [DiscreteTopology D] (ρ : ℝ →+ ElementaryLieGroup m n r D)
    (hρ : Continuous ρ) :
    ∃ v : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n),
      ∀ t : ℝ, ρ t = elementaryCover (t • v) 0 0 := by
  let ρ₁ : ℝ →+ EuclideanSpace ℝ (Fin m) := (AddMonoidHom.fst _ _).comp ρ
  have hρ₁ : Continuous ρ₁ := continuous_fst.comp hρ
  have hθ (j : Fin n) : ∃ c : ℝ, ∀ t : ℝ, ((t * c : ℝ) : AddCircle (1 : ℝ)) = (ρ t).2.1 j :=
    exists_addCircle_coe_mul_eq ((Pi.evalAddMonoidHom _ j).comp
      ((AddMonoidHom.fst _ _).comp ((AddMonoidHom.snd _ _).comp ρ)))
      ((continuous_apply j).comp (continuous_fst.comp (continuous_snd.comp hρ)))
  choose c hc using hθ
  have hd (t : ℝ) : (ρ t).2.2 = 0 := by
    have h := (continuous_snd.comp (continuous_snd.comp hρ)).isConst_of_preconnectedSpace t 0
    simpa using h
  refine ⟨(ρ₁ 1, WithLp.toLp 2 c), fun t ↦ Prod.ext ?_ (Prod.ext (funext fun j ↦ ?_) (hd t))⟩
  · change ρ₁ t = t • ρ₁ 1
    simpa using map_real_smul ρ₁ hρ₁ t 1
  · refine (hc j t).symm.trans ?_
    simp [elementaryCover]

end OneParameter

section NoSmallSubgroups

/-- Elementary groups have no small subgroups: if every multiple `k • x` lies in the neighbourhood
`{y | ‖y.1‖ < 1, ‖y.2.1 j‖ < 1/4 for all j, y.2.2 = 0}` of `0`, then `x = 0`. -/
theorem elementaryLieGroup_eq_zero_of_forall_nsmul {m n r : ℕ} {D : Type} [AddCommGroup D]
    (x : ElementaryLieGroup m n r D)
    (hx : ∀ k : ℕ, ‖(k • x).1‖ < 1 ∧ (∀ j, ‖(k • x).2.1 j‖ < 1 / 4) ∧ (k • x).2.2 = 0) :
    x = 0 := by
  have h1 : x.1 = 0 := by
    by_contra h
    have hpos : 0 < ‖x.1‖ := norm_pos_iff.mpr h
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / ‖x.1‖)
    have h := (hx k).1
    rw [Prod.smul_fst, ← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Real.norm_natCast] at h
    rw [div_lt_iff₀ hpos] at hk
    linarith
  have h2 : x.2.1 = 0 := by
    funext j
    obtain ⟨t₀, ht₀⟩ := QuotientAddGroup.mk_surjective (x.2.1 j)
    set t : ℝ := t₀ - round t₀ with htdef
    have htc : ((t : ℝ) : AddCircle (1 : ℝ)) = x.2.1 j := by
      rw [← ht₀, htdef, AddCircle.coe_sub]
      have : ((round t₀ : ℝ) : AddCircle (1 : ℝ)) = 0 :=
        (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨round t₀, by simp⟩
      rw [this, sub_zero]
    have hthalf : |t| ≤ |(1 : ℝ)| / 2 := by
      rw [abs_one]
      exact abs_sub_round t₀
    have hkθ (k : ℕ) : (k • x).2.1 j = (((k * t : ℝ)) : AddCircle (1 : ℝ)) := by
      rw [Prod.smul_snd, Prod.smul_fst, Pi.smul_apply, ← htc, ← AddCircle.coe_nsmul,
        nsmul_eq_mul]
    by_contra hne
    have ht0 : t ≠ 0 := fun h ↦ hne (by rw [← htc, h, AddCircle.coe_zero]; rfl)
    have htpos : 0 < |t| := abs_pos.mpr ht0
    have h1' := (hx 1).2.1 j
    rw [hkθ, Nat.cast_one, one_mul, (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr hthalf]
      at h1'
    set k : ℕ := ⌈1 / (4 * |t|)⌉₊ with hk
    have hk1 : 1 / (4 * |t|) ≤ k := Nat.le_ceil _
    have hk2 : (k : ℝ) < 1 / (4 * |t|) + 1 := Nat.ceil_lt_add_one (by positivity)
    have hlow : 1 / 4 ≤ k * |t| := by
      rw [div_le_iff₀ (by positivity)] at hk1
      linarith
    have hup : k * |t| < 1 / 2 := by
      have h3 : (k : ℝ) * |t| < (1 / (4 * |t|) + 1) * |t| := mul_lt_mul_of_pos_right hk2 htpos
      have h4 : (1 / (4 * |t|) + 1) * |t| = 1 / 4 + |t| := by
        field_simp
      linarith
    have hkt : |(k * t : ℝ)| ≤ |(1 : ℝ)| / 2 := by
      rw [abs_mul, Nat.abs_cast, abs_one]
      linarith
    have h := (hx k).2.1 j
    rw [hkθ, (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr hkt, abs_mul, Nat.abs_cast] at h
    linarith
  exact Prod.ext h1 (Prod.ext h2 (by simpa using (hx 1).2.2))

/-- The neighbourhood of `0` in `elementaryLieGroup_eq_zero_of_forall_nsmul` is open. -/
theorem isOpen_elementaryLieGroup_smallBox {m n r : ℕ} {D : Type} [AddCommGroup D]
    [TopologicalSpace D] [DiscreteTopology D] :
    IsOpen {y : ElementaryLieGroup m n r D |
      ‖y.1‖ < 1 ∧ (∀ j, ‖y.2.1 j‖ < 1 / 4) ∧ y.2.2 = 0} := by
  have h₂ : IsOpen {y : ElementaryLieGroup m n r D | ∀ j, ‖y.2.1 j‖ < 1 / 4} := by
    rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun j ↦ isOpen_lt (continuous_norm.comp
      ((continuous_apply j).comp (continuous_fst.comp continuous_snd))) continuous_const
  have h₃ : IsOpen {y : ElementaryLieGroup m n r D | y.2.2 = 0} :=
    (isOpen_discrete {(0 : (Fin r → ℤ) × D)}).preimage (continuous_snd.comp continuous_snd)
  exact (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).and (h₂.and h₃)

end NoSmallSubgroups

end RiemannMasullo
