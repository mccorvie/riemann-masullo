module

public import RiemannMasullo.AppD_SchwartzBruhat.Sec1c
import Mathlib.Algebra.MvPolynomial.Funext
import RiemannMasullo.ForMathlib.Topology.Covering.AddCircle

/-!
# Invariant differential operators on elementary groups

Masullo, Example D.1.6.15a, p. 1024.
-/

public section

open scoped ContDiff BigOperators

namespace RiemannMasullo

section

variable {m n k : ℕ} {F : Type*}
variable [AddCommGroup F] [TopologicalSpace F] [DiscreteTopology F] [Finite F]

local notation "Cover[" m "," n "]" => EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)
local notation "G[" m "," n "," k "," F "]" => Multiplicative (ElementaryLieGroup m n k F)
local notation "MultiIndex[" m "," n "]" => (Fin m → ℕ) × (Fin n → ℕ)
variable [T2Space G[m,n,k,F]] [LocallyCompactSpace G[m,n,k,F]]

/-- Bruhat-smooth functions pull back to smooth functions on each covered discrete fibre. -/
private theorem bruhatDiff_smooth_on_cover
    (f : bruhatSmoothSubmodule (G := G[m,n,k,F])) (a : Fin k → ℤ) (b : F) :
    ContDiff ℝ ∞ (fun u ↦ f.val (Multiplicative.ofAdd (elementaryCover u a b))) := by
  -- The presentation uses a finite factor in Type 0. Shrinking preserves each covered fibre.
  let S : Type := Shrink.{0} F
  let s : F ≃ S := equivShrink.{0} F
  let : AddCommGroup S := s.symm.addCommGroup
  let : TopologicalSpace S := ⊥
  let : DiscreteTopology S := ⟨rfl⟩
  let d : F ≃+ S := s.symm.addEquiv.symm
  let : Fintype F := Fintype.ofFinite F
  let : Fintype S := Fintype.ofEquiv F s
  let h : ElementaryLieGroup m n k F ≃+ ElementaryLieGroup m n k S :=
    AddEquiv.prodCongr (AddEquiv.refl _)
      (AddEquiv.prodCongr (AddEquiv.refl _) (AddEquiv.prodCongr (AddEquiv.refl _) d))
  let e : ElementaryLCAPresentation G[m,n,k,F] :=
    { realDim := m, torusDim := n, latticeRank := k, finiteFactor := S
      equiv := ⟨h.toMultiplicative,
        continuous_fst.prodMk (continuous_snd.fst.prodMk (continuous_snd.snd.fst.prodMk
          ((continuous_of_discreteTopology (f := d)).comp continuous_snd.snd.snd))),
        continuous_fst.prodMk (continuous_snd.fst.prodMk (continuous_snd.snd.fst.prodMk
          ((continuous_of_discreteTopology (f := d.symm)).comp continuous_snd.snd.snd)))⟩ }
  have hG := (lca_elementary_iff (G := G[m,n,k,F])).mpr ⟨e⟩
  let hbot := (isBruhatGoodSubgroup_bot_iff (G := G[m,n,k,F])).mpr hG.2
  let i : (⊤ : Subgroup G[m,n,k,F]) ≃ₜ* G[m,n,k,F] :=
    ⟨Subgroup.topEquiv, continuous_subtype_val, continuous_id.subtype_mk _⟩
  let q : BruhatStructuralPair G[m,n,k,F] :=
    ⟨(⊤, OrderDual.toDual ⊥), isOpen_univ,
      isCompactlyGeneratedGroup_of_continuousMulEquiv i.symm hG.1, hbot, le_top⟩
  let t := (⊤ : Subgroup G[m,n,k,F]).subtype
  have ht : IsOpenQuotientMap t := i.toHomeomorph.isOpenQuotientMap
  have hker : (⊥ : Subgroup G[m,n,k,F]).comap t = t.ker := rfl
  let w := (QuotientGroup.quotientMulEquivOfEq hker).trans
    (QuotientGroup.quotientKerEquivOfSurjective t ht.surjective)
  let w' : q.quotient ≃ₜ* G[m,n,k,F] := w.toContinuousMulEquiv fun s ↦ by
    rw [← (QuotientGroup.isQuotientMap_mk _).isOpen_preimage]
    exact ht.isQuotientMap.isOpen_preimage
  let e' : ElementaryLCAPresentation q.quotient := {e with equiv := w'.trans e.equiv}
  apply contDiff_infty.mpr
  intro j
  obtain ⟨K, hK, _, hdesc⟩ := (mem_bruhatSmoothSubmodule_iff _).mp f.property j
  obtain ⟨g, hg, hSmooth⟩ := bruhatContDiff_descend_of_le hK hdesc q
    (show OrderDual.ofDual q.val.2 ≤ K from bot_le)
  convert hSmooth e' a (d b) using 1
  funext u
  let x : G[m,n,k,F] := Multiplicative.ofAdd (elementaryCover u a b)
  let y : (⊤ : Subgroup G[m,n,k,F]) := ⟨x, Subgroup.mem_top x⟩
  have hx : w' (QuotientGroup.mk y) = x := rfl
  change f.val x = g (w'.symm (e.equiv.symm (e.equiv x)))
  rw [e.equiv.symm_apply_apply, w'.symm_apply_eq.mpr hx.symm]
  exact (hg y).symm

/-- The orbit of a one-parameter subgroup lifts to a line of fixed velocity in each fibre. -/
private theorem bruhatDiff_has_cover_velocity (A : LCATopologicalLie G[m,n,k,F]) :
    ∃ v : Cover[m,n], ∀ (u : Cover[m,n]) (a : Fin k → ℤ) (b : F) (t : ℝ),
      Multiplicative.ofAdd (elementaryCover u a b) * A (Multiplicative.ofAdd t) =
        Multiplicative.ofAdd (elementaryCover (u + t • v) a b) := by
  let c : ℝ →+ ElementaryLieGroup m n k F := AddMonoidHom.toMultiplicative.symm A.toMonoidHom
  have hc : Continuous c := A.continuous
  let cR := (AddMonoidHom.fst _ _).comp c
  let cT := (AddMonoidHom.fst _ _).comp ((AddMonoidHom.snd _ _).comp c)
  have hR (t : ℝ) : (c t).1 = t • (c 1).1 := by
    change cR t = t • cR 1
    simpa only [smul_eq_mul, mul_one] using map_real_smul cR hc.fst t (1 : ℝ)
  choose w hw using fun i : Fin n ↦ exists_addCircle_coe_mul_eq
    ((Pi.evalAddMonoidHom _ i).comp cT) ((continuous_apply i).comp hc.snd.fst)
  have hD (t : ℝ) : (c t).2.2 = 0 := by
    have h := hc.snd.snd.isConst_of_preconnectedSpace t 0
    rw [map_zero c] at h
    exact h
  refine ⟨((c 1).1, WithLp.toLp 2 w), fun u a b t ↦ ?_⟩
  change elementaryCover u a b + c t = _
  refine Prod.ext (congrArg (u.1 + ·) (hR t)) (Prod.ext ?_ ?_)
  · funext i
    change (u.2 i : AddCircle (1 : ℝ)) + (c t).2.1 i =
      ((u.2 i + t * w i : ℝ) : AddCircle (1 : ℝ))
    rw [AddCircle.coe_add, hw i t]
    rfl
  · change (a, b) + (c t).2.2 = (a, b)
    rw [hD, add_zero]

/-- The orbit derivative is the Fréchet derivative on the cover evaluated at the velocity. -/
private theorem bruhatDiff_firstOrder_on_cover (A : LCATopologicalLie G[m,n,k,F]) (v : Cover[m,n])
    (hv : ∀ u (a : Fin k → ℤ) (b : F) (t : ℝ),
      Multiplicative.ofAdd (elementaryCover u a b) * A (Multiplicative.ofAdd t) =
        Multiplicative.ofAdd (elementaryCover (u + t • v) a b))
    (f : bruhatSmoothSubmodule (G := G[m,n,k,F])) (u : Cover[m,n]) (a : Fin k → ℤ) (b : F) :
    (bruhatFirstOrder A f).val (Multiplicative.ofAdd (elementaryCover u a b)) =
      fderiv ℝ (fun x ↦ f.val (Multiplicative.ofAdd (elementaryCover x a b))) u v := by
  rw [bruhatFirstOrder_apply]
  change deriv (fun t : ℝ ↦ f.val (_ * A (Multiplicative.ofAdd t))) 0 = _
  simp only [hv]
  have hLine : HasDerivAt (fun t : ℝ ↦ u + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add u
  have hf := ((bruhatDiff_smooth_on_cover f a b).differentiable (by simp) u).hasFDerivAt
  exact (hf.comp_hasDerivAt_of_eq 0 hLine (by simp)).deriv

/-- Prepending a direction differentiates the iterated derivative in that direction. -/
private theorem bruhatDiff_iterated_cons {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : V → ℂ} (hg : ContDiff ℝ ∞ g) (u v : V) (l : List V) :
    iteratedFDeriv ℝ (v :: l).length g u (v :: l).get =
      fderiv ℝ (fun x ↦ iteratedFDeriv ℝ l.length g x l.get) u v := by
  have h := (hg.differentiable_iteratedFDeriv (mod_cast ENat.natCast_lt_top l.length)) u
  exact h.iteratedFDeriv_succ_apply_left' (m := (v :: l).get)

/-- A product of first-order generators acts on each fibre by an iterated derivative. -/
private theorem bruhatDiff_prod_on_cover (w : List (LCATopologicalLie G[m,n,k,F])) :
    ∃ l : List Cover[m,n], ∀ (f : bruhatSmoothSubmodule (G := G[m,n,k,F])) u (a : Fin k → ℤ) (b : F),
      (((w.map bruhatDiffGenerator).prod).val f).val
          (Multiplicative.ofAdd (elementaryCover u a b)) =
        iteratedFDeriv ℝ l.length (fun x ↦ f.val (Multiplicative.ofAdd (elementaryCover x a b))) u
          l.get := by
  induction w with
  | nil =>
    refine ⟨[], fun f u a b ↦ ?_⟩
    let g (x : Cover[m,n]) := f.val (Multiplicative.ofAdd (elementaryCover x a b))
    exact (iteratedFDeriv_zero_apply (𝕜 := ℝ) (f := g) (x := u)
      (List.nil : List Cover[m,n]).get).symm
  | cons A w ih =>
    obtain ⟨l, hl⟩ := ih
    obtain ⟨v, hv⟩ := bruhatDiff_has_cover_velocity A
    refine ⟨v :: l, fun f u a b ↦ ?_⟩
    change (bruhatFirstOrder A ((w.map bruhatDiffGenerator).prod.val f)).val
      (Multiplicative.ofAdd (elementaryCover u a b)) = _
    rw [bruhatDiff_firstOrder_on_cover A v hv, bruhatDiff_iterated_cons
      (bruhatDiff_smooth_on_cover f a b)]
    exact congrArg (fun g : Cover[m,n] → ℂ ↦ fderiv ℝ g u v) (funext fun x ↦ hl f x a b)

/-- A word in the generators has a finite expansion in coordinate partials. -/
private theorem bruhatDiff_word_partial_sum (w : List (LCATopologicalLie G[m,n,k,F])) :
    ∃ c : MultiIndex[m,n] →₀ ℂ, ∀ (f : bruhatSmoothSubmodule (G := G[m,n,k,F])) u
      (a : Fin k → ℤ) (b : F),
      ((bruhatDiffWord w).val f).val (Multiplicative.ofAdd (elementaryCover u a b)) =
        c.sum (fun ab z ↦ z * elementaryPartial (f.val ∘ Multiplicative.ofAdd) ab.1 ab.2 u a b) := by
  classical
  obtain ⟨l, hl⟩ := bruhatDiff_prod_on_cover w.reverse
  obtain ⟨s, c, hc⟩ := elementary_iterated_expansion (r := k) (F := F) l.get
  refine ⟨Finsupp.indicator s (fun ab _ ↦ (c ab : ℂ)), ?_⟩
  intro f u a b
  change (((w.reverse.map bruhatDiffGenerator).prod).val f).val _ = _
  refine (hl f u a b).trans ((hc (f.val ∘ Multiplicative.ofAdd) a b
    (bruhatDiff_smooth_on_cover f a b) u).trans ?_)
  rw [Finsupp.sum_indicator_index_eq_sum_attach _ (fun _ _ ↦ zero_mul _)]
  rw [← Finset.sum_attach s (fun ab ↦ c ab •
    elementaryPartial (f.val ∘ Multiplicative.ofAdd) ab.1 ab.2 u a b)]
  exact Finset.sum_congr rfl fun _ _ ↦ Complex.real_smul

/-- A finite sum of words gives a finite sum of coordinate partials. -/
private theorem bruhatDiff_partial_sum (D : bruhatDiffAlgebra G[m,n,k,F]) :
    ∃ c : MultiIndex[m,n] →₀ ℂ, ∀ (f : bruhatSmoothSubmodule (G := G[m,n,k,F])) u
      (a : Fin k → ℤ) (b : F),
      (D.val f).val (Multiplicative.ofAdd (elementaryCover u a b)) =
        c.sum (fun ab z ↦ z * elementaryPartial (f.val ∘ Multiplicative.ofAdd) ab.1 ab.2 u a b) := by
  obtain ⟨s, hs⟩ := bruhatDiff_exists_presentation D
  choose c hc using fun w : List (LCATopologicalLie G[m,n,k,F]) ↦ bruhatDiff_word_partial_sum w
  refine ⟨s.sum (fun w z ↦ z • c w), fun f u a b ↦ ?_⟩
  let x := Multiplicative.ofAdd (elementaryCover u a b)
  let eval : bruhatDiffAlgebra G[m,n,k,F] →ₗ[ℂ] ℂ :=
    { toFun := fun T ↦ (T.val f).val x
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  let P (ab : MultiIndex[m,n]) := elementaryPartial (f.val ∘ Multiplicative.ofAdd) ab.1 ab.2 u a b
  change eval D = (s.sum (fun w z ↦ z • c w)).sum (fun ab z ↦ z * P ab)
  calc
    eval D = s.sum (fun w z ↦ z * eval (bruhatDiffWord w)) := by
      rw [← hs]
      simp only [Finsupp.sum, map_sum, map_smul, smul_eq_mul]
    _ = _ := by
      rw [Finsupp.sum_sum_index (fun ab ↦ zero_mul (P ab)) (fun ab _ _ ↦ add_mul _ _ (P ab))]
      apply Finset.sum_congr rfl
      intro w _
      change s w * ((bruhatDiffWord w).val f).val x = (s w • c w).sum (fun ab z ↦ z * P ab)
      rw [hc w f u a b, Finsupp.sum_smul_index (fun ab ↦ zero_mul (P ab))]
      simp only [Finsupp.sum, Finset.mul_sum, mul_assoc]
      rfl

/-- Each directional derivative of an exponential of a linear form contributes one factor. -/
private theorem bruhatDiff_iterated_exp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : V →L[ℝ] ℂ) (l : List V) (u : V) :
    iteratedFDeriv ℝ l.length (fun x ↦ Complex.exp (L x)) u l.get =
      (l.map (fun v ↦ L v)).prod * Complex.exp (L u) := by
  induction l generalizing u with
  | nil => simp [iteratedFDeriv_zero_apply]
  | cons v l ih =>
    rw [bruhatDiff_iterated_cons L.contDiff.cexp, funext ih]
    rw [(L.hasFDerivAt.cexp.const_mul ((l.map fun v ↦ L v).prod)).fderiv]
    simp only [List.map_cons, List.prod_cons, smul_apply, smul_eq_mul]
    ring

local notation "Frequency" => (2 * (Real.pi : ℂ) * Complex.I)

/-- Characters with natural-number frequencies in the real and torus variables test the
coordinate monomials at the identity. -/
private theorem bruhatDiff_character_partials (p : Fin m ⊕ Fin n → ℕ) :
    ∃ f : bruhatSmoothSubmodule (G := G[m,n,k,F]), ∀ (β : Fin m → ℕ) (γ : Fin n → ℕ),
      elementaryPartial (f.val ∘ Multiplicative.ofAdd) β γ 0 (0 : Fin k → ℤ) (0 : F) =
        (∏ i, (Frequency * (p (.inl i) : ℂ)) ^ β i) *
          ∏ j, (Frequency * (p (.inr j) : ℂ)) ^ γ j := by
  classical
  let E := ElementaryLieGroup m n k F
  let coord : (Fin m ⊕ Fin n) → Cover[m,n] →L[ℝ] ℝ := Sum.elim
    (fun i ↦ (PiLp.proj 2 (fun _ : Fin m ↦ ℝ) i).comp (ContinuousLinearMap.fst ℝ _ _))
    (fun i ↦ (PiLp.proj 2 (fun _ : Fin n ↦ ℝ) i).comp (ContinuousLinearMap.snd ℝ _ _))
  let q : (Fin m ⊕ Fin n) → E → AddCircle (1 : ℝ) := Sum.elim
    (fun i y ↦ (y.1 i : AddCircle (1 : ℝ))) (fun j y ↦ y.2.1 j)
  have hqZero (i) : q i 0 = 0 := by
    cases i with
    | inl i => exact AddCircle.coe_zero _
    | inr j => rfl
  have hqAdd (i) (x y : E) : q i (x + y) = q i x + q i y := by
    cases i with
    | inl i => exact AddCircle.coe_add _ _ _
    | inr j => rfl
  have hqCont (i) : Continuous (q i) := by
    cases i with
    | inl i =>
      exact (AddCircle.continuous_mk' (1 : ℝ)).comp
        ((PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) i).comp
          (continuous_fst : Continuous (fun y : E ↦ y.1)))
    | inr j =>
      exact (continuous_apply (A := fun _ : Fin n ↦ AddCircle (1 : ℝ)) j).comp
        (continuous_snd.fst : Continuous (fun y : E ↦ y.2.1))
  let phase (x : E) : AddCircle (1 : ℝ) := ∑ i, p i • q i x
  let χ : PontryaginDual G[m,n,k,F] :=
    ⟨{ toFun := fun y ↦ AddCircle.toCircle (phase y.toAdd)
       map_one' := by simp [phase, hqZero]
       map_mul' := fun x y ↦ by
         change AddCircle.toCircle (phase (x.toAdd + y.toAdd)) = _
         simp only [phase, hqAdd, nsmul_add, Finset.sum_add_distrib, AddCircle.toCircle_add] },
      AddCircle.continuous_toCircle.comp
        (continuous_finsetSum _ fun i _ ↦ (continuous_nsmul (p i)).comp (hqCont i))⟩
  let R : Cover[m,n] →L[ℝ] ℝ := ∑ i, p i • coord i
  let L : Cover[m,n] →L[ℝ] ℂ := Frequency • (Complex.ofRealCLM.comp R)
  have hPhase (x : Cover[m,n]) :
      phase (elementaryCover x 0 0) = (R x : AddCircle (1 : ℝ)) := by
    let coe : ℝ →+ AddCircle (1 : ℝ) := ⟨⟨(↑), AddCircle.coe_zero _⟩, AddCircle.coe_add _⟩
    change _ = coe ((ContinuousLinearMap.apply ℝ ℝ x) R)
    simp only [R, map_sum, map_nsmul, phase]
    apply Finset.sum_congr rfl
    intro i _
    cases i <;> rfl
  have hχ (x : Cover[m,n]) :
      (χ (Multiplicative.ofAdd (elementaryCover x (0 : Fin k → ℤ) (0 : F))) : ℂ) =
        Complex.exp (L x) := by
    change (AddCircle.toCircle (phase (elementaryCover x 0 0)) : ℂ) = _
    rw [hPhase, AddCircle.toCircle_apply_mk, Circle.coe_exp]
    simp only [L, div_one, Complex.ofReal_mul, Complex.ofReal_ofNat,
      smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
      smul_eq_mul]
    ring_nf
  let basisVec : (Fin m ⊕ Fin n) → Cover[m,n] := Sum.elim
    (fun i ↦ (EuclideanSpace.single i 1, 0)) (fun j ↦ (0, EuclideanSpace.single j 1))
  have hCoord (i j : Fin m ⊕ Fin n) :
      coord i (basisVec j) = if i = j then 1 else 0 := by
    cases i <;> cases j <;> simp [coord, basisVec, eq_comm]
  have hL (j : Fin m ⊕ Fin n) : L (basisVec j) = Frequency * (p j : ℂ) := by
    have hR : R (basisVec j) = (p j : ℝ) := by
      change (ContinuousLinearMap.apply ℝ ℝ (basisVec j)) R = _
      simp only [R, map_sum, map_nsmul]
      change (∑ i, p i • coord i (basisVec j)) = _
      simp [hCoord, nsmul_eq_mul]
    simp [L, hR]
  refine ⟨⟨_, pontryaginDual_mem_bruhatSmooth χ⟩, fun β γ ↦ ?_⟩
  let powers {d : ℕ} (a : Fin d → ℕ) (v : Fin d → Cover[m,n]) :=
    (List.ofFn fun i ↦ List.replicate (a i) (v i)).flatten
  let dirs := powers β (fun i ↦ basisVec (.inl i)) ++ powers γ (fun j ↦ basisVec (.inr j))
  change iteratedFDeriv ℝ dirs.length
    (fun x ↦ (χ (Multiplicative.ofAdd (elementaryCover x (0 : Fin k → ℤ) (0 : F))) : ℂ))
    0 dirs.get = _
  rw [funext hχ, bruhatDiff_iterated_exp, map_zero, Complex.exp_zero, mul_one]
  simp only [dirs, powers, List.map_append, List.prod_append, List.map_flatten, List.prod_flatten,
    List.map_ofFn, Function.comp_apply, List.map_replicate, List.prod_replicate, List.prod_ofFn, hL]

/-- Polynomial evaluation on a product of infinite frequency sets determines every coefficient. -/
private theorem bruhatDiff_coefficients_injective (c d : MultiIndex[m,n] →₀ ℂ)
    (h : ∀ p : Fin m ⊕ Fin n → ℕ,
      c.sum (fun ab z ↦ z * ((∏ i, (Frequency * (p (.inl i) : ℂ)) ^ ab.1 i) *
        ∏ j, (Frequency * (p (.inr j) : ℂ)) ^ ab.2 j)) =
      d.sum (fun ab z ↦ z * ((∏ i, (Frequency * (p (.inl i) : ℂ)) ^ ab.1 i) *
        ∏ j, (Frequency * (p (.inr j) : ℂ)) ^ ab.2 j))) :
    c = d := by
  let e : MultiIndex[m,n] ≃ ((Fin m ⊕ Fin n) →₀ ℕ) :=
    (Equiv.sumArrowEquivProdArrow _ _ _).symm.trans Finsupp.equivFunOnFinite.symm
  let poly (c : MultiIndex[m,n] →₀ ℂ) : MvPolynomial (Fin m ⊕ Fin n) ℂ :=
    AddMonoidAlgebra.ofCoeff (c.mapDomain e)
  have hEval (c : MultiIndex[m,n] →₀ ℂ) (x : Fin m ⊕ Fin n → ℂ) :
      MvPolynomial.eval x (poly c) = c.sum (fun ab z ↦
        z * ((∏ i, x (.inl i) ^ ab.1 i) * ∏ j, x (.inr j) ^ ab.2 j)) := by
    rw [MvPolynomial.eval_eq']
    change (c.mapDomain e).sum (fun ab z ↦ z * ∏ i, x i ^ ab i) = _
    rw [Finsupp.sum_mapDomain_index_inj e.injective]
    congr 1
    funext ab z
    rw [Fintype.prod_sum_type]
    rfl
  let sample (j : ℕ) : ℂ := Frequency * j
  have hFrequency : Frequency ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hi : (Set.range sample).Infinite := Set.infinite_range_of_injective fun a b hab ↦
    Nat.cast_injective (mul_left_cancel₀ hFrequency hab)
  have hp : poly c = poly d := by
    apply MvPolynomial.funext_set (fun _ ↦ Set.range sample) (fun _ ↦ hi)
    intro x hx
    choose p hp using fun i ↦ Set.mem_pi.mp hx i (Set.mem_univ i)
    rw [show x = fun i ↦ sample (p i) from funext fun i ↦ (hp i).symm, hEval, hEval]
    exact h p
  exact Finsupp.mapDomain_injective e.injective (congrArg AddMonoidAlgebra.coeff hp)

end

/-- Paper: Example D.1.6.15a, p. 1024. Each invariant differential operator on an elementary
group has a unique finitely supported family of complex coefficients giving its action on
every smooth function as a sum of mixed real and torus partials.
Deviation: The equality is evaluated at every lift to the coordinate cover on each discrete
fibre, where `elementaryPartial` gives the coordinate derivatives. -/
theorem bruhatDiff_existsUnique_elementaryPartial {m n k : ℕ} {F : Type*}
    [AddCommGroup F] [TopologicalSpace F] [DiscreteTopology F] [Finite F] :
    let E := ElementaryLieGroup m n k F
    let G := Multiplicative E
    letI : T2Space G := inferInstanceAs (T2Space E)
    letI : LocallyCompactSpace G := inferInstanceAs (LocallyCompactSpace E)
    ∀ D : bruhatDiffAlgebra G, ∃! c : ((Fin m → ℕ) × (Fin n → ℕ)) →₀ ℂ,
      ∀ (f : bruhatSmoothSubmodule (G := G))
        (xt : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) (a : Fin k → ℤ) (b : F),
        (D.val f).val (Multiplicative.ofAdd (elementaryCover xt a b)) =
          c.sum (fun ab coeff ↦ coeff * elementaryPartial (f.val ∘ Multiplicative.ofAdd)
            ab.1 ab.2 xt a b) := by
  intro E G D
  let : T2Space G := inferInstanceAs (T2Space E)
  let : LocallyCompactSpace G := inferInstanceAs (LocallyCompactSpace E)
  obtain ⟨c, hc⟩ := bruhatDiff_partial_sum D
  refine ⟨c, hc, fun d hd ↦ ?_⟩
  apply bruhatDiff_coefficients_injective
  intro p
  obtain ⟨f, hf⟩ := bruhatDiff_character_partials (k := k) (F := F) p
  simpa only [hf] using (hd f 0 0 0).symm.trans (hc f 0 0 0)

end RiemannMasullo
