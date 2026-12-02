module

public import RiemannMasullo.Ch12_TraceGeometric.Sec4_AnnularProjectionLeakage
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Hilbert–Schmidt analysis operators and the projection defect of a sum of factorizations

Inputs to the cofinal projection comparison of Theorem 12.4.1.1 at positive Sobolev order
(#7354).

* **Analysis operators.** If `e : X → E` is continuous, `X` is separable and `∫ ‖e u‖² < ∞`, then
  any bounded `V : E → L²(μ)` with `V f = ⟪e ·, f⟫` almost everywhere is Hilbert–Schmidt, and
  its Hilbert–Schmidt sum on every Hilbert basis is `∫ ‖e u‖²`
  (`hilbertSchmidt_analysisOperator`): Parseval in `E`, and Fubini for the series, which only
  involves the countably many basis vectors not orthogonal to `e` on a dense countable set. The
  adjoint is Hilbert–Schmidt with the same sum (`hilbertSchmidt_analysisOperator_adjoint`, from
  `adjoint_mem_hilbertSchmidtOperators_and_tsum_eq`), and an operator `U : L²(μ) → E` that pairs
  as `⟪f, U g⟫ = ∫ ⟪f, e u⟫ g u` has the analysis operator as adjoint
  (`hilbertSchmidt_synthesisOperator_adjoint`).
* **Projection defect.** The defect bound of
  `norm_hilbertTrace_projectionDefect_le_complement_factors` holds for a finite sum of
  factorizations `T = ∑ⱼ Xⱼ Yⱼ`, with the sum of the products of the two Hilbert–Schmidt norms
  (`norm_hilbertTrace_projectionDefect_le_sum_factors`,
  `norm_hilbertTrace_projectionDefect_le_sum_complement_factors`).
-/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace ENNReal

namespace RiemannMasullo

section HilbertBasisSums

variable {E G : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

/-- Parseval's identity for a Hilbert basis, with the basis vector on the left. -/
private theorem hasSum_norm_inner_sq_hilbertBasis' {ι : Type*} (b : HilbertBasis ι ℂ E) (x : E) :
    HasSum (fun i ↦ ‖⟪b i, x⟫_ℂ‖ ^ (2 : ℕ)) (‖x‖ ^ (2 : ℕ)) := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, LinearIsometryEquiv.norm_map,
    b.repr_apply_apply] using lp.hasSum_norm (p := 2) (by norm_num) (b.repr x)

/-- The squared norms of an operator on one Hilbert basis are summable exactly when those of its
adjoint on another Hilbert basis are. Both sums add up `‖⟪f j, T (b i)⟫‖²`. -/
private theorem summable_sq_basis_iff_summable_sq_adjoint' {ι κ : Type*}
    (b : HilbertBasis ι ℂ E) (f : HilbertBasis κ ℂ G) (T : E →L[ℂ] G) :
    Summable (fun i ↦ ‖T (b i)‖ ^ (2 : ℕ)) ↔
      Summable (fun j ↦ ‖T.adjoint (f j)‖ ^ (2 : ℕ)) := by
  let c (i : ι) (j : κ) : ℝ := ‖⟪f j, T (b i)⟫_ℂ‖ ^ (2 : ℕ)
  have hnn (i : ι) (j : κ) : 0 ≤ c i j := by positivity
  have hrow (i : ι) : HasSum (c i) (‖T (b i)‖ ^ (2 : ℕ)) :=
    hasSum_norm_inner_sq_hilbertBasis' f (T (b i))
  have hcol (j : κ) : HasSum (fun i ↦ c i j) (‖T.adjoint (f j)‖ ^ (2 : ℕ)) := by
    have h := hasSum_norm_inner_sq_hilbertBasis' b (T.adjoint (f j))
    convert h using 2 with i
    simp only [c]
    rw [ContinuousLinearMap.adjoint_inner_right, norm_inner_symm]
  have h1 : Summable (fun p : ι × κ ↦ c p.1 p.2) ↔ Summable (fun i ↦ ‖T (b i)‖ ^ (2 : ℕ)) := by
    have htsum (i : ι) : (∑' j, c i j) = ‖T (b i)‖ ^ (2 : ℕ) := (hrow i).tsum_eq
    rw [summable_prod_of_nonneg (fun p ↦ hnn p.1 p.2), and_iff_right (fun i ↦ (hrow i).summable)]
    simp only [htsum]
  have h2 : Summable (fun p : κ × ι ↦ c p.2 p.1) ↔
      Summable (fun j ↦ ‖T.adjoint (f j)‖ ^ (2 : ℕ)) := by
    have htsum (j : κ) : (∑' i, c i j) = ‖T.adjoint (f j)‖ ^ (2 : ℕ) := (hcol j).tsum_eq
    rw [summable_prod_of_nonneg (fun p ↦ hnn p.2 p.1), and_iff_right (fun j ↦ (hcol j).summable)]
    simp only [htsum]
  have h3 : Summable (fun p : κ × ι ↦ c p.2 p.1) ↔ Summable (fun p : ι × κ ↦ c p.1 p.2) :=
    (Equiv.prodComm κ ι).summable_iff (f := fun p : ι × κ ↦ c p.1 p.2)
  exact h1.symm.trans (h3.symm.trans h2)

/-- For an operator with square summable values on a Hilbert basis, the sum of the squared norms
equals the sum of the squared norms of the adjoint on another Hilbert basis. -/
private theorem tsum_sq_basis_eq_tsum_sq_adjoint' {ι κ : Type*}
    (b : HilbertBasis ι ℂ E) (f : HilbertBasis κ ℂ G) (T : E →L[ℂ] G)
    (h : Summable (fun i ↦ ‖T (b i)‖ ^ (2 : ℕ))) :
    ∑' i, ‖T (b i)‖ ^ (2 : ℕ) = ∑' j, ‖T.adjoint (f j)‖ ^ (2 : ℕ) := by
  let c (i : ι) (j : κ) : ℝ := ‖⟪f j, T (b i)⟫_ℂ‖ ^ (2 : ℕ)
  have hnn (i : ι) (j : κ) : 0 ≤ c i j := by positivity
  have hrow (i : ι) : HasSum (c i) (‖T (b i)‖ ^ (2 : ℕ)) :=
    hasSum_norm_inner_sq_hilbertBasis' f (T (b i))
  have hcol (j : κ) : HasSum (fun i ↦ c i j) (‖T.adjoint (f j)‖ ^ (2 : ℕ)) := by
    have h := hasSum_norm_inner_sq_hilbertBasis' b (T.adjoint (f j))
    convert h using 2 with i
    simp only [c]
    rw [ContinuousLinearMap.adjoint_inner_right, norm_inner_symm]
  have htsum (i : ι) : (∑' j, c i j) = ‖T (b i)‖ ^ (2 : ℕ) := (hrow i).tsum_eq
  have htsum' (j : κ) : (∑' i, c i j) = ‖T.adjoint (f j)‖ ^ (2 : ℕ) := (hcol j).tsum_eq
  have hprod : Summable (fun p : ι × κ ↦ c p.1 p.2) := by
    rw [summable_prod_of_nonneg (fun p ↦ hnn p.1 p.2)]
    refine ⟨fun i ↦ (hrow i).summable, ?_⟩
    simp only [htsum]
    exact h
  have hswap : Summable (fun q : κ × ι ↦ c q.2 q.1) :=
    ((Equiv.prodComm κ ι).summable_iff (f := fun p : ι × κ ↦ c p.1 p.2)).mpr hprod
  calc ∑' i, ‖T (b i)‖ ^ (2 : ℕ) = ∑' i, ∑' j, c i j := by simp only [htsum]
    _ = ∑' p : ι × κ, c p.1 p.2 := hprod.tsum_prod.symm
    _ = ∑' q : κ × ι, c q.2 q.1 :=
        ((Equiv.prodComm κ ι).tsum_eq (fun p : ι × κ ↦ c p.1 p.2)).symm
    _ = ∑' j, ∑' i, c i j := hswap.tsum_prod
    _ = ∑' j, ‖T.adjoint (f j)‖ ^ (2 : ℕ) := by simp only [htsum']

/-- The adjoint of a Hilbert–Schmidt operator is Hilbert–Schmidt, and its Hilbert–Schmidt sum on
any Hilbert basis of the target equals that of the operator on any Hilbert basis of the source. -/
theorem adjoint_mem_hilbertSchmidtOperators_and_tsum_eq {ι κ : Type*}
    (b : HilbertBasis ι ℂ E) (c : HilbertBasis κ ℂ G) (T : E →L[ℂ] G)
    (hT : T ∈ hilbertSchmidtOperators E G) :
    T.adjoint ∈ hilbertSchmidtOperators G E ∧
      ∑' j, ‖T.adjoint (c j)‖ ^ 2 = ∑' i, ‖T (b i)‖ ^ 2 := by
  have hb := (mem_hilbertSchmidtOperators_iff_summable_basis b T).mp hT
  exact ⟨(mem_hilbertSchmidtOperators_iff_summable_basis c T.adjoint).mpr
      ((summable_sq_basis_iff_summable_sq_adjoint' b c T).mp hb),
    (tsum_sq_basis_eq_tsum_sq_adjoint' b c T hb).symm⟩

end HilbertBasisSums

section AnalysisOperator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {X : Type*} [TopologicalSpace X] [SeparableSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] {μ : Measure X}

/-- The squared norm of an element of `L²(μ)` is the integral of its squared pointwise norm. -/
private theorem sq_norm_Lp_two_eq_integral (f : Lp ℂ 2 μ) : ‖f‖ ^ 2 = ∫ u, ‖f u‖ ^ 2 ∂μ := by
  rw [@norm_sq_eq_re_inner ℂ, MeasureTheory.L2.inner_def, ← integral_re (L2.integrable_inner f f)]
  exact integral_congr_ae (Eventually.of_forall fun u ↦ inner_self_eq_norm_sq (𝕜 := ℂ) (f u))

/-- Paper: Theorem 12.4.1.1, pp. 515–519. Hilbert–Schmidt norms of the factors of the projection
defect. An analysis operator is Hilbert–Schmidt. Let `e : X → E` be continuous on a separable
space with `∫ ‖e u‖² dμ < ∞`, and let `V : E → L²(μ)` be bounded with `V f = ⟪e ·, f⟫` almost
everywhere. Then `V` is Hilbert–Schmidt and `∑ᵢ ‖V bᵢ‖² = ∫ ‖e u‖² dμ` on every Hilbert basis
`b` of `E`. The case used is `X = ℝ` with Lebesgue measure or a weighted measure. -/
theorem hilbertSchmidt_analysisOperator {ι : Type*} (b : HilbertBasis ι ℂ E)
    (V : E →L[ℂ] Lp ℂ 2 μ) (e : X → E) (he : Continuous e)
    (he₂ : Integrable (fun u ↦ ‖e u‖ ^ 2) μ)
    (hV : ∀ f, (V f : X → ℂ) =ᵐ[μ] fun u ↦ ⟪e u, f⟫_ℂ) :
    V ∈ hilbertSchmidtOperators E (Lp ℂ 2 μ) ∧ ∑' i, ‖V (b i)‖ ^ 2 = ∫ u, ‖e u‖ ^ 2 ∂μ := by
  set a : ι → X → ℝ := fun i u ↦ ‖⟪b i, e u⟫_ℂ‖ ^ 2 with ha
  have hparse (u : X) : HasSum (fun i ↦ a i u) (‖e u‖ ^ 2) :=
    hasSum_norm_inner_sq_hilbertBasis' b (e u)
  have hnn (i : ι) (u : X) : 0 ≤ a i u := by positivity
  have hcont (i : ι) : Continuous (a i) :=
    ((continuous_const.inner he).norm).pow 2
  have hle (i : ι) (u : X) : a i u ≤ ‖e u‖ ^ 2 := by
    have h := norm_inner_le_norm (𝕜 := ℂ) (b i) (e u)
    rw [b.orthonormal.1 i, one_mul] at h
    exact pow_le_pow_left₀ (norm_nonneg _) h 2
  have hint (i : ι) : Integrable (a i) μ :=
    he₂.mono' (hcont i).aestronglyMeasurable (Eventually.of_forall fun u ↦ by
      rw [Real.norm_of_nonneg (hnn i u)]
      exact hle i u)
  have hnorm (i : ι) : ‖V (b i)‖ ^ 2 = ∫ u, a i u ∂μ := by
    rw [sq_norm_Lp_two_eq_integral]
    refine integral_congr_ae ((hV (b i)).mono fun u hu ↦ ?_)
    simp only [hu, a, norm_inner_symm]
  have hfin (s : Finset ι) : ∑ i ∈ s, ‖V (b i)‖ ^ 2 ≤ ∫ u, ‖e u‖ ^ 2 ∂μ := by
    simp_rw [hnorm]
    rw [← integral_finsetSum s (fun i _ ↦ hint i)]
    exact integral_mono (integrable_finsetSum s fun i _ ↦ hint i) he₂ fun u ↦
      sum_le_hasSum s (fun i _ ↦ hnn i u) (hparse u)
  have hsum : Summable (fun i ↦ ‖V (b i)‖ ^ 2) :=
    summable_of_sum_le (fun i ↦ by positivity) hfin
  refine ⟨(mem_hilbertSchmidtOperators_iff_summable_basis b V).mpr hsum, ?_⟩
  obtain ⟨D, hDc, hDd⟩ := exists_countable_dense X
  let S : Set ι := ⋃ q ∈ D, Function.support (fun i ↦ a i q)
  have hSc : S.Countable := hDc.biUnion fun q _ ↦ (hparse q).summable.countable_support
  have hzero (i : ι) (hi : i ∉ S) (u : X) : a i u = 0 := by
    have h : a i = fun _ ↦ 0 := Continuous.ext_on hDd (hcont i) continuous_const fun q hq ↦ by
      by_contra hne
      exact hi (Set.mem_biUnion hq hne)
    exact congrFun h u
  have : Countable S := hSc.to_subtype
  have hsuppV : Function.support (fun i ↦ ‖V (b i)‖ ^ 2) ⊆ S := by
    intro i hi
    by_contra hiS
    apply hi
    simp only [hnorm, hzero i hiS, integral_zero]
  have hsuppa (u : X) : Function.support (fun i ↦ a i u) ⊆ S := fun i hi ↦ by
    by_contra hiS
    exact hi (hzero i hiS u)
  calc ∑' i, ‖V (b i)‖ ^ 2 = ∑' i : S, ‖V (b i)‖ ^ 2 :=
        (tsum_subtype_eq_of_support_subset hsuppV).symm
    _ = ∑' i : S, ∫ u, a i u ∂μ := by simp only [hnorm]
    _ = ∫ u, ∑' i : S, a i u ∂μ := by
        refine integral_tsum_of_summable_integral_norm (fun i ↦ hint i) ?_
        have h := hsum.subtype (· ∈ S)
        refine h.congr fun i ↦ ?_
        simp only [Function.comp_apply, hnorm, Real.norm_of_nonneg (hnn _ _)]
    _ = ∫ u, ‖e u‖ ^ 2 ∂μ := by
        refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
        exact (tsum_subtype_eq_of_support_subset (hsuppa u)).trans (hparse u).tsum_eq

/-- Paper: Theorem 12.4.1.1, pp. 515–519. Hilbert–Schmidt norms of the factors of the projection
defect. The adjoint of an analysis operator is Hilbert–Schmidt with the same Hilbert–Schmidt
sum: under the hypotheses of `hilbertSchmidt_analysisOperator`, `V*` is Hilbert–Schmidt and
`∑ⱼ ‖V* cⱼ‖² = ∫ ‖e u‖² dμ` on every Hilbert basis `c` of `L²(μ)`. -/
theorem hilbertSchmidt_analysisOperator_adjoint {κ : Type*} (c : HilbertBasis κ ℂ (Lp ℂ 2 μ))
    (V : E →L[ℂ] Lp ℂ 2 μ) (e : X → E) (he : Continuous e)
    (he₂ : Integrable (fun u ↦ ‖e u‖ ^ 2) μ)
    (hV : ∀ f, (V f : X → ℂ) =ᵐ[μ] fun u ↦ ⟪e u, f⟫_ℂ) :
    V.adjoint ∈ hilbertSchmidtOperators (Lp ℂ 2 μ) E ∧
      ∑' j, ‖V.adjoint (c j)‖ ^ 2 = ∫ u, ‖e u‖ ^ 2 ∂μ := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℂ E
  obtain ⟨hV₂, hsum⟩ := hilbertSchmidt_analysisOperator b V e he he₂ hV
  obtain ⟨hA, hA_sum⟩ := adjoint_mem_hilbertSchmidtOperators_and_tsum_eq b c V hV₂
  exact ⟨hA, hA_sum.trans hsum⟩

/-- Paper: Theorem 12.4.1.1, pp. 515–519. Hilbert–Schmidt norms of the factors of the projection
defect. A synthesis operator has a Hilbert–Schmidt adjoint. Let `e : X → E` be continuous on a
separable space with `∫ ‖e u‖² dμ < ∞`, and let `U : L²(μ) → E` be bounded with
`⟪f, U g⟫ = ∫ ⟪f, e u⟫ g(u) dμ` (that is, `U g = ∫ g(u) e(u) dμ` weakly). Then `U*` is the
analysis operator `f ↦ ⟪e ·, f⟫`, it is Hilbert–Schmidt, and `∑ᵢ ‖U* bᵢ‖² = ∫ ‖e u‖² dμ` on
every Hilbert basis `b` of `E`. This is the form used for the left (column) factors
`(R L Xⱼ)*` of `norm_hilbertTrace_projectionDefect_le_sum_factors`. -/
theorem hilbertSchmidt_synthesisOperator_adjoint {ι : Type*} (b : HilbertBasis ι ℂ E)
    (U : Lp ℂ 2 μ →L[ℂ] E) (e : X → E) (he : Continuous e)
    (he₂ : Integrable (fun u ↦ ‖e u‖ ^ 2) μ)
    (hU : ∀ g f, ⟪f, U g⟫_ℂ = ∫ u, ⟪f, e u⟫_ℂ * g u ∂μ) :
    (∀ f, (U.adjoint f : X → ℂ) =ᵐ[μ] fun u ↦ ⟪e u, f⟫_ℂ) ∧
      U.adjoint ∈ hilbertSchmidtOperators E (Lp ℂ 2 μ) ∧
      ∑' i, ‖U.adjoint (b i)‖ ^ 2 = ∫ u, ‖e u‖ ^ 2 ∂μ := by
  have he2 : MemLp (fun u ↦ ‖e u‖) 2 μ :=
    (memLp_two_iff_integrable_sq_norm he.norm.aestronglyMeasurable).mpr
      (by simpa only [norm_norm] using he₂)
  have hmem (f : E) : MemLp (fun u ↦ ⟪e u, f⟫_ℂ) 2 μ := by
    refine (he2.const_mul ‖f‖).mono ((he.inner continuous_const).aestronglyMeasurable)
      (Eventually.of_forall fun u ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_comm]
    exact norm_inner_le_norm _ _
  have hadj (f : E) : U.adjoint f = (hmem f).toLp _ := by
    refine ext_inner_right ℂ fun g ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left, hU, MeasureTheory.L2.inner_def]
    refine integral_congr_ae (((hmem f).coeFn_toLp).mono fun u hu ↦ ?_)
    dsimp only at hu ⊢
    rw [hu, RCLike.inner_apply, inner_conj_symm, mul_comm]
  have hV (f : E) : (U.adjoint f : X → ℂ) =ᵐ[μ] fun u ↦ ⟪e u, f⟫_ℂ := by
    rw [hadj f]
    exact (hmem f).coeFn_toLp
  exact ⟨hV, hilbertSchmidt_analysisOperator b U.adjoint e he he₂ hV⟩

end AnalysisOperator

section ProjectionDefect

variable {E F G : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

/-- The trace of a nuclear operator that is a finite sum of products `Uⱼ Vⱼ` is bounded by the sum
of the products of the Hilbert–Schmidt norms of `Uⱼ*` and `Vⱼ`, computed on any Hilbert basis. -/
private theorem norm_hilbertTrace_sum_comp_le_basis {ι κ : Type*}
    (b : HilbertBasis ι ℂ E) (s : Finset κ) (U : κ → G →L[ℂ] E) (V : κ → E →L[ℂ] G)
    (hU : ∀ j ∈ s, (U j).adjoint ∈ hilbertSchmidtOperators E G)
    (hV : ∀ j ∈ s, V j ∈ hilbertSchmidtOperators E G)
    (C : nuclearEndomorphisms E) (hC : C.val = ∑ j ∈ s, (U j).comp (V j)) :
    ‖hilbertTrace C‖ ≤
      ∑ j ∈ s, Real.sqrt (∑' i, ‖(U j).adjoint (b i)‖ ^ 2) *
        Real.sqrt (∑' i, ‖V j (b i)‖ ^ 2) := by
  have hpair (j : κ) (hj : j ∈ s) := Real.summable_and_inner_le_Lp_mul_Lq_tsum_of_nonneg
    Real.HolderConjugate.two_two
    (fun i : ι ↦ norm_nonneg ((U j).adjoint (b i))) (fun i : ι ↦ norm_nonneg (V j (b i)))
    (by simpa only [Real.rpow_two] using
      (mem_hilbertSchmidtOperators_iff_summable_basis b _).mp (hU j hj))
    (by simpa only [Real.rpow_two] using
      (mem_hilbertSchmidtOperators_iff_summable_basis b _).mp (hV j hj))
  have hdiag := summable_norm_hilbertDiagonal b C.val C.property
  have htrace : hilbertTrace C = ∑' i, ⟪b i, C.val (b i)⟫_ℂ :=
    tsum_hilbertDiagonal_eq _ b C.val C.property
  have hpoint (i : ι) : ‖⟪b i, C.val (b i)⟫_ℂ‖ ≤
      ∑ j ∈ s, ‖(U j).adjoint (b i)‖ * ‖V j (b i)‖ := by
    rw [hC, sum_apply, inner_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    change ‖⟪b i, U j (V j (b i))⟫_ℂ‖ ≤ _
    rw [← (U j).adjoint_inner_left]
    exact norm_inner_le_norm _ _
  have hsumm : Summable (fun i ↦ ∑ j ∈ s, ‖(U j).adjoint (b i)‖ * ‖V j (b i)‖) :=
    summable_sum fun j hj ↦ (hpair j hj).1
  refine (congrArg norm htrace).le.trans ((norm_tsum_le_tsum_norm hdiag).trans ?_)
  refine (hdiag.tsum_le_tsum hpoint hsumm).trans ?_
  rw [Summable.tsum_finsetSum fun j hj ↦ (hpair j hj).1]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  simpa only [Real.sqrt_eq_rpow, Real.rpow_two] using (hpair j hj).2

/-- Paper: Theorem 12.4.1.1, pp. 515–519. The projection defect. The defect bound of
`norm_hilbertTrace_projectionDefect_le_complement_factors` for a finite sum of factorizations.
If `T = ∑ⱼ Xⱼ Yⱼ` over a finite set `s`, `R = 1 - P` and `D = (J P - J) L`, then
`‖tr (D T)‖ ≤ ∑ⱼ ‖(R L Xⱼ)*‖_HS ‖Yⱼ J R‖_HS`, the Hilbert–Schmidt norms being computed on any
Hilbert basis `b` of `E`, provided that each of these operators is Hilbert–Schmidt. A right
projection `Q` with `T Q = T` may be absorbed into the `Yⱼ`
(`norm_hilbertTrace_projectionDefect_le_sum_complement_factors`). -/
theorem norm_hilbertTrace_projectionDefect_le_sum_factors {ι κ : Type*}
    (b : HilbertBasis ι ℂ E) (J : E →L[ℂ] F) (hJ : Function.Injective J) (L : F →L[ℂ] E)
    (P : E →L[ℂ] E) (hP : P * P = P) (T : nuclearEndomorphisms F)
    (s : Finset κ) (X : κ → G →L[ℂ] F) (Y : κ → F →L[ℂ] G)
    (hFactor : T.val = ∑ j ∈ s, (X j).comp (Y j))
    (hTransfer : IsNuclearOperator ((L.comp T.val).comp J)) :
    let R : E →L[ℂ] E := 1 - P
    let D := (J.comp P - J).comp L
    (∀ j ∈ s, (R.comp (L.comp (X j))).adjoint ∈ hilbertSchmidtOperators E G) →
    (∀ j ∈ s, (Y j).comp (J.comp R) ∈ hilbertSchmidtOperators E G) →
    ‖hilbertTrace ⟨D * T.val, mul_mem_nuclearEndomorphisms_left D T⟩‖ ≤
      ∑ j ∈ s, Real.sqrt (∑' i, ‖(R.comp (L.comp (X j))).adjoint (b i)‖ ^ 2) *
        Real.sqrt (∑' i, ‖((Y j).comp (J.comp R)) (b i)‖ ^ 2) := by
  intro R D hU hV
  let C : nuclearEndomorphisms E := Isolated.nuclearCompress R ⟨_, hTransfer⟩
  have heq : C.val = ∑ j ∈ s, (R.comp (L.comp (X j))).comp ((Y j).comp (J.comp R)) := by
    ext x
    change R (L (T.val (J (R x)))) = _
    rw [hFactor, sum_apply, map_sum, map_sum, sum_apply]
    rfl
  have hTrace := hilbertTrace_projectionDefect_eq_neg_complement J hJ L P hP T hTransfer
  change hilbertTrace ⟨D * T.val, _⟩ = -hilbertTrace C at hTrace
  rw [hTrace, norm_neg]
  exact norm_hilbertTrace_sum_comp_le_basis b s _ _ hU hV C heq

/-- Paper: Theorem 12.4.1.1, pp. 515–519. The projection defect. The generalization of
`norm_hilbertTrace_projectionDefect_le_complement_factors` from one factorization `T = X Y` to a
finite sum `T = ∑ⱼ Xⱼ Yⱼ`. For a right-supported operator,
`T Q = T`, with `R = 1 - P` and `D = (J P - J) L`,
`‖tr (D T)‖ ≤ ∑ⱼ ‖(R L Xⱼ)*‖_HS ‖Yⱼ Q J R‖_HS`, the Hilbert–Schmidt norms being computed on any
Hilbert basis `b` of `E`, provided that each of these operators is Hilbert–Schmidt. -/
theorem norm_hilbertTrace_projectionDefect_le_sum_complement_factors {ι κ : Type*}
    (b : HilbertBasis ι ℂ E) (J : E →L[ℂ] F) (hJ : Function.Injective J) (L : F →L[ℂ] E)
    (P : E →L[ℂ] E) (hP : P * P = P) (Q : F →L[ℂ] F)
    (T : nuclearEndomorphisms F) (hRight : T.val * Q = T.val)
    (s : Finset κ) (X : κ → G →L[ℂ] F) (Y : κ → F →L[ℂ] G)
    (hFactor : T.val = ∑ j ∈ s, (X j).comp (Y j))
    (hTransfer : IsNuclearOperator ((L.comp T.val).comp J)) :
    let R : E →L[ℂ] E := 1 - P
    let D := (J.comp P - J).comp L
    (∀ j ∈ s, (R.comp (L.comp (X j))).adjoint ∈ hilbertSchmidtOperators E G) →
    (∀ j ∈ s, ((Y j).comp Q).comp (J.comp R) ∈ hilbertSchmidtOperators E G) →
    ‖hilbertTrace ⟨D * T.val, mul_mem_nuclearEndomorphisms_left D T⟩‖ ≤
      ∑ j ∈ s, Real.sqrt (∑' i, ‖(R.comp (L.comp (X j))).adjoint (b i)‖ ^ 2) *
        Real.sqrt (∑' i, ‖(((Y j).comp Q).comp (J.comp R)) (b i)‖ ^ 2) := by
  intro R D hU hV
  have hFactor' : T.val = ∑ j ∈ s, (X j).comp ((Y j).comp Q) := by
    calc T.val = T.val * Q := hRight.symm
      _ = ∑ j ∈ s, (X j).comp ((Y j).comp Q) := by
        rw [hFactor, Finset.sum_mul]
        rfl
  exact norm_hilbertTrace_projectionDefect_le_sum_factors b J hJ L P hP T s X
    (fun j ↦ (Y j).comp Q) hFactor' hTransfer hU hV

end ProjectionDefect

end RiemannMasullo
