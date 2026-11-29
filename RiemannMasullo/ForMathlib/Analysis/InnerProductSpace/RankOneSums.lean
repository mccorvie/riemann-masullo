module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.RCLike.Lemmas

/-! # Rank-one sums over orthonormal families, and uniform bounds from summable functionals

A finite sum `h ↦ ∑ bᵢ ⟪yᵢ, h⟫ q eᵢ` over two orthonormal families is a compact operator of norm at
most `‖q‖` when `‖bᵢ‖ ≤ 1`. By Banach–Steinhaus, continuous linear functionals that are summable at
every point of a Banach space have uniformly bounded finite partial sums. Together they turn the
summability of a family of traces against every compact operator into a bound for a weighted
series (`Isolated.spectralStripConvolution_compact_block_series_forces_trueGaps`).
-/

@[expose] public noncomputable section

open scoped InnerProductSpace

namespace RiemannMasullo

/-- Banach–Steinhaus for finite partial sums. If continuous linear functionals on a Banach
space are summable at every point, their finite partial sums are bounded in norm by one
constant. -/
theorem exists_norm_finset_sum_apply_le_of_summable {𝕜 E Z : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E] (T : Z → StrongDual 𝕜 E)
    (h : ∀ U, Summable fun z ↦ T z U) :
    ∃ B : ℝ, ∀ (K : Finset Z) (U : E), ‖∑ z ∈ K, T z U‖ ≤ B * ‖U‖ := by
  obtain ⟨B, hB⟩ := banach_steinhaus (g := fun K : Finset Z ↦ ∑ z ∈ K, T z) fun U ↦ by
    refine ⟨∑' z, ‖T z U‖, fun K ↦ ?_⟩
    rw [sum_apply]
    exact (norm_sum_le _ _).trans
      ((summable_norm_iff.mpr (h U)).sum_le_tsum K fun _ _ ↦ norm_nonneg _)
  refine ⟨B, fun K U ↦ ?_⟩
  have h1 := (∑ z ∈ K, T z).le_opNorm U
  rw [sum_apply] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right (hB K) (norm_nonneg _))

/-- A finite sum `∑ bᵢ ⟪yᵢ, h⟫ eᵢ` over two orthonormal families, with coefficients of norm at
most one, has norm at most `‖h‖`. -/
theorem norm_sum_smul_inner_smul_le {𝕜 E G ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] {y : ι → E}
    {e : ι → G} (hy : Orthonormal 𝕜 y) (he : Orthonormal 𝕜 e) {b : ι → 𝕜}
    (hb : ∀ i, ‖b i‖ ≤ 1) (K : Finset ι) (h : E) :
    ‖∑ i ∈ K, (b i * ⟪y i, h⟫_𝕜) • e i‖ ≤ ‖h‖ := by
  have hsq : ‖∑ i ∈ K, (b i * ⟪y i, h⟫_𝕜) • e i‖ ^ 2 = ∑ i ∈ K, ‖b i * ⟪y i, h⟫_𝕜‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := 𝕜), he.inner_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]
  refine pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero |>.mp ?_
  rw [hsq]
  refine (Finset.sum_le_sum fun i _ ↦ ?_).trans (hy.sum_inner_products_le h)
  rw [norm_mul, mul_pow]
  exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (norm_nonneg _) (hb i))

/-- A finite sum of rank-one operators `h ↦ f h • v` is a compact operator. -/
theorem sum_smulRight_mem_compactOperator {𝕜 E V ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [NormedAddCommGroup V] [NormedSpace 𝕜 V] (f : ι → StrongDual 𝕜 E)
    (v : ι → V) (s : Finset ι) :
    ∑ i ∈ s, (f i).smulRight (v i) ∈ compactOperator (RingHom.id 𝕜) E V := by
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  have he : (f i).smulRight (v i) = (ContinuousLinearMap.toSpanSingleton 𝕜 (v i)).comp (f i) := by
    ext u
    simp
  rw [he]
  exact (isCompactOperator_of_locallyCompactSpace_dom (f i)).clm_comp
    (ContinuousLinearMap.toSpanSingleton 𝕜 (v i))

/-- The finite-rank operator `h ↦ ∑ bᵢ ⟪yᵢ, h⟫ q eᵢ`, for orthonormal families `y` and `e`,
coefficients of norm at most one and a bounded operator `q`, has norm at most `‖q‖`. -/
theorem norm_sum_smulRight_innerSL_le {𝕜 E G V ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [NormedAddCommGroup V]
    [NormedSpace 𝕜 V] {y : ι → E} {e : ι → G} (hy : Orthonormal 𝕜 y) (he : Orthonormal 𝕜 e)
    {b : ι → 𝕜} (hb : ∀ i, ‖b i‖ ≤ 1) (q : G →L[𝕜] V) (s : Finset ι) :
    ‖∑ i ∈ s, (innerSL 𝕜 (y i)).smulRight (b i • q (e i))‖ ≤ ‖q‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg q) fun h ↦ ?_
  have hq : (∑ i ∈ s, (innerSL 𝕜 (y i)).smulRight (b i • q (e i))) h =
      q (∑ i ∈ s, (b i * ⟪y i, h⟫_𝕜) • e i) := by
    simp only [sum_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, map_sum,
      map_smul, smul_smul, mul_comm]
  rw [hq]
  exact (q.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (norm_sum_smul_inner_smul_le hy he hb s h) (norm_nonneg q))

end RiemannMasullo
