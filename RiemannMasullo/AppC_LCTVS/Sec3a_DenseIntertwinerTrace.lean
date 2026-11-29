module

public import RiemannMasullo.AppC_LCTVS.Sec3a
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith

/-! # Trace comparison across a dense intertwiner

For a dense-range contraction intertwining two nuclear endomorphisms, the difference
of their traces is the trace of the source endomorphism compressed to the kernel.
Geometric sums give uniformly bounded products converging strongly to the identity
on the target and to the orthogonal complement of the kernel on the source.
-/

public noncomputable section

open Filter Topology Set
open scoped InnerProductSpace

namespace RiemannMasullo

section DenseTraceJump

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]

private abbrev leftMulNuclear (A : X →L[ℂ] X) (T : nuclearEndomorphisms X) :
    nuclearEndomorphisms X := ⟨A * T.val, mul_mem_nuclearEndomorphisms_left A T⟩

private abbrev rightMulNuclear (T : nuclearEndomorphisms X) (A : X →L[ℂ] X) :
    nuclearEndomorphisms X := ⟨T.val * A, mul_mem_nuclearEndomorphisms_right A T⟩

/-- Evaluate the Hilbert trace using a summable series with bounded rank-one legs. -/
private theorem hilbertTrace_eq_tsum_of_boundedSeries (T : nuclearEndomorphisms X) (a : ℕ → ℂ)
    (φ : ℕ → X →L[ℂ] ℂ) (v : ℕ → X) (ha : Summable fun n ↦ ‖a n‖)
    (hφ : ∃ C : ℝ, ∀ n, ‖φ n‖ ≤ C) (hv : ∃ D : ℝ, ∀ n, ‖v n‖ ≤ D)
    (hs : ∀ x, HasSum (fun n ↦ (a n * φ n x) • v n) (T.val x)) :
    hilbertTrace T = ∑' n, a n * φ n (v n) := by
  obtain ⟨D, hD⟩ := hv
  let R := max D 1
  let c : ℂ := R
  have hR : 0 < R := zero_lt_one.trans_le (le_max_right _ _)
  have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have hcn : ‖c‖ = R := by simp [c, abs_of_pos hR]
  let U := Metric.closedBall (0 : X) 1
  have hvU (n : ℕ) : c⁻¹ • v n ∈ U := by
    change dist (c⁻¹ • v n) 0 ≤ 1
    rw [dist_zero_right, norm_smul, norm_inv, hcn, inv_mul_le_iff₀ hR, mul_one]
    exact (hD n).trans (le_max_left _ _)
  let p : NuclearPresentation T.val := {
    coeff := fun n ↦ a n * c
    functional := φ
    disc := U
    isBanachDisc := isBanachDisc_closedUnitBall
    vector := fun n ↦ ⟨c⁻¹ • v n, Submodule.subset_span (hvU n)⟩
    vector_mem := hvU
    summable_coeff := by simpa only [norm_mul] using ha.mul_right ‖c‖
    equicontinuous := ((NormedSpace.equicontinuous_tfae φ).out 6 1).mp hφ
    hasSum := fun x ↦ (hs x).congr_fun fun n ↦ by
      change (a n * c * φ n x) • (c⁻¹ • v n) = (a n * φ n x) • v n
      rw [smul_smul, mul_right_comm (a n) c, mul_inv_cancel_right₀ hc] }
  let hT : IsNuclearOperator T.val := T.property
  have htr : HasSum (fun n ↦ p.coeff n * p.functional n (p.vector n))
      (nuclearTrace hilbert_approximationProperty T.val hT) :=
    ((exists_nuclearTrace_hasSum hilbert_approximationProperty T.val hT).exists.choose_spec p).2
  calc
    hilbertTrace T = nuclearTrace hilbert_approximationProperty T.val hT :=
      hilbertTrace_eq_nuclearTrace T
    _ = ∑' n, p.coeff n * p.functional n (p.vector n) := htr.tsum_eq.symm
    _ = _ := by
      apply tsum_congr
      intro n
      change (a n * c) * φ n (c⁻¹ • v n) = a n * φ n (v n)
      rw [map_smul, smul_eq_mul, mul_assoc, ← mul_assoc c, mul_inv_cancel₀ hc, one_mul]

private theorem hilbertTrace_intertwining_products (J : X →L[ℂ] Y)
    (T : nuclearEndomorphisms X) (S : nuclearEndomorphisms Y)
    (hJ : J.comp T.val = S.val.comp J) (B : Y →L[ℂ] X) :
    hilbertTrace (leftMulNuclear (B.comp J) T) = hilbertTrace (rightMulNuclear S (J.comp B)) := by
  obtain ⟨a, φ, v, ha, hφ, hv, hseries⟩ :=
    (isNuclearOperator_iff_isBanachNuclear T.val).mp T.property
  obtain ⟨C, hC, hφC⟩ := (Metric.isBounded_range_of_tendsto φ hφ).exists_pos_norm_le
  obtain ⟨D, hD, hvD⟩ := (Metric.isBounded_range_of_tendsto v hv).exists_pos_norm_le
  have hφ' (n : ℕ) : ‖φ n‖ ≤ C := hφC _ (mem_range_self n)
  have hv' (n : ℕ) : ‖v n‖ ≤ D := hvD _ (mem_range_self n)
  have hJv (n : ℕ) : ‖J (v n)‖ ≤ ‖J‖ * D :=
    (J.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hv' n) (norm_nonneg _))
  have hBJv (n : ℕ) : ‖B (J (v n))‖ ≤ ‖B‖ * (‖J‖ * D) :=
    (B.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hJv n) (norm_nonneg _))
  have hφB (n : ℕ) : ‖(φ n).comp B‖ ≤ C * ‖B‖ :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right (hφ' n) (norm_nonneg _))
  have hseriesX (x : X) : HasSum (fun n ↦ (a n * φ n x) • B (J (v n)))
      ((leftMulNuclear (B.comp J) T).val x) := by
    simpa only [map_smul, ContinuousLinearMap.comp_apply, mul_apply_eq_comp] using
      (B.comp J).hasSum (hseries x)
  have hseriesY (y : Y) : HasSum (fun n ↦ (a n * (φ n).comp B y) • J (v n))
      ((rightMulNuclear S (J.comp B)).val y) := by
    have hy' : J (T.val (B y)) = S.val (J (B y)) :=
      DFunLike.congr_fun hJ (B y)
    simpa only [map_smul, ContinuousLinearMap.comp_apply, mul_apply_eq_comp, hy'] using
      J.hasSum (hseries (B y))
  rw [hilbertTrace_eq_tsum_of_boundedSeries _ a φ _ ha ⟨C, hφ'⟩ ⟨_, hBJv⟩ hseriesX,
    hilbertTrace_eq_tsum_of_boundedSeries _ a _ _ ha ⟨_, hφB⟩ ⟨_, hJv⟩ hseriesY]
  rfl

private theorem tendsto_hilbertTrace_leftMul_of_strong {ι : Type*} {l : Filter ι}
    (T : nuclearEndomorphisms X) (A : ι → X →L[ℂ] X) (A₀ : X →L[ℂ] X) {C : ℝ}
    (hb : ∀ᶠ i in l, ‖A i‖ ≤ C)
    (hA : ∀ x, Tendsto (fun i ↦ A i x) l (𝓝 (A₀ x))) :
    Tendsto (fun i ↦ hilbertTrace (leftMulNuclear (A i) T)) l
      (𝓝 (hilbertTrace (leftMulNuclear A₀ T))) := by
  obtain ⟨a, φ, v, ha, hφ, hv, hseries⟩ :=
    (isNuclearOperator_iff_isBanachNuclear T.val).mp T.property
  obtain ⟨D, hD, hφD⟩ := (Metric.isBounded_range_of_tendsto φ hφ).exists_pos_norm_le
  obtain ⟨E, hE, hvE⟩ := (Metric.isBounded_range_of_tendsto v hv).exists_pos_norm_le
  have hφ' (n : ℕ) : ‖φ n‖ ≤ D := hφD _ (mem_range_self n)
  have hv' (n : ℕ) : ‖v n‖ ≤ E := hvE _ (mem_range_self n)
  have hcost (U : X →L[ℂ] X) {M : ℝ} (hU : ‖U‖ ≤ M) (n : ℕ) :
      ‖a n‖ * (‖φ n‖ * ‖U (v n)‖) ≤ ‖a n‖ * (D * (M * E)) := by
    have hUV : ‖U (v n)‖ ≤ M * E :=
      (U.le_opNorm _).trans (mul_le_mul hU (hv' n) (norm_nonneg _)
        ((norm_nonneg _).trans hU))
    gcongr
    exact hφ' n
  have htr (U : X →L[ℂ] X) :
      hilbertTrace (leftMulNuclear U T) = ∑' n, a n * φ n (U (v n)) := by
    refine hilbertTrace_eq_tsum_of_boundedSeries _ a φ _ ha ⟨D, hφ'⟩
      ⟨‖U‖ * E, fun n ↦ (U.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (hv' n) (norm_nonneg _))⟩ fun x ↦ ?_
    simpa only [map_smul, mul_apply_eq_comp] using U.hasSum (hseries x)
  simp_rw [htr]
  apply tendsto_tsum_of_dominated_convergence (ha.mul_right (D * (C * E)))
  · intro n
    exact ((φ n).continuous.tendsto _ |>.comp (hA (v n))).const_mul (a n)
  · filter_upwards [hb] with i hi n
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left ((φ n).le_opNorm _) (norm_nonneg _)).trans
      (hcost (A i) hi n)

/-- Two bounded strong product limits give the trace identity across an intertwiner.
Taking `P` to be the projection onto the kernel orthogonal complement gives the kernel trace. -/
private theorem hilbertTrace_sub_eq_of_strong_product_limits
    {ι : Type*} {l : Filter ι} [l.NeBot] (J : X →L[ℂ] Y)
    (T : nuclearEndomorphisms X) (S : nuclearEndomorphisms Y)
    (hJ : J.comp T.val = S.val.comp J) (B : ι → Y →L[ℂ] X) (P : X →L[ℂ] X)
    {Cx Cy : ℝ}
    (hx : ∀ᶠ i in l, ‖(B i).comp J‖ ≤ Cx) (hy : ∀ᶠ i in l, ‖J.comp (B i)‖ ≤ Cy)
    (hxlim : ∀ x, Tendsto (fun i ↦ B i (J x)) l (𝓝 (P x)))
    (hylim : ∀ y, Tendsto (fun i ↦ J (B i y)) l (𝓝 y)) :
    hilbertTrace T - hilbertTrace S =
      hilbertTrace ⟨(1 - P) * T.val, mul_mem_nuclearEndomorphisms_left (1 - P) T⟩ := by
  have hX := tendsto_hilbertTrace_leftMul_of_strong T (fun i ↦ (B i).comp J) P hx hxlim
  have hy' (y : Y) : Tendsto (fun i ↦ (J.comp (B i)) y) l
      (𝓝 ((1 : Y →L[ℂ] Y) y)) := by simpa using hylim y
  have hY := tendsto_hilbertTrace_leftMul_of_strong S (fun i ↦ J.comp (B i)) 1 hy hy'
  have hOne : leftMulNuclear (1 : Y →L[ℂ] Y) S = S := Subtype.ext (one_mul _)
  rw [hOne] at hY
  have hTrace (i : ι) : hilbertTrace (leftMulNuclear ((B i).comp J) T) =
      hilbertTrace (leftMulNuclear (J.comp (B i)) S) := by
    have hcyclic := hilbertTrace_intertwining_products (ContinuousLinearMap.id ℂ Y) S S
      (by simp) (J.comp (B i))
    simp only [ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp] at hcyclic
    exact (hilbertTrace_intertwining_products J T S hJ (B i)).trans hcyclic.symm
  have hEq := tendsto_nhds_unique hX (hY.congr fun i ↦ (hTrace i).symm)
  obtain ⟨tr, htr⟩ := hilbertTrace_linear (H := X)
  have hprod : T - leftMulNuclear P T = leftMulNuclear (1 - P) T := by
    apply Subtype.ext
    change T.val - P * T.val = (1 - P) * T.val
    rw [sub_mul, one_mul]
  rw [← hEq, ← htr T, ← htr (leftMulNuclear P T), ← map_sub, hprod, htr]

private theorem norm_sub_adjoint_comp_sq_add_norm_sq_le (J : X →L[ℂ] Y) (hJ : ‖J‖ ≤ 1) (x : X) :
    ‖((1 : X →L[ℂ] X) - J.adjoint.comp J) x‖ ^ 2 + ‖J x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  have h_adj : ‖J.adjoint (J x)‖ ≤ ‖J x‖ := by
    calc
      _ ≤ ‖J.adjoint‖ * ‖J x‖ := J.adjoint.le_opNorm _
      _ ≤ 1 * ‖J x‖ := by
        rw [ContinuousLinearMap.adjoint.norm_map]
        exact mul_le_mul_of_nonneg_right hJ (norm_nonneg _)
      _ = _ := one_mul _
  have hsq : ‖J.adjoint (J x)‖ ^ 2 ≤ ‖J x‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h_adj _
  change ‖x - J.adjoint (J x)‖ ^ 2 + ‖J x‖ ^ 2 ≤ ‖x‖ ^ 2
  rw [norm_sub_sq (𝕜 := ℂ), J.adjoint_inner_right, inner_self_eq_norm_sq_to_K,
    RCLike.re_ofReal_pow]
  linarith

private theorem norm_one_sub_adjoint_comp_le_one (J : X →L[ℂ] Y) (hJ : ‖J‖ ≤ 1) :
    ‖(1 : X →L[ℂ] X) - J.adjoint.comp J‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]
  exact le_of_pow_le_pow_left₀ (by decide) (norm_nonneg _)
    (le_trans (le_add_of_nonneg_right (sq_nonneg _)) (norm_sub_adjoint_comp_sq_add_norm_sq_le J hJ x))

omit [CompleteSpace X] in
private theorem norm_pow_le_one_of_contraction (C : X →L[ℂ] X) (hC : ‖C‖ ≤ 1) (n : ℕ) :
    ‖C ^ n‖ ≤ 1 := by
  induction n with
  | zero =>
    rw [pow_zero, ContinuousLinearMap.one_def]
    exact ContinuousLinearMap.norm_id_le
  | succ n ih =>
    rw [pow_succ]
    calc
      _ ≤ ‖C ^ n‖ * ‖C‖ := norm_mul_le _ _
      _ ≤ 1 * 1 := mul_le_mul ih hC (norm_nonneg _) zero_le_one
      _ = 1 := one_mul _

omit [CompleteSpace X] in
private theorem norm_one_sub_pow_le_two (C : X →L[ℂ] X) (hC : ‖C‖ ≤ 1) (n : ℕ) :
    ‖1 - C ^ n‖ ≤ 2 := by
  have h1 : ‖(1 : X →L[ℂ] X)‖ ≤ 1 := by
    rw [ContinuousLinearMap.one_def]
    exact ContinuousLinearMap.norm_id_le
  calc
    _ ≤ ‖(1 : X →L[ℂ] X)‖ + ‖C ^ n‖ := norm_sub_le _ _
    _ ≤ 1 + 1 := add_le_add h1 (norm_pow_le_one_of_contraction C hC n)
    _ = 2 := by norm_num

private theorem tendsto_complement_pow_on_gram_range (J : X →L[ℂ] Y)
    (hJ : ‖J‖ ≤ 1) (x : X) :
    Tendsto (fun n : ℕ ↦ (((1 : X →L[ℂ] X) - J.adjoint.comp J) ^ n) (J.adjoint (J x)))
      atTop (𝓝 0) := by
  let A := J.adjoint.comp J
  let C := (1 : X →L[ℂ] X) - A
  have hstep (n : ℕ) : ‖(C ^ (n + 1)) x‖ ^ 2 + ‖J ((C ^ n) x)‖ ^ 2 ≤ ‖(C ^ n) x‖ ^ 2 := by
    rw [show C ^ (n + 1) = C * C ^ n from pow_succ' C n, mul_apply_eq_comp]
    exact norm_sub_adjoint_comp_sq_add_norm_sq_le J hJ _
  have hsum (n : ℕ) :
      (∑ i ∈ Finset.range n, ‖J ((C ^ i) x)‖ ^ 2) + ‖(C ^ n) x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      linarith [hstep n]
  have hsummable : Summable fun n : ℕ ↦ ‖J ((C ^ n) x)‖ ^ 2 :=
    summable_of_sum_range_le (fun _ ↦ sq_nonneg _) (fun n ↦
      (le_add_of_nonneg_right (sq_nonneg _)).trans (hsum n))
  have hJlim : Tendsto (fun n : ℕ ↦ J ((C ^ n) x)) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    have h := Metric.tendsto_nhds.mp hsummable.tendsto_atTop_zero (ε ^ 2) (sq_pos_of_pos hε)
    filter_upwards [h] with n hn
    rw [dist_zero_right]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at hn
    exact lt_of_pow_lt_pow_left₀ 2 (le_of_lt hε) hn
  have hAlim := (J.adjoint.continuous.tendsto' 0 0 (map_zero _)).comp hJlim
  change Tendsto (fun n : ℕ ↦ (C ^ n) (A x)) atTop (𝓝 0)
  apply hAlim.congr
  intro n
  have hcomm : Commute A C := (Commute.one_right A).sub_right (Commute.refl A)
  exact DFunLike.congr_fun (hcomm.pow_right n).eq x

private theorem tendsto_complement_pow_on_ker_orthogonal (J : X →L[ℂ] Y)
    (hJ : ‖J‖ ≤ 1) (x : X) (hx : x ∈ J.kerᗮ) :
    Tendsto (fun n : ℕ ↦ (((1 : X →L[ℂ] X) - J.adjoint.comp J) ^ n) x) atTop (𝓝 0) := by
  let A := J.adjoint.comp J
  let C := (1 : X →L[ℂ] X) - A
  have hA : A.adjoint = A := by simp [A, ContinuousLinearMap.adjoint_comp]
  have hrange : J.kerᗮ = A.range.topologicalClosure := by
    rw [← J.ker_adjoint_comp_self, A.orthogonal_ker, hA]
  rw [hrange] at hx
  change x ∈ closure (A.range : Set X) at hx
  have hC := norm_pow_le_one_of_contraction C (norm_one_sub_adjoint_comp_le_one J hJ)
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨_, ⟨y, rfl⟩, hy⟩ := Metric.mem_closure_iff.mp hx (ε / 2) (half_pos hε)
  have hsmall := Metric.tendsto_nhds.mp (tendsto_complement_pow_on_gram_range J hJ y)
    (ε / 2) (half_pos hε)
  filter_upwards [hsmall] with n hn
  rw [dist_zero_right] at hn ⊢
  change ‖(C ^ n) (A y)‖ < ε / 2 at hn
  have hdiff : ‖(C ^ n) (x - A y)‖ ≤ ‖x - A y‖ := by
    calc
      _ ≤ ‖C ^ n‖ * ‖x - A y‖ := (C ^ n).le_opNorm _
      _ ≤ 1 * ‖x - A y‖ := mul_le_mul_of_nonneg_right (hC n) (norm_nonneg _)
      _ = _ := one_mul _
  have hy' : ‖x - A y‖ < ε / 2 := by
    simpa only [dist_eq_norm, ContinuousLinearMap.coe_coe] using hy
  change ‖(C ^ n) x‖ < ε
  calc
    _ = ‖(C ^ n) (x - A y) + (C ^ n) (A y)‖ := by rw [← map_add, sub_add_cancel]
    _ ≤ ‖(C ^ n) (x - A y)‖ + ‖(C ^ n) (A y)‖ := norm_add_le _ _
    _ < ε := by linarith

/-- For a contraction `J`, powers of `1 - J.adjoint.comp J` tend strongly to the kernel projection. -/
private theorem tendsto_complement_pow_to_kernelProjection (J : X →L[ℂ] Y) (hJ : ‖J‖ ≤ 1) (x : X) :
    Tendsto (fun n : ℕ ↦ (((1 : X →L[ℂ] X) - J.adjoint.comp J) ^ n) x)
      atTop (𝓝 (J.ker.starProjection x)) := by
  let C := (1 : X →L[ℂ] X) - J.adjoint.comp J
  let k := J.ker.starProjection x
  have hk : J k = 0 := LinearMap.mem_ker.mp (Submodule.starProjection_apply_mem _ _)
  have hCk : C k = k := by simp [C, hk]
  have hfix (n : ℕ) : (C ^ n) k = k := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', mul_apply_eq_comp, ih, hCk]
  have hnull := tendsto_complement_pow_on_ker_orthogonal J hJ (x - k)
    (Submodule.sub_starProjection_mem_orthogonal _)
  have hlim : Tendsto (fun n : ℕ ↦ (C ^ n) (x - k) + k) atTop (𝓝 k) := by
    simpa only [zero_add] using hnull.add (tendsto_const_nhds (x := k))
  refine hlim.congr fun n ↦ ?_
  change (C ^ n) (x - k) + k = (C ^ n) x
  rw [map_sub, hfix, sub_add_cancel]

private theorem intertwining_complement_pow_apply (J : X →L[ℂ] Y) (n : ℕ) (x : X) :
    J (((1 - J.adjoint.comp J) ^ n) x) = ((1 - J.comp J.adjoint) ^ n) (J x) := by
  have hstep (z : X) : J ((1 - J.adjoint.comp J) z) = (1 - J.comp J.adjoint) (J z) := by
    simp
  induction n with
  | zero => simp
  | succ n ih => simp only [pow_succ', mul_apply_eq_comp, hstep, ih]

/-- A dense-range contraction has approximate inverses whose two products are uniformly bounded.
The products tend strongly to the identity and the kernel orthogonal complement. -/
private theorem exists_boundedApproximateInverse_of_denseRange (J : X →L[ℂ] Y) (hJ : ‖J‖ ≤ 1)
    (hdense : DenseRange J) :
    ∃ B : ℕ → Y →L[ℂ] X,
      (∀ n, ‖(B n).comp J‖ ≤ 2) ∧ (∀ n, ‖J.comp (B n)‖ ≤ 2) ∧
      (∀ x, Tendsto (fun n ↦ B n (J x)) atTop (𝓝 ((1 - J.ker.starProjection) x))) ∧
      (∀ y, Tendsto (fun n ↦ J (B n y)) atTop (𝓝 y)) := by
  let A := J.adjoint.comp J
  let C := (1 : X →L[ℂ] X) - A
  let D := (1 : Y →L[ℂ] Y) - J.comp J.adjoint
  let B (n : ℕ) := (∑ i ∈ Finset.range n, C ^ i).comp J.adjoint
  have hBleft (n : ℕ) : (B n).comp J = 1 - C ^ n := by
    change (∑ i ∈ Finset.range n, C ^ i) * A = 1 - C ^ n
    rw [show A = 1 - C by simp [C]]
    exact geom_sum_mul_neg C n
  have hBright (n : ℕ) : J.comp (B n) = 1 - D ^ n := by
    have hsum : J.comp (B n) = (∑ i ∈ Finset.range n, D ^ i) * (J.comp J.adjoint) := by
      ext y
      simp only [B, ContinuousLinearMap.comp_apply, sum_apply, map_sum,
        mul_apply_eq_comp]
      exact Finset.sum_congr rfl fun i _ ↦ intertwining_complement_pow_apply J i (J.adjoint y)
    rw [hsum, show J.comp J.adjoint = 1 - D by simp [D]]
    exact geom_sum_mul_neg D n
  have hadj : ‖J.adjoint‖ ≤ 1 := by simpa only [ContinuousLinearMap.adjoint.norm_map] using hJ
  have hC : ‖C‖ ≤ 1 := norm_one_sub_adjoint_comp_le_one J hJ
  have hD : ‖D‖ ≤ 1 := by
    simpa only [D, ContinuousLinearMap.adjoint_adjoint] using
      (norm_one_sub_adjoint_comp_le_one J.adjoint hadj)
  have hrange : J.range.topologicalClosure = ⊤ := by
    refine Submodule.eq_top_iff'.mpr fun y ↦ ?_
    exact hdense y
  have hker : J.adjoint.ker = ⊥ := by
    rw [← J.orthogonal_range, ← Submodule.orthogonal_closure, hrange,
      Submodule.top_orthogonal_eq_bot]
  refine ⟨B, ?_, ?_, ?_, ?_⟩
  · intro n
    rw [hBleft]
    exact norm_one_sub_pow_le_two C hC n
  · intro n
    rw [hBright]
    exact norm_one_sub_pow_le_two D hD n
  · intro x
    have hx := (tendsto_const_nhds (x := x)).sub (tendsto_complement_pow_to_kernelProjection J hJ x)
    change Tendsto (fun n ↦ ((B n).comp J) x) atTop (𝓝 ((1 - J.ker.starProjection) x))
    simpa only [hBleft, sub_apply, one_apply_eq_self] using hx
  · intro y
    have h0 : Tendsto (fun n : ℕ ↦ (D ^ n) y) atTop (𝓝 0) := by
      simpa only [D, ContinuousLinearMap.adjoint_adjoint, hker, Submodule.starProjection_bot,
        zero_apply] using tendsto_complement_pow_to_kernelProjection J.adjoint hadj y
    have hy := (tendsto_const_nhds (x := y)).sub h0
    change Tendsto (fun n ↦ (J.comp (B n)) y) atTop (𝓝 y)
    simpa only [hBright, sub_apply, one_apply_eq_self, sub_zero] using hy

/-- The difference of the traces of two nuclear endomorphisms intertwined by a
dense-range contraction is the trace of the source endomorphism on the kernel. -/
theorem hilbertTrace_sub_eq_kernelProjection_of_denseRange
    (J : X →L[ℂ] Y) (hJ : ‖J‖ ≤ 1) (hdense : DenseRange J)
    (T : nuclearEndomorphisms X) (S : nuclearEndomorphisms Y)
    (hIntertwine : J.comp T.val = S.val.comp J) :
    hilbertTrace T - hilbertTrace S =
      hilbertTrace ⟨J.ker.starProjection * T.val,
        mul_mem_nuclearEndomorphisms_left J.ker.starProjection T⟩ := by
  obtain ⟨B, hBX, hBY, hX, hY⟩ := exists_boundedApproximateInverse_of_denseRange J hJ hdense
  have h := hilbertTrace_sub_eq_of_strong_product_limits
    J T S hIntertwine B (1 - J.ker.starProjection)
    (Filter.Eventually.of_forall hBX) (Filter.Eventually.of_forall hBY) hX hY
  simpa only [sub_sub_cancel] using h

/-- Applying powers of the complementary Gram operators on both sides of a
dense intertwiner leaves the trace difference equal to the original kernel trace.
The case `n = 0` compares the two full traces. -/
theorem hilbertTrace_complement_pow_sub_eq_kernelProjection_of_denseRange
    (J : X →L[ℂ] Y) (hJ : ‖J‖ ≤ 1) (hdense : DenseRange J)
    (T : nuclearEndomorphisms X) (S : nuclearEndomorphisms Y)
    (hIntertwine : J.comp T.val = S.val.comp J) (n : ℕ) :
    hilbertTrace ⟨(1 - J.adjoint.comp J) ^ n * T.val,
        mul_mem_nuclearEndomorphisms_left _ T⟩ -
      hilbertTrace ⟨(1 - J.comp J.adjoint) ^ n * S.val,
        mul_mem_nuclearEndomorphisms_left _ S⟩ =
        hilbertTrace ⟨J.ker.starProjection * T.val,
          mul_mem_nuclearEndomorphisms_left _ T⟩ := by
  let C := (1 : X →L[ℂ] X) - J.adjoint.comp J
  let D := (1 : Y →L[ℂ] Y) - J.comp J.adjoint
  let P := J.ker.starProjection
  have hJP : J.comp P = 0 := by
    ext x
    change J (P x) = 0
    exact LinearMap.mem_ker.mp (show P x ∈ J.ker from Submodule.starProjection_apply_mem _ x)
  have hPJ : P.comp J.adjoint = 0 := by
    have hPadj : P.adjoint = P := (isSelfAdjoint_starProjection J.ker).adjoint_eq
    have h := congrArg (fun A : X →L[ℂ] Y ↦ A.adjoint) hJP
    simpa [ContinuousLinearMap.adjoint_comp, hPadj] using h
  have hPC : P * C = P := by
    ext x
    have hz : P (J.adjoint (J x)) = 0 := DFunLike.congr_fun hPJ (J x)
    simp only [C, mul_apply_eq_comp, sub_apply, one_apply_eq_self,
      ContinuousLinearMap.comp_apply, map_sub, hz, sub_zero]
  have hPCpow (k : ℕ) : P * C ^ k = P := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ← mul_assoc, ih, hPC]
  let A := leftMulNuclear (C ^ n) T
  let B := leftMulNuclear (D ^ n) S
  have hAB : J.comp A.val = B.val.comp J := by
    ext x
    change J ((C ^ n) (T.val x)) = (D ^ n) (S.val (J x))
    rw [show J ((C ^ n) (T.val x)) = (D ^ n) (J (T.val x)) from
      intertwining_complement_pow_apply J n (T.val x)]
    exact congrArg (D ^ n) (DFunLike.congr_fun hIntertwine x)
  have hPA : leftMulNuclear P A = leftMulNuclear P T := by
    apply Subtype.ext
    change P * (C ^ n * T.val) = P * T.val
    rw [← mul_assoc, hPCpow]
  change hilbertTrace A - hilbertTrace B = hilbertTrace (leftMulNuclear P T)
  rw [hilbertTrace_sub_eq_kernelProjection_of_denseRange J hJ hdense A B hAB]
  change hilbertTrace (leftMulNuclear P A) = hilbertTrace (leftMulNuclear P T)
  rw [hPA]

/-- The difference between a filtered wide trace and the kernel trace is
bounded by the unfiltered narrow trace norm, uniformly in the power. -/
theorem norm_hilbertTrace_complement_pow_sub_kernelProjection_le
    (J : X →L[ℂ] Y) (hJ : ‖J‖ ≤ 1) (hdense : DenseRange J)
    (T : nuclearEndomorphisms X) (S : nuclearEndomorphisms Y)
    (hIntertwine : J.comp T.val = S.val.comp J) (n : ℕ) :
    ‖hilbertTrace ⟨(1 - J.adjoint.comp J) ^ n * T.val,
        mul_mem_nuclearEndomorphisms_left _ T⟩ -
      hilbertTrace ⟨J.ker.starProjection * T.val,
        mul_mem_nuclearEndomorphisms_left _ T⟩‖ ≤ traceNorm S := by
  rw [← hilbertTrace_complement_pow_sub_eq_kernelProjection_of_denseRange
    J hJ hdense T S hIntertwine n, sub_sub_cancel]
  have hadj : ‖J.adjoint‖ ≤ 1 := by simpa only [ContinuousLinearMap.adjoint.norm_map] using hJ
  have hD : ‖(1 : Y →L[ℂ] Y) - J.comp J.adjoint‖ ≤ 1 := by
    simpa only [ContinuousLinearMap.adjoint_adjoint] using
      (norm_one_sub_adjoint_comp_le_one J.adjoint hadj)
  refine (norm_hilbertTrace_le _).trans ((traceNorm_mul_left_le _ _).trans ?_)
  simpa only [one_mul] using mul_le_mul_of_nonneg_right
    (norm_pow_le_one_of_contraction _ hD n) ((norm_nonneg _).trans (norm_hilbertTrace_le S))


/-- Paper: Theorem 12.5.1.1, pp. 519–520. When the kernel action is a product
of two bounded factors followed by a fixed nuclear convolution, replacing both
factors changes the signed trace by at most their operator-norm errors times
that convolution's trace norm. The product approximation may retain cancellation
between the two factors. -/
theorem norm_hilbertTrace_sub_sub_le_of_kernel_product
    (J : X →L[ℂ] Y) (hJ : ‖J‖ ≤ 1) (hdense : DenseRange J)
    (T : nuclearEndomorphisms X) (S : nuclearEndomorphisms Y)
    (hIntertwine : J.comp T.val = S.val.comp J)
    (A B A' B' : X →L[ℂ] X) (V : nuclearEndomorphisms X)
    (hprod : J.ker.starProjection * T.val * J.ker.starProjection = A * B * V.val) :
    ‖hilbertTrace T - hilbertTrace S -
      hilbertTrace ⟨A' * B' * V.val, mul_mem_nuclearEndomorphisms_left (A' * B') V⟩‖ ≤
      (‖A - A'‖ * ‖B‖ + ‖A'‖ * ‖B - B'‖) * traceNorm V := by
  let P := J.ker.starProjection
  let N := leftMulNuclear P T
  rw [hilbertTrace_sub_eq_kernelProjection_of_denseRange J hJ hdense T S hIntertwine]
  have hcyclic := hilbertTrace_intertwining_products (ContinuousLinearMap.id ℂ X) N N
    (by simp) P
  simp only [ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp] at hcyclic
  have hPN : leftMulNuclear P N = N := by
    apply Subtype.ext
    change P * (P * T.val) = P * T.val
    rw [← mul_assoc, show P * P = P from J.ker.isIdempotentElem_starProjection]
  have hNP : rightMulNuclear N P = leftMulNuclear (A * B) V := Subtype.ext hprod
  rw [hPN, hNP] at hcyclic
  change ‖hilbertTrace N - hilbertTrace (leftMulNuclear (A' * B') V)‖ ≤ _
  rw [hcyclic]
  have hsub : leftMulNuclear (A * B) V - leftMulNuclear (A' * B') V =
      leftMulNuclear (A * B - A' * B') V := by
    apply Subtype.ext
    change A * B * V.val - A' * B' * V.val = (A * B - A' * B') * V.val
    rw [sub_mul]
  obtain ⟨tr, htr⟩ := hilbertTrace_linear (H := X)
  rw [← htr, ← htr, ← map_sub, hsub, htr]
  have hnorm : ‖A * B - A' * B'‖ ≤ ‖A - A'‖ * ‖B‖ + ‖A'‖ * ‖B - B'‖ := by
    rw [show A * B - A' * B' = (A - A') * B + A' * (B - B') by
      rw [sub_mul, mul_sub, sub_add_sub_cancel]]
    exact (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
  refine (norm_hilbertTrace_le _).trans ((traceNorm_mul_left_le _ _).trans ?_)
  exact mul_le_mul_of_nonneg_right hnorm ((norm_nonneg _).trans (norm_hilbertTrace_le V))

/-- Pair a bounded endomorphism with a fixed nuclear factor using the Hilbert trace. -/
private def traceLeftMulNuclear (T : nuclearEndomorphisms X) :
    (X →L[ℂ] X) →L[ℂ] ℂ := by
  let h := hilbertTrace_linear (H := X)
  let L : (X →L[ℂ] X) →ₗ[ℂ] nuclearEndomorphisms X :=
    { toFun := fun A ↦ leftMulNuclear A T
      map_add' := fun A B ↦ Subtype.ext (add_mul A B T.val)
      map_smul' := fun c A ↦ Subtype.ext (smul_mul_assoc c A T.val) }
  refine (h.choose.comp L).mkContinuous (traceNorm T) fun A ↦ ?_
  change ‖h.choose (leftMulNuclear A T)‖ ≤ traceNorm T * ‖A‖
  rw [h.choose_spec, mul_comm (traceNorm T)]
  exact (norm_hilbertTrace_le _).trans (traceNorm_mul_left_le A T)

private theorem traceLeftMulNuclear_apply (T : nuclearEndomorphisms X) (A : X →L[ℂ] X) :
    traceLeftMulNuclear T A = hilbertTrace (leftMulNuclear A T) :=
  (hilbertTrace_linear (H := X)).choose_spec _

open MeasureTheory in
/-- A fixed nuclear factor allows the Hilbert trace of the product of two
operator-valued Bochner integrals to be taken inside both integrals. The
integrals of the bounded factors use the operator norm. -/
theorem hilbertTrace_integral_mul_integral_nuclear
    {ι κ : Type*} [MeasurableSpace ι] [MeasurableSpace κ]
    {μ : Measure ι} {ν : Measure κ}
    (A : ι → X →L[ℂ] X) (B : κ → X →L[ℂ] X)
    (hA : Integrable A μ) (hB : Integrable B ν) (T : nuclearEndomorphisms X) :
    hilbertTrace ⟨(∫ i, A i ∂μ) * (∫ j, B j ∂ν) * T.val,
        mul_mem_nuclearEndomorphisms_left _ T⟩ =
      ∫ i, ∫ j, hilbertTrace ⟨A i * B j * T.val,
        mul_mem_nuclearEndomorphisms_left _ T⟩ ∂ν ∂μ := by
  simp only [← traceLeftMulNuclear_apply]
  let τ := traceLeftMulNuclear T
  let m := ContinuousLinearMap.mul ℂ (X →L[ℂ] X)
  calc
    _ = ∫ i, τ (A i * (∫ j, B j ∂ν)) ∂μ :=
      ((τ.comp (m.flip (∫ j, B j ∂ν))).integral_comp_comm hA).symm
    _ = _ := by
      refine integral_congr_ae (ae_of_all _ fun i ↦ ?_)
      exact ((τ.comp (m (A i))).integral_comp_comm hB).symm

open MeasureTheory in
/-- For a multiplicative action and two integrable weighted families, the
trace of their product against a nuclear factor depends on the product of
the two action parameters. For translations this adds the two delays. -/
theorem hilbertTrace_integral_action_product_nuclear
    {G : Type*} [Monoid G] [MeasurableSpace G] {μ ν : Measure G}
    (ρ : G →* (X →L[ℂ] X)) (C D : X →L[ℂ] X)
    (hC : ∀ y, Commute C (ρ y)) (a b : G → ℂ)
    (hA : Integrable (fun x ↦ a x • (ρ x * C)) μ)
    (hB : Integrable (fun y ↦ b y • (ρ y * D)) ν) (T : nuclearEndomorphisms X) :
    hilbertTrace ⟨(∫ x, a x • (ρ x * C) ∂μ) * (∫ y, b y • (ρ y * D) ∂ν) * T.val,
        mul_mem_nuclearEndomorphisms_left _ T⟩ =
      ∫ x, ∫ y, (a x * b y) * hilbertTrace ⟨ρ (x * y) * C * D * T.val,
        mul_mem_nuclearEndomorphisms_left _ T⟩ ∂ν ∂μ := by
  rw [hilbertTrace_integral_mul_integral_nuclear _ _ hA hB T]
  refine integral_congr_ae (ae_of_all _ fun x ↦
    integral_congr_ae (ae_of_all _ fun y ↦ ?_))
  have hprod : (ρ x * C) * (ρ y * D) = ρ (x * y) * C * D := by
    rw [← mul_assoc (ρ x * C) (ρ y) D, mul_assoc (ρ x) C (ρ y), (hC y).eq,
      ← mul_assoc (ρ x) (ρ y) C, ← map_mul]
  have hsmul : leftMulNuclear ((a x • (ρ x * C)) * (b y • (ρ y * D))) T =
      (a x * b y) • leftMulNuclear (ρ (x * y) * C * D) T := by
    apply Subtype.ext
    change (a x • (ρ x * C)) * (b y • (ρ y * D)) * T.val =
      (a x * b y) • (ρ (x * y) * C * D * T.val)
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, smul_mul_assoc, hprod]
  obtain ⟨tr, htr⟩ := hilbertTrace_linear (H := X)
  change hilbertTrace (leftMulNuclear ((a x • (ρ x * C)) * (b y • (ρ y * D))) T) =
    (a x * b y) * hilbertTrace (leftMulNuclear (ρ (x * y) * C * D) T)
  simp only [← htr, hsmul, map_smul, smul_eq_mul]

end DenseTraceJump
end RiemannMasullo
