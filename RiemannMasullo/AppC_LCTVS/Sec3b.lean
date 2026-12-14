module

public import RiemannMasullo.AppC_LCTVS.Sec3a_part2
public import Mathlib.MeasureTheory.Integral.Average
import RiemannMasullo.ForMathlib.Analysis.Normed.Lp.lpSpace
import RiemannMasullo.ForMathlib.MeasureTheory.Function.L2Space
import RiemannMasullo.ForMathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Probability.Martingale.Convergence
import Mathlib.Probability.Process.PartitionFiltration

/-!
# Integral kernels

Masullo, Appendix C, §C.3.7, pp. 918–922.
-/

@[expose] public noncomputable section

open Filter MeasureTheory TopologicalSpace
open scoped ComplexConjugate ENNReal InnerProductSpace Topology

namespace RiemannMasullo

variable {X : Type*}
  [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [IsFiniteMeasureOnCompacts μ] [Measure.InnerRegular μ]

/-- Paper: (C.3.7.1), p. 920. A square-integrable kernel defines a Hilbert-Schmidt
endomorphism of L². The kernel class has its output coordinate first. -/
def integralKernelOperator (k : Lp ℂ 2 (μ.prod μ)) :
    hilbertSchmidtOperators (Lp ℂ 2 μ) (Lp ℂ 2 μ) :=
  (hilbertSchmidtOperators_equiv_Lp_prod μ μ).choose
    (Lp.compMeasurePreserving Prod.swap (Measure.measurePreserving_swap (μ := μ) (ν := μ)) k)

/-- Paper: (C.3.7.1), p. 920. For each input, integration against the kernel in
the source variable converges absolutely and gives the output almost everywhere. -/
theorem integralKernelOperator_apply (k : Lp ℂ 2 (μ.prod μ)) (f : Lp ℂ 2 μ) :
    ∀ᵐ x ∂μ, Integrable (fun y ↦ k (x, y) * f y) μ ∧
      (integralKernelOperator μ k).val f x = ∫ y, k (x, y) * f y ∂μ := by
  let hswap := Measure.measurePreserving_swap (μ := μ) (ν := μ)
  let swapped := Lp.compMeasurePreserving Prod.swap hswap k
  have hkernel : ∀ᵐ p ∂(μ.prod μ), swapped p.swap = k p :=
    hswap.quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving k hswap)
  filter_upwards [Measure.ae_ae_of_ae_prod hkernel,
    (hilbertSchmidtOperators_equiv_Lp_prod μ μ).choose_spec.2 swapped f] with x hx happly
  have hmul : (fun y ↦ swapped (y, x) * f y) =ᵐ[μ] fun y ↦ k (x, y) * f y := by
    filter_upwards [hx] with y hy
    exact congrArg (· * f y) hy
  exact ⟨happly.1.congr hmul, happly.2.trans (integral_congr_ae hmul)⟩

/-- Paper: §C.3.7, p. 918. The product measure of the diagonal is the integral of
the masses of the singletons. -/
theorem prod_measure_diagonal_eq_lintegral :
    (μ.prod μ) (Set.diagonal X) = ∫⁻ x, μ {x} ∂μ := by
  rw [Measure.prod_apply measurableSet_diagonal]
  congr with x
  congr 1
  ext y
  change x = y ↔ y = x
  exact eq_comm

/-- Paper: §C.3.7, p. 918. The fibers of a measurable natural-number label give the
initial countable partition into finite-measure Borel sets. An enumerated open
base specifies the successive splits. -/
structure KernelAveragingPartition where
  label : X → ℕ
  measurable_label : Measurable label
  finite_fiber : ∀ i, μ (label ⁻¹' {i}) < ∞
  basis : ℕ → Set X
  isBasis : IsTopologicalBasis (Set.range basis)

/-- Paper: §C.3.7, p. 918. The space admits an initial finite-measure partition
and an enumerated open base for the averaging procedure. -/
theorem nonempty_kernelAveragingPartition : Nonempty (KernelAveragingPartition μ) := by
  let B := insert (∅ : Set X) (countableBasis X)
  have hB : B.Countable := (countable_countableBasis X).insert _
  refine ⟨⟨spanningSetsIndex μ, measurableSet_spanningSetsIndex μ, fun i ↦ ?_,
    Set.enumerateCountable hB ∅, ?_⟩⟩
  · rw [preimage_spanningSetsIndex_singleton]
    exact (measure_mono (disjointed_subset _ _)).trans_lt (measure_spanningSets_lt_top μ i)
  · rw [Set.range_enumerateCountable_of_mem hB (Set.mem_insert _ _)]
    exact (isBasis_countableBasis X).insert_empty

namespace KernelAveragingPartition

variable {μ}

/-- Paper: §C.3.7, p. 918. The cell containing `x` at stage `n` is its initial
cell split by membership in the first `n` open sets of the base. -/
def cell (P : KernelAveragingPartition μ) (n : ℕ) (x : X) : Set X :=
  (P.label ⁻¹' {P.label x}) ∩ memPartitionSet P.basis n x

private theorem measure_cell_lt_top (P : KernelAveragingPartition μ) (n : ℕ) (x : X) :
    μ (P.cell n x) < ∞ :=
  (measure_mono Set.inter_subset_left).trans_lt (P.finite_fiber (P.label x))

/-- Paper: §C.3.7, p. 918. Almost every point belongs to a cell of positive
finite measure at every stage of refinement. -/
theorem ae_measure_cell (P : KernelAveragingPartition μ) :
    ∀ᵐ x ∂μ, ∀ n, 0 < μ (P.cell n x) ∧ μ (P.cell n x) < ∞ := by
  refine ae_all_iff.2 fun n ↦ ?_
  suffices ∀ᵐ x ∂μ, 0 < μ (P.cell n x) by
    filter_upwards [this] with x hx using ⟨hx, P.measure_cell_lt_top n x⟩
  let cells := Set.image2 (fun i s ↦ P.label ⁻¹' {i} ∩ s) Set.univ (memPartition P.basis n)
  have hcount : cells.Countable :=
    Set.countable_univ.image2 (finite_memPartition P.basis n).countable _
  rw [ae_iff]
  refine measure_mono_null (t := ⋃ s ∈ {s ∈ cells | μ s = 0}, s) ?_
    ((measure_biUnion_null_iff (hcount.mono (Set.sep_subset _ _))).2 fun s hs ↦ hs.2)
  intro x hx
  refine Set.mem_iUnion.2 ⟨P.cell n x, Set.mem_iUnion.2 ⟨⟨?_, ?_⟩, ?_⟩⟩
  · exact ⟨P.label x, Set.mem_univ _, _, memPartitionSet_mem _ _ _, rfl⟩
  · exact le_antisymm (le_of_not_gt hx) bot_le
  · exact ⟨rfl, mem_memPartitionSet _ _ _⟩

/-- Paper: §C.3.7, p. 918. The one-variable average over the cell containing the point.
Deviation: On a null cell Mathlib's set average is zero. -/
def cellAverage (P : KernelAveragingPartition μ) (f : Lp ℂ 2 μ) (n : ℕ) (x : X) : ℂ :=
  ⨍ y in P.cell n x, f y ∂μ

private theorem measurableSet_basis (P : KernelAveragingPartition μ) (n : ℕ) :
    MeasurableSet (P.basis n) :=
  (P.isBasis.isOpen (Set.mem_range_self n)).measurableSet

/-- On each initial fiber, the real cell average is conditional expectation for
the filtration generated by the successive splits. -/
private theorem cellAverage_eq_condExp_on_fiber (P : KernelAveragingPartition μ)
    (i : ℕ) {g : X → ℝ} (hg : IntegrableOn g (P.label ⁻¹' {i}) μ) :
    let ν := μ.restrict (P.label ⁻¹' {i})
    ∀ᵐ x ∂ν, ∀ n, (⨍ y in P.cell n x, g y ∂μ) =
      ν[g | ProbabilityTheory.partitionFiltration P.measurableSet_basis n] x := by
  let s := P.label ⁻¹' {i}
  let ν := μ.restrict s
  let ℱ := ProbabilityTheory.partitionFiltration P.measurableSet_basis
  have hs : MeasurableSet s := P.measurable_label (measurableSet_singleton i)
  let : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr (P.finite_fiber i).ne
  filter_upwards [ae_restrict_of_ae P.ae_measure_cell, ae_restrict_mem hs] with x hμ hxs
  intro n
  let C := memPartitionSet P.basis n x
  let e := ν[g | ℱ n]
  have hc : MeasurableSet C :=
    MeasurableSpace.measurableSet_memPartitionSet P.measurableSet_basis n x
  have hν : ν.restrict C = μ.restrict (P.cell n x) := by
    have hi : P.label x = i := hxs
    rw [Measure.restrict_restrict hc, cell, hi, Set.inter_comm]
  have hmass : ν C = μ (P.cell n x) := by
    simpa only [Measure.restrict_apply_univ] using congrArg (fun m : Measure X ↦ m Set.univ) hν
  have heconst (y : X) (hy : y ∈ C) : e y = e x := by
    have he : Measurable[ℱ n] e := stronglyMeasurable_condExp.measurable
    obtain ⟨S, hS, hEq⟩ :=
      (MeasurableSpace.measurableSet_generateFrom_memPartition_iff P.basis n _).mp
        (he (measurableSet_singleton (e x)))
    have hxS : x ∈ ⋃₀ (S : Set (Set X)) := by rw [← hEq]; rfl
    obtain ⟨t, ht, hxt⟩ := Set.mem_sUnion.mp hxS
    have hyS : y ∈ ⋃₀ (S : Set (Set X)) :=
      Set.mem_sUnion.mpr ⟨t, ht, (memPartitionSet_of_mem (hS ht) hxt) ▸ hy⟩
    rw [← hEq] at hyS
    exact hyS
  have hint : (∫ y in C, e y ∂ν) = ∫ y in C, g y ∂ν :=
    setIntegral_condExp (ℱ.le n) hg
    (ProbabilityTheory.measurableSet_partitionFiltration_memPartitionSet
      P.measurableSet_basis n x)
  symm
  calc
    e x = ⨍ y in C, (fun _ ↦ e x) y ∂ν :=
      (setAverage_const (by rw [hmass]; exact (hμ n).1.ne') (measure_ne_top ν C) _).symm
    _ = ⨍ y in C, e y ∂ν :=
      (setAverage_congr_fun hc (Eventually.of_forall fun y hy ↦ heconst y hy)).symm
    _ = ⨍ y in C, g y ∂ν := by rw [setAverage_eq, setAverage_eq, hint]
    _ = ⨍ y in P.cell n x, g y ∂μ := by rw [← hν]


/-- On an initial fiber the measure is finite. The conditional expectation along
the basis filtration is constant on the corresponding membership cell. -/
private theorem ae_tendsto_setAverage_real (P : KernelAveragingPartition μ) {g : X → ℝ}
    (hg : AEStronglyMeasurable g μ) (hint : ∀ i, IntegrableOn g (P.label ⁻¹' {i}) μ) :
    ∀ᵐ x ∂μ, Tendsto (fun n ↦ ⨍ y in P.cell n x, g y ∂μ) atTop (𝓝 (g x)) := by
  let f := hg.mk g
  let ℱ := ProbabilityTheory.partitionFiltration P.measurableSet_basis
  have hsup : (⨆ n, ℱ n) = ‹MeasurableSpace X› :=
    ProbabilityTheory.iSup_partitionFiltration P.measurableSet_basis
      (P.isBasis.borel_eq_generateFrom.symm.trans BorelSpace.measurable_eq.symm)
  have hconverges (i : ℕ) :
      ∀ᵐ x ∂μ, P.label x = i →
        Tendsto (fun n ↦ ⨍ y in P.cell n x, f y ∂μ) atTop (𝓝 (f x)) := by
    let s := P.label ⁻¹' {i}
    let ν := μ.restrict s
    have hs : MeasurableSet s := P.measurable_label (measurableSet_singleton i)
    let : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr (P.finite_fiber i).ne
    have hf : Integrable f ν := (hint i).congr (ae_restrict_of_ae hg.ae_eq_mk)
    have hfmeas : StronglyMeasurable[⨆ n, ℱ n] f := by
      rw [hsup]
      exact hg.stronglyMeasurable_mk
    change ∀ᵐ x ∂μ, x ∈ s → _
    apply (ae_restrict_iff' hs).mp
    change ∀ᵐ x ∂ν, _
    filter_upwards [hf.tendsto_ae_condExp hfmeas, P.cellAverage_eq_condExp_on_fiber i hf]
      with x hx havg
    exact hx.congr fun n ↦ havg n |>.symm
  filter_upwards [hg.ae_eq_mk, ae_all_iff.2 hconverges] with x hx h
  rw [hx]
  exact (h (P.label x) rfl).congr fun n ↦
    (average_congr (ae_restrict_of_ae hg.ae_eq_mk)).symm

/-- The real convergence theorem applied to distances from a countable dense
set also gives convergence of separable Banach-space averages. -/
private theorem ae_tendsto_setAverage_of_memLp (P : KernelAveragingPartition μ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [SeparableSpace E]
    {f : X → E} (hf : MemLp f 2 μ) :
    ∀ᵐ x ∂μ, Tendsto (fun n ↦ ⨍ y in P.cell n x, f y ∂μ) atTop (𝓝 (f x)) := by
  obtain ⟨D, hD, hdense⟩ := exists_countable_dense E
  have : Countable D := hD.to_subtype
  have hdist (q : D) := ae_tendsto_setAverage_real P
    (hf.aestronglyMeasurable.sub aestronglyMeasurable_const).norm
    (fun i ↦ by
      let : IsFiniteMeasure (μ.restrict (P.label ⁻¹' {i})) :=
        isFiniteMeasure_restrict.mpr (P.finite_fiber i).ne
      exact (((hf.restrict _).integrable (by norm_num)).sub (integrable_const (q : E))).norm)
  filter_upwards [P.ae_measure_cell, ae_all_iff.2 hdist] with x hx h
  have hbound (n : ℕ) (c : E) :
      ‖(⨍ y in P.cell n x, f y ∂μ) - c‖ ≤ ⨍ y in P.cell n x, ‖f y - c‖ ∂μ := by
    let : IsFiniteMeasure (μ.restrict (P.cell n x)) := isFiniteMeasure_restrict.mpr (hx n).2.ne
    have hf' : IntegrableOn f (P.cell n x) μ := (hf.restrict _).integrable (by norm_num)
    nth_rw 1 [← setAverage_const (hx n).1.ne' (hx n).2.ne c]
    rw [← setAverage_sub hf' (integrableOn_const (hx n).2.ne)]
    simp only [setAverage_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr measureReal_nonneg)]
    exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
  refine Metric.tendsto_atTop.2 fun ε hε ↦ ?_
  obtain ⟨c, hc, hcD⟩ := (Metric.dense_iff.mp hdense) (f x) (ε / 3) (by positivity)
  have hc' : ‖f x - c‖ < ε / 3 := by simpa [Metric.mem_ball, dist_comm c (f x), dist_eq_norm] using hc
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (h ⟨c, hcD⟩) (ε / 3) (by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩
  let m : ℝ := ⨍ y in P.cell n x, ‖f y - c‖ ∂μ
  have hn' : dist m ‖f x - c‖ < ε / 3 := hN n hn
  rw [Real.dist_eq] at hn'
  have hm : m - ‖f x - c‖ < ε / 3 := (le_abs_self _).trans_lt hn'
  have htri := dist_triangle (⨍ y in P.cell n x, f y ∂μ) c (f x)
  simp only [dist_eq_norm] at htri ⊢
  rw [norm_sub_rev c (f x)] at htri
  have hb : ‖(⨍ y in P.cell n x, f y ∂μ) - c‖ ≤ m := hbound n c
  exact htri.trans_lt (by linarith)

/-- Paper: §C.3.7, p. 920. The cell averages recover each square-integrable function
almost everywhere. -/
theorem ae_tendsto_cellAverage (P : KernelAveragingPartition μ) (f : Lp ℂ 2 μ) :
    ∀ᵐ x ∂μ, Tendsto (fun n ↦ P.cellAverage f n x) atTop (𝓝 (f x)) := by
  exact ae_tendsto_setAverage_of_memLp P (Lp.memLp f)

/-- Paper: §C.3.7, p. 918. The diagonal average `Dₙ k(x)` is the average of the
kernel class over the square of the cell containing `x`.
Deviation: The average on a null cell is assigned zero. -/
def diagonalAverage (P : KernelAveragingPartition μ) (k : Lp ℂ 2 (μ.prod μ))
    (n : ℕ) (x : X) : ℂ :=
  ⨍ p in P.cell n x ×ˢ P.cell n x, k p ∂(μ.prod μ)

/-- Paper: §C.3.7, p. 919. The maximal function takes the supremum of the cell-square
averages of the pointwise kernel modulus in the extended nonnegative reals.
Deviation: As for the diagonal average, a null cell contributes zero. -/
def diagonalModulusMaximal (P : KernelAveragingPartition μ) (k : Lp ℂ 2 (μ.prod μ))
    (x : X) : ℝ≥0∞ :=
  ⨆ n : ℕ, ⨍⁻ p in P.cell n x ×ˢ P.cell n x, ‖k p‖ₑ ∂(μ.prod μ)

/-- Paper: §C.3.7, p. 919. The maximal function bounds the average of the kernel
modulus at every stage, including the initial partition. -/
theorem average_modulus_le_diagonalModulusMaximal (P : KernelAveragingPartition μ)
    (k : Lp ℂ 2 (μ.prod μ)) (n : ℕ) (x : X) :
    (⨍⁻ p in P.cell n x ×ˢ P.cell n x, ‖k p‖ₑ ∂(μ.prod μ)) ≤ P.diagonalModulusMaximal k x := by
  exact le_iSup (fun j : ℕ ↦ ⨍⁻ p in P.cell j x ×ˢ P.cell j x, ‖k p‖ₑ ∂(μ.prod μ)) n

private theorem cell_subset_basis (P : KernelAveragingPartition μ) {i n : ℕ} {x : X}
    (hx : x ∈ P.basis i) (hi : i < n) : P.cell n x ⊆ P.basis i := by
  classical
  refine Set.inter_subset_right.trans ?_
  induction n with
  | zero => omega
  | succ n ih =>
    rw [memPartitionSet_succ]
    by_cases he : i = n
    · subst i
      rw [ite_eq_left hx]
      exact Set.inter_subset_right
    · have hil : i < n := by omega
      split_ifs
      · exact Set.inter_subset_left.trans (ih hil)
      · exact Set.sdiff_subset.trans (ih hil)

/-- Paper: §C.3.7, p. 920. At a point outside the null cells where a kernel
representative is jointly continuous on the diagonal, its cell averages recover
its value there. -/
theorem tendsto_diagonalAverage_of_continuousAt (P : KernelAveragingPartition μ)
    {k : X × X → ℂ} (hk : MemLp k 2 (μ.prod μ)) {x : X}
    (hx : ∀ n, 0 < μ (P.cell n x)) (hcont : ContinuousAt k (x, x)) :
    Tendsto (fun n ↦ P.diagonalAverage (hk.toLp k) n x) atTop (𝓝 (k (x, x))) := by
  refine Metric.tendsto_atTop.2 fun ε hε ↦ ?_
  have hball : k ⁻¹' Metric.ball (k (x, x)) (ε / 2) ∈ 𝓝 (x, x) :=
    hcont (Metric.ball_mem_nhds _ (by positivity))
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.1 hball
  obtain ⟨_, ⟨i, rfl⟩, hxi, hi⟩ := P.isBasis.mem_nhds_iff.1 (inter_mem hU hV)
  refine ⟨i + 1, fun n hn ↦ ?_⟩
  let C := P.cell n x ×ˢ P.cell n x
  let ν := μ.prod μ
  have hsub := P.cell_subset_basis hxi (show i < n by omega)
  have hfinite : ν C < ∞ := by
    dsimp only [C, ν]
    rw [Measure.prod_prod]
    exact ENNReal.mul_lt_top (P.measure_cell_lt_top n x) (P.measure_cell_lt_top n x)
  have hpos : 0 < ν C := by
    dsimp only [C, ν]
    rw [Measure.prod_prod]
    exact pos_iff_ne_zero.mpr (mul_ne_zero (hx n).ne' (hx n).ne')
  have hreal : 0 < ν.real C := ENNReal.toReal_pos hpos.ne' hfinite.ne
  let : IsFiniteMeasure (ν.restrict C) := isFiniteMeasure_restrict.mpr hfinite.ne
  have hkint : IntegrableOn k C ν := (hk.restrict C).integrable (by norm_num)
  change dist (⨍ p in C, hk.toLp k p ∂ν) (k (x, x)) < ε
  rw [average_congr (ae_restrict_of_ae hk.coeFn_toLp), dist_eq_norm]
  nth_rw 1 [← setAverage_const hpos.ne' hfinite.ne (k (x, x))]
  rw [← setAverage_sub hkint (integrableOn_const hfinite.ne)]
  have hnorm : ‖∫ p in C, k p - k (x, x) ∂ν‖ ≤ (ε / 2) * ν.real C := by
    refine norm_setIntegral_le_of_norm_le_const_ae' hfinite (Eventually.of_forall fun p hp ↦ ?_)
    have hp' := hUV ⟨(hi (hsub hp.1)).1, (hi (hsub hp.2)).2⟩
    simpa only [dist_eq_norm] using (show dist (k p) (k (x, x)) < ε / 2 from hp').le
  rw [setAverage_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hreal.le)]
  calc
    _ ≤ (ν.real C)⁻¹ * ((ε / 2) * ν.real C) :=
      mul_le_mul_of_nonneg_left hnorm (inv_nonneg.mpr hreal.le)
    _ = ε / 2 := by field_simp
    _ < ε := by linarith

end KernelAveragingPartition

/-- Paper: Theorem C.3.7.1(1), p. 920. The Hilbert-Schmidt norm of the integral
operator is the L² norm of the kernel. -/
theorem schattenNorm_integralKernelOperator (k : Lp ℂ 2 (μ.prod μ)) :
    schattenNorm (integralKernelOperator μ k) = ‖k‖ := by
  unfold integralKernelOperator
  rw [(hilbertSchmidtOperators_equiv_Lp_prod μ μ).choose_spec.1]
  exact Lp.norm_compMeasurePreserving k (Measure.measurePreserving_swap (μ := μ) (ν := μ))

/-- Paper: Theorem C.3.7.1(1), p. 920. Each Hilbert-Schmidt operator on L²
has a unique kernel class in output-first coordinates. -/
theorem bijective_integralKernelOperator : Function.Bijective (integralKernelOperator μ) := by
  let hswap := Measure.measurePreserving_swap (μ := μ) (ν := μ)
  let swap := Lp.compMeasurePreserving (E := ℂ) (p := 2) Prod.swap hswap
  have hswap_inv : Function.Involutive swap := by
    intro a
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving (swap a) hswap,
      hswap.quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving a hswap)] with p h₁ h₂
    exact h₁.trans h₂
  exact (hilbertSchmidtOperators_equiv_Lp_prod μ μ).choose.bijective.comp hswap_inv.bijective

/-- The kernel correspondence is continuous in operator norm. -/
private theorem norm_integralKernelOperator_le (k : Lp ℂ 2 (μ.prod μ)) :
    ‖(integralKernelOperator μ k).val‖ ≤ ‖k‖ := by
  let A := integralKernelOperator μ k
  have hA : IsCompactOperator A.val ∧ Summable (fun n ↦ approximationNumber A.val n ^ (2 : ℝ)) :=
    A.property
  have hbound := hA.2.le_tsum 0 (fun n _ ↦ by rw [Real.rpow_two]; positivity)
  rw [approximationNumber_zero_eq_opNorm A.val hA.1, Real.rpow_two] at hbound
  rw [← schattenNorm_integralKernelOperator μ k]
  change ‖A.val‖ ≤ (∑' n, approximationNumber A.val n ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq (norm_nonneg A.val)]
  exact Real.sqrt_le_sqrt hbound

/-- The integral operator of an outer-product kernel is the corresponding rank-one map. -/
private theorem integralKernelOperator_outerProduct {K : Lp ℂ 2 (μ.prod μ)}
    {u v : Lp ℂ 2 μ} (hK : (K : X × X → ℂ) =ᵐ[μ.prod μ]
      fun p ↦ ⟪v p.2, u p.1⟫_ℂ) :
    (integralKernelOperator μ K).val = (innerSL ℂ v).smulRight u := by
  ext f : 1
  apply Lp.ext
  filter_upwards [integralKernelOperator_apply μ K f, Measure.ae_ae_of_ae_prod hK,
    Lp.coeFn_smul ⟪v, f⟫_ℂ u] with x hx hxy hsmul
  have h : (fun y ↦ K (x, y) * f y) =ᵐ[μ] fun y ↦ u x * ⟪v y, f y⟫_ℂ := by
    filter_upwards [hxy] with y hy
    rw [show K (x, y) = ⟪v y, u x⟫_ℂ from hy, RCLike.inner_apply, RCLike.inner_apply]
    ring
  change (integralKernelOperator μ K).val f x = (⟪v, f⟫_ℂ • u : Lp ℂ 2 μ) x
  rw [hx.2, integral_congr_ae h, integral_const_mul, hsmul]
  change u x * (∫ y, ⟪v y, f y⟫_ℂ ∂μ) = ⟪v, f⟫_ℂ * u x
  rw [L2.inner_def, mul_comm]

/-- Divide the summable coefficients of a nuclear presentation between its vectors and
Riesz representatives, giving two square-summable families. -/
private theorem NuclearPresentation.exists_squareSummable {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H} (r : NuclearPresentation T) :
    ∃ u v : ℕ → H, (Summable fun n ↦ ‖u n‖ ^ 2) ∧ (Summable fun n ↦ ‖v n‖ ^ 2) ∧
      ∀ f, HasSum (fun n ↦ ⟪v n, f⟫_ℂ • u n) (T f) := by
  obtain ⟨C, hC, hφ⟩ :=
    ((NormedSpace.equicontinuous_tfae r.functional).out 1 7).mp r.equicontinuous
  obtain ⟨D, hD⟩ := ((NormedSpace.isVonNBounded_iff ℂ).mp r.isBanachDisc.bounded).exists_norm_le
  let d (n : ℕ) : ℝ := Real.sqrt ‖r.coeff n‖
  let c (n : ℕ) : ℂ := r.coeff n / (d n : ℂ)
  have hd (n : ℕ) : ‖(d n : ℂ)‖ = d n := by simp [d, Real.sqrt_nonneg]
  have hdsq (n : ℕ) : d n ^ 2 = ‖r.coeff n‖ := Real.sq_sqrt (norm_nonneg _)
  have hcoeff (n : ℕ) : c n * (d n : ℂ) = r.coeff n := by
    by_cases hr : r.coeff n = 0
    · simp [c, hr]
    · exact div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr
        (Real.sqrt_pos.2 (norm_pos_iff.mpr hr)).ne')
  have hc (n : ℕ) : ‖c n‖ = d n := by
    rw [show ‖c n‖ = ‖r.coeff n‖ / d n from (norm_div _ _).trans (by rw [hd]), ← hdsq]
    by_cases hn : d n = 0
    · simp [hn]
    · rw [pow_two, mul_div_cancel_right₀ _ hn]
  let u (n : ℕ) : H := c n • (r.vector n : H)
  let v (n : ℕ) : H := (d n : ℂ) • (InnerProductSpace.toDual ℂ H).symm (r.functional n)
  have hvinner (n : ℕ) (f : H) : ⟪v n, f⟫_ℂ = (d n : ℂ) * r.functional n f := by
    rw [show v n = (d n : ℂ) • (InnerProductSpace.toDual ℂ H).symm (r.functional n) from rfl,
      inner_smul_left, InnerProductSpace.toDual_symm_apply]
    have hreal : (starRingEnd ℂ) (d n : ℂ) = (d n : ℂ) := by
      apply Complex.ext <;> simp
    rw [hreal]
  refine ⟨u, v, ?_, ?_, ?_⟩
  · apply (r.summable_coeff.mul_left (D ^ 2)).of_nonneg_of_le (fun _ ↦ sq_nonneg _)
    intro n
    rw [show ‖u n‖ = d n * ‖(r.vector n : H)‖ by rw [norm_smul, hc], mul_pow, hdsq, mul_comm]
    gcongr
    exact hD _ (r.vector_mem n)
  · apply (r.summable_coeff.mul_left (C ^ 2)).of_nonneg_of_le (fun _ ↦ sq_nonneg _)
    intro n
    rw [show ‖v n‖ = d n * ‖r.functional n‖ by
      rw [norm_smul, hd, LinearIsometryEquiv.norm_map], mul_pow, hdsq, mul_comm]
    gcongr
    exact hφ n
  · intro f
    refine (r.hasSum f).congr_fun fun n ↦ ?_
    rw [hvinner, show u n = c n • (r.vector n : H) from rfl, smul_smul,
      mul_right_comm, mul_comm (↑(d n) : ℂ) (c n), hcoeff]

/-- The trace of a square-summable rank-one expansion is the sum of the pairings
of its vectors. Absolute convergence permits exchanging the two sums. -/
private theorem hilbertTrace_eq_tsum_inner_of_rankOne_series {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (T : nuclearEndomorphisms H)
    {u v : ℕ → H} (hu : Summable fun n ↦ ‖u n‖ ^ 2) (hv : Summable fun n ↦ ‖v n‖ ^ 2)
    (hT : ∀ f, HasSum (fun n ↦ ⟪v n, f⟫_ℂ • u n) (T.val f)) :
    hilbertTrace T = ∑' n, ⟪v n, u n⟫_ℂ := by
  let b := (exists_hilbertBasis (𝕜 := ℂ) (E := H)).choose_spec.choose
  let d (n : ℕ) i := ⟪v n, b i⟫_ℂ * ⟪b i, u n⟫_ℂ
  have hrow (n : ℕ) : HasSum (d n) ⟪v n, u n⟫_ℂ := by
    have h := (innerSL ℂ (v n)).hasSum (b.hasSum_repr (u n))
    simp only [map_smul, smul_eq_mul, b.repr_apply_apply, innerSL_apply_apply] at h
    exact h.congr_fun fun i ↦ mul_comm _ _
  have hcol (i : _) : HasSum (fun n ↦ d n i) ⟪b i, T.val (b i)⟫_ℂ := by
    simpa only [d, innerSL_apply_apply, inner_smul_right] using (innerSL ℂ (b i)).hasSum (hT (b i))
  have hholder : (2 : ℝ≥0∞).toReal.HolderConjugate (2 : ℝ≥0∞).toReal := by
    rw [ENNReal.toReal_ofNat, Real.holderConjugate_iff]
    norm_num
  have hnorm (n : ℕ) : (Summable fun i ↦ ‖d n i‖) ∧ ∑' i, ‖d n i‖ ≤ ‖v n‖ * ‖u n‖ := by
    simpa only [d, norm_mul, norm_inner_symm (v n), ← b.repr_apply_apply,
      LinearIsometryEquiv.norm_map] using lp.tsum_mul_le_mul_norm hholder (b.repr (v n)) (b.repr (u n))
  have habs : Summable fun p : ℕ × _ ↦ ‖d p.1 p.2‖ := by
    apply (summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).2
    refine ⟨fun n ↦ (hnorm n).1, ((hu.add hv).div_const 2).of_nonneg_of_le
      (fun n ↦ tsum_nonneg fun i ↦ norm_nonneg (d n i)) fun n ↦ (hnorm n).2.trans ?_⟩
    exact (le_div_iff₀ (by norm_num)).2 (by
      linarith only [two_mul_le_add_sq ‖v n‖ ‖u n‖])
  change (∑' i, ⟪b i, T.val (b i)⟫_ℂ) = _
  calc
    _ = ∑' i, ∑' n, d n i := tsum_congr fun i ↦ (hcol i).tsum_eq.symm
    _ = ∑' n, ∑' i, d n i := habs.of_norm.tsum_comm
    _ = _ := tsum_congr fun n ↦ (hrow n).tsum_eq

/-- A square-summable rank-one expansion represents the original kernel almost everywhere
by pairing the two families of coordinates in ℓ². -/
private theorem ae_eq_inner_of_rankOne_series {K : Lp ℂ 2 (μ.prod μ)}
    {u v : ℕ → Lp ℂ 2 μ} (hu : Summable fun n ↦ ‖u n‖ ^ 2)
    (hv : Summable fun n ↦ ‖v n‖ ^ 2)
    (hT : ∀ f, HasSum (fun n ↦ ⟪v n, f⟫_ℂ • u n) ((integralKernelOperator μ K).val f))
    {a b : X → lp (fun _ : ℕ ↦ ℂ) 2} (ha : ∀ᵐ x ∂μ, ∀ n, a x n = u n x)
    (hb : ∀ᵐ x ∂μ, ∀ n, b x n = v n x) :
    (K : X × X → ℂ) =ᵐ[μ.prod μ] fun p ↦ ⟪b p.2, a p.1⟫_ℂ := by
  let swap : Lp ℂ 2 (μ.prod μ) →ₗᵢ[ℂ] Lp ℂ 2 (μ.prod μ) :=
    Lp.compMeasurePreservingₗᵢ ℂ Prod.swap Measure.measurePreserving_swap
  let e := (hilbertSchmidtOperators_equiv_Lp_prod μ μ).choose
  let L := (hilbertSchmidtOperators (Lp ℂ 2 μ) (Lp ℂ 2 μ)).subtype.comp
    (e.toLinearMap.comp swap.toLinearMap)
  let A := L.mkContinuous 1 (by
    intro k
    change ‖(integralKernelOperator μ k).val‖ ≤ 1 * ‖k‖
    rw [one_mul]
    exact norm_integralKernelOperator_le μ k)
  have hinj : Function.Injective A :=
    Subtype.val_injective.comp (e.injective.comp swap.injective)
  choose Kn hKn hnorm using fun n ↦ L2.exists_outerProduct (u n) (v n)
  have hsum : Summable fun n ↦ ‖Kn n‖ := by
    apply ((hu.add hv).div_const 2).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    intro n
    rw [hnorm]
    exact (le_div_iff₀ (by norm_num)).2 (by
      linarith only [two_mul_le_add_sq ‖u n‖ ‖v n‖])
  have hKnT : ∀ f, A (∑' n, Kn n) f = A K f := by
    intro f
    have hs := (ContinuousLinearMap.apply ℂ _ f).hasSum
      (A.hasSum hsum.of_norm.hasSum)
    have hterm (n : ℕ) : A (Kn n) f = ⟪v n, f⟫_ℂ • u n :=
      DFunLike.congr_fun (integralKernelOperator_outerProduct μ (hKn n)) f
    exact (hs.congr_fun fun n ↦ (hterm n).symm).unique (hT f)
  have heq : (∑' n, Kn n) = K := hinj (ContinuousLinearMap.ext hKnT)
  have hsumAE := Lp.hasSum_coeFn_tsum (tsum_eNorm_ne_top_iff_summable_norm.mpr hsum)
  rw [heq] at hsumAE
  filter_upwards [hsumAE, ae_all_iff.2 hKn, Measure.quasiMeasurePreserving_fst.ae ha,
    Measure.quasiMeasurePreserving_snd.ae hb] with p hp hterms hpa hpb
  refine hp.unique ((lp.hasSum_inner (b p.2) (a p.1)).congr_fun fun n ↦ ?_)
  rw [hterms n, hpa n, hpb n]

/-- Paper: Theorem C.3.7.1(2)(a), p. 920. If a representative of a nuclear
operator's kernel is jointly continuous at almost every diagonal point, its
diagonal is integrable and its diagonal integral is the trace. -/
theorem hilbertTrace_integralKernelOperator_of_ae_continuous {k : X × X → ℂ}
    (hk : MemLp k 2 (μ.prod μ))
    (hT : IsNuclearOperator (integralKernelOperator μ (hk.toLp k)).val)
    (hcont : ∀ᵐ x ∂μ, ContinuousAt k (x, x)) :
    Integrable (fun x ↦ k (x, x)) μ ∧
      hilbertTrace ⟨(integralKernelOperator μ (hk.toLp k)).val, hT⟩ =
        ∫ x, k (x, x) ∂μ := by
  let T := (integralKernelOperator μ (hk.toLp k)).val
  obtain ⟨r⟩ := (isNuclearOperator_iff_nonempty_presentation T).mp hT
  obtain ⟨u, v, hu, hv, hseries⟩ := r.exists_squareSummable
  obtain ⟨a, ha, ha'⟩ := L2.exists_memLp_coordinates u hu
  obtain ⟨b, hb, hb'⟩ := L2.exists_memLp_coordinates v hv
  let : SeparableSpace (lp (fun _ : ℕ ↦ ℂ) 2) := lp.separableSpace (by simp)
  let : MeasurableSpace (lp (fun _ : ℕ ↦ ℂ) 2) := borel _
  have : BorelSpace (lp (fun _ : ℕ ↦ ℂ) 2) := ⟨rfl⟩
  have hkernel := hk.coeFn_toLp.symm.trans (ae_eq_inner_of_rankOne_series μ hu hv hseries ha' hb')
  have hdiag := ae_diagonal_eq_of_ae_eq_comp_prod ha.aestronglyMeasurable.aemeasurable
    hb.aestronglyMeasurable.aemeasurable (continuous_snd.inner continuous_fst) hkernel hcont
  have hinner : Integrable (fun x ↦ ⟪b x, a x⟫_ℂ) μ := by
    apply (L2.integrable_inner (𝕜 := ℂ) (hb.toLp b) (ha.toLp a)).congr
    filter_upwards [ha.coeFn_toLp, hb.coeFn_toLp] with x hx hy
    rw [hx, hy]
  refine ⟨hinner.congr hdiag.symm, ?_⟩
  rw [integral_congr_ae hdiag, hilbertTrace_eq_tsum_inner_of_rankOne_series _ hu hv hseries]
  have hInt (n : ℕ) : Integrable (fun x ↦ ⟪v n x, u n x⟫_ℂ) μ := L2.integrable_inner _ _
  have hNormSum : Summable fun n ↦ ∫ x, ‖⟪v n x, u n x⟫_ℂ‖ ∂μ := by
    have hbound : Summable fun n ↦ (‖u n‖ ^ 2 + ‖v n‖ ^ 2) / 2 := (hu.add hv).div_const 2
    apply hbound.of_nonneg_of_le (fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _)
    intro n
    rw [← L2.integral_sq_norm (𝕜 := ℂ) (u n), ← L2.integral_sq_norm (𝕜 := ℂ) (v n),
      ← integral_add ((Lp.memLp (u n)).integrable_norm_pow (by decide : 2 ≠ 0))
        ((Lp.memLp (v n)).integrable_norm_pow (by decide : 2 ≠ 0)),
      ← integral_div]
    apply integral_mono (hInt n).norm
      ((((Lp.memLp (u n)).integrable_norm_pow (by decide : 2 ≠ 0)).add
        ((Lp.memLp (v n)).integrable_norm_pow (by decide : 2 ≠ 0))).div_const _)
    intro x
    apply (norm_inner_le_norm _ _).trans
    change ‖v n x‖ * ‖u n x‖ ≤ (‖u n x‖ ^ 2 + ‖v n x‖ ^ 2) / 2
    nlinarith [sq_nonneg (‖u n x‖ - ‖v n x‖)]
  have hsum := hasSum_integral_of_summable_integral_norm hInt hNormSum
  have hsumDiag : (fun x ↦ ∑' n, ⟪v n x, u n x⟫_ℂ) =ᵐ[μ] fun x ↦ ⟪b x, a x⟫_ℂ := by
    filter_upwards [ha', hb'] with x hx hy
    simpa only [hx, hy] using (lp.hasSum_inner (b x) (a x)).tsum_eq
  rw [integral_congr_ae hsumDiag] at hsum
  simpa only [L2.inner_def] using hsum.tsum_eq

/-- Averaging a kernel given by a Hilbert-space pairing separates into the
two Hilbert-space averages. -/
private theorem diagonalAverage_eq_inner_setAverage {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {a b : X → E}
    (ha : MemLp a 2 μ) (hb : MemLp b 2 μ) {k : Lp ℂ 2 (μ.prod μ)}
    (hk : (k : X × X → ℂ) =ᵐ[μ.prod μ] fun p ↦ ⟪b p.2, a p.1⟫_ℂ)
    (P : KernelAveragingPartition μ) (n : ℕ) (x : X) :
    P.diagonalAverage k n x =
      ⟪(⨍ y in P.cell n x, b y ∂μ), (⨍ y in P.cell n x, a y ∂μ)⟫_ℂ := by
  let C := P.cell n x
  have hC := P.measure_cell_lt_top n x
  let : IsFiniteMeasure (μ.restrict C) := isFiniteMeasure_restrict.mpr hC.ne
  have haC : IntegrableOn a C μ := (ha.restrict C).integrable (by norm_num)
  have hbC : IntegrableOn b C μ := (hb.restrict C).integrable (by norm_num)
  have hCC : (μ.prod μ) (C ×ˢ C) < ∞ := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_lt_top hC hC
  let : IsFiniteMeasure ((μ.prod μ).restrict (C ×ˢ C)) :=
    isFiniteMeasure_restrict.mpr hCC.ne
  have hpair : IntegrableOn (fun p : X × X ↦ ⟪b p.2, a p.1⟫_ℂ) (C ×ˢ C) (μ.prod μ) :=
    (((memLp_congr_ae hk).1 (Lp.memLp k)).restrict (C ×ˢ C)).integrable (by norm_num)
  have hinner (r : X) :
      (∫ y in C, ⟪b y, a r⟫_ℂ ∂μ) = ⟪(∫ y in C, b y ∂μ), a r⟫_ℂ := by
    calc
      _ = ∫ y in C, conj ⟪a r, b y⟫_ℂ ∂μ := integral_congr_ae
        (Eventually.of_forall fun y ↦ (inner_conj_symm (b y) (a r)).symm)
      _ = _ := by rw [integral_conj, integral_inner hbC, inner_conj_symm]
  change (⨍ p in C ×ˢ C, k p ∂(μ.prod μ)) = _
  rw [average_congr (ae_restrict_of_ae hk)]
  change (⨍ p in C ×ˢ C, ⟪b p.2, a p.1⟫_ℂ ∂(μ.prod μ)) =
    ⟪(⨍ y in C, b y ∂μ), (⨍ y in C, a y ∂μ)⟫_ℂ
  simp only [setAverage_eq, setIntegral_prod _ hpair, hinner, integral_inner haC,
    measureReal_prod_prod, mul_inv]
  let r := (μ.real C)⁻¹
  let A := ∫ y in C, a y ∂μ
  let B := ∫ y in C, b y ∂μ
  change (r * r) • ⟪B, A⟫_ℂ = ⟪(r : ℂ) • B, (r : ℂ) • A⟫_ℂ
  rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, Algebra.smul_def]
  change ((r * r : ℝ) : ℂ) * _ = _
  rw [Complex.ofReal_mul, mul_assoc]

/-- The two singular-vector families, weighted by the square roots of their
singular values, give square-integrable coordinate vectors. -/
private theorem singularExpansion_exists_weighted_families {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {T : E →L[ℂ] E} (s : SingularExpansion T) :
    ∃ u v : ℕ → E,
      (∀ n, ‖u n‖ ^ 2 = (s.coeff n : ℝ) ∧ ‖v n‖ ^ 2 = (s.coeff n : ℝ)) ∧
      (∀ n : {n // s.coeff n ≠ 0},
        u n = (Real.sqrt (s.coeff n : ℝ) : ℂ) • s.target n ∧
        v n = (Real.sqrt (s.coeff n : ℝ) : ℂ) • s.source n) ∧
      ∀ f, HasSum (fun n ↦ ⟪v n, f⟫_ℂ • u n) (T f) := by
  classical
  let w (n : ℕ) : ℂ := (Real.sqrt (s.coeff n : ℝ) : ℂ)
  let u (n : ℕ) := if hn : s.coeff n ≠ 0 then w n • s.target ⟨n, hn⟩ else 0
  let v (n : ℕ) := if hn : s.coeff n ≠ 0 then w n • s.source ⟨n, hn⟩ else 0
  have hw (n : ℕ) : conj (w n) * w n = ((s.coeff n : ℝ) : ℂ) := by
    dsimp only [w]
    rw [Complex.conj_ofReal, ← Complex.ofReal_mul, ← sq, Real.sq_sqrt (NNReal.coe_nonneg _)]
  refine ⟨u, v, fun n ↦ ?_, fun j ↦ ?_, fun f ↦ ?_⟩
  · by_cases hn : s.coeff n = 0
    · simp [u, v, hn]
    · simp [u, v, w, hn, norm_smul, abs_of_nonneg (Real.sqrt_nonneg _),
        s.orthonormal_target.norm_eq_one, s.orthonormal_source.norm_eq_one,
        Real.sq_sqrt (NNReal.coe_nonneg _)]
  · simp [u, v, j.property, w]
  · refine (hasSum_subtype_iff_of_support_subset (s := {n | s.coeff n ≠ 0}) ?_).mp ?_
    · intro n hn
      by_contra h
      exact hn (by simp [u, show s.coeff n = 0 by simpa using h])
    · refine (s.hasSum_apply f).congr_fun fun j ↦ ?_
      simp only [Function.comp_apply, u, v, dite_eq_left j.property, inner_smul_left, smul_smul]
      rw [mul_right_comm, hw]

/-- A single singular expansion determines both the pointwise series and the
common limit for all generating partitions. -/
private theorem exists_integralKernel_diagonal_of_singularExpansion
    (k : Lp ℂ 2 (μ.prod μ)) (hT : IsNuclearOperator (integralKernelOperator μ k).val)
    (s : SingularExpansion (integralKernelOperator μ k).val) :
    ∃ d : Lp ℂ 1 μ,
      (∀ P : KernelAveragingPartition μ, ∀ᵐ x ∂μ,
        Tendsto (fun n ↦ P.diagonalAverage k n x) atTop (𝓝 (d x))) ∧
      (∫ x, ‖d x‖ ∂μ) ≤ traceNorm ⟨(integralKernelOperator μ k).val, hT⟩ ∧
      hilbertTrace ⟨(integralKernelOperator μ k).val, hT⟩ = ∫ x, d x ∂μ ∧
      (∀ᵐ x ∂μ, HasSum (fun j : {j // s.coeff j ≠ 0} ↦
        (s.coeff j : ℂ) * s.target j x * conj (s.source j x)) (d x)) := by
  classical
  let T : nuclearEndomorphisms (Lp ℂ 2 μ) := ⟨(integralKernelOperator μ k).val, hT⟩
  let c (n : ℕ) : ℝ := s.coeff n
  have hclass := (mem_traceClassOperators_iff_isNuclearOperator T.val).2 hT
  have hc : Summable c := by
    have hs : Summable (fun n ↦ approximationNumber T.val n ^ (1 : ℝ)) := hclass.2
    simp only [Real.rpow_one] at hs
    exact hs.congr fun n ↦ (s.coeff_eq_approximationNumber n).symm
  have hcost : (∑' n, c n) = traceNorm T := by
    rw [← schattenNorm_one_eq_traceNorm T]
    change (∑' n, c n) = (∑' n, approximationNumber T.val n ^ (1 : ℝ)) ^ (1 / (1 : ℝ))
    simp only [div_one, Real.rpow_one]
    exact tsum_congr s.coeff_eq_approximationNumber
  obtain ⟨u, v, huv, hweighted, hseries⟩ := singularExpansion_exists_weighted_families s
  have hu : Summable (fun n ↦ ‖u n‖ ^ 2) := hc.congr fun n ↦ (huv n).1.symm
  have hv : Summable (fun n ↦ ‖v n‖ ^ 2) := hc.congr fun n ↦ (huv n).2.symm
  obtain ⟨a, ha, ha'⟩ := L2.exists_memLp_coordinates u hu
  obtain ⟨b, hb, hb'⟩ := L2.exists_memLp_coordinates v hv
  let : SeparableSpace (lp (fun _ : ℕ ↦ ℂ) 2) := lp.separableSpace (by simp)
  have hk := ae_eq_inner_of_rankOne_series μ hu hv hseries ha' hb'
  let F (j : ℕ) (x : X) := ⟪v j x, u j x⟫_ℂ
  have hF (j : ℕ) : Integrable (F j) μ := L2.integrable_inner _ _
  let G (j : ℕ) : Lp ℂ 1 μ := ((memLp_one_iff_integrable).2 (hF j)).toLp (F j)
  have hG (j : ℕ) : (G j : X → ℂ) =ᵐ[μ] F j :=
    ((memLp_one_iff_integrable).2 (hF j)).coeFn_toLp
  have hle (j : ℕ) : (∫ x, ‖F j x‖ ∂μ) ≤ c j := by
    have hs := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
      (by simpa using Lp.memLp (u j)) (by simpa using Lp.memLp (v j))
    simp only [← Real.sqrt_eq_rpow, Real.rpow_two, L2.integral_sq_norm (𝕜 := ℂ),
      Real.sqrt_sq (norm_nonneg _)] at hs
    simp only [F, RCLike.inner_apply, norm_mul, Complex.norm_conj]
    exact hs.trans (by nlinarith [sq_nonneg (‖u j‖ - ‖v j‖), (huv j).1, (huv j).2])
  have hnorm (j : ℕ) : ‖G j‖ ≤ c j := by
    rw [L1.norm_eq_integral_norm]
    exact (integral_congr_ae ((hG j).fun_comp norm)).trans_le (hle j)
  have hsum : Summable fun j ↦ ‖G j‖ := hc.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hnorm
  let d : Lp ℂ 1 μ := ∑' j, G j
  have hd : ∀ᵐ x ∂μ, HasSum (fun j ↦ F j x) (d x) := by
    filter_upwards [Lp.hasSum_coeFn_tsum (tsum_eNorm_ne_top_iff_summable_norm.mpr hsum),
      ae_all_iff.2 hG] with x hx hxeq
    exact hx.congr_fun fun j ↦ (hxeq j).symm
  have hdiag : ∀ᵐ x ∂μ, ⟪b x, a x⟫_ℂ = d x := by
    filter_upwards [ha', hb', hd] with x hax hbx hx
    exact ((lp.hasSum_inner (b x) (a x)).congr_fun fun j ↦ by rw [hax j, hbx j]).unique hx
  refine ⟨d, fun P ↦ ?_, ?_, ?_, ?_⟩
  · filter_upwards [P.ae_tendsto_setAverage_of_memLp ha, P.ae_tendsto_setAverage_of_memLp hb,
      hdiag] with x hax hbx hx
    rw [← hx]
    exact (hbx.inner hax).congr fun n ↦ (diagonalAverage_eq_inner_setAverage μ ha hb hk P n x).symm
  · rw [← L1.norm_eq_integral_norm, ← hcost]
    exact (norm_tsum_le_tsum_norm hsum).trans (hsum.tsum_le_tsum hnorm hc)
  · rw [hilbertTrace_eq_tsum_inner_of_rankOne_series T hu hv hseries]
    have hs := hasSum_integral_of_summable_integral_norm hF
      (hc.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hle)
    exact (by simpa only [F, L2.inner_def] using hs.tsum_eq :
      (∑' j, ⟪v j, u j⟫_ℂ) = ∫ x, ∑' j, F j x ∂μ).trans
        (integral_congr_ae (hd.mono fun _ hx ↦ hx.tsum_eq))
  · have hcoe (j : {j // s.coeff j ≠ 0}) :
        ∀ᵐ x ∂μ, F j x = (s.coeff j : ℂ) * s.target j x * conj (s.source j x) := by
      let z : ℂ := Real.sqrt (s.coeff j : ℝ)
      have huj : (u j : X → ℂ) =ᵐ[μ] z • (s.target j : X → ℂ) := by
        rw [(hweighted j).1]
        exact Lp.coeFn_smul z (s.target j)
      have hvj : (v j : X → ℂ) =ᵐ[μ] z • (s.source j : X → ℂ) := by
        rw [(hweighted j).2]
        exact Lp.coeFn_smul z (s.source j)
      filter_upwards [huj, hvj] with x hx hy
      simp only [F, RCLike.inner_apply, hx, hy, Pi.smul_apply, smul_eq_mul, map_mul,
        z, Complex.conj_ofReal]
      rw [show (s.coeff j : ℂ) = (Real.sqrt (s.coeff j : ℝ) : ℂ) *
          (Real.sqrt (s.coeff j : ℝ) : ℂ) by
        rw [← Complex.ofReal_mul, ← sq, Real.sq_sqrt (NNReal.coe_nonneg _)]]
      ring
    have hzero (j : ℕ) : ∀ᵐ x ∂μ, s.coeff j = 0 → F j x = 0 := by
      by_cases hj : s.coeff j = 0
      · have huz : u j = 0 := by
          have hnorm := (huv j).1
          rw [hj, NNReal.coe_zero, pow_eq_zero_iff (by decide : 2 ≠ 0), norm_eq_zero] at hnorm
          exact hnorm
        filter_upwards [(Lp.coeFn_zero (E := ℂ) (p := 2) (μ := μ))] with x hx _
        simp only [F, huz, hx, Pi.zero_apply, inner_zero_right]
      · exact Eventually.of_forall fun _ h ↦ (hj h).elim
    filter_upwards [hd, ae_all_iff.2 hcoe, ae_all_iff.2 hzero] with x hx hxeq hzero
    have hsupp : Function.support (fun j ↦ F j x) ⊆ {j | s.coeff j ≠ 0} :=
      fun j hj hz ↦ hj (hzero j hz)
    exact ((hasSum_subtype_iff_of_support_subset hsupp).mpr hx).congr_fun fun j ↦ (hxeq j).symm

/-- Paper: Theorem C.3.7.1(2)(b), p. 920. The cell-square averages of a nuclear
operator's kernel converge almost everywhere to a common L¹ diagonal for every
choice of generating partition. Its absolute integral is bounded by the trace norm,
and its integral is the trace. -/
theorem exists_integralKernel_smoothening (k : Lp ℂ 2 (μ.prod μ))
    (hT : IsNuclearOperator (integralKernelOperator μ k).val) :
    ∃ d : Lp ℂ 1 μ,
      (∀ P : KernelAveragingPartition μ, ∀ᵐ x ∂μ,
        Tendsto (fun n ↦ P.diagonalAverage k n x) atTop (𝓝 (d x))) ∧
      (∫ x, ‖d x‖ ∂μ) ≤ traceNorm ⟨(integralKernelOperator μ k).val, hT⟩ ∧
      hilbertTrace ⟨(integralKernelOperator μ k).val, hT⟩ = ∫ x, d x ∂μ := by
  obtain ⟨s⟩ := (isCompactOperator_iff_nonempty_singularExpansion _).mp
    (integralKernelOperator μ k).property.1
  obtain ⟨d, hlimit, hbound, htrace, -⟩ :=
    exists_integralKernel_diagonal_of_singularExpansion μ k hT s
  exact ⟨d, hlimit, hbound, htrace⟩

/-- Paper: §C.3.7, p. 920. The diagonal limit is the sum of the singular-value
expansion evaluated on the diagonal, for each singular expansion of the operator. -/
theorem ae_hasSum_diagonalLimit (P : KernelAveragingPartition μ) (k : Lp ℂ 2 (μ.prod μ))
    (hT : IsNuclearOperator (integralKernelOperator μ k).val)
    (s : SingularExpansion (integralKernelOperator μ k).val) (d : Lp ℂ 1 μ)
    (hd : ∀ᵐ x ∂μ, Tendsto (fun n ↦ P.diagonalAverage k n x) atTop (𝓝 (d x))) :
    ∀ᵐ x ∂μ, HasSum (fun j : {j // s.coeff j ≠ 0} ↦
      (s.coeff j : ℂ) * s.target j x * conj (s.source j x)) (d x) := by
  obtain ⟨e, hlimit, -, -, hseries⟩ :=
    exists_integralKernel_diagonal_of_singularExpansion μ k hT s
  filter_upwards [hlimit P, hd, hseries] with x he hx hs
  rwa [← tendsto_nhds_unique he hx]

/-- Testing the kernel operator against the indicator of a finite-measure set
integrates its kernel on the square of that set. -/
private theorem setIntegral_kernel_eq_inner_indicator (k : Lp ℂ 2 (μ.prod μ))
    {C : Set X} (hC : MeasurableSet C) (hfin : μ C < ∞) :
    let f := indicatorConstLp 2 hC hfin.ne (1 : ℂ)
    (∫ p in C ×ˢ C, k p ∂(μ.prod μ)) = ⟪f, (integralKernelOperator μ k).val f⟫_ℂ := by
  intro f
  have hfin' : (μ.prod μ) (C ×ˢ C) < ∞ := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_lt_top hfin hfin
  rw [L2.inner_indicatorConstLp_one, setIntegral_prod _ (integrableOn_Lp_of_measure_ne_top
    k (by norm_num) hfin'.ne)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (integralKernelOperator_apply μ k f)] with x hx
  rw [hx.2, ← integral_indicator hC]
  apply integral_congr_ae
  filter_upwards [indicatorConstLp_coeFn (p := 2) (μ := μ) (hs := hC)
    (hμs := hfin.ne) (c := (1 : ℂ))] with y hy
  change C.indicator (fun y ↦ k (x, y)) y = k (x, y) * f y
  rw [show f y = C.indicator (fun _ ↦ (1 : ℂ)) y from hy]
  by_cases hyC : y ∈ C <;> simp [hyC]

private theorem sqrt_adjoint_mul_eq_of_isPositive {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H} (hT : T.IsPositive) :
    CFC.sqrt (T.adjoint * T) = T := by
  rw [hT.isSelfAdjoint.adjoint_eq]
  exact CFC.sqrt_mul_self T (ContinuousLinearMap.nonneg_iff_isPositive.mpr hT)

private theorem exists_selfAdjoint_squareRoot_of_isPositive {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H} (hT : T.IsPositive) :
    ∃ S : H →L[ℂ] H, S.adjoint = S ∧ S * S = T := by
  let S := CFC.sqrt T
  have hS : 0 ≤ S := CFC.sqrt_nonneg _
  exact ⟨S, (ContinuousLinearMap.nonneg_iff_isPositive.mp hS).isSelfAdjoint.adjoint_eq,
    CFC.sqrt_mul_sqrt_self _ (ContinuousLinearMap.nonneg_iff_isPositive.mpr hT)⟩

/-- Bessel's inequality applied to the square root of a positive operator
bounds the average of any finite collection of its diagonal contributions. -/
private theorem sum_sq_cellAverage_le_diagonalAverage (P : KernelAveragingPartition μ)
    (k : Lp ℂ 2 (μ.prod μ)) {S : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}
    (hadj : S.adjoint = S) (hsq : S * S = (integralKernelOperator μ k).val)
    {ι : Type*} {v : ι → Lp ℂ 2 μ} (hv : Orthonormal ℂ v) (J : Finset ι) (n : ℕ) (x : X) :
    ∑ i ∈ J, ‖P.cellAverage (S (v i)) n x‖ ^ 2 ≤ (P.diagonalAverage k n x).re := by
  let C := P.cell n x
  have hC : MeasurableSet C :=
    (P.measurable_label (measurableSet_singleton _)).inter
      (MeasurableSpace.measurableSet_memPartitionSet P.measurableSet_basis n x)
  have hfin := P.measure_cell_lt_top n x
  let e := indicatorConstLp 2 hC hfin.ne (1 : ℂ)
  let r := (μ.real C)⁻¹
  let f := (r : ℂ) • e
  let T := (integralKernelOperator μ k).val
  have hdiag : P.diagonalAverage k n x = ⟪f, T f⟫_ℂ := by
    change (⨍ p in C ×ˢ C, k p ∂(μ.prod μ)) = _
    rw [setAverage_eq, measureReal_prod_prod, mul_inv, setIntegral_kernel_eq_inner_indicator μ k hC hfin]
    change (r * r) • ⟪e, T e⟫_ℂ = ⟪(r : ℂ) • e, T ((r : ℂ) • e)⟫_ℂ
    rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, Algebra.smul_def]
    change ((r * r : ℝ) : ℂ) * _ = _
    rw [Complex.ofReal_mul, mul_assoc]
  have hcell (g : Lp ℂ 2 μ) : ⟪f, g⟫_ℂ = P.cellAverage g n x := by
    change ⟪(r : ℂ) • e, g⟫_ℂ = ⨍ y in C, g y ∂μ
    rw [inner_smul_left, Complex.conj_ofReal, L2.inner_indicatorConstLp_one,
      setAverage_eq, Algebra.smul_def]
    rfl
  have hnorm : ‖S f‖ ^ 2 = (P.diagonalAverage k n x).re := by
    rw [S.apply_norm_sq_eq_inner_adjoint_right, ← ContinuousLinearMap.mul_def, hadj, hsq, hdiag]
    rfl
  calc
    _ = ∑ i ∈ J, ‖⟪v i, S f⟫_ℂ‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← S.adjoint_inner_left, hadj, norm_inner_symm (S (v i)) f, hcell]
    _ ≤ ‖S f‖ ^ 2 := hv.sum_inner_products_le (S f)
    _ = _ := hnorm

/-- Paper: §C.3.7, p. 919. A positive Hilbert–Schmidt operator is nuclear
exactly when its cell-square averages have an integrable diagonal limit. -/
theorem isNuclearOperator_iff_exists_diagonalLimit_of_isPositive
    (P : KernelAveragingPartition μ) (k : Lp ℂ 2 (μ.prod μ))
    (hpos : (integralKernelOperator μ k).val.IsPositive) :
    IsNuclearOperator (integralKernelOperator μ k).val ↔
      ∃ d : Lp ℂ 1 μ, ∀ᵐ x ∂μ,
        Tendsto (fun n ↦ P.diagonalAverage k n x) atTop (𝓝 (d x)) := by
  constructor
  · intro hT
    obtain ⟨d, h, -, -⟩ := exists_integralKernel_smoothening μ k hT
    exact ⟨d, h P⟩
  · rintro ⟨d, hd⟩
    let T := (integralKernelOperator μ k).val
    have hposT : T.IsPositive := hpos
    obtain ⟨S, hadj, hsq⟩ := exists_selfAdjoint_squareRoot_of_isPositive hposT
    obtain ⟨ι, b, -⟩ := exists_hilbertBasis (𝕜 := ℂ) (E := Lp ℂ 2 μ)
    apply (isNuclearOperator_iff_summable_traceNorm_diagonal b T).2
    rw [sqrt_adjoint_mul_eq_of_isPositive hposT]
    have hdiag (i : ι) : (⟪b i, T (b i)⟫_ℂ).re = ‖S (b i)‖ ^ 2 := by
      rw [S.apply_norm_sq_eq_inner_adjoint_right, ← ContinuousLinearMap.mul_def, hadj, hsq]
      rfl
    simp only [hdiag]
    refine summable_of_sum_le (c := ∫ x, (d x).re ∂μ) (fun _ ↦ sq_nonneg _) fun J ↦ ?_
    have hlimit : ∀ᵐ x ∂μ, ∀ i : J,
        Tendsto (fun n ↦ P.cellAverage (S (b i)) n x) atTop (𝓝 (S (b i) x)) :=
      ae_all_iff.2 fun i ↦ P.ae_tendsto_cellAverage (S (b i))
    have hle : ∀ᵐ x ∂μ, ∑ i ∈ J, ‖S (b i) x‖ ^ 2 ≤ (d x).re := by
      filter_upwards [hlimit, hd] with x hx hdx
      have hsum :
          Tendsto (fun n ↦ ∑ i ∈ J, ‖P.cellAverage (S (b i)) n x‖ ^ 2) atTop
            (𝓝 (∑ i ∈ J, ‖S (b i) x‖ ^ 2)) :=
        tendsto_finsetSum J fun i hi ↦ ((hx ⟨i, hi⟩).norm).pow 2
      exact le_of_tendsto_of_tendsto hsum (Complex.continuous_re.continuousAt.tendsto.comp hdx)
        (Eventually.of_forall fun n ↦
          sum_sq_cellAverage_le_diagonalAverage μ P k hadj hsq b.orthonormal J n x)
    have hint (i : ι) : Integrable (fun x ↦ ‖S (b i) x‖ ^ 2) μ :=
      (Lp.memLp (S (b i))).integrable_norm_pow (by decide : 2 ≠ 0)
    calc
      _ = ∑ i ∈ J, ∫ x, ‖S (b i) x‖ ^ 2 ∂μ := by
        simp only [L2.integral_sq_norm (𝕜 := ℂ)]
      _ = ∫ x, ∑ i ∈ J, ‖S (b i) x‖ ^ 2 ∂μ :=
        (integral_finsetSum J (fun i _ ↦ hint i)).symm
      _ ≤ ∫ x, (d x).re ∂μ :=
        integral_mono_ae (integrable_finsetSum J fun i _ ↦ hint i)
          (Complex.reCLM.integrable_comp (L1.integrable_coeFn d)) hle

private theorem hilbertTrace_eq_traceNorm_of_isPositive {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (T : nuclearEndomorphisms H)
    (hpos : T.val.IsPositive) : hilbertTrace T = (traceNorm T : ℂ) := by
  let b := (exists_hilbertBasis (𝕜 := ℂ) (E := H)).choose_spec.choose
  have habs := sqrt_adjoint_mul_eq_of_isPositive hpos
  have hs := (isNuclearOperator_iff_summable_traceNorm_diagonal b T.val).mp T.property
  rw [habs] at hs
  change (∑' i, ⟪b i, T.val (b i)⟫_ℂ) =
    Complex.ofReal (∑' i, (⟪b i, CFC.sqrt (T.val.adjoint * T.val) (b i)⟫_ℂ).re)
  rw [habs]
  have hreal (i : _) : ((⟪b i, T.val (b i)⟫_ℂ).re : ℂ) = ⟪b i, T.val (b i)⟫_ℂ :=
    Complex.conj_eq_iff_re.mp ((inner_conj_symm (T.val (b i)) (b i)).trans
      (hpos.inner_left_eq_inner_right (b i) (b i)))
  exact ((Complex.ofRealCLM.hasSum hs.hasSum).congr_fun fun i ↦ (hreal i).symm).tsum_eq

/-- Paper: §C.3.7, p. 919. For a positive nuclear operator the integral of
the averaged diagonal equals the trace norm. -/
theorem integral_diagonalLimit_eq_traceNorm_of_isPositive (P : KernelAveragingPartition μ)
    (k : Lp ℂ 2 (μ.prod μ)) (hpos : (integralKernelOperator μ k).val.IsPositive)
    (hT : IsNuclearOperator (integralKernelOperator μ k).val) (d : Lp ℂ 1 μ)
    (hd : ∀ᵐ x ∂μ, Tendsto (fun n ↦ P.diagonalAverage k n x) atTop (𝓝 (d x))) :
    (∫ x, d x ∂μ) = (traceNorm ⟨(integralKernelOperator μ k).val, hT⟩ : ℂ) := by
  obtain ⟨e, he, -, htrace⟩ := exists_integralKernel_smoothening μ k hT
  have heq : (d : X → ℂ) =ᵐ[μ] e := by
    filter_upwards [hd, he P] with x hx hy
    exact tendsto_nhds_unique hx hy
  rw [integral_congr_ae heq, ← htrace]
  exact hilbertTrace_eq_traceNorm_of_isPositive ⟨(integralKernelOperator μ k).val, hT⟩ hpos

/-- A square-integrable function has an integrable squared maximal average.
On each finite fiber, the increase of the finite running maximum is measurable
at the current stage, so its integral against the current average can be
computed against the original function. -/
private theorem lintegral_iSup_sq_cellLaverage_le (P : KernelAveragingPartition μ)
    {g : X → ℝ} (hg : MemLp g 2 μ) (hg₀ : 0 ≤ᵐ[μ] g) :
    (∫⁻ x, ⨆ n : ℕ, (⨍⁻ y in P.cell n x, ENNReal.ofReal (g y) ∂μ) ^ 2 ∂μ) ≤
      4 * ∫⁻ x, ENNReal.ofReal (g x ^ 2) ∂μ := by
  let s (i : ℕ) := P.label ⁻¹' {i}
  have hs (i : ℕ) : MeasurableSet (s i) := P.measurable_label (measurableSet_singleton i)
  have hcover : (⋃ i, s i) = Set.univ := by
    ext x
    simp [s, Set.mem_iUnion, show ∃ i, P.label x = i from ⟨P.label x, rfl⟩]
  have hd : Pairwise (fun i j ↦ Disjoint (s i) (s j)) :=
    fun _ _ hij ↦ Set.disjoint_left.mpr fun _ hx hy ↦ hij (hx.symm.trans hy)
  have hlocal (i : ℕ) :
      (∫⁻ x in s i, ⨆ n : ℕ, (⨍⁻ y in P.cell n x, ENNReal.ofReal (g y) ∂μ) ^ 2 ∂μ) ≤
        4 * ∫⁻ x in s i, ENNReal.ofReal (g x ^ 2) ∂μ := by
    let ν := μ.restrict (s i)
    let : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr (P.finite_fiber i).ne
    let ℱ := ProbabilityTheory.partitionFiltration P.measurableSet_basis
    have hg₂ : MemLp g 2 ν := hg.restrict _
    have hg₁ : Integrable g ν := hg₂.integrable (by norm_num)
    let e (n : ℕ) := ν[g | ℱ n]
    let M : ℕ → X → ℝ := Nat.rec 0 (fun n m x ↦ max (m x) (e n x))
    have hMmono : Monotone M := monotone_nat_of_le_succ fun n x ↦ le_max_left _ _
    have hM₀ (n : ℕ) (x : X) : 0 ≤ M n x := hMmono (Nat.zero_le n) x
    have heMeas (n : ℕ) : StronglyMeasurable[ℱ n] (e n) := stronglyMeasurable_condExp
    have hMmeas (n : ℕ) : StronglyMeasurable[ℱ n] (M n) := by
      induction n with
      | zero => exact stronglyMeasurable_const
      | succ n ih =>
        exact @StronglyMeasurable.sup X ℝ _ _ (ℱ (n + 1)) _ _ _ (ih.mono (ℱ.mono n.le_succ))
          ((heMeas n).mono (ℱ.mono n.le_succ))
    have hM₂ (n : ℕ) : MemLp (M n) 2 ν := by
      induction n with
      | zero => exact MemLp.zero
      | succ n ih => exact ih.sup (hg₂.condExp (m := ℱ n) (by norm_num))
    have hsq (n : ℕ) : Integrable (fun x ↦ M n x ^ 2) ν := by
      simpa only [Real.norm_eq_abs, sq_abs] using
        (hM₂ n).integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
    have hgsq : Integrable (fun x ↦ g x ^ 2) ν := by
      simpa only [Real.norm_eq_abs, sq_abs] using
        hg₂.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
    have hpair (n : ℕ) :
        (∫ x, e n x * (M (n + 1) x - M n x) ∂ν) =
          ∫ x, g x * (M (n + 1) x - M n x) ∂ν := by
      let d := fun x ↦ M (n + 1) x - M n x
      have hd₂ : MemLp d 2 ν := (hM₂ (n + 1)).sub (hM₂ n)
      have hdmeas : StronglyMeasurable[ℱ n] d :=
        (@StronglyMeasurable.sup X ℝ _ _ (ℱ n) _ _ _ (hMmeas n) (heMeas n)).sub (hMmeas n)
      let f := hg₂.toLp g
      let D := hd₂.toLp d
      have hD : AEStronglyMeasurable[ℱ n] (D : X → ℝ) ν :=
        hdmeas.aestronglyMeasurable.congr hd₂.coeFn_toLp.symm
      have he : (condExpL2 ℝ ℝ (ℱ.le n) f : X → ℝ) =ᵐ[ν] e n :=
        (hg₂.condExpL2_ae_eq_condExp (ℱ.le n))
      have h := inner_condExpL2_eq_inner_fun (𝕜 := ℝ) (ℱ.le n) f D hD
      rw [L2.inner_def, L2.inner_def] at h
      calc
        _ = _ := integral_congr_ae (by
          filter_upwards [he, hd₂.coeFn_toLp] with x hx hy
          change D x = d x at hy
          simp [RCLike.inner_apply, hx, hy, d, mul_comm])
        _ = _ := h
        _ = _ := integral_congr_ae (by
          filter_upwards [hg₂.coeFn_toLp, hd₂.coeFn_toLp] with x hx hy
          change f x = g x at hx
          change D x = d x at hy
          simp [RCLike.inner_apply, hx, hy, d, mul_comm])
    have hstop (n : ℕ) : (∫ x, M n x ^ 2 ∂ν) ≤ 2 * ∫ x, g x * M n x ∂ν := by
      induction n with
      | zero => simp [M]
      | succ n ih =>
        have he₂ : MemLp (e n) 2 ν := hg₂.condExp (m := ℱ n) (by norm_num)
        have hinc : Integrable (fun x ↦ e n x * (M (n + 1) x - M n x)) ν :=
          he₂.integrable_mul ((hM₂ (n + 1)).sub (hM₂ n))
        calc
          _ ≤ ∫ x, M n x ^ 2 + 2 * (e n x * (M (n + 1) x - M n x)) ∂ν := by
            apply integral_mono (hsq (n + 1)) ((hsq n).add (hinc.const_mul 2))
            intro x
            change max (M n x) (e n x) ^ 2 ≤
              M n x ^ 2 + 2 * (e n x * (max (M n x) (e n x) - M n x))
            rcases le_total (e n x) (M n x) with h | h
            · simp [max_eq_left h]
            · rw [max_eq_right h]
              nlinarith [sq_nonneg (e n x - M n x)]
          _ = (∫ x, M n x ^ 2 ∂ν) + 2 * ∫ x, e n x * (M (n + 1) x - M n x) ∂ν := by
            rw [integral_add (hsq n) (hinc.const_mul 2), integral_const_mul]
          _ ≤ _ := by
            have hi (m : ℕ) : Integrable (fun x ↦ g x * M m x) ν := hg₂.integrable_mul (hM₂ m)
            rw [hpair, show (fun x ↦ g x * (M (n + 1) x - M n x)) =
                (fun x ↦ g x * M (n + 1) x - g x * M n x) by funext x; rw [mul_sub],
              integral_sub (hi (n + 1)) (hi n)]
            linarith
    have hbound (n : ℕ) : (∫ x, M n x ^ 2 ∂ν) ≤ 4 * ∫ x, g x ^ 2 ∂ν := by
      have hyoung : (∫ x, 2 * (g x * M n x) ∂ν) ≤
          ∫ x, 2 * g x ^ 2 + M n x ^ 2 / 2 ∂ν := by
        apply integral_mono ((hg₂.integrable_mul (hM₂ n)).const_mul 2)
          ((hgsq.const_mul 2).add ((hsq n).div_const 2))
        intro x
        change 2 * (g x * M n x) ≤ 2 * g x ^ 2 + M n x ^ 2 / 2
        nlinarith [sq_nonneg (2 * g x - M n x)]
      rw [integral_const_mul, integral_add (hgsq.const_mul 2) ((hsq n).div_const 2),
        integral_const_mul, integral_div] at hyoung
      linarith [hstop n]
    have havg := P.cellAverage_eq_condExp_on_fiber i hg₁
    calc
      _ ≤ ∫⁻ x, ⨆ n : ℕ, ENNReal.ofReal (M n x ^ 2) ∂ν := by
        apply lintegral_mono_ae
        filter_upwards [havg] with x hx
        refine iSup_le fun n ↦ ?_
        let : IsFiniteMeasure (μ.restrict (P.cell n x)) :=
          isFiniteMeasure_restrict.mpr (P.measure_cell_lt_top n x).ne
        have hgC : IntegrableOn g (P.cell n x) μ := (hg.restrict (P.cell n x)).integrable (by norm_num)
        rw [setLAverage_eq, ← ofReal_setAverage hgC (ae_restrict_of_ae hg₀), hx n]
        refine le_iSup_of_le (n + 1) ?_
        rw [ENNReal.ofReal_pow (hM₀ (n + 1) x) 2]
        exact pow_le_pow_left' (ENNReal.ofReal_le_ofReal (le_max_right _ _)) 2
      _ ≤ _ := by
        rw [lintegral_iSup (fun n ↦ ((hMmeas n).mono (ℱ.le n)).measurable.pow_const _ |>.ennreal_ofReal)
          (fun n m hnm x ↦ ENNReal.ofReal_le_ofReal
            (pow_le_pow_left₀ (hM₀ n x) (hMmono hnm x) 2))]
        refine iSup_le fun n ↦ ?_
        rw [← ofReal_integral_eq_lintegral_ofReal (hsq n) (Eventually.of_forall fun _ ↦ sq_nonneg _),
          ← ofReal_integral_eq_lintegral_ofReal hgsq (Eventually.of_forall fun _ ↦ sq_nonneg _),
          ← show ENNReal.ofReal (4 : ℝ) = 4 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
        exact ENNReal.ofReal_le_ofReal (hbound n)
  rw [← setLIntegral_univ, ← hcover, lintegral_iUnion hs hd,
    ← setLIntegral_univ (f := fun x ↦ ENNReal.ofReal (g x ^ 2)), ← hcover,
    lintegral_iUnion hs hd, ← ENNReal.tsum_mul_left]
  exact tsum_le_tsum hlocal

/-- A square-integrable coordinate pairing is dominated by the squared maximal
average of the sum of the two coordinate-vector norms. -/
private theorem diagonalModulusMaximal_finite_of_nuclear
    (P : KernelAveragingPartition μ) (k : Lp ℂ 2 (μ.prod μ))
    (hT : IsNuclearOperator (integralKernelOperator μ k).val) :
    (∫⁻ x, P.diagonalModulusMaximal k x ∂μ) < ∞ := by
  obtain ⟨r⟩ := (isNuclearOperator_iff_nonempty_presentation _).mp hT
  obtain ⟨u, v, hu, hv, hseries⟩ := r.exists_squareSummable
  obtain ⟨a, ha, ha'⟩ := L2.exists_memLp_coordinates u hu
  obtain ⟨b, hb, hb'⟩ := L2.exists_memLp_coordinates v hv
  have hk := ae_eq_inner_of_rankOne_series μ hu hv hseries ha' hb'
  let g (x : X) := ‖a x‖ + ‖b x‖
  have hg : MemLp g 2 μ := ha.norm.add hb.norm
  have hg₀ (x : X) : 0 ≤ g x := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hp : ∀ᵐ p ∂(μ.prod μ), ‖k p‖ₑ ≤ ENNReal.ofReal (g p.1) * ENNReal.ofReal (g p.2) := by
    filter_upwards [hk] with p hp
    rw [hp, ← ofReal_norm, ← ENNReal.ofReal_mul (hg₀ _)]
    apply ENNReal.ofReal_le_ofReal
    refine (norm_inner_le_norm _ _).trans ?_
    rw [mul_comm]
    exact mul_le_mul (le_add_of_nonneg_right (norm_nonneg _))
      (le_add_of_nonneg_left (norm_nonneg _)) (norm_nonneg _) (hg₀ _)
  have hs (n : ℕ) (x : X) :
      (⨍⁻ p in P.cell n x ×ˢ P.cell n x, ‖k p‖ₑ ∂(μ.prod μ)) ≤
        (⨍⁻ y in P.cell n x, ENNReal.ofReal (g y) ∂μ) ^ 2 := by
    let C := P.cell n x
    refine (laverage_mono_ae (ae_restrict_of_ae hp)).trans_eq ?_
    have hg' : AEMeasurable (fun y ↦ ENNReal.ofReal (g y)) (μ.restrict C) :=
      (hg.restrict C).aestronglyMeasurable.aemeasurable.ennreal_ofReal
    have hC := (P.measure_cell_lt_top n x).ne
    simp only [setLAverage_eq, Measure.prod_prod, pow_two]
    rw [← Measure.prod_restrict, lintegral_prod_mul hg' hg',
      ENNReal.mul_div_mul_comm (Or.inr hC) (Or.inl hC)]
  apply ((lintegral_mono fun x ↦ iSup_mono fun n ↦ hs n x).trans
    (lintegral_iSup_sq_cellLaverage_le μ P hg (Eventually.of_forall hg₀))).trans_lt
  apply ENNReal.mul_lt_top (by norm_num)
  have hg₂ : Integrable (fun x ↦ g x ^ 2) μ := by
    simpa only [Real.norm_eq_abs, sq_abs] using hg.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
  rw [← ofReal_integral_eq_lintegral_ofReal hg₂ (Eventually.of_forall fun _ ↦ sq_nonneg _)]
  exact ENNReal.ofReal_lt_top

/-- The modulus average bounds the real part of each complex diagonal average. -/
private theorem ofReal_re_diagonalAverage_le_maximal (P : KernelAveragingPartition μ)
    (k : Lp ℂ 2 (μ.prod μ)) (n : ℕ) (x : X) :
    ENNReal.ofReal (P.diagonalAverage k n x).re ≤ P.diagonalModulusMaximal k x := by
  let C := P.cell n x ×ˢ P.cell n x
  have hC : (μ.prod μ) C < ∞ := by
    rw [show C = P.cell n x ×ˢ P.cell n x from rfl, Measure.prod_prod]
    exact ENNReal.mul_lt_top (P.measure_cell_lt_top n x) (P.measure_cell_lt_top n x)
  have hk := integrableOn_Lp_of_measure_ne_top k (by norm_num : (1 : ℝ≥0∞) ≤ 2) hC.ne
  have hnorm : ‖P.diagonalAverage k n x‖ ≤ ⨍ p in C, ‖k p‖ ∂(μ.prod μ) := by
    change ‖⨍ p in C, k p ∂(μ.prod μ)‖ ≤ _
    simp only [setAverage_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr measureReal_nonneg),
      smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
  refine (ENNReal.ofReal_le_ofReal ((Complex.re_le_norm _).trans hnorm)).trans ?_
  rw [ofReal_setAverage hk.norm (Eventually.of_forall fun _ ↦ norm_nonneg _),
    ← setLAverage_eq]
  simp_rw [ofReal_norm]
  exact P.average_modulus_le_diagonalModulusMaximal k n x

/-- Paper: §C.3.7, p. 919. A positive Hilbert–Schmidt operator is nuclear exactly
when the supremum of the cell-square averages of the kernel modulus has finite integral. -/
theorem isNuclearOperator_iff_lintegral_maximal_of_isPositive
    (P : KernelAveragingPartition μ) (k : Lp ℂ 2 (μ.prod μ))
    (hpos : (integralKernelOperator μ k).val.IsPositive) :
    IsNuclearOperator (integralKernelOperator μ k).val ↔
      (∫⁻ x, P.diagonalModulusMaximal k x ∂μ) < ∞ := by
  constructor
  · exact diagonalModulusMaximal_finite_of_nuclear μ P k
  · intro hmax
    let T := (integralKernelOperator μ k).val
    obtain ⟨S, hadj, hsq⟩ := exists_selfAdjoint_squareRoot_of_isPositive hpos
    obtain ⟨ι, b, -⟩ := exists_hilbertBasis (𝕜 := ℂ) (E := Lp ℂ 2 μ)
    apply (isNuclearOperator_iff_summable_traceNorm_diagonal b T).2
    rw [sqrt_adjoint_mul_eq_of_isPositive hpos]
    have hdiag (i : ι) : (⟪b i, T (b i)⟫_ℂ).re = ‖S (b i)‖ ^ 2 := by
      rw [S.apply_norm_sq_eq_inner_adjoint_right, ← ContinuousLinearMap.mul_def, hadj, hsq]
      rfl
    change Summable (fun i ↦ (⟪b i, T (b i)⟫_ℂ).re)
    simp only [hdiag]
    refine summable_of_sum_le (c := (∫⁻ x, P.diagonalModulusMaximal k x ∂μ).toReal)
      (fun _ ↦ sq_nonneg _) fun J ↦ ?_
    let f (x : X) := ∑ i ∈ J, ‖S (b i) x‖ ^ 2
    have hf : Integrable f μ :=
      integrable_finsetSum J fun i _ ↦ (Lp.memLp (S (b i))).integrable_norm_pow (by decide)
    have hf₀ (x : X) : 0 ≤ f x := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hlimit : ∀ᵐ x ∂μ, ∀ i : J,
        Tendsto (fun n ↦ P.cellAverage (S (b i)) n x) atTop (𝓝 (S (b i) x)) :=
      ae_all_iff.2 fun i ↦ P.ae_tendsto_cellAverage (S (b i))
    have hle : ∀ᵐ x ∂μ, ENNReal.ofReal (f x) ≤ P.diagonalModulusMaximal k x := by
      filter_upwards [hlimit] with x hx
      have hsum :
          Tendsto (fun n ↦ ∑ i ∈ J, ‖P.cellAverage (S (b i)) n x‖ ^ 2) atTop (𝓝 (f x)) :=
        tendsto_finsetSum J fun i hi ↦ ((hx ⟨i, hi⟩).norm).pow 2
      refine le_of_tendsto (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hsum)
        (Eventually.of_forall fun n ↦ ?_)
      exact (ENNReal.ofReal_le_ofReal
        (sum_sq_cellAverage_le_diagonalAverage μ P k hadj hsq b.orthonormal J n x)).trans
          (ofReal_re_diagonalAverage_le_maximal μ P k n x)
    have hle' := lintegral_mono_ae hle
    rw [← ofReal_integral_eq_lintegral_ofReal hf (Eventually.of_forall hf₀)] at hle'
    calc
      _ = ∑ i ∈ J, ∫ x, ‖S (b i) x‖ ^ 2 ∂μ := by
        simp only [L2.integral_sq_norm (𝕜 := ℂ)]
      _ = ∫ x, f x ∂μ :=
        (integral_finsetSum J (fun i _ ↦
          (Lp.memLp (S (b i))).integrable_norm_pow (by decide))).symm
      _ ≤ _ := by
        simpa only [ENNReal.toReal_ofReal (integral_nonneg hf₀)] using
          ENNReal.toReal_mono hmax.ne hle'

/-- Paper: §C.3.7, p. 920. For every nuclear kernel and every generating partition,
the supremum of the cell-square averages of the kernel modulus has finite integral. -/
theorem lintegral_diagonalModulusMaximal_lt_top_of_isNuclear
    (P : KernelAveragingPartition μ) (k : Lp ℂ 2 (μ.prod μ))
    (hT : IsNuclearOperator (integralKernelOperator μ k).val) :
    (∫⁻ x, P.diagonalModulusMaximal k x ∂μ) < ∞ := by
  exact diagonalModulusMaximal_finite_of_nuclear μ P k hT

/-- The positive square root of the Gram operator preserves the norm of each image. -/
private theorem norm_sqrt_adjoint_mul_apply {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (T : H →L[ℂ] H) (x : H) :
    ‖CFC.sqrt (T.adjoint * T) x‖ = ‖T x‖ := by
  let Q := CFC.sqrt (T.adjoint * T)
  have hQ : 0 ≤ Q := CFC.sqrt_nonneg _
  have hadj : Q.adjoint = Q :=
    (ContinuousLinearMap.nonneg_iff_isPositive.mp hQ).isSelfAdjoint.adjoint_eq
  have hsq : Q * Q = T.adjoint * T :=
    CFC.sqrt_mul_sqrt_self _ (ContinuousLinearMap.nonneg_iff_isPositive.mpr
      T.isPositive_adjoint_comp_self)
  change ‖Q x‖ = ‖T x‖
  rw [Q.apply_norm_eq_sqrt_inner_adjoint_right, T.apply_norm_eq_sqrt_inner_adjoint_right,
    ← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.mul_def, hadj, hsq]

/-- The positive Gram root has the same image norms, nuclearity, and trace norm
as the original operator. -/
private theorem exists_positive_gram_root {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (T : H →L[ℂ] H) :
    ∃ Q : H →L[ℂ] H, Q.IsPositive ∧ Q * Q = T.adjoint * T ∧
      (∀ x, ‖Q x‖ = ‖T x‖) ∧ (IsNuclearOperator T ↔ IsNuclearOperator Q) ∧
      ∀ (hT : IsNuclearOperator T) (hQ : IsNuclearOperator Q),
        traceNorm ⟨Q, hQ⟩ = traceNorm ⟨T, hT⟩ := by
  let Q := CFC.sqrt (T.adjoint * T)
  have hQ : Q.IsPositive :=
    ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.sqrt_nonneg _)
  have hsq : Q * Q = T.adjoint * T :=
    CFC.sqrt_mul_sqrt_self _ (ContinuousLinearMap.nonneg_iff_isPositive.mpr
      T.isPositive_adjoint_comp_self)
  obtain ⟨ι, b, -⟩ := exists_hilbertBasis (𝕜 := ℂ) (E := H)
  refine ⟨Q, hQ, hsq, norm_sqrt_adjoint_mul_apply T, ?_, fun hT hN ↦ ?_⟩
  · rw [isNuclearOperator_iff_summable_traceNorm_diagonal b T,
      isNuclearOperator_iff_summable_traceNorm_diagonal b Q, sqrt_adjoint_mul_eq_of_isPositive hQ]
  · unfold traceNorm
    simp only [sqrt_adjoint_mul_eq_of_isPositive hQ, Q]

/-- Paper: §C.3.7, p. 920. The kernel of the operator absolute value satisfies both
tests for nuclearity of the original operator, for each generating partition.
The integral of its diagonal limit equals the original operator's trace norm. -/
theorem exists_absoluteKernel_diagonalCriterion (k : Lp ℂ 2 (μ.prod μ)) :
    let T := (integralKernelOperator μ k).val
    ∃ q : Lp ℂ 2 (μ.prod μ),
      let Q := (integralKernelOperator μ q).val
      Q.IsPositive ∧ Q * Q = T.adjoint * T ∧
      ∀ P : KernelAveragingPartition μ,
        (IsNuclearOperator T ↔ ∃ d : Lp ℂ 1 μ, ∀ᵐ x ∂μ,
          Tendsto (fun n ↦ P.diagonalAverage q n x) atTop (𝓝 (d x))) ∧
        (IsNuclearOperator T ↔ (∫⁻ x, P.diagonalModulusMaximal q x ∂μ) < ∞) ∧
        ∀ (hT : IsNuclearOperator T) (d : Lp ℂ 1 μ),
          (∀ᵐ x ∂μ, Tendsto (fun n ↦ P.diagonalAverage q n x) atTop (𝓝 (d x))) →
          (∫ x, d x ∂μ) = (traceNorm ⟨T, hT⟩ : ℂ) := by
  intro T
  obtain ⟨Q, hQ, hsq, hnorm, hnuc, htrace⟩ := exists_positive_gram_root T
  obtain ⟨ι, b, -⟩ := exists_hilbertBasis (𝕜 := ℂ) (E := Lp ℂ 2 μ)
  have hQ₂ : Q ∈ hilbertSchmidtOperators (Lp ℂ 2 μ) (Lp ℂ 2 μ) := by
    apply (mem_hilbertSchmidtOperators_iff_summable_basis b Q).2
    have hT₂ := (mem_hilbertSchmidtOperators_iff_summable_basis b T).1
      (integralKernelOperator μ k).property
    exact hT₂.congr fun i ↦ by
      rw [hnorm]
  obtain ⟨q, hq⟩ := (bijective_integralKernelOperator μ).surjective ⟨Q, hQ₂⟩
  have hqval : (integralKernelOperator μ q).val = Q := congrArg Subtype.val hq
  refine ⟨q, ?_⟩
  dsimp only
  have hqpos : (integralKernelOperator μ q).val.IsPositive := hqval.symm ▸ hQ
  refine ⟨hqpos, hqval.symm ▸ hsq, fun P ↦ ?_⟩
  have hnuc' : IsNuclearOperator T ↔ IsNuclearOperator (integralKernelOperator μ q).val :=
    hqval.symm ▸ hnuc
  refine ⟨hnuc'.trans (isNuclearOperator_iff_exists_diagonalLimit_of_isPositive μ P q hqpos),
    hnuc'.trans (isNuclearOperator_iff_lintegral_maximal_of_isPositive μ P q hqpos), ?_⟩
  intro hT d hd
  rw [integral_diagonalLimit_eq_traceNorm_of_isPositive μ P q hqpos (hnuc'.mp hT) d hd]
  have hQ' : IsNuclearOperator Q := hnuc.mp hT
  have heq : (⟨(integralKernelOperator μ q).val, hnuc'.mp hT⟩ :
      nuclearEndomorphisms (Lp ℂ 2 μ)) = ⟨Q, hQ'⟩ := Subtype.ext hqval
  rw [heq, htrace hT hQ']

omit [T2Space X] [BorelSpace X] [Measure.InnerRegular μ] in
/-- The rows of a square-integrable kernel are square-integrable almost everywhere. -/
private theorem ae_memLp_integralKernel_row (a : Lp ℂ 2 (μ.prod μ)) :
    ∀ᵐ x ∂μ, MemLp (fun z ↦ a (x, z)) 2 μ := by
  have h := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable a)).mp (Lp.memLp a)
  filter_upwards [h.prod_right_ae] with x hx
  exact (memLp_two_iff_integrable_sq_norm
    ((Lp.stronglyMeasurable a).comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable).mpr hx

omit [T2Space X] [BorelSpace X] [Measure.InnerRegular μ] in
/-- The columns of a square-integrable kernel are square-integrable almost everywhere. -/
private theorem ae_memLp_integralKernel_column (b : Lp ℂ 2 (μ.prod μ)) :
    ∀ᵐ y ∂μ, MemLp (fun z ↦ b (z, y)) 2 μ := by
  have h := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable b)).mp (Lp.memLp b)
  filter_upwards [h.prod_left_ae] with y hy
  exact (memLp_two_iff_integrable_sq_norm
    ((Lp.stronglyMeasurable b).comp_measurable (measurable_id.prodMk measurable_const)).aestronglyMeasurable).mpr hy

omit [T2Space X] [BorelSpace X] [Measure.InnerRegular μ] in
/-- Integrating a product of two square-integrable kernels over their shared variable
gives a square-integrable kernel, and the section products are integrable almost everywhere. -/
private theorem memLp_integralKernel_convolution (a b : Lp ℂ 2 (μ.prod μ)) :
    MemLp (fun p : X × X ↦ ∫ z, a (p.1, z) * b (z, p.2) ∂μ) 2 (μ.prod μ) ∧
      ∀ᵐ p ∂(μ.prod μ), Integrable (fun z ↦ a (p.1, z) * b (z, p.2)) μ := by
  have hrows := (Measure.quasiMeasurePreserving_fst (ν := μ)).ae
    (ae_memLp_integralKernel_row μ a)
  have hcols := (Measure.quasiMeasurePreserving_snd (μ := μ)).ae
    (ae_memLp_integralKernel_column μ b)
  have hmeas : StronglyMeasurable
      (fun q : (X × X) × X ↦ a (q.1.1, q.2) * b (q.2, q.1.2)) :=
    ((Lp.stronglyMeasurable a).comp_measurable
      (measurable_fst.fst.prodMk measurable_snd)).mul
      ((Lp.stronglyMeasurable b).comp_measurable
        (measurable_snd.prodMk measurable_fst.snd))
  let rowEnergy (x : X) := ∫ z, ‖a (x, z)‖ ^ 2 ∂μ
  let colEnergy (y : X) := ∫ z, ‖b (z, y)‖ ^ 2 ∂μ
  have ha : Integrable rowEnergy μ :=
    ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable a)).mp
      (Lp.memLp a)).integral_prod_left
  have hb : Integrable colEnergy μ :=
    ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable b)).mp
      (Lp.memLp b)).integral_prod_right
  refine ⟨(memLp_two_iff_integrable_sq_norm
    hmeas.integral_prod_right'.aestronglyMeasurable).mpr ?_, ?_⟩
  · refine (ha.mul_prod hb).mono' (hmeas.integral_prod_right'.norm.pow 2).aestronglyMeasurable ?_
    filter_upwards [hrows, hcols] with p hp hq
    have hle : ‖∫ z, a (p.1, z) * b (z, p.2) ∂μ‖ ≤
        Real.sqrt (rowEnergy p.1) * Real.sqrt (colEnergy p.2) := by
      calc
        _ ≤ ∫ z, ‖a (p.1, z) * b (z, p.2)‖ ∂μ := norm_integral_le_integral_norm _
        _ ≤ _ := by
          simpa [rowEnergy, colEnergy, norm_mul, Real.sqrt_eq_rpow] using
            integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
              (by simpa using hp) (by simpa using hq)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    calc
      _ ≤ (Real.sqrt (rowEnergy p.1) * Real.sqrt (colEnergy p.2)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hle 2
      _ = rowEnergy p.1 * colEnergy p.2 := by
        rw [mul_pow, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _),
          Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
  · filter_upwards [hrows, hcols] with p hp hq
    exact hp.integrable_mul hq

/-- The integral operator of a convolution of square-integrable kernels is the
composition of their integral operators. -/
private theorem integralKernelOperator_convolution (a b : Lp ℂ 2 (μ.prod μ))
    (hc : MemLp (fun p : X × X ↦ ∫ z, a (p.1, z) * b (z, p.2) ∂μ) 2 (μ.prod μ)) :
    (integralKernelOperator μ (hc.toLp _)).val =
      (integralKernelOperator μ a).val.comp (integralKernelOperator μ b).val := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  let g := (integralKernelOperator μ b).val f
  have hconv := Measure.ae_ae_of_ae_prod hc.coeFn_toLp
  filter_upwards [integralKernelOperator_apply μ (hc.toLp _) f,
    integralKernelOperator_apply μ a g, ae_memLp_integralKernel_row μ a, hconv] with x hx ha hrow hxy
  let integrand (p : X × X) := a (x, p.1) * b p * f p.2
  have hrowSq := (memLp_two_iff_integrable_sq_norm hrow.aestronglyMeasurable).mp hrow
  have hfSq := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)
  have hbSq := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable b)).mp (Lp.memLp b)
  have hmeas : StronglyMeasurable integrand :=
    (((Lp.stronglyMeasurable a).comp_measurable (measurable_const.prodMk measurable_fst)).mul
      (Lp.stronglyMeasurable b)).mul ((Lp.stronglyMeasurable f).comp_measurable measurable_snd)
  have hint : Integrable integrand (μ.prod μ) := by
    refine (((hrowSq.mul_prod hfSq).add hbSq).const_mul (1 / 2 : ℝ)).mono'
      hmeas.aestronglyMeasurable ?_
    filter_upwards with p
    dsimp [integrand]
    simp only [norm_mul]
    nlinarith [sq_nonneg (‖a (x, p.1)‖ * ‖f p.2‖ - ‖b p‖)]
  calc
    _ = ∫ y, (hc.toLp _ : Lp ℂ 2 (μ.prod μ)) (x, y) * f y ∂μ := hx.2
    _ = ∫ y, ∫ z, integrand (z, y) ∂μ ∂μ := by
      apply integral_congr_ae
      filter_upwards [hxy] with y hy
      rw [hy, ← integral_mul_const]
    _ = ∫ z, ∫ y, integrand (z, y) ∂μ ∂μ :=
      (integral_prod_symm integrand hint).symm.trans (integral_prod integrand hint)
    _ = ∫ z, a (x, z) * g z ∂μ := by
      apply integral_congr_ae
      filter_upwards [integralKernelOperator_apply μ b f] with z hz
      rw [hz.2, ← integral_const_mul]
      simp only [integrand, mul_assoc]
    _ = _ := ha.2.symm

omit [T2Space X] [BorelSpace X] [Measure.InnerRegular μ] in
/-- The product of two square-integrable kernels with reversed arguments in the
second kernel is integrable on the product space. -/
private theorem integrable_integralKernel_mul_swap (a b : Lp ℂ 2 (μ.prod μ)) :
    Integrable (fun p : X × X ↦ a p * b p.swap) (μ.prod μ) := by
  have hb := (Lp.memLp b).comp_measurePreserving (Measure.measurePreserving_swap (μ := μ) (ν := μ))
  exact (Lp.memLp a).integrable_mul hb

/-- The polar factorization splits the positive Gram root into two Hilbert–Schmidt factors. -/
private theorem exists_polar_hilbertSchmidt_factors
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) (hT : IsNuclearOperator T) :
    ∃ (U : H →L[ℂ] H) (B C : hilbertSchmidtOperators H H),
      U * CFC.sqrt (T.adjoint * T) = T ∧ B.val = U * C.val ∧
      C.val = CFC.sqrt (CFC.sqrt (T.adjoint * T)) := by
  let S := CFC.sqrt (T.adjoint * T)
  let B := CFC.sqrt S
  have hB : B * B = S := CFC.sqrt_mul_sqrt_self _ (CFC.sqrt_nonneg _)
  have hadjB : B.adjoint = B :=
    IsSelfAdjoint.star_eq (IsSelfAdjoint.of_nonneg (show 0 ≤ B from CFC.sqrt_nonneg _))
  have hnorm (x : H) : ‖T x‖ ≤ ‖S x‖ := (norm_sqrt_adjoint_mul_apply T x).ge
  -- Extend the map S x ↦ T x to the closure of the range of S, then project onto it.
  obtain ⟨U, hU, hUS⟩ : ∃ U : H →L[ℂ] H, ‖U‖ ≤ 1 ∧ U * S = T := by
    let V := S.toLinearMap.range.topologicalClosure
    let i : H →ₗ[ℂ] V := S.toLinearMap.codRestrict V
      (fun x ↦ S.toLinearMap.range.le_topologicalClosure ⟨x, rfl⟩)
    have hi : DenseRange i := by
      have hincl : DenseRange (Set.inclusion S.toLinearMap.range.le_topologicalClosure) :=
        (denseRange_inclusion_iff _).2 subset_rfl
      exact hincl.comp (show Function.Surjective S.toLinearMap.rangeRestrict from
        fun ⟨x, y, hy⟩ ↦ ⟨y, Subtype.ext hy⟩).denseRange
        (continuous_inclusion _)
    let j := T.toLinearMap.extendOfNorm i
    have hbound (x : H) : ‖T.toLinearMap x‖ ≤ 1 * ‖i x‖ := by
      simpa [i] using hnorm x
    have hj : ‖j‖ ≤ 1 := LinearMap.opNorm_extendOfNorm_le hi zero_le_one hbound
    have hj_apply (x : H) : j (i x) = T x :=
      LinearMap.extendOfNorm_eq hi ⟨1, hbound⟩ x
    let U := j.comp V.orthogonalProjectionOnto
    refine ⟨U, (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_, ?_⟩
    · simpa only [mul_one] using
        mul_le_mul hj V.orthogonalProjectionOnto_norm_le
          (norm_nonneg V.orthogonalProjectionOnto) zero_le_one
    · ext x
      change j (V.orthogonalProjectionOnto (S x)) = T x
      exact (congrArg j (V.orthogonalProjectionOnto_mem_subspace_eq_self (i x))).trans (hj_apply x)
  obtain ⟨ι, b, -⟩ := exists_hilbertBasis (𝕜 := ℂ) (E := H)
  have hb_sum : Summable (fun i ↦ ‖B (b i)‖ ^ 2) := by
    refine ((isNuclearOperator_iff_summable_traceNorm_diagonal b T).mp hT).congr fun i ↦ ?_
    change (⟪b i, S (b i)⟫_ℂ).re = _
    rw [← hB]
    have heq : ⟪b i, (B * B) (b i)⟫_ℂ = ⟪B (b i), B (b i)⟫_ℂ := by
      simpa only [hadjB, mul_apply_eq_comp] using
        ContinuousLinearMap.adjoint_inner_right B (b i) (B (b i))
    rw [heq]
    exact inner_self_eq_norm_sq (𝕜 := ℂ) _
  have ha_sum : Summable (fun i ↦ ‖(U * B) (b i)‖ ^ 2) := by
    refine hb_sum.of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun i ↦ ?_
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    exact (U.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hU)
  exact ⟨U, ⟨U * B, (mem_hilbertSchmidtOperators_iff_summable_basis b _).mpr ha_sum⟩,
    ⟨B, (mem_hilbertSchmidtOperators_iff_summable_basis b _).mpr hb_sum⟩, hUS, rfl, rfl⟩

/-- Paper: §C.3.7, p. 919. Every nuclear endomorphism of a complex Hilbert space
factors into two Hilbert-Schmidt endomorphisms. -/
theorem exists_hilbertSchmidt_factorization
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) (hT : IsNuclearOperator T) :
    ∃ A B : hilbertSchmidtOperators H H, T = A.val.comp B.val := by
  obtain ⟨U, B, C, hUS, hB, hC⟩ := exists_polar_hilbertSchmidt_factors T hT
  refine ⟨B, C, ?_⟩
  have hCsq : C.val * C.val = CFC.sqrt (T.adjoint * T) := by
    rw [hC]
    exact CFC.sqrt_mul_sqrt_self _ (CFC.sqrt_nonneg _)
  change T = B.val * C.val
  rw [hB, mul_assoc, hCsq, hUS]

/-- Paper: §C.3.7, p. 922. The polar factorization with right factor `|T|^{1/2}`
gives two factors whose singular values are the square roots of those of `T`.
Each squared Hilbert–Schmidt norm equals the trace norm of `T`. -/
theorem exists_hilbertSchmidt_factorization_traceNorm
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : nuclearEndomorphisms H) :
    ∃ B C : hilbertSchmidtOperators H H, T.val = B.val.comp C.val ∧
      C.val = CFC.sqrt (CFC.sqrt (T.val.adjoint * T.val)) ∧
      (∀ n, approximationNumber B.val n = Real.sqrt (approximationNumber T.val n) ∧
        approximationNumber C.val n = Real.sqrt (approximationNumber T.val n)) ∧
      schattenNorm B ^ 2 = traceNorm T ∧ schattenNorm C ^ 2 = traceNorm T := by
  classical
  obtain ⟨U, B, C, hUS, hB, hC⟩ := exists_polar_hilbertSchmidt_factors T.val T.property
  let S := CFC.sqrt (T.val.adjoint * T.val)
  have hS₀ : 0 ≤ S := CFC.sqrt_nonneg _
  have hSadj : S.adjoint = S :=
    (ContinuousLinearMap.nonneg_iff_isPositive.mp hS₀).isSelfAdjoint.adjoint_eq
  have hSsq : S * S = T.val.adjoint * T.val :=
    CFC.sqrt_mul_sqrt_self _ (ContinuousLinearMap.nonneg_iff_isPositive.mpr
      T.val.isPositive_adjoint_comp_self)
  have hCsq : C.val * C.val = S := by
    rw [hC]
    exact CFC.sqrt_mul_sqrt_self _ hS₀
  have hCadj : C.val.adjoint = C.val :=
    (ContinuousLinearMap.nonneg_iff_isPositive.mp (hC.symm ▸ CFC.sqrt_nonneg S)).isSelfAdjoint.adjoint_eq
  have hUS' (x : H) : U (S x) = T.val x := DFunLike.congr_fun hUS x
  have hUinner {x y : H} (hx : x ∈ S.toLinearMap.range) (hy : y ∈ S.toLinearMap.range) :
      ⟪U x, U y⟫_ℂ = ⟪x, y⟫_ℂ := by
    obtain ⟨r, rfl⟩ := hx
    obtain ⟨t, rfl⟩ := hy
    change ⟪U (S r), U (S t)⟫_ℂ = ⟪S r, S t⟫_ℂ
    rw [hUS', hUS', ← T.val.adjoint_inner_right, ← S.adjoint_inner_right, hSadj]
    change ⟪r, (T.val.adjoint * T.val) t⟫_ℂ = ⟪r, (S * S) t⟫_ℂ
    rw [hSsq]
  obtain ⟨d⟩ := (isCompactOperator_iff_nonempty_singularExpansion C.val).mp C.property.1
  let I := {n // d.coeff n ≠ 0}
  let c (i : I) : ℂ := (d.coeff i : ℝ)
  have hc (i : I) : c i ≠ 0 := by simpa only [c, Complex.ofReal_ne_zero, NNReal.coe_ne_zero] using i.2
  have hsource (i : I) : C.val (d.source i) = c i • d.target i := by
    rw [(d.hasSum_apply (d.source i)).unique (hasSum_single i (fun k hk ↦ by
      simp [d.orthonormal_source.inner_eq_zero hk]))]
    simp [c, d.orthonormal_source.norm_eq_one]
  have htarget (i : I) : C.val (d.target i) = c i • d.source i := by
    apply ext_inner_right ℂ
    intro x
    have hleft := C.val.adjoint_inner_left x (d.target i)
    rw [hCadj] at hleft
    rw [hleft, inner_smul_left]
    have hs := (innerSL ℂ (d.target i)).hasSum (d.hasSum_apply x)
    change HasSum (fun k : I ↦ ⟪d.target i, _⟫_ℂ) ⟪d.target i, C.val x⟫_ℂ at hs
    rw [hs.unique (hasSum_single i (fun k hk ↦ by
      simp [inner_smul_right, d.orthonormal_target.inner_eq_zero hk.symm]))]
    simp [c, inner_smul_right, d.orthonormal_target.norm_eq_one]
  have hSsource (i : I) : S (d.source i) = c i ^ 2 • d.source i := by
    rw [← hCsq, mul_apply_eq_comp, hsource, map_smul, htarget, smul_smul, pow_two]
  have hStarget (i : I) : S (d.target i) = c i ^ 2 • d.target i := by
    rw [← hCsq, mul_apply_eq_comp, htarget, map_smul, hsource, smul_smul, pow_two]
  have hmem (z : H) {a : ℂ} (ha : a ≠ 0) (hz : S z = a • z) : z ∈ S.toLinearMap.range :=
    ⟨a⁻¹ • z, by change S (a⁻¹ • z) = z; rw [map_smul, hz, inv_smul_smul₀ ha]⟩
  have hUsource : Orthonormal ℂ (fun i : I ↦ U (d.source i)) := by
    refine orthonormal_iff_ite.mpr fun i j ↦ ?_
    rw [hUinner (hmem _ (pow_ne_zero _ (hc i)) (hSsource i))
      (hmem _ (pow_ne_zero _ (hc j)) (hSsource j))]
    exact orthonormal_iff_ite.mp d.orthonormal_source i j
  have hUtarget : Orthonormal ℂ (fun i : I ↦ U (d.target i)) := by
    refine orthonormal_iff_ite.mpr fun i j ↦ ?_
    rw [hUinner (hmem _ (pow_ne_zero _ (hc i)) (hStarget i))
      (hmem _ (pow_ne_zero _ (hc j)) (hStarget j))]
    exact orthonormal_iff_ite.mp d.orthonormal_target i j
  let dB : SingularExpansion B.val :=
    { coeff := d.coeff
      antitone_coeff := d.antitone_coeff
      tendsto_coeff := d.tendsto_coeff
      source := d.source
      target := fun i ↦ U (d.target i)
      orthonormal_source := d.orthonormal_source
      orthonormal_target := hUtarget
      hasSum_apply := fun x ↦ by
        rw [hB, mul_apply_eq_comp]
        simpa only [map_smul] using U.hasSum (d.hasSum_apply x) }
  let e : {n // d.coeff n ^ 2 ≠ 0} ≃ I :=
    Equiv.subtypeEquivRight fun n ↦ pow_ne_zero_iff (by decide : (2 : ℕ) ≠ 0)
  let dT : SingularExpansion T.val :=
    { coeff := fun n ↦ d.coeff n ^ 2
      antitone_coeff := fun _ _ h ↦ pow_le_pow_left' (d.antitone_coeff h) 2
      tendsto_coeff := by simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0)] using d.tendsto_coeff.pow 2
      source := d.source ∘ e
      target := fun i ↦ U (d.source (e i))
      orthonormal_source := d.orthonormal_source.comp e e.injective
      orthonormal_target := hUsource.comp e e.injective
      hasSum_apply := fun x ↦ by
        rw [← hUS' x, ← hCsq, mul_apply_eq_comp]
        let f (i : I) :=
          ((↑(d.coeff i ^ 2) : ℝ) * ⟪d.source i, x⟫_ℂ) • U (d.source i)
        change HasSum (f ∘ e) ((U.comp C.val) (C.val x))
        refine e.hasSum_iff.mpr (((U.comp C.val).hasSum (d.hasSum_apply x)).congr_fun fun i ↦ ?_)
        simp only [f, ContinuousLinearMap.comp_apply, map_smul, htarget, smul_smul, c,
          NNReal.coe_pow, Complex.ofReal_pow]
        congr 1
        ring }
  have hnumB (n : ℕ) : approximationNumber B.val n = approximationNumber C.val n :=
    (dB.coeff_eq_approximationNumber n).symm.trans (d.coeff_eq_approximationNumber n)
  have hnumT (n : ℕ) : approximationNumber T.val n = approximationNumber C.val n ^ 2 := by
    rw [← dT.coeff_eq_approximationNumber, ← d.coeff_eq_approximationNumber]
    exact NNReal.coe_pow _ _
  have hnumC (n : ℕ) : approximationNumber C.val n = Real.sqrt (approximationNumber T.val n) := by
    rw [hnumT, ← d.coeff_eq_approximationNumber, Real.sqrt_sq (NNReal.coe_nonneg _)]
  have hcomp : T.val = B.val.comp C.val := by
    change T.val = B.val * C.val
    rw [hB, mul_assoc, hCsq, hUS]
  refine ⟨B, C, hcomp, hC, fun n ↦ ⟨(hnumB n).trans (hnumC n), hnumC n⟩, ?_, ?_⟩
  · rw [← schattenNorm_one_eq_traceNorm]
    change ((∑' n, approximationNumber B.val n ^ (2 : ℝ)) ^ (1 / (2 : ℝ))) ^ 2 =
      (∑' n, approximationNumber T.val n ^ (1 : ℝ)) ^ (1 / (1 : ℝ))
    simp only [← Real.sqrt_eq_rpow, Real.rpow_two, Real.rpow_one, div_one, hnumB, hnumT]
    exact Real.sq_sqrt (tsum_nonneg fun _ ↦ sq_nonneg _)
  · rw [← schattenNorm_one_eq_traceNorm]
    change ((∑' n, approximationNumber C.val n ^ (2 : ℝ)) ^ (1 / (2 : ℝ))) ^ 2 =
      (∑' n, approximationNumber T.val n ^ (1 : ℝ)) ^ (1 / (1 : ℝ))
    simp only [← Real.sqrt_eq_rpow, Real.rpow_two, Real.rpow_one, div_one, hnumT]
    exact Real.sq_sqrt (tsum_nonneg fun _ ↦ sq_nonneg _)

/-- The adjoint integral operator has the conjugate kernel with its arguments reversed. -/
private theorem integralKernelOperator_adjoint (a : Lp ℂ 2 (μ.prod μ)) :
    ∃ c : Lp ℂ 2 (μ.prod μ), (c : X × X → ℂ) =ᵐ[μ.prod μ] (fun p ↦ conj (a p.swap)) ∧
      (integralKernelOperator μ c).val = (integralKernelOperator μ a).val.adjoint := by
  let swap := Measure.measurePreserving_swap (μ := μ) (ν := μ)
  have ha := (Lp.memLp a).comp_measurePreserving swap
  have hc : MemLp (fun p : X × X ↦ conj (a p.swap)) 2 (μ.prod μ) :=
    ha.congr_norm (Complex.continuous_conj.comp_aestronglyMeasurable
      ha.aestronglyMeasurable)
      (Eventually.of_forall fun p : X × X ↦ (Complex.norm_conj (a p.swap)).symm)
  let c := hc.toLp (fun p : X × X ↦ conj (a p.swap))
  refine ⟨c, hc.coeFn_toLp, ?_⟩
  apply ContinuousLinearMap.ext
  intro g
  apply ext_inner_right ℂ
  intro f
  -- Pair the two operators with arbitrary vectors and exchange the two integrations.
  rw [ContinuousLinearMap.adjoint_inner_left]
  simp only [L2.inner_def, RCLike.inner_apply]
  let F (p : X × X) := conj (g p.1) * (a p * f p.2)
  obtain ⟨K, hK, -⟩ := L2.exists_outerProduct f g
  have hF : Integrable F (μ.prod μ) := by
    refine ((Lp.memLp a).integrable_mul ((Lp.memLp K).comp_measurePreserving swap)).congr ?_
    filter_upwards [swap.quasiMeasurePreserving.ae hK] with p hp
    change a p * K p.swap = F p
    rw [hp, RCLike.inner_apply]
    dsimp [F]
    ring
  calc
    _ = ∫ y, ∫ x, F (x, y) ∂μ ∂μ := by
      apply integral_congr_ae
      filter_upwards [integralKernelOperator_apply μ c g,
        Measure.ae_ae_of_ae_prod hc.coeFn_toLp] with y hy hcy
      have hconj : conj (∫ x, c (y, x) * g x ∂μ) =
          ∫ x, conj (c (y, x) * g x) ∂μ :=
        (Complex.conjCLE.toContinuousLinearMap.integral_comp_comm hy.1).symm
      rw [hy.2, hconj, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [hcy] with x hx
      rw [hx, map_mul, Complex.conj_conj]
      dsimp [F]
      ring
    _ = ∫ x, ∫ y, F (x, y) ∂μ ∂μ :=
      (integral_prod_symm F hF).symm.trans (integral_prod F hF)
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [integralKernelOperator_apply μ a f] with x hx
      rw [hx.2, mul_comm, ← integral_const_mul]

omit [T2Space X] [BorelSpace X] [Measure.InnerRegular μ] in
/-- The conjugate of almost every row gives an L² vector whose inner product with
an input vector computes the kernel integral. -/
private theorem ae_exists_integralKernel_row (a : Lp ℂ 2 (μ.prod μ)) :
    ∀ᵐ x ∂μ, ∃ u : Lp ℂ 2 μ, (u : X → ℂ) =ᵐ[μ] (fun y ↦ conj (a (x, y))) ∧
      ∀ f : Lp ℂ 2 μ, ⟪u, f⟫_ℂ = ∫ y, a (x, y) * f y ∂μ := by
  filter_upwards [ae_memLp_integralKernel_row μ a] with x hx
  have hu := hx.congr_norm (Complex.continuous_conj.comp_aestronglyMeasurable
    hx.aestronglyMeasurable) (Eventually.of_forall fun y ↦ (Complex.norm_conj (a (x, y))).symm)
  refine ⟨hu.toLp _, hu.coeFn_toLp, fun f ↦ ?_⟩
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hu.coeFn_toLp] with y hy
  rw [RCLike.inner_apply, hy, Complex.conj_conj, mul_comm]

/-- A Hilbert basis of the separable section space has countably many vectors. -/
private theorem countable_hilbertBasis_lp {ι : Type*} (e : HilbertBasis ι ℂ (Lp ℂ 2 μ)) :
    Countable ι := by
  let : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  let : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by simp⟩
  refine Pairwise.countable_of_isOpen_disjoint (s := fun i ↦ Metric.ball (e i) (1 / 2))
    ?_ (fun _ ↦ Metric.isOpen_ball) (fun i ↦ ⟨e i, Metric.mem_ball_self (by norm_num)⟩)
  intro i j hij
  apply Metric.ball_disjoint_ball
  have hd : dist (e i) (e j) ^ 2 = 2 := by
    rw [dist_eq_norm, norm_sub_sq (𝕜 := ℂ), e.orthonormal.norm_eq_one i,
      e.orthonormal.norm_eq_one j, e.orthonormal.inner_eq_zero hij]
    norm_num
  nlinarith [dist_nonneg (x := e i) (y := e j)]

/-- Paper: §C.3.7, p. 922. The factorization formula with multiplier one gives the
trace of the composite of two Hilbert-Schmidt integral operators.
Deviation: Fubini writes the iterated integral as one product-space integral. -/
theorem hilbertTrace_integralKernelOperator_comp (a b : Lp ℂ 2 (μ.prod μ))
    (h : IsNuclearOperator
      ((integralKernelOperator μ a).val.comp (integralKernelOperator μ b).val)) :
    hilbertTrace ⟨(integralKernelOperator μ a).val.comp (integralKernelOperator μ b).val, h⟩ =
      ∫ p : X × X, a p * b p.swap ∂(μ.prod μ) := by
  obtain ⟨c, hc, hadj⟩ := integralKernelOperator_adjoint μ a
  let B := (integralKernelOperator μ b).val
  let C := (integralKernelOperator μ c).val
  let e := (exists_hilbertBasis (𝕜 := ℂ) (E := Lp ℂ 2 μ)).choose_spec.choose
  have := countable_hilbertBasis_lp μ e
  have hB := (mem_hilbertSchmidtOperators_iff_summable_basis e B).mp
    (integralKernelOperator μ b).property
  have hC := (mem_hilbertSchmidtOperators_iff_summable_basis e C).mp
    (integralKernelOperator μ c).property
  let d i (x : X) := ⟪C (e i) x, B (e i) x⟫_ℂ
  have hInt (i : _) : Integrable (d i) μ := L2.integrable_inner _ _
  have hNorm : Summable fun i ↦ ∫ x, ‖d i x‖ ∂μ := by
    refine ((hB.add hC).div_const 2).of_nonneg_of_le
      (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun i ↦ ?_
    have hbound := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
      (by simpa using Lp.memLp (B (e i))) (by simpa using Lp.memLp (C (e i)))
    simp only [← Real.sqrt_eq_rpow, Real.rpow_two, L2.integral_sq_norm (𝕜 := ℂ),
      Real.sqrt_sq (norm_nonneg _)] at hbound
    simp only [d, RCLike.inner_apply, norm_mul, Complex.norm_conj]
    exact hbound.trans ((le_div_iff₀ (by norm_num)).2 (by
      linarith only [two_mul_le_add_sq ‖B (e i)‖ ‖C (e i)‖]))
  have hdiag : (fun x ↦ ∑' i, d i x) =ᵐ[μ] (fun x ↦ ∫ y, b (x, y) * a (y, x) ∂μ) := by
    filter_upwards [ae_exists_integralKernel_row μ b, ae_exists_integralKernel_row μ c,
      Measure.ae_ae_of_ae_prod hc,
      ae_all_iff.2 fun i ↦ integralKernelOperator_apply μ b (e i),
      ae_all_iff.2 fun i ↦ integralKernelOperator_apply μ c (e i)] with
      x hbx hcx hswap hBe hCe
    obtain ⟨u, hu, hu_inner⟩ := hbx
    obtain ⟨v, hv, hv_inner⟩ := hcx
    calc
      _ = ⟪u, v⟫_ℂ := by
        refine ((e.hasSum_inner_mul_inner u v).congr_fun fun i ↦ ?_).tsum_eq
        have hBi : B (e i) x = ⟪u, e i⟫_ℂ := (hBe i).2.trans (hu_inner (e i)).symm
        have hCi : C (e i) x = ⟪v, e i⟫_ℂ := (hCe i).2.trans (hv_inner (e i)).symm
        rw [show d i x = ⟪C (e i) x, B (e i) x⟫_ℂ from rfl, RCLike.inner_apply,
          hBi, hCi, inner_conj_symm]
      _ = _ := by
        rw [L2.inner_def]
        apply integral_congr_ae
        filter_upwards [hu, hv, hswap] with y hyu hyv hcy
        rw [RCLike.inner_apply, hyu, hyv, hcy, Complex.conj_conj, Complex.conj_conj, mul_comm]
        rfl
  change (∑' i, ⟪e i, (integralKernelOperator μ a).val (B (e i))⟫_ℂ) = _
  calc
    _ = ∑' i, ⟪C (e i), B (e i)⟫_ℂ := tsum_congr fun i ↦ by
      rw [← ContinuousLinearMap.adjoint_inner_left, ← hadj]
    _ = ∫ x, ∑' i, d i x ∂μ := by
      simpa only [d, L2.inner_def] using (hasSum_integral_of_summable_integral_norm hInt hNorm).tsum_eq
    _ = ∫ p : X × X, b p * a p.swap ∂(μ.prod μ) :=
      (integral_congr_ae hdiag).trans (integral_prod _ (integrable_integralKernel_mul_swap μ b a)).symm
    _ = _ := by
      simpa only [Prod.swap_swap, mul_comm] using
        (integral_prod_swap (μ := μ) (ν := μ) (fun p : X × X ↦ a p * b p.swap))

/-- Paper: §C.3.7, p. 922. A nuclear integral operator has
Hilbert-Schmidt factors whose kernel convolution represents the original kernel.
The convolution is defined almost everywhere on the diagonal, where it is
integrable and computes the trace. -/
theorem exists_integralKernel_factorization (k : Lp ℂ 2 (μ.prod μ))
    (hT : IsNuclearOperator (integralKernelOperator μ k).val) :
    ∃ a b : Lp ℂ 2 (μ.prod μ),
      (integralKernelOperator μ k).val =
        (integralKernelOperator μ a).val.comp (integralKernelOperator μ b).val ∧
      let integrand (p : X × X) (z : X) := a (p.1, z) * b (z, p.2)
      let smoothened (p : X × X) := ∫ z, integrand p z ∂μ
      (∀ᵐ p ∂(μ.prod μ), Integrable (integrand p) μ ∧ smoothened p = k p) ∧
        (∀ᵐ x ∂μ, Integrable (integrand (x, x)) μ) ∧
        Integrable (fun x ↦ smoothened (x, x)) μ ∧
        hilbertTrace ⟨(integralKernelOperator μ k).val, hT⟩ =
          ∫ x, smoothened (x, x) ∂μ := by
  obtain ⟨A, B, hcomp⟩ :=
    exists_hilbertSchmidt_factorization (integralKernelOperator μ k).val hT
  obtain ⟨a, rfl⟩ := (bijective_integralKernelOperator μ).surjective A
  obtain ⟨b, rfl⟩ := (bijective_integralKernelOperator μ).surjective B
  obtain ⟨hc, hint⟩ := memLp_integralKernel_convolution μ a b
  have hkernel : hc.toLp _ = k := by
    apply (bijective_integralKernelOperator μ).injective
    exact Subtype.ext ((integralKernelOperator_convolution μ a b hc).trans hcomp.symm)
  have hdiag := integrable_integralKernel_mul_swap μ a b
  refine ⟨a, b, hcomp, ?_, hdiag.prod_right_ae, hdiag.integral_prod_left, ?_⟩
  · have hcoe := hc.coeFn_toLp
    rw [hkernel] at hcoe
    filter_upwards [hint, hcoe] with p h₁ h₂
    exact ⟨h₁, h₂.symm⟩
  · have hnuc : IsNuclearOperator
        ((integralKernelOperator μ a).val.comp (integralKernelOperator μ b).val) := hcomp ▸ hT
    have htrace : (⟨(integralKernelOperator μ k).val, hT⟩ : nuclearEndomorphisms (Lp ℂ 2 μ)) =
        ⟨(integralKernelOperator μ a).val.comp (integralKernelOperator μ b).val, hnuc⟩ :=
      Subtype.ext hcomp
    rw [htrace, hilbertTrace_integralKernelOperator_comp]
    exact integral_prod _ hdiag

/-- The conjugated rows of a square-integrable kernel form a square-integrable
function with values in the section Hilbert space. -/
private theorem exists_memLp_conj_rows (a : Lp ℂ 2 (μ.prod μ)) :
    ∃ u : X → Lp ℂ 2 μ, MemLp u 2 μ ∧
      ∀ᵐ x ∂μ, (u x : X → ℂ) =ᵐ[μ] fun z ↦ conj (a (x, z)) := by
  classical
  let u (x : X) : Lp ℂ 2 μ :=
    if h : ∃ f : Lp ℂ 2 μ, (f : X → ℂ) =ᵐ[μ] (fun z ↦ conj (a (x, z))) ∧
        ∀ g : Lp ℂ 2 μ, ⟪f, g⟫_ℂ = ∫ z, a (x, z) * g z ∂μ
    then h.choose else 0
  have hu : ∀ᵐ x ∂μ, (u x : X → ℂ) =ᵐ[μ] (fun z ↦ conj (a (x, z))) ∧
      ∀ g : Lp ℂ 2 μ, ⟪u x, g⟫_ℂ = ∫ z, a (x, z) * g z ∂μ := by
    filter_upwards [ae_exists_integralKernel_row μ a] with x hx
    simpa only [u, dite_eq_left hx] using hx.choose_spec
  obtain ⟨ι, e, -⟩ := exists_hilbertBasis (𝕜 := ℂ) (E := Lp ℂ 2 μ)
  have : Countable ι := countable_hilbertBasis_lp μ e
  let c (i : ι) (x : X) := conj ((integralKernelOperator μ a).val (e i) x)
  have hc (i : ι) : AEStronglyMeasurable (c i) μ :=
    Complex.continuous_conj.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)
  have hmeas : AEStronglyMeasurable u μ := by
    refine aestronglyMeasurable_of_tendsto_ae (atTop : Filter (Finset ι))
      (f := fun J x ↦ ∑ i ∈ J, c i x • e i) (fun J ↦ ?_) ?_
    · exact Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦ (hc i).smul_const (e i)
    · filter_upwards [hu, ae_all_iff.2 fun i ↦ integralKernelOperator_apply μ a (e i)]
        with x hx he
      refine (e.hasSum_repr (u x)).congr_fun fun i ↦ ?_
      dsimp only [c]
      rw [e.repr_apply_apply, (he i).2, ← hx.2 (e i), inner_conj_symm]
  refine ⟨u, (memLp_two_iff_integrable_sq_norm hmeas).2 ?_, hu.mono fun _ hx ↦ hx.1⟩
  have ha₂ := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable a)).1 (Lp.memLp a)
  apply ha₂.integral_prod_left.congr
  filter_upwards [hu] with x hx
  rw [← L2.integral_sq_norm (𝕜 := ℂ)]
  apply integral_congr_ae
  filter_upwards [hx.1] with z hz
  rw [hz, Complex.norm_conj]

/-- Paper: §C.3.7, p. 922. For every Hilbert-Schmidt factorization, the diagonal
convolution exists absolutely almost everywhere and gives the limit of the
partition averages there. -/
theorem ae_tendsto_diagonalAverage_of_factorization (P : KernelAveragingPartition μ)
    (k a b : Lp ℂ 2 (μ.prod μ))
    (hcomp : (integralKernelOperator μ k).val =
      (integralKernelOperator μ a).val.comp (integralKernelOperator μ b).val) :
    ∀ᵐ x ∂μ, Integrable (fun z ↦ a (x, z) * b (z, x)) μ ∧
      Tendsto (fun n ↦ P.diagonalAverage k n x) atTop
        (𝓝 (∫ z, a (x, z) * b (z, x) ∂μ)) := by
  let : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  let : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by simp⟩
  have ha' : MemLp (fun p ↦ conj (a p)) 2 (μ.prod μ) :=
    (Lp.memLp a).congr_norm
      (Complex.continuous_conj.comp_aestronglyMeasurable (Lp.aestronglyMeasurable a))
      (Eventually.of_forall fun p ↦ (Complex.norm_conj (a p)).symm)
  let A := ha'.toLp _
  let swap := Measure.measurePreserving_swap (μ := μ) (ν := μ)
  let B := Lp.compMeasurePreserving Prod.swap swap b
  obtain ⟨u, hu, hu'⟩ := exists_memLp_conj_rows μ A
  obtain ⟨v, hv, hv'⟩ := exists_memLp_conj_rows μ B
  have hua : ∀ᵐ r ∂μ, (u r : X → ℂ) =ᵐ[μ] fun z ↦ a (r, z) := by
    filter_upwards [hu', Measure.ae_ae_of_ae_prod ha'.coeFn_toLp] with r hr hA
    filter_upwards [hr, hA] with z hz hAz
    change A (r, z) = conj (a (r, z)) at hAz
    rw [hz, hAz, Complex.conj_conj]
  have hvb : ∀ᵐ t ∂μ, (v t : X → ℂ) =ᵐ[μ] fun z ↦ conj (b (z, t)) := by
    filter_upwards [hv', Measure.ae_ae_of_ae_prod (Lp.coeFn_compMeasurePreserving b swap)]
      with t ht hB
    filter_upwards [ht, hB] with z hz hBz
    change B (t, z) = b (z, t) at hBz
    rw [hz, hBz]
  have hpair (r t : X) (hr : (u r : X → ℂ) =ᵐ[μ] fun z ↦ a (r, z))
      (ht : (v t : X → ℂ) =ᵐ[μ] fun z ↦ conj (b (z, t))) :
      ⟪v t, u r⟫_ℂ = ∫ z, a (r, z) * b (z, t) ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hr, ht] with z hz hw
    rw [RCLike.inner_apply, hz, hw, Complex.conj_conj]
  obtain ⟨hc, -⟩ := memLp_integralKernel_convolution μ a b
  have hkernel : hc.toLp _ = k := (bijective_integralKernelOperator μ).injective
    (Subtype.ext ((integralKernelOperator_convolution μ a b hc).trans hcomp.symm))
  have hk := hc.coeFn_toLp
  rw [hkernel] at hk
  have hk' : (k : X × X → ℂ) =ᵐ[μ.prod μ] fun p ↦ ⟪v p.2, u p.1⟫_ℂ := by
    filter_upwards [hk, Measure.quasiMeasurePreserving_fst.ae hua,
      Measure.quasiMeasurePreserving_snd.ae hvb] with p hp hr ht
    exact hp.trans (hpair p.1 p.2 hr ht).symm
  filter_upwards [(integrable_integralKernel_mul_swap μ a b).prod_right_ae, hua, hvb,
    P.ae_tendsto_setAverage_of_memLp hu, P.ae_tendsto_setAverage_of_memLp hv]
    with x hx hux hvx hlimu hlimv
  refine ⟨hx, ?_⟩
  rw [← hpair x x hux hvx]
  exact (hlimv.inner hlimu).congr fun n ↦ (diagonalAverage_eq_inner_setAverage μ hu hv hk' P n x).symm

/-- Paper: §C.3.7, p. 922. The diagonal convolution of any two square-integrable
kernels is integrable, with its L¹ norm bounded by the product of the kernel norms. -/
theorem integral_norm_diagonalConvolution_le (a b : Lp ℂ 2 (μ.prod μ)) :
    let d (x : X) := ∫ z, a (x, z) * b (z, x) ∂μ
    Integrable d μ ∧ (∫ x, ‖d x‖ ∂μ) ≤ ‖a‖ * ‖b‖ := by
  intro d
  have hint := integrable_integralKernel_mul_swap μ a b
  refine ⟨hint.integral_prod_left, ?_⟩
  let swap := Measure.measurePreserving_swap (μ := μ) (ν := μ)
  have hb : MemLp (fun p : X × X ↦ b p.swap) 2 (μ.prod μ) :=
    (Lp.memLp b).comp_measurePreserving swap
  calc
    _ ≤ ∫ x, ∫ z, ‖a (x, z) * b (z, x)‖ ∂μ ∂μ :=
      integral_mono hint.integral_prod_left.norm hint.norm.integral_prod_left
        (fun x ↦ norm_integral_le_integral_norm _)
    _ = ∫ p : X × X, ‖a p * b p.swap‖ ∂(μ.prod μ) := (integral_prod _ hint.norm).symm
    _ = ∫ p : X × X, ‖a p‖ * ‖b p.swap‖ ∂(μ.prod μ) := by simp only [norm_mul]
    _ ≤ _ := by
      have h := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
        (by simpa using Lp.memLp a) (by simpa using hb)
      have hb₂ : (∫ p : X × X, ‖b p.swap‖ ^ 2 ∂(μ.prod μ)) = ‖b‖ ^ 2 :=
        (integral_prod_swap (μ := μ) (ν := μ) (fun p : X × X ↦ ‖b p‖ ^ 2)).trans
          (L2.integral_sq_norm (𝕜 := ℂ) b)
      simpa only [← Real.sqrt_eq_rpow, Real.rpow_two, L2.integral_sq_norm (𝕜 := ℂ) a, hb₂,
        Real.sqrt_sq (norm_nonneg _)] using h

end RiemannMasullo
