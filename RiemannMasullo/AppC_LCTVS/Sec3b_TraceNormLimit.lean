module

public import RiemannMasullo.AppC_LCTVS.Sec3a_part2
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-! # Trace-norm convergence of sums and products -/

@[expose] public noncomputable section

open Filter
open scoped Topology

namespace RiemannMasullo

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem nuclear_approximationNumber_nonneg (T : H →L[ℂ] H) (n : ℕ) :
    0 ≤ approximationNumber T n :=
  Real.sInf_nonneg (by rintro _ ⟨S, _, rfl⟩; exact norm_nonneg _)

private theorem traceNorm_eq_tsum_approximationNumber (A : nuclearEndomorphisms H) :
    traceNorm A = ∑' n, approximationNumber A.val n := by
  rw [← schattenNorm_one_eq_traceNorm]
  simp only [schattenNorm, one_div_one, Real.rpow_one]

/-- Trace-norm convergence of nuclear endomorphisms gives convergence of their
Hilbert traces. -/
theorem tendsto_hilbertTrace_of_traceNorm_sub {ι : Type*} {l : Filter ι}
    (T : ι → nuclearEndomorphisms H) (S : nuclearEndomorphisms H)
    (h : Tendsto (fun i ↦ traceNorm (T i - S)) l (𝓝 0)) :
    Tendsto (fun i ↦ hilbertTrace (T i)) l (𝓝 (hilbertTrace S)) := by
  obtain ⟨tr, htr⟩ := hilbertTrace_linear (H := H)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simp only [← htr, ← map_sub]
  simp only [htr]
  exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_hilbertTrace_le _) h

private theorem nuclear_opNorm_le_traceNorm (A : nuclearEndomorphisms H) :
    ‖A.val‖ ≤ traceNorm A := by
  have hT := (mem_traceClassOperators_iff_isNuclearOperator A.val).mpr A.property
  have hs : Summable (approximationNumber A.val) := by simpa only [Real.rpow_one] using hT.2
  rw [traceNorm_eq_tsum_approximationNumber, ← approximationNumber_zero_eq_opNorm A.val hT.1]
  exact hs.le_tsum 0 fun n _ ↦ nuclear_approximationNumber_nonneg A.val n

/-- Trace-norm convergence also gives operator-norm convergence of the
underlying bounded endomorphisms. -/
theorem tendsto_nuclear_val_of_traceNorm_sub {ι : Type*} {l : Filter ι}
    (T : ι → nuclearEndomorphisms H) (S : nuclearEndomorphisms H)
    (h : Tendsto (fun i ↦ traceNorm (T i - S)) l (𝓝 0)) :
    Tendsto (fun i ↦ (T i).val) l (𝓝 S.val) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun i ↦ nuclear_opNorm_le_traceNorm (T i - S)) h

/-- Left multiplication by a bounded operator, acting on nuclear endomorphisms. -/
def leftMulNuclearEndomorphism (R : H →L[ℂ] H) (A : nuclearEndomorphisms H) :
    nuclearEndomorphisms H :=
  ⟨R * A.val, mul_mem_nuclearEndomorphisms_left R A⟩

/-- A bounded factor converging in operator norm can be paired with a nuclear
factor converging in trace norm. -/
theorem tendsto_traceNorm_leftMulNuclearEndomorphism {ι : Type*} {l : Filter ι}
    (R : ι → H →L[ℂ] H) (Rlim : H →L[ℂ] H)
    (A : ι → nuclearEndomorphisms H) (Alim : nuclearEndomorphisms H)
    (hR : Tendsto R l (𝓝 Rlim))
    (hA : Tendsto (fun i ↦ traceNorm (A i - Alim)) l (𝓝 0)) :
    Tendsto (fun i ↦ traceNorm (leftMulNuclearEndomorphism (R i) (A i) -
      leftMulNuclearEndomorphism Rlim Alim)) l (𝓝 0) := by
  let : Norm (nuclearEndomorphisms H) := ⟨traceNorm⟩
  have hR' := tendsto_iff_norm_sub_tendsto_zero.mp hR
  have hBound : ∀ᶠ i in l, ‖R i‖ ≤ ‖Rlim‖ + 1 := by
    filter_upwards [hR'.eventually_lt_const zero_lt_one] with i hi
    calc
      ‖R i‖ = ‖(R i - Rlim) + Rlim‖ := by rw [sub_add_cancel]
      _ ≤ ‖R i - Rlim‖ + ‖Rlim‖ := norm_add_le _ _
      _ ≤ ‖Rlim‖ + 1 := by linarith
  have hsplit (i : ι) :
      leftMulNuclearEndomorphism (R i) (A i) - leftMulNuclearEndomorphism Rlim Alim =
        leftMulNuclearEndomorphism (R i) (A i - Alim) +
        leftMulNuclearEndomorphism (R i - Rlim) Alim := by
    apply Subtype.ext
    change R i * (A i).val - Rlim * Alim.val =
      R i * ((A i).val - Alim.val) + (R i - Rlim) * Alim.val
    rw [mul_sub, sub_mul]
    abel
  have hmajor : Tendsto
      (fun i ↦ (‖Rlim‖ + 1) * traceNorm (A i - Alim) + ‖R i - Rlim‖ * traceNorm Alim)
      l (𝓝 0) := by
    simpa only [mul_zero, zero_mul, add_zero] using
      (hA.const_mul (‖Rlim‖ + 1)).add (hR'.mul_const (traceNorm Alim))
  apply squeeze_zero' _ _ hmajor
  · exact .of_forall fun _ ↦ (traceNorm_normedSpaceCore (H := H)).norm_nonneg _
  · filter_upwards [hBound] with i hi
    rw [hsplit]
    exact (((traceNorm_normedSpaceCore (H := H)).norm_triangle _ _).trans
      (add_le_add (traceNorm_mul_left_le (R i) (A i - Alim))
        (traceNorm_mul_left_le (R i - Rlim) Alim))).trans
      (add_le_add (mul_le_mul_of_nonneg_right hi
        ((traceNorm_normedSpaceCore (H := H)).norm_nonneg _)) le_rfl)

/-- Summable trace norms make the operator sum nuclear and give trace-norm
convergence of the finite partial sums. -/
theorem exists_nuclear_sum_traceNorm_limit (A : ℕ → nuclearEndomorphisms H)
    (hA : Summable fun j ↦ traceNorm (A j)) :
    ∃ S : nuclearEndomorphisms H, S.val = (∑' j, (A j).val) ∧
      Tendsto (fun n ↦ traceNorm ((∑ j ∈ Finset.range n, A j) - S)) atTop (𝓝 0) := by
  have hOp : Summable (fun j ↦ (A j).val) :=
    (hA.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun j ↦ nuclear_opNorm_le_traceNorm (A j)).of_norm
  let W := fun n : ℕ ↦ (Finset.range n : Set ℕ)
  have hW (j : ℕ) : ∀ᶠ n in atTop, j ∈ W n :=
    (eventually_gt_atTop j).mono fun _ hj ↦ Finset.mem_range.mpr hj
  obtain ⟨hS, hK, _, hlim⟩ := traceNorm_tendsto_of_hasSum_subseries A _
    hOp.hasSum (fun j ↦ traceNorm (A j)) hA (fun _ ↦ le_rfl) W atTop hW
  let S : nuclearEndomorphisms H := ⟨_, hS⟩
  refine ⟨S, rfl, hlim.congr fun n ↦ ?_⟩
  have he : (⟨∑' j : W n, (A j.val).val, hK n⟩ : nuclearEndomorphisms H) =
      ∑ j ∈ Finset.range n, A j := by
    apply Subtype.ext
    change (∑' j : (Finset.range n : Set ℕ), (A j.val).val) = _
    rw [Submodule.coe_sum]
    exact Finset.tsum_subtype' (Finset.range n) (fun j : ℕ ↦ (A j).val)
  let : Norm (nuclearEndomorphisms H) := ⟨traceNorm⟩
  rw [he]
  let Sn := ∑ j ∈ Finset.range n, A j
  change traceNorm (S - Sn) = traceNorm (Sn - S)
  have hneg : S - Sn = (-1 : ℂ) • (Sn - S) := by rw [neg_smul, one_smul, neg_sub]
  rw [hneg]
  simpa only [norm_neg, norm_one, one_mul] using
    (traceNorm_normedSpaceCore (H := H)).norm_smul (-1 : ℂ) (Sn - S)

end RiemannMasullo
