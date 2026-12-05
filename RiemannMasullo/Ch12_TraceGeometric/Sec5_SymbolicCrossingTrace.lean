module

public import RiemannMasullo.Ch10_TraceSpectral.Sec4a

/-! # Moving a cutoff commutator across the trace pairing

The arithmetic factor may be kept symbolic at each finite truncation. This
reduces its contribution to the trace norm of the commutator of the cutoff
with the nuclear probe, times the operator norm of the arithmetic factor.
-/

public section

open Filter
open scoped TensorProduct Topology

namespace RiemannMasullo.Chapter12

set_option quotPrecheck false

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

local notation "left(" A ", " B ")" =>
  (⟨A * (B : nuclearEndomorphisms H).val, mul_mem_nuclearEndomorphisms_left A B⟩ :
    nuclearEndomorphisms H)
local notation "right(" B ", " A ")" =>
  (⟨(B : nuclearEndomorphisms H).val * A, mul_mem_nuclearEndomorphisms_right A B⟩ :
    nuclearEndomorphisms H)

/-- Cyclicity moves the cutoff commutator from the bounded shift to the
nuclear probe. Both identities use the same bounded shift. -/
theorem hilbertTrace_move_cutoff_commutator
    (B : nuclearEndomorphisms H) (P U : H →L[ℂ] H) :
    hilbertTrace (right(B, P * U - U * P)) =
      hilbertTrace (right(right(B, P) - left(P, B), U)) := by
  let V := right(right(B, P), U)
  let W := right(right(B, U), P)
  let Z := right(left(P, B), U)
  have hleft : right(B, P * U - U * P) = V - W := by
    apply Subtype.ext
    change B.val * (P * U - U * P) = (B.val * P) * U - (B.val * U) * P
    simp only [mul_sub, mul_assoc]
  have hright : right(right(B, P) - left(P, B), U) = V - Z := by
    apply Subtype.ext
    change (B.val * P - P * B.val) * U = (B.val * P) * U - (P * B.val) * U
    rw [sub_mul]
  have hcycle : hilbertTrace W = hilbertTrace Z := by
    have h := (spectralRestriction_cyclic P (right(B, U))).symm
    have heq : left(P, right(B, U)) = Z := Subtype.ext (mul_assoc P B.val U).symm
    exact h.trans (congrArg hilbertTrace heq)
  obtain ⟨tr, htr⟩ := hilbertTrace_linear (H := H)
  rw [hleft, hright, ← htr _, ← htr _, map_sub, map_sub, htr W, htr Z, hcycle]

/-- A bound on the shifted trace requires only the operator norm of the
symbolic shift and the trace norm of the nuclear cutoff commutator. -/
theorem norm_hilbertTrace_cutoff_commutator_le
    (B : nuclearEndomorphisms H) (P U : H →L[ℂ] H) :
    ‖hilbertTrace (right(B, P * U - U * P))‖ ≤
      ‖U‖ * traceNorm (right(B, P) - left(P, B)) := by
  rw [hilbertTrace_move_cutoff_commutator]
  exact (norm_hilbertTrace_le _).trans (traceNorm_mul_right_le U _)

/-- Trace bounds on the two smoothed products control a cutoff crossing.
Cyclicity places the cutoff outside both products, so its operator norm
suffices even when the transition of the cutoff is sharp. -/
theorem norm_hilbertTrace_cutoff_commutator_le_two_sided
    (B : nuclearEndomorphisms H) (P U : H →L[ℂ] H) :
    ‖hilbertTrace (right(B, P * U - U * P))‖ ≤
      ‖P‖ * (traceNorm (left(U, B)) + traceNorm (right(B, U))) := by
  let V := right(right(B, P), U)
  let W := right(right(B, U), P)
  let Z := right(left(U, B), P)
  have hsplit : right(B, P * U - U * P) = V - W := by
    apply Subtype.ext
    change B.val * (P * U - U * P) = (B.val * P) * U - (B.val * U) * P
    simp only [mul_sub, mul_assoc]
  have hcycle : hilbertTrace V = hilbertTrace Z := by
    have h := (spectralRestriction_cyclic U (right(B, P))).symm
    have heq : left(U, right(B, P)) = Z := Subtype.ext (mul_assoc U B.val P).symm
    exact h.trans (congrArg hilbertTrace heq)
  obtain ⟨tr, htr⟩ := hilbertTrace_linear (H := H)
  have htrace : hilbertTrace (right(B, P * U - U * P)) =
      hilbertTrace Z - hilbertTrace W := by
    rw [hsplit, ← htr _, map_sub, htr V, htr W, hcycle]
  rw [htrace]
  calc
    _ ≤ ‖hilbertTrace Z‖ + ‖hilbertTrace W‖ := norm_sub_le _ _
    _ ≤ ‖P‖ * traceNorm (left(U, B)) + ‖P‖ * traceNorm (right(B, U)) :=
      add_le_add
        ((norm_hilbertTrace_le Z).trans (traceNorm_mul_right_le P (left(U, B))))
        ((norm_hilbertTrace_le W).trans (traceNorm_mul_right_le P (right(B, U))))
    _ = _ := (mul_add _ _ _).symm

/-- Rotating a bounded factor through a cutoff trace leaves exactly the
cutoff commutator against the original nuclear factor. -/
theorem hilbertTrace_cutoff_rotate_factor
    (B : nuclearEndomorphisms H) (P A : H →L[ℂ] H) :
    hilbertTrace (left(P, left(A, B))) - hilbertTrace (left(P, right(B, A))) =
      hilbertTrace (left(P * A - A * P, B)) := by
  have hcycle : hilbertTrace (left(P, right(B, A))) =
      hilbertTrace (left(A, left(P, B))) := by
    have hprod : left(P, right(B, A)) = right(left(P, B), A) :=
      Subtype.ext (mul_assoc P B.val A).symm
    rw [hprod]
    exact (spectralRestriction_cyclic A (left(P, B))).symm
  have hsplit : left(P * A - A * P, B) =
      left(P, left(A, B)) - left(A, left(P, B)) := by
    apply Subtype.ext
    change (P * A - A * P) * B.val = P * (A * B.val) - A * (P * B.val)
    simp only [sub_mul, mul_assoc]
  rw [hcycle, hsplit]
  obtain ⟨tr, htr⟩ := hilbertTrace_linear (H := H)
  simpa only [htr] using (map_sub tr (left(P, left(A, B))) (left(A, left(P, B)))).symm

private theorem nonnegTraceNorm (T : nuclearEndomorphisms H) : 0 ≤ traceNorm T := by
  let : Norm (nuclearEndomorphisms H) := ⟨traceNorm⟩
  exact (traceNorm_normedSpaceCore (H := H)).toCore.norm_nonneg T

private theorem finiteDimensional_tensor_range
    (z : StrongDual ℂ H ⊗[ℂ] H) :
    FiniteDimensional ℂ (tensorToFiniteRank z).toLinearMap.range := by
  induction z using TensorProduct.inductionOn with
  | tmul φ y =>
    let _ := FiniteDimensional.span_of_finite ℂ (Set.finite_singleton y)
    apply Submodule.finiteDimensional_of_le (S₂ := ℂ ∙ y)
    rintro _ ⟨x, rfl⟩
    exact Submodule.mem_span_singleton.mpr ⟨φ x, (tensorToFiniteRank_tmul φ y x).symm⟩
  | add z w hz hw =>
    let _ : FiniteDimensional ℂ (tensorToFiniteRank z).toLinearMap.range := hz
    let _ : FiniteDimensional ℂ (tensorToFiniteRank w).toLinearMap.range := hw
    rw [map_add, ContinuousLinearMap.toLinearMap_add]
    exact Submodule.finiteDimensional_of_le (LinearMap.range_add_le _ _)

private theorem traceNorm_strongly_null_mul
    {ι : Type*} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    (A : ι → H →L[ℂ] H) (hA : ∀ v, Tendsto (fun R ↦ A R v) atTop (𝓝 0))
    (a : ℝ) (ha : 0 ≤ a) (hbound : ∀ R, ‖A R‖ ≤ a)
    (T : nuclearEndomorphisms H) :
    Tendsto (fun R ↦ traceNorm (left(A R, T))) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  have hpos : 0 < 2 * (a + 1) := by positivity
  obtain ⟨z, hz⟩ := exists_tensorToFiniteRank_traceNorm_sub_lt T (div_pos hε hpos)
  let F : nuclearEndomorphisms H :=
    ⟨tensorToFiniteRank z, tensorToFiniteRank_mem_nuclearEndomorphisms z⟩
  obtain ⟨_, hF⟩ := tendsto_traceNorm_mul_finiteRank A hA F.val (finiteDimensional_tensor_range z)
  have hF' : Tendsto (fun R ↦ traceNorm (left(A R, F))) atTop (𝓝 0) := hF
  filter_upwards [hF'.eventually_lt_const (half_pos hε)] with R hR
  have hs : left(A R, T) = left(A R, T - F) + left(A R, F) := by
    apply Subtype.ext
    simp [mul_sub]
  have ht : traceNorm (left(A R, T - F)) ≤ (a + 1) * traceNorm (T - F) :=
    (traceNorm_mul_left_le (A R) (T - F)).trans
      (mul_le_mul_of_nonneg_right ((hbound R).trans (by linarith)) (nonnegTraceNorm _))
  have hh : (a + 1) * traceNorm (T - F) < ε / 2 := by
    change traceNorm (T - F) < ε / (2 * (a + 1)) at hz
    have hh' := (lt_div_iff₀ hpos).mp hz
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (nonnegTraceNorm _), hs]
  let : Norm (nuclearEndomorphisms H) := ⟨traceNorm⟩
  calc
    _ ≤ traceNorm (left(A R, T - F)) + traceNorm (left(A R, F)) :=
      (traceNorm_normedSpaceCore (H := H)).toCore.norm_triangle _ _
    _ < ε := (add_lt_add (ht.trans_lt hh) hR).trans_eq (add_halves ε)

/-- A strongly continuous family gives a continuous scalar observation
after multiplying a fixed nuclear operator and taking the Hilbert trace. -/
theorem continuous_hilbertTrace_mul_of_strong {X : Type*} [TopologicalSpace X]
    [FrechetUrysohnSpace X] (A : X → H →L[ℂ] H) (hA : ∀ v, Continuous (fun x ↦ A x v))
    (T : nuclearEndomorphisms H) :
    Continuous (fun x ↦ hilbertTrace (left(A x, T))) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply tendsto_nhds_iff_seq_tendsto.mpr
  intro u hu
  let D (n : ℕ) := A (u n) - A x
  have hD (v : H) : Tendsto (fun n ↦ D n v) atTop (𝓝 0) := by
    simpa only [D, sub_apply, Function.comp_def, sub_self] using
      (((hA v).tendsto x).comp hu).sub_const (A x v)
  obtain ⟨M, hM⟩ := banach_steinhaus (g := D) fun v ↦ by
    obtain ⟨c, hc⟩ := (Metric.isBounded_range_of_tendsto _ (hD v)).exists_norm_le
    exact ⟨c, fun n ↦ hc _ (Set.mem_range_self n)⟩
  have hlim := traceNorm_strongly_null_mul D hD M ((norm_nonneg _).trans (hM 0)) hM T
  obtain ⟨tr, htr⟩ := hilbertTrace_linear (H := H)
  have hd (n : ℕ) : hilbertTrace (left(A (u n), T)) - hilbertTrace (left(A x, T)) =
      hilbertTrace (left(D n, T)) := by
    have heq : left(D n, T) = left(A (u n), T) - left(A x, T) := Subtype.ext (sub_mul ..)
    rw [heq, ← htr (left(A (u n), T) - left(A x, T)), map_sub, htr, htr]
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ (congrArg norm (hd n)).le.trans
    (norm_hilbertTrace_le _)) hlim

/-- A fixed spectral term disappears from a crossing with expanding spatial cutoffs.
The reflected multiplier on the right may move with the cutoff. -/
theorem hilbertTrace_cutoff_crossing_spectral_tendsto_zero
    (P V : ℝ → H →L[ℂ] H) (U : H →L[ℂ] H) (T : nuclearEndomorphisms H)
    (hP : ∀ v, Tendsto (fun R ↦ P R v) atTop (𝓝 v))
    (hPbound : ∀ R, ‖P R‖ ≤ 1) (hV : ∀ R, ‖V R‖ ≤ 1) :
    Tendsto (fun R ↦ hilbertTrace (right(left(P R * U - U * P R, T), V R)))
      atTop (𝓝 0) := by
  let A (R : ℝ) := P R * U - U * P R
  have hA (v : H) : Tendsto (fun R ↦ A R v) atTop (𝓝 0) := by
    change Tendsto (fun R ↦ P R (U v) - U (P R v)) atTop (𝓝 0)
    simpa only [Function.comp_def, sub_self]
      using (hP (U v)).sub (U.continuous.continuousAt.tendsto.comp (hP v))
  have hAbound (R : ℝ) : ‖A R‖ ≤ 2 * ‖U‖ := by
    have hL : ‖P R * U‖ ≤ ‖U‖ :=
      (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (hPbound R))
    have hR : ‖U * P R‖ ≤ ‖U‖ :=
      (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (hPbound R))
    exact (norm_sub_le _ _).trans ((add_le_add hL hR).trans_eq (two_mul _).symm)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero (fun _ ↦ norm_nonneg _) (fun R ↦ ?_)
    (traceNorm_strongly_null_mul A hA _ (by positivity) hAbound T)
  exact (norm_hilbertTrace_le _).trans ((traceNorm_mul_right_le (V R) _).trans
    (mul_le_of_le_one_left (nonnegTraceNorm _) (hV R)))

/-- Adding a second expanding contractive cutoff preserves the trace of the fixed
nuclear term in the global diagonal. -/
theorem hilbertTrace_two_cutoffs_tendsto
    (P V : ℝ → H →L[ℂ] H) (T : nuclearEndomorphisms H)
    (hP : ∀ v, Tendsto (fun R ↦ P R v) atTop (𝓝 v))
    (hV : ∀ v, Tendsto (fun R ↦ V R v) atTop (𝓝 v))
    (hPb : ∀ R, ‖P R‖ ≤ 1) (hVb : ∀ R, ‖V R‖ ≤ 1) :
    Tendsto (fun R ↦ hilbertTrace (right(left(P R, T), V R))) atTop (𝓝 (hilbertTrace T)) := by
  let A (R : ℝ) := V R * P R - 1
  have hA (v : H) : Tendsto (fun R ↦ A R v) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hp := tendsto_iff_norm_sub_tendsto_zero.mp (hP v)
    have hv := tendsto_iff_norm_sub_tendsto_zero.mp (hV v)
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun R ↦ ?_) (by simpa using hp.add hv)
    have heq : A R v = V R (P R v - v) + (V R v - v) := by
      change V R (P R v) - v = _
      rw [map_sub]
      abel
    rw [heq]
    exact (norm_add_le _ _).trans (add_le_add
      (((V R).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (hVb R))) le_rfl)
  have hAb (R : ℝ) : ‖A R‖ ≤ 2 := by
    have hmul : ‖V R * P R‖ ≤ 1 := (norm_mul_le _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (hVb R)).trans (hPb R))
    have hid : ‖(1 : H →L[ℂ] H)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    exact (norm_sub_le _ _).trans (by linarith)
  have hlim := traceNorm_strongly_null_mul A hA 2 (by norm_num) hAb T
  obtain ⟨tr, htr⟩ := hilbertTrace_linear (H := H)
  have htrace (R : ℝ) :
      hilbertTrace (right(left(P R, T), V R)) - hilbertTrace T =
        hilbertTrace (left(A R, T)) := by
    have hcycle := (spectralRestriction_cyclic (V R) (left(P R, T))).symm
    have hprod : left(V R, left(P R, T)) = left(V R * P R, T) :=
      Subtype.ext (mul_assoc _ _ _).symm
    have hdiff : left(A R, T) = left(V R * P R, T) - T := by
      apply Subtype.ext
      simp [A, sub_mul]
    rw [hcycle, hprod, hdiff, ← htr _, ← htr _, ← htr _, map_sub]
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simp_rw [htrace]
  exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_hilbertTrace_le _) hlim

end RiemannMasullo.Chapter12
