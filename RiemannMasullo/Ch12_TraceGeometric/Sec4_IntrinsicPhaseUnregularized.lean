module

public import Mathlib.Analysis.Fourier.LpSpace
public import RiemannMasullo.Ch12_TraceGeometric.Sec4_IntrinsicPhaseCrossing
import RiemannMasullo.Ch12_TraceGeometric.Sec4_FourierObservationCutoff
public import RiemannMasullo.Ch12_TraceGeometric.Sec4_ReflectedPolarVector
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import RiemannMasullo.Ch10_TraceSpectral.Sec4a
import Mathlib.Tactic.NoncommRing
import RiemannMasullo.AppC_LCTVS.Sec3a_part2
public import RiemannMasullo.Ch12_TraceGeometric.Sec4_ActualFixedBandTraceClass
import RiemannMasullo.Ch12_TraceGeometric.Sec4_SameWitnessProjectionIntertwining
import RiemannMasullo.Ch12_TraceGeometric.Sec4_RightSupportedTraceCompression
import Mathlib.Tactic.Abel
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.MeasureTheory.Function.LpSpace.CompleteOfCompleteLp
import RiemannMasullo.ForMathlib.Analysis.Fourier.L2Phase
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.MeasureTheory.Function.Holder
import RiemannMasullo.ForMathlib.Analysis.SpecialFunctions.Gaussian.Schwartz
import Mathlib.Topology.Algebra.Order.Field
public import RiemannMasullo.ForMathlib.MeasureTheory.Function.L2Space.SupportProjection

/-! # The unregularized intrinsic Tate phase trace at order zero -/

open Filter Function IsDedekindDomain MeasureTheory NumberField Set
open scoped ENNReal NNReal SchwartzMap FourierTransform Topology

public noncomputable section

namespace RiemannMasullo

set_option quotPrecheck false

section CrossedStrong

open Filter
open scoped ComplexInnerProductSpace Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private def rightNuclear (N : nuclearEndomorphisms H) (A : H →L[ℂ] H) :
    nuclearEndomorphisms H :=
  ⟨N.val * A, mul_mem_nuclearEndomorphisms_right A N⟩

private def leftNuclear (A : H →L[ℂ] H) (N : nuclearEndomorphisms H) :
    nuclearEndomorphisms H :=
  ⟨A * N.val, mul_mem_nuclearEndomorphisms_left A N⟩

private theorem hilbertTrace_diagonalBlock_vanishes
    (N : nuclearEndomorphisms H) (E K : H →L[ℂ] H)
    (hN : E * N.val * E = 0) :
    hilbertTrace (rightNuclear N (E * K * E)) = 0 := by
  let A := rightNuclear N (E * K)
  have heq : rightNuclear N (E * K * E) = rightNuclear A E := by
    apply Subtype.ext
    change N.val * (E * K * E) = (N.val * (E * K)) * E
    exact (mul_assoc N.val (E * K) E).symm
  have hzero : leftNuclear E A = 0 := by
    apply Subtype.ext
    change E * (N.val * (E * K)) = 0
    rw [← mul_assoc, ← mul_assoc, hN, zero_mul]
  have hcyc : hilbertTrace (leftNuclear E A) = hilbertTrace (rightNuclear A E) :=
    spectralRestriction_cyclic E A
  obtain ⟨tr, htr⟩ := hilbertTrace_linear (H := H)
  rw [heq, ← hcyc, hzero, ← htr, map_zero]

/-- A nuclear factor with vanishing diagonal blocks only pairs with the
opposite-half-line blocks of the second factor. -/
private theorem hilbertTrace_mul_eq_offDiagonal
    (N : nuclearEndomorphisms H) (E K : H →L[ℂ] H)
    (h₁ : E * N.val * E = 0)
    (h₂ : (1 - E) * N.val * (1 - E) = 0) :
    hilbertTrace (rightNuclear N K) =
      hilbertTrace (rightNuclear N (E * K * (1 - E) + (1 - E) * K * E)) := by
  let Q : H →L[ℂ] H := 1 - E
  let crossed := rightNuclear N (E * K * Q + Q * K * E)
  let d₁ := rightNuclear N (E * K * E)
  let d₂ := rightNuclear N (Q * K * Q)
  have hwhole : rightNuclear N K = crossed + d₁ + d₂ := by
    apply Subtype.ext
    change N.val * K = N.val * (E * K * Q + Q * K * E) +
      N.val * (E * K * E) + N.val * (Q * K * Q)
    dsimp [Q]
    noncomm_ring
  obtain ⟨tr, htr⟩ := hilbertTrace_linear (H := H)
  have hd₁ : tr d₁ = 0 := (htr _).trans (hilbertTrace_diagonalBlock_vanishes N E K h₁)
  have hd₂ : tr d₂ = 0 := (htr _).trans (hilbertTrace_diagonalBlock_vanishes N Q K h₂)
  change hilbertTrace (rightNuclear N K) = hilbertTrace crossed
  rw [← htr, ← htr, hwhole, map_add, map_add, hd₁, hd₂, add_zero, add_zero]

/-- Left composition by a strongly convergent sequence approaching the identity
preserves the limiting scalar trace of a fixed nuclear endomorphism. -/
private theorem tendsto_hilbertTrace_mul_nuclear_of_strong_id
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : nuclearEndomorphisms H) (T : ℕ → H →L[ℂ] H)
    (hT : ∀ v, Tendsto (fun n ↦ T n v) atTop (𝓝 v)) :
    Tendsto (fun n ↦ hilbertTrace
      ⟨T n * A.val, mul_mem_nuclearEndomorphisms_left (T n) A⟩)
      atTop (𝓝 (hilbertTrace A)) := by
  let K : traceClassOperators H H :=
    ⟨A.val, (mem_traceClassOperators_iff_isNuclearOperator A.val).mpr A.property⟩
  let B (n : ℕ) : nuclearEndomorphisms H :=
    ⟨T n * A.val, mul_mem_nuclearEndomorphisms_left (T n) A⟩
  let I := ContinuousLinearMap.id ℂ H
  obtain ⟨hn, hI, hlim⟩ := tendsto_schattenNorm_comp_left K T I hT
  have hEq (n : ℕ) :
      schattenNorm ((⟨(T n).comp K.val, hn n⟩ : traceClassOperators H H) -
        ⟨I.comp K.val, hI⟩) = traceNorm (B n - A) := by
    rw [← schattenNorm_one_eq_traceNorm (B n - A)]
    apply congrArg schattenNorm
    apply Subtype.ext
    change (T n).comp A.val - I.comp A.val = T n * A.val - A.val
    rw [show I.comp A.val = A.val from ContinuousLinearMap.id_comp A.val]; rfl
  have hNorm : Tendsto (fun n ↦ traceNorm (B n - A)) atTop (𝓝 0) :=
    hlim.congr hEq
  obtain ⟨tr, htr⟩ := hilbertTrace_linear (H := H)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hNorm
  change ‖hilbertTrace (B n) - hilbertTrace A‖ ≤ _
  rw [← htr (B n), ← htr A, ← tr.map_sub, htr]
  exact norm_hilbertTrace_le _

/-- Pairing the opposite blocks of a regularized bounded operator with a
nuclear crossing converges to the full unregularized trace. -/
private theorem tendsto_hilbertTrace_mul_offDiagonal_of_strong_id
    (N : nuclearEndomorphisms H) (E U : H →L[ℂ] H)
    (h₁ : E * N.val * E = 0)
    (h₂ : (1 - E) * N.val * (1 - E) = 0)
    (T : ℕ → H →L[ℂ] H) (hT : ∀ v, Tendsto (fun n ↦ T n v) atTop (𝓝 v)) :
    let O n := E * (U * T n) * (1 - E) + (1 - E) * (U * T n) * E
    Tendsto (fun n ↦ hilbertTrace ⟨N.val * O n, mul_mem_nuclearEndomorphisms_right (O n) N⟩)
      atTop (𝓝 (hilbertTrace ⟨N.val * U, mul_mem_nuclearEndomorphisms_right U N⟩)) := by
  intro O
  let A := rightNuclear N U
  refine (tendsto_hilbertTrace_mul_nuclear_of_strong_id A T hT).congr fun n ↦ ?_
  have hcyc : hilbertTrace (leftNuclear (T n) A) = hilbertTrace (rightNuclear A (T n)) :=
    spectralRestriction_cyclic (T n) A
  have hAssoc : rightNuclear A (T n) = rightNuclear N (U * T n) := by
    apply Subtype.ext
    exact mul_assoc N.val U (T n)
  have hOff := hilbertTrace_mul_eq_offDiagonal N E (U * T n) h₁ h₂
  exact hcyc.trans ((congrArg hilbertTrace hAssoc).trans hOff)

end CrossedStrong

section HalflineNuclear

open Filter Function MeasureTheory Set
open scoped ENNReal

local notation "FlatL2" => Lp ℂ 2 (volume : Measure ℝ)
local notation "Op" => FlatL2 →L[ℂ] FlatL2

private theorem flatOrderZeroMeasure :
    intervalSobolevMeasure (volume : Measure ℝ) id 0 0 0 = volume := by
  have h (x : ℝ) : intervalSobolevDensity 0 0 0 x = 1 := by simp [intervalSobolevDensity]
  change volume.withDensity (fun x : ℝ ↦ ENNReal.ofReal (intervalSobolevDensity 0 0 0 x)) =
    volume
  simp only [h, ENNReal.ofReal_one]
  change volume.withDensity (1 : ℝ → ℝ≥0∞) = volume
  exact withDensity_one

private theorem exists_flat_restrictIci (a : ℝ) :
    let μ := (volume : Measure ℝ).restrict (Ici a)
    ∃ R : FlatL2 →L[ℂ] Lp ℂ 2 μ, ∀ v, (R v : ℝ → ℂ) =ᵐ[μ] (v : ℝ → ℂ) := by
  intro μ
  have hle : μ ≤ (volume : Measure ℝ) := Measure.restrict_le_self
  have h₁ : μ ≤ (1 : ℝ≥0∞) • (volume : Measure ℝ) := by
    simpa only [one_smul] using hle
  let R := Lp.LpToLpOfMeasureLeSMul (E := ℂ) (p := 2) ENNReal.one_ne_top h₁
  have hR (v : FlatL2) :=
    Lp.coeFn_LpToLpOfMeasureLeSMul (E := ℂ) ENNReal.one_ne_top h₁ v
  refine ⟨{ toFun := R, map_add' := R.map_add, map_smul' := ?_, cont := R.continuous }, hR⟩
  intro c v
  exact Lp.ext ((hR (c • v)).trans (EventuallyEq.trans (ae_mono hle (Lp.coeFn_smul c v))
    (((hR v).symm.fun_comp (c • ·)).trans (Lp.coeFn_smul c (R v)).symm)))

/-- The existing weighted factorization at order zero, on the ordinary flat
Lebesgue space. This form includes bounded postcomposition. -/
private theorem exists_flatLowerOutput_schwartz
    {a : ℝ} (g : 𝓢(ℝ, ℂ)) (ρ : ℝ → ℝ) (hρm : Measurable ρ)
    (hρ : ∀ x, |ρ x| ≤ 1) (hρT : ∀ x, 0 < x → ρ x = 0)
    (J : Op) (hJ : ∀ v : FlatL2, ∀ᵐ y ∂volume, y < a → J v y = 0) :
    ∃ K : Op, (∀ L : Op, IsNuclearOperator (L.comp K)) ∧
      ∀ v : FlatL2, ∀ᵐ x ∂volume,
        K v x = (ρ x : ℂ) * ∫ y, g (x - y) * J v y := by
  let μ := (volume : Measure ℝ).restrict (Ici a)
  obtain ⟨R, hR⟩ := exists_flat_restrictIci a
  let Factor (ν : Measure ℝ) :=
    ∃ (A : hilbertSchmidtOperators FlatL2 (Lp ℂ 2 ν))
      (B : hilbertSchmidtOperators (Lp ℂ 2 μ) FlatL2),
      A.val.comp B.val ∈ traceClassOperators (Lp ℂ 2 μ) (Lp ℂ 2 ν) ∧
      ∀ f : Lp ℂ 2 μ, ∀ᵐ x ∂ν,
        Integrable (fun y ↦ ((ρ x : ℂ) * g (x - y)) * f y) μ ∧
        A.val (B.val f) x = (ρ x : ℂ) * ∫ y, g (x - y) * f y ∂μ
  have hK : Factor (intervalSobolevMeasure (volume : Measure ℝ) id 0 0 0) :=
    exists_upperHalflineWeightedConvolutionFactors 0 le_rfl a 0 ρ hρm hρ hρT g
  rw [flatOrderZeroMeasure] at hK
  obtain ⟨A, B, hAB, hRows⟩ := hK
  let K : Op := (A.val.comp B.val).comp (R.comp J)
  have hKTrace : K ∈ traceClassOperators FlatL2 FlatL2 :=
    comp_right_mem_traceClass _ hAB (R.comp J)
  refine ⟨K, fun L ↦ (mem_traceClassOperators_iff_isNuclearOperator _).mp
    (comp_left_mem_traceClass K hKTrace L), ?_⟩
  intro v
  filter_upwards [hRows (R (J v))] with x hx
  change A.val (B.val (R (J v))) x = (ρ x : ℂ) * ∫ y, g (x - y) * J v y
  rw [hx.2]
  apply congrArg ((ρ x : ℂ) * ·)
  calc
    _ = ∫ y, g (x - y) * J v y ∂μ :=
      integral_congr_ae ((hR (J v)).mono fun y hy ↦ congrArg (g (x - y) * ·) hy)
    _ = ∫ y, (Ici a).indicator (fun y ↦ g (x - y) * J v y) y :=
      (integral_indicator measurableSet_Ici).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hJ v] with y hy
      by_cases hnonneg : y ∈ Ici a
      · rw [indicator_of_mem hnonneg]
      · rw [indicator_of_notMem hnonneg, hy (lt_of_not_ge hnonneg), mul_zero]

private theorem complement_ae_iio (E : Op)
    (hE : ∀ v : FlatL2, (E v : ℝ → ℂ) =ᵐ[volume] (Ici (0 : ℝ)).indicator v)
    (v : FlatL2) :
    (((1 - E) v : FlatL2) : ℝ → ℂ) =ᵐ[volume] (Iio (0 : ℝ)).indicator v := by
  have hEq : (1 - E) v = v - E v := by simp
  filter_upwards [Lp.coeFn_sub v (E v), hE v] with x hSub hEx
  change (v - E v) x = v x - E v x at hSub
  rw [hEq, hSub, hEx]
  rcases le_or_gt 0 x with hx | hx
  · rw [indicator_of_mem (show x ∈ Ici (0 : ℝ) from hx),
      indicator_of_notMem (show x ∉ Iio (0 : ℝ) from not_lt_of_ge hx), sub_self]
  · rw [indicator_of_notMem (show x ∉ Ici (0 : ℝ) from not_le_of_gt hx),
      indicator_of_mem (show x ∈ Iio (0 : ℝ) from hx), sub_zero]

/-- The part of a Schwartz convolution from the positive input half-line
to the negative output half-line is nuclear. -/
private theorem isNuclear_flat_schwartz_lower_output
    (g : 𝓢(ℝ, ℂ)) (C E : Op)
    (hC : ∀ v : FlatL2, (C v : ℝ → ℂ) =ᵐ[volume] fun x ↦ ∫ y, g (x - y) * v y)
    (hE : ∀ v : FlatL2, (E v : ℝ → ℂ) =ᵐ[volume] (Ici (0 : ℝ)).indicator v) :
    IsNuclearOperator ((1 - E) * C * E) := by
  let ρ := (Iio (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ))
  have hJ (v : FlatL2) : ∀ᵐ y ∂volume, y < 0 → E v y = 0 := by
    filter_upwards [hE v] with y hy
    intro hny
    rw [hy, indicator_of_notMem (not_le_of_gt hny)]
  obtain ⟨K, hN, hRows⟩ := exists_flatLowerOutput_schwartz g ρ
    (measurable_const.indicator measurableSet_Iio)
    (fun x ↦ by by_cases hx : x < 0 <;> simp [ρ, hx])
    (fun x hx ↦ indicator_of_notMem (not_lt_of_ge hx.le) _) E hJ
  have hK : K = (1 - E) * C * E := by
    apply ContinuousLinearMap.ext
    intro v
    apply Lp.ext
    filter_upwards [hRows v, complement_ae_iio E hE (C (E v)), hC (E v)]
      with x hRow hM hConv
    change K v x = ((1 - E) (C (E v))) x
    rw [hRow, hM, ← hConv]
    by_cases hx : x < 0 <;> simp [ρ, hx]
  rw [← hK]
  simpa only [ContinuousLinearMap.id_comp] using hN (ContinuousLinearMap.id ℂ FlatL2)

/-- The other crossing follows by reflecting the source and target. The
half-line endpoint is retained by the reflected output mask. -/
private theorem isNuclear_flat_schwartz_upper_output
    (g : 𝓢(ℝ, ℂ)) (C E : Op)
    (hC : ∀ v : FlatL2, (C v : ℝ → ℂ) =ᵐ[volume] fun x ↦ ∫ y, g (x - y) * v y)
    (hE : ∀ v : FlatL2, (E v : ℝ → ℂ) =ᵐ[volume] (Ici (0 : ℝ)).indicator v) :
    IsNuclearOperator (E * C * (1 - E)) := by
  let hNeg := Measure.measurePreserving_neg (volume : Measure ℝ)
  let R : Op := (Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ
    (fun x : ℝ ↦ -x) hNeg).toContinuousLinearMap
  have hR (v : FlatL2) : (R v : ℝ → ℂ) =ᵐ[volume] fun y ↦ v (-y) :=
    Lp.coeFn_compMeasurePreserving v hNeg
  let P : Op := 1 - E
  let J := R.comp P
  have hJ (v : FlatL2) : (J v : ℝ → ℂ) =ᵐ[volume] fun y ↦ P v (-y) := hR (P v)
  have hSupport (v : FlatL2) : ∀ᵐ y ∂volume, y < 0 → J v y = 0 := by
    filter_upwards [hJ v, hNeg.quasiMeasurePreserving.ae (complement_ae_iio E hE v)]
      with y hy hP
    intro hlt
    change P v (-y) = (Iio (0 : ℝ)).indicator v (-y) at hP
    rw [hy, hP, indicator_of_notMem (not_lt_of_ge (neg_nonneg.mpr hlt.le))]
  let gR := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (LinearIsometryEquiv.neg ℝ : ℝ ≃ₗᵢ[ℝ] ℝ).toContinuousLinearEquiv g
  let ρ := (Iic (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ))
  obtain ⟨K, hN, hRows⟩ := exists_flatLowerOutput_schwartz gR ρ
    (measurable_const.indicator measurableSet_Iic)
    (fun x ↦ by by_cases hx : x ≤ 0 <;> simp [ρ, hx])
    (fun x hx ↦ indicator_of_notMem (not_le_of_gt hx) _) J hSupport
  have hInt (v : FlatL2) (x : ℝ) :
      (∫ y, gR (-x - y) * J v y) = ∫ y, g (x - y) * P v y := by
    calc
      _ = ∫ y, g (x - (-y)) * P v (-y) := by
        apply integral_congr_ae
        filter_upwards [hJ v] with y hy
        rw [hy]
        change g (-(-x - y)) * P v (-y) = _
        rw [show -(-x - y) = x - (-y) by ring]
      _ = _ := integral_neg_eq_self (fun y ↦ g (x - y) * P v y) volume
  have hK : R.comp K = E * C * P := by
    apply ContinuousLinearMap.ext
    intro v
    apply Lp.ext
    filter_upwards [hR (K v), hNeg.quasiMeasurePreserving.ae (hRows v),
      hE (C (P v)), hC (P v)] with x hReflect hRow hMask hConv
    change K v (-x) = (ρ (-x) : ℂ) * ∫ y, gR (-x - y) * J v y at hRow
    change R (K v) x = (E (C (P v))) x
    rw [hReflect, hRow, hInt, ← hConv, hMask]
    by_cases hx : 0 ≤ x <;> simp [ρ, hx]
  change IsNuclearOperator (E * C * P)
  rw [← hK]
  exact hN R

/-- The commutator of the flat right-half-line projection with a Schwartz
convolution is nuclear. -/
private theorem isNuclear_flat_schwartz_halfline_commutator
    (g : 𝓢(ℝ, ℂ)) (C E : Op)
    (hC : ∀ v : FlatL2, (C v : ℝ → ℂ) =ᵐ[volume] fun x ↦ ∫ y, g (x - y) * v y)
    (hE : ∀ v : FlatL2, (E v : ℝ → ℂ) =ᵐ[volume] (Ici (0 : ℝ)).indicator v) :
    IsNuclearOperator (C * E - E * C) := by
  have hlo : (1 - E) * C * E ∈ nuclearEndomorphisms FlatL2 :=
    isNuclear_flat_schwartz_lower_output g C E hC hE
  have hup : E * C * (1 - E) ∈ nuclearEndomorphisms FlatL2 :=
    isNuclear_flat_schwartz_upper_output g C E hC hE
  change C * E - E * C ∈ nuclearEndomorphisms FlatL2
  rw [show C * E - E * C = (1 - E) * C * E - E * C * (1 - E) by
    simp only [sub_mul, one_mul, mul_sub, mul_one, mul_assoc]
    abel]
  exact (nuclearEndomorphisms FlatL2).sub_mem hlo hup

/-- A Schwartz convolution with input restricted to a compact interval is
nuclear on the full real line. -/
private theorem isNuclear_flat_schwartz_mul_Icc
    (h : 𝓢(ℝ, ℂ)) (C : Op)
    (hC : ∀ v : FlatL2, (C v : ℝ → ℂ) =ᵐ[volume] fun x ↦ ∫ y, h (x - y) * v y)
    (a b : ℝ) :
    IsNuclearOperator (C * l2IndicatorMultiplier volume (Icc a b) measurableSet_Icc) := by
  let P := l2IndicatorMultiplier volume (Icc a b) measurableSet_Icc
  have hP (v : FlatL2) := l2IndicatorMultiplier_ae volume (Icc a b) measurableSet_Icc v
  have hLower (v : FlatL2) : ∀ᵐ y ∂volume, y < a → P v y = 0 := by
    filter_upwards [hP v] with y hy
    intro hya
    rw [hy, indicator_of_notMem (fun (hm : y ∈ Icc a b) ↦ hya.not_ge hm.1)]
  let ρ := (Iio (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ))
  obtain ⟨K₁, hN₁, hRow₁⟩ := exists_flatLowerOutput_schwartz (a := a) h ρ
    (measurable_const.indicator measurableSet_Iio)
    (fun x ↦ by by_cases hx : x < 0 <;> simp [ρ, hx])
    (fun x hx ↦ indicator_of_notMem (not_lt_of_ge hx.le) _) P hLower
  let hNeg := Measure.measurePreserving_neg (volume : Measure ℝ)
  let S : Op := (Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ
    (fun x : ℝ ↦ -x) hNeg).toContinuousLinearMap
  have hS (v : FlatL2) : (S v : ℝ → ℂ) =ᵐ[volume] fun y ↦ v (-y) :=
    Lp.coeFn_compMeasurePreserving v hNeg
  let J := S.comp P
  have hJ (v : FlatL2) : (J v : ℝ → ℂ) =ᵐ[volume] fun y ↦ P v (-y) := hS (P v)
  have hUpper (v : FlatL2) : ∀ᵐ y ∂volume, y < -b → J v y = 0 := by
    filter_upwards [hJ v, hNeg.quasiMeasurePreserving.ae_eq_comp (hP v)] with y hy hPy
    intro hya
    change P v (-y) = (Icc a b).indicator (v : ℝ → ℂ) (-y) at hPy
    rw [hy, hPy, indicator_of_notMem (fun hm ↦ (neg_lt_neg hya).not_ge (by simpa using hm.2))]
  let hR := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (LinearIsometryEquiv.neg ℝ : ℝ ≃ₗᵢ[ℝ] ℝ).toContinuousLinearEquiv h
  let σ := (Iic (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ))
  obtain ⟨K₂, hN₂, hRow₂⟩ := exists_flatLowerOutput_schwartz (a := -b) hR σ
    (measurable_const.indicator measurableSet_Iic)
    (fun x ↦ by by_cases hx : x ≤ 0 <;> simp [σ, hx])
    (fun x hx ↦ indicator_of_notMem (not_le_of_gt hx) _) J hUpper
  have hInt (v : FlatL2) (x : ℝ) :
      (∫ y, hR (-x - y) * J v y) = ∫ y, h (x - y) * P v y := by
    calc
      _ = ∫ y, h (x - (-y)) * P v (-y) := by
        apply integral_congr_ae
        filter_upwards [hJ v] with y hy
        rw [hy]
        change h (-(-x - y)) * P v (-y) = _
        rw [show -(-x - y) = x - (-y) by ring]
      _ = _ := integral_neg_eq_self (fun y ↦ h (x - y) * P v y) volume
  have hSplit : C * P = K₁ + S.comp K₂ := by
    apply ContinuousLinearMap.ext
    intro v
    apply Lp.ext
    filter_upwards [hC (P v), hRow₁ v, hS (K₂ v), hNeg.quasiMeasurePreserving.ae (hRow₂ v),
      Lp.coeFn_add (K₁ v) (S (K₂ v))] with x hCv hOne hReflect hTwo hAdd
    change K₂ v (-x) = (σ (-x) : ℂ) * ∫ y, hR (-x - y) * J v y at hTwo
    change C (P v) x = (K₁ v + S (K₂ v)) x
    change (K₁ v + S (K₂ v)) x = K₁ v x + S (K₂ v) x at hAdd
    rw [hCv, hAdd, hOne, hReflect, hTwo, hInt]
    by_cases hx : x < 0
    · have hp : ¬ -x ≤ 0 := not_le.mpr (neg_pos.mpr hx)
      simp [ρ, σ, hx, hp]
    · have hp : -x ≤ 0 := neg_nonpos.mpr (le_of_not_gt hx)
      simp [ρ, σ, hx, hp]
  change C * P ∈ nuclearEndomorphisms FlatL2
  rw [hSplit]
  exact (nuclearEndomorphisms FlatL2).add_mem
    (by
      change IsNuclearOperator K₁
      simpa only [ContinuousLinearMap.id_comp] using hN₁ (ContinuousLinearMap.id ℂ FlatL2))
    (hN₂ S)

end HalflineNuclear

section HalflineKernels

open MeasureTheory

local notation "FlatL2" => Lp ℂ 2 (volume : Measure ℝ)
local notation "FlatOp" => FlatL2 →L[ℂ] FlatL2
local notation "PlaneL2" => Lp ℂ 2 (Measure.prod (volume : Measure ℝ) volume)

private theorem integrable_flatSchwartzRow_mul (g : 𝓢(ℝ, ℂ)) (x : ℝ) (v : FlatL2) :
    Integrable (fun y : ℝ ↦ g (x - y) * v y) (volume : Measure ℝ) := by
  have hg : MemLp (fun y : ℝ ↦ g (x - y)) 2 volume :=
    (g.memLp 2).comp_measurePreserving ((volume : Measure ℝ).measurePreserving_sub_left x)
  exact hg.integrable_mul (Lp.memLp v)

private theorem flat_complement_representative
    (e : ℝ → ℝ) (E : FlatOp)
    (hE : ∀ v : FlatL2, (E v : ℝ → ℂ) =ᵐ[volume] fun x ↦ (e x : ℂ) * v x)
    (v : FlatL2) :
    (((1 - E) v : FlatL2) : ℝ → ℂ) =ᵐ[volume] fun x ↦ (1 - (e x : ℂ)) * v x := by
  change ((v - E v : FlatL2) : ℝ → ℂ) =ᵐ[volume] _
  filter_upwards [Lp.coeFn_sub v (E v), hE v] with x hx he
  rw [hx, Pi.sub_apply, he, sub_mul, one_mul]

set_option maxHeartbeats 900000 in
/-- The signed crossing of a flat Schwartz convolution is its commutator
with multiplication by the upper half-line indicator. -/
private theorem integralKernelOperator_eq_flatSchwartz_halfline_commutator
    (g : 𝓢(ℝ, ℂ)) (C E : FlatOp)
    (hC : ∀ v : FlatL2, (C v : ℝ → ℂ) =ᵐ[volume] fun x ↦ ∫ y, g (x - y) * v y)
    (a : PlaneL2) :
    let e (x : ℝ) : ℝ := if 0 ≤ x then 1 else 0
    (∀ v : FlatL2, (E v : ℝ → ℂ) =ᵐ[volume] fun x ↦ (e x : ℂ) * v x) →
    (a : ℝ × ℝ → ℂ) =ᵐ[volume.prod volume]
      (fun p ↦ g (p.1 - p.2) * ((e p.2 - e p.1 : ℝ) : ℂ)) →
    (integralKernelOperator volume a).val = C.comp E - E.comp C := by
  intro e hE ha
  apply ContinuousLinearMap.ext
  intro v
  apply Lp.ext
  change ((integralKernelOperator volume a).val v : ℝ → ℂ) =ᵐ[volume]
    ((C (E v) - E (C v) : FlatL2) : ℝ → ℂ)
  filter_upwards [integralKernelOperator_apply volume a v, Measure.ae_ae_of_ae_prod ha,
    Lp.coeFn_sub (C (E v)) (E (C v)), hC (E v), hE (C v), hC v] with x hk hRow hSub hCE hEC hCv
  rw [hk.2, hSub, Pi.sub_apply, hCE, hEC, hCv]
  have hCEv := integrable_flatSchwartzRow_mul g x (E v)
  have hECv := (integrable_flatSchwartzRow_mul g x v).const_mul (e x : ℂ)
  rw [← integral_const_mul, ← integral_sub hCEv hECv]
  apply integral_congr_ae
  filter_upwards [hRow, hE v] with y ha' hEv
  rw [show a (x, y) = g (x - y) * ((e y - e x : ℝ) : ℂ) from ha', hEv,
    Complex.ofReal_sub]
  ring

set_option maxHeartbeats 900000 in
/-- The unsigned crossing of a flat Schwartz convolution is the sum of
the two opposite-half-line blocks. -/
private theorem integralKernelOperator_eq_flatSchwartz_halfline_crossedBlocks
    (k : 𝓢(ℝ, ℂ)) (K E : FlatOp)
    (hK : ∀ v : FlatL2, (K v : ℝ → ℂ) =ᵐ[volume] fun x ↦ ∫ y, k (x - y) * v y)
    (b : PlaneL2) :
    let e (x : ℝ) : ℝ := if 0 ≤ x then 1 else 0
    (∀ v : FlatL2, (E v : ℝ → ℂ) =ᵐ[volume] fun x ↦ (e x : ℂ) * v x) →
    (b : ℝ × ℝ → ℂ) =ᵐ[volume.prod volume]
      (fun p ↦ if (0 ≤ p.1 ∧ p.2 < 0) ∨ (p.1 < 0 ∧ 0 ≤ p.2)
        then k (p.1 - p.2) else 0) →
    (integralKernelOperator volume b).val =
      E.comp (K.comp (1 - E)) + (1 - E).comp (K.comp E) := by
  intro e hE hb
  let Q : FlatOp := 1 - E
  have hQ (v : FlatL2) :
      (Q v : ℝ → ℂ) =ᵐ[volume] fun x ↦ (1 - (e x : ℂ)) * v x :=
    flat_complement_representative e E hE v
  apply ContinuousLinearMap.ext
  intro v
  apply Lp.ext
  change ((integralKernelOperator volume b).val v : ℝ → ℂ) =ᵐ[volume]
    ((E (K (Q v)) + Q (K (E v)) : FlatL2) : ℝ → ℂ)
  filter_upwards [integralKernelOperator_apply volume b v, Measure.ae_ae_of_ae_prod hb,
    Lp.coeFn_add (E (K (Q v))) (Q (K (E v))),
    hE (K (Q v)), hQ (K (E v)), hK (Q v), hK (E v)] with x hk hRow hAdd hEKQ hQKE hKQ hKE
  rw [hk.2, hAdd, Pi.add_apply, hEKQ, hQKE, hKQ, hKE]
  have hLeft := (integrable_flatSchwartzRow_mul k x (Q v)).const_mul (e x : ℂ)
  have hRight := (integrable_flatSchwartzRow_mul k x (E v)).const_mul (1 - (e x : ℂ))
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add hLeft hRight]
  apply integral_congr_ae
  filter_upwards [hRow, hE v, hQ v] with y hb' hEv hQv
  rw [show b (x, y) = _ from hb', hEv, hQv]
  by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y <;>
    simp [e, hx, hy, not_lt_of_ge, lt_of_not_ge]

end HalflineKernels

section FlatSchwartzConvolution

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform ComplexInnerProductSpace Topology

local notation "FlatL2" => Lp ℂ 2 (volume : Measure ℝ)
local notation "F₂" => Lp.fourierTransformₗᵢ ℝ ℂ

private theorem exists_flatSchwartz_convolutionRow (g : 𝓢(ℝ, ℂ)) (x : ℝ) :
    ∃ r : FlatL2, ∀ v : FlatL2, ⟪r, v⟫ = ∫ y, g (x - y) * v y := by
  have ht : MeasurePreserving (fun y : ℝ ↦ x - y) volume volume := by
    simpa only [Function.comp_def, sub_eq_add_neg] using
      (measurePreserving_add_left (volume : Measure ℝ) x).comp
        (Measure.measurePreserving_neg (volume : Measure ℝ))
  have hg : MemLp (fun y : ℝ ↦ g (x - y)) 2 volume :=
    (g.memLp 2).comp_measurePreserving ht
  have hr : MemLp (fun y : ℝ ↦ star (g (x - y))) 2 volume := by
    refine hg.of_le
      ((continuous_star : Continuous (star : ℂ → ℂ)).comp
        (g.continuous.comp (continuous_const.sub continuous_id))).aestronglyMeasurable ?_
    exact ae_of_all _ fun y ↦ (norm_star _).le
  refine ⟨hr.toLp _, fun v ↦ ?_⟩
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hr.coeFn_toLp] with y hy
  rw [hy]
  simp [RCLike.inner_apply, mul_comm]

private theorem integral_schwartz_mul_toFlatL2 (g u : 𝓢(ℝ, ℂ)) (x : ℝ) :
    (∫ y : ℝ, g (x - y) * u y) =
      ∫ y : ℝ, g (x - y) * ((u.toLp 2 volume : FlatL2) : ℝ → ℂ) y := by
  apply integral_congr_ae
  filter_upwards [SchwartzMap.coeFn_toLp u 2 volume] with y hy
  rw [hy]

set_option maxHeartbeats 1800000 in
/-- The Fourier multiplier by a Schwartz transform acts by its ordinary
convolution kernel on all of flat L². -/
private theorem exists_flatSchwartzConvolution_ae (g : 𝓢(ℝ, ℂ)) :
    ∃ C : FlatL2 →L[ℂ] FlatL2,
      (∀ v : FlatL2, (F₂ (C v) : ℝ → ℂ) =ᵐ[volume]
        fun x ↦ (𝓕 g : 𝓢(ℝ, ℂ)) x * F₂ v x) ∧
      ∀ v : FlatL2, (C v : ℝ → ℂ) =ᵐ[volume] fun x ↦ ∫ y, g (x - y) * v y := by
  let G : 𝓢(ℝ, ℂ) := 𝓕 g
  let mult := ContinuousLinearMap.mul ℂ ℂ
  have hG : MemLp (G : ℝ → ℂ) ∞ volume := G.memLp ∞
  let M := mult.holderL volume ∞ 2 2 (hG.toLp G)
  have hM (v : FlatL2) : (M v : ℝ → ℂ) =ᵐ[volume] fun x ↦ G x * v x :=
    (mult.coeFn_holder (r := 2) (hG.toLp G) v).trans
      (hG.coeFn_toLp.mono fun x hx ↦ congrArg (· * v x) hx)
  let C := (F₂).symm.toLinearIsometry.toContinuousLinearMap.comp
    (M.comp (F₂).toLinearIsometry.toContinuousLinearMap)
  have hC (v : FlatL2) : (F₂ (C v) : ℝ → ℂ) =ᵐ[volume] fun x ↦ G x * F₂ v x := by
    change (F₂ ((F₂).symm (M (F₂ v))) : ℝ → ℂ) =ᵐ[volume] _
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact hM _
  refine ⟨C, hC, fun v ↦ ?_⟩
  have hFourierCoe (u : 𝓢(ℝ, ℂ)) :
      (F₂ (u.toLp 2) : ℝ → ℂ) =ᵐ[volume] (𝓕 u : 𝓢(ℝ, ℂ)) := by
    have hu : F₂ (u.toLp 2) = (𝓕 u : 𝓢(ℝ, ℂ)).toLp 2 :=
      SchwartzMap.toLp_fourier_eq u
    rw [hu]
    exact SchwartzMap.coeFn_toLp (𝓕 u : 𝓢(ℝ, ℂ)) 2
  have hCore (u : 𝓢(ℝ, ℂ)) :
      C (u.toLp 2) = (SchwartzMap.convolution mult g u).toLp 2 := by
    apply (F₂).injective
    apply Lp.ext
    filter_upwards [hC (u.toLp 2), hFourierCoe u,
      hFourierCoe (SchwartzMap.convolution mult g u)] with x hx hu hout
    rw [hx, hu, hout]
    have h := congrArg (fun w : 𝓢(ℝ, ℂ) ↦ w x) (SchwartzMap.fourier_convolution mult g u)
    rw [SchwartzMap.pairing_apply_apply] at h
    exact h.symm
  have hCoreAE (u : 𝓢(ℝ, ℂ)) :
      (C (u.toLp 2) : ℝ → ℂ) =ᵐ[volume]
        fun x ↦ ∫ y, g (x - y) * ((u.toLp 2 : FlatL2) : ℝ → ℂ) y := by
    rw [hCore]
    filter_upwards [SchwartzMap.coeFn_toLp (SchwartzMap.convolution mult g u) 2] with x hx
    rw [hx, SchwartzMap.convolution_apply, MeasureTheory.convolution_mul_swap]
    exact integral_schwartz_mul_toFlatL2 g u x
  have hd : DenseRange (fun u : 𝓢(ℝ, ℂ) ↦ u.toLp 2) :=
    SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top
  obtain ⟨vSeq, hvSeq, hLim⟩ := mem_closure_iff_seq_limit.mp (hd v)
  choose u hu using hvSeq
  have hcLim : Tendsto (fun n ↦ C (vSeq n)) atTop (𝓝 (C v)) :=
    (C.continuous.tendsto v).comp hLim
  obtain ⟨ns, hns, hAE⟩ := (tendstoInMeasure_of_tendsto_Lp hcLim).exists_seq_tendsto_ae
  have hEq : ∀ᵐ x ∂volume, ∀ n : ℕ,
      C (vSeq (ns n)) x = ∫ y, g (x - y) * vSeq (ns n) y := by
    apply ae_all_iff.2
    intro n
    have heq : (u (ns n)).toLp 2 volume = vSeq (ns n) := hu (ns n)
    have h := hCoreAE (u (ns n))
    rw [heq] at h
    exact h
  filter_upwards [hAE, hEq] with x hx hEx
  obtain ⟨r, hr⟩ := exists_flatSchwartz_convolutionRow g x
  have hRowLim : Tendsto (fun n ↦ ⟪r, vSeq (ns n)⟫) atTop (𝓝 ⟪r, v⟫) :=
    ((continuous_const.inner continuous_id).tendsto v).comp (hLim.comp hns.tendsto_atTop)
  have hConverges : Tendsto (fun n ↦ C (vSeq (ns n)) x) atTop (𝓝 ⟪r, v⟫) :=
    hRowLim.congr fun n ↦ (hr (vSeq (ns n))).trans (hEx n).symm
  exact (tendsto_nhds_unique hx hConverges).trans (hr v)

end FlatSchwartzConvolution

section FlatPhaseAlgebra

open Filter MeasureTheory
open scoped ENNReal InnerProductSpace Topology

/-- Bounded measurable frequency symbols approaching one almost everywhere
give strong convergence of their multiplier operators on L². -/
private theorem exists_L2_multiplier_tendsto_strong_id
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (η : ℕ → X → ℂ)
    (hηm : ∀ n, AEStronglyMeasurable (η n) μ)
    (hηb : ∀ n, ∀ᵐ x ∂μ, ‖η n x‖ ≤ 1)
    (hη : ∀ᵐ x ∂μ, Tendsto (fun n ↦ η n x) atTop (𝓝 1)) :
    ∃ M : ℕ → (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ),
      (∀ n f, (M n f : X → ℂ) =ᵐ[μ] fun x ↦ η n x * f x) ∧
      ∀ f, Tendsto (fun n ↦ M n f) atTop (𝓝 f) := by
  let mult := ContinuousLinearMap.mul ℂ ℂ
  have htop (n : ℕ) : MemLp (η n) ∞ μ := memLp_top_of_bound (hηm n) 1 (hηb n)
  let M (n : ℕ) := mult.holderL μ ∞ 2 2 ((htop n).toLp (η n))
  have hM (n : ℕ) (f : Lp ℂ 2 μ) : (M n f : X → ℂ) =ᵐ[μ] fun x ↦ η n x * f x :=
    (mult.coeFn_holder (r := 2) ((htop n).toLp (η n)) f).trans
      ((htop n).coeFn_toLp.mono fun x hx ↦ congrArg (· * f x) hx)
  refine ⟨M, hM, fun f ↦ ?_⟩
  let d (n : ℕ) (x : X) := (η n x - 1) * f x
  have hSq : Integrable (fun x ↦ ‖f x‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)
  have hMeas (n : ℕ) : AEStronglyMeasurable (fun x ↦ ‖d n x‖ ^ 2) μ :=
    (((hηm n).sub aestronglyMeasurable_const).mul (Lp.aestronglyMeasurable f)).norm.pow 2
  have hBound (n : ℕ) : ∀ᵐ x ∂μ, ‖‖d n x‖ ^ 2‖ ≤ 4 * ‖f x‖ ^ 2 := by
    filter_upwards [hηb n] with x hx
    have ht : ‖η n x - 1‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    change ‖(η n x - 1) * f x‖ ^ 2 ≤ _
    rw [norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right
      ((pow_le_pow_left₀ (norm_nonneg _) ht 2).trans (by norm_num)) (sq_nonneg _)
  have hPt : ∀ᵐ x ∂μ, Tendsto (fun n ↦ ‖d n x‖ ^ 2) atTop (𝓝 0) := by
    filter_upwards [hη] with x hx
    simpa [d] using ((hx.sub_const (1 : ℂ)).mul_const (f x)).norm.pow 2
  have hInt : Tendsto (fun n ↦ ∫ x, ‖d n x‖ ^ 2 ∂μ) atTop (𝓝 0) := by
    simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
      (fun x ↦ 4 * ‖f x‖ ^ 2) (f := fun _ ↦ (0 : ℝ))
      hMeas (hSq.const_mul (4 : ℝ)) hBound hPt
  have hEq (n : ℕ) : ‖M n f - f‖ ^ 2 = ∫ x, ‖d n x‖ ^ 2 ∂μ := by
    rw [@InnerProductSpace.norm_sq_eq_re_inner ℂ, L2.inner_def]
    simp_rw [inner_self_eq_norm_sq_to_K]
    norm_cast
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (M n f) f, hM n f] with x hsub hx
    change (M n f - f) x = M n f x - f x at hsub
    rw [hsub, hx]
    simp only [d, sub_mul, one_mul]
  have hSqrt := (Real.continuous_sqrt.tendsto 0).comp hInt
  rw [Real.sqrt_zero] at hSqrt
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact hSqrt.congr fun n ↦ by
    change Real.sqrt (∫ x, ‖d n x‖ ^ 2 ∂μ) = ‖M n f - f‖
    rw [← hEq n, Real.sqrt_sq (norm_nonneg _)]


local notation "FlatL2" => Lp ℂ 2 (volume : Measure ℝ)
local notation "FlatOp" => FlatL2 →L[ℂ] FlatL2
local notation "fourierL2" => Lp.fourierTransformₗᵢ ℝ ℂ

/-- An almost-everywhere symbol representation in the flat Fourier chart. -/
private def FlatL2FourierMultiplierRep (A : FlatOp) (m : ℝ → ℂ) : Prop :=
  ∀ v : FlatL2, (fourierL2 (A v) : ℝ → ℂ) =ᵐ[volume]
    fun ξ ↦ m ξ * (fourierL2 v : FlatL2) ξ

private theorem FlatL2FourierMultiplierRep.congr_symbol
    {A : FlatOp} {a b : ℝ → ℂ} (hA : FlatL2FourierMultiplierRep A a)
    (hab : a =ᵐ[volume] b) : FlatL2FourierMultiplierRep A b := by
  intro v
  exact (hA v).trans (hab.mono fun ξ hξ ↦ congrArg (· * (fourierL2 v : FlatL2) ξ) hξ)

private theorem FlatL2FourierMultiplierRep.mul
    {A B : FlatOp} {a b : ℝ → ℂ} (hA : FlatL2FourierMultiplierRep A a)
    (hB : FlatL2FourierMultiplierRep B b) :
    FlatL2FourierMultiplierRep (A * B) (fun ξ ↦ a ξ * b ξ) := by
  intro v
  change (fourierL2 (A (B v)) : ℝ → ℂ) =ᵐ[volume] _
  filter_upwards [hA (B v), hB v] with ξ h₁ h₂
  rw [h₁, h₂, mul_assoc]

private theorem FlatL2FourierMultiplierRep.eq_operator
    {A B : FlatOp} {m : ℝ → ℂ} (hA : FlatL2FourierMultiplierRep A m)
    (hB : FlatL2FourierMultiplierRep B m) : A = B := by
  apply ContinuousLinearMap.ext
  intro v
  apply (fourierL2).injective
  apply Lp.ext
  exact (hA v).trans (hB v).symm

/-- The inverse phase, the conjugated cutoff, and the commuting convolution
identities used when passing from the regularized trace to the unregularized one. -/
private theorem exists_flatL2_phase_regularization_algebra
    (phase gh hh : ℝ → ℂ)
    (hphaseMeas : AEStronglyMeasurable phase volume)
    (hphaseUnit : ∀ᵐ ξ ∂volume, ‖phase ξ‖ = 1)
    (Cg Ch : FlatOp) (hCg : FlatL2FourierMultiplierRep Cg gh)
    (hCh : FlatL2FourierMultiplierRep Ch hh)
    (hRel : gh =ᵐ[volume] fun ξ ↦ phase ξ * hh ξ)
    (η : ℕ → ℝ → ℂ)
    (hηm : ∀ n, AEStronglyMeasurable (η n) volume)
    (hηb : ∀ n, ∀ᵐ ξ ∂volume, ‖η n ξ‖ ≤ 1)
    (hη : ∀ᵐ ξ ∂volume, Tendsto (fun n ↦ η n ξ) atTop (𝓝 1)) :
    ∃ (U V : FlatOp) (T : ℕ → FlatOp),
      U.adjoint = V ∧ U * V = 1 ∧ V * U = 1 ∧
      FlatL2FourierMultiplierRep U (fun ξ ↦ star (phase ξ)) ∧
      FlatL2FourierMultiplierRep V phase ∧
      Cg * U = Ch ∧ Ch * V = Cg ∧
      (∀ n, FlatL2FourierMultiplierRep (T n) (η n) ∧
        FlatL2FourierMultiplierRep (U * T n) (fun ξ ↦ star (phase ξ) * η n ξ)) ∧
      ∀ v : FlatL2, Tendsto (fun n ↦ T n v) atTop (𝓝 v) := by
  obtain ⟨e, he, heInv, _⟩ := exists_L2FourierInversePhase phase hphaseMeas hphaseUnit
  let U : FlatOp := (e : FlatOp)
  let V : FlatOp := (e.symm : FlatOp)
  obtain ⟨M, hM, hMLim⟩ := exists_L2_multiplier_tendsto_strong_id volume η hηm hηb hη
  let F := fourierL2
  let T (n : ℕ) : FlatOp := (F.symm : FlatOp).comp ((M n).comp (F : FlatOp))
  have hFourierT (n : ℕ) (v : FlatL2) : F (T n v) = M n (F v) :=
    F.apply_symm_apply _
  have hTRep (n : ℕ) : FlatL2FourierMultiplierRep (T n) (η n) := by
    intro v
    change (F (T n v) : ℝ → ℂ) =ᵐ[volume] _
    rw [hFourierT]
    exact hM n (F v)
  have hUR : FlatL2FourierMultiplierRep U (fun ξ ↦ star (phase ξ)) := he
  have hVR : FlatL2FourierMultiplierRep V phase := heInv
  have hUV : U * V = (1 : FlatOp) := by
    apply ContinuousLinearMap.ext
    intro v
    change e (e.symm v) = v
    exact e.apply_symm_apply v
  have hVU : V * U = (1 : FlatOp) := by
    apply ContinuousLinearMap.ext
    intro v
    change e.symm (e v) = v
    exact e.symm_apply_apply v
  have hGh : (fun ξ ↦ gh ξ * star (phase ξ)) =ᵐ[volume] hh := by
    filter_upwards [hRel, hphaseUnit] with ξ hξ hunit
    have hu : phase ξ * star (phase ξ) = 1 := by
      simpa [Complex.normSq_eq_norm_sq, hunit] using Complex.mul_conj (phase ξ)
    rw [hξ]
    calc
      (phase ξ * hh ξ) * star (phase ξ) = hh ξ * (phase ξ * star (phase ξ)) := by ac_rfl
      _ = hh ξ := by rw [hu, mul_one]
  have hHg : (fun ξ ↦ hh ξ * phase ξ) =ᵐ[volume] gh := by
    filter_upwards [hRel] with ξ hξ
    exact (mul_comm _ _).trans hξ.symm
  refine ⟨U, V, T, e.adjoint_eq_symm, hUV, hVU, hUR, hVR,
    ((hCg.mul hUR).congr_symbol hGh).eq_operator hCh,
    ((hCh.mul hVR).congr_symbol hHg).eq_operator hCg,
    fun n ↦ ⟨hTRep n, hUR.mul (hTRep n)⟩, ?_⟩
  intro v
  have h : Tendsto (fun n ↦ F.symm (M n (F v))) atTop (𝓝 (F.symm (F v))) :=
    (F.symm.continuous.tendsto (F v)).comp (hMLim (F v))
  rw [F.symm_apply_apply] at h
  exact h

/-- Algebraic form of the relative phase operator in terms of the two
Schwartz half-line commutators. -/
private theorem flatPhase_relative_eq_commutators (Cg Ch E U V : FlatOp)
    (hCU : Cg * U = Ch) (hCV : Ch * V = Cg) :
    Ch * (V * E * U - E) = (Cg * E - E * Cg) * U - (Ch * E - E * Ch) := by
  have hRight : E * Cg * U = E * Ch := by rw [mul_assoc, hCU]
  have hLeft : Ch * (V * E * U) = Cg * E * U := by
    rw [← mul_assoc, ← mul_assoc, hCV]
  rw [mul_sub, hLeft, sub_mul, hRight]
  abel

end FlatPhaseAlgebra

variable {F : Type*} [Field F] [NumberField F]
  {S : Finset (HeightOneSpectrum (𝓞 F))}

local notation "Jₛ" => SIdeleQuotient F S

set_option quotPrecheck false

local notation "chart(" χ ")" =>
  quasiCharacterNormTwist (G := Jₛ) (sIdeleQuotientNorm F S)
    (IsProperMap.continuous (isProperMap_sIdeleQuotientNorm F S))
    (ContinuousMonoidHom.comp
      (⟨Circle.coeHom, continuous_subtype_val⟩ : Circle →ₜ* ℂ) χ)
local notation "Phase(" χ ")" => fun ξ : ℝ ↦
  sLocalRhoFactor (chart(χ) (sLocalRadialThetaCriticalParameter ξ))

set_option maxHeartbeats 1200000 in
private theorem sLocal_unregularizedPhase_hasTemperateGrowth (χ : PontryaginDual Jₛ) :
    (Phase(χ)).HasTemperateGrowth := by
  have hz (ξ : ℝ) : sLocalRadialThetaCriticalParameter ξ =
      (1 / 2 : ℂ) + (ξ : ℂ) * (((-2 * Real.pi : ℝ) : ℂ) * Complex.I) := by
    unfold sLocalRadialThetaCriticalParameter
    push_cast
    ring
  have ht := sLocalRhoFactor_hasTemperateGrowth_criticalLine χ (-2 * Real.pi)
  change Function.HasTemperateGrowth
    (fun ξ : ℝ ↦ sLocalRhoFactor
      (chart(χ) ((1 / 2 : ℂ) + (ξ : ℂ) * (((-2 * Real.pi : ℝ) : ℂ) * Complex.I)))) at ht
  simpa only [hz] using ht

set_option maxHeartbeats 1200000 in
private theorem exists_sLocal_regularizedPhaseCrossing_nuclearTrace_eq
    (χ : PontryaginDual Jₛ) (h η : 𝓢(ℝ, ℂ)) :
    let phase := Phase(χ)
    let g : 𝓢(ℝ, ℂ) := 𝓕⁻ (SchwartzMap.smulLeftCLM ℂ phase (𝓕 h))
    let k : 𝓢(ℝ, ℂ) := 𝓕⁻ (SchwartzMap.smulLeftCLM ℂ (fun ξ ↦ star (phase ξ)) η)
    let E (x : ℝ) : ℝ := if 0 ≤ x then 1 else 0
    ∃ a b : Lp ℂ 2 ((volume : Measure ℝ).prod volume),
      (a : ℝ × ℝ → ℂ) =ᵐ[volume.prod volume]
        (fun p ↦ g (p.1 - p.2) * ((E p.2 - E p.1 : ℝ) : ℂ)) ∧
      (b : ℝ × ℝ → ℂ) =ᵐ[volume.prod volume]
        (fun p ↦ if (0 ≤ p.1 ∧ p.2 < 0) ∨ (p.1 < 0 ∧ 0 ≤ p.2)
          then k (p.1 - p.2) else 0) ∧
      hilbertTrace
        ⟨(integralKernelOperator volume a).val.comp (integralKernelOperator volume b).val,
          nuclear_hilbertSchmidt_comp _ _⟩ =
        (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          ∫ ξ : ℝ, deriv (fun t : ℝ ↦ phase t * (𝓕 h : 𝓢(ℝ, ℂ)) t) ξ * (star (phase ξ) * η ξ) := by
  intro phase g k E
  let m (_ : Unit) (_ : ℝ) : ℂ := 1
  obtain ⟨a, b, ha, hb, hLim⟩ :=
    exists_sLocal_regularizedPhaseCrossing_nuclearTrace_tendsto
      (l := (pure () : Filter Unit)) χ h η m
      (fun _ ↦ measurable_const) (fun _ _ ↦ by simp [m])
      (fun _ ↦ tendsto_const_nhds)
  refine ⟨a (), b (), by simpa only [m, one_mul] using ha (), hb (), ?_⟩
  exact tendsto_nhds_unique (tendsto_pure_nhds _ ()) hLim


section IntrinsicPhaseOperatorTrace

open scoped ENNReal ComplexInnerProductSpace

local notation "FlatL2" => Lp ℂ 2 (volume : Measure ℝ)
local notation "FlatOp" => FlatL2 →L[ℂ] FlatL2
local notation "PlaneL2" => Lp ℂ 2 (Measure.prod (volume : Measure ℝ) volume)
local notation "F₂" => Lp.fourierTransformₗᵢ ℝ ℂ

private theorem exists_flatSchwartzRegularizers :
    ∃ η : ℕ → 𝓢(ℝ, ℂ), (∀ n x, ‖η n x‖ ≤ 1) ∧
      ∀ x, Tendsto (fun n ↦ η n x) atTop (𝓝 1) := by
  let b (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹
  have hb (n : ℕ) : 0 < b n := by
    dsimp [b]
    positivity
  choose η hη using fun n ↦ exists_gaussian_schwartz (E := ℝ) (b n) (hb n)
  refine ⟨η, fun n x ↦ ?_, fun x ↦ ?_⟩
  · rw [hη, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hb n).le)
      (sq_nonneg ‖x‖))
  · have hbLim : Tendsto b atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
    have hExponent : Tendsto (fun n ↦ -b n * ‖x‖ ^ 2) atTop (𝓝 0) := by
      simpa only [neg_zero, zero_mul] using hbLim.neg.mul_const (‖x‖ ^ 2)
    have hReal : Tendsto (fun n ↦ Real.exp (-b n * ‖x‖ ^ 2)) atTop (𝓝 1) := by
      simpa only [Real.exp_zero, Function.comp_def] using (Real.continuous_exp.tendsto 0).comp hExponent
    simpa only [hη, Complex.ofReal_one, Function.comp_def] using (Complex.continuous_ofReal.tendsto 1).comp hReal


private theorem flat_halfline_commutator_blocks (C E : FlatOp) (hE : E * E = E) :
    E * (C * E - E * C) * E = 0 ∧
      (1 - E) * (C * E - E * C) * (1 - E) = 0 := by
  have hEQ : E * (1 - E) = 0 := by rw [mul_sub, mul_one, hE, sub_self]
  have hQE : (1 - E) * E = 0 := by rw [sub_mul, one_mul, hE, sub_self]
  constructor
  · calc
      E * (C * E - E * C) * E = E * C * (E * E) - (E * E) * C * E := by noncomm_ring
      _ = 0 := by rw [hE, sub_self]
  · calc
      (1 - E) * (C * E - E * C) * (1 - E) =
          ((1 - E) * C) * (E * (1 - E)) - ((1 - E) * E) * (C * (1 - E)) := by
        noncomm_ring
      _ = 0 := by rw [hEQ, hQE, mul_zero, zero_mul, sub_self]

private theorem hilbertTrace_flat_halfline_commutator_eq_zero
    (C E : FlatOp) (hE : E * E = E) (A : nuclearEndomorphisms FlatL2)
    (hA : A.val = C * E - E * C) : hilbertTrace A = 0 := by
  obtain ⟨h₁, h₂⟩ := flat_halfline_commutator_blocks C E hE
  have hTrace := hilbertTrace_mul_eq_offDiagonal A E (1 : FlatOp)
    (hA.symm ▸ h₁) (hA.symm ▸ h₂)
  have hOff : E * (1 : FlatOp) * (1 - E) + (1 - E) * 1 * E = 0 := by
    rw [mul_one, mul_one, mul_sub, sub_mul, mul_one, one_mul, hE, sub_self, add_zero]
  have hL : rightNuclear A (1 : FlatOp) = A := Subtype.ext (mul_one _)
  have hR : rightNuclear A (E * (1 : FlatOp) * (1 - E) + (1 - E) * 1 * E) = 0 :=
    Subtype.ext (by change A.val * _ = 0; rw [hOff, mul_zero])
  obtain ⟨tr, htr⟩ := hilbertTrace_linear (H := FlatL2)
  rw [hL, hR, ← htr 0, map_zero] at hTrace
  exact hTrace

set_option maxHeartbeats 3200000 in
/-- Paper: Theorem 12.4.1.1, Steps II–III, pp. 515–519.
Reconstruction: The centered flat relative operator for the S-local Tate
phase and a Schwartz test is nuclear. Its trace is the logarithmic
derivative pairing in the repository's additive Fourier normalization. -/
theorem exists_sLocal_unregularizedPhaseTrace_orderZero
    (χ : PontryaginDual Jₛ) (h : 𝓢(ℝ, ℂ)) :
    let phase := Phase(χ)
    let hFourier : 𝓢(ℝ, ℂ) := 𝓕 h
    let e (x : ℝ) : ℝ := if 0 ≤ x then 1 else 0
    ∃ (Ch E U V : FlatOp) (D : nuclearEndomorphisms FlatL2),
      (∀ v : FlatL2, (Ch v : ℝ → ℂ) =ᵐ[volume] fun x ↦ ∫ y, h (x - y) * v y) ∧
      (∀ v : FlatL2, (E v : ℝ → ℂ) =ᵐ[volume] fun x ↦ (e x : ℂ) * v x) ∧
      U.adjoint = V ∧ U * V = 1 ∧ V * U = 1 ∧
      (∀ v : FlatL2, (F₂ (U v) : ℝ → ℂ) =ᵐ[volume]
        fun ξ ↦ star (phase ξ) * F₂ v ξ) ∧
      D.val = Ch * (V * E * U - E) ∧
      hilbertTrace D = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        ∫ ξ : ℝ, hFourier ξ * (deriv phase ξ * star (phase ξ)) := by
  intro phase hFourier e
  obtain ⟨η, hηb, hη⟩ := exists_flatSchwartzRegularizers
  have hphase : phase.HasTemperateGrowth := sLocal_unregularizedPhase_hasTemperateGrowth χ
  have hphaseUnit : ∀ᵐ ξ ∂volume, ‖phase ξ‖ = 1 :=
    ae_of_all _ fun ξ ↦ sLocalRhoFactor_norm_criticalLine χ _ (by
      norm_num [sLocalRadialThetaCriticalParameter, Complex.sub_re, Complex.mul_re])
  have hStar : (fun ξ ↦ star (phase ξ)).HasTemperateGrowth :=
    Complex.conjCLE.hasTemperateGrowth.comp hphase
  let g : 𝓢(ℝ, ℂ) := 𝓕⁻ (SchwartzMap.smulLeftCLM ℂ phase hFourier)
  let k (n : ℕ) : 𝓢(ℝ, ℂ) := 𝓕⁻ (SchwartzMap.smulLeftCLM ℂ (fun ξ ↦ star (phase ξ)) (η n))
  have hg (ξ : ℝ) : (𝓕 g : 𝓢(ℝ, ℂ)) ξ = phase ξ * hFourier ξ := by
    change 𝓕 (𝓕⁻ (SchwartzMap.smulLeftCLM ℂ phase hFourier)) ξ = _
    rw [FourierTransform.fourier_fourierInv_eq (F := 𝓢(ℝ, ℂ)),
      SchwartzMap.smulLeftCLM_apply_apply hphase, smul_eq_mul]
  have hk (n : ℕ) (ξ : ℝ) : (𝓕 (k n) : 𝓢(ℝ, ℂ)) ξ = star (phase ξ) * η n ξ := by
    change 𝓕 (𝓕⁻ (SchwartzMap.smulLeftCLM ℂ (fun ξ ↦ star (phase ξ)) (η n))) ξ = _
    rw [FourierTransform.fourier_fourierInv_eq (F := 𝓢(ℝ, ℂ)),
      SchwartzMap.smulLeftCLM_apply_apply hStar, smul_eq_mul]
  obtain ⟨Ch, hChF, hCh⟩ := exists_flatSchwartzConvolution_ae h
  obtain ⟨Cg, hCgF, hCg⟩ := exists_flatSchwartzConvolution_ae g
  choose K hKF hK using fun n ↦ exists_flatSchwartzConvolution_ae (k n)
  obtain ⟨U, V, T, hAdj, hUV, hVU, hU, _, hCU, hCV, hT, hStrong⟩ :=
    exists_flatL2_phase_regularization_algebra phase (𝓕 g : 𝓢(ℝ, ℂ)) hFourier
      hphase.1.continuous.aestronglyMeasurable hphaseUnit Cg Ch hCgF hChF
      (ae_of_all _ hg) (fun n ↦ (η n : ℝ → ℂ))
      (fun n ↦ (η n).continuous.aestronglyMeasurable)
      (fun n ↦ ae_of_all _ (hηb n)) (ae_of_all _ hη)
  have hRegularized (n : ℕ) : K n = U * T n := by
    have hRep : FlatL2FourierMultiplierRep (K n) (𝓕 (k n) : 𝓢(ℝ, ℂ)) := hKF n
    exact (hRep.congr_symbol (ae_of_all _ (hk n))).eq_operator (hT n).2
  have hem : Measurable e := Measurable.ite measurableSet_Ici measurable_const measurable_const
  let symbol (x : ℝ) : ℂ := e x
  have hSymbol : MemLp symbol ∞ volume :=
    memLp_top_of_bound ((Complex.measurable_ofReal.comp hem).aestronglyMeasurable) 1 <|
      ae_of_all _ fun x ↦ by by_cases hx : 0 ≤ x <;> simp [symbol, e, hx]
  let mul := ContinuousLinearMap.mul ℂ ℂ
  let E := mul.holderL volume ∞ 2 2 (hSymbol.toLp symbol)
  have hE (v : FlatL2) : (E v : ℝ → ℂ) =ᵐ[volume] fun x ↦ (e x : ℂ) * v x :=
    (mul.coeFn_holder (r := 2) (hSymbol.toLp symbol) v).trans
      (hSymbol.coeFn_toLp.mono fun x hx ↦ congrArg (· * v x) hx)
  have hEI (v : FlatL2) : (E v : ℝ → ℂ) =ᵐ[volume] (Ici (0 : ℝ)).indicator v := by
    filter_upwards [hE v] with x hx
    rw [hx]
    by_cases h : 0 ≤ x <;> simp [e, h]
  have hEE : E * E = E := by
    apply ContinuousLinearMap.ext
    intro v
    apply Lp.ext
    filter_upwards [hE (E v), hE v] with x h₁ h₂
    change E (E v) x = E v x
    rw [h₁, h₂]
    by_cases h : 0 ≤ x <;> simp [e, h]
  let N : nuclearEndomorphisms FlatL2 :=
    ⟨Cg * E - E * Cg, isNuclear_flat_schwartz_halfline_commutator g Cg E hCg hEI⟩
  let H : nuclearEndomorphisms FlatL2 :=
    ⟨Ch * E - E * Ch, isNuclear_flat_schwartz_halfline_commutator h Ch E hCh hEI⟩
  let A := rightNuclear N U
  let D := A - H
  have hD : D.val = Ch * (V * E * U - E) :=
    (flatPhase_relative_eq_commutators Cg Ch E U V hCU hCV).symm
  have hTraceH : hilbertTrace H = 0 :=
    hilbertTrace_flat_halfline_commutator_eq_zero Ch E hEE H rfl
  obtain ⟨hNE, hNQ⟩ := flat_halfline_commutator_blocks Cg E hEE
  let O (n : ℕ) := E * (U * T n) * (1 - E) + (1 - E) * (U * T n) * E
  let scalar (n : ℕ) :=
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      ∫ ξ : ℝ, deriv (fun t : ℝ ↦ phase t * hFourier t) ξ * (star (phase ξ) * η n ξ)
  have hStage (n : ℕ) : hilbertTrace (rightNuclear N (O n)) = scalar n := by
    obtain ⟨a, b, ha, hb, hTr⟩ := exists_sLocal_regularizedPhaseCrossing_nuclearTrace_eq χ h (η n)
    have hA : (integralKernelOperator volume a).val = N.val :=
      integralKernelOperator_eq_flatSchwartz_halfline_commutator g Cg E hCg a hE ha
    have hB : (integralKernelOperator volume b).val = O n := by
      have heq := integralKernelOperator_eq_flatSchwartz_halfline_crossedBlocks
        (k n) (K n) E (hK n) b hE hb
      change (integralKernelOperator volume b).val =
        E * (K n * (1 - E)) + (1 - E) * (K n * E) at heq
      simpa only [O, hRegularized n, mul_assoc] using heq
    have hPair :
        (⟨(integralKernelOperator volume a).val.comp (integralKernelOperator volume b).val,
          nuclear_hilbertSchmidt_comp _ _⟩ : nuclearEndomorphisms FlatL2) =
          rightNuclear N (O n) := by
      apply Subtype.ext
      change (integralKernelOperator volume a).val * (integralKernelOperator volume b).val =
        N.val * O n
      rw [hA, hB]
    rw [← hPair]
    exact hTr
  have hTraceLimit : Tendsto scalar atTop (𝓝 (hilbertTrace A)) :=
    (tendsto_hilbertTrace_mul_offDiagonal_of_strong_id N E U hNE hNQ T hStrong).congr hStage
  have hScalarLimit := tendsto_sLocal_regularizedPhaseDerivative
    (l := (atTop : Filter ℕ)) χ h η hηb hη
  have hTraceA := tendsto_nhds_unique hTraceLimit hScalarLimit
  refine ⟨Ch, E, U, V, D, hCh, hE, hAdj, hUV, hVU, hU, hD, ?_⟩
  obtain ⟨tr, htr⟩ := hilbertTrace_linear (H := FlatL2)
  change hilbertTrace (A - H) = _
  rw [← htr, map_sub, htr, htr, hTraceH, sub_zero, hTraceA]

section RelativeFourierKernel

local notation "φF" => (F₂).toLinearIsometry.toContinuousLinearMap
local notation "φFi" => (F₂).symm.toLinearIsometry.toContinuousLinearMap
local notation "ν₂" => ((volume : Measure ℝ).prod volume)

private theorem integralKernelOperator_comp_multiplier_sub
    (a b k : PlaneL2) (M : FlatOp) (m : ℝ → ℂ)
    (hM : ∀ v : FlatL2, (M v : ℝ → ℂ) =ᵐ[volume] fun y ↦ m y * v y)
    (hk : (k : ℝ × ℝ → ℂ) =ᵐ[ν₂] fun p ↦ a p * m p.2 - b p) :
    (integralKernelOperator volume a).val * M - (integralKernelOperator volume b).val =
      (integralKernelOperator volume k).val := by
  let A := (integralKernelOperator volume a).val
  let B := (integralKernelOperator volume b).val
  apply ContinuousLinearMap.ext
  intro v
  apply Lp.ext
  change ((A (M v) - B v : FlatL2) : ℝ → ℂ) =ᵐ[volume] (integralKernelOperator volume k).val v
  filter_upwards [Lp.coeFn_sub (A (M v)) (B v),
    integralKernelOperator_apply volume a (M v), integralKernelOperator_apply volume b v,
    integralKernelOperator_apply volume k v, Measure.ae_ae_of_ae_prod hk] with x hs ha hb hx hy
  rw [hs, Pi.sub_apply, ha.2, hb.2, hx.2, ← integral_sub ha.1 hb.1]
  apply integral_congr_ae
  filter_upwards [hy, hM v] with y hk' hv
  rw [show (k : ℝ × ℝ → ℂ) (x, y) = _ from hk', hv]
  ring

private theorem flatFourier_conj_mul_sub (N U H : FlatOp) :
    (φF).comp ((N * U - H).comp φFi) =
      ((φF).comp (N.comp φFi)) * ((φF).comp (U.comp φFi)) - (φF).comp (H.comp φFi) := by
  apply ContinuousLinearMap.ext
  intro v
  change F₂ (N (U ((F₂).symm v)) - H ((F₂).symm v)) =
    F₂ (N ((F₂).symm (F₂ (U ((F₂).symm v))))) - F₂ (H ((F₂).symm v))
  rw [(F₂).symm_apply_apply, map_sub]

set_option maxHeartbeats 900000 in
/-- The order-zero relative phase operator has the stated Fourier kernel on the
same flat witnesses used for the sharp cutoff. The kernel is square-integrable. -/
theorem exists_sLocal_unregularizedPhase_fourierKernel
    (χ : PontryaginDual Jₛ) (h : 𝓢(ℝ, ℂ)) (Ch E U V : FlatOp)
    (hCh : ∀ v : FlatL2, (Ch v : ℝ → ℂ) =ᵐ[volume] fun x ↦ ∫ y, h (x - y) * v y)
    (hE : ∀ v : FlatL2, (E v : ℝ → ℂ) =ᵐ[volume]
      fun x ↦ (((if 0 ≤ x then 1 else 0) : ℝ) : ℂ) * v x)
    (hU : ∀ v : FlatL2, (F₂ (U v) : ℝ → ℂ) =ᵐ[volume]
      fun ξ ↦ star (Phase(χ) ξ) * F₂ v ξ)
    (hUV : U * V = 1) :
    let phase := Phase(χ)
    let hFourier : 𝓢(ℝ, ℂ) := 𝓕 h
    ∃ k : PlaneL2,
      (k : ℝ × ℝ → ℂ) =ᵐ[ν₂] (fun p ↦
        hFourier p.1 * (phase p.1 * star (phase p.2) - 1) /
          (2 * (Real.pi : ℂ) * Complex.I * (p.1 - p.2 : ℝ))) ∧
      (φF).comp ((Ch * (V * E * U - E)).comp φFi) = (integralKernelOperator volume k).val := by
  intro phase hFourier
  have hphase : phase.HasTemperateGrowth := sLocal_unregularizedPhase_hasTemperateGrowth χ
  have hUnit (ξ : ℝ) : ‖phase ξ‖ = 1 :=
    sLocalRhoFactor_norm_criticalLine χ _ (by
      norm_num [sLocalRadialThetaCriticalParameter, Complex.sub_re, Complex.mul_re])
  have hStar (ξ : ℝ) : phase ξ * star (phase ξ) = 1 := by
    simpa [Complex.normSq_eq_norm_sq, hUnit ξ] using Complex.mul_conj (phase ξ)
  let g : 𝓢(ℝ, ℂ) := 𝓕⁻ (SchwartzMap.smulLeftCLM ℂ phase hFourier)
  have hg (ξ : ℝ) : (𝓕 g : 𝓢(ℝ, ℂ)) ξ = phase ξ * hFourier ξ := by
    change 𝓕 (𝓕⁻ (SchwartzMap.smulLeftCLM ℂ phase hFourier)) ξ = _
    rw [FourierTransform.fourier_fourierInv_eq (F := 𝓢(ℝ, ℂ)),
      SchwartzMap.smulLeftCLM_apply_apply hphase, smul_eq_mul]
  obtain ⟨Cg, hCgF, hCg⟩ := exists_flatSchwartzConvolution_ae g
  obtain ⟨C₀, hC₀F, hC₀⟩ := exists_flatSchwartzConvolution_ae h
  have hCeq : Ch = C₀ := by
    exact ContinuousLinearMap.ext fun v ↦ Lp.ext ((hCh v).trans (hC₀ v).symm)
  have hChF : FlatL2FourierMultiplierRep Ch hFourier := hCeq.symm ▸ hC₀F
  have hUF : FlatL2FourierMultiplierRep U (fun ξ ↦ star (phase ξ)) := hU
  have hCgRep : FlatL2FourierMultiplierRep Cg (𝓕 g : 𝓢(ℝ, ℂ)) := hCgF
  have hCU : Cg * U = Ch := by
    apply FlatL2FourierMultiplierRep.eq_operator _ hChF
    refine (hCgRep.mul hUF).congr_symbol (ae_of_all _ fun ξ ↦ ?_)
    change (𝓕 g : 𝓢(ℝ, ℂ)) ξ * star (phase ξ) = hFourier ξ
    rw [hg]
    calc
      phase ξ * hFourier ξ * star (phase ξ) =
          hFourier ξ * (phase ξ * star (phase ξ)) := by ring
      _ = hFourier ξ := by rw [hStar, mul_one]
  have hCV : Ch * V = Cg := by rw [← hCU, mul_assoc, hUV, mul_one]
  obtain ⟨hAg, hBg, hConjG⟩ := exists_flatSchwartz_halfline_commutator_fourierKernel g
  obtain ⟨hAh, hBh, hConjH⟩ := exists_flatSchwartz_halfline_commutator_fourierKernel h
  have hPhysicalG := integralKernelOperator_eq_flatSchwartz_halfline_commutator
    g Cg E hCg _ hE hAg.coeFn_toLp
  have hPhysicalH := integralKernelOperator_eq_flatSchwartz_halfline_commutator
    h Ch E hCh _ hE hAh.coeFn_toLp
  rw [hPhysicalG] at hConjG
  rw [hPhysicalH] at hConjH
  let Qg (p : ℝ × ℝ) : ℂ := ((𝓕 g : 𝓢(ℝ, ℂ)) p.1 - (𝓕 g : 𝓢(ℝ, ℂ)) p.2) /
    (2 * (Real.pi : ℂ) * Complex.I * (p.1 - p.2 : ℝ))
  let Qh (p : ℝ × ℝ) : ℂ := (hFourier p.1 - hFourier p.2) /
    (2 * (Real.pi : ℂ) * Complex.I * (p.1 - p.2 : ℝ))
  let R (p : ℝ × ℝ) : ℂ := Qg p * star (phase p.2) - Qh p
  have hM : MemLp (fun p : ℝ × ℝ ↦ star (phase p.2)) ∞ ν₂ := by
    refine memLp_top_of_bound ?_ 1 (ae_of_all _ fun p ↦ ?_)
    · exact (Complex.continuous_conj.comp (hphase.1.continuous.comp continuous_snd)).aestronglyMeasurable
    · simpa only [norm_star, hUnit] using (le_refl (1 : ℝ))
  have hR : MemLp R 2 ν₂ := (MemLp.fun_mul hBg hM).sub hBh
  have hSimplify (p : ℝ × ℝ) :
      R p = hFourier p.1 * (phase p.1 * star (phase p.2) - 1) /
        (2 * (Real.pi : ℂ) * Complex.I * (p.1 - p.2 : ℝ)) := by
    dsimp only [R, Qg, Qh]
    rw [hg, hg, div_mul_eq_mul_div, ← sub_div]
    congr 1
    calc
      _ = hFourier p.1 * (phase p.1 * star (phase p.2) - 1) +
          hFourier p.2 * (1 - phase p.2 * star (phase p.2)) := by ring
      _ = _ := by rw [hStar, sub_self, mul_zero, add_zero]
  let k := hR.toLp R
  refine ⟨k, hR.coeFn_toLp.trans (ae_of_all _ hSimplify), ?_⟩
  have hRep (v : FlatL2) : (((φF).comp (U.comp φFi)) v : ℝ → ℂ) =ᵐ[volume]
      fun ξ ↦ star (phase ξ) * v ξ := by
    change (F₂ (U ((F₂).symm v)) : ℝ → ℂ) =ᵐ[volume] _
    simpa only [(F₂).apply_symm_apply] using hUF ((F₂).symm v)
  have hk : (k : ℝ × ℝ → ℂ) =ᵐ[ν₂] fun p ↦
      hBg.toLp Qg p * star (phase p.2) - hBh.toLp Qh p := by
    filter_upwards [hR.coeFn_toLp, hBg.coeFn_toLp, hBh.coeFn_toLp] with p hr hg' hh'
    rw [show k p = R p from hr, show hBg.toLp Qg p = Qg p from hg',
      show hBh.toLp Qh p = Qh p from hh']
  rw [flatPhase_relative_eq_commutators Cg Ch E U V hCU hCV, flatFourier_conj_mul_sub]
  change (φF).comp ((Cg * E - E * Cg).comp φFi) = _ at hConjG
  change (φF).comp ((Ch * E - E * Ch).comp φFi) = _ at hConjH
  rw [hConjG, hConjH]
  exact integralKernelOperator_comp_multiplier_sub _ _ _ _ _ hRep hk

end RelativeFourierKernel

/-- Paper: Theorem 12.4.1.1, Steps II–III, pp. 515–519.
Reconstruction: In the principal flat phase model, remove the normalized
half-line exponential from the conjugated projection. The centered relative
operator remains nuclear and its trace loses the exponential autocorrelation
pairing with the convolution test. -/
theorem exists_sLocal_unregularizedPrincipalPolarCorrectedPhaseTrace_orderZero
    (h : 𝓢(ℝ, ℂ)) :
    let χ : PontryaginDual Jₛ := 1
    let phase := Phase(χ)
    let hFourier : 𝓢(ℝ, ℂ) := 𝓕 h
    let e (x : ℝ) : ℝ := if 0 ≤ x then 1 else 0
    let r := normalizedHalflineExponentialL2 0
    let Q : FlatOp := (innerSL ℂ r).smulRight r
    ∃ (Ch E U V : FlatOp) (D : nuclearEndomorphisms FlatL2),
      (∀ v : FlatL2, (Ch v : ℝ → ℂ) =ᵐ[volume] fun x ↦ ∫ y, h (x - y) * v y) ∧
      (∀ v : FlatL2, (E v : ℝ → ℂ) =ᵐ[volume] fun x ↦ (e x : ℂ) * v x) ∧
      U.adjoint = V ∧ U * V = 1 ∧ V * U = 1 ∧
      (∀ v : FlatL2, (F₂ (U v) : ℝ → ℂ) =ᵐ[volume]
        fun ξ ↦ star (phase ξ) * F₂ v ξ) ∧
      E r = r ∧ D.val = Ch * (V * (E - Q) * U - E) ∧
      hilbertTrace D = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        (∫ ξ : ℝ, hFourier ξ * (deriv phase ξ * star (phase ξ))) -
        ∫ t : ℝ, h t * (Real.exp (-|t| / 2) : ℂ) := by
  intro χ phase hFourier e r Q
  obtain ⟨Ch, E, U, V, D, hCh, hE, hAdj, hUV, hVU, hU, hD, hTrace⟩ :=
    exists_sLocal_unregularizedPhaseTrace_orderZero χ h
  have hEr : E r = r := by
    apply Lp.ext
    filter_upwards [hE r, normalizedHalflineExponentialL2_ae_zero_lt 0] with x hx hzero
    rw [hx]
    by_cases hx₀ : 0 ≤ x
    · simp [hx₀]
    · change x < 0 → r x = 0 at hzero
      simp [hx₀, hzero (lt_of_not_ge hx₀)]
  obtain ⟨C, hCF, hC⟩ := exists_flatSchwartzConvolution_ae h
  have hEq : Ch = C := by
    apply ContinuousLinearMap.ext
    intro v
    exact Lp.ext ((hCh v).trans (hC v).symm)
  have hChF : FlatL2FourierMultiplierRep Ch (𝓕 h : 𝓢(ℝ, ℂ)) := hEq.symm ▸ hCF
  have hUF : FlatL2FourierMultiplierRep U (fun ξ ↦ star (phase ξ)) := hU
  have hComm : U * Ch = Ch * U :=
    (hUF.mul hChF).eq_operator
      ((hChF.mul hUF).congr_symbol (ae_of_all _ fun ξ ↦ mul_comm _ _))
  have hConjugate : U * Ch * V = Ch := by rw [hComm, mul_assoc, hUV, mul_one]
  let φ := (innerSL ℂ r).comp U
  let R : nuclearEndomorphisms FlatL2 :=
    ⟨φ.smulRight (Ch (V r)), smulRight_mem_nuclearEndomorphisms φ (Ch (V r))⟩
  have hR : R.val = Ch * (V * Q * U) := by
    apply ContinuousLinearMap.ext
    intro v
    change inner ℂ r (U v) • Ch (V r) = Ch (V (inner ℂ r (U v) • r))
    rw [map_smul, map_smul]
  let rFun (x : ℝ) : ℂ :=
    Complex.ofReal ((Ici (0 : ℝ)).indicator (fun z : ℝ ↦ Real.exp ((0 - z) / 2)) x)
  have hPair : inner ℂ r (Ch r) = ∫ t : ℝ, h t * (Real.exp (-|t| / 2) : ℂ) := by
    calc
      _ = ∫ x, rFun x * Ch r x := (normalizedHalflineExponentialL2_inner_spec 0 (Ch r)).2
      _ = ∫ x, rFun x * (∫ t, h t * rFun (x - t)) := by
        apply integral_congr_ae
        filter_upwards [hCh r] with x hx
        rw [hx]
        congr 1
        calc
          (∫ y, h (x - y) * r y) = ∫ y, h (x - y) * rFun y := by
            apply integral_congr_ae
            filter_upwards [normalizedHalflineExponentialL2_ae_eq 0] with y hy
            change r y = rFun y at hy
            rw [hy]
          _ = _ := by
            simpa only [sub_sub_self] using
              integral_sub_left_eq_self (fun t ↦ h t * rFun (x - t)) volume x
      _ = _ := integral_normalizedHalflineExponential_convolution_pairing 0 h h.integrable
  have hTraceR : hilbertTrace R = ∫ t : ℝ, h t * (Real.exp (-|t| / 2) : ℂ) := by
    calc
      _ = φ (Ch (V r)) := hilbertTrace_smulRight _ _
      _ = inner ℂ r (Ch r) := by
        change inner ℂ r ((U * Ch * V) r) = _
        rw [hConjugate]
      _ = _ := hPair
  refine ⟨Ch, E, U, V, D - R, hCh, hE, hAdj, hUV, hVU, hU, hEr, ?_, ?_⟩
  · change D.val - R.val = _
    rw [hD, hR]
    noncomm_ring
  · obtain ⟨tr, htr⟩ := hilbertTrace_linear (H := FlatL2)
    rw [← htr, map_sub, htr, htr, hTrace, hTraceR]

private theorem tendsto_hilbertTrace_rightNuclear_of_strong_zero
    (A : nuclearEndomorphisms FlatL2) (T : ℕ → FlatOp)
    (hT : ∀ v, Tendsto (fun n ↦ T n v) atTop (𝓝 0)) :
    Tendsto (fun n ↦ hilbertTrace (rightNuclear A (T n))) atTop (𝓝 0) := by
  have hPlus (v : FlatL2) : Tendsto (fun n ↦ (1 + T n) v) atTop (𝓝 v) := by
    change Tendsto (fun n ↦ v + T n v) atTop (𝓝 v)
    simpa only [add_zero] using (tendsto_const_nhds (x := v)).add (hT v)
  have hlim := tendsto_hilbertTrace_mul_nuclear_of_strong_id A (fun n ↦ 1 + T n) hPlus
  obtain ⟨tr, htr⟩ := hilbertTrace_linear (H := FlatL2)
  have hSplit (n : ℕ) : leftNuclear (1 + T n) A = A + leftNuclear (T n) A := by
    apply Subtype.ext
    change (1 + T n) * A.val = A.val + T n * A.val
    rw [add_mul, one_mul]
  have hTrace (n : ℕ) : hilbertTrace (leftNuclear (1 + T n) A) - hilbertTrace A =
      hilbertTrace (rightNuclear A (T n)) := by
    rw [hSplit, ← htr, map_add, htr, htr, add_sub_cancel_left]
    exact spectralRestriction_cyclic (T n) A
  rw [← sub_self (hilbertTrace A)]
  exact (hlim.sub tendsto_const_nhds).congr hTrace

/-- Paper: Theorem 12.4.1.1, Steps II–III, pp. 515–519.
Reconstruction: A source multiplier approaching the hard floor strongly, with
all differences supported in one compact collar, gives the same centered
phase trace after spatial compression by multipliers approaching the identity
strongly. The uncompensated hard-floor relative trace is the limiting scalar. -/
theorem tendsto_flat_phaseTrace_orderZero_of_fixed_collar
    (h : 𝓢(ℝ, ℂ)) (C E U V : FlatOp) (phase : ℝ → ℂ)
    (hC : ∀ v : FlatL2, (C v : ℝ → ℂ) =ᵐ[volume] fun x ↦ ∫ y, h (x - y) * v y)
    (hU : ∀ v : FlatL2, (F₂ (U v) : ℝ → ℂ) =ᵐ[volume]
      fun ξ ↦ star (phase ξ) * F₂ v ξ)
    (hUV : U * V = 1) (hVU : V * U = 1)
    (D : nuclearEndomorphisms FlatL2) (hD : D.val = C * (V * E * U - E))
    (a b : ℝ) (R M : ℕ → FlatOp)
    (hCollar : ∀ n v, ∀ᵐ x ∂volume, x ∉ Icc a b → (M n - E) v x = 0)
    (hM : ∀ v, Tendsto (fun n ↦ (M n - E) v) atTop (𝓝 0))
    (hR : ∀ v, Tendsto (fun n ↦ R n v) atTop (𝓝 v)) :
    ∃ D' : ℕ → nuclearEndomorphisms FlatL2,
      (∀ n, (D' n).val = R n * C * (V * M n * U - M n)) ∧
      Tendsto (fun n ↦ hilbertTrace (D' n)) atTop (𝓝 (hilbertTrace D)) := by
  let Δ n := M n - E
  let P := l2IndicatorMultiplier volume (Icc a b) measurableSet_Icc
  let A : nuclearEndomorphisms FlatL2 := ⟨C * P, isNuclear_flat_schwartz_mul_Icc h C hC a b⟩
  have hP (n : ℕ) : P * Δ n = Δ n := by
    apply ContinuousLinearMap.ext
    intro v
    apply Lp.ext
    filter_upwards [l2IndicatorMultiplier_ae volume (Icc a b) measurableSet_Icc (Δ n v),
      hCollar n v] with x hx hzero
    change P (Δ n v) x = Δ n v x
    rw [hx]
    by_cases hs : x ∈ Icc a b
    · rw [indicator_of_mem hs]
    · rw [indicator_of_notMem hs, hzero hs]
  have hA (n : ℕ) : A.val * Δ n = C * Δ n := by
    change C * P * Δ n = _
    rw [mul_assoc, hP n]
  obtain ⟨C₀, hC₀F, hC₀⟩ := exists_flatSchwartzConvolution_ae h
  have hEq : C = C₀ :=
    ContinuousLinearMap.ext fun v ↦ Lp.ext ((hC v).trans (hC₀ v).symm)
  have hCF : FlatL2FourierMultiplierRep C (𝓕 h : 𝓢(ℝ, ℂ)) := hEq.symm ▸ hC₀F
  have hUF : FlatL2FourierMultiplierRep U (fun ξ ↦ star (phase ξ)) := hU
  have hUC : U * C = C * U :=
    (hUF.mul hCF).eq_operator ((hCF.mul hUF).congr_symbol (ae_of_all _ fun ξ ↦ mul_comm _ _))
  have hVC : V * C = C * V := by
    calc
      _ = V * C * (U * V) := by rw [hUV, mul_one]
      _ = V * (C * U) * V := by simp only [mul_assoc]
      _ = V * (U * C) * V := by rw [hUC]
      _ = _ := by rw [← mul_assoc V U C, hVU, one_mul]
  obtain ⟨K, hBound⟩ := banach_steinhaus (g := Δ) fun v ↦ by
    obtain ⟨K, hK⟩ := (Metric.isBounded_range_of_tendsto _ (hM v)).exists_norm_le
    exact ⟨K, fun n ↦ hK _ (mem_range_self n)⟩
  have hAlong (f : ℕ → FlatL2) (v : FlatL2) (hf : Tendsto f atTop (𝓝 v)) :
      Tendsto (fun n ↦ Δ n (f n)) atTop (𝓝 0) := by
    have hError : Tendsto (fun n ↦ Δ n (f n - v)) atTop (𝓝 0) := by
      apply tendsto_iff_norm_sub_tendsto_zero.mpr
      simp only [sub_zero]
      refine squeeze_zero (g := fun n ↦ K * ‖f n - v‖)
        (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) ?_
      · exact ((Δ n).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (hBound n) (norm_nonneg _))
      · simpa only [mul_zero] using (tendsto_iff_norm_sub_tendsto_zero.mp hf).const_mul K
    have hsum : Tendsto (fun n ↦ Δ n (f n - v) + Δ n v) atTop (𝓝 0) := by
      simpa only [zero_add] using hError.add (hM v)
    refine hsum.congr fun n ↦ ?_
    rw [← map_add, sub_add_cancel]
  let plus n := leftNuclear (R n * V) (rightNuclear A (Δ n * U))
  let minus n := leftNuclear (R n) (rightNuclear A (Δ n))
  have hPlus (n : ℕ) : (plus n).val = R n * C * V * Δ n * U := by
    change (R n * V) * (A.val * (Δ n * U)) = _
    calc
      _ = R n * V * (A.val * Δ n) * U := by simp only [mul_assoc]
      _ = R n * (V * C) * Δ n * U := by rw [hA n]; simp only [mul_assoc]
      _ = _ := by rw [hVC]; simp only [mul_assoc]
  have hMinus (n : ℕ) : (minus n).val = R n * C * Δ n := by
    change R n * (A.val * Δ n) = _
    rw [hA n, mul_assoc]
  have hLimPlus : Tendsto (fun n ↦ hilbertTrace (plus n)) atTop (𝓝 0) := by
    refine (tendsto_hilbertTrace_rightNuclear_of_strong_zero A
      (fun n ↦ Δ n * U * R n * V) (fun v ↦ ?_)).congr (fun n ↦ ?_)
    · change Tendsto (fun n ↦ Δ n (U (R n (V v)))) atTop (𝓝 0)
      exact hAlong _ _ ((U.continuous.tendsto (V v)).comp (hR (V v)))
    · calc
        _ = hilbertTrace (rightNuclear (rightNuclear A (Δ n * U)) (R n * V)) := by
          rfl
        _ = _ := (spectralRestriction_cyclic (R n * V) (rightNuclear A (Δ n * U))).symm
  have hLimMinus : Tendsto (fun n ↦ hilbertTrace (minus n)) atTop (𝓝 0) := by
    refine (tendsto_hilbertTrace_rightNuclear_of_strong_zero A
      (fun n ↦ Δ n * R n) (fun v ↦ hAlong _ _ (hR v))).congr (fun n ↦ ?_)
    calc
      _ = hilbertTrace (rightNuclear (rightNuclear A (Δ n)) (R n)) :=
        congrArg hilbertTrace (Subtype.ext (mul_assoc A.val (Δ n) (R n)).symm)
      _ = _ := (spectralRestriction_cyclic (R n) (rightNuclear A (Δ n))).symm
  let D' n := leftNuclear (R n) D + plus n - minus n
  refine ⟨D', fun n ↦ ?_, ?_⟩
  · change R n * D.val + (plus n).val - (minus n).val = _
    rw [hD, hPlus n, hMinus n]
    dsimp only [Δ]
    noncomm_ring
  · have hlim : Tendsto (fun n ↦ hilbertTrace (leftNuclear (R n) D))
        atTop (𝓝 (hilbertTrace D)) := tendsto_hilbertTrace_mul_nuclear_of_strong_id D R hR
    obtain ⟨tr, htr⟩ := hilbertTrace_linear (H := FlatL2)
    simpa only [D', ← htr, map_add, map_sub, add_zero, sub_zero] using
      (hlim.add hLimPlus).sub hLimMinus

private theorem flatPhaseTranslation_measurePreserving (a : ℝ) :
    MeasurePreserving (fun x : ℝ ↦ x - a) volume volume := by
  simpa only [sub_eq_add_neg] using measurePreserving_add_right (volume : Measure ℝ) (-a)

/-- Translation of the physical real logarithmic coordinate on flat L². -/
private def flatPhaseTranslation (a : ℝ) : FlatOp :=
  (Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ
    (fun x : ℝ ↦ x - a) (flatPhaseTranslation_measurePreserving a)).toContinuousLinearMap

private theorem flatPhaseTranslation_ae (a : ℝ) (v : FlatL2) :
    (flatPhaseTranslation a v : ℝ → ℂ) =ᵐ[volume] fun x ↦ v (x - a) :=
  Lp.coeFn_compMeasurePreserving v (flatPhaseTranslation_measurePreserving a)

private theorem flatPhaseTranslation_inverse (a : ℝ) :
    flatPhaseTranslation a * flatPhaseTranslation (-a) = 1 := by
  apply ContinuousLinearMap.ext
  intro v
  apply Lp.ext
  filter_upwards [flatPhaseTranslation_ae a (flatPhaseTranslation (-a) v),
    (flatPhaseTranslation_measurePreserving a).quasiMeasurePreserving.ae_eq_comp
      (flatPhaseTranslation_ae (-a) v)] with x hx hy
  change (flatPhaseTranslation (-a) v) (x - a) = v (x - a - -a) at hy
  change flatPhaseTranslation a (flatPhaseTranslation (-a) v) x = v x
  rw [hx, hy, sub_neg_eq_add, sub_add_cancel]

private theorem flatPhaseTranslation_fourier (a : ℝ) :
    FlatL2FourierMultiplierRep (flatPhaseTranslation a)
      (fun ξ ↦ (Real.fourierChar ((-a) * ξ) : ℂ)) := by
  let symbol (ξ : ℝ) : ℂ := Real.fourierChar ((-a) * ξ)
  have hs : MemLp symbol ∞ (volume : Measure ℝ) :=
    memLp_top_of_bound ((continuous_subtype_val.comp (Real.continuous_fourierChar.comp
      (continuous_const.mul continuous_id))).aestronglyMeasurable) 1
      (ae_of_all _ fun ξ ↦ (Circle.norm_coe _).le)
  let mul := ContinuousLinearMap.mul ℂ ℂ
  let M := mul.holderL volume ∞ 2 2 (hs.toLp symbol)
  have hM (v : FlatL2) : (M v : ℝ → ℂ) =ᵐ[volume] fun ξ ↦ symbol ξ * v ξ :=
    (mul.coeFn_holder (r := 2) (hs.toLp symbol) v).trans
      (hs.coeFn_toLp.mono fun ξ hξ ↦ congrArg (· * v ξ) hξ)
  let F₂L := (F₂).toLinearIsometry.toContinuousLinearMap
  let core (u : 𝓢(ℝ, ℂ)) : FlatL2 := u.toLp 2
  have hd : DenseRange core := SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top
  have hCore (u : 𝓢(ℝ, ℂ)) : F₂L (flatPhaseTranslation a (core u)) = M (F₂L (core u)) := by
    let us := SchwartzMap.compSubConstCLM ℂ a u
    have hShift : flatPhaseTranslation a (core u) = core us := by
      apply Lp.ext
      filter_upwards [flatPhaseTranslation_ae a (core u),
        (flatPhaseTranslation_measurePreserving a).quasiMeasurePreserving.ae_eq_comp
          (SchwartzMap.coeFn_toLp u 2 volume), SchwartzMap.coeFn_toLp us 2 volume]
        with x hx hu hus
      change core u (x - a) = u (x - a) at hu
      rw [hx, hu, hus, SchwartzMap.compSubConstCLM_apply]
    have hTransform (w : 𝓢(ℝ, ℂ)) :
        (F₂L (core w) : ℝ → ℂ) =ᵐ[volume] (𝓕 w : 𝓢(ℝ, ℂ)) := by
      change ((F₂ (w.toLp 2) : FlatL2) : ℝ → ℂ) =ᵐ[volume] (𝓕 w : 𝓢(ℝ, ℂ))
      have hw : F₂ (w.toLp 2) = (𝓕 w : 𝓢(ℝ, ℂ)).toLp 2 :=
        SchwartzMap.toLp_fourier_eq w
      rw [hw]
      exact SchwartzMap.coeFn_toLp (𝓕 w : 𝓢(ℝ, ℂ)) 2
    rw [hShift]
    apply Lp.ext
    filter_upwards [hTransform us, hM (F₂L (core u)), hTransform u] with ξ hU hA hu
    rw [hU, hA, hu]
    have hF (f : ℝ → ℂ) :
        𝓕 f ξ = Fourier.fourierIntegral Real.fourierChar volume f ξ := by
      rw [Real.fourier_eq, Fourier.fourierIntegral_def]
      simp only [Real.inner_apply]
    change 𝓕 (us : ℝ → ℂ) ξ = symbol ξ * 𝓕 (u : ℝ → ℂ) ξ
    rw [hF, hF]
    have hUs : (us : ℝ → ℂ) = (u : ℝ → ℂ) ∘ (fun x ↦ x + -a) := by
      funext x
      change SchwartzMap.compSubConstCLM ℂ a u x = u (x + -a)
      rw [SchwartzMap.compSubConstCLM_apply, sub_eq_add_neg]
    rw [hUs]
    simpa only [symbol, Circle.smul_def, smul_eq_mul] using congrFun
        (Fourier.fourierIntegral_comp_add_right Real.fourierChar (volume : Measure ℝ)
          (u : ℝ → ℂ) (-a)) ξ
  have hEqual := hd.equalizer (F₂L.comp (flatPhaseTranslation a)).continuous
    (M.comp F₂L).continuous (funext hCore)
  intro v
  change (F₂L (flatPhaseTranslation a v) : ℝ → ℂ) =ᵐ[volume]
    fun ξ ↦ symbol ξ * F₂L v ξ
  rw [show F₂L (flatPhaseTranslation a v) = M (F₂L v) from congrFun hEqual v]
  exact hM (F₂L v)

private theorem flatPhaseTranslation_halfline (a : ℝ) :
    flatPhaseTranslation a * l2IndicatorMultiplier volume (Ici (0 : ℝ)) measurableSet_Ici *
      flatPhaseTranslation (-a) = l2IndicatorMultiplier volume (Ici a) measurableSet_Ici := by
  let E (s : ℝ) := l2IndicatorMultiplier volume (Ici s) measurableSet_Ici
  let T := flatPhaseTranslation
  have hInter : T a * E 0 = E a * T a := by
    apply ContinuousLinearMap.ext
    intro v
    apply Lp.ext
    filter_upwards [flatPhaseTranslation_ae a (E 0 v), flatPhaseTranslation_ae a v,
      (flatPhaseTranslation_measurePreserving a).quasiMeasurePreserving.ae_eq_comp
        (l2IndicatorMultiplier_ae volume (Ici (0 : ℝ)) measurableSet_Ici v),
      l2IndicatorMultiplier_ae volume (Ici a) measurableSet_Ici (T a v)] with x hx hv hE₀ hEₐ
    change E 0 v (x - a) = (Ici (0 : ℝ)).indicator (v : ℝ → ℂ) (x - a) at hE₀
    change T a (E 0 v) x = E a (T a v) x
    rw [hx, hE₀, hEₐ]
    by_cases h : a ≤ x
    · rw [indicator_of_mem (show x - a ∈ Ici (0 : ℝ) from sub_nonneg.mpr h),
        indicator_of_mem h, hv]
    · rw [indicator_of_notMem (show x - a ∉ Ici (0 : ℝ) from fun he ↦ h (sub_nonneg.mp he)),
        indicator_of_notMem h]
  change T a * E 0 * T (-a) = E a
  rw [hInter, mul_assoc, flatPhaseTranslation_inverse, mul_one]

private theorem flatSharpBand_eq_halfline_sub (a b : ℝ) (hab : a ≤ b) :
    l2IndicatorMultiplier volume (Ico a b) measurableSet_Ico =
      l2IndicatorMultiplier volume (Ici a) measurableSet_Ici -
        l2IndicatorMultiplier volume (Ici b) measurableSet_Ici := by
  let E (s : ℝ) := l2IndicatorMultiplier volume (Ici s) measurableSet_Ici
  apply ContinuousLinearMap.ext
  intro v
  apply Lp.ext
  filter_upwards [l2IndicatorMultiplier_ae volume (Ico a b) measurableSet_Ico v,
    l2IndicatorMultiplier_ae volume (Ici a) measurableSet_Ici v,
    l2IndicatorMultiplier_ae volume (Ici b) measurableSet_Ici v,
    Lp.coeFn_sub (E a v) (E b v)] with x hx ha hb hsub
  change (E a v - E b v) x = E a v x - E b v x at hsub
  change l2IndicatorMultiplier volume (Ico a b) measurableSet_Ico v x = (E a v - E b v) x
  rw [hx, hsub, ha, hb]
  rcases lt_or_ge x a with hxa | hax
  · simp [Set.indicator, not_le_of_gt hxa, not_le_of_gt (hxa.trans_le hab)]
  · rcases lt_or_ge x b with hxb | hbx
    · simp [Set.indicator, hax, hxb, not_le_of_gt hxb]
    · simp [Set.indicator, hax, hbx, not_lt_of_ge hbx]

/-- Paper: Theorem 12.4.1.1, Steps II–III, pp. 515–519.
Reconstruction: On the same flat Tate witness as the centered half-line
trace, a sharp reflected band has two signed edges. A bounded spatial
observation is translated separately to each edge before taking the trace. -/
theorem exists_sLocal_sharpBandPhaseTrace_orderZero
    (χ : PontryaginDual Jₛ) (h : 𝓢(ℝ, ℂ)) :
    let phase := Phase(χ)
    let hFourier : 𝓢(ℝ, ℂ) := 𝓕 h
    let E₀ := l2IndicatorMultiplier volume (Ici (0 : ℝ)) measurableSet_Ici
    ∃ (C U V : FlatOp) (D : nuclearEndomorphisms FlatL2) (T : ℝ → FlatOp),
      (∀ v : FlatL2, (C v : ℝ → ℂ) =ᵐ[volume] fun x ↦ ∫ y, h (x - y) * v y) ∧
      U.adjoint = V ∧ U * V = 1 ∧ V * U = 1 ∧
      (∀ v : FlatL2, (F₂ (U v) : ℝ → ℂ) =ᵐ[volume]
        fun ξ ↦ star (phase ξ) * F₂ v ξ) ∧
      (∀ a v, (T a v : ℝ → ℂ) =ᵐ[volume] fun x ↦ v (x - a)) ∧
      (∀ a, T a * T (-a) = 1) ∧
      D.val = C * (V * E₀ * U - E₀) ∧
      hilbertTrace D = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        (∫ ξ : ℝ, hFourier ξ * (deriv phase ξ * star (phase ξ))) ∧
      ∀ a b : ℝ, a ≤ b → ∀ R : FlatOp,
        let B := l2IndicatorMultiplier volume (Ico a b) measurableSet_Ico
        ∃ N L U₀ : nuclearEndomorphisms FlatL2,
          N.val = R * C * (V * B * U - B) ∧
          L.val = T (-a) * R * T a * D.val ∧
          U₀.val = T (-b) * R * T b * D.val ∧
          hilbertTrace N = hilbertTrace L - hilbertTrace U₀ := by
  intro phase hFourier E₀
  obtain ⟨C, E, U, V, D, hC, hE, hAdj, hUV, hVU, hU, hD, hTrace⟩ :=
    exists_sLocal_unregularizedPhaseTrace_orderZero χ h
  have hE₀ : E = E₀ := by
    apply ContinuousLinearMap.ext
    intro v
    apply Lp.ext
    filter_upwards [hE v, l2IndicatorMultiplier_ae volume (Ici (0 : ℝ)) measurableSet_Ici v]
      with x hx hOrigin
    change E₀ v x = (Ici (0 : ℝ)).indicator (v : ℝ → ℂ) x at hOrigin
    rw [hx, hOrigin]
    by_cases h : 0 ≤ x <;> simp [h]
  subst E
  let T := flatPhaseTranslation
  refine ⟨C, U, V, D, T, hC, hAdj, hUV, hVU, hU, flatPhaseTranslation_ae,
    flatPhaseTranslation_inverse, hD, hTrace, ?_⟩
  obtain ⟨C₀, hC₀F, hC₀⟩ := exists_flatSchwartzConvolution_ae h
  have hCeq : C = C₀ := ContinuousLinearMap.ext fun v ↦ Lp.ext ((hC v).trans (hC₀ v).symm)
  have hCF : FlatL2FourierMultiplierRep C (𝓕 h : 𝓢(ℝ, ℂ)) := hCeq.symm ▸ hC₀F
  have hUF : FlatL2FourierMultiplierRep U (fun ξ ↦ star (phase ξ)) := hU
  have hTC (s : ℝ) : T s * C = C * T s :=
    ((flatPhaseTranslation_fourier s).mul hCF).eq_operator
      ((hCF.mul (flatPhaseTranslation_fourier s)).congr_symbol (ae_of_all _ fun ξ ↦ mul_comm _ _))
  have hTU (s : ℝ) : T s * U = U * T s :=
    ((flatPhaseTranslation_fourier s).mul hUF).eq_operator
      ((hUF.mul (flatPhaseTranslation_fourier s)).congr_symbol (ae_of_all _ fun ξ ↦ mul_comm _ _))
  have hTV (s : ℝ) : T s * V = V * T s := by
    calc
      _ = V * (U * T s) * V := by rw [← mul_assoc V U (T s), hVU, one_mul]
      _ = V * (T s * U) * V := by rw [hTU s]
      _ = _ := by simp only [mul_assoc, hUV, mul_one]
  let E (s : ℝ) := l2IndicatorMultiplier volume (Ici s) measurableSet_Ici
  let edge (s : ℝ) := rightNuclear (leftNuclear (T s) D) (T (-s))
  have hEdge (s : ℝ) : (edge s).val = C * (V * E s * U - E s) := by
    change T s * D.val * T (-s) = _
    rw [hD]
    have hTranslated : T s * E₀ * T (-s) = E s := flatPhaseTranslation_halfline s
    calc
      _ = C * (T s * (V * E₀ * U - E₀) * T (-s)) := by
        rw [← mul_assoc (T s) C, hTC]
        simp only [mul_assoc]
      _ = C * (V * (T s * E₀ * T (-s)) * U - T s * E₀ * T (-s)) := by
        rw [mul_sub, sub_mul]
        have hMove : T s * (V * E₀ * U) * T (-s) = V * (T s * E₀ * T (-s)) * U := by
          calc
            _ = (T s * V) * E₀ * (U * T (-s)) := by simp only [mul_assoc]
            _ = _ := by rw [hTV, ← hTU]; simp only [mul_assoc]
        rw [hMove]
      _ = _ := by rw [hTranslated]
  intro a b hab R B
  let L := leftNuclear (T (-a) * R * T a) D
  let U₀ := leftNuclear (T (-b) * R * T b) D
  let N := leftNuclear R (edge a - edge b)
  have hCyc (s : ℝ) : hilbertTrace (leftNuclear R (edge s)) =
      hilbertTrace (leftNuclear (T (-s) * R * T s) D) :=
    (spectralRestriction_cyclic (T (-s)) (leftNuclear (R * T s) D)).symm
  refine ⟨N, L, U₀, ?_, rfl, rfl, ?_⟩
  · change R * ((edge a).val - (edge b).val) = R * C * (V * B * U - B)
    have hB : B = E a - E b := flatSharpBand_eq_halfline_sub a b hab
    rw [hEdge a, hEdge b, hB]
    noncomm_ring
  · have hSplit : N = leftNuclear R (edge a) - leftNuclear R (edge b) :=
      Subtype.ext (mul_sub _ _ _)
    obtain ⟨tr, htr⟩ := hilbertTrace_linear (H := FlatL2)
    rw [hSplit, ← htr, map_sub, htr, htr, hCyc, hCyc]

section ActualUpperPhaseChart

local notation "Iₛ" => (SAdeleRing F S)ˣ
local notation "J₁" => MonoidHom.ker (sIdeleQuotientNorm F S)
local notation "μJ" => sLocalQuotientTamagawaMeasure F S
local notation "η" => sLocalNormOneQuotientMeasure F S
local notation "ℓ" => logSIdeleQuotientNorm F S
local notation "ν₀" => intervalSobolevMeasure μJ ℓ 0 0 0
local notation "W₀" => CompactIntervalSobolev μJ ℓ 0 0 0
local notation "halfPos" => (show (0 : ℝ) < 1 / 2 by norm_num)
local notation "include₁" =>
  (ContinuousMonoidHom.mk (Subgroup.subtype (MonoidHom.ker (sIdeleQuotientNorm F S)))
    continuous_subtype_val : J₁ →ₜ* Jₛ)
local notation "expLog" => fun x : ℝ ↦ positiveRealLogEquiv.symm (Multiplicative.ofAdd x)

attribute [local instance] instSIdeleQuotientMeasurableSpaceSec1 instSIdeleQuotientBorelSpaceSec1
  instSIdeleQuotientT2Sec1 instSIdeleQuotientLocallyCompactSec1
  instSIdeleQuotientSecondCountableSec1 instSIdeleQuotientHaarMeasureSec1

local instance instActualUpperPhaseChartNormOneMeasurable : MeasurableSpace J₁ := borel _

set_option maxHeartbeats 2400000 in
/-- Paper: Theorem 12.4.1.1, Steps II–III, pp. 515–519.
Reconstruction: At a fixed stage the actual full-band upper cutoff trace
agrees with its flat reflected phase product. Its phase and logarithmic
convolution are the ones used by the centered intrinsic hard-floor trace. -/
theorem exists_sLocalFullPW_upperCutoff_trace_eq_flatPhase_orderZero
    (τ : ℝ≥0ˣ →ₜ* Iₛ) (hτ : RightInverse τ (sIdeleNorm F S))
    (ω : PontryaginDual J₁) {B : ℝ} (hB : 0 < B)
    (Φ : BruhatCompactSupport Jₛ) (Tmax : ℝ) (ρ : ℝ → ℝ) (hρm : Measurable ρ)
    (hρ : ∀ x, |ρ x| ≤ 1) (hρT : ∀ x, Tmax < x → ρ x = 0) :
    let J : Submodule ℂ W₀ := Isolated.sLocalFullPWSobolev (F := F) (S := S) (s := 0)
      le_rfl halfPos ω B
    letI : CompleteSpace J :=
      (show IsClosed (J : Set W₀) from Submodule.isClosed_topologicalClosure _).completeSpace_coe
    let hρLog : Measurable (ρ ∘ ℓ) := hρm.comp (Real.measurable_log.comp
      (NNReal.continuous_coe.comp
        (Units.continuous_val.comp (continuousSIdeleQuotientNorm F S).continuous)).measurable)
    let A : W₀ →L[ℂ] W₀ :=
      hardySobolevTestAction μJ (continuousSIdeleQuotientNorm F S) 0 0 0 le_rfl le_rfl Φ
    let M : W₀ →L[ℂ] W₀ := lpCutoffMultiplier ν₀ (ρ ∘ ℓ) hρLog (fun g ↦ hρ (ℓ g))
    let E := l2IndicatorMultiplier volume (Ici (-Real.log B)) measurableSet_Ici
    let E₀ := l2IndicatorMultiplier volume (Ici (0 : ℝ)) measurableSet_Ici
    ∃ (χ : PontryaginDual Jₛ) (k : 𝓢(ℝ, ℂ)) (C U V R : FlatOp)
      (D N : nuclearEndomorphisms FlatL2) (Full : nuclearEndomorphisms W₀),
      χ.comp include₁ = ω ∧ (∀ t, χ (QuotientGroup.mk (τ t)) = 1) ∧
      (∀ x : ℝ, k x = ∫ h : J₁, Φ.val (h.val * QuotientGroup.mk (τ (expLog x))) * (ω h : ℂ) ∂η) ∧
      (∀ v : FlatL2, (C v : ℝ → ℂ) =ᵐ[volume] fun x ↦ ∫ y, k (x - y) * v y) ∧
      (∀ v : FlatL2, (R v : ℝ → ℂ) =ᵐ[volume] fun x ↦ (ρ x : ℂ) * v x) ∧
      U.adjoint = V ∧ U * V = 1 ∧ V * U = 1 ∧
      (∀ v : FlatL2, (F₂ (U v) : ℝ → ℂ) =ᵐ[volume] fun ξ ↦ star (Phase(χ) ξ) * F₂ v ξ) ∧
      D.val = C * (V * E₀ * U - E₀) ∧
      hilbertTrace D = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        (∫ ξ : ℝ, (𝓕 k : 𝓢(ℝ, ℂ)) ξ * (deriv Phase(χ) ξ * star (Phase(χ) ξ))) ∧
      N.val = R * C * V * E * U ∧
      Full.val = J.starProjection * (M.comp A) * J.starProjection ∧
      hilbertTrace Full = hilbertTrace N := by
  intro J hρLog A M E E₀
  let : CompleteSpace J :=
    (show IsClosed (J : Set W₀) from Submodule.isClosed_topologicalClosure _).completeSpace_coe
  obtain ⟨χ, Q, L, U₁, hχ, hsec, _, _, hL, hRecover, hPhase, hGen, hSupport, hRange, _⟩ :=
    exists_sLocalFullReflectedCoordinates_orderZero (F := F) (S := S) τ hτ ω hB
  let U₁L := U₁.toLinearIsometry.toContinuousLinearMap
  let T := U₁L.comp Q
  obtain ⟨k, q, K, hk, hq, hK, hFactor, hRow⟩ :=
    @exists_sLocalFullPW_upperCutoff_factor_orderZero F _ _ S τ hτ ω χ hχ hsec B T L
      hGen hSupport hL Φ Tmax ρ hρm hρ hρT
  obtain ⟨C, Ehard, U, V, D, hC, hEhard, hAdj, hUV, hVU, hU, hD, hTrace⟩ :=
    exists_sLocal_unregularizedPhaseTrace_orderZero χ k
  have hEhardEq : Ehard = E₀ := by
    apply ContinuousLinearMap.ext
    intro v
    apply Lp.ext
    filter_upwards [hEhard v, l2IndicatorMultiplier_ae volume (Ici (0 : ℝ)) measurableSet_Ici v]
      with x hx hOrigin
    change E₀ v x = (Ici (0 : ℝ)).indicator (v : ℝ → ℂ) x at hOrigin
    rw [hx, hOrigin]
    by_cases h : 0 ≤ x <;> simp [h]
  rw [hEhardEq] at hD
  let phase := Phase(χ)
  have hUF : FlatL2FourierMultiplierRep U (fun ξ ↦ star (phase ξ)) := hU
  have hU₁F : FlatL2FourierMultiplierRep U₁L (fun ξ ↦ star (phase ξ)) := hPhase
  have hUEq : U₁L = U := hU₁F.eq_operator hUF
  obtain ⟨C₀, hC₀F, hC₀⟩ := exists_flatSchwartzConvolution_ae k
  have hCEq : C = C₀ := ContinuousLinearMap.ext fun v ↦ Lp.ext ((hC v).trans (hC₀ v).symm)
  have hCF : FlatL2FourierMultiplierRep C (𝓕 k : 𝓢(ℝ, ℂ)) := hCEq.symm ▸ hC₀F
  obtain ⟨Cq, hCqF, hCq⟩ := exists_flatSchwartzConvolution_ae q
  have hCqF' : FlatL2FourierMultiplierRep Cq (𝓕 q : 𝓢(ℝ, ℂ)) := hCqF
  have hSym : (fun ξ ↦ (𝓕 q : 𝓢(ℝ, ℂ)) ξ * star (phase ξ)) =ᵐ[volume]
      (𝓕 k : 𝓢(ℝ, ℂ)) := by
    apply ae_of_all
    intro ξ
    change (𝓕 q : 𝓢(ℝ, ℂ)) ξ * star (phase ξ) = (𝓕 k : 𝓢(ℝ, ℂ)) ξ
    have hUnit : ‖phase ξ‖ = 1 := sLocalRhoFactor_norm_criticalLine χ _
      (by norm_num [sLocalRadialThetaCriticalParameter, Complex.sub_re, Complex.mul_re])
    have hStar : phase ξ * star (phase ξ) = 1 := by
      simpa [Complex.normSq_eq_norm_sq, hUnit] using Complex.mul_conj (phase ξ)
    have hqξ : (𝓕 q : 𝓢(ℝ, ℂ)) ξ = phase ξ * (𝓕 k : 𝓢(ℝ, ℂ)) ξ := hq ξ
    rw [hqξ]
    calc
      _ = (𝓕 k : 𝓢(ℝ, ℂ)) ξ * (phase ξ * star (phase ξ)) := by ac_rfl
      _ = _ := by rw [hStar, mul_one]
  have hCqU : Cq * U = C := ((hCqF'.mul hUF).congr_symbol hSym).eq_operator hCF
  have hCqEq : Cq = C * V := by
    rw [← hCqU, mul_assoc, hUV, mul_one]
  let σ (x : ℝ) : ℂ := ρ x
  have hσ : MemLp σ ∞ (volume : Measure ℝ) := memLp_top_of_bound
    (Complex.measurable_ofReal.comp hρm).aestronglyMeasurable 1
    (ae_of_all _ fun x ↦ by simpa only [σ, Complex.norm_real, Real.norm_eq_abs] using hρ x)
  let mul := ContinuousLinearMap.mul ℂ ℂ
  let R := mul.holderL volume ∞ 2 2 (hσ.toLp σ)
  have hR (v : FlatL2) : (R v : ℝ → ℂ) =ᵐ[volume] fun x ↦ (ρ x : ℂ) * v x :=
    (mul.coeFn_holder (r := 2) (hσ.toLp σ) v).trans
      (hσ.coeFn_toLp.mono fun x hx ↦ congrArg (· * v x) hx)
  let L₁ := L.toContinuousLinearMap
  let Q₁ := L₁.adjoint
  let T₁ := U₁L.comp Q₁
  have hQL (v : FlatL2) : Q₁ (L v) = v := by
    exact DFunLike.congr_fun L.adjoint_comp_self v
  have hQ₁ (u : W₀) (hu : u ∈ J) : Q₁ u = Q u := by
    conv_lhs => rw [← hRecover u hu]
    exact hQL (Q u)
  have hRange₁ : Set.range (fun u : J ↦ U₁ (Q₁ u.val)) =
      {r : FlatL2 | ∀ᵐ y : ℝ ∂volume, y < -Real.log B → r y = 0} := by
    rw [show (fun u : J ↦ U₁ (Q₁ u.val)) = (fun u : J ↦ U₁ (Q u.val)) from
      funext fun u ↦ congrArg U₁ (hQ₁ u.val u.property)]
    exact hRange
  have hNormT₁ : ‖T₁‖ ≤ 1 := by
    apply T₁.opNorm_le_bound zero_le_one
    intro v
    change ‖U₁ (Q₁ v)‖ ≤ 1 * ‖v‖
    rw [U₁.norm_map]
    refine (Q₁.le_opNorm v).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    change ‖L₁.adjoint‖ ≤ 1
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact L.norm_toContinuousLinearMap_le
  have hInter : E.comp T₁ = T₁.comp J.starProjection :=
    @sLocalFullReflectedProjection_comp_eq_of_coordinates_orderZero F _ _ S ω B
      Q₁ L U₁ hNormT₁ (fun u hu ↦ (congrArg L (hQ₁ u hu)).trans (hRecover u hu)) hRange₁
  have hTE (v : FlatL2) : T (J.orthogonalProjectionOnto (L v)).val = E (U v) := by
    let w : J := J.orthogonalProjectionOnto (L v)
    calc
      _ = T₁ w.val := congrArg U₁ (hQ₁ w.val w.property).symm
      _ = E (T₁ (L v)) := (DFunLike.congr_fun hInter (L v)).symm
      _ = E (U v) := by
        change E (U₁L (Q₁ (L v))) = E (U v)
        rw [hQL, hUEq]
  let F₀ := K.comp J.orthogonalProjectionOnto
  have hF₀ : F₀ ∈ traceClassOperators W₀ FlatL2 :=
    comp_right_mem_traceClass K hK J.orthogonalProjectionOnto
  have hGN : IsNuclearOperator (L₁.comp F₀) :=
    (mem_traceClassOperators_iff_isNuclearOperator _).mp (comp_left_mem_traceClass F₀ hF₀ L₁)
  have hFactorG : L₁.comp F₀ = (M.comp A) * J.starProjection := by
    apply ContinuousLinearMap.ext
    intro v
    have h := DFunLike.congr_fun hFactor (J.orthogonalProjectionOnto v)
    exact h.symm
  have hNF₀ : IsNuclearOperator F₀ := by
    obtain ⟨c, φ, y, hc, hφ, hy, hsum⟩ :=
      (isNuclearOperator_iff_isBanachNuclear (L₁.comp F₀)).mp hGN
    refine (isNuclearOperator_iff_isBanachNuclear F₀).mpr
      ⟨c, φ, Q₁ ∘ y, hc, hφ, (Q₁.continuous.tendsto' 0 0 (map_zero Q₁)).comp hy, fun x ↦ ?_⟩
    have hySum := Q₁.hasSum (hsum x)
    change HasSum (fun n ↦ Q₁ ((c n * φ n x) • y n)) (Q₁ (L (F₀ x))) at hySum
    simpa only [Function.comp_apply, map_smul, hQL] using hySum
  let hFacts := isNuclearOperator_factor_comps L₁ L.injective F₀ hNF₀
  let G : nuclearEndomorphisms W₀ := ⟨L₁.comp F₀, hFacts.2⟩
  let N : nuclearEndomorphisms FlatL2 := ⟨F₀.comp L₁, hFacts.1⟩
  have hNG : hilbertTrace N = hilbertTrace G := by
    rw [hilbertTrace_eq_nuclearTrace, hilbertTrace_eq_nuclearTrace]
    exact nuclearTrace_factor_comps hilbert_approximationProperty hilbert_approximationProperty
      L₁ L.injective F₀ hNF₀
  have hN : N.val = R * C * V * E * U := by
    have hEq : N.val = R * Cq * E * U := by
      apply ContinuousLinearMap.ext
      intro v
      let w : J := J.orthogonalProjectionOnto (L v)
      apply Lp.ext
      filter_upwards [hRow w, hR (Cq (E (U v))), hCq (E (U v))] with x hx hr hqv
      change K w x = R (Cq (E (U v))) x
      rw [hx, hr, hqv, hTE]
    rw [hEq, hCqEq]
    simp only [mul_assoc]
  let Full := Isolated.nuclearCompress J.starProjection G
  have hP : J.starProjection * J.starProjection = J.starProjection :=
    J.isIdempotentElem_starProjection.eq
  have hRight : G.val * J.starProjection = G.val := by
    change (L₁.comp F₀) * J.starProjection = L₁.comp F₀
    rw [hFactorG, mul_assoc, hP]
  refine ⟨χ, k, C, U, V, R, D, N, Full, hχ, hsec, hk, hC, hR, hAdj, hUV, hVU,
    hU, hD, hTrace, hN, ?_, ?_⟩
  · change J.starProjection * (L₁.comp F₀) * J.starProjection = _
    rw [hFactorG, ← mul_assoc, mul_assoc (J.starProjection * M.comp A), hP]
  · have hComp : hilbertTrace Full = hilbertTrace G :=
      hilbertTrace_nuclearCompress_eq_of_right_mul J.starProjection G hRight
    exact hComp.trans hNG.symm

end ActualUpperPhaseChart

section ExhaustFourierObservation

local notation "F₂L" => (Lp.fourierTransformₗᵢ ℝ ℂ).toLinearIsometry.toContinuousLinearMap
local notation "F₂InvL" => (Lp.fourierTransformₗᵢ ℝ ℂ).symm.toLinearIsometry.toContinuousLinearMap
local notation "ν₂" => Measure.prod (volume : Measure ℝ) volume

private def observationFrequencyInterval (n : ℕ) : Set ℝ := Icc (-(n : ℝ)) n

private theorem eventually_mem_observationFrequencyInterval (x : ℝ) :
    ∀ᶠ n : ℕ in atTop, x ∈ observationFrequencyInterval n := by
  obtain ⟨N, hN⟩ := exists_nat_ge |x|
  filter_upwards [eventually_ge_atTop N] with n hn
  exact abs_le.mp (hN.trans (Nat.cast_le.mpr hn))

private theorem tendsto_frequencyIntervalProjection_strong (v : FlatL2) :
    Tendsto (fun n : ℕ ↦
      l2IndicatorMultiplier volume (observationFrequencyInterval n) measurableSet_Icc v)
      atTop (𝓝 v) := by
  let J := observationFrequencyInterval
  let P (n : ℕ) := l2IndicatorMultiplier volume (J n) measurableSet_Icc
  let d (n : ℕ) (x : ℝ) : ℂ := (J n).indicator (v : ℝ → ℂ) x - v x
  have hSq : Integrable (fun x : ℝ ↦ ‖v x‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable v)).mp (Lp.memLp v)
  have hMeas (n : ℕ) : AEStronglyMeasurable (fun x ↦ ‖d n x‖ ^ 2) volume :=
    (((Lp.aestronglyMeasurable v).indicator measurableSet_Icc).sub
      (Lp.aestronglyMeasurable v)).norm.pow 2
  have hBound (n : ℕ) : ∀ᵐ x ∂volume, ‖‖d n x‖ ^ 2‖ ≤ ‖v x‖ ^ 2 := by
    refine ae_of_all _ fun x ↦ ?_
    by_cases hx : x ∈ J n <;> simp [d, hx, Real.norm_of_nonneg (sq_nonneg _)]
  have hPt : ∀ᵐ x ∂volume, Tendsto (fun n ↦ ‖d n x‖ ^ 2) atTop (𝓝 0) := by
    refine ae_of_all _ fun x ↦ tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_mem_observationFrequencyInterval x] with n hn
    simp [d, hn, J]
  have hInt : Tendsto (fun n ↦ ∫ x, ‖d n x‖ ^ 2) atTop (𝓝 0) := by
    simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
      (fun x ↦ ‖v x‖ ^ 2) (f := fun _ ↦ (0 : ℝ)) hMeas hSq hBound hPt
  have hEq (n : ℕ) : ‖P n v - v‖ ^ 2 = ∫ x, ‖d n x‖ ^ 2 := by
    rw [@InnerProductSpace.norm_sq_eq_re_inner ℂ, L2.inner_def]
    simp_rw [inner_self_eq_norm_sq_to_K]
    norm_cast
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (P n v) v, l2IndicatorMultiplier_ae volume (J n) measurableSet_Icc v]
      with x hsub hx
    change (P n v - v) x = P n v x - v x at hsub
    rw [hsub, hx]
  have hSqrt := (Real.continuous_sqrt.tendsto 0).comp hInt
  rw [Real.sqrt_zero] at hSqrt
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact hSqrt.congr fun n ↦ by
    change Real.sqrt (∫ x, ‖d n x‖ ^ 2) = ‖P n v - v‖
    rw [← hEq n, Real.sqrt_sq (norm_nonneg _)]

private theorem tendsto_integral_observationFrequencyInterval {w : ℝ × ℝ → ℂ}
    (hw : Integrable w ν₂) :
    Tendsto (fun n : ℕ ↦ ∫ p,
      (observationFrequencyInterval n).indicator (fun _ ↦ (1 : ℂ)) p.1 * w p ∂ν₂)
      atTop (𝓝 (∫ p, w p ∂ν₂)) := by
  let J := observationFrequencyInterval
  apply tendsto_integral_of_dominated_convergence (fun p ↦ ‖w p‖)
  · intro n
    exact (((measurable_const.indicator (show MeasurableSet (J n) from measurableSet_Icc)).comp
      measurable_fst).aestronglyMeasurable).mul hw.aestronglyMeasurable
  · exact hw.norm
  · intro n
    refine ae_of_all _ fun p ↦ ?_
    by_cases hp : p.1 ∈ J n <;> simp [J, hp]
  · refine ae_of_all _ fun p ↦ tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_mem_observationFrequencyInterval p.1] with n hp
    rw [indicator_of_mem hp, one_mul]

set_option maxHeartbeats 900000 in
/-- Removing the frequency cutoff in the observed Fourier kernel trace is
valid whenever its scalar pairing is absolutely integrable. -/
theorem hilbertTrace_eq_integral_fourier_observation_of_integrable
    {I : Set ℝ} (hI : MeasurableSet I) (hIf : (volume : Measure ℝ) I ≠ ⊤)
    (D : nuclearEndomorphisms FlatL2) (k : PlaneL2)
    (hk : (F₂L).comp (D.val.comp F₂InvL) = (integralKernelOperator volume k).val) :
    let q (w : ℝ) := ∫ x in I, Complex.exp ((↑(-2 * Real.pi * x * w) : ℂ) * Complex.I)
    let w (p : ℝ × ℝ) := q (p.1 - p.2) * k p.swap
    let P := l2IndicatorMultiplier volume I hI
    Integrable w ν₂ →
      hilbertTrace ⟨P * D.val, mul_mem_nuclearEndomorphisms_left P D⟩ = ∫ p, w p ∂ν₂ := by
  intro q w P hw
  let J := observationFrequencyInterval
  let B : nuclearEndomorphisms FlatL2 := leftNuclear P D
  let C := leftNuclear F₂L (rightNuclear B F₂InvL)
  have hInv : F₂InvL * F₂L = (1 : FlatOp) := by
    apply ContinuousLinearMap.ext
    intro v
    exact (F₂).symm_apply_apply v
  have hTr : hilbertTrace C = hilbertTrace B := by
    have hCyc : hilbertTrace C = hilbertTrace (rightNuclear (rightNuclear B F₂InvL) F₂L) :=
      spectralRestriction_cyclic F₂L (rightNuclear B F₂InvL)
    refine hCyc.trans (congrArg hilbertTrace ?_)
    apply Subtype.ext
    change (B.val * F₂InvL) * F₂L = B.val
    rw [mul_assoc, hInv, mul_one]
  have hStage (n : ℕ) :
      hilbertTrace (leftNuclear (l2IndicatorMultiplier volume (J n) measurableSet_Icc) C) =
        ∫ p, (J n).indicator (fun _ ↦ (1 : ℂ)) p.1 * w p ∂ν₂ := by
    have hJf : (volume : Measure ℝ) (J n) ≠ ⊤ := by simp [J, observationFrequencyInterval]
    obtain ⟨N, hN, hTraceN⟩ :=
      exists_hilbertTrace_frequencyCutoff_indicator hI hIf
        (show MeasurableSet (J n) from measurableSet_Icc) hJf k
    have hEq : N = leftNuclear (l2IndicatorMultiplier volume (J n) measurableSet_Icc) C := by
      apply Subtype.ext
      rw [hN]
      change _ = _ * (F₂L * ((P * D.val) * F₂InvL))
      have hk' : F₂L * (D.val * F₂InvL) = (integralKernelOperator volume k).val := hk
      rw [← hk']
      simp only [mul_assoc]
      rw [← mul_assoc F₂InvL F₂L, hInv, one_mul]
    rw [← hEq, hTraceN]
    apply integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    simp only [cutConvKernel, w, q, mul_assoc]
  have hLimTrace := tendsto_hilbertTrace_mul_nuclear_of_strong_id C
    (fun n ↦ l2IndicatorMultiplier volume (J n) measurableSet_Icc)
    tendsto_frequencyIntervalProjection_strong
  have hLimScalar := tendsto_integral_observationFrequencyInterval hw
  have hLimTrace' : Tendsto (fun n : ℕ ↦ ∫ p,
      (J n).indicator (fun _ ↦ (1 : ℂ)) p.1 * w p ∂ν₂)
      atTop (𝓝 (hilbertTrace C)) := hLimTrace.congr hStage
  exact hTr.symm.trans (tendsto_nhds_unique hLimTrace' hLimScalar)

set_option maxHeartbeats 600000 in
/-- The finite physical observation of the centered relative phase is the
Fourier pairing of its divided difference with the interval Fourier symbol. -/
theorem hilbertTrace_sLocal_unregularizedPhase_interval_of_integrable
    (χ : PontryaginDual Jₛ) (h : 𝓢(ℝ, ℂ)) (Ch E U V : FlatOp)
    (hCh : ∀ v : FlatL2, (Ch v : ℝ → ℂ) =ᵐ[volume] fun x ↦ ∫ y, h (x - y) * v y)
    (hE : ∀ v : FlatL2, (E v : ℝ → ℂ) =ᵐ[volume]
      fun x ↦ (((if 0 ≤ x then 1 else 0) : ℝ) : ℂ) * v x)
    (hU : ∀ v : FlatL2, (F₂ (U v) : ℝ → ℂ) =ᵐ[volume]
      fun ξ ↦ star (Phase(χ) ξ) * F₂ v ξ)
    (hUV : U * V = 1) (D : nuclearEndomorphisms FlatL2)
    (hD : D.val = Ch * (V * E * U - E)) (a b : ℝ) :
    let q (w : ℝ) := ∫ x in Icc a b, Complex.exp ((↑(-2 * Real.pi * x * w) : ℂ) * Complex.I)
    let R (p : ℝ × ℝ) : ℂ := (𝓕 h : 𝓢(ℝ, ℂ)) p.1 *
      (Phase(χ) p.1 * star (Phase(χ) p.2) - 1) /
        (2 * (Real.pi : ℂ) * Complex.I * (p.1 - p.2 : ℝ))
    let P := l2IndicatorMultiplier volume (Icc a b) measurableSet_Icc
    Integrable (fun p ↦ q (p.1 - p.2) * R p.swap) ν₂ →
      hilbertTrace ⟨P * D.val, mul_mem_nuclearEndomorphisms_left P D⟩ =
        ∫ p, q (p.1 - p.2) * R p.swap ∂ν₂ := by
  intro q R P hAbs
  obtain ⟨k, hk, hOperator⟩ :=
    exists_sLocal_unregularizedPhase_fourierKernel χ h Ch E U V hCh hE hU hUV
  rw [← hD] at hOperator
  have hSwap := (Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
    (ν := (volume : Measure ℝ))).quasiMeasurePreserving.ae_eq_comp hk
  have hAE : (fun p : ℝ × ℝ ↦ q (p.1 - p.2) * k p.swap) =ᵐ[ν₂]
      fun p ↦ q (p.1 - p.2) * R p.swap := by
    exact hSwap.mono fun p hp ↦ congrArg (q (p.1 - p.2) * ·) hp
  have hInt : Integrable (fun p : ℝ × ℝ ↦ q (p.1 - p.2) * k p.swap) ν₂ :=
    hAbs.congr hAE.symm
  have hIf : (volume : Measure ℝ) (Icc a b) ≠ ⊤ := by simp
  exact (hilbertTrace_eq_integral_fourier_observation_of_integrable
    measurableSet_Icc hIf D k hOperator hInt).trans (integral_congr_ae hAE)

private theorem intervalFourierObservation_bounds (a b : ℝ) (hab : a ≤ b) :
    let q (w : ℝ) := ∫ x in Icc a b, Complex.exp ((↑(-2 * Real.pi * x * w) : ℂ) * Complex.I)
    Continuous q ∧ (∀ w, ‖q w‖ ≤ b - a) ∧ (∀ w, w ≠ 0 → ‖q w‖ ≤ 2 / |w|) := by
  intro q
  let ρ : ℝ → ℂ := (Icc a b).indicator (fun _ ↦ (1 : ℂ))
  have hρ : Integrable ρ := by
    apply IntegrableOn.integrable_indicator _ measurableSet_Icc
    exact integrableOn_const (by simp)
  have hFourier : 𝓕 ρ = q := by
    funext w
    rw [Real.fourier_real_eq_integral_exp_smul]
    change _ = ∫ x in Icc a b, Complex.exp ((↑(-2 * Real.pi * x * w) : ℂ) * Complex.I)
    rw [← integral_indicator measurableSet_Icc]
    apply integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    by_cases hx : x ∈ Icc a b <;> simp [ρ, hx, smul_eq_mul]
  have hUnit (r : ℝ) : ‖Complex.exp ((r : ℂ) * Complex.I)‖ = 1 := by
    simp [Complex.norm_exp, Complex.mul_re]
  refine ⟨?_, ?_, ?_⟩
  · rw [← hFourier]
    exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hρ
  · intro w
    calc
      ‖q w‖ ≤ ∫ x in Icc a b, ‖Complex.exp ((↑(-2 * Real.pi * x * w) : ℂ) * Complex.I)‖ :=
        norm_integral_le_integral_norm _
      _ = _ := by
        simp_rw [hUnit]
        simp [measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
  · intro w hw
    let c : ℂ := (↑(-2 * Real.pi * w) : ℂ) * Complex.I
    have hcNorm : ‖c‖ = 2 * Real.pi * |w| := by
      simp [c, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg Real.pi_pos.le]
    have hcLower : |w| ≤ ‖c‖ := by
      rw [hcNorm]
      have hp : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hp (abs_nonneg w)
    have hc : c ≠ 0 := by
      have hh := (abs_pos.mpr hw).trans_le hcLower
      exact norm_pos_iff.mp hh
    have hExp (x : ℝ) :
        Complex.exp ((↑(-2 * Real.pi * x * w) : ℂ) * Complex.I) = Complex.exp (c * x) := by
      congr 1
      dsimp [c]
      push_cast
      ring
    have hUnit' (x : ℝ) : ‖Complex.exp (c * x)‖ = 1 := by rw [← hExp, hUnit]
    calc
      ‖q w‖ = ‖(Complex.exp (c * b) - Complex.exp (c * a)) / c‖ := by
        dsimp only [q]
        simp_rw [hExp]
        rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
          integral_exp_mul_complex hc]
      _ ≤ 2 / ‖c‖ := by
        rw [norm_div]
        gcongr
        simpa [hUnit', one_add_one_eq_two] using norm_sub_le (Complex.exp (c * b)) (Complex.exp (c * a))
      _ ≤ 2 / |w| := div_le_div_of_nonneg_left (by positivity) (abs_pos.mpr hw) hcLower

private theorem phase_local_lipschitz
    {p : ℝ → ℂ} (ht : p.HasTemperateGrowth) :
    ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ x y : ℝ, ‖y - x‖ ≤ 1 →
      ‖p x - p y‖ ≤ C * (1 + x ^ 2) ^ N * ‖y - x‖ := by
  obtain ⟨N, C, hC, hbound⟩ := ht.norm_iteratedFDeriv_le_uniform 1
  have hD (x : ℝ) : ‖deriv p x‖ ≤ C * (1 + ‖x‖) ^ N := by
    rw [norm_deriv_eq_norm_fderiv, ← norm_iteratedFDeriv_one]
    exact hbound 1 le_rfl x
  refine ⟨N, C * 3 ^ N, by positivity, ?_⟩
  intro x y hxy
  have hdom (z : ℝ) (hz : z ∈ Icc (x - 1) (x + 1)) : 1 + ‖z‖ ≤ 3 * (1 + x ^ 2) := by
    have hz' : ‖z - x‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
    have hz'' : ‖z‖ ≤ 1 + ‖x‖ := calc
      ‖z‖ = ‖z - x + x‖ := by rw [sub_add_cancel]
      _ ≤ ‖z - x‖ + ‖x‖ := norm_add_le _ _
      _ ≤ _ := add_le_add_left hz' _
    have hxabs : ‖x‖ ≤ 1 + x ^ 2 := by
      rw [Real.norm_eq_abs, abs_le]
      constructor
      · nlinarith [sq_nonneg (x + 1 / 2)]
      · nlinarith [sq_nonneg (x - 1 / 2)]
    linarith [sq_nonneg x]
  have hdb (z : ℝ) (hz : z ∈ Icc (x - 1) (x + 1)) :
      ‖deriv p z‖ ≤ C * 3 ^ N * (1 + x ^ 2) ^ N := calc
    _ ≤ C * (1 + ‖z‖) ^ N := hD z
    _ ≤ C * (3 * (1 + x ^ 2)) ^ N := by gcongr; exact hdom z hz
    _ = _ := by rw [mul_pow, mul_assoc]
  have hx : x ∈ Icc (x - 1) (x + 1) := ⟨by linarith, by linarith⟩
  have hy : y ∈ Icc (x - 1) (x + 1) := by
    rw [Real.norm_eq_abs, abs_le] at hxy
    exact ⟨by linarith [hxy.1], by linarith [hxy.2]⟩
  rw [norm_sub_rev (p x) (p y)]
  exact Convex.norm_image_sub_le_of_norm_deriv_le
    (fun z _ ↦ ht.1.differentiable (by simp) z) hdb (convex_Icc _ _) hx hy

private theorem phase_observation_bound
    {p q : ℝ → ℂ} {N : ℕ} {C Cq : ℝ}
    (hC : 0 ≤ C) (hCq : 0 ≤ Cq)
    (hp : ∀ x, ‖p x‖ = 1)
    (hlocal : ∀ x y : ℝ, ‖y - x‖ ≤ 1 →
      ‖p x - p y‖ ≤ C * (1 + x ^ 2) ^ N * ‖y - x‖)
    (hq0 : ∀ t, ‖q t‖ ≤ Cq)
    (hq1 : ∀ t, 1 ≤ ‖t‖ → ‖q t‖ ≤ Cq / ‖t‖)
    (x y : ℝ) :
    ‖(p x * star (p y) - 1) / ((x - y : ℝ) : ℂ) * q (y - x)‖ ≤
      (Cq * (2 * C + 4)) * (1 + x ^ 2) ^ N * (1 + (y - x) ^ 2)⁻¹ := by
  have hStar : p y * star (p y) = 1 := by
    simpa [Complex.normSq_eq_norm_sq, hp y] using Complex.mul_conj (p y)
  have hn : ‖p x * star (p y) - 1‖ = ‖p x - p y‖ := by
    rw [← hStar, ← sub_mul, norm_mul, norm_star, hp y, mul_one]
  have hd : ‖((x - y : ℝ) : ℂ)‖ = ‖y - x‖ := by
    rw [Complex.norm_real, norm_sub_rev]
  rw [norm_mul, norm_div, hn, hd]
  set v : ℝ := ‖y - x‖ with hv
  set g : ℝ := (1 + x ^ 2) ^ N with hg
  have hg1 : 1 ≤ g := one_le_pow₀ (by linarith [sq_nonneg x])
  have hvg : v ^ 2 = (y - x) ^ 2 := by rw [hv, Real.norm_eq_abs, sq_abs]
  have hv0 : 0 ≤ v := norm_nonneg _
  rw [← hvg, ← div_eq_mul_inv]
  by_cases hvz : v = 0
  · rw [hvz, div_zero, zero_mul]
    positivity
  have hvp : 0 < v := lt_of_le_of_ne hv0 (Ne.symm hvz)
  have hweight : 0 < 1 + v ^ 2 := by positivity
  by_cases hv1 : v ≤ 1
  · have hsmall : ‖p x - p y‖ / v ≤ C * g :=
      (div_le_iff₀ hvp).2 (hlocal x y (by simpa only [← hv] using hv1))
    have hsq : 1 + v ^ 2 ≤ 2 := by nlinarith
    calc
      _ ≤ C * g * Cq := mul_le_mul hsmall (hq0 _) (norm_nonneg _) (by positivity)
      _ ≤ _ := (le_div_iff₀ hweight).2 <| calc
        _ ≤ (C * g * Cq) * 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
        _ ≤ Cq * (2 * C + 4) * g := by nlinarith [mul_nonneg hCq (show 0 ≤ g by positivity)]
  · have hv1' : 1 ≤ v := le_of_lt (lt_of_not_ge hv1)
    have hphase : ‖p x - p y‖ ≤ 2 := by simpa [hp, one_add_one_eq_two] using norm_sub_le (p x) (p y)
    have hsq : 1 + v ^ 2 ≤ 2 * v ^ 2 := by nlinarith
    calc
      _ ≤ (2 / v) * (Cq / v) := by
        exact mul_le_mul (div_le_div_of_nonneg_right hphase hv0) (hq1 _ hv1')
          (norm_nonneg _) (by positivity)
      _ = (2 * Cq) / v ^ 2 := by ring
      _ ≤ _ := by
        apply (div_le_div_iff₀ (by positivity) hweight).2
        calc
          _ ≤ (2 * Cq) * (2 * v ^ 2) := mul_le_mul_of_nonneg_left hsq (by positivity)
          _ = (4 * Cq) * v ^ 2 := by ring
          _ ≤ _ := by
            refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg v)
            calc
              4 * Cq ≤ Cq * (2 * C + 4) := by nlinarith [mul_nonneg hC hCq]
              _ ≤ Cq * (2 * C + 4) * g := le_mul_of_one_le_right (by positivity) hg1

private theorem integrable_phase_observation_scalar
    (h : 𝓢(ℝ, ℂ)) {p q : ℝ → ℂ}
    (ht : p.HasTemperateGrowth) (hp : ∀ x, ‖p x‖ = 1)
    (hq : Continuous q) {Cq : ℝ} (hCq : 0 ≤ Cq)
    (hq0 : ∀ t, ‖q t‖ ≤ Cq)
    (hq1 : ∀ t, 1 ≤ ‖t‖ → ‖q t‖ ≤ Cq / ‖t‖) (α : ℂ) :
    Integrable (fun z : ℝ × ℝ =>
      h z.1 * (p z.1 * star (p z.2) - 1) / (α * ((z.1 - z.2 : ℝ) : ℂ)) *
        q (z.2 - z.1)) ((volume : Measure ℝ).prod volume) := by
  obtain ⟨N, C, hC, hlocal⟩ := phase_local_lipschitz ht
  have hg : (fun x : ℝ ↦ (1 + x ^ 2) ^ N).HasTemperateGrowth :=
    ((Function.HasTemperateGrowth.const (E := ℝ) (1 : ℝ)).add
      ((Function.HasTemperateGrowth.id' (E := ℝ)).pow 2)).pow N
  have hi : Integrable (fun x : ℝ ↦ (1 + x ^ 2) ^ N * ‖h x‖) := by
    convert ((SchwartzMap.smulLeftCLM ℂ (fun x : ℝ ↦ (1 + x ^ 2) ^ N) h).integrable
      (μ := volume)).norm using 1
    ext x
    rw [SchwartzMap.smulLeftCLM_apply_apply hg, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hm := (measurePreserving_prod_sub (volume : Measure ℝ) volume)
    |>.integrable_comp_of_integrable (hi.mul_prod integrable_inv_one_add_sq)
  have hmaj := hm.const_mul ((Cq * (2 * C + 4)) / ‖α‖)
  apply hmaj.mono
  · have hp' := ht.1.continuous
    exact (show Measurable (fun z : ℝ × ℝ =>
      h z.1 * (p z.1 * star (p z.2) - 1) / (α * ((z.1 - z.2 : ℝ) : ℂ)) *
        q (z.2 - z.1)) by fun_prop).aestronglyMeasurable
  · filter_upwards with z
    have hb := phase_observation_bound hC hCq hp hlocal hq0 hq1 z.1 z.2
    simp only [norm_mul, norm_div] at hb
    change _ ≤ ‖(Cq * (2 * C + 4) / ‖α‖) *
      (((1 + z.1 ^ 2) ^ N * ‖h z.1‖) * (1 + (z.2 - z.1) ^ 2)⁻¹)‖
    rw [Real.norm_of_nonneg (by positivity)]
    calc
      _ = ((‖p z.1 * star (p z.2) - 1‖ /
          ‖((z.1 - z.2 : ℝ) : ℂ)‖) * ‖q (z.2 - z.1)‖) *
          (‖h z.1‖ / ‖α‖) := by
        simp only [norm_mul, norm_div]
        ring
      _ ≤ ((Cq * (2 * C + 4)) * (1 + z.1 ^ 2) ^ N * (1 + (z.2 - z.1) ^ 2)⁻¹) *
          (‖h z.1‖ / ‖α‖) := mul_le_mul_of_nonneg_right hb (by positivity)
      _ = _ := by ring

private theorem integrable_sLocal_phase_interval_fourier_pair
    (χ : PontryaginDual Jₛ) (h : 𝓢(ℝ, ℂ)) (a b : ℝ) (hab : a ≤ b) :
    let q (w : ℝ) := ∫ x in Icc a b, Complex.exp ((↑(-2 * Real.pi * x * w) : ℂ) * Complex.I)
    let R (p : ℝ × ℝ) : ℂ := (𝓕 h : 𝓢(ℝ, ℂ)) p.1 *
      (Phase(χ) p.1 * star (Phase(χ) p.2) - 1) /
        (2 * (Real.pi : ℂ) * Complex.I * (p.1 - p.2 : ℝ))
    Integrable (fun p : ℝ × ℝ ↦ q (p.1 - p.2) * R p.swap) ν₂ := by
  intro q R
  let phase := Phase(χ)
  have ht : phase.HasTemperateGrowth := sLocal_unregularizedPhase_hasTemperateGrowth χ
  have hp (ξ : ℝ) : ‖phase ξ‖ = 1 :=
    sLocalRhoFactor_norm_criticalLine χ _ (by
      norm_num [sLocalRadialThetaCriticalParameter, Complex.sub_re, Complex.mul_re])
  obtain ⟨hCont, hUniform, hDecay⟩ := intervalFourierObservation_bounds a b hab
  let C := max (b - a) 2
  have hC : 0 ≤ C := (by norm_num : (0 : ℝ) ≤ 2).trans (le_max_right _ _)
  have hBound (t : ℝ) : ‖q t‖ ≤ C := (hUniform t).trans (le_max_left _ _)
  have hTail (t : ℝ) (ht : 1 ≤ ‖t‖) : ‖q t‖ ≤ C / ‖t‖ := by
    rw [Real.norm_eq_abs] at ht ⊢
    have hne : t ≠ 0 := abs_pos.mp ((by norm_num : (0 : ℝ) < 1).trans_le ht)
    exact (hDecay t hne).trans (div_le_div_of_nonneg_right (le_max_right _ _) (abs_nonneg t))
  have hInt : Integrable (fun p : ℝ × ℝ ↦ R p * q (p.2 - p.1)) ν₂ :=
    integrable_phase_observation_scalar (𝓕 h : 𝓢(ℝ, ℂ)) ht hp hCont hC hBound hTail
      (2 * (Real.pi : ℂ) * Complex.I)
  have hSwap := Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
    (ν := (volume : Measure ℝ))
  have hAbs : Integrable (fun p : ℝ × ℝ ↦ q (p.1 - p.2) * R p.swap) ν₂ :=
    (hSwap.integrable_comp_of_integrable hInt).congr (ae_of_all _ fun p ↦ mul_comm _ _)
  exact hAbs

set_option maxHeartbeats 900000 in
/-- The centered relative phase observed on a bounded physical interval has
trace equal to the absolutely integrable Fourier pairing of its divided
difference with the interval Fourier symbol. -/
theorem hilbertTrace_sLocal_unregularizedPhase_interval
    (χ : PontryaginDual Jₛ) (h : 𝓢(ℝ, ℂ)) (Ch E U V : FlatOp)
    (hCh : ∀ v : FlatL2, (Ch v : ℝ → ℂ) =ᵐ[volume] fun x ↦ ∫ y, h (x - y) * v y)
    (hE : ∀ v : FlatL2, (E v : ℝ → ℂ) =ᵐ[volume]
      fun x ↦ (((if 0 ≤ x then 1 else 0) : ℝ) : ℂ) * v x)
    (hU : ∀ v : FlatL2, (F₂ (U v) : ℝ → ℂ) =ᵐ[volume]
      fun ξ ↦ star (Phase(χ) ξ) * F₂ v ξ)
    (hUV : U * V = 1) (D : nuclearEndomorphisms FlatL2)
    (hD : D.val = Ch * (V * E * U - E)) (a b : ℝ) (hab : a ≤ b) :
    let q (w : ℝ) := ∫ x in Icc a b, Complex.exp ((↑(-2 * Real.pi * x * w) : ℂ) * Complex.I)
    let R (p : ℝ × ℝ) : ℂ := (𝓕 h : 𝓢(ℝ, ℂ)) p.1 *
      (Phase(χ) p.1 * star (Phase(χ) p.2) - 1) /
        (2 * (Real.pi : ℂ) * Complex.I * (p.1 - p.2 : ℝ))
    let P := l2IndicatorMultiplier volume (Icc a b) measurableSet_Icc
    hilbertTrace ⟨P * D.val, mul_mem_nuclearEndomorphisms_left P D⟩ =
      ∫ p, q (p.1 - p.2) * R p.swap ∂ν₂ := by
  intro q R P
  have hAbs := integrable_sLocal_phase_interval_fourier_pair χ h a b hab
  exact hilbertTrace_sLocal_unregularizedPhase_interval_of_integrable χ h Ch E U V
    hCh hE hU hUV D hD a b hAbs

local notation "observeInterval(" a "," b "," t ")" =>
  (∫ x in Icc a b, Complex.exp ((↑(-2 * Real.pi * x * t) : ℂ) * Complex.I))

local notation "phaseCorrelation(" χ "," h "," t ")" =>
  (∫ x : ℝ, (𝓕 h : 𝓢(ℝ, ℂ)) x * (Phase(χ) x * star (Phase(χ) (x + t))))

open scoped NumberField.AdeleRing

local notation "Iₛ" => (SAdeleRing F S)ˣ
local notation "Rho(" χ "," z ")" => sLocalRhoFactor (chart(χ) z)

/-- The conjugation identity for the Tate factor holds pointwise on the critical
line. The unitary character is inverted when the exponent is conjugated. -/
theorem sLocalRhoFactor_chart_conj_criticalLine
    (χ : PontryaginDual Jₛ) (z : ℂ) (hz : z.re = 1 / 2) :
    star (Rho(χ,z)) = Rho(χ⁻¹,star z) := by
  let R (w : ℂ) := Rho(χ,w)
  let D (w : ℂ) := Rho(χ⁻¹,w)
  have hR : ContinuousAt R z := (sLocalRhoFactor_analyticAt_criticalLine χ z hz).continuousAt
  have hD : ContinuousAt D (star z) :=
    (sLocalRhoFactor_analyticAt_criticalLine χ⁻¹ (star z) (by simpa using hz)).continuousAt
  have hneg : (QuotientGroup.mk (-1 : Iₛ) : Jₛ) = 1 := by
    refine (sIdeleQuotient_mk_eq_one F S _).2 ⟨-1, ?_⟩
    apply Units.ext
    simp
  have hEq : (fun w ↦ D (star w)) =ᶠ[𝓝[≠] z] fun w ↦ star (R w) := by
    filter_upwards [nhdsNE_le_codiscrete z (sLocalRhoFactor_conj χ)] with w hw
    change D (star w) = chart(χ) w (QuotientGroup.mk (-1 : Iₛ)) * star (R w) at hw
    rwa [hneg, map_one, one_mul] at hw
  change star (R z) = D (star z)
  exact (tendsto_nhds_unique_of_eventuallyEq
    ((hD.comp continuousAt_star).continuousWithinAt (s := {z}ᶜ))
    ((continuousAt_star.comp hR).continuousWithinAt (s := {z}ᶜ)) hEq).symm

set_option maxHeartbeats 600000 in
/-- The intrinsic phase correlation in real Fourier coordinates equals the
two-Tate-factor pairing in angular Mellin coordinates. The displacement and
the measure both rescale by 2π. -/
theorem sLocal_phaseCorrelation_eq_angularMellin
    (χ : PontryaginDual Jₛ) (h : 𝓢(ℝ, ℂ)) (t : ℝ) :
    (∫ x : ℝ, (𝓕 h : 𝓢(ℝ, ℂ)) x *
      (Phase(χ) x * star (Phase(χ) (x + t / (2 * Real.pi))))) =
      (↑(2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ ν : ℝ, (∫ s : ℝ, h s * Complex.exp (-(ν : ℂ) * Complex.I * s)) *
          (Rho(χ,(1 / 2 : ℂ) - (ν : ℂ) * Complex.I) *
            Rho(χ⁻¹,(1 / 2 : ℂ) + ((ν + t : ℝ) : ℂ) * Complex.I)) := by
  let c : ℝ := 2 * Real.pi
  have hc : 0 < c := by dsimp [c]; positivity
  let G (ν : ℝ) : ℂ := (∫ s : ℝ, h s * Complex.exp (-(ν : ℂ) * Complex.I * s)) *
    (Rho(χ,(1 / 2 : ℂ) - (ν : ℂ) * Complex.I) *
      Rho(χ⁻¹,(1 / 2 : ℂ) + ((ν + t : ℝ) : ℂ) * Complex.I))
  have hF (x : ℝ) :
      (𝓕 h : 𝓢(ℝ, ℂ)) x =
        ∫ s : ℝ, h s * Complex.exp (-((c * x : ℝ) : ℂ) * Complex.I * s) := by
    rw [SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul]
    apply integral_congr_ae (ae_of_all _ fun s ↦ ?_)
    rw [smul_eq_mul, mul_comm (h s)]
    congr 2
    dsimp [c]
    push_cast
    ring
  have hScale (x : ℝ) : c * (x + t / c) = c * x + t := by
    field_simp [hc.ne']
  have hDual (x : ℝ) : star (Phase(χ) (x + t / c)) =
      Rho(χ⁻¹,(1 / 2 : ℂ) + ((c * x + t : ℝ) : ℂ) * Complex.I) := by
    have hz : (sLocalRadialThetaCriticalParameter (x + t / c)).re = 1 / 2 := by
      norm_num [sLocalRadialThetaCriticalParameter, Complex.sub_re, Complex.mul_re]
    rw [sLocalRhoFactor_chart_conj_criticalLine χ _ hz]
    have hArg : star (sLocalRadialThetaCriticalParameter (x + t / c)) =
        (1 / 2 : ℂ) + ((c * x + t : ℝ) : ℂ) * Complex.I := by
      change star ((1 / 2 : ℂ) - ((c * (x + t / c) : ℝ) : ℂ) * Complex.I) = _
      rw [hScale]
      apply Complex.ext <;> norm_num [Complex.add_re, Complex.add_im, Complex.sub_re,
        Complex.sub_im, Complex.mul_re, Complex.mul_im]
    rw [hArg]
  calc
    _ = ∫ x : ℝ, G (c * x) := by
      apply integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      change (𝓕 h : 𝓢(ℝ, ℂ)) x * (Phase(χ) x * star (Phase(χ) (x + t / c))) = _
      rw [hF, hDual]
      rfl
    _ = _ := by
      rw [Measure.integral_comp_mul_left, abs_of_nonneg (inv_nonneg.mpr hc.le),
        Complex.real_smul, Complex.ofReal_inv]

local notation "displacementPairing(" χ "," h "," a "," b ")" =>
  (∫ t : ℝ, observeInterval(a,b,t) / (-(2 * (Real.pi : ℂ) * Complex.I) * (t : ℂ)) *
    (phaseCorrelation(χ,h,t) - h 0))

local notation "radianDisplacementPairing(" χ "," h "," a "," b ")" =>
  ((↑(2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t : ℝ,
    (Complex.exp (-(t : ℂ) * Complex.I * (a : ℂ)) -
      Complex.exp (-(t : ℂ) * Complex.I * (b : ℂ))) / (t : ℂ) ^ 2 *
      (phaseCorrelation(χ,h,t / (2 * Real.pi)) - h 0))

/-- The intrinsic displacement integral in radian frequencies. The endpoint
numerator uses the left edge minus the right edge, and the change of variables
contributes the factor `1 / (2π)`. -/
theorem sLocal_displacementPairing_eq_radian
    (χ : PontryaginDual Jₛ) (h : 𝓢(ℝ, ℂ)) (a b : ℝ) (hab : a ≤ b) :
    displacementPairing(χ,h,a,b) = radianDisplacementPairing(χ,h,a,b) := by
  let k : ℝ := 2 * Real.pi
  have hk : 0 < k := by dsimp [k]; positivity
  let G (t : ℝ) : ℂ := (Complex.exp (-(t : ℂ) * Complex.I * (a : ℂ)) -
      Complex.exp (-(t : ℂ) * Complex.I * (b : ℂ))) / (t : ℂ) ^ 2 *
      (phaseCorrelation(χ,h,t / k) - h 0)
  have hNe : ∀ᵐ u : ℝ ∂volume, u ≠ 0 := by rw [ae_iff]; simp
  calc
    _ = ∫ u : ℝ, G (k * u) := by
      apply integral_congr_ae
      filter_upwards [hNe] with u hu
      let r : ℂ := ((k * u : ℝ) : ℂ)
      let c : ℂ := -r * Complex.I
      have hr : r ≠ 0 := Complex.ofReal_ne_zero.mpr (mul_ne_zero hk.ne' hu)
      have hc : c ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hr) Complex.I_ne_zero
      have hExp (x : ℝ) : Complex.exp ((↑(-2 * Real.pi * x * u) : ℂ) * Complex.I) =
          Complex.exp (c * (x : ℂ)) := by
        congr 1
        dsimp [c, r, k]
        push_cast
        ring
      have hObs : observeInterval(a,b,u) =
          (Complex.exp (c * (b : ℂ)) - Complex.exp (c * (a : ℂ))) / c := by
        simp_rw [hExp]
        rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
          integral_exp_mul_complex hc]
      have hDen : -(2 * (Real.pi : ℂ) * Complex.I) * (u : ℂ) = c := by
        dsimp [c, r, k]
        push_cast
        ring
      have hc2 : c * c = -(r ^ 2) := by
        calc
          _ = r ^ 2 * (Complex.I * Complex.I) := by dsimp [c]; ring
          _ = _ := by rw [Complex.I_mul_I, mul_neg_one]
      have huScale : k * u / k = u := by field_simp [hk.ne']
      dsimp only [G]
      rw [huScale, hObs, hDen, div_div, hc2, div_neg, ← neg_div, neg_sub]
    _ = _ := by
      rw [Measure.integral_comp_mul_left, abs_of_nonneg (inv_nonneg.mpr hk.le),
        Complex.real_smul, Complex.ofReal_inv]

set_option maxHeartbeats 600000 in
/-- The observed centered relative phase trace is a displacement integral.
The inner correlation uses the original frequency and its translate. Its
constant term is the convolution test at zero. -/
theorem hilbertTrace_sLocal_unregularizedPhase_interval_displacement
    (χ : PontryaginDual Jₛ) (h : 𝓢(ℝ, ℂ)) (Ch E U V : FlatOp)
    (hCh : ∀ v : FlatL2, (Ch v : ℝ → ℂ) =ᵐ[volume] fun x ↦ ∫ y, h (x - y) * v y)
    (hE : ∀ v : FlatL2, (E v : ℝ → ℂ) =ᵐ[volume]
      fun x ↦ (((if 0 ≤ x then 1 else 0) : ℝ) : ℂ) * v x)
    (hU : ∀ v : FlatL2, (F₂ (U v) : ℝ → ℂ) =ᵐ[volume]
      fun ξ ↦ star (Phase(χ) ξ) * F₂ v ξ)
    (hUV : U * V = 1) (D : nuclearEndomorphisms FlatL2)
    (hD : D.val = Ch * (V * E * U - E)) (a b : ℝ) (hab : a ≤ b) :
    let P := l2IndicatorMultiplier volume (Icc a b) measurableSet_Icc
    hilbertTrace ⟨P * D.val, mul_mem_nuclearEndomorphisms_left P D⟩ =
      displacementPairing(χ,h,a,b) := by
  intro P
  let phase := Phase(χ)
  let H : 𝓢(ℝ, ℂ) := 𝓕 h
  let α : ℂ := 2 * (Real.pi : ℂ) * Complex.I
  let q (t : ℝ) := observeInterval(a,b,t)
  let W (p : ℝ × ℝ) : ℂ := q (p.1 - p.2) * (H p.2 *
    (phase p.2 * star (phase p.1) - 1) / (α * (p.2 - p.1 : ℝ)))
  have hW : Integrable W ν₂ := integrable_sLocal_phase_interval_fourier_pair χ h a b hab
  rw [hilbertTrace_sLocal_unregularizedPhase_interval χ h Ch E U V hCh hE hU hUV D hD a b hab]
  change (∫ p, W p ∂ν₂) = _
  let G (p : ℝ × ℝ) := W (p.1 + p.2, p.2)
  have hAdd := measurePreserving_add_prod (volume : Measure ℝ) volume
  have hG : Integrable G ν₂ := hAdd.integrable_comp_of_integrable hW
  have hMap : (∫ p, W p ∂ν₂) = ∫ p, G p ∂ν₂ := by
    have hm : AEStronglyMeasurable W
        ((ν₂).map (fun p : ℝ × ℝ ↦ (p.1 + p.2, p.2))) := by
      rw [hAdd.map_eq]
      exact hW.aestronglyMeasurable
    have he := integral_map (μ := ν₂) hAdd.measurable.aemeasurable (f := W) hm
    rw [hAdd.map_eq] at he
    exact he
  have hRow (t x : ℝ) :
      G (t, x) = q t / (-α * (t : ℂ)) * (H x * (phase x * star (phase (x + t)) - 1)) := by
    dsimp only [G, W]
    rw [add_sub_cancel_right, show x - (t + x) = -t by ring, add_comm t x, Complex.ofReal_neg, mul_neg,
      neg_mul]
    ring
  have hH : (∫ x : ℝ, H x) = h 0 := by
    have hInv : (𝓕⁻ H : 𝓢(ℝ, ℂ)) 0 = h 0 :=
      congrArg (fun f : 𝓢(ℝ, ℂ) ↦ f 0) (FourierTransform.fourierInv_fourier_eq h)
    rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg,
      Real.fourier_real_eq_integral_exp_smul] at hInv
    simpa using hInv
  have hp (ξ : ℝ) : ‖phase ξ‖ = 1 :=
    sLocalRhoFactor_norm_criticalLine χ _ (by
      norm_num [sLocalRadialThetaCriticalParameter, Complex.sub_re, Complex.mul_re])
  have hCont : Continuous phase := (sLocal_unregularizedPhase_hasTemperateGrowth χ).1.continuous
  rw [hMap, integral_prod G hG]
  apply integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  simp_rw [hRow, integral_const_mul]
  have hCorr : Integrable (fun x : ℝ ↦ H x * (phase x * star (phase (x + t)))) := by
    refine H.integrable.mul_bdd (c := 1) ?_ (ae_of_all _ fun x ↦ ?_)
    · exact (hCont.mul (Complex.continuous_conj.comp (hCont.comp (continuous_id.add
        continuous_const)))).aestronglyMeasurable
    · simp [hp]
  have hNum : (∫ x : ℝ, H x * (phase x * star (phase (x + t)) - 1)) =
      (∫ x : ℝ, H x * (phase x * star (phase (x + t)))) - h 0 := by
    simp_rw [mul_sub, mul_one]
    rw [integral_sub hCorr (H.integrable (μ := volume)), hH]
  rw [hNum]

private theorem flatIntervalObservation_translate
    (T : ℝ → FlatOp)
    (hT : ∀ s v, (T s v : ℝ → ℂ) =ᵐ[volume] fun x ↦ v (x - s))
    (a b s : ℝ) :
    T (-s) * l2IndicatorMultiplier volume (Icc a b) measurableSet_Icc * T s =
      l2IndicatorMultiplier volume (Icc (a - s) (b - s)) measurableSet_Icc := by
  let I := Icc a b
  let J := Icc (a - s) (b - s)
  let P := l2IndicatorMultiplier volume I measurableSet_Icc
  let Q := l2IndicatorMultiplier volume J measurableSet_Icc
  apply ContinuousLinearMap.ext
  intro v
  apply Lp.ext
  have hShift := (flatPhaseTranslation_measurePreserving (-s)).quasiMeasurePreserving
  filter_upwards [hT (-s) (P (T s v)),
    hShift.ae_eq_comp (l2IndicatorMultiplier_ae volume I measurableSet_Icc (T s v)),
    hShift.ae_eq_comp (hT s v),
    l2IndicatorMultiplier_ae volume J measurableSet_Icc v] with x hx hP hv hQ
  change T (-s) (P (T s v)) x = Q v x
  change P (T s v) (x - -s) = I.indicator (T s v : ℝ → ℂ) (x - -s) at hP
  change T s v (x - -s) = v (x - -s - s) at hv
  rw [hx, hP, hQ]
  have hmem : x - -s ∈ I ↔ x ∈ J := by
    change a ≤ x - -s ∧ x - -s ≤ b ↔ a - s ≤ x ∧ x ≤ b - s
    simp only [sub_neg_eq_add, sub_le_iff_le_add, le_sub_iff_add_le]
  by_cases hx' : x ∈ J
  · rw [indicator_of_mem (hmem.mpr hx'), indicator_of_mem hx', hv, sub_neg_eq_add,
      add_sub_cancel_right]
  · rw [indicator_of_notMem (fun hx'' ↦ hx' (hmem.mp hx'')), indicator_of_notMem hx']

set_option maxHeartbeats 600000 in
/-- The interval-observed sharp band has two signed displacement integrals.
Each integral uses the physical observation translated by its own edge. -/
theorem exists_sLocal_sharpBandPhaseTrace_interval_displacement
    (χ : PontryaginDual Jₛ) (h : 𝓢(ℝ, ℂ)) :
    let E₀ := l2IndicatorMultiplier volume (Ici (0 : ℝ)) measurableSet_Ici
    ∃ (C U V : FlatOp) (D : nuclearEndomorphisms FlatL2),
      (∀ v : FlatL2, (C v : ℝ → ℂ) =ᵐ[volume] fun x ↦ ∫ y, h (x - y) * v y) ∧
      U.adjoint = V ∧ U * V = 1 ∧ V * U = 1 ∧
      (∀ v : FlatL2, (F₂ (U v) : ℝ → ℂ) =ᵐ[volume]
        fun ξ ↦ star (Phase(χ) ξ) * F₂ v ξ) ∧
      D.val = C * (V * E₀ * U - E₀) ∧
      ∀ a b : ℝ, a ≤ b → ∀ c d : ℝ, c ≤ d →
        let B := l2IndicatorMultiplier volume (Ico a b) measurableSet_Ico
        let P := l2IndicatorMultiplier volume (Icc c d) measurableSet_Icc
        ∃ N : nuclearEndomorphisms FlatL2,
          N.val = P * C * (V * B * U - B) ∧
          hilbertTrace N = displacementPairing(χ,h,c - a,d - a) -
            displacementPairing(χ,h,c - b,d - b) := by
  intro E₀
  obtain ⟨C, U, V, D, T, hC, hAdj, hUV, hVU, hU, hT, _, hD, _, hBand⟩ :=
    exists_sLocal_sharpBandPhaseTrace_orderZero χ h
  have hE (v : FlatL2) : (E₀ v : ℝ → ℂ) =ᵐ[volume]
      fun x ↦ (((if 0 ≤ x then 1 else 0) : ℝ) : ℂ) * v x := by
    filter_upwards [l2IndicatorMultiplier_ae volume (Ici (0 : ℝ)) measurableSet_Ici v] with x hx
    change E₀ v x = (Ici (0 : ℝ)).indicator (v : ℝ → ℂ) x at hx
    rw [hx]
    by_cases h : 0 ≤ x <;> simp [h]
  refine ⟨C, U, V, D, hC, hAdj, hUV, hVU, hU, hD, ?_⟩
  intro a b hab c d hcd B P
  obtain ⟨N, L, R, hN, hL, hR, hTrace⟩ := hBand a b hab P
  have hEdge (s : ℝ) (A : nuclearEndomorphisms FlatL2)
      (hA : A.val = T (-s) * P * T s * D.val) :
      hilbertTrace A = displacementPairing(χ,h,c - s,d - s) := by
    let Q := l2IndicatorMultiplier volume (Icc (c - s) (d - s)) measurableSet_Icc
    have hEq : A = leftNuclear Q D := by
      apply Subtype.ext
      change A.val = Q * D.val
      rw [hA, flatIntervalObservation_translate T hT c d s]
    rw [hEq]
    exact hilbertTrace_sLocal_unregularizedPhase_interval_displacement χ h C E₀ U V
      hC hE hU hUV D hD (c - s) (d - s) (sub_le_sub_right hcd s)
  refine ⟨N, hN, ?_⟩
  rw [hTrace, hEdge a L hL, hEdge b R hR]

private theorem ae_continuousAt_indicator_between_intervals (a b : ℝ) {I : Set ℝ}
    (hLo : Ioo a b ⊆ I) (hHi : I ⊆ Icc a b) :
    ∀ᵐ x ∂(volume : Measure ℝ), ContinuousAt (I.indicator (fun _ ↦ (1 : ℝ))) x := by
  filter_upwards [(volume : Measure ℝ).ae_ne a, (volume : Measure ℝ).ae_ne b] with x hxa hxb
  by_cases hx : x ∈ Icc a b
  · have hInt : ∀ᶠ y in 𝓝 x, y ∈ Ioo a b :=
      Ioo_mem_nhds (lt_of_le_of_ne hx.1 hxa.symm) (lt_of_le_of_ne hx.2 hxb)
    exact continuousAt_const.congr_of_eventuallyEq
      (hInt.mono fun y hy ↦ indicator_of_mem (hLo hy) _)
  · have hOut : ∀ᶠ y in 𝓝 x, y ∉ Icc a b := isClosed_Icc.isOpen_compl.mem_nhds hx
    exact continuousAt_const.congr_of_eventuallyEq
      (hOut.mono fun y hy ↦ indicator_of_notMem (fun hy' ↦ hy (hHi hy')) _)

set_option maxHeartbeats 600000 in
/-- Adding the pure masked convolution to the observed relative phase restores
the full flat sharp band, with its explicit Weyl contact term. -/
theorem exists_flat_sharpBandPhaseTrace_addWeyl
    (h : 𝓢(ℝ, ℂ)) (C U V : FlatOp)
    (hC : ∀ v : FlatL2, (C v : ℝ → ℂ) =ᵐ[volume] fun x ↦ ∫ y, h (x - y) * v y)
    (a b c d : ℝ) (N : nuclearEndomorphisms FlatL2) :
    let B := l2IndicatorMultiplier volume (Ico a b) measurableSet_Ico
    let P := l2IndicatorMultiplier volume (Icc c d) measurableSet_Icc
    N.val = P * C * (V * B * U - B) →
    ∃ Z : nuclearEndomorphisms FlatL2, Z.val = P * C * V * B * U ∧
      hilbertTrace Z =
        h 0 * ((volume : Measure ℝ) (Icc c d ∩ Ico a b)).toReal + hilbertTrace N := by
  intro B P hN
  let I := Icc c d
  let J := Ico a b
  let ρ := I.indicator (fun _ ↦ (1 : ℝ))
  let β := J.indicator (fun _ ↦ (1 : ℝ))
  have hρm : Measurable ρ := measurable_const.indicator measurableSet_Icc
  have hβm : Measurable β := measurable_const.indicator measurableSet_Ico
  have hρ (x : ℝ) : |ρ x| ≤ 1 := by by_cases hx : x ∈ I <;> simp [ρ, hx]
  have hβ (x : ℝ) : |β x| ≤ 1 := by by_cases hx : x ∈ J <;> simp [β, hx]
  have hρsupp (x : ℝ) (hx : x ∉ I) : ρ x = 0 := indicator_of_notMem hx _
  have hβsupp (x : ℝ) (hx : x < a) : β x = 0 :=
    indicator_of_notMem (fun hx' : x ∈ J ↦ hx.not_ge hx'.1) _
  have hρcont : ∀ᵐ x ∂volume, ContinuousAt ρ x :=
    ae_continuousAt_indicator_between_intervals c d (fun _ h ↦ ⟨h.1.le, h.2.le⟩) (fun _ h ↦ h)
  have hβcont : ∀ᵐ x ∂volume, ContinuousAt β x :=
    ae_continuousAt_indicator_between_intervals a b Ioo_subset_Ico_self Ico_subset_Icc_self
  have hP (v : FlatL2) : (P v : ℝ → ℂ) =ᵐ[volume] fun x ↦ (ρ x : ℂ) * v x := by
    refine (l2IndicatorMultiplier_ae volume I measurableSet_Icc v).trans (ae_of_all _ fun x ↦ ?_)
    by_cases hx : x ∈ I <;> simp [ρ, hx]
  have hB (v : FlatL2) : (B v : ℝ → ℂ) =ᵐ[volume] fun x ↦ (β x : ℂ) * v x := by
    refine (l2IndicatorMultiplier_ae volume J measurableSet_Ico v).trans (ae_of_all _ fun x ↦ ?_)
    by_cases hx : x ∈ J <;> simp [β, hx]
  obtain ⟨W, hW, hTraceW⟩ := exists_flat_annularMaskConvolution_nuclearTrace
    a c d ρ β hρm hβm hρ hβ hρsupp hβsupp hρcont hβcont h P C B hP hB hC
  have hDiag : (fun x ↦ (ρ x : ℂ) * (β x : ℂ)) = (I ∩ J).indicator (fun _ ↦ (1 : ℂ)) := by
    funext x
    by_cases hx : x ∈ I <;> by_cases hy : x ∈ J <;> simp [ρ, β, hx, hy]
  rw [hDiag, integral_indicator_const _ (measurableSet_Icc.inter measurableSet_Ico),
    measureReal_def, Complex.real_smul, mul_one] at hTraceW
  refine ⟨W + N, ?_, ?_⟩
  · change W.val + N.val = P * C * V * B * U
    rw [hW, hN]
    noncomm_ring
  · obtain ⟨tr, htr⟩ := hilbertTrace_linear (H := FlatL2)
    rw [← htr, map_add, htr, htr, hTraceW]

/-- The full observed sharp band is its Weyl contact term plus the difference
of the two edge-centered displacement integrals. -/
theorem exists_sLocal_sharpBandPhaseTrace_full_displacement
    (χ : PontryaginDual Jₛ) (h : 𝓢(ℝ, ℂ)) :
    ∃ (C U V : FlatOp),
      (∀ v : FlatL2, (C v : ℝ → ℂ) =ᵐ[volume] fun x ↦ ∫ y, h (x - y) * v y) ∧
      U.adjoint = V ∧ U * V = 1 ∧ V * U = 1 ∧
      (∀ v : FlatL2, (F₂ (U v) : ℝ → ℂ) =ᵐ[volume]
        fun ξ ↦ star (Phase(χ) ξ) * F₂ v ξ) ∧
      ∀ a b : ℝ, a ≤ b → ∀ c d : ℝ, c ≤ d →
        let B := l2IndicatorMultiplier volume (Ico a b) measurableSet_Ico
        let P := l2IndicatorMultiplier volume (Icc c d) measurableSet_Icc
        ∃ Z : nuclearEndomorphisms FlatL2,
          Z.val = P * C * V * B * U ∧
          hilbertTrace Z =
            h 0 * ((volume : Measure ℝ) (Icc c d ∩ Ico a b)).toReal +
              (displacementPairing(χ,h,c - a,d - a) -
                displacementPairing(χ,h,c - b,d - b)) := by
  obtain ⟨C, U, V, _, hC, hAdj, hUV, hVU, hU, _, hBand⟩ :=
    exists_sLocal_sharpBandPhaseTrace_interval_displacement χ h
  refine ⟨C, U, V, hC, hAdj, hUV, hVU, hU, ?_⟩
  intro a b hab c d hcd B P
  obtain ⟨N, hN, hTraceN⟩ := hBand a b hab c d hcd
  obtain ⟨Z, hZ, hTraceZ⟩ := exists_flat_sharpBandPhaseTrace_addWeyl h C U V hC a b c d N hN
  exact ⟨Z, hZ, hTraceZ.trans (congrArg (_ + ·) hTraceN)⟩

/-- The full observed sharp band is the Weyl term and the difference of the
two edge contributions written in radian frequencies. -/
theorem exists_sLocal_sharpBandPhaseTrace_full_radian_displacement
    (χ : PontryaginDual Jₛ) (h : 𝓢(ℝ, ℂ)) :
    ∃ (C U V : FlatOp),
      (∀ v : FlatL2, (C v : ℝ → ℂ) =ᵐ[volume] fun x ↦ ∫ y, h (x - y) * v y) ∧
      U.adjoint = V ∧ U * V = 1 ∧ V * U = 1 ∧
      (∀ v : FlatL2, (F₂ (U v) : ℝ → ℂ) =ᵐ[volume]
        fun ξ ↦ star (Phase(χ) ξ) * F₂ v ξ) ∧
      ∀ a b : ℝ, a ≤ b → ∀ c d : ℝ, c ≤ d →
        let B := l2IndicatorMultiplier volume (Ico a b) measurableSet_Ico
        let P := l2IndicatorMultiplier volume (Icc c d) measurableSet_Icc
        ∃ Z : nuclearEndomorphisms FlatL2,
          Z.val = P * C * V * B * U ∧
          hilbertTrace Z =
            h 0 * ((volume : Measure ℝ) (Icc c d ∩ Ico a b)).toReal +
              (radianDisplacementPairing(χ,h,c - a,d - a) -
                radianDisplacementPairing(χ,h,c - b,d - b)) := by
  obtain ⟨C, U, V, hC, hAdj, hUV, hVU, hU, hBand⟩ :=
    exists_sLocal_sharpBandPhaseTrace_full_displacement χ h
  refine ⟨C, U, V, hC, hAdj, hUV, hVU, hU, ?_⟩
  intro a b hab c d hcd B P
  obtain ⟨Z, hZ, hTrace⟩ := hBand a b hab c d hcd
  exact ⟨Z, hZ, hTrace.trans (by
    rw [sLocal_displacementPairing_eq_radian χ h (c - a) (d - a) (sub_le_sub_right hcd a),
      sLocal_displacementPairing_eq_radian χ h (c - b) (d - b) (sub_le_sub_right hcd b)]
    simp only [Complex.ofReal_sub])⟩

end ExhaustFourierObservation

end IntrinsicPhaseOperatorTrace

end RiemannMasullo
