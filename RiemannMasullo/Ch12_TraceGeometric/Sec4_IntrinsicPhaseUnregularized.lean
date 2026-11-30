module

public import Mathlib.Analysis.Fourier.LpSpace
public import RiemannMasullo.Ch12_TraceGeometric.Sec4_IntrinsicPhaseCrossing
public import RiemannMasullo.Ch12_TraceGeometric.Sec4_ReflectedPolarVector
import Mathlib.MeasureTheory.Group.Integral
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
import RiemannMasullo.Ch12_TraceGeometric.Sec4_ActualFixedBandTraceClass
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
import RiemannMasullo.ForMathlib.MeasureTheory.Function.L2Space.SupportProjection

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

end IntrinsicPhaseOperatorTrace

end RiemannMasullo
