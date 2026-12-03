module

public import RiemannMasullo.Ch12_TraceGeometric.Sec1b
public import RiemannMasullo.Ch10_TraceSpectral.Sec1
public import RiemannMasullo.ForMathlib.MeasureTheory.Function.L2Space.NormalizedPullback
import RiemannMasullo.AppC_LCTVS.Sec3a_SchattenInclusion
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Weighted kernels and quotient diagonals

Normalized pullback transports the kernel of a bounded operator whenever it
has a Hilbert–Schmidt representative. For a nuclear operator, synchronized
D′ windows then transport the integrated physical Haar diagonal.
-/

public noncomputable section

open Filter Function MeasureTheory NumberField Set
open scoped ComplexConjugate ENNReal InnerProductSpace NNReal

namespace RiemannMasullo

section KernelPullback

variable {X Y : Type*}
  [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]
  [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
  [MeasurableSpace Y] [BorelSpace Y]
  {μ : Measure X} [IsFiniteMeasureOnCompacts μ] [μ.InnerRegular] [SFinite μ]
  {ν : Measure Y} [IsFiniteMeasureOnCompacts ν] [ν.InnerRegular] [SFinite ν]
  {q : X → Y} {c : ℝ≥0}

omit [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y] [BorelSpace Y]
  [IsFiniteMeasureOnCompacts ν] [ν.InnerRegular] in
private theorem kernel_ae_memLp_row (k : Lp ℂ 2 (ν.prod ν)) :
    ∀ᵐ z ∂ν, MemLp (fun t ↦ k (z, t)) 2 ν := by
  have hk := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable k)).mp (Lp.memLp k)
  filter_upwards [hk.prod_right_ae] with z hz
  exact (memLp_two_iff_integrable_sq_norm
    ((Lp.stronglyMeasurable k).comp_measurable
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable).mpr hz

/-- Conjugating an integral operator by normalized pullback and its adjoint
pulls its kernel back with the reciprocal pushforward constant. -/
private theorem integralKernelOperator_normalizedPullback_sewing
    (h : MeasurePreserving q μ ((c : ℝ≥0∞) • ν)) (hc : c ≠ 0)
    (k : Lp ℂ 2 (ν.prod ν)) (d : ℂ) :
    let U := (normalizedLpPullback h hc).toContinuousLinearMap
    let K : X × X → ℂ := fun p ↦ (d / ((c : ℝ) : ℂ)) * k (q p.1, q p.2)
    ∃ hK : MemLp K 2 (μ.prod μ),
      (integralKernelOperator μ (hK.toLp K)).val =
        d • (U ∘L (integralKernelOperator ν k).val ∘L U.adjoint) := by
  intro U K
  let s : ℂ := (Complex.ofReal (Real.sqrt (c : ℝ))⁻¹)
  have hcpos : 0 < (c : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hc)
  have hss : s * s = ((c : ℝ) : ℂ)⁻¹ := by
    rw [show s = ((Real.sqrt (c : ℝ) : ℝ) : ℂ)⁻¹ from Complex.ofReal_inv _]
    rw [← mul_inv, ← Complex.ofReal_mul, ← pow_two, Real.sq_sqrt hcpos.le]
  have hpush := h.prod h
  have hprod :
      (((c : ℝ≥0∞) • ν).prod ((c : ℝ≥0∞) • ν)) = (((c * c : ℝ≥0) : ℝ≥0∞) • (ν.prod ν)) := by
    rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul, ENNReal.coe_mul]
  have hpull : MemLp (fun p : X × X ↦ k (q p.1, q p.2)) 2 (μ.prod μ) := by
    have hk : MemLp (k : Y × Y → ℂ) 2
        (((c : ℝ≥0∞) • ν).prod ((c : ℝ≥0∞) • ν)) := by
      rw [hprod]
      exact (Lp.memLp k).smul_measure_nnreal
    exact hk.comp_measurePreserving hpush
  have hK : MemLp K 2 (μ.prod μ) := hpull.const_mul _
  refine ⟨hK, ?_⟩
  ext f : 1
  apply Lp.ext
  let v := U.adjoint f
  let a := (integralKernelOperator ν k).val v
  have lift_ae {P : Y → Prop} (hp : ∀ᵐ y ∂ν, P y) : ∀ᵐ x ∂μ, P (q x) :=
    h.quasiMeasurePreserving.ae (Measure.smul_absolutelyContinuous.ae_le hp)
  have hag : (U a : X → ℂ) =ᵐ[μ] fun x ↦ s * a (q x) :=
    normalizedLpPullback_ae h hc a
  filter_upwards [integralKernelOperator_apply μ (hK.toLp K) f,
    Measure.ae_ae_of_ae_prod hK.coeFn_toLp,
    Lp.coeFn_smul d (U a), hag, lift_ae (kernel_ae_memLp_row k),
    lift_ae (integralKernelOperator_apply ν k v)] with x hx hrep hsmul hu hrow hloc
  let r : Lp ℂ 2 ν := hrow.star.toLp (fun y ↦ star (k (q x, y)))
  have hr : (r : Y → ℂ) =ᵐ[ν] fun y ↦ star (k (q x, y)) :=
    hrow.star.coeFn_toLp
  have hinnerJ : ⟪r, v⟫_ℂ = ∫ y, k (q x, y) * v y ∂ν := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hr] with y hy
    simp [RCLike.inner_apply, hy, mul_comm]
  have hinnerG : ⟪U r, f⟫_ℂ = s * ∫ y, k (q x, q y) * f y ∂μ := by
    rw [L2.inner_def, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [normalizedLpPullback_ae h hc r,
      lift_ae (show ∀ᵐ y ∂ν, r y = star (k (q x, y)) from hr)] with y hy hz
    change (U r : X → ℂ) y = s * r (q y) at hy
    simp [RCLike.inner_apply, hy, hz, s, mul_left_comm, mul_comm]
  change (integralKernelOperator μ (hK.toLp K)).val f x = (d • U a : Lp ℂ 2 μ) x
  rw [hx.2, hsmul, Pi.smul_apply, smul_eq_mul, hu]
  have hleft := integral_congr_ae (hrep.mono fun y hy ↦ congrArg (· * f y) hy)
  rw [hleft]
  change (∫ y, (d / ((c : ℝ) : ℂ)) * k (q x, q y) * f y ∂μ) = d * (s * a (q x))
  rw [hloc.2, ← hinnerJ, show ⟪r, v⟫_ℂ = ⟪U r, f⟫_ℂ from U.adjoint_inner_right r f,
    hinnerG]
  simp only [mul_assoc, integral_const_mul, div_eq_mul_inv, ← hss]

/-- Equality of the sewn Hilbert–Schmidt operators identifies the underlying
positive-weight kernel representatives almost everywhere on the product. -/
private theorem integralKernelOperator_ae_eq_of_normalizedPullback_sewing
    (h : MeasurePreserving q μ ((c : ℝ≥0∞) • ν)) (hc : c ≠ 0)
    (kG : Lp ℂ 2 (μ.prod μ)) (kJ : Lp ℂ 2 (ν.prod ν)) (d : ℂ)
    (hsew : (integralKernelOperator μ kG).val =
      d • ((normalizedLpPullback h hc).toContinuousLinearMap ∘L (integralKernelOperator ν kJ).val ∘L
        (normalizedLpPullback h hc).toContinuousLinearMap.adjoint)) :
    (kG : X × X → ℂ) =ᵐ[μ.prod μ] fun p ↦ (d / ((c : ℝ) : ℂ)) * kJ (q p.1, q p.2) := by
  obtain ⟨hK, heq⟩ := integralKernelOperator_normalizedPullback_sewing h hc kJ d
  have hd := (bijective_integralKernelOperator μ).injective (Subtype.ext (hsew.trans heq.symm))
  exact hd ▸ hK.coeFn_toLp

/-- Passing to a physical Haar kernel multiplies by the input weight. A weight
pulled back from the quotient leaves the same kernel factor \(d/c\). -/
theorem haarKernel_ae_eq_of_normalizedPullback_sewing
    (μ₀ : Measure X) (w : Y → ℝ≥0) (hw : Measurable w) (hwpos : ∀ y, 0 < w y)
    (hμ : μ = μ₀.withDensity (fun x ↦ (w (q x) : ℝ≥0∞)))
    (h : MeasurePreserving q μ ((c : ℝ≥0∞) • ν)) (hc : c ≠ 0)
    (kG : Lp ℂ 2 (μ.prod μ)) (kJ : Lp ℂ 2 (ν.prod ν)) (d : ℂ)
    (hsew : (integralKernelOperator μ kG).val =
      d • ((normalizedLpPullback h hc).toContinuousLinearMap ∘L (integralKernelOperator ν kJ).val ∘L
        (normalizedLpPullback h hc).toContinuousLinearMap.adjoint)) :
    (fun p : X × X ↦ ((w (q p.2) : ℝ) : ℂ) * kG p) =ᵐ[μ₀.prod μ₀]
      fun p ↦ (d / ((c : ℝ) : ℂ)) * (((w (q p.2) : ℝ) : ℂ) * kJ (q p.1, q p.2)) := by
  have hAC : μ₀ ≪ μ := by
    rw [hμ]
    exact withDensity_absolutelyContinuous'
      (ENNReal.continuous_coe.measurable.comp (hw.comp h.measurable)).aemeasurable
      (.of_forall fun x ↦ ENNReal.coe_ne_zero.mpr (hwpos (q x)).ne')
  have hAE := (hAC.prod hAC).ae_le
    (integralKernelOperator_ae_eq_of_normalizedPullback_sewing h hc kG kJ d hsew)
  filter_upwards [hAE] with p hp
  rw [hp]
  ring

end KernelPullback

section NuclearCompression

open ContinuousLinearMap

variable {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup J] [InnerProductSpace ℂ J] [CompleteSpace J]

private theorem isNuclearOperator_of_isometry_sandwich
    (U : J →ₗᵢ[ℂ] H) {c : ℂ} (hc : c ≠ 0) (D : J →L[ℂ] J)
    (B : H →L[ℂ] H) (hB : IsNuclearOperator B)
    (hsew : B = c • (U.toContinuousLinearMap ∘L D ∘L U.toContinuousLinearMap.adjoint)) :
    IsNuclearOperator D := by
  let V := U.toContinuousLinearMap
  have hunit : V.adjoint ∘L V = ContinuousLinearMap.id ℂ J :=
    (isometry_iff_adjoint_comp_self V).mp U.isometry
  have hunit_apply (x : J) : V.adjoint (V x) = x := DFunLike.congr_fun hunit x
  have hcomp : V.adjoint ∘L (B ∘L V) = c • D := by
    rw [show B = c • (V ∘L D ∘L V.adjoint) from hsew]
    ext x : 1
    simp only [ContinuousLinearMap.comp_apply, smul_apply, map_smul, hunit_apply]
  obtain ⟨hn, _⟩ := traceNorm_sandwich_le B hB V V.adjoint
  let T : nuclearEndomorphisms J := ⟨c • D, hcomp ▸ hn⟩
  have hD_eq : (c⁻¹ • T).val = D := by
    change c⁻¹ • (c • D) = D
    rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
  exact hD_eq ▸ (c⁻¹ • T).property

end NuclearCompression

section Arithmetic

variable {F : Type*} [Field F] [NumberField F] {S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F))}

attribute [local instance] instIdeleClassMeasurableSpaceSec1 instIdeleClassBorelSpaceSec1
  instIdeleClassT2Sec1 instIdeleClassLocallyCompactSec1 instIdeleClassSecondCountableSec1
  instIdeleClassHaarMeasureSec1 instSIdeleQuotientMeasurableSpaceSec1 instSIdeleQuotientBorelSpaceSec1
  instSIdeleQuotientT2Sec1 instSIdeleQuotientLocallyCompactSec1 instSIdeleQuotientSecondCountableSec1
  instSIdeleQuotientHaarMeasureSec1

local notation "C𝔽" => IdeleClassGroup (𝓞 F) F
local notation "Jₛ" => SIdeleQuotient F S
local notation "μG" => ideleClassTamagawaMeasure F
local notation "μJ" => sLocalQuotientTamagawaMeasure F S
local notation "νG(" a "," b "," s ")" => intervalSobolevMeasure μG (logIdeleClassNorm F) a b s
local notation "νJ(" a "," b "," s ")" => intervalSobolevMeasure μJ (logSIdeleQuotientNorm F S) a b s

local notation "WG(" a "," b "," s ")" =>
  CompactIntervalSobolev μG (logIdeleClassNorm F) a b s
local notation "WJ(" a "," b "," s ")" =>
  CompactIntervalSobolev μJ (logSIdeleQuotientNorm F S) a b s

local notation "dG(" a "," b "," s ")" =>
  fun x : C𝔽 ↦ intervalSobolevDensity a b s (logIdeleClassNorm F x)

local notation "dJ(" a "," b "," s ")" =>
  fun y : Jₛ ↦ intervalSobolevDensity a b s (logSIdeleQuotientNorm F S y)

private theorem continuous_arithmeticKernelIntervalDensity (a b s : ℝ) :
    Continuous (intervalSobolevDensity a b s) := by
  unfold intervalSobolevDensity
  have ha : Continuous (fun x : ℝ ↦ Real.exp (2 * a * x)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hb : Continuous (fun x : ℝ ↦ Real.exp (2 * b * x)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  refine (ha.max hb).mul ((continuous_const.add (continuous_id.pow 2)).rpow_const ?_)
  intro x
  exact Or.inl ((show 0 < (1 : ℝ) + x ^ 2 by positivity).ne')

/-- The interval Sobolev weight is strictly positive. -/
theorem arithmeticKernelIntervalDensity_pos (a b s x : ℝ) :
    0 < intervalSobolevDensity a b s x := by
  unfold intervalSobolevDensity
  exact mul_pos (lt_max_of_lt_left (Real.exp_pos _)) (Real.rpow_pos_of_pos (by positivity) _)

/-- Continuity of the interval Sobolev weight on the idele class group. -/
theorem continuous_arithmeticKernelDensityG (a b s : ℝ) : Continuous (dG(a,b,s)) := by
  have h : Continuous (fun x : C𝔽 ↦ (((ideleClassNorm F x).val : ℝ≥0) : ℝ)) :=
    NNReal.continuous_coe.comp (Units.continuous_val.comp (continuousIdeleClassNorm F).continuous)
  exact (continuous_arithmeticKernelIntervalDensity a b s).comp
    (h.log fun x ↦ (NNReal.coe_pos.mpr (Units.zero_lt (ideleClassNorm F x))).ne')

/-- Continuity of the interval Sobolev weight on the S-local quotient. -/
theorem continuous_arithmeticKernelDensityJ (a b s : ℝ) : Continuous (dJ(a,b,s)) := by
  have h : Continuous (fun y : Jₛ ↦ (((sIdeleQuotientNorm F S y).val : ℝ≥0) : ℝ)) :=
    NNReal.continuous_coe.comp (Units.continuous_val.comp (continuousSIdeleQuotientNorm F S).continuous)
  exact (continuous_arithmeticKernelIntervalDensity a b s).comp
    (h.log fun y ↦ (NNReal.coe_pos.mpr (Units.zero_lt (sIdeleQuotientNorm F S y))).ne')

local instance instArithmeticKernelLocallyFiniteG (a b s : ℝ) :
    IsLocallyFiniteMeasure (νG(a,b,s)) :=
  IsLocallyFiniteMeasure.withDensity_ofReal (continuous_arithmeticKernelDensityG (F := F) a b s)

local instance instArithmeticKernelLocallyFiniteJ (a b s : ℝ) :
    IsLocallyFiniteMeasure (νJ(a,b,s)) :=
  IsLocallyFiniteMeasure.withDensity_ofReal (continuous_arithmeticKernelDensityJ (F := F) (S := S) a b s)

/-- At native arithmetic measures, an operator transport with the Haar ratio
identifies the physical input-weighted kernels without any scalar. -/
theorem arithmetic_physicalHaarKernel_ae_eq_of_sewn
    (q : C𝔽 →ₜ* Jₛ)
    (hn : ∀ g, sIdeleQuotientNorm F S (q g) = ideleClassNorm F g)
    {c : ℝ≥0} (hc : c ≠ 0) (a b s : ℝ)
    (hW : MeasurePreserving q (νG(a,b,s)) ((c : ℝ≥0∞) • νJ(a,b,s)))
    (kG : Lp ℂ 2 ((νG(a,b,s)).prod (νG(a,b,s))))
    (kJ : Lp ℂ 2 ((νJ(a,b,s)).prod (νJ(a,b,s))))
    (hsew : let V := (normalizedLpPullback hW hc).toContinuousLinearMap
      (integralKernelOperator (νG(a,b,s)) kG).val =
        ((c : ℝ) : ℂ) • (V ∘L (integralKernelOperator (νJ(a,b,s)) kJ).val ∘L V.adjoint)) :
    (fun p : C𝔽 × C𝔽 ↦ ((dG(a,b,s) p.2 : ℝ) : ℂ) * kG p) =ᵐ[(μG).prod μG]
      (fun p : Jₛ × Jₛ ↦ ((dJ(a,b,s) p.2 : ℝ) : ℂ) * kJ p) ∘ Prod.map q q := by
  have hWgt (x : C𝔽) : dG(a,b,s) x = dJ(a,b,s) (q x) := by
    change intervalSobolevDensity a b s (Real.log (((ideleClassNorm F x).val : ℝ≥0) : ℝ)) =
      intervalSobolevDensity a b s
        (Real.log (((sIdeleQuotientNorm F S (q x)).val : ℝ≥0) : ℝ))
    rw [hn]
  let w (y : Jₛ) : ℝ≥0 := ⟨dJ(a,b,s) y, (arithmeticKernelIntervalDensity_pos ..).le⟩
  have hw : Continuous w := (continuous_arithmeticKernelDensityJ (F := F) (S := S) a b s).subtype_mk _
  have hwpos (y : Jₛ) : 0 < w y := NNReal.coe_pos.mp (arithmeticKernelIntervalDensity_pos ..)
  have hμ : νG(a,b,s) = (μG).withDensity (fun x ↦ (w (q x) : ℝ≥0∞)) := by
    apply congrArg (μG).withDensity
    funext x
    change ENNReal.ofReal (dG(a,b,s) x) = _
    rw [hWgt x]
    exact ENNReal.ofReal_eq_coe_nnreal (arithmeticKernelIntervalDensity_pos ..).le
  have hK := haarKernel_ae_eq_of_normalizedPullback_sewing μG w hw.measurable hwpos hμ hW hc kG kJ
    ((c : ℝ) : ℂ) hsew
  have hc' : ((c : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (NNReal.coe_ne_zero.mpr hc)
  have hw_coe (y : Jₛ) : ((w y : ℝ) : ℂ) = ((dJ(a,b,s) y : ℝ) : ℂ) := rfl
  filter_upwards [hK] with p hp
  change ((dG(a,b,s) p.2 : ℝ) : ℂ) * kG p = ((dJ(a,b,s) (q p.2) : ℝ) : ℂ) * kJ (q p.1, q p.2)
  rw [hWgt p.2]
  simpa only [hw_coe, div_self hc', one_mul] using hp

private theorem arithmetic_localPhysicalHaarKernelSmoothened_integrable
    (a b s : ℝ) (k : Lp ℂ 2 ((νJ(a,b,s)).prod (νJ(a,b,s))))
    (VJ : ℕ → Set Jₛ) (hVJ : IsDPrimeSequence μJ VJ)
    (hVJm : ∀ n, MeasurableSet (VJ n))
    (hN : IsNuclearOperator (integralKernelOperator (νJ(a,b,s)) k).val) :
    Integrable (fun x ↦ dSequenceKernelSmoothening μJ VJ
      (fun p : Jₛ × Jₛ ↦ ((dJ(a,b,s) p.2 : ℝ) : ℂ) * k p) (x, x)) μJ := by
  let w (y : Jₛ) : ℝ≥0 := ⟨dJ(a,b,s) y, (arithmeticKernelIntervalDensity_pos ..).le⟩
  have hw : Continuous w := (continuous_arithmeticKernelDensityJ (F := F) (S := S) a b s).subtype_mk _
  have hp (y : Jₛ) : 0 < w y := NNReal.coe_pos.mp (arithmeticKernelIntervalDensity_pos ..)
  have hν : νJ(a,b,s) = (μJ).withDensity (fun y ↦ (w y : ℝ≥0∞)) := by
    apply congrArg (μJ).withDensity
    funext y
    exact ENNReal.ofReal_eq_coe_nnreal (arithmeticKernelIntervalDensity_pos ..).le
  have hk : (k : Jₛ × Jₛ → ℂ) =ᵐ[(νJ(a,b,s)).prod (νJ(a,b,s))] k :=
    Filter.EventuallyEq.rfl
  have hg : Continuous fun y : Jₛ ↦ ((dJ(a,b,s) y : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_arithmeticKernelDensityJ (F := F) (S := S) a b s)
  have hd := dSequenceKernelSmoothening_mul_continuous_snd_diagonal hVJ hVJm hw hp hν hk hN _ hg
  obtain ⟨hi, _⟩ := integral_dSequenceKernelSmoothening_diagonal hk hVJ hVJm hw hp hν hN
  have hiDensity : Integrable (fun x ↦ dSequenceKernelSmoothening μJ VJ k (x, x))
      ((μJ).withDensity (fun y ↦ (w y : ℝ≥0∞))) :=
    (congrArg (fun μ : Measure Jₛ ↦ Integrable (fun x ↦ dSequenceKernelSmoothening μJ VJ k (x, x)) μ) hν).mp hi
  have hiHaar := (integrable_withDensity_iff_integrable_smul hw.measurable).mp hiDensity
  apply hiHaar.congr
  filter_upwards [hd] with y hy
  rw [hy.2]
  change ((w y : ℝ) • dSequenceKernelSmoothening μJ VJ k (y, y)) =
    ((w y : ℝ) : ℂ) * dSequenceKernelSmoothening μJ VJ k (y, y)
  rw [Complex.real_smul]

/-- An isometrically transported nuclear operator has a physical Haar kernel
which pulls back without a scalar. Integrating synchronized D′ diagonals
contributes exactly the Haar volume ratio. -/
theorem arithmetic_physicalHaarKernel_diagonal_transport
    (q : C𝔽 →ₜ* Jₛ)
    (hn : ∀ g, sIdeleQuotientNorm F S (q g) = ideleClassNorm F g)
    {c : ℝ≥0} (hc : c ≠ 0) (hmap : (μG).map q = c • μJ)
    {α s : ℝ} (hW : MeasurePreserving q (νG(-α,α,s)) ((c : ℝ≥0∞) • νJ(-α,α,s)))
    (TG : WG(-α,α,s) →L[ℂ] WG(-α,α,s))
    (TJ : WJ(-α,α,s) →L[ℂ] WJ(-α,α,s))
    (kG : Lp ℂ 2 ((νG(-α,α,s)).prod (νG(-α,α,s))))
    (VG : ℕ → Set C𝔽) (VJ : ℕ → Set Jₛ)
    (hVG : IsDPrimeSequence μG VG) (hVJ : IsDPrimeSequence μJ VJ)
    (hVJm : ∀ n, MeasurableSet (VJ n))
    (hwindows : ∀ n, ((((μG) (VG n))⁻¹ • (μG).restrict (VG n)).map q) =
      ((μJ) (VJ n))⁻¹ • (μJ).restrict (VJ n)) :
    let U : WJ(-α,α,s) →ₗᵢ[ℂ] WG(-α,α,s) := normalizedLpPullback hW hc
    let V : WJ(-α,α,s) →L[ℂ] WG(-α,α,s) := U.toContinuousLinearMap
    let KG : C𝔽 × C𝔽 → ℂ := fun p ↦ ((dG(-α,α,s) p.2 : ℝ) : ℂ) * kG p
    TG =
      ((c : ℝ) : ℂ) • (V ∘L TJ ∘L V.adjoint) →
    (integralKernelOperator (νG(-α,α,s)) kG).val = TG →
    IsNuclearOperator TG →
    ∃ kJ : Lp ℂ 2 ((νJ(-α,α,s)).prod (νJ(-α,α,s))),
      let KJ : Jₛ × Jₛ → ℂ := fun p ↦ ((dJ(-α,α,s) p.2 : ℝ) : ℂ) * kJ p
      (integralKernelOperator (νJ(-α,α,s)) kJ).val = TJ ∧
      IsNuclearOperator TJ ∧
      (KG =ᵐ[(μG).prod μG] KJ ∘ Prod.map q q) ∧
      (∀ p, dSequenceKernelSmoothening μG VG KG p =
        dSequenceKernelSmoothening μJ VJ KJ (Prod.map q q p)) ∧
      Integrable (fun x ↦ dSequenceKernelSmoothening μG VG KG (x, x)) μG ∧
      Integrable (fun y ↦ dSequenceKernelSmoothening μJ VJ KJ (y, y)) μJ ∧
      (∫ x, dSequenceKernelSmoothening μG VG KG (x, x) ∂μG) =
        c • ∫ y, dSequenceKernelSmoothening μJ VJ KJ (y, y) ∂μJ := by
  intro U V KG hfac hG hNg
  have hc' : ((c : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (NNReal.coe_ne_zero.mpr hc)
  have hN := isNuclearOperator_of_isometry_sandwich U hc' TJ TG hNg hfac
  let DJ : hilbertSchmidtOperators (WJ(-α,α,s)) (WJ(-α,α,s)) :=
    ⟨TJ, mem_hilbertSchmidtOperators_of_isNuclearOperator hN⟩
  obtain ⟨kJ, hDJ⟩ := (bijective_integralKernelOperator (νJ(-α,α,s))).surjective DJ
  have hJ : (integralKernelOperator (νJ(-α,α,s)) kJ).val = TJ :=
    congrArg Subtype.val hDJ
  let KJ : Jₛ × Jₛ → ℂ := fun p ↦ ((dJ(-α,α,s) p.2 : ℝ) : ℂ) * kJ p
  refine ⟨kJ, hJ, hN, ?_⟩
  have hsew : (integralKernelOperator (νG(-α,α,s)) kG).val =
      ((c : ℝ) : ℂ) • (V ∘L (integralKernelOperator (νJ(-α,α,s)) kJ).val ∘L V.adjoint) := by
    rw [hG, hJ]
    exact hfac
  have hK : KG =ᵐ[(μG).prod μG] KJ ∘ Prod.map q q :=
    arithmetic_physicalHaarKernel_ae_eq_of_sewn q hn hc (-α) α s hW kG kJ hsew
  have hg : Continuous fun y : Jₛ ↦ ((dJ(-α,α,s) y : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_arithmeticKernelDensityJ (F := F) (S := S) (-α) α s)
  have hKJm : AEStronglyMeasurable KJ ((μJ).prod μJ) :=
    ((hg.comp continuous_snd).aestronglyMeasurable.mul
      (Lp.stronglyMeasurable kJ).aestronglyMeasurable)
  have hN' : IsNuclearOperator (integralKernelOperator (νJ(-α,α,s)) kJ).val := by
    rw [hJ]
    exact hN
  have hIntJ : Integrable (fun y ↦ dSequenceKernelSmoothening μJ VJ KJ (y, y)) μJ :=
    arithmetic_localPhysicalHaarKernelSmoothened_integrable (-α) α s kJ VJ hVJ hVJm hN'
  have hvG (n : ℕ) := (hVG.1.1 n).2.2.1.ne'
  have hfinG (n : ℕ) := (hVG.1.1 n).2.2.2.ne
  have hvJ (n : ℕ) := (hVJ.1.1 n).2.2.1.ne'
  have hfinJ (n : ℕ) := (hVJ.1.1 n).2.2.2.ne
  have hm : Measurable (q : C𝔽 → Jₛ) := q.continuous.measurable
  refine ⟨hK, dSequenceKernelSmoothening_eq_of_quotient q.toMonoidHom hm hKJm hK
    hvG hfinG hvJ hfinJ hwindows, ?_⟩
  have hh := integral_dSequenceKernelSmoothening_diagonal_eq_of_quotient q.toMonoidHom hm hKJm hK
    hvG hfinG hvJ hfinJ hwindows hmap (fun _ : Jₛ ↦ (1 : ℂ)) (by simpa only [one_mul] using hIntJ)
  exact ⟨by simpa only [one_mul] using hh.1, hIntJ, by simpa only [one_mul] using hh.2⟩

end Arithmetic

end RiemannMasullo
