module

public import RiemannMasullo.Ch05_LocalGlobal.Sec2
public import RiemannMasullo.Ch06_Complements.Sec2_Differences
import RiemannMasullo.ForMathlib.MeasureTheory.Measure.Count
import RiemannMasullo.ForMathlib.NumberTheory.NumberField.Completion.FinitePlace
import RiemannMasullo.ForMathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient
import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.LinearAlgebra.Transvection.Basic
import RiemannMasullo.ForMathlib.Analysis.Distribution.SchwartzSpace.ChangeVariables
import RiemannMasullo.ForMathlib.Analysis.Distribution.SchwartzSpace.ChangeOfVariables
import RiemannMasullo.AppC_LCTVS.Sec2a_part2
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.InnerProductSpace.Adjoint
import RiemannMasullo.External.FermatDixmierMalliavin.OneVariable
import RiemannMasullo.ForMathlib.Analysis.LocallyConvex.InfiniteSum
import RiemannMasullo.ForMathlib.Analysis.Distribution.DixmierMalliavin
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import RiemannMasullo.ForMathlib.NumberTheory.NumberField.InfiniteAdeleRing
import Mathlib.Topology.Algebra.Nonarchimedean.TotallyDisconnected
import Mathlib.Topology.Algebra.IsOpenUnits
import Mathlib.Algebra.Module.ZLattice.Summable

/-! # Kernels of global and S-local periodization

Masullo, §6.2, pp. 285–293. The finite set in Lean indexes the finite places.
Every S-local space also includes all infinite places.
-/

@[expose] public noncomputable section

namespace RiemannMasullo

open Function IsDedekindDomain MeasureTheory NumberField Set Topology
open scoped NumberField.AdeleRing ContDiff

set_option quotPrecheck false

variable (F : Type*) [Field F] [NumberField F]
local notation "Places" => HeightOneSpectrum (𝓞 F)
variable (S : Finset (HeightOneSpectrum (𝓞 F)))
local notation "G" => (SAdeleRing F S)ˣ
local notation "Γ" => (Set.integer (S : Set Places) F)ˣ
local notation "J" => SIdeleQuotient F S
local notation "Eₛ(" T ")" => SchwartzBruhat (Multiplicative (SAdeleRing F T))
local notation "E𝔽" => SchwartzBruhat (Multiplicative 𝔸[F])

attribute [local instance] instT2SIdeleCh06Sec1 instLocallyCompactSIdeleCh06Sec1

local notation "D" => BruhatCompactSupport G
local notation "classOf" => (QuotientGroup.mk : G → J)

local notation "testDifferences(" A ")" =>
  (⨆ γ ∈ A, LinearMap.range (LinearMap.id -
    sIdeleTestTranslate F S (sUnitEmbedding F S γ)))

open scoped ENNReal in
/-- Translate each summand in the theta integral and control the absolute sum
through the compact support of the original test. -/
private theorem sLocalTheta_testConvolution_upstairs (h : D) (f : Eₛ(S)) (x : G) :
    let μ := sMultiplicativeTamagawaMeasure F S
    let P := (sIdeleTestPeriodization F S h).val
    let u (y : G) := P (classOf y) * f (Multiplicative.ofAdd (y⁻¹ * x).val)
    Integrable u μ ∧
      sLocalAdelicTheta F S (sLocalTestConvolution F S h f) x = ∫ y, u y ∂μ := by
  dsimp only
  let : MeasurableSpace (SAdeleRing F S) := instMeasurableSpaceSAdeleRing F S
  let μ := sMultiplicativeTamagawaMeasure F S
  let : BorelSpace G := sIdeleTest_borelSpace F S
  let : μ.IsHaarMeasure := sMultiplicativeTamagawaMeasure_isHaarMeasure
  let : Countable F := Countable.of_moduleFinite (R := ℚ)
  let : Countable Γ := Units.val_injective.countable
  let v (y : G) := f (Multiplicative.ofAdd y.val)
  have hv : Continuous v := (continuous_schwartzBruhat_apply f).comp
    (continuous_ofAdd.comp Units.continuous_val)
  let z (y : G) := y⁻¹ * x
  have hz : Continuous z := continuous_inv.mul continuous_const
  let t (γ : Γ) (y : G) := v (sUnitEmbedding F S γ * y)
  have ht (γ : Γ) : Continuous (t γ) := hv.comp (continuous_const.mul continuous_id)
  have hsum (y : G) : Summable (fun γ : Γ ↦ ‖t γ y‖) :=
    (sLocalAdelicTheta_summableUniformlyOn_norm F S f {y} isCompact_singleton).summable rfl
  have hnorm : Continuous (fun y : G ↦ ∑' γ : Γ, ‖t γ y‖) := by
    have hu : HasSumLocallyUniformly (fun γ : Γ ↦ fun y ↦ ‖t γ y‖)
        (fun y ↦ ∑' γ : Γ, ‖t γ y‖) :=
      hasSumLocallyUniformly_of_forall_compact fun K hK ↦
        (sLocalAdelicTheta_summableUniformlyOn_norm F S f K hK).hasSumUniformlyOn
    exact hu.continuous (Filter.Eventually.of_forall fun B ↦
      continuous_finsetSum B fun γ _ ↦ (ht γ).norm).frequently
  let a (γ : Γ) (y : G) := h.val y * t γ (z y)
  let b (γ : Γ) (y : G) := h.val (sUnitEmbedding F S γ * y) * v (z y)
  let P := (sIdeleTestPeriodization F S h).val
  let u (y : G) := P (classOf y) * v (z y)
  have ha (γ : Γ) : Continuous (a γ) :=
    (bruhatCompactSupport_continuous_value h).mul ((ht γ).comp hz)
  have hb (γ : Γ) : Continuous (b γ) :=
    ((bruhatCompactSupport_continuous_value h).comp (continuous_const.mul continuous_id)).mul (hv.comp hz)
  have hP : Continuous P := bruhatCompactSupport_continuous_value (sIdeleTestPeriodization F S h)
  have hu : Continuous u := (hP.comp QuotientGroup.continuous_mk).mul (hv.comp hz)
  have hs (γ : Γ) (y : G) : b γ ((sUnitEmbedding F S γ)⁻¹ * y) = a γ y := by
    dsimp only [a, b, t, z]
    rw [mul_inv_cancel_left, mul_inv_rev, inv_inv,
      mul_comm y⁻¹ (sUnitEmbedding F S γ), mul_assoc]
  have hpoint (y : G) : (∑' γ : Γ, b γ y) = u y := by
    dsimp only [b, u]
    rw [tsum_mul_right, (sIdeleTestPeriodization_hasSum F S h y).tsum_eq]
  let c (y : G) := ‖h.val y‖ * (∑' γ : Γ, ‖t γ (z y)‖)
  have hc : Integrable c μ :=
    ((bruhatCompactSupport_continuous_value h).norm.mul (hnorm.comp hz)).integrable_of_hasCompactSupport
      (h.property.2.norm.mul_right)
  have hcn (y : G) : 0 ≤ c y :=
    mul_nonneg (norm_nonneg _) (tsum_nonneg fun _ ↦ norm_nonneg _)
  have hpointNorm (y : G) : (∑' γ : Γ, ‖a γ y‖ₑ) = ENNReal.ofReal (c y) := by
    calc
      _ = ∑' γ : Γ, ENNReal.ofReal (‖h.val y‖ * ‖t γ (z y)‖) :=
        tsum_congr fun γ ↦ by rw [← norm_mul, ofReal_norm]
      _ = _ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg
          (fun γ : Γ ↦ mul_nonneg (norm_nonneg (h.val y)) (norm_nonneg (t γ (z y))))
          ((hsum (z y)).mul_left ‖h.val y‖), tsum_mul_left]
  have haFin : (∑' γ : Γ, ∫⁻ y, ‖a γ y‖ₑ ∂μ) < ⊤ := by
    rw [← lintegral_tsum (fun γ ↦ (ha γ).eNorm.aemeasurable)]
    simp_rw [hpointNorm]
    rw [← ofReal_integral_eq_lintegral_ofReal hc (Filter.Eventually.of_forall hcn)]
    exact ENNReal.ofReal_lt_top
  have hbFin : (∑' γ : Γ, ∫⁻ y, ‖b γ y‖ₑ ∂μ) < ⊤ := by
    refine lt_of_eq_of_lt (tsum_congr fun γ ↦ ?_) haFin
    rw [← lintegral_mul_left_eq_self (μ := μ) (fun y ↦ ‖b γ y‖ₑ) (sUnitEmbedding F S γ)⁻¹]
    simp_rw [hs]
  refine ⟨⟨hu.aestronglyMeasurable, hasFiniteIntegral_iff_eNorm.mpr ?_⟩, ?_⟩
  · calc
      _ ≤ ∫⁻ y, ∑' γ : Γ, ‖b γ y‖ₑ ∂μ := lintegral_mono fun y ↦
        (congrArg (fun w : ℂ ↦ ‖w‖ₑ) (hpoint y).symm).trans_le eNorm_tsum_le_tsum_eNorm
      _ < ⊤ := by rw [lintegral_tsum (fun γ ↦ (hb γ).eNorm.aemeasurable)]; exact hbFin
  · rw [sLocalAdelicTheta_apply]
    change (∑' γ : Γ, sLocalTestConvolution F S h f
      (Multiplicative.ofAdd (sUnitEmbedding F S γ * x).val)) = ∫ y, u y ∂μ
    calc
      _ = ∑' γ : Γ, ∫ y, a γ y ∂μ := by
        refine tsum_congr fun γ ↦ integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
        change h.val y *
          schwartzBruhatUnitTranslate y f (Multiplicative.ofAdd (sUnitEmbedding F S γ * x).val) =
          a γ y
        rw [schwartzBruhatUnitTranslate_apply]
        change h.val y * v (y⁻¹ * (sUnitEmbedding F S γ * x)) = _
        rw [mul_left_comm]
      _ = ∑' γ : Γ, ∫ y, b γ y ∂μ := by
        refine tsum_congr fun γ ↦ ?_
        rw [← integral_mul_left_eq_self (μ := μ) (b γ) (sUnitEmbedding F S γ)⁻¹]
        simp_rw [hs]
      _ = _ := by
        rw [← integral_tsum (fun γ ↦ (hb γ).aestronglyMeasurable) hbFin.ne]
        exact integral_congr_ae (Filter.Eventually.of_forall hpoint)

/-- Paper: Equation (6.2.1.1), p. 286. The unfolded idelic integral and the quotient
convolution both converge absolutely. -/
theorem sLocalTheta_testConvolution_integrable (h : D) (f : Eₛ(S)) (x : G) :
    let P := (sIdeleTestPeriodization F S h).val
    Integrable (fun y : G ↦ P (classOf y) * f (Multiplicative.ofAdd (y⁻¹ * x).val))
        (sMultiplicativeTamagawaMeasure F S) ∧
      Integrable (fun q : J ↦ P q * sLocalAdelicThetaOnClasses F S f (q⁻¹ * classOf x))
        (sLocalQuotientTamagawaMeasure F S) := by
  let P := (sIdeleTestPeriodization F S h).val
  let ν := sLocalQuotientTamagawaMeasure F S
  let : MeasurableSpace J := instQuotientMeasurableSec3 F S
  let : BorelSpace J := ⟨rfl⟩
  let : ν.IsHaarMeasure := sLocalQuotientTamagawaMeasure_isWeil.1
  have hP : Continuous P := bruhatCompactSupport_continuous_value (sIdeleTestPeriodization F S h)
  refine ⟨(sLocalTheta_testConvolution_upstairs F S h f x).1, ?_⟩
  exact (hP.mul ((sLocalAdelicThetaOnClasses F S f).continuous.comp
    (continuous_inv.mul continuous_const))).integrable_of_hasCompactSupport
      (sIdeleTestPeriodization F S h).property.2.mul_right

attribute [local instance] instQuotientMeasurableSec3 in
/-- Paper: Equation (6.2.1.1), p. 286. The theta of π(h)f unfolds to the integral on
the ideles and then to convolution of the two periodizations for quotient Haar measure. -/
theorem sLocalTheta_testConvolution (h : D) (f : Eₛ(S)) (x : G) :
    let P := (sIdeleTestPeriodization F S h).val
    let upstairs := ∫ y : G, P (classOf y) * f (Multiplicative.ofAdd (y⁻¹ * x).val)
      ∂sMultiplicativeTamagawaMeasure F S
    sLocalAdelicTheta F S (sLocalTestConvolution F S h f) x = upstairs ∧
      upstairs = lcaConvolution (sLocalQuotientTamagawaMeasure F S) P
        (sLocalAdelicThetaOnClasses F S f) (classOf x) := by
  let Δ := sProjectedDiagonal F S
  let : MeasurableSpace (SAdeleRing F S) := instMeasurableSpaceSAdeleRing F S
  let μ := sMultiplicativeTamagawaMeasure F S
  let ν := sLocalQuotientTamagawaMeasure F S
  let : BorelSpace G := sIdeleTest_borelSpace F S
  let : DiscreteTopology Δ := discreteTopology_sProjectedDiagonal
  let : μ.IsHaarMeasure := sMultiplicativeTamagawaMeasure_isHaarMeasure
  let : μ.Regular := sMultiplicativeTamagawaMeasure_regular
  let : (Measure.count : Measure Δ).IsHaarMeasure := count_isHaarMeasure_of_discreteTopology
  let : (Measure.count : Measure Δ).Regular := count_regular_of_discreteTopology
  let : Countable F := Countable.of_moduleFinite (R := ℚ)
  let : Countable Γ := Units.val_injective.countable
  let : Countable Δ := Countable.of_equiv Γ (sUnitDiagonalEquiv F S)
  let P := (sIdeleTestPeriodization F S h).val
  let u (y : G) := P (classOf y) * f (Multiplicative.ofAdd (y⁻¹ * x).val)
  change sLocalAdelicTheta F S (sLocalTestConvolution F S h f) x = (∫ y, u y ∂μ) ∧
    (∫ y, u y ∂μ) = lcaConvolution ν P (sLocalAdelicThetaOnClasses F S f) (classOf x)
  refine ⟨(sLocalTheta_testConvolution_upstairs F S h f x).2, ?_⟩
  have hu : Integrable u μ := (sLocalTheta_testConvolution_integrable F S h f x).1
  refine (weilQuotientIntegral_L1 Δ isClosed_sProjectedDiagonal μ Measure.count ν
    sLocalQuotientTamagawaMeasure_isWeil hu).2.2.trans ?_
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun q ↦ ?_
  let w (k : Δ) := f (Multiplicative.ofAdd ((q.out * k.val)⁻¹ * x).val)
  let y := q.out⁻¹ * x
  let e := (Equiv.inv Γ).trans (sUnitDiagonalEquiv F S)
  have he (γ : Γ) : w (e γ) = f (Multiplicative.ofAdd (sUnitEmbedding F S γ * y).val) := by
    change f (Multiplicative.ofAdd ((q.out * sUnitEmbedding F S γ⁻¹)⁻¹ * x).val) = _
    rw [mul_inv_rev, map_inv, inv_inv, mul_assoc]
  have hq : classOf q.out = q := QuotientGroup.out_eq' q
  have hcoset (k : Δ) : classOf (q.out * k.val) = q :=
    (QuotientGroup.mk_mul_of_mem q.out k.property).trans hq
  have hys : HasSum (fun γ : Γ ↦ f (Multiplicative.ofAdd (sUnitEmbedding F S γ * y).val))
      (sLocalAdelicTheta F S f y) :=
    (sLocalAdelicTheta_hasSumUniformlyOn F S f {y} isCompact_singleton).hasSum rfl
  have hyNorm : Summable (fun γ : Γ ↦ ‖f (Multiplicative.ofAdd (sUnitEmbedding F S γ * y).val)‖) :=
    (sLocalAdelicTheta_summableUniformlyOn_norm F S f {y} isCompact_singleton).summable rfl
  have hw : Integrable w Measure.count := integrable_count_iff.mpr
    ((e.summable_iff).mp (hyNorm.congr fun γ ↦ (congrArg norm (he γ)).symm))
  calc
    lcaCosetIntegral Δ Measure.count u q = ∫ k : Δ, P q * w k ∂Measure.count := by
      change (∫ k : Δ, u (q.out * k.val) ∂Measure.count) = _
      exact integral_congr_ae (Filter.Eventually.of_forall fun k ↦ by
        dsimp only [u]; rw [hcoset])
    _ = P q * (∑' k : Δ, w k) := by
      rw [integral_const_mul, integral_countable hw]
      simp only [count_real_singleton, one_smul]
    _ = P q * sLocalAdelicThetaOnClasses F S f (q⁻¹ * classOf x) := by
      rw [← e.tsum_eq w]
      have hs : HasSum (fun γ : Γ ↦ w (e γ)) (sLocalAdelicTheta F S f y) := hys.congr_fun he
      rw [hs.tsum_eq, ← sLocalAdelicThetaOnClasses_mk]
      change P q * sLocalAdelicThetaOnClasses F S f
        (classOf (q.out⁻¹ * x)) = _
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, hq]

section FiniteTemplateFactorization

open Filter
open scoped Classical NNReal

namespace DirectionalFactorization

section Coefficients
variable {E : Type*} [AddCommGroup E] [Module ℂ E]
variable (p : ℕ → Seminorm ℂ E) (derivOp : E →ₗ[ℂ] E)
variable (threshold : (n : ℕ) → (Fin n → ℝ) → ℝ)
variable (initial : E)

private noncomputable def coefficient (n : ℕ) (state : (ℕ → ℝ) × E) : ℝ :=
  min (threshold n fun i ↦ state.1 i) (1 / (2 ^ n * (1 + ∑ i ∈ Finset.range (n+1), p i (derivOp (derivOp state.2)))))

private noncomputable def approximants : ℕ → (ℕ → ℝ) × E
  | 0 => (0, initial)
  | n + 1 =>
    let last := approximants n
    let a := coefficient p derivOp threshold n last
    (update last.1 n a, last.2 - ((a ^ 2 : ℝ) : ℂ) • derivOp (derivOp last.2))

private theorem coefficients_agree (i N : ℕ) (hi : i < N) :
    (approximants p derivOp threshold initial N).1 i =
      coefficient p derivOp threshold i (approximants p derivOp threshold initial i) := by
  induction N with
  | zero => omega
  | succ N ih =>
    rw [approximants]
    dsimp only
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | rfl
    · rw [Function.update_of_ne h.ne]
      exact ih h
    · exact Function.update_self ..

private theorem coefficient_pos (hthreshold : ∀ n v, 0 < threshold n v) (n : ℕ)
    (state : (ℕ → ℝ) × E) : 0 < coefficient p derivOp threshold n state := by
  dsimp only [coefficient]
  exact lt_min (hthreshold _ _) (by positivity)

private theorem coefficient_step_bound (hthreshold : ∀ n v, 0 < threshold n v) (n j : ℕ)
    (hj : j ≤ n) (state : (ℕ → ℝ) × E) :
    p j (((coefficient p derivOp threshold n state ^ 2 : ℝ) : ℂ) • derivOp (derivOp state.2)) ≤
      (1 / 2 : ℝ) ^ n := by
  let a := coefficient p derivOp threshold n state
  let H := ∑ i ∈ Finset.range (n+1), p i (derivOp (derivOp state.2))
  have hH : 0 ≤ H := Finset.sum_nonneg fun _ _ ↦ apply_nonneg _ _
  have ha₀ : 0 < a := coefficient_pos p derivOp threshold hthreshold n state
  have ha : a ≤ (2 ^ n * (1 + H))⁻¹ := by
    simpa only [one_div, a, coefficient, H] using
      (min_le_right (threshold n fun i ↦ state.1 i) (1 / (2 ^ n * (1+H))))
  have ha₁ : a ≤ 1 := ha.trans (inv_le_one_of_one_le₀ (by
    apply one_le_mul_of_one_le_of_one_le
    · exact one_le_pow₀ (by norm_num)
    · linarith))
  have hq : p j (derivOp (derivOp state.2)) ≤ H :=
    Finset.single_le_sum (fun _ _ ↦ apply_nonneg _ _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  rw [map_smul_eq_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), one_div, inv_pow]
  change a ^ 2 * p j (derivOp (derivOp state.2)) ≤ _
  calc
    _ ≤ a * (1+H) := by
      refine mul_le_mul (by rw [pow_two]; exact mul_le_of_le_one_right ha₀.le ha₁) (by linarith)
        (apply_nonneg _ _) ha₀.le
    _ ≤ (2 ^ n * (1+H))⁻¹ * (1+H) := mul_le_mul_of_nonneg_right ha (by positivity)
    _ = (2 ^ n)⁻¹ := by field_simp

end Coefficients

section Representation
variable {E X : Type*} [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [T2Space E] [CompleteSpace E]

/-- Choose the scalar Dixmier–Malliavin coefficients to control the vector iterates
in a closed invariant submodule, and pass the scalar integral identity to their limit. -/
private theorem one_direction_factorization (p : ℕ → Seminorm ℂ E) (hp : WithSeminorms p)
    (ev : E →ₗ[ℂ] (X → ℂ)) (derivOp : E →ₗ[ℂ] E) (τ : ℝ → X → X)
    (hzero : ∀ x, τ 0 x = x)
    (horbit : ∀ (f : E) (x : X), ContDiff ℝ (∞ : ℕ∞ω) (fun t ↦ ev f (τ t x)))
    (hderiv : ∀ (f : E) (x : X) (t : ℝ),
      deriv (fun r ↦ ev f (τ r x)) t = ev (derivOp f) (τ t x))
    (hintegral : ∀ (φ : ℝ → ℂ), ContDiff ℝ (∞ : ℕ∞ω) φ → HasCompactSupport φ → ∀ x : X,
      Continuous (fun f : E ↦ ∫ t : ℝ, φ t * ev f (τ t x)))
    (Z : Submodule ℂ E) (hZ : IsClosed (Z : Set E)) (hZinv : ∀ f ∈ Z, derivOp f ∈ Z)
    (f : E) (hf : f ∈ Z) :
    ∃ (g : E) (φ ψ : ℝ → ℂ), g ∈ Z ∧ ContDiff ℝ (∞ : ℕ∞ω) φ ∧
      ContDiff ℝ (∞ : ℕ∞ω) ψ ∧ HasCompactSupport φ ∧ HasCompactSupport ψ ∧
      ∀ x, ev f x = (∫ t : ℝ, φ t * ev g (τ t x)) + ∫ t : ℝ, ψ t * ev f (τ t x) := by
  obtain ⟨threshold, hthreshold, hkernels⟩ := DixmierMalliavin.exists_contDiff_tendsto_integral_mul 1 one_pos
  let state := approximants p derivOp threshold f
  let a (n : ℕ) := coefficient p derivOp threshold n (state n)
  let v (n : ℕ) := (state n).2
  have hva (n : ℕ) : v (n+1) = v n - ((a n ^ 2 : ℝ) : ℂ) • derivOp (derivOp (v n)) := rfl
  have ha (n : ℕ) : 0 < a n ∧ a n ≤ threshold n (fun i : Fin n ↦ a i) := by
    refine ⟨coefficient_pos p derivOp threshold hthreshold n _, ?_⟩
    have he : (fun i : Fin n ↦ (state n).1 i) = fun i : Fin n ↦ a i :=
      funext fun i ↦ coefficients_agree p derivOp threshold f i n i.isLt
    exact (min_le_left _ _).trans_eq (congrArg (threshold n) he)
  obtain ⟨φ, ψ, hφ, hψ, hφs, hψs, hker⟩ := hkernels a ha
  have hφc : HasCompactSupport φ := isCompact_Icc.of_isClosed_subset (isClosed_tsupport φ) hφs
  have hψc : HasCompactSupport ψ := isCompact_Icc.of_isClosed_subset (isClosed_tsupport ψ) hψs
  let d (n : ℕ) := v (n+1) - v n
  have hd (j n : ℕ) (h : j ≤ n) : p j (d n) ≤ (1 / 2 : ℝ) ^ n := by
    change p j (v (n+1) - v n) ≤ _
    rw [hva, sub_sub_cancel_left, map_neg_eq_map]
    exact coefficient_step_bound p derivOp threshold hthreshold n j h (state n)
  have hs : Summable d := by
    apply summable_of_summable_seminorms hp
    intro j
    apply (summable_nat_add_iff j).mp
    have hgeo : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) := summable_geometric_of_lt_one (by norm_num) (by norm_num)
    exact ((summable_nat_add_iff j).mpr hgeo).of_nonneg_of_le
      (fun n ↦ apply_nonneg _ _) (fun n ↦ hd j (n+j) (Nat.le_add_left _ _))
  let g := f + ∑' n, d n
  have hg : Tendsto v atTop (𝓝 g) := by
    have h : Tendsto (fun n ↦ f + ∑ i ∈ Finset.range n, d i) atTop (𝓝 g) :=
      tendsto_const_nhds.add hs.hasSum.tendsto_sum_nat
    apply h.congr fun n ↦ ?_
    change f + ∑ i ∈ Finset.range n, (v (i+1) - v i) = v n
    rw [Finset.sum_range_sub]
    change f + (v n - f) = _
    abel
  have hvZ (n : ℕ) : v n ∈ Z := by
    induction n with
    | zero => exact hf
    | succ n ih =>
      rw [hva]
      exact Z.sub_mem ih (Z.smul_mem _ (hZinv _ (hZinv _ ih)))
  have hgZ : g ∈ Z := hZ.mem_of_tendsto hg (Filter.Eventually.of_forall hvZ)
  refine ⟨g,φ,-ψ,hgZ,hφ,hψ.neg,hφc,hψc.neg, fun x ↦ ?_⟩
  let F : ℝ → ℂ := fun t ↦ ev f (τ t x)
  let P (n : ℕ) (t : ℝ) := ev (v n) (τ t x)
  have hrec (n : ℕ) : P (n+1) = fun t ↦ P n t - ((a n ^ 2 : ℝ) : ℂ) * deriv (deriv (P n)) t := by
    funext t
    have h1 : deriv (P n) = fun r ↦ ev (derivOp (v n)) (τ r x) := funext (hderiv _ _)
    change ev (v (n+1)) (τ t x) = _
    rw [hva, map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, h1, hderiv]
  have hlim := hker F (horbit f x) P rfl hrec
  have hlim' := ((hintegral φ hφ hφc x).continuousAt (x := g)).tendsto.comp hg
  have h := tendsto_nhds_unique hlim hlim'
  have hfx : F 0 = ev f x := congrArg (ev f) (hzero x)
  rw [hfx] at h
  have hneg : (fun t : ℝ ↦ (-ψ) t * ev f (τ t x)) = -(fun t ↦ ψ t * ev f (τ t x)) := by
    funext t
    simp
  rw [hneg]
  change ev f x = (∫ t, φ t * ev g (τ t x)) + ∫ t, -(ψ t * ev f (τ t x))
  rw [integral_neg, ← h]
  abel

end Representation

open IsDedekindDomain NumberField
open scoped Classical NNReal NumberField.AdeleRing SchwartzMap TensorProduct

variable (F : Type*) [Field F] [NumberField F]
variable (S : Finset (HeightOneSpectrum (𝓞 F)))
local notation "M" => mixedEmbedding.mixedSpace F
local notation "A" => InfiniteAdeleRing F
local notation "B" => FinitePlaceProduct F S
local notation "Eₛ" => SchwartzBruhat (Multiplicative (SAdeleRing F S))
local notation "E∞" => SchwartzBruhat (Multiplicative A)
local notation "Efin" => SchwartzBruhat (Multiplicative B)
local notation "R" => InfiniteAdeleRing.ringEquiv_mixedSpace F

private theorem mixed_contDiff_exp {V : Type*} [NormedRing V] [NormedAlgebra ℝ V] [CompleteSpace V] :
    ContDiff ℝ (∞ : ℕ∞ω) (NormedSpace.exp : V → V) :=
  contDiff_iff_contDiffAt.mpr fun x ↦ (NormedSpace.exp_analytic (𝕂 := ℝ) x).contDiffAt

private noncomputable def schwartz_mulDeriv {V : Type*} [NormedRing V] [NormedAlgebra ℝ V] (w : V) :
    SchwartzMap V ℂ →ₗ[ℂ] SchwartzMap V ℂ :=
  let m := ContinuousLinearMap.mul ℝ V w
  let P := SchwartzMap.fderivCLM ℂ V ℂ
  let Q := SchwartzMap.bilinLeftCLM (ContinuousLinearMap.apply ℝ ℂ).flip m.hasTemperateGrowth
  { toFun := fun f ↦ Q (P f)
    map_add' := fun f g ↦ by change Q (P (f + g)) = _; rw [map_add, map_add]
    map_smul' := fun c f ↦ by
      change Q (P (c • f)) = c • Q (P f)
      rw [map_smul]
      exact SchwartzMap.ext fun _ ↦ rfl }

private theorem schwartz_mulDeriv_orbit {V : Type*} [NormedCommRing V] [NormedAlgebra ℝ V]
    [CompleteSpace V] (w x : V) (f : SchwartzMap V ℂ) (t : ℝ) :
    HasDerivAt (fun r : ℝ ↦ f (NormedSpace.exp (r • w) * x))
      ((schwartz_mulDeriv w f) (NormedSpace.exp (t • w) * x)) t := by
  have he := (hasDerivAt_exp_smul_const' w t).mul_const x
  have hh := (f.hasFDerivAt (NormedSpace.exp (t • w) * x)).comp_hasDerivAt t he
  change HasDerivAt _ (fderiv ℝ f (NormedSpace.exp (t • w) * x) (w * (NormedSpace.exp (t • w) * x))) t
  rw [← mul_assoc]
  exact hh

private theorem schwartz_integral_orbit_continuous {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (x : ℝ → V) (hx : Continuous x) (φ : ℝ → ℂ) (hφ : Continuous φ) (hφc : HasCompactSupport φ) :
    Continuous (fun f : SchwartzMap V ℂ ↦ ∫ t : ℝ, φ t * f (x t)) := by
  have hI (f : SchwartzMap V ℂ) : Integrable (fun t : ℝ ↦ φ t * f (x t)) :=
    (hφ.mul (f.continuous.comp hx)).integrable_of_hasCompactSupport hφc.mul_right
  let L : SchwartzMap V ℂ →ₗ[ℂ] ℂ := {
    toFun := fun f ↦ ∫ t : ℝ, φ t * f (x t)
    map_add' := fun f g ↦ by
      change ∫ t : ℝ, φ t * (f (x t) + g (x t)) = _
      simp only [mul_add, integral_add (hI f) (hI g)]
    map_smul' := fun a f ↦ by
      change ∫ t : ℝ, φ t * (a * f (x t)) = a * ∫ t : ℝ, φ t * f (x t)
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun t ↦ mul_left_comm _ _ _
  }
  change Continuous L
  apply WithSeminorms.continuous_normedSpace_rng ℂ (schwartz_withSeminorms ℂ V ℂ) L
  refine ⟨{(0,0)}, ⟨∫ t, ‖φ t‖, integral_nonneg (fun _ ↦ norm_nonneg _)⟩, fun f ↦ ?_⟩
  rw [Finset.sup_singleton]
  change ‖∫ t, φ t * f (x t)‖ ≤ (∫ t, ‖φ t‖) * SchwartzMap.seminorm ℂ 0 0 f
  refine norm_integral_le_of_norm_le ?_ ?_ |>.trans_eq (integral_mul_const _ _)
  · exact (hφ.norm.integrable_of_hasCompactSupport hφc.norm).mul_const _
  · exact Filter.Eventually.of_forall fun t ↦ by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (SchwartzMap.norm_le_seminorm ℂ f _) (norm_nonneg _)

private theorem withSeminorms_nat {E I : Type*} [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] [Encodable I] (p : I → Seminorm ℂ E) (h : WithSeminorms p) :
    ∃ q : ℕ → Seminorm ℂ E, WithSeminorms q := by
  let q (n : ℕ) := ((Encodable.decode (α := I) n).map p).getD 0
  refine ⟨q, h.congr ?_ ?_⟩
  · intro n
    cases e : Encodable.decode (α := I) n with
    | none => exact ⟨∅,0,by simp [q,e]⟩
    | some i => exact ⟨{i},1,by simp [q,e]⟩
  · intro i
    exact ⟨{Encodable.encode i},1,by simp [q,Encodable.encodek]⟩

private theorem mem_annihilator_iff_for_pullback {K : Type*} [CommGroup K] [TopologicalSpace K] (H : Subgroup K)
      (χ : PontryaginDual K) : χ ∈ lcaAnnihilator H ↔ ∀ x : H, χ x.val = 1 := by
  rw [lcaAnnihilator, MonoidHom.mem_ker]
  exact ⟨fun h x ↦ congrArg (fun ψ : PontryaginDual H ↦ ψ x) h, fun h ↦ PontryaginDual.ext (fun x ↦ h x)⟩

/-- Transport a structural pair along a group isomorphism, retaining its elementary coordinates. -/
private theorem schwartzBruhat_stage_pullback {Y₁ Y₂ : Type*} [CommGroup Y₁] [CommGroup Y₂]
    [TopologicalSpace Y₁] [TopologicalSpace Y₂] [IsTopologicalGroup Y₁] [IsTopologicalGroup Y₂]
    (e : Y₁ ≃ₜ* Y₂)
    (a : BruhatStructuralPair Y₂) (p : ElementaryLCAPresentation a.quotient) :
    ∃ (a' : BruhatStructuralPair Y₁) (p' : ElementaryLCAPresentation a'.quotient)
      (j : SchwartzBruhatStage p →L[ℂ] SchwartzBruhatStage p'),
      ∀ f, schwartzBruhatStageRealization a p f ∘ e =
        schwartzBruhatStageRealization a' p' (j f) := by
  classical
  let dual : PontryaginDual Y₂ ≃ₜ* PontryaginDual Y₁ :=
    { toFun := PontryaginDual.map (ContinuousMonoidHom.toContinuousMonoidHom e)
      invFun := PontryaginDual.map (ContinuousMonoidHom.toContinuousMonoidHom e.symm)
      left_inv := fun χ ↦ PontryaginDual.ext fun y ↦ congrArg χ (e.apply_symm_apply y)
      right_inv := fun χ ↦ PontryaginDual.ext fun x ↦ congrArg χ (e.symm_apply_apply x)
      map_mul' := map_mul (PontryaginDual.map (ContinuousMonoidHom.toContinuousMonoidHom e))
      continuous_toFun := (PontryaginDual.map (ContinuousMonoidHom.toContinuousMonoidHom e)).continuous
      continuous_invFun := (PontryaginDual.map (ContinuousMonoidHom.toContinuousMonoidHom e.symm)).continuous }
  let chart := a.val.1
  let Delta := OrderDual.ofDual a.val.2
  let chart' := chart.comap e.toMulEquiv.toMonoidHom
  let Delta' := Delta.comap e.toMulEquiv.toMonoidHom
  let eJ : chart' ≃ₜ* chart := ContinuousMulEquiv.mk'
    (e.toHomeomorph.subtype fun _ ↦ Iff.rfl)
    (fun x y ↦ Subtype.ext (map_mul e (x : Y₁) (y : Y₁)))
  have hAnn (χ : PontryaginDual Y₂) : χ ∈ lcaAnnihilator Delta ↔ dual χ ∈ lcaAnnihilator Delta' := by
    rw [mem_annihilator_iff_for_pullback, mem_annihilator_iff_for_pullback]
    refine ⟨fun h x ↦ h ⟨e x, x.property⟩, fun h y ↦ ?_⟩
    have hy : e.symm y ∈ Delta' := by
      change e (e.symm y) ∈ Delta
      simpa only [e.apply_symm_apply] using y.property
    have heval : χ (e (e.symm y)) = 1 := h ⟨e.symm y, hy⟩
    simpa only [e.apply_symm_apply] using heval
  let eAnn : lcaAnnihilator Delta ≃ₜ* lcaAnnihilator Delta' := ContinuousMulEquiv.mk'
    (dual.toHomeomorph.subtype hAnn)
    (fun x y ↦ Subtype.ext (map_mul dual (x : PontryaginDual Y₂) y))
  have hopen : IsOpen (lcaAnnihilator Delta' : Set (PontryaginDual Y₁)) := by
    have heq : (lcaAnnihilator Delta' : Set (PontryaginDual Y₁)) =
        dual.symm ⁻¹' (lcaAnnihilator Delta : Set (PontryaginDual Y₂)) := by
      ext χ
      change χ ∈ lcaAnnihilator Delta' ↔ dual.symm χ ∈ lcaAnnihilator Delta
      rw [hAnn (dual.symm χ), dual.apply_symm_apply]
    rw [heq]
    exact a.property.2.2.1.2.1.preimage dual.symm.continuous
  let a' : BruhatStructuralPair Y₁ :=
    ⟨(chart', OrderDual.toDual Delta'), a.property.1.preimage e.continuous,
      isCompactlyGeneratedGroup_of_continuousMulEquiv eJ.symm a.property.2.1,
      ⟨a.property.2.2.1.1.preimage e.continuous, hopen,
        isCompactlyGeneratedGroup_of_continuousMulEquiv eAnn a.property.2.2.1.2.2⟩,
      Subgroup.comap_mono a.property.2.2.2⟩
  let N := Delta.comap chart.subtype
  let N' := Delta'.comap chart'.subtype
  have hN : N'.map eJ.toMulEquiv.toMonoidHom = N := by
    change N'.map (eJ.toMulEquiv : chart' →* chart) = N
    rw [Subgroup.map_equiv_eq_comap_symm eJ.toMulEquiv]
    ext y
    change e (e.symm y) ∈ Delta ↔ (y : Y₂) ∈ Delta
    rw [e.apply_symm_apply]
  let q := QuotientGroup.congr N' N eJ.toMulEquiv hN
  let eQ : a'.quotient ≃ₜ* a.quotient :=
    ⟨q, (QuotientGroup.isQuotientMap_mk N').continuous_iff.mpr
      (QuotientGroup.continuous_mk.comp eJ.continuous),
      (QuotientGroup.isQuotientMap_mk N).continuous_iff.mpr
        (QuotientGroup.continuous_mk.comp eJ.symm.continuous)⟩
  let p' : ElementaryLCAPresentation a'.quotient := { p with equiv := eQ.trans p.equiv }
  refine ⟨a', p', ContinuousLinearMap.id ℂ _, fun f ↦ funext fun x ↦ ?_⟩
  change schwartzBruhatStageRealization a p f (e x) = schwartzBruhatStageRealization a' p' f x
  rw [schwartzBruhatStageRealization_apply, schwartzBruhatStageRealization_apply]
  by_cases hx : e x ∈ chart
  · rw [dite_eq_left hx, dite_eq_left (show x ∈ a'.val.1 from hx)]
    rfl
  · rw [dite_eq_right hx, dite_eq_right (show x ∉ a'.val.1 from hx)]

private theorem schwartzBruhat_pullback_mem {Y₁ Y₂ : Type*} [CommGroup Y₁] [CommGroup Y₂]
    [TopologicalSpace Y₁] [TopologicalSpace Y₂] [IsTopologicalGroup Y₁] [IsTopologicalGroup Y₂]
    (e : Y₁ ≃ₜ* Y₂) (f : SchwartzBruhat Y₂) : (f ∘ e) ∈ schwartzBruhatSubmodule Y₁ := by
  let L := LinearMap.funLeft ℂ ℂ e
  have h : schwartzBruhatSubmodule Y₂ ≤ (schwartzBruhatSubmodule Y₁).comap L := by
    unfold schwartzBruhatSubmodule
    refine iSup_le fun a ↦ iSup_le fun p ↦ ?_
    rintro _ ⟨s, rfl⟩
    obtain ⟨a', p', j, hj⟩ := schwartzBruhat_stage_pullback e a p
    change schwartzBruhatStageRealization a p s ∘ e ∈ schwartzBruhatSubmodule Y₁
    rw [hj]
    exact (schwartzBruhatStageInclusion a' p' (j s)).property
  exact h f.property

private def schwartz_pullbackLinear {X Y : Type*} [CommGroup X] [CommGroup Y]
    [TopologicalSpace X] [TopologicalSpace Y] [IsTopologicalGroup X] [IsTopologicalGroup Y]
    (d : X ≃ₜ* Y) : SchwartzBruhat Y →ₗ[ℂ] SchwartzBruhat X :=
  { toFun := fun f ↦ ⟨_, schwartzBruhat_pullback_mem d f⟩
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl }

private theorem schwartz_pullback_continuous {X Y : Type*} [CommGroup X] [CommGroup Y]
    [TopologicalSpace X] [TopologicalSpace Y] [IsTopologicalGroup X] [IsTopologicalGroup Y]
    (d : X ≃ₜ* Y) : Continuous (schwartz_pullbackLinear d) := by
  apply (withGeneratingSeminorms_spec _ Subtype.val).continuous_of_continuous_comp (schwartz_pullbackLinear d)
  rintro ⟨q, hq⟩
  let p := q.comp (schwartz_pullbackLinear d)
  have hp (a : BruhatStructuralPair Y) (u : ElementaryLCAPresentation a.quotient) :
      Continuous (p ∘ schwartzBruhatStageInclusion a u) := by
    obtain ⟨b, v, j, hj⟩ := schwartzBruhat_stage_pullback d a u
    exact ((hq b v).comp j.continuous).congr fun x ↦ congrArg q (Subtype.ext (hj x).symm)
  exact (withGeneratingSeminorms_spec _ Subtype.val).continuous_seminorm ⟨p, hp⟩

/-- Assemble the given finite-place templates from a finite product of coefficient spaces. -/
private theorem exists_template_synthesis {n : ℕ} (k : Fin n → Efin) :
    ∃ Synthesis : (Fin n → SchwartzMap M ℂ) →L[ℂ] Eₛ,
      ∀ (f : Fin n → SchwartzMap M ℂ) (x : SAdeleRing F S),
        Synthesis f (Multiplicative.ofAdd x) =
          ∑ i, f i (R x.1) * k i (Multiplicative.ofAdd x.2) := by
  classical
  let (w : S) : ProperSpace (w.val.adicCompletion F) := properSpace_adicCompletion w.val
  let (w : InfinitePlace F) : SecondCountableTopology w.Completion :=
    (InfinitePlace.Completion.isometry_extensionEmbedding w).isEmbedding.secondCountableTopology
  let : T2Space (Multiplicative A) := inferInstanceAs (T2Space ((w : InfinitePlace F) → w.Completion))
  let : LocallyCompactSpace (Multiplicative A) := inferInstanceAs (LocallyCompactSpace ((w : InfinitePlace F) → w.Completion))
  let : SecondCountableTopology (Multiplicative A) := inferInstanceAs (SecondCountableTopology ((w : InfinitePlace F) → w.Completion))
  let : T2Space (Multiplicative B) := inferInstanceAs (T2Space (∀ w : S, w.val.adicCompletion F))
  let : SecondCountableTopology (Multiplicative B) := inferInstanceAs (SecondCountableTopology (∀ w : S, w.val.adicCompletion F))
  let : LocallyCompactSpace (Multiplicative B) := inferInstanceAs (LocallyCompactSpace (∀ w : S, w.val.adicCompletion F))
  let d : Multiplicative (SAdeleRing F S) ≃ₜ* Multiplicative A × Multiplicative B :=
    ⟨MulEquiv.prodMultiplicative _ _, continuous_id, continuous_id⟩
  obtain ⟨chart, hJ⟩ := archimedeanSchwartzBruhat_equiv (F := F)
  obtain ⟨K, hK⟩ := schwartzBruhat_kernel_equiv («G» := Multiplicative A) (H := Multiplicative B)
  let : T2Space E∞ := schwartzBruhat_t2
  let : T2Space Efin := schwartzBruhat_t2
  let T := InductiveTensor E∞ Efin
  let : ContinuousSMul ℂ T := (withGeneratingSeminorms_spec _ _).continuousSMul
  let : UniformContinuousConstSMul ℂ T := uniformContinuousConstSMul_of_continuousConstSMul ℂ T
  let j : T →L[ℂ] UniformSpace.Completion T := UniformSpace.Completion.toComplL
  let pull : SchwartzBruhat (Multiplicative A × Multiplicative B) →L[ℂ] Eₛ :=
    ⟨schwartz_pullbackLinear d, schwartz_pullback_continuous d⟩
  let lift := pull.comp (K.toContinuousLinearMap.comp j)
  have hl (a : E∞) (b : Efin) (x : SAdeleRing F S) :
      lift (a ⊗ₜ[ℂ] b) (Multiplicative.ofAdd x) = a (Multiplicative.ofAdd x.1) * b (Multiplicative.ofAdd x.2) :=
    (show K (UniformSpace.Completion.coe' (α := T) (a ⊗ₜ[ℂ] b))
      (Multiplicative.ofAdd x.1, Multiplicative.ofAdd x.2) = _ from
      hK a b (Multiplicative.ofAdd x.1) (Multiplicative.ofAdd x.2))
  have ht (i : Fin n) : Continuous (fun a : E∞ ↦ (show T from a ⊗ₜ[ℂ] k i)) :=
    ((continuous_inductiveTensor_iff (LinearMap.id : T →ₗ[ℂ] T)).mp continuous_id).2 (k i)
  let I (i : Fin n) : E∞ →L[ℂ] Eₛ :=
    lift.comp ⟨(TensorProduct.mk ℂ E∞ Efin).flip (k i), ht i⟩
  let Synthesis : (Fin n → SchwartzMap M ℂ) →L[ℂ] Eₛ :=
    ∑ i, (I i).comp (chart.toContinuousLinearMap.comp (ContinuousLinearMap.proj i))
  refine ⟨Synthesis, fun f x ↦ ?_⟩
  simp only [Synthesis, sum_apply]
  change (∑ i, I i (chart (f i))) (Multiplicative.ofAdd x) = _
  rw [show (∑ i, I i (chart (f i))) (Multiplicative.ofAdd x) =
    ∑ i, (I i (chart (f i))) (Multiplicative.ofAdd x) from map_sum (LinearMap.proj _ ∘ₗ (Submodule.subtype _)) _ _]
  exact Finset.sum_congr rfl (fun i _ ↦ (hl (chart (f i)) (k i) x).trans
    (congrArg (· * k i (Multiplicative.ofAdd x.2)) (hJ (f i) x.1)))

private noncomputable def mixed_expUnit (w : M) : Mˣ :=
  (NormedSpace.isUnit_exp w).unit

private theorem mixed_expUnit_val (w : M) : (mixed_expUnit F w).val = NormedSpace.exp w :=
  (NormedSpace.isUnit_exp w).unit_spec

private noncomputable def archDilationUnit (w : M) : (SAdeleRing F S)ˣ :=
  Units.map ((MonoidHom.inl A B).comp ((R).symm.toMonoidHom)) (mixed_expUnit F w)

private theorem archDilationUnit_apply (w : M) :
    (archDilationUnit F S w).val = ((R).symm (NormedSpace.exp w), 1) := by
  change ((R).symm ((mixed_expUnit F w).val), 1) = _
  rw [mixed_expUnit_val]

private theorem archDilationUnit_add (a b : M) :
    archDilationUnit F S (a+b) = archDilationUnit F S a * archDilationUnit F S b := by
  apply Units.ext
  simp only [Units.val_mul, archDilationUnit_apply, NormedSpace.exp_add_of_commute (Commute.all a b),
    map_mul, Prod.mk_mul_mk, one_mul]

private theorem archDilationUnit_continuous : Continuous (archDilationUnit F S) := by
  have hm : Continuous (R).symm := continuous_infiniteAdeleRingEquivMixedSpace_symm F
  apply (sIdeleGroup_description F S).1.continuous_iff.mpr
  change Continuous (fun w ↦ (archDilationUnit F S w).val)
  simp_rw [archDilationUnit_apply]
  exact (hm.comp mixed_contDiff_exp.continuous).prodMk continuous_const

private noncomputable def archDilationParameter (w : M) : ℝ≥0ˣ →ₜ* (SAdeleRing F S)ˣ where
  toFun t := archDilationUnit F S (Real.log (t.val : ℝ) • w)
  map_one' := by
    apply Units.ext
    rw [archDilationUnit_apply]
    change ((R).symm (NormedSpace.exp (Real.log (1 : ℝ) • w)), (1 : B)) = (1,1)
    simp only [Real.log_one, zero_smul, NormedSpace.exp_zero, map_one]
  map_mul' := by
    intro a b
    rw [show ((a*b : ℝ≥0ˣ).val : ℝ) = (a.val : ℝ)*(b.val : ℝ) from rfl, Real.log_mul,
      add_smul, archDilationUnit_add]
    all_goals exact_mod_cast Units.ne_zero _
  continuous_toFun := by
    have hm : Continuous (fun t : ℝ≥0ˣ ↦ Real.log (t.val : ℝ)) := continuous_iff_continuousAt.mpr
      fun t ↦ (Real.continuousAt_log (by exact_mod_cast t.ne_zero)).comp
        ((NNReal.continuous_coe.comp Units.continuous_val).continuousAt)
    exact (archDilationUnit_continuous F S).comp (hm.smul continuous_const)

private theorem archDilationParameter_exp (w : M) (t : ℝ) :
    archDilationParameter F S w ((Nonneg.unitsHomeomorphPos ℝ).symm (Real.expOrderIso t)) =
      archDilationUnit F S (t • w) := by
  change archDilationUnit F S (Real.log (Real.exp t) • w) = _
  rw [Real.log_exp]

private theorem mixed_schwartzKernel_preserves_deriv (k : ℕ) (tpl : Fin k → Efin)
    (T : (Fin k → SchwartzMap M ℂ) →L[ℂ] Eₛ)
    (hT : ∀ c (x : SAdeleRing F S), T c (Multiplicative.ofAdd x) =
      ∑ i, c i (R x.1) * tpl i (Multiplicative.ofAdd x.2))
    (w : M) (c : Fin k → SchwartzMap M ℂ)
    (hc : T c ∈ (sLocalAdelicTheta F S).ker) :
    T (fun i ↦ schwartz_mulDeriv w (c i)) ∈ (sLocalAdelicTheta F S).ker := by
  let γ := archDilationParameter F S w
  have hTd : sAdeleDirectionalDeriv F S γ (T c) = T (fun i ↦ schwartz_mulDeriv w (c i)) := by
    apply Subtype.ext
    funext y
    let x : SAdeleRing F S := y.toAdd
    change deriv (fun t : ℝ ↦ T c (Multiplicative.ofAdd ((γ
      ((Nonneg.unitsHomeomorphPos ℝ).symm (Real.expOrderIso t))).val * x))) 0 = _
    have hfun (r : ℝ) : T c (Multiplicative.ofAdd ((γ
      ((Nonneg.unitsHomeomorphPos ℝ).symm (Real.expOrderIso r))).val * x)) =
      ∑ i, c i (NormedSpace.exp (r • w) * R x.1) * tpl i (Multiplicative.ofAdd x.2) := by
      rw [hT, show γ _ = _ from archDilationParameter_exp F S w r, archDilationUnit_apply]
      change ∑ i, c i (R ((R).symm (NormedSpace.exp (r • w)) * x.1)) *
          tpl i (Multiplicative.ofAdd (1 * x.2)) = _
      simp only [map_mul, RingEquiv.apply_symm_apply, one_mul]
    simp_rw [hfun]
    have hd := HasDerivAt.fun_sum (u := Finset.univ)
      (fun i _ ↦ (schwartz_mulDeriv_orbit w (R x.1) (c i) 0).mul_const (tpl i (Multiplicative.ofAdd x.2)))
    rw [hd.deriv]
    change _ = T (fun i ↦ schwartz_mulDeriv w (c i)) (Multiplicative.ofAdd x)
    rw [hT]
    simp only [zero_smul, NormedSpace.exp_zero, one_mul]
  rw [← hTd]
  have hc' : sLocalAdelicTheta F S (T c) = 0 := LinearMap.mem_ker.mp hc
  have h₀ (g : (SAdeleRing F S)ˣ) : sLocalAdelicTheta F S (T c) g = 0 := by rw [hc']; rfl
  apply LinearMap.mem_ker.mpr
  apply ContinuousMap.ext
  intro g
  have h := sLocalAdelicTheta_directionalDeriv F S γ (T c) g
  let e : ℝ ≃ₜ ℝ≥0ˣ :=
    Real.expOrderIso.toHomeomorph.trans (Nonneg.unitsHomeomorphPos ℝ).symm
  have he : e 0 = 1 := by
    apply (Nonneg.unitsHomeomorphPos ℝ).injective
    apply Subtype.ext
    change Real.exp 0 = 1
    exact Real.exp_zero
  have hnb : NeBot (𝓝[≠] (0 : ℝ)) := by infer_instance
  have hnb' : NeBot (𝓝[≠] (1 : ℝ≥0ˣ)) := by
    rw [← he, ← e.map_punctured_nhds_eq]
    infer_instance
  simp only [h₀, sub_self, zero_div] at h
  exact (tendsto_nhds_unique (tendsto_const_nhds (x := (0 : ℂ))) h).symm

/-- Factor the coefficient vector in the closed preimage of the theta kernel when required. -/
private theorem exists_template_arch_orbit_factorization {n : ℕ} (t : Fin n → Efin)
    (f : Eₛ) (hf : ∃ c : Fin n → E∞, ∀ x : SAdeleRing F S, f (Multiplicative.ofAdd x) =
      ∑ i, c i (Multiplicative.ofAdd x.1) * t i (Multiplicative.ofAdd x.2))
    (μ : Measure M) [μ.IsAddHaarMeasure] :
    ∃ (k : ℕ) (φ : Fin k → M → ℂ) (g : Fin k → Eₛ),
      (∀ i, ContDiff ℝ (∞ : ℕ∞ω) (φ i) ∧ HasCompactSupport (φ i)) ∧
      (∀ i, ∃ c : Fin n → E∞, ∀ x : SAdeleRing F S, g i (Multiplicative.ofAdd x) =
        ∑ j, c j (Multiplicative.ofAdd x.1) * t j (Multiplicative.ofAdd x.2)) ∧
      (f ∈ (sLocalAdelicTheta F S).ker → ∀ i, g i ∈ (sLocalAdelicTheta F S).ker) ∧
      ∀ x : SAdeleRing F S, f (Multiplicative.ofAdd x) =
        ∑ i, ∫ w, φ i w * g i (Multiplicative.ofAdd ((archDilationUnit F S w).val * x)) ∂μ := by
  classical
  obtain ⟨synth, hsynth⟩ := exists_template_synthesis F S t
  obtain ⟨archEquiv, harch⟩ := archimedeanSchwartzBruhat_equiv (F := F)
  obtain ⟨c, hc⟩ := hf
  let v (i : Fin n) := archEquiv.symm (c i)
  have he : synth v = f := by
    apply Subtype.ext
    funext x
    rw [← show Multiplicative.ofAdd x.toAdd = x from rfl, hsynth, hc]
    refine Finset.sum_congr rfl fun i _ ↦ congrArg (· * t i (Multiplicative.ofAdd x.toAdd.2)) ?_
    rw [← harch, archEquiv.apply_symm_apply]
  let V := Fin n → SchwartzMap M ℂ
  let : CompleteSpace (SchwartzMap M ℂ) := completeSpace_schwartzMap
  let : CompleteSpace V := inferInstanceAs (CompleteSpace (Fin n → SchwartzMap M ℂ))
  let Z : Submodule ℂ V := if f ∈ (sLocalAdelicTheta F S).ker
    then (sLocalAdelicTheta F S).ker.comap synth.toLinearMap else ⊤
  have hvZ : v ∈ Z := by
    by_cases hh : f ∈ (sLocalAdelicTheta F S).ker
    · simp only [Z, ite_eq_left hh, Submodule.mem_comap, ContinuousLinearMap.coe_coe, he, hh]
    · simp [Z, hh]
  have hZ : IsClosed (Z : Set V) := by
    by_cases hh : f ∈ (sLocalAdelicTheta F S).ker
    · rw [show Z = (sLocalAdelicTheta F S).ker.comap synth.toLinearMap from ite_eq_left hh]
      exact sLocalAdelicTheta_ker_isClosed.preimage synth.continuous
    · rw [show Z = ⊤ from ite_eq_right hh]
      exact isClosed_univ
  let eval : V →ₗ[ℂ] (SAdeleRing F S → ℂ) := LinearMap.pi fun x ↦ {
    toFun := fun v ↦ synth v (Multiplicative.ofAdd x)
    map_add' := fun a b ↦ by rw [map_add]; rfl
    map_smul' := fun a b ↦ by rw [map_smul]; rfl
  }
  let τ (w : M) (x : SAdeleRing F S) := (archDilationUnit F S w).val * x
  have hτ (w : M) (x : SAdeleRing F S) :
      (τ w x).1 = (R).symm (NormedSpace.exp w) * x.1 ∧ (τ w x).2 = x.2 := by
    rw [show τ w x = (archDilationUnit F S w).val * x from rfl, archDilationUnit_apply]
    exact ⟨rfl, one_mul x.2⟩
  have hp (w : M) (x : SAdeleRing F S) (v : V) :
      eval v (τ w x) = ∑ i, v i (NormedSpace.exp w * R x.1) * t i (Multiplicative.ofAdd x.2) := by
    change synth v (Multiplicative.ofAdd (τ w x)) = _
    simp only [hsynth, (hτ w x).1, (hτ w x).2, map_mul, RingEquiv.apply_symm_apply]
  let Q : Set (SAdeleRing F S → ℂ) := eval '' (Z : Set V)
  have hcont (g : SAdeleRing F S → ℂ) (hg : g ∈ Q) (x : SAdeleRing F S) :
      Continuous fun w ↦ g (τ w x) := by
    obtain ⟨v, hv, rfl⟩ := hg
    simp_rw [hp]
    exact continuous_finsetSum _ fun i _ ↦ ((v i).continuous.comp
      (mixed_contDiff_exp.continuous.mul continuous_const)).mul_const _
  obtain ⟨p, hp₀⟩ := withSeminorms_nat
    (SeminormFamily.sigma fun i : Fin n ↦ (schwartzSeminormFamily ℂ M ℂ).comp (LinearMap.proj i))
    (withSeminorms_pi fun _ : Fin n ↦ schwartz_withSeminorms ℂ M ℂ)
  have horbit (g : SAdeleRing F S → ℂ) (hg : g ∈ Q) (w : M) :
      g ∈ AddSubmonoid.closure {θ : SAdeleRing F S → ℂ | ∃ φ : ℝ → ℂ,
        ∃ h ∈ Q, ContDiff ℝ (∞ : ℕ∞ω) φ ∧ HasCompactSupport φ ∧
        θ = fun x ↦ ∫ r : ℝ, φ r * h (τ (r • w) x)} := by
    obtain ⟨a, ha, rfl⟩ := hg
    let L : V →ₗ[ℂ] V :=
      LinearMap.pi fun i ↦ (schwartz_mulDeriv w).comp (LinearMap.proj i)
    have hL (v : V) (hv : v ∈ Z) : L v ∈ Z := by
      by_cases hh : f ∈ (sLocalAdelicTheta F S).ker
      · simp only [Z, ite_eq_left hh, Submodule.mem_comap, ContinuousLinearMap.coe_coe] at hv ⊢
        exact mixed_schwartzKernel_preserves_deriv F S n t synth hsynth w v hv
      · simp [Z, hh]
    have hs (v : V) (x : SAdeleRing F S) :
        ContDiff ℝ (∞ : ℕ∞ω) (fun r : ℝ ↦ eval v (τ (r • w) x)) := by
      simp_rw [hp]
      exact ContDiff.sum fun i _ ↦ ((v i).smooth _).comp
        ((mixed_contDiff_exp.comp (contDiff_id.smul contDiff_const)).mul contDiff_const) |>.mul contDiff_const
    have hd (v : V) (x : SAdeleRing F S) (r : ℝ) :
        deriv (fun q : ℝ ↦ eval v (τ (q • w) x)) r = eval (L v) (τ (r • w) x) := by
      simp_rw [hp]
      exact (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ ↦
        (schwartz_mulDeriv_orbit w (R x.1) (v i) r).mul_const (t i (Multiplicative.ofAdd x.2)))).deriv
    have hi (φ : ℝ → ℂ) (hφ : ContDiff ℝ (∞ : ℕ∞ω) φ) (hsφ : HasCompactSupport φ) (x : SAdeleRing F S) :
        Continuous (fun v : V ↦ ∫ r : ℝ, φ r * eval v (τ (r • w) x)) := by
      have hc : Continuous (fun r : ℝ ↦ NormedSpace.exp (r • w) * R x.1) :=
        (mixed_contDiff_exp.continuous.comp (continuous_id.smul continuous_const)).mul_const _
      let I (i : Fin n) (v : V) : ℂ := ∫ r : ℝ, φ r * v i (NormedSpace.exp (r • w) * R x.1)
      have hI (i : Fin n) : Continuous (I i) :=
        (schwartz_integral_orbit_continuous _ hc _ hφ.continuous hsφ).comp (continuous_apply i)
      refine (continuous_finsetSum Finset.univ fun i _ ↦ (hI i).mul_const (t i (Multiplicative.ofAdd x.2))).congr (fun v ↦ ?_)
      have hh (i : Fin n) : Integrable (fun r : ℝ ↦ φ r * v i (NormedSpace.exp (r • w) * R x.1) *
          t i (Multiplicative.ofAdd x.2)) :=
        ((hφ.continuous.mul ((v i).continuous.comp hc)).integrable_of_hasCompactSupport hsφ.mul_right).mul_const _
      simp_rw [I, ← integral_mul_const]
      rw [← integral_finsetSum _ (fun i _ ↦ hh i)]
      apply integral_congr_ae
      refine Filter.Eventually.of_forall fun r ↦ ?_
      dsimp only
      rw [hp, Finset.mul_sum]
      simp only [mul_assoc]
    obtain ⟨g,φ,ψ,hg,hφ,hψ,hφc,hψc,h⟩ := one_direction_factorization p hp₀ eval L
      (fun r x ↦ τ (r • w) x) (fun x ↦ by simp only [τ, zero_smul, archDilationUnit_apply, NormedSpace.exp_zero, map_one]; exact one_mul x)
      hs hd hi Z hZ hL a ha
    rw [funext h]
    apply AddSubmonoid.add_mem
    · exact AddSubmonoid.subset_closure ⟨φ, eval g, ⟨g,hg,rfl⟩, hφ, hφc, rfl⟩
    · exact AddSubmonoid.subset_closure ⟨ψ, eval a, ⟨a,ha,rfl⟩, hψ, hψc, rfl⟩
  have hzero (x : SAdeleRing F S) : τ 0 x = x := by
    simp only [τ, archDilationUnit_apply, NormedSpace.exp_zero, map_one]
    exact one_mul x
  have hmul (w w' : M) (x : SAdeleRing F S) : τ (w+w') x = τ w' (τ w x) := by
    change ↑(archDilationUnit F S (w + w')) * x =
      ↑(archDilationUnit F S w') * (↑(archDilationUnit F S w) * x)
    rw [archDilationUnit_add, Units.val_mul, ← mul_assoc]
    congr 1
    exact mul_comm _ _
  have hv : eval v ∈ Q := ⟨v,hvZ,rfl⟩
  have hDM := dixmierMalliavin_action μ Q τ hzero hmul hcont horbit (eval v) hv
  obtain ⟨terms, hterms, hsum⟩ := AddSubmonoid.exists_list_of_mem_closure hDM
  have hfactor (i : Fin terms.length) :
      ∃ (φ : M → ℂ) (a : V), a ∈ Z ∧ ContDiff ℝ (∞ : ℕ∞ω) φ ∧ HasCompactSupport φ ∧
        terms.get i = fun x ↦ ∫ w, φ w * eval a (τ w x) ∂μ := by
    obtain ⟨φ, _, ⟨a, ha, rfl⟩, hφ, hc, eqn⟩ := hterms _ (terms.get_mem i)
    exact ⟨φ, a, ha, hφ, hc, eqn⟩
  choose φ a ha hφ hc eqn using hfactor
  refine ⟨terms.length, φ, fun i ↦ synth (a i), fun i ↦ ⟨hφ i, hc i⟩,
    fun i ↦ ?_, fun h i ↦ ?_, fun x ↦ ?_⟩
  · refine ⟨fun j ↦ archEquiv (a i j), fun x ↦ (hsynth (a i) x).trans ?_⟩
    exact Finset.sum_congr rfl fun j _ ↦ congrArg (· * t j (Multiplicative.ofAdd x.2)) (harch _ _).symm
  · simpa only [Z, ite_eq_left h, Submodule.mem_comap, ContinuousLinearMap.coe_coe] using ha i
  · have hs : (∑ i : Fin terms.length, terms.get i) = eval v := calc
      _ = (List.ofFn terms.get).sum := List.sum_ofFn.symm
      _ = terms.sum := congrArg List.sum (List.ofFn_get terms)
      _ = _ := hsum
    calc
      _ = eval v x := (congrArg (fun g : Eₛ ↦ g (Multiplicative.ofAdd x)) he).symm
      _ = ∑ i, terms.get i x := by rw [← hs, Finset.sum_apply]
      _ = _ := Finset.sum_congr rfl fun i _ ↦ congrFun (eqn i) x

end DirectionalFactorization
namespace ConvolutionCover

private abbrev realBruhatCoordinate : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] ℝ :=
  PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 ↦ ℝ)

private theorem complexUnit_log_angle_chart :
    ∃ e : ℂˣ ≃ₜ* Multiplicative (ElementaryLieGroup 1 1 0 PUnit.{1}),
      ∀ (t : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) a b,
        (e.symm (Multiplicative.ofAdd (elementaryCover t a b))).val =
          Complex.exp ((t.1 0 : ℂ) + ((2 * Real.pi * t.2 0 : ℝ) : ℂ) * Complex.I) := by
  let X := ElementaryLieGroup 1 1 0 PUnit.{1}
  let A := AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)
  let phase (u : ℂˣ) : Circle := ⟨u.val / (‖u.val‖ : ℂ), by
    apply mem_sphere_zero_iff_norm.mpr
    simp [u.ne_zero]⟩
  let z (x : X) : ℂ := (Real.exp (x.1 0) : ℂ) * (A (x.2.1 0) : ℂ)
  have hz (x : X) : ‖z x‖ = Real.exp (x.1 0) := by simp [z]
  let Z (x : X) := Units.mk0 (z x) (norm_pos_iff.mp ((Real.exp_pos _).trans_eq (hz x).symm))
  let L (u : ℂˣ) : X := (WithLp.toLp 2 (fun _ ↦ Real.log ‖u.val‖), fun _ ↦ A.symm (phase u), 0, 0)
  have hcont : Continuous phase := by
    apply Continuous.subtype_mk
    exact Units.continuous_val.div (Complex.continuous_ofReal.comp Units.continuous_val.norm)
      (fun u ↦ Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr u.ne_zero))
  let e : Multiplicative X ≃ₜ* ℂˣ :=
    { toFun := fun x ↦ Z x.toAdd
      invFun := fun u ↦ Multiplicative.ofAdd (L u)
      left_inv := fun x ↦ by
        change L (Z x.toAdd) = x.toAdd
        refine Prod.ext ?_ (Prod.ext ?_ (Subsingleton.elim _ _))
        · ext j
          have hj : j = 0 := Subsingleton.elim _ _
          subst hj
          change Real.log ‖z _‖ = _
          rw [hz, Real.log_exp]
        · funext j
          have hj : j = 0 := Subsingleton.elim _ _
          subst hj
          apply A.injective
          rw [show (L (Z x.toAdd)).2.1 0 = A.symm (phase (Z x.toAdd)) from rfl, A.apply_symm_apply]
          apply Subtype.ext
          change z x.toAdd / (‖z x.toAdd‖ : ℂ) = _
          rw [hz]
          exact mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')
      right_inv := fun u ↦ by
        apply Units.ext
        change (Real.exp (Real.log ‖u.val‖) : ℂ) * (A (A.symm (phase u)) : ℂ) = u.val
        rw [Real.exp_log (norm_pos_iff.mpr u.ne_zero), A.apply_symm_apply]
        exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr u.ne_zero))
      map_mul' := fun x y ↦ by
        apply Units.ext
        change (Real.exp (x.toAdd.1 0 + y.toAdd.1 0) : ℂ) *
          (A (x.toAdd.2.1 0 + y.toAdd.2.1 0) : ℂ) = z x.toAdd * z y.toAdd
        simp only [z, A, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_add, Circle.coe_mul,
          Real.exp_add, Complex.ofReal_mul]
        ring
      continuous_toFun := by
        apply Units.isEmbedding_val₀.continuous_iff.mpr
        change Continuous z
        exact (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
          ((PiLp.continuous_apply 2 _ 0).comp continuous_fst))).mul (continuous_subtype_val.comp
          (A.continuous.comp ((continuous_apply 0).comp (continuous_fst.comp continuous_snd))))
      continuous_invFun := by
        change Continuous L
        refine Continuous.prodMk ?_ ((continuous_pi fun _ ↦ A.symm.continuous.comp hcont).prodMk continuous_const)
        exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦
          Units.continuous_val.norm.log (fun u ↦ norm_ne_zero_iff.mpr u.ne_zero)) }
  refine ⟨e.symm, fun t a b ↦ ?_⟩
  change (Real.exp (t.1 0) : ℂ) * (A (t.2 0 : AddCircle (1 : ℝ)) : ℂ) = _
  simp [A, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk, Circle.coe_exp,
    Complex.exp_add, Complex.ofReal_exp]

private theorem realUnit_log_sign_chart :
    ∃ w : ℝˣ ≃ₜ* Multiplicative (ElementaryLieGroup 1 0 0 (ZMod 2)), ∀ x,
      realBruhatCoordinate (w x).toAdd.1 = Real.log x.val ∧
      (w x).toAdd.2.2.2 = if 0 < x.val then 0 else 1 := by
  let X := ElementaryLieGroup 1 0 0 (ZMod 2)
  let s (x : ℝˣ) : ZMod 2 := if 0 < x.val then 0 else 1
  let u (x : ℝˣ) : Multiplicative X := Multiplicative.ofAdd
    (realBruhatCoordinate.symm (Real.log x.val), 0, 0, s x)
  let r (y : X) := Real.exp (realBruhatCoordinate y.1)
  let v (y : Multiplicative X) : ℝˣ := Units.mk0
    (if y.toAdd.2.2.2 = 0 then r y.toAdd else -r y.toAdd)
    (by split <;> simp [r, Real.exp_ne_zero])
  have hs : Continuous s := by
    have hco : IsClopen {x : ℝˣ | 0 < x.val} := by
      refine ⟨?_, isOpen_lt continuous_const Units.continuous_val⟩
      have h : {x : ℝˣ | 0 < x.val} = {x | 0 ≤ x.val} :=
        Set.ext fun x ↦ (show 0 < x.val ↔ 0 ≤ x.val from ⟨le_of_lt, fun h ↦ lt_of_le_of_ne h x.ne_zero.symm⟩)
      rw [h]
      exact isClosed_le continuous_const Units.continuous_val
    exact Continuous.if (by simp [hco.frontier_eq]) continuous_const continuous_const
  have hlog : Continuous (fun x : ℝˣ ↦ Real.log x.val) := continuous_iff_continuousAt.mpr
    fun x ↦ (Real.continuousAt_log x.ne_zero).comp Units.continuous_val.continuousAt
  let w : ℝˣ ≃ₜ* Multiplicative X :=
    { toFun := u
      invFun := v
      left_inv := fun x ↦ by
        apply Units.ext
        change (if s x = 0 then Real.exp (Real.log x.val) else -Real.exp (Real.log x.val)) = x.val
        rw [Real.exp_log_eq_abs x.ne_zero]
        by_cases h : 0 < x.val
        · simp [s, h, abs_of_pos h]
        · simp [s, h, abs_of_nonpos (le_of_not_gt h)]
      right_inv := fun y ↦ by
        change (realBruhatCoordinate.symm (Real.log (v y).val), 0, 0, s (v y)) = y.toAdd
        refine Prod.ext ?_ (Prod.ext (Subsingleton.elim _ _) (Prod.ext (Subsingleton.elim _ _) ?_))
        · change realBruhatCoordinate.symm (Real.log (if y.toAdd.2.2.2 = 0 then _ else _)) = _
          split <;> simp only [r, Real.log_neg_eq_log, Real.log_exp, realBruhatCoordinate.symm_apply_apply]
        · have hb : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
          rcases hb y.toAdd.2.2.2 with h | h <;> simp [s, v, h, r, Real.exp_pos, (Real.exp_pos _).le]
      map_mul' := fun x y ↦ by
        change (realBruhatCoordinate.symm (Real.log (x.val * y.val)), 0, 0, s (x*y)) =
          ((realBruhatCoordinate.symm (Real.log x.val), 0, 0, s x) : X) +
          (realBruhatCoordinate.symm (Real.log y.val), 0, 0, s y)
        refine Prod.ext ?_ (Prod.ext (Subsingleton.elim _ _) (Prod.ext (Subsingleton.elim _ _) ?_))
        · change realBruhatCoordinate.symm (Real.log (x.val * y.val)) = _
          rw [Real.log_mul x.ne_zero y.ne_zero, map_add]
          rfl
        · change s (x*y) = s x + s y
          rcases lt_or_gt_of_ne x.ne_zero with hx | hx <;> rcases lt_or_gt_of_ne y.ne_zero with hy | hy
          · simp [s, hx.not_gt, hy.not_gt, mul_pos_of_neg_of_neg hx hy]; decide
          · simp [s, hx.not_gt, hy, (mul_neg_of_neg_of_pos hx hy).not_gt]
          · simp [s, hx, hy.not_gt, (mul_neg_of_pos_of_neg hx hy).not_gt]
          · simp [s, hx, hy, mul_pos hx hy]
      continuous_toFun := (realBruhatCoordinate.symm.continuous.comp hlog).prodMk
        (continuous_const.prodMk (continuous_const.prodMk hs))
      continuous_invFun := by
        apply Units.isOpenEmbedding_val.isInducing.continuous_iff.mpr
        change Continuous (fun y : X ↦ if y.2.2.2 = 0 then r y else -r y)
        have hco : IsClopen {y : X | y.2.2.2 = 0} :=
          (isClopen_discrete ({0} : Set (ZMod 2))).preimage (continuous_snd.comp (continuous_snd.comp continuous_snd))
        have hr : Continuous r := Real.continuous_exp.comp (realBruhatCoordinate.continuous.comp continuous_fst)
        exact Continuous.if (by simp [hco.frontier_eq]) hr hr.neg }
  exact ⟨w, fun x ↦ ⟨realBruhatCoordinate.apply_symm_apply _, rfl⟩⟩

section MixedCover

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
local notation "archMul(" ι ", " κ ")" => ((ι → ℝˣ) × (κ → ℂˣ))

private theorem archimedeanUnits_elementaryChart
    (r : ℝˣ ≃ₜ* Multiplicative (ElementaryLieGroup 1 0 0 (ZMod 2)))
    (c : ℂˣ ≃ₜ* Multiplicative (ElementaryLieGroup 1 1 0 PUnit.{1}))
    (iR : ι ≃ Fin (Fintype.card ι)) (iC : κ ≃ Fin (Fintype.card κ))
    (iA : ι ⊕ κ ≃ Fin (Fintype.card (ι ⊕ κ))) :
    let H := ElementaryLieGroup (Fintype.card (ι ⊕ κ)) (Fintype.card κ) 0
      (Fin (Fintype.card ι) → ZMod 2)
    ∃ e : archMul(ι, κ) ≃ₜ* Multiplicative H, ∀ y : H,
      (∀ i, (e.symm (Multiplicative.ofAdd y)).1 i = r.symm (Multiplicative.ofAdd
        (WithLp.toLp 2 (fun _ ↦ y.1 (iA (.inl i))), 0, 0, y.2.2.2 (iR i)))) ∧
      (∀ j, (e.symm (Multiplicative.ofAdd y)).2 j = c.symm (Multiplicative.ofAdd
        (WithLp.toLp 2 (fun _ ↦ y.1 (iA (.inr j))), (fun _ ↦ y.2.1 (iC j)), 0, PUnit.unit))) := by
  classical
  intro H
  let GroupModel := archMul(ι, κ)
  let R (y : H) (i : ι) : ElementaryLieGroup 1 0 0 (ZMod 2) :=
    (WithLp.toLp 2 (fun _ ↦ y.1 (iA (.inl i))), 0, 0, y.2.2.2 (iR i))
  let C (y : H) (j : κ) : ElementaryLieGroup 1 1 0 PUnit.{1} :=
    (WithLp.toLp 2 (fun _ ↦ y.1 (iA (.inr j))), fun _ ↦ y.2.1 (iC j), 0, PUnit.unit)
  let Z (y : H) : GroupModel := (fun i ↦ r.symm (Multiplicative.ofAdd (R y i)),
    fun j ↦ c.symm (Multiplicative.ofAdd (C y j)))
  let rad (u : GroupModel) := Sum.elim (fun i ↦ (r (u.1 i)).toAdd.1 0) (fun j ↦ (c (u.2 j)).toAdd.1 0)
  let Y (u : GroupModel) : H := (WithLp.toLp 2 (fun k ↦ rad u (iA.symm k)),
    fun k ↦ (c (u.2 (iC.symm k))).toAdd.2.1 0, 0, fun k ↦ (r (u.1 (iR.symm k))).toAdd.2.2.2)
  have hR (u : GroupModel) (i : ι) : R (Y u) i = (r (u.1 i)).toAdd := by
    refine Prod.ext ?_ (Prod.ext (Subsingleton.elim _ _) (Prod.ext (Subsingleton.elim _ _) ?_))
    · ext k
      have hk : k = 0 := Subsingleton.elim _ _
      subst hk; simp [R, Y, rad]
    · simp [R, Y]
  have hC (u : GroupModel) (j : κ) : C (Y u) j = (c (u.2 j)).toAdd := by
    refine Prod.ext ?_ (Prod.ext ?_ (Subsingleton.elim _ _))
    · ext k
      have hk : k = 0 := Subsingleton.elim _ _
      subst hk; simp [C, Y, rad]
    · funext k
      have hk : k = 0 := Subsingleton.elim _ _
      subst hk; simp [C, Y]
  have hrz (y : H) (i : ι) : r ((Z y).1 i) = Multiplicative.ofAdd (R y i) := r.apply_symm_apply _
  have hcz (y : H) (j : κ) : c ((Z y).2 j) = Multiplicative.ofAdd (C y j) := c.apply_symm_apply _
  let e : Multiplicative H ≃ₜ* GroupModel :=
    { toFun := fun y ↦ Z y.toAdd
      invFun := fun u ↦ Multiplicative.ofAdd (Y u)
      left_inv := fun y ↦ by
        change Y (Z y.toAdd) = y.toAdd
        refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext (Subsingleton.elim _ _) ?_))
        · ext k
          obtain ⟨k, rfl⟩ := iA.surjective k
          cases k with
          | inl i => simp [Y, rad, hrz, R]
          | inr j => simp [Y, rad, hcz, C]
        · funext k; simp [Y, hcz, C]
        · funext k; simp [Y, hrz, R]
      right_inv := fun u ↦ Prod.ext (funext fun i ↦ r.injective
        ((hrz (Y u) i).trans (congrArg Multiplicative.ofAdd (hR u i)))) (funext fun j ↦ c.injective
        ((hcz (Y u) j).trans (congrArg Multiplicative.ofAdd (hC u j))))
      map_mul' := fun x y ↦ by
        refine Prod.ext (funext fun i ↦ ?_) (funext fun j ↦ ?_)
        · apply r.injective
          change r ((Z (x.toAdd + y.toAdd)).1 i) = r ((Z x.toAdd).1 i * (Z y.toAdd).1 i)
          simp only [hrz, map_mul]
          exact congrArg Multiplicative.ofAdd (Prod.ext rfl (Prod.ext (Subsingleton.elim _ _)
            (Prod.ext (Subsingleton.elim _ _) rfl)))
        · apply c.injective
          change c ((Z (x.toAdd + y.toAdd)).2 j) = c ((Z x.toAdd).2 j * (Z y.toAdd).2 j)
          simp only [hcz, map_mul]
          exact congrArg Multiplicative.ofAdd (Prod.ext rfl (Prod.ext rfl (Subsingleton.elim _ _)))
      continuous_toFun := by
        change Continuous Z
        apply Continuous.prodMk (continuous_pi fun i ↦ r.symm.continuous.comp ?_)
          (continuous_pi fun j ↦ c.symm.continuous.comp ?_)
        · change Continuous (fun y : H ↦ R y i)
          exact ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦
            (PiLp.continuous_apply 2 _ _).comp continuous_fst)).prodMk (continuous_const.prodMk
              (continuous_const.prodMk ((continuous_apply _).comp
                (continuous_snd.comp (continuous_snd.comp continuous_snd)))))
        · change Continuous (fun y : H ↦ C y j)
          exact ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦
            (PiLp.continuous_apply 2 _ _).comp continuous_fst)).prodMk ((continuous_pi fun _ ↦
              (continuous_apply _).comp (continuous_fst.comp continuous_snd)).prodMk continuous_const)
      continuous_invFun := by
        have hr (i : ι) : Continuous (fun u : GroupModel ↦ (r (u.1 i)).toAdd) :=
          r.continuous.comp ((continuous_apply _).comp continuous_fst)
        have hc (j : κ) : Continuous (fun u : GroupModel ↦ (c (u.2 j)).toAdd) :=
          c.continuous.comp ((continuous_apply _).comp continuous_snd)
        change Continuous Y
        refine ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun k ↦ ?_)).prodMk
          ((continuous_pi fun k ↦ (continuous_apply 0).comp (continuous_fst.comp (continuous_snd.comp
            (hc (iC.symm k))))).prodMk (continuous_const.prodMk (continuous_pi fun k ↦
              continuous_snd.comp (continuous_snd.comp (continuous_snd.comp (hr (iR.symm k)))))))
        cases h : iA.symm k with
        | inl i => exact (PiLp.continuous_apply 2 _ 0).comp (continuous_fst.comp (hr i))
        | inr j => exact (PiLp.continuous_apply 2 _ 0).comp (continuous_fst.comp (hc j)) }
  exact ⟨e.symm, fun _ ↦ ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩⟩

private theorem archimedeanUnits_elementaryCover
    (iR : ι ≃ Fin (Fintype.card ι)) (iC : κ ≃ Fin (Fintype.card κ))
    (iA : ι ⊕ κ ≃ Fin (Fintype.card (ι ⊕ κ))) :
    let H := ElementaryLieGroup (Fintype.card (ι ⊕ κ)) (Fintype.card κ) 0
      (Fin (Fintype.card ι) → ZMod 2)
    ∃ e : archMul(ι, κ) ≃ₜ* Multiplicative H, ∀ t a b,
      let u := e.symm (Multiplicative.ofAdd (elementaryCover t a b))
      (∀ i, (u.1 i).val = (if b (iR i) = 0 then 1 else -1) * Real.exp (t.1 (iA (.inl i)))) ∧
      (∀ j, (u.2 j).val = Complex.exp ((t.1 (iA (.inr j)) : ℂ) +
        ((2 * Real.pi * t.2 (iC j) : ℝ) : ℂ) * Complex.I)) := by
  intro H
  obtain ⟨r, hr⟩ := realUnit_log_sign_chart
  obtain ⟨c, hc⟩ := complexUnit_log_angle_chart
  obtain ⟨e, he⟩ := archimedeanUnits_elementaryChart r c iR iC iA
  refine ⟨e, fun t a b ↦ ⟨fun i ↦ ?_, fun j ↦ ?_⟩⟩
  · let u := (e.symm (Multiplicative.ofAdd (elementaryCover t a b))).1 i
    have h := hr u
    have hu := congrArg r ((he (elementaryCover t a b)).1 i)
    change r u = _ at hu
    rw [r.apply_symm_apply] at hu
    rw [hu] at h
    have hlog : Real.exp (t.1 (iA (.inl i))) = |u.val| :=
      (congrArg Real.exp h.1).trans (Real.exp_log_eq_abs u.ne_zero)
    change u.val = _ * _
    rw [hlog, show b (iR i) = _ from h.2]
    by_cases hp : 0 < u.val
    · simp [hp, abs_of_pos hp]
    · simp [hp, abs_of_nonpos (le_of_not_gt hp)]
  · rw [(he (elementaryCover t a b)).2 j]
    exact hc (WithLp.toLp 2 fun _ ↦ t.1 (iA (.inr j)), WithLp.toLp 2 fun _ ↦ t.2 (iC j)) 0 PUnit.unit

end MixedCover


section InfinitePlaces

variable (F : Type*) [Field F] [NumberField F]
local notation "RPlace" => {v : InfinitePlace F // v.IsReal}
local notation "CPlace" => {v : InfinitePlace F // v.IsComplex}
local notation "Wmix" => mixedEmbedding.mixedSpace F
local notation "R" => InfiniteAdeleRing.ringEquiv_mixedSpace F
local notation "m" => Fintype.card (RPlace ⊕ CPlace)
local notation "n" => Fintype.card CPlace
local notation "P" => (Fin (Fintype.card RPlace) → ZMod 2)
local notation "H" => ElementaryLieGroup m n 0 P
local notation "X" => EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)

private theorem exists_archExp_cover :
    ∃ (e : (InfiniteAdeleRing F)ˣ ≃ₜ* Multiplicative H) (L : X ≃L[ℝ] Wmix),
      ∀ x, (e.symm (Multiplicative.ofAdd (elementaryCover x 0 0))).val =
        (R).symm (NormedSpace.exp (L x)) := by
  classical
  let iR := Fintype.equivFin RPlace
  let iC := Fintype.equivFin CPlace
  let iA := Fintype.equivFin (RPlace ⊕ CPlace)
  obtain ⟨e₀, he₀⟩ := archimedeanUnits_elementaryCover iR iC iA
  let u : (InfiniteAdeleRing F)ˣ ≃ₜ* (Wmix)ˣ :=
    ⟨Units.mapEquiv (R).toMulEquiv,
      (continuous_ringEquiv_mixedSpace (F := F)).units_map _,
      (continuous_infiniteAdeleRingEquivMixedSpace_symm F).units_map _⟩
  let u' := (ContinuousMulEquiv.prodUnits _ _).trans
    (ContinuousMulEquiv.mk'
      ((ContinuousMulEquiv.piUnits (M := fun _ : RPlace ↦ ℝ)).toHomeomorph.prodCongr
        (ContinuousMulEquiv.piUnits (M := fun _ : CPlace ↦ ℂ)).toHomeomorph)
      (fun x y ↦ Prod.ext rfl rfl))
  let e := (u.trans u').trans e₀
  let L : X ≃ₗ[ℝ] Wmix := {
    toFun := fun x ↦ (fun i ↦ x.1 (iA (.inl i)), fun j ↦
      (x.1 (iA (.inr j)) : ℂ) + ((2 * Real.pi * x.2 (iC j) : ℝ) : ℂ) * Complex.I)
    invFun := fun y ↦ (WithLp.toLp 2 (fun k ↦ Sum.elim y.1 (fun j ↦ (y.2 j).re) (iA.symm k)),
      WithLp.toLp 2 (fun k ↦ (y.2 (iC.symm k)).im / (2 * Real.pi)))
    left_inv := fun x ↦ by
      apply Prod.ext
      · ext k
        obtain ⟨k, rfl⟩ := iA.surjective k
        cases k <;> simp [Complex.add_re, Complex.mul_re]
      · ext k
        have hπ : 2 * Real.pi ≠ 0 := by positivity
        simp [Complex.add_im, Complex.mul_im]
    right_inv := fun y ↦ by
      have hπ : 2 * Real.pi ≠ 0 := by positivity
      apply Prod.ext
      · funext i; simp
      · funext j
        dsimp only
        simp only [iA.symm_apply_apply, iC.symm_apply_apply]
        change ((y.2 j).re : ℂ) + ((2 * Real.pi * ((y.2 j).im / (2 * Real.pi)) : ℝ) : ℂ) *
          Complex.I = y.2 j
        have hmul : 2 * Real.pi * ((y.2 j).im / (2 * Real.pi)) = (y.2 j).im := by field_simp
        rw [hmul, Complex.re_add_im]
    map_add' := fun x y ↦ by
      apply Prod.ext
      · rfl
      · funext j
        apply Complex.ext
        · simp [Complex.add_re, Complex.mul_re]
        · simp [Complex.add_im, Complex.mul_im, mul_add]
    map_smul' := fun c x ↦ by
      apply Prod.ext
      · rfl
      · funext j
        apply Complex.ext
        · simp [Complex.add_re, Complex.mul_re, Complex.real_smul, smul_eq_mul]
        · simp [Complex.add_im, Complex.mul_im, Complex.real_smul, smul_eq_mul]; ring
  }
  let chart : X ≃L[ℝ] Wmix := {
    toLinearEquiv := L
    continuous_toFun := by
      change Continuous (fun x : X ↦ ((fun i ↦ x.1 (iA (.inl i))), fun j ↦
        (x.1 (iA (.inr j)) : ℂ) + ((2 * Real.pi * x.2 (iC j) : ℝ) : ℂ) * Complex.I))
      have hr (i : Fin m) : Continuous (fun x : X ↦ x.1 i) :=
        (PiLp.continuous_apply 2 _ i).comp continuous_fst
      have ht (j : Fin n) : Continuous (fun x : X ↦ x.2 j) :=
        (PiLp.continuous_apply 2 _ j).comp continuous_snd
      exact (continuous_pi fun i ↦ hr (iA (.inl i))).prodMk
        (continuous_pi fun j ↦ (Complex.continuous_ofReal.comp (hr (iA (.inr j)))).add
          ((Complex.continuous_ofReal.comp (continuous_const.mul (ht (iC j)))).mul_const Complex.I))
    continuous_invFun := by
      change Continuous (fun y : Wmix ↦ (WithLp.toLp 2 (fun k ↦ Sum.elim y.1
        (fun j ↦ (y.2 j).re) (iA.symm k)), WithLp.toLp 2 (fun k ↦ (y.2 (iC.symm k)).im / (2 * Real.pi))))
      refine ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun k ↦ ?_)).prodMk
        ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun k ↦ (Complex.continuous_im.comp
          ((continuous_apply _).comp continuous_snd)).div_const _))
      cases iA.symm k with
      | inl i => exact (continuous_apply i).comp continuous_fst
      | inr j => exact Complex.continuous_re.comp ((continuous_apply j).comp continuous_snd)
  }
  refine ⟨e, chart, fun x ↦ ?_⟩
  apply (R).injective
  rw [(R).apply_symm_apply]
  change (R) ((e.symm (Multiplicative.ofAdd (elementaryCover x 0 0))).val) = NormedSpace.exp (L x)
  have he : (R) ((e.symm (Multiplicative.ofAdd (elementaryCover x 0 0))).val) =
      ((fun i ↦ ((e₀.symm (Multiplicative.ofAdd (elementaryCover x 0 0))).1 i).val),
        fun j ↦ ((e₀.symm (Multiplicative.ofAdd (elementaryCover x 0 0))).2 j).val) := by
    change (R) ((R).symm _) = _
    rw [(R).apply_symm_apply]
    rfl
  rw [he]
  apply Prod.ext
  · funext i
    have hr := (NormedSpace.map_exp ((Pi.evalRingHom (fun _ : RPlace ↦ ℝ) i).comp
      (RingHom.fst _ _)) ((continuous_apply i).comp continuous_fst) (L x)).symm
    change ((e₀.symm (Multiplicative.ofAdd (elementaryCover x 0 0))).1 i).val =
      (NormedSpace.exp (L x)).1 i
    refine (?_ : _ = NormedSpace.exp ((L x).1 i)).trans hr
    rw [← Real.exp_eq_exp_ℝ]
    change _ = Real.exp (x.1 (iA (.inl i)))
    simpa using (he₀ x 0 0).1 i
  · funext j
    have hc := (NormedSpace.map_exp ((Pi.evalRingHom (fun _ : CPlace ↦ ℂ) j).comp
      (RingHom.snd _ _)) ((continuous_apply j).comp continuous_snd) (L x)).symm
    change ((e₀.symm (Multiplicative.ofAdd (elementaryCover x 0 0))).2 j).val =
      (NormedSpace.exp (L x)).2 j
    refine (?_ : _ = NormedSpace.exp ((L x).2 j)).trans hc
    rw [← Complex.exp_eq_exp_ℂ]
    exact (he₀ x 0 0).2 j

end InfinitePlaces


section PushCompactTests

variable {A B : Type*} [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A]
  [T2Space A] [LocallyCompactSpace A] [SecondCountableTopology A]
  [MeasurableSpace A] [BorelSpace A]
  [CommGroup B] [TopologicalSpace B] [IsTopologicalGroup B]
  [T2Space B] [LocallyCompactSpace B] [MeasurableSpace B] [BorelSpace B]

/-- Push a compact Schwartz–Bruhat density through an open cover with discrete kernel,
using the prescribed Haar measure on the target. -/
private theorem push_compact_test (p : A →* B) (hp : IsOpenQuotientMap p)
    [DiscreteTopology p.ker] (μ : Measure A) [μ.IsHaarMeasure] [μ.Regular]
    (μB : Measure B) [μB.IsHaarMeasure] [μB.Regular]
    (f : SchwartzBruhat A) (hf : HasCompactSupport f.val) :
    ∃ h : bruhatCompactSupportSubmodule B, ∀ ψ : B → ℂ, Continuous ψ →
      ∫ x, h.val x * ψ x ∂μB = ∫ y, f y * ψ (p y) ∂μ := by
  classical
  let K := p.ker
  have hK : IsClosed (K : Set A) := isClosed_singleton.preimage hp.continuous
  let : IsClosed (K : Set A) := hK
  let : (Measure.count : Measure K).IsHaarMeasure := count_isHaarMeasure_of_discreteTopology
  let : (Measure.count : Measure K).Regular := count_regular_of_discreteTopology
  let : MeasurableSpace (A ⧸ K) := borel (A ⧸ K)
  let : BorelSpace (A ⧸ K) := ⟨rfl⟩
  let e : (A ⧸ K) ≃ₜ* B :=
    (QuotientGroup.quotientKerEquivOfSurjective p hp.surjective).toContinuousMulEquiv
      (fun V ↦ by
        rw [← (QuotientGroup.isQuotientMap_mk K).isOpen_preimage]
        exact hp.isQuotientMap.isOpen_preimage)
  have he (x : A) : e (QuotientGroup.mk x) = p x := rfl
  let g := schwartzBruhatCosetIntegral K Measure.count hK f
  let b : SchwartzBruhat B := ⟨_, schwartzBruhat_mem_comp_equiv e.symm g.property⟩
  have hb (x : A) : b (p x) = ∫ k : K, f (x * k.val) ∂Measure.count := by
    change g (e.symm (p x)) = _
    rw [← he, e.symm_apply_apply]
    exact schwartzBruhatCosetIntegral_mk K Measure.count hK f x
  have hc : HasCompactSupport b.val := by
    apply HasCompactSupport.of_support_subset_isCompact (hf.isCompact.image hp.continuous)
    intro x hx
    by_contra hnot
    obtain ⟨y, rfl⟩ := hp.surjective x
    apply hx
    rw [hb]
    apply integral_eq_zero_of_ae
    exact Eventually.of_forall fun k ↦ image_eq_zero_of_notMem_tsupport fun hk ↦
      hnot ⟨y * k.val, hk, by rw [map_mul, (MonoidHom.mem_ker.mp k.property), mul_one]⟩
  obtain ⟨ν, hν, -⟩ := weilQuotientMeasure_existsUnique K hK μ (Measure.count : Measure K)
  let : ν.IsHaarMeasure := hν.1
  let : ν.Regular := hν.2.1
  let νB := Measure.map e ν
  let : νB.IsHaarMeasure := e.isHaarMeasure_map ν
  let : νB.Regular := Measure.Regular.map e.toHomeomorph
  let c := Measure.haarScalarFactor μB νB
  have hscale : μB = c • νB := Measure.isMulLeftInvariant_eq_smul_of_regular μB νB
  have hc0 : c ≠ 0 := (Measure.haarScalarFactor_pos_of_isHaarMeasure μB νB).ne'
  let h : bruhatCompactSupportSubmodule B := ⟨b.val, (mem_bruhatSmoothSubmodule_iff _).mpr (schwartzBruhat_isBruhatSmooth b), hc⟩
  refine ⟨(c : ℂ)⁻¹ • h, fun ψ hψ ↦ ?_⟩
  have hcont : Continuous (fun y ↦ f y * ψ (p y)) :=
    (continuous_schwartzBruhat_apply f).mul (hψ.comp hp.continuous)
  have hcmp : HasCompactSupport (fun y ↦ f y * ψ (p y)) := hf.mul_right
  have hweil := (weilQuotientIntegral_L1 K hK μ (Measure.count : Measure K) ν hν
    (hcont.integrable_of_hasCompactSupport hcmp)).2.2
  have hcoset (q : A ⧸ K) :
      lcaCosetIntegral K Measure.count (fun y ↦ f y * ψ (p y)) q = b (e q) * ψ (e q) := by
    obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective q
    rw [he, hb]
    have hk (k : K) : p (x * k.val) = p x := by
      rw [map_mul, MonoidHom.mem_ker.mp k.property, mul_one]
    have hi := (lcaCosetIntegral_mem_schwartzBruhat K Measure.count hK f).1 x
    rw [lcaCosetIntegral_mk K Measure.count _ x
      ((hi.mul_const (ψ (p x))).congr (Eventually.of_forall fun k ↦ by dsimp only; rw [hk])),
      ← integral_mul_const]
    exact integral_congr_ae (Eventually.of_forall fun k ↦ by dsimp only; rw [hk])
  rw [hweil]
  simp_rw [hcoset]
  change ∫ x, ((c : ℂ)⁻¹ * b x) * ψ x ∂μB = _
  rw [hscale, integral_smul_nnreal_measure]
  change (c : ℝ) • (∫ x, ((c : ℂ)⁻¹ * b x) * ψ x ∂Measure.map e ν) = _
  have hmap := integral_map_equiv (μ := ν) e.toHomeomorph.toMeasurableEquiv
    (fun x : B ↦ ((c : ℂ)⁻¹ * b x) * ψ x)
  have hmap' : (∫ (x : B), ((c : ℂ)⁻¹ * b x) * ψ x ∂Measure.map e ν) =
    ∫ q : A ⧸ K, ((c : ℂ)⁻¹ * b (e q)) * ψ (e q) ∂ν := hmap
  rw [hmap']
  have hc0' : (c : ℂ) ≠ 0 := by exact_mod_cast hc0
  calc
    _ = (c : ℂ) * (∫ q : A ⧸ K, (c : ℂ)⁻¹ * (b (e q) * ψ (e q)) ∂ν) := by
      rw [Complex.real_smul]
      apply congrArg ((c : ℂ) * ·)
      exact integral_congr_ae (Eventually.of_forall fun q ↦ mul_assoc _ _ _)
    _ = _ := by rw [integral_const_mul, ← mul_assoc, mul_inv_cancel₀ hc0', one_mul]

end PushCompactTests
section FiniteTemplateStabilizer

private theorem locallyConstant_compact_unit_stabilizer {R : Type*} [CommRing R]
    [TopologicalSpace R] [IsTopologicalRing R] (f : R → ℂ)
    (hl : IsLocallyConstant f) (hc : HasCompactSupport f) :
    ∃ H : OpenSubgroup Rˣ, ∀ u ∈ H, ∀ x : R, f (u.val * x) = f x := by
  let Delta : Subgroup Rˣ := {
    carrier := {u | ∀ x : R, f (u.val * x) = f x}
    one_mem' := fun x ↦ by simp
    mul_mem' := fun {u v} hu hv x ↦ by
      change f ((u * v).val * x) = f x
      rw [Units.val_mul, mul_assoc, hu, hv]
    inv_mem' := fun {u} hu x ↦ by
      have h := hu (u.inv * x)
      change f ((u⁻¹ : Rˣ).val * x) = f x
      change f (u.val * (u.inv * x)) = f (u.inv * x) at h
      rw [← mul_assoc, u.val_inv, one_mul] at h
      exact h.symm
  }
  let V : Set (Rˣ × R) := {p | f (p.1.val * p.2) = f p.2}
  have hV : IsOpen V := by
    have h₁ := hl.comp_continuous ((Units.continuous_val.comp continuous_fst).mul continuous_snd)
    have h₂ := hl.comp_continuous (continuous_snd : Continuous (Prod.snd : Rˣ × R → R))
    have hh := (h₁.comp₂ h₂ (· = ·)) ({True} : Set Prop)
    have e : (fun p : Rˣ × R ↦ f (p.1.val * p.2) = f p.2) ⁻¹' {True} = V := by
      ext p
      simp [V]
    exact e ▸ hh
  have hcontain : ({1} : Set Rˣ) ×ˢ tsupport f ⊆ V := by
    rintro ⟨u,x⟩ ⟨hu,hx⟩
    have e : u = 1 := hu
    subst e
    simp [V]
  obtain ⟨U,O,hU,_,h₁,hO,hUV⟩ := generalized_tube_lemma isCompact_singleton hc.isCompact hV hcontain
  have hN : ∀ᶠ u : Rˣ in 𝓝 1, u ∈ U := hU.mem_nhds (h₁ rfl)
  have hI : ∀ᶠ u : Rˣ in 𝓝 1, u⁻¹ ∈ U := by
    have h : Tendsto (fun u : Rˣ ↦ u⁻¹) (𝓝 1) (𝓝 1) := by
      simpa only [inv_one] using (continuous_inv.continuousAt (x := (1 : Rˣ))).tendsto
    exact h.eventually hN
  have hD : (Delta : Set Rˣ) ∈ 𝓝 1 := by
    filter_upwards [hN,hI] with u hu hv
    intro x
    by_cases hx : x ∈ tsupport f
    · exact hUV (show (u,x) ∈ U ×ˢ O from ⟨hu,hO hx⟩)
    · by_cases hy : u.val * x ∈ tsupport f
      · have h' : f (u.inv * (u.val * x)) = f (u.val * x) :=
          hUV (show ((u⁻¹, u.val * x) : Rˣ × R) ∈ U ×ˢ O from ⟨hv,hO hy⟩)
        simpa only [← mul_assoc, u.inv_val, one_mul] using h'.symm
      · rw [image_eq_zero_of_notMem_tsupport hx, image_eq_zero_of_notMem_tsupport hy]
  exact ⟨⟨Delta,Delta.isOpen_of_mem_nhds hD⟩,fun _ h ↦ h⟩

variable (F : Type*) [Field F] [NumberField F]
local notation "Places(" K ")" => HeightOneSpectrum (𝓞 K)
private theorem bruhatStage_locallyConstant_compactSupport {GroupModel : Type*}
    [CommGroup GroupModel] [TopologicalSpace GroupModel] [IsTopologicalGroup GroupModel] [T2Space GroupModel]
    [TotallyDisconnectedSpace GroupModel]
    (hcompact : ∀ K : Set GroupModel, IsCompact K → ∃ H : Subgroup GroupModel, IsCompact (H : Set GroupModel) ∧ K ⊆ H)
    (a : BruhatStructuralPair GroupModel) (e : ElementaryLCAPresentation a.quotient)
    (s : SchwartzBruhatStage e) :
    IsLocallyConstant (schwartzBruhatStageRealization a e s) ∧
      HasCompactSupport (schwartzBruhatStageRealization a e s) := by
  classical
  obtain ⟨U, -, hU, hgen⟩ := a.property.2.1
  obtain ⟨H, hH, hUH⟩ := hcompact _ (hU.image continuous_subtype_val)
  have h := ((H.comap a.val.1.subtype).closure_le).2
    (fun x hx ↦ hUH (mem_image_of_mem _ hx))
  rw [hgen] at h
  have hc : IsCompact (a.val.1 : Set GroupModel) :=
    hH.of_isClosed_subset (a.val.1.isClosed_of_isOpen a.property.1)
      fun x hx ↦ h (Subgroup.mem_top (x := (⟨x, hx⟩ : a.val.1)))
  let : CompactSpace a.val.1 := isCompact_iff_compactSpace.mp hc
  let : NonarchimedeanGroup a.quotient := {
    is_nonarchimedean := fun V hV ↦ by
      let q := QuotientGroup.mk' ((OrderDual.ofDual a.val.2).comap a.val.1.subtype)
      have hq : Continuous q := QuotientGroup.continuous_mk
      have hp : q ⁻¹' V ∈ 𝓝 (1 : a.val.1) :=
        hq.continuousAt.preimage_mem_nhds (by simpa only [map_one] using hV)
      obtain ⟨W, ⟨hW, h1W⟩, hWV⟩ := (nhds_basis_isClopen (1 : a.val.1)).mem_iff.mp hp
      obtain ⟨B, hB⟩ := IsTopologicalGroup.exist_openSubgroup_sub_clopen_nhds_of_one hW h1W
      refine ⟨⟨B.toSubgroup.map q, QuotientGroup.isOpenMap_coe _ B.isOpen⟩, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      exact hWV (hB hx) }
  let : T1Space a.quotient := QuotientGroup.t1Space_iff.2
    (a.property.2.2.1.1.preimage continuous_subtype_val)
  let : LocallyConnectedSpace (AddCircle (1 : ℝ)) :=
    (QuotientAddGroup.isQuotientMap_mk _).isCoinducing.locallyConnectedSpace
  let : LocallyConnectedSpace (Multiplicative
      (ElementaryLieGroup e.realDim e.torusDim e.latticeRank e.finiteFactor)) :=
    inferInstanceAs (LocallyConnectedSpace
      (ElementaryLieGroup e.realDim e.torusDim e.latticeRank e.finiteFactor))
  let : LocallyConnectedSpace a.quotient :=
    e.equiv.symm.toHomeomorph.isQuotientMap.isCoinducing.locallyConnectedSpace
  let : DiscreteTopology a.quotient := discreteTopology_iff_isOpen_singleton_one.2 (by
    rw [← totallyDisconnectedSpace_iff_connectedComponent_singleton.1 inferInstance (1 : a.quotient)]
    exact isOpen_connectedComponent)
  refine ⟨(IsLocallyConstant.iff_exists_open _).2 fun x ↦ ?_, ?_⟩
  · by_cases hx : x ∈ a.val.1
    · let q : a.val.1 → a.quotient := QuotientGroup.mk
      let V := q ⁻¹' {q ⟨x, hx⟩}
      have hV : IsOpen V := (isOpen_discrete _).preimage QuotientGroup.continuous_mk
      refine ⟨Subtype.val '' V, a.property.1.isOpenEmbedding_subtypeVal.isOpenMap _ hV,
        ⟨⟨x, hx⟩, rfl, rfl⟩, ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      have heq : q y = q ⟨x, hx⟩ := hy
      simp only [schwartzBruhatStageRealization_apply, dite_eq_left y.property, dite_eq_left hx]
      exact congrArg (fun z ↦ s (Multiplicative.toAdd (e.equiv z))) heq
    · refine ⟨(a.val.1 : Set GroupModel)ᶜ, (a.val.1.isClosed_of_isOpen a.property.1).isOpen_compl, hx, ?_⟩
      intro y hy
      change y ∉ a.val.1 at hy
      simp only [schwartzBruhatStageRealization_apply, dite_eq_right hy, dite_eq_right hx]
  · apply HasCompactSupport.of_support_subset_isCompact hc
    intro x hx
    by_contra h
    change x ∉ a.val.1 at h
    exact hx (by simp only [schwartzBruhatStageRealization_apply, dite_eq_right h])

private theorem schwartzBruhat_locallyConstant_compactSupport {GroupModel : Type*}
    [CommGroup GroupModel] [TopologicalSpace GroupModel] [IsTopologicalGroup GroupModel] [T2Space GroupModel]
    [TotallyDisconnectedSpace GroupModel]
    (hcompact : ∀ K : Set GroupModel, IsCompact K → ∃ H : Subgroup GroupModel, IsCompact (H : Set GroupModel) ∧ K ⊆ H)
    (f : SchwartzBruhat GroupModel) : IsLocallyConstant (f : GroupModel → ℂ) ∧ HasCompactSupport (f : GroupModel → ℂ) := by
  let S : Submodule ℂ (GroupModel → ℂ) :=
    { carrier := {h | IsLocallyConstant h ∧ HasCompactSupport h}
      zero_mem' := ⟨IsLocallyConstant.const 0, HasCompactSupport.zero⟩
      add_mem' := fun hf hg ↦ ⟨hf.1.comp₂ hg.1 (· + ·), hf.2.add hg.2⟩
      smul_mem' := fun c _ hf ↦ ⟨hf.1.comp (c • ·), hf.2.smul_left⟩ }
  have hle : schwartzBruhatSubmodule GroupModel ≤ S := by
    refine iSup_le fun a ↦ iSup_le fun p ↦ ?_
    rintro _ ⟨x, rfl⟩
    exact bruhatStage_locallyConstant_compactSupport hcompact a p x
  exact hle f.property

section
variable (w : Places(F))
local notation "GroupModel" => Multiplicative (w.adicCompletion F)

private theorem finitePlace_exists_compactOpenSubgroup {s : Set GroupModel} (hs : IsCompact s) :
    ∃ H : OpenSubgroup GroupModel, IsCompact (H : Set GroupModel) ∧ s ⊆ H := by
  let := properSpace_adicCompletion w (K := F)
  have hs' : IsCompact (Multiplicative.toAdd '' s) := hs.image continuous_toAdd
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall 0).1 hs'.isBounded
  let B := IsUltrametricDist.closedBall_openAddSubgroup (w.adicCompletion F)
    (lt_max_of_lt_right (zero_lt_one' ℝ) : 0 < max r 1)
  let H : OpenSubgroup GroupModel := ⟨B.toAddSubgroup.toSubgroup, B.isOpen⟩
  refine ⟨H, isCompact_closedBall (0 : w.adicCompletion F) _, fun x hx ↦ ?_⟩
  exact Metric.closedBall_subset_closedBall (le_max_left r _) (hr (mem_image_of_mem _ hx))

end

private theorem adicCompletion_compact_subset_addSubgroup (w : Places(F))
    (K : Set (w.adicCompletion F)) (hK : IsCompact K) :
    ∃ H : AddSubgroup (w.adicCompletion F), IsCompact (H : Set (w.adicCompletion F)) ∧ K ⊆ H := by
  obtain ⟨H, hH, hKH⟩ :=
    finitePlace_exists_compactOpenSubgroup F w (hK.image continuous_ofAdd)
  exact ⟨H.toSubgroup.toAddSubgroup, hH, fun x hx ↦ hKH (mem_image_of_mem _ hx)⟩

/-- Compact sets in a finite product fit in products of compact additive subgroups. -/
private theorem finitePlaceProduct_compact_subset_subgroup (S : Finset (Places(F)))
    (K : Set (Multiplicative (FinitePlaceProduct F S))) (hK : IsCompact K) :
    ∃ H : Subgroup (Multiplicative (FinitePlaceProduct F S)),
      IsCompact (H : Set (Multiplicative (FinitePlaceProduct F S))) ∧ K ⊆ H := by
  choose B hB hKB using fun w : S ↦ adicCompletion_compact_subset_addSubgroup F w.val _
    (hK.image ((continuous_apply w).comp continuous_toAdd))
  exact ⟨(AddSubgroup.pi univ B).toSubgroup, isCompact_univ_pi hB,
    fun x hx w _ ↦ hKB w (mem_image_of_mem _ hx)⟩

section
variable {GroupModel : Type*} [CommGroup GroupModel] [TopologicalSpace GroupModel] [IsTopologicalGroup GroupModel]
  [T2Space GroupModel] [LocallyCompactSpace GroupModel]

private theorem schwartzBruhat_compactOpen_indicator (H : OpenSubgroup GroupModel)
    (hc : IsCompact (H : Set GroupModel)) : ∃ f : SchwartzBruhat GroupModel, ∀ x, f x = (H : Set GroupModel).indicator (fun _ ↦ 1) x := by
  let : CompactSpace H.toSubgroup := isCompact_iff_compactSpace.mp hc
  let : CompactSpace (lcaAnnihilator H.toSubgroup) :=
    isCompact_iff_compactSpace.mp (isCompact_lcaAnnihilator _ H.isOpen)
  let a : BruhatStructuralPair GroupModel := ⟨(H.toSubgroup, OrderDual.toDual H.toSubgroup),
    H.isOpen, isCompactlyGeneratedGroup_of_compact, ⟨H.isClosed, isOpen_lcaAnnihilator _ hc,
      (isCompactlyGeneratedGroup_of_compact («G» := lcaAnnihilator H.toSubgroup))⟩, le_rfl⟩
  let : Subsingleton a.quotient := QuotientGroup.subsingleton_iff.mpr (by
    exact top_unique fun x _ ↦ x.property)
  let : Unique a.quotient := uniqueOfSubsingleton 1
  let Y := Multiplicative (ElementaryLieGroup 0 0 0 PUnit)
  let : Unique Y := uniqueOfSubsingleton 1
  let e : ElementaryLCAPresentation a.quotient :=
    ⟨0, 0, 0, PUnit, (MulEquiv.ofUnique : a.quotient ≃* Y).toContinuousMulEquiv
      (fun S ↦ iff_of_true (isOpen_discrete _) (isOpen_discrete _))⟩
  have hf : (fun _ ↦ (1 : ℂ)) ∈ elementarySchwartzSubmodule 0 0 0 PUnit := by
    refine ⟨fun _ _ ↦ contDiff_const, fun i ↦ ?_⟩
    rw [Subsingleton.elim i (0, 0, 0, 0), elementarySchwartzBound_zero]
    simp
  let s : SchwartzBruhatStage e := ⟨_, hf⟩
  refine ⟨schwartzBruhatStageInclusion a e s, fun x ↦ ?_⟩
  rw [schwartzBruhatStageInclusion_apply, schwartzBruhatStageRealization_apply]
  by_cases hx : x ∈ H
  · rw [dite_eq_left (show x ∈ a.val.1 from hx), indicator_of_mem hx]
  · rw [dite_eq_right (show x ∉ a.val.1 from hx), indicator_of_notMem hx]

end

variable (S : Finset (Places(F)))
local notation "Bfin" => FinitePlaceProduct F S

private theorem exists_template_compact_open_stabilizer {n : ℕ}
    (t : Fin n → SchwartzBruhat (Multiplicative Bfin)) :
    ∃ H : OpenSubgroup Bfinˣ, IsCompact (H : Set Bfinˣ) ∧
      ∀ u ∈ H, ∀ i x, t i (Multiplicative.ofAdd (u.val * x)) = t i (Multiplicative.ofAdd x) := by
  let (v : S) : ProperSpace (v.val.adicCompletion F) := properSpace_adicCompletion v.val
  let : TotallyDisconnectedSpace (Multiplicative Bfin) :=
    inferInstanceAs (TotallyDisconnectedSpace (∀ v : S, v.val.adicCompletion F))
  let : T2Space (Multiplicative Bfin) := inferInstanceAs (T2Space (∀ v : S, v.val.adicCompletion F))
  have hs (i : Fin n) := schwartzBruhat_locallyConstant_compactSupport
    (finitePlaceProduct_compact_subset_subgroup F S) (t i)
  choose K hK using fun i ↦ locallyConstant_compact_unit_stabilizer
    (fun x : Bfin ↦ t i (Multiplicative.ofAdd x))
    ((hs i).1.comp_continuous continuous_ofAdd)
    ((hs i).2.comp_homeomorph Homeomorph.ofAdd)
  let e := ContinuousMulEquiv.piUnits (M := fun v : S ↦ v.val.adicCompletion F)
  let Uv (v : S) : Subgroup ((v.val.adicCompletion F)ˣ) := (v.val.adicCompletionIntegers F).units
  let U := (Subgroup.pi univ Uv).comap e.toMonoidHom
  have hUo : IsOpen (U : Set Bfinˣ) := by
    apply IsOpen.preimage e.continuous
    apply isOpen_set_pi finite_univ
    intro v hv
    exact Submonoid.isOpen_units (Valued.isOpen_valuationSubring _)
  have hUc : IsCompact (U : Set Bfinˣ) := by
    apply e.toHomeomorph.isCompact_preimage.mpr
    apply isCompact_univ_pi
    intro v
    exact Submonoid.units_isCompact
      (isCompact_iff_compactSpace.mpr (compactSpace_adicCompletionIntegers v.val))
  let Delta := ⨅ i, (K i).toSubgroup
  have hD : IsOpen (Delta : Set Bfinˣ) := by
    rw [Subgroup.coe_iInf]
    change IsOpen (⋂ i, (K i : Set Bfinˣ))
    exact isOpen_iInter_of_finite fun i ↦ (K i).isOpen
  let H : OpenSubgroup Bfinˣ := ⟨Delta ⊓ U, hD.inter hUo⟩
  refine ⟨H, hUc.of_isClosed_subset H.isClosed (fun _ h ↦ h.2), fun u hu i ↦ ?_⟩
  exact hK i u (Subgroup.mem_iInf.mp hu.1 i)

end FiniteTemplateStabilizer

section FullCover

variable {m n : ℕ} {P : Type*} [AddCommGroup P] [TopologicalSpace P] [DiscreteTopology P]
local notation "Xc" => EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)
local notation "Hc" => ElementaryLieGroup m n 0 P

private def signedElementaryCover : Xc × P →+ Hc where
  toFun z := elementaryCover z.1 0 z.2
  map_zero' := elementaryCoverZeroHom.map_zero
  map_add' x y := Prod.ext rfl
    (Prod.ext (funext fun i ↦ AddCircle.coe_add (1 : ℝ) (x.1.2 i) (y.1.2 i)) rfl)

private theorem signedElementaryCover_isOpenQuotientMap :
    IsOpenQuotientMap (signedElementaryCover (m := m) (n := n) (P := P)) := by
  let q : (Fin n → ℝ) → (Fin n → AddCircle (1 : ℝ)) :=
    fun t i ↦ (t i : AddCircle (1 : ℝ))
  have hq : IsOpenQuotientMap q := IsOpenQuotientMap.piMap
    (fun _ ↦ QuotientAddGroup.isOpenQuotientMap_mk)
  let q' : EuclideanSpace ℝ (Fin n) → (Fin n → AddCircle (1 : ℝ)) :=
    q ∘ EuclideanSpace.equiv (Fin n) ℝ
  have hq' : IsOpenQuotientMap q' :=
    hq.comp (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph.isOpenQuotientMap
  let Z : Unique (Fin 0 → ℤ) := uniqueOfSubsingleton 0
  have he : IsOpenQuotientMap (fun b : P ↦ ((0 : Fin 0 → ℤ), b)) := by
    have heq : (fun b : P ↦ ((0 : Fin 0 → ℤ), b)) =
        (Homeomorph.uniqueProd (Fin 0 → ℤ) P).symm := by
      funext b
      exact Prod.ext (Subsingleton.elim _ _) rfl
    rw [heq]
    exact (Homeomorph.uniqueProd (Fin 0 → ℤ) P).symm.isOpenQuotientMap
  exact (IsOpenQuotientMap.id.prodMap (hq'.prodMap he)).comp
    (Homeomorph.prodAssoc (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin n)) P).isOpenQuotientMap

private theorem signedElementaryCover_injOn_nhds :
    ∃ W ∈ 𝓝 (0 : Xc × P), InjOn (signedElementaryCover (m := m) (n := n) (P := P)) W := by
  let W := ⋂ i : Fin n, (fun v : Xc × P ↦ v.1.2 i) ⁻¹'
    Ioo (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1)
  have hW : IsOpen W := isOpen_iInter_of_finite fun i ↦ isOpen_Ioo.preimage
    ((PiLp.continuous_apply 2 _ i).comp (continuous_snd.comp continuous_fst))
  have hzero : 0 ∈ W := by simp [W]; norm_num
  refine ⟨W, hW.mem_nhds hzero, fun x hx y hy h ↦ Prod.ext (Prod.ext ?_ ?_) ?_⟩
  · exact congrArg (fun v : Hc ↦ v.1) h
  · apply PiLp.ext
    intro i
    apply AddCircle.injOn_coe_Ico (1 : ℝ) (-(1 / 2 : ℝ))
      (Ioo_subset_Ico_self (mem_iInter.mp hx i)) (Ioo_subset_Ico_self (mem_iInter.mp hy i))
    exact congrArg (fun v : Hc ↦ v.2.1 i) h
  · exact congrArg (fun v : Hc ↦ v.2.2.2) h

end FullCover

private theorem discrete_ker_of_injOn_nhds {A B : Type*} [Group A] [TopologicalSpace A]
    [IsTopologicalGroup A] [Group B] (p : A →* B) (h : ∃ W ∈ 𝓝 1, InjOn p W) :
    DiscreteTopology p.ker := by
  obtain ⟨W, hW, hi⟩ := h
  obtain ⟨V,hVW,hVo,hV⟩ := mem_nhds_iff.mp hW
  apply discreteTopology_iff_isOpen_singleton_one.mpr
  have he : (Subtype.val : p.ker → A) ⁻¹' V = {1} := by
    ext x
    change x.val ∈ V ↔ x = 1
    exact ⟨fun hx ↦ Subtype.ext (hi (hVW hx) (hVW hV)
      ((MonoidHom.mem_ker.mp x.property).trans p.map_one.symm)), fun hx ↦ hx ▸ hV⟩
  rw [← he]
  exact hVo.preimage continuous_subtype_val

section ArchCover

variable (F : Type*) [Field F] [NumberField F]
local notation "Ainf" => InfiniteAdeleRing F
local notation "Psign" => (Fin (Fintype.card {v : InfinitePlace F // v.IsReal}) → ZMod 2)
local notation "Rmix" => InfiniteAdeleRing.ringEquiv_mixedSpace F

/-- Logarithmic and angular coordinates cover the archimedean units after adding the real signs. -/
private theorem exists_signed_arch_cover :
    ∃ p : Multiplicative Ainf × Multiplicative Psign →* Ainfˣ,
      IsOpenQuotientMap p ∧ DiscreteTopology p.ker ∧
      ∀ a : Ainf, (p (Multiplicative.ofAdd a, 1)).val = (Rmix).symm (NormedSpace.exp (Rmix a)) := by
  obtain ⟨e,L,h⟩ := exists_archExp_cover F
  let l := ((Rmix).toAddEquiv.trans L.symm.toLinearEquiv.toAddEquiv).prodCongr
    (AddEquiv.refl Psign)
  let d : Multiplicative Ainf × Multiplicative Psign ≃ₜ* _ :=
    ⟨l.toMultiplicative, ((L.symm.continuous.comp
      (continuous_ringEquiv_mixedSpace (F := F))).prodMap continuous_id),
      ((continuous_infiniteAdeleRingEquivMixedSpace_symm F).comp L.continuous).prodMap continuous_id⟩
  let q := (signedElementaryCover
    (m := Fintype.card ({v : InfinitePlace F // v.IsReal} ⊕ {v : InfinitePlace F // v.IsComplex}))
    (n := Fintype.card {v : InfinitePlace F // v.IsComplex}) (P := Psign)).toMultiplicative
  let p := e.symm.toMonoidHom.comp (q.comp d.toMonoidHom)
  have hq : IsOpenQuotientMap q := signedElementaryCover_isOpenQuotientMap
  refine ⟨p, (e.symm.toHomeomorph.isOpenQuotientMap.comp hq).comp d.toHomeomorph.isOpenQuotientMap,
    discrete_ker_of_injOn_nhds p ?_, fun a ↦ ?_⟩
  · obtain ⟨W,hW,hi⟩ := signedElementaryCover_injOn_nhds
      (m := Fintype.card ({v : InfinitePlace F // v.IsReal} ⊕ {v : InfinitePlace F // v.IsComplex}))
      (n := Fintype.card {v : InfinitePlace F // v.IsComplex}) (P := Psign)
    refine ⟨d ⁻¹' W, d.continuous.continuousAt.preimage_mem_nhds (d.map_one.symm ▸ hW),
      fun x hx y hy hxy ↦ d.injective (hi hx hy (e.symm.injective hxy))⟩
  · change (e.symm (Multiplicative.ofAdd (elementaryCover (L.symm (Rmix a)) 0 0))).val = _
    rw [h, L.apply_symm_apply]

end ArchCover


section ConvertKernels

variable (F : Type*) [Field F] [NumberField F]
variable (S : Finset (HeightOneSpectrum (𝓞 F)))
local notation "Ar" => InfiniteAdeleRing F
local notation "Wmix" => mixedEmbedding.mixedSpace F
local notation "Bfin" => FinitePlaceProduct F S
local notation "Gid" => (SAdeleRing F S)ˣ
local notation "Psign" => (Fin (Fintype.card {v : InfinitePlace F // v.IsReal}) → ZMod 2)
local notation "Rmix" => InfiniteAdeleRing.ringEquiv_mixedSpace F

private theorem schwartzBruhat_product_test {A B : Type*} [CommGroup A] [TopologicalSpace A]
    [IsTopologicalGroup A] [T2Space A] [LocallyCompactSpace A] [SecondCountableTopology A]
    [CommGroup B] [TopologicalSpace B] [IsTopologicalGroup B] [T2Space B] [LocallyCompactSpace B]
    [SecondCountableTopology B]
    (f : SchwartzBruhat A) (g : SchwartzBruhat B) :
    ∃ b : SchwartzBruhat (A × B), ∀ x : A × B, b x = f x.1 * g x.2 := by
  obtain ⟨e, he⟩ := schwartzBruhat_kernel_equiv («G» := A) (H := B)
  refine ⟨e (UniformSpace.Completion.coe' (α := InductiveTensor (SchwartzBruhat A)
    (SchwartzBruhat B)) (f ⊗ₜ[ℂ] g)), fun x ↦ ?_⟩
  exact he f g x.1 x.2

/-- Integrating a product with normalized indicator factors retains its first integral. -/
private theorem integral_product_normalized {A P B : Type*}
    [MeasurableSpace A] [MeasurableSpace P] [MeasurableSpace B]
    (μ : Measure A) (ν : Measure P) (μf : Measure B) [SFinite μ] [SFinite ν] [SFinite μf]
    (v : A → ℂ) (b : P → ℂ) (f : B → ℂ) (c : ℂ) (hc : c ≠ 0)
    (hb : ∫ z, b z ∂ν = 1) (hf : ∫ z, f z ∂μf = c) :
    (∫ z : A × (P × B), (c⁻¹ * v z.1) * (b z.2.1 * f z.2.2) ∂μ.prod (ν.prod μf)) =
      ∫ x, v x ∂μ := by
  rw [integral_prod_mul (μ := μ) (ν := ν.prod μf) (fun a ↦ c⁻¹ * v a)
    (fun z : P × B ↦ b z.1 * f z.2), integral_prod_mul (μ := ν) (ν := μf) b f,
    hb, hf, one_mul, integral_const_mul]
  calc
    _ = (c⁻¹ * c) * ∫ x, v x ∂μ := by ac_rfl
    _ = _ := by rw [inv_mul_cancel₀ hc, one_mul]

/-- Convert an archimedean averaging kernel to a compact idelic test by averaging
over the common finite-place stabilizer and pushing through the signed cover. -/
private theorem sLocal_archKernel_to_test
    [T2Space Gid] [LocallyCompactSpace Gid]
    (H : OpenSubgroup Bfinˣ) (hH : IsCompact (H : Set Bfinˣ))
    (φ : Wmix → ℂ) (hφ : ContDiff ℝ (∞ : ℕ∞ω) φ) (hcφ : HasCompactSupport φ) :
    ∃ h : BruhatCompactSupport Gid,
      ∀ ψ : Gid → ℂ, Continuous ψ →
      (∀ a : Arˣ, ∀ u ∈ H, ψ ((ContinuousMulEquiv.prodUnits Ar Bfin).symm (a,u)) =
        ψ ((ContinuousMulEquiv.prodUnits Ar Bfin).symm (a,1))) →
      ∫ y : Gid, h.val y * ψ y⁻¹ ∂sMultiplicativeTamagawaMeasure F S =
      ∫ w : Wmix, φ w * ψ (DirectionalFactorization.archDilationUnit F S w) := by
  classical
  let (v : S) : ProperSpace (v.val.adicCompletion F) := properSpace_adicCompletion v.val
  let (v : InfinitePlace F) : SecondCountableTopology v.Completion :=
    (InfinitePlace.Completion.isometry_extensionEmbedding v).isEmbedding.secondCountableTopology
  let : SecondCountableTopology (Multiplicative Ar) :=
    inferInstanceAs (SecondCountableTopology ((v : InfinitePlace F) → v.Completion))
  let : LocallyCompactSpace (Multiplicative Ar) :=
    inferInstanceAs (LocallyCompactSpace ((v : InfinitePlace F) → v.Completion))
  let : T2Space (Multiplicative Ar) := inferInstanceAs (T2Space ((v : InfinitePlace F) → v.Completion))
  let : SecondCountableTopology Bfin :=
    inferInstanceAs (SecondCountableTopology (∀ v : S, v.val.adicCompletion F))
  let : LocallyCompactSpace Bfin :=
    inferInstanceAs (LocallyCompactSpace (∀ v : S, v.val.adicCompletion F))
  let : T2Space Bfin := inferInstanceAs (T2Space (∀ v : S, v.val.adicCompletion F))
  let hv := IsOpenUnits.isOpenEmbedding_unitsVal (M := Bfin)
  let : SecondCountableTopology Bfinˣ := hv.isEmbedding.secondCountableTopology
  let : LocallyCompactSpace Bfinˣ := hv.locallyCompactSpace
  let : T2Space Bfinˣ := hv.isEmbedding.t2Space
  let : MeasurableSpace (SAdeleRing F S) := instMeasurableSpaceSAdeleRing F S
  let : BorelSpace Gid := sIdele_borelSpace F S
  let : (sMultiplicativeTamagawaMeasure F S).IsHaarMeasure := sMultiplicativeTamagawaMeasure_isHaarMeasure
  let : (sMultiplicativeTamagawaMeasure F S).Regular := sMultiplicativeTamagawaMeasure_regular
  let : MeasurableSpace Ar := borel Ar
  let : BorelSpace Ar := ⟨rfl⟩
  let : MeasurableSpace Bfin := borel Bfin
  let : BorelSpace Bfin := ⟨rfl⟩
  let : BorelSpace Bfinˣ := by
    refine ⟨?_⟩
    rw [hv.isInducing.eq_induced, borel_comap, ← BorelSpace.measurable_eq]
    rfl
  let : MeasurableSpace (Multiplicative Psign) := borel _
  let : BorelSpace (Multiplicative Psign) := ⟨rfl⟩
  let : (Measure.count : Measure (Multiplicative Psign)).IsHaarMeasure :=
    count_isHaarMeasure_of_discreteTopology
  let A := Multiplicative Ar
  let P := Multiplicative Psign
  let μP : Measure P := Measure.count
  let : μP.IsHaarMeasure := count_isHaarMeasure_of_discreteTopology
  let μf : Measure Bfinˣ := Measure.haar
  let : μf.IsHaarMeasure := inferInstanceAs (Measure.haar («G» := Bfinˣ)).IsHaarMeasure
  let eR : Multiplicative Wmix ≃ₜ* A := ⟨(Rmix).symm.toAddEquiv.toMultiplicative,
    continuous_infiniteAdeleRingEquivMixedSpace_symm F, continuous_ringEquiv_mixedSpace (F := F)⟩
  let μw : Measure (Multiplicative Wmix) := (volume : Measure Wmix)
  let : μw.IsHaarMeasure := {
    toIsMulLeftInvariant := ⟨fun u ↦ Measure.IsAddLeftInvariant.map_add_left_eq_self (μ := (volume : Measure Wmix)) u.toAdd⟩
    toIsFiniteMeasureOnCompacts := inferInstanceAs (IsFiniteMeasureOnCompacts (volume : Measure Wmix))
    toIsOpenPosMeasure := inferInstanceAs (Measure.IsOpenPosMeasure (volume : Measure Wmix))
  }
  let μa : Measure A := Measure.map eR μw
  let : μa.IsHaarMeasure := eR.isHaarMeasure_map μw
  let μ : Measure (A × (P × Bfinˣ)) := μa.prod (μP.prod μf)
  let : μ.IsHaarMeasure := inferInstanceAs (μa.prod (μP.prod μf)).IsHaarMeasure
  let : TopologicalSpace.MetrizableSpace A :=
    (infiniteAdeleHomeomorphMixedSpace F).isEmbedding.metrizableSpace
  let : TopologicalSpace.MetrizableSpace Bfin := inferInstanceAs (TopologicalSpace.MetrizableSpace (∀ v : S, v.val.adicCompletion F))
  let : TopologicalSpace.MetrizableSpace Bfinˣ := hv.isEmbedding.metrizableSpace
  let : TopologicalSpace.MetrizableSpace P := inferInstance
  let : TopologicalSpace.PseudoMetrizableSpace (A × (P × Bfinˣ)) := inferInstance
  let : SigmaCompactSpace (A × (P × Bfinˣ)) := sigmaCompactSpace_of_locallyCompact_secondCountable
  let : IsLocallyFiniteMeasure μ := inferInstance
  let : BorelSpace (A × (P × Bfinˣ)) := inferInstance
  let : μ.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μ
  obtain ⟨c,hc,hd,he⟩ := exists_signed_arch_cover F
  let d : A × (P × Bfinˣ) ≃ₜ* ((A × P) × Bfinˣ) :=
    ContinuousMulEquiv.mk' (Homeomorph.prodAssoc A P Bfinˣ).symm (fun _ _ ↦ rfl)
  let e := ContinuousMulEquiv.prodUnits Ar Bfin
  let p₀ : A × (P × Bfinˣ) →* Gid :=
    e.symm.toMonoidHom.comp ((c.prodMap (MonoidHom.id Bfinˣ)).comp d.toMonoidHom)
  have hp₀ : IsOpenQuotientMap p₀ := e.symm.toHomeomorph.isOpenQuotientMap.comp
    ((hc.prodMap IsOpenQuotientMap.id).comp d.toHomeomorph.isOpenQuotientMap)
  let p := (MulEquiv.inv Gid).toMonoidHom.comp p₀
  have hp : IsOpenQuotientMap p := (Homeomorph.inv Gid).isOpenQuotientMap.comp hp₀
  have hpk (z : A × (P × Bfinˣ)) : (p z)⁻¹ = e.symm (c (z.1, z.2.1), z.2.2) :=
    inv_inv (p₀ z)
  have hK : DiscreteTopology p.ker := by
    let j : p.ker → c.ker := fun z ↦ ⟨(z.val.1, z.val.2.1), by
      have h := congrArg (fun w : Gid ↦ e w⁻¹) (MonoidHom.mem_ker.mp z.property)
      rw [hpk, e.apply_symm_apply, inv_one, map_one e] at h
      exact congrArg Prod.fst h⟩
    have h2 (z : p.ker) : z.val.2.2 = 1 := by
      have h := congrArg (fun w : Gid ↦ e w⁻¹) (MonoidHom.mem_ker.mp z.property)
      rw [hpk, e.apply_symm_apply, inv_one, map_one e] at h
      exact congrArg Prod.snd h
    have hji : Injective j := by
      intro a b hab
      apply Subtype.ext
      refine Prod.ext (congrArg (fun z : c.ker ↦ z.val.1) hab) (Prod.ext
        (congrArg (fun z : c.ker ↦ z.val.2) hab) ((h2 a).trans (h2 b).symm))
    have hj : Continuous j := (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).comp
      continuous_subtype_val |>.subtype_mk _
    refine discreteTopology_iff_isOpen_singleton_one.mpr ?_
    have hs : j ⁻¹' {j 1} = {1} := by
      ext z
      exact hji.eq_iff
    rw [← hs]
    exact (isOpen_discrete _).preimage hj
  obtain ⟨arch, harch⟩ := archimedeanSchwartzBruhat_equiv (F := F)
  let a := arch (hcφ.toSchwartzMap hφ)
  have ha (x : A) : a x = φ (Rmix x.toAdd) := harch _ _
  let H₀ : OpenSubgroup P := ⟨⊥, isOpen_discrete _⟩
  have hH₀ : (H₀ : Set P) = {1} := rfl
  obtain ⟨b,hb⟩ := schwartzBruhat_compactOpen_indicator H₀ (hH₀.symm ▸ isCompact_singleton)
  obtain ⟨f,hf⟩ := schwartzBruhat_compactOpen_indicator H hH
  let mass : ℂ := μf.real H
  have hmass : mass ≠ 0 := by
    change ((μf (H : Set Bfinˣ)).toReal : ℂ) ≠ 0
    exact Complex.ofReal_ne_zero.mpr (ENNReal.toReal_ne_zero.mpr
      ⟨(H.isOpen.measure_pos μf ⟨1, H.one_mem⟩).ne', (hH.measure_lt_top (μ := μf)).ne⟩)
  obtain ⟨g,hg⟩ := schwartzBruhat_product_test b f
  obtain ⟨j,hj⟩ := schwartzBruhat_product_test (mass⁻¹ • a) g
  have hjv (z : A × (P × Bfinˣ)) : j z = ((mass⁻¹ * φ (Rmix z.1.toAdd)) * b z.2.1) * f z.2.2 := by
    rw [hj, hg]
    change mass⁻¹ * a z.1 * (b z.2.1 * f z.2.2) = _
    rw [ha]
    ac_rfl
  have haj : HasCompactSupport (fun x : A ↦ φ (Rmix x.toAdd)) :=
    hcφ.comp_homeomorph eR.symm.toHomeomorph
  have hjc : HasCompactSupport j.val := by
    apply HasCompactSupport.of_support_subset_isCompact
      (haj.isCompact.prod ((isCompact_singleton (x := (1 : P))).prod hH))
    intro z hz
    have hz' := hz
    change j z ≠ 0 at hz'
    rw [hjv] at hz'
    have hm := mul_ne_zero_iff.mp hz'
    refine ⟨subset_tsupport _ ((mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hm.1).1).2), ?_, ?_⟩
    · by_contra hnot
      exact (mul_ne_zero_iff.mp hm.1).2 (by rw [hb, hH₀, indicator_of_notMem hnot])
    · change z.2.2 ∈ H
      by_contra hnot
      exact hm.2 (by rw [hf, indicator_of_notMem hnot])
  obtain ⟨h,hh⟩ := push_compact_test p hp μ (sMultiplicativeTamagawaMeasure F S) j hjc
  refine ⟨h, fun ψ hψ hψH ↦ (hh (fun y ↦ ψ y⁻¹) (hψ.comp continuous_inv)).trans ?_⟩
  have hF (z : A × (P × Bfinˣ)) :
      j z * ψ (p z)⁻¹ = (mass⁻¹ * (φ (Rmix z.1.toAdd) * ψ (e.symm (c (z.1,1),1)))) *
        (b z.2.1 * f z.2.2) := by
    rw [hjv]
    by_cases h₁ : z.2.1 ∈ H₀
    · have he₁ : z.2.1 = 1 := h₁
      by_cases h₂ : z.2.2 ∈ H
      · rw [hpk, he₁, hψH _ _ h₂]
        ring
      · rw [hf, indicator_of_notMem h₂, mul_zero, zero_mul, mul_zero, mul_zero]
    · rw [hb, indicator_of_notMem h₁, mul_zero, zero_mul, zero_mul, mul_zero]
  simp_rw [hF]
  have hbI : ∫ z, b z ∂μP = 1 := by
    simp_rw [hb]
    rw [integral_indicator_const _ (isOpen_discrete _).measurableSet]
    rw [hH₀]
    change ((Measure.count : Measure P).real {1}) • (1 : ℂ) = _
    simp [measureReal_def]
  have hfI : ∫ z, f z ∂μf = mass := by
    simp_rw [hf]
    rw [integral_indicator_const _ H.isOpen.measurableSet, Complex.real_smul, mul_one]
  rw [show μ = μa.prod (μP.prod μf) from rfl,
    integral_product_normalized μa μP μf
      (fun a : A ↦ φ (Rmix a.toAdd) * ψ (e.symm (c (a,1),1)))
      (fun z ↦ b z) (fun z ↦ f z) mass hmass hbI hfI]
  change (∫ a : A, φ (Rmix a.toAdd) * ψ (e.symm (c (a,1),1)) ∂Measure.map eR μw) = _
  rw [show (Measure.map eR μw) = Measure.map eR.toHomeomorph.toMeasurableEquiv μw from rfl,
    integral_map_equiv]
  apply integral_congr_ae
  refine Eventually.of_forall fun w ↦ ?_
  let v : Wmix := w.toAdd
  let x : Ar := (Rmix).symm v
  have hx : Rmix x = v := (Rmix).apply_symm_apply v
  have hu : e.symm (c (Multiplicative.ofAdd x,1),1) =
      DirectionalFactorization.archDilationUnit F S v := by
    apply Units.ext
    rw [DirectionalFactorization.archDilationUnit_apply]
    change ((c (Multiplicative.ofAdd x,1)).val, (1 : Bfin)) =
      ((Rmix).symm (NormedSpace.exp v), 1)
    exact Prod.ext ((he x).trans (congrArg (fun z : Wmix ↦ (Rmix).symm (NormedSpace.exp z)) hx)) rfl
  exact congrArg₂ (· * ·) (congrArg φ hx) (congrArg ψ hu)

end ConvertKernels

end ConvolutionCover

end FiniteTemplateFactorization

/-- Paper: §6.2.1, p. 287. Every test in a fixed finite-template stage is a finite sum of
convolutions with additive factors in that stage. If the test has zero theta period,
the additive factors can all be chosen with zero theta period. -/
theorem sLocalTestConvolution_factorization {n : ℕ}
    (t : Fin n → SchwartzBruhat (Multiplicative (FinitePlaceProduct F S))) :
    let Y : Set (Eₛ(S)) := {g | ∃ c : Fin n → SchwartzBruhat (Multiplicative (InfiniteAdeleRing F)),
      ∀ x : SAdeleRing F S, g (Multiplicative.ofAdd x) =
        ∑ i, c i (Multiplicative.ofAdd x.1) * t i (Multiplicative.ofAdd x.2)}
    ∀ f ∈ Y, ∃ (k : ℕ) (h : Fin k → D) (g : Fin k → Eₛ(S)),
      (∀ i, g i ∈ Y) ∧
      (f ∈ (sLocalAdelicTheta F S).ker → ∀ i, g i ∈ (sLocalAdelicTheta F S).ker) ∧
      f = ∑ i, sLocalTestConvolution F S (h i) (g i) := by
  classical
  intro Y f hf
  obtain ⟨H,hH,hstab⟩ := ConvolutionCover.exists_template_compact_open_stabilizer F S t
  obtain ⟨k,φ,g,hφ,hY,hker,he⟩ := DirectionalFactorization.exists_template_arch_orbit_factorization F S t f hf volume
  choose h hh using fun i ↦ ConvolutionCover.sLocal_archKernel_to_test F S H hH (φ i) (hφ i).1 (hφ i).2
  refine ⟨k,h,g,hY,hker,SchwartzBruhat.ext fun x ↦ ?_⟩
  let ev : Eₛ(S) →ₗ[ℂ] ℂ :=
    (LinearMap.proj x).comp (schwartzBruhatSubmodule (Multiplicative (SAdeleRing F S))).subtype
  change f x = ev (∑ i, sLocalTestConvolution F S (h i) (g i))
  rw [map_sum ev]
  have he' := he x.toAdd
  refine he'.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  let ψ (y : G) : ℂ := g i (Multiplicative.ofAdd (y.val * x.toAdd))
  have hψ : Continuous ψ := (continuous_schwartzBruhat_apply (g i)).comp
    (continuous_ofAdd.comp (Units.continuous_val.mul_const x.toAdd))
  have hψH (a : (InfiniteAdeleRing F)ˣ) (u : (FinitePlaceProduct F S)ˣ) (hu : u ∈ H) :
      ψ ((ContinuousMulEquiv.prodUnits (InfiniteAdeleRing F) (FinitePlaceProduct F S)).symm (a,u)) =
      ψ ((ContinuousMulEquiv.prodUnits (InfiniteAdeleRing F) (FinitePlaceProduct F S)).symm (a,1)) := by
    obtain ⟨c,hc⟩ := hY i
    change g i (Multiplicative.ofAdd (a.val * x.toAdd.1, u.val * x.toAdd.2)) =
      g i (Multiplicative.ofAdd (a.val * x.toAdd.1, 1 * x.toAdd.2))
    rw [hc, hc]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hstab u hu j, one_mul]
  exact (hh i ψ hψ hψH).symm

private theorem sLocalTestConvolution_term_integrable (h : D) (f : Eₛ(S))
    (x : Multiplicative (SAdeleRing F S)) :
    Integrable (fun y : G ↦ h.val y * schwartzBruhatUnitTranslate y f x)
      (sMultiplicativeTamagawaMeasure F S) := by
  let : MeasurableSpace (SAdeleRing F S) := instMeasurableSpaceSAdeleRing F S
  let : BorelSpace G := sIdeleTest_borelSpace F S
  let : (sMultiplicativeTamagawaMeasure F S).IsHaarMeasure := sMultiplicativeTamagawaMeasure_isHaarMeasure
  have hcf : Continuous (fun y : G ↦ schwartzBruhatUnitTranslate y f x) := by
    simp only [schwartzBruhatUnitTranslate_apply]
    exact (continuous_schwartzBruhat_apply f).comp (continuous_ofAdd.comp
      ((Units.continuous_val.comp continuous_inv).mul continuous_const))
  exact ((bruhatCompactSupport_continuous_value h).mul hcf).integrable_of_hasCompactSupport
    h.property.2.mul_right

/-- Convolution with a fixed additive function is linear in the idelic test. -/
private def sLocalTestConvolution_testLinear (f : Eₛ(S)) : D →ₗ[ℂ] Eₛ(S) where
  toFun h := sLocalTestConvolution F S h f
  map_add' h k := by
    apply Subtype.ext
    funext x
    change (∫ y : G, (h.val y + k.val y) * schwartzBruhatUnitTranslate y f x
      ∂sMultiplicativeTamagawaMeasure F S) = _
    simp_rw [add_mul]
    exact integral_add (sLocalTestConvolution_term_integrable F S h f x)
      (sLocalTestConvolution_term_integrable F S k f x)
  map_smul' c h := by
    apply Subtype.ext
    funext x
    change (∫ y : G, (c * h.val y) * schwartzBruhatUnitTranslate y f x
      ∂sMultiplicativeTamagawaMeasure F S) = _
    simp_rw [mul_assoc]
    exact integral_const_mul c _

/-- Translating the idelic convolution factor translates the resulting additive test. -/
private theorem sLocalTestConvolution_translate (g : G) (h : D) (f : Eₛ(S)) :
    sLocalTestConvolution F S (sIdeleTestTranslate F S g h) f =
      schwartzBruhatUnitTranslate g (sLocalTestConvolution F S h f) := by
  let : MeasurableSpace (SAdeleRing F S) := instMeasurableSpaceSAdeleRing F S
  let : BorelSpace G := sIdeleTest_borelSpace F S
  let μ := sMultiplicativeTamagawaMeasure F S
  let : μ.IsHaarMeasure := sMultiplicativeTamagawaMeasure_isHaarMeasure
  apply Subtype.ext
  funext x
  let b (y : G) := (sIdeleTestTranslate F S g h).val y * schwartzBruhatUnitTranslate y f x
  change (∫ y, b y ∂μ) = _
  rw [← integral_mul_left_eq_self (μ := μ) b g]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only [b]
  rw [sIdeleTestTranslate_apply, inv_mul_cancel_left]
  change h.val y * f (Multiplicative.ofAdd (((g * y)⁻¹).val * x.toAdd)) =
    h.val y * f (Multiplicative.ofAdd ((y⁻¹).val * ((g⁻¹).val * x.toAdd)))
  rw [mul_inv_rev, Units.val_mul, mul_assoc]

/-- Projection off the empty finite factor identifies its additive tests with
Archimedean tests on the same arguments. -/
private theorem sAdeleEmptySchwartz_arch (f : Eₛ(∅)) :
    ∃ a : SchwartzBruhat (Multiplicative (InfiniteAdeleRing F)), ∀ x : SAdeleRing F ∅,
      a (Multiplicative.ofAdd x.1) = f (Multiplicative.ofAdd x) := by
  let H := Multiplicative (InfiniteAdeleRing F)
  let I := Multiplicative (SAdeleRing F ∅)
  let : Unique (FinitePlaceProduct F ∅) := inferInstanceAs
    (Unique ((w : ↥(∅ : Finset Places)) → w.val.adicCompletion F))
  let : LocallyCompactSpace H := inferInstanceAs (LocallyCompactSpace ((w : InfinitePlace F) → w.Completion))
  let : T2Space (InfiniteAdeleRing F) := inferInstanceAs (T2Space ((w : InfinitePlace F) → w.Completion))
  let : T2Space H := inferInstanceAs (T2Space (InfiniteAdeleRing F))
  let : LocallyCompactSpace I := inferInstanceAs
    (LocallyCompactSpace (InfiniteAdeleRing F × FinitePlaceProduct F ∅))
  let : T2Space I := inferInstanceAs (T2Space (InfiniteAdeleRing F × FinitePlaceProduct F ∅))
  let e : H ≃ₜ* I :=
    { toFun := fun x ↦ Multiplicative.ofAdd (x.toAdd, 0)
      invFun := fun x ↦ Multiplicative.ofAdd x.toAdd.1
      left_inv := fun _ ↦ rfl
      right_inv := fun x ↦ Prod.ext rfl (Subsingleton.elim _ _)
      map_mul' := fun x y ↦ Prod.ext rfl (Subsingleton.elim _ _)
      continuous_toFun := continuous_ofAdd.comp (continuous_toAdd.prodMk continuous_const)
      continuous_invFun := continuous_ofAdd.comp (continuous_fst.comp continuous_toAdd) }
  refine ⟨⟨f.val ∘ e, schwartzBruhat_mem_comp_equiv e f.property⟩, fun x ↦ ?_⟩
  exact congrArg (fun z : I ↦ f z) (Prod.ext rfl (Subsingleton.elim _ _))

/-- Change the finite-place index along an equality of indexing sets. -/
private theorem finitePlaceSchwartz_reindex {T U : Finset Places} (h : T = U)
    (b : SchwartzBruhat (Multiplicative (FinitePlaceProduct F T))) :
    (fun x : Multiplicative (FinitePlaceProduct F U) ↦
      b (Multiplicative.ofAdd (fun w : T ↦ x.toAdd ⟨w.val, h ▸ w.property⟩))) ∈
        schwartzBruhatSubmodule (Multiplicative (FinitePlaceProduct F U)) := by
  subst U
  exact b.property

open scoped TensorProduct in
/-- Every S-adelic test uses only finitely many finite-place templates. -/
private theorem sAdeleSchwartz_exists_finite_templates (f : Eₛ(S)) :
    ∃ (n : ℕ) (t : Fin n → SchwartzBruhat (Multiplicative (FinitePlaceProduct F S)))
      (a : Fin n → SchwartzBruhat (Multiplicative (InfiniteAdeleRing F))),
      ∀ x : SAdeleRing F S,
        f (Multiplicative.ofAdd x) =
          ∑ i, a i (Multiplicative.ofAdd x.1) * t i (Multiplicative.ofAdd x.2) := by
  classical
  let V := SchwartzBruhat (Multiplicative (FinitePlaceProduct F (S \ ∅)))
  have hS : (∅ : Finset Places) ⊆ S := Finset.empty_subset S
  obtain ⟨e, he⟩ := sAdeleDifferenceSchwartz_inductiveTensor_equiv F hS
  obtain ⟨w, rfl⟩ := e.surjective f
  obtain ⟨n, a, b, hw⟩ := TensorProduct.exists_sum_tmul_eq (show Eₛ(∅) ⊗[ℂ] V from w)
  choose c hc using fun i : Fin n ↦ sAdeleEmptySchwartz_arch F (a i)
  let h : S \ ∅ = S := Finset.sdiff_empty
  let t (i : Fin n) : SchwartzBruhat (Multiplicative (FinitePlaceProduct F S)) :=
    ⟨_, finitePlaceSchwartz_reindex F h (b i)⟩
  refine ⟨n, t, c, fun x ↦ ?_⟩
  let L : (Eₛ(∅) ⊗[ℂ] V) →ₗ[ℂ] ℂ :=
    ((LinearMap.proj (Multiplicative.ofAdd x)).comp
      (schwartzBruhatSubmodule (Multiplicative (SAdeleRing F S))).subtype).comp e.toLinearMap
  change L (show Eₛ(∅) ⊗[ℂ] V from w) = _
  rw [hw, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change e (a i ⊗ₜ[ℂ] b i) (Multiplicative.ofAdd x) = _
  rw [he]
  exact congrArg₂ (· * ·) (hc i _).symm rfl

/-- Paper: §6.2.1, p. 287. The S-unit differences span exactly the convolutions
whose idelic test factor has zero periodization. -/
theorem sLocalThetaDifferenceSpan_eq_span_convolutions :
    sLocalThetaDifferenceSpan F S = Submodule.span ℂ (Set.range fun
      p : (sIdeleTestPeriodization F S).ker × Eₛ(S) ↦ sLocalTestConvolution F S p.1.val p.2) := by
  obtain ⟨A, hA⟩ := Group.isMulFG_iff.mp (sInteger_units_finiteness_prev F S).1
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨γ, f⟩, rfl⟩
    obtain ⟨n, t, a, ha⟩ := sAdeleSchwartz_exists_finite_templates F S f
    obtain ⟨k, h, g, -, -, hs⟩ := sLocalTestConvolution_factorization F S t f ⟨a, ha⟩
    let R := unitTranslateEnd (sUnitEmbedding F S γ)
    change f - R f ∈ _
    rw [hs, map_sum, ← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    change sLocalTestConvolution F S (h i) (g i) -
      schwartzBruhatUnitTranslate (sUnitEmbedding F S γ) (sLocalTestConvolution F S (h i) (g i)) ∈ _
    rw [← sLocalTestConvolution_translate]
    let b := h i - sIdeleTestTranslate F S (sUnitEmbedding F S γ) (h i)
    have hb : b ∈ (sIdeleTestPeriodization F S).ker := by
      rw [sIdeleTestPeriodization_ker F S A hA]
      exact sIdeleTest_sub_translate_mem F S A hA γ (h i)
    have he := map_sub (sLocalTestConvolution_testLinear F S (g i)) (h i)
      (sIdeleTestTranslate F S (sUnitEmbedding F S γ) (h i))
    exact he ▸ Submodule.subset_span ⟨(⟨b, hb⟩, g i), rfl⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨h, f⟩, rfl⟩
    let L := sLocalTestConvolution_testLinear F S f
    have hle : testDifferences(A) ≤ (sLocalThetaDifferenceSpan F S).comap L := by
      refine iSup_le fun γ ↦ iSup_le fun _ ↦ ?_
      rintro _ ⟨b, rfl⟩
      change L (b - sIdeleTestTranslate F S (sUnitEmbedding F S γ) b) ∈ sLocalThetaDifferenceSpan F S
      rw [map_sub]
      change sLocalTestConvolution F S b f -
        sLocalTestConvolution F S (sIdeleTestTranslate F S (sUnitEmbedding F S γ) b) f ∈ sLocalThetaDifferenceSpan F S
      rw [sLocalTestConvolution_translate]
      exact Submodule.subset_span ⟨(γ, sLocalTestConvolution F S b f), rfl⟩
    exact hle ((sIdeleTestPeriodization_ker F S A hA).le h.property)

/-- Paper: Theorem 6.2.1.2, p. 288. The S-local theta kernel is the closure of
the S-unit differences in the original additive Schwartz–Bruhat topology. -/
alias sLocalThetaKernel_eq_topologicalClosure := sLocalThetaKernel_eq_closure_differenceSpan

/-- Paper: §6.2.1, p. 289. When the ordinary unit group is finite, the S-unit
differences generate the theta kernel algebraically for every finite S. -/
theorem sLocalThetaKernel_eq_differenceSpan_of_finite_units [Finite (𝓞 F)ˣ] :
    (sLocalAdelicTheta F S).ker = sLocalThetaDifferenceSpan F S := by
  have hr : NumberField.Units.rank F ≤ 1 := by
    by_contra! hn
    let T := (𝓞 F)ˣ ⧸ NumberField.Units.torsion F
    let : Finite (Additive T) :=
      Finite.of_surjective (fun u : (𝓞 F)ˣ ↦ Additive.ofMul (QuotientGroup.mk u : T))
        (Additive.ofMul.surjective.comp QuotientGroup.mk_surjective)
    let i : Fin (NumberField.Units.rank F) := ⟨0, by omega⟩
    let b := NumberField.Units.basisModTorsion F
    have hsurj : Surjective (b.coord i) := fun a ↦
      ⟨a • b i, by rw [map_smul, Module.Basis.coord_apply, Module.Basis.repr_self,
        Finsupp.single_eq_same, smul_eq_mul, mul_one]⟩
    let : Finite ℤ := Finite.of_surjective (b.coord i) hsurj
    exact _root_.not_finite ℤ
  exact sLocalThetaKernel_eq_differenceSpan_of_rank_le_one (F := F) (S := S) hr

/-- Paper: Corollary 6.2.1.3, p. 291. In ordinary unit rank one the algebraic
difference span is closed for every S and every class number. -/
theorem isClosed_sLocalThetaDifferenceSpan_of_rank_one (hr : NumberField.Units.rank F = 1) :
    IsClosed (sLocalThetaDifferenceSpan F S : Set (Eₛ(S))) := by
  exact isClosed_sLocalThetaDifferenceSpan_of_rank_le_one (S := S) hr.le

section HigherRank

local notation "Coeff" => SchwartzBruhat (Multiplicative (InfiniteAdeleRing F))
local notation "Ufin(" v ")" => Submonoid.ofClass (HeightOneSpectrum.adicCompletionIntegers F v)
local notation "Characters" => PontryaginDual ((v : S) → (Ufin(v.val)).units)
local notation "arch(" u ")" => Units.map (algebraMap (𝓞 F) (InfiniteAdeleRing F)).toMonoidHom u
local notation "finitePart(" u ")" => fun v : S ↦ (Ufin(v.val)).unitsEquivUnitsType.symm
  (Units.map (algebraMap (𝓞 F) (v.val.adicCompletionIntegers F)).toMonoidHom u)

/-- Paper: Remark 6.2.1.4, p. 292. An ordinary unit acts on each Archimedean
coefficient by inverse dilation times the character of its finite template. -/
def ordinaryUnitCoefficientAction (η : Characters) (u : (𝓞 F)ˣ) : Module.End ℂ Coeff :=
  (η (finitePart(u)) : ℂ) • unitTranslateEnd (arch(u))

/-- Paper: Remark 6.2.1.4, p. 292. Evaluation on an Archimedean coefficient includes
both the finite-template scalar and the inverse of the Archimedean unit. -/
theorem ordinaryUnitCoefficientAction_apply (η : Characters) (u : (𝓞 F)ˣ)
    (f : Coeff) (x : InfiniteAdeleRing F) :
    ordinaryUnitCoefficientAction F S η u f (Multiplicative.ofAdd x) =
      (η (finitePart(u)) : ℂ) * f (Multiplicative.ofAdd ((arch(u)).inv * x)) := by
  rfl

local notation "rankF" => NumberField.Units.rank F
local notation "V∞" => EuclideanSpace ℝ (Fin (Module.finrank ℚ F))
local notation "Sch(" V ")" => SchwartzMap V ℂ
local notation "Eucl(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "archPoint(" c ", " x ", " y ")" =>
  (InfiniteAdeleRing.ringEquiv_mixedSpace F).symm (c (x, y))
local notation "dilate(" B ", " z ")" =>
  z • (SchwartzMap.compCLMOfContinuousLinearEquiv (F := ℂ) ℂ B)

/-- Paper: Remark 6.2.1.4, p. 292. A basis of the ordinary units modulo torsion,
its lifts, and a single change of Schwartz coordinates realizing their actions as
commuting strict contractions with the indicated determinant factors. -/
structure OrdinaryUnitContractionModel (η : Characters) where
  basis : Module.Basis (Fin rankF) ℤ (Additive ((𝓞 F)ˣ ⧸ NumberField.Units.torsion F))
  unit : Fin rankF → (𝓞 F)ˣ
  lift_basis : ∀ i, Additive.ofMul (QuotientGroup.mk (unit i)) = basis i
  common_chamber : ∀ v : InfinitePlace F,
    (∀ i, v (unit i : F) < 1) ∨ (∀ i, 1 < v (unit i : F))
  transform : Coeff ≃L[ℂ] Sch(V∞)
  dilation : Fin rankF → V∞ ≃L[ℝ] V∞
  scalar : Fin rankF → ℂ
  commute : ∀ i j, Function.Commute (dilation i) (dilation j)
  contracting : ∀ i, ‖(dilation i).toContinuousLinearMap‖ < 1
  norm_scalar : ∀ i, ‖scalar i‖ = Real.sqrt |(dilation i).toLinearMap.det|
  norm_scalar_lt_one : ∀ i, ‖scalar i‖ < 1
  intertwine : ∀ i f x, transform (ordinaryUnitCoefficientAction F S η (unit i) f) x =
    scalar i * transform f (dilation i x)

/-- Paper: Remark 6.2.1.4, p. 292. In orthonormal real coordinates the transform is the
Euclidean Fourier integral in the expanding blocks of the inverse unit action. Each
generator's scalar is its finite-template character divided by the absolute real determinant
of its expanding block. -/
def OrdinaryUnitContractionModel.HasPartialFourierCoordinates {η : Characters}
    (m : OrdinaryUnitContractionModel F S η) : Prop :=
  ∃ (p q : ℕ) (toMixed : (Eucl(p) × Eucl(q)) ≃L[ℝ] mixedEmbedding.mixedSpace F)
      (toEuclidean : (Eucl(p) × Eucl(q)) ≃L[ℝ] V∞),
    (∀ x y, ‖x‖ ^ 2 + ‖y‖ ^ 2 = ∑ v : InfinitePlace F, ‖archPoint(toMixed, x, y) v‖ ^ 2) ∧
    (∀ x y, ‖toEuclidean (x, y)‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2) ∧
    (∀ i (v : InfinitePlace F),
      (v (m.unit i : F) < 1 → ∀ y, archPoint(toMixed, 0, y) v = 0) ∧
      (1 < v (m.unit i : F) → ∀ x, archPoint(toMixed, x, 0) v = 0)) ∧
    (∀ (f : Coeff) ξ y, m.transform f (toEuclidean (ξ, y)) =
      FourierTransform.fourier
        (fun x : Eucl(p) ↦ f (Multiplicative.ofAdd (archPoint(toMixed, x, y)))) ξ) ∧
    ∀ i, m.scalar i = (η (finitePart(m.unit i)) : ℂ) *
      (↑(∏ v : InfinitePlace F, (min 1 (v (m.unit i : F))) ^ v.mult) : ℂ)

section PuncturedSpace

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "Ω" => ({0}ᶜ : Set V)
local notation "extendAtZero(" u ")" => Function.extend ((↑) : Ω → V) (fun x : Ω ↦ u x) (0 : V → ℂ)
local notation "imagePt(" B ", " x ")" =>
  (⟨B (x : V), (map_ne_zero_iff B (B).injective).2 (x).property⟩ : Ω)
local notation "equivariant(" B ", " z ")" =>
  (vectorSmoothSpace (E := ℂ) Ω ⊓ ⨅ x : Ω, LinearMap.ker
    ((LinearMap.proj (R := ℂ) (φ := fun _ : Ω ↦ ℂ) (imagePt(B, x))) -
      z⁻¹ • LinearMap.proj x))

/-- Paper: Remark 6.2.1.4, p. 292. Smooth functions on punctured Euclidean space
satisfying u(Bx) = z⁻¹ u(x). Their topology uses all derivatives on compact subsets. -/
def DilationEquivariantSmooth (B : V ≃L[ℝ] V) (z : ℂ) := ↥(equivariant(B, z))

namespace DilationEquivariantSmooth

variable {B : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d)} {z : ℂ}

instance : AddCommGroup (DilationEquivariantSmooth B z) :=
  inferInstanceAs (AddCommGroup ↥(equivariant(B, z)))

instance : Module ℂ (DilationEquivariantSmooth B z) :=
  inferInstanceAs (Module ℂ ↥(equivariant(B, z)))

instance : CoeFun (DilationEquivariantSmooth B z) (fun _ ↦ Ω → ℂ) :=
  ⟨fun u ↦ (u : ↥(equivariant(B, z))).val⟩

instance : TopologicalSpace (DilationEquivariantSmooth B z) :=
  ⨅ k : ℕ, TopologicalSpace.induced (fun u : DilationEquivariantSmooth B z ↦
    UniformOnFun.ofFun {K : Set Ω | IsCompact K} (fun x : Ω ↦
      iteratedFDeriv ℝ k (extendAtZero(u)) x.val)) inferInstance

/-- The differentiability witnesses use only the values on the punctured domain. -/
private theorem vectorOrderOn_congr_punctured {f g : V → ℂ} (m : ℕ)
    (h : EqOn f g Ω) (hf : VectorContDiffOrderOn f Ω m) : VectorContDiffOrderOn g Ω m := by
  cases m with
  | zero =>
    intro x r hB
    refine (hf x r hB).subset ?_
    rintro w ⟨p, hp, q, hq, hpq, rfl⟩
    exact ⟨p, hp, q, hq, hpq, by rw [h (hB hp), h (hB hq)]⟩
  | succ m =>
    intro i
    obtain ⟨df, hdf, hcont, horder⟩ := hf i
    refine ⟨df, fun φ x ↦ ?_, hcont, horder⟩
    exact (hdf φ x).congr (fun t ht ↦ congrArg φ (h ht).symm)
      (congrArg φ (h (by simpa using x.property)).symm)

private theorem extendAtZero_apply (u : Ω → ℂ) (x : Ω) : extendAtZero(u) x.val = u x :=
  Subtype.val_injective.extend_apply _ _ x

/-- Paper: Remark 6.2.1.4, p. 292. A function on the punctured space is represented
exactly when it is smooth there and satisfies the dilation equation. -/
theorem exists_coe_eq_iff (u : Ω → ℂ) :
    (∃ w : DilationEquivariantSmooth B z, (fun x : Ω ↦ w x) = u) ↔
      ContDiffOn ℝ (∞ : ℕ∞ω) (extendAtZero(u)) Ω ∧
        ∀ x : Ω, u (imagePt(B, x)) = z⁻¹ * u x := by
  have hrepr : (∃ w : DilationEquivariantSmooth B z, (fun x : Ω ↦ w x) = u) ↔
      u ∈ equivariant(B, z) := by
    constructor
    · rintro ⟨w, rfl⟩
      exact (show ↥(equivariant(B, z)) from w).property
    · intro hu
      exact ⟨⟨u, hu⟩, rfl⟩
  have hfix : (u ∈ ⨅ x : Ω, LinearMap.ker
      ((LinearMap.proj (R := ℂ) (φ := fun _ : Ω ↦ ℂ) (imagePt(B, x))) -
        z⁻¹ • LinearMap.proj x)) ↔ ∀ x : Ω, u (imagePt(B, x)) = z⁻¹ * u x := by
    simp only [Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply,
      LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul, sub_eq_zero]
  have hsm : u ∈ vectorSmoothSpace (E := ℂ) Ω ↔ VectorSmoothOn (extendAtZero(u)) Ω := by
    rw [vectorSmoothSpace, Submodule.mem_iInf]
    refine forall_congr' fun m ↦ ?_
    constructor
    · intro hu
      obtain ⟨f, hf, he⟩ := Submodule.mem_map.mp hu
      exact vectorOrderOn_congr_punctured m
        (fun x hx ↦ (congrFun he ⟨x, hx⟩).trans (extendAtZero_apply u ⟨x, hx⟩).symm) hf
    · intro hf
      exact Submodule.mem_map.mpr ⟨extendAtZero(u), hf, funext (extendAtZero_apply u)⟩
  rw [hrepr, Submodule.mem_inf, hfix, hsm]
  refine and_congr_left' ?_
  have hΩ : IsOpen Ω := isOpen_compl_singleton
  have hQ : @QuasiCompleteSpace ℂ ℂ _ (IsTopologicalAddGroup.rightUniformSpace ℂ) _ _ := by
    convert (inferInstance : @QuasiCompleteSpace ℂ ℂ _ PseudoMetricSpace.toUniformSpace _ _)
    exact IsUniformAddGroup.rightUniformSpace_eq
  refine ⟨?_, fun h m ↦ vectorContDiffOrderOn_of_scalar hΩ _ m (fun φ ↦ ?_) hQ⟩
  · intro h
    exact (vectorSmoothOn_iff_scalar hΩ _ hQ).mp h (ContinuousLinearMap.id ℂ ℂ)
  · have hdφ : ContDiff ℝ (∞ : ℕ∞ω) φ := (φ.restrictScalars ℝ).contDiff
    exact (hdφ.comp_contDiffOn h).of_le (by simp)

/-- Paper: Remark 6.2.1.4, p. 292. Convergence in the equivariant function space
means uniform convergence of every derivative on each compact subset away from zero. -/
theorem tendsto_iff {ι : Type*} (l : Filter ι) (u : ι → DilationEquivariantSmooth B z)
    (v : DilationEquivariantSmooth B z) :
    Filter.Tendsto u l (𝓝 v) ↔ ∀ (k : ℕ) (K : Set V), IsCompact K → K ⊆ Ω →
      TendstoUniformlyOn (fun i ↦ iteratedFDeriv ℝ k (extendAtZero(u i)))
        (iteratedFDeriv ℝ k (extendAtZero(v))) l K := by
  let a (k : ℕ) (w : DilationEquivariantSmooth B z) :=
    UniformOnFun.ofFun {K : Set Ω | IsCompact K} (fun x : Ω ↦
      iteratedFDeriv ℝ k (extendAtZero(w)) x.val)
  change Filter.Tendsto u l (@nhds _ (⨅ k : ℕ, TopologicalSpace.induced (a k) inferInstance) v) ↔ _
  rw [nhds_iInf, Filter.tendsto_iInf]
  have he (k : ℕ) : Filter.Tendsto u l (@nhds _ (TopologicalSpace.induced (a k) inferInstance) v) ↔
      ∀ K : Set Ω, IsCompact K →
        TendstoUniformlyOn (fun i (x : Ω) ↦ iteratedFDeriv ℝ k (extendAtZero(u i)) x.val)
          (fun x : Ω ↦ iteratedFDeriv ℝ k (extendAtZero(v)) x.val) l K := by
    rw [nhds_induced, Filter.tendsto_comap_iff, UniformOnFun.tendsto_iff_tendstoUniformlyOn]
    rfl
  simp_rw [he]
  constructor
  · intro h k K hK hKΩ
    let T : Set Ω := (Subtype.val : Ω → V) ⁻¹' K
    have hT : (Subtype.val : Ω → V) '' T = K := by
      rw [image_preimage_eq_inter_range, Subtype.range_coe, inter_eq_left.mpr hKΩ]
    have hc : IsCompact T := IsEmbedding.subtypeVal.isCompact_iff.mpr (hT.symm ▸ hK)
    have hU := h k T hc
    rw [Metric.tendstoUniformlyOn_iff] at hU ⊢
    intro ε hε
    filter_upwards [hU ε hε] with i hi x hx
    exact hi ⟨x, hKΩ hx⟩ hx
  · intro h k T hT
    have hU := h k ((Subtype.val : Ω → V) '' T) (hT.image continuous_subtype_val)
      (fun y hy ↦ by
        obtain ⟨x, _, hxy⟩ := hy
        exact hxy ▸ x.property)
    rw [Metric.tendstoUniformlyOn_iff] at hU ⊢
    intro ε hε
    filter_upwards [hU ε hε] with i hi x hx
    exact hi x.val ⟨x, hx, rfl⟩

end DilationEquivariantSmooth
end PuncturedSpace

local notation "punctured" => ({0}ᶜ : Set V∞)
local notation "movePt(" B ", " x ")" =>
  (⟨B (x : V∞), (map_ne_zero_iff B (B).injective).2 (x).property⟩ : punctured)

namespace DilationProof

open Filter Function Set Topology
open scoped ContDiff SchwartzMap

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private theorem dilation_pow_opNorm_le (B : X ≃L[ℝ] X) (n : ℕ) :
    ‖(B ^ n).toContinuousLinearMap‖ ≤ ‖B.toContinuousLinearMap‖ ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero]
    exact ContinuousLinearMap.norm_id_le
  | succ n ih =>
    rw [pow_succ B, pow_succ]
    change ‖(B ^ n).toContinuousLinearMap.comp B.toContinuousLinearMap‖ ≤ _
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right ih (norm_nonneg _))

private theorem dilation_pow_forward_le (B : X ≃L[ℝ] X) {r : ℝ} (hr : ‖B.toContinuousLinearMap‖ ≤ r)
    (n : ℕ) (x : X) : ‖(B ^ n) x‖ ≤ r ^ n * ‖x‖ :=
  ((B ^ n).toContinuousLinearMap.le_opNorm x).trans
    (mul_le_mul_of_nonneg_right ((dilation_pow_opNorm_le B n).trans
      (pow_le_pow_left₀ (norm_nonneg _) hr n)) (norm_nonneg _))

private theorem dilation_pow_backward_ge (B : X ≃L[ℝ] X) {r : ℝ} (hr : ‖B.toContinuousLinearMap‖ ≤ r)
    (n : ℕ) (x : X) : ‖x‖ ≤ r ^ n * ‖(B.symm ^ n) x‖ := by
  have he : (B ^ n) ((B.symm ^ n) x) = x := by
    change ((B ^ n) * (B⁻¹) ^ n) x = x
    rw [inv_pow, mul_inv_cancel]
    rfl
  simpa only [he] using dilation_pow_forward_le B hr n ((B.symm ^ n) x)

private theorem dilation_iteratedFDeriv_bound (B : X ≃L[ℝ] X) (z : ℂ)
    (f : SchwartzMap X ℂ) (k : ℕ) (x : X) :
    ‖iteratedFDeriv ℝ k (fun y ↦ z * f (B y)) x‖ ≤
      ‖z‖ * (‖iteratedFDeriv ℝ k f (B x)‖ * ‖B.toContinuousLinearMap‖ ^ k) := by
  change ‖iteratedFDeriv ℝ k (z • (f ∘ B.toContinuousLinearMap)) x‖ ≤ _
  have hf := f.smooth k
  rw [iteratedFDeriv_const_smul_apply (hf.comp B.toContinuousLinearMap.contDiff).contDiffAt,
    B.toContinuousLinearMap.iteratedFDeriv_comp_right hf x le_rfl, norm_smul]
  change ‖z‖ * _ ≤ ‖z‖ * (‖iteratedFDeriv ℝ k f (B.toContinuousLinearMap x)‖ * _)
  exact mul_le_mul_of_nonneg_left
    (by simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
      (ContinuousMultilinearMap.norm_compContinuousLinearMap_le
        (iteratedFDeriv ℝ k f (B.toContinuousLinearMap x)) (fun _ : Fin k ↦ B.toContinuousLinearMap)))
    (norm_nonneg _)

private theorem dilation_forward_bound (B : X ≃L[ℝ] X) (z : ℂ) (hB : ‖B.toContinuousLinearMap‖ ≤ 1)
    (f : SchwartzMap X ℂ) (k n : ℕ) (x : X) :
    ‖iteratedFDeriv ℝ k (fun y ↦ z ^ n * f ((B ^ n) y)) x‖ ≤
      ‖z‖ ^ n * SchwartzMap.seminorm ℂ 0 k f := by
  have hbn : ‖(B ^ n).toContinuousLinearMap‖ ≤ 1 := (dilation_pow_opNorm_le B n).trans
    (pow_le_one₀ (norm_nonneg _) hB)
  refine (dilation_iteratedFDeriv_bound (B ^ n) (z ^ n) f k x).trans ?_
  rw [norm_pow]
  calc
    _ ≤ ‖z‖ ^ n * (‖iteratedFDeriv ℝ k f ((B ^ n) x)‖ * 1) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (pow_le_one₀ (norm_nonneg _) hbn) (norm_nonneg _)) (by positivity)
    _ ≤ _ := by
      rw [mul_one]
      exact mul_le_mul_of_nonneg_left (SchwartzMap.norm_iteratedFDeriv_le_seminorm ℂ f k _) (by positivity)

private theorem dilation_backward_bound (B : X ≃L[ℝ] X) (z : ℂ) {r : ℝ}
    (hr : ‖B.toContinuousLinearMap‖ ≤ r)
    (f : SchwartzMap X ℂ) (m k n : ℕ) (x : X) :
    ‖x‖ ^ m * ‖iteratedFDeriv ℝ k (fun y ↦ (z⁻¹) ^ n * f ((B.symm ^ n) y)) x‖ ≤
      (‖z‖⁻¹ * (‖B.symm.toContinuousLinearMap‖ ^ k * r ^ m)) ^ n *
        SchwartzMap.seminorm ℂ m k f := by
  have hr₀ : 0 ≤ r := (norm_nonneg _).trans hr
  have hdx := dilation_iteratedFDeriv_bound (B.symm ^ n) ((z⁻¹) ^ n) f k x
  have hbl := pow_le_pow_left₀ (norm_nonneg ((B.symm ^ n).toContinuousLinearMap))
    (dilation_pow_opNorm_le B.symm n) k
  let y := (B.symm ^ n) x
  let C₀ := ‖iteratedFDeriv ℝ k f y‖
  calc
    _ ≤ (r ^ n * ‖y‖) ^ m * (‖z‖⁻¹ ^ n *
        (C₀ * (‖B.symm.toContinuousLinearMap‖ ^ n) ^ k)) := by
      apply mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (dilation_pow_backward_ge B hr n x) m)
      · rw [← norm_inv, ← norm_pow]
        exact hdx.trans (by gcongr)
      · positivity
      · positivity
    _ = (‖z‖⁻¹ * (‖B.symm.toContinuousLinearMap‖ ^ k * r ^ m)) ^ n * (‖y‖ ^ m * C₀) := by
      rw [mul_pow, mul_pow, mul_pow, pow_right_comm ‖B.symm.toContinuousLinearMap‖ n k,
        pow_right_comm r n m]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (SchwartzMap.le_seminorm ℂ m k f y) (by positivity)

private theorem smooth_tsum_of_locally_uniform_iteratedFDeriv {ι : Type*}
    (u : ι → X → ℂ) (hus : ∀ i, ContDiff ℝ (∞ : ℕ∞ω) (u i))
    {U : Set X} (hU : IsOpen U) (hu : ∀ x ∈ U, Summable (fun i ↦ u i x))
    (hs : ∀ k : ℕ, HasSumLocallyUniformlyOn (fun i ↦ iteratedFDeriv ℝ k (u i))
      (fun x ↦ ∑' i, iteratedFDeriv ℝ k (u i) x) U) :
    ContDiffOn ℝ (∞ : ℕ∞ω) (fun x ↦ ∑' i, u i x) U ∧
      ∀ k : ℕ, EqOn (iteratedFDeriv ℝ k (fun x ↦ ∑' i, u i x))
        (fun x ↦ ∑' i, iteratedFDeriv ℝ k (u i) x) U := by
  let p (x : X) : FormalMultilinearSeries ℝ X ℂ := fun k ↦
    ∑' i, iteratedFDeriv ℝ k (u i) x
  have hTaylor : HasFTaylorSeriesUpToOn (∞ : ℕ∞ω) (fun x ↦ ∑' i, u i x) p U := by
    constructor
    · intro x hx
      let C := (continuousMultilinearCurryFin0 ℝ X ℂ).symm
      have h0 : p x 0 = C (∑' i, u i x) := by
        exact ((hs 0).hasSum hx).unique (C.toContinuousLinearEquiv.toContinuousLinearMap.hasSum
          (hu x hx).hasSum)
      rw [h0]
      exact (continuousMultilinearCurryFin0 ℝ X ℂ).apply_symm_apply _
    · intro m _ x hx
      let C := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) ↦ X) ℂ
      have hlim : TendstoLocallyUniformlyOn
          (fun A : Finset ι ↦ fun y ↦ ∑ i ∈ A, C (iteratedFDeriv ℝ (m+1) (u i) y))
          (fun y ↦ C (p y (m+1))) atTop U := by
        refine (C.isometry.uniformContinuous.comp_tendstoLocallyUniformlyOn
          (hasSumLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn.mp (hs (m+1)))).congr ?_
        exact fun A y _ ↦ map_sum C _ _
      have hder (A : Finset ι) (y : X) (_ : y ∈ U) :
          HasFDerivAt (fun z ↦ ∑ i ∈ A, iteratedFDeriv ℝ m (u i) z)
            (∑ i ∈ A, C (iteratedFDeriv ℝ (m+1) (u i) y)) y := by
        apply HasFDerivAt.fun_sum
        intro i _
        have hlt : (m : ℕ∞ω) < (∞ : ℕ∞ω) := WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top m)
        have hd := (hus i).differentiable_iteratedFDeriv hlt
        have he : fderiv ℝ (iteratedFDeriv ℝ m (u i)) y = C (iteratedFDeriv ℝ (m+1) (u i) y) :=
          congrFun (fderiv_iteratedFDeriv (n := m) (𝕜 := ℝ) (f := u i)) y
        exact he ▸ (hd y).hasFDerivAt
      exact (hasFDerivAt_of_tendstoLocallyUniformlyOn hU hlim hder
        (fun y hy ↦ (hs m).hasSum hy) hx).hasFDerivWithinAt
    · intro m _
      exact (hasSumLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn.mp (hs m)).continuousOn
        (Filter.Eventually.of_forall fun A ↦ (continuous_finsetSum A fun i _ ↦
          (hus i).continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr le_top)).continuousOn).frequently
  refine ⟨hTaylor.contDiffOn, fun k x hx ↦ ?_⟩
  exact (iteratedFDerivWithin_of_isOpen k hU hx).symm.trans
    (hTaylor.eq_iteratedFDerivWithin_of_uniqueDiffOn (by simp) hU.uniqueDiffOn hx).symm

private theorem dilation_exists_weight (B : X ≃L[ℝ] X) (z : ℂ)
    {r : ℝ} (hr₀ : 0 ≤ r) (hr : r < 1) (k N : ℕ) :
    ∃ m ≥ N, ‖z‖⁻¹ * (‖B.symm.toContinuousLinearMap‖ ^ k * r ^ m) < 1 := by
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hr₀ hr).const_mul
    (‖z‖⁻¹ * ‖B.symm.toContinuousLinearMap‖ ^ k)
  rw [mul_zero] at ht
  obtain ⟨m, hmN, hm⟩ := ((eventually_ge_atTop N).and
    (ht.eventually_lt_const zero_lt_one)).exists
  exact ⟨m, hmN, by rwa [← mul_assoc]⟩

private theorem dilation_orbit_majorant (B : X ≃L[ℝ] X) (z : ℂ)
    (hB : ‖B.toContinuousLinearMap‖ < 1) (hz : ‖z‖ < 1)
    (k : ℕ) (K : Set X) (hK : IsCompact K) (hK₀ : K ⊆ {0}ᶜ) :
    ∃ m : ℕ, ∃ a b : ℤ → ℝ, Summable a ∧ Summable b ∧
      ∀ (f : SchwartzMap X ℂ) n x, x ∈ K →
        ‖iteratedFDeriv ℝ k (fun y ↦ z ^ n * f ((B ^ n) y)) x‖ ≤
          a n * SchwartzMap.seminorm ℂ 0 k f + b n * SchwartzMap.seminorm ℂ m k f := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨0, 0, 0, summable_zero, summable_zero, fun _ _ _ hx ↦ hx.elim⟩
  obtain ⟨x₀, hx₀, hxmin⟩ := hK.exists_isMinOn hKne continuous_norm.continuousOn
  let δ := ‖x₀‖
  have hδ : 0 < δ := norm_pos_iff.mpr (hK₀ hx₀)
  let r := ‖B.toContinuousLinearMap‖
  obtain ⟨m, -, hm⟩ := dilation_exists_weight B z (r := r) (norm_nonneg _) hB k 0
  let c := ‖z‖⁻¹ * (‖B.symm.toContinuousLinearMap‖ ^ k * r ^ m)
  let a (n : ℕ) := ‖z‖ ^ n
  let b (n : ℕ) := c ^ (n+1) / δ ^ m
  have hsa : Summable a := summable_geometric_of_lt_one (norm_nonneg _) hz
  have hsb : Summable b := by
    have hs : Summable (fun n : ℕ ↦ c ^ n) := summable_geometric_of_lt_one (by
      dsimp only [c, r]; positivity) hm
    exact ((summable_nat_add_iff 1).mpr hs).div_const _
  refine ⟨m, Int.rec a 0, Int.rec 0 b, hsa.int_rec summable_zero,
    summable_zero.int_rec hsb, fun f n x hx ↦ ?_⟩
  cases n with
  | ofNat n =>
    change ‖iteratedFDeriv ℝ k (fun y ↦ z ^ (n : ℤ) * f ((B ^ (n : ℤ)) y)) x‖ ≤
      a n * SchwartzMap.seminorm ℂ 0 k f + 0 * _
    simpa only [zpow_natCast, zero_mul, add_zero] using dilation_forward_bound B z hB.le f k n x
  | negSucc n =>
    have hn : Int.negSucc n = -((n + 1 : ℕ) : ℤ) := by omega
    have hδx : δ ≤ ‖x‖ := hxmin hx
    change ‖iteratedFDeriv ℝ k (fun y ↦ z ^ Int.negSucc n * f ((B ^ Int.negSucc n) y)) x‖ ≤
      0 * SchwartzMap.seminorm ℂ 0 k f + b n * SchwartzMap.seminorm ℂ m k f
    rw [hn, zpow_neg, zpow_natCast, ← inv_pow, zpow_neg, zpow_natCast, ← inv_pow,
      zero_mul, zero_add, div_mul_eq_mul_div]
    apply (le_div_iff₀ (pow_pos hδ _)).mpr
    rw [mul_comm]
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hδ.le hδx _) (norm_nonneg _)).trans ?_
    exact dilation_backward_bound B z (r := r) le_rfl f m k (n+1) x

private theorem dilation_orbit_hasSumUniformlyOn
    (B : X ≃L[ℝ] X) (z : ℂ) (hB : ‖B.toContinuousLinearMap‖ < 1) (hz : ‖z‖ < 1)
    (f : SchwartzMap X ℂ) (k : ℕ) (K : Set X) (hK : IsCompact K)
    (hK₀ : K ⊆ {0}ᶜ) :
    HasSumUniformlyOn (fun n : ℤ ↦ iteratedFDeriv ℝ k (fun x ↦ z ^ n * f ((B ^ n) x)))
      (fun x ↦ ∑' n : ℤ, iteratedFDeriv ℝ k (fun y ↦ z ^ n * f ((B ^ n) y)) x) K := by
  obtain ⟨m, a, b, ha, hb, hle⟩ := dilation_orbit_majorant B z hB hz k K hK hK₀
  exact HasSumUniformlyOn.of_norm_le_summable ((ha.mul_right _).add (hb.mul_right _)) (hle f)

private theorem hasSum_sub_succ_of_eventually_constant (a : ℕ → ℂ) (c : ℂ)
    (hc : ∀ᶠ n in atTop, a n = c) :
    HasSum (fun n ↦ a (n + 1) - a n) (c - a 0) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hc
  have hz : ∀ n ∉ Finset.range N, a (n + 1) - a n = 0 := by
    intro n hn
    have hle : N ≤ n := le_of_not_gt (fun h ↦ hn (Finset.mem_range.mpr h))
    rw [hN n hle, hN (n + 1) (hle.trans (Nat.le_succ n)), sub_self]
  have hs := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℕ) hz
  rwa [Finset.sum_range_sub, hN N le_rfl] at hs

private theorem dilation_cutoff [FiniteDimensional ℝ X] (B : X ≃L[ℝ] X)
    (hB : ‖B.toContinuousLinearMap‖ < 1) :
    ∃ β : TestFunction ⟨({0}ᶜ : Set X), isOpen_compl_singleton⟩ ℂ ⊤,
      ∀ x : X, x ≠ 0 → HasSum (fun n : ℤ ↦ β ((B ^ n) x)) 1 := by
  let χ : ContDiffBump (0 : X) := ⟨1, 2, one_pos, one_lt_two⟩
  let a (x : X) : ℂ := χ x
  let β₀ (x : X) : ℂ := a (B x) - a x
  have ha : ContDiff ℝ (∞ : ℕ∞ω) a := Complex.ofRealCLM.contDiff.comp χ.contDiff
  have hsa : HasCompactSupport a := χ.hasCompactSupport.comp_left Complex.ofReal_zero
  have hβ : ContDiff ℝ (∞ : ℕ∞ω) β₀ := (ha.comp B.contDiff).sub ha
  have hsβ : HasCompactSupport β₀ := (hsa.comp_homeomorph B.toHomeomorph).sub hsa
  have hB₀ : Tendsto B (𝓝 0) (𝓝 0) := by simpa only [map_zero] using (B.continuous.continuousAt (x := (0 : X))).tendsto
  have hβ₀ : β₀ =ᶠ[𝓝 0] 0 := by
    filter_upwards [χ.eventuallyEq_one, hB₀.eventually χ.eventuallyEq_one] with x hx hBx
    change χ x = 1 at hx
    change χ (B x) = 1 at hBx
    simp [β₀, a, hx, hBx]
  have hdom : tsupport β₀ ⊆ ({0}ᶜ : Set X) := by
    intro x hx hx₀
    exact (notMem_tsupport_iff_eventuallyEq.mpr hβ₀) ((Set.mem_singleton_iff.mp hx₀) ▸ hx)
  let β : TestFunction ⟨({0}ᶜ : Set X), isOpen_compl_singleton⟩ ℂ ⊤ :=
    ⟨β₀, hβ, hsβ, hdom⟩
  refine ⟨β, fun x hx ↦ ?_⟩
  let u (n : ℕ) : ℂ := a ((B ^ n) x)
  let v (n : ℕ) : ℂ := a ((B.symm ^ n) x)
  let r := ‖B.toContinuousLinearMap‖
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg B.toContinuousLinearMap) hB
  have hu : ∀ᶠ n in atTop, u n = 1 := by
    have ht' := ht.mul_const ‖x‖
    rw [zero_mul] at ht'
    filter_upwards [ht'.eventually_lt_const one_pos] with n hn
    have hball : (B ^ n) x ∈ Metric.closedBall (0 : X) χ.rIn := by
      rw [mem_closedBall_zero_iff]
      exact (dilation_pow_forward_le B (r := r) le_rfl n x).trans hn.le
    change (χ ((B ^ n) x) : ℂ) = 1
    simp only [χ.one_of_mem_closedBall hball, Complex.ofReal_one]
  have hv : ∀ᶠ n in atTop, v n = 0 := by
    have ht' := ht.mul_const (2 : ℝ)
    rw [zero_mul] at ht'
    filter_upwards [ht'.eventually_lt_const (norm_pos_iff.mpr hx)] with n hn
    have hfar : χ.rOut ≤ dist ((B.symm ^ n) x) 0 := by
      rw [dist_zero_right]
      by_contra! h
      exact (not_le_of_gt hn) ((dilation_pow_backward_ge B (r := r) le_rfl n x).trans
        (mul_le_mul_of_nonneg_left h.le (pow_nonneg (norm_nonneg _) n)))
    change (χ ((B.symm ^ n) x) : ℂ) = 0
    simp only [χ.zero_of_le_dist hfar, Complex.ofReal_zero]
  have htPos := hasSum_sub_succ_of_eventually_constant u 1 hu
  have htNeg := (hasSum_sub_succ_of_eventually_constant v 0 hv).neg
  have hz : (1 - u 0) + -(0 - v 0) = 1 := by simp [u, v]
  have hbPos (n : ℕ) : β ((B ^ (n : ℤ)) x) = u (n+1) - u n := by
    change a (B ((B ^ (n : ℤ)) x)) - a ((B ^ (n : ℤ)) x) = _
    simp only [u, zpow_natCast, pow_succ' B]
    rfl
  have hbNeg (n : ℕ) : β ((B ^ (Int.negSucc n)) x) = -(v (n+1) - v n) := by
    have he : Int.negSucc n = -((n+1 : ℕ) : ℤ) := by omega
    change a (B ((B ^ Int.negSucc n) x)) - a ((B ^ Int.negSucc n) x) = _
    rw [he, zpow_neg, zpow_natCast, ← inv_pow]
    have hpow : B * (B⁻¹) ^ (n+1) = (B⁻¹)^n := by
      rw [pow_succ', ← mul_assoc, mul_inv_cancel, one_mul]
    change a ((B * (B⁻¹) ^ (n+1)) x) - a (((B⁻¹) ^ (n+1)) x) = _
    rw [hpow, neg_sub]
    rfl
  refine hz ▸ (htPos.int_rec htNeg).congr_fun fun n ↦ ?_
  cases n with
  | ofNat n => exact hbPos n
  | negSucc n => exact hbNeg n

private def dilationForward (B : X ≃L[ℝ] X) (z : ℂ) (f : SchwartzMap X ℂ) (n : ℕ) (x : X) : ℂ :=
  z ^ n * f ((B ^ n) x)

private noncomputable def dilationBackward (B : X ≃L[ℝ] X) (z : ℂ) (f : SchwartzMap X ℂ) (n : ℕ) (x : X) : ℂ :=
  (z⁻¹) ^ (n+1) * f ((B.symm ^ (n+1)) x)

private theorem dilation_forward_uniform (B : X ≃L[ℝ] X) (z : ℂ)
    (hB : ‖B.toContinuousLinearMap‖ ≤ 1) (hz : ‖z‖ < 1)
    (f : SchwartzMap X ℂ) (k : ℕ) (K : Set X) :
    HasSumUniformlyOn (fun n : ℕ ↦ iteratedFDeriv ℝ k (dilationForward B z f n))
      (fun x ↦ ∑' n : ℕ, iteratedFDeriv ℝ k (dilationForward B z f n) x) K :=
  HasSumUniformlyOn.of_norm_le_summable
    ((summable_geometric_of_lt_one (norm_nonneg z) hz).mul_right (SchwartzMap.seminorm ℂ 0 k f))
    (fun n x _ ↦ dilation_forward_bound B z hB f k n x)

private theorem dilation_backward_uniform (B : X ≃L[ℝ] X) (z : ℂ)
    (hB : ‖B.toContinuousLinearMap‖ < 1)
    (f : SchwartzMap X ℂ) (k : ℕ) (K : Set X) (hK : IsCompact K) (hK₀ : K ⊆ {0}ᶜ) :
    HasSumUniformlyOn (fun n : ℕ ↦ iteratedFDeriv ℝ k (dilationBackward B z f n))
      (fun x ↦ ∑' n : ℕ, iteratedFDeriv ℝ k (dilationBackward B z f n) x) K := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact hasSumUniformlyOn_iff_tendstoUniformlyOn.mpr tendstoUniformlyOn_empty
  obtain ⟨x₀, hx₀, hxmin⟩ := hK.exists_isMinOn hKne continuous_norm.continuousOn
  let δ := ‖x₀‖
  have hδ : 0 < δ := norm_pos_iff.mpr (hK₀ hx₀)
  let r := ‖B.toContinuousLinearMap‖
  obtain ⟨m, -, hm⟩ := dilation_exists_weight B z (r := r) (norm_nonneg _) hB k 0
  let c := ‖z‖⁻¹ * (‖B.symm.toContinuousLinearMap‖ ^ k * r ^ m)
  let dm := SchwartzMap.seminorm ℂ m k f
  have hs : Summable (fun n : ℕ ↦ c ^ n) := summable_geometric_of_lt_one (by
    dsimp only [c, r]; positivity) hm
  apply HasSumUniformlyOn.of_norm_le_summable (((summable_nat_add_iff 1).mpr hs).mul_right dm
    |>.div_const (δ ^ m))
  intro n x hx
  apply (le_div_iff₀ (pow_pos hδ _)).mpr
  rw [mul_comm]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hδ.le (hxmin hx) _) (norm_nonneg _)).trans ?_
  exact dilation_backward_bound B z (r := r) le_rfl f m k (n+1) x

private theorem dilation_forward_smooth (B : X ≃L[ℝ] X) (z : ℂ)
    (hB : ‖B.toContinuousLinearMap‖ ≤ 1) (hz : ‖z‖ < 1)
    (f : SchwartzMap X ℂ) :
    ContDiff ℝ (∞ : ℕ∞ω) (fun x ↦ ∑' n, dilationForward B z f n x) ∧
      ∀ k x, iteratedFDeriv ℝ k (fun x ↦ ∑' n, dilationForward B z f n x) x =
        ∑' n, iteratedFDeriv ℝ k (dilationForward B z f n) x := by
  have hu : ∀ x, Summable (fun n : ℕ ↦ dilationForward B z f n x) := fun x ↦
    (summable_geometric_of_lt_one (norm_nonneg z) hz).mul_right (SchwartzMap.seminorm ℂ 0 0 f)
      |>.of_norm_bounded (fun n ↦ by
        simpa only [dilationForward, norm_iteratedFDeriv_zero] using dilation_forward_bound B z hB f 0 n x)
  have hs := smooth_tsum_of_locally_uniform_iteratedFDeriv (dilationForward B z f)
    (fun n ↦ ((f.smooth _).comp (B ^ n).contDiff).const_smul (z ^ n)) isOpen_univ
    (fun x _ ↦ hu x) (fun k ↦ (dilation_forward_uniform B z hB hz f k univ).hasSumLocallyUniformlyOn)
  exact ⟨contDiffOn_univ.mp hs.1, fun k x ↦ hs.2 k (mem_univ x)⟩

private theorem dilation_backward_smooth [LocallyCompactSpace X] (B : X ≃L[ℝ] X) (z : ℂ)
    (hB : ‖B.toContinuousLinearMap‖ < 1) (f : SchwartzMap X ℂ) :
    ContDiffOn ℝ (∞ : ℕ∞ω) (fun x ↦ ∑' n, dilationBackward B z f n x) ({0}ᶜ : Set X) ∧
      ∀ k, EqOn (iteratedFDeriv ℝ k (fun x ↦ ∑' n, dilationBackward B z f n x))
        (fun x ↦ ∑' n, iteratedFDeriv ℝ k (dilationBackward B z f n) x) {0}ᶜ := by
  have hs (k : ℕ) := hasSumLocallyUniformlyOn_of_forall_compact (s := ({0}ᶜ : Set X))
    isOpen_compl_singleton fun K hK hK₀ ↦ dilation_backward_uniform B z hB f k K hK₀ hK
  apply smooth_tsum_of_locally_uniform_iteratedFDeriv (dilationBackward B z f)
    (fun n ↦ ((f.smooth _).comp (B.symm ^ (n+1)).contDiff).const_smul ((z⁻¹) ^ (n+1)))
    isOpen_compl_singleton _ hs
  intro x hx
  have hn := ((hs 0).hasSum hx).summable
  let C := (continuousMultilinearCurryFin0 ℝ X ℂ).toContinuousLinearEquiv.toContinuousLinearMap
  exact (hn.map C C.continuous).congr (fun n ↦ by simp [C])

private theorem dilation_hasSum_parts (B : X ≃L[ℝ] X) (z : ℂ) (f : SchwartzMap X ℂ)
    {x : X} {a b : ℂ}
    (ha : HasSum (fun n ↦ dilationForward B z f n x) a)
    (hb : HasSum (fun n ↦ dilationBackward B z f n x) b) :
    HasSum (fun n : ℤ ↦ z ^ n * f ((B ^ n) x)) (a + b) := by
  refine (ha.int_rec hb).congr_fun fun n ↦ ?_
  cases n with
  | ofNat n =>
    change dilationForward B z f n x = z ^ (n : ℤ) * f ((B ^ (n : ℤ)) x)
    simp only [dilationForward, zpow_natCast]
  | negSucc n =>
    change z ^ Int.negSucc n * f ((B ^ Int.negSucc n) x) = dilationBackward B z f n x
    have he : Int.negSucc n = -((n+1 : ℕ) : ℤ) := by omega
    rw [he, zpow_neg, zpow_natCast, ← inv_pow, zpow_neg, zpow_natCast, ← inv_pow]
    rfl

private theorem dilation_forward_summable (B : X ≃L[ℝ] X) (z : ℂ)
    (hB : ‖B.toContinuousLinearMap‖ ≤ 1) (hz : ‖z‖ < 1)
    (f : SchwartzMap X ℂ) (x : X) : Summable (fun n ↦ dilationForward B z f n x) :=
  ((summable_geometric_of_lt_one (norm_nonneg z) hz).mul_right (SchwartzMap.seminorm ℂ 0 0 f))
    |>.of_norm_bounded (fun n ↦ by
      simpa only [dilationForward, norm_iteratedFDeriv_zero] using dilation_forward_bound B z hB f 0 n x)

private theorem dilation_backward_summable (B : X ≃L[ℝ] X) (z : ℂ)
    (hB : ‖B.toContinuousLinearMap‖ < 1) (f : SchwartzMap X ℂ) {x : X} (hx : x ≠ 0) :
    Summable (fun n ↦ dilationBackward B z f n x) := by
  have hn := ((dilation_backward_uniform B z hB f 0 {x} isCompact_singleton
    (Set.singleton_subset_iff.mpr hx)).hasSum (mem_singleton x)).summable
  let C := (continuousMultilinearCurryFin0 ℝ X ℂ).toContinuousLinearEquiv.toContinuousLinearMap
  exact (hn.map C C.continuous).congr (fun n ↦ by simp [C])

private theorem dilation_tsum_shift (B : X ≃L[ℝ] X) (z : ℂ)
    (f : X → ℂ) (x : X) {a : ℂ}
    (h : HasSum (fun n : ℤ ↦ z ^ n * f ((B ^ n) x)) a) (hz : z ≠ 0) :
    HasSum (fun n : ℤ ↦ z ^ n * f ((B ^ n) (B x))) (z⁻¹ * a) := by
  have ht := ((Equiv.addRight (1 : ℤ)).hasSum_iff.mpr h).mul_left z⁻¹
  refine ht.congr_fun fun n ↦ ?_
  symm
  change z⁻¹ * (z ^ (n + 1) * f ((B ^ (n + 1)) x)) = _
  rw [zpow_add₀ hz, zpow_one, zpow_add, zpow_one]
  change z⁻¹ * (z ^ n * z * f ((B ^ n) (B x))) = _
  rw [← mul_assoc, mul_left_comm, inv_mul_cancel₀ hz, mul_one]

private theorem dilation_forward_primitive [LocallyCompactSpace X]
    (B : X ≃L[ℝ] X) (z : ℂ) (hB : ‖B.toContinuousLinearMap‖ < 1) (hz : ‖z‖ < 1)
    (f : SchwartzMap X ℂ)
    (hf : ∀ x : X, x ≠ 0 → HasSum (fun n : ℤ ↦ z ^ n * f ((B ^ n) x)) 0) :
    ∃ g : SchwartzMap X ℂ, ∀ x, g x - z * g (B x) = f x := by
  let g (x : X) := ∑' n, dilationForward B z f n x
  let v (x : X) := ∑' n, dilationBackward B z f n x
  have hg := dilation_forward_smooth B z hB.le hz f
  have hv := dilation_backward_smooth B z hB f
  have hgv : EqOn g (-v) ({0}ᶜ : Set X) := by
    intro x hx
    exact eq_neg_of_add_eq_zero_left
      ((dilation_hasSum_parts B z f (dilation_forward_summable B z hB.le hz f x).hasSum
        (dilation_backward_summable B z hB f hx).hasSum).unique (hf x hx))
  have hdecay (N k : ℕ) : ∃ C : ℝ, ∀ x, ‖x‖ ^ N * ‖iteratedFDeriv ℝ k g x‖ ≤ C := by
    let r := ‖B.toContinuousLinearMap‖
    obtain ⟨m, hmN, hm⟩ := dilation_exists_weight B z (r := r) (norm_nonneg _) hB k N
    let c := ‖z‖⁻¹ * (‖B.symm.toContinuousLinearMap‖ ^ k * r ^ m)
    have hc : Summable (fun n : ℕ ↦ c ^ n) := summable_geometric_of_lt_one
      (by dsimp only [c, r]; positivity) hm
    let Ppos := (∑' n : ℕ, ‖z‖ ^ n) * SchwartzMap.seminorm ℂ 0 k f
    let Pneg := (∑' n : ℕ, c ^ (n+1)) * SchwartzMap.seminorm ℂ m k f
    refine ⟨max Ppos Pneg, fun x ↦ ?_⟩
    by_cases hx : ‖x‖ ≤ 1
    · refine le_trans ?_ (le_max_left _ _)
      rw [hg.2]
      have hbound := tsum_of_norm_bounded
        (((summable_geometric_of_lt_one (norm_nonneg z) hz).hasSum).mul_right
          (SchwartzMap.seminorm ℂ 0 k f))
        (fun n ↦ dilation_forward_bound B z hB.le f k n x)
      exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hx)).trans hbound
    · have hx' : x ∈ ({0}ᶜ : Set X) := fun h ↦ hx (by simp [Set.mem_singleton_iff.mp h])
      have he : g =ᶠ[𝓝 x] -v := (isOpen_compl_singleton.eventually_mem hx').mono hgv
      have hder : iteratedFDeriv ℝ k g x = iteratedFDeriv ℝ k (-v) x :=
        (he.iteratedFDeriv ℝ k).eq_of_nhds
      rw [hder, iteratedFDeriv_neg_apply, norm_neg, hv.2 k hx']
      refine le_trans ?_ (le_max_right _ _)
      refine (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (le_of_not_ge hx) hmN)
        (norm_nonneg _)).trans ?_
      have hs := tsum_of_norm_bounded
        (f := fun n : ℕ ↦ (‖x‖ ^ m) • iteratedFDeriv ℝ k (dilationBackward B z f n) x)
        ((((summable_nat_add_iff 1).mpr hc).hasSum).mul_right (SchwartzMap.seminorm ℂ m k f))
        (fun n ↦ by
          rw [norm_smul, Real.norm_of_nonneg (pow_nonneg (norm_nonneg x) m)]
          exact dilation_backward_bound B z (r := r) le_rfl f m k (n+1) x)
      rwa [tsum_const_smul'', norm_smul, Real.norm_of_nonneg (pow_nonneg (norm_nonneg x) m)] at hs
  refine ⟨⟨g, hg.1, hdecay⟩, fun x ↦ ?_⟩
  change g x - z * g (B x) = f x
  have htail (n : ℕ) : dilationForward B z f (n+1) x = z * dilationForward B z f n (B x) := by
    dsimp only [dilationForward]
    rw [pow_succ z, pow_succ B]
    change z ^ n * z * f ((B ^ n) (B x)) = _
    ring
  conv_lhs =>
    congr
    · change ∑' n, dilationForward B z f n x
      rw [(dilation_forward_summable B z hB.le hz f x).tsum_eq_zero_add, tsum_congr htail,
        tsum_mul_left]
  simp [g, dilationForward]
  rfl

section Euclidean

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "Ω" => ({0}ᶜ : Set V)
local notation "ZE(" u ")" => Function.extend ((↑) : Ω → V) (fun x : Ω ↦ u x) (0 : V → ℂ)
local notation "DX(" B ", " x ")" =>
  (⟨B (x : V), (map_ne_zero_iff B (B).injective).2 (x).property⟩ : Ω)

private theorem dilation_eqOn_deriv {f g : V → ℂ} (h : EqOn f g Ω) (k : ℕ) :
    EqOn (iteratedFDeriv ℝ k f) (iteratedFDeriv ℝ k g) Ω := by
  intro x hx
  have he : f =ᶠ[𝓝 x] g := (isOpen_compl_singleton.eventually_mem hx).mono h
  exact (he.iteratedFDeriv ℝ k).eq_of_nhds

private theorem dilation_smoothOrbit (B : V ≃L[ℝ] V) (z : ℂ)
    (hB : ‖B.toContinuousLinearMap‖ < 1) (hz : ‖z‖ < 1) (f : SchwartzMap V ℂ) :
    ContDiffOn ℝ (∞ : ℕ∞ω) (fun x ↦ ∑' n : ℤ, z ^ n * f ((B ^ n) x)) Ω ∧
      ∀ k, EqOn (iteratedFDeriv ℝ k (fun x ↦ ∑' n : ℤ, z ^ n * f ((B ^ n) x)))
        (fun x ↦ ∑' n : ℤ, iteratedFDeriv ℝ k (fun y ↦ z ^ n * f ((B ^ n) y)) x) Ω := by
  apply smooth_tsum_of_locally_uniform_iteratedFDeriv
    (fun n x ↦ z ^ n * f ((B ^ n : V ≃L[ℝ] V) x))
    (fun n ↦ ((f.smooth _).comp (B ^ n : V ≃L[ℝ] V).contDiff).const_smul (z ^ n))
    isOpen_compl_singleton
  · intro x hx
    exact (dilation_hasSum_parts B z f (dilation_forward_summable B z hB.le hz f x).hasSum
      (dilation_backward_summable B z hB f hx).hasSum).summable
  · intro k
    exact hasSumLocallyUniformlyOn_of_forall_compact isOpen_compl_singleton
      fun K hK hKc ↦ dilation_orbit_hasSumUniformlyOn B z hB hz f k K hKc hK

private theorem dilation_periodization (B : V ≃L[ℝ] V) (z : ℂ)
    (hB : ‖B.toContinuousLinearMap‖ < 1) (hz : ‖z‖ < 1) (hz₀ : z ≠ 0) :
    ∃ P : SchwartzMap V ℂ →L[ℂ] DilationEquivariantSmooth B z,
      ∀ (f : SchwartzMap V ℂ) (x : Ω), HasSum (fun n : ℤ ↦ z ^ n * f ((B ^ n) x.val)) (P f x) := by
  let T (f : SchwartzMap V ℂ) (x : V) := ∑' n : ℤ, z ^ n * f ((B ^ n) x)
  have hT (f : SchwartzMap V ℂ) (x : Ω) :
      HasSum (fun n : ℤ ↦ z ^ n * f ((B ^ n) x.val)) (T f x.val) :=
    (dilation_hasSum_parts B z f (dilation_forward_summable B z hB.le hz f x.val).hasSum
      (dilation_backward_summable B z hB f x.property).hasSum).summable.hasSum
  have hP (f : SchwartzMap V ℂ) : ∃ v : DilationEquivariantSmooth B z, (fun x : Ω ↦ v x) = fun x ↦ T f x.val := by
    apply (DilationEquivariantSmooth.exists_coe_eq_iff _).mpr
    refine ⟨(dilation_smoothOrbit B z hB hz f).1.congr (fun x hx ↦
      DilationEquivariantSmooth.extendAtZero_apply (fun x : Ω ↦ T f x.val) ⟨x, hx⟩), fun x ↦ ?_⟩
    exact (hT f (DX(B, x))).unique (dilation_tsum_shift B z f x.val (hT f x) hz₀)
  choose P hP using hP
  have hPe (f : SchwartzMap V ℂ) (x : Ω) := congrFun (hP f) x
  have hsum (f : SchwartzMap V ℂ) (x : Ω) :
      HasSum (fun n : ℤ ↦ z ^ n * f ((B ^ n) x.val)) (P f x) := hPe f x ▸ hT f x
  have hext : ∀ {u v : DilationEquivariantSmooth B z}, (∀ x : Ω, u x = v x) → u = v :=
    fun h ↦ Subtype.val_injective (funext h)
  let L : SchwartzMap V ℂ →ₗ[ℂ] DilationEquivariantSmooth B z := {
    toFun := P
    map_add' := fun f g ↦ hext fun x ↦ (hsum (f+g) x).unique
      (((hsum f x).add (hsum g x)).congr_fun fun n ↦ by simp [mul_add])
    map_smul' := fun c f ↦ hext fun x ↦ (hsum (c • f) x).unique
      (((hsum f x).mul_left c).congr_fun fun n ↦ by simp [mul_left_comm])
  }
  refine ⟨⟨L, ?_⟩, hsum⟩
  change Continuous P
  rw [continuous_iff_continuousAt]
  intro f
  apply (DilationEquivariantSmooth.tendsto_iff _ _ _).mpr
  intro k K hK hKc
  obtain ⟨m, a, b, ha, hb, hmajor⟩ := dilation_orbit_majorant B z hB hz k K hK hKc
  have hd (g : SchwartzMap V ℂ) : EqOn (ZE(P g)) (T g) Ω :=
    fun x hx ↦ (DilationEquivariantSmooth.extendAtZero_apply (fun x ↦ P g x) ⟨x, hx⟩).trans (hPe g ⟨x, hx⟩)
  have hs (g : SchwartzMap V ℂ) :
      ∀ x ∈ Ω, iteratedFDeriv ℝ k (ZE(P g)) x =
        ∑' n : ℤ, iteratedFDeriv ℝ k (fun y ↦ z ^ n * g ((B ^ n) y)) x :=
    fun x hx ↦ (dilation_eqOn_deriv (hd g) k hx).trans ((dilation_smoothOrbit B z hB hz g).2 k hx)
  have hsub (g : SchwartzMap V ℂ) : EqOn (ZE(P g) - ZE(P f)) (ZE(P (g-f))) Ω := by
    intro x hx
    let y : Ω := ⟨x, hx⟩
    change ZE(P g) y.val - ZE(P f) y.val = ZE(P (g-f)) y.val
    rw [DilationEquivariantSmooth.extendAtZero_apply, DilationEquivariantSmooth.extendAtZero_apply, DilationEquivariantSmooth.extendAtZero_apply]
    exact congrFun (congrArg Subtype.val (L.map_sub g f)).symm y
  have hbd (g : SchwartzMap V ℂ) (x : V) (hx : x ∈ K) :
      dist (iteratedFDeriv ℝ k (ZE(P g)) x) (iteratedFDeriv ℝ k (ZE(P f)) x) ≤
        (∑' n, a n) * SchwartzMap.seminorm ℂ 0 k (g-f) +
          (∑' n, b n) * SchwartzMap.seminorm ℂ m k (g-f) := by
    have hcd (v : SchwartzMap V ℂ) : ContDiffAt ℝ (↑(k : ℕ∞)) (ZE(P v)) x :=
      ((DilationEquivariantSmooth.exists_coe_eq_iff _).mp ⟨P v, rfl⟩).1.contDiffAt
        (isOpen_compl_singleton.mem_nhds (hKc hx)) |>.of_le (by simp)
    rw [dist_eq_norm, ← iteratedFDeriv_sub_apply (hcd g) (hcd f),
      dilation_eqOn_deriv (hsub g) k (hKc hx), hs (g-f) x (hKc hx)]
    exact tsum_of_norm_bounded ((ha.hasSum.mul_right _).add (hb.hasSum.mul_right _))
      (fun n ↦ hmajor (g-f) n x hx)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hc (j : ℕ) : Continuous (SchwartzMap.seminorm ℂ j k : SchwartzMap V ℂ → ℝ) :=
    (schwartz_withSeminorms ℂ V ℂ).continuous_seminorm (j, k)
  have ht (j : ℕ) : Tendsto (fun g : SchwartzMap V ℂ ↦ SchwartzMap.seminorm ℂ j k (g-f)) (𝓝 f) (𝓝 0) := by
    have ht₀ : Continuous (fun g : SchwartzMap V ℂ ↦ SchwartzMap.seminorm ℂ j k (g-f)) :=
      (hc j).comp (continuous_id.sub (continuous_const (y := f)))
    simpa only [sub_self, map_zero] using ht₀.continuousAt (x := f) |>.tendsto
  have h := ((ht 0).const_mul (∑' n, a n)).add ((ht m).const_mul (∑' n, b n))
  rw [mul_zero, mul_zero, add_zero] at h
  filter_upwards [h.eventually_lt_const hε] with g hg x hx
  rw [dist_comm]
  exact (hbd g x hx).trans_lt hg

private theorem dilation_lift (B : V ≃L[ℝ] V) (z : ℂ)
    (β : TestFunction ⟨Ω, isOpen_compl_singleton⟩ ℂ ⊤) :
    ∃ lift : DilationEquivariantSmooth B z →L[ℂ] SchwartzMap V ℂ,
      ∀ u (x : Ω), lift u x.val = β x.val * u x := by
  let K := tsupport (β : V → ℂ)
  have hK : IsCompact K := β.hasCompactSupport
  have hKc : K ⊆ Ω := β.tsupport_subset
  have hu (u : DilationEquivariantSmooth B z) : ContDiffOn ℝ (∞ : ℕ∞ω) (ZE(u)) Ω :=
    ((DilationEquivariantSmooth.exists_coe_eq_iff _).mp ⟨u, rfl⟩).1
  let j (u : DilationEquivariantSmooth B z) (x : V) := β x * ZE(u) x
  have hj (u : DilationEquivariantSmooth B z) : tsupport (j u) ⊆ K :=
    closure_mono (support_mul_subset_left _ _)
  have hjc (u : DilationEquivariantSmooth B z) : HasCompactSupport (j u) :=
    hK.of_isClosed_subset isClosed_closure (hj u)
  have hjd (u : DilationEquivariantSmooth B z) : ContDiff ℝ (∞ : ℕ∞ω) (j u) := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ Ω
    · exact (β.contDiff.contDiffAt.mul ((hu u).contDiffAt (isOpen_compl_singleton.mem_nhds hx)))
    · have hc : j u =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp (fun h ↦ hx (hKc (hj u h)))
      exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq hc
  let lift (u : DilationEquivariantSmooth B z) : SchwartzMap V ℂ := (hjc u).toSchwartzMap (hjd u)
  have hJ (u : DilationEquivariantSmooth B z) (x : Ω) : lift u x.val = β x.val * u x := by
    change β x.val * ZE(u) x.val = _
    rw [DilationEquivariantSmooth.extendAtZero_apply]
  have hzero (u : DilationEquivariantSmooth B z) {x : V} (hx : x ∉ K) : lift u x = 0 :=
    notMem_support.mp fun h ↦ hx (hj u (subset_tsupport _ h))
  let L : DilationEquivariantSmooth B z →ₗ[ℂ] SchwartzMap V ℂ := {
    toFun := lift
    map_add' := fun u v ↦ SchwartzMap.ext fun x ↦ by
      by_cases hx : x ∈ K
      · let y : Ω := ⟨x, hKc hx⟩
        change lift (u+v) y.val = lift u y.val + lift v y.val
        rw [hJ, hJ, hJ]
        change β x * (u y + v y) = _
        exact mul_add _ _ _
      · simpa only [add_apply, hzero _ hx] using (add_zero (0 : ℂ)).symm
    map_smul' := fun c u ↦ SchwartzMap.ext fun x ↦ by
      by_cases hx : x ∈ K
      · let y : Ω := ⟨x, hKc hx⟩
        change lift (c • u) y.val = c * lift u y.val
        rw [hJ, hJ]
        change β x * (c * u y) = _
        exact mul_left_comm _ _ _
      · simp only [smul_apply, hzero _ hx, smul_zero]
  }
  refine ⟨⟨L, ?_⟩, hJ⟩
  change Continuous lift
  rw [continuous_iff_continuousAt]
  intro u
  apply ((schwartz_withSeminorms ℂ V ℂ).tendsto_nhds lift (lift u)).mpr
  rintro ⟨N, k⟩ ε hε
  have hlim := (DilationEquivariantSmooth.tendsto_iff (𝓝 u) id u).mp tendsto_id
  have hlim' (i : ℕ) := (Metric.tendstoUniformlyOn_iff.mp (hlim i K hK hKc))
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (continuous_norm.pow N).continuousOn
  let βS := β.hasCompactSupport.toSchwartzMap β.contDiff
  let C : ℝ := ∑ i ∈ Finset.range (k+1), (k.choose i : ℝ) * SchwartzMap.seminorm ℂ 0 i βS
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ by positivity
  let C₀ : ℝ := 1 + |M| * C
  have hD : 0 < C₀ := by dsimp only [C₀]; positivity
  let δ := ε / (2 * C₀)
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hlocal : ∀ᶠ v in 𝓝 u, ∀ i ∈ Finset.range (k+1), ∀ x ∈ K,
      dist (iteratedFDeriv ℝ (k-i) (ZE(v)) x) (iteratedFDeriv ℝ (k-i) (ZE(u)) x) < δ :=
    (Finset.eventually_all _).mpr fun i _ ↦ (hlim' (k-i) δ hδ).mono
      fun v hv x hx ↦ by
        have h := hv x hx
        rw [dist_comm] at h
        exact h
  filter_upwards [hlocal] with v hv
  change SchwartzMap.seminorm ℂ N k (lift v - lift u) < ε
  refine lt_of_le_of_lt (SchwartzMap.seminorm_le_bound ℂ N k _ (M := |M| * (C * δ))
    (by positivity) fun x ↦ ?_) ?_
  · by_cases hx : x ∈ K
    · have hΩ := hKc hx
      have hdiff : ContDiffOn ℝ (∞ : ℕ∞ω) (ZE(v) - ZE(u)) Ω := (hu v).sub (hu u)
      have he : (⇑(lift v - lift u)) = fun x ↦ β x * (ZE(v) x - ZE(u) x) :=
        funext fun x ↦ (mul_sub _ _ _).symm
      rw [he, ← iteratedFDerivWithin_of_isOpen k isOpen_compl_singleton hΩ]
      have hb := norm_iteratedFDerivWithin_mul_le β.contDiff.contDiffOn hdiff
        isOpen_compl_singleton.uniqueDiffOn hΩ (n := k) (by simp)
      have hsum : (∑ i ∈ Finset.range (k+1), (k.choose i : ℝ) *
          ‖iteratedFDerivWithin ℝ i β Ω x‖ *
          ‖iteratedFDerivWithin ℝ (k-i) (ZE(v)-ZE(u)) Ω x‖) ≤ C * δ := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun i hi ↦ ?_
        rw [iteratedFDerivWithin_of_isOpen i isOpen_compl_singleton hΩ,
          iteratedFDerivWithin_of_isOpen (k-i) isOpen_compl_singleton hΩ]
        have hdw (w : DilationEquivariantSmooth B z) : ContDiffAt ℝ (↑((k-i : ℕ) : ℕ∞)) (ZE(w)) x :=
          ((hu w).contDiffAt (isOpen_compl_singleton.mem_nhds hΩ)).of_le
            (WithTop.coe_le_coe.mpr le_top)
        rw [iteratedFDeriv_sub_apply (hdw v) (hdw u), ← dist_eq_norm]
        exact mul_le_mul (mul_le_mul_of_nonneg_left
          (SchwartzMap.norm_iteratedFDeriv_le_seminorm ℂ βS i x) (by positivity)) (hv i hi x hx).le
          dist_nonneg (by positivity)
      have hxM : ‖x‖ ^ N ≤ |M| := (le_abs_self _).trans ((hM x hx).trans (le_abs_self _))
      exact mul_le_mul hxM (hb.trans hsum) (norm_nonneg _) (abs_nonneg _)
    · have he : (⇑(lift v - lift u)) =ᶠ[𝓝 x] (0 : V → ℂ) := by
        filter_upwards [isClosed_closure.isOpen_compl.eventually_mem hx] with y hy
        simp only [sub_apply, hzero _ hy, sub_self, Pi.zero_apply]
      rw [(he.iteratedFDeriv ℝ k).eq_of_nhds, iteratedFDeriv_zero, Pi.zero_apply, norm_zero, mul_zero]
      positivity
  · have hd : |M| * C ≤ C₀ := by dsimp only [C₀]; linarith
    calc
      |M| * (C * δ) = (|M| * C) * δ := by ring
      _ ≤ C₀ * δ := mul_le_mul_of_nonneg_right hd hδ.le
      _ < ε := by
        dsimp only [δ]
        have he : C₀ * (ε / (2 * C₀)) = ε / 2 := by field_simp
        rw [he]
        linarith

private theorem dilation_equivariant_zpow (B : V ≃L[ℝ] V) (z : ℂ) (hz : z ≠ 0)
    (u : DilationEquivariantSmooth B z) (x : Ω) (n : ℤ) :
    z ^ n * u (DX((B ^ n), x)) = u x := by
  have hu := ((DilationEquivariantSmooth.exists_coe_eq_iff _).mp ⟨u, rfl⟩).2
  induction n using Int.induction_on with
  | zero =>
    have he : DX((B ^ (0 : ℤ)), x) = x := Subtype.ext (by rw [zpow_zero]; rfl)
    rw [he, zpow_zero, one_mul]
  | succ n ih =>
    have he : DX((B ^ ((n : ℤ)+1)), x) = DX(B, DX((B ^ (n : ℤ)), x)) := by
      apply Subtype.ext
      change (B ^ ((n : ℤ)+1)) x.val = B ((B ^ (n : ℤ)) x.val)
      rw [add_comm, zpow_add, zpow_one]
      rfl
    rw [he, hu, zpow_add₀ hz, zpow_one, mul_assoc, ← mul_assoc z, mul_inv_cancel₀ hz, one_mul, ih]
  | pred n ih =>
    have he : DX(B, DX((B ^ (-(n : ℤ)-1)), x)) = DX((B ^ (-(n : ℤ))), x) := by
      apply Subtype.ext
      change (B * B ^ (-(n : ℤ)-1)) x.val = (B ^ (-(n : ℤ))) x.val
      have hpow : B * B ^ (-(n : ℤ)-1) = B ^ (-(n : ℤ)) := by
        rw [((Commute.refl B).zpow_right (-(n : ℤ)-1)).eq, ← zpow_add_one,
          show (-(n : ℤ)-1)+1 = -(n : ℤ) by omega]
      rw [hpow]
    have h := hu (DX((B ^ (-(n : ℤ)-1)), x))
    rw [he] at h
    rw [zpow_sub_one₀ hz, mul_assoc, ← h, ih]

local notation "SD(" B ", " z ")" =>
  z • SchwartzMap.compCLMOfContinuousLinearEquiv (F := ℂ) ℂ B

private theorem dilation_periodization_kernel (B : V ≃L[ℝ] V) (z : ℂ)
    (hB : ‖B.toContinuousLinearMap‖ < 1) (hz : ‖z‖ < 1) (hz₀ : z ≠ 0)
    (P : SchwartzMap V ℂ →L[ℂ] DilationEquivariantSmooth B z)
    (hP : ∀ (f : SchwartzMap V ℂ) (x : Ω),
      HasSum (fun n : ℤ ↦ z ^ n * f ((B ^ n) x.val)) (P f x)) :
    P.ker = (LinearMap.id - (SD(B, z)).toLinearMap).range := by
  ext f
  constructor
  · intro hf
    have hf' : P f = 0 := LinearMap.mem_ker.mp hf
    obtain ⟨g, hg⟩ := dilation_forward_primitive B z hB hz f (fun x hx ↦ by rw [← show P f ⟨x,hx⟩ = 0 from hf' ▸ rfl]; exact hP f ⟨x,hx⟩)
    exact ⟨g, SchwartzMap.ext hg⟩
  · rintro ⟨g, rfl⟩
    apply LinearMap.mem_ker.mpr
    apply Subtype.val_injective
    funext x
    have ht := (dilation_tsum_shift B z g x.val (hP g x) hz₀).mul_left z
    have h := (hP g x).sub ht
    have hzero : P g x - z * (z⁻¹ * P g x) = 0 := by rw [← mul_assoc, mul_inv_cancel₀ hz₀, one_mul, sub_self]
    have ht' := (hzero ▸ h).congr_fun fun n ↦ by
      change z ^ n * (g ((B ^ n) x.val) - z * g (B ((B ^ n) x.val))) =
        z ^ n * g ((B ^ n) x.val) - z * (z ^ n * g ((B ^ n) (B x.val)))
      have hcomm : B ((B ^ n) x.val) = (B ^ n) (B x.val) :=
        DFunLike.congr_fun ((Commute.refl B).zpow_right n).eq x.val
      rw [hcomm, mul_sub, mul_left_comm (z ^ n) z]
    exact (hP _ x).unique ht'

private theorem dilation_quotient (B : V ≃L[ℝ] V) (z : ℂ)
    (hB : ‖B.toContinuousLinearMap‖ < 1) (hz : ‖z‖ < 1) (hz₀ : z ≠ 0) :
    let W := (LinearMap.id - (SD(B, z)).toLinearMap).range
    let Q := DilationEquivariantSmooth B z
    ∃ e : (SchwartzMap V ℂ ⧸ W) ≃L[ℂ] Q,
      (∀ (f : SchwartzMap V ℂ) (x : Ω), HasSum (fun n : ℤ ↦ z ^ n * f ((B ^ n) x.val))
        (e (W.mkQ f) x)) ∧
      (∃ (β : TestFunction ⟨Ω, isOpen_compl_singleton⟩ ℂ ⊤) (lift : Q →L[ℂ] SchwartzMap V ℂ),
        (∀ x : Ω, HasSum (fun n : ℤ ↦ β ((B ^ n) x.val)) 1) ∧
        (∀ u (x : Ω), lift u x.val = β x.val * u x) ∧ ∀ u, e (W.mkQ (lift u)) = u) ∧
      ∀ (C₀ : V ≃L[ℝ] V) (c : ℂ), Function.Commute C₀ B →
        ∃ A : Q →L[ℂ] Q,
        (∀ u (x : Ω), A u x = c * u (DX(C₀, x))) ∧
        ∀ f, A (e (W.mkQ f)) = e (W.mkQ ((SD(C₀, c)) f)) := by
  dsimp only
  obtain ⟨P, hP⟩ := dilation_periodization B z hB hz hz₀
  obtain ⟨β, hβ⟩ := dilation_cutoff B hB
  obtain ⟨lift, hJ⟩ := dilation_lift B z β
  have hsplit (u : DilationEquivariantSmooth B z) : P (lift u) = u := by
    apply Subtype.val_injective
    funext x
    have h := (hβ x.val x.property).mul_right (u x)
    refine (hP (lift u) x).unique (one_mul (u x) ▸ h.congr_fun fun n ↦ ?_)
    rw [show (lift u) ((B ^ n) x.val) = _ from hJ u (DX((B ^ n), x)), ← mul_left_comm,
      dilation_equivariant_zpow B z hz₀ u x n]
  have hk := dilation_periodization_kernel B z hB hz hz₀ P hP
  obtain ⟨e, he⟩ := exists_ker_quotientEquiv_of_rightInverse P lift hsplit
  rw [← hk]
  refine ⟨e, fun f x ↦ (he f).symm ▸ hP f x, ⟨β, lift, fun x ↦ hβ x.val x.property,
    hJ, fun u ↦ (he (lift u)).trans (hsplit u)⟩, fun C₀ c hc ↦ ?_⟩
  have hD : Commute C₀ B := DFunLike.ext _ _ hc
  have hact (f : SchwartzMap V ℂ) (x : Ω) :
      P ((SD(C₀, c)) f) x = c * P f (DX(C₀, x)) := by
    refine (hP _ x).unique (((hP f (DX(C₀, x))).mul_left c).congr_fun fun n ↦ ?_)
    change z ^ n * (c * f (C₀ ((B ^ n) x.val))) = c * (z ^ n * f ((B ^ n) (C₀ x.val)))
    have heq : C₀ ((B ^ n) x.val) = (B ^ n) (C₀ x.val) :=
      DFunLike.congr_fun (hD.zpow_right n).eq x.val
    rw [heq, mul_left_comm]
  let A := P.comp ((SD(C₀, c)).comp lift)
  refine ⟨A, fun u x ↦ ?_, fun f ↦ ?_⟩
  · exact (hact (lift u) x).trans (by rw [hsplit])
  · rw [he, he]
    apply Subtype.val_injective
    funext x
    exact (hact (lift (P f)) x).trans (by rw [hsplit, ← hact])

end Euclidean

end DilationProof

/-- Paper: Remark 6.2.1.4, p. 292. The bilateral orbit sum identifies the first
Schwartz difference quotient topologically with smooth equivariant functions on
the punctured space. Multiplication by a normalized cutoff splits the quotient map,
and every other generator induces its scalar dilation on equivariant functions. -/
theorem dilationDifference_quotient_equiv (η : Characters) (hr : 2 ≤ rankF)
    (m : OrdinaryUnitContractionModel F S η) (i₀ : Fin rankF) :
    let B := m.dilation i₀
    let z := m.scalar i₀
    let W := (LinearMap.id - (dilate(B, z)).toLinearMap).range
    let Q := DilationEquivariantSmooth B z
    ∃ e : (Sch(V∞) ⧸ W) ≃L[ℂ] Q,
      (∀ (f : Sch(V∞)) (x : punctured), HasSum (fun n : ℤ ↦ z ^ n * f ((B ^ n) x.val))
        (e (W.mkQ f) x)) ∧
      (∃ (β : TestFunction ⟨punctured, isOpen_compl_singleton⟩ ℂ ⊤) (lift : Q →L[ℂ] Sch(V∞)),
        (∀ x : punctured, HasSum (fun n : ℤ ↦ β ((B ^ n) x.val)) 1) ∧
        (∀ u (x : punctured), lift u x.val = β x.val * u x) ∧ ∀ u, e (W.mkQ (lift u)) = u) ∧
      ∀ i, ∃ A : Q →L[ℂ] Q,
        (∀ u (x : punctured), A u x = m.scalar i * u (movePt(m.dilation i, x))) ∧
        ∀ f, A (e (W.mkQ f)) = e (W.mkQ ((dilate(m.dilation i, m.scalar i)) f)) := by
  dsimp only
  have hz₀ : m.scalar i₀ ≠ 0 := by
    apply norm_pos_iff.mp
    rw [m.norm_scalar]
    exact Real.sqrt_pos.2 (abs_pos.mpr ((m.dilation i₀).toLinearEquiv.isUnit_det'.ne_zero))
  obtain ⟨e, hsum, hlift, hact⟩ := DilationProof.dilation_quotient (m.dilation i₀) (m.scalar i₀)
    (m.contracting i₀) (m.norm_scalar_lt_one i₀) hz₀
  exact ⟨e, hsum, hlift, fun i ↦ hact _ _ (m.commute i i₀)⟩

open Filter

namespace CommonUnitChamber

section Linear

variable {M I P : Type*} [AddCommGroup M] [Module ℤ M]
  [Fintype I] [DecidableEq I] [Fintype P]

private theorem nonzero_coordinates (b : Module.Basis I ℤ M) (i₀ : I)
    (L : P → M →ₗ[ℤ] ℝ) (hL : ∀ p, L p ≠ 0) (s : Finset P) :
    ∃ b' : Module.Basis I ℤ M, ∀ p ∈ s, L p (b' i₀) ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨b, by simp⟩
  | insert p s hp ih =>
    obtain ⟨c, hc⟩ := ih
    by_cases h : L p (c i₀) ≠ 0
    · exact ⟨c, fun q hq ↦ (Finset.mem_insert.mp hq).elim (fun e ↦ e ▸ h) (hc q)⟩
    have hex : ∃ j, L p (c j) ≠ 0 := by
      by_contra! hn
      exact hL p (c.ext fun j ↦ by simpa using hn j)
    obtain ⟨j, hj⟩ := hex
    have hj₀ : j ≠ i₀ := fun e ↦ hj (e.symm ▸ not_not.mp h)
    let R (q : P) : Set ℤ := {n | L q (c i₀) + (n : ℝ) * L q (c j) = 0}
    have hR (q : P) (hq : q ∈ insert p s) : (R q).Finite := by
      apply Set.Subsingleton.finite
      intro x hx y hy
      change L q (c i₀) + (x : ℝ) * L q (c j) = 0 at hx
      change L q (c i₀) + (y : ℝ) * L q (c j) = 0 at hy
      have hne : L q (c j) ≠ 0 := by
        intro he
        rcases Finset.mem_insert.mp hq with rfl | hq
        · exact hj he
        · exact hc q hq (by simpa [he] using hx)
      exact_mod_cast (mul_right_cancel₀ hne (add_left_cancel (hx.trans hy.symm)))
    obtain ⟨n, hn⟩ := ((insert p s).finite_toSet.biUnion hR).exists_notMem
    let t := n • c j
    have ht : c.coord i₀ t = 0 := by
      simp [t, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_of_ne hj₀.symm]
    let c' := c.map (LinearEquiv.transvection ht)
    refine ⟨c', fun q hq hzero ↦ hn (Set.mem_iUnion₂.mpr ⟨q, hq, ?_⟩)⟩
    have eq : c' i₀ = c i₀ + n • c j := by
      rw [Module.Basis.map_apply, LinearEquiv.transvection.apply]
      simp [Module.Basis.coord_apply, t]
      exact @one_smul ℤ M _ (inferInstance : Module ℤ M).toMulAction t
    have hEq : L q (c i₀) + (n : ℝ) * L q (c j) = 0 := by
      simpa only [eq, map_add, map_zsmul, zsmul_eq_mul] using hzero
    exact hEq

private theorem eventually_same_sign (a b : ℝ) (hb : b ≠ 0) :
    ∀ᶠ n : ℕ in atTop, (b < 0 → a + (n : ℝ) * b < 0) ∧
      (0 < b → 0 < a + (n : ℝ) * b) := by
  have hc : Tendsto (fun n : ℕ ↦ (n : ℝ) * b) atTop
      (if 0 < b then atTop else atBot) := by
    by_cases h : 0 < b
    · rw [ite_eq_left h]
      exact tendsto_natCast_atTop_atTop.atTop_mul_const h
    · rw [ite_eq_right h]
      exact tendsto_natCast_atTop_atTop.atTop_mul_const_of_neg (lt_of_le_of_ne (le_of_not_gt h) hb)
  rcases lt_or_gt_of_ne hb with h | h
  · have ht := hc
    rw [ite_eq_right (not_lt.mpr h.le)] at ht
    filter_upwards [ht.eventually_lt_atBot (-a)] with n hn
    exact ⟨fun _ ↦ by linarith, fun h' ↦ (not_lt_of_gt h h').elim⟩
  · have ht := hc
    rw [ite_eq_left h] at ht
    filter_upwards [ht.eventually_gt_atTop (-a)] with n hn
    exact ⟨fun h' ↦ (not_lt_of_gt h h').elim, fun _ ↦ by linarith⟩

private theorem basis_common_sign (b : Module.Basis I ℤ M) (i₀ : I)
    (L : P → M →ₗ[ℤ] ℝ) (hL : ∀ p, L p ≠ 0) :
    ∃ b' : Module.Basis I ℤ M, ∀ p, (∀ i, L p (b' i) < 0) ∨ (∀ i, 0 < L p (b' i)) := by
  classical
  obtain ⟨c, hc⟩ := nonzero_coordinates b i₀ L hL Finset.univ
  have ht (p : P) (i : I) := eventually_same_sign (L p (c i)) (L p (c i₀)) (hc p (Finset.mem_univ _))
  obtain ⟨n, hn⟩ := (Filter.eventually_all.mpr fun p ↦ Filter.eventually_all.mpr (ht p)).exists
  let l : M →ₗ[ℤ] ℤ := ∑ i ∈ Finset.univ.erase i₀, c.coord i
  have hl (i : I) : l (c i) = if i = i₀ then 0 else 1 := by
    classical
    simp [l, LinearMap.sum_apply, Module.Basis.coord_apply, Finsupp.single_apply, eq_comm]
    split <;> simp
  have hnil : l ((n : ℤ) • c i₀) = 0 := by simp [hl]
  let c' := c.map (LinearEquiv.transvection hnil)
  have hEq (p : P) (i : I) : L p (c' i) =
      if i = i₀ then L p (c i₀) else L p (c i) + (n : ℝ) * L p (c i₀) := by
    rw [Module.Basis.map_apply, LinearEquiv.transvection.apply, hl]
    split <;> simp_all [map_add]
  refine ⟨c', fun p ↦ ?_⟩
  rcases lt_or_gt_of_ne (hc p (Finset.mem_univ _)) with hp | hp
  · exact Or.inl fun i ↦ by rw [hEq]; split <;> [exact hp; exact (hn p i).1 hp]
  · exact Or.inr fun i ↦ by rw [hEq]; split <;> [exact hp; exact (hn p i).2 hp]

end Linear

section NumberField

variable (K : Type*) [Field K] [NumberField K]
local notation "U" => (𝓞 K)ˣ
local notation "M" => Additive (U ⧸ NumberField.Units.torsion K)

private noncomputable def unitLog (v : InfinitePlace K) : M →ₗ[ℤ] ℝ :=
  let m : U →* Multiplicative ℝ := {
    toFun := fun u ↦ Multiplicative.ofAdd (Real.log (v (u : K)))
    map_one' := by simp
    map_mul' := fun u t ↦ by
      change Multiplicative.ofAdd (Real.log (v ((u*t : U) : K))) =
        Multiplicative.ofAdd (Real.log (v (u : K)) + Real.log (v (t : K)))
      simp only [Units.val_mul, map_mul]
      rw [Real.log_mul (NumberField.Units.pos_at_place u v).ne'
        (NumberField.Units.pos_at_place t v).ne']
  }
  (QuotientGroup.lift _ m (fun u hu ↦ (show m u = 1 from by
    change Real.log (v (u : K)) = 0
    rw [(NumberField.Units.mem_torsion K).mp hu v, Real.log_one]))).toAdditive.toIntLinearMap

private theorem unitLog_apply (v : InfinitePlace K) (u : U) :
    unitLog K v (Additive.ofMul (QuotientGroup.mk u)) = Real.log (v (u : K)) := rfl

private theorem exists_common_unit_chamber (hr : 2 ≤ NumberField.Units.rank K) :
    ∃ (b : Module.Basis (Fin (NumberField.Units.rank K)) ℤ M)
      (u : Fin (NumberField.Units.rank K) → U),
      (∀ i, Additive.ofMul (QuotientGroup.mk (u i)) = b i) ∧
      ∀ v : InfinitePlace K, (∀ i, v (u i : K) < 1) ∨ (∀ i, 1 < v (u i : K)) := by
  have hc : 1 < Fintype.card (InfinitePlace K) := by
    unfold NumberField.Units.rank at hr
    omega
  let := Fintype.one_lt_card_iff_nontrivial.mp hc
  have hne (v : InfinitePlace K) : unitLog K v ≠ 0 := by
    obtain ⟨w, hw⟩ := exists_ne v
    obtain ⟨u, hu⟩ := NumberField.Units.dirichletUnitTheorem.exists_unit K w
    intro hz
    have he := LinearMap.congr_fun hz (Additive.ofMul (QuotientGroup.mk u))
    rw [unitLog_apply, LinearMap.zero_apply] at he
    exact (hu v hw.symm).ne he
  obtain ⟨b, hb⟩ := basis_common_sign (NumberField.Units.basisModTorsion K)
    ⟨0, by omega⟩ (unitLog K) hne
  let u (i : Fin (NumberField.Units.rank K)) : U := Quotient.out (b i).toMul
  have hu (i : Fin (NumberField.Units.rank K)) : Additive.ofMul (QuotientGroup.mk (u i)) = b i :=
    congrArg Additive.ofMul (QuotientGroup.out_eq' (b i).toMul)
  refine ⟨b, u, hu, fun v ↦ (hb v).imp (fun h i ↦ ?_) (fun h i ↦ ?_)⟩
  · exact (Real.log_neg_iff (NumberField.Units.pos_at_place _ _)).mp ((unitLog_apply K v (u i)) ▸ (hu i).symm ▸ h i)
  · exact (Real.log_pos_iff (NumberField.Units.pos_at_place _ _).le).mp ((unitLog_apply K v (u i)) ▸ (hu i).symm ▸ h i)

end NumberField
end CommonUnitChamber

namespace ArchimedeanPartialFourier

open UniformSpace
open scoped TensorProduct

attribute [local instance] uniformContinuousConstSMul_of_continuousConstSMul

private noncomputable def schwartzSlice (p q : ℕ) (y : Eucl(q)) :
    Sch(Eucl(p) × Eucl(q)) →L[ℂ] Sch(Eucl(p)) := by
  let g (x : Eucl(p)) : Eucl(p) × Eucl(q) := (x, y)
  have hg : g.HasTemperateGrowth := by
    convert (ContinuousLinearMap.inl ℝ (Eucl(p)) (Eucl(q))).hasTemperateGrowth.add
      (Function.HasTemperateGrowth.const ((0, y) : Eucl(p) × Eucl(q))) using 1
    funext x
    simp [g, ContinuousLinearMap.inl_apply]
  exact SchwartzMap.compCLM ℂ hg ⟨1, 1, fun x ↦ by
    have h : ‖x‖ ≤ ‖g x‖ := norm_fst_le (g x)
    simpa using h.trans (le_add_of_nonneg_left zero_le_one)⟩

private theorem schwartzSlice_apply (p q : ℕ) (y : Eucl(q))
    (f : Sch(Eucl(p) × Eucl(q))) (x : Eucl(p)) : schwartzSlice p q y f x = f (x,y) := rfl

private noncomputable def schwartzEvaluation {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (x : H) : Sch(H) →L[ℂ] ℂ :=
  (BoundedContinuousFunction.evalCLM ℂ x).comp (SchwartzMap.toBoundedContinuousFunctionCLM ℂ H ℂ)

private theorem schwartzEvaluation_apply {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (x : H) (f : Sch(H)) : schwartzEvaluation x f = f x := rfl

section PartialFourier

variable (p q : ℕ)
local notation "X" => Sch(Eucl(p))
local notation "Y" => Sch(Eucl(q))
local notation "P" => Sch(Eucl(p) × Eucl(q))
local notation "T" => ProjectiveTensor X Y
local notation "Q" => Completion T
local notation "F₁" => FourierTransform.fourierCLE ℂ X

private theorem completed_fourierFirst :
    ∃ U : Q ≃L[ℂ] Q, ∀ (g : X) (h : Y),
      U (Completion.coe' (α := T) (g ⊗ₜ[ℂ] h)) = Completion.coe' (α := T) (F₁ g ⊗ₜ[ℂ] h) := by
  let : PolynormableSpace ℂ X := (schwartz_withSeminorms ℂ (Eucl(p)) ℂ).toPolynormableSpace
  let : PolynormableSpace ℂ Y := (schwartz_withSeminorms ℂ (Eucl(q)) ℂ).toPolynormableSpace
  let e := TensorProduct.congr (F₁).toLinearEquiv (LinearEquiv.refl ℂ Y)
  let A : T →L[ℂ] T := ⟨e.toLinearMap,
    projectiveTensorMap_continuous (F₁).toContinuousLinearMap (ContinuousLinearMap.id ℂ Y)⟩
  let B : T →L[ℂ] T := ⟨e.symm.toLinearMap,
    projectiveTensorMap_continuous (F₁).symm.toContinuousLinearMap (ContinuousLinearMap.id ℂ Y)⟩
  let U := ContinuousLinearEquiv.equivOfInverse A.completion B.completion
    (fun z ↦ Completion.induction_on z
      (isClosed_eq (B.completion.continuous.comp A.completion.continuous) continuous_id)
      (fun t ↦ by
        rw [A.completion_apply_coe, B.completion_apply_coe]
        exact congrArg (Completion.coe' (α := T)) (e.symm_apply_apply t)))
    (fun z ↦ Completion.induction_on z
      (isClosed_eq (A.completion.continuous.comp B.completion.continuous) continuous_id)
      (fun t ↦ by
        rw [B.completion_apply_coe, A.completion_apply_coe]
        exact congrArg (Completion.coe' (α := T)) (e.apply_symm_apply t)))
  exact ⟨U, fun g h ↦ A.completion_apply_coe (show T from g ⊗ₜ[ℂ] h)⟩

private theorem fourierFirst_kernel_apply (K : Q ≃L[ℂ] P)
    (hK : ∀ (g : X) (h : Y) (x : Eucl(p)) (y : Eucl(q)),
      K (Completion.coe' (α := T) (g ⊗ₜ[ℂ] h)) (x,y) = g x * h y)
    (U : Q ≃L[ℂ] Q)
    (hU : ∀ (g : X) (h : Y), U (Completion.coe' (α := T) (g ⊗ₜ[ℂ] h)) =
      Completion.coe' (α := T) (F₁ g ⊗ₜ[ℂ] h))
    (ξ : Eucl(p)) (y : Eucl(q)) (z : Q) :
    K (U z) (ξ,y) = F₁ (schwartzSlice p q y (K z)) ξ := by
  let j : T →L[ℂ] Q := Completion.toComplL
  let L : Q →L[ℂ] ℂ := (schwartzEvaluation (ξ,y)).comp
    (K.toContinuousLinearMap.comp U.toContinuousLinearMap)
  let R : Q →L[ℂ] ℂ := (schwartzEvaluation ξ).comp
    ((F₁).toContinuousLinearMap.comp ((schwartzSlice p q y).comp K.toContinuousLinearMap))
  have hLR : (L.comp j).toLinearMap = (R.comp j).toLinearMap := by
    apply TensorProduct.ext'
    intro g h
    let t : Q := Completion.coe' (α := T) (g ⊗ₜ[ℂ] h)
    have hslice : schwartzSlice p q y (K t) = h y • g := by
      apply SchwartzMap.ext
      intro x
      rw [schwartzSlice_apply]
      exact (hK g h x y).trans (mul_comm _ _)
    change K (U t) (ξ,y) = F₁ (schwartzSlice p q y (K t)) ξ
    rw [show U t = Completion.coe' (α := T) (F₁ g ⊗ₜ[ℂ] h) from hU g h,
      hK, hslice, map_smul, smul_apply, smul_eq_mul, mul_comm]
  exact Completion.induction_on z (isClosed_eq L.continuous R.continuous)
    (fun t ↦ DFunLike.congr_fun hLR t)

private theorem schwartz_partialFourier :
    ∃ A : P ≃L[ℂ] P, ∀ f ξ y, A f (ξ, y) = FourierTransform.fourier (fun x ↦ f (x,y)) ξ := by
  obtain ⟨K, hK⟩ := euclideanSchwartz_projectiveKernel p q
  obtain ⟨U, hU⟩ := completed_fourierFirst p q
  refine ⟨(K.symm.trans U).trans K, fun f ξ y ↦ ?_⟩
  have h := fourierFirst_kernel_apply p q K hK U hU ξ y (K.symm f)
  rw [K.apply_symm_apply] at h
  exact h

end PartialFourier

private theorem fourier_comp_linearEquiv_of_inner {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (C C' : V ≃L[ℝ] V)
    (hC : ∀ x ξ, inner ℝ (C x) (C' ξ) = inner ℝ x ξ) (f : V → ℂ) (ξ : V) :
    FourierTransform.fourier (fun x ↦ f (C x)) ξ =
      (|(C.toLinearMap.det)|⁻¹ : ℝ) • FourierTransform.fourier f (C' ξ) := by
  have hc := C.toLinearEquiv.isUnit_det'.ne_zero
  rw [Real.fourier_eq, Real.fourier_eq]
  let integrand (x : V) := Real.fourierChar (-inner ℝ x (C' ξ)) • f x
  have hG : (fun x ↦ Real.fourierChar (-inner ℝ x ξ) • f (C x)) = integrand ∘ C :=
    funext fun x ↦ by simp [integrand, hC]
  have hI : (∫ x, integrand (C x)) = ∫ x, integrand x ∂Measure.map C volume :=
    (integral_map_equiv C.toHomeomorph.toMeasurableEquiv integrand).symm
  have hmap : Measure.map C volume = ENNReal.ofReal |C.toLinearMap.det⁻¹| • (volume : Measure V) :=
    Measure.map_linearMap_addHaar_eq_smul_addHaar volume hc
  rw [hG, show integral volume (integrand ∘ C) = _ from hI, hmap, integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
    abs_inv]

end ArchimedeanPartialFourier

namespace ArchimedeanBlocks

open scoped Classical RealInnerProductSpace


variable (K : Type*) [Field K] [NumberField K]
local notation "M" => mixedEmbedding.mixedSpace K
local notation "M₂" => mixedEmbedding.euclidean.mixedSpace K
local notation "I" => mixedEmbedding.index K
local notation "E(" n ")" => EuclideanSpace ℝ (Fin n)
local notation "loc" => mixedEmbedding.normAtPlace
local notation "coord" => mixedEmbedding.euclidean.stdOrthonormalBasis K
local notation "asMixed" => mixedEmbedding.euclidean.toMixed K

private def place : I → InfinitePlace K :=
  Sum.elim Subtype.val (fun i ↦ i.1.val)

private theorem mixed_norm_sq (a : M₂) :
    ‖a‖ ^ 2 = ∑ v : InfinitePlace K, loc v ((asMixed) a) ^ 2 := by
  classical
  rw [WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  rw [← (Equiv.sumCompl (fun v : InfinitePlace K ↦ v.IsReal)).sum_comp, Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Equiv.sumCompl_apply_inl, mixedEmbedding.normAtPlace_apply_of_isReal v.property]
    rfl
  · let c : {v : InfinitePlace K // ¬v.IsReal} ≃ {v : InfinitePlace K // v.IsComplex} :=
      Equiv.subtypeEquivRight fun _ ↦ InfinitePlace.not_isReal_iff_isComplex
    rw [← c.sum_comp]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Equiv.sumCompl_apply_inr, mixedEmbedding.normAtPlace_apply_of_isComplex
      (InfinitePlace.not_isReal_iff_isComplex.mp v.property)]
    rfl

private theorem mixed_repr (a : M₂) (j : I) :
    (coord).repr a j = (mixedEmbedding.stdBasis K).repr ((asMixed) a) j := by
  rw [← mixedEmbedding.euclidean.stdOrthonormalBasis_map_eq]
  change (coord).toBasis.repr a j = _
  simp [Module.Basis.map]

private theorem mixed_normAtPlace_eq_zero {a : M₂} {v : InfinitePlace K}
    (h : ∀ j : I, place K j = v → (coord).repr a j = 0) :
    loc v ((asMixed) a) = 0 := by
  rcases v.isReal_or_isComplex with hv | hv
  · rw [mixedEmbedding.normAtPlace_apply_of_isReal hv]
    have he := h (.inl ⟨v,hv⟩) rfl
    rw [mixed_repr, mixedEmbedding.stdBasis_apply_isReal] at he
    exact norm_eq_zero.mpr he
  · rw [mixedEmbedding.normAtPlace_apply_of_isComplex hv]
    apply norm_eq_zero.mpr
    apply Complex.ext
    · have he := h (.inr ⟨⟨v,hv⟩,0⟩) rfl
      rwa [mixed_repr, mixedEmbedding.stdBasis_apply_isComplex_fst] at he
    · have he := h (.inr ⟨⟨v,hv⟩,1⟩) rfl
      rwa [mixed_repr, mixedEmbedding.stdBasis_apply_isComplex_snd] at he

private theorem exists_mixed_block_coordinates (s : Set (InfinitePlace K)) :
    ∃ (p q : ℕ) (e : (E(p) × E(q)) ≃L[ℝ] M) (e' : (E(p) × E(q)) ≃L[ℝ] E(Module.finrank ℚ K)),
      (∀ x y, ‖x‖ ^ 2 + ‖y‖ ^ 2 = ∑ v : InfinitePlace K, loc v (e (x,y)) ^ 2) ∧
      (∀ x y, ‖e' (x,y)‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2) ∧
      (∀ v ∈ s, ∀ y, loc v (e (0,y)) = 0) ∧ (∀ v ∉ s, ∀ x, loc v (e (x,0)) = 0) := by
  classical
  let L := {j : I // place K j ∈ s}
  let R := {j : I // place K j ∉ s}
  let p := Fintype.card L
  let q := Fintype.card R
  let eL := (Fintype.equivFin L).symm
  let eR := (Fintype.equivFin R).symm
  let eI : Fin p ⊕ Fin q ≃ I := (eL.sumCongr eR).trans (Equiv.sumCompl (fun j ↦ place K j ∈ s))
  let s₁ : WithLp 2 (E(p) × E(q)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin p ⊕ Fin q) :=
    (PiLp.sumPiLpEquivProdLpPiLp (𝕜 := ℝ) 2 (fun _ : Fin p ⊕ Fin q ↦ ℝ)).symm
  let s₂ := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ eI
  let sM := (s₁.trans s₂).trans (coord).repr.symm
  let h := (WithLp.prodContinuousLinearEquiv 2 ℝ (E(p)) (E(q))).symm
  let sE := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Fintype.equivOfCardEq
    (show Fintype.card I = Fintype.card (Fin (Module.finrank ℚ K)) by
      rw [Fintype.card_fin, ← Module.finrank_eq_card_basis (coord).toBasis, mixedEmbedding.euclidean.finrank K]))
  let e := h.trans (sM.toContinuousLinearEquiv.trans (asMixed))
  let e' := h.trans ((s₁.trans s₂).trans sE).toContinuousLinearEquiv
  have hn (x : E(p)) (y : E(q)) : ‖h (x,y)‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 :=
    WithLp.prod_norm_sq_eq_of_L2 _
  refine ⟨p, q, e, e', fun x y ↦ ?_, fun x y ↦ ?_, ?_, ?_⟩
  · rw [← hn]
    change ‖h (x, y)‖ ^ 2 = ∑ v, loc v ((asMixed) (sM (h (x,y)))) ^ 2
    exact (congrArg (· ^ 2) (sM.norm_map (h (x,y)))).symm.trans (mixed_norm_sq K _)
  · rw [← hn]
    change ‖((s₁.trans s₂).trans sE) (h (x,y))‖ ^ 2 = _
    rw [LinearIsometryEquiv.norm_map]
  · intro v hv y
    apply mixed_normAtPlace_eq_zero K (a := sM (h (0,y)))
    intro j hj
    obtain ⟨j, rfl⟩ := eI.surjective j
    subst v
    cases j with
    | inl j =>
      change (coord).repr ((coord).repr.symm (s₂ (s₁ (h (0,y))))) (eI (Sum.inl j)) = 0
      rw [LinearIsometryEquiv.apply_symm_apply]
      simp only [s₂, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply,
        Equiv.symm_apply_apply]
      rfl
    | inr j => exact ((eR j).property hv).elim
  · intro v hv x
    apply mixed_normAtPlace_eq_zero K (a := sM (h (x,0)))
    intro j hj
    obtain ⟨j, rfl⟩ := eI.surjective j
    subst v
    cases j with
    | inl j => exact (hv (eL j).property).elim
    | inr j =>
      change (coord).repr ((coord).repr.symm (s₂ (s₁ (h (x,0))))) (eI (Sum.inr j)) = 0
      rw [LinearIsometryEquiv.apply_symm_apply]
      simp only [s₂, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply,
        Equiv.symm_apply_apply]
      rfl

private theorem det_complex_mul (a : ℂ) : (LinearMap.mulLeft ℝ a).det = ‖a‖ ^ 2 := by
  rw [← LinearMap.det_toMatrix Complex.basisOneI, ← Complex.normSq_eq_norm_sq]
  have hm : LinearMap.toMatrix Complex.basisOneI Complex.basisOneI (LinearMap.mulLeft ℝ a) =
      !![a.re, -a.im; a.im, a.re] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [LinearMap.toMatrix_apply, Complex.mul_re, Complex.mul_im]
  rw [hm, Matrix.det_fin_two]
  simp [Complex.normSq]

private theorem det_mixed_mul (a : M) : |(LinearMap.mulLeft ℝ a).det| = mixedEmbedding.norm a := by
  classical
  let Lr := LinearMap.pi (fun v : {v : InfinitePlace K // v.IsReal} ↦
    (LinearMap.mulLeft ℝ (a.1 v)).comp (LinearMap.proj v))
  let Lc := LinearMap.pi (fun v : {v : InfinitePlace K // v.IsComplex} ↦
    (LinearMap.mulLeft ℝ (a.2 v)).comp (LinearMap.proj v))
  change |(Lr.prodMap Lc).det| = _
  rw [LinearMap.det_prodMap, abs_mul]
  dsimp only [Lr, Lc]
  simp only [LinearMap.det_pi, LinearMap.det_mulLeft, det_complex_mul, Finset.abs_prod,
    abs_of_nonneg (sq_nonneg (_ : ℝ)), mixedEmbedding.norm_apply]
  rw [← (Equiv.sumCompl (fun v : InfinitePlace K ↦ v.IsReal)).prod_comp, Fintype.prod_sum_type]
  congr 1
  · refine Finset.prod_congr rfl fun v _ ↦ ?_
    simp only [Equiv.sumCompl_apply_inl]
    simp [mixedEmbedding.normAtPlace_apply_of_isReal v.property, InfinitePlace.mult,
      v.property, Real.norm_eq_abs]
  · let c : {v : InfinitePlace K // ¬v.IsReal} ≃ {v : InfinitePlace K // v.IsComplex} :=
      Equiv.subtypeEquivRight fun _ ↦ InfinitePlace.not_isReal_iff_isComplex
    rw [← c.prod_comp]
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    simp only [Equiv.sumCompl_apply_inr]
    simp [mixedEmbedding.normAtPlace_apply_of_isComplex (InfinitePlace.not_isReal_iff_isComplex.mp v.property),
      InfinitePlace.mult, v.property]
    rfl

section BlockActions

variable {K} {p q : ℕ} {s : Set (InfinitePlace K)}
variable (e : (E(p) × E(q)) ≃L[ℝ] mixedEmbedding.mixedSpace K)
variable (hL : ∀ v ∉ s, ∀ x : E(p), loc v (e (x,0)) = 0)
variable (hR : ∀ v ∈ s, ∀ y : E(q), loc v (e (0,y)) = 0)

private noncomputable def mixedBlockAction (a : M) : Module.End ℝ (E(p) × E(q)) :=
  e.symm.toLinearMap.comp ((LinearMap.mulLeft ℝ a).comp e.toLinearMap)

private noncomputable def mixedLeft (a : M) : Module.End ℝ (E(p)) :=
  (LinearMap.fst ℝ _ _).comp ((mixedBlockAction e a).comp (LinearMap.inl ℝ _ _))

private noncomputable def mixedRight (a : M) : Module.End ℝ (E(q)) :=
  (LinearMap.snd ℝ _ _).comp ((mixedBlockAction e a).comp (LinearMap.inr ℝ _ _))

include hL hR

private theorem mixed_block_left (a : M) (x : E(p)) :
    (e.symm (a * e (x,0))).2 = 0 := by
  let y := e.symm (a * e (x,0))
  have he : a * e (x,0) = e (y.1,0) + e (0,y.2) := by
    rw [← map_add, show (y.1, (0 : E(q))) + ((0 : E(p)), y.2) = y by ext <;> simp, e.apply_symm_apply]
  have hz (v : InfinitePlace K) : loc v (e (0,y.2)) = 0 := by
    by_cases hv : v ∈ s
    · exact hR v hv y.2
    · have h := mixedEmbedding.normAtPlace_add_le v (a * e (x,0)) (-(e (y.1,0)))
      have hx : a * e (x,0) + -(e (y.1,0)) = e (0,y.2) := by rw [he]; abel
      rw [hx, map_mul, hL v hv, mul_zero, mixedEmbedding.normAtPlace_neg, hL v hv, add_zero] at h
      exact le_antisymm h (mixedEmbedding.normAtPlace_nonneg _ _)
  have h := e.injective ((mixedEmbedding.forall_normAtPlace_eq_zero_iff.mp hz).trans e.map_zero.symm)
  exact congrArg Prod.snd h

private theorem mixed_block_right (a : M) (y : E(q)) :
    (e.symm (a * e (0,y))).1 = 0 := by
  let x := e.symm (a * e (0,y))
  have he : a * e (0,y) = e (x.1,0) + e (0,x.2) := by
    rw [← map_add, show (x.1, (0 : E(q))) + ((0 : E(p)), x.2) = x by ext <;> simp, e.apply_symm_apply]
  have hz (v : InfinitePlace K) : loc v (e (x.1,0)) = 0 := by
    by_cases hv : v ∈ s
    · have h := mixedEmbedding.normAtPlace_add_le v (a * e (0,y)) (-(e (0,x.2)))
      have hx : a * e (0,y) + -(e (0,x.2)) = e (x.1,0) := by rw [he]; abel
      rw [hx, map_mul, hR v hv, mul_zero, mixedEmbedding.normAtPlace_neg, hR v hv, add_zero] at h
      exact le_antisymm h (mixedEmbedding.normAtPlace_nonneg _ _)
    · exact hL v hv x.1
  have h := e.injective ((mixedEmbedding.forall_normAtPlace_eq_zero_iff.mp hz).trans e.map_zero.symm)
  exact congrArg Prod.fst h

private theorem mixedBlockAction_split (a : M) :
    mixedBlockAction e a = (mixedLeft e a).prodMap (mixedRight e a) := by
  apply LinearMap.ext
  rintro ⟨x,y⟩
  apply Prod.ext
  · have he : e.symm (a * e (x, y)) = e.symm (a * e (x,0)) + e.symm (a * e (0,y)) := by
      rw [← e.symm.map_add, ← mul_add, ← e.map_add]
      simp
    change (e.symm (a * e (x,y))).1 = (e.symm (a * e (x,0))).1
    rw [he]
    change _ + (e.symm (a * e (0,y))).1 = _
    rw [mixed_block_right e hL hR, add_zero]
  · have he : e.symm (a * e (x, y)) = e.symm (a * e (x,0)) + e.symm (a * e (0,y)) := by
      rw [← e.symm.map_add, ← mul_add, ← e.map_add]
      simp
    change (e.symm (a * e (x,y))).2 = (e.symm (a * e (0,y))).2
    rw [he]
    change (e.symm (a * e (x,0))).2 + _ = _
    rw [mixed_block_left e hL hR, zero_add]

private theorem mixedBlockAction_image (a : M) (x : E(p)) (y : E(q)) :
    e (mixedLeft e a x, mixedRight e a y) = a * e (x,y) := by
  change e (((mixedLeft e a).prodMap (mixedRight e a)) (x,y)) = _
  rw [← mixedBlockAction_split e hL hR a]
  exact e.apply_symm_apply _

private theorem mixedLeft_mul (a b : M) :
    mixedLeft e (a*b) = (mixedLeft e a).comp (mixedLeft e b) := by
  apply LinearMap.ext
  intro x
  change (e.symm ((a*b) * e (x,0))).1 = (e.symm (a * e (mixedLeft e b x, 0))).1
  have he := mixedBlockAction_image e hL hR b x 0
  rw [map_zero] at he
  rw [he, mul_assoc]

private theorem mixedRight_mul (a b : M) :
    mixedRight e (a*b) = (mixedRight e a).comp (mixedRight e b) := by
  apply LinearMap.ext
  intro y
  change (e.symm ((a*b) * e (0,y))).2 = (e.symm (a * e (0, mixedRight e b y))).2
  have he := mixedBlockAction_image e hL hR b 0 y
  rw [map_zero] at he
  rw [he, mul_assoc]

private noncomputable def mixedLeftEquiv (a : Mˣ) : E(p) ≃L[ℝ] E(p) :=
  (LinearEquiv.ofLinearMap (mixedLeft e a) (mixedLeft e a.inv)
    (by rw [← mixedLeft_mul e hL hR, a.val_inv]; ext x; simp [mixedLeft, mixedBlockAction])
    (by rw [← mixedLeft_mul e hL hR, a.inv_val]; ext x; simp [mixedLeft, mixedBlockAction])).toContinuousLinearEquiv

private noncomputable def mixedRightEquiv (a : Mˣ) : E(q) ≃L[ℝ] E(q) :=
  (LinearEquiv.ofLinearMap (mixedRight e a) (mixedRight e a.inv)
    (by rw [← mixedRight_mul e hL hR, a.val_inv]; ext x; simp [mixedRight, mixedBlockAction])
    (by rw [← mixedRight_mul e hL hR, a.inv_val]; ext x; simp [mixedRight, mixedBlockAction])).toContinuousLinearEquiv

private theorem mixed_block_bound (hn : ∀ x y, ‖x‖ ^ 2 + ‖y‖ ^ 2 =
    ∑ v : InfinitePlace K, loc v (e (x,y)) ^ 2)
    (a : M) {r : ℝ} (_hr : 0 ≤ r) (x : E(p)) (y : E(q))
    (hb : ∀ v : InfinitePlace K, loc v (e (x,y)) ≠ 0 → loc v a ≤ r) :
    ‖mixedLeft e a x‖ ^ 2 + ‖mixedRight e a y‖ ^ 2 ≤ r ^ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  rw [hn, hn x y, mixedBlockAction_image e hL hR, Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ ↦ ?_
  by_cases hv : loc v (e (x,y)) = 0
  · simp [map_mul, hv]
  · rw [map_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mixedEmbedding.normAtPlace_nonneg _ _) (hb v hv) _)
      (sq_nonneg _)


omit hL hR in
private noncomputable def mixedMask (t : Set (InfinitePlace K)) (a : M) : M :=
  (fun v ↦ if v.val ∈ t then a.1 v else 1, fun v ↦ if v.val ∈ t then a.2 v else 1)

omit hL hR in
private theorem mixedMask_norm (a : M) (v : InfinitePlace K) :
    loc v (mixedMask s a) = if v ∈ s then loc v a else 1 := by
  rcases v.isReal_or_isComplex with hv | hv
  · rw [mixedEmbedding.normAtPlace_apply_of_isReal hv, mixedEmbedding.normAtPlace_apply_of_isReal hv]
    by_cases hs : v ∈ s <;> simp [mixedMask, hs]
  · rw [mixedEmbedding.normAtPlace_apply_of_isComplex hv, mixedEmbedding.normAtPlace_apply_of_isComplex hv]
    by_cases hs : v ∈ s <;> simp [mixedMask, hs]

private theorem mixedMask_image (a : M) (x : E(p)) (y : E(q)) :
    mixedMask s a * e (x,y) = e (mixedLeft e a x, y) := by
  have he (x : E(p)) (y : E(q)) : e (x,y) = e (x,0) + e (0,y) := by
    rw [← map_add]
    simp
  have hl (x : E(p)) : mixedMask s a * e (x,0) = a * e (x,0) := by
    ext v <;> by_cases hv : v.val ∈ s
    · simp [mixedMask, hv]
    · have hz : (e (x,0)).1 v = 0 := by
        apply norm_eq_zero.mp
        rw [← mixedEmbedding.normAtPlace_apply_of_isReal v.property]
        exact hL v.val hv x
      simp [mixedMask, hv, hz]
    · simp [mixedMask, hv]
    · have hz : (e (x,0)).2 v = 0 := by
        apply norm_eq_zero.mp
        rw [← mixedEmbedding.normAtPlace_apply_of_isComplex v.property]
        exact hL v.val hv x
      simp [mixedMask, hv, hz]
  have hr (y : E(q)) : mixedMask s a * e (0,y) = e (0,y) := by
    ext v <;> by_cases hv : v.val ∈ s
    · have hz : (e (0,y)).1 v = 0 := by
        apply norm_eq_zero.mp
        rw [← mixedEmbedding.normAtPlace_apply_of_isReal v.property]
        exact hR v.val hv y
      simp [mixedMask, hv, hz]
    · simp [mixedMask, hv]
    · have hz : (e (0,y)).2 v = 0 := by
        apply norm_eq_zero.mp
        rw [← mixedEmbedding.normAtPlace_apply_of_isComplex v.property]
        exact hR v.val hv y
      simp [mixedMask, hv, hz]
    · simp [mixedMask, hv]
  rw [he x y, mul_add, hl, hr, ← mixedBlockAction_image e hL hR, map_zero,
    he (mixedLeft e a x) y]

private theorem mixedLeft_det (a : M) :
    |(mixedLeft e a).det| = ∏ v : InfinitePlace K, (if v ∈ s then loc v a else 1) ^ v.mult := by
  have hconj : mixedBlockAction e (mixedMask s a) =
      (mixedLeft e a).prodMap (LinearMap.id : Module.End ℝ E(q)) := by
    apply LinearMap.ext
    rintro ⟨x,y⟩
    change e.symm (mixedMask s a * e (x,y)) = (mixedLeft e a x, y)
    rw [mixedMask_image e hL hR, e.symm_apply_apply]
  have hd := LinearMap.det_conj (LinearMap.mulLeft ℝ (mixedMask s a)) e.symm.toLinearEquiv
  change (mixedBlockAction e (mixedMask s a)).det = _ at hd
  rw [hconj, LinearMap.det_prodMap, LinearMap.det_id, mul_one] at hd
  rw [hd, det_mixed_mul K, mixedEmbedding.norm_apply]
  congr 1 with v
  rw [mixedMask_norm]

private theorem mixedBlock_det (a : M) :
    |(mixedLeft e a).det| * |(mixedRight e a).det| =
      ∏ v : InfinitePlace K, loc v a ^ v.mult := by
  have hd := LinearMap.det_conj (LinearMap.mulLeft ℝ a) e.symm.toLinearEquiv
  change (mixedBlockAction e a).det = _ at hd
  rw [mixedBlockAction_split e hL hR, LinearMap.det_prodMap] at hd
  rw [← abs_mul, hd, det_mixed_mul K, mixedEmbedding.norm_apply]


end BlockActions
open ContinuousLinearMap

private noncomputable def inverseAdjoint {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] (C : V ≃L[ℝ] V) : V ≃L[ℝ] V := by
  have h₁ : C.toContinuousLinearMap.comp C.symm.toContinuousLinearMap = ContinuousLinearMap.id ℝ V :=
    DFunLike.ext _ _ C.apply_symm_apply
  have h₂ : C.symm.toContinuousLinearMap.comp C.toContinuousLinearMap = ContinuousLinearMap.id ℝ V :=
    DFunLike.ext _ _ C.symm_apply_apply
  exact ContinuousLinearEquiv.equivOfInverse' (adjoint C.symm.toContinuousLinearMap)
    (adjoint C.toContinuousLinearMap)
    (by rw [← adjoint_comp, h₁, adjoint_id]) (by rw [← adjoint_comp, h₂, adjoint_id])

private theorem inner_inverseAdjoint {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] (C : V ≃L[ℝ] V) (x ξ : V) :
    inner ℝ (C x) (inverseAdjoint C ξ) = inner ℝ x ξ := by
  change inner ℝ (C x) (adjoint C.symm.toContinuousLinearMap ξ) = _
  rw [adjoint_inner_right]
  change inner ℝ (C.symm (C x)) ξ = _
  rw [C.symm_apply_apply]

private theorem det_adjoint_real {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [CompleteSpace V] (L : V →L[ℝ] V) :
    (adjoint L).toLinearMap.det = L.toLinearMap.det := by
  let b := stdOrthonormalBasis ℝ V
  rw [← LinearMap.det_toMatrix b.toBasis, ← LinearMap.det_toMatrix b.toBasis L.toLinearMap,
    ← ContinuousLinearMap.adjoint_toLinearMap, LinearMap.toMatrix_adjoint, Matrix.det_conjTranspose,
    star_trivial]

private theorem det_inverseAdjoint_abs {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [CompleteSpace V] (C : V ≃L[ℝ] V) :
    |(inverseAdjoint C).toLinearMap.det| = |C.toLinearMap.det|⁻¹ := by
  change |(adjoint C.symm.toContinuousLinearMap).toLinearMap.det| = _
  rw [det_adjoint_real]
  have h := C.toLinearEquiv.det_symm_mul_det
  have he : |C.symm.toLinearMap.det| * |C.toLinearMap.det| = 1 := by
    rw [← abs_mul]
    change |C.symm.toLinearEquiv.toLinearMap.det * C.toLinearEquiv.toLinearMap.det| = 1
    rw [C.toLinearEquiv_symm, h, abs_one]
  exact eq_inv_of_mul_eq_one_left he

private theorem commute_inverseAdjoint {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] (C C₂ : V ≃L[ℝ] V) (h : Function.Commute C C₂) :
    Function.Commute (inverseAdjoint C) (inverseAdjoint C₂) := by
  have he : Commute C C₂ := DFunLike.ext _ _ h
  have hs : Commute C.symm C₂.symm := he.inv_inv
  have he' : C.symm.toContinuousLinearMap.comp C₂.symm.toContinuousLinearMap =
      C₂.symm.toContinuousLinearMap.comp C.symm.toContinuousLinearMap :=
    DFunLike.ext _ _ (fun x ↦ DFunLike.congr_fun hs.eq x)
  intro x
  change (adjoint C.symm.toContinuousLinearMap ∘L adjoint C₂.symm.toContinuousLinearMap) x =
    (adjoint C₂.symm.toContinuousLinearMap ∘L adjoint C.symm.toContinuousLinearMap) x
  rw [← adjoint_comp, ← adjoint_comp, he']

private theorem norm_conjugate_product_le {n p q : ℕ} (e : (E(p) × E(q)) ≃L[ℝ] E(n))
    (he : ∀ x y, ‖e (x,y)‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2) (C : E(p) ≃L[ℝ] E(p))
    (T : E(q) ≃L[ℝ] E(q)) {r : ℝ} (hr : 0 ≤ r)
    (hC : ‖C.toContinuousLinearMap‖ ≤ r) (hT : ‖T.toContinuousLinearMap‖ ≤ r) :
    ‖(e.symm.trans ((C.prodCongr T).trans e)).toContinuousLinearMap‖ ≤ r := by
  apply ContinuousLinearMap.opNorm_le_bound _ hr
  intro z
  obtain ⟨⟨x,y⟩, rfl⟩ := e.surjective z
  change ‖e ((C.prodCongr T) (e.symm (e (x,y))))‖ ≤ r * ‖e (x,y)‖
  rw [e.symm_apply_apply]
  change ‖e (C x,T y)‖ ≤ _
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, he, he, mul_add]
  exact add_le_add (by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _)
      ((C.toContinuousLinearMap.le_opNorm x).trans (mul_le_mul_of_nonneg_right hC (norm_nonneg _))) _)
    (by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _)
        ((T.toContinuousLinearMap.le_opNorm y).trans (mul_le_mul_of_nonneg_right hT (norm_nonneg _))) _)


private theorem unit_place_prod (u : (𝓞 K)ˣ) :
    (∏ v : InfinitePlace K, v (u : K) ^ v.mult) = 1 := by
  simp [InfinitePlace.prod_eq_abs_norm, NumberField.Units.norm]

section UnitDilation

variable {K} {p q : ℕ} {s : Set (InfinitePlace K)}
variable (e : (E(p) × E(q)) ≃L[ℝ] mixedEmbedding.mixedSpace K)
variable (e' : (E(p) × E(q)) ≃L[ℝ] E(Module.finrank ℚ K))
variable (hL : ∀ v ∉ s, ∀ x : E(p), loc v (e (x,0)) = 0)
variable (hR : ∀ v ∈ s, ∀ y : E(q), loc v (e (0,y)) = 0)

private noncomputable def archMixedUnit (u : (𝓞 K)ˣ) : (mixedEmbedding.mixedSpace K)ˣ :=
  Units.map ((mixedEmbedding K).toMonoidHom.comp (algebraMap (𝓞 K) K).toMonoidHom) u

private theorem archMixedUnit_norm (u : (𝓞 K)ˣ) (v : InfinitePlace K) :
    loc v (archMixedUnit (K := K) u : mixedEmbedding.mixedSpace K) = v (u : K) :=
  mixedEmbedding.normAtPlace_apply v (u : K)

private theorem archMixedUnit_inv_norm (u : (𝓞 K)ˣ) (v : InfinitePlace K) :
    loc v (archMixedUnit (K := K) u).inv = (v (u : K))⁻¹ := by
  have h : loc v (archMixedUnit (K := K) u).inv * loc v (archMixedUnit (K := K) u : mixedEmbedding.mixedSpace K) = 1 := by
    rw [← map_mul, Units.inv_val, map_one]
  rw [archMixedUnit_norm] at h
  exact eq_inv_of_mul_eq_one_left h

private theorem unit_dilation_data (u : (𝓞 K)ˣ)
    (hminus : ∀ v ∈ s, v (u : K) < 1) (hplus : ∀ v ∉ s, 1 < v (u : K))
    (hm : ∀ x y, ‖x‖ ^ 2 + ‖y‖ ^ 2 = ∑ v : InfinitePlace K, loc v (e (x,y)) ^ 2)
    (he : ∀ x y, ‖e' (x,y)‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2) :
    let a := (archMixedUnit (K := K) u)⁻¹
    let C := mixedLeftEquiv e hL hR a
    let T := mixedRightEquiv e hL hR a
    let B := e'.symm.trans (((inverseAdjoint C).prodCongr T).trans e')
    let κ := ∏ v : InfinitePlace K, (min 1 (v (u : K))) ^ v.mult
    ‖B.toContinuousLinearMap‖ < 1 ∧ |C.toLinearMap.det|⁻¹ = κ ∧
      |B.toLinearMap.det| = κ ^ 2 ∧ 0 < κ ∧ κ < 1 := by
  classical
  intro a C T B κ
  have hvpos (v : InfinitePlace K) : 0 < v (u : K) := NumberField.Units.pos_at_place _ _
  have hpos : 0 < κ := Finset.prod_pos fun v _ ↦ pow_pos (lt_min zero_lt_one (hvpos v)) _
  have hs : s.Nonempty := by
    by_contra! h
    have hn (v : InfinitePlace K) : v ∉ s := by rw [h]; exact notMem_empty _
    have heach (v : InfinitePlace K) : 1 < v (u : K) ^ v.mult :=
      one_lt_pow₀ (hplus v (hn v)) InfinitePlace.mult_ne_zero
    have hh := Finset.prod_lt_prod_of_nonempty₀ (s := Finset.univ)
      (f := fun _ : InfinitePlace K ↦ (1 : ℝ)) (g := fun v ↦ v (u : K) ^ v.mult)
      (by simp) (fun v _ ↦ heach v) Finset.univ_nonempty
    simp [unit_place_prod K u] at hh
  obtain ⟨v₀, hv₀⟩ := hs
  have hκlt : κ < 1 := by
    have hh := Finset.prod_lt_prod₀ (s := Finset.univ) (g := fun _ : InfinitePlace K ↦ (1 : ℝ))
      (f := fun v ↦ min 1 (v (u : K)) ^ v.mult)
      (fun v _ ↦ pow_pos (lt_min zero_lt_one (hvpos v)) _)
      (fun v _ ↦ pow_le_one₀ (by positivity) (min_le_left _ _))
      ⟨v₀, Finset.mem_univ v₀, pow_lt_one₀ (by positivity)
        ((min_le_right _ _).trans_lt (hminus v₀ hv₀)) InfinitePlace.mult_ne_zero⟩
    simpa using hh
  have hCdet : |C.toLinearMap.det| = κ⁻¹ := by
    change |(mixedLeft e (a : mixedEmbedding.mixedSpace K)).det| = κ⁻¹
    change |(mixedLeft e (a : mixedEmbedding.mixedSpace K)).det| =
      (∏ v : InfinitePlace K, (min 1 (v (u : K))) ^ v.mult)⁻¹
    rw [mixedLeft_det e hL hR, ← Finset.prod_inv_distrib]
    apply Finset.prod_congr rfl
    intro v _
    by_cases hv : v ∈ s
    · rw [ite_eq_left hv, min_eq_right (hminus v hv).le, ← inv_pow]
      exact congrArg (· ^ v.mult) (archMixedUnit_inv_norm (K := K) u v)
    · rw [ite_eq_right hv, min_eq_left (hplus v hv).le, one_pow, inv_one]
  have hprod : |C.toLinearMap.det| * |T.toLinearMap.det| = 1 := by
    change |(mixedLeft e (a : mixedEmbedding.mixedSpace K)).det| *
      |(mixedRight e (a : mixedEmbedding.mixedSpace K)).det| = 1
    rw [mixedBlock_det e hL hR]
    change (∏ v : InfinitePlace K, loc v (archMixedUnit (K := K) u).inv ^ v.mult) = 1
    simp only [archMixedUnit_inv_norm, inv_pow]
    rw [Finset.prod_inv_distrib, unit_place_prod K u, inv_one]
  have hTdet : |T.toLinearMap.det| = κ := by
    rw [hCdet] at hprod
    exact (eq_inv_of_mul_eq_one_right hprod).trans (inv_inv κ)
  have hBdet : |B.toLinearMap.det| = κ ^ 2 := by
    have hc := LinearMap.det_conj ((inverseAdjoint C).toLinearMap.prodMap T.toLinearMap) e'.toLinearEquiv
    change B.toLinearMap.det = _ at hc
    rw [hc, LinearMap.det_prodMap, abs_mul, det_inverseAdjoint_abs, hCdet, inv_inv, hTdet, pow_two]
  let r (v : InfinitePlace K) := if v ∈ s then v (u : K) else (v (u : K))⁻¹
  have hr (v : InfinitePlace K) : r v < 1 := by
    by_cases hv : v ∈ s
    · simpa only [r, ite_eq_left hv] using hminus v hv
    · simpa only [r, ite_eq_right hv] using inv_lt_one_of_one_lt₀ (hplus v hv)
  let R := (Finset.univ : Finset (InfinitePlace K)).sup' Finset.univ_nonempty r
  have hR₀ : 0 ≤ R := (show 0 ≤ r v₀ by simp [r, hv₀, (hvpos v₀).le]).trans
    (Finset.le_sup' r (Finset.mem_univ _))
  have hR₁ : R < 1 := by
    obtain ⟨v, -, hv⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty r
    change (Finset.univ : Finset (InfinitePlace K)).sup' Finset.univ_nonempty r < 1
    rw [hv]
    exact hr v
  have hCnorm : ‖(inverseAdjoint C).toContinuousLinearMap‖ ≤ R := by
    change ‖adjoint C.symm.toContinuousLinearMap‖ ≤ R
    rw [LinearIsometryEquiv.norm_map]
    refine ContinuousLinearMap.opNorm_le_bound _ hR₀ fun x ↦ ?_
    have h := mixed_block_bound e hL hR hm (a.inv : mixedEmbedding.mixedSpace K) hR₀ x 0
      (fun v hv ↦ by
        have hvs : v ∈ s := by
          by_contra h
          exact hv (hL v h x)
        have hvR : r v ≤ R := Finset.le_sup' r (Finset.mem_univ _)
        simp only [r, ite_eq_left hvs] at hvR
        exact (archMixedUnit_norm (K := K) u v).trans_le hvR)
    simp only [map_zero, norm_zero, zero_pow (by decide : 2 ≠ 0), add_zero] at h
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rwa [mul_pow]
  have hTnorm : ‖T.toContinuousLinearMap‖ ≤ R := by
    refine ContinuousLinearMap.opNorm_le_bound _ hR₀ fun y ↦ ?_
    have h := mixed_block_bound e hL hR hm (a : mixedEmbedding.mixedSpace K) hR₀ 0 y
      (fun v hv ↦ by
        have hvs : v ∉ s := fun h ↦ hv (hR v h y)
        have hvR : r v ≤ R := Finset.le_sup' r (Finset.mem_univ _)
        simp only [r, ite_eq_right hvs] at hvR
        exact (archMixedUnit_inv_norm (K := K) u v).trans_le hvR)
    simp only [map_zero, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_add] at h
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rwa [mul_pow]
  exact ⟨(norm_conjugate_product_le e' he _ _ hR₀ hCnorm hTnorm).trans_lt hR₁,
    by rw [hCdet, inv_inv], hBdet, hpos, hκlt⟩

end UnitDilation

section Model

open MeasureTheory
open scoped Classical

variable (S₀ : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))

local notation "unitRank" => NumberField.Units.rank K
local notation "ArchCoeff" => SchwartzBruhat (Multiplicative (InfiniteAdeleRing K))
local notation "localIntegers(" v ")" => Submonoid.ofClass (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers K v)
local notation "UnitCharacters" => PontryaginDual ((v : S₀) → (localIntegers(v.val)).units)
local notation "archUnit(" u ")" => Units.map (algebraMap (𝓞 K) (InfiniteAdeleRing K)).toMonoidHom u
local notation "finiteUnit(" u ")" => fun v : S₀ ↦ (localIntegers(v.val)).unitsEquivUnitsType.symm
  (Units.map (algebraMap (𝓞 K) (v.val.adicCompletionIntegers K)).toMonoidHom u)
local notation "V" => E(Module.finrank ℚ K)
local notation "Ω" => ({0}ᶜ : Set V)
local notation "mixedPoint(" c ", " x ", " y ")" =>
  (InfiniteAdeleRing.ringEquiv_mixedSpace K).symm (c (x, y))
local notation "schwartzDilation(" B ", " z ")" => z • SchwartzMap.compCLMOfContinuousLinearEquiv (F := ℂ) ℂ B

private theorem dilationEquivariantSmooth_continuous_eval {n : ℕ} {B : E(n) ≃L[ℝ] E(n)} {z : ℂ}
    (x : ({0}ᶜ : Set E(n))) :
    Continuous (fun u : DilationEquivariantSmooth B z ↦ u x) := by
  rw [continuous_iff_continuousAt]
  intro u
  have ht := (DilationEquivariantSmooth.tendsto_iff (𝓝 u) id u).mp tendsto_id
    0 {x.val} isCompact_singleton (Set.singleton_subset_iff.mpr x.property)
  have h := (Metric.tendstoUniformlyOn_iff.mp ht)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [h ε hε] with v hv
  have he := hv x.val (mem_singleton _)
  let extend (w : DilationEquivariantSmooth B z) : E(n) → ℂ :=
    Function.extend Subtype.val (fun x ↦ w x) 0
  have hext (w : DilationEquivariantSmooth B z) : extend w x.val = w x :=
    Subtype.val_injective.extend_apply _ _ x
  have hdist : dist (iteratedFDeriv ℝ 0 (extend u) x.val) (iteratedFDeriv ℝ 0 (extend v) x.val)
      = dist (u x) (v x) := by
    rw [iteratedFDeriv_zero_eq_comp, iteratedFDeriv_zero_eq_comp]
    change dist ((continuousMultilinearCurryFin0 ℝ (E(n)) ℂ).symm (extend u x.val))
      ((continuousMultilinearCurryFin0 ℝ (E(n)) ℂ).symm (extend v x.val)) = _
    rw [LinearIsometryEquiv.dist_map, hext, hext]
  rw [dist_comm]
  exact hdist ▸ he

private theorem model_difference_range_closed (η : UnitCharacters) (hr : 2 ≤ unitRank)
    (m : OrdinaryUnitContractionModel K S₀ η) (i : Fin unitRank) :
    IsClosed ((LinearMap.id - ordinaryUnitCoefficientAction K S₀ η (m.unit i)).range : Set ArchCoeff) := by
  let B := m.dilation i
  let z := m.scalar i
  let W := (LinearMap.id - (schwartzDilation(B,z)).toLinearMap).range
  let Q := DilationEquivariantSmooth B z
  obtain ⟨e, -, -⟩ := dilationDifference_quotient_equiv K S₀ η hr m i
  have h₀ : IsClosed ({0} : Set Q) := by
    have h : ({0} : Set Q) = ⋂ x : Ω, {u : Q | u x = 0} := by
      ext u
      rw [mem_singleton_iff, mem_iInter]
      exact ⟨fun h x ↦ h ▸ rfl, fun h ↦ Subtype.val_injective (funext h)⟩
    rw [h]
    exact isClosed_iInter fun x ↦ isClosed_eq (dilationEquivariantSmooth_continuous_eval x) continuous_const
  have hW : IsClosed (W : Set Sch(V)) := by
    have h : (W : Set Sch(V)) = (fun f ↦ e (W.mkQ f)) ⁻¹' ({0} : Set Q) := by
      ext f
      change f ∈ W ↔ e (W.mkQ f) ∈ ({0} : Set Q)
      rw [mem_singleton_iff, ← e.map_zero, e.injective.eq_iff]
      exact (Submodule.Quotient.mk_eq_zero W).symm
    rw [h]
    exact h₀.preimage (e.continuous.comp W.continuous_mkQ)
  have hi (f : ArchCoeff) :
      m.transform ((LinearMap.id - ordinaryUnitCoefficientAction K S₀ η (m.unit i) : ArchCoeff →ₗ[ℂ] ArchCoeff) f) =
        (LinearMap.id - (schwartzDilation(B,z)).toLinearMap : Sch(V) →ₗ[ℂ] Sch(V)) (m.transform f) := by
    apply SchwartzMap.ext
    intro x
    rw [LinearMap.sub_apply, LinearMap.id_apply, map_sub, sub_apply, m.intertwine]
    rfl
  have h : ((LinearMap.id - ordinaryUnitCoefficientAction K S₀ η (m.unit i)).range : Set ArchCoeff) =
      m.transform ⁻¹' (W : Set Sch(V)) := by
    ext f
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨m.transform g, (hi g).symm⟩
    · rintro ⟨g, hg⟩
      obtain ⟨h, rfl⟩ := m.transform.surjective g
      exact ⟨h, m.transform.injective ((hi h).trans hg)⟩
  rw [h]
  exact hW.preimage m.transform.continuous

private theorem fourier_mul_left (p : ℕ) (c : ℂ) (f : E(p) → ℂ) (ξ : E(p)) :
    FourierTransform.fourier (fun x ↦ c * f x) ξ = c * FourierTransform.fourier f ξ := by
  rw [Real.fourier_eq, Real.fourier_eq, ← integral_const_mul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x ↦ by
    simp only [Circle.smul_def, smul_eq_mul]
    ring

private theorem model_transform (η : UnitCharacters) (u : (𝓞 K)ˣ) {p q : ℕ}
    (e : (E(p) × E(q)) ≃L[ℝ] M) (e' : (E(p) × E(q)) ≃L[ℝ] V)
    (H : Sch(E(p) × E(q)) ≃L[ℂ] Sch(E(p) × E(q)))
    (hH : ∀ f ξ y, H f (ξ,y) = FourierTransform.fourier (fun x ↦ f (x,y)) ξ)
    (archEquiv : Sch(M) ≃L[ℂ] ArchCoeff)
    (hJ : ∀ f x, archEquiv f (Multiplicative.ofAdd x) = f (InfiniteAdeleRing.ringEquiv_mixedSpace K x))
    (C : E(p) ≃L[ℝ] E(p)) (T : E(q) ≃L[ℝ] E(q))
    (ha : ∀ x y, e (C x, T y) = (archMixedUnit (K := K) u).inv * e (x,y)) :
    let A := (archEquiv.symm.trans ((schwartzChangeVariable ℂ e).trans H)).trans (schwartzChangeVariable ℂ e'.symm)
    let B := e'.symm.trans (((inverseAdjoint C).prodCongr T).trans e')
    ∀ f x, A (ordinaryUnitCoefficientAction K S₀ η u f) x =
      (η (finiteUnit(u)) : ℂ) * (|C.toLinearMap.det|⁻¹ : ℝ) * A f (B x) := by
  intro A B f x
  obtain ⟨⟨ξ,y⟩, rfl⟩ := e'.surjective x
  have hA (g : ArchCoeff) (ξ : E(p)) (y : E(q)) :
      A g (e' (ξ,y)) =
        FourierTransform.fourier (fun x : E(p) ↦ g (Multiplicative.ofAdd (mixedPoint(e,x,y)))) ξ := by
    change H (schwartzChangeVariable ℂ e (archEquiv.symm g)) (e'.symm (e' (ξ,y))) = _
    rw [e'.symm_apply_apply, hH]
    apply congrArg (fun k : E(p) → ℂ ↦ FourierTransform.fourier k ξ)
    funext x
    have hg := hJ (archEquiv.symm g) (mixedPoint(e,x,y))
    rw [archEquiv.apply_symm_apply, RingEquiv.apply_symm_apply] at hg
    exact hg.symm
  have hpoint (x : E(p)) (y : E(q)) :
      (archUnit(u)).inv * mixedPoint(e,x,y) = mixedPoint(e,C x,T y) := by
    let R := InfiniteAdeleRing.ringEquiv_mixedSpace K
    apply R.injective
    change R ((archUnit(u)).inv * R.symm (e (x,y))) = R (R.symm (e (C x,T y)))
    rw [map_mul, R.apply_symm_apply, R.apply_symm_apply, ha]
    congr 1
    exact (InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp K).symm
  have hBa : B (e' (ξ,y)) = e' (inverseAdjoint C ξ, T y) := by
    change e' ((inverseAdjoint C).prodCongr T (e'.symm (e' (ξ,y)))) = _
    rw [e'.symm_apply_apply]
    rfl
  rw [hA, hBa, hA]
  have he : (fun x : E(p) ↦ ordinaryUnitCoefficientAction K S₀ η u f
      (Multiplicative.ofAdd (mixedPoint(e,x,y)))) =
      fun x ↦ (η (finiteUnit(u)) : ℂ) * f (Multiplicative.ofAdd (mixedPoint(e,C x,T y))) := by
    funext x
    rw [ordinaryUnitCoefficientAction_apply, hpoint]
  rw [he, fourier_mul_left]
  rw [ArchimedeanPartialFourier.fourier_comp_linearEquiv_of_inner C (inverseAdjoint C)
    (inner_inverseAdjoint C) (fun x ↦ f (Multiplicative.ofAdd (mixedPoint(e,x,T y)))) ξ]
  rw [Complex.real_smul, mul_assoc]

private theorem normAtPlace_adele (w : InfiniteAdeleRing K) (v : InfinitePlace K) :
    loc v (InfiniteAdeleRing.ringEquiv_mixedSpace K w) = ‖w v‖ := by
  rcases v.isReal_or_isComplex with hv | hv
  · rw [mixedEmbedding.normAtPlace_apply_of_isReal hv, InfiniteAdeleRing.ringEquiv_mixedSpace_apply]
    exact (InfinitePlace.Completion.isometry_extensionEmbeddingOfIsReal hv).norm_map_of_map_zero (map_zero _) _
  · rw [mixedEmbedding.normAtPlace_apply_of_isComplex hv, InfiniteAdeleRing.ringEquiv_mixedSpace_apply]
    exact (InfinitePlace.Completion.isometry_extensionEmbedding v).norm_map_of_map_zero (map_zero _) _

private theorem exists_ordinaryUnitContractionModel_checked (η : UnitCharacters) (hr : 2 ≤ unitRank) :
    ∃ m : OrdinaryUnitContractionModel K S₀ η, m.HasPartialFourierCoordinates K S₀ ∧ ∀ i,
      IsClosed ((LinearMap.id - ordinaryUnitCoefficientAction K S₀ η (m.unit i)).range :
        Set ArchCoeff) := by
  classical
  obtain ⟨b, u, hu, hchamber⟩ := CommonUnitChamber.exists_common_unit_chamber K hr
  let i₀ : Fin unitRank := ⟨0, by omega⟩
  let s : Set (InfinitePlace K) := {v | v (u i₀ : K) < 1}
  have hminus (i) (v) (hv : v ∈ s) : v (u i : K) < 1 := by
    rcases hchamber v with hl | hh
    · exact hl i
    · exact ((not_lt_of_gt (hh i₀)) hv).elim
  have hplus (i) (v) (hv : v ∉ s) : 1 < v (u i : K) := by
    rcases hchamber v with hl | hh
    · exact (hv (hl i₀)).elim
    · exact hh i
  obtain ⟨p,q,e,e',hm,he,hR,hL⟩ := exists_mixed_block_coordinates K s
  let a := fun i ↦ (archMixedUnit (K := K) (u i))⁻¹
  let C := fun i ↦ mixedLeftEquiv e hL hR (a i)
  let T := fun i ↦ mixedRightEquiv e hL hR (a i)
  let B := fun i ↦ e'.symm.trans (((inverseAdjoint (C i)).prodCongr (T i)).trans e')
  let κ := fun i ↦ ∏ v : InfinitePlace K, (min 1 (v (u i : K))) ^ v.mult
  let z := fun i ↦ (η (finiteUnit(u i)) : ℂ) * (κ i : ℂ)
  have hdata (i : Fin unitRank) := unit_dilation_data e e' hL hR (u i) (hminus i) (hplus i) hm he
  have hcomm (i j : Fin unitRank) : Function.Commute (B i) (B j) := by
    have hc : Function.Commute (C i) (C j) := fun x ↦
      DFunLike.congr_fun ((mixedLeft_mul e hL hR (a i).val (a j).val).symm.trans
        ((congrArg (mixedLeft e) (mul_comm (a i).val (a j).val)).trans (mixedLeft_mul e hL hR _ _))) x
    have ht : Function.Commute (T i) (T j) := fun x ↦
      DFunLike.congr_fun ((mixedRight_mul e hL hR (a i).val (a j).val).symm.trans
        ((congrArg (mixedRight e) (mul_comm (a i).val (a j).val)).trans (mixedRight_mul e hL hR _ _))) x
    intro x
    obtain ⟨⟨ξ,y⟩, rfl⟩ := e'.surjective x
    have hB (k : Fin unitRank) (ξ) (y) : B k (e' (ξ,y)) = e' (inverseAdjoint (C k) ξ, T k y) := by
      change e' ((inverseAdjoint (C k)).prodCongr (T k) (e'.symm (e' (ξ,y)))) = _
      rw [e'.symm_apply_apply]
      rfl
    rw [hB, hB, hB, hB, commute_inverseAdjoint _ _ hc ξ, ht y]
  obtain ⟨H, hH⟩ := ArchimedeanPartialFourier.schwartz_partialFourier p q
  obtain ⟨archEquiv, hJ⟩ := archimedeanSchwartzBruhat_equiv (F := K)
  let transform := (archEquiv.symm.trans ((schwartzChangeVariable ℂ e).trans H)).trans (schwartzChangeVariable ℂ e'.symm)
  have htrans (i) (f : ArchCoeff) (x : V) :
      transform (ordinaryUnitCoefficientAction K S₀ η (u i) f) x = z i * transform f (B i x) := by
    have h := model_transform K S₀ η (u i) e e' H hH archEquiv hJ (C i) (T i)
      (fun x y ↦ mixedBlockAction_image e hL hR (a i).val x y) f x
    have hd : |(C i).toLinearMap.det|⁻¹ = κ i := (hdata i).2.1
    rw [hd] at h
    exact h
  have hz (i : Fin unitRank) : ‖z i‖ = κ i := by
    have hpos : 0 ≤ κ i := (hdata i).2.2.2.1.le
    rw [show z i = (η (finiteUnit(u i)) : ℂ) * (κ i : ℂ) from rfl, norm_mul,
      Circle.norm_coe, one_mul, Complex.norm_real, Real.norm_of_nonneg hpos]
  let m : OrdinaryUnitContractionModel K S₀ η := {
    basis := b
    unit := u
    lift_basis := hu
    common_chamber := hchamber
    transform := transform
    dilation := B
    scalar := z
    commute := hcomm
    contracting := fun i ↦ (hdata i).1
    norm_scalar := fun i ↦ by
      rw [hz i, show |(B i).toLinearMap.det| = κ i ^ 2 from (hdata i).2.2.1,
        Real.sqrt_sq (hdata i).2.2.2.1.le]
    norm_scalar_lt_one := fun i ↦ (hz i).trans_lt (hdata i).2.2.2.2
    intertwine := htrans
  }
  refine ⟨m, ⟨p,q,e,e',fun x y ↦ (hm x y).trans (Finset.sum_congr rfl ?_),he,
    fun i v ↦ ⟨fun hv y ↦ ?_, fun hv x ↦ ?_⟩, ?_, fun _ ↦ rfl⟩, model_difference_range_closed K S₀ η hr m⟩
  · intro v _
    rw [← normAtPlace_adele, RingEquiv.apply_symm_apply]
  · have hvs : v ∈ s := by
      by_contra h
      exact (not_lt_of_gt (hplus i v h)) hv
    apply norm_eq_zero.mp
    rw [← normAtPlace_adele, RingEquiv.apply_symm_apply]
    exact hR v hvs y
  · have hvs : v ∉ s := fun h ↦ (not_lt_of_gt (hminus i v h)) hv
    apply norm_eq_zero.mp
    rw [← normAtPlace_adele, RingEquiv.apply_symm_apply]
    exact hL v hvs x
  · intro f ξ y
    change H (schwartzChangeVariable ℂ e (archEquiv.symm f)) (e'.symm (e' (ξ,y))) = _
    rw [e'.symm_apply_apply, hH]
    apply congrArg (fun k : E(p) → ℂ ↦ FourierTransform.fourier k ξ)
    funext x
    have hg := hJ (archEquiv.symm f) (mixedPoint(e,x,y))
    rw [archEquiv.apply_symm_apply, RingEquiv.apply_symm_apply] at hg
    exact hg.symm

end Model

end ArchimedeanBlocks

/-- Paper: Remark 6.2.1.4, p. 292. In ordinary rank at least two one can choose
free generators with common partial Fourier coordinates and closed individual
difference ranges on each Archimedean coefficient space. -/
theorem exists_ordinaryUnitContractionModel (η : Characters) (hr : 2 ≤ rankF) :
    ∃ m : OrdinaryUnitContractionModel F S η, m.HasPartialFourierCoordinates F S ∧ ∀ i,
      IsClosed ((LinearMap.id - ordinaryUnitCoefficientAction F S η (m.unit i)).range :
        Set Coeff) := by
  exact ArchimedeanBlocks.exists_ordinaryUnitContractionModel_checked F S η hr

/-- The coefficient action is a representation by continuous linear maps. -/
private theorem exists_ordinaryUnitCoefficientRepresentation (η : Characters) :
    ∃ ρ : (𝓞 F)ˣ →* (Coeff →L[ℂ] Coeff), ∀ u,
      (ρ u).toLinearMap = ordinaryUnitCoefficientAction F S η u := by
  let finiteUnits : (𝓞 F)ˣ →* ((v : S) → (Ufin(v.val)).units) :=
    MonoidHom.pi fun v ↦ (Ufin(v.val)).unitsEquivUnitsType.symm.toMonoidHom.comp
      (Units.map (algebraMap (𝓞 F) (v.val.adicCompletionIntegers F)).toMonoidHom)
  let : T2Space (InfiniteAdeleRing F) :=
    inferInstanceAs (T2Space ((v : InfinitePlace F) → v.Completion))
  let : LocallyCompactSpace (InfiniteAdeleRing F) := InfiniteAdeleRing.locallyCompactSpace F
  let translate (u : (𝓞 F)ˣ) : Coeff →L[ℂ] Coeff :=
    ⟨unitTranslateEnd (arch(u)), continuous_unitTranslate (arch(u))⟩
  refine ⟨{
    toFun := fun u ↦ (η (finiteUnits u) : ℂ) • translate u
    map_one' := ?_
    map_mul' := ?_
  }, fun _ ↦ rfl⟩
  · apply ContinuousLinearMap.ext
    intro f
    change ((η (finiteUnits 1) : ℂ) • unitTranslateEnd (arch(1))) f = f
    rw [map_one finiteUnits, map_one η, Circle.coe_one, one_smul, map_one, map_one]
    rfl
  · intro u v
    apply ContinuousLinearMap.ext
    intro f
    change ((η (finiteUnits (u * v)) : ℂ) • unitTranslateEnd (arch(u * v))) f =
      (((η (finiteUnits u) : ℂ) • unitTranslateEnd (arch(u))) *
        ((η (finiteUnits v) : ℂ) • unitTranslateEnd (arch(v)))) f
    rw [map_mul finiteUnits, map_mul η, Circle.coe_mul, map_mul, map_mul,
      Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]

/-- Lifts of the quotient basis, together with torsion, generate the ordinary unit group. -/
private theorem ordinaryUnitLifts_closure {η : Characters} (m : OrdinaryUnitContractionModel F S η) :
    Subgroup.closure (Set.range m.unit ∪
      Set.range (Subtype.val : NumberField.Units.torsion F → (𝓞 F)ˣ)) = ⊤ := by
  classical
  let N := NumberField.Units.torsion F
  let U := Subgroup.closure (Set.range m.unit ∪ Set.range (Subtype.val : N → (𝓞 F)ˣ))
  let q := QuotientGroup.mk' N
  apply top_unique
  intro γ _
  let k (i : Fin rankF) := m.basis.repr (Additive.ofMul (q γ)) i
  let w := ∏ i, m.unit i ^ k i
  have hqw : q w = q γ := by
    apply Additive.ofMul.injective
    rw [show q w = ∏ i, q (m.unit i) ^ k i by simp only [w, map_prod, map_zpow]]
    change (∑ i, k i • Additive.ofMul (q (m.unit i))) = Additive.ofMul (q γ)
    have hb (i : Fin rankF) : Additive.ofMul (q (m.unit i)) = m.basis i := m.lift_basis i
    simp_rw [hb]
    exact m.basis.sum_repr _
  have hw : w ∈ U :=
    U.prod_mem fun i _ ↦ U.zpow_mem (Subgroup.subset_closure (Or.inl ⟨i, rfl⟩)) _
  have ht : γ * w⁻¹ ∈ N := by
    rw [show N = q.ker from (QuotientGroup.ker_mk' N).symm, MonoidHom.mem_ker,
      map_mul, map_inv, hqw, mul_inv_cancel]
  have hU : γ * w⁻¹ ∈ U := Subgroup.subset_closure (Or.inr ⟨⟨_, ht⟩, rfl⟩)
  simpa only [mul_assoc, inv_mul_cancel, mul_one] using U.mul_mem hU hw

section AverageDifferenceQuotient

variable {G₀ X Y I : Type*} [CommGroup G₀]
  [AddCommGroup X] [Module ℂ X] [TopologicalSpace X] [ContinuousAdd X] [ContinuousConstSMul ℂ X]
  [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]

local notation "diff(" ρ ", " g ")" => (LinearMap.id - ((ρ g) : _ →L[ℂ] _).toLinearMap).range
local notation "fix(" ρ ", " N ")" => (⨅ t : N,
  LinearMap.ker (LinearMap.id - ((ρ t.val) : _ →L[ℂ] _).toLinearMap))

/-- The finite subgroup average projects to the fixed space, commutes with the action,
and changes a vector by a finite sum of subgroup differences. -/
private theorem exists_finiteSubgroupAverage (ρ : G₀ →* (X →L[ℂ] X)) (N : Subgroup G₀)
    [Fintype N] :
    ∃ P : X →L[ℂ] X,
      (∀ x, P x ∈ fix(ρ, N)) ∧ (∀ x ∈ fix(ρ, N), P x = x) ∧
      (∀ g x, P (ρ g x) = ρ g (P x)) ∧ ∀ x, x - P x ∈ ⨆ t : N, diff(ρ, t.val) := by
  let c : ℂ := (Fintype.card N : ℂ)⁻¹
  let P : X →L[ℂ] X := c • ∑ t : N, ρ t.val
  have hP (x : X) : P x = c • ∑ t : N, ρ t.val x := by
    simp only [P, smul_apply, sum_apply]
  have hconst (x : X) : c • (∑ _ : N, x) = x := by
    have hcard : (Fintype.card N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    simp [c, hcard]
  refine ⟨P, ?_, ?_, ?_, ?_⟩
  · intro x
    rw [Submodule.mem_iInf]
    intro t
    change P x - ρ t.val (P x) = 0
    rw [sub_eq_zero, hP, map_smul, map_sum]
    congr 1
    symm
    simpa only [Equiv.coe_mulLeft, Subgroup.coe_mul, map_mul, mul_apply_eq_comp] using
      Equiv.sum_comp (Equiv.mulLeft t) (fun s : N ↦ ρ s.val x)
  · intro x hx
    have h (t : N) : x = ρ t.val x :=
      sub_eq_zero.mp (LinearMap.mem_ker.mp (((Submodule.mem_iInf _).mp hx) t))
    rw [hP]
    simpa only [← h] using hconst x
  · intro g x
    rw [hP, hP, map_smul, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul, mul_comm]
  · intro x
    have he : x - P x = c • ∑ t : N, (x - ρ t.val x) := by
      rw [hP, Finset.sum_sub_distrib, smul_sub, hconst]
    rw [he]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun t _ ↦ ?_)
    exact Submodule.mem_iSup_of_mem t ⟨x, rfl⟩

/-- Telescoping a word reduces its difference to differences for the generating set. -/
private theorem differenceSpan_eq_of_generators (ρ : G₀ →* (X →L[ℂ] X)) (N : Subgroup G₀)
    (g : I → G₀) (hgen : Subgroup.closure (Set.range g ∪ Set.range (Subtype.val : N → G₀)) = ⊤) :
    (⨆ γ, diff(ρ, γ)) = (⨆ t : N, diff(ρ, t.val)) ⊔ (⨆ i, diff(ρ, g i)) := by
  let T := ⨆ t : N, diff(ρ, t.val)
  let U := ⨆ i, diff(ρ, g i)
  let V := T ⊔ U
  let trivialAction : Subgroup G₀ := {
    carrier := {a | ∀ x, x - ρ a x ∈ V}
    one_mem' := by
      intro x
      rw [map_one, show (1 : X →L[ℂ] X) x = x from rfl, sub_self]
      exact V.zero_mem
    mul_mem' := by
      intro a b ha hb x
      change x - ρ (a * b) x ∈ V
      rw [map_mul, mul_apply_eq_comp, ← sub_add_sub_cancel x (ρ b x)]
      exact V.add_mem (hb x) (ha (ρ b x))
    inv_mem' := by
      intro a ha x
      have he : ρ a (ρ a⁻¹ x) = x := by
        rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one]
        rfl
      change x - ρ a⁻¹ x ∈ V
      simpa only [he, neg_sub] using V.neg_mem (ha (ρ a⁻¹ x))
  }
  have htop : ⊤ ≤ trivialAction := by
    rw [← hgen]
    refine (Subgroup.closure_le (K := trivialAction)).mpr ?_
    rintro a (⟨i, rfl⟩ | ⟨t, rfl⟩) x
    · have hx : x - ρ (g i) x ∈ diff(ρ, g i) := ⟨x, rfl⟩
      have hu : x - ρ (g i) x ∈ U := Submodule.mem_iSup_of_mem i hx
      exact Submodule.mem_sup_right (S := T) hu
    · have hx : x - ρ t.val x ∈ diff(ρ, t.val) := ⟨x, rfl⟩
      have ht : x - ρ t.val x ∈ T := Submodule.mem_iSup_of_mem t hx
      exact Submodule.mem_sup_left (T := U) ht
  refine le_antisymm (iSup_le fun γ ↦ ?_)
    (sup_le (iSup_le fun t ↦ le_iSup (fun γ ↦ diff(ρ, γ)) t.val)
      (iSup_le fun i ↦ le_iSup (fun γ ↦ diff(ρ, γ)) (g i)))
  rintro _ ⟨x, rfl⟩
  exact (show ∀ x, x - ρ γ x ∈ V from htop (Subgroup.mem_top γ)) x

/-- Closedness passes across the first difference quotient after averaging, since the
combined map has a continuous section and sends the full sum onto the remaining sum. -/
private theorem exists_closedDifferenceReduction (ρ : G₀ →* (X →L[ℂ] X))
    (N : Subgroup G₀) [Fintype N] (g : I → G₀) (i₀ : I)
    (hgen : Subgroup.closure (Set.range g ∪ Set.range (Subtype.val : N → G₀)) = ⊤)
    (q : X →L[ℂ] Y) (s : Y →L[ℂ] X) (hs : ∀ y, q (s y) = y)
    (hk : q.ker = diff(ρ, g i₀)) (a : I → (Y →L[ℂ] Y))
    (ha : ∀ i x, a i (q x) = q (ρ (g i) x)) :
    let T := fix(ρ, N)
    let Z := T.map q.toLinearMap
    ∃ (lift : Z →L[ℂ] T) (A : I → (Z →L[ℂ] Z)),
      (∀ u, q (lift u).val = u.val) ∧
      (∀ i u, (A i u).val = a i u.val) ∧
      (IsClosed (((⨆ γ, diff(ρ, γ)) : Submodule ℂ X) : Set X) ↔
        IsClosed (((⨆ i : {i : I // i ≠ i₀}, (LinearMap.id - (A i.val).toLinearMap).range :
          Submodule ℂ Z)) : Set Z)) := by
  intro T Z
  obtain ⟨P, hPmem, hPfixed, hPcomm, hPdiff⟩ := exists_finiteSubgroupAverage ρ N
  have hpker {x : X} (hx : x ∈ q.ker) : P x ∈ q.ker := by
    rw [hk] at hx ⊢
    obtain ⟨y, rfl⟩ := hx
    refine ⟨P y, ?_⟩
    change P y - ρ (g i₀) (P y) = P (y - ρ (g i₀) y)
    rw [map_sub, hPcomm]
  let p : X →L[ℂ] T := P.codRestrict T hPmem
  let lift : Z →L[ℂ] T := p.comp (s.comp Z.subtypeL)
  have hlift (u : Z) : q (lift u).val = u.val := by
    obtain ⟨x, hx, hxq⟩ := u.property
    have hzero : s u.val - x ∈ q.ker := by
      change q (s u.val - x) = 0
      rw [map_sub, hs, show q x = u.val from hxq, sub_self]
    have h := hpker hzero
    change q (P (s u.val - x)) = 0 at h
    rw [map_sub, map_sub, hPfixed x hx, show q x = u.val from hxq, sub_eq_zero] at h
    exact h
  have hstable (γ : G₀) {x : X} (hx : x ∈ T) : ρ γ x ∈ T := by
    have h := hPmem (ρ γ x)
    rwa [hPcomm, hPfixed x hx] at h
  let A (i : I) : Z →L[ℂ] Z := ((a i).comp Z.subtypeL).codRestrict Z (fun u ↦ by
    obtain ⟨x, hx, hxq⟩ := u.property
    change a i u.val ∈ Z
    rw [← show q x = u.val from hxq, ha]
    exact ⟨ρ (g i) x, hstable (g i) hx, rfl⟩)
  refine ⟨lift, A, hlift, fun _ _ ↦ rfl, ?_⟩
  let R : X →L[ℂ] Z := (q.comp P).codRestrict Z fun x ↦ ⟨P x, hPmem x, rfl⟩
  let sectionMap := T.subtypeL.comp lift
  have hJ : RightInverse sectionMap R := by
    intro u
    apply Subtype.ext
    change q (P (lift u).val) = u.val
    rw [hPfixed _ (lift u).property, hlift]
  let V := ⨆ γ, diff(ρ, γ)
  let W := ⨆ i : {i : I // i ≠ i₀}, (LinearMap.id - (A i.val).toLinearMap).range
  have hker : R.ker ≤ V := by
    intro x hx
    have hx' : P x ∈ q.ker := by
      change q (P x) = 0
      exact congrArg Subtype.val (show R x = 0 from hx)
    have hle : (⨆ t : N, diff(ρ, t.val)) ≤ V :=
      iSup_le fun t : N ↦ le_iSup (fun γ ↦ diff(ρ, γ)) t.val
    have hdiff : x - P x ∈ V := hle (hPdiff x)
    have havg : P x ∈ V :=
      Submodule.mem_iSup_of_mem (g i₀) (hk ▸ hx')
    rw [← sub_add_cancel x (P x)]
    exact V.add_mem hdiff havg
  have hRt (t : N) (x : X) : R (x - ρ t.val x) = 0 := by
    apply Subtype.ext
    change q (P (x - ρ t.val x)) = 0
    have hf : P x = ρ t.val (P x) :=
      sub_eq_zero.mp (LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp (hPmem x) t))
    rw [map_sub, hPcomm, ← hf, sub_self, map_zero]
  have hRg (i : I) (x : X) : R (x - ρ (g i) x) = R x - A i (R x) := by
    apply Subtype.ext
    change q (P (x - ρ (g i) x)) = q (P x) - a i (q (P x))
    rw [map_sub, map_sub, hPcomm, ha]
  have hmap : V.map R.toLinearMap = W := by
    have ht (t : N) : (diff(ρ, t.val)).map R.toLinearMap = ⊥ := by
      apply le_antisymm ?_ bot_le
      rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
      change R (x - ρ t.val x) ∈ (⊥ : Submodule ℂ Z)
      rw [hRt]
      exact Submodule.zero_mem _
    have hg (i : I) :
        (diff(ρ, g i)).map R.toLinearMap = (LinearMap.id - (A i).toLinearMap).range := by
      ext u
      constructor
      · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
        exact ⟨R x, (hRg i x).symm⟩
      · rintro ⟨v, rfl⟩
        obtain ⟨x, rfl⟩ := hJ.surjective v
        exact ⟨x - ρ (g i) x, ⟨x, rfl⟩, hRg i x⟩
    have hfirst : (diff(ρ, g i₀)).map R.toLinearMap = ⊥ := by
      apply le_antisymm ?_ bot_le
      rintro _ ⟨y, hy, rfl⟩
      have hz : R y = 0 := by
        apply Subtype.ext
        exact LinearMap.mem_ker.mp (hpker (hk.symm ▸ hy))
      change R y ∈ (⊥ : Submodule ℂ Z)
      rw [hz]
      exact Submodule.zero_mem _
    change (⨆ γ, diff(ρ, γ)).map R.toLinearMap = W
    rw [differenceSpan_eq_of_generators ρ N g hgen, Submodule.map_sup,
      Submodule.map_iSup, Submodule.map_iSup]
    simp only [ht, iSup_const, bot_sup_eq]
    rw [iSup_split_single _ i₀, hfirst, bot_sup_eq]
    simp only [W, hg, iSup_subtype]
  have hpre : W.comap R.toLinearMap = V := hmap ▸ Submodule.comap_map_eq_self hker
  change IsClosed (V : Set X) ↔ IsClosed (W : Set Z)
  constructor
  · intro hV
    have he : sectionMap ⁻¹' (V : Set X) = (W : Set Z) := by
      ext u
      change sectionMap u ∈ V ↔ u ∈ W
      rw [← hpre]
      change R (sectionMap u) ∈ W ↔ u ∈ W
      rw [hJ]
    rw [← he]
    exact hV.preimage sectionMap.continuous
  · intro hW
    rw [← hpre]
    exact hW.preimage R.continuous

end AverageDifferenceQuotient

/-- Paper: Remark 6.2.1.4, p. 292. After taking the first difference, the remaining
generators act on equivariant functions by their scalar dilations. Averaging over
torsion restricts the quotient to the corresponding coefficient type, where the
remaining difference ranges test closedness of the full ordinary-unit span. -/
theorem ordinaryUnitDifferenceSpan_isClosed_iff (η : Characters)
    (hr : 2 ≤ rankF) (m : OrdinaryUnitContractionModel F S η) (i₀ : Fin rankF) :
    let B := m.dilation i₀
    let z := m.scalar i₀
    let Q := DilationEquivariantSmooth B z
    let fixed := ⨅ ζ : NumberField.Units.torsion F,
      LinearMap.ker (LinearMap.id - ordinaryUnitCoefficientAction F S η ζ.val)
    ∃ q : Coeff →L[ℂ] Q,
      (∀ (f : Coeff) (x : punctured),
        HasSum (fun n : ℤ ↦ z ^ n * m.transform f ((B ^ n) x.val)) (q f x)) ∧
      let Z := fixed.map q.toLinearMap
      (∃ lift : Z →L[ℂ] fixed, ∀ u, q (lift u).val = u.val) ∧
      ∃ A : Fin rankF → (Z →L[ℂ] Z),
        (∀ i (u : Z) (x : punctured), (A i u).val x =
          m.scalar i * u.val (movePt(m.dilation i, x))) ∧
        (IsClosed (((⨆ γ : (𝓞 F)ˣ, (LinearMap.id - ordinaryUnitCoefficientAction F S η γ).range :
            Submodule ℂ Coeff)) : Set Coeff) ↔
          IsClosed (((⨆ i : {i : Fin rankF // i ≠ i₀}, (LinearMap.id - (A i.val).toLinearMap).range :
            Submodule ℂ Z)) : Set Z)) := by
  classical
  intro B z Q fixed
  let W := (LinearMap.id - (dilate(B, z)).toLinearMap).range
  obtain ⟨e, hsum, ⟨_, s, _, _, hs⟩, haction⟩ := dilationDifference_quotient_equiv F S η hr m i₀
  choose a ha hcomm using haction
  let q : Coeff →L[ℂ] Q := e.toContinuousLinearMap.comp (W.mkQL.comp m.transform.toContinuousLinearMap)
  let lift : Q →L[ℂ] Coeff := m.transform.symm.toContinuousLinearMap.comp s
  have hq (f : Coeff) : q f = e (W.mkQ (m.transform f)) := rfl
  have hsplit (u : Q) : q (lift u) = u := by
    rw [hq, show m.transform (lift u) = m.transform (m.transform.symm (s u)) from rfl,
      m.transform.apply_symm_apply]
    exact hs u
  obtain ⟨ρ, hρ⟩ := exists_ordinaryUnitCoefficientRepresentation F S η
  have htrans (i) (f : Coeff) :
      m.transform (ρ (m.unit i) f) = (dilate(m.dilation i, m.scalar i)) (m.transform f) := by
    apply SchwartzMap.ext
    intro x
    change m.transform ((ρ (m.unit i)).toLinearMap f) x = m.scalar i * m.transform f (m.dilation i x)
    rw [hρ, m.intertwine]
  have hker : q.ker = (LinearMap.id - (ρ (m.unit i₀)).toLinearMap).range := by
    have hdiff (f : Coeff) :
        m.transform (f - ρ (m.unit i₀) f) =
          (LinearMap.id - (dilate(B, z)).toLinearMap : Sch(V∞) →ₗ[ℂ] Sch(V∞)) (m.transform f) := by
      rw [map_sub, htrans]
      rfl
    ext f
    change q f = 0 ↔ f ∈ (LinearMap.id - (ρ (m.unit i₀)).toLinearMap).range
    rw [hq, ← e.map_zero, e.injective.eq_iff, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    constructor
    · rintro ⟨g, hg⟩
      obtain ⟨u, rfl⟩ := m.transform.surjective g
      exact ⟨u, m.transform.injective ((hdiff u).trans hg)⟩
    · rintro ⟨g, rfl⟩
      exact ⟨m.transform g, (hdiff g).symm⟩
  have hqa (i) (f : Coeff) : a i (q f) = q (ρ (m.unit i) f) := by
    rw [hq, hq, htrans]
    exact hcomm i (m.transform f)
  let N := NumberField.Units.torsion F
  let : Fintype N := Fintype.ofFinite _
  have h := exists_closedDifferenceReduction ρ N m.unit i₀ (ordinaryUnitLifts_closure F S m)
    q lift hsplit hker a hqa
  have hfixed : fixed = ⨅ t : N, LinearMap.ker (LinearMap.id - (ρ t.val).toLinearMap) := by
    change (⨅ t : N, LinearMap.ker (LinearMap.id - ordinaryUnitCoefficientAction F S η t.val)) = _
    simp only [hρ]
  refine ⟨q, fun f x ↦ hsum (m.transform f) x, ?_⟩
  rw [hfixed]
  obtain ⟨l, A, hl, hA, hc⟩ := h
  refine ⟨⟨l, hl⟩, A, fun i u x ↦ ?_, ?_⟩
  · exact (congrArg (fun v : Q ↦ v x) (hA i u)).trans (ha i u.val x)
  · simpa only [hρ] using hc

end HigherRank

section OrbitTelescoping

open Function Set Topology

variable {H X : Type*} [Group H] [AddCommGroup X] [Module ℂ X]
  [UniformSpace X] [IsUniformAddGroup X]

/-- The terms of a telescoping word, grouped by its letters. -/
private def wordPrimitive {I : Type*} [DecidableEq I] (gen : I → H) (A : H →* (X →L[ℂ] X))
    (i : I) (x : X) : List I → X
  | [] => 0
  | j :: w => (if i = j then A ((w.map gen).prod) x else 0) + wordPrimitive gen A i x w

private theorem wordPrimitive_sum {I : Type*} [Fintype I] [DecidableEq I]
    (gen : I → H) (A : H →* (X →L[ℂ] X)) (x : X) (w : List I) :
    (∑ i, (A (gen i) (wordPrimitive gen A i x w) - wordPrimitive gen A i x w)) =
      A ((w.map gen).prod) x - x := by
  induction w with
  | nil => simp [wordPrimitive]
  | cons j w ih =>
    simp only [wordPrimitive, map_add, add_sub_add_comm, Finset.sum_add_distrib, ih,
      List.map_cons, List.prod_cons, map_mul, mul_apply_eq_comp]
    have he : ∀ i, A (gen i) (if i = j then A ((w.map gen).prod) x else 0) -
        (if i = j then A ((w.map gen).prod) x else 0) =
        if i = j then A (gen j) (A ((w.map gen).prod) x) - A ((w.map gen).prod) x else 0 := by
      intro i
      split_ifs with h
      · rw [h]
      · rw [map_zero, sub_zero]
    simp only [he, Finset.sum_ite_eq', Finset.mem_univ, ite_true, sub_add_sub_cancel]

private theorem wordPrimitive_seminorm {I : Type*} [DecidableEq I]
    (gen : I → H) (A : H →* (X →L[ℂ] X)) (p : Seminorm ℂ X) (i : I) (x : X)
    (w : List I) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ v : List I, v.IsSuffix w → p (A ((v.map gen).prod) x) ≤ C) :
    p (wordPrimitive gen A i x w) ≤ w.length * C := by
  induction w with
  | nil => simp [wordPrimitive]
  | cons j w ih =>
    have ht : w.IsSuffix (j :: w) := ⟨[j], rfl⟩
    have hh := ih (fun v hv ↦ h v (hv.trans ht))
    rw [wordPrimitive]
    calc
      _ ≤ p (if i = j then A ((w.map gen).prod) x else 0) + p (wordPrimitive gen A i x w) :=
        map_add_le_add _ _ _
      _ ≤ C + w.length * C := by
        refine add_le_add ?_ hh
        split_ifs
        · exact h w ht
        · rwa [map_zero]
      _ = _ := by rw [List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]

/-- Summing the primitives for each letter of the finite alphabet gives one difference per letter. -/
private theorem orbitDifference_tsum_mem_span
    [CompleteSpace X] [T2Space X]
    {ι I : Type*} [Fintype I] [DecidableEq I]
    (p : SeminormFamily ℂ X ι) (hp : WithSeminorms p)
    (gen : I → H) (A : H →* (X →L[ℂ] X))
    (w : H → List I) (hw : ∀ γ, ((w γ).map gen).prod = γ) (c : H → X)
    (hbound : ∀ j, ∃ b : H → ℝ, Summable b ∧
      (∀ γ, 0 ≤ b γ) ∧ ∀ γ (v : List I), v.IsSuffix (w γ) → (w γ).length * p j (A ((v.map gen).prod) (c γ)) ≤ b γ) :
    ∃ z ∈ Submodule.span ℂ (range fun a : H × X ↦ a.2 - A a.1 a.2),
      HasSum (fun γ ↦ A γ (c γ) - c γ) z := by
  classical
  let d (i : I) (γ : H) := wordPrimitive gen A i (c γ) (w γ)
  have hsum : ∀ i, Summable (d i) := by
    intro i
    apply summable_of_summable_seminorms hp
    intro j
    obtain ⟨b, hb, hb₀, h⟩ := hbound j
    refine Summable.of_nonneg_of_le (fun γ ↦ apply_nonneg _ _) (fun γ ↦ ?_) hb
    by_cases hw₀ : (w γ).length = 0
    · simpa [d, List.length_eq_zero_iff.mp hw₀, wordPrimitive] using hb₀ γ
    · have hp₀ : (0 : ℝ) < (w γ).length := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hw₀)
      have hle := wordPrimitive_seminorm gen A (p j) i (c γ) (w γ)
        (div_nonneg (hb₀ γ) hp₀.le) (fun v hv ↦ (le_div_iff₀' hp₀).mpr (h γ v hv))
      exact hle.trans_eq (mul_div_cancel₀ _ hp₀.ne')
  let primitiveSum (i : I) := ∑' γ, d i γ
  refine ⟨∑ i, (A (gen i) (primitiveSum i) - primitiveSum i), ?_, ?_⟩
  · apply Submodule.sum_mem
    intro i _
    have h : primitiveSum i - A (gen i) (primitiveSum i) ∈ Submodule.span ℂ (range fun a : H × X ↦ a.2 - A a.1 a.2) :=
      Submodule.subset_span (mem_range_self (gen i, primitiveSum i))
    simpa only [neg_sub] using Submodule.neg_mem _ h
  · have hi (i : I) : HasSum (fun γ ↦ A (gen i) (d i γ) - d i γ) (A (gen i) (primitiveSum i) - primitiveSum i) :=
      ((A (gen i)).hasSum (hsum i).hasSum).sub (hsum i).hasSum
    refine (hasSum_sum fun i (_ : i ∈ (Finset.univ : Finset I)) ↦ hi i).congr_fun fun γ ↦ ?_
    exact ((wordPrimitive_sum gen A (c γ) (w γ)).trans (by rw [hw])).symm

end OrbitTelescoping

section LocalizedSchwartzDilation

open Function Set Topology
open scoped ContDiff

private def unitMulEquiv {V : Type*} [NormedCommRing V] [NormedAlgebra ℝ V]
    (u : Vˣ) : V ≃L[ℝ] V :=
  { toLinearEquiv :=
      { (ContinuousLinearMap.mul ℝ V u.val).toLinearMap with
        invFun := fun x ↦ u.inv * x
        left_inv := fun x ↦ u.inv_mul_cancel_left x
        right_inv := fun x ↦ u.mul_inv_cancel_left x }
    continuous_toFun := (ContinuousLinearMap.mul ℝ V u.val).continuous
    continuous_invFun := continuous_const.mul continuous_id }

private theorem unitMulEquiv_opNorm_le {V : Type*} [NormedCommRing V] [NormedAlgebra ℝ V]
    (u : Vˣ) : ‖(unitMulEquiv u).toContinuousLinearMap‖ ≤ ‖u.val‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (norm_mul_le _)

private theorem derivative_scaled_le {V : Type*} [NormedCommRing V] [NormedAlgebra ℝ V]
    (u : Vˣ) (f : SchwartzMap V ℂ) (x : Vˣ) (k n : ℕ) {R : ℝ} (hR : ‖x.inv‖ ≤ R) :
    ‖u.val‖ ^ k * ‖iteratedFDeriv ℝ n (fun t ↦ f (u.val * t)) x.val‖ ≤
      R ^ k * ‖u.val‖ ^ n * SchwartzMap.seminorm ℂ k n f := by
  have hx : ‖u.val‖ ≤ ‖u.val * x.val‖ * R := by
    calc
      _ = ‖(u.val * x.val) * x.inv‖ := by simp [mul_assoc]
      _ ≤ _ := (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hR (norm_nonneg _))
  have hR₀ : 0 ≤ R := (norm_nonneg _).trans hR
  let A := (unitMulEquiv u).toContinuousLinearMap
  have hd : ‖iteratedFDeriv ℝ n (f ∘ A) x.val‖ ≤
      ‖iteratedFDeriv ℝ n f (u.val * x.val)‖ * ‖u.val‖ ^ n := by
    rw [A.iteratedFDeriv_comp_right (f.smooth n) x.val (by simp)]
    exact (ContinuousMultilinearMap.norm_compContinuousLinearMap_le
      (iteratedFDeriv ℝ n f (A x.val)) (fun _ ↦ A)).trans
        (mul_le_mul_of_nonneg_left (by
          rw [Finset.prod_const, Finset.card_fin]
          exact pow_le_pow_left₀ (norm_nonneg _) (unitMulEquiv_opNorm_le u) n) (norm_nonneg _))
  calc
    _ ≤ (‖u.val * x.val‖ * R) ^ k *
        (‖iteratedFDeriv ℝ n f (u.val * x.val)‖ * ‖u.val‖ ^ n) :=
      mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hx _) hd (norm_nonneg _) (by positivity)
    _ = R ^ k * ‖u.val‖ ^ n *
        (‖u.val * x.val‖ ^ k * ‖iteratedFDeriv ℝ n f (u.val * x.val)‖) := by
      rw [mul_pow]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (f.le_seminorm ℂ k n _) (by positivity)

private def localizedDilation {V : Type*} [NormedCommRing V] [NormedAlgebra ℝ V]
    (β f : SchwartzMap V ℂ) (u : Vˣ) : SchwartzMap V ℂ :=
  SchwartzMap.smulLeftCLM ℂ β
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (unitMulEquiv u) f)

private theorem localizedDilation_apply {V : Type*} [NormedCommRing V] [NormedAlgebra ℝ V]
    (β f : SchwartzMap V ℂ) (u : Vˣ) (x : V) :
    localizedDilation β f u x = β x * f (u.val * x) :=
  SchwartzMap.smulLeftCLM_apply_apply β.hasTemperateGrowth _ x

/-- On a compact set of units, every derivative of a localized dilation decays rapidly
in the norm of the translating unit. -/
private theorem localizedDilation_seminorm {V : Type*} [NormedCommRing V] [NormedAlgebra ℝ V]
    (β f : SchwartzMap V ℂ) (k n N : ℕ) {R : ℝ} (hR : 0 ≤ R)
    (hβ : ∀ x ∈ tsupport (β : V → ℂ), ∃ y : Vˣ, y.val = x ∧ ‖y.inv‖ ≤ R) :
    ∃ C ≥ (0 : ℝ), ∀ u : Vˣ, 1 ≤ ‖u.val‖ →
      SchwartzMap.seminorm ℂ k n (localizedDilation β f u) ≤ C * ‖u.val‖ ^ n / ‖u.val‖ ^ N := by
  let C := ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * SchwartzMap.seminorm ℂ k i β *
    (R ^ N * SchwartzMap.seminorm ℂ N (n - i) f)
  refine ⟨C, by dsimp [C]; positivity, fun u hu ↦ ?_⟩
  have huPos : 0 < ‖u.val‖ := zero_lt_one.trans_le hu
  apply SchwartzMap.seminorm_le_bound _ _ _ _ (by dsimp [C]; positivity)
  intro x
  have he : (localizedDilation β f u : V → ℂ) = fun x ↦ β x * f (u.val * x) :=
    funext (localizedDilation_apply β f u)
  rw [he]
  apply (le_div_iff₀ (pow_pos huPos _)).mpr
  have hd : ContDiff ℝ (∞ : ℕ∞ω) (fun x ↦ f (u.val * x)) :=
    (f.smooth _).comp (unitMulEquiv u).contDiff
  calc
    _ ≤ ‖x‖ ^ k * (∑ i ∈ Finset.range (n + 1),
          (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i β x‖ *
          ‖iteratedFDeriv ℝ (n - i) (fun y ↦ f (u.val * y)) x‖) * ‖u.val‖ ^ N :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (norm_iteratedFDeriv_mul_le (β.smooth _) hd x (by simp)) (by positivity)) (by positivity)
    _ = ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
        (‖x‖ ^ k * ‖iteratedFDeriv ℝ i β x‖) *
        (‖u.val‖ ^ N * ‖iteratedFDeriv ℝ (n - i) (fun y ↦ f (u.val * y)) x‖) := by
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl (fun _ _ ↦ by ring)
    _ ≤ C * ‖u.val‖ ^ n := by
      dsimp only [C]
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      by_cases hx : x ∈ tsupport (β : V → ℂ)
      · obtain ⟨y, rfl, hy⟩ := hβ x hx
        have h := derivative_scaled_le u f y N (n - i) hy
        have hi : ‖u.val‖ ^ (n - i) ≤ ‖u.val‖ ^ n := pow_le_pow_right₀ hu (Nat.sub_le _ _)
        calc
          _ ≤ (n.choose i : ℝ) * SchwartzMap.seminorm ℂ k i β *
            (R ^ N * ‖u.val‖ ^ (n - i) * SchwartzMap.seminorm ℂ N (n - i) f) := by
              exact mul_le_mul (mul_le_mul_of_nonneg_left (β.le_seminorm ℂ k i _) (by positivity))
                h (by positivity) (by positivity)
          _ ≤ _ := by
            rw [mul_right_comm (R ^ N), ← mul_assoc]
            exact mul_le_mul_of_nonneg_left hi (by positivity)
      · have hzero : iteratedFDeriv ℝ i β x = 0 := notMem_support.mp (fun h ↦ hx (support_iteratedFDeriv_subset i h))
        rw [hzero, norm_zero, mul_zero, mul_zero, zero_mul]
        positivity

end LocalizedSchwartzDilation

section NormBandSeries

open scoped NNReal

variable {V UGroup : Type*} [NormedCommRing V] [NormedAlgebra ℝ V] [Group UGroup]

private def schwartzUnitRep (e : UGroup →* Vˣ) : UGroup →* (SchwartzMap V ℂ →L[ℂ] SchwartzMap V ℂ) where
  toFun γ := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (unitMulEquiv (e γ)⁻¹)
  map_one' := by
    ext f x
    change f (((e 1)⁻¹).val * x) = f x
    rw [map_one, inv_one, Units.val_one, one_mul]
  map_mul' γ δ := by
    ext f x
    change f (((e (γ * δ))⁻¹).val * x) = f (((e δ)⁻¹).val * (((e γ)⁻¹).val * x))
    rw [map_mul e, mul_inv_rev, Units.val_mul, mul_assoc]

private theorem wordProduct_norm_bound {T : Type*} (e : UGroup →* Vˣ) (gen : T → UGroup)
    {R : ℝ} (hR : 1 ≤ R) (hR₁ : ‖(1 : V)‖ ≤ R)
    (hgen : ∀ i, ‖(e (gen i)).val‖ ≤ R ∧ ‖(e (gen i)).inv‖ ≤ R) (w : List T) :
    ‖(e ((w.map gen).prod)).val‖ ≤ R ^ (w.length + 1) ∧
      ‖(e ((w.map gen).prod)).inv‖ ≤ R ^ (w.length + 1) := by
  induction w with
  | nil =>
    simp only [List.map_nil, List.prod_nil, map_one, List.length_nil, zero_add, pow_one]
    exact ⟨hR₁, hR₁⟩
  | cons i w ih =>
    simp only [List.map_cons, List.prod_cons, map_mul, Units.val_mul,
      List.length_cons, pow_succ]
    exact ⟨(norm_mul_le _ _).trans (by
      rw [mul_comm]
      exact mul_le_mul ih.1 (hgen i).1 (norm_nonneg _) (by positivity)),
      (norm_mul_le _ _).trans (mul_le_mul ih.2 (hgen i).2 (norm_nonneg _) (by positivity))⟩

private theorem polynomial_bound_of_log_length {R H lengthCoeff : ℝ} {m l : ℕ}
    (hR : 1 ≤ R) (hH : 1 ≤ H) (hm : lengthCoeff * Real.log R ≤ m)
    (hl : (l : ℝ) ≤ 1 + lengthCoeff * Real.log H) :
    R ^ (l + 1) ≤ R ^ 2 * H ^ m := by
  have hexp {r : ℝ} (hr : 0 < r) (j : ℕ) : r ^ j = Real.exp (Real.log r * j) := by
    rw [mul_comm, Real.exp_nat_mul, Real.exp_log hr]
  rw [hexp (zero_lt_one.trans_le hR) (l + 1), hexp (zero_lt_one.trans_le hR) 2,
    hexp (zero_lt_one.trans_le hH) m, ← Real.exp_add, Real.exp_le_exp]
  push_cast
  calc
    Real.log R * (l + 1) ≤ Real.log R * (1 + lengthCoeff * Real.log H + 1) :=
      mul_le_mul_of_nonneg_left (add_le_add_left hl _) (Real.log_nonneg hR)
    _ = 2 * Real.log R + (lengthCoeff * Real.log R) * Real.log H := by ring
    _ ≤ Real.log R * 2 + Real.log H * (m : ℝ) := by
      linarith [mul_le_mul_of_nonneg_right hm (Real.log_nonneg hH)]

/-- A logarithmic bound on word length makes every intermediate translation cost only
a polynomial in the archimedean norm. The localized Schwartz estimates absorb that cost. -/
private theorem localizedOrbit_summableDifferences
    {T : Type*} [Fintype T] [CompleteSpace (SchwartzMap V ℂ)]
    (e : UGroup →* Vˣ) (gen : T → UGroup) (w : UGroup → List T) (hw : ∀ γ, ((w γ).map gen).prod = γ)
    (β f : SchwartzMap V ℂ)
    (hβ : ∃ R ≥ (0 : ℝ), ∀ x ∈ tsupport (β : V → ℂ), ∃ y : Vˣ, y.val = x ∧ ‖y.inv‖ ≤ R)
    (hH : ∀ γ, 1 ≤ ‖(e γ).val‖) (lengthCoeff : ℝ) (hD : 0 ≤ lengthCoeff)
    (hl : ∀ γ, (w γ).length ≤ 1 + lengthCoeff * Real.log ‖(e γ).val‖)
    (p : ℕ) (hp : Summable fun γ ↦ (‖(e γ).val‖ ^ p)⁻¹) :
    ∃ z ∈ Submodule.span ℂ (Set.range fun a : UGroup × SchwartzMap V ℂ ↦ a.2 - schwartzUnitRep e a.1 a.2),
      HasSum (fun γ ↦ schwartzUnitRep e γ (localizedDilation β f (e γ)) -
        localizedDilation β f (e γ)) z := by
  classical
  apply orbitDifference_tsum_mem_span (schwartzSeminormFamily ℂ V ℂ)
    (schwartz_withSeminorms ℂ V ℂ) gen (schwartzUnitRep e) w hw (fun γ ↦ localizedDilation β f (e γ))
  let H (γ : UGroup) := ‖(e γ).val‖
  let R := max (max 1 ‖(1 : V)‖) (Finset.univ.sup fun i : T ↦
    max ‖(e (gen i)).val‖₊ ‖(e (gen i)).inv‖₊ : ℝ≥0)
  have hR : 1 ≤ R := (le_max_left _ _).trans (le_max_left _ _)
  have hR₁ : ‖(1 : V)‖ ≤ R := (le_max_right _ _).trans (le_max_left _ _)
  have hRgen (i : T) : ‖(e (gen i)).val‖ ≤ R ∧ ‖(e (gen i)).inv‖ ≤ R := by
    have hle := Finset.le_sup (f := fun j : T ↦ max ‖(e (gen j)).val‖₊ ‖(e (gen j)).inv‖₊)
      (Finset.mem_univ i)
    exact ⟨((le_max_left _ _).trans (NNReal.coe_le_coe.mpr hle)).trans (le_max_right _ _),
      ((le_max_right _ _).trans (NNReal.coe_le_coe.mpr hle)).trans (le_max_right _ _)⟩
  obtain ⟨m, hm⟩ := exists_nat_ge (lengthCoeff * Real.log R)
  have hnrm (γ : UGroup) (v : List T) (hv : v.IsSuffix (w γ)) :
      ‖(e ((v.map gen).prod)).val‖ ≤ R ^ 2 * H γ ^ m ∧
        ‖(e ((v.map gen).prod)).inv‖ ≤ R ^ 2 * H γ ^ m := by
    have hlen : (v.length : ℝ) ≤ 1 + lengthCoeff * Real.log (H γ) :=
      (Nat.cast_le.mpr hv.length_le).trans (hl γ)
    have hpoly := polynomial_bound_of_log_length hR (hH γ) hm hlen
    obtain ⟨hval, hinv⟩ := wordProduct_norm_bound e gen hR hR₁ hRgen v
    exact ⟨hval.trans hpoly, hinv.trans hpoly⟩
  rintro ⟨k,n⟩
  obtain ⟨Rβ, hRβ, hβ⟩ := hβ
  let N := p + (m * (k + n) + n + 1)
  obtain ⟨C, hC, hsemin⟩ := localizedDilation_seminorm β f k n N hRβ hβ
  let M := (1 + lengthCoeff) * (R ^ 2) ^ (k + n) * C
  refine ⟨fun γ ↦ M * (H γ ^ p)⁻¹, hp.mul_left M, fun γ ↦ by dsimp [M]; positivity, ?_⟩
  intro γ v hv
  let u := e ((v.map gen).prod)
  let c := localizedDilation β f (e γ)
  let p₀ : Seminorm ℂ (SchwartzMap V ℂ) := SchwartzMap.seminorm ℂ k n
  have h1 : p₀ (schwartzUnitRep e ((v.map gen).prod) c) ≤
      ‖u.val‖ ^ k * ‖u.inv‖ ^ n * p₀ c := by
    have h := seminorm_comp_changeOfVariables c (unitMulEquiv u⁻¹) k n
    refine h.trans ?_
    have hs : (unitMulEquiv u⁻¹).symm = unitMulEquiv u := ContinuousLinearEquiv.ext (funext fun _ ↦ rfl)
    rw [hs]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _)
      (unitMulEquiv_opNorm_le u) _) (pow_le_pow_left₀ (norm_nonneg _)
      (unitMulEquiv_opNorm_le u⁻¹) _) (by positivity) (by positivity)) (apply_nonneg _ _)
  have h2 : p₀ (schwartzUnitRep e ((v.map gen).prod) c) ≤
      (R ^ 2 * H γ ^ m) ^ (k + n) * (C * H γ ^ n / H γ ^ N) := by
    rw [pow_add]
    obtain ⟨hval, hinv⟩ := hnrm γ v hv
    exact h1.trans (mul_le_mul (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hval _)
      (pow_le_pow_left₀ (norm_nonneg _) hinv _) (by positivity) (by positivity))
      (hsemin (e γ) (hH γ)) (apply_nonneg _ _) (by positivity))
  have Hpos : 0 < H γ := zero_lt_one.trans_le (hH γ)
  have hlength : (w γ).length ≤ (1 + lengthCoeff) * H γ := by
    have hh : Real.log (H γ) ≤ H γ := (Real.log_le_sub_one_of_pos Hpos).trans (by linarith)
    have h := mul_le_mul_of_nonneg_left hh hD
    exact (hl γ).trans (by linarith [hH γ])
  change (w γ).length * p₀ (schwartzUnitRep e ((v.map gen).prod) c) ≤ _
  refine (mul_le_mul hlength h2 (apply_nonneg _ _) (by positivity)).trans_eq ?_
  dsimp only [N, M]
  rw [mul_pow, ← pow_mul, pow_add (H γ) p _, pow_add (H γ) _ 1, pow_add (H γ) _ n, pow_one]
  field_simp
  ring

end NormBandSeries

section NormBandCutoff

/-- Normalize an additive smooth cutoff by its locally finite orbit sum on the unit group. -/
private theorem exists_archOrbitCutoff {V H : Type*} [NormedCommRing V] [NormedAlgebra ℝ V]
    [FiniteDimensional ℝ V] [IsOpenUnits V] [Group H] (e : H →* Vˣ) (K : Set Vˣ)
    (hK : IsCompact K) (hfin : ∀ L : Set Vˣ, IsCompact L →
      ∃ B : Finset H, ∀ γ y, y ∈ L → e γ * y ∈ L → γ ∈ B) :
    ∃ β : SchwartzMap V ℂ,
      HasCompactSupport (β : V → ℂ) ∧ tsupport (β : V → ℂ) ⊆ range (Units.val : Vˣ → V) ∧
      (∀ x : Vˣ, (∃ γ, e γ * x ∈ K) → HasSum (fun γ ↦ β (e γ * x).val) 1) := by
  classical
  let i := (Units.val : Vˣ → V)
  have hi := IsOpenUnits.isOpenEmbedding_unitsVal (M := V)
  let C := i '' K
  have hc : IsCompact C := hK.image Units.continuous_val
  obtain ⟨W, hW, hCW, hWi, hWc⟩ := exists_open_between_and_isCompact_closure hc
    hi.isOpen_range (image_subset_range i K)
  obtain ⟨a, ha, hnonneg, has, haC⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞)) hW hc.isClosed hCW
  let aC (x : V) : ℂ := a x
  have haCc : ContDiff ℝ (∞ : ℕ∞ω) aC := Complex.ofRealCLM.contDiff.comp ha
  have hts : tsupport aC ⊆ closure W := by
    exact (tsupport_comp_subset Complex.ofReal_zero a).trans (by rw [tsupport, has])
  let L := i ⁻¹' tsupport aC
  have hl : IsCompact L := (hi.isInducing.isCompact_preimage_iff (hts.trans hWi)).2
    (hWc.of_isClosed_subset isClosed_closure hts)
  obtain ⟨B, hB⟩ := hfin L hl
  let S₀ (x : V) := ∑ γ ∈ B, aC ((e γ).val * x)
  have hS : ContDiff ℝ (∞ : ℕ∞ω) S₀ :=
    ContDiff.sum fun γ _ ↦ haCc.comp (contDiff_const.mul contDiff_id)
  obtain ⟨r, hr, -, hre⟩ := exists_smoothRe_reciprocal
  let b₀ : V → ℂ := aC * (r ∘ S₀)
  have hb₀ : HasCompactSupport b₀ :=
    hWc.of_isClosed_subset isClosed_closure (tsupport_mul_subset_left.trans hts)
  let β := hb₀.toSchwartzMap (haCc.mul (hr.comp hS))
  refine ⟨β, hb₀, (tsupport_mul_subset_left.trans hts).trans hWi, ?_⟩
  have hsum (x : Vˣ) : Summable (fun γ ↦ aC (e γ * x).val) := by
    let L' := insert x L
    obtain ⟨supportHits, hD⟩ := hfin L' (hl.insert x)
    exact (hasSum_sum_of_ne_finset_zero (s := supportHits) (fun γ hγ ↦ image_eq_zero_of_notMem_tsupport
      (fun hg ↦ hγ (hD γ x (mem_insert _ _) (mem_insert_of_mem _ hg))))).summable
  have hS_eq (x : Vˣ) (hx : x ∈ L) : S₀ x.val = ∑' γ : H, aC (e γ * x).val := by
    exact (hasSum_sum_of_ne_finset_zero (fun γ hγ ↦ image_eq_zero_of_notMem_tsupport
      (fun hz ↦ hγ (hB γ x hx hz)))).tsum_eq.symm
  intro x hx
  obtain ⟨γ₀, hγ₀⟩ := hx
  let P := ∑' γ : H, aC (e γ * x).val
  have hP : HasSum (fun γ : H ↦ a (e γ * x).val) P.re := Complex.reCLM.hasSum (hsum x).hasSum
  have hP₁ : 1 ≤ P.re := by
    rw [← hP.tsum_eq, ← (haC _).mp (mem_image_of_mem i hγ₀)]
    exact hP.summable.le_tsum γ₀ (fun γ _ ↦ (hnonneg (mem_range_self _)).1)
  have hPR : (P.re : ℂ) = P := (Complex.ofRealCLM.hasSum hP).unique (hsum x).hasSum
  have hS_inv (γ : H) : ∑' δ : H, aC (e δ * (e γ * x)).val = P := by
    simp_rw [← mul_assoc, ← map_mul e]
    exact (Equiv.mulRight γ).tsum_eq (fun δ ↦ aC (e δ * x).val)
  have heval (γ : H) : β (e γ * x).val = aC (e γ * x).val * P⁻¹ := by
    change aC (e γ * x).val * r (S₀ (e γ * x).val) = _
    by_cases hy : e γ * x ∈ L
    · rw [hS_eq _ hy, hS_inv, hre _ hP₁, Complex.ofReal_inv, hPR]
    · rw [image_eq_zero_of_notMem_tsupport hy, zero_mul, zero_mul]
  have hPn : P ≠ 0 := by
    intro hz
    rw [hz, Complex.zero_re] at hP₁
    exact (not_le.mpr zero_lt_one) hP₁
  exact (mul_inv_cancel₀ hPn) ▸ (((hsum x).hasSum.mul_right P⁻¹).congr_fun heval)

end NormBandCutoff

section NormBandCoordinates

open Function IsDedekindDomain MeasureTheory NumberField Set Topology
open scoped NumberField.AdeleRing ContDiff NNReal Classical

variable (F : Type*) [Field F] [NumberField F]

local notation "E" => mixedEmbedding.mixedSpace F
local notation "I" => (SAdeleRing F ∅)ˣ
local notation "U" => (Set.integer (∅ : Set (HeightOneSpectrum (𝓞 F))) F)ˣ
local notation "Quot" => SIdeleQuotient F ∅
local notation "cls" => (QuotientGroup.mk : I → Quot)
local notation "B" => SchwartzBruhat (Multiplicative (SAdeleRing F ∅))

private def mixedEmpty : SAdeleRing F ∅ ≃+* E :=
  (RingEquiv.prodZeroRing (InfiniteAdeleRing F) (FinitePlaceProduct F ∅)).symm.trans (InfiniteAdeleRing.ringEquiv_mixedSpace F)

private theorem continuous_mixedEmpty : Continuous (mixedEmpty F) :=
  (continuous_ringEquiv_mixedSpace (F := F)).comp continuous_fst

private theorem continuous_mixedEmpty_symm : Continuous (mixedEmpty F).symm :=
  (continuous_infiniteAdeleRingEquivMixedSpace_symm F).prodMk continuous_const

private def mixedEmptyUnits : I ≃ₜ* Eˣ :=
  Units.mapContinuousMulEquiv
    ⟨(mixedEmpty F).toMulEquiv, continuous_mixedEmpty F, continuous_mixedEmpty_symm F⟩

private theorem emptySchwartzEquiv :
    ∃ e : SchwartzMap E ℂ ≃ₗ[ℂ] B, ∀ (f : SchwartzMap E ℂ) (x : SAdeleRing F ∅), e f (Multiplicative.ofAdd x) = f (mixedEmpty F x) := by
  let d : Multiplicative (SAdeleRing F ∅) ≃ₜ* Multiplicative (InfiniteAdeleRing F) :=
    ContinuousMulEquiv.mk' (Homeomorph.prodUnique (InfiniteAdeleRing F) (FinitePlaceProduct F ∅))
      (fun _ _ ↦ rfl)
  let : T2Space (Multiplicative (InfiniteAdeleRing F)) :=
    inferInstanceAs (T2Space ((w : InfinitePlace F) → w.Completion))
  let : T2Space (Multiplicative (SAdeleRing F ∅)) :=
    inferInstanceAs (T2Space (((w : InfinitePlace F) → w.Completion) ×
      ((v : (∅ : Finset (HeightOneSpectrum (𝓞 F)))) → v.val.adicCompletion F)))
  let : LocallyCompactSpace (Multiplicative (InfiniteAdeleRing F)) :=
    inferInstanceAs (LocallyCompactSpace ((w : InfinitePlace F) → w.Completion))
  let : LocallyCompactSpace (Multiplicative (SAdeleRing F ∅)) :=
    inferInstanceAs (LocallyCompactSpace (InfiniteAdeleRing F × FinitePlaceProduct F ∅))
  obtain ⟨archChart, hJ⟩ := archimedeanSchwartzBruhat_equiv (F := F)
  let e : SchwartzBruhat (Multiplicative (InfiniteAdeleRing F)) ≃ₗ[ℂ] B :=
    { toFun := fun f ↦ ⟨f.val ∘ d, schwartzBruhat_mem_comp_equiv d f.property⟩
      invFun := fun f ↦ ⟨f.val ∘ d.symm, schwartzBruhat_mem_comp_equiv d.symm f.property⟩
      left_inv := fun _ ↦ SchwartzBruhat.ext fun x ↦ congrArg _ (d.apply_symm_apply x)
      right_inv := fun _ ↦ SchwartzBruhat.ext fun x ↦ congrArg _ (d.symm_apply_apply x)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact ⟨archChart.toLinearEquiv.trans e, fun f x ↦ hJ f x.1⟩

/-- Properness of the norm on idele classes gives compact representatives for the band. -/
private theorem normBand_compact_representatives (a b : ℝ) (ha : 0 < a) :
    ∃ K : Set I, IsCompact K ∧ ∀ x : I, ((sIdeleNorm F ∅ x).val : ℝ) ∈ Icc a b →
      ∃ k ∈ K, cls k = cls x := by
  let : LocallyCompactSpace I := (sIdeleGroup_description F ∅).2.2.1
  let t : ℝ≥0ˣ ≃ₜ Ioi (0 : ℝ) := Nonneg.unitsHomeomorphPos ℝ
  let M : Set ℝ≥0ˣ := {x | (x.val : ℝ) ∈ Icc a b}
  have hM : IsCompact M := by
    have hsub : Icc a b ⊆ Ioi (0 : ℝ) := fun y hy ↦ ha.trans_le hy.1
    have hi : IsCompact ((Subtype.val : Ioi (0 : ℝ) → ℝ) ⁻¹' Icc a b) := by
      rw [IsEmbedding.subtypeVal.isCompact_iff]
      rw [image_preimage_eq_inter_range, Subtype.range_coe, inter_eq_left.mpr hsub]
      exact isCompact_Icc
    exact (t.isEmbedding.isCompact_iff).2 (by
      rw [show M = t ⁻¹' ((Subtype.val : Ioi (0 : ℝ) → ℝ) ⁻¹' Icc a b) from rfl,
        t.surjective.image_preimage]
      exact hi)
  let L := sIdeleQuotientNorm F ∅ ⁻¹' M
  have hL : IsCompact L := (isProperMap_sIdeleQuotientNorm F ∅).isCompact_preimage hM
  choose V hVc hV using fun y : I ↦ exists_compact_mem_nhds y
  let W (y : I) := cls '' interior (V y)
  have hW (y : I) : IsOpen (W y) := QuotientGroup.isOpenMap_coe _ isOpen_interior
  have hcover : L ⊆ ⋃ y, W y := by
    intro y _
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
    exact mem_iUnion.mpr ⟨x, mem_image_of_mem _ (mem_interior_iff_mem_nhds.mpr (hV x))⟩
  obtain ⟨s, hs⟩ := hL.elim_finite_subcover W hW hcover
  refine ⟨⋃ y : s, V y, isCompact_iUnion (fun y ↦ hVc y), fun x hx ↦ ?_⟩
  have hxL : cls x ∈ L := by
    change (sIdeleQuotientNorm F ∅ (cls x)).val.val ∈ Icc a b
    rwa [sIdeleQuotientNorm_mk]
  obtain ⟨y, hy, k, hk, hq⟩ := mem_iUnion₂.mp (hs hxL)
  exact ⟨k, mem_iUnion.mpr ⟨⟨y, hy⟩, interior_subset hk⟩, hq⟩

end NormBandCoordinates

section OrdinaryUnitWords

open Function IsDedekindDomain NumberField Set Topology
open scoped NumberField.AdeleRing Classical

universe u
variable (F : Type u) [Field F] [NumberField F]
local notation "Ounit" => (𝓞 F)ˣ
local notation "V" => mixedEmbedding.mixedSpace F

private def archimedeanOrdinaryUnit : Ounit →* Vˣ :=
  Units.map ((mixedEmbedding F).comp (algebraMap (𝓞 F) F)).toMonoidHom

private theorem archimedeanOrdinaryUnit_normAtPlace (u : Ounit) (v : InfinitePlace F) :
    mixedEmbedding.normAtPlace v (archimedeanOrdinaryUnit F u).val = v (u : F) :=
  mixedEmbedding.normAtPlace_apply _ _

private theorem archimedeanOrdinaryUnit_height_ge_one (u : Ounit) :
    1 ≤ ‖(archimedeanOrdinaryUnit F u).val‖ := by
  rw [mixedEmbedding.norm_eq_sup'_normAtPlace]
  by_contra! h
  have hp (v : InfinitePlace F) : v (u : F) < 1 := by
    rw [← archimedeanOrdinaryUnit_normAtPlace F u v]
    exact (Finset.le_sup' _ (Finset.mem_univ v)).trans_lt h
  have hprod : ∏ v : InfinitePlace F, (v (u : F)) ^ v.mult = 1 := by
    simp [InfinitePlace.prod_eq_abs_norm, NumberField.Units.norm]
  have hlt : ∏ v : InfinitePlace F, (v (u : F)) ^ v.mult < ∏ _v : InfinitePlace F, (1 : ℝ) := by
    refine Finset.prod_lt_prod_of_nonempty₀ (fun v _ ↦ ?_) (fun v _ ↦ ?_) Finset.univ_nonempty
    · exact pow_pos (NumberField.Units.pos_at_place u v) _
    · exact pow_lt_one₀ (NumberField.Units.pos_at_place u v).le (hp v) v.mult_pos.ne'
  simp only [hprod, Finset.prod_const, one_pow, lt_self_iff_false] at hlt

private theorem unit_log_le_log_height (u : Ounit) (v : InfinitePlace F) :
    |(v.mult : ℝ) * Real.log (v (u : F))| ≤
      (2 * Fintype.card (InfinitePlace F) : ℝ) * Real.log ‖(archimedeanOrdinaryUnit F u).val‖ := by
  classical
  let H : ℝ := ‖(archimedeanOrdinaryUnit F u).val‖
  let m (w : InfinitePlace F) : ℝ := (w.mult : ℝ) * Real.log (w (u : F))
  have hH := Real.log_nonneg (archimedeanOrdinaryUnit_height_ge_one F u)
  have hpos (w : InfinitePlace F) : 0 < w (u : F) := NumberField.Units.pos_at_place u w
  have htop (w : InfinitePlace F) : m w ≤ 2 * Real.log H := by
    have hle : w (u : F) ≤ H := by
      rw [← archimedeanOrdinaryUnit_normAtPlace F u w, show H = ‖(archimedeanOrdinaryUnit F u).val‖ from rfl,
        mixedEmbedding.norm_eq_sup'_normAtPlace]
      exact Finset.le_sup' (fun v ↦ mixedEmbedding.normAtPlace v (archimedeanOrdinaryUnit F u).val) (Finset.mem_univ w)
    have hm₂ : (w.mult : ℝ) ≤ 2 := by rw [InfinitePlace.mult]; split_ifs <;> norm_num
    exact (mul_le_mul_of_nonneg_left (Real.log_le_log (hpos w) hle) (by positivity)).trans
      (mul_le_mul_of_nonneg_right hm₂ hH)
  have hsum : ∑ w, m w = 0 := NumberField.Units.sum_mult_mul_log u
  have hbound (s : Finset (InfinitePlace F)) : ∑ w ∈ s, m w ≤
      (2 * Fintype.card (InfinitePlace F) : ℝ) * Real.log H := by
    calc
      _ ≤ ∑ _w ∈ s, 2 * Real.log H := Finset.sum_le_sum (fun w _ ↦ htop w)
      _ = s.card * (2 * Real.log H) := by simp
      _ ≤ _ := by
        calc
          _ ≤ (Fintype.card (InfinitePlace F) : ℝ) * (2 * Real.log H) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_univ s) (by positivity)
          _ = _ := by ring
  refine abs_le.mpr ⟨?_, ?_⟩
  · have hv := Finset.sum_erase_add Finset.univ m (Finset.mem_univ v)
    rw [hsum] at hv
    linarith [hbound (Finset.univ.erase v)]
  · simpa using hbound ({v} : Finset (InfinitePlace F))

/-- Dirichlet basis coordinates give a word whose length is bounded by the logarithm of
the archimedean norm. One additional letter accounts for torsion. -/
private theorem exists_ordinaryUnitWords :
    ∃ (T : Type u) (_ : Fintype T) (gen : T → Ounit) (w : Ounit → List T) (lengthCoeff : ℝ),
      0 ≤ lengthCoeff ∧ ∀ γ, ((w γ).map gen).prod = γ ∧
        (w γ).length ≤ 1 + lengthCoeff * Real.log ‖(archimedeanOrdinaryUnit F γ).val‖ := by
  classical
  let OrdinaryUnits := Ounit
  let μ := NumberField.Units.torsion F
  let d := NumberField.Units.rank F
  let b := NumberField.Units.basisModTorsion F
  let w₀ := NumberField.Units.fundSystem F
  let q := QuotientGroup.mk' μ
  let k (γ : OrdinaryUnits) (i : Fin d) := b.repr (Additive.ofMul (q γ)) i
  let μgen : Type _ := μ
  let T := μgen ⊕ (Fin d × Bool)
  let : Fintype μgen := Fintype.ofFinite _
  let gen : T → OrdinaryUnits := Sum.elim Subtype.val fun ib ↦ if ib.2 then w₀ ib.1 else (w₀ ib.1)⁻¹
  let product (γ : OrdinaryUnits) := ∏ i, w₀ i ^ k γ i
  have hq (γ : OrdinaryUnits) : q (product γ) = q γ := by
    apply Additive.ofMul.injective
    rw [show q (product γ) = ∏ i, q (w₀ i) ^ k γ i by simp only [product, map_prod, map_zpow]]
    change (∑ i, k γ i • Additive.ofMul (q (w₀ i))) = Additive.ofMul (q γ)
    have hw (i : Fin d) : Additive.ofMul (q (w₀ i)) = b i :=
      NumberField.Units.fundSystem_mk F i
    simp_rw [hw]
    exact b.sum_repr (Additive.ofMul (q γ))
  let t (γ : OrdinaryUnits) : μ := ⟨γ * (product γ)⁻¹, by
    rw [show μ = q.ker from (QuotientGroup.ker_mk' μ).symm]
    rw [MonoidHom.mem_ker, map_mul, map_inv, hq, mul_inv_cancel]⟩
  let block (γ : OrdinaryUnits) (i : Fin d) : List T :=
    List.replicate (k γ i).natAbs (.inr (i, decide (0 ≤ k γ i)))
  let word (γ : OrdinaryUnits) : List T := .inl (t γ) :: (List.ofFn (block γ)).flatten
  have hblock (γ : OrdinaryUnits) (i : Fin d) : ((block γ i).map gen).prod = w₀ i ^ k γ i := by
    simp only [block, List.map_replicate, List.prod_replicate, gen, Sum.elim_inr]
    by_cases hn : 0 ≤ k γ i
    · simp only [decide_eq_true_eq, hn, ite_true]
      rw [← zpow_natCast, Int.natAbs_of_nonneg hn]
    · simp only [decide_eq_true_eq, hn, ite_false, inv_pow]
      rw [← zpow_natCast, ← zpow_neg, ← Int.eq_neg_natAbs_of_nonpos (le_of_not_ge hn)]
  let B := NumberField.Units.basisUnitLattice F
  let L := NumberField.Units.logEmbeddingEquiv F
  let lengthCoeff : ℝ := (ZLattice.normBound B)⁻¹ * (2 * Fintype.card (InfinitePlace F))
  have hD : 0 ≤ lengthCoeff := by
    dsimp [lengthCoeff]
    exact mul_nonneg (inv_nonneg.mpr (ZLattice.normBound_pos B).le) (by positivity)
  refine ⟨T, inferInstance, gen, word, d * lengthCoeff, by positivity, fun γ ↦ ⟨?_, ?_⟩⟩
  · simp only [word, List.map_cons, List.prod_cons, gen, Sum.elim_inl]
    have he : (((List.ofFn (block γ)).flatten).map gen).prod = product γ := by
      rw [List.map_flatten, List.prod_flatten, List.map_ofFn, List.map_ofFn, List.prod_ofFn]
      exact Finset.prod_congr rfl (fun i _ ↦ hblock γ i)
    change γ * (product γ)⁻¹ * _ = γ
    rw [he, inv_mul_cancel_right]
  · have hlen : (word γ).length = 1 + ∑ i, (k γ i).natAbs := by
      simp only [word, List.length_cons, List.length_flatten, List.map_ofFn, List.sum_ofFn,
        Function.comp_def, block, List.length_replicate, Nat.add_comm]
    rw [hlen, Nat.cast_add, Nat.cast_one, add_le_add_iff_left, Nat.cast_sum, mul_assoc]
    have hrepr (i : Fin d) : (↑(k γ i).natAbs : ℝ) ≤ lengthCoeff * Real.log ‖(archimedeanOrdinaryUnit F γ).val‖ := by
      let l := L (Additive.ofMul (q γ))
      have hl : B.repr l i = k γ i := by
        change (b.map L).repr (L (Additive.ofMul (q γ))) i = _
        simp [k]
      have h := ZLattice.abs_repr_le B l i
      rw [hl, Int.abs_eq_natAbs, Int.cast_natCast] at h
      exact h.trans (by
        dsimp only [lengthCoeff]
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (ZLattice.normBound_pos B).le)
        have hnorm (v) : ‖l.val v‖ ≤
            (2 * Fintype.card (InfinitePlace F) : ℝ) * Real.log ‖(archimedeanOrdinaryUnit F γ).val‖ :=
          unit_log_le_log_height F γ v.val
        exact (pi_norm_le_iff_of_nonneg (by
          exact mul_nonneg (by positivity) (Real.log_nonneg (archimedeanOrdinaryUnit_height_ge_one F γ)))).mpr
          hnorm)
    exact (Finset.sum_le_sum fun i _ ↦ hrepr i).trans_eq (by simp [d, nsmul_eq_mul])

end OrdinaryUnitWords

section NormBandFinal

open IsDedekindDomain NumberField Function Set Topology
open scoped NumberField.AdeleRing Classical ContDiff

variable (F : Type*) [Field F] [NumberField F]
local notation "P" => HeightOneSpectrum (𝓞 F)
local notation "Ounit" => (𝓞 F)ˣ
local notation "V" => mixedEmbedding.mixedSpace F
local notation "I" => (SAdeleRing F ∅)ˣ
local notation "U" => (Set.integer ((∅ : Finset P) : Set P) F)ˣ
local notation "B" => SchwartzBruhat (Multiplicative (SAdeleRing F ∅))
local notation "cls" => (QuotientGroup.mk : I → SIdeleQuotient F ∅)

private def ordinaryUnitAtEmpty : Ounit ≃* U :=
  Units.mapEquiv (((Subalgebra.equivOfEq _ _ (by rw [Finset.coe_empty, integer_empty (𝓞 F) F])).toRingEquiv.trans
    (Algebra.botEquivOfInjective (IsFractionRing.injective (𝓞 F) F)).toRingEquiv).symm.toMulEquiv)

private theorem ordinaryUnitAtEmpty_arch (u : Ounit) :
    mixedEmptyUnits F (sUnitEmbedding F ∅ (ordinaryUnitAtEmpty F u)) = archimedeanOrdinaryUnit F u := by
  apply Units.ext
  change InfiniteAdeleRing.ringEquiv_mixedSpace F
    (algebraMap F (InfiniteAdeleRing F) (ordinaryUnitAtEmpty F u).val.val) =
      (mixedEmbedding F) (u : F)
  rw [← InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp]
  rfl

private theorem archimedeanOrdinaryUnit_summable (p : ℕ)
    (hp : Module.finrank ℤ (mixedEmbedding.integerLattice F) < p) :
    Summable fun γ : Ounit ↦ (‖(archimedeanOrdinaryUnit F γ).val‖ ^ p)⁻¹ := by
  let L := mixedEmbedding.integerLattice F
  let e (u : Ounit) : L := ⟨(archimedeanOrdinaryUnit F u).val, ⟨u.val, rfl⟩⟩
  have he : Injective e := fun u v huv ↦ Units.ext (RingOfIntegers.coe_injective
    (mixedEmbedding_injective F (congrArg Subtype.val huv)))
  have hn (u : Ounit) : ‖e u‖ = ‖(archimedeanOrdinaryUnit F u).val‖ := rfl
  simpa only [inv_pow, Function.comp_def, hn] using
    (ZLattice.summable_norm_pow_inv L p hp).comp_injective he

private theorem mem_differenceSpan_archNormBand (f : B)
    (hf : f ∈ (sLocalAdelicTheta F ∅).ker) (a b : ℝ) (ha : 0 < a)
    (hsupp : tsupport (fun x : SAdeleRing F ∅ ↦ f (Multiplicative.ofAdd x)) ⊆
      Units.val '' {x : I | ((sIdeleNorm F ∅ x).val : ℝ) ∈ Icc a b})
    (hfin : ∀ L : Set I, IsCompact L →
      ∃ A : Finset U, ∀ γ y, y ∈ L → sUnitEmbedding F ∅ γ * y ∈ L → γ ∈ A) :
    f ∈ sLocalThetaDifferenceSpan F ∅ := by
  classical
  let e := archimedeanOrdinaryUnit F
  let r := mixedEmpty F
  let m := mixedEmptyUnits F
  let u := ordinaryUnitAtEmpty F
  obtain ⟨E, hE⟩ := emptySchwartzEquiv F
  let g := E.symm f
  have hg (x : SAdeleRing F ∅) : f (Multiplicative.ofAdd x) = g (r x) :=
    congrArg (fun k : B ↦ k (Multiplicative.ofAdd x)) (E.apply_symm_apply f).symm |>.trans (hE g x)
  obtain ⟨K, hK, hrep⟩ := normBand_compact_representatives F a b ha
  have hfin' (L : Set Vˣ) (hL : IsCompact L) :
      ∃ lengthCoeff : Finset Ounit, ∀ γ y, y ∈ L → e γ * y ∈ L → γ ∈ lengthCoeff := by
    obtain ⟨A, hA⟩ := hfin (m.symm '' L) (hL.image m.symm.continuous)
    refine ⟨A.map u.symm.toEmbedding, fun γ y hy hγ ↦ ?_⟩
    have he : m.symm (e γ * y) = sUnitEmbedding F ∅ (u γ) * m.symm y := by
      rw [← ordinaryUnitAtEmpty_arch F γ, map_mul, m.symm_apply_apply]
    exact Finset.mem_map.mpr ⟨u γ, hA (u γ) (m.symm y) (mem_image_of_mem _ hy)
      (he ▸ mem_image_of_mem m.symm hγ), u.symm_apply_apply γ⟩
  obtain ⟨β, hβc, hβs, hβ⟩ := exists_archOrbitCutoff e (m '' K) (hK.image m.continuous) hfin'
  have hbound : ∃ R ≥ (0 : ℝ), ∀ x ∈ tsupport (β : V → ℂ),
      ∃ y : Vˣ, y.val = x ∧ ‖y.inv‖ ≤ R := by
    let i := (Units.val : Vˣ → V)
    let L := i ⁻¹' tsupport (β : V → ℂ)
    have hL := (IsOpenUnits.isOpenEmbedding_unitsVal (M := V)).isInducing.isCompact_preimage_iff hβs |>.mpr hβc
    obtain ⟨R, hR⟩ := hL.exists_bound_of_continuousOn Units.continuous_coe_inv.continuousOn
    refine ⟨max R 0, le_max_right _ _, fun x hx ↦ ?_⟩
    obtain ⟨y, rfl⟩ := hβs hx
    exact ⟨y, rfl, (hR y hx).trans (le_max_left _ _)⟩
  obtain ⟨T, hT, gen, w, lengthCoeff, hD, hw⟩ := exists_ordinaryUnitWords F
  let : Fintype T := hT
  let : CompleteSpace (SchwartzMap V ℂ) := completeSpace_schwartzMap
  let p := Module.finrank ℤ (mixedEmbedding.integerLattice F) + 1
  let c (γ : Ounit) := localizedDilation β g (e γ)
  let A := schwartzUnitRep e
  obtain ⟨z, hz, hsum⟩ := localizedOrbit_summableDifferences e gen w (fun γ ↦ (hw γ).1)
    β g hbound (archimedeanOrdinaryUnit_height_ge_one F) lengthCoeff hD (fun γ ↦ (hw γ).2)
    p (archimedeanOrdinaryUnit_summable F p (Nat.lt_succ_self _))
  have hθ (x : I) : HasSum (fun γ : Ounit ↦ g ((e γ * m x).val)) 0 := by
    have hs := (sLocalAdelicTheta_hasSumUniformlyOn F ∅ f {x} isCompact_singleton).hasSum
      (mem_singleton x)
    have hzero : sLocalAdelicTheta F ∅ f x = 0 :=
      congrArg (fun h : C(I, ℂ) ↦ h x) (LinearMap.mem_ker.mp hf)
    rw [sLocalAdelicTheta_apply] at hzero
    have hs' := u.hasSum_iff.mpr (hzero ▸ hs)
    refine hs'.congr_fun fun γ ↦ ?_
    change g ((e γ * m x).val) = f (Multiplicative.ofAdd (sUnitEmbedding F ∅ (u γ) * x).val)
    rw [hg, show e γ = m (sUnitEmbedding F ∅ (u γ)) from (ordinaryUnitAtEmpty_arch F γ).symm,
      ← map_mul]
    rfl
  have heval (γ : Ounit) (y : V) :
      A γ (c γ) y = β (((e γ)⁻¹).val * y) * g y := by
    change (c γ) (((e γ)⁻¹).val * y) = _
    rw [localizedDilation_apply, (e γ).mul_inv_cancel_left y]
  have hleft (y : V) : HasSum (fun γ ↦ A γ (c γ) y) (g y) := by
    by_cases hy : g y = 0
    · simpa only [heval, hy, mul_zero] using (hasSum_zero : HasSum (fun _ : Ounit ↦ (0 : ℂ)) 0)
    · have hs : f (Multiplicative.ofAdd (r.symm y)) ≠ 0 := by
        rw [hg, r.apply_symm_apply]
        exact hy
      obtain ⟨x, hx, hxy⟩ := hsupp (subset_tsupport _ hs)
      have hval : (m x).val = y := by
        change r x.val = y
        rw [hxy, r.apply_symm_apply]
      obtain ⟨k, hk, hq⟩ := hrep x hx
      have hq' := QuotientGroup.eq_iff_div_mem.mp hq
      obtain ⟨v, hv⟩ := (sIdeleQuotient_mk_eq_one F ∅ (k / x)).mp
        ((QuotientGroup.eq_one_iff _).mpr hq')
      change k / x = sUnitEmbedding F ∅ v at hv
      have hv' : e (u.symm v) * m x = m k := by
        rw [← ordinaryUnitAtEmpty_arch F (u.symm v), u.apply_symm_apply, ← hv, ← map_mul, div_mul_cancel]
      have hh := (Equiv.inv Ounit).hasSum_iff.mpr
        (hβ (m x) ⟨u.symm v, hv'.symm ▸ mem_image_of_mem m hk⟩)
      have hh' := hh.mul_right (g y)
      rw [one_mul] at hh'
      refine hh'.congr_fun fun γ ↦ ?_
      rw [heval, ← hval]
      change β (((e γ)⁻¹).val * (m x).val) * g (m x).val = β (e γ⁻¹ * m x).val * g (m x).val
      rw [map_inv, Units.val_mul]
  have hright (y : V) : HasSum (fun γ ↦ c γ y) 0 := by
    by_cases hy : β y = 0
    · simpa only [c, localizedDilation_apply, hy, zero_mul] using
        (hasSum_zero : HasSum (fun _ : Ounit ↦ (0 : ℂ)) 0)
    · obtain ⟨x, rfl⟩ := hβs (subset_tsupport _ hy)
      have hxx := hθ (m.symm x)
      rw [m.apply_symm_apply] at hxx
      simpa only [mul_zero, c, localizedDilation_apply, Units.val_mul] using hxx.mul_left (β x.val)
  have hzg : z = g := by
    apply SchwartzMap.ext
    intro y
    let ev := (BoundedContinuousFunction.evalCLM ℂ y).comp (SchwartzMap.toBoundedContinuousFunctionCLM ℂ V ℂ)
    exact (ev.hasSum hsum).unique ((hleft y).sub (hright y) |>.congr_fun fun _ ↦ rfl) |>.trans (sub_zero _)
  have himage : Submodule.map E.toLinearMap
      (Submodule.span ℂ (range fun a : Ounit × SchwartzMap V ℂ ↦ a.2 - A a.1 a.2)) ≤
        sLocalThetaDifferenceSpan F ∅ := by
    rw [Submodule.map_span]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨_, ⟨⟨γ, s⟩, rfl⟩, rfl⟩
    rw [map_sub]
    have ht : E (A γ s) = schwartzBruhatUnitTranslate (sUnitEmbedding F ∅ (u γ)) (E s) := by
      apply SchwartzBruhat.ext
      intro x
      change E (A γ s) (Multiplicative.ofAdd x.toAdd) =
        schwartzBruhatUnitTranslate (sUnitEmbedding F ∅ (u γ)) (E s) (Multiplicative.ofAdd x.toAdd)
      rw [schwartzBruhatUnitTranslate_apply]
      rw [hE, hE, map_mul]
      change s (((e γ)⁻¹).val * r x.toAdd) = s (r ((sUnitEmbedding F ∅ (u γ))⁻¹).val * r x.toAdd)
      rw [← ordinaryUnitAtEmpty_arch F γ, ← map_inv]
      rfl
    change E s - E (A γ s) ∈ sLocalThetaDifferenceSpan F ∅
    rw [ht]
    exact Submodule.subset_span (mem_range_self (u γ, E s))
  exact himage ⟨z, hz, (congrArg E hzg).trans (E.apply_symm_apply f)⟩

end NormBandFinal

/-- Paper: Remark 6.2.1.4, p. 292. At the infinite places alone, a zero-period
test supported in a positive bounded idelic norm band is a finite sum of differences. -/
theorem mem_sLocalThetaDifferenceSpan_of_normBand (f : Eₛ(∅))
    (hf : f ∈ (sLocalAdelicTheta F ∅).ker) (a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (hsupp : tsupport (fun x : SAdeleRing F ∅ ↦ f (Multiplicative.ofAdd x)) ⊆
      Units.val '' {x : (SAdeleRing F ∅)ˣ | ((sIdeleNorm F ∅ x).val : ℝ) ∈ Icc a b}) :
    f ∈ sLocalThetaDifferenceSpan F ∅ := by
  exact mem_differenceSpan_archNormBand F f hf a b ha hsupp fun L hL ↦
    sUnitEmbedding_exists_finite_translates F ∅ L L hL hL

/-- Paper: §6.2.2, p. 293. The global difference space is the algebraic complex
span of the translates subtracted from their tests for principal ideles. -/
def globalThetaDifferenceSpan : Submodule ℂ E𝔽 :=
  Submodule.span ℂ (Set.range fun p : Fˣ × E𝔽 ↦
    p.2 - schwartzBruhatUnitTranslate (IdeleGroup.unitEmbedding (𝓞 F) F p.1) p.2)

/-- Paper: §6.2.2, p. 293. The global theta kernel is the closure of the principal
differences in the adelic Schwartz–Bruhat topology. -/
alias globalThetaKernel_eq_topologicalClosure := globalThetaKernel_eq_closure_differenceSpan

/-- Insertion sends each local difference to a difference by a principal idele. -/
private theorem sLocalThetaDifferenceSpan_map_le_global (T : Finset Places) :
    Submodule.map (sAdeleSchwartzToGlobal F T) (sLocalThetaDifferenceSpan F T) ≤
      globalThetaDifferenceSpan F := by
  change Submodule.map (sAdeleSchwartzToGlobal F T)
    (Submodule.span ℂ (Set.range fun p : ((T : Set Places).integer F)ˣ ×
      SchwartzBruhat (Multiplicative (SAdeleRing F T)) ↦
      p.2 - schwartzBruhatUnitTranslate (sUnitEmbedding F T p.1) p.2)) ≤ _
  rw [Submodule.map_span]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨_, ⟨⟨u, f⟩, rfl⟩, rfl⟩
  let uF : Fˣ := Units.map ((T : Set Places).integer F).val.toMonoidHom u
  let uInt : (integralAdelesOutside F T)ˣ :=
    Units.map (integralAdeleDiagonal F T).toMonoidHom u
  have hInsert : integralIdeleInsertion F T uInt = IdeleGroup.unitEmbedding (𝓞 F) F uF :=
    Units.ext rfl
  have hProj : Units.map (adeleProjection F T).toMonoidHom
      (IdeleGroup.unitEmbedding (𝓞 F) F uF) = sUnitEmbedding F T u :=
    Units.ext rfl
  rw [SetLike.mem_coe, map_sub, ← hProj,
    sAdeleSchwartzToGlobal_unitTranslate ⟨uInt, hInsert⟩ f]
  exact Submodule.subset_span ⟨(uF, sAdeleSchwartzToGlobal F T f), rfl⟩

/-- Paper: §6.2.2, p. 293. Algebraic generation at a cofinal family of S-local
stages implies algebraic generation of the global kernel. -/
theorem globalThetaKernel_eq_differenceSpan_of_cofinal
    (h : IsCofinal {T : Finset Places |
      (sLocalAdelicTheta F T).ker = sLocalThetaDifferenceSpan F T}) :
    (adelicThetaLinearMap F).ker = globalThetaDifferenceSpan F := by
  refine le_antisymm ?_ ?_
  · intro f hf
    obtain ⟨S, g, rfl⟩ := sAdeleSchwartzToGlobal_exhaustive F f
    obtain ⟨T, hT, hST⟩ := h S
    let gT := sAdeleSchwartzTransition F hST g
    have hinsert : sAdeleSchwartzToGlobal F T gT = sAdeleSchwartzToGlobal F S g :=
      LinearMap.congr_fun (sAdeleSchwartzToGlobal_comp F hST) g
    have hgT : gT ∈ (sLocalAdelicTheta F T).ker := by
      apply sLocalThetaToGlobal_reflects_kernel (F := F) (S := T)
      change sAdeleSchwartzToGlobal F T gT ∈ (adelicThetaLinearMap F).ker
      rwa [hinsert]
    change (sLocalAdelicTheta F T).ker = sLocalThetaDifferenceSpan F T at hT
    exact sLocalThetaDifferenceSpan_map_le_global F T ⟨gT, hT ▸ hgT, hinsert⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨u, f⟩, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, sub_eq_zero]
    rw [adelicThetaLinearMap_apply, adelicThetaLinearMap_apply]
    ext c
    rw [adelicTheta_unitTranslate,
      show (QuotientGroup.mk (IdeleGroup.unitEmbedding (𝓞 F) F u) :
          IdeleClassGroup (𝓞 F) F) = 1 from (QuotientGroup.eq_one_iff _).mpr ⟨u, rfl⟩,
      inv_one, one_mul]

/-- Paper: §6.2.2, p. 293. In ordinary unit rank at most one, principal differences
already span the global theta kernel algebraically. -/
alias globalThetaKernel_eq_span_of_rank_le_one := globalThetaKernel_eq_differenceSpan_of_rank_le_one

end RiemannMasullo
